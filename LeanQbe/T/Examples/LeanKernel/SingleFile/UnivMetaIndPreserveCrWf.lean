/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 Well-Formed Contexts, Unguarded-`Γ` Obstructions, & `CrMetaBaseWf`
(`SingleFile/UnivMetaIndPreserveCrWf`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) well-formed-context Church-Rosser
interface for Wave-E5 `SF-E5-MetaInd`:

1. **Well-Formed Contexts (`CtxWf13`, `CtxWfCastB`) & 19-to-13 Embedding:**
   - Inductively well-formed contexts `CtxWf13` and `CtxWfCastB`, with `ctxWf13_closedN`,
     `ctxWfCastB_closedN`, `ctxWf13_tail`, `ctxWfCastB_tail`, `ctxWfCastB_to_ctxWf13`, and
     **`isDefEqCastB_to_isDefEq13_wf`** (from `CtxWf13`-guarded `hCast13Wf` + `DefEqsLamInv13`).
2. **3 Machine-Checked Upstream Unguarded-`Γ` Obstructions (holding for EVERY `env.Closed`!):**
   - `obstruct_hCast13_unguarded_false`: unguarded 13-rule `defeq_cast` (`hCast13`) → `False` on
     `Γ := [.forallE (.sort .zero) (.bvar 1)]`,
   - `obstruct_castBTypeTo13_unguarded_false`: upstream unguarded `CastBTypeTo13` → `False` on
     `Γ := [.forallE (.forallE A2 (.bvar 3)) (.sort .zero), .forallE A1 (.bvar 2)]`,
   - `obstruct_piDomTransfer_unguarded_false`: upstream unguarded `PiDomTransferCastB` → `False`
     on `Γ := [.app (.bvar 3) A2, .forallE (.sort 1) (.forallE (.app (.bvar 3) (.bvar 0))
     (.sort 0))]`,
   - `ctxWf_rejects_illformed_ctxs`: proves NONE of the 3 ill-formed contexts satisfies `CtxWf13`
     or `CtxWfCastB`, showing why `CtxWfCastB` is mathematically necessary!
3. **Unconditional `DepthModel` `∀ ≠ Sort` Disjointness (`0` `CrMetaBaseWf`!):**
   - `pi_ne_sort_of_dEnvModel` (`IsDefEqCastB ... (.forallE A B) (.sort w) (.sort u) → False`) and
     `pi_sort_disj_pos_of_dEnvModel` (`w.eval v ≠ 0 ∨ ¬ InBound (w.eval v) → e : ∀ A B →
     e : Sort w → False`) proved purely from `DEnvModel` (`0` CR assumptions!).
4. **Minimal Non-Vacuous `CtxWfCastB`-Guarded CR Core (`CrMetaBaseWf`):**
   - Defines `CastBTypeTo13Wf`, `PiDomTransferCastBWf`, `BetaOneSoundCastBWf`,
     `StrengthenLcUninhWf`, `WhnfRecSpineMetaCastBWf`, and 4-field `CrMetaBaseWf` (100%
     `CtxWfCastB`/`CtxWf13`-guarded; verified immune to `λ (_ : Sort 7), Sort 7` at `Sort 8` via
     `crMetaBaseWf_immune_p0_1_sort7_lam` and rejecting all 3 ill-formed `Γ` via
     `ctxWf_rejects_illformed_ctxs`!), deriving ALL `CrMetaBaseWf.to_*Wf` projections!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound (isDefEqCastB_levelWF)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase (lkExprNoLetProj)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaIndPreserveCrWf leaked arch imports: {arch.toList}"

public section

/-! ## 1. Well-Formed Contexts (`CtxWf13`, `CtxWfCastB`) & `isDefEqCastB_to_isDefEq13_wf` -/

/-- Well-formed 13-rule typing context: every binder `A` is a valid type in its prefix `Γ`. -/
inductive CtxWf13 (env : Spec.VEnv) (U : Nat) : List VExpr → Prop where
  | nil : CtxWf13 env U []
  | cons {Γ A u} : CtxWf13 env U Γ → env.HasType U Γ A (.sort u) → CtxWf13 env U (A :: Γ)

/-- Well-formed 19-rule `CastB` typing context: every binder `A` is a valid type at an in-bound
sort `u` in its prefix `Γ`. -/
inductive CtxWfCastB (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (U : Nat) (v : Nat → Nat) :
    List VExpr → Prop where
  | nil : CtxWfCastB InBound bud env oc U v []
  | cons {Γ A u} :
    CtxWfCastB InBound bud env oc U v Γ →
    InBound (u.eval v) →
    HasTypeCastB InBound bud env oc U v Γ A (.sort u) →
    CtxWfCastB InBound bud env oc U v (A :: Γ)

theorem ctxWf13_closedN {env : Spec.VEnv} {U : Nat} (hcl : env.Closed) :
    ∀ {Γ : List VExpr}, CtxWf13 env U Γ →
      ∀ (i : Nat) (hi : i < Γ.length), (Γ[i]'hi).ClosedN (Γ.length - 1 - i)
  | [], .nil, _, hi => nomatch hi
  | _ :: Γ0, .cons _ hA, 0, _ => by
    simpa using (isDefEq_closedN hcl hA).1
  | _ :: Γ0, .cons hWf _, i + 1, hi => by
    simpa [Nat.sub_sub, Nat.add_comm] using ctxWf13_closedN hcl hWf i (Nat.lt_of_succ_lt_succ hi)

theorem ctxWfCastB_closedN {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    (hcl : env.Closed) :
    ∀ {Γ : List VExpr}, CtxWfCastB InBound bud env oc U v Γ →
      ∀ (i : Nat) (hi : i < Γ.length), (Γ[i]'hi).ClosedN (Γ.length - 1 - i)
  | [], .nil, _, hi => nomatch hi
  | _ :: Γ0, .cons _ _ hA, 0, _ => by
    simpa using (IsDefEqCastB.closedN hcl hA).1
  | _ :: Γ0, .cons hWf _ _, i + 1, hi => by
    simpa [Nat.sub_sub, Nat.add_comm] using ctxWfCastB_closedN hcl hWf i (Nat.lt_of_succ_lt_succ hi)

theorem ctxWf13_tail {env : Spec.VEnv} {U : Nat} :
    ∀ {pre Γ : List VExpr}, CtxWf13 env U (pre ++ Γ) → CtxWf13 env U Γ
  | [], _, h => h
  | _ :: _, _, .cons h _ => ctxWf13_tail h

theorem ctxWfCastB_tail {InBound bud env oc U v} :
    ∀ {pre Γ : List VExpr}, CtxWfCastB InBound bud env oc U v (pre ++ Γ) →
      CtxWfCastB InBound bud env oc U v Γ
  | [], _, h => h
  | _ :: _, _, .cons h _ _ => ctxWfCastB_tail h

private theorem ctxWf13_conv_aux {env : Spec.VEnv} {U : Nat} (hcl : env.Closed)
    {Γ : List VExpr} {A1 A2 : VExpr} {u : VLevel} (hA : env.IsDefEq U Γ A1 A2 (.sort u)) :
    ∀ {pre : List VExpr},
      CtxWf13 env U (pre ++ A2 :: Γ) → CtxWf13 env U (pre ++ A1 :: Γ)
  | [], .cons hWf _ => .cons hWf hA.refl_l
  | _ :: _, .cons hWf hB =>
    .cons (ctxWf13_conv_aux hcl hA hWf) (isDefEq_ctxConv_prefix_noWf hcl (.symm hA) hB)

private theorem ctxWfCastB_conv_aux {InBound bud env oc U v}
    {Γ : List VExpr} {A1 A2 : VExpr} {u : VLevel}
    (hBu : InBound (u.eval v)) (hA : IsDefEqCastB InBound bud env oc U v Γ A1 A2 (.sort u)) :
    ∀ {pre : List VExpr},
      CtxWfCastB InBound bud env oc U v (pre ++ A2 :: Γ) →
      CtxWfCastB InBound bud env oc U v (pre ++ A1 :: Γ)
  | [], .cons hWf _ _ => .cons hWf hBu (.trans hA (.symm hA))
  | _ :: _, .cons hWf hBuB hB =>
    .cons (ctxWfCastB_conv_aux hBu hA hWf) hBuB (.ctx_conv hBu (.symm hA) hB)

private theorem isDefEqCastB_to_isDefEq13_wf_aux {InBound : Nat → Prop} {bud : VBudget}
    {env : Spec.VEnv} (hcl : env.Closed) (hLam13 : DefEqsLamInv13 env)
    (hCast13Wf : ∀ {U Γ e1 e2 A B},
      CtxWf13 env U Γ → env.IsDefEq U Γ e1 e2 A → env.HasType U Γ e1 B → env.IsDefEq U Γ e1 e2 B)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e1 e2 A)
    (hWf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hWf13 : CtxWf13 env U Γ) :
    env.IsDefEq U Γ e1 e2 A := by
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm (ih hWf hWf13)
  | trans _ _ ih1 ih2 => exact .trans (ih1 hWf hWf13) (ih2 hWf hWf13)
  | sortDF h1 h2 heq _ => exact .sortDF h1 h2 heq
  | constDF hc h1 h2 w1 w2 heq _ => exact .constDF hc h1 h2 w1 w2 heq
  | appDF _ _ ih1 ih2 => exact .appDF (ih1 hWf hWf13) (ih2 hWf hWf13)
  | lamDF hBuA hA _ ih1 ih2 =>
    have hA13 := ih1 hWf hWf13
    exact .lamDF hA13
      (ih2 (.cons hWf hBuA (.trans hA (.symm hA))) (.cons hWf13 hA13.refl_l))
  | forallEDF hBuA _ hA _ ih1 ih2 =>
    have hA13 := ih1 hWf hWf13
    exact .forallEDF hA13
      (ih2 (.cons hWf hBuA (.trans hA (.symm hA))) (.cons hWf13 hA13.refl_l))
  | defeq _ _ _ ih1 ih2 => exact .defeq (ih1 hWf hWf13) (ih2 hWf hWf13)
  | beta hBuA hA _ _ ih1 ih2 ih3 =>
    have hA13 := ih1 hWf hWf13
    exact .beta hA13 (ih2 (.cons hWf hBuA hA) (.cons hWf13 hA13)) (ih3 hWf hWf13)
  | eta _ _ _ ih1 ih2 => exact .eta (ih1 hWf hWf13) (ih2 hWf hWf13)
  | proofIrrel _ _ _ ih1 ih2 ih3 =>
    exact .proofIrrel (ih1 hWf hWf13) (ih2 hWf hWf13) (ih3 hWf hWf13)
  | extra hd hl hw _ => exact .extra hd hl hw
  | defeq_cast _ _ ih1 ih2 => exact hCast13Wf hWf13 (ih1 hWf hWf13) (ih2 hWf hWf13)
  | @ctx_conv pre Γ0 A1 A2 _ _ _ _ hBuA hA _ ihA ihe =>
    have hWfΓ : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ0 := by
      cases ctxWfCastB_tail hWf with | cons h0 _ _ => exact h0
    have hWf13Γ : CtxWf13 env U Γ0 := by
      cases ctxWf13_tail hWf13 with | cons h0 _ => exact h0
    have hA13 := ihA hWfΓ hWf13Γ
    have he13 := ihe (ctxWfCastB_conv_aux hBuA hA hWf) (ctxWf13_conv_aux hcl hA13 hWf13)
    exact isDefEq_ctxConv_prefix_noWf hcl hA13 he13
  | @lam_congr_dom Γ0 A1 A2 b T _ _ _ _ ihA ihL =>
    have hL13 := ihL hWf hWf13
    obtain ⟨B, hb⟩ := isDefEq13_lam_inv hcl hLam13 hL13
    exact hCast13Wf hWf13 (.lamDF (ihA hWf hWf13) hb) hL13
  | proj_coherence_prop h | proj_coherence_sort h | proj_coherence_eqTy h => exact False.elim h

theorem ctxWfCastB_to_ctxWf13 {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    (hcl : env.Closed) (hLam13 : DefEqsLamInv13 env)
    (hCast13Wf : ∀ {U Γ e1 e2 A B},
      CtxWf13 env U Γ → env.IsDefEq U Γ e1 e2 A → env.HasType U Γ e1 B → env.IsDefEq U Γ e1 e2 B)
    {U : Nat} {v : Nat → Nat} :
    ∀ {Γ : List VExpr},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ → CtxWf13 env U Γ
  | [], .nil => .nil
  | _ :: _, .cons hWf _ hA =>
    let h13 := ctxWfCastB_to_ctxWf13 hcl hLam13 hCast13Wf hWf
    .cons h13 (isDefEqCastB_to_isDefEq13_wf_aux hcl hLam13 hCast13Wf hA hWf h13)

/-- **Full `CtxWfCastB`-Guarded 19-to-13 Embedding (`isDefEqCastB_to_isDefEq13_wf`):**
At `oc = False`, EVERY 19-rule `IsDefEqCastB` derivation on a well-formed context `CtxWfCastB Γ`
embeds directly into 13-rule `env.IsDefEq` from `CtxWf13`-guarded `hCast13Wf` + `DefEqsLamInv13`! -/
theorem isDefEqCastB_to_isDefEq13_wf {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    (hcl : env.Closed) (hLam13 : DefEqsLamInv13 env)
    (hCast13Wf : ∀ {U Γ e1 e2 A B},
      CtxWf13 env U Γ → env.IsDefEq U Γ e1 e2 A → env.HasType U Γ e1 B → env.IsDefEq U Γ e1 e2 B)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (hWf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (h : IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e1 e2 A) :
    env.IsDefEq U Γ e1 e2 A :=
  isDefEqCastB_to_isDefEq13_wf_aux hcl hLam13 hCast13Wf h hWf
    (ctxWfCastB_to_ctxWf13 hcl hLam13 hCast13Wf hWf)

/-! ## 2. Upstream Unguarded-`Γ` Obstructions (`hCast13`, `CastBTypeTo13`, `PiDomTransferCastB`) -/

private def PrefixClosed (Δ : List VExpr) (tailLen : Nat) : Prop :=
  ∀ (i : Nat) (hi : i < Δ.length), (Δ[i]'hi).ClosedN (Δ.length - 1 - i + tailLen)

private theorem prefixClosed_nil (k : Nat) : PrefixClosed [] k := fun _ hi => nomatch hi

private theorem prefixClosed_cons {Δ : List VExpr} {A : VExpr} {k : Nat}
    (hΔ : PrefixClosed Δ k) (hA : A.ClosedN (Δ.length + k)) : PrefixClosed (A :: Δ) k := by
  intro i hi
  cases i with
  | zero => simpa using hA
  | succ j => simpa [Nat.sub_sub, Nat.add_comm] using hΔ j (Nat.lt_of_succ_lt_succ hi)

private theorem vLookup_append_closed {Δ tail : List VExpr} {i : Nat} {T : VExpr}
    (hΔ : PrefixClosed Δ tail.length) (hl : VLookup (Δ ++ tail) i T) (hi : i < Δ.length) :
    T.ClosedN (Δ.length + tail.length) := by
  obtain ⟨A, hget, rfl⟩ := (VLookup.iff_getElem? _ _ _).mp hl
  rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi] at hget
  injection hget with hEq; subst hEq
  have hc := hΔ i hi
  have h1 := VExpr.closedN_liftN (n := i + 1) (k := 0) hc
  have hlen : Δ.length - 1 - i + tail.length + (i + 1) = Δ.length + tail.length := by omega
  rwa [hlen] at h1

private theorem vLookup_append_ge {Δ tail : List VExpr} {i : Nat} {T : VExpr}
    (hl : VLookup (Δ ++ tail) i T) (hi : Δ.length ≤ i) :
    ∃ A, tail[i - Δ.length]? = some A ∧ T = A.liftN (i + 1) 0 := by
  obtain ⟨A, hget, rfl⟩ := (VLookup.iff_getElem? _ _ _).mp hl
  rw [List.getElem?_append_right hi] at hget
  exact ⟨A, hget, rfl⟩

/-- **Upstream Obstruction A (`obstruct_hCast13_unguarded_false`):**
For EVERY closed environment `env`, unguarded 13-rule `defeq_cast` (`hCast13` quantifying over
arbitrary ill-formed `Γ`) is PROVABLY `False` on `Γ := [.forallE (.sort .zero) (.bvar 1)]`! -/
theorem obstruct_hCast13_unguarded_false {env : Spec.VEnv} (hcl : env.Closed) :
    ¬ (∀ {U Γ e1 e2 A B},
        env.IsDefEq U Γ e1 e2 A → env.HasType U Γ e1 B → env.IsDefEq U Γ e1 e2 B) := by
  intro hCast
  let A1 : VExpr := .sort .zero
  let A2 : VExpr := .sort (.max .zero .zero)
  let tail : List VExpr := [.forallE A1 (.bvar 1)]
  have hInv : ∀ {U : Nat} {Γ : List VExpr} {e1 e2 T : VExpr}, env.IsDefEq U Γ e1 e2 T →
      ∀ (Δ : List VExpr), PrefixClosed Δ 1 → Γ = Δ ++ tail →
        (e1 = .bvar Δ.length ∨ e2 = .bvar Δ.length) →
        T = .forallE A1 (.bvar (Δ.length + 2)) := by
    intro U Γ e1 e2 T h; induction h with
    | @bvar Γ0 i T0 hl =>
      intro Δ _ hΓ hor; subst hΓ
      have hi : i = Δ.length := by rcases hor with h | h <;> exact VExpr.bvar.inj h
      subst hi
      obtain ⟨A, hget, rfl⟩ := vLookup_append_ge hl (Nat.le_refl _)
      simp only [Nat.sub_self, tail, List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget; simp [A1, VExpr.liftN]; omega
    | symm _ ih => intro Δ hΔ hΓ hor; exact ih Δ hΔ hΓ hor.symm
    | trans _ _ ih1 ih2 =>
      intro Δ hΔ hΓ hor
      rcases hor with h | h
      · exact ih1 Δ hΔ hΓ (Or.inl h)
      · exact ih2 Δ hΔ hΓ (Or.inr h)
    | sortDF _ _ _ | constDF _ _ _ _ _ _ | appDF _ _ _ _ | lamDF _ _ _ _ | forallEDF _ _ _ _ =>
      intro _ _ _ hor; rcases hor with h | h <;> cases h
    | @defeq Γ0 _ _ A0 _ _ hAB _ _ ih =>
      intro Δ hΔ hΓ hor; subst hΓ
      have hEq := ih Δ hΔ rfl hor
      have hCl := (isDefEq_closedN hcl hAB).1
      rw [hEq] at hCl; simp only [VExpr.ClosedN, List.length_append, tail, List.length_cons,
        List.length_nil] at hCl; omega
    | @beta Γ0 A0 b a B0 _ hA _ ha _ ihb iha =>
      intro Δ hΔ hΓ hor; subst hΓ
      rcases hor with h | h
      · cases h
      · cases b with
        | bvar j =>
          cases j with
          | zero =>
            simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at h
            have hEq := iha Δ hΔ rfl (Or.inl h)
            have hCl := (isDefEq_closedN hcl hA).1
            rw [hEq] at hCl; simp only [VExpr.ClosedN, List.length_append, tail, List.length_cons,
              List.length_nil] at hCl; omega
          | succ k =>
            simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.add_sub_cancel] at h
            injection h with hk; subst hk
            have hAΔ : PrefixClosed (A0 :: Δ) 1 :=
              prefixClosed_cons hΔ (by simpa [tail] using (isDefEq_closedN hcl hA).1)
            have hEq := ihb (A0 :: Δ) hAΔ rfl (Or.inl rfl)
            rw [hEq]; simp [A1, VExpr.inst]
        | sort _ | const _ _ | app _ _ | lam _ _ | forallE _ _ => simp [VExpr.inst] at h
    | eta _ _ ih _ =>
      intro Δ hΔ hΓ hor
      rcases hor with h | h
      · cases h
      · exact ih Δ hΔ hΓ (Or.inl h)
    | @proofIrrel Γ0 p _ _ hp _ _ _ ih1 ih2 =>
      intro Δ hΔ hΓ hor; subst hΓ
      have hEq := hor.elim (fun x => ih1 Δ hΔ rfl (Or.inl x)) (fun x => ih2 Δ hΔ rfl (Or.inl x))
      have hCl := (isDefEq_closedN hcl hp).1
      rw [hEq] at hCl; simp only [VExpr.ClosedN, List.length_append, tail, List.length_cons,
        List.length_nil] at hCl; omega
    | @extra Γ0 df ls hdf _ _ =>
      intro Δ _ hΓ hor
      have hCl := hcl.2 df hdf
      rcases hor with h | h
      · have hc := VExpr.closedN_instL (ls := ls) hCl.1.2
        rw [h] at hc; exact absurd hc (Nat.not_lt_zero _)
      · have hc := VExpr.closedN_instL (ls := ls) hCl.2.1.2
        rw [h] at hc; exact absurd hc (Nat.not_lt_zero _)
  have h0 : env.HasType 0 tail (.bvar 0) (.forallE A1 (.bvar 2)) := .bvar .zero
  have hA1S : env.HasType 0 tail A1 (.sort (.succ .zero)) :=
    .sortDF (l1 := .zero) (l2 := .zero) trivial trivial (fun _ => rfl)
  have hA21 : env.IsDefEq 0 tail A2 A1 (.sort (.succ .zero)) :=
    .symm (.sortDF (l1 := .zero) (l2 := .max .zero .zero) trivial ⟨trivial, trivial⟩
      (fun _ => by simp [VLevel.eval]))
  have hA21' : env.IsDefEq 0 (A2 :: tail) A2 A1 (.sort (.succ .zero)) :=
    .symm (.sortDF (l1 := .zero) (l2 := .max .zero .zero) trivial ⟨trivial, trivial⟩
      (fun _ => by simp [VLevel.eval]))
  have hEta : env.IsDefEq 0 tail (.lam A1 (.app (.bvar 1) (.bvar 0))) (.bvar 0)
      (.forallE A1 (.bvar 2)) := .eta h0 hA1S
  have hB1 : env.HasType 0 (A2 :: tail) (.bvar 1) (.forallE A1 (.bvar 3)) := .bvar (.succ .zero)
  have hBody2 : env.HasType 0 (A2 :: tail) (.app (.bvar 1) (.bvar 0)) (.bvar 2) :=
    .appDF hB1 (.defeq hA21' (.bvar .zero))
  have hB : env.HasType 0 tail (.lam A1 (.app (.bvar 1) (.bvar 0))) (.forallE A2 (.bvar 2)) :=
    (VEnv.IsDefEq.lamDF hA21 hBody2).refl_r
  have hBad := (hCast hEta hB).refl_r
  have hEq := hInv hBad [] (prefixClosed_nil 1) rfl (Or.inl rfl)
  injection hEq with hA _; simp [A1, A2] at hA

/-- **Upstream Obstruction B (`obstruct_castBTypeTo13_unguarded_false`):**
For EVERY `InBoundWf`, `bud`, `env.Closed`, `oc`, `v`, upstream unguarded `CastBTypeTo13` is
PROVABLY `False` on `Γ := [.forallE (.forallE A2 (.bvar 3)) (.sort .zero), .forallE A1 (.bvar 2)]`!
-/
theorem obstruct_castBTypeTo13_unguarded_false {InBound : Nat → Prop} {bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat}
    (hIB : InBoundWf InBound) (hcl : env.Closed) :
    ¬ CastBTypeTo13 InBound bud env oc v := by
  intro h13
  let A1 : VExpr := .sort .zero
  let A2 : VExpr := .sort (.max .zero .zero)
  let tail : List VExpr :=
    [.forallE (.forallE A2 (.bvar 3)) (.sort .zero), .forallE A1 (.bvar 2)]
  have hInv : ∀ {U : Nat} {Γ : List VExpr} {e1 e2 T : VExpr}, env.IsDefEq U Γ e1 e2 T →
      ∀ (Δ : List VExpr), PrefixClosed Δ 2 → Γ = Δ ++ tail →
        ((e1 = .bvar Δ.length ∨ e2 = .bvar Δ.length) →
          T = .forallE (.forallE A2 (.bvar (Δ.length + 4))) (.sort .zero)) ∧
        ((e1 = .bvar (Δ.length + 1) ∨ e2 = .bvar (Δ.length + 1)) →
          T = .forallE A1 (.bvar (Δ.length + 4))) ∧
        (e1 ≠ .app (.bvar Δ.length) (.bvar (Δ.length + 1)) ∧
         e2 ≠ .app (.bvar Δ.length) (.bvar (Δ.length + 1))) := by
    intro U Γ e1 e2 T h; induction h with
    | @bvar Γ0 i T0 hl =>
      intro Δ _ hΓ; subst hΓ
      refine ⟨fun hor => ?_, fun hor => ?_, fun hc => (by cases hc), fun hc => (by cases hc)⟩
      · have hi : i = Δ.length := by rcases hor with h | h <;> exact VExpr.bvar.inj h
        subst hi
        obtain ⟨A, hget, rfl⟩ := vLookup_append_ge hl (Nat.le_refl _)
        simp only [Nat.sub_self, tail, List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget; simp [A2, VExpr.liftN]; omega
      · have hi : i = Δ.length + 1 := by rcases hor with h | h <;> exact VExpr.bvar.inj h
        subst hi
        obtain ⟨A, hget, rfl⟩ := vLookup_append_ge hl (Nat.le_succ _)
        simp only [Nat.add_sub_cancel_left, tail, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hget
        subst hget; simp [A1, VExpr.liftN]; omega
    | symm _ ih =>
      intro Δ hΔ hΓ; obtain ⟨h1, h2, h3, h4⟩ := ih Δ hΔ hΓ
      exact ⟨fun h => h1 h.symm, fun h => h2 h.symm, h4, h3⟩
    | trans _ _ ih1 ih2 =>
      intro Δ hΔ hΓ
      obtain ⟨a1, a2, a3, _⟩ := ih1 Δ hΔ hΓ; obtain ⟨b1, b2, _, b4⟩ := ih2 Δ hΔ hΓ
      exact ⟨fun h => h.elim (fun x => a1 (Or.inl x)) (fun x => b1 (Or.inr x)),
        fun h => h.elim (fun x => a2 (Or.inl x)) (fun x => b2 (Or.inr x)), a3, b4⟩
    | sortDF _ _ _ | constDF _ _ _ _ _ _ | lamDF _ _ _ _ | forallEDF _ _ _ _ =>
      intro _ _ _
      exact ⟨fun h => (by rcases h with h | h <;> cases h),
        fun h => (by rcases h with h | h <;> cases h),
        fun h => (by cases h), fun h => (by cases h)⟩
    | @appDF Γ0 f1 f2 a1 a2 A0 B0 _ _ ihf iha =>
      intro Δ hΔ hΓ
      obtain ⟨hf1, _, _, _⟩ := ihf Δ hΔ hΓ; obtain ⟨_, ha2, _, _⟩ := iha Δ hΔ hΓ
      refine ⟨fun h => (by rcases h with h | h <;> cases h),
        fun h => (by rcases h with h | h <;> cases h), fun hc => ?_, fun hc => ?_⟩
      · injection hc with hfe hae
        have hTf := hf1 (Or.inl hfe); injection hTf with hA _
        have hTa := ha2 (Or.inl hae); rw [hA] at hTa
        injection hTa with hX _; simp [A1, A2] at hX
      · injection hc with hfe hae
        have hTf := hf1 (Or.inr hfe); injection hTf with hA _
        have hTa := ha2 (Or.inr hae); rw [hA] at hTa
        injection hTa with hX _; simp [A1, A2] at hX
    | @defeq Γ0 _ _ A0 _ _ hAB _ _ ih =>
      intro Δ hΔ hΓ; subst hΓ
      obtain ⟨h1, h2, h3, h4⟩ := ih Δ hΔ rfl
      refine ⟨fun hor => ?_, fun hor => ?_, h3, h4⟩
      · have hEq := h1 hor; have hCl := (isDefEq_closedN hcl hAB).1
        rw [hEq] at hCl; simp only [VExpr.ClosedN, List.length_append, tail, List.length_cons,
          List.length_nil] at hCl; omega
      · have hEq := h2 hor; have hCl := (isDefEq_closedN hcl hAB).1
        rw [hEq] at hCl; simp only [VExpr.ClosedN, List.length_append, tail, List.length_cons,
          List.length_nil] at hCl; omega
    | @beta Γ0 A0 b a B0 _ hA _ ha _ ihb iha =>
      intro Δ hΔ hΓ; subst hΓ
      have hAΔ : PrefixClosed (A0 :: Δ) 2 :=
        prefixClosed_cons hΔ (by simpa [tail] using (isDefEq_closedN hcl hA).1)
      obtain ⟨hb1, hb2, hb3, _⟩ := ihb (A0 :: Δ) hAΔ rfl
      obtain ⟨ha1, ha2, ha3, _⟩ := iha Δ hΔ rfl
      have hNoA0 : A0 ≠ .forallE (.forallE A2 (.bvar (Δ.length + 4))) (.sort .zero) ∧
          A0 ≠ .forallE A1 (.bvar (Δ.length + 4)) := by
        have hCl := (isDefEq_closedN hcl hA).1
        exact ⟨fun h => by rw [h] at hCl; simp [VExpr.ClosedN, tail] at hCl; omega,
          fun h => by rw [h] at hCl; simp [VExpr.ClosedN, tail] at hCl; omega⟩
      refine ⟨fun hor => ?_, fun hor => ?_, fun hc => (by cases hc), fun hc => ?_⟩
      · rcases hor with h | h; · cases h
        cases b with
        | bvar j =>
          cases j with
          | zero =>
            simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at h
            exact absurd (ha1 (Or.inl h)) hNoA0.1
          | succ k =>
            simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.add_sub_cancel] at h
            injection h with hk; subst hk
            rw [hb1 (Or.inl rfl)]; simp [A2, VExpr.inst]
        | sort _ | const _ _ | app _ _ | lam _ _ | forallE _ _ => simp [VExpr.inst] at h
      · rcases hor with h | h; · cases h
        cases b with
        | bvar j =>
          cases j with
          | zero =>
            simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at h
            exact absurd (ha2 (Or.inl h)) hNoA0.2
          | succ k =>
            simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.add_sub_cancel] at h
            injection h with hk; subst hk
            rw [hb2 (Or.inl rfl)]; simp [A1, VExpr.inst]
        | sort _ | const _ _ | app _ _ | lam _ _ | forallE _ _ => simp [VExpr.inst] at h
      · cases b with
        | bvar j =>
          cases j with
          | zero =>
            simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at hc
            exact ha3 hc
          | succ _ => simp [VExpr.inst] at hc
        | app b1 b2 =>
          simp only [VExpr.inst] at hc; injection hc with h1 h2
          cases b1 with
          | bvar j1 =>
            cases j1 with
            | zero =>
              simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at h1
              exact absurd (ha1 (Or.inl h1)) hNoA0.1
            | succ k1 =>
              simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.add_sub_cancel] at h1
              injection h1 with hk1; subst hk1
              cases b2 with
              | bvar j2 =>
                cases j2 with
                | zero =>
                  simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at h2
                  exact absurd (ha2 (Or.inl h2)) hNoA0.2
                | succ k2 =>
                  simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.add_sub_cancel] at h2
                  injection h2 with hk2; subst hk2; exact hb3 rfl
              | sort _ | const _ _ | app _ _ | lam _ _ | forallE _ _ => simp [VExpr.inst] at h2
          | sort _ | const _ _ | app _ _ | lam _ _ | forallE _ _ => simp [VExpr.inst] at h1
        | sort _ | const _ _ | lam _ _ | forallE _ _ => simp [VExpr.inst] at hc
    | eta _ _ ih _ =>
      intro Δ hΔ hΓ; obtain ⟨h1, h2, h3, _⟩ := ih Δ hΔ hΓ
      exact ⟨fun h => h.elim (fun x => by cases x) (fun x => h1 (Or.inl x)),
        fun h => h.elim (fun x => by cases x) (fun x => h2 (Or.inl x)),
        fun h => (by cases h), h3⟩
    | @proofIrrel Γ0 p _ _ hp _ _ _ ih1 ih2 =>
      intro Δ hΔ hΓ; subst hΓ
      obtain ⟨a1, a2, a3, _⟩ := ih1 Δ hΔ rfl; obtain ⟨b1, b2, b3, _⟩ := ih2 Δ hΔ rfl
      have hCl := (isDefEq_closedN hcl hp).1
      refine ⟨fun hor => ?_, fun hor => ?_, a3, b3⟩
      · have hEq := hor.elim (fun x => a1 (Or.inl x)) (fun x => b1 (Or.inl x))
        rw [hEq] at hCl; simp [VExpr.ClosedN, tail] at hCl; omega
      · have hEq := hor.elim (fun x => a2 (Or.inl x)) (fun x => b2 (Or.inl x))
        rw [hEq] at hCl; simp [VExpr.ClosedN, tail] at hCl; omega
    | @extra Γ0 df ls hdf _ _ =>
      intro Δ _ hΓ
      have hCl := hcl.2 df hdf
      have hL := VExpr.closedN_instL (ls := ls) hCl.1.2
      have hR := VExpr.closedN_instL (ls := ls) hCl.2.1.2
      exact ⟨fun h => h.elim (fun x => by rw [x] at hL; exact absurd hL (Nat.not_lt_zero _))
          (fun x => by rw [x] at hR; exact absurd hR (Nat.not_lt_zero _)),
        fun h => h.elim (fun x => by rw [x] at hL; exact absurd hL (Nat.not_lt_zero _))
          (fun x => by rw [x] at hR; exact absurd hR (Nat.not_lt_zero _)),
        fun x => by rw [x] at hL; exact absurd hL.1 (Nat.not_lt_zero _),
        fun x => by rw [x] at hR; exact absurd hR.1 (Nat.not_lt_zero _)⟩
  have h1 : InBound 1 := hIB.2.1
  have hA1S : HasTypeCastB InBound bud env oc 0 v tail A1 (.sort (.succ .zero)) :=
    .sortDF (l1 := .zero) (l2 := .zero) trivial trivial (fun _ => rfl) h1
  have hA21 : IsDefEqCastB InBound bud env oc 0 v tail A2 A1 (.sort (.succ .zero)) :=
    .symm (.sortDF (l1 := .zero) (l2 := .max .zero .zero) trivial ⟨trivial, trivial⟩
      (fun _ => by simp [VLevel.eval]) h1)
  have hA21' : IsDefEqCastB InBound bud env oc 0 v (A2 :: tail) A2 A1 (.sort (.succ .zero)) :=
    .symm (.sortDF (l1 := .zero) (l2 := .max .zero .zero) trivial ⟨trivial, trivial⟩
      (fun _ => by simp [VLevel.eval]) h1)
  have hEta : IsDefEqCastB InBound bud env oc 0 v tail
      (.lam A1 (.app (.bvar 2) (.bvar 0))) (.bvar 1) (.forallE A1 (.bvar 4)) :=
    .eta h1 (.bvar (.succ .zero)) hA1S
  have hB2 : HasTypeCastB InBound bud env oc 0 v (A2 :: tail) (.bvar 2) (.forallE A1 (.bvar 5)) :=
    .bvar (.succ (.succ .zero))
  have hBody2 : HasTypeCastB InBound bud env oc 0 v (A2 :: tail)
      (.app (.bvar 2) (.bvar 0)) (.bvar 4) :=
    .appDF hB2 (.defeq (u := .succ .zero) h1 hA21' (.bvar .zero))
  have hLam2 : IsDefEqCastB InBound bud env oc 0 v tail
      (.lam A2 (.app (.bvar 2) (.bvar 0))) (.lam A1 (.app (.bvar 2) (.bvar 0)))
      (.forallE A2 (.bvar 4)) := .lamDF (u := .succ .zero) h1 hA21 hBody2
  have hB : HasTypeCastB InBound bud env oc 0 v tail
      (.lam A1 (.app (.bvar 2) (.bvar 0))) (.forallE A2 (.bvar 4)) :=
    .trans (.symm hLam2) hLam2
  have hB0 : HasTypeCastB InBound bud env oc 0 v tail (.bvar 0)
      (.forallE (.forallE A2 (.bvar 4)) (.sort .zero)) := .bvar .zero
  have hCastB : IsDefEqCastB InBound bud env oc 0 v tail
      (.app (.bvar 0) (.lam A1 (.app (.bvar 2) (.bvar 0)))) (.app (.bvar 0) (.bvar 1))
      (.sort .zero) :=
    .appDF hB0 (.defeq_cast hEta hB)
  have hDer13 := h13 (u := .zero) hIB.1 hCastB
  exact (hInv hDer13 [] (prefixClosed_nil 2) rfl).2.2.2 rfl

private def HasBadCodomain (A2 : VExpr) (k : Nat) : VExpr → Prop
  | .app (.bvar idx) arg => k ≤ idx ∧ arg ≠ A2
  | .forallE _ B => HasBadCodomain A2 (k + 1) B
  | _ => False

private theorem not_hasBadCodomain_of_closedN_le {A2 : VExpr} :
    ∀ {T : VExpr} {m k : Nat}, m ≤ k → T.ClosedN m → ¬ HasBadCodomain A2 k T
  | .app (.bvar idx) _, m, k, hle, hCl, hBad => by
    simp only [VExpr.ClosedN] at hCl; simp only [HasBadCodomain] at hBad; omega
  | .forallE _ B, m, k, hle, hCl, hBad =>
    not_hasBadCodomain_of_closedN_le (Nat.succ_le_succ hle) hCl.2 hBad
  | .bvar _, _, _, _, _, hBad | .sort _, _, _, _, _, hBad | .const _ _, _, _, _, _, hBad
  | .lam _ _, _, _, _, _, hBad | .app (.sort _) _, _, _, _, _, hBad
  | .app (.const _ _) _, _, _, _, _, hBad | .app (.app _ _) _, _, _, _, _, hBad
  | .app (.lam _ _) _, _, _, _, _, hBad | .app (.forallE _ _) _, _, _, _, _, hBad => hBad

private theorem hasBadCodomain_inst {a : VExpr} :
    ∀ {B : VExpr} {k d : Nat},
      d < k → a.ClosedN (k - d) →
      HasBadCodomain (.sort (.max .zero .zero)) k (B.inst a d) →
      HasBadCodomain (.sort (.max .zero .zero)) (k + 1) B
  | .bvar j, k, d, hdk, haCl, hBad => by
    simp only [VExpr.inst] at hBad
    split at hBad
    · exact hBad
    · split at hBad
      · have hcl : (a.liftN d 0).ClosedN k := by
          have h1 := VExpr.closedN_liftN (n := d) (k := 0) haCl
          have h2 : k - d + d = k := Nat.sub_add_cancel (Nat.le_of_lt hdk)
          rwa [h2] at h1
        exact absurd hBad (not_hasBadCodomain_of_closedN_le (Nat.le_refl k) hcl)
      · exact hBad
  | .sort _, _, _, _, _, hBad | .const _ _, _, _, _, _, hBad | .lam _ _, _, _, _, _, hBad => hBad
  | .forallE _ B0, k, d, hdk, haCl, hBad =>
    hasBadCodomain_inst (k := k + 1) (d := d + 1) (Nat.succ_lt_succ hdk)
      (by simpa [Nat.succ_sub_succ] using haCl) hBad
  | .app f arg, k, d, hdk, haCl, hBad => by
    simp only [VExpr.inst] at hBad
    cases hf : f with
    | bvar j =>
      rw [hf] at hBad; simp only [VExpr.inst] at hBad
      split at hBad
      · next hlt => simp only [HasBadCodomain] at hBad; omega
      · split at hBad
        · have hcl : (a.liftN d 0).ClosedN k := by
            have h1 := VExpr.closedN_liftN (n := d) (k := 0) haCl
            have h2 : k - d + d = k := Nat.sub_add_cancel (Nat.le_of_lt hdk)
            rwa [h2] at h1
          cases ha : a.liftN d 0 with
          | bvar idx =>
            rw [ha] at hcl hBad; simp only [VExpr.ClosedN] at hcl
            simp only [HasBadCodomain] at hBad; omega
          | sort _ | const _ _ | app _ _ | lam _ _ | forallE _ _ =>
            rw [ha] at hBad; exact False.elim hBad
        · simp only [HasBadCodomain] at hBad ⊢
          refine ⟨by omega, fun hEq => hBad.2 (by rw [hEq]; rfl)⟩
    | sort _ | const _ _ | app _ _ | lam _ _ | forallE _ _ =>
      rw [hf] at hBad; exact False.elim hBad

/-- **Upstream Obstruction C (`obstruct_piDomTransfer_unguarded_false`):**
For EVERY `InBoundWf`, `bud`, `env.Closed`, `oc`, `v`, upstream unguarded `PiDomTransferCastB` is
PROVABLY `False` on
`Γ := [.app (.bvar 3) A2, .forallE (.sort 1) (.forallE (.app (.bvar 3) (.bvar 0)) (.sort 0))]`! -/
theorem obstruct_piDomTransfer_unguarded_false {InBound : Nat → Prop} {bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat}
    (hIB : InBoundWf InBound) (hcl : env.Closed) :
    ¬ PiDomTransferCastB InBound bud env oc v := by
  intro hPiTr
  let A1 : VExpr := .sort .zero
  let A2 : VExpr := .sort (.max .zero .zero)
  let tail : List VExpr :=
    [.app (.bvar 3) A2,
     .forallE (.sort (.succ .zero)) (.forallE (.app (.bvar 3) (.bvar 0)) (.sort .zero))]
  have hInv : ∀ {U : Nat} {Γ : List VExpr} {e1 e2 T : VExpr},
      IsDefEqCastB InBound bud env oc U v Γ e1 e2 T →
      ∀ (Δ : List VExpr), PrefixClosed Δ 2 → Γ = Δ ++ tail →
        ¬ HasBadCodomain A2 (Δ.length + 4) T := by
    intro U Γ e1 e2 T h; induction h with
    | @bvar Γ0 i T0 hl =>
      intro Δ hΔ hΓ; subst hΓ
      by_cases hi : i < Δ.length
      · exact not_hasBadCodomain_of_closedN_le (by simp [tail]) (vLookup_append_closed hΔ hl hi)
      · obtain ⟨A, hget, rfl⟩ := vLookup_append_ge hl (Nat.le_of_not_lt hi)
        cases hm : i - Δ.length with
        | zero =>
          rw [hm] at hget; simp only [tail, List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget; simp [A2, VExpr.liftN, HasBadCodomain]
        | succ m =>
          cases m with
          | zero =>
            rw [hm] at hget
            simp only [tail, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq] at hget
            subst hget; simp [VExpr.liftN, HasBadCodomain]
          | succ _ => rw [hm] at hget; simp [tail] at hget
    | symm _ ih | trans _ _ ih _ | defeq_cast _ _ _ ih | lam_congr_dom _ _ _ _ ih =>
      intro Δ hΔ hΓ; exact ih Δ hΔ hΓ
    | sortDF _ _ _ _ | forallEDF _ _ _ _ _ _ =>
      intro _ _ _; exact id
    | proj_coherence_sort =>
      intro _ _ _; exact id
    | constDF hc _ _ _ _ _ _ =>
      intro Δ _ _; exact not_hasBadCodomain_of_closedN_le (Nat.zero_le _)
        (VExpr.closedN_instL (hcl.1 _ _ hc).2)
    | @appDF Γ0 _ _ a1 _ _ B0 _ ha ihf _ =>
      intro Δ hΔ hΓ hBad; subst hΓ
      have haCl : a1.ClosedN (Δ.length + 4) :=
        VExpr.closedN_mono (by simp [tail]) (IsDefEqCastB.closedN hcl ha).1
      exact ihf Δ hΔ rfl (hasBadCodomain_inst (k := Δ.length + 4) (d := 0) (by omega) haCl hBad)
    | @lamDF Γ0 A0 _ _ _ _ _ _ hA _ _ ihb =>
      intro Δ hΔ hΓ hBad; subst hΓ
      have hAΔ : PrefixClosed (A0 :: Δ) 2 :=
        prefixClosed_cons hΔ (by simpa [tail] using (IsDefEqCastB.closedN hcl hA).1)
      exact ihb (A0 :: Δ) hAΔ rfl hBad
    | @defeq Γ0 _ _ _ B0 _ _ hAB _ _ _ =>
      intro Δ _ hΓ; subst hΓ
      exact not_hasBadCodomain_of_closedN_le (by simp [tail]) (IsDefEqCastB.closedN hcl hAB).2
    | @beta Γ0 A0 _ a B0 _ _ hA _ ha _ ihb _ =>
      intro Δ hΔ hΓ hBad; subst hΓ
      have hAΔ : PrefixClosed (A0 :: Δ) 2 :=
        prefixClosed_cons hΔ (by simpa [tail] using (IsDefEqCastB.closedN hcl hA).1)
      have haCl : a.ClosedN (Δ.length + 4) :=
        VExpr.closedN_mono (by simp [tail]) (IsDefEqCastB.closedN hcl ha).1
      exact ihb (A0 :: Δ) hAΔ rfl
        (hasBadCodomain_inst (k := Δ.length + 4) (d := 0) (by omega) haCl hBad)
    | eta _ _ _ ihf _ => intro Δ hΔ hΓ; exact ihf Δ hΔ hΓ
    | @proofIrrel Γ0 p _ _ hp _ _ _ _ _ =>
      intro Δ _ hΓ; subst hΓ
      exact not_hasBadCodomain_of_closedN_le (by simp [tail]) (IsDefEqCastB.closedN hcl hp).1
    | @extra Γ0 df ls hdf _ _ _ =>
      intro Δ _ _; exact not_hasBadCodomain_of_closedN_le (Nat.zero_le _)
        (VExpr.closedN_instL (hcl.2 df hdf).2.2.2)
    | @ctx_conv pre Γ0 A0 A0' _ _ _ _ _ hA _ _ ihe =>
      intro Δ hΔ hΓ
      have hlen : pre.length + (Γ0.length + 1) = Δ.length + 2 := by
        have := congrArg List.length hΓ; simp [tail] at this; omega
      by_cases hlt : pre.length < Δ.length
      · have hSplit : ∃ rs, Δ = pre ++ A0' :: rs ∧ Γ0 = rs ++ tail := by
          have h1 := congrArg (List.drop pre.length) hΓ
          simp only [List.drop_left, List.drop_append_of_le_length (Nat.le_of_lt hlt)] at h1
          cases hDr : Δ.drop pre.length with
          | nil =>
            have : (Δ.drop pre.length).length = 0 := by simp [hDr]
            simp only [List.length_drop] at this; omega
          | cons d0 rs =>
            rw [hDr, List.cons_append] at h1; injection h1 with hd htail
            subst hd
            refine ⟨rs, ?_, htail⟩
            rw [← List.take_append_drop pre.length Δ, hDr]
            have htk := congrArg (List.take pre.length) hΓ
            simp only [List.take_left, List.take_append_of_le_length (Nat.le_of_lt hlt)] at htk
            rw [← htk]
        obtain ⟨rs, hΔEq, hΓ0Eq⟩ := hSplit
        have hA0Cl : A0.ClosedN (rs.length + 2) := by
          have := (IsDefEqCastB.closedN hcl hA).1
          rw [hΓ0Eq] at this; simpa [tail] using this
        have hΔ' : PrefixClosed (pre ++ A0 :: rs) 2 := by
          intro i hi
          have hi' : i < Δ.length := by rw [hΔEq]; simpa using hi
          have hlenEq : (pre ++ A0 :: rs).length = Δ.length := by rw [hΔEq]; simp
          rw [hlenEq]
          by_cases h1 : i < pre.length
          · have hgi : (pre ++ A0 :: rs)[i]'hi = Δ[i]'hi' := by
              have hL : (pre ++ A0 :: rs)[i]'hi = pre[i]'h1 := List.getElem_append_left h1
              have hR : Δ[i]'hi' = pre[i]'h1 := by
                subst hΔEq; exact List.getElem_append_left h1
              exact hL.trans hR.symm
            rw [hgi]; exact hΔ i hi'
          · by_cases h2 : i = pre.length
            · subst h2
              have hgi : (pre ++ A0 :: rs)[pre.length]'hi = A0 := by simp
              rw [hgi]
              have hlen2 : Δ.length - 1 - pre.length + 2 = rs.length + 2 := by
                rw [hΔEq]; simp
              rwa [hlen2]
            · have hgt : pre.length < i := by omega
              obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show i - pre.length ≠ 0 by omega)
              have hgi : (pre ++ A0 :: rs)[i]'hi = Δ[i]'hi' := by
                have hL : (pre ++ A0 :: rs)[i]'hi = (A0 :: rs)[i - pre.length]'(by
                    simp only [List.length_append, List.length_cons] at hi ⊢; omega) :=
                  List.getElem_append_right (Nat.le_of_lt hgt)
                have hR : Δ[i]'hi' = (A0' :: rs)[i - pre.length]'(by
                    rw [hΔEq] at hi'
                    simp only [List.length_append, List.length_cons] at hi' ⊢; omega) := by
                  subst hΔEq; exact List.getElem_append_right (Nat.le_of_lt hgt)
                rw [hL, hR]; simp only [hm, List.getElem_cons_succ]
              rw [hgi]; exact hΔ i hi'
        have hlenEq : (pre ++ A0 :: rs).length = Δ.length := by rw [hΔEq]; simp
        rw [← hlenEq]
        exact ihe (pre ++ A0 :: rs) hΔ' (by rw [hΓ0Eq, List.append_assoc, List.cons_append])
      · exfalso
        have hA0'Cl := (IsDefEqCastB.closedN hcl hA).2
        have h2 := congrArg (List.drop Δ.length) hΓ
        rw [List.drop_left, List.drop_append_of_le_length (Nat.le_of_not_lt hlt)] at h2
        cases hEq : pre.length - Δ.length with
        | zero =>
          have hpe : pre.length = Δ.length := by omega
          have hdrop : pre.drop Δ.length = [] := List.drop_eq_nil_of_le (Nat.le_of_eq hpe)
          rw [hdrop, List.nil_append] at h2; injection h2 with hA0' hΓ0
          rw [hA0', hΓ0] at hA0'Cl; simp [VExpr.ClosedN] at hA0'Cl
        | succ m =>
          cases m with
          | zero =>
            have hpe : pre.length = Δ.length + 1 := by omega
            cases hpd : pre.drop Δ.length with
            | nil => have : (pre.drop Δ.length).length = 0 := by simp [hpd]
                     simp only [List.length_drop] at this; omega
            | cons p0 ps =>
              have hps : ps = [] := by
                have : (pre.drop Δ.length).length = 1 := by simp [hpe]
                rw [hpd] at this; cases ps <;> simp at this ⊢
              subst hps; rw [hpd, List.cons_append, List.nil_append] at h2
              injection h2 with _ h2'; injection h2' with hA0' hΓ0
              rw [hA0', hΓ0] at hA0'Cl; simp [VExpr.ClosedN] at hA0'Cl
          | succ _ => omega
    | proj_coherence_prop _ _ _ _ _ _ _ _ _ _ _ _ _ _ hPT1 _ _ _ _ _ _ _ _ _ =>
      intro Δ _ hΓ; subst hΓ
      exact not_hasBadCodomain_of_closedN_le (by simp [tail]) (IsDefEqCastB.closedN hcl hPT1).1
    | proj_coherence_eqTy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hPT
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      intro Δ _ hΓ; subst hΓ
      exact not_hasBadCodomain_of_closedN_le (by simp [tail]) (IsDefEqCastB.closedN hcl hPT).1
  have h1 : InBound 1 := hIB.2.1
  have hA12 : IsDefEqCastB InBound bud env oc 0 v tail A1 A2 (.sort (.succ .zero)) :=
    .sortDF (l1 := .zero) (l2 := .max .zero .zero) trivial ⟨trivial, trivial⟩
      (fun _ => by simp [VLevel.eval]) h1
  have hA11 : HasTypeCastB InBound bud env oc 0 v tail A1 (.sort (.succ .zero)) :=
    .sortDF (l1 := .zero) (l2 := .zero) trivial trivial (fun _ => rfl) h1
  have hB1 : HasTypeCastB InBound bud env oc 0 v tail (.bvar 1)
      (.forallE (.sort (.succ .zero)) (.forallE (.app (.bvar 5) (.bvar 0)) (.sort .zero))) :=
    .bvar (.succ .zero)
  have hApp21 : IsDefEqCastB InBound bud env oc 0 v tail
      (.app (.bvar 1) A2) (.app (.bvar 1) A1) (.forallE (.app (.bvar 4) A2) (.sort .zero)) :=
    .appDF hB1 (.symm hA12)
  have hf1 : HasTypeCastB InBound bud env oc 0 v tail
      (.app (.bvar 1) A1) (.forallE (.app (.bvar 4) A2) (.sort .zero)) :=
    .trans (.symm hApp21) hApp21
  have hf2 : HasTypeCastB InBound bud env oc 0 v tail
      (.app (.bvar 1) A1) (.forallE (.app (.bvar 4) A1) (.sort .zero)) :=
    .appDF hB1 hA11
  have ha : HasTypeCastB InBound bud env oc 0 v tail (.bvar 0) (.app (.bvar 4) A2) := .bvar .zero
  have hBad := hPiTr hf2 hf1 ha
  exact hInv hBad [] (prefixClosed_nil 2) rfl ⟨Nat.le_refl 4, by simp [A1, A2]⟩

/-- **Necessity of `CtxWfCastB`/`CtxWf13`:** NONE of the 3 ill-formed contexts from
`obstruct_{hCast13,castBTypeTo13,piDomTransfer}_unguarded_false` satisfies `CtxWf13` /
`CtxWfCastB`! -/
theorem ctxWf_rejects_illformed_ctxs {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat} (hcl : env.Closed) :
    let A1 : VExpr := .sort .zero
    let A2 : VExpr := .sort (.max .zero .zero)
    ¬ CtxWf13 env 0 [.forallE A1 (.bvar 1)] ∧
    ¬ CtxWfCastB InBound bud env oc 0 v
        [.forallE (.forallE A2 (.bvar 3)) (.sort .zero), .forallE A1 (.bvar 2)] ∧
    ¬ CtxWfCastB InBound bud env oc 0 v
        [.app (.bvar 3) A2,
         .forallE (.sort (.succ .zero)) (.forallE (.app (.bvar 3) (.bvar 0)) (.sort .zero))] := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hc := ctxWf13_closedN hcl h 0 (by decide); simp [VExpr.ClosedN] at hc
  · have hc := ctxWfCastB_closedN hcl h 0 (by decide); simp [VExpr.ClosedN] at hc
  · have hc := ctxWfCastB_closedN hcl h 0 (by decide); simp [VExpr.ClosedN] at hc

/-! ## 3. Unconditional `DepthModel` `∀ ≠ Sort` Disjointness (`0` `CrMetaBaseWf`!) -/

/-- **Unconditional `∀ ≠ Sort` Disjointness from `DepthModel` (`0` `CrMetaBaseWf`!):**
In ANY `DEnvModel H bud env M`, no `IsDefEqCastB` derivation can equate `.forallE A B` with
`.sort w` at `.sort u`, because `dDepth (dPi _) = d + 1 ≠ 0 = dDepth (dSort _)`. -/
theorem pi_ne_sort_of_dEnvModel {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {v : Nat → Nat} {M : VName → List Nat → H.Val}
    (hcl : env.Closed) (hM : DEnvModel H bud env M)
    {U Γ A B w u}
    (hPiS : IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
      (.forallE A B) (.sort w) (.sort u)) : False := by
  obtain ⟨ρ, hρ⟩ := dCtxRel_exists H M v Γ
  have hVal := (dEval_sound H hcl hM hPiS hρ).1
  have hD := congrArg (dDepth H) hVal
  simp only [dEval, dDepth_dPi] at hD
  have hU0 : ∀ (k : Nat) (hk : InBound k), dDepth H (dU H k hk) = 0 := fun k hk => by
    cases k <;> simp [dU, dDepth_dType]
  have hSort0 : dDepth H (dSort H (w.eval v)) = 0 := by
    unfold dSort; split
    · exact hU0 _ _
    · exact dDepth_dType H false 0 _ _
  rw [hSort0] at hD
  exact Nat.succ_ne_zero _ hD

private theorem not_mem_rawPi_dDefault {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {A : H.Val} {B : H.Val → H.Val} (h : H.mem (dDefault H) (H.rawPi A B)) : False := by
  have hm : H.mem (H.singleton H.empty) (dDefault H) := H.mem_insert.mpr (Or.inl rfl)
  obtain ⟨a, _, z, _, hEq⟩ := (H.mem_rawPi.mp h).1 _ hm
  have ha : H.mem (H.singleton a) (H.singleton H.empty) := by
    rw [hEq]; exact H.mem_insert.mpr (Or.inl rfl)
  have hs : H.singleton a = H.empty := H.mem_singleton.mp ha
  exact H.not_mem_empty a (hs ▸ H.mem_singleton.mpr rfl)

private theorem not_mem_rawPi_dType_false {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {d : Nat} {car pt A : H.Val} {B : H.Val → H.Val}
    (hpt : H.mem pt car) (h : H.mem (dType H false d car pt) (H.rawPi A B)) : False := by
  let u := H.pair H.empty (H.natVal d)
  let v := H.pair car pt
  have hxEq : dType H false d car pt = H.pair u v := rfl
  rw [hxEq] at h
  have huMem : H.mem (H.singleton u) (H.pair u v) := H.mem_insert.mpr (Or.inl rfl)
  obtain ⟨a, _, z, _, huEq⟩ := (H.mem_rawPi.mp h).1 _ huMem
  have haEq : H.singleton a = u :=
    H.mem_singleton.mp (by rw [huEq]; exact H.mem_insert.mpr (Or.inl rfl))
  have h0Mem : H.mem (H.singleton H.empty) u := H.mem_insert.mpr (Or.inl rfl)
  have haVal : a = H.singleton H.empty := (H.mem_singleton.mp (haEq ▸ h0Mem)).symm
  have hdMem : H.mem (H.insert H.empty (H.singleton (H.natVal d))) u :=
    H.mem_insert.mpr (Or.inr (H.mem_singleton.mpr rfl))
  have hdEq : H.insert H.empty (H.singleton (H.natVal d)) = H.singleton H.empty := by
    rw [← haVal]; exact H.mem_singleton.mp (haEq ▸ hdMem)
  have hnd : H.natVal d = H.empty :=
    H.mem_singleton.mp (hdEq ▸ H.mem_insert.mpr (Or.inr (H.mem_singleton.mpr rfl)))
  have hu0 : u = H.pair H.empty H.empty := by simp only [u, hnd]
  have huSing : u = H.singleton (H.singleton H.empty) := by rw [← haVal, haEq]
  have huvMem : H.mem (H.insert u (H.singleton v)) (H.pair u v) :=
    H.mem_insert.mpr (Or.inr (H.mem_singleton.mpr rfl))
  obtain ⟨a', _, z', _, huvEq⟩ := (H.mem_rawPi.mp h).1 _ huvMem
  have hcarEmpty : ∀ (hvu : v = u), False := fun hvu => by
    rw [hu0] at hvu; exact H.not_mem_empty pt ((H.pair_inj hvu).1 ▸ hpt)
  have ha'In : H.mem (H.singleton a') (H.insert u (H.singleton v)) := by
    rw [huvEq]; exact H.mem_insert.mpr (Or.inl rfl)
  rcases H.mem_insert.mp ha'In with h1 | h1
  · have ha'Val : a' = H.singleton H.empty := by
      have hm : H.mem a' (H.singleton (H.singleton H.empty)) := by
        rw [← huSing, ← h1]; exact H.mem_singleton.mpr rfl
      exact H.mem_singleton.mp hm
    have hvIn : H.mem v (H.pair a' z') := by
      rw [← huvEq]; exact H.mem_insert.mpr (Or.inr (H.mem_singleton.mpr rfl))
    rcases H.mem_insert.mp hvIn with hv1 | hv1
    · exact hcarEmpty (hv1.trans h1)
    · have hv2 : v = H.insert a' (H.singleton z') := H.mem_singleton.mp hv1
      have ha'v : H.mem (H.singleton H.empty) (H.pair car pt) := by
        rw [← ha'Val]; change H.mem a' v; rw [hv2]; exact H.mem_insert.mpr (Or.inl rfl)
      rcases H.mem_insert.mp ha'v with hc1 | hc1
      · have hce : car = H.empty :=
          H.mem_singleton.mp (hc1 ▸ H.mem_singleton.mpr rfl)
        exact H.not_mem_empty pt (hce ▸ hpt)
      · have hc2 : H.singleton H.empty = H.insert car (H.singleton pt) := H.mem_singleton.mp hc1
        have hce : car = H.empty :=
          H.mem_singleton.mp (hc2.symm ▸ H.mem_insert.mpr (Or.inl rfl))
        exact H.not_mem_empty pt (hce ▸ hpt)
  · have h1' : H.singleton a' = v := H.mem_singleton.mp h1
    have hazIn : H.mem (H.insert a' (H.singleton z')) (H.insert u (H.singleton v)) := by
      rw [huvEq]; exact H.mem_insert.mpr (Or.inr (H.mem_singleton.mpr rfl))
    rcases H.mem_insert.mp hazIn with haz1 | haz1
    · have ha'u : H.mem a' (H.singleton (H.singleton H.empty)) := by
        rw [← huSing, ← haz1]; exact H.mem_insert.mpr (Or.inl rfl)
      have ha'Val : a' = H.singleton H.empty := H.mem_singleton.mp ha'u
      exact hcarEmpty (h1'.symm.trans (by rw [ha'Val, huSing]))
    · have haz2 : H.insert a' (H.singleton z') = H.singleton a' :=
        (H.mem_singleton.mp haz1).trans h1'.symm
      have huIn : H.mem u (H.pair a' z') := by
        rw [← huvEq]; exact H.mem_insert.mpr (Or.inl rfl)
      rcases H.mem_insert.mp huIn with hu1 | hu1
      · exact hcarEmpty (h1'.symm.trans hu1.symm)
      · exact hcarEmpty (h1'.symm.trans ((H.mem_singleton.mp hu1).trans haz2).symm)

/-- **Unconditional `pi_sort_disj` for all non-`Prop` / out-of-bound sorts (`0` `CrMetaBaseWf`!):**
Directly from `DEnvModel` alone, no term `e` can simultaneously inhabit `.forallE A B` and
`.sort w` whenever `w.eval v ≠ 0` or `¬ InBound (w.eval v)`! -/
theorem pi_sort_disj_pos_of_dEnvModel {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {v : Nat → Nat} {M : VName → List Nat → H.Val}
    (hcl : env.Closed) (hM : DEnvModel H bud env M)
    {U Γ e A B w}
    (hw : w.eval v ≠ 0 ∨ ¬ InBound (w.eval v))
    (h1 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.forallE A B))
    (h2 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.sort w)) : False := by
  obtain ⟨ρ, hρ⟩ := dCtxRel_exists H M v Γ
  have hmPi := (dEval_sound H hcl hM h1 hρ).2
  have hmSort := (dEval_sound H hcl hM h2 hρ).2
  dsimp only [dEval] at hmPi hmSort
  by_cases hp : ∀ x, H.mem x (effCar H (dEval H M v ρ A)) →
      effIsProp H (dEval H M v (x :: ρ) B)
  · have hCarPi : effCar H (dPi H (dEval H M v ρ A) (fun x => dEval H M v (x :: ρ) B)) =
        H.singleton H.empty := by
      unfold dPi; rw [ite_eq_left hp]; exact effCar_dProp H _
    rw [hCarPi] at hmPi
    have hxE : dEval H M v ρ e = H.empty := H.mem_singleton.mp hmPi
    rw [hxE] at hmSort
    unfold dSort at hmSort
    split at hmSort
    · next hb =>
      exact not_mem_empty_effCar H (fun ⟨_, hisP⟩ => by
        generalize w.eval v = k at hb hisP
        cases k with
        | zero => exact Bool.noConfusion ((dIsProp_dType H false 0 _ _).mp hisP)
        | succ m => exact Bool.noConfusion ((dIsProp_dType H false 0 _ _).mp hisP)) hmSort
    · have hCarU : effCar H (dUnit H) = H.singleton (dDefault H) :=
        effCar_dType H (isDType_dUnit H)
      rw [hCarU] at hmSort
      exact dDefault_ne_empty H (H.mem_singleton.mp hmSort).symm
  · have hCarPi : effCar H (dPi H (dEval H M v ρ A) (fun x => dEval H M v (x :: ρ) B)) =
        H.rawPi (effCar H (dEval H M v ρ A)) (fun x => effCar H (dEval H M v (x :: ρ) B)) := by
      rw [effCar_dPi]; unfold dPi; rw [ite_eq_right hp, dCar_dType]
    rw [hCarPi] at hmPi
    unfold dSort at hmSort
    split at hmSort
    · next hb =>
      have hne0 : w.eval v ≠ 0 := hw.elim id (fun h => absurd hb h)
      generalize w.eval v = k at hb hne0 hmSort
      cases k with
      | zero => exact hne0 rfl
      | succ m =>
        rw [effCar_dU H (m + 1) hb] at hmSort
        obtain ⟨_, ⟨isP, d, car, pt, hEq, hpt, _, _⟩, hnotP, _⟩ := H.mem_sep.mp hmSort
        cases isP with
        | true =>
          exact hnotP (hEq ▸ (dIsProp_dType H true d car pt).mpr rfl)
        | false =>
          rw [hEq] at hmPi
          exact not_mem_rawPi_dType_false H hpt hmPi
    · have hCarU : effCar H (dUnit H) = H.singleton (dDefault H) :=
        effCar_dType H (isDType_dUnit H)
      rw [hCarU] at hmSort
      rw [H.mem_singleton.mp hmSort] at hmPi
      exact not_mem_rawPi_dDefault H hmPi

/-! ## 4. `CtxWfCastB`-Guarded CR Interfaces & Minimal 4-Field `CrMetaBaseWf` -/

/-- `CtxWfCastB`-guarded 19-to-13 type-level embedding (`CastBTypeTo13Wf`). -/
@[expose] def CastBTypeTo13Wf (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (v : Nat → Nat) : Prop :=
  ∀ {U Γ A1 A2 u},
    CtxWfCastB InBound bud env oc U v Γ → InBound (u.eval v) →
    IsDefEqCastB InBound bud env oc U v Γ A1 A2 (.sort u) →
    env.IsDefEq U Γ A1 A2 (.sort u)

/-- `CtxWfCastB`-guarded Pi-domain transfer (`PiDomTransferCastBWf`). -/
@[expose] def PiDomTransferCastBWf (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (v : Nat → Nat) : Prop :=
  ∀ {U Γ f A1 B1 A2 B2 a},
    CtxWfCastB InBound bud env oc U v Γ →
    HasTypeCastB InBound bud env oc U v Γ f (.forallE A1 B1) →
    HasTypeCastB InBound bud env oc U v Γ f (.forallE A2 B2) →
    HasTypeCastB InBound bud env oc U v Γ a A1 →
    HasTypeCastB InBound bud env oc U v Γ a A2

/-- `CtxWfCastB`-guarded one-step beta soundness (`BetaOneSoundCastBWf`). -/
@[expose] def BetaOneSoundCastBWf (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (v : Nat → Nat) : Prop :=
  ∀ {lps : List LkName} {Δ : VLCtx} {D body a A : VExpr},
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (.app (.lam D body) a) A →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx (.app (.lam D body) a) (body.inst a 0) A

/-- `CtxWfCastB`-guarded uninhabited locally-closed strengthening (`StrengthenLcUninhWf`). -/
@[expose] def StrengthenLcUninhWf (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) (v : Nat → Nat) : Prop :=
  ∀ {lps : List LkName} {Δ : VLCtx} {A : VExpr} {e : LkExpr} {e' T : VExpr},
    CtxWfCastB InBound bud env oc lps.length v (A :: Δ.toVCtx) →
    lkExprLC e →
    (¬ (lkExprNoLetProj e ∧ ∃ a, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a A)) →
    TrExprS env lkenv lps (Δ.pushLam none A) e e' →
    HasTypeCastB InBound bud env oc lps.length v (A :: Δ.toVCtx) e' T →
    ∃ e0' T0, TrExprS env lkenv lps Δ e e0' ∧
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e0' T0 ∧
      IsDefEqCastB InBound bud env oc lps.length v (A :: Δ.toVCtx) e' (e0'.liftN 1 0) T

/-- `CtxWfCastB`-guarded spine/head-CR bundle (`WhnfRecSpineMetaCastBWf`). -/
structure WhnfRecSpineMetaCastBWf (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) (v : Nat → Nat) : Prop where
  pi_dom_transfer : PiDomTransferCastBWf InBound bud env oc v
  lam_inv : ∀ {U Γ A b T},
    HasTypeCastB InBound bud env oc U v Γ (.lam A b) T →
    ∃ uA B, InBound (uA.eval v) ∧
      HasTypeCastB InBound bud env oc U v Γ A (.sort uA) ∧
      HasTypeCastB InBound bud env oc U v (A :: Γ) b B
  pi_sort_disj : ∀ {U Γ e A B w},
    CtxWfCastB InBound bud env oc U v Γ →
    HasTypeCastB InBound bud env oc U v Γ e (.forallE A B) →
    HasTypeCastB InBound bud env oc U v Γ e (.sort w) → False
  pi_ind_disj : ∀ {U Γ e A B I ls args},
    CtxWfCastB InBound bud env oc U v Γ →
    (∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
      (decl.types[d]'hd).name = I ∧
      env.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) →
    HasTypeCastB InBound bud env oc U v Γ e (.forallE A B) →
    HasTypeCastB InBound bud env oc U v Γ e (VExpr.apps (.const I ls) args) → False
  sort_ind_disj : ∀ {U Γ u' I ls args},
    CtxWfCastB InBound bud env oc U v Γ →
    (∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
      (decl.types[d]'hd).name = I ∧
      env.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) →
    HasTypeCastB InBound bud env oc U v Γ (.sort u') (VExpr.apps (.const I ls) args) → False
  quot_inj : ∀ {U Γ x u1 u2 α1 α2 r1 r2},
    CtxWfCastB InBound bud env oc U v Γ → QuotInitialized env →
    HasTypeCastB InBound bud env oc U v Γ α1 (.sort u1) →
    HasTypeCastB InBound bud env oc U v Γ r1
      (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero))) →
    HasTypeCastB InBound bud env oc U v Γ α2 (.sort u2) →
    HasTypeCastB InBound bud env oc U v Γ r2
      (.forallE α2 (.forallE (α2.liftN 1 0) (.sort .zero))) →
    HasTypeCastB InBound bud env oc U v Γ x (VExpr.apps (.const vNameQuot [u1]) [α1, r1]) →
    HasTypeCastB InBound bud env oc U v Γ x (VExpr.apps (.const vNameQuot [u2]) [α2, r2]) →
    u1.Equiv u2 ∧
    IsDefEqCastB InBound bud env oc U v Γ α1 α2 (.sort u1) ∧
    IsDefEqCastB InBound bud env oc U v Γ r1 r2
      (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero)))
  ind_inj : ∀ {U Γ x} {decl : VInductDecl} {d : Nat} {hd : d < decl.types.length}
      {us1 us2 ps1 ps2 idxs1 idxs2},
    let it := decl.types[d]'hd
    CtxWfCastB InBound bud env oc U v Γ →
    (∀ df ∈ decl.allDefEqs, env.defeqs df) →
    env.constants it.name = some ⟨decl.uvars, decl.indTypeExpr it⟩ →
    (hP1 : ps1.length = decl.numParams) → (hI1 : idxs1.length = it.indices.length) →
    (hP2 : ps2.length = decl.numParams) → (hI2 : idxs2.length = it.indices.length) →
    (∀ (i : Nat) (hi : i < ps1.length), ∃ T, HasTypeCastB InBound bud env oc U v Γ (ps1[i]'hi) T) →
    (∀ (j : Nat) (hj : j < idxs1.length),
      ∃ T, HasTypeCastB InBound bud env oc U v Γ (idxs1[j]'hj) T) →
    HasTypeCastB InBound bud env oc U v Γ x (VExpr.apps (.const it.name us1) (ps1 ++ idxs1)) →
    HasTypeCastB InBound bud env oc U v Γ x (VExpr.apps (.const it.name us2) (ps2 ++ idxs2)) →
    VLevel.ListEquiv us1 us2 ∧
    (∀ (i : Nat) (hi : i < ps1.length),
      ∃ T, IsDefEqCastB InBound bud env oc U v Γ (ps1[i]'hi) (ps2[i]'(by omega)) T) ∧
    (∀ (j : Nat) (hj : j < idxs1.length),
      ∃ T, IsDefEqCastB InBound bud env oc U v Γ (idxs1[j]'hj) (idxs2[j]'(by omega)) T)
  eta_trProj_bridge : ∀ {lps Δ} {ivVal : LkInductiveVal} {decl : VInductDecl} {it : VInductType}
      {c : VInductCtor} {ctorNm : LkName} {cv : LkConstructorVal} {us us' argVs eE e'},
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
    lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) →
    decl.types = [it] → it.name = lkNameToVName ivVal.toConstantVal.name →
    it.ctors = [c] → decl.isNonRecStruct = true → decl.largeElim = true →
    ivVal.ctors = [ctorNm] → lkenv.find? ctorNm = some (.ctorInfo cv) →
    lkLevelsToVLevels lps us = some us' →
    argVs.length = cv.numParams →
    TrExprCohSub InBound bud env oc lkenv lps v Δ eE →
    TrExprS env lkenv lps Δ eE e' →
    (∃ w, InBound (w.eval v) ∧ HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
      (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs) (.sort w)) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e'
      (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs) →
    let fieldVs := mkStructProjs it.name c.fields c.fieldSorts argVs us' e' c.fields.length
    ∀ (i : Nat) (hi : i < c.fields.length),
      TrExprS env lkenv lps Δ (.proj ivVal.toConstantVal.name i eE)
        (fieldVs[i]'(by
          have hlen : ∀ n,
              (mkStructProjs it.name c.fields c.fieldSorts argVs us' e' n).length = n := by
            intro n; induction n with | zero => rfl | succ m ih => simp [mkStructProjs, ih]
          rw [hlen]; exact hi)) ∧
      ∀ e1' e2' eTy1 eTy2 p1 p2 pTy1 pTy2,
        TrExprS env lkenv lps Δ eE e1' → TrExprS env lkenv lps Δ eE e2' →
        TrProj env lkenv lps.length Δ.toVCtx ivVal.toConstantVal.name i e1' eTy1 p1 pTy1 →
        TrProj env lkenv lps.length Δ.toVCtx ivVal.toConstantVal.name i e2' eTy2 p2 pTy2 →
        TrProjCohB InBound bud env oc lps.length v Δ.toVCtx Δ.toVCtx
          ivVal.toConstantVal.name i e1' e2' eTy1 p1 p2 pTy1 pTy2

/-- **Minimal 4-Field Non-Vacuous `CtxWfCastB`-Guarded CR Core (`CrMetaBaseWf`):**
100% guarded by `CtxWfCastB` / `CtxWf13` — immune to BOTH the `Sort 8` ceiling on
`λ (_ : Sort 7), Sort 7` (`crMetaBaseWf_immune_p0_1_sort7_lam`) AND all 3 ill-formed-`Γ`
counterexamples (`ctxWf_rejects_illformed_ctxs`)! -/
structure CrMetaBaseWf (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (v : Nat → Nat) : Prop where
  castB_type_to_13 : CastBTypeTo13Wf InBound bud env (fun _ _ _ _ _ _ => False) v
  pi_dom_transfer : PiDomTransferCastBWf InBound bud env (fun _ _ _ _ _ _ => False) v
  head_cr :
    (∀ {U Γ e A B w},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ →
      w.eval v = 0 →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.forallE A B) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.sort w) →
      ∃ u, InBound (u.eval v) ∧
        IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
          (.forallE A B) (.sort w) (.sort u)) ∧
    (∀ {U Γ e A B I ls args},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ →
      (∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        (decl.types[d]'hd).name = I ∧
        env.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.forallE A B) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e
        (VExpr.apps (.const I ls) args) → False) ∧
    (∀ {U Γ u' I ls args},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ →
      (∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        (decl.types[d]'hd).name = I ∧
        env.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (.sort u')
        (VExpr.apps (.const I ls) args) → False) ∧
    (∀ {U Γ x u1 u2 α1 α2 r1 r2},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ →
      QuotInitialized env →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ α1 (.sort u1) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ r1
        (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero))) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ α2 (.sort u2) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ r2
        (.forallE α2 (.forallE (α2.liftN 1 0) (.sort .zero))) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
        (VExpr.apps (.const vNameQuot [u1]) [α1, r1]) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
        (VExpr.apps (.const vNameQuot [u2]) [α2, r2]) →
      u1.Equiv u2 ∧
      IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ α1 α2 (.sort u1) ∧
      IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ r1 r2
        (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero)))) ∧
    (∀ {U Γ x} {decl : VInductDecl} {d : Nat} {hd : d < decl.types.length}
        {us1 us2 ps1 ps2 idxs1 idxs2},
      let it := decl.types[d]'hd
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ →
      (∀ df ∈ decl.allDefEqs, env.defeqs df) →
      env.constants it.name = some ⟨decl.uvars, decl.indTypeExpr it⟩ →
      (hP1 : ps1.length = decl.numParams) → (hI1 : idxs1.length = it.indices.length) →
      (hP2 : ps2.length = decl.numParams) → (hI2 : idxs2.length = it.indices.length) →
      (∀ (i : Nat) (hi : i < ps1.length),
        ∃ T, HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (ps1[i]'hi) T) →
      (∀ (j : Nat) (hj : j < idxs1.length),
        ∃ T, HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (idxs1[j]'hj) T) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
        (VExpr.apps (.const it.name us1) (ps1 ++ idxs1)) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
        (VExpr.apps (.const it.name us2) (ps2 ++ idxs2)) →
      VLevel.ListEquiv us1 us2 ∧
      (∀ (i : Nat) (hi : i < ps1.length),
        ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
          (ps1[i]'hi) (ps2[i]'(by omega)) T) ∧
      (∀ (j : Nat) (hj : j < idxs1.length),
        ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
          (idxs1[j]'hj) (idxs2[j]'(by omega)) T))
  ctx_strengthen :
    (∀ {U Γ A e0 T},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v (A :: Γ) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v (A :: Γ) (e0.liftN 1 0) T →
      ∃ T0, HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e0 T0) ∧
    (∀ {U Γ A pre pre' e0 T0},
      CtxWf13 env U (A :: Γ) →
      CtxLift pre.length 1 (pre ++ Γ) (pre' ++ A :: Γ) →
      env.HasType U (pre' ++ A :: Γ) (e0.liftN 1 pre.length) (T0.liftN 1 pre.length) →
      env.HasType U (pre ++ Γ) e0 T0)

/-- **Immunity Witness against `P0-1` (`Sort 8` ceiling on `λ (_ : Sort 7), Sort 7`, `Γ = []`):**
On well-formed `Γ = []` (`CtxWfCastB.nil`), `e := .lam (.sort l7) (.sort l7)` admits two distinct
types at `Sort 9`, yet its `PiDomTransferCastBWf` instance holds unconditionally inside `Sort 0..8`!
-/
theorem crMetaBaseWf_immune_p0_1_sort7_lam :
    let l7 : VLevel := .succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
    let l8 : VLevel := .succ l7
    let e : VExpr := .lam (.sort l7) (.sort l7)
    CtxWfCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [] ∧
    HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False) 0 (fun _ => 0)
      [] e (.forallE (.sort l7) (.sort l8)) ∧
    HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False) 0 (fun _ => 0)
      [] e (.forallE (.sort (.max .zero l7)) (.sort l8)) ∧
    (∀ a,
      HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False) 0 (fun _ => 0)
        [] a (.sort l7) →
      HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False) 0 (fun _ => 0)
        [] a (.sort (.max .zero l7))) := by
  let l7 : VLevel := .succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
  let l8 : VLevel := .succ l7
  have h8 : InBound8 (l8.eval (fun _ => 0)) := by simp [InBound8, l8, l7, VLevel.eval]
  have hDom1 : HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      0 (fun _ => 0) [] (.sort l7) (.sort l8) :=
    .sortDF (by simp [l7, VLevel.WF]) (by simp [l7, VLevel.WF]) (VLevel.equiv_refl _) h8
  have hDom12 : IsDefEqCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      0 (fun _ => 0) [] (.sort l7) (.sort (.max .zero l7)) (.sort l8) :=
    .sortDF (by simp [l7, VLevel.WF]) (by simp [l7, VLevel.WF])
      (fun _ => by simp [l7, VLevel.eval]) h8
  have hBody : HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      0 (fun _ => 0) [.sort l7] (.sort l7) (.sort l8) :=
    .sortDF (by simp [l7, VLevel.WF]) (by simp [l7, VLevel.WF]) (VLevel.equiv_refl _) h8
  have hT1 : HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      0 (fun _ => 0) [] (.lam (.sort l7) (.sort l7)) (.forallE (.sort l7) (.sort l8)) :=
    .lamDF h8 hDom1 hBody
  have hDom2 : HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      0 (fun _ => 0) [] (.sort (.max .zero l7)) (.sort l8) := .trans (.symm hDom12) hDom12
  have hBody2 : HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      0 (fun _ => 0) [.sort (.max .zero l7)] (.sort l7) (.sort l8) :=
    .sortDF (by simp [l7, VLevel.WF]) (by simp [l7, VLevel.WF]) (VLevel.equiv_refl _) h8
  have hEq21 : IsDefEqCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      0 (fun _ => 0) [] (.lam (.sort (.max .zero l7)) (.sort l7)) (.lam (.sort l7) (.sort l7))
      (.forallE (.sort (.max .zero l7)) (.sort l8)) :=
    .lam_congr_dom h8 (.symm hDom12) (.lamDF h8 hDom2 hBody2)
  have hT2 : HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      0 (fun _ => 0) [] (.lam (.sort l7) (.sort l7))
      (.forallE (.sort (.max .zero l7)) (.sort l8)) :=
    .trans (.symm hEq21) hEq21
  exact ⟨.nil, hT1, hT2, fun _ ha => .defeq h8 hDom12 ha⟩

theorem CrMetaBaseWf.to_castBTypeTo13Wf {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {v : Nat → Nat} (C : CrMetaBaseWf InBound bud env v) :
    CastBTypeTo13Wf InBound bud env (fun _ _ _ _ _ _ => False) v :=
  C.castB_type_to_13

theorem CrMetaBaseWf.to_piDomTransferWf {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {v : Nat → Nat} (C : CrMetaBaseWf InBound bud env v) :
    PiDomTransferCastBWf InBound bud env (fun _ _ _ _ _ _ => False) v :=
  C.pi_dom_transfer

theorem CrMetaBaseWf.ctxWfCastB_to_ctxWf13 {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {v : Nat → Nat} (C : CrMetaBaseWf InBound bud env v) {U : Nat} :
    ∀ {Γ : List VExpr},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ → CtxWf13 env U Γ
  | [], .nil => .nil
  | _ :: _, .cons hWf hBu hA =>
    .cons (C.ctxWfCastB_to_ctxWf13 hWf) (C.castB_type_to_13 hWf hBu hA)

theorem CrMetaBaseWf.pi_sort_disj_of_dEnvModel {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {v : Nat → Nat} {M : VName → List Nat → H.Val}
    (hcl : env.Closed) (hM : DEnvModel H bud env M) (C : CrMetaBaseWf InBound bud env v)
    {U Γ e A B w}
    (hWf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (h1 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.forallE A B))
    (h2 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.sort w)) : False := by
  by_cases hw0 : w.eval v = 0
  · obtain ⟨_, _, hPiS⟩ := C.head_cr.1 hWf hw0 h1 h2
    exact pi_ne_sort_of_dEnvModel H hcl hM hPiS
  · exact pi_sort_disj_pos_of_dEnvModel H hcl hM (Or.inl hw0) h1 h2

theorem CrMetaBaseWf.to_succArgWf {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {v : Nat → Nat} (hcl : env.Closed)
    (hApp : DefEqsAppInvCastB InBound bud env (fun _ _ _ _ _ _ => False))
    (hConst : DefEqsConstInvB bud env) (hNat : StdNatPreludeOk bud env)
    (C : CrMetaBaseWf InBound bud env v)
    {U Γ a A}
    (hWf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (h : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (.app vNatSucc a) A) :
    HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ a (.const vNameNat []) := by
  obtain ⟨T1, T2, hf, ha⟩ := isDefEqCastB_app_inv hcl hApp (fun hc => False.elim hc) h
  obtain ⟨_, hsc, _, _⟩ := isDefEqCastB_const_inv hConst hf
  have hne : env.constants vNameNatSucc ≠ none := by simp [hsc]
  obtain ⟨_, _, _, _, hS, hokS⟩ := hNat (Or.inr (Or.inr hne))
  have hfNat : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ vNatSucc
      (.forallE (.const vNameNat []) (.const vNameNat [])) :=
    .constDF hS rfl rfl (fun _ hm => nomatch hm) (fun _ hm => nomatch hm) .nil hokS
  exact C.pi_dom_transfer hWf hf hfNat ha

theorem CrMetaBaseWf.to_betaOneWf {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {v : Nat → Nat} (hcl : env.Closed)
    (hApp : DefEqsAppInvCastB InBound bud env (fun _ _ _ _ _ _ => False))
    (hLam : DefEqsLamInvCastB InBound bud env (fun _ _ _ _ _ _ => False))
    (C : CrMetaBaseWf InBound bud env v) :
    BetaOneSoundCastBWf InBound bud env (fun _ _ _ _ _ _ => False) v := by
  intro lps Δ D body a A hWf hT
  obtain ⟨T1, T2, hf, ha⟩ := isDefEqCastB_app_inv hcl hApp (fun hc => False.elim hc) hT
  obtain ⟨uD, B, hBuD, hDSort, hBody⟩ := isDefEqCastB_lam_inv hcl hLam (fun hc => False.elim hc) hf
  have haD := C.pi_dom_transfer hWf hf (.lamDF hBuD hDSort hBody) ha
  exact .defeq_cast (.beta hBuD hDSort hBody haD) hT

private theorem isDefEqCastB_peel_foralls_lt_of_piDomWf {InBound bud env v}
    (hcl : env.Closed) (hApp : DefEqsAppInvCastB InBound bud env (fun _ _ _ _ _ _ => False))
    (hPiTr : PiDomTransferCastBWf InBound bud env (fun _ _ _ _ _ _ => False) v)
    {U Γ} (hWf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ) :
    ∀ {args : List VExpr} {f : VExpr} {doms : List VExpr} {body T : VExpr},
      args.length < doms.length →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ f (VExpr.foralls doms body) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (VExpr.apps f args) T →
      ∃ D' R', HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
        (VExpr.apps f args) (.forallE D' R')
  | [], f, [], _, _, hlt, _, _ => absurd hlt (Nat.not_lt_zero _)
  | [], f, D :: rs, body, _, _, hf, _ => ⟨D, VExpr.foralls rs body, hf⟩
  | a :: as, f, [], _, _, hlt, _, _ => absurd hlt (Nat.not_lt_zero _)
  | a :: as, f, D :: rs, body, T, hlt, hf, hApps => by
    simp only [VExpr.apps, List.foldl_cons] at hApps
    obtain ⟨_, hFa⟩ := isDefEqCastB_apps_head_inv hcl hApp (fun hc => False.elim hc) hApps
    obtain ⟨T1, T2, hf1, ha1⟩ := isDefEqCastB_app_inv hcl hApp (fun hc => False.elim hc) hFa
    have haD := hPiTr hWf hf1 hf ha1
    have hFaTy : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (.app f a)
        (VExpr.foralls (rs.mapIdx (fun i d => d.inst a (0 + i)))
          (body.inst a (0 + rs.length))) := by
      have h1 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (.app f a)
          ((VExpr.foralls rs body).inst a 0) := .appDF hf haD
      simpa only [vExpr_foralls_inst] using h1
    have hlt' : as.length < (rs.mapIdx (fun i d => d.inst a (0 + i))).length := by
      simp only [List.length_mapIdx]; simp only [List.length_cons] at hlt; omega
    exact isDefEqCastB_peel_foralls_lt_of_piDomWf hcl hApp hPiTr hWf (args := as) (f := .app f a)
      hlt' hFaTy hApps

theorem CrMetaBaseWf.to_whnfRecSpineWf {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {v : Nat → Nat}
    {M : VName → List Nat → H.Val}
    (hcl : env.Closed)
    (hApp : DefEqsAppInvCastB InBound bud env (fun _ _ _ _ _ _ => False))
    (hConst : DefEqsConstInvB bud env)
    (hLam : DefEqsLamInvCastB InBound bud env (fun _ _ _ _ _ _ => False))
    (hM : DEnvModel H bud env M)
    (hRecWf : LkEnvRecWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hNZI : NoZeroIndexOneCtor lkenv)
    (C : CrMetaBaseWf InBound bud env v) :
    WhnfRecSpineMetaCastBWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v where
  pi_dom_transfer := C.pi_dom_transfer
  lam_inv := fun h => isDefEqCastB_lam_inv hcl hLam (fun hc => False.elim hc) h
  pi_sort_disj := fun hWf h1 h2 => C.pi_sort_disj_of_dEnvModel H hcl hM hWf h1 h2
  pi_ind_disj := C.head_cr.2.1
  sort_ind_disj := C.head_cr.2.2.1
  quot_inj := C.head_cr.2.2.2.1
  ind_inj := C.head_cr.2.2.2.2
  eta_trProj_bridge := fun {lps Δ ivVal decl it c ctorNm cv us us' argVs eE e'}
      hWf hFind _ _ _ _ _ hCtors hFindC _ hArgLen _ _ hSortApp _ _ _ => by
    exfalso
    obtain ⟨w, _, hAppSort⟩ := hSortApp
    obtain ⟨decl0, d0, hd0, _, hNm0, hNp0, hNi0, _, hCtLen0, _, _, _, hIndC0, _, _, hCt0⟩ :=
      hRecWf.induct_corr hFind
    have hPos : 0 < (decl0.types[d0]'hd0).indices.length := by
      rw [← hNi0]; exact hNZI _ _ _ hFind hCtors
    have hci0 : 0 < (decl0.types[d0]'hd0).ctors.length := by
      rw [← hCtLen0, hCtors]; exact Nat.zero_lt_one
    have hci0' : 0 < ivVal.ctors.length := by rw [hCtors]; exact Nat.zero_lt_one
    obtain ⟨cv0, hFindC0, _, _, hCvNp0, _, _⟩ := hCt0 0 hci0 hci0'
    simp only [hCtors, List.getElem_cons_zero] at hFindC0
    rw [hFindC] at hFindC0; injection hFindC0 with h1; injection h1 with h2; subst h2
    obtain ⟨_, hHdT⟩ := isDefEqCastB_apps_head_inv hcl hApp (fun hc => False.elim hc) hAppSort
    obtain ⟨ci, hci, hUsLen, hOkC⟩ := isDefEqCastB_const_inv hConst hHdT
    rw [hNm0] at hci hAppSort hOkC; rw [hIndC0] at hci; injection hci with hciEq; subst hciEq
    have hUsWf := (isDefEqCastB_levelWF hHdT).1
    have hConstT : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx
        (.const (decl0.types[d0]'hd0).name us')
        ((decl0.indTypeExpr (decl0.types[d0]'hd0)).instL us') :=
      .constDF hIndC0 hUsLen hUsLen hUsWf hUsWf (VLevel.listEquiv_refl _) hOkC
    unfold VInductDecl.indTypeExpr at hConstT; rw [vExpr_foralls_instL] at hConstT
    have hLt : argVs.length <
        ((decl0.params ++ (decl0.types[d0]'hd0).indices).map (·.instL us')).length := by
      simp only [List.length_map, List.length_append]
      rw [hArgLen, hCvNp0]; unfold VInductDecl.numParams; omega
    obtain ⟨D', R', hPiT⟩ := isDefEqCastB_peel_foralls_lt_of_piDomWf hcl hApp
      C.pi_dom_transfer hWf hLt hConstT hAppSort
    exact C.pi_sort_disj_of_dEnvModel H hcl hM hWf hPiT hAppSort

private def liftPreDeclP (k : Nat) : VLocalDecl → VLocalDecl
  | .vlam B => .vlam (B.liftN 1 k)
  | .vlet T V => .vlet (T.liftN 1 k) (V.liftN 1 k)

private def liftPreP : List (Option LkName × VLocalDecl) → List (Option LkName × VLocalDecl)
  | [] => []
  | (o, d) :: rs => (o, liftPreDeclP (vLCtxToVCtx rs).length d) :: liftPreP rs

private theorem vLCtxToVCtx_append_p :
    ∀ (pre rest : List (Option LkName × VLocalDecl)),
      vLCtxToVCtx (pre ++ rest) = vLCtxToVCtx pre ++ vLCtxToVCtx rest
  | [], _ => rfl
  | (_, .vlam _) :: rs, rest => by simp [vLCtxToVCtx, vLCtxToVCtx_append_p rs rest]
  | (_, .vlet _ _) :: rs, rest => by simp [vLCtxToVCtx, vLCtxToVCtx_append_p rs rest]

private theorem vLCtxToVCtx_liftPre_ctxLift (A : VExpr) (rest : List (Option LkName × VLocalDecl)) :
    ∀ pre0 : List (Option LkName × VLocalDecl),
      CtxLift (vLCtxToVCtx pre0).length 1 (vLCtxToVCtx (pre0 ++ rest))
        (vLCtxToVCtx (liftPreP pre0 ++ (none, .vlam A) :: rest))
  | [] => by simpa [liftPreP, vLCtxToVCtx] using CtxLift.zero (Δ := [A]) (Γ := vLCtxToVCtx rest) rfl
  | (_, .vlam B) :: rs => by
      simp only [liftPreP, liftPreDeclP, List.cons_append, vLCtxToVCtx, List.length_cons]
      exact .succ (vLCtxToVCtx_liftPre_ctxLift A rest rs)
  | (_, .vlet _ _) :: rs => by
      simp only [liftPreP, liftPreDeclP, List.cons_append, vLCtxToVCtx]
      exact vLCtxToVCtx_liftPre_ctxLift A rest rs

private theorem vLCtxLookupBVar_liftPre_drop (A : VExpr)
    (rest : List (Option LkName × VLocalDecl)) :
    ∀ (pre0 : List (Option LkName × VLocalDecl)) (i : Nat) (x' : VExpr),
      i ≠ pre0.length →
      vLCtxLookupBVar (liftPreP pre0 ++ (none, .vlam A) :: rest) i = some x' →
      ∃ x0', vLCtxLookupBVar (pre0 ++ rest) (if i < pre0.length then i else i - 1) = some x0' ∧
        x' = x0'.liftN 1 (vLCtxToVCtx pre0).length
  | [], i, x', hne, hlu => by
      cases i with
      | zero => exact absurd rfl hne
      | succ k =>
        simp only [liftPreP, List.nil_append, vLCtxLookupBVar, Option.map_eq_some_iff] at hlu
        obtain ⟨x0, hx0, rfl⟩ := hlu
        exact ⟨x0, by simpa [vLCtxToVCtx] using hx0, rfl⟩
  | (_, .vlam B) :: rs, i, x', hne, hlu => by
      cases i with
      | zero =>
        simp only [liftPreP, liftPreDeclP, List.cons_append, vLCtxLookupBVar,
          Option.some.injEq] at hlu
        subst hlu
        exact ⟨.bvar 0, by simp [vLCtxLookupBVar], by simp [vLCtxToVCtx, VExpr.liftN]⟩
      | succ k =>
        simp only [liftPreP, liftPreDeclP, List.cons_append, vLCtxLookupBVar,
          Option.map_eq_some_iff] at hlu
        obtain ⟨y', hy', rfl⟩ := hlu
        have hkne : k ≠ rs.length := fun h => hne (by simp [h])
        obtain ⟨y0, hy0, rfl⟩ := vLCtxLookupBVar_liftPre_drop A rest rs k y' hkne hy'
        by_cases hklt : k < rs.length
        · have h1 : k + 1 < rs.length + 1 := by omega
          rw [ite_eq_left hklt] at hy0
          refine ⟨y0.liftN 1 0, by simp [List.length_cons, h1, vLCtxLookupBVar, hy0], ?_⟩
          have hc := VExpr.liftN_liftN_comm y0 1 1 0 (vLCtxToVCtx rs).length (Nat.zero_le _)
          simpa [vLCtxToVCtx, Nat.add_comm] using hc.symm
        · have h1 : ¬ (k + 1 < rs.length + 1) := by omega
          rw [ite_eq_right hklt] at hy0
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
          subst hm
          have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
          rw [hsub] at hy0
          refine ⟨y0.liftN 1 0, ?_, ?_⟩
          · simp only [List.length_cons, h1, ↓reduceIte, Nat.add_sub_cancel, List.cons_append,
              vLCtxLookupBVar, hy0, Option.map_some]
          · have hc := VExpr.liftN_liftN_comm y0 1 1 0 (vLCtxToVCtx rs).length (Nat.zero_le _)
            simpa [vLCtxToVCtx, Nat.add_comm] using hc.symm
  | (_, .vlet _ val) :: rs, i, x', hne, hlu => by
      cases i with
      | zero =>
        simp only [liftPreP, liftPreDeclP, List.cons_append, vLCtxLookupBVar,
          Option.some.injEq] at hlu
        subst hlu
        exact ⟨val, by simp [vLCtxLookupBVar], rfl⟩
      | succ k =>
        simp only [liftPreP, liftPreDeclP, List.cons_append, vLCtxLookupBVar] at hlu
        have hkne : k ≠ rs.length := fun h => hne (by simp [h])
        obtain ⟨y0, hy0, rfl⟩ := vLCtxLookupBVar_liftPre_drop A rest rs k x' hkne hlu
        by_cases hklt : k < rs.length
        · have h1 : k + 1 < rs.length + 1 := by omega
          rw [ite_eq_left hklt] at hy0
          exact ⟨y0, by simp [List.length_cons, h1, vLCtxLookupBVar, hy0], rfl⟩
        · have h1 : ¬ (k + 1 < rs.length + 1) := by omega
          rw [ite_eq_right hklt] at hy0
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
          subst hm
          have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
          rw [hsub] at hy0
          exact ⟨y0, by
            simp only [List.length_cons, h1, ↓reduceIte, Nat.add_sub_cancel, List.cons_append,
              vLCtxLookupBVar, hy0], rfl⟩

private theorem vLCtxLookupFVar_liftPre_drop (A : VExpr)
    (rest : List (Option LkName × VLocalDecl)) :
    ∀ (pre0 : List (Option LkName × VLocalDecl)) (fid : LkName) (x' : VExpr),
      (∀ p ∈ pre0, p.1 = none) →
      vLCtxLookupFVar (liftPreP pre0 ++ (none, .vlam A) :: rest) fid = some x' →
      ∃ x0', vLCtxLookupFVar (pre0 ++ rest) fid = some x0' ∧
        x' = x0'.liftN 1 (vLCtxToVCtx pre0).length
  | [], fid, x', _, hlu => by
      simp only [liftPreP, List.nil_append, vLCtxLookupFVar, Option.map_eq_some_iff] at hlu
      obtain ⟨x0, hx0, rfl⟩ := hlu; exact ⟨x0, hx0, rfl⟩
  | (onm, .vlam B) :: rs, fid, x', hNoF, hlu => by
      have hnone : onm = none := hNoF (onm, .vlam B) List.mem_cons_self
      subst hnone
      simp only [liftPreP, liftPreDeclP, List.cons_append, vLCtxLookupFVar,
        Option.map_eq_some_iff] at hlu
      obtain ⟨y', hy', rfl⟩ := hlu
      obtain ⟨y0, hy0, rfl⟩ := vLCtxLookupFVar_liftPre_drop A rest rs fid y'
        (fun q hq => hNoF q (List.mem_cons_of_mem _ hq)) hy'
      refine ⟨y0.liftN 1 0, by simp [vLCtxLookupFVar, hy0], ?_⟩
      have hc := VExpr.liftN_liftN_comm y0 1 1 0 (vLCtxToVCtx rs).length (Nat.zero_le _)
      simpa [vLCtxToVCtx, Nat.add_comm] using hc.symm
  | (onm, .vlet _ _) :: rs, fid, x', hNoF, hlu => by
      have hnone : onm = none := hNoF (onm, _) List.mem_cons_self
      subst hnone
      simp only [liftPreP, liftPreDeclP, List.cons_append, vLCtxLookupFVar] at hlu
      obtain ⟨y0, hy0, rfl⟩ := vLCtxLookupFVar_liftPre_drop A rest rs fid x'
        (fun q hq => hNoF q (List.mem_cons_of_mem _ hq)) hlu
      exact ⟨y0, by simp [vLCtxLookupFVar, hy0], rfl⟩

/-- Unconditionally drop an unused `pushLam none A` binder from `TrExprS` on pure-core
`lkExprNoLetProj` expressions (`0` `CrMetaBaseWf` assumptions!)! -/
theorem trExprS_drop_pushLam_noLetProj {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {Δ : VLCtx} {A : VExpr} {e : LkExpr} {e' : VExpr}
    (hnlp : lkExprNoLetProj e) (hlc : lkExprLC e)
    (htr : TrExprS env lkenv lps (Δ.pushLam none A) e e') :
    ∃ e0', TrExprS env lkenv lps Δ e e0' ∧ e' = e0'.liftN 1 0 := by
  have hMain : ∀ {Δ1 : VLCtx} {x : LkExpr} {x' : VExpr},
      TrExprS env lkenv lps Δ1 x x' → lkExprNoLetProj x →
      ∀ (pre0 : List (Option LkName × VLocalDecl)),
        Δ1 = ⟨liftPreP pre0 ++ (none, .vlam A) :: Δ.entries⟩ →
        (∀ p ∈ pre0, p.1 = none) →
        x.structLooseBVarRange ≤ pre0.length →
        ∃ x0', TrExprS env lkenv lps ⟨pre0 ++ Δ.entries⟩ x x0' ∧
          x' = x0'.liftN 1 (vLCtxToVCtx pre0).length := by
    intro Δ1 x x' htrX; induction htrX with
    | @bvar _ i x' hlu =>
      intro _ pre0 hEq _ hRng; subst hEq
      have hiLt : i < pre0.length := by simp only [LkExpr.structLooseBVarRange] at hRng; omega
      obtain ⟨x0', hx0', hlift⟩ :=
        vLCtxLookupBVar_liftPre_drop A Δ.entries pre0 i x' (Nat.ne_of_lt hiLt) hlu
      rw [ite_eq_left hiLt] at hx0'; exact ⟨x0', .bvar hx0', hlift⟩
    | @fvar _ fid x' hlu =>
      intro _ pre0 hEq hNoF _; subst hEq
      obtain ⟨x0', hx0', hlift⟩ := vLCtxLookupFVar_liftPre_drop A Δ.entries pre0 fid x' hNoF hlu
      exact ⟨x0', .fvar hx0', hlift⟩
    | sort hu => intro _ _ _ _ _; exact ⟨_, .sort hu, rfl⟩
    | const hus => intro _ _ _ _ _; exact ⟨_, .const hus, rfl⟩
    | app _ _ ihf iha =>
      intro hnpX pre0 hEq hNoF hRng
      simp only [LkExpr.structLooseBVarRange] at hRng
      obtain ⟨f0, hf0, rfl⟩ := ihf hnpX.1 pre0 hEq hNoF (Nat.le_trans (Nat.le_max_left _ _) hRng)
      obtain ⟨a0, ha0, rfl⟩ := iha hnpX.2 pre0 hEq hNoF (Nat.le_trans (Nat.le_max_right _ _) hRng)
      exact ⟨.app f0 a0, .app hf0 ha0, rfl⟩
    | @lam _ _ _ body _ _ _ _ _ iht ihb =>
      intro hnpX pre0 hEq hNoF hRng
      simp only [LkExpr.structLooseBVarRange] at hRng
      obtain ⟨t0, ht0, rfl⟩ := iht hnpX.1 pre0 hEq hNoF (Nat.le_trans (Nat.le_max_left _ _) hRng)
      have hRngB : body.structLooseBVarRange ≤ ((none, .vlam t0) :: pre0).length := by
        have h1 := Nat.le_trans (Nat.le_max_right _ _) hRng; simp only [List.length_cons]; omega
      have hNoFB : ∀ p ∈ ((none, .vlam t0) :: pre0), p.1 = none := fun p hp =>
        (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hNoF p)
      obtain ⟨b0, hb0, rfl⟩ := ihb hnpX.2 ((none, .vlam t0) :: pre0) (by rw [hEq]; rfl) hNoFB hRngB
      exact ⟨.lam t0 b0, .lam ht0 hb0, rfl⟩
    | @forallE _ _ _ body _ _ _ _ _ iht ihb =>
      intro hnpX pre0 hEq hNoF hRng
      simp only [LkExpr.structLooseBVarRange] at hRng
      obtain ⟨t0, ht0, rfl⟩ := iht hnpX.1 pre0 hEq hNoF (Nat.le_trans (Nat.le_max_left _ _) hRng)
      have hRngB : body.structLooseBVarRange ≤ ((none, .vlam t0) :: pre0).length := by
        have h1 := Nat.le_trans (Nat.le_max_right _ _) hRng; simp only [List.length_cons]; omega
      have hNoFB : ∀ p ∈ ((none, .vlam t0) :: pre0), p.1 = none := fun p hp =>
        (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hNoF p)
      obtain ⟨b0, hb0, rfl⟩ := ihb hnpX.2 ((none, .vlam t0) :: pre0) (by rw [hEq]; rfl) hNoFB hRngB
      exact ⟨.forallE t0 b0, .forallE ht0 hb0, rfl⟩
    | @lit _ l =>
      intro _ _ _ _ _
      have hnat : ∀ n : Nat, (trNatLit n).ClosedN 0 := fun n => by
        induction n with | zero => trivial | succ _ ihn => exact ⟨trivial, ihn⟩
      have hclL : (trLit l).ClosedN 0 := by
        cases l with
        | natVal n => exact hnat n
        | strVal bs => exact (trStrLit_wf lps.length 0 bs).2
      exact ⟨trLit l, .lit, (VExpr.liftN_closed (VExpr.closedN_mono (Nat.zero_le _) hclL)).symm⟩
    | mdata _ ih =>
      intro hnpX pre0 hEq hNoF hRng
      obtain ⟨e0, he0, rfl⟩ := ih hnpX pre0 hEq hNoF hRng
      exact ⟨e0, .mdata he0, rfl⟩
    | letE _ _ _ _ _ _ _ _ | proj _ _ => intro hnpX _ _ _ _; exact False.elim hnpX
  exact hMain htr hnlp [] rfl (fun _ h => nomatch h) (by simp [lkExprLC] at hlc; omega)

/-- Drop an unused `pushLam none A` binder from `TrExprS` across ALL 10 non-`.proj` constructors
(including `.letE`!) using `CtxWf13`-guarded `CrMetaBaseWf.ctx_strengthen.2`! -/
theorem trExprS_drop_pushLam_noProj_wf {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {lkenv : LkEnv} {v : Nat → Nat} (C : CrMetaBaseWf InBound bud env v)
    {lps : List LkName} {Δ : VLCtx} {A : VExpr} {e : LkExpr} {e' : VExpr}
    (hWf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v (A :: Δ.toVCtx))
    (hnp : lkExprNoProj e) (hlc : lkExprLC e)
    (htr : TrExprS env lkenv lps (Δ.pushLam none A) e e') :
    ∃ e0', TrExprS env lkenv lps Δ e e0' ∧ e' = e0'.liftN 1 0 := by
  have hWf13 : CtxWf13 env lps.length (A :: Δ.toVCtx) := C.ctxWfCastB_to_ctxWf13 hWf
  have hMain : ∀ {Δ1 : VLCtx} {x : LkExpr} {x' : VExpr},
      TrExprS env lkenv lps Δ1 x x' → lkExprNoProj x →
      ∀ (pre0 : List (Option LkName × VLocalDecl)),
        Δ1 = ⟨liftPreP pre0 ++ (none, .vlam A) :: Δ.entries⟩ →
        (∀ p ∈ pre0, p.1 = none) →
        x.structLooseBVarRange ≤ pre0.length →
        ∃ x0', TrExprS env lkenv lps ⟨pre0 ++ Δ.entries⟩ x x0' ∧
          x' = x0'.liftN 1 (vLCtxToVCtx pre0).length := by
    intro Δ1 x x' htrX; induction htrX with
    | @bvar _ i x' hlu =>
      intro _ pre0 hEq _ hRng; subst hEq
      have hiLt : i < pre0.length := by simp only [LkExpr.structLooseBVarRange] at hRng; omega
      obtain ⟨x0', hx0', hlift⟩ :=
        vLCtxLookupBVar_liftPre_drop A Δ.entries pre0 i x' (Nat.ne_of_lt hiLt) hlu
      rw [ite_eq_left hiLt] at hx0'; exact ⟨x0', .bvar hx0', hlift⟩
    | @fvar _ fid x' hlu =>
      intro _ pre0 hEq hNoF _; subst hEq
      obtain ⟨x0', hx0', hlift⟩ := vLCtxLookupFVar_liftPre_drop A Δ.entries pre0 fid x' hNoF hlu
      exact ⟨x0', .fvar hx0', hlift⟩
    | sort hu => intro _ _ _ _ _; exact ⟨_, .sort hu, rfl⟩
    | const hus => intro _ _ _ _ _; exact ⟨_, .const hus, rfl⟩
    | app _ _ ihf iha =>
      intro hnpX pre0 hEq hNoF hRng
      simp only [LkExpr.structLooseBVarRange] at hRng
      obtain ⟨f0, hf0, rfl⟩ := ihf hnpX.1 pre0 hEq hNoF (Nat.le_trans (Nat.le_max_left _ _) hRng)
      obtain ⟨a0, ha0, rfl⟩ := iha hnpX.2 pre0 hEq hNoF (Nat.le_trans (Nat.le_max_right _ _) hRng)
      exact ⟨.app f0 a0, .app hf0 ha0, rfl⟩
    | @lam _ _ _ body _ _ _ _ _ iht ihb =>
      intro hnpX pre0 hEq hNoF hRng
      simp only [LkExpr.structLooseBVarRange] at hRng
      obtain ⟨t0, ht0, rfl⟩ := iht hnpX.1 pre0 hEq hNoF (Nat.le_trans (Nat.le_max_left _ _) hRng)
      have hRngB : body.structLooseBVarRange ≤ ((none, .vlam t0) :: pre0).length := by
        have h1 := Nat.le_trans (Nat.le_max_right _ _) hRng; simp only [List.length_cons]; omega
      have hNoFB : ∀ p ∈ ((none, .vlam t0) :: pre0), p.1 = none := fun p hp =>
        (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hNoF p)
      obtain ⟨b0, hb0, rfl⟩ := ihb hnpX.2 ((none, .vlam t0) :: pre0) (by rw [hEq]; rfl) hNoFB hRngB
      exact ⟨.lam t0 b0, .lam ht0 hb0, rfl⟩
    | @forallE _ _ _ body _ _ _ _ _ iht ihb =>
      intro hnpX pre0 hEq hNoF hRng
      simp only [LkExpr.structLooseBVarRange] at hRng
      obtain ⟨t0, ht0, rfl⟩ := iht hnpX.1 pre0 hEq hNoF (Nat.le_trans (Nat.le_max_left _ _) hRng)
      have hRngB : body.structLooseBVarRange ≤ ((none, .vlam t0) :: pre0).length := by
        have h1 := Nat.le_trans (Nat.le_max_right _ _) hRng; simp only [List.length_cons]; omega
      have hNoFB : ∀ p ∈ ((none, .vlam t0) :: pre0), p.1 = none := fun p hp =>
        (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hNoF p)
      obtain ⟨b0, hb0, rfl⟩ := ihb hnpX.2 ((none, .vlam t0) :: pre0) (by rw [hEq]; rfl) hNoFB hRngB
      exact ⟨.forallE t0 b0, .forallE ht0 hb0, rfl⟩
    | @letE _ _ _ _ body _ _ _ _ u _ _ hTy hVal _ iht ihv ihb =>
      intro hnpX pre0 hEq hNoF hRng; subst hEq
      simp only [LkExpr.structLooseBVarRange] at hRng
      have h12 : max _ _ ≤ pre0.length := Nat.le_trans (Nat.le_max_left _ _) hRng
      obtain ⟨t0, ht0, rfl⟩ := iht hnpX.1 pre0 rfl hNoF (Nat.le_trans (Nat.le_max_left _ _) h12)
      obtain ⟨v0, hv0, rfl⟩ := ihv hnpX.2.1 pre0 rfl hNoF (Nat.le_trans (Nat.le_max_right _ _) h12)
      have hLift := vLCtxToVCtx_liftPre_ctxLift A Δ.entries pre0
      rw [vLCtxToVCtx_append_p, vLCtxToVCtx_append_p] at hLift
      simp only [vLCtxToVCtx] at hLift
      have hTy' : env.HasType lps.length (vLCtxToVCtx (liftPreP pre0) ++ A :: Δ.toVCtx)
          (t0.liftN 1 (vLCtxToVCtx pre0).length)
          ((VExpr.sort u).liftN 1 (vLCtxToVCtx pre0).length) := by
        simpa [VLCtx.toVCtx, vLCtxToVCtx_append_p, vLCtxToVCtx, VExpr.liftN] using hTy
      have hVal' : env.HasType lps.length (vLCtxToVCtx (liftPreP pre0) ++ A :: Δ.toVCtx)
          (v0.liftN 1 (vLCtxToVCtx pre0).length) (t0.liftN 1 (vLCtxToVCtx pre0).length) := by
        simpa [VLCtx.toVCtx, vLCtxToVCtx_append_p, vLCtxToVCtx] using hVal
      have hTy0 : env.HasType lps.length (VLCtx.toVCtx ⟨pre0 ++ Δ.entries⟩) t0 (.sort u) := by
        simpa [VLCtx.toVCtx, vLCtxToVCtx_append_p] using C.ctx_strengthen.2 hWf13 hLift hTy'
      have hVal0 : env.HasType lps.length (VLCtx.toVCtx ⟨pre0 ++ Δ.entries⟩) v0 t0 := by
        simpa [VLCtx.toVCtx, vLCtxToVCtx_append_p] using C.ctx_strengthen.2 hWf13 hLift hVal'
      have hRngB : body.structLooseBVarRange ≤ ((none, .vlet t0 v0) :: pre0).length := by
        have h1 := Nat.le_trans (Nat.le_max_right _ _) hRng; simp only [List.length_cons]; omega
      have hNoFB : ∀ p ∈ ((none, .vlet t0 v0) :: pre0), p.1 = none := fun p hp =>
        (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hNoF p)
      obtain ⟨b0, hb0, rfl⟩ := ihb hnpX.2.2 ((none, .vlet t0 v0) :: pre0) rfl hNoFB hRngB
      exact ⟨b0, .letE ht0 hv0 hTy0 hVal0 hb0, rfl⟩
    | @lit _ l =>
      intro _ _ _ _ _
      have hnat : ∀ n : Nat, (trNatLit n).ClosedN 0 := fun n => by
        induction n with | zero => trivial | succ _ ihn => exact ⟨trivial, ihn⟩
      have hclL : (trLit l).ClosedN 0 := by
        cases l with
        | natVal n => exact hnat n
        | strVal bs => exact (trStrLit_wf lps.length 0 bs).2
      exact ⟨trLit l, .lit, (VExpr.liftN_closed (VExpr.closedN_mono (Nat.zero_le _) hclL)).symm⟩
    | mdata _ ih =>
      intro hnpX pre0 hEq hNoF hRng
      obtain ⟨e0, he0, rfl⟩ := ih hnpX pre0 hEq hNoF hRng
      exact ⟨e0, .mdata he0, rfl⟩
    | proj _ _ => intro hnpX _ _ _ _; exact False.elim hnpX
  exact hMain htr hnp [] rfl (fun _ h => nomatch h) (by simp [lkExprLC] at hlc; omega)

/-- Discharge `StrengthenLcUninhWf` completely from `CrMetaBaseWf` + `NoMultiFieldStruct`! -/
theorem CrMetaBaseWf.to_strengthenLcUninhWf {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {lkenv : LkEnv} {v : Nat → Nat} (hnm : NoMultiFieldStruct lkenv)
    (C : CrMetaBaseWf InBound bud env v) :
    StrengthenLcUninhWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v := by
  intro lps Δ A e e' T hWf hlc _ htr hT
  have hnp : lkExprNoProj e := trExprS_noProj_of_noMultiFieldStruct hnm htr
  obtain ⟨e0', htr0, rfl⟩ := trExprS_drop_pushLam_noProj_wf C hWf hnp hlc htr
  obtain ⟨T0, hT0⟩ := C.ctx_strengthen.1 hWf hT
  exact ⟨e0', T0, htr0, hT0, hT⟩

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 CtxWf13
#assert_std3 CtxWfCastB
#assert_std3 ctxWf13_closedN
#assert_std3 ctxWfCastB_closedN
#assert_std3 ctxWf13_tail
#assert_std3 ctxWfCastB_tail
#assert_std3 ctxWfCastB_to_ctxWf13
#assert_std3 isDefEqCastB_to_isDefEq13_wf
#assert_std3 obstruct_hCast13_unguarded_false
#assert_std3 obstruct_castBTypeTo13_unguarded_false
#assert_std3 obstruct_piDomTransfer_unguarded_false
#assert_std3 ctxWf_rejects_illformed_ctxs
#assert_std3 pi_ne_sort_of_dEnvModel
#assert_std3 pi_sort_disj_pos_of_dEnvModel
#assert_std3 CastBTypeTo13Wf
#assert_std3 PiDomTransferCastBWf
#assert_std3 BetaOneSoundCastBWf
#assert_std3 StrengthenLcUninhWf
#assert_std3 WhnfRecSpineMetaCastBWf
#assert_std3 CrMetaBaseWf
#assert_std3 crMetaBaseWf_immune_p0_1_sort7_lam
#assert_std3 CrMetaBaseWf.to_castBTypeTo13Wf
#assert_std3 CrMetaBaseWf.to_piDomTransferWf
#assert_std3 CrMetaBaseWf.ctxWfCastB_to_ctxWf13
#assert_std3 CrMetaBaseWf.pi_sort_disj_of_dEnvModel
#assert_std3 CrMetaBaseWf.to_succArgWf
#assert_std3 CrMetaBaseWf.to_betaOneWf
#assert_std3 CrMetaBaseWf.to_whnfRecSpineWf
#assert_std3 trExprS_drop_pushLam_noLetProj
#assert_std3 trExprS_drop_pushLam_noProj_wf
#assert_std3 CrMetaBaseWf.to_strengthenLcUninhWf

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
