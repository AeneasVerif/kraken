/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsPolyPropMeta
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Polymorphic + `Prop` Closure — Shard 1b: Universal Non-Recursive Strengthening &
  Unrestricted Poly+Prop Stage-3 Upgrade (`SingleFile/UnivV2IndObsPolyPropStage3`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Universal Non-Recursive Strengthening (`v2IndSem_nonRec_strengthen_polyProp`):**
   - Pure 13-rule syntactic elimination of unused `.const vIt.name ls` into a finite bottom context
     `L.map (ty.instL ·)` using `v2IndSem_tyEquiv_poly`, followed by unconditional semantic context
     strengthening (`v2IndSem_ctx_strengthen_isDefEqB`) from `S : GEnvIndState`.
   - Strengthens BOTH `VCtorFieldsWFB` AND `VIndexArgsWFB` from `(budInd, vd.addIndTypes env)` back
     to `(budSub, env)` for **100% of non-recursive inductives**, including `Prop`, `Sort u`,
     `Type u`, `Type (max u v)` (`False`, `True`, `And`, `Eq.{u}`, `PUnit.{u}`, `Option.{u}`,
     `Prod.{u, v}`, `Nat`) — ZERO `lps = []`, ZERO `¬ resLvl.IsZero`, ZERO `hDummyLvl`!
2. **Unrestricted Poly+Prop Stage-3 Upgrade (`v2IndSem_stage3_checkOk_polyProp`):**
   - Upgrades `v2Stage3CheckOkCastB ∧ V2IndObsWireSt3` (at `okInd = v2Obs_okInd1 lps`) directly into
     `∃ vCtors', v2Stage3CheckOk ... vCtors' ∧ V2IndObsWireSt3 ... vCtors'` with **ZERO `lps = []`**
     and **ZERO `¬ resLvl.IsZero`**, **ZERO `hF8`**, and **ZERO `hDummyLvl`**!
-/

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsPolyPropStage3 leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsPolyPropStage3

open LeanQbe.T
open Core.Spec Env.Spec Env.Decl Env.ProofsEnv Env.AddDeclProofs Env.InductiveCicBridge
open Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open UnivMetaCicDepth UnivMetaCrNormEnc UnivMetaCrNormGlue UnivMetaCrNormSoundBase
open UnivMetaCrNormSound UnivMetaCrNormCastBase UnivMetaCrNormTop
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivGEnvIndBase UnivGEnvIndDecl
open UnivV2SimpleIndExtractTop (v2Stage1CheckOk v2Stage3CheckOk)
open UnivV2IndObsStage3Base (V2IndObsCtorFieldsWFCastB v2Stage3CheckOkCastB V2IndObsCanonHooksOk)
open UnivV2IndObsWireBase (V2IndObsWireSt3)
open UnivV2IndObsDischargeL1
open UnivV2CapstoneSoundStepInd (v2Obs_addIndTypes_gEnvModel_of_gEnvIndState)
open UnivV2IndObsStage13SemProps (v2Obs_okInd1 v2Obs_okInd1_pos)
open UnivV2IndObsPolyPropMeta

/-! ## 1. Private Bottom-Context Substitution & Telescope Helpers -/

private noncomputable def pp_idxOf (L : List (List VLevel)) (x : List VLevel) : Nat :=
  match L with
  | [] => 0
  | y :: ys => @ite _ (y = x) (Classical.propDecidable _) 0 (pp_idxOf ys x + 1)

private theorem pp_idxOf_spec {L : List (List VLevel)} {x : List VLevel} (hx : x ∈ L) :
    ∃ hlt : pp_idxOf L x < L.length, L[pp_idxOf L x]'hlt = x := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    by_cases heq : y = x
    · refine ⟨by simp [pp_idxOf, heq], ?_⟩
      simp [pp_idxOf, heq]
    · rcases List.mem_cons.mp hx with rfl | htl
      · exact absurd rfl heq
      · obtain ⟨hlt, hget⟩ := ih htl
        refine ⟨by simp [pp_idxOf, heq, hlt], ?_⟩
        simp [pp_idxOf, heq, hget]

private noncomputable def pp_substInd (U : Nat) (indNm : VName) (L : List (List VLevel)) :
    Nat → VExpr → VExpr
  | _, .bvar i => .bvar i
  | _, .sort l => .sort l
  | d, .const c ls =>
    if c == indNm then .bvar (d + pp_idxOf L (canonLevels U ls)) else .const c ls
  | d, .app f a => .app (pp_substInd U indNm L d f) (pp_substInd U indNm L d a)
  | d, .lam A b => .lam (pp_substInd U indNm L d A) (pp_substInd U indNm L (d + 1) b)
  | d, .forallE A b => .forallE (pp_substInd U indNm L d A) (pp_substInd U indNm L (d + 1) b)

private noncomputable def pp_substCtx (U : Nat) (indNm : VName) (L : List (List VLevel)) :
    List VExpr → List VExpr
  | [] => []
  | g :: gs => pp_substInd U indNm L gs.length g :: pp_substCtx U indNm L gs

private theorem pp_substCtx_length (U : Nat) (indNm : VName) (L : List (List VLevel))
    (Γ : List VExpr) : (pp_substCtx U indNm L Γ).length = Γ.length := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih => simp [pp_substCtx, ih]

private theorem pp_substInd_id_of_noConst (U : Nat) (indNm : VName) (L : List (List VLevel)) :
    ∀ {e : VExpr} (d : Nat), e.hasConst (· == indNm) = false →
      pp_substInd U indNm L d e = e
  | .bvar _, _, _ => rfl
  | .sort _, _, _ => rfl
  | .const c ls, d, h => by
    simp only [VExpr.hasConst] at h
    simp only [pp_substInd, h, Bool.false_eq_true, ↓reduceIte]
  | .app f a, d, h => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at h
    simp only [pp_substInd, pp_substInd_id_of_noConst U indNm L d h.1,
      pp_substInd_id_of_noConst U indNm L d h.2]
  | .lam A b, d, h => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at h
    simp only [pp_substInd, pp_substInd_id_of_noConst U indNm L d h.1,
      pp_substInd_id_of_noConst U indNm L (d + 1) h.2]
  | .forallE A b, d, h => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at h
    simp only [pp_substInd, pp_substInd_id_of_noConst U indNm L d h.1,
      pp_substInd_id_of_noConst U indNm L (d + 1) h.2]

private theorem pp_substCtx_id_of_noConst (U : Nat) (indNm : VName) (L : List (List VLevel)) :
    ∀ {Γ : List VExpr}, (∀ g ∈ Γ, g.hasConst (· == indNm) = false) →
      pp_substCtx U indNm L Γ = Γ
  | [], _ => rfl
  | g :: gs, h => by
    simp only [pp_substCtx, pp_substInd_id_of_noConst U indNm L gs.length (h g List.mem_cons_self),
      pp_substCtx_id_of_noConst U indNm L (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem pp_substInd_liftN (U : Nat) (indNm : VName) (L : List (List VLevel)) :
    ∀ (e : VExpr) (d n k : Nat), k ≤ d →
      (pp_substInd U indNm L d e).liftN n k = pp_substInd U indNm L (d + n) (e.liftN n k)
  | .bvar i, _, _, _, _ => by simp only [pp_substInd, VExpr.liftN]; split <;> rfl
  | .sort _, _, _, _, _ => rfl
  | .const c ls, d, n, k, hkd => by
    simp only [pp_substInd, VExpr.liftN]
    by_cases hc : (c == indNm) = true
    · simp only [hc, ↓reduceIte, VExpr.liftN]
      rw [ite_eq_left (by omega : k ≤ d + pp_idxOf L (canonLevels U ls))]
      congr 1; omega
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, VExpr.liftN]
  | .app f a, d, n, k, hkd => by
    simp only [pp_substInd, VExpr.liftN, pp_substInd_liftN U indNm L f d n k hkd,
      pp_substInd_liftN U indNm L a d n k hkd]
  | .lam A b, d, n, k, hkd => by
    simp only [pp_substInd, VExpr.liftN, pp_substInd_liftN U indNm L A d n k hkd]
    have h1 := pp_substInd_liftN U indNm L b (d + 1) n (k + 1) (Nat.succ_le_succ hkd)
    rw [show d + 1 + n = d + n + 1 by omega] at h1
    exact congrArg _ h1
  | .forallE A b, d, n, k, hkd => by
    simp only [pp_substInd, VExpr.liftN, pp_substInd_liftN U indNm L A d n k hkd]
    have h1 := pp_substInd_liftN U indNm L b (d + 1) n (k + 1) (Nat.succ_le_succ hkd)
    rw [show d + 1 + n = d + n + 1 by omega] at h1
    exact congrArg _ h1

private theorem pp_substInd_inst (U : Nat) (indNm : VName) (L : List (List VLevel)) :
    ∀ (e a : VExpr) (d k : Nat), k ≤ d →
      (pp_substInd U indNm L (d + 1) e).inst (pp_substInd U indNm L (d - k) a) k =
        pp_substInd U indNm L d (e.inst a k)
  | .bvar i, a, d, k, hkd => by
    simp only [pp_substInd, VExpr.inst]
    by_cases h1 : i < k
    · simp [h1, pp_substInd]
    · by_cases h2 : i = k
      · subst h2
        simp only [Nat.lt_irrefl, ↓reduceIte]
        have hL := pp_substInd_liftN U indNm L a (d - i) i 0 (Nat.zero_le _)
        rwa [Nat.sub_add_cancel hkd] at hL
      · simp [h1, h2, pp_substInd]
  | .sort _, _, _, _, _ => rfl
  | .const c ls, a, d, k, hkd => by
    simp only [pp_substInd, VExpr.inst]
    by_cases hc : (c == indNm) = true
    · simp only [hc, ↓reduceIte, VExpr.inst]
      have hgt : ¬ (d + 1 + pp_idxOf L (canonLevels U ls) < k) := by omega
      have hne : d + 1 + pp_idxOf L (canonLevels U ls) ≠ k := by omega
      rw [ite_eq_right hgt, ite_eq_right hne]
      congr 1; omega
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, VExpr.inst]
  | .app f x, a, d, k, hkd => by
    simp only [pp_substInd, VExpr.inst, pp_substInd_inst U indNm L f a d k hkd,
      pp_substInd_inst U indNm L x a d k hkd]
  | .lam A b, a, d, k, hkd => by
    have hA := pp_substInd_inst U indNm L A a d k hkd
    have hB := pp_substInd_inst U indNm L b a (d + 1) (k + 1) (Nat.succ_le_succ hkd)
    rw [Nat.succ_sub_succ] at hB
    simp only [pp_substInd, VExpr.inst, hA, hB]
  | .forallE A b, a, d, k, hkd => by
    have hA := pp_substInd_inst U indNm L A a d k hkd
    have hB := pp_substInd_inst U indNm L b a (d + 1) (k + 1) (Nat.succ_le_succ hkd)
    rw [Nat.succ_sub_succ] at hB
    simp only [pp_substInd, VExpr.inst, hA, hB]

private theorem pp_vLookup_substCtx (U : Nat) (indNm : VName) (L : List (List VLevel))
    (Δ : List VExpr) :
    ∀ {Γ : List VExpr} {i : Nat} {A : VExpr},
      VLookup Γ i A →
      VLookup (pp_substCtx U indNm L Γ ++ Δ) i (pp_substInd U indNm L Γ.length A)
  | g :: gs, 0, _, .zero => by
    simp only [pp_substCtx, List.cons_append, List.length_cons]
    rw [← pp_substInd_liftN U indNm L g gs.length 1 0 (Nat.zero_le _)]
    exact VLookup.zero
  | g :: gs, i + 1, _, .succ hl => by
    simp only [pp_substCtx, List.cons_append, List.length_cons]
    rw [← pp_substInd_liftN U indNm L _ gs.length 1 0 (Nat.zero_le _)]
    exact VLookup.succ (pp_vLookup_substCtx U indNm L Δ hl)

private theorem pp_vLookup_append_closed (Γ : List VExpr) :
    ∀ {Δ : List VExpr} {j : Nat} (hj : j < Δ.length),
      (Δ[j]'hj).ClosedN 0 →
      VLookup (Γ ++ Δ) (Γ.length + j) (Δ[j]'hj) := by
  induction Γ with
  | nil =>
    intro Δ; induction Δ with
    | nil => intro _ hj; cases hj
    | cons d ds ih =>
      intro j hj hcl
      cases j with
      | zero =>
        simp only [List.nil_append, List.length_nil, Nat.zero_add, List.getElem_cons_zero] at hcl ⊢
        simpa [VExpr.liftN_closed hcl] using (VLookup.zero (Γ := ds) (A := d))
      | succ j' =>
        simp only [List.nil_append, List.length_nil, Nat.zero_add, List.getElem_cons_succ] at hcl ⊢
        have hj' : j' < ds.length := Nat.lt_of_succ_lt_succ hj
        simpa [VExpr.liftN_closed hcl] using VLookup.succ (A := d) (ih hj' hcl)
  | cons g gs ih =>
    intro Δ j hj hcl
    simp only [List.cons_append, List.length_cons, Nat.succ_add]
    simpa [VExpr.liftN_closed hcl] using VLookup.succ (A := g) (ih hj hcl)

private theorem pp_hasConst_mono {p q : VName → Bool} (h : ∀ n, p n = true → q n = true) :
    ∀ {e : VExpr}, e.hasConst q = false → e.hasConst p = false
  | .bvar _, _ | .sort _, _ => rfl
  | .const nm _, hq => by
    simp only [VExpr.hasConst] at hq ⊢
    cases hp : p nm with
    | false => rfl
    | true => rw [h nm hp] at hq; cases hq
  | .app f a, hq | .lam f a, hq | .forallE f a, hq => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hq ⊢
    exact ⟨pp_hasConst_mono h hq.1, pp_hasConst_mono h hq.2⟩

private theorem pp_ctxLift_closed_append_right (Δ : List VExpr) :
    ∀ (pre : List VExpr), (∀ i (hi : i < pre.length), (pre[i]'hi).ClosedN (pre.length - 1 - i)) →
      CtxLift pre.length Δ.length pre (pre ++ Δ)
  | [], _ => by simpa using (CtxLift.zero (n := Δ.length) (Γ := []) (Δ := Δ) rfl)
  | A :: pre, hcl => by
    have hA : A.ClosedN pre.length := by simpa using hcl 0 (Nat.zero_lt_succ _)
    have hR := pp_ctxLift_closed_append_right Δ pre fun i hi => by
      have h1 := hcl (i + 1) (Nat.succ_lt_succ hi)
      simp only [List.getElem_cons_succ, List.length_cons] at h1
      rwa [show pre.length + 1 - 1 - (i + 1) = pre.length - 1 - i by omega] at h1
    have hs := CtxLift.succ (A := A) hR
    rwa [VExpr.liftN_closed hA] at hs

private theorem pp_ctxWfB_closedN {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} (hcl : env.Closed) :
    ∀ {Γ : List VExpr}, CtxWfB InBound bud env U v Γ →
      ∀ i (hi : i < Γ.length), (Γ[i]'hi).ClosedN (Γ.length - 1 - i)
  | [], .nil, _, hi => nomatch hi
  | A :: gs, .cons hG _ hA, i, hi => by
    cases i with
    | zero => simpa using (isDefEqB_closedN hcl hA).1
    | succ j =>
      have hj : j < gs.length := Nat.lt_of_succ_lt_succ hi
      have h1 := pp_ctxWfB_closedN hcl hG j hj
      simp only [List.length_cons, List.getElem_cons_succ]
      rwa [show gs.length + 1 - 1 - (j + 1) = gs.length - 1 - j by omega]

private theorem pp_ctxWfB_append_right_closed {InBound : Nat → Prop} {bud : VBudget}
    {env : Spec.VEnv} {U : Nat} {v : Nat → Nat} (hcl : env.Closed) {Δ : List VExpr}
    (hΔ : CtxWfB InBound bud env U v Δ) :
    ∀ {Γ : List VExpr}, CtxWfB InBound bud env U v Γ →
      CtxWfB InBound bud env U v (Γ ++ Δ)
  | [], .nil => hΔ
  | A :: gs, .cons hG hBu hA => by
    have hClA : A.ClosedN gs.length := (isDefEqB_closedN hcl hA).1
    have hLift := pp_ctxLift_closed_append_right Δ gs (pp_ctxWfB_closedN hcl hG)
    have hA' := IsDefEqB.liftN hcl hLift hA
    rw [VExpr.liftN_closed hClA] at hA'
    exact .cons (pp_ctxWfB_append_right_closed hcl hΔ hG) hBu
      (by simpa [HasTypeB, VExpr.liftN] using hA')

private theorem pp_ctxWfB_of_closed_list {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} (hcl : env.Closed) :
    ∀ {Δ : List VExpr},
      (∀ d ∈ Δ, d.ClosedN 0 ∧ ∃ u, InBound (u.eval v) ∧
        HasTypeB InBound bud env U v [] d (.sort u)) →
      CtxWfB InBound bud env U v Δ
  | [], _ => .nil
  | d :: ds, h => by
    obtain ⟨hdCl, u, hBu, hd⟩ := h d List.mem_cons_self
    have hW := IsDefEqB.weakenN (Δ := ds) hcl hd
    rw [VExpr.liftN_closed hdCl] at hW
    exact .cons (pp_ctxWfB_of_closed_list hcl fun x hx => h x (List.mem_cons_of_mem _ hx))
      hBu (by simpa [HasTypeB, VExpr.liftN] using hW)

private def pp_instListAt (c : Nat) (e : VExpr) : List VExpr → VExpr
  | [] => e
  | a :: as => pp_instListAt c (e.inst a (c + as.length)) as

private theorem pp_instListAt_zero (e : VExpr) (xs : List VExpr) :
    pp_instListAt 0 e xs = e.instList xs := by
  induction xs generalizing e with
  | nil => rfl
  | cons a as ih => simp only [pp_instListAt, VExpr.instList, Nat.zero_add]; exact ih _

private theorem pp_instListAt_append (c : Nat) (xs ys : List VExpr) :
    ∀ e : VExpr, pp_instListAt c e (xs ++ ys) =
      pp_instListAt c (pp_instListAt (c + ys.length) e xs) ys := by
  induction xs with
  | nil => intro _; rfl
  | cons a as ih =>
    intro e
    simp only [List.cons_append, pp_instListAt, List.length_append]
    rw [show c + (as.length + ys.length) = c + ys.length + as.length by omega]
    exact ih _

private theorem pp_instListAt_singleton_right (c : Nat) (xs : List VExpr) (a : VExpr) (e : VExpr) :
    pp_instListAt c e (xs ++ [a]) = (pp_instListAt (c + 1) e xs).inst a c := by
  rw [pp_instListAt_append]; simp [pp_instListAt]

private theorem pp_instListAt_bvars_bvar (F k : Nat) :
    ∀ (P i : Nat), i < k + P →
      pp_instListAt k (VExpr.bvar i) (VExpr.bvars P F) = (VExpr.bvar i).liftN F k
  | 0, i, hi => by
    simp only [Nat.add_zero] at hi
    simp only [VExpr.bvars, pp_instListAt, VExpr.liftN, show ¬ (k ≤ i) by omega, ↓reduceIte]
  | P + 1, i, hi => by
    have hStep : pp_instListAt k (VExpr.bvar i) (VExpr.bvars (P + 1) F) =
        pp_instListAt k ((VExpr.bvar i).inst (VExpr.bvar (F + P)) (k + P)) (VExpr.bvars P F) := by
      simp only [VExpr.bvars, pp_instListAt, VExpr.bvars_length]
    rw [hStep]
    by_cases hlt : i < k + P
    · simp only [VExpr.inst, hlt, ↓reduceIte]
      exact pp_instListAt_bvars_bvar F k P i hlt
    · have heq : i = k + P := by omega
      subst heq
      simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN, Nat.zero_le]
      have hDec : ∀ (n m : Nat), k + n ≤ m →
          pp_instListAt k (VExpr.bvar m) (VExpr.bvars n F) = VExpr.bvar (m - n) := by
        intro n; induction n with
        | zero => intro m _; simp [VExpr.bvars, pp_instListAt]
        | succ n ih =>
          intro m hm
          simp only [VExpr.bvars, pp_instListAt, VExpr.bvars_length, VExpr.inst]
          rw [ite_eq_right (by omega : ¬ (m < k + n)),
              ite_eq_right (by omega : m ≠ k + n)]
          rw [ih (m - 1) (by omega)]; congr 1; omega
      rw [hDec P (F + P + (k + P)) (by omega)]
      simp only [show k ≤ k + P by omega, ↓reduceIte]
      congr 1; omega

private theorem pp_instListAt_bvars (P F : Nat) :
    ∀ (e : VExpr) (k : Nat), e.ClosedN (k + P) →
      pp_instListAt k e (VExpr.bvars P F) = e.liftN F k
  | .bvar i, k, hcl => pp_instListAt_bvars_bvar F k P i hcl
  | .sort _, _, _ => by
    have go : ∀ (xs : List VExpr) (l : VLevel) (c : Nat),
        pp_instListAt c (.sort l) xs = .sort l := by
      intro xs; induction xs with
      | nil => intro _ _; rfl
      | cons _ _ ih => intro l c; simp only [pp_instListAt, VExpr.inst]; exact ih l c
    exact go _ _ _
  | .const nm ls, _, _ => by
    have go : ∀ (xs : List VExpr) (c : Nat),
        pp_instListAt c (.const nm ls) xs = .const nm ls := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons _ _ ih => intro c; simp only [pp_instListAt, VExpr.inst]; exact ih c
    exact go _ _
  | .app f a, k, ⟨hf, ha⟩ => by
    have go : ∀ (xs : List VExpr) (x y : VExpr) (c : Nat),
        pp_instListAt c (.app x y) xs = .app (pp_instListAt c x xs) (pp_instListAt c y xs) := by
      intro xs; induction xs with
      | nil => intro _ _ _; rfl
      | cons _ _ ih => intro x y c; simp only [pp_instListAt, VExpr.inst]; exact ih _ _ c
    rw [go, pp_instListAt_bvars P F f k hf, pp_instListAt_bvars P F a k ha]; rfl
  | .lam A b, k, ⟨hA, hb⟩ => by
    have go : ∀ (xs : List VExpr) (x y : VExpr) (c : Nat),
        pp_instListAt c (.lam x y) xs =
          .lam (pp_instListAt c x xs) (pp_instListAt (c + 1) y xs) := by
      intro xs; induction xs with
      | nil => intro _ _ _; rfl
      | cons _ as ih =>
        intro x y c; simp only [pp_instListAt, VExpr.inst]
        rw [show c + as.length + 1 = c + 1 + as.length by omega]; exact ih _ _ c
    rw [go, pp_instListAt_bvars P F A k hA,
      pp_instListAt_bvars P F b (k + 1) (by simpa [Nat.add_assoc, Nat.add_comm 1] using hb)]; rfl
  | .forallE A b, k, ⟨hA, hb⟩ => by
    have go : ∀ (xs : List VExpr) (x y : VExpr) (c : Nat),
        pp_instListAt c (.forallE x y) xs =
          .forallE (pp_instListAt c x xs) (pp_instListAt (c + 1) y xs) := by
      intro xs; induction xs with
      | nil => intro _ _ _; rfl
      | cons _ as ih =>
        intro x y c; simp only [pp_instListAt, VExpr.inst]
        rw [show c + as.length + 1 = c + 1 + as.length by omega]; exact ih _ _ c
    rw [go, pp_instListAt_bvars P F A k hA,
      pp_instListAt_bvars P F b (k + 1) (by simpa [Nat.add_assoc, Nat.add_comm 1] using hb)]; rfl

private theorem pp_instList_bvars_eq_liftN (P F : Nat) (prev : List VExpr) (e : VExpr)
    (hcl : e.ClosedN (prev.length + P)) :
    e.instList (VExpr.bvars P F ++ prev) = (e.liftN F prev.length).instList prev := by
  rw [← pp_instListAt_zero, pp_instListAt_append, Nat.zero_add,
    pp_instListAt_bvars P F e prev.length hcl, pp_instListAt_zero]

private theorem pp_ctxSubstB_rev {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {a A : VExpr}
    (ha : HasTypeB InBound bud env U v Γ a A) :
    ∀ (Δ : List VExpr),
      CtxSubstB InBound bud env U v a A Δ.length (Δ ++ A :: Γ)
        (Δ.mapIdx (fun i d => d.inst a (Δ.length - 1 - i)) ++ Γ)
  | [] => .zero ha
  | d :: Δ => by
    simp only [List.cons_append, List.length_cons, List.mapIdx_cons, Nat.sub_zero,
      Nat.add_sub_cancel]
    have hMap : Δ.mapIdx (fun i x => x.inst a (Δ.length - (i + 1))) =
        Δ.mapIdx (fun i x => x.inst a (Δ.length - 1 - i)) := by
      apply List.ext_getElem (by simp)
      intro i _ _; simp only [List.getElem_mapIdx]; congr 1; omega
    rw [hMap]; exact .succ (pp_ctxSubstB_rev ha Δ)

private theorem pp_teleWFB_subst {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} (hcl : env.Closed)
    {Γ : List VExpr} {a A : VExpr}
    (ha : HasTypeB InBound bud env U v Γ a A) :
    ∀ {pre tele : List VExpr},
      VTelescopeWFB InBound bud env U v (pre.reverse ++ A :: Γ) tele →
      VTelescopeWFB InBound bud env U v
        ((pre.mapIdx (fun i d => d.inst a i)).reverse ++ Γ)
        (tele.mapIdx (fun i d => d.inst a (pre.length + i)))
  | _, [], .nil => .nil
  | pre, J :: Js, .cons hBu hJ hRest => by
    rename_i uJ
    have hMapEq : (pre.mapIdx (fun i d => d.inst a i)).reverse =
        pre.reverse.mapIdx (fun i d => d.inst a (pre.length - 1 - i)) := by
      apply List.ext_getElem (by simp)
      intro i _ _; simp only [List.getElem_reverse, List.getElem_mapIdx, List.length_mapIdx]
    have hJ' : HasTypeB InBound bud env U v
        ((pre.mapIdx (fun i d => d.inst a i)).reverse ++ Γ)
        (J.inst a pre.length) (.sort uJ) := by
      rw [hMapEq]
      have hs := IsDefEqB.subst hcl (pp_ctxSubstB_rev ha pre.reverse) hJ
      simpa [HasTypeB, VExpr.inst, List.length_reverse] using hs
    have hRest' := pp_teleWFB_subst hcl ha (pre := pre ++ [J]) (tele := Js)
      (by simpa [List.reverse_append] using hRest)
    have hMapApp : ((pre ++ [J]).mapIdx (fun i d => d.inst a i)).reverse =
        J.inst a pre.length :: (pre.mapIdx (fun i d => d.inst a i)).reverse := by
      rw [List.mapIdx_append, List.mapIdx_cons, List.mapIdx_nil, Nat.zero_add,
        List.reverse_append, List.reverse_singleton, List.singleton_append]
    rw [hMapApp] at hRest'
    simp only [List.mapIdx_cons, Nat.add_zero]
    refine .cons hBu hJ' ?_
    have hEqMap : Js.mapIdx (fun i d => d.inst a (pre.length + (i + 1))) =
        Js.mapIdx (fun i d => d.inst a ((pre ++ [J]).length + i)) := by
      apply List.ext_getElem (by simp)
      intro i _ _; simp only [List.getElem_mapIdx, List.length_append, List.length_singleton]
      congr 1; omega
    rw [hEqMap]; exact hRest'

private theorem pp_ctxLift_append_left (Δ : List VExpr) :
    ∀ (pre Γ : List VExpr),
      CtxLift pre.length Δ.length (pre ++ Γ)
        (pre.mapIdx (fun i d => d.liftN Δ.length (pre.length - 1 - i)) ++ Δ ++ Γ)
  | [], Γ => CtxLift.zero (Δ := Δ) (by simp)
  | d :: pre, Γ => by
    simp only [List.cons_append, List.length_cons, List.mapIdx_cons, Nat.sub_zero,
      Nat.add_sub_cancel]
    have hMap : pre.mapIdx (fun i x => x.liftN Δ.length (pre.length - (i + 1))) =
        pre.mapIdx (fun i x => x.liftN Δ.length (pre.length - 1 - i)) := by
      apply List.ext_getElem (by simp)
      intro i _ _; simp only [List.getElem_mapIdx]; congr 1; omega
    rw [hMap]
    simpa [List.append_assoc] using CtxLift.succ (A := d) (pp_ctxLift_append_left Δ pre Γ)

private theorem pp_teleWFB_lift_prefix {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} (hcl : env.Closed) (Δ Γ : List VExpr) :
    ∀ {pre tele : List VExpr},
      VTelescopeWFB InBound bud env U v (pre.reverse ++ Γ) tele →
      VTelescopeWFB InBound bud env U v
        ((pre.mapIdx (fun i d => d.liftN Δ.length i)).reverse ++ Δ ++ Γ)
        (tele.mapIdx (fun i d => d.liftN Δ.length (pre.length + i)))
  | _, [], .nil => .nil
  | pre, J :: Js, .cons hBu hJ hRest => by
    rename_i uJ
    have hMapEq : (pre.mapIdx (fun i d => d.liftN Δ.length i)).reverse =
        pre.reverse.mapIdx (fun i d => d.liftN Δ.length (pre.length - 1 - i)) := by
      apply List.ext_getElem (by simp)
      intro i _ _; simp only [List.getElem_reverse, List.getElem_mapIdx, List.length_mapIdx]
    have hJ' : HasTypeB InBound bud env U v
        ((pre.mapIdx (fun i d => d.liftN Δ.length i)).reverse ++ Δ ++ Γ)
        (J.liftN Δ.length pre.length) (.sort uJ) := by
      rw [hMapEq]
      have hl := IsDefEqB.liftN hcl (pp_ctxLift_append_left Δ pre.reverse Γ) hJ
      simpa [HasTypeB, VExpr.liftN, List.length_reverse] using hl
    have hRest' := pp_teleWFB_lift_prefix hcl Δ Γ (pre := pre ++ [J]) (tele := Js)
      (by simpa [List.reverse_append] using hRest)
    have hMapApp : ((pre ++ [J]).mapIdx (fun i d => d.liftN Δ.length i)).reverse =
        J.liftN Δ.length pre.length :: (pre.mapIdx (fun i d => d.liftN Δ.length i)).reverse := by
      rw [List.mapIdx_append, List.mapIdx_cons, List.mapIdx_nil, Nat.zero_add,
        List.reverse_append, List.reverse_singleton, List.singleton_append]
    rw [hMapApp] at hRest'
    simp only [List.mapIdx_cons, Nat.add_zero]
    refine .cons hBu hJ' ?_
    have hEqMap : Js.mapIdx (fun i d => d.liftN Δ.length (pre.length + (i + 1))) =
        Js.mapIdx (fun i d => d.liftN Δ.length ((pre ++ [J]).length + i)) := by
      apply List.ext_getElem (by simp)
      intro i _ _; simp only [List.getElem_mapIdx, List.length_append, List.length_singleton]
      congr 1; omega
    rw [hEqMap]; exact hRest'

private theorem pp_teleWFB_append {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} :
    ∀ {Γ xs ys : List VExpr},
      VTelescopeWFB InBound bud env U v Γ xs →
      VTelescopeWFB InBound bud env U v (xs.reverse ++ Γ) ys →
      VTelescopeWFB InBound bud env U v Γ (xs ++ ys)
  | _, [], _, .nil, hy => hy
  | _, _ :: _, _, .cons hB hA hR, hy =>
    .cons hB hA (pp_teleWFB_append hR (by simpa [List.reverse_cons, List.append_assoc] using hy))

private theorem pp_teleWFB_to_ctxWfB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} :
    ∀ {Γ tele : List VExpr}, CtxWfB InBound bud env U v Γ →
      VTelescopeWFB InBound bud env U v Γ tele →
      CtxWfB InBound bud env U v (tele.reverse ++ Γ)
  | _, [], hwf, .nil => hwf
  | _, _ :: _, hwf, .cons hBu hA hRest => by
    simpa [List.reverse_cons, List.append_assoc] using
      pp_teleWFB_to_ctxWfB (.cons hwf hBu hA) hRest

private theorem pp_isDefEqB_addIndTypes_to_ctx {budSub : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {params : List VExpr} {resLvl : VLevel}
    {hasLEB isKB : Bool} {vIt : VInductType} {okInd : List Nat → Prop}
    (hFresh : env.constants vIt.name = none) (hcl : env.Closed)
    (hUses : EnvUsesOnlyDeclared env)
    (hTyCl : ((v2Obs_singleVd U params vIt resLvl hasLEB isKB).indTypeExpr vIt).ClosedN 0)
    (hTyNo : ((v2Obs_singleVd U params vIt resLvl hasLEB isKB).indTypeExpr vIt).hasConst
      (· == vIt.name) = false)
    (hTyEquiv : ∀ {ls1 ls2 : List VLevel},
      ls1.length = U → ls2.length = U →
      (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) →
      VLevel.ListEquiv ls1 ls2 → okInd (ls1.map (VLevel.eval v)) →
      ∃ u : VLevel, u.eval v ≤ 8 ∧
        IsDefEqB (fun k => k ≤ 8) budSub env U v []
          (((v2Obs_singleVd U params vIt resLvl hasLEB isKB).indTypeExpr vIt).instL ls1)
          (((v2Obs_singleVd U params vIt resLvl hasLEB isKB).indTypeExpr vIt).instL ls2)
          (.sort u)) :
    let vd := v2Obs_singleVd U params vIt resLvl hasLEB isKB
    let ty := vd.indTypeExpr vIt
    ∀ {Γ : List VExpr} {e1 e2 T : VExpr},
      IsDefEqB (fun k => k ≤ 8) (addIndTypesBudget budSub vd okInd) (vd.addIndTypes env)
        U v Γ e1 e2 T →
      ∃ L : List (List VLevel),
        (∀ ls ∈ L, ls.length = U ∧ (∀ l ∈ ls, l.WF U) ∧ okInd (ls.map (VLevel.eval v))) ∧
        ∀ L' : List (List VLevel), (∀ x ∈ L, x ∈ L') →
          IsDefEqB (fun k => k ≤ 8) budSub env U v
            (pp_substCtx U vIt.name L' Γ ++ L'.map (ty.instL ·))
            (pp_substInd U vIt.name L' Γ.length e1)
            (pp_substInd U vIt.name L' Γ.length e2)
            (pp_substInd U vIt.name L' Γ.length T) := by
  dsimp only
  let vd := v2Obs_singleVd U params vIt resLvl hasLEB isKB
  let ty := vd.indTypeExpr vIt
  have hNoOfEnv : ∀ {e : VExpr}, e.hasConst (fun n => (env.constants n).isNone) = false →
      e.hasConst (· == vIt.name) = false := fun h =>
    pp_hasConst_mono (fun n hn => by
      have heq : n = vIt.name := eq_of_beq hn; subst heq; simp [hFresh]) h
  intro Γ e1 e2 T h
  induction h with
  | bvar hl =>
    exact ⟨[], (fun _ hm => nomatch hm), fun L' _ => .bvar (pp_vLookup_substCtx U vIt.name L' _ hl)⟩
  | symm _ ih =>
    obtain ⟨L, hLV, hD⟩ := ih
    exact ⟨L, hLV, fun L' hS => .symm (hD L' hS)⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨L1, hV1, hD1⟩ := ih1; obtain ⟨L2, hV2, hD2⟩ := ih2
    exact ⟨L1 ++ L2, fun x hx => (List.mem_append.mp hx).elim (hV1 x) (hV2 x), fun L' hS =>
      .trans (hD1 L' fun x hx => hS x (List.mem_append_left L2 hx))
        (hD2 L' fun x hx => hS x (List.mem_append_right L1 hx))⟩
  | sortDF h1 h2 heq hB =>
    exact ⟨[], (fun _ hm => nomatch hm), fun _ _ => .sortDF h1 h2 heq hB⟩
  | @constDF Γ0 c ci ls1 ls2 hc hl1 hl2 hw1 hw2 heq hok =>
    by_cases hcn : c = vIt.name
    · subst hcn
      have hciEq : ci = ⟨U, ty⟩ := by
        simp [VInductDecl.addIndTypes, v2Obs_singleVd, Spec.VEnv.addConstRaw] at hc
        exact hc.symm
      subst hciEq
      have hok1 : okInd (ls1.map (VLevel.eval v)) := by
        simpa [addIndTypesBudget, VInductDecl.indNames, v2Obs_singleVd] using hok
      let lsC := canonLevels U ls1
      obtain ⟨hLenC, hWfC, hEqC⟩ := canonLevels_spec hw1
      have hMapC : lsC.map (VLevel.eval v) = ls1.map (VLevel.eval v) :=
        (vLevel_listEquiv_map_eval hEqC v).symm
      have hokC : okInd (lsC.map (VLevel.eval v)) := hMapC.symm ▸ hok1
      have hEq12C : canonLevels U ls2 = lsC := (canonLevels_eq_wf hw1 heq).symm
      refine ⟨[lsC], fun x hx => by
          rcases List.mem_singleton.mp hx with rfl
          exact ⟨hLenC.trans hl1, hWfC, hokC⟩, fun L' hS => ?_⟩
      obtain ⟨hlt, hget⟩ := pp_idxOf_spec (hS lsC List.mem_cons_self)
      have hLu : VLookup (pp_substCtx U vIt.name L' Γ0 ++ L'.map (ty.instL ·))
          (Γ0.length + pp_idxOf L' lsC) (ty.instL lsC) := by
        have hL0 := pp_vLookup_append_closed (pp_substCtx U vIt.name L' Γ0)
          (Δ := L'.map (ty.instL ·)) (j := pp_idxOf L' lsC) (by simp [hlt])
          (by simp only [List.getElem_map, hget]; exact VExpr.closedN_instL hTyCl)
        simpa only [pp_substCtx_length, List.getElem_map, hget] using hL0
      obtain ⟨u, hBu, hTyEq⟩ := hTyEquiv (hLenC.trans hl1) hl1 hWfC hw1
        (VLevel.listEquiv_symm hEqC) hokC
      have hTyEqW := IsDefEqB.weakenN (Δ := pp_substCtx U vIt.name L' Γ0 ++ L'.map (ty.instL ·))
        hcl hTyEq
      rw [VExpr.liftN_closed (VExpr.closedN_instL hTyCl),
          VExpr.liftN_closed (VExpr.closedN_instL hTyCl)] at hTyEqW
      have hTyId : pp_substInd U vIt.name L' Γ0.length (ty.instL ls1) = ty.instL ls1 :=
        pp_substInd_id_of_noConst U vIt.name L' Γ0.length (by rw [hasConst_instL]; exact hTyNo)
      rw [hTyId]
      simp only [pp_substInd, BEq.rfl, ↓reduceIte, hEq12C]
      exact .defeq hBu (by simpa [VExpr.liftN] using hTyEqW) (.bvar hLu)
    · have hBeqF : (c == vIt.name) = false := beq_eq_false_iff_ne.mpr hcn
      have hcEnv : env.constants c = some ci := by
        simpa [VInductDecl.addIndTypes, v2Obs_singleVd, Spec.VEnv.addConstRaw, hcn] using hc
      have hokEnv : budSub.okConst c (ls1.map (VLevel.eval v)) := by
        simp only [addIndTypesBudget, VInductDecl.indNames, v2Obs_singleVd, List.map_cons,
          List.map_nil, List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hok
        rwa [ite_eq_right hcn] at hok
      refine ⟨[], (fun _ hm => nomatch hm), fun L' _ => ?_⟩
      have hTyId : pp_substInd U vIt.name L' Γ0.length (ci.type.instL ls1) = ci.type.instL ls1 :=
        pp_substInd_id_of_noConst U vIt.name L' Γ0.length
          (by rw [hasConst_instL]; exact hNoOfEnv (hUses.1 c ci hcEnv))
      rw [hTyId]
      simp only [pp_substInd, hBeqF, Bool.false_eq_true, ↓reduceIte]
      exact .constDF hcEnv hl1 hl2 hw1 hw2 heq hokEnv
  | @appDF Γ0 f1 f2 a1 a2 A B _ _ ihf iha =>
    obtain ⟨L1, hV1, hD1⟩ := ihf; obtain ⟨L2, hV2, hD2⟩ := iha
    refine ⟨L1 ++ L2, fun x hx => (List.mem_append.mp hx).elim (hV1 x) (hV2 x), fun L' hS => ?_⟩
    have hI := pp_substInd_inst U vIt.name L' B a1 Γ0.length 0 (Nat.zero_le _)
    simp only [Nat.sub_zero] at hI
    rw [← hI]
    exact .appDF (hD1 L' fun x hx => hS x (List.mem_append_left L2 hx))
      (hD2 L' fun x hx => hS x (List.mem_append_right L1 hx))
  | lamDF hBu _ _ ihA ihb =>
    obtain ⟨L1, hV1, hD1⟩ := ihA; obtain ⟨L2, hV2, hD2⟩ := ihb
    exact ⟨L1 ++ L2, fun x hx => (List.mem_append.mp hx).elim (hV1 x) (hV2 x), fun L' hS =>
      .lamDF hBu (hD1 L' fun x hx => hS x (List.mem_append_left L2 hx))
        (hD2 L' fun x hx => hS x (List.mem_append_right L1 hx))⟩
  | forallEDF hBu hBw _ _ ihA ihB =>
    obtain ⟨L1, hV1, hD1⟩ := ihA; obtain ⟨L2, hV2, hD2⟩ := ihB
    exact ⟨L1 ++ L2, fun x hx => (List.mem_append.mp hx).elim (hV1 x) (hV2 x), fun L' hS =>
      .forallEDF hBu hBw (hD1 L' fun x hx => hS x (List.mem_append_left L2 hx))
        (hD2 L' fun x hx => hS x (List.mem_append_right L1 hx))⟩
  | defeq hBu _ _ ihAB ihe =>
    obtain ⟨L1, hV1, hD1⟩ := ihAB; obtain ⟨L2, hV2, hD2⟩ := ihe
    exact ⟨L1 ++ L2, fun x hx => (List.mem_append.mp hx).elim (hV1 x) (hV2 x), fun L' hS =>
      .defeq hBu (hD1 L' fun x hx => hS x (List.mem_append_left L2 hx))
        (hD2 L' fun x hx => hS x (List.mem_append_right L1 hx))⟩
  | @beta Γ0 A b a B u hBu _ _ _ ihA ihb iha =>
    obtain ⟨L1, hV1, hD1⟩ := ihA; obtain ⟨L2, hV2, hD2⟩ := ihb; obtain ⟨L3, hV3, hD3⟩ := iha
    refine ⟨L1 ++ L2 ++ L3, fun x hx => by
        rcases List.mem_append.mp hx with h12 | h3
        · exact (List.mem_append.mp h12).elim (hV1 x) (hV2 x)
        · exact hV3 x h3, fun L' hS => ?_⟩
    have hIb := pp_substInd_inst U vIt.name L' b a Γ0.length 0 (Nat.zero_le _)
    have hIB := pp_substInd_inst U vIt.name L' B a Γ0.length 0 (Nat.zero_le _)
    simp only [Nat.sub_zero] at hIb hIB
    rw [← hIb, ← hIB]
    exact .beta hBu
      (hD1 L' fun x hx => hS x (List.mem_append_left L3 (List.mem_append_left L2 hx)))
      (hD2 L' fun x hx => hS x (List.mem_append_left L3 (List.mem_append_right L1 hx)))
      (hD3 L' fun x hx => hS x (List.mem_append_right (L1 ++ L2) hx))
  | @eta Γ0 f A B u hBu _ _ ihf ihA =>
    obtain ⟨L1, hV1, hD1⟩ := ihf; obtain ⟨L2, hV2, hD2⟩ := ihA
    refine ⟨L1 ++ L2, fun x hx => (List.mem_append.mp hx).elim (hV1 x) (hV2 x), fun L' hS => ?_⟩
    have hLf := pp_substInd_liftN U vIt.name L' f Γ0.length 1 0 (Nat.zero_le _)
    have hE := IsDefEqB.eta hBu (hD1 L' fun x hx => hS x (List.mem_append_left L2 hx))
      (hD2 L' fun x hx => hS x (List.mem_append_right L1 hx))
    simpa only [pp_substInd, hLf] using hE
  | proofIrrel _ _ _ ihp ih1 ih2 =>
    obtain ⟨L1, hV1, hD1⟩ := ihp; obtain ⟨L2, hV2, hD2⟩ := ih1; obtain ⟨L3, hV3, hD3⟩ := ih2
    exact ⟨L1 ++ L2 ++ L3, fun x hx => by
        rcases List.mem_append.mp hx with h12 | h3
        · exact (List.mem_append.mp h12).elim (hV1 x) (hV2 x)
        · exact hV3 x h3, fun L' hS =>
      .proofIrrel
        (hD1 L' fun x hx => hS x (List.mem_append_left L3 (List.mem_append_left L2 hx)))
        (hD2 L' fun x hx => hS x (List.mem_append_left L3 (List.mem_append_right L1 hx)))
        (hD3 L' fun x hx => hS x (List.mem_append_right (L1 ++ L2) hx))⟩
  | @extra Γ0 df ls hdf hlen hw hok =>
    have hD := hUses.2 df hdf
    refine ⟨[], (fun _ hm => nomatch hm), fun L' _ => ?_⟩
    rw [pp_substInd_id_of_noConst U vIt.name L' Γ0.length
          (by rw [hasConst_instL]; exact hNoOfEnv hD.1),
      pp_substInd_id_of_noConst U vIt.name L' Γ0.length
        (by rw [hasConst_instL]; exact hNoOfEnv hD.2.1),
      pp_substInd_id_of_noConst U vIt.name L' Γ0.length
        (by rw [hasConst_instL]; exact hNoOfEnv hD.2.2)]
    exact .extra hdf hlen hw hok

private theorem pp_strengthen_sort_of_addIndTypes {budSub : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {params : List VExpr} {resLvl : VLevel}
    {hasLEB isKB : Bool} {vIt : VInductType} {okInd : List Nat → Prop}
    (S : GEnvIndState boundedHierarchy8 budSub env) (hFresh : env.constants vIt.name = none)
    (hvPos : ∀ i < U, 1 ≤ v i)
    (hIndCl : ((v2Obs_singleVd U params vIt resLvl hasLEB isKB).addIndTypes env).Closed)
    (hTyCl : ((v2Obs_singleVd U params vIt resLvl hasLEB isKB).indTypeExpr vIt).ClosedN 0)
    (hTyNo : ((v2Obs_singleVd U params vIt resLvl hasLEB isKB).indTypeExpr vIt).hasConst
      (· == vIt.name) = false)
    (hTyEquiv : ∀ {ls1 ls2 : List VLevel},
      ls1.length = U → ls2.length = U →
      (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) →
      VLevel.ListEquiv ls1 ls2 → okInd (ls1.map (VLevel.eval v)) →
      ∃ u : VLevel, u.eval v ≤ 8 ∧
        IsDefEqB (fun k => k ≤ 8) budSub env U v []
          (((v2Obs_singleVd U params vIt resLvl hasLEB isKB).indTypeExpr vIt).instL ls1)
          (((v2Obs_singleVd U params vIt resLvl hasLEB isKB).indTypeExpr vIt).instL ls2)
          (.sort u))
    {Γ : List VExpr} {F : VExpr} {u : VLevel}
    (hΓNo : ∀ g ∈ Γ, g.hasConst (· == vIt.name) = false)
    (hFNo : F.hasConst (· == vIt.name) = false)
    (hwfΓ : CtxWfB (fun k => k ≤ 8) budSub env U v Γ)
    (huWf : u.WF U) (hBu : u.eval v ≤ 8)
    (hF : HasTypeB (fun k => k ≤ 8)
      (addIndTypesBudget budSub (v2Obs_singleVd U params vIt resLvl hasLEB isKB) okInd)
      ((v2Obs_singleVd U params vIt resLvl hasLEB isKB).addIndTypes env) U v Γ F (.sort u)) :
    ∃ u1 : VLevel, u1.WF U ∧ u.Equiv u1 ∧ u1.eval v ≤ 8 ∧
      (u.eval v + 1 ≤ 8 → u1 = u) ∧
      HasTypeB (fun k => k ≤ 8) budSub env U v Γ F (.sort u1) := by
  let vd := v2Obs_singleVd U params vIt resLvl hasLEB isKB
  let ty := vd.indTypeExpr vIt
  obtain ⟨L, hLV, hD⟩ :=
    pp_isDefEqB_addIndTypes_to_ctx hFresh S.closed S.uses_only hTyCl hTyNo hTyEquiv hF
  let ΔL := L.map (ty.instL ·)
  have hF_ext : HasTypeB (fun k => k ≤ 8) budSub env U v (Γ ++ ΔL) F (.sort u) := by
    have h1 := hD L (fun _ hx => hx)
    rw [pp_substCtx_id_of_noConst U vIt.name L hΓNo,
        pp_substInd_id_of_noConst U vIt.name L Γ.length hFNo,
        pp_substInd_id_of_noConst U vIt.name L Γ.length rfl] at h1
    exact h1
  have hΔL_wf : CtxWfB (fun k => k ≤ 8) budSub env U v ΔL :=
    pp_ctxWfB_of_closed_list S.closed fun d hd => by
      obtain ⟨ls, hlsM, rfl⟩ := List.mem_map.mp hd
      obtain ⟨hl, hw, hok⟩ := hLV ls hlsM
      obtain ⟨u0, hBu0, hEq0⟩ := hTyEquiv hl hl hw hw (VLevel.listEquiv_refl _) hok
      exact ⟨VExpr.closedN_instL hTyCl, u0, hBu0, hEq0⟩
  have hwfExt := pp_ctxWfB_append_right_closed S.closed hΔL_wf hwfΓ
  have hLift := pp_ctxLift_closed_append_right ΔL Γ (pp_ctxWfB_closedN S.closed hwfΓ)
  have hFCl : F.ClosedN Γ.length := (isDefEqB_closedN hIndCl hF).1
  have hF_lifted : HasTypeB (fun k => k ≤ 8) budSub env U v (Γ ++ ΔL)
      (F.liftN ΔL.length Γ.length) (.sort u) := by
    rwa [VExpr.liftN_closed hFCl]
  obtain ⟨T0, hF0⟩ := v2IndSem_ctx_strengthen_isDefEqB boundedHierarchy8 S hvPos F hwfΓ hwfExt hLift
    hF_lifted
  obtain ⟨M, hM, _⟩ := S.to_gEnvModel_with_tag U v hvPos
  obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB boundedHierarchy8 budSub env U v S.closed hvPos hM hwfΓ
  obtain ⟨pre, mid, suf, hpre, hmid, hρ0, hG'⟩ :=
    gEnvRel_ctxLift boundedHierarchy8 budSub env U v S.closed hvPos hM hLift hwfExt hS0.to_envRel
  have hS := isDefEqB_type_uniq_wf boundedHierarchy8 budSub env U v S.closed hvPos hM S.syn_inv
    hwfExt (IsDefEqB.liftN S.closed hLift hF0) hF_lifted
  have hEv : gEval boundedHierarchy8 budSub env U v M ρ0 T0 =
      gSort boundedHierarchy8 budSub env U v u := by
    have h1 := hS.gEval_eq boundedHierarchy8 budSub env U v S.closed hvPos hM hG'
    rw [← hmid, ← hpre] at h1
    rw [gEval_liftN boundedHierarchy8 budSub env U v M T0 pre mid suf] at h1
    simpa only [← hρ0, gEval] using h1
  have hS0' : SpineTyEq (fun k => k ≤ 8) budSub env U v Γ T0 (.sort u) :=
    spineTyEq_of_gEval_eq_id boundedHierarchy8 budSub env U v S.closed hvPos
      (isDefEqB_closedN_type (fun k => k ≤ 8) budSub env U v S.closed hS0.to_envRel.ctxClosed hF0)
      trivial
      (gEval_sound_sem_isDefEqB boundedHierarchy8 budSub env U v S.closed hvPos hM hF0
        hS0.to_envRel).2.1 ⟨huWf, hBu⟩
      (gEval_sound_rel_isDefEqB boundedHierarchy8 budSub env U v S.closed hvPos hM hF0 hS0).1
      (by simp only [gSpineSyn, gEval, vExprInstSub]; unfold gSort; dsimp only
          rw [gSyn_gType, decKSet_encKSet]
          exact gSortSyn_self (fun k => k ≤ 8) budSub env U v huWf Γ)
      (hEv.symm ▸ isGType_gSort boundedHierarchy8 budSub env U v huWf hBu) hEv
  obtain ⟨u1, hwu1, heq1, hF1⟩ := ((IsDefEqTopB.ofB hF0 hS0').to_tyEqGen_sort S.closed).hasType_l
  have hBu1 : u1.eval v ≤ 8 := heq1 v ▸ hBu
  by_cases hB1 : u.eval v + 1 ≤ 8
  · have hB1' : u1.eval v + 1 ≤ 8 := heq1 v ▸ hB1
    have hSortEq : IsDefEqB (fun k => k ≤ 8) budSub env U v Γ (.sort u1) (.sort u)
        (.sort (.succ u1)) := .sortDF hwu1 huWf (VLevel.equiv_symm heq1) hB1'
    exact ⟨u, huWf, VLevel.equiv_refl u, hBu, fun _ => rfl, .defeq (u := .succ u1) hB1' hSortEq hF1⟩
  · exact ⟨u1, hwu1, heq1, hBu1, fun h => False.elim (hB1 h), hF1⟩

private theorem pp_strengthen_term_of_addIndTypes {budSub : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {params : List VExpr} {resLvl : VLevel}
    {hasLEB isKB : Bool} {vIt : VInductType} {okInd : List Nat → Prop}
    (S : GEnvIndState boundedHierarchy8 budSub env) (hFresh : env.constants vIt.name = none)
    (hvPos : ∀ i < U, 1 ≤ v i)
    (hIndCl : ((v2Obs_singleVd U params vIt resLvl hasLEB isKB).addIndTypes env).Closed)
    (hTyCl : ((v2Obs_singleVd U params vIt resLvl hasLEB isKB).indTypeExpr vIt).ClosedN 0)
    (hTyNo : ((v2Obs_singleVd U params vIt resLvl hasLEB isKB).indTypeExpr vIt).hasConst
      (· == vIt.name) = false)
    (hTyEquiv : ∀ {ls1 ls2 : List VLevel},
      ls1.length = U → ls2.length = U →
      (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) →
      VLevel.ListEquiv ls1 ls2 → okInd (ls1.map (VLevel.eval v)) →
      ∃ u : VLevel, u.eval v ≤ 8 ∧
        IsDefEqB (fun k => k ≤ 8) budSub env U v []
          (((v2Obs_singleVd U params vIt resLvl hasLEB isKB).indTypeExpr vIt).instL ls1)
          (((v2Obs_singleVd U params vIt resLvl hasLEB isKB).indTypeExpr vIt).instL ls2)
          (.sort u))
    {Γ : List VExpr} {a J : VExpr} {uJ : VLevel}
    (hΓNo : ∀ g ∈ Γ, g.hasConst (· == vIt.name) = false)
    (haNo : a.hasConst (· == vIt.name) = false) (hJNo : J.hasConst (· == vIt.name) = false)
    (hwfΓ : CtxWfB (fun k => k ≤ 8) budSub env U v Γ)
    (hBuJ : uJ.eval v ≤ 8) (hJ : HasTypeB (fun k => k ≤ 8) budSub env U v Γ J (.sort uJ))
    (ha : HasTypeB (fun k => k ≤ 8)
      (addIndTypesBudget budSub (v2Obs_singleVd U params vIt resLvl hasLEB isKB) okInd)
      ((v2Obs_singleVd U params vIt resLvl hasLEB isKB).addIndTypes env) U v Γ a J) :
    HasTypeB (fun k => k ≤ 8) budSub env U v Γ a J := by
  let vd := v2Obs_singleVd U params vIt resLvl hasLEB isKB
  let ty := vd.indTypeExpr vIt
  obtain ⟨L, hLV, hD⟩ :=
    pp_isDefEqB_addIndTypes_to_ctx hFresh S.closed S.uses_only hTyCl hTyNo hTyEquiv ha
  let ΔL := L.map (ty.instL ·)
  have ha_ext : HasTypeB (fun k => k ≤ 8) budSub env U v (Γ ++ ΔL) a J := by
    have h1 := hD L (fun _ hx => hx)
    rw [pp_substCtx_id_of_noConst U vIt.name L hΓNo,
        pp_substInd_id_of_noConst U vIt.name L Γ.length haNo,
        pp_substInd_id_of_noConst U vIt.name L Γ.length hJNo] at h1
    exact h1
  have hΔL_wf : CtxWfB (fun k => k ≤ 8) budSub env U v ΔL :=
    pp_ctxWfB_of_closed_list S.closed fun d hd => by
      obtain ⟨ls, hlsM, rfl⟩ := List.mem_map.mp hd
      obtain ⟨hl, hw, hok⟩ := hLV ls hlsM
      obtain ⟨u0, hBu0, hEq0⟩ := hTyEquiv hl hl hw hw (VLevel.listEquiv_refl _) hok
      exact ⟨VExpr.closedN_instL hTyCl, u0, hBu0, hEq0⟩
  have hwfExt := pp_ctxWfB_append_right_closed S.closed hΔL_wf hwfΓ
  have hLift := pp_ctxLift_closed_append_right ΔL Γ (pp_ctxWfB_closedN S.closed hwfΓ)
  have haCl : a.ClosedN Γ.length := (isDefEqB_closedN hIndCl ha).1
  have hJCl : J.ClosedN Γ.length := (isDefEqB_closedN S.closed hJ).1
  have ha_lifted : HasTypeB (fun k => k ≤ 8) budSub env U v (Γ ++ ΔL)
      (a.liftN ΔL.length Γ.length) (J.liftN ΔL.length Γ.length) := by
    rwa [VExpr.liftN_closed haCl, VExpr.liftN_closed hJCl]
  obtain ⟨T0, ha0⟩ := v2IndSem_ctx_strengthen_isDefEqB boundedHierarchy8 S hvPos a hwfΓ hwfExt hLift
    ha_lifted
  obtain ⟨M, hM, _⟩ := S.to_gEnvModel_with_tag U v hvPos
  obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB boundedHierarchy8 budSub env U v S.closed hvPos hM hwfΓ
  obtain ⟨pre, mid, suf, hpre, hmid, hρ0, hG'⟩ :=
    gEnvRel_ctxLift boundedHierarchy8 budSub env U v S.closed hvPos hM hLift hwfExt hS0.to_envRel
  have hS := isDefEqB_type_uniq_wf boundedHierarchy8 budSub env U v S.closed hvPos hM S.syn_inv
    hwfExt (IsDefEqB.liftN S.closed hLift ha0) ha_lifted
  have hEv : gEval boundedHierarchy8 budSub env U v M ρ0 T0 =
      gEval boundedHierarchy8 budSub env U v M ρ0 J := by
    have h1 := hS.gEval_eq boundedHierarchy8 budSub env U v S.closed hvPos hM hG'
    rw [← hmid, ← hpre] at h1
    rw [gEval_liftN boundedHierarchy8 budSub env U v M T0 pre mid suf,
        gEval_liftN boundedHierarchy8 budSub env U v M J pre mid suf] at h1
    simpa only [← hρ0] using h1
  obtain ⟨_, _, hMemJ, hGTJ⟩ :=
    gEval_sound_sem_isDefEqB boundedHierarchy8 budSub env U v S.closed hvPos hM hJ hS0.to_envRel
  have hwuJ : uJ.WF U :=
    isDefEqB_levelWF_type (fun k => k ≤ 8) budSub env U v S.closed hS0.to_envRel.ctxLevelWF hJ
  simp only [gSpineCar, gEval,
    gEffCar_gSort boundedHierarchy8 budSub env U v hwuJ hBuJ] at hMemJ
  have hIsJ := isGType_of_mem_gSortCar boundedHierarchy8 budSub env U v hBuJ hMemJ
  obtain ⟨_, hRelJ, _, hPiJ, _⟩ :=
    gEval_sound_rel_isDefEqB boundedHierarchy8 budSub env U v S.closed hvPos hM hJ hS0
  have hSynJ : gSpineSyn boundedHierarchy8 budSub env U v M ρ0 J Γ (idSub Γ.length) := by
    cases hEqJ : J with
    | forallE A0 B0 => rw [← hEqJ]; exact hPiJ uJ hwuJ hBuJ hMemJ A0 B0 hEqJ
    | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
      simp only [gSpineRel, gEval,
        gEffRel_gSort boundedHierarchy8 budSub env U v hwuJ hBuJ hMemJ] at hRelJ
      simpa [gSpineSyn, hEqJ] using hRelJ
  have hS0' : SpineTyEq (fun k => k ≤ 8) budSub env U v Γ T0 J :=
    spineTyEq_of_gEval_eq_id boundedHierarchy8 budSub env U v S.closed hvPos
      (isDefEqB_closedN_type (fun k => k ≤ 8) budSub env U v S.closed hS0.to_envRel.ctxClosed ha0)
      hJCl
      (gEval_sound_sem_isDefEqB boundedHierarchy8 budSub env U v S.closed hvPos hM ha0
        hS0.to_envRel).2.1 (hGTJ uJ hwuJ hBuJ hMemJ).1
      (gEval_sound_rel_isDefEqB boundedHierarchy8 budSub env U v S.closed hvPos hM ha0 hS0).1
      hSynJ (hEv.symm ▸ hIsJ) hEv
  exact (IsDefEqTopB.ofB ha0 hS0').to_isDefEqB_of_hasTypeB boundedHierarchy8 budSub env U v S.closed
    hvPos hM S.syn_inv hwfΓ hBuJ hJ

/-! ## 2. Universal Non-Recursive Strengthening & Unrestricted Stage-3 Upgrade -/

public section

/-- **Universal Non-Recursive Strengthening (`v2IndSem_nonRec_strengthen_polyProp`):**
strengthens BOTH `VCtorFieldsWFB` AND `VIndexArgsWFB` from `(budInd, vd.addIndTypes env)` back to
`(budSub, env)` for **100% of non-recursive inductives** — monomorphic or polymorphic, `Prop`,
`Sort u`, `Type u`, `Type (max u v)`, `PUnit.{u}`, `Option.{u}`, `Prod.{u, v}`, `Eq.{u}`, `False`,
`True`, `And`, `Nat` — with ZERO `lps = []`, ZERO `¬ resLvl.IsZero`, and ZERO `hDummyLvl`! -/
theorem v2IndSem_nonRec_strengthen_polyProp {budSub : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {params indices : List VExpr} {resLvl : VLevel}
    {hasLEB isKB : Bool} {vIt : VInductType} {okInd : List Nat → Prop}
    (S : GEnvIndState boundedHierarchy8 budSub env) (hItEq : vIt.indices = indices)
    (hFresh : env.constants vIt.name = none) (hvPos : ∀ i < U, 1 ≤ v i)
    (hResWf : resLvl.WF U)
    (hParamsWF : VTelescopeWFB (fun k => k ≤ 8) budSub env U v [] params)
    (hIndicesWF : VTelescopeWFB (fun k => k ≤ 8) budSub env U v params.reverse indices)
    (hTyEquiv : ∀ {ls1 ls2 : List VLevel},
      ls1.length = U → ls2.length = U →
      (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) →
      VLevel.ListEquiv ls1 ls2 → okInd (ls1.map (VLevel.eval v)) →
      ∃ u : VLevel, u.eval v ≤ 8 ∧
        IsDefEqB (fun k => k ≤ 8) budSub env U v []
          (((v2Obs_singleVd U params vIt resLvl hasLEB isKB).indTypeExpr vIt).instL ls1)
          (((v2Obs_singleVd U params vIt resLvl hasLEB isKB).indTypeExpr vIt).instL ls2)
          (.sort u))
    {c : VInductCtor}
    (hFieldsNo : ∀ f ∈ c.fields, f.hasConst (· == vIt.name) = false)
    (hIdxsNo : ∀ idx ∈ c.indices, idx.hasConst (· == vIt.name) = false)
    (hFields :
      let vd := v2Obs_singleVd U params vIt resLvl hasLEB isKB
      VCtorFieldsWFB (fun k => k ≤ 8) (addIndTypesBudget budSub vd okInd) vd
        (vd.addIndTypes env) v 0 params.reverse c.fields c.fieldSorts)
    (hIdxs :
      let vd := v2Obs_singleVd U params vIt resLvl hasLEB isKB
      VIndexArgsWFB (fun k => k ≤ 8) (addIndTypesBudget budSub vd okInd)
        (vd.addIndTypes env) U params.length c.fields.length v
        (c.fields.reverse ++ params.reverse) [] c.indices indices) :
    let vd := v2Obs_singleVd U params vIt resLvl hasLEB isKB
    ∃ fs' : List VLevel,
      VLevel.ListEquiv c.fieldSorts fs' ∧
      ((∀ u ∈ c.fieldSorts, u.eval v + 1 ≤ 8) → fs' = c.fieldSorts) ∧
      VCtorFieldsWFB (fun k => k ≤ 8) budSub vd env v 0 params.reverse c.fields fs' ∧
      VIndexArgsWFB (fun k => k ≤ 8) budSub env U params.length c.fields.length v
        (c.fields.reverse ++ params.reverse) [] c.indices indices := by
  dsimp only at hFields hIdxs ⊢
  let vd := v2Obs_singleVd U params vIt resLvl hasLEB isKB
  have hIndCl : (vd.addIndTypes env).Closed :=
    v2Obs_addIndTypes_closed_of_teleWFB (vIt := vIt) hItEq S.closed hResWf hParamsWF hIndicesWF
  have hTyCl : (vd.indTypeExpr vIt).ClosedN 0 :=
    (hIndCl.1 vIt.name ⟨U, vd.indTypeExpr vIt⟩
      (by simp [VInductDecl.addIndTypes, vd, v2Obs_singleVd, Spec.VEnv.addConstRaw])).2
  have hTeleWF : VTelescopeWFB (fun k => k ≤ 8) budSub env U v [] (params ++ indices) :=
    pp_teleWFB_append hParamsWF (by simpa using hIndicesWF)
  have hTeleNo : ∀ e ∈ params ++ indices, e.hasConst (· == vIt.name) = false :=
    v2Obs_teleWFB_hasConst_false hFresh S.uses_only (fun _ h => by cases h) hTeleWF
  have hParNo : ∀ p ∈ params, p.hasConst (· == vIt.name) = false :=
    fun p hp => hTeleNo p (List.mem_append_left _ hp)
  have hIndNo : ∀ idx ∈ indices, idx.hasConst (· == vIt.name) = false :=
    fun idx hidx => hTeleNo idx (List.mem_append_right _ hidx)
  have hTyNo : (vd.indTypeExpr vIt).hasConst (· == vIt.name) = false := by
    have hF : ∀ (xs : List VExpr), (∀ x ∈ xs, x.hasConst (· == vIt.name) = false) →
        (VExpr.foralls xs (.sort resLvl)).hasConst (· == vIt.name) = false := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro hxs
        change (x.hasConst (· == vIt.name) ||
          (VExpr.foralls xs (.sort resLvl)).hasConst (· == vIt.name)) = false
        rw [hxs x List.mem_cons_self, ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))]; rfl
    change (VExpr.foralls (params ++ vIt.indices) (.sort resLvl)).hasConst (· == vIt.name) = false
    rw [hItEq]; exact hF _ hTeleNo
  have hParWfB : CtxWfB (fun k => k ≤ 8) budSub env U v params.reverse := by
    simpa using pp_teleWFB_to_ctxWfB .nil hParamsWF
  have hStrF : ∀ {fi : Nat} {Γ fs : List VExpr} {ss : List VLevel},
      (∀ g ∈ Γ, g.hasConst (· == vIt.name) = false) →
      (∀ f ∈ fs, f.hasConst (· == vIt.name) = false) →
      CtxWfB (fun k => k ≤ 8) budSub env U v Γ →
      VCtorFieldsWFB (fun k => k ≤ 8) (addIndTypesBudget budSub vd okInd) vd
        (vd.addIndTypes env) v fi Γ fs ss →
      ∃ ss' : List VLevel,
        VLevel.ListEquiv ss ss' ∧
        ((∀ u ∈ ss, u.eval v + 1 ≤ 8) → ss' = ss) ∧
        VCtorFieldsWFB (fun k => k ≤ 8) budSub vd env v fi Γ fs ss' ∧
        CtxWfB (fun k => k ≤ 8) budSub env U v (fs.reverse ++ Γ) := by
    intro fi Γ fs ss hΓ hfs hwf h
    induction h with
    | nil => exact ⟨[], .nil, fun _ => rfl, .nil, hwf⟩
    | @cons fi' Γ' F' Fs' u' ss' huWf hLe hBu hF hPos _ ih =>
      have hFNo := hfs F' List.mem_cons_self
      obtain ⟨u1, hwu1, heq1, hBu1, hKeep1, hF1⟩ :=
        pp_strengthen_sort_of_addIndTypes S hFresh hvPos hIndCl hTyCl hTyNo hTyEquiv
          hΓ hFNo hwf huWf hBu hF
      have hLe1 : u1.LE vd.level ∨ vd.level.IsZero :=
        hLe.imp (fun hle ρ => by rw [← heq1 ρ]; exact hle ρ) id
      obtain ⟨ss1', hEqR, hKeepR, hWfbR, hCtxR⟩ :=
        ih (fun g hg => (List.mem_cons.mp hg).elim (· ▸ hFNo) (hΓ g))
           (fun f hf => hfs f (List.mem_cons_of_mem _ hf)) (.cons hwf hBu1 hF1)
      refine ⟨u1 :: ss1', .cons heq1 hEqR, fun hAll => ?_, .cons hwu1 hLe1 hBu1 hF1 hPos hWfbR,
        by simpa [List.reverse_cons, List.append_assoc] using hCtxR⟩
      rw [hKeep1 (hAll u' List.mem_cons_self),
          hKeepR fun x hx => hAll x (List.mem_cons_of_mem _ hx)]
  obtain ⟨fs', hEqF, hKeepF, hFieldsEnv, hCtorWfB⟩ :=
    hStrF (fun g hg => hParNo g (List.mem_reverse.mp hg)) hFieldsNo hParWfB hFields
  have hΓNo : ∀ g ∈ c.fields.reverse ++ params.reverse, g.hasConst (· == vIt.name) = false := by
    intro g hg
    rcases List.mem_append.mp hg with h1 | h2
    · exact hFieldsNo g (List.mem_reverse.mp h1)
    · exact hParNo g (List.mem_reverse.mp h2)
  have hBvarsNo : ∀ x ∈ VExpr.bvars params.length c.fields.length,
      x.hasConst (· == vIt.name) = false := by
    have go : ∀ n off x, x ∈ VExpr.bvars n off → x.hasConst (· == vIt.name) = false := by
      intro n; induction n with
      | zero => intro _ _ hx; cases hx
      | succ n ih =>
        intro off x hx; rcases List.mem_cons.mp hx with rfl | htl
        · rfl
        · exact ih off x htl
    exact go _ _
  have hIdxCl : ∀ i (hi : i < indices.length), (indices[i]'hi).ClosedN (params.length + i) := by
    intro i hi
    simpa [List.length_reverse] using
      v2Obs_teleWFB_closedN S.closed (pp_ctxWfB_closedN S.closed hParWfB) hIndicesWF i hi
  have hLiftIdx : VTelescopeWFB (fun k => k ≤ 8) budSub env U v
      (c.fields.reverse ++ params.reverse)
      (indices.mapIdx (fun i d => d.liftN c.fields.length i)) := by
    simpa using pp_teleWFB_lift_prefix S.closed c.fields.reverse params.reverse (pre := [])
      (tele := indices) hIndicesWF
  have hStrI : ∀ {prev args tele : List VExpr},
      (∀ p ∈ prev, p.hasConst (· == vIt.name) = false) →
      (∀ a ∈ args, a.hasConst (· == vIt.name) = false) →
      (∀ t ∈ tele, t.hasConst (· == vIt.name) = false) →
      (∀ i (hi : i < tele.length), (tele[i]'hi).ClosedN (prev.length + i + params.length)) →
      VTelescopeWFB (fun k => k ≤ 8) budSub env U v (c.fields.reverse ++ params.reverse)
        (tele.mapIdx (fun i d => pp_instListAt i (d.liftN c.fields.length (prev.length + i))
          prev)) →
      VIndexArgsWFB (fun k => k ≤ 8) (addIndTypesBudget budSub vd okInd) (vd.addIndTypes env)
        U params.length c.fields.length v (c.fields.reverse ++ params.reverse) prev args tele →
      VIndexArgsWFB (fun k => k ≤ 8) budSub env U params.length c.fields.length v
        (c.fields.reverse ++ params.reverse) prev args tele := by
    intro prev args tele hpr ha ht hClT hTele h
    induction h with
    | nil => exact .nil
    | @cons prev' a' as' J' Js' hA _ ih =>
      simp only [List.mapIdx_cons, Nat.add_zero] at hTele
      cases hTele with
      | @cons _ _ uJ _ hBuJ hJ hRestT =>
        have hJCl0 : J'.ClosedN (prev'.length + params.length) := by
          simpa using hClT 0 (Nat.zero_lt_succ _)
        have hJEq : pp_instListAt 0 (J'.liftN c.fields.length prev'.length) prev' =
            J'.instList (VExpr.bvars params.length c.fields.length ++ prev') := by
          rw [pp_instListAt_zero, pp_instList_bvars_eq_liftN params.length c.fields.length prev'
            J' hJCl0]
        rw [hJEq] at hJ hRestT
        have hANo := ha a' List.mem_cons_self
        have hJNo := ht J' List.mem_cons_self
        have hInstNo : (J'.instList (VExpr.bvars params.length c.fields.length ++ prev')).hasConst
            (· == vIt.name) = false :=
          hasConst_instList_false hJNo fun x hx =>
            (List.mem_append.mp hx).elim (hBvarsNo x) (hpr x)
        have hAEnv : HasTypeB (fun k => k ≤ 8) budSub env U v
            (c.fields.reverse ++ params.reverse) a'
            (J'.instList (VExpr.bvars params.length c.fields.length ++ prev')) :=
          pp_strengthen_term_of_addIndTypes S hFresh hvPos hIndCl hTyCl hTyNo hTyEquiv
            hΓNo hANo hInstNo hCtorWfB hBuJ hJ hA
        have hRestSub := pp_teleWFB_subst S.closed hAEnv (pre := []) (by simpa using hRestT)
        simp only [List.mapIdx_nil, List.reverse_nil, List.nil_append, List.length_nil] at hRestSub
        have hRestEq : (Js'.mapIdx (fun i d =>
              pp_instListAt (i + 1) (d.liftN c.fields.length (prev'.length + (i + 1)))
                prev')).mapIdx (fun i d => d.inst a' (0 + i)) =
            Js'.mapIdx (fun i d =>
              pp_instListAt i (d.liftN c.fields.length ((prev' ++ [a']).length + i))
                (prev' ++ [a'])) := by
          apply List.ext_getElem (by simp)
          intro i _ _
          simp only [List.getElem_mapIdx, Nat.zero_add, List.length_append, List.length_singleton]
          rw [pp_instListAt_singleton_right, show prev'.length + 1 + i = prev'.length + (i + 1)
            by omega]
        rw [hRestEq] at hRestSub
        refine .cons hAEnv (ih
          (fun p hp => (List.mem_append.mp hp).elim (hpr p) fun hm => by
            simp only [List.mem_singleton] at hm; exact hm ▸ hANo)
          (fun a ha' => ha a (List.mem_cons_of_mem _ ha'))
          (fun t ht' => ht t (List.mem_cons_of_mem _ ht'))
          (fun i hi => by
            have h1 := hClT (i + 1) (Nat.succ_lt_succ hi)
            simp only [List.getElem_cons_succ, List.length_append, List.length_singleton] at h1 ⊢
            rwa [show prev'.length + 1 + i + params.length =
              prev'.length + (i + 1) + params.length by omega])
          hRestSub)
  have hLiftEq : indices.mapIdx (fun i d =>
      pp_instListAt i (d.liftN c.fields.length (([] : List VExpr).length + i)) []) =
      indices.mapIdx (fun i d => d.liftN c.fields.length i) := by
    apply List.ext_getElem (by simp)
    intro i _ _; simp [pp_instListAt]
  have hIdxsEnv := hStrI (fun _ h => False.elim (List.not_mem_nil h)) hIdxsNo hIndNo
    (fun i hi => by simpa [Nat.zero_add, Nat.add_comm] using hIdxCl i hi)
    (by rw [hLiftEq]; exact hLiftIdx) hIdxs
  exact ⟨fs', hEqF, hKeepF, hFieldsEnv, hIdxsEnv⟩

end

private theorem pp_isPosField_single_ctors {U : Nat} {params indices : List VExpr}
    {nm : VName} {resLvl : VLevel} {hasLEB isKB : Bool} {cs1 cs2 : List VInductCtor} :
    let vd1 : VInductDecl :=
      { uvars := U, params := params, types := [⟨nm, indices, cs1⟩], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    let vd2 : VInductDecl :=
      { uvars := U, params := params, types := [⟨nm, indices, cs2⟩], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    ∀ {k : Nat} {e : VExpr}, vd1.IsPosField k e → vd2.IsPosField k e := by
  intro vd1 vd2
  have hOcc : ∀ x, vd1.hasIndOcc x = vd2.hasIndOcc x := fun _ => rfl
  have hPva : ∀ d x, vd1.parseValidIndApp d x = vd2.parseValidIndApp d x := fun d x => by
    unfold VInductDecl.parseValidIndApp VInductDecl.findIndIdx
    simp only [vd1, vd2, VInductDecl.indLvls, VInductDecl.numParams,
      VInductDecl.hasIndOcc, VInductDecl.indNames]
    cases x.getAppFn with
    | const c ls =>
      simp only [VInductDecl.findIndIdx.go]
      by_cases hc : (nm == c) = true <;> simp [hc]
    | bvar _ | sort _ | app _ _ | lam _ _ | forallE _ _ => rfl
  have hRecAux : ∀ k acc x, vd1.parseRecFieldAux k acc x = vd2.parseRecFieldAux k acc x := by
    intro k acc x; induction x generalizing acc with
    | forallE A B _ ihB =>
      unfold VInductDecl.parseRecFieldAux
      rw [hOcc A]
      by_cases hA : vd2.hasIndOcc A = true
      · simp [hA]
      · simp [hA, ihB]
    | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
      unfold VInductDecl.parseRecFieldAux; rw [hPva]
  intro k e h
  rcases h with h1 | h2
  · exact Or.inl (hOcc e ▸ h1)
  · right; unfold VInductDecl.parseRecField at h2 ⊢; rwa [← hRecAux]

private theorem pp_ctorFieldsWFCastB_single_ctors {InBound : Nat → Prop} {bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {U : Nat} {v : Nat → Nat} {params indices : List VExpr} {nm : VName}
    {resLvl : VLevel} {hasLEB isKB : Bool} {cs1 cs2 : List VInductCtor} :
    let vd1 : VInductDecl :=
      { uvars := U, params := params, types := [⟨nm, indices, cs1⟩], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    let vd2 : VInductDecl :=
      { uvars := U, params := params, types := [⟨nm, indices, cs2⟩], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    ∀ {fi : Nat} {Γ fs : List VExpr} {ss : List VLevel},
      V2IndObsCtorFieldsWFCastB InBound bud vd1 env oc v fi Γ fs ss →
      V2IndObsCtorFieldsWFCastB InBound bud vd2 env oc v fi Γ fs ss := by
  intro vd1 vd2 fi Γ fs ss h
  induction fs generalizing fi Γ ss with
  | nil => cases ss with | nil => trivial | cons _ _ => exact False.elim h
  | cons _ _ ih =>
    cases ss with
    | nil => exact False.elim h
    | cons _ _ =>
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        pp_isPosField_single_ctors (cs1 := cs1) (cs2 := cs2) h.2.2.2.2.1, ih h.2.2.2.2.2⟩

private theorem pp_ctorFieldsWFB_single_ctors {InBound : Nat → Prop} {bud : VBudget}
    {env : Spec.VEnv} {U : Nat} {v : Nat → Nat} {params indices : List VExpr} {nm : VName}
    {resLvl : VLevel} {hasLEB isKB : Bool} {cs1 cs2 : List VInductCtor} :
    let vd1 : VInductDecl :=
      { uvars := U, params := params, types := [⟨nm, indices, cs1⟩], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    let vd2 : VInductDecl :=
      { uvars := U, params := params, types := [⟨nm, indices, cs2⟩], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    ∀ {fi : Nat} {Γ fs : List VExpr} {ss : List VLevel},
      VCtorFieldsWFB InBound bud vd1 env v fi Γ fs ss →
      VCtorFieldsWFB InBound bud vd2 env v fi Γ fs ss := by
  intro vd1 vd2 fi Γ fs ss h
  induction h with
  | nil => exact .nil
  | cons h1 h2 h3 h4 h5 _ ih =>
    exact .cons h1 h2 h3 h4 (pp_isPosField_single_ctors (cs1 := cs1) (cs2 := cs2) h5) ih

private theorem pp_st3_replace_fieldSorts {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors vCtors' : List VInductCtor}
    {okInd : List Nat → Prop} {isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool}
    {m3 : Mem 64}
    (hLen : vCtors'.length = vCtors.length)
    (hRel : ∀ (i : Nat) (h1 : i < vCtors.length) (h2 : i < vCtors'.length),
      (vCtors'[i]'h2).name = (vCtors[i]'h1).name ∧
      (vCtors'[i]'h2).fields = (vCtors[i]'h1).fields ∧
      (vCtors'[i]'h2).indices = (vCtors[i]'h1).indices)
    (hSt3 : V2IndObsWireSt3 env lkenv rt pool st lps lkIt params indices resLvl vCtors okInd
      isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m3) :
    V2IndObsWireSt3 env lkenv rt pool st lps lkIt params indices resLvl vCtors' okInd
      isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m3 := by
  have hMapNm : vCtors'.map VInductCtor.name = vCtors.map VInductCtor.name := by
    apply List.ext_getElem (by simp [hLen])
    intro i hi1 hi2
    simp only [List.getElem_map]
    exact (hRel i (by simp at hi2; exact hi2) (by simp at hi1; exact hi1)).1
  let vdA : VInductDecl :=
    { uvars := lps.length, params := params, types := [⟨lkNameToVName lkIt.name, indices, vCtors⟩]
    , level := resLvl, largeElim := hasLEB, isK := isKB }
  let vdB : VInductDecl :=
    { uvars := lps.length, params := params, types := [⟨lkNameToVName lkIt.name, indices, vCtors'⟩]
    , level := resLvl, largeElim := hasLEB, isK := isKB }
  have hAddEq : vdB.addIndTypes env = vdA.addIndTypes env := rfl
  rcases hSt3 with ⟨⟨hSem, hMem⟩, hCl, hN1, hN2, hN3, hPos, hDat⟩
  refine ⟨⟨⟨hSem.1, hSem.2.1, hSem.2.2.1, hSem.2.2.2.1, hSem.2.2.2.2.1,
    hMapNm.trans hSem.2.2.2.2.2.1, hSem.2.2.2.2.2.2.1, ?_⟩, hMem⟩,
    hCl, hN1, hN2, hN3, ?_, hDat⟩
  · intro ci lkC vC' hlk hvC'
    have h2 : ci < vCtors'.length := (List.getElem?_eq_some_iff.mp hvC').1
    have h1 : ci < vCtors.length := hLen ▸ h2
    have hvC'Eq : vCtors'[ci]'h2 = vC' := (List.getElem?_eq_some_iff.mp hvC').2
    obtain ⟨hNmE, hFdsE, hIdxsE⟩ := hRel ci h1 h2
    rw [hvC'Eq] at hNmE hFdsE hIdxsE
    obtain ⟨hCnm, hCtr⟩ :=
      hSem.2.2.2.2.2.2.2 ci lkC (vCtors[ci]'h1) hlk (List.getElem?_eq_getElem h1)
    refine ⟨hCnm.trans hNmE.symm, ?_⟩
    have hCtorTyEq : vdB.ctorTypeExpr ⟨lkNameToVName lkIt.name, indices, vCtors'⟩ vC' =
        vdA.ctorTypeExpr ⟨lkNameToVName lkIt.name, indices, vCtors⟩ (vCtors[ci]'h1) := by
      simp only [VInductDecl.ctorTypeExpr, VInductDecl.indLvls, VInductDecl.numParams,
        vdA, vdB, hFdsE, hIdxsE]
    change TrExprS (vdB.addIndTypes env) lkenv lps .empty lkC.type
      (vdB.ctorTypeExpr ⟨lkNameToVName lkIt.name, indices, vCtors'⟩ vC')
    rw [hAddEq, hCtorTyEq]; exact hCtr
  · intro vC' hvC' k hk
    obtain ⟨i, hi2, rfl⟩ := List.mem_iff_getElem.mp hvC'
    have hi1 : i < vCtors.length := hLen ▸ hi2
    obtain ⟨_, hFdsE, _⟩ := hRel i hi1 hi2
    have hPos0 := hPos (vCtors[i]'hi1) (List.getElem_mem hi1) k (hFdsE ▸ hk)
    simpa only [v2Obs_singleVd, hFdsE] using
      pp_isPosField_single_ctors (cs1 := vCtors) (cs2 := vCtors') hPos0

public section

/-- **Unrestricted Polymorphic + `Prop` Stage-3 Upgrade (`v2IndSem_stage3_checkOk_polyProp`):**
upgrades `v2Stage3CheckOkCastB ∧ V2IndObsWireSt3` directly into
`∃ vCtors', v2Stage3CheckOk ... vCtors' ∧ V2IndObsWireSt3 ... vCtors'` at `okInd = v2Obs_okInd1 lps`
directly from `S : GEnvIndState` + `DefEqsConstInvB` + `EnvFreshAligned` + `hRes8` — with
**ZERO `lps = []`, ZERO `¬ resLvl.IsZero`, ZERO `hF8`, and ZERO `hDummyLvl`**, covering ALL 5
Lean 4 inductive regimes (`Nat`, `False`, `True`, `And`, `List.{u}`, `Option.{u}`, `Prod.{u, v}`,
`PUnit.{u}`, `Eq.{u}`)! -/
theorem v2IndSem_stage3_checkOk_polyProp {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool} {m3 : Mem 64}
    (S : GEnvIndState boundedHierarchy8 budSub env) (hConst : DefEqsConstInvB budSub env)
    (hFresh : EnvFreshAligned lkenv env)
    (h1 : v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl
      (v2Obs_okInd1 lps))
    (hRes8 : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8)
    (h3 : v2Stage3CheckOkCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps
      lkIt params indices resLvl vCtors (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB hasLEB)
    (hSt3 : V2IndObsWireSt3 env lkenv rt pool st lps lkIt params indices resLvl vCtors
      (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m3) :
    ∃ vCtors' : List VInductCtor,
      v2Stage3CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl vCtors'
        (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB hasLEB ∧
      V2IndObsWireSt3 env lkenv rt pool st lps lkIt params indices resLvl vCtors'
        (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m3 := by
  let okInd := v2Obs_okInd1 lps
  let us1 : List Nat := List.replicate lps.length 1
  have hus1L : us1.length = lps.length := List.length_replicate
  have hus1Ok : okInd us1 := rfl
  let v1 : Nat → Nat := fun i => us1.getD i 0
  have hPos : ∀ us, us.length = lps.length → okInd us → ∀ i < lps.length, 1 ≤ us.getD i 0 :=
    v2Obs_okInd1_pos lps
  have hv1Pos : ∀ i < lps.length, 1 ≤ v1 i := hPos us1 hus1L hus1Ok
  have hTyEquiv : ∀ {ls1 ls2 : List VLevel} {U' : Nat} {v' : Nat → Nat},
      ls1.length = lps.length → ls2.length = lps.length →
      (∀ l ∈ ls1, l.WF U') → (∀ l ∈ ls2, l.WF U') →
      VLevel.ListEquiv ls1 ls2 → okInd (ls1.map (VLevel.eval v')) →
      ∃ u : VLevel, u.eval v' ≤ 8 ∧
        IsDefEqB (fun k => k ≤ 8) budSub env U' v' []
          ((VExpr.foralls (params ++ indices) (.sort resLvl)).instL ls1)
          ((VExpr.foralls (params ++ indices) (.sort resLvl)).instL ls2) (.sort u) :=
    fun hl1 hl2 hw1 hw2 heq hok =>
      v2IndSem_tyEquiv_poly S hConst h1 hPos hRes8 hl1 hl2 hw1 hw2 heq hok
  obtain ⟨M, hM, hSyn, hAppInv⟩ :=
    v2Obs_addIndTypes_gEnvModel_of_gEnvIndState boundedHierarchy8 S hFresh h1 hRes8 hTyEquiv hv1Pos
  obtain ⟨_, hResWf, hIndAbs, _, _, hTeleAll⟩ := h1
  have hEnvFresh : env.constants (lkNameToVName lkIt.name) = none := by
    simpa [vNameToLkName_lkNameToVName] using hFresh lkIt.name hIndAbs
  obtain ⟨_, hParWF1, hIdxWF1⟩ := hTeleAll us1 hus1L hus1Ok
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl := v2Obs_singleVd lps.length params vIt0 resLvl hasLEB isKB
  have hIndCl : (vd0.addIndTypes env).Closed :=
    v2Obs_addIndTypes_closed_of_teleWFB (vIt := vIt0) rfl S.closed hResWf hParWF1 hIdxWF1
  have hAmb01 : AmbientExt budSub env (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env) :=
    ⟨⟨fun nm ci hci => by
        have hne : nm ≠ lkNameToVName lkIt.name := fun he => by
          rw [he, hEnvFresh] at hci; cases hci
        simpa [VInductDecl.addIndTypes, vd0, v2Obs_singleVd, vIt0, Spec.VEnv.addConstRaw, hne]
          using hci, fun _ h => h⟩, hIndCl,
     fun nm ci ws hci => by
       have hne : nm ≠ lkNameToVName lkIt.name := fun he => by
         rw [he, hEnvFresh] at hci; cases hci
       simp [addIndTypesBudget, VInductDecl.indNames, vd0, v2Obs_singleVd, vIt0, hne],
     fun _ _ _ => Iff.rfl⟩
  have hParCtxWfInd : CtxWfCastB (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 okInd)
      (vd0.addIndTypes env) (fun _ _ _ _ _ _ => False) lps.length v1 params.reverse := by
    have go : ∀ {Γ tele}, VTelescopeWFB (fun k => k ≤ 8) budSub env lps.length v1 Γ tele →
        VTelescopeWFB (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env)
          lps.length v1 Γ tele := by
      intro Γ tele ht; induction ht with
      | nil => exact .nil
      | cons hB hA _ ih => exact .cons hB (isDefEqB_mono_ambient hAmb01 hA) ih
    simpa using v2Obs_teleWFB_to_ctxWfCastB .nil (go hParWF1)
  obtain ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hC10, hHooks⟩ := h3
  let vItOrig : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vdOrig : VInductDecl := v2Obs_singleVd lps.length params vItOrig resLvl hasLEB isKB
  have hBuildOne : ∀ c ∈ vCtors,
      ∃ c' : VInductCtor,
        c'.name = c.name ∧ c'.fields = c.fields ∧ c'.indices = c.indices ∧
        VLevel.ListEquiv c.fieldSorts c'.fieldSorts ∧
        ((∀ u ∈ c.fieldSorts, u.eval v1 + 1 ≤ 8) → c' = c) ∧
        VCtorFieldsWFB (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 okInd) vd0
          (vd0.addIndTypes env) v1 0 params.reverse c'.fields c'.fieldSorts ∧
        VIndexArgsWFB (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 okInd)
          (vd0.addIndTypes env) lps.length params.length c'.fields.length v1
          (c'.fields.reverse ++ params.reverse) [] c'.indices indices ∧
        (isRecB = false →
          VCtorFieldsWFB (fun k => k ≤ 8) budSub vd0 env v1 0 params.reverse c'.fields
            c'.fieldSorts ∧
          VIndexArgsWFB (fun k => k ≤ 8) budSub env lps.length params.length c'.fields.length v1
            (c'.fields.reverse ++ params.reverse) [] c'.indices indices) := by
    intro c hc
    obtain ⟨hFc, A, hApp⟩ := hC10 us1 hus1L hus1Ok c hc
    have hFc0 : V2IndObsCtorFieldsWFCastB (fun k => k ≤ 8)
        (addIndTypesBudget budSub vd0 okInd) vd0 (vd0.addIndTypes env)
        (fun _ _ _ _ _ _ => False) v1 0 params.reverse c.fields c.fieldSorts :=
      pp_ctorFieldsWFCastB_single_ctors (cs1 := vCtors) (cs2 := []) hFc
    obtain ⟨fs1, hEq1, hKeep1, hWfb1⟩ :=
      v2IndSem_ctorFields_castB_to_wfb_polyProp boundedHierarchy8 hIndCl hv1Pos hM hSyn
        hParCtxWfInd hFc0
    have hCtorCtxWfInd := v2Obs_ctorFieldsWFCastB_to_ctxWfCastB hParCtxWfInd hFc0
    have hIdx1 : VIndexArgsWFB (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 okInd)
        (vd0.addIndTypes env) lps.length params.length c.fields.length v1
        (c.fields.reverse ++ params.reverse) [] c.indices indices :=
      v2Obs_indexArgsWFB_of_apps boundedHierarchy8 (vIt := vIt0) rfl hEnvFresh hus1L hus1Ok rfl
        hv1Pos hResWf S.closed hParWF1 hIdxWF1 hIndCl hM hSyn hAppInv (hC8 c hc)
        hCtorCtxWfInd hApp
    by_cases hRecF : isRecB = false
    · have hVdRecF : vdOrig.isRec = false := hC6 hRecF
      have hFNo : ∀ f ∈ c.fields, f.hasConst (· == vIt0.name) = false := fun f hf =>
        v2Obs_isRec_false_fields_noConst (vIt := vItOrig) hVdRecF hc hf
      have hINo : ∀ idx ∈ c.indices, idx.hasConst (· == vIt0.name) = false := fun idx hidx =>
        v2Obs_hasIndOcc_false_single_noConst (vIt := vItOrig) (hC7 c hc idx hidx)
      let c1 : VInductCtor := { c with fieldSorts := fs1 }
      obtain ⟨fs2, hEq2, hKeep2, hWfb2Env, hIdx2Env⟩ :=
        v2IndSem_nonRec_strengthen_polyProp (vIt := vIt0) S rfl hEnvFresh hv1Pos hResWf
          hParWF1 hIdxWF1 (fun hl1 hl2 hw1 hw2 heq hok => hTyEquiv hl1 hl2 hw1 hw2 heq hok)
          (c := c1) hFNo hINo hWfb1 hIdx1
      have hWfb2Ind : VCtorFieldsWFB (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 okInd) vd0
          (vd0.addIndTypes env) v1 0 params.reverse c.fields fs2 := by
        have go : ∀ {fi Γ fs ss},
            VCtorFieldsWFB (fun k => k ≤ 8) budSub vd0 env v1 fi Γ fs ss →
            VCtorFieldsWFB (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 okInd) vd0
              (vd0.addIndTypes env) v1 fi Γ fs ss := by
          intro fi Γ fs ss hw; induction hw with
          | nil => exact .nil
          | cons a b c hF d _ ih => exact .cons a b c (isDefEqB_mono_ambient hAmb01 hF) d ih
        exact go hWfb2Env
      let c' : VInductCtor := { c with fieldSorts := fs2 }
      refine ⟨c', rfl, rfl, rfl, VLevel.listEquiv_trans hEq1 hEq2, fun hAll => ?_, hWfb2Ind, hIdx1,
        fun _ => ⟨hWfb2Env, hIdx2Env⟩⟩
      have hfs1Eq : fs1 = c.fieldSorts := hKeep1 hAll
      have hfs2Eq : fs2 = fs1 := hKeep2 (by simpa [c1, hfs1Eq] using hAll)
      cases c; simp only [c', hfs2Eq, hfs1Eq]
    · let c' : VInductCtor := { c with fieldSorts := fs1 }
      refine ⟨c', rfl, rfl, rfl, hEq1, fun hAll => ?_, hWfb1, hIdx1,
        fun hF => absurd hF hRecF⟩
      have hfs1Eq : fs1 = c.fieldSorts := hKeep1 hAll
      cases c; simp only [c', hfs1Eq]
  have hBuildList : ∀ (cs : List VInductCtor), (∀ c ∈ cs, c ∈ vCtors) →
      ∃ cs' : List VInductCtor, cs'.length = cs.length ∧
        ∀ (i : Nat) (h1 : i < cs.length) (h2 : i < cs'.length),
          let c := cs[i]'h1
          let c' := cs'[i]'h2
          c'.name = c.name ∧ c'.fields = c.fields ∧ c'.indices = c.indices ∧
          VLevel.ListEquiv c.fieldSorts c'.fieldSorts ∧
          ((∀ u ∈ c.fieldSorts, u.eval v1 + 1 ≤ 8) → c' = c) ∧
          VCtorFieldsWFB (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 okInd) vd0
            (vd0.addIndTypes env) v1 0 params.reverse c'.fields c'.fieldSorts ∧
          VIndexArgsWFB (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 okInd)
            (vd0.addIndTypes env) lps.length params.length c'.fields.length v1
            (c'.fields.reverse ++ params.reverse) [] c'.indices indices ∧
          (isRecB = false →
            VCtorFieldsWFB (fun k => k ≤ 8) budSub vd0 env v1 0 params.reverse c'.fields
              c'.fieldSorts ∧
            VIndexArgsWFB (fun k => k ≤ 8) budSub env lps.length params.length c'.fields.length v1
              (c'.fields.reverse ++ params.reverse) [] c'.indices indices) := by
    intro cs; induction cs with
    | nil => intro _; exact ⟨[], rfl, fun _ h1 => nomatch h1⟩
    | cons c rest ih =>
      intro hSub
      obtain ⟨c', hP0⟩ := hBuildOne c (hSub c List.mem_cons_self)
      obtain ⟨rest', hLenR, hPR⟩ := ih fun x hx => hSub x (List.mem_cons_of_mem _ hx)
      refine ⟨c' :: rest', by simp [hLenR], fun i hi1 hi2 => ?_⟩
      cases i with
      | zero => exact hP0
      | succ j => exact hPR j (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)
  obtain ⟨vCtors', hLen', hRelAll⟩ := hBuildList vCtors (fun _ h => h)
  have hMapNm : vCtors'.map VInductCtor.name = vCtors.map VInductCtor.name := by
    apply List.ext_getElem (by simp [hLen'])
    intro i hi1 hi2
    simp only [List.getElem_map]
    exact (hRelAll i (by simp at hi2; exact hi2) (by simp at hi1; exact hi1)).1
  have hMemBack : ∀ c' ∈ vCtors', ∃ c ∈ vCtors,
      c'.name = c.name ∧ c'.fields = c.fields ∧ c'.indices = c.indices ∧
      VLevel.ListEquiv c.fieldSorts c'.fieldSorts ∧
      VCtorFieldsWFB (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 okInd) vd0
        (vd0.addIndTypes env) v1 0 params.reverse c'.fields c'.fieldSorts ∧
      VIndexArgsWFB (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 okInd)
        (vd0.addIndTypes env) lps.length params.length c'.fields.length v1
        (c'.fields.reverse ++ params.reverse) [] c'.indices indices ∧
      (isRecB = false →
        VCtorFieldsWFB (fun k => k ≤ 8) budSub vd0 env v1 0 params.reverse c'.fields
          c'.fieldSorts ∧
        VIndexArgsWFB (fun k => k ≤ 8) budSub env lps.length params.length c'.fields.length v1
          (c'.fields.reverse ++ params.reverse) [] c'.indices indices) := by
    intro c' hc'
    obtain ⟨i, hi2, rfl⟩ := List.mem_iff_getElem.mp hc'
    have hi1 : i < vCtors.length := hLen' ▸ hi2
    obtain ⟨a, b, d, e, _, f, g, h⟩ := hRelAll i hi1 hi2
    exact ⟨vCtors[i]'hi1, List.getElem_mem hi1, a, b, d, e, f, g, h⟩
  have hKeepAll : (∀ c ∈ vCtors, ∀ u ∈ c.fieldSorts, u.eval v1 + 1 ≤ 8) → vCtors' = vCtors := by
    intro hAll
    apply List.ext_getElem hLen'
    intro i hi2 hi1
    exact (hRelAll i hi1 hi2).2.2.2.2.1 (hAll _ (List.getElem_mem hi1))
  let vIt' : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors'⟩
  let vd' : VInductDecl := v2Obs_singleVd lps.length params vIt' resLvl hasLEB isKB
  have hAllDeclEq : vd'.allDeclaredNames = vdOrig.allDeclaredNames := by
    simp [VInductDecl.allDeclaredNames, vd', vdOrig, v2Obs_singleVd, vIt', vItOrig, hMapNm]
  have hIsRecEq : vd'.isRec = vdOrig.isRec := by
    have hMapF : vCtors'.map VInductCtor.fields = vCtors.map VInductCtor.fields := by
      apply List.ext_getElem (by simp [hLen'])
      intro i hi1 hi2
      simp only [List.getElem_map]
      exact (hRelAll i (by simp at hi2; exact hi2) (by simp at hi1; exact hi1)).2.1
    have hAny : ∀ (p : VExpr → Bool) (xs : List VInductCtor),
        xs.any (fun c => c.fields.any p) =
        (xs.map VInductCtor.fields).any (fun fs => fs.any p) := by
      intro p xs; induction xs with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    have hOcc : vd'.hasIndOcc = vdOrig.hasIndOcc := rfl
    change (vCtors'.any (fun c => c.fields.any vd'.hasIndOcc) || false) =
        (vCtors.any (fun c => c.fields.any vdOrig.hasIndOcc) || false)
    rw [hOcc, hAny vdOrig.hasIndOcc vCtors', hAny vdOrig.hasIndOcc vCtors, hMapF]
  have hEqGetD : ∀ {ss ss' : List VLevel}, VLevel.ListEquiv ss ss' →
      ∀ i, (ss.getD i .zero).Equiv (ss'.getD i .zero) := by
    intro ss ss' hr; induction hr with
    | nil => intro _; exact VLevel.equiv_refl _
    | cons h _ ih =>
      intro i; cases i with
      | zero => exact h
      | succ j => exact ih j
  have hCanonHooks' : V2IndObsCanonHooksOk env vd' := by
    refine ⟨fun hm => (hHooks.1 (hAllDeclEq ▸ hm)).imp id fun hEq => ?_,
      fun hm => (hHooks.2.1 (hAllDeclEq ▸ hm)).imp id fun hEq => ?_,
      fun hm => (hHooks.2.2.1 (hAllDeclEq ▸ hm)).imp id fun hEq => ?_,
      fun hm => (hHooks.2.2.2 (hAllDeclEq ▸ hm)).imp id fun hEq => ?_⟩
    · have hEqC : vCtors' = vCtors := hKeepAll fun c hc u hu => by
        have hCt : vCtors =
            [{ name := vNameEqRefl, fields := [], fieldSorts := [], indices := [.bvar 0] }] := by
          have h1 := congrArg (fun d => d.types.map VInductType.ctors) hEq
          simpa [vdOrig, v2Obs_singleVd, vItOrig, canonEqDecl] using h1
        rw [hCt] at hc; rcases List.mem_singleton.mp hc with rfl; cases hu
      simpa [vd', vdOrig, v2Obs_singleVd, vIt', vItOrig, hEqC] using hEq
    · have hEqC : vCtors' = vCtors := hKeepAll fun c hc u hu => by
        have hCt : vCtors =
            [{ name := VName.mkStr2 "Iff" "intro"
             , fields := [.forallE (.bvar 1) (.bvar 1), .forallE (.bvar 1) (.bvar 3)]
             , fieldSorts := [.zero, .zero], indices := [] }] := by
          have h1 := congrArg (fun d => d.types.map VInductType.ctors) hEq
          simpa [vdOrig, v2Obs_singleVd, vItOrig, canonIffDecl] using h1
        rw [hCt] at hc; rcases List.mem_singleton.mp hc with rfl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> simp [VLevel.eval]
      simpa [vd', vdOrig, v2Obs_singleVd, vIt', vItOrig, hEqC] using hEq
    · have hEqC : vCtors' = vCtors := hKeepAll fun c hc u hu => by
        have hCt : vCtors =
            [{ name := VName.mkStr2 "Nonempty" "intro"
             , fields := [.bvar 0], fieldSorts := [.param 0], indices := [] }] := by
          have h1 := congrArg (fun d => d.types.map VInductType.ctors) hEq
          simpa [vdOrig, v2Obs_singleVd, vItOrig, canonNonemptyDecl] using h1
        have hUv : lps.length = 1 := by
          have := congrArg VInductDecl.uvars hEq
          simpa [vdOrig, v2Obs_singleVd, canonNonemptyDecl] using this
        rw [hCt] at hc; rcases List.mem_singleton.mp hc with rfl
        rcases List.mem_singleton.mp hu with rfl
        simp [v1, us1, VLevel.eval, hUv]
      simpa [vd', vdOrig, v2Obs_singleVd, vIt', vItOrig, hEqC] using hEq
    · have hEqC : vCtors' = vCtors := hKeepAll fun c hc u hu => by
        have hCt : vCtors = [] := by
          have h1 := congrArg (fun d => d.types.map VInductType.ctors) hEq
          simpa [vdOrig, v2Obs_singleVd, vItOrig, canonFalseDecl] using h1
        rw [hCt] at hc; cases hc
      simpa [vd', vdOrig, v2Obs_singleVd, vIt', vItOrig, hEqC] using hEq
  refine ⟨vCtors', ⟨hMapNm.trans hC1, hC2, hC3,
    fun c' hc' => let ⟨c, hc, h1, _⟩ := hMemBack c' hc'; h1 ▸ hC4 c hc,
    fun hK c' hc' => let ⟨c, hc, _, h2, _⟩ := hMemBack c' hc'; h2 ▸ hC5 hK c hc,
    fun hNr => hIsRecEq.trans (hC6 hNr),
    fun c' hc' idx hidx => let ⟨c, hc, _, _, h3, _⟩ := hMemBack c' hc'; hC7 c hc idx (h3 ▸ hidx),
    fun c' hc' i hi hImp => by
      obtain ⟨c, hc, _, h2, _, hEqS, _⟩ := hMemBack c' hc'
      have h0 := hC9 c hc i (h2 ▸ hi) hImp
      exact h0.imp (fun hle ρ => by rw [← hEqGetD hEqS i ρ]; exact hle ρ) id,
    fun us _ hok c' hc' => by
      have husEq : us = us1 := hok; subst husEq
      obtain ⟨_, _, _, _, _, _, hWfb, hIdx, _⟩ := hMemBack c' hc'
      exact ⟨pp_ctorFieldsWFB_single_ctors (cs1 := []) (cs2 := vCtors') hWfb, hIdx⟩,
    fun hRecF us _ hok c' hc' => by
      have husEq : us = us1 := hok; subst husEq
      obtain ⟨_, _, _, _, _, _, _, _, hNr⟩ := hMemBack c' hc'
      exact ⟨pp_ctorFieldsWFB_single_ctors (cs1 := []) (cs2 := vCtors') (hNr hRecF).1,
        (hNr hRecF).2⟩,
    hCanonHooks'.1, hCanonHooks'.2.1, hCanonHooks'.2.2.1, hCanonHooks'.2.2.2⟩,
    pp_st3_replace_fieldSorts hLen' (fun i h1 h2 =>
      let ⟨a, b, c, _⟩ := hRelAll i h1 h2; ⟨a, b, c⟩) hSt3⟩

end

#assert_std3 v2IndSem_nonRec_strengthen_polyProp
#assert_std3 v2IndSem_stage3_checkOk_polyProp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsPolyPropStage3
