/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Finite-`Sort 0..8` & Pure-Syntactic `hStr2` Strengthening Core
(`SingleFile/UnivMetaHStr2Base`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) discharge of the Wave-E5 `hStr2`
(`CrMetaBaseWf.ctx_strengthen.2`) strengthening layer along BOTH Avenue A (pure syntactic) and
Avenue B (semantic `GEnvModel` at arbitrary `SemHierarchy InBound`, instantiated at
`boundedHierarchy8` for finite `Sort 0..8` with ZERO `OmegaInaccessible`!):

1. **Avenue A — Pure Syntactic 13-Rule Strengthening (`<= std3`, ALL `Sort n`, arbitrary `pre`!):**
   - `ctx_strengthen_13_isDefEq_inhabited` & `ctx_strengthen_13_inhabited`: unconditional 13-rule
     strengthening across arbitrary `CtxLift pre.length 1 (pre ++ Γ) (pre' ++ A :: Γ)` (even for
     ill-formed `pre` and `Sort 99`!) whenever `A` is inhabited in `Γ`.
   - `IsDefEqNoVar` & `ctx_strengthen_13_noVar_pure`: pure syntactic strengthening across ALL 13
     constructors of `VEnv.IsDefEq` whenever intermediate terms in `trans`/`appDF`/`defeq` avoid
     the dropped binder, pinpointing the exact syntactic frontier (uninhabited `A` + intermediate
     binder occurrences).
2. **Avenue B — Universal Finite-`InBound` `GEnvModel` Strengthening (`Sort 0..8`-safe!):**
   - `tyEqGen_strengthen_wf` & `spineTyEq_strengthen_wf`: generalizes `UnivMetaCrNormTop`'s Regime
     B `SpineTyEq` strengthening to ANY `H : SemHierarchy InBound` and ANY `bud : VBudget`
     (including `boundedHierarchy8` at `Sort 0..8`, even at the `Sort 8` ceiling!),
   - `ctx_strengthen_isDefEqTopB_wf`, **`ctx_strengthen_hasTypeB_to_13_wf`**,
     **`ctx_strengthen_hasTypeCastB_to_13_wf`**, `ctx_strengthen_hasTypeB_sort_wf`, and
     `ctx_strengthen_hasTypeB_same_type_of_sort`: full `HasTypeB`/`HasTypeCastB` → 13-rule
     `env.HasType` strengthening on `CtxWfB`/`CtxWfCastB` across arbitrary `CtxLift k n Γ Γ'`
     (ZERO `hT0` hypothesis, EVEN across uninhabited `A` like `False`, EVEN at `Sort 8`!).
3. **Full `Sort 0..8`-Bounded `TrExprSB` (INCLUDING `.letE`!) & `StrengthenLcUninhWfB`:**
   - `TrExprSB` (mirror of `TrExprS` with `HasTypeB InBound bud env` on `.letE`, matching 100% of
     `WFStd3CastB7` and `bs_kissat`), `TrExprSB.to_trExprS`, `trExprS_noLetProj_to_trExprSB`,
     `trExprS_to_trExprSB_unbounded`,
   - **`trExprSB_drop_pushLam_noProj_wf`** & **`strengthenLcUninhWf_trExprSB_noProj_of_gEnvModel`**:
     unconditionally drops an unused uninhabited `pushLam none A` binder across ALL 10 non-`.proj`
     `LkExpr` constructors (INCLUDING arbitrary nested `.letE` inside `.lam`/`.forallE`/`.app`!)
     directly at finite `Sort 0..8` (`<= std3`, `0` `OmegaInaccessible`)!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Base

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound (lkExprNoProj)
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase (lkExprLC)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase (lkExprNoLetProj)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf

open scoped LeanQbe.T.BvHom

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaHStr2Base leaked arch imports: {arch.toList}"

public section

/-! ## 1. Avenue A: Pure Syntactic 13-Rule Strengthening (Inhabited & `NoVar` Frontier) -/

theorem vExpr_liftN_inj : ∀ {e1 e2 : VExpr} {n k : Nat},
    e1.liftN n k = e2.liftN n k → e1 = e2
  | .bvar i1, .bvar i2, n, k, h => by
    simp only [VExpr.liftN] at h
    by_cases h1 : k ≤ i1 <;> by_cases h2 : k ≤ i2 <;>
      simp only [h1, h2, ↓reduceIte, VExpr.bvar.injEq] at h <;> congr 1 <;> omega
  | .sort l1, .sort l2, _, _, h => by cases h; rfl
  | .const c1 ls1, .const c2 ls2, _, _, h => by cases h; rfl
  | .app f1 a1, .app f2 a2, _, _, h => by
    simp only [VExpr.liftN, VExpr.app.injEq] at h
    rw [vExpr_liftN_inj h.1, vExpr_liftN_inj h.2]
  | .lam t1 b1, .lam t2 b2, _, _, h => by
    simp only [VExpr.liftN, VExpr.lam.injEq] at h
    rw [vExpr_liftN_inj h.1, vExpr_liftN_inj h.2]
  | .forallE t1 b1, .forallE t2 b2, _, _, h => by
    simp only [VExpr.liftN, VExpr.forallE.injEq] at h
    rw [vExpr_liftN_inj h.1, vExpr_liftN_inj h.2]
  | .bvar _, .sort _, _, _, h | .bvar _, .const _ _, _, _, h
  | .bvar _, .app _ _, _, _, h | .bvar _, .lam _ _, _, _, h
  | .bvar _, .forallE _ _, _, _, h
  | .sort _, .bvar _, _, _, h | .const _ _, .bvar _, _, _, h
  | .app _ _, .bvar _, _, _, h | .lam _ _, .bvar _, _, _, h
  | .forallE _ _, .bvar _, _, _, h => by
    simp only [VExpr.liftN] at h; split at h <;> cases h
  | .sort _, .const _ _, _, _, h | .sort _, .app _ _, _, _, h
  | .sort _, .lam _ _, _, _, h | .sort _, .forallE _ _, _, _, h
  | .const _ _, .sort _, _, _, h | .const _ _, .app _ _, _, _, h
  | .const _ _, .lam _ _, _, _, h | .const _ _, .forallE _ _, _, _, h
  | .app _ _, .sort _, _, _, h | .app _ _, .const _ _, _, _, h
  | .app _ _, .lam _ _, _, _, h | .app _ _, .forallE _ _, _, _, h
  | .lam _ _, .sort _, _, _, h | .lam _ _, .const _ _, _, _, h
  | .lam _ _, .app _ _, _, _, h | .lam _ _, .forallE _ _, _, _, h
  | .forallE _ _, .sort _, _, _, h | .forallE _ _, .const _ _, _, _, h
  | .forallE _ _, .app _ _, _, _, h | .forallE _ _, .lam _ _, _, _, h => by
    simp only [VExpr.liftN] at h; cases h

private theorem ctxLift_length_h {k n : Nat} {Γ Γ' : List VExpr} (hl : CtxLift k n Γ Γ') :
    Γ'.length = Γ.length + n := by
  induction hl with
  | zero hlen => simp [hlen, Nat.add_comm]
  | succ _ ih => simp [ih]; omega

private theorem ctxLift_one_to_ctxSubst {env : Spec.VEnv} {U : Nat} {a A : VExpr} :
    ∀ {k n : Nat} {Γ0 Γ1 : List VExpr},
      CtxLift k n Γ0 Γ1 →
      n = 1 →
      ∀ {Γ pre pre' : List VExpr},
        k = pre.length →
        Γ0 = pre ++ Γ →
        Γ1 = pre' ++ A :: Γ →
        env.HasType U Γ a A →
        CtxSubst env U a A k Γ1 Γ0 := by
  intro k n Γ0 Γ1 hl
  induction hl with
  | @zero n0 Γ' Δ hlen =>
    intro hn Γ pre pre' hk h0 h1 ha
    subst hn
    cases pre with
    | nil =>
      simp only [List.nil_append] at h0; subst h0
      cases Δ with
      | nil => simp at hlen
      | cons D Ds =>
        cases Ds with
        | nil =>
          have hpre' : pre' = [] := by
            have hL := congrArg List.length h1
            simp only [List.singleton_append, List.length_cons, List.length_append] at hL
            cases pre' with
            | nil => rfl
            | cons _ _ => simp only [List.length_cons] at hL; omega
          subst hpre'
          simp only [List.nil_append, List.singleton_append, List.cons.injEq] at h1
          obtain ⟨rfl, _⟩ := h1
          exact .zero ha
        | cons _ _ => simp at hlen
    | cons _ _ => simp at hk
  | @succ k' n0 Γ0' Γ1' B hl' ih =>
    intro hn Γ pre pre' hk h0 h1 ha
    subst hn
    cases pre with
    | nil => simp at hk
    | cons P ps =>
      simp only [List.length_cons, Nat.succ.injEq] at hk
      simp only [List.cons_append, List.cons.injEq] at h0
      obtain ⟨rfl, rfl⟩ := h0
      cases pre' with
      | nil =>
        have hL := congrArg List.length h1
        have hlen' := ctxLift_length_h hl'
        simp only [List.nil_append, List.length_cons, hlen', List.length_append] at hL
        omega
      | cons P' ps' =>
        simp only [List.cons_append, List.cons.injEq] at h1
        obtain ⟨hB', htl⟩ := h1
        have hs := ih rfl hk rfl htl ha
        have hSub : CtxSubst env U a A (k' + 1) (B.liftN 1 k' :: Γ1')
            ((B.liftN 1 k').inst a k' :: (ps ++ Γ)) := .succ hs
        rw [VExpr.inst_liftN] at hSub
        simpa only [hB', htl] using hSub

/-- **Avenue A1 — Pure Syntactic 13-Rule Strengthening for Inhabited Binders (`<= std3`,
ALL `Sort n` including `Sort 99`, ALL `env.Closed`, EVEN ill-formed `pre`!):**
whenever the dropped binder `A` is inhabited in `Γ`, 13-rule `VEnv.IsDefEq` strengthens
unconditionally via `VEnv.IsDefEq.subst`. -/
theorem ctx_strengthen_13_isDefEq_inhabited {env : Spec.VEnv} {U : Nat}
    {Γ0 : List VExpr} {A0 a0 : VExpr} {pre pre' : List VExpr} {e1 e2 T0 : VExpr}
    (hcl : env.Closed) (ha : env.HasType U Γ0 a0 A0)
    (hl : CtxLift pre.length 1 (pre ++ Γ0) (pre' ++ A0 :: Γ0))
    (h : env.IsDefEq U (pre' ++ A0 :: Γ0)
      (e1.liftN 1 pre.length) (e2.liftN 1 pre.length) (T0.liftN 1 pre.length)) :
    env.IsDefEq U (pre ++ Γ0) e1 e2 T0 := by
  have hs := ctxLift_one_to_ctxSubst hl rfl rfl rfl rfl ha
  have hsub := h.subst hcl hs
  rwa [VExpr.inst_liftN, VExpr.inst_liftN, VExpr.inst_liftN] at hsub

/-- **Avenue A1 (`HasType` form — exact `CrMetaBaseWf.ctx_strengthen.2` signature for inhabited
`A`!):** works for ALL `env.Closed`, ALL `Sort n`, even ill-formed `pre`. -/
theorem ctx_strengthen_13_inhabited {env : Spec.VEnv} {U : Nat}
    {Γ : List VExpr} {A a : VExpr} {pre pre' : List VExpr} {e0 T0 : VExpr}
    (hcl : env.Closed) (ha : env.HasType U Γ a A)
    (hl : CtxLift pre.length 1 (pre ++ Γ) (pre' ++ A :: Γ))
    (h : env.HasType U (pre' ++ A :: Γ) (e0.liftN 1 pre.length) (T0.liftN 1 pre.length)) :
    env.HasType U (pre ++ Γ) e0 T0 :=
  ctx_strengthen_13_isDefEq_inhabited hcl ha hl h

private theorem vLookup_det {Γ : List VExpr} {i : Nat} {T1 T2 : VExpr}
    (h1 : VLookup Γ i T1) (h2 : VLookup Γ i T2) : T1 = T2 := by
  obtain ⟨A1, hg1, rfl⟩ := (VLookup.iff_getElem? Γ i T1).mp h1
  obtain ⟨A2, hg2, rfl⟩ := (VLookup.iff_getElem? Γ i T2).mp h2
  rw [hg1] at hg2; cases hg2; rfl

private theorem ctxLift_k_le_h {k n : Nat} {Γ Γ' : List VExpr} (hl : CtxLift k n Γ Γ') :
    k ≤ Γ.length := by
  induction hl with
  | zero _ => exact Nat.zero_le _
  | succ _ ih => simp only [List.length_cons]; omega

private theorem ctxLift_lookup_strengthen {k n i : Nat} {Γ Γ' : List VExpr} {T0 : VExpr}
    (hl : CtxLift k n Γ Γ')
    (hv : VLookup Γ' (if k ≤ i then i + n else i) (T0.liftN n k)) :
    VLookup Γ i T0 := by
  obtain ⟨A', hg', _⟩ := (VLookup.iff_getElem? Γ' _ _).mp hv
  have hlt' : (if k ≤ i then i + n else i) < Γ'.length :=
    (List.getElem?_eq_some_iff.mp hg').1
  have hlen := ctxLift_length_h hl
  have hkle := ctxLift_k_le_h hl
  have hi : i < Γ.length := by split at hlt' <;> omega
  have hv1 : VLookup Γ i ((Γ[i]'hi).liftN (i + 1) 0) :=
    (VLookup.iff_getElem? Γ i _).mpr ⟨Γ[i]'hi, List.getElem?_eq_getElem hi, rfl⟩
  have hv1' := hl.lookup hv1
  have hEq := vExpr_liftN_inj (vLookup_det hv1' hv)
  rwa [← hEq]

/-- 13-rule `VEnv.IsDefEq` derivations whose intermediate terms in `trans`, `appDF`, and `defeq`
stay in the image of `liftN n k` (avoiding the dropped binder range `[k, k+n)`). -/
inductive IsDefEqNoVar (env : Spec.VEnv) (U n : Nat) :
    Nat → List VExpr → VExpr → VExpr → VExpr → Prop where
  | bvar {k : Nat} {Γ' : List VExpr} {i : Nat} {T0 : VExpr} :
      VLookup Γ' (if k ≤ i then i + n else i) (T0.liftN n k) →
      IsDefEqNoVar env U n k Γ' (.bvar (if k ≤ i then i + n else i))
        (.bvar (if k ≤ i then i + n else i)) (T0.liftN n k)
  | symm {k : Nat} {Γ' : List VExpr} {e1 e2 A : VExpr} :
      IsDefEqNoVar env U n k Γ' e1 e2 A →
      IsDefEqNoVar env U n k Γ' e2 e1 A
  | trans {k : Nat} {Γ' : List VExpr} {e1 e2 e3 A : VExpr} :
      IsDefEqNoVar env U n k Γ' (e1.liftN n k) (e2.liftN n k) (A.liftN n k) →
      IsDefEqNoVar env U n k Γ' (e2.liftN n k) (e3.liftN n k) (A.liftN n k) →
      IsDefEqNoVar env U n k Γ' (e1.liftN n k) (e3.liftN n k) (A.liftN n k)
  | sortDF {k : Nat} {Γ' : List VExpr} {l1 l2 : VLevel} :
      l1.WF U → l2.WF U → l1.Equiv l2 →
      IsDefEqNoVar env U n k Γ' (.sort l1) (.sort l2) (.sort (.succ l1))
  | constDF {k : Nat} {Γ' : List VExpr} {c : VName} {ci : VConstant} {ls1 ls2 : List VLevel} :
      env.constants c = some ci →
      ls1.length = ci.uvars → ls2.length = ci.uvars →
      (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) →
      VLevel.ListEquiv ls1 ls2 →
      IsDefEqNoVar env U n k Γ' (.const c ls1) (.const c ls2) (ci.type.instL ls1)
  | appDF {k : Nat} {Γ' : List VExpr} {f1 f2 a1 a2 A B : VExpr} :
      IsDefEqNoVar env U n k Γ' (f1.liftN n k) (f2.liftN n k)
        ((VExpr.forallE A B).liftN n k) →
      IsDefEqNoVar env U n k Γ' (a1.liftN n k) (a2.liftN n k) (A.liftN n k) →
      IsDefEqNoVar env U n k Γ' ((VExpr.app f1 a1).liftN n k)
        ((VExpr.app f2 a2).liftN n k) ((B.inst a1 0).liftN n k)
  | lamDF {k : Nat} {Γ' : List VExpr} {A1 A2 b1 b2 B : VExpr} {u : VLevel} :
      IsDefEqNoVar env U n k Γ' (A1.liftN n k) (A2.liftN n k) (.sort u) →
      IsDefEqNoVar env U n (k + 1) (A1.liftN n k :: Γ')
        (b1.liftN n (k + 1)) (b2.liftN n (k + 1)) (B.liftN n (k + 1)) →
      IsDefEqNoVar env U n k Γ' ((VExpr.lam A1 b1).liftN n k)
        ((VExpr.lam A2 b2).liftN n k) ((VExpr.forallE A1 B).liftN n k)
  | forallEDF {k : Nat} {Γ' : List VExpr} {A1 A2 B1 B2 : VExpr} {u w : VLevel} :
      IsDefEqNoVar env U n k Γ' (A1.liftN n k) (A2.liftN n k) (.sort u) →
      IsDefEqNoVar env U n (k + 1) (A1.liftN n k :: Γ')
        (B1.liftN n (k + 1)) (B2.liftN n (k + 1)) (.sort w) →
      IsDefEqNoVar env U n k Γ' ((VExpr.forallE A1 B1).liftN n k)
        ((VExpr.forallE A2 B2).liftN n k) (.sort (.imax u w))
  | defeq {k : Nat} {Γ' : List VExpr} {e1 e2 A B : VExpr} {u : VLevel} :
      IsDefEqNoVar env U n k Γ' (A.liftN n k) (B.liftN n k) (.sort u) →
      IsDefEqNoVar env U n k Γ' (e1.liftN n k) (e2.liftN n k) (A.liftN n k) →
      IsDefEqNoVar env U n k Γ' (e1.liftN n k) (e2.liftN n k) (B.liftN n k)
  | beta {k : Nat} {Γ' : List VExpr} {A b a B : VExpr} {u : VLevel} :
      IsDefEqNoVar env U n k Γ' (A.liftN n k) (A.liftN n k) (.sort u) →
      IsDefEqNoVar env U n (k + 1) (A.liftN n k :: Γ')
        (b.liftN n (k + 1)) (b.liftN n (k + 1)) (B.liftN n (k + 1)) →
      IsDefEqNoVar env U n k Γ' (a.liftN n k) (a.liftN n k) (A.liftN n k) →
      IsDefEqNoVar env U n k Γ' ((VExpr.app (.lam A b) a).liftN n k)
        ((b.inst a 0).liftN n k) ((B.inst a 0).liftN n k)
  | eta {k : Nat} {Γ' : List VExpr} {f A B : VExpr} {u : VLevel} :
      IsDefEqNoVar env U n k Γ' (f.liftN n k) (f.liftN n k) ((VExpr.forallE A B).liftN n k) →
      IsDefEqNoVar env U n k Γ' (A.liftN n k) (A.liftN n k) (.sort u) →
      IsDefEqNoVar env U n k Γ'
        ((VExpr.lam A (.app (f.liftN 1 0) (.bvar 0))).liftN n k)
        (f.liftN n k) ((VExpr.forallE A B).liftN n k)
  | proofIrrel {k : Nat} {Γ' : List VExpr} {p h1 h2 : VExpr} :
      IsDefEqNoVar env U n k Γ' (p.liftN n k) (p.liftN n k) (.sort .zero) →
      IsDefEqNoVar env U n k Γ' (h1.liftN n k) (h1.liftN n k) (p.liftN n k) →
      IsDefEqNoVar env U n k Γ' (h2.liftN n k) (h2.liftN n k) (p.liftN n k) →
      IsDefEqNoVar env U n k Γ' (h1.liftN n k) (h2.liftN n k) (p.liftN n k)
  | extra {k : Nat} {Γ' : List VExpr} {df : VDefEq} {ls : List VLevel} :
      env.defeqs df → ls.length = df.uvars → (∀ l ∈ ls, l.WF U) →
      IsDefEqNoVar env U n k Γ' (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls)

/-- **Avenue A2 — Pure Syntactic 13-Rule Strengthening on `IsDefEqNoVar` (`<= std3`, ALL
`env.Closed`, ALL `Sort n`, ALL `Γ` even ill-formed!):** whenever intermediate terms in `trans`,
`appDF`, and `defeq` avoid the dropped binder range `[k, k+n)`, strengthening holds by direct
structural induction across ALL 13 rules with ZERO semantic models. -/
theorem ctx_strengthen_13_noVar_pure {env : Spec.VEnv} {U n : Nat} (hcl : env.Closed) :
    ∀ {k : Nat} {Γ' : List VExpr} {e1' e2' T' : VExpr},
      IsDefEqNoVar env U n k Γ' e1' e2' T' →
      ∀ {Γ : List VExpr} {e1 e2 T : VExpr},
        CtxLift k n Γ Γ' →
        e1' = e1.liftN n k → e2' = e2.liftN n k → T' = T.liftN n k →
        env.IsDefEq U Γ e1 e2 T := by
  intro k Γ' e1' e2' T' h
  induction h with
  | @bvar k0 _ i T0 hv =>
    intro Γ e1 e2 T hl h1 h2 hT
    have hbv : (VExpr.bvar i).liftN n k0 = .bvar (if k0 ≤ i then i + n else i) := by
      simp only [VExpr.liftN]; split <;> rfl
    have he1 : e1 = .bvar i := vExpr_liftN_inj (h1.symm.trans hbv.symm)
    have he2 : e2 = .bvar i := vExpr_liftN_inj (h2.symm.trans hbv.symm)
    have hTeq : T = T0 := vExpr_liftN_inj hT.symm
    subst he1; subst he2; subst hTeq
    exact .bvar (ctxLift_lookup_strengthen hl hv)
  | symm _ ih =>
    intro Γ e1 e2 T hl h1 h2 hT
    exact .symm (ih hl h2 h1 hT)
  | trans _ _ ih1 ih2 =>
    intro Γ e1 e2 T hl h1 h2 hT
    have he1 := vExpr_liftN_inj h1; have he2 := vExpr_liftN_inj h2
    have hTeq := vExpr_liftN_inj hT
    subst he1; subst he2; subst hTeq
    exact .trans (ih1 hl rfl rfl rfl) (ih2 hl rfl rfl rfl)
  | sortDF hw1 hw2 heq =>
    intro Γ e1 e2 T _ h1 h2 hT
    have he1 : e1 = .sort _ := vExpr_liftN_inj (by simpa [VExpr.liftN] using h1.symm)
    have he2 : e2 = .sort _ := vExpr_liftN_inj (by simpa [VExpr.liftN] using h2.symm)
    have hTeq : T = .sort (.succ _) := vExpr_liftN_inj (by simpa [VExpr.liftN] using hT.symm)
    subst he1; subst he2; subst hTeq
    exact .sortDF hw1 hw2 heq
  | @constDF k0 _ c ci ls1 ls2 hc hl1 hl2 hw1 hw2 heq =>
    intro Γ e1 e2 T _ h1 h2 hT
    have hclT : (ci.type.instL ls1).ClosedN k0 :=
      VExpr.closedN_mono (Nat.zero_le k0) (VExpr.closedN_instL (hcl.1 c ci hc).2)
    have he1 : e1 = .const c ls1 := vExpr_liftN_inj (by simpa [VExpr.liftN] using h1.symm)
    have he2 : e2 = .const c ls2 := vExpr_liftN_inj (by simpa [VExpr.liftN] using h2.symm)
    have hTeq : T = ci.type.instL ls1 :=
      vExpr_liftN_inj (by rw [VExpr.liftN_closed hclT]; exact hT.symm)
    subst he1; subst he2; subst hTeq
    exact .constDF hc hl1 hl2 hw1 hw2 heq
  | appDF _ _ ihf iha =>
    intro Γ e1 e2 T hl h1 h2 hT
    have he1 := vExpr_liftN_inj h1; have he2 := vExpr_liftN_inj h2
    have hTeq := vExpr_liftN_inj hT
    subst he1; subst he2; subst hTeq
    exact .appDF (ihf hl rfl rfl rfl) (iha hl rfl rfl rfl)
  | lamDF _ _ ihA ihb =>
    intro Γ e1 e2 T hl h1 h2 hT
    have he1 := vExpr_liftN_inj h1; have he2 := vExpr_liftN_inj h2
    have hTeq := vExpr_liftN_inj hT
    subst he1; subst he2; subst hTeq
    exact .lamDF (ihA hl rfl rfl rfl) (ihb (.succ hl) rfl rfl rfl)
  | forallEDF _ _ ihA ihB =>
    intro Γ e1 e2 T hl h1 h2 hT
    have he1 := vExpr_liftN_inj h1; have he2 := vExpr_liftN_inj h2
    have hTeq : T = .sort (.imax _ _) := vExpr_liftN_inj (by simpa [VExpr.liftN] using hT.symm)
    subst he1; subst he2; subst hTeq
    exact .forallEDF (ihA hl rfl rfl rfl) (ihB (.succ hl) rfl rfl rfl)
  | defeq _ _ ihAB ihe =>
    intro Γ e1 e2 T hl h1 h2 hT
    have he1 := vExpr_liftN_inj h1; have he2 := vExpr_liftN_inj h2
    have hTeq := vExpr_liftN_inj hT
    subst he1; subst he2; subst hTeq
    exact .defeq (ihAB hl rfl rfl rfl) (ihe hl rfl rfl rfl)
  | beta _ _ _ ihA ihb iha =>
    intro Γ e1 e2 T hl h1 h2 hT
    have he1 := vExpr_liftN_inj h1; have he2 := vExpr_liftN_inj h2
    have hTeq := vExpr_liftN_inj hT
    subst he1; subst he2; subst hTeq
    exact .beta (ihA hl rfl rfl rfl) (ihb (.succ hl) rfl rfl rfl) (iha hl rfl rfl rfl)
  | eta _ _ ihf ihA =>
    intro Γ e1 e2 T hl h1 h2 hT
    have he1 := vExpr_liftN_inj h1; have he2 := vExpr_liftN_inj h2
    have hTeq := vExpr_liftN_inj hT
    subst he1; subst he2; subst hTeq
    exact .eta (ihf hl rfl rfl rfl) (ihA hl rfl rfl rfl)
  | proofIrrel _ _ _ ihp ih1 ih2 =>
    intro Γ e1 e2 T hl h1 h2 hT
    have he1 := vExpr_liftN_inj h1; have he2 := vExpr_liftN_inj h2
    have hTeq := vExpr_liftN_inj hT
    subst he1; subst he2; subst hTeq
    exact .proofIrrel (ihp hl rfl rfl rfl) (ih1 hl rfl rfl rfl) (ih2 hl rfl rfl rfl)
  | @extra k0 _ df ls hdf hlen hwf =>
    intro Γ e1 e2 T _ h1 h2 hT
    have hclD := hcl.2 df hdf
    have hlC : (df.lhs.instL ls).ClosedN k0 :=
      VExpr.closedN_mono (Nat.zero_le k0) (VExpr.closedN_instL hclD.1.2)
    have hrC : (df.rhs.instL ls).ClosedN k0 :=
      VExpr.closedN_mono (Nat.zero_le k0) (VExpr.closedN_instL hclD.2.1.2)
    have htC : (df.type.instL ls).ClosedN k0 :=
      VExpr.closedN_mono (Nat.zero_le k0) (VExpr.closedN_instL hclD.2.2.2)
    have he1 : e1 = df.lhs.instL ls :=
      vExpr_liftN_inj (by rw [VExpr.liftN_closed hlC]; exact h1.symm)
    have he2 : e2 = df.rhs.instL ls :=
      vExpr_liftN_inj (by rw [VExpr.liftN_closed hrC]; exact h2.symm)
    have hTeq : T = df.type.instL ls :=
      vExpr_liftN_inj (by rw [VExpr.liftN_closed htC]; exact hT.symm)
    subst he1; subst he2; subst hTeq
    exact .extra hdf hlen hwf

/-! ## 2. Avenue B: Universal Finite-`InBound` `GEnvModel` Strengthening (`Sort 0..8`-Safe!) -/

section BoundedStrengthenSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

/-- Strengthen `HasTypeB ... Δ' (Z.liftN n k) (.sort w')` across ANY `CtxLift k n Δ Δ'` over
ANY `H : SemHierarchy InBound` (including `boundedHierarchy8` at `Sort 0..8`, EVEN across
uninhabited binders!). -/
theorem ctx_strengthen_hasTypeB_sort_wf {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    {k n : Nat} {Δ Δ' : List VExpr} {Z : VExpr} {w' : VLevel}
    (hw : CtxWfB InBound bud env U v Δ) (hw' : CtxWfB InBound bud env U v Δ')
    (hl0 : CtxLift k n Δ Δ') (hBw' : InBound (w'.eval v))
    (hZ' : HasTypeB InBound bud env U v Δ' (Z.liftN n k) (.sort w')) :
    ∃ w1, w1.WF U ∧ w'.Equiv w1 ∧ InBound (w1.eval v) ∧
      HasTypeB InBound bud env U v Δ Z (.sort w1) := by
  obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hw
  obtain ⟨pre, mid, suf, hpre, hmid, hρ0, hG'⟩ :=
    gEnvRel_ctxLift H bud env U v hcl hvPos hM hl0 hw' hS0.to_envRel
  obtain ⟨TZ, hZ0⟩ := ctx_strengthen_isDefEqB_wf H bud env U v hcl hvPos hM hSyn Z hw hw' hl0 hZ'
  have hSZ := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hw'
    (IsDefEqB.liftN hcl hl0 hZ0) hZ'
  have hEvZ : gEval H bud env U v M ρ0 TZ = gSort H bud env U v w' := by
    have h1 := hSZ.gEval_eq H bud env U v hcl hvPos hM hG'
    rw [← hmid, ← hpre] at h1
    rw [gEval_liftN H bud env U v M TZ pre mid suf] at h1
    simpa only [← hρ0, gEval] using h1
  have hww' := isDefEqB_levelWF_type InBound bud env U v hcl hG'.ctxLevelWF hZ'
  have hSZ0 : SpineTyEq InBound bud env U v Δ TZ (.sort w') :=
    spineTyEq_of_gEval_eq_id H bud env U v hcl hvPos
      (isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed hZ0)
      trivial
      (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hZ0 hS0.to_envRel).2.1
      ⟨hww', hBw'⟩
      (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hZ0 hS0).1
      (by simp only [gSpineSyn, gEval, vExprInstSub]; unfold gSort; dsimp only
          rw [gSyn_gType, decKSet_encKSet]
          exact gSortSyn_self InBound bud env U v hww' Δ)
      (hEvZ.symm ▸ isGType_gSort H bud env U v hww' hBw') hEvZ
  obtain ⟨w1, hww1, heq1, hZw1⟩ := (IsDefEqTopB.ofB hZ0 hSZ0).to_tyEqGen_sort hcl |>.hasType_l
  exact ⟨w1, hww1, heq1, heq1 v ▸ hBw', hZw1⟩

/-- Strengthen `TyEqGen` across ANY `CtxLift k n Δ Δ'` over ANY `H : SemHierarchy InBound`
(instantiated at `boundedHierarchy8` for `Sort 0..8`, `<= std3`, `0` `OmegaInaccessible`!). -/
theorem tyEqGen_strengthen_wf {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    {k n : Nat} {Δ Δ' : List VExpr} {X Y : VExpr} {u : VLevel}
    (hw : CtxWfB InBound bud env U v Δ) (hw' : CtxWfB InBound bud env U v Δ')
    (hl0 : CtxLift k n Δ Δ') (hBu : InBound (u.eval v))
    (ht : TyEqGen InBound bud env U v u Δ' (X.liftN n k) (Y.liftN n k)) :
    ∃ u0, u0.WF U ∧ u.Equiv u0 ∧ InBound (u0.eval v) ∧
      HasTypeB InBound bud env U v Δ X (.sort u0) ∧
      TyEqGen InBound bud env U v u Δ X Y ∧
      env.IsDefEq U Δ X Y (.sort u0) := by
  obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hw
  obtain ⟨pre, mid, suf, hpre, hmid, hρ0, hG'⟩ :=
    gEnvRel_ctxLift H bud env U v hcl hvPos hM hl0 hw' hS0.to_envRel
  obtain ⟨uX', _, heqX', hX'⟩ := ht.hasType_l
  obtain ⟨uY', _, heqY', hY'⟩ := ht.symm.hasType_l
  obtain ⟨uX, hwuX, heqXX, hBuX, hX0⟩ :=
    ctx_strengthen_hasTypeB_sort_wf H bud env U v hcl hvPos hM hSyn hw hw' hl0
      (heqX' v ▸ hBu) hX'
  obtain ⟨uY, hwuY, _, hBuY, hY0⟩ :=
    ctx_strengthen_hasTypeB_sort_wf H bud env U v hcl hvPos hM hSyn hw hw' hl0
      (heqY' v ▸ hBu) hY'
  have hEvXY : gEval H bud env U v M ρ0 X = gEval H bud env U v M ρ0 Y := by
    have h1 := tyEqGen_gEval_eq H bud env U v hcl hvPos hM hG' ht
    rw [← hmid, ← hpre] at h1
    rw [gEval_liftN H bud env U v M X pre mid suf,
      gEval_liftN H bud env U v M Y pre mid suf] at h1
    simpa only [← hρ0] using h1
  obtain ⟨_, _, hmemX, hTyX⟩ :=
    gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hX0 hS0.to_envRel
  obtain ⟨_, _, hmemY, hTyY⟩ :=
    gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hY0 hS0.to_envRel
  simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwuX hBuX] at hmemX
  simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwuY hBuY] at hmemY
  have hSynOf : ∀ {Z : VExpr} {w : VLevel} (hww : w.WF U) (hBw : InBound (w.eval v)),
      HasTypeB InBound bud env U v Δ Z (.sort w) →
      H.mem (gEval H bud env U v M ρ0 Z) (gSortCar H bud env U v w) →
      gSpineSyn H bud env U v M ρ0 Z Δ (idSub Δ.length) := by
    intro Z w hww hBw hZ hmemZ
    have hRel := gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hZ hS0
    cases Z with
    | forallE _ _ => exact hRel.2.2.2.1 w hww hBw hmemZ _ _ rfl
    | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
      have hr : gEffRel H bud env U v (gSort H bud env U v w)
          (gEval H bud env U v M ρ0 _) Δ (vExprInstSub (idSub Δ.length) 0 _) := hRel.2.1
      rw [gEffRel_gSort H bud env U v hww hBw hmemZ] at hr
      exact hr
  have hSXY : SpineTyEq InBound bud env U v Δ X Y :=
    spineTyEq_of_gEval_eq_id H bud env U v hcl hvPos
      (isDefEqB_closedN hcl hX0).1 (isDefEqB_closedN hcl hY0).1
      (hTyX uX hwuX hBuX hmemX).1 (hTyY uY hwuY hBuY hmemY).1
      (hSynOf hwuX hBuX hX0 hmemX) (hSynOf hwuY hBuY hY0 hmemY)
      (isGType_of_mem_gSortCar H bud env U v hBuX hmemX) hEvXY
  have htXY := hSXY.to_tyEqGen_of_hasTypeB H bud env U v hcl hvPos hM hSyn hw hBuX hX0
  have heqU : u.Equiv uX := VLevel.equiv_trans heqX' heqXX
  exact ⟨uX, hwuX, heqU, hBuX, hX0, htXY.congr_lvl (VLevel.equiv_symm heqU),
    htXY.to_isDefEq hwuX⟩

/-- **Universal Finite-`InBound` `SpineTyEq` Strengthening** (works EVEN at `Sort 8` and
`∀ A1, ..., Sort 8` over `boundedHierarchy8`, `<= std3`, `0` `OmegaInaccessible`!):
simultaneously returns `SpineTyEq` in `Δ` AND a 13-rule `env.IsDefEq U Δ X Y (.sort u)`! -/
theorem spineTyEq_strengthen_wf {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    {k n : Nat} {Δ Δ' : List VExpr} {X Y : VExpr}
    (hw : CtxWfB InBound bud env U v Δ) (hw' : CtxWfB InBound bud env U v Δ')
    (hl0 : CtxLift k n Δ Δ')
    (hSp : SpineTyEq InBound bud env U v Δ' (X.liftN n k) (Y.liftN n k)) :
    SpineTyEq InBound bud env U v Δ X Y ∧ ∃ u, env.IsDefEq U Δ X Y (.sort u) := by
  generalize hEX : X.liftN n k = X' at hSp
  generalize hEY : Y.liftN n k = Y' at hSp
  induction hSp generalizing k n Δ X Y with
  | ofTy hBu ht =>
    subst hEX; subst hEY
    obtain ⟨u0, _, _, _, _, ht0, h13⟩ :=
      tyEqGen_strengthen_wf H bud env U v hcl hvPos hM hSyn hw hw' hl0 hBu ht
    exact ⟨.ofTy hBu ht0, u0, h13⟩
  | sort hw1 hw2 heq hB1 =>
    cases X with
    | sort l1 =>
      cases Y with
      | sort l2 =>
        simp only [VExpr.liftN] at hEX hEY
        injection hEX with h1; injection hEY with h2; subst h1; subst h2
        exact ⟨.sort hw1 hw2 heq hB1, .succ l1, .sortDF hw1 hw2 heq⟩
      | bvar _ => simp only [VExpr.liftN] at hEY; split at hEY <;> cases hEY
      | const _ _ | app _ _ | lam _ _ | forallE _ _ => simp only [VExpr.liftN] at hEY; cases hEY
    | bvar _ => simp only [VExpr.liftN] at hEX; split at hEX <;> cases hEX
    | const _ _ | app _ _ | lam _ _ | forallE _ _ => simp only [VExpr.liftN] at hEX; cases hEX
  | @forallE _ _ _ _ _ _ hBu hA _ ihB =>
    cases X with
    | forallE A1 B1 =>
      cases Y with
      | forallE A2 B2 =>
        simp only [VExpr.liftN] at hEX hEY
        injection hEX with hA1 hB1; injection hEY with hA2 hB2
        subst hA1; subst hB1; subst hA2; subst hB2
        obtain ⟨uA, _, _, hBuA, hA10, hAt0, hA13⟩ :=
          tyEqGen_strengthen_wf H bud env U v hcl hvPos hM hSyn hw hw' hl0 hBu hA
        obtain ⟨uA', _, heqA', hA1'⟩ := hA.hasType_l
        obtain ⟨hSpB, wB, hB13⟩ :=
          ihB (.cons hw hBuA hA10) (.cons hw' (heqA' v ▸ hBu) hA1') (.succ hl0) rfl rfl
        exact ⟨.forallE hBu hAt0 hSpB, .imax uA wB, .forallEDF hA13 hB13⟩
      | bvar _ => simp only [VExpr.liftN] at hEY; split at hEY <;> cases hEY
      | sort _ | const _ _ | app _ _ | lam _ _ => simp only [VExpr.liftN] at hEY; cases hEY
    | bvar _ => simp only [VExpr.liftN] at hEX; split at hEX <;> cases hEX
    | sort _ | const _ _ | app _ _ | lam _ _ => simp only [VExpr.liftN] at hEX; cases hEX

/-- **Exact-Type `IsDefEqTopB` Strengthening at Arbitrary `InBound` (ZERO `hT0`, EVEN at
`Sort 8` ceiling and across uninhabited binders!)**. -/
theorem ctx_strengthen_isDefEqTopB_wf {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    {k n : Nat} {Γ Γ' : List VExpr} {e0 T0 : VExpr}
    (hwf : CtxWfB InBound bud env U v Γ) (hwf' : CtxWfB InBound bud env U v Γ')
    (hl : CtxLift k n Γ Γ')
    (h : IsDefEqTopB InBound bud env U v Γ' (e0.liftN n k) (e0.liftN n k) (T0.liftN n k)) :
    IsDefEqTopB InBound bud env U v Γ e0 e0 T0 := by
  obtain ⟨T', hB', hSp'⟩ := h.hasTypeB_l
  obtain ⟨T1, he0⟩ := ctx_strengthen_isDefEqB_wf H bud env U v hcl hvPos hM hSyn e0 hwf hwf' hl hB'
  have hS1 := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwf'
    (IsDefEqB.liftN hcl hl he0) hB'
  have hS10 : SpineTyEq InBound bud env U v Γ' (T1.liftN n k) (T0.liftN n k) :=
    hS1.trans_wf H bud env U v hcl hvPos hM hSyn hwf' hSp'
  have hSp0 := (spineTyEq_strengthen_wf H bud env U v hcl hvPos hM hSyn hwf hwf' hl hS10).1
  exact .ofB he0 hSp0

/-- **Exact Finite-`InBound` `hStr2` Discharge (`HasTypeB → env.HasType`):**
strengthens ANY `InBound`-bounded 13-rule `HasTypeB` derivation across ANY `CtxLift k n Γ Γ'`
between `CtxWfB` contexts directly into 13-rule `env.HasType U Γ e0 T0` — ZERO `hT0` hypothesis,
EVEN at `Sort 8` ceiling and EVEN across uninhabited binders `A` (instantiated at
`boundedHierarchy8`, `<= std3`, `0` `OmegaInaccessible`!). -/
theorem ctx_strengthen_hasTypeB_to_13_wf {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    {k n : Nat} {Γ Γ' : List VExpr} {e0 T0 : VExpr}
    (hwf : CtxWfB InBound bud env U v Γ) (hwf' : CtxWfB InBound bud env U v Γ')
    (hl : CtxLift k n Γ Γ')
    (h : HasTypeB InBound bud env U v Γ' (e0.liftN n k) (T0.liftN n k)) :
    env.HasType U Γ e0 T0 := by
  obtain ⟨T1, he0⟩ := ctx_strengthen_isDefEqB_wf H bud env U v hcl hvPos hM hSyn e0 hwf hwf' hl h
  have hS := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwf'
    (IsDefEqB.liftN hcl hl he0) h
  obtain ⟨_, _, h13⟩ := spineTyEq_strengthen_wf H bud env U v hcl hvPos hM hSyn hwf hwf' hl hS
  exact .defeq h13 he0.toIsDefEq

/-- **Full 19-Rule `HasTypeCastB` (`oc = False`) → 13-Rule `env.HasType` Strengthening at Finite
`InBound` (ZERO `hT0`, EVEN at `Sort 8` and uninhabited binders!)**. -/
theorem ctx_strengthen_hasTypeCastB_to_13_wf {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    {k n : Nat} {Γ Γ' : List VExpr} {e0 T0 : VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hwf' : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ')
    (hl : CtxLift k n Γ Γ')
    (h : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ'
      (e0.liftN n k) (T0.liftN n k)) :
    env.HasType U Γ e0 T0 := by
  have hwfB := ctxWfCastB_to_ctxWfB H bud env U v hcl hvPos hM hSyn hwf
  have hwfB' := ctxWfCastB_to_ctxWfB H bud env U v hcl hvPos hM hSyn hwf'
  have hTop' := isDefEqCastB_to_isDefEqTopB H bud env U v hcl hvPos hM hSyn hwf' h
  exact (ctx_strengthen_isDefEqTopB_wf H bud env U v hcl hvPos hM hSyn hwfB hwfB' hl hTop')
    |>.to_env_isDefEq

/-- **Same-Type `HasTypeB` Strengthening from `T0 : Sort u` in `Γ'`** (no need to know `T0 : Sort u`
in `Γ` beforehand — strengthens `T0` automatically!). -/
theorem ctx_strengthen_hasTypeB_same_type_of_sort {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    {k n : Nat} {Γ Γ' : List VExpr} {e0 T0 : VExpr} {u : VLevel}
    (hwf : CtxWfB InBound bud env U v Γ) (hwf' : CtxWfB InBound bud env U v Γ')
    (hl : CtxLift k n Γ Γ') (hBu : InBound (u.eval v))
    (hT' : HasTypeB InBound bud env U v Γ' (T0.liftN n k) (.sort u))
    (h : HasTypeB InBound bud env U v Γ' (e0.liftN n k) (T0.liftN n k)) :
    HasTypeB InBound bud env U v Γ e0 T0 := by
  obtain ⟨u0, _, _, hBu0, hT0⟩ :=
    ctx_strengthen_hasTypeB_sort_wf H bud env U v hcl hvPos hM hSyn hwf hwf' hl hBu hT'
  exact ctx_strengthen_same_type_isDefEqB_wf H bud env U v hcl hvPos hM hSyn hwf hwf' hl hBu0 hT0 h

end BoundedStrengthenSec

/-! ## 3. `Sort 0..8`-Bounded `TrExprSB` (Including `.letE`!) & Full Non-`.proj` Strengthening -/

/-- `InBound`-bounded structural translation `TrExprSB`: exact mirror of `TrExprS` where `.letE`
records `InBound`-bounded `HasTypeB` proofs (matching 100% of `WFStd3CastB7` and `bs_kissat`,
and coinciding verbatim with `TrExprS` when `InBound := fun _ => True`, `bud := VBudget.top`). -/
inductive TrExprSB (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv) (lkenv : LkEnv)
    (lps : List LkName) (v : Nat → Nat) : VLCtx → LkExpr → VExpr → Prop where
  | bvar {Δ : VLCtx} {i : Nat} {e' : VExpr} :
      Δ.lookupBVar i = some e' → TrExprSB InBound bud env lkenv lps v Δ (.bvar i) e'
  | fvar {Δ : VLCtx} {id : LkName} {e' : VExpr} :
      Δ.lookupFVar id = some e' → TrExprSB InBound bud env lkenv lps v Δ (.fvar id) e'
  | sort {Δ : VLCtx} {u : LkLevel} {u' : VLevel} :
      lkLevelToVLevel lps u = some u' →
      TrExprSB InBound bud env lkenv lps v Δ (.sort u) (.sort u')
  | const {Δ : VLCtx} {nm : LkName} {us : List LkLevel} {us' : List VLevel} :
      lkLevelsToVLevels lps us = some us' →
      TrExprSB InBound bud env lkenv lps v Δ (.const nm us) (.const (lkNameToVName nm) us')
  | app {Δ : VLCtx} {f a : LkExpr} {f' a' : VExpr} :
      TrExprSB InBound bud env lkenv lps v Δ f f' →
      TrExprSB InBound bud env lkenv lps v Δ a a' →
      TrExprSB InBound bud env lkenv lps v Δ (.app f a) (.app f' a')
  | lam {Δ : VLCtx} {nm : LkName} {ty body : LkExpr} {bi : LkBinderInfo} {ty' body' : VExpr} :
      TrExprSB InBound bud env lkenv lps v Δ ty ty' →
      TrExprSB InBound bud env lkenv lps v (Δ.pushLam none ty') body body' →
      TrExprSB InBound bud env lkenv lps v Δ (.lam nm ty body bi) (.lam ty' body')
  | forallE {Δ : VLCtx} {nm : LkName} {ty body : LkExpr} {bi : LkBinderInfo}
      {ty' body' : VExpr} :
      TrExprSB InBound bud env lkenv lps v Δ ty ty' →
      TrExprSB InBound bud env lkenv lps v (Δ.pushLam none ty') body body' →
      TrExprSB InBound bud env lkenv lps v Δ (.forallE nm ty body bi) (.forallE ty' body')
  | letE {Δ : VLCtx} {nm : LkName} {ty val body : LkExpr} {nd : Bool}
      {ty' val' body' : VExpr} {u : VLevel} :
      TrExprSB InBound bud env lkenv lps v Δ ty ty' →
      TrExprSB InBound bud env lkenv lps v Δ val val' →
      InBound (u.eval v) →
      HasTypeB InBound bud env lps.length v Δ.toVCtx ty' (.sort u) →
      HasTypeB InBound bud env lps.length v Δ.toVCtx val' ty' →
      TrExprSB InBound bud env lkenv lps v (Δ.pushLet none ty' val') body body' →
      TrExprSB InBound bud env lkenv lps v Δ (.letE nm ty val body nd) body'
  | lit {Δ : VLCtx} {l : LkLiteral} :
      TrExprSB InBound bud env lkenv lps v Δ (.lit l) (trLit l)
  | mdata {Δ : VLCtx} {md : LkMData} {e : LkExpr} {e' : VExpr} :
      TrExprSB InBound bud env lkenv lps v Δ e e' →
      TrExprSB InBound bud env lkenv lps v Δ (.mdata md e) e'
  | proj {Δ : VLCtx} {sname : LkName} {idx : Nat} {e : LkExpr}
      {e' eTy projE projTy : VExpr} :
      TrExprSB InBound bud env lkenv lps v Δ e e' →
      env.HasType lps.length Δ.toVCtx e' eTy →
      TrProj env lkenv lps.length Δ.toVCtx sname idx e' eTy projE projTy →
      TrExprSB InBound bud env lkenv lps v Δ (.proj sname idx e) projE

theorem TrExprSB.to_trExprS {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {e : LkExpr} {e' : VExpr}
    (h : TrExprSB InBound bud env lkenv lps v Δ e e') :
    TrExprS env lkenv lps Δ e e' := by
  induction h with
  | bvar hlu => exact .bvar hlu
  | fvar hlu => exact .fvar hlu
  | sort hu => exact .sort hu
  | const hus => exact .const hus
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ iht ihb => exact .lam iht ihb
  | forallE _ _ iht ihb => exact .forallE iht ihb
  | letE _ _ _ hTy hVal _ iht ihv ihb => exact .letE iht ihv hTy.toIsDefEq hVal.toIsDefEq ihb
  | lit => exact .lit
  | mdata _ ih => exact .mdata ih
  | proj _ he hpr ih => exact .proj ih he hpr

theorem trExprS_noLetProj_to_trExprSB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {e : LkExpr} {e' : VExpr}
    (hnlp : lkExprNoLetProj e) (h : TrExprS env lkenv lps Δ e e') :
    TrExprSB InBound bud env lkenv lps v Δ e e' := by
  revert hnlp
  induction h with
  | bvar hlu => intro _; exact .bvar hlu
  | fvar hlu => intro _; exact .fvar hlu
  | sort hu => intro _; exact .sort hu
  | const hus => intro _; exact .const hus
  | app _ _ ihf iha => intro hnlp; exact .app (ihf hnlp.1) (iha hnlp.2)
  | lam _ _ iht ihb => intro hnlp; exact .lam (iht hnlp.1) (ihb hnlp.2)
  | forallE _ _ iht ihb => intro hnlp; exact .forallE (iht hnlp.1) (ihb hnlp.2)
  | letE _ _ _ _ _ => intro hnlp; exact False.elim hnlp
  | lit => intro _; exact .lit
  | mdata _ ih => intro hnlp; exact .mdata (ih hnlp)
  | proj _ _ _ => intro hnlp; exact False.elim hnlp

theorem trExprS_to_trExprSB_unbounded {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {e : LkExpr} {e' : VExpr}
    (h : TrExprS env lkenv lps Δ e e') :
    TrExprSB (fun _ => True) VBudget.top env lkenv lps v Δ e e' := by
  induction h with
  | bvar hlu => exact .bvar hlu
  | fvar hlu => exact .fvar hlu
  | sort hu => exact .sort hu
  | const hus => exact .const hus
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ iht ihb => exact .lam iht ihb
  | forallE _ _ iht ihb => exact .forallE iht ihb
  | letE _ _ hTy hVal _ iht ihv ihb =>
    exact .letE iht ihv trivial (isDefEq_to_isDefEqB_unbounded hTy)
      (isDefEq_to_isDefEqB_unbounded hVal) ihb
  | lit => exact .lit
  | mdata _ ih => exact .mdata ih
  | proj _ he hpr ih => exact .proj ih he hpr

private def liftPreDeclH (k : Nat) : VLocalDecl → VLocalDecl
  | .vlam B => .vlam (B.liftN 1 k)
  | .vlet T V => .vlet (T.liftN 1 k) (V.liftN 1 k)

private def liftPreH : List (Option LkName × VLocalDecl) → List (Option LkName × VLocalDecl)
  | [] => []
  | (o, d) :: rs => (o, liftPreDeclH (vLCtxToVCtx rs).length d) :: liftPreH rs

private theorem vLCtxToVCtx_append_h :
    ∀ (pre rest : List (Option LkName × VLocalDecl)),
      vLCtxToVCtx (pre ++ rest) = vLCtxToVCtx pre ++ vLCtxToVCtx rest
  | [], _ => rfl
  | (_, .vlam _) :: rs, rest => by simp [vLCtxToVCtx, vLCtxToVCtx_append_h rs rest]
  | (_, .vlet _ _) :: rs, rest => by simp [vLCtxToVCtx, vLCtxToVCtx_append_h rs rest]

private theorem vLCtxToVCtx_liftPre_ctxLift_h (A : VExpr)
    (rest : List (Option LkName × VLocalDecl)) :
    ∀ pre0 : List (Option LkName × VLocalDecl),
      CtxLift (vLCtxToVCtx pre0).length 1 (vLCtxToVCtx (pre0 ++ rest))
        (vLCtxToVCtx (liftPreH pre0 ++ (none, .vlam A) :: rest))
  | [] => by simpa [liftPreH, vLCtxToVCtx] using CtxLift.zero (Δ := [A]) (Γ := vLCtxToVCtx rest) rfl
  | (_, .vlam B) :: rs => by
      simp only [liftPreH, liftPreDeclH, List.cons_append, vLCtxToVCtx, List.length_cons]
      exact .succ (vLCtxToVCtx_liftPre_ctxLift_h A rest rs)
  | (_, .vlet _ _) :: rs => by
      simp only [liftPreH, liftPreDeclH, List.cons_append, vLCtxToVCtx]
      exact vLCtxToVCtx_liftPre_ctxLift_h A rest rs

private theorem vLCtxLookupBVar_liftPre_drop_h (A : VExpr)
    (rest : List (Option LkName × VLocalDecl)) :
    ∀ (pre0 : List (Option LkName × VLocalDecl)) (i : Nat) (x' : VExpr),
      i ≠ pre0.length →
      vLCtxLookupBVar (liftPreH pre0 ++ (none, .vlam A) :: rest) i = some x' →
      ∃ x0', vLCtxLookupBVar (pre0 ++ rest) (if i < pre0.length then i else i - 1) = some x0' ∧
        x' = x0'.liftN 1 (vLCtxToVCtx pre0).length
  | [], i, x', hne, hlu => by
      cases i with
      | zero => exact absurd rfl hne
      | succ k =>
        simp only [liftPreH, List.nil_append, vLCtxLookupBVar, Option.map_eq_some_iff] at hlu
        obtain ⟨x0, hx0, rfl⟩ := hlu
        exact ⟨x0, by simpa [vLCtxToVCtx] using hx0, rfl⟩
  | (_, .vlam _) :: rs, i, x', hne, hlu => by
      cases i with
      | zero =>
        simp only [liftPreH, liftPreDeclH, List.cons_append, vLCtxLookupBVar,
          Option.some.injEq] at hlu
        subst hlu
        exact ⟨.bvar 0, by simp [vLCtxLookupBVar], by simp [vLCtxToVCtx, VExpr.liftN]⟩
      | succ k =>
        simp only [liftPreH, liftPreDeclH, List.cons_append, vLCtxLookupBVar,
          Option.map_eq_some_iff] at hlu
        obtain ⟨y', hy', rfl⟩ := hlu
        have hkne : k ≠ rs.length := fun h => hne (by simp [h])
        obtain ⟨y0, hy0, rfl⟩ := vLCtxLookupBVar_liftPre_drop_h A rest rs k y' hkne hy'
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
        simp only [liftPreH, liftPreDeclH, List.cons_append, vLCtxLookupBVar,
          Option.some.injEq] at hlu
        subst hlu
        exact ⟨val, by simp [vLCtxLookupBVar], rfl⟩
      | succ k =>
        simp only [liftPreH, liftPreDeclH, List.cons_append, vLCtxLookupBVar] at hlu
        have hkne : k ≠ rs.length := fun h => hne (by simp [h])
        obtain ⟨y0, hy0, rfl⟩ := vLCtxLookupBVar_liftPre_drop_h A rest rs k x' hkne hlu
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

private theorem vLCtxLookupFVar_liftPre_drop_h (A : VExpr)
    (rest : List (Option LkName × VLocalDecl)) :
    ∀ (pre0 : List (Option LkName × VLocalDecl)) (fid : LkName) (x' : VExpr),
      (∀ p ∈ pre0, p.1 = none) →
      vLCtxLookupFVar (liftPreH pre0 ++ (none, .vlam A) :: rest) fid = some x' →
      ∃ x0', vLCtxLookupFVar (pre0 ++ rest) fid = some x0' ∧
        x' = x0'.liftN 1 (vLCtxToVCtx pre0).length
  | [], fid, x', _, hlu => by
      simp only [liftPreH, List.nil_append, vLCtxLookupFVar, Option.map_eq_some_iff] at hlu
      obtain ⟨x0, hx0, rfl⟩ := hlu; exact ⟨x0, hx0, rfl⟩
  | (onm, .vlam B) :: rs, fid, x', hNoF, hlu => by
      have hnone : onm = none := hNoF (onm, .vlam B) List.mem_cons_self
      subst hnone
      simp only [liftPreH, liftPreDeclH, List.cons_append, vLCtxLookupFVar,
        Option.map_eq_some_iff] at hlu
      obtain ⟨y', hy', rfl⟩ := hlu
      obtain ⟨y0, hy0, rfl⟩ := vLCtxLookupFVar_liftPre_drop_h A rest rs fid y'
        (fun q hq => hNoF q (List.mem_cons_of_mem _ hq)) hy'
      refine ⟨y0.liftN 1 0, by simp [vLCtxLookupFVar, hy0], ?_⟩
      have hc := VExpr.liftN_liftN_comm y0 1 1 0 (vLCtxToVCtx rs).length (Nat.zero_le _)
      simpa [vLCtxToVCtx, Nat.add_comm] using hc.symm
  | (onm, .vlet _ _) :: rs, fid, x', hNoF, hlu => by
      have hnone : onm = none := hNoF (onm, _) List.mem_cons_self
      subst hnone
      simp only [liftPreH, liftPreDeclH, List.cons_append, vLCtxLookupFVar] at hlu
      obtain ⟨y0, hy0, rfl⟩ := vLCtxLookupFVar_liftPre_drop_h A rest rs fid x'
        (fun q hq => hNoF q (List.mem_cons_of_mem _ hq)) hlu
      exact ⟨y0, by simp [vLCtxLookupFVar, hy0], rfl⟩

/-- **Unconditional Finite-`InBound` Binder-Drop for ALL 10 Non-`.proj` Constructors (INCLUDING
ARBITRARY NESTED `.letE`!)**: drops an unused (even uninhabited!) `pushLam none A` binder from
`TrExprSB` directly from `GEnvModel` + `DefEqsSynInvB` over ANY `SemHierarchy InBound`
(instantiated at `boundedHierarchy8` for `Sort 0..8`, `<= std3`, `0` `OmegaInaccessible`!). -/
theorem trExprSB_drop_pushLam_noProj_wf {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {v : Nat → Nat}
    {lps : List LkName} {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < lps.length, 1 ≤ v i)
    (hM : GEnvModel H bud env lps.length v M) (hSyn : DefEqsSynInvB InBound bud env)
    {Δ : VLCtx} {A : VExpr} {e : LkExpr} {e' T : VExpr}
    (hWf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v (A :: Δ.toVCtx))
    (hnp : lkExprNoProj e) (hlc : lkExprLC e)
    (htr : TrExprSB InBound bud env lkenv lps v (Δ.pushLam none A) e e')
    (hT : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v (A :: Δ.toVCtx)
      e' T) :
    ∃ e0', TrExprSB InBound bud env lkenv lps v Δ e e0' ∧ e' = e0'.liftN 1 0 := by
  have hWfB1 := ctxWfCastB_to_ctxWfB H bud env lps.length v hcl hvPos hM hSyn hWf
  have hWfB0 : CtxWfB InBound bud env lps.length v Δ.toVCtx := by
    cases hWfB1 with | cons h0 _ _ => exact h0
  obtain ⟨T1, hTB, _⟩ :=
    (isDefEqCastB_to_isDefEqTopB H bud env lps.length v hcl hvPos hM hSyn hWf hT).hasTypeB_l
  have hMain : ∀ {Δ1 : VLCtx} {x : LkExpr} {x' : VExpr},
      TrExprSB InBound bud env lkenv lps v Δ1 x x' → lkExprNoProj x →
      ∀ (pre0 : List (Option LkName × VLocalDecl)) {Tx : VExpr},
        Δ1 = ⟨liftPreH pre0 ++ (none, .vlam A) :: Δ.entries⟩ →
        (∀ p ∈ pre0, p.1 = none) →
        x.structLooseBVarRange ≤ pre0.length →
        CtxWfB InBound bud env lps.length v (vLCtxToVCtx (pre0 ++ Δ.entries)) →
        CtxWfB InBound bud env lps.length v Δ1.toVCtx →
        HasTypeB InBound bud env lps.length v Δ1.toVCtx x' Tx →
        ∃ x0', TrExprSB InBound bud env lkenv lps v ⟨pre0 ++ Δ.entries⟩ x x0' ∧
          x' = x0'.liftN 1 (vLCtxToVCtx pre0).length := by
    intro Δ1 x x' htrX; induction htrX with
    | @bvar _ i x' hlu =>
      intro _ pre0 _ hEq _ hRng _ _ _; subst hEq
      have hiLt : i < pre0.length := by simp only [LkExpr.structLooseBVarRange] at hRng; omega
      obtain ⟨x0', hx0', hlift⟩ :=
        vLCtxLookupBVar_liftPre_drop_h A Δ.entries pre0 i x' (Nat.ne_of_lt hiLt) hlu
      rw [ite_eq_left hiLt] at hx0'; exact ⟨x0', .bvar hx0', hlift⟩
    | @fvar _ fid x' hlu =>
      intro _ pre0 _ hEq hNoF _ _ _ _; subst hEq
      obtain ⟨x0', hx0', hlift⟩ :=
        vLCtxLookupFVar_liftPre_drop_h A Δ.entries pre0 fid x' hNoF hlu
      exact ⟨x0', .fvar hx0', hlift⟩
    | sort hu => intro _ _ _ _ _ _ _ _ _; exact ⟨_, .sort hu, rfl⟩
    | const hus => intro _ _ _ _ _ _ _ _ _; exact ⟨_, .const hus, rfl⟩
    | app _ _ ihf iha =>
      intro hnpX pre0 Tx hEq hNoF hRng hW0 hW1 hTx
      simp only [LkExpr.structLooseBVarRange] at hRng
      obtain ⟨ρ1, hS1⟩ := gSubRel_id_of_ctxWfB H bud env lps.length v hcl hvPos hM hW1
      obtain ⟨A', B', hf', ha', _⟩ :=
        (isDefEqB_gTypeEq_inv H bud env lps.length v hcl hvPos hM hSyn hTx hS1.to_envRel).1
          _ _ rfl
      obtain ⟨f0, hf0, rfl⟩ := ihf hnpX.1 pre0 hEq hNoF
        (Nat.le_trans (Nat.le_max_left _ _) hRng) hW0 hW1 hf'
      obtain ⟨a0, ha0, rfl⟩ := iha hnpX.2 pre0 hEq hNoF
        (Nat.le_trans (Nat.le_max_right _ _) hRng) hW0 hW1 ha'
      exact ⟨.app f0 a0, .app hf0 ha0, rfl⟩
    | @lam _ _ _ body _ _ _ _ _ iht ihb =>
      intro hnpX pre0 Tx hEq hNoF hRng hW0 hW1 hTx; subst hEq
      simp only [LkExpr.structLooseBVarRange] at hRng
      obtain ⟨ρ1, hS1⟩ := gSubRel_id_of_ctxWfB H bud env lps.length v hcl hvPos hM hW1
      obtain ⟨u, B', _, hBu, hD', hb', _⟩ :=
        (isDefEqB_gTypeEq_inv H bud env lps.length v hcl hvPos hM hSyn hTx hS1.to_envRel).2.2.1
          _ _ rfl
      obtain ⟨t0, ht0, rfl⟩ := iht hnpX.1 pre0 rfl hNoF
        (Nat.le_trans (Nat.le_max_left _ _) hRng) hW0 hW1 hD'
      have hLift := vLCtxToVCtx_liftPre_ctxLift_h A Δ.entries pre0
      obtain ⟨u0, _, _, hBu0, ht0Ty⟩ :=
        ctx_strengthen_hasTypeB_sort_wf H bud env lps.length v hcl hvPos hM hSyn hW0 hW1 hLift
          hBu hD'
      have hRngB : body.structLooseBVarRange ≤ ((none, .vlam t0) :: pre0).length := by
        have h1 := Nat.le_trans (Nat.le_max_right _ _) hRng; simp only [List.length_cons]; omega
      have hNoFB : ∀ p ∈ ((none, .vlam t0) :: pre0), p.1 = none := fun p hp =>
        (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hNoF p)
      have hW0B : CtxWfB InBound bud env lps.length v
          (vLCtxToVCtx (((none, .vlam t0) :: pre0) ++ Δ.entries)) :=
        .cons hW0 hBu0 ht0Ty
      have hW1B : CtxWfB InBound bud env lps.length v
          (VLCtx.pushLam ⟨liftPreH pre0 ++ (none, .vlam A) :: Δ.entries⟩ none
            (t0.liftN 1 (vLCtxToVCtx pre0).length)).toVCtx :=
        .cons hW1 hBu hD'
      obtain ⟨b0, hb0, rfl⟩ := ihb hnpX.2 ((none, .vlam t0) :: pre0) rfl hNoFB hRngB hW0B hW1B hb'
      exact ⟨.lam t0 b0, .lam ht0 hb0, rfl⟩
    | @forallE _ _ _ body _ _ _ _ _ iht ihb =>
      intro hnpX pre0 Tx hEq hNoF hRng hW0 hW1 hTx; subst hEq
      simp only [LkExpr.structLooseBVarRange] at hRng
      obtain ⟨ρ1, hS1⟩ := gSubRel_id_of_ctxWfB H bud env lps.length v hcl hvPos hM hW1
      obtain ⟨u, w, _, _, hBu, _, hD', hB', _⟩ :=
        (isDefEqB_sem_type_inv H bud env lps.length v hcl hvPos hM hSyn hTx
          hS1.to_envRel).1.2.2.2.2.2 _ _ rfl
      obtain ⟨t0, ht0, rfl⟩ := iht hnpX.1 pre0 rfl hNoF
        (Nat.le_trans (Nat.le_max_left _ _) hRng) hW0 hW1 hD'
      have hLift := vLCtxToVCtx_liftPre_ctxLift_h A Δ.entries pre0
      obtain ⟨u0, _, _, hBu0, ht0Ty⟩ :=
        ctx_strengthen_hasTypeB_sort_wf H bud env lps.length v hcl hvPos hM hSyn hW0 hW1 hLift
          hBu hD'
      have hRngB : body.structLooseBVarRange ≤ ((none, .vlam t0) :: pre0).length := by
        have h1 := Nat.le_trans (Nat.le_max_right _ _) hRng; simp only [List.length_cons]; omega
      have hNoFB : ∀ p ∈ ((none, .vlam t0) :: pre0), p.1 = none := fun p hp =>
        (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hNoF p)
      have hW0B : CtxWfB InBound bud env lps.length v
          (vLCtxToVCtx (((none, .vlam t0) :: pre0) ++ Δ.entries)) :=
        .cons hW0 hBu0 ht0Ty
      have hW1B : CtxWfB InBound bud env lps.length v
          (VLCtx.pushLam ⟨liftPreH pre0 ++ (none, .vlam A) :: Δ.entries⟩ none
            (t0.liftN 1 (vLCtxToVCtx pre0).length)).toVCtx :=
        .cons hW1 hBu hD'
      obtain ⟨b0, hb0, rfl⟩ := ihb hnpX.2 ((none, .vlam t0) :: pre0) rfl hNoFB hRngB hW0B hW1B hB'
      exact ⟨.forallE t0 b0, .forallE ht0 hb0, rfl⟩
    | @letE _ _ _ _ body _ _ _ _ u _ _ hBu hTy hVal _ iht ihv ihb =>
      intro hnpX pre0 Tx hEq hNoF hRng hW0 hW1 hTx; subst hEq
      simp only [LkExpr.structLooseBVarRange] at hRng
      have h12 : max _ _ ≤ pre0.length := Nat.le_trans (Nat.le_max_left _ _) hRng
      obtain ⟨t0, ht0, rfl⟩ := iht hnpX.1 pre0 rfl hNoF
        (Nat.le_trans (Nat.le_max_left _ _) h12) hW0 hW1 hTy
      obtain ⟨v0, hv0, rfl⟩ := ihv hnpX.2.1 pre0 rfl hNoF
        (Nat.le_trans (Nat.le_max_right _ _) h12) hW0 hW1 hVal
      have hLift := vLCtxToVCtx_liftPre_ctxLift_h A Δ.entries pre0
      obtain ⟨u0, _, _, hBu0, hTy0⟩ :=
        ctx_strengthen_hasTypeB_sort_wf H bud env lps.length v hcl hvPos hM hSyn hW0 hW1 hLift
          hBu hTy
      have hVal0 : HasTypeB InBound bud env lps.length v (vLCtxToVCtx (pre0 ++ Δ.entries)) v0 t0 :=
        ctx_strengthen_same_type_isDefEqB_wf H bud env lps.length v hcl hvPos hM hSyn hW0 hW1 hLift
          hBu0 hTy0 hVal
      have hRngB : body.structLooseBVarRange ≤ ((none, .vlet t0 v0) :: pre0).length := by
        have h1 := Nat.le_trans (Nat.le_max_right _ _) hRng; simp only [List.length_cons]; omega
      have hNoFB : ∀ p ∈ ((none, .vlet t0 v0) :: pre0), p.1 = none := fun p hp =>
        (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hNoF p)
      obtain ⟨b0, hb0, rfl⟩ :=
        ihb hnpX.2.2 ((none, .vlet t0 v0) :: pre0) rfl hNoFB hRngB hW0 hW1 hTx
      exact ⟨b0, .letE ht0 hv0 hBu0 hTy0 hVal0 hb0, rfl⟩
    | @lit _ l =>
      intro _ _ _ _ _ _ _ _ _
      have hnat : ∀ n : Nat, (trNatLit n).ClosedN 0 := fun n => by
        induction n with | zero => trivial | succ _ ihn => exact ⟨trivial, ihn⟩
      have hclL : (trLit l).ClosedN 0 := by
        cases l with
        | natVal n => exact hnat n
        | strVal bs => exact (trStrLit_wf lps.length 0 bs).2
      exact ⟨trLit l, .lit, (VExpr.liftN_closed (VExpr.closedN_mono (Nat.zero_le _) hclL)).symm⟩
    | mdata _ ih =>
      intro hnpX pre0 _ hEq hNoF hRng hW0 hW1 hTx
      obtain ⟨e0, he0, rfl⟩ := ih hnpX pre0 hEq hNoF hRng hW0 hW1 hTx
      exact ⟨e0, .mdata he0, rfl⟩
    | proj _ _ _ => intro hnpX _ _ _ _ _ _ _ _; exact False.elim hnpX
  exact hMain htr hnp [] rfl (fun _ h => nomatch h) (by simp [lkExprLC] at hlc; omega)
    hWfB0 hWfB1 hTB

/-- **Full Finite-`InBound` `StrengthenLcUninhWfB` (`TrExprSB`) Discharge across ALL 10 Non-`.proj`
Constructors (INCLUDING `.letE`!)** from `GEnvModel` + `DefEqsSynInvB` (ZERO `hStr2` residual!). -/
theorem strengthenLcUninhWf_trExprSB_noProj_of_gEnvModel {InBound : Nat → Prop}
    (H : SemHierarchy InBound) {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {v : Nat → Nat}
    (hcl : env.Closed) (hvPosAll : ∀ i, 1 ≤ v i)
    (hM : ∀ U', ∃ M, GEnvModel H bud env U' v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    {lps : List LkName} {Δ : VLCtx} {A : VExpr} {e : LkExpr} {e' T : VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v (A :: Δ.toVCtx))
    (hnp : lkExprNoProj e) (hlc : lkExprLC e)
    (htr : TrExprSB InBound bud env lkenv lps v (Δ.pushLam none A) e e')
    (hT : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v (A :: Δ.toVCtx)
      e' T) :
    ∃ e0' T0, TrExprSB InBound bud env lkenv lps v Δ e e0' ∧
      TrExprS env lkenv lps Δ e e0' ∧
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e0' T0 ∧
      IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v (A :: Δ.toVCtx)
        e' (e0'.liftN 1 0) T := by
  obtain ⟨M, hMU⟩ := hM lps.length
  obtain ⟨e0', htr0, rfl⟩ := trExprSB_drop_pushLam_noProj_wf H hcl (fun i _ => hvPosAll i)
    hMU hSyn hwf hnp hlc htr hT
  obtain ⟨T0, hT0⟩ :=
    ctx_strengthen_castB_wf_of_gEnvModel H bud env lps.length v hcl (fun i _ => hvPosAll i)
      hMU hSyn hwf hT
  exact ⟨e0', T0, htr0, htr0.to_trExprS, hT0, hT⟩

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 vExpr_liftN_inj
#assert_std3 ctx_strengthen_13_isDefEq_inhabited
#assert_std3 ctx_strengthen_13_inhabited
#assert_std3 IsDefEqNoVar
#assert_std3 ctx_strengthen_13_noVar_pure
#assert_std3 ctx_strengthen_hasTypeB_sort_wf
#assert_std3 tyEqGen_strengthen_wf
#assert_std3 spineTyEq_strengthen_wf
#assert_std3 ctx_strengthen_isDefEqTopB_wf
#assert_std3 ctx_strengthen_hasTypeB_to_13_wf
#assert_std3 ctx_strengthen_hasTypeCastB_to_13_wf
#assert_std3 ctx_strengthen_hasTypeB_same_type_of_sort
#assert_std3 TrExprSB
#assert_std3 TrExprSB.to_trExprS
#assert_std3 trExprS_noLetProj_to_trExprSB
#assert_std3 trExprS_to_trExprSB_unbounded
#assert_std3 trExprSB_drop_pushLam_noProj_wf
#assert_std3 strengthenLcUninhWf_trExprSB_noProj_of_gEnvModel

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Base
