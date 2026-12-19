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
# Wave-E5 Inductive `DepthModel` (`DEnvModel`) Core, `Quot`, & `BadAcc` Obstruction
(`SingleFile/UnivMetaIndPreserveDepth`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) core inductive extension of
`UnivMetaCicDepth.DepthModel` inside ANY `H : SemHierarchy InBound` (see companion
`SingleFile/UnivMetaIndPreserveDepthInd` for K-target and 1-field non-recursive struct inductives):

1. **Telescope Helpers & `oc`-Generalized `DepthModel` Soundness (`IsDProjMinor`,
   `DOneCtorProjSem`, `dOneCtorProjSem_mono_M`, `dEval_sound_oc`,
   `pi_spine_bound_of_dEnvModel_oc`):**
   - Extends `dEval_sound` and `pi_spine_bound_of_dEnvModel` from `oc = False` to arbitrary `oc`
     satisfying semantic `DOneCtorProjSem H M oc` (depends ONLY on `M I` and `M I.mkRec`, so
     preserved automatically across all later environment extensions via `dOneCtorProjSem_mono_M`!).
2. **Inductive `DEnvModel` Preservation (`defn`/`opaque`, `quot`, `propEmpty`):**
   - `dEnvModel_addDefn_oc` (supports arbitrary `oc` via `dEval_sound_oc`),
   - **`dEnvModel_addQuot`**: 100% general `Quot`/`Quot.mk`/`Quot.lift`/`Quot.ind` extension for
     ANY `AddDeclCastB.quot` / `AddDeclCastB7.quot` in ANY `SemHierarchy InBound`,
   - **`dEnvModel_addInduct_propEmpty`**: 100% general 0-ctor `Prop` inductive (`False`, ...).
3. **Honest Zero-Hypothesis Obstruction (`obstruct_dEnvModel_badAcc_false`):**
   - Proves with **`0` hypotheses** that `inductive BadAcc : Prop | intro : BadAcc → BadAcc` is a
     genuinely valid `WFStd3CastB7` (`≤ std3`, `largeElim = true`) inductive, YET admits **NO**
     `DEnvModel H` in ANY `SemHierarchy InBound` (`dDepth T = dDepth T + 1 → False`), establishing
     the exact mathematical boundary of pointed `DepthModel`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepth

open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaIndPreserveDepth leaked arch imports: {arch.toList}"

private theorem params_map_eval_getD_dp {U : Nat} {us : List Nat} (hlen : us.length = U) :
    (VLevel.params U).map (VLevel.eval (fun i => us.getD i 0)) = us := by
  apply List.ext_getElem (by simp [VLevel.params, hlen])
  intro i _ hi2
  simp [VLevel.params, VLevel.eval, List.getD, List.getElem?_eq_getElem hi2]

private theorem map_eval_of_listEquiv_dp {v : Nat → Nat} {ls1 ls2 : List VLevel}
    (h : VLevel.ListEquiv ls1 ls2) : ls1.map (VLevel.eval v) = ls2.map (VLevel.eval v) := by
  induction h with
  | nil => rfl
  | cons heq _ ih => simp [List.map_cons, heq v, ih]

private theorem inBound_max_dp {InBound : Nat → Prop} (_H : SemHierarchy InBound)
    {a b : Nat} (ha : InBound a) (hb : InBound b) : InBound (max a b) := by
  by_cases h : a ≤ b
  · rwa [Nat.max_eq_right h]
  · rwa [Nat.max_eq_left (by omega)]

public section

section DepthPreserveSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound)

/-! ## 1. Telescope Helpers & `oc`-Generalized `DepthModel` Soundness (`dEval_sound_oc`) -/

/-- Left-associated `dApp` spine in `DepthModel`. -/
@[expose] noncomputable def dFoldApps (f : H.Val) (args : List H.Val) : H.Val :=
  args.foldl (dApp H) f

theorem dFoldApps_nil (f : H.Val) : dFoldApps H f [] = f := rfl

theorem dFoldApps_cons (f a : H.Val) (as : List H.Val) :
    dFoldApps H f (a :: as) = dFoldApps H (dApp H f a) as := rfl

theorem dFoldApps_append (f : H.Val) (as bs : List H.Val) :
    dFoldApps H f (as ++ bs) = dFoldApps H (dFoldApps H f as) bs := by
  simp [dFoldApps, List.foldl_append]

theorem dEval_apps (M : VName → List Nat → H.Val) (v : Nat → Nat) (ρ : List H.Val)
    (f : VExpr) (args : List VExpr) :
    dEval H M v ρ (VExpr.apps f args) =
      dFoldApps H (dEval H M v ρ f) (args.map (dEval H M v ρ)) := by
  induction args generalizing f with
  | nil => rfl
  | cons a rs ih => exact ih (.app f a)

/-- Curried `dLam` over a telescope `tele` in `DepthModel`. -/
@[expose] noncomputable def dCurriedLam (M : VName → List Nat → H.Val) (v : Nat → Nat)
    (ρ : List H.Val) : List VExpr → (List H.Val → H.Val) → H.Val
  | [], b => b ρ
  | A :: rest, b => dLam H (dEval H M v ρ A) fun x => dCurriedLam M v (x :: ρ) rest b

/-- Curried `dPi` over a telescope `tele` in `DepthModel`. -/
@[expose] noncomputable def dCurriedPi (M : VName → List Nat → H.Val) (v : Nat → Nat)
    (ρ : List H.Val) : List VExpr → (List H.Val → H.Val) → H.Val
  | [], ret => ret ρ
  | A :: rest, ret => dPi H (dEval H M v ρ A) fun x => dCurriedPi M v (x :: ρ) rest ret

/-- Membership of a list of arguments `xs` (outermost first) in a `DepthModel` telescope `tele`. -/
inductive DTeleMem (M : VName → List Nat → H.Val) (v : Nat → Nat) :
    List H.Val → List VExpr → List H.Val → Prop where
  | nil {ρ} : DTeleMem M v ρ [] []
  | cons {ρ A rest x xs} :
      H.mem x (effCar H (dEval H M v ρ A)) →
      DTeleMem M v (x :: ρ) rest xs →
      DTeleMem M v ρ (A :: rest) (x :: xs)

theorem DTeleMem.length_eq {M v ρ tele xs} (h : DTeleMem H M v ρ tele xs) :
    xs.length = tele.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem DTeleMem.append {M v ρ tele1 tele2 xs1 xs2}
    (h1 : DTeleMem H M v ρ tele1 xs1)
    (h2 : DTeleMem H M v (xs1.reverse ++ ρ) tele2 xs2) :
    DTeleMem H M v ρ (tele1 ++ tele2) (xs1 ++ xs2) := by
  induction h1 with
  | nil => simpa using h2
  | cons hx _ ih =>
    refine .cons hx (ih ?_)
    simpa [List.reverse_cons, List.append_assoc] using h2

theorem DTeleMem.split_append {M v ρ tele1 tele2 xs}
    (h : DTeleMem H M v ρ (tele1 ++ tele2) xs) :
    ∃ xs1 xs2, xs = xs1 ++ xs2 ∧ DTeleMem H M v ρ tele1 xs1 ∧
      DTeleMem H M v (xs1.reverse ++ ρ) tele2 xs2 := by
  induction tele1 generalizing ρ xs with
  | nil => exact ⟨[], xs, rfl, .nil, by simpa using h⟩
  | cons A rs ih =>
    cases h with
    | cons hx htl =>
      obtain ⟨xs1, xs2, rfl, h1, h2⟩ := ih htl
      exact ⟨_ :: xs1, xs2, rfl, .cons hx h1,
        by simpa [List.reverse_cons, List.append_assoc] using h2⟩

theorem dEval_lams (M : VName → List Nat → H.Val) (v : Nat → Nat) (ρ : List H.Val)
    (tele : List VExpr) (body : VExpr) :
    dEval H M v ρ (VExpr.lams tele body) =
      dCurriedLam H M v ρ tele (fun ρ' => dEval H M v ρ' body) := by
  induction tele generalizing ρ with
  | nil => rfl
  | cons A rs ih =>
    simp only [VExpr.lams, List.foldr_cons, dEval, dCurriedLam]
    exact dLam_congr H fun x _ => ih (x :: ρ)

theorem dEval_foralls (M : VName → List Nat → H.Val) (v : Nat → Nat) (ρ : List H.Val)
    (tele : List VExpr) (ret : VExpr) :
    dEval H M v ρ (VExpr.foralls tele ret) =
      dCurriedPi H M v ρ tele (fun ρ' => dEval H M v ρ' ret) := by
  induction tele generalizing ρ with
  | nil => rfl
  | cons A rs ih =>
    simp only [VExpr.foralls, List.foldr_cons, dEval, dCurriedPi]
    exact dPi_congr H fun x _ => ih (x :: ρ)

theorem dCurriedLam_congr {M : VName → List Nat → H.Val} {v : Nat → Nat}
    {ρ : List H.Val} {tele : List VExpr} {b1 b2 : List H.Val → H.Val}
    (h : ∀ xs, DTeleMem H M v ρ tele xs → b1 (xs.reverse ++ ρ) = b2 (xs.reverse ++ ρ)) :
    dCurriedLam H M v ρ tele b1 = dCurriedLam H M v ρ tele b2 := by
  induction tele generalizing ρ with
  | nil => simpa [dCurriedLam] using h [] .nil
  | cons A rs ih =>
    simp only [dCurriedLam]
    exact dLam_congr H fun x hx => ih fun xs hxs => by
      simpa [List.reverse_cons, List.append_assoc] using h (x :: xs) (.cons hx hxs)

theorem dCurriedLam_mem_dCurriedPi {M : VName → List Nat → H.Val} {v : Nat → Nat}
    {ρ : List H.Val} {tele : List VExpr} {b ret : List H.Val → H.Val}
    (h : ∀ xs, DTeleMem H M v ρ tele xs →
      H.mem (b (xs.reverse ++ ρ)) (effCar H (ret (xs.reverse ++ ρ)))) :
    H.mem (dCurriedLam H M v ρ tele b) (effCar H (dCurriedPi H M v ρ tele ret)) := by
  induction tele generalizing ρ with
  | nil => simpa [dCurriedLam, dCurriedPi] using h [] .nil
  | cons A rs ih =>
    simp only [dCurriedLam, dCurriedPi]
    exact dLam_mem_dPi H fun x hx => ih fun xs hxs => by
      simpa [List.reverse_cons, List.append_assoc] using h (x :: xs) (.cons hx hxs)

theorem dFoldApps_dCurriedLam {M : VName → List Nat → H.Val} {v : Nat → Nat}
    {ρ : List H.Val} {tele : List VExpr} {b : List H.Val → H.Val} {xs : List H.Val}
    (h : DTeleMem H M v ρ tele xs) :
    dFoldApps H (dCurriedLam H M v ρ tele b) xs = b (xs.reverse ++ ρ) := by
  induction h with
  | nil => rfl
  | cons hx _ ih =>
    simp only [dCurriedLam, dFoldApps_cons, dApp_dLam H hx]
    simpa [List.reverse_cons, List.append_assoc] using ih

theorem dFoldApps_mem_dCurriedPi {M : VName → List Nat → H.Val} {v : Nat → Nat}
    {ρ : List H.Val} {tele : List VExpr} {ret : List H.Val → H.Val} {f : H.Val}
    {xs : List H.Val}
    (hf : H.mem f (effCar H (dCurriedPi H M v ρ tele ret)))
    (hxs : DTeleMem H M v ρ tele xs) :
    H.mem (dFoldApps H f xs) (effCar H (ret (xs.reverse ++ ρ))) := by
  induction hxs generalizing f with
  | nil => simpa [dFoldApps, dCurriedPi] using hf
  | cons hx _ ih =>
    simp only [dCurriedPi] at hf
    simp only [dFoldApps_cons]
    simpa [List.reverse_cons, List.append_assoc] using ih (dApp_mem_dPi H hf hx)

theorem dEval_bvars (M : VName → List Nat → H.Val) (v : Nat → Nat) (ρ : List H.Val) :
    ∀ (n off : Nat), off + n ≤ ρ.length →
      (VExpr.bvars n off).map (dEval H M v ρ) = ((ρ.drop off).take n).reverse
  | 0, _, _ => rfl
  | m + 1, off, hle => by
    simp only [VExpr.bvars, List.map_cons, dEval]
    rw [dEval_bvars M v ρ m off (by omega)]
    have hlt : off + m < ρ.length := by omega
    have hget : ρ.getD (off + m) (dDefault H) = ρ[off + m]'hlt := by
      simp [List.getD, List.getElem?_eq_getElem hlt]
    rw [hget]
    have htake : (ρ.drop off).take (m + 1) =
        (ρ.drop off).take m ++ [ρ[off + m]'hlt] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp [List.getElem_drop]
    rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append]

theorem dCurriedPi_ext_M {M1 M2 : VName → List Nat → H.Val} {v : Nat → Nat}
    {tele : List VExpr} {ρ : List H.Val} {ret1 ret2 : List H.Val → H.Val}
    (hT : ∀ A ∈ tele, ∀ ρ', dEval H M1 v ρ' A = dEval H M2 v ρ' A)
    (hR : ∀ ρ', ret1 ρ' = ret2 ρ') :
    dCurriedPi H M1 v ρ tele ret1 = dCurriedPi H M2 v ρ tele ret2 := by
  induction tele generalizing ρ with
  | nil => exact hR ρ
  | cons A rs ih =>
    simp only [dCurriedPi, hT A List.mem_cons_self ρ]
    exact dPi_congr H fun x _ => ih (fun B hB => hT B (List.mem_cons_of_mem A hB))

theorem dCurriedLam_ext_M {M1 M2 : VName → List Nat → H.Val} {v : Nat → Nat}
    {tele : List VExpr} {ρ : List H.Val} {b1 b2 : List H.Val → H.Val}
    (hT : ∀ A ∈ tele, ∀ ρ', dEval H M1 v ρ' A = dEval H M2 v ρ' A)
    (hB : ∀ ρ', b1 ρ' = b2 ρ') :
    dCurriedLam H M1 v ρ tele b1 = dCurriedLam H M2 v ρ tele b2 := by
  induction tele generalizing ρ with
  | nil => exact hB ρ
  | cons A rs ih =>
    simp only [dCurriedLam, hT A List.mem_cons_self ρ]
    exact dLam_congr H fun x _ => ih (fun B hB' => hT B (List.mem_cons_of_mem A hB'))

theorem dProp0_mem_dU0 : H.mem (dProp H 0) (effCar H (dU H 0 H.inBound_zero)) := by
  rw [effCar_dU H 0 H.inBound_zero]
  change H.mem (dProp H 0) (dPropSet H)
  rw [mem_dPropSet_iff]; exact ⟨0, rfl⟩

/-- Environment-independent semantic characterization of a `proj_coherence` projection minor value
`VExpr.lams (ft ++ ih) (.bvar (ih.length + (nf - 1 - curIdx)))`. -/
@[expose] def IsDProjMinor (nf nrecs curIdx : Nat) (minVal : H.Val) : Prop :=
  ∃ (M0 : VName → List Nat → H.Val) (v : Nat → Nat) (ρ : List H.Val) (ft ih : List VExpr),
    ft.length = nf ∧ ih.length = nrecs ∧
    minVal = dEval H M0 v ρ (VExpr.lams (ft ++ ih) (.bvar (ih.length + (nf - 1 - curIdx))))

/-- Semantic projection-coherence contract in `DepthModel` for `oc`-enabled 1-ctor projections.
Depends ONLY on `M I` and `M I.mkRec`, so it is preserved automatically across every later
environment extension via `dOneCtorProjSem_mono_M`! -/
@[expose] def DOneCtorProjSem (M : VName → List Nat → H.Val)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) : Prop :=
  ∀ {I : VName} {np ni nf nrecs curIdx : Nat},
    oc I np ni nf nrecs curIdx →
    ∀ {us1 recUs1 recUs2 : List Nat}
      {ps1 ps2 idxs1 idxs2 : List H.Val}
      {mot1 mot2 min1 min2 eVal projTy1 projTy2 : H.Val},
      ps1.length = np → idxs1.length = ni →
      ps2.length = np → idxs2.length = ni →
      IsDProjMinor H nf nrecs curIdx min1 →
      IsDProjMinor H nf nrecs curIdx min2 →
      H.mem eVal (effCar H (dFoldApps H (M I us1) (ps1 ++ idxs1))) →
      (projTy1 = projTy2 ∨ (¬ effIsProp H projTy1 ∧ ¬ effIsProp H projTy2)) →
      let p1 := dFoldApps H (M I.mkRec recUs1) (ps1 ++ [mot1, min1] ++ idxs1 ++ [eVal])
      let p2 := dFoldApps H (M I.mkRec recUs2) (ps2 ++ [mot2, min2] ++ idxs2 ++ [eVal])
      H.mem p1 (effCar H projTy1) →
      H.mem p2 (effCar H projTy2) →
      p1 = p2

theorem dOneCtorProjSem_false (M : VName → List Nat → H.Val) :
    DOneCtorProjSem H M (fun _ _ _ _ _ _ => False) :=
  fun h => False.elim h

/-- Automatic preservation of `DOneCtorProjSem` whenever `M'` agrees with `M` on every `I` and
`I.mkRec` active in `oc`! -/
theorem dOneCtorProjSem_mono_M {M M' : VName → List Nat → H.Val}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (h1c : DOneCtorProjSem H M oc)
    (hag : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx →
      (∀ us, M' I us = M I us) ∧ (∀ us, M' I.mkRec us = M I.mkRec us)) :
    DOneCtorProjSem H M' oc := by
  intro I np ni nf nrecs curIdx hoc us1 recUs1 recUs2 ps1 ps2 idxs1 idxs2
    mot1 mot2 min1 min2 eVal projTy1 projTy2 hp1 hi1 hp2 hi2 hm1 hm2 he hpt p1 p2 hmp1 hmp2
  obtain ⟨hI, hR⟩ := hag hoc
  rw [hI] at he
  dsimp only [p1, p2] at hmp1 hmp2 ⊢
  rw [hR] at hmp1 hmp2; rw [hR, hR]
  exact h1c hoc hp1 hi1 hp2 hi2 hm1 hm2 he hpt hmp1 hmp2

/-- **`oc`-Generalized Soundness of `DepthModel` for ALL 19 Rules of `IsDefEqCastB`**
(`dEval_sound_oc`, including `proj_coherence_{prop,sort,eqTy}`!): zero `CtxWF`, zero
Church-Rosser! -/
theorem dEval_sound_oc {bud : VBudget} {env : Spec.VEnv} {M : VName → List Nat → H.Val}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hcl : env.Closed) (hM : DEnvModel H bud env M) (h1c : DOneCtorProjSem H M oc)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : IsDefEqCastB InBound bud env oc U v Γ e1 e2 A) :
    ∀ {ρ : List H.Val}, DCtxRel H M v Γ ρ →
      dEval H M v ρ e1 = dEval H M v ρ e2 ∧
      H.mem (dEval H M v ρ e1) (effCar H (dEval H M v ρ A)) := by
  induction h with
  | bvar hl => intro ρ hρ; exact ⟨rfl, dCtxRel_vLookup H hρ hl⟩
  | symm _ ih => intro ρ hρ; obtain ⟨he, hm⟩ := ih hρ; exact ⟨he.symm, he ▸ hm⟩
  | trans _ _ ih1 ih2 =>
    intro ρ hρ; obtain ⟨he1, hm1⟩ := ih1 hρ; obtain ⟨he2, _⟩ := ih2 hρ
    exact ⟨he1.trans he2, hm1⟩
  | @sortDF _ l1 l2 _ _ heq hBs =>
    intro ρ _
    have hB1 : InBound (l1.eval v) := H.inBound_down (Nat.le_succ _) hBs
    have hB2 : InBound (l2.eval v) := heq v ▸ hB1
    refine ⟨?_, ?_⟩
    · rw [dEval_sort_pos H M v ρ l1 hB1, dEval_sort_pos H M v ρ l2 hB2]; congr 1; exact heq v
    · rw [dEval_sort_pos H M v ρ l1 hB1, dEval_sort_pos H M v ρ (.succ l1) hBs]
      exact dU_mem_succ H (l1.eval v) hB1 hBs
  | @constDF _ c ci ls1 ls2 hc hl1 _ _ _ heq hok =>
    intro ρ _
    have hmap := map_eval_of_listEquiv_dp (v := v) heq
    have hwf := hcl.1 c ci hc
    have hty : dEval H M v ρ (ci.type.instL ls1) =
        dEval H M (fun i => (ls1.map (VLevel.eval v)).getD i 0) [] ci.type := by
      rw [dEval_closed0 H M v (VExpr.closedN_instL hwf.2) ρ, dEval_instL]
    refine ⟨by simp only [dEval, hmap], ?_⟩
    rw [hty]; exact hM.consts_ok c ci (ls1.map (VLevel.eval v)) hc (by simp [hl1]) hok
  | @appDF _ _ _ a1 _ _ B _ _ ihf iha =>
    intro ρ hρ
    obtain ⟨hef, hmf⟩ := ihf hρ; obtain ⟨hea, hma⟩ := iha hρ
    have hinst := dEval_inst H M v B a1 [] ρ; simp only [List.nil_append, List.length_nil] at hinst
    refine ⟨by simp only [dEval, hef, hea], ?_⟩
    simp only [dEval] at hmf ⊢; rw [hinst]; exact dApp_mem_dPi H hmf hma
  | lamDF _ _ _ ihA ihb =>
    intro ρ hρ; obtain ⟨heA, _⟩ := ihA hρ
    exact ⟨by simp only [dEval, heA]; exact dLam_congr H fun x hx => (ihb (.cons hρ (heA ▸ hx))).1,
      by simp only [dEval]; exact dLam_mem_dPi H fun x hx => (ihb (.cons hρ hx)).2⟩
  | @forallEDF _ _ _ _ _ u w hBu hBw _ _ ihA ihB =>
    intro ρ hρ; obtain ⟨heA, hmA⟩ := ihA hρ
    have hBim : InBound ((VLevel.imax u w).eval v) := by
      simp only [VLevel.eval]; split
      · exact H.inBound_zero
      · exact inBound_max_dp H hBu hBw
    refine ⟨by simp only [dEval, heA]; exact dPi_congr H fun x hx => (ihB (.cons hρ (heA ▸ hx))).1,
      ?_⟩
    simp only [dEval, dSort_pos H hBu] at hmA
    simp only [dEval, dSort_pos H hBim]
    exact dPi_mem_dU_imax H hBu hBw hmA (fun x hx => by
      have h1 := (ihB (.cons hρ hx)).2; simp only [dEval, dSort_pos H hBw] at h1; exact h1) hBim
  | defeq _ _ _ ihAB ihe =>
    intro ρ hρ; obtain ⟨heAB, _⟩ := ihAB hρ; obtain ⟨hee, hme⟩ := ihe hρ
    exact ⟨hee, heAB ▸ hme⟩
  | @beta _ A b a B _ _ _ _ _ _ ihb iha =>
    intro ρ hρ; obtain ⟨_, hma⟩ := iha hρ
    have hb1 := dEval_inst H M v b a [] ρ
    have hB1 := dEval_inst H M v B a [] ρ
    simp only [List.nil_append, List.length_nil] at hb1 hB1
    exact ⟨by simp only [dEval]; rw [dApp_dLam H hma, hb1],
      by simp only [dEval]; rw [dApp_dLam H hma, hB1]; exact (ihb (.cons hρ hma)).2⟩
  | @eta _ f A B _ _ _ _ ihf _ =>
    intro ρ hρ; obtain ⟨_, hmf⟩ := ihf hρ
    have heta : ∀ x, dEval H M v (x :: ρ) (.app (f.liftN 1 0) (.bvar 0)) =
        dApp H (dEval H M v ρ f) x := fun x => by
      simp only [dEval, List.getD_cons_zero]
      have hL := dEval_liftN H M v f [] [x] ρ
      simp only [List.nil_append, List.length_nil, List.length_singleton,
        List.singleton_append] at hL
      rw [hL]
    have hEq : dEval H M v ρ (.lam A (.app (f.liftN 1 0) (.bvar 0))) = dEval H M v ρ f := by
      change dLam H (dEval H M v ρ A)
          (fun x => dEval H M v (x :: ρ) (.app (f.liftN 1 0) (.bvar 0))) = dEval H M v ρ f
      rw [dLam_congr H fun x _ => heta x]; exact dLam_dApp_eta H hmf
    exact ⟨hEq, hEq ▸ hmf⟩
  | proofIrrel _ _ _ ihp ih1 ih2 =>
    intro ρ hρ
    obtain ⟨_, hmp⟩ := ihp hρ; obtain ⟨_, hm1⟩ := ih1 hρ; obtain ⟨_, hm2⟩ := ih2 hρ
    rw [dEval_sort_pos H M v ρ .zero H.inBound_zero] at hmp
    dsimp only [VLevel.eval] at hmp; rw [effCar_dU H 0 H.inBound_zero] at hmp
    obtain ⟨d, hd⟩ := (mem_dPropSet_iff H).mp hmp
    have hc := (effCar_of_effIsProp H ⟨hd ▸ isDType_dProp H d,
      hd ▸ (dIsProp_dType H true d _ _).mpr rfl⟩).1
    rw [hc, H.mem_singleton] at hm1 hm2
    exact ⟨hm1.trans hm2.symm, by rw [hc, H.mem_singleton]; exact hm1⟩
  | @extra _ df ls hdf hlen _ hok =>
    intro ρ _
    have hwf := hcl.2 df hdf
    have hconv : ∀ (e : VExpr), e.ClosedN 0 → dEval H M v ρ (e.instL ls) =
        dEval H M (fun i => (ls.map (VLevel.eval v)).getD i 0) [] e := fun e hc => by
      rw [dEval_closed0 H M v (VExpr.closedN_instL hc) ρ, dEval_instL]
    rw [hconv df.lhs hwf.1.2, hconv df.rhs hwf.2.1.2, hconv df.type hwf.2.2.2]
    exact hM.defeqs_ok df (ls.map (VLevel.eval v)) hdf (by simp [hlen]) hok
  | defeq_cast _ _ ih1 ih2 => intro ρ hρ; exact ⟨(ih1 hρ).1, (ih2 hρ).2⟩
  | @ctx_conv pre Γ0 A1 A2 _ _ _ _ _ _ _ ihA ihe =>
    intro ρ hρ
    have hsplit : ∀ (ps : List VExpr) (ρp : List H.Val),
        DCtxRel H M v (ps ++ A2 :: Γ0) ρp → DCtxRel H M v (ps ++ A1 :: Γ0) ρp := by
      intro ps; induction ps with
      | nil => intro ρp hr; cases hr with | cons htl hx => exact .cons htl ((ihA htl).1 ▸ hx)
      | cons B _ ihp => intro ρp hr; cases hr with | cons htl hx => exact .cons (ihp _ htl) hx
    exact ihe (hsplit pre ρ hρ)
  | lam_congr_dom _ _ _ ihA ihL =>
    intro ρ hρ; obtain ⟨heA, _⟩ := ihA hρ; obtain ⟨_, hmL⟩ := ihL hρ
    exact ⟨by simp only [dEval, heA], hmL⟩
  | proj_coherence_prop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihp1 ihp2 ih1 ih2 =>
    intro ρ hρ
    obtain ⟨_, hmp1⟩ := ihp1 hρ; obtain ⟨_, hmp2⟩ := ihp2 hρ
    obtain ⟨_, hm1⟩ := ih1 hρ; obtain ⟨_, hm2⟩ := ih2 hρ
    rw [dEval_sort_pos H M v ρ .zero H.inBound_zero] at hmp1 hmp2
    dsimp only [VLevel.eval] at hmp1 hmp2; rw [effCar_dU H 0 H.inBound_zero] at hmp1 hmp2
    obtain ⟨d1, hd1⟩ := (mem_dPropSet_iff H).mp hmp1
    obtain ⟨d2, hd2⟩ := (mem_dPropSet_iff H).mp hmp2
    have hc1 := (effCar_of_effIsProp H ⟨hd1 ▸ isDType_dProp H d1,
      hd1 ▸ (dIsProp_dType H true d1 _ _).mpr rfl⟩).1
    have hc2 := (effCar_of_effIsProp H ⟨hd2 ▸ isDType_dProp H d2,
      hd2 ▸ (dIsProp_dType H true d2 _ _).mpr rfl⟩).1
    rw [hc1, H.mem_singleton] at hm1; rw [hc2, H.mem_singleton] at hm2
    exact ⟨hm1.trans hm2.symm, by rw [hc1, H.mem_singleton]; exact hm1⟩
  | proj_coherence_sort hoc _ _ _ _ _ _ _ _ hp1 hi1 hp2 hi2 hf1 hr1 hf2 hr2 hm1 hm2 _ _ _ _ _ _
      _ _ _ _ _ ihe ihTy _ _ _ _ ihp1 ihp2 =>
    intro ρ hρ
    obtain ⟨hee, hme⟩ := ihe hρ; obtain ⟨heTy, _⟩ := ihTy hρ
    obtain ⟨_, hmp1⟩ := ihp1 hρ; obtain ⟨_, hmp2⟩ := ihp2 hρ
    rw [heTy, dEval_apps, List.map_append] at hme
    simp only [dEval] at hme
    have hp1' := hmp1; have hp2' := hmp2
    rw [dEval_apps, List.map_append, List.map_append, List.map_append, List.map_cons,
      List.map_cons, List.map_nil, List.map_singleton] at hp1' hp2'
    simp only [dEval] at hp1' hp2'
    rw [← hee] at hp2'
    have hNotPropSort : ∀ k : Nat, ¬ effIsProp H (dSort H k) := fun k ⟨_, hp⟩ => by
      unfold dSort at hp; split at hp
      · cases k with
        | zero => exact Bool.noConfusion ((dIsProp_dType H false 0 _ _).mp hp)
        | succ _ => exact Bool.noConfusion ((dIsProp_dType H false 0 _ _).mp hp)
      · exact Bool.noConfusion ((dIsProp_dType H false 0 _ _).mp hp)
    have hEq := h1c hoc (by simp [hp1]) (by simp [hi1]) (by simp [hp2]) (by simp [hi2])
      ⟨M, v, ρ, _, _, hf1, hr1, congrArg (dEval H M v ρ) hm1⟩
      ⟨M, v, ρ, _, _, hf2, hr2, congrArg (dEval H M v ρ) hm2⟩ hme
      (Or.inr ⟨hNotPropSort _, hNotPropSort _⟩) hp1' hp2'
    refine ⟨?_, hmp1⟩
    rw [dEval_apps, dEval_apps, List.map_append, List.map_append, List.map_append,
      List.map_append, List.map_append, List.map_append, List.map_cons, List.map_cons,
      List.map_cons, List.map_cons, List.map_nil, List.map_singleton, List.map_singleton]
    simp only [dEval, ← hee]; exact hEq
  | proj_coherence_eqTy hoc _ _ _ _ _ _ _ _ hp1 hi1 hp2 hi2 hf1 hr1 hf2 hr2 hm1 hm2 _ _ _ _ _ _
      _ _ _ _ _ ihe ihTy ihPTy _ _ _ _ ihp1 ihp2 =>
    intro ρ hρ
    obtain ⟨hee, hme⟩ := ihe hρ; obtain ⟨heTy, _⟩ := ihTy hρ; obtain ⟨hePTy, _⟩ := ihPTy hρ
    obtain ⟨_, hmp1⟩ := ihp1 hρ; obtain ⟨_, hmp2⟩ := ihp2 hρ
    rw [heTy, dEval_apps, List.map_append] at hme
    simp only [dEval] at hme
    have hp1' := hmp1; have hp2' := hmp2
    rw [dEval_apps, List.map_append, List.map_append, List.map_append, List.map_cons,
      List.map_cons, List.map_nil, List.map_singleton] at hp1' hp2'
    simp only [dEval] at hp1' hp2'
    rw [← hee] at hp2'
    have hEq := h1c hoc (by simp [hp1]) (by simp [hi1]) (by simp [hp2]) (by simp [hi2])
      ⟨M, v, ρ, _, _, hf1, hr1, congrArg (dEval H M v ρ) hm1⟩
      ⟨M, v, ρ, _, _, hf2, hr2, congrArg (dEval H M v ρ) hm2⟩ hme
      (Or.inl hePTy) hp1' hp2'
    refine ⟨?_, hmp1⟩
    rw [dEval_apps, dEval_apps, List.map_append, List.map_append, List.map_append,
      List.map_append, List.map_append, List.map_append, List.map_cons, List.map_cons,
      List.map_cons, List.map_cons, List.map_nil, List.map_singleton, List.map_singleton]
    simp only [dEval, ← hee]; exact hEq

/-- **`oc`-Generalized `pi_spine_bound` via `DepthModel`** (works EVEN when `oc ≠ False`, e.g., on
`bs_kissat` with `String` and `ByteArray`!): zero Church-Rosser, zero `CtxWF`! -/
theorem pi_spine_bound_of_dEnvModel_oc {bud : VBudget} {env : Spec.VEnv}
    {M : VName → List Nat → H.Val} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hcl : env.Closed) (hM : DEnvModel H bud env M) (h1c : DOneCtorProjSem H M oc)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {T : VExpr} :
    ∃ d : Nat, PiSpineBoundCastB InBound bud env oc U v d Γ T := by
  have haux : ∀ (d : Nat) (Γ0 : List VExpr) (T0 : VExpr) (ρ0 : List H.Val),
      DCtxRel H M v Γ0 ρ0 → dDepth H (dEval H M v ρ0 T0) = d →
      PiSpineBoundCastB InBound bud env oc U v d Γ0 T0 := by
    intro d; induction d with
    | zero =>
      intro Γ0 T0 ρ0 hρ0 hd0 A B w h
      have hEq := (dEval_sound_oc H hcl hM h1c h hρ0).1
      have hD := congrArg (dDepth H) hEq
      rw [hd0] at hD; simp only [dEval, dDepth_dPi] at hD
      exact Nat.succ_ne_zero _ hD.symm
    | succ k ih =>
      intro Γ0 T0 ρ0 hρ0 hdk A B w h1 nxt w' h2
      have hEq1 := (dEval_sound_oc H hcl hM h1c h1 hρ0).1
      have hD := congrArg (dDepth H) hEq1
      rw [hdk] at hD; simp only [dEval, dDepth_dPi] at hD
      have hmin : dMinDepth H (dEval H M v ρ0 A) (fun x => dEval H M v (x :: ρ0) B) = k :=
        Nat.succ.inj hD.symm
      obtain ⟨x0, hx0, hdx0⟩ :=
        dMinDepth_spec H (dEval H M v ρ0 A) (fun x => dEval H M v (x :: ρ0) B)
      have hρ1 : DCtxRel H M v (A :: Γ0) (x0 :: ρ0) := .cons hρ0 hx0
      have hEq2 := (dEval_sound_oc H hcl hM h1c h2 hρ1).1
      exact ih (A :: Γ0) nxt (x0 :: ρ0) hρ1 (by rw [← hEq2, hdx0, hmin])
  obtain ⟨ρ, hρ⟩ := dCtxRel_exists H M v Γ
  exact ⟨dDepth H (dEval H M v ρ T), haux _ Γ T ρ hρ rfl⟩

/-! ## 2. Inductive `DEnvModel` Preservation (`defn`, `opaque`, `quot`, `propEmpty`) -/

/-- `DEnvModel` preservation across `defn` (and `opaque`), even with `oc ≠ False`! -/
theorem dEnvModel_addDefn_oc {bud bud' : VBudget} {env : Spec.VEnv}
    {M : VName → List Nat → H.Val} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {nm : VName} {uvars : Nat} {ty val : VExpr}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env)
    (hM : DEnvModel H bud env M) (h1c : DOneCtorProjSem H M oc)
    (hfresh : env.constants nm = none)
    (htyU : ty.hasConst (fun n => (env.constants n).isNone) = false)
    (hvalU : val.hasConst (fun n => (env.constants n).isNone) = false)
    (hbudC : ∀ c us, c ≠ nm → bud'.okConst c us → bud.okConst c us)
    (hbudD : ∀ df us, df ≠ ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩ →
      bud'.okDefEq df us → bud.okDefEq df us)
    (hvalTy : ∀ us, us.length = uvars →
      (bud'.okConst nm us ∨ bud'.okDefEq ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩ us) →
      HasTypeCastB InBound bud env oc uvars (fun i => us.getD i 0) [] val ty) :
    DEnvModel H bud'
      ((env.addConstRaw nm ⟨uvars, ty⟩).addDefEq
        ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩)
      (fun c us => if c = nm then dEval H M (fun i => us.getD i 0) [] val else M c us) := by
  let M' := fun c us => if c = nm then dEval H M (fun i => us.getD i 0) [] val else M c us
  have hag : ∀ c us, (env.constants c).isNone = false → M' c us = M c us := fun c us hc => by
    have hne : c ≠ nm := fun h => by rw [h, hfresh] at hc; cases hc
    simp [M', hne]
  refine ⟨fun c ci0 us hc hl hok => ?_, fun df us hd hl hok => ?_⟩
  · by_cases hEq : c = nm
    · subst hEq; simp only [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, ↓reduceIte,
        Option.some.injEq] at hc; subst hc
      change H.mem (M' c us) (effCar H (dEval H M' (fun i => us.getD i 0) [] ty))
      rw [dEval_hasConst_false H htyU hag]; simp only [M', ↓reduceIte]
      exact (dEval_sound_oc H hcl hM h1c (hvalTy us hl (Or.inl hok)) .nil).2
    · simp only [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hEq, ↓reduceIte] at hc
      change H.mem (M' c us) (effCar H (dEval H M' (fun i => us.getD i 0) [] ci0.type))
      rw [dEval_hasConst_false H (huses.1 c ci0 hc) hag]; simp only [M', hEq, ↓reduceIte]
      exact hM.consts_ok c ci0 us hc hl (hbudC c us hEq hok)
  · rcases hd with hdOld | rfl
    · have hne : df ≠ ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩ := fun heq => by
        subst heq; have h1 := (huses.2 _ hdOld).1; simp [VExpr.hasConst, hfresh] at h1
      have hu := huses.2 df hdOld
      dsimp only; rw [dEval_hasConst_false H hu.1 hag, dEval_hasConst_false H hu.2.1 hag,
        dEval_hasConst_false H hu.2.2 hag]
      exact hM.defeqs_ok df us hdOld hl (hbudD df us hne hok)
    · dsimp only
      rw [dEval_hasConst_false H hvalU hag, dEval_hasConst_false H htyU hag]
      have hL : dEval H M' (fun i => us.getD i 0) [] (.const nm (VLevel.params uvars)) =
          dEval H M (fun i => us.getD i 0) [] val := by
        simp only [dEval, params_map_eval_getD_dp hl, M', ↓reduceIte]
      rw [hL]
      exact ⟨rfl, (dEval_sound_oc H hcl hM h1c (hvalTy us hl (Or.inr hok)) .nil).2⟩

/-- **100% General `DEnvModel` Preservation Across `AddDeclCastB.quot` (`dEnvModel_addQuot`):**
Models `Quot.{u} α r` as the tagged copy `{(0, x) | x ∈ effCar α}` (always non-empty and
`H.empty ∉ car`, living in `H.U (max 1 u)`!), `Quot.mk.{u} α r a := (0, a)`,
`Quot.lift.{u, w} α r β f h q := dApp f (H.snd q)`, `Quot.ind.{u} α r β h q := dApp h (H.snd q)`!
Satisfies BOTH `vQuotLiftDefEq` and `vQuotIndDefEq` literally in ANY `SemHierarchy InBound`! -/
theorem dEnvModel_addQuot {bud bud' : VBudget} {env : Spec.VEnv}
    {M : VName → List Nat → H.Val}
    (huses : EnvUsesOnlyDeclared env) (hM : DEnvModel H bud env M)
    (hp : QuotPrecond env)
    (hbudC : ∀ c us, c ≠ vNameQuot → c ≠ vNameQuotMk → c ≠ vNameQuotLift → c ≠ vNameQuotInd →
      bud'.okConst c us → bud.okConst c us)
    (hbudD : ∀ df us, df ≠ vQuotLiftDefEq → df ≠ vQuotIndDefEq →
      bud'.okDefEq df us → bud.okDefEq df us)
    (hbudQ : ∀ u, bud'.okConst vNameQuot [u] ∨ bud'.okConst vNameQuotMk [u] ∨
      bud'.okConst vNameQuotInd [u] ∨ bud'.okDefEq vQuotIndDefEq [u] → InBound u)
    (_hbudL : ∀ u w, bud'.okConst vNameQuotLift [u, w] ∨ bud'.okDefEq vQuotLiftDefEq [u, w] →
      InBound u ∧ InBound w) :
    ∃ M', DEnvModel H bud' env.addQuot M' ∧
      (∀ c us, (env.constants c).isNone = false → M' c us = M c us) := by
  let qTag (x : H.Val) : H.Val := H.pair (H.natVal 0) x
  let qCar (α : H.Val) : H.Val := H.image qTag (effCar H α)
  let qTy (α : H.Val) : H.Val := dType H false 0 (qCar α) (qTag (effPt H α))
  have hdtQ : ∀ α, IsDType H (qTy α) := fun α =>
    ⟨false, 0, qCar α, qTag (effPt H α), rfl,
     H.mem_image.mpr ⟨effPt H α, effPt_mem H α, rfl⟩,
     fun h => Bool.noConfusion h,
     fun _ hm => let ⟨_, _, hEq⟩ := H.mem_image.mp hm; H.pair_ne_empty _ _ hEq⟩
  have hEffQ : ∀ α, effCar H (qTy α) = qCar α := fun α => effCar_dType H (hdtQ α)
  have hqTyMem : ∀ (u : Nat) (hu : InBound u) (α : H.Val),
      H.mem α (effCar H (dU H u hu)) →
      H.mem (qTy α) (effCar H (dU H (max 1 u) (inBound_max_dp H H.inBound_one hu))) := by
    intro u hu α hα
    have hge1 : 1 ≤ max 1 u := Nat.le_max_left 1 u
    have hB1u : InBound (max 1 u) := inBound_max_dp H H.inBound_one hu
    have hG := H.groth_U (max 1 u) hge1 hB1u
    have hCarU : H.mem (effCar H α) (H.U (max 1 u) hge1 hB1u) := by
      cases u with
      | zero =>
        rw [effCar_dU H 0 hu] at hα
        obtain ⟨d, rfl⟩ := (mem_dPropSet_iff H).mp hα
        rw [effCar_dProp H d]; exact hG.singleton_mem hG.2.1
      | succ m =>
        rw [effCar_dU H (m + 1) hu] at hα
        obtain ⟨_, hdt, _, hcar⟩ := H.mem_sep.mp hα
        have hEq : max 1 (m + 1) = m + 1 := Nat.max_eq_right (Nat.succ_pos m)
        have hEff : effCar H α = dCar H α := by unfold effCar; rw [ite_eq_left hdt]
        rw [hEff]; simpa only [hEq] using hcar
    have hQCarU : H.mem (qCar α) (H.U (max 1 u) hge1 hB1u) :=
      hG.2.2.2.2.2.2 _ _ hCarU fun x hx => hG.pair_mem (hG.natVal_mem 0) (hG.1 x _ hx hCarU)
    have hPtU : H.mem (qTag (effPt H α)) (H.U (max 1 u) hge1 hB1u) :=
      hG.pair_mem (hG.natVal_mem 0) (hG.1 _ _ (effPt_mem H α) hCarU)
    have hTyU : H.mem (qTy α) (H.U (max 1 u) hge1 hB1u) :=
      hG.pair_mem (hG.pair_mem (hG.natVal_mem 0) (hG.natVal_mem 0)) (hG.pair_mem hQCarU hPtU)
    rw [effCar_dU H (max 1 u) hB1u, dUCar_of_pos H hge1 hB1u]
    exact H.mem_sep.mpr ⟨hTyU, hdtQ α,
      fun h => Bool.noConfusion ((dIsProp_dType H false 0 _ _).mp h),
      by dsimp only [qTy]; rw [dCar_dType]; exact hQCarU⟩
  let qVal (u : Nat) : H.Val :=
    dLam H (dSort H u) fun α =>
      dLam H (dPi H α fun _ => dPi H α fun _ => dU H 0 H.inBound_zero) fun _ => qTy α
  let qMkVal (u : Nat) : H.Val :=
    dLam H (dSort H u) fun α =>
      dLam H (dPi H α fun _ => dPi H α fun _ => dU H 0 H.inBound_zero) fun _ =>
        dLam H α fun a => qTag a
  let qLiftVal (u w : Nat) : H.Val :=
    dLam H (dSort H u) fun α =>
      dLam H (dPi H α fun _ => dPi H α fun _ => dU H 0 H.inBound_zero) fun r =>
        dLam H (dSort H w) fun β =>
          dLam H (dPi H α fun _ => β) fun f =>
            dLam H (dPi H α fun a => dPi H α fun b =>
              dPi H (dApp H (dApp H r a) b) fun _ =>
                dApp H (dApp H (dApp H (M vNameEq [w]) β) (dApp H f a)) (dApp H f b)) fun _ =>
              dLam H (qTy α) fun q => dApp H f (H.snd q)
  let qIndVal (u : Nat) : H.Val :=
    dLam H (dSort H u) fun α =>
      dLam H (dPi H α fun _ => dPi H α fun _ => dU H 0 H.inBound_zero) fun _ =>
        dLam H (dPi H (qTy α) fun _ => dU H 0 H.inBound_zero) fun β =>
          dLam H (dPi H α fun a => dApp H β (qTag a)) fun h =>
            dLam H (qTy α) fun q => dApp H h (H.snd q)
  let M' : VName → List Nat → H.Val := fun c us =>
    if c = vNameQuot then qVal (us.getD 0 0)
    else if c = vNameQuotMk then qMkVal (us.getD 0 0)
    else if c = vNameQuotLift then qLiftVal (us.getD 0 0) (us.getD 1 0)
    else if c = vNameQuotInd then qIndVal (us.getD 0 0)
    else M c us
  have hneQ1 : vNameQuot ≠ vNameQuotMk := VName.mkStr1_ne_mkStr2 "Quot" "Quot" "mk"
  have hneQ2 : vNameQuot ≠ vNameQuotLift := VName.mkStr1_ne_mkStr2 "Quot" "Quot" "lift"
  have hneQ3 : vNameQuot ≠ vNameQuotInd := VName.mkStr1_ne_mkStr2 "Quot" "Quot" "ind"
  have hneM1 : vNameQuotMk ≠ vNameQuotLift := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneM2 : vNameQuotMk ≠ vNameQuotInd := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneL1 : vNameQuotLift ≠ vNameQuotInd := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneEq1 : vNameEq ≠ vNameQuot := VName.mkStr1_ne_of_ne (by decide)
  have hneEq2 : vNameEq ≠ vNameQuotMk := VName.mkStr1_ne_mkStr2 "Eq" "Quot" "mk"
  have hneEq3 : vNameEq ≠ vNameQuotLift := VName.mkStr1_ne_mkStr2 "Eq" "Quot" "lift"
  have hneEq4 : vNameEq ≠ vNameQuotInd := VName.mkStr1_ne_mkStr2 "Eq" "Quot" "ind"
  have hag : ∀ c us, (env.constants c).isNone = false → M' c us = M c us := fun c us hc => by
    have h1 : c ≠ vNameQuot := fun h => by rw [h, hp.2.2.1] at hc; cases hc
    have h2 : c ≠ vNameQuotMk := fun h => by rw [h, hp.2.2.2.1] at hc; cases hc
    have h3 : c ≠ vNameQuotLift := fun h => by rw [h, hp.2.2.2.2.1] at hc; cases hc
    have h4 : c ≠ vNameQuotInd := fun h => by rw [h, hp.2.2.2.2.2] at hc; cases hc
    simp [M', h1, h2, h3, h4]
  have hMQ : ∀ us, M' vNameQuot us = qVal (us.getD 0 0) := fun _ => by simp [M']
  have hMMk : ∀ us, M' vNameQuotMk us = qMkVal (us.getD 0 0) := fun _ => by simp [M', hneQ1.symm]
  have hML : ∀ us, M' vNameQuotLift us = qLiftVal (us.getD 0 0) (us.getD 1 0) := fun _ => by
    simp [M', hneQ2.symm, hneM1.symm]
  have hMI : ∀ us, M' vNameQuotInd us = qIndVal (us.getD 0 0) := fun _ => by
    simp [M', hneQ3.symm, hneM2.symm, hneL1.symm]
  have hMEq : ∀ us, M' vNameEq us = M vNameEq us := fun _ => by
    simp [M', hneEq1, hneEq2, hneEq3, hneEq4]
  have hQApp : ∀ u α r, H.mem α (effCar H (dSort H u)) →
      H.mem r (effCar H (dPi H α fun _ => dPi H α fun _ => dU H 0 H.inBound_zero)) →
      dApp H (dApp H (qVal u) α) r = qTy α := fun u α r hα hr => by
    dsimp only [qVal]; rw [dApp_dLam H hα, dApp_dLam H hr]
  have hMkApp : ∀ u α r a, H.mem α (effCar H (dSort H u)) →
      H.mem r (effCar H (dPi H α fun _ => dPi H α fun _ => dU H 0 H.inBound_zero)) →
      H.mem a (effCar H α) →
      dApp H (dApp H (dApp H (qMkVal u) α) r) a = qTag a := fun u α r a hα hr ha => by
    dsimp only [qMkVal]; rw [dApp_dLam H hα, dApp_dLam H hr, dApp_dLam H ha]
  have hLiftApp : ∀ u w α r β f hs q, H.mem α (effCar H (dSort H u)) →
      H.mem r (effCar H (dPi H α fun _ => dPi H α fun _ => dU H 0 H.inBound_zero)) →
      H.mem β (effCar H (dSort H w)) → H.mem f (effCar H (dPi H α fun _ => β)) →
      H.mem hs (effCar H (dPi H α fun a => dPi H α fun b =>
        dPi H (dApp H (dApp H r a) b) fun _ =>
          dApp H (dApp H (dApp H (M vNameEq [w]) β) (dApp H f a)) (dApp H f b))) →
      H.mem q (effCar H (qTy α)) →
      dApp H (dApp H (dApp H (dApp H (dApp H (dApp H (qLiftVal u w) α) r) β) f) hs) q =
        dApp H f (H.snd q) := fun u w α r β f hs q hα hr hβ hf hhs hq => by
    dsimp only [qLiftVal]
    rw [dApp_dLam H hα, dApp_dLam H hr, dApp_dLam H hβ, dApp_dLam H hf, dApp_dLam H hhs,
      dApp_dLam H hq]
  have hIndApp : ∀ u α r β hh q, H.mem α (effCar H (dSort H u)) →
      H.mem r (effCar H (dPi H α fun _ => dPi H α fun _ => dU H 0 H.inBound_zero)) →
      H.mem β (effCar H (dPi H (qTy α) fun _ => dU H 0 H.inBound_zero)) →
      H.mem hh (effCar H (dPi H α fun a => dApp H β (qTag a))) →
      H.mem q (effCar H (qTy α)) →
      dApp H (dApp H (dApp H (dApp H (dApp H (qIndVal u) α) r) β) hh) q =
        dApp H hh (H.snd q) := fun u α r β hh q hα hr hβ hhh hq => by
    dsimp only [qIndVal]
    rw [dApp_dLam H hα, dApp_dLam H hr, dApp_dLam H hβ, dApp_dLam H hhh, dApp_dLam H hq]
  have hS0 : dSort H 0 = dU H 0 H.inBound_zero := dSort_pos H H.inBound_zero
  refine ⟨M', ⟨fun c ci us hc hl hok => ?_, fun df us hd hl hok => ?_⟩, hag⟩
  · unfold Spec.VEnv.addQuot Spec.VEnv.addDefEqList Spec.VEnv.addConstRaw at hc
    by_cases hI : c = vNameQuotInd
    · subst hI; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
      cases us with | nil => cases hl | cons u r =>
      have hr0 := List.eq_nil_of_length_eq_zero (Nat.succ.inj hl); subst hr0
      rw [hMI]; dsimp only [List.getD_cons_zero]
      simp only [vQuotIndType, vQuotRelTy, VExpr.apps, List.foldl_cons, List.foldl_nil,
        dEval, VLevel.eval, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
        hS0, hMQ, hMMk]
      refine dLam_mem_dPi H fun α hα => dLam_mem_dPi H fun r hr => ?_
      rw [hQApp u α r hα hr]
      refine dLam_mem_dPi H fun β hβ => ?_
      have hEqPi : (dPi H α fun x => dApp H β (dApp H (dApp H (dApp H (qMkVal u) α) r) x)) =
          (dPi H α fun x => dApp H β (qTag x)) :=
        dPi_congr H fun x hx => by rw [hMkApp u α r x hα hr hx]
      rw [hEqPi]
      refine dLam_mem_dPi H fun hh hhh => dLam_mem_dPi H fun q hq => ?_
      have hq' := hq; rw [hEffQ] at hq'
      obtain ⟨a, ha, rfl⟩ := H.mem_image.mp hq'
      simpa only [qTag, H.snd_pair] using dApp_mem_dPi H hhh ha
    · simp only [hI, ↓reduceIte] at hc
      by_cases hL : c = vNameQuotLift
      · subst hL; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
        cases us with | nil => cases hl | cons u r1 =>
        cases r1 with | nil => cases hl | cons w r2 =>
        have hr0 := List.eq_nil_of_length_eq_zero (Nat.succ.inj (Nat.succ.inj hl)); subst hr0
        rw [hML]; dsimp only [List.getD_cons_zero, List.getD_cons_succ]
        simp only [vQuotLiftType, vQuotRelTy, vQuotLiftSanity, VExpr.apps, List.foldl_cons,
          List.foldl_nil, dEval, VLevel.eval, List.map_cons, List.map_nil, List.getD_cons_zero,
          List.getD_cons_succ, hS0, hMQ, hMEq]
        refine dLam_mem_dPi H fun α hα => dLam_mem_dPi H fun r hr => dLam_mem_dPi H fun β _ =>
          dLam_mem_dPi H fun f hf => dLam_mem_dPi H fun _ _ => ?_
        rw [hQApp u α r hα hr]
        refine dLam_mem_dPi H fun q hq => ?_
        rw [hEffQ] at hq; obtain ⟨a, ha, rfl⟩ := H.mem_image.mp hq
        simpa only [qTag, H.snd_pair] using dApp_mem_dPi H hf ha
      · simp only [hL, ↓reduceIte] at hc
        by_cases hMk : c = vNameQuotMk
        · subst hMk; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
          cases us with | nil => cases hl | cons u r =>
          have hr0 := List.eq_nil_of_length_eq_zero (Nat.succ.inj hl); subst hr0
          rw [hMMk]; dsimp only [List.getD_cons_zero]
          simp only [vQuotMkType, vQuotRelTy, VExpr.apps, List.foldl_cons, List.foldl_nil,
            dEval, VLevel.eval, List.map_cons, List.map_nil, List.getD_cons_zero,
            List.getD_cons_succ, hS0, hMQ]
          refine dLam_mem_dPi H fun α hα => dLam_mem_dPi H fun r hr =>
            dLam_mem_dPi H fun a ha => ?_
          rw [hQApp u α r hα hr, hEffQ]; exact H.mem_image.mpr ⟨a, ha, rfl⟩
        · simp only [hMk, ↓reduceIte] at hc
          by_cases hQ : c = vNameQuot
          · subst hQ; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
            cases us with | nil => cases hl | cons u r =>
            have hr0 := List.eq_nil_of_length_eq_zero (Nat.succ.inj hl); subst hr0
            have hu : InBound u := hbudQ u (Or.inl hok)
            rw [hMQ]; simp only [List.getD_cons_zero]
            dsimp only [qVal]; rw [dSort_pos H hu]
            simp only [vQuotType, vQuotRelTy, dEval, VLevel.eval, List.getD_cons_zero,
              List.getD_cons_succ, hS0, dSort_pos H hu,
              dSort_pos H (inBound_max_dp H H.inBound_one hu)]
            exact dLam_mem_dPi H fun α hα => dLam_mem_dPi H fun _ _ => hqTyMem u hu α hα
          · simp only [hQ, ↓reduceIte] at hc
            rw [hag c us (by simp [hc]), dEval_hasConst_false H (huses.1 c ci hc) hag]
            exact hM.consts_ok c ci us hc hl (hbudC c us hQ hMk hL hI hok)
  · simp only [Spec.VEnv.addQuot, Spec.VEnv.addDefEqList, Spec.VEnv.addConstRaw, List.mem_cons,
      List.not_mem_nil, or_false] at hd
    rcases hd with hdOld | rfl | rfl
    · have hne1 : df ≠ vQuotLiftDefEq := fun h => by
        subst h; have h1 := (huses.2 _ hdOld).1
        simp [vQuotLiftDefEq, VExpr.lams, VExpr.apps, VExpr.hasConst, hp.2.2.2.2.1] at h1
      have hne2 : df ≠ vQuotIndDefEq := fun h => by
        subst h; have h1 := (huses.2 _ hdOld).1
        simp [vQuotIndDefEq, VExpr.lams, VExpr.apps, VExpr.hasConst, hp.2.2.2.2.2] at h1
      have hu := huses.2 df hdOld
      dsimp only; rw [dEval_hasConst_false H hu.1 hag, dEval_hasConst_false H hu.2.1 hag,
        dEval_hasConst_false H hu.2.2 hag]
      exact hM.defeqs_ok df us hdOld hl (hbudD df us hne1 hne2 hok)
    · cases us with | nil => cases hl | cons u r1 =>
      cases r1 with | nil => cases hl | cons w r2 =>
      have hr0 := List.eq_nil_of_length_eq_zero (Nat.succ.inj (Nat.succ.inj hl)); subst hr0
      simp only [vQuotLiftDefEq, VExpr.lams, VExpr.foralls, List.foldr_cons, List.foldr_nil,
        vQuotRelTy, vQuotLiftSanity, VExpr.apps, List.foldl_cons, List.foldl_nil, dEval,
        VLevel.eval, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
        hS0, hML, hMMk, hMEq]
      have hEq :
          (dLam H (dSort H u) fun α =>
            dLam H (dPi H α fun _ => dPi H α fun _ => dU H 0 H.inBound_zero) fun r =>
              dLam H (dSort H w) fun β => dLam H (dPi H α fun _ => β) fun f =>
                dLam H (dPi H α fun a => dPi H α fun b => dPi H (dApp H (dApp H r a) b) fun _ =>
                  dApp H (dApp H (dApp H (M vNameEq [w]) β) (dApp H f a)) (dApp H f b)) fun hs =>
                  dLam H α fun a => dApp H (dApp H (dApp H (dApp H (dApp H (dApp H
                    (qLiftVal u w) α) r) β) f) hs)
                    (dApp H (dApp H (dApp H (qMkVal u) α) r) a)) =
          (dLam H (dSort H u) fun α =>
            dLam H (dPi H α fun _ => dPi H α fun _ => dU H 0 H.inBound_zero) fun r =>
              dLam H (dSort H w) fun β => dLam H (dPi H α fun _ => β) fun f =>
                dLam H (dPi H α fun a => dPi H α fun b => dPi H (dApp H (dApp H r a) b) fun _ =>
                  dApp H (dApp H (dApp H (M vNameEq [w]) β) (dApp H f a)) (dApp H f b)) fun _ =>
                  dLam H α fun a => dApp H f a) :=
        dLam_congr H fun α hα => dLam_congr H fun r hr => dLam_congr H fun β hβ =>
          dLam_congr H fun f hf => dLam_congr H fun hs hhs => dLam_congr H fun a ha => by
            rw [hMkApp u α r a hα hr ha,
              hLiftApp u w α r β f hs (qTag a) hα hr hβ hf hhs
                (by rw [hEffQ]; exact H.mem_image.mpr ⟨a, ha, rfl⟩)]
            simp only [qTag, H.snd_pair]
      refine ⟨hEq, hEq.symm ▸ ?_⟩
      exact dLam_mem_dPi H fun _ _ => dLam_mem_dPi H fun _ _ => dLam_mem_dPi H fun _ _ =>
        dLam_mem_dPi H fun _ hf => dLam_mem_dPi H fun _ _ => dLam_mem_dPi H fun _ ha =>
          dApp_mem_dPi H hf ha
    · cases us with | nil => cases hl | cons u r =>
      have hr0 := List.eq_nil_of_length_eq_zero (Nat.succ.inj hl); subst hr0
      simp only [vQuotIndDefEq, VExpr.lams, VExpr.foralls, List.foldr_cons, List.foldr_nil,
        vQuotRelTy, VExpr.apps, List.foldl_cons, List.foldl_nil, dEval, VLevel.eval,
        List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
        hS0, hMQ, hMMk, hMI]
      have hEq :
          (dLam H (dSort H u) fun α =>
            dLam H (dPi H α fun _ => dPi H α fun _ => dU H 0 H.inBound_zero) fun r =>
              dLam H (dPi H (dApp H (dApp H (qVal u) α) r) fun _ => dU H 0 H.inBound_zero) fun β =>
                dLam H (dPi H α fun a => dApp H β (dApp H (dApp H (dApp H (qMkVal u) α) r) a))
                  fun hh => dLam H α fun a =>
                    dApp H (dApp H (dApp H (dApp H (dApp H (qIndVal u) α) r) β) hh)
                      (dApp H (dApp H (dApp H (qMkVal u) α) r) a)) =
          (dLam H (dSort H u) fun α =>
            dLam H (dPi H α fun _ => dPi H α fun _ => dU H 0 H.inBound_zero) fun r =>
              dLam H (dPi H (dApp H (dApp H (qVal u) α) r) fun _ => dU H 0 H.inBound_zero) fun β =>
                dLam H (dPi H α fun a => dApp H β (dApp H (dApp H (dApp H (qMkVal u) α) r) a))
                  fun hh => dLam H α fun a => dApp H hh a) :=
        dLam_congr H fun α hα => dLam_congr H fun r hr => by
          rw [hQApp u α r hα hr]
          exact dLam_congr H fun β hβ => by
            have hEqPi : (dPi H α fun a => dApp H β (dApp H (dApp H (dApp H (qMkVal u) α) r) a)) =
                (dPi H α fun a => dApp H β (qTag a)) :=
              dPi_congr H fun a ha => by rw [hMkApp u α r a hα hr ha]
            rw [hEqPi]
            exact dLam_congr H fun hh hhh => dLam_congr H fun a ha => by
              rw [hMkApp u α r a hα hr ha,
                hIndApp u α r β hh (qTag a) hα hr hβ hhh
                  (by rw [hEffQ]; exact H.mem_image.mpr ⟨a, ha, rfl⟩)]
              simp only [qTag, H.snd_pair]
      refine ⟨hEq, hEq.symm ▸ ?_⟩
      exact dLam_mem_dPi H fun _ _ => dLam_mem_dPi H fun _ _ => dLam_mem_dPi H fun _ _ =>
        dLam_mem_dPi H fun _ hhh => dLam_mem_dPi H fun _ ha => dApp_mem_dPi H hhh ha

theorem dEval_addInduct_old_dp {env : Spec.VEnv} {decl : VInductDecl}
    {M M' : VName → List Nat → H.Val} (hwf : decl.WF env)
    (hag : ∀ c us, c ∉ decl.allDeclaredNames → M' c us = M c us)
    {e : VExpr} (hno : e.hasConst (fun n => (env.constants n).isNone) = false) (v ρ) :
    dEval H M' v ρ e = dEval H M v ρ e :=
  dEval_hasConst_false H hno (fun c us hc =>
    hag c us fun hmem => by rw [hwf.names_fresh c hmem] at hc; cases hc) v ρ

theorem dAddInduct_old_defeq_not_mem {env : Spec.VEnv} {decl : VInductDecl}
    (huses : EnvUsesOnlyDeclared env) (hwf : decl.WF env) {df : VDefEq} (hd : env.defeqs df) :
    df ∉ decl.allDefEqs ∧
    ¬ (df ∈ decl.iotaDefEqs ∨ df ∈ decl.kDefEq?.toList) ∧
    ¬ (df ∈ decl.structEtaDefEq?.toList ∨ df ∈ decl.projRedDefEqs ∨
       df ∈ decl.unitEqDefEq?.toList) := by
  have h1 : df ∉ decl.allDefEqs := (allDefEqs_lam_headed_and_fresh huses hwf).2 df hd
  refine ⟨h1, fun h => h1 ?_, fun h => h1 ?_⟩
  · simp only [VInductDecl.allDefEqs, List.mem_append]
    rcases h with h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  · simp only [VInductDecl.allDefEqs, List.mem_append]
    rcases h with h | h | h
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

theorem vTelescopeWF_usesOnlyDeclared {env : Spec.VEnv} (huses : EnvUsesOnlyDeclared env)
    {U : Nat} {Γ tele : List VExpr}
    (hΓ : ∀ B ∈ Γ, B.hasConst (fun n => (env.constants n).isNone) = false)
    (ht : VTelescopeWF env U Γ tele) :
    ∀ A ∈ tele, A.hasConst (fun n => (env.constants n).isNone) = false := by
  induction ht with
  | nil => intro _ h; cases h
  | cons hA _ ih =>
    have hAu := (isDefEq_usesOnlyDeclared huses hΓ hA).1
    intro B hB; rcases List.mem_cons.mp hB with rfl | htl
    · exact hAu
    · exact ih (fun X hX => (List.mem_cons.mp hX).elim (fun h => h ▸ hAu) (hΓ X)) B htl

theorem addInductBudget_okConst_old {InBoundInd : Nat → Prop} {bud : VBudget}
    {decl : VInductDecl} {okInd : List Nat → Prop} {c : VName} {us : List Nat}
    (hnotMem : c ∉ decl.allDeclaredNames)
    (hok : (addInductBudget (InBound := InBoundInd) bud decl okInd).okConst c us) :
    bud.okConst c us := by
  have h1 : (decl.indNames.contains c ||
      (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c) = false := by
    rw [Bool.or_eq_false_iff]; constructor
    · cases h0 : decl.indNames.contains c with
      | false => rfl
      | true => exact False.elim (hnotMem (by
          simp only [VInductDecl.allDeclaredNames, List.mem_append]
          exact Or.inl (Or.inl (List.contains_iff_mem.mp h0))))
    · cases h0 : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c with
      | false => rfl
      | true => exact False.elim (hnotMem (by
          simp only [VInductDecl.allDeclaredNames, List.mem_append]
          exact Or.inl (Or.inr (List.contains_iff_mem.mp h0))))
  have h2 : (decl.types.map fun it => it.name.mkRec).contains c = false := by
    cases h0 : (decl.types.map fun it => it.name.mkRec).contains c with
    | false => rfl
    | true => exact False.elim (hnotMem (by
        simp only [VInductDecl.allDeclaredNames, List.mem_append]
        exact Or.inr (List.contains_iff_mem.mp h0)))
  dsimp only [addInductBudget] at hok
  rw [h1, h2] at hok; simpa using hok

/-- **100% General `DEnvModel` Preservation for ANY 0-Constructor `Prop` Inductive**
(`dEnvModel_addInduct_propEmpty`: e.g. `False`, arbitrary params & indices)! -/
theorem dEnvModel_addInduct_propEmpty {bud : VBudget} {env : Spec.VEnv}
    {M : VName → List Nat → H.Val} {decl : VInductDecl} {it : VInductType}
    (huses : EnvUsesOnlyDeclared env) (hM : DEnvModel H bud env M) (hwf : decl.WF env)
    (hts : decl.types = [it]) (hcs : it.ctors = []) (hlev : decl.level = .zero)
    {okInd : List Nat → Prop} {InBoundInd : Nat → Prop} :
    ∃ M', DEnvModel H (addInductBudget (InBound := InBoundInd) bud decl okInd)
      (decl.addInduct env) M' ∧
      (∀ c us, c ∉ decl.allDeclaredNames → M' c us = M c us) := by
  have hd0 : 0 < decl.types.length := by simp [hts]
  have hit0 : decl.types[0]'hd0 = it := by simp [hts]
  have hRecNo := recTypeExpr_noRec huses hwf hd0
  rw [hit0] at hRecNo
  let M1 : VName → List Nat → H.Val := fun c us =>
    if c = it.name then
      dCurriedLam H M (fun i => us.getD i 0) [] (decl.params ++ it.indices) (fun _ => dProp H 0)
    else M c us
  let M' : VName → List Nat → H.Val := fun c us =>
    if c = it.name.mkRec then effPt H (dEval H M1 (fun i => us.getD i 0) [] (decl.recTypeExpr 0 it))
    else M1 c us
  have hne : it.name ≠ it.name.mkRec := fun h => by
    have hnd := hwf.names_nodup
    simp only [VInductDecl.allDeclaredNames, hts, hcs, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_singleton] at hnd
    exact hnd.1 h
  have hag : ∀ c us, c ∉ decl.allDeclaredNames → M' c us = M c us := fun c us hnm => by
    have h1 : c ≠ it.name := fun h => hnm (by simp [VInductDecl.allDeclaredNames, hts, hcs, h])
    have h2 : c ≠ it.name.mkRec := fun h => hnm (by
      simp [VInductDecl.allDeclaredNames, hts, hcs, h])
    simp [M', M1, h1, h2]
  have hAgNoRec : ∀ c us, (decl.types.map fun it' => it'.name.mkRec).contains c = false →
      M' c us = M1 c us := fun c us hc => by
    have hneR : c ≠ it.name.mkRec := fun h => by subst h; simp [hts] at hc
    simp [M', hneR]
  have hAllNil : decl.allDefEqs = [] := by
    have hnr : decl.isNonRecStruct = false := by simp [VInductDecl.isNonRecStruct, hts, hcs]
    have hu : decl.isUnitStruct = false := by simp [VInductDecl.isUnitStruct, hts, hcs]
    have hk : decl.isK = false := by
      cases h : decl.isK with
      | false => rfl
      | true => have := hwf.isK_iff.mp h; simp [VInductDecl.IsKTarget, hts, hcs] at this
    simp [VInductDecl.allDefEqs, VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go,
      VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.kDefEq?,
      VInductDecl.structEtaDefEq?, VInductDecl.projRedDefEqs, VInductDecl.unitEqDefEq?,
      hts, hcs, hnr, hu, hk]
  have hPU := vTelescopeWF_usesOnlyDeclared huses
    (fun _ h => False.elim (List.not_mem_nil h)) hwf.params_wf
  have hIU := vTelescopeWF_usesOnlyDeclared huses
    (fun B hB => hPU B (List.mem_reverse.mp hB)) (hwf.indices_wf it (by simp [hts]))
  have hPI_eq : ∀ A ∈ decl.params ++ it.indices, ∀ v ρ, dEval H M' v ρ A = dEval H M v ρ A :=
    fun A hA v ρ => dEval_addInduct_old_dp H hwf hag
      ((List.mem_append.mp hA).elim (hPU A) (hIU A)) v ρ
  have hlook := addInduct_const_lookup hwf
  refine ⟨M', ⟨fun c ci us hc hl hok => ?_, fun df us hd hl hok => ?_⟩, hag⟩
  · by_cases hmem : c ∈ decl.allDeclaredNames
    · simp only [VInductDecl.allDeclaredNames, hts, hcs, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · have hci := hlook.1 0 hd0; rw [hit0] at hci; rw [hci] at hc; cases hc
        simp only [M', M1, hne, ↓reduceIte, VInductDecl.indTypeExpr, hlev, dEval_foralls]
        rw [dCurriedPi_ext_M H (fun A hA ρ => hPI_eq A hA _ ρ) (fun _ => rfl)]
        exact dCurriedLam_mem_dCurriedPi H fun _ _ => by
          simpa only [dEval, VLevel.eval, dSort_pos H H.inBound_zero] using dProp0_mem_dU0 H
      · have hci := hlook.2.2 0 hd0; rw [hit0] at hci; rw [hci] at hc; cases hc
        simp only [M', ↓reduceIte]
        rw [dEval_hasConst_false H hRecNo hAgNoRec]
        exact effPt_mem H _
    · rw [addInduct_lookup_old hmem] at hc
      rw [hag c us hmem, dEval_addInduct_old_dp H hwf hag (huses.1 c ci hc)]
      exact hM.consts_ok c ci us hc hl (addInductBudget_okConst_old hmem hok)
  · rcases hd with hdOld | hmem
    · have hpreDef : ∀ (e0 : Spec.VEnv) (d0 : VInductDecl),
          (d0.addRecs (d0.addCtors (d0.addIndTypes e0))).defeqs = e0.defeqs := fun e0 d0 => by
        have hR : ∀ (k : Nat) (e : Spec.VEnv) (ts : List VInductType),
            (VInductDecl.addRecs.go d0 k e ts).defeqs = e.defeqs := fun k e ts => by
          induction ts generalizing k e with
          | nil => rfl
          | cons _ _ ih => exact ih _ _
        have hC : ∀ (ts : List VInductType) (e : Spec.VEnv),
            (ts.foldl (fun acc it => it.ctors.foldl
              (fun a c => a.addConstRaw c.name ⟨d0.uvars, d0.ctorTypeExpr it c⟩) acc) e).defeqs =
            e.defeqs := fun ts => by
          induction ts with
          | nil => intro _; rfl
          | cons it _ ih =>
            intro e; rw [List.foldl_cons, ih]
            clear ih; generalize it.ctors = cs
            induction cs generalizing e with
            | nil => rfl
            | cons _ _ ihc => exact ihc _
        have hI : ∀ (ts : List VInductType) (e : Spec.VEnv),
            (ts.foldl (fun acc it =>
              acc.addConstRaw it.name ⟨d0.uvars, d0.indTypeExpr it⟩) e).defeqs = e.defeqs :=
          fun ts => by
            induction ts with | nil => intro _; rfl | cons _ _ ih => intro e; exact ih _
        exact (hR 0 _ d0.types).trans ((hC d0.types _).trans (hI d0.types e0))
      have hdOld0 : env.defeqs df := by rw [hpreDef] at hdOld; exact hdOld
      obtain ⟨_, hn1, hn2⟩ := dAddInduct_old_defeq_not_mem huses hwf hdOld0
      have hok0 : bud.okDefEq df us := by
        dsimp only [addInductBudget] at hok
        rw [ite_eq_right hn1, ite_eq_right hn2] at hok; exact hok
      have hu := huses.2 df hdOld0
      dsimp only
      rw [dEval_addInduct_old_dp H hwf hag hu.1, dEval_addInduct_old_dp H hwf hag hu.2.1,
        dEval_addInduct_old_dp H hwf hag hu.2.2]
      exact hM.defeqs_ok df us hdOld0 hl hok0
    · rw [hAllNil] at hmem; cases hmem

end DepthPreserveSec

/-! ## 3. Honest Zero-Hypothesis Obstruction (`obstruct_dEnvModel_badAcc_false`) -/

/-- Name of the recursive large-eliminating `Prop` inductive `BadAcc`. -/
@[expose] def vNameBadAcc : VName := VName.mkStr1 "BadAcc"

/-- Constructor name `BadAcc.intro : BadAcc → BadAcc`. -/
@[expose] def vNameBadAccIntro : VName := VName.mkStr2 "BadAcc" "intro"

/-- Minimal recursive large-eliminating `Prop` inductive
`inductive BadAcc : Prop | intro : BadAcc → BadAcc` (`<= std3`, `largeElim = true`). -/
@[expose] def vBadAccDecl : VInductDecl :=
  { uvars := 0, params := [], level := .zero, largeElim := true, isK := false
    types := [{ name := vNameBadAcc, indices := []
                ctors := [{ name := vNameBadAccIntro, fields := [.const vNameBadAcc []]
                            fieldSorts := [.zero], indices := [] }] }] }

/-- Environment obtained by adding `vBadAccDecl` to `VEnv.empty`. -/
@[expose] def envBadAcc : Spec.VEnv := vBadAccDecl.addInduct Spec.VEnv.empty

/-- Headroom-7 budget for `envBadAcc`. -/
@[expose] def budBadAcc7 : VBudget :=
  addInductBudget (InBound := InBound7) VBudget.empty vBadAccDecl (fun _ => True)

private theorem vBadAccDecl_recFields_dp :
    vBadAccDecl.recFieldsOf
      { name := vNameBadAccIntro, fields := [.const vNameBadAcc []]
        fieldSorts := [.zero], indices := [] } = [(0, [], 0, [])] := by
  simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc,
    VInductDecl.indNames, VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
    VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
    VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.hasConst,
    VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, vBadAccDecl]

private theorem vBadAccDecl_wf_dp : vBadAccDecl.WF Spec.VEnv.empty := by
  have hneIC : vNameBadAcc ≠ vNameBadAccIntro := VName.mkStr1_ne_mkStr2 "BadAcc" "BadAcc" "intro"
  have hneIR : vNameBadAcc ≠ vNameBadAcc.mkRec := VName.mkStr1_ne_mkStr2 "BadAcc" "BadAcc" "rec"
  have hneCR : vNameBadAccIntro ≠ vNameBadAcc.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  let badCtor : VInductCtor :=
    { name := vNameBadAccIntro, fields := [.const vNameBadAcc []]
      fieldSorts := [.zero], indices := [] }
  let badIt : VInductType := { name := vNameBadAcc, indices := [], ctors := [badCtor] }
  have hMinBase : vBadAccDecl.minorBase 0 badCtor =
      .forallE (.const vNameBadAcc [])
        (.forallE (.app (.bvar 1) (.bvar 0))
          (.app (.bvar 2) (.app (.const vNameBadAccIntro []) (.bvar 1)))) := by
    unfold VInductDecl.minorBase; rw [vBadAccDecl_recFields_dp]; rfl
  have hMinTele : vBadAccDecl.minorTele = [vBadAccDecl.minorBase 0 badCtor] := by
    simp [VInductDecl.minorTele, VInductDecl.allCtors, VInductDecl.allCtors.go, vBadAccDecl,
      badCtor, VExpr.liftN_zero]
  have hRecTy : vBadAccDecl.recTypeExpr 0 badIt =
      .forallE (.forallE (.const vNameBadAcc []) (.sort (.param 0)))
        (.forallE (.forallE (.const vNameBadAcc [])
            (.forallE (.app (.bvar 1) (.bvar 0))
              (.app (.bvar 2) (.app (.const vNameBadAccIntro []) (.bvar 1)))))
          (.forallE (.const vNameBadAcc []) (.app (.bvar 2) (.bvar 0)))) := by
    unfold VInductDecl.recTypeExpr; rw [hMinTele, hMinBase]; rfl
  have hIsRec : vBadAccDecl.isRec = true := by
    simp [VInductDecl.isRec, VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst,
      vBadAccDecl]
  have hAllDF : vBadAccDecl.allDefEqs = [vBadAccDecl.mkIotaDefEq 0 0 badIt badCtor] := by
    have hnr : vBadAccDecl.isNonRecStruct = false := by
      simp [VInductDecl.isNonRecStruct, hIsRec]
    have hu : vBadAccDecl.isUnitStruct = false := by
      simp [VInductDecl.isUnitStruct, hIsRec]
    have hk : vBadAccDecl.kDefEq? = none := rfl
    have hI : vBadAccDecl.iotaDefEqs = [vBadAccDecl.mkIotaDefEq 0 0 badIt badCtor] := rfl
    rw [VInductDecl.allDefEqs, hI, hk]
    simp [VInductDecl.structEtaDefEq?, VInductDecl.projRedDefEqs, VInductDecl.unitEqDefEq?,
      hnr, hu]
  have hIotaEq : vBadAccDecl.mkIotaDefEq 0 0 badIt badCtor =
      VDefEq.mk 1
        (.lam (.forallE (.const vNameBadAcc []) (.sort (.param 0)))
          (.lam (.forallE (.const vNameBadAcc [])
              (.forallE (.app (.bvar 1) (.bvar 0))
                (.app (.bvar 2) (.app (.const vNameBadAccIntro []) (.bvar 1)))))
            (.lam (.const vNameBadAcc [])
              (.app (.app (.app (.const vNameBadAcc.mkRec [.param 0]) (.bvar 2)) (.bvar 1))
                (.app (.const vNameBadAccIntro []) (.bvar 0))))))
        (.lam (.forallE (.const vNameBadAcc []) (.sort (.param 0)))
          (.lam (.forallE (.const vNameBadAcc [])
              (.forallE (.app (.bvar 1) (.bvar 0))
                (.app (.bvar 2) (.app (.const vNameBadAccIntro []) (.bvar 1)))))
            (.lam (.const vNameBadAcc [])
              (.app (.app (.bvar 1) (.bvar 0))
                (.app (.app (.app (.const vNameBadAcc.mkRec [.param 0]) (.bvar 2)) (.bvar 1))
                  (.bvar 0))))))
        (.forallE (.forallE (.const vNameBadAcc []) (.sort (.param 0)))
          (.forallE (.forallE (.const vNameBadAcc [])
              (.forallE (.app (.bvar 1) (.bvar 0))
                (.app (.bvar 2) (.app (.const vNameBadAccIntro []) (.bvar 1)))))
            (.forallE (.const vNameBadAcc [])
              (.app (.bvar 2) (.app (.const vNameBadAccIntro []) (.bvar 0)))))) := by
    unfold VInductDecl.mkIotaDefEq; rw [hMinTele, hMinBase, vBadAccDecl_recFields_dp]; rfl
  refine
    { nonempty := by simp [vBadAccDecl]
      level_wf := trivial
      names_nodup := by
        simp only [VInductDecl.allDeclaredNames, vBadAccDecl, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
          List.nodup_cons, List.mem_cons, not_or]
        exact ⟨⟨hneIC, hneIR, List.not_mem_nil⟩, ⟨hneCR, List.not_mem_nil⟩,
          List.not_mem_nil, List.nodup_nil⟩
      names_fresh := fun _ _ => rfl
      params_wf := .nil
      indices_wf := fun it hit => by
        simp only [vBadAccDecl, List.mem_singleton] at hit; subst hit; exact .nil
      ctors_wf := fun it hit c hc => by
        simp only [vBadAccDecl, List.mem_singleton] at hit; subst hit
        simp only [List.mem_singleton] at hc; subst hc
        have hConstB : (vBadAccDecl.addIndTypes Spec.VEnv.empty).constants vNameBadAcc =
            some ⟨0, .sort .zero⟩ := by
          simp [VInductDecl.addIndTypes, vBadAccDecl, Spec.VEnv.addConstRaw,
            VInductDecl.indTypeExpr, VExpr.foralls]
        have hPos : vBadAccDecl.IsPosField 0 (.const vNameBadAcc []) := by
          right
          simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
            VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
            VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.getAppFn,
            VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, vBadAccDecl]
        refine ⟨.cons trivial (Or.inl (fun _ => Nat.le_refl 0))
          (.constDF hConstB rfl rfl (fun _ h => False.elim (List.not_mem_nil h))
            (fun _ h => False.elim (List.not_mem_nil h)) .nil)
          hPos .nil, fun _ h => False.elim (List.not_mem_nil h), VIndexArgsWF.nil⟩
      largeElim_iff := by
        simp only [vBadAccDecl, true_iff, VInductDecl.CanLargeElim, List.length_singleton,
          List.getD, VLevel.IsZero]
        exact Or.inr fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0; exact Or.inl (fun _ => rfl)
      isK_iff := by simp [VInductDecl.IsKTarget, vBadAccDecl]
      synth_closed := by
        refine ⟨fun it hit => ?_, fun it hit c hc => ?_, fun d hd => ?_, fun df hdf => ?_⟩
        · simp only [vBadAccDecl, List.mem_singleton] at hit; subst hit
          exact ⟨trivial, trivial⟩
        · simp only [vBadAccDecl, List.mem_singleton] at hit; subst hit
          simp only [List.mem_singleton] at hc; subst hc
          exact ⟨⟨fun _ h => False.elim (List.not_mem_nil h),
            fun _ h => False.elim (List.not_mem_nil h)⟩, ⟨trivial, trivial⟩⟩
        · simp only [vBadAccDecl, List.length_singleton] at hd
          have hd0 : d = 0 := by omega
          subst hd0
          change (vBadAccDecl.recTypeExpr 0 badIt).WF 1 0
          rw [hRecTy]; exact VExpr.wf_of_wfBool (by decide)
        · rw [hAllDF, List.mem_singleton] at hdf; subst hdf; rw [hIotaEq]
          exact ⟨VExpr.wf_of_wfBool (by decide), VExpr.wf_of_wfBool (by decide),
            VExpr.wf_of_wfBool (by decide)⟩ }

/-- `vBadAccDecl` is a valid `<= std3` headroom-7 inductive (`WFStd3CastB7`, `0` hyps!). -/
theorem wfStd3CastB7_badAcc :
    WFStd3CastB7 budBadAcc7 budBadAcc7 envBadAcc
      (fun I np ni nf nrecs curIdx =>
        False ∨ DeclOneCtorField (.induct vBadAccDecl) I np ni nf nrecs curIdx) := by
  have hWFB : InductWFB InBound7 VBudget.empty Spec.VEnv.empty vBadAccDecl (fun _ => True) := by
    refine ⟨vBadAccDecl_wf_dp, fun us hlen _ => ?_⟩
    have hConstB : (vBadAccDecl.addIndTypes Spec.VEnv.empty).constants vNameBadAcc =
        some ⟨0, .sort .zero⟩ := by
      simp [VInductDecl.addIndTypes, vBadAccDecl, Spec.VEnv.addConstRaw,
        VInductDecl.indTypeExpr, VExpr.foralls]
    have hPos : vBadAccDecl.IsPosField 0 (.const vNameBadAcc []) := by
      right
      simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
        VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
        VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.getAppFn,
        VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, vBadAccDecl]
    refine ⟨Nat.zero_le 7, .nil, fun it hit => by
        simp only [vBadAccDecl, List.mem_singleton] at hit; subst hit; exact .nil,
      fun it hit c hc => ?_⟩
    simp only [vBadAccDecl, List.mem_singleton] at hit; subst hit
    simp only [List.mem_singleton] at hc; subst hc
    exact ⟨.cons trivial (Or.inl (fun _ => Nat.le_refl 0)) (Nat.zero_le 7)
      (.constDF hConstB rfl rfl (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h)) .nil
        (by simp [addIndTypesBudget, VInductDecl.indNames, vBadAccDecl]))
      hPos .nil, .nil⟩
  have hResp : RespectsStdHooks (.induct vBadAccDecl) := by
    have hne : ∀ s, s ≠ "BadAcc" → ∀ nm ∈ declDeclaredNames (.induct vBadAccDecl),
        vNameRoot nm = some s.toUTF8.toList → False := fun s hs nm hnm h1 => by
      have hrt : vNameRoot nm = some "BadAcc".toUTF8.toList := by
        simp only [declDeclaredNames, VInductDecl.allDeclaredNames, vBadAccDecl, List.map_cons,
          List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
          List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
        rcases hnm with rfl | rfl | rfl <;> rfl
      rw [hrt] at h1; injection h1 with heq
      exact hs (String.toUTF8_toList_inj heq).symm
    exact ⟨fun hm => False.elim (hne "Eq" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Iff" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Nonempty" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne "False" (by decide) _ hm rfl)⟩
  exact .decl (.empty rfl fun _ _ h => h) (.induct hWFB hResp)

/-- **Honest Zero-Hypothesis Obstruction (`obstruct_dEnvModel_badAcc_false`):**
In ANY `SemHierarchy InBound`, NO `DEnvModel H budBadAcc7 envBadAcc M` exists!
Because pointed `DepthModel` inhabits EVERY `Prop` (`H.empty ∈ effCar (dProp d)`), `BadAcc` is
inhabited by `H.empty = BadAcc.intro H.empty`, so `BadAcc.rec.{1}` with motive `fun _ => Prop`
and minor `fun _ ih => dProp 0 → ih` produces `T = dPi (dProp 0) (fun _ => T)`, forcing
`dDepth T = dDepth T + 1 → False`! -/
theorem obstruct_dEnvModel_badAcc_false {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : VName → List Nat → H.Val) :
    ¬ DEnvModel H budBadAcc7 envBadAcc M := by
  intro hM
  have hneIR : vNameBadAcc ≠ vNameBadAcc.mkRec := VName.mkStr1_ne_mkStr2 "BadAcc" "BadAcc" "rec"
  have hneCR : vNameBadAccIntro ≠ vNameBadAcc.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  let badCtor : VInductCtor :=
    { name := vNameBadAccIntro, fields := [.const vNameBadAcc []]
      fieldSorts := [.zero], indices := [] }
  let badIt : VInductType := { name := vNameBadAcc, indices := [], ctors := [badCtor] }
  have hMinBase : vBadAccDecl.minorBase 0 badCtor =
      .forallE (.const vNameBadAcc [])
        (.forallE (.app (.bvar 1) (.bvar 0))
          (.app (.bvar 2) (.app (.const vNameBadAccIntro []) (.bvar 1)))) := by
    unfold VInductDecl.minorBase; rw [vBadAccDecl_recFields_dp]; rfl
  have hMinTele : vBadAccDecl.minorTele = [vBadAccDecl.minorBase 0 badCtor] := by
    simp [VInductDecl.minorTele, VInductDecl.allCtors, VInductDecl.allCtors.go, vBadAccDecl,
      badCtor, VExpr.liftN_zero]
  have hRecTy : vBadAccDecl.recTypeExpr 0 badIt =
      .forallE (.forallE (.const vNameBadAcc []) (.sort (.param 0)))
        (.forallE (.forallE (.const vNameBadAcc [])
            (.forallE (.app (.bvar 1) (.bvar 0))
              (.app (.bvar 2) (.app (.const vNameBadAccIntro []) (.bvar 1)))))
          (.forallE (.const vNameBadAcc []) (.app (.bvar 2) (.bvar 0)))) := by
    unfold VInductDecl.recTypeExpr; rw [hMinTele, hMinBase]; rfl
  let iotaDf : VDefEq := VDefEq.mk 1
      (.lam (.forallE (.const vNameBadAcc []) (.sort (.param 0)))
        (.lam (.forallE (.const vNameBadAcc [])
            (.forallE (.app (.bvar 1) (.bvar 0))
              (.app (.bvar 2) (.app (.const vNameBadAccIntro []) (.bvar 1)))))
          (.lam (.const vNameBadAcc [])
            (.app (.app (.app (.const vNameBadAcc.mkRec [.param 0]) (.bvar 2)) (.bvar 1))
              (.app (.const vNameBadAccIntro []) (.bvar 0))))))
      (.lam (.forallE (.const vNameBadAcc []) (.sort (.param 0)))
        (.lam (.forallE (.const vNameBadAcc [])
            (.forallE (.app (.bvar 1) (.bvar 0))
              (.app (.bvar 2) (.app (.const vNameBadAccIntro []) (.bvar 1)))))
          (.lam (.const vNameBadAcc [])
            (.app (.app (.bvar 1) (.bvar 0))
              (.app (.app (.app (.const vNameBadAcc.mkRec [.param 0]) (.bvar 2)) (.bvar 1))
                (.bvar 0))))))
      (.forallE (.forallE (.const vNameBadAcc []) (.sort (.param 0)))
        (.forallE (.forallE (.const vNameBadAcc [])
            (.forallE (.app (.bvar 1) (.bvar 0))
              (.app (.bvar 2) (.app (.const vNameBadAccIntro []) (.bvar 1)))))
          (.forallE (.const vNameBadAcc [])
            (.app (.bvar 2) (.app (.const vNameBadAccIntro []) (.bvar 0))))))
  have hIotaDf : iotaDf ∈ vBadAccDecl.iotaDefEqs := by
    have h0 : vBadAccDecl.iotaDefEqs = [vBadAccDecl.mkIotaDefEq 0 0 badIt badCtor] := rfl
    rw [h0, List.mem_singleton]
    unfold VInductDecl.mkIotaDefEq; rw [hMinTele, hMinBase, vBadAccDecl_recFields_dp]; rfl
  have hlook := addInduct_const_lookup vBadAccDecl_wf_dp
  have hcB : envBadAcc.constants vNameBadAcc = some ⟨0, .sort .zero⟩ :=
    hlook.1 0 (by decide)
  have hmB := hM.consts_ok vNameBadAcc ⟨0, .sort .zero⟩ [] hcB rfl (by
    simp [budBadAcc7, addInductBudget, VInductDecl.indNames, vBadAccDecl])
  rw [dEval_sort_pos H M _ [] .zero H.inBound_zero] at hmB
  dsimp only [VLevel.eval] at hmB; rw [effCar_dU H 0 H.inBound_zero] at hmB
  obtain ⟨dB, hdB⟩ := (mem_dPropSet_iff H).mp hmB
  have hCarB : effCar H (M vNameBadAcc []) = H.singleton H.empty := by rw [hdB, effCar_dProp]
  have hMemB : H.mem H.empty (effCar H (M vNameBadAcc [])) := by
    rw [hCarB]; exact H.mem_singleton.mpr rfl
  have hcI : envBadAcc.constants vNameBadAccIntro =
      some ⟨0, .forallE (.const vNameBadAcc []) (.const vNameBadAcc [])⟩ :=
    hlook.2.1 0 (by decide) 0 (by decide)
  have hmI := hM.consts_ok vNameBadAccIntro _ [] hcI rfl (by
    simp [budBadAcc7, addInductBudget, VInductDecl.indNames, vBadAccDecl])
  have hIntro0 : dApp H (M vNameBadAccIntro []) H.empty = H.empty := by
    have h1 := dApp_mem_dPi H (by simpa [dEval] using hmI) hMemB
    rw [hCarB] at h1; exact H.mem_singleton.mp h1
  have hcR : envBadAcc.constants vNameBadAcc.mkRec = some ⟨1, vBadAccDecl.recTypeExpr 0 badIt⟩ :=
    hlook.2.2 0 (by decide)
  rw [hRecTy] at hcR
  have hokR1 : budBadAcc7.okConst vNameBadAcc.mkRec [1] := by
    simp [budBadAcc7, addInductBudget, VInductDecl.indNames, vBadAccDecl, hneIR.symm, hneCR.symm,
      elimUnivOfRec, InBound7]
  have hmR1 := hM.consts_ok vNameBadAcc.mkRec _ [1] hcR rfl hokR1
  have hokIota1 : budBadAcc7.okDefEq iotaDf [1] := by
    dsimp only [budBadAcc7, addInductBudget]
    rw [ite_eq_left (Or.inl hIotaDf)]
    exact ⟨trivial, by simp [elimUnivOfRec, vBadAccDecl, InBound7]⟩
  have hIotaEq := (hM.defeqs_ok iotaDf [1]
    (Or.inr (by
      simp only [VInductDecl.allDefEqs, List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl hIotaDf))))) rfl hokIota1).1
  let mot : H.Val := dLam H (M vNameBadAcc []) fun _ => dU H 0 H.inBound_zero
  let min : H.Val := dLam H (M vNameBadAcc []) fun _ =>
    dLam H (dU H 0 H.inBound_zero) fun ih => dPi H (dProp H 0) fun _ => ih
  have hMotMem : H.mem mot (effCar H (dPi H (M vNameBadAcc []) fun _ => dU H 1 H.inBound_one)) :=
    dLam_mem_dPi H fun _ _ => dU_mem_succ H 0 H.inBound_zero H.inBound_one
  have hMotApp : ∀ x, H.mem x (effCar H (M vNameBadAcc [])) →
      dApp H mot x = dU H 0 H.inBound_zero := fun x hx => dApp_dLam H hx
  have hMinMem : H.mem min (effCar H (dPi H (M vNameBadAcc []) fun x =>
      dPi H (dApp H mot x) fun _ => dApp H mot (dApp H (M vNameBadAccIntro []) x))) :=
    dLam_mem_dPi H fun x hx => by
      have hx0 : x = H.empty := H.mem_singleton.mp (hCarB ▸ hx)
      subst hx0; rw [hIntro0, hMotApp H.empty hMemB]
      refine dLam_mem_dPi H fun ih hih => ?_
      rw [effCar_dU H 0 H.inBound_zero] at hih ⊢
      obtain ⟨d, rfl⟩ := (mem_dPropSet_iff H).mp hih
      have hIsP : ∀ z, H.mem z (effCar H (dProp H 0)) → effIsProp H (dProp H d) := fun _ _ =>
        ⟨isDType_dProp H d, (dIsProp_dType H true d _ _).mpr rfl⟩
      rw [show dPi H (dProp H 0) (fun _ => dProp H d) =
          dProp H (dMinDepth H (dProp H 0) (fun _ => dProp H d) + 1) by
        unfold dPi; rw [ite_eq_left hIsP]]
      exact (mem_dPropSet_iff H).mpr ⟨_, rfl⟩
  simp only [iotaDf, dEval, VLevel.eval, dSort_pos H H.inBound_one, List.map_cons, List.map_nil,
    List.getD_cons_zero, List.getD_cons_succ] at hIotaEq hmR1
  have hApp3 := congrArg (fun f => dApp H (dApp H (dApp H f mot) min) H.empty) hIotaEq
  rw [dApp_dLam H hMotMem, dApp_dLam H hMinMem, dApp_dLam H hMemB,
    dApp_dLam H hMotMem, dApp_dLam H hMinMem, dApp_dLam H hMemB, hIntro0] at hApp3
  let T : H.Val := dApp H (dApp H (dApp H (M vNameBadAcc.mkRec [1]) mot) min) H.empty
  have hTMem : H.mem T (effCar H (dU H 0 H.inBound_zero)) := by
    have hA1 := dApp_mem_dPi H hmR1 hMotMem
    have hA2 := dApp_mem_dPi H hA1 hMinMem
    have hA3 := dApp_mem_dPi H hA2 hMemB
    rwa [hMotApp H.empty hMemB] at hA3
  have hRhs : dApp H (dApp H min H.empty) T = dPi H (dProp H 0) fun _ => T := by
    dsimp only [min]; rw [dApp_dLam H hMemB, dApp_dLam H hTMem]
  change T = dApp H (dApp H min H.empty) T at hApp3
  rw [hRhs] at hApp3
  have hD := congrArg (dDepth H) hApp3
  rw [dDepth_dPi] at hD
  obtain ⟨_, _, hminEq⟩ := dMinDepth_spec H (dProp H 0) (fun _ => T)
  rw [← hminEq] at hD
  omega

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 dFoldApps
#assert_std3 dFoldApps_nil
#assert_std3 dFoldApps_cons
#assert_std3 dFoldApps_append
#assert_std3 dEval_apps
#assert_std3 dCurriedLam
#assert_std3 dCurriedPi
#assert_std3 DTeleMem
#assert_std3 DTeleMem.length_eq
#assert_std3 DTeleMem.append
#assert_std3 DTeleMem.split_append
#assert_std3 dEval_lams
#assert_std3 dEval_foralls
#assert_std3 dCurriedLam_congr
#assert_std3 dCurriedLam_mem_dCurriedPi
#assert_std3 dFoldApps_dCurriedLam
#assert_std3 dFoldApps_mem_dCurriedPi
#assert_std3 dEval_bvars
#assert_std3 dCurriedPi_ext_M
#assert_std3 dCurriedLam_ext_M
#assert_std3 dProp0_mem_dU0
#assert_std3 IsDProjMinor
#assert_std3 DOneCtorProjSem
#assert_std3 dOneCtorProjSem_false
#assert_std3 dOneCtorProjSem_mono_M
#assert_std3 dEval_sound_oc
#assert_std3 pi_spine_bound_of_dEnvModel_oc
#assert_std3 dEnvModel_addDefn_oc
#assert_std3 dEnvModel_addQuot
#assert_std3 dEval_addInduct_old_dp
#assert_std3 dAddInduct_old_defeq_not_mem
#assert_std3 vTelescopeWF_usesOnlyDeclared
#assert_std3 addInductBudget_okConst_old
#assert_std3 dEnvModel_addInduct_propEmpty
#assert_std3 vNameBadAcc
#assert_std3 vNameBadAccIntro
#assert_std3 vBadAccDecl
#assert_std3 envBadAcc
#assert_std3 budBadAcc7
#assert_std3 wfStd3CastB7_badAcc
#assert_std3 obstruct_dEnvModel_badAcc_false

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepth
