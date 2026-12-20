/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.WnfTactics
public import LeanQbe.T.Logic.C0Grind
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 1-Field & Non-Rec Struct Projection Meta-Theory (`SingleFile/UnivMetaStructEtaProj`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) Deliverable-1 discharge of
`TrProjCastBCoh`, `tr_defeq_castB`, `TcDeltaCastMeta`, and `TcEnvProjCastBMeta` for environments
containing 1-field non-recursive structures (`String`, `ByteArray`, etc.) — **completely dropping
`NoMultiFieldStruct`!**

1. **Canonical `mkStructProj` Typing, `structEta` Core Equation, & `TrProj` Builders (`0` CR!):**
   - `IsNonRec1FieldStructInEnv`: exact signature of a 0-param 0-index 1-field non-rec `Sort 1`
     struct (including `structEtaDefEq?` & `BudEtaSynced`!);
   - `mkStructProj_nonRec1Field_hasTypeCastB` & `mkStructProj_nonRec1Field_hasTypeCastB_at`:
     directly types `mkStructProj` (and custom-motive projection at any `dom ≡ F : Sort s`) as
     `IsRecProjAppCastB` (`0` CR, `0` `CtxWf`!);
   - `mkStructProj_nonRec1Field_trProj`: constructs 13-rule `TrProj` (`0` CR!);
   - `structEta_eq_nonRec1Field`: proves `IsDefEqCastB ... e' (C (mkStructProj ... e' 0)) I`
     directly from `structEtaDefEq?` via `IsDefEqCastB.extra` + direct `IsDefEqCastB.beta`
     (**`0` CR, `0` `CtxWf`!**).
2. **Unconditional `DepthModel` Non-Collapse & `const_proj_instL` (`0` CR, `0` `NoMultiField`!):**
   - `trProjCastB_instL_of_dStructDepth0`: discharges verbatim `TcEnvProjCastBMeta.const_proj_instL`
     (`TrProjCastBInstLSafe`) directly from `DEnvModel` + `DOneCtorProjSem` + `DStructDepth0`!
3. **`TrProjCastBCohWf`, `trExprCastB_castB_coherent_wf`, & `TcDeltaCastMetaWf` (`0`
   `NoMultiFieldStruct`!):**
   - Discharges `TrProjCastBCohWf`, full 11-ctor `trExprCastB_castB_coherent_wf` (incl. `.proj`!),
     and 3/3 `TcDeltaCastMetaWf` (live `proj_congr` on `String`/`ByteArray` with `0` 13→19 gap!)!
4. **`TcEnvProjCastBMetaWf` (`5/5` Fields, `hasProjections = true`, `0` `NoMultiFieldStruct`!):**
   - Discharges `consts_tr`, `const_proj_instL`, `hasProj_wf`, and 0-param `hasProj_param_wellTyped`
     with **`0` CR**, and `hasProj_field_rec` cleanly from `DepthModel` + `PiInjCastBWf`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaProj

open scoped LeanQbe.T.BvHom
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase (hasTypeCastB_lift_closed0
  isDefEqCastB_lift_closed0 isDefEqCastB_mono_u)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpMeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicInfer
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaStructEtaProj leaked arch imports: {arch.toList}"

private theorem vLevel_eval_inst_sp (v : Nat → Nat) (ls : List VLevel) :
    ∀ l : VLevel, (l.inst ls).eval v = l.eval (fun i => (ls.map (VLevel.eval v)).getD i 0)
  | .zero => rfl
  | .succ l => by simp [VLevel.inst, VLevel.eval, vLevel_eval_inst_sp v ls l]
  | .max a b | .imax a b => by
    simp [VLevel.inst, VLevel.eval, vLevel_eval_inst_sp v ls a, vLevel_eval_inst_sp v ls b]
  | .param i => by
    simp only [VLevel.inst, VLevel.eval, List.getD, List.getElem?_map]; cases ls[i]? <;> rfl

private theorem vLevel_wf_inst_sp {U U' : Nat} {us' : List VLevel} (hwf : ∀ l ∈ us', l.WF U') :
    ∀ l : VLevel, l.WF U → (l.inst us').WF U'
  | .zero, _ => trivial
  | .succ l, h => vLevel_wf_inst_sp hwf l h
  | .max a b, ⟨ha, hb⟩ | .imax a b, ⟨ha, hb⟩ =>
    ⟨vLevel_wf_inst_sp hwf a ha, vLevel_wf_inst_sp hwf b hb⟩
  | .param i, _ => by
    simp only [VLevel.inst, List.getD]
    cases h : us'[i]? with
    | none => trivial
    | some l => exact hwf l (List.mem_of_getElem? h)

private theorem vLevel_inst_inst_sp (ls us' : List VLevel) :
    ∀ l : VLevel, (l.inst ls).inst us' = l.inst (ls.map (VLevel.inst us'))
  | .zero => rfl
  | .succ l => congrArg VLevel.succ (vLevel_inst_inst_sp ls us' l)
  | .max a b => by simp [VLevel.inst, vLevel_inst_inst_sp ls us' a, vLevel_inst_inst_sp ls us' b]
  | .imax a b => by simp [VLevel.inst, vLevel_inst_inst_sp ls us' a, vLevel_inst_inst_sp ls us' b]
  | .param i => by simp only [VLevel.inst, List.getD, List.getElem?_map]; cases ls[i]? <;> rfl

private theorem vExpr_instL_instL_sp (ls us' : List VLevel) :
    ∀ e : VExpr, (e.instL ls).instL us' = e.instL (ls.map (VLevel.inst us'))
  | .bvar _ => rfl
  | .sort l => congrArg VExpr.sort (vLevel_inst_inst_sp ls us' l)
  | .const c ls0 => by
    simp only [VExpr.instL, List.map_map]; congr 1
    exact List.map_congr_left fun l _ => vLevel_inst_inst_sp ls us' l
  | .app f a => by simp [VExpr.instL, vExpr_instL_instL_sp ls us' f, vExpr_instL_instL_sp ls us' a]
  | .lam A b => by simp [VExpr.instL, vExpr_instL_instL_sp ls us' A, vExpr_instL_instL_sp ls us' b]
  | .forallE A B => by
    simp [VExpr.instL, vExpr_instL_instL_sp ls us' A, vExpr_instL_instL_sp ls us' B]

private theorem vExpr_instL_lams_sp (us' : List VLevel) :
    ∀ (ts : List VExpr) (b : VExpr),
      (VExpr.lams ts b).instL us' = VExpr.lams (ts.map (VExpr.instL us')) (b.instL us')
  | [], _ => rfl
  | _ :: rs, b => by
    simp only [VExpr.lams, List.foldr_cons, List.map_cons, VExpr.instL]
    exact congrArg (VExpr.lam _) (vExpr_instL_lams_sp us' rs b)

private theorem vExpr_instL_apps_sp (us' : List VLevel) (f : VExpr) (as : List VExpr) :
    (VExpr.apps f as).instL us' = VExpr.apps (f.instL us') (as.map (VExpr.instL us')) := by
  induction as generalizing f with
  | nil => rfl
  | cons a rs ih => simp only [VExpr.apps, List.foldl_cons, List.map_cons]; exact ih (.app f a)

private theorem vExpr_hasBVar_instL_sp (us' : List VLevel) :
    ∀ (e : VExpr) (k : Nat), (e.instL us').hasBVar k = e.hasBVar k
  | .bvar _, _ => rfl
  | .sort _, _ | .const _ _, _ => rfl
  | .app f a, k => by
    simp [VExpr.instL, VExpr.hasBVar, vExpr_hasBVar_instL_sp us' f k,
      vExpr_hasBVar_instL_sp us' a k]
  | .lam A b, k | .forallE A B, k => by
    simp [VExpr.instL, VExpr.hasBVar, vExpr_hasBVar_instL_sp us' A k,
      vExpr_hasBVar_instL_sp us' _ (k + 1)]

private theorem vExpr_instL_inst_sp (us' : List VLevel) :
    ∀ (e a : VExpr) (k : Nat), (e.inst a k).instL us' = (e.instL us').inst (a.instL us') k
  | .bvar i, a, k => by
    simp only [VExpr.inst, VExpr.instL]
    split
    · rfl
    · split
      · exact VExpr.instL_liftN us' a k 0
      · rfl
  | .sort _, _, _ | .const _ _, _, _ => rfl
  | .app f x, a, k => by
    simp [VExpr.inst, VExpr.instL, vExpr_instL_inst_sp us' f a k, vExpr_instL_inst_sp us' x a k]
  | .lam A b, a, k => by
    simp [VExpr.inst, VExpr.instL, vExpr_instL_inst_sp us' A a k,
      vExpr_instL_inst_sp us' b a (k + 1)]
  | .forallE A B, a, k => by
    simp [VExpr.inst, VExpr.instL, vExpr_instL_inst_sp us' A a k,
      vExpr_instL_inst_sp us' B a (k + 1)]

private theorem vExpr_instL_closed0_sp (ls : List VLevel) :
    ∀ {e : VExpr}, e.LevelWF 0 → e.instL ls = e := by
  have hl0 : ∀ {u : VLevel}, u.WF 0 → u.inst ls = u := by
    intro u; induction u with
    | zero => intro _; rfl
    | succ _ ih => intro h; exact congrArg VLevel.succ (ih h)
    | max _ _ ih1 ih2 => intro h; simp [VLevel.inst, ih1 h.1, ih2 h.2]
    | imax _ _ ih1 ih2 => intro h; simp [VLevel.inst, ih1 h.1, ih2 h.2]
    | param i => intro h; exact False.elim (Nat.not_lt_zero i h)
  intro e; induction e with
  | bvar _ => intro _; rfl
  | sort l => intro h; exact congrArg VExpr.sort (hl0 h)
  | const _ us =>
    intro h; simp only [VExpr.instL]; congr 1
    induction us with
    | nil => rfl
    | cons l rs ih =>
      simp only [List.map_cons, hl0 (h l List.mem_cons_self),
        ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
    intro h; simp [VExpr.instL, ih1 h.1, ih2 h.2]

private theorem vExpr_liftN_add_sp :
    ∀ (e : VExpr) (n m k : Nat), (e.liftN n k).liftN m k = e.liftN (n + m) k
  | .bvar i, n, m, k => by
    by_cases hk : k ≤ i
    · simp only [VExpr.liftN, hk, ↓reduceIte, show k ≤ i + n by omega, Nat.add_assoc]
    · simp only [VExpr.liftN, hk, ↓reduceIte]
  | .sort _, _, _, _ | .const _ _, _, _, _ => rfl
  | .app f x, n, m, k => by
    simp only [VExpr.liftN, vExpr_liftN_add_sp f n m k, vExpr_liftN_add_sp x n m k]
  | .lam A b, n, m, k => by
    simp only [VExpr.liftN, vExpr_liftN_add_sp A n m k, vExpr_liftN_add_sp b n m (k + 1)]
  | .forallE A B, n, m, k => by
    simp only [VExpr.liftN, vExpr_liftN_add_sp A n m k, vExpr_liftN_add_sp B n m (k + 1)]

private theorem vExpr_liftN_1_succ_sp :
    ∀ (e : VExpr) (k : Nat), (e.liftN 1 k).liftN 1 (k + 1) = e.liftN 2 k
  | .bvar i, k => by
    by_cases hk : k ≤ i
    · simp only [VExpr.liftN, hk, ↓reduceIte, show k + 1 ≤ i + 1 by omega]
    · simp only [VExpr.liftN, hk, ↓reduceIte, show ¬ (k + 1 ≤ i) by omega]
  | .sort _, _ | .const _ _, _ => rfl
  | .app f x, k => by
    simp only [VExpr.liftN, vExpr_liftN_1_succ_sp f k, vExpr_liftN_1_succ_sp x k]
  | .lam A b, k => by
    simp only [VExpr.liftN, vExpr_liftN_1_succ_sp A k, vExpr_liftN_1_succ_sp b (k + 1)]
  | .forallE A B, k => by
    simp only [VExpr.liftN, vExpr_liftN_1_succ_sp A k, vExpr_liftN_1_succ_sp B (k + 1)]

private theorem vExpr_liftN_2_inst_1_sp :
    ∀ (e a : VExpr) (k : Nat), (e.liftN 2 k).inst a (k + 1) = e.liftN 1 k
  | .bvar i, a, k => by
    simp only [VExpr.liftN]
    by_cases hk : k ≤ i
    · simp only [hk, ↓reduceIte, VExpr.inst, show ¬ (i + 2 < k + 1) by omega,
        show ¬ (i + 2 = k + 1) by omega, ↓reduceIte]
      rfl
    · simp only [hk, ↓reduceIte, VExpr.inst, show i < k + 1 by omega, ↓reduceIte]
  | .sort _, _, _ | .const _ _, _, _ => rfl
  | .app f x, a, k => by
    simp only [VExpr.liftN, VExpr.inst, vExpr_liftN_2_inst_1_sp f a k,
      vExpr_liftN_2_inst_1_sp x a k]
  | .lam A b, a, k => by
    simp only [VExpr.liftN, VExpr.inst, vExpr_liftN_2_inst_1_sp A a k,
      vExpr_liftN_2_inst_1_sp b a (k + 1)]
  | .forallE A B, a, k => by
    simp only [VExpr.liftN, VExpr.inst, vExpr_liftN_2_inst_1_sp A a k,
      vExpr_liftN_2_inst_1_sp B a (k + 1)]

private theorem vExpr_inst_liftN_cancel_sp :
    ∀ (e a : VExpr) (k : Nat), (e.liftN 1 k).inst a k = e
  | .bvar i, a, k => by
    simp only [VExpr.liftN]
    by_cases h : k ≤ i
    · simp only [h, ↓reduceIte, VExpr.inst, show ¬ (i + 1 < k) by omega,
        show ¬ (i + 1 = k) by omega, Nat.add_sub_cancel]
    · simp only [h, ↓reduceIte, VExpr.inst, show i < k by omega]
  | .sort _, _, _ | .const _ _, _, _ => rfl
  | .app f x, a, k => by
    simp only [VExpr.liftN, VExpr.inst, vExpr_inst_liftN_cancel_sp f a k,
      vExpr_inst_liftN_cancel_sp x a k]
  | .lam A b, a, k => by
    simp only [VExpr.liftN, VExpr.inst, vExpr_inst_liftN_cancel_sp A a k,
      vExpr_inst_liftN_cancel_sp b a (k + 1)]
  | .forallE A B, a, k => by
    simp only [VExpr.liftN, VExpr.inst, vExpr_inst_liftN_cancel_sp A a k,
      vExpr_inst_liftN_cancel_sp B a (k + 1)]

private theorem trProjPeelParamsCastB_instL_sp {InBound bud env oc U U' v us'}
    (hwf : ∀ l ∈ us', l.WF U') {Γ r ps rOut}
    (h : TrProjPeelParamsCastB InBound bud env oc U
      (fun i => (us'.map (VLevel.eval v)).getD i 0) Γ r ps rOut) :
    TrProjPeelParamsCastB InBound bud env oc U' v (Γ.map (VExpr.instL us'))
      (r.instL us') (ps.map (VExpr.instL us')) (rOut.instL us') := by
  induction h with
  | nil => exact .nil
  | @cons r0 dom body p ps0 rOut0 u hBu hEq hp _ ih =>
    rw [vExpr_instL_inst_sp] at ih
    exact .cons (by rwa [vLevel_eval_inst_sp]) (isDefEqCastB_instL hwf hEq)
      (isDefEqCastB_instL hwf hp) ih

private theorem isRecProjAppCastB_instL_sp {InBound bud env oc U U' v us'}
    (hwf : ∀ l ∈ us', l.WF U') {Γ I ls params idxs e' isRec nfields curIdx s projE projTy}
    (h : IsRecProjAppCastB InBound bud env oc U
      (fun i => (us'.map (VLevel.eval v)).getD i 0) Γ I ls params idxs e' isRec nfields curIdx s
      projE projTy) :
    IsRecProjAppCastB InBound bud env oc U' v (Γ.map (VExpr.instL us')) I
      (ls.map (VLevel.inst us')) (params.map (VExpr.instL us')) (idxs.map (VExpr.instL us'))
      (e'.instL us') isRec nfields curIdx (s.inst us') (projE.instL us') (projTy.instL us') := by
  obtain ⟨rci, recLs, motive, minor, motiveDom, motiveBody, fieldTys, ihTys,
    hrc, hrecLs, hlen, hwfR, hmLen, hmEq, hBs, hmDef, hlt, hfLen, hisR, hminEq, hpEq, hpT⟩ := h
  refine ⟨rci, recLs.map (VLevel.inst us'), motive.instL us', minor.instL us',
    motiveDom.map (VExpr.instL us'), motiveBody.instL us',
    fieldTys.map (VExpr.instL us'), ihTys.map (VExpr.instL us'),
    hrc, hrecLs.elim (fun h => Or.inl (by simp [h])) (fun h => Or.inr (by simp [h])),
    by simp [hlen], fun l hl => ?_, by simp [hmLen], ?_, by rwa [vLevel_eval_inst_sp], ?_,
    hlt, by simp [hfLen], fun hr => by simp [hisR hr], ?_, ?_, isDefEqCastB_instL hwf hpT⟩
  · obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl; exact vLevel_wf_inst_sp hwf l0 (hwfR l0 hl0)
  · rw [hmEq, vExpr_instL_lams_sp]
  · have hm' := isDefEqCastB_instL hwf hmDef
    simpa [vExpr_instL_apps_sp, VExpr.instL, List.map_append] using hm'
  · rw [hminEq, vExpr_instL_lams_sp, List.map_append, List.length_map]; rfl
  · rw [hpEq, vExpr_instL_apps_sp]; simp [VExpr.instL, List.map_append]

private theorem trProjFieldsCastB_instL_sp {InBound bud env oc U U' v us'}
    (hwf : ∀ l ∈ us', l.WF U') {Γ I ls params idxs e' isRec nfields} {P1 P2 : Prop}
    (hP : P2 → P1) {r curIdx rem projE projTy}
    (h : TrProjFieldsCastB InBound bud env oc U
      (fun i => (us'.map (VLevel.eval v)).getD i 0) Γ I ls params idxs e' isRec nfields P1
      r curIdx rem projE projTy) :
    TrProjFieldsCastB InBound bud env oc U' v (Γ.map (VExpr.instL us')) I
      (ls.map (VLevel.inst us')) (params.map (VExpr.instL us')) (idxs.map (VExpr.instL us'))
      (e'.instL us') isRec nfields P2 (r.instL us') curIdx rem (projE.instL us')
      (projTy.instL us') := by
  induction h with
  | done hBu hEq hBs hDom hProp hRec =>
    exact .done (by rwa [vLevel_eval_inst_sp]) (isDefEqCastB_instL hwf hEq)
      (by rwa [vLevel_eval_inst_sp]) (isDefEqCastB_instL hwf hDom)
      (fun hp2 => isDefEqCastB_instL hwf (hProp (hP hp2))) (isRecProjAppCastB_instL_sp hwf hRec)
  | stepNonDep hBu hEq hnb _ ih =>
    rw [vExpr_instL_inst_sp] at ih
    exact .stepNonDep (by rwa [vLevel_eval_inst_sp]) (isDefEqCastB_instL hwf hEq)
      (by rwa [vExpr_hasBVar_instL_sp]) ih
  | stepDep hBu hEq hhb hBs hDom hProp hRec _ ih =>
    rw [vExpr_instL_inst_sp] at ih
    exact .stepDep (by rwa [vLevel_eval_inst_sp]) (isDefEqCastB_instL hwf hEq)
      (by rwa [vExpr_hasBVar_instL_sp]) (by rwa [vLevel_eval_inst_sp])
      (isDefEqCastB_instL hwf hDom) (fun hp2 => isDefEqCastB_instL hwf (hProp (hP hp2)))
      (isRecProjAppCastB_instL_sp hwf hRec) ih

private theorem vLCtxEntries_lookupBVar_defeq_sp {InBound bud env oc U v}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf) :
    ∀ {e1 e2 : List (Option LkName × VLocalDecl)},
      VLCtxEntriesDefEqCastB InBound bud env oc U v e1 e2 →
      ∀ {i x1}, vLCtxLookupBVar e1 i = some x1 →
        ∃ x2, vLCtxLookupBVar e2 i = some x2 ∧
          (x1 = x2 ∨ ∃ T, IsDefEqCastB InBound bud env oc U v (vLCtxToVCtx e1) x1 x2 T)
  | _, _, .nil, _, _, h => by simp [vLCtxLookupBVar] at h
  | _, _, .vlamEq htl, 0, _, h => by
    simp only [vLCtxLookupBVar, Option.some.injEq] at h; subst h
    exact ⟨.bvar 0, rfl, Or.inl rfl⟩
  | _, _, .vlamEq (ty := A) htl, j + 1, _, h => by
    simp only [vLCtxLookupBVar, Option.map_eq_some_iff] at h
    obtain ⟨y1, hy1, rfl⟩ := h
    obtain ⟨y2, hy2, hrel⟩ := vLCtxEntries_lookupBVar_defeq_sp hcl hcur htl hy1
    refine ⟨y2.liftN 1 0, by simp [vLCtxLookupBVar, hy2], ?_⟩
    rcases hrel with rfl | ⟨T, hd⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨T.liftN 1 0, hd.liftN hcl hcur (CtxLift.zero (Δ := [A]) rfl)⟩
  | _, _, .vlamConv htl _ _, 0, _, h => by
    simp only [vLCtxLookupBVar, Option.some.injEq] at h; subst h
    exact ⟨.bvar 0, rfl, Or.inl rfl⟩
  | _, _, .vlamConv (ty1 := A1) htl _ _, j + 1, _, h => by
    simp only [vLCtxLookupBVar, Option.map_eq_some_iff] at h
    obtain ⟨y1, hy1, rfl⟩ := h
    obtain ⟨y2, hy2, hrel⟩ := vLCtxEntries_lookupBVar_defeq_sp hcl hcur htl hy1
    refine ⟨y2.liftN 1 0, by simp [vLCtxLookupBVar, hy2], ?_⟩
    rcases hrel with rfl | ⟨T, hd⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨T.liftN 1 0, hd.liftN hcl hcur (CtxLift.zero (Δ := [A1]) rfl)⟩
  | _, _, .vletEq _, 0, _, h => by
    simp only [vLCtxLookupBVar, Option.some.injEq] at h; subst h
    exact ⟨_, rfl, Or.inl rfl⟩
  | _, _, .vletEq htl, j + 1, _, h => vLCtxEntries_lookupBVar_defeq_sp hcl hcur htl h
  | _, _, .vletConv _ hd, 0, _, h => by
    simp only [vLCtxLookupBVar, Option.some.injEq] at h; subst h
    exact ⟨_, rfl, Or.inr ⟨_, hd⟩⟩
  | _, _, .vletConv htl _, j + 1, _, h => vLCtxEntries_lookupBVar_defeq_sp hcl hcur htl h

private theorem vLCtxEntries_lookupFVar_defeq_sp {InBound bud env oc U v}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf) :
    ∀ {e1 e2 : List (Option LkName × VLocalDecl)},
      VLCtxEntriesDefEqCastB InBound bud env oc U v e1 e2 →
      ∀ {id x1}, vLCtxLookupFVar e1 id = some x1 →
        ∃ x2, vLCtxLookupFVar e2 id = some x2 ∧
          (x1 = x2 ∨ ∃ T, IsDefEqCastB InBound bud env oc U v (vLCtxToVCtx e1) x1 x2 T)
  | _, _, .nil, _, _, h => by simp [vLCtxLookupFVar] at h
  | _, _, .vlamEq (fv? := none) (ty := A) htl, id, _, h => by
    simp only [vLCtxLookupFVar, Option.map_eq_some_iff] at h
    obtain ⟨y1, hy1, rfl⟩ := h
    obtain ⟨y2, hy2, hrel⟩ := vLCtxEntries_lookupFVar_defeq_sp hcl hcur htl hy1
    refine ⟨y2.liftN 1 0, by simp [vLCtxLookupFVar, hy2], ?_⟩
    rcases hrel with rfl | ⟨T, hd⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨T.liftN 1 0, hd.liftN hcl hcur (CtxLift.zero (Δ := [A]) rfl)⟩
  | _, _, .vlamEq (fv? := some fv) (ty := A) htl, id, _, h => by
    simp only [vLCtxLookupFVar] at h ⊢
    by_cases heq : (fv == id) = true
    · rw [ite_eq_left heq] at h ⊢; injection h with hEq; subst hEq; exact ⟨.bvar 0, rfl, Or.inl rfl⟩
    · rw [ite_eq_right heq] at h ⊢; simp only [Option.map_eq_some_iff] at h
      obtain ⟨y1, hy1, rfl⟩ := h
      obtain ⟨y2, hy2, hrel⟩ := vLCtxEntries_lookupFVar_defeq_sp hcl hcur htl hy1
      refine ⟨y2.liftN 1 0, by simp [hy2], ?_⟩
      rcases hrel with rfl | ⟨T, hd⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨T.liftN 1 0, hd.liftN hcl hcur (CtxLift.zero (Δ := [A]) rfl)⟩
  | _, _, .vlamConv (fv? := none) (ty1 := A1) htl _ _, id, _, h => by
    simp only [vLCtxLookupFVar, Option.map_eq_some_iff] at h
    obtain ⟨y1, hy1, rfl⟩ := h
    obtain ⟨y2, hy2, hrel⟩ := vLCtxEntries_lookupFVar_defeq_sp hcl hcur htl hy1
    refine ⟨y2.liftN 1 0, by simp [vLCtxLookupFVar, hy2], ?_⟩
    rcases hrel with rfl | ⟨T, hd⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨T.liftN 1 0, hd.liftN hcl hcur (CtxLift.zero (Δ := [A1]) rfl)⟩
  | _, _, .vlamConv (fv? := some fv) (ty1 := A1) htl _ _, id, _, h => by
    simp only [vLCtxLookupFVar] at h ⊢
    by_cases heq : (fv == id) = true
    · rw [ite_eq_left heq] at h ⊢; injection h with hEq; subst hEq; exact ⟨.bvar 0, rfl, Or.inl rfl⟩
    · rw [ite_eq_right heq] at h ⊢; simp only [Option.map_eq_some_iff] at h
      obtain ⟨y1, hy1, rfl⟩ := h
      obtain ⟨y2, hy2, hrel⟩ := vLCtxEntries_lookupFVar_defeq_sp hcl hcur htl hy1
      refine ⟨y2.liftN 1 0, by simp [hy2], ?_⟩
      rcases hrel with rfl | ⟨T, hd⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨T.liftN 1 0, hd.liftN hcl hcur (CtxLift.zero (Δ := [A1]) rfl)⟩
  | _, _, .vletEq (fv? := none) htl, id, _, h =>
    vLCtxEntries_lookupFVar_defeq_sp hcl hcur htl h
  | _, _, .vletEq (fv? := some fv) htl, id, _, h => by
    simp only [vLCtxLookupFVar] at h ⊢
    by_cases heq : (fv == id) = true
    · rw [ite_eq_left heq] at h ⊢; injection h with hEq; subst hEq; exact ⟨_, rfl, Or.inl rfl⟩
    · rw [ite_eq_right heq] at h ⊢; exact vLCtxEntries_lookupFVar_defeq_sp hcl hcur htl h
  | _, _, .vletConv (fv? := none) htl _, id, _, h =>
    vLCtxEntries_lookupFVar_defeq_sp hcl hcur htl h
  | _, _, .vletConv (fv? := some fv) htl hd, id, _, h => by
    simp only [vLCtxLookupFVar] at h ⊢
    by_cases heq : (fv == id) = true
    · rw [ite_eq_left heq] at h ⊢; injection h with hEq; subst hEq; exact ⟨_, rfl, Or.inr ⟨_, hd⟩⟩
    · rw [ite_eq_right heq] at h ⊢; exact vLCtxEntries_lookupFVar_defeq_sp hcl hcur htl h

public section

/-! ## 1. Canonical 1-Field Non-Rec Structure Spec, `mkStructProj`, & `structEta` (`0` CR!) -/

/-- Exact signature of a 0-parameter, 0-index, 1-field, non-recursive `Sort 1` structure
`(I, C, F)` in `env` (covering `String`, `ByteArray`, and any 1-field `Sort 1` struct!), including
its synthesized `structEta` `VDefEq` and `projRed` `VDefEq`! -/
@[expose] def IsNonRec1FieldStructInEnv (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (I C : VName) (F : VExpr) : Prop :=
  F.WF 0 0 ∧
  env.constants I = some ⟨0, .sort (.succ .zero)⟩ ∧
  env.constants C = some ⟨0, .forallE F (.const I [])⟩ ∧
  env.constants I.mkRec = some ⟨1,
    .forallE (.forallE (.const I []) (.sort (.param 0)))
      (.forallE (.forallE F (.app (.bvar 1) (.app (.const C []) (.bvar 0))))
        (.forallE (.const I []) (.app (.bvar 2) (.bvar 0))))⟩ ∧
  bud.okConst I [] ∧ bud.okConst C [] ∧
  bud.okConst I.mkRec [1] ∧
  (∀ u : Nat, bud.okConst I.mkRec [u] → InBound u) ∧
  HasTypeCastB InBound bud env oc 0 (fun _ => 0) [] F (.sort (.succ .zero)) ∧
  env.HasType 0 [] F (.sort (.succ .zero)) ∧
  oc I 0 0 1 0 0 ∧
  (let projE (sE : VExpr) : VExpr :=
    .app (.app (.app (.const I.mkRec [.succ .zero]) (.lam (.const I []) F))
      (.lam F (.bvar 0))) sE
   let etaDf : VDefEq :=
    ⟨0, .lam (.const I []) (.bvar 0), .lam (.const I []) (.app (.const C []) (projE (.bvar 0))),
      .forallE (.const I []) (.const I [])⟩
   let projDf : VDefEq :=
    ⟨0, .lam F (projE (.app (.const C []) (.bvar 0))), .lam F (.bvar 0), .forallE F F⟩
   env.defeqs etaDf ∧ bud.okDefEq etaDf [] ∧ env.defeqs projDf ∧ bud.okDefEq projDf [])

/-- Environment-wide characterization: every field-bearing 1-ctor inductive in `lkenv` is a
0-param 0-index 1-field non-recursive `Sort 1` struct (`String`, `ByteArray`, etc.)! -/
@[expose] def AllFieldStructsNonRec1Field (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) : Prop :=
  ∀ {sn iv cNm cv},
    lkenv.find? sn = some (.inductInfo iv) → iv.ctors = [cNm] →
    lkenv.find? cNm = some (.ctorInfo cv) → 0 < cv.numFields →
    iv.isRec = false ∧ iv.numParams = 0 ∧ iv.numIndices = 0 ∧ cv.numFields = 1 ∧
    ∃ F, IsNonRec1FieldStructInEnv InBound bud env oc (lkNameToVName sn) (lkNameToVName cNm) F

/-- Exact syntactic form of `mkStructProj` for a 0-param 1-field `Sort 1` structure. -/
theorem mkStructProj_nonRec1Field_eq (I : VName) {F : VExpr} (hFWf : F.WF 0 0) (e' : VExpr) :
    mkStructProj I [F] [.succ .zero] [] [] e' 0 =
      .app (.app (.app (.const I.mkRec [.succ .zero]) (.lam (.const I []) F))
        (.lam F (.bvar 0))) e' := by
  have hFL : F.instL [] = F := vExpr_instL_closed0_sp [] hFWf.1
  simp [mkStructProj, mkStructProjs, VExpr.apps, VExpr.lams, VExpr.bvars, VExpr.instList,
    VLevel.inst, hFL]

private theorem isNonRec1Field_F_hasType {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {I C : VName} {F : VExpr}
    (hcl : env.Closed)
    (hcur : ∀ {I0 np ni nf nrecs curIdx}, oc I0 np ni nf nrecs curIdx → curIdx < nf)
    (hSt : IsNonRec1FieldStructInEnv InBound bud env oc I C F)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} :
    HasTypeCastB InBound bud env oc U v Γ F (.sort (.succ .zero)) := by
  have hFInstL : F.instL [] = F := vExpr_instL_closed0_sp [] hSt.1.1
  have h0 : HasTypeCastB InBound bud env oc 0 v [] F (.sort (.succ .zero)) := by
    have h1 := isDefEqCastB_instL (U' := 0) (v := v) (ls := []) (by simp) hSt.2.2.2.2.2.2.2.2.1
    simpa [HasTypeCastB, VExpr.instL, VLevel.inst, hFInstL] using h1
  exact hasTypeCastB_lift_closed0 hcl hcur h0 trivial

/-- **Unconditional 19-Rule Custom-Motive Projection Typing (`0` CR, `0` `CtxWf`!)**:
for ANY 0-param 1-field non-recursive `Sort 1` structure `(I, C, F)` and ANY `dom` with
`IsDefEqCastB ... F dom (.sort s)`, builds the canonical recursor projection `projE` and proves
BOTH `HasTypeCastB ... projE dom` AND `IsRecProjAppCastB`! -/
theorem mkStructProj_nonRec1Field_hasTypeCastB_at {InBound : Nat → Prop} {bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {I C : VName} {F : VExpr}
    (hIB : InBoundWf InBound) (hcl : env.Closed)
    (hcur : ∀ {I0 np ni nf nrecs curIdx}, oc I0 np ni nf nrecs curIdx → curIdx < nf)
    (hSt : IsNonRec1FieldStructInEnv InBound bud env oc I C F)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e' dom : VExpr} {s : VLevel}
    (hsWf : s.WF U) (hBs : InBound (s.eval v))
    (hOkRecS : bud.okConst I.mkRec [s.eval v])
    (heT : HasTypeCastB InBound bud env oc U v Γ e' (.const I []))
    (hDomT : HasTypeCastB InBound bud env oc U v Γ dom (.sort s))
    (hFDom : IsDefEqCastB InBound bud env oc U v Γ F dom (.sort s)) :
    let motive : VExpr := .lam (.const I []) (dom.liftN 1 0)
    let minor : VExpr := .lam F (.bvar 0)
    let projE : VExpr := .app (.app (.app (.const I.mkRec [s]) motive) minor) e'
    HasTypeCastB InBound bud env oc U v Γ projE dom ∧
    IsRecProjAppCastB InBound bud env oc U v Γ I [] [] [] e' false 1 0 s projE dom := by
  intro motive minor projE
  have hSt0 := hSt
  obtain ⟨hFWf, hIC, hCC, hRC, hOkI, hOkC, _, _, _, _, _, _⟩ := hSt
  have hFLift : ∀ n k, F.liftN n k = F := fun n k =>
    VExpr.liftN_closed (VExpr.closedN_mono (Nat.zero_le k) hFWf.2)
  have hFInst : ∀ a k, F.inst a k = F := fun a k =>
    VExpr.inst_closed (VExpr.closedN_mono (Nat.zero_le k) hFWf.2)
  have hFInstL : ∀ ls, F.instL ls = F := fun ls => vExpr_instL_closed0_sp ls hFWf.1
  have hB1 : InBound (VLevel.eval v (.succ .zero)) := hIB.2.1
  have hIT : ∀ (Δ : List VExpr),
      HasTypeCastB InBound bud env oc U v Δ (.const I []) (.sort (.succ .zero)) := fun Δ =>
    .constDF hIC rfl rfl (by simp) (by simp) .nil hOkI
  have hCT : ∀ (Δ : List VExpr),
      HasTypeCastB InBound bud env oc U v Δ (.const C []) (.forallE F (.const I [])) := fun Δ => by
    simpa [HasTypeCastB, VExpr.instL, hFInstL] using
      IsDefEqCastB.constDF (InBound := InBound) (bud := bud) (oneCtor := oc) (U := U) (v := v)
        (Γ := Δ) hCC rfl rfl (by simp) (by simp) .nil hOkC
  have hFT : ∀ (Δ : List VExpr),
      HasTypeCastB InBound bud env oc U v Δ F (.sort (.succ .zero)) := fun Δ =>
    isNonRec1Field_F_hasType hcl hcur hSt0
  have hRecT : HasTypeCastB InBound bud env oc U v Γ (.const I.mkRec [s])
      (.forallE (.forallE (.const I []) (.sort s))
        (.forallE (.forallE F (.app (.bvar 1) (.app (.const C []) (.bvar 0))))
          (.forallE (.const I []) (.app (.bvar 2) (.bvar 0))))) := by
    have hwfS : ∀ l ∈ ([s] : List VLevel), l.WF U := by simp [hsWf]
    have h0 := IsDefEqCastB.constDF (InBound := InBound) (bud := bud) (oneCtor := oc)
      (U := U) (v := v) (Γ := Γ) hRC rfl rfl hwfS hwfS (VLevel.listEquiv_refl _) hOkRecS
    simpa [HasTypeCastB, VExpr.instL, VLevel.inst, hFInstL] using h0
  have hDomL1 : HasTypeCastB InBound bud env oc U v (.const I [] :: Γ) (dom.liftN 1 0)
      (.sort s) := by
    have h0 := hDomT.liftN hcl hcur (CtxLift.zero (Δ := [.const I []]) rfl)
    simpa [HasTypeCastB, VExpr.liftN] using h0
  have hMotT : HasTypeCastB InBound bud env oc U v Γ motive (.forallE (.const I []) (.sort s)) :=
    .lamDF hB1 (hIT Γ) hDomL1
  have hMotApp : ∀ (Δ : List VExpr) (x : VExpr),
      HasTypeCastB InBound bud env oc U v (Δ ++ Γ) x (.const I []) →
      IsDefEqCastB InBound bud env oc U v (Δ ++ Γ)
        (.app (.lam (.const I []) (dom.liftN (Δ.length + 1) 0)) x) (dom.liftN Δ.length 0)
        (.sort s) := by
    intro Δ x hx
    have hDomD : HasTypeCastB InBound bud env oc U v (.const I [] :: (Δ ++ Γ))
        (dom.liftN (Δ.length + 1) 0) (.sort s) := by
      have h0 := hDomT.liftN hcl hcur (CtxLift.zero (Δ := .const I [] :: Δ) rfl)
      simpa [HasTypeCastB, VExpr.liftN, List.length_cons, Nat.add_comm] using h0
    have hb := IsDefEqCastB.beta hB1 (hIT (Δ ++ Γ)) hDomD hx
    have hcan : (dom.liftN (Δ.length + 1) 0).inst x 0 = dom.liftN Δ.length 0 := by
      rw [← vExpr_liftN_add_sp dom Δ.length 1 0, vExpr_inst_liftN_cancel_sp]
    simpa [VExpr.inst, hcan] using hb
  have hRec1 : HasTypeCastB InBound bud env oc U v Γ (.app (.const I.mkRec [s]) motive)
      (.forallE (.forallE F (.app (motive.liftN 1 0) (.app (.const C []) (.bvar 0))))
        (.forallE (.const I []) (.app (motive.liftN 2 0) (.bvar 0)))) := by
    have h0 := IsDefEqCastB.appDF hRecT hMotT
    simpa [HasTypeCastB, VExpr.inst, hFInst, VExpr.liftN_zero] using h0
  have hMinT : HasTypeCastB InBound bud env oc U v Γ minor
      (.forallE F (.app (motive.liftN 1 0) (.app (.const C []) (.bvar 0)))) := by
    have hbv0 : HasTypeCastB InBound bud env oc U v (F :: Γ) (.bvar 0) F := by
      have hl : VLookup (F :: Γ) 0 (F.liftN 1 0) := .zero
      simpa [HasTypeCastB, hFLift] using
        IsDefEqCastB.bvar (InBound := InBound) (bud := bud) (env := env) (oneCtor := oc)
          (U := U) (v := v) hl
    have hCx : HasTypeCastB InBound bud env oc U v (F :: Γ) (.app (.const C []) (.bvar 0))
        (.const I []) := by
      simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.appDF (hCT (F :: Γ)) hbv0
    have hMotLift : motive.liftN 1 0 = .lam (.const I []) (dom.liftN 2 0) := by
      simp only [motive, VExpr.liftN]
      congr 1; exact vExpr_liftN_1_succ_sp dom 0
    have hBetaC : IsDefEqCastB InBound bud env oc U v (F :: Γ)
        (.app (motive.liftN 1 0) (.app (.const C []) (.bvar 0))) (dom.liftN 1 0) (.sort s) := by
      rw [hMotLift]; exact hMotApp [F] (.app (.const C []) (.bvar 0)) hCx
    have hFDomL : IsDefEqCastB InBound bud env oc U v (F :: Γ) F (dom.liftN 1 0) (.sort s) := by
      have h0 := hFDom.liftN hcl hcur (CtxLift.zero (Δ := [F]) rfl)
      simpa [hFLift, VExpr.liftN] using h0
    exact .lamDF hB1 (hFT Γ) (.defeq hBs (.trans hFDomL (.symm hBetaC)) hbv0)
  have hRec2 : HasTypeCastB InBound bud env oc U v Γ
      (.app (.app (.const I.mkRec [s]) motive) minor)
      (.forallE (.const I []) (.app (motive.liftN 1 0) (.bvar 0))) := by
    have h0 := IsDefEqCastB.appDF hRec1 hMinT
    simpa [HasTypeCastB, VExpr.inst, vExpr_liftN_2_inst_1_sp] using h0
  have hRec3 : HasTypeCastB InBound bud env oc U v Γ projE (.app motive e') := by
    have h0 := IsDefEqCastB.appDF hRec2 heT
    simpa [HasTypeCastB, VExpr.inst, VExpr.liftN_zero, vExpr_inst_liftN_cancel_sp] using h0
  have hMotE : IsDefEqCastB InBound bud env oc U v Γ (.app motive e') dom (.sort s) := by
    have h0 := hMotApp [] e' heT
    simpa [motive, VExpr.liftN_zero] using h0
  have hProjT : HasTypeCastB InBound bud env oc U v Γ projE dom := .defeq hBs hMotE hRec3
  refine ⟨hProjT, ⟨⟨1, _⟩, [s], motive, minor, [.const I []], dom.liftN 1 0, [F], [],
    hRC, Or.inl rfl, rfl, by simp [hsWf], rfl, rfl, hBs, by simpa [VExpr.apps] using hMotE,
    Nat.zero_lt_one, rfl, fun _ => rfl, rfl, rfl, hProjT⟩⟩

/-- **Unconditional 19-Rule `mkStructProj` Typing (`0` CR, `0` `CtxWf`!)** at `F` (`s = 1`). -/
theorem mkStructProj_nonRec1Field_hasTypeCastB {InBound : Nat → Prop} {bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {I C : VName} {F : VExpr}
    (hIB : InBoundWf InBound) (hcl : env.Closed)
    (hcur : ∀ {I0 np ni nf nrecs curIdx}, oc I0 np ni nf nrecs curIdx → curIdx < nf)
    (hSt : IsNonRec1FieldStructInEnv InBound bud env oc I C F)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e' : VExpr}
    (heT : HasTypeCastB InBound bud env oc U v Γ e' (.const I [])) :
    HasTypeCastB InBound bud env oc U v Γ (mkStructProj I [F] [.succ .zero] [] [] e' 0) F ∧
    IsRecProjAppCastB InBound bud env oc U v Γ I [] [] [] e' false 1 0 (.succ .zero)
      (mkStructProj I [F] [.succ .zero] [] [] e' 0) F := by
  have hFLift : F.liftN 1 0 = F := VExpr.liftN_closed hSt.1.2
  have hFT : HasTypeCastB InBound bud env oc U v Γ F (.sort (.succ .zero)) :=
    isNonRec1Field_F_hasType hcl hcur hSt
  have hRes := mkStructProj_nonRec1Field_hasTypeCastB_at hIB hcl hcur hSt (s := .succ .zero)
    trivial hIB.2.1 hSt.2.2.2.2.2.2.1 heT hFT hFT
  rw [mkStructProj_nonRec1Field_eq I hSt.1 e']
  simpa [hFLift] using hRes

/-- **Unconditional 19-Rule Struct-Eta Equation (`0` CR, `0` `CtxWf`!)**:
for ANY 0-param 1-field non-recursive `Sort 1` struct `(I, C, F)` and ANY `e' : I`, directly
proves `e' ≡ C (mkStructProj I [F] [1] [] [] e' 0) : I` via `structEtaDefEq?` + direct `.beta`! -/
theorem structEta_eq_nonRec1Field {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {I C : VName} {F : VExpr}
    (hIB : InBoundWf InBound) (hcl : env.Closed)
    (hcur : ∀ {I0 np ni nf nrecs curIdx}, oc I0 np ni nf nrecs curIdx → curIdx < nf)
    (hSt : IsNonRec1FieldStructInEnv InBound bud env oc I C F)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e' : VExpr}
    (heT : HasTypeCastB InBound bud env oc U v Γ e' (.const I [])) :
    IsDefEqCastB InBound bud env oc U v Γ e'
      (.app (.const C []) (mkStructProj I [F] [.succ .zero] [] [] e' 0)) (.const I []) := by
  have hSt0 := hSt
  obtain ⟨hFWf, hIC, hCC, _, hOkI, hOkC, _, _, _, _, _, hEtaDf, hOkEta, _, _⟩ := hSt
  have hFInst : ∀ a k, F.inst a k = F := fun a k =>
    VExpr.inst_closed (VExpr.closedN_mono (Nat.zero_le k) hFWf.2)
  have hFInstL : ∀ ls, F.instL ls = F := fun ls => vExpr_instL_closed0_sp ls hFWf.1
  have hB1 : InBound (VLevel.eval v (.succ .zero)) := hIB.2.1
  have hIT : HasTypeCastB InBound bud env oc U v Γ (.const I []) (.sort (.succ .zero)) :=
    .constDF hIC rfl rfl (by simp) (by simp) .nil hOkI
  have hCT1 : HasTypeCastB InBound bud env oc U v (.const I [] :: Γ) (.const C [])
      (.forallE F (.const I [])) := by
    simpa [HasTypeCastB, VExpr.instL, hFInstL] using
      IsDefEqCastB.constDF (InBound := InBound) (bud := bud) (oneCtor := oc) (U := U) (v := v)
        (Γ := .const I [] :: Γ) hCC rfl rfl (by simp) (by simp) .nil hOkC
  let proj0 (sE : VExpr) : VExpr :=
    .app (.app (.app (.const I.mkRec [.succ .zero]) (.lam (.const I []) F))
      (.lam F (.bvar 0))) sE
  have hEx0 : IsDefEqCastB InBound bud env oc U v Γ
      (.lam (.const I []) (.bvar 0))
      (.lam (.const I []) (.app (.const C []) (proj0 (.bvar 0))))
      (.forallE (.const I []) (.const I [])) := by
    have h0 := IsDefEqCastB.extra (InBound := InBound) (bud := bud) (oneCtor := oc) (U := U)
      (v := v) (Γ := Γ) (ls := []) hEtaDf rfl (by simp) hOkEta
    simpa [VExpr.instL, VLevel.inst, hFInstL, proj0] using h0
  have hApp : IsDefEqCastB InBound bud env oc U v Γ
      (.app (.lam (.const I []) (.bvar 0)) e')
      (.app (.lam (.const I []) (.app (.const C []) (proj0 (.bvar 0)))) e') (.const I []) := by
    simpa [VExpr.inst] using IsDefEqCastB.appDF hEx0 heT
  have hbv0 : HasTypeCastB InBound bud env oc U v (.const I [] :: Γ) (.bvar 0) (.const I []) := by
    have hl : VLookup (.const I [] :: Γ) 0 ((VExpr.const I []).liftN 1 0) := .zero
    simpa [HasTypeCastB, VExpr.liftN] using
      IsDefEqCastB.bvar (InBound := InBound) (bud := bud) (env := env) (oneCtor := oc)
        (U := U) (v := v) hl
  have hBetaL : IsDefEqCastB InBound bud env oc U v Γ
      (.app (.lam (.const I []) (.bvar 0)) e') e' (.const I []) := by
    simpa [VExpr.inst, VExpr.liftN_zero] using IsDefEqCastB.beta hB1 hIT hbv0 heT
  have hProjBv0 : HasTypeCastB InBound bud env oc U v (.const I [] :: Γ) (proj0 (.bvar 0)) F := by
    have h0 := (mkStructProj_nonRec1Field_hasTypeCastB hIB hcl hcur hSt0 hbv0).1
    rwa [mkStructProj_nonRec1Field_eq I hFWf (.bvar 0)] at h0
  have hRhsBodyT : HasTypeCastB InBound bud env oc U v (.const I [] :: Γ)
      (.app (.const C []) (proj0 (.bvar 0))) (.const I []) := by
    simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.appDF hCT1 hProjBv0
  have hBetaR : IsDefEqCastB InBound bud env oc U v Γ
      (.app (.lam (.const I []) (.app (.const C []) (proj0 (.bvar 0)))) e')
      (.app (.const C []) (proj0 e')) (.const I []) := by
    have h0 := IsDefEqCastB.beta hB1 hIT hRhsBodyT heT
    simpa [VExpr.inst, VExpr.liftN_zero, proj0, hFInst] using h0
  rw [mkStructProj_nonRec1Field_eq I hFWf e']
  exact .trans (.symm hBetaL) (.trans hApp hBetaR)

/-- **Unconditional 19-Rule Projection-Reduction Equation (`0` CR, `0` `CtxWf`!)**:
`mkStructProj I [F] [1] [] [] (C x) 0 ≡ x : F` directly from `projRedDefEqs` + direct `.beta`! -/
theorem projRed_eq_nonRec1Field {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {I C : VName} {F : VExpr}
    (hIB : InBoundWf InBound) (hcl : env.Closed)
    (hcur : ∀ {I0 np ni nf nrecs curIdx}, oc I0 np ni nf nrecs curIdx → curIdx < nf)
    (hSt : IsNonRec1FieldStructInEnv InBound bud env oc I C F)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {x : VExpr}
    (hxT : HasTypeCastB InBound bud env oc U v Γ x F) :
    IsDefEqCastB InBound bud env oc U v Γ
      (mkStructProj I [F] [.succ .zero] [] [] (.app (.const C []) x) 0) x F := by
  have hSt0 := hSt
  obtain ⟨hFWf, _, hCC, _, _, hOkC, _, _, _, _, _, _, _, hProjDf, hOkProj⟩ := hSt
  have hFLift : ∀ n k, F.liftN n k = F := fun n k =>
    VExpr.liftN_closed (VExpr.closedN_mono (Nat.zero_le k) hFWf.2)
  have hFInst : ∀ a k, F.inst a k = F := fun a k =>
    VExpr.inst_closed (VExpr.closedN_mono (Nat.zero_le k) hFWf.2)
  have hFInstL : ∀ ls, F.instL ls = F := fun ls => vExpr_instL_closed0_sp ls hFWf.1
  have hB1 : InBound (VLevel.eval v (.succ .zero)) := hIB.2.1
  have hFT : HasTypeCastB InBound bud env oc U v Γ F (.sort (.succ .zero)) :=
    isNonRec1Field_F_hasType hcl hcur hSt0
  have hCT1 : HasTypeCastB InBound bud env oc U v (F :: Γ) (.const C [])
      (.forallE F (.const I [])) := by
    simpa [HasTypeCastB, VExpr.instL, hFInstL] using
      IsDefEqCastB.constDF (InBound := InBound) (bud := bud) (oneCtor := oc) (U := U) (v := v)
        (Γ := F :: Γ) hCC rfl rfl (by simp) (by simp) .nil hOkC
  let proj0 (sE : VExpr) : VExpr :=
    .app (.app (.app (.const I.mkRec [.succ .zero]) (.lam (.const I []) F))
      (.lam F (.bvar 0))) sE
  have hEx0 : IsDefEqCastB InBound bud env oc U v Γ
      (.lam F (proj0 (.app (.const C []) (.bvar 0)))) (.lam F (.bvar 0)) (.forallE F F) := by
    have h0 := IsDefEqCastB.extra (InBound := InBound) (bud := bud) (oneCtor := oc) (U := U)
      (v := v) (Γ := Γ) (ls := []) hProjDf rfl (by simp) hOkProj
    simpa [VExpr.instL, VLevel.inst, hFInstL, proj0] using h0
  have hApp : IsDefEqCastB InBound bud env oc U v Γ
      (.app (.lam F (proj0 (.app (.const C []) (.bvar 0)))) x)
      (.app (.lam F (.bvar 0)) x) F := by
    simpa [VExpr.inst, hFInst] using IsDefEqCastB.appDF hEx0 hxT
  have hbv0 : HasTypeCastB InBound bud env oc U v (F :: Γ) (.bvar 0) F := by
    have hl : VLookup (F :: Γ) 0 (F.liftN 1 0) := .zero
    simpa [HasTypeCastB, hFLift] using
      IsDefEqCastB.bvar (InBound := InBound) (bud := bud) (env := env) (oneCtor := oc)
        (U := U) (v := v) hl
  have hCx : HasTypeCastB InBound bud env oc U v (F :: Γ) (.app (.const C []) (.bvar 0))
      (.const I []) := by
    simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.appDF hCT1 hbv0
  have hLhsBodyT : HasTypeCastB InBound bud env oc U v (F :: Γ)
      (proj0 (.app (.const C []) (.bvar 0))) F := by
    have h0 := (mkStructProj_nonRec1Field_hasTypeCastB hIB hcl hcur hSt0 hCx).1
    rwa [mkStructProj_nonRec1Field_eq I hFWf _] at h0
  have hBetaL : IsDefEqCastB InBound bud env oc U v Γ
      (.app (.lam F (proj0 (.app (.const C []) (.bvar 0)))) x)
      (proj0 (.app (.const C []) x)) F := by
    have h0 := IsDefEqCastB.beta hB1 hFT hLhsBodyT hxT
    simpa [VExpr.inst, VExpr.liftN_zero, proj0, hFInst] using h0
  have hBetaR : IsDefEqCastB InBound bud env oc U v Γ (.app (.lam F (.bvar 0)) x) x F := by
    simpa [VExpr.inst, VExpr.liftN_zero, hFInst] using IsDefEqCastB.beta hB1 hFT hbv0 hxT
  rw [mkStructProj_nonRec1Field_eq I hFWf _]
  exact .trans (.symm hBetaL) (.trans hApp hBetaR)

/-- **Unconditional 13-Rule `TrProj` Construction for `mkStructProj` (`0` CR!)**. -/
theorem mkStructProj_nonRec1Field_trProj {InBound : Nat → Prop} {bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {sn cNm : LkName} {iv : LkInductiveVal} {cv : LkConstructorVal} {I C : VName} {F : VExpr}
    (hcl : env.Closed)
    (hSt : IsNonRec1FieldStructInEnv InBound bud env oc I C F)
    (hFindI : lkenv.find? sn = some (.inductInfo iv)) (hCtors : iv.ctors = [cNm])
    (hFindC : lkenv.find? cNm = some (.ctorInfo cv)) (hInd : cv.induct = sn)
    (hNp : iv.numParams = 0) (hNi : iv.numIndices = 0) (_hRec : iv.isRec = false)
    (hCvNp : cv.numParams = 0) (hCvNf : cv.numFields = 1)
    (hINm : lkNameToVName sn = I) (hCNm : lkNameToVName cNm = C)
    {U : Nat} {Γ : List VExpr} {e' : VExpr}
    (heT13 : env.HasType U Γ e' (.const I [])) :
    TrProj env lkenv U Γ sn 0 e' (.const I [])
      (mkStructProj I [F] [.succ .zero] [] [] e' 0) F := by
  obtain ⟨hFWf, hIC, hCC, hRC, _, _, _, _, _, hFT13_0, _, _⟩ := hSt
  have hFLift : ∀ n k, F.liftN n k = F := fun n k =>
    VExpr.liftN_closed (VExpr.closedN_mono (Nat.zero_le k) hFWf.2)
  have hFInst : ∀ a k, F.inst a k = F := fun a k =>
    VExpr.inst_closed (VExpr.closedN_mono (Nat.zero_le k) hFWf.2)
  have hFInstL : ∀ ls, F.instL ls = F := fun ls => vExpr_instL_closed0_sp ls hFWf.1
  have hIT13 : ∀ Δ, env.HasType U Δ (.const I []) (.sort (.succ .zero)) := fun Δ =>
    .constDF hIC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
  have hCT13 : ∀ Δ, env.HasType U Δ (.const C []) (.forallE F (.const I [])) := fun Δ => by
    simpa [VEnv.HasType, VExpr.instL, hFInstL] using
      VEnv.IsDefEq.constDF (env := env) (U := U) (Γ := Δ) hCC rfl rfl (by simp) (by simp) .nil
  have hFT13 : ∀ Δ, env.HasType U Δ F (.sort (.succ .zero)) := fun Δ => by
    have hm : env.HasType U [] F (.sort (.succ .zero)) := by
      have h1 := VEnv.IsDefEq.instL (U' := U) (ls := []) (by simp) hFT13_0
      simpa [VEnv.HasType, VExpr.instL, VLevel.inst, hFInstL] using h1
    have hw := VEnv.IsDefEq.liftN hcl (CtxLift.zero (Δ := Δ) rfl) hm
    simpa [VEnv.HasType, List.append_nil, hFLift, VExpr.liftN] using hw
  let motive : VExpr := .lam (.const I []) F
  let minor : VExpr := .lam F (.bvar 0)
  let projE : VExpr := .app (.app (.app (.const I.mkRec [.succ .zero]) motive) minor) e'
  have hMotT : env.HasType U Γ motive (.forallE (.const I []) (.sort (.succ .zero))) :=
    .lamDF (hIT13 Γ) (hFT13 (.const I [] :: Γ))
  have hRecT : env.HasType U Γ (.const I.mkRec [.succ .zero])
      (.forallE (.forallE (.const I []) (.sort (.succ .zero)))
        (.forallE (.forallE F (.app (.bvar 1) (.app (.const C []) (.bvar 0))))
          (.forallE (.const I []) (.app (.bvar 2) (.bvar 0))))) := by
    have hwf1 : ∀ l ∈ ([VLevel.succ .zero] : List VLevel), l.WF U := by simp [VLevel.WF]
    have h0 := VEnv.IsDefEq.constDF (env := env) (U := U) (Γ := Γ) (ls1 := [.succ .zero])
      (ls2 := [.succ .zero]) hRC rfl rfl hwf1 hwf1 (VLevel.listEquiv_refl _)
    simpa [VEnv.HasType, VExpr.instL, VLevel.inst, hFInstL] using h0
  have hRec1 : env.HasType U Γ (.app (.const I.mkRec [.succ .zero]) motive)
      (.forallE (.forallE F (.app motive (.app (.const C []) (.bvar 0))))
        (.forallE (.const I []) (.app motive (.bvar 0)))) := by
    have h0 := VEnv.IsDefEq.appDF hRecT hMotT
    simpa [VEnv.HasType, VExpr.inst, motive, hFInst, hFLift, VExpr.liftN] using h0
  have hMinT : env.HasType U Γ minor
      (.forallE F (.app motive (.app (.const C []) (.bvar 0)))) := by
    have hbv0 : env.HasType U (F :: Γ) (.bvar 0) F := by
      have hl : VLookup (F :: Γ) 0 (F.liftN 1 0) := .zero
      simpa [VEnv.HasType, hFLift] using VEnv.IsDefEq.bvar (env := env) (U := U) hl
    have hCx : env.HasType U (F :: Γ) (.app (.const C []) (.bvar 0)) (.const I []) := by
      simpa [VEnv.HasType, VExpr.inst] using VEnv.IsDefEq.appDF (hCT13 (F :: Γ)) hbv0
    have hBetaC : env.IsDefEq U (F :: Γ) (.app motive (.app (.const C []) (.bvar 0))) F
        (.sort (.succ .zero)) := by
      simpa [motive, VExpr.inst, hFInst] using
        VEnv.IsDefEq.beta (hIT13 (F :: Γ)) (hFT13 (.const I [] :: F :: Γ)) hCx
    exact .lamDF (hFT13 Γ) (.defeq (.symm hBetaC) hbv0)
  have hRec2 : env.HasType U Γ (.app (.app (.const I.mkRec [.succ .zero]) motive) minor)
      (.forallE (.const I []) (.app motive (.bvar 0))) := by
    have h0 := VEnv.IsDefEq.appDF hRec1 hMinT
    simpa [VEnv.HasType, VExpr.inst, motive, hFInst] using h0
  have hRec3 : env.HasType U Γ projE (.app motive e') := by
    have h0 := VEnv.IsDefEq.appDF hRec2 heT13
    simpa [VEnv.HasType, VExpr.inst, VExpr.liftN_zero, motive, hFInst] using h0
  have hMotE : env.IsDefEq U Γ (.app motive e') F (.sort (.succ .zero)) := by
    simpa [motive, VExpr.inst, hFInst] using
      VEnv.IsDefEq.beta (hIT13 Γ) (hFT13 (.const I [] :: Γ)) heT13
  have hProjT : env.HasType U Γ projE F := .defeq hMotE hRec3
  have hCtorTyT : env.HasType U Γ (.forallE F (.const I []))
      (.sort (.imax (.succ .zero) (.succ .zero))) :=
    .forallEDF (hFT13 Γ) (hIT13 (F :: Γ))
  rw [mkStructProj_nonRec1Field_eq I hFWf e']
  refine ⟨iv, cNm, cv, ⟨0, .forallE F (.const I [])⟩, [], [], [], .succ .zero,
    .forallE F (.const I []), hFindI, hCtors, hFindC, hInd, by omega, by omega,
    hCNm ▸ hCC, rfl, by simp, hNp.symm, hNi.symm,
    by simpa [VEnv.HasType, VExpr.apps, hINm] using hIT13 Γ,
    by simpa [VExpr.instL, hFInstL] using
      (TrProjPeelParams.nil : TrProjPeelParams env U Γ (.forallE F (.const I [])) [] _),
    TrProjFields.done hCtorTyT (hFT13 Γ)
      (fun hz => absurd (hz (fun _ => 0)) (by simp [VLevel.eval]))
      ⟨⟨1, _⟩, [.succ .zero], motive, minor, [.const I []], F, [F], [],
       hINm ▸ hRC, Or.inl rfl, rfl, by simp [VLevel.WF], rfl, rfl,
       by simpa [VExpr.apps] using hMotE, by omega, by simp [hCvNf], fun _ => rfl,
       by simp [minor, VExpr.lams, hCvNf], by simp [VExpr.apps, hINm, motive, minor], hProjT⟩⟩

/-! ## 2. Unconditional `DepthModel` Non-Collapse & `const_proj_instL` (`0` CR!) -/

/-- **Unconditional `TrProjCastBInstLSafe` (`TcEnvProjCastBMeta.const_proj_instL`)** for ANY
environment where every field-bearing 1-ctor inductive is a `DStructDepth0` 0-param 0-index struct
(`String`, `ByteArray`, etc.) — **ZERO CR, ZERO `CtxWf`, ZERO `NoMultiFieldStruct`!** -/
theorem trProjCastB_instL_of_dStructDepth0 {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {M : VName → List Nat → H.Val}
    (hcl : env.Closed) (hM : DEnvModel H bud env M) (h1c : DOneCtorProjSem H M oc)
    (hDepth0 : ∀ {sn iv cNm cv},
      lkenv.find? sn = some (.inductInfo iv) → iv.ctors = [cNm] →
      lkenv.find? cNm = some (.ctorInfo cv) → 0 < cv.numFields →
      iv.numParams = 0 ∧ iv.numIndices = 0 ∧ DStructDepth0 H M (lkNameToVName sn))
    {U U' : Nat} {v : Nat → Nat} {us' : List VLevel} (hwf : ∀ l ∈ us', l.WF U') :
    TrProjCastBInstLSafe InBound bud env oc lkenv U U' v us' := by
  intro Γ sn idx e' eTy projE projTy hpr
  obtain ⟨iv, ctorNm, cv, cci, ls, params, idxs, uTy, rFields,
    hsn, hct, hcv, hind, hnp, hidx, hcci, hlen, hwfLs, hpLen, hiLen, hBu, hTyEq, hPeel, hFlds⟩ :=
    hpr
  obtain ⟨hNp0, hNi0, hSD⟩ := hDepth0 hsn hct hcv (by omega)
  have hPsNil : params = [] := List.eq_nil_of_length_eq_zero (hpLen.trans hNp0)
  have hIsNil : idxs = [] := List.eq_nil_of_length_eq_zero (hiLen.trans hNi0)
  have hNoCol : (uTy.inst us').IsZero → uTy.IsZero := fun hZ => by
    exfalso
    have hEval0 : uTy.eval (fun i => (us'.map (VLevel.eval v)).getD i 0) = 0 := by
      rw [← vLevel_eval_inst_sp v us' uTy]; exact hZ v
    have hITy : HasTypeCastB InBound bud env oc U (fun i => (us'.map (VLevel.eval v)).getD i 0) Γ
        (.const (lkNameToVName sn) ls) (.sort uTy) := by
      have h0 := IsDefEqCastB.trans (.symm hTyEq) hTyEq
      simpa [HasTypeCastB, hPsNil, hIsNil, VExpr.apps] using h0
    exact structDepth0_not_prop_oc H hcl hM h1c hSD hITy hEval0
  have hPeel' := trProjPeelParamsCastB_instL_sp hwf hPeel
  rw [vExpr_instL_instL_sp] at hPeel'
  have hTyEq' : IsDefEqCastB InBound bud env oc U' v (Γ.map (VExpr.instL us')) (eTy.instL us')
      (VExpr.apps (.const (lkNameToVName sn) (ls.map (VLevel.inst us')))
        (params.map (VExpr.instL us') ++ idxs.map (VExpr.instL us')))
      (.sort (uTy.inst us')) := by
    have h0 := isDefEqCastB_instL hwf hTyEq
    simpa [vExpr_instL_apps_sp, VExpr.instL, List.map_append] using h0
  refine ⟨iv, ctorNm, cv, cci, ls.map (VLevel.inst us'), params.map (VExpr.instL us'),
    idxs.map (VExpr.instL us'), uTy.inst us', rFields.instL us',
    hsn, hct, hcv, hind, hnp, hidx, hcci, by simp [hlen], fun l hl => ?_,
    by simp [hpLen], by simp [hiLen], by rwa [vLevel_eval_inst_sp], hTyEq', hPeel',
    trProjFieldsCastB_instL_sp hwf hNoCol hFlds⟩
  obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
  exact vLevel_wf_inst_sp hwf l0 (hwfLs l0 hl0)

/-! ## 3. `TrProjCastBCohWf`, `trExprCastB_castB_coherent_wf`, & `TcDeltaCastMetaWf` -/

/-- `CtxWfCastB`-guarded `.proj` coherence contract (`TrProjCastBCohWf`) for 19-rule
`TrProjCastB` (ZERO `NoMultiFieldStruct`, ZERO unguarded-`Γ` smuggling!). -/
@[expose] def TrProjCastBCohWf (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) : Prop :=
  ∀ {U v Γ sn idx e1' e2' eTy1 eTy2 projE1 projE2 projTy1 projTy2},
    CtxWfCastB InBound bud env oc U v Γ →
    IsDefEqCastB InBound bud env oc U v Γ e1' e2' eTy1 →
    HasTypeCastB InBound bud env oc U v Γ e2' eTy2 →
    TrProjCastB InBound bud env oc lkenv U v Γ sn idx e1' eTy1 projE1 projTy1 →
    TrProjCastB InBound bud env oc lkenv U v Γ sn idx e2' eTy2 projE2 projTy2 →
    IsDefEqCastB InBound bud env oc U v Γ projE1 projE2 projTy1

/-- **1-Field Non-Recursive `TrProjCastBCohWf` Discharge (`0` `NoMultiFieldStruct`!)**:
discharges `TrProjCastBCohWf` across all 1-field non-rec `Sort 1` structs (`String`, `ByteArray`,
etc.) via `tr_proj_eqTy` + `PiInjCastBWf`! -/
theorem trProjCastBCohWf_of_nonRec1Field {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (h1F : AllFieldStructsNonRec1Field InBound bud env oc lkenv)
    (hPiInj : ∀ v, PiInjCastBWf InBound bud env oc v) :
    TrProjCastBCohWf InBound bud env oc lkenv := by
  intro U v Γ sn idx e1' e2' eTy1 eTy2 projE1 projE2 projTy1 projTy2 hWf he12 _ hpr1 hpr2
  obtain ⟨iv1, c1, cv1, cci1, ls1, ps1, idxs1, uTy1, rF1,
    hsn1, hct1, hcv1, _, _, hidx1, hcci1, hlen1, _, hps1, hidxs1, hBu1, hEqTy1, hPeel1, hFlds1⟩ :=
    hpr1
  obtain ⟨iv2, c2, cv2, cci2, ls2, ps2, idxs2, _, rF2,
    hsn2, hct2, hcv2, _, _, _, hcci2, hlen2, _, hps2, hidxs2, _, _, hPeel2, hFlds2⟩ :=
    hpr2
  rw [hsn1] at hsn2; injection hsn2 with h1; injection h1 with hivEq; subst hivEq
  rw [hct1] at hct2; injection hct2 with hcEq; subst hcEq
  rw [hcv1] at hcv2; injection hcv2 with h2; injection h2 with hcvEq; subst hcvEq
  rw [hcci1] at hcci2; injection hcci2 with hcciEq; subst hcciEq
  obtain ⟨hNonRec, hNp0, hNi0, hNf1, F, hSt⟩ := h1F hsn1 hct1 hcv1 (by omega)
  have hidx0 : idx = 0 := by omega
  subst hidx0
  have hps1Nil : ps1 = [] := List.eq_nil_of_length_eq_zero (hps1.trans hNp0)
  have hps2Nil : ps2 = [] := List.eq_nil_of_length_eq_zero (hps2.trans hNp0)
  have hidxs1Nil : idxs1 = [] := List.eq_nil_of_length_eq_zero (hidxs1.trans hNi0)
  have hidxs2Nil : idxs2 = [] := List.eq_nil_of_length_eq_zero (hidxs2.trans hNi0)
  subst hps1Nil; subst hps2Nil; subst hidxs1Nil; subst hidxs2Nil
  have hCC := hSt.2.2.1; rw [hCC] at hcci1; injection hcci1 with hcciV; subst hcciV
  have hls1Nil : ls1 = [] := List.eq_nil_of_length_eq_zero hlen1
  have hls2Nil : ls2 = [] := List.eq_nil_of_length_eq_zero hlen2
  subst hls1Nil; subst hls2Nil
  cases hPeel1; cases hPeel2
  cases hFlds1 with
  | done hBuR1 hEqR1 hBs1 hDom1 _ hRec1 =>
    cases hFlds2 with
    | done hBuR2 hEqR2 hBs2 hDom2 _ hRec2 =>
      have hFInstL : F.instL [] = F := vExpr_instL_closed0_sp [] hSt.1.1
      simp only [VExpr.instL, hFInstL] at hEqR1 hEqR2
      have hR12 : IsDefEqCastB InBound bud env oc U v Γ
          (.forallE projTy1 _) (.forallE projTy2 _) (.sort _) :=
        .trans (.symm hEqR1) (.defeq_cast hEqR2 (.trans hEqR1 (.symm hEqR1)))
      have hTyEq : IsDefEqCastB InBound bud env oc U v Γ projTy1 projTy2 (.sort _) :=
        (hPiInj v hWf hBuR1 hBs1 hBs2 hDom1 hDom2 hR12).1
      obtain ⟨_, recLs1, m1, min1, _, _, fT1, iT1, _, _, _, _, _, _, _, _, _, hf1, hnr1, hmin1,
        hpe1, hp1⟩ := hRec1
      obtain ⟨_, recLs2, m2, min2, _, _, fT2, iT2, _, _, _, _, _, _, _, _, _, hf2, hnr2, hmin2,
        hpe2, hp2⟩ := hRec2
      have hi1 : iT1 = [] := hnr1 hNonRec
      have hi2 : iT2 = [] := hnr2 hNonRec
      subst hpe1; subst hpe2
      have hoc : oc (lkNameToVName sn) 0 0 1 0 0 := hSt.2.2.2.2.2.2.2.2.2.2.1
      simp only [hi1, hi2, List.length_nil, Nat.zero_add, hNf1] at hmin1 hmin2 hf1 hf2
      exact hmE.metaCast.tr_proj_eqTy hoc rfl rfl rfl rfl hf1 (by simp) hf2 (by simp)
        hmin1 hmin2 he12 hBu1 hBs1 hEqTy1 hTyEq hp1 hp2

/-- **Full 11-Constructor `TrExprCastB` Coherence under `CtxWfCastB` (`0` `NoMultiFieldStruct`!)**:
discharges `tr_defeq_castB` across ALL 11 constructors (including `.letE` and `.proj`!) directly
from `TrProjCastBCohWf`! -/
theorem trExprCastB_castB_coherent_ctx_wf {InBound bud env oc lkenv}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hLam : DefEqsLamInvCastB InBound bud env oc)
    (hProj : TrProjCastBCohWf InBound bud env oc lkenv)
    {lps : List LkName} {v : Nat → Nat} {Δ1 Δ2 : VLCtx} {e : LkExpr} {e1 e2 T : VExpr}
    (hWf : CtxWfCastB InBound bud env oc lps.length v Δ1.toVCtx)
    (hΔ : VLCtxDefEqCastB InBound bud env oc lps.length v Δ1 Δ2)
    (h1 : TrExprCastB InBound bud env oc lkenv lps v Δ1 e e1)
    (h2 : TrExprCastB InBound bud env oc lkenv lps v Δ2 e e2)
    (hT : HasTypeCastB InBound bud env oc lps.length v Δ1.toVCtx e1 T) :
    IsDefEqCastB InBound bud env oc lps.length v Δ1.toVCtx e1 e2 T := by
  induction h1 generalizing Δ2 e2 T with
  | bvar hl1 =>
    cases h2 with | bvar hl2 =>
    obtain ⟨e2', hl2', hrel⟩ :=
      vLCtxEntries_lookupBVar_defeq_sp hmE.metaCast.closed hmE.curIdx_lt hΔ hl1
    rw [VLCtx.lookupBVar] at hl2; rw [hl2] at hl2'; injection hl2' with hEq; subst hEq
    rcases hrel with rfl | ⟨_, hd⟩
    · exact hT
    · exact .defeq_cast hd hT
  | fvar hl1 =>
    cases h2 with | fvar hl2 =>
    obtain ⟨e2', hl2', hrel⟩ :=
      vLCtxEntries_lookupFVar_defeq_sp hmE.metaCast.closed hmE.curIdx_lt hΔ hl1
    rw [VLCtx.lookupFVar] at hl2; rw [hl2] at hl2'; injection hl2' with hEq; subst hEq
    rcases hrel with rfl | ⟨_, hd⟩
    · exact hT
    · exact .defeq_cast hd hT
  | sort hl1 =>
    cases h2 with | sort hl2 => rw [hl1] at hl2; injection hl2 with h; subst h; exact hT
  | const hl1 =>
    cases h2 with | const hl2 => rw [hl1] at hl2; injection hl2 with h; subst h; exact hT
  | app _ _ ihf iha =>
    cases h2 with | app hf2 ha2 =>
    obtain ⟨A, B, hfT, haT⟩ := hmE.metaCast.app_inv hT
    exact .defeq_cast (.appDF (ihf hWf hΔ hf2 hfT) (iha hWf hΔ ha2 haT)) hT
  | lam _ _ iht ihb =>
    cases h2 with | lam ht2 hb2 =>
    obtain ⟨uA, B, hBuA, hAT, hbT⟩ :=
      isDefEqCastB_lam_inv hmE.metaCast.closed hLam hmE.curIdx_lt hT
    have hdeqA := iht hWf hΔ ht2 hAT
    have hdeqB := ihb (.cons hWf hBuA hAT) (.vlamConv hΔ hBuA hdeqA) hb2 hbT
    exact .defeq_cast (.lamDF hBuA hdeqA hdeqB) hT
  | forallE _ _ iht ihb =>
    cases h2 with | forallE ht2 hb2 =>
    obtain ⟨uA, hBuA, hAT⟩ := hmE.metaCast.pi_inv hT
    obtain ⟨uB, hBuB, hBT⟩ := hmE.metaCast.pi_inv_cod hT
    have hdeqA := iht hWf hΔ ht2 hAT
    have hdeqB := ihb (.cons hWf hBuA hAT) (.vlamConv hΔ hBuA hdeqA) hb2 hBT
    exact .defeq_cast (.forallEDF hBuA hBuB hdeqA hdeqB) hT
  | letE _ _ _ _ hVal1 _ _ ihv ihb =>
    cases h2 with | letE _ hv2 _ _ _ hb2 =>
    have hdeqV := ihv hWf hΔ hv2 hVal1
    exact ihb hWf (.vletConv hΔ hdeqV) hb2 hT
  | lit => cases h2; exact hT
  | mdata _ ih => cases h2 with | mdata h2' => exact ih hWf hΔ h2' hT
  | proj _ hTe1 hpr1 ih =>
    cases h2 with | proj he2 hTe2 hpr2 =>
    have hdeqE := ih hWf hΔ he2 hTe1
    have hcc := hΔ.toCtxConv.symm
    exact .defeq_cast (hProj hWf hdeqE (isDefEqCastB_ctxConv hcc hTe2) hpr1
      (trProjCastB_ctxConv hcc hpr2)) hT

theorem trExprCastB_castB_coherent_wf {InBound bud env oc lkenv}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hLam : DefEqsLamInvCastB InBound bud env oc)
    (hProj : TrProjCastBCohWf InBound bud env oc lkenv)
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {e : LkExpr} {e1 e2 T : VExpr}
    (hWf : CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx)
    (h1 : TrExprCastB InBound bud env oc lkenv lps v Δ e e1)
    (h2 : TrExprCastB InBound bud env oc lkenv lps v Δ e e2)
    (hT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e1 T) :
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e1 e2 T :=
  trExprCastB_castB_coherent_ctx_wf hmE hLam hProj hWf (VLCtxDefEqCastB.refl Δ) h1 h2 hT

/-- **`CtxWfCastB`-Guarded `TcDeltaCastMeta` (`TcDeltaCastMetaWf`)**:
upgrades `TcDeltaCastMeta` to `CtxWfCastB`-guarded `proj_congr` so arbitrary 1-field non-recursive
structs (`String`, `ByteArray`, etc.) are discharged 3/3 WITHOUT `NoMultiFieldStruct`! -/
structure TcDeltaCastMetaWf (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) : Prop where
  castMeta : TcCastMeta InBound bud env oc lkenv
  const_inv : DefEqsConstInvB bud env
  proj_congr : ∀ {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx}
    {snN : LkName} {idxN : Nat} {te' se' teTy seTy teTyB tN' sN' tProjTy sProjTy A Ts : VExpr},
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
    TrProj env lkenv lps.length Δ.toVCtx snN idxN te' teTy tN' tProjTy →
    TrProj env lkenv lps.length Δ.toVCtx snN idxN se' seTy sN' sProjTy →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx te' se' teTyB →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx tN' A →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx sN' Ts →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx tN' sN' A

/-- **Key 1-Field Recursor-Projection Canonicalization Helper (ZERO 13→19 gap!)**:
from ANY 19-rule well-typed recursor projection `apps I.mkRec [m, .lam fT0 (.bvar 0), e'] : A` of a
1-field non-rec `Sort 1` struct `(I, C, F)` in a `CtxWfCastB` context, proves BOTH
`HasTypeCastB ... e' I` AND `HasTypeCastB ... (apps I.mkRec [m, .lam fT0 (.bvar 0), e']) F`! -/
theorem nonRec1Field_recProj_hasType_F_wf {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {I C : VName} {F : VExpr}
    (hIB : InBoundWf InBound) (hcl : env.Closed)
    (happ : DefEqsAppInvCastB InBound bud env oc)
    (hconst : DefEqsConstInvB bud env)
    (hLam : DefEqsLamInvCastB InBound bud env oc)
    (hcur : ∀ {I0 np ni nf nrecs curIdx}, oc I0 np ni nf nrecs curIdx → curIdx < nf)
    (hSt : IsNonRec1FieldStructInEnv InBound bud env oc I C F)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr}
    (hWf : CtxWfCastB InBound bud env oc U v Γ)
    (hPiTr : PiDomTransferCastBWf InBound bud env oc v)
    (hTyTr : TypeTransferCastBWf InBound bud env oc v)
    {recLs : List VLevel} {m fT0 e' A : VExpr}
    (hProjT : HasTypeCastB InBound bud env oc U v Γ
      (.app (.app (.app (.const I.mkRec recLs) m) (.lam fT0 (.bvar 0))) e') A) :
    HasTypeCastB InBound bud env oc U v Γ e' (.const I []) ∧
    HasTypeCastB InBound bud env oc U v Γ
      (.app (.app (.app (.const I.mkRec recLs) m) (.lam fT0 (.bvar 0))) e') F := by
  have hSt0 := hSt
  obtain ⟨hFWf, hIC, hCC, hRC, hOkI, hOkC, _, hOkRInv, _, _, _, _, _, _, _⟩ := hSt
  have hFInst : ∀ a k, F.inst a k = F := fun a k =>
    VExpr.inst_closed (VExpr.closedN_mono (Nat.zero_le k) hFWf.2)
  have hFInstL : ∀ ls, F.instL ls = F := fun ls => vExpr_instL_closed0_sp ls hFWf.1
  obtain ⟨De, Re, hApp2, heD⟩ := isDefEqCastB_app_inv hcl happ hcur hProjT
  obtain ⟨Dmin, Rmin, hApp1, hminD⟩ := isDefEqCastB_app_inv hcl happ hcur hApp2
  obtain ⟨Dm, Rm, hHd, hmD⟩ := isDefEqCastB_app_inv hcl happ hcur hApp1
  obtain ⟨rci, hrci, hRLen, hOkRec⟩ := isDefEqCastB_const_inv hconst hHd
  rw [hRC] at hrci; injection hrci with hEq; subst hEq
  cases recLs with
  | nil => cases hRLen
  | cons u rest =>
    cases rest with
    | cons _ _ => cases hRLen
    | nil =>
      have huWf : u.WF U := (UnivTcFullCicSound.isDefEqCastB_levelWF hHd).1 u List.mem_cons_self
      have hBu : InBound (u.eval v) := hOkRInv (u.eval v) (by simpa using hOkRec)
      have hRec0 : HasTypeCastB InBound bud env oc U v Γ (.const I.mkRec [u])
          (.forallE (.forallE (.const I []) (.sort u))
            (.forallE (.forallE F (.app (.bvar 1) (.app (.const C []) (.bvar 0))))
              (.forallE (.const I []) (.app (.bvar 2) (.bvar 0))))) := by
        have h0 := IsDefEqCastB.constDF (InBound := InBound) (bud := bud) (oneCtor := oc)
          (U := U) (v := v) (Γ := Γ) hRC rfl rfl (by simp [huWf]) (by simp [huWf])
          (VLevel.listEquiv_refl _) hOkRec
        simpa [HasTypeCastB, VExpr.instL, VLevel.inst, hFInstL] using h0
      have hmT : HasTypeCastB InBound bud env oc U v Γ m (.forallE (.const I []) (.sort u)) :=
        hPiTr hWf hHd hRec0 hmD
      have hRec1 : HasTypeCastB InBound bud env oc U v Γ (.app (.const I.mkRec [u]) m)
          (.forallE (.forallE F (.app (m.liftN 1 0) (.app (.const C []) (.bvar 0))))
            (.forallE (.const I []) (.app (m.liftN 2 0) (.bvar 0)))) := by
        have h0 := IsDefEqCastB.appDF hRec0 hmT
        simpa [HasTypeCastB, VExpr.inst, hFInst, VExpr.liftN_zero] using h0
      have hminT : HasTypeCastB InBound bud env oc U v Γ (.lam fT0 (.bvar 0))
          (.forallE F (.app (m.liftN 1 0) (.app (.const C []) (.bvar 0)))) :=
        hPiTr hWf hApp1 hRec1 hminD
      have hLift2 : (m.liftN 2 0).inst (.lam fT0 (.bvar 0)) 1 = m.liftN 1 0 :=
        vExpr_liftN_2_inst_1_sp m (.lam fT0 (.bvar 0)) 0
      have hRec2 : HasTypeCastB InBound bud env oc U v Γ
          (.app (.app (.const I.mkRec [u]) m) (.lam fT0 (.bvar 0)))
          (.forallE (.const I []) (.app (m.liftN 1 0) (.bvar 0))) := by
        have h0 := IsDefEqCastB.appDF hRec1 hminT
        simpa [HasTypeCastB, VExpr.inst, hLift2] using h0
      have heI : HasTypeCastB InBound bud env oc U v Γ e' (.const I []) :=
        hPiTr hWf hApp2 hRec2 heD
      have hProjM : HasTypeCastB InBound bud env oc U v Γ
          (.app (.app (.app (.const I.mkRec [u]) m) (.lam fT0 (.bvar 0))) e') (.app m e') := by
        have h0 := IsDefEqCastB.appDF hRec2 heI
        simpa [HasTypeCastB, VExpr.inst, VExpr.liftN_zero, vExpr_inst_liftN_cancel_sp] using h0
      let p0 : VExpr := mkStructProj I [F] [.succ .zero] [] [] e' 0
      have hp0F : HasTypeCastB InBound bud env oc U v Γ p0 F :=
        (mkStructProj_nonRec1Field_hasTypeCastB hIB hcl hcur hSt0 heI).1
      have hEta : IsDefEqCastB InBound bud env oc U v Γ e' (.app (.const C []) p0) (.const I []) :=
        structEta_eq_nonRec1Field hIB hcl hcur hSt0 heI
      have hMotEq : IsDefEqCastB InBound bud env oc U v Γ (.app m e')
          (.app m (.app (.const C []) p0)) (.sort u) := by
        simpa [VExpr.inst] using IsDefEqCastB.appDF hmT hEta
      have hProjMC : HasTypeCastB InBound bud env oc U v Γ
          (.app (.app (.app (.const I.mkRec [u]) m) (.lam fT0 (.bvar 0))) e')
          (.app m (.app (.const C []) p0)) := .defeq hBu hMotEq hProjM
      have hMinP0 : HasTypeCastB InBound bud env oc U v Γ
          (.app (.lam fT0 (.bvar 0)) p0) (.app m (.app (.const C []) p0)) := by
        have h0 := IsDefEqCastB.appDF hminT hp0F
        simpa [HasTypeCastB, VExpr.inst, VExpr.liftN_zero, vExpr_inst_liftN_cancel_sp] using h0
      obtain ⟨u0, _, hBu0, hfT0, _⟩ := isDefEqCastB_lam_inv hcl hLam hcur hminT
      have hbv0 : HasTypeCastB InBound bud env oc U v (fT0 :: Γ) (.bvar 0) (fT0.liftN 1 0) :=
        .bvar .zero
      have hLamSelf : HasTypeCastB InBound bud env oc U v Γ (.lam fT0 (.bvar 0))
          (.forallE fT0 (fT0.liftN 1 0)) := .lamDF hBu0 hfT0 hbv0
      have hp0fT0 : HasTypeCastB InBound bud env oc U v Γ p0 fT0 := hPiTr hWf hminT hLamSelf hp0F
      have hBeta0 : IsDefEqCastB InBound bud env oc U v Γ
          (.app (.lam fT0 (.bvar 0)) p0) p0 fT0 := by
        simpa [VExpr.inst, VExpr.liftN_zero, vExpr_inst_liftN_cancel_sp] using
          IsDefEqCastB.beta hBu0 hfT0 hbv0 hp0fT0
      have hp0MC : HasTypeCastB InBound bud env oc U v Γ p0 (.app m (.app (.const C []) p0)) := by
        have h1 := IsDefEqCastB.defeq_cast hBeta0 hMinP0
        exact .trans (.symm h1) h1
      exact ⟨heI, hTyTr hWf hp0MC hp0F hProjMC⟩

/-- **Master `TcDeltaCastMetaWf` Builder (`3/3` Fields, ZERO `NoMultiFieldStruct`!)** for any
environment whose field-bearing 1-ctor inductives are 0-param 1-field non-rec `Sort 1` structs
(`String`, `ByteArray`, etc.)! -/
theorem tcDeltaCastMetaWf_of_nonRec1Field {InBound : Nat → Prop} {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (hIB : InBoundWf InBound) (hwf : WFStd3CastB InBound budSub bud env oc)
    (hPi : DefEqsPiInvCastB InBound bud env oc)
    (hApp : DefEqsAppInvCastB InBound bud env oc)
    (hConst : DefEqsConstInvB bud env)
    (hSort : DefEqsSortInvCastB InBound bud env)
    (hLam : DefEqsLamInvCastB InBound bud env oc)
    (h1F : AllFieldStructsNonRec1Field InBound bud env oc lkenv)
    (hCr : ∀ v, CrMetaStructEtaWf InBound bud env oc v) :
    TcDeltaCastMetaWf InBound bud env oc lkenv where
  castMeta :=
    { inBound_wf := hIB
      metaCast := tcEnvMetaCastB_of_wfStd3CastB_exact hwf hPi hApp hConst
      curIdx_lt := hwf.curIdx_lt
      sort_inv := fun h => isDefEqCastB_sort_inv hSort h }
  const_inv := hConst
  proj_congr := fun {lps v Δ snN idxN te' se' teTy seTy teTyB tN' sN' tProjTy sProjTy A Ts}
      hWf htrPT htrPS hTeSe hT hTs => by
    obtain ⟨iv1, c1, cv1, _, _, ps1, idxs1, _, _, hsn1, hct1, hcv1, _, _, hidx1, _, _, _, hps1,
      hidxs1, _, _, hFlds1⟩ := htrPT
    obtain ⟨iv2, c2, cv2, _, _, ps2, idxs2, _, _, hsn2, hct2, hcv2, _, _, _, _, _, _, hps2,
      hidxs2, _, _, hFlds2⟩ := htrPS
    rw [hsn1] at hsn2; injection hsn2 with h1; injection h1 with hivEq; subst hivEq
    rw [hct1] at hct2; injection hct2 with hcEq; subst hcEq
    rw [hcv1] at hcv2; injection hcv2 with h2; injection h2 with hcvEq; subst hcvEq
    obtain ⟨hNonRec, hNp0, hNi0, hNf1, F, hSt⟩ := h1F hsn1 hct1 hcv1 (by omega)
    have hidx0 : idxN = 0 := by omega
    subst hidx0
    have hps1Nil : ps1 = [] := List.eq_nil_of_length_eq_zero (hps1.trans hNp0)
    have hps2Nil : ps2 = [] := List.eq_nil_of_length_eq_zero (hps2.trans hNp0)
    have hidxs1Nil : idxs1 = [] := List.eq_nil_of_length_eq_zero (hidxs1.trans hNi0)
    have hidxs2Nil : idxs2 = [] := List.eq_nil_of_length_eq_zero (hidxs2.trans hNi0)
    subst hps1Nil; subst hps2Nil; subst hidxs1Nil; subst hidxs2Nil
    obtain ⟨_, _, _, _, recLs1, m1, min1, _, _, fT1, iT1,
      _, _, _, _, _, _, _, _, hf1, hnr1, hmin1, hpe1, _⟩ := trProjFields_extract hFlds1
    obtain ⟨_, _, _, _, recLs2, m2, min2, _, _, fT2, iT2,
      _, _, _, _, _, _, _, _, hf2, hnr2, hmin2, hpe2, _⟩ := trProjFields_extract hFlds2
    have hi1 : iT1 = [] := hnr1 hNonRec
    have hi2 : iT2 = [] := hnr2 hNonRec
    rw [hNf1] at hf1 hf2
    cases fT1 with
    | nil => cases hf1
    | cons ft1 r1 =>
      cases r1 with
      | cons _ _ => cases hf1
      | nil =>
        cases fT2 with
        | nil => cases hf2
        | cons ft2 r2 =>
          cases r2 with
          | cons _ _ => cases hf2
          | nil =>
            simp only [hi1, hi2, List.append_nil, List.length_nil, Nat.zero_add, hNf1,
              Nat.sub_self, VExpr.lams, List.foldr_cons, List.foldr_nil] at hmin1 hmin2
            simp only [List.nil_append, List.append_nil, List.cons_append, VExpr.apps,
              List.foldl_cons, List.foldl_nil] at hpe1 hpe2
            subst hpe1; subst hpe2; subst hmin1; subst hmin2
            obtain ⟨hteI, htF⟩ := nonRec1Field_recProj_hasType_F_wf hIB hwf.closed hApp hConst
              hLam hwf.curIdx_lt hSt hWf (hCr v).pi_dom_transfer (hCr v).type_transfer hT
            obtain ⟨_, hsF⟩ := nonRec1Field_recProj_hasType_F_wf hIB hwf.closed hApp hConst
              hLam hwf.curIdx_lt hSt hWf (hCr v).pi_dom_transfer (hCr v).type_transfer hTs
            have he12 : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx te' se'
                (.const (lkNameToVName snN) []) := .defeq_cast hTeSe hteI
            have hIT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
                (.const (lkNameToVName snN) []) (.sort (.succ .zero)) :=
              .constDF hSt.2.1 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
                hSt.2.2.2.2.1
            have hFInstL : F.instL [] = F := vExpr_instL_closed0_sp [] hSt.1.1
            have hFT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx F
                (.sort (.succ .zero)) :=
              isNonRec1Field_F_hasType hwf.closed hwf.curIdx_lt hSt
            have hB1 : InBound (VLevel.eval v (.succ .zero)) := hIB.2.1
            have hEqF : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
                (.app (.app (.app (.const (lkNameToVName snN).mkRec recLs1) m1)
                  (.lam ft1 (.bvar 0))) te')
                (.app (.app (.app (.const (lkNameToVName snN).mkRec recLs2) m2)
                  (.lam ft2 (.bvar 0))) se') F :=
              proj_coherence_of_hasType hwf.closed hApp hConst hwf.curIdx_lt
                (ps1 := []) (ps2 := []) (idxs1 := []) (idxs2 := [])
                (fT1 := [ft1]) (iT1 := []) (fT2 := [ft2]) (iT2 := [])
                hSt.2.2.2.2.2.2.2.2.2.2.1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                he12 hB1 hB1 hIT hFT htF hsF
            exact .defeq_cast hEqF hT

/-! ## 4. `TcEnvProjCastBMetaWf` (`5/5` Fields, `hasProjections = true`, `0` `NoMultiField`!) -/

/-- `CtxWfCastB`-guarded `TcEnvProjCastBMeta` (`TcEnvProjCastBMetaWf`):
all 5/5 fields of `TcEnvProjCastBMeta` with `hasProjections = true` enabled and `hasProj_field_rec`
/ `hasProj_param_wellTyped` properly guarded by `CtxWfCastB`! -/
structure TcEnvProjCastBMetaWf (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) : Prop where
  consts_tr : ∀ (nm : LkName) (ci : LkConstInfo),
    lkenv.find? nm = some ci →
    ∃ vc : VConstant,
      env.constants (lkNameToVName nm) = some vc ∧
      ci.toConstantVal.levelParams.Nodup ∧
      vc.uvars = ci.toConstantVal.levelParams.length ∧
      ∀ (us : List Nat), us.length = vc.uvars → bud.okConst (lkNameToVName nm) us →
        let v0 := fun i => us.getD i 0
        TrExprCastB InBound bud env oc lkenv ci.toConstantVal.levelParams v0
          .empty ci.toConstantVal.type vc.type ∧
        ∃ uTy, InBound (uTy.eval v0) ∧
          HasTypeCastB InBound bud env oc vc.uvars v0 [] vc.type (.sort uTy)
  const_proj_instL : ∀ {ps lps : List LkName} {v : Nat → Nat} {us : List LkLevel}
      {us' : List VLevel},
    us.length = ps.length → lkLevelsToVLevels lps us = some us' →
    TrProjCastBInstLSafe InBound bud env oc lkenv ps.length lps.length v us'
  hasProj_wf : ∀ {sn iv},
    lkenv.find? sn = some (.inductInfo iv) → iv.hasProjections = true →
    ∃ (cNm : LkName) (cv : LkConstructorVal) (cci : VConstant),
      iv.ctors = [cNm] ∧ iv.numIndices = 0 ∧ lkenv.find? cNm = some (.ctorInfo cv) ∧
      cv.induct = sn ∧ cv.numParams = iv.numParams ∧
      env.constants (lkNameToVName cNm) = some cci ∧
      cv.toConstantVal.levelParams.Nodup ∧ cci.uvars = cv.toConstantVal.levelParams.length ∧
      ∀ (us : List Nat), us.length = cci.uvars → bud.okConst (lkNameToVName sn) us →
        let v0 := fun i => us.getD i 0
        TrExprCastB InBound bud env oc lkenv cv.toConstantVal.levelParams v0
          .empty cv.toConstantVal.type cci.type ∧
        ∃ uCv, InBound (uCv.eval v0) ∧
          HasTypeCastB InBound bud env oc cci.uvars v0 [] cci.type (.sort uCv)
  hasProj_param_wellTyped : ∀ {U v Γ sn iv ls params uTy},
    CtxWfCastB InBound bud env oc U v Γ →
    lkenv.find? sn = some (.inductInfo iv) → iv.hasProjections = true →
    params.length = iv.numParams → InBound (uTy.eval v) →
    HasTypeCastB InBound bud env oc U v Γ (VExpr.apps (.const (lkNameToVName sn) ls) params)
      (.sort uTy) →
    ∀ {cNm cv cci}, iv.ctors = [cNm] → lkenv.find? cNm = some (.ctorInfo cv) →
      env.constants (lkNameToVName cNm) = some cci → ls.length = cci.uvars → (∀ l ∈ ls, l.WF U) →
      ∀ (i : Nat) (_hi : i < params.length) (r dom body : VExpr) (u : VLevel),
        TrProjPeelParamsCastB InBound bud env oc U v Γ (cci.type.instL ls) (params.take i) r →
        InBound (u.eval v) →
        IsDefEqCastB InBound bud env oc U v Γ r (.forallE dom body) (.sort u) →
        HasTypeCastB InBound bud env oc U v Γ params[i] dom
  hasProj_field_rec : ∀ {U v Γ sn iv cNm cv cci ls params e' eTy uTy rFields curIdx r dom body u},
    CtxWfCastB InBound bud env oc U v Γ →
    lkenv.find? sn = some (.inductInfo iv) → iv.hasProjections = true →
    iv.ctors = [cNm] → lkenv.find? cNm = some (.ctorInfo cv) →
    env.constants (lkNameToVName cNm) = some cci → ls.length = cci.uvars → (∀ l ∈ ls, l.WF U) →
    params.length = iv.numParams → HasTypeCastB InBound bud env oc U v Γ e' eTy →
    InBound (uTy.eval v) →
    IsDefEqCastB InBound bud env oc U v Γ eTy
      (VExpr.apps (.const (lkNameToVName sn) ls) params) (.sort uTy) →
    TrProjPeelParamsCastB InBound bud env oc U v Γ (cci.type.instL ls) params rFields →
    TrProjFieldPrefixCastB InBound bud env oc U v Γ (lkNameToVName sn) ls params e' iv.isRec
      cv.numFields uTy.IsZero rFields curIdx r →
    InBound (u.eval v) →
    IsDefEqCastB InBound bud env oc U v Γ r (.forallE dom body) (.sort u) →
    curIdx < cv.numFields ∧
    ∃ s projE, InBound (s.eval v) ∧ HasTypeCastB InBound bud env oc U v Γ dom (.sort s) ∧
      (uTy.IsZero → HasTypeCastB InBound bud env oc U v Γ dom (.sort .zero)) ∧
      IsRecProjAppCastB InBound bud env oc U v Γ (lkNameToVName sn) ls params [] e' iv.isRec
        cv.numFields curIdx s projE dom

/-- **Unconditional `0`-CR `consts_tr` Discharge** from `TrEnvCastB` + `StructProjEtaEnvOk`! -/
theorem consts_tr_of_structProjEtaOk {InBound : Nat → Prop} {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (htr : TrEnvCastB InBound budSub bud env oc lkenv)
    (hOk : StructProjEtaEnvOk InBound bud env oc lkenv) :
    ∀ (nm : LkName) (ci : LkConstInfo),
      lkenv.find? nm = some ci →
      ∃ vc : VConstant,
        env.constants (lkNameToVName nm) = some vc ∧
        ci.toConstantVal.levelParams.Nodup ∧
        vc.uvars = ci.toConstantVal.levelParams.length ∧
        ∀ (us : List Nat), us.length = vc.uvars → bud.okConst (lkNameToVName nm) us →
          let v0 := fun i => us.getD i 0
          TrExprCastB InBound bud env oc lkenv ci.toConstantVal.levelParams v0
            .empty ci.toConstantVal.type vc.type ∧
          ∃ uTy, InBound (uTy.eval v0) ∧
            HasTypeCastB InBound bud env oc vc.uvars v0 [] vc.type (.sort uTy) := by
  intro nm ci hf
  obtain ⟨vc, hvc, hnd, huv, htrS⟩ := htr.consts_tr nm ci hf
  refine ⟨vc, hvc, hnd, huv, fun us hlen hok =>
    ⟨?_, hOk.consts_ty_sort nm ci vc hf hvc us hlen hok⟩⟩
  exact (trExprCastB_iff_trExprS_of_noLetProj (hOk.consts_noLetProj nm ci hf)).mpr htrS

/-- **Unconditional `0`-CR `hasProj_wf` Discharge** (with `hasProjections = true`!) from
`TrEnvCastB` + `StructProjEtaEnvOk`! -/
theorem hasProj_wf_of_structProjEtaOk {InBound : Nat → Prop} {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (htr : TrEnvCastB InBound budSub bud env oc lkenv)
    (hOk : StructProjEtaEnvOk InBound bud env oc lkenv) :
    ∀ {sn iv},
      lkenv.find? sn = some (.inductInfo iv) → iv.hasProjections = true →
      ∃ (cNm : LkName) (cv : LkConstructorVal) (cci : VConstant),
        iv.ctors = [cNm] ∧ iv.numIndices = 0 ∧ lkenv.find? cNm = some (.ctorInfo cv) ∧
        cv.induct = sn ∧ cv.numParams = iv.numParams ∧
        env.constants (lkNameToVName cNm) = some cci ∧
        cv.toConstantVal.levelParams.Nodup ∧ cci.uvars = cv.toConstantVal.levelParams.length ∧
        ∀ (us : List Nat), us.length = cci.uvars → bud.okConst (lkNameToVName sn) us →
          let v0 := fun i => us.getD i 0
          TrExprCastB InBound bud env oc lkenv cv.toConstantVal.levelParams v0
            .empty cv.toConstantVal.type cci.type ∧
          ∃ uCv, InBound (uCv.eval v0) ∧
            HasTypeCastB InBound bud env oc cci.uvars v0 [] cci.type (.sort uCv) := by
  intro sn iv hsn hp
  obtain ⟨_, it, c, cNm, cv, _, _, _, hct, hni, hcv, hind, hnp, _, hsnV, hcV, _, hBudSync, _⟩ :=
    hOk.hasProj_corr hsn hp
  obtain ⟨cci, hcci, hnd, huv, hall⟩ := consts_tr_of_structProjEtaOk htr hOk cNm (.ctorInfo cv) hcv
  refine ⟨cNm, cv, cci, hct, hni, hcv, hind, hnp, hcci, hnd, huv, fun us hlen hok => ?_⟩
  exact hall us hlen (hcV.symm ▸ hBudSync us (hsnV ▸ hok))

/-- **Master `5/5`-Field `TcEnvProjCastBMetaWf` Builder (`hasProjections = true`, `0`
`NoMultiFieldStruct`!)**: discharges `consts_tr`, `const_proj_instL`, `hasProj_wf`, and
`hasProj_param_wellTyped` with `0` CR, and `hasProj_field_rec` from `DepthModel` + `PiInjCastBWf`!
-/
theorem tcEnvProjCastBMetaWf_of_nonRec1Field {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {M : VName → List Nat → H.Val}
    (hIB : InBoundWf InBound) (htr : TrEnvCastB InBound budSub bud env oc lkenv)
    (hPi : DefEqsPiInvCastB InBound bud env oc)
    (hOk : StructProjEtaEnvOk InBound bud env oc lkenv)
    (hM : DEnvModel H bud env M) (h1c : DOneCtorProjSem H M oc)
    (h1F : AllFieldStructsNonRec1Field InBound bud env oc lkenv)
    (hDepth0 : ∀ {sn iv cNm cv},
      lkenv.find? sn = some (.inductInfo iv) → iv.ctors = [cNm] →
      lkenv.find? cNm = some (.ctorInfo cv) → 0 < cv.numFields →
      iv.numParams = 0 ∧ iv.numIndices = 0 ∧ DStructDepth0 H M (lkNameToVName sn))
    (hHasProj0 : ∀ {sn iv}, lkenv.find? sn = some (.inductInfo iv) → iv.hasProjections = true →
      iv.numParams = 0 ∧ ∃ cNm cv, iv.ctors = [cNm] ∧ lkenv.find? cNm = some (.ctorInfo cv) ∧
        0 < cv.numFields)
    (hPiInj : ∀ v, PiInjCastBWf InBound bud env oc v) :
    TcEnvProjCastBMetaWf InBound bud env oc lkenv where
  consts_tr := consts_tr_of_structProjEtaOk htr hOk
  const_proj_instL := fun _ hus =>
    trProjCastB_instL_of_dStructDepth0 H htr.wf_cast.closed hM h1c hDepth0
      (lkLevelsToVLevels_wf hus).2
  hasProj_wf := hasProj_wf_of_structProjEtaOk htr hOk
  hasProj_param_wellTyped := fun _ hsn hp hlen _ _ _ _ _ _ _ _ _ _ hi => by
    have h0 := (hHasProj0 hsn hp).1; omega
  hasProj_field_rec := fun {U v Γ sn iv cNm cv cci ls params e' eTy uTy rFields curIdx r dom body u}
      hWf hsn hp hct hcv hcci hlsLen hlsWf hpLen heT hBuTy hEqTy hPeel hPref hBu hEqPi => by
    obtain ⟨_, cNm0, cv0, hct0, hcv0, hNfPos0⟩ := hHasProj0 hsn hp
    rw [hct] at hct0; injection hct0 with hcEq; subst hcEq
    rw [hcv] at hcv0; injection hcv0 with h1; injection h1 with hcvEq; subst hcvEq
    obtain ⟨hNonRec, hNp0, hNi0, hNf1, F, hSt⟩ := h1F hsn hct hcv hNfPos0
    obtain ⟨_, _, hSD⟩ := hDepth0 hsn hct hcv hNfPos0
    have hPsNil : params = [] := List.eq_nil_of_length_eq_zero (hpLen.trans hNp0)
    subst hPsNil
    rw [hSt.2.2.1] at hcci; injection hcci with hcciEq; subst hcciEq
    have hlsNil : ls = [] := List.eq_nil_of_length_eq_zero hlsLen
    subst hlsNil
    cases hPeel
    have hFInstL : F.instL [] = F := vExpr_instL_closed0_sp [] hSt.1.1
    simp only [VExpr.instL, hFInstL] at hPref
    have heI : HasTypeCastB InBound bud env oc U v Γ e' (.const (lkNameToVName sn) []) :=
      .defeq hBuTy (by simpa [VExpr.apps] using hEqTy) heT
    have hNotZ : ¬ uTy.IsZero := fun hZ => by
      have hITy : HasTypeCastB InBound bud env oc U v Γ (.const (lkNameToVName sn) [])
          (.sort uTy) := by
        simpa [HasTypeCastB, VExpr.apps] using IsDefEqCastB.trans (.symm hEqTy) hEqTy
      exact structDepth0_not_prop_oc H htr.wf_cast.closed hM h1c hSD hITy (hZ v)
    have hFT : HasTypeCastB InBound bud env oc U v Γ F (.sort (.succ .zero)) :=
      isNonRec1Field_F_hasType htr.wf_cast.closed htr.wf_cast.curIdx_lt hSt
    have hITF : HasTypeCastB InBound bud env oc U v (F :: Γ) (.const (lkNameToVName sn) [])
        (.sort (.succ .zero)) :=
      .constDF hSt.2.1 rfl rfl (by simp) (by simp) .nil hSt.2.2.2.2.1
    have hB1 : InBound (VLevel.eval v (.succ .zero)) := hIB.2.1
    have hStepFail : ∀ {k0 r0},
        TrProjFieldPrefixCastB InBound bud env oc U v Γ (lkNameToVName sn) [] [] e' iv.isRec
          cv.numFields uTy.IsZero (.forallE F (.const (lkNameToVName sn) [])) k0 r0 →
        ∀ {dom0 body0 u0}, InBound (u0.eval v) →
          IsDefEqCastB InBound bud env oc U v Γ r0 (.forallE dom0 body0) (.sort u0) →
          k0 = 0 := by
      intro k0 r0 hp0; induction hp0 with
      | zero => intro _ _ _ _ _; rfl
      | @stepNonDep rPrev domP bodyP kP uP hPrev hBuP hEqP hnb ih =>
        intro dom0 body0 u0 hBu0 hEq0
        have hk0 : kP = 0 := ih hBuP hEqP
        subst hk0; cases hPrev
        have hPiP : HasTypeCastB InBound bud env oc U v Γ (.forallE domP bodyP) (.sort uP) :=
          .trans (.symm hEqP) hEqP
        obtain ⟨sP, hBsP, hDomP⟩ :=
          isDefEqCastB_pi_inv htr.wf_cast.closed hPi htr.wf_cast.curIdx_lt hPiP
        let p0 := mkStructProj (lkNameToVName sn) [F] [.succ .zero] [] [] e' 0
        have hp0F : HasTypeCastB InBound bud env oc U v Γ p0 F :=
          (mkStructProj_nonRec1Field_hasTypeCastB hIB htr.wf_cast.closed
            htr.wf_cast.curIdx_lt hSt heI).1
        have hCod := (hPiInj v hWf hBuP hB1 hBsP hFT hDomP hEqP).2 p0 hp0F (.succ .zero)
          hB1 hITF
        have hInstEq : bodyP.inst (.sort .zero) 0 = bodyP.inst p0 0 := by
          have aux : ∀ (e a b : VExpr) (k : Nat),
              e.hasBVar k = false → e.inst a k = e.inst b k := by
            intro e a b; induction e with
            | bvar i =>
              intro k hb; simp only [VExpr.hasBVar, beq_eq_false_iff_ne] at hb
              simp only [VExpr.inst, hb, ↓reduceIte]
            | sort _ | const _ _ => intro _ _; rfl
            | app _ _ ih1 ih2 =>
              intro k hb; simp only [VExpr.hasBVar, Bool.or_eq_false_iff] at hb
              simp only [VExpr.inst, ih1 k hb.1, ih2 k hb.2]
            | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
              intro k hb; simp only [VExpr.hasBVar, Bool.or_eq_false_iff] at hb
              simp only [VExpr.inst, ih1 k hb.1, ih2 (k + 1) hb.2]
          exact aux bodyP (.sort .zero) p0 0 hnb
        rw [← hInstEq, VExpr.inst] at hCod
        have hBad : IsDefEqCastB InBound bud env oc U v Γ (.forallE dom0 body0)
            (.const (lkNameToVName sn) []) (.sort (.succ .zero)) :=
          .symm (.trans hCod (.defeq_cast hEq0 (.trans (.symm hCod) hCod)))
        exact False.elim (pi_ne_structDepth0_oc H htr.wf_cast.closed hM h1c hSD hBad)
      | @stepDep rPrev domP bodyP projCur kP uP sP hPrev hBuP hEqP _ hBsP hDomP _ hRecP ih =>
        intro dom0 body0 u0 hBu0 hEq0
        have hk0 : kP = 0 := ih hBuP hEqP
        subst hk0; cases hPrev
        have hFDomP := (hPiInj v hWf hBuP hB1 hBsP hFT hDomP hEqP).1
        have hCurT : HasTypeCastB InBound bud env oc U v Γ projCur domP := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpT⟩ := hRecP
          exact hpT
        have hCurF : HasTypeCastB InBound bud env oc U v Γ projCur F :=
          .defeq hB1 (.symm hFDomP) hCurT
        have hCod := (hPiInj v hWf hBuP hB1 hBsP hFT hDomP hEqP).2 projCur hCurF (.succ .zero)
          hB1 hITF
        simp only [VExpr.inst] at hCod
        have hBad : IsDefEqCastB InBound bud env oc U v Γ (.forallE dom0 body0)
            (.const (lkNameToVName sn) []) (.sort (.succ .zero)) :=
          .symm (.trans hCod (.defeq_cast hEq0 (.trans (.symm hCod) hCod)))
        exact False.elim (pi_ne_structDepth0_oc H htr.wf_cast.closed hM h1c hSD hBad)
    have hCur0 : curIdx = 0 := hStepFail hPref hBu hEqPi
    subst hCur0
    cases hPref with
    | zero =>
      have hPiT : HasTypeCastB InBound bud env oc U v Γ (.forallE dom body) (.sort u) :=
        .trans (.symm hEqPi) hEqPi
      obtain ⟨s, hBs, hDomT⟩ :=
        isDefEqCastB_pi_inv htr.wf_cast.closed hPi htr.wf_cast.curIdx_lt hPiT
      have hFDom1 : IsDefEqCastB InBound bud env oc U v Γ F dom (.sort (.succ .zero)) :=
        (hPiInj v hWf hBu hB1 hBs hFT hDomT hEqPi).1
      have hDom1 : HasTypeCastB InBound bud env oc U v Γ dom (.sort (.succ .zero)) :=
        .trans (.symm hFDom1) hFDom1
      let projE0 : VExpr :=
        .app (.app (.app (.const (lkNameToVName sn).mkRec [.succ .zero])
          (.lam (.const (lkNameToVName sn) []) (dom.liftN 1 0))) (.lam F (.bvar 0))) e'
      have hRes := mkStructProj_nonRec1Field_hasTypeCastB_at hIB htr.wf_cast.closed
        htr.wf_cast.curIdx_lt hSt (s := .succ .zero) trivial hB1 hSt.2.2.2.2.2.2.1 heI hDom1 hFDom1
      refine ⟨by omega, .succ .zero, projE0, hB1, hDom1, fun hZ => False.elim (hNotZ hZ), ?_⟩
      simpa [hNonRec, hNf1, projE0] using hRes.2

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 IsNonRec1FieldStructInEnv
#assert_std3 AllFieldStructsNonRec1Field
#assert_std3 mkStructProj_nonRec1Field_eq
#assert_std3 mkStructProj_nonRec1Field_hasTypeCastB_at
#assert_std3 mkStructProj_nonRec1Field_hasTypeCastB
#assert_std3 structEta_eq_nonRec1Field
#assert_std3 projRed_eq_nonRec1Field
#assert_std3 mkStructProj_nonRec1Field_trProj
#assert_std3 trProjCastB_instL_of_dStructDepth0
#assert_std3 TrProjCastBCohWf
#assert_std3 trProjCastBCohWf_of_nonRec1Field
#assert_std3 trExprCastB_castB_coherent_ctx_wf
#assert_std3 trExprCastB_castB_coherent_wf
#assert_std3 TcDeltaCastMetaWf
#assert_std3 nonRec1Field_recProj_hasType_F_wf
#assert_std3 tcDeltaCastMetaWf_of_nonRec1Field
#assert_std3 TcEnvProjCastBMetaWf
#assert_std3 consts_tr_of_structProjEtaOk
#assert_std3 hasProj_wf_of_structProjEtaOk
#assert_std3 tcEnvProjCastBMetaWf_of_nonRec1Field

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaProj
