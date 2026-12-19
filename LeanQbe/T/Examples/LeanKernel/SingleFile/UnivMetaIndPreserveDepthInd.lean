/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepth
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 Inductive `DepthModel` Preservation for K-Targets & 1-Field Structs
(`SingleFile/UnivMetaIndPreserveDepthInd`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) companion to `UnivMetaIndPreserveDepth`
extending `DEnvModel` + `DOneCtorProjSem` across Phase-1 inductive families needed by `Cert.envNat`,
`empty → Eq → Quot → Nat → Bool → myId`, AND `bs_kissat` / `bs_cec` / `bs_arisca`:

1. **`dEnvModel_addInduct_propK`**: 100% general `Prop` K-target inductive (`decl.types = [it]`,
   `it.ctors = [c]`, `c.fields = []`, `decl.level = .zero`, `decl.isK = true`,
   `decl.largeElim = true`, arbitrary params & indices — simultaneously covers `True`, `Eq.{u}`,
   AND 4-index `NativeBinWp`!), discharging `iota`, `kDefEq`, `structEta`, and `unitEq`!
2. **`dEnvModel_addInduct_nonRec1FieldType`**: 100% general 0-param 0-index 1-ctor 1-field
   non-recursive `Sort 1` structure (`String` = `vStringDeclKw` and `ByteArray` =
   `vByteArrayDeclKw` in `bs_kissat`!), discharging `iota`, `projRed`, `structEta`, AND full
   `DOneCtorProjSem` preservation across `oc ∨ DeclOneCtorField` via `IsDProjMinor` +
   `dOneCtorProjSem_mono_M`!
3. Direct corollaries `dEnvModel_addFalse_dp`, `dEnvModel_addEq_dp`, `dEnvModel_addStringKw_dp`,
   and `dEnvModel_addByteArrayKw_dp`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepthInd

open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepth

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaIndPreserveDepthInd leaked arch imports: {arch.toList}"

private theorem params_map_eval_getD_di {U : Nat} {us : List Nat} (hlen : us.length = U) :
    (VLevel.params U).map (VLevel.eval (fun i => us.getD i 0)) = us := by
  apply List.ext_getElem (by simp [VLevel.params, hlen])
  intro i _ hi2
  simp [VLevel.params, VLevel.eval, List.getD, List.getElem?_eq_getElem hi2]

private theorem addInduct_prefix_defeqs_di (e0 : Spec.VEnv) (d0 : VInductDecl) :
    (d0.addRecs (d0.addCtors (d0.addIndTypes e0))).defeqs = e0.defeqs := by
  have hR : ∀ (k : Nat) (e : Spec.VEnv) (ts : List VInductType),
      (VInductDecl.addRecs.go d0 k e ts).defeqs = e.defeqs := fun k e ts => by
    induction ts generalizing k e with | nil => rfl | cons _ _ ih => exact ih _ _
  have hC : ∀ (ts : List VInductType) (e : Spec.VEnv),
      (ts.foldl (fun acc it => it.ctors.foldl
        (fun a c => a.addConstRaw c.name ⟨d0.uvars, d0.ctorTypeExpr it c⟩) acc) e).defeqs =
      e.defeqs := fun ts => by
    induction ts with
    | nil => intro _; rfl
    | cons it _ ih =>
      intro e; rw [List.foldl_cons, ih]
      clear ih; generalize it.ctors = cs
      induction cs generalizing e with | nil => rfl | cons _ _ ihc => exact ihc _
  have hI : ∀ (ts : List VInductType) (e : Spec.VEnv),
      (ts.foldl (fun acc it => acc.addConstRaw it.name ⟨d0.uvars, d0.indTypeExpr it⟩) e).defeqs =
      e.defeqs := fun ts => by
    induction ts with | nil => intro _; rfl | cons _ _ ih => intro e; exact ih _
  exact (hR 0 _ d0.types).trans ((hC d0.types _).trans (hI d0.types e0))

private theorem isDefEqB_mono_inBound_di {InBound1 InBound2 : Nat → Prop}
    (hIB : ∀ k, InBound1 k → InBound2 k) {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : IsDefEqB InBound1 bud env U v Γ e1 e2 A) :
    IsDefEqB InBound2 bud env U v Γ e1 e2 A := by
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq hb => exact .sortDF h1 h2 heq (hIB _ hb)
  | constDF hc h1 h2 w1 w2 heq hok => exact .constDF hc h1 h2 w1 w2 heq hok
  | appDF _ _ ih1 ih2 => exact .appDF ih1 ih2
  | lamDF hb _ _ ih1 ih2 => exact .lamDF (hIB _ hb) ih1 ih2
  | forallEDF hb1 hb2 _ _ ih1 ih2 => exact .forallEDF (hIB _ hb1) (hIB _ hb2) ih1 ih2
  | defeq hb _ _ ih1 ih2 => exact .defeq (hIB _ hb) ih1 ih2
  | beta hb _ _ _ ih1 ih2 ih3 => exact .beta (hIB _ hb) ih1 ih2 ih3
  | eta hb _ _ ih1 ih2 => exact .eta (hIB _ hb) ih1 ih2
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel ih1 ih2 ih3
  | extra hd hl hw hok => exact .extra hd hl hw hok

section DepthIndSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound)

/-! ## 1. General `Prop` K-Target Inductive Preservation (`dEnvModel_addInduct_propK`) -/

private theorem dEval_instList_di (M : VName → List Nat → H.Val) (v : Nat → Nat) :
    ∀ (args : List VExpr) (e : VExpr) (ρ : List H.Val),
      dEval H M v ρ (e.instList args) =
        dEval H M v ((args.map (dEval H M v ρ)).reverse ++ ρ) e
  | [], _, _ => rfl
  | a :: rs, e, ρ => by
    have h1 := dEval_instList_di M v rs (e.inst a rs.length) ρ
    simp only [VExpr.instList, List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append] at h1 ⊢
    rw [h1]
    have h2 := dEval_inst H M v e a (rs.map (dEval H M v ρ)).reverse ρ
    simpa [List.length_reverse, List.length_map] using h2

private theorem dEval_closedN_append_di (M : VName → List Nat → H.Val) (v : Nat → Nat)
    {e : VExpr} {ρ1 ρ2 : List H.Val} (hcl : e.ClosedN ρ1.length) :
    dEval H M v (ρ1 ++ ρ2) e = dEval H M v ρ1 e := by
  have h := dEval_liftN H M v e ρ1 ρ2 []
  simp only [List.append_nil, VExpr.liftN_closed hcl] at h
  exact h

private theorem vTelescopeWF_closedN_di {env : Spec.VEnv} {U : Nat} (hcl : env.Closed) :
    ∀ {Γ tele : List VExpr}, VTelescopeWF env U Γ tele →
      ∀ (i : Nat) (hi : i < tele.length), (tele[i]'hi).ClosedN (Γ.length + i) :=
  fun ht i hi => vTelescopeWF_closedN hcl ht i hi

private theorem vIndexArgsWFB_to_dTeleMem_di {bud1 : VBudget} {env1 : Spec.VEnv}
    {M1 : VName → List Nat → H.Val} (hcl1 : env1.Closed) (hM1 : DEnvModel H bud1 env1 M1)
    {U P : Nat} {v : Nat → Nat} {Γ : List VExpr} {ρ : List H.Val} (hρ : DCtxRel H M1 v Γ ρ)
    (hρL : ρ.length = P) :
    ∀ {prev args Js : List VExpr},
      (∀ (i : Nat) (hi : i < Js.length), (Js[i]'hi).ClosedN (prev.length + P + i)) →
      VIndexArgsWFB InBound bud1 env1 U P 0 v Γ prev args Js →
      DTeleMem H M1 v ((prev.map (dEval H M1 v ρ)).reverse ++ ρ) Js
        (args.map (dEval H M1 v ρ)) := by
  intro prev args Js hCl h; induction h with
  | nil => exact .nil
  | @cons prev0 a0 _ J0 Js0 ha _ ih =>
    have hT := (dEval_sound H hcl1 hM1 (isDefEqB_to_castB ha) hρ).2
    rw [dEval_instList_di H M1 v (VExpr.bvars P 0 ++ prev0) J0 ρ] at hT
    have hbv := dEval_bvars H M1 v ρ P 0 (by simp [hρL])
    simp only [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hρL)] at hbv
    have hEqρ : ((VExpr.bvars P 0 ++ prev0).map (dEval H M1 v ρ)).reverse ++ ρ =
        ((prev0.map (dEval H M1 v ρ)).reverse ++ ρ) ++ ρ := by
      rw [List.map_append, hbv, List.reverse_append, List.reverse_reverse, List.append_assoc]
    rw [hEqρ] at hT
    have hJ0Cl : J0.ClosedN ((prev0.map (dEval H M1 v ρ)).reverse ++ ρ).length := by
      simpa [List.length_append, List.length_reverse, List.length_map, hρL] using
        hCl 0 (Nat.zero_lt_succ _)
    rw [dEval_closedN_append_di H M1 v hJ0Cl] at hT
    refine .cons hT ?_
    have hCl' : ∀ (i : Nat) (hi : i < Js0.length),
        (Js0[i]'hi).ClosedN ((prev0 ++ [a0]).length + P + i) := fun i hi => by
      have h1 := hCl (i + 1) (Nat.succ_lt_succ hi)
      simpa [List.length_append, Nat.add_assoc, Nat.add_comm 1] using h1
    simpa [List.map_append, List.reverse_append, List.append_assoc] using ih hCl'

private theorem dEval_shiftRec_di {M1 : VName → List Nat → H.Val} {decl : VInductDecl}
    (hLE : decl.largeElim = true) {us : List Nat} (hl : us.length = decl.recUvars)
    (e : VExpr) (ρ : List H.Val) :
    dEval H M1 (fun i => us.getD i 0) ρ (decl.shiftRec e) =
      dEval H M1 (fun i => (usIndOfRec decl us).getD i 0) ρ e := by
  simp only [VInductDecl.shiftRec, hLE, ↓reduceIte, dEval_instL]
  have hrecU : decl.recUvars = decl.uvars + 1 := by simp [VInductDecl.recUvars, hLE]
  rw [hrecU] at hl
  have hvEq : (fun i => (decl.indLvlsInRec.map (VLevel.eval fun j => us.getD j 0)).getD i 0) =
      (fun i => (usIndOfRec decl us).getD i 0) := by
    funext i; cases us with
    | nil => cases hl
    | cons _ rest =>
      have hrl : rest.length = decl.uvars := Nat.succ.inj hl
      simp only [VInductDecl.indLvlsInRec, hLE, ↓reduceIte, usIndOfRec, List.map_map,
        VLevel.params, List.getD, List.getElem?_map]
      by_cases hi : i < decl.uvars
      · simp [hi, VLevel.shift, VLevel.eval, List.getElem?_eq_getElem (hrl.symm ▸ hi)]
      · simp [hi, List.getElem?_eq_none (show rest.length ≤ i by omega)]
  rw [hvEq]

private theorem dIndLvlsInRec_map_eval_di {decl : VInductDecl} (hLE : decl.largeElim = true)
    {us : List Nat} (hl : us.length = decl.recUvars) :
    decl.indLvlsInRec.map (VLevel.eval fun i => us.getD i 0) = usIndOfRec decl us := by
  have hrecU : decl.recUvars = decl.uvars + 1 := by simp [VInductDecl.recUvars, hLE]
  rw [hrecU] at hl
  cases us with
  | nil => cases hl
  | cons _ rest =>
    have hrl : rest.length = decl.uvars := Nat.succ.inj hl
    apply List.ext_getElem (by simp [VInductDecl.indLvlsInRec, hLE, VLevel.params, usIndOfRec, hrl])
    intro i _ hi2
    simp only [VInductDecl.indLvlsInRec, hLE, ↓reduceIte, usIndOfRec, List.drop_succ_cons,
      List.drop_zero] at hi2 ⊢
    simp only [List.map_map, VLevel.params, List.getElem_map, List.getElem_range,
      Function.comp_apply, VLevel.shift, VLevel.eval, List.getD, List.getElem?_cons_succ,
      List.getElem?_eq_getElem hi2, Option.getD_some]

private theorem dTeleMem_map_shiftRec_di {M1 : VName → List Nat → H.Val} {decl : VInductDecl}
    (hLE : decl.largeElim = true) {us : List Nat} (hl : us.length = decl.recUvars) :
    ∀ {ρ : List H.Val} {tele : List VExpr} {vs : List H.Val},
      DTeleMem H M1 (fun i => us.getD i 0) ρ (tele.map decl.shiftRec) vs ↔
      DTeleMem H M1 (fun i => (usIndOfRec decl us).getD i 0) ρ tele vs := by
  intro ρ tele vs; induction tele generalizing ρ vs with
  | nil => exact ⟨fun h => by cases h; exact .nil, fun h => by cases h; exact .nil⟩
  | cons A rs ih =>
    constructor
    · intro h; cases h with | cons hx htl =>
      rw [dEval_shiftRec_di H hLE hl] at hx; exact .cons hx (ih.mp htl)
    · intro h; cases h with | cons hx htl =>
      exact .cons (by rw [dEval_shiftRec_di H hLE hl]; exact hx) (ih.mpr htl)

private theorem dTeleMem_shift_indices_di {M1 : VName → List Nat → H.Val} {decl : VInductDecl}
    (hLE : decl.largeElim = true) {us : List Nat} (hl : us.length = decl.recUvars)
    (extra psRev : List H.Val) :
    ∀ (idxs : List VExpr) (vs pre : List H.Val),
      DTeleMem H M1 (fun i => us.getD i 0) (pre ++ extra ++ psRev)
        (idxs.mapIdx fun j idx => (decl.shiftRec idx).liftN extra.length (pre.length + j)) vs ↔
      DTeleMem H M1 (fun i => (usIndOfRec decl us).getD i 0) (pre ++ psRev) idxs vs := by
  intro idxs; induction idxs with
  | nil => intro vs pre; exact ⟨fun h => by cases h; exact .nil, fun h => by cases h; exact .nil⟩
  | cons A rs ih =>
    intro vs pre
    have hL := dEval_liftN H M1 (fun i => us.getD i 0) (decl.shiftRec A) pre extra psRev
    have hSh := dEval_shiftRec_di (M1 := M1) H hLE hl A (pre ++ psRev)
    have hMap : (A :: rs).mapIdx (fun j idx =>
        (decl.shiftRec idx).liftN extra.length (pre.length + j)) =
      (decl.shiftRec A).liftN extra.length pre.length ::
        rs.mapIdx (fun j idx =>
          (decl.shiftRec idx).liftN extra.length ((pre.length + 1) + j)) := by
      simp only [List.mapIdx_cons, Nat.add_zero]
      congr 1
      apply List.ext_getElem (by simp)
      intro j hj1 _
      simp only [List.getElem_mapIdx]
      congr 1; omega
    rw [hMap]
    constructor
    · intro h; cases h with | @cons _ _ _ x xs hx htl =>
      rw [hL, hSh] at hx
      exact .cons hx ((ih xs (x :: pre)).mp
        (by simpa [List.cons_append, List.length_cons] using htl))
    · intro h; cases h with | @cons _ _ _ x xs hx htl =>
      exact .cons (by rw [hL, hSh]; exact hx)
        (by simpa [List.cons_append, List.length_cons] using (ih xs (x :: pre)).mpr htl)

private theorem dEval_bvars_ps_idxs_di (M : VName → List Nat → H.Val) (v : Nat → Nat)
    {ps mid idxs : List H.Val} {P Mlen J : Nat}
    (hP : ps.length = P) (hM : mid.length = Mlen) (hJ : idxs.length = J) :
    ((VExpr.bvars P (J + Mlen) ++ VExpr.bvars J 0).map
      (dEval H M v (idxs.reverse ++ mid ++ ps.reverse))) = ps ++ idxs := by
  rw [List.map_append]
  have h1 := dEval_bvars H M v (idxs.reverse ++ mid ++ ps.reverse) P (J + Mlen)
    (by simp [hP, hM, hJ]; omega)
  have h2 := dEval_bvars H M v (idxs.reverse ++ mid ++ ps.reverse) J 0
    (by simp [hP, hM, hJ])
  rw [h1, h2, List.drop_left' (by simp [hJ, hM]), List.drop_zero, List.append_assoc,
    List.take_left' (by simp [hJ]), List.take_of_length_le (by simp [hP]),
    List.reverse_reverse, List.reverse_reverse]

private theorem dTeleMem_singleton_inv {M : VName → List Nat → H.Val} {v : Nat → Nat}
    {ρ : List H.Val} {A : VExpr} {xs : List H.Val}
    (h : DTeleMem H M v ρ [A] xs) :
    ∃ x, xs = [x] ∧ H.mem x (effCar H (dEval H M v ρ A)) := by
  cases h with
  | @cons _ _ _ x xs' hx htl =>
    cases htl
    exact ⟨x, rfl, hx⟩

private theorem dTeleMem_pair_inv {M : VName → List Nat → H.Val} {v : Nat → Nat}
    {ρ : List H.Val} {A B : VExpr} {xs : List H.Val}
    (h : DTeleMem H M v ρ [A, B] xs) :
    ∃ x y, xs = [x, y] ∧ H.mem x (effCar H (dEval H M v ρ A)) ∧
      H.mem y (effCar H (dEval H M v (x :: ρ) B)) := by
  cases h with
  | @cons _ _ _ x xs' hx htl =>
    obtain ⟨y, rfl, hy⟩ := dTeleMem_singleton_inv H htl
    exact ⟨x, y, rfl, hx, hy⟩

private noncomputable def propKM1 (M : VName → List Nat → H.Val) (decl : VInductDecl)
    (it : VInductType) (c : VInductCtor) : VName → List Nat → H.Val := fun nm us =>
  if nm = it.name then
    dCurriedLam H M (fun i => us.getD i 0) [] (decl.params ++ it.indices) (fun _ => dProp H 0)
  else if nm = c.name then
    dCurriedLam H M (fun i => us.getD i 0) [] decl.params (fun _ => H.empty)
  else M nm us

private noncomputable def propKRecBody (M : VName → List Nat → H.Val) (decl : VInductDecl)
    (it : VInductType) (c : VInductCtor) (us_rec : List Nat) (ρ : List H.Val) : H.Val :=
  let v_ind := fun i => (usIndOfRec decl us_rec).getD i 0
  let maj := ρ.getD 0 (dDefault H)
  let idxs := ((ρ.drop 1).take it.indices.length).reverse
  let minor := ρ.getD (1 + it.indices.length) (dDefault H)
  let mot := ρ.getD (2 + it.indices.length) (dDefault H)
  let psRev := ρ.drop (3 + it.indices.length)
  @ite _ (idxs = c.indices.map (dEval H (propKM1 H M decl it c) v_ind psRev))
    (Classical.propDecidable _) minor (effPt H (dFoldApps H mot (idxs ++ [maj])))

private def propKRecTele (decl : VInductDecl) (it : VInductType) : List VExpr :=
  decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
  it.indices.mapIdx (fun j idx =>
    (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j) ++
  [VExpr.apps (.const it.name decl.indLvlsInRec)
    (VExpr.bvars decl.numParams (it.indices.length + decl.types.length + decl.allCtors.length) ++
     VExpr.bvars it.indices.length 0)]

private noncomputable def propKM (M : VName → List Nat → H.Val) (decl : VInductDecl)
    (it : VInductType) (c : VInductCtor) : VName → List Nat → H.Val := fun nm us =>
  if nm = it.name.mkRec then
    dCurriedLam H (propKM1 H M decl it c) (fun i => us.getD i 0) [] (propKRecTele decl it)
      (propKRecBody H M decl it c us)
  else propKM1 H M decl it c nm us

private theorem propK_recCore {env : Spec.VEnv} {M : VName → List Nat → H.Val}
    {decl : VInductDecl} {it : VInductType} {c : VInductCtor}
    (huses : EnvUsesOnlyDeclared env) (hwf : decl.WF env)
    (hts : decl.types = [it]) (hcs : it.ctors = [c]) (hfs : c.fields = [])
    (hLE : decl.largeElim = true)
    (us : List Nat) (hl : us.length = decl.recUvars) (xs : List H.Val)
    (hxs : DTeleMem H (propKM1 H M decl it c) (fun i => us.getD i 0) [] (propKRecTele decl it) xs) :
    let M1 := propKM1 H M decl it c
    let v_rec := fun i => us.getD i 0
    let v_ind := fun i => (usIndOfRec decl us).getD i 0
    ∃ ps mot min idxs maj,
      xs = ps ++ [mot, min] ++ idxs ++ [maj] ∧
      ps.length = decl.numParams ∧ idxs.length = it.indices.length ∧
      DTeleMem H M v_ind [] decl.params ps ∧
      DTeleMem H M v_ind ps.reverse it.indices idxs ∧
      maj = H.empty ∧
      H.mem min (effCar H (dFoldApps H mot
        (c.indices.map (dEval H M1 v_ind ps.reverse) ++ [H.empty]))) ∧
      propKRecBody H M decl it c us (xs.reverse ++ []) =
        @ite _ (idxs = c.indices.map (dEval H M1 v_ind ps.reverse)) (Classical.propDecidable _)
          min (effPt H (dFoldApps H mot (idxs ++ [H.empty]))) ∧
      dEval H M1 v_rec (xs.reverse ++ [])
        (VExpr.apps (.bvar (it.indices.length + 1 + 1))
          (VExpr.bvars it.indices.length 1 ++ [.bvar 0])) =
        dFoldApps H mot (idxs ++ [H.empty]) := by
  intro M1 v_rec v_ind
  have hnd := hwf.names_nodup
  simp only [VInductDecl.allDeclaredNames, hts, hcs, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.nodup_cons, List.mem_cons, not_or] at hnd
  have hneIC : it.name ≠ c.name := hnd.1.1
  have hAllCtors : decl.allCtors = [(0, c)] := by
    simp [VInductDecl.allCtors, VInductDecl.allCtors.go, hts, hcs]
  have hRecF : decl.recFieldsOf c = [] := by
    simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, hfs]
  have hPU := UnivMetaIndPreserveDepth.vTelescopeWF_usesOnlyDeclared huses
    (fun _ h => False.elim (List.not_mem_nil h)) hwf.params_wf
  have hIU := UnivMetaIndPreserveDepth.vTelescopeWF_usesOnlyDeclared huses
    (fun B hB => hPU B (List.mem_reverse.mp hB)) (hwf.indices_wf it (by simp [hts]))
  have hM1Old : ∀ e : VExpr, e.hasConst (fun n => (env.constants n).isNone) = false →
      ∀ v ρ, dEval H M1 v ρ e = dEval H M v ρ e := fun e he v ρ =>
    dEval_hasConst_false H he (fun nm _ hnm => by
      have h1 : nm ≠ it.name := fun h => by
        rw [h, hwf.names_fresh _ (by simp [VInductDecl.allDeclaredNames, hts, hcs])] at hnm
        cases hnm
      have h2 : nm ≠ c.name := fun h => by
        rw [h, hwf.names_fresh _ (by simp [VInductDecl.allDeclaredNames, hts, hcs])] at hnm
        cases hnm
      simp [M1, propKM1, h1, h2]) v ρ
  have hDTeleM1_eq : ∀ {tele : List VExpr},
      (∀ A ∈ tele, A.hasConst (fun n => (env.constants n).isNone) = false) →
      ∀ {v ρ ys}, DTeleMem H M1 v ρ tele ys ↔ DTeleMem H M v ρ tele ys := by
    intro tele htu v ρ ys; induction tele generalizing ρ ys with
    | nil => exact ⟨fun h => by cases h; exact .nil, fun h => by cases h; exact .nil⟩
    | cons A rs ih =>
      constructor
      · intro h; cases h with | cons hx htl =>
        rw [hM1Old A (htu A List.mem_cons_self)] at hx
        exact .cons hx ((ih fun B hB => htu B (List.mem_cons_of_mem _ hB)).mp htl)
      · intro h; cases h with | cons hx htl =>
        exact .cons (by rw [hM1Old A (htu A List.mem_cons_self)]; exact hx)
          ((ih fun B hB => htu B (List.mem_cons_of_mem _ hB)).mpr htl)
  have hMotiveTeleEq : decl.motiveTele =
      [VExpr.foralls (it.indices.map decl.shiftRec ++
        [VExpr.apps (.const it.name decl.indLvlsInRec)
          (VExpr.bvars decl.numParams it.indices.length ++ VExpr.bvars it.indices.length 0)])
        (.sort (.param 0))] := by
    simp [VInductDecl.motiveTele, VInductDecl.motiveBase, VInductDecl.elimLevel, hts, hLE,
      VExpr.liftN_zero, VExpr.foralls, List.foldr_append]
  have hMinorTeleEq : decl.minorTele =
      [VExpr.apps (.bvar 0)
        (c.indices.map (fun idx => (decl.shiftRec idx).liftN 1 0) ++
         [VExpr.apps (.const c.name decl.indLvlsInRec) (VExpr.bvars decl.numParams 1)])] := by
    simp [VInductDecl.minorTele, VInductDecl.minorBase, hAllCtors, hfs, hRecF, hts,
      VExpr.foralls, VExpr.bvars, VExpr.liftN_zero]
  dsimp only [propKRecTele] at hxs
  obtain ⟨xs1234, xs5, rfl, h1234, h5⟩ := hxs.split_append
  obtain ⟨xs123, idxs, rfl, h123, h4⟩ := h1234.split_append
  obtain ⟨xs12, mns, rfl, h12, h3⟩ := h123.split_append
  obtain ⟨ps, ms, rfl, h1, h2⟩ := h12.split_append
  have hpsM : DTeleMem H M v_ind [] decl.params ps :=
    (hDTeleM1_eq hPU).mp ((dTeleMem_map_shiftRec_di H hLE hl).mp h1)
  have hpsL : ps.length = decl.numParams := hpsM.length_eq
  rw [hMotiveTeleEq] at h2
  obtain ⟨mot, rfl, _⟩ := dTeleMem_singleton_inv H h2
  rw [hMinorTeleEq] at h3
  obtain ⟨min, rfl, hmin⟩ := dTeleMem_singleton_inv H h3
  have htsLen : decl.types.length + decl.allCtors.length = 2 := by simp [hts, hAllCtors]
  have htsLen2 : it.indices.length + decl.types.length + decl.allCtors.length =
      it.indices.length + 2 := by simp [hts, hAllCtors]
  rw [htsLen] at h4; rw [htsLen2] at h5
  have hidxsM : DTeleMem H M v_ind ps.reverse it.indices idxs := (hDTeleM1_eq hIU).mp
    ((dTeleMem_shift_indices_di H hLE hl [min, mot] ps.reverse it.indices idxs []).mp
      (by simpa [List.reverse_append, List.append_assoc] using h4))
  have hidxsL : idxs.length = it.indices.length := hidxsM.length_eq
  obtain ⟨maj, rfl, hmaj⟩ := dTeleMem_singleton_inv H h5
  have hMajTy : dEval H M1 v_rec (idxs.reverse ++ [min, mot] ++ ps.reverse)
      (VExpr.apps (.const it.name decl.indLvlsInRec)
        (VExpr.bvars decl.numParams (it.indices.length + 2) ++ VExpr.bvars it.indices.length 0)) =
      dProp H 0 := by
    rw [dEval_apps,
      dEval_bvars_ps_idxs_di H M1 v_rec hpsL (show [min, mot].length = 2 from rfl) hidxsL]
    dsimp only [v_rec]
    simp only [dEval, dIndLvlsInRec_map_eval_di hLE hl, M1, propKM1, ↓reduceIte]
    exact dFoldApps_dCurriedLam H (DTeleMem.append H hpsM (by simpa [v_ind] using hidxsM))
  have hmajEq : maj = H.empty := by
    have h5' : H.mem maj (effCar H (dEval H M1 v_rec (idxs.reverse ++ [min, mot] ++ ps.reverse)
        (VExpr.apps (.const it.name decl.indLvlsInRec)
          (VExpr.bvars decl.numParams (it.indices.length + 2) ++
           VExpr.bvars it.indices.length 0)))) := by
      have hSt : (ps ++ [mot] ++ [min] ++ idxs).reverse ++ [] =
          idxs.reverse ++ [min, mot] ++ ps.reverse := by
        simp [List.reverse_append, List.append_assoc]
      rw [hSt] at hmaj; exact hmaj
    rw [hMajTy, effCar_dProp] at h5'; exact H.mem_singleton.mp h5'
  subst hmajEq
  have hMinTy : dEval H M1 v_rec (mot :: ps.reverse)
      (VExpr.apps (.bvar 0)
        (c.indices.map (fun idx => (decl.shiftRec idx).liftN 1 0) ++
         [VExpr.apps (.const c.name decl.indLvlsInRec) (VExpr.bvars decl.numParams 1)])) =
      dFoldApps H mot (c.indices.map (dEval H M1 v_ind ps.reverse) ++ [H.empty]) := by
    rw [dEval_apps]; simp only [dEval, List.getD_cons_zero, List.map_append, List.map_map,
      List.map_singleton]
    congr 1; congr 1
    · apply List.map_congr_left; intro e _; dsimp only [Function.comp_apply]
      have hL := dEval_liftN H M1 v_rec (decl.shiftRec e) [] [mot] ps.reverse
      dsimp only [v_rec, v_ind] at hL ⊢
      rw [dEval_shiftRec_di (M1 := M1) H hLE hl] at hL; exact hL
    · congr 1; rw [dEval_apps]
      have hb := dEval_bvars H M1 v_rec (mot :: ps.reverse) decl.numParams 1 (by simp [hpsL]; omega)
      rw [hb]; dsimp only [v_rec]
      simp only [List.drop_succ_cons, List.drop_zero,
        List.take_of_length_le (by simp [hpsL] : ps.reverse.length ≤ decl.numParams),
        List.reverse_reverse, dEval, dIndLvlsInRec_map_eval_di hLE hl, M1, propKM1, hneIC.symm,
        ↓reduceIte]
      exact dFoldApps_dCurriedLam H hpsM
  have hmin' : H.mem min (effCar H (dFoldApps H mot
      (c.indices.map (dEval H M1 v_ind ps.reverse) ++ [H.empty]))) := by
    have h3' : H.mem min (effCar H (dEval H M1 v_rec (mot :: ps.reverse)
        (VExpr.apps (.bvar 0)
          (c.indices.map (fun idx => (decl.shiftRec idx).liftN 1 0) ++
           [VExpr.apps (.const c.name decl.indLvlsInRec) (VExpr.bvars decl.numParams 1)])))) := by
      have hSt : (ps ++ [mot]).reverse ++ [] = mot :: ps.reverse := by simp [List.reverse_append]
      rw [hSt] at hmin; exact hmin
    rwa [hMinTy] at h3'
  have hStack : (((ps ++ [mot]) ++ [min]) ++ idxs ++ [H.empty]).reverse ++ [] =
      H.empty :: idxs.reverse ++ [min, mot] ++ ps.reverse := by
    simp [List.reverse_append, List.append_assoc]
  have hGetMin : (H.empty :: idxs.reverse ++ [min, mot] ++ ps.reverse).getD
      (1 + it.indices.length) (dDefault H) = min := by
    simp only [List.getD, List.cons_append, List.nil_append, List.append_assoc]
    have h1' : (H.empty :: (idxs.reverse ++ min :: mot :: ps.reverse))[1 + it.indices.length]? =
        (idxs.reverse ++ min :: mot :: ps.reverse)[it.indices.length]? := by
      rw [Nat.add_comm 1]; rfl
    rw [h1', List.getElem?_append_right (by simp [hidxsL])]; simp [hidxsL]
  have hGetMot : (H.empty :: idxs.reverse ++ [min, mot] ++ ps.reverse).getD
      (2 + it.indices.length) (dDefault H) = mot := by
    simp only [List.getD, List.cons_append, List.nil_append, List.append_assoc]
    have h1' : (H.empty :: (idxs.reverse ++ min :: mot :: ps.reverse))[2 + it.indices.length]? =
        (idxs.reverse ++ min :: mot :: ps.reverse)[it.indices.length + 1]? := by
      rw [show 2 + it.indices.length = (it.indices.length + 1) + 1 by omega]; rfl
    rw [h1', List.getElem?_append_right (by simp [hidxsL])]; simp [hidxsL]
  have hDropPs : (H.empty :: idxs.reverse ++ [min, mot] ++ ps.reverse).drop
      (3 + it.indices.length) = ps.reverse := by
    rw [List.drop_left' (by simp [hidxsL]; omega)]
  have hTakeIdxs : (((H.empty :: idxs.reverse ++ [min, mot] ++ ps.reverse).drop 1).take
      it.indices.length).reverse = idxs := by
    simp only [List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_assoc]
    rw [List.take_left' (by simp [hidxsL]), List.reverse_reverse]
  have hRet : dEval H M1 v_rec (H.empty :: idxs.reverse ++ [min, mot] ++ ps.reverse)
      (VExpr.apps (.bvar (it.indices.length + 1 + 1))
        (VExpr.bvars it.indices.length 1 ++ [.bvar 0])) =
      dFoldApps H mot (idxs ++ [H.empty]) := by
    rw [dEval_apps]; simp only [dEval, List.map_append, List.map_singleton]
    have hgz : (H.empty :: idxs.reverse ++ [min, mot] ++ ps.reverse).getD 0 (dDefault H) =
        H.empty := rfl
    have hgm : (H.empty :: idxs.reverse ++ [min, mot] ++ ps.reverse).getD
        (it.indices.length + 1 + 1) (dDefault H) = mot := by
      rw [show it.indices.length + 1 + 1 = 2 + it.indices.length by omega]; exact hGetMot
    have hbv := dEval_bvars H M1 v_rec (H.empty :: idxs.reverse ++ [min, mot] ++ ps.reverse)
      it.indices.length 1 (by simp [hidxsL]; omega)
    rw [hgz, hgm, hbv, hTakeIdxs]
  exact ⟨ps, mot, min, idxs, H.empty, by simp [List.append_assoc], hpsL, hidxsL, hpsM, hidxsM,
    rfl, hmin',
    by rw [hStack]; dsimp only [propKRecBody]; rw [hTakeIdxs, hGetMin, hGetMot, hDropPs]; rfl,
    by rw [hStack]; exact hRet⟩

private theorem propK_cIdxMem {bud : VBudget} {env : Spec.VEnv} {M : VName → List Nat → H.Val}
    {decl : VInductDecl} {it : VInductType} {c : VInductCtor}
    {okInd : List Nat → Prop} {InBoundInd : Nat → Prop}
    (hIB : ∀ k, InBoundInd k → InBound k)
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : DEnvModel H bud env M)
    (hwfb : InductWFB InBoundInd bud env decl okInd)
    (hts : decl.types = [it]) (hcs : it.ctors = [c]) (hfs : c.fields = [])
    (hlev : decl.level = .zero)
    (us : List Nat) (hl : us.length = decl.uvars) (hok : okInd us)
    (ps : List H.Val) (hps : DTeleMem H M (fun i => us.getD i 0) [] decl.params ps) :
    DTeleMem H M (fun i => us.getD i 0) ps.reverse it.indices
      (c.indices.map (dEval H (propKM1 H M decl it c) (fun i => us.getD i 0) ps.reverse)) := by
  have hwf := hwfb.wf
  have hd0 : 0 < decl.types.length := by simp [hts]
  have hit0 : decl.types[0]'hd0 = it := by simp [hts]
  have hPU := UnivMetaIndPreserveDepth.vTelescopeWF_usesOnlyDeclared huses
    (fun _ h => False.elim (List.not_mem_nil h)) hwf.params_wf
  have hIU := UnivMetaIndPreserveDepth.vTelescopeWF_usesOnlyDeclared huses
    (fun B hB => hPU B (List.mem_reverse.mp hB)) (hwf.indices_wf it (by simp [hts]))
  let M1 := propKM1 H M decl it c
  have hM1Old : ∀ e : VExpr, e.hasConst (fun n => (env.constants n).isNone) = false →
      ∀ v ρ, dEval H M1 v ρ e = dEval H M v ρ e := fun e he v ρ =>
    dEval_hasConst_false H he (fun nm _ hnm => by
      have h1 : nm ≠ it.name := fun h => by
        rw [h, hwf.names_fresh _ (by simp [VInductDecl.allDeclaredNames, hts, hcs])] at hnm
        cases hnm
      have h2 : nm ≠ c.name := fun h => by
        rw [h, hwf.names_fresh _ (by simp [VInductDecl.allDeclaredNames, hts, hcs])] at hnm
        cases hnm
      simp [M1, propKM1, h1, h2]) v ρ
  have hDTeleM1_eq : ∀ {tele : List VExpr},
      (∀ A ∈ tele, A.hasConst (fun n => (env.constants n).isNone) = false) →
      ∀ {v ρ xs}, DTeleMem H M1 v ρ tele xs ↔ DTeleMem H M v ρ tele xs := by
    intro tele htu v ρ xs; induction tele generalizing ρ xs with
    | nil => exact ⟨fun h => by cases h; exact .nil, fun h => by cases h; exact .nil⟩
    | cons A rs ih =>
      constructor
      · intro h; cases h with | cons hx htl =>
        rw [hM1Old A (htu A List.mem_cons_self)] at hx
        exact .cons hx ((ih fun B hB => htu B (List.mem_cons_of_mem _ hB)).mp htl)
      · intro h; cases h with | cons hx htl =>
        exact .cons (by rw [hM1Old A (htu A List.mem_cons_self)]; exact hx)
          ((ih fun B hB => htu B (List.mem_cons_of_mem _ hB)).mpr htl)
  have hM1IndModel : DEnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env) M1 := by
    refine ⟨fun nm ci us0 hc0 hl0 hok0 => ?_, fun df us0 hd0' hl0 hok0 => ?_⟩
    · by_cases hI : nm = it.name
      · subst hI
        have hc0' := addIndTypes_lookup_getElem hwf hd0; rw [hit0] at hc0'
        rw [hc0'] at hc0; cases hc0
        simp only [M1, propKM1, ↓reduceIte, VInductDecl.indTypeExpr, hlev, dEval_foralls]
        rw [dCurriedPi_ext_M H (fun A hA ρ =>
            hM1Old A ((List.mem_append.mp hA).elim (hPU A) (hIU A)) _ ρ) (fun _ => rfl)]
        exact dCurriedLam_mem_dCurriedPi H fun _ _ => by
          simpa only [dEval, VLevel.eval, dSort_pos H H.inBound_zero] using dProp0_mem_dU0 H
      · have hcOld : env.constants nm = some ci := by
          simpa [VInductDecl.addIndTypes, hts, Spec.VEnv.addConstRaw, hI] using hc0
        have hokOld : bud.okConst nm us0 := by
          simpa [addIndTypesBudget, VInductDecl.indNames, hts, hI] using hok0
        have hneC : nm ≠ c.name := fun h => by
          rw [h, hwf.names_fresh _ (by simp [VInductDecl.allDeclaredNames, hts, hcs])] at hcOld
          cases hcOld
        simp only [M1, propKM1, hI, hneC, ↓reduceIte]
        rw [hM1Old _ (huses.1 nm ci hcOld)]
        exact hM.consts_ok nm ci us0 hcOld hl0 hokOld
    · have hdOld : env.defeqs df := by
        simpa [VInductDecl.addIndTypes, hts, Spec.VEnv.addConstRaw] using hd0'
      have hu := huses.2 df hdOld
      dsimp only; rw [hM1Old _ hu.1, hM1Old _ hu.2.1, hM1Old _ hu.2.2]
      exact hM.defeqs_ok df us0 hdOld hl0 hok0
  have hDTeleToCtx : ∀ {v : Nat → Nat} {tele : List VExpr} {xs : List H.Val},
      DTeleMem H M1 v [] tele xs → DCtxRel H M1 v tele.reverse xs.reverse := by
    intro v tele xs h
    have haux : ∀ {Γ0 : List VExpr} {ρ0 : List H.Val} {t : List VExpr} {ys : List H.Val},
        DCtxRel H M1 v Γ0 ρ0 → DTeleMem H M1 v ρ0 t ys →
        DCtxRel H M1 v (t.reverse ++ Γ0) (ys.reverse ++ ρ0) := by
      intro Γ0 ρ0 t ys hΓ ht; induction ht generalizing Γ0 with
      | nil => exact hΓ
      | cons hx _ ih =>
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
        exact ih (.cons hΓ hx)
    simpa using haux .nil h
  have hcl1 : (decl.addIndTypes env).Closed := VInductDecl.closed_addIndTypes hcl hwf.synth_closed
  have hia := ((hwfb.ok_valid us hl hok).2.2.2 it (by simp [hts]) c (by simp [hcs])).2
  rw [hfs] at hia; simp only [List.length_nil, List.reverse_nil, List.nil_append] at hia
  have hiaIB : VIndexArgsWFB InBound (addIndTypesBudget bud decl okInd) (decl.addIndTypes env)
      decl.uvars decl.numParams 0 (fun i => us.getD i 0) decl.params.reverse [] c.indices
      it.indices := by
    have hlift : ∀ {prev args Js},
        VIndexArgsWFB InBoundInd (addIndTypesBudget bud decl okInd) (decl.addIndTypes env)
          decl.uvars decl.numParams 0 (fun i => us.getD i 0) decl.params.reverse prev args Js →
        VIndexArgsWFB InBound (addIndTypesBudget bud decl okInd) (decl.addIndTypes env)
          decl.uvars decl.numParams 0 (fun i => us.getD i 0) decl.params.reverse prev args Js := by
      intro prev args Js h; induction h with
      | nil => exact .nil
      | cons ha _ ih => exact .cons (isDefEqB_mono_inBound_di hIB ha) ih
    exact hlift hia
  have hpsM1 : DTeleMem H M1 (fun i => us.getD i 0) [] decl.params ps := (hDTeleM1_eq hPU).mpr hps
  have hJsCl : ∀ (i : Nat) (hi : i < it.indices.length),
      (it.indices[i]'hi).ClosedN (0 + decl.numParams + i) := fun i hi => by
    have h1 := vTelescopeWF_closedN_di hcl (hwf.indices_wf it (by simp [hts])) i hi
    simpa [VInductDecl.numParams, List.length_reverse] using h1
  simpa using (hDTeleM1_eq hIU).mp
    (vIndexArgsWFB_to_dTeleMem_di H hcl1 hM1IndModel (hDTeleToCtx hpsM1)
      (by simp [VInductDecl.numParams, hps.length_eq]) hJsCl hiaIB)

private theorem propK_consts_ok {bud : VBudget} {env : Spec.VEnv} {M : VName → List Nat → H.Val}
    {decl : VInductDecl} {it : VInductType} {c : VInductCtor}
    {okInd : List Nat → Prop} {InBoundInd : Nat → Prop}
    (hIB : ∀ k, InBoundInd k → InBound k)
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : DEnvModel H bud env M)
    (hwfb : InductWFB InBoundInd bud env decl okInd)
    (hts : decl.types = [it]) (hcs : it.ctors = [c]) (hfs : c.fields = [])
    (hlev : decl.level = .zero) (hLE : decl.largeElim = true) :
    ∀ nm ci us, (decl.addInduct env).constants nm = some ci → us.length = ci.uvars →
      (addInductBudget (InBound := InBoundInd) bud decl okInd).okConst nm us →
      H.mem (propKM H M decl it c nm us)
        (effCar H (dEval H (propKM H M decl it c) (fun i => us.getD i 0) [] ci.type)) := by
  have hwf := hwfb.wf
  have hd0 : 0 < decl.types.length := by simp [hts]
  have hit0 : decl.types[0]'hd0 = it := by simp [hts]
  have hci0 : 0 < (decl.types[0]'hd0).ctors.length := by simp [hts, hcs]
  have hc0 : (decl.types[0]'hd0).ctors[0]'hci0 = c := by simp [hts, hcs]
  have hnd := hwf.names_nodup
  simp only [VInductDecl.allDeclaredNames, hts, hcs, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.nodup_cons, List.mem_cons, not_or] at hnd
  have hneIC : it.name ≠ c.name := hnd.1.1
  have hneIR : it.name ≠ it.name.mkRec := hnd.1.2.1
  have hneCR : c.name ≠ it.name.mkRec := hnd.2.1.1
  have hAllCtors : decl.allCtors = [(0, c)] := by
    simp [VInductDecl.allCtors, VInductDecl.allCtors.go, hts, hcs]
  have hPU := UnivMetaIndPreserveDepth.vTelescopeWF_usesOnlyDeclared huses
    (fun _ h => False.elim (List.not_mem_nil h)) hwf.params_wf
  have hIU := UnivMetaIndPreserveDepth.vTelescopeWF_usesOnlyDeclared huses
    (fun B hB => hPU B (List.mem_reverse.mp hB)) (hwf.indices_wf it (by simp [hts]))
  let M1 := propKM1 H M decl it c
  let M' := propKM H M decl it c
  have hag : ∀ nm us, nm ∉ decl.allDeclaredNames → M' nm us = M nm us := fun nm us hnm => by
    have h1 : nm ≠ it.name := fun h => hnm (by simp [VInductDecl.allDeclaredNames, hts, hcs, h])
    have h2 : nm ≠ c.name := fun h => hnm (by simp [VInductDecl.allDeclaredNames, hts, hcs, h])
    have h3 : nm ≠ it.name.mkRec := fun h => hnm (by
      simp [VInductDecl.allDeclaredNames, hts, hcs, h])
    simp [M', propKM, propKM1, h1, h2, h3]
  have hAgNoRec : ∀ nm us, (decl.types.map fun it' => it'.name.mkRec).contains nm = false →
      M' nm us = M1 nm us := fun nm us hc => by
    have hneR : nm ≠ it.name.mkRec := fun h => by subst h; simp [hts] at hc
    simp [M', M1, propKM, hneR]
  have hMInd : ∀ us, M' it.name us =
      dCurriedLam H M (fun i => us.getD i 0) [] (decl.params ++ it.indices) (fun _ => dProp H 0) :=
    fun us => by simp [M', propKM, propKM1, hneIR]
  have hMCtor : ∀ us, M' c.name us =
      dCurriedLam H M (fun i => us.getD i 0) [] decl.params (fun _ => H.empty) :=
    fun us => by simp [M', propKM, propKM1, hneCR, hneIC.symm]
  have hMRec : ∀ us, M' it.name.mkRec us =
      dCurriedLam H M1 (fun i => us.getD i 0) [] (propKRecTele decl it)
        (propKRecBody H M decl it c us) := fun us => by simp [M', M1, propKM]
  have hRecNo := recTypeExpr_noRec huses hwf hd0; rw [hit0] at hRecNo
  have hCIdxNoRec : ∀ e ∈ c.indices,
      e.hasConst (fun n => (decl.types.map fun it' => it'.name.mkRec).contains n) = false :=
    fun e he => hasConst_noRec_of_indOnly hwf
      ((decl_ctorFields_levelWF_and_indOnly huses hwf hd0 hci0).2 e (hc0 ▸ he)).2
  have hlook := addInduct_const_lookup hwf
  intro nm ci us hc hl hok
  by_cases hmem : nm ∈ decl.allDeclaredNames
  · simp only [VInductDecl.allDeclaredNames, hts, hcs, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · have hci := hlook.1 0 hd0; rw [hit0] at hci; rw [hci] at hc; cases hc
      change H.mem (M' it.name us) _; rw [hMInd]
      simp only [VInductDecl.indTypeExpr, hlev, dEval_foralls]
      rw [dCurriedPi_ext_M H (fun A hA ρ =>
          dEval_addInduct_old_dp H hwf hag ((List.mem_append.mp hA).elim (hPU A) (hIU A)) _ ρ)
        (fun _ => rfl)]
      exact dCurriedLam_mem_dCurriedPi H fun _ _ => by
        simpa only [dEval, VLevel.eval, dSort_pos H H.inBound_zero] using dProp0_mem_dU0 H
    · have hci := hlook.2.1 0 hd0 0 hci0
      simp only [hts, hcs, List.getElem_cons_zero] at hci
      rw [hci] at hc; cases hc
      have hokI : okInd us := by
        dsimp only [addInductBudget] at hok
        have hcC : (decl.types.flatMap fun it' => it'.ctors.map VInductCtor.name).contains c.name =
            true := by simp [hts, hcs]
        simp only [hcC, Bool.or_true, ↓reduceIte] at hok; exact hok
      change H.mem (M' c.name us)
        (effCar H (dEval H M' (fun i => us.getD i 0) [] (decl.ctorTypeExpr it c)))
      rw [hMCtor]
      simp only [VInductDecl.ctorTypeExpr, hfs, List.append_nil, List.length_nil, dEval_foralls]
      rw [dCurriedPi_ext_M H (fun A hA ρ => dEval_addInduct_old_dp H hwf hag (hPU A hA) _ ρ)
        (fun _ => rfl)]
      refine dCurriedLam_mem_dCurriedPi H fun ps hps => ?_
      have hpsL : ps.length = decl.numParams := hps.length_eq
      rw [dEval_apps]; simp only [dEval, VInductDecl.indLvls, params_map_eval_getD_di hl]
      rw [hMInd]
      have hmap : ((VExpr.bvars decl.numParams 0 ++ c.indices).map
          (dEval H M' (fun i => us.getD i 0) (ps.reverse ++ []))) =
          ps ++ c.indices.map (dEval H M1 (fun i => us.getD i 0) ps.reverse) := by
        rw [List.append_nil, List.map_append, dEval_bvars H M' _ _ _ 0 (by simp [hpsL])]
        simp only [List.drop_zero,
          List.take_of_length_le (by simp [hpsL] : ps.reverse.length ≤ decl.numParams),
          List.reverse_reverse]
        congr 1; apply List.map_congr_left; intro e he
        exact dEval_hasConst_false H (hCIdxNoRec e he) hAgNoRec _ _
      have hcI := propK_cIdxMem H hIB hcl huses hM hwfb hts hcs hfs hlev us hl hokI ps hps
      rw [hmap, dFoldApps_dCurriedLam H (DTeleMem.append H hps (by simpa using hcI)), effCar_dProp]
      exact H.mem_singleton.mpr rfl
    · have hci := hlook.2.2 0 hd0; rw [hit0] at hci; rw [hci] at hc; cases hc
      change H.mem (M' it.name.mkRec us) _
      rw [hMRec, dEval_hasConst_false H hRecNo hAgNoRec]
      have hRecTyForm : decl.recTypeExpr 0 it =
          VExpr.foralls (propKRecTele decl it)
            (VExpr.apps (.bvar (it.indices.length + 1 + 1))
              (VExpr.bvars it.indices.length 1 ++ [.bvar 0])) := by
        simp [VInductDecl.recTypeExpr, propKRecTele, hts, hAllCtors, Nat.add_comm 1]
      rw [hRecTyForm, dEval_foralls]
      refine dCurriedLam_mem_dCurriedPi H fun xs hxs => ?_
      obtain ⟨ps, mot, min, idxs, maj, _, _, _, _, _, rfl, hmin', hrecEq, hretEq⟩ :=
        propK_recCore H huses hwf hts hcs hfs hLE us hl xs hxs
      rw [hrecEq, hretEq]
      by_cases hEq : idxs = c.indices.map (dEval H M1 (fun i => (usIndOfRec decl us).getD i 0)
          ps.reverse)
      · rw [ite_eq_left hEq]; rwa [hEq]
      · rw [ite_eq_right hEq]; exact effPt_mem H _
  · rw [addInduct_lookup_old hmem] at hc
    change H.mem (M' nm us) _
    rw [hag nm us hmem, dEval_addInduct_old_dp H hwf hag (huses.1 nm ci hc)]
    exact hM.consts_ok nm ci us hc hl (addInductBudget_okConst_old hmem hok)

private theorem propK_unpackPMM {bud : VBudget} {env : Spec.VEnv} {M : VName → List Nat → H.Val}
    {decl : VInductDecl} {it : VInductType} {c : VInductCtor}
    {okInd : List Nat → Prop} {InBoundInd : Nat → Prop}
    (hIB : ∀ k, InBoundInd k → InBound k)
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : DEnvModel H bud env M)
    (hwfb : InductWFB InBoundInd bud env decl okInd)
    (hts : decl.types = [it]) (hcs : it.ctors = [c]) (hfs : c.fields = [])
    (hlev : decl.level = .zero) (hLE : decl.largeElim = true)
    (us : List Nat) (hl : us.length = decl.recUvars)
    (hokI : okInd (usIndOfRec decl us)) (xs : List H.Val)
    (hxs : DTeleMem H (propKM1 H M decl it c) (fun i => us.getD i 0) []
      (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele) xs) :
    let M1 := propKM1 H M decl it c
    let v_ind := fun i => (usIndOfRec decl us).getD i 0
    ∃ ps mot min, xs = ps ++ [mot, min] ∧ ps.length = decl.numParams ∧
      DTeleMem H M v_ind [] decl.params ps ∧
      H.mem min (effCar H (dFoldApps H mot
        (c.indices.map (dEval H M1 v_ind ps.reverse) ++ [H.empty]))) ∧
      DTeleMem H M1 (fun i => us.getD i 0) [] (propKRecTele decl it)
        (ps ++ [mot, min] ++ c.indices.map (dEval H M1 v_ind ps.reverse) ++ [H.empty]) := by
  intro M1 v_ind
  have hwf := hwfb.wf
  have hnd := hwf.names_nodup
  simp only [VInductDecl.allDeclaredNames, hts, hcs, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.nodup_cons, List.mem_cons, not_or] at hnd
  have hneIC : it.name ≠ c.name := hnd.1.1
  have hAllCtors : decl.allCtors = [(0, c)] := by
    simp [VInductDecl.allCtors, VInductDecl.allCtors.go, hts, hcs]
  have hRecF : decl.recFieldsOf c = [] := by
    simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, hfs]
  have hPU := UnivMetaIndPreserveDepth.vTelescopeWF_usesOnlyDeclared huses
    (fun _ h => False.elim (List.not_mem_nil h)) hwf.params_wf
  have hIU := UnivMetaIndPreserveDepth.vTelescopeWF_usesOnlyDeclared huses
    (fun B hB => hPU B (List.mem_reverse.mp hB)) (hwf.indices_wf it (by simp [hts]))
  have hM1Old : ∀ e : VExpr, e.hasConst (fun n => (env.constants n).isNone) = false →
      ∀ v ρ, dEval H M1 v ρ e = dEval H M v ρ e := fun e he v ρ =>
    dEval_hasConst_false H he (fun nm _ hnm => by
      have h1 : nm ≠ it.name := fun h => by
        rw [h, hwf.names_fresh _ (by simp [VInductDecl.allDeclaredNames, hts, hcs])] at hnm
        cases hnm
      have h2 : nm ≠ c.name := fun h => by
        rw [h, hwf.names_fresh _ (by simp [VInductDecl.allDeclaredNames, hts, hcs])] at hnm
        cases hnm
      simp [M1, propKM1, h1, h2]) v ρ
  have hDTeleM1_eq : ∀ {tele : List VExpr},
      (∀ A ∈ tele, A.hasConst (fun n => (env.constants n).isNone) = false) →
      ∀ {v ρ ys}, DTeleMem H M1 v ρ tele ys ↔ DTeleMem H M v ρ tele ys := by
    intro tele htu v ρ ys; induction tele generalizing ρ ys with
    | nil => exact ⟨fun h => by cases h; exact .nil, fun h => by cases h; exact .nil⟩
    | cons A rs ih =>
      constructor
      · intro h; cases h with | cons hx htl =>
        rw [hM1Old A (htu A List.mem_cons_self)] at hx
        exact .cons hx ((ih fun B hB => htu B (List.mem_cons_of_mem _ hB)).mp htl)
      · intro h; cases h with | cons hx htl =>
        exact .cons (by rw [hM1Old A (htu A List.mem_cons_self)]; exact hx)
          ((ih fun B hB => htu B (List.mem_cons_of_mem _ hB)).mpr htl)
  have hMotiveTeleEq : decl.motiveTele =
      [VExpr.foralls (it.indices.map decl.shiftRec ++
        [VExpr.apps (.const it.name decl.indLvlsInRec)
          (VExpr.bvars decl.numParams it.indices.length ++ VExpr.bvars it.indices.length 0)])
        (.sort (.param 0))] := by
    simp [VInductDecl.motiveTele, VInductDecl.motiveBase, VInductDecl.elimLevel, hts, hLE,
      VExpr.liftN_zero, VExpr.foralls, List.foldr_append]
  have hMinorTeleEq : decl.minorTele =
      [VExpr.apps (.bvar 0)
        (c.indices.map (fun idx => (decl.shiftRec idx).liftN 1 0) ++
         [VExpr.apps (.const c.name decl.indLvlsInRec) (VExpr.bvars decl.numParams 1)])] := by
    simp [VInductDecl.minorTele, VInductDecl.minorBase, hAllCtors, hfs, hRecF, hts,
      VExpr.foralls, VExpr.bvars, VExpr.liftN_zero]
  obtain ⟨xs12, mns, rfl, h12, h3⟩ := hxs.split_append
  obtain ⟨ps, ms, rfl, h1, h2⟩ := h12.split_append
  have hpsM : DTeleMem H M v_ind [] decl.params ps :=
    (hDTeleM1_eq hPU).mp ((dTeleMem_map_shiftRec_di H hLE hl).mp h1)
  have hpsL : ps.length = decl.numParams := hpsM.length_eq
  have h2' := h2; rw [hMotiveTeleEq] at h2'
  obtain ⟨mot, rfl, _⟩ := dTeleMem_singleton_inv H h2'
  have h3' := h3; rw [hMinorTeleEq] at h3'
  obtain ⟨min, rfl, hmin⟩ := dTeleMem_singleton_inv H h3'
  have hcIdxsM := propK_cIdxMem H hIB hcl huses hM hwfb hts hcs hfs hlev
    (usIndOfRec decl us) (usIndOfRec_length decl hl) hokI ps hpsM
  have hcIdxsL : (c.indices.map (dEval H M1 v_ind ps.reverse)).length = it.indices.length :=
    hcIdxsM.length_eq
  have htsLen : decl.types.length + decl.allCtors.length = 2 := by simp [hts, hAllCtors]
  have h4 : DTeleMem H M1 (fun i => us.getD i 0) ([min, mot] ++ ps.reverse)
      (it.indices.mapIdx fun j idx =>
        (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j)
      (c.indices.map (dEval H M1 v_ind ps.reverse)) := by
    rw [htsLen]
    simpa using (dTeleMem_shift_indices_di H hLE hl [min, mot] ps.reverse it.indices
      (c.indices.map (dEval H M1 v_ind ps.reverse)) []).mpr ((hDTeleM1_eq hIU).mpr hcIdxsM)
  have hMajMem : H.mem H.empty (effCar H (dEval H M1 (fun i => us.getD i 0)
      ((c.indices.map (dEval H M1 v_ind ps.reverse)).reverse ++ [min, mot] ++ ps.reverse)
      (VExpr.apps (.const it.name decl.indLvlsInRec)
        (VExpr.bvars decl.numParams
            (it.indices.length + decl.types.length + decl.allCtors.length) ++
         VExpr.bvars it.indices.length 0)))) := by
    have hEqOff : it.indices.length + decl.types.length + decl.allCtors.length =
        it.indices.length + 2 := by omega
    rw [hEqOff, dEval_apps,
      dEval_bvars_ps_idxs_di H M1 _ hpsL (show [min, mot].length = 2 from rfl) hcIdxsL]
    simp only [dEval, dIndLvlsInRec_map_eval_di hLE hl, M1, propKM1, ↓reduceIte]
    rw [dFoldApps_dCurriedLam H (DTeleMem.append H hpsM (by simpa [v_ind] using hcIdxsM)),
      effCar_dProp]
    exact H.mem_singleton.mpr rfl
  have hFull : DTeleMem H M1 (fun i => us.getD i 0) [] (propKRecTele decl it)
      (ps ++ [mot, min] ++ c.indices.map (dEval H M1 v_ind ps.reverse) ++ [H.empty]) := by
    dsimp only [propKRecTele]
    have h123 : DTeleMem H M1 (fun i => us.getD i 0) []
        (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele)
        (ps ++ [mot, min]) := by
      simpa [List.append_assoc] using DTeleMem.append H (DTeleMem.append H h1 h2) h3
    exact DTeleMem.append H
      (DTeleMem.append H h123 (by simpa [List.reverse_append, List.append_assoc] using h4))
      (.cons (by simpa [List.reverse_append, List.append_assoc] using hMajMem) .nil)
  have hMinTy : dEval H M1 (fun i => us.getD i 0) (mot :: ps.reverse)
      (VExpr.apps (.bvar 0)
        (c.indices.map (fun idx => (decl.shiftRec idx).liftN 1 0) ++
         [VExpr.apps (.const c.name decl.indLvlsInRec) (VExpr.bvars decl.numParams 1)])) =
      dFoldApps H mot (c.indices.map (dEval H M1 v_ind ps.reverse) ++ [H.empty]) := by
    rw [dEval_apps]; simp only [dEval, List.getD_cons_zero, List.map_append, List.map_map,
      List.map_singleton]
    congr 1; congr 1
    · apply List.map_congr_left; intro e _; dsimp only [Function.comp_apply]
      have hL := dEval_liftN H M1 (fun i => us.getD i 0) (decl.shiftRec e) [] [mot] ps.reverse
      rw [dEval_shiftRec_di (M1 := M1) H hLE hl] at hL; exact hL
    · congr 1; rw [dEval_apps]
      have hb := dEval_bvars H M1 (fun i => us.getD i 0) (mot :: ps.reverse)
        decl.numParams 1 (by simp [hpsL]; omega)
      rw [hb]; simp only [List.drop_succ_cons, List.drop_zero,
        List.take_of_length_le (by simp [hpsL] : ps.reverse.length ≤ decl.numParams),
        List.reverse_reverse, dEval, dIndLvlsInRec_map_eval_di hLE hl, M1, propKM1, hneIC.symm,
        ↓reduceIte]
      exact dFoldApps_dCurriedLam H hpsM
  have hmin'' : H.mem min (effCar H (dFoldApps H mot
      (c.indices.map (dEval H M1 v_ind ps.reverse) ++ [H.empty]))) := by
    have h3a : H.mem min (effCar H (dEval H M1 (fun i => us.getD i 0) (mot :: ps.reverse)
        (VExpr.apps (.bvar 0)
          (c.indices.map (fun idx => (decl.shiftRec idx).liftN 1 0) ++
           [VExpr.apps (.const c.name decl.indLvlsInRec) (VExpr.bvars decl.numParams 1)])))) := by
      simpa [List.reverse_append, List.append_assoc] using hmin
    rwa [hMinTy] at h3a
  exact ⟨ps, mot, min, by simp [List.append_assoc], hpsL, hpsM, hmin'', hFull⟩

private theorem propK_iota_k_ok {bud : VBudget} {env : Spec.VEnv} {M : VName → List Nat → H.Val}
    {decl : VInductDecl} {it : VInductType} {c : VInductCtor}
    {okInd : List Nat → Prop} {InBoundInd : Nat → Prop}
    (hIB : ∀ k, InBoundInd k → InBound k)
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : DEnvModel H bud env M)
    (hwfb : InductWFB InBoundInd bud env decl okInd)
    (hts : decl.types = [it]) (hcs : it.ctors = [c]) (hfs : c.fields = [])
    (hlev : decl.level = .zero) (hLE : decl.largeElim = true) (hK : decl.isK = true)
    {df : VDefEq} {us : List Nat} (hl : us.length = df.uvars)
    (hmem : df ∈ decl.iotaDefEqs ∨ df ∈ decl.kDefEq?.toList)
    (hok : (addInductBudget (InBound := InBoundInd) bud decl okInd).okDefEq df us) :
    let v := fun i => us.getD i 0
    dEval H (propKM H M decl it c) v [] df.lhs = dEval H (propKM H M decl it c) v [] df.rhs ∧
    H.mem (dEval H (propKM H M decl it c) v [] df.lhs)
      (effCar H (dEval H (propKM H M decl it c) v [] df.type)) := by
  have hwf := hwfb.wf
  have hd0 : 0 < decl.types.length := by simp [hts]
  have hit0 : decl.types[0]'hd0 = it := by simp [hts]
  have hci0 : 0 < (decl.types[0]'hd0).ctors.length := by simp [hts, hcs]
  have hc0 : (decl.types[0]'hd0).ctors[0]'hci0 = c := by simp [hts, hcs]
  have hnd := hwf.names_nodup
  simp only [VInductDecl.allDeclaredNames, hts, hcs, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.nodup_cons, List.mem_cons, not_or] at hnd
  have hneIC : it.name ≠ c.name := hnd.1.1
  have hneIR : it.name ≠ it.name.mkRec := hnd.1.2.1
  have hneCR : c.name ≠ it.name.mkRec := hnd.2.1.1
  have hAllCtors : decl.allCtors = [(0, c)] := by
    simp [VInductDecl.allCtors, VInductDecl.allCtors.go, hts, hcs]
  have hRecF : decl.recFieldsOf c = [] := by
    simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, hfs]
  let M1 := propKM1 H M decl it c
  let M' := propKM H M decl it c
  have hAgNoRec : ∀ nm us0, (decl.types.map fun it' => it'.name.mkRec).contains nm = false →
      M' nm us0 = M1 nm us0 := fun nm us0 hc => by
    have hneR : nm ≠ it.name.mkRec := fun h => by subst h; simp [hts] at hc
    simp [M', M1, propKM, hneR]
  have hMCtor : ∀ us0, M' c.name us0 =
      dCurriedLam H M (fun i => us0.getD i 0) [] decl.params (fun _ => H.empty) :=
    fun us0 => by simp [M', propKM, propKM1, hneCR, hneIC.symm]
  have hMRec : ∀ us0, M' it.name.mkRec us0 =
      dCurriedLam H M1 (fun i => us0.getD i 0) [] (propKRecTele decl it)
        (propKRecBody H M decl it c us0) := fun us0 => by simp [M', M1, propKM]
  have hRecNo := recTypeExpr_noRec huses hwf hd0; rw [hit0] at hRecNo
  have hCIdxNoRec : ∀ e ∈ c.indices,
      e.hasConst (fun n => (decl.types.map fun it' => it'.name.mkRec).contains n) = false :=
    fun e he => hasConst_noRec_of_indOnly hwf
      ((decl_ctorFields_levelWF_and_indOnly huses hwf hd0 hci0).2 e (hc0 ▸ he)).2
  have hPreTeleNoRec : ∀ A ∈ decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele,
      A.hasConst (fun n => (decl.types.map fun it' => it'.name.mkRec).contains n) = false := by
    intro A hA
    have hForall : ∀ (ts : List VExpr) (r : VExpr),
        (VExpr.foralls ts r).hasConst
          (fun n => (decl.types.map fun it' => it'.name.mkRec).contains n) = false →
        ∀ B ∈ ts, B.hasConst
          (fun n => (decl.types.map fun it' => it'.name.mkRec).contains n) = false := by
      intro ts r; induction ts with
      | nil => intro _ _ h; cases h
      | cons X rs ih =>
        intro hf B hB
        simp only [VExpr.foralls, List.foldr_cons, VExpr.hasConst, Bool.or_eq_false_iff] at hf
        exact (List.mem_cons.mp hB).elim (fun h => h ▸ hf.1) (ih hf.2 B)
    exact hForall (propKRecTele decl it) _ hRecNo A
      (List.mem_append_left _ (List.mem_append_left _ hA))
  have hTeleNoRec_eval : ∀ (ts : List VExpr),
      (∀ A ∈ ts, A.hasConst
        (fun n => (decl.types.map fun it' => it'.name.mkRec).contains n) = false) →
      ∀ v ρ b, dCurriedLam H M' v ρ ts b = dCurriedLam H M1 v ρ ts b := fun ts htsN v ρ b =>
    dCurriedLam_ext_M H (fun A hA ρ' => dEval_hasConst_false H (htsN A hA) hAgNoRec v ρ')
      (fun _ => rfl)
  have hTelePiNoRec_eval : ∀ (ts : List VExpr),
      (∀ A ∈ ts, A.hasConst
        (fun n => (decl.types.map fun it' => it'.name.mkRec).contains n) = false) →
      ∀ v ρ r, dCurriedPi H M' v ρ ts r = dCurriedPi H M1 v ρ ts r := fun ts htsN v ρ r =>
    dCurriedPi_ext_M H (fun A hA ρ' => dEval_hasConst_false H (htsN A hA) hAgNoRec v ρ')
      (fun _ => rfl)
  have hokI : okInd (usIndOfRec decl us) := by
    dsimp only [addInductBudget] at hok; rw [ite_eq_left hmem] at hok; exact hok.1
  have hIotaEq : decl.iotaDefEqs = [decl.mkIotaDefEq 0 0 it c] := by
    simp [VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go, hAllCtors, hts]
  have hKEq : decl.kDefEq? = some
      (let psRec := decl.params.map decl.shiftRec
       let majorTy := VExpr.apps (.const it.name decl.indLvlsInRec)
         (VExpr.bvars decl.numParams 2 ++
          c.indices.map fun idx => (decl.shiftRec idx).liftN 2 0)
       let tele := psRec ++ decl.motiveTele ++ decl.minorTele ++ [majorTy]
       let cIdxs := c.indices.map fun idx => (decl.shiftRec idx).liftN 3 0
       let lhs := VExpr.apps (.const it.name.mkRec (VLevel.params decl.recUvars))
         (VExpr.bvars decl.numParams 3 ++ [.bvar 2, .bvar 1] ++ cIdxs ++ [.bvar 0])
       let rhs := .bvar 1
       let ty := VExpr.apps (.bvar 2) (cIdxs ++ [.bvar 0])
       ⟨decl.recUvars, VExpr.lams tele lhs, VExpr.lams tele rhs, VExpr.foralls tele ty⟩) := by
    have hLift21 : ∀ e : VExpr, (e.liftN 2 0).liftN 1 0 = e.liftN 3 0 := fun e => by
      simpa using VExpr.liftN_liftN_same e 2 1 0
    simp [VInductDecl.kDefEq?, hK, hts, hcs, VInductDecl.motiveTele, VInductDecl.minorTele,
      hAllCtors, List.map_map, Function.comp_def, List.append_assoc, List.cons_append,
      List.nil_append, VExpr.liftN_zero, hLift21]
  change dEval H M' (fun i => us.getD i 0) [] df.lhs = dEval H M' (fun i => us.getD i 0) [] df.rhs ∧
    H.mem (dEval H M' (fun i => us.getD i 0) [] df.lhs)
      (effCar H (dEval H M' (fun i => us.getD i 0) [] df.type))
  rcases hmem with hIotaM | hKM
  · rw [hIotaEq, List.mem_singleton] at hIotaM; subst hIotaM
    dsimp only [VInductDecl.mkIotaDefEq] at hl ⊢
    have hbv0 : VExpr.bvars 0 0 = [] := rfl
    simp only [hfs, hRecF, hts, hAllCtors, List.length_nil, List.length_cons, List.mapIdx_nil,
      List.map_nil, hbv0, List.append_nil, Nat.zero_add, Nat.add_zero, Nat.reduceAdd,
      Nat.sub_self]
    rw [dEval_lams, dEval_lams, dEval_foralls,
      hTeleNoRec_eval _ hPreTeleNoRec, hTeleNoRec_eval _ hPreTeleNoRec,
      hTelePiNoRec_eval _ hPreTeleNoRec]
    have hEq :
        dCurriedLam H M1 (fun i => us.getD i 0) []
          (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele)
          (fun ρ' => dEval H M' (fun i => us.getD i 0) ρ'
            (VExpr.apps (.const it.name.mkRec (VLevel.params decl.recUvars))
              (VExpr.bvars decl.numParams 2 ++ VExpr.bvars 1 1 ++ VExpr.bvars 1 0 ++
               c.indices.map (fun idx => (decl.shiftRec idx).liftN 2 0) ++
               [VExpr.apps (.const c.name decl.indLvlsInRec) (VExpr.bvars decl.numParams 2)]))) =
        dCurriedLam H M1 (fun i => us.getD i 0) []
          (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele)
          (fun ρ' => dEval H M' (fun i => us.getD i 0) ρ' (VExpr.apps (.bvar 0) [])) := by
      refine dCurriedLam_congr H fun xs hxs => ?_
      obtain ⟨ps, mot, min, rfl, hpsL, hpsM, _, hFull⟩ :=
        propK_unpackPMM H hIB hcl huses hM hwfb hts hcs hfs hlev hLE us hl hokI xs hxs
      have hSt : (ps ++ [mot, min]).reverse ++ [] = min :: mot :: ps.reverse := by
        simp [List.reverse_append]
      rw [hSt, dEval_apps, dEval_apps]
      simp only [dEval, params_map_eval_getD_di hl, hMRec, List.getD_cons_zero, List.map_nil,
        dFoldApps_nil]
      have hArgMap : (VExpr.bvars decl.numParams 2 ++ VExpr.bvars 1 1 ++ VExpr.bvars 1 0 ++
          c.indices.map (fun idx => (decl.shiftRec idx).liftN 2 0) ++
          [VExpr.apps (.const c.name decl.indLvlsInRec) (VExpr.bvars decl.numParams 2)]).map
          (dEval H M' (fun i => us.getD i 0) (min :: mot :: ps.reverse)) =
          ps ++ [mot, min] ++
            c.indices.map (dEval H M1 (fun i => (usIndOfRec decl us).getD i 0) ps.reverse) ++
            [H.empty] := by
        simp only [List.map_append, List.map_map, List.map_singleton]
        have hbp := dEval_bvars H M' (fun i => us.getD i 0) (min :: mot :: ps.reverse)
          decl.numParams 2 (by simp [hpsL]; omega)
        rw [hbp]; simp only [List.drop_succ_cons, List.drop_zero,
          List.take_of_length_le (by simp [hpsL] : ps.reverse.length ≤ decl.numParams),
          List.reverse_reverse, VExpr.bvars, List.map_cons, List.map_nil, dEval,
          List.getD_cons_zero, List.getD_cons_succ, List.cons_append, List.nil_append,
          List.append_assoc]
        congr 1; congr 1; congr 1
        congr 1
        · apply List.map_congr_left; intro e he; dsimp only [Function.comp_apply]
          rw [dEval_hasConst_false H
            (by rw [hasConst_liftN, hasConst_shiftRec]; exact hCIdxNoRec e he) hAgNoRec]
          have hL := dEval_liftN H M1 (fun i => us.getD i 0) (decl.shiftRec e) []
            [min, mot] ps.reverse
          rw [dEval_shiftRec_di (M1 := M1) H hLE hl] at hL; exact hL
        · congr 1; rw [dEval_apps]
          have hbp2 := dEval_bvars H M' (fun i => us.getD i 0) (min :: mot :: ps.reverse)
            decl.numParams 2 (by simp [hpsL]; omega)
          rw [hbp2]; simp only [List.drop_succ_cons, List.drop_zero,
            List.take_of_length_le (by simp [hpsL] : ps.reverse.length ≤ decl.numParams),
            List.reverse_reverse, dEval, dIndLvlsInRec_map_eval_di hLE hl, hMCtor]
          exact dFoldApps_dCurriedLam H hpsM
      rw [hArgMap, dFoldApps_dCurriedLam H hFull]
      obtain ⟨ps2, mot2, min2, idxs2, _, hEqX, hps2L, hi2L, _, _, rfl, _, hRecEq, _⟩ :=
        propK_recCore H huses hwf hts hcs hfs hLE us hl _ hFull
      rw [hRecEq]
      have h1 := congrArg (List.take decl.numParams) hEqX
      simp only [List.append_assoc] at h1
      rw [List.take_left' hps2L, List.take_left' hpsL] at h1; subst h1
      have h0 : ps ++ (mot :: min ::
          (c.indices.map (dEval H M1 (fun i => (usIndOfRec decl us).getD i 0) ps.reverse) ++
            [H.empty])) = ps ++ (mot2 :: min2 :: (idxs2 ++ [H.empty])) := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using hEqX
      have hEqX' := List.append_cancel_left h0
      simp only [List.cons.injEq] at hEqX'
      obtain ⟨rfl, rfl, h2''⟩ := hEqX'
      have h3 := congrArg (List.take it.indices.length) h2''
      have hciL := (propK_cIdxMem H hIB hcl huses hM hwfb hts hcs hfs hlev
        (usIndOfRec decl us) (usIndOfRec_length decl hl) hokI ps hpsM).length_eq
      rw [List.take_left' hi2L, List.take_left' hciL] at h3; subst h3
      rw [ite_eq_left rfl]
    refine ⟨hEq, hEq.symm ▸ dCurriedLam_mem_dCurriedPi H fun xs hxs => ?_⟩
    obtain ⟨ps, mot, min, rfl, hpsL, hpsM, hmin'', _⟩ :=
      propK_unpackPMM H hIB hcl huses hM hwfb hts hcs hfs hlev hLE us hl hokI xs hxs
    have hSt : (ps ++ [mot, min]).reverse ++ [] = min :: mot :: ps.reverse := by
      simp [List.reverse_append]
    rw [hSt, dEval_apps, dEval_apps]
    simp only [dEval, List.getD_cons_zero, List.getD_cons_succ, List.map_nil, dFoldApps_nil,
      List.map_append, List.map_map, List.map_singleton]
    have hTyEq :
        dFoldApps H mot (c.indices.map (dEval H M' (fun i => us.getD i 0)
          (min :: mot :: ps.reverse) ∘ fun idx => (decl.shiftRec idx).liftN 2 0) ++
          [dEval H M' (fun i => us.getD i 0) (min :: mot :: ps.reverse)
            (VExpr.apps (.const c.name decl.indLvlsInRec) (VExpr.bvars decl.numParams 2))]) =
        dFoldApps H mot (c.indices.map (dEval H M1 (fun i => (usIndOfRec decl us).getD i 0)
          ps.reverse) ++ [H.empty]) := by
      congr 1; congr 1
      · apply List.map_congr_left; intro e he; dsimp only [Function.comp_apply]
        rw [dEval_hasConst_false H
          (by rw [hasConst_liftN, hasConst_shiftRec]; exact hCIdxNoRec e he) hAgNoRec]
        have hL := dEval_liftN H M1 (fun i => us.getD i 0) (decl.shiftRec e) []
          [min, mot] ps.reverse
        rw [dEval_shiftRec_di (M1 := M1) H hLE hl] at hL; exact hL
      · congr 1; rw [dEval_apps]
        have hbp2 := dEval_bvars H M' (fun i => us.getD i 0) (min :: mot :: ps.reverse)
          decl.numParams 2 (by simp [hpsL]; omega)
        rw [hbp2]; simp only [List.drop_succ_cons, List.drop_zero,
          List.take_of_length_le (by simp [hpsL] : ps.reverse.length ≤ decl.numParams),
          List.reverse_reverse, dEval, dIndLvlsInRec_map_eval_di hLE hl, hMCtor]
        exact dFoldApps_dCurriedLam H hpsM
    rwa [hTyEq]
  · rw [hKEq, Option.mem_toList, Option.some.injEq] at hKM; subst hKM
    let majorTyK := VExpr.apps (.const it.name decl.indLvlsInRec)
      (VExpr.bvars decl.numParams 2 ++ c.indices.map fun idx => (decl.shiftRec idx).liftN 2 0)
    have hMajNoRec : majorTyK.hasConst
        (fun n => (decl.types.map fun it' => it'.name.mkRec).contains n) = false := by
      apply hasConst_apps (by simp [VExpr.hasConst, hts, hneIR])
      intro a ha; rcases List.mem_append.mp ha with h1 | h2
      · exact hasConst_bvars _ _ _ a h1
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h2
        rw [hasConst_liftN, hasConst_shiftRec]; exact hCIdxNoRec e he
    have hKTeleNoRec : ∀ A ∈ decl.params.map decl.shiftRec ++ decl.motiveTele ++
        decl.minorTele ++ [majorTyK],
        A.hasConst (fun n => (decl.types.map fun it' => it'.name.mkRec).contains n) = false :=
      fun A hA => (List.mem_append.mp hA).elim (hPreTeleNoRec A)
        (fun h => by simp only [List.mem_singleton] at h; exact h ▸ hMajNoRec)
    dsimp only at hl ⊢
    rw [dEval_lams, dEval_lams, dEval_foralls,
      hTeleNoRec_eval _ hKTeleNoRec, hTeleNoRec_eval _ hKTeleNoRec,
      hTelePiNoRec_eval _ hKTeleNoRec]
    have hMajEval : ∀ ps mot min, ps.length = decl.numParams →
        DTeleMem H M (fun i => (usIndOfRec decl us).getD i 0) [] decl.params ps →
        dEval H M1 (fun i => us.getD i 0) (min :: mot :: ps.reverse) majorTyK = dProp H 0 := by
      intro ps mot min hpsL hpsM
      dsimp only [majorTyK]; rw [dEval_apps]
      have hbp := dEval_bvars H M1 (fun i => us.getD i 0) (min :: mot :: ps.reverse)
        decl.numParams 2 (by simp [hpsL]; omega)
      rw [List.map_append, hbp]
      simp only [dEval, dIndLvlsInRec_map_eval_di hLE hl, M1, propKM1, ↓reduceIte,
        List.drop_succ_cons, List.drop_zero,
        List.take_of_length_le (by simp [hpsL] : ps.reverse.length ≤ decl.numParams),
        List.reverse_reverse, List.map_map]
      have hcm : (c.indices.map (dEval H M1 (fun i => us.getD i 0) (min :: mot :: ps.reverse) ∘
          fun idx => (decl.shiftRec idx).liftN 2 0)) =
          c.indices.map (dEval H M1 (fun i => (usIndOfRec decl us).getD i 0) ps.reverse) := by
        apply List.map_congr_left; intro e _; dsimp only [Function.comp_apply]
        have hL := dEval_liftN H M1 (fun i => us.getD i 0) (decl.shiftRec e) []
          [min, mot] ps.reverse
        rw [dEval_shiftRec_di (M1 := M1) H hLE hl] at hL; exact hL
      rw [hcm]
      have hcI := propK_cIdxMem H hIB hcl huses hM hwfb hts hcs hfs hlev
        (usIndOfRec decl us) (usIndOfRec_length decl hl) hokI ps hpsM
      exact dFoldApps_dCurriedLam H (DTeleMem.append H hpsM (by simpa using hcI))
    have hEq :
        dCurriedLam H M1 (fun i => us.getD i 0) []
          (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++ [majorTyK])
          (fun ρ' => dEval H M' (fun i => us.getD i 0) ρ'
            (VExpr.apps (.const it.name.mkRec (VLevel.params decl.recUvars))
              (VExpr.bvars decl.numParams 3 ++ [VExpr.bvar 2, VExpr.bvar 1] ++
               c.indices.map (fun idx => (decl.shiftRec idx).liftN 3 0) ++ [VExpr.bvar 0]))) =
        dCurriedLam H M1 (fun i => us.getD i 0) []
          (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++ [majorTyK])
          (fun ρ' => dEval H M' (fun i => us.getD i 0) ρ' (.bvar 1)) := by
      refine dCurriedLam_congr H fun xs hxs => ?_
      obtain ⟨xs123, xs4, rfl, h123, h4⟩ := hxs.split_append
      obtain ⟨ps, mot, min, rfl, hpsL, hpsM, _, hFull⟩ :=
        propK_unpackPMM H hIB hcl huses hM hwfb hts hcs hfs hlev hLE us hl hokI xs123 h123
      obtain ⟨maj, rfl, hmaj⟩ := dTeleMem_singleton_inv H h4
      have hSt3 : (ps ++ [mot, min]).reverse ++ [] = min :: mot :: ps.reverse := by
        simp [List.reverse_append]
      rw [hSt3, hMajEval ps mot min hpsL hpsM, effCar_dProp] at hmaj
      have hmajEq : maj = H.empty := H.mem_singleton.mp hmaj; subst hmajEq
      have hSt4 : (ps ++ [mot, min] ++ [H.empty]).reverse ++ [] =
          H.empty :: min :: mot :: ps.reverse := by simp [List.reverse_append]
      rw [hSt4, dEval_apps]
      simp only [dEval, params_map_eval_getD_di hl, hMRec, List.getD_cons_zero, List.getD_cons_succ]
      have hArgMap : (VExpr.bvars decl.numParams 3 ++ [VExpr.bvar 2, VExpr.bvar 1] ++
          c.indices.map (fun idx => (decl.shiftRec idx).liftN 3 0) ++ [VExpr.bvar 0]).map
          (dEval H M' (fun i => us.getD i 0) (H.empty :: min :: mot :: ps.reverse)) =
          ps ++ [mot, min] ++
            c.indices.map (dEval H M1 (fun i => (usIndOfRec decl us).getD i 0) ps.reverse) ++
            [H.empty] := by
        simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
        have hbp := dEval_bvars H M' (fun i => us.getD i 0)
          (H.empty :: min :: mot :: ps.reverse) decl.numParams 3 (by simp [hpsL]; omega)
        rw [hbp]; simp only [List.drop_succ_cons, List.drop_zero,
          List.take_of_length_le (by simp [hpsL] : ps.reverse.length ≤ decl.numParams),
          List.reverse_reverse, dEval, List.getD_cons_zero, List.getD_cons_succ,
          List.cons_append, List.nil_append, List.append_assoc]
        congr 1; congr 1; congr 1; congr 1
        apply List.map_congr_left; intro e he; dsimp only [Function.comp_apply]
        rw [dEval_hasConst_false H
          (by rw [hasConst_liftN, hasConst_shiftRec]; exact hCIdxNoRec e he) hAgNoRec]
        have hL := dEval_liftN H M1 (fun i => us.getD i 0) (decl.shiftRec e) []
          [H.empty, min, mot] ps.reverse
        rw [dEval_shiftRec_di (M1 := M1) H hLE hl] at hL; exact hL
      rw [hArgMap, dFoldApps_dCurriedLam H hFull]
      obtain ⟨ps2, mot2, min2, idxs2, _, hEqX, hps2L, hi2L, _, _, rfl, _, hRecEq, _⟩ :=
        propK_recCore H huses hwf hts hcs hfs hLE us hl _ hFull
      rw [hRecEq]
      have h1 := congrArg (List.take decl.numParams) hEqX
      simp only [List.append_assoc] at h1
      rw [List.take_left' hps2L, List.take_left' hpsL] at h1; subst h1
      have h0 : ps ++ (mot :: min ::
          (c.indices.map (dEval H M1 (fun i => (usIndOfRec decl us).getD i 0) ps.reverse) ++
            [H.empty])) = ps ++ (mot2 :: min2 :: (idxs2 ++ [H.empty])) := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using hEqX
      have hEqX' := List.append_cancel_left h0
      simp only [List.cons.injEq] at hEqX'
      obtain ⟨rfl, rfl, h2''⟩ := hEqX'
      have h3 := congrArg (List.take it.indices.length) h2''
      have hciL := (propK_cIdxMem H hIB hcl huses hM hwfb hts hcs hfs hlev
        (usIndOfRec decl us) (usIndOfRec_length decl hl) hokI ps hpsM).length_eq
      rw [List.take_left' hi2L, List.take_left' hciL] at h3; subst h3
      rw [ite_eq_left rfl]
    refine ⟨hEq, hEq.symm ▸ dCurriedLam_mem_dCurriedPi H fun xs hxs => ?_⟩
    obtain ⟨xs123, xs4, rfl, h123, h4⟩ := hxs.split_append
    obtain ⟨ps, mot, min, rfl, hpsL, hpsM, hmin'', _⟩ :=
      propK_unpackPMM H hIB hcl huses hM hwfb hts hcs hfs hlev hLE us hl hokI xs123 h123
    obtain ⟨maj, rfl, hmaj⟩ := dTeleMem_singleton_inv H h4
    have hSt3 : (ps ++ [mot, min]).reverse ++ [] = min :: mot :: ps.reverse := by
      simp [List.reverse_append]
    rw [hSt3, hMajEval ps mot min hpsL hpsM, effCar_dProp] at hmaj
    have hmajEq : maj = H.empty := H.mem_singleton.mp hmaj; subst hmajEq
    have hSt4 : (ps ++ [mot, min] ++ [H.empty]).reverse ++ [] =
        H.empty :: min :: mot :: ps.reverse := by simp [List.reverse_append]
    rw [hSt4, dEval_apps]
    simp only [dEval, List.getD_cons_zero, List.getD_cons_succ, List.map_append, List.map_map,
      List.map_singleton]
    have hcm : (c.indices.map (dEval H M' (fun i => us.getD i 0)
        (H.empty :: min :: mot :: ps.reverse) ∘ fun idx => (decl.shiftRec idx).liftN 3 0)) =
        c.indices.map (dEval H M1 (fun i => (usIndOfRec decl us).getD i 0) ps.reverse) := by
      apply List.map_congr_left; intro e he; dsimp only [Function.comp_apply]
      rw [dEval_hasConst_false H
        (by rw [hasConst_liftN, hasConst_shiftRec]; exact hCIdxNoRec e he) hAgNoRec]
      have hL := dEval_liftN H M1 (fun i => us.getD i 0) (decl.shiftRec e) []
        [H.empty, min, mot] ps.reverse
      rw [dEval_shiftRec_di (M1 := M1) H hLE hl] at hL; exact hL
    rwa [hcm]

private theorem propK_eta_unit_ok {env : Spec.VEnv} {M : VName → List Nat → H.Val}
    {decl : VInductDecl} {it : VInductType} {c : VInductCtor}
    (huses : EnvUsesOnlyDeclared env) (hwf : decl.WF env)
    (hts : decl.types = [it]) (hcs : it.ctors = [c]) (hfs : c.fields = [])
    {df : VDefEq} {us : List Nat} (hl : us.length = df.uvars)
    (hmem : df ∈ decl.structEtaDefEq?.toList ∨ df ∈ decl.unitEqDefEq?.toList) :
    let v := fun i => us.getD i 0
    dEval H (propKM H M decl it c) v [] df.lhs = dEval H (propKM H M decl it c) v [] df.rhs ∧
    H.mem (dEval H (propKM H M decl it c) v [] df.lhs)
      (effCar H (dEval H (propKM H M decl it c) v [] df.type)) := by
  have hnd := hwf.names_nodup
  simp only [VInductDecl.allDeclaredNames, hts, hcs, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.nodup_cons, List.mem_cons, not_or] at hnd
  have hneIC : it.name ≠ c.name := hnd.1.1
  have hneIR : it.name ≠ it.name.mkRec := hnd.1.2.1
  have hneCR : c.name ≠ it.name.mkRec := hnd.2.1.1
  have hPU := UnivMetaIndPreserveDepth.vTelescopeWF_usesOnlyDeclared huses
    (fun _ h => False.elim (List.not_mem_nil h)) hwf.params_wf
  let M' := propKM H M decl it c
  have hMInd : ∀ us0, M' it.name us0 =
      dCurriedLam H M (fun i => us0.getD i 0) [] (decl.params ++ it.indices) (fun _ => dProp H 0) :=
    fun us0 => by simp [M', propKM, propKM1, hneIR]
  have hMCtor : ∀ us0, M' c.name us0 =
      dCurriedLam H M (fun i => us0.getD i 0) [] decl.params (fun _ => H.empty) :=
    fun us0 => by simp [M', propKM, propKM1, hneCR, hneIC.symm]
  have hag : ∀ nm us0, nm ∉ decl.allDeclaredNames → M' nm us0 = M nm us0 := fun nm us0 hnm => by
    have h1 : nm ≠ it.name := fun h => hnm (by simp [VInductDecl.allDeclaredNames, hts, hcs, h])
    have h2 : nm ≠ c.name := fun h => hnm (by simp [VInductDecl.allDeclaredNames, hts, hcs, h])
    have h3 : nm ≠ it.name.mkRec := fun h => hnm (by
      simp [VInductDecl.allDeclaredNames, hts, hcs, h])
    simp [M', propKM, propKM1, h1, h2, h3]
  have hPsM : ∀ {v ρ ps}, DTeleMem H M' v ρ decl.params ps → DTeleMem H M v ρ decl.params ps := by
    have hgen : ∀ {tele : List VExpr},
        (∀ A ∈ tele, A.hasConst (fun n => (env.constants n).isNone) = false) →
        ∀ {v ρ ps}, DTeleMem H M' v ρ tele ps → DTeleMem H M v ρ tele ps := by
      intro tele ht v ρ ps h; induction h with
      | nil => exact .nil
      | cons hx _ ih =>
        rw [dEval_addInduct_old_dp H hwf hag (ht _ List.mem_cons_self)] at hx
        exact .cons hx (ih fun B hB => ht B (List.mem_cons_of_mem _ hB))
    exact fun {_ _ _} h => hgen hPU h
  have hbvLift : ∀ (n off k : Nat),
      (VExpr.bvars n off).map (·.liftN k 0) = VExpr.bvars n (off + k) := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ m ihm =>
      intro off k; simp only [VExpr.bvars, List.map_cons, VExpr.liftN, Nat.zero_le,
        ↓reduceIte, ihm]; congr 2; omega
  rcases hmem with hEta | hUnit
  · unfold VInductDecl.structEtaDefEq? at hEta
    cases hnr : (decl.isNonRecStruct && decl.largeElim) with
    | false => simp [hnr] at hEta
    | true =>
      have hidxs : it.indices = [] := by
        rw [Bool.and_eq_true] at hnr; unfold VInductDecl.isNonRecStruct at hnr
        rw [hts, Bool.and_eq_true, Bool.and_eq_true] at hnr; exact List.isEmpty_iff.mp hnr.1.2.1
      simp only [hnr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hts, hcs, hfs,
        List.length_nil, Option.mem_toList, Option.some.injEq] at hEta
      subst hEta; dsimp only at hl ⊢
      simp only [mkStructProjs, List.append_nil, dEval_lams, dEval_foralls]
      have hEq :
          dCurriedLam H M' (fun i => us.getD i 0) []
            (decl.params ++
              [VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 0)])
            (fun ρ' => dEval H M' (fun i => us.getD i 0) ρ' (.bvar 0)) =
          dCurriedLam H M' (fun i => us.getD i 0) []
            (decl.params ++
              [VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 0)])
            (fun ρ' => dEval H M' (fun i => us.getD i 0) ρ'
              (VExpr.apps (.const c.name decl.indLvls) (VExpr.bvars decl.numParams 1))) := by
        refine dCurriedLam_congr H fun xs hxs => ?_
        obtain ⟨ps, xs2, rfl, h1, h2⟩ := hxs.split_append
        have hpsM := hPsM h1; have hpsL : ps.length = decl.numParams := hpsM.length_eq
        obtain ⟨s, rfl, hs⟩ := dTeleMem_singleton_inv H h2
        have hITy : dEval H M' (fun i => us.getD i 0) (ps.reverse ++ [])
            (VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 0)) =
            dProp H 0 := by
          rw [List.append_nil, dEval_apps, dEval_bvars H M' _ _ _ 0 (by simp [hpsL])]
          simp only [dEval, VInductDecl.indLvls, params_map_eval_getD_di hl, hMInd, hidxs,
            List.append_nil, List.drop_zero,
            List.take_of_length_le (by simp [hpsL] : ps.reverse.length ≤ decl.numParams),
            List.reverse_reverse]
          exact dFoldApps_dCurriedLam H hpsM
        rw [hITy, effCar_dProp] at hs
        have hsEq : s = H.empty := H.mem_singleton.mp hs; subst hsEq
        have hSt : (ps ++ [H.empty]).reverse ++ [] = H.empty :: ps.reverse := by
          simp [List.reverse_append]
        rw [hSt, dEval_apps]
        simp only [dEval, List.getD_cons_zero, VInductDecl.indLvls, params_map_eval_getD_di hl,
          hMCtor]
        rw [dEval_bvars H M' _ _ _ 1 (by simp [hpsL]; omega)]
        simp only [List.drop_succ_cons, List.drop_zero,
          List.take_of_length_le (by simp [hpsL] : ps.reverse.length ≤ decl.numParams),
          List.reverse_reverse]
        exact (dFoldApps_dCurriedLam H (b := fun _ => H.empty) hpsM).symm
      refine ⟨hEq, dCurriedLam_mem_dCurriedPi H fun xs hxs => ?_⟩
      obtain ⟨ps, xs2, rfl, _, h2⟩ := hxs.split_append
      obtain ⟨s, rfl, hs⟩ := dTeleMem_singleton_inv H h2
      have hSt : (ps ++ [s]).reverse ++ [] = s :: ps.reverse := by simp [List.reverse_append]
      rw [hSt]; simp only [dEval, List.getD_cons_zero]
      have hL := dEval_liftN H M' (fun i => us.getD i 0)
        (VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 0)) [] [s] ps.reverse
      have hLiftB : (VExpr.apps (.const it.name decl.indLvls)
          (VExpr.bvars decl.numParams 0)).liftN 1 0 =
          VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 1) := by
        rw [VExpr.liftN_apps, hbvLift]; rfl
      rw [← hLiftB]; simpa [M'] using hL.symm ▸ (by simpa [M'] using hs)
  · unfold VInductDecl.unitEqDefEq? at hUnit
    cases hu : decl.isUnitStruct with
    | false => simp [hu] at hUnit
    | true =>
      have hidxs : it.indices = [] := by
        unfold VInductDecl.isUnitStruct at hu
        rw [hts, Bool.and_eq_true, Bool.and_eq_true] at hu; exact List.isEmpty_iff.mp hu.2.1
      simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hts,
        Option.mem_toList, Option.some.injEq] at hUnit
      subst hUnit; dsimp only at hl ⊢; simp only [dEval_lams, dEval_foralls]
      have hEq :
          dCurriedLam H M' (fun i => us.getD i 0) []
            (decl.params ++
              [VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 0),
               VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 1)])
            (fun ρ' => dEval H M' (fun i => us.getD i 0) ρ' (.bvar 1)) =
          dCurriedLam H M' (fun i => us.getD i 0) []
            (decl.params ++
              [VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 0),
               VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 1)])
            (fun ρ' => dEval H M' (fun i => us.getD i 0) ρ' (.bvar 0)) := by
        refine dCurriedLam_congr H fun xs hxs => ?_
        obtain ⟨ps, xs2, rfl, h1, h2⟩ := hxs.split_append
        have hpsM := hPsM h1; have hpsL : ps.length = decl.numParams := hpsM.length_eq
        obtain ⟨x, y, rfl, hx, hy⟩ := dTeleMem_pair_inv H h2
        have hITy0 : dEval H M' (fun i => us.getD i 0) (ps.reverse ++ [])
            (VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 0)) =
            dProp H 0 := by
          rw [List.append_nil, dEval_apps, dEval_bvars H M' _ _ _ 0 (by simp [hpsL])]
          simp only [dEval, VInductDecl.indLvls, params_map_eval_getD_di hl, hMInd, hidxs,
            List.append_nil, List.drop_zero,
            List.take_of_length_le (by simp [hpsL] : ps.reverse.length ≤ decl.numParams),
            List.reverse_reverse]
          exact dFoldApps_dCurriedLam H hpsM
        have hITy1 : dEval H M' (fun i => us.getD i 0) (x :: (ps.reverse ++ []))
            (VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 1)) =
            dProp H 0 := by
          rw [List.append_nil, dEval_apps, dEval_bvars H M' _ _ _ 1 (by simp [hpsL]; omega)]
          simp only [dEval, VInductDecl.indLvls, params_map_eval_getD_di hl, hMInd, hidxs,
            List.append_nil, List.drop_succ_cons, List.drop_zero,
            List.take_of_length_le (by simp [hpsL] : ps.reverse.length ≤ decl.numParams),
            List.reverse_reverse]
          exact dFoldApps_dCurriedLam H hpsM
        rw [hITy0, effCar_dProp] at hx; rw [hITy1, effCar_dProp] at hy
        have hx0 := H.mem_singleton.mp hx; have hy0 := H.mem_singleton.mp hy
        have hSt : (ps ++ [x, y]).reverse ++ [] = y :: x :: ps.reverse := by
          simp [List.reverse_append]
        rw [hSt]; simp only [dEval, List.getD_cons_zero, List.getD_cons_succ, hx0, hy0]
      refine ⟨hEq, dCurriedLam_mem_dCurriedPi H fun xs hxs => ?_⟩
      obtain ⟨ps, xs2, rfl, _, h2⟩ := hxs.split_append
      obtain ⟨x, y, rfl, hx, _⟩ := dTeleMem_pair_inv H h2
      have hSt : (ps ++ [x, y]).reverse ++ [] = y :: x :: ps.reverse := by
        simp [List.reverse_append]
      rw [hSt]; simp only [dEval, List.getD_cons_zero, List.getD_cons_succ]
      have hL := dEval_liftN H M' (fun i => us.getD i 0)
        (VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 0))
        [] [y, x] ps.reverse
      have hLift2 : (VExpr.apps (.const it.name decl.indLvls)
          (VExpr.bvars decl.numParams 0)).liftN 2 0 =
          VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 2) := by
        rw [VExpr.liftN_apps, hbvLift]; rfl
      rw [← hLift2]; simpa [M'] using hL.symm ▸ (by simpa [M'] using hx)

public section

/-- **100% General `DEnvModel` Preservation for ANY `Prop` K-Target Inductive**
(`dEnvModel_addInduct_propK`: `decl.types = [it]`, `it.ctors = [c]`, `c.fields = []`,
`decl.level = .zero`, `decl.isK = true`, `decl.largeElim = true`, arbitrary params & arbitrary
indices — simultaneously covers `True`, `Eq.{u}`, AND 4-index `NativeBinWp` in `bs_kissat`!)! -/
theorem dEnvModel_addInduct_propK {bud : VBudget} {env : Spec.VEnv}
    {M : VName → List Nat → H.Val} {decl : VInductDecl} {it : VInductType} {c : VInductCtor}
    {okInd : List Nat → Prop} {InBoundInd : Nat → Prop}
    (hIB : ∀ k, InBoundInd k → InBound k)
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : DEnvModel H bud env M)
    (hwfb : InductWFB InBoundInd bud env decl okInd)
    (hts : decl.types = [it]) (hcs : it.ctors = [c]) (hfs : c.fields = [])
    (hlev : decl.level = .zero) (hLE : decl.largeElim = true) (hK : decl.isK = true) :
    ∃ M', DEnvModel H (addInductBudget (InBound := InBoundInd) bud decl okInd)
      (decl.addInduct env) M' ∧
      (∀ nm us, nm ∉ decl.allDeclaredNames → M' nm us = M nm us) := by
  have hwf := hwfb.wf
  have hag : ∀ nm us, nm ∉ decl.allDeclaredNames → propKM H M decl it c nm us = M nm us :=
    fun nm us hnm => by
      have h1 : nm ≠ it.name := fun h => hnm (by simp [VInductDecl.allDeclaredNames, hts, hcs, h])
      have h2 : nm ≠ c.name := fun h => hnm (by simp [VInductDecl.allDeclaredNames, hts, hcs, h])
      have h3 : nm ≠ it.name.mkRec := fun h => hnm (by
        simp [VInductDecl.allDeclaredNames, hts, hcs, h])
      simp [propKM, propKM1, h1, h2, h3]
  refine ⟨propKM H M decl it c,
    ⟨propK_consts_ok H hIB hcl huses hM hwfb hts hcs hfs hlev hLE,
     fun df us hd hl hok => ?_⟩, hag⟩
  rcases hd with hdOld | hmem
  · have hdOld0 : env.defeqs df := by rw [addInduct_prefix_defeqs_di] at hdOld; exact hdOld
    obtain ⟨_, hn1, hn2⟩ := dAddInduct_old_defeq_not_mem huses hwf hdOld0
    have hok0 : bud.okDefEq df us := by
      dsimp only [addInductBudget] at hok; rw [ite_eq_right hn1, ite_eq_right hn2] at hok; exact hok
    have hu := huses.2 df hdOld0
    dsimp only
    rw [dEval_addInduct_old_dp H hwf hag hu.1, dEval_addInduct_old_dp H hwf hag hu.2.1,
      dEval_addInduct_old_dp H hwf hag hu.2.2]
    exact hM.defeqs_ok df us hdOld0 hl hok0
  · have hProjNil : decl.projRedDefEqs = [] := by
      unfold VInductDecl.projRedDefEqs; split
      · rfl
      · simp [hts, hcs, hfs]
    simp only [VInductDecl.allDefEqs, hProjNil, List.mem_append, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((hI | hK') | hE) | hU
    · exact propK_iota_k_ok H hIB hcl huses hM hwfb hts hcs hfs hlev hLE hK hl (Or.inl hI) hok
    · exact propK_iota_k_ok H hIB hcl huses hM hwfb hts hcs hfs hlev hLE hK hl (Or.inr hK') hok
    · exact propK_eta_unit_ok H huses hwf hts hcs hfs hl (Or.inl hE)
    · exact propK_eta_unit_ok H huses hwf hts hcs hfs hl (Or.inr hU)

/-! ## 2. General 0-Param 0-Index 1-Field Non-Rec `Sort 1` Struct (`String` / `ByteArray`) -/

/-- **100% General `DEnvModel` + `DOneCtorProjSem` Preservation for ANY 0-Param 0-Index 1-Ctor
1-Field Non-Recursive `Sort 1` Structure** (`dEnvModel_addInduct_nonRec1FieldType`):
Covers BOTH `vStringDeclKw` (`String.mk : Nat → String`) AND `vByteArrayDeclKw`
(`ByteArray.mk : Nat → ByteArray`) in `bs_kissat` / `bs_cec` / `bs_arisca`, discharging `iota`,
`projRed`, `structEta`, AND full `DOneCtorProjSem` across `oc ∨ DeclOneCtorField`! -/
theorem dEnvModel_addInduct_nonRec1FieldType {bud : VBudget} {env : Spec.VEnv}
    {M : VName → List Nat → H.Val} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {I C : VName} {F : VExpr}
    (huses : EnvUsesOnlyDeclared env) (hM : DEnvModel H bud env M)
    (h1c : DOneCtorProjSem H M oc)
    (h1cOld : ∀ {I0 np ni nf nrecs curIdx}, oc I0 np ni nf nrecs curIdx →
      env.constants I0 ≠ none ∧ env.constants I0.mkRec ≠ none)
    (hFUses : F.hasConst (fun n => (env.constants n).isNone) = false)
    (hFWf : F.WF 0 0)
    (hFTyU1 : H.mem (dEval H M (fun _ => 0) [] F) (effCar H (dU H 1 H.inBound_one)))
    (hfI : env.constants I = none) (hfC : env.constants C = none)
    (hfR : env.constants I.mkRec = none)
    (hneIC : I ≠ C) (hneIR : I ≠ I.mkRec) (hneCR : C ≠ I.mkRec)
    {okInd : List Nat → Prop} {InBoundInd : Nat → Prop} :
    let decl : VInductDecl :=
      { uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false
        types := [{ name := I, indices := []
                    ctors := [{ name := C, fields := [F], fieldSorts := [.succ .zero]
                                indices := [] }] }] }
    ∃ M',
      DEnvModel H (addInductBudget (InBound := InBoundInd) bud decl okInd)
        (decl.addInduct env) M' ∧
      DOneCtorProjSem H M'
        (fun I0 np ni nf nrecs curIdx =>
          oc I0 np ni nf nrecs curIdx ∨
            DeclOneCtorField (.induct decl) I0 np ni nf nrecs curIdx) ∧
      (∀ nm us, (env.constants nm).isNone = false → M' nm us = M nm us) := by
  intro decl
  have hFNoI : F.hasConst (fun n => [I].contains n) = false := by
    have hmono : ∀ (e : VExpr), e.hasConst (fun n => (env.constants n).isNone) = false →
        e.hasConst (fun n => [I].contains n) = false := fun e => by
      induction e with
      | bvar _ | sort _ => intro _; rfl
      | const n _ =>
        intro h0; simp only [VExpr.hasConst, List.contains_eq_mem, List.mem_singleton,
          decide_eq_false_iff_not] at h0 ⊢
        intro heq; rw [heq, hfI] at h0; cases h0
      | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
        intro h0; simp only [VExpr.hasConst, Bool.or_eq_false_iff] at h0 ⊢
        exact ⟨ih1 h0.1, ih2 h0.2⟩
    exact hmono F hFUses
  have hRecF : decl.recFieldsOf
      { name := C, fields := [F], fieldSorts := [.succ .zero], indices := [] } = [] := by
    unfold VInductDecl.recFieldsOf VInductDecl.recFieldsOf.go
    have hocc : decl.hasIndOcc F = false := hFNoI
    rw [ite_eq_right (by rw [hocc]; decide)]; rfl
  have hIsRecF : decl.isRec = false := by
    unfold VInductDecl.isRec; dsimp only [decl]
    simp only [List.any_cons, List.any_nil, Bool.or_false]; exact hFNoI
  have hNrs : decl.isNonRecStruct = true := by
    unfold VInductDecl.isNonRecStruct; rw [hIsRecF]; rfl
  have hG1 := H.groth_U 1 (Nat.le_refl 1) H.inBound_one
  let Fv : H.Val := dEval H M (fun _ => 0) [] F
  have hFCarU1 : H.mem (effCar H Fv) (H.U 1 (Nat.le_refl 1) H.inBound_one) := by
    have h0 := hFTyU1; rw [effCar_dU H 1 H.inBound_one] at h0
    obtain ⟨_, hdt, _, hcar⟩ := H.mem_sep.mp h0
    have heff : effCar H Fv = dCar H Fv := by unfold effCar; rw [ite_eq_left hdt]
    rwa [heff]
  let tag0 (x : H.Val) : H.Val := H.pair (H.natVal 0) x
  let carI : H.Val := H.image tag0 (effCar H Fv)
  let tyI : H.Val := dType H false 0 carI (tag0 (effPt H Fv))
  have hdtI : IsDType H tyI :=
    ⟨false, 0, carI, tag0 (effPt H Fv), rfl, H.mem_image.mpr ⟨effPt H Fv, effPt_mem H Fv, rfl⟩,
     fun h => Bool.noConfusion h,
     fun _ hm => let ⟨_, _, hEq⟩ := H.mem_image.mp hm; H.pair_ne_empty _ _ hEq⟩
  have hEffI : effCar H tyI = carI := effCar_dType H hdtI
  have hCarIU1 : H.mem carI (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    hG1.2.2.2.2.2.2 _ _ hFCarU1 fun x hx => hG1.pair_mem (hG1.natVal_mem 0) (hG1.1 x _ hx hFCarU1)
  have hTyIU1 : H.mem tyI (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    hG1.pair_mem (hG1.pair_mem (hG1.natVal_mem 0) (hG1.natVal_mem 0))
      (hG1.pair_mem hCarIU1 (hG1.pair_mem (hG1.natVal_mem 0) (hG1.1 _ _ (effPt_mem H Fv) hFCarU1)))
  let ctorVal : H.Val := dLam H Fv tag0
  have hCtorApp : ∀ x, H.mem x (effCar H Fv) → dApp H ctorVal x = tag0 x := fun x hx => by
    dsimp only [ctorVal]; rw [dApp_dLam H hx]
  let recVal (u : Nat) : H.Val :=
    dLam H (dPi H tyI fun _ => dSort H u) fun mot =>
      dLam H (dPi H Fv fun x => dApp H mot (tag0 x)) fun min =>
        dLam H tyI fun s => dApp H min (H.snd s)
  let M' : VName → List Nat → H.Val := fun nm us =>
    if nm = I then tyI
    else if nm = C then ctorVal
    else if nm = I.mkRec then recVal (us.getD 0 0)
    else M nm us
  have hag : ∀ nm us, (env.constants nm).isNone = false → M' nm us = M nm us := fun nm us hc => by
    have h1 : nm ≠ I := fun h => by rw [h, hfI] at hc; cases hc
    have h2 : nm ≠ C := fun h => by rw [h, hfC] at hc; cases hc
    have h3 : nm ≠ I.mkRec := fun h => by rw [h, hfR] at hc; cases hc
    simp [M', h1, h2, h3]
  have hMI : ∀ us, M' I us = tyI := fun _ => by simp [M']
  have hMC : ∀ us, M' C us = ctorVal := fun _ => by simp [M', hneIC.symm]
  have hMR : ∀ us, M' I.mkRec us = recVal (us.getD 0 0) := fun _ => by
    simp [M', hneIR.symm, hneCR.symm]
  have hFInstL0 : ∀ ls, F.instL ls = F := fun ls => by
    have hl0 : ∀ u : VLevel, u.WF 0 → u.inst ls = u := fun u => by
      induction u with
      | zero => intro _; rfl
      | succ _ ih => intro h; exact congrArg VLevel.succ (ih h)
      | max _ _ ih1 ih2 => intro h; simp [VLevel.inst, ih1 h.1, ih2 h.2]
      | imax _ _ ih1 ih2 => intro h; simp [VLevel.inst, ih1 h.1, ih2 h.2]
      | param i => intro h; exact False.elim (Nat.not_lt_zero i h)
    have haux : ∀ (e : VExpr), e.LevelWF 0 → e.instL ls = e := fun e => by
      induction e with
      | bvar _ => intro _; rfl
      | sort l => intro hl; exact congrArg VExpr.sort (hl0 l hl)
      | const _ us0 =>
        intro hl; simp only [VExpr.instL]; congr 1
        induction us0 with
        | nil => rfl
        | cons l rs ih =>
          simp only [List.map_cons, hl0 l (hl l List.mem_cons_self),
            ih fun x hx => hl x (List.mem_cons_of_mem _ hx)]
      | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
        intro h; simp [VExpr.instL, ih1 h.1, ih2 h.2]
    exact haux F hFWf.1
  have hFEval : ∀ v ρ, dEval H M' v ρ F = Fv := fun v ρ => by
    rw [dEval_hasConst_false H hFUses hag, dEval_closed0 H M v hFWf.2 ρ]
    exact dEval_levelWF H M hFWf.1 (fun _ hi => False.elim (Nat.not_lt_zero _ hi)) []
  have hFLift : ∀ n k, F.liftN n k = F := fun n k =>
    VExpr.liftN_closed (VExpr.closedN_mono (Nat.zero_le k) hFWf.2)
  have hRecTyEq : decl.recTypeExpr 0
      { name := I, indices := []
        ctors := [{ name := C, fields := [F], fieldSorts := [.succ .zero], indices := [] }] } =
      .forallE (.forallE (.const I []) (.sort (.param 0)))
        (.forallE (.forallE F (.app (.bvar 1) (.app (.const C []) (.bvar 0))))
          (.forallE (.const I []) (.app (.bvar 2) (.bvar 0)))) := by
    unfold VInductDecl.recTypeExpr
    have hm1 : decl.minorTele = [.forallE F (.app (.bvar 1) (.app (.const C []) (.bvar 0)))] := by
      simp [VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.allCtors,
        VInductDecl.allCtors.go, VInductDecl.numParams, hRecF, VInductDecl.shiftRec,
        VInductDecl.indLvlsInRec, VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars,
        VExpr.liftN_zero, hFInstL0, hFLift, decl]
    rw [hm1]; rfl
  have hConstsEq : ∀ nm, (decl.addInduct env).constants nm =
      if nm = I.mkRec then some ⟨1, .forallE (.forallE (.const I []) (.sort (.param 0)))
        (.forallE (.forallE F (.app (.bvar 1) (.app (.const C []) (.bvar 0))))
          (.forallE (.const I []) (.app (.bvar 2) (.bvar 0))))⟩
      else if nm = C then some ⟨0, .forallE F (.const I [])⟩
      else if nm = I then some ⟨0, .sort (.succ .zero)⟩
      else env.constants nm := fun nm => by
    change (if nm = I.mkRec then some ⟨1, decl.recTypeExpr 0 _⟩
      else if nm = C then some ⟨0, .forallE F (.const I [])⟩
      else if nm = I then some ⟨0, .sort (.succ .zero)⟩
      else env.constants nm) = _
    rw [hRecTyEq]
  have hRecApp : ∀ u mot min s,
      H.mem mot (effCar H (dPi H tyI fun _ => dSort H u)) →
      H.mem min (effCar H (dPi H Fv fun x => dApp H mot (tag0 x))) →
      H.mem s (effCar H tyI) →
      dApp H (dApp H (dApp H (recVal u) mot) min) s = dApp H min (H.snd s) :=
    fun u mot min s hm hmin hs => by
      dsimp only [recVal]; rw [dApp_dLam H hm, dApp_dLam H hmin, dApp_dLam H hs]
  let iotaDf : VDefEq :=
    ⟨1, .lam (.forallE (.const I []) (.sort (.param 0)))
          (.lam (.forallE F (.app (.bvar 1) (.app (.const C []) (.bvar 0))))
            (.lam F (.app (.app (.app (.const I.mkRec [.param 0]) (.bvar 2)) (.bvar 1))
              (.app (.const C []) (.bvar 0))))),
        .lam (.forallE (.const I []) (.sort (.param 0)))
          (.lam (.forallE F (.app (.bvar 1) (.app (.const C []) (.bvar 0))))
            (.lam F (.app (.bvar 1) (.bvar 0)))),
        .forallE (.forallE (.const I []) (.sort (.param 0)))
          (.forallE (.forallE F (.app (.bvar 1) (.app (.const C []) (.bvar 0))))
            (.forallE F (.app (.bvar 2) (.app (.const C []) (.bvar 0)))))⟩
  let projE (sE : VExpr) : VExpr :=
    .app (.app (.app (.const I.mkRec [.succ .zero]) (.lam (.const I []) F)) (.lam F (.bvar 0))) sE
  let etaDf : VDefEq :=
    ⟨0, .lam (.const I []) (.bvar 0),
        .lam (.const I []) (.app (.const C []) (projE (.bvar 0))),
        .forallE (.const I []) (.const I [])⟩
  let projDf : VDefEq :=
    ⟨0, .lam F (projE (.app (.const C []) (.bvar 0))), .lam F (.bvar 0), .forallE F F⟩
  have hIotaEq : decl.iotaDefEqs = [iotaDf] := by
    have h0 : decl.iotaDefEqs = [decl.mkIotaDefEq 0 0
        { name := I, indices := []
          ctors := [{ name := C, fields := [F], fieldSorts := [.succ .zero], indices := [] }] }
        { name := C, fields := [F], fieldSorts := [.succ .zero], indices := [] }] := rfl
    rw [h0]; unfold VInductDecl.mkIotaDefEq
    have hm1 : decl.minorTele = [.forallE F (.app (.bvar 1) (.app (.const C []) (.bvar 0)))] := by
      simp [VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.allCtors,
        VInductDecl.allCtors.go, VInductDecl.numParams, hRecF, VInductDecl.shiftRec,
        VInductDecl.indLvlsInRec, VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars,
        VExpr.liftN_zero, hFInstL0, hFLift, decl]
    rw [hm1, hRecF]
    simp [decl, VInductDecl.recUvars, VInductDecl.numParams, VInductDecl.motiveTele,
      VInductDecl.motiveBase, VInductDecl.elimLevel, VInductDecl.indLvlsInRec,
      VInductDecl.shiftRec, VInductDecl.allCtors, VInductDecl.allCtors.go, VLevel.params,
      VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN_zero, hFInstL0, hFLift,
      iotaDf]
  have hEtaEq : decl.structEtaDefEq? = some etaDf := by
    unfold VInductDecl.structEtaDefEq?; rw [hNrs]
    simp [decl, mkStructProjs, VInductDecl.numParams, VInductDecl.indLvls,
      VLevel.params, VLevel.inst, VExpr.lams, VExpr.foralls, VExpr.apps, VExpr.bvars,
      VExpr.instList, hFInstL0, etaDf, projE]
  have hProjEq : decl.projRedDefEqs = [projDf] := by
    unfold VInductDecl.projRedDefEqs; rw [hNrs]
    simp [decl, mkStructProjs, mkStructProj, VInductDecl.numParams, VInductDecl.indLvls,
      VLevel.params, VLevel.inst, VExpr.lams, VExpr.foralls, VExpr.apps, VExpr.bvars,
      VExpr.instList, hFLift, hFInstL0, projDf, projE]
  have hAllEq : decl.allDefEqs = [iotaDf, etaDf, projDf] := by
    have hK : decl.kDefEq? = none := rfl
    have hU : decl.unitEqDefEq? = none := by
      simp [VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct, decl]
    rw [VInductDecl.allDefEqs, hIotaEq, hK, hEtaEq, hProjEq, hU]; rfl
  have hProjEval : ∀ (v : Nat → Nat) (ρ : List H.Val) (sE : VExpr),
      H.mem (dEval H M' v ρ sE) (effCar H tyI) →
      dEval H M' v ρ (projE sE) = H.snd (dEval H M' v ρ sE) := fun v ρ sE hs => by
    dsimp only [projE]
    simp only [dEval, VLevel.eval, Nat.zero_add, List.map_cons, List.map_nil, List.getD_cons_zero,
      hMR, hMI, hFEval]
    have hmot : H.mem (dLam H tyI fun _ => Fv) (effCar H (dPi H tyI fun _ => dSort H 1)) := by
      rw [dSort_pos H H.inBound_one]; exact dLam_mem_dPi H fun _ _ => hFTyU1
    have hmin : H.mem (dLam H Fv fun x => x)
        (effCar H (dPi H Fv fun x => dApp H (dLam H tyI fun _ => Fv) (tag0 x))) :=
      dLam_mem_dPi H fun x hx => by
        rw [dApp_dLam H (by rw [hEffI]; exact H.mem_image.mpr ⟨x, hx, rfl⟩)]; exact hx
    rw [hRecApp 1 (dLam H tyI fun _ => Fv) (dLam H Fv fun x => x) (dEval H M' v ρ sE) hmot hmin hs]
    have hs' := hs; rw [hEffI] at hs'; obtain ⟨x, hx, hEq⟩ := H.mem_image.mp hs'
    rw [← hEq, show H.snd (tag0 x) = x from H.snd_pair _ _, dApp_dLam H hx]
  refine ⟨M', ⟨fun nm ci us hc hl hok => ?_, fun df us hd hl hok => ?_⟩, ?_, hag⟩
  · rw [hConstsEq] at hc
    by_cases hR : nm = I.mkRec
    · subst hR; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
      rw [hMR]
      simp only [dEval, VLevel.eval, hMI, hMC, hFEval, List.map_nil, List.getD_cons_zero,
        List.getD_cons_succ]
      refine dLam_mem_dPi H fun mot _ => ?_
      have hPiEq : (dPi H Fv fun x => dApp H mot (dApp H ctorVal x)) =
          (dPi H Fv fun x => dApp H mot (tag0 x)) := dPi_congr H fun x hx => by rw [hCtorApp x hx]
      rw [hPiEq]
      refine dLam_mem_dPi H fun min hmin => dLam_mem_dPi H fun s hs => ?_
      rw [hEffI] at hs; obtain ⟨x, hx, rfl⟩ := H.mem_image.mp hs
      simpa only [tag0, H.snd_pair] using dApp_mem_dPi H hmin hx
    · simp only [hR, ↓reduceIte] at hc
      by_cases hC : nm = C
      · subst hC; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
        rw [hMC]; simp only [dEval, hMI, hFEval]
        exact dLam_mem_dPi H fun x hx => by rw [hEffI]; exact H.mem_image.mpr ⟨x, hx, rfl⟩
      · simp only [hC, ↓reduceIte] at hc
        by_cases hI : nm = I
        · subst hI; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
          rw [hMI, dEval_sort_pos H M' _ [] (.succ .zero) H.inBound_one]
          dsimp only [VLevel.eval]; rw [effCar_dU H 1 H.inBound_one]
          exact H.mem_sep.mpr ⟨hTyIU1, hdtI,
            fun h => Bool.noConfusion ((dIsProp_dType H false 0 _ _).mp h),
            by dsimp only [tyI]; rw [dCar_dType]; exact hCarIU1⟩
        · simp only [hI, ↓reduceIte] at hc
          have hok0 : bud.okConst nm us := by
            simpa [addInductBudget, VInductDecl.indNames, decl, hI, hC, hR] using hok
          rw [hag nm us (by simp [hc]), dEval_hasConst_false H (huses.1 nm ci hc) hag]
          exact hM.consts_ok nm ci us hc hl hok0
  · rcases hd with hdOld | hmem
    · rw [addInduct_prefix_defeqs_di] at hdOld
      have hnotIota : df ≠ iotaDf := fun h => by
        subst h; have hu := (huses.2 _ hdOld).1; simp [iotaDf, VExpr.hasConst, hfI, hfC, hfR] at hu
      have hnotEta : df ≠ etaDf := fun h => by
        subst h; have hu := (huses.2 _ hdOld).1; simp [etaDf, VExpr.hasConst, hfI] at hu
      have hnotProj : df ≠ projDf := fun h => by
        subst h; have hu := (huses.2 _ hdOld).1
        simp [projDf, projE, VExpr.hasConst, hfI, hfC, hfR] at hu
      have hok0 : bud.okDefEq df us := by
        have hK : decl.kDefEq? = none := rfl
        have hU : decl.unitEqDefEq? = none := by
          simp [VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct, decl]
        simpa [addInductBudget, hIotaEq, hK, hEtaEq, hProjEq, hU, hnotIota, hnotEta, hnotProj] using
          hok
      have hu := huses.2 df hdOld
      dsimp only; rw [dEval_hasConst_false H hu.1 hag, dEval_hasConst_false H hu.2.1 hag,
        dEval_hasConst_false H hu.2.2 hag]
      exact hM.defeqs_ok df us hdOld hl hok0
    · rw [hAllEq] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · dsimp only [iotaDf]
        have hEq :
            dLam H (dPi H tyI fun _ => dSort H (us.getD 0 0)) (fun mot =>
              dLam H (dPi H Fv fun x => dApp H mot (dApp H ctorVal x)) fun min =>
                dLam H Fv fun x =>
                  dApp H (dApp H (dApp H (recVal (us.getD 0 0)) mot) min) (dApp H ctorVal x)) =
            dLam H (dPi H tyI fun _ => dSort H (us.getD 0 0)) (fun mot =>
              dLam H (dPi H Fv fun x => dApp H mot (dApp H ctorVal x)) fun min =>
                dLam H Fv fun x => dApp H min x) :=
          dLam_congr H fun mot hm => dLam_congr H fun min hmin => dLam_congr H fun x hx => by
            have hPiEq : (dPi H Fv fun y => dApp H mot (dApp H ctorVal y)) =
                (dPi H Fv fun y => dApp H mot (tag0 y)) :=
              dPi_congr H fun y hy => by rw [hCtorApp y hy]
            rw [hPiEq] at hmin
            rw [hCtorApp x hx,
              hRecApp (us.getD 0 0) mot min (tag0 x) hm hmin
                (by rw [hEffI]; exact H.mem_image.mpr ⟨x, hx, rfl⟩)]
            simp only [tag0, H.snd_pair]
        have hMem : H.mem
            (dLam H (dPi H tyI fun _ => dSort H (us.getD 0 0)) fun mot =>
              dLam H (dPi H Fv fun x => dApp H mot (dApp H ctorVal x)) fun min =>
                dLam H Fv fun x => dApp H min x)
            (effCar H (dPi H (dPi H tyI fun _ => dSort H (us.getD 0 0)) fun mot =>
              dPi H (dPi H Fv fun x => dApp H mot (dApp H ctorVal x)) fun _ =>
                dPi H Fv fun x => dApp H mot (dApp H ctorVal x))) :=
          dLam_mem_dPi H fun _ _ => dLam_mem_dPi H fun _ hmin => dLam_mem_dPi H fun _ hx =>
            dApp_mem_dPi H hmin hx
        simpa only [dEval, VLevel.eval, hMI, hMC, hMR, hFEval, List.map_cons, List.map_nil,
          List.getD_cons_zero, List.getD_cons_succ] using ⟨hEq, hEq.symm ▸ hMem⟩
      · dsimp only [etaDf]
        have hEq : dLam H tyI (fun s => s) =
            dLam H tyI (fun s => dApp H ctorVal (dEval H M' (fun i => us.getD i 0) [s]
              (projE (.bvar 0)))) :=
          dLam_congr H fun s hs => by
            rw [hProjEval _ [s] (.bvar 0) (by simpa [dEval] using hs)]
            have hs' := hs; rw [hEffI] at hs'; obtain ⟨x, hx, rfl⟩ := H.mem_image.mp hs'
            simp only [dEval, List.getD_cons_zero, tag0, H.snd_pair]; exact (hCtorApp x hx).symm
        simpa only [dEval, hMI, hMC] using ⟨hEq, dLam_mem_dPi H fun _ hs => hs⟩
      · dsimp only [projDf]
        have hEq :
            dLam H Fv (fun x => dEval H M' (fun i => us.getD i 0) [x]
              (projE (.app (.const C []) (.bvar 0)))) =
            dLam H Fv (fun x => x) :=
          dLam_congr H fun x hx => by
            have hCx : H.mem (dEval H M' (fun i => us.getD i 0) [x] (.app (.const C []) (.bvar 0)))
                (effCar H tyI) := by
              simp only [dEval, hMC, List.getD_cons_zero, hCtorApp x hx, hEffI]
              exact H.mem_image.mpr ⟨x, hx, rfl⟩
            rw [hProjEval _ [x] (.app (.const C []) (.bvar 0)) hCx]
            simp only [dEval, hMC, List.getD_cons_zero, hCtorApp x hx, tag0, H.snd_pair]
        simpa only [dEval, hFEval] using ⟨hEq, hEq.symm ▸ dLam_mem_dPi H fun _ hx => hx⟩
  · -- `DOneCtorProjSem H M' (oc ∨ DeclOneCtorField (.induct decl))` — 0 `sorry`!
    intro I0 np ni nf nrecs curIdx hoc us1 recUs1 recUs2 ps1 ps2 idxs1 idxs2
      mot1 mot2 min1 min2 eVal projTy1 projTy2 hp1 hi1 hp2 hi2 hm1 hm2 he hpt p1 p2 hmp1 hmp2
    rcases hoc with hocOld | hocNew
    · have hOld1c : DOneCtorProjSem H M' oc :=
        dOneCtorProjSem_mono_M H h1c (fun {I1 _ _ _ _ _} hoc0 =>
          let ⟨h1, h2⟩ := h1cOld hoc0
          ⟨fun us0 => hag I1 us0
             (Option.isNone_eq_false_iff.mpr (Option.isSome_iff_ne_none.mpr h1)),
           fun us0 => hag I1.mkRec us0
             (Option.isNone_eq_false_iff.mpr (Option.isSome_iff_ne_none.mpr h2))⟩)
      exact hOld1c hocOld hp1 hi1 hp2 hi2 hm1 hm2 he hpt hmp1 hmp2
    · obtain ⟨it0, c0, hts0, hcs0, rfl, rfl, rfl, rfl, rfl, hlt0, _, _⟩ := hocNew
      simp only [decl, List.cons.injEq, and_true] at hts0; subst hts0
      simp only [List.cons.injEq, and_true] at hcs0; subst hcs0
      have hc0 : curIdx = 0 := by simp at hlt0; omega
      subst hc0
      have hp1n : ps1 = [] := List.eq_nil_of_length_eq_zero hp1
      have hp2n : ps2 = [] := List.eq_nil_of_length_eq_zero hp2
      have hi1n : idxs1 = [] := List.eq_nil_of_length_eq_zero hi1
      have hi2n : idxs2 = [] := List.eq_nil_of_length_eq_zero hi2
      subst hp1n; subst hp2n; subst hi1n; subst hi2n
      dsimp only [p1, p2] at hmp1 hmp2 ⊢
      simp only [List.append_nil, dFoldApps_nil, hMI] at he
      rw [hEffI] at he; obtain ⟨x, _, hxEq⟩ := H.mem_image.mp he
      have hsnd : H.snd eVal = x := by rw [← hxEq]; exact H.snd_pair _ _
      have hdAppLam : ∀ (S : H.Val) (b : H.Val → H.Val) (a : H.Val),
          dApp H (dLam H S b) a ≠ H.empty → dApp H (dLam H S b) a = b a := by
        intro S b a hne; unfold dLam at hne ⊢
        by_cases hall : ∀ z, H.mem z (effCar H S) → b z = H.empty
        · rw [ite_eq_left hall] at hne; simp only [dApp] at hne
          exact False.elim (hne rfl)
        · rw [ite_eq_right hall] at hne ⊢; unfold dApp at hne ⊢
          by_cases hrf : H.rawLam (effCar H S) b = H.empty
          · rw [ite_eq_left hrf] at hne; exact False.elim (hne rfl)
          · rw [ite_eq_right hrf] at hne ⊢
            by_cases haS : H.mem a (effCar H S)
            · exact H.rawApp_rawLam haS
            · exfalso; apply hne; apply H.ext; intro w
              simp only [H.mem_rawApp, H.mem_rawLam, H.not_mem_empty, iff_false]
              rintro ⟨z, hzS, _, _, hpair⟩; exact haS ((H.pair_inj hpair).1 ▸ hzS)
      have hEvalOne : ∀ (recUs : List Nat) (mot min : H.Val) (pTy : H.Val),
          IsDProjMinor H 1
            (decl.recFieldsOf
              { name := C, fields := [F], fieldSorts := [.succ .zero], indices := [] }).length
            0 min →
          ¬ effIsProp H pTy →
          H.mem (dFoldApps H (M' I.mkRec recUs) ([mot, min] ++ [eVal])) (effCar H pTy) →
          dFoldApps H (M' I.mkRec recUs) ([mot, min] ++ [eVal]) = x := by
        intro recUs mot min pTy hm hnp hmem
        have hne0 : dFoldApps H (M' I.mkRec recUs) ([mot, min] ++ [eVal]) ≠ H.empty := fun h0 =>
          not_mem_empty_effCar H hnp (h0 ▸ hmem)
        obtain ⟨M0, v0, ρ0, ft, ih, hft, hih, rfl⟩ := hm
        cases ft with | nil => cases hft | cons ft0 rft =>
        have hrft : rft = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj hft)
        have hihn : ih = [] := List.eq_nil_of_length_eq_zero (by simpa [hRecF] using hih)
        subst hrft; subst hihn
        simp only [List.cons_append, List.nil_append, dFoldApps_cons, dFoldApps_nil, hMR,
          VExpr.lams, List.foldr_cons, List.foldr_nil, dEval] at hne0 ⊢
        have hAppNe : ∀ f a, dApp H f a ≠ H.empty → f ≠ H.empty := fun f a h hf => by
          rw [hf] at h; simp [dApp] at h
        have h1ne := hAppNe _ _ hne0
        have h2ne := hAppNe _ _ h1ne
        dsimp only [recVal] at hne0 h1ne h2ne ⊢
        have hr1 := hdAppLam _ _ _ h2ne; rw [hr1] at hne0 h1ne ⊢
        have hr2 := hdAppLam _ _ _ h1ne; rw [hr2] at hne0 ⊢
        have hr3 := hdAppLam _ _ _ hne0; rw [hr3] at hne0 ⊢
        have hr4 := hdAppLam _ _ _ hne0; rw [hr4, hsnd]; rfl
      rcases hpt with rfl | ⟨hnp1, hnp2⟩
      · by_cases hP : effIsProp H projTy1
        · rw [(effCar_of_effIsProp H hP).1, H.mem_singleton] at hmp1 hmp2
          exact hmp1.trans hmp2.symm
        · have h1 := hEvalOne recUs1 mot1 min1 projTy1 hm1 hP (by simpa using hmp1)
          have h2 := hEvalOne recUs2 mot2 min2 projTy1 hm2 hP (by simpa using hmp2)
          simpa using h1.trans h2.symm
      · have h1 := hEvalOne recUs1 mot1 min1 projTy1 hm1 hnp1 (by simpa using hmp1)
        have h2 := hEvalOne recUs2 mot2 min2 projTy2 hm2 hnp2 (by simpa using hmp2)
        simpa using h1.trans h2.symm

/-! ## 3. Direct Corollaries (`False`, `Eq.{u}`, `String`, `ByteArray`) -/

/-- Direct `DEnvModel` extension for `vFalseDecl`. -/
theorem dEnvModel_addFalse_dp {bud : VBudget} {env : Spec.VEnv} {M : VName → List Nat → H.Val}
    {okInd : List Nat → Prop} {InBoundInd : Nat → Prop}
    (huses : EnvUsesOnlyDeclared env) (hM : DEnvModel H bud env M) (hwf : vFalseDecl.WF env) :
    ∃ M', DEnvModel H (addInductBudget (InBound := InBoundInd) bud vFalseDecl okInd)
      (vFalseDecl.addInduct env) M' ∧
      (∀ c us, c ∉ vFalseDecl.allDeclaredNames → M' c us = M c us) :=
  dEnvModel_addInduct_propEmpty H huses hM hwf rfl rfl rfl

/-- Direct `DEnvModel` extension for `vEqDecl` (`Eq.{u}`, `Eq.refl`, `Eq.rec`, iota + K!). -/
theorem dEnvModel_addEq_dp {bud : VBudget} {env : Spec.VEnv} {M : VName → List Nat → H.Val}
    {okInd : List Nat → Prop} {InBoundInd : Nat → Prop}
    (hIB : ∀ k, InBoundInd k → InBound k)
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : DEnvModel H bud env M)
    (hwfb : InductWFB InBoundInd bud env vEqDecl okInd) :
    ∃ M', DEnvModel H (addInductBudget (InBound := InBoundInd) bud vEqDecl okInd)
      (vEqDecl.addInduct env) M' ∧
      (∀ c us, c ∉ vEqDecl.allDeclaredNames → M' c us = M c us) :=
  dEnvModel_addInduct_propK H hIB hcl huses hM hwfb rfl rfl rfl rfl rfl rfl

/-- Direct `DEnvModel` + `DOneCtorProjSem` extension for `bs_kissat`'s `vStringDeclKw`! -/
theorem dEnvModel_addStringKw_dp {bud : VBudget} {env : Spec.VEnv} {M : VName → List Nat → H.Val}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {okInd : List Nat → Prop} {InBoundInd : Nat → Prop}
    (huses : EnvUsesOnlyDeclared env) (hM : DEnvModel H bud env M)
    (h1c : DOneCtorProjSem H M oc)
    (h1cOld : ∀ {I0 np ni nf nrecs curIdx}, oc I0 np ni nf nrecs curIdx →
      env.constants I0 ≠ none ∧ env.constants I0.mkRec ≠ none)
    (hNat : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hokNat : bud.okConst vNameNat [])
    (hfS : env.constants vNameString = none)
    (hfSMk : env.constants (VName.mkStr2 "String" "mk") = none)
    (hfSRec : env.constants vNameString.mkRec = none) :
    ∃ M', DEnvModel H (addInductBudget (InBound := InBoundInd) bud vStringDeclKw okInd)
      (vStringDeclKw.addInduct env) M' ∧
      DOneCtorProjSem H M' (fun I0 np ni nf nrecs curIdx =>
        oc I0 np ni nf nrecs curIdx ∨
          DeclOneCtorField (.induct vStringDeclKw) I0 np ni nf nrecs curIdx) ∧
      (∀ nm us, (env.constants nm).isNone = false → M' nm us = M nm us) :=
  dEnvModel_addInduct_nonRec1FieldType H (F := .const vNameNat []) huses hM h1c h1cOld
    (by simp [VExpr.hasConst, hNat])
    ⟨fun _ h => False.elim (List.not_mem_nil h), trivial⟩
    (by
      have hm := hM.consts_ok vNameNat _ [] hNat rfl hokNat
      simpa [dEval, VLevel.eval, dSort_pos H H.inBound_one] using hm)
    hfS hfSMk hfSRec
    (VName.mkStr1_ne_mkStr2 "String" "String" "mk")
    (VName.mkStr1_ne_mkStr2 "String" "String" "rec")
    (VName.mkStr2_ne_of_snd_ne (by decide))

/-- Direct `DEnvModel` + `DOneCtorProjSem` extension for `bs_kissat`'s `vByteArrayDeclKw`! -/
theorem dEnvModel_addByteArrayKw_dp {bud : VBudget} {env : Spec.VEnv}
    {M : VName → List Nat → H.Val} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {okInd : List Nat → Prop} {InBoundInd : Nat → Prop}
    (huses : EnvUsesOnlyDeclared env) (hM : DEnvModel H bud env M)
    (h1c : DOneCtorProjSem H M oc)
    (h1cOld : ∀ {I0 np ni nf nrecs curIdx}, oc I0 np ni nf nrecs curIdx →
      env.constants I0 ≠ none ∧ env.constants I0.mkRec ≠ none)
    (hNat : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hokNat : bud.okConst vNameNat [])
    (hfB : env.constants (VName.mkStr1 "ByteArray") = none)
    (hfBMk : env.constants (VName.mkStr2 "ByteArray" "mk") = none)
    (hfBRec : env.constants (VName.mkStr1 "ByteArray").mkRec = none) :
    ∃ M', DEnvModel H (addInductBudget (InBound := InBoundInd) bud vByteArrayDeclKw okInd)
      (vByteArrayDeclKw.addInduct env) M' ∧
      DOneCtorProjSem H M' (fun I0 np ni nf nrecs curIdx =>
        oc I0 np ni nf nrecs curIdx ∨
          DeclOneCtorField (.induct vByteArrayDeclKw) I0 np ni nf nrecs curIdx) ∧
      (∀ nm us, (env.constants nm).isNone = false → M' nm us = M nm us) :=
  dEnvModel_addInduct_nonRec1FieldType H (F := .const vNameNat []) huses hM h1c h1cOld
    (by simp [VExpr.hasConst, hNat])
    ⟨fun _ h => False.elim (List.not_mem_nil h), trivial⟩
    (by
      have hm := hM.consts_ok vNameNat _ [] hNat rfl hokNat
      simpa [dEval, VLevel.eval, dSort_pos H H.inBound_one] using hm)
    hfB hfBMk hfBRec
    (VName.mkStr1_ne_mkStr2 "ByteArray" "ByteArray" "mk")
    (VName.mkStr1_ne_mkStr2 "ByteArray" "ByteArray" "rec")
    (VName.mkStr2_ne_of_snd_ne (by decide))

end

end DepthIndSec

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 dEnvModel_addInduct_propK
#assert_std3 dEnvModel_addInduct_nonRec1FieldType
#assert_std3 dEnvModel_addFalse_dp
#assert_std3 dEnvModel_addEq_dp
#assert_std3 dEnvModel_addStringKw_dp
#assert_std3 dEnvModel_addByteArrayKw_dp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepthInd
