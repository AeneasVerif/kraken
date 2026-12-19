/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Pure CIC WHNF/Recursor Helpers & Shared ι-Reduction Core
(`SingleFile/UnivMetaWhnfRecHelpers`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) pure CIC auxiliary library supporting
`UnivMetaWhnfRec`:

1. **Closed-0 Lifting & `VExpr.apps` Congruence (`isDefEqCastB_lift_closed0`,
   `isDefEqCastB_apps_congr_{fn,arg,args}`, `teleTyped_iff_getElem`)**;
2. **Multi-Step β-Reduction & Telescope Substitution (`isDefEqCastB_beta_lams_of_lamInv_piDom`,
   `vExpr_instList_liftN_skip`, `indLvlsInRec_map_inst`,
   `mkStructProjs_{length,instL,instList}`)**:
3. **`WFStd3CastB` Origin & K/η Uniqueness (`wfStd3CastB_quot_inBound`,
   `mkIotaDefEq_mem_iotaDefEqs`, `kDefEq_forces_decl0_k`, `structEtaDefEq_forces_decl0_eta`)**;
4. **Shared Pure CIC ι-Reduction Core (`induct_iota_core`)**: reduces any saturated
   `I_d.rec.{recUs'} (ps ++ ms ++ mns ++ idxs ++ [maj])` against `maj ≡ c.{majUs'} majArgVs`
   directly via `IsDefEqCastB.extra` + `isDefEqCastB_beta_lams_of_lamInv_piDom` (**0**
   `BetaOneSoundCastB`!), powering both `proj_red_sound_of_wf` and `induct_iota_sound_of_wf`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecHelpers

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaWhnfRecHelpers leaked arch imports: {arch.toList}"

private theorem ctxLift_append_nil_mh (Γ : List VExpr) : CtxLift 0 Γ.length [] Γ := by
  simpa using (CtxLift.zero (Δ := Γ) (Γ := []) rfl)

private theorem vLevel_inst_nil_of_wf0_mh : ∀ {u : VLevel}, u.WF 0 → u.inst [] = u
  | .zero, _ => rfl
  | .succ u, hw => congrArg VLevel.succ (vLevel_inst_nil_of_wf0_mh hw)
  | .max u w, hw => by
    simp only [VLevel.inst, vLevel_inst_nil_of_wf0_mh hw.1, vLevel_inst_nil_of_wf0_mh hw.2]
  | .imax u w, hw => by
    simp only [VLevel.inst, vLevel_inst_nil_of_wf0_mh hw.1, vLevel_inst_nil_of_wf0_mh hw.2]
  | .param i, hw => False.elim (Nat.not_lt_zero i hw)

private theorem vExpr_instL_nil_of_levelWF0_mh :
    ∀ {e : VExpr}, e.LevelWF 0 → e.instL [] = e
  | .bvar _, _ => rfl
  | .sort u, hw => congrArg VExpr.sort (vLevel_inst_nil_of_wf0_mh hw)
  | .const _ ls, hw => by
    simp only [VExpr.instL]; congr 1
    induction ls with
    | nil => rfl
    | cons l rs ih =>
      simp only [List.map_cons, vLevel_inst_nil_of_wf0_mh (hw l List.mem_cons_self)]
      exact congrArg (l :: ·) (ih fun x hx => hw x (List.mem_cons_of_mem _ hx))
  | .app _ _, hw => by
    simp [VExpr.instL, vExpr_instL_nil_of_levelWF0_mh hw.1, vExpr_instL_nil_of_levelWF0_mh hw.2]
  | .lam _ _, hw => by
    simp [VExpr.instL, vExpr_instL_nil_of_levelWF0_mh hw.1, vExpr_instL_nil_of_levelWF0_mh hw.2]
  | .forallE _ _, hw => by
    simp [VExpr.instL, vExpr_instL_nil_of_levelWF0_mh hw.1, vExpr_instL_nil_of_levelWF0_mh hw.2]

private theorem vExpr_inst_liftN_comm_ge_mh (e a : VExpr) :
    ∀ (m c k : Nat), c ≤ k → (e.liftN m c).inst a (k + m) = (e.inst a k).liftN m c := by
  induction e with
  | bvar i =>
    intro m c k hck; simp only [VExpr.liftN]
    by_cases hci : c ≤ i
    · rw [ite_eq_left hci]; simp only [VExpr.inst]
      by_cases hik : i < k
      · have h1 : i + m < k + m := by omega
        rw [ite_eq_left h1, ite_eq_left hik]; simp [VExpr.liftN, hci]
      · by_cases heq : i = k
        · subst heq
          have h1 : ¬ (i + m < i + m) := by omega
          rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_right hik, ite_eq_left rfl]
          have hll := VExpr.liftN_liftN_add a i m 0 c (Nat.zero_le c) (by omega)
          simpa [Nat.add_comm] using hll.symm
        · have h1 : ¬ (i + m < k + m) := by omega
          have h2 : ¬ (i + m = k + m) := by omega
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hik, ite_eq_right heq]
          simp only [VExpr.liftN, show c ≤ i - 1 by omega, ↓reduceIte]; congr 1; omega
    · rw [ite_eq_right hci]; simp only [VExpr.inst]
      have h1 : i < k + m := by omega
      have h2 : i < k := by omega
      rw [ite_eq_left h1, ite_eq_left h2]; simp [VExpr.liftN, hci]
  | sort _ | const _ _ => intro _ _ _ _; rfl
  | app _ _ ihf iha =>
    intro m c k hck; simp [VExpr.liftN, VExpr.inst, ihf m c k hck, iha m c k hck]
  | lam _ _ ihA ihb =>
    intro m c k hck; simp only [VExpr.liftN, VExpr.inst, ihA m c k hck]
    congr 1; simpa [Nat.add_assoc, Nat.add_comm 1] using ihb m (c + 1) (k + 1) (by omega)
  | forallE _ _ ihA ihb =>
    intro m c k hck; simp only [VExpr.liftN, VExpr.inst, ihA m c k hck]
    congr 1; simpa [Nat.add_assoc, Nat.add_comm 1] using ihb m (c + 1) (k + 1) (by omega)

private theorem vExpr_inst_instList_mh :
    ∀ (vals : List VExpr) (e e0 : VExpr) (k : Nat),
      (e.instList vals).inst e0 k =
        (e.inst e0 (k + vals.length)).instList (vals.map (·.inst e0 k))
  | [], _, _, _ => by simp [VExpr.instList]
  | a :: rs, e, e0, k => by
    simp only [VExpr.instList, List.map_cons, List.length_cons]
    rw [vExpr_inst_instList_mh rs (e.inst a rs.length) e0 k]
    have h := VExpr.inst_inst e a e0 rs.length (k + rs.length) (by omega)
    have hsub : k + rs.length - rs.length = k := by omega
    rw [hsub] at h; rw [h]; simp [List.length_map, Nat.add_assoc]

private theorem vExpr_inst_instList_closed_mh {vals : List VExpr} {e e0 : VExpr} {k : Nat}
    (hcl : e.ClosedN vals.length) :
    (e.instList vals).inst e0 k = e.instList (vals.map (·.inst e0 k)) := by
  rw [vExpr_inst_instList_mh, VExpr.inst_closed (VExpr.closedN_mono (by omega) hcl)]

private theorem mkStructProjs_inst_mh (itName : VName) (fields : List VExpr)
    (fieldSorts : List VLevel) (lvls : List VLevel) {np : Nat}
    (hclF : ∀ (i : Nat) (hi : i < fields.length), (fields[i]'hi).ClosedN (np + i)) :
    ∀ (n : Nat), n ≤ fields.length →
    ∀ (params : List VExpr) (s e0 : VExpr) (k : Nat),
      params.length = np →
      (mkStructProjs itName fields fieldSorts params lvls s n).map (·.inst e0 k) =
        mkStructProjs itName fields fieldSorts (params.map (·.inst e0 k)) lvls (s.inst e0 k) n
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, hle, params, s, e0, k, hplen => by
    have hlenM : ∀ ps s' m, (mkStructProjs itName fields fieldSorts ps lvls s' m).length = m := by
      intro ps s' m; induction m with | zero => rfl | succ m ih => simp [mkStructProjs, ih]
    simp only [mkStructProjs, List.map_append, List.map_cons, List.map_nil]
    rw [mkStructProjs_inst_mh itName fields fieldSorts lvls hclF n (by omega) params s e0 k hplen]
    congr 1; congr 1
    rw [VExpr.inst_apps, VExpr.inst, List.map_append, List.map_cons, List.map_cons,
      List.map_cons, List.map_nil]
    congr 1; congr 1; congr 1
    · simp only [VExpr.inst, VExpr.inst_apps]
      have hfn : (fields.getD n (.sort .zero)).ClosedN (np + n) := by
        have hlt : n < fields.length := by omega
        simpa [List.getD, List.getElem?_eq_getElem hlt] using hclF n hlt
      have hclL : ((fields.getD n (.sort .zero)).instL lvls).ClosedN
          ((params.map (fun p => p.liftN 1 0) ++
            mkStructProjs itName fields fieldSorts (params.map (fun p => p.liftN 1 0)) lvls
              (.bvar 0) n).length) := by
        rw [List.length_append, List.length_map, hplen, hlenM]; exact VExpr.closedN_instL hfn
      rw [vExpr_inst_instList_closed_mh hclL, List.map_append]
      have hlift1 : (params.map (fun p => p.liftN 1 0)).map (·.inst e0 (k + 1)) =
          (params.map (·.inst e0 k)).map (fun p => p.liftN 1 0) := by
        rw [List.map_map, List.map_map]
        exact List.map_congr_left fun p _ => by
          simpa [Nat.add_comm] using vExpr_inst_liftN_comm_ge_mh p e0 1 0 k (Nat.zero_le k)
      have hprev := mkStructProjs_inst_mh itName fields fieldSorts lvls hclF n (by omega)
        (params.map (fun p => p.liftN 1 0)) (.bvar 0) e0 (k + 1) (by simp [hplen])
      rw [hlift1] at hprev; simp only [VExpr.inst, show 0 < k + 1 by omega, ↓reduceIte] at hprev
      rw [hlift1, hprev]
    · congr 1; rw [vExpr_lams_inst]
      have hbody : (VExpr.bvar (fields.length - 1 - n)).inst e0
          (k + (fields.mapIdx fun j fk =>
            (fk.instL lvls).instList
              (params.map (fun p => p.liftN j 0) ++ VExpr.bvars j 0)).length) =
          .bvar (fields.length - 1 - n) := by
        simp only [List.length_mapIdx, VExpr.inst]; rw [ite_eq_left (by omega)]
      rw [hbody]; congr 1
      apply List.ext_getElem (by simp)
      intro j hj1 hj2; simp only [List.length_mapIdx] at hj1 hj2; simp only [List.getElem_mapIdx]
      have hclJ : ((fields[j]'hj1).instL lvls).ClosedN
          ((params.map (fun p => p.liftN j 0) ++ VExpr.bvars j 0).length) := by
        rw [List.length_append, List.length_map, hplen, VExpr.bvars_length]
        exact VExpr.closedN_instL (hclF j hj1)
      rw [vExpr_inst_instList_closed_mh hclJ, List.map_append]
      have hliftJ : (params.map (fun p => p.liftN j 0)).map (·.inst e0 (k + j)) =
          (params.map (·.inst e0 k)).map (fun p => p.liftN j 0) := by
        rw [List.map_map, List.map_map]
        exact List.map_congr_left fun p _ => vExpr_inst_liftN_comm_ge_mh p e0 j 0 k (Nat.zero_le k)
      have hbvsJ : (VExpr.bvars j 0).map (·.inst e0 (k + j)) = VExpr.bvars j 0 := by
        have go : ∀ m off, off + m ≤ j →
            (VExpr.bvars m off).map (·.inst e0 (k + j)) = VExpr.bvars m off := by
          intro m off hleM; induction m generalizing off with
          | zero => rfl
          | succ m ih =>
            simp only [VExpr.bvars, List.map_cons, VExpr.inst, show off + m < k + j by omega,
              ↓reduceIte]
            exact congrArg _ (ih off (by omega))
        exact go j 0 (by omega)
      rw [hliftJ, hbvsJ]

private theorem addInduct_lookup_notMem_mh {env0 : Spec.VEnv} {decl : VInductDecl} {nm : VName}
    (hnotMem : nm ∉ decl.allDeclaredNames) :
    (decl.addInduct env0).constants nm = env0.constants nm := by
  have hAddInd : ∀ (acc : Spec.VEnv) (ts : List VInductType), (∀ it ∈ ts, it.name ≠ nm) →
      (ts.foldl (fun a it => a.addConstRaw it.name ⟨decl.uvars, decl.indTypeExpr it⟩)
        acc).constants nm = acc.constants nm := by
    intro acc ts; induction ts generalizing acc with
    | nil => intro _; rfl
    | cons it _ ih =>
      intro h; rw [List.foldl_cons, ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      simp [Spec.VEnv.addConstRaw, Ne.symm (h it List.mem_cons_self)]
  have hAddCtors : ∀ (acc : Spec.VEnv) (ts : List VInductType),
      (∀ it ∈ ts, ∀ c ∈ it.ctors, c.name ≠ nm) →
      (ts.foldl (fun a it => it.ctors.foldl (fun a' c =>
        a'.addConstRaw c.name ⟨decl.uvars, decl.ctorTypeExpr it c⟩) a) acc).constants nm =
        acc.constants nm := by
    intro acc ts; induction ts generalizing acc with
    | nil => intro _; rfl
    | cons it _ ih =>
      intro h; rw [List.foldl_cons, ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      have goC : ∀ (a0 : Spec.VEnv) (cs : List VInductCtor), (∀ c ∈ cs, c.name ≠ nm) →
          (cs.foldl (fun a' c => a'.addConstRaw c.name ⟨decl.uvars, decl.ctorTypeExpr it c⟩)
            a0).constants nm = a0.constants nm := by
        intro a0 cs; induction cs generalizing a0 with
        | nil => intro _; rfl
        | cons c _ ihc =>
          intro hc; rw [List.foldl_cons, ihc _ (fun x hx => hc x (List.mem_cons_of_mem _ hx))]
          simp [Spec.VEnv.addConstRaw, Ne.symm (hc c List.mem_cons_self)]
      exact goC acc it.ctors (h it List.mem_cons_self)
  have hAddRecs : ∀ (d0 : Nat) (acc : Spec.VEnv) (ts : List VInductType),
      (∀ it ∈ ts, it.name.mkRec ≠ nm) →
      (VInductDecl.addRecs.go decl d0 acc ts).constants nm = acc.constants nm := by
    intro d0 acc ts; induction ts generalizing d0 acc with
    | nil => intro _; rfl
    | cons it _ ih =>
      intro h; simp only [VInductDecl.addRecs.go]
      rw [ih _ _ (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      simp [Spec.VEnv.addConstRaw, Ne.symm (h it List.mem_cons_self)]
  simp only [VInductDecl.addInduct, Spec.VEnv.addDefEqList, VInductDecl.addRecs,
    VInductDecl.addCtors, VInductDecl.addIndTypes]
  rw [hAddRecs, hAddCtors, hAddInd]
  · intro it hit heq; exact hnotMem (by
      simp only [VInductDecl.allDeclaredNames, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl ⟨it, hit, heq⟩))
  · intro it hit c hc heq; exact hnotMem (by
      simp only [VInductDecl.allDeclaredNames, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inl (Or.inr ⟨it, hit, c, hc, heq⟩))
  · intro it hit heq; exact hnotMem (by
      simp only [VInductDecl.allDeclaredNames, List.mem_append, List.mem_map]
      exact Or.inr ⟨it, hit, heq⟩)

private theorem addInductBudget_notMem_mh {InBound : Nat → Prop} {bud : VBudget}
    {decl : VInductDecl} {okInd : List Nat → Prop} {c : VName} {us : List Nat}
    (hnotMem : c ∉ decl.allDeclaredNames) :
    (addInductBudget (InBound := InBound) bud decl okInd).okConst c us ↔ bud.okConst c us := by
  have h1 : (decl.indNames.contains c ||
      (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c) = false := by
    simp only [Bool.or_eq_false_iff]; refine ⟨?_, ?_⟩
    · cases h : decl.indNames.contains c with
      | false => rfl
      | true => exact False.elim (hnotMem (by
          simp only [VInductDecl.allDeclaredNames, List.mem_append]
          exact Or.inl (Or.inl (List.elem_iff.mp h))))
    · cases h : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c with
      | false => rfl
      | true => exact False.elim (hnotMem (by
          simp only [VInductDecl.allDeclaredNames, List.mem_append]
          exact Or.inl (Or.inr (List.elem_iff.mp h))))
  have h2 : (decl.types.map fun it => it.name.mkRec).contains c = false := by
    cases h : (decl.types.map fun it => it.name.mkRec).contains c with
    | false => rfl
    | true => exact False.elim (hnotMem (by
        simp only [VInductDecl.allDeclaredNames, List.mem_append]
        exact Or.inr (List.elem_iff.mp h)))
  dsimp only [addInductBudget]; rw [h1, h2]; simp

private theorem vExpr_foralls_inj_mh {ds1 ds2 : List VExpr} {b1 b2 : VExpr}
    (hb1 : ∀ A B, b1 ≠ .forallE A B) (hb2 : ∀ A B, b2 ≠ .forallE A B)
    (heq : VExpr.foralls ds1 b1 = VExpr.foralls ds2 b2) :
    ds1 = ds2 ∧ b1 = b2 := by
  induction ds1 generalizing ds2 with
  | nil =>
    cases ds2 with
    | nil => exact ⟨rfl, heq⟩
    | cons d2 rs2 => exact False.elim (hb1 d2 (VExpr.foralls rs2 b2) heq)
  | cons d1 rs1 ih =>
    cases ds2 with
    | nil => exact False.elim (hb2 d1 (VExpr.foralls rs1 b1) heq.symm)
    | cons d2 rs2 =>
      simp only [VExpr.foralls, List.foldr_cons] at heq; injection heq with hd htl
      obtain ⟨h1, h2⟩ := ih htl; exact ⟨by rw [hd, h1], h2⟩

private theorem vExpr_lams_inj_mh {ds1 ds2 : List VExpr} {b1 b2 : VExpr}
    (hb1 : ∀ A B, b1 ≠ .lam A B) (hb2 : ∀ A B, b2 ≠ .lam A B)
    (heq : VExpr.lams ds1 b1 = VExpr.lams ds2 b2) :
    ds1 = ds2 ∧ b1 = b2 := by
  induction ds1 generalizing ds2 with
  | nil =>
    cases ds2 with
    | nil => exact ⟨rfl, heq⟩
    | cons d2 rs2 => exact False.elim (hb1 d2 (VExpr.lams rs2 b2) heq)
  | cons d1 rs1 ih =>
    cases ds2 with
    | nil => exact False.elim (hb2 d1 (VExpr.lams rs1 b1) heq.symm)
    | cons d2 rs2 =>
      simp only [VExpr.lams, List.foldr_cons] at heq; injection heq with hd htl
      obtain ⟨h1, h2⟩ := ih htl; exact ⟨by rw [hd, h1], h2⟩

private theorem vExpr_apps_ne_forallE_mh (f : VExpr) (as : List VExpr)
    (hf : ∀ A B, f ≠ .forallE A B) : ∀ A B, VExpr.apps f as ≠ .forallE A B := by
  induction as generalizing f with
  | nil => exact hf
  | cons a rs ih => exact ih (.app f a) (fun _ _ h => by cases h)

private theorem vExpr_apps_ne_lam_mh (f : VExpr) (as : List VExpr)
    (hf : ∀ A B, f ≠ .lam A B) : ∀ A B, VExpr.apps f as ≠ .lam A B := by
  induction as generalizing f with
  | nil => exact hf
  | cons a rs ih => exact ih (.app f a) (fun _ _ h => by cases h)

private theorem vExpr_apps_getAppArgs_mh (f : VExpr) (as : List VExpr)
    (hf : ∀ x y, f ≠ .app x y) :
    (VExpr.apps f as).getAppFn = f ∧ (VExpr.apps f as).getAppArgs = as := by
  have goFn : ∀ (g : VExpr) (xs : List VExpr), (VExpr.apps g xs).getAppFn = g.getAppFn := by
    intro g xs; induction xs generalizing g with
    | nil => rfl | cons a rs ih => exact (ih (.app g a)).trans rfl
  have goArgs : ∀ (g : VExpr) (xs acc : List VExpr),
      (VExpr.apps g xs).getAppArgsAcc acc = g.getAppArgsAcc (xs ++ acc) := by
    intro g xs; induction xs generalizing g with
    | nil => intro acc; rfl
    | cons a rs ih => intro acc; exact ih (.app g a) acc
  have h1 := goFn f as
  have h2 := goArgs f as []
  simp only [List.append_nil] at h2
  cases f with
  | app x y => exact False.elim (hf x y rfl)
  | bvar _ | sort _ | const _ _ | lam _ _ | forallE _ _ =>
    exact ⟨h1, by simpa [VExpr.getAppArgs, VExpr.getAppArgsAcc] using h2⟩

private theorem recTypeExpr_single_match_mh {decl' decl0 : VInductDecl}
    {it' : VInductType} {c' : VInductCtor} {d0 : Nat} {hd0 : d0 < decl0.types.length}
    (hts' : decl'.types = [it']) (hcs' : it'.ctors = [c'])
    (hP'eq : decl'.numParams = decl0.numParams)
    (hIdxLenEq : it'.indices.length = (decl0.types[d0]'hd0).indices.length)
    (hRecTyEq : decl'.recTypeExpr 0 it' = decl0.recTypeExpr d0 (decl0.types[d0]'hd0)) :
    decl0.types = [decl0.types[d0]'hd0] ∧
      ∃ c0, (decl0.types[d0]'hd0).ctors = [c0] ∧
        decl'.minorBase 0 c' = decl0.minorBase 0 c0 := by
  obtain ⟨hRecTeleEq, _⟩ := vExpr_foralls_inj_mh
    (vExpr_apps_ne_forallE_mh _ _ (fun _ _ h => by cases h))
    (vExpr_apps_ne_forallE_mh _ _ (fun _ _ h => by cases h)) hRecTyEq
  have hSum : decl0.types.length + decl0.allCtors.length = 2 := by
    have hlenR := congrArg List.length hRecTeleEq
    simp only [VInductDecl.motiveTele, VInductDecl.minorTele, VInductDecl.allCtors,
      VInductDecl.allCtors.go, hts', hcs', List.length_append, List.length_map,
      List.length_mapIdx, List.length_cons, List.length_nil] at hlenR
    change decl0.types.length + decl0.allCtors.length = 2
    have hA : (VInductDecl.allCtors.go 0 decl0.types).length = decl0.allCtors.length := rfl
    rw [hA] at hlenR; unfold VInductDecl.numParams at hP'eq; omega
  have hL : (decl'.params.map decl'.shiftRec ++ decl'.motiveTele ++ decl'.minorTele ++
      it'.indices.mapIdx (fun j idx =>
        (decl'.shiftRec idx).liftN (decl'.types.length + decl'.allCtors.length) j) ++
      [VExpr.apps (.const it'.name decl'.indLvlsInRec)
        (VExpr.bvars decl'.numParams
          (it'.indices.length + decl'.types.length + decl'.allCtors.length) ++
         VExpr.bvars it'.indices.length 0)])[decl0.numParams + 1]? =
      some (decl'.minorBase 0 c') := by
    simp only [List.append_assoc, List.getElem?_append_right
      (show (decl'.params.map decl'.shiftRec).length ≤ decl0.numParams + 1 by
        simp [VInductDecl.numParams] at hP'eq ⊢; omega)]
    rw [show decl0.numParams + 1 - (decl'.params.map decl'.shiftRec).length = 1 by
      simp [VInductDecl.numParams] at hP'eq ⊢; omega]
    simp [VInductDecl.motiveTele, VInductDecl.minorTele, VInductDecl.allCtors,
      VInductDecl.allCtors.go, hts', hcs', VExpr.liftN_zero]
  have hM1 : decl0.types.length = 1 := by
    by_cases hneM : decl0.types.length = 1
    · exact hneM
    · exfalso
      have hSlot := congrArg (fun l => l[decl0.numParams + 1]?) hRecTeleEq
      have hR : (decl0.params.map decl0.shiftRec ++ decl0.motiveTele ++ decl0.minorTele ++
          (decl0.types[d0]'hd0).indices.mapIdx (fun j idx =>
            (decl0.shiftRec idx).liftN (decl0.types.length + decl0.allCtors.length) j) ++
          [VExpr.apps (.const (decl0.types[d0]'hd0).name decl0.indLvlsInRec)
            (VExpr.bvars decl0.numParams
              ((decl0.types[d0]'hd0).indices.length + decl0.types.length + decl0.allCtors.length) ++
             VExpr.bvars (decl0.types[d0]'hd0).indices.length 0)])[decl0.numParams + 1]? =
          some ((decl0.motiveBase (decl0.types[1]'(by omega))).liftN 1 0) := by
        simp only [List.append_assoc, List.getElem?_append_right
          (show (decl0.params.map decl0.shiftRec).length ≤ decl0.numParams + 1 by
            simp [VInductDecl.numParams])]
        rw [show decl0.numParams + 1 - (decl0.params.map decl0.shiftRec).length = 1 by
          simp [VInductDecl.numParams],
          List.getElem?_append_left (by simp [VInductDecl.motiveTele]; omega)]
        simp [VInductDecl.motiveTele,
          List.getElem?_eq_getElem (show 1 < decl0.types.length by omega)]
      rw [hL, hR] at hSlot; injection hSlot with hMEq
      have hMotLift : ∀ (ds : List VExpr) (b : VExpr) (n k : Nat),
          (VExpr.foralls ds b).liftN n k =
            VExpr.foralls (ds.mapIdx fun i d => d.liftN n (k + i)) (b.liftN n (k + ds.length)) := by
        intro ds b n; induction ds with
        | nil => intro k; simp [VExpr.foralls]
        | cons d rs ihd =>
          intro k; rw [List.mapIdx_cons]; simp only [VExpr.foralls, List.foldr_cons, VExpr.liftN,
            Nat.add_zero]
          change (d.liftN n k).forallE ((VExpr.foralls rs b).liftN n (k + 1)) = _
          rw [ihd (k + 1)]; congr 1; congr 1
          · apply List.mapIdx_eq_mapIdx_iff.mpr; intro i _; congr 1; omega
          · simp [Nat.add_assoc, Nat.add_comm 1]
      unfold VInductDecl.minorBase VInductDecl.motiveBase at hMEq
      rw [hMotLift] at hMEq; simp only [VExpr.liftN] at hMEq
      have hF2 : ∀ (xs : List VExpr) (A B : VExpr),
          VExpr.foralls xs (.forallE A B) = VExpr.foralls (xs ++ [A]) B := by
        intro xs A B; rw [VExpr.foralls_append]; rfl
      rw [hF2] at hMEq
      have hRet := (vExpr_foralls_inj_mh
        (vExpr_apps_ne_forallE_mh _ _ (fun _ _ h => by cases h))
        (fun _ _ h => by cases h) hMEq).2
      have hfn := congrArg VExpr.getAppFn hRet
      rw [(vExpr_apps_getAppArgs_mh (.bvar _) _ (fun _ _ h => by cases h)).1] at hfn
      cases hfn
  have hts0 : decl0.types = [decl0.types[d0]'hd0] := by
    have hgo : ∀ (ts : List VInductType) (i : Nat) (hi : i < ts.length),
        ts.length = 1 → ts = [ts[i]'hi] := by
      intro ts i hi h1
      cases ts with
      | nil => cases h1
      | cons x rx =>
        cases rx with
        | cons _ _ => cases h1
        | nil =>
          have hiz : i = 0 := by simp at hi; omega
          subst hiz; rfl
    exact hgo decl0.types d0 hd0 hM1
  have hC1 : (decl0.types[d0]'hd0).ctors.length = 1 := by
    have hall : decl0.allCtors.length = (decl0.types[d0]'hd0).ctors.length := by
      unfold VInductDecl.allCtors
      have h1 : ∀ (ts : List VInductType) (x : VInductType),
          ts = [x] → (VInductDecl.allCtors.go 0 ts).length = x.ctors.length := by
        intro ts x h; rw [h]; simp [VInductDecl.allCtors.go]
      exact h1 decl0.types (decl0.types[d0]'hd0) hts0
    omega
  let it0 : VInductType := decl0.types[d0]'hd0
  have hC1' : it0.ctors.length = 1 := hC1
  cases hcs0 : it0.ctors with
  | nil => rw [hcs0] at hC1'; cases hC1'
  | cons c0 rc0 =>
    cases rc0 with
    | cons _ _ => rw [hcs0] at hC1'; cases hC1'
    | nil =>
      have hSlot := congrArg (fun l => l[decl0.numParams + 1]?) hRecTeleEq
      have hR : (decl0.params.map decl0.shiftRec ++ decl0.motiveTele ++ decl0.minorTele ++
          it0.indices.mapIdx (fun j idx =>
            (decl0.shiftRec idx).liftN (decl0.types.length + decl0.allCtors.length) j) ++
          [VExpr.apps (.const it0.name decl0.indLvlsInRec)
            (VExpr.bvars decl0.numParams
              (it0.indices.length + decl0.types.length + decl0.allCtors.length) ++
             VExpr.bvars it0.indices.length 0)])[decl0.numParams + 1]? =
          some (decl0.minorBase 0 c0) := by
        simp only [List.append_assoc, List.getElem?_append_right
          (show (decl0.params.map decl0.shiftRec).length ≤ decl0.numParams + 1 by
            simp [VInductDecl.numParams])]
        rw [show decl0.numParams + 1 - (decl0.params.map decl0.shiftRec).length = 1 by
          simp [VInductDecl.numParams]]
        have hmt : decl0.motiveTele = [decl0.motiveBase it0] := by
          unfold VInductDecl.motiveTele
          have h1 : ∀ (ts : List VInductType), ts = [it0] →
              ts.mapIdx (fun k it => (decl0.motiveBase it).liftN k 0) = [decl0.motiveBase it0] := by
            intro ts h; rw [h]; simp [VExpr.liftN_zero]
          exact h1 decl0.types hts0
        have hmn : decl0.minorTele = [decl0.minorBase 0 c0] := by
          unfold VInductDecl.minorTele VInductDecl.allCtors
          have h1 : ∀ (ts : List VInductType), ts = [it0] →
              VInductDecl.allCtors.go 0 ts = [(0, c0)] := by
            intro ts h; rw [h]; simp [VInductDecl.allCtors.go, hcs0]
          rw [h1 decl0.types hts0]; simp [VExpr.liftN_zero]
        rw [hmt, hmn]; rfl
      rw [hL, hR] at hSlot; injection hSlot with hMinEq
      exact ⟨hts0, c0, rfl, hMinEq⟩

private theorem getLast?_append_singleton_mh {α : Type} :
    ∀ (xs : List α) (a : α), (xs ++ [a]).getLast? = some a
  | [], _ => rfl
  | _ :: [], _ => rfl
  | _ :: b :: rs, a => getLast?_append_singleton_mh (b :: rs) a

private theorem vExpr_bvars_map_instL_mh (us' : List VLevel) :
    ∀ m off, (VExpr.bvars m off).map (·.instL us') = VExpr.bvars m off
  | 0, _ => rfl
  | m + 1, off => by simp [VExpr.bvars, VExpr.instL, vExpr_bvars_map_instL_mh us' m off]

public section

/-! ## 1. Closed-0 Lifting, `VExpr.apps` Congruence, & Multi-Step β-Reduction -/

theorem isDefEqCastB_lift_closed0 {InBound bud env oc}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (hC1 : e1.ClosedN 0) (hC2 : e2.ClosedN 0) (hCA : A.ClosedN 0)
    (hL1 : e1.LevelWF 0) (hL2 : e2.LevelWF 0) (hLA : A.LevelWF 0)
    (h : IsDefEqCastB InBound bud env oc 0 (fun _ => 0) [] e1 e2 A) :
    IsDefEqCastB InBound bud env oc U v Γ e1 e2 A := by
  have h1 : IsDefEqCastB InBound bud env oc U v ([] : List VExpr)
      (e1.instL []) (e2.instL []) (A.instL []) :=
    isDefEqCastB_instL (ls := []) (hwfL := fun _ hm => nomatch hm) (by simpa using h)
  rw [vExpr_instL_nil_of_levelWF0_mh hL1, vExpr_instL_nil_of_levelWF0_mh hL2,
    vExpr_instL_nil_of_levelWF0_mh hLA] at h1
  have h2 := IsDefEqCastB.liftN hcl hcur (ctxLift_append_nil_mh Γ) h1
  rwa [VExpr.liftN_closed hC1, VExpr.liftN_closed hC2, VExpr.liftN_closed hCA] at h2

theorem vExpr_closedN_trNatLit : ∀ n : Nat, (trNatLit n).ClosedN 0
  | 0 => trivial | n + 1 => ⟨trivial, vExpr_closedN_trNatLit n⟩

theorem vExpr_levelWF_trNatLit : ∀ n : Nat, (trNatLit n).LevelWF 0
  | 0 => fun _ h => nomatch h
  | n + 1 => ⟨(fun _ h => nomatch h), vExpr_levelWF_trNatLit n⟩

theorem vExpr_closedN_vBoolCtor : ∀ b : Bool, (vBoolCtor b).ClosedN 0
  | false | true => trivial

theorem vExpr_levelWF_vBoolCtor : ∀ b : Bool, (vBoolCtor b).LevelWF 0
  | false | true => fun _ h => nomatch h

theorem isDefEqCastB_apps_congr_fn {InBound bud env oc}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} :
    ∀ {args : List VExpr} {f1 f2 Tf T : VExpr},
      IsDefEqCastB InBound bud env oc U v Γ f1 f2 Tf →
      HasTypeCastB InBound bud env oc U v Γ (VExpr.apps f1 args) T →
      IsDefEqCastB InBound bud env oc U v Γ (VExpr.apps f1 args) (VExpr.apps f2 args) T
  | [], _, _, _, _, hf, hT => .defeq_cast hf hT
  | a :: rs, f1, f2, _, T, hf, hT => by
    simp only [VExpr.apps, List.foldl_cons] at hT ⊢
    obtain ⟨T1, hfa⟩ := isDefEqCastB_apps_head_inv hcl happ hcur (f := .app f1 a) (args := rs) hT
    obtain ⟨A, B, hf1, ha⟩ := isDefEqCastB_app_inv hcl happ hcur hfa
    exact isDefEqCastB_apps_congr_fn hcl happ hcur (.appDF (.defeq_cast hf hf1) ha) hT

theorem isDefEqCastB_apps_congr_arg {InBound bud env oc}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr}
    {f a1 a2 Ta T : VExpr} {pre suf : List VExpr}
    (haEq : IsDefEqCastB InBound bud env oc U v Γ a1 a2 Ta)
    (hT : HasTypeCastB InBound bud env oc U v Γ (VExpr.apps f (pre ++ a1 :: suf)) T) :
    IsDefEqCastB InBound bud env oc U v Γ
      (VExpr.apps f (pre ++ a1 :: suf)) (VExpr.apps f (pre ++ a2 :: suf)) T := by
  rw [VExpr.apps_append, VExpr.apps_append]; simp only [VExpr.apps, List.foldl_cons]
  rw [VExpr.apps_append] at hT; simp only [VExpr.apps, List.foldl_cons] at hT
  obtain ⟨T1, hfa⟩ :=
    isDefEqCastB_apps_head_inv hcl happ hcur (f := .app (VExpr.apps f pre) a1) (args := suf) hT
  obtain ⟨A, B, hf, ha1⟩ := isDefEqCastB_app_inv hcl happ hcur hfa
  exact isDefEqCastB_apps_congr_fn hcl happ hcur (.appDF hf (.defeq_cast haEq ha1)) hT

theorem isDefEqCastB_apps_congr_args {InBound bud env oc}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} :
    ∀ {xs ys : List VExpr} {f : VExpr} {suf : List VExpr} {T : VExpr},
      (hlen : xs.length = ys.length) →
      (∀ (i : Nat) (hi : i < xs.length),
        ∃ Ta, IsDefEqCastB InBound bud env oc U v Γ (xs[i]'hi) (ys[i]'(hlen ▸ hi)) Ta) →
      HasTypeCastB InBound bud env oc U v Γ (VExpr.apps f (xs ++ suf)) T →
      IsDefEqCastB InBound bud env oc U v Γ
        (VExpr.apps f (xs ++ suf)) (VExpr.apps f (ys ++ suf)) T
  | [], [], _, _, _, _, _, hT => hT
  | _ :: _, [], _, _, _, hlen, _, _ => nomatch hlen
  | [], _ :: _, _, _, _, hlen, _, _ => nomatch hlen
  | x :: xs, y :: ys, f, suf, T, hlen, hEqs, hT => by
    have hlen' : xs.length = ys.length := by simpa using hlen
    obtain ⟨Ta, hxy⟩ := hEqs 0 (Nat.zero_lt_succ _)
    have hStep1 : IsDefEqCastB InBound bud env oc U v Γ
        (VExpr.apps f ([] ++ x :: (xs ++ suf))) (VExpr.apps f ([] ++ y :: (xs ++ suf))) T :=
      isDefEqCastB_apps_congr_arg hcl happ hcur hxy (by simpa using hT)
    have hT2 : HasTypeCastB InBound bud env oc U v Γ (VExpr.apps (.app f y) (xs ++ suf)) T :=
      .trans (.symm hStep1) hStep1
    have hStep2 := isDefEqCastB_apps_congr_args hcl happ hcur (f := .app f y) hlen'
      (fun i hi => let ⟨Tb, hb⟩ := hEqs (i + 1) (Nat.succ_lt_succ hi); ⟨Tb, hb⟩) hT2
    exact .trans hStep1 hStep2

theorem teleTyped_iff_getElem {InBound bud env oc U v Γ} :
    ∀ {tele args : List VExpr},
      TeleTypedCastB InBound bud env oc U v Γ tele args ↔
      ∃ hlen : args.length = tele.length,
        ∀ (i : Nat) (hi : i < tele.length),
          HasTypeCastB InBound bud env oc U v Γ (args[i]'(hlen ▸ hi))
            ((tele[i]'hi).instList (args.take i))
  | [], [] => ⟨fun _ => ⟨rfl, fun _ hi => nomatch hi⟩, fun _ => .nil⟩
  | _ :: _, [] => ⟨(fun h => nomatch h.length_eq), (fun ⟨h, _⟩ => nomatch h)⟩
  | [], _ :: _ => ⟨(fun h => nomatch h.length_eq), (fun ⟨h, _⟩ => nomatch h)⟩
  | d :: ds, a :: as => by
    constructor
    · intro h; cases h with
      | cons ha hrest =>
        obtain ⟨hlen, hall⟩ := (teleTyped_iff_getElem (tele := ds.mapIdx fun i x => x.inst a i)
          (args := as)).mp hrest
        simp only [List.length_mapIdx] at hlen
        refine ⟨by simp [hlen], fun i hi => ?_⟩
        cases i with
        | zero => simpa [VExpr.instList] using ha
        | succ j =>
          have hj : j < ds.length := Nat.lt_of_succ_lt_succ hi
          have h1 := hall j (by simpa using hj)
          simp only [List.getElem_mapIdx] at h1
          have htk : (as.take j).length = j := by simp [Nat.le_of_lt (hlen ▸ hj)]
          simpa [VExpr.instList, htk] using h1
    · rintro ⟨hlen, hall⟩
      have hlen' : as.length = ds.length := by simpa using hlen
      refine .cons (by simpa [VExpr.instList] using hall 0 (Nat.zero_lt_succ _)) ?_
      refine (teleTyped_iff_getElem (tele := ds.mapIdx fun i x => x.inst a i)
        (args := as)).mpr ⟨by simp [hlen'], fun j hj => ?_⟩
      have hj' : j < ds.length := by simpa using hj
      have h1 := hall (j + 1) (Nat.succ_lt_succ hj')
      have htk : (as.take j).length = j := by simp [Nat.le_of_lt (hlen' ▸ hj')]
      simpa [List.getElem_mapIdx, VExpr.instList, htk] using h1

theorem vTelescopeCastB_of_lams_lamInv {InBound bud env oc v}
    (hLamInv : ∀ {U Γ A b T},
      HasTypeCastB InBound bud env oc U v Γ (.lam A b) T →
      ∃ uA B, InBound (uA.eval v) ∧
        HasTypeCastB InBound bud env oc U v Γ A (.sort uA) ∧
        HasTypeCastB InBound bud env oc U v (A :: Γ) b B) :
    ∀ {U Γ} (ds : List VExpr) {body T : VExpr},
      HasTypeCastB InBound bud env oc U v Γ (VExpr.lams ds body) T →
      VTelescopeCastB InBound bud env oc U v Γ ds ∧
      ∃ B, HasTypeCastB InBound bud env oc U v (ds.reverse ++ Γ) body B
  | _, _, [], _, T, h => ⟨.nil, T, h⟩
  | _, Γ, d :: ds, body, _, h => by
    obtain ⟨uD, B0, hBu, hD, hRest⟩ := hLamInv h
    obtain ⟨hT, B, hB⟩ := vTelescopeCastB_of_lams_lamInv hLamInv ds hRest
    exact ⟨.cons hBu hD hT, B, by simpa [List.reverse_cons, List.append_assoc] using hB⟩

theorem isDefEqCastB_beta_lams_of_lamInv_piDom {InBound bud env oc v}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hLamInv : ∀ {U Γ A b T},
      HasTypeCastB InBound bud env oc U v Γ (.lam A b) T →
      ∃ uA B, InBound (uA.eval v) ∧
        HasTypeCastB InBound bud env oc U v Γ A (.sort uA) ∧
        HasTypeCastB InBound bud env oc U v (A :: Γ) b B)
    (hPiTr : PiDomTransferCastB InBound bud env oc v)
    {U Γ} {ds args : List VExpr} {body A : VExpr}
    (hlen : args.length = ds.length)
    (hT : HasTypeCastB InBound bud env oc U v Γ (VExpr.apps (VExpr.lams ds body) args) A) :
    IsDefEqCastB InBound bud env oc U v Γ
      (VExpr.apps (VExpr.lams ds body) args) (body.instList args) A := by
  obtain ⟨Tf, hf0⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hT
  obtain ⟨hTele, B, hBody⟩ := vTelescopeCastB_of_lams_lamInv hLamInv ds hf0
  have hLamForalls := isDefEqCastB_lamDF_tele hTele hBody
  obtain ⟨hTT, _⟩ := isDefEqCastB_peel_foralls_of_piDom hcl happ hcur hPiTr hlen hLamForalls hT
  exact .defeq_cast (isDefEqCastB_beta_lams_tele hcl hcur hTele hBody hTT) hT

/-! ## 2. Telescope Substitution, `indLvlsInRec`, & `mkStructProjs` Commutation -/

theorem vExpr_instList_liftN_skip :
    ∀ (ps mid fs : List VExpr) (e : VExpr),
      (e.liftN mid.length fs.length).instList (ps ++ mid ++ fs) = e.instList (ps ++ fs)
  | [], [], fs, e => by simp [VExpr.liftN_zero]
  | [], a :: ms, fs, e => by
    simp only [List.nil_append, List.cons_append, List.length_cons, VExpr.instList]
    have h1 : (e.liftN (ms.length + 1) fs.length).inst a (ms.length + fs.length) =
        e.liftN ms.length fs.length := by
      simpa [Nat.add_comm] using vExpr_inst_liftN_succ e a ms.length fs.length
    rw [List.length_append, h1]; exact vExpr_instList_liftN_skip [] ms fs e
  | a :: ps, mid, fs, e => by
    simp only [List.cons_append, VExpr.instList, List.length_append]
    have hcomm := vExpr_inst_liftN_comm_ge_mh e a mid.length fs.length (ps.length + fs.length)
      (by omega)
    have hidx : ps.length + mid.length + fs.length = ps.length + fs.length + mid.length := by omega
    rw [hidx, hcomm]
    exact vExpr_instList_liftN_skip ps mid fs (e.inst a (ps.length + fs.length))

theorem params_map_inst_eq_self {ls : List VLevel} :
    (VLevel.params ls.length).map (VLevel.inst ls) = ls := by
  apply List.ext_getElem (by simp [VLevel.params])
  intro i _ hi2; simp [VLevel.params, VLevel.inst, List.getD, List.getElem?_eq_getElem hi2]

theorem indLvlsInRec_map_inst (decl : VInductDecl) {recUs' : List VLevel}
    (hlen : recUs'.length = decl.recUvars) :
    (decl.indLvlsInRec.map (VLevel.inst recUs')).length = decl.uvars ∧
    (∀ (e : VExpr), (decl.shiftRec e).instL recUs' =
      e.instL (decl.indLvlsInRec.map (VLevel.inst recUs'))) ∧
    (∀ (v : Nat → Nat),
      (decl.indLvlsInRec.map (VLevel.inst recUs')).map (VLevel.eval v) =
        usIndOfRec decl (recUs'.map (VLevel.eval v))) := by
  unfold VInductDecl.recUvars at hlen
  unfold VInductDecl.indLvlsInRec VInductDecl.shiftRec usIndOfRec
  cases hle : decl.largeElim with
  | true =>
    simp only [hle, ↓reduceIte] at hlen ⊢
    refine ⟨by simp [VLevel.params], fun e => by
      simp only [VExpr.instL_instL, VInductDecl.indLvlsInRec, hle, ↓reduceIte, List.map_map],
      fun v => ?_⟩
    cases recUs' with
    | nil => simp at hlen
    | cons _ rest =>
      simp only [List.length_cons] at hlen
      have hrlen : rest.length = decl.uvars := by omega
      simp only [List.map_cons, List.map_map]
      apply List.ext_getElem (by simp [VLevel.params, hrlen])
      intro i _ hi2
      simp [VLevel.params, VLevel.shift, VLevel.inst, List.getD,
        List.getElem?_eq_getElem (show i < rest.length by simpa using hi2)]
  | false =>
    simp only [hle, Bool.false_eq_true, ↓reduceIte] at hlen ⊢
    have hmap : (VLevel.params decl.uvars).map (VLevel.inst recUs') = recUs' := by
      rw [← hlen]; exact params_map_inst_eq_self
    exact ⟨by simp [hmap, hlen], fun e => by rw [hmap], fun v => by rw [hmap]⟩

theorem mkStructProjs_length (itName : VName) (fields : List VExpr)
    (fieldSorts : List VLevel) (params : List VExpr) (lvls : List VLevel) (s : VExpr) :
    ∀ n : Nat, (mkStructProjs itName fields fieldSorts params lvls s n).length = n
  | 0 => rfl
  | n + 1 => by simp [mkStructProjs, mkStructProjs_length itName fields fieldSorts params lvls s n]

theorem mkStructProjs_instL (itName : VName) (fields : List VExpr)
    (fieldSorts : List VLevel) (params : List VExpr) (lvls us' : List VLevel) (s : VExpr) :
    ∀ n : Nat,
      (mkStructProjs itName fields fieldSorts params lvls s n).map (·.instL us') =
        mkStructProjs itName fields fieldSorts (params.map (·.instL us'))
          (lvls.map (·.inst us')) (s.instL us') n
  | 0 => rfl
  | n + 1 => by
    have hInstLList : ∀ (vals : List VExpr) (e : VExpr),
        (e.instList vals).instL us' = (e.instL us').instList (vals.map (·.instL us')) := by
      intro vals; induction vals with
      | nil => intro _; rfl
      | cons a rs ih =>
        intro e; simp only [VExpr.instList, List.map_cons, List.length_map]
        rw [ih, VExpr.instL_inst]
    simp only [mkStructProjs, List.map_append, List.map_cons, List.map_nil]
    rw [mkStructProjs_instL itName fields fieldSorts params lvls us' s n]
    congr 1; congr 1
    rw [VExpr.instL_apps, VExpr.instL, List.map_cons, List.map_append, List.map_cons, List.map_cons,
      List.map_cons, List.map_nil]
    congr 1
    · congr 1; rw [VLevel.inst_comp]
    · congr 1; congr 1
      · simp only [VExpr.instL, VExpr.instL_apps, hInstLList, List.map_append, VExpr.instL_instL]
        have hlift : (params.map (fun p => p.liftN 1 0)).map (VExpr.instL us') =
            (params.map (VExpr.instL us')).map (fun p => p.liftN 1 0) := by
          rw [List.map_map, List.map_map]
          exact List.map_congr_left fun p _ => VExpr.instL_liftN us' p 1 0
        have hprev := mkStructProjs_instL itName fields fieldSorts
          (params.map (fun p => p.liftN 1 0)) lvls us' (.bvar 0) n
        rw [hlift] at hprev; simp only [VExpr.instL] at hprev; rw [hlift, hprev]
      · congr 1; rw [vExpr_lams_instL]; simp only [VExpr.instL]; congr 1
        apply List.ext_getElem (by simp)
        intro k hk1 hk2
        simp only [List.length_map, List.length_mapIdx] at hk1 hk2
        simp only [List.getElem_map, List.getElem_mapIdx]
        rw [hInstLList, VExpr.instL_instL, List.map_append]
        have hliftK : (params.map (fun p => p.liftN k 0)).map (VExpr.instL us') =
            (params.map (VExpr.instL us')).map (fun p => p.liftN k 0) := by
          rw [List.map_map, List.map_map]
          exact List.map_congr_left fun p _ => VExpr.instL_liftN us' p k 0
        rw [hliftK, vExpr_bvars_map_instL_mh]

theorem mkStructProjs_instList (itName : VName) (fields : List VExpr)
    (fieldSorts : List VLevel) (lvls : List VLevel) {np : Nat}
    (hclF : ∀ (i : Nat) (hi : i < fields.length), (fields[i]'hi).ClosedN (np + i))
    {n : Nat} (hle : n ≤ fields.length) :
    ∀ (vals params : List VExpr) (s : VExpr),
      params.length = np →
      (mkStructProjs itName fields fieldSorts params lvls s n).map (·.instList vals) =
        mkStructProjs itName fields fieldSorts (params.map (·.instList vals)) lvls
          (s.instList vals) n
  | [], _, _, _ => by simp [VExpr.instList]
  | a :: rs, params, s, hplen => by
    have h1 := mkStructProjs_inst_mh itName fields fieldSorts lvls hclF n hle params s a
      rs.length hplen
    have h2 := mkStructProjs_instList itName fields fieldSorts lvls hclF hle rs
      (params.map (·.inst a rs.length)) (s.inst a rs.length) (by simp [hplen])
    have h3 := (congrArg (List.map (·.instList rs)) h1).trans h2
    simp only [List.map_map] at h3; exact h3

theorem ctorFields_closedN {env : Spec.VEnv} {decl : VInductDecl}
    {it : VInductType} {c : VInductCtor} (hwf : decl.WF env)
    (hit : it ∈ decl.types) (hc : c ∈ it.ctors) :
    ∀ (i : Nat) (hi : i < c.fields.length), (c.fields[i]'hi).ClosedN (decl.numParams + i) := by
  have hclC := (hwf.synth_closed.2.1 it hit c hc).2
  unfold VInductDecl.ctorTypeExpr at hclC
  have go : ∀ (ds : List VExpr) (b : VExpr) (m : Nat),
      (VExpr.foralls ds b).ClosedN m →
      ∀ (j : Nat) (hj : j < ds.length), (ds[j]'hj).ClosedN (m + j) := by
    intro ds b; induction ds with
    | nil => intro _ _ _ hj; cases hj
    | cons d rs ih =>
      intro m ⟨hd, hr⟩ j hj
      cases j with
      | zero => simpa using hd
      | succ j' =>
        simpa [Nat.add_assoc, Nat.add_comm 1] using ih (m + 1) hr j' (Nat.lt_of_succ_lt_succ hj)
  intro i hi
  have h1 := go (decl.params ++ c.fields) _ 0 hclC (decl.numParams + i)
    (by simp [VInductDecl.numParams]; omega)
  have hge : decl.params.length ≤ decl.numParams + i := by simp [VInductDecl.numParams]
  rw [List.getElem_append_right hge] at h1
  simpa [VInductDecl.numParams] using h1

/-! ## 3. `WFStd3CastB` Origin, `Quot` Bounds, & K/η Uniqueness -/

theorem wfStd3CastB_quot_inBound {InBound : Nat → Prop} {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3CastB InBound budSub bud env oc) :
    QuotInitialized env →
    (∀ {u : Nat}, bud.okConst vNameQuotInd [u] → InBound u) ∧
    (∀ {u w : Nat}, bud.okConst vNameQuotLift [u, w] → InBound u ∧ InBound w) := by
  induction hwf with
  | empty => intro hqi; exact False.elim (by cases hqi.1)
  | @decl _ _ _ _ env0 _ _ _ hwf0 hadd ih =>
    intro hqi
    obtain ⟨_, _, _, _, _, _, huses0, _, _, _, _, _⟩ := wfStd3CastB_to_cum_sync hwf0
    have hQIOfAddConst : ∀ {nm : VName} {ci : VConstant}, env0.constants nm = none →
        QuotInitialized (env0.addConstRaw nm ci) →
        QuotInitialized env0 ∧ vNameQuotInd ≠ nm ∧ vNameQuotLift ≠ nm := by
      intro nm ci hfresh hqi'
      have hL : env0.defeqs vQuotLiftDefEq := hqi'.2.2.2.2.1
      have hI : env0.defeqs vQuotIndDefEq := hqi'.2.2.2.2.2
      have huL := (huses0.2 vQuotLiftDefEq hL).1
      have huI := (huses0.2 vQuotIndDefEq hI).1
      have htyI := (huses0.2 vQuotIndDefEq hI).2.2
      have hneQ : nm ≠ vNameQuot := fun h => by
        subst h; simp [vQuotIndDefEq, vQuotRelTy, VExpr.foralls, VExpr.apps,
          VExpr.hasConst, hfresh] at htyI
      have hneMk : nm ≠ vNameQuotMk := fun h => by
        subst h; simp [vQuotLiftDefEq, vQuotRelTy, vQuotLiftSanity, VExpr.lams, VExpr.apps,
          VExpr.hasConst, hfresh] at huL
      have hneL : nm ≠ vNameQuotLift := fun h => by
        subst h; simp [vQuotLiftDefEq, vQuotRelTy, vQuotLiftSanity, VExpr.lams, VExpr.apps,
          VExpr.hasConst, hfresh] at huL
      have hneI : nm ≠ vNameQuotInd := fun h => by
        subst h; simp [vQuotIndDefEq, vQuotRelTy, VExpr.lams, VExpr.apps,
          VExpr.hasConst, hfresh] at huI
      exact ⟨⟨by simpa [Spec.VEnv.addConstRaw, Ne.symm hneQ] using hqi'.1,
        by simpa [Spec.VEnv.addConstRaw, Ne.symm hneMk] using hqi'.2.1,
        by simpa [Spec.VEnv.addConstRaw, Ne.symm hneL] using hqi'.2.2.1,
        by simpa [Spec.VEnv.addConstRaw, Ne.symm hneI] using hqi'.2.2.2.1, hL, hI⟩,
        Ne.symm hneI, Ne.symm hneL⟩
    cases hadd with
    | axPropext hfresh _ _ _ _ hbudC _ _ =>
      obtain ⟨hqi0, h1, h2⟩ := hQIOfAddConst hfresh hqi
      exact ⟨fun hok => (ih hqi0).1 (hbudC _ _ h1 hok), fun hok => (ih hqi0).2 (hbudC _ _ h2 hok)⟩
    | axQuotSound hfresh _ _ _ _ _ hbudC _ _ _ =>
      obtain ⟨hqi0, h1, h2⟩ := hQIOfAddConst hfresh hqi
      exact ⟨fun hok => (ih hqi0).1 (hbudC _ _ h1 hok), fun hok => (ih hqi0).2 (hbudC _ _ h2 hok)⟩
    | axClassicalChoice hfresh _ _ _ hbudC _ _ _ =>
      obtain ⟨hqi0, h1, h2⟩ := hQIOfAddConst hfresh hqi
      exact ⟨fun hok => (ih hqi0).1 (hbudC _ _ h1 hok), fun hok => (ih hqi0).2 (hbudC _ _ h2 hok)⟩
    | defn hfresh hstd htwf hvwf htyU hvalU hsc hsd hbudC hbudD hbudDs hvt hvts =>
      rename_i nm uvars ty val
      have hNeL : vQuotLiftDefEq ≠ ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩ := fun h => by
        have h1 := congrArg VDefEq.lhs h; simp [vQuotLiftDefEq, VExpr.lams] at h1
      have hNeI : vQuotIndDefEq ≠ ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩ := fun h => by
        have h1 := congrArg VDefEq.lhs h; simp [vQuotIndDefEq, VExpr.lams] at h1
      have hqi1 : QuotInitialized (env0.addConstRaw nm ⟨uvars, ty⟩) :=
        ⟨hqi.1, hqi.2.1, hqi.2.2.1, hqi.2.2.2.1,
          hqi.2.2.2.2.1.elim id (fun h => absurd h hNeL),
          hqi.2.2.2.2.2.elim id (fun h => absurd h hNeI)⟩
      obtain ⟨hqi0, h1, h2⟩ := hQIOfAddConst hfresh hqi1
      exact ⟨fun hok => (ih hqi0).1 (hbudC _ _ h1 hok), fun hok => (ih hqi0).2 (hbudC _ _ h2 hok)⟩
    | thm hfresh hstd htwf hvwf htyU hvalU hsc hsd hbudC hbudD hbudDs hvt =>
      obtain ⟨hqi0, h1, h2⟩ := hQIOfAddConst hfresh hqi
      exact ⟨fun hok => (ih hqi0).1 (hbudC _ _ h1 hok), fun hok => (ih hqi0).2 (hbudC _ _ h2 hok)⟩
    | quot _ _ _ _ _ _ hbudQ hbudL =>
      exact ⟨fun hok => hbudQ _ (Or.inr (Or.inr (Or.inl hok))),
        fun hok => hbudL _ _ (Or.inl hok)⟩
    | induct hwfb hstd =>
      rename_i decl okInd
      have hNotQ : vQuotLiftDefEq ∉ decl.allDefEqs ∧ vQuotIndDefEq ∉ decl.allDefEqs := by
        have hchk : ∀ (qdf : VDefEq) (qnm : VName) (qls : List VLevel) (ds : List VExpr)
            (as : List VExpr), qdf.lhs = VExpr.lams ds (VExpr.apps (.const qnm qls) as) →
            (∀ nm : VName, nm.mkRec ≠ qnm) → qdf ∉ decl.allDefEqs := by
          intro qdf qnm qls ds as hql hne hmem
          simp only [VInductDecl.allDefEqs, List.mem_append, Option.mem_toList] at hmem
          rcases hmem with (((hiota | hk) | heta) | hpr) | hunit
          · have hgo : ∀ (mi : Nat) (cs : List (Nat × VInductCtor)),
                qdf ∈ VInductDecl.iotaDefEqs.go decl mi cs → False := by
              intro mi cs; induction cs generalizing mi with
              | nil => intro h; cases h
              | cons p rs ihr =>
                intro h; rcases p with ⟨_, _⟩; simp only [VInductDecl.iotaDefEqs.go] at h
                split at h
                · rename_i it _
                  rcases List.mem_cons.mp h with heq | htl
                  · have h1 := (vExpr_lams_inj_mh
                      (vExpr_apps_ne_lam_mh _ _ (fun _ _ h => by cases h))
                      (vExpr_apps_ne_lam_mh _ _ (fun _ _ h => by cases h))
                      (hql.symm.trans (congrArg VDefEq.lhs heq))).2
                    have h2 := (vExpr_apps_getAppArgs_mh _ _ (fun _ _ h => by cases h)).1.symm.trans
                      ((congrArg VExpr.getAppFn h1).trans
                        (vExpr_apps_getAppArgs_mh _ _ (fun _ _ h => by cases h)).1)
                    injection h2 with hnm _; exact hne it.name hnm.symm
                  · exact ihr (mi + 1) htl
                · exact ihr (mi + 1) h
            exact hgo 0 decl.allCtors hiota
          · unfold VInductDecl.kDefEq? at hk
            cases hK : decl.isK with
            | false => simp [hK] at hk
            | true =>
              simp only [hK, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hk
              match hts : decl.types with
              | [it] =>
                rw [hts] at hk; dsimp only at hk
                match hcs : it.ctors with
                | [c] =>
                  rw [hcs] at hk; dsimp only at hk; injection hk with heq
                  have h1 := (vExpr_lams_inj_mh
                    (vExpr_apps_ne_lam_mh _ _ (fun _ _ h => by cases h))
                    (vExpr_apps_ne_lam_mh _ _ (fun _ _ h => by cases h))
                    ((congrArg VDefEq.lhs heq).trans hql)).2
                  have h2 := (vExpr_apps_getAppArgs_mh _ _ (fun _ _ h => by cases h)).1.symm.trans
                    ((congrArg VExpr.getAppFn h1).trans
                      (vExpr_apps_getAppArgs_mh _ _ (fun _ _ h => by cases h)).1)
                  injection h2 with hnm _; exact hne it.name hnm
                | [] | _ :: _ :: _ => rw [hcs] at hk; cases hk
              | [] | _ :: _ :: _ => rw [hts] at hk; cases hk
          · unfold VInductDecl.structEtaDefEq? at heta
            cases hE : (decl.isNonRecStruct && decl.largeElim) with
            | false => simp [hE] at heta
            | true =>
              simp only [hE, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heta
              match hts : decl.types with
              | [it] =>
                rw [hts] at heta; dsimp only at heta
                match hcs : it.ctors with
                | [c] =>
                  rw [hcs] at heta; dsimp only at heta; injection heta with heq
                  have h1 := (vExpr_lams_inj_mh (fun _ _ h => by cases h)
                    (vExpr_apps_ne_lam_mh _ _ (fun _ _ h => by cases h))
                    ((congrArg VDefEq.lhs heq).trans hql)).2
                  have hfn := (congrArg VExpr.getAppFn h1).trans
                    (vExpr_apps_getAppArgs_mh (.const qnm qls) as (fun _ _ h => by cases h)).1
                  cases hfn
                | [] | _ :: _ :: _ => rw [hcs] at heta; cases heta
              | [] | _ :: _ :: _ => rw [hts] at heta; cases heta
          · unfold VInductDecl.projRedDefEqs at hpr
            cases hE : (decl.isNonRecStruct && decl.largeElim) with
            | false => simp [hE] at hpr
            | true =>
              simp only [hE, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpr
              match hts : decl.types with
              | [it] =>
                rw [hts] at hpr; dsimp only at hpr
                match hcs : it.ctors with
                | [c] =>
                  rw [hcs] at hpr; dsimp only at hpr
                  obtain ⟨_, _, heq⟩ := List.mem_map.mp hpr
                  have h1 := (vExpr_lams_inj_mh
                    (vExpr_apps_ne_lam_mh _ _ (fun _ _ h => by cases h))
                    (vExpr_apps_ne_lam_mh _ _ (fun _ _ h => by cases h))
                    ((congrArg VDefEq.lhs heq).trans hql)).2
                  have h2 := (vExpr_apps_getAppArgs_mh _ _ (fun _ _ h => by cases h)).1.symm.trans
                    ((congrArg VExpr.getAppFn h1).trans
                      (vExpr_apps_getAppArgs_mh _ _ (fun _ _ h => by cases h)).1)
                  injection h2 with hnm _; exact hne it.name hnm
                | [] | _ :: _ :: _ => rw [hcs] at hpr; cases hpr
              | [] | _ :: _ :: _ => rw [hts] at hpr; cases hpr
          · unfold VInductDecl.unitEqDefEq? at hunit
            cases hU : decl.isUnitStruct with
            | false => simp [hU] at hunit
            | true =>
              simp only [hU, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hunit
              match hts : decl.types with
              | [it] =>
                rw [hts] at hunit; dsimp only at hunit; injection hunit with heq
                have h1 := (vExpr_lams_inj_mh (fun _ _ h => by cases h)
                  (vExpr_apps_ne_lam_mh _ _ (fun _ _ h => by cases h))
                  ((congrArg VDefEq.lhs heq).trans hql)).2
                have hfn := (congrArg VExpr.getAppFn h1).trans
                  (vExpr_apps_getAppArgs_mh (.const qnm qls) as (fun _ _ h => by cases h)).1
                cases hfn
              | [] | _ :: _ :: _ => rw [hts] at hunit; cases hunit
        exact ⟨hchk vQuotLiftDefEq vNameQuotLift _ _ _ rfl
            (fun _ => VName.appendStr_ne_of_ne (by decide)),
          hchk vQuotIndDefEq vNameQuotInd _ _ _ rfl
            (fun _ => VName.appendStr_ne_of_ne (by decide))⟩
      have hL0 : env0.defeqs vQuotLiftDefEq := by
        have hL := hqi.2.2.2.2.1
        simp only [VInductDecl.addInduct, Spec.VEnv.addDefEqList] at hL
        rcases hL with ho | hm
        · rwa [addInduct_prefix_defeqs] at ho
        · exact False.elim (hNotQ.1 hm)
      have hI0 : env0.defeqs vQuotIndDefEq := by
        have hI := hqi.2.2.2.2.2
        simp only [VInductDecl.addInduct, Spec.VEnv.addDefEqList] at hI
        rcases hI with ho | hm
        · rwa [addInduct_prefix_defeqs] at ho
        · exact False.elim (hNotQ.2 hm)
      have huL := (huses0.2 vQuotLiftDefEq hL0).1
      have huI := (huses0.2 vQuotIndDefEq hI0).1
      have htyI := (huses0.2 vQuotIndDefEq hI0).2.2
      have hnotMem : ∀ nm, env0.constants nm ≠ none → nm ∉ decl.allDeclaredNames :=
        fun nm hne hm => hne (hwfb.wf.names_fresh nm hm)
      have hmQ : vNameQuot ∉ decl.allDeclaredNames := hnotMem _ fun h => by
        simp [vQuotIndDefEq, vQuotRelTy, VExpr.foralls, VExpr.apps, VExpr.hasConst, h] at htyI
      have hmMk : vNameQuotMk ∉ decl.allDeclaredNames := hnotMem _ fun h => by
        simp [vQuotLiftDefEq, vQuotRelTy, vQuotLiftSanity, VExpr.lams, VExpr.apps,
          VExpr.hasConst, h] at huL
      have hmL : vNameQuotLift ∉ decl.allDeclaredNames := hnotMem _ fun h => by
        simp [vQuotLiftDefEq, vQuotRelTy, vQuotLiftSanity, VExpr.lams, VExpr.apps,
          VExpr.hasConst, h] at huL
      have hmI : vNameQuotInd ∉ decl.allDeclaredNames := hnotMem _ fun h => by
        simp [vQuotIndDefEq, vQuotRelTy, VExpr.lams, VExpr.apps, VExpr.hasConst, h] at huI
      have hqi0 : QuotInitialized env0 :=
        ⟨by have h1 := hqi.1; rwa [addInduct_lookup_notMem_mh hmQ] at h1,
         by have h1 := hqi.2.1; rwa [addInduct_lookup_notMem_mh hmMk] at h1,
         by have h1 := hqi.2.2.1; rwa [addInduct_lookup_notMem_mh hmL] at h1,
         by have h1 := hqi.2.2.2.1; rwa [addInduct_lookup_notMem_mh hmI] at h1, hL0, hI0⟩
      exact ⟨fun hok => (ih hqi0).1 ((addInductBudget_notMem_mh hmI).mp hok),
        fun hok => (ih hqi0).2 ((addInductBudget_notMem_mh hmL).mp hok)⟩

theorem mkIotaDefEq_mem_iotaDefEqs (decl : VInductDecl) {d ci : Nat}
    (hd : d < decl.types.length) (hci : ci < (decl.types[d]'hd).ctors.length) :
    decl.mkIotaDefEq d (decl.minorIdxOf d ci) (decl.types[d]'hd)
      ((decl.types[d]'hd).ctors[ci]'hci) ∈ decl.iotaDefEqs := by
  unfold VInductDecl.iotaDefEqs VInductDecl.minorIdxOf VInductDecl.allCtors
  have hgo : ∀ (mi : Nat) (cs : List (Nat × VInductCtor)) (k : Nat) (hk : k < cs.length)
      (it : VInductType),
      decl.types[(cs[k]'hk).1]? = some it →
      decl.mkIotaDefEq (cs[k]'hk).1 (mi + k) it (cs[k]'hk).2 ∈
        VInductDecl.iotaDefEqs.go decl mi cs := by
    intro mi cs; induction cs generalizing mi with
    | nil => intro _ hk; cases hk
    | cons p rs ih =>
      intro k hk it hget; rcases p with ⟨d0, c0⟩; simp only [VInductDecl.iotaDefEqs.go]
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero] at hget ⊢; rw [hget, Nat.add_zero]
        exact List.mem_cons_self
      | succ k' =>
        simp only [List.getElem_cons_succ] at hget ⊢
        have hrec := ih (mi + 1) k' (Nat.lt_of_succ_lt_succ hk) it hget
        rw [show mi + (k' + 1) = mi + 1 + k' by omega]
        cases decl.types[d0]? with
        | none => exact hrec | some _ => exact List.mem_cons_of_mem _ hrec
  have hpos : ∀ (d0 : Nat) (ts : List VInductType),
      ∀ {dd : Nat} (hdd : dd < ts.length) (cci : Nat) (hcci : cci < (ts[dd]'hdd).ctors.length),
      let idx := (ts.take dd).foldl (fun acc it => acc + it.ctors.length) 0 + cci
      ∃ hlt : idx < (VInductDecl.allCtors.go d0 ts).length,
        (VInductDecl.allCtors.go d0 ts)[idx]'hlt = (d0 + dd, (ts[dd]'hdd).ctors[cci]'hcci) := by
    intro d0 ts; induction ts generalizing d0 with
    | nil => intro _ hdd; cases hdd
    | cons it0 rest ihT =>
      intro dd hdd cci hcci
      cases dd with
      | zero =>
        simp only [List.take_zero, List.foldl_nil, Nat.zero_add, List.getElem_cons_zero,
          VInductDecl.allCtors.go] at hcci ⊢
        refine ⟨by simp; omega, ?_⟩
        rw [List.getElem_append_left (by simp; omega), List.getElem_map, Nat.add_zero]
      | succ dd' =>
        obtain ⟨hlt, heq⟩ := ihT (d0 + 1) (Nat.lt_of_succ_lt_succ hdd) cci hcci
        have hfold : ∀ (acc : Nat) (xs : List VInductType),
            xs.foldl (fun a it => a + it.ctors.length) acc =
              acc + xs.foldl (fun a it => a + it.ctors.length) 0 := by
          intro acc xs; induction xs generalizing acc with
          | nil => simp
          | cons x rx ihx =>
            simp only [List.foldl_cons, Nat.zero_add]
            rw [ihx (acc + x.ctors.length), ihx x.ctors.length]; omega
        simp only [List.take_succ_cons, List.foldl_cons, Nat.zero_add, hfold it0.ctors.length,
          VInductDecl.allCtors.go]
        refine ⟨by simp only [List.length_append, List.length_map]; omega, ?_⟩
        rw [List.getElem_append_right (by simp only [List.length_map]; omega)]
        have hsub : it0.ctors.length +
            (rest.take dd').foldl (fun acc it => acc + it.ctors.length) 0 + cci -
            (it0.ctors.map fun c => (d0, c)).length =
            (rest.take dd').foldl (fun acc it => acc + it.ctors.length) 0 + cci := by
          simp only [List.length_map]; omega
        simp only [hsub, heq, show d0 + 1 + dd' = d0 + (dd' + 1) by omega]; rfl
  obtain ⟨hlt, heq⟩ := hpos 0 decl.types hd ci hci
  have h1 := hgo 0 (VInductDecl.allCtors.go 0 decl.types)
    ((decl.types.take d).foldl (fun acc it => acc + it.ctors.length) 0 + ci) hlt
    (decl.types[d]'hd) (by rw [heq]; simp [List.getElem?_eq_getElem hd])
  simpa [heq] using h1

theorem wfStd3CastB_defeq_origin {InBound : Nat → Prop} {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3CastB InBound budSub bud env oc) :
    ∀ {df : VDefEq}, env.defeqs df →
      (∃ name uvars ty val, df = ⟨uvars, .const name (VLevel.params uvars), val, ty⟩) ∨
      df = vQuotLiftDefEq ∨ df = vQuotIndDefEq ∨
      ∃ (decl : VInductDecl) (env0 : Spec.VEnv),
        env0.LE env ∧ decl.WF env0 ∧ df ∈ decl.allDefEqs ∧
        (∀ d1 ∈ decl.allDefEqs, env.defeqs d1) ∧
        (∀ it ∈ decl.types, env.constants it.name = some ⟨decl.uvars, decl.indTypeExpr it⟩) ∧
        (∀ (d : Nat) (hd : d < decl.types.length),
          env.constants (decl.types[d]'hd).name.mkRec =
            some ⟨decl.recUvars, decl.recTypeExpr d (decl.types[d]'hd)⟩) ∧
        (∀ it ∈ decl.types, ∀ c ∈ it.ctors,
          env.constants c.name = some ⟨decl.uvars, decl.ctorTypeExpr it c⟩) := by
  induction hwf with
  | empty => intro _ h; exact False.elim h
  | @decl _ _ _ _ env0 _ _ _ _ hadd ih =>
    have liftRes : ∀ {env1' : Spec.VEnv} (hle : env0.LE env1') {df}, env0.defeqs df →
        (∃ name uvars ty val, df = ⟨uvars, .const name (VLevel.params uvars), val, ty⟩) ∨
        df = vQuotLiftDefEq ∨ df = vQuotIndDefEq ∨
        ∃ (decl : VInductDecl) (e0 : Spec.VEnv),
          e0.LE env1' ∧ decl.WF e0 ∧ df ∈ decl.allDefEqs ∧
          (∀ d1 ∈ decl.allDefEqs, env1'.defeqs d1) ∧
          (∀ it ∈ decl.types, env1'.constants it.name = some ⟨decl.uvars, decl.indTypeExpr it⟩) ∧
          (∀ (d : Nat) (hd : d < decl.types.length),
            env1'.constants (decl.types[d]'hd).name.mkRec =
              some ⟨decl.recUvars, decl.recTypeExpr d (decl.types[d]'hd)⟩) ∧
          (∀ it ∈ decl.types, ∀ c ∈ it.ctors,
            env1'.constants c.name = some ⟨decl.uvars, decl.ctorTypeExpr it c⟩) := by
      intro env1' hle df hdf
      rcases ih hdf with h | h | h | ⟨decl', e0, hle0, hdwf, hmem, hall, hI, hR, hC⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨decl', e0,
          ⟨fun c ci hc => hle.1 c ci (hle0.1 c ci hc), fun d0 hd0 => hle.2 d0 (hle0.2 d0 hd0)⟩,
          hdwf, hmem, fun d1 hd1 => hle.2 d1 (hall d1 hd1),
          fun it hit => hle.1 _ _ (hI it hit), fun d0 hd0 => hle.1 _ _ (hR d0 hd0),
          fun it hit c hc => hle.1 _ _ (hC it hit c hc)⟩))
    intro df hdf
    cases hadd with
    | axPropext hfresh _ _ _ _ _ _ _ => exact liftRes (Spec.VEnv.le_addConstRaw hfresh) hdf
    | axQuotSound hfresh _ _ _ _ _ _ _ _ _ => exact liftRes (Spec.VEnv.le_addConstRaw hfresh) hdf
    | axClassicalChoice hfresh _ _ _ _ _ _ _ => exact liftRes (Spec.VEnv.le_addConstRaw hfresh) hdf
    | thm hfresh _ _ _ _ _ _ _ _ _ _ _ => exact liftRes (Spec.VEnv.le_addConstRaw hfresh) hdf
    | defn hfresh hstd htwf hvwf htyU hvalU hsc hsd hbudC hbudD hbudDs hvt hvts =>
      rename_i nm uvars ty val
      have hle1 := Spec.VEnv.le_addConstRaw (ci := ⟨uvars, ty⟩) hfresh
      have hle : env0.LE ((env0.addConstRaw nm ⟨uvars, ty⟩).addDefEq
          ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩) := ⟨hle1.1, fun _ h => Or.inl h⟩
      rcases hdf with ho | rfl
      · exact liftRes hle ho
      · exact Or.inl ⟨nm, uvars, ty, val, rfl⟩
    | quot hp _ _ _ _ _ _ _ =>
      rcases hdf with ho | hm
      · exact liftRes (Spec.VEnv.le_addQuot hp) ho
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
    | induct hwfb hstd =>
      rename_i decl okInd
      have hle := VInductDecl.le_addInduct hwfb.wf
      simp only [VInductDecl.addInduct, Spec.VEnv.addDefEqList] at hdf
      rcases hdf with ho | hm
      · have h0 : env0.defeqs df := by
          have : (decl.addRecs (decl.addCtors (decl.addIndTypes env0))).defeqs = env0.defeqs := by
            have h1 : ∀ (a : Spec.VEnv) (ts : List VInductType),
                (ts.foldl (fun acc it =>
                  acc.addConstRaw it.name ⟨decl.uvars, decl.indTypeExpr it⟩) a).defeqs =
                  a.defeqs := by
              intro a ts; induction ts generalizing a with
              | nil => rfl | cons _ _ iht => exact iht _
            have h2 : ∀ (a : Spec.VEnv) (ts : List VInductType),
                (ts.foldl (fun acc it => it.ctors.foldl (fun a' c =>
                  a'.addConstRaw c.name ⟨decl.uvars, decl.ctorTypeExpr it c⟩) acc) a).defeqs =
                  a.defeqs := by
              intro a ts; induction ts generalizing a with
              | nil => rfl
              | cons it _ iht =>
                rw [List.foldl_cons, iht]
                have goC : ∀ (a0 : Spec.VEnv) (cs : List VInductCtor),
                    (cs.foldl (fun a' c =>
                      a'.addConstRaw c.name ⟨decl.uvars, decl.ctorTypeExpr it c⟩) a0).defeqs =
                      a0.defeqs := by
                  intro a0 cs; induction cs generalizing a0 with
                  | nil => rfl | cons _ _ ihc => exact ihc _
                exact goC _ _
            have h3 : ∀ (d0 : Nat) (a : Spec.VEnv) (ts : List VInductType),
                (VInductDecl.addRecs.go decl d0 a ts).defeqs = a.defeqs := by
              intro d0 a ts; induction ts generalizing d0 a with
              | nil => rfl | cons _ _ ihr => exact ihr _ _
            exact (h3 _ _ _).trans ((h2 _ _).trans (h1 _ _))
          rwa [this] at ho
        exact liftRes hle h0
      · obtain ⟨hLInd, hLCtor, hLRec⟩ := addInduct_const_lookup hwfb.wf
        exact Or.inr (Or.inr (Or.inr ⟨decl, env0, hle, hwfb.wf, hm,
          fun d1 hd1 => Or.inr hd1,
          fun it hit => by
            obtain ⟨d0, hd0, rfl⟩ := List.getElem_of_mem hit; exact hLInd d0 hd0,
          fun d0 hd0 => hLRec d0 hd0,
          fun it hit c hc => by
            obtain ⟨d0, hd0, rfl⟩ := List.getElem_of_mem hit
            obtain ⟨ci0, hci0, rfl⟩ := List.getElem_of_mem hc
            exact hLCtor d0 hd0 ci0 hci0⟩))

theorem kDefEq_forces_decl0_k {InBound budSub bud env oc}
    (hwf : WFStd3CastB InBound budSub bud env oc)
    {decl decl0 : VInductDecl} {it : VInductType} {d0 : Nat} {hd0 : d0 < decl0.types.length}
    {df : VDefEq}
    (hts : decl.types = [it]) (hname : it.name = (decl0.types[d0]'hd0).name)
    (hnp : decl.numParams = decl0.numParams)
    (hK : decl.kDefEq? = some df) (hdf : env.defeqs df)
    (hInd0 : env.constants (decl0.types[d0]'hd0).name =
      some ⟨decl0.uvars, decl0.indTypeExpr (decl0.types[d0]'hd0)⟩)
    (hRec0 : env.constants (decl0.types[d0]'hd0).name.mkRec =
      some ⟨decl0.recUvars, decl0.recTypeExpr d0 (decl0.types[d0]'hd0)⟩) :
    decl0.level.IsZero ∧ decl0.types = [decl0.types[d0]'hd0] ∧
      ∃ c0, (decl0.types[d0]'hd0).ctors = [c0] ∧ c0.fields = [] := by
  unfold VInductDecl.kDefEq? at hK
  cases hIsK : decl.isK with
  | false => simp [hIsK] at hK
  | true =>
    simp only [hIsK, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hts] at hK
    match hcs : it.ctors with
    | [] | _ :: _ :: _ => rw [hcs] at hK; cases hK
    | [c] =>
      rw [hcs] at hK; injection hK with hKeq; subst hKeq
      rcases wfStd3CastB_defeq_origin hwf hdf with
        ⟨_, _, _, _, hde⟩ | hqL | hqI | ⟨decl', _, _, hdwf', hmem', _, hI', hR', _⟩
      · have hne : ∀ (body : VExpr) A B, VExpr.lams (decl.params.map decl.shiftRec ++
            [decl.motiveBase it, decl.minorBase 0 c,
             VExpr.apps (.const it.name decl.indLvlsInRec)
               (VExpr.bvars decl.numParams 2 ++
                c.indices.map (fun idx => (decl.shiftRec idx).liftN 2 0))]) body ≠ .const A B := by
          intro body A B; cases decl.params.map decl.shiftRec <;> simp [VExpr.lams]
        exact False.elim (hne _ _ _ (congrArg VDefEq.lhs hde))
      · have h2 := (vExpr_lams_inj_mh
          (vExpr_apps_ne_lam_mh _ _ (fun _ _ h => by cases h))
          (vExpr_apps_ne_lam_mh _ _ (fun _ _ h => by cases h)) (congrArg VDefEq.lhs hqL)).2
        have h3 := (vExpr_apps_getAppArgs_mh _ _ (fun _ _ h => by cases h)).1.symm.trans
          ((congrArg VExpr.getAppFn h2).trans
            (vExpr_apps_getAppArgs_mh _ _ (fun _ _ h => by cases h)).1)
        injection h3 with hnm _; exact False.elim (VName.appendStr_ne_of_ne (by decide) hnm)
      · have h2 := (vExpr_lams_inj_mh
          (vExpr_apps_ne_lam_mh _ _ (fun _ _ h => by cases h))
          (vExpr_apps_ne_lam_mh _ _ (fun _ _ h => by cases h)) (congrArg VDefEq.lhs hqI)).2
        have h3 := (vExpr_apps_getAppArgs_mh _ _ (fun _ _ h => by cases h)).1.symm.trans
          ((congrArg VExpr.getAppFn h2).trans
            (vExpr_apps_getAppArgs_mh _ _ (fun _ _ h => by cases h)).1)
        injection h3 with hnm _; exact False.elim (VName.appendStr_ne_of_ne (by decide) hnm)
      · have hK' : ∃ x, decl'.kDefEq? = some x ∧ x =
            ⟨decl.recUvars,
              VExpr.lams (decl.params.map decl.shiftRec ++
                [decl.motiveBase it, decl.minorBase 0 c,
                 VExpr.apps (.const it.name decl.indLvlsInRec)
                   (VExpr.bvars decl.numParams 2 ++
                    c.indices.map (fun idx => (decl.shiftRec idx).liftN 2 0))])
                (VExpr.apps (.const it.name.mkRec (VLevel.params decl.recUvars))
                  (VExpr.bvars decl.numParams 3 ++ [.bvar 2, .bvar 1] ++
                    (c.indices.map (fun idx => (decl.shiftRec idx).liftN 2 0)).map
                      (fun idx => idx.liftN 1 0) ++ [.bvar 0])),
              VExpr.lams (decl.params.map decl.shiftRec ++
                [decl.motiveBase it, decl.minorBase 0 c,
                 VExpr.apps (.const it.name decl.indLvlsInRec)
                   (VExpr.bvars decl.numParams 2 ++
                    c.indices.map (fun idx => (decl.shiftRec idx).liftN 2 0))]) (.bvar 1),
              VExpr.foralls (decl.params.map decl.shiftRec ++
                [decl.motiveBase it, decl.minorBase 0 c,
                 VExpr.apps (.const it.name decl.indLvlsInRec)
                   (VExpr.bvars decl.numParams 2 ++
                    c.indices.map (fun idx => (decl.shiftRec idx).liftN 2 0))])
                (VExpr.apps (.bvar 2)
                  ((c.indices.map (fun idx => (decl.shiftRec idx).liftN 2 0)).map
                    (fun idx => idx.liftN 1 0) ++ [.bvar 0]))⟩ := by
          simp only [VInductDecl.allDefEqs, List.mem_append, Option.mem_toList] at hmem'
          rcases hmem' with (((hiota | hk') | heta') | hpr') | hunit'
          · exfalso
            have hgo : ∀ (mi : Nat) (cs : List (Nat × VInductCtor)),
                (⟨decl.recUvars,
                  VExpr.lams (decl.params.map decl.shiftRec ++
                    [decl.motiveBase it, decl.minorBase 0 c,
                     VExpr.apps (.const it.name decl.indLvlsInRec)
                       (VExpr.bvars decl.numParams 2 ++
                        c.indices.map (fun idx => (decl.shiftRec idx).liftN 2 0))])
                    (VExpr.apps (.const it.name.mkRec (VLevel.params decl.recUvars))
                      (VExpr.bvars decl.numParams 3 ++ [.bvar 2, .bvar 1] ++
                        (c.indices.map (fun idx => (decl.shiftRec idx).liftN 2 0)).map
                          (fun idx => idx.liftN 1 0) ++ [.bvar 0])),
                  VExpr.lams (decl.params.map decl.shiftRec ++
                    [decl.motiveBase it, decl.minorBase 0 c,
                     VExpr.apps (.const it.name decl.indLvlsInRec)
                       (VExpr.bvars decl.numParams 2 ++
                        c.indices.map (fun idx => (decl.shiftRec idx).liftN 2 0))]) (.bvar 1),
                  VExpr.foralls (decl.params.map decl.shiftRec ++
                    [decl.motiveBase it, decl.minorBase 0 c,
                     VExpr.apps (.const it.name decl.indLvlsInRec)
                       (VExpr.bvars decl.numParams 2 ++
                        c.indices.map (fun idx => (decl.shiftRec idx).liftN 2 0))])
                    (VExpr.apps (.bvar 2)
                      ((c.indices.map (fun idx => (decl.shiftRec idx).liftN 2 0)).map
                        (fun idx => idx.liftN 1 0) ++ [.bvar 0]))⟩ : VDefEq) ∈
                  VInductDecl.iotaDefEqs.go decl' mi cs → False := by
              intro mi cs; induction cs generalizing mi with
              | nil => intro h; cases h
              | cons p rs ihr =>
                intro h; rcases p with ⟨_, _⟩; simp only [VInductDecl.iotaDefEqs.go] at h
                split at h
                · rcases List.mem_cons.mp h with heq | htl
                  · have h2 := (vExpr_lams_inj_mh
                      (vExpr_apps_ne_lam_mh _ _ (fun _ _ h => by cases h))
                      (vExpr_apps_ne_lam_mh _ _ (fun _ _ h => by cases h))
                      (congrArg VDefEq.lhs heq)).2
                    have h3 := (vExpr_apps_getAppArgs_mh _ _ (fun _ _ h => by cases h)).2.symm.trans
                      ((congrArg VExpr.getAppArgs h2).trans
                        (vExpr_apps_getAppArgs_mh _ _ (fun _ _ h => by cases h)).2)
                    have hlast := congrArg List.getLast? h3
                    rw [getLast?_append_singleton_mh, getLast?_append_singleton_mh] at hlast
                    injection hlast with harg
                    have hfn := (congrArg VExpr.getAppFn harg).trans
                      (vExpr_apps_getAppArgs_mh (.const _ _) _ (fun _ _ h => by cases h)).1
                    cases hfn
                  · exact ihr (mi + 1) htl
                · exact ihr (mi + 1) h
            exact hgo 0 decl'.allCtors hiota
          · exact ⟨_, hk', rfl⟩
          · exfalso; unfold VInductDecl.structEtaDefEq? at heta'
            cases hE : (decl'.isNonRecStruct && decl'.largeElim) with
            | false => simp [hE] at heta'
            | true =>
              simp only [hE, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heta'
              match hts' : decl'.types with
              | [it'] =>
                rw [hts'] at heta'; dsimp only at heta'
                match hcs' : it'.ctors with
                | [c'] =>
                  rw [hcs'] at heta'; dsimp only at heta'; injection heta' with heq
                  have h2 := (vExpr_lams_inj_mh (fun _ _ h => by cases h)
                    (vExpr_apps_ne_lam_mh _ _ (fun _ _ h => by cases h))
                    (congrArg VDefEq.lhs heq)).2
                  have hfn := (congrArg VExpr.getAppFn h2).trans
                    (vExpr_apps_getAppArgs_mh (.const it.name.mkRec _) _
                      (fun _ _ h => by cases h)).1
                  cases hfn
                | [] | _ :: _ :: _ => rw [hcs'] at heta'; cases heta'
              | [] | _ :: _ :: _ => rw [hts'] at heta'; cases heta'
          · exfalso; unfold VInductDecl.projRedDefEqs at hpr'
            cases hE : (decl'.isNonRecStruct && decl'.largeElim) with
            | false => simp [hE] at hpr'
            | true =>
              simp only [hE, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpr'
              match hts' : decl'.types with
              | [it'] =>
                rw [hts'] at hpr'; dsimp only at hpr'
                match hcs' : it'.ctors with
                | [c'] =>
                  rw [hcs'] at hpr'; dsimp only at hpr'
                  obtain ⟨_, _, heq⟩ := List.mem_map.mp hpr'
                  have h2 := (vExpr_lams_inj_mh
                    (vExpr_apps_ne_lam_mh _ _ (fun _ _ h => by cases h))
                    (vExpr_apps_ne_lam_mh _ _ (fun _ _ h => by cases h))
                    (congrArg VDefEq.lhs heq)).2
                  have h3 := (vExpr_apps_getAppArgs_mh _ _ (fun _ _ h => by cases h)).2.symm.trans
                    ((congrArg VExpr.getAppArgs h2).trans
                      (vExpr_apps_getAppArgs_mh _ _ (fun _ _ h => by cases h)).2)
                  have hlast := congrArg List.getLast? h3
                  have hAppR : ∀ (a b c : VExpr) (xs : List VExpr),
                      xs ++ [a, b, c] = (xs ++ [a, b]) ++ [c] := by
                    intro a b c xs; simp [List.append_assoc]
                  rw [hAppR, getLast?_append_singleton_mh, getLast?_append_singleton_mh] at hlast
                  injection hlast with harg
                  have hfn := (vExpr_apps_getAppArgs_mh (.const c'.name _) _
                    (fun _ _ h => by cases h)).1.symm.trans (congrArg VExpr.getAppFn harg)
                  cases hfn
                | [] | _ :: _ :: _ => rw [hcs'] at hpr'; cases hpr'
              | [] | _ :: _ :: _ => rw [hts'] at hpr'; cases hpr'
          · exfalso; unfold VInductDecl.unitEqDefEq? at hunit'
            cases hU : decl'.isUnitStruct with
            | false => simp [hU] at hunit'
            | true =>
              simp only [hU, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hunit'
              match hts' : decl'.types with
              | [it'] =>
                rw [hts'] at hunit'; dsimp only at hunit'; injection hunit' with heq
                have h2 := (vExpr_lams_inj_mh (fun _ _ h => by cases h)
                  (vExpr_apps_ne_lam_mh _ _ (fun _ _ h => by cases h))
                  (congrArg VDefEq.lhs heq)).2
                have hfn := (congrArg VExpr.getAppFn h2).trans
                  (vExpr_apps_getAppArgs_mh (.const it.name.mkRec _) _
                    (fun _ _ h => by cases h)).1
                cases hfn
              | [] | _ :: _ :: _ => rw [hts'] at hunit'; cases hunit'
        obtain ⟨_, hK', rfl⟩ := hK'
        unfold VInductDecl.kDefEq? at hK'
        cases hIsK' : decl'.isK with
        | false => simp [hIsK'] at hK'
        | true =>
          simp only [hIsK', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hK'
          match hts' : decl'.types with
          | [] | _ :: _ :: _ => rw [hts'] at hK'; cases hK'
          | [it'] =>
            rw [hts'] at hK'; dsimp only at hK'
            match hcs' : it'.ctors with
            | [] | _ :: _ :: _ => rw [hcs'] at hK'; cases hK'
            | [c'] =>
              rw [hcs'] at hK'; dsimp only at hK'; injection hK' with heqK
              have hKT := hdwf'.isK_iff.mp hIsK'
              unfold VInductDecl.IsKTarget at hKT; rw [hts'] at hKT; dsimp only at hKT
              rw [hcs'] at hKT; dsimp only at hKT
              have hLhsEq := vExpr_lams_inj_mh
                (vExpr_apps_ne_lam_mh _ _ (fun _ _ h => by cases h))
                (vExpr_apps_ne_lam_mh _ _ (fun _ _ h => by cases h)) (congrArg VDefEq.lhs heqK)
              have hFnEq := (vExpr_apps_getAppArgs_mh _ _ (fun _ _ h => by cases h)).1.symm.trans
                ((congrArg VExpr.getAppFn hLhsEq.2).trans
                  (vExpr_apps_getAppArgs_mh _ _ (fun _ _ h => by cases h)).1)
              injection hFnEq with hRecNmEq _
              have hItNmEq : it'.name = it.name := by
                unfold VName.mkRec VName.appendStr at hRecNmEq; injection hRecNmEq
              have hP'eq : decl'.numParams = decl0.numParams := by
                have hlenL := congrArg List.length hLhsEq.1
                simp only [List.length_append, List.length_map, List.length_cons,
                  List.length_nil] at hlenL
                unfold VInductDecl.numParams at hnp ⊢; omega
              have hIndEq : some (VConstant.mk decl'.uvars (decl'.indTypeExpr it')) =
                  some (VConstant.mk decl0.uvars (decl0.indTypeExpr (decl0.types[d0]'hd0))) :=
                (hI' it' (by rw [hts']; exact List.mem_cons_self)).symm.trans
                  (by rw [hItNmEq, hname]; exact hInd0)
              injection hIndEq with hIndC; injection hIndC with _ hIndTyEq
              obtain ⟨hPIeq, hLvlEq⟩ := vExpr_foralls_inj_mh (fun _ _ h => by cases h)
                (fun _ _ h => by cases h) hIndTyEq
              injection hLvlEq with hLvlEq'
              have hIdxLenEq : it'.indices.length = (decl0.types[d0]'hd0).indices.length := by
                have := congrArg List.length hPIeq; simp only [List.length_append] at this
                unfold VInductDecl.numParams at hP'eq; omega
              have hRecEq := (hR' 0 (by rw [hts']; exact Nat.zero_lt_succ 0)).symm.trans
                (by simp only [hts', List.getElem_cons_zero, hItNmEq, hname]; exact hRec0)
              injection hRecEq with hRecC; injection hRecC with _ hRecTyEq
              simp only [hts', List.getElem_cons_zero] at hRecTyEq
              obtain ⟨hts0, c0, hcs0, hMinEq⟩ :=
                recTypeExpr_single_match_mh hts' hcs' hP'eq hIdxLenEq hRecTyEq
              have hF0 : c0.fields = [] := by
                cases hcf : c0.fields with
                | nil => rfl
                | cons _ _ =>
                  exfalso
                  have hLnotF : ∀ A B, decl'.minorBase 0 c' ≠ .forallE A B := by
                    unfold VInductDecl.minorBase
                    have hrecNil : decl'.recFieldsOf c' = [] := by
                      simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, hKT.2]
                    simp only [hKT.2, hrecNil, List.mapIdx_nil, List.append_nil, VExpr.foralls,
                      List.foldr_nil]
                    exact vExpr_apps_ne_forallE_mh _ _ (fun _ _ h => by cases h)
                  have hRisF : ∃ A B, decl0.minorBase 0 c0 = .forallE A B := by
                    unfold VInductDecl.minorBase; simp [hcf, VExpr.foralls]
                  obtain ⟨A, B, hAB⟩ := hRisF; exact hLnotF A B (hMinEq.trans hAB)
              exact ⟨hLvlEq' ▸ hKT.1, hts0, c0, hcs0, hF0⟩

theorem structEtaDefEq_forces_decl0_eta {InBound budSub bud env oc}
    (hwf : WFStd3CastB InBound budSub bud env oc)
    {decl decl0 : VInductDecl} {it : VInductType} {d0 : Nat} {hd0 : d0 < decl0.types.length}
    {df : VDefEq}
    (hts : decl.types = [it]) (hname : it.name = (decl0.types[d0]'hd0).name)
    (hEta : decl.structEtaDefEq? = some df) (hdf : env.defeqs df)
    (hInd0 : env.constants (decl0.types[d0]'hd0).name =
      some ⟨decl0.uvars, decl0.indTypeExpr (decl0.types[d0]'hd0)⟩)
    (hRec0 : env.constants (decl0.types[d0]'hd0).name.mkRec =
      some ⟨decl0.recUvars, decl0.recTypeExpr d0 (decl0.types[d0]'hd0)⟩)
    (hCtor0 : ∀ c ∈ (decl0.types[d0]'hd0).ctors,
      env.constants c.name = some ⟨decl0.uvars, decl0.ctorTypeExpr (decl0.types[d0]'hd0) c⟩) :
    ∃ (decl' : VInductDecl) (it' : VInductType) (c' c0 : VInductCtor),
      decl'.types = [it'] ∧ it'.ctors = [c'] ∧
      decl'.isNonRecStruct = true ∧ decl'.largeElim = true ∧
      decl'.structEtaDefEq? = some df ∧
      (∀ d1 ∈ decl'.allDefEqs, env.defeqs d1) ∧
      (∃ e0, e0.LE env ∧ decl'.WF e0) ∧
      it'.name = (decl0.types[d0]'hd0).name ∧
      decl'.uvars = decl0.uvars ∧
      decl'.numParams = decl0.numParams ∧
      it'.indices = [] ∧
      decl0.types = [decl0.types[d0]'hd0] ∧
      (decl0.types[d0]'hd0).ctors = [c0] ∧
      c'.name = c0.name ∧
      c'.fields.length = c0.fields.length ∧
      env.constants it'.name = some ⟨decl'.uvars, decl'.indTypeExpr it'⟩ ∧
      env.constants c'.name = some ⟨decl'.uvars, decl'.ctorTypeExpr it' c'⟩ := by
  unfold VInductDecl.structEtaDefEq? at hEta
  cases hE : (decl.isNonRecStruct && decl.largeElim) with
  | false => simp [hE] at hEta
  | true =>
    simp only [hE, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hts] at hEta
    match hcs : it.ctors with
    | [] | _ :: _ :: _ => rw [hcs] at hEta; cases hEta
    | [c] =>
      rw [hcs] at hEta; injection hEta with hEtaEq; subst hEtaEq
      rcases wfStd3CastB_defeq_origin hwf hdf with
        ⟨_, _, _, _, hde⟩ | hqL | hqI | ⟨decl', env0', hle', hdwf', hmem', hall', hI', hR', hC'⟩
      · have hne : ∀ A B, VExpr.lams (decl.params ++ [VExpr.apps (.const it.name decl.indLvls)
            (VExpr.bvars decl.numParams 0)]) (.bvar 0) ≠ .const A B := by
          intro A B; cases decl.params <;> simp [VExpr.lams]
        exact False.elim (hne _ _ (congrArg VDefEq.lhs hde))
      · have h2 := (vExpr_lams_inj_mh (fun _ _ h => by cases h)
          (vExpr_apps_ne_lam_mh _ _ (fun _ _ h => by cases h)) (congrArg VDefEq.lhs hqL)).2
        have hfn := (vExpr_apps_getAppArgs_mh (.const vNameQuotLift [.param 0, .param 1])
          [.bvar 5, .bvar 4, .bvar 3, .bvar 2, .bvar 1,
            VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 5, .bvar 4, .bvar 0]]
          (fun _ _ h => by cases h)).1
        have hfn2 := (congrArg VExpr.getAppFn h2).trans hfn
        cases hfn2
      · have h2 := (vExpr_lams_inj_mh (fun _ _ h => by cases h)
          (vExpr_apps_ne_lam_mh _ _ (fun _ _ h => by cases h)) (congrArg VDefEq.lhs hqI)).2
        have hfn := (vExpr_apps_getAppArgs_mh (.const vNameQuotInd [.param 0])
          [.bvar 4, .bvar 3, .bvar 2, .bvar 1,
            VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 4, .bvar 3, .bvar 0]]
          (fun _ _ h => by cases h)).1
        have hfn2 := (congrArg VExpr.getAppFn h2).trans hfn
        cases hfn2
      · have hEta' : ∃ x, decl'.structEtaDefEq? = some x ∧ x =
            ⟨decl.uvars,
              VExpr.lams (decl.params ++
                [VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 0)])
                (.bvar 0),
              VExpr.lams (decl.params ++
                [VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 0)])
                (VExpr.apps (.const c.name decl.indLvls) (VExpr.bvars decl.numParams 1 ++
                  mkStructProjs it.name c.fields c.fieldSorts (VExpr.bvars decl.numParams 1)
                    decl.indLvls (.bvar 0) c.fields.length)),
              VExpr.foralls (decl.params ++
                [VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 0)])
                (VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 1))⟩ := by
          simp only [VInductDecl.allDefEqs, List.mem_append, Option.mem_toList] at hmem'
          rcases hmem' with (((hiota | hk') | heta') | hpr') | hunit'
          · exfalso
            have hgo : ∀ (mi : Nat) (cs : List (Nat × VInductCtor)),
                (⟨decl.uvars,
                  VExpr.lams (decl.params ++
                    [VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 0)])
                    (.bvar 0),
                  VExpr.lams (decl.params ++
                    [VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 0)])
                    (VExpr.apps (.const c.name decl.indLvls) (VExpr.bvars decl.numParams 1 ++
                      mkStructProjs it.name c.fields c.fieldSorts (VExpr.bvars decl.numParams 1)
                        decl.indLvls (.bvar 0) c.fields.length)),
                  VExpr.foralls (decl.params ++
                    [VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 0)])
                    (VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 1))⟩ :
                    VDefEq) ∈ VInductDecl.iotaDefEqs.go decl' mi cs → False := by
              intro mi cs; induction cs generalizing mi with
              | nil => intro h; cases h
              | cons p rs ihr =>
                intro h; rcases p with ⟨_, _⟩; simp only [VInductDecl.iotaDefEqs.go] at h
                split at h
                · rcases List.mem_cons.mp h with heq | htl
                  · have h2 := (vExpr_lams_inj_mh (fun _ _ h => by cases h)
                      (vExpr_apps_ne_lam_mh _ _ (fun _ _ h => by cases h))
                      (congrArg VDefEq.lhs heq)).2
                    have hfn := (congrArg VExpr.getAppFn h2).trans
                      (vExpr_apps_getAppArgs_mh (.const _ _) _ (fun _ _ h => by cases h)).1
                    cases hfn
                  · exact ihr (mi + 1) htl
                · exact ihr (mi + 1) h
            exact hgo 0 decl'.allCtors hiota
          · exfalso; unfold VInductDecl.kDefEq? at hk'
            cases hK : decl'.isK with
            | false => simp [hK] at hk'
            | true =>
              simp only [hK, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hk'
              match hts' : decl'.types with
              | [it'] =>
                rw [hts'] at hk'; dsimp only at hk'
                match hcs' : it'.ctors with
                | [c'] =>
                  rw [hcs'] at hk'; dsimp only at hk'; injection hk' with heq
                  have h2 := (vExpr_lams_inj_mh
                    (vExpr_apps_ne_lam_mh _ _ (fun _ _ h => by cases h))
                    (fun _ _ h => by cases h) (congrArg VDefEq.lhs heq)).2
                  have hfn := (vExpr_apps_getAppArgs_mh (.const it'.name.mkRec _) _
                    (fun _ _ h => by cases h)).1.symm.trans (congrArg VExpr.getAppFn h2)
                  cases hfn
                | [] | _ :: _ :: _ => rw [hcs'] at hk'; cases hk'
              | [] | _ :: _ :: _ => rw [hts'] at hk'; cases hk'
          · exact ⟨_, heta', rfl⟩
          · exfalso; unfold VInductDecl.projRedDefEqs at hpr'
            cases hE' : (decl'.isNonRecStruct && decl'.largeElim) with
            | false => simp [hE'] at hpr'
            | true =>
              simp only [hE', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpr'
              match hts' : decl'.types with
              | [it'] =>
                rw [hts'] at hpr'; dsimp only at hpr'
                match hcs' : it'.ctors with
                | [c'] =>
                  rw [hcs'] at hpr'; dsimp only at hpr'
                  obtain ⟨_, _, heq⟩ := List.mem_map.mp hpr'
                  have h2 := (vExpr_lams_inj_mh
                    (vExpr_apps_ne_lam_mh _ _ (fun _ _ h => by cases h))
                    (fun _ _ h => by cases h) (congrArg VDefEq.lhs heq)).2
                  have hfn := (vExpr_apps_getAppArgs_mh (.const it'.name.mkRec _) _
                    (fun _ _ h => by cases h)).1.symm.trans (congrArg VExpr.getAppFn h2)
                  cases hfn
                | [] | _ :: _ :: _ => rw [hcs'] at hpr'; cases hpr'
              | [] | _ :: _ :: _ => rw [hts'] at hpr'; cases hpr'
          · exfalso; unfold VInductDecl.unitEqDefEq? at hunit'
            cases hU : decl'.isUnitStruct with
            | false => simp [hU] at hunit'
            | true =>
              simp only [hU, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hunit'
              match hts' : decl'.types with
              | [it'] =>
                rw [hts'] at hunit'; dsimp only at hunit'; injection hunit' with heq
                have h2 := (vExpr_lams_inj_mh (fun _ _ h => by cases h)
                  (fun _ _ h => by cases h) (congrArg VDefEq.lhs heq)).2
                cases h2
              | [] | _ :: _ :: _ => rw [hts'] at hunit'; cases hunit'
        obtain ⟨_, hEta', rfl⟩ := hEta'
        have hEtaOrig := hEta'
        unfold VInductDecl.structEtaDefEq? at hEta'
        cases hE' : (decl'.isNonRecStruct && decl'.largeElim) with
        | false => simp [hE'] at hEta'
        | true =>
          simp only [hE', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEta'
          match hts' : decl'.types with
          | [] | _ :: _ :: _ => rw [hts'] at hEta'; cases hEta'
          | [it'] =>
            rw [hts'] at hEta'; dsimp only at hEta'
            match hcs' : it'.ctors with
            | [] | _ :: _ :: _ => rw [hcs'] at hEta'; cases hEta'
            | [c'] =>
              rw [hcs'] at hEta'; dsimp only at hEta'; injection hEta' with heqE
              have ⟨hNRS', hLE'⟩ := Bool.and_eq_true _ _ |>.mp hE'
              have hIdxNil' : it'.indices = [] := by
                unfold VInductDecl.isNonRecStruct at hNRS'
                rw [hts', Bool.and_eq_true, Bool.and_eq_true] at hNRS'
                exact List.isEmpty_iff.mp hNRS'.2.1
              have hTyEq := (vExpr_foralls_inj_mh
                (vExpr_apps_ne_forallE_mh _ _ (fun _ _ h => by cases h))
                (vExpr_apps_ne_forallE_mh _ _ (fun _ _ h => by cases h))
                (congrArg VDefEq.type heqE)).2
              have hItFnEq := (vExpr_apps_getAppArgs_mh _ _ (fun _ _ h => by cases h)).1.symm.trans
                ((congrArg VExpr.getAppFn hTyEq).trans
                  (vExpr_apps_getAppArgs_mh _ _ (fun _ _ h => by cases h)).1)
              injection hItFnEq with hItNmEq _
              have hIndEq : some (VConstant.mk decl'.uvars (decl'.indTypeExpr it')) =
                  some (VConstant.mk decl0.uvars (decl0.indTypeExpr (decl0.types[d0]'hd0))) :=
                (hI' it' (by rw [hts']; exact List.mem_cons_self)).symm.trans
                  (by rw [hItNmEq, hname]; exact hInd0)
              injection hIndEq with hIndC; injection hIndC with hUvEq hIndTyEq
              obtain ⟨hPIeq, _⟩ := vExpr_foralls_inj_mh (fun _ _ h => by cases h)
                (fun _ _ h => by cases h) hIndTyEq
              have hRecEq := (hR' 0 (by rw [hts']; exact Nat.zero_lt_succ 0)).symm.trans
                (by simp only [hts', List.getElem_cons_zero, hItNmEq, hname]; exact hRec0)
              injection hRecEq with hRecC; injection hRecC with _ hRecTyEq
              simp only [hts', List.getElem_cons_zero] at hRecTyEq
              have hIdx0Nil : (decl0.types[d0]'hd0).indices = [] := by
                obtain ⟨_, hRecRetEq⟩ := vExpr_foralls_inj_mh
                  (vExpr_apps_ne_forallE_mh _ _ (fun _ _ h => by cases h))
                  (vExpr_apps_ne_forallE_mh _ _ (fun _ _ h => by cases h)) hRecTyEq
                have hArgsEq :=
                  (vExpr_apps_getAppArgs_mh _ _ (fun _ _ h => by cases h)).2.symm.trans
                  ((congrArg VExpr.getAppArgs hRecRetEq).trans
                    (vExpr_apps_getAppArgs_mh _ _ (fun _ _ h => by cases h)).2)
                have hlenA := congrArg List.length hArgsEq
                simp only [hIdxNil', List.length_append, VExpr.bvars_length, List.length_cons,
                  List.length_nil] at hlenA
                exact List.eq_nil_of_length_eq_zero (by omega)
              have hP'eq : decl'.numParams = decl0.numParams := by
                have := congrArg List.length hPIeq
                simp only [hIdxNil', hIdx0Nil, List.append_nil] at this; exact this
              obtain ⟨hts0, c0, hcs0, hMinEq⟩ :=
                recTypeExpr_single_match_mh hts' hcs' hP'eq (by simp [hIdxNil', hIdx0Nil]) hRecTyEq
              unfold VInductDecl.minorBase at hMinEq
              have hRetM := (vExpr_foralls_inj_mh
                (vExpr_apps_ne_forallE_mh _ _ (fun _ _ h => by cases h))
                (vExpr_apps_ne_forallE_mh _ _ (fun _ _ h => by cases h)) hMinEq).2
              have hArgsM := (vExpr_apps_getAppArgs_mh _ _ (fun _ _ h => by cases h)).2.symm.trans
                ((congrArg VExpr.getAppArgs hRetM).trans
                  (vExpr_apps_getAppArgs_mh _ _ (fun _ _ h => by cases h)).2)
              have hLastM := congrArg List.getLast? hArgsM
              rw [getLast?_append_singleton_mh, getLast?_append_singleton_mh] at hLastM
              injection hLastM with hCtorAppEq
              have hCtorFnEq :=
                (vExpr_apps_getAppArgs_mh _ _ (fun _ _ h => by cases h)).1.symm.trans
                ((congrArg VExpr.getAppFn hCtorAppEq).trans
                  (vExpr_apps_getAppArgs_mh _ _ (fun _ _ h => by cases h)).1)
              injection hCtorFnEq with hCtorNmEq _
              have hCtorConstEq : some (VConstant.mk decl'.uvars (decl'.ctorTypeExpr it' c')) =
                  some (VConstant.mk decl0.uvars (decl0.ctorTypeExpr (decl0.types[d0]'hd0) c0)) :=
                (hC' it' (by rw [hts']; exact List.mem_cons_self) c'
                  (by rw [hcs']; exact List.mem_cons_self)).symm.trans
                (by rw [hCtorNmEq]; exact hCtor0 c0 (by rw [hcs0]; exact List.mem_cons_self))
              injection hCtorConstEq with hCC; injection hCC with _ hCtorTyEq
              have hPF := (vExpr_foralls_inj_mh
                (vExpr_apps_ne_forallE_mh _ _ (fun _ _ h => by cases h))
                (vExpr_apps_ne_forallE_mh _ _ (fun _ _ h => by cases h)) hCtorTyEq).1
              have hFLenEq : c'.fields.length = c0.fields.length := by
                have := congrArg List.length hPF; simp only [List.length_append] at this
                unfold VInductDecl.numParams at hP'eq; omega
              exact ⟨decl', it', c', c0, hts', hcs', hNRS', hLE', hEtaOrig, hall',
                ⟨env0', hle', hdwf'⟩, hItNmEq.trans hname, hUvEq, hP'eq, hIdxNil', hts0, hcs0,
                hCtorNmEq, hFLenEq, hI' it' (by rw [hts']; exact List.mem_cons_self),
                hC' it' (by rw [hts']; exact List.mem_cons_self) c'
                  (by rw [hcs']; exact List.mem_cons_self)⟩

/-! ## 4. Shared Pure CIC ι-Reduction Core (`induct_iota_core`) -/

private theorem vIndexArgsWF_length_eq_mh {env : Spec.VEnv} {U P F : Nat} {Γ : List VExpr} :
    ∀ {prev args Js : List VExpr}, VIndexArgsWF env U P F Γ prev args Js → args.length = Js.length
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ hrest => congrArg Nat.succ (vIndexArgsWF_length_eq_mh hrest)

theorem isDefEqCastB_levelWF {InBound bud env oc}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : IsDefEqCastB InBound bud env oc U v Γ e1 e2 A) :
    e1.LevelWF U ∧ e2.LevelWF U := by
  induction h with
  | bvar _ => exact ⟨trivial, trivial⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | sortDF h1 h2 _ _ => exact ⟨h1, h2⟩
  | constDF _ _ _ hw1 hw2 _ _ => exact ⟨hw1, hw2⟩
  | appDF _ _ ihf iha => exact ⟨⟨ihf.1, iha.1⟩, ⟨ihf.2, iha.2⟩⟩
  | lamDF _ _ _ ihA ihb => exact ⟨⟨ihA.1, ihb.1⟩, ⟨ihA.2, ihb.2⟩⟩
  | forallEDF _ _ _ _ ihA ihB => exact ⟨⟨ihA.1, ihB.1⟩, ⟨ihA.2, ihB.2⟩⟩
  | defeq _ _ _ _ ihe => exact ihe
  | beta _ _ _ _ ihA ihb iha => exact ⟨⟨⟨ihA.1, ihb.1⟩, iha.1⟩, VExpr.levelWF_inst ihb.1 iha.1⟩
  | eta _ _ _ ihf ihA => exact ⟨⟨ihA.1, ⟨VExpr.levelWF_liftN ihf.1, trivial⟩⟩, ihf.1⟩
  | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | extra _ _ hw _ => exact ⟨VExpr.levelWF_instL _ hw, VExpr.levelWF_instL _ hw⟩
  | defeq_cast _ _ ih1 _ => exact ih1
  | ctx_conv _ _ _ _ ihe => exact ihe
  | lam_congr_dom _ _ _ ihA ihL => exact ⟨ihL.1, ⟨ihA.2, ihL.1.2⟩⟩
  | proj_coherence_prop => rename_i ihp1 ihp2; exact ⟨ihp1.1, ihp2.1⟩
  | proj_coherence_sort => rename_i ihp1 ihp2; exact ⟨ihp1.1, ihp2.1⟩
  | proj_coherence_eqTy => rename_i ihp1 ihp2; exact ⟨ihp1.1, ihp2.1⟩

private theorem induct_iota_peel_rec_mh {InBound bud env oc lkenv v}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hConst : DefEqsConstInvB bud env)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hSpine : WhnfRecSpineMetaCastB InBound bud env oc lkenv v)
    {U : Nat} {Γ : List VExpr} {decl : VInductDecl} {d : Nat}
    {hd : d < decl.types.length}
    {recUs' : List VLevel} {ps ms mns idxs : List VExpr} {maj A : VExpr}
    (hRecConst : env.constants (decl.types[d]'hd).name.mkRec =
      some ⟨decl.recUvars, decl.recTypeExpr d (decl.types[d]'hd)⟩)
    (hP : ps.length = decl.numParams) (hM : ms.length = decl.types.length)
    (hN : mns.length = decl.allCtors.length)
    (hI : idxs.length = (decl.types[d]'hd).indices.length)
    (hRecT : HasTypeCastB InBound bud env oc U v Γ
      (VExpr.apps (.const (decl.types[d]'hd).name.mkRec recUs') (ps ++ ms ++ mns ++ idxs ++ [maj]))
      A) :
    let it := decl.types[d]'hd
    let indUs := decl.indLvlsInRec.map (VLevel.inst recUs')
    let recTele := (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
      it.indices.mapIdx (fun j idx =>
        (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j) ++
      [VExpr.apps (.const it.name decl.indLvlsInRec)
        (VExpr.bvars decl.numParams
          (it.indices.length + decl.types.length + decl.allCtors.length) ++
         VExpr.bvars it.indices.length 0)]).map (·.instL recUs')
    recUs'.length = decl.recUvars ∧ (∀ l ∈ recUs', l.WF U) ∧
    bud.okConst it.name.mkRec (recUs'.map (VLevel.eval v)) ∧
    TeleTypedCastB InBound bud env oc U v Γ recTele (ps ++ ms ++ mns ++ idxs ++ [maj]) ∧
    HasTypeCastB InBound bud env oc U v Γ maj
      (VExpr.apps (.const it.name indUs) (ps ++ idxs)) := by
  intro it indUs recTele
  have hP' : ps.length = decl.params.length := hP
  have hI' : idxs.length = it.indices.length := hI
  obtain ⟨_, hRecHdT⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hRecT
  have hRecUsWf : ∀ l ∈ recUs', l.WF U := (isDefEqCastB_levelWF hRecHdT).1
  obtain ⟨rci, hrci, hRecUsLen, hOkRec⟩ := isDefEqCastB_const_inv hConst hRecHdT
  rw [hRecConst] at hrci; injection hrci with hrciEq; subst hrciEq
  have hRecConstT : HasTypeCastB InBound bud env oc U v Γ
      (.const it.name.mkRec recUs') ((decl.recTypeExpr d it).instL recUs') :=
    .constDF hRecConst hRecUsLen hRecUsLen hRecUsWf hRecUsWf (VLevel.listEquiv_refl _) hOkRec
  unfold VInductDecl.recTypeExpr at hRecConstT; rw [vExpr_foralls_instL] at hRecConstT
  let recCore := ps ++ ms ++ mns ++ idxs ++ [maj]
  have hLenRec : recCore.length = recTele.length := by
    simp only [recCore, recTele, List.length_append, List.length_map, List.length_mapIdx,
      List.length_cons, List.length_nil, VInductDecl.motiveTele, VInductDecl.minorTele]
    omega
  obtain ⟨hTTRec, _⟩ := isDefEqCastB_peel_foralls_of_piDom hcl happ hcur hSpine.pi_dom_transfer
    hLenRec hRecConstT hRecT
  obtain ⟨_, hGetRec⟩ := teleTyped_iff_getElem.mp hTTRec
  let majPos := decl.numParams + decl.types.length + decl.allCtors.length + it.indices.length
  have hMajPosDef : majPos =
      decl.params.length + decl.types.length + decl.allCtors.length + it.indices.length := rfl
  have hMajPosLt : majPos < recTele.length := by
    simp only [recTele, List.length_map, List.length_append, List.length_mapIdx, List.length_cons,
      List.length_nil, VInductDecl.motiveTele, VInductDecl.minorTele]; omega
  have hMajTy : HasTypeCastB InBound bud env oc U v Γ maj
      (VExpr.apps (.const it.name indUs) (ps ++ idxs)) := by
    have h0 := hGetRec majPos hMajPosLt
    have hArg : recCore[majPos]'(by rw [hLenRec]; exact hMajPosLt) = maj := by
      simp only [recCore, List.append_assoc]
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
        List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp [show majPos - ps.length - ms.length - mns.length - idxs.length = 0 by omega]
    have hTk : recCore.take majPos = ps ++ ms ++ mns ++ idxs := by
      simp only [recCore]
      rw [List.take_append_of_le_length (by simp only [List.length_append]; omega),
        List.take_of_length_le (by simp only [List.length_append]; omega)]
    have hPreLen : (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
        it.indices.mapIdx (fun j idx =>
          (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j)).length =
        majPos := by
      simp only [List.length_append, List.length_map, List.length_mapIdx, VInductDecl.motiveTele,
        VInductDecl.minorTele, hMajPosDef]
    have hEl : recTele[majPos]'hMajPosLt =
        (VExpr.apps (.const it.name decl.indLvlsInRec)
          (VExpr.bvars decl.numParams
            (it.indices.length + decl.types.length + decl.allCtors.length) ++
           VExpr.bvars it.indices.length 0)).instL recUs' := by
      simp only [recTele, List.getElem_map]
      rw [List.getElem_append_right (by omega)]; simp only [hPreLen, Nat.sub_self,
        List.getElem_cons_zero]
    rw [hArg, hTk, hEl, VExpr.instL_apps, VExpr.instL, vExpr_instList_apps, vExpr_instList_const,
      List.map_append, List.map_append] at h0
    have hbP : ((VExpr.bvars decl.numParams
        (it.indices.length + decl.types.length + decl.allCtors.length)).map
        (·.instL recUs')).map (·.instList (ps ++ ms ++ mns ++ idxs)) = ps := by
      rw [vExpr_bvars_map_instL_mh,
        vExpr_bvars_map_instList _ _ _ (by simp only [List.length_append]; omega)]
      rw [show (ps ++ ms ++ mns ++ idxs).length -
          (it.indices.length + decl.types.length + decl.allCtors.length) - decl.numParams = 0 by
        simp only [List.length_append]; omega, List.drop_zero, List.append_assoc,
        List.append_assoc, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
    have hbI : ((VExpr.bvars it.indices.length 0).map (·.instL recUs')).map
        (·.instList (ps ++ ms ++ mns ++ idxs)) = idxs := by
      rw [vExpr_bvars_map_instL_mh,
        vExpr_bvars_map_instList _ _ _ (by simp only [List.length_append]; omega)]
      rw [show (ps ++ ms ++ mns ++ idxs).length - 0 - it.indices.length =
          (ps ++ ms ++ mns).length by simp only [List.length_append]; omega,
        List.drop_append_of_le_length (Nat.le_refl _), List.drop_of_length_le (Nat.le_refl _),
        List.nil_append, List.take_of_length_le (by omega)]
    rw [hbP, hbI] at h0; exact h0
  exact ⟨hRecUsLen, hRecUsWf, hOkRec, hTTRec, hMajTy⟩

private theorem induct_iota_build_tele_mh {InBound bud env oc U v Γ}
    {decl : VInductDecl} {d ci : Nat} {hd : d < decl.types.length}
    {hci : ci < (decl.types[d]'hd).ctors.length}
    {recUs' : List VLevel} {ps ms mns idxs fsM : List VExpr} {maj : VExpr}
    (hRecUsLen : recUs'.length = decl.recUvars)
    (hP : ps.length = decl.numParams) (hM : ms.length = decl.types.length)
    (hN : mns.length = decl.allCtors.length)
    (hI : idxs.length = (decl.types[d]'hd).indices.length)
    (hFsM : fsM.length = ((decl.types[d]'hd).ctors[ci]'hci).fields.length)
    (hTTRec : TeleTypedCastB InBound bud env oc U v Γ
      ((decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
        (decl.types[d]'hd).indices.mapIdx (fun j idx =>
          (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j) ++
        [VExpr.apps (.const (decl.types[d]'hd).name decl.indLvlsInRec)
          (VExpr.bvars decl.numParams
            ((decl.types[d]'hd).indices.length + decl.types.length + decl.allCtors.length) ++
           VExpr.bvars (decl.types[d]'hd).indices.length 0)]).map (·.instL recUs'))
      (ps ++ ms ++ mns ++ idxs ++ [maj]))
    (hTTCtorInd : TeleTypedCastB InBound bud env oc U v Γ
      ((decl.params ++ ((decl.types[d]'hd).ctors[ci]'hci).fields).map
        (·.instL (decl.indLvlsInRec.map (VLevel.inst recUs'))))
      (ps ++ fsM)) :
    let vC := (decl.types[d]'hd).ctors[ci]'hci
    let iotaTele := (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
      vC.fields.mapIdx fun i fi =>
        (decl.shiftRec fi).liftN (decl.types.length + decl.allCtors.length) i).map (·.instL recUs')
    TeleTypedCastB InBound bud env oc U v Γ iotaTele (ps ++ ms ++ mns ++ fsM) := by
  intro vC iotaTele
  let it := decl.types[d]'hd
  let indUs := decl.indLvlsInRec.map (VLevel.inst recUs')
  have hShiftRec := (indLvlsInRec_map_inst decl hRecUsLen).2.1
  have hP' : ps.length = decl.params.length := hP
  have hI' : idxs.length = it.indices.length := hI
  have hFs' : fsM.length = vC.fields.length := hFsM
  obtain ⟨hLenRec, hGetRec⟩ := teleTyped_iff_getElem.mp hTTRec
  obtain ⟨_, hGetCtor⟩ := teleTyped_iff_getElem.mp hTTCtorInd
  have hPreLen : (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele).length =
      decl.numParams + decl.types.length + decl.allCtors.length := by
    simp only [List.length_append, List.length_map, VInductDecl.motiveTele, VInductDecl.minorTele,
      List.length_mapIdx, VInductDecl.numParams]
  have hMidLen : (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
      it.indices.mapIdx (fun j idx =>
        (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j)).length =
      decl.numParams + decl.types.length + decl.allCtors.length + it.indices.length := by
    simp only [List.length_append, List.length_mapIdx, hPreLen]
  refine teleTyped_iff_getElem.mpr ⟨by
    simp only [iotaTele, List.length_append, List.length_map, List.length_mapIdx, hPreLen]
    omega, fun i hi => ?_⟩
  by_cases hlt : i < decl.numParams + decl.types.length + decl.allCtors.length
  · have hiR : i < ((decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
        it.indices.mapIdx (fun j idx =>
          (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j) ++
        [VExpr.apps (.const it.name decl.indLvlsInRec)
          (VExpr.bvars decl.numParams
            (it.indices.length + decl.types.length + decl.allCtors.length) ++
           VExpr.bvars it.indices.length 0)]).map (·.instL recUs')).length := by
      simp only [List.length_map, List.length_append, List.length_cons, List.length_nil, hMidLen]
      omega
    have h0 := hGetRec i hiR
    have hlt3 : i < (ps ++ ms ++ mns).length := by simp only [List.length_append]; omega
    have hlt4 : i < (ps ++ ms ++ mns ++ idxs).length := by simp only [List.length_append]; omega
    have hArgEq : (ps ++ ms ++ mns ++ fsM)[i]'(by simp only [List.length_append]; omega) =
        (ps ++ ms ++ mns ++ idxs ++ [maj])[i]'(by rw [hLenRec]; exact hiR) := by
      have hL : (ps ++ ms ++ mns ++ fsM)[i]'(by simp only [List.length_append]; omega) =
          (ps ++ ms ++ mns)[i]'hlt3 := List.getElem_append_left hlt3
      have hR1 : (ps ++ ms ++ mns ++ idxs ++ [maj])[i]'(by rw [hLenRec]; exact hiR) =
          (ps ++ ms ++ mns ++ idxs)[i]'hlt4 := List.getElem_append_left hlt4
      have hR2 : (ps ++ ms ++ mns ++ idxs)[i]'hlt4 =
          (ps ++ ms ++ mns)[i]'hlt3 := List.getElem_append_left hlt3
      exact hL.trans (hR2.symm.trans hR1.symm)
    have hTkEq : (ps ++ ms ++ mns ++ fsM).take i = (ps ++ ms ++ mns ++ idxs ++ [maj]).take i := by
      have hL := List.take_append_of_le_length (l₁ := ps ++ ms ++ mns) (l₂ := fsM)
        (Nat.le_of_lt hlt3)
      have hR1 := List.take_append_of_le_length (l₁ := ps ++ ms ++ mns ++ idxs) (l₂ := [maj])
        (Nat.le_of_lt hlt4)
      have hR2 := List.take_append_of_le_length (l₁ := ps ++ ms ++ mns) (l₂ := idxs)
        (Nat.le_of_lt hlt3)
      exact hL.trans (hR2.symm.trans hR1.symm)
    have hElEq : iotaTele[i]'hi =
        ((decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
          it.indices.mapIdx (fun j idx =>
            (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j) ++
          [VExpr.apps (.const it.name decl.indLvlsInRec)
            (VExpr.bvars decl.numParams
              (it.indices.length + decl.types.length + decl.allCtors.length) ++
             VExpr.bvars it.indices.length 0)]).map (·.instL recUs'))[i]'hiR := by
      simp only [iotaTele, List.getElem_map]
      have hltP : i < (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele).length :=
        by omega
      have hltM : i < (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
          it.indices.mapIdx (fun j idx =>
            (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j)).length :=
        by omega
      have hL : (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
          vC.fields.mapIdx (fun i fi =>
            (decl.shiftRec fi).liftN (decl.types.length + decl.allCtors.length) i))[i]'(by
            simp only [iotaTele, List.length_map] at hi; exact hi) =
          (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele)[i]'hltP :=
        List.getElem_append_left hltP
      have hR1 : (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
          it.indices.mapIdx (fun j idx =>
            (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j) ++
          [VExpr.apps (.const it.name decl.indLvlsInRec)
            (VExpr.bvars decl.numParams
              (it.indices.length + decl.types.length + decl.allCtors.length) ++
             VExpr.bvars it.indices.length 0)])[i]'(by
            simp only [List.length_map] at hiR; exact hiR) =
          (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
          it.indices.mapIdx (fun j idx =>
            (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j))[i]'hltM :=
        List.getElem_append_left hltM
      have hR2 : (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
          it.indices.mapIdx (fun j idx =>
            (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j))[i]'hltM =
          (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele)[i]'hltP :=
        List.getElem_append_left hltP
      exact congrArg (VExpr.instL recUs') (hL.trans (hR2.symm.trans hR1.symm))
    rw [hArgEq, hTkEq, hElEq]; exact h0
  · let k := i - (decl.numParams + decl.types.length + decl.allCtors.length)
    have hk : k < vC.fields.length := by
      simp only [iotaTele, List.length_map, List.length_append, List.length_mapIdx, hPreLen] at hi
      omega
    have h0 := hGetCtor (decl.numParams + k) (by simp [VInductDecl.numParams]; omega)
    have hArgEq : (ps ++ ms ++ mns ++ fsM)[i]'(by simp only [List.length_append]; omega) =
        (ps ++ fsM)[decl.numParams + k]'(by simp only [List.length_append]; omega) := by
      rw [List.getElem_append_right (by simp only [List.length_append]; omega),
        List.getElem_append_right (by omega)]
      congr 1; simp only [List.length_append, k]; omega
    have hTkIota : (ps ++ ms ++ mns ++ fsM).take i = ps ++ (ms ++ mns) ++ fsM.take k := by
      rw [List.take_append, List.take_of_length_le (by simp only [List.length_append]; omega)]
      have hsub : i - (ps ++ ms ++ mns).length = k := by simp only [List.length_append, k]; omega
      rw [hsub]; simp only [List.append_assoc]
    have hTkCtor : (ps ++ fsM).take (decl.numParams + k) = ps ++ fsM.take k := by
      rw [List.take_append, List.take_of_length_le (by omega), hP, Nat.add_sub_cancel_left]
    have hElIota : iotaTele[i]'hi =
        (((vC.fields[k]'hk).instL indUs).liftN (ms ++ mns).length (fsM.take k).length) := by
      simp only [iotaTele, List.getElem_map]
      rw [List.getElem_append_right (by omega)]
      have hsub : i - (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele).length =
          k := by omega
      simp only [hsub, List.getElem_mapIdx]
      rw [VExpr.instL_liftN, hShiftRec]
      have h1 : decl.types.length + decl.allCtors.length = (ms ++ mns).length := by simp [hM, hN]
      have h2 : k = (fsM.take k).length := by simp [Nat.le_of_lt (by omega : k < fsM.length)]
      have hliftEq : ∀ a1 a2 e b1 b2, a1 = a2 → b1 = b2 →
          VExpr.liftN a1 e b1 = VExpr.liftN a2 e b2 := by
        intro a1 a2 e b1 b2 ha hb; subst ha; subst hb; rfl
      exact hliftEq _ _ _ _ _ h1 h2
    have hElCtor : ((decl.params ++ vC.fields).map (·.instL indUs))[decl.numParams + k]'(by
        simp [VInductDecl.numParams]; omega) = (vC.fields[k]'hk).instL indUs := by
      simp only [List.getElem_map]
      rw [List.getElem_append_right (by unfold VInductDecl.numParams; omega)]
      simp [VInductDecl.numParams]
    rw [hElCtor, hTkCtor] at h0
    rw [hArgEq, hElIota, hTkIota, vExpr_instList_liftN_skip]
    exact h0

private theorem induct_iota_beta_lhs_mh {InBound bud env oc lkenv v}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hSpine : WhnfRecSpineMetaCastB InBound bud env oc lkenv v)
    {U : Nat} {Γ : List VExpr} {decl : VInductDecl} {d ci : Nat}
    {hd : d < decl.types.length} {hci : ci < (decl.types[d]'hd).ctors.length}
    {recUs' : List VLevel} {ps ms mns fsM : List VExpr}
    (hAllDF : ∀ df ∈ decl.allDefEqs, env.defeqs df)
    (hIndBud : IndBudSyncedFor InBound bud env decl)
    (hRecUsLen : recUs'.length = decl.recUvars)
    (hRecUsWf : ∀ l ∈ recUs', l.WF U)
    (hOkRec : bud.okConst (decl.types[d]'hd).name.mkRec (recUs'.map (VLevel.eval v)))
    (hP : ps.length = decl.numParams) (hM : ms.length = decl.types.length)
    (hN : mns.length = decl.allCtors.length)
    (hFsM : fsM.length = ((decl.types[d]'hd).ctors[ci]'hci).fields.length)
    (hTTIota : TeleTypedCastB InBound bud env oc U v Γ
      ((decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
        ((decl.types[d]'hd).ctors[ci]'hci).fields.mapIdx fun i fi =>
          (decl.shiftRec fi).liftN (decl.types.length + decl.allCtors.length) i).map
        (·.instL recUs'))
      (ps ++ ms ++ mns ++ fsM)) :
    let it := decl.types[d]'hd
    let vC := it.ctors[ci]'hci
    let mi := decl.minorIdxOf d ci
    let indUs := decl.indLvlsInRec.map (VLevel.inst recUs')
    let ctorIdxsV := (vC.indices.map (·.instL indUs)).map (·.instList (ps ++ fsM))
    ∃ T0, IsDefEqCastB InBound bud env oc U v Γ
      (VExpr.apps (.const it.name.mkRec recUs')
        (ps ++ ms ++ mns ++ ctorIdxsV ++ [VExpr.apps (.const vC.name indUs) (ps ++ fsM)]))
      (VExpr.apps ((decl.mkRecRule mi vC).rhs.instL recUs') (ps ++ ms ++ mns ++ fsM)) T0 := by
  intro it vC mi indUs ctorIdxsV
  have hShiftRec := (indLvlsInRec_map_inst decl hRecUsLen).2.1
  have hFs' : fsM.length = vC.fields.length := hFsM
  let iotaDf := decl.mkIotaDefEq d mi it vC
  have hIotaMem : iotaDf ∈ decl.iotaDefEqs := mkIotaDefEq_mem_iotaDefEqs decl hd hci
  have hIotaDF : env.defeqs iotaDf := hAllDF iotaDf (by simp [VInductDecl.allDefEqs, hIotaMem])
  have hOkIota : bud.okDefEq iotaDf (recUs'.map (VLevel.eval v)) :=
    hIndBud.2.2.1 it (List.getElem_mem hd) iotaDf (by simp [hIotaMem]) _ hOkRec
  have hExtra : IsDefEqCastB InBound bud env oc U v Γ
      (iotaDf.lhs.instL recUs') (iotaDf.rhs.instL recUs') (iotaDf.type.instL recUs') :=
    .extra hIotaDF hRecUsLen hRecUsWf hOkIota
  let iotaTele := (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
    vC.fields.mapIdx fun i fi =>
      (decl.shiftRec fi).liftN (decl.types.length + decl.allCtors.length) i).map (·.instL recUs')
  have hTTIota' : TeleTypedCastB InBound bud env oc U v Γ iotaTele (ps ++ ms ++ mns ++ fsM) :=
    hTTIota
  have hExtraF : IsDefEqCastB InBound bud env oc U v Γ
      (iotaDf.lhs.instL recUs') (iotaDf.rhs.instL recUs')
      (VExpr.foralls iotaTele
        ((VExpr.apps
          (.bvar (vC.fields.length + decl.allCtors.length + (decl.types.length - 1 - d)))
          ((vC.indices.map fun idx =>
            (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length)
              vC.fields.length) ++
           [VExpr.apps (.const vC.name decl.indLvlsInRec)
             (VExpr.bvars decl.numParams
               (vC.fields.length + decl.allCtors.length + decl.types.length) ++
              VExpr.bvars vC.fields.length 0)])).instL recUs')) := by
    have h1 := hExtra
    unfold iotaDf VInductDecl.mkIotaDefEq at h1; dsimp only at h1
    rw [vExpr_foralls_instL] at h1; exact h1
  have hExtraApp := isDefEqCastB_apps_of_teleTyped hTTIota' hExtraF
  have hLhsT := IsDefEqCastB.trans hExtraApp (.symm hExtraApp)
  have hEqL : iotaDf.lhs.instL recUs' = VExpr.lams iotaTele
      ((VExpr.apps (.const it.name.mkRec (VLevel.params decl.recUvars))
        (VExpr.bvars decl.numParams
          (vC.fields.length + decl.allCtors.length + decl.types.length) ++
         VExpr.bvars decl.types.length (vC.fields.length + decl.allCtors.length) ++
         VExpr.bvars decl.allCtors.length vC.fields.length ++
         (vC.indices.map fun idx =>
           (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length)
             vC.fields.length) ++
         [VExpr.apps (.const vC.name decl.indLvlsInRec)
           (VExpr.bvars decl.numParams
             (vC.fields.length + decl.allCtors.length + decl.types.length) ++
            VExpr.bvars vC.fields.length 0)])).instL recUs') := by
    unfold iotaDf VInductDecl.mkIotaDefEq; exact vExpr_lams_instL recUs' _ _
  have hLenIota : (ps ++ ms ++ mns ++ fsM).length = iotaTele.length := by
    have hP' : ps.length = decl.params.length := hP
    simp only [iotaTele, List.length_map, List.length_append, List.length_mapIdx,
      VInductDecl.motiveTele, VInductDecl.minorTele]; omega
  have hBeta := isDefEqCastB_beta_lams_of_lamInv_piDom hcl happ hcur hSpine.lam_inv
    hSpine.pi_dom_transfer hLenIota (hEqL ▸ hLhsT)
  have hSimpBody : ((VExpr.apps (.const it.name.mkRec (VLevel.params decl.recUvars))
      (VExpr.bvars decl.numParams
        (vC.fields.length + decl.allCtors.length + decl.types.length) ++
       VExpr.bvars decl.types.length (vC.fields.length + decl.allCtors.length) ++
       VExpr.bvars decl.allCtors.length vC.fields.length ++
       (vC.indices.map fun idx =>
         (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length)
           vC.fields.length) ++
       [VExpr.apps (.const vC.name decl.indLvlsInRec)
         (VExpr.bvars decl.numParams
           (vC.fields.length + decl.allCtors.length + decl.types.length) ++
          VExpr.bvars vC.fields.length 0)])).instL recUs').instList (ps ++ ms ++ mns ++ fsM) =
      VExpr.apps (.const it.name.mkRec recUs')
        (ps ++ ms ++ mns ++ ctorIdxsV ++ [VExpr.apps (.const vC.name indUs) (ps ++ fsM)]) := by
    rw [VExpr.instL_apps, VExpr.instL, vExpr_instList_apps, vExpr_instList_const]
    have hLvR : (VLevel.params decl.recUvars).map (VLevel.inst recUs') = recUs' := by
      rw [← hRecUsLen]; exact params_map_inst_eq_self
    rw [hLvR]; congr 1
    simp only [List.map_append, List.map_cons, List.map_nil, vExpr_bvars_map_instL_mh]
    have hbP : (VExpr.bvars decl.numParams
        (vC.fields.length + decl.allCtors.length + decl.types.length)).map
        (·.instList (ps ++ ms ++ mns ++ fsM)) = ps := by
      rw [vExpr_bvars_map_instList _ _ _ (by simp [hP, hM, hN, hFs']; omega)]
      rw [show (ps ++ ms ++ mns ++ fsM).length -
          (vC.fields.length + decl.allCtors.length + decl.types.length) - decl.numParams = 0 by
        simp [hP, hM, hN, hFs']; omega, List.drop_zero, List.append_assoc, List.append_assoc,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hbM : (VExpr.bvars decl.types.length (vC.fields.length + decl.allCtors.length)).map
        (·.instList (ps ++ ms ++ mns ++ fsM)) = ms := by
      rw [vExpr_bvars_map_instList _ _ _ (by simp [hP, hM, hN, hFs']; omega)]
      rw [show (ps ++ ms ++ mns ++ fsM).length -
          (vC.fields.length + decl.allCtors.length) - decl.types.length = ps.length by
        simp [hP, hM, hN, hFs']; omega, List.append_assoc, List.append_assoc,
        List.drop_append_of_le_length (Nat.le_refl _), List.drop_of_length_le (Nat.le_refl _),
        List.nil_append, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
    have hbN : (VExpr.bvars decl.allCtors.length vC.fields.length).map
        (·.instList (ps ++ ms ++ mns ++ fsM)) = mns := by
      rw [vExpr_bvars_map_instList _ _ _ (by simp [hP, hM, hN, hFs']; omega)]
      rw [show (ps ++ ms ++ mns ++ fsM).length - vC.fields.length - decl.allCtors.length =
          (ps ++ ms).length by simp [hP, hM, hN, hFs']; omega, List.append_assoc,
        List.drop_append_of_le_length (Nat.le_refl _), List.drop_of_length_le (Nat.le_refl _),
        List.nil_append, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
    have hbF : (VExpr.bvars vC.fields.length 0).map (·.instList (ps ++ ms ++ mns ++ fsM)) =
        fsM := by
      rw [vExpr_bvars_map_instList _ _ _ (by simp [hP, hM, hN, hFs']; omega)]
      rw [show (ps ++ ms ++ mns ++ fsM).length - 0 - vC.fields.length =
          (ps ++ ms ++ mns).length by simp [hP, hM, hN, hFs']; omega,
        List.drop_append_of_le_length (Nat.le_refl _), List.drop_of_length_le (Nat.le_refl _),
        List.nil_append, List.take_of_length_le (by omega)]
    have hIdxsSimp : ((vC.indices.map fun idx =>
        (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length)
          vC.fields.length).map (·.instL recUs')).map (·.instList (ps ++ ms ++ mns ++ fsM)) =
        ctorIdxsV := by
      simp only [ctorIdxsV, List.map_map]
      apply List.map_congr_left; intro idx _
      dsimp only [Function.comp_apply]
      rw [VExpr.instL_liftN, hShiftRec,
        show decl.types.length + decl.allCtors.length = (ms ++ mns).length by simp [hM, hN],
        show vC.fields.length = fsM.length by omega,
        show ps ++ ms ++ mns ++ fsM = ps ++ (ms ++ mns) ++ fsM by simp [List.append_assoc],
        vExpr_instList_liftN_skip]
    have hCtorSimp : ((VExpr.apps (.const vC.name decl.indLvlsInRec)
        (VExpr.bvars decl.numParams
          (vC.fields.length + decl.allCtors.length + decl.types.length) ++
         VExpr.bvars vC.fields.length 0)).instL recUs').instList (ps ++ ms ++ mns ++ fsM) =
        VExpr.apps (.const vC.name indUs) (ps ++ fsM) := by
      rw [VExpr.instL_apps, VExpr.instL, vExpr_instList_apps, vExpr_instList_const,
        List.map_append, List.map_append, vExpr_bvars_map_instL_mh, vExpr_bvars_map_instL_mh,
        hbP, hbF]
    rw [hbP, hbM, hbN, hIdxsSimp, hCtorSimp]
  rw [hSimpBody, ← hEqL] at hBeta
  exact ⟨_, .trans (.symm hBeta) hExtraApp⟩

/-- Shared pure CIC ι-reduction core reducing a saturated recursor application
`I_d.rec.{recUs'} (ps ++ ms ++ mns ++ idxs ++ [maj])` when `maj ≡ c.{majUs'} majArgVs` directly
to `VExpr.apps ((decl.mkRecRule mi c).rhs.instL recUs') (ps ++ ms ++ mns ++ fields)` via
`IsDefEqCastB.extra` + `isDefEqCastB_beta_lams_of_lamInv_piDom` (**0** `BetaOneSoundCastB`!). -/
theorem induct_iota_core {InBound bud env oc lkenv v}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hConst : DefEqsConstInvB bud env)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hSpine : WhnfRecSpineMetaCastB InBound bud env oc lkenv v)
    {U : Nat} {Γ : List VExpr} {decl : VInductDecl} {d ci : Nat}
    {hd : d < decl.types.length} {hci : ci < (decl.types[d]'hd).ctors.length}
    {recUs' majUs' : List VLevel} {ps ms mns idxs majArgVs : List VExpr} {maj Tmaj A : VExpr}
    (hDeclWf : ∃ env0, env0.LE env ∧ decl.WF env0)
    (hAllDF : ∀ df ∈ decl.allDefEqs, env.defeqs df)
    (hIndConst : env.constants (decl.types[d]'hd).name =
      some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩)
    (hRecConst : env.constants (decl.types[d]'hd).name.mkRec =
      some ⟨decl.recUvars, decl.recTypeExpr d (decl.types[d]'hd)⟩)
    (hCtorConst : env.constants ((decl.types[d]'hd).ctors[ci]'hci).name =
      some ⟨decl.uvars, decl.ctorTypeExpr (decl.types[d]'hd) ((decl.types[d]'hd).ctors[ci]'hci)⟩)
    (hIndBud : IndBudSyncedFor InBound bud env decl)
    (hP : ps.length = decl.numParams) (hM : ms.length = decl.types.length)
    (hN : mns.length = decl.allCtors.length) (hI : idxs.length = (decl.types[d]'hd).indices.length)
    (hRecT : HasTypeCastB InBound bud env oc U v Γ
      (VExpr.apps (.const (decl.types[d]'hd).name.mkRec recUs') (ps ++ ms ++ mns ++ idxs ++ [maj]))
      A)
    (hMajEq : IsDefEqCastB InBound bud env oc U v Γ maj
      (VExpr.apps (.const ((decl.types[d]'hd).ctors[ci]'hci).name majUs') majArgVs) Tmaj) :
    let it := decl.types[d]'hd
    let vC := it.ctors[ci]'hci
    let mi := decl.minorIdxOf d ci
    majArgVs.length = decl.numParams + vC.fields.length ∧
    IsDefEqCastB InBound bud env oc U v Γ
      (VExpr.apps (.const it.name.mkRec recUs') (ps ++ ms ++ mns ++ idxs ++ [maj]))
      (VExpr.apps ((decl.mkRecRule mi vC).rhs.instL recUs')
        (ps ++ ms ++ mns ++ majArgVs.drop decl.numParams)) A := by
  intro it vC mi
  have hP' : ps.length = decl.params.length := hP
  have hI' : idxs.length = it.indices.length := hI
  obtain ⟨_, _, hdwf⟩ := hDeclWf
  have hCIdxLen : vC.indices.length = it.indices.length :=
    vIndexArgsWF_length_eq_mh (hdwf.ctors_wf it (List.getElem_mem hd) vC (List.getElem_mem hci)).2.2
  obtain ⟨hRecUsLen, hRecUsWf, hOkRec, hTTRec, hMajTy⟩ :=
    induct_iota_peel_rec_mh hcl happ hConst hcur hSpine hRecConst hP hM hN hI hRecT
  let indUs := decl.indLvlsInRec.map (VLevel.inst recUs')
  obtain ⟨hIndUsLen, _, hIndUsEval⟩ := indLvlsInRec_map_inst decl hRecUsLen
  have hIndUsWf : ∀ l ∈ indUs, l.WF U := fun l hl => by
    obtain ⟨l0, _, rfl⟩ := List.mem_map.mp hl; exact VLevel.inst_wf l0 hRecUsWf
  have hOkInd : bud.okConst it.name (indUs.map (VLevel.eval v)) := by
    rw [hIndUsEval]; exact (hIndBud.2.2.2.1 it (List.getElem_mem hd) _ hOkRec).2
  have hOkCtorInd : bud.okConst vC.name (indUs.map (VLevel.eval v)) :=
    hIndBud.1 it (List.getElem_mem hd) vC (List.getElem_mem hci) _ hOkInd
  have hMajEqI : IsDefEqCastB InBound bud env oc U v Γ maj
      (VExpr.apps (.const vC.name majUs') majArgVs)
      (VExpr.apps (.const it.name indUs) (ps ++ idxs)) := .defeq_cast hMajEq hMajTy
  have hCtorT : HasTypeCastB InBound bud env oc U v Γ
      (VExpr.apps (.const vC.name majUs') majArgVs)
      (VExpr.apps (.const it.name indUs) (ps ++ idxs)) := .trans (.symm hMajEqI) hMajEqI
  obtain ⟨_, hCtorHdT⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hCtorT
  have hMajUsWf : ∀ l ∈ majUs', l.WF U := (isDefEqCastB_levelWF hCtorHdT).1
  obtain ⟨cci, hcci, hMajUsLen0, hOkCtorMaj⟩ := isDefEqCastB_const_inv hConst hCtorHdT
  rw [hCtorConst] at hcci; injection hcci with hcciEq; subst hcciEq
  have hMajUsLen : majUs'.length = decl.uvars := hMajUsLen0
  have hCtorConstMaj : HasTypeCastB InBound bud env oc U v Γ
      (.const vC.name majUs') ((decl.ctorTypeExpr it vC).instL majUs') :=
    .constDF hCtorConst hMajUsLen hMajUsLen hMajUsWf hMajUsWf (VLevel.listEquiv_refl _) hOkCtorMaj
  unfold VInductDecl.ctorTypeExpr at hCtorConstMaj; rw [vExpr_foralls_instL] at hCtorConstMaj
  have hMajLenEq : majArgVs.length = decl.numParams + vC.fields.length := by
    by_cases heq : majArgVs.length = decl.numParams + vC.fields.length
    · exact heq
    · exfalso
      rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
      · have hlt' :
            majArgVs.length < ((decl.params ++ vC.fields).map (·.instL majUs')).length := by
          simp only [List.length_map, List.length_append]
          unfold VInductDecl.numParams at hlt; omega
        obtain ⟨D', R', hPiT⟩ := isDefEqCastB_peel_foralls_lt_of_piDom hcl happ hcur
          hSpine.pi_dom_transfer hlt' hCtorConstMaj hCtorT
        exact hSpine.pi_ind_disj ⟨decl, d, hd, rfl, hIndConst⟩ hPiT hCtorT
      · have hspM : majArgVs = majArgVs.take (decl.numParams + vC.fields.length) ++
            majArgVs.drop (decl.numParams + vC.fields.length) := (List.take_append_drop _ _).symm
        cases hdrop : majArgVs.drop (decl.numParams + vC.fields.length) with
        | nil => have := congrArg List.length hdrop; simp at this; omega
        | cons a0 rest0 =>
          rw [hspM, hdrop, VExpr.apps_append] at hCtorT
          obtain ⟨_, hApp0⟩ := isDefEqCastB_apps_head_inv hcl happ hcur
            (f := .app (VExpr.apps (.const vC.name majUs')
              (majArgVs.take (decl.numParams + vC.fields.length))) a0) (args := rest0) hCtorT
          obtain ⟨D', R', hPiT, _⟩ := isDefEqCastB_app_inv hcl happ hcur hApp0
          have hlenTake : (majArgVs.take (decl.numParams + vC.fields.length)).length =
              ((decl.params ++ vC.fields).map (·.instL majUs')).length := by
            simp only [List.length_take, List.length_map, List.length_append]
            unfold VInductDecl.numParams at hgt ⊢; omega
          obtain ⟨_, hIndRet⟩ := isDefEqCastB_peel_foralls_of_piDom hcl happ hcur
            hSpine.pi_dom_transfer hlenTake hCtorConstMaj hPiT
          rw [VExpr.instL_apps, VExpr.instL, vExpr_instList_apps, vExpr_instList_const] at hIndRet
          exact hSpine.pi_ind_disj ⟨decl, d, hd, rfl, hIndConst⟩ hPiT hIndRet
  obtain ⟨_, hCtorRetMaj⟩ := isDefEqCastB_peel_foralls_of_piDom hcl happ hcur
    hSpine.pi_dom_transfer (by simp [VInductDecl.numParams, hMajLenEq]) hCtorConstMaj hCtorT
  let psM := majArgVs.take decl.numParams
  let fsM := majArgVs.drop decl.numParams
  have hPsM : psM.length = decl.numParams := by simp [psM]; omega
  have hFsM : fsM.length = vC.fields.length := by simp [fsM]; omega
  have hMajSplit : majArgVs = psM ++ fsM := (List.take_append_drop _ _).symm
  have hCtorRetClean : HasTypeCastB InBound bud env oc U v Γ
      (VExpr.apps (.const vC.name majUs') majArgVs)
      (VExpr.apps (.const it.name majUs')
        (psM ++ (vC.indices.map (·.instL majUs')).map (·.instList majArgVs))) := by
    rw [VExpr.instL_apps, VExpr.instL, vExpr_instList_apps, vExpr_instList_const,
      List.map_append, List.map_append] at hCtorRetMaj
    have hLv : decl.indLvls.map (VLevel.inst majUs') = majUs' := by
      unfold VInductDecl.indLvls; rw [← hMajUsLen]; exact params_map_inst_eq_self
    have hbP : ((VExpr.bvars decl.numParams vC.fields.length).map (·.instL majUs')).map
        (·.instList majArgVs) = psM := by
      rw [vExpr_bvars_map_instL_mh, vExpr_bvars_map_instList _ _ _ (by omega)]
      simp [psM, show majArgVs.length - vC.fields.length - decl.numParams = 0 by omega]
    simpa [hLv, hbP] using hCtorRetMaj
  have hPsTyped : ∀ (i : Nat) (hi : i < ps.length),
      ∃ T, HasTypeCastB InBound bud env oc U v Γ (ps[i]'hi) T := by
    obtain ⟨hLenR, hGetR⟩ := teleTyped_iff_getElem.mp hTTRec
    intro i hi
    have hiR : i < ((decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
        it.indices.mapIdx (fun j idx =>
          (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j) ++
        [VExpr.apps (.const it.name decl.indLvlsInRec)
          (VExpr.bvars decl.numParams
            (it.indices.length + decl.types.length + decl.allCtors.length) ++
           VExpr.bvars it.indices.length 0)]).map (·.instL recUs')).length := by
      rw [← hLenR]; simp only [List.length_append]; omega
    have h0 := hGetR i hiR
    have hEqA : (ps ++ ms ++ mns ++ idxs ++ [maj])[i]'(by rw [hLenR]; exact hiR) = ps[i]'hi := by
      simp only [List.append_assoc]; exact List.getElem_append_left hi
    exact ⟨_, hEqA ▸ h0⟩
  have hIdxsTyped : ∀ (j : Nat) (hj : j < idxs.length),
      ∃ T, HasTypeCastB InBound bud env oc U v Γ (idxs[j]'hj) T := by
    obtain ⟨hLenR, hGetR⟩ := teleTyped_iff_getElem.mp hTTRec
    intro j hj
    let off := ps.length + ms.length + mns.length
    have hiR : off + j < ((decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
        it.indices.mapIdx (fun j idx =>
          (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j) ++
        [VExpr.apps (.const it.name decl.indLvlsInRec)
          (VExpr.bvars decl.numParams
            (it.indices.length + decl.types.length + decl.allCtors.length) ++
           VExpr.bvars it.indices.length 0)]).map (·.instL recUs')).length := by
      rw [← hLenR]; simp only [List.length_append, off]; omega
    have h0 := hGetR (off + j) hiR
    have hEqA : (ps ++ ms ++ mns ++ idxs ++ [maj])[off + j]'(by rw [hLenR]; exact hiR) =
        idxs[j]'hj := by
      have h1 : (ps ++ ms ++ mns ++ idxs ++ [maj])[off + j]'(by rw [hLenR]; exact hiR) =
          (ps ++ ms ++ mns ++ idxs)[off + j]'(by simp only [List.length_append, off]; omega) :=
        List.getElem_append_left (by simp only [List.length_append, off]; omega)
      rw [h1, List.getElem_append_right (by simp only [List.length_append, off]; omega)]
      congr 1; simp only [List.length_append, off]; omega
    exact ⟨_, hEqA ▸ h0⟩
  obtain ⟨hUsEq, hPsEq, _⟩ := hSpine.ind_inj hAllDF hIndConst hP hI hPsM
    (by simp [hCIdxLen]; rfl) hPsTyped hIdxsTyped hCtorT hCtorRetClean
  have hCtorConstEq : IsDefEqCastB InBound bud env oc U v Γ
      (.const vC.name majUs') (.const vC.name indUs) ((decl.ctorTypeExpr it vC).instL majUs') :=
    .constDF hCtorConst hMajUsLen hIndUsLen hMajUsWf hIndUsWf
      (VLevel.listEquiv_symm hUsEq) hOkCtorMaj
  have hCtor1 : IsDefEqCastB InBound bud env oc U v Γ
      (VExpr.apps (.const vC.name majUs') majArgVs)
      (VExpr.apps (.const vC.name indUs) majArgVs)
      (VExpr.apps (.const it.name indUs) (ps ++ idxs)) :=
    isDefEqCastB_apps_congr_fn hcl happ hcur hCtorConstEq hCtorT
  have hCtor1R : HasTypeCastB InBound bud env oc U v Γ
      (VExpr.apps (.const vC.name indUs) (psM ++ fsM))
      (VExpr.apps (.const it.name indUs) (ps ++ idxs)) := by
    rw [← hMajSplit]; exact .trans (.symm hCtor1) hCtor1
  have hCtor2 : IsDefEqCastB InBound bud env oc U v Γ
      (VExpr.apps (.const vC.name indUs) (psM ++ fsM))
      (VExpr.apps (.const vC.name indUs) (ps ++ fsM))
      (VExpr.apps (.const it.name indUs) (ps ++ idxs)) :=
    isDefEqCastB_apps_congr_args hcl happ hcur (by omega)
      (fun i hi => let ⟨Ta, h⟩ := hPsEq i (by omega); ⟨Ta, .symm h⟩) hCtor1R
  have hMajToCtor : IsDefEqCastB InBound bud env oc U v Γ maj
      (VExpr.apps (.const vC.name indUs) (ps ++ fsM))
      (VExpr.apps (.const it.name indUs) (ps ++ idxs)) :=
    .trans hMajEqI (.trans hCtor1 (by simpa [hMajSplit] using hCtor2))
  have hCtorIndT : HasTypeCastB InBound bud env oc U v Γ
      (VExpr.apps (.const vC.name indUs) (ps ++ fsM))
      (VExpr.apps (.const it.name indUs) (ps ++ idxs)) := .trans (.symm hMajToCtor) hMajToCtor
  have hCtorConstInd : HasTypeCastB InBound bud env oc U v Γ
      (.const vC.name indUs) ((decl.ctorTypeExpr it vC).instL indUs) :=
    .constDF hCtorConst hIndUsLen hIndUsLen hIndUsWf hIndUsWf (VLevel.listEquiv_refl _) hOkCtorInd
  unfold VInductDecl.ctorTypeExpr at hCtorConstInd; rw [vExpr_foralls_instL] at hCtorConstInd
  obtain ⟨hTTCtorInd, hCtorRetInd⟩ := isDefEqCastB_peel_foralls_of_piDom hcl happ hcur
    hSpine.pi_dom_transfer (by simp [VInductDecl.numParams, hP, hFsM]) hCtorConstInd hCtorIndT
  let ctorIdxsV := (vC.indices.map (·.instL indUs)).map (·.instList (ps ++ fsM))
  have hCtorRetIndClean : HasTypeCastB InBound bud env oc U v Γ
      (VExpr.apps (.const vC.name indUs) (ps ++ fsM))
      (VExpr.apps (.const it.name indUs) (ps ++ ctorIdxsV)) := by
    rw [VExpr.instL_apps, VExpr.instL, vExpr_instList_apps, vExpr_instList_const,
      List.map_append, List.map_append] at hCtorRetInd
    have hLv : decl.indLvls.map (VLevel.inst indUs) = indUs := by
      unfold VInductDecl.indLvls; rw [← hIndUsLen]; exact params_map_inst_eq_self
    have hbP : ((VExpr.bvars decl.numParams vC.fields.length).map (·.instL indUs)).map
        (·.instList (ps ++ fsM)) = ps := by
      rw [vExpr_bvars_map_instL_mh,
        vExpr_bvars_map_instList _ _ _ (by simp only [List.length_append]; omega)]
      rw [show (ps ++ fsM).length - vC.fields.length - decl.numParams = 0 by
          simp only [List.length_append]; omega,
        List.drop_zero, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    simpa [ctorIdxsV, hLv, hbP] using hCtorRetInd
  obtain ⟨_, _, hIdxsEq⟩ := hSpine.ind_inj hAllDF hIndConst hP hI hP
    (by simp [ctorIdxsV, hCIdxLen]; rfl) hPsTyped hIdxsTyped hCtorIndT hCtorRetIndClean
  have hStepIdxs : IsDefEqCastB InBound bud env oc U v Γ
      (VExpr.apps (.const it.name.mkRec recUs') (ps ++ ms ++ mns ++ idxs ++ [maj]))
      (VExpr.apps (.const it.name.mkRec recUs') (ps ++ ms ++ mns ++ ctorIdxsV ++ [maj])) A := by
    have hLenIdxs : idxs.length = ctorIdxsV.length := by
      simp only [ctorIdxsV, List.length_map, hCIdxLen, hI']
    have h1 := isDefEqCastB_apps_congr_args hcl happ hcur
      (f := VExpr.apps (.const it.name.mkRec recUs') (ps ++ ms ++ mns)) (suf := [maj])
      hLenIdxs hIdxsEq (by simpa [VExpr.apps_append, List.append_assoc] using hRecT)
    simpa [VExpr.apps_append, List.append_assoc] using h1
  have hRecT2 : HasTypeCastB InBound bud env oc U v Γ
      (VExpr.apps (.const it.name.mkRec recUs') (ps ++ ms ++ mns ++ ctorIdxsV ++ [maj])) A :=
    .trans (.symm hStepIdxs) hStepIdxs
  have hStepMaj : IsDefEqCastB InBound bud env oc U v Γ
      (VExpr.apps (.const it.name.mkRec recUs') (ps ++ ms ++ mns ++ ctorIdxsV ++ [maj]))
      (VExpr.apps (.const it.name.mkRec recUs')
        (ps ++ ms ++ mns ++ ctorIdxsV ++ [VExpr.apps (.const vC.name indUs) (ps ++ fsM)])) A :=
    isDefEqCastB_apps_congr_arg hcl happ hcur hMajToCtor (suf := []) hRecT2
  have hTTIota := induct_iota_build_tele_mh hRecUsLen hP hM hN hI hFsM hTTRec hTTCtorInd
  obtain ⟨_, hRed⟩ := induct_iota_beta_lhs_mh hcl happ hcur hSpine hAllDF hIndBud hRecUsLen
    hRecUsWf hOkRec hP hM hN hFsM hTTIota
  exact ⟨hMajLenEq, .trans hStepIdxs (.trans hStepMaj
    (.defeq_cast hRed (.trans (.symm hStepMaj) hStepMaj)))⟩

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 isDefEqCastB_lift_closed0
#assert_std3 vExpr_closedN_trNatLit
#assert_std3 vExpr_levelWF_trNatLit
#assert_std3 vExpr_closedN_vBoolCtor
#assert_std3 vExpr_levelWF_vBoolCtor
#assert_std3 isDefEqCastB_apps_congr_fn
#assert_std3 isDefEqCastB_apps_congr_arg
#assert_std3 isDefEqCastB_apps_congr_args
#assert_std3 teleTyped_iff_getElem
#assert_std3 vTelescopeCastB_of_lams_lamInv
#assert_std3 isDefEqCastB_beta_lams_of_lamInv_piDom
#assert_std3 vExpr_instList_liftN_skip
#assert_std3 params_map_inst_eq_self
#assert_std3 indLvlsInRec_map_inst
#assert_std3 mkStructProjs_length
#assert_std3 mkStructProjs_instL
#assert_std3 mkStructProjs_instList
#assert_std3 ctorFields_closedN
#assert_std3 wfStd3CastB_quot_inBound
#assert_std3 mkIotaDefEq_mem_iotaDefEqs
#assert_std3 wfStd3CastB_defeq_origin
#assert_std3 kDefEq_forces_decl0_k
#assert_std3 structEtaDefEq_forces_decl0_eta
#assert_std3 isDefEqCastB_levelWF
#assert_std3 induct_iota_core

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecHelpers
