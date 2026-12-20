/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.WnfTactics
public import LeanQbe.T.Logic.C0Grind
public import LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacyBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveInv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitnessHelpers
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaWitnessHelpers
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 10-Decl `bs_kissat` WF8, Inversion, & Struct Certificates (`UnivMetaStructEtaWitnessInv`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) companion shard to
`UnivMetaStructEtaWitness.lean`:
1. **`envKissat10_wf8_cert`**: lifts `WFStd3CastB7` (`envKissat9`) via
   `wfStd3CastB7_to_wfStd3CastB8` + Step-10 `.thm` tightening to verbatim
   `WFStd3CastB InBound8 budKissat10 budKissat10 envKissat10 ocKissat6`!
2. **`envKissat10_consts_and_recs_cert`**: concrete lookups for all 10 declarations + 5 recursors.
3. **`envKissat10_allInv_cert`**: discharges ALL 7 defeq-inversion invariants
   (`DefEqs{Pi,App,Const,Sort,Lam}InvCastB`, `DefEqsLamInv13`, `DefnConstImpliesDefEqB`) across
   ALL 10/10 declarations of `envKissat10`.
4. **`kissat10_structs_in_env_cert`**: `IsNonRec1FieldStructInEnv` (including `structEta` and
   `projRed`) for BOTH `String` AND `ByteArray` in `envKissat10`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaWitnessInv

open scoped LeanQbe.T.BvHom
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitnessHelpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaProj
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaKissatStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaWitnessHelpers

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaStructEtaWitnessInv leaked arch imports: {arch.toList}"

private def vNameRootI : VName → Option (List UInt8)
  | .anonymous => none
  | .str .anonymous s => some s
  | .str p _ => vNameRootI p
  | .num p _ => vNameRootI p

private theorem toUTF8_ne_of_str_ne_i {a b : String} (h : a ≠ b) :
    a.toUTF8.toList ≠ b.toUTF8.toList := fun heq =>
  VName.mkStr1_ne_of_ne h (congrArg (VName.str .anonymous) heq)

private theorem vName_ne_of_root_i {a b : VName} {ra rb : String}
    (ha : vNameRootI a = some ra.toUTF8.toList)
    (hb : vNameRootI b = some rb.toUTF8.toList) (hne : ra ≠ rb) : a ≠ b := by
  intro h; subst h; rw [ha] at hb; injection hb with hs
  exact toUTF8_ne_of_str_ne_i hne hs

private theorem beq_root_true_i {a : VName} {r : String}
    (ha : vNameRootI a = some r.toUTF8.toList) : (vNameRootI a == some r.toUTF8.toList) = true := by
  rw [ha]; exact beq_self_eq_true _

private theorem beq_root_false_i {a : VName} {ra rb : String}
    (ha : vNameRootI a = some ra.toUTF8.toList) (hne : ra ≠ rb) :
    (vNameRootI a == some rb.toUTF8.toList) = false :=
  beq_false_of_ne (fun h => toUTF8_ne_of_str_ne_i hne (Option.some.inj (ha.symm.trans h)))

private theorem root_false_i : ∀ nm ∈ vFalseDecl.allDeclaredNames,
    vNameRootI nm = some "False".toUTF8.toList := by
  intro nm hm; simp [vFalseDecl, VInductDecl.allDeclaredNames] at hm
  rcases hm with rfl | rfl <;> rfl

private theorem root_nat_i : ∀ nm ∈ vNatDecl.allDeclaredNames,
    vNameRootI nm = some "Nat".toUTF8.toList := by
  intro nm hm
  simp [vNatDecl, VInductDecl.allDeclaredNames, vNameNat, vNameNatZero, vNameNatSucc] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> rfl

private theorem root_str_i : ∀ nm ∈ vStringDeclKw.allDeclaredNames,
    vNameRootI nm = some "String".toUTF8.toList := by
  intro nm hm
  simp [vStringDeclKw, VInductDecl.allDeclaredNames, vNameString] at hm
  rcases hm with rfl | rfl | rfl <;> rfl

private theorem root_ba_i : ∀ nm ∈ vByteArrayDeclKw.allDeclaredNames,
    vNameRootI nm = some "ByteArray".toUTF8.toList := by
  intro nm hm
  simp [vByteArrayDeclKw, VInductDecl.allDeclaredNames] at hm
  rcases hm with rfl | rfl | rfl <;> rfl

private theorem root_eq_i : ∀ nm ∈ vEqDecl.allDeclaredNames,
    vNameRootI nm = some "Eq".toUTF8.toList := by
  intro nm hm
  simp [vEqDecl, VInductDecl.allDeclaredNames, vNameEq, vNameEqRefl] at hm
  rcases hm with rfl | rfl | rfl <;> rfl

private theorem root_wp_i : ∀ nm ∈ vNativeBinWpDeclK.allDeclaredNames,
    vNameRootI nm = some "NativeBinWp".toUTF8.toList := by
  intro nm hm
  simp [vNativeBinWpDeclK, vNativeBinWpDecl, VInductDecl.allDeclaredNames,
    vNameNativeBinWpW, vNameNativeBinWpCtorW] at hm
  rcases hm with rfl | rfl | rfl <;> rfl

private theorem not_mem_decl_of_root_i {nm : VName} {decl : VInductDecl} {ra rb : String}
    (ha : vNameRootI nm = some ra.toUTF8.toList)
    (hb : ∀ x ∈ decl.allDeclaredNames, vNameRootI x = some rb.toUTF8.toList)
    (hne : ra ≠ rb) : nm ∉ decl.allDeclaredNames :=
  fun hm => vName_ne_of_root_i ha (hb nm hm) hne rfl

private theorem addDefEqList_constants_i :
    ∀ (ds : List VDefEq) (e : Spec.VEnv), (e.addDefEqList ds).constants = e.constants
  | [], _ => rfl
  | _ :: _, _ => rfl

private theorem addInduct_lookup_not_mem_i {decl : VInductDecl} {env : Spec.VEnv} {nm : VName}
    (hnot : nm ∉ decl.allDeclaredNames) :
    (decl.addInduct env).constants nm = env.constants nm :=
  addInduct_lookup_old hnot

private theorem addInduct_rec_lookup_single_i (decl : VInductDecl) (env : Spec.VEnv)
    (it : VInductType) (ht : decl.types = [it]) :
    (decl.addInduct env).constants it.name.mkRec = some ⟨decl.recUvars, decl.recTypeExpr 0 it⟩ := by
  unfold VInductDecl.addInduct
  rw [addDefEqList_constants_i, VInductDecl.addRecs, ht]
  simp [VInductDecl.addRecs.go, Spec.VEnv.addConstRaw]

private theorem addInductBudget_okConst_other_i {InBoundInd : Nat → Prop} {bud : VBudget}
    {decl : VInductDecl} {okInd : List Nat → Prop} {nm : VName} {us : List Nat}
    (hnot : nm ∉ decl.allDeclaredNames) :
    (addInductBudget (InBound := InBoundInd) bud decl okInd).okConst nm us ↔ bud.okConst nm us := by
  have c1 : decl.indNames.contains nm = false := by
    cases h : decl.indNames.contains nm; · rfl
    · exact False.elim (hnot (List.mem_append_left _
        (List.mem_append_left _ (List.elem_iff.mp h))))
  have c2 : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains nm = false := by
    cases h : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains nm; · rfl
    · exact False.elim (hnot (List.mem_append_left _
        (List.mem_append_right _ (List.elem_iff.mp h))))
  have c3 : (decl.types.map fun it => it.name.mkRec).contains nm = false := by
    cases h : (decl.types.map fun it => it.name.mkRec).contains nm; · rfl
    · exact False.elim (hnot (List.mem_append_right _ (List.elem_iff.mp h)))
  dsimp only [addInductBudget]; rw [c1, c2, c3]; rfl

private theorem addInductBudget_okConst_rec_single_i {InBoundInd : Nat → Prop} {bud : VBudget}
    {decl : VInductDecl} {okInd : List Nat → Prop} {it : VInductType} {us : List Nat}
    (ht : decl.types = [it]) (hni : it.name.mkRec ≠ it.name)
    (hnc : ∀ c ∈ it.ctors, it.name.mkRec ≠ c.name) :
    (addInductBudget (InBound := InBoundInd) bud decl okInd).okConst it.name.mkRec us ↔
      okInd (usIndOfRec decl us) ∧ InBoundInd (elimUnivOfRec decl us) := by
  have c1 : decl.indNames.contains it.name.mkRec = false := by
    simp [VInductDecl.indNames, ht, hni]
  have c2 : (decl.types.flatMap fun t => t.ctors.map VInductCtor.name).contains
      it.name.mkRec = false := by
    cases h : (decl.types.flatMap fun t => t.ctors.map VInductCtor.name).contains it.name.mkRec
    · rfl
    · have hm := List.elem_iff.mp h
      rw [ht] at hm; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_map] at hm
      obtain ⟨c, hc, heq⟩ := hm; exact False.elim (hnc c hc heq.symm)
  have c3 : (decl.types.map fun t => t.name.mkRec).contains it.name.mkRec = true := by
    simp [ht]
  dsimp only [addInductBudget]; rw [c1, c2, c3]; simp

private theorem app_const_trNatLit_wf_i (c : VName) (n : Nat) :
    (VExpr.app (.const c []) (trNatLit n)).WF 0 0 :=
  ⟨⟨by simp [VExpr.LevelWF], (trNatLit_wf 0 0 n).1⟩, ⟨trivial, (trNatLit_wf 0 0 n).2⟩⟩

private theorem addInduct_defeqs_iff_i (decl : VInductDecl) (env : Spec.VEnv) (df : VDefEq) :
    (decl.addInduct env).defeqs df ↔ env.defeqs df ∨ df ∈ decl.allDefEqs := by
  unfold VInductDecl.addInduct
  have hL : ∀ (ds : List VDefEq) (e0 : Spec.VEnv),
      (e0.addDefEqList ds).defeqs df ↔ e0.defeqs df ∨ df ∈ ds := by
    intro ds; induction ds with
    | nil => intro e0; simp [Spec.VEnv.addDefEqList]
    | cons d rest ih =>
      intro e0
      simp only [Spec.VEnv.addDefEqList, List.mem_cons]
  rw [hL, addInduct_prefix_defeqs]

private theorem envKissat10_defeqs_cases_i {df : VDefEq} (hd : envKissat10.defeqs df) :
    df = vBvSolveRcDfK ∨ df = vEvalNativeBinRcDfK ∨
    df ∈ vNativeBinWpDeclK.allDefEqs ∨ df ∈ vEqDecl.allDefEqs ∨
    df ∈ vByteArrayDeclKw.allDefEqs ∨ df = vUInt64DfW ∨
    df ∈ vStringDeclKw.allDefEqs ∨ df ∈ vNatDecl.allDefEqs := by
  change envKissat9.defeqs df at hd
  rcases hd with h8 | rfl
  · change envKissat8.defeqs df at h8
    rcases h8 with h7 | rfl
    · change envKissat7.defeqs df at h7
      rw [envKissat7, addInduct_defeqs_iff_i] at h7
      rcases h7 with h6 | hWp
      · rw [envKissat6, addInduct_defeqs_iff_i] at h6
        rcases h6 with h5 | hEq
        · rw [envKissat5, addInduct_defeqs_iff_i] at h5
          rcases h5 with h4 | hBA
          · change envKissat4.defeqs df at h4
            rcases h4 with h3 | rfl
            · change envKissat3.defeqs df at h3
              rw [envKissat3, addInduct_defeqs_iff_i] at h3
              rcases h3 with h2 | hStr
              · rw [envKissat2, addInduct_defeqs_iff_i] at h2
                rcases h2 with h1 | hNat
                · rw [envKissat1, addInduct_defeqs_iff_i] at h1
                  rcases h1 with h0 | hF
                  · exact False.elim h0
                  · exact False.elim (List.not_mem_nil hF)
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hNat))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hStr))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBA))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hEq)))
      · exact Or.inr (Or.inr (Or.inl hWp))
    · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl

private theorem budKissat10_okConst_iff_i {nm : VName} {r : String} {us : List Nat}
    (hrt : vNameRootI nm = some r.toUTF8.toList) :
    (r ≠ "kissat_unsat_ok" → r ≠ "bvSolveRc" →
     r ≠ "evalNativeBinRc" → r ≠ "NativeBinWp" →
     (budKissat10.okConst nm us ↔ budKissat6.okConst nm us)) ∧
    (r = "Nat" → (budKissat10.okConst nm us ↔ budKissat2.okConst nm us)) ∧
    (r = "String" → (budKissat10.okConst nm us ↔ budKissat3.okConst nm us)) ∧
    (r = "ByteArray" → (budKissat10.okConst nm us ↔ budKissat5.okConst nm us)) ∧
    (r = "Eq" → (budKissat10.okConst nm us ↔ budKissat6.okConst nm us)) ∧
    (r = "NativeBinWp" → (budKissat10.okConst nm us ↔ budKissat7.okConst nm us)) := by
  have h10 : r ≠ "kissat_unsat_ok" →
      (budKissat10.okConst nm us ↔ budKissat9.okConst nm us) := fun h => by
    have hne : nm ≠ vNameKissatUnsatOkW := vName_ne_of_root_i hrt rfl h
    dsimp only [budKissat10, budAddConst]; rw [ite_eq_right hne]
  have h9 : r ≠ "bvSolveRc" →
      (budKissat9.okConst nm us ↔ budKissat8.okConst nm us) := fun h => by
    have hne : nm ≠ vNameBvSolveRcW := vName_ne_of_root_i hrt rfl h
    dsimp only [budKissat9, budAddDefn]; rw [ite_eq_right hne]
  have h8 : r ≠ "evalNativeBinRc" →
      (budKissat8.okConst nm us ↔ budKissat7.okConst nm us) := fun h => by
    have hne : nm ≠ vNameEvalNativeBinRcW := vName_ne_of_root_i hrt rfl h
    dsimp only [budKissat8, budAddDefn]; rw [ite_eq_right hne]
  have h7 : r ≠ "NativeBinWp" →
      (budKissat7.okConst nm us ↔ budKissat6.okConst nm us) := fun h =>
    addInductBudget_okConst_other_i (not_mem_decl_of_root_i hrt root_wp_i h)
  have h6 : r ≠ "Eq" →
      (budKissat6.okConst nm us ↔ budKissat5.okConst nm us) := fun h =>
    addInductBudget_okConst_other_i (not_mem_decl_of_root_i hrt root_eq_i h)
  have h5 : r ≠ "ByteArray" →
      (budKissat5.okConst nm us ↔ budKissat4.okConst nm us) := fun h =>
    addInductBudget_okConst_other_i (not_mem_decl_of_root_i hrt root_ba_i h)
  have h4 : r ≠ "UInt64" →
      (budKissat4.okConst nm us ↔ budKissat3.okConst nm us) := fun h => by
    have hne : nm ≠ vNameUInt64W := vName_ne_of_root_i hrt rfl h
    dsimp only [budKissat4, budAddDefn]; rw [ite_eq_right hne]
  have h3 : r ≠ "String" →
      (budKissat3.okConst nm us ↔ budKissat2.okConst nm us) := fun h =>
    addInductBudget_okConst_other_i (not_mem_decl_of_root_i hrt root_str_i h)
  refine ⟨fun a b c d => (h10 a).trans ((h9 b).trans ((h8 c).trans (h7 d))),
    fun hr => by
      subst hr
      exact (h10 (by decide)).trans ((h9 (by decide)).trans ((h8 (by decide)).trans
        ((h7 (by decide)).trans ((h6 (by decide)).trans ((h5 (by decide)).trans
          ((h4 (by decide)).trans (h3 (by decide)))))))),
    fun hr => by
      subst hr
      exact (h10 (by decide)).trans ((h9 (by decide)).trans ((h8 (by decide)).trans
        ((h7 (by decide)).trans ((h6 (by decide)).trans ((h5 (by decide)).trans
          (h4 (by decide))))))),
    fun hr => by
      subst hr
      exact (h10 (by decide)).trans ((h9 (by decide)).trans ((h8 (by decide)).trans
        ((h7 (by decide)).trans (h6 (by decide))))),
    fun hr => by
      subst hr
      exact (h10 (by decide)).trans ((h9 (by decide)).trans ((h8 (by decide)).trans
        (h7 (by decide)))),
    fun hr => by
      subst hr
      exact (h10 (by decide)).trans ((h9 (by decide)).trans (h8 (by decide)))⟩

private theorem envKissat10_const_lift_i {nm : VName} {r : String}
    (hrt : vNameRootI nm = some r.toUTF8.toList) :
    (r ≠ "kissat_unsat_ok" → r ≠ "bvSolveRc" →
     r ≠ "evalNativeBinRc" → r ≠ "NativeBinWp" →
     envKissat10.constants nm = envKissat6.constants nm) ∧
    (r = "Nat" → envKissat10.constants nm = envKissat2.constants nm) ∧
    (r = "String" → envKissat10.constants nm = envKissat3.constants nm) ∧
    (r = "ByteArray" → envKissat10.constants nm = envKissat5.constants nm) ∧
    (r = "Eq" → envKissat10.constants nm = envKissat6.constants nm) ∧
    (r = "NativeBinWp" → envKissat10.constants nm = envKissat7.constants nm) := by
  have h10 : r ≠ "kissat_unsat_ok" →
      envKissat10.constants nm = envKissat9.constants nm := fun h => by
    have hne : nm ≠ vNameKissatUnsatOkW := vName_ne_of_root_i hrt rfl h
    simp [envKissat10, Spec.VEnv.addConstRaw, hne]
  have h9 : r ≠ "bvSolveRc" →
      envKissat9.constants nm = envKissat8.constants nm := fun h => by
    have hne : nm ≠ vNameBvSolveRcW := vName_ne_of_root_i hrt rfl h
    simp [envKissat9, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne]
  have h8 : r ≠ "evalNativeBinRc" →
      envKissat8.constants nm = envKissat7.constants nm := fun h => by
    have hne : nm ≠ vNameEvalNativeBinRcW := vName_ne_of_root_i hrt rfl h
    simp [envKissat8, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne]
  have h7 : r ≠ "NativeBinWp" →
      envKissat7.constants nm = envKissat6.constants nm := fun h =>
    addInduct_lookup_not_mem_i (not_mem_decl_of_root_i hrt root_wp_i h)
  have h6 : r ≠ "Eq" →
      envKissat6.constants nm = envKissat5.constants nm := fun h =>
    addInduct_lookup_not_mem_i (not_mem_decl_of_root_i hrt root_eq_i h)
  have h5 : r ≠ "ByteArray" →
      envKissat5.constants nm = envKissat4.constants nm := fun h =>
    addInduct_lookup_not_mem_i (not_mem_decl_of_root_i hrt root_ba_i h)
  have h4 : r ≠ "UInt64" →
      envKissat4.constants nm = envKissat3.constants nm := fun h => by
    have hne : nm ≠ vNameUInt64W := vName_ne_of_root_i hrt rfl h
    simp [envKissat4, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne]
  have h3 : r ≠ "String" →
      envKissat3.constants nm = envKissat2.constants nm := fun h =>
    addInduct_lookup_not_mem_i (not_mem_decl_of_root_i hrt root_str_i h)
  refine ⟨fun a b c d => (h10 a).trans ((h9 b).trans ((h8 c).trans (h7 d))),
    fun hr => by
      subst hr
      exact (h10 (by decide)).trans ((h9 (by decide)).trans ((h8 (by decide)).trans
        ((h7 (by decide)).trans ((h6 (by decide)).trans ((h5 (by decide)).trans
          ((h4 (by decide)).trans (h3 (by decide)))))))),
    fun hr => by
      subst hr
      exact (h10 (by decide)).trans ((h9 (by decide)).trans ((h8 (by decide)).trans
        ((h7 (by decide)).trans ((h6 (by decide)).trans ((h5 (by decide)).trans
          (h4 (by decide))))))),
    fun hr => by
      subst hr
      exact (h10 (by decide)).trans ((h9 (by decide)).trans ((h8 (by decide)).trans
        ((h7 (by decide)).trans (h6 (by decide))))),
    fun hr => by
      subst hr
      exact (h10 (by decide)).trans ((h9 (by decide)).trans ((h8 (by decide)).trans
        (h7 (by decide)))),
    fun hr => by
      subst hr
      exact (h10 (by decide)).trans ((h9 (by decide)).trans (h8 (by decide)))⟩

private theorem const_lhs_not_mem_allDefEqs_i {df : VDefEq} {c : VName} {ls : List VLevel}
    (hl : df.lhs = .const c ls) (d : VInductDecl) : df ∉ d.allDefEqs := by
  intro hm
  obtain ⟨ha, hb⟩ := const_lhs_not_in_induct_defeqs hl d
  simp only [VInductDecl.allDefEqs, List.mem_append] at hm
  rcases hm with (((h | h) | h) | h) | h
  · exact ha (Or.inl h)
  · exact ha (Or.inr h)
  · exact hb (Or.inl h)
  · exact hb (Or.inr (Or.inl h))
  · exact hb (Or.inr (Or.inr h))

public section

/-! ## 1. Verbatim `WFStd3CastB InBound8` Certificate on All 10/10 Declarations -/

/-- **Complete 10-Declaration Verbatim `WFStd3CastB InBound8` Certificate** (`<= std3`, `0`
`OmegaInaccessible`!): lifts `WFStd3CastB7` (`envKissat9`) via `wfStd3CastB7_to_wfStd3CastB8` and
tightens back to `budKissat10` on Step 10 (`kissat_unsat_ok` `.thm`)! -/
theorem envKissat10_wf8_cert :
    WFStd3CastB InBound8 budKissat10 budKissat10 envKissat10 ocKissat6 := by
  obtain ⟨_, _, hWF9, _, hWpWFB, _, _, _, ⟨hEvFr, _⟩, ⟨hBvFr, _⟩, ⟨hOkFr, hOkTyH, hOkT10⟩⟩ :=
    envKissat10_wf7_cert
  obtain ⟨_, _, _, hZ6, hS6, _, _, hU64_6, _, _, _, _, hEqR6, _⟩ := envKissat6_prefix_cert
  obtain ⟨budSub8, bud8, hSubLE, hBudLE, hwf8⟩ := wfStd3CastB7_to_wfStd3CastB8 hWF9
  have hLe69 : envKissat6.LE envKissat9 :=
    Spec.VEnv.le_trans (VInductDecl.le_addInduct hWpWFB.wf)
      (Spec.VEnv.le_trans
        (Spec.VEnv.le_trans (Spec.VEnv.le_addConstRaw hEvFr) (Spec.VEnv.le_addDefEq _ _))
        (Spec.VEnv.le_trans (Spec.VEnv.le_addConstRaw hBvFr) (Spec.VEnv.le_addDefEq _ _)))
  have hZ9 : (envKissat9.constants vNameNatZero).isNone = false := by
    rw [hLe69.1 _ _ hZ6]; rfl
  have hS9 : (envKissat9.constants vNameNatSucc).isNone = false := by
    rw [hLe69.1 _ _ hS6]; rfl
  have hSymWf : eSymK.WF 0 0 := app_const_trNatLit_wf_i vNameStringMkW kissatSymNat
  have hB0Wf : eB0K.WF 0 0 := app_const_trNatLit_wf_i vNameByteArrayMkW kissatUnsatProgNat
  have hB1Wf : eB1K.WF 0 0 := app_const_trNatLit_wf_i vNameByteArrayMkW kissatFuelNat
  have hWorkWf : eWorkK.WF 0 0 := trNatLit_wf 0 0 kissatWorkCap
  have hOkHooks : RespectsStdHooks (.thm vNameKissatUnsatOkW 0
      (vKissatUnsatOkTy eSymK eB0K eB1K eWorkK 20) (vKissatUnsatOkVal 20)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
      intro hm; simp only [declDeclaredNames, List.mem_singleton] at hm
      exact False.elim (vName_ne_of_root_i (a := vNameKissatUnsatOkW) (ra := "kissat_unsat_ok")
        rfl rfl (by decide) hm.symm))
  have hstep8 : AddDeclCastB InBound8 budSub8 bud8 envKissat9 ocKissat6
      (.thm vNameKissatUnsatOkW 0 (vKissatUnsatOkTy eSymK eB0K eB1K eWorkK 20)
        (vKissatUnsatOkVal 20)) budKissat10 budKissat10 envKissat10 :=
    .thm hOkFr hOkHooks
      ⟨by simp [vKissatUnsatOkTy, VExpr.LevelWF, VLevel.WF, hSymWf.1, hB0Wf.1, hB1Wf.1,
            hWorkWf.1, (trNatLit_wf 0 0 20).1],
       by simp [vKissatUnsatOkTy, VExpr.ClosedN, hSymWf.2, hB0Wf.2, hB1Wf.2, hWorkWf.2,
            (trNatLit_wf 0 0 20).2]⟩
      ⟨by simp [vKissatUnsatOkVal, VExpr.LevelWF, VLevel.WF, (trNatLit_wf 0 0 20).1],
       by simp [vKissatUnsatOkVal, VExpr.ClosedN, (trNatLit_wf 0 0 20).2]⟩
      hOkTyH
      (by simp [vKissatUnsatOkVal, VExpr.hasConst, hLe69.1 _ _ hEqR6, hLe69.1 _ _ hU64_6,
        trNatLit_hasConst_false (fun n => (envKissat9.constants n).isNone) hZ9 hS9])
      rfl (fun _ _ h => h)
      (fun c us hc hok => by
        dsimp only [budKissat10, budAddConst] at hok; rw [ite_eq_right hc] at hok
        exact hBudLE.1 c us hok)
      (fun df us h => hBudLE.2 df us h)
      (fun df us h => hSubLE.2 df us h)
      (fun us hl _ => by
        have hn := List.eq_nil_of_length_eq_zero hl; subst hn
        exact isDefEqCastB_mono_env (Spec.VEnv.le_refl _)
          (fun c vs _ h => hBudLE.1 c vs h) (fun df vs _ h => hBudLE.2 df vs h) (fun x => x)
          hOkT10)
  have hoc : (fun I np ni nf nrecs curIdx =>
      ocKissat6 I np ni nf nrecs curIdx ∨
        DeclOneCtorField (.thm vNameKissatUnsatOkW 0
          (vKissatUnsatOkTy eSymK eB0K eB1K eWorkK 20) (vKissatUnsatOkVal 20))
          I np ni nf nrecs curIdx) = ocKissat6 := by
    funext _ _ _ _ _ _; simp [DeclOneCtorField]
  exact hoc ▸ .decl hwf8 hstep8

/-! ## 2. Complete 10-Declaration Lookups, Budgets, & DefEq Inversion Certificates -/

/-- Concrete lookups for all 10 declarations and all 5 recursors in `envKissat10`, plus core
`budKissat10` constant/defeq budgets. -/
theorem envKissat10_consts_and_recs_cert :
    envKissat10.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
    envKissat10.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ ∧
    envKissat10.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ ∧
    envKissat10.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ ∧
    envKissat10.constants vNameNat.mkRec =
      some ⟨1, vNatDecl.recTypeExpr 0 (vNatDecl.types[0]'(by decide))⟩ ∧
    envKissat10.constants vNameString = some ⟨0, .sort (.succ .zero)⟩ ∧
    envKissat10.constants vNameStringMkW =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameString [])⟩ ∧
    envKissat10.constants vNameString.mkRec =
      some ⟨1, vStringDeclKw.recTypeExpr 0 (vStringDeclKw.types[0]'(by decide))⟩ ∧
    envKissat10.constants vNameUInt64W = some ⟨0, .sort (.succ .zero)⟩ ∧
    envKissat10.constants vNameByteArrayW = some ⟨0, .sort (.succ .zero)⟩ ∧
    envKissat10.constants vNameByteArrayMkW =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameByteArrayW [])⟩ ∧
    envKissat10.constants vNameByteArrayW.mkRec =
      some ⟨1, vByteArrayDeclKw.recTypeExpr 0 (vByteArrayDeclKw.types[0]'(by decide))⟩ ∧
    envKissat10.constants vNameEq = some ⟨1, vEqType⟩ ∧
    envKissat10.constants vNameEqRefl = some ⟨1, vEqReflType⟩ ∧
    envKissat10.constants vNameEq.mkRec =
      some ⟨2, vEqDecl.recTypeExpr 0 (vEqDecl.types[0]'(by decide))⟩ ∧
    envKissat10.constants vNameNativeBinWpW =
      some ⟨0, vNativeBinWpDeclK.indTypeExpr
        (vNativeBinWpDeclK.types[0]'(by simp [vNativeBinWpDeclK, vNativeBinWpDecl]))⟩ ∧
    envKissat10.constants vNameNativeBinWpCtorW =
      some ⟨0, vNativeBinWpDeclK.ctorTypeExpr
        (vNativeBinWpDeclK.types[0]'(by simp [vNativeBinWpDeclK, vNativeBinWpDecl]))
        ((vNativeBinWpDeclK.types[0]'(by simp [vNativeBinWpDeclK, vNativeBinWpDecl])).ctors[0]'(by
          simp [vNativeBinWpDeclK, vNativeBinWpDecl]))⟩ ∧
    envKissat10.constants vNameNativeBinWpW.mkRec =
      some ⟨1, vNativeBinWpDeclK.recTypeExpr 0
        (vNativeBinWpDeclK.types[0]'(by simp [vNativeBinWpDeclK, vNativeBinWpDecl]))⟩ ∧
    envKissat10.constants vNameEvalNativeBinRcW = some ⟨0, vEvalNativeBinRcTy⟩ ∧
    envKissat10.constants vNameBvSolveRcW = some ⟨0, vBvSolveRcTy eSymK⟩ ∧
    envKissat10.constants vNameKissatUnsatOkW =
      some ⟨0, vKissatUnsatOkTy eSymK eB0K eB1K eWorkK 20⟩ := by
  obtain ⟨_, hF6, hN6, hZ6, hS6, hStr6, hStrMk6, hU64_6, _, hBA6, hBAMk6, hEq6, hEqR6, _⟩ :=
    envKissat6_prefix_cert
  obtain ⟨_, _, _, _, hWpWFB, _, hOk10, _⟩ := envKissat10_wf7_cert
  have hL6 : ∀ {nm : VName} {r : String}, vNameRootI nm = some r.toUTF8.toList →
      r ≠ "kissat_unsat_ok" → r ≠ "bvSolveRc" →
      r ≠ "evalNativeBinRc" → r ≠ "NativeBinWp" →
      envKissat10.constants nm = envKissat6.constants nm :=
    fun hrt a b c d => (envKissat10_const_lift_i hrt).1 a b c d
  have hEv10 : envKissat10.constants vNameEvalNativeBinRcW = some ⟨0, vEvalNativeBinRcTy⟩ := by
    have hne10 : vNameEvalNativeBinRcW ≠ vNameKissatUnsatOkW :=
      vName_ne_of_root_i (ra := "evalNativeBinRc") (rb := "kissat_unsat_ok") rfl rfl (by decide)
    have hne9 : vNameEvalNativeBinRcW ≠ vNameBvSolveRcW :=
      vName_ne_of_root_i (ra := "evalNativeBinRc") (rb := "bvSolveRc") rfl rfl (by decide)
    simp [envKissat10, envKissat9, envKissat8, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw,
      hne10, hne9]
  have hBv10 : envKissat10.constants vNameBvSolveRcW = some ⟨0, vBvSolveRcTy eSymK⟩ := by
    have hne10 : vNameBvSolveRcW ≠ vNameKissatUnsatOkW :=
      vName_ne_of_root_i (ra := "bvSolveRc") (rb := "kissat_unsat_ok") rfl rfl (by decide)
    simp [envKissat10, envKissat9, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne10]
  refine ⟨
    by rw [hL6 (r := "False") rfl (by decide) (by decide) (by decide) (by decide)]; exact hF6,
    by rw [hL6 (r := "Nat") rfl (by decide) (by decide) (by decide) (by decide)]; exact hN6,
    by rw [hL6 (r := "Nat") rfl (by decide) (by decide) (by decide) (by decide)]; exact hZ6,
    by rw [hL6 (r := "Nat") rfl (by decide) (by decide) (by decide) (by decide)]; exact hS6,
    by rw [(envKissat10_const_lift_i (r := "Nat") rfl).2.1 rfl]
       exact addInduct_rec_lookup_single_i vNatDecl envKissat1 (vNatDecl.types[0]'(by decide)) rfl,
    by rw [hL6 (r := "String") rfl (by decide) (by decide) (by decide) (by decide)]; exact hStr6,
    by rw [hL6 (r := "String") rfl (by decide) (by decide) (by decide) (by decide)]; exact hStrMk6,
    by rw [(envKissat10_const_lift_i (r := "String") rfl).2.2.1 rfl]
       exact addInduct_rec_lookup_single_i vStringDeclKw envKissat2
         (vStringDeclKw.types[0]'(by decide)) rfl,
    by rw [hL6 (r := "UInt64") rfl (by decide) (by decide) (by decide) (by decide)]; exact hU64_6,
    by rw [hL6 (r := "ByteArray") rfl (by decide) (by decide) (by decide) (by decide)]; exact hBA6,
    by rw [hL6 (r := "ByteArray") rfl (by decide) (by decide) (by decide) (by decide)]
       exact hBAMk6,
    by rw [(envKissat10_const_lift_i (r := "ByteArray") rfl).2.2.2.1 rfl]
       exact addInduct_rec_lookup_single_i vByteArrayDeclKw envKissat4
         (vByteArrayDeclKw.types[0]'(by decide)) rfl,
    by rw [hL6 (r := "Eq") rfl (by decide) (by decide) (by decide) (by decide)]; exact hEq6,
    by rw [hL6 (r := "Eq") rfl (by decide) (by decide) (by decide) (by decide)]; exact hEqR6,
    by rw [(envKissat10_const_lift_i (r := "Eq") rfl).2.2.2.2.1 rfl]
       exact addInduct_rec_lookup_single_i vEqDecl envKissat5 (vEqDecl.types[0]'(by decide)) rfl,
    by rw [(envKissat10_const_lift_i (r := "NativeBinWp") rfl).2.2.2.2.2 rfl]
       exact (addInduct_const_lookup hWpWFB.wf).1 0 (by simp [vNativeBinWpDeclK, vNativeBinWpDecl]),
    by rw [(envKissat10_const_lift_i (r := "NativeBinWp") rfl).2.2.2.2.2 rfl]
       exact (addInduct_const_lookup hWpWFB.wf).2.1 0
         (by simp [vNativeBinWpDeclK, vNativeBinWpDecl]) 0
         (by simp [vNativeBinWpDeclK, vNativeBinWpDecl]),
    by rw [(envKissat10_const_lift_i (r := "NativeBinWp") rfl).2.2.2.2.2 rfl]
       exact addInduct_rec_lookup_single_i vNativeBinWpDeclK envKissat6
         (vNativeBinWpDeclK.types[0]'(by simp [vNativeBinWpDeclK, vNativeBinWpDecl]))
         (by simp [vNativeBinWpDeclK, vNativeBinWpDecl]),
    hEv10, hBv10, hOk10⟩

private theorem vInduct_allDefEqs_hasRoot_i :
    (∀ x ∈ vEqDecl.allDefEqs,
      x.lhs.hasConst (fun n => vNameRootI n == some "Eq".toUTF8.toList) = true) ∧
    (∀ x ∈ vByteArrayDeclKw.allDefEqs,
      x.lhs.hasConst (fun n => vNameRootI n == some "ByteArray".toUTF8.toList) = true ∧
      x.lhs.hasConst (fun n => vNameRootI n == some "Eq".toUTF8.toList) = false) ∧
    (∀ x ∈ vStringDeclKw.allDefEqs,
      x.lhs.hasConst (fun n => vNameRootI n == some "String".toUTF8.toList) = true ∧
      x.lhs.hasConst (fun n => vNameRootI n == some "ByteArray".toUTF8.toList) = false ∧
      x.lhs.hasConst (fun n => vNameRootI n == some "Eq".toUTF8.toList) = false) ∧
    (∀ x ∈ vNatDecl.allDefEqs,
      x.lhs.hasConst (fun n => vNameRootI n == some "String".toUTF8.toList) = false ∧
      x.lhs.hasConst (fun n => vNameRootI n == some "ByteArray".toUTF8.toList) = false ∧
      x.lhs.hasConst (fun n => vNameRootI n == some "Eq".toUTF8.toList) = false) := by
  have hNS : vNameNat ≠ vNameString :=
    vName_ne_of_root_i (ra := "Nat") (rb := "String") rfl rfl (by decide)
  have hNB : vNameNat ≠ VName.mkStr1 "ByteArray" :=
    vName_ne_of_root_i (ra := "Nat") (rb := "ByteArray") rfl rfl (by decide)
  have hEqEq : (vNameRootI vNameEq == some "Eq".toUTF8.toList) = true := beq_root_true_i rfl
  have hEqREq : (vNameRootI vNameEq.mkRec == some "Eq".toUTF8.toList) = true := beq_root_true_i rfl
  have hEqRfEq : (vNameRootI vNameEqRefl == some "Eq".toUTF8.toList) = true := beq_root_true_i rfl
  have hBABA : (vNameRootI (VName.mkStr1 "ByteArray") == some "ByteArray".toUTF8.toList) = true :=
    beq_root_true_i rfl
  have hBARBA : (vNameRootI (VName.mkStr1 "ByteArray").mkRec ==
      some "ByteArray".toUTF8.toList) = true := beq_root_true_i rfl
  have hBAMBA : (vNameRootI (VName.mkStr2 "ByteArray" "mk") ==
      some "ByteArray".toUTF8.toList) = true := beq_root_true_i rfl
  have hStrS : (vNameRootI vNameString == some "String".toUTF8.toList) = true := beq_root_true_i rfl
  have hStrRS : (vNameRootI vNameString.mkRec == some "String".toUTF8.toList) = true :=
    beq_root_true_i rfl
  have hStrMS : (vNameRootI (VName.mkStr2 "String" "mk") == some "String".toUTF8.toList) = true :=
    beq_root_true_i rfl
  have hBAEq : (vNameRootI (VName.mkStr1 "ByteArray") == some "Eq".toUTF8.toList) = false :=
    beq_root_false_i (ra := "ByteArray") rfl (by decide)
  have hBAREq : (vNameRootI (VName.mkStr1 "ByteArray").mkRec == some "Eq".toUTF8.toList) = false :=
    beq_root_false_i (ra := "ByteArray") rfl (by decide)
  have hBAMEq : (vNameRootI (VName.mkStr2 "ByteArray" "mk") == some "Eq".toUTF8.toList) = false :=
    beq_root_false_i (ra := "ByteArray") rfl (by decide)
  have hNatEq : (vNameRootI vNameNat == some "Eq".toUTF8.toList) = false :=
    beq_root_false_i (ra := "Nat") rfl (by decide)
  have hNatREq : (vNameRootI vNameNat.mkRec == some "Eq".toUTF8.toList) = false :=
    beq_root_false_i (ra := "Nat") rfl (by decide)
  have hNatZEq : (vNameRootI vNameNatZero == some "Eq".toUTF8.toList) = false :=
    beq_root_false_i (ra := "Nat") rfl (by decide)
  have hNatSEq : (vNameRootI vNameNatSucc == some "Eq".toUTF8.toList) = false :=
    beq_root_false_i (ra := "Nat") rfl (by decide)
  have hStrEq : (vNameRootI vNameString == some "Eq".toUTF8.toList) = false :=
    beq_root_false_i (ra := "String") rfl (by decide)
  have hStrREq : (vNameRootI vNameString.mkRec == some "Eq".toUTF8.toList) = false :=
    beq_root_false_i (ra := "String") rfl (by decide)
  have hStrMEq : (vNameRootI (VName.mkStr2 "String" "mk") == some "Eq".toUTF8.toList) = false :=
    beq_root_false_i (ra := "String") rfl (by decide)
  have hStrBA : (vNameRootI vNameString == some "ByteArray".toUTF8.toList) = false :=
    beq_root_false_i (ra := "String") rfl (by decide)
  have hStrRBA : (vNameRootI vNameString.mkRec == some "ByteArray".toUTF8.toList) = false :=
    beq_root_false_i (ra := "String") rfl (by decide)
  have hStrMBA : (vNameRootI (VName.mkStr2 "String" "mk") ==
      some "ByteArray".toUTF8.toList) = false :=
    beq_root_false_i (ra := "String") rfl (by decide)
  have hNatBA : (vNameRootI vNameNat == some "ByteArray".toUTF8.toList) = false :=
    beq_root_false_i (ra := "Nat") rfl (by decide)
  have hNatRBA : (vNameRootI vNameNat.mkRec == some "ByteArray".toUTF8.toList) = false :=
    beq_root_false_i (ra := "Nat") rfl (by decide)
  have hNatZBA : (vNameRootI vNameNatZero == some "ByteArray".toUTF8.toList) = false :=
    beq_root_false_i (ra := "Nat") rfl (by decide)
  have hNatSBA : (vNameRootI vNameNatSucc == some "ByteArray".toUTF8.toList) = false :=
    beq_root_false_i (ra := "Nat") rfl (by decide)
  have hNatStr : (vNameRootI vNameNat == some "String".toUTF8.toList) = false :=
    beq_root_false_i (ra := "Nat") rfl (by decide)
  have hNatRStr : (vNameRootI vNameNat.mkRec == some "String".toUTF8.toList) = false :=
    beq_root_false_i (ra := "Nat") rfl (by decide)
  have hNatZStr : (vNameRootI vNameNatZero == some "String".toUTF8.toList) = false :=
    beq_root_false_i (ra := "Nat") rfl (by decide)
  have hNatSStr : (vNameRootI vNameNatSucc == some "String".toUTF8.toList) = false :=
    beq_root_false_i (ra := "Nat") rfl (by decide)
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · simp [vEqDecl, VInductDecl.allDefEqs, VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go,
      VInductDecl.mkIotaDefEq, VInductDecl.allCtors, VInductDecl.allCtors.go,
      VInductDecl.kDefEq?, VInductDecl.structEtaDefEq?, VInductDecl.projRedDefEqs,
      VInductDecl.unitEqDefEq?, VInductDecl.isNonRecStruct, VInductDecl.isUnitStruct,
      VInductDecl.motiveTele, VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.minorBase,
      VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
      VInductDecl.shiftRec, VInductDecl.indLvlsInRec,
      VInductDecl.elimLevel, VInductDecl.numParams, VInductDecl.ihBase, VExpr.foralls, VExpr.lams,
      VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL, VLevel.params] at hx
    rcases hx with rfl | rfl <;>
    simp only [VExpr.hasConst, Bool.or_true, Bool.or_false, hEqEq, hEqREq, hEqRfEq]
  · simp [vByteArrayDeclKw, VInductDecl.allDefEqs, VInductDecl.iotaDefEqs,
      VInductDecl.iotaDefEqs.go,
      VInductDecl.mkIotaDefEq, VInductDecl.allCtors, VInductDecl.allCtors.go,
      VInductDecl.kDefEq?, VInductDecl.structEtaDefEq?, VInductDecl.projRedDefEqs,
      VInductDecl.unitEqDefEq?, VInductDecl.isNonRecStruct, VInductDecl.isRec,
      VInductDecl.isUnitStruct, VInductDecl.motiveTele, VInductDecl.motiveBase,
      VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.recFieldsOf,
      VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc, VInductDecl.indNames,
      VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.elimLevel,
      VInductDecl.numParams, VInductDecl.ihBase, mkStructProjs, mkStructProj, VExpr.foralls,
      VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL, VExpr.instList,
      VLevel.params, VLevel.inst, VExpr.hasConst, hNB] at hx
    rcases hx with rfl | rfl | rfl <;>
    simp only [VExpr.hasConst, Bool.or_true, Bool.true_or, Bool.or_false,
      and_self, hBABA, hBARBA, hBAMBA, hBAEq, hBAREq, hBAMEq, hNatEq]
  · simp [vStringDeclKw, VInductDecl.allDefEqs, VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go,
      VInductDecl.mkIotaDefEq, VInductDecl.allCtors, VInductDecl.allCtors.go,
      VInductDecl.kDefEq?, VInductDecl.structEtaDefEq?, VInductDecl.projRedDefEqs,
      VInductDecl.unitEqDefEq?, VInductDecl.isNonRecStruct, VInductDecl.isRec,
      VInductDecl.isUnitStruct, VInductDecl.motiveTele, VInductDecl.motiveBase,
      VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.recFieldsOf,
      VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc, VInductDecl.indNames,
      VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.elimLevel,
      VInductDecl.numParams, VInductDecl.ihBase, mkStructProjs, mkStructProj, VExpr.foralls,
      VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL, VExpr.instList,
      VLevel.params, VLevel.inst, VExpr.hasConst, hNS] at hx
    rcases hx with rfl | rfl | rfl <;>
    simp only [VExpr.hasConst, Bool.or_true, Bool.true_or, Bool.or_false,
      and_self, hStrS, hStrRS, hStrMS, hStrBA, hStrRBA, hStrMBA, hNatBA,
      hStrEq, hStrREq, hStrMEq, hNatEq]
  · simp [vNatDecl, VInductDecl.allDefEqs, VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go,
      VInductDecl.mkIotaDefEq, VInductDecl.allCtors, VInductDecl.allCtors.go,
      VInductDecl.kDefEq?, VInductDecl.structEtaDefEq?, VInductDecl.projRedDefEqs,
      VInductDecl.unitEqDefEq?, VInductDecl.isNonRecStruct, VInductDecl.isRec,
      VInductDecl.isUnitStruct, VInductDecl.motiveTele, VInductDecl.motiveBase,
      VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.recFieldsOf,
      VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc, VInductDecl.parseRecField,
      VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp, VInductDecl.findIndIdx,
      VInductDecl.findIndIdx.go, VInductDecl.indNames, VInductDecl.shiftRec,
      VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.elimLevel,
      VInductDecl.numParams, VInductDecl.ihBase,
      VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL, VLevel.params,
      VExpr.hasConst, VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc] at hx
    rcases hx with rfl | rfl <;>
    simp only [VExpr.hasConst, Bool.or_false,
      and_self, hNatStr, hNatRStr, hNatZStr, hNatSStr, hNatBA, hNatRBA, hNatZBA,
      hNatSBA, hNatEq, hNatREq, hNatZEq, hNatSEq]

private theorem budKissat10_okDefEq_back_i {df : VDefEq} {us : List Nat} :
    (df ∈ vNativeBinWpDeclK.allDefEqs → budKissat10.okDefEq df us →
      budKissat7.okDefEq df us) ∧
    (df ∈ vEqDecl.allDefEqs → budKissat10.okDefEq df us → budKissat6.okDefEq df us) ∧
    (df ∈ vByteArrayDeclKw.allDefEqs → budKissat10.okDefEq df us → budKissat5.okDefEq df us) ∧
    (df ∈ vStringDeclKw.allDefEqs → budKissat10.okDefEq df us → budKissat3.okDefEq df us) ∧
    (df ∈ vNatDecl.allDefEqs → budKissat10.okDefEq df us → budKissat2.okDefEq df us) := by
  have hNeEv : ∀ (d : VInductDecl), df ∈ d.allDefEqs → df ≠ vEvalNativeBinRcDfK := fun d hm h =>
    const_lhs_not_mem_allDefEqs_i (df := vEvalNativeBinRcDfK) rfl d (h ▸ hm)
  have hNeBv : ∀ (d : VInductDecl), df ∈ d.allDefEqs → df ≠ vBvSolveRcDfK := fun d hm h =>
    const_lhs_not_mem_allDefEqs_i (df := vBvSolveRcDfK) rfl d (h ▸ hm)
  have hNeU64 : ∀ (d : VInductDecl), df ∈ d.allDefEqs → df ≠ vUInt64DfW := fun d hm h =>
    const_lhs_not_mem_allDefEqs_i (df := vUInt64DfW) rfl d (h ▸ hm)
  have hBack7 : ∀ (d : VInductDecl), df ∈ d.allDefEqs → budKissat10.okDefEq df us →
      budKissat7.okDefEq df us := fun d hm hok => by
    change budKissat9.okDefEq df us at hok
    dsimp only [budKissat9, budAddDefn] at hok; rw [ite_eq_right (hNeBv d hm)] at hok
    dsimp only [budKissat8, budAddDefn] at hok; rw [ite_eq_right (hNeEv d hm)] at hok
    exact hok
  have hBack6 : envKissat6.defeqs df → budKissat7.okDefEq df us → budKissat6.okDefEq df us := by
    intro hd6 hok7
    obtain ⟨_, _, _, _, hWpWFB, _⟩ := envKissat10_wf7_cert
    obtain ⟨_, h1, h2⟩ := dAddInduct_old_defeq_not_mem envKissat6_prefix_cert.1.usesOnlyDeclared
      hWpWFB.wf hd6
    dsimp only [budKissat7, addInductBudget] at hok7
    rw [ite_eq_right h1, ite_eq_right h2] at hok7; exact hok7
  have hNotMem : ∀ {d1 d2 : VInductDecl} {r2 : String},
      (∀ x ∈ d1.allDefEqs,
        x.lhs.hasConst (fun n => vNameRootI n == some r2.toUTF8.toList) = false) →
      (∀ x ∈ d2.allDefEqs,
        x.lhs.hasConst (fun n => vNameRootI n == some r2.toUTF8.toList) = true) →
      df ∈ d1.allDefEqs →
      ¬ (df ∈ d2.iotaDefEqs ∨ df ∈ d2.kDefEq?.toList) ∧
      ¬ (df ∈ d2.structEtaDefEq?.toList ∨ df ∈ d2.projRedDefEqs ∨ df ∈ d2.unitEqDefEq?.toList) := by
    intro d1 d2 r2 h1 h2 hm
    have hnot : df ∉ d2.allDefEqs := fun h => by
      have ha := h1 df hm; have hb := h2 df h; rw [ha] at hb; cases hb
    refine ⟨fun h => hnot (by
        simp only [VInductDecl.allDefEqs, List.mem_append]
        rcases h with h | h
        · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))),
      fun h => hnot (by
        simp only [VInductDecl.allDefEqs, List.mem_append]
        rcases h with h | h | h
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h)⟩
  obtain ⟨hEqT, hBA_all, hStr_all, hNat_all⟩ := vInduct_allDefEqs_hasRoot_i
  refine ⟨fun hm hok => hBack7 vNativeBinWpDeclK hm hok,
    fun hm hok => hBack6 ((addInduct_defeqs_iff_i vEqDecl envKissat5 df).mpr (Or.inr hm))
      (hBack7 vEqDecl hm hok),
    fun hm hok => by
      have h6 : budKissat6.okDefEq df us :=
        hBack6 ((addInduct_defeqs_iff_i vEqDecl envKissat5 df).mpr
          (Or.inl ((addInduct_defeqs_iff_i vByteArrayDeclKw envKissat4 df).mpr (Or.inr hm))))
          (hBack7 vByteArrayDeclKw hm hok)
      obtain ⟨ha, hb⟩ := hNotMem (r2 := "Eq") (fun x hx => (hBA_all x hx).2) hEqT hm
      dsimp only [budKissat6, addInductBudget] at h6
      rw [ite_eq_right ha, ite_eq_right hb] at h6; exact h6,
    fun hm hok => by
      have h6 : budKissat6.okDefEq df us :=
        hBack6 ((addInduct_defeqs_iff_i vEqDecl envKissat5 df).mpr
          (Or.inl ((addInduct_defeqs_iff_i vByteArrayDeclKw envKissat4 df).mpr
            (Or.inl (Or.inl ((addInduct_defeqs_iff_i vStringDeclKw envKissat2 df).mpr
              (Or.inr hm)))))))
          (hBack7 vStringDeclKw hm hok)
      obtain ⟨ha6, hb6⟩ := hNotMem (r2 := "Eq") (fun x hx => (hStr_all x hx).2.2) hEqT hm
      dsimp only [budKissat6, addInductBudget] at h6; rw [ite_eq_right ha6, ite_eq_right hb6] at h6
      obtain ⟨ha5, hb5⟩ := hNotMem (r2 := "ByteArray") (fun x hx => (hStr_all x hx).2.1)
        (fun x hx => (hBA_all x hx).1) hm
      dsimp only [budKissat5, addInductBudget] at h6; rw [ite_eq_right ha5, ite_eq_right hb5] at h6
      dsimp only [budKissat4, budAddDefn] at h6; rw [ite_eq_right (hNeU64 vStringDeclKw hm)] at h6
      exact h6,
    fun hm hok => by
      have h6 : budKissat6.okDefEq df us :=
        hBack6 ((addInduct_defeqs_iff_i vEqDecl envKissat5 df).mpr
          (Or.inl ((addInduct_defeqs_iff_i vByteArrayDeclKw envKissat4 df).mpr
            (Or.inl (Or.inl ((addInduct_defeqs_iff_i vStringDeclKw envKissat2 df).mpr
              (Or.inl ((addInduct_defeqs_iff_i vNatDecl envKissat1 df).mpr (Or.inr hm)))))))))
          (hBack7 vNatDecl hm hok)
      obtain ⟨ha6, hb6⟩ := hNotMem (r2 := "Eq") (fun x hx => (hNat_all x hx).2.2) hEqT hm
      dsimp only [budKissat6, addInductBudget] at h6; rw [ite_eq_right ha6, ite_eq_right hb6] at h6
      obtain ⟨ha5, hb5⟩ := hNotMem (r2 := "ByteArray") (fun x hx => (hNat_all x hx).2.1)
        (fun x hx => (hBA_all x hx).1) hm
      dsimp only [budKissat5, addInductBudget] at h6; rw [ite_eq_right ha5, ite_eq_right hb5] at h6
      dsimp only [budKissat4, budAddDefn] at h6; rw [ite_eq_right (hNeU64 vNatDecl hm)] at h6
      obtain ⟨ha3, hb3⟩ := hNotMem (r2 := "String") (fun x hx => (hNat_all x hx).1)
        (fun x hx => (hStr_all x hx).1) hm
      dsimp only [budKissat3, addInductBudget] at h6; rw [ite_eq_right ha3, ite_eq_right hb3] at h6
      exact h6⟩

/-- Helper exporting core `budKissat10` constant/defeq budgets and `envKissat10.defeqs vUInt64DfW`
so `envKissat10_allInv_cert`, `kissat10_structs_in_env_cert`, and `UnivMetaStructEtaWitness`
share them cleanly. -/
theorem envKissat10_budgets_cert :
    budKissat10.okConst vNameNat [] ∧ budKissat10.okConst vNameNatZero [] ∧
    budKissat10.okConst vNameNatSucc [] ∧ budKissat10.okConst vNameString [] ∧
    budKissat10.okConst vNameStringMkW [] ∧ budKissat10.okConst vNameUInt64W [] ∧
    budKissat10.okConst vNameByteArrayW [] ∧ budKissat10.okConst vNameByteArrayMkW [] ∧
    budKissat10.okConst vNameNativeBinWpW [] ∧ budKissat10.okConst vNameNativeBinWpCtorW [] ∧
    budKissat10.okConst vNameEvalNativeBinRcW [] ∧ budKissat10.okConst vNameBvSolveRcW [] ∧
    envKissat10.defeqs vUInt64DfW ∧ budKissat10.okDefEq vUInt64DfW [] ∧
    (∀ u, budKissat10.okConst vNameNat.mkRec [u] ↔ u ≤ 7) ∧
    (∀ u, budKissat10.okConst vNameString.mkRec [u] ↔ u ≤ 7) ∧
    (∀ u, budKissat10.okConst vNameByteArrayW.mkRec [u] ↔ u ≤ 7) ∧
    (∀ u, budKissat10.okConst vNameEq [u] ↔ u ≤ 5) ∧
    (∀ u, budKissat10.okConst vNameEqRefl [u] ↔ u ≤ 5) ∧
    (∀ uE u, budKissat10.okConst vNameEq.mkRec [uE, u] ↔ u ≤ 5 ∧ uE ≤ 7) ∧
    (∀ u, budKissat10.okConst vNameNativeBinWpW.mkRec [u] ↔ u ≤ 7) := by
  obtain ⟨_, _, _, _, _, _, _, _, hU64Df6, _, _, _, _, hOkN6, hOkZ6, hOkS6, hOkStr6, hOkStrMk6,
    hOkU64_6, hOkU64Df6, hOkBA6, hOkBAMk6, _, _⟩ := envKissat6_prefix_cert
  obtain ⟨_, _, _, _, hWpWFB, _⟩ := envKissat10_wf7_cert
  have h610 : ∀ {nm : VName} {r : String}, vNameRootI nm = some r.toUTF8.toList →
      r ≠ "kissat_unsat_ok" → r ≠ "bvSolveRc" →
      r ≠ "evalNativeBinRc" → r ≠ "NativeBinWp" →
      budKissat6.okConst nm [] → budKissat10.okConst nm [] :=
    fun hrt a b c d h => (budKissat10_okConst_iff_i hrt).1 a b c d |>.mpr h
  refine ⟨
    h610 (r := "Nat") rfl (by decide) (by decide) (by decide) (by decide) hOkN6,
    h610 (r := "Nat") rfl (by decide) (by decide) (by decide) (by decide) hOkZ6,
    h610 (r := "Nat") rfl (by decide) (by decide) (by decide) (by decide) hOkS6,
    h610 (r := "String") rfl (by decide) (by decide) (by decide) (by decide) hOkStr6,
    h610 (r := "String") rfl (by decide) (by decide) (by decide) (by decide) hOkStrMk6,
    h610 (r := "UInt64") rfl (by decide) (by decide) (by decide) (by decide) hOkU64_6,
    h610 (r := "ByteArray") rfl (by decide) (by decide) (by decide) (by decide) hOkBA6,
    h610 (r := "ByteArray") rfl (by decide) (by decide) (by decide) (by decide) hOkBAMk6,
    (budKissat10_okConst_iff_i (r := "NativeBinWp") rfl).2.2.2.2.2 rfl |>.mpr
      (by dsimp only [budKissat7, addInductBudget]
          simp [VInductDecl.indNames, vNativeBinWpDeclK, vNativeBinWpDecl]),
    (budKissat10_okConst_iff_i (r := "NativeBinWp") rfl).2.2.2.2.2 rfl |>.mpr
      (by dsimp only [budKissat7, addInductBudget]
          simp [VInductDecl.indNames, vNativeBinWpDeclK, vNativeBinWpDecl]),
    by have h10 : vNameEvalNativeBinRcW ≠ vNameKissatUnsatOkW :=
         vName_ne_of_root_i (ra := "evalNativeBinRc") (rb := "kissat_unsat_ok") rfl rfl (by decide)
       have h9 : vNameEvalNativeBinRcW ≠ vNameBvSolveRcW :=
         vName_ne_of_root_i (ra := "evalNativeBinRc") (rb := "bvSolveRc") rfl rfl (by decide)
       dsimp only [budKissat10, budAddConst, budKissat9, budKissat8, budAddDefn]
       rw [ite_eq_right h10, ite_eq_right h9]; simp,
    by have h10 : vNameBvSolveRcW ≠ vNameKissatUnsatOkW :=
         vName_ne_of_root_i (ra := "bvSolveRc") (rb := "kissat_unsat_ok") rfl rfl (by decide)
       dsimp only [budKissat10, budAddConst, budKissat9, budAddDefn]
       rw [ite_eq_right h10]; simp,
    Or.inl (Or.inl ((addInduct_defeqs_iff_i vNativeBinWpDeclK envKissat6 _).mpr (Or.inl hU64Df6))),
    by obtain ⟨_, h1, h2⟩ := dAddInduct_old_defeq_not_mem envKissat6_prefix_cert.1.usesOnlyDeclared
         hWpWFB.wf hU64Df6
       have h7 : budKissat7.okDefEq vUInt64DfW [] := by
         dsimp only [budKissat7, addInductBudget]; rw [ite_eq_right h1, ite_eq_right h2]
         exact hOkU64Df6
       have h8 : budKissat8.okDefEq vUInt64DfW [] := by
         dsimp only [budKissat8, budAddDefn]; by_cases h : vUInt64DfW = vEvalNativeBinRcDfK
         · rw [ite_eq_left h]; exact trivial
         · rw [ite_eq_right h]; exact h7
       dsimp only [budKissat10, budAddConst, budKissat9, budAddDefn]
       by_cases h : vUInt64DfW = vBvSolveRcDfK
       · rw [ite_eq_left h]; exact trivial
       · rw [ite_eq_right h]; exact h8,
    fun u => by
      rw [(budKissat10_okConst_iff_i (r := "Nat") rfl).2.1 rfl]
      have h0 := addInductBudget_okConst_rec_single_i (InBoundInd := InBound7) (bud := budKissat1)
        (decl := vNatDecl) (okInd := fun _ => True) (it := vNatDecl.types[0]'(by decide))
        (us := [u]) rfl (VName.mkStr1_ne_mkStr2 "Nat" "Nat" "rec").symm
        (fun c hc => by
          simp only [vNatDecl, List.getElem_cons_zero, List.mem_cons, List.not_mem_nil,
            or_false] at hc
          rcases hc with h1 | h1 <;> (rw [h1]; exact VName.mkStr2_ne_of_snd_ne (by decide)))
      simpa [budKissat2, elimUnivOfRec, vNatDecl, InBound7] using h0,
    fun u => by
      rw [(budKissat10_okConst_iff_i (r := "String") rfl).2.2.1 rfl]
      have h0 := addInductBudget_okConst_rec_single_i (InBoundInd := InBound7) (bud := budKissat2)
        (decl := vStringDeclKw) (okInd := fun _ => True) (it := vStringDeclKw.types[0]'(by decide))
        (us := [u]) rfl (VName.mkStr1_ne_mkStr2 "String" "String" "rec").symm
        (fun c hc => by
          simp only [vStringDeclKw, List.getElem_cons_zero, List.mem_cons, List.not_mem_nil,
            or_false] at hc
          rw [hc]; exact VName.mkStr2_ne_of_snd_ne (by decide))
      simpa [budKissat3, elimUnivOfRec, vStringDeclKw, InBound7] using h0,
    fun u => by
      rw [(budKissat10_okConst_iff_i (r := "ByteArray") rfl).2.2.2.1 rfl]
      have h0 := addInductBudget_okConst_rec_single_i (InBoundInd := InBound7) (bud := budKissat4)
        (decl := vByteArrayDeclKw) (okInd := fun _ => True)
        (it := vByteArrayDeclKw.types[0]'(by decide)) (us := [u]) rfl
        (VName.mkStr1_ne_mkStr2 "ByteArray" "ByteArray" "rec").symm
        (fun c hc => by
          simp only [vByteArrayDeclKw, List.getElem_cons_zero, List.mem_cons, List.not_mem_nil,
            or_false] at hc
          rw [hc]; exact VName.mkStr2_ne_of_snd_ne (by decide))
      simpa [budKissat5, elimUnivOfRec, vByteArrayDeclKw, vNameByteArrayW, InBound7] using h0,
    fun u => by
      rw [(budKissat10_okConst_iff_i (r := "Eq") rfl).2.2.2.2.1 rfl]
      simp [budKissat6, addInductBudget, VInductDecl.indNames, vEqDecl, okLe5],
    fun u => by
      rw [(budKissat10_okConst_iff_i (r := "Eq") rfl).2.2.2.2.1 rfl]
      simp [budKissat6, addInductBudget, VInductDecl.indNames, vEqDecl, okLe5],
    fun uE u => by
      rw [(budKissat10_okConst_iff_i (r := "Eq") rfl).2.2.2.2.1 rfl]
      have h0 := addInductBudget_okConst_rec_single_i (InBoundInd := InBound7) (bud := budKissat5)
        (decl := vEqDecl) (okInd := okLe5) (it := vEqDecl.types[0]'(by decide)) (us := [uE, u]) rfl
        (VName.mkStr1_ne_mkStr2 "Eq" "Eq" "rec").symm
        (fun c hc => by
          simp only [vEqDecl, List.getElem_cons_zero, List.mem_cons, List.not_mem_nil,
            or_false] at hc
          rw [hc]; exact VName.mkStr2_ne_of_snd_ne (by decide))
      simpa [budKissat6, usIndOfRec, elimUnivOfRec, vEqDecl, okLe5, InBound7] using h0,
    fun u => by
      rw [(budKissat10_okConst_iff_i (r := "NativeBinWp") rfl).2.2.2.2.2 rfl]
      have h0 := addInductBudget_okConst_rec_single_i (InBoundInd := InBound7) (bud := budKissat6)
        (decl := vNativeBinWpDeclK) (okInd := fun _ => True)
        (it := vNativeBinWpDeclK.types[0]'(by simp [vNativeBinWpDeclK, vNativeBinWpDecl]))
        (us := [u]) (by simp [vNativeBinWpDeclK, vNativeBinWpDecl])
        (VName.mkStr1_ne_mkStr2 "NativeBinWp" "NativeBinWp" "rec").symm
        (fun c hc => by
          simp only [vNativeBinWpDeclK, vNativeBinWpDecl, List.getElem_cons_zero, List.mem_cons,
            List.not_mem_nil, or_false] at hc
          rw [hc]; exact VName.mkStr2_ne_of_snd_ne (by decide))
      simpa [budKissat7, elimUnivOfRec, vNativeBinWpDeclK, vNativeBinWpDecl, InBound7] using h0⟩

private theorem evBv_body_typing_i :
    (∀ v0, HasTypeB InBound8 budKissat10 envKissat10 0 v0 [.const vNameString []]
      (.lam (.const vNameByteArrayW []) (.lam (.const vNameByteArrayW [])
        (.lam (.const vNameUInt64W [])
          (.lam (.app (.app (.app (.app (.const vNameNativeBinWpW []) (.bvar 3)) (.bvar 2))
            (.bvar 1)) (.bvar 0)) (trNatLit 20)))))
      (.forallE (.const vNameByteArrayW []) (.forallE (.const vNameByteArrayW [])
        (.forallE (.const vNameUInt64W [])
          (.forallE (.app (.app (.app (.app (.const vNameNativeBinWpW []) (.bvar 3)) (.bvar 2))
            (.bvar 1)) (.bvar 0)) (.const vNameUInt64W [])))))) ∧
    (∀ v0, HasTypeB InBound8 budKissat10 envKissat10 0 v0 [.const vNameByteArrayW []]
      (.lam (.const vNameByteArrayW []) (.lam (.const vNameUInt64W [])
        (.lam (.app (.app (.app (.app (.const vNameNativeBinWpW []) eSymK) (.bvar 2))
          (.bvar 1)) (.bvar 0))
          (.app (.app (.app (.app (.app (.const vNameEvalNativeBinRcW []) eSymK) (.bvar 3))
            (.bvar 2)) (.bvar 1)) (.bvar 0)))))
      (.forallE (.const vNameByteArrayW []) (.forallE (.const vNameUInt64W [])
        (.forallE (.app (.app (.app (.app (.const vNameNativeBinWpW []) eSymK) (.bvar 2))
          (.bvar 1)) (.bvar 0)) (.const vNameUInt64W []))))) := by
  have hWF10 := envKissat10_wf8_cert
  obtain ⟨_, _, hZ, hS, _, _, hStrMk, _, hU64, hBA, _, _, _, _, _, hWp, _, _, hEv, _, _⟩ :=
    envKissat10_consts_and_recs_cert
  obtain ⟨_, hOkZ10, hOkS10, _, hOkStrMk10, hOkU64_10, hOkBA10, _, hOkWp10, _, hOkEv10, _,
    hU64Df10, hOkU64Df10, _⟩ := envKissat10_budgets_cert
  have hB0 : ∀ v0, InBound8 (VLevel.eval v0 .zero) := fun _ => by show 0 ≤ 8; omega
  have hB1 : ∀ v0, InBound8 (VLevel.eval v0 (.succ .zero)) := fun _ => by show 1 ≤ 8; omega
  have hWpT : ∀ v0 Γ, HasTypeB InBound8 budKissat10 envKissat10 0 v0 Γ
      (.const vNameNativeBinWpW [])
      (.forallE (.const vNameString []) (.forallE (.const vNameByteArrayW [])
        (.forallE (.const vNameByteArrayW [])
          (.forallE (.const vNameUInt64W []) (.sort .zero))))) :=
    fun v0 Γ => .constDF hWp rfl rfl (by simp) (by simp) .nil hOkWp10
  refine ⟨fun v0 => ?_, fun v0 => ?_⟩
  · have hWpApp : HasTypeB InBound8 budKissat10 envKissat10 0 v0
        [.const vNameUInt64W [], .const vNameByteArrayW [], .const vNameByteArrayW [],
         .const vNameString []]
        (.app (.app (.app (.app (.const vNameNativeBinWpW []) (.bvar 3)) (.bvar 2))
          (.bvar 1)) (.bvar 0)) (.sort .zero) := by
      simpa [HasTypeB, VExpr.inst] using
        IsDefEqB.appDF (.appDF (.appDF (.appDF (hWpT v0 _) (.bvar (.succ (.succ (.succ .zero)))))
          (.bvar (.succ (.succ .zero)))) (.bvar (.succ .zero))) (.bvar .zero)
    have hEqU : ∀ Γ, IsDefEqB InBound8 budKissat10 envKissat10 0 v0 Γ (.const vNameNat [])
        (.const vNameUInt64W []) (.sort (.succ .zero)) := fun Γ => .symm (by
      simpa [vUInt64DfW, VExpr.instL, VLevel.inst] using
        IsDefEqB.extra (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
          (U := 0) (v := v0) (Γ := Γ) (ls := []) hU64Df10 rfl (by simp) hOkU64Df10)
    exact .lamDF (hB1 v0) (.constDF hBA rfl rfl (by simp) (by simp) .nil hOkBA10)
      (.lamDF (hB1 v0) (.constDF hBA rfl rfl (by simp) (by simp) .nil hOkBA10)
        (.lamDF (hB1 v0) (.constDF hU64 rfl rfl (by simp) (by simp) .nil hOkU64_10)
          (.lamDF (hB0 v0) hWpApp
            (.defeq (hB1 v0) (hEqU _) (trNatLit_hasTypeB hZ hS hOkZ10 hOkS10 20)))))
  · have hSymWf : eSymK.WF 0 0 := app_const_trNatLit_wf_i vNameStringMkW kissatSymNat
    have hSymT : HasTypeB InBound8 budKissat10 envKissat10 0 v0 [] eSymK
        (.const vNameString []) := by
      simpa [HasTypeB, eSymK, VExpr.instL, VExpr.inst] using
        IsDefEqB.appDF (.constDF hStrMk rfl rfl (by simp) (by simp) .nil hOkStrMk10)
          (trNatLit_hasTypeB hZ hS hOkZ10 hOkS10 kissatSymNat)
    have hSymL : ∀ (Γ : List VExpr), HasTypeB InBound8 budKissat10 envKissat10 0 v0 Γ eSymK
        (.const vNameString []) := fun Γ => by
      have h := IsDefEqB.liftN hWF10.closed (CtxLift.zero (Δ := Γ) rfl) hSymT
      have hcl : eSymK.liftN Γ.length 0 = eSymK := VExpr.liftN_closed hSymWf.2
      simpa [HasTypeB, List.append_nil, VExpr.liftN, hcl] using h
    have hSymInst : ∀ a k, eSymK.inst a k = eSymK := fun a k =>
      VExpr.inst_closed (VExpr.closedN_mono (Nat.zero_le k) hSymWf.2)
    have hSymLift : ∀ n k, eSymK.liftN n k = eSymK := fun n k =>
      VExpr.liftN_closed (VExpr.closedN_mono (Nat.zero_le k) hSymWf.2)
    have hWpApp : HasTypeB InBound8 budKissat10 envKissat10 0 v0
        [.const vNameUInt64W [], .const vNameByteArrayW [], .const vNameByteArrayW []]
        (.app (.app (.app (.app (.const vNameNativeBinWpW []) eSymK) (.bvar 2))
          (.bvar 1)) (.bvar 0)) (.sort .zero) := by
      simpa [HasTypeB, VExpr.inst, hSymInst] using
        IsDefEqB.appDF (.appDF (.appDF (.appDF (hWpT v0 _) (hSymL _))
          (.bvar (.succ (.succ .zero)))) (.bvar (.succ .zero))) (.bvar .zero)
    have hEvApp : HasTypeB InBound8 budKissat10 envKissat10 0 v0
        [.app (.app (.app (.app (.const vNameNativeBinWpW []) eSymK) (.bvar 2)) (.bvar 1))
          (.bvar 0),
         .const vNameUInt64W [], .const vNameByteArrayW [], .const vNameByteArrayW []]
        (.app (.app (.app (.app (.app (.const vNameEvalNativeBinRcW []) eSymK) (.bvar 3))
          (.bvar 2)) (.bvar 1)) (.bvar 0)) (.const vNameUInt64W []) := by
      let Γev : List VExpr :=
        [.app (.app (.app (.app (.const vNameNativeBinWpW []) eSymK) (.bvar 2)) (.bvar 1))
          (.bvar 0),
         .const vNameUInt64W [], .const vNameByteArrayW [], .const vNameByteArrayW []]
      have hEvT : HasTypeB InBound8 budKissat10 envKissat10 0 v0 Γev
          (.const vNameEvalNativeBinRcW []) vEvalNativeBinRcTy := by
        simpa [HasTypeB, vEvalNativeBinRcTy, VExpr.instL] using
          IsDefEqB.constDF (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
            (U := 0) (v := v0) (Γ := Γev) hEv rfl rfl (by simp) (by simp) .nil hOkEv10
      have h1 := IsDefEqB.appDF (.appDF (.appDF (.appDF hEvT (hSymL _))
        (.bvar (.succ (.succ (.succ .zero))))) (.bvar (.succ (.succ .zero)))) (.bvar (.succ .zero))
      have hB0Ty : HasTypeB InBound8 budKissat10 envKissat10 0 v0 Γev (.bvar 0)
          (.app (.app (.app (.app (.const vNameNativeBinWpW []) eSymK) (.bvar 3))
            (.bvar 2)) (.bvar 1)) := by
        simpa [HasTypeB, Γev, VExpr.liftN, hSymLift] using
          IsDefEqB.bvar (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
            (U := 0) (v := v0) (Γ := Γev) .zero
      have h1' : IsDefEqB InBound8 budKissat10 envKissat10 0 v0 Γev
          (((((VExpr.const vNameEvalNativeBinRcW []).app eSymK).app (.bvar 3)).app (.bvar 2)).app
            (.bvar 1))
          (((((VExpr.const vNameEvalNativeBinRcW []).app eSymK).app (.bvar 3)).app (.bvar 2)).app
            (.bvar 1))
          (.forallE (.app (.app (.app (.app (.const vNameNativeBinWpW []) eSymK) (.bvar 3))
            (.bvar 2)) (.bvar 1)) (.const vNameUInt64W [])) := by
        simpa [vEvalNativeBinRcTy, VExpr.inst, VExpr.liftN, hSymInst, hSymLift] using h1
      simpa [HasTypeB, Γev, VExpr.inst] using IsDefEqB.appDF h1' hB0Ty
    exact .lamDF (hB1 v0) (.constDF hBA rfl rfl (by simp) (by simp) .nil hOkBA10)
      (.lamDF (hB1 v0) (.constDF hU64 rfl rfl (by simp) (by simp) .nil hOkU64_10)
        (.lamDF (hB0 v0) hWpApp hEvApp))

/-- **Complete 10-Declaration DefEq Inversion Certificate**
(`DefEqs{Pi,App,Const,Sort,Lam}InvCastB`, `DefEqsLamInv13`, `DefnConstImpliesDefEqB`) on
`envKissat10` / `budKissat10` (`<= std3`, `0` CR!). -/
theorem envKissat10_allInv_cert :
    DefEqsPiInvCastB InBound8 budKissat10 envKissat10 ocKissat6 ∧
    DefEqsAppInvCastB InBound8 budKissat10 envKissat10 ocKissat6 ∧
    DefEqsConstInvB budKissat10 envKissat10 ∧
    DefEqsSortInvCastB InBound8 budKissat10 envKissat10 ∧
    DefEqsLamInvCastB InBound8 budKissat10 envKissat10 ocKissat6 ∧
    DefEqsLamInv13 envKissat10 ∧
    DefnConstImpliesDefEqB budKissat10 envKissat10 := by
  have hWF10 := envKissat10_wf8_cert
  obtain ⟨_, hN, hZ, hS, hNRec, hStr, hStrMk, hStrRec, hU64, hBA, hBAMk, hBARec, hEq, hEqR,
    hEqRec, hWp, hWpC, hWpRec, hEv, hBv, _⟩ := envKissat10_consts_and_recs_cert
  obtain ⟨hOkN10, hOkZ10, hOkS10, hOkStr10, hOkStrMk10, hOkU64_10, hOkBA10, hOkBAMk10, hOkWp10,
    hOkWpC10, hOkEv10, hOkBv10, hU64Df10, hOkU64Df10, hNatOkR, hStrOkR, hBAOkR, hEqOk, hEqROk,
    hEqOkR, hWpOkR⟩ := envKissat10_budgets_cert
  obtain ⟨hEvBodyB, hBvBodyB⟩ := evBv_body_typing_i
  have hIB2 : InBound8 2 := by show 2 ≤ 8; omega
  have hNatInv : InductDefEqAllInv InBound8 budKissat10 envKissat10 ocKissat6 vNatDecl :=
    vNatDecl_allInv inBoundWf_le8 hN hZ hS hNRec fun df uE hm hok => by
      have h2 := budKissat10_okDefEq_back_i.2.2.2.2 hm hok
      have hI : df ∈ vNatDecl.iotaDefEqs := by
        have h1 : vNatDecl.kDefEq? = none := rfl
        have h2' : vNatDecl.structEtaDefEq? = none := by
          simp [VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct, vNatDecl]
        have h3 : vNatDecl.projRedDefEqs = [] := by
          simp [VInductDecl.projRedDefEqs, VInductDecl.isNonRecStruct, vNatDecl]
        have h4 : vNatDecl.unitEqDefEq? = none := by
          simp [VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct, vNatDecl]
        simpa only [VInductDecl.allDefEqs, h1, h2', h3, h4, Option.toList_none,
          List.append_nil] using hm
      dsimp only [budKissat2, addInductBudget] at h2; rw [ite_eq_left (Or.inl hI)] at h2
      have hu7 : uE ≤ 7 := by simpa [elimUnivOfRec, vNatDecl, InBound7] using h2.2
      exact ⟨by show uE + 1 ≤ 8; omega, hOkN10, hOkZ10, hOkS10, (hNatOkR uE).mpr hu7⟩
  have hStrInv : InductDefEqAllInv InBound8 budKissat10 envKissat10 ocKissat6 vStringDeclKw :=
    vStringDeclKw_allInv inBoundWf_le8 hIB2 hN hOkN10 hStr hStrMk hStrRec
      (fun df uE hm hok => by
        have h3 := budKissat10_okDefEq_back_i.2.2.2.1
          (by simp only [VInductDecl.allDefEqs, List.mem_append]
              exact Or.inl (Or.inl (Or.inl (Or.inl hm)))) hok
        dsimp only [budKissat3, addInductBudget] at h3; rw [ite_eq_left (Or.inl hm)] at h3
        have hu7 : uE ≤ 7 := by simpa [elimUnivOfRec, vStringDeclKw, InBound7] using h3.2
        exact ⟨by show uE + 1 ≤ 8; omega, hOkStr10, hOkStrMk10, (hStrOkR uE).mpr hu7⟩)
      (fun _ _ _ => ⟨hOkStr10, hOkStrMk10, (hStrOkR 1).mpr (by omega)⟩)
  have hBAInv : InductDefEqAllInv InBound8 budKissat10 envKissat10 ocKissat6 vByteArrayDeclKw :=
    vByteArrayDeclKw_allInv inBoundWf_le8 hIB2 hN hOkN10 hBA hBAMk hBARec
      (fun df uE hm hok => by
        have h5 := budKissat10_okDefEq_back_i.2.2.1
          (by simp only [VInductDecl.allDefEqs, List.mem_append]
              exact Or.inl (Or.inl (Or.inl (Or.inl hm)))) hok
        dsimp only [budKissat5, addInductBudget] at h5; rw [ite_eq_left (Or.inl hm)] at h5
        have hu7 : uE ≤ 7 := by simpa [elimUnivOfRec, vByteArrayDeclKw, InBound7] using h5.2
        exact ⟨by show uE + 1 ≤ 8; omega, hOkBA10, hOkBAMk10, (hBAOkR uE).mpr hu7⟩)
      (fun _ _ _ => ⟨hOkBA10, hOkBAMk10, (hBAOkR 1).mpr (by omega)⟩)
  have hEqInv : InductDefEqAllInv InBound8 budKissat10 envKissat10 ocKissat6 vEqDecl :=
    vEqDecl_allInv inBoundWf_le8 hEq hEqR hEqRec fun df uE u hm hok => by
      have h6 := budKissat10_okDefEq_back_i.2.1 hm hok
      have hIK : df ∈ vEqDecl.iotaDefEqs ∨ df ∈ vEqDecl.kDefEq?.toList := by
        have h1 : vEqDecl.structEtaDefEq? = none := rfl
        have h2 : vEqDecl.projRedDefEqs = [] := rfl
        have h3 : vEqDecl.unitEqDefEq? = none := rfl
        simpa only [VInductDecl.allDefEqs, h1, h2, h3, Option.toList_none,
          List.append_nil, List.mem_append] using hm
      dsimp only [budKissat6, addInductBudget] at h6; rw [ite_eq_left hIK] at h6
      have hu5 : u ≤ 5 := by simpa [usIndOfRec, vEqDecl, okLe5] using h6.1
      have huE7 : uE ≤ 7 := by simpa [elimUnivOfRec, vEqDecl, InBound7] using h6.2
      exact ⟨by show u + 1 ≤ 8; omega, by show uE + 1 ≤ 8; omega,
        (hEqOk u).mpr hu5, (hEqROk u).mpr hu5, (hEqOkR uE u).mpr ⟨hu5, huE7⟩⟩
  have hSymTB10 : ∀ v0, HasTypeB InBound8 budKissat10 envKissat10 0 v0 [] eSymK
      (.const vNameString []) := fun v0 => by
    simpa [HasTypeB, eSymK, VExpr.instL, VExpr.inst] using
      IsDefEqB.appDF (.constDF hStrMk rfl rfl (by simp) (by simp) .nil hOkStrMk10)
        (trNatLit_hasTypeB hZ hS hOkZ10 hOkS10 kissatSymNat)
  have hB0TB10 : ∀ v0, HasTypeB InBound8 budKissat10 envKissat10 0 v0 [] eB0K
      (.const vNameByteArrayW []) := fun v0 => by
    simpa [HasTypeB, eB0K, VExpr.instL, VExpr.inst] using
      IsDefEqB.appDF (.constDF hBAMk rfl rfl (by simp) (by simp) .nil hOkBAMk10)
        (trNatLit_hasTypeB hZ hS hOkZ10 hOkS10 kissatUnsatProgNat)
  have hB1TB10 : ∀ v0, HasTypeB InBound8 budKissat10 envKissat10 0 v0 [] eB1K
      (.const vNameByteArrayW []) := fun v0 => by
    simpa [HasTypeB, eB1K, VExpr.instL, VExpr.inst] using
      IsDefEqB.appDF (.constDF hBAMk rfl rfl (by simp) (by simp) .nil hOkBAMk10)
        (trNatLit_hasTypeB hZ hS hOkZ10 hOkS10 kissatFuelNat)
  have hWorkTB10 : ∀ v0, HasTypeB InBound8 budKissat10 envKissat10 0 v0 [] eWorkK
      (.const vNameUInt64W []) := fun v0 => by
    have hEqU : IsDefEqB InBound8 budKissat10 envKissat10 0 v0 [] (.const vNameNat [])
        (.const vNameUInt64W []) (.sort (.succ .zero)) := .symm (by
      simpa [vUInt64DfW, VExpr.instL, VLevel.inst] using
        IsDefEqB.extra (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
          (U := 0) (v := v0) (Γ := []) (ls := []) hU64Df10 rfl (by simp) hOkU64Df10)
    exact .defeq (show InBound8 (VLevel.eval v0 (.succ .zero)) from by show 1 ≤ 8; omega) hEqU
      (trNatLit_hasTypeB hZ hS hOkZ10 hOkS10 kissatWorkCap)
  have hWpInv : InductDefEqAllInv InBound8 budKissat10 envKissat10 ocKissat6 vNativeBinWpDeclK :=
    vNativeBinWpDecl_allInv inBoundWf_le8 hWF10.closed hStr hBA hU64 hWp hWpC hWpRec
      (app_const_trNatLit_wf_i vNameStringMkW kissatSymNat)
      (app_const_trNatLit_wf_i vNameByteArrayMkW kissatUnsatProgNat)
      (app_const_trNatLit_wf_i vNameByteArrayMkW kissatFuelNat)
      (trNatLit_wf 0 0 kissatWorkCap)
      hSymTB10 hB0TB10 hB1TB10 hWorkTB10
      (isDefEqB_to_isDefEq13 (hSymTB10 (fun _ => 0)))
      (isDefEqB_to_isDefEq13 (hB0TB10 (fun _ => 0)))
      (isDefEqB_to_isDefEq13 (hB1TB10 (fun _ => 0)))
      (isDefEqB_to_isDefEq13 (hWorkTB10 (fun _ => 0)))
      (fun df uE hm hok => by
        have h7 := budKissat10_okDefEq_back_i.1 hm hok
        have hns : vNativeBinWpDeclK.isNonRecStruct = false := by
          unfold VInductDecl.isNonRecStruct; simp [vNativeBinWpDeclK, vNativeBinWpDecl]
        have hnu : vNativeBinWpDeclK.isUnitStruct = false := by
          unfold VInductDecl.isUnitStruct; simp [vNativeBinWpDeclK, vNativeBinWpDecl]
        have hIK : df ∈ vNativeBinWpDeclK.iotaDefEqs ∨ df ∈ vNativeBinWpDeclK.kDefEq?.toList := by
          have h1 : vNativeBinWpDeclK.structEtaDefEq? = none := by
            simp [VInductDecl.structEtaDefEq?, hns]
          have h2 : vNativeBinWpDeclK.projRedDefEqs = [] := by
            simp [VInductDecl.projRedDefEqs, hns]
          have h3 : vNativeBinWpDeclK.unitEqDefEq? = none := by
            simp [VInductDecl.unitEqDefEq?, hnu]
          change df ∈ vNativeBinWpDeclK.allDefEqs at hm
          rw [VInductDecl.allDefEqs, h1, h2, h3] at hm
          simpa [Option.toList_none, List.append_nil, List.mem_append] using hm
        dsimp only [budKissat7, addInductBudget] at h7; rw [ite_eq_left hIK] at h7
        have hu7 : uE ≤ 7 := by
          simpa [elimUnivOfRec, vNativeBinWpDeclK, vNativeBinWpDecl, InBound7] using h7.2
        exact ⟨by show uE + 1 ≤ 8; omega, hOkStr10, hOkBA10, hOkU64_10, hOkWp10, hOkWpC10,
          (hWpOkR uE).mpr hu7⟩)
  have hSingle : ∀ df us, envKissat10.defeqs df → us.length = df.uvars →
      budKissat10.okDefEq df us → SingleDefEqAllInvCastB InBound8 budKissat10 envKissat10 ocKissat6
        df us := fun df us hd hl hok => by
    rcases envKissat10_defeqs_cases_i hd with rfl | rfl | hm | hm | hm | rfl | hm | hm
    · have hn := List.eq_nil_of_length_eq_zero hl; subst hn
      refine ⟨⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
        ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
        ⟨fun c ls h => by
          injection h with h1 h2; subst h1; subst h2; exact ⟨_, hBv, rfl, hOkBv10⟩,
         (fun _ _ h => nomatch h)⟩,
        ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
        ⟨(fun _ _ h => nomatch h), fun A b h => by
          injection h with h1 h2; subst h1; subst h2
          exact ⟨.succ .zero, _, by show 1 ≤ 8; omega,
            .constDF hBA rfl rfl (by simp) (by simp) .nil hOkBA10,
            isDefEqB_to_castB (hBvBodyB (fun _ => 0))⟩⟩⟩
    · have hn := List.eq_nil_of_length_eq_zero hl; subst hn
      refine ⟨⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
        ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
        ⟨fun c ls h => by
          injection h with h1 h2; subst h1; subst h2; exact ⟨_, hEv, rfl, hOkEv10⟩,
         (fun _ _ h => nomatch h)⟩,
        ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
        ⟨(fun _ _ h => nomatch h), fun A b h => by
          injection h with h1 h2; subst h1; subst h2
          exact ⟨.succ .zero, _, by show 1 ≤ 8; omega,
            .constDF hStr rfl rfl (by simp) (by simp) .nil hOkStr10,
            isDefEqB_to_castB (hEvBodyB (fun _ => 0))⟩⟩⟩
    · exact hWpInv.1 df us hm hl hok
    · exact hEqInv.1 df us hm hl hok
    · exact hBAInv.1 df us hm hl hok
    · have hn := List.eq_nil_of_length_eq_zero hl; subst hn
      refine ⟨⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
        ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
        ⟨fun c ls h => by
          injection h with h1 h2; subst h1; subst h2; exact ⟨_, hU64, rfl, hOkU64_10⟩,
         fun c ls h => by
          injection h with h1 h2; subst h1; subst h2; exact ⟨_, hN, rfl, hOkN10⟩⟩,
        ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
        ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩⟩
    · exact hStrInv.1 df us hm hl hok
    · exact hNatInv.1 df us hm hl hok
  refine ⟨fun df us hd hl hok => (hSingle df us hd hl hok).1,
    fun df us hd hl hok => (hSingle df us hd hl hok).2.1,
    fun df us hd hl hok => (hSingle df us hd hl hok).2.2.1,
    fun df us hd hl hok => (hSingle df us hd hl hok).2.2.2.1,
    fun df us hd hl hok => (hSingle df us hd hl hok).2.2.2.2,
    fun df hd => by
      rcases envKissat10_defeqs_cases_i hd with rfl | rfl | hm | hm | hm | rfl | hm | hm
      · exact ⟨(fun _ _ h => nomatch h), fun A b h => by
          injection h with h1 h2; subst h1; subst h2
          exact ⟨_, isDefEqB_to_isDefEq13 (hBvBodyB (fun _ => 0))⟩⟩
      · exact ⟨(fun _ _ h => nomatch h), fun A b h => by
          injection h with h1 h2; subst h1; subst h2
          exact ⟨_, isDefEqB_to_isDefEq13 (hEvBodyB (fun _ => 0))⟩⟩
      · exact hWpInv.2 df hm
      · exact hEqInv.2 df hm
      · exact hBAInv.2 df hm
      · exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
      · exact hStrInv.2 df hm
      · exact hNatInv.2 df hm,
    fun nm uv val ty us hd _ => by
      let df0 : VDefEq := ⟨uv, .const nm (VLevel.params uv), val, ty⟩
      rcases envKissat10_defeqs_cases_i hd with h | h | hm | hm | hm | h | hm | hm
      · rw [h]; dsimp only [budKissat10, budAddConst, budKissat9, budAddDefn]; simp
      · rw [h]; dsimp only [budKissat10, budAddConst, budKissat9, budKissat8, budAddDefn]
        by_cases h1 : vEvalNativeBinRcDfK = vBvSolveRcDfK
        · rw [ite_eq_left h1]; exact trivial
        · rw [ite_eq_right h1]; simp
      · exact False.elim (const_lhs_not_mem_allDefEqs_i (df := df0) rfl vNativeBinWpDeclK hm)
      · exact False.elim (const_lhs_not_mem_allDefEqs_i (df := df0) rfl vEqDecl hm)
      · exact False.elim (const_lhs_not_mem_allDefEqs_i (df := df0) rfl vByteArrayDeclKw hm)
      · rw [h]
        obtain ⟨_, _, _, _, hWpWFB, _⟩ := envKissat10_wf7_cert
        obtain ⟨_, h1, h2⟩ := dAddInduct_old_defeq_not_mem envKissat6_prefix_cert.1.usesOnlyDeclared
          hWpWFB.wf envKissat6_prefix_cert.2.2.2.2.2.2.2.2.1
        have h6 : budKissat6.okDefEq vUInt64DfW us := by
          have h4 : budKissat4.okDefEq vUInt64DfW us := by simp [budKissat4, budAddDefn]
          obtain ⟨ha5, hb5⟩ :=
            const_lhs_not_in_induct_defeqs (df := vUInt64DfW) rfl vByteArrayDeclKw
          have h5 : budKissat5.okDefEq vUInt64DfW us := by
            dsimp only [budKissat5, addInductBudget]; rw [ite_eq_right ha5, ite_eq_right hb5]
            exact h4
          obtain ⟨ha6, hb6⟩ := const_lhs_not_in_induct_defeqs (df := vUInt64DfW) rfl vEqDecl
          dsimp only [budKissat6, addInductBudget]; rw [ite_eq_right ha6, ite_eq_right hb6]
          exact h5
        have h7 : budKissat7.okDefEq vUInt64DfW us := by
          dsimp only [budKissat7, addInductBudget]; rw [ite_eq_right h1, ite_eq_right h2]; exact h6
        have h8 : budKissat8.okDefEq vUInt64DfW us := by
          dsimp only [budKissat8, budAddDefn]
          by_cases h0 : vUInt64DfW = vEvalNativeBinRcDfK
          · rw [ite_eq_left h0]; exact trivial
          · rw [ite_eq_right h0]; exact h7
        dsimp only [budKissat10, budAddConst, budKissat9, budAddDefn]
        by_cases h0 : vUInt64DfW = vBvSolveRcDfK
        · rw [ite_eq_left h0]; exact trivial
        · rw [ite_eq_right h0]; exact h8
      · exact False.elim (const_lhs_not_mem_allDefEqs_i (df := df0) rfl vStringDeclKw hm)
      · exact False.elim (const_lhs_not_mem_allDefEqs_i (df := df0) rfl vNatDecl hm)⟩

/-! ## 3. `IsNonRec1FieldStructInEnv` Certificate for BOTH `String` & `ByteArray` -/

/-- Proves `IsNonRec1FieldStructInEnv` (including `structEta` and `projRed`) for BOTH `String`
and `ByteArray` in `envKissat10` (`<= std3`, `0` CR!). -/
theorem kissat10_structs_in_env_cert :
    IsNonRec1FieldStructInEnv InBound8 budKissat10 envKissat10 ocKissat6
      vNameString vNameStringMkW (.const vNameNat []) ∧
    IsNonRec1FieldStructInEnv InBound8 budKissat10 envKissat10 ocKissat6
      vNameByteArrayW vNameByteArrayMkW (.const vNameNat []) := by
  obtain ⟨_, hN, _, _, _, hStr, hStrMk, hStrRec, _, hBA, hBAMk, hBARec, _⟩ :=
    envKissat10_consts_and_recs_cert
  obtain ⟨hOkN10, _, _, hOkStr10, hOkStrMk10, _, hOkBA10, hOkBAMk10, _, _, _, _, _, _, _,
    hStrOkR, hBAOkR, _⟩ := envKissat10_budgets_cert
  obtain ⟨_, _, _, _, hWpWFB, _⟩ := envKissat10_wf7_cert
  have hNatT : HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat6 0 (fun _ => 0) []
      (.const vNameNat []) (.sort (.succ .zero)) :=
    .constDF hN rfl rfl (by simp) (by simp) .nil hOkN10
  have hNat13 : envKissat10.HasType 0 [] (.const vNameNat []) (.sort (.succ .zero)) :=
    .constDF hN rfl rfl (by simp) (by simp) .nil
  have hBudDF : ∀ {df : VDefEq}, envKissat6.defeqs df → budKissat6.okDefEq df [] →
      budKissat10.okDefEq df [] := fun {df} hd6 hok6 => by
    obtain ⟨_, h1, h2⟩ := dAddInduct_old_defeq_not_mem envKissat6_prefix_cert.1.usesOnlyDeclared
      hWpWFB.wf hd6
    have h7 : budKissat7.okDefEq df [] := by
      dsimp only [budKissat7, addInductBudget]; rw [ite_eq_right h1, ite_eq_right h2]; exact hok6
    have h8 : budKissat8.okDefEq df [] := by
      dsimp only [budKissat8, budAddDefn]; by_cases h : df = vEvalNativeBinRcDfK
      · rw [ite_eq_left h]; exact trivial
      · rw [ite_eq_right h]; exact h7
    dsimp only [budKissat10, budAddConst, budKissat9, budAddDefn]
    by_cases h : df = vBvSolveRcDfK
    · rw [ite_eq_left h]; exact trivial
    · rw [ite_eq_right h]; exact h8
  have hStrRecEq : vStringDeclKw.recTypeExpr 0 (vStringDeclKw.types[0]'(by decide)) =
      .forallE (.forallE (.const vNameString []) (.sort (.param 0)))
        (.forallE (.forallE (.const vNameNat [])
          (.app (.bvar 1) (.app (.const vNameStringMkW []) (.bvar 0))))
          (.forallE (.const vNameString []) (.app (.bvar 2) (.bvar 0)))) := by
    have hns : VName.mkStr1 "String" ≠ vNameNat :=
      vName_ne_of_root_i (ra := "String") (rb := "Nat") rfl rfl (by decide)
    simp [VInductDecl.recTypeExpr, VInductDecl.motiveTele, VInductDecl.motiveBase,
      VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.recFieldsOf,
      VInductDecl.recFieldsOf.go, VInductDecl.allCtors, VInductDecl.allCtors.go,
      VInductDecl.indLvlsInRec, VInductDecl.elimLevel, VInductDecl.shiftRec, VInductDecl.indNames,
      VInductDecl.hasIndOcc, VInductDecl.numParams, VInductDecl.ihBase, vStringDeclKw,
      VExpr.foralls, VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL, VLevel.params,
      VExpr.hasConst, vNameString, vNameStringMkW, hns.symm]
  have hBARecEq : vByteArrayDeclKw.recTypeExpr 0 (vByteArrayDeclKw.types[0]'(by decide)) =
      .forallE (.forallE (.const vNameByteArrayW []) (.sort (.param 0)))
        (.forallE (.forallE (.const vNameNat [])
          (.app (.bvar 1) (.app (.const vNameByteArrayMkW []) (.bvar 0))))
          (.forallE (.const vNameByteArrayW []) (.app (.bvar 2) (.bvar 0)))) := by
    have hnb : VName.mkStr1 "ByteArray" ≠ vNameNat :=
      vName_ne_of_root_i (ra := "ByteArray") (rb := "Nat") rfl rfl (by decide)
    simp [VInductDecl.recTypeExpr, VInductDecl.motiveTele, VInductDecl.motiveBase,
      VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.recFieldsOf,
      VInductDecl.recFieldsOf.go, VInductDecl.allCtors, VInductDecl.allCtors.go,
      VInductDecl.indLvlsInRec, VInductDecl.elimLevel, VInductDecl.shiftRec, VInductDecl.indNames,
      VInductDecl.hasIndOcc, VInductDecl.numParams, VInductDecl.ihBase, vByteArrayDeclKw,
      VExpr.foralls, VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL, VLevel.params,
      VExpr.hasConst, vNameByteArrayW, vNameByteArrayMkW, hnb.symm]
  obtain ⟨hEqT, hBA_all, hStr_all, _⟩ := vInduct_allDefEqs_hasRoot_i
  have hNotMem : ∀ {d1 d2 : VInductDecl} {r2 : String} {df : VDefEq},
      (∀ x ∈ d1.allDefEqs,
        x.lhs.hasConst (fun n => vNameRootI n == some r2.toUTF8.toList) = false) →
      (∀ x ∈ d2.allDefEqs,
        x.lhs.hasConst (fun n => vNameRootI n == some r2.toUTF8.toList) = true) →
      df ∈ d1.allDefEqs →
      ¬ (df ∈ d2.iotaDefEqs ∨ df ∈ d2.kDefEq?.toList) ∧
      ¬ (df ∈ d2.structEtaDefEq?.toList ∨ df ∈ d2.projRedDefEqs ∨ df ∈ d2.unitEqDefEq?.toList) := by
    intro d1 d2 r2 df h1 h2 hm
    have hnot : df ∉ d2.allDefEqs := fun h => by
      have ha := h1 df hm; have hb := h2 df h; rw [ha] at hb; cases hb
    refine ⟨fun h => hnot (by
        simp only [VInductDecl.allDefEqs, List.mem_append]
        rcases h with h | h
        · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))),
      fun h => hnot (by
        simp only [VInductDecl.allDefEqs, List.mem_append]
        rcases h with h | h | h
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h)⟩
  have hNS : vNameNat ≠ vNameString :=
    vName_ne_of_root_i (ra := "Nat") (rb := "String") rfl rfl (by decide)
  have hNB : vNameNat ≠ VName.mkStr1 "ByteArray" :=
    vName_ne_of_root_i (ra := "Nat") (rb := "ByteArray") rfl rfl (by decide)
  have hStrDFs : ∀ df, (df ∈ vStringDeclKw.structEtaDefEq?.toList ∨
      df ∈ vStringDeclKw.projRedDefEqs) →
      envKissat10.defeqs df ∧ budKissat10.okDefEq df [] := by
    intro df hmem
    have hall : df ∈ vStringDeclKw.allDefEqs := by
      simp only [VInductDecl.allDefEqs, List.mem_append]
      rcases hmem with h | h
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
    have hUv0 : df.uvars = 0 := by
      rcases hmem with h | h <;>
      simp [VInductDecl.structEtaDefEq?, VInductDecl.projRedDefEqs, VInductDecl.isNonRecStruct,
        VInductDecl.isRec, VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst,
        vStringDeclKw, hNS] at h <;>
      · subst h; rfl
    have hnot1 : ¬ (df ∈ vStringDeclKw.iotaDefEqs ∨ df ∈ vStringDeclKw.kDefEq?.toList) := by
      rintro (h | h)
      · simp [VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go, VInductDecl.mkIotaDefEq,
          VInductDecl.allCtors, VInductDecl.allCtors.go, vStringDeclKw] at h
        rw [h] at hUv0; simp [VInductDecl.recUvars] at hUv0
      · simp [VInductDecl.kDefEq?, vStringDeclKw] at h
    obtain ⟨ha5, hb5⟩ := hNotMem (r2 := "ByteArray") (fun x hx => (hStr_all x hx).2.1)
      (fun x hx => (hBA_all x hx).1) hall
    obtain ⟨ha6, hb6⟩ := hNotMem (r2 := "Eq") (fun x hx => (hStr_all x hx).2.2) hEqT hall
    have hd6 : envKissat6.defeqs df :=
      (addInduct_defeqs_iff_i vEqDecl envKissat5 df).mpr
        (Or.inl ((addInduct_defeqs_iff_i vByteArrayDeclKw envKissat4 df).mpr
          (Or.inl (Or.inl ((addInduct_defeqs_iff_i vStringDeclKw envKissat2 df).mpr
            (Or.inr hall))))))
    have hd10 : envKissat10.defeqs df :=
      Or.inl (Or.inl ((addInduct_defeqs_iff_i vNativeBinWpDeclK envKissat6 df).mpr (Or.inl hd6)))
    have hok3 : budKissat3.okDefEq df [] := by
      dsimp only [budKissat3, addInductBudget]
      rw [ite_eq_right hnot1, ite_eq_left
        (by rcases hmem with h | h; exact Or.inl h; exact Or.inr (Or.inl h))]
      trivial
    have hok4 : budKissat4.okDefEq df [] := by
      dsimp only [budKissat4, budAddDefn]; by_cases h : df = vUInt64DfW
      · rw [ite_eq_left h]; exact trivial
      · rw [ite_eq_right h]; exact hok3
    have hok5 : budKissat5.okDefEq df [] := by
      dsimp only [budKissat5, addInductBudget]; rw [ite_eq_right ha5, ite_eq_right hb5]; exact hok4
    have hok6 : budKissat6.okDefEq df [] := by
      dsimp only [budKissat6, addInductBudget]; rw [ite_eq_right ha6, ite_eq_right hb6]; exact hok5
    exact ⟨hd10, hBudDF hd6 hok6⟩
  have hBADFs : ∀ df, (df ∈ vByteArrayDeclKw.structEtaDefEq?.toList ∨
      df ∈ vByteArrayDeclKw.projRedDefEqs) →
      envKissat10.defeqs df ∧ budKissat10.okDefEq df [] := by
    intro df hmem
    have hall : df ∈ vByteArrayDeclKw.allDefEqs := by
      simp only [VInductDecl.allDefEqs, List.mem_append]
      rcases hmem with h | h
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
    have hUv0 : df.uvars = 0 := by
      rcases hmem with h | h <;>
      simp [VInductDecl.structEtaDefEq?, VInductDecl.projRedDefEqs, VInductDecl.isNonRecStruct,
        VInductDecl.isRec, VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst,
        vByteArrayDeclKw, hNB] at h <;>
      · subst h; rfl
    have hnot1 : ¬ (df ∈ vByteArrayDeclKw.iotaDefEqs ∨ df ∈ vByteArrayDeclKw.kDefEq?.toList) := by
      rintro (h | h)
      · simp [VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go, VInductDecl.mkIotaDefEq,
          VInductDecl.allCtors, VInductDecl.allCtors.go, vByteArrayDeclKw] at h
        rw [h] at hUv0; simp [VInductDecl.recUvars] at hUv0
      · simp [VInductDecl.kDefEq?, vByteArrayDeclKw] at h
    obtain ⟨ha6, hb6⟩ := hNotMem (r2 := "Eq") (fun x hx => (hBA_all x hx).2) hEqT hall
    have hd6 : envKissat6.defeqs df :=
      (addInduct_defeqs_iff_i vEqDecl envKissat5 df).mpr
        (Or.inl ((addInduct_defeqs_iff_i vByteArrayDeclKw envKissat4 df).mpr (Or.inr hall)))
    have hd10 : envKissat10.defeqs df :=
      Or.inl (Or.inl ((addInduct_defeqs_iff_i vNativeBinWpDeclK envKissat6 df).mpr (Or.inl hd6)))
    have hok5 : budKissat5.okDefEq df [] := by
      dsimp only [budKissat5, addInductBudget]
      rw [ite_eq_right hnot1, ite_eq_left
        (by rcases hmem with h | h; exact Or.inl h; exact Or.inr (Or.inl h))]
      trivial
    have hok6 : budKissat6.okDefEq df [] := by
      dsimp only [budKissat6, addInductBudget]; rw [ite_eq_right ha6, ite_eq_right hb6]; exact hok5
    exact ⟨hd10, hBudDF hd6 hok6⟩
  have hStrEtaMem :
      ⟨0, .lam (.const vNameString []) (.bvar 0),
        .lam (.const vNameString []) (.app (.const vNameStringMkW [])
          (.app (.app (.app (.const vNameString.mkRec [.succ .zero])
            (.lam (.const vNameString []) (.const vNameNat [])))
            (.lam (.const vNameNat []) (.bvar 0))) (.bvar 0))),
        .forallE (.const vNameString []) (.const vNameString [])⟩ ∈
      vStringDeclKw.structEtaDefEq?.toList := by
    simp [VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct, VInductDecl.isRec,
      VInductDecl.hasIndOcc, VInductDecl.indNames, VInductDecl.indLvls, VInductDecl.numParams,
      VExpr.hasConst, mkStructProjs, VExpr.foralls, VExpr.lams, VExpr.apps,
      VExpr.bvars, VExpr.instL, VExpr.instList, VLevel.inst, VLevel.params,
      vStringDeclKw, vNameStringMkW, hNS]
  have hStrProjMem :
      ⟨0, .lam (.const vNameNat [])
          (.app (.app (.app (.const vNameString.mkRec [.succ .zero])
            (.lam (.const vNameString []) (.const vNameNat [])))
            (.lam (.const vNameNat []) (.bvar 0)))
            (.app (.const vNameStringMkW []) (.bvar 0))),
        .lam (.const vNameNat []) (.bvar 0),
        .forallE (.const vNameNat []) (.const vNameNat [])⟩ ∈
      vStringDeclKw.projRedDefEqs := by
    simp [VInductDecl.projRedDefEqs, VInductDecl.isNonRecStruct, VInductDecl.isRec,
      VInductDecl.hasIndOcc, VInductDecl.indNames, VInductDecl.indLvls, VInductDecl.numParams,
      VExpr.hasConst, mkStructProjs, mkStructProj, VExpr.foralls, VExpr.lams, VExpr.apps,
      VExpr.bvars, VExpr.liftN, VExpr.instL, VExpr.instList, VLevel.inst, VLevel.params,
      vStringDeclKw, vNameStringMkW, hNS]
  have hBAEtaMem :
      ⟨0, .lam (.const vNameByteArrayW []) (.bvar 0),
        .lam (.const vNameByteArrayW []) (.app (.const vNameByteArrayMkW [])
          (.app (.app (.app (.const vNameByteArrayW.mkRec [.succ .zero])
            (.lam (.const vNameByteArrayW []) (.const vNameNat [])))
            (.lam (.const vNameNat []) (.bvar 0))) (.bvar 0))),
        .forallE (.const vNameByteArrayW []) (.const vNameByteArrayW [])⟩ ∈
      vByteArrayDeclKw.structEtaDefEq?.toList := by
    simp [VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct, VInductDecl.isRec,
      VInductDecl.hasIndOcc, VInductDecl.indNames, VInductDecl.indLvls, VInductDecl.numParams,
      VExpr.hasConst, mkStructProjs, VExpr.foralls, VExpr.lams, VExpr.apps,
      VExpr.bvars, VExpr.instL, VExpr.instList, VLevel.inst, VLevel.params,
      vByteArrayDeclKw, vNameByteArrayW, vNameByteArrayMkW, hNB]
  have hBAProjMem :
      ⟨0, .lam (.const vNameNat [])
          (.app (.app (.app (.const vNameByteArrayW.mkRec [.succ .zero])
            (.lam (.const vNameByteArrayW []) (.const vNameNat [])))
            (.lam (.const vNameNat []) (.bvar 0)))
            (.app (.const vNameByteArrayMkW []) (.bvar 0))),
        .lam (.const vNameNat []) (.bvar 0),
        .forallE (.const vNameNat []) (.const vNameNat [])⟩ ∈
      vByteArrayDeclKw.projRedDefEqs := by
    simp [VInductDecl.projRedDefEqs, VInductDecl.isNonRecStruct, VInductDecl.isRec,
      VInductDecl.hasIndOcc, VInductDecl.indNames, VInductDecl.indLvls, VInductDecl.numParams,
      VExpr.hasConst, mkStructProjs, mkStructProj, VExpr.foralls, VExpr.lams, VExpr.apps,
      VExpr.bvars, VExpr.liftN, VExpr.instL, VExpr.instList, VLevel.inst, VLevel.params,
      vByteArrayDeclKw, vNameByteArrayW, vNameByteArrayMkW, hNB]
  refine ⟨⟨⟨by simp [VExpr.LevelWF], trivial⟩, hStr, hStrMk, hStrRecEq ▸ hStrRec,
      hOkStr10, hOkStrMk10, (hStrOkR 1).mpr (by omega),
      fun u hu => by have := (hStrOkR u).mp hu; show u ≤ 8; omega,
      hNatT, hNat13,
      Or.inl ⟨vStringDeclKw.types[0]'(by decide),
        (vStringDeclKw.types[0]'(by decide)).ctors[0]'(by decide), rfl, rfl, rfl, rfl, rfl, rfl,
        by simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc,
          VInductDecl.indNames, VExpr.hasConst, vStringDeclKw, hNS],
        Nat.zero_lt_one,
        by simp [VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst, vStringDeclKw, hNS],
        Or.inl (fun _ => Nat.zero_lt_one)⟩,
      (hStrDFs _ (Or.inl hStrEtaMem)).1, (hStrDFs _ (Or.inl hStrEtaMem)).2,
      (hStrDFs _ (Or.inr hStrProjMem)).1, (hStrDFs _ (Or.inr hStrProjMem)).2⟩,
    ⟨⟨by simp [VExpr.LevelWF], trivial⟩, hBA, hBAMk, hBARecEq ▸ hBARec,
      hOkBA10, hOkBAMk10, (hBAOkR 1).mpr (by omega),
      fun u hu => by have := (hBAOkR u).mp hu; show u ≤ 8; omega,
      hNatT, hNat13,
      Or.inr ⟨vByteArrayDeclKw.types[0]'(by decide),
        (vByteArrayDeclKw.types[0]'(by decide)).ctors[0]'(by decide), rfl, rfl, rfl, rfl, rfl, rfl,
        by simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc,
          VInductDecl.indNames, VExpr.hasConst, vByteArrayDeclKw, hNB],
        Nat.zero_lt_one,
        by simp [VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst,
          vByteArrayDeclKw, hNB],
        Or.inl (fun _ => Nat.zero_lt_one)⟩,
      (hBADFs _ (Or.inl hBAEtaMem)).1, (hBADFs _ (Or.inl hBAEtaMem)).2,
      (hBADFs _ (Or.inr hBAProjMem)).1, (hBADFs _ (Or.inr hBAProjMem)).2⟩⟩

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 envKissat10_wf8_cert
#assert_std3 envKissat10_consts_and_recs_cert
#assert_std3 envKissat10_budgets_cert
#assert_std3 envKissat10_allInv_cert
#assert_std3 kissat10_structs_in_env_cert

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaWitnessInv
