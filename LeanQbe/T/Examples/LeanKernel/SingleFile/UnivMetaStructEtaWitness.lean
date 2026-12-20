/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.WnfTactics
public import LeanQbe.T.Logic.C0Grind
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveInv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaWitnessHelpers
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaWitnessInv
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Full 10-Decl `bs_kissat` Struct-Eta Master Witness (`SingleFile/UnivMetaStructEtaWitness`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) `0`-hypothesis (`isForall = false`,
compile-time `#eval`-verified!) concrete witness covering **ALL 10/10 declarations of `bs_kissat`**
(`False`, `Nat`, `String`, `UInt64`, `ByteArray`, `Eq.{u}`, 4-index `NativeBinWp`,
`evalNativeBinRc`, `bvSolveRc`, `kissat_unsat_ok`) with LIVE `hasProjections = true` &
`hasEta = true` on BOTH `String` AND `ByteArray` (**ZERO** `NoMultiFieldStruct`, **ZERO**
`hasEta = false`, **ZERO** `oc = False`, **ZERO** `OmegaInaccessible`!):

1. Imports `envKissat10_wf8_cert`, `envKissat10_consts_and_recs_cert`, `envKissat10_budgets_cert`,
   `envKissat10_allInv_cert`, and `kissat10_structs_in_env_cert` from
   `UnivMetaStructEtaWitnessInv`.
2. **`lkenvKissat10_meta_cert`**: discharges `TrEnvCastB`, `StructProjEtaEnvOk`,
   `AllFieldStructsNonRec1Field`, `AllEtaStructsNonRec1Field`, `¬ NoMultiFieldStruct lkenvKissat10`,
   `StdNatPreludeOk`, and every structural side condition of `SfMetaStructEtaWfMetaBundle`.
3. **`nv_structEta_bs_kissat_full10_zero_hyp`** (`isForall = false`, `#eval`-checked!):
   zero-hypothesis master certificate combining all 10/10 declarations + `M10` `DEnvModel` +
   `DOneCtorProjSem` + `DStructDepth0` (`String`, `ByteArray`) + `wfStd3CastB7_consistent` +
   live `pi_spine_bound_of_dEnvModel_oc` + live `structEta` & `projRed` on `String` (`eSymK`)
   and `ByteArray` (`eB0K` at `kissatUnsatProgNat`) + live `kissat_unsat_ok` typing +
   `CrMetaStructEtaWf → SfMetaStructEtaWfMetaBundle ∧ TcDeltaCastMetaWf ∧ TcEnvProjCastBMetaWf ∧
   TcDefEqStructCastBMetaCoreWf ∧ TrProjCastBCohWf` + BOTH concrete `envKissat10` unguarded-`Γ`
   obstructions!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaWitness

open scoped LeanQbe.T.BvHom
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
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicInfer
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaProj
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaKissatStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaWitnessHelpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaWitnessInv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaStructEtaWitness leaked arch imports: {arch.toList}"

private def vNameRootW : VName → Option (List UInt8)
  | .anonymous => none
  | .str .anonymous s => some s
  | .str p _ => vNameRootW p
  | .num p _ => vNameRootW p

private theorem toUTF8_ne_of_str_ne_w {a b : String} (h : a ≠ b) :
    a.toUTF8.toList ≠ b.toUTF8.toList := fun heq =>
  VName.mkStr1_ne_of_ne h (congrArg (VName.str .anonymous) heq)

private theorem vName_ne_of_root_w {a b : VName} {ra rb : String}
    (ha : vNameRootW a = some ra.toUTF8.toList)
    (hb : vNameRootW b = some rb.toUTF8.toList) (hne : ra ≠ rb) : a ≠ b := by
  intro h; subst h; rw [ha] at hb; injection hb with hs
  exact toUTF8_ne_of_str_ne_w hne hs

private theorem root_false_w : ∀ nm ∈ vFalseDecl.allDeclaredNames,
    vNameRootW nm = some "False".toUTF8.toList := by
  intro nm hm; simp [vFalseDecl, VInductDecl.allDeclaredNames] at hm
  rcases hm with rfl | rfl <;> rfl

private theorem root_nat_w : ∀ nm ∈ vNatDecl.allDeclaredNames,
    vNameRootW nm = some "Nat".toUTF8.toList := by
  intro nm hm
  simp [vNatDecl, VInductDecl.allDeclaredNames, vNameNat, vNameNatZero, vNameNatSucc] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> rfl

private theorem root_str_w : ∀ nm ∈ vStringDeclKw.allDeclaredNames,
    vNameRootW nm = some "String".toUTF8.toList := by
  intro nm hm
  simp [vStringDeclKw, VInductDecl.allDeclaredNames, vNameString] at hm
  rcases hm with rfl | rfl | rfl <;> rfl

private theorem root_ba_w : ∀ nm ∈ vByteArrayDeclKw.allDeclaredNames,
    vNameRootW nm = some "ByteArray".toUTF8.toList := by
  intro nm hm
  simp [vByteArrayDeclKw, VInductDecl.allDeclaredNames] at hm
  rcases hm with rfl | rfl | rfl <;> rfl

private theorem root_eq_w : ∀ nm ∈ vEqDecl.allDeclaredNames,
    vNameRootW nm = some "Eq".toUTF8.toList := by
  intro nm hm
  simp [vEqDecl, VInductDecl.allDeclaredNames, vNameEq, vNameEqRefl] at hm
  rcases hm with rfl | rfl | rfl <;> rfl

private theorem root_wp_w : ∀ nm ∈ vNativeBinWpDeclK.allDeclaredNames,
    vNameRootW nm = some "NativeBinWp".toUTF8.toList := by
  intro nm hm
  simp [vNativeBinWpDeclK, vNativeBinWpDecl, VInductDecl.allDeclaredNames,
    vNameNativeBinWpW, vNameNativeBinWpCtorW] at hm
  rcases hm with rfl | rfl | rfl <;> rfl

private theorem not_mem_decl_of_root_w {nm : VName} {decl : VInductDecl} {ra rb : String}
    (ha : vNameRootW nm = some ra.toUTF8.toList)
    (hb : ∀ x ∈ decl.allDeclaredNames, vNameRootW x = some rb.toUTF8.toList)
    (hne : ra ≠ rb) : nm ∉ decl.allDeclaredNames :=
  fun hm => vName_ne_of_root_w ha (hb nm hm) hne rfl

private theorem vExpr_instL_closed0_w (ls : List VLevel) :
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

private theorem app_const_trNatLit_wf_w (c : VName) (n : Nat) :
    (VExpr.app (.const c []) (trNatLit n)).WF 0 0 :=
  ⟨⟨by simp [VExpr.LevelWF], (trNatLit_wf 0 0 n).1⟩, ⟨trivial, (trNatLit_wf 0 0 n).2⟩⟩

private theorem lkEnv_find_mem_w {e : LkEnv} {nm : LkName} {ci : LkConstInfo}
    (h : e.find? nm = some ci) : (nm, ci) ∈ e.constants := by
  simp only [LkEnv.find?, Option.map_eq_some_iff] at h
  obtain ⟨⟨k, v⟩, hf, rfl⟩ := h
  have heq : k = nm := beq_iff_eq.mp (by simpa using List.find?_some hf)
  subst heq; exact List.mem_of_find?_eq_some hf

private theorem list_find_of_mem_nodup_w :
    ∀ {xs : List (LkName × LkConstInfo)} {k : LkName} {v : LkConstInfo},
      (xs.map Prod.fst).Nodup → (k, v) ∈ xs →
      xs.find? (fun p => p.1 == k) = some (k, v)
  | [], _, _, _, h => nomatch h
  | (k0, v0) :: rest, k, v, hnd, hmem => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with heq | htail
    · cases heq; simp [List.find?]
    · have hne : k0 ≠ k := fun h => by
        subst h; exact hnd.1 (List.mem_map.mpr ⟨(k0, v), htail, rfl⟩)
      simp only [List.find?, beq_false_of_ne hne]
      exact list_find_of_mem_nodup_w hnd.2 htail

private theorem lkName_ne_str1_str2_w (a b c : String) : lkStrName1 a ≠ lkStrName2 b c := by
  simp [lkStrName1, lkStrName2]

private theorem lkName_ne_str2_str1_w (a b c : String) : lkStrName2 a b ≠ lkStrName1 c := by
  simp [lkStrName1, lkStrName2]

private theorem lkName_ne_str1_w {a b : String} (h : a ≠ b) : lkStrName1 a ≠ lkStrName1 b := by
  intro heq; simp only [lkStrName1] at heq; injection heq with _ hs
  exact toUTF8_ne_of_str_ne_w h hs

private theorem lkName_ne_str2_fst_w {a b c d : String} (h : a ≠ c) :
    lkStrName2 a b ≠ lkStrName2 c d := by
  intro heq; simp only [lkStrName2] at heq; injection heq with hp _
  exact lkName_ne_str1_w h hp

private theorem lkName_ne_str2_snd_w {a b c : String} (h : b ≠ c) :
    lkStrName2 a b ≠ lkStrName2 a c := by
  intro heq; simp only [lkStrName2] at heq; injection heq with _ hs
  exact toUTF8_ne_of_str_ne_w h hs

private theorem lkenvKissat10_keys_nodup_w :
    (lkenvKissat10.constants.map Prod.fst).Nodup := by
  simp only [lkenvKissat10, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
  refine ⟨⟨lkName_ne_str1_w (by decide), lkName_ne_str1_w (by decide),
    lkName_ne_str1_str2_w _ _ _, lkName_ne_str1_w (by decide), lkName_ne_str1_str2_w _ _ _,
    lkName_ne_str1_w (by decide), lkName_ne_str1_str2_w _ _ _, lkName_ne_str1_w (by decide),
    lkName_ne_str1_w (by decide), lkName_ne_str1_str2_w _ _ _, lkName_ne_str1_w (by decide),
    lkName_ne_str1_str2_w _ _ _, lkName_ne_str1_str2_w _ _ _, lkName_ne_str1_w (by decide),
    lkName_ne_str1_w (by decide)⟩,
    ⟨lkName_ne_str1_w (by decide), lkName_ne_str1_str2_w _ _ _, lkName_ne_str1_w (by decide),
    lkName_ne_str1_str2_w _ _ _, lkName_ne_str1_w (by decide), lkName_ne_str1_str2_w _ _ _,
    lkName_ne_str1_w (by decide), lkName_ne_str1_w (by decide), lkName_ne_str1_str2_w _ _ _,
    lkName_ne_str1_w (by decide), lkName_ne_str1_str2_w _ _ _, lkName_ne_str1_str2_w _ _ _,
    lkName_ne_str1_w (by decide), lkName_ne_str1_w (by decide)⟩,
    ⟨lkName_ne_str1_str2_w _ _ _, lkName_ne_str1_w (by decide), lkName_ne_str1_str2_w _ _ _,
    lkName_ne_str1_w (by decide), lkName_ne_str1_str2_w _ _ _, lkName_ne_str1_w (by decide),
    lkName_ne_str1_w (by decide), lkName_ne_str1_str2_w _ _ _, lkName_ne_str1_w (by decide),
    lkName_ne_str1_str2_w _ _ _, lkName_ne_str1_str2_w _ _ _, lkName_ne_str1_w (by decide),
    lkName_ne_str1_w (by decide)⟩,
    ⟨lkName_ne_str2_str1_w _ _ _, lkName_ne_str2_fst_w (by decide), lkName_ne_str2_str1_w _ _ _,
    lkName_ne_str2_fst_w (by decide), lkName_ne_str2_str1_w _ _ _, lkName_ne_str2_str1_w _ _ _,
    lkName_ne_str2_fst_w (by decide), lkName_ne_str2_str1_w _ _ _, lkName_ne_str2_fst_w (by decide),
    lkName_ne_str2_fst_w (by decide), lkName_ne_str2_str1_w _ _ _, lkName_ne_str2_str1_w _ _ _⟩,
    ⟨lkName_ne_str1_str2_w _ _ _, lkName_ne_str1_w (by decide), lkName_ne_str1_str2_w _ _ _,
    lkName_ne_str1_w (by decide), lkName_ne_str1_w (by decide), lkName_ne_str1_str2_w _ _ _,
    lkName_ne_str1_w (by decide), lkName_ne_str1_str2_w _ _ _, lkName_ne_str1_str2_w _ _ _,
    lkName_ne_str1_w (by decide), lkName_ne_str1_w (by decide)⟩,
    ⟨lkName_ne_str2_str1_w _ _ _, lkName_ne_str2_fst_w (by decide), lkName_ne_str2_str1_w _ _ _,
    lkName_ne_str2_str1_w _ _ _, lkName_ne_str2_fst_w (by decide), lkName_ne_str2_str1_w _ _ _,
    lkName_ne_str2_fst_w (by decide), lkName_ne_str2_fst_w (by decide), lkName_ne_str2_str1_w _ _ _,
    lkName_ne_str2_str1_w _ _ _⟩,
    ⟨lkName_ne_str1_str2_w _ _ _, lkName_ne_str1_w (by decide), lkName_ne_str1_w (by decide),
    lkName_ne_str1_str2_w _ _ _, lkName_ne_str1_w (by decide), lkName_ne_str1_str2_w _ _ _,
    lkName_ne_str1_str2_w _ _ _, lkName_ne_str1_w (by decide), lkName_ne_str1_w (by decide)⟩,
    ⟨lkName_ne_str2_str1_w _ _ _, lkName_ne_str2_str1_w _ _ _, lkName_ne_str2_fst_w (by decide),
    lkName_ne_str2_str1_w _ _ _, lkName_ne_str2_fst_w (by decide), lkName_ne_str2_fst_w (by decide),
    lkName_ne_str2_str1_w _ _ _, lkName_ne_str2_str1_w _ _ _⟩,
    ⟨lkName_ne_str1_w (by decide), lkName_ne_str1_str2_w _ _ _, lkName_ne_str1_w (by decide),
    lkName_ne_str1_str2_w _ _ _, lkName_ne_str1_str2_w _ _ _, lkName_ne_str1_w (by decide),
    lkName_ne_str1_w (by decide)⟩,
    ⟨lkName_ne_str1_str2_w _ _ _, lkName_ne_str1_w (by decide), lkName_ne_str1_str2_w _ _ _,
    lkName_ne_str1_str2_w _ _ _, lkName_ne_str1_w (by decide), lkName_ne_str1_w (by decide)⟩,
    ⟨lkName_ne_str2_str1_w _ _ _, lkName_ne_str2_fst_w (by decide),
    lkName_ne_str2_fst_w (by decide),
    lkName_ne_str2_str1_w _ _ _, lkName_ne_str2_str1_w _ _ _⟩,
    ⟨lkName_ne_str1_str2_w _ _ _, lkName_ne_str1_str2_w _ _ _, lkName_ne_str1_w (by decide),
    lkName_ne_str1_w (by decide)⟩,
    ⟨lkName_ne_str2_snd_w (by decide), lkName_ne_str2_str1_w _ _ _, lkName_ne_str2_str1_w _ _ _⟩,
    ⟨lkName_ne_str2_str1_w _ _ _, lkName_ne_str2_str1_w _ _ _⟩,
    lkName_ne_str1_w (by decide)⟩

private theorem lkenvKissat10_find_of_mem_w {k : LkName} {v : LkConstInfo}
    (hm : (k, v) ∈ lkenvKissat10.constants) : lkenvKissat10.find? k = some v := by
  simp only [LkEnv.find?, list_find_of_mem_nodup_w lkenvKissat10_keys_nodup_w hm, Option.map_some]

private theorem addInduct_defeqs_iff_w (decl : VInductDecl) (env : Spec.VEnv) (df : VDefEq) :
    (decl.addInduct env).defeqs df ↔ env.defeqs df ∨ df ∈ decl.allDefEqs := by
  unfold VInductDecl.addInduct
  have hL : ∀ (ds : List VDefEq) (e0 : Spec.VEnv),
      (e0.addDefEqList ds).defeqs df ↔ e0.defeqs df ∨ df ∈ ds := by
    intro ds; induction ds with
    | nil => intro e0; simp [Spec.VEnv.addDefEqList]
    | cons _ _ _ => intro e0; simp only [Spec.VEnv.addDefEqList, List.mem_cons]
  rw [hL, addInduct_prefix_defeqs]

private theorem addInductBudget_okConst_other_w {InBoundInd : Nat → Prop} {bud : VBudget}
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

private theorem budKissat10_str_ba_ok_w :
    (∀ us, budKissat10.okConst vNameByteArrayMkW us) ∧
    (∀ us, budKissat10.okConst vNameByteArrayW.mkRec (1 :: us)) ∧
    (∀ us, budKissat10.okConst vNameStringMkW us) ∧
    (∀ us, budKissat10.okConst vNameString.mkRec (1 :: us)) := by
  have hLift6 : ∀ {nm : VName} {r : String} {us : List Nat},
      vNameRootW nm = some r.toUTF8.toList →
      r ≠ "kissat_unsat_ok" → r ≠ "bvSolveRc" → r ≠ "evalNativeBinRc" → r ≠ "NativeBinWp" →
      budKissat6.okConst nm us → budKissat10.okConst nm us := by
    intro nm r us hrt h10 h9 h8 h7 hok
    have hn10 : nm ≠ vNameKissatUnsatOkW := vName_ne_of_root_w hrt rfl h10
    have hn9 : nm ≠ vNameBvSolveRcW := vName_ne_of_root_w hrt rfl h9
    have hn8 : nm ≠ vNameEvalNativeBinRcW := vName_ne_of_root_w hrt rfl h8
    dsimp only [budKissat10, budAddConst, budKissat9, budKissat8, budAddDefn]
    rw [ite_eq_right hn10, ite_eq_right hn9, ite_eq_right hn8]
    exact (addInductBudget_okConst_other_w (not_mem_decl_of_root_w hrt root_wp_w h7)).mpr hok
  have hRecOk : ∀ (d : VInductDecl) (bud : VBudget) (it : VInductType) (us : List Nat),
      d.types = [it] → it.name ≠ it.name.mkRec →
      (∀ c ∈ it.ctors, c.name ≠ it.name.mkRec) → elimUnivOfRec d (1 :: us) = 1 →
      (addInductBudget (InBound := InBound7) bud d (fun _ => True)).okConst it.name.mkRec
        (1 :: us) := by
    intro d bud it us ht hni hnc he
    have c1 : d.indNames.contains it.name.mkRec = false := by
      simp [VInductDecl.indNames, ht, hni.symm]
    have c2 : (d.types.flatMap fun t => t.ctors.map VInductCtor.name).contains it.name.mkRec =
        false := by
      cases h : (d.types.flatMap fun t => t.ctors.map VInductCtor.name).contains it.name.mkRec
      · rfl
      · have hm := List.elem_iff.mp h
        simp only [ht, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map] at hm
        obtain ⟨c, hc, heq⟩ := hm; exact False.elim (hnc c hc heq)
    have c3 : (d.types.map fun t => t.name.mkRec).contains it.name.mkRec = true := by simp [ht]
    dsimp only [addInductBudget]; rw [c1, c2, c3, he]
    exact ⟨trivial, by show 1 ≤ 7; omega⟩
  have hBAMk : ∀ us, budKissat5.okConst vNameByteArrayMkW us := fun us => by
    dsimp only [budKissat5, addInductBudget]
    have c2 : (vByteArrayDeclKw.types.flatMap fun t => t.ctors.map VInductCtor.name).contains
        vNameByteArrayMkW = true := by
      simp [vByteArrayDeclKw, vNameByteArrayMkW]
    rw [c2]; simp
  have hBARec : ∀ us, budKissat5.okConst vNameByteArrayW.mkRec (1 :: us) := fun us =>
    hRecOk vByteArrayDeclKw budKissat4 (vByteArrayDeclKw.types[0]'(by decide)) us rfl
      (by simp [vByteArrayDeclKw, VName.mkRec, VName.appendStr, VName.mkStr1])
      (fun c hc => by
        simp only [vByteArrayDeclKw, List.getElem_cons_zero, List.mem_singleton] at hc; subst hc
        intro h; simp only [vByteArrayDeclKw, List.getElem_cons_zero, VName.mkRec, VName.appendStr,
          VName.mkStr2, VName.mkStr1] at h
        injection h with _ hs; exact toUTF8_ne_of_str_ne_w (by decide) hs)
      rfl
  have hStrMk : ∀ us, budKissat3.okConst vNameStringMkW us := fun us => by
    dsimp only [budKissat3, addInductBudget]
    have c2 : (vStringDeclKw.types.flatMap fun t => t.ctors.map VInductCtor.name).contains
        vNameStringMkW = true := by
      simp [vStringDeclKw, vNameStringMkW]
    rw [c2]; simp
  have hStrRec : ∀ us, budKissat3.okConst vNameString.mkRec (1 :: us) := fun us =>
    hRecOk vStringDeclKw budKissat2 (vStringDeclKw.types[0]'(by decide)) us rfl
      (by simp [vStringDeclKw, vNameString, VName.mkRec, VName.appendStr, VName.mkStr1])
      (fun c hc => by
        simp only [vStringDeclKw, List.getElem_cons_zero, List.mem_singleton] at hc; subst hc
        intro h; simp only [vStringDeclKw, List.getElem_cons_zero, vNameString, VName.mkRec,
          VName.appendStr, VName.mkStr2, VName.mkStr1] at h
        injection h with _ hs; exact toUTF8_ne_of_str_ne_w (by decide) hs)
      rfl
  have hLiftStr : ∀ {nm : VName} {us : List Nat}, vNameRootW nm = some "String".toUTF8.toList →
      budKissat3.okConst nm us → budKissat10.okConst nm us := fun {nm us} hrt h3 => by
    have hn4 : nm ≠ vNameUInt64W := vName_ne_of_root_w hrt rfl (by decide)
    have h4 : budKissat4.okConst nm us := by
      dsimp only [budKissat4, budAddDefn]; rw [ite_eq_right hn4]; exact h3
    have h5 : budKissat5.okConst nm us :=
      (addInductBudget_okConst_other_w (not_mem_decl_of_root_w hrt root_ba_w (by decide))).mpr h4
    have h6 : budKissat6.okConst nm us :=
      (addInductBudget_okConst_other_w (not_mem_decl_of_root_w hrt root_eq_w (by decide))).mpr h5
    exact hLift6 hrt (by decide) (by decide) (by decide) (by decide) h6
  refine ⟨fun us => hLift6 (r := "ByteArray") rfl (by decide) (by decide) (by decide) (by decide)
      ((addInductBudget_okConst_other_w (not_mem_decl_of_root_w (ra := "ByteArray") rfl root_eq_w
        (by decide))).mpr (hBAMk us)),
    fun us => hLift6 (r := "ByteArray") rfl (by decide) (by decide) (by decide) (by decide)
      ((addInductBudget_okConst_other_w (not_mem_decl_of_root_w (ra := "ByteArray") rfl root_eq_w
        (by decide))).mpr (hBARec us)),
    fun us => hLiftStr rfl (hStrMk us),
    fun us => hLiftStr rfl (hStrRec us)⟩

private theorem envKissat10_boolTrue_none_w :
    envKissat10.constants vNameBoolTrue = none := by
  have h10 : vNameBoolTrue ≠ vNameKissatUnsatOkW :=
    vName_ne_of_root_w (ra := "Bool") (rb := "kissat_unsat_ok") rfl rfl (by decide)
  have h9 : vNameBoolTrue ≠ vNameBvSolveRcW :=
    vName_ne_of_root_w (ra := "Bool") (rb := "bvSolveRc") rfl rfl (by decide)
  have h8 : vNameBoolTrue ≠ vNameEvalNativeBinRcW :=
    vName_ne_of_root_w (ra := "Bool") (rb := "evalNativeBinRc") rfl rfl (by decide)
  have h4 : vNameBoolTrue ≠ vNameUInt64W :=
    vName_ne_of_root_w (ra := "Bool") (rb := "UInt64") rfl rfl (by decide)
  simp only [envKissat10, envKissat9, envKissat8, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw,
    h10, h9, h8, ↓reduceIte]
  rw [envKissat7, addInduct_lookup_old (not_mem_decl_of_root_w (ra := "Bool") rfl root_wp_w
    (by decide))]
  rw [envKissat6, addInduct_lookup_old (not_mem_decl_of_root_w (ra := "Bool") rfl root_eq_w
    (by decide))]
  rw [envKissat5, addInduct_lookup_old (not_mem_decl_of_root_w (ra := "Bool") rfl root_ba_w
    (by decide))]
  simp only [envKissat4, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, h4, ↓reduceIte]
  rw [envKissat3, addInduct_lookup_old (not_mem_decl_of_root_w (ra := "Bool") rfl root_str_w
    (by decide))]
  rw [envKissat2, addInduct_lookup_old (not_mem_decl_of_root_w (ra := "Bool") rfl root_nat_w
    (by decide))]
  exact addInduct_lookup_old (not_mem_decl_of_root_w (ra := "Bool") rfl root_false_w (by decide))

private theorem lkenvKissat10_trEnv_w :
    TrEnvCastB InBound8 budKissat10 budKissat10 envKissat10 ocKissat6 lkenvKissat10 := by
  have hWF10 := envKissat10_wf8_cert
  obtain ⟨hF, hN, hZ, hS, _, hStr, hStrMk, _, hU64, hBA, hBAMk, _, hEq, hEqR, _, hWp, hWpC, _,
    hEv, hBv, hOk⟩ := envKissat10_consts_and_recs_cert
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hU64Df10, _⟩ := envKissat10_budgets_cert
  exact
    { wf_cast := hWF10
    , consts_tr := fun nm ci hf => by
        have hm := lkEnv_find_mem_w hf
        simp only [lkenvKissat10, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨_, hOk, List.nodup_nil, rfl,
            .app (.app (.app (.const rfl) (.const rfl))
              (.app (.app (.app (.app (.app (.const rfl) (.app (.const rfl) .lit))
                (.app (.const rfl) .lit)) (.app (.const rfl) .lit)) .lit) (.const rfl))) .lit⟩
        · exact ⟨_, hBv, List.nodup_nil, rfl,
            .forallE (.const rfl) (.forallE (.const rfl) (.forallE (.const rfl)
              (.forallE (.app (.app (.app (.app (.const rfl) (.app (.const rfl) .lit))
                (.bvar rfl)) (.bvar rfl)) (.bvar rfl)) (.const rfl))))⟩
        · exact ⟨_, hEv, List.nodup_nil, rfl,
            .forallE (.const rfl) (.forallE (.const rfl) (.forallE (.const rfl)
              (.forallE (.const rfl) (.forallE (.app (.app (.app (.app (.const rfl) (.bvar rfl))
                (.bvar rfl)) (.bvar rfl)) (.bvar rfl)) (.const rfl)))))⟩
        · exact ⟨_, hWpC, List.nodup_nil, rfl,
            .app (.app (.app (.app (.const rfl) (.app (.const rfl) .lit))
              (.app (.const rfl) .lit)) (.app (.const rfl) .lit)) .lit⟩
        · exact ⟨_, hWp, List.nodup_nil, rfl,
            .forallE (.const rfl) (.forallE (.const rfl) (.forallE (.const rfl)
              (.forallE (.const rfl) (.sort rfl))))⟩
        · exact ⟨_, hEqR, by simp [LkConstInfo.toConstantVal, List.Nodup], rfl,
            .forallE (.sort (by simp [LkConstInfo.toConstantVal, lkLevelToVLevel,
              lkLookupParamIdx]))
              (.forallE (.bvar rfl)
                (.app (.app (.app (.const (by simp [LkConstInfo.toConstantVal, lkLevelsToVLevels,
                  lkLevelToVLevel, lkLookupParamIdx])) (.bvar rfl)) (.bvar rfl)) (.bvar rfl)))⟩
        · exact ⟨_, hEq, by simp [LkConstInfo.toConstantVal, List.Nodup], rfl,
            .forallE (.sort (by simp [LkConstInfo.toConstantVal, lkLevelToVLevel,
              lkLookupParamIdx]))
              (.forallE (.bvar rfl) (.forallE (.bvar rfl) (.sort rfl)))⟩
        · exact ⟨_, hBAMk, List.nodup_nil, rfl, .forallE (.const rfl) (.const rfl)⟩
        · exact ⟨_, hBA, List.nodup_nil, rfl, .sort rfl⟩
        · exact ⟨_, hU64, List.nodup_nil, rfl, .sort rfl⟩
        · exact ⟨_, hStrMk, List.nodup_nil, rfl, .forallE (.const rfl) (.const rfl)⟩
        · exact ⟨_, hStr, List.nodup_nil, rfl, .sort rfl⟩
        · exact ⟨_, hS, List.nodup_nil, rfl, .forallE (.const rfl) (.const rfl)⟩
        · exact ⟨_, hZ, List.nodup_nil, rfl, .const rfl⟩
        · exact ⟨_, hN, List.nodup_nil, rfl, .sort rfl⟩
        · exact ⟨_, hF, List.nodup_nil, rfl, .sort rfl⟩
    , quot_tr := fun h => by simp [lkenvKissat10] at h
    , defns_tr := fun nm dv hf _ => by
        simp only [LkEnv.findDefn?] at hf
        cases h0 : lkenvKissat10.find? nm with
        | none => rw [h0] at hf; cases hf
        | some ci =>
          rw [h0] at hf; cases ci with
          | defnInfo dv0 =>
            injection hf with hEqDv; subst hEqDv
            have hm := lkEnv_find_mem_w h0
            simp only [lkenvKissat10, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at hm
            rcases hm with ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
              ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
              ⟨_, h⟩ | ⟨_, h⟩ <;> try cases h
            · exact ⟨_, vBvSolveRcVal eSymK, hBv,
                .lam (.const rfl) (.lam (.const rfl) (.lam (.const rfl)
                  (.lam (.app (.app (.app (.app (.const rfl) (.app (.const rfl) .lit))
                    (.bvar rfl)) (.bvar rfl)) (.bvar rfl))
                    (.app (.app (.app (.app (.app (.const rfl) (.app (.const rfl) .lit))
                      (.bvar rfl)) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))))),
                Or.inr rfl⟩
            · exact ⟨_, vEvalNativeBinRcVal 20, hEv,
                .lam (.const rfl) (.lam (.const rfl) (.lam (.const rfl) (.lam (.const rfl)
                  (.lam (.app (.app (.app (.app (.const rfl) (.bvar rfl)) (.bvar rfl))
                    (.bvar rfl)) (.bvar rfl)) .lit)))),
                Or.inl (Or.inr rfl)⟩
            · exact ⟨_, .const vNameNat [], hU64, .const rfl, hU64Df10⟩
          | _ => cases hf }

private theorem lkenvKissat10_consts_ty_sort_w :
    ∀ nm ci vc,
      lkenvKissat10.find? nm = some ci →
      envKissat10.constants (lkNameToVName nm) = some vc →
      ∀ (us : List Nat), us.length = vc.uvars → budKissat10.okConst (lkNameToVName nm) us →
      ∃ s : VLevel, InBound8 (VLevel.eval (fun i => us.getD i 0) s) ∧
        HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat6 vc.uvars
          (fun i => us.getD i 0) [] vc.type (.sort s) := by
  have hWF10 := envKissat10_wf8_cert
  obtain ⟨hF, hN, hZ, hS, _, hStr, hStrMk, _, hU64, hBA, hBAMk, _, hEq, hEqR, _, hWp, hWpC, _,
    hEv, hBv, hOk⟩ := envKissat10_consts_and_recs_cert
  obtain ⟨hOkN10, hOkZ10, hOkS10, hOkStr10, hOkStrMk10, hOkU64_10, hOkBA10, hOkBAMk10, hOkWp10,
    hOkWpC10, hOkEv10, _, hU64Df10, hOkU64Df10, _, _, _, hEqOk, hEqROk, _, _⟩ :=
    envKissat10_budgets_cert
  have hOkEq1 : budKissat10.okConst vNameEq [1] := (hEqOk 1).mpr (by omega)
  have hB0 : ∀ v0, InBound8 (VLevel.eval v0 .zero) := fun _ => by show 0 ≤ 8; omega
  have hB1 : ∀ v0, InBound8 (VLevel.eval v0 (.succ .zero)) := fun _ => by show 1 ≤ 8; omega
  have hB2 : ∀ v0, InBound8 (VLevel.eval v0 (.succ (.succ .zero))) := fun _ => by show 2 ≤ 8; omega
  have hSymT10 : ∀ v0, HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat6 0 v0 [] eSymK
      (.const vNameString []) := fun v0 =>
    isDefEqB_to_castB (by
      simpa [HasTypeB, eSymK, VExpr.instL, VExpr.inst] using
        IsDefEqB.appDF (.constDF hStrMk rfl rfl (by simp) (by simp) .nil hOkStrMk10)
          (trNatLit_hasTypeB hZ hS hOkZ10 hOkS10 kissatSymNat))
  have hB0T10 : ∀ v0, HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat6 0 v0 [] eB0K
      (.const vNameByteArrayW []) := fun v0 =>
    isDefEqB_to_castB (by
      simpa [HasTypeB, eB0K, VExpr.instL, VExpr.inst] using
        IsDefEqB.appDF (.constDF hBAMk rfl rfl (by simp) (by simp) .nil hOkBAMk10)
          (trNatLit_hasTypeB hZ hS hOkZ10 hOkS10 kissatUnsatProgNat))
  have hB1T10 : ∀ v0, HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat6 0 v0 [] eB1K
      (.const vNameByteArrayW []) := fun v0 =>
    isDefEqB_to_castB (by
      simpa [HasTypeB, eB1K, VExpr.instL, VExpr.inst] using
        IsDefEqB.appDF (.constDF hBAMk rfl rfl (by simp) (by simp) .nil hOkBAMk10)
          (trNatLit_hasTypeB hZ hS hOkZ10 hOkS10 kissatFuelNat))
  have hWorkT10 : ∀ v0, HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat6 0 v0 [] eWorkK
      (.const vNameUInt64W []) := fun v0 => by
    have hEqU : IsDefEqCastB InBound8 budKissat10 envKissat10 ocKissat6 0 v0 []
        (.const vNameNat []) (.const vNameUInt64W []) (.sort (.succ .zero)) := .symm (by
      simpa [vUInt64DfW, VExpr.instL, VLevel.inst] using
        IsDefEqCastB.extra (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
          (oneCtor := ocKissat6) (U := 0) (v := v0) (Γ := []) (ls := []) hU64Df10 rfl
          (by simp) hOkU64Df10)
    exact .defeq (hB1 v0) hEqU
      (isDefEqB_to_castB (trNatLit_hasTypeB hZ hS hOkZ10 hOkS10 kissatWorkCap))
  have hWpT : ∀ v0 Γ, HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat6 0 v0 Γ
      (.const vNameNativeBinWpW [])
      (.forallE (.const vNameString []) (.forallE (.const vNameByteArrayW [])
        (.forallE (.const vNameByteArrayW [])
          (.forallE (.const vNameUInt64W []) (.sort .zero))))) := fun v0 Γ =>
    .constDF hWp rfl rfl (by simp) (by simp) .nil hOkWp10
  intro nm ci vc hf hvc us hl hok
  have hm := lkEnv_find_mem_w hf
  simp only [lkenvKissat10, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- `kissat_unsat_ok`
    rw [show lkNameToVName (lkStrName1 "kissat_unsat_ok") = vNameKissatUnsatOkW from rfl,
      hOk] at hvc; injection hvc with hvc; subst hvc
    have hEvT : HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat6 0 (fun i => us.getD i 0) []
        (.const vNameEvalNativeBinRcW []) vEvalNativeBinRcTy := by
      simpa [HasTypeCastB, vEvalNativeBinRcTy, VExpr.instL] using
        IsDefEqCastB.constDF (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
          (oneCtor := ocKissat6) (U := 0) (v := fun i => us.getD i 0) (Γ := [])
          hEv rfl rfl (by simp) (by simp) .nil hOkEv10
    have hSymWf : eSymK.WF 0 0 := app_const_trNatLit_wf_w vNameStringMkW kissatSymNat
    have hB0Wf : eB0K.WF 0 0 := app_const_trNatLit_wf_w vNameByteArrayMkW kissatUnsatProgNat
    have hB1Wf : eB1K.WF 0 0 := app_const_trNatLit_wf_w vNameByteArrayMkW kissatFuelNat
    have hWorkWf : eWorkK.WF 0 0 := trNatLit_wf 0 0 kissatWorkCap
    have hInC : ∀ {e : VExpr}, e.ClosedN 0 → ∀ a k, e.inst a k = e := fun he a k =>
      VExpr.inst_closed (VExpr.closedN_mono (Nat.zero_le k) he)
    have hEvApp : HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat6 0
        (fun i => us.getD i 0) []
        (.app (.app (.app (.app (.app (.const vNameEvalNativeBinRcW []) eSymK) eB0K) eB1K)
          eWorkK) (.const vNameNativeBinWpCtorW [])) (.const vNameUInt64W []) := by
      have hLiftC : ∀ {e : VExpr}, e.ClosedN 0 → ∀ n k, e.liftN n k = e := fun he n k =>
        VExpr.liftN_closed (VExpr.closedN_mono (Nat.zero_le k) he)
      have hInstApp : ∀ f a x k, (VExpr.app f a).inst x k = .app (f.inst x k) (a.inst x k) :=
        fun _ _ _ _ => rfl
      have hInstForall : ∀ a b x k,
          (VExpr.forallE a b).inst x k = .forallE (a.inst x k) (b.inst x (k + 1)) :=
        fun _ _ _ _ => rfl
      have hInstConst : ∀ c ls x k, (VExpr.const c ls).inst x k = .const c ls :=
        fun _ _ _ _ => rfl
      have hInstBvar : ∀ i x k, (VExpr.bvar i).inst x k =
          if i < k then .bvar i else if i = k then x.liftN k 0 else .bvar (i - 1) :=
        fun _ _ _ => rfl
      have h1 := IsDefEqCastB.appDF (.appDF (.appDF (.appDF hEvT (hSymT10 _)) (hB0T10 _))
        (hB1T10 _)) (hWorkT10 _)
      have h1' : IsDefEqCastB InBound8 budKissat10 envKissat10 ocKissat6 0 (fun i => us.getD i 0) []
          (((((VExpr.const vNameEvalNativeBinRcW []).app eSymK).app eB0K).app eB1K).app eWorkK)
          (((((VExpr.const vNameEvalNativeBinRcW []).app eSymK).app eB0K).app eB1K).app eWorkK)
          (.forallE (.app (.app (.app (.app (.const vNameNativeBinWpW []) eSymK) eB0K) eB1K)
            eWorkK) (.const vNameUInt64W [])) := by
        simpa only [vEvalNativeBinRcTy, hInstForall, hInstApp, hInstConst, hInstBvar,
          hInC hSymWf.2, hInC hB0Wf.2, hInC hB1Wf.2, hInC hWorkWf.2,
          hLiftC hSymWf.2, hLiftC hB0Wf.2, hLiftC hB1Wf.2, hLiftC hWorkWf.2,
          Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte] using h1
      have hC : HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat6 0
          (fun i => us.getD i 0) [] (.const vNameNativeBinWpCtorW [])
          (.app (.app (.app (.app (.const vNameNativeBinWpW []) eSymK) eB0K) eB1K) eWorkK) := by
        have hCTy : (vNativeBinWpDeclK.ctorTypeExpr (vNativeBinWpDeclK.types[0]'(by decide))
            ((vNativeBinWpDeclK.types[0]'(by decide)).ctors[0]'(by decide))).instL [] =
            .app (.app (.app (.app (.const vNameNativeBinWpW []) eSymK) eB0K) eB1K) eWorkK := by
          have h1 : vNativeBinWpDeclK.ctorTypeExpr (vNativeBinWpDeclK.types[0]'(by decide))
              ((vNativeBinWpDeclK.types[0]'(by decide)).ctors[0]'(by decide)) =
              .app (.app (.app (.app (.const vNameNativeBinWpW []) eSymK) eB0K) eB1K) eWorkK := rfl
          rw [h1]
          exact vExpr_instL_closed0_w []
            ⟨⟨⟨⟨by simp [VExpr.LevelWF], hSymWf.1⟩, hB0Wf.1⟩, hB1Wf.1⟩, hWorkWf.1⟩
        simpa only [HasTypeCastB, hCTy] using
          IsDefEqCastB.constDF (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
            (oneCtor := ocKissat6) (U := 0) (v := fun i => us.getD i 0) (Γ := [])
            (ls1 := []) (ls2 := []) hWpC rfl rfl (by simp) (by simp) .nil hOkWpC10
      simpa only [HasTypeCastB, hInstConst] using IsDefEqCastB.appDF h1' hC
    have h20U : HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat6 0
        (fun i => us.getD i 0) [] (trNatLit 20) (.const vNameUInt64W []) := by
      have hEqU : IsDefEqCastB InBound8 budKissat10 envKissat10 ocKissat6 0
          (fun i => us.getD i 0) [] (.const vNameNat []) (.const vNameUInt64W [])
          (.sort (.succ .zero)) := .symm (by
        simpa [vUInt64DfW, VExpr.instL, VLevel.inst] using
          IsDefEqCastB.extra (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
            (oneCtor := ocKissat6) (U := 0) (v := fun i => us.getD i 0) (Γ := []) (ls := [])
            hU64Df10 rfl (by simp) hOkU64Df10)
      exact .defeq (hB1 _) hEqU (isDefEqB_to_castB (trNatLit_hasTypeB hZ hS hOkZ10 hOkS10 20))
    have hEq1 : HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat6 0
        (fun i => us.getD i 0) [] (.const vNameEq [.succ .zero])
        (.forallE (.sort (.succ .zero))
          (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) := by
      simpa [HasTypeCastB, vEqType, VExpr.instL, VLevel.inst] using
        IsDefEqCastB.constDF (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
          (oneCtor := ocKissat6) (U := 0) (v := fun i => us.getD i 0) (Γ := [])
          (ls1 := [.succ .zero]) (ls2 := [.succ .zero])
          hEq rfl rfl (by simp [VLevel.WF]) (by simp [VLevel.WF]) (VLevel.listEquiv_refl _)
          (by simpa [VLevel.eval] using hOkEq1)
    exact ⟨.zero, hB0 _, by
      simpa [HasTypeCastB, vKissatUnsatOkTy, VExpr.inst] using
        IsDefEqCastB.appDF (.appDF (.appDF hEq1
          (.constDF hU64 rfl rfl (by simp) (by simp) .nil hOkU64_10)) hEvApp) h20U⟩
  · -- `bvSolveRc`
    rw [show lkNameToVName (lkStrName1 "bvSolveRc") = vNameBvSolveRcW from rfl,
      hBv] at hvc; injection hvc with hvc; subst hvc
    have hSymWf : eSymK.WF 0 0 := app_const_trNatLit_wf_w vNameStringMkW kissatSymNat
    have hSymL : ∀ Γ, HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat6 0
        (fun i => us.getD i 0) Γ eSymK (.const vNameString []) := fun Γ => by
      have h := (hSymT10 (fun i => us.getD i 0)).liftN hWF10.closed hWF10.curIdx_lt
        (CtxLift.zero (Δ := Γ) rfl)
      have hcl : eSymK.liftN Γ.length 0 = eSymK := VExpr.liftN_closed hSymWf.2
      simpa [HasTypeCastB, List.append_nil, VExpr.liftN, hcl] using h
    have hSymIn : ∀ a k, eSymK.inst a k = eSymK := fun a k =>
      VExpr.inst_closed (VExpr.closedN_mono (Nat.zero_le k) hSymWf.2)
    have hWpApp : HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat6 0
        (fun i => us.getD i 0)
        [.const vNameUInt64W [], .const vNameByteArrayW [], .const vNameByteArrayW []]
        (.app (.app (.app (.app (.const vNameNativeBinWpW []) eSymK) (.bvar 2)) (.bvar 1))
          (.bvar 0)) (.sort .zero) := by
      simpa [HasTypeCastB, VExpr.inst, hSymIn] using
        IsDefEqCastB.appDF (.appDF (.appDF (.appDF (hWpT _ _) (hSymL _))
          (.bvar (.succ (.succ .zero)))) (.bvar (.succ .zero))) (.bvar .zero)
    exact ⟨.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
        (.imax .zero (.succ .zero)))),
      by simp [VLevel.eval, InBound8],
      .forallEDF (hB1 _) (by simp [VLevel.eval, InBound8])
        (.constDF hBA rfl rfl (by simp) (by simp) .nil hOkBA10)
        (.forallEDF (hB1 _) (by simp [VLevel.eval, InBound8])
          (.constDF hBA rfl rfl (by simp) (by simp) .nil hOkBA10)
          (.forallEDF (hB1 _) (by simp [VLevel.eval, InBound8])
            (.constDF hU64 rfl rfl (by simp) (by simp) .nil hOkU64_10)
            (.forallEDF (hB0 _) (hB1 _) hWpApp
              (.constDF hU64 rfl rfl (by simp) (by simp) .nil hOkU64_10))))⟩
  · -- `evalNativeBinRc`
    rw [show lkNameToVName (lkStrName1 "evalNativeBinRc") = vNameEvalNativeBinRcW from rfl,
      hEv] at hvc; injection hvc with hvc; subst hvc
    have hWpApp : HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat6 0
        (fun i => us.getD i 0)
        [.const vNameUInt64W [], .const vNameByteArrayW [], .const vNameByteArrayW [],
         .const vNameString []]
        (.app (.app (.app (.app (.const vNameNativeBinWpW []) (.bvar 3)) (.bvar 2)) (.bvar 1))
          (.bvar 0)) (.sort .zero) := by
      simpa [HasTypeCastB, VExpr.inst] using
        IsDefEqCastB.appDF (.appDF (.appDF (.appDF (hWpT _ _)
          (.bvar (.succ (.succ (.succ .zero))))) (.bvar (.succ (.succ .zero))))
          (.bvar (.succ .zero))) (.bvar .zero)
    exact ⟨.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
        (.imax (.succ .zero) (.imax .zero (.succ .zero))))),
      by simp [VLevel.eval, InBound8],
      .forallEDF (hB1 _) (by simp [VLevel.eval, InBound8])
        (.constDF hStr rfl rfl (by simp) (by simp) .nil hOkStr10)
        (.forallEDF (hB1 _) (by simp [VLevel.eval, InBound8])
          (.constDF hBA rfl rfl (by simp) (by simp) .nil hOkBA10)
          (.forallEDF (hB1 _) (by simp [VLevel.eval, InBound8])
            (.constDF hBA rfl rfl (by simp) (by simp) .nil hOkBA10)
            (.forallEDF (hB1 _) (by simp [VLevel.eval, InBound8])
              (.constDF hU64 rfl rfl (by simp) (by simp) .nil hOkU64_10)
              (.forallEDF (hB0 _) (hB1 _) hWpApp
                (.constDF hU64 rfl rfl (by simp) (by simp) .nil hOkU64_10)))))⟩
  · -- `NativeBinWp.mk_bv_unsat`
    rw [show lkNameToVName (lkStrName2 "NativeBinWp" "mk_bv_unsat") = vNameNativeBinWpCtorW
      from rfl, hWpC] at hvc; injection hvc with hvc; subst hvc
    have hCTy : vNativeBinWpDeclK.ctorTypeExpr (vNativeBinWpDeclK.types[0]'(by decide))
        ((vNativeBinWpDeclK.types[0]'(by decide)).ctors[0]'(by decide)) =
        .app (.app (.app (.app (.const vNameNativeBinWpW []) eSymK) eB0K) eB1K) eWorkK := rfl
    exact ⟨.zero, hB0 _, by
      simpa [HasTypeCastB, hCTy, VExpr.inst] using
        IsDefEqCastB.appDF (.appDF (.appDF (.appDF (hWpT _ _) (hSymT10 _)) (hB0T10 _))
          (hB1T10 _)) (hWorkT10 _)⟩
  · -- `NativeBinWp`
    rw [show lkNameToVName (lkStrName1 "NativeBinWp") = vNameNativeBinWpW from rfl,
      hWp] at hvc; injection hvc with hvc; subst hvc
    exact ⟨.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
        (.imax (.succ .zero) (.succ .zero)))),
      by simp [VLevel.eval, InBound8],
      .forallEDF (hB1 _) (by simp [VLevel.eval, InBound8])
        (.constDF hStr rfl rfl (by simp) (by simp) .nil hOkStr10)
        (.forallEDF (hB1 _) (by simp [VLevel.eval, InBound8])
          (.constDF hBA rfl rfl (by simp) (by simp) .nil hOkBA10)
          (.forallEDF (hB1 _) (by simp [VLevel.eval, InBound8])
            (.constDF hBA rfl rfl (by simp) (by simp) .nil hOkBA10)
            (.forallEDF (hB1 _) (hB1 _)
              (.constDF hU64 rfl rfl (by simp) (by simp) .nil hOkU64_10)
              (.sortDF trivial trivial (fun _ => rfl) (hB1 _)))))⟩
  · -- `Eq.refl`
    rw [show lkNameToVName (lkStrName2 "Eq" "refl") = vNameEqRefl from rfl, hEqR] at hvc
    injection hvc with hvc; subst hvc
    match us, hl with
    | [u], _ =>
      have hu5 : u ≤ 5 := (hEqROk u).mp hok
      have hBu1 : InBound8 (VLevel.eval (fun i => [u].getD i 0) (.succ (.param 0))) := by
        simp [VLevel.eval, InBound8]; omega
      have hBu : InBound8 (VLevel.eval (fun i => [u].getD i 0) (.param 0)) := by
        simp [VLevel.eval, InBound8]; omega
      have hOkEu : budKissat10.okConst vNameEq [u] := (hEqOk u).mpr hu5
      have hEqP : HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat6 1
          (fun i => [u].getD i 0) [.bvar 0, .sort (.param 0)] (.const vNameEq [.param 0])
          vEqType := by
        simpa [HasTypeCastB, vEqType, VExpr.instL, VLevel.inst] using
          IsDefEqCastB.constDF (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
            (oneCtor := ocKissat6) (U := 1) (v := fun i => [u].getD i 0)
            (Γ := [.bvar 0, .sort (.param 0)]) (ls1 := [.param 0]) (ls2 := [.param 0]) hEq rfl rfl
            (by simp [VLevel.WF]) (by simp [VLevel.WF]) (VLevel.listEquiv_refl _)
            (by simpa [VLevel.eval] using hOkEu)
      refine ⟨.imax (.succ (.param 0)) (.imax (.param 0) .zero),
        by simp [VLevel.eval, InBound8],
        .forallEDF hBu1 (by simp [VLevel.eval, InBound8])
          (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl) hBu1)
          (.forallEDF hBu (hB0 _) (.bvar .zero) ?_)⟩
      have hEqP1 := IsDefEqCastB.appDF hEqP (.bvar (.succ .zero))
      have hEqP2 : IsDefEqCastB InBound8 budKissat10 envKissat10 ocKissat6 1
          (fun i => [u].getD i 0) [.bvar 0, .sort (.param 0)]
          (.app (.const vNameEq [.param 0]) (.bvar 1))
          (.app (.const vNameEq [.param 0]) (.bvar 1))
          (.forallE (.bvar 1) (.forallE (.bvar 2) (.sort .zero))) := by
        simpa [vEqType, VExpr.inst, VExpr.liftN] using hEqP1
      have hEqP3 : IsDefEqCastB InBound8 budKissat10 envKissat10 ocKissat6 1
          (fun i => [u].getD i 0) [.bvar 0, .sort (.param 0)]
          (.app (.app (.const vNameEq [.param 0]) (.bvar 1)) (.bvar 0))
          (.app (.app (.const vNameEq [.param 0]) (.bvar 1)) (.bvar 0))
          (.forallE (.bvar 1) (.sort .zero)) := by
        simpa [VExpr.inst, VExpr.liftN] using IsDefEqCastB.appDF hEqP2 (.bvar .zero)
      simpa [HasTypeCastB, VExpr.apps, VExpr.inst] using IsDefEqCastB.appDF hEqP3 (.bvar .zero)
  · -- `Eq`
    rw [show lkNameToVName (lkStrName1 "Eq") = vNameEq from rfl, hEq] at hvc
    injection hvc with hvc; subst hvc
    match us, hl with
    | [u], _ =>
      have hu5 : u ≤ 5 := (hEqOk u).mp hok
      have hBu1 : InBound8 (VLevel.eval (fun i => [u].getD i 0) (.succ (.param 0))) := by
        simp [VLevel.eval, InBound8]; omega
      have hBu : InBound8 (VLevel.eval (fun i => [u].getD i 0) (.param 0)) := by
        simp [VLevel.eval, InBound8]; omega
      exact ⟨.imax (.succ (.param 0)) (.imax (.param 0) (.imax (.param 0) (.succ .zero))),
        by simp [VLevel.eval, InBound8, List.getD, Nat.max_def]; grind,
        .forallEDF hBu1
          (by simp [VLevel.eval, InBound8, List.getD, Nat.max_def]; grind)
          (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl) hBu1)
          (.forallEDF hBu
            (by simp [VLevel.eval, InBound8, List.getD, Nat.max_def]; grind)
            (.bvar .zero)
            (.forallEDF hBu (hB1 _) (.bvar (.succ .zero))
              (.sortDF trivial trivial (fun _ => rfl) (hB1 _))))⟩
  · -- `ByteArray.mk`
    rw [show lkNameToVName (lkStrName2 "ByteArray" "mk") = vNameByteArrayMkW from rfl,
      hBAMk] at hvc; injection hvc with hvc; subst hvc
    exact ⟨.imax (.succ .zero) (.succ .zero), by simp [VLevel.eval, InBound8],
      .forallEDF (hB1 _) (hB1 _) (.constDF hN rfl rfl (by simp) (by simp) .nil hOkN10)
        (.constDF hBA rfl rfl (by simp) (by simp) .nil hOkBA10)⟩
  · -- `ByteArray`
    rw [show lkNameToVName (lkStrName1 "ByteArray") = vNameByteArrayW from rfl, hBA] at hvc
    injection hvc with hvc; subst hvc
    exact ⟨.succ (.succ .zero), hB2 _, .sortDF trivial trivial (fun _ => rfl) (hB2 _)⟩
  · -- `UInt64`
    rw [show lkNameToVName (lkStrName1 "UInt64") = vNameUInt64W from rfl, hU64] at hvc
    injection hvc with hvc; subst hvc
    exact ⟨.succ (.succ .zero), hB2 _, .sortDF trivial trivial (fun _ => rfl) (hB2 _)⟩
  · -- `String.mk`
    rw [show lkNameToVName (lkStrName2 "String" "mk") = vNameStringMkW from rfl,
      hStrMk] at hvc; injection hvc with hvc; subst hvc
    exact ⟨.imax (.succ .zero) (.succ .zero), by simp [VLevel.eval, InBound8],
      .forallEDF (hB1 _) (hB1 _) (.constDF hN rfl rfl (by simp) (by simp) .nil hOkN10)
        (.constDF hStr rfl rfl (by simp) (by simp) .nil hOkStr10)⟩
  · -- `String`
    rw [show lkNameToVName (lkStrName1 "String") = vNameString from rfl, hStr] at hvc
    injection hvc with hvc; subst hvc
    exact ⟨.succ (.succ .zero), hB2 _, .sortDF trivial trivial (fun _ => rfl) (hB2 _)⟩
  · -- `Nat.succ`
    rw [show lkNameToVName (lkStrName2 "Nat" "succ") = vNameNatSucc from rfl, hS] at hvc
    injection hvc with hvc; subst hvc
    exact ⟨.imax (.succ .zero) (.succ .zero), by simp [VLevel.eval, InBound8],
      .forallEDF (hB1 _) (hB1 _) (.constDF hN rfl rfl (by simp) (by simp) .nil hOkN10)
        (.constDF hN rfl rfl (by simp) (by simp) .nil hOkN10)⟩
  · -- `Nat.zero`
    rw [show lkNameToVName (lkStrName2 "Nat" "zero") = vNameNatZero from rfl, hZ] at hvc
    injection hvc with hvc; subst hvc
    exact ⟨.succ .zero, hB1 _, .constDF hN rfl rfl (by simp) (by simp) .nil hOkN10⟩
  · -- `Nat`
    rw [show lkNameToVName (lkStrName1 "Nat") = vNameNat from rfl, hN] at hvc
    injection hvc with hvc; subst hvc
    exact ⟨.succ (.succ .zero), hB2 _, .sortDF trivial trivial (fun _ => rfl) (hB2 _)⟩
  · -- `False`
    rw [show lkNameToVName (lkStrName1 "False") = stdFalseName from rfl, hF] at hvc
    injection hvc with hvc; subst hvc
    exact ⟨.succ .zero, hB1 _, .sortDF trivial trivial (fun _ => rfl) (hB1 _)⟩

private theorem lkenvKissat10_structProjEtaOk_w :
    StructProjEtaEnvOk InBound8 budKissat10 envKissat10 ocKissat6 lkenvKissat10 := by
  obtain ⟨hBAMkOk, hBARecOk, hStrMkOk, hStrRecOk⟩ := budKissat10_str_ba_ok_w
  obtain ⟨hStStr, hStBA⟩ := kissat10_structs_in_env_cert
  have hNS : vNameNat ≠ vNameString :=
    vName_ne_of_root_w (ra := "Nat") (rb := "String") rfl rfl (by decide)
  have hNB : vNameNat ≠ VName.mkStr1 "ByteArray" :=
    vName_ne_of_root_w (ra := "Nat") (rb := "ByteArray") rfl rfl (by decide)
  have hFindBAMk : lkenvKissat10.find? (lkStrName2 "ByteArray" "mk") = some (.ctorInfo
      { toConstantVal := ⟨lkStrName2 "ByteArray" "mk", [],
          .forallE (lkStrName1 "a") (.const (lkStrName1 "Nat") [])
            (.const (lkStrName1 "ByteArray") []) .default⟩
        induct := lkStrName1 "ByteArray", cidx := 0, numParams := 0, numFields := 1
        isUnsafe := false }) :=
    lkenvKissat10_find_of_mem_w (by simp [lkenvKissat10])
  have hFindStrMk : lkenvKissat10.find? (lkStrName2 "String" "mk") = some (.ctorInfo
      { toConstantVal := ⟨lkStrName2 "String" "mk", [],
          .forallE (lkStrName1 "a") (.const (lkStrName1 "Nat") [])
            (.const (lkStrName1 "String") []) .default⟩
        induct := lkStrName1 "String", cidx := 0, numParams := 0, numFields := 1
        isUnsafe := false }) :=
    lkenvKissat10_find_of_mem_w (by simp [lkenvKissat10])
  have hFindWpC : lkenvKissat10.find? (lkStrName2 "NativeBinWp" "mk_bv_unsat") = some (.ctorInfo
      { toConstantVal := ⟨lkStrName2 "NativeBinWp" "mk_bv_unsat", [],
          .app (.app (.app (.app (.const (lkStrName1 "NativeBinWp") [])
            (.app (.const (lkStrName2 "String" "mk") []) (.lit (.natVal kissatSymNat))))
            (.app (.const (lkStrName2 "ByteArray" "mk") []) (.lit (.natVal kissatUnsatProgNat))))
            (.app (.const (lkStrName2 "ByteArray" "mk") []) (.lit (.natVal kissatFuelNat))))
            (.lit (.natVal kissatWorkCap))⟩
        induct := lkStrName1 "NativeBinWp", cidx := 0, numParams := 0, numFields := 0
        isUnsafe := false }) :=
    lkenvKissat10_find_of_mem_w (by simp [lkenvKissat10])
  have hFindEqR : lkenvKissat10.find? (lkStrName2 "Eq" "refl") = some (.ctorInfo
      { toConstantVal := ⟨lkStrName2 "Eq" "refl", [lkStrName1 "u"],
          .forallE (lkStrName1 "α") (.sort (.param (lkStrName1 "u")))
            (.forallE (lkStrName1 "a") (.bvar 0)
              (.app (.app (.app (.const (lkStrName1 "Eq") [.param (lkStrName1 "u")])
                (.bvar 1)) (.bvar 0)) (.bvar 0)) .default) .default⟩
        induct := lkStrName1 "Eq", cidx := 0, numParams := 2, numFields := 0
        isUnsafe := false }) :=
    lkenvKissat10_find_of_mem_w (by simp [lkenvKissat10])
  exact
    { consts_noLetProj := fun nm ci hf => by
        have hm := lkEnv_find_mem_w hf
        simp only [lkenvKissat10, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [LkConstInfo.toConstantVal, lkExprNoLetProj]
    , consts_ty_sort := lkenvKissat10_consts_ty_sort_w
    , hasProj_corr := fun {sn iv} hf hp => by
        have hm := lkEnv_find_mem_w hf
        simp only [lkenvKissat10, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ |
          ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ |
          ⟨rfl, h⟩ <;> try cases h
        · simp at hp
        · simp at hp
        · refine ⟨vByteArrayDeclKw, vByteArrayDeclKw.types[0]'(by decide),
            (vByteArrayDeclKw.types[0]'(by decide)).ctors[0]'(by decide),
            lkStrName2 "ByteArray" "mk", _, rfl, rfl, rfl, rfl, rfl, hFindBAMk, rfl, rfl, rfl,
            rfl, rfl, fun _ => Nat.zero_lt_one,
            fun us _ => hBAMkOk us, fun us _ => hBARecOk us⟩
        · refine ⟨vStringDeclKw, vStringDeclKw.types[0]'(by decide),
            (vStringDeclKw.types[0]'(by decide)).ctors[0]'(by decide),
            lkStrName2 "String" "mk", _, rfl, rfl, rfl, rfl, rfl, hFindStrMk, rfl, rfl, rfl,
            rfl, rfl, fun _ => Nat.zero_lt_one,
            fun us _ => hStrMkOk us, fun us _ => hStrRecOk us⟩
        · simp at hp
        · simp at hp
    , hasEta_corr := fun {sn iv} hf he => by
        have hm := lkEnv_find_mem_w hf
        simp only [lkenvKissat10, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ |
          ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ |
          ⟨rfl, h⟩ <;> try cases h
        · simp at he
        · simp at he
        · refine ⟨rfl, rfl, vByteArrayDeclKw, vByteArrayDeclKw.types[0]'(by decide),
            (vByteArrayDeclKw.types[0]'(by decide)).ctors[0]'(by decide),
            lkStrName2 "ByteArray" "mk", _, rfl, rfl, rfl,
            by simp [VInductDecl.isNonRecStruct, VInductDecl.isRec, VInductDecl.hasIndOcc,
              VInductDecl.indNames, VExpr.hasConst, vByteArrayDeclKw, hNB],
            rfl, rfl, hFindBAMk, rfl, rfl, rfl, by decide,
            ⟨by simp [lkExprLevelsReduced], by simp [lkExprLevelsReduced]⟩, by decide, rfl, rfl⟩
        · refine ⟨rfl, rfl, vStringDeclKw, vStringDeclKw.types[0]'(by decide),
            (vStringDeclKw.types[0]'(by decide)).ctors[0]'(by decide),
            lkStrName2 "String" "mk", _, rfl, rfl, rfl,
            by simp [VInductDecl.isNonRecStruct, VInductDecl.isRec, VInductDecl.hasIndOcc,
              VInductDecl.indNames, VExpr.hasConst, vStringDeclKw, hNS],
            rfl, rfl, hFindStrMk, rfl, rfl, rfl, by decide,
            ⟨by simp [lkExprLevelsReduced], by simp [lkExprLevelsReduced]⟩, by decide, rfl, rfl⟩
        · simp at he
        · simp at he
    , oneCtor_oc := fun {sn iv cNm cv idx} hf hct hcv hnr hlt => by
        have hm := lkEnv_find_mem_w hf
        simp only [lkenvKissat10, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ |
          ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ |
          ⟨rfl, h⟩ <;> try cases h
        · injection hct with h1; subst h1
          rw [hFindWpC] at hcv; injection hcv with hcv; injection hcv with hcv; subst hcv
          simp at hlt
        · injection hct with h1; subst h1
          rw [hFindEqR] at hcv; injection hcv with hcv; injection hcv with hcv; subst hcv
          simp at hlt
        · injection hct with h1; subst h1
          rw [hFindBAMk] at hcv; injection hcv with hcv; injection hcv with hcv; subst hcv
          have hi0 : idx = 0 := by dsimp at hlt; omega
          subst hi0; exact hStBA.2.2.2.2.2.2.2.2.2.2.1
        · injection hct with h1; subst h1
          rw [hFindStrMk] at hcv; injection hcv with hcv; injection hcv with hcv; subst hcv
          have hi0 : idx = 0 := by dsimp at hlt; omega
          subst hi0; exact hStStr.2.2.2.2.2.2.2.2.2.2.1
        · simp at hnr
        · cases hct }

private theorem lkenvKissat10_sideConds_w :
    AllFieldStructsNonRec1Field InBound8 budKissat10 envKissat10 ocKissat6 lkenvKissat10 ∧
    AllEtaStructsNonRec1Field InBound8 budKissat10 envKissat10 ocKissat6 lkenvKissat10 ∧
    ¬ NoMultiFieldStruct lkenvKissat10 ∧
    StdNatPreludeOk budKissat10 envKissat10 ∧
    (∀ nm dv, lkenvKissat10.findDefn? nm = some dv → dv.safety = .safeDef) ∧
    (∀ ci, envKissat10.constants vNameBoolTrue = some ci → ci.uvars = 0) ∧
    (∀ {sn iv cNm cv F_lk F},
      lkenvKissat10.find? sn = some (.inductInfo iv) → iv.hasEta = true →
      iv.ctors = [cNm] → lkenvKissat10.find? cNm = some (.ctorInfo cv) →
      cv.toConstantVal.type = .forallE (lkStrName1 "a") F_lk (.const sn []) .default →
      (∀ lps Δ, TrExprS envKissat10 lkenvKissat10 lps Δ F_lk F) → F = .const vNameNat []) ∧
    (∀ {sn iv}, lkenvKissat10.find? sn = some (.inductInfo iv) → iv.hasProjections = true →
      iv.numParams = 0 ∧ ∃ cNm cv, iv.ctors = [cNm] ∧
        lkenvKissat10.find? cNm = some (.ctorInfo cv) ∧ 0 < cv.numFields) ∧
    (∀ {mkNm cv iv}, lkenvKissat10.find? mkNm = some (.ctorInfo cv) →
      lkenvKissat10.find? cv.induct = some (.inductInfo iv) → mkNm ∈ iv.ctors) := by
  obtain ⟨_, hN, hZ, hS, _⟩ := envKissat10_consts_and_recs_cert
  obtain ⟨hOkN10, hOkZ10, hOkS10, _⟩ := envKissat10_budgets_cert
  obtain ⟨hStStr, hStBA⟩ := kissat10_structs_in_env_cert
  have hFindStr : lkenvKissat10.find? (lkStrName1 "String") = some (.inductInfo
      { toConstantVal := ⟨lkStrName1 "String", [], .sort (.succ .zero)⟩
        numParams := 0, numIndices := 0, all := [lkStrName1 "String"]
        ctors := [lkStrName2 "String" "mk"], numNested := 0
        isRec := false, isUnsafe := false, isReflexive := false
        hasProjections := true, hasEta := true }) :=
    lkenvKissat10_find_of_mem_w (by simp [lkenvKissat10])
  have hFindBAMk : lkenvKissat10.find? (lkStrName2 "ByteArray" "mk") = some (.ctorInfo
      { toConstantVal := ⟨lkStrName2 "ByteArray" "mk", [],
          .forallE (lkStrName1 "a") (.const (lkStrName1 "Nat") [])
            (.const (lkStrName1 "ByteArray") []) .default⟩
        induct := lkStrName1 "ByteArray", cidx := 0, numParams := 0, numFields := 1
        isUnsafe := false }) :=
    lkenvKissat10_find_of_mem_w (by simp [lkenvKissat10])
  have hFindStrMk : lkenvKissat10.find? (lkStrName2 "String" "mk") = some (.ctorInfo
      { toConstantVal := ⟨lkStrName2 "String" "mk", [],
          .forallE (lkStrName1 "a") (.const (lkStrName1 "Nat") [])
            (.const (lkStrName1 "String") []) .default⟩
        induct := lkStrName1 "String", cidx := 0, numParams := 0, numFields := 1
        isUnsafe := false }) :=
    lkenvKissat10_find_of_mem_w (by simp [lkenvKissat10])
  have hFindWpC : lkenvKissat10.find? (lkStrName2 "NativeBinWp" "mk_bv_unsat") = some (.ctorInfo
      { toConstantVal := ⟨lkStrName2 "NativeBinWp" "mk_bv_unsat", [],
          .app (.app (.app (.app (.const (lkStrName1 "NativeBinWp") [])
            (.app (.const (lkStrName2 "String" "mk") []) (.lit (.natVal kissatSymNat))))
            (.app (.const (lkStrName2 "ByteArray" "mk") []) (.lit (.natVal kissatUnsatProgNat))))
            (.app (.const (lkStrName2 "ByteArray" "mk") []) (.lit (.natVal kissatFuelNat))))
            (.lit (.natVal kissatWorkCap))⟩
        induct := lkStrName1 "NativeBinWp", cidx := 0, numParams := 0, numFields := 0
        isUnsafe := false }) :=
    lkenvKissat10_find_of_mem_w (by simp [lkenvKissat10])
  have hFindEqR : lkenvKissat10.find? (lkStrName2 "Eq" "refl") = some (.ctorInfo
      { toConstantVal := ⟨lkStrName2 "Eq" "refl", [lkStrName1 "u"],
          .forallE (lkStrName1 "α") (.sort (.param (lkStrName1 "u")))
            (.forallE (lkStrName1 "a") (.bvar 0)
              (.app (.app (.app (.const (lkStrName1 "Eq") [.param (lkStrName1 "u")])
                (.bvar 1)) (.bvar 0)) (.bvar 0)) .default) .default⟩
        induct := lkStrName1 "Eq", cidx := 0, numParams := 2, numFields := 0
        isUnsafe := false }) :=
    lkenvKissat10_find_of_mem_w (by simp [lkenvKissat10])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro sn iv cNm cv hf hct hcv hnf
    have hm := lkEnv_find_mem_w hf
    simp only [lkenvKissat10, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ |
      ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ <;> try cases h
    · injection hct with h1; subst h1
      rw [hFindWpC] at hcv; injection hcv with hcv; injection hcv with hcv; subst hcv
      dsimp at hnf; omega
    · injection hct with h1; subst h1
      rw [hFindEqR] at hcv; injection hcv with hcv; injection hcv with hcv; subst hcv
      dsimp at hnf; omega
    · injection hct with h1; subst h1
      rw [hFindBAMk] at hcv; injection hcv with hcv; injection hcv with hcv; subst hcv
      exact ⟨rfl, rfl, rfl, rfl, .const vNameNat [], hStBA⟩
    · injection hct with h1; subst h1
      rw [hFindStrMk] at hcv; injection hcv with hcv; injection hcv with hcv; subst hcv
      exact ⟨rfl, rfl, rfl, rfl, .const vNameNat [], hStStr⟩
    · simp at hct
    · cases hct
  · intro sn iv hf he
    have hm := lkEnv_find_mem_w hf
    simp only [lkenvKissat10, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ |
      ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ <;> try cases h
    · simp at he
    · simp at he
    · exact ⟨rfl, rfl, rfl, rfl, lkStrName2 "ByteArray" "mk", _, .const (lkStrName1 "Nat") [],
        .const vNameNat [], rfl, hFindBAMk, rfl, rfl, rfl, rfl, rfl, rfl, trivial,
        by simp [lkExprLevelsReduced], fun _ _ => .const rfl, hStBA⟩
    · exact ⟨rfl, rfl, rfl, rfl, lkStrName2 "String" "mk", _, .const (lkStrName1 "Nat") [],
        .const vNameNat [], rfl, hFindStrMk, rfl, rfl, rfl, rfl, rfl, rfl, trivial,
        by simp [lkExprLevelsReduced], fun _ _ => .const rfl, hStStr⟩
    · simp at he
    · simp at he
  · intro hnm
    have h0 := hnm (lkStrName1 "String") _ (lkStrName2 "String" "mk") _
      hFindStr rfl hFindStrMk
    simp at h0
  · exact fun _ => ⟨hN, hOkN10, hZ, hOkZ10, hS, hOkS10⟩
  · intro nm dv hf
    simp only [LkEnv.findDefn?] at hf
    cases h0 : lkenvKissat10.find? nm with
    | none => rw [h0] at hf; cases hf
    | some ci =>
      rw [h0] at hf; cases ci with
      | defnInfo dv0 =>
        injection hf with hEqDv; subst hEqDv
        have hm := lkEnv_find_mem_w h0
        simp only [lkenvKissat10, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
          ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
          ⟨_, h⟩ <;> try cases h
        all_goals rfl
      | _ => cases hf
  · intro ci hci; rw [envKissat10_boolTrue_none_w] at hci; cases hci
  · intro sn iv cNm cv F_lk F hf he hct hcv hty htr
    have hm := lkEnv_find_mem_w hf
    simp only [lkenvKissat10, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ |
      ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ <;> try cases h
    · simp at he
    · simp at he
    · injection hct with h1; subst h1
      rw [hFindBAMk] at hcv; injection hcv with hcv; injection hcv with hcv; subst hcv
      injection hty with _ hFlk _ _; subst hFlk
      cases htr [] .empty with | const hl => simp [lkLevelsToVLevels] at hl; subst hl; rfl
    · injection hct with h1; subst h1
      rw [hFindStrMk] at hcv; injection hcv with hcv; injection hcv with hcv; subst hcv
      injection hty with _ hFlk _ _; subst hFlk
      cases htr [] .empty with | const hl => simp [lkLevelsToVLevels] at hl; subst hl; rfl
    · simp at he
    · simp at he
  · intro sn iv hf hp
    have hm := lkEnv_find_mem_w hf
    simp only [lkenvKissat10, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ |
      ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ <;> try cases h
    · simp at hp
    · simp at hp
    · exact ⟨rfl, lkStrName2 "ByteArray" "mk", _, rfl, hFindBAMk, Nat.zero_lt_one⟩
    · exact ⟨rfl, lkStrName2 "String" "mk", _, rfl, hFindStrMk, Nat.zero_lt_one⟩
    · simp at hp
    · simp at hp
  · intro mkNm cv iv hfc hfi
    have hm := lkEnv_find_mem_w hfc
    have hmi := lkEnv_find_mem_w hfi
    simp only [lkenvKissat10, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm hmi
    rcases hm with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ |
      ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ |
      ⟨_, h⟩ <;> try cases h <;>
    (rcases hmi with ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨hk, hi⟩ | ⟨_, hi⟩ | ⟨hk, hi⟩ |
      ⟨_, hi⟩ | ⟨hk, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨hk, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨hk, hi⟩ |
      ⟨hk, hi⟩ <;> try cases hi)
    all_goals first
      | (simp; done)
      | (dsimp only at hk; exact False.elim (lkName_ne_str1_w (by decide) hk))
      | (dsimp only at hk; exact False.elim (lkName_ne_str1_w (by decide) hk.symm))

public section

/-- **Complete `lkenvKissat10` Meta-Theory Certificate**: `TrEnvCastB`, `StructProjEtaEnvOk`,
`AllFieldStructsNonRec1Field`, `AllEtaStructsNonRec1Field`, `¬ NoMultiFieldStruct lkenvKissat10`,
`StdNatPreludeOk`, and all structural side conditions of `SfMetaStructEtaWfMetaBundle`! -/
theorem lkenvKissat10_meta_cert :
    TrEnvCastB InBound8 budKissat10 budKissat10 envKissat10 ocKissat6 lkenvKissat10 ∧
    StructProjEtaEnvOk InBound8 budKissat10 envKissat10 ocKissat6 lkenvKissat10 ∧
    AllFieldStructsNonRec1Field InBound8 budKissat10 envKissat10 ocKissat6 lkenvKissat10 ∧
    AllEtaStructsNonRec1Field InBound8 budKissat10 envKissat10 ocKissat6 lkenvKissat10 ∧
    ¬ NoMultiFieldStruct lkenvKissat10 ∧
    StdNatPreludeOk budKissat10 envKissat10 ∧
    (∀ nm dv, lkenvKissat10.findDefn? nm = some dv → dv.safety = .safeDef) ∧
    (∀ ci, envKissat10.constants vNameBoolTrue = some ci → ci.uvars = 0) ∧
    (∀ {sn iv cNm cv F_lk F},
      lkenvKissat10.find? sn = some (.inductInfo iv) → iv.hasEta = true →
      iv.ctors = [cNm] → lkenvKissat10.find? cNm = some (.ctorInfo cv) →
      cv.toConstantVal.type = .forallE (lkStrName1 "a") F_lk (.const sn []) .default →
      (∀ lps Δ, TrExprS envKissat10 lkenvKissat10 lps Δ F_lk F) → F = .const vNameNat []) ∧
    (∀ {sn iv}, lkenvKissat10.find? sn = some (.inductInfo iv) → iv.hasProjections = true →
      iv.numParams = 0 ∧ ∃ cNm cv, iv.ctors = [cNm] ∧
        lkenvKissat10.find? cNm = some (.ctorInfo cv) ∧ 0 < cv.numFields) ∧
    (∀ {mkNm cv iv}, lkenvKissat10.find? mkNm = some (.ctorInfo cv) →
      lkenvKissat10.find? cv.induct = some (.inductInfo iv) → mkNm ∈ iv.ctors) :=
  ⟨lkenvKissat10_trEnv_w, lkenvKissat10_structProjEtaOk_w, lkenvKissat10_sideConds_w⟩

/-! ## Master `0`-Hypothesis (`isForall = false`) 10-Decl `bs_kissat` Struct-Eta Witness -/

/-- **Wave-E6 Master `0`-Hypothesis (`isForall = false`) Full 10-Declaration `bs_kissat` Struct-Eta
Witness (`<= std3`, `0` `OmegaInaccessible`, `0` `NoMultiFieldStruct`, `0` `hasEta = false`!):**

Certifies ALL 10/10 declarations (`False`, `Nat`, `String`, `UInt64`, `ByteArray`, `Eq.{u}`,
4-index `NativeBinWp`, `evalNativeBinRc` with pure-CIC body `20` matching `bs_kissat_cic`,
`bvSolveRc`, `kissat_unsat_ok`) on `envKissat10` / `lkenvKissat10` with LIVE `hasProjections = true`
and `hasEta = true` on BOTH `String` & `ByteArray`:
- **(1)** `WFStd3CastB7` + verbatim `WFStd3CastB InBound8` + `TrEnvCastB` + `StructProjEtaEnvOk` +
  `AllFieldStructsNonRec1Field` + `AllEtaStructsNonRec1Field` + `¬ NoMultiFieldStruct`,
- **(2)** `∃ M10`, `DEnvModel boundedHierarchy8` + `DOneCtorProjSem` + `DStructDepth0` (`String`,
  `ByteArray`) + `wfStd3CastB7_consistent` + live `pi_spine_bound_of_dEnvModel_oc` on `String`,
  `ByteArray`, and `NativeBinWp`,
- **(3)** Live `0`-hyp `structEta` & `projRed` equalities on `String` (`eSymK`) AND `ByteArray`
  (`eB0K` at `kissatUnsatProgNat`) + live `kissat_unsat_ok` theorem typing,
- **(4)** Full `CrMetaStructEtaWf → SfMetaStructEtaWfMetaBundle` (including `hNatSep` for `Nat`
  separation `0 ≠ succ 0`) `∧ TcDeltaCastMetaWf ∧ TcEnvProjCastBMetaWf ∧
  TcDefEqStructCastBMetaCoreWf ∧ TrProjCastBCohWf`,
- **(5)** Both concrete `envKissat10` unguarded-`Γ` obstructions (`¬ TcDefEqStructCastBMetaCore`,
  `¬ WhnfRecCicRulesCastBLinked`). -/
theorem nv_structEta_bs_kissat_full10_zero_hyp :
    -- (1) Full 10/10 decls + live `hasProjections = true, hasEta = true` (`¬ NoMultiFieldStruct`)
    (WFStd3CastB7 budKissat10 budKissat10 envKissat10 ocKissat6 ∧
     WFStd3CastB InBound8 budKissat10 budKissat10 envKissat10 ocKissat6 ∧
     TrEnvCastB InBound8 budKissat10 budKissat10 envKissat10 ocKissat6 lkenvKissat10 ∧
     StructProjEtaEnvOk InBound8 budKissat10 envKissat10 ocKissat6 lkenvKissat10 ∧
     AllFieldStructsNonRec1Field InBound8 budKissat10 envKissat10 ocKissat6 lkenvKissat10 ∧
     AllEtaStructsNonRec1Field InBound8 budKissat10 envKissat10 ocKissat6 lkenvKissat10 ∧
     ¬ NoMultiFieldStruct lkenvKissat10) ∧
    -- (2) `M10` `DepthModel` + `DOneCtorProjSem` + `DStructDepth0` + consistency + `pi_spine_bound`
    (∃ M10 : VName → List Nat → boundedHierarchy8.Val,
      DEnvModel boundedHierarchy8 budKissat10 envKissat10 M10 ∧
      DOneCtorProjSem boundedHierarchy8 M10 ocKissat6 ∧
      DStructDepth0 boundedHierarchy8 M10 vNameString ∧
      DStructDepth0 boundedHierarchy8 M10 vNameByteArrayW ∧
      (¬ ∃ t, HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat6 0 (fun _ => 0) [] t
        (.const stdFalseName [])) ∧
      (∃ d : Nat, PiSpineBoundCastB InBound8 budKissat10 envKissat10 ocKissat6
        0 (fun _ => 0) d [] (.const vNameString [])) ∧
      (∃ d : Nat, PiSpineBoundCastB InBound8 budKissat10 envKissat10 ocKissat6
        0 (fun _ => 0) d [] (.const vNameByteArrayW [])) ∧
      (∃ d : Nat, PiSpineBoundCastB InBound8 budKissat10 envKissat10 ocKissat6
        0 (fun _ => 0) d [] (.const vNameNativeBinWpW [])) ∧
      -- (4) Full `CtxWfCastB`-guarded meta bundle discharge (ZERO legacy shortcuts!)
      (∀ v, (∀ v0, CrMetaStructEtaWf InBound8 budKissat10 envKissat10 ocKissat6 v0) →
        SfMetaStructEtaWfMetaBundle InBound8 budKissat10 budKissat10 envKissat10 ocKissat6
          lkenvKissat10 v boundedHierarchy8 M10 ∧
        TcDeltaCastMetaWf InBound8 budKissat10 envKissat10 ocKissat6 lkenvKissat10 ∧
        TcEnvProjCastBMetaWf InBound8 budKissat10 envKissat10 ocKissat6 lkenvKissat10 ∧
        TcDefEqStructCastBMetaCoreWf InBound8 budKissat10 envKissat10 ocKissat6 lkenvKissat10 v ∧
        TrProjCastBCohWf InBound8 budKissat10 envKissat10 ocKissat6 lkenvKissat10)) ∧
    -- (3) Live `0`-CR `structEta` & `projRed` on `String` & `ByteArray` + `kissat_unsat_ok`
    (IsDefEqCastB InBound8 budKissat10 envKissat10 ocKissat6 0 (fun _ => 0) [] eSymK
      (.app (.const vNameStringMkW [])
        (mkStructProj vNameString [.const vNameNat []] [.succ .zero] [] [] eSymK 0))
      (.const vNameString []) ∧
     IsDefEqCastB InBound8 budKissat10 envKissat10 ocKissat6 0 (fun _ => 0) []
      (mkStructProj vNameString [.const vNameNat []] [.succ .zero] [] [] eSymK 0)
      (trNatLit kissatSymNat) (.const vNameNat []) ∧
     IsDefEqCastB InBound8 budKissat10 envKissat10 ocKissat6 0 (fun _ => 0) [] eB0K
      (.app (.const vNameByteArrayMkW [])
        (mkStructProj vNameByteArrayW [.const vNameNat []] [.succ .zero] [] [] eB0K 0))
      (.const vNameByteArrayW []) ∧
     IsDefEqCastB InBound8 budKissat10 envKissat10 ocKissat6 0 (fun _ => 0) []
      (mkStructProj vNameByteArrayW [.const vNameNat []] [.succ .zero] [] [] eB0K 0)
      (trNatLit kissatUnsatProgNat) (.const vNameNat []) ∧
     HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat6 0 (fun _ => 0) []
      (.const vNameKissatUnsatOkW []) (vKissatUnsatOkTy eSymK eB0K eB1K eWorkK 20)) ∧
    -- (5) Concrete `envKissat10` proofs of BOTH new Wave-E6 unguarded-`Γ` obstructions!
    (¬ TcDefEqStructCastBMetaCore InBound8 budKissat10 envKissat10 ocKissat6 lkenvKissat10
      (fun _ => 0) ∧
     ¬ WhnfRecCicRulesCastBLinked InBound8 budKissat10 envKissat10 ocKissat6 lkenvKissat10
      (fun _ => 0)) := by
  obtain ⟨_, _, _, hWF7_10, _, hF10, hOk10, hOkBud10, _⟩ := envKissat10_wf7_cert
  have hWF8_10 := envKissat10_wf8_cert
  obtain ⟨hPi, hApp, hConst, hSort, hLam, hLam13, hDefnBud⟩ := envKissat10_allInv_cert
  obtain ⟨hTrEnv, hStructOk, h1F, hEta1, hNotNoMulti, hNatLit, hSafe, hBoolTrue, hEtaNat,
    hHasProj0, hCtorIn⟩ := lkenvKissat10_meta_cert
  obtain ⟨hStStr, hStBA⟩ := kissat10_structs_in_env_cert
  obtain ⟨M10, hD10, h1c10, hDepthStr10, hDepthBA10, hNatSep10⟩ := envKissat10_model_cert
  obtain ⟨_, hN, hZ, hS, _, hStr, hStrMk, _, _, hBA, hBAMk, _⟩ := envKissat10_consts_and_recs_cert
  obtain ⟨_, hOkN10, _, hOkZ10, _, hOkS10⟩ := hNatLit (Or.inl (by simp [hN]))
  have hFindStr : lkenvKissat10.find? (lkStrName1 "String") = some (.inductInfo
      { toConstantVal := ⟨lkStrName1 "String", [], .sort (.succ .zero)⟩
        numParams := 0, numIndices := 0, all := [lkStrName1 "String"]
        ctors := [lkStrName2 "String" "mk"], numNested := 0
        isRec := false, isUnsafe := false, isReflexive := false
        hasProjections := true, hasEta := true }) :=
    lkenvKissat10_find_of_mem_w (by simp [lkenvKissat10])
  have hFindStrMk : lkenvKissat10.find? (lkStrName2 "String" "mk") = some (.ctorInfo
      { toConstantVal := ⟨lkStrName2 "String" "mk", [],
          .forallE (lkStrName1 "a") (.const (lkStrName1 "Nat") [])
            (.const (lkStrName1 "String") []) .default⟩
        induct := lkStrName1 "String", cidx := 0, numParams := 0, numFields := 1
        isUnsafe := false }) :=
    lkenvKissat10_find_of_mem_w (by simp [lkenvKissat10])
  have hFindWpC : lkenvKissat10.find? (lkStrName2 "NativeBinWp" "mk_bv_unsat") = some (.ctorInfo
      { toConstantVal := ⟨lkStrName2 "NativeBinWp" "mk_bv_unsat", [],
          .app (.app (.app (.app (.const (lkStrName1 "NativeBinWp") [])
            (.app (.const (lkStrName2 "String" "mk") []) (.lit (.natVal kissatSymNat))))
            (.app (.const (lkStrName2 "ByteArray" "mk") []) (.lit (.natVal kissatUnsatProgNat))))
            (.app (.const (lkStrName2 "ByteArray" "mk") []) (.lit (.natVal kissatFuelNat))))
            (.lit (.natVal kissatWorkCap))⟩
        induct := lkStrName1 "NativeBinWp", cidx := 0, numParams := 0, numFields := 0
        isUnsafe := false }) :=
    lkenvKissat10_find_of_mem_w (by simp [lkenvKissat10])
  have hFindEqR : lkenvKissat10.find? (lkStrName2 "Eq" "refl") = some (.ctorInfo
      { toConstantVal := ⟨lkStrName2 "Eq" "refl", [lkStrName1 "u"],
          .forallE (lkStrName1 "α") (.sort (.param (lkStrName1 "u")))
            (.forallE (lkStrName1 "a") (.bvar 0)
              (.app (.app (.app (.const (lkStrName1 "Eq") [.param (lkStrName1 "u")])
                (.bvar 1)) (.bvar 0)) (.bvar 0)) .default) .default⟩
        induct := lkStrName1 "Eq", cidx := 0, numParams := 2, numFields := 0
        isUnsafe := false }) :=
    lkenvKissat10_find_of_mem_w (by simp [lkenvKissat10])
  have hSymT : HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat6 0 (fun _ => 0) [] eSymK
      (.const vNameString []) := isDefEqB_to_castB (by
    simpa [HasTypeB, eSymK, VExpr.instL, VExpr.inst] using
      IsDefEqB.appDF (.constDF hStrMk rfl rfl (by simp) (by simp) .nil hStStr.2.2.2.2.2.1)
        (trNatLit_hasTypeB hZ hS hOkZ10 hOkS10 kissatSymNat))
  have hB0T : HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat6 0 (fun _ => 0) [] eB0K
      (.const vNameByteArrayW []) := isDefEqB_to_castB (by
    simpa [HasTypeB, eB0K, VExpr.instL, VExpr.inst] using
      IsDefEqB.appDF (.constDF hBAMk rfl rfl (by simp) (by simp) .nil hStBA.2.2.2.2.2.1)
        (trNatLit_hasTypeB hZ hS hOkZ10 hOkS10 kissatUnsatProgNat))
  have hDepth0 : ∀ {sn iv cNm cv},
      lkenvKissat10.find? sn = some (.inductInfo iv) → iv.ctors = [cNm] →
      lkenvKissat10.find? cNm = some (.ctorInfo cv) → 0 < cv.numFields →
      iv.numParams = 0 ∧ iv.numIndices = 0 ∧
        DStructDepth0 boundedHierarchy8 M10 (lkNameToVName sn) := fun {sn iv cNm cv} hf hct hcv
      hnf => by
    have hm := lkEnv_find_mem_w hf
    simp only [lkenvKissat10, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ |
      ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ <;> try cases h
    · injection hct with h1; subst h1
      rw [hFindWpC] at hcv; injection hcv with hcv; injection hcv with hcv; subst hcv
      dsimp at hnf; omega
    · injection hct with h1; subst h1
      rw [hFindEqR] at hcv; injection hcv with hcv; injection hcv with hcv; subst hcv
      dsimp at hnf; omega
    · exact ⟨rfl, rfl, hDepthBA10⟩
    · exact ⟨rfl, rfl, hDepthStr10⟩
    · simp at hct
    · cases hct
  have hStrZeroT : HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat6 0 (fun _ => 0) []
      (.app (.const vNameStringMkW []) (.const vNameNatZero [])) (.const vNameString []) := by
    simpa [HasTypeCastB, VExpr.instL, VExpr.inst] using
      IsDefEqCastB.appDF (.constDF hStrMk rfl rfl (by simp) (by simp) .nil hStStr.2.2.2.2.2.1)
        (.constDF hZ rfl rfl (by simp) (by simp) .nil hOkZ10)
  have hStrAllDF : ∀ d ∈ vStringDeclKw.allDefEqs, envKissat10.defeqs d := fun d hd =>
    Or.inl (Or.inl ((addInduct_defeqs_iff_w vNativeBinWpDeclK envKissat6 d).mpr
      (Or.inl ((addInduct_defeqs_iff_w vEqDecl envKissat5 d).mpr
        (Or.inl ((addInduct_defeqs_iff_w vByteArrayDeclKw envKissat4 d).mpr
          (Or.inl (Or.inl ((addInduct_defeqs_iff_w vStringDeclKw envKissat2 d).mpr
            (Or.inr hd))))))))))
  have hStrEtaSome : ∃ df, vStringDeclKw.structEtaDefEq? = some df := by
    have hNS : vNameNat ≠ vNameString :=
      vName_ne_of_root_w (ra := "Nat") (rb := "String") rfl rfl (by decide)
    exact Option.isSome_iff_exists.mp (by
      simp [VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct, VInductDecl.isRec,
        VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst, vStringDeclKw, hNS])
  obtain ⟨dfStrEta, hStrEtaEq⟩ := hStrEtaSome
  have hOkConstT : HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat6 0 (fun _ => 0) []
      (.const vNameKissatUnsatOkW []) (vKissatUnsatOkTy eSymK eB0K eB1K eWorkK 20) := by
    have hIL : (vKissatUnsatOkTy eSymK eB0K eB1K eWorkK 20).instL [] =
        vKissatUnsatOkTy eSymK eB0K eB1K eWorkK 20 := by
      have hSymWf : eSymK.WF 0 0 := app_const_trNatLit_wf_w vNameStringMkW kissatSymNat
      have hB0Wf : eB0K.WF 0 0 := app_const_trNatLit_wf_w vNameByteArrayMkW kissatUnsatProgNat
      have hB1Wf : eB1K.WF 0 0 := app_const_trNatLit_wf_w vNameByteArrayMkW kissatFuelNat
      have hWorkWf : eWorkK.WF 0 0 := trNatLit_wf 0 0 kissatWorkCap
      exact vExpr_instL_closed0_w [] (by
        simp [vKissatUnsatOkTy, VExpr.LevelWF, VLevel.WF, hSymWf.1, hB0Wf.1, hB1Wf.1,
          hWorkWf.1, (trNatLit_wf 0 0 20).1])
    simpa [HasTypeCastB, hIL] using
      IsDefEqCastB.constDF (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
        (oneCtor := ocKissat6) (U := 0) (v := fun _ => 0) (Γ := [])
        hOk10 rfl rfl (by simp) (by simp) .nil hOkBud10
  refine ⟨⟨hWF7_10, hWF8_10, hTrEnv, hStructOk, h1F, hEta1, hNotNoMulti⟩,
    ⟨M10, hD10, h1c10, hDepthStr10, hDepthBA10,
     wfStd3CastB7_consistent hWF7_10 hF10,
     pi_spine_bound_of_dEnvModel_oc boundedHierarchy8 hWF8_10.closed hD10 h1c10,
     pi_spine_bound_of_dEnvModel_oc boundedHierarchy8 hWF8_10.closed hD10 h1c10,
     pi_spine_bound_of_dEnvModel_oc boundedHierarchy8 hWF8_10.closed hD10 h1c10,
     fun v hCr =>
       let B : SfMetaStructEtaWfMetaBundle InBound8 budKissat10 budKissat10 envKissat10 ocKissat6
           lkenvKissat10 v boundedHierarchy8 M10 :=
         ⟨inBoundWf_le8, hTrEnv, hPi, hApp, hConst, hSort, hLam, hLam13, hDefnBud, hSafe,
          hNatLit, by simp [hN], hNatSep10, hBoolTrue, hStructOk, h1F, hEta1, hEtaNat, hDepth0,
          hHasProj0, hCtorIn, hD10, h1c10, hCr⟩
       ⟨B, B.to_deltaMetaWf, B.to_envProjMetaWf, B.to_structMetaCoreWf, B.to_trProjCastBCohWf⟩⟩,
    ⟨structEta_eq_nonRec1Field inBoundWf_le8 hWF8_10.closed hWF8_10.curIdx_lt hStStr hSymT,
     projRed_eq_nonRec1Field inBoundWf_le8 hWF8_10.closed hWF8_10.curIdx_lt hStStr
       (isDefEqB_to_castB (trNatLit_hasTypeB hZ hS hOkZ10 hOkS10 kissatSymNat)),
     structEta_eq_nonRec1Field inBoundWf_le8 hWF8_10.closed hWF8_10.curIdx_lt hStBA hB0T,
     projRed_eq_nonRec1Field inBoundWf_le8 hWF8_10.closed hWF8_10.curIdx_lt hStBA
       (isDefEqB_to_castB (trNatLit_hasTypeB hZ hS hOkZ10 hOkS10 kissatUnsatProgNat)),
     hOkConstT⟩,
    ⟨obstruct_structEtaProjTyped_unguarded_false inBoundWf_le8 hWF8_10.closed hWF8_10.curIdx_lt
       (indNm := lkStrName1 "String") (ctorNm := lkStrName2 "String" "mk")
       (fields := [.const (lkStrName2 "Nat" "zero") []])
       (ownS' := .app (.const vNameStringMkW []) (.const vNameNatZero []))
       hFindStr rfl hFindStrMk rfl rfl Nat.zero_lt_one rfl ⟨trivial, trivial⟩
       (.app (.const rfl) (.const rfl)) hStrZeroT,
     obstruct_etaStructRule_unguarded_false inBoundWf_le8 hWF8_10.closed hWF8_10.curIdx_lt
       (indNm := lkStrName1 "String") (cNm0 := lkStrName2 "String" "mk")
       (decl := vStringDeclKw) (it := vStringDeclKw.types[0]'(by decide))
       (df := dfStrEta) (w := .succ .zero)
       hFindStr rfl rfl hFindStrMk Nat.zero_lt_one rfl rfl hStrAllDF hStrEtaEq
       (by show 1 ≤ 8; omega)
       (.constDF hStr rfl rfl (by simp) (by simp) .nil hStStr.2.2.2.2.1)⟩⟩

end

-- Compile-time zero-hypothesis (`isForall = false`) guard on the master witness!
#eval show Lean.CoreM Unit from do
  let nm := ``nv_structEta_bs_kissat_full10_zero_hyp
  let some info := (← Lean.getEnv).find? nm | throwError "missing {nm}"
  if info.type.isForall then
    throwError "{nm} must be a 0-hypothesis statement (isForall = false), got: {info.type}"

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 lkenvKissat10_meta_cert
#assert_std3 nv_structEta_bs_kissat_full10_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaWitness
