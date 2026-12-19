/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitnessHelpers
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 Zero-Hypothesis (`isForall = false`) Inductive Preservation Witnesses
(`SingleFile/UnivMetaIndPreserveWitness`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations, compile-time `#eval` `isForall = false`
check) non-vacuity certification of Wave-E5 `SF-E5-MetaInd`:

1. **`nv_indPreserve_chain_eq_quot_nat_bool_myId_zero_hyp` (`0` hyps, `isForall = false`):**
   - Runs our ACTUAL inductive step theorems from `VEnv.empty` through ALL 5 declarations
     `empty → Eq.{u} → Quot → Nat → Bool → def myId.{u}` in BOTH:
     - **Regime A (`Sort 0..8`, `<= std3`, `0` `OmegaInaccessible`!)**:
       `sfMetaIndState7_empty → Eq → Quot → Nat → Bool → sfMetaIndState7_step_defn_to_verbatim8`,
       producing **VERBATIM `SfMetaIndState InBound8 boundedHierarchy8`** + all structural guards
       (`NoMultiFieldStruct`, `NoZeroIndexOneCtor`, `hnoEta`, `hKLink`, `hNoEtaEnv`) +
       `CrMetaBaseWf → SfMetaIndWfMetaBundle InBound8` (100% `CtxWfCastB`-guarded, ZERO vacuous
       unguarded-`Γ` projections!) + live `pi_spine_bound`, `delta` unfolding of `myId.{0}`,
       `nat_lit_ty` (`trNatLit 42`), and `Bool.true` typing!
     - **Regime B (`InBound := fun _ => True`, `VBudget.top`, `0` `Sort 8` ceiling!)**:
       `sfMetaIndState_empty_top → Eq → Quot → Nat → Bool → myId` over ANY
       `Hsem : SemHierarchy (fun _ => True)`, producing **VERBATIM
       `SfMetaIndState (fun _ => True)`** and
       `CrMetaBaseWf → SfMetaIndWfMetaBundle (fun _ => True)`!
     - **Upstream Unguarded-`Γ` Obstructions (`0` `sorry`):** proves that unguarded `hCast13`,
       `CastBTypeTo13`, and `PiDomTransferCastB` are all `→ False` on closed environments
       (`envW5` / arbitrary `env.Closed`), that `CtxWf13`/`CtxWfCastB` rejects all 3 ill-formed
       contexts, and that `CrMetaBaseWf` is immune to `λ (_ : Sort 7), Sort 7` at `Sort 8`!
2. **`nv_indPreserve_bs_kissat_audit_and_chain_zero_hyp` (`0` hyps, `isForall = false`):**
   - Certifies the exact concrete `sfDecodeFilePure` audits for ALL 6 witness streams
     (`bs_kissat`, `bs_kissat_cic`, `bs_cec`, `bs_cec_cic`, `bs_arisca`, `bs_arisca_cic`:
     `maxConcreteLevel = 1 ≤ 7`, `maxEvalLevelAtParam5 = 5 ≤ 7`, `allPureCore = true`,
     6 inducts / 3 defns / 1 thm),
   - Runs the live Regime A (`WFStd3CastB7`, `Sort 0..8`, `<= std3`, `0` `OmegaInaccessible`) +
     `DEnvModel boundedHierarchy8` + `DOneCtorProjSem` inductive chain across the **exact first
     6 declarations of `bs_kissat`**:
     `VEnv.empty → False → Nat → String (oc ≠ False!) → UInt64 := Nat → ByteArray (oc ≠ False!) →
     Eq.{u}`, firing LIVE `pi_spine_bound_of_dEnvModel_oc` (with `oc ≠ False`!) and
     `wfStd3CastB7_consistent` (`¬ ∃ t, ... False`, `<= std3`),
   - Jointly certifies ALL **5** honest obstructions: concrete `0`-hyp obstructions on
     `vStringDeclKw`/`vByteArrayDeclKw` struct-η & `DeclOneCtorField`, concrete `0`-hyp
     `¬ StdStringPreludeOk budKissat6 envKissat6` on `envKissat6`, concrete `0`-hyp
     `wfStd3CastB7_badAcc` + `obstruct_dEnvModel_badAcc_false`, plus the universal conditional
     obstructions (`isForall = true`) for `NoMultiFieldStruct`, `StdStringPreludeOk`, and
     unlinked `hKLink` on `Nat`+`NativeBinWp`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness

open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTopWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepthInd
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitnessHelpers

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaIndPreserveWitness leaked arch imports: {arch.toList}"

public section

/-! ## 1. Inductive Chain Witnesses — Regime A (`<= std3`, `Sort 0..8`) & Regime B (Unbounded) -/

private theorem addInductBudget_le_mono_w {InBound1 InBound2 : Nat → Prop}
    (hIB : ∀ k, InBound1 k → InBound2 k) {bud1 bud2 : VBudget} (hble : bud1.LE bud2)
    (decl : VInductDecl) (okInd : List Nat → Prop) :
    (addInductBudget (InBound := InBound1) bud1 decl okInd).LE
      (addInductBudget (InBound := InBound2) bud2 decl okInd) := by
  refine ⟨fun c us h => ?_, fun df us h => ?_⟩
  · simp only [addInductBudget] at h ⊢
    split at h
    · next h1 => simp only [h1]; exact h
    · next h1 =>
      simp only [h1]; split at h
      · next h2 => simp only [h2]; exact ⟨h.1, hIB _ h.2⟩
      · next h2 => simp only [h2]; exact hble.1 c us h
  · simp only [addInductBudget] at h ⊢
    split at h
    · next h1 => simp only [h1]; exact ⟨h.1, hIB _ h.2⟩
    · next h1 =>
      simp only [h1]; split at h
      · next h2 => simp only [h2]; exact h
      · next h2 => simp only [h2]; exact hble.2 df us h

private theorem lkenvW4_find_myId_none_w : lkenvW4.find? lkNmMyId = none := by
  have hne : ∀ s r, vNameRoot (lkNameToVName s) = some r.toUTF8.toList → r ≠ "myId" →
      (s == lkNmMyId) = false := fun s r hr hne =>
    lkName_eq_false_w (vName_ne_of_root_w hr rfl hne)
  unfold lkenvW4 lkenvW3 lkenvW2 lkenvW1 LkEnv.find?
  simp only [List.find?_cons, List.find?_nil, Option.map_none,
    hne lkNmBoolRec "Bool" rfl (by decide), hne lkNmBoolTrue "Bool" rfl (by decide),
    hne lkNmBoolFalse "Bool" rfl (by decide), hne lkNmBool "Bool" rfl (by decide),
    hne (lkStrName2 "Nat" "rec") "Nat" rfl (by decide),
    hne (lkStrName2 "Nat" "succ") "Nat" rfl (by decide),
    hne (lkStrName2 "Nat" "zero") "Nat" rfl (by decide),
    hne (lkStrName1 "Nat") "Nat" rfl (by decide),
    hne (lkStrName2 "Quot" "ind") "Quot" rfl (by decide),
    hne (lkStrName2 "Quot" "lift") "Quot" rfl (by decide),
    hne (lkStrName2 "Quot" "mk") "Quot" rfl (by decide),
    hne (lkStrName1 "Quot") "Quot" rfl (by decide),
    hne (lkStrName2 "Eq" "rec") "Eq" rfl (by decide),
    hne (lkStrName2 "Eq" "refl") "Eq" rfl (by decide),
    hne (lkStrName1 "Eq") "Eq" rfl (by decide)]

private theorem envBool_myId_fresh_w : envBool.constants vNameMyId = none := by
  have hne : ∀ (decl : VInductDecl) (r : String), r ≠ "myId" →
      (∀ nm ∈ decl.allDeclaredNames, vNameRoot nm = some r.toUTF8.toList) →
      vNameMyId ∉ decl.allDeclaredNames := fun decl r hnr hrt hm =>
    vName_ne_of_root_w (ra := "myId") (rb := r) rfl (hrt _ hm) hnr.symm rfl
  rw [envBool, addInduct_lookup_old (hne vBoolDecl "Bool" (by decide) (fun nm hm => by
    simp only [VInductDecl.allDeclaredNames, vBoolDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> rfl))]
  rw [envNat, addInduct_lookup_old (hne vNatDecl "Nat" (by decide) (fun nm hm => by
    simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> rfl))]
  have hnq : ∀ c, vNameRoot c = some "Quot".toUTF8.toList → vNameMyId ≠ c :=
    fun c hc => vName_ne_of_root_w (ra := "myId") (rb := "Quot") rfl hc (by decide)
  simp only [envQuot, Spec.VEnv.addQuot, Spec.VEnv.addDefEqList, Spec.VEnv.addConstRaw,
    hnq vNameQuotInd rfl, hnq vNameQuotLift rfl, hnq vNameQuotMk rfl, hnq vNameQuot rfl,
    ↓reduceIte]
  rw [envEq, addInduct_lookup_old (hne vEqDecl "Eq" (by decide) (fun nm hm => by
    simp only [VInductDecl.allDeclaredNames, vEqDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> rfl))]; rfl

private theorem wit_chain_regimeA_to_nat_w :
    ∃ M3 : VName → List Nat → boundedHierarchy8.Val,
      SfMetaIndState7 budW3 budW3 envNat (fun _ _ _ _ _ _ => False) lkenvW3 M3 ∧
      IndBudSyncedFor InBound8 budW3 envNat vEqDecl ∧
      IndBudSyncedFor InBound8 budW3 envNat vNatDecl ∧
      envQuot.constants vNameString = none := by
  have hS0 := sfMetaIndState7_empty
  have hEqWFB7 : InductWFB InBound7 VBudget.empty Spec.VEnv.empty vEqDecl okLe5 :=
    vEqDecl_inductWFB_gen_w inBoundWf_le7 vEqDecl_wf (fun u hu => by
      have := hu u List.mem_cons_self; show u + 1 ≤ 7; omega)
  have hocEq1Pt : ∀ I np ni nf nrecs curIdx,
      ¬ DeclOneCtorField (.induct vEqDecl) I np ni nf nrecs curIdx := by
    intro I np ni nf nrecs curIdx ⟨it, c, hts, hcs, _, _, _, _, _, hlt, _, _⟩
    simp only [vEqDecl, List.cons.injEq, and_true] at hts; subst hts
    simp only [List.cons.injEq, and_true] at hcs; subst hcs; simp at hlt
  have hocEq1 : (fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.induct vEqDecl) I np ni nf nrecs curIdx) =
      (fun _ _ _ _ _ _ => False) := by
    funext I np ni nf nrecs curIdx
    exact propext ⟨fun h => h.elim id (hocEq1Pt _ _ _ _ _ _), Or.inl⟩
  have hEqLk := addInduct_const_lookup vEqDecl_wf
  have hE1 : envEq.constants vNameEq = some ⟨1, vEqType⟩ := hEqLk.1 0 (by decide)
  have hE2 : envEq.constants vNameEqRefl = some ⟨1, vEqReflType⟩ :=
    hEqLk.2.1 0 (by decide) 0 (by decide)
  have hE3 : envEq.constants vNameEq.mkRec =
      some ⟨2, vEqDecl.recTypeExpr 0 (vEqDecl.types[0]'(by decide))⟩ := hEqLk.2.2 0 (by decide)
  have hEqAllInv : InductDefEqAllInv InBound8 budW1 envEq (fun _ _ _ _ _ _ => False) vEqDecl :=
    vEqDecl_allInv inBoundWf_le8 hE1 hE2 hE3 (fun df uE u hdf hok => by
        have h1 : df ∈ vEqDecl.iotaDefEqs ∨ df ∈ vEqDecl.kDefEq?.toList := by
          rw [vEq_vNat_allDefEqs_wt.2.1, List.mem_append, List.mem_singleton] at hdf
          rcases hdf with rfl | hK
          · exact Or.inl List.mem_cons_self
          · exact Or.inr hK
        dsimp only [budW1, addInductBudget] at hok; rw [ite_eq_left h1] at hok
        have hu5 : u ≤ 5 := hok.1 u List.mem_cons_self
        have huE7 : uE ≤ 7 := hok.2
        refine ⟨show u + 1 ≤ 8 by omega, show uE + 1 ≤ 8 by omega, ?_, ?_, ?_⟩
        · dsimp only [budW1, addInductBudget]; simp [VInductDecl.indNames, vEqDecl, okLe5, hu5]
        · dsimp only [budW1, addInductBudget]; simp [vEqDecl, okLe5, hu5]
        · dsimp only [budW1, addInductBudget]
          have hne1 : vNameEq.mkRec ≠ vNameEq := VName.mkStr2_ne_mkStr1 "Eq" "rec" "Eq"
          have hne2 : vNameEq.mkRec ≠ vNameEqRefl := VName.mkStr2_ne_of_snd_ne (by decide)
          simp [VInductDecl.indNames, vEqDecl, okLe5, usIndOfRec, elimUnivOfRec,
            InBound7, hne1, hne2, hu5, huE7])
  obtain ⟨M1, hDM1, _⟩ := dEnvModel_addEq_dp boundedHierarchy8 (fun _ => inBound7_to_inBound8)
    hS0.hCl hS0.hUses hS0.hDModel hEqWFB7
  have hSyncEq1 : IndBudSyncedFor InBound8 budW1 envEq vEqDecl :=
    indBudSyncedFor_addInductBudget (fun _ => inBound7_to_inBound8) hS0.hUses rfl (fun _ _ h => h)
      hEqWFB7
  have hEqNotNat : ∀ s : String, s ≠ "zero" ∧ s ≠ "succ" ∧ s ≠ "rec" →
      envEq.constants (VName.mkStr2 "Nat" s) = none := fun s _ => by
    rw [envEq, addInduct_lookup_old (by
      intro hm; simp only [VInductDecl.allDeclaredNames, vEqDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h <;>
      exact vName_ne_of_root_w (ra := "Nat") (rb := "Eq") rfl rfl (by decide) h)]; rfl
  have hEqAbsent : envEq.constants vNameNat = none ∧ envEq.constants vNameNatZero = none ∧
      envEq.constants vNameNatSucc = none ∧ envEq.constants vNameString = none ∧
      envEq.constants vNameBoolTrue = none := by
    have hnone : ∀ c r, vNameRoot c = some r → r ≠ "Eq".toUTF8.toList → envEq.constants c = none :=
      fun c r hr hne => by
        rw [envEq, addInduct_lookup_old (by
          intro hm; simp only [VInductDecl.allDeclaredNames, vEqDecl, List.map_cons, List.map_nil,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
            List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl <;> exact hne (Option.some.inj hr.symm))]; rfl
    exact ⟨hnone _ _ rfl (fun h => (by decide : "Nat" ≠ "Eq") (String.toUTF8_toList_inj h)),
      hnone _ _ rfl (fun h => (by decide : "Nat" ≠ "Eq") (String.toUTF8_toList_inj h)),
      hnone _ _ rfl (fun h => (by decide : "Nat" ≠ "Eq") (String.toUTF8_toList_inj h)),
      hnone _ _ rfl (fun h => (by decide : "String" ≠ "Eq") (String.toUTF8_toList_inj h)),
      hnone _ _ rfl (fun h => (by decide : "Bool" ≠ "Eq") (String.toUTF8_toList_inj h))⟩
  have hS1 : SfMetaIndState7 budW1 budW1 envEq (fun _ _ _ _ _ _ => False) lkenvW1 M1 :=
    hocEq1 ▸ sfMetaIndState7_step_induct hS0 lkenvW1_addInduct_w.1 lkenvW1_addInduct_w.2 hEqWFB7
      respectsStdHooks_eq_w (hocEq1.symm ▸ hEqAllInv) hDM1
      (fun h => False.elim (h.elim id (hocEq1Pt _ _ _ _ _ _)))
      (lkenvW1_recWfStrong_w hSyncEq1)
      (oneCtorNonMutNonRec_of_noMultiFieldStruct lkenvW1_noMultiField_w)
      (natOps_of_no_ops_w hEqNotNat)
      (stdLitPreludeOk_of_absent hEqAbsent.1 hEqAbsent.2.1 hEqAbsent.2.2.1 hEqAbsent.2.2.2.1
        (fun _ h => by
          change envEq.constants vNameBoolTrue = _ at h
          rw [hEqAbsent.2.2.2.2] at h; cases h))
  -- Step 2: `Quot` via `sfMetaIndState7_step_quot` (`budW2 := budQuotBound (· ≤ 5) budW1`)
  have hLkQFresh : lkenvW1.find? (lkStrName1 "Quot") = none ∧
      lkenvW1.find? (lkStrName2 "Quot" "mk") = none ∧
      lkenvW1.find? (lkStrName2 "Quot" "lift") = none ∧
      lkenvW1.find? (lkStrName2 "Quot" "ind") = none := by
    have hnone : ∀ q, vNameRoot (lkNameToVName q) = some "Quot".toUTF8.toList →
        lkenvW1.find? q = none := fun q hq => by
      have hne : ∀ s, vNameRoot (lkNameToVName s) = some "Eq".toUTF8.toList → (s == q) = false :=
        fun s hs => lkName_eq_false_w
          (vName_ne_of_root_w (ra := "Eq") (rb := "Quot") hs hq (by decide))
      unfold lkenvW1 LkEnv.find?
      simp only [List.find?_cons, List.find?_nil, Option.map_none,
        hne (lkStrName2 "Eq" "rec") rfl, hne (lkStrName2 "Eq" "refl") rfl,
        hne (lkStrName1 "Eq") rfl]
    exact ⟨hnone _ rfl, hnone _ rfl, hnone _ rfl, hnone _ rfl⟩
  have hQNotNat : ∀ s : String, s ≠ "zero" ∧ s ≠ "succ" ∧ s ≠ "rec" →
      envQuot.constants (VName.mkStr2 "Nat" s) = none := fun s hs => by
    have hne : ∀ c, vNameRoot c = some "Quot".toUTF8.toList → VName.mkStr2 "Nat" s ≠ c :=
      fun c hc => vName_ne_of_root_w (ra := "Nat") (rb := "Quot") rfl hc (by decide)
    simp only [envQuot, Spec.VEnv.addQuot, Spec.VEnv.addDefEqList, Spec.VEnv.addConstRaw,
      hne vNameQuotInd rfl, hne vNameQuotLift rfl, hne vNameQuotMk rfl, hne vNameQuot rfl,
      ↓reduceIte]
    exact hEqNotNat s hs
  have hQAbsent : envQuot.constants vNameNat = none ∧ envQuot.constants vNameNatZero = none ∧
      envQuot.constants vNameNatSucc = none ∧ envQuot.constants vNameString = none ∧
      envQuot.constants vNameBoolTrue = none := by
    have hstepQ : ∀ c r, vNameRoot c = some r → r ≠ "Quot".toUTF8.toList →
        envEq.constants c = none → envQuot.constants c = none := fun c r hr hne h0 => by
      have h1 : ∀ q, vNameRoot q = some "Quot".toUTF8.toList → c ≠ q := fun q hq heq => by
        subst heq; rw [hr] at hq; injection hq with h; exact hne h
      simp only [envQuot, Spec.VEnv.addQuot, Spec.VEnv.addDefEqList, Spec.VEnv.addConstRaw,
        h1 vNameQuotInd rfl, h1 vNameQuotLift rfl, h1 vNameQuotMk rfl, h1 vNameQuot rfl,
        ↓reduceIte]; exact h0
    exact ⟨hstepQ _ _ rfl (fun h => (by decide : "Nat" ≠ "Quot") (String.toUTF8_toList_inj h))
        hEqAbsent.1,
      hstepQ _ _ rfl (fun h => (by decide : "Nat" ≠ "Quot") (String.toUTF8_toList_inj h))
        hEqAbsent.2.1,
      hstepQ _ _ rfl (fun h => (by decide : "Nat" ≠ "Quot") (String.toUTF8_toList_inj h))
        hEqAbsent.2.2.1,
      hstepQ _ _ rfl (fun h => (by decide : "String" ≠ "Quot") (String.toUTF8_toList_inj h))
        hEqAbsent.2.2.2.1,
      hstepQ _ _ rfl (fun h => (by decide : "Bool" ≠ "Quot") (String.toUTF8_toList_inj h))
        hEqAbsent.2.2.2.2⟩
  obtain ⟨M2, hS2⟩ := sfMetaIndState7_step_quot (P := (· ≤ 5)) hS1 nv_quot_precond rfl rfl hLkQFresh
    (fun u hu => ⟨show u ≤ 7 by omega, by
      dsimp only [budW1, addInductBudget]; simp [VInductDecl.indNames, vEqDecl, okLe5, hu]⟩)
    (natOps_of_no_ops_w hQNotNat)
    (stdLitPreludeOk_of_absent hQAbsent.1 hQAbsent.2.1 hQAbsent.2.2.1 hQAbsent.2.2.2.1
      (fun _ h => by
        change envQuot.constants vNameBoolTrue = _ at h; rw [hQAbsent.2.2.2.2] at h; cases h))
  -- Step 3: `Nat` via `sfMetaIndState7_step_induct` (`budW3`)
  have hNatWFB7 : InductWFB InBound7 budW2 envQuot vNatDecl (fun _ => True) :=
    vNatDecl_inductWFB_gen_w inBoundWf_le7 vNatDecl_wf
  have hocEq3Pt : ∀ I np ni nf nrecs curIdx,
      ¬ DeclOneCtorField (.induct vNatDecl) I np ni nf nrecs curIdx := by
    intro I np ni nf nrecs curIdx ⟨_, _, hts, hcs, _⟩
    simp [vNatDecl] at hts; subst hts; simp at hcs
  have hocEq3 : (fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.induct vNatDecl) I np ni nf nrecs curIdx) =
      (fun _ _ _ _ _ _ => False) := by
    funext I np ni nf nrecs curIdx
    exact propext ⟨fun h => h.elim id (hocEq3Pt _ _ _ _ _ _), Or.inl⟩
  obtain ⟨_, _, _, _, _, _, _, hN, hNZ, hNS, hNRec⟩ := envNat_consts_lookup_wt
  have hNatAllInv : InductDefEqAllInv InBound8 budW3 envNat (fun _ _ _ _ _ _ => False) vNatDecl :=
    vNatDecl_allInv inBoundWf_le8 hN hNZ hNS hNRec (fun df uE hdf hok => by
      have h1 : df ∈ vNatDecl.iotaDefEqs ∨ df ∈ vNatDecl.kDefEq?.toList := by
        rw [vEq_vNat_allDefEqs_wt.2.2.2] at hdf; exact Or.inl hdf
      dsimp only [budW3, addInductBudget] at hok; rw [ite_eq_left h1] at hok
      have huE7 : uE ≤ 7 := hok.2
      refine ⟨show uE + 1 ≤ 8 by omega, ?_, ?_, ?_, ?_⟩
      · dsimp only [budW3, addInductBudget]; simp [VInductDecl.indNames, vNatDecl]
      · dsimp only [budW3, addInductBudget]; simp [vNatDecl]
      · dsimp only [budW3, addInductBudget]; simp [vNatDecl]
      · dsimp only [budW3, addInductBudget]
        have hne1 : vNameNat.mkRec ≠ vNameNat := VName.mkStr2_ne_mkStr1 "Nat" "rec" "Nat"
        have hne2 : vNameNat.mkRec ≠ vNameNatZero := VName.mkStr2_ne_of_snd_ne (by decide)
        have hne3 : vNameNat.mkRec ≠ vNameNatSucc := VName.mkStr2_ne_of_snd_ne (by decide)
        simp [VInductDecl.indNames, vNatDecl, elimUnivOfRec, InBound7, hne1, hne2, hne3, huE7])
  obtain ⟨M3, hDM3_8, _⟩ := dEnvModel_addNat boundedHierarchy8 hS2.hUses hS2.hDModel
    hQAbsent.1 hQAbsent.2.1 hQAbsent.2.2.1
    (vNatDecl_wf.names_fresh vNameNat.mkRec (by simp [VInductDecl.allDeclaredNames, vNatDecl]))
    (okInd := fun _ => True)
  have hDM3 : DEnvModel boundedHierarchy8 budW3 envNat M3 :=
    dEnvModel_mono_bud boundedHierarchy8
      (fun c us h => (addInductBudget_le_mono_w (fun _ => inBound7_to_inBound8)
        ⟨fun _ _ x => x, fun _ _ x => x⟩ vNatDecl (fun _ => True)).1 c us h)
      (fun df us h => (addInductBudget_le_mono_w (fun _ => inBound7_to_inBound8)
        ⟨fun _ _ x => x, fun _ _ x => x⟩ vNatDecl (fun _ => True)).2 df us h) hDM3_8
  have hSyncNat3 : IndBudSyncedFor InBound8 budW3 envNat vNatDecl :=
    indBudSyncedFor_addInductBudget (fun _ => inBound7_to_inBound8) hS2.hUses rfl (fun _ _ h => h)
      hNatWFB7
  have hSyncEq3 : IndBudSyncedFor InBound8 budW3 envNat vEqDecl := by
    have hLeQ3 : envQuot.LE envNat := VInductDecl.le_addInduct vNatDecl_wf
    have hEqSync2 : IndBudSyncedFor InBound8 budW2 envQuot vEqDecl :=
      indBudSyncedFor_mono_ext (VEnv.le_addQuot nv_quot_precond)
        (fun c us hne hok => by
          have h1 : ¬ (c = vNameQuot ∨ c = vNameQuotMk ∨ c = vNameQuotInd) := fun hx => by
            rcases hx with rfl | rfl | rfl
            · exact hne nv_quot_precond.2.2.1
            · exact hne nv_quot_precond.2.2.2.1
            · exact hne nv_quot_precond.2.2.2.2.2
          have h2 : c ≠ vNameQuotLift := fun h => hne (h ▸ nv_quot_precond.2.2.2.2.1)
          dsimp only [budW2, budQuotBound]; rw [ite_eq_right h1, ite_eq_right h2]; exact hok)
        (fun df us hdf hok => by
          have h1 : df ≠ vQuotIndDefEq := fun h => by
            subst h; have hu := (hS1.hUses.2 _ hdf).1
            simp [vQuotIndDefEq, vQuotRelTy, VExpr.lams, VExpr.apps, VExpr.hasConst,
              nv_quot_precond.2.2.1, nv_quot_precond.2.2.2.1,
              nv_quot_precond.2.2.2.2.2] at hu
          have h2 : df ≠ vQuotLiftDefEq := fun h => by
            subst h; have hu := (hS1.hUses.2 _ hdf).1
            simp [vQuotLiftDefEq, vQuotRelTy, vQuotLiftSanity, VExpr.lams, VExpr.apps,
              VExpr.hasConst, nv_quot_precond.2.2.2.1, nv_quot_precond.2.2.2.2.1] at hu
          dsimp only [budW2, budQuotBound]; rw [ite_eq_right h1, ite_eq_right h2]; exact hok)
        (fun c us hne hok => by
          have h1 : ¬ (c = vNameQuot ∨ c = vNameQuotMk ∨ c = vNameQuotInd) := fun hx => by
            rcases hx with rfl | rfl | rfl
            · exact hne nv_quot_precond.2.2.1
            · exact hne nv_quot_precond.2.2.2.1
            · exact hne nv_quot_precond.2.2.2.2.2
          have h2 : c ≠ vNameQuotLift := fun h => hne (h ▸ nv_quot_precond.2.2.2.2.1)
          dsimp only [budW2, budQuotBound] at hok; rw [ite_eq_right h1, ite_eq_right h2] at hok
          exact hok)
        (fun n hn => by
          simp only [VInductDecl.allDeclaredNames, vEqDecl, List.map_cons, List.map_nil,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
            List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hn
          rcases hn with rfl | rfl | rfl
          · rw [hE1]; simp
          · rw [hE2]; simp
          · rw [hE3]; simp)
        (fun df hdf => Or.inr hdf) hSyncEq1
    exact indBudSyncedFor_mono_ext hLeQ3
      (fun c us hne hok => by
        have hnm : c ∉ vNatDecl.allDeclaredNames := fun hm => hne (vNatDecl_wf.names_fresh c hm)
        have c1 : vNatDecl.indNames.contains c = false := by
          cases h : vNatDecl.indNames.contains c; · rfl
          · exact False.elim (hnm (List.mem_append_left _ (List.mem_append_left _
              (List.elem_iff.mp h))))
        have c2 : (vNatDecl.types.flatMap fun it' => it'.ctors.map VInductCtor.name).contains c =
            false := by
          cases h : (vNatDecl.types.flatMap fun it' => it'.ctors.map VInductCtor.name).contains c
          · rfl
          · exact False.elim (hnm (List.mem_append_left _ (List.mem_append_right _
              (List.elem_iff.mp h))))
        have c3 : (vNatDecl.types.map fun it' => it'.name.mkRec).contains c = false := by
          cases h : (vNatDecl.types.map fun it' => it'.name.mkRec).contains c; · rfl
          · exact False.elim (hnm (List.mem_append_right _ (List.elem_iff.mp h)))
        dsimp only [budW3, addInductBudget]; rw [c1, c2, c3]; exact hok)
      (fun df us hdf hok => by
        obtain ⟨_, hn1, hn2⟩ := dAddInduct_old_defeq_not_mem hS2.hUses vNatDecl_wf hdf
        dsimp only [budW3, addInductBudget]; rw [ite_eq_right hn1, ite_eq_right hn2]; exact hok)
      (fun c us hne hok => addInductBudget_okConst_old
        (fun hm => hne (vNatDecl_wf.names_fresh c hm)) hok)
      (fun n hn => by
        have hle := VEnv.le_addQuot nv_quot_precond
        simp only [VInductDecl.allDeclaredNames, vEqDecl, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
          List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl | rfl
        · rw [show envQuot.constants vNameEq = _ from hle.1 _ _ hE1]; simp
        · rw [show envQuot.constants vNameEqRefl = _ from hle.1 _ _ hE2]; simp
        · rw [show envQuot.constants vNameEq.mkRec = _ from hle.1 _ _ hE3]; simp)
      (fun df hdf => (VEnv.le_addQuot nv_quot_precond).2 df (Or.inr hdf)) hEqSync2
  have hLit3 : StdLitPreludeOk budW3 envNat :=
    ⟨fun _ => ⟨hN, by dsimp only [budW3, addInductBudget]; simp [VInductDecl.indNames, vNatDecl],
      hNZ, by dsimp only [budW3, addInductBudget]; simp [vNatDecl],
      hNS, by dsimp only [budW3, addInductBudget]; simp [vNatDecl]⟩,
     fun h => False.elim (h (by
       rw [envNat, addInduct_lookup_old (by
         intro hm; simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
           List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
           List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
         rcases hm with h1 | h1 | h1 | h1 <;>
         exact vName_ne_of_root_w (ra := "String") (rb := "Nat") rfl rfl (by decide) h1)]
       exact hQAbsent.2.2.2.1)),
     fun _ h => by
       have hbn : envNat.constants vNameBoolTrue = none := by
         rw [envNat, addInduct_lookup_old (by
           intro hm; simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
             List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
             List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
           rcases hm with h1 | h1 | h1 | h1 <;>
           exact vName_ne_of_root_w (ra := "Bool") (rb := "Nat") rfl rfl (by decide) h1)]
         exact hQAbsent.2.2.2.2
       rw [hbn] at h; cases h⟩
  exact ⟨M3,
    hocEq3 ▸ sfMetaIndState7_step_induct hS2 lkenvW3_addInduct_w.1 lkenvW3_addInduct_w.2 hNatWFB7
      respectsStdHooks_nat_w (hocEq3.symm ▸ hNatAllInv) hDM3
      (fun h => False.elim (h.elim id (hocEq3Pt _ _ _ _ _ _)))
      (lkenvW3_recWfStrong_w hSyncEq3 hSyncNat3)
      (oneCtorNonMutNonRec_of_noMultiFieldStruct lkenvW3_noMultiField_w)
      (natOps_of_no_ops_w (fun _ hs => envNat_natOp_none_wt hs)) hLit3,
    hSyncEq3, hSyncNat3, hQAbsent.2.2.2.1⟩

/-- **Regime A (`Sort 0..8`, `<= std3`, `0` `OmegaInaccessible`) Inductive Chain Witness:**
runs our ACTUAL step theorems `sfMetaIndState7_empty → Eq → Quot → Nat → Bool →
sfMetaIndState7_step_defn_to_verbatim8 (myId)` to construct **VERBATIM `SfMetaIndState InBound8
boundedHierarchy8 budW5 budW5 envW5 False lkenvW5 M5`** with `0` hypotheses! -/
theorem wit_chain_regimeA_eq_quot_nat_bool_myId :
    ∃ M5 : VName → List Nat → boundedHierarchy8.Val,
      SfMetaIndState InBound8 boundedHierarchy8 budW5 budW5 envW5 (fun _ _ _ _ _ _ => False)
        lkenvW5 M5 := by
  obtain ⟨M3, hS3, hSyncEq3, hSyncNat3, hQStrNone⟩ := wit_chain_regimeA_to_nat_w
  obtain ⟨_, _, _, _, _, _, _, hN, hNZ, hNS, hNRec⟩ := envNat_consts_lookup_wt
  -- Step 4: `Bool` via `sfMetaIndState7_step_induct` (`budW4`)
  have hBoolWFB7 : InductWFB InBound7 budW3 envNat vBoolDecl (fun _ => True) :=
    vBoolDecl_inductWFB_gen_w inBoundWf_le7 vBoolDecl_wf
  have hocEq4Pt : ∀ I np ni nf nrecs curIdx,
      ¬ DeclOneCtorField (.induct vBoolDecl) I np ni nf nrecs curIdx := by
    intro I np ni nf nrecs curIdx ⟨_, _, hts, hcs, _⟩
    simp [vBoolDecl] at hts; subst hts; simp at hcs
  have hocEq4 : (fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.induct vBoolDecl) I np ni nf nrecs curIdx) =
      (fun _ _ _ _ _ _ => False) := by
    funext I np ni nf nrecs curIdx
    exact propext ⟨fun h => h.elim id (hocEq4Pt _ _ _ _ _ _), Or.inl⟩
  obtain ⟨_, _, _, _, _, _, _, hNB, hNZB, hNSB, _, hB, hBF, hBT, hBRec⟩ := envBool_consts_lookup_w
  have hBoolAllInv :
      InductDefEqAllInv InBound8 budW4 envBool (fun _ _ _ _ _ _ => False) vBoolDecl :=
    vBoolDecl_allInv inBoundWf_le8 hB hBF hBT hBRec (fun df uE hdf hok => by
      have h1 : df ∈ vBoolDecl.iotaDefEqs ∨ df ∈ vBoolDecl.kDefEq?.toList := by
        have hA : vBoolDecl.allDefEqs = vBoolDecl.iotaDefEqs := by
          simp [VInductDecl.allDefEqs, VInductDecl.kDefEq?, VInductDecl.structEtaDefEq?,
            VInductDecl.isNonRecStruct, VInductDecl.projRedDefEqs, VInductDecl.unitEqDefEq?,
            VInductDecl.isUnitStruct, vBoolDecl]
        rw [hA] at hdf; exact Or.inl hdf
      dsimp only [budW4, addInductBudget] at hok; rw [ite_eq_left h1] at hok
      have huE7 : uE ≤ 7 := hok.2
      refine ⟨show uE + 1 ≤ 8 by omega, ?_, ?_, ?_, ?_⟩
      · dsimp only [budW4, addInductBudget]; simp [VInductDecl.indNames, vBoolDecl]
      · dsimp only [budW4, addInductBudget]; simp [vBoolDecl]
      · dsimp only [budW4, addInductBudget]; simp [vBoolDecl]
      · dsimp only [budW4, addInductBudget]
        have hne1 : vNameBool.mkRec ≠ vNameBool := VName.mkStr2_ne_mkStr1 "Bool" "rec" "Bool"
        have hne2 : vNameBool.mkRec ≠ vNameBoolFalse := VName.mkStr2_ne_of_snd_ne (by decide)
        have hne3 : vNameBool.mkRec ≠ vNameBoolTrue := VName.mkStr2_ne_of_snd_ne (by decide)
        simp [VInductDecl.indNames, vBoolDecl, elimUnivOfRec, InBound7, hne1, hne2, hne3, huE7])
  obtain ⟨M4, hDM4_8, _, _, _, _⟩ := dEnvModel_addBool boundedHierarchy8 hS3.hUses hS3.hDModel
    (vBoolDecl_wf.names_fresh vNameBool (by simp [VInductDecl.allDeclaredNames, vBoolDecl]))
    (vBoolDecl_wf.names_fresh vNameBoolFalse (by simp [VInductDecl.allDeclaredNames, vBoolDecl]))
    (vBoolDecl_wf.names_fresh vNameBoolTrue (by simp [VInductDecl.allDeclaredNames, vBoolDecl]))
    (vBoolDecl_wf.names_fresh vNameBool.mkRec (by simp [VInductDecl.allDeclaredNames, vBoolDecl]))
    (okInd := fun _ => True)
  have hDM4 : DEnvModel boundedHierarchy8 budW4 envBool M4 :=
    dEnvModel_mono_bud boundedHierarchy8
      (fun c us h => (addInductBudget_le_mono_w (fun _ => inBound7_to_inBound8)
        ⟨fun _ _ x => x, fun _ _ x => x⟩ vBoolDecl (fun _ => True)).1 c us h)
      (fun df us h => (addInductBudget_le_mono_w (fun _ => inBound7_to_inBound8)
        ⟨fun _ _ x => x, fun _ _ x => x⟩ vBoolDecl (fun _ => True)).2 df us h) hDM4_8
  have hLift34C : ∀ c us, envNat.constants c ≠ none → budW3.okConst c us → budW4.okConst c us :=
    fun c us hne hok => by
      have hnm : c ∉ vBoolDecl.allDeclaredNames := fun hm => hne (vBoolDecl_wf.names_fresh c hm)
      have c1 : vBoolDecl.indNames.contains c = false := by
        cases h : vBoolDecl.indNames.contains c; · rfl
        · exact False.elim (hnm (List.mem_append_left _ (List.mem_append_left _
            (List.elem_iff.mp h))))
      have c2 : (vBoolDecl.types.flatMap fun it' => it'.ctors.map VInductCtor.name).contains c =
          false := by
        cases h : (vBoolDecl.types.flatMap fun it' => it'.ctors.map VInductCtor.name).contains c
        · rfl
        · exact False.elim (hnm (List.mem_append_left _ (List.mem_append_right _
            (List.elem_iff.mp h))))
      have c3 : (vBoolDecl.types.map fun it' => it'.name.mkRec).contains c = false := by
        cases h : (vBoolDecl.types.map fun it' => it'.name.mkRec).contains c; · rfl
        · exact False.elim (hnm (List.mem_append_right _ (List.elem_iff.mp h)))
      dsimp only [budW4, addInductBudget]; rw [c1, c2, c3]; exact hok
  have hLift34D : ∀ df us, envNat.defeqs df → budW3.okDefEq df us → budW4.okDefEq df us :=
    fun df us hdf hok => by
      obtain ⟨_, hn1, hn2⟩ := dAddInduct_old_defeq_not_mem hS3.hUses vBoolDecl_wf hdf
      dsimp only [budW4, addInductBudget]; rw [ite_eq_right hn1, ite_eq_right hn2]; exact hok
  have hBack34C : ∀ c us, envNat.constants c ≠ none → budW4.okConst c us → budW3.okConst c us :=
    fun c us hne hok => addInductBudget_okConst_old
      (fun hm => hne (vBoolDecl_wf.names_fresh c hm)) hok
  have hSyncBool4 : IndBudSyncedFor InBound8 budW4 envBool vBoolDecl :=
    indBudSyncedFor_addInductBudget (fun _ => inBound7_to_inBound8) hS3.hUses rfl (fun _ _ h => h)
      hBoolWFB7
  have hSyncNat4 : IndBudSyncedFor InBound8 budW4 envBool vNatDecl :=
    indBudSyncedFor_mono_ext (VInductDecl.le_addInduct vBoolDecl_wf) hLift34C hLift34D hBack34C
      (fun n hn => by
        simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
          List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl | rfl | rfl <;> simp [hN, hNZ, hNS, hNRec])
      (fun df hdf => Or.inr hdf) hSyncNat3
  have hSyncEq4 : IndBudSyncedFor InBound8 budW4 envBool vEqDecl :=
    indBudSyncedFor_mono_ext (VInductDecl.le_addInduct vBoolDecl_wf) hLift34C hLift34D hBack34C
      (fun n hn => by
        obtain ⟨hE1, hE2, hE3, _⟩ := envNat_consts_lookup_wt
        simp only [VInductDecl.allDeclaredNames, vEqDecl, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
          List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl | rfl <;> simp [hE1, hE2, hE3])
      (fun df hdf => (VEnv.le_trans (VEnv.le_addQuot nv_quot_precond)
        (VInductDecl.le_addInduct vNatDecl_wf)).2 df (Or.inr hdf)) hSyncEq3
  have hStrNone4 : envBool.constants vNameString = none := by
    rw [envBool, addInduct_lookup_old (by
      intro hm; simp only [VInductDecl.allDeclaredNames, vBoolDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1 | h1 | h1 <;>
      exact vName_ne_of_root_w (ra := "String") (rb := "Bool") rfl rfl (by decide) h1)]
    rw [envNat, addInduct_lookup_old (by
      intro hm; simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1 | h1 | h1 <;>
      exact vName_ne_of_root_w (ra := "String") (rb := "Nat") rfl rfl (by decide) h1)]
    exact hQStrNone
  have hLit4 : StdLitPreludeOk budW4 envBool :=
    ⟨fun _ => ⟨hNB,
        hLift34C _ _ (by simp [hN])
          (by dsimp only [budW3, addInductBudget]; simp [VInductDecl.indNames, vNatDecl]),
        hNZB,
        hLift34C _ _ (by simp [hNZ]) (by dsimp only [budW3, addInductBudget]; simp [vNatDecl]),
        hNSB,
        hLift34C _ _ (by simp [hNS]) (by dsimp only [budW3, addInductBudget]; simp [vNatDecl])⟩,
     fun h => False.elim (h hStrNone4),
     fun ci h => by rw [hBT] at h; injection h with h; subst h; rfl⟩
  have hS4 : SfMetaIndState7 budW4 budW4 envBool (fun _ _ _ _ _ _ => False) lkenvW4 M4 :=
    hocEq4 ▸ sfMetaIndState7_step_induct hS3 lkenvW4_addInduct_w.1 lkenvW4_addInduct_w.2 hBoolWFB7
      respectsStdHooks_bool_w (hocEq4.symm ▸ hBoolAllInv) hDM4
      (fun h => False.elim (h.elim id (hocEq4Pt _ _ _ _ _ _)))
      (lkenvW4_recWfStrong_w hSyncEq4 hSyncNat4 hSyncBool4)
      (oneCtorNonMutNonRec_of_noMultiFieldStruct lkenvW4_noMultiField_w)
      (natOps_of_no_ops_w (fun _ hs => envBool_not_natOp_w hs)) hLit4
  -- Step 5: `def myId.{u}` via `sfMetaIndState7_step_defn_to_verbatim8` → verbatim `InBound8`!
  have hAddMyId : lkenvW4.addConst (.defnInfo lkMyIdDefnValW) = some lkenvW5 := by
    unfold LkEnv.addConst LkEnv.contains
    change (if (lkenvW4.find? lkNmMyId).isSome then none else some lkenvW5) = some lkenvW5
    rw [lkenvW4_find_myId_none_w]; rfl
  have hMyIdFreshV : envBool.constants vNameMyId = none := envBool_myId_fresh_w
  have hMyIdAddV : Spec.VEnv.AddDecl envBool (.defn vNameMyId 1 vMyIdTy vMyIdVal) envW5 :=
    .defn hMyIdFreshV
      (.forallEDF (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl))
        (.forallEDF (.bvar .zero) (.bvar (.succ .zero))))
      (.lamDF (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl))
        (.lamDF (.bvar .zero) (.bvar .zero)))
      ⟨⟨Nat.zero_lt_one, trivial, trivial⟩, trivial, Nat.zero_lt_one, Nat.lt_succ_self 1⟩
      ⟨⟨Nat.zero_lt_one, trivial, trivial⟩, trivial, Nat.zero_lt_one, Nat.zero_lt_two⟩
  have hMyIdTrTy : TrExprS envBool lkenvW4 [lkNmU] .empty lkMyIdTy vMyIdTy :=
    .forallE (.sort (by simp [lkLevelToVLevel, lkLookupParamIdx]))
      (.forallE (.bvar rfl) (.bvar rfl))
  have hMyIdTrVal : TrExprS envBool lkenvW4 [lkNmU] .empty lkMyIdVal vMyIdVal :=
    .lam (.sort (by simp [lkLevelToVLevel, lkLookupParamIdx])) (.lam (.bvar rfl) (.bvar rfl))
  have hMyIdNotNat : ∀ s : String, s ≠ "zero" ∧ s ≠ "succ" ∧ s ≠ "rec" →
      envW5.constants (VName.mkStr2 "Nat" s) = none := fun s hs => by
    have hne : VName.mkStr2 "Nat" s ≠ vNameMyId :=
      vName_ne_of_root_w (ra := "Nat") (rb := "myId") rfl rfl (by decide)
    simp only [envW5, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne, ↓reduceIte]
    exact envBool_not_natOp_w hs
  have hLit5 : StdLitPreludeOk budW5 envW5 := by
    have hNne : vNameNat ≠ vNameMyId :=
      vName_ne_of_root_w (ra := "Nat") (rb := "myId") rfl rfl (by decide)
    have hZne : vNameNatZero ≠ vNameMyId :=
      vName_ne_of_root_w (ra := "Nat") (rb := "myId") rfl rfl (by decide)
    have hSne : vNameNatSucc ≠ vNameMyId :=
      vName_ne_of_root_w (ra := "Nat") (rb := "myId") rfl rfl (by decide)
    have hStrne : vNameString ≠ vNameMyId :=
      vName_ne_of_root_w (ra := "String") (rb := "myId") rfl rfl (by decide)
    have hBne : vNameBoolTrue ≠ vNameMyId :=
      vName_ne_of_root_w (ra := "Bool") (rb := "myId") rfl rfl (by decide)
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hLit4.1 (Or.inl (by simp [hNB]))
    refine ⟨fun _ => ⟨by simp [envW5, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hNne, h1],
        by dsimp only [budW5, budAddDefn]; rw [ite_eq_right hNne]; exact h2,
        by simp [envW5, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hZne, h3],
        by dsimp only [budW5, budAddDefn]; rw [ite_eq_right hZne]; exact h4,
        by simp [envW5, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hSne, h5],
        by dsimp only [budW5, budAddDefn]; rw [ite_eq_right hSne]; exact h6⟩,
      fun h => False.elim (h (by
        simp only [envW5, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hStrne, ↓reduceIte]
        exact hStrNone4)),
      fun ci h => hLit4.2.2 ci
        (by simpa [envW5, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hBne] using h)⟩
  refine ⟨_, sfMetaIndState7_step_defn_to_verbatim8 hS4 hAddMyId rfl ⟨trivial, trivial, trivial⟩
    (by simp [lkMyIdDefnValW, List.Nodup]) hMyIdTrTy hMyIdTrVal hMyIdFreshV respectsStdHooks_myId_w
    ⟨⟨Nat.zero_lt_one, trivial, trivial⟩, trivial, Nat.zero_lt_one, Nat.lt_succ_self 1⟩
    ⟨⟨Nat.zero_lt_one, trivial, trivial⟩, trivial, Nat.zero_lt_one, Nat.zero_lt_two⟩
    rfl rfl hMyIdAddV rfl (fun _ _ h => h)
    (fun c us hne hok => by
      have hne' : c ≠ vNameMyId := fun h => hne (h ▸ hMyIdFreshV)
      dsimp only [budW5, budAddDefn]; rw [ite_eq_right hne']; exact hok)
    (fun df us hdf hok => by
      have hne' : df ≠ vMyIdDf := fun h => by
        subst h; have hu := (hS4.hUses.2 _ hdf).1
        simp [vMyIdDf, VExpr.hasConst, hMyIdFreshV] at hu
      dsimp only [budW5, budAddDefn]; rw [ite_eq_right hne']; exact hok)
    (fun c us hc hok => by
      change c ≠ vNameMyId at hc
      dsimp only [budW5, budAddDefn] at hok; rw [ite_eq_right hc] at hok; exact hok)
    (fun df us hd hok => by
      change df ≠ vMyIdDf at hd
      dsimp only [budW5, budAddDefn] at hok; rw [ite_eq_right hd] at hok; exact hok)
    (fun df us hd hok => by
      change df ≠ vMyIdDf at hd
      dsimp only [budW5, budAddDefn] at hok; rw [ite_eq_right hd] at hok; exact hok)
    (fun us => by
      change budW5.okConst vNameMyId us ↔ budW5.okDefEq vMyIdDf us
      simp [budW5, budAddDefn])
    (fun us _ hor => by
      have hu6 : us.getD 0 0 ≤ 6 := by
        rcases hor with h | h
        · change budW5.okConst vNameMyId us at h; simp [budW5, budAddDefn] at h; exact h
        · change budW5.okDefEq vMyIdDf us at h; simp [budW5, budAddDefn] at h; exact h
      rw [List.getD_eq_getElem?_getD] at hu6
      change HasTypeCastB InBound8 budW4 envBool (fun _ _ _ _ _ _ => False) 1
        (fun i => us.getD i 0) [] vMyIdVal vMyIdTy
      exact .lamDF (by simp [VLevel.eval, InBound8]; omega)
        (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl)
          (by simp [VLevel.eval, InBound8]; omega))
        (.lamDF (by simp [VLevel.eval, InBound8]; omega) (.bvar .zero) (.bvar .zero)))
    (fun us _ hok => by
      have hu6 : us.getD 0 0 ≤ 6 := by
        change budW5.okDefEq vMyIdDf us at hok; simp [budW5, budAddDefn] at hok; exact hok
      rw [List.getD_eq_getElem?_getD] at hu6
      change HasTypeB InBound7 budW4 envBool 1 (fun i => us.getD i 0) [] vMyIdVal vMyIdTy
      exact .lamDF (by simp [VLevel.eval, InBound7]; omega)
        (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl)
          (by simp [VLevel.eval, InBound7]; omega))
        (.lamDF (by simp [VLevel.eval, InBound7]; omega) (.bvar .zero) (.bvar .zero)))
    (natOps_of_no_ops_w hMyIdNotNat) hLit5⟩

/-- **Regime B (`InBound := fun _ => True`, `VBudget.top`, `0` `Sort 8` ceiling) Inductive Chain
Witness:** runs `sfMetaIndState_empty_top Hsem → Eq → Quot → Nat → Bool → myId` over ANY
`Hsem : SemHierarchy (fun _ => True)`! -/
theorem wit_chain_regimeB_eq_quot_nat_bool_myId (Hsem : SemHierarchy (fun _ => True)) :
    ∃ M5 : VName → List Nat → Hsem.Val,
      SfMetaIndState (fun _ => True) Hsem VBudget.top VBudget.top envW5 (fun _ _ _ _ _ _ => False)
        lkenvW5 M5 := by
  have hIBt : InBoundWf (fun _ => True) := ⟨trivial, trivial, fun _ _ => trivial⟩
  have hS0 := sfMetaIndState_empty_top Hsem
  have hEqWFB : InductWFB (fun _ => True) VBudget.top Spec.VEnv.empty vEqDecl (fun _ => True) :=
    vEqDecl_inductWFB_gen_w hIBt vEqDecl_wf (fun _ _ => trivial)
  have hBudEq : addInductBudget (InBound := fun _ => True) VBudget.top vEqDecl (fun _ => True) =
      VBudget.top := addInductBudget_top vEqDecl
  have hBudNat : addInductBudget (InBound := fun _ => True) VBudget.top vNatDecl (fun _ => True) =
      VBudget.top := addInductBudget_top vNatDecl
  have hBudBool : addInductBudget (InBound := fun _ => True) VBudget.top vBoolDecl (fun _ => True) =
      VBudget.top := addInductBudget_top vBoolDecl
  have hocEq1Pt : ∀ I np ni nf nrecs curIdx,
      ¬ DeclOneCtorField (.induct vEqDecl) I np ni nf nrecs curIdx := by
    intro I np ni nf nrecs curIdx ⟨it, c, hts, hcs, _, _, _, _, _, hlt, _, _⟩
    simp only [vEqDecl, List.cons.injEq, and_true] at hts; subst hts
    simp only [List.cons.injEq, and_true] at hcs; subst hcs; simp at hlt
  have hocEq1 : (fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.induct vEqDecl) I np ni nf nrecs curIdx) =
      (fun _ _ _ _ _ _ => False) := by
    funext I np ni nf nrecs curIdx
    exact propext ⟨fun h => h.elim id (hocEq1Pt _ _ _ _ _ _), Or.inl⟩
  have hocEq3Pt : ∀ I np ni nf nrecs curIdx,
      ¬ DeclOneCtorField (.induct vNatDecl) I np ni nf nrecs curIdx := by
    intro I np ni nf nrecs curIdx ⟨_, _, hts, hcs, _⟩
    simp [vNatDecl] at hts; subst hts; simp at hcs
  have hocEq3 : (fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.induct vNatDecl) I np ni nf nrecs curIdx) =
      (fun _ _ _ _ _ _ => False) := by
    funext I np ni nf nrecs curIdx
    exact propext ⟨fun h => h.elim id (hocEq3Pt _ _ _ _ _ _), Or.inl⟩
  have hocEq4Pt : ∀ I np ni nf nrecs curIdx,
      ¬ DeclOneCtorField (.induct vBoolDecl) I np ni nf nrecs curIdx := by
    intro I np ni nf nrecs curIdx ⟨_, _, hts, hcs, _⟩
    simp [vBoolDecl] at hts; subst hts; simp at hcs
  have hocEq4 : (fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.induct vBoolDecl) I np ni nf nrecs curIdx) =
      (fun _ _ _ _ _ _ => False) := by
    funext I np ni nf nrecs curIdx
    exact propext ⟨fun h => h.elim id (hocEq4Pt _ _ _ _ _ _), Or.inl⟩
  have hEqLk := addInduct_const_lookup vEqDecl_wf
  obtain ⟨M1, hDM1, _⟩ := dEnvModel_addEq_dp Hsem (fun _ _ => trivial) hS0.hCl hS0.hUses hS0.hDModel
    hEqWFB
  have hEqNotNat : ∀ s : String, s ≠ "zero" ∧ s ≠ "succ" ∧ s ≠ "rec" →
      envEq.constants (VName.mkStr2 "Nat" s) = none := fun s _ => by
    rw [envEq, addInduct_lookup_old (by
      intro hm; simp only [VInductDecl.allDeclaredNames, vEqDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h <;>
      exact vName_ne_of_root_w (ra := "Nat") (rb := "Eq") rfl rfl (by decide) h)]; rfl
  have hEqAbsent : envEq.constants vNameNat = none ∧ envEq.constants vNameNatZero = none ∧
      envEq.constants vNameNatSucc = none ∧ envEq.constants vNameString = none ∧
      envEq.constants vNameBoolTrue = none := by
    have hnone : ∀ c r, vNameRoot c = some r → r ≠ "Eq".toUTF8.toList → envEq.constants c = none :=
      fun c r hr hne => by
        rw [envEq, addInduct_lookup_old (by
          intro hm; simp only [VInductDecl.allDeclaredNames, vEqDecl, List.map_cons, List.map_nil,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
            List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl <;> exact hne (Option.some.inj hr.symm))]; rfl
    exact ⟨hnone _ _ rfl (fun h => (by decide : "Nat" ≠ "Eq") (String.toUTF8_toList_inj h)),
      hnone _ _ rfl (fun h => (by decide : "Nat" ≠ "Eq") (String.toUTF8_toList_inj h)),
      hnone _ _ rfl (fun h => (by decide : "Nat" ≠ "Eq") (String.toUTF8_toList_inj h)),
      hnone _ _ rfl (fun h => (by decide : "String" ≠ "Eq") (String.toUTF8_toList_inj h)),
      hnone _ _ rfl (fun h => (by decide : "Bool" ≠ "Eq") (String.toUTF8_toList_inj h))⟩
  have hS1 : SfMetaIndState (fun _ => True) Hsem VBudget.top VBudget.top envEq
      (fun _ _ _ _ _ _ => False) lkenvW1 M1 := by
    have h := sfMetaIndState_step_induct hS0 lkenvW1_addInduct_w.1 lkenvW1_addInduct_w.2 hEqWFB
      respectsStdHooks_eq_w
      (vEqDecl_allInv hIBt (hEqLk.1 0 (by decide)) (hEqLk.2.1 0 (by decide) 0 (by decide))
        (hEqLk.2.2 0 (by decide)) (fun _ _ _ _ _ => ⟨trivial, trivial, by rw [hBudEq]; trivial,
          by rw [hBudEq]; trivial, by rw [hBudEq]; trivial⟩))
      hDM1 (fun h => False.elim (h.elim id (hocEq1Pt _ _ _ _ _ _)))
      (lkenvW1_recWfStrong_w (hBudEq.symm ▸ indBudSyncedFor_top (env := envEq) (decl := vEqDecl)
        ⟨Spec.VEnv.empty, VInductDecl.le_addInduct vEqDecl_wf, vEqDecl_wf⟩))
      (oneCtorNonMutNonRec_of_noMultiFieldStruct lkenvW1_noMultiField_w)
      (natOps_of_no_ops_w hEqNotNat)
      (stdLitPreludeOk_of_absent hEqAbsent.1 hEqAbsent.2.1 hEqAbsent.2.2.1 hEqAbsent.2.2.2.1
        (fun _ h => by
          change envEq.constants vNameBoolTrue = _ at h; rw [hEqAbsent.2.2.2.2] at h; cases h))
    change SfMetaIndState (fun _ => True) Hsem _ _ envEq _ lkenvW1 M1 at h
    simpa only [hBudEq, hocEq1] using h
  have hLkQFresh : lkenvW1.find? (lkStrName1 "Quot") = none ∧
      lkenvW1.find? (lkStrName2 "Quot" "mk") = none ∧
      lkenvW1.find? (lkStrName2 "Quot" "lift") = none ∧
      lkenvW1.find? (lkStrName2 "Quot" "ind") = none := by
    have hnone : ∀ q, vNameRoot (lkNameToVName q) = some "Quot".toUTF8.toList →
        lkenvW1.find? q = none := fun q hq => by
      have hne : ∀ s, vNameRoot (lkNameToVName s) = some "Eq".toUTF8.toList → (s == q) = false :=
        fun s hs => lkName_eq_false_w
          (vName_ne_of_root_w (ra := "Eq") (rb := "Quot") hs hq (by decide))
      unfold lkenvW1 LkEnv.find?
      simp only [List.find?_cons, List.find?_nil, Option.map_none,
        hne (lkStrName2 "Eq" "rec") rfl, hne (lkStrName2 "Eq" "refl") rfl,
        hne (lkStrName1 "Eq") rfl]
    exact ⟨hnone _ rfl, hnone _ rfl, hnone _ rfl, hnone _ rfl⟩
  have hQNotNat : ∀ s : String, s ≠ "zero" ∧ s ≠ "succ" ∧ s ≠ "rec" →
      envQuot.constants (VName.mkStr2 "Nat" s) = none := fun s hs => by
    have hne : ∀ c, vNameRoot c = some "Quot".toUTF8.toList → VName.mkStr2 "Nat" s ≠ c :=
      fun c hc => vName_ne_of_root_w (ra := "Nat") (rb := "Quot") rfl hc (by decide)
    simp only [envQuot, Spec.VEnv.addQuot, Spec.VEnv.addDefEqList, Spec.VEnv.addConstRaw,
      hne vNameQuotInd rfl, hne vNameQuotLift rfl, hne vNameQuotMk rfl, hne vNameQuot rfl,
      ↓reduceIte]; exact hEqNotNat s hs
  have hQAbsent : envQuot.constants vNameNat = none ∧ envQuot.constants vNameNatZero = none ∧
      envQuot.constants vNameNatSucc = none ∧ envQuot.constants vNameString = none ∧
      envQuot.constants vNameBoolTrue = none := by
    have hstepQ : ∀ c r, vNameRoot c = some r → r ≠ "Quot".toUTF8.toList →
        envEq.constants c = none → envQuot.constants c = none := fun c r hr hne h0 => by
      have h1 : ∀ q, vNameRoot q = some "Quot".toUTF8.toList → c ≠ q := fun q hq heq => by
        subst heq; rw [hr] at hq; injection hq with h; exact hne h
      simp only [envQuot, Spec.VEnv.addQuot, Spec.VEnv.addDefEqList, Spec.VEnv.addConstRaw,
        h1 vNameQuotInd rfl, h1 vNameQuotLift rfl, h1 vNameQuotMk rfl, h1 vNameQuot rfl,
        ↓reduceIte]; exact h0
    exact ⟨hstepQ _ _ rfl (fun h => (by decide : "Nat" ≠ "Quot") (String.toUTF8_toList_inj h))
        hEqAbsent.1,
      hstepQ _ _ rfl (fun h => (by decide : "Nat" ≠ "Quot") (String.toUTF8_toList_inj h))
        hEqAbsent.2.1,
      hstepQ _ _ rfl (fun h => (by decide : "Nat" ≠ "Quot") (String.toUTF8_toList_inj h))
        hEqAbsent.2.2.1,
      hstepQ _ _ rfl (fun h => (by decide : "String" ≠ "Quot") (String.toUTF8_toList_inj h))
        hEqAbsent.2.2.2.1,
      hstepQ _ _ rfl (fun h => (by decide : "Bool" ≠ "Quot") (String.toUTF8_toList_inj h))
        hEqAbsent.2.2.2.2⟩
  obtain ⟨M2, hS2⟩ := sfMetaIndState_step_quot_top hS1 nv_quot_precond rfl rfl hLkQFresh
    (natOps_of_no_ops_w hQNotNat)
    (stdLitPreludeOk_of_absent hQAbsent.1 hQAbsent.2.1 hQAbsent.2.2.1 hQAbsent.2.2.2.1
      (fun _ h => by
        change envQuot.constants vNameBoolTrue = _ at h; rw [hQAbsent.2.2.2.2] at h; cases h))
  obtain ⟨_, _, _, _, _, _, _, hN, hNZ, hNS, hNRec⟩ := envNat_consts_lookup_wt
  obtain ⟨M3, hDM3, _⟩ := dEnvModel_addNat Hsem hS2.hUses hS2.hDModel
    hQAbsent.1 hQAbsent.2.1 hQAbsent.2.2.1
    (vNatDecl_wf.names_fresh vNameNat.mkRec (by simp [VInductDecl.allDeclaredNames, vNatDecl]))
    (okInd := fun _ => True)
  have hS3 : SfMetaIndState (fun _ => True) Hsem VBudget.top VBudget.top envNat
      (fun _ _ _ _ _ _ => False) lkenvW3 M3 := by
    have h := sfMetaIndState_step_induct hS2 lkenvW3_addInduct_w.1 lkenvW3_addInduct_w.2
      (vNatDecl_inductWFB_gen_w hIBt vNatDecl_wf) respectsStdHooks_nat_w
      (vNatDecl_allInv hIBt hN hNZ hNS hNRec (fun _ _ _ _ => ⟨trivial, by rw [hBudNat]; trivial,
        by rw [hBudNat]; trivial, by rw [hBudNat]; trivial, by rw [hBudNat]; trivial⟩))
      hDM3 (fun h => False.elim (h.elim id (hocEq3Pt _ _ _ _ _ _)))
      (lkenvW3_recWfStrong_w
        (hBudNat.symm ▸ indBudSyncedFor_top (env := envNat) (decl := vEqDecl)
          ⟨Spec.VEnv.empty, VEnv.le_trans (VInductDecl.le_addInduct vEqDecl_wf)
            (VEnv.le_trans (VEnv.le_addQuot nv_quot_precond)
              (VInductDecl.le_addInduct vNatDecl_wf)), vEqDecl_wf⟩)
        (hBudNat.symm ▸ indBudSyncedFor_top (env := envNat) (decl := vNatDecl)
          ⟨envQuot, VInductDecl.le_addInduct vNatDecl_wf, vNatDecl_wf⟩))
      (oneCtorNonMutNonRec_of_noMultiFieldStruct lkenvW3_noMultiField_w)
      (natOps_of_no_ops_w (fun _ hs => envNat_natOp_none_wt hs))
      ⟨fun _ => ⟨hN, by rw [hBudNat]; trivial, hNZ, by rw [hBudNat]; trivial, hNS,
         by rw [hBudNat]; trivial⟩,
       fun h => False.elim (h (by
         rw [addInduct_lookup_old (by
           intro hm; simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
             List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
             List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
           rcases hm with h1 | h1 | h1 | h1 <;>
           exact vName_ne_of_root_w (ra := "String") (rb := "Nat") rfl rfl (by decide) h1)]
         exact hQAbsent.2.2.2.1)),
       fun _ h => by
         have hbn : envNat.constants vNameBoolTrue = none := by
           rw [envNat, addInduct_lookup_old (by
             intro hm; simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons,
               List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
               List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
             rcases hm with h1 | h1 | h1 | h1 <;>
             exact vName_ne_of_root_w (ra := "Bool") (rb := "Nat") rfl rfl (by decide) h1)]
           exact hQAbsent.2.2.2.2
         change envNat.constants vNameBoolTrue = _ at h; rw [hbn] at h; cases h⟩
    change SfMetaIndState (fun _ => True) Hsem _ _ envNat _ lkenvW3 M3 at h
    simpa only [hBudNat, hocEq3] using h
  obtain ⟨_, _, _, _, _, _, _, hNB, hNZB, hNSB, _, hB, hBF, hBT, hBRec⟩ := envBool_consts_lookup_w
  obtain ⟨M4, hDM4, _, _, _, _⟩ := dEnvModel_addBool Hsem hS3.hUses hS3.hDModel
    (vBoolDecl_wf.names_fresh vNameBool (by simp [VInductDecl.allDeclaredNames, vBoolDecl]))
    (vBoolDecl_wf.names_fresh vNameBoolFalse (by simp [VInductDecl.allDeclaredNames, vBoolDecl]))
    (vBoolDecl_wf.names_fresh vNameBoolTrue (by simp [VInductDecl.allDeclaredNames, vBoolDecl]))
    (vBoolDecl_wf.names_fresh vNameBool.mkRec (by simp [VInductDecl.allDeclaredNames, vBoolDecl]))
    (okInd := fun _ => True)
  have hStrNone4 : envBool.constants vNameString = none := by
    rw [envBool, addInduct_lookup_old (by
      intro hm; simp only [VInductDecl.allDeclaredNames, vBoolDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1 | h1 | h1 <;>
      exact vName_ne_of_root_w (ra := "String") (rb := "Bool") rfl rfl (by decide) h1)]
    rw [envNat, addInduct_lookup_old (by
      intro hm; simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1 | h1 | h1 <;>
      exact vName_ne_of_root_w (ra := "String") (rb := "Nat") rfl rfl (by decide) h1)]
    exact hQAbsent.2.2.2.1
  have hS4 : SfMetaIndState (fun _ => True) Hsem VBudget.top VBudget.top envBool
      (fun _ _ _ _ _ _ => False) lkenvW4 M4 := by
    have h := sfMetaIndState_step_induct hS3 lkenvW4_addInduct_w.1 lkenvW4_addInduct_w.2
      (vBoolDecl_inductWFB_gen_w hIBt vBoolDecl_wf) respectsStdHooks_bool_w
      (vBoolDecl_allInv hIBt hB hBF hBT hBRec (fun _ _ _ _ => ⟨trivial, by rw [hBudBool]; trivial,
        by rw [hBudBool]; trivial, by rw [hBudBool]; trivial, by rw [hBudBool]; trivial⟩))
      hDM4 (fun h => False.elim (h.elim id (hocEq4Pt _ _ _ _ _ _)))
      (lkenvW4_recWfStrong_w
        (hBudBool.symm ▸ indBudSyncedFor_top (env := envBool) (decl := vEqDecl)
          ⟨Spec.VEnv.empty, VEnv.le_trans (VInductDecl.le_addInduct vEqDecl_wf)
            (VEnv.le_trans (VEnv.le_addQuot nv_quot_precond)
              (VEnv.le_trans (VInductDecl.le_addInduct vNatDecl_wf)
                (VInductDecl.le_addInduct vBoolDecl_wf))), vEqDecl_wf⟩)
        (hBudBool.symm ▸ indBudSyncedFor_top (env := envBool) (decl := vNatDecl)
          ⟨envQuot, VEnv.le_trans (VInductDecl.le_addInduct vNatDecl_wf)
            (VInductDecl.le_addInduct vBoolDecl_wf), vNatDecl_wf⟩)
        (hBudBool.symm ▸ indBudSyncedFor_top (env := envBool) (decl := vBoolDecl)
          ⟨envNat, VInductDecl.le_addInduct vBoolDecl_wf, vBoolDecl_wf⟩))
      (oneCtorNonMutNonRec_of_noMultiFieldStruct lkenvW4_noMultiField_w)
      (natOps_of_no_ops_w (fun _ hs => envBool_not_natOp_w hs))
      ⟨fun _ => ⟨hNB, by rw [hBudBool]; trivial, hNZB, by rw [hBudBool]; trivial, hNSB,
         by rw [hBudBool]; trivial⟩,
       fun h => False.elim (h hStrNone4),
       fun ci h => by
         change envBool.constants vNameBoolTrue = _ at h
         rw [hBT] at h; injection h with h; subst h; rfl⟩
    change SfMetaIndState (fun _ => True) Hsem _ _ envBool _ lkenvW4 M4 at h
    simpa only [hBudBool, hocEq4] using h
  have hAddMyId : lkenvW4.addConst (.defnInfo lkMyIdDefnValW) = some lkenvW5 := by
    unfold LkEnv.addConst LkEnv.contains
    change (if (lkenvW4.find? lkNmMyId).isSome then none else some lkenvW5) = some lkenvW5
    rw [lkenvW4_find_myId_none_w]; rfl
  have hMyIdFreshV : envBool.constants vNameMyId = none := envBool_myId_fresh_w
  have hMyIdAddV : Spec.VEnv.AddDecl envBool (.defn vNameMyId 1 vMyIdTy vMyIdVal) envW5 :=
    .defn hMyIdFreshV
      (.forallEDF (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl))
        (.forallEDF (.bvar .zero) (.bvar (.succ .zero))))
      (.lamDF (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl))
        (.lamDF (.bvar .zero) (.bvar .zero)))
      ⟨⟨Nat.zero_lt_one, trivial, trivial⟩, trivial, Nat.zero_lt_one, Nat.lt_succ_self 1⟩
      ⟨⟨Nat.zero_lt_one, trivial, trivial⟩, trivial, Nat.zero_lt_one, Nat.zero_lt_two⟩
  have hMyIdNotNat : ∀ s : String, s ≠ "zero" ∧ s ≠ "succ" ∧ s ≠ "rec" →
      envW5.constants (VName.mkStr2 "Nat" s) = none := fun s hs => by
    have hne : VName.mkStr2 "Nat" s ≠ vNameMyId :=
      vName_ne_of_root_w (ra := "Nat") (rb := "myId") rfl rfl (by decide)
    simp only [envW5, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne, ↓reduceIte]
    exact envBool_not_natOp_w hs
  have hMyIdTrTy : TrExprS envBool lkenvW4 [lkNmU] .empty lkMyIdTy vMyIdTy :=
    .forallE (.sort (by simp [lkLevelToVLevel, lkLookupParamIdx]))
      (.forallE (.bvar rfl) (.bvar rfl))
  have hMyIdTrVal : TrExprS envBool lkenvW4 [lkNmU] .empty lkMyIdVal vMyIdVal :=
    .lam (.sort (by simp [lkLevelToVLevel, lkLookupParamIdx])) (.lam (.bvar rfl) (.bvar rfl))
  have hLit5Top : StdLitPreludeOk VBudget.top envW5 :=
    ⟨fun _ => ⟨by
        have hne : vNameNat ≠ vNameMyId :=
          vName_ne_of_root_w (ra := "Nat") (rb := "myId") rfl rfl (by decide)
        simp [envW5, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne, hNB], trivial,
      by
        have hne : vNameNatZero ≠ vNameMyId :=
          vName_ne_of_root_w (ra := "Nat") (rb := "myId") rfl rfl (by decide)
        simp [envW5, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne, hNZB], trivial,
      by
        have hne : vNameNatSucc ≠ vNameMyId :=
          vName_ne_of_root_w (ra := "Nat") (rb := "myId") rfl rfl (by decide)
        simp [envW5, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne, hNSB], trivial⟩,
     fun h => False.elim (h (by
      have hne : vNameString ≠ vNameMyId :=
        vName_ne_of_root_w (ra := "String") (rb := "myId") rfl rfl (by decide)
      simp only [envW5, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne, ↓reduceIte]
      exact hStrNone4)),
     fun ci h => hS4.hLit.2.2 ci (by
      have hne : vNameBoolTrue ≠ vNameMyId :=
        vName_ne_of_root_w (ra := "Bool") (rb := "myId") rfl rfl (by decide)
      simpa [envW5, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne] using h)⟩
  refine ⟨_, sfMetaIndState_step_defn hS4 hAddMyId rfl ⟨trivial, trivial, trivial⟩
    (by simp [lkMyIdDefnValW, List.Nodup]) hMyIdTrTy hMyIdTrVal hMyIdFreshV respectsStdHooks_myId_w
    ⟨⟨Nat.zero_lt_one, trivial, trivial⟩, trivial, Nat.zero_lt_one, Nat.lt_succ_self 1⟩
    ⟨⟨Nat.zero_lt_one, trivial, trivial⟩, trivial, Nat.zero_lt_one, Nat.zero_lt_two⟩ rfl rfl
    hMyIdAddV rfl (fun _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ => Iff.rfl)
    (fun us _ _ => by
      change HasTypeCastB (fun _ => True) VBudget.top envBool (fun _ _ _ _ _ _ => False) 1
        (fun i => us.getD i 0) [] vMyIdVal vMyIdTy
      exact .lamDF trivial (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl) trivial)
        (.lamDF trivial (.bvar .zero) (.bvar .zero)))
    (fun us _ _ => by
      change HasTypeB (fun _ => True) VBudget.top envBool 1 (fun i => us.getD i 0) []
        vMyIdVal vMyIdTy
      exact .lamDF trivial (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl) trivial)
        (.lamDF trivial (.bvar .zero) (.bvar .zero)))
    (natOps_of_no_ops_w hMyIdNotNat) hLit5Top⟩

/-! ## 4. Witness 1 Master (`0` Hypotheses, `isForall = false`!) -/

/-- **Wave-E5 Master `0`-Hypothesis Inductive Chain Witness (`isForall = false`):**
Jointly certifies BOTH Regime A (`Sort 0..8`, `<= std3`, `0` `OmegaInaccessible`) AND Regime B
(`InBound := fun _ => True`, `0` `Sort 8` ceiling) on the full 5-declaration inductive chain
`empty → Eq.{u} → Quot → Nat → Bool → def myId.{u}`, including `CtxWfCastB`-guarded
`SfMetaIndWfMetaBundle` discharge from minimal 4-field `CrMetaBaseWf`, live `pi_spine_bound`,
live `delta` unfolding of `myId.{0}`, live `nat_lit_ty` (`trNatLit 42`), live `Bool.true` typing,
AND all 3 upstream unguarded-`Γ` obstructions + `CtxWfCastB` rejection + `Sort 7` immunity! -/
theorem nv_indPreserve_chain_eq_quot_nat_bool_myId_zero_hyp :
    -- (A) Regime A (`Sort 0..8`, `<= std3`, `0` `OmegaInaccessible`): VERBATIM `SfMetaIndState`!
    (∃ M5 : VName → List Nat → boundedHierarchy8.Val,
      SfMetaIndState InBound8 boundedHierarchy8 budW5 budW5 envW5 (fun _ _ _ _ _ _ => False)
        lkenvW5 M5 ∧
      -- Discharges 100% of `CtxWfCastB`-guarded `SfMetaIndWfMetaBundle` from `CrMetaBaseWf`!
      (∀ v, (∀ v0, CrMetaBaseWf InBound8 budW5 envW5 v0) →
        SfMetaIndWfMetaBundle InBound8 budW5 budW5 envW5 lkenvW5 v boundedHierarchy8 M5) ∧
      -- Live `0`-hyp `pi_spine_bound`, `delta` unfolding of `myId.{0}`, `nat_lit_ty`, `bool_true`!
      (∃ d : Nat, PiSpineBoundCastB InBound8 budW5 envW5 (fun _ _ _ _ _ _ => False)
        0 (fun _ => 0) d [] (.const vNameNat [])) ∧
      IsDefEqCastB InBound8 budW5 envW5 (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
        (.const vNameMyId [.zero]) (vMyIdVal.instL [.zero]) (vMyIdTy.instL [.zero]) ∧
      HasTypeCastB InBound8 budW5 envW5 (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
        (trNatLit 42) (.const vNameNat []) ∧
      HasTypeCastB InBound8 budW5 envW5 (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
        (.const vNameBoolTrue []) (.const vNameBool [])) ∧
    -- (B) Regime B (unbounded `InBound := fun _ => True`, `0` `Sort 8` ceiling!):
    (∀ Hsem : SemHierarchy (fun _ => True),
      ∃ M5B : VName → List Nat → Hsem.Val,
        SfMetaIndState (fun _ => True) Hsem VBudget.top VBudget.top envW5
          (fun _ _ _ _ _ _ => False) lkenvW5 M5B ∧
        (∀ v, (∀ v0, CrMetaBaseWf (fun _ => True) VBudget.top envW5 v0) →
          SfMetaIndWfMetaBundle (fun _ => True) VBudget.top VBudget.top envW5 lkenvW5 v
            Hsem M5B)) ∧
    -- (C) Concrete `envW5` proof of all 3 upstream unguarded-`Γ` obstructions + `CtxWf` rejection!
    (¬ (∀ {U Γ e1 e2 A B},
          envW5.IsDefEq U Γ e1 e2 A → envW5.HasType U Γ e1 B → envW5.IsDefEq U Γ e1 e2 B) ∧
     ¬ CastBTypeTo13 InBound8 budW5 envW5 (fun _ _ _ _ _ _ => False) (fun _ => 0) ∧
     ¬ PiDomTransferCastB InBound8 budW5 envW5 (fun _ _ _ _ _ _ => False) (fun _ => 0) ∧
     (¬ CtxWf13 envW5 0 [.forallE (.sort .zero) (.bvar 1)] ∧
      ¬ CtxWfCastB InBound8 budW5 envW5 (fun _ _ _ _ _ _ => False) 0 (fun _ => 0)
          [.forallE (.forallE (.sort (.max .zero .zero)) (.bvar 3)) (.sort .zero),
           .forallE (.sort .zero) (.bvar 2)] ∧
      ¬ CtxWfCastB InBound8 budW5 envW5 (fun _ _ _ _ _ _ => False) 0 (fun _ => 0)
          [.app (.bvar 3) (.sort (.max .zero .zero)),
           .forallE (.sort (.succ .zero))
             (.forallE (.app (.bvar 3) (.bvar 0)) (.sort .zero))])) := by
  obtain ⟨M5, hS5⟩ := wit_chain_regimeA_eq_quot_nat_bool_myId
  obtain ⟨hnm, hNZI, hnoEta⟩ := lkenvW5_guards_w
  obtain ⟨hNoEtaEnv, hKLink⟩ := envW5_hNoEtaEnv_and_hKLink_w
  have hDeltaMyId : IsDefEqCastB InBound8 budW5 envW5 (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      (.const vNameMyId [.zero]) (vMyIdVal.instL [.zero]) (vMyIdTy.instL [.zero]) :=
    .extra (df := vMyIdDf) (ls := [.zero]) (Or.inr rfl) rfl
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; exact trivial)
      (by simp [budW5, budAddDefn, VLevel.eval])
  have hNatIn5 : envW5.constants vNameNat ≠ none := by
    have hNB := envBool_consts_lookup_w.2.2.2.2.2.2.2.1
    have hne : vNameNat ≠ vNameMyId :=
      vName_ne_of_root_w (ra := "Nat") (rb := "myId") rfl rfl (by decide)
    simp [envW5, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne, hNB]
  have hNat42 : HasTypeCastB InBound8 budW5 envW5 (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      (trNatLit 42) (.const vNameNat []) :=
    nat_lit_ty_of_stdNat hS5.hLit.1 hNatIn5 42 (fun _ => 0)
  have hBoolT : HasTypeCastB InBound8 budW5 envW5 (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      (.const vNameBoolTrue []) (.const vNameBool []) := by
    have hBT := envBool_consts_lookup_w.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hne : vNameBoolTrue ≠ vNameMyId :=
      vName_ne_of_root_w (ra := "Bool") (rb := "myId") rfl rfl (by decide)
    have hBT5 : envW5.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩ := by
      simp [envW5, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne, hBT]
    have hOkBT : budW5.okConst vNameBoolTrue [] := by
      dsimp only [budW5, budAddDefn, budW4, addInductBudget]
      rw [ite_eq_right hne]; simp [VInductDecl.indNames, vBoolDecl]
    exact .constDF hBT5 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hOkBT
  refine ⟨⟨M5, hS5,
    fun v hCr => sfMetaIndState_to_wfMetaBundle hS5 hnm hNZI hnoEta hKLink hNoEtaEnv hCr,
    pi_spine_bound_of_dEnvModel_oc boundedHierarchy8 hS5.hCl hS5.hDModel hS5.hD1c,
    hDeltaMyId, hNat42, hBoolT⟩,
    fun Hsem => by
      obtain ⟨M5B, hS5B⟩ := wit_chain_regimeB_eq_quot_nat_bool_myId Hsem
      exact ⟨M5B, hS5B, fun v hCr =>
        sfMetaIndState_to_wfMetaBundle hS5B hnm hNZI hnoEta hKLink hNoEtaEnv hCr⟩,
    ⟨obstruct_hCast13_unguarded_false hS5.hCl,
     obstruct_castBTypeTo13_unguarded_false inBoundWf_le8 hS5.hCl,
     obstruct_piDomTransfer_unguarded_false inBoundWf_le8 hS5.hCl,
     ctxWf_rejects_illformed_ctxs hS5.hCl⟩⟩

/-! ## 5. Witness 2: Concrete `bs_kissat` Audit + Live 6-Decl Prefix Chain (`oc ≠ False`) +
All 5 Honest Obstructions (Concrete `0`-Hyp & Universal Conditional, `isForall = false`!) -/

/-- Exact first 6 `VEnv` declarations matching `sfDecodeFilePure bs_kissat`:
`False → Nat → String (1-field struct!) → UInt64 := Nat → ByteArray (1-field struct!) → Eq.{u}`. -/
@[expose] def envKissat1 : Spec.VEnv := vFalseDecl.addInduct Spec.VEnv.empty
@[expose] def envKissat2 : Spec.VEnv := vNatDecl.addInduct envKissat1
@[expose] def envKissat3 : Spec.VEnv := vStringDeclKw.addInduct envKissat2
@[expose] def vNameUInt64W : VName := VName.mkStr1 "UInt64"
@[expose] def vUInt64DfW : VDefEq :=
  ⟨0, .const vNameUInt64W [], .const vNameNat [], .sort (.succ .zero)⟩
@[expose] def envKissat4 : Spec.VEnv :=
  (envKissat3.addConstRaw vNameUInt64W ⟨0, .sort (.succ .zero)⟩).addDefEq vUInt64DfW
@[expose] def envKissat5 : Spec.VEnv := vByteArrayDeclKw.addInduct envKissat4
@[expose] def envKissat6 : Spec.VEnv := vEqDecl.addInduct envKissat5

@[expose] def budKissat1 : VBudget :=
  addInductBudget (InBound := InBound7) VBudget.empty vFalseDecl (fun _ => True)
@[expose] def budKissat2 : VBudget :=
  addInductBudget (InBound := InBound7) budKissat1 vNatDecl (fun _ => True)
@[expose] def budKissat3 : VBudget :=
  addInductBudget (InBound := InBound7) budKissat2 vStringDeclKw (fun _ => True)
@[expose] def budKissat4 : VBudget :=
  budAddDefn budKissat3 vNameUInt64W vUInt64DfW (fun _ => True)
@[expose] def budKissat5 : VBudget :=
  addInductBudget (InBound := InBound7) budKissat4 vByteArrayDeclKw (fun _ => True)
@[expose] def budKissat6 : VBudget :=
  addInductBudget (InBound := InBound7) budKissat5 vEqDecl okLe5

@[expose] def ocKissat6 : VName → Nat → Nat → Nat → Nat → Nat → Prop :=
  fun I np ni nf nrecs curIdx =>
    DeclOneCtorField (.induct vStringDeclKw) I np ni nf nrecs curIdx ∨
    DeclOneCtorField (.induct vByteArrayDeclKw) I np ni nf nrecs curIdx

private theorem nonRec1Field_synthClosed_w (nm cnm : VName) (hne : vNameNat ≠ nm) :
    (VInductDecl.mk 0 [] (.succ .zero) true false
      [{ name := nm, indices := []
       , ctors := [{ name := cnm, fields := [.const vNameNat []]
                   , fieldSorts := [.succ .zero], indices := [] }] }]).SynthClosed := by
  apply VInductDecl.synthClosed_of_bool
  simp [VInductDecl.synthClosedBool, VInductDecl.indTypeExpr, VInductDecl.ctorTypeExpr,
    VInductDecl.recTypeExpr, VInductDecl.allDefEqs, VInductDecl.iotaDefEqs,
    VInductDecl.iotaDefEqs.go, VInductDecl.mkIotaDefEq, VInductDecl.mkRecCall,
    VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.motiveTele, VInductDecl.motiveBase,
    VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.recFieldsOf,
    VInductDecl.recFieldsOf.go, VInductDecl.recUvars, VInductDecl.elimLevel, VInductDecl.isRec,
    VInductDecl.isNonRecStruct, VInductDecl.isUnitStruct, VInductDecl.kDefEq?,
    VInductDecl.structEtaDefEq?, VInductDecl.unitEqDefEq?, VInductDecl.projRedDefEqs,
    mkStructProjs, mkStructProj, VInductDecl.hasIndOcc, VInductDecl.indNames, VInductDecl.shiftRec,
    VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams, VInductDecl.ihBase,
    VExpr.hasConst, VExpr.wfBool, VExpr.levelWFBool, VExpr.closedNBool, VLevel.wfBool,
    VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL, VExpr.instList,
    VLevel.params, VLevel.inst, hne]

private theorem wit_bs_kissat_prefix3_w :
    vFalseDecl.WF Spec.VEnv.empty ∧ vNatDecl.WF envKissat1 ∧ vStringDeclKw.WF envKissat2 ∧
    WFStd3CastB7 budKissat1 budKissat1 envKissat1 (fun _ _ _ _ _ _ => False) ∧
    WFStd3CastB7 budKissat2 budKissat2 envKissat2 (fun _ _ _ _ _ _ => False) ∧
    WFStd3CastB7 budKissat3 budKissat3 envKissat3
      (fun I np ni nf nrecs curIdx =>
        DeclOneCtorField (.induct vStringDeclKw) I np ni nf nrecs curIdx) ∧
    envKissat2.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ ∧
    budKissat2.okConst vNameNat [] ∧
    envKissat3.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ ∧
    budKissat3.okConst vNameNat [] := by
  have hFalseWf : vFalseDecl.WF Spec.VEnv.empty :=
    { nonempty := vFalseDecl_wf.nonempty
    , level_wf := vFalseDecl_wf.level_wf
    , names_nodup := vFalseDecl_wf.names_nodup
    , names_fresh := fun _ _ => rfl
    , params_wf := .nil
    , indices_wf := fun it hit => (by simp [vFalseDecl] at hit; subst hit; exact .nil)
    , ctors_wf := fun it hit c hc => (by simp [vFalseDecl] at hit; subst hit; cases hc)
    , largeElim_iff := vFalseDecl_wf.largeElim_iff
    , isK_iff := vFalseDecl_wf.isK_iff
    , synth_closed := vFalseDecl_wf.synth_closed }
  have hFalseWFB : InductWFB InBound7 VBudget.empty Spec.VEnv.empty vFalseDecl (fun _ => True) :=
    vFalseDecl_inductWFB_gen_w inBoundWf_le7 hFalseWf
  have hWF1 : WFStd3CastB7 budKissat1 budKissat1 envKissat1 (fun _ _ _ _ _ _ => False) := by
    have hoc : (fun I np ni nf nrecs curIdx =>
        False ∨ DeclOneCtorField (.induct vFalseDecl) I np ni nf nrecs curIdx) =
        (fun _ _ _ _ _ _ => False) := by
      funext I np ni nf nrecs curIdx
      exact propext ⟨fun h => h.elim id (fun ⟨_, _, hts, hcs, _⟩ => by
        simp [vFalseDecl] at hts; subst hts; simp at hcs), Or.inl⟩
    exact hoc ▸ .decl (.empty rfl (fun _ _ h => h)) (.induct hFalseWFB respectsStdHooks_false_w)
  have hNatWf1 : vNatDecl.WF envKissat1 :=
    { nonempty := vNatDecl_wf.nonempty
    , level_wf := vNatDecl_wf.level_wf
    , names_nodup := vNatDecl_wf.names_nodup
    , names_fresh := fun nm hnm => by
        rw [envKissat1, addInduct_lookup_old (by
          intro hm; simp only [VInductDecl.allDeclaredNames, vFalseDecl, List.map_cons,
            List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
            List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
          simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
            List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
          rcases hm with rfl | rfl <;> rcases hnm with h | h | h | h <;>
          exact vName_ne_of_root_w (ra := "False") (rb := "Nat") rfl rfl (by decide) h)]; rfl
    , params_wf := .nil
    , indices_wf := fun it hit => (by simp [vNatDecl] at hit; subst hit; exact .nil)
    , ctors_wf := fun it hit c hc => (by
        simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact ⟨.nil, fun _ h => False.elim (List.not_mem_nil h), .nil⟩
        · refine ⟨.cons trivial (Or.inl fun _ => Nat.le_refl _) ?_ ?_ .nil,
            fun _ h => False.elim (List.not_mem_nil h), .nil⟩
          · have hNatT : (vNatDecl.addIndTypes envKissat1).constants vNameNat =
                some ⟨0, .sort (.succ .zero)⟩ := by
              simp [VInductDecl.addIndTypes, List.foldl_cons, List.foldl_nil,
                Spec.VEnv.addConstRaw, VInductDecl.indTypeExpr, VExpr.foralls, vNatDecl]
            exact .constDF hNatT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
          · right; simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
              VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
              VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.getAppFn,
              VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, vNatDecl])
    , largeElim_iff := vNatDecl_wf.largeElim_iff
    , isK_iff := vNatDecl_wf.isK_iff
    , synth_closed := vNatDecl_wf.synth_closed }
  have hNatWFB2 : InductWFB InBound7 budKissat1 envKissat1 vNatDecl (fun _ => True) :=
    vNatDecl_inductWFB_gen_w inBoundWf_le7 hNatWf1
  have hWF2 : WFStd3CastB7 budKissat2 budKissat2 envKissat2 (fun _ _ _ _ _ _ => False) := by
    have hoc : (fun I np ni nf nrecs curIdx =>
        False ∨ DeclOneCtorField (.induct vNatDecl) I np ni nf nrecs curIdx) =
        (fun _ _ _ _ _ _ => False) := by
      funext I np ni nf nrecs curIdx
      exact propext ⟨fun h => h.elim id (fun ⟨_, _, hts, hcs, _⟩ => by
        simp [vNatDecl] at hts; subst hts; simp at hcs), Or.inl⟩
    exact hoc ▸ .decl hWF1 (.induct hNatWFB2 respectsStdHooks_nat_w)
  have hNatIn2 : envKissat2.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ :=
    (addInduct_const_lookup hNatWf1).1 0 (by decide)
  have hOkNat2 : budKissat2.okConst vNameNat [] := by
    dsimp only [budKissat2, addInductBudget]; simp [VInductDecl.indNames, vNatDecl]
  have hStrWf : vStringDeclKw.WF envKissat2 :=
    { nonempty := by simp [vStringDeclKw]
    , level_wf := trivial
    , names_nodup := (by
        simp only [VInductDecl.allDeclaredNames, vStringDeclKw, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
          List.nodup_nil, and_true]
        exact ⟨⟨VName.mkStr1_ne_mkStr2 "String" "String" "mk",
            VName.mkStr1_ne_mkStr2 "String" "String" "rec"⟩,
          VName.mkStr2_ne_of_snd_ne (by decide)⟩)
    , names_fresh := fun nm hnm => (by
        have hrt : vNameRoot nm = some "String".toUTF8.toList := by
          simp only [VInductDecl.allDeclaredNames, vStringDeclKw, List.map_cons, List.map_nil,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
            List.mem_cons, List.not_mem_nil, or_false] at hnm
          rcases hnm with rfl | rfl | rfl <;> rfl
        rw [envKissat2, addInduct_lookup_old (by
          intro hm; simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
            List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl <;>
          exact vName_ne_of_root_w (ra := "String") (rb := "Nat") hrt rfl (by decide) rfl)]
        rw [envKissat1, addInduct_lookup_old (by
          intro hm; simp only [VInductDecl.allDeclaredNames, vFalseDecl, List.map_cons,
            List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
            List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;>
          exact vName_ne_of_root_w (ra := "String") (rb := "False") hrt rfl (by decide) rfl)]; rfl)
    , params_wf := .nil
    , indices_wf := fun it hit => (by simp [vStringDeclKw] at hit; subst hit; exact .nil)
    , ctors_wf := fun it hit c hc => (by
        simp only [vStringDeclKw, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        have hNS : vNameNat ≠ vNameString :=
          vName_ne_of_root_w (ra := "Nat") (rb := "String") rfl rfl (by decide)
        refine ⟨.cons trivial (Or.inl fun _ => Nat.le_refl _) ?_ ?_ .nil,
          fun _ h => False.elim (List.not_mem_nil h), .nil⟩
        · have hNIn : (vStringDeclKw.addIndTypes envKissat2).constants vNameNat =
              some ⟨0, .sort (.succ .zero)⟩ := by
            simp only [VInductDecl.addIndTypes, vStringDeclKw, List.foldl_cons, List.foldl_nil,
              Spec.VEnv.addConstRaw, hNS, ↓reduceIte]; exact hNatIn2
          exact .constDF hNIn rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
        · left; unfold VInductDecl.hasIndOcc VInductDecl.indNames vStringDeclKw
          unfold vNameNat vNameString
          simp [VExpr.hasConst, VName.mkStr1_ne_of_ne (by decide : "Nat" ≠ "String")])
    , largeElim_iff := ⟨fun _ => Or.inl (fun _ => Nat.zero_lt_succ 0), fun _ => rfl⟩
    , isK_iff := ⟨fun h => (by cases h), fun ⟨hz, _⟩ =>
        absurd (hz (fun _ => 0)) (by simp [vStringDeclKw, VLevel.eval])⟩
    , synth_closed := nonRec1Field_synthClosed_w vNameString (VName.mkStr2 "String" "mk")
        (vName_ne_of_root_w (ra := "Nat") (rb := "String") rfl rfl (by decide)) }
  have hStrWFB : InductWFB InBound7 budKissat2 envKissat2 vStringDeclKw (fun _ => True) := by
    refine ⟨hStrWf, fun us hl _ => ?_⟩
    have hnil := List.eq_nil_of_length_eq_zero hl; subst hnil
    refine ⟨by simp [vStringDeclKw, VLevel.eval, InBound7], .nil,
      fun it hit => by simp [vStringDeclKw] at hit; subst hit; exact .nil, fun it hit c hc => ?_⟩
    simp only [vStringDeclKw, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
    have hNS : vNameNat ≠ vNameString :=
      vName_ne_of_root_w (ra := "Nat") (rb := "String") rfl rfl (by decide)
    refine ⟨.cons trivial (Or.inl fun _ => Nat.le_refl _)
      (by simp [VLevel.eval, InBound7]) ?_ ?_ .nil, .nil⟩
    · have hNIn : (vStringDeclKw.addIndTypes envKissat2).constants vNameNat =
          some ⟨0, .sort (.succ .zero)⟩ := by
        simp only [VInductDecl.addIndTypes, vStringDeclKw, List.foldl_cons, List.foldl_nil,
          Spec.VEnv.addConstRaw, hNS, ↓reduceIte]
        exact hNatIn2
      have hOkN :
          (addIndTypesBudget budKissat2 vStringDeclKw (fun _ => True)).okConst vNameNat [] := by
        dsimp only [addIndTypesBudget, VInductDecl.indNames, vStringDeclKw]
        simp only [List.map_cons, List.map_nil, List.contains_cons, List.contains_nil,
          Bool.or_false, beq_eq_false_iff_ne.mpr hNS, Bool.false_eq_true, ↓reduceIte]
        exact hOkNat2
      exact .constDF hNIn rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hOkN
    · left; unfold VInductDecl.hasIndOcc VInductDecl.indNames vStringDeclKw
      unfold vNameNat vNameString
      simp [VExpr.hasConst, VName.mkStr1_ne_of_ne (by decide : "Nat" ≠ "String")]
  have hStrHooks : RespectsStdHooks (.induct vStringDeclKw) :=
    respectsStdHooks_of_root_w (r := "String") (fun nm hnm => by
      simp only [declDeclaredNames, VInductDecl.allDeclaredNames, vStringDeclKw, List.map_cons,
        List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl <;> rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hWF3 : WFStd3CastB7 budKissat3 budKissat3 envKissat3
      (fun I np ni nf nrecs curIdx =>
        DeclOneCtorField (.induct vStringDeclKw) I np ni nf nrecs curIdx) := by
    have hoc : (fun I np ni nf nrecs curIdx =>
        False ∨ DeclOneCtorField (.induct vStringDeclKw) I np ni nf nrecs curIdx) =
        (fun I np ni nf nrecs curIdx =>
          DeclOneCtorField (.induct vStringDeclKw) I np ni nf nrecs curIdx) := by
      funext I np ni nf nrecs curIdx; simp
    exact hoc ▸ .decl hWF2 (.induct hStrWFB hStrHooks)
  have hNatIn3 : envKissat3.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ :=
    (VInductDecl.le_addInduct hStrWf).1 _ _ hNatIn2
  have hOkNat3 : budKissat3.okConst vNameNat [] := by
    have hnm : vNameNat ∉ vStringDeclKw.allDeclaredNames := fun hm => by
      have h := hStrWf.names_fresh vNameNat hm; rw [hNatIn2] at h; cases h
    have c1 : vStringDeclKw.indNames.contains vNameNat = false := by
      cases h : vStringDeclKw.indNames.contains vNameNat; · rfl
      · exact False.elim (hnm (List.mem_append_left _
          (List.mem_append_left _ (List.elem_iff.mp h))))
    have c2 : (vStringDeclKw.types.flatMap fun it => it.ctors.map VInductCtor.name).contains
        vNameNat = false := by
      cases h : (vStringDeclKw.types.flatMap fun it => it.ctors.map VInductCtor.name).contains
          vNameNat
      · rfl
      · exact False.elim (hnm (List.mem_append_left _
          (List.mem_append_right _ (List.elem_iff.mp h))))
    have c3 : (vStringDeclKw.types.map fun it => it.name.mkRec).contains vNameNat = false := by
      cases h : (vStringDeclKw.types.map fun it => it.name.mkRec).contains vNameNat; · rfl
      · exact False.elim (hnm (List.mem_append_right _ (List.elem_iff.mp h)))
    dsimp only [budKissat3, addInductBudget]; rw [c1, c2, c3]; exact hOkNat2
  exact ⟨hFalseWf, hNatWf1, hStrWf, hWF1, hWF2, hWF3, hNatIn2, hOkNat2, hNatIn3, hOkNat3⟩

private theorem wit_bs_kissat_prefix6_w :
    WFStd3CastB7 budKissat6 budKissat6 envKissat6 ocKissat6 ∧
    (∃ M6 : VName → List Nat → boundedHierarchy8.Val,
      DEnvModel boundedHierarchy8 budKissat6 envKissat6 M6 ∧
      DOneCtorProjSem boundedHierarchy8 M6 ocKissat6) ∧
    envKissat6.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
    envKissat6.constants vNameString ≠ none ∧
    envKissat6.constants vNameChar = none := by
  obtain ⟨hFalseWf, hNatWf1, hStrWf, hWF1, hWF2, hWF3, hNatIn2, hOkNat2, hNatIn3, hOkNat3⟩ :=
    wit_bs_kissat_prefix3_w
  have hU64Fresh : envKissat3.constants vNameUInt64W = none := by
    have hno : ∀ (decl : VInductDecl) (r : String), r ≠ "UInt64" →
        (∀ nm ∈ decl.allDeclaredNames, vNameRoot nm = some r.toUTF8.toList) →
        vNameUInt64W ∉ decl.allDeclaredNames := fun decl r hnr hrt hm =>
      vName_ne_of_root_w (ra := "UInt64") (rb := r) rfl (hrt _ hm) hnr.symm rfl
    rw [envKissat3, addInduct_lookup_old (hno vStringDeclKw "String" (by decide) (fun nm hm => by
      simp only [VInductDecl.allDeclaredNames, vStringDeclKw, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> rfl))]
    rw [envKissat2, addInduct_lookup_old (hno vNatDecl "Nat" (by decide) (fun nm hm => by
      simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> rfl))]
    rw [envKissat1, addInduct_lookup_old (hno vFalseDecl "False" (by decide) (fun nm hm => by
      simp only [VInductDecl.allDeclaredNames, vFalseDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> rfl))]; rfl
  have hU64Hooks :
      RespectsStdHooks (.defn vNameUInt64W 0 (.sort (.succ .zero)) (.const vNameNat [])) :=
    respectsStdHooks_of_root_w (r := "UInt64")
      (fun nm hm => by simp [declDeclaredNames] at hm; subst hm; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hWF4 : WFStd3CastB7 budKissat4 budKissat4 envKissat4
      (fun I np ni nf nrecs curIdx =>
        DeclOneCtorField (.induct vStringDeclKw) I np ni nf nrecs curIdx) := by
    have hstep : AddDeclCastB7 budKissat3 budKissat3 envKissat3
        (fun I np ni nf nrecs curIdx =>
          DeclOneCtorField (.induct vStringDeclKw) I np ni nf nrecs curIdx)
        (.defn vNameUInt64W 0 (.sort (.succ .zero)) (.const vNameNat []))
        budKissat4 budKissat4 envKissat4 :=
      .defn hU64Fresh hU64Hooks ⟨trivial, trivial⟩
        ⟨fun _ h => False.elim (List.not_mem_nil h), trivial⟩ rfl
        (by simp [VExpr.hasConst, hNatIn3]) rfl (fun _ _ h => h)
        (fun c us hc hok => by
          dsimp only [budKissat4, budAddDefn] at hok; rw [ite_eq_right hc] at hok; exact hok)
        (fun df us hd hok => by
          change df ≠ vUInt64DfW at hd
          dsimp only [budKissat4, budAddDefn] at hok; rw [ite_eq_right hd] at hok; exact hok)
        (fun df us hd hok => by
          change df ≠ vUInt64DfW at hd
          dsimp only [budKissat4, budAddDefn] at hok; rw [ite_eq_right hd] at hok; exact hok)
        (fun _ _ _ => .constDF hNatIn3 rfl rfl (fun _ h => nomatch h)
          (fun _ h => nomatch h) .nil hOkNat3)
        (fun _ _ _ => .constDF hNatIn3 rfl rfl (fun _ h => nomatch h)
          (fun _ h => nomatch h) .nil hOkNat3)
    have hoc : (fun I np ni nf nrecs curIdx =>
        DeclOneCtorField (.induct vStringDeclKw) I np ni nf nrecs curIdx ∨
          DeclOneCtorField (.defn vNameUInt64W 0 (.sort (.succ .zero)) (.const vNameNat []))
            I np ni nf nrecs curIdx) =
        (fun I np ni nf nrecs curIdx =>
          DeclOneCtorField (.induct vStringDeclKw) I np ni nf nrecs curIdx) := by
      funext I np ni nf nrecs curIdx; simp [DeclOneCtorField]
    exact hoc ▸ .decl hWF3 hstep
  have hNatIn4 : envKissat4.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ := by
    have hne : vNameNat ≠ vNameUInt64W :=
      vName_ne_of_root_w (ra := "Nat") (rb := "UInt64") rfl rfl (by decide)
    simp only [envKissat4, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne, ↓reduceIte]
    exact hNatIn3
  have hOkNat4 : budKissat4.okConst vNameNat [] := by
    dsimp only [budKissat4, budAddDefn]
    rw [ite_eq_right (vName_ne_of_root_w (ra := "Nat") (rb := "UInt64") rfl rfl (by decide))]
    exact hOkNat3
  have hBAWf : vByteArrayDeclKw.WF envKissat4 :=
    { nonempty := by simp [vByteArrayDeclKw]
    , level_wf := trivial
    , names_nodup := (by
        simp only [VInductDecl.allDeclaredNames, vByteArrayDeclKw, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
          List.nodup_nil, and_true]
        exact ⟨⟨VName.mkStr1_ne_mkStr2 "ByteArray" "ByteArray" "mk",
            VName.mkStr1_ne_mkStr2 "ByteArray" "ByteArray" "rec"⟩,
          VName.mkStr2_ne_of_snd_ne (by decide)⟩)
    , names_fresh := fun nm hnm => (by
        have hrt : vNameRoot nm = some "ByteArray".toUTF8.toList := by
          simp only [VInductDecl.allDeclaredNames, vByteArrayDeclKw, List.map_cons, List.map_nil,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
            List.mem_cons, List.not_mem_nil, or_false] at hnm
          rcases hnm with rfl | rfl | rfl <;> rfl
        have hne4 : nm ≠ vNameUInt64W :=
          vName_ne_of_root_w (ra := "ByteArray") (rb := "UInt64") hrt rfl (by decide)
        simp only [envKissat4, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne4, ↓reduceIte]
        rw [envKissat3, addInduct_lookup_old (by
          intro hm; simp only [VInductDecl.allDeclaredNames, vStringDeclKw, List.map_cons,
            List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
            List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl <;>
          exact vName_ne_of_root_w (ra := "ByteArray") (rb := "String") hrt rfl (by decide) rfl)]
        rw [envKissat2, addInduct_lookup_old (by
          intro hm; simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
            List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl <;>
          exact vName_ne_of_root_w (ra := "ByteArray") (rb := "Nat") hrt rfl (by decide) rfl)]
        rw [envKissat1, addInduct_lookup_old (by
          intro hm; simp only [VInductDecl.allDeclaredNames, vFalseDecl, List.map_cons,
            List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
            List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;>
          exact vName_ne_of_root_w (ra := "ByteArray") (rb := "False") hrt rfl (by decide) rfl)]
        rfl)
    , params_wf := .nil
    , indices_wf := fun it hit => (by simp [vByteArrayDeclKw] at hit; subst hit; exact .nil)
    , ctors_wf := fun it hit c hc => (by
        simp only [vByteArrayDeclKw, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        have hNB : vNameNat ≠ VName.mkStr1 "ByteArray" :=
          vName_ne_of_root_w (ra := "Nat") (rb := "ByteArray") rfl rfl (by decide)
        refine ⟨.cons trivial (Or.inl fun _ => Nat.le_refl _) ?_ ?_ .nil,
          fun _ h => False.elim (List.not_mem_nil h), .nil⟩
        · have hNIn : (vByteArrayDeclKw.addIndTypes envKissat4).constants vNameNat =
              some ⟨0, .sort (.succ .zero)⟩ := by
            simp only [VInductDecl.addIndTypes, vByteArrayDeclKw, List.foldl_cons, List.foldl_nil,
              Spec.VEnv.addConstRaw, hNB, ↓reduceIte]; exact hNatIn4
          exact .constDF hNIn rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
        · left; unfold VInductDecl.hasIndOcc VInductDecl.indNames vByteArrayDeclKw
          unfold vNameNat
          simp [VExpr.hasConst, VName.mkStr1_ne_of_ne (by decide : "Nat" ≠ "ByteArray")])
    , largeElim_iff := ⟨fun _ => Or.inl (fun _ => Nat.zero_lt_succ 0), fun _ => rfl⟩
    , isK_iff := ⟨fun h => (by cases h), fun ⟨hz, _⟩ =>
        absurd (hz (fun _ => 0)) (by simp [vByteArrayDeclKw, VLevel.eval])⟩
    , synth_closed := nonRec1Field_synthClosed_w (VName.mkStr1 "ByteArray")
        (VName.mkStr2 "ByteArray" "mk")
        (vName_ne_of_root_w (ra := "Nat") (rb := "ByteArray") rfl rfl (by decide)) }
  have hBAWFB : InductWFB InBound7 budKissat4 envKissat4 vByteArrayDeclKw (fun _ => True) := by
    refine ⟨hBAWf, fun us hl _ => ?_⟩
    have hnil := List.eq_nil_of_length_eq_zero hl; subst hnil
    refine ⟨by simp [vByteArrayDeclKw, VLevel.eval, InBound7], .nil,
      fun it hit => by simp [vByteArrayDeclKw] at hit; subst hit; exact .nil, fun it hit c hc => ?_⟩
    simp only [vByteArrayDeclKw, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
    have hNB : vNameNat ≠ VName.mkStr1 "ByteArray" :=
      vName_ne_of_root_w (ra := "Nat") (rb := "ByteArray") rfl rfl (by decide)
    refine ⟨.cons trivial (Or.inl fun _ => Nat.le_refl _)
      (by simp [VLevel.eval, InBound7]) ?_ ?_ .nil, .nil⟩
    · have hNIn : (vByteArrayDeclKw.addIndTypes envKissat4).constants vNameNat =
          some ⟨0, .sort (.succ .zero)⟩ := by
        simp only [VInductDecl.addIndTypes, vByteArrayDeclKw, List.foldl_cons, List.foldl_nil,
          Spec.VEnv.addConstRaw, hNB, ↓reduceIte]; exact hNatIn4
      have hOkN : (addIndTypesBudget budKissat4 vByteArrayDeclKw (fun _ => True)).okConst
          vNameNat [] := by
        dsimp only [addIndTypesBudget, VInductDecl.indNames, vByteArrayDeclKw]
        simp only [List.map_cons, List.map_nil, List.contains_cons, List.contains_nil,
          Bool.or_false, beq_eq_false_iff_ne.mpr hNB, Bool.false_eq_true, ↓reduceIte]
        exact hOkNat4
      exact .constDF hNIn rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hOkN
    · left; unfold VInductDecl.hasIndOcc VInductDecl.indNames vByteArrayDeclKw
      unfold vNameNat
      simp [VExpr.hasConst, VName.mkStr1_ne_of_ne (by decide : "Nat" ≠ "ByteArray")]
  have hBAHooks : RespectsStdHooks (.induct vByteArrayDeclKw) :=
    respectsStdHooks_of_root_w (r := "ByteArray") (fun nm hnm => by
      simp only [declDeclaredNames, VInductDecl.allDeclaredNames, vByteArrayDeclKw, List.map_cons,
        List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl <;> rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hWF5 : WFStd3CastB7 budKissat5 budKissat5 envKissat5 ocKissat6 :=
    .decl hWF4 (.induct hBAWFB hBAHooks)
  have hLeEmpty5 : Spec.VEnv.empty.LE envKissat5 :=
    ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
  have hEqWf5 : vEqDecl.WF envKissat5 :=
    { nonempty := vEqDecl_wf.nonempty
    , level_wf := vEqDecl_wf.level_wf
    , names_nodup := vEqDecl_wf.names_nodup
    , names_fresh := fun nm hnm => by
        have hrt : vNameRoot nm = some "Eq".toUTF8.toList := by
          simp only [VInductDecl.allDeclaredNames, vEqDecl, List.map_cons, List.map_nil,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
            List.mem_cons, List.not_mem_nil, or_false] at hnm
          rcases hnm with rfl | rfl | rfl <;> rfl
        rw [envKissat5, addInduct_lookup_old (by
          intro hm; simp only [VInductDecl.allDeclaredNames, vByteArrayDeclKw, List.map_cons,
            List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
            List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl <;>
          exact vName_ne_of_root_w (ra := "Eq") (rb := "ByteArray") hrt rfl (by decide) rfl)]
        have hne4 : nm ≠ vNameUInt64W :=
          vName_ne_of_root_w (ra := "Eq") (rb := "UInt64") hrt rfl (by decide)
        simp only [envKissat4, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne4, ↓reduceIte]
        rw [envKissat3, addInduct_lookup_old (by
          intro hm; simp only [VInductDecl.allDeclaredNames, vStringDeclKw, List.map_cons,
            List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
            List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl <;>
          exact vName_ne_of_root_w (ra := "Eq") (rb := "String") hrt rfl (by decide) rfl)]
        rw [envKissat2, addInduct_lookup_old (by
          intro hm; simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
            List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl <;>
          exact vName_ne_of_root_w (ra := "Eq") (rb := "Nat") hrt rfl (by decide) rfl)]
        rw [envKissat1, addInduct_lookup_old (by
          intro hm; simp only [VInductDecl.allDeclaredNames, vFalseDecl, List.map_cons,
            List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
            List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;>
          exact vName_ne_of_root_w (ra := "Eq") (rb := "False") hrt rfl (by decide) rfl)]; rfl
    , params_wf := vEqDecl_wf.params_wf.mono_env hLeEmpty5
    , indices_wf := fun it hit => (vEqDecl_wf.indices_wf it hit).mono_env hLeEmpty5
    , ctors_wf := fun it hit c hc => (by
        simp only [vEqDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        exact ⟨.nil, fun idx hidx => (by simp at hidx; subst hidx; rfl),
          .cons (.bvar .zero) .nil⟩)
    , largeElim_iff := vEqDecl_wf.largeElim_iff
    , isK_iff := vEqDecl_wf.isK_iff
    , synth_closed := vEqDecl_wf.synth_closed }
  have hEqWFB6 : InductWFB InBound7 budKissat5 envKissat5 vEqDecl okLe5 :=
    vEqDecl_inductWFB_gen_w inBoundWf_le7 hEqWf5 (fun u hu => by
      have := hu u List.mem_cons_self; show u + 1 ≤ 7; omega)
  have hWF6 : WFStd3CastB7 budKissat6 budKissat6 envKissat6 ocKissat6 := by
    have hoc : (fun I np ni nf nrecs curIdx =>
        ocKissat6 I np ni nf nrecs curIdx ∨
          DeclOneCtorField (.induct vEqDecl) I np ni nf nrecs curIdx) = ocKissat6 := by
      funext I np ni nf nrecs curIdx
      exact propext ⟨fun h => h.elim id (fun ⟨it, c, hts, hcs, _, _, _, _, _, hlt, _, _⟩ => by
        simp only [vEqDecl, List.cons.injEq, and_true] at hts; subst hts
        simp only [List.cons.injEq, and_true] at hcs; subst hcs; simp at hlt), Or.inl⟩
    exact hoc ▸ .decl hWF5 (.induct hEqWFB6 respectsStdHooks_eq_w)
  -- Build the live `DEnvModel boundedHierarchy8` + `DOneCtorProjSem` across all 6 decls!
  obtain ⟨MK1, hDK1, _⟩ := dEnvModel_addFalse_dp boundedHierarchy8 envUsesOnlyDeclared_empty
    (dEnvModel_empty boundedHierarchy8 VBudget.empty) hFalseWf
  obtain ⟨MK2, hDK2_8, _⟩ := dEnvModel_addNat boundedHierarchy8 hWF1.usesOnlyDeclared hDK1
    (hNatWf1.names_fresh vNameNat (by simp [VInductDecl.allDeclaredNames, vNatDecl]))
    (hNatWf1.names_fresh vNameNatZero (by simp [VInductDecl.allDeclaredNames, vNatDecl]))
    (hNatWf1.names_fresh vNameNatSucc (by simp [VInductDecl.allDeclaredNames, vNatDecl]))
    (hNatWf1.names_fresh vNameNat.mkRec (by simp [VInductDecl.allDeclaredNames, vNatDecl]))
    (okInd := fun _ => True)
  have hDK2 : DEnvModel boundedHierarchy8 budKissat2 envKissat2 MK2 :=
    dEnvModel_mono_bud boundedHierarchy8
      (fun c us h => (addInductBudget_le_mono_w (fun _ => inBound7_to_inBound8)
        ⟨fun _ _ x => x, fun _ _ x => x⟩ vNatDecl (fun _ => True)).1 c us h)
      (fun df us h => (addInductBudget_le_mono_w (fun _ => inBound7_to_inBound8)
        ⟨fun _ _ x => x, fun _ _ x => x⟩ vNatDecl (fun _ => True)).2 df us h) hDK2_8
  obtain ⟨MK3, hDK3, h1cK3', _⟩ := dEnvModel_addStringKw_dp boundedHierarchy8
    (oc := fun _ _ _ _ _ _ => False) (okInd := fun _ => True) (InBoundInd := InBound7)
    hWF2.usesOnlyDeclared hDK2 (fun h => False.elim h) (fun h => False.elim h) hNatIn2 hOkNat2
    (hStrWf.names_fresh vNameString (by simp [VInductDecl.allDeclaredNames, vStringDeclKw]))
    (hStrWf.names_fresh (VName.mkStr2 "String" "mk")
      (by simp [VInductDecl.allDeclaredNames, vStringDeclKw]))
    (hStrWf.names_fresh vNameString.mkRec (by simp [VInductDecl.allDeclaredNames, vStringDeclKw]))
  have h1cK3 : DOneCtorProjSem boundedHierarchy8 MK3
      (fun I np ni nf nrecs curIdx =>
        DeclOneCtorField (.induct vStringDeclKw) I np ni nf nrecs curIdx) :=
    fun hoc => h1cK3' (Or.inr hoc)
  let MK4 : VName → List Nat → boundedHierarchy8.Val :=
    fun c us => if c = vNameUInt64W then dEval boundedHierarchy8 MK3 (fun i => us.getD i 0) []
      (.const vNameNat []) else MK3 c us
  have hDK4 : DEnvModel boundedHierarchy8 budKissat4 envKissat4 MK4 :=
    dEnvModel_addDefn_oc boundedHierarchy8 hWF3.closed hWF3.usesOnlyDeclared hDK3 h1cK3 hU64Fresh
      rfl (by simp [VExpr.hasConst, hNatIn3])
      (fun c us hc hok => by
        dsimp only [budKissat4, budAddDefn] at hok; rw [ite_eq_right hc] at hok; exact hok)
      (fun df us hd hok => by
        change df ≠ vUInt64DfW at hd
        dsimp only [budKissat4, budAddDefn] at hok; rw [ite_eq_right hd] at hok; exact hok)
      (fun _ _ _ => .constDF hNatIn3 rfl rfl (fun _ h => nomatch h)
        (fun _ h => nomatch h) .nil hOkNat3)
  have hStrIn3 : envKissat3.constants vNameString ≠ none ∧
      envKissat3.constants vNameString.mkRec ≠ none :=
    ⟨by rw [show envKissat3.constants vNameString = _ from
          (addInduct_const_lookup hStrWf).1 0 (by decide)]; simp,
     by rw [show envKissat3.constants vNameString.mkRec = _ from
          (addInduct_const_lookup hStrWf).2.2 0 (by decide)]; simp⟩
  have h1cK4 : DOneCtorProjSem boundedHierarchy8 MK4
      (fun I np ni nf nrecs curIdx =>
        DeclOneCtorField (.induct vStringDeclKw) I np ni nf nrecs curIdx) := by
    refine dOneCtorProjSem_mono_M boundedHierarchy8 h1cK3 (fun {I1 _ _ _ _ _} hoc => ?_)
    obtain ⟨it0, _, hts0, _, rfl, _⟩ := hoc
    simp only [vStringDeclKw, List.cons.injEq, and_true] at hts0; subst hts0
    have h1 : vNameString ≠ vNameUInt64W :=
      vName_ne_of_root_w (ra := "String") (rb := "UInt64") rfl rfl (by decide)
    have h2 : vNameString.mkRec ≠ vNameUInt64W :=
      vName_ne_of_root_w (ra := "String") (rb := "UInt64") rfl rfl (by decide)
    exact ⟨fun _ => by simp only [MK4, h1, ↓reduceIte], fun _ => by simp only [MK4, h2, ↓reduceIte]⟩
  obtain ⟨MK5, hDK5, h1cK5, _⟩ := dEnvModel_addByteArrayKw_dp boundedHierarchy8
    (okInd := fun _ => True) (InBoundInd := InBound7)
    hWF4.usesOnlyDeclared hDK4 h1cK4
    (fun {I1 _ _ _ _ _} hoc => by
      obtain ⟨it0, _, hts0, _, rfl, _⟩ := hoc
      simp only [vStringDeclKw, List.cons.injEq, and_true] at hts0; subst hts0
      have h1 : vNameString ≠ vNameUInt64W :=
        vName_ne_of_root_w (ra := "String") (rb := "UInt64") rfl rfl (by decide)
      have h2 : vNameString.mkRec ≠ vNameUInt64W :=
        vName_ne_of_root_w (ra := "String") (rb := "UInt64") rfl rfl (by decide)
      exact ⟨by
          simp only [envKissat4, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, h1, ↓reduceIte]
          exact hStrIn3.1,
        by
          simp only [envKissat4, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, h2, ↓reduceIte]
          exact hStrIn3.2⟩)
    hNatIn4 hOkNat4
    (hBAWf.names_fresh (VName.mkStr1 "ByteArray")
      (by simp [VInductDecl.allDeclaredNames, vByteArrayDeclKw]))
    (hBAWf.names_fresh (VName.mkStr2 "ByteArray" "mk")
      (by simp [VInductDecl.allDeclaredNames, vByteArrayDeclKw]))
    (hBAWf.names_fresh (VName.mkStr1 "ByteArray").mkRec
      (by simp [VInductDecl.allDeclaredNames, vByteArrayDeclKw]))
  obtain ⟨MK6, hDK6, hAg6⟩ := dEnvModel_addEq_dp boundedHierarchy8 (fun _ => inBound7_to_inBound8)
    hWF5.closed hWF5.usesOnlyDeclared hDK5 hEqWFB6
  have h1cK6 : DOneCtorProjSem boundedHierarchy8 MK6 ocKissat6 := by
    refine dOneCtorProjSem_mono_M boundedHierarchy8 h1cK5 (fun {I1 _ _ _ _ _} hoc => ?_)
    have hne : ∀ r, r ≠ "Eq" → vNameRoot I1 = some r.toUTF8.toList →
        vNameRoot I1.mkRec = some r.toUTF8.toList →
        I1 ∉ vEqDecl.allDeclaredNames ∧ I1.mkRec ∉ vEqDecl.allDeclaredNames := fun r hr hrt hrt2 =>
      ⟨fun hm => by
        simp only [VInductDecl.allDeclaredNames, vEqDecl, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;> exact vName_ne_of_root_w hrt rfl hr rfl,
       fun hm => by
        simp only [VInductDecl.allDeclaredNames, vEqDecl, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h <;> exact vName_ne_of_root_w hrt2 rfl hr h⟩
    rcases hoc with hocS | hocB
    · obtain ⟨it0, _, hts0, _, rfl, _⟩ := hocS
      simp only [vStringDeclKw, List.cons.injEq, and_true] at hts0; subst hts0
      obtain ⟨h1, h2⟩ := hne "String" (by decide) rfl rfl
      exact ⟨fun _ => hAg6 _ _ h1, fun _ => hAg6 _ _ h2⟩
    · obtain ⟨it0, _, hts0, _, rfl, _⟩ := hocB
      simp only [vByteArrayDeclKw, List.cons.injEq, and_true] at hts0; subst hts0
      obtain ⟨h1, h2⟩ := hne "ByteArray" (by decide) rfl rfl
      exact ⟨fun _ => hAg6 _ _ h1, fun _ => hAg6 _ _ h2⟩
  have hFalseIn6 : envKissat6.constants stdFalseName = some ⟨0, .sort .zero⟩ := by
    have h1 : envKissat1.constants stdFalseName = some ⟨0, .sort .zero⟩ :=
      (addInduct_const_lookup hFalseWf).1 0 (by decide)
    have h2 := (VInductDecl.le_addInduct hNatWf1).1 _ _ h1
    have h3 := (VInductDecl.le_addInduct hStrWf).1 _ _ h2
    have h4 : envKissat4.constants stdFalseName = some ⟨0, .sort .zero⟩ := by
      have hne : stdFalseName ≠ vNameUInt64W :=
        vName_ne_of_root_w (ra := "False") (rb := "UInt64") rfl rfl (by decide)
      simp only [envKissat4, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne, ↓reduceIte]
      exact h3
    have h5 := (VInductDecl.le_addInduct hBAWf).1 _ _ h4
    exact (VInductDecl.le_addInduct hEqWf5).1 _ _ h5
  have hStrIn6 : envKissat6.constants vNameString ≠ none := by
    have h3 : envKissat3.constants vNameString = some ⟨0, .sort (.succ .zero)⟩ :=
      (addInduct_const_lookup hStrWf).1 0 (by decide)
    have h4 : envKissat4.constants vNameString = some ⟨0, .sort (.succ .zero)⟩ := by
      have hne : vNameString ≠ vNameUInt64W :=
        vName_ne_of_root_w (ra := "String") (rb := "UInt64") rfl rfl (by decide)
      simp only [envKissat4, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne, ↓reduceIte]
      exact h3
    have h5 := (VInductDecl.le_addInduct hBAWf).1 _ _ h4
    have h6 := (VInductDecl.le_addInduct hEqWf5).1 _ _ h5
    simp [envKissat6, h6]
  have hCharNone6 : envKissat6.constants vNameChar = none := by
    have hno : ∀ (decl : VInductDecl) (r : String), r ≠ "Char" →
        (∀ nm ∈ decl.allDeclaredNames, vNameRoot nm = some r.toUTF8.toList) →
        vNameChar ∉ decl.allDeclaredNames := fun decl r hnr hrt hm =>
      vName_ne_of_root_w (ra := "Char") (rb := r) rfl (hrt _ hm) hnr.symm rfl
    rw [envKissat6, addInduct_lookup_old (hno vEqDecl "Eq" (by decide) (fun nm hm => by
      simp only [VInductDecl.allDeclaredNames, vEqDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> rfl))]
    rw [envKissat5, addInduct_lookup_old (hno vByteArrayDeclKw "ByteArray" (by decide)
      (fun nm hm => by
        simp only [VInductDecl.allDeclaredNames, vByteArrayDeclKw, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
          List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;> rfl))]
    have hne4 : vNameChar ≠ vNameUInt64W :=
      vName_ne_of_root_w (ra := "Char") (rb := "UInt64") rfl rfl (by decide)
    simp only [envKissat4, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne4, ↓reduceIte]
    rw [envKissat3, addInduct_lookup_old (hno vStringDeclKw "String" (by decide) (fun nm hm => by
      simp only [VInductDecl.allDeclaredNames, vStringDeclKw, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> rfl))]
    rw [envKissat2, addInduct_lookup_old (hno vNatDecl "Nat" (by decide) (fun nm hm => by
      simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> rfl))]
    rw [envKissat1, addInduct_lookup_old (hno vFalseDecl "False" (by decide) (fun nm hm => by
      simp only [VInductDecl.allDeclaredNames, vFalseDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> rfl))]; rfl
  exact ⟨hWF6, ⟨MK6, hDK6, h1cK6⟩, hFalseIn6, hStrIn6, hCharNone6⟩

/-- **Wave-E5 Master `0`-Hypothesis `bs_kissat` Audit, Live 6-Decl `oc ≠ False` Chain, & All 5
Honest Obstructions Witness (`isForall = false`!):**
1. Exact kernel-verified audits of `sfDecodeFilePure` on ALL 6 concrete witness streams
   (`bs_kissat`, `bs_kissat_cic`, `bs_cec`, `bs_cec_cic`, `bs_arisca`, `bs_arisca_cic`:
   max concrete universe level `1 ≤ 7`, max eval at param 5 = `5 ≤ 7`, 100% pure core),
2. Live Regime A (`WFStd3CastB7`, `Sort 0..8`, `<= std3`, `0` `OmegaInaccessible`) +
   `DEnvModel boundedHierarchy8` + `DOneCtorProjSem` across the exact first 6 declarations of
   `bs_kissat` (`False → Nat → String → UInt64 := Nat → ByteArray → Eq.{u}`) WITH active
   `ocKissat6 ≠ False` (`String` & `ByteArray`), firing live `pi_spine_bound_of_dEnvModel_oc`
   AND `wfStd3CastB7_consistent` (`¬ ∃ t, ... False`, `<= std3`),
3. All **5** honest obstructions proved jointly: concrete `0`-hyp obstructions on
   `vStringDeclKw`/`vByteArrayDeclKw`, concrete `¬ StdStringPreludeOk budKissat6 envKissat6`,
   and `wfStd3CastB7_badAcc`/`obstruct_dEnvModel_badAcc_false`, alongside the universal
   conditional obstructions (`isForall = true`) for `NoMultiFieldStruct`, `StdStringPreludeOk`,
   and unlinked `hKLink`! -/
theorem nv_indPreserve_bs_kissat_audit_and_chain_zero_hyp :
    -- (A) Exact concrete audits of all 6 witness streams (`maxLevel = 1 ≤ 7`, `allPureCore = true`)
    (∃ ds, sfDecodeFilePure bs_kissat = some ds ∧
      lkDeclsAuditSummary ds = expectedNativeBinAuditSummary ∧
      lkDeclsInductAuditRows ds = expectedNativeBinInductRows) ∧
    (∃ ds, sfDecodeFilePure bs_kissat_cic = some ds ∧
      lkDeclsAuditSummary ds = expectedNativeBinAuditSummary) ∧
    (∃ ds, sfDecodeFilePure bs_cec = some ds ∧
      lkDeclsAuditSummary ds = expectedNativeBinAuditSummary) ∧
    (∃ ds, sfDecodeFilePure bs_cec_cic = some ds ∧
      lkDeclsAuditSummary ds = expectedNativeBinAuditSummary) ∧
    (∃ ds, sfDecodeFilePure bs_arisca = some ds ∧
      lkDeclsAuditSummary ds = expectedNativeBinAuditSummary) ∧
    (∃ ds, sfDecodeFilePure bs_arisca_cic = some ds ∧
      lkDeclsAuditSummary ds = expectedNativeBinAuditSummary) ∧
    -- (B) Live 6-decl `bs_kissat` prefix (`False → Nat → String → UInt64 → ByteArray → Eq.{u}`):
    -- `WFStd3CastB7` (`<= std3`), `DEnvModel boundedHierarchy8`, `DOneCtorProjSem`, `oc ≠ False`,
    -- live `pi_spine_bound_of_dEnvModel_oc`, and live `<= std3` consistency!
    (WFStd3CastB7 budKissat6 budKissat6 envKissat6 ocKissat6 ∧
     ocKissat6 vNameString 0 0 1 0 0 ∧
     ocKissat6 (VName.mkStr1 "ByteArray") 0 0 1 0 0 ∧
     (∃ M6 : VName → List Nat → boundedHierarchy8.Val,
       DEnvModel boundedHierarchy8 budKissat6 envKissat6 M6 ∧
       DOneCtorProjSem boundedHierarchy8 M6 ocKissat6 ∧
       ∃ d : Nat, PiSpineBoundCastB InBound8 budKissat6 envKissat6 ocKissat6
         0 (fun _ => 0) d [] (.const vNameString [])) ∧
     ¬ ∃ t, HasTypeCastB InBound8 budKissat6 envKissat6 ocKissat6 0 (fun _ => 0) [] t
       (.const stdFalseName [])) ∧
    -- (C) ALL 5 honest obstructions (concrete `0`-hyp + universal conditional) certified jointly!
    ((∀ (lkenv : LkEnv) (iv : LkInductiveVal) (cv : LkConstructorVal),
        lkenv.find? (lkStrName1 "String") = some (.inductInfo iv) →
        iv.ctors = [lkStrName2 "String" "mk"] →
        lkenv.find? (lkStrName2 "String" "mk") = some (.ctorInfo cv) → cv.numFields = 1 →
        ¬ NoMultiFieldStruct lkenv) ∧
     (vStringDeclKw.isNonRecStruct = true ∧ vStringDeclKw.structEtaDefEq?.isSome = true ∧
      vStringDeclKw.projRedDefEqs.length = 1 ∧
      DeclOneCtorField (.induct vStringDeclKw) vNameString 0 0 1 0 0 ∧
      vByteArrayDeclKw.isNonRecStruct = true ∧ vByteArrayDeclKw.structEtaDefEq?.isSome = true ∧
      vByteArrayDeclKw.projRedDefEqs.length = 1 ∧
      DeclOneCtorField (.induct vByteArrayDeclKw) (VName.mkStr1 "ByteArray") 0 0 1 0 0) ∧
     (¬ StdStringPreludeOk budKissat6 envKissat6 ∧
      ∀ (bud : VBudget) (env : Spec.VEnv), env.constants vNameString ≠ none →
        env.constants vNameChar = none → ¬ StdStringPreludeOk bud env) ∧
     (∀ (env : Spec.VEnv) (lkenv : LkEnv) (ivNat : LkInductiveVal) (declWp : VInductDecl)
        (itWp : VInductType) (dfK : VDefEq),
        lkenv.find? (lkStrName1 "Nat") = some (.inductInfo ivNat) →
        ivNat.toConstantVal.name = lkStrName1 "Nat" → ivNat.numParams = 0 →
        declWp.types = [itWp] → itWp.name = VName.mkStr1 "NativeBinWp" →
        declWp.numParams = 0 → (∀ d ∈ declWp.allDefEqs, env.defeqs d) →
        declWp.kDefEq? = some dfK →
        ¬ (∀ {ivVal : LkInductiveVal} {decl : VInductDecl} {df : VDefEq},
          lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) →
          decl.numParams = ivVal.numParams → (∀ d ∈ decl.allDefEqs, env.defeqs d) →
          decl.kDefEq? = some df →
          ∃ it, decl.types = [it] ∧ it.name = lkNameToVName ivVal.toConstantVal.name)) ∧
     (WFStd3CastB7 budBadAcc7 budBadAcc7 envBadAcc
        (fun I np ni nf nrecs curIdx =>
          False ∨ DeclOneCtorField (.induct vBadAccDecl) I np ni nf nrecs curIdx) ∧
      ∀ {InBound : Nat → Prop} (H : SemHierarchy InBound) (M : VName → List Nat → H.Val),
        ¬ DEnvModel H budBadAcc7 envBadAcc M)) := by
  obtain ⟨hWF6, ⟨MK6, hDK6, h1cK6⟩, hFalseIn6, hStrIn6, hCharNone6⟩ := wit_bs_kissat_prefix6_w
  exact ⟨bs_kissat_audit_exact,
    let ⟨ds, h1, h2, _⟩ := bs_kissat_cic_audit_exact; ⟨ds, h1, h2⟩,
    let ⟨ds, h1, h2, _⟩ := bs_cec_audit_exact; ⟨ds, h1, h2⟩,
    let ⟨ds, h1, h2, _⟩ := bs_cec_cic_audit_exact; ⟨ds, h1, h2⟩,
    let ⟨ds, h1, h2, _⟩ := bs_arisca_audit_exact; ⟨ds, h1, h2⟩,
    let ⟨ds, h1, h2, _⟩ := bs_arisca_cic_audit_exact; ⟨ds, h1, h2⟩,
    ⟨hWF6, Or.inl obstruct_bs_kissat_string_structEta.2.2.2.1,
     Or.inr obstruct_bs_kissat_string_structEta.2.2.2.2.2.2.2,
     ⟨MK6, hDK6, h1cK6, pi_spine_bound_of_dEnvModel_oc boundedHierarchy8 hWF6.closed hDK6 h1cK6⟩,
     wfStd3CastB7_consistent hWF6 hFalseIn6⟩,
    ⟨fun _ _ _ h1 h2 h3 h4 => obstruct_bs_kissat_not_noMultiFieldStruct h1 h2 h3 h4,
     obstruct_bs_kissat_string_structEta,
     ⟨obstruct_bs_kissat_not_stdStringPreludeOk hStrIn6 hCharNone6,
      fun _ _ h1 h2 => obstruct_bs_kissat_not_stdStringPreludeOk h1 h2⟩,
     fun _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 =>
       obstruct_bs_kissat_hKLink_nat_nativeBinWp h1 h2 h3 h4 h5 h6 h7 h8,
     ⟨wfStd3CastB7_badAcc, fun H M => obstruct_dEnvModel_badAcc_false H M⟩⟩⟩

end

-- Compile-time `isForall = false` (0-hypothesis!) verification on BOTH master witnesses!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [``nv_indPreserve_chain_eq_quot_nat_bool_myId_zero_hyp,
             ``nv_indPreserve_bs_kissat_audit_and_chain_zero_hyp] do
    let some info := env.find? nm | throwError "missing {nm}"
    if info.type.isForall then
      throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 wit_chain_regimeA_eq_quot_nat_bool_myId
#assert_std3 wit_chain_regimeB_eq_quot_nat_bool_myId
#assert_std3 nv_indPreserve_chain_eq_quot_nat_bool_myId_zero_hyp
#assert_std3 envKissat1
#assert_std3 envKissat2
#assert_std3 envKissat3
#assert_std3 vNameUInt64W
#assert_std3 vUInt64DfW
#assert_std3 envKissat4
#assert_std3 envKissat5
#assert_std3 envKissat6
#assert_std3 budKissat1
#assert_std3 budKissat2
#assert_std3 budKissat3
#assert_std3 budKissat4
#assert_std3 budKissat5
#assert_std3 budKissat6
#assert_std3 ocKissat6
#assert_std3 nv_indPreserve_bs_kissat_audit_and_chain_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
