/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Lk3aTypeCheckerArm64Plan
import LeanQbeTest.T.Lk3aTypeCheckerArm64S0
import LeanQbeTest.T.Lk3aTypeCheckerArm64S1
import LeanQbeTest.T.Lk3aTypeCheckerArm64S2
import LeanQbeTest.T.Lk3aTypeCheckerArm64S3
import LeanQbeTest.T.Lk3aTypeCheckerArm64S4
import LeanQbeTest.T.Lk3aTypeCheckerArm64S5
import LeanQbeTest.T.Lk3aTypeCheckerArm64S6
import LeanQbeTest.T.Lk3aTypeCheckerArm64S7
import LeanQbeTest.T.Lk3aTypeCheckerArm64S8
import LeanQbeTest.T.Lk3aTypeCheckerArm64S9
import LeanQbeTest.T.Lk3aTypeCheckerArm64S10
import LeanQbeTest.T.Lk3aTypeCheckerArm64S11
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.MainCertMeta
meta import LeanQbe.T.MainCertInlineMeta
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbeTest.T.Lk3aTypeCheckerArm64Plan
meta import LeanQbeTest.T.Lk3aTypeCheckerStagedElab
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# AAPCS64 AArch64 Automated Tarjan SCC Linking for `TypeChecker` (`Lk3aTypeCheckerArm64Test`)

Strictly AArch64 isolated leaf test (`0` `public import`, `0` Amd64/`Kraken.X64` imports,
`<= std3`, `0` `sorry`, `0` `maxHeartbeats`):
1. Runs compile-time arch-isolation guard (`checkEnvNoX64`).
2. Assembles all `137` kernel-verified C++0/`c0++1` `TypeChecker` functions (`81` acyclic
   singletons + `1` `56`-function mutually recursive `whnf ↔ recursor ↔ infer ↔ defeq` SCC) from
   parallel shards `Lk3aTypeCheckerArm64S0..S11` and `Lk3aTypeCheckerArm64Plan` into the closed
   `LinkedCertSccTables` (`lkTcArm64SccCert`).
3. Proves end-to-end AAPCS64 AArch64 host linking (`armTarget.Defined` + `armTarget.FnSpec` with
   verified stack bound `≤ 131072`, `65536` for the cyclic SCC) for ALL `137` `TypeChecker`
   functions via `LinkedCertSccTables.fnSpec_linked`, plus strict `<= std3` axiom audit!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3aTypeCheckerArm64Test

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Arm64
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbeTest.T.Lk3aTypeCheckerArm64Plan

-- Arch-isolation guard: zero X64 / Amd64 imports
#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64 "Lk3aTypeCheckerArm64Test"

/-! ## 1. Whole-Module `LinkedCertSccTables` Assembly from Shards `S0..S11` -/

run_cmd do
  let ns ← Lean.getCurrNamespace
  let planNs := `LeanQbeTest.T.Lk3aTypeCheckerArm64Plan
  let shardNs (fi : Nat) : Lean.Name :=
    let k := LeanQbeTest.T.Lk3aTypeCheckerStagedElab.tcShardOf fi
    `LeanQbeTest.T ++ Lean.Name.mkSimple s!"Lk3aTypeCheckerArm64S{k}"
  let tys := mkCertTypes
  let fnTy := tys.fnTy
  let bfnTy := Lean.mkConst ``LeanQbe.T.BudgetFn
  let listFnTy := tys.listFnTy
  let targE := Lean.mkConst ``lkTcArm64Target
  let isaE := Lean.mkConst ``lkTcArm64Isa
  let layoutE := Lean.mkConst ``lkTcArm64Layout
  let ltE := Lean.mkConst ``armLegalTarget
  let clE := Lean.mkConst ``lkTcArm64LabelClean
  let raE := Lean.mkNatLit lkTcArm64Target.frame.raBytes
  let maxBE := Lean.mkNatLit 131072
  let exitsE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tys.symTy
  let nXE := Lean.mkNatLit 0
  let tblTy := Lean.mkConst ``LeanQbe.T.CallTable
  let tablesE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tblTy
  let boolTy := Lean.mkConst ``Bool
  let trueE := Lean.mkConst ``Bool.true
  let ext0TopE := Lean.mkConst ``lkTcArm64ExtBounds
  let extSigsTopE := Lean.mkConst ``lkTcArm64ExtSigs
  let expBoundsTopE := Lean.mkConst ``lkTcArm64ExportBounds
  let chunkTy := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.ChunkTables)
    #[targE, ltE, tablesE, exitsE, nXE]
  let mut flatIdx : Nat := 0
  let mut ci : Nat := 0
  let mut chunkEntries : Array Lean.Expr := #[]
  let mut chunkSuppInfos :
      Array (Bool × Lean.Expr × Array (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr ×
        Lean.Expr × Lean.Expr × Lean.Expr)) := #[]
  for (isAcyc, nLeaves) in lkTcArm64PlanMeta do
    let extE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkTcArm64_c{ci}_ext")
    let recSigsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkTcArm64_c{ci}_recSigs")
    if isAcyc then
      let fi := flatIdx
      flatIdx := flatIdx + 1
      let pfxS := s!"lkTcArm64_f{fi}"
      let fnsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_fns"))
      let hintsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_hints"))
      let codeE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_code"))
      let bndsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_bnds"))
      let cmE := Lean.mkConst (shardNs fi ++ Lean.Name.mkSimple (pfxS ++ "_cm"))
      let metaNm := ns ++ Lean.Name.mkSimple s!"lkTcArm64_c{ci}_meta"
      let compNm := ns ++ Lean.Name.mkSimple s!"lkTcArm64_c{ci}_comp"
      let compE ← Lean.Elab.Command.liftCoreM do
        let fnNamesE := Lean.mkApp4 (Lean.mkConst ``List.map [.one, .zero])
          fnTy tys.symTy (Lean.mkConst ``LeanQbe.T.Fn.name) fnsE
        let metaLhs := Lean.mkApp3 (Lean.mkConst ``LeanQbe.T.checkChunkTablesBounds)
          bndsE fnNamesE maxBE
        addKernelEqThm metaNm boolTy metaLhs trueE .zero
        let compTy := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.CompiledChunkTables)
          #[targE, ltE, tablesE, exitsE, nXE]
        let compVal := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileChunkTablesLit)
          #[targE, ltE, tablesE, extE, exitsE, nXE,
            fnsE, hintsE, maxBE, codeE, bndsE, cmE, Lean.mkConst metaNm]
        addCertDef compNm compTy compVal false
        pure (Lean.mkConst compNm)
      let chE := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.ChunkTables.acyc)
        #[targE, ltE, tablesE, exitsE, nXE, compE]
      chunkEntries := chunkEntries.push chE
      let info0 := (fnsE, compE, compE, compE, compE, compE, compE)
      chunkSuppInfos := chunkSuppInfos.push (true, compE, #[info0])
    else
      let subTy := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.RecBudgetSubChunkTables)
        #[targE, ltE, tablesE, recSigsE, extE, exitsE, nXE]
      let mut subConsts : List Lean.Expr := []
      let mut leafInfos := #[]
      for li in [:nLeaves] do
        let fi := flatIdx
        flatIdx := flatIdx + 1
        let pfxS := s!"lkTcArm64_f{fi}"
        let fnsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_fns"))
        let hintsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_hints"))
        let codeE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_code"))
        let cmE := Lean.mkConst (shardNs fi ++ Lean.Name.mkSimple (pfxS ++ "_cm"))
        let subNm := ns ++ Lean.Name.mkSimple s!"lkTcArm64_c{ci}_l{li}_sub"
        Lean.Elab.Command.liftCoreM do
          let auxEq :=
            Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileModuleBudgetRecTablesAux_of_supp)
            #[isaE, ltE, raE, recSigsE, extE, exitsE, nXE, tablesE,
              fnsE, hintsE, codeE, cmE]
          let subVal := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.RecBudgetSubChunkTables.mk)
            #[targE, ltE, tablesE, recSigsE, extE, exitsE, nXE, fnsE, hintsE, codeE, auxEq]
          addCertDef subNm subTy subVal false
        subConsts := subConsts ++ [Lean.mkConst subNm]
        leafInfos := leafInfos.push
          (recSigsE, extE, fnsE, hintsE, codeE, cmE, Lean.mkConst subNm)
      let scsNm := ns ++ Lean.Name.mkSimple s!"lkTcArm64_c{ci}_scs"
      let chkNm := ns ++ Lean.Name.mkSimple s!"lkTcArm64_c{ci}_chk"
      let chunkNm := ns ++ Lean.Name.mkSimple s!"lkTcArm64_c{ci}_chunk"
      Lean.Elab.Command.liftCoreM do
        addCertDef scsNm (Lean.mkApp (Lean.mkConst ``List [.one]) subTy)
          (InlineMeta.mkListLit .one subTy subConsts) false
        let chkLhs := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.checkRecBudgetSubchunksTables)
          #[targE, ltE, tablesE, recSigsE, extE, exitsE, nXE,
            maxBE, expBoundsTopE, Lean.mkConst scsNm]
        addKernelEqThm chkNm boolTy chkLhs trueE .zero
        let chVal := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.ChunkTables.ofBudgetRecSubchunks)
          #[targE, ltE, tablesE, exitsE, nXE, recSigsE, extE,
            maxBE, expBoundsTopE, Lean.mkConst scsNm, Lean.mkConst chkNm]
        addCertDef chunkNm chunkTy chVal false
      chunkEntries := chunkEntries.push (Lean.mkConst chunkNm)
      chunkSuppInfos := chunkSuppInfos.push (false, Lean.mkConst chunkNm, leafInfos)
    ci := ci + 1
  let chunksNm := ns ++ `lkTcArm64Scc_chunks
  let linkCheckNm := ns ++ `lkTcArm64Scc_linkCheck
  let callsCheckNm := ns ++ `lkTcArm64Scc_callsCheck
  let modE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.BudgetModule.toModule)
    (Lean.mkConst ``lkTcArm64BudgetMod)
  let modFnsE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) modE
  let sccFnsE := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.sccChunksFnsTables)
    #[targE, ltE, tablesE, exitsE, nXE, Lean.mkConst chunksNm]
  let fnsEqNm := ns ++ `lkTcArm64Scc_fnsEq
  Lean.Elab.Command.liftCoreM do
    addCertDef chunksNm (Lean.mkApp (Lean.mkConst ``List [.one]) chunkTy)
      (InlineMeta.mkListLit .one chunkTy chunkEntries.toList) false
    let linkLhs := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.checkLinkSccListTables)
      #[targE, layoutE, ltE, tablesE, exitsE, nXE, ext0TopE, Lean.mkConst chunksNm]
    addKernelEqThm linkCheckNm boolTy linkLhs trueE .zero
    let callsLhs := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.checkChunksCallsTables)
      #[targE, ltE, tablesE, nXE, exitsE, extSigsTopE, Lean.mkConst chunksNm]
    addKernelEqThm callsCheckNm boolTy callsLhs trueE .zero
    addKernelEqThm fnsEqNm listFnTy modFnsE sccFnsE .one
  let mut suppProof := Lean.mkApp (Lean.mkConst ``LeanQbe.T.supportsTablesAll_nil) ltE
  let mut maxBProof := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.sccChunksMaxBoundTables_nil)
    #[targE, ltE, tablesE, exitsE, nXE, maxBE]
  let mut restFnsE := Lean.mkApp (Lean.mkConst ``List.nil [.one]) fnTy
  let mut restChunksE := Lean.mkApp (Lean.mkConst ``List.nil [.one]) chunkTy
  let nCh := chunkSuppInfos.size
  for revIdx in [:nCh] do
    let i := nCh - 1 - revIdx
    let (isAcyc, objE, leafInfos) := chunkSuppInfos[i]!
    let chunkVal := chunkEntries[i]!
    if isAcyc then
      let fnsE := leafInfos[0]!.1
      let acycSupp :=
        Lean.mkAppN (Lean.mkConst ``LeanQbe.T.CompiledChunkTables.supportsSourceTables)
        #[targE, ltE, tablesE, exitsE, nXE, objE]
      suppProof := Lean.mkApp5 (Lean.mkConst ``LeanQbe.T.supportsTablesAll_append_pred)
        ltE fnsE restFnsE acycSupp suppProof
      restFnsE := Lean.mkApp3 (Lean.mkConst ``List.append [.one]) fnTy fnsE restFnsE
    else
      let mut curItemsE := Lean.mkApp (Lean.mkConst ``List.nil [.one]) bfnTy
      let mut curSupp := Lean.mkApp (Lean.mkConst ``LeanQbe.T.supportsTablesAll_budget_nil) ltE
      let nL := leafInfos.size
      for sRev in [:nL] do
        let (recSigsE, extE, leafBfsE, leafHintsE, leafCodeE, leafCmE, _) :=
          leafInfos[nL - 1 - sRev]!
        let leafSupp := Lean.mkAppN
          (Lean.mkConst ``LeanQbe.T.supportsTablesAll_of_compileModuleBudgetRecTablesAuxSupp)
          #[isaE, ltE, raE, recSigsE, extE, exitsE, nXE, tablesE,
            leafBfsE, leafHintsE, leafCodeE, leafCmE]
        curSupp := Lean.mkApp5 (Lean.mkConst ``LeanQbe.T.supportsTablesAll_budget_append)
          ltE leafBfsE curItemsE leafSupp curSupp
        curItemsE := Lean.mkApp3 (Lean.mkConst ``List.append [.one]) bfnTy leafBfsE curItemsE
      let scsSupp := Lean.mkApp3 (Lean.mkConst ``LeanQbe.T.supportsTablesAll_budget_leaf)
        ltE curItemsE curSupp
      let chunkFnsE := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.ChunkTables.fns)
        #[targE, ltE, tablesE, exitsE, nXE, objE]
      suppProof := Lean.mkApp5 (Lean.mkConst ``LeanQbe.T.supportsTablesAll_append_pred)
        ltE chunkFnsE restFnsE scsSupp suppProof
      restFnsE := Lean.mkApp3 (Lean.mkConst ``List.append [.one]) fnTy chunkFnsE restFnsE
    maxBProof := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.sccChunksMaxBoundTables_cons)
      #[targE, ltE, tablesE, exitsE, nXE, maxBE, chunkVal, restChunksE,
        Lean.mkApp (Lean.mkConst ``Nat.le_refl) maxBE, maxBProof]
    restChunksE := Lean.mkApp3 (Lean.mkConst ``List.cons [.one]) chunkTy chunkVal restChunksE
  let (suppAllTy, suppAllVal, maxBLeProp) ← Lean.Elab.Command.liftTermElabM do
    let sVal ← Lean.Meta.mkAppM ``LeanQbe.T.supportsTablesAll_of_eq
      #[Lean.mkConst fnsEqNm, suppProof]
    let lhs ← Lean.Meta.mkAppM ``LeanQbe.T.sccChunksMaxBoundTables #[Lean.mkConst chunksNm]
    pure (← Lean.instantiateMVars (← Lean.Meta.inferType sVal),
      ← Lean.instantiateMVars sVal,
      ← Lean.instantiateMVars (← Lean.Meta.mkAppM ``LE.le #[lhs, maxBE]))
  Lean.Elab.Command.liftCoreM do
    let suppAllNm := ns ++ `lkTcArm64Scc_suppAll
    let maxBLeNm := ns ++ `lkTcArm64Scc_maxBLe
    addCertThm suppAllNm suppAllTy suppAllVal
    addCertThm maxBLeNm maxBLeProp maxBProof
    let certTy := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.LinkedCertSccTables)
      #[targE, layoutE, ltE, clE, modE, tablesE, ext0TopE, exitsE, nXE, maxBE, extSigsTopE]
    let certVal := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.LinkedCertSccTables.ofNil)
      #[targE, layoutE, ltE, clE, modE, ext0TopE, exitsE, nXE, maxBE, extSigsTopE,
        Lean.mkConst chunksNm, Lean.mkConst linkCheckNm, Lean.mkConst callsCheckNm,
        Lean.mkConst fnsEqNm, Lean.mkConst suppAllNm, Lean.mkConst maxBLeNm]
    addCertDef (ns ++ `lkTcArm64SccCert) certTy certVal false

/-! ## 2. Verified AAPCS64 AArch64 Host Linking Theorems (`ALL 137` Functions, `<= std3`) -/

theorem lkTcArm64BudgetMod_len : lkTcArm64BudgetMod.fns.length = 137 := by
  t_kernel_rfl

private theorem lkTcArm64BudgetMod_wf : ∀ f ∈ lkTcArm64BudgetMod.toModule.fns, f.Wf := by
  intro f hf
  rw [lkTcArm64BudgetMod_fns_flat_eq] at hf
  obtain ⟨tf, _, rfl⟩ := List.mem_map.mp hf
  exact Func.wf_of_denote tf.body rfl

private theorem lkTcArm64ExtBounds_uniq :
    ∀ p ∈ lkTcArm64ExtBounds, ∀ q ∈ lkTcArm64ExtBounds, p.1.1 = q.1.1 → p.2 = q.2 := by
  intro p hp q hq _
  simp only [lkTcArm64ExtBounds, lkTcLowerExtBounds, List.mem_map] at hp hq
  obtain ⟨_, _, rfl⟩ := hp
  obtain ⟨_, _, rfl⟩ := hq
  rfl

private theorem lkTcArm64ExtSigs_nodup : (lkTcArm64ExtSigs.map Prod.fst).Nodup := by
  decide

private theorem lkTcArm64_disj_ext :
    ∀ nm ∈ lkTcArm64BudgetMod.toModule.fns.map Fn.name, nm ∉ lkTcArm64ExtSigs.map Prod.fst := by
  rw [lkTcArm64BudgetMod_fns_flat_eq, List.map_map]
  have hchk : (lkTcArm64FlatFns.map TFlatFn.name).all
      (fun nm => !(lkTcArm64ExtSigs.map Prod.fst).contains nm) = true := by
    t_kernel_rfl
  intro nm hnm hmem
  have h1 := List.all_eq_true.mp hchk nm hnm
  have h2 : (lkTcArm64ExtSigs.map Prod.fst).contains nm = true := List.contains_iff_mem.mpr hmem
  rw [h2] at h1
  cases h1

/-- Verified AAPCS64 AArch64 `TypeChecker` chunk partition: all `137` functions (`81` acyclic
singletons + `56`-fn mutually recursive `whnf ↔ recursor ↔ infer ↔ defeq` SCC) with every
stack bound `≤ 131072`. -/
theorem lk3a_tc_arm64_budget_bound (nm : Sym) :
    lkTcArm64SccCert.bound nm ≤ 131072 :=
  lkTcArm64SccCert.bound_le_max nm

private theorem lkTcArm64Target_fnSpec_iff {host : armTarget.mach.Host} {sym : Sym}
    {as bs : List Ty} {spec : Spec as bs} {n nX : Nat} :
    lkTcArm64Target.FnSpec host sym spec n nX ↔ armTarget.FnSpec host sym spec n nX := by
  have hsig : ∀ (ts : List Ty) (gs : List armIsa.Reg) (vs : List armIsa.VReg),
      lkTcArm64Isa.assignSig ts gs vs = armIsa.assignSig ts gs vs := by
    intro ts gs vs
    induction ts generalizing gs vs with
    | nil => rfl
    | cons t ts ih => cases t <;> cases gs <;> cases vs <;> simp [Isa.assignSig, ih]
  unfold Target.FnSpec Target.FnSpecGen Target.FnSpecAtStep Target.ArgsIn Target.Entry
    Target.Exit Target.Restored Target.RetsIn Target.Defined Isa.assignArgs Isa.assignRets
  dsimp only [lkTcArm64Target, lkTcArm64Isa, armTarget] at hsig ⊢
  simp only [hsig]

/-- End-to-end verified AAPCS64 AArch64 host linking (`armTarget.Defined` + `armTarget.FnSpec`) for
ALL `137` Lean 4.38.0 `TypeChecker` functions (`lk_tc_whnf_core`, `lk_tc_whnf`,
`lk_tc_reduce_recursor`, `lk_tc_infer_type_core`, `lk_tc_infer`, `lk_tc_check`,
`lk_tc_is_def_eq_core`, `lk_tc_is_def_eq`, etc.)! -/
theorem lk3a_tc_arm64_all_fnSpec (Γ₀ : Env)
    (hext : ∀ p ∈ lkTcArm64ExtBounds,
      armTarget.FnSpec lkTcArm64SccCert.host p.1.1
        (legalEnv armLegalTarget
          (Env.restrict Γ₀ lkTcArm64ExtSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 0)
    {f : Fn} (hf : f ∈ lkTcArm64BudgetMod.toModule.fns) :
    armTarget.Defined lkTcArm64SccCert.host f.name ∧
    armTarget.FnSpec lkTcArm64SccCert.host f.name
      (legalEnv armLegalTarget
        (Env.onlyFn f (lkTcArm64SccCert.sem Γ₀))
        f.name (armLegalTarget.legalSig f.as) (armLegalTarget.legalSig f.rs))
      (lkTcArm64SccCert.bound f.name) 0 := by
  have hext' : ∀ p ∈ lkTcArm64ExtBounds,
      lkTcArm64Target.FnSpec lkTcArm64SccCert.host p.1.1
        (legalEnv armLegalTarget
          (Env.restrict Γ₀ lkTcArm64ExtSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 0 :=
    fun p hp => lkTcArm64Target_fnSpec_iff.mpr (hext p hp)
  have hres := lkTcArm64SccCert.fnSpec_linked Γ₀ lkTcArm64ExtSigs_nodup lkTcArm64_disj_ext
    lkTcArm64BudgetMod_wf hext' lkTcArm64ExtBounds_uniq (Target.TablesOk_nil lkTcArm64Target _) hf
  exact ⟨hres.1, lkTcArm64Target_fnSpec_iff.mp hres.2⟩

/-! ## 3. Strict `<= std3` Axiom Audit -/

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``lkTcArm64BudgetMod_len
  , ``lk3a_tc_arm64_budget_bound
  , ``lk3a_tc_arm64_all_fnSpec
  ]

end LeanQbeTest.T.Lk3aTypeCheckerArm64Test
