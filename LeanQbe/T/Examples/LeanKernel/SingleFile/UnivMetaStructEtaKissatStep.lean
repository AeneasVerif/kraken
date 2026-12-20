/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.WnfTactics
public import LeanQbe.T.Logic.C0Grind
public import LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacyBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Parametric Inductive Steps for `bs_kissat` Declarations 7..10 & `DepthModel` Structs
(`SingleFile/UnivMetaStructEtaKissatStep`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) O(1)-proof-size inductive step library
closing ALL **10/10 declarations** of `bs_kissat` / `bs_kissat_cic` at the exact concrete
`2^1344`-scale `kissatUnsatProgNat`, `kissatFuelNat`, `kissatWorkCap = 65536`:

1. **Extended `DepthModel` Preservation (`DStructDepth0` & `Nat` Separation):**
   - `dEnvModel_nat_zero_ne_succ0`: proves `M vNameNatZero [] ≠ dApp H (M vNameNatSucc [])
     (M vNameNatZero [])` for **ANY** `DEnvModel` containing `vNatDecl` (`0` internals!);
   - `dEnvModel_addInduct_nonRec1FieldType_depth0`: extends `DEnvModel` + `DOneCtorProjSem` +
     **`DStructDepth0 H M' I`** for arbitrary 0-param 1-field non-recursive `Sort 1` structs
     (`String`, `ByteArray`, etc.).
2. **Parametric 4-Index `Prop` K-Target `NativeBinWp` (Declaration 7):**
   - `vNativeBinWpDecl`, `vNativeBinWpDecl_synthClosed`, `vNativeBinWpDecl_wf`,
     `vNativeBinWpDecl_inductWFB`, `vNativeBinWpDecl_respectsStdHooks`, `vNativeBinWpDecl_allInv`
     — 100% parametric in `(eSym, eB0, eB1, eWork)` (`0` unfolding of `trNatLit`!).
3. **Parametric `evalNativeBinRc`, `bvSolveRc`, & `kissat_unsat_ok` (Declarations 8..10):**
   - O(1) `trNatLit` typing (`trNatLit_hasTypeB`, `trNatLit_hasType13`, `trNatLit_hasConst_false`),
   - O(1) `HasTypeB InBound7` + `HasTypeCastB InBound8` proofs for Decl 8 (`evalNativeBinRc`),
     Decl 9 (`bvSolveRc`), and Decl 10 (`kissat_unsat_ok` via `Eq.refl` + 5-step beta + delta!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaKissatStep

open scoped LeanQbe.T.BvHom
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase (hasTypeCastB_lift_closed0
  isDefEqCastB_lift_closed0 isDefEqCastB_mono_u)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepthInd
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitnessHelpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaProj
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaCore

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaStructEtaKissatStep leaked arch imports: {arch.toList}"

private theorem vExpr_instL_closed0_ks (ls : List VLevel) :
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

private theorem not_mem_rawPi_pair_empty_ks {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {x A : H.Val} {B : H.Val → H.Val} (h : H.mem (H.pair H.empty x) (H.rawPi A B)) : False := by
  have hm : H.mem (H.singleton H.empty) (H.pair H.empty x) := H.mem_insert.mpr (Or.inl rfl)
  obtain ⟨a, _, _, _, hEq⟩ := (H.mem_rawPi.mp h).1 _ hm
  have ha : H.mem (H.singleton a) (H.singleton H.empty) := by
    rw [hEq]; exact H.mem_insert.mpr (Or.inl rfl)
  have hs : H.singleton a = H.empty := H.mem_singleton.mp ha
  exact H.not_mem_empty a (hs ▸ H.mem_singleton.mpr rfl)

private theorem vExpr_liftN_closed0_ks {e : VExpr} (h : e.ClosedN 0) (n k : Nat) :
    e.liftN n k = e :=
  VExpr.liftN_closed (VExpr.closedN_mono (Nat.zero_le k) h)

private theorem vExpr_inst_closed0_ks {e : VExpr} (h : e.ClosedN 0) (a : VExpr) (k : Nat) :
    e.inst a k = e :=
  VExpr.inst_closed (VExpr.closedN_mono (Nat.zero_le k) h)

private theorem vLevel_wf_mono_ks {U1 U2 : Nat} (hle : U1 ≤ U2) :
    ∀ l : VLevel, l.WF U1 → l.WF U2
  | .zero, _ => trivial
  | .succ l, h => vLevel_wf_mono_ks hle l h
  | .max a b, ⟨ha, hb⟩ | .imax a b, ⟨ha, hb⟩ =>
    ⟨vLevel_wf_mono_ks hle a ha, vLevel_wf_mono_ks hle b hb⟩
  | .param _, h => Nat.lt_of_lt_of_le h hle

private theorem isDefEqB_mono_u_ks {InBound bud env U1 U2 v Γ e1 e2 A}
    (hle : U1 ≤ U2) (h : IsDefEqB InBound bud env U1 v Γ e1 e2 A) :
    IsDefEqB InBound bud env U2 v Γ e1 e2 A := by
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq hB =>
    exact .sortDF (vLevel_wf_mono_ks hle _ h1) (vLevel_wf_mono_ks hle _ h2) heq hB
  | constDF hc hl1 hl2 h1 h2 heq hok =>
    exact .constDF hc hl1 hl2 (fun l hl => vLevel_wf_mono_ks hle l (h1 l hl))
      (fun l hl => vLevel_wf_mono_ks hle l (h2 l hl)) heq hok
  | appDF _ _ ihf iha => exact .appDF ihf iha
  | lamDF hB _ _ ihA ihb => exact .lamDF hB ihA ihb
  | forallEDF hB1 hB2 _ _ ihA ihB => exact .forallEDF hB1 hB2 ihA ihB
  | defeq hB _ _ ihAB ihe => exact .defeq hB ihAB ihe
  | beta hB _ _ _ ihA ihb iha => exact .beta hB ihA ihb iha
  | eta hB _ _ ihf ihA => exact .eta hB ihf ihA
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | extra hdf hlen hwf hok =>
    exact .extra hdf hlen (fun l hl => vLevel_wf_mono_ks hle l (hwf l hl)) hok

public section

/-! ## 1. Universal `Nat` Separation & `DStructDepth0` 1-Field Struct `DepthModel` Extension -/

/-- **Universal `Nat` Separation (`0` Internals!)**: for **ANY** `DEnvModel H bud env M` containing
`vNatDecl` with `InBound 2` (`bud.okDefEq` at `[2]`), `M Nat.zero [] ≠ dApp H (M Nat.succ [])
(M vNameNatZero [])` — proved in 20 lines via `Nat.rec.{2} (fun _ => Sort 1) (Sort 0) (fun _ _ =>
∀ _ : Sort 0, Sort 0)` separating `dDepth = 0` from `dDepth = 1`! -/
theorem dEnvModel_nat_zero_ne_succ0 {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {M : VName → List Nat → H.Val}
    (hB2 : InBound 2) (hM : DEnvModel H bud env M)
    (hNat : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hZero : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hSucc : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hOkN : bud.okConst vNameNat []) (hOkZ : bud.okConst vNameNatZero [])
    (hOkS : bud.okConst vNameNatSucc [])
    (hIota : ∀ df ∈ vNatDecl.iotaDefEqs, env.defeqs df)
    (hOkIota : ∀ df ∈ vNatDecl.iotaDefEqs, bud.okDefEq df [2]) :
    M vNameNatZero [] ≠ dApp H (M vNameNatSucc []) (M vNameNatZero []) := by
  intro hEq
  let it := vNatDecl.types[0]'(by decide)
  let df0 := vNatDecl.mkIotaDefEq 0 0 it (it.ctors[0]'(by decide))
  let df1 := vNatDecl.mkIotaDefEq 0 1 it (it.ctors[1]'(by decide))
  have hmem0 : df0 ∈ vNatDecl.iotaDefEqs := by
    change df0 ∈ [df0, df1]; exact List.mem_cons_self
  have hmem1 : df1 ∈ vNatDecl.iotaDefEqs := by
    change df1 ∈ [df0, df1]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have h0Eq := (hM.defeqs_ok df0 [2] (hIota df0 hmem0) rfl (hOkIota df0 hmem0)).1
  have h1Eq := (hM.defeqs_ok df1 [2] (hIota df1 hmem1) rfl (hOkIota df1 hmem1)).1
  have hMN : H.mem (M vNameNat []) (effCar H (dSort H 1)) := by
    simpa [dEval, VLevel.eval] using hM.consts_ok vNameNat _ [] hNat rfl hOkN
  have hMZ : H.mem (M vNameNatZero []) (effCar H (M vNameNat [])) := by
    simpa [dEval] using hM.consts_ok vNameNatZero _ [] hZero rfl hOkZ
  have hMS : H.mem (M vNameNatSucc []) (effCar H (dPi H (M vNameNat []) fun _ => M vNameNat [])) :=
    by simpa [dEval] using hM.consts_ok vNameNatSucc _ [] hSucc rfl hOkS
  let tyN := M vNameNat []
  let mot : H.Val := dLam H tyN fun _ => dU H 1 H.inBound_one
  let cz : H.Val := dU H 0 H.inBound_zero
  let cs : H.Val := dLam H tyN fun _ => dLam H (dU H 1 H.inBound_one) fun _ =>
    dPi H (dU H 0 H.inBound_zero) fun _ => dU H 0 H.inBound_zero
  have hMotMem : H.mem mot (effCar H (dPi H tyN fun _ => dSort H 2)) := by
    rw [dSort_pos H hB2]
    exact dLam_mem_dPi H fun _ _ => dU_mem_succ H 1 H.inBound_one hB2
  have hMotApp : ∀ x, H.mem x (effCar H tyN) → dApp H mot x = dU H 1 H.inBound_one :=
    fun x hx => by dsimp only [mot]; rw [dApp_dLam H hx]
  have hCzMem : H.mem cz (effCar H (dApp H mot (M vNameNatZero []))) := by
    rw [hMotApp _ hMZ]; exact dU_mem_succ H 0 H.inBound_zero H.inBound_one
  have hPi00 : H.mem (dPi H (dU H 0 H.inBound_zero) fun _ => dU H 0 H.inBound_zero)
      (effCar H (dU H 1 H.inBound_one)) := by
    have h0 := dPi_mem_dU_imax H H.inBound_one H.inBound_one
      (dU_mem_succ H 0 H.inBound_zero H.inBound_one)
      (fun _ _ => dU_mem_succ H 0 H.inBound_zero H.inBound_one)
    simpa [Nat.max_self] using h0 H.inBound_one
  have hCsMem : H.mem cs (effCar H (dPi H tyN fun n =>
      dPi H (dApp H mot n) fun _ => dApp H mot (dApp H (M vNameNatSucc []) n))) := by
    refine dLam_mem_dPi H fun n hn => ?_
    rw [hMotApp n hn, hMotApp _ (dApp_mem_dPi H hMS hn)]
    exact dLam_mem_dPi H fun _ _ => hPi00
  have hEv0 := congrArg (fun f => dApp H (dApp H (dApp H f mot) cz) cs) h0Eq
  have hEv1 := congrArg (fun f => dApp H (dApp H (dApp H (dApp H f mot) cz) cs) (M vNameNatZero []))
    h1Eq
  have hSh0 : df0.lhs = .lam (.forallE (.const vNameNat []) (.sort (.param 0)))
      (.lam (.app (.bvar 0) (.const vNameNatZero []))
        (.lam (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
          (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
          (.app (.app (.app (.app (.const vNameNat.mkRec [.param 0]) (.bvar 2)) (.bvar 1))
            (.bvar 0)) (.const vNameNatZero [])))) ∧
      df0.rhs = .lam (.forallE (.const vNameNat []) (.sort (.param 0)))
        (.lam (.app (.bvar 0) (.const vNameNatZero []))
          (.lam (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
            (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))))) (.bvar 1))) ∧
      df1.lhs = .lam (.forallE (.const vNameNat []) (.sort (.param 0)))
        (.lam (.app (.bvar 0) (.const vNameNatZero []))
          (.lam (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
            (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
            (.lam (.const vNameNat [])
              (.app (.app (.app (.app (.const vNameNat.mkRec [.param 0]) (.bvar 3)) (.bvar 2))
                (.bvar 1)) (.app (.const vNameNatSucc []) (.bvar 0)))))) ∧
      df1.rhs = .lam (.forallE (.const vNameNat []) (.sort (.param 0)))
        (.lam (.app (.bvar 0) (.const vNameNatZero []))
          (.lam (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
            (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
            (.lam (.const vNameNat [])
              (.app (.app (.bvar 1) (.bvar 0))
                (.app (.app (.app (.app (.const vNameNat.mkRec [.param 0]) (.bvar 3)) (.bvar 2))
                  (.bvar 1)) (.bvar 0)))))) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [df0, df1, it, vNatDecl, VInductDecl.mkIotaDefEq, VInductDecl.recUvars,
        VInductDecl.mkRecCall, VInductDecl.elimLevel, VInductDecl.motiveTele,
        VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.allCtors,
        VInductDecl.allCtors.go, VInductDecl.minorBase, VInductDecl.recFieldsOf,
        VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc, VInductDecl.parseRecField,
        VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp, VInductDecl.findIndIdx,
        VInductDecl.findIndIdx.go, VInductDecl.indNames, VInductDecl.shiftRec,
        VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams, VInductDecl.ihBase,
        VExpr.hasConst, VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.foralls,
        VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL, VLevel.params]
  rw [hSh0.1, hSh0.2.1] at hEv0
  rw [hSh0.2.2.1, hSh0.2.2.2] at hEv1
  simp only [dEval, List.map_cons, List.map_nil, VLevel.eval, List.getD, List.getElem?_cons_zero,
    Option.getD_some] at hEv0 hEv1
  rw [dApp_dLam H hMotMem, dApp_dLam H hMotMem] at hEv0
  rw [dApp_dLam H hCzMem, dApp_dLam H hCzMem] at hEv0
  dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hEv0
  rw [dApp_dLam H hCsMem, dApp_dLam H hCsMem] at hEv0
  rw [dApp_dLam H hMotMem, dApp_dLam H hMotMem] at hEv1
  rw [dApp_dLam H hCzMem, dApp_dLam H hCzMem] at hEv1
  dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hEv1
  rw [dApp_dLam H hCsMem, dApp_dLam H hCsMem] at hEv1
  rw [dApp_dLam H hMZ, dApp_dLam H hMZ] at hEv1
  rw [← hEq, hEv0] at hEv1
  have hCsApp : dApp H (dApp H cs (M vNameNatZero [])) cz =
      dPi H (dU H 0 H.inBound_zero) fun _ => dU H 0 H.inBound_zero := by
    dsimp only [cs]
    rw [dApp_dLam H hMZ, dApp_dLam H (dU_mem_succ H 0 H.inBound_zero H.inBound_one)]
  rw [hCsApp] at hEv1
  have hD := congrArg (dDepth H) hEv1
  simp only [cz, dU, dDepth_dType, dDepth_dPi] at hD
  exact Nat.zero_ne_add_one _ hD

/-- **Extended 1-Field Non-Rec `Sort 1` Struct `DepthModel` Preservation with Explicit
`DStructDepth0 H M' I`**: matches `dEnvModel_addInduct_nonRec1FieldType` AND exposes
`DStructDepth0 H M' I` (certifying `IsDType`, `¬ dIsProp`, `dDepth = 0`, and `rawPi`-disjointness
of all inhabitants of `I`!) for `String`, `ByteArray`, and any 1-field `Sort 1` struct! -/
theorem dEnvModel_addInduct_nonRec1FieldType_depth0 {InBound : Nat → Prop}
    (H : SemHierarchy InBound) {bud : VBudget} {env : Spec.VEnv}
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
      DStructDepth0 H M' I ∧
      (∀ nm us, (env.constants nm).isNone = false → M' nm us = M nm us) := by
  intro decl
  -- Construct `M'` explicitly with `tyI = dType H false 0 carI (tag0 (effPt H Fv))` (same carrier
  -- as `dEnvModel_addInduct_nonRec1FieldType`), OR lift `dEnvModel_addInduct_nonRec1FieldType`?
  -- Note `dEnvModel_addInduct_nonRec1FieldType` quantifies `M'` existentially, so we build `M'`
  -- directly using a clean factored proof!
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
  have hNrs : decl.isNonRecStruct = true := by
    have hrec : decl.isRec = false := by
      unfold VInductDecl.isRec; dsimp only [decl]
      simp only [List.any_cons, List.any_nil, Bool.or_false]; exact hFNoI
    unfold VInductDecl.isNonRecStruct; rw [hrec]; rfl
  have hG1 := H.groth_U 1 (Nat.le_refl 1) H.inBound_one
  let Fv := dEval H M (fun _ => 0) [] F
  have hFCarU1 : H.mem (effCar H Fv) (H.U 1 (Nat.le_refl 1) H.inBound_one) := by
    have h0 := hFTyU1; rw [effCar_dU H 1 H.inBound_one] at h0
    obtain ⟨_, hdt, _, hcar⟩ := H.mem_sep.mp h0
    have heff : effCar H Fv = dCar H Fv := by unfold effCar; rw [ite_eq_left hdt]
    rwa [heff]
  let tag0 (x : H.Val) : H.Val := H.pair (H.natVal 0) x
  let carI : H.Val := H.image tag0 (effCar H Fv)
  let tyI : H.Val := dType H false 0 carI (tag0 (effPt H Fv))
  have hdtI : IsDType H tyI :=
    ⟨false, 0, carI, tag0 (effPt H Fv), rfl,
     H.mem_image.mpr ⟨effPt H Fv, effPt_mem H Fv, rfl⟩, fun h => Bool.noConfusion h,
     fun _ hm => let ⟨_, _, heq⟩ := H.mem_image.mp hm; H.pair_ne_empty _ _ heq⟩
  have hEffI : effCar H tyI = carI := effCar_dType H hdtI
  have hCarIU1 : H.mem carI (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    hG1.2.2.2.2.2.2 _ _ hFCarU1 fun x hx => hG1.pair_mem (hG1.natVal_mem 0) (hG1.1 x _ hx hFCarU1)
  have hTyIU1 : H.mem tyI (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    hG1.pair_mem (hG1.pair_mem (hG1.natVal_mem 0) (hG1.natVal_mem 0))
      (hG1.pair_mem hCarIU1 (hG1.pair_mem (hG1.natVal_mem 0) (hG1.1 _ _ (effPt_mem H Fv) hFCarU1)))
  let ctorVal : H.Val := dLam H Fv tag0
  let recVal (u : Nat) : H.Val :=
    dLam H (dPi H tyI fun _ => dSort H u) fun mot =>
      dLam H (dPi H Fv fun x => dApp H mot (tag0 x)) fun min =>
        dLam H tyI fun s => dApp H min (H.snd s)
  let M' : VName → List Nat → H.Val := fun nm us =>
    if nm = I then tyI
    else if nm = C then ctorVal
    else if nm = I.mkRec then recVal (us.getD 0 0)
    else M nm us
  have hDepthI : DStructDepth0 H M' I := fun us => by
    have hMI : M' I us = tyI := by simp [M']
    rw [hMI]
    refine ⟨hdtI, fun hp => Bool.noConfusion ((dIsProp_dType H false 0 _ _).mp hp),
      dDepth_dType H false 0 _ _, fun x hx A B hPi => ?_⟩
    rw [hEffI] at hx
    obtain ⟨y, _, rfl⟩ := H.mem_image.mp hx
    exact not_mem_rawPi_pair_empty_ks H hPi
  -- Reuse `dEnvModel_addInduct_nonRec1FieldType`? No — `M'` is the EXACT same map; finish directly!
  have hag : ∀ nm us, (env.constants nm).isNone = false → M' nm us = M nm us := fun nm us hc => by
    have h1 : nm ≠ I := fun h => by rw [h, hfI] at hc; cases hc
    have h2 : nm ≠ C := fun h => by rw [h, hfC] at hc; cases hc
    have h3 : nm ≠ I.mkRec := fun h => by rw [h, hfR] at hc; cases hc
    simp [M', h1, h2, h3]
  have hMI : ∀ us, M' I us = tyI := fun _ => by simp [M']
  have hMC : ∀ us, M' C us = ctorVal := fun _ => by simp [M', hneIC.symm]
  have hMR : ∀ us, M' I.mkRec us = recVal (us.getD 0 0) := fun _ => by
    simp [M', hneIR.symm, hneCR.symm]
  have hFInstL0 : ∀ ls, F.instL ls = F := fun ls => vExpr_instL_closed0_ks ls hFWf.1
  have hFEval : ∀ v ρ, dEval H M' v ρ F = Fv := fun v ρ => by
    have h0 : ∀ (e : VExpr), e.hasConst (fun n => (env.constants n).isNone) = false →
        ∀ v0 ρ0, dEval H M' v0 ρ0 e = dEval H M v0 ρ0 e := by
      intro e; induction e with
      | bvar _ | sort _ => intro _ _ _; rfl
      | const n _ =>
        intro hc v0 _; simp only [VExpr.hasConst] at hc
        simp only [dEval]; exact hag n _ hc
      | app _ _ ih1 ih2 =>
        intro hc v0 ρ0; simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hc
        simp only [dEval, ih1 hc.1, ih2 hc.2]
      | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
        intro hc v0 ρ0; simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hc
        simp only [dEval, ih1 hc.1]; congr 1; funext x; exact ih2 hc.2 v0 (x :: ρ0)
    rw [h0 F hFUses v ρ, dEval_closed0 H M v hFWf.2 ρ]
    exact dEval_levelWF H M hFWf.1 (fun _ hi => False.elim (Nat.not_lt_zero _ hi)) []
  have hFLift : ∀ n k, F.liftN n k = F := fun n k => vExpr_liftN_closed0_ks hFWf.2 n k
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
  have hCtorApp : ∀ x, H.mem x (effCar H Fv) → dApp H ctorVal x = tag0 x := fun x hx => by
    dsimp only [ctorVal]; rw [dApp_dLam H hx]
  have hRecApp : ∀ u mot min s,
      H.mem mot (effCar H (dPi H tyI fun _ => dSort H u)) →
      H.mem min (effCar H (dPi H Fv fun x => dApp H mot (tag0 x))) →
      H.mem s (effCar H tyI) →
      dApp H (dApp H (dApp H (recVal u) mot) min) s = dApp H min (H.snd s) :=
    fun u mot min s hm hmin hs => by
      dsimp only [recVal]; rw [dApp_dLam H hm, dApp_dLam H hmin, dApp_dLam H hs]
  let projE (sE : VExpr) : VExpr :=
    .app (.app (.app (.const I.mkRec [.succ .zero]) (.lam (.const I []) F)) (.lam F (.bvar 0))) sE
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
      VExpr.instList, hFInstL0, hFLift, projDf, projE]
  have hAllEq : decl.allDefEqs = [iotaDf, etaDf, projDf] := by
    have hKNone : decl.kDefEq? = none := rfl
    have hUNone : decl.unitEqDefEq? = none := by
      unfold VInductDecl.unitEqDefEq? VInductDecl.isUnitStruct; simp [decl]
    simp [VInductDecl.allDefEqs, hIotaEq, hEtaEq, hProjEq, hKNone, hUNone]
  have hProjEval : ∀ v ρ (sE : VExpr), H.mem (dEval H M' v ρ sE) (effCar H tyI) →
      dEval H M' v ρ (projE sE) = H.snd (dEval H M' v ρ sE) := fun v ρ sE hs => by
    have hSndMem : H.mem (H.snd (dEval H M' v ρ sE)) (effCar H Fv) := by
      rw [hEffI] at hs; obtain ⟨y, hy, hyEq⟩ := H.mem_image.mp hs; rw [← hyEq, H.snd_pair]; exact hy
    have hMotM : H.mem (dLam H tyI fun _ => Fv) (effCar H (dPi H tyI fun _ => dSort H 1)) := by
      rw [dSort_pos H H.inBound_one]; exact dLam_mem_dPi H fun _ _ => hFTyU1
    have hMinM : H.mem (dLam H Fv fun x => x)
        (effCar H (dPi H Fv fun x => dApp H (dLam H tyI fun _ => Fv) (tag0 x))) := by
      refine dLam_mem_dPi H fun x hx => ?_
      rw [dApp_dLam H (by rw [hEffI]; exact H.mem_image.mpr ⟨x, hx, rfl⟩)]; exact hx
    dsimp only [projE, dEval]
    simp only [hMR, hMI, hFEval, List.map_cons, List.map_nil, VLevel.eval, List.getD_cons_zero]
    rw [hRecApp 1 _ _ _ hMotM hMinM hs, dApp_dLam H hSndMem]
  have hEvalOld : ∀ (e : VExpr), e.hasConst (fun n => (env.constants n).isNone) = false →
      ∀ v0 ρ0, dEval H M' v0 ρ0 e = dEval H M v0 ρ0 e := by
    intro e; induction e with
    | bvar _ | sort _ => intro _ _ _; rfl
    | const n _ =>
      intro hc v0 _; simp only [VExpr.hasConst] at hc; simp only [dEval]; exact hag n _ hc
    | app _ _ ih1 ih2 =>
      intro hc v0 ρ0; simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hc
      simp only [dEval, ih1 hc.1, ih2 hc.2]
    | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
      intro hc v0 ρ0; simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hc
      simp only [dEval, ih1 hc.1]; congr 1; funext x; exact ih2 hc.2 v0 (x :: ρ0)
  refine ⟨M', ⟨?_, ?_⟩, ?_, hDepthI, hag⟩
  · intro nm ci us hc hl hok
    rw [hConstsEq] at hc
    by_cases hR : nm = I.mkRec
    · subst hR; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
      simp only [dEval, hMR, hMI, hMC, hFEval, List.map_nil, VLevel.eval,
        List.getD_cons_zero, List.getD_cons_succ]
      refine dLam_mem_dPi H fun mot hmot => ?_
      have hPiEq : (dPi H Fv fun x => dApp H mot (dApp H ctorVal x)) =
          (dPi H Fv fun x => dApp H mot (tag0 x)) :=
        dPi_congr H fun x hx => by rw [hCtorApp x hx]
      rw [hPiEq]
      refine dLam_mem_dPi H fun min hmin => dLam_mem_dPi H fun s hs => ?_
      have hs' := hs; rw [hEffI] at hs'; obtain ⟨y, hy, rfl⟩ := H.mem_image.mp hs'
      rw [H.snd_pair]; exact dApp_mem_dPi H hmin hy
    · simp only [hR, ↓reduceIte] at hc
      by_cases hC : nm = C
      · subst hC; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
        simp only [dEval, hMC, hMI, hFEval]
        exact dLam_mem_dPi H fun x hx => by rw [hEffI]; exact H.mem_image.mpr ⟨x, hx, rfl⟩
      · simp only [hC, ↓reduceIte] at hc
        by_cases hI : nm = I
        · subst hI; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
          simp only [dEval, hMI, VLevel.eval]
          rw [dSort_pos H H.inBound_one, effCar_dU H 1 H.inBound_one]
          exact H.mem_sep.mpr ⟨hTyIU1, hdtI,
            fun h => Bool.noConfusion ((dIsProp_dType H false 0 _ _).mp h),
            by dsimp only [tyI]; rw [dCar_dType]; exact hCarIU1⟩
        · simp only [hI, ↓reduceIte] at hc
          have hok0 : bud.okConst nm us := by
            simpa [addInductBudget, VInductDecl.indNames, decl, hI, hC, hR] using hok
          rw [hag nm us (by simp [hc]), hEvalOld _ (huses.1 nm ci hc)]
          exact hM.consts_ok nm ci us hc hl hok0
  · intro df us hd hl hok
    rcases hd with hdOld | hmem
    · rw [addInduct_prefix_defeqs] at hdOld
      have hnotIota : df ≠ iotaDf := fun h => by
        subst h; have hu := (huses.2 _ hdOld).1
        simp [iotaDf, VExpr.hasConst, hfI, hfC, hfR] at hu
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
      dsimp only
      rw [hEvalOld _ hu.1, hEvalOld _ hu.2.1, hEvalOld _ hu.2.2]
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
            rw [hCtorApp x hx, hRecApp (us.getD 0 0) mot min (tag0 x) hm hmin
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
  · intro I0 np ni nf nrecs curIdx hoc us1 recUs1 recUs2 ps1 ps2 idxs1 idxs2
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
        · rw [ite_eq_left hall] at hne; simp only [dApp] at hne; exact False.elim (hne rfl)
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

/-! ## 2. Parametric 4-Index `Prop` K-Target `NativeBinWp` (Declaration 7) & Decls 8..10 -/

@[expose] def vNameByteArrayW : VName := VName.mkStr1 "ByteArray"
@[expose] def vNameByteArrayMkW : VName := VName.mkStr2 "ByteArray" "mk"
@[expose] def vNameStringMkW : VName := VName.mkStr2 "String" "mk"
@[expose] def vNameNativeBinWpW : VName := VName.mkStr1 "NativeBinWp"
@[expose] def vNameNativeBinWpCtorW : VName := VName.mkStr2 "NativeBinWp" "mk_bv_unsat"
@[expose] def vNameEvalNativeBinRcW : VName := VName.mkStr1 "evalNativeBinRc"
@[expose] def vNameBvSolveRcW : VName := VName.mkStr1 "bvSolveRc"
@[expose] def vNameKissatUnsatOkW : VName := VName.mkStr1 "kissat_unsat_ok"

/-- Exact 4-index `Prop` K-target `VInductDecl` matching `bs_kissat`'s Declaration 7
(`NativeBinWp : String → ByteArray → ByteArray → UInt64 → Prop | mk_bv_unsat`). -/
@[expose] def vNativeBinWpDecl (eSym eB0 eB1 eWork : VExpr) : VInductDecl :=
  { uvars := 0, params := [], level := .zero, largeElim := true, isK := true
    types := [{ name := vNameNativeBinWpW
                indices := [.const vNameString [], .const vNameByteArrayW [],
                            .const vNameByteArrayW [], .const vNameUInt64W []]
                ctors := [{ name := vNameNativeBinWpCtorW
                            fields := [], fieldSorts := []
                            indices := [eSym, eB0, eB1, eWork] }] }] }

/-- O(1) `trNatLit` typing in `HasTypeB` (no unfolding of large `Nat`s!). -/
theorem trNatLit_hasTypeB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    (hZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hOkZ : bud.okConst vNameNatZero []) (hOkS : bud.okConst vNameNatSucc [])
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} :
    ∀ n : Nat, HasTypeB InBound bud env U v Γ (trNatLit n) (.const vNameNat [])
  | 0 => .constDF hZ rfl rfl (by simp) (by simp) .nil hOkZ
  | k + 1 => by
    have hSc : HasTypeB InBound bud env U v Γ vNatSucc
        (.forallE (.const vNameNat []) (.const vNameNat [])) :=
      .constDF hS rfl rfl (by simp) (by simp) .nil hOkS
    simpa [HasTypeB, trNatLit, VExpr.inst] using
      IsDefEqB.appDF hSc (trNatLit_hasTypeB hZ hS hOkZ hOkS k)

/-- O(1) `trNatLit` typing in 13-rule `env.HasType` (no unfolding of large `Nat`s!). -/
theorem trNatLit_hasType13 {env : Spec.VEnv}
    (hZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    {U : Nat} {Γ : List VExpr} :
    ∀ n : Nat, env.HasType U Γ (trNatLit n) (.const vNameNat [])
  | 0 => .constDF hZ rfl rfl (by simp) (by simp) .nil
  | k + 1 => by
    have hSc : env.HasType U Γ vNatSucc (.forallE (.const vNameNat []) (.const vNameNat [])) :=
      .constDF hS rfl rfl (by simp) (by simp) .nil
    simpa [VEnv.HasType, trNatLit, VExpr.inst] using
      VEnv.IsDefEq.appDF hSc (trNatLit_hasType13 hZ hS k)

/-- O(1) `hasConst` safety for `trNatLit n`. -/
theorem trNatLit_hasConst_false (p : VName → Bool) (hZ : p vNameNatZero = false)
    (hS : p vNameNatSucc = false) : ∀ n : Nat, (trNatLit n).hasConst p = false
  | 0 => hZ
  | k + 1 => by simp [trNatLit, vNatSucc, VExpr.hasConst, hS, trNatLit_hasConst_false p hZ hS k]

/-- O(1) `SynthClosed` proof for `vNativeBinWpDecl eSym eB0 eB1 eWork` (`0` `trNatLit` unfold!). -/
theorem vNativeBinWpDecl_synthClosed {eSym eB0 eB1 eWork : VExpr}
    (hS : eSym.WF 0 0) (h0 : eB0.WF 0 0) (h1 : eB1.WF 0 0) (hW : eWork.WF 0 0) :
    (vNativeBinWpDecl eSym eB0 eB1 eWork).SynthClosed := by
  have hwf1 : ∀ {e : VExpr}, e.WF 0 0 → ∀ U k, e.WF U k := fun he U k =>
    ⟨VExpr.levelWF_mono (Nat.zero_le U) he.1, VExpr.closedN_mono (Nat.zero_le k) he.2⟩
  have hIL : ∀ {e : VExpr}, e.LevelWF 0 → ∀ ls, e.instL ls = e := fun he ls =>
    vExpr_instL_closed0_ks ls he
  have hLN : ∀ {e : VExpr}, e.ClosedN 0 → ∀ n k, e.liftN n k = e := fun he n k =>
    vExpr_liftN_closed0_ks he n k
  have hNotNrs : (vNativeBinWpDecl eSym eB0 eB1 eWork).isNonRecStruct = false := by
    unfold VInductDecl.isNonRecStruct; simp [vNativeBinWpDecl]
  have hNotUnit : (vNativeBinWpDecl eSym eB0 eB1 eWork).isUnitStruct = false := by
    unfold VInductDecl.isUnitStruct; simp [vNativeBinWpDecl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro it hit; simp [vNativeBinWpDecl] at hit; subst hit
    simp [VInductDecl.indTypeExpr, vNativeBinWpDecl, VExpr.foralls, VExpr.WF, VExpr.LevelWF,
      VExpr.ClosedN, VLevel.WF]
  · intro it hit c hc; simp [vNativeBinWpDecl] at hit; subst hit; simp at hc; subst hc
    simp [VInductDecl.ctorTypeExpr, vNativeBinWpDecl, VInductDecl.indLvls, VInductDecl.numParams,
      VExpr.foralls, VExpr.apps, VExpr.bvars, VLevel.params, VExpr.WF, VExpr.LevelWF, VExpr.ClosedN,
      hS.1, hS.2, h0.1, h0.2, h1.1, h1.2, hW.1, hW.2]
  · intro d hd
    have hd0 : d = 0 := by simp [vNativeBinWpDecl] at hd; omega
    subst hd0
    have hS1 := fun k => (hwf1 hS 1 k).2; have h01 := fun k => (hwf1 h0 1 k).2
    have h11 := fun k => (hwf1 h1 1 k).2; have hW1 := fun k => (hwf1 hW 1 k).2
    simp [VInductDecl.recTypeExpr, vNativeBinWpDecl, VInductDecl.recUvars, VInductDecl.elimLevel,
      VInductDecl.motiveTele, VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.minorBase,
      VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.recFieldsOf,
      VInductDecl.recFieldsOf.go, VInductDecl.shiftRec, VInductDecl.indLvlsInRec,
      VInductDecl.numParams, VExpr.foralls, VExpr.apps, VExpr.bvars, VLevel.params, VExpr.liftN,
      VExpr.instL, hIL hS.1, hIL h0.1, hIL h1.1, hIL hW.1, hLN hS.2, hLN h0.2, hLN h1.2, hLN hW.2,
      VExpr.WF, VExpr.LevelWF, VExpr.ClosedN, VLevel.WF,
      (hwf1 hS 1 0).1, (hwf1 h0 1 0).1, (hwf1 h1 1 0).1, (hwf1 hW 1 0).1, hS1, h01, h11, hW1]
  · intro df hdf
    have hS1 := fun k => (hwf1 hS 1 k).2; have h01 := fun k => (hwf1 h0 1 k).2
    have h11 := fun k => (hwf1 h1 1 k).2; have hW1 := fun k => (hwf1 hW 1 k).2
    rw [VInductDecl.allDefEqs, VInductDecl.structEtaDefEq?, VInductDecl.projRedDefEqs,
      VInductDecl.unitEqDefEq?, hNotNrs, hNotUnit] at hdf
    simp only [Bool.false_and, Bool.not_false, ↓reduceIte, Option.toList_none, List.append_nil]
      at hdf
    simp [VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go, VInductDecl.allCtors,
      VInductDecl.allCtors.go, VInductDecl.kDefEq?, vNativeBinWpDecl] at hdf
    rcases hdf with rfl | rfl
    · simp [VInductDecl.mkIotaDefEq, VInductDecl.recUvars, VInductDecl.elimLevel,
        VInductDecl.motiveTele, VInductDecl.motiveBase, VInductDecl.minorTele,
        VInductDecl.minorBase, VInductDecl.allCtors, VInductDecl.allCtors.go,
        VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.shiftRec,
        VInductDecl.indLvlsInRec, VInductDecl.numParams, VExpr.lams, VExpr.foralls, VExpr.apps,
        VExpr.bvars, VLevel.params, VExpr.liftN, VExpr.instL,
        hIL hS.1, hIL h0.1, hIL h1.1, hIL hW.1, hLN hS.2, hLN h0.2, hLN h1.2, hLN hW.2,
        VExpr.WF, VExpr.LevelWF, VExpr.ClosedN, VLevel.WF,
        (hwf1 hS 1 0).1, (hwf1 h0 1 0).1, (hwf1 h1 1 0).1, (hwf1 hW 1 0).1, hS1, h01, h11, hW1]
    · simp [VInductDecl.recUvars, VInductDecl.elimLevel, VInductDecl.motiveBase,
        VInductDecl.minorBase, VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
        VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.numParams, VExpr.lams,
        VExpr.foralls, VExpr.apps, VExpr.bvars, VLevel.params, VExpr.instL,
        hIL hS.1, hIL h0.1, hIL h1.1, hIL hW.1, hLN hS.2, hLN h0.2, hLN h1.2, hLN hW.2,
        VExpr.WF, VExpr.LevelWF, VExpr.ClosedN, VLevel.WF,
        (hwf1 hS 1 0).1, (hwf1 h0 1 0).1, (hwf1 h1 1 0).1, (hwf1 hW 1 0).1, hS1, h01, h11, hW1]

theorem vNativeBinWpDecl_respectsStdHooks (eSym eB0 eB1 eWork : VExpr) :
    RespectsStdHooks (.induct (vNativeBinWpDecl eSym eB0 eB1 eWork)) :=
  respectsStdHooks_of_root_w (r := "NativeBinWp") (fun nm hnm => by
    simp only [declDeclaredNames, VInductDecl.allDeclaredNames, vNativeBinWpDecl, List.map_cons,
      List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl <;> rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- O(1) `VInductDecl.WF` & `InductWFB InBound7` for `vNativeBinWpDecl eSym eB0 eB1 eWork` on ANY
environment containing `String`, `ByteArray`, `UInt64`! -/
theorem vNativeBinWpDecl_wfb {bud : VBudget} {env : Spec.VEnv} {eSym eB0 eB1 eWork : VExpr}
    (hFresh : ∀ nm ∈ (vNativeBinWpDecl eSym eB0 eB1 eWork).allDeclaredNames,
      env.constants nm = none)
    (hStr : env.constants vNameString = some ⟨0, .sort (.succ .zero)⟩)
    (hBA : env.constants vNameByteArrayW = some ⟨0, .sort (.succ .zero)⟩)
    (hU64 : env.constants vNameUInt64W = some ⟨0, .sort (.succ .zero)⟩)
    (hOkStr : bud.okConst vNameString [])
    (hOkBA : bud.okConst vNameByteArrayW [])
    (hOkU64 : bud.okConst vNameUInt64W [])
    (hSymWf : eSym.WF 0 0) (hB0Wf : eB0.WF 0 0) (hB1Wf : eB1.WF 0 0) (hWorkWf : eWork.WF 0 0)
    (hSymNo : eSym.hasConst (fun n => [vNameNativeBinWpW].contains n) = false)
    (hB0No : eB0.hasConst (fun n => [vNameNativeBinWpW].contains n) = false)
    (hB1No : eB1.hasConst (fun n => [vNameNativeBinWpW].contains n) = false)
    (hWorkNo : eWork.hasConst (fun n => [vNameNativeBinWpW].contains n) = false)
    (hSymT13 : env.HasType 0 [] eSym (.const vNameString []))
    (hB0T13 : env.HasType 0 [] eB0 (.const vNameByteArrayW []))
    (hB1T13 : env.HasType 0 [] eB1 (.const vNameByteArrayW []))
    (hWorkT13 : env.HasType 0 [] eWork (.const vNameUInt64W []))
    (hSymTB : HasTypeB InBound7 bud env 0 (fun _ => 0) [] eSym (.const vNameString []))
    (hB0TB : HasTypeB InBound7 bud env 0 (fun _ => 0) [] eB0 (.const vNameByteArrayW []))
    (hB1TB : HasTypeB InBound7 bud env 0 (fun _ => 0) [] eB1 (.const vNameByteArrayW []))
    (hWorkTB : HasTypeB InBound7 bud env 0 (fun _ => 0) [] eWork (.const vNameUInt64W [])) :
    InductWFB InBound7 bud env (vNativeBinWpDecl eSym eB0 eB1 eWork) (fun _ => True) := by
  let decl := vNativeBinWpDecl eSym eB0 eB1 eWork
  have hLeAdd : env.LE (decl.addIndTypes env) := by
    have hFrI : env.constants vNameNativeBinWpW = none :=
      hFresh vNameNativeBinWpW (by simp [VInductDecl.allDeclaredNames, vNativeBinWpDecl])
    simpa [VInductDecl.addIndTypes, decl, vNativeBinWpDecl] using
      Spec.VEnv.le_addConstRaw (env := env) (name := vNameNativeBinWpW)
        (ci := ⟨0, decl.indTypeExpr (decl.types[0]'(by simp [decl, vNativeBinWpDecl]))⟩) hFrI
  have hBudLe : bud.LE (addIndTypesBudget bud decl (fun _ => True)) := by
    refine ⟨fun c us hok => ?_, fun _ _ h => h⟩
    dsimp only [addIndTypesBudget, VInductDecl.indNames, decl, vNativeBinWpDecl]
    by_cases hEq : c = vNameNativeBinWpW
    · subst hEq; simp
    · simp [hok]
  have hWf : decl.WF env :=
    { nonempty := by simp [decl, vNativeBinWpDecl]
    , level_wf := trivial
    , names_nodup := by
        simp only [VInductDecl.allDeclaredNames, decl, vNativeBinWpDecl, List.map_cons,
          List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
          List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨VName.mkStr1_ne_mkStr2 "NativeBinWp" "NativeBinWp" "mk_bv_unsat",
            VName.mkStr1_ne_mkStr2 "NativeBinWp" "NativeBinWp" "rec"⟩,
          VName.mkStr2_ne_of_snd_ne (by decide)⟩
    , names_fresh := hFresh
    , params_wf := .nil
    , indices_wf := fun it hit => by
        simp only [decl, vNativeBinWpDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
        subst hit
        exact .cons (.constDF hStr rfl rfl (by simp) (by simp) .nil)
          (.cons (.constDF hBA rfl rfl (by simp) (by simp) .nil)
            (.cons (.constDF hBA rfl rfl (by simp) (by simp) .nil)
              (.cons (.constDF hU64 rfl rfl (by simp) (by simp) .nil) .nil)))
    , ctors_wf := fun it hit c hc => by
        simp only [decl, vNativeBinWpDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
        subst hit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        refine ⟨.nil, fun idx hidx => ?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hidx
          rcases hidx with rfl | rfl | rfl | rfl
          · exact hSymNo
          · exact hB0No
          · exact hB1No
          · exact hWorkNo
        · exact .cons (by simpa [decl, vNativeBinWpDecl, VInductDecl.numParams, VExpr.instList,
              VExpr.bvars] using hSymT13.mono_env hLeAdd)
            (.cons (by simpa [decl, vNativeBinWpDecl, VInductDecl.numParams, VExpr.instList,
                VExpr.bvars, VExpr.inst] using hB0T13.mono_env hLeAdd)
              (.cons (by simpa [decl, vNativeBinWpDecl, VInductDecl.numParams, VExpr.instList,
                  VExpr.bvars, VExpr.inst] using hB1T13.mono_env hLeAdd)
                (.cons (by simpa [decl, vNativeBinWpDecl, VInductDecl.numParams, VExpr.instList,
                    VExpr.bvars, VExpr.inst] using hWorkT13.mono_env hLeAdd) .nil)))
    , largeElim_iff := ⟨fun _ => Or.inr (fun _ hi => nomatch hi), fun _ => rfl⟩
    , isK_iff := ⟨fun _ => ⟨fun _ => rfl, rfl⟩, fun _ => rfl⟩
    , synth_closed := vNativeBinWpDecl_synthClosed hSymWf hB0Wf hB1Wf hWorkWf }
  refine ⟨hWf, fun us hl _ => ?_⟩
  have hnil := List.eq_nil_of_length_eq_zero hl; subst hnil
  refine ⟨by simp [vNativeBinWpDecl, VLevel.eval, InBound7], .nil, fun it hit => ?_,
    fun it hit c hc => ?_⟩
  · simp only [vNativeBinWpDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    have hB1 : InBound7 (VLevel.eval (fun _ => 0) (.succ .zero)) := by simp [VLevel.eval, InBound7]
    exact .cons hB1 (.constDF hStr rfl rfl (by simp) (by simp) .nil hOkStr)
      (.cons hB1 (.constDF hBA rfl rfl (by simp) (by simp) .nil hOkBA)
        (.cons hB1 (.constDF hBA rfl rfl (by simp) (by simp) .nil hOkBA)
          (.cons hB1 (.constDF hU64 rfl rfl (by simp) (by simp) .nil hOkU64) .nil)))
  · simp only [vNativeBinWpDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
    exact ⟨.nil,
      .cons (by simpa [HasTypeB, decl, vNativeBinWpDecl, VInductDecl.numParams, VExpr.instList,
          VExpr.bvars] using hSymTB.mono_env hBudLe hLeAdd)
        (.cons (by simpa [HasTypeB, decl, vNativeBinWpDecl, VInductDecl.numParams, VExpr.instList,
            VExpr.bvars, VExpr.inst] using hB0TB.mono_env hBudLe hLeAdd)
          (.cons (by simpa [HasTypeB, decl, vNativeBinWpDecl, VInductDecl.numParams, VExpr.instList,
              VExpr.bvars, VExpr.inst] using hB1TB.mono_env hBudLe hLeAdd)
            (.cons (by simpa [HasTypeB, decl, vNativeBinWpDecl, VInductDecl.numParams,
                VExpr.instList, VExpr.bvars, VExpr.inst] using hWorkTB.mono_env hBudLe hLeAdd)
              .nil)))⟩

/-- Parametric `InductDefEqAllInv` for `vNativeBinWpDecl` (BOTH `iota` and `kDefEq`!) on ANY `env`
and ANY `oc` (`0` unfolding of `trNatLit`!). -/
theorem vNativeBinWpDecl_allInv {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {eSym eB0 eB1 eWork : VExpr}
    (hIB : InBoundWf InBound) (hcl : env.Closed)
    (hStr : env.constants vNameString = some ⟨0, .sort (.succ .zero)⟩)
    (hBA : env.constants vNameByteArrayW = some ⟨0, .sort (.succ .zero)⟩)
    (hU64 : env.constants vNameUInt64W = some ⟨0, .sort (.succ .zero)⟩)
    (hWp : env.constants vNameNativeBinWpW =
      some ⟨0, (vNativeBinWpDecl eSym eB0 eB1 eWork).indTypeExpr
        ((vNativeBinWpDecl eSym eB0 eB1 eWork).types[0]'(by simp [vNativeBinWpDecl]))⟩)
    (hWpC : env.constants vNameNativeBinWpCtorW =
      some ⟨0, (vNativeBinWpDecl eSym eB0 eB1 eWork).ctorTypeExpr
        ((vNativeBinWpDecl eSym eB0 eB1 eWork).types[0]'(by simp [vNativeBinWpDecl]))
        (((vNativeBinWpDecl eSym eB0 eB1 eWork).types[0]'(by simp [vNativeBinWpDecl])).ctors[0]'(by
          simp [vNativeBinWpDecl]))⟩)
    (hWpRec : env.constants vNameNativeBinWpW.mkRec =
      some ⟨1, (vNativeBinWpDecl eSym eB0 eB1 eWork).recTypeExpr 0
        ((vNativeBinWpDecl eSym eB0 eB1 eWork).types[0]'(by simp [vNativeBinWpDecl]))⟩)
    (hSymWf : eSym.WF 0 0) (hB0Wf : eB0.WF 0 0) (hB1Wf : eB1.WF 0 0) (hWorkWf : eWork.WF 0 0)
    (hSymT : ∀ v, HasTypeB InBound bud env 0 v [] eSym (.const vNameString []))
    (hB0T : ∀ v, HasTypeB InBound bud env 0 v [] eB0 (.const vNameByteArrayW []))
    (hB1T : ∀ v, HasTypeB InBound bud env 0 v [] eB1 (.const vNameByteArrayW []))
    (hWorkT : ∀ v, HasTypeB InBound bud env 0 v [] eWork (.const vNameUInt64W []))
    (hSymT13 : env.HasType 0 [] eSym (.const vNameString []))
    (hB0T13 : env.HasType 0 [] eB0 (.const vNameByteArrayW []))
    (hB1T13 : env.HasType 0 [] eB1 (.const vNameByteArrayW []))
    (hWorkT13 : env.HasType 0 [] eWork (.const vNameUInt64W []))
    (hOk : ∀ df uE, df ∈ (vNativeBinWpDecl eSym eB0 eB1 eWork).allDefEqs → bud.okDefEq df [uE] →
      InBound (uE + 1) ∧
      bud.okConst vNameString [] ∧ bud.okConst vNameByteArrayW [] ∧
      bud.okConst vNameUInt64W [] ∧ bud.okConst vNameNativeBinWpW [] ∧
      bud.okConst vNameNativeBinWpCtorW [] ∧ bud.okConst vNameNativeBinWpW.mkRec [uE]) :
    InductDefEqAllInv InBound bud env oc (vNativeBinWpDecl eSym eB0 eB1 eWork) := by
  let decl := vNativeBinWpDecl eSym eB0 eB1 eWork
  have hIL : ∀ {e : VExpr}, e.LevelWF 0 → ∀ ls, e.instL ls = e := fun he ls =>
    vExpr_instL_closed0_ks ls he
  have hLN : ∀ {e : VExpr}, e.ClosedN 0 → ∀ n k, e.liftN n k = e := fun he n k =>
    vExpr_liftN_closed0_ks he n k
  have hIN : ∀ {e : VExpr}, e.ClosedN 0 → ∀ a k, e.inst a k = e := fun he a k =>
    vExpr_inst_closed0_ks he a k
  have hNotNrs : decl.isNonRecStruct = false := by
    unfold VInductDecl.isNonRecStruct; simp [decl, vNativeBinWpDecl]
  have hNotUnit : decl.isUnitStruct = false := by
    unfold VInductDecl.isUnitStruct; simp [decl, vNativeBinWpDecl]
  let eS := VExpr.const vNameString []
  let eB := VExpr.const vNameByteArrayW []
  let eU := VExpr.const vNameUInt64W []
  let eW := VExpr.const vNameNativeBinWpW []
  let wpApp4 := VExpr.app (.app (.app (.app eW (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)
  let motTy : VExpr := .forallE eS (.forallE eB (.forallE eB (.forallE eU
    (.forallE wpApp4 (.sort (.param 0))))))
  let minTy : VExpr := .app (.app (.app (.app (.app (.bvar 0) eSym) eB0) eB1) eWork)
    (.const vNameNativeBinWpCtorW [])
  let majorTy : VExpr := .app (.app (.app (.app eW eSym) eB0) eB1) eWork
  let it := decl.types[0]'(by simp [decl, vNativeBinWpDecl])
  let c := it.ctors[0]'(by simp [it, decl, vNativeBinWpDecl])
  let dfI := decl.mkIotaDefEq 0 0 it c
  let dfK : VDefEq :=
    ⟨1, .lam motTy (.lam minTy (.lam majorTy
          (.app (.app (.app (.app (.app (.app (.app (.const vNameNativeBinWpW.mkRec [.param 0])
            (.bvar 2)) (.bvar 1)) eSym) eB0) eB1) eWork) (.bvar 0)))),
        .lam motTy (.lam minTy (.lam majorTy (.bvar 1))),
        .forallE motTy (.forallE minTy (.forallE majorTy
          (.app (.app (.app (.app (.app (.bvar 2) eSym) eB0) eB1) eWork) (.bvar 0))))⟩
  have hAll : decl.allDefEqs = [dfI, dfK] := by
    rw [VInductDecl.allDefEqs, VInductDecl.structEtaDefEq?, VInductDecl.projRedDefEqs,
      VInductDecl.unitEqDefEq?, hNotNrs, hNotUnit]
    simp [VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go,
      VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.kDefEq?,
      decl, vNativeBinWpDecl, dfI, dfK, it, c, VInductDecl.recUvars,
      VInductDecl.elimLevel, VInductDecl.motiveBase,
      VInductDecl.minorBase, VInductDecl.recFieldsOf,
      VInductDecl.recFieldsOf.go, VInductDecl.shiftRec, VInductDecl.indLvlsInRec,
      VInductDecl.numParams, VExpr.lams, VExpr.foralls, VExpr.apps, VExpr.bvars, VLevel.params,
      VExpr.instL, hIL hSymWf.1, hIL hB0Wf.1, hIL hB1Wf.1, hIL hWorkWf.1,
      hLN hSymWf.2, hLN hB0Wf.2, hLN hB1Wf.2, hLN hWorkWf.2, motTy, minTy, majorTy, wpApp4,
      eS, eB, eU, eW]
  have hDfI : dfI.uvars = 1 ∧
      dfI.lhs = .lam motTy (.lam minTy
        (.app (.app (.app (.app (.app (.app (.app (.const vNameNativeBinWpW.mkRec [.param 0])
          (.bvar 1)) (.bvar 0)) eSym) eB0) eB1) eWork) (.const vNameNativeBinWpCtorW []))) ∧
      dfI.rhs = .lam motTy (.lam minTy (.bvar 0)) := by
    refine ⟨rfl, ?_, ?_⟩ <;>
    simp [dfI, it, c, decl, vNativeBinWpDecl, VInductDecl.mkIotaDefEq, VInductDecl.recUvars,
      VInductDecl.elimLevel, VInductDecl.motiveTele, VInductDecl.motiveBase,
      VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.allCtors, VInductDecl.allCtors.go,
      VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.shiftRec,
      VInductDecl.indLvlsInRec, VInductDecl.numParams, VExpr.lams, VExpr.foralls, VExpr.apps,
      VExpr.bvars, VLevel.params, VExpr.liftN, VExpr.instL, hIL hSymWf.1, hIL hB0Wf.1, hIL hB1Wf.1,
      hIL hWorkWf.1, hLN hSymWf.2, hLN hB0Wf.2, hLN hB1Wf.2, hLN hWorkWf.2,
      motTy, minTy, wpApp4, eS, eB, eU, eW]
  have hRecTy : (decl.recTypeExpr 0 it).instL [.param 0] =
      .forallE motTy (.forallE minTy (.forallE eS (.forallE eB (.forallE eB (.forallE eU
        (.forallE wpApp4 (.app (.app (.app (.app (.app (.bvar 6) (.bvar 4)) (.bvar 3))
          (.bvar 2)) (.bvar 1)) (.bvar 0)))))))) := by
    simp [decl, it, vNativeBinWpDecl, VInductDecl.recTypeExpr, VInductDecl.elimLevel,
      VInductDecl.motiveTele, VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.minorBase,
      VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.recFieldsOf,
      VInductDecl.recFieldsOf.go, VInductDecl.shiftRec, VInductDecl.indLvlsInRec,
      VInductDecl.numParams, VExpr.foralls, VExpr.apps, VExpr.bvars, VLevel.params, VExpr.liftN,
      VExpr.instL, VLevel.inst, hIL hSymWf.1, hIL hB0Wf.1, hIL hB1Wf.1, hIL hWorkWf.1,
      hLN hSymWf.2, hLN hB0Wf.2, hLN hB1Wf.2, hLN hWorkWf.2, motTy, minTy, wpApp4, eS, eB, eU, eW]
  have hBuild : ∀ {IB : Nat → Prop} {b : VBudget} (hIB0 : InBoundWf IB) (uE : Nat),
      let v : Nat → Nat := fun i => ([uE]).getD i 0
      IB (uE + 1) →
      b.okConst vNameString [] → b.okConst vNameByteArrayW [] →
      b.okConst vNameUInt64W [] → b.okConst vNameNativeBinWpW [] →
      b.okConst vNameNativeBinWpCtorW [] → b.okConst vNameNativeBinWpW.mkRec [uE] →
      HasTypeB IB b env 0 v [] eSym eS → HasTypeB IB b env 0 v [] eB0 eB →
      HasTypeB IB b env 0 v [] eB1 eB → HasTypeB IB b env 0 v [] eWork eU →
      ∃ uM : VLevel, IB (uM.eval v) ∧
        HasTypeB IB b env 1 v [] motTy (.sort uM) ∧
        (∃ B1, HasTypeB IB b env 1 v [motTy]
          (.lam minTy (.app (.app (.app (.app (.app (.app (.app
            (.const vNameNativeBinWpW.mkRec [.param 0]) (.bvar 1)) (.bvar 0)) eSym) eB0) eB1)
            eWork) (.const vNameNativeBinWpCtorW []))) B1) ∧
        (∃ B2, HasTypeB IB b env 1 v [motTy] (.lam minTy (.bvar 0)) B2) ∧
        (∃ B3, HasTypeB IB b env 1 v [motTy]
          (.lam minTy (.lam majorTy
            (.app (.app (.app (.app (.app (.app (.app (.const vNameNativeBinWpW.mkRec [.param 0])
              (.bvar 2)) (.bvar 1)) eSym) eB0) eB1) eWork) (.bvar 0)))) B3) ∧
        (∃ B4, HasTypeB IB b env 1 v [motTy] (.lam minTy (.lam majorTy (.bvar 1))) B4) := by
    intro IB b hIB0 uE v hBuE1 hOkS hOkB hOkU hOkW hOkC hOkR hST hB0 hB1 hWT
    have hB0l : IB (VLevel.eval v .zero) := hIB0.1
    have hB1l : IB (VLevel.eval v (.succ .zero)) := hIB0.2.1
    have hBuE : IB (VLevel.eval v (.param 0)) := hIB0.2.2 (Nat.le_succ uE) hBuE1
    have hBuE1' : IB (VLevel.eval v (.succ (.param 0))) := by simpa [v, VLevel.eval] using hBuE1
    have hSTc : ∀ Γ, HasTypeB IB b env 1 v Γ eS (.sort (.succ .zero)) := fun _ =>
      .constDF hStr rfl rfl (by simp) (by simp) .nil hOkS
    have hBTc : ∀ Γ, HasTypeB IB b env 1 v Γ eB (.sort (.succ .zero)) := fun _ =>
      .constDF hBA rfl rfl (by simp) (by simp) .nil hOkB
    have hUTc : ∀ Γ, HasTypeB IB b env 1 v Γ eU (.sort (.succ .zero)) := fun _ =>
      .constDF hU64 rfl rfl (by simp) (by simp) .nil hOkU
    have hWpTc : ∀ Γ, HasTypeB IB b env 1 v Γ eW
        (.forallE eS (.forallE eB (.forallE eB (.forallE eU (.sort .zero))))) := fun _ =>
      .constDF hWp rfl rfl (by simp) (by simp) .nil hOkW
    have hWpCTc : ∀ Γ, HasTypeB IB b env 1 v Γ (.const vNameNativeBinWpCtorW [])
        (.app (.app (.app (.app eW eSym) eB0) eB1) eWork) := fun _ => by
      simpa [HasTypeB, VInductDecl.ctorTypeExpr, decl, it, c, vNativeBinWpDecl, VInductDecl.indLvls,
        VInductDecl.numParams, VExpr.foralls, VExpr.apps, VExpr.bvars, VLevel.params, VExpr.instL,
        hIL hSymWf.1, hIL hB0Wf.1, hIL hB1Wf.1, hIL hWorkWf.1, eW] using
        IsDefEqB.constDF (InBound := IB) (bud := b) (env := env) (U := 1) (v := v)
          hWpC rfl rfl (by simp) (by simp) .nil hOkC
    have hLift0 : ∀ {e A} (hWf : e.WF 0 0) (hClA : A.ClosedN 0)
        (h : HasTypeB IB b env 0 v [] e A) (Γ : List VExpr), HasTypeB IB b env 1 v Γ e A := by
      intro e A hWf hClA h Γ
      have h1 : HasTypeB IB b env 1 v [] e A := isDefEqB_mono_u_ks (Nat.zero_le 1) h
      have h2 := IsDefEqB.liftN hcl (CtxLift.zero (Δ := Γ) rfl) h1
      simpa [HasTypeB, List.append_nil, hLN hWf.2, hLN hClA] using h2
    have hSymG : ∀ Γ, HasTypeB IB b env 1 v Γ eSym eS := fun Γ =>
      hLift0 hSymWf (by simp [eS, VExpr.ClosedN]) hST Γ
    have hB0G : ∀ Γ, HasTypeB IB b env 1 v Γ eB0 eB := fun Γ =>
      hLift0 hB0Wf (by simp [eB, VExpr.ClosedN]) hB0 Γ
    have hB1G : ∀ Γ, HasTypeB IB b env 1 v Γ eB1 eB := fun Γ =>
      hLift0 hB1Wf (by simp [eB, VExpr.ClosedN]) hB1 Γ
    have hWorkG : ∀ Γ, HasTypeB IB b env 1 v Γ eWork eU := fun Γ =>
      hLift0 hWorkWf (by simp [eU, VExpr.ClosedN]) hWT Γ
    have hWpApp4T : ∀ Γ0, HasTypeB IB b env 1 v (eU :: eB :: eB :: eS :: Γ0) wpApp4 (.sort .zero) :=
      fun Γ0 => by
      let Γ4 := eU :: eB :: eB :: eS :: Γ0
      have hb3 : HasTypeB IB b env 1 v Γ4 (.bvar 3) eS := by
        have hl : VLookup Γ4 3 (eS.liftN 4 0) := .succ (.succ (.succ .zero))
        simpa [HasTypeB, eS, VExpr.liftN] using
          IsDefEqB.bvar (InBound := IB) (bud := b) (env := env) (U := 1) (v := v) hl
      have hb2 : HasTypeB IB b env 1 v Γ4 (.bvar 2) eB := by
        have hl : VLookup Γ4 2 (eB.liftN 3 0) := .succ (.succ .zero)
        simpa [HasTypeB, eB, VExpr.liftN] using
          IsDefEqB.bvar (InBound := IB) (bud := b) (env := env) (U := 1) (v := v) hl
      have hb1 : HasTypeB IB b env 1 v Γ4 (.bvar 1) eB := by
        have hl : VLookup Γ4 1 (eB.liftN 2 0) := .succ .zero
        simpa [HasTypeB, eB, VExpr.liftN] using
          IsDefEqB.bvar (InBound := IB) (bud := b) (env := env) (U := 1) (v := v) hl
      have hb0 : HasTypeB IB b env 1 v Γ4 (.bvar 0) eU := by
        have hl : VLookup Γ4 0 (eU.liftN 1 0) := .zero
        simpa [HasTypeB, eU, VExpr.liftN] using
          IsDefEqB.bvar (InBound := IB) (bud := b) (env := env) (U := 1) (v := v) hl
      have h1 := IsDefEqB.appDF (hWpTc Γ4) hb3
      have h2 := IsDefEqB.appDF (by simpa [HasTypeB, VExpr.inst, eB, eU] using h1) hb2
      have h3 := IsDefEqB.appDF (by simpa [HasTypeB, VExpr.inst, eB, eU] using h2) hb1
      have h4 := IsDefEqB.appDF (by simpa [HasTypeB, VExpr.inst, eU] using h3) hb0
      simpa [HasTypeB, VExpr.inst, wpApp4] using h4
    have hIm0 : ∀ (l : VLevel), IB (l.eval v) → IB ((VLevel.imax .zero l).eval v) := fun l hl => by
      dsimp only [VLevel.eval]; split
      · exact hIB0.1
      · exact hl
    have hIm1 : ∀ (l : VLevel), IB (l.eval v) → IB ((VLevel.imax (.succ .zero) l).eval v) :=
      fun l hl => by
        dsimp only [VLevel.eval]; split
        · exact hIB0.1
        · next hne => exact hIB0.2.2 (Nat.max_le.mpr ⟨by omega, Nat.le_refl _⟩) hl
    have hMotSort : HasTypeB IB b env 1 v [] motTy
        (.sort (.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
          (.imax (.succ .zero) (.imax .zero (.succ (.param 0)))))))) :=
      .forallEDF hB1l (hIm1 _ (hIm1 _ (hIm1 _ (hIm0 _ hBuE1')))) (hSTc _)
        (.forallEDF hB1l (hIm1 _ (hIm1 _ (hIm0 _ hBuE1'))) (hBTc _)
          (.forallEDF hB1l (hIm1 _ (hIm0 _ hBuE1')) (hBTc _)
            (.forallEDF hB1l (hIm0 _ hBuE1') (hUTc _)
              (.forallEDF hB0l hBuE1' (hWpApp4T _)
                (.sortDF (by simp [VLevel.WF]) (by simp [VLevel.WF]) (fun _ => rfl) hBuE1')))))
    have hMotB : IB ((VLevel.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
        (.imax (.succ .zero) (.imax .zero (.succ (.param 0))))))).eval v) :=
      hIm1 _ (hIm1 _ (hIm1 _ (hIm1 _ (hIm0 _ hBuE1'))))
    have hMinTyT : HasTypeB IB b env 1 v [motTy] minTy (.sort (.param 0)) := by
      have hm0 : HasTypeB IB b env 1 v [motTy] (.bvar 0) motTy := by
        have hlm : motTy.liftN 1 0 = motTy := by
          simp [motTy, wpApp4, eS, eB, eU, eW, VExpr.liftN]
        simpa [HasTypeB, hlm] using
          IsDefEqB.bvar (InBound := IB) (bud := b) (env := env) (U := 1) (v := v)
            (Γ := [motTy]) .zero
      have h1 := IsDefEqB.appDF hm0 (hSymG _)
      have h2 := IsDefEqB.appDF (by
        simpa [HasTypeB, VExpr.inst, wpApp4, eS, eB, eU, eW, hLN hSymWf.2] using h1) (hB0G _)
      have h3 := IsDefEqB.appDF (by
        simpa [HasTypeB, VExpr.inst, wpApp4, eS, eB, eU, eW, hLN hSymWf.2, hLN hB0Wf.2,
          hIN hSymWf.2] using h2) (hB1G _)
      have h4 := IsDefEqB.appDF (by
        simpa [HasTypeB, VExpr.inst, wpApp4, eS, eB, eU, eW, hLN hSymWf.2, hLN hB0Wf.2,
          hLN hB1Wf.2, hIN hSymWf.2, hIN hB0Wf.2] using h3) (hWorkG _)
      have h5 := IsDefEqB.appDF (by
        simpa [HasTypeB, VExpr.inst, wpApp4, eS, eB, eU, eW, hLN hSymWf.2, hLN hB0Wf.2,
          hLN hB1Wf.2, hLN hWorkWf.2, hIN hSymWf.2, hIN hB0Wf.2, hIN hB1Wf.2] using h4) (hWpCTc _)
      simpa [HasTypeB, VExpr.inst, minTy] using h5
    have hRecG : ∀ Γ, HasTypeB IB b env 1 v Γ (.const vNameNativeBinWpW.mkRec [.param 0])
        (.forallE motTy (.forallE minTy (.forallE eS (.forallE eB (.forallE eB (.forallE eU
          (.forallE wpApp4 (.app (.app (.app (.app (.app (.bvar 6) (.bvar 4)) (.bvar 3))
            (.bvar 2)) (.bvar 1)) (.bvar 0))))))))) := fun Γ => by
      have h0 := IsDefEqB.constDF (InBound := IB) (bud := b) (env := env) (U := 1) (v := v)
        (Γ := Γ) (ls1 := [.param 0]) (ls2 := [.param 0]) hWpRec rfl rfl (by simp [VLevel.WF])
        (by simp [VLevel.WF]) (VLevel.listEquiv_refl _) (by simpa [v, VLevel.eval] using hOkR)
      rwa [hRecTy] at h0
    have hMotLift : ∀ n k, motTy.liftN n k = motTy := fun n k => by
      simp [motTy, wpApp4, eS, eB, eU, eW, VExpr.liftN]
    have hMinLift : ∀ n k, minTy.liftN n (k + 1) = minTy := fun n k => by
      simp [minTy, VExpr.liftN, hLN hSymWf.2, hLN hB0Wf.2, hLN hB1Wf.2, hLN hWorkWf.2]
    have hIotaL : ∃ B1, HasTypeB IB b env 1 v [motTy]
        (.lam minTy (.app (.app (.app (.app (.app (.app (.app
          (.const vNameNativeBinWpW.mkRec [.param 0]) (.bvar 1)) (.bvar 0)) eSym) eB0) eB1)
          eWork) (.const vNameNativeBinWpCtorW []))) B1 := by
      let Γ2 := [minTy, motTy]
      have hm1 : HasTypeB IB b env 1 v Γ2 (.bvar 1) motTy := by
        simpa [HasTypeB, hMotLift] using
          IsDefEqB.bvar (InBound := IB) (bud := b) (env := env) (U := 1) (v := v)
            (Γ := Γ2) (.succ .zero)
      have hmn0 : HasTypeB IB b env 1 v Γ2 (.bvar 0) (minTy.liftN 1 0) :=
        .bvar .zero
      have h1 := IsDefEqB.appDF (hRecG Γ2) hm1
      have hminInst : minTy.inst (.bvar 1) 0 = minTy.liftN 1 0 := by
        simp [minTy, VExpr.inst, VExpr.liftN, hIN hSymWf.2, hIN hB0Wf.2, hIN hB1Wf.2,
          hIN hWorkWf.2, hLN hSymWf.2, hLN hB0Wf.2, hLN hB1Wf.2, hLN hWorkWf.2]
      have h2 := IsDefEqB.appDF (by
        simpa [HasTypeB, VExpr.inst, hminInst, eS, eB, eU, eW, wpApp4] using h1) hmn0
      have h3 := IsDefEqB.appDF (by simpa [HasTypeB, VExpr.inst, eS, eB, eU, eW, wpApp4] using h2)
        (hSymG Γ2)
      have h4 := IsDefEqB.appDF (by
        simpa [HasTypeB, VExpr.inst, eS, eB, eU, eW, wpApp4, hLN hSymWf.2] using h3) (hB0G Γ2)
      have h5 := IsDefEqB.appDF (by
        simpa [HasTypeB, VExpr.inst, eS, eB, eU, eW, wpApp4, hLN hSymWf.2, hLN hB0Wf.2,
          hIN hSymWf.2] using h4) (hB1G Γ2)
      have h6 := IsDefEqB.appDF (by
        simpa [HasTypeB, VExpr.inst, eS, eB, eU, eW, wpApp4, hLN hSymWf.2, hLN hB0Wf.2,
          hLN hB1Wf.2, hIN hSymWf.2, hIN hB0Wf.2] using h5) (hWorkG Γ2)
      have h7 := IsDefEqB.appDF (by
        simpa [HasTypeB, VExpr.inst, eS, eB, eU, eW, wpApp4, hLN hSymWf.2, hLN hB0Wf.2,
          hLN hB1Wf.2, hLN hWorkWf.2, hIN hSymWf.2, hIN hB0Wf.2, hIN hB1Wf.2] using h6)
        (hWpCTc Γ2)
      exact ⟨_, .lamDF hBuE hMinTyT h7⟩
    have hIotaR : ∃ B2, HasTypeB IB b env 1 v [motTy] (.lam minTy (.bvar 0)) B2 :=
      ⟨_, .lamDF hBuE hMinTyT (.bvar .zero)⟩
    have hMajorT : ∀ Γ, HasTypeB IB b env 1 v Γ majorTy (.sort .zero) := fun Γ => by
      have h1 := IsDefEqB.appDF (hWpTc Γ) (hSymG Γ)
      have h2 := IsDefEqB.appDF (by simpa [HasTypeB, VExpr.inst, eB, eU] using h1) (hB0G Γ)
      have h3 := IsDefEqB.appDF (by simpa [HasTypeB, VExpr.inst, eB, eU] using h2) (hB1G Γ)
      have h4 := IsDefEqB.appDF (by simpa [HasTypeB, VExpr.inst, eU] using h3) (hWorkG Γ)
      simpa [HasTypeB, VExpr.inst, majorTy] using h4
    have hKL : ∃ B3, HasTypeB IB b env 1 v [motTy]
        (.lam minTy (.lam majorTy
          (.app (.app (.app (.app (.app (.app (.app (.const vNameNativeBinWpW.mkRec [.param 0])
            (.bvar 2)) (.bvar 1)) eSym) eB0) eB1) eWork) (.bvar 0)))) B3 := by
      let Γ3 := [majorTy, minTy, motTy]
      have hm2 : HasTypeB IB b env 1 v Γ3 (.bvar 2) motTy := by
        have hl : VLookup Γ3 2 (motTy.liftN 3 0) :=
          (VLookup.iff_getElem? Γ3 2 _).mpr ⟨motTy, rfl, rfl⟩
        simpa [HasTypeB, hMotLift] using
          IsDefEqB.bvar (InBound := IB) (bud := b) (env := env) (U := 1) (v := v) hl
      have hmn1 : HasTypeB IB b env 1 v Γ3 (.bvar 1) (minTy.liftN 2 0) :=
        .bvar ((VLookup.iff_getElem? Γ3 1 _).mpr ⟨minTy, rfl, rfl⟩)
      have hmj0 : HasTypeB IB b env 1 v Γ3 (.bvar 0) majorTy := by
        have hl : VLookup Γ3 0 (majorTy.liftN 1 0) := .zero
        simpa [HasTypeB, majorTy, eW, VExpr.liftN, hLN hSymWf.2, hLN hB0Wf.2, hLN hB1Wf.2,
          hLN hWorkWf.2] using
          IsDefEqB.bvar (InBound := IB) (bud := b) (env := env) (U := 1) (v := v) hl
      have h1 := IsDefEqB.appDF (hRecG Γ3) hm2
      have hminInst2 : minTy.inst (.bvar 2) 0 = minTy.liftN 2 0 := by
        simp [minTy, VExpr.inst, VExpr.liftN, hIN hSymWf.2, hIN hB0Wf.2, hIN hB1Wf.2,
          hIN hWorkWf.2, hLN hSymWf.2, hLN hB0Wf.2, hLN hB1Wf.2, hLN hWorkWf.2]
      have h2 := IsDefEqB.appDF (by
        simpa [HasTypeB, VExpr.inst, hminInst2, eS, eB, eU, eW, wpApp4] using h1) hmn1
      have h3 := IsDefEqB.appDF (by simpa [HasTypeB, VExpr.inst, eS, eB, eU, eW, wpApp4] using h2)
        (hSymG Γ3)
      have h4 := IsDefEqB.appDF (by
        simpa [HasTypeB, VExpr.inst, eS, eB, eU, eW, wpApp4, hLN hSymWf.2] using h3) (hB0G Γ3)
      have h5 := IsDefEqB.appDF (by
        simpa [HasTypeB, VExpr.inst, eS, eB, eU, eW, wpApp4, hLN hSymWf.2, hLN hB0Wf.2,
          hIN hSymWf.2] using h4) (hB1G Γ3)
      have h6 := IsDefEqB.appDF (by
        simpa [HasTypeB, VExpr.inst, eS, eB, eU, eW, wpApp4, hLN hSymWf.2, hLN hB0Wf.2,
          hLN hB1Wf.2, hIN hSymWf.2, hIN hB0Wf.2] using h5) (hWorkG Γ3)
      have h7 := IsDefEqB.appDF (by
        simpa [HasTypeB, VExpr.inst, eS, eB, eU, eW, wpApp4, majorTy, hLN hSymWf.2, hLN hB0Wf.2,
          hLN hB1Wf.2, hLN hWorkWf.2, hIN hSymWf.2, hIN hB0Wf.2, hIN hB1Wf.2] using h6) hmj0
      exact ⟨_, .lamDF hBuE hMinTyT (.lamDF hB0l (hMajorT _) h7)⟩
    have hKR : ∃ B4, HasTypeB IB b env 1 v [motTy] (.lam minTy (.lam majorTy (.bvar 1))) B4 :=
      ⟨_, .lamDF hBuE hMinTyT (.lamDF hB0l (hMajorT _) (.bvar (.succ .zero)))⟩
    exact ⟨_, hMotB, hMotSort, hIotaL, hIotaR, hKL, hKR⟩
  refine ⟨fun df us hmem hl hok => ?_, fun df hmem => ?_⟩
  · rw [hAll] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · rw [hDfI.1] at hl
      match us, hl with
      | [uE], _ =>
        obtain ⟨hBuE1, h1, h2, h3, h4, h5, h6⟩ :=
          hOk _ uE (by rw [hAll]; exact List.mem_cons_self) hok
        obtain ⟨uM, hBM, hMot, ⟨B1, hB1⟩, ⟨B2, hB2⟩, _, _⟩ :=
          hBuild hIB uE hBuE1 h1 h2 h3 h4 h5 h6 (hSymT _) (hB0T _) (hB1T _) (hWorkT _)
        refine ⟨⟨fun _ _ h => (by rw [hDfI.2.1] at h; cases h),
          fun _ _ h => (by rw [hDfI.2.2] at h; cases h)⟩,
          ⟨fun _ _ h => (by rw [hDfI.2.1] at h; cases h),
          fun _ _ h => (by rw [hDfI.2.2] at h; cases h)⟩,
          ⟨fun _ _ h => (by rw [hDfI.2.1] at h; cases h),
          fun _ _ h => (by rw [hDfI.2.2] at h; cases h)⟩,
          ⟨fun _ h => (by rw [hDfI.2.1] at h; cases h),
          fun _ h => (by rw [hDfI.2.2] at h; cases h)⟩,
          ⟨fun A b h => by
            rw [hDfI.2.1] at h; injection h with h1 h2; subst h1; subst h2
            exact ⟨uM, B1, hBM, isDefEqB_to_castB hMot, isDefEqB_to_castB hB1⟩,
           fun A b h => by
            rw [hDfI.2.2] at h; injection h with h1 h2; subst h1; subst h2
            exact ⟨uM, B2, hBM, isDefEqB_to_castB hMot, isDefEqB_to_castB hB2⟩⟩⟩
    · match us, hl with
      | [uE], _ =>
        obtain ⟨hBuE1, h1, h2, h3, h4, h5, h6⟩ :=
          hOk _ uE (by rw [hAll]; exact List.mem_cons_of_mem _ List.mem_cons_self) hok
        obtain ⟨uM, hBM, hMot, _, _, ⟨B3, hB3⟩, ⟨B4, hB4⟩⟩ :=
          hBuild hIB uE hBuE1 h1 h2 h3 h4 h5 h6 (hSymT _) (hB0T _) (hB1T _) (hWorkT _)
        refine ⟨⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩,
          ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩,
          ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩,
          ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩,
          ⟨fun A b h => by
            injection h with h1 h2; subst h1; subst h2
            exact ⟨uM, B3, hBM, isDefEqB_to_castB hMot, isDefEqB_to_castB hB3⟩,
           fun A b h => by
            injection h with h1 h2; subst h1; subst h2
            exact ⟨uM, B4, hBM, isDefEqB_to_castB hMot, isDefEqB_to_castB hB4⟩⟩⟩
  · have hIBt : InBoundWf (fun _ => True) := ⟨trivial, trivial, fun _ _ => trivial⟩
    obtain ⟨uM, _, hMot, ⟨B1, hB1⟩, ⟨B2, hB2⟩, ⟨B3, hB3⟩, ⟨B4, hB4⟩⟩ :=
      hBuild (IB := fun _ => True) (b := VBudget.top) hIBt 0 trivial trivial trivial trivial
        trivial trivial trivial
        (isDefEq_to_isDefEqB_unbounded hSymT13) (isDefEq_to_isDefEqB_unbounded hB0T13)
        (isDefEq_to_isDefEqB_unbounded hB1T13) (isDefEq_to_isDefEqB_unbounded hWorkT13)
    rw [hAll] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨fun A b h => by
        rw [hDfI.2.1] at h; injection h with h1 h2; subst h1; subst h2
        exact ⟨B1, isDefEqB_to_isDefEq13 hB1⟩,
       fun A b h => by
        rw [hDfI.2.2] at h; injection h with h1 h2; subst h1; subst h2
        exact ⟨B2, isDefEqB_to_isDefEq13 hB2⟩⟩
    · exact ⟨fun A b h => by
        injection h with h1 h2; subst h1; subst h2
        exact ⟨B3, isDefEqB_to_isDefEq13 hB3⟩,
       fun A b h => by
        injection h with h1 h2; subst h1; subst h2
        exact ⟨B4, isDefEqB_to_isDefEq13 hB4⟩⟩

/-! ## 3. Exact `bs_kissat` Decls 8..10 (`evalNativeBinRc`, `bvSolveRc`, `kissat_unsat_ok`) -/

/-- Exact `VExpr` type of `evalNativeBinRc` (Declaration 8 of `bs_kissat`). -/
@[expose] def vEvalNativeBinRcTy : VExpr :=
  let eS := VExpr.const vNameString []
  let eB := VExpr.const vNameByteArrayW []
  let eU := VExpr.const vNameUInt64W []
  let wp4 := VExpr.app (.app (.app (.app (.const vNameNativeBinWpW []) (.bvar 3)) (.bvar 2))
    (.bvar 1)) (.bvar 0)
  .forallE eS (.forallE eB (.forallE eB (.forallE eU (.forallE wp4 eU))))

/-- Exact `VExpr` body of `evalNativeBinRc` (`stubRet = 20` for `bs_kissat_cic`, `0` for raw). -/
@[expose] def vEvalNativeBinRcVal (stubRet : Nat) : VExpr :=
  let eS := VExpr.const vNameString []
  let eB := VExpr.const vNameByteArrayW []
  let eU := VExpr.const vNameUInt64W []
  let wp4 := VExpr.app (.app (.app (.app (.const vNameNativeBinWpW []) (.bvar 3)) (.bvar 2))
    (.bvar 1)) (.bvar 0)
  .lam eS (.lam eB (.lam eB (.lam eU (.lam wp4 (trNatLit stubRet)))))

/-- Exact `VExpr` type of `bvSolveRc` (Declaration 9 of `bs_kissat`). -/
@[expose] def vBvSolveRcTy (eSym : VExpr) : VExpr :=
  let eB := VExpr.const vNameByteArrayW []
  let eU := VExpr.const vNameUInt64W []
  let wp3 := VExpr.app (.app (.app (.app (.const vNameNativeBinWpW []) eSym) (.bvar 2))
    (.bvar 1)) (.bvar 0)
  .forallE eB (.forallE eB (.forallE eU (.forallE wp3 eU)))

/-- Exact `VExpr` body of `bvSolveRc` (Declaration 9 of `bs_kissat`). -/
@[expose] def vBvSolveRcVal (eSym : VExpr) : VExpr :=
  let eB := VExpr.const vNameByteArrayW []
  let eU := VExpr.const vNameUInt64W []
  let wp3 := VExpr.app (.app (.app (.app (.const vNameNativeBinWpW []) eSym) (.bvar 2))
    (.bvar 1)) (.bvar 0)
  let body := VExpr.app (.app (.app (.app (.app (.const vNameEvalNativeBinRcW []) eSym)
    (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)
  .lam eB (.lam eB (.lam eU (.lam wp3 body)))

/-- Exact `VExpr` type of `kissat_unsat_ok` (Declaration 10 of `bs_kissat`). -/
@[expose] def vKissatUnsatOkTy (eSym eB0 eB1 eWork : VExpr) (claimRet : Nat) : VExpr :=
  let eU := VExpr.const vNameUInt64W []
  let eCall := VExpr.app (.app (.app (.app (.app (.const vNameEvalNativeBinRcW []) eSym) eB0) eB1)
    eWork) (.const vNameNativeBinWpCtorW [])
  .app (.app (.app (.const vNameEq [.succ .zero]) eU) eCall) (trNatLit claimRet)

/-- Exact `VExpr` proof of `kissat_unsat_ok` (`Eq.refl.{1} UInt64 claimRet`). -/
@[expose] def vKissatUnsatOkVal (claimRet : Nat) : VExpr :=
  .app (.app (.const vNameEqRefl [.succ .zero]) (.const vNameUInt64W [])) (trNatLit claimRet)

/-- O(1) `HasTypeB InBound7` typing of Declaration 8 (`evalNativeBinRc`). -/
theorem vEvalNativeBinRc_hasTypeB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    (hIB : InBoundWf InBound)
    (hStr : env.constants vNameString = some ⟨0, .sort (.succ .zero)⟩)
    (hBA : env.constants vNameByteArrayW = some ⟨0, .sort (.succ .zero)⟩)
    (hU64 : env.constants vNameUInt64W = some ⟨0, .sort (.succ .zero)⟩)
    (hU64Df : env.defeqs vUInt64DfW) (hOkU64Df : bud.okDefEq vUInt64DfW [])
    (hZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hWp : env.constants vNameNativeBinWpW =
      some ⟨0, .forallE (.const vNameString []) (.forallE (.const vNameByteArrayW [])
        (.forallE (.const vNameByteArrayW []) (.forallE (.const vNameUInt64W []) (.sort .zero))))⟩)
    (hOkStr : bud.okConst vNameString []) (hOkBA : bud.okConst vNameByteArrayW [])
    (hOkU64 : bud.okConst vNameUInt64W []) (hOkZ : bud.okConst vNameNatZero [])
    (hOkS : bud.okConst vNameNatSucc []) (hOkWp : bud.okConst vNameNativeBinWpW [])
    (stubRet : Nat) {v : Nat → Nat} :
    HasTypeB InBound bud env 0 v [] (vEvalNativeBinRcVal stubRet) vEvalNativeBinRcTy := by
  have hB0 : InBound (VLevel.eval v .zero) := hIB.1
  have hB1 : InBound (VLevel.eval v (.succ .zero)) := hIB.2.1
  have hST : ∀ Γ, HasTypeB InBound bud env 0 v Γ (.const vNameString []) (.sort (.succ .zero)) :=
    fun _ => .constDF hStr rfl rfl (by simp) (by simp) .nil hOkStr
  have hBT : ∀ Γ, HasTypeB InBound bud env 0 v Γ (.const vNameByteArrayW [])
      (.sort (.succ .zero)) := fun _ => .constDF hBA rfl rfl (by simp) (by simp) .nil hOkBA
  have hUT : ∀ Γ, HasTypeB InBound bud env 0 v Γ (.const vNameUInt64W [])
      (.sort (.succ .zero)) := fun _ => .constDF hU64 rfl rfl (by simp) (by simp) .nil hOkU64
  have hWpT : ∀ Γ, HasTypeB InBound bud env 0 v Γ (.const vNameNativeBinWpW [])
      (.forallE (.const vNameString []) (.forallE (.const vNameByteArrayW [])
        (.forallE (.const vNameByteArrayW []) (.forallE (.const vNameUInt64W [])
          (.sort .zero))))) := fun _ => .constDF hWp rfl rfl (by simp) (by simp) .nil hOkWp
  let eS := VExpr.const vNameString []
  let eB := VExpr.const vNameByteArrayW []
  let eU := VExpr.const vNameUInt64W []
  let eW := VExpr.const vNameNativeBinWpW []
  let wp4 := VExpr.app (.app (.app (.app eW (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)
  have hWp4T : HasTypeB InBound bud env 0 v [eU, eB, eB, eS] wp4 (.sort .zero) := by
    let Γ4 := [eU, eB, eB, eS]
    have hb3 : HasTypeB InBound bud env 0 v Γ4 (.bvar 3) eS := by
      have hl : VLookup Γ4 3 (eS.liftN 4 0) := .succ (.succ (.succ .zero))
      simpa [HasTypeB, eS, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 0) (v := v) hl
    have hb2 : HasTypeB InBound bud env 0 v Γ4 (.bvar 2) eB := by
      have hl : VLookup Γ4 2 (eB.liftN 3 0) := .succ (.succ .zero)
      simpa [HasTypeB, eB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 0) (v := v) hl
    have hb1 : HasTypeB InBound bud env 0 v Γ4 (.bvar 1) eB := by
      have hl : VLookup Γ4 1 (eB.liftN 2 0) := .succ .zero
      simpa [HasTypeB, eB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 0) (v := v) hl
    have hb0 : HasTypeB InBound bud env 0 v Γ4 (.bvar 0) eU := by
      have hl : VLookup Γ4 0 (eU.liftN 1 0) := .zero
      simpa [HasTypeB, eU, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 0) (v := v) hl
    have h1 := IsDefEqB.appDF (hWpT Γ4) hb3
    have h2 := IsDefEqB.appDF (by simpa [HasTypeB, VExpr.inst, eB, eU] using h1) hb2
    have h3 := IsDefEqB.appDF (by simpa [HasTypeB, VExpr.inst, eB, eU] using h2) hb1
    have h4 := IsDefEqB.appDF (by simpa [HasTypeB, VExpr.inst, eU] using h3) hb0
    simpa [HasTypeB, VExpr.inst, wp4] using h4
  have hRetN : HasTypeB InBound bud env 0 v [wp4, eU, eB, eB, eS] (trNatLit stubRet)
      (.const vNameNat []) := trNatLit_hasTypeB hZ hS hOkZ hOkS stubRet
  have hU64Eq : IsDefEqB InBound bud env 0 v [wp4, eU, eB, eB, eS]
      (.const vNameNat []) eU (.sort (.succ .zero)) := by
    have h0 : IsDefEqB InBound bud env 0 v [wp4, eU, eB, eB, eS]
        eU (.const vNameNat []) (.sort (.succ .zero)) := by
      simpa [vUInt64DfW, VExpr.instL, VLevel.inst, eU] using
        IsDefEqB.extra (InBound := InBound) (bud := bud) (env := env) (U := 0) (v := v)
          (Γ := [wp4, eU, eB, eB, eS]) (ls := []) hU64Df rfl (by simp) hOkU64Df
    exact .symm h0
  exact .lamDF hB1 (hST _) (.lamDF hB1 (hBT _) (.lamDF hB1 (hBT _)
    (.lamDF hB1 (hUT _) (.lamDF hB0 hWp4T (.defeq hB1 hU64Eq hRetN)))))

/-- O(1) `HasTypeB InBound7` typing of Declaration 9 (`bvSolveRc`). -/
theorem vBvSolveRc_hasTypeB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    (hIB : InBoundWf InBound) (hcl : env.Closed)
    (hBA : env.constants vNameByteArrayW = some ⟨0, .sort (.succ .zero)⟩)
    (hU64 : env.constants vNameUInt64W = some ⟨0, .sort (.succ .zero)⟩)
    (hWp : env.constants vNameNativeBinWpW =
      some ⟨0, .forallE (.const vNameString []) (.forallE (.const vNameByteArrayW [])
        (.forallE (.const vNameByteArrayW []) (.forallE (.const vNameUInt64W []) (.sort .zero))))⟩)
    (hEv : env.constants vNameEvalNativeBinRcW = some ⟨0, vEvalNativeBinRcTy⟩)
    (hOkBA : bud.okConst vNameByteArrayW []) (hOkU64 : bud.okConst vNameUInt64W [])
    (hOkWp : bud.okConst vNameNativeBinWpW []) (hOkEv : bud.okConst vNameEvalNativeBinRcW [])
    {eSym : VExpr} (hSymWf : eSym.WF 0 0) {v : Nat → Nat}
    (hSymT : HasTypeB InBound bud env 0 v [] eSym (.const vNameString [])) :
    HasTypeB InBound bud env 0 v [] (vBvSolveRcVal eSym) (vBvSolveRcTy eSym) := by
  have hB0 : InBound (VLevel.eval v .zero) := hIB.1
  have hB1 : InBound (VLevel.eval v (.succ .zero)) := hIB.2.1
  have hLN : ∀ n k, eSym.liftN n k = eSym := fun n k => vExpr_liftN_closed0_ks hSymWf.2 n k
  have hIN : ∀ a k, eSym.inst a k = eSym := fun a k => vExpr_inst_closed0_ks hSymWf.2 a k
  have hBT : ∀ Γ, HasTypeB InBound bud env 0 v Γ (.const vNameByteArrayW [])
      (.sort (.succ .zero)) := fun _ => .constDF hBA rfl rfl (by simp) (by simp) .nil hOkBA
  have hUT : ∀ Γ, HasTypeB InBound bud env 0 v Γ (.const vNameUInt64W [])
      (.sort (.succ .zero)) := fun _ => .constDF hU64 rfl rfl (by simp) (by simp) .nil hOkU64
  have hSymG : ∀ Γ, HasTypeB InBound bud env 0 v Γ eSym (.const vNameString []) := fun Γ => by
    have h := IsDefEqB.liftN hcl (CtxLift.zero (Δ := Γ) rfl) hSymT
    simpa [HasTypeB, List.append_nil, hLN, VExpr.liftN] using h
  let eS := VExpr.const vNameString []
  let eB := VExpr.const vNameByteArrayW []
  let eU := VExpr.const vNameUInt64W []
  let eW := VExpr.const vNameNativeBinWpW []
  let wp3 := VExpr.app (.app (.app (.app eW eSym) (.bvar 2)) (.bvar 1)) (.bvar 0)
  have hWp3T : HasTypeB InBound bud env 0 v [eU, eB, eB] wp3 (.sort .zero) := by
    let Γ3 := [eU, eB, eB]
    have hWpT : HasTypeB InBound bud env 0 v Γ3 eW
        (.forallE eS (.forallE eB (.forallE eB (.forallE eU (.sort .zero))))) :=
      .constDF hWp rfl rfl (by simp) (by simp) .nil hOkWp
    have hb2 : HasTypeB InBound bud env 0 v Γ3 (.bvar 2) eB := by
      have hl : VLookup Γ3 2 (eB.liftN 3 0) := .succ (.succ .zero)
      simpa [HasTypeB, eB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 0) (v := v) hl
    have hb1 : HasTypeB InBound bud env 0 v Γ3 (.bvar 1) eB := by
      have hl : VLookup Γ3 1 (eB.liftN 2 0) := .succ .zero
      simpa [HasTypeB, eB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 0) (v := v) hl
    have hb0 : HasTypeB InBound bud env 0 v Γ3 (.bvar 0) eU := by
      have hl : VLookup Γ3 0 (eU.liftN 1 0) := .zero
      simpa [HasTypeB, eU, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 0) (v := v) hl
    have h1 := IsDefEqB.appDF hWpT (hSymG _)
    have h2 := IsDefEqB.appDF (by simpa [HasTypeB, VExpr.inst, eB, eU] using h1) hb2
    have h3 := IsDefEqB.appDF (by simpa [HasTypeB, VExpr.inst, eB, eU] using h2) hb1
    have h4 := IsDefEqB.appDF (by simpa [HasTypeB, VExpr.inst, eU] using h3) hb0
    simpa [HasTypeB, VExpr.inst, wp3] using h4
  let Γ4 := [wp3, eU, eB, eB]
  have hBodyT : HasTypeB InBound bud env 0 v Γ4
      (.app (.app (.app (.app (.app (.const vNameEvalNativeBinRcW []) eSym) (.bvar 3)) (.bvar 2))
        (.bvar 1)) (.bvar 0)) eU := by
    have hEvT : HasTypeB InBound bud env 0 v Γ4 (.const vNameEvalNativeBinRcW [])
        vEvalNativeBinRcTy := by
      simpa [HasTypeB, vEvalNativeBinRcTy, VExpr.instL] using
        IsDefEqB.constDF (InBound := InBound) (bud := bud) (env := env) (U := 0) (v := v)
          (Γ := Γ4) hEv rfl rfl (by simp) (by simp) .nil hOkEv
    have hb3 : HasTypeB InBound bud env 0 v Γ4 (.bvar 3) eB := by
      have hl : VLookup Γ4 3 (eB.liftN 4 0) := .succ (.succ (.succ .zero))
      simpa [HasTypeB, eB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 0) (v := v) hl
    have hb2 : HasTypeB InBound bud env 0 v Γ4 (.bvar 2) eB := by
      have hl : VLookup Γ4 2 (eB.liftN 3 0) := .succ (.succ .zero)
      simpa [HasTypeB, eB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 0) (v := v) hl
    have hb1 : HasTypeB InBound bud env 0 v Γ4 (.bvar 1) eU := by
      have hl : VLookup Γ4 1 (eU.liftN 2 0) := .succ .zero
      simpa [HasTypeB, eU, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 0) (v := v) hl
    have hb0 : HasTypeB InBound bud env 0 v Γ4 (.bvar 0) (wp3.liftN 1 0) := .bvar .zero
    have h1 := IsDefEqB.appDF hEvT (hSymG Γ4)
    have h2 := IsDefEqB.appDF (by
      simpa [HasTypeB, vEvalNativeBinRcTy, VExpr.inst, eS, eB, eU, eW, hLN] using h1) hb3
    have h3 := IsDefEqB.appDF (by
      simpa [HasTypeB, VExpr.inst, eB, eU, eW, hLN, hIN] using h2) hb2
    have h4 := IsDefEqB.appDF (by
      simpa [HasTypeB, VExpr.inst, eU, eW, hLN, hIN] using h3) hb1
    have h5 := IsDefEqB.appDF (by
      simpa [HasTypeB, VExpr.inst, eU, eW, hLN, hIN, wp3, VExpr.liftN] using h4)
      (by simpa [HasTypeB, wp3, eW, VExpr.liftN, hLN] using hb0)
    simpa [HasTypeB, VExpr.inst, eU] using h5
  exact .lamDF hB1 (hBT _) (.lamDF hB1 (hBT _) (.lamDF hB1 (hUT _) (.lamDF hB0 hWp3T hBodyT)))

/-- O(1) `HasTypeCastB` typing of Declaration 10 (`kissat_unsat_ok : Eq UInt64 (evalNativeBinRc
eSym eB0 eB1 eWork mk_bv_unsat) stubRet := Eq.refl UInt64 stubRet`) via delta + 5-step beta! -/
theorem vKissatUnsatOk_hasTypeCastB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hIB : InBoundWf InBound) (hcl : env.Closed)
    (hcur : ∀ {I0 np ni nf nrecs curIdx}, oc I0 np ni nf nrecs curIdx → curIdx < nf)
    (hStr : env.constants vNameString = some ⟨0, .sort (.succ .zero)⟩)
    (hBA : env.constants vNameByteArrayW = some ⟨0, .sort (.succ .zero)⟩)
    (hU64 : env.constants vNameUInt64W = some ⟨0, .sort (.succ .zero)⟩)
    (hU64Df : env.defeqs vUInt64DfW) (hOkU64Df : bud.okDefEq vUInt64DfW [])
    (hZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    (hEqR : env.constants vNameEqRefl = some ⟨1, vEqReflType⟩)
    (hWp : env.constants vNameNativeBinWpW =
      some ⟨0, .forallE (.const vNameString []) (.forallE (.const vNameByteArrayW [])
        (.forallE (.const vNameByteArrayW []) (.forallE (.const vNameUInt64W []) (.sort .zero))))⟩)
    {eSym eB0 eB1 eWork : VExpr} {stubRet : Nat}
    (hWpC : env.constants vNameNativeBinWpCtorW =
      some ⟨0, .app (.app (.app (.app (.const vNameNativeBinWpW []) eSym) eB0) eB1) eWork⟩)
    (hOkStr : bud.okConst vNameString []) (hOkBA : bud.okConst vNameByteArrayW [])
    (hOkU64 : bud.okConst vNameUInt64W []) (hOkZ : bud.okConst vNameNatZero [])
    (hOkS : bud.okConst vNameNatSucc []) (hOkEq : bud.okConst vNameEq [1])
    (hOkEqR : bud.okConst vNameEqRefl [1]) (hOkWp : bud.okConst vNameNativeBinWpW [])
    (hOkWpC : bud.okConst vNameNativeBinWpCtorW [])
    (hEvDf : env.defeqs ⟨0, .const vNameEvalNativeBinRcW [], vEvalNativeBinRcVal stubRet,
      vEvalNativeBinRcTy⟩)
    (hOkEvDf : bud.okDefEq ⟨0, .const vNameEvalNativeBinRcW [], vEvalNativeBinRcVal stubRet,
      vEvalNativeBinRcTy⟩ [])
    (hSymWf : eSym.WF 0 0) (hB0Wf : eB0.WF 0 0) (hB1Wf : eB1.WF 0 0) (hWorkWf : eWork.WF 0 0)
    {v : Nat → Nat}
    (hSymT : HasTypeCastB InBound bud env oc 0 v [] eSym (.const vNameString []))
    (hB0T : HasTypeCastB InBound bud env oc 0 v [] eB0 (.const vNameByteArrayW []))
    (hB1T : HasTypeCastB InBound bud env oc 0 v [] eB1 (.const vNameByteArrayW []))
    (hWorkT : HasTypeCastB InBound bud env oc 0 v [] eWork (.const vNameUInt64W [])) :
    HasTypeCastB InBound bud env oc 0 v [] (vKissatUnsatOkVal stubRet)
      (vKissatUnsatOkTy eSym eB0 eB1 eWork stubRet) := by
  have hB0 : InBound (VLevel.eval v .zero) := hIB.1
  have hB1 : InBound (VLevel.eval v (.succ .zero)) := hIB.2.1
  let eS := VExpr.const vNameString []
  let eB := VExpr.const vNameByteArrayW []
  let eU := VExpr.const vNameUInt64W []
  let eW := VExpr.const vNameNativeBinWpW []
  let wp4 := VExpr.app (.app (.app (.app eW (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)
  have hST : ∀ Γ, HasTypeCastB InBound bud env oc 0 v Γ eS (.sort (.succ .zero)) := fun _ =>
    .constDF hStr rfl rfl (by simp) (by simp) .nil hOkStr
  have hBT : ∀ Γ, HasTypeCastB InBound bud env oc 0 v Γ eB (.sort (.succ .zero)) := fun _ =>
    .constDF hBA rfl rfl (by simp) (by simp) .nil hOkBA
  have hUT : ∀ Γ, HasTypeCastB InBound bud env oc 0 v Γ eU (.sort (.succ .zero)) := fun _ =>
    .constDF hU64 rfl rfl (by simp) (by simp) .nil hOkU64
  have hWpT : ∀ Γ, HasTypeCastB InBound bud env oc 0 v Γ eW
      (.forallE eS (.forallE eB (.forallE eB (.forallE eU (.sort .zero))))) := fun _ =>
    .constDF hWp rfl rfl (by simp) (by simp) .nil hOkWp
  have hWpCT : HasTypeCastB InBound bud env oc 0 v [] (.const vNameNativeBinWpCtorW [])
      (.app (.app (.app (.app eW eSym) eB0) eB1) eWork) := by
    have hIL := fun {e : VExpr} (hw : e.LevelWF 0) => vExpr_instL_closed0_ks [] hw
    simpa [HasTypeCastB, VExpr.instL, hIL hSymWf.1, hIL hB0Wf.1, hIL hB1Wf.1, hIL hWorkWf.1, eW]
      using IsDefEqCastB.constDF (InBound := InBound) (bud := bud) (oneCtor := oc) (U := 0) (v := v)
        (Γ := []) hWpC rfl rfl (by simp) (by simp) .nil hOkWpC
  have hRetU : ∀ Γ, HasTypeCastB InBound bud env oc 0 v Γ (trNatLit stubRet) eU := fun Γ => by
    have hN := isDefEqB_to_castB (oneCtor := oc) (trNatLit_hasTypeB (InBound := InBound)
      (bud := bud) (env := env) hZ hS hOkZ hOkS (U := 0) (v := v) (Γ := Γ) stubRet)
    have hEqU : IsDefEqCastB InBound bud env oc 0 v Γ (.const vNameNat []) eU
        (.sort (.succ .zero)) := .symm (by
      simpa [vUInt64DfW, VExpr.instL, VLevel.inst, eU] using
        IsDefEqCastB.extra (InBound := InBound) (bud := bud) (env := env) (oneCtor := oc)
          (U := 0) (v := v) (Γ := Γ) (ls := []) hU64Df rfl (by simp) hOkU64Df)
    exact .defeq hB1 hEqU hN
  have hEvValT : HasTypeCastB InBound bud env oc 0 v [] (vEvalNativeBinRcVal stubRet)
      vEvalNativeBinRcTy :=
    isDefEqB_to_castB (vEvalNativeBinRc_hasTypeB hIB hStr hBA hU64 hU64Df hOkU64Df hZ hS hWp
      hOkStr hOkBA hOkU64 hOkZ hOkS hOkWp stubRet)
  have hDelta : IsDefEqCastB InBound bud env oc 0 v []
      (.const vNameEvalNativeBinRcW []) (vEvalNativeBinRcVal stubRet) vEvalNativeBinRcTy := by
    simpa [vEvalNativeBinRcTy, vEvalNativeBinRcVal, VExpr.instL,
      vExpr_instL_closed0_ks [] (trNatLit_wf 0 0 stubRet).1] using
      IsDefEqCastB.extra (InBound := InBound) (bud := bud) (env := env) (oneCtor := oc) (U := 0)
        (v := v) (Γ := []) (ls := []) hEvDf rfl (by simp) hOkEvDf
  have hLN := fun {e : VExpr} (hc : e.ClosedN 0) n k => vExpr_liftN_closed0_ks hc n k
  have hIN := fun {e : VExpr} (hc : e.ClosedN 0) a k => vExpr_inst_closed0_ks hc a k
  have hClRet : (trNatLit stubRet).ClosedN 0 := (trNatLit_wf 0 0 stubRet).2
  -- 5-step beta reduction of `vEvalNativeBinRcVal stubRet eSym eB0 eB1 eWork mk_bv_unsat`:
  have hApp5 : IsDefEqCastB InBound bud env oc 0 v []
      (.app (.app (.app (.app (.app (.const vNameEvalNativeBinRcW []) eSym) eB0) eB1) eWork)
        (.const vNameNativeBinWpCtorW []))
      (.app (.app (.app (.app (.app (vEvalNativeBinRcVal stubRet) eSym) eB0) eB1) eWork)
        (.const vNameNativeBinWpCtorW [])) eU := by
    have h1 := IsDefEqCastB.appDF hDelta hSymT
    have h2 := IsDefEqCastB.appDF (by
      simpa [vEvalNativeBinRcTy, VExpr.inst, eS, eB, eU, eW, hLN hSymWf.2] using h1) hB0T
    have h3 := IsDefEqCastB.appDF (by
      simpa [VExpr.inst, eB, eU, eW, hLN hSymWf.2, hLN hB0Wf.2, hIN hSymWf.2] using h2) hB1T
    have h4 := IsDefEqCastB.appDF (by
      simpa [VExpr.inst, eU, eW, hLN hSymWf.2, hLN hB0Wf.2, hLN hB1Wf.2, hIN hSymWf.2,
        hIN hB0Wf.2] using h3) hWorkT
    have h5 := IsDefEqCastB.appDF (by
      simpa [VExpr.inst, eU, eW, hLN hSymWf.2, hLN hB0Wf.2, hLN hB1Wf.2, hLN hWorkWf.2,
        hIN hSymWf.2, hIN hB0Wf.2, hIN hB1Wf.2] using h4) hWpCT
    simpa [VExpr.inst, eU] using h5
  have hWp4T : HasTypeCastB InBound bud env oc 0 v [eU, eB, eB, eS] wp4 (.sort .zero) := by
    let Γ4 := [eU, eB, eB, eS]
    have hb3 : HasTypeCastB InBound bud env oc 0 v Γ4 (.bvar 3) eS := by
      have hl : VLookup Γ4 3 (eS.liftN 4 0) := .succ (.succ (.succ .zero))
      simpa [HasTypeCastB, eS, VExpr.liftN] using
        IsDefEqCastB.bvar (InBound := InBound) (bud := bud) (env := env) (oneCtor := oc) (U := 0)
          (v := v) hl
    have hb2 : HasTypeCastB InBound bud env oc 0 v Γ4 (.bvar 2) eB := by
      have hl : VLookup Γ4 2 (eB.liftN 3 0) := .succ (.succ .zero)
      simpa [HasTypeCastB, eB, VExpr.liftN] using
        IsDefEqCastB.bvar (InBound := InBound) (bud := bud) (env := env) (oneCtor := oc) (U := 0)
          (v := v) hl
    have hb1 : HasTypeCastB InBound bud env oc 0 v Γ4 (.bvar 1) eB := by
      have hl : VLookup Γ4 1 (eB.liftN 2 0) := .succ .zero
      simpa [HasTypeCastB, eB, VExpr.liftN] using
        IsDefEqCastB.bvar (InBound := InBound) (bud := bud) (env := env) (oneCtor := oc) (U := 0)
          (v := v) hl
    have hb0 : HasTypeCastB InBound bud env oc 0 v Γ4 (.bvar 0) eU := by
      have hl : VLookup Γ4 0 (eU.liftN 1 0) := .zero
      simpa [HasTypeCastB, eU, VExpr.liftN] using
        IsDefEqCastB.bvar (InBound := InBound) (bud := bud) (env := env) (oneCtor := oc) (U := 0)
          (v := v) hl
    have h1 := IsDefEqCastB.appDF (hWpT Γ4) hb3
    have h2 := IsDefEqCastB.appDF (by simpa [HasTypeCastB, VExpr.inst, eB, eU] using h1) hb2
    have h3 := IsDefEqCastB.appDF (by simpa [HasTypeCastB, VExpr.inst, eB, eU] using h2) hb1
    have h4 := IsDefEqCastB.appDF (by simpa [HasTypeCastB, VExpr.inst, eU] using h3) hb0
    simpa [HasTypeCastB, VExpr.inst, wp4] using h4
  have hL4 : HasTypeCastB InBound bud env oc 0 v [eS]
      (.lam eB (.lam eB (.lam eU (.lam wp4 (trNatLit stubRet)))))
      (.forallE eB (.forallE eB (.forallE eU (.forallE wp4 eU)))) :=
    .lamDF hB1 (hBT _) (.lamDF hB1 (hBT _) (.lamDF hB1 (hUT _) (.lamDF hB0 hWp4T (hRetU _))))
  have hBeta1 := IsDefEqCastB.beta hB1 (hST []) hL4 hSymT
  have hSymL : ∀ Γ, HasTypeCastB InBound bud env oc 0 v Γ eSym eS := fun Γ =>
    hasTypeCastB_lift_closed0 hcl hcur hSymT trivial
  have hB0L : ∀ Γ, HasTypeCastB InBound bud env oc 0 v Γ eB0 eB := fun Γ =>
    hasTypeCastB_lift_closed0 hcl hcur hB0T trivial
  have hB1L : ∀ Γ, HasTypeCastB InBound bud env oc 0 v Γ eB1 eB := fun Γ =>
    hasTypeCastB_lift_closed0 hcl hcur hB1T trivial
  let wp3 := VExpr.app (.app (.app (.app eW eSym) (.bvar 2)) (.bvar 1)) (.bvar 0)
  let wp2 := VExpr.app (.app (.app (.app eW eSym) eB0) (.bvar 1)) (.bvar 0)
  let wp1 := VExpr.app (.app (.app (.app eW eSym) eB0) eB1) (.bvar 0)
  let wp0 := VExpr.app (.app (.app (.app eW eSym) eB0) eB1) eWork
  have hWp3T : HasTypeCastB InBound bud env oc 0 v [eU, eB, eB] wp3 (.sort .zero) := by
    let Γ3 := [eU, eB, eB]
    have hb2 : HasTypeCastB InBound bud env oc 0 v Γ3 (.bvar 2) eB := by
      have hl : VLookup Γ3 2 (eB.liftN 3 0) := .succ (.succ .zero)
      simpa [HasTypeCastB, eB, VExpr.liftN] using
        IsDefEqCastB.bvar (InBound := InBound) (bud := bud) (env := env) (oneCtor := oc) (U := 0)
          (v := v) hl
    have hb1 : HasTypeCastB InBound bud env oc 0 v Γ3 (.bvar 1) eB := by
      have hl : VLookup Γ3 1 (eB.liftN 2 0) := .succ .zero
      simpa [HasTypeCastB, eB, VExpr.liftN] using
        IsDefEqCastB.bvar (InBound := InBound) (bud := bud) (env := env) (oneCtor := oc) (U := 0)
          (v := v) hl
    have hb0 : HasTypeCastB InBound bud env oc 0 v Γ3 (.bvar 0) eU := by
      have hl : VLookup Γ3 0 (eU.liftN 1 0) := .zero
      simpa [HasTypeCastB, eU, VExpr.liftN] using
        IsDefEqCastB.bvar (InBound := InBound) (bud := bud) (env := env) (oneCtor := oc) (U := 0)
          (v := v) hl
    have h1 := IsDefEqCastB.appDF (hWpT Γ3) (hSymL _)
    have h2 := IsDefEqCastB.appDF (by simpa [HasTypeCastB, VExpr.inst, eB, eU] using h1) hb2
    have h3 := IsDefEqCastB.appDF (by simpa [HasTypeCastB, VExpr.inst, eB, eU] using h2) hb1
    have h4 := IsDefEqCastB.appDF (by simpa [HasTypeCastB, VExpr.inst, eU] using h3) hb0
    simpa [HasTypeCastB, VExpr.inst, wp3] using h4
  have hWp2T : HasTypeCastB InBound bud env oc 0 v [eU, eB] wp2 (.sort .zero) := by
    let Γ2 := [eU, eB]
    have hb1 : HasTypeCastB InBound bud env oc 0 v Γ2 (.bvar 1) eB := by
      have hl : VLookup Γ2 1 (eB.liftN 2 0) := .succ .zero
      simpa [HasTypeCastB, eB, VExpr.liftN] using
        IsDefEqCastB.bvar (InBound := InBound) (bud := bud) (env := env) (oneCtor := oc) (U := 0)
          (v := v) hl
    have hb0 : HasTypeCastB InBound bud env oc 0 v Γ2 (.bvar 0) eU := by
      have hl : VLookup Γ2 0 (eU.liftN 1 0) := .zero
      simpa [HasTypeCastB, eU, VExpr.liftN] using
        IsDefEqCastB.bvar (InBound := InBound) (bud := bud) (env := env) (oneCtor := oc) (U := 0)
          (v := v) hl
    have h1 := IsDefEqCastB.appDF (hWpT Γ2) (hSymL _)
    have h2 := IsDefEqCastB.appDF (by simpa [HasTypeCastB, VExpr.inst, eB, eU] using h1) (hB0L _)
    have h3 := IsDefEqCastB.appDF (by simpa [HasTypeCastB, VExpr.inst, eB, eU] using h2) hb1
    have h4 := IsDefEqCastB.appDF (by simpa [HasTypeCastB, VExpr.inst, eU] using h3) hb0
    simpa [HasTypeCastB, VExpr.inst, wp2] using h4
  have hWp1T : HasTypeCastB InBound bud env oc 0 v [eU] wp1 (.sort .zero) := by
    have hb0 : HasTypeCastB InBound bud env oc 0 v [eU] (.bvar 0) eU := by
      have hl : VLookup [eU] 0 (eU.liftN 1 0) := .zero
      simpa [HasTypeCastB, eU, VExpr.liftN] using
        IsDefEqCastB.bvar (InBound := InBound) (bud := bud) (env := env) (oneCtor := oc) (U := 0)
          (v := v) hl
    have h1 := IsDefEqCastB.appDF (hWpT [eU]) (hSymL _)
    have h2 := IsDefEqCastB.appDF (by simpa [HasTypeCastB, VExpr.inst, eB, eU] using h1) (hB0L _)
    have h3 := IsDefEqCastB.appDF (by simpa [HasTypeCastB, VExpr.inst, eB, eU] using h2) (hB1L _)
    have h4 := IsDefEqCastB.appDF (by simpa [HasTypeCastB, VExpr.inst, eU] using h3) hb0
    simpa [HasTypeCastB, VExpr.inst, wp1] using h4
  have hWp0T : HasTypeCastB InBound bud env oc 0 v [] wp0 (.sort .zero) := by
    have h1 := IsDefEqCastB.appDF (hWpT []) hSymT
    have h2 := IsDefEqCastB.appDF (by simpa [HasTypeCastB, VExpr.inst, eB, eU] using h1) hB0T
    have h3 := IsDefEqCastB.appDF (by simpa [HasTypeCastB, VExpr.inst, eB, eU] using h2) hB1T
    have h4 := IsDefEqCastB.appDF (by simpa [HasTypeCastB, VExpr.inst, eU] using h3) hWorkT
    simpa [HasTypeCastB, VExpr.inst, wp0] using h4
  have hS1 : IsDefEqCastB InBound bud env oc 0 v []
      (.app (.lam eB (.lam eB (.lam eU (.lam wp3 (trNatLit stubRet))))) eB0)
      (.lam eB (.lam eU (.lam wp2 (trNatLit stubRet))))
      (.forallE eB (.forallE eU (.forallE wp2 eU))) := by
    have h := IsDefEqCastB.beta hB1 (hBT [])
      (.lamDF hB1 (hBT _) (.lamDF hB1 (hUT _) (.lamDF hB0 hWp3T (hRetU _)))) hB0T
    simpa [VExpr.inst, eB, eU, eW, wp3, wp2, hLN hSymWf.2, hLN hB0Wf.2, hIN hSymWf.2,
      hIN hClRet] using h
  have hS2 : IsDefEqCastB InBound bud env oc 0 v []
      (.app (.lam eB (.lam eU (.lam wp2 (trNatLit stubRet)))) eB1)
      (.lam eU (.lam wp1 (trNatLit stubRet))) (.forallE eU (.forallE wp1 eU)) := by
    have h := IsDefEqCastB.beta hB1 (hBT [])
      (.lamDF hB1 (hUT _) (.lamDF hB0 hWp2T (hRetU _))) hB1T
    simpa [VExpr.inst, eB, eU, eW, wp2, wp1, hLN hSymWf.2, hLN hB0Wf.2, hLN hB1Wf.2,
      hIN hSymWf.2, hIN hB0Wf.2, hIN hClRet] using h
  have hS3 : IsDefEqCastB InBound bud env oc 0 v []
      (.app (.lam eU (.lam wp1 (trNatLit stubRet))) eWork)
      (.lam wp0 (trNatLit stubRet)) (.forallE wp0 eU) := by
    have h := IsDefEqCastB.beta hB1 (hUT []) (.lamDF hB0 hWp1T (hRetU _)) hWorkT
    simpa [VExpr.inst, eU, eW, wp1, wp0, hLN hSymWf.2, hLN hB0Wf.2, hLN hB1Wf.2, hLN hWorkWf.2,
      hIN hSymWf.2, hIN hB0Wf.2, hIN hB1Wf.2, hIN hClRet] using h
  have hS4 : IsDefEqCastB InBound bud env oc 0 v []
      (.app (.lam wp0 (trNatLit stubRet)) (.const vNameNativeBinWpCtorW []))
      (trNatLit stubRet) eU := by
    have h := IsDefEqCastB.beta hB0 hWp0T (hRetU _) hWpCT
    simpa [VExpr.inst, eU, hIN hClRet] using h
  have hBeta1' : IsDefEqCastB InBound bud env oc 0 v []
      (.app (vEvalNativeBinRcVal stubRet) eSym)
      (.lam eB (.lam eB (.lam eU (.lam wp3 (trNatLit stubRet)))))
      (.forallE eB (.forallE eB (.forallE eU (.forallE wp3 eU)))) := by
    simpa [vEvalNativeBinRcVal, VExpr.inst, eS, eB, eU, eW, wp4, wp3, hLN hSymWf.2, hIN hClRet]
      using hBeta1
  have hRed1 : IsDefEqCastB InBound bud env oc 0 v []
      (.app (.app (vEvalNativeBinRcVal stubRet) eSym) eB0)
      (.lam eB (.lam eU (.lam wp2 (trNatLit stubRet))))
      (.forallE eB (.forallE eU (.forallE wp2 eU))) := by
    have ha := IsDefEqCastB.appDF hBeta1' hB0T
    have ha' : IsDefEqCastB InBound bud env oc 0 v []
        (.app (.app (vEvalNativeBinRcVal stubRet) eSym) eB0)
        (.app (.lam eB (.lam eB (.lam eU (.lam wp3 (trNatLit stubRet))))) eB0)
        (.forallE eB (.forallE eU (.forallE wp2 eU))) := by
      simpa [VExpr.inst, eB, eU, eW, wp3, wp2, hLN hSymWf.2, hLN hB0Wf.2, hIN hSymWf.2] using ha
    exact .trans ha' hS1
  have hRed2 : IsDefEqCastB InBound bud env oc 0 v []
      (.app (.app (.app (vEvalNativeBinRcVal stubRet) eSym) eB0) eB1)
      (.lam eU (.lam wp1 (trNatLit stubRet))) (.forallE eU (.forallE wp1 eU)) := by
    have ha := IsDefEqCastB.appDF hRed1 hB1T
    have ha' : IsDefEqCastB InBound bud env oc 0 v []
        (.app (.app (.app (vEvalNativeBinRcVal stubRet) eSym) eB0) eB1)
        (.app (.lam eB (.lam eU (.lam wp2 (trNatLit stubRet)))) eB1)
        (.forallE eU (.forallE wp1 eU)) := by
      simpa [VExpr.inst, eU, eW, wp2, wp1, hLN hSymWf.2, hLN hB0Wf.2, hLN hB1Wf.2,
        hIN hSymWf.2, hIN hB0Wf.2] using ha
    exact .trans ha' hS2
  have hRed3 : IsDefEqCastB InBound bud env oc 0 v []
      (.app (.app (.app (.app (vEvalNativeBinRcVal stubRet) eSym) eB0) eB1) eWork)
      (.lam wp0 (trNatLit stubRet)) (.forallE wp0 eU) := by
    have ha := IsDefEqCastB.appDF hRed2 hWorkT
    have ha' : IsDefEqCastB InBound bud env oc 0 v []
        (.app (.app (.app (.app (vEvalNativeBinRcVal stubRet) eSym) eB0) eB1) eWork)
        (.app (.lam eU (.lam wp1 (trNatLit stubRet))) eWork) (.forallE wp0 eU) := by
      simpa [VExpr.inst, eU, eW, wp1, wp0, hLN hSymWf.2, hLN hB0Wf.2, hLN hB1Wf.2,
        hLN hWorkWf.2, hIN hSymWf.2, hIN hB0Wf.2, hIN hB1Wf.2] using ha
    exact .trans ha' hS3
  have hCallEq : IsDefEqCastB InBound bud env oc 0 v []
      (.app (.app (.app (.app (.app (.const vNameEvalNativeBinRcW []) eSym) eB0) eB1) eWork)
        (.const vNameNativeBinWpCtorW [])) (trNatLit stubRet) eU := by
    have ha := IsDefEqCastB.appDF hRed3 hWpCT
    have ha' : IsDefEqCastB InBound bud env oc 0 v []
        (.app (.app (.app (.app (.app (vEvalNativeBinRcVal stubRet) eSym) eB0) eB1) eWork)
          (.const vNameNativeBinWpCtorW []))
        (.app (.lam wp0 (trNatLit stubRet)) (.const vNameNativeBinWpCtorW [])) eU := by
      simpa [VExpr.inst, eU] using ha
    exact .trans hApp5 (.trans ha' hS4)
  -- Cast `Eq.refl.{1} UInt64 stubRet` from `Eq UInt64 stubRet stubRet` to `Eq UInt64 eCall stubRet`
  have hEqT : HasTypeCastB InBound bud env oc 0 v [] (.const vNameEq [.succ .zero])
      (.forallE (.sort (.succ .zero))
        (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) := by
    have h0 := IsDefEqCastB.constDF (InBound := InBound) (bud := bud) (env := env) (oneCtor := oc)
      (U := 0) (v := v) (Γ := []) (ls1 := [.succ .zero]) (ls2 := [.succ .zero]) hEq rfl rfl
      (by simp [VLevel.WF]) (by simp [VLevel.WF]) (VLevel.listEquiv_refl _)
      (by simpa [VLevel.eval] using hOkEq)
    simpa [HasTypeCastB, vEqType, VExpr.instL, VLevel.inst] using h0
  have hEqU : HasTypeCastB InBound bud env oc 0 v [] (.app (.const vNameEq [.succ .zero]) eU)
      (.forallE eU (.forallE eU (.sort .zero))) := by
    have h0 := IsDefEqCastB.appDF hEqT (hUT [])
    simpa [HasTypeCastB, VExpr.inst, eU, VExpr.liftN] using h0
  have hTyEq : IsDefEqCastB InBound bud env oc 0 v []
      (.app (.app (.app (.const vNameEq [.succ .zero]) eU) (trNatLit stubRet)) (trNatLit stubRet))
      (vKissatUnsatOkTy eSym eB0 eB1 eWork stubRet) (.sort .zero) := by
    have h1 := IsDefEqCastB.appDF hEqU (.symm hCallEq)
    have h2 := IsDefEqCastB.appDF (by simpa [VExpr.inst, eU] using h1) (hRetU [])
    simpa [VExpr.inst, vKissatUnsatOkTy, eU] using h2
  have hReflT : HasTypeCastB InBound bud env oc 0 v [] (vKissatUnsatOkVal stubRet)
      (.app (.app (.app (.const vNameEq [.succ .zero]) eU) (trNatLit stubRet))
        (trNatLit stubRet)) := by
    have hR0 : HasTypeCastB InBound bud env oc 0 v [] (.const vNameEqRefl [.succ .zero])
        (.forallE (.sort (.succ .zero))
          (.forallE (.bvar 0)
            (.app (.app (.app (.const vNameEq [.succ .zero]) (.bvar 1)) (.bvar 0))
              (.bvar 0)))) := by
      have h0 := IsDefEqCastB.constDF (InBound := InBound) (bud := bud) (env := env) (oneCtor := oc)
        (U := 0) (v := v) (Γ := []) (ls1 := [.succ .zero]) (ls2 := [.succ .zero]) hEqR rfl rfl
        (by simp [VLevel.WF]) (by simp [VLevel.WF]) (VLevel.listEquiv_refl _)
        (by simpa [VLevel.eval] using hOkEqR)
      simpa [HasTypeCastB, vEqReflType, VExpr.apps, VExpr.instL, VLevel.inst] using h0
    have hR1 := IsDefEqCastB.appDF hR0 (hUT [])
    have hR2 := IsDefEqCastB.appDF (by simpa [HasTypeCastB, VExpr.inst, eU, VExpr.liftN] using hR1)
      (hRetU [])
    simpa [HasTypeCastB, vKissatUnsatOkVal, VExpr.inst, eU, VExpr.liftN_zero] using hR2
  exact .defeq hB0 hTyEq hReflT

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 dEnvModel_nat_zero_ne_succ0
#assert_std3 dEnvModel_addInduct_nonRec1FieldType_depth0
#assert_std3 vNameByteArrayW
#assert_std3 vNameByteArrayMkW
#assert_std3 vNameStringMkW
#assert_std3 vNameNativeBinWpW
#assert_std3 vNameNativeBinWpCtorW
#assert_std3 vNameEvalNativeBinRcW
#assert_std3 vNameBvSolveRcW
#assert_std3 vNameKissatUnsatOkW
#assert_std3 vNativeBinWpDecl
#assert_std3 trNatLit_hasTypeB
#assert_std3 trNatLit_hasType13
#assert_std3 trNatLit_hasConst_false
#assert_std3 vNativeBinWpDecl_synthClosed
#assert_std3 vNativeBinWpDecl_respectsStdHooks
#assert_std3 vNativeBinWpDecl_wfb
#assert_std3 vNativeBinWpDecl_allInv
#assert_std3 vEvalNativeBinRcTy
#assert_std3 vEvalNativeBinRcVal
#assert_std3 vBvSolveRcTy
#assert_std3 vBvSolveRcVal
#assert_std3 vKissatUnsatOkTy
#assert_std3 vKissatUnsatOkVal
#assert_std3 vEvalNativeBinRc_hasTypeB
#assert_std3 vBvSolveRc_hasTypeB
#assert_std3 vKissatUnsatOk_hasTypeCastB

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaKissatStep
