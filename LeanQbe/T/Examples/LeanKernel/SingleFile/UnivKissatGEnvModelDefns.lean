/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelWpRec
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Glued `wpIotaDfK`, `wpKDfK`, `evalNativeBinRc`, `bvSolveRc`, & `kissat_unsat_ok`
(`SingleFile/UnivKissatGEnvModelDefns`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) completion of `NativeBinWp` defeqs and
declarations 8..10 of `envKissat10Param`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelDefns

open scoped LeanQbe.T.BvHom
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
  (vNameUInt64W vUInt64DfW)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvTrEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvPure
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelNat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelStruct
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelWpRec

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissatGEnvModelDefns leaked arch imports: {arch.toList}"

public section

section GDefnsSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

theorem gWp_iota_defeq_ok {M : VName → List VLevel → H.Val} (hcl : env.Closed)
    (hvPos : ∀ i < U, 1 ≤ v i) {symNat b0Nat b1Nat workCap : Nat}
    (hE : GWpEnv bud env symNat b0Nat b1Nat workCap)
    (hMN : M vNameNat [] = gNatType H bud env U v) (hMZ : M vNameNatZero [] = gNatZero H)
    (hMS : M vNameNatSucc [] = gNatSuccVal H bud env U v)
    (hMStr : M vNameString [] = gStrTy H bud env U v)
    (hMSmk : M vNameStringMk [] = gStruct1CtorVal H bud env U v)
    (hMU : M vNameUInt64W [] = gNatType H bud env U v)
    (hMBA : M vNameByteArray [] = gBATy H bud env U v)
    (hMBmk : M vNameByteArrayMk [] = gStruct1CtorVal H bud env U v)
    (hMWp : M vNameNativeBinWp [] = gWpVal H bud env U v)
    (hMCtor : M vNameNativeBinWpCtor [] = H.empty) (hB2 : InBound 2)
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1))
    (hokIota : bud.okDefEq (wpIotaDfK symNat b0Nat b1Nat workCap) [l.eval v])
    (hMRec : M vNameNativeBinWp.mkRec [l] = gWpRecVal H bud env U v symNat b0Nat b1Nat workCap l) :
    GDefEqOkAt H bud env U v M (wpIotaDfK symNat b0Nat b1Nat workCap) [l] := by
  have hBl := H.inBound_down (Nat.le_succ _) hBs
  let uMot := VLevel.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
    (.imax (.succ .zero) (.imax .zero (.succ l)))))
  have hBmot : InBound (uMot.eval v) := inBound_imax H H.inBound_one (inBound_imax H H.inBound_one
    (inBound_imax H H.inBound_one (inBound_imax H H.inBound_one
      (inBound_imax H H.inBound_zero hBs))))
  have hBll : InBound ((VLevel.imax l l).eval v) := inBound_imax H hBl hBl
  have hBtot : InBound ((VLevel.imax uMot (.imax l l)).eval v) := inBound_imax H hBmot hBll
  let P : VName → List VLevel → Prop := fun c ls =>
    (c = vNameNat ∨ c = vNameNatZero ∨ c = vNameNatSucc ∨ c = vNameString ∨ c = vNameStringMk ∨
     c = vNameUInt64W ∨ c = vNameByteArray ∨ c = vNameByteArrayMk ∨ c = vNameNativeBinWp ∨
     c = vNameNativeBinWpCtor) ∧ ls = []
  have hOk : ∀ {c ci ls'}, env.constants c = some ci → ls'.length = ci.uvars →
      (∀ l' ∈ ls', l'.WF U) → bud.okConst c (ls'.map (VLevel.eval v)) → P c ls' →
      GConstOkAt H bud env U v M c ci ls' := by
    rintro c ci ls' hc _ _ _ ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
    · rw [hE.hStr.hcN] at hc; injection hc with hci; subst hci
      exact gNat_const_ok H bud env U v hcl hvPos hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN
        hE.hStr.hokS hMN hB2
    · rw [hE.hcZ] at hc; injection hc with hci; subst hci
      exact gNatZero_const_ok H bud env U v hcl hE.hStr.hcN hE.hcZ hE.hStr.hcS hE.hStr.hokN
        hE.hokZ hE.hStr.hokS hMN hMZ
    · rw [hE.hStr.hcS] at hc; injection hc with hci; subst hci
      exact gNatSucc_const_ok H bud env U v hcl hvPos hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN
        hE.hStr.hokS hMN hMS hB2
    · rw [hE.hStr.hcT] at hc; injection hc with hci; subst hci
      exact gStruct1_const_ok H bud env U v 5 vNameString vNameStringMk hcl hvPos hE.hStr hMStr hB2
    · rw [hE.hStr.hcC] at hc; injection hc with hci; subst hci
      exact gStruct1Ctor_const_ok H bud env U v 5 vNameString vNameStringMk hcl hvPos hE.hStr hMN
        hMStr hMSmk hB2
    · rw [hE.hcU] at hc; injection hc with hci; subst hci
      exact gUInt64_const_ok H bud env U v hcl hvPos hE.hStr.hcN hE.hStr.hcS hE.hdU hE.hStr.hokN
        hE.hStr.hokS hE.hokDU hMN hMU hB2
    · rw [hE.hBA.hcT] at hc; injection hc with hci; subst hci
      exact gStruct1_const_ok H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hvPos hE.hBA
        hMBA hB2
    · rw [hE.hBA.hcC] at hc; injection hc with hci; subst hci
      exact gStruct1Ctor_const_ok H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hvPos hE.hBA
        hMN hMBA hMBmk hB2
    · rw [hE.hcWp] at hc; injection hc with hci; subst hci
      exact gWp_const_ok H bud env U v hcl hvPos hE hMN hMStr hMU hMBA hMWp hB2
    · rw [hE.hcCtor] at hc; injection hc with hci; subst hci
      exact gWpCtor_const_ok H bud env U v hcl hE hMZ hMS hMSmk hMBmk hMWp hMCtor
  obtain ⟨hMotP, hMinP, _⟩ := gWpRec_pure_teles H bud env U v (M := M) (P := P) hE hMN hMU
    ⟨Or.inl rfl, rfl⟩ ⟨Or.inr (Or.inl rfl), rfl⟩ ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
    ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩
    ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), rfl⟩
    ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), rfl⟩
    ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), rfl⟩
    ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))), rfl⟩
    ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))), rfl⟩
    hwl hBs
  have hResTy : HasTypeBPure H bud env U v M P
      [wpMinorTyK symNat b0Nat b1Nat workCap, wpMotTyK.instL [l]]
      (VExpr.apps (.bvar 1) [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
        .const vNameNativeBinWpCtor []]) (.sort l) := by
    have hEqMot : wpMotTyK.instL [l] =
        .forallE (.const vNameString []) (.forallE (.const vNameByteArray [])
          (.forallE (.const vNameByteArray []) (.forallE (.const vNameUInt64W [])
            (.forallE (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
              (.sort l))))) := by
      simp [wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, VLevel.inst]
    have hclMot : (wpMotTyK.instL [l]).ClosedN 0 := by
      rw [hEqMot]; simp [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.ClosedN]
    let Γ2 := [wpMinorTyK symNat b0Nat b1Nat workCap, wpMotTyK.instL [l]]
    have hb1 : HasTypeBPure H bud env U v M P Γ2 (.bvar 1)
        (.forallE (.const vNameString []) (.forallE (.const vNameByteArray [])
          (.forallE (.const vNameByteArray []) (.forallE (.const vNameUInt64W [])
            (.forallE (.app (.app (.app (.app (.const vNameNativeBinWp []) (.bvar 3)) (.bvar 2))
              (.bvar 1)) (.bvar 0)) (.sort l)))))) := by
      have h0 : HasTypeBPure H bud env U v M P Γ2 (.bvar 1) (wpMotTyK.instL [l]) := by
        simpa [Γ2, VExpr.liftN_closed hclMot] using HasTypeBPure.bvar (H := H) (bud := bud)
          (env := env) (U := U) (v := v) (M := M) (Pconst := P) (Γ := Γ2) (.succ .zero)
      rw [hEqMot] at h0; simpa [VExpr.apps, List.foldl_cons, List.foldl_nil] using h0
    have hSym : HasTypeBPure H bud env U v M P Γ2 (vSymExpr symNat) (.const vNameString []) := by
      have hC : HasTypeBPure H bud env U v M P Γ2 (.const vNameStringMk [])
          (.forallE (.const vNameNat []) (.const vNameString [])) :=
        .const hE.hStr.hcC rfl (fun _ h => nomatch h) hE.hStr.hokC
          ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩
      simpa [vSymExpr, VExpr.inst] using HasTypeBPure.app hC (hasTypeBPure_trNatLit H bud env U v
        hE ⟨Or.inr (Or.inl rfl), rfl⟩ ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩ Γ2 symNat)
    have hBA : ∀ n, HasTypeBPure H bud env U v M P Γ2 (vBAExpr n) (.const vNameByteArray []) :=
      fun n => by
        have hC : HasTypeBPure H bud env U v M P Γ2 (.const vNameByteArrayMk [])
            (.forallE (.const vNameNat []) (.const vNameByteArray [])) :=
          .const hE.hBA.hcC rfl (fun _ h => nomatch h) hE.hBA.hokC
            ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), rfl⟩
        simpa [vBAExpr, VExpr.inst] using HasTypeBPure.app hC (hasTypeBPure_trNatLit H bud env U v
          hE ⟨Or.inr (Or.inl rfl), rfl⟩ ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩ Γ2 n)
    have hW : HasTypeBPure H bud env U v M P Γ2 (trNatLit workCap) (.const vNameUInt64W []) :=
      hasTypeBPure_natToU64 H bud env U v hE hMN hMU ⟨Or.inl rfl, rfl⟩
        ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), rfl⟩
        (hasTypeBPure_trNatLit H bud env U v hE ⟨Or.inr (Or.inl rfl), rfl⟩
          ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩ Γ2 workCap)
    have hCtor : HasTypeBPure H bud env U v M P Γ2 (.const vNameNativeBinWpCtor [])
        (wpCtorTyK symNat b0Nat b1Nat workCap) := by
      have hInst : (wpCtorTyK symNat b0Nat b1Nat workCap).instL [] =
          wpCtorTyK symNat b0Nat b1Nat workCap := by
        simp [wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, vSymExpr_instL,
          vBAExpr_instL, trNatLit_instL]
      simpa [hInst] using HasTypeBPure.const (H := H) (bud := bud) (env := env) (U := U) (v := v)
        (M := M) (Pconst := P) (Γ := Γ2) (ls := []) hE.hcCtor rfl (fun _ h => nomatch h)
        hE.hokCtor
        ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))), rfl⟩
    have h1 := HasTypeBPure.app hb1 hSym; simp [VExpr.inst] at h1
    have h2 := HasTypeBPure.app h1 (hBA b0Nat); simp [VExpr.inst, vSymExpr_liftN] at h2
    have h3 := HasTypeBPure.app h2 (hBA b1Nat)
    simp [VExpr.inst, vBAExpr_liftN] at h3
    have h4 := HasTypeBPure.app h3 hW
    simp [VExpr.inst, vSymExpr_inst, vBAExpr_inst, trNatLit_liftN] at h4
    have h5 := HasTypeBPure.app h4
      (by simpa [wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil] using hCtor)
    simpa [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using h5
  have hTyEq : (wpIotaDfK symNat b0Nat b1Nat workCap).type.instL [l] =
      .forallE (wpMotTyK.instL [l]) (.forallE (wpMinorTyK symNat b0Nat b1Nat workCap)
        (VExpr.apps (.bvar 1) [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
          .const vNameNativeBinWpCtor []])) := by
    simp [wpIotaDfK, wpMotTyK, wpMinorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      VLevel.inst, vSymExpr_instL, vBAExpr_instL, trNatLit_instL]
  have hLhsEq : (wpIotaDfK symNat b0Nat b1Nat workCap).lhs.instL [l] =
      .lam (wpMotTyK.instL [l]) (.lam (wpMinorTyK symNat b0Nat b1Nat workCap)
        (VExpr.apps (.const vNameNativeBinWp.mkRec [l])
          [.bvar 1, .bvar 0, vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
           .const vNameNativeBinWpCtor []])) := by
    simp [wpIotaDfK, wpMotTyK, wpMinorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      VLevel.inst, vSymExpr_instL, vBAExpr_instL, trNatLit_instL]
  have hRhsEq : (wpIotaDfK symNat b0Nat b1Nat workCap).rhs.instL [l] =
      .lam (wpMotTyK.instL [l]) (.lam (wpMinorTyK symNat b0Nat b1Nat workCap) (.bvar 0)) := by
    simp [wpIotaDfK, wpMotTyK, wpMinorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      VLevel.inst, vSymExpr_instL, vBAExpr_instL, trNatLit_instL]
  have hT1 : HasTypeBPure H bud env U v M P [wpMotTyK.instL [l]]
      (.forallE (wpMinorTyK symNat b0Nat b1Nat workCap)
        (VExpr.apps (.bvar 1) [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
          .const vNameNativeBinWpCtor []])) (.sort (.imax l l)) :=
    .forallE (u := l) (w := l) hwl hwl hBl hBl hMinP hResTy
  have hTyP : HasTypeBPure H bud env U v M P []
      ((wpIotaDfK symNat b0Nat b1Nat workCap).type.instL [l]) (.sort (.imax uMot (.imax l l))) := by
    rw [hTyEq]
    exact .forallE (u := uMot) (w := .imax l l)
      ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩⟩ ⟨hwl, hwl⟩ hBmot hBll hMotP hT1
  have hRhsP : HasTypeBPure H bud env U v M P []
      ((wpIotaDfK symNat b0Nat b1Nat workCap).rhs.instL [l])
      ((wpIotaDfK symNat b0Nat b1Nat workCap).type.instL [l]) := by
    rw [hRhsEq, hTyEq]
    exact .lam (u := uMot) (w := .imax l l)
      ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩⟩ ⟨hwl, hwl⟩ hBmot hBll hMotP hT1
      (.lam (u := l) (w := l) hwl hwl hBl hBl hMinP hResTy (by
        simpa [wpMinorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN,
          vSymExpr_liftN, vBAExpr_liftN, trNatLit_liftN] using
          HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U) (v := v) (M := M)
            (Pconst := P) (Γ := [wpMinorTyK symNat b0Nat b1Nat workCap, wpMotTyK.instL [l]]) .zero))
  have hCarStr := gEffCar_gStruct1Type H bud env U v 5 vNameString vNameStringMk hcl hE.hStr
  have hCarBA := gEffCar_gStruct1Type H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hE.hBA
  have hCarN := gEffCar_gNatType H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN hE.hStr.hokS
  have hNatM : ∀ n, H.mem (gNatElem H n H.empty) (gNatCar H bud env U v) := fun n =>
    (mem_gNatCar_iff H bud env U v).mpr
      ⟨n, H.empty, (mem_gNatBaseCar_iff H bud env U v).mpr (Or.inl rfl), rfl⟩
  have hCtorM : H.mem H.empty (gEffCar H bud env U v (gWpType H bud env U v
      (gNatElem H symNat H.empty) (gNatElem H b0Nat H.empty) (gNatElem H b1Nat H.empty)
      (gNatElem H workCap H.empty))) := by
    unfold gWpType
    rw [gEffCar_gPropType H bud env U v hcl
      (gWpSynP_isTySyn H bud env U v hcl hE (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat)
        (hNatM workCap))]
    exact H.mem_singleton.mpr rfl
  have hEvMot : gEval H bud env U v M [] (wpMotTyK.instL [l]) =
      gPi H bud env U v (gStrTy H bud env U v) fun s =>
        gPi H bud env U v (gBATy H bud env U v) fun b0 =>
          gPi H bud env U v (gBATy H bud env U v) fun b1 =>
            gPi H bud env U v (gNatType H bud env U v) fun w =>
              gPi H bud env U v (gWpType H bud env U v s b0 b1 w) fun _ =>
                gSort H bud env U v l := by
    simp only [wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, VLevel.inst,
      List.map_nil, List.getD_cons_zero, gEval, hMStr, hMBA, hMU, hMWp, List.getD_cons_succ]
    refine gPi_congr H bud env U v fun s hs => gPi_congr H bud env U v fun b0 hb0 =>
      gPi_congr H bud env U v fun b1 hb1 => gPi_congr H bud env U v fun w hw => ?_
    unfold gWpVal
    rw [gApp_gLam H bud env U v hs, gApp_gLam H bud env U v hb0, gApp_gLam H bud env U v hb1,
      gApp_gLam H bud env U v hw]
  have hEvEq : gEval H bud env U v M [] ((wpIotaDfK symNat b0Nat b1Nat workCap).lhs.instL [l]) =
      gEval H bud env U v M [] ((wpIotaDfK symNat b0Nat b1Nat workCap).rhs.instL [l]) := by
    rw [hLhsEq, hRhsEq]
    simp only [gEval, hEvMot, wpMinorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, hMCtor,
      hMRec, List.getD_cons_zero, List.getD_cons_succ,
      gEval_vSymExpr H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN hE.hStr.hokS hMZ hMS
        hMSmk,
      gEval_vBAExpr H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN hE.hStr.hokS hMZ hMS
        hMBmk,
      gEval_trNatLit H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN hE.hStr.hokS hMZ hMS]
    refine gLam_congr H bud env U v fun mot hm => gLam_congr H bud env U v fun minor hmin => ?_
    unfold gWpRecVal
    rw [gApp_gLam H bud env U v hm, gApp_gLam H bud env U v hmin,
      gApp_gLam H bud env U v (hCarStr.symm ▸ hNatM symNat),
      gApp_gLam H bud env U v (hCarBA.symm ▸ hNatM b0Nat),
      gApp_gLam H bud env U v (hCarBA.symm ▸ hNatM b1Nat),
      gApp_gLam H bud env U v (hCarN.symm ▸ hNatM workCap),
      gApp_gLam H bud env U v hCtorM, ite_eq_left ⟨rfl, rfl, rfl, rfl⟩]
  exact gDefEq_ok_of_lam_rhs_pure H bud env U v hcl hvPos hOk hE.hdIota rfl
    (fun _ h => by simp at h; exact h ▸ hwl) (by simpa using hokIota) hLhsEq hRhsEq
    (uT := .imax uMot (.imax l l))
    ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩⟩, ⟨hwl, hwl⟩⟩ hBtot hTyP hRhsP hEvEq

theorem gWp_k_defeq_ok {M : VName → List VLevel → H.Val} (hcl : env.Closed)
    (hvPos : ∀ i < U, 1 ≤ v i) {symNat b0Nat b1Nat workCap : Nat}
    (hE : GWpEnv bud env symNat b0Nat b1Nat workCap)
    (hMN : M vNameNat [] = gNatType H bud env U v) (hMZ : M vNameNatZero [] = gNatZero H)
    (hMS : M vNameNatSucc [] = gNatSuccVal H bud env U v)
    (hMStr : M vNameString [] = gStrTy H bud env U v)
    (hMSmk : M vNameStringMk [] = gStruct1CtorVal H bud env U v)
    (hMU : M vNameUInt64W [] = gNatType H bud env U v)
    (hMBA : M vNameByteArray [] = gBATy H bud env U v)
    (hMBmk : M vNameByteArrayMk [] = gStruct1CtorVal H bud env U v)
    (hMWp : M vNameNativeBinWp [] = gWpVal H bud env U v)
    (hMCtor : M vNameNativeBinWpCtor [] = H.empty) (hB2 : InBound 2)
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1))
    (hokRec : bud.okConst vNameNativeBinWp.mkRec [l.eval v])
    (hokK : bud.okDefEq (wpKDfK symNat b0Nat b1Nat workCap) [l.eval v])
    (hMRec : M vNameNativeBinWp.mkRec [l] = gWpRecVal H bud env U v symNat b0Nat b1Nat workCap l) :
    GDefEqOkAt H bud env U v M (wpKDfK symNat b0Nat b1Nat workCap) [l] := by
  have hBl := H.inBound_down (Nat.le_succ _) hBs
  let uMot := VLevel.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
    (.imax (.succ .zero) (.imax .zero (.succ l)))))
  have hBmot : InBound (uMot.eval v) := inBound_imax H H.inBound_one (inBound_imax H H.inBound_one
    (inBound_imax H H.inBound_one (inBound_imax H H.inBound_one
      (inBound_imax H H.inBound_zero hBs))))
  have hB0l : InBound ((VLevel.imax .zero l).eval v) := inBound_imax H H.inBound_zero hBl
  have hBl0l : InBound ((VLevel.imax l (.imax .zero l)).eval v) := inBound_imax H hBl hB0l
  have hBtot : InBound ((VLevel.imax uMot (.imax l (.imax .zero l))).eval v) :=
    inBound_imax H hBmot hBl0l
  let P : VName → List VLevel → Prop := fun c ls =>
    ((c = vNameNat ∨ c = vNameNatZero ∨ c = vNameNatSucc ∨ c = vNameString ∨ c = vNameStringMk ∨
      c = vNameUInt64W ∨ c = vNameByteArray ∨ c = vNameByteArrayMk ∨ c = vNameNativeBinWp ∨
      c = vNameNativeBinWpCtor) ∧ ls = []) ∨ (c = vNameNativeBinWp.mkRec ∧ ls = [l])
  have hOk : ∀ {c ci ls'}, env.constants c = some ci → ls'.length = ci.uvars →
      (∀ l' ∈ ls', l'.WF U) → bud.okConst c (ls'.map (VLevel.eval v)) → P c ls' →
      GConstOkAt H bud env U v M c ci ls' := by
    rintro c ci ls' hc _ _ _
      (⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [hE.hStr.hcN] at hc; injection hc with hci; subst hci
      exact gNat_const_ok H bud env U v hcl hvPos hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN
        hE.hStr.hokS hMN hB2
    · rw [hE.hcZ] at hc; injection hc with hci; subst hci
      exact gNatZero_const_ok H bud env U v hcl hE.hStr.hcN hE.hcZ hE.hStr.hcS hE.hStr.hokN
        hE.hokZ hE.hStr.hokS hMN hMZ
    · rw [hE.hStr.hcS] at hc; injection hc with hci; subst hci
      exact gNatSucc_const_ok H bud env U v hcl hvPos hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN
        hE.hStr.hokS hMN hMS hB2
    · rw [hE.hStr.hcT] at hc; injection hc with hci; subst hci
      exact gStruct1_const_ok H bud env U v 5 vNameString vNameStringMk hcl hvPos hE.hStr hMStr hB2
    · rw [hE.hStr.hcC] at hc; injection hc with hci; subst hci
      exact gStruct1Ctor_const_ok H bud env U v 5 vNameString vNameStringMk hcl hvPos hE.hStr hMN
        hMStr hMSmk hB2
    · rw [hE.hcU] at hc; injection hc with hci; subst hci
      exact gUInt64_const_ok H bud env U v hcl hvPos hE.hStr.hcN hE.hStr.hcS hE.hdU hE.hStr.hokN
        hE.hStr.hokS hE.hokDU hMN hMU hB2
    · rw [hE.hBA.hcT] at hc; injection hc with hci; subst hci
      exact gStruct1_const_ok H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hvPos hE.hBA
        hMBA hB2
    · rw [hE.hBA.hcC] at hc; injection hc with hci; subst hci
      exact gStruct1Ctor_const_ok H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hvPos hE.hBA
        hMN hMBA hMBmk hB2
    · rw [hE.hcWp] at hc; injection hc with hci; subst hci
      exact gWp_const_ok H bud env U v hcl hvPos hE hMN hMStr hMU hMBA hMWp hB2
    · rw [hE.hcCtor] at hc; injection hc with hci; subst hci
      exact gWpCtor_const_ok H bud env U v hcl hE hMZ hMS hMSmk hMBmk hMWp hMCtor
    · rw [hE.hcRec] at hc; injection hc with hci; subst hci
      exact gWpRec_const_ok H bud env U v hcl hvPos hE hMN hMZ hMS hMStr hMSmk hMU hMBA hMBmk
        hMWp hMCtor hB2 hwl hBs hokRec hokK hMRec
  obtain ⟨hMotP, hMinP, _⟩ := gWpRec_pure_teles H bud env U v (M := M) (P := P) hE hMN hMU
    (Or.inl ⟨Or.inl rfl, rfl⟩) (Or.inl ⟨Or.inr (Or.inl rfl), rfl⟩)
    (Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩)
    (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩)
    (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩)
    (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), rfl⟩)
    (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), rfl⟩)
    (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), rfl⟩)
    (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))),
      rfl⟩)
    (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))),
      rfl⟩) hwl hBs
  have hSymP : ∀ Γ, HasTypeBPure H bud env U v M P Γ (vSymExpr symNat) (.const vNameString []) :=
    fun Γ => by
      have hC : HasTypeBPure H bud env U v M P Γ (.const vNameStringMk [])
          (.forallE (.const vNameNat []) (.const vNameString [])) :=
        .const hE.hStr.hcC rfl (fun _ h => nomatch h) hE.hStr.hokC
          (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩)
      simpa [vSymExpr, VExpr.inst] using HasTypeBPure.app hC (hasTypeBPure_trNatLit H bud env U v
        hE (Or.inl ⟨Or.inr (Or.inl rfl), rfl⟩) (Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩)
        Γ symNat)
  have hBAP : ∀ Γ n, HasTypeBPure H bud env U v M P Γ (vBAExpr n) (.const vNameByteArray []) :=
    fun Γ n => by
      have hC : HasTypeBPure H bud env U v M P Γ (.const vNameByteArrayMk [])
          (.forallE (.const vNameNat []) (.const vNameByteArray [])) :=
        .const hE.hBA.hcC rfl (fun _ h => nomatch h) hE.hBA.hokC
          (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), rfl⟩)
      simpa [vBAExpr, VExpr.inst] using HasTypeBPure.app hC (hasTypeBPure_trNatLit H bud env U v
        hE (Or.inl ⟨Or.inr (Or.inl rfl), rfl⟩) (Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩) Γ n)
  have hWP : ∀ Γ, HasTypeBPure H bud env U v M P Γ (trNatLit workCap) (.const vNameUInt64W []) :=
    fun Γ => hasTypeBPure_natToU64 H bud env U v hE hMN hMU (Or.inl ⟨Or.inl rfl, rfl⟩)
      (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), rfl⟩)
      (hasTypeBPure_trNatLit H bud env U v hE (Or.inl ⟨Or.inr (Or.inl rfl), rfl⟩)
        (Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩) Γ workCap)
  have ht2P : ∀ Γ, HasTypeBPure H bud env U v M P Γ (wpCtorTyK symNat b0Nat b1Nat workCap)
      (.sort .zero) := fun Γ => by
    have h0 : HasTypeBPure H bud env U v M P Γ (.const vNameNativeBinWp []) wpIndTyK :=
      .const hE.hcWp rfl (fun _ h => nomatch h) hE.hokWp
        (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))),
          rfl⟩)
    have h1 := HasTypeBPure.app h0 (hSymP Γ); simp [VExpr.inst] at h1
    have h2 := HasTypeBPure.app h1 (hBAP Γ b0Nat); simp [VExpr.inst] at h2
    have h3 := HasTypeBPure.app h2 (hBAP Γ b1Nat); simp [VExpr.inst] at h3
    simpa [wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using
      HasTypeBPure.app h3 (hWP Γ)
  let Γ3 := [wpCtorTyK symNat b0Nat b1Nat workCap, wpMinorTyK symNat b0Nat b1Nat workCap,
    wpMotTyK.instL [l]]
  have hEqMot : wpMotTyK.instL [l] =
      .forallE (.const vNameString []) (.forallE (.const vNameByteArray [])
        (.forallE (.const vNameByteArray []) (.forallE (.const vNameUInt64W [])
          (.forallE (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
            (.sort l))))) := by
    simp [wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, VLevel.inst]
  have hclMot : (wpMotTyK.instL [l]).ClosedN 0 := by
    rw [hEqMot]; simp [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.ClosedN]
  have hclCtor : (wpCtorTyK symNat b0Nat b1Nat workCap).ClosedN 0 :=
    ⟨⟨⟨⟨trivial, (vSymExpr_wf 0 0 symNat).2⟩, (vBAExpr_wf 0 0 b0Nat).2⟩,
      (vBAExpr_wf 0 0 b1Nat).2⟩, (trNatLit_wf 0 0 workCap).2⟩
  have hb2 : HasTypeBPure H bud env U v M P Γ3 (.bvar 2)
      (.forallE (.const vNameString []) (.forallE (.const vNameByteArray [])
        (.forallE (.const vNameByteArray []) (.forallE (.const vNameUInt64W [])
          (.forallE (.app (.app (.app (.app (.const vNameNativeBinWp []) (.bvar 3)) (.bvar 2))
            (.bvar 1)) (.bvar 0)) (.sort l)))))) := by
    have h0 : HasTypeBPure H bud env U v M P Γ3 (.bvar 2) (wpMotTyK.instL [l]) := by
      simpa [Γ3, VExpr.liftN_closed hclMot] using HasTypeBPure.bvar (H := H) (bud := bud)
        (env := env) (U := U) (v := v) (M := M) (Pconst := P) (Γ := Γ3) (.succ (.succ .zero))
    rw [hEqMot] at h0; simpa [VExpr.apps, List.foldl_cons, List.foldl_nil] using h0
  have hb1 : HasTypeBPure H bud env U v M P Γ3 (.bvar 1)
      (VExpr.apps (.bvar 2) [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
        .const vNameNativeBinWpCtor []]) := by
    simpa [Γ3, wpMinorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN,
      vSymExpr_liftN, vBAExpr_liftN, trNatLit_liftN] using HasTypeBPure.bvar (H := H) (bud := bud)
        (env := env) (U := U) (v := v) (M := M) (Pconst := P) (Γ := Γ3) (.succ .zero)
  have hb0 :
      HasTypeBPure H bud env U v M P Γ3 (.bvar 0) (wpCtorTyK symNat b0Nat b1Nat workCap) := by
    simpa [Γ3, VExpr.liftN_closed hclCtor] using HasTypeBPure.bvar (H := H) (bud := bud)
      (env := env) (U := U) (v := v) (M := M) (Pconst := P) (Γ := Γ3) .zero
  have hResTy : HasTypeBPure H bud env U v M P Γ3
      (VExpr.apps (.bvar 2) [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
        .bvar 0]) (.sort l) := by
    have h1 := HasTypeBPure.app hb2 (hSymP Γ3); simp [VExpr.inst] at h1
    have h2 := HasTypeBPure.app h1 (hBAP Γ3 b0Nat); simp [VExpr.inst, vSymExpr_liftN] at h2
    have h3 := HasTypeBPure.app h2 (hBAP Γ3 b1Nat)
    simp [VExpr.inst, vBAExpr_liftN] at h3
    have h4 := HasTypeBPure.app h3 (hWP Γ3)
    simp [VExpr.inst, vSymExpr_inst, vBAExpr_inst, trNatLit_liftN] at h4
    have h5 := HasTypeBPure.app h4
      (by simpa [wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil] using hb0)
    simpa [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using h5
  have hLhsBody : HasTypeBPure H bud env U v M P Γ3
      (VExpr.apps (.const vNameNativeBinWp.mkRec [l])
        [.bvar 2, .bvar 1, vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
         .bvar 0])
      (VExpr.apps (.bvar 2) [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
        .bvar 0]) := by
    have h0 : HasTypeBPure H bud env U v M P Γ3 (.const vNameNativeBinWp.mkRec [l])
        ((wpRecTyK symNat b0Nat b1Nat workCap).instL [l]) :=
      .const hE.hcRec rfl (fun _ h => by simp at h; exact h ▸ hwl) (by simpa using hokRec)
        (Or.inr ⟨rfl, rfl⟩)
    simp only [wpRecTyK, wpMotTyK, wpMinorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil,
      VExpr.instL, VLevel.inst, vSymExpr_instL, vBAExpr_instL, trNatLit_instL, List.map_nil,
      List.getD_cons_zero] at h0
    have h1 := HasTypeBPure.app h0 hb2
    simp [VExpr.inst, vSymExpr_inst, vBAExpr_inst, trNatLit_inst, VExpr.liftN] at h1
    have h2 := HasTypeBPure.app h1
      (by simpa [VExpr.apps, List.foldl_cons, List.foldl_nil] using hb1)
    simp [VExpr.inst] at h2
    have h3 := HasTypeBPure.app h2 (hSymP Γ3); simp [VExpr.inst] at h3
    have h4 := HasTypeBPure.app h3 (hBAP Γ3 b0Nat)
    simp [VExpr.inst, vSymExpr_liftN] at h4
    have h5 := HasTypeBPure.app h4 (hBAP Γ3 b1Nat)
    simp [VExpr.inst, vBAExpr_liftN] at h5
    have h6 := HasTypeBPure.app h5 (hWP Γ3)
    simp [VExpr.inst, vSymExpr_inst, vBAExpr_inst, trNatLit_liftN] at h6
    have h7 := HasTypeBPure.app h6
      (by simpa [wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil] using hb0)
    simpa [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, vSymExpr_inst, vBAExpr_inst,
      trNatLit_inst, VExpr.liftN] using h7
  have hTyEq : (wpKDfK symNat b0Nat b1Nat workCap).type.instL [l] =
      .forallE (wpMotTyK.instL [l]) (.forallE (wpMinorTyK symNat b0Nat b1Nat workCap)
        (.forallE (wpCtorTyK symNat b0Nat b1Nat workCap)
          (VExpr.apps (.bvar 2) [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
            .bvar 0]))) := by
    simp [wpKDfK, wpMotTyK, wpMinorTyK, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil,
      VExpr.instL, VLevel.inst, vSymExpr_instL, vBAExpr_instL, trNatLit_instL]
  have hLhsEq : (wpKDfK symNat b0Nat b1Nat workCap).lhs.instL [l] =
      .lam (wpMotTyK.instL [l]) (.lam (wpMinorTyK symNat b0Nat b1Nat workCap)
        (.lam (wpCtorTyK symNat b0Nat b1Nat workCap)
          (VExpr.apps (.const vNameNativeBinWp.mkRec [l])
            [.bvar 2, .bvar 1, vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
             .bvar 0]))) := by
    simp [wpKDfK, wpMotTyK, wpMinorTyK, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil,
      VExpr.instL, VLevel.inst, vSymExpr_instL, vBAExpr_instL, trNatLit_instL]
  have hRhsEq : (wpKDfK symNat b0Nat b1Nat workCap).rhs.instL [l] =
      .lam (wpMotTyK.instL [l]) (.lam (wpMinorTyK symNat b0Nat b1Nat workCap)
        (.lam (wpCtorTyK symNat b0Nat b1Nat workCap) (.bvar 1))) := by
    simp [wpKDfK, wpMotTyK, wpMinorTyK, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil,
      VExpr.instL, VLevel.inst, vSymExpr_instL, vBAExpr_instL, trNatLit_instL]
  have hT2 : HasTypeBPure H bud env U v M P
      [wpMinorTyK symNat b0Nat b1Nat workCap, wpMotTyK.instL [l]]
      (.forallE (wpCtorTyK symNat b0Nat b1Nat workCap)
        (VExpr.apps (.bvar 2) [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
          .bvar 0])) (.sort (.imax .zero l)) :=
    .forallE (u := .zero) (w := l) trivial hwl H.inBound_zero hBl (ht2P _) hResTy
  have hT1 : HasTypeBPure H bud env U v M P [wpMotTyK.instL [l]]
      (.forallE (wpMinorTyK symNat b0Nat b1Nat workCap)
        (.forallE (wpCtorTyK symNat b0Nat b1Nat workCap)
          (VExpr.apps (.bvar 2) [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
            .bvar 0]))) (.sort (.imax l (.imax .zero l))) :=
    .forallE (u := l) (w := .imax .zero l) hwl ⟨trivial, hwl⟩ hBl hB0l hMinP hT2
  have hTyP : HasTypeBPure H bud env U v M P []
      ((wpKDfK symNat b0Nat b1Nat workCap).type.instL [l])
      (.sort (.imax uMot (.imax l (.imax .zero l)))) := by
    rw [hTyEq]
    exact .forallE (u := uMot) (w := .imax l (.imax .zero l))
      ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩⟩ ⟨hwl, ⟨trivial, hwl⟩⟩
      hBmot hBl0l hMotP hT1
  have hLhsP : HasTypeBPure H bud env U v M P []
      ((wpKDfK symNat b0Nat b1Nat workCap).lhs.instL [l])
      ((wpKDfK symNat b0Nat b1Nat workCap).type.instL [l]) := by
    rw [hLhsEq, hTyEq]
    exact .lam (u := uMot) (w := .imax l (.imax .zero l))
      ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩⟩ ⟨hwl, ⟨trivial, hwl⟩⟩
      hBmot hBl0l hMotP hT1
      (.lam (u := l) (w := .imax .zero l) hwl ⟨trivial, hwl⟩ hBl hB0l hMinP hT2
        (.lam (u := .zero) (w := l) trivial hwl H.inBound_zero hBl (ht2P _) hResTy hLhsBody))
  have hCarStr := gEffCar_gStruct1Type H bud env U v 5 vNameString vNameStringMk hcl hE.hStr
  have hCarBA := gEffCar_gStruct1Type H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hE.hBA
  have hCarN := gEffCar_gNatType H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN hE.hStr.hokS
  have hNatM : ∀ n, H.mem (gNatElem H n H.empty) (gNatCar H bud env U v) := fun n =>
    (mem_gNatCar_iff H bud env U v).mpr
      ⟨n, H.empty, (mem_gNatBaseCar_iff H bud env U v).mpr (Or.inl rfl), rfl⟩
  have hEvMot : gEval H bud env U v M [] (wpMotTyK.instL [l]) =
      gPi H bud env U v (gStrTy H bud env U v) fun s =>
        gPi H bud env U v (gBATy H bud env U v) fun b0 =>
          gPi H bud env U v (gBATy H bud env U v) fun b1 =>
            gPi H bud env U v (gNatType H bud env U v) fun w =>
              gPi H bud env U v (gWpType H bud env U v s b0 b1 w) fun _ =>
                gSort H bud env U v l := by
    simp only [wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, VLevel.inst,
      List.map_nil, List.getD_cons_zero, gEval, hMStr, hMBA, hMU, hMWp, List.getD_cons_succ]
    refine gPi_congr H bud env U v fun s hs => gPi_congr H bud env U v fun b0 hb0 =>
      gPi_congr H bud env U v fun b1 hb1 => gPi_congr H bud env U v fun w hw => ?_
    unfold gWpVal
    rw [gApp_gLam H bud env U v hs, gApp_gLam H bud env U v hb0, gApp_gLam H bud env U v hb1,
      gApp_gLam H bud env U v hw]
  have hEvCtor : ∀ ρ, gEval H bud env U v M ρ (wpCtorTyK symNat b0Nat b1Nat workCap) =
      gWpType H bud env U v (gNatElem H symNat H.empty) (gNatElem H b0Nat H.empty)
        (gNatElem H b1Nat H.empty) (gNatElem H workCap H.empty) := fun ρ => by
    simp only [wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, hMWp,
      gEval_vSymExpr H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN hE.hStr.hokS hMZ hMS
        hMSmk,
      gEval_vBAExpr H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN hE.hStr.hokS hMZ hMS
        hMBmk,
      gEval_trNatLit H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN hE.hStr.hokS hMZ hMS]
    unfold gWpVal
    rw [gApp_gLam H bud env U v (hCarStr.symm ▸ hNatM symNat),
      gApp_gLam H bud env U v (hCarBA.symm ▸ hNatM b0Nat),
      gApp_gLam H bud env U v (hCarBA.symm ▸ hNatM b1Nat),
      gApp_gLam H bud env U v (hCarN.symm ▸ hNatM workCap)]
  have hEvEq : gEval H bud env U v M [] ((wpKDfK symNat b0Nat b1Nat workCap).lhs.instL [l]) =
      gEval H bud env U v M [] ((wpKDfK symNat b0Nat b1Nat workCap).rhs.instL [l]) := by
    rw [hLhsEq, hRhsEq]
    simp only [gEval, hEvMot, wpMinorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, hMCtor,
      hMRec, hEvCtor, List.getD_cons_zero, List.getD_cons_succ,
      gEval_vSymExpr H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN hE.hStr.hokS hMZ hMS
        hMSmk,
      gEval_vBAExpr H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN hE.hStr.hokS hMZ hMS
        hMBmk,
      gEval_trNatLit H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN hE.hStr.hokS hMZ hMS]
    refine gLam_congr H bud env U v fun mot hm => gLam_congr H bud env U v fun minor hmin =>
      gLam_congr H bud env U v fun h hh => ?_
    unfold gWpRecVal
    rw [gApp_gLam H bud env U v hm, gApp_gLam H bud env U v hmin,
      gApp_gLam H bud env U v (hCarStr.symm ▸ hNatM symNat),
      gApp_gLam H bud env U v (hCarBA.symm ▸ hNatM b0Nat),
      gApp_gLam H bud env U v (hCarBA.symm ▸ hNatM b1Nat),
      gApp_gLam H bud env U v (hCarN.symm ▸ hNatM workCap),
      gApp_gLam H bud env U v hh, ite_eq_left ⟨rfl, rfl, rfl, rfl⟩]
  exact gDefEq_ok_of_lam_lhs_pure H bud env U v hcl hvPos hOk hE.hdK rfl
    (fun _ h => by simp at h; exact h ▸ hwl) (by simpa using hokK) hLhsEq hRhsEq
    (uT := .imax uMot (.imax l (.imax .zero l)))
    ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩⟩, ⟨hwl, ⟨trivial, hwl⟩⟩⟩
    hBtot hTyP hLhsP hEvEq

/-! ## 3. Glued `evalNativeBinRc` (`#8`), `bvSolveRc` (`#9`), & `kissat_unsat_ok` (`#10`) -/

@[expose] noncomputable def gEvalBinVal (stubRet : Nat) : H.Val :=
  gLam H bud env U v (gStrTy H bud env U v) fun s =>
    gLam H bud env U v (gBATy H bud env U v) fun b0 =>
      gLam H bud env U v (gBATy H bud env U v) fun b1 =>
        gLam H bud env U v (gNatType H bud env U v) fun w =>
          gLam H bud env U v (gWpType H bud env U v s b0 b1 w) fun _ =>
            gNatElem H stubRet H.empty

@[expose] noncomputable def gBvSolveVal (symNat stubRet : Nat) : H.Val :=
  gLam H bud env U v (gBATy H bud env U v) fun b0 =>
    gLam H bud env U v (gBATy H bud env U v) fun b1 =>
      gLam H bud env U v (gNatType H bud env U v) fun w =>
        gLam H bud env U v (gWpType H bud env U v (gNatElem H symNat H.empty) b0 b1 w) fun _ =>
          gNatElem H stubRet H.empty

theorem gEvalBin_const_and_defeq_ok {M : VName → List VLevel → H.Val} (hcl : env.Closed)
    (hvPos : ∀ i < U, 1 ≤ v i) {symNat b0Nat b1Nat workCap stubRet : Nat}
    (hE : GWpEnv bud env symNat b0Nat b1Nat workCap)
    (hcEv : env.constants vNameEvalNativeBinRc = some ⟨0, vEvalBinTy⟩)
    (hdEv : env.defeqs (vEvalBinDf stubRet))
    (hokEv : bud.okConst vNameEvalNativeBinRc []) (hokDEv : bud.okDefEq (vEvalBinDf stubRet) [])
    (hMN : M vNameNat [] = gNatType H bud env U v) (hMZ : M vNameNatZero [] = gNatZero H)
    (hMS : M vNameNatSucc [] = gNatSuccVal H bud env U v)
    (hMStr : M vNameString [] = gStrTy H bud env U v)
    (hMU : M vNameUInt64W [] = gNatType H bud env U v)
    (hMBA : M vNameByteArray [] = gBATy H bud env U v)
    (hMWp : M vNameNativeBinWp [] = gWpVal H bud env U v)
    (hMEv : M vNameEvalNativeBinRc [] = gEvalBinVal H bud env U v stubRet) (hB2 : InBound 2) :
    GConstOkAt H bud env U v M vNameEvalNativeBinRc ⟨0, vEvalBinTy⟩ [] ∧
    GDefEqOkAt H bud env U v M (vEvalBinDf stubRet) [] := by
  let P : VName → List VLevel → Prop := fun c ls =>
    (c = vNameNat ∨ c = vNameNatZero ∨ c = vNameNatSucc ∨ c = vNameString ∨ c = vNameUInt64W ∨
     c = vNameByteArray ∨ c = vNameNativeBinWp) ∧ ls = []
  have hOk : ∀ {c ci ls'}, env.constants c = some ci → ls'.length = ci.uvars →
      (∀ l' ∈ ls', l'.WF U) → bud.okConst c (ls'.map (VLevel.eval v)) → P c ls' →
      GConstOkAt H bud env U v M c ci ls' := by
    rintro c ci ls' hc _ _ _ ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
    · rw [hE.hStr.hcN] at hc; injection hc with hci; subst hci
      exact gNat_const_ok H bud env U v hcl hvPos hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN
        hE.hStr.hokS hMN hB2
    · rw [hE.hcZ] at hc; injection hc with hci; subst hci
      exact gNatZero_const_ok H bud env U v hcl hE.hStr.hcN hE.hcZ hE.hStr.hcS hE.hStr.hokN
        hE.hokZ hE.hStr.hokS hMN hMZ
    · rw [hE.hStr.hcS] at hc; injection hc with hci; subst hci
      exact gNatSucc_const_ok H bud env U v hcl hvPos hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN
        hE.hStr.hokS hMN hMS hB2
    · rw [hE.hStr.hcT] at hc; injection hc with hci; subst hci
      exact gStruct1_const_ok H bud env U v 5 vNameString vNameStringMk hcl hvPos hE.hStr hMStr hB2
    · rw [hE.hcU] at hc; injection hc with hci; subst hci
      exact gUInt64_const_ok H bud env U v hcl hvPos hE.hStr.hcN hE.hStr.hcS hE.hdU hE.hStr.hokN
        hE.hStr.hokS hE.hokDU hMN hMU hB2
    · rw [hE.hBA.hcT] at hc; injection hc with hci; subst hci
      exact gStruct1_const_ok H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hvPos hE.hBA
        hMBA hB2
    · rw [hE.hcWp] at hc; injection hc with hci; subst hci
      exact gWp_const_ok H bud env U v hcl hvPos hE hMN hMStr hMU hMBA hMWp hB2
  have hStr : ∀ Γ, HasTypeBPure H bud env U v M P Γ (.const vNameString []) (.sort (.succ .zero)) :=
    fun _ => .const hE.hStr.hcT rfl (fun _ h => nomatch h) hE.hStr.hokT
      ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
  have hBA : ∀ Γ, HasTypeBPure H bud env U v M P Γ (.const vNameByteArray [])
      (.sort (.succ .zero)) :=
    fun _ => .const hE.hBA.hcT rfl (fun _ h => nomatch h) hE.hBA.hokT
      ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), rfl⟩
  have hU : ∀ Γ, HasTypeBPure H bud env U v M P Γ (.const vNameUInt64W []) (.sort (.succ .zero)) :=
    fun _ => .const hE.hcU rfl (fun _ h => nomatch h) hE.hokU
      ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩
  let Γ4 := [VExpr.const vNameUInt64W [], .const vNameByteArray [], .const vNameByteArray [],
    .const vNameString []]
  have hWp4 : HasTypeBPure H bud env U v M P Γ4
      (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
      (.sort .zero) := by
    have h0 : HasTypeBPure H bud env U v M P Γ4 (.const vNameNativeBinWp []) wpIndTyK :=
      .const hE.hcWp rfl (fun _ h => nomatch h) hE.hokWp
        ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), rfl⟩
    have h1 := HasTypeBPure.app h0 (by
      simpa [Γ4, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U)
        (v := v) (M := M) (Pconst := P) (Γ := Γ4) (.succ (.succ (.succ .zero))))
    simp [VExpr.inst] at h1
    have h2 := HasTypeBPure.app h1 (by
      simpa [Γ4, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U)
        (v := v) (M := M) (Pconst := P) (Γ := Γ4) (.succ (.succ .zero)))
    simp [VExpr.inst] at h2
    have h3 := HasTypeBPure.app h2 (by
      simpa [Γ4, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U)
        (v := v) (M := M) (Pconst := P) (Γ := Γ4) (.succ .zero))
    simp [VExpr.inst] at h3
    have h4 := HasTypeBPure.app h3 (by
      simpa [Γ4, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U)
        (v := v) (M := M) (Pconst := P) (Γ := Γ4) .zero)
    simpa [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using h4
  let u0 := VLevel.imax .zero (.succ .zero)
  let u1 := VLevel.imax (.succ .zero) u0
  let u2 := VLevel.imax (.succ .zero) u1
  let u3 := VLevel.imax (.succ .zero) u2
  let u4 := VLevel.imax (.succ .zero) u3
  have hB0 : InBound (u0.eval v) := by simpa [u0, VLevel.eval] using H.inBound_one
  have hB1 : InBound (u1.eval v) := by simpa [u1, u0, VLevel.eval] using H.inBound_one
  have hB2' : InBound (u2.eval v) := by simpa [u2, u1, u0, VLevel.eval] using H.inBound_one
  have hB3 : InBound (u3.eval v) := by simpa [u3, u2, u1, u0, VLevel.eval] using H.inBound_one
  have hB4 : InBound (u4.eval v) := by simpa [u4, u3, u2, u1, u0, VLevel.eval] using H.inBound_one
  have hT4 : HasTypeBPure H bud env U v M P Γ4
      (.forallE (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
        (.const vNameUInt64W [])) (.sort u0) :=
    .forallE (u := .zero) (w := .succ .zero) trivial trivial H.inBound_zero H.inBound_one
      hWp4 (hU _)
  have hT3 : HasTypeBPure H bud env U v M P
      [.const vNameByteArray [], .const vNameByteArray [], .const vNameString []]
      (.forallE (.const vNameUInt64W [])
        (.forallE (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
          (.const vNameUInt64W []))) (.sort u1) :=
    .forallE (u := .succ .zero) (w := u0) trivial ⟨trivial, trivial⟩ H.inBound_one hB0 (hU _) hT4
  have hT2 : HasTypeBPure H bud env U v M P [.const vNameByteArray [], .const vNameString []]
      (.forallE (.const vNameByteArray []) (.forallE (.const vNameUInt64W [])
        (.forallE (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
          (.const vNameUInt64W [])))) (.sort u2) :=
    .forallE (u := .succ .zero) (w := u1) trivial ⟨trivial, ⟨trivial, trivial⟩⟩ H.inBound_one hB1
      (hBA _) hT3
  have hT1 : HasTypeBPure H bud env U v M P [.const vNameString []]
      (.forallE (.const vNameByteArray []) (.forallE (.const vNameByteArray [])
        (.forallE (.const vNameUInt64W [])
          (.forallE (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
            (.const vNameUInt64W []))))) (.sort u3) :=
    .forallE (u := .succ .zero) (w := u2) trivial ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩
      H.inBound_one hB2' (hBA _) hT2
  have hTyP : HasTypeBPure H bud env U v M P [] vEvalBinTy (.sort u4) :=
    .forallE (u := .succ .zero) (w := u3) trivial
      ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩ H.inBound_one hB3 (hStr []) hT1
  have hBodyP : HasTypeBPure H bud env U v M P
      (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0] :: Γ4)
      (trNatLit stubRet) (.const vNameUInt64W []) :=
    hasTypeBPure_natToU64 H bud env U v hE hMN hMU ⟨Or.inl rfl, rfl⟩
      ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩
      (hasTypeBPure_trNatLit H bud env U v hE ⟨Or.inr (Or.inl rfl), rfl⟩
        ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩ _ stubRet)
  have hValP : HasTypeBPure H bud env U v M P [] (vEvalBinVal stubRet) vEvalBinTy :=
    .lam (u := .succ .zero) (w := u3) trivial ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩
      H.inBound_one hB3 (hStr []) hT1
      (.lam (u := .succ .zero) (w := u2) trivial ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩
        H.inBound_one hB2' (hBA _) hT2
        (.lam (u := .succ .zero) (w := u1) trivial ⟨trivial, ⟨trivial, trivial⟩⟩ H.inBound_one hB1
          (hBA _) hT3
          (.lam (u := .succ .zero) (w := u0) trivial ⟨trivial, trivial⟩ H.inBound_one hB0 (hU _)
            hT4 (.lam (u := .zero) (w := .succ .zero) trivial trivial H.inBound_zero H.inBound_one
              hWp4 (hU _) hBodyP))))
  have hInstTy : vEvalBinTy.instL [] = vEvalBinTy := by
    simp [vEvalBinTy, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL]
  have hInstVal : (vEvalBinVal stubRet).instL [] = vEvalBinVal stubRet := by
    simp [vEvalBinVal, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, trNatLit_instL]
  have hEvVal : gEval H bud env U v M [] (vEvalBinVal stubRet) =
      gEvalBinVal H bud env U v stubRet := by
    simp only [vEvalBinVal, gEvalBinVal, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval,
      hMStr, hMBA, hMU, hMWp, List.getD_cons_zero, List.getD_cons_succ,
      gEval_trNatLit H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN hE.hStr.hokS hMZ hMS]
    refine gLam_congr H bud env U v fun s hs => gLam_congr H bud env U v fun b0 hb0 =>
      gLam_congr H bud env U v fun b1 hb1 => gLam_congr H bud env U v fun w hw => ?_
    have hWpApp : gApp H (gApp H (gApp H (gApp H (gWpVal H bud env U v) s) b0) b1) w =
        gWpType H bud env U v s b0 b1 w := by
      unfold gWpVal
      rw [gApp_gLam H bud env U v hs, gApp_gLam H bud env U v hb0, gApp_gLam H bud env U v hb1,
        gApp_gLam H bud env U v hw]
    rw [hWpApp]
  have hConstOk : GConstOkAt H bud env U v M vNameEvalNativeBinRc ⟨0, vEvalBinTy⟩ [] :=
    gDefn_const_ok_of_pure H bud env U v hcl hvPos hOk (uT := u4)
      ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩⟩ hB4 hInstTy hInstVal hTyP
      hValP (hMEv.trans hEvVal.symm) hdEv hokDEv
  refine ⟨hConstOk, ?_⟩
  let P2 : VName → List VLevel → Prop := fun c ls => P c ls ∨ (c = vNameEvalNativeBinRc ∧ ls = [])
  have hOk2 : ∀ {c ci ls'}, env.constants c = some ci → ls'.length = ci.uvars →
      (∀ l' ∈ ls', l'.WF U) → bud.okConst c (ls'.map (VLevel.eval v)) → P2 c ls' →
      GConstOkAt H bud env U v M c ci ls' := by
    rintro c ci ls' hc hl hw hok (h1 | ⟨rfl, rfl⟩)
    · exact hOk hc hl hw hok h1
    · rw [hcEv] at hc; injection hc with hci; subst hci; exact hConstOk
  have hMono : ∀ {Γ e T}, HasTypeBPure H bud env U v M P Γ e T →
      HasTypeBPure H bud env U v M P2 Γ e T := by
    intro Γ e T h; induction h with
    | bvar hl => exact .bvar hl
    | sort hw hb => exact .sort hw hb
    | const hc hl hw hok hp => exact .const hc hl hw hok (Or.inl hp)
    | app _ _ ihf iha => exact .app ihf iha
    | lam hu hw hbu hbw _ _ _ ihA ihB ihb => exact .lam hu hw hbu hbw ihA ihB ihb
    | forallE hu hw hbu hbw _ _ ihA ihB => exact .forallE hu hw hbu hbw ihA ihB
    | castEq hu hbu _ _ he hs _ ihA ihB ihe => exact .castEq hu hbu ihA ihB he hs ihe
  exact gDefEq_ok_of_pure H bud env U v hcl hvPos hOk2 (df := vEvalBinDf stubRet) (ls := [])
    (uT := u4) ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩⟩ hB4
    (by simpa [vEvalBinDf, hInstTy] using hMono hTyP)
    (by
      simpa [vEvalBinDf, VExpr.instL, hInstTy] using HasTypeBPure.const (H := H) (bud := bud)
        (env := env) (U := U) (v := v) (M := M) (Pconst := P2) (Γ := []) (ls := []) hcEv rfl
        (fun _ h => nomatch h) hokEv (Or.inr ⟨rfl, rfl⟩))
    (by simpa [vEvalBinDf, hInstTy, hInstVal] using hMono hValP)
    (by simpa [vEvalBinDf, VExpr.instL, hInstVal, gEval, hMEv] using hEvVal.symm)

theorem gBvSolve_const_and_defeq_ok {M : VName → List VLevel → H.Val} (hcl : env.Closed)
    (hvPos : ∀ i < U, 1 ≤ v i) {symNat b0Nat b1Nat workCap stubRet : Nat}
    (hE : GWpEnv bud env symNat b0Nat b1Nat workCap)
    (hcEv : env.constants vNameEvalNativeBinRc = some ⟨0, vEvalBinTy⟩)
    (hdEv : env.defeqs (vEvalBinDf stubRet))
    (hokEv : bud.okConst vNameEvalNativeBinRc []) (hokDEv : bud.okDefEq (vEvalBinDf stubRet) [])
    (hcBv : env.constants vNameBvSolveRc = some ⟨0, vBvSolveTy symNat⟩)
    (hdBv : env.defeqs (vBvSolveDf symNat))
    (hokBv : bud.okConst vNameBvSolveRc []) (hokDBv : bud.okDefEq (vBvSolveDf symNat) [])
    (hMN : M vNameNat [] = gNatType H bud env U v) (hMZ : M vNameNatZero [] = gNatZero H)
    (hMS : M vNameNatSucc [] = gNatSuccVal H bud env U v)
    (hMStr : M vNameString [] = gStrTy H bud env U v)
    (hMSmk : M vNameStringMk [] = gStruct1CtorVal H bud env U v)
    (hMU : M vNameUInt64W [] = gNatType H bud env U v)
    (hMBA : M vNameByteArray [] = gBATy H bud env U v)
    (hMWp : M vNameNativeBinWp [] = gWpVal H bud env U v)
    (hMEv : M vNameEvalNativeBinRc [] = gEvalBinVal H bud env U v stubRet)
    (hMBv : M vNameBvSolveRc [] = gBvSolveVal H bud env U v symNat stubRet) (hB2 : InBound 2) :
    GConstOkAt H bud env U v M vNameBvSolveRc ⟨0, vBvSolveTy symNat⟩ [] ∧
    GDefEqOkAt H bud env U v M (vBvSolveDf symNat) [] := by
  let P : VName → List VLevel → Prop := fun c ls =>
    (c = vNameNat ∨ c = vNameNatZero ∨ c = vNameNatSucc ∨ c = vNameString ∨ c = vNameStringMk ∨
     c = vNameUInt64W ∨ c = vNameByteArray ∨ c = vNameNativeBinWp ∨
     c = vNameEvalNativeBinRc) ∧ ls = []
  have hOk : ∀ {c ci ls'}, env.constants c = some ci → ls'.length = ci.uvars →
      (∀ l' ∈ ls', l'.WF U) → bud.okConst c (ls'.map (VLevel.eval v)) → P c ls' →
      GConstOkAt H bud env U v M c ci ls' := by
    rintro c ci ls' hc _ _ _ ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
    · rw [hE.hStr.hcN] at hc; injection hc with hci; subst hci
      exact gNat_const_ok H bud env U v hcl hvPos hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN
        hE.hStr.hokS hMN hB2
    · rw [hE.hcZ] at hc; injection hc with hci; subst hci
      exact gNatZero_const_ok H bud env U v hcl hE.hStr.hcN hE.hcZ hE.hStr.hcS hE.hStr.hokN
        hE.hokZ hE.hStr.hokS hMN hMZ
    · rw [hE.hStr.hcS] at hc; injection hc with hci; subst hci
      exact gNatSucc_const_ok H bud env U v hcl hvPos hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN
        hE.hStr.hokS hMN hMS hB2
    · rw [hE.hStr.hcT] at hc; injection hc with hci; subst hci
      exact gStruct1_const_ok H bud env U v 5 vNameString vNameStringMk hcl hvPos hE.hStr hMStr hB2
    · rw [hE.hStr.hcC] at hc; injection hc with hci; subst hci
      exact gStruct1Ctor_const_ok H bud env U v 5 vNameString vNameStringMk hcl hvPos hE.hStr hMN
        hMStr hMSmk hB2
    · rw [hE.hcU] at hc; injection hc with hci; subst hci
      exact gUInt64_const_ok H bud env U v hcl hvPos hE.hStr.hcN hE.hStr.hcS hE.hdU hE.hStr.hokN
        hE.hStr.hokS hE.hokDU hMN hMU hB2
    · rw [hE.hBA.hcT] at hc; injection hc with hci; subst hci
      exact gStruct1_const_ok H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hvPos hE.hBA
        hMBA hB2
    · rw [hE.hcWp] at hc; injection hc with hci; subst hci
      exact gWp_const_ok H bud env U v hcl hvPos hE hMN hMStr hMU hMBA hMWp hB2
    · rw [hcEv] at hc; injection hc with hci; subst hci
      exact (gEvalBin_const_and_defeq_ok H bud env U v hcl hvPos hE hcEv hdEv hokEv hokDEv
        hMN hMZ hMS hMStr hMU hMBA hMWp hMEv hB2).1
  have hBA : ∀ Γ, HasTypeBPure H bud env U v M P Γ (.const vNameByteArray [])
      (.sort (.succ .zero)) :=
    fun _ => .const hE.hBA.hcT rfl (fun _ h => nomatch h) hE.hBA.hokT
      ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), rfl⟩
  have hU : ∀ Γ, HasTypeBPure H bud env U v M P Γ (.const vNameUInt64W []) (.sort (.succ .zero)) :=
    fun _ => .const hE.hcU rfl (fun _ h => nomatch h) hE.hokU
      ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), rfl⟩
  have hSym : ∀ Γ, HasTypeBPure H bud env U v M P Γ (vSymExpr symNat) (.const vNameString []) :=
    fun Γ => by
      have hC : HasTypeBPure H bud env U v M P Γ (.const vNameStringMk [])
          (.forallE (.const vNameNat []) (.const vNameString [])) :=
        .const hE.hStr.hcC rfl (fun _ h => nomatch h) hE.hStr.hokC
          ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩
      simpa [vSymExpr, VExpr.inst] using HasTypeBPure.app hC (hasTypeBPure_trNatLit H bud env U v
        hE ⟨Or.inr (Or.inl rfl), rfl⟩ ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩ Γ symNat)
  let Γ3 := [VExpr.const vNameUInt64W [], .const vNameByteArray [], .const vNameByteArray []]
  have hWp3 : HasTypeBPure H bud env U v M P Γ3
      (VExpr.apps (.const vNameNativeBinWp []) [vSymExpr symNat, .bvar 2, .bvar 1, .bvar 0])
      (.sort .zero) := by
    have h0 : HasTypeBPure H bud env U v M P Γ3 (.const vNameNativeBinWp []) wpIndTyK :=
      .const hE.hcWp rfl (fun _ h => nomatch h) hE.hokWp
        ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), rfl⟩
    have h1 := HasTypeBPure.app h0 (hSym Γ3); simp [VExpr.inst] at h1
    have h2 := HasTypeBPure.app h1 (by
      simpa [Γ3, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U)
        (v := v) (M := M) (Pconst := P) (Γ := Γ3) (.succ (.succ .zero)))
    simp [VExpr.inst] at h2
    have h3 := HasTypeBPure.app h2 (by
      simpa [Γ3, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U)
        (v := v) (M := M) (Pconst := P) (Γ := Γ3) (.succ .zero))
    simp [VExpr.inst] at h3
    have h4 := HasTypeBPure.app h3 (by
      simpa [Γ3, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U)
        (v := v) (M := M) (Pconst := P) (Γ := Γ3) .zero)
    simpa [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using h4
  let u0 := VLevel.imax .zero (.succ .zero)
  let u1 := VLevel.imax (.succ .zero) u0
  let u2 := VLevel.imax (.succ .zero) u1
  let u3 := VLevel.imax (.succ .zero) u2
  have hB0 : InBound (u0.eval v) := by simpa [u0, VLevel.eval] using H.inBound_one
  have hB1 : InBound (u1.eval v) := by simpa [u1, u0, VLevel.eval] using H.inBound_one
  have hB2' : InBound (u2.eval v) := by simpa [u2, u1, u0, VLevel.eval] using H.inBound_one
  have hB3 : InBound (u3.eval v) := by simpa [u3, u2, u1, u0, VLevel.eval] using H.inBound_one
  have hT3 : HasTypeBPure H bud env U v M P Γ3
      (.forallE (VExpr.apps (.const vNameNativeBinWp [])
        [vSymExpr symNat, .bvar 2, .bvar 1, .bvar 0]) (.const vNameUInt64W [])) (.sort u0) :=
    .forallE (u := .zero) (w := .succ .zero) trivial trivial H.inBound_zero H.inBound_one
      hWp3 (hU _)
  have hT2 : HasTypeBPure H bud env U v M P [.const vNameByteArray [], .const vNameByteArray []]
      (.forallE (.const vNameUInt64W [])
        (.forallE (VExpr.apps (.const vNameNativeBinWp [])
          [vSymExpr symNat, .bvar 2, .bvar 1, .bvar 0]) (.const vNameUInt64W []))) (.sort u1) :=
    .forallE (u := .succ .zero) (w := u0) trivial ⟨trivial, trivial⟩ H.inBound_one hB0 (hU _) hT3
  have hT1 : HasTypeBPure H bud env U v M P [.const vNameByteArray []]
      (.forallE (.const vNameByteArray []) (.forallE (.const vNameUInt64W [])
        (.forallE (VExpr.apps (.const vNameNativeBinWp [])
          [vSymExpr symNat, .bvar 2, .bvar 1, .bvar 0]) (.const vNameUInt64W [])))) (.sort u2) :=
    .forallE (u := .succ .zero) (w := u1) trivial ⟨trivial, ⟨trivial, trivial⟩⟩ H.inBound_one hB1
      (hBA _) hT2
  have hTyP : HasTypeBPure H bud env U v M P [] (vBvSolveTy symNat) (.sort u3) :=
    .forallE (u := .succ .zero) (w := u2) trivial ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩
      H.inBound_one hB2' (hBA _) hT1
  let Γ4 := VExpr.apps (.const vNameNativeBinWp []) [vSymExpr symNat, .bvar 2, .bvar 1, .bvar 0] ::
    Γ3
  have hBodyP : HasTypeBPure H bud env U v M P Γ4
      (VExpr.apps (.const vNameEvalNativeBinRc [])
        [vSymExpr symNat, .bvar 3, .bvar 2, .bvar 1, .bvar 0]) (.const vNameUInt64W []) := by
    have hInstEv : vEvalBinTy.instL [] = vEvalBinTy := by
      simp [vEvalBinTy, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL]
    have h0 : HasTypeBPure H bud env U v M P Γ4 (.const vNameEvalNativeBinRc []) vEvalBinTy := by
      simpa [hInstEv] using HasTypeBPure.const (H := H) (bud := bud) (env := env) (U := U) (v := v)
        (M := M) (Pconst := P) (Γ := Γ4) (ls := []) hcEv rfl (fun _ h => nomatch h) hokEv
        ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))), rfl⟩
    simp only [vEvalBinTy, VExpr.apps, List.foldl_cons, List.foldl_nil] at h0
    have h1 := HasTypeBPure.app h0 (hSym Γ4); simp [VExpr.inst] at h1
    have h2 := HasTypeBPure.app h1 (by
      simpa [Γ4, Γ3, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env)
        (U := U) (v := v) (M := M) (Pconst := P) (Γ := Γ4) (.succ (.succ (.succ .zero))))
    simp [VExpr.inst, vSymExpr_liftN, VExpr.liftN] at h2
    have h3 := HasTypeBPure.app h2 (by
      simpa [Γ4, Γ3, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env)
        (U := U) (v := v) (M := M) (Pconst := P) (Γ := Γ4) (.succ (.succ .zero)))
    simp [VExpr.inst, VExpr.liftN] at h3
    have h4 := HasTypeBPure.app h3 (by
      simpa [Γ4, Γ3, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env)
        (U := U) (v := v) (M := M) (Pconst := P) (Γ := Γ4) (.succ .zero))
    simp [VExpr.inst, vSymExpr_inst, VExpr.liftN] at h4
    have h5 := HasTypeBPure.app h4 (by
      simpa [Γ4, Γ3, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN,
        vSymExpr_liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U)
        (v := v) (M := M) (Pconst := P) (Γ := Γ4) .zero)
    simpa [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using h5
  have hValP : HasTypeBPure H bud env U v M P [] (vBvSolveVal symNat) (vBvSolveTy symNat) :=
    .lam (u := .succ .zero) (w := u2) trivial ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩
      H.inBound_one hB2' (hBA _) hT1
      (.lam (u := .succ .zero) (w := u1) trivial ⟨trivial, ⟨trivial, trivial⟩⟩ H.inBound_one hB1
        (hBA _) hT2
        (.lam (u := .succ .zero) (w := u0) trivial ⟨trivial, trivial⟩ H.inBound_one hB0 (hU _) hT3
          (.lam (u := .zero) (w := .succ .zero) trivial trivial H.inBound_zero H.inBound_one
            hWp3 (hU _) hBodyP)))
  have hInstTy : (vBvSolveTy symNat).instL [] = vBvSolveTy symNat := by
    simp [vBvSolveTy, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, vSymExpr_instL]
  have hInstVal : (vBvSolveVal symNat).instL [] = vBvSolveVal symNat := by
    simp [vBvSolveVal, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, vSymExpr_instL]
  have hCarStr := gEffCar_gStruct1Type H bud env U v 5 vNameString vNameStringMk hcl hE.hStr
  have hNatM : ∀ n, H.mem (gNatElem H n H.empty) (gNatCar H bud env U v) := fun n =>
    (mem_gNatCar_iff H bud env U v).mpr
      ⟨n, H.empty, (mem_gNatBaseCar_iff H bud env U v).mpr (Or.inl rfl), rfl⟩
  have hEvVal : gEval H bud env U v M [] (vBvSolveVal symNat) =
      gBvSolveVal H bud env U v symNat stubRet := by
    simp only [vBvSolveVal, gBvSolveVal, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval,
      hMBA, hMU, hMWp, hMEv, List.getD_cons_zero, List.getD_cons_succ,
      gEval_vSymExpr H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN hE.hStr.hokS hMZ hMS
        hMSmk]
    refine gLam_congr H bud env U v fun b0 hb0 => gLam_congr H bud env U v fun b1 hb1 =>
      gLam_congr H bud env U v fun w hw => ?_
    have hWpApp : gApp H (gApp H (gApp H (gApp H (gWpVal H bud env U v)
        (gNatElem H symNat H.empty)) b0) b1) w =
        gWpType H bud env U v (gNatElem H symNat H.empty) b0 b1 w := by
      unfold gWpVal
      rw [gApp_gLam H bud env U v (hCarStr.symm ▸ hNatM symNat), gApp_gLam H bud env U v hb0,
        gApp_gLam H bud env U v hb1, gApp_gLam H bud env U v hw]
    rw [hWpApp]; refine gLam_congr H bud env U v fun h hh => ?_
    unfold gEvalBinVal
    rw [gApp_gLam H bud env U v (hCarStr.symm ▸ hNatM symNat), gApp_gLam H bud env U v hb0,
      gApp_gLam H bud env U v hb1, gApp_gLam H bud env U v hw, gApp_gLam H bud env U v hh]
  have hConstOk : GConstOkAt H bud env U v M vNameBvSolveRc ⟨0, vBvSolveTy symNat⟩ [] :=
    gDefn_const_ok_of_pure H bud env U v hcl hvPos hOk (uT := u3)
      ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩ hB3 hInstTy hInstVal hTyP hValP
      (hMBv.trans hEvVal.symm) hdBv hokDBv
  refine ⟨hConstOk, ?_⟩
  let P2 : VName → List VLevel → Prop := fun c ls => P c ls ∨ (c = vNameBvSolveRc ∧ ls = [])
  have hOk2 : ∀ {c ci ls'}, env.constants c = some ci → ls'.length = ci.uvars →
      (∀ l' ∈ ls', l'.WF U) → bud.okConst c (ls'.map (VLevel.eval v)) → P2 c ls' →
      GConstOkAt H bud env U v M c ci ls' := by
    rintro c ci ls' hc hl hw hok (h1 | ⟨rfl, rfl⟩)
    · exact hOk hc hl hw hok h1
    · rw [hcBv] at hc; injection hc with hci; subst hci; exact hConstOk
  have hMono : ∀ {Γ e T}, HasTypeBPure H bud env U v M P Γ e T →
      HasTypeBPure H bud env U v M P2 Γ e T := by
    intro Γ e T h; induction h with
    | bvar hl => exact .bvar hl
    | sort hw hb => exact .sort hw hb
    | const hc hl hw hok hp => exact .const hc hl hw hok (Or.inl hp)
    | app _ _ ihf iha => exact .app ihf iha
    | lam hu hw hbu hbw _ _ _ ihA ihB ihb => exact .lam hu hw hbu hbw ihA ihB ihb
    | forallE hu hw hbu hbw _ _ ihA ihB => exact .forallE hu hw hbu hbw ihA ihB
    | castEq hu hbu _ _ he hs _ ihA ihB ihe => exact .castEq hu hbu ihA ihB he hs ihe
  exact gDefEq_ok_of_pure H bud env U v hcl hvPos hOk2 (df := vBvSolveDf symNat) (ls := [])
    (uT := u3) ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩ hB3
    (by simpa [vBvSolveDf, hInstTy] using hMono hTyP)
    (by
      simpa [vBvSolveDf, VExpr.instL, hInstTy] using HasTypeBPure.const (H := H) (bud := bud)
        (env := env) (U := U) (v := v) (M := M) (Pconst := P2) (Γ := []) (ls := []) hcBv rfl
        (fun _ h => nomatch h) hokBv (Or.inr ⟨rfl, rfl⟩))
    (by simpa [vBvSolveDf, hInstTy, hInstVal] using hMono hValP)
    (by simpa [vBvSolveDf, VExpr.instL, hInstVal, gEval, hMBv] using hEvVal.symm)

theorem gThm_const_ok {M : VName → List VLevel → H.Val} (hcl : env.Closed)
    (hvPos : ∀ i < U, 1 ≤ v i) {symNat b0Nat b1Nat workCap ret : Nat}
    (hE : GWpEnv bud env symNat b0Nat b1Nat workCap) (hEqE : GEqEnv env)
    (hokEq1 : bud.okConst vNameEq [1])
    (hcEv : env.constants vNameEvalNativeBinRc = some ⟨0, vEvalBinTy⟩)
    (hdEv : env.defeqs (vEvalBinDf ret))
    (hokEv : bud.okConst vNameEvalNativeBinRc []) (hokDEv : bud.okDefEq (vEvalBinDf ret) [])
    (hcThm : env.constants vNameKissatUnsatOk =
      some ⟨0, vThmTy symNat b0Nat b1Nat workCap ret⟩)
    (hokThm : bud.okConst vNameKissatUnsatOk [])
    (hMN : M vNameNat [] = gNatType H bud env U v) (hMZ : M vNameNatZero [] = gNatZero H)
    (hMS : M vNameNatSucc [] = gNatSuccVal H bud env U v)
    (hMStr : M vNameString [] = gStrTy H bud env U v)
    (hMSmk : M vNameStringMk [] = gStruct1CtorVal H bud env U v)
    (hMU : M vNameUInt64W [] = gNatType H bud env U v)
    (hMBA : M vNameByteArray [] = gBATy H bud env U v)
    (hMBmk : M vNameByteArrayMk [] = gStruct1CtorVal H bud env U v)
    (hMEq1 : M vNameEq [.succ .zero] = gEqVal H bud env U v (.succ .zero))
    (hMWp : M vNameNativeBinWp [] = gWpVal H bud env U v)
    (hMCtor : M vNameNativeBinWpCtor [] = H.empty)
    (hMEv : M vNameEvalNativeBinRc [] = gEvalBinVal H bud env U v ret)
    (hMThm : M vNameKissatUnsatOk [] = H.empty) (hB2 : InBound 2) :
    GConstOkAt H bud env U v M vNameKissatUnsatOk
      ⟨0, vThmTy symNat b0Nat b1Nat workCap ret⟩ [] := by
  let P : VName → List VLevel → Prop := fun c ls =>
    ((c = vNameNat ∨ c = vNameNatZero ∨ c = vNameNatSucc ∨ c = vNameString ∨ c = vNameStringMk ∨
      c = vNameUInt64W ∨ c = vNameByteArray ∨ c = vNameByteArrayMk ∨ c = vNameNativeBinWp ∨
      c = vNameNativeBinWpCtor ∨ c = vNameEvalNativeBinRc) ∧ ls = []) ∨
    (c = vNameEq ∧ ls = [.succ .zero])
  have hOk : ∀ {c ci ls'}, env.constants c = some ci → ls'.length = ci.uvars →
      (∀ l' ∈ ls', l'.WF U) → bud.okConst c (ls'.map (VLevel.eval v)) → P c ls' →
      GConstOkAt H bud env U v M c ci ls' := by
    rintro c ci ls' hc _ _ _
      (⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [hE.hStr.hcN] at hc; injection hc with hci; subst hci
      exact gNat_const_ok H bud env U v hcl hvPos hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN
        hE.hStr.hokS hMN hB2
    · rw [hE.hcZ] at hc; injection hc with hci; subst hci
      exact gNatZero_const_ok H bud env U v hcl hE.hStr.hcN hE.hcZ hE.hStr.hcS hE.hStr.hokN
        hE.hokZ hE.hStr.hokS hMN hMZ
    · rw [hE.hStr.hcS] at hc; injection hc with hci; subst hci
      exact gNatSucc_const_ok H bud env U v hcl hvPos hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN
        hE.hStr.hokS hMN hMS hB2
    · rw [hE.hStr.hcT] at hc; injection hc with hci; subst hci
      exact gStruct1_const_ok H bud env U v 5 vNameString vNameStringMk hcl hvPos hE.hStr hMStr hB2
    · rw [hE.hStr.hcC] at hc; injection hc with hci; subst hci
      exact gStruct1Ctor_const_ok H bud env U v 5 vNameString vNameStringMk hcl hvPos hE.hStr hMN
        hMStr hMSmk hB2
    · rw [hE.hcU] at hc; injection hc with hci; subst hci
      exact gUInt64_const_ok H bud env U v hcl hvPos hE.hStr.hcN hE.hStr.hcS hE.hdU hE.hStr.hokN
        hE.hStr.hokS hE.hokDU hMN hMU hB2
    · rw [hE.hBA.hcT] at hc; injection hc with hci; subst hci
      exact gStruct1_const_ok H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hvPos hE.hBA
        hMBA hB2
    · rw [hE.hBA.hcC] at hc; injection hc with hci; subst hci
      exact gStruct1Ctor_const_ok H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hvPos hE.hBA
        hMN hMBA hMBmk hB2
    · rw [hE.hcWp] at hc; injection hc with hci; subst hci
      exact gWp_const_ok H bud env U v hcl hvPos hE hMN hMStr hMU hMBA hMWp hB2
    · rw [hE.hcCtor] at hc; injection hc with hci; subst hci
      exact gWpCtor_const_ok H bud env U v hcl hE hMZ hMS hMSmk hMBmk hMWp hMCtor
    · rw [hcEv] at hc; injection hc with hci; subst hci
      exact (gEvalBin_const_and_defeq_ok H bud env U v hcl hvPos hE hcEv hdEv hokEv hokDEv
        hMN hMZ hMS hMStr hMU hMBA hMWp hMEv hB2).1
    · rw [hEqE.hcEq] at hc; injection hc with hci; subst hci
      exact gEq_const_ok H bud env U v hcl hvPos hEqE (l := .succ .zero) trivial
        (by simpa [VLevel.eval] using hB2) (by simpa [VLevel.eval] using hokEq1) hMEq1
  have hSym : HasTypeBPure H bud env U v M P [] (vSymExpr symNat) (.const vNameString []) := by
    have hC : HasTypeBPure H bud env U v M P [] (.const vNameStringMk [])
        (.forallE (.const vNameNat []) (.const vNameString [])) :=
      .const hE.hStr.hcC rfl (fun _ h => nomatch h) hE.hStr.hokC
        (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩)
    simpa [vSymExpr, VExpr.inst] using HasTypeBPure.app hC (hasTypeBPure_trNatLit H bud env U v hE
      (Or.inl ⟨Or.inr (Or.inl rfl), rfl⟩) (Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩) [] symNat)
  have hBA : ∀ n, HasTypeBPure H bud env U v M P [] (vBAExpr n) (.const vNameByteArray []) :=
    fun n => by
      have hC : HasTypeBPure H bud env U v M P [] (.const vNameByteArrayMk [])
          (.forallE (.const vNameNat []) (.const vNameByteArray [])) :=
        .const hE.hBA.hcC rfl (fun _ h => nomatch h) hE.hBA.hokC
          (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), rfl⟩)
      simpa [vBAExpr, VExpr.inst] using HasTypeBPure.app hC (hasTypeBPure_trNatLit H bud env U v hE
        (Or.inl ⟨Or.inr (Or.inl rfl), rfl⟩) (Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩) [] n)
  have hW : ∀ n, HasTypeBPure H bud env U v M P [] (trNatLit n) (.const vNameUInt64W []) :=
    fun n => hasTypeBPure_natToU64 H bud env U v hE hMN hMU (Or.inl ⟨Or.inl rfl, rfl⟩)
      (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), rfl⟩)
      (hasTypeBPure_trNatLit H bud env U v hE (Or.inl ⟨Or.inr (Or.inl rfl), rfl⟩)
        (Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩) [] n)
  have hCtor : HasTypeBPure H bud env U v M P [] (.const vNameNativeBinWpCtor [])
      (wpCtorTyK symNat b0Nat b1Nat workCap) := by
    have hInst : (wpCtorTyK symNat b0Nat b1Nat workCap).instL [] =
        wpCtorTyK symNat b0Nat b1Nat workCap := by
      simp [wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, vSymExpr_instL,
        vBAExpr_instL, trNatLit_instL]
    simpa [hInst] using HasTypeBPure.const (H := H) (bud := bud) (env := env) (U := U) (v := v)
      (M := M) (Pconst := P) (Γ := []) (ls := []) hE.hcCtor rfl (fun _ h => nomatch h) hE.hokCtor
      (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl rfl))))))))), rfl⟩)
  have hEvLhs : HasTypeBPure H bud env U v M P []
      (VExpr.apps (.const vNameEvalNativeBinRc [])
        [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
         .const vNameNativeBinWpCtor []]) (.const vNameUInt64W []) := by
    have hInstEv : vEvalBinTy.instL [] = vEvalBinTy := by
      simp [vEvalBinTy, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL]
    have h0 : HasTypeBPure H bud env U v M P [] (.const vNameEvalNativeBinRc []) vEvalBinTy := by
      simpa [hInstEv] using HasTypeBPure.const (H := H) (bud := bud) (env := env) (U := U) (v := v)
        (M := M) (Pconst := P) (Γ := []) (ls := []) hcEv rfl (fun _ h => nomatch h) hokEv
        (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr rfl))))))))), rfl⟩)
    simp only [vEvalBinTy, VExpr.apps, List.foldl_cons, List.foldl_nil] at h0
    have h1 := HasTypeBPure.app h0 hSym; simp [VExpr.inst] at h1
    have h2 := HasTypeBPure.app h1 (hBA b0Nat); simp [VExpr.inst, vSymExpr_liftN] at h2
    have h3 := HasTypeBPure.app h2 (hBA b1Nat)
    simp [VExpr.inst, vBAExpr_liftN] at h3
    have h4 := HasTypeBPure.app h3 (hW workCap)
    simp [VExpr.inst, vSymExpr_inst, vBAExpr_inst, trNatLit_liftN] at h4
    have h5 := HasTypeBPure.app h4
      (by simpa [wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil] using hCtor)
    simpa [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using h5
  have hTyP : HasTypeBPure H bud env U v M P [] (vThmTy symNat b0Nat b1Nat workCap ret)
      (.sort .zero) := by
    have hEqC : HasTypeBPure H bud env U v M P [] (.const vNameEq [.succ .zero])
        (eqIndTyK.instL [.succ .zero]) :=
      .const hEqE.hcEq rfl (fun _ h => by simp at h; subst h; trivial)
        (by simpa [VLevel.eval] using hokEq1) (Or.inr ⟨rfl, rfl⟩)
    simp only [eqIndTyK, VExpr.instL, VLevel.inst, List.getD_cons_zero] at hEqC
    have h1 := HasTypeBPure.app hEqC
      (.const (ls := []) hE.hcU rfl (fun _ h => nomatch h) hE.hokU
        (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), rfl⟩))
    simp [VExpr.inst] at h1
    have h2 := HasTypeBPure.app h1 hEvLhs; simp [VExpr.inst] at h2
    simpa [vThmTy, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using
      HasTypeBPure.app h2 (hW ret)
  obtain ⟨hU, hGT, hSp⟩ := gConst_ty_ok_of_pure H bud env U v hcl hvPos hOk (uT := .zero) trivial
    H.inBound_zero hTyP
  have hInst : (vThmTy symNat b0Nat b1Nat workCap ret).instL [] =
      vThmTy symNat b0Nat b1Nat workCap ret := by
    simp [vThmTy, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, VLevel.inst,
      vSymExpr_instL, vBAExpr_instL, trNatLit_instL]
  have hNM := (gNatType_mem_gSortCar H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN
    hE.hStr.hokS).2
  have hCarStr := gEffCar_gStruct1Type H bud env U v 5 vNameString vNameStringMk hcl hE.hStr
  have hCarBA := gEffCar_gStruct1Type H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hE.hBA
  have hCarN := gEffCar_gNatType H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN hE.hStr.hokS
  have hNatM : ∀ n, H.mem (gNatElem H n H.empty) (gNatCar H bud env U v) := fun n =>
    (mem_gNatCar_iff H bud env U v).mpr
      ⟨n, H.empty, (mem_gNatBaseCar_iff H bud env U v).mpr (Or.inl rfl), rfl⟩
  have hCtorM : H.mem H.empty (gEffCar H bud env U v (gWpType H bud env U v
      (gNatElem H symNat H.empty) (gNatElem H b0Nat H.empty) (gNatElem H b1Nat H.empty)
      (gNatElem H workCap H.empty))) := by
    unfold gWpType
    rw [gEffCar_gPropType H bud env U v hcl
      (gWpSynP_isTySyn H bud env U v hcl hE (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat)
        (hNatM workCap))]
    exact H.mem_singleton.mpr rfl
  have hEvThmLhs : gEval H bud env U v M [] (VExpr.apps (.const vNameEvalNativeBinRc [])
      [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
       .const vNameNativeBinWpCtor []]) = gNatElem H ret H.empty := by
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, hMEv, hMCtor,
      gEval_vSymExpr H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN hE.hStr.hokS hMZ hMS
        hMSmk,
      gEval_vBAExpr H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN hE.hStr.hokS hMZ hMS
        hMBmk,
      gEval_trNatLit H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN hE.hStr.hokS hMZ hMS]
    unfold gEvalBinVal
    rw [gApp_gLam H bud env U v (hCarStr.symm ▸ hNatM symNat),
      gApp_gLam H bud env U v (hCarBA.symm ▸ hNatM b0Nat),
      gApp_gLam H bud env U v (hCarBA.symm ▸ hNatM b1Nat),
      gApp_gLam H bud env U v (hCarN.symm ▸ hNatM workCap), gApp_gLam H bud env U v hCtorM]
  have hEvTy : gEval H bud env U v M [] (vThmTy symNat b0Nat b1Nat workCap ret) =
      gEqType H bud env U v (.succ .zero) (gNatType H bud env U v) (gNatElem H ret H.empty)
        (gNatElem H ret H.empty) := by
    simp only [vThmTy, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, hMEq1, hMU]
    rw [show gApp H (gApp H (gApp H (gApp H (gApp H (M vNameEvalNativeBinRc [])
        (gEval H bud env U v M [] (vSymExpr symNat))) (gEval H bud env U v M [] (vBAExpr b0Nat)))
        (gEval H bud env U v M [] (vBAExpr b1Nat))) (gEval H bud env U v M [] (trNatLit workCap)))
        (M vNameNativeBinWpCtor []) = gNatElem H ret H.empty from hEvThmLhs,
      gEval_trNatLit H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN hE.hStr.hokS hMZ hMS]
    unfold gEqVal
    rw [gApp_gLam H bud env U v (by
        rw [gEffCar_gSort H bud env U v (l := .succ .zero) trivial H.inBound_one]; exact hNM),
      gApp_gLam H bud env U v (hCarN.symm ▸ hNatM ret),
      gApp_gLam H bud env U v (hCarN.symm ▸ hNatM ret)]
  have hEqSynP := gEqSynP_isTySyn H bud env U v hcl hEqE (l := .succ .zero) trivial
    (by simpa [VLevel.eval] using hB2) (by simpa [VLevel.eval] using hokEq1) hNM
    (hCarN.symm ▸ hNatM ret) (hCarN.symm ▸ hNatM ret)
  refine ⟨hInst.symm ▸ hU, hInst.symm ▸ hGT, ?_, fun Δ => hInst.symm ▸ hSp Δ, fun Δ => ?_⟩
  · rw [hInst, hEvTy, hMThm]; unfold gEqType
    rw [gEffCar_gPropType H bud env U v hcl hEqSynP]; exact H.mem_singleton.mpr rfl
  · rw [hInst, hEvTy, hMThm]; unfold gEqType
    rw [gEffRel_gPropType_iff H bud env U v hcl hEqSynP]
    have hRelLhs := (hasTypeBPure_sound_rel H bud env U v hcl hvPos hOk hEvLhs (Δ := Δ) .nil).2.1
    have hclLhs : (VExpr.apps (.const vNameEvalNativeBinRc [])
        [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
         .const vNameNativeBinWpCtor []]).ClosedN 0 :=
      (IsDefEqB.closedN hcl (hEvLhs.to_hasTypeB hcl)).1
    rw [instSub_closed hclLhs, gEval, hMU, hEvThmLhs] at hRelLhs
    refine ⟨vThmTy symNat b0Nat b1Nat workCap ret,
      gEqSynP_self H bud env U v hEqE (l := .succ .zero) trivial (by simpa [VLevel.eval] using hB2)
        (by simpa [VLevel.eval] using hokEq1) hNM (hCarN.symm ▸ hNatM ret) (hCarN.symm ▸ hNatM ret)
        (gNatSyn_u64 H bud env U v hE Δ) hRelLhs (gEffRel_trNatLit H bud env U v hcl hE Δ ret),
      by
        simpa [HasTypeB, hInst] using
          IsDefEqB.constDF (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
            (Γ := Δ) (ls1 := []) (ls2 := []) hcThm rfl rfl (fun _ h => nomatch h)
            (fun _ h => nomatch h) .nil hokThm⟩

end GDefnsSec

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 gWp_iota_defeq_ok
#assert_std3 gWp_k_defeq_ok
#assert_std3 gEvalBinVal
#assert_std3 gBvSolveVal
#assert_std3 gEvalBin_const_and_defeq_ok
#assert_std3 gBvSolve_const_and_defeq_ok
#assert_std3 gThm_const_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelDefns
