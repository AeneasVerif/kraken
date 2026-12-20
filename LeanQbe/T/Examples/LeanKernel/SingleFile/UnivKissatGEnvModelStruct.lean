/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelNatRec
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Parametric Glued 1-Field `Nat` Struct (`String`, `ByteArray`) & `UInt64 := Nat`
(`SingleFile/UnivKissatGEnvModelStruct`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) glued semantic models for:

1. **One-sided pure `GDefEqOkAt` combinators** (`gDefEq_ok_of_lam_lhs_pure`,
   `gDefEq_ok_of_lam_rhs_pure`): discharges ALL 10 conjuncts of `GDefEqOkAt` for any `.lam`-headed
   `VDefEq` from `HasTypeBPure` on ONE side + `gEval lhs = gEval rhs` + `IsDefEqB.extra`!
2. **Parametric 1-field non-recursive struct over `Nat`** (`String` with `tagN = 5`, `ByteArray`
   with `tagN = 6`):
   - Semantic carrier `gNatCar`, constructor = identity on `gNatCar`, recursor = `λ m c x, c x`,
     Kripke relation via `struct1Proj0 tyNm e` (backed by `struct1EtaDfK` & `struct1ProjRedDfK`).
   - Proves `gStruct1_const_ok`, `gStruct1Ctor_const_ok`, `gStruct1Rec_const_ok`,
     `gStruct1RecVal_congr`, `gStruct1_iota_defeq_ok`, `gStruct1_eta_defeq_ok`, and
     `gStruct1_projRed_defeq_ok` once for BOTH `String` and `ByteArray`!
3. **`UInt64 := Nat` (`vNameUInt64W`, `vUInt64DfW`)**:
   - `gUInt64_const_ok` & `gUInt64_defeq_ok` via `gDefn_const_ok_of_pure` / `gDefEq_ok_of_pure`.
4. **Symbolic literal evaluation**: `gEval_vSymExpr` and `gEval_vBAExpr` evaluate directly to
   `gNatElem H n H.empty` (zero big-`Nat` unfolding!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelStruct

open scoped LeanQbe.T.BvHom
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool (gEffRel_weaken_ctxConv_aux)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
  (vNameUInt64W vUInt64DfW)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvTrEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvPure
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelNat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelNatRec

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissatGEnvModelStruct leaked arch imports: {arch.toList}"

public section

/-! ## 0. Universal One-Sided Pure `GDefEqOkAt` Builders for `.lam`-Headed `VDefEq`s -/

section OneSidePureSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

/-- Discharge ALL 10 conjuncts of `GDefEqOkAt` for a `.lam`-headed `VDefEq` from `HasTypeBPure` on
`lhs` alone + `gEval lhs = gEval rhs` + `env.defeqs df`! -/
theorem gDefEq_ok_of_lam_lhs_pure {M : VName → List VLevel → H.Val}
    {Pconst : VName → List VLevel → Prop} {df : VDefEq} {ls : List VLevel} {uT : VLevel}
    {A1 b1 A2 b2 : VExpr}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hOk : ∀ {c ci ls'}, env.constants c = some ci → ls'.length = ci.uvars →
      (∀ l ∈ ls', l.WF U) → bud.okConst c (ls'.map (VLevel.eval v)) → Pconst c ls' →
      GConstOkAt H bud env U v M c ci ls')
    (hDf : env.defeqs df) (hLen : ls.length = df.uvars) (hwls : ∀ l ∈ ls, l.WF U)
    (hokDf : bud.okDefEq df (ls.map (VLevel.eval v)))
    (hLhsLam : df.lhs.instL ls = .lam A1 b1) (hRhsLam : df.rhs.instL ls = .lam A2 b2)
    (hwuT : uT.WF U) (hBuT : InBound (uT.eval v))
    (hTy : HasTypeBPure H bud env U v M Pconst [] (df.type.instL ls) (.sort uT))
    (hLhs : HasTypeBPure H bud env U v M Pconst [] (df.lhs.instL ls) (df.type.instL ls))
    (hEvEq : gEval H bud env U v M [] (df.lhs.instL ls) =
      gEval H bud env U v M [] (df.rhs.instL ls)) :
    GDefEqOkAt H bud env U v M df ls := by
  unfold GDefEqOkAt
  obtain ⟨_, _, hTyMem, _⟩ := hasTypeBPure_sound_sem H bud env U v hcl hvPos hOk hTy .nil
  rw [gEval, gEffCar_gSort H bud env U v hwuT hBuT] at hTyMem
  obtain ⟨_, hGTTy, hLhsMem, _⟩ := hasTypeBPure_sound_sem H bud env U v hcl hvPos hOk hLhs .nil
  have hclTy : (df.type.instL ls).ClosedN 0 := (IsDefEqB.closedN hcl (hTy.to_hasTypeB hcl)).1
  have hclL : (df.lhs.instL ls).ClosedN 0 := (IsDefEqB.closedN hcl (hLhs.to_hasTypeB hcl)).1
  have hRelL : ∀ Δ, gSpineSyn H bud env U v M [] (df.type.instL ls) Δ [] ∧
      gEffRel H bud env U v (gEval H bud env U v M [] (df.type.instL ls))
        (gEval H bud env U v M [] (df.lhs.instL ls)) Δ (df.lhs.instL ls) := fun Δ => by
    have h1 := hasTypeBPure_sound_rel H bud env U v hcl hvPos hOk hLhs (Δ := Δ) .nil
    exact ⟨h1.1, by simpa [instSub_closed hclL] using h1.2.1⟩
  refine ⟨hEvEq, ⟨uT, hwuT, hBuT, hTyMem⟩, hGTTy, hLhsMem,
    (fun l hwl hBl hm =>
      ⟨(by rw [hLhsLam]; exact ⟨l, hwl, hBl, hLhsLam ▸ hm⟩),
       (by rw [hRhsLam]; exact ⟨l, hwl, hBl, hRhsLam ▸ hEvEq ▸ hm⟩)⟩),
    (fun _ _ h => by rw [hLhsLam] at h; cases h),
    (fun _ _ h => by rw [hRhsLam] at h; cases h),
    (fun Δ => (hRelL Δ).1),
    (fun Δ => (hRelL Δ).2),
    (fun Δ => ?_)⟩
  have hSynTy := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBuT hTyMem) (hRelL Δ).1
  rw [instSub_closed hclTy] at hSynTy
  exact hEvEq ▸ gEffRel_of_defeq_of_mem H bud env U v hBuT hTyMem hLhsMem (hRelL Δ).2 hSynTy
    (.extra hDf hLen hwls hokDf)

/-- Discharge ALL 10 conjuncts of `GDefEqOkAt` for a `.lam`-headed `VDefEq` from `HasTypeBPure` on
`rhs` alone + `gEval lhs = gEval rhs` + `env.defeqs df`! -/
theorem gDefEq_ok_of_lam_rhs_pure {M : VName → List VLevel → H.Val}
    {Pconst : VName → List VLevel → Prop} {df : VDefEq} {ls : List VLevel} {uT : VLevel}
    {A1 b1 A2 b2 : VExpr}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hOk : ∀ {c ci ls'}, env.constants c = some ci → ls'.length = ci.uvars →
      (∀ l ∈ ls', l.WF U) → bud.okConst c (ls'.map (VLevel.eval v)) → Pconst c ls' →
      GConstOkAt H bud env U v M c ci ls')
    (hDf : env.defeqs df) (hLen : ls.length = df.uvars) (hwls : ∀ l ∈ ls, l.WF U)
    (hokDf : bud.okDefEq df (ls.map (VLevel.eval v)))
    (hLhsLam : df.lhs.instL ls = .lam A1 b1) (hRhsLam : df.rhs.instL ls = .lam A2 b2)
    (hwuT : uT.WF U) (hBuT : InBound (uT.eval v))
    (hTy : HasTypeBPure H bud env U v M Pconst [] (df.type.instL ls) (.sort uT))
    (hRhs : HasTypeBPure H bud env U v M Pconst [] (df.rhs.instL ls) (df.type.instL ls))
    (hEvEq : gEval H bud env U v M [] (df.lhs.instL ls) =
      gEval H bud env U v M [] (df.rhs.instL ls)) :
    GDefEqOkAt H bud env U v M df ls := by
  unfold GDefEqOkAt
  obtain ⟨_, _, hTyMem, _⟩ := hasTypeBPure_sound_sem H bud env U v hcl hvPos hOk hTy .nil
  rw [gEval, gEffCar_gSort H bud env U v hwuT hBuT] at hTyMem
  obtain ⟨_, hGTTy, hRhsMem, _⟩ := hasTypeBPure_sound_sem H bud env U v hcl hvPos hOk hRhs .nil
  have hclTy : (df.type.instL ls).ClosedN 0 := (IsDefEqB.closedN hcl (hTy.to_hasTypeB hcl)).1
  have hclR : (df.rhs.instL ls).ClosedN 0 := (IsDefEqB.closedN hcl (hRhs.to_hasTypeB hcl)).1
  have hRelR : ∀ Δ, gSpineSyn H bud env U v M [] (df.type.instL ls) Δ [] ∧
      gEffRel H bud env U v (gEval H bud env U v M [] (df.type.instL ls))
        (gEval H bud env U v M [] (df.rhs.instL ls)) Δ (df.rhs.instL ls) := fun Δ => by
    have h1 := hasTypeBPure_sound_rel H bud env U v hcl hvPos hOk hRhs (Δ := Δ) .nil
    exact ⟨h1.1, by simpa [instSub_closed hclR] using h1.2.1⟩
  refine ⟨hEvEq, ⟨uT, hwuT, hBuT, hTyMem⟩, hGTTy, hEvEq.symm ▸ hRhsMem,
    (fun l hwl hBl hm =>
      ⟨(by rw [hLhsLam]; exact ⟨l, hwl, hBl, hLhsLam ▸ hm⟩),
       (by rw [hRhsLam]; exact ⟨l, hwl, hBl, hRhsLam ▸ hEvEq ▸ hm⟩)⟩),
    (fun _ _ h => by rw [hLhsLam] at h; cases h),
    (fun _ _ h => by rw [hRhsLam] at h; cases h),
    (fun Δ => (hRelR Δ).1),
    (fun Δ => ?_),
    (fun Δ => hEvEq.symm ▸ (hRelR Δ).2)⟩
  have hSynTy := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBuT hTyMem) (hRelR Δ).1
  rw [instSub_closed hclTy] at hSynTy
  exact hEvEq.symm ▸ gEffRel_of_defeq_of_mem H bud env U v hBuT hTyMem hRhsMem (hRelR Δ).2 hSynTy
    (.symm (.extra hDf hLen hwls hokDf))

end OneSidePureSec

/-! ## 1. Syntactic Helpers for `struct1Proj0`, `struct1Eta`, `struct1ProjRed`, `struct1Iota` -/

/-- Bundled environment/budget witnesses for any 1-field `Nat` struct (`String`, `ByteArray`). -/
structure GStruct1Env (bud : VBudget) (env : Spec.VEnv) (tyNm ctorNm : VName) : Prop where
  hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩
  hcS : env.constants vNameNatSucc =
    some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩
  hcT : env.constants tyNm = some ⟨0, .sort (.succ .zero)⟩
  hcC : env.constants ctorNm = some ⟨0, .forallE (.const vNameNat []) (.const tyNm [])⟩
  hcR : env.constants tyNm.mkRec = some ⟨1, struct1RecTyK tyNm ctorNm⟩
  hdIota : env.defeqs (struct1IotaDfK tyNm ctorNm)
  hdEta : env.defeqs (struct1EtaDfK tyNm ctorNm)
  hdPR : env.defeqs (struct1ProjRedDfK tyNm ctorNm)
  hokN : bud.okConst vNameNat []
  hokS : bud.okConst vNameNatSucc []
  hokT : bud.okConst tyNm []
  hokC : bud.okConst ctorNm []
  hokR1 : bud.okConst tyNm.mkRec [1]
  hokEta : bud.okDefEq (struct1EtaDfK tyNm ctorNm) []
  hokPR : bud.okDefEq (struct1ProjRedDfK tyNm ctorNm) []

theorem struct1Proj0_liftN (tyNm : VName) (s : VExpr) (m c : Nat) :
    (struct1Proj0 tyNm s).liftN m c = struct1Proj0 tyNm (s.liftN m c) := by
  simp [struct1Proj0, VExpr.liftN]

theorem struct1Proj0_inst (tyNm : VName) (s a : VExpr) (k : Nat) :
    (struct1Proj0 tyNm s).inst a k = struct1Proj0 tyNm (s.inst a k) := by
  simp [struct1Proj0, VExpr.inst]

theorem struct1Proj0_instL (tyNm : VName) (s : VExpr) (ls : List VLevel) :
    (struct1Proj0 tyNm s).instL ls = struct1Proj0 tyNm (s.instL ls) := by
  simp [struct1Proj0, VExpr.instL, VLevel.inst]

section Struct1SynSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat) (tyNm ctorNm : VName)

include H in
theorem struct1_proj0_congr (hE : GStruct1Env bud env tyNm ctorNm)
    {Δ : List VExpr} {s1 s2 : VExpr}
    (hs : IsDefEqB InBound bud env U v Δ s1 s2 (.const tyNm [])) :
    IsDefEqB InBound bud env U v Δ (struct1Proj0 tyNm s1) (struct1Proj0 tyNm s2)
      (.const vNameNat []) := by
  have hNTy : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const vNameNat []) (.sort (.succ .zero)) :=
    fun _ => .constDF hE.hcN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hokN
  have hTTy : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const tyNm []) (.sort (.succ .zero)) :=
    fun _ => .constDF hE.hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hokT
  have hCTy : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const ctorNm [])
      (.forallE (.const vNameNat []) (.const tyNm [])) :=
    fun _ => .constDF hE.hcC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hokC
  have hR : HasTypeB InBound bud env U v Δ (.const tyNm.mkRec [.succ .zero])
      ((struct1RecTyK tyNm ctorNm).instL [.succ .zero]) :=
    .constDF hE.hcR rfl rfl (fun _ h => by simp at h; subst h; trivial)
      (fun _ h => by simp at h; subst h; trivial) (.cons (VLevel.equiv_refl _) .nil)
      (by simpa [VLevel.eval] using hE.hokR1)
  simp only [struct1RecTyK, VExpr.instL, VLevel.inst, List.map_nil, List.getD_cons_zero] at hR
  have hMot : HasTypeB InBound bud env U v Δ (.lam (.const tyNm []) (.const vNameNat []))
      (.forallE (.const tyNm []) (.sort (.succ .zero))) :=
    .lamDF (u := .succ .zero) H.inBound_one (hTTy Δ) (hNTy _)
  have h1 := IsDefEqB.appDF hR hMot
  simp only [VExpr.inst, VExpr.liftN] at h1
  have hMinor : HasTypeB InBound bud env U v Δ (.lam (.const vNameNat []) (.bvar 0))
      (.forallE (.const vNameNat [])
        (.app (.lam (.const tyNm []) (.const vNameNat []))
          (.app (.const ctorNm []) (.bvar 0)))) := by
    have hId : HasTypeB InBound bud env U v Δ (.lam (.const vNameNat []) (.bvar 0))
        (.forallE (.const vNameNat []) (.const vNameNat [])) :=
      .lamDF (u := .succ .zero) H.inBound_one (hNTy Δ) (.bvar .zero)
    have hArg : HasTypeB InBound bud env U v (.const vNameNat [] :: Δ)
        (.app (.const ctorNm []) (.bvar 0)) (.const tyNm []) := by
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hCTy _) (.bvar .zero)
    have hBeta : IsDefEqB InBound bud env U v (.const vNameNat [] :: Δ)
        (.app (.lam (.const tyNm []) (.const vNameNat [])) (.app (.const ctorNm []) (.bvar 0)))
        (.const vNameNat []) (.sort (.succ .zero)) := by
      simpa [VExpr.inst] using
        IsDefEqB.beta (u := .succ .zero) H.inBound_one (hTTy _) (hNTy _) hArg
    have hPiEq : IsDefEqB InBound bud env U v Δ
        (.forallE (.const vNameNat [])
          (.app (.lam (.const tyNm []) (.const vNameNat [])) (.app (.const ctorNm []) (.bvar 0))))
        (.forallE (.const vNameNat []) (.const vNameNat []))
        (.sort (.imax (.succ .zero) (.succ .zero))) :=
      .forallEDF H.inBound_one H.inBound_one (hNTy Δ) hBeta
    exact .defeq (u := .imax (.succ .zero) (.succ .zero))
      (by simpa [VLevel.eval] using H.inBound_one) (.symm hPiEq) hId
  have h2 := IsDefEqB.appDF h1 hMinor
  simp only [VExpr.inst] at h2
  have h3 := IsDefEqB.appDF h2 hs
  simp [VExpr.inst, VExpr.liftN_zero] at h3
  have hBetaRes : IsDefEqB InBound bud env U v Δ
      (.app (.lam (.const tyNm []) (.const vNameNat [])) s1)
      (.const vNameNat []) (.sort (.succ .zero)) := by
    simpa [VExpr.inst] using
      IsDefEqB.beta (u := .succ .zero) H.inBound_one (hTTy Δ) (hNTy _) (IsDefEqB.refl_l hs)
  exact .defeq (u := .succ .zero) H.inBound_one hBetaRes h3

include H in
theorem struct1_eta_apply (hE : GStruct1Env bud env tyNm ctorNm)
    {Δ : List VExpr} {s : VExpr}
    (hs : HasTypeB InBound bud env U v Δ s (.const tyNm [])) :
    IsDefEqB InBound bud env U v Δ s (.app (.const ctorNm []) (struct1Proj0 tyNm s))
      (.const tyNm []) := by
  have hTTy : HasTypeB InBound bud env U v Δ (.const tyNm []) (.sort (.succ .zero)) :=
    .constDF hE.hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hokT
  have hCTy : HasTypeB InBound bud env U v (.const tyNm [] :: Δ) (.const ctorNm [])
      (.forallE (.const vNameNat []) (.const tyNm [])) :=
    .constDF hE.hcC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hokC
  have hExtra : IsDefEqB InBound bud env U v Δ
      (.lam (.const tyNm []) (.bvar 0))
      (.lam (.const tyNm []) (.app (.const ctorNm []) (struct1Proj0 tyNm (.bvar 0))))
      (.forallE (.const tyNm []) (.const tyNm [])) := by
    simpa [struct1EtaDfK, VExpr.instL, struct1Proj0_instL] using
      IsDefEqB.extra (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v) (Γ := Δ)
        (ls := []) hE.hdEta rfl (fun _ h => nomatch h) hE.hokEta
  have hApp : IsDefEqB InBound bud env U v Δ
      (.app (.lam (.const tyNm []) (.bvar 0)) s)
      (.app (.lam (.const tyNm []) (.app (.const ctorNm []) (struct1Proj0 tyNm (.bvar 0)))) s)
      (.const tyNm []) := by
    simpa [VExpr.inst] using IsDefEqB.appDF hExtra hs
  have hBetaL : IsDefEqB InBound bud env U v Δ
      (.app (.lam (.const tyNm []) (.bvar 0)) s) s (.const tyNm []) := by
    simpa [VExpr.inst, VExpr.liftN, VExpr.liftN_zero] using
      IsDefEqB.beta (u := .succ .zero) H.inBound_one hTTy (.bvar .zero) hs
  have hBodyR : HasTypeB InBound bud env U v (.const tyNm [] :: Δ)
      (.app (.const ctorNm []) (struct1Proj0 tyNm (.bvar 0))) (.const tyNm []) := by
    have hp := struct1_proj0_congr H bud env U v tyNm ctorNm hE
      (.bvar (Γ := .const tyNm [] :: Δ) .zero)
    simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hCTy hp
  have hBetaR : IsDefEqB InBound bud env U v Δ
      (.app (.lam (.const tyNm []) (.app (.const ctorNm []) (struct1Proj0 tyNm (.bvar 0)))) s)
      (.app (.const ctorNm []) (struct1Proj0 tyNm s)) (.const tyNm []) := by
    simpa [VExpr.inst, struct1Proj0_inst, VExpr.liftN_zero] using
      IsDefEqB.beta (u := .succ .zero) H.inBound_one hTTy hBodyR hs
  exact .trans (.symm hBetaL) (.trans hApp hBetaR)

include H in
theorem struct1_projRed_apply (hE : GStruct1Env bud env tyNm ctorNm)
    {Δ : List VExpr} {e : VExpr}
    (he : HasTypeB InBound bud env U v Δ e (.const vNameNat [])) :
    IsDefEqB InBound bud env U v Δ (struct1Proj0 tyNm (.app (.const ctorNm []) e)) e
      (.const vNameNat []) := by
  have hNTy : HasTypeB InBound bud env U v Δ (.const vNameNat []) (.sort (.succ .zero)) :=
    .constDF hE.hcN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hokN
  have hCTy : HasTypeB InBound bud env U v (.const vNameNat [] :: Δ) (.const ctorNm [])
      (.forallE (.const vNameNat []) (.const tyNm [])) :=
    .constDF hE.hcC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hokC
  have hExtra : IsDefEqB InBound bud env U v Δ
      (.lam (.const vNameNat []) (struct1Proj0 tyNm (.app (.const ctorNm []) (.bvar 0))))
      (.lam (.const vNameNat []) (.bvar 0))
      (.forallE (.const vNameNat []) (.const vNameNat [])) := by
    simpa [struct1ProjRedDfK, VExpr.instL, struct1Proj0_instL] using
      IsDefEqB.extra (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v) (Γ := Δ)
        (ls := []) hE.hdPR rfl (fun _ h => nomatch h) hE.hokPR
  have hApp : IsDefEqB InBound bud env U v Δ
      (.app (.lam (.const vNameNat []) (struct1Proj0 tyNm (.app (.const ctorNm []) (.bvar 0)))) e)
      (.app (.lam (.const vNameNat []) (.bvar 0)) e) (.const vNameNat []) := by
    simpa [VExpr.inst] using IsDefEqB.appDF hExtra he
  have hArg : HasTypeB InBound bud env U v (.const vNameNat [] :: Δ)
      (.app (.const ctorNm []) (.bvar 0)) (.const tyNm []) := by
    simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hCTy (.bvar .zero)
  have hBodyL : HasTypeB InBound bud env U v (.const vNameNat [] :: Δ)
      (struct1Proj0 tyNm (.app (.const ctorNm []) (.bvar 0))) (.const vNameNat []) :=
    struct1_proj0_congr H bud env U v tyNm ctorNm hE hArg
  have hBetaL : IsDefEqB InBound bud env U v Δ
      (.app (.lam (.const vNameNat []) (struct1Proj0 tyNm (.app (.const ctorNm []) (.bvar 0)))) e)
      (struct1Proj0 tyNm (.app (.const ctorNm []) e)) (.const vNameNat []) := by
    simpa [VExpr.inst, struct1Proj0_inst, VExpr.liftN_zero] using
      IsDefEqB.beta (u := .succ .zero) H.inBound_one hNTy hBodyL he
  have hBetaR : IsDefEqB InBound bud env U v Δ
      (.app (.lam (.const vNameNat []) (.bvar 0)) e) e (.const vNameNat []) := by
    simpa [VExpr.inst, VExpr.liftN, VExpr.liftN_zero] using
      IsDefEqB.beta (u := .succ .zero) H.inBound_one hNTy (.bvar .zero) he
  exact .trans (.symm hBetaL) (.trans hApp hBetaR)

include H in
theorem struct1_iota_apply (hcl : env.Closed) (hE : GStruct1Env bud env tyNm ctorNm)
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1))
    (hokR : bud.okConst tyNm.mkRec [l.eval v])
    (hokIota : bud.okDefEq (struct1IotaDfK tyNm ctorNm) [l.eval v])
    {Δ : List VExpr} {em ec ex : VExpr}
    (hem : HasTypeB InBound bud env U v Δ em (.forallE (.const tyNm []) (.sort l)))
    (hec : HasTypeB InBound bud env U v Δ ec
      (.forallE (.const vNameNat [])
        (.app (em.liftN 1 0) (.app (.const ctorNm []) (.bvar 0)))))
    (hex : HasTypeB InBound bud env U v Δ ex (.const vNameNat [])) :
    IsDefEqB InBound bud env U v Δ
      (.app (.app (.app (.const tyNm.mkRec [l]) em) ec) (.app (.const ctorNm []) ex))
      (.app ec ex) (.app em (.app (.const ctorNm []) ex)) := by
  have hBl := H.inBound_down (Nat.le_succ _) hBs
  have hBim0 : InBound ((VLevel.imax (.succ .zero) (.succ l)).eval v) :=
    inBound_imax H H.inBound_one hBs
  have hBim1 : InBound ((VLevel.imax (.succ .zero) l).eval v) :=
    inBound_imax H H.inBound_one hBl
  have hNTy : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const vNameNat []) (.sort (.succ .zero)) :=
    fun _ => .constDF hE.hcN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hokN
  have hTTy : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const tyNm []) (.sort (.succ .zero)) :=
    fun _ => .constDF hE.hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hokT
  have hCTy : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const ctorNm [])
      (.forallE (.const vNameNat []) (.const tyNm [])) :=
    fun _ => .constDF hE.hcC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hokC
  have hRTy : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const tyNm.mkRec [l])
      ((struct1RecTyK tyNm ctorNm).instL [l]) := fun _ =>
    .constDF hE.hcR rfl rfl (fun _ h => by simp at h; exact h ▸ hwl)
      (fun _ h => by simp at h; exact h ▸ hwl) (.cons (VLevel.equiv_refl _) .nil)
      (by simpa using hokR)
  let tMot := VExpr.forallE (.const tyNm []) (.sort l)
  let tMin := VExpr.forallE (.const vNameNat [])
    (.app (.bvar 1) (.app (.const ctorNm []) (.bvar 0)))
  have hEx : IsDefEqB InBound bud env U v Δ
      ((struct1IotaDfK tyNm ctorNm).lhs.instL [l])
      ((struct1IotaDfK tyNm ctorNm).rhs.instL [l])
      ((struct1IotaDfK tyNm ctorNm).type.instL [l]) :=
    .extra hE.hdIota rfl (fun _ h => by simp at h; exact h ▸ hwl) (by simpa using hokIota)
  simp only [struct1IotaDfK, VExpr.instL, VLevel.inst, List.map_cons, List.map_nil,
    List.getD_cons_zero] at hEx
  have hA1 := IsDefEqB.appDF hEx hem
  simp [VExpr.inst] at hA1
  have hA2 := IsDefEqB.appDF hA1 hec
  simp [VExpr.inst, VExpr.inst_liftN_ge em ec 1 0 1 (Nat.zero_le _) (Nat.le_refl _)] at hA2
  have hA3 := IsDefEqB.appDF hA2 hex
  simp [VExpr.inst, VExpr.inst_liftN, VExpr.liftN_zero] at hA3
  have hMotTy : HasTypeB InBound bud env U v Δ tMot (.sort (.imax (.succ .zero) (.succ l))) :=
    .forallEDF H.inBound_one hBs (hTTy Δ) (.sortDF hwl hwl (VLevel.equiv_refl _) hBs)
  have hMinTy0 : HasTypeB InBound bud env U v (tMot :: Δ) tMin (.sort (.imax (.succ .zero) l)) := by
    have hArg : HasTypeB InBound bud env U v (.const vNameNat [] :: tMot :: Δ)
        (.app (.const ctorNm []) (.bvar 0)) (.const tyNm []) := by
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hCTy _) (.bvar .zero)
    have hMb : HasTypeB InBound bud env U v (.const vNameNat [] :: tMot :: Δ) (.bvar 1) tMot := by
      simpa [HasTypeB, tMot, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := .const vNameNat [] :: tMot :: Δ) (.succ .zero)
    exact .forallEDF H.inBound_one hBl (hNTy _)
      (by simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hMb hArg)
  have hMinTy : HasTypeB InBound bud env U v Δ
      (.forallE (.const vNameNat []) (.app (em.liftN 1 0) (.app (.const ctorNm []) (.bvar 0))))
      (.sort (.imax (.succ .zero) l)) := by
    have h1 := IsDefEqB.subst hcl (.zero hem) hMinTy0
    simpa [HasTypeB, tMin, VExpr.inst, VExpr.liftN_zero] using h1
  have hBuild : ∀ (body : VExpr),
      HasTypeB InBound bud env U v (.const vNameNat [] :: tMin :: tMot :: Δ) body
        (.app (.bvar 2) (.app (.const ctorNm []) (.bvar 0))) →
      IsDefEqB InBound bud env U v Δ
        (.app (.app (.app (.lam tMot (.lam tMin (.lam (.const vNameNat []) body))) em) ec) ex)
        (((body.inst em 2).inst ec 1).inst ex 0) (.app em (.app (.const ctorNm []) ex)) := by
    intro body hBody
    have hL2 := IsDefEqB.lamDF hBim1 hMinTy0
      (.lamDF (u := .succ .zero) H.inBound_one (hNTy _) hBody)
    have hB1 := IsDefEqB.beta hBim0 hMotTy hL2 hem
    simp [VExpr.inst] at hB1
    have hB1a := IsDefEqB.appDF hB1 hec
    simp [VExpr.inst, VExpr.inst_liftN_ge em ec 1 0 1 (Nat.zero_le _) (Nat.le_refl _)] at hB1a
    have hB1b := IsDefEqB.appDF hB1a hex
    simp [VExpr.inst, VExpr.inst_liftN, VExpr.liftN_zero] at hB1b
    have hL1 := IsDefEqB.subst hcl (.succ (.zero hem))
      (.lamDF (u := .succ .zero) H.inBound_one (hNTy _) hBody)
    simp [VExpr.inst] at hL1
    have hB2 := IsDefEqB.beta hBim1 hMinTy hL1 hec
    simp [VExpr.inst, VExpr.inst_liftN_ge em ec 1 0 1 (Nat.zero_le _) (Nat.le_refl _)] at hB2
    have hB2a := IsDefEqB.appDF hB2 hex
    simp [VExpr.inst, VExpr.inst_liftN, VExpr.liftN_zero] at hB2a
    have hBodySub1 := IsDefEqB.subst hcl (.succ (.succ (.zero hem))) hBody
    simp [VExpr.inst] at hBodySub1
    have hL0 := IsDefEqB.subst hcl (.succ (.zero hec)) hBodySub1
    simp [VExpr.inst, VExpr.inst_liftN_ge em ec 1 0 1 (Nat.zero_le _) (Nat.le_refl _)] at hL0
    have hB3 := IsDefEqB.beta (u := .succ .zero) H.inBound_one (hNTy Δ) hL0 hex
    simp [VExpr.inst, VExpr.inst_liftN, VExpr.liftN_zero] at hB3
    exact .trans hB1b (.trans hB2a hB3)
  have hLhs := hBuild
    (.app (.app (.app (.const tyNm.mkRec [l]) (.bvar 2)) (.bvar 1))
      (.app (.const ctorNm []) (.bvar 0))) (by
    have h0 := hRTy (.const vNameNat [] :: tMin :: tMot :: Δ)
    simp only [struct1RecTyK, VExpr.instL, VLevel.inst, List.map_nil, List.getD_cons_zero] at h0
    have h1 := IsDefEqB.appDF h0 (by
      simpa [HasTypeB, tMot, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := .const vNameNat [] :: tMin :: tMot :: Δ) (.succ (.succ .zero)))
    simp only [VExpr.inst, VExpr.liftN] at h1
    have h2 := IsDefEqB.appDF h1 (by
      simpa [HasTypeB, tMin, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := .const vNameNat [] :: tMin :: tMot :: Δ) (.succ .zero))
    simp only [VExpr.inst] at h2
    have hArg : HasTypeB InBound bud env U v (.const vNameNat [] :: tMin :: tMot :: Δ)
        (.app (.const ctorNm []) (.bvar 0)) (.const tyNm []) := by
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hCTy _) (.bvar .zero)
    simpa [HasTypeB, VExpr.inst, VExpr.liftN] using IsDefEqB.appDF h2 hArg)
  have hRhs := hBuild (.app (.bvar 1) (.bvar 0)) (by
    have hc1 : HasTypeB InBound bud env U v (.const vNameNat [] :: tMin :: tMot :: Δ) (.bvar 1)
        (.forallE (.const vNameNat []) (.app (.bvar 3) (.app (.const ctorNm []) (.bvar 0)))) := by
      simpa [HasTypeB, tMin, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := .const vNameNat [] :: tMin :: tMot :: Δ) (.succ .zero)
    simpa [HasTypeB, VExpr.inst, VExpr.liftN] using IsDefEqB.appDF hc1 (.bvar .zero))
  simp [tMot, tMin, VExpr.inst, VExpr.liftN_zero, VExpr.inst_liftN,
    VExpr.inst_liftN_ge em ec 1 0 1 (Nat.zero_le _) (Nat.le_refl _)] at hLhs hRhs
  exact .trans (.symm hLhs) (.trans hA3 hRhs)

end Struct1SynSec

/-! ## 2. Parametric Glued 1-Field `Nat` Struct (`gStruct1Type`, `Ctor`, `Rec`) -/

section Struct1SemSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat) (tagN : Nat) (tyNm ctorNm : VName)

@[expose] noncomputable def gStruct1Syn : H.Val :=
  encKSet H fun Δ T => TyEqGen InBound bud env U v (.succ .zero) Δ T (.const tyNm [])

@[expose] def gStruct1ElemSynP (x : H.Val) (Δ : List VExpr) (e : VExpr) : Prop :=
  HasTypeB InBound bud env U v Δ e (.const tyNm []) ∧
  gEffRel H bud env U v (gNatType H bud env U v) x Δ (struct1Proj0 tyNm e)

@[expose] noncomputable def gStruct1Rel : H.Val :=
  H.rawLam (gNatCar H bud env U v) fun x =>
    encKSet H (gStruct1ElemSynP H bud env U v tyNm x)

@[expose] noncomputable def gStruct1ProjPhi (φ : H.Val) : H.Val :=
  encKSet H fun Δ t =>
    ∃ s, decKSet H φ Δ s ∧
      IsDefEqB InBound bud env U v Δ t (struct1Proj0 tyNm s) (.const vNameNat [])

@[expose] noncomputable def gStruct1Refl : H.Val :=
  H.rawLam (H.powerset (encBaseW H)) fun φ =>
    @ite _ (IsTmSyn InBound bud env U v (decKSet H (gStruct1Syn H bud env U v tyNm)) (decKSet H φ))
      (Classical.propDecidable _)
      (gNatElem H 0 (gData H (gStruct1ProjPhi H bud env U v tyNm φ))) (gNatZero H)

/-- Parametric glued 1-field `Nat` struct type in `gSortCar (.succ .zero)` (tag `(tagN, empty)`).
Use `tagN = 5` for `String` and `tagN = 6` for `ByteArray`. -/
@[expose] noncomputable def gStruct1Type : H.Val :=
  gType H false (H.pair (H.natVal tagN) H.empty)
    (encLvlSet H fun l' => (VLevel.succ .zero).Equiv l')
    (gStruct1Syn H bud env U v tyNm) (gNatCar H bud env U v)
    (gStruct1Rel H bud env U v tyNm) (gStruct1Refl H bud env U v tyNm) (gNatZero H)

theorem gStruct1Type_ne_gSort (hge : 5 ≤ tagN) (l : VLevel) :
    gStruct1Type H bud env U v tagN tyNm ≠ gSort H bud env U v l := fun h => by
  have h1 := congrArg (gTag H) h
  unfold gStruct1Type gSort at h1; dsimp only at h1; rw [gTag_gType, gTag_gType] at h1
  have hEq := H.natVal_inj (H.pair_inj h1).1; omega

theorem gStruct1Type_ne_gPi (hge : 5 ≤ tagN) (S : H.Val) (F : H.Val → H.Val) :
    gStruct1Type H bud env U v tagN tyNm ≠ gPi H bud env U v S F := fun h => by
  have h1 := congrArg (gTag H) h
  unfold gStruct1Type gPi at h1; dsimp only at h1; rw [gTag_gType] at h1
  split at h1 <;>
    (rw [gTag_gType] at h1; have hEq := H.natVal_inj (H.pair_inj h1).1; omega)

theorem gStruct1Type_ne_gPropType (hge : 5 ≤ tagN) (tagP synP : List VExpr → VExpr → Prop) :
    gStruct1Type H bud env U v tagN tyNm ≠ gPropType H bud env U v tagP synP := fun h => by
  have h1 := congrArg (gTag H) h
  unfold gStruct1Type gPropType at h1; dsimp only at h1; rw [gTag_gType, gTag_gType] at h1
  have hEq := H.natVal_inj (H.pair_inj h1).1; omega

theorem gStruct1Type_ne_gNatType (hge : 5 ≤ tagN) :
    gStruct1Type H bud env U v tagN tyNm ≠ gNatType H bud env U v := fun h => by
  have h1 := congrArg (gTag H) h
  unfold gStruct1Type gNatType at h1; rw [gTag_gType, gTag_gType] at h1
  have hEq := H.natVal_inj (H.pair_inj h1).1; omega

theorem gStruct1Type_tag_inj {tag1 tag2 : Nat} {nm1 nm2 : VName}
    (h : gStruct1Type H bud env U v tag1 nm1 = gStruct1Type H bud env U v tag2 nm2) :
    tag1 = tag2 := by
  have h1 := congrArg (gTag H) h
  unfold gStruct1Type at h1; rw [gTag_gType, gTag_gType] at h1
  exact H.natVal_inj (H.pair_inj h1).1

theorem gStruct1Syn_isTySyn (hcl : env.Closed) :
    IsTySyn InBound bud env U v (.succ .zero) (decKSet H (gStruct1Syn H bud env U v tyNm)) := by
  have hiff : ∀ Δ T, decKSet H (gStruct1Syn H bud env U v tyNm) Δ T ↔
      TyEqGen InBound bud env U v (.succ .zero) Δ T (.const tyNm []) := fun Δ T =>
    decKSet_encKSet H _ Δ T
  refine ⟨fun Δ T h => ((hiff Δ T).mp h).refl_l,
    fun Δ pre T h => (hiff _ _).mpr (by simpa [VExpr.liftN] using ((hiff Δ T).mp h).weakenN hcl),
    fun Δ1 Δ2 T hcc h => (hiff _ _).mpr (((hiff Δ1 T).mp h).ctxConvB hcl hcc),
    fun Δ T1 T2 h1 h2 => .trans ((hiff Δ T1).mp h1) (((hiff Δ T2).mp h2).symm),
    fun Δ T1 T2 h1 h12 => (hiff Δ T2).mpr (.trans h12.symm ((hiff Δ T1).mp h1))⟩

theorem gStruct1Syn_self (hcT : env.constants tyNm = some ⟨0, .sort (.succ .zero)⟩)
    (hokT : bud.okConst tyNm []) (Δ : List VExpr) :
    decKSet H (gStruct1Syn H bud env U v tyNm) Δ (.const tyNm []) := by
  unfold gStruct1Syn; rw [decKSet_encKSet]
  exact .base ⟨.succ .zero, trivial, VLevel.equiv_refl _,
    .constDF hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokT⟩

private theorem gStruct1ElemSynP_isTmSyn (hcl : env.Closed) (hE : GStruct1Env bud env tyNm ctorNm)
    {x : H.Val} (hx : H.mem x (gNatCar H bud env U v)) :
    IsTmSyn InBound bud env U v (decKSet H (gStruct1Syn H bud env U v tyNm))
      (gStruct1ElemSynP H bud env U v tyNm x) := by
  have hTy := gStruct1Syn_isTySyn H bud env U v tyNm hcl
  have hNM := (gNatType_mem_gSortCar H bud env U v hcl hE.hcN hE.hcS hE.hokN hE.hokS).2
  have hxN : H.mem x (gEffCar H bud env U v (gNatType H bud env U v)) := by
    rwa [gEffCar_gNatType H bud env U v hcl hE.hcN hE.hcS hE.hokN hE.hokS]
  have hNSyn : ∀ Δ, decKSet H (gSyn H (gNatType H bud env U v)) Δ (.const vNameNat []) := by
    intro Δ; unfold gNatType; rw [gSyn_gType]; exact gNatSyn_self H bud env U v hE.hcN hE.hokN Δ
  refine ⟨fun Δ e ⟨he, _⟩ => ⟨.const tyNm [], gStruct1Syn_self H bud env U v tyNm hE.hcT hE.hokT Δ,
      he⟩,
    fun Δ pre e ⟨he, hr⟩ =>
      ⟨by simpa [HasTypeB, VExpr.liftN] using IsDefEqB.weakenN (Δ := pre) hcl he,
      by rw [← struct1Proj0_liftN]
         exact gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ .zero) hcl H.inBound_one hNM
           hxN (pre := pre) (.refl _) hr⟩,
    fun Δ1 Δ2 e hcc ⟨he, hr⟩ => ⟨isDefEqB_ctxConvB hcl hcc he, by
      simpa [VExpr.liftN_zero] using
        gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ .zero) hcl H.inBound_one hNM hxN
          (pre := []) hcc hr⟩,
    fun Δ e1 e2 ⟨he1, hr1⟩ ⟨he2, hr2⟩ A hA => by
      have hP12 := gEffRel_defeq_of_mem H bud env U v (l := .succ .zero) H.inBound_one hNM hxN hr1
        hr2 (hNSyn Δ)
      have hC : HasTypeB InBound bud env U v Δ (.const ctorNm [])
          (.forallE (.const vNameNat []) (.const tyNm [])) :=
        .constDF hE.hcC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hokC
      have hC12 : IsDefEqB InBound bud env U v Δ
          (.app (.const ctorNm []) (struct1Proj0 tyNm e1))
          (.app (.const ctorNm []) (struct1Proj0 tyNm e2)) (.const tyNm []) := by
        simpa [VExpr.inst] using IsDefEqB.appDF hC hP12
      have hE1 := struct1_eta_apply H bud env U v tyNm ctorNm hE he1
      have hE2 := struct1_eta_apply H bud env U v tyNm ctorNm hE he2
      exact (hTy.2.2.2.1 Δ (.const tyNm []) A
        (gStruct1Syn_self H bud env U v tyNm hE.hcT hE.hokT Δ) hA).transfer_isDefEqB
        (l := .succ .zero) H.inBound_one (.trans hE1 (.trans hC12 (.symm hE2))),
    fun Δ e1 e2 ⟨_, hr1⟩ ⟨A, hA, h12⟩ => by
      have h12' := ((decKSet_encKSet H _ Δ A).mp hA).transfer_isDefEqB
        (l := .succ .zero) H.inBound_one h12
      have hP12 := struct1_proj0_congr H bud env U v tyNm ctorNm hE h12'
      exact ⟨IsDefEqB.refl_r h12',
        gEffRel_of_defeq_of_mem H bud env U v (l := .succ .zero) H.inBound_one hNM hxN hr1
          (hNSyn Δ) hP12⟩⟩

private theorem gStruct1ProjPhi_isTmSyn (hcl : env.Closed) (hE : GStruct1Env bud env tyNm ctorNm)
    {φ : H.Val}
    (hTm : IsTmSyn InBound bud env U v (decKSet H (gStruct1Syn H bud env U v tyNm))
      (decKSet H φ)) :
    IsTmSyn InBound bud env U v (decKSet H (gNatSyn H bud env U v))
      (decKSet H (gStruct1ProjPhi H bud env U v tyNm φ)) := by
  have hTyN := gNatSyn_isTySyn H bud env U v hcl
  have hPiff : ∀ Δ t, decKSet H (gStruct1ProjPhi H bud env U v tyNm φ) Δ t ↔
      ∃ s, decKSet H φ Δ s ∧
        IsDefEqB InBound bud env U v Δ t (struct1Proj0 tyNm s) (.const vNameNat []) := fun Δ t =>
    decKSet_encKSet H _ Δ t
  refine ⟨fun Δ t ht => by
      obtain ⟨_, _, hdeq⟩ := (hPiff Δ t).mp ht
      exact ⟨.const vNameNat [], gNatSyn_self H bud env U v hE.hcN hE.hokN Δ, IsDefEqB.refl_l hdeq⟩,
    fun Δ pre t ht => (hPiff _ _).mpr (by
      obtain ⟨s, hs, hdeq⟩ := (hPiff Δ t).mp ht
      refine ⟨s.liftN pre.length 0, hTm.2.1 Δ pre s hs, ?_⟩
      simpa [VExpr.liftN, struct1Proj0_liftN] using IsDefEqB.weakenN (Δ := pre) hcl hdeq),
    fun Δ1 Δ2 t hcc ht => (hPiff _ _).mpr (by
      obtain ⟨s, hs, hdeq⟩ := (hPiff Δ1 t).mp ht
      exact ⟨s, hTm.2.2.1 Δ1 Δ2 s hcc hs, isDefEqB_ctxConvB hcl hcc hdeq⟩),
    fun Δ t1 t2 ht1 ht2 A hA => by
      obtain ⟨s1, hs1, hd1⟩ := (hPiff Δ t1).mp ht1
      obtain ⟨s2, hs2, hd2⟩ := (hPiff Δ t2).mp ht2
      have hs12 := hTm.2.2.2.1 Δ s1 s2 hs1 hs2 (.const tyNm [])
        (gStruct1Syn_self H bud env U v tyNm hE.hcT hE.hokT Δ)
      have hp12 := struct1_proj0_congr H bud env U v tyNm ctorNm hE hs12
      exact (hTyN.2.2.2.1 Δ (.const vNameNat []) A (gNatSyn_self H bud env U v hE.hcN hE.hokN Δ)
        hA).transfer_isDefEqB (l := .succ .zero) H.inBound_one
        (.trans hd1 (.trans hp12 (.symm hd2))),
    fun Δ t1 t2 ht1 ⟨A, hA, h12⟩ => (hPiff Δ t2).mpr (by
      obtain ⟨s, hs, hd1⟩ := (hPiff Δ t1).mp ht1
      have h12' := ((decKSet_encKSet H _ Δ A).mp hA).transfer_isDefEqB
        (l := .succ .zero) H.inBound_one h12
      exact ⟨s, hs, .trans (.symm h12') hd1⟩)⟩

theorem gStruct1Type_mem_gSortCar (hcl : env.Closed) (hE : GStruct1Env bud env tyNm ctorNm) :
    IsGTypeAt H bud env U v (.succ .zero) (gStruct1Type H bud env U v tagN tyNm) ∧
    H.mem (gStruct1Type H bud env U v tagN tyNm) (gSortCar H bud env U v (.succ .zero)) := by
  have hG1 := H.groth_U 1 (Nat.le_refl 1) H.inBound_one
  have hP1 := hG1.2.2.2.2.1 _ (encBaseW_mem_U1 H)
  have hcarU1 := gNatCar_mem_U1 H bud env U v
  have hZ_mem : H.mem (gNatZero H) (gNatCar H bud env U v) :=
    (mem_gNatCar_iff H bud env U v).mpr
      ⟨0, H.empty, (mem_gNatBaseCar_iff H bud env U v).mpr (Or.inl rfl), rfl⟩
  have hZ_U1 : H.mem (gNatZero H) (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    hG1.1 _ _ hZ_mem hcarU1
  have htagU1 : H.mem (H.pair (H.natVal tagN) H.empty) (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    hG1.pair_mem (hG1.natVal_mem tagN) hG1.2.1
  have hrelU1 : H.mem (gStruct1Rel H bud env U v tyNm) (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    hG1.rawLam_mem hcarU1 fun _ _ => encKSet_mem_U1 H _
  have hreflU1 : H.mem (gStruct1Refl H bud env U v tyNm) (H.U 1 (Nat.le_refl 1) H.inBound_one) := by
    refine hG1.rawLam_mem hP1 fun φ _ => ?_
    by_cases hTm : IsTmSyn InBound bud env U v (decKSet H (gStruct1Syn H bud env U v tyNm))
        (decKSet H φ)
    · rw [ite_eq_left hTm]
      have hφp : H.mem (gStruct1ProjPhi H bud env U v tyNm φ) (H.powerset (encBaseW H)) :=
        encKSet_mem_powerset H _
      have hTmP := gStruct1ProjPhi_isTmSyn H bud env U v tyNm ctorNm hcl hE hTm
      have hb : H.mem (gData H (gStruct1ProjPhi H bud env U v tyNm φ))
          (gNatBaseCar H bud env U v) :=
        (mem_gNatBaseCar_iff H bud env U v).mpr (Or.inr ⟨_, hφp, hTmP, rfl⟩)
      exact hG1.1 _ _ ((mem_gNatCar_iff H bud env U v).mpr ⟨0, _, hb, rfl⟩) hcarU1
    · rw [ite_eq_right hTm]; exact hZ_U1
  have hGT : IsGTypeAt H bud env U v (.succ .zero) (gStruct1Type H bud env U v tagN tyNm) := by
    refine ⟨trivial, false, H.pair (H.natVal tagN) H.empty, gStruct1Syn H bud env U v tyNm,
      gNatCar H bud env U v, gStruct1Rel H bud env U v tyNm, gStruct1Refl H bud env U v tyNm,
      gNatZero H, rfl, htagU1, encKSet_mem_powerset H _,
      gStruct1Syn_isTySyn H bud env U v tyNm hcl, hZ_mem, (fun h => by cases h),
      (fun _ => ⟨by simp [VLevel.eval], fun hem => by
        obtain ⟨k, base, _, hEq⟩ := (mem_gNatCar_iff H bud env U v).mp hem
        exact gNatElem_ne_empty H k base hEq.symm⟩),
      (fun x hx => by
        unfold gStruct1Rel; rw [H.rawApp_rawLam hx]
        have hEqP : decKSet H (encKSet H (gStruct1ElemSynP H bud env U v tyNm x)) =
            gStruct1ElemSynP H bud env U v tyNm x := by
          funext Δ e; exact propext (decKSet_encKSet H _ Δ e)
        exact ⟨encKSet_mem_powerset H _,
          hEqP.symm ▸ gStruct1ElemSynP_isTmSyn H bud env U v tyNm ctorNm hcl hE hx⟩),
      (fun φ hφ => by
        unfold gStruct1Refl; rw [H.rawApp_rawLam hφ]
        by_cases hTm : IsTmSyn InBound bud env U v (decKSet H (gStruct1Syn H bud env U v tyNm))
            (decKSet H φ)
        · rw [ite_eq_left hTm]
          let φp := gStruct1ProjPhi H bud env U v tyNm φ
          have hφp : H.mem φp (H.powerset (encBaseW H)) := encKSet_mem_powerset H _
          have hTmP := gStruct1ProjPhi_isTmSyn H bud env U v tyNm ctorNm hcl hE hTm
          have hb : H.mem (gData H φp) (gNatBaseCar H bud env U v) :=
            (mem_gNatBaseCar_iff H bud env U v).mpr (Or.inr ⟨φp, hφp, hTmP, rfl⟩)
          have hxM : H.mem (gNatElem H 0 (gData H φp)) (gNatCar H bud env U v) :=
            (mem_gNatCar_iff H bud env U v).mpr ⟨0, gData H φp, hb, rfl⟩
          refine ⟨hxM, fun _ Δ s hs => ?_⟩
          unfold gStruct1Rel; rw [H.rawApp_rawLam hxM, decKSet_encKSet]
          have hsTy : HasTypeB InBound bud env U v Δ s (.const tyNm []) :=
            hTm.2.2.2.1 Δ s s hs hs (.const tyNm [])
              (gStruct1Syn_self H bud env U v tyNm hE.hcT hE.hokT Δ)
          have hpTy := struct1_proj0_congr H bud env U v tyNm ctorNm hE hsTy
          refine ⟨hsTy, (gEffRel_gNatElem_iff H bud env U v hcl hE.hcN hE.hcS hE.hokN hE.hokS
            hb).mpr ?_⟩
          exact Or.inr ⟨gData_ne_empty H φp, φp, hφp, rfl, struct1Proj0 tyNm s,
            (decKSet_encKSet H _ Δ _).mpr ⟨s, hs, hpTy⟩, hpTy⟩
        · rw [ite_eq_right hTm]; exact ⟨hZ_mem, fun h => False.elim (hTm h)⟩)⟩
  refine ⟨hGT, (mem_gSortCar_pos_iff H bud env U v (l := .succ .zero)
    (by simp [VLevel.eval]) H.inBound_one).mpr ⟨hGT, ?_, ?_⟩⟩
  · exact gType_mem_U H htagU1 (encLvlSet_mem_U1 H _) (encKSet_mem_U1 H _) hcarU1 hrelU1 hreflU1
      hZ_U1
  · unfold gStruct1Type; rw [gCar_gType]; exact hcarU1

theorem gEffCar_gStruct1Type (hcl : env.Closed) (hE : GStruct1Env bud env tyNm ctorNm) :
    gEffCar H bud env U v (gStruct1Type H bud env U v tagN tyNm) = gNatCar H bud env U v := by
  have hT := (gStruct1Type_mem_gSortCar H bud env U v tagN tyNm ctorNm hcl hE).2
  rw [gEffCar_of_isGType H bud env U v
    (isGType_of_mem_gSortCar H bud env U v (l := .succ .zero) H.inBound_one hT)]
  unfold gStruct1Type; exact gCar_gType H ..

theorem gEffRel_gStruct1Type_iff (hcl : env.Closed) (hE : GStruct1Env bud env tyNm ctorNm)
    {x : H.Val} (hx : H.mem x (gNatCar H bud env U v)) {Δ e} :
    gEffRel H bud env U v (gStruct1Type H bud env U v tagN tyNm) x Δ e ↔
      HasTypeB InBound bud env U v Δ e (.const tyNm []) ∧
      gEffRel H bud env U v (gNatType H bud env U v) x Δ (struct1Proj0 tyNm e) := by
  have hT := (gStruct1Type_mem_gSortCar H bud env U v tagN tyNm ctorNm hcl hE).2
  rw [gEffRel_of_isGType H bud env U v
    (isGType_of_mem_gSortCar H bud env U v (l := .succ .zero) H.inBound_one hT)]
  unfold gStruct1Type; rw [gRelMap_gType]; unfold gStruct1Rel
  rw [H.rawApp_rawLam hx, decKSet_encKSet]; rfl

/-! ## 3. Glued `tyNm`, `ctorNm`, & `tyNm.mkRec.{l}` `GConstOkAt` -/

theorem gStruct1_const_ok {M : VName → List VLevel → H.Val} (hcl : env.Closed)
    (hvPos : ∀ i < U, 1 ≤ v i) (hE : GStruct1Env bud env tyNm ctorNm)
    (hMT : M tyNm [] = gStruct1Type H bud env U v tagN tyNm) (hB2 : InBound 2) :
    GConstOkAt H bud env U v M tyNm ⟨0, .sort (.succ .zero)⟩ [] := by
  have hTM := (gStruct1Type_mem_gSortCar H bud env U v tagN tyNm ctorNm hcl hE).2
  have hS2 := (isGTypeAt_gSort H bud env U v hcl hvPos (l := .succ .zero) trivial hB2).2
  refine ⟨⟨.succ (.succ .zero), trivial, hB2, by simpa [VExpr.instL, VLevel.inst, gEval] using hS2⟩,
    ⟨trivial, H.inBound_one⟩, ?_, fun Δ => ?_, fun Δ => ?_⟩
  · simp only [VExpr.instL, VLevel.inst, gEval, hMT,
      gEffCar_gSort H bud env U v (l := .succ .zero) trivial H.inBound_one]
    exact hTM
  · simp only [VExpr.instL, VLevel.inst, gSpineSyn, gEval, vExprInstSub]
    unfold gSort; dsimp only; rw [gSyn_gType, decKSet_encKSet]
    exact gSortSyn_self InBound bud env U v (l := .succ .zero) trivial Δ
  · simp only [VExpr.instL, VLevel.inst, gEval, hMT,
      gEffRel_gSort H bud env U v (l := .succ .zero) trivial H.inBound_one hTM]
    unfold gStruct1Type; rw [gSyn_gType]
    exact gStruct1Syn_self H bud env U v tyNm hE.hcT hE.hokT Δ

/-- Glued constructor `ctorNm : Nat → tyNm` = semantic identity on `gNatCar`! -/
@[expose] noncomputable def gStruct1CtorVal : H.Val :=
  gLam H bud env U v (gNatType H bud env U v) fun x => x

theorem gApp_gStruct1CtorVal (hcl : env.Closed)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokN : bud.okConst vNameNat []) (hokS : bud.okConst vNameNatSucc [])
    {x : H.Val} (hx : H.mem x (gNatCar H bud env U v)) :
    gApp H (gStruct1CtorVal H bud env U v) x = x := by
  have hx' : H.mem x (gEffCar H bud env U v (gNatType H bud env U v)) := by
    rwa [gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS]
  unfold gStruct1CtorVal; exact gApp_gLam H bud env U v hx'

theorem gStruct1Ctor_const_ok {M : VName → List VLevel → H.Val} (hcl : env.Closed)
    (hvPos : ∀ i < U, 1 ≤ v i) (hE : GStruct1Env bud env tyNm ctorNm)
    (hMN : M vNameNat [] = gNatType H bud env U v)
    (hMT : M tyNm [] = gStruct1Type H bud env U v tagN tyNm)
    (hMC : M ctorNm [] = gStruct1CtorVal H bud env U v) (hB2 : InBound 2) :
    GConstOkAt H bud env U v M ctorNm ⟨0, .forallE (.const vNameNat []) (.const tyNm [])⟩ [] := by
  let P : VName → List VLevel → Prop := fun c ls => (c = vNameNat ∨ c = tyNm) ∧ ls = []
  have hOk : ∀ {c ci ls'}, env.constants c = some ci → ls'.length = ci.uvars →
      (∀ l' ∈ ls', l'.WF U) → bud.okConst c (ls'.map (VLevel.eval v)) → P c ls' →
      GConstOkAt H bud env U v M c ci ls' := by
    rintro c ci ls' hc _ _ _ ⟨hc1 | hc2, rfl⟩
    · rw [hc1, hE.hcN] at hc; injection hc with hci; subst hci; rw [hc1]
      exact gNat_const_ok H bud env U v hcl hvPos hE.hcN hE.hcS hE.hokN hE.hokS hMN hB2
    · rw [hc2, hE.hcT] at hc; injection hc with hci; subst hci; rw [hc2]
      exact gStruct1_const_ok H bud env U v tagN tyNm ctorNm hcl hvPos hE hMT hB2
  have hTyP : HasTypeBPure H bud env U v M P []
      (.forallE (.const vNameNat []) (.const tyNm []))
      (.sort (.imax (.succ .zero) (.succ .zero))) :=
    .forallE (u := .succ .zero) (w := .succ .zero) trivial trivial H.inBound_one H.inBound_one
      (.const hE.hcN rfl (fun _ h => nomatch h) hE.hokN ⟨Or.inl rfl, rfl⟩)
      (.const hE.hcT rfl (fun _ h => nomatch h) hE.hokT ⟨Or.inr rfl, rfl⟩)
  obtain ⟨hU, hGT, hSp⟩ := gConst_ty_ok_of_pure H bud env U v hcl hvPos hOk
    (uT := .imax (.succ .zero) (.succ .zero)) ⟨trivial, trivial⟩
    (by simpa [VLevel.eval] using H.inBound_one) hTyP
  have hNM := (gNatType_mem_gSortCar H bud env U v hcl hE.hcN hE.hcS hE.hokN hE.hokS).2
  have hTM := (gStruct1Type_mem_gSortCar H bud env U v tagN tyNm ctorNm hcl hE).2
  have hCarN := gEffCar_gNatType H bud env U v hcl hE.hcN hE.hcS hE.hokN hE.hokS
  have hCarT := gEffCar_gStruct1Type H bud env U v tagN tyNm ctorNm hcl hE
  have hEvPi : gEval H bud env U v M [] (.forallE (.const vNameNat []) (.const tyNm [])) =
      gPi H bud env U v (gNatType H bud env U v)
        (fun _ => gStruct1Type H bud env U v tagN tyNm) := by
    simp [gEval, hMN, hMT]
  have hMem : H.mem (gStruct1CtorVal H bud env U v)
      (gEffCar H bud env U v (gPi H bud env U v (gNatType H bud env U v)
        fun _ => gStruct1Type H bud env U v tagN tyNm)) :=
    gLam_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := .succ .zero)
      trivial trivial H.inBound_one H.inBound_one hNM (fun _ _ => hTM)
      (fun x hx => by rw [hCarT]; rwa [hCarN] at hx)
  have hInst : (VExpr.forallE (.const vNameNat []) (.const tyNm [])).instL [] =
      .forallE (.const vNameNat []) (.const tyNm []) := rfl
  refine ⟨hInst.symm ▸ hU, hInst.symm ▸ hGT, by rw [hInst, hEvPi, hMC]; exact hMem,
    fun Δ => hInst.symm ▸ hSp Δ, fun Δ => ?_⟩
  rw [hInst, hEvPi, hMC]
  have hPiM := (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero) (w := .succ .zero)
    trivial trivial H.inBound_one H.inBound_one hNM (fun _ _ => hTM)).2
  have hSyn0 : decKSet H (gPiSyn H bud env U v (gNatType H bud env U v)
      fun _ => gStruct1Type H bud env U v tagN tyNm) Δ
      (.forallE (.const vNameNat []) (.const tyNm [])) := by
    have h1 := gSpineSyn_of_isGType H bud env U v M
      (hEvPi.symm ▸ isGType_of_mem_gSortCar H bud env U v (l := .imax (.succ .zero) (.succ .zero))
        (by simpa [VLevel.eval] using H.inBound_one) hPiM) (hSp Δ)
    rw [hEvPi, gSyn_gPi] at h1; simpa [vExprInstSub] using h1
  have hC0 : HasTypeB InBound bud env U v Δ (.const ctorNm [])
      (.forallE (.const vNameNat []) (.const tyNm [])) :=
    .constDF hE.hcC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hokC
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ .zero) (w := .succ .zero)
    trivial trivial H.inBound_one H.inBound_one hNM (fun _ _ => hTM) hMem ⟨_, hSyn0, hC0⟩
    fun pre Δ' a ea _ ha hRa => ?_
  have haCar : H.mem a (gNatCar H bud env U v) := hCarN ▸ ha
  rw [gApp_gStruct1CtorVal H bud env U v hcl hE.hcN hE.hcS hE.hokN hE.hokS haCar]
  have hC : HasTypeB InBound bud env U v Δ' (.const ctorNm [])
      (.forallE (.const vNameNat []) (.const tyNm [])) :=
    .constDF hE.hcC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hokC
  have hNSyn : decKSet H (gSyn H (gNatType H bud env U v)) Δ' (.const vNameNat []) := by
    unfold gNatType; rw [gSyn_gType]; exact gNatSyn_self H bud env U v hE.hcN hE.hokN Δ'
  have heaTy : HasTypeB InBound bud env U v Δ' ea (.const vNameNat []) :=
    gEffRel_hasType_of_mem H bud env U v (l := .succ .zero) H.inBound_one hNM ha hRa hNSyn
  have hAppTy : HasTypeB InBound bud env U v Δ' (.app (.const ctorNm []) ea) (.const tyNm []) := by
    simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hC heaTy
  have hPR := struct1_projRed_apply H bud env U v tyNm ctorNm hE heaTy
  simp only [VExpr.liftN]
  rw [gEffRel_gStruct1Type_iff H bud env U v tagN tyNm ctorNm hcl hE haCar]
  exact ⟨hAppTy, gEffRel_of_defeq_of_mem H bud env U v (l := .succ .zero) H.inBound_one hNM ha hRa
    hNSyn (.symm hPR)⟩

/-- Glued dependent recursor `tyNm.mkRec.{l}` = `λ mot minor s, minor s` on `gNatCar`! -/
@[expose] noncomputable def gStruct1RecVal (l : VLevel) : H.Val :=
  let T := gStruct1Type H bud env U v tagN tyNm
  let S0 := gPi H bud env U v T (fun _ => gSort H bud env U v l)
  gLam H bud env U v S0 fun mot =>
    gLam H bud env U v (gPi H bud env U v (gNatType H bud env U v) fun x => gApp H mot x) fun c =>
      gLam H bud env U v T fun s => gApp H c s

theorem gStruct1RecVal_congr {l1 l2 : VLevel} (hw1 : l1.WF U) (hw2 : l2.WF U) (heq : l1.Equiv l2)
    (hBl1 : InBound (l1.eval v)) :
    gStruct1RecVal H bud env U v tagN tyNm l1 = gStruct1RecVal H bud env U v tagN tyNm l2 := by
  unfold gStruct1RecVal
  rw [gSort_congr_lvl H bud env U v hw1 hw2 heq hBl1]

private theorem gStruct1Rec_pure_teles {M : VName → List VLevel → H.Val}
    {P : VName → List VLevel → Prop} (hE : GStruct1Env bud env tyNm ctorNm)
    (hPN : P vNameNat []) (hPT : P tyNm []) (hPC : P ctorNm [])
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1)) :
    let tMot := VExpr.forallE (.const tyNm []) (.sort l)
    let tMin := VExpr.forallE (.const vNameNat [])
      (.app (.bvar 1) (.app (.const ctorNm []) (.bvar 0)))
    HasTypeBPure H bud env U v M P [] tMot (.sort (.imax (.succ .zero) (.succ l))) ∧
    HasTypeBPure H bud env U v M P [tMot] tMin (.sort (.imax (.succ .zero) l)) ∧
    HasTypeBPure H bud env U v M P [tMin, tMot]
      (.forallE (.const tyNm []) (.app (.bvar 2) (.bvar 0))) (.sort (.imax (.succ .zero) l)) := by
  intro tMot tMin
  have hBl := H.inBound_down (Nat.le_succ _) hBs
  have hN : ∀ Γ, HasTypeBPure H bud env U v M P Γ (.const vNameNat []) (.sort (.succ .zero)) :=
    fun _ => .const hE.hcN rfl (fun _ h => nomatch h) hE.hokN hPN
  have hT : ∀ Γ, HasTypeBPure H bud env U v M P Γ (.const tyNm []) (.sort (.succ .zero)) :=
    fun _ => .const hE.hcT rfl (fun _ h => nomatch h) hE.hokT hPT
  have hC : ∀ Γ, HasTypeBPure H bud env U v M P Γ (.const ctorNm [])
      (.forallE (.const vNameNat []) (.const tyNm [])) :=
    fun _ => .const hE.hcC rfl (fun _ h => nomatch h) hE.hokC hPC
  have hMotP : HasTypeBPure H bud env U v M P [] tMot (.sort (.imax (.succ .zero) (.succ l))) :=
    .forallE (u := .succ .zero) (w := .succ l) trivial hwl H.inBound_one hBs (hT []) (.sort hwl hBs)
  have hMinP : HasTypeBPure H bud env U v M P [tMot] tMin (.sort (.imax (.succ .zero) l)) := by
    have hArg : HasTypeBPure H bud env U v M P [.const vNameNat [], tMot]
        (.app (.const ctorNm []) (.bvar 0)) (.const tyNm []) := by
      simpa [VExpr.inst] using HasTypeBPure.app (hC _) (.bvar .zero)
    have hMb : HasTypeBPure H bud env U v M P [.const vNameNat [], tMot] (.bvar 1) tMot := by
      simpa [tMot, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env)
        (U := U) (v := v) (M := M) (Pconst := P) (Γ := [.const vNameNat [], tMot]) (.succ .zero)
    exact .forallE (u := .succ .zero) (w := l) trivial hwl H.inBound_one hBl (hN _)
      (by simpa [VExpr.inst] using HasTypeBPure.app hMb hArg)
  have hBodyP : HasTypeBPure H bud env U v M P [tMin, tMot]
      (.forallE (.const tyNm []) (.app (.bvar 2) (.bvar 0))) (.sort (.imax (.succ .zero) l)) := by
    have hMb : HasTypeBPure H bud env U v M P [.const tyNm [], tMin, tMot] (.bvar 2) tMot := by
      simpa [tMot, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env)
        (U := U) (v := v) (M := M) (Pconst := P) (Γ := [.const tyNm [], tMin, tMot])
        (.succ (.succ .zero))
    exact .forallE (u := .succ .zero) (w := l) trivial hwl H.inBound_one hBl (hT _)
      (by simpa [VExpr.inst] using HasTypeBPure.app hMb (.bvar .zero))
  exact ⟨hMotP, hMinP, hBodyP⟩

theorem gStruct1Rec_const_ok {M : VName → List VLevel → H.Val} (hcl : env.Closed)
    (hvPos : ∀ i < U, 1 ≤ v i) (hE : GStruct1Env bud env tyNm ctorNm)
    (hMN : M vNameNat [] = gNatType H bud env U v)
    (hMT : M tyNm [] = gStruct1Type H bud env U v tagN tyNm)
    (hMC : M ctorNm [] = gStruct1CtorVal H bud env U v)
    (hB2 : InBound 2) {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1))
    (hokR : bud.okConst tyNm.mkRec [l.eval v])
    (hokIota : bud.okDefEq (struct1IotaDfK tyNm ctorNm) [l.eval v])
    (hMR : M tyNm.mkRec [l] = gStruct1RecVal H bud env U v tagN tyNm l) :
    GConstOkAt H bud env U v M tyNm.mkRec ⟨1, struct1RecTyK tyNm ctorNm⟩ [l] := by
  let T := gStruct1Type H bud env U v tagN tyNm
  let Nt := gNatType H bud env U v
  let S0 := gPi H bud env U v T (fun _ => gSort H bud env U v l)
  let Fmin : H.Val → H.Val := fun mot => gPi H bud env U v Nt (fun x => gApp H mot x)
  let Farg : H.Val → H.Val := fun mot => gPi H bud env U v T (fun s => gApp H mot s)
  let S1 : H.Val → H.Val := fun mot => gPi H bud env U v (Fmin mot) (fun _ => Farg mot)
  let Stot := gPi H bud env U v S0 S1
  have hBl := H.inBound_down (Nat.le_succ _) hBs
  have hBim0 : InBound ((VLevel.imax (.succ .zero) (.succ l)).eval v) :=
    inBound_imax H H.inBound_one hBs
  have hBim1 : InBound ((VLevel.imax (.succ .zero) l).eval v) :=
    inBound_imax H H.inBound_one hBl
  have hBim2 : InBound ((VLevel.imax (.imax (.succ .zero) l) (.imax (.succ .zero) l)).eval v) :=
    inBound_imax H hBim1 hBim1
  have hBtot := inBound_imax H hBim0 hBim2
  have hNM := (gNatType_mem_gSortCar H bud env U v hcl hE.hcN hE.hcS hE.hokN hE.hokS).2
  have hTM := (gStruct1Type_mem_gSortCar H bud env U v tagN tyNm ctorNm hcl hE).2
  have hSM := (isGTypeAt_gSort H bud env U v hcl hvPos hwl hBs).2
  have hCarN := gEffCar_gNatType H bud env U v hcl hE.hcN hE.hcS hE.hokN hE.hokS
  have hCarT := gEffCar_gStruct1Type H bud env U v tagN tyNm ctorNm hcl hE
  have hS0M := (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero) (w := .succ l)
    trivial hwl H.inBound_one hBs hTM (fun _ _ => hSM)).2
  have hAppM : ∀ {mot x}, H.mem mot (gEffCar H bud env U v S0) → H.mem x (gNatCar H bud env U v) →
      H.mem (gApp H mot x) (gSortCar H bud env U v l) := fun {mot x} hm hx => by
    have h1 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := .succ l)
      trivial hwl H.inBound_one hBs hTM (fun _ _ => hSM) hm (hCarT.symm ▸ hx)
    rwa [gEffCar_gSort H bud env U v hwl hBl] at h1
  have hFminM : ∀ {mot}, H.mem mot (gEffCar H bud env U v S0) →
      H.mem (Fmin mot) (gSortCar H bud env U v (.imax (.succ .zero) l)) := fun hm =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero) (w := l) trivial hwl
      H.inBound_one hBl hNM (fun _ hx => hAppM hm (hCarN ▸ hx))).2
  have hFargM : ∀ {mot}, H.mem mot (gEffCar H bud env U v S0) →
      H.mem (Farg mot) (gSortCar H bud env U v (.imax (.succ .zero) l)) := fun hm =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero) (w := l) trivial hwl
      H.inBound_one hBl hTM (fun _ hx => hAppM hm (hCarT ▸ hx))).2
  have hS1M : ∀ {mot}, H.mem mot (gEffCar H bud env U v S0) →
      H.mem (S1 mot) (gSortCar H bud env U v
        (.imax (.imax (.succ .zero) l) (.imax (.succ .zero) l))) := fun hm =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .imax (.succ .zero) l)
      (w := .imax (.succ .zero) l) ⟨trivial, hwl⟩ ⟨trivial, hwl⟩ hBim1 hBim1
      (hFminM hm) (fun _ _ => hFargM hm)).2
  have hStotM := (gPi_mem_gSortCar_imax H bud env U v hcl hvPos
    (u := .imax (.succ .zero) (.succ l))
    (w := .imax (.imax (.succ .zero) l) (.imax (.succ .zero) l))
    ⟨trivial, hwl⟩ ⟨⟨trivial, hwl⟩, ⟨trivial, hwl⟩⟩ hBim0 hBim2 hS0M (fun _ hm => hS1M hm)).2
  let P : VName → List VLevel → Prop :=
    fun c ls => (c = vNameNat ∨ c = tyNm ∨ c = ctorNm) ∧ ls = []
  have hOk : ∀ {c ci ls'}, env.constants c = some ci → ls'.length = ci.uvars →
      (∀ l' ∈ ls', l'.WF U) → bud.okConst c (ls'.map (VLevel.eval v)) → P c ls' →
      GConstOkAt H bud env U v M c ci ls' := by
    rintro c ci ls' hc _ _ _ ⟨hc1 | hc2 | hc3, rfl⟩
    · rw [hc1, hE.hcN] at hc; injection hc with hci; subst hci; rw [hc1]
      exact gNat_const_ok H bud env U v hcl hvPos hE.hcN hE.hcS hE.hokN hE.hokS hMN hB2
    · rw [hc2, hE.hcT] at hc; injection hc with hci; subst hci; rw [hc2]
      exact gStruct1_const_ok H bud env U v tagN tyNm ctorNm hcl hvPos hE hMT hB2
    · rw [hc3, hE.hcC] at hc; injection hc with hci; subst hci; rw [hc3]
      exact gStruct1Ctor_const_ok H bud env U v tagN tyNm ctorNm hcl hvPos hE hMN hMT hMC hB2
  obtain ⟨hMotP, hMinP, hBodyP⟩ :=
    gStruct1Rec_pure_teles H bud env U v tyNm ctorNm (M := M) (P := P)
    hE ⟨Or.inl rfl, rfl⟩ ⟨Or.inr (Or.inl rfl), rfl⟩ ⟨Or.inr (Or.inr rfl), rfl⟩ hwl hBs
  have hTyEq : (struct1RecTyK tyNm ctorNm).instL [l] =
      .forallE (.forallE (.const tyNm []) (.sort l))
        (.forallE (.forallE (.const vNameNat [])
            (.app (.bvar 1) (.app (.const ctorNm []) (.bvar 0))))
          (.forallE (.const tyNm []) (.app (.bvar 2) (.bvar 0)))) := by
    simp [struct1RecTyK, VExpr.instL, VLevel.inst]
  let uTot : VLevel :=
    .imax (.imax (.succ .zero) (.succ l)) (.imax (.imax (.succ .zero) l) (.imax (.succ .zero) l))
  have hTyP : HasTypeBPure H bud env U v M P [] ((struct1RecTyK tyNm ctorNm).instL [l])
      (.sort uTot) := by
    rw [hTyEq]
    exact .forallE (u := .imax (.succ .zero) (.succ l))
      (w := .imax (.imax (.succ .zero) l) (.imax (.succ .zero) l))
      ⟨trivial, hwl⟩ ⟨⟨trivial, hwl⟩, ⟨trivial, hwl⟩⟩ hBim0 hBim2 hMotP
      (.forallE (u := .imax (.succ .zero) l) (w := .imax (.succ .zero) l)
        ⟨trivial, hwl⟩ ⟨trivial, hwl⟩ hBim1 hBim1 hMinP hBodyP)
  obtain ⟨hU, hGT, hSp⟩ := gConst_ty_ok_of_pure H bud env U v hcl hvPos hOk (uT := uTot)
    ⟨⟨trivial, hwl⟩, ⟨⟨trivial, hwl⟩, ⟨trivial, hwl⟩⟩⟩ hBtot hTyP
  have hFminEq : ∀ mot, gPi H bud env U v Nt
      (fun x => gApp H mot (gApp H (gStruct1CtorVal H bud env U v) x)) = Fmin mot := fun mot =>
    gPi_congr H bud env U v fun x hx => by
      rw [gApp_gStruct1CtorVal H bud env U v hcl hE.hcN hE.hcS hE.hokN hE.hokS (hCarN ▸ hx)]
  have hEvTot : gEval H bud env U v M [] ((struct1RecTyK tyNm ctorNm).instL [l]) = Stot := by
    rw [hTyEq]; simp only [Stot, S0, S1, Fmin, Farg, T, Nt, gEval, hMN, hMT, hMC,
      List.getD_cons_zero, List.getD_cons_succ]
    refine gPi_congr H bud env U v fun mot _ => ?_
    rw [hFminEq mot]
  have hMem : H.mem (gStruct1RecVal H bud env U v tagN tyNm l) (gEffCar H bud env U v Stot) := by
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := .imax (.succ .zero) (.succ l))
      (w := .imax (.imax (.succ .zero) l) (.imax (.succ .zero) l))
      ⟨trivial, hwl⟩ ⟨⟨trivial, hwl⟩, ⟨trivial, hwl⟩⟩ hBim0 hBim2 hS0M
      (fun _ hm => hS1M hm) fun mot hm => ?_
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := .imax (.succ .zero) l)
      (w := .imax (.succ .zero) l) ⟨trivial, hwl⟩ ⟨trivial, hwl⟩ hBim1 hBim1
      (hFminM hm) (fun _ _ => hFargM hm) fun c hc => ?_
    exact gLam_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := l) trivial hwl
      H.inBound_one hBl hTM (fun _ hs => hAppM hm (hCarT ▸ hs)) fun s hs =>
        gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := l) trivial hwl
          H.inBound_one hBl hNM (fun _ hx => hAppM hm (hCarN ▸ hx)) hc (hCarN.symm ▸ hCarT ▸ hs)
  refine ⟨hU, hGT, by rw [hEvTot, hMR]; exact hMem, hSp, fun Δ => ?_⟩
  rw [hEvTot, hMR]
  have hRConst : ∀ Δ', HasTypeB InBound bud env U v Δ' (.const tyNm.mkRec [l])
      ((struct1RecTyK tyNm ctorNm).instL [l]) := fun _ =>
    .constDF hE.hcR rfl rfl (fun _ h => by simp at h; exact h ▸ hwl)
      (fun _ h => by simp at h; exact h ▸ hwl) (.cons (VLevel.equiv_refl _) .nil)
      (by simpa using hokR)
  have hclTy : ((struct1RecTyK tyNm ctorNm).instL [l]).ClosedN 0 :=
    (IsDefEqB.closedN hcl (hTyP.to_hasTypeB hcl)).1
  have hSyn0 :
      decKSet H (gPiSyn H bud env U v S0 S1) Δ ((struct1RecTyK tyNm ctorNm).instL [l]) := by
    have h1 := gSpineSyn_of_isGType H bud env U v M
      (hEvTot.symm ▸ isGType_of_mem_gSortCar H bud env U v hBtot hStotM) (hSp Δ)
    rw [instSub_closed hclTy, hEvTot, gSyn_gPi] at h1; exact h1
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .imax (.succ .zero) (.succ l))
    (w := .imax (.imax (.succ .zero) l) (.imax (.succ .zero) l))
    ⟨trivial, hwl⟩ ⟨⟨trivial, hwl⟩, ⟨trivial, hwl⟩⟩ hBim0 hBim2 hS0M (fun _ hm => hS1M hm)
    hMem ⟨_, hSyn0, hRConst Δ⟩ fun pre1 Δ1 mot em _ hmot hRm => ?_
  have hEvS0 : gEval H bud env U v M [] (.forallE (.const tyNm []) (.sort l)) = S0 := by
    simp only [S0, T, gEval, hMT]
  have hEv1 : gEval H bud env U v M [mot]
      (.forallE (.forallE (.const vNameNat []) (.app (.bvar 1) (.app (.const ctorNm []) (.bvar 0))))
        (.forallE (.const tyNm []) (.app (.bvar 2) (.bvar 0)))) = S1 mot := by
    simp only [S1, Fmin, Farg, Nt, T, gEval, hMN, hMT, hMC,
      List.getD_cons_zero, List.getD_cons_succ]
    rw [hFminEq mot]
  have hEvFmin : gEval H bud env U v M [mot]
      (.forallE (.const vNameNat []) (.app (.bvar 1) (.app (.const ctorNm []) (.bvar 0)))) =
      Fmin mot := by
    simp only [Fmin, Nt, gEval, hMN, hMC, List.getD_cons_zero, List.getD_cons_succ]
    exact hFminEq mot
  have hSp1At : ∀ Δ' em', gEffRel H bud env U v S0 mot Δ' em' →
      gSpineSyn H bud env U v M [mot]
        (.forallE (.forallE (.const vNameNat [])
            (.app (.bvar 1) (.app (.const ctorNm []) (.bvar 0))))
          (.forallE (.const tyNm []) (.app (.bvar 2) (.bvar 0)))) Δ' [em'] := fun Δ' em' hRm' => by
    have h0 := hSp Δ'; rw [hTyEq] at h0
    exact h0.2.2 [] Δ' mot em' (.refl _) (hEvS0.symm ▸ hmot) (hEvS0.symm ▸ hRm')
  have hS0Syn : ∀ Δ', decKSet H (gSyn H S0) Δ' (.forallE (.const tyNm []) (.sort l)) := fun Δ' => by
    have h1 := hSp Δ'; rw [hTyEq] at h1
    simpa [hEvS0, vExprInstSub] using h1.2.1
  have hSub1 : vExprInstSub [em] 0
      (.forallE (.forallE (.const vNameNat []) (.app (.bvar 1) (.app (.const ctorNm []) (.bvar 0))))
        (.forallE (.const tyNm []) (.app (.bvar 2) (.bvar 0)))) =
      .forallE (.forallE (.const vNameNat [])
          (.app (em.liftN 1 0) (.app (.const ctorNm []) (.bvar 0))))
        (.forallE (.const tyNm []) (.app (em.liftN 2 0) (.bvar 0))) := by
    simp [vExprInstSub]
  have hSp1 := hSp1At Δ1 em hRm
  have hSyn1 : decKSet H (gPiSyn H bud env U v (Fmin mot) fun _ => Farg mot) Δ1
      (.forallE (.forallE (.const vNameNat [])
          (.app (em.liftN 1 0) (.app (.const ctorNm []) (.bvar 0))))
        (.forallE (.const tyNm []) (.app (em.liftN 2 0) (.bvar 0)))) := by
    have h1 := gSpineSyn_of_isGType H bud env U v M
      (hEv1.symm ▸ isGType_of_mem_gSortCar H bud env U v hBim2 (hS1M hmot)) hSp1
    rw [hEv1, gSyn_gPi, hSub1] at h1; exact h1
  have hEmTy1 : HasTypeB InBound bud env U v Δ1 em (.forallE (.const tyNm []) (.sort l)) :=
    gEffRel_hasType_of_mem H bud env U v hBim0 hS0M hmot hRm (hS0Syn Δ1)
  have hRec1 : HasTypeB InBound bud env U v Δ1 (.app (.const tyNm.mkRec [l]) em)
      (.forallE (.forallE (.const vNameNat [])
          (.app (em.liftN 1 0) (.app (.const ctorNm []) (.bvar 0))))
        (.forallE (.const tyNm []) (.app (em.liftN 2 0) (.bvar 0)))) := by
    have h0 := IsDefEqB.appDF (hTyEq ▸ hRConst Δ1) hEmTy1
    simpa [HasTypeB, VExpr.inst, VExpr.liftN, VExpr.liftN_zero] using h0
  have hRec1Mem : H.mem (gApp H (gStruct1RecVal H bud env U v tagN tyNm l) mot)
      (gEffCar H bud env U v (S1 mot)) :=
    gApp_mem_gPi H bud env U v hcl hvPos (u := .imax (.succ .zero) (.succ l))
      (w := .imax (.imax (.succ .zero) l) (.imax (.succ .zero) l))
      ⟨trivial, hwl⟩ ⟨⟨trivial, hwl⟩, ⟨trivial, hwl⟩⟩ hBim0 hBim2 hS0M (fun _ hm => hS1M hm)
      hMem hmot
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .imax (.succ .zero) l)
    (w := .imax (.succ .zero) l) ⟨trivial, hwl⟩ ⟨trivial, hwl⟩ hBim1 hBim1
    (hFminM hmot) (fun _ _ => hFargM hmot) hRec1Mem
    ⟨_, hSyn1, by simpa [VExpr.liftN] using hRec1⟩ fun pre2 Δ2 c ec hcc2 hc hRc => ?_
  have hSp2 := hSp1.2.2 pre2 Δ2 c ec hcc2 (hEvFmin.symm ▸ hc) (hEvFmin.symm ▸ hRc)
  have hEv2 : gEval H bud env U v M [c, mot]
      (.forallE (.const tyNm []) (.app (.bvar 2) (.bvar 0))) = Farg mot := by
    simp only [Farg, T, gEval, hMT, List.getD_cons_zero, List.getD_cons_succ]
  have hSyn2 : decKSet H (gPiSyn H bud env U v T fun s => gApp H mot s) Δ2
      (.forallE (.const tyNm []) (.app ((em.liftN pre2.length 0).liftN 1 0) (.bvar 0))) := by
    have h1 := gSpineSyn_of_isGType H bud env U v M
      (hEv2.symm ▸ isGType_of_mem_gSortCar H bud env U v hBim1 (hFargM hmot)) hSp2
    rw [hEv2, gSyn_gPi] at h1
    simpa [vExprInstSub, VExpr.liftN_zero] using h1
  have hRm2 : gEffRel H bud env U v S0 mot Δ2 (em.liftN pre2.length 0) :=
    gEffRel_weaken_ctxConv_aux H bud env U v hcl hBim0 hS0M hmot hcc2 hRm
  have hFminSyn2 : decKSet H (gSyn H (Fmin mot)) Δ2
      (.forallE (.const vNameNat [])
        (.app ((em.liftN pre2.length 0).liftN 1 0) (.app (.const ctorNm []) (.bvar 0)))) := by
    have h1 := (hSp1At Δ2 (em.liftN pre2.length 0) hRm2).2.1
    rw [hEvFmin] at h1; simpa [vExprInstSub, VExpr.liftN_zero] using h1
  have hEcTy2 : HasTypeB InBound bud env U v Δ2 ec
      (.forallE (.const vNameNat [])
        (.app ((em.liftN pre2.length 0).liftN 1 0) (.app (.const ctorNm []) (.bvar 0)))) :=
    gEffRel_hasType_of_mem H bud env U v hBim1 (hFminM hmot) hc hRc hFminSyn2
  have hRec1W : HasTypeB InBound bud env U v Δ2
      (.app (.const tyNm.mkRec [l]) (em.liftN pre2.length 0))
      (.forallE (.forallE (.const vNameNat [])
          (.app ((em.liftN pre2.length 0).liftN 1 0) (.app (.const ctorNm []) (.bvar 0))))
        (.forallE (.const tyNm []) (.app ((em.liftN pre2.length 0).liftN 2 0) (.bvar 0)))) := by
    have hEmTy2 := gEffRel_hasType_of_mem H bud env U v hBim0 hS0M hmot hRm2 (hS0Syn Δ2)
    have h0 := IsDefEqB.appDF (hTyEq ▸ hRConst Δ2) hEmTy2
    simpa [HasTypeB, VExpr.inst, VExpr.liftN, VExpr.liftN_zero] using h0
  have hRec2 : HasTypeB InBound bud env U v Δ2
      (.app (.app (.const tyNm.mkRec [l]) (em.liftN pre2.length 0)) ec)
      (.forallE (.const tyNm []) (.app ((em.liftN pre2.length 0).liftN 1 0) (.bvar 0))) := by
    have h1 := IsDefEqB.appDF hRec1W hEcTy2
    simpa [HasTypeB, VExpr.inst, VExpr.liftN,
      VExpr.inst_liftN_ge (em.liftN pre2.length 0) ec 1 0 1 (Nat.zero_le _) (Nat.le_refl _)]
      using h1
  have hRec2Mem : H.mem (gApp H (gApp H (gStruct1RecVal H bud env U v tagN tyNm l) mot) c)
      (gEffCar H bud env U v (Farg mot)) :=
    gApp_mem_gPi H bud env U v hcl hvPos (u := .imax (.succ .zero) l) (w := .imax (.succ .zero) l)
      ⟨trivial, hwl⟩ ⟨trivial, hwl⟩ hBim1 hBim1 (hFminM hmot) (fun _ _ => hFargM hmot) hRec1Mem hc
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ .zero) (w := l) trivial hwl
    H.inBound_one hBl hTM (fun _ hs => hAppM hmot (hCarT ▸ hs)) hRec2Mem
    ⟨_, hSyn2, by simpa [VExpr.liftN] using hRec2⟩ fun pre3 Δ3 s es hcc3 hs hRs => ?_
  have hAppRec : gApp H (gApp H (gApp H (gStruct1RecVal H bud env U v tagN tyNm l) mot) c) s =
      gApp H c s := by
    have h1 : gApp H (gStruct1RecVal H bud env U v tagN tyNm l) mot =
        gLam H bud env U v (Fmin mot) fun c' => gLam H bud env U v T fun s' => gApp H c' s' := by
      unfold gStruct1RecVal; exact gApp_gLam H bud env U v hmot
    rw [h1, gApp_gLam H bud env U v hc, gApp_gLam H bud env U v hs]
  rw [hAppRec]
  have hsCar : H.mem s (gNatCar H bud env U v) := hCarT ▸ hs
  obtain ⟨hesTy, hRproj⟩ :=
    (gEffRel_gStruct1Type_iff H bud env U v tagN tyNm ctorNm hcl hE hsCar).mp hRs
  have hRm3 : gEffRel H bud env U v S0 mot Δ3 ((em.liftN pre2.length 0).liftN pre3.length 0) :=
    gEffRel_weaken_ctxConv_aux H bud env U v hcl hBim0 hS0M hmot hcc3 hRm2
  have hRc3 : gEffRel H bud env U v (Fmin mot) c Δ3 (ec.liftN pre3.length 0) :=
    gEffRel_weaken_ctxConv_aux H bud env U v hcl hBim1 (hFminM hmot) hc hcc3 hRc
  have hRapp := gEffRel_gPi_elim H bud env U v hcl hvPos (u := .succ .zero) (w := l) trivial hwl
    H.inBound_one hBl hNM (fun _ hx => hAppM hmot (hCarN ▸ hx)) hc (hCarN.symm ▸ hsCar) hRc3 hRproj
  let hEm3 := (em.liftN pre2.length 0).liftN pre3.length 0
  let hEc3 := ec.liftN pre3.length 0
  have hEmTy3 : HasTypeB InBound bud env U v Δ3 hEm3 (.forallE (.const tyNm []) (.sort l)) :=
    gEffRel_hasType_of_mem H bud env U v hBim0 hS0M hmot hRm3 (hS0Syn Δ3)
  have hFminSyn3 : decKSet H (gSyn H (Fmin mot)) Δ3
      (.forallE (.const vNameNat [])
        (.app (hEm3.liftN 1 0) (.app (.const ctorNm []) (.bvar 0)))) := by
    have h1 := (hSp1At Δ3 hEm3 hRm3).2.1
    rw [hEvFmin] at h1; simpa [vExprInstSub, VExpr.liftN_zero] using h1
  have hEcTy3 : HasTypeB InBound bud env U v Δ3 hEc3
      (.forallE (.const vNameNat []) (.app (hEm3.liftN 1 0) (.app (.const ctorNm []) (.bvar 0)))) :=
    gEffRel_hasType_of_mem H bud env U v hBim1 (hFminM hmot) hc hRc3 hFminSyn3
  have hProjTy : HasTypeB InBound bud env U v Δ3 (struct1Proj0 tyNm es) (.const vNameNat []) :=
    struct1_proj0_congr H bud env U v tyNm ctorNm hE hesTy
  have hIota := struct1_iota_apply H bud env U v tyNm ctorNm hcl hE hwl hBs hokR hokIota
    hEmTy3 hEcTy3 hProjTy
  have hEta := struct1_eta_apply H bud env U v tyNm ctorNm hE hesTy
  have hRec3 : HasTypeB InBound bud env U v Δ3
      (.app (.app (.const tyNm.mkRec [l]) hEm3) hEc3)
      (.forallE (.const tyNm []) (.app (hEm3.liftN 1 0) (.bvar 0))) := by
    have h0 := IsDefEqB.appDF (hTyEq ▸ hRConst Δ3) hEmTy3
    simp only [VExpr.inst] at h0
    have h1 := IsDefEqB.appDF h0 hEcTy3
    simpa [HasTypeB, VExpr.inst, VExpr.liftN,
      VExpr.inst_liftN_ge hEm3 hEc3 1 0 1 (Nat.zero_le _) (Nat.le_refl _)] using h1
  have hCongr : IsDefEqB InBound bud env U v Δ3
      (.app (.app (.app (.const tyNm.mkRec [l]) hEm3) hEc3) es)
      (.app (.app (.app (.const tyNm.mkRec [l]) hEm3) hEc3)
        (.app (.const ctorNm []) (struct1Proj0 tyNm es)))
      (.app hEm3 es) := by
    simpa [VExpr.inst, VExpr.inst_liftN, VExpr.liftN_zero] using IsDefEqB.appDF hRec3 hEta
  have hTyEq3 : IsDefEqB InBound bud env U v Δ3
      (.app hEm3 es) (.app hEm3 (.app (.const ctorNm []) (struct1Proj0 tyNm es))) (.sort l) := by
    simpa [VExpr.inst] using IsDefEqB.appDF hEmTy3 hEta
  have hFull : IsDefEqB InBound bud env U v Δ3
      (.app hEc3 (struct1Proj0 tyNm es))
      (.app (.app (.app (.const tyNm.mkRec [l]) hEm3) hEc3) es)
      (.app hEm3 (.app (.const ctorNm []) (struct1Proj0 tyNm es))) :=
    .trans (.symm hIota) (.symm (.defeq hBl hTyEq3 hCongr))
  have hCtorRel :
      gEffRel H bud env U v T s Δ3 (.app (.const ctorNm []) (struct1Proj0 tyNm es)) := by
    have hC3 : HasTypeB InBound bud env U v Δ3 (.const ctorNm [])
        (.forallE (.const vNameNat []) (.const tyNm [])) :=
      .constDF hE.hcC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hokC
    have hCeTy : HasTypeB InBound bud env U v Δ3 (.app (.const ctorNm []) (struct1Proj0 tyNm es))
        (.const tyNm []) := by simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hC3 hProjTy
    have hPR := struct1_projRed_apply H bud env U v tyNm ctorNm hE hProjTy
    have hNSyn3 : decKSet H (gSyn H Nt) Δ3 (.const vNameNat []) := by
      unfold Nt gNatType; rw [gSyn_gType]; exact gNatSyn_self H bud env U v hE.hcN hE.hokN Δ3
    rw [gEffRel_gStruct1Type_iff H bud env U v tagN tyNm ctorNm hcl hE hsCar]
    exact ⟨hCeTy, gEffRel_of_defeq_of_mem H bud env U v (l := .succ .zero) H.inBound_one hNM
      (hCarN.symm ▸ hsCar) hRproj hNSyn3 (.symm hPR)⟩
  have hSynRes : decKSet H (gSyn H (gApp H mot s)) Δ3
      (.app hEm3 (.app (.const ctorNm []) (struct1Proj0 tyNm es))) := by
    have hEl := gEffRel_gPi_elim H bud env U v hcl hvPos (u := .succ .zero) (w := .succ l)
      trivial hwl H.inBound_one hBs hTM (fun _ _ => hSM) hmot hs hRm3 hCtorRel
    rwa [gEffRel_gSort H bud env U v hwl hBl (hAppM hmot hsCar)] at hEl
  have hValMem : H.mem (gApp H c s) (gEffCar H bud env U v (gApp H mot s)) :=
    gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := l) trivial hwl H.inBound_one
      hBl hNM (fun _ hx => hAppM hmot (hCarN ▸ hx)) hc (hCarN.symm ▸ hsCar)
  have hRes := gEffRel_of_defeq_of_mem H bud env U v hBl (hAppM hmot hsCar) hValMem hRapp
    hSynRes hFull
  simpa [hEm3, hEc3, VExpr.liftN] using hRes

/-! ## 4. Glued `struct1IotaDfK`, `struct1EtaDfK`, `struct1ProjRedDfK` `GDefEqOkAt` -/

private theorem gEval_struct1Proj0_sem {M : VName → List VLevel → H.Val} (hcl : env.Closed)
    (hvPos : ∀ i < U, 1 ≤ v i) (hE : GStruct1Env bud env tyNm ctorNm)
    (hMN : M vNameNat [] = gNatType H bud env U v)
    (hMT : M tyNm [] = gStruct1Type H bud env U v tagN tyNm)
    (hMR1 : M tyNm.mkRec [.succ .zero] = gStruct1RecVal H bud env U v tagN tyNm (.succ .zero))
    (hB2 : InBound 2) {ρ : List H.Val} {s : VExpr}
    (hs : H.mem (gEval H bud env U v M ρ s) (gNatCar H bud env U v)) :
    gEval H bud env U v M ρ (struct1Proj0 tyNm s) = gEval H bud env U v M ρ s := by
  have hCarN := gEffCar_gNatType H bud env U v hcl hE.hcN hE.hcS hE.hokN hE.hokS
  have hCarT := gEffCar_gStruct1Type H bud env U v tagN tyNm ctorNm hcl hE
  have hNM := (gNatType_mem_gSortCar H bud env U v hcl hE.hcN hE.hcS hE.hokN hE.hokS).2
  have hTM := (gStruct1Type_mem_gSortCar H bud env U v tagN tyNm ctorNm hcl hE).2
  have hS1M := (isGTypeAt_gSort H bud env U v hcl hvPos (l := .succ .zero) trivial hB2).2
  have hMotM : H.mem (gLam H bud env U v (gStruct1Type H bud env U v tagN tyNm) fun _ =>
      gNatType H bud env U v)
      (gEffCar H bud env U v (gPi H bud env U v (gStruct1Type H bud env U v tagN tyNm)
        fun _ => gSort H bud env U v (.succ .zero))) :=
    gLam_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := .succ (.succ .zero))
      trivial trivial H.inBound_one hB2 hTM (fun _ _ => hS1M) fun _ _ => by
        rw [gEffCar_gSort H bud env U v (l := .succ .zero) trivial H.inBound_one]; exact hNM
  have hIdM : H.mem (gLam H bud env U v (gNatType H bud env U v) fun x => x)
      (gEffCar H bud env U v (gPi H bud env U v (gNatType H bud env U v) fun x =>
        gApp H (gLam H bud env U v (gStruct1Type H bud env U v tagN tyNm) fun _ =>
          gNatType H bud env U v) x)) :=
    gLam_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := .succ .zero)
      trivial trivial H.inBound_one H.inBound_one hNM
      (fun x hx => by rw [gApp_gLam H bud env U v (hCarT.symm ▸ hCarN ▸ hx)]; exact hNM)
      (fun x hx => by rw [gApp_gLam H bud env U v (hCarT.symm ▸ hCarN ▸ hx)]; exact hx)
  simp only [struct1Proj0, gEval, hMN, hMT, hMR1, List.getD_cons_zero]
  unfold gStruct1RecVal
  rw [gApp_gLam H bud env U v hMotM, gApp_gLam H bud env U v hIdM,
    gApp_gLam H bud env U v (hCarT.symm ▸ hs), gApp_gLam H bud env U v (hCarN.symm ▸ hs)]

theorem gStruct1_iota_defeq_ok {M : VName → List VLevel → H.Val} (hcl : env.Closed)
    (hvPos : ∀ i < U, 1 ≤ v i) (hE : GStruct1Env bud env tyNm ctorNm)
    (hMN : M vNameNat [] = gNatType H bud env U v)
    (hMT : M tyNm [] = gStruct1Type H bud env U v tagN tyNm)
    (hMC : M ctorNm [] = gStruct1CtorVal H bud env U v)
    (hB2 : InBound 2) {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1))
    (hokIota : bud.okDefEq (struct1IotaDfK tyNm ctorNm) [l.eval v])
    (hMR : M tyNm.mkRec [l] = gStruct1RecVal H bud env U v tagN tyNm l) :
    GDefEqOkAt H bud env U v M (struct1IotaDfK tyNm ctorNm) [l] := by
  let P : VName → List VLevel → Prop :=
    fun c ls => (c = vNameNat ∨ c = tyNm ∨ c = ctorNm) ∧ ls = []
  have hBl := H.inBound_down (Nat.le_succ _) hBs
  have hBim0 : InBound ((VLevel.imax (.succ .zero) (.succ l)).eval v) :=
    inBound_imax H H.inBound_one hBs
  have hBim1 : InBound ((VLevel.imax (.succ .zero) l).eval v) :=
    inBound_imax H H.inBound_one hBl
  have hBim2 : InBound ((VLevel.imax (.imax (.succ .zero) l) (.imax (.succ .zero) l)).eval v) :=
    inBound_imax H hBim1 hBim1
  have hBtot := inBound_imax H hBim0 hBim2
  have hOk : ∀ {c ci ls'}, env.constants c = some ci → ls'.length = ci.uvars →
      (∀ l' ∈ ls', l'.WF U) → bud.okConst c (ls'.map (VLevel.eval v)) → P c ls' →
      GConstOkAt H bud env U v M c ci ls' := by
    rintro c ci ls' hc _ _ _ ⟨hc1 | hc2 | hc3, rfl⟩
    · rw [hc1, hE.hcN] at hc; injection hc with hci; subst hci; rw [hc1]
      exact gNat_const_ok H bud env U v hcl hvPos hE.hcN hE.hcS hE.hokN hE.hokS hMN hB2
    · rw [hc2, hE.hcT] at hc; injection hc with hci; subst hci; rw [hc2]
      exact gStruct1_const_ok H bud env U v tagN tyNm ctorNm hcl hvPos hE hMT hB2
    · rw [hc3, hE.hcC] at hc; injection hc with hci; subst hci; rw [hc3]
      exact gStruct1Ctor_const_ok H bud env U v tagN tyNm ctorNm hcl hvPos hE hMN hMT hMC hB2
  obtain ⟨hMotP, hMinP, _⟩ := gStruct1Rec_pure_teles H bud env U v tyNm ctorNm (M := M) (P := P)
    hE ⟨Or.inl rfl, rfl⟩ ⟨Or.inr (Or.inl rfl), rfl⟩ ⟨Or.inr (Or.inr rfl), rfl⟩ hwl hBs
  let tMot := VExpr.forallE (.const tyNm []) (.sort l)
  let tMin := VExpr.forallE (.const vNameNat [])
    (.app (.bvar 1) (.app (.const ctorNm []) (.bvar 0)))
  have hN : ∀ Γ, HasTypeBPure H bud env U v M P Γ (.const vNameNat []) (.sort (.succ .zero)) :=
    fun _ => .const hE.hcN rfl (fun _ h => nomatch h) hE.hokN ⟨Or.inl rfl, rfl⟩
  have hC : ∀ Γ, HasTypeBPure H bud env U v M P Γ (.const ctorNm [])
      (.forallE (.const vNameNat []) (.const tyNm [])) :=
    fun _ => .const hE.hcC rfl (fun _ h => nomatch h) hE.hokC ⟨Or.inr (Or.inr rfl), rfl⟩
  have hResTy : HasTypeBPure H bud env U v M P [.const vNameNat [], tMin, tMot]
      (.app (.bvar 2) (.app (.const ctorNm []) (.bvar 0))) (.sort l) := by
    have hMb : HasTypeBPure H bud env U v M P [.const vNameNat [], tMin, tMot] (.bvar 2) tMot := by
      simpa [tMot, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env)
        (U := U) (v := v) (M := M) (Pconst := P) (Γ := [.const vNameNat [], tMin, tMot])
        (.succ (.succ .zero))
    have hArg : HasTypeBPure H bud env U v M P [.const vNameNat [], tMin, tMot]
        (.app (.const ctorNm []) (.bvar 0)) (.const tyNm []) := by
      simpa [VExpr.inst] using HasTypeBPure.app (hC _) (.bvar .zero)
    simpa [VExpr.inst] using HasTypeBPure.app hMb hArg
  have hTy2 : HasTypeBPure H bud env U v M P [tMin, tMot]
      (.forallE (.const vNameNat []) (.app (.bvar 2) (.app (.const ctorNm []) (.bvar 0))))
      (.sort (.imax (.succ .zero) l)) :=
    .forallE (u := .succ .zero) (w := l) trivial hwl H.inBound_one hBl (hN _) hResTy
  have hTy1 : HasTypeBPure H bud env U v M P [tMot]
      (.forallE tMin (.forallE (.const vNameNat [])
        (.app (.bvar 2) (.app (.const ctorNm []) (.bvar 0)))))
      (.sort (.imax (.imax (.succ .zero) l) (.imax (.succ .zero) l))) :=
    .forallE (u := .imax (.succ .zero) l) (w := .imax (.succ .zero) l)
      ⟨trivial, hwl⟩ ⟨trivial, hwl⟩ hBim1 hBim1 hMinP hTy2
  have hTyEq : (struct1IotaDfK tyNm ctorNm).type.instL [l] =
      .forallE tMot (.forallE tMin (.forallE (.const vNameNat [])
        (.app (.bvar 2) (.app (.const ctorNm []) (.bvar 0))))) := by
    simp [struct1IotaDfK, tMot, tMin, VExpr.instL, VLevel.inst]
  have hLhsEq : (struct1IotaDfK tyNm ctorNm).lhs.instL [l] =
      .lam tMot (.lam tMin (.lam (.const vNameNat [])
        (.app (.app (.app (.const tyNm.mkRec [l]) (.bvar 2)) (.bvar 1))
          (.app (.const ctorNm []) (.bvar 0))))) := by
    simp [struct1IotaDfK, tMot, tMin, VExpr.instL, VLevel.inst]
  have hRhsEq : (struct1IotaDfK tyNm ctorNm).rhs.instL [l] =
      .lam tMot (.lam tMin (.lam (.const vNameNat []) (.app (.bvar 1) (.bvar 0)))) := by
    simp [struct1IotaDfK, tMot, tMin, VExpr.instL, VLevel.inst]
  let uTot : VLevel :=
    .imax (.imax (.succ .zero) (.succ l)) (.imax (.imax (.succ .zero) l) (.imax (.succ .zero) l))
  have hTyP : HasTypeBPure H bud env U v M P [] ((struct1IotaDfK tyNm ctorNm).type.instL [l])
      (.sort uTot) := by
    rw [hTyEq]
    exact .forallE (u := .imax (.succ .zero) (.succ l))
      (w := .imax (.imax (.succ .zero) l) (.imax (.succ .zero) l))
      ⟨trivial, hwl⟩ ⟨⟨trivial, hwl⟩, ⟨trivial, hwl⟩⟩ hBim0 hBim2 hMotP hTy1
  have hRhsBody : HasTypeBPure H bud env U v M P [.const vNameNat [], tMin, tMot]
      (.app (.bvar 1) (.bvar 0)) (.app (.bvar 2) (.app (.const ctorNm []) (.bvar 0))) := by
    have hc1 : HasTypeBPure H bud env U v M P [.const vNameNat [], tMin, tMot] (.bvar 1)
        (.forallE (.const vNameNat []) (.app (.bvar 3) (.app (.const ctorNm []) (.bvar 0)))) := by
      simpa [tMin, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env)
        (U := U) (v := v) (M := M) (Pconst := P) (Γ := [.const vNameNat [], tMin, tMot])
        (.succ .zero)
    simpa [VExpr.inst, VExpr.liftN] using HasTypeBPure.app hc1 (.bvar .zero)
  have hRhsP : HasTypeBPure H bud env U v M P [] ((struct1IotaDfK tyNm ctorNm).rhs.instL [l])
      ((struct1IotaDfK tyNm ctorNm).type.instL [l]) := by
    rw [hRhsEq, hTyEq]
    exact .lam (u := .imax (.succ .zero) (.succ l))
      (w := .imax (.imax (.succ .zero) l) (.imax (.succ .zero) l))
      ⟨trivial, hwl⟩ ⟨⟨trivial, hwl⟩, ⟨trivial, hwl⟩⟩ hBim0 hBim2 hMotP hTy1
      (.lam (u := .imax (.succ .zero) l) (w := .imax (.succ .zero) l)
        ⟨trivial, hwl⟩ ⟨trivial, hwl⟩ hBim1 hBim1 hMinP hTy2
        (.lam (u := .succ .zero) (w := l) trivial hwl H.inBound_one hBl (hN _) hResTy hRhsBody))
  have hCarN := gEffCar_gNatType H bud env U v hcl hE.hcN hE.hcS hE.hokN hE.hokS
  have hCarT := gEffCar_gStruct1Type H bud env U v tagN tyNm ctorNm hcl hE
  have hEvEq : gEval H bud env U v M [] ((struct1IotaDfK tyNm ctorNm).lhs.instL [l]) =
      gEval H bud env U v M [] ((struct1IotaDfK tyNm ctorNm).rhs.instL [l]) := by
    rw [hLhsEq, hRhsEq]
    simp only [gEval, tMot, tMin, hMN, hMT, hMC, hMR, List.getD_cons_zero, List.getD_cons_succ]
    refine gLam_congr H bud env U v fun mot hm => ?_
    refine gLam_congr H bud env U v fun c hc => ?_
    refine gLam_congr H bud env U v fun x hx => ?_
    have hxCar : H.mem x (gNatCar H bud env U v) := hCarN ▸ hx
    have hPiEq : gPi H bud env U v (gNatType H bud env U v)
        (fun y => gApp H mot (gApp H (gStruct1CtorVal H bud env U v) y)) =
        gPi H bud env U v (gNatType H bud env U v) (fun y => gApp H mot y) :=
      gPi_congr H bud env U v fun y hy => by
        rw [gApp_gStruct1CtorVal H bud env U v hcl hE.hcN hE.hcS hE.hokN hE.hokS (hCarN ▸ hy)]
    rw [gApp_gStruct1CtorVal H bud env U v hcl hE.hcN hE.hcS hE.hokN hE.hokS hxCar]
    unfold gStruct1RecVal
    rw [gApp_gLam H bud env U v hm, gApp_gLam H bud env U v (hPiEq ▸ hc),
      gApp_gLam H bud env U v (hCarT.symm ▸ hxCar)]
  exact gDefEq_ok_of_lam_rhs_pure H bud env U v hcl hvPos hOk hE.hdIota rfl
    (fun _ h => by simp at h; exact h ▸ hwl) (by simpa using hokIota) hLhsEq hRhsEq
    (uT := uTot) ⟨⟨trivial, hwl⟩, ⟨⟨trivial, hwl⟩, ⟨trivial, hwl⟩⟩⟩ hBtot hTyP hRhsP hEvEq

theorem gStruct1_eta_defeq_ok {M : VName → List VLevel → H.Val} (hcl : env.Closed)
    (hvPos : ∀ i < U, 1 ≤ v i) (hE : GStruct1Env bud env tyNm ctorNm)
    (hMN : M vNameNat [] = gNatType H bud env U v)
    (hMT : M tyNm [] = gStruct1Type H bud env U v tagN tyNm)
    (hMC : M ctorNm [] = gStruct1CtorVal H bud env U v)
    (hMR1 : M tyNm.mkRec [.succ .zero] = gStruct1RecVal H bud env U v tagN tyNm (.succ .zero))
    (hB2 : InBound 2) :
    GDefEqOkAt H bud env U v M (struct1EtaDfK tyNm ctorNm) [] := by
  let P : VName → List VLevel → Prop := fun c ls => c = tyNm ∧ ls = []
  have hOk : ∀ {c ci ls'}, env.constants c = some ci → ls'.length = ci.uvars →
      (∀ l' ∈ ls', l'.WF U) → bud.okConst c (ls'.map (VLevel.eval v)) → P c ls' →
      GConstOkAt H bud env U v M c ci ls' := by
    rintro c ci ls' hc _ _ _ ⟨hc1, rfl⟩
    rw [hc1, hE.hcT] at hc; injection hc with hci; subst hci; rw [hc1]
    exact gStruct1_const_ok H bud env U v tagN tyNm ctorNm hcl hvPos hE hMT hB2
  have hT : ∀ Γ, HasTypeBPure H bud env U v M P Γ (.const tyNm []) (.sort (.succ .zero)) :=
    fun _ => .const hE.hcT rfl (fun _ h => nomatch h) hE.hokT ⟨rfl, rfl⟩
  have hRhsEq : (struct1EtaDfK tyNm ctorNm).rhs.instL [] =
      .lam (.const tyNm []) (.app (.const ctorNm []) (struct1Proj0 tyNm (.bvar 0))) := by
    simp [struct1EtaDfK, VExpr.instL, struct1Proj0_instL]
  have hCarT := gEffCar_gStruct1Type H bud env U v tagN tyNm ctorNm hcl hE
  have hEvEq : gEval H bud env U v M [] ((struct1EtaDfK tyNm ctorNm).lhs.instL []) =
      gEval H bud env U v M [] ((struct1EtaDfK tyNm ctorNm).rhs.instL []) := by
    rw [hRhsEq]; simp only [struct1EtaDfK, VExpr.instL, List.map_nil, gEval, hMT, hMC]
    refine gLam_congr H bud env U v fun s hs => ?_
    have hsCar : H.mem s (gNatCar H bud env U v) := hCarT ▸ hs
    have hp := gEval_struct1Proj0_sem H bud env U v tagN tyNm ctorNm hcl hvPos hE hMN hMT hMR1 hB2
      (ρ := [s]) (s := .bvar 0) (by simpa [gEval] using hsCar)
    simp only [gEval, List.getD_cons_zero] at hp ⊢
    rw [hp, gApp_gStruct1CtorVal H bud env U v hcl hE.hcN hE.hcS hE.hokN hE.hokS hsCar]
  exact gDefEq_ok_of_lam_lhs_pure H bud env U v hcl hvPos hOk hE.hdEta rfl (fun _ h => nomatch h)
    hE.hokEta rfl hRhsEq (uT := .imax (.succ .zero) (.succ .zero)) ⟨trivial, trivial⟩
    (by simpa [VLevel.eval] using H.inBound_one)
    (.forallE (u := .succ .zero) (w := .succ .zero) trivial trivial H.inBound_one H.inBound_one
      (hT []) (hT _))
    (.lam (u := .succ .zero) (w := .succ .zero) trivial trivial H.inBound_one H.inBound_one
      (hT []) (hT _) (.bvar .zero)) hEvEq

theorem gStruct1_projRed_defeq_ok {M : VName → List VLevel → H.Val} (hcl : env.Closed)
    (hvPos : ∀ i < U, 1 ≤ v i) (hE : GStruct1Env bud env tyNm ctorNm)
    (hMN : M vNameNat [] = gNatType H bud env U v)
    (hMT : M tyNm [] = gStruct1Type H bud env U v tagN tyNm)
    (hMC : M ctorNm [] = gStruct1CtorVal H bud env U v)
    (hMR1 : M tyNm.mkRec [.succ .zero] = gStruct1RecVal H bud env U v tagN tyNm (.succ .zero))
    (hB2 : InBound 2) :
    GDefEqOkAt H bud env U v M (struct1ProjRedDfK tyNm ctorNm) [] := by
  let P : VName → List VLevel → Prop := fun c ls => c = vNameNat ∧ ls = []
  have hOk : ∀ {c ci ls'}, env.constants c = some ci → ls'.length = ci.uvars →
      (∀ l' ∈ ls', l'.WF U) → bud.okConst c (ls'.map (VLevel.eval v)) → P c ls' →
      GConstOkAt H bud env U v M c ci ls' := by
    rintro c ci ls' hc _ _ _ ⟨hc1, rfl⟩
    subst hc1; rw [hE.hcN] at hc; injection hc with hci; subst hci
    exact gNat_const_ok H bud env U v hcl hvPos hE.hcN hE.hcS hE.hokN hE.hokS hMN hB2
  have hN : ∀ Γ, HasTypeBPure H bud env U v M P Γ (.const vNameNat []) (.sort (.succ .zero)) :=
    fun _ => .const hE.hcN rfl (fun _ h => nomatch h) hE.hokN ⟨rfl, rfl⟩
  have hLhsEq : (struct1ProjRedDfK tyNm ctorNm).lhs.instL [] =
      .lam (.const vNameNat []) (struct1Proj0 tyNm (.app (.const ctorNm []) (.bvar 0))) := by
    simp [struct1ProjRedDfK, VExpr.instL, struct1Proj0_instL]
  have hCarN := gEffCar_gNatType H bud env U v hcl hE.hcN hE.hcS hE.hokN hE.hokS
  have hEvEq : gEval H bud env U v M [] ((struct1ProjRedDfK tyNm ctorNm).lhs.instL []) =
      gEval H bud env U v M [] ((struct1ProjRedDfK tyNm ctorNm).rhs.instL []) := by
    rw [hLhsEq]; simp only [struct1ProjRedDfK, VExpr.instL, List.map_nil, gEval, hMN]
    refine gLam_congr H bud env U v fun x hx => ?_
    have hxCar : H.mem x (gNatCar H bud env U v) := hCarN ▸ hx
    have hCApp : gEval H bud env U v M [x] (.app (.const ctorNm []) (.bvar 0)) = x := by
      simp only [gEval, hMC, List.getD_cons_zero]
      exact gApp_gStruct1CtorVal H bud env U v hcl hE.hcN hE.hcS hE.hokN hE.hokS hxCar
    have hp := gEval_struct1Proj0_sem H bud env U v tagN tyNm ctorNm hcl hvPos hE hMN hMT hMR1 hB2
      (ρ := [x]) (s := .app (.const ctorNm []) (.bvar 0)) (hCApp.symm ▸ hxCar)
    rw [hp, hCApp]; rfl
  exact gDefEq_ok_of_lam_rhs_pure H bud env U v hcl hvPos hOk hE.hdPR rfl (fun _ h => nomatch h)
    hE.hokPR hLhsEq rfl (uT := .imax (.succ .zero) (.succ .zero)) ⟨trivial, trivial⟩
    (by simpa [VLevel.eval] using H.inBound_one)
    (.forallE (u := .succ .zero) (w := .succ .zero) trivial trivial H.inBound_one H.inBound_one
      (hN []) (hN _))
    (.lam (u := .succ .zero) (w := .succ .zero) trivial trivial H.inBound_one H.inBound_one
      (hN []) (hN _) (.bvar .zero)) hEvEq

end Struct1SemSec

/-! ## 5. `UInt64 := Nat` (`gUInt64_const_ok`, `gUInt64_defeq_ok`) & Symbolic Literals -/

section UInt64LitSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

theorem gUInt64_const_ok {M : VName → List VLevel → H.Val} (hcl : env.Closed)
    (hvPos : ∀ i < U, 1 ≤ v i)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hdU : env.defeqs vUInt64DfW)
    (hokN : bud.okConst vNameNat []) (hokS : bud.okConst vNameNatSucc [])
    (hokDU : bud.okDefEq vUInt64DfW [])
    (hMN : M vNameNat [] = gNatType H bud env U v)
    (hMU : M vNameUInt64W [] = gNatType H bud env U v)
    (hB2 : InBound 2) :
    GConstOkAt H bud env U v M vNameUInt64W ⟨0, .sort (.succ .zero)⟩ [] := by
  let P : VName → List VLevel → Prop := fun c ls => c = vNameNat ∧ ls = []
  have hOk : ∀ {c ci ls'}, env.constants c = some ci → ls'.length = ci.uvars →
      (∀ l' ∈ ls', l'.WF U) → bud.okConst c (ls'.map (VLevel.eval v)) → P c ls' →
      GConstOkAt H bud env U v M c ci ls' := by
    rintro c ci ls' hc _ _ _ ⟨hc1, rfl⟩
    subst hc1; rw [hcN] at hc; injection hc with hci; subst hci
    exact gNat_const_ok H bud env U v hcl hvPos hcN hcS hokN hokS hMN hB2
  exact gDefn_const_ok_of_pure H bud env U v hcl hvPos hOk (uT := .succ (.succ .zero))
    trivial hB2 rfl rfl (.sort trivial hB2)
    (.const (ls := []) hcN rfl (fun _ h => nomatch h) hokN ⟨rfl, rfl⟩)
    (by simp [gEval, hMN, hMU]) hdU hokDU

theorem gUInt64_defeq_ok {M : VName → List VLevel → H.Val} (hcl : env.Closed)
    (hvPos : ∀ i < U, 1 ≤ v i)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hcU : env.constants vNameUInt64W = some ⟨0, .sort (.succ .zero)⟩)
    (hdU : env.defeqs vUInt64DfW)
    (hokN : bud.okConst vNameNat []) (hokS : bud.okConst vNameNatSucc [])
    (hokU : bud.okConst vNameUInt64W []) (hokDU : bud.okDefEq vUInt64DfW [])
    (hMN : M vNameNat [] = gNatType H bud env U v)
    (hMU : M vNameUInt64W [] = gNatType H bud env U v)
    (hB2 : InBound 2) :
    GDefEqOkAt H bud env U v M vUInt64DfW [] := by
  let P : VName → List VLevel → Prop := fun c ls => (c = vNameNat ∨ c = vNameUInt64W) ∧ ls = []
  have hOk : ∀ {c ci ls'}, env.constants c = some ci → ls'.length = ci.uvars →
      (∀ l' ∈ ls', l'.WF U) → bud.okConst c (ls'.map (VLevel.eval v)) → P c ls' →
      GConstOkAt H bud env U v M c ci ls' := by
    rintro c ci ls' hc _ _ _ ⟨hc1 | hc2, rfl⟩
    · subst hc1; rw [hcN] at hc; injection hc with hci; subst hci
      exact gNat_const_ok H bud env U v hcl hvPos hcN hcS hokN hokS hMN hB2
    · subst hc2; rw [hcU] at hc; injection hc with hci; subst hci
      exact gUInt64_const_ok H bud env U v hcl hvPos hcN hcS hdU hokN hokS hokDU hMN hMU hB2
  exact gDefEq_ok_of_pure H bud env U v hcl hvPos hOk (uT := .succ (.succ .zero)) trivial hB2
    (.sort trivial hB2)
    (.const hcU rfl (fun _ h => nomatch h) hokU ⟨Or.inr rfl, rfl⟩)
    (.const hcN rfl (fun _ h => nomatch h) hokN ⟨Or.inl rfl, rfl⟩)
    (by simp [vUInt64DfW, VExpr.instL, gEval, hMN, hMU])

theorem gEval_vSymExpr {M : VName → List VLevel → H.Val} (hcl : env.Closed)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokN : bud.okConst vNameNat []) (hokS : bud.okConst vNameNatSucc [])
    (hMZ : M vNameNatZero [] = gNatZero H)
    (hMS : M vNameNatSucc [] = gNatSuccVal H bud env U v)
    (hMSmk : M vNameStringMk [] = gStruct1CtorVal H bud env U v)
    (ρ : List H.Val) (symNat : Nat) :
    gEval H bud env U v M ρ (vSymExpr symNat) = gNatElem H symNat H.empty := by
  simp only [vSymExpr, gEval, hMSmk,
    gEval_trNatLit H bud env U v hcl hcN hcS hokN hokS hMZ hMS ρ symNat]
  exact gApp_gStruct1CtorVal H bud env U v hcl hcN hcS hokN hokS
    ((mem_gNatCar_iff H bud env U v).mpr
      ⟨symNat, H.empty, (mem_gNatBaseCar_iff H bud env U v).mpr (Or.inl rfl), rfl⟩)

theorem gEval_vBAExpr {M : VName → List VLevel → H.Val} (hcl : env.Closed)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokN : bud.okConst vNameNat []) (hokS : bud.okConst vNameNatSucc [])
    (hMZ : M vNameNatZero [] = gNatZero H)
    (hMS : M vNameNatSucc [] = gNatSuccVal H bud env U v)
    (hMBmk : M vNameByteArrayMk [] = gStruct1CtorVal H bud env U v)
    (ρ : List H.Val) (n : Nat) :
    gEval H bud env U v M ρ (vBAExpr n) = gNatElem H n H.empty := by
  simp only [vBAExpr, gEval, hMBmk,
    gEval_trNatLit H bud env U v hcl hcN hcS hokN hokS hMZ hMS ρ n]
  exact gApp_gStruct1CtorVal H bud env U v hcl hcN hcS hokN hokS
    ((mem_gNatCar_iff H bud env U v).mpr
      ⟨n, H.empty, (mem_gNatBaseCar_iff H bud env U v).mpr (Or.inl rfl), rfl⟩)

end UInt64LitSec

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 gDefEq_ok_of_lam_lhs_pure
#assert_std3 gDefEq_ok_of_lam_rhs_pure
#assert_std3 GStruct1Env
#assert_std3 struct1Proj0_liftN
#assert_std3 struct1Proj0_inst
#assert_std3 struct1Proj0_instL
#assert_std3 struct1_proj0_congr
#assert_std3 struct1_eta_apply
#assert_std3 struct1_projRed_apply
#assert_std3 struct1_iota_apply
#assert_std3 gStruct1Syn
#assert_std3 gStruct1ElemSynP
#assert_std3 gStruct1Rel
#assert_std3 gStruct1ProjPhi
#assert_std3 gStruct1Refl
#assert_std3 gStruct1Type
#assert_std3 gStruct1Type_ne_gSort
#assert_std3 gStruct1Type_ne_gPi
#assert_std3 gStruct1Type_ne_gPropType
#assert_std3 gStruct1Type_ne_gNatType
#assert_std3 gStruct1Type_tag_inj
#assert_std3 gStruct1Syn_isTySyn
#assert_std3 gStruct1Syn_self
#assert_std3 gStruct1Type_mem_gSortCar
#assert_std3 gEffCar_gStruct1Type
#assert_std3 gEffRel_gStruct1Type_iff
#assert_std3 gStruct1_const_ok
#assert_std3 gStruct1CtorVal
#assert_std3 gApp_gStruct1CtorVal
#assert_std3 gStruct1Ctor_const_ok
#assert_std3 gStruct1RecVal
#assert_std3 gStruct1RecVal_congr
#assert_std3 gStruct1Rec_const_ok
#assert_std3 gStruct1_iota_defeq_ok
#assert_std3 gStruct1_eta_defeq_ok
#assert_std3 gStruct1_projRed_defeq_ok
#assert_std3 gUInt64_const_ok
#assert_std3 gUInt64_defeq_ok
#assert_std3 gEval_vSymExpr
#assert_std3 gEval_vBAExpr

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelStruct
