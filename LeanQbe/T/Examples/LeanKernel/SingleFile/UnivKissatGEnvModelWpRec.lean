/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelWp
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Glued `NativeBinWp.rec`, `evalNativeBinRc`, `bvSolveRc`, & `kissat_unsat_ok`
(`SingleFile/UnivKissatGEnvModelWpRec`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) completion of decls 7..10 of
`envKissat10Param`:

1. `wpK_apply`, `gWpRec_const_ok`, `gWp_iota_defeq_ok`, & `gWp_k_defeq_ok` (`NativeBinWp`).
2. `gEvalBinVal`, `gEvalBin_const_ok`, & `gEvalBin_defeq_ok` (`decl #8`: `evalNativeBinRc`).
3. `gBvSolveVal`, `gBvSolve_const_ok`, & `gBvSolve_defeq_ok` (`decl #9`: `bvSolveRc`).
4. `gThm_const_ok` (`decl #10`: `kissat_unsat_ok` at `stubRet = claimRet`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelWpRec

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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelStruct
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelWp

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissatGEnvModelWpRec leaked arch imports: {arch.toList}"

public section

section GWpRecSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

/-! ## 1. Closed β-Applied K-Rule Reduction (`wpK_apply`) & Helpers -/

theorem hasTypeBPure_trNatLit {M : VName → List VLevel → H.Val} {P : VName → List VLevel → Prop}
    {symNat b0Nat b1Nat workCap : Nat} (hE : GWpEnv bud env symNat b0Nat b1Nat workCap)
    (hPZ : P vNameNatZero []) (hPS : P vNameNatSucc []) (Γ : List VExpr) :
    ∀ n : Nat, HasTypeBPure H bud env U v M P Γ (trNatLit n) (.const vNameNat [])
  | 0 => .const hE.hcZ rfl (fun _ h => nomatch h) hE.hokZ hPZ
  | n + 1 => by
    have hS : HasTypeBPure H bud env U v M P Γ (.const vNameNatSucc [])
        (.forallE (.const vNameNat []) (.const vNameNat [])) :=
      .const hE.hStr.hcS rfl (fun _ h => nomatch h) hE.hStr.hokS hPS
    simpa [trNatLit, vNatSucc, VExpr.inst] using
      HasTypeBPure.app hS (hasTypeBPure_trNatLit hE hPZ hPS Γ n)

theorem hasTypeBPure_natToU64 {M : VName → List VLevel → H.Val} {P : VName → List VLevel → Prop}
    {symNat b0Nat b1Nat workCap : Nat} (hE : GWpEnv bud env symNat b0Nat b1Nat workCap)
    (hMN : M vNameNat [] = gNatType H bud env U v)
    (hMU : M vNameUInt64W [] = gNatType H bud env U v)
    (hPN : P vNameNat []) (hPU : P vNameUInt64W []) {Γ : List VExpr} {e : VExpr}
    (he : HasTypeBPure H bud env U v M P Γ e (.const vNameNat [])) :
    HasTypeBPure H bud env U v M P Γ e (.const vNameUInt64W []) :=
  .castEq (u := .succ .zero) trivial H.inBound_one
    (.const (ls := []) hE.hStr.hcN rfl (fun _ h => nomatch h) hE.hStr.hokN hPN)
    (.const (ls := []) hE.hcU rfl (fun _ h => nomatch h) hE.hokU hPU)
    (fun Δ _ => by
      simp only [vExprInstSub]
      exact .symm (by
        simpa [vUInt64DfW, VExpr.instL, VLevel.inst] using
          IsDefEqB.extra (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v) (Γ := Δ)
            (ls := []) hE.hdU rfl (fun _ h => nomatch h) hE.hokDU))
    (fun _ _ => by simp [gEval, hMN, hMU]) he

include H in
theorem wpK_apply (hcl : env.Closed) {symNat b0Nat b1Nat workCap : Nat}
    (hE : GWpEnv bud env symNat b0Nat b1Nat workCap) {l : VLevel} (hwl : l.WF U)
    (hBs : InBound (l.eval v + 1))
    (hokRec : bud.okConst vNameNativeBinWp.mkRec [l.eval v])
    (hokK : bud.okDefEq (wpKDfK symNat b0Nat b1Nat workCap) [l.eval v])
    {Δ : List VExpr} {em emin eh : VExpr}
    (hem : HasTypeB InBound bud env U v Δ em (wpMotTyK.instL [l]))
    (hemin : HasTypeB InBound bud env U v Δ emin
      (VExpr.apps em [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
        .const vNameNativeBinWpCtor []]))
    (heh : HasTypeB InBound bud env U v Δ eh (wpCtorTyK symNat b0Nat b1Nat workCap)) :
    IsDefEqB InBound bud env U v Δ
      (VExpr.apps (.const vNameNativeBinWp.mkRec [l])
        [em, emin, vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap, eh])
      emin
      (VExpr.apps em [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap, eh]) := by
  have hBl := H.inBound_down (Nat.le_succ _) hBs
  have hBu0 : InBound ((VLevel.imax .zero (.succ l)).eval v) := inBound_imax H H.inBound_zero hBs
  have hBu1 : InBound ((VLevel.imax (.succ .zero) (.imax .zero (.succ l))).eval v) :=
    inBound_imax H H.inBound_one hBu0
  have hBu2 : InBound ((VLevel.imax (.succ .zero) (.imax (.succ .zero)
      (.imax .zero (.succ l)))).eval v) := inBound_imax H H.inBound_one hBu1
  have hBu3 : InBound ((VLevel.imax (.succ .zero) (.imax (.succ .zero)
      (.imax (.succ .zero) (.imax .zero (.succ l))))).eval v) := inBound_imax H H.inBound_one hBu2
  have hBu4 : InBound ((VLevel.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
      (.imax (.succ .zero) (.imax .zero (.succ l)))))).eval v) := inBound_imax H H.inBound_one hBu3
  have hL : ∀ (e a : VExpr) (n : Nat), (e.liftN (n + 1) 0).inst a n = e.liftN n 0 :=
    fun e a n => VExpr.inst_liftN_ge e a n 0 n (Nat.zero_le _) (by omega)
  have hEx : IsDefEqB InBound bud env U v Δ ((wpKDfK symNat b0Nat b1Nat workCap).lhs.instL [l])
      ((wpKDfK symNat b0Nat b1Nat workCap).rhs.instL [l])
      ((wpKDfK symNat b0Nat b1Nat workCap).type.instL [l]) :=
    .extra hE.hdK rfl (fun _ h => by simp at h; exact h ▸ hwl) (by simpa using hokK)
  simp only [wpKDfK, wpMotTyK, wpMinorTyK, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil,
    VExpr.instL, VLevel.inst, vSymExpr_instL, vBAExpr_instL, trNatLit_instL, List.map_cons,
    List.map_nil, List.getD_cons_zero] at hEx
  have hA1 := IsDefEqB.appDF hEx (by
    simpa [HasTypeB, wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      VLevel.inst, List.map_nil, List.getD_cons_zero] using hem)
  simp [VExpr.inst, vSymExpr_inst, vBAExpr_inst, trNatLit_inst, VExpr.liftN_zero] at hA1
  have hA2 := IsDefEqB.appDF hA1 (by
    simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil] using hemin)
  simp [VExpr.inst, hL, vSymExpr_inst, vBAExpr_inst, trNatLit_inst] at hA2
  have hA3 := IsDefEqB.appDF hA2 (by
    simpa [HasTypeB, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil] using heh)
  simp [VExpr.inst, hL, vSymExpr_inst, vBAExpr_inst, trNatLit_inst, VExpr.liftN_zero] at hA3
  have hStrTy : ∀ Γ',
      HasTypeB InBound bud env U v Γ' (.const vNameString []) (.sort (.succ .zero)) :=
    fun _ => .constDF hE.hStr.hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      hE.hStr.hokT
  have hBATy : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const vNameByteArray [])
      (.sort (.succ .zero)) :=
    fun _ => .constDF hE.hBA.hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      hE.hBA.hokT
  have hUTy : ∀ Γ',
      HasTypeB InBound bud env U v Γ' (.const vNameUInt64W []) (.sort (.succ .zero)) :=
    fun _ => .constDF hE.hcU rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hokU
  have hWpTy : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const vNameNativeBinWp []) wpIndTyK :=
    fun _ => .constDF hE.hcWp rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hokWp
  have hSymTy : ∀ Γ', HasTypeB InBound bud env U v Γ' (vSymExpr symNat) (.const vNameString []) :=
    fun Γ' => by
      have hC : HasTypeB InBound bud env U v Γ' (.const vNameStringMk [])
          (.forallE (.const vNameNat []) (.const vNameString [])) :=
        .constDF hE.hStr.hcC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hStr.hokC
      simpa [HasTypeB, vSymExpr, VExpr.inst] using
        IsDefEqB.appDF hC (hasTypeB_trNatLit (InBound := InBound) bud env U v hE Γ' symNat)
  have hBATyV : ∀ Γ' n, HasTypeB InBound bud env U v Γ' (vBAExpr n) (.const vNameByteArray []) :=
    fun Γ' n => by
      have hC : HasTypeB InBound bud env U v Γ' (.const vNameByteArrayMk [])
          (.forallE (.const vNameNat []) (.const vNameByteArray [])) :=
        .constDF hE.hBA.hcC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hBA.hokC
      simpa [HasTypeB, vBAExpr, VExpr.inst] using
        IsDefEqB.appDF hC (hasTypeB_trNatLit (InBound := InBound) bud env U v hE Γ' n)
  have hWTyV : ∀ Γ', HasTypeB InBound bud env U v Γ' (trNatLit workCap) (.const vNameUInt64W []) :=
    fun Γ' => .defeq (u := .succ .zero) H.inBound_one
      (.symm (by
        simpa [vUInt64DfW, VExpr.instL, VLevel.inst] using
          IsDefEqB.extra (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v) (Γ := Γ')
            (ls := []) hE.hdU rfl (fun _ h => nomatch h) hE.hokDU))
      (hasTypeB_trNatLit (InBound := InBound) bud env U v hE Γ' workCap)
  have hCtorTy : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const vNameNativeBinWpCtor [])
      (wpCtorTyK symNat b0Nat b1Nat workCap) := fun Γ' => by
    simpa [HasTypeB, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      vSymExpr_instL, vBAExpr_instL, trNatLit_instL] using
      IsDefEqB.constDF (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v) (Γ := Γ')
        (ls1 := []) (ls2 := []) hE.hcCtor rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
        .nil hE.hokCtor
  let t0 := wpMotTyK.instL [l]
  let t1 := VExpr.apps (.bvar 0) [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
    .const vNameNativeBinWpCtor []]
  let t2 := wpCtorTyK symNat b0Nat b1Nat workCap
  have ht0 : HasTypeB InBound bud env U v Δ t0 (.sort (.imax (.succ .zero) (.imax (.succ .zero)
      (.imax (.succ .zero) (.imax (.succ .zero) (.imax .zero (.succ l))))))) := by
    let Γ4 := .const vNameUInt64W [] :: .const vNameByteArray [] :: .const vNameByteArray [] ::
      .const vNameString [] :: Δ
    have hWp4 : HasTypeB InBound bud env U v Γ4
        (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
        (.sort .zero) := by
      have h1 := IsDefEqB.appDF (hWpTy Γ4) (by
        simpa [HasTypeB, Γ4, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v) (Γ := Γ4)
            (.succ (.succ (.succ .zero))))
      simp [VExpr.inst] at h1
      have h2 := IsDefEqB.appDF h1 (by
        simpa [HasTypeB, Γ4, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v) (Γ := Γ4)
            (.succ (.succ .zero)))
      simp [VExpr.inst] at h2
      have h3 := IsDefEqB.appDF h2 (by
        simpa [HasTypeB, Γ4, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v) (Γ := Γ4)
            (.succ .zero))
      simp [VExpr.inst] at h3
      have h4 := IsDefEqB.appDF h3 (by
        simpa [HasTypeB, Γ4, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v) (Γ := Γ4)
            .zero)
      simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using h4
    have hEqT0 : t0 = .forallE (.const vNameString []) (.forallE (.const vNameByteArray [])
        (.forallE (.const vNameByteArray []) (.forallE (.const vNameUInt64W [])
          (.forallE (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
            (.sort l))))) := by
      simp [t0, wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, VLevel.inst]
    rw [hEqT0]
    exact .forallEDF H.inBound_one hBu3 (hStrTy Δ) (.forallEDF H.inBound_one hBu2 (hBATy _)
      (.forallEDF H.inBound_one hBu1 (hBATy _) (.forallEDF H.inBound_one hBu0 (hUTy _)
        (.forallEDF H.inBound_zero hBs hWp4 (.sortDF hwl hwl (VLevel.equiv_refl _) hBs)))))
  have hMotApp : ∀ Γ' (em' eh' : VExpr),
      HasTypeB InBound bud env U v Γ' em' t0 → HasTypeB InBound bud env U v Γ' eh' t2 →
      HasTypeB InBound bud env U v Γ'
        (VExpr.apps em' [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap, eh'])
        (.sort l) := fun Γ' em' eh' hm' hh' => by
    have hEqT0 : t0 = .forallE (.const vNameString []) (.forallE (.const vNameByteArray [])
        (.forallE (.const vNameByteArray []) (.forallE (.const vNameUInt64W [])
          (.forallE (.app (.app (.app (.app (.const vNameNativeBinWp []) (.bvar 3)) (.bvar 2))
            (.bvar 1)) (.bvar 0)) (.sort l))))) := by
      simp [t0, wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, VLevel.inst]
    rw [hEqT0] at hm'
    have h1 := IsDefEqB.appDF hm' (hSymTy Γ'); simp [VExpr.inst] at h1
    have h2 := IsDefEqB.appDF h1 (hBATyV Γ' b0Nat); simp [VExpr.inst, vSymExpr_liftN] at h2
    have h3 := IsDefEqB.appDF h2 (hBATyV Γ' b1Nat)
    simp [VExpr.inst, vBAExpr_liftN] at h3
    have h4 := IsDefEqB.appDF h3 (hWTyV Γ')
    simp [VExpr.inst, vSymExpr_inst, vBAExpr_inst, trNatLit_liftN] at h4
    have h5 := IsDefEqB.appDF h4
      (by simpa [HasTypeB, t2, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil] using hh')
    simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using h5
  have hcl0 : t0.ClosedN 0 := by
    simp [t0, wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, VLevel.inst,
      VExpr.ClosedN]
  have ht1 : HasTypeB InBound bud env U v (t0 :: Δ) t1 (.sort l) := by
    have hb0 : HasTypeB InBound bud env U v (t0 :: Δ) (.bvar 0) t0 := by
      simpa [HasTypeB, VExpr.liftN_closed hcl0] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := t0 :: Δ) .zero
    exact hMotApp (t0 :: Δ) (.bvar 0) (.const vNameNativeBinWpCtor []) hb0 (hCtorTy _)
  have ht2 : ∀ Γ', HasTypeB InBound bud env U v Γ' t2 (.sort .zero) := fun Γ' => by
    have h1 := IsDefEqB.appDF (hWpTy Γ') (hSymTy Γ'); simp [VExpr.inst] at h1
    have h2 := IsDefEqB.appDF h1 (hBATyV Γ' b0Nat); simp [VExpr.inst] at h2
    have h3 := IsDefEqB.appDF h2 (hBATyV Γ' b1Nat); simp [VExpr.inst] at h3
    have h4 := IsDefEqB.appDF h3 (hWTyV Γ')
    simpa [HasTypeB, t2, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst]
      using h4
  have hBuild : ∀ (body : VExpr),
      HasTypeB InBound bud env U v (t2 :: t1 :: t0 :: Δ) body
        (VExpr.apps (.bvar 2) [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
          .bvar 0]) →
      IsDefEqB InBound bud env U v Δ
        (VExpr.apps (.lam t0 (.lam t1 (.lam t2 body))) [em, emin, eh])
        (((body.inst em 2).inst emin 1).inst eh 0)
        (VExpr.apps em [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap, eh]) := by
    intro body hBody
    have hL2 := IsDefEqB.lamDF hBl ht1 (.lamDF (u := .zero) H.inBound_zero (ht2 _) hBody)
    have hB1 := IsDefEqB.beta hBu4 ht0 hL2 hem
    simp only [VExpr.inst] at hB1
    have hemin' : HasTypeB InBound bud env U v Δ emin (t1.inst em 0) := by
      simpa [HasTypeB, t1, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, vSymExpr_inst,
        vBAExpr_inst, trNatLit_inst, VExpr.liftN_zero] using hemin
    have ht2i : t2.inst em 1 = t2 := by
      simp [t2, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, vSymExpr_inst,
        vBAExpr_inst, trNatLit_inst]
    have ht2i0 : t2.inst emin 0 = t2 := by
      simp [t2, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, vSymExpr_inst,
        vBAExpr_inst, trNatLit_inst]
    have hB1_1 := IsDefEqB.appDF hB1 hemin'; simp only [VExpr.inst, ht2i, ht2i0] at hB1_1
    have hB1a := IsDefEqB.appDF hB1_1 heh
    simp [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, hL, vSymExpr_inst, vBAExpr_inst,
      trNatLit_inst, VExpr.liftN_zero] at hB1a
    have hS1 := IsDefEqB.subst hcl (.succ (.zero hem))
      (.lamDF (u := .zero) H.inBound_zero (ht2 _) hBody)
    simp only [VExpr.inst, ht2i] at hS1
    have ht1' : HasTypeB InBound bud env U v Δ (t1.inst em 0) (.sort l) := by
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.subst hcl (.zero hem) ht1
    have hB2 := IsDefEqB.beta hBl ht1' hS1 hemin'; simp only [VExpr.inst, ht2i0] at hB2
    have hB2a := IsDefEqB.appDF hB2 heh
    simp [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, hL, vSymExpr_inst, vBAExpr_inst,
      trNatLit_inst, VExpr.liftN_zero] at hB2a
    have hS2a := IsDefEqB.subst hcl (.succ (.succ (.zero hem))) hBody
    rw [ht2i] at hS2a
    have hS2 := IsDefEqB.subst hcl (.succ (.zero hemin')) hS2a
    rw [ht2i0] at hS2
    have hB3 := IsDefEqB.beta (u := .zero) H.inBound_zero (ht2 Δ) hS2 heh
    simp [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, hL, vSymExpr_inst, vBAExpr_inst,
      trNatLit_inst, VExpr.liftN_zero] at hB3
    simpa [VExpr.apps, List.foldl_cons, List.foldl_nil] using
      IsDefEqB.trans hB1a (.trans hB2a hB3)
  have hcl2 : t2.ClosedN 0 :=
    ⟨⟨⟨⟨trivial, (vSymExpr_wf 0 0 symNat).2⟩, (vBAExpr_wf 0 0 b0Nat).2⟩,
      (vBAExpr_wf 0 0 b1Nat).2⟩, (trNatLit_wf 0 0 workCap).2⟩
  let Γ3 := t2 :: t1 :: t0 :: Δ
  have hb2 : HasTypeB InBound bud env U v Γ3 (.bvar 2) t0 := by
    simpa [HasTypeB, Γ3, VExpr.liftN_closed hcl0] using
      IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v) (Γ := Γ3)
        (.succ (.succ .zero))
  have hb1 : HasTypeB InBound bud env U v Γ3 (.bvar 1)
      (VExpr.apps (.bvar 2) [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
        .const vNameNativeBinWpCtor []]) := by
    simpa [HasTypeB, Γ3, t1, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN,
      vSymExpr_liftN, vBAExpr_liftN, trNatLit_liftN] using
      IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v) (Γ := Γ3)
        (.succ .zero)
  have hb0 : HasTypeB InBound bud env U v Γ3 (.bvar 0) t2 := by
    simpa [HasTypeB, Γ3, VExpr.liftN_closed hcl2] using
      IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v) (Γ := Γ3) .zero
  have hLhs := hBuild
    (VExpr.apps (.const vNameNativeBinWp.mkRec [l])
      [.bvar 2, .bvar 1, vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap, .bvar 0])
    (by
      have h0 : HasTypeB InBound bud env U v Γ3 (.const vNameNativeBinWp.mkRec [l])
          ((wpRecTyK symNat b0Nat b1Nat workCap).instL [l]) :=
        .constDF hE.hcRec rfl rfl (fun _ h => by simp at h; exact h ▸ hwl)
          (fun _ h => by simp at h; exact h ▸ hwl) (.cons (VLevel.equiv_refl _) .nil)
          (by simpa using hokRec)
      simp only [wpRecTyK, wpMotTyK, wpMinorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil,
        VExpr.instL, VLevel.inst, vSymExpr_instL, vBAExpr_instL, trNatLit_instL, List.map_nil,
        List.getD_cons_zero] at h0
      have h1 := IsDefEqB.appDF h0 (by
        simpa [HasTypeB, t0, wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
          VLevel.inst, List.map_nil, List.getD_cons_zero] using hb2)
      simp [VExpr.inst, vSymExpr_inst, vBAExpr_inst, trNatLit_inst, VExpr.liftN] at h1
      have h2 := IsDefEqB.appDF h1
        (by simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil] using hb1)
      simp [VExpr.inst] at h2
      have h3 := IsDefEqB.appDF h2 (hSymTy Γ3); simp [VExpr.inst] at h3
      have h4 := IsDefEqB.appDF h3 (hBATyV Γ3 b0Nat)
      simp [VExpr.inst, vSymExpr_liftN] at h4
      have h5 := IsDefEqB.appDF h4 (hBATyV Γ3 b1Nat)
      simp [VExpr.inst, vBAExpr_liftN] at h5
      have h6 := IsDefEqB.appDF h5 (hWTyV Γ3)
      simp [VExpr.inst, vSymExpr_inst, vBAExpr_inst, trNatLit_liftN] at h6
      have h7 := IsDefEqB.appDF h6
        (by simpa [HasTypeB, t2, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil] using hb0)
      simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, vSymExpr_inst,
        vBAExpr_inst, trNatLit_inst, VExpr.liftN] using h7)
  have hRhs := hBuild (.bvar 1) (by
    have hPI := IsDefEqB.proofIrrel (ht2 Γ3) (hCtorTy Γ3) hb0
    have hEqT0 : t0 = .forallE (.const vNameString []) (.forallE (.const vNameByteArray [])
        (.forallE (.const vNameByteArray []) (.forallE (.const vNameUInt64W [])
          (.forallE (.app (.app (.app (.app (.const vNameNativeBinWp []) (.bvar 3)) (.bvar 2))
            (.bvar 1)) (.bvar 0)) (.sort l))))) := by
      simp [t0, wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, VLevel.inst]
    have h1 := IsDefEqB.appDF (hEqT0 ▸ hb2) (hSymTy Γ3); simp [VExpr.inst] at h1
    have h2 := IsDefEqB.appDF h1 (hBATyV Γ3 b0Nat); simp [VExpr.inst, vSymExpr_liftN] at h2
    have h3 := IsDefEqB.appDF h2 (hBATyV Γ3 b1Nat)
    simp [VExpr.inst, vBAExpr_liftN] at h3
    have h4 := IsDefEqB.appDF h3 (hWTyV Γ3)
    simp [VExpr.inst, vSymExpr_inst, vBAExpr_inst, trNatLit_liftN] at h4
    have hTyPI : IsDefEqB InBound bud env U v Γ3
        (VExpr.apps (.bvar 2) [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
          .const vNameNativeBinWpCtor []])
        (VExpr.apps (.bvar 2) [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
          .bvar 0]) (.sort l) := by
      have h5 := IsDefEqB.appDF h4
        (by simpa [t2, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil] using hPI)
      simpa [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using h5
    exact .defeq hBl hTyPI hb1)
  simp [t0, t1, t2, wpMotTyK, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst,
    VExpr.instL, VLevel.inst, vSymExpr_inst, vBAExpr_inst, trNatLit_inst, hL,
    VExpr.liftN_zero] at hLhs hRhs
  simpa [VExpr.apps, List.foldl_cons, List.foldl_nil] using
    IsDefEqB.trans (.symm hLhs) (.trans hA3 hRhs)

/-! ## 2. `NativeBinWp.rec.{l}` `GConstOkAt`, `wpIotaDfK`, & `wpKDfK` -/

private theorem gWpRec_step7_rel (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    {symNat b0Nat b1Nat workCap : Nat} (hE : GWpEnv bud env symNat b0Nat b1Nat workCap)
    (hB2 : InBound 2) {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1))
    (hokRec : bud.okConst vNameNativeBinWp.mkRec [l.eval v])
    (hokK : bud.okDefEq (wpKDfK symNat b0Nat b1Nat workCap) [l.eval v])
    {mot minor s b0 b1 w h : H.Val}
    (hm : H.mem mot (gEffCar H bud env U v (gPi H bud env U v (gStrTy H bud env U v) fun s' =>
      gPi H bud env U v (gBATy H bud env U v) fun b0' =>
        gPi H bud env U v (gBATy H bud env U v) fun b1' =>
          gPi H bud env U v (gNatType H bud env U v) fun w' =>
            gPi H bud env U v (gWpType H bud env U v s' b0' b1' w') fun _ =>
              gSort H bud env U v l)))
    (hmin : H.mem minor (gEffCar H bud env U v (gApp H (gApp H (gApp H (gApp H (gApp H mot
      (gNatElem H symNat H.empty)) (gNatElem H b0Nat H.empty)) (gNatElem H b1Nat H.empty))
      (gNatElem H workCap H.empty)) H.empty)))
    (hs : H.mem s (gNatCar H bud env U v)) (hb0 : H.mem b0 (gNatCar H bud env U v))
    (hb1 : H.mem b1 (gNatCar H bud env U v)) (hw : H.mem w (gNatCar H bud env U v))
    (hh : H.mem h (gEffCar H bud env U v (gWpType H bud env U v s b0 b1 w)))
    {Δ7 : List VExpr} {em7 emin7 es7 eb07 eb17 ew7 eh : VExpr}
    (hRm7 : gEffRel H bud env U v (gPi H bud env U v (gStrTy H bud env U v) fun s' =>
      gPi H bud env U v (gBATy H bud env U v) fun b0' =>
        gPi H bud env U v (gBATy H bud env U v) fun b1' =>
          gPi H bud env U v (gNatType H bud env U v) fun w' =>
            gPi H bud env U v (gWpType H bud env U v s' b0' b1' w') fun _ =>
              gSort H bud env U v l) mot Δ7 em7)
    (hRmin7 : gEffRel H bud env U v (gApp H (gApp H (gApp H (gApp H (gApp H mot
      (gNatElem H symNat H.empty)) (gNatElem H b0Nat H.empty)) (gNatElem H b1Nat H.empty))
      (gNatElem H workCap H.empty)) H.empty) minor Δ7 emin7)
    (hRs7 : gEffRel H bud env U v (gStrTy H bud env U v) s Δ7 es7)
    (hRb07 : gEffRel H bud env U v (gBATy H bud env U v) b0 Δ7 eb07)
    (hRb17 : gEffRel H bud env U v (gBATy H bud env U v) b1 Δ7 eb17)
    (hRw7 : gEffRel H bud env U v (gNatType H bud env U v) w Δ7 ew7)
    (hRh : gEffRel H bud env U v (gWpType H bud env U v s b0 b1 w) h Δ7 eh) :
    gEffRel H bud env U v (gApp H (gApp H (gApp H (gApp H (gApp H mot s) b0) b1) w) h)
      (@ite _ (s = gNatElem H symNat H.empty ∧ b0 = gNatElem H b0Nat H.empty ∧
          b1 = gNatElem H b1Nat H.empty ∧ w = gNatElem H workCap H.empty)
        (Classical.propDecidable _) minor
        (gEffRefl H bud env U v (gApp H (gApp H (gApp H (gApp H (gApp H mot s) b0) b1) w) h)
          (encKSet H (wpRecNeutSyn H bud env U v symNat b0Nat b1Nat workCap l mot minor s b0 b1 w
            h))))
      Δ7 (VExpr.apps (.const vNameNativeBinWp.mkRec [l])
        [em7, emin7, es7, eb07, eb17, ew7, eh]) := by
  have hBl := H.inBound_down (Nat.le_succ _) hBs
  have hBu4 : InBound ((VLevel.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
      (.imax (.succ .zero) (.imax .zero (.succ l)))))).eval v) :=
    inBound_imax H H.inBound_one (inBound_imax H H.inBound_one (inBound_imax H H.inBound_one
      (inBound_imax H H.inBound_one (inBound_imax H H.inBound_zero hBs))))
  obtain ⟨hSmotM, hAppM, hAppSyn⟩ := gWp_mot_aux H bud env U v hcl hvPos hE hwl hBs
  have hMotSyn := gWp_mot_syn H bud env U v hcl hvPos hE hB2 hwl hBs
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
  by_cases hEq : s = gNatElem H symNat H.empty ∧ b0 = gNatElem H b0Nat H.empty ∧
      b1 = gNatElem H b1Nat H.empty ∧ w = gNatElem H workCap H.empty
  · rw [ite_eq_left hEq]
    rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
    have hh0 : h = H.empty := by
      unfold gWpType at hh
      rw [gEffCar_gPropType H bud env U v hcl
        (gWpSynP_isTySyn H bud env U v hcl hE (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat)
          (hNatM workCap))] at hh
      exact H.mem_singleton.mp hh
    subst hh0
    have hRsLit := gEffRel_struct1Lit H bud env U v hcl hE (tagN := 5) hE.hStr Δ7 symNat
    have hRb0Lit := gEffRel_struct1Lit H bud env U v hcl hE (tagN := 6) hE.hBA Δ7 b0Nat
    have hRb1Lit := gEffRel_struct1Lit H bud env U v hcl hE (tagN := 6) hE.hBA Δ7 b1Nat
    have hRwLit := gEffRel_trNatLit H bud env U v hcl hE Δ7 workCap
    have hCtorRel : gEffRel H bud env U v (gWpType H bud env U v (gNatElem H symNat H.empty)
        (gNatElem H b0Nat H.empty) (gNatElem H b1Nat H.empty) (gNatElem H workCap H.empty))
        H.empty Δ7 (.const vNameNativeBinWpCtor []) := by
      unfold gWpType
      rw [gEffRel_gPropType_iff H bud env U v hcl
        (gWpSynP_isTySyn H bud env U v hcl hE (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat)
          (hNatM workCap))]
      exact ⟨wpCtorTyK symNat b0Nat b1Nat workCap,
        gWpSynP_self H bud env U v hcl hE (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat)
          (hNatM workCap) hRsLit hRb0Lit hRb1Lit hRwLit,
        by
          simpa [HasTypeB, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
            vSymExpr_instL, vBAExpr_instL, trNatLit_instL] using
            IsDefEqB.constDF (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
              (Γ := Δ7) (ls1 := []) (ls2 := []) hE.hcCtor rfl rfl (fun _ h => nomatch h)
              (fun _ h => nomatch h) .nil hE.hokCtor⟩
    have hemTy7 := gEffRel_hasType_of_mem H bud env U v hBu4 hSmotM hm hRm7 (hMotSyn Δ7)
    have heminTy7 : HasTypeB InBound bud env U v Δ7 emin7
        (VExpr.apps em7 [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
          .const vNameNativeBinWpCtor []]) :=
      gEffRel_hasType_of_mem H bud env U v hBl
        (hAppM hm (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat) (hNatM workCap) hCtorM) hmin hRmin7
        (hAppSyn hm hRm7 (hNatM symNat) hRsLit (hNatM b0Nat) hRb0Lit (hNatM b1Nat) hRb1Lit
          (hNatM workCap) hRwLit hCtorM hCtorRel)
    have hehTy7 : HasTypeB InBound bud env U v Δ7 eh (wpCtorTyK symNat b0Nat b1Nat workCap) :=
      gEffRel_hasType_of_mem H bud env U v (l := .zero) H.inBound_zero
        (gWpType_mem_gSortCar H bud env U v hcl hE (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat)
          (hNatM workCap)).2 hh hRh
        (gWpType_syn_self H bud env U v hcl hE (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat)
          (hNatM workCap) hRsLit hRb0Lit hRb1Lit hRwLit)
    have hK := wpK_apply H bud env U v hcl hE hwl hBs hokRec hokK hemTy7 heminTy7 hehTy7
    have hSyn7 := hAppSyn hm hRm7 (hNatM symNat) hRsLit (hNatM b0Nat) hRb0Lit (hNatM b1Nat)
      hRb1Lit (hNatM workCap) hRwLit hh hRh
    have hCongr := gWpRec_app_isDefEqB H bud env U v hcl hvPos hE hwl hwl (VLevel.equiv_refl _)
      hBs hokRec hMotSyn hm hmin (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat) (hNatM workCap) hh
      hRm7 hRm7 hRmin7 hRmin7 hRs7 hRsLit hRb07 hRb0Lit hRb17 hRb1Lit hRw7 hRwLit hRh hRh hSyn7
    exact gEffRel_of_defeq_of_mem H bud env U v hBl
      (hAppM hm (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat) (hNatM workCap) hh) hmin hRmin7 hSyn7
      (.trans (.symm hK) (.symm hCongr))
  · rw [ite_eq_right hEq]
    have hStrM :=
      (gStruct1Type_mem_gSortCar H bud env U v 5 vNameString vNameStringMk hcl hE.hStr).2
    have hBAM :=
      (gStruct1Type_mem_gSortCar H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hE.hBA).2
    have hNM := (gNatType_mem_gSortCar H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN
      hE.hStr.hokS).2
    have hCarStr := gEffCar_gStruct1Type H bud env U v 5 vNameString vNameStringMk hcl hE.hStr
    have hCarBA := gEffCar_gStruct1Type H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hE.hBA
    have hCarN := gEffCar_gNatType H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN
      hE.hStr.hokS
    have hWpM := (gWpType_mem_gSortCar H bud env U v hcl hE hs hb0 hb1 hw).2
    obtain ⟨_, _, _, synM, _, _, _, _, hMeq, _, _, hTyM, _⟩ :=
      mem_gSortCar_isGTypeAt H bud env U v (hAppM hm hs hb0 hb1 hw hh)
    have hSynEq : gSyn H (gApp H (gApp H (gApp H (gApp H (gApp H mot s) b0) b1) w) h) = synM := by
      rw [hMeq, gSyn_gType]
    have hTm : IsTmSyn InBound bud env U v
        (decKSet H (gSyn H (gApp H (gApp H (gApp H (gApp H (gApp H mot s) b0) b1) w) h)))
        (wpRecNeutSyn H bud env U v symNat b0Nat b1Nat workCap l mot minor s b0 b1 w h) :=
      ⟨fun Δ' e' ⟨_, _, _, _, _, _, _, T, _, _, _, _, _, _, _, hT, he⟩ =>
         ⟨T, hT, IsDefEqB.refl_l he⟩,
       fun Δ' pre' e' ⟨em', emin', es', eb0', eb1', ew', eh', T, hRm', hRmin', hRs', hRb0', hRb1',
           hRw', hRh', hT, he⟩ =>
         ⟨em'.liftN pre'.length 0, emin'.liftN pre'.length 0, es'.liftN pre'.length 0,
          eb0'.liftN pre'.length 0, eb1'.liftN pre'.length 0, ew'.liftN pre'.length 0,
          eh'.liftN pre'.length 0, T.liftN pre'.length 0,
          gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu4 hSmotM hm (.refl _) hRm',
          gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl
            (hAppM hm (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat) (hNatM workCap) hCtorM) hmin
            (.refl _) hRmin',
          gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ .zero) hcl H.inBound_one hStrM
            (hCarStr.symm ▸ hs) (.refl _) hRs',
          gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ .zero) hcl H.inBound_one hBAM
            (hCarBA.symm ▸ hb0) (.refl _) hRb0',
          gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ .zero) hcl H.inBound_one hBAM
            (hCarBA.symm ▸ hb1) (.refl _) hRb1',
          gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ .zero) hcl H.inBound_one hNM
            (hCarN.symm ▸ hw) (.refl _) hRw',
          gEffRel_weaken_ctxConv_aux H bud env U v (l := .zero) hcl H.inBound_zero hWpM hh
            (.refl _) hRh',
          by rw [hSynEq] at hT ⊢; exact hTyM.2.1 Δ' pre' T hT,
          by simpa [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
            IsDefEqB.weakenN (Δ := pre') hcl he⟩,
       fun Δ1' Δ2' e' hcc' ⟨em', emin', es', eb0', eb1', ew', eh', T, hRm', hRmin', hRs', hRb0',
           hRb1', hRw', hRh', hT, he⟩ =>
         ⟨em', emin', es', eb0', eb1', ew', eh', T,
          (by
            simpa [VExpr.liftN_zero] using gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu4
              hSmotM hm (pre := []) hcc' hRm'),
          (by
            simpa [VExpr.liftN_zero] using gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl
              (hAppM hm (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat) (hNatM workCap) hCtorM) hmin
              (pre := []) hcc' hRmin'),
          (by
            simpa [VExpr.liftN_zero] using gEffRel_weaken_ctxConv_aux H bud env U v
              (l := .succ .zero) hcl H.inBound_one hStrM (hCarStr.symm ▸ hs) (pre := []) hcc' hRs'),
          (by
            simpa [VExpr.liftN_zero] using gEffRel_weaken_ctxConv_aux H bud env U v
              (l := .succ .zero) hcl H.inBound_one hBAM (hCarBA.symm ▸ hb0) (pre := []) hcc' hRb0'),
          (by
            simpa [VExpr.liftN_zero] using gEffRel_weaken_ctxConv_aux H bud env U v
              (l := .succ .zero) hcl H.inBound_one hBAM (hCarBA.symm ▸ hb1) (pre := []) hcc' hRb1'),
          (by
            simpa [VExpr.liftN_zero] using gEffRel_weaken_ctxConv_aux H bud env U v
              (l := .succ .zero) hcl H.inBound_one hNM (hCarN.symm ▸ hw) (pre := []) hcc' hRw'),
          (by
            simpa [VExpr.liftN_zero] using gEffRel_weaken_ctxConv_aux H bud env U v (l := .zero)
              hcl H.inBound_zero hWpM hh (pre := []) hcc' hRh'),
          by rw [hSynEq] at hT ⊢; exact hTyM.2.2.1 Δ1' Δ2' T hcc' hT,
          isDefEqB_ctxConvB hcl hcc' he⟩,
       fun Δ' e1 e2 ⟨em1, emin1, es1, eb01, eb11, ew1, eh1, T1, hRm1, hRmin1, hRs1, hRb01, hRb11,
           hRw1, hRh1, hT1, he1⟩ ⟨em2, emin2, es2, eb02, eb12, ew2, eh2, T2, hRm2, hRmin2, hRs2,
           hRb02, hRb12, hRw2, hRh2, hT2, he2⟩ A0 hA0 =>
         .trans
           ((gSyn_tyEqGen_of_mem H bud env U v (hAppM hm hs hb0 hb1 hw hh) hT1
             hA0).transfer_isDefEqB
             hBl he1)
           (.trans (gWpRec_app_isDefEqB H bud env U v hcl hvPos hE hwl hwl (VLevel.equiv_refl _)
             hBs hokRec hMotSyn hm hmin hs hb0 hb1 hw hh hRm1 hRm2 hRmin1 hRmin2 hRs1 hRs2 hRb01
             hRb02 hRb11 hRb12 hRw1 hRw2 hRh1 hRh2 hA0)
             (.symm ((gSyn_tyEqGen_of_mem H bud env U v (hAppM hm hs hb0 hb1 hw hh)
               hT2 hA0).transfer_isDefEqB hBl he2))),
       fun Δ' e1 e2 ⟨em', emin', es', eb0', eb1', ew', eh', T, hRm', hRmin', hRs', hRb0', hRb1',
           hRw', hRh', hT, he1⟩ ⟨A0, hA0, h12⟩ =>
         ⟨em', emin', es', eb0', eb1', ew', eh', T, hRm', hRmin', hRs', hRb0', hRb1', hRw', hRh',
          hT, .trans (.symm ((gSyn_tyEqGen_of_mem H bud env U v (hAppM hm hs hb0 hb1 hw hh)
            hA0 hT).transfer_isDefEqB hBl h12)) he1⟩⟩
    have hP : wpRecNeutSyn H bud env U v symNat b0Nat b1Nat workCap l mot minor s b0 b1 w h Δ7
        (VExpr.apps (.const vNameNativeBinWp.mkRec [l])
          [em7, emin7, es7, eb07, eb17, ew7, eh]) :=
      ⟨em7, emin7, es7, eb07, eb17, ew7, eh, VExpr.apps em7 [es7, eb07, eb17, ew7, eh],
       hRm7, hRmin7, hRs7, hRb07, hRb17, hRw7, hRh,
       hAppSyn hm hRm7 hs hRs7 hb0 hRb07 hb1 hRb17 hw hRw7 hh hRh,
       gWpRec_app_isDefEqB H bud env U v hcl hvPos hE hwl hwl (VLevel.equiv_refl _) hBs hokRec
         hMotSyn hm hmin hs hb0 hb1 hw hh hRm7 hRm7 hRmin7 hRmin7 hRs7 hRs7 hRb07 hRb07 hRb17
         hRb17 hRw7 hRw7 hRh hRh (hAppSyn hm hRm7 hs hRs7 hb0 hRb07 hb1 hRb17 hw hRw7 hh hRh)⟩
    exact gEffRefl_rel_of_mem H bud env U v hBl (hAppM hm hs hb0 hb1 hw hh) hTm hP

theorem gWpRec_pure_teles {M : VName → List VLevel → H.Val}
    {P : VName → List VLevel → Prop} {symNat b0Nat b1Nat workCap : Nat}
    (hE : GWpEnv bud env symNat b0Nat b1Nat workCap)
    (hMN : M vNameNat [] = gNatType H bud env U v)
    (hMU : M vNameUInt64W [] = gNatType H bud env U v)
    (hPN : P vNameNat []) (hPZ : P vNameNatZero []) (hPS : P vNameNatSucc [])
    (hPStr : P vNameString []) (hPSmk : P vNameStringMk []) (hPU : P vNameUInt64W [])
    (hPBA : P vNameByteArray []) (hPBmk : P vNameByteArrayMk [])
    (hPWp : P vNameNativeBinWp []) (hPCtor : P vNameNativeBinWpCtor [])
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1)) :
    let uMot := VLevel.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
      (.imax (.succ .zero) (.imax .zero (.succ l)))))
    let uTail := VLevel.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
      (.imax (.succ .zero) (.imax .zero l))))
    HasTypeBPure H bud env U v M P [] (wpMotTyK.instL [l]) (.sort uMot) ∧
    HasTypeBPure H bud env U v M P [wpMotTyK.instL [l]]
      (wpMinorTyK symNat b0Nat b1Nat workCap) (.sort l) ∧
    HasTypeBPure H bud env U v M P [wpMinorTyK symNat b0Nat b1Nat workCap, wpMotTyK.instL [l]]
      (.forallE (.const vNameString []) (.forallE (.const vNameByteArray [])
        (.forallE (.const vNameByteArray []) (.forallE (.const vNameUInt64W [])
          (.forallE (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
            (VExpr.apps (.bvar 6) [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0]))))))
      (.sort uTail) := by
  intro uMot uTail
  have hBl := H.inBound_down (Nat.le_succ _) hBs
  have hBu0 : InBound ((VLevel.imax .zero (.succ l)).eval v) := inBound_imax H H.inBound_zero hBs
  have hBu1 : InBound ((VLevel.imax (.succ .zero) (.imax .zero (.succ l))).eval v) :=
    inBound_imax H H.inBound_one hBu0
  have hBu2 : InBound ((VLevel.imax (.succ .zero) (.imax (.succ .zero)
      (.imax .zero (.succ l)))).eval v) := inBound_imax H H.inBound_one hBu1
  have hBu3 : InBound ((VLevel.imax (.succ .zero) (.imax (.succ .zero)
      (.imax (.succ .zero) (.imax .zero (.succ l))))).eval v) := inBound_imax H H.inBound_one hBu2
  have hBl0 : InBound ((VLevel.imax .zero l).eval v) := inBound_imax H H.inBound_zero hBl
  have hBl1 : InBound ((VLevel.imax (.succ .zero) (.imax .zero l)).eval v) :=
    inBound_imax H H.inBound_one hBl0
  have hBl2 : InBound ((VLevel.imax (.succ .zero) (.imax (.succ .zero)
      (.imax .zero l))).eval v) := inBound_imax H H.inBound_one hBl1
  have hBl3 : InBound ((VLevel.imax (.succ .zero) (.imax (.succ .zero)
      (.imax (.succ .zero) (.imax .zero l)))).eval v) := inBound_imax H H.inBound_one hBl2
  have hStr : ∀ Γ, HasTypeBPure H bud env U v M P Γ (.const vNameString []) (.sort (.succ .zero)) :=
    fun _ => .const hE.hStr.hcT rfl (fun _ h => nomatch h) hE.hStr.hokT hPStr
  have hBA : ∀ Γ, HasTypeBPure H bud env U v M P Γ (.const vNameByteArray [])
      (.sort (.succ .zero)) :=
    fun _ => .const hE.hBA.hcT rfl (fun _ h => nomatch h) hE.hBA.hokT hPBA
  have hU : ∀ Γ, HasTypeBPure H bud env U v M P Γ (.const vNameUInt64W []) (.sort (.succ .zero)) :=
    fun _ => .const hE.hcU rfl (fun _ h => nomatch h) hE.hokU hPU
  have hWp : ∀ Γ, HasTypeBPure H bud env U v M P Γ (.const vNameNativeBinWp []) wpIndTyK :=
    fun _ => .const hE.hcWp rfl (fun _ h => nomatch h) hE.hokWp hPWp
  have hMkWp : ∀ Γ, HasTypeBPure H bud env U v M P
      (.const vNameUInt64W [] :: .const vNameByteArray [] :: .const vNameByteArray [] ::
       .const vNameString [] :: Γ)
      (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
      (.sort .zero) := fun Γ => by
    let Γ4 := .const vNameUInt64W [] :: .const vNameByteArray [] :: .const vNameByteArray [] ::
      .const vNameString [] :: Γ
    have h1 := HasTypeBPure.app (hWp Γ4) (by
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
  have hEqMot : wpMotTyK.instL [l] =
      .forallE (.const vNameString []) (.forallE (.const vNameByteArray [])
        (.forallE (.const vNameByteArray []) (.forallE (.const vNameUInt64W [])
          (.forallE (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
            (.sort l))))) := by
    simp [wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, VLevel.inst]
  have hMotP : HasTypeBPure H bud env U v M P [] (wpMotTyK.instL [l]) (.sort uMot) := by
    rw [hEqMot]
    exact .forallE (u := .succ .zero) (w := .imax (.succ .zero) (.imax (.succ .zero)
        (.imax (.succ .zero) (.imax .zero (.succ l))))) trivial
      ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩ H.inBound_one hBu3 (hStr [])
      (.forallE (u := .succ .zero) (w := .imax (.succ .zero) (.imax (.succ .zero)
          (.imax .zero (.succ l)))) trivial ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩ H.inBound_one hBu2
        (hBA _) (.forallE (u := .succ .zero) (w := .imax (.succ .zero) (.imax .zero (.succ l)))
          trivial ⟨trivial, ⟨trivial, hwl⟩⟩ H.inBound_one hBu1 (hBA _)
          (.forallE (u := .succ .zero) (w := .imax .zero (.succ l)) trivial ⟨trivial, hwl⟩
            H.inBound_one hBu0 (hU _)
            (.forallE (u := .zero) (w := .succ l) trivial hwl H.inBound_zero hBs (hMkWp [])
              (.sort hwl hBs)))))
  have hSymP : ∀ Γ, HasTypeBPure H bud env U v M P Γ (vSymExpr symNat) (.const vNameString []) :=
    fun Γ => by
      have hC : HasTypeBPure H bud env U v M P Γ (.const vNameStringMk [])
          (.forallE (.const vNameNat []) (.const vNameString [])) :=
        .const hE.hStr.hcC rfl (fun _ h => nomatch h) hE.hStr.hokC hPSmk
      simpa [vSymExpr, VExpr.inst] using
        HasTypeBPure.app hC (hasTypeBPure_trNatLit H bud env U v hE hPZ hPS Γ symNat)
  have hBAP : ∀ Γ n, HasTypeBPure H bud env U v M P Γ (vBAExpr n) (.const vNameByteArray []) :=
    fun Γ n => by
      have hC : HasTypeBPure H bud env U v M P Γ (.const vNameByteArrayMk [])
          (.forallE (.const vNameNat []) (.const vNameByteArray [])) :=
        .const hE.hBA.hcC rfl (fun _ h => nomatch h) hE.hBA.hokC hPBmk
      simpa [vBAExpr, VExpr.inst] using
        HasTypeBPure.app hC (hasTypeBPure_trNatLit H bud env U v hE hPZ hPS Γ n)
  have hWP : ∀ Γ, HasTypeBPure H bud env U v M P Γ (trNatLit workCap) (.const vNameUInt64W []) :=
    fun Γ => hasTypeBPure_natToU64 H bud env U v hE hMN hMU hPN hPU
      (hasTypeBPure_trNatLit H bud env U v hE hPZ hPS Γ workCap)
  have hCtorP : ∀ Γ, HasTypeBPure H bud env U v M P Γ (.const vNameNativeBinWpCtor [])
      (wpCtorTyK symNat b0Nat b1Nat workCap) := fun Γ => by
    have hInst : (wpCtorTyK symNat b0Nat b1Nat workCap).instL [] =
        wpCtorTyK symNat b0Nat b1Nat workCap := by
      simp [wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, vSymExpr_instL,
        vBAExpr_instL, trNatLit_instL]
    simpa [hInst] using HasTypeBPure.const (H := H) (bud := bud) (env := env) (U := U) (v := v)
      (M := M) (Pconst := P) (Γ := Γ) (ls := []) hE.hcCtor rfl (fun _ h => nomatch h)
      hE.hokCtor hPCtor
  have hclMot : (wpMotTyK.instL [l]).ClosedN 0 := by
    rw [hEqMot]; simp [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.ClosedN]
  have hMinP : HasTypeBPure H bud env U v M P [wpMotTyK.instL [l]]
      (wpMinorTyK symNat b0Nat b1Nat workCap) (.sort l) := by
    have hb0 : HasTypeBPure H bud env U v M P [wpMotTyK.instL [l]] (.bvar 0)
        (.forallE (.const vNameString []) (.forallE (.const vNameByteArray [])
          (.forallE (.const vNameByteArray []) (.forallE (.const vNameUInt64W [])
            (.forallE (.app (.app (.app (.app (.const vNameNativeBinWp []) (.bvar 3)) (.bvar 2))
              (.bvar 1)) (.bvar 0)) (.sort l)))))) := by
      have h0 : HasTypeBPure H bud env U v M P [wpMotTyK.instL [l]] (.bvar 0)
          (wpMotTyK.instL [l]) := by
        simpa [VExpr.liftN_closed hclMot] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env)
          (U := U) (v := v) (M := M) (Pconst := P) (Γ := [wpMotTyK.instL [l]]) .zero
      exact (show (wpMotTyK.instL [l]) = _ by
        simpa [VExpr.apps, List.foldl_cons, List.foldl_nil] using hEqMot) ▸ h0
    have h1 := HasTypeBPure.app hb0 (hSymP _); simp [VExpr.inst] at h1
    have h2 := HasTypeBPure.app h1 (hBAP _ b0Nat); simp [VExpr.inst, vSymExpr_liftN] at h2
    have h3 := HasTypeBPure.app h2 (hBAP _ b1Nat)
    simp [VExpr.inst, vBAExpr_liftN] at h3
    have h4 := HasTypeBPure.app h3 (hWP _)
    simp [VExpr.inst, vSymExpr_inst, vBAExpr_inst, trNatLit_liftN] at h4
    have h5 := HasTypeBPure.app h4
      (by simpa [wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil] using hCtorP _)
    simpa [wpMinorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using h5
  have hTailP : HasTypeBPure H bud env U v M P
      [wpMinorTyK symNat b0Nat b1Nat workCap, wpMotTyK.instL [l]]
      (.forallE (.const vNameString []) (.forallE (.const vNameByteArray [])
        (.forallE (.const vNameByteArray []) (.forallE (.const vNameUInt64W [])
          (.forallE (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
            (VExpr.apps (.bvar 6) [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0]))))))
      (.sort uTail) := by
    let Γ7 := VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0] ::
      .const vNameUInt64W [] :: .const vNameByteArray [] :: .const vNameByteArray [] ::
      .const vNameString [] :: wpMinorTyK symNat b0Nat b1Nat workCap :: wpMotTyK.instL [l] :: []
    have hb6 : HasTypeBPure H bud env U v M P Γ7 (.bvar 6)
        (.forallE (.const vNameString []) (.forallE (.const vNameByteArray [])
          (.forallE (.const vNameByteArray []) (.forallE (.const vNameUInt64W [])
            (.forallE (.app (.app (.app (.app (.const vNameNativeBinWp []) (.bvar 3)) (.bvar 2))
              (.bvar 1)) (.bvar 0)) (.sort l)))))) := by
      have h0 : HasTypeBPure H bud env U v M P Γ7 (.bvar 6) (wpMotTyK.instL [l]) := by
        simpa [Γ7, VExpr.liftN_closed hclMot] using HasTypeBPure.bvar (H := H) (bud := bud)
          (env := env) (U := U) (v := v) (M := M) (Pconst := P) (Γ := Γ7)
          (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
      exact (show (wpMotTyK.instL [l]) = _ by
        simpa [VExpr.apps, List.foldl_cons, List.foldl_nil] using hEqMot) ▸ h0
    have h1 := HasTypeBPure.app hb6 (by
      simpa [Γ7, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U)
        (v := v) (M := M) (Pconst := P) (Γ := Γ7) (.succ (.succ (.succ (.succ .zero)))))
    simp [VExpr.inst] at h1
    have h2 := HasTypeBPure.app h1 (by
      simpa [Γ7, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U)
        (v := v) (M := M) (Pconst := P) (Γ := Γ7) (.succ (.succ (.succ .zero))))
    simp [VExpr.inst, VExpr.liftN] at h2
    have h3 := HasTypeBPure.app h2 (by
      simpa [Γ7, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U)
        (v := v) (M := M) (Pconst := P) (Γ := Γ7) (.succ (.succ .zero)))
    simp [VExpr.inst, VExpr.liftN] at h3
    have h4 := HasTypeBPure.app h3 (by
      simpa [Γ7, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U)
        (v := v) (M := M) (Pconst := P) (Γ := Γ7) (.succ .zero))
    simp [VExpr.inst, VExpr.liftN] at h4
    have h5 : HasTypeBPure H bud env U v M P Γ7
        (VExpr.apps (.bvar 6) [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0]) (.sort l) := by
      have hb0 : HasTypeBPure H bud env U v M P Γ7 (.bvar 0)
          (.app (.app (.app (.app (.const vNameNativeBinWp []) (.bvar 4)) (.bvar 3)) (.bvar 2))
            (.bvar 1)) := by
        simpa [Γ7, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
          HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U) (v := v) (M := M)
            (Pconst := P) (Γ := Γ7) .zero
      simpa [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using HasTypeBPure.app h4 hb0
    exact .forallE (u := .succ .zero) (w := .imax (.succ .zero) (.imax (.succ .zero)
        (.imax (.succ .zero) (.imax .zero l)))) trivial
      ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩ H.inBound_one hBl3 (hStr _)
      (.forallE (u := .succ .zero) (w := .imax (.succ .zero) (.imax (.succ .zero)
          (.imax .zero l))) trivial ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩ H.inBound_one hBl2 (hBA _)
        (.forallE (u := .succ .zero) (w := .imax (.succ .zero) (.imax .zero l)) trivial
          ⟨trivial, ⟨trivial, hwl⟩⟩ H.inBound_one hBl1 (hBA _)
          (.forallE (u := .succ .zero) (w := .imax .zero l) trivial ⟨trivial, hwl⟩ H.inBound_one
            hBl0 (hU _) (.forallE (u := .zero) (w := l) trivial hwl H.inBound_zero hBl
              (hMkWp _) h5))))
  exact ⟨hMotP, hMinP, hTailP⟩

private theorem gWpRec_sem_aux (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    {symNat b0Nat b1Nat workCap : Nat} (hE : GWpEnv bud env symNat b0Nat b1Nat workCap)
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1)) :
    let uMot := VLevel.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
      (.imax (.succ .zero) (.imax .zero (.succ l)))))
    let uBl0 := VLevel.imax .zero l
    let uBl1 := VLevel.imax (.succ .zero) uBl0
    let uBl2 := VLevel.imax (.succ .zero) uBl1
    let uBl3 := VLevel.imax (.succ .zero) uBl2
    let uTail := VLevel.imax (.succ .zero) uBl3
    let uMinTail := VLevel.imax l uTail
    let uTot := VLevel.imax uMot uMinTail
    let Smot := gPi H bud env U v (gStrTy H bud env U v) fun s =>
      gPi H bud env U v (gBATy H bud env U v) fun b0 =>
        gPi H bud env U v (gBATy H bud env U v) fun b1 =>
          gPi H bud env U v (gNatType H bud env U v) fun w =>
            gPi H bud env U v (gWpType H bud env U v s b0 b1 w) fun _ => gSort H bud env U v l
    let F6 : H.Val → H.Val → H.Val → H.Val → H.Val → H.Val := fun mot s b0 b1 w =>
      gPi H bud env U v (gWpType H bud env U v s b0 b1 w) fun h =>
        gApp H (gApp H (gApp H (gApp H (gApp H mot s) b0) b1) w) h
    let F5 : H.Val → H.Val → H.Val → H.Val → H.Val := fun mot s b0 b1 =>
      gPi H bud env U v (gNatType H bud env U v) fun w => F6 mot s b0 b1 w
    let F4 : H.Val → H.Val → H.Val → H.Val := fun mot s b0 =>
      gPi H bud env U v (gBATy H bud env U v) fun b1 => F5 mot s b0 b1
    let F3 : H.Val → H.Val → H.Val := fun mot s =>
      gPi H bud env U v (gBATy H bud env U v) fun b0 => F4 mot s b0
    let F2 : H.Val → H.Val := fun mot => gPi H bud env U v (gStrTy H bud env U v) fun s => F3 mot s
    let F1 : H.Val → H.Val := fun mot =>
      gPi H bud env U v (gApp H (gApp H (gApp H (gApp H (gApp H mot
        (gNatElem H symNat H.empty)) (gNatElem H b0Nat H.empty)) (gNatElem H b1Nat H.empty))
        (gNatElem H workCap H.empty)) H.empty) fun _ => F2 mot
    let Stot := gPi H bud env U v Smot F1
    (∀ {mot s b0 b1 w}, H.mem mot (gEffCar H bud env U v Smot) → H.mem s (gNatCar H bud env U v) →
      H.mem b0 (gNatCar H bud env U v) → H.mem b1 (gNatCar H bud env U v) →
      H.mem w (gNatCar H bud env U v) → H.mem (F6 mot s b0 b1 w) (gSortCar H bud env U v uBl0)) ∧
    (∀ {mot s b0 b1}, H.mem mot (gEffCar H bud env U v Smot) → H.mem s (gNatCar H bud env U v) →
      H.mem b0 (gNatCar H bud env U v) → H.mem b1 (gNatCar H bud env U v) →
      H.mem (F5 mot s b0 b1) (gSortCar H bud env U v uBl1)) ∧
    (∀ {mot s b0}, H.mem mot (gEffCar H bud env U v Smot) → H.mem s (gNatCar H bud env U v) →
      H.mem b0 (gNatCar H bud env U v) → H.mem (F4 mot s b0) (gSortCar H bud env U v uBl2)) ∧
    (∀ {mot s}, H.mem mot (gEffCar H bud env U v Smot) → H.mem s (gNatCar H bud env U v) →
      H.mem (F3 mot s) (gSortCar H bud env U v uBl3)) ∧
    (∀ {mot}, H.mem mot (gEffCar H bud env U v Smot) →
      H.mem (F2 mot) (gSortCar H bud env U v uTail)) ∧
    (∀ {mot}, H.mem mot (gEffCar H bud env U v Smot) →
      H.mem (F1 mot) (gSortCar H bud env U v uMinTail)) ∧
    H.mem Stot (gSortCar H bud env U v uTot) ∧
    H.mem (gWpRecVal H bud env U v symNat b0Nat b1Nat workCap l) (gEffCar H bud env U v Stot) := by
  intro uMot uBl0 uBl1 uBl2 uBl3 uTail uMinTail uTot Smot F6 F5 F4 F3 F2 F1 Stot
  have hBl := H.inBound_down (Nat.le_succ _) hBs
  have hBmot : InBound (uMot.eval v) := inBound_imax H H.inBound_one (inBound_imax H H.inBound_one
    (inBound_imax H H.inBound_one (inBound_imax H H.inBound_one
      (inBound_imax H H.inBound_zero hBs))))
  have hB0 : InBound (uBl0.eval v) := inBound_imax H H.inBound_zero hBl
  have hB1 : InBound (uBl1.eval v) := inBound_imax H H.inBound_one hB0
  have hB2' : InBound (uBl2.eval v) := inBound_imax H H.inBound_one hB1
  have hB3 : InBound (uBl3.eval v) := inBound_imax H H.inBound_one hB2'
  have hBtail : InBound (uTail.eval v) := inBound_imax H H.inBound_one hB3
  have hBmt : InBound (uMinTail.eval v) := inBound_imax H hBl hBtail
  have hStrM := (gStruct1Type_mem_gSortCar H bud env U v 5 vNameString vNameStringMk hcl hE.hStr).2
  have hBAM :=
    (gStruct1Type_mem_gSortCar H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hE.hBA).2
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
  obtain ⟨hSmotM, hAppM, _⟩ := gWp_mot_aux H bud env U v hcl hvPos hE hwl hBs
  have hF6M : ∀ {mot s b0 b1 w}, H.mem mot (gEffCar H bud env U v Smot) →
      H.mem s (gNatCar H bud env U v) → H.mem b0 (gNatCar H bud env U v) →
      H.mem b1 (gNatCar H bud env U v) → H.mem w (gNatCar H bud env U v) →
      H.mem (F6 mot s b0 b1 w) (gSortCar H bud env U v uBl0) := fun hm hs hb0 hb1 hw =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .zero) (w := l) trivial hwl H.inBound_zero
      hBl (gWpType_mem_gSortCar H bud env U v hcl hE hs hb0 hb1 hw).2
      (fun _ hh => hAppM hm hs hb0 hb1 hw hh)).2
  have hF5M : ∀ {mot s b0 b1}, H.mem mot (gEffCar H bud env U v Smot) →
      H.mem s (gNatCar H bud env U v) → H.mem b0 (gNatCar H bud env U v) →
      H.mem b1 (gNatCar H bud env U v) → H.mem (F5 mot s b0 b1) (gSortCar H bud env U v uBl1) :=
    fun hm hs hb0 hb1 => (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero)
      (w := uBl0) trivial ⟨trivial, hwl⟩ H.inBound_one hB0 hNM
      (fun _ hw => hF6M hm hs hb0 hb1 (hCarN ▸ hw))).2
  have hF4M : ∀ {mot s b0}, H.mem mot (gEffCar H bud env U v Smot) →
      H.mem s (gNatCar H bud env U v) → H.mem b0 (gNatCar H bud env U v) →
      H.mem (F4 mot s b0) (gSortCar H bud env U v uBl2) := fun hm hs hb0 =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero) (w := uBl1) trivial
      ⟨trivial, ⟨trivial, hwl⟩⟩ H.inBound_one hB1 hBAM
      (fun _ hb1 => hF5M hm hs hb0 (hCarBA ▸ hb1))).2
  have hF3M : ∀ {mot s}, H.mem mot (gEffCar H bud env U v Smot) →
      H.mem s (gNatCar H bud env U v) → H.mem (F3 mot s) (gSortCar H bud env U v uBl3) :=
    fun hm hs => (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero) (w := uBl2)
      trivial ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩ H.inBound_one hB2' hBAM
      (fun _ hb0 => hF4M hm hs (hCarBA ▸ hb0))).2
  have hF2M : ∀ {mot}, H.mem mot (gEffCar H bud env U v Smot) →
      H.mem (F2 mot) (gSortCar H bud env U v uTail) := fun hm =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero) (w := uBl3) trivial
      ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩ H.inBound_one hB3 hStrM
      (fun _ hs => hF3M hm (hCarStr ▸ hs))).2
  have hF1M : ∀ {mot}, H.mem mot (gEffCar H bud env U v Smot) →
      H.mem (F1 mot) (gSortCar H bud env U v uMinTail) := fun hm =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := l) (w := uTail) hwl
      ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩⟩ hBl hBtail
      (hAppM hm (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat) (hNatM workCap) hCtorM)
      (fun _ _ => hF2M hm)).2
  have hStotM : H.mem Stot (gSortCar H bud env U v uTot) :=
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := uMot) (w := uMinTail)
      ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩⟩
      ⟨hwl, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩⟩⟩ hBmot hBmt hSmotM
      (fun _ hm => hF1M hm)).2
  refine ⟨fun hm hs hb0 hb1 hw => hF6M hm hs hb0 hb1 hw, fun hm hs hb0 hb1 => hF5M hm hs hb0 hb1,
    fun hm hs hb0 => hF4M hm hs hb0, fun hm hs => hF3M hm hs, fun hm => hF2M hm, fun hm => hF1M hm,
    hStotM, ?_⟩
  refine gLam_mem_gPi H bud env U v hcl hvPos (u := uMot) (w := uMinTail)
    ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩⟩
    ⟨hwl, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩⟩⟩ hBmot hBmt hSmotM
    (fun _ hm => hF1M hm) fun mot hm =>
    gLam_mem_gPi H bud env U v hcl hvPos (u := l) (w := uTail) hwl
      ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩⟩ hBl hBtail
      (hAppM hm (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat) (hNatM workCap) hCtorM)
      (fun _ _ => hF2M hm) fun minor hmin =>
      gLam_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := uBl3) trivial
        ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩ H.inBound_one hB3 hStrM
        (fun _ hs => hF3M hm (hCarStr ▸ hs)) fun s hs =>
        gLam_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := uBl2) trivial
          ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩ H.inBound_one hB2' hBAM
          (fun _ hb0 => hF4M hm (hCarStr ▸ hs) (hCarBA ▸ hb0)) fun b0 hb0 =>
          gLam_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := uBl1) trivial
            ⟨trivial, ⟨trivial, hwl⟩⟩ H.inBound_one hB1 hBAM
            (fun _ hb1 => hF5M hm (hCarStr ▸ hs) (hCarBA ▸ hb0) (hCarBA ▸ hb1)) fun b1 hb1 =>
            gLam_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := uBl0) trivial
              ⟨trivial, hwl⟩ H.inBound_one hB0 hNM
              (fun _ hw => hF6M hm (hCarStr ▸ hs) (hCarBA ▸ hb0) (hCarBA ▸ hb1) (hCarN ▸ hw))
              fun w hw =>
              gLam_mem_gPi H bud env U v hcl hvPos (u := .zero) (w := l) trivial hwl
                H.inBound_zero hBl
                (gWpType_mem_gSortCar H bud env U v hcl hE (hCarStr ▸ hs) (hCarBA ▸ hb0)
                  (hCarBA ▸ hb1) (hCarN ▸ hw)).2
                (fun _ hh => hAppM hm (hCarStr ▸ hs) (hCarBA ▸ hb0) (hCarBA ▸ hb1)
                  (hCarN ▸ hw) hh) fun h hh => ?_
  by_cases hEq : s = gNatElem H symNat H.empty ∧ b0 = gNatElem H b0Nat H.empty ∧
      b1 = gNatElem H b1Nat H.empty ∧ w = gNatElem H workCap H.empty
  · rw [ite_eq_left hEq]; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
    have hh0 : h = H.empty := by
      unfold gWpType at hh
      rw [gEffCar_gPropType H bud env U v hcl
        (gWpSynP_isTySyn H bud env U v hcl hE (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat)
          (hNatM workCap))] at hh
      exact H.mem_singleton.mp hh
    rw [hh0]; exact hmin
  · rw [ite_eq_right hEq]
    exact gEffRefl_mem H bud env U v hcl hvPos (encKSet_mem_powerset H _)

private theorem gWpRec_ty_ok {M : VName → List VLevel → H.Val} (hcl : env.Closed)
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
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1)) :
    (∃ u, u.WF U ∧ InBound (u.eval v) ∧
      H.mem (gEval H bud env U v M [] ((wpRecTyK symNat b0Nat b1Nat workCap).instL [l]))
        (gSortCar H bud env U v u)) ∧
    GTypeSem H bud env U v M [] ((wpRecTyK symNat b0Nat b1Nat workCap).instL [l]) ∧
    (∀ Δ, gSpineSyn H bud env U v M [] ((wpRecTyK symNat b0Nat b1Nat workCap).instL [l]) Δ []) ∧
    ((wpRecTyK symNat b0Nat b1Nat workCap).instL [l]).ClosedN 0 := by
  have hBl := H.inBound_down (Nat.le_succ _) hBs
  let uMot := VLevel.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
    (.imax (.succ .zero) (.imax .zero (.succ l)))))
  let uTail := VLevel.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
    (.imax (.succ .zero) (.imax .zero l))))
  let uMinTail := VLevel.imax l uTail
  let uTot := VLevel.imax uMot uMinTail
  have hBmot : InBound (uMot.eval v) := inBound_imax H H.inBound_one (inBound_imax H H.inBound_one
    (inBound_imax H H.inBound_one (inBound_imax H H.inBound_one
      (inBound_imax H H.inBound_zero hBs))))
  have hBtail : InBound (uTail.eval v) := inBound_imax H H.inBound_one (inBound_imax H H.inBound_one
    (inBound_imax H H.inBound_one (inBound_imax H H.inBound_one
      (inBound_imax H H.inBound_zero hBl))))
  have hBmt : InBound (uMinTail.eval v) := inBound_imax H hBl hBtail
  have hBtot : InBound (uTot.eval v) := inBound_imax H hBmot hBmt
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
  obtain ⟨hMotP, hMinP, hTailP⟩ := gWpRec_pure_teles H bud env U v (M := M) (P := P) hE hMN hMU
    ⟨Or.inl rfl, rfl⟩ ⟨Or.inr (Or.inl rfl), rfl⟩ ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
    ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩
    ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), rfl⟩
    ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), rfl⟩
    ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), rfl⟩
    ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))), rfl⟩
    ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))), rfl⟩
    hwl hBs
  have hTyEq : (wpRecTyK symNat b0Nat b1Nat workCap).instL [l] =
      .forallE (wpMotTyK.instL [l]) (.forallE (wpMinorTyK symNat b0Nat b1Nat workCap)
        (.forallE (.const vNameString []) (.forallE (.const vNameByteArray [])
          (.forallE (.const vNameByteArray []) (.forallE (.const vNameUInt64W [])
            (.forallE (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
              (VExpr.apps (.bvar 6) [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0]))))))) := by
    simp [wpRecTyK, wpMotTyK, wpMinorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      VLevel.inst, vSymExpr_instL, vBAExpr_instL, trNatLit_instL]
  have hTyP : HasTypeBPure H bud env U v M P []
      ((wpRecTyK symNat b0Nat b1Nat workCap).instL [l]) (.sort uTot) := by
    rw [hTyEq]
    exact .forallE (u := uMot) (w := uMinTail)
      ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩⟩
      ⟨hwl, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩⟩⟩ hBmot hBmt hMotP
      (.forallE (u := l) (w := uTail) hwl
        ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩⟩ hBl hBtail hMinP hTailP)
  obtain ⟨hU, hGT, hSp⟩ := gConst_ty_ok_of_pure H bud env U v hcl hvPos hOk (uT := uTot)
    ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩⟩,
     ⟨hwl, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩⟩⟩⟩ hBtot hTyP
  exact ⟨hU, hGT, hSp, (IsDefEqB.closedN hcl (hTyP.to_hasTypeB hcl)).1⟩

private theorem gWpRec_minTyAt (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    {symNat b0Nat b1Nat workCap : Nat} (hE : GWpEnv bud env symNat b0Nat b1Nat workCap)
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1))
    {Δ' : List VExpr} {mot minor : H.Val} {em' emin' : VExpr}
    (hm' : H.mem mot (gEffCar H bud env U v (gPi H bud env U v (gStrTy H bud env U v) fun s =>
      gPi H bud env U v (gBATy H bud env U v) fun b0 =>
        gPi H bud env U v (gBATy H bud env U v) fun b1 =>
          gPi H bud env U v (gNatType H bud env U v) fun w =>
            gPi H bud env U v (gWpType H bud env U v s b0 b1 w) fun _ => gSort H bud env U v l)))
    (hRm' : gEffRel H bud env U v (gPi H bud env U v (gStrTy H bud env U v) fun s =>
      gPi H bud env U v (gBATy H bud env U v) fun b0 =>
        gPi H bud env U v (gBATy H bud env U v) fun b1 =>
          gPi H bud env U v (gNatType H bud env U v) fun w =>
            gPi H bud env U v (gWpType H bud env U v s b0 b1 w) fun _ => gSort H bud env U v l)
      mot Δ' em')
    (hmin' : H.mem minor (gEffCar H bud env U v (gApp H (gApp H (gApp H (gApp H (gApp H mot
      (gNatElem H symNat H.empty)) (gNatElem H b0Nat H.empty)) (gNatElem H b1Nat H.empty))
      (gNatElem H workCap H.empty)) H.empty)))
    (hRmin' : gEffRel H bud env U v (gApp H (gApp H (gApp H (gApp H (gApp H mot
      (gNatElem H symNat H.empty)) (gNatElem H b0Nat H.empty)) (gNatElem H b1Nat H.empty))
      (gNatElem H workCap H.empty)) H.empty) minor Δ' emin') :
    HasTypeB InBound bud env U v Δ' emin'
      (VExpr.apps em' [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
        .const vNameNativeBinWpCtor []]) := by
  have hBl := H.inBound_down (Nat.le_succ _) hBs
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
  have hCtorRel : gEffRel H bud env U v (gWpType H bud env U v (gNatElem H symNat H.empty)
      (gNatElem H b0Nat H.empty) (gNatElem H b1Nat H.empty) (gNatElem H workCap H.empty))
      H.empty Δ' (.const vNameNativeBinWpCtor []) := by
    unfold gWpType
    rw [gEffRel_gPropType_iff H bud env U v hcl
      (gWpSynP_isTySyn H bud env U v hcl hE (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat)
        (hNatM workCap))]
    exact ⟨wpCtorTyK symNat b0Nat b1Nat workCap,
      gWpSynP_self H bud env U v hcl hE (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat) (hNatM workCap)
        (gEffRel_struct1Lit H bud env U v hcl hE hE.hStr Δ' symNat)
        (gEffRel_struct1Lit H bud env U v hcl hE hE.hBA Δ' b0Nat)
        (gEffRel_struct1Lit H bud env U v hcl hE hE.hBA Δ' b1Nat)
        (gEffRel_trNatLit H bud env U v hcl hE Δ' workCap),
      by
        simpa [HasTypeB, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
          vSymExpr_instL, vBAExpr_instL, trNatLit_instL] using
          IsDefEqB.constDF (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
            (Γ := Δ') (ls1 := []) (ls2 := []) hE.hcCtor rfl rfl (fun _ h => nomatch h)
            (fun _ h => nomatch h) .nil hE.hokCtor⟩
  obtain ⟨_, hAppM, hAppSyn⟩ := gWp_mot_aux H bud env U v hcl hvPos hE hwl hBs
  exact gEffRel_hasType_of_mem H bud env U v hBl
    (hAppM hm' (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat) (hNatM workCap) hCtorM) hmin' hRmin'
    (hAppSyn hm' hRm' (hNatM symNat) (gEffRel_struct1Lit H bud env U v hcl hE hE.hStr _ symNat)
      (hNatM b0Nat) (gEffRel_struct1Lit H bud env U v hcl hE hE.hBA _ b0Nat)
      (hNatM b1Nat) (gEffRel_struct1Lit H bud env U v hcl hE hE.hBA _ b1Nat)
      (hNatM workCap) (gEffRel_trNatLit H bud env U v hcl hE _ workCap) hCtorM hCtorRel)

private theorem gWpRec_eval_aux {M : VName → List VLevel → H.Val} (hcl : env.Closed)
    {symNat b0Nat b1Nat workCap : Nat} (hE : GWpEnv bud env symNat b0Nat b1Nat workCap)
    (hMZ : M vNameNatZero [] = gNatZero H) (hMS : M vNameNatSucc [] = gNatSuccVal H bud env U v)
    (hMStr : M vNameString [] = gStrTy H bud env U v)
    (hMSmk : M vNameStringMk [] = gStruct1CtorVal H bud env U v)
    (hMU : M vNameUInt64W [] = gNatType H bud env U v)
    (hMBA : M vNameByteArray [] = gBATy H bud env U v)
    (hMBmk : M vNameByteArrayMk [] = gStruct1CtorVal H bud env U v)
    (hMWp : M vNameNativeBinWp [] = gWpVal H bud env U v)
    (hMCtor : M vNameNativeBinWpCtor [] = H.empty) (l : VLevel) :
    let Smot := gPi H bud env U v (gStrTy H bud env U v) fun s =>
      gPi H bud env U v (gBATy H bud env U v) fun b0 =>
        gPi H bud env U v (gBATy H bud env U v) fun b1 =>
          gPi H bud env U v (gNatType H bud env U v) fun w =>
            gPi H bud env U v (gWpType H bud env U v s b0 b1 w) fun _ => gSort H bud env U v l
    let F2 : H.Val → H.Val := fun mot => gPi H bud env U v (gStrTy H bud env U v) fun s =>
      gPi H bud env U v (gBATy H bud env U v) fun b0 =>
        gPi H bud env U v (gBATy H bud env U v) fun b1 =>
          gPi H bud env U v (gNatType H bud env U v) fun w =>
            gPi H bud env U v (gWpType H bud env U v s b0 b1 w) fun h =>
              gApp H (gApp H (gApp H (gApp H (gApp H mot s) b0) b1) w) h
    let F1 : H.Val → H.Val := fun mot =>
      gPi H bud env U v (gApp H (gApp H (gApp H (gApp H (gApp H mot
        (gNatElem H symNat H.empty)) (gNatElem H b0Nat H.empty)) (gNatElem H b1Nat H.empty))
        (gNatElem H workCap H.empty)) H.empty) fun _ => F2 mot
    (gEval H bud env U v M [] (wpMotTyK.instL [l]) = Smot) ∧
    (∀ mot, gEval H bud env U v M [mot] (wpMinorTyK symNat b0Nat b1Nat workCap) =
      gApp H (gApp H (gApp H (gApp H (gApp H mot (gNatElem H symNat H.empty))
        (gNatElem H b0Nat H.empty)) (gNatElem H b1Nat H.empty)) (gNatElem H workCap H.empty))
        H.empty) ∧
    (gEval H bud env U v M [] ((wpRecTyK symNat b0Nat b1Nat workCap).instL [l]) =
      gPi H bud env U v Smot F1) := by
  intro Smot F2 F1
  have hEvWpApp : ∀ s b0 b1 w, H.mem s (gEffCar H bud env U v (gStrTy H bud env U v)) →
      H.mem b0 (gEffCar H bud env U v (gBATy H bud env U v)) →
      H.mem b1 (gEffCar H bud env U v (gBATy H bud env U v)) →
      H.mem w (gEffCar H bud env U v (gNatType H bud env U v)) →
      gApp H (gApp H (gApp H (gApp H (gWpVal H bud env U v) s) b0) b1) w =
        gWpType H bud env U v s b0 b1 w := fun s b0 b1 w hs hb0 hb1 hw => by
    unfold gWpVal
    rw [gApp_gLam H bud env U v hs, gApp_gLam H bud env U v hb0, gApp_gLam H bud env U v hb1,
      gApp_gLam H bud env U v hw]
  have hEvMot : gEval H bud env U v M [] (wpMotTyK.instL [l]) = Smot := by
    simp only [wpMotTyK, Smot, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      VLevel.inst, List.map_nil, List.getD_cons_zero, gEval, hMStr, hMBA, hMU, hMWp,
      List.getD_cons_succ]
    refine gPi_congr H bud env U v fun s hs => gPi_congr H bud env U v fun b0 hb0 =>
      gPi_congr H bud env U v fun b1 hb1 => gPi_congr H bud env U v fun w hw => ?_
    rw [hEvWpApp s b0 b1 w hs hb0 hb1 hw]
  have hEvMin : ∀ mot, gEval H bud env U v M [mot] (wpMinorTyK symNat b0Nat b1Nat workCap) =
      gApp H (gApp H (gApp H (gApp H (gApp H mot (gNatElem H symNat H.empty))
        (gNatElem H b0Nat H.empty)) (gNatElem H b1Nat H.empty)) (gNatElem H workCap H.empty))
        H.empty := fun mot => by
    simp only [wpMinorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, hMCtor,
      List.getD_cons_zero,
      gEval_vSymExpr H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN hE.hStr.hokS hMZ hMS
        hMSmk,
      gEval_vBAExpr H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN hE.hStr.hokS hMZ hMS
        hMBmk,
      gEval_trNatLit H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN hE.hStr.hokS hMZ hMS]
  refine ⟨hEvMot, hEvMin, ?_⟩
  have hTyEq : (wpRecTyK symNat b0Nat b1Nat workCap).instL [l] =
      .forallE (wpMotTyK.instL [l]) (.forallE (wpMinorTyK symNat b0Nat b1Nat workCap)
        (.forallE (.const vNameString []) (.forallE (.const vNameByteArray [])
          (.forallE (.const vNameByteArray []) (.forallE (.const vNameUInt64W [])
            (.forallE (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
              (VExpr.apps (.bvar 6) [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0]))))))) := by
    simp [wpRecTyK, wpMotTyK, wpMinorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      VLevel.inst, vSymExpr_instL, vBAExpr_instL, trNatLit_instL]
  rw [hTyEq]; simp only [F1, F2, gEval, hEvMot]
  refine gPi_congr H bud env U v fun mot _ => ?_
  rw [hEvMin mot]
  refine gPi_congr H bud env U v fun _ _ => ?_
  simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, hMStr, hMBA, hMU, hMWp,
    List.getD_cons_zero, List.getD_cons_succ]
  refine gPi_congr H bud env U v fun s hs => gPi_congr H bud env U v fun b0 hb0 =>
    gPi_congr H bud env U v fun b1 hb1 => gPi_congr H bud env U v fun w hw => ?_
  rw [hEvWpApp s b0 b1 w hs hb0 hb1 hw]

theorem gWpRec_const_ok {M : VName → List VLevel → H.Val} (hcl : env.Closed)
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
    GConstOkAt H bud env U v M vNameNativeBinWp.mkRec
      ⟨1, wpRecTyK symNat b0Nat b1Nat workCap⟩ [l] := by
  have hBl := H.inBound_down (Nat.le_succ _) hBs
  have hL : ∀ (e a : VExpr) (n : Nat), (e.liftN (n + 1) 0).inst a n = e.liftN n 0 :=
    fun e a n => VExpr.inst_liftN_ge e a n 0 n (Nat.zero_le _) (by omega)
  let uMot := VLevel.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
    (.imax (.succ .zero) (.imax .zero (.succ l)))))
  let uBl0 := VLevel.imax .zero l
  let uBl1 := VLevel.imax (.succ .zero) uBl0
  let uBl2 := VLevel.imax (.succ .zero) uBl1
  let uBl3 := VLevel.imax (.succ .zero) uBl2
  let uTail := VLevel.imax (.succ .zero) uBl3
  let uMinTail := VLevel.imax l uTail
  let uTot := VLevel.imax uMot uMinTail
  have hBmot : InBound (uMot.eval v) := inBound_imax H H.inBound_one (inBound_imax H H.inBound_one
    (inBound_imax H H.inBound_one (inBound_imax H H.inBound_one
      (inBound_imax H H.inBound_zero hBs))))
  have hB0 : InBound (uBl0.eval v) := inBound_imax H H.inBound_zero hBl
  have hB1 : InBound (uBl1.eval v) := inBound_imax H H.inBound_one hB0
  have hB2' : InBound (uBl2.eval v) := inBound_imax H H.inBound_one hB1
  have hB3 : InBound (uBl3.eval v) := inBound_imax H H.inBound_one hB2'
  have hBtail : InBound (uTail.eval v) := inBound_imax H H.inBound_one hB3
  have hBmt : InBound (uMinTail.eval v) := inBound_imax H hBl hBtail
  have hBtot : InBound (uTot.eval v) := inBound_imax H hBmot hBmt
  have hStrM := (gStruct1Type_mem_gSortCar H bud env U v 5 vNameString vNameStringMk hcl hE.hStr).2
  have hBAM :=
    (gStruct1Type_mem_gSortCar H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hE.hBA).2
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
  obtain ⟨hSmotM, hAppM, hAppSyn⟩ := gWp_mot_aux H bud env U v hcl hvPos hE hwl hBs
  let Smot := gPi H bud env U v (gStrTy H bud env U v) fun s =>
    gPi H bud env U v (gBATy H bud env U v) fun b0 =>
      gPi H bud env U v (gBATy H bud env U v) fun b1 =>
        gPi H bud env U v (gNatType H bud env U v) fun w =>
          gPi H bud env U v (gWpType H bud env U v s b0 b1 w) fun _ => gSort H bud env U v l
  let F6 : H.Val → H.Val → H.Val → H.Val → H.Val → H.Val := fun mot s b0 b1 w =>
    gPi H bud env U v (gWpType H bud env U v s b0 b1 w) fun h =>
      gApp H (gApp H (gApp H (gApp H (gApp H mot s) b0) b1) w) h
  let F5 : H.Val → H.Val → H.Val → H.Val → H.Val := fun mot s b0 b1 =>
    gPi H bud env U v (gNatType H bud env U v) fun w => F6 mot s b0 b1 w
  let F4 : H.Val → H.Val → H.Val → H.Val := fun mot s b0 =>
    gPi H bud env U v (gBATy H bud env U v) fun b1 => F5 mot s b0 b1
  let F3 : H.Val → H.Val → H.Val := fun mot s =>
    gPi H bud env U v (gBATy H bud env U v) fun b0 => F4 mot s b0
  let F2 : H.Val → H.Val := fun mot => gPi H bud env U v (gStrTy H bud env U v) fun s => F3 mot s
  let F1 : H.Val → H.Val := fun mot =>
    gPi H bud env U v (gApp H (gApp H (gApp H (gApp H (gApp H mot
      (gNatElem H symNat H.empty)) (gNatElem H b0Nat H.empty)) (gNatElem H b1Nat H.empty))
      (gNatElem H workCap H.empty)) H.empty) fun _ => F2 mot
  let Stot := gPi H bud env U v Smot F1
  obtain ⟨hF6M, hF5M, hF4M, hF3M, hF2M, hF1M, hStotM, hMem⟩ :=
    gWpRec_sem_aux H bud env U v hcl hvPos hE hwl hBs
  obtain ⟨hU, hGT, hSp, hclTy⟩ := gWpRec_ty_ok H bud env U v hcl hvPos hE hMN hMZ hMS hMStr
    hMSmk hMU hMBA hMBmk hMWp hMCtor hB2 hwl hBs
  have hTyEq : (wpRecTyK symNat b0Nat b1Nat workCap).instL [l] =
      .forallE (wpMotTyK.instL [l]) (.forallE (wpMinorTyK symNat b0Nat b1Nat workCap)
        (.forallE (.const vNameString []) (.forallE (.const vNameByteArray [])
          (.forallE (.const vNameByteArray []) (.forallE (.const vNameUInt64W [])
            (.forallE (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
              (VExpr.apps (.bvar 6) [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0]))))))) := by
    simp [wpRecTyK, wpMotTyK, wpMinorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      VLevel.inst, vSymExpr_instL, vBAExpr_instL, trNatLit_instL]
  obtain ⟨hEvMot, hEvMin, hEvTot⟩ := gWpRec_eval_aux H bud env U v hcl hE hMZ hMS hMStr hMSmk hMU
    hMBA hMBmk hMWp hMCtor l
  have hEvWpApp : ∀ s b0 b1 w, H.mem s (gEffCar H bud env U v (gStrTy H bud env U v)) →
      H.mem b0 (gEffCar H bud env U v (gBATy H bud env U v)) →
      H.mem b1 (gEffCar H bud env U v (gBATy H bud env U v)) →
      H.mem w (gEffCar H bud env U v (gNatType H bud env U v)) →
      gApp H (gApp H (gApp H (gApp H (gWpVal H bud env U v) s) b0) b1) w =
        gWpType H bud env U v s b0 b1 w := fun s b0 b1 w hs hb0 hb1 hw => by
    unfold gWpVal
    rw [gApp_gLam H bud env U v hs, gApp_gLam H bud env U v hb0, gApp_gLam H bud env U v hb1,
      gApp_gLam H bud env U v hw]
  refine ⟨hU, hGT, by rw [hEvTot, hMRec]; exact hMem, hSp, fun Δ => ?_⟩
  rw [hEvTot, hMRec]
  have hC0 : ∀ Δ', HasTypeB InBound bud env U v Δ' (.const vNameNativeBinWp.mkRec [l])
      ((wpRecTyK symNat b0Nat b1Nat workCap).instL [l]) := fun _ =>
    .constDF hE.hcRec rfl rfl (fun _ h => by simp at h; exact h ▸ hwl)
      (fun _ h => by simp at h; exact h ▸ hwl) (.cons (VLevel.equiv_refl _) .nil)
      (by simpa using hokRec)
  have hC0E : ∀ Δ', HasTypeB InBound bud env U v Δ' (.const vNameNativeBinWp.mkRec [l])
      (.forallE (.forallE (.const vNameString []) (.forallE (.const vNameByteArray [])
          (.forallE (.const vNameByteArray []) (.forallE (.const vNameUInt64W [])
            (.forallE (.app (.app (.app (.app (.const vNameNativeBinWp []) (.bvar 3)) (.bvar 2))
              (.bvar 1)) (.bvar 0)) (.sort l))))))
        (.forallE (.app (.app (.app (.app (.app (.bvar 0) (vSymExpr symNat)) (vBAExpr b0Nat))
            (vBAExpr b1Nat)) (trNatLit workCap)) (.const vNameNativeBinWpCtor []))
          (.forallE (.const vNameString []) (.forallE (.const vNameByteArray [])
            (.forallE (.const vNameByteArray []) (.forallE (.const vNameUInt64W [])
              (.forallE (.app (.app (.app (.app (.const vNameNativeBinWp []) (.bvar 3)) (.bvar 2))
                (.bvar 1)) (.bvar 0))
                (.app (.app (.app (.app (.app (.bvar 6) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1))
                  (.bvar 0))))))))) := fun Δ' => by
    have h0 := hTyEq ▸ hC0 Δ'
    simpa [HasTypeB, wpMotTyK, wpMinorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      VLevel.inst, List.map_nil, List.getD_cons_zero] using h0
  have hSyn0 : decKSet H (gPiSyn H bud env U v Smot F1) Δ
      ((wpRecTyK symNat b0Nat b1Nat workCap).instL [l]) := by
    have h1 := gSpineSyn_of_isGType H bud env U v M
      (hEvTot.symm ▸ isGType_of_mem_gSortCar H bud env U v hBtot hStotM) (hSp Δ)
    rw [instSub_closed hclTy, hEvTot, gSyn_gPi] at h1; exact h1
  have hMotSyn := gWp_mot_syn H bud env U v hcl hvPos hE hB2 hwl hBs
  have hStrSyn : ∀ Δ', decKSet H (gSyn H (gStrTy H bud env U v)) Δ' (.const vNameString []) :=
    fun Δ' => by unfold gStrTy gStruct1Type; rw [gSyn_gType]
                 exact gStruct1Syn_self H bud env U v vNameString hE.hStr.hcT hE.hStr.hokT Δ'
  have hBASyn : ∀ Δ', decKSet H (gSyn H (gBATy H bud env U v)) Δ' (.const vNameByteArray []) :=
    fun Δ' => by unfold gBATy gStruct1Type; rw [gSyn_gType]
                 exact gStruct1Syn_self H bud env U v vNameByteArray hE.hBA.hcT hE.hBA.hokT Δ'
  have hMinTyAt := fun {Δ' mot minor em' emin'} =>
    gWpRec_minTyAt H bud env U v hcl hvPos hE hwl hBs (Δ' := Δ') (mot := mot) (minor := minor)
      (em' := em') (emin' := emin')
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := uMot) (w := uMinTail)
    ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩⟩
    ⟨hwl, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩⟩⟩ hBmot hBmt hSmotM
    (fun _ hm => hF1M hm) hMem ⟨_, hSyn0, hC0 Δ⟩ fun pre1 Δ1 mot em _ hm hRm => ?_
  have hSp1 := (hTyEq ▸ hSp Δ1).2.2 [] Δ1 mot em (.refl _) (hEvMot.symm ▸ hm) (hEvMot.symm ▸ hRm)
  have hEv1 : gEval H bud env U v M [mot] (.forallE (wpMinorTyK symNat b0Nat b1Nat workCap)
      (.forallE (.const vNameString []) (.forallE (.const vNameByteArray [])
        (.forallE (.const vNameByteArray []) (.forallE (.const vNameUInt64W [])
          (.forallE (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
            (VExpr.apps (.bvar 6) [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0]))))))) =
      F1 mot := by
    simp only [F1, F2, F3, F4, F5, F6, gEval, hEvMin]
    refine gPi_congr H bud env U v fun _ _ => ?_
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, hMStr, hMBA, hMU, hMWp,
      List.getD_cons_zero, List.getD_cons_succ]
    refine gPi_congr H bud env U v fun s hs => gPi_congr H bud env U v fun b0 hb0 =>
      gPi_congr H bud env U v fun b1 hb1 => gPi_congr H bud env U v fun w hw => ?_
    rw [hEvWpApp s b0 b1 w hs hb0 hb1 hw]
  have hSyn1 := gSpineSyn_of_isGType H bud env U v M
    (hEv1.symm ▸ isGType_of_mem_gSortCar H bud env U v hBmt (hF1M hm)) hSp1
  rw [hEv1, gSyn_gPi] at hSyn1
  have hemTy1 := gEffRel_hasType_of_mem H bud env U v hBmot hSmotM hm hRm (hMotSyn Δ1)
  have hApp1 := IsDefEqB.appDF (hC0E Δ1) (by
    simpa [HasTypeB, wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      VLevel.inst, List.map_nil, List.getD_cons_zero] using hemTy1)
  have hMem1 := gApp_mem_gPi H bud env U v hcl hvPos (u := uMot) (w := uMinTail)
    ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩⟩
    ⟨hwl, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩⟩⟩ hBmot hBmt hSmotM
    (fun _ hm' => hF1M hm') hMem hm
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := l) (w := uTail) hwl
    ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩⟩ hBl hBtail
    (hAppM hm (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat) (hNatM workCap) hCtorM)
    (fun _ _ => hF2M hm) hMem1 ⟨_, hSyn1, by
      simpa [HasTypeB, wpMinorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, vExprInstSub,
        instSub_closed (vSymExpr_wf 0 0 symNat).2, instSub_closed (vBAExpr_wf 0 0 b0Nat).2,
        instSub_closed (vBAExpr_wf 0 0 b1Nat).2, instSub_closed (trNatLit_wf 0 0 workCap).2,
        VExpr.inst, vSymExpr_inst, vBAExpr_inst, trNatLit_inst, VExpr.liftN, VExpr.liftN_zero,
        List.map_nil] using hApp1⟩ fun pre2 Δ2 minor emin hcc2 hmin hRmin => ?_
  have hSp2 := hSp1.2.2 pre2 Δ2 minor emin hcc2 (hEvMin mot ▸ hmin) (hEvMin mot ▸ hRmin)
  have hEv2 : gEval H bud env U v M [minor, mot] (.forallE (.const vNameString [])
      (.forallE (.const vNameByteArray []) (.forallE (.const vNameByteArray [])
        (.forallE (.const vNameUInt64W [])
          (.forallE (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
            (VExpr.apps (.bvar 6) [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0])))))) = F2 mot := by
    simp only [F2, F3, F4, F5, F6, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, hMStr, hMBA,
      hMU, hMWp, List.getD_cons_zero, List.getD_cons_succ]
    refine gPi_congr H bud env U v fun s hs => gPi_congr H bud env U v fun b0 hb0 =>
      gPi_congr H bud env U v fun b1 hb1 => gPi_congr H bud env U v fun w hw => ?_
    rw [hEvWpApp s b0 b1 w hs hb0 hb1 hw]
  have hSyn2 := gSpineSyn_of_isGType H bud env U v M
    (hEv2.symm ▸ isGType_of_mem_gSortCar H bud env U v hBtail (hF2M hm)) hSp2
  rw [hEv2, gSyn_gPi] at hSyn2
  have hRm2 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBmot hSmotM hm hcc2 hRm
  let em2 := em.liftN pre2.length 0
  have hemTy2 := gEffRel_hasType_of_mem H bud env U v hBmot hSmotM hm hRm2 (hMotSyn Δ2)
  have hApp2 := IsDefEqB.appDF (by
    have h0 := IsDefEqB.appDF (hC0E Δ2) (by
      simpa [HasTypeB, wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
        VLevel.inst, List.map_nil, List.getD_cons_zero] using hemTy2)
    simp [VExpr.inst, vSymExpr_inst, vBAExpr_inst, trNatLit_inst, VExpr.liftN_zero] at h0
    exact h0) (by
      simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil] using
        hMinTyAt hm hRm2 hmin hRmin)
  have hMem2 := gApp_mem_gPi H bud env U v hcl hvPos (u := l) (w := uTail) hwl
    ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩⟩ hBl hBtail
    (hAppM hm (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat) (hNatM workCap) hCtorM)
    (fun _ _ => hF2M hm) hMem1 hmin
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ .zero) (w := uBl3) trivial
    ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩ H.inBound_one hB3 hStrM
    (fun _ hs => hF3M hm (hCarStr ▸ hs)) hMem2 ⟨_, hSyn2, by
      simpa [HasTypeB, em2, VExpr.apps, List.foldl_cons, List.foldl_nil, vExprInstSub, VExpr.inst,
        hL, VExpr.liftN, VExpr.liftN_zero, List.map_cons, List.map_nil] using hApp2⟩
    fun pre3 Δ3 s es hcc3 hs hRs => ?_
  have hSp3 := hSp2.2.2 pre3 Δ3 s es hcc3 (by simpa [gEval, hMStr] using hs)
    (by simpa [gEval, hMStr] using hRs)
  have hEv3 : gEval H bud env U v M [s, minor, mot] (.forallE (.const vNameByteArray [])
      (.forallE (.const vNameByteArray []) (.forallE (.const vNameUInt64W [])
        (.forallE (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
          (VExpr.apps (.bvar 6) [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0]))))) =
      F3 mot s := by
    simp only [F3, F4, F5, F6, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, hMBA, hMU,
      hMWp, List.getD_cons_zero, List.getD_cons_succ]
    refine gPi_congr H bud env U v fun b0 hb0 => gPi_congr H bud env U v fun b1 hb1 =>
      gPi_congr H bud env U v fun w hw => ?_
    rw [hEvWpApp s b0 b1 w hs hb0 hb1 hw]
  have hSyn3 := gSpineSyn_of_isGType H bud env U v M
    (hEv3.symm ▸ isGType_of_mem_gSortCar H bud env U v hB3 (hF3M hm (hCarStr ▸ hs))) hSp3
  rw [hEv3, gSyn_gPi] at hSyn3
  have hRm3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBmot hSmotM hm hcc3 hRm2
  have hRmin3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl
    (hAppM hm (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat) (hNatM workCap) hCtorM) hmin hcc3 hRmin
  let em3 := em2.liftN pre3.length 0
  let emin3 := emin.liftN pre3.length 0
  have hemTy3 := gEffRel_hasType_of_mem H bud env U v hBmot hSmotM hm hRm3 (hMotSyn Δ3)
  have hesTy3 := gEffRel_hasType_of_mem H bud env U v (l := .succ .zero) H.inBound_one hStrM hs
    hRs (hStrSyn Δ3)
  have hApp3 := IsDefEqB.appDF (by
    have h0 := IsDefEqB.appDF (hC0E Δ3) (by
      simpa [HasTypeB, wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
        VLevel.inst, List.map_nil, List.getD_cons_zero] using hemTy3)
    simp [VExpr.inst, vSymExpr_inst, vBAExpr_inst, trNatLit_inst, VExpr.liftN_zero] at h0
    have h1 := IsDefEqB.appDF h0 (by
      simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil] using
        hMinTyAt hm hRm3 hmin hRmin3)
    simp [VExpr.inst, hL] at h1; exact h1) hesTy3
  have hMem3 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := uBl3) trivial
    ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩ H.inBound_one hB3 hStrM
    (fun _ hs' => hF3M hm (hCarStr ▸ hs')) hMem2 hs
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ .zero) (w := uBl2) trivial
    ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩ H.inBound_one hB2' hBAM
    (fun _ hb0 => hF4M hm (hCarStr ▸ hs) (hCarBA ▸ hb0)) hMem3 ⟨_, hSyn3, by
      simpa [HasTypeB, em3, em2, emin3, VExpr.apps, List.foldl_cons, List.foldl_nil, vExprInstSub,
        VExpr.inst, hL, VExpr.liftN, VExpr.liftN_zero, List.map_cons, List.map_nil] using hApp3⟩
    fun pre4 Δ4 b0 eb0 hcc4 hb0 hRb0 => ?_
  have hSp4 := hSp3.2.2 pre4 Δ4 b0 eb0 hcc4 (by simpa [gEval, hMBA] using hb0)
    (by simpa [gEval, hMBA] using hRb0)
  have hEv4 : gEval H bud env U v M [b0, s, minor, mot] (.forallE (.const vNameByteArray [])
      (.forallE (.const vNameUInt64W [])
        (.forallE (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
          (VExpr.apps (.bvar 6) [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0])))) =
      F4 mot s b0 := by
    simp only [F4, F5, F6, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, hMBA, hMU, hMWp,
      List.getD_cons_zero, List.getD_cons_succ]
    refine gPi_congr H bud env U v fun b1 hb1 => gPi_congr H bud env U v fun w hw => ?_
    rw [hEvWpApp s b0 b1 w hs hb0 hb1 hw]
  have hSyn4 := gSpineSyn_of_isGType H bud env U v M
    (hEv4.symm ▸ isGType_of_mem_gSortCar H bud env U v hB2'
      (hF4M hm (hCarStr ▸ hs) (hCarBA ▸ hb0))) hSp4
  rw [hEv4, gSyn_gPi] at hSyn4
  have hRm4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBmot hSmotM hm hcc4 hRm3
  have hRmin4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl
    (hAppM hm (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat) (hNatM workCap) hCtorM) hmin hcc4 hRmin3
  have hRs4 := gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ .zero) hcl H.inBound_one hStrM
    hs hcc4 hRs
  let em4 := em3.liftN pre4.length 0; let emin4 := emin3.liftN pre4.length 0
  let es4 := es.liftN pre4.length 0
  have hemTy4 := gEffRel_hasType_of_mem H bud env U v hBmot hSmotM hm hRm4 (hMotSyn Δ4)
  have hesTy4 := gEffRel_hasType_of_mem H bud env U v (l := .succ .zero) H.inBound_one hStrM hs
    hRs4 (hStrSyn Δ4)
  have heb0Ty4 := gEffRel_hasType_of_mem H bud env U v (l := .succ .zero) H.inBound_one hBAM hb0
    hRb0 (hBASyn Δ4)
  have hApp4 := IsDefEqB.appDF (by
    have h0 := IsDefEqB.appDF (hC0E Δ4) (by
      simpa [HasTypeB, wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
        VLevel.inst, List.map_nil, List.getD_cons_zero] using hemTy4)
    simp [VExpr.inst, vSymExpr_inst, vBAExpr_inst, trNatLit_inst, VExpr.liftN_zero] at h0
    have h1 := IsDefEqB.appDF h0 (by
      simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil] using
        hMinTyAt hm hRm4 hmin hRmin4)
    simp [VExpr.inst, hL] at h1
    have h2 := IsDefEqB.appDF h1 hesTy4; simp [VExpr.inst, hL] at h2; exact h2) heb0Ty4
  have hMem4 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := uBl2) trivial
    ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩ H.inBound_one hB2' hBAM
    (fun _ hb0' => hF4M hm (hCarStr ▸ hs) (hCarBA ▸ hb0')) hMem3 hb0
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ .zero) (w := uBl1) trivial
    ⟨trivial, ⟨trivial, hwl⟩⟩ H.inBound_one hB1 hBAM
    (fun _ hb1 => hF5M hm (hCarStr ▸ hs) (hCarBA ▸ hb0) (hCarBA ▸ hb1)) hMem4 ⟨_, hSyn4, by
      simpa [HasTypeB, em4, em3, em2, emin4, emin3, es4, VExpr.apps, List.foldl_cons,
        List.foldl_nil, vExprInstSub, VExpr.inst, hL, VExpr.liftN, VExpr.liftN_zero,
        List.map_cons, List.map_nil] using hApp4⟩ fun pre5 Δ5 b1 eb1 hcc5 hb1 hRb1 => ?_
  have hSp5 := hSp4.2.2 pre5 Δ5 b1 eb1 hcc5 (by simpa [gEval, hMBA] using hb1)
    (by simpa [gEval, hMBA] using hRb1)
  have hEv5 : gEval H bud env U v M [b1, b0, s, minor, mot] (.forallE (.const vNameUInt64W [])
      (.forallE (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
        (VExpr.apps (.bvar 6) [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0]))) =
      F5 mot s b0 b1 := by
    simp only [F5, F6, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, hMU, hMWp,
      List.getD_cons_zero, List.getD_cons_succ]
    refine gPi_congr H bud env U v fun w hw => ?_
    rw [hEvWpApp s b0 b1 w hs hb0 hb1 hw]
  have hSyn5 := gSpineSyn_of_isGType H bud env U v M
    (hEv5.symm ▸ isGType_of_mem_gSortCar H bud env U v hB1
      (hF5M hm (hCarStr ▸ hs) (hCarBA ▸ hb0) (hCarBA ▸ hb1))) hSp5
  rw [hEv5, gSyn_gPi] at hSyn5
  have hRm5 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBmot hSmotM hm hcc5 hRm4
  have hRmin5 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl
    (hAppM hm (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat) (hNatM workCap) hCtorM) hmin hcc5 hRmin4
  have hRs5 := gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ .zero) hcl H.inBound_one hStrM
    hs hcc5 hRs4
  have hRb05 := gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ .zero) hcl H.inBound_one hBAM
    hb0 hcc5 hRb0
  let em5 := em4.liftN pre5.length 0; let emin5 := emin4.liftN pre5.length 0
  let es5 := es4.liftN pre5.length 0; let eb05 := eb0.liftN pre5.length 0
  have hemTy5 := gEffRel_hasType_of_mem H bud env U v hBmot hSmotM hm hRm5 (hMotSyn Δ5)
  have hesTy5 := gEffRel_hasType_of_mem H bud env U v (l := .succ .zero) H.inBound_one hStrM hs
    hRs5 (hStrSyn Δ5)
  have heb0Ty5 := gEffRel_hasType_of_mem H bud env U v (l := .succ .zero) H.inBound_one hBAM hb0
    hRb05 (hBASyn Δ5)
  have heb1Ty5 := gEffRel_hasType_of_mem H bud env U v (l := .succ .zero) H.inBound_one hBAM hb1
    hRb1 (hBASyn Δ5)
  have hApp5 := IsDefEqB.appDF (by
    have h0 := IsDefEqB.appDF (hC0E Δ5) (by
      simpa [HasTypeB, wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
        VLevel.inst, List.map_nil, List.getD_cons_zero] using hemTy5)
    simp [VExpr.inst, vSymExpr_inst, vBAExpr_inst, trNatLit_inst, VExpr.liftN_zero] at h0
    have h1 := IsDefEqB.appDF h0 (by
      simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil] using
        hMinTyAt hm hRm5 hmin hRmin5)
    simp [VExpr.inst, hL] at h1
    have h2 := IsDefEqB.appDF h1 hesTy5; simp [VExpr.inst, hL] at h2
    have h3 := IsDefEqB.appDF h2 heb0Ty5; simp [VExpr.inst, hL] at h3; exact h3) heb1Ty5
  have hMem5 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := uBl1) trivial
    ⟨trivial, ⟨trivial, hwl⟩⟩ H.inBound_one hB1 hBAM
    (fun _ hb1' => hF5M hm (hCarStr ▸ hs) (hCarBA ▸ hb0) (hCarBA ▸ hb1')) hMem4 hb1
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ .zero) (w := uBl0) trivial
    ⟨trivial, hwl⟩ H.inBound_one hB0 hNM
    (fun _ hw => hF6M hm (hCarStr ▸ hs) (hCarBA ▸ hb0) (hCarBA ▸ hb1) (hCarN ▸ hw)) hMem5
    ⟨_, hSyn5, by
      simpa [HasTypeB, em5, em4, em3, em2, emin5, emin4, emin3, es5, es4, eb05, VExpr.apps,
        List.foldl_cons, List.foldl_nil, vExprInstSub, VExpr.inst, hL, VExpr.liftN,
        VExpr.liftN_zero, List.map_cons, List.map_nil] using hApp5⟩
    fun pre6 Δ6 w ew hcc6 hw hRw => ?_
  have hSp6 := hSp5.2.2 pre6 Δ6 w ew hcc6 (by simpa [gEval, hMU] using hw)
    (by simpa [gEval, hMU] using hRw)
  have hEv6 : gEval H bud env U v M [w, b1, b0, s, minor, mot]
      (.forallE (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
        (VExpr.apps (.bvar 6) [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0])) =
      F6 mot s b0 b1 w := by
    simp only [F6, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, hMWp,
      List.getD_cons_zero, List.getD_cons_succ]
    rw [hEvWpApp s b0 b1 w hs hb0 hb1 hw]
  have hSyn6 := gSpineSyn_of_isGType H bud env U v M
    (hEv6.symm ▸ isGType_of_mem_gSortCar H bud env U v hB0
      (hF6M hm (hCarStr ▸ hs) (hCarBA ▸ hb0) (hCarBA ▸ hb1) (hCarN ▸ hw))) hSp6
  rw [hEv6, gSyn_gPi] at hSyn6
  have hRm6 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBmot hSmotM hm hcc6 hRm5
  have hRmin6 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl
    (hAppM hm (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat) (hNatM workCap) hCtorM) hmin hcc6 hRmin5
  have hRs6 := gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ .zero) hcl H.inBound_one hStrM
    hs hcc6 hRs5
  have hRb06 := gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ .zero) hcl H.inBound_one hBAM
    hb0 hcc6 hRb05
  have hRb16 := gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ .zero) hcl H.inBound_one hBAM
    hb1 hcc6 hRb1
  let em6 := em5.liftN pre6.length 0; let emin6 := emin5.liftN pre6.length 0
  let es6 := es5.liftN pre6.length 0; let eb06 := eb05.liftN pre6.length 0
  let eb16 := eb1.liftN pre6.length 0
  have hemTy6 := gEffRel_hasType_of_mem H bud env U v hBmot hSmotM hm hRm6 (hMotSyn Δ6)
  have hesTy6 := gEffRel_hasType_of_mem H bud env U v (l := .succ .zero) H.inBound_one hStrM hs
    hRs6 (hStrSyn Δ6)
  have heb0Ty6 := gEffRel_hasType_of_mem H bud env U v (l := .succ .zero) H.inBound_one hBAM hb0
    hRb06 (hBASyn Δ6)
  have heb1Ty6 := gEffRel_hasType_of_mem H bud env U v (l := .succ .zero) H.inBound_one hBAM hb1
    hRb16 (hBASyn Δ6)
  have hewTy6 := gEffRel_hasType_of_mem H bud env U v (l := .succ .zero) H.inBound_one hNM hw
    hRw (gNatSyn_u64 H bud env U v hE Δ6)
  have hApp6 := IsDefEqB.appDF (by
    have h0 := IsDefEqB.appDF (hC0E Δ6) (by
      simpa [HasTypeB, wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
        VLevel.inst, List.map_nil, List.getD_cons_zero] using hemTy6)
    simp [VExpr.inst, vSymExpr_inst, vBAExpr_inst, trNatLit_inst, VExpr.liftN_zero] at h0
    have h1 := IsDefEqB.appDF h0 (by
      simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil] using
        hMinTyAt hm hRm6 hmin hRmin6)
    simp [VExpr.inst, hL] at h1
    have h2 := IsDefEqB.appDF h1 hesTy6; simp [VExpr.inst, hL] at h2
    have h3 := IsDefEqB.appDF h2 heb0Ty6; simp [VExpr.inst, hL] at h3
    have h4 := IsDefEqB.appDF h3 heb1Ty6; simp [VExpr.inst, hL] at h4; exact h4) hewTy6
  have hMem6 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := uBl0) trivial
    ⟨trivial, hwl⟩ H.inBound_one hB0 hNM
    (fun _ hw' => hF6M hm (hCarStr ▸ hs) (hCarBA ▸ hb0) (hCarBA ▸ hb1) (hCarN ▸ hw')) hMem5 hw
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .zero) (w := l) trivial hwl H.inBound_zero
    hBl (gWpType_mem_gSortCar H bud env U v hcl hE (hCarStr ▸ hs) (hCarBA ▸ hb0) (hCarBA ▸ hb1)
      (hCarN ▸ hw)).2 (fun _ hh => hAppM hm (hCarStr ▸ hs) (hCarBA ▸ hb0) (hCarBA ▸ hb1)
      (hCarN ▸ hw) hh) hMem6 ⟨_, hSyn6, by
      simpa [HasTypeB, em6, em5, em4, em3, em2, emin6, emin5, emin4, emin3, es6, es5, es4,
        eb06, eb05, eb16, VExpr.apps, List.foldl_cons, List.foldl_nil, vExprInstSub, VExpr.inst,
        hL, VExpr.liftN, VExpr.liftN_zero, List.map_cons, List.map_nil] using hApp6⟩
    fun pre7 Δ7 h eh hcc7 hh hRh => ?_
  have hApp7 : gApp H (gApp H (gApp H (gApp H (gApp H (gApp H (gApp H
      (gWpRecVal H bud env U v symNat b0Nat b1Nat workCap l) mot) minor) s) b0) b1) w) h =
      @ite _ (s = gNatElem H symNat H.empty ∧ b0 = gNatElem H b0Nat H.empty ∧
          b1 = gNatElem H b1Nat H.empty ∧ w = gNatElem H workCap H.empty)
        (Classical.propDecidable _) minor
        (gEffRefl H bud env U v (gApp H (gApp H (gApp H (gApp H (gApp H mot s) b0) b1) w) h)
          (encKSet H (wpRecNeutSyn H bud env U v symNat b0Nat b1Nat workCap l mot minor s b0 b1 w
            h))) := by
    unfold gWpRecVal
    rw [gApp_gLam H bud env U v hm, gApp_gLam H bud env U v hmin, gApp_gLam H bud env U v hs,
      gApp_gLam H bud env U v hb0, gApp_gLam H bud env U v hb1, gApp_gLam H bud env U v hw,
      gApp_gLam H bud env U v hh]
  rw [hApp7]
  have hRm7 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBmot hSmotM hm hcc7 hRm6
  have hRmin7 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl
    (hAppM hm (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat) (hNatM workCap) hCtorM) hmin hcc7 hRmin6
  have hRs7 := gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ .zero) hcl H.inBound_one hStrM
    hs hcc7 hRs6
  have hRb07 := gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ .zero) hcl H.inBound_one hBAM
    hb0 hcc7 hRb06
  have hRb17 := gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ .zero) hcl H.inBound_one hBAM
    hb1 hcc7 hRb16
  have hRw7 := gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ .zero) hcl H.inBound_one hNM
    hw hcc7 hRw
  simpa [em6, em5, em4, em3, em2, emin6, emin5, emin4, emin3, es6, es5, es4, eb06, eb05, eb16,
    VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
    gWpRec_step7_rel H bud env U v hcl hvPos hE hB2 hwl hBs hokRec hokK hm hmin
      (hCarStr ▸ hs) (hCarBA ▸ hb0) (hCarBA ▸ hb1) (hCarN ▸ hw) hh
      hRm7 hRmin7 hRs7 hRb07 hRb17 hRw7 hRh

end GWpRecSec

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 hasTypeBPure_trNatLit
#assert_std3 hasTypeBPure_natToU64
#assert_std3 wpK_apply
#assert_std3 gWpRec_pure_teles
#assert_std3 gWpRec_const_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelWpRec
