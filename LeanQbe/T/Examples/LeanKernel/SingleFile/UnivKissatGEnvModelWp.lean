/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelEqRec
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Glued 4-Index `NativeBinWp` Type, Ctor, & Eliminator Value
(`SingleFile/UnivKissatGEnvModelWp`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) glued semantic foundation for the
4-index Prop K-target inductive `NativeBinWp : String → ByteArray → ByteArray → UInt64 → Prop`:

1. **`gWpType` via `gPropType`**: encodes `(vNameNativeBinWp, s, b0, b1, w)` in `gWpTagP`,
   yielding `gWpType_tag_inj` (for `ind_inj` on `NativeBinWp`) and pairwise disjointness from
   `gSort`, `gPi`, `gFalseType`, `gEqType`, `gNatType`, and `gStruct1Type`!
2. **Symbolic literal `gEffRel` helpers** (`hasTypeB_trNatLit`, `gEffRel_trNatLit`,
   `gEffRel_struct1Lit`) — universal in `n : Nat` (zero big-`Nat` unfolding!).
3. **`gWpVal`, `gWp_const_ok`, `gWpCtor_const_ok`, `gWp_mot_aux`, `gWpRec_app_isDefEqB`,
   `gWpRecVal`, `gWpRecVal_congr`** (companion `UnivKissatGEnvModelWpRec` finishes `wpK_apply`,
   `gWpRec_const_ok`, `gWp_iota_defeq_ok`, `gWp_k_defeq_ok`, `evalNativeBinRc`, `bvSolveRc`,
   and `kissat_unsat_ok`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelWp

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

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissatGEnvModelWp leaked arch imports: {arch.toList}"

public section

/-- Bundled environment/budget witnesses for `NativeBinWp` and its 4 index types. -/
structure GWpEnv (bud : VBudget) (env : Spec.VEnv) (symNat b0Nat b1Nat workCap : Nat) : Prop where
  hStr : GStruct1Env bud env vNameString vNameStringMk
  hBA : GStruct1Env bud env vNameByteArray vNameByteArrayMk
  hcZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩
  hokZ : bud.okConst vNameNatZero []
  hcU : env.constants vNameUInt64W = some ⟨0, .sort (.succ .zero)⟩
  hdU : env.defeqs vUInt64DfW
  hokU : bud.okConst vNameUInt64W []
  hokDU : bud.okDefEq vUInt64DfW []
  hcWp : env.constants vNameNativeBinWp = some ⟨0, wpIndTyK⟩
  hcCtor : env.constants vNameNativeBinWpCtor = some ⟨0, wpCtorTyK symNat b0Nat b1Nat workCap⟩
  hcRec : env.constants vNameNativeBinWp.mkRec = some ⟨1, wpRecTyK symNat b0Nat b1Nat workCap⟩
  hdIota : env.defeqs (wpIotaDfK symNat b0Nat b1Nat workCap)
  hdK : env.defeqs (wpKDfK symNat b0Nat b1Nat workCap)
  hokWp : bud.okConst vNameNativeBinWp []
  hokCtor : bud.okConst vNameNativeBinWpCtor []

section GWpSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

/-- Concrete semantic abbreviations for `String` (tag 5) and `ByteArray` (tag 6). -/
noncomputable abbrev gStrTy : H.Val :=
  gStruct1Type H bud env U v 5 vNameString

noncomputable abbrev gBATy : H.Val :=
  gStruct1Type H bud env U v 6 vNameByteArray

/-! ## 1. Symbolic Literal Typing & `gEffRel` (`trNatLit`, `vSymExpr`, `vBAExpr`) -/

theorem hasTypeB_trNatLit {symNat b0Nat b1Nat workCap : Nat}
    (hE : GWpEnv bud env symNat b0Nat b1Nat workCap) (Δ : List VExpr) :
    ∀ n : Nat, HasTypeB InBound bud env U v Δ (trNatLit n) (.const vNameNat [])
  | 0 => .constDF hE.hcZ rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hokZ
  | n + 1 => by
    have hS : HasTypeB InBound bud env U v Δ (.const vNameNatSucc [])
        (.forallE (.const vNameNat []) (.const vNameNat [])) :=
      .constDF hE.hStr.hcS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hStr.hokS
    simpa [HasTypeB, trNatLit, vNatSucc, VExpr.inst] using
      IsDefEqB.appDF hS (hasTypeB_trNatLit hE Δ n)

theorem gEffRel_trNatLit (hcl : env.Closed) {symNat b0Nat b1Nat workCap : Nat}
    (hE : GWpEnv bud env symNat b0Nat b1Nat workCap) (Δ : List VExpr) (n : Nat) :
    gEffRel H bud env U v (gNatType H bud env U v) (gNatElem H n H.empty) Δ (trNatLit n) :=
  (gEffRel_gNatElem_empty_iff H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN
    hE.hStr.hokS).mpr (hasTypeB_trNatLit bud env U v hE Δ n)

include H in
theorem gEffRel_struct1Lit (hcl : env.Closed) {symNat b0Nat b1Nat workCap : Nat}
    (hE : GWpEnv bud env symNat b0Nat b1Nat workCap) {tagN : Nat} {tyNm ctorNm : VName}
    (hS : GStruct1Env bud env tyNm ctorNm) (Δ : List VExpr) (n : Nat) :
    gEffRel H bud env U v (gStruct1Type H bud env U v tagN tyNm) (gNatElem H n H.empty) Δ
      (.app (.const ctorNm []) (trNatLit n)) := by
  have hx : H.mem (gNatElem H n H.empty) (gNatCar H bud env U v) :=
    (mem_gNatCar_iff H bud env U v).mpr
      ⟨n, H.empty, (mem_gNatBaseCar_iff H bud env U v).mpr (Or.inl rfl), rfl⟩
  rw [gEffRel_gStruct1Type_iff H bud env U v tagN tyNm ctorNm hcl hS hx]
  have hn := hasTypeB_trNatLit (InBound := InBound) bud env U v hE Δ n
  have hC : HasTypeB InBound bud env U v Δ (.const ctorNm [])
      (.forallE (.const vNameNat []) (.const tyNm [])) :=
    .constDF hS.hcC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hS.hokC
  refine ⟨by simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hC hn, ?_⟩
  rw [gEffRel_gNatElem_empty_iff H bud env U v hcl hS.hcN hS.hcS hS.hokN hS.hokS]
  exact struct1_projRed_apply H bud env U v tyNm ctorNm hS hn

theorem gNatSyn_u64 {symNat b0Nat b1Nat workCap : Nat}
    (hE : GWpEnv bud env symNat b0Nat b1Nat workCap) (Δ : List VExpr) :
    decKSet H (gSyn H (gNatType H bud env U v)) Δ (.const vNameUInt64W []) := by
  unfold gNatType; rw [gSyn_gType]; unfold gNatSyn; rw [decKSet_encKSet]
  exact .base ⟨.succ .zero, trivial, VLevel.equiv_refl _,
    by simpa [vUInt64DfW, VExpr.instL, VLevel.inst] using
      IsDefEqB.extra (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v) (Γ := Δ)
        (ls := []) hE.hdU rfl (fun _ h => nomatch h) hE.hokDU⟩

/-! ## 2. Glued `NativeBinWp s b0 b1 w` Type (`gWpType`) & Injectivity / Disjointness -/

@[expose] def gWpTagP (s b0 b1 w : H.Val) (Δ : List VExpr) (e : VExpr) : Prop :=
  (Δ = [] ∧ e = .const vNameNativeBinWp []) ∨
  (∃ Δ0, Δ = .bvar 0 :: Δ0 ∧ gEffRel H bud env U v (gStrTy H bud env U v) s Δ0 e) ∨
  (∃ Δ0, Δ = .bvar 1 :: Δ0 ∧ gEffRel H bud env U v (gBATy H bud env U v) b0 Δ0 e) ∨
  (∃ Δ0, Δ = .bvar 2 :: Δ0 ∧ gEffRel H bud env U v (gBATy H bud env U v) b1 Δ0 e) ∨
  (∃ Δ0, Δ = .bvar 3 :: Δ0 ∧ gEffRel H bud env U v (gNatType H bud env U v) w Δ0 e)

@[expose] def gWpSynP (s b0 b1 w : H.Val) (Δ : List VExpr) (T : VExpr) : Prop :=
  ∃ es eb0 eb1 ew,
    gEffRel H bud env U v (gStrTy H bud env U v) s Δ es ∧
    gEffRel H bud env U v (gBATy H bud env U v) b0 Δ eb0 ∧
    gEffRel H bud env U v (gBATy H bud env U v) b1 Δ eb1 ∧
    gEffRel H bud env U v (gNatType H bud env U v) w Δ ew ∧
    TyEqGen InBound bud env U v .zero Δ T
      (VExpr.apps (.const vNameNativeBinWp []) [es, eb0, eb1, ew])

@[expose] noncomputable def gWpType (s b0 b1 w : H.Val) : H.Val :=
  gPropType H bud env U v (gWpTagP H bud env U v s b0 b1 w) (gWpSynP H bud env U v s b0 b1 w)

theorem gWpType_ne_gFalseType (s b0 b1 w : H.Val) :
    gWpType H bud env U v s b0 b1 w ≠ gFalseType H bud env U v := fun h => by
  have h1 := (gPropType_tag_inj H bud env U v h [] (.const vNameNativeBinWp [])).mp
    (Or.inl ⟨rfl, rfl⟩)
  injection h1.2 with hNm _; injection hNm with _ h''
  exact (by decide : "NativeBinWp" ≠ "False") (String.toUTF8_toList_inj h'')

theorem gWpType_ne_gEqType (s b0 b1 w : H.Val) (l : VLevel) (A a b : H.Val) :
    gWpType H bud env U v s b0 b1 w ≠ gEqType H bud env U v l A a b := fun h => by
  rcases (gPropType_tag_inj H bud env U v h [] (.const vNameNativeBinWp [])).mp
      (Or.inl ⟨rfl, rfl⟩) with ⟨_, hC⟩ | ⟨_, _, hS, _⟩ | ⟨_, hN, _⟩ | ⟨_, hN, _⟩ | ⟨_, hN, _⟩
  · injection hC with hNm _; injection hNm with _ h''
    exact (by decide : "NativeBinWp" ≠ "Eq") (String.toUTF8_toList_inj h'')
  · cases hS
  · cases hN
  · cases hN
  · cases hN

theorem gWpType_tag_inj {s1 b01 b11 w1 s2 b02 b12 w2 : H.Val}
    (h : gWpType H bud env U v s1 b01 b11 w1 = gWpType H bud env U v s2 b02 b12 w2) :
    (∀ Δ e, gEffRel H bud env U v (gStrTy H bud env U v) s1 Δ e ↔
      gEffRel H bud env U v (gStrTy H bud env U v) s2 Δ e) ∧
    (∀ Δ e, gEffRel H bud env U v (gBATy H bud env U v) b01 Δ e ↔
      gEffRel H bud env U v (gBATy H bud env U v) b02 Δ e) ∧
    (∀ Δ e, gEffRel H bud env U v (gBATy H bud env U v) b11 Δ e ↔
      gEffRel H bud env U v (gBATy H bud env U v) b12 Δ e) ∧
    (∀ Δ e, gEffRel H bud env U v (gNatType H bud env U v) w1 Δ e ↔
      gEffRel H bud env U v (gNatType H bud env U v) w2 Δ e) := by
  have hT := gPropType_tag_inj H bud env U v h
  refine ⟨fun Δ e => ⟨fun h1 => ?_, fun h1 => ?_⟩, fun Δ e => ⟨fun h1 => ?_, fun h1 => ?_⟩,
    fun Δ e => ⟨fun h1 => ?_, fun h1 => ?_⟩, fun Δ e => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · rcases (hT (.bvar 0 :: Δ) e).mp (Or.inr (Or.inl ⟨Δ, rfl, h1⟩)) with
      ⟨hN, _⟩ | ⟨_, hC, h2⟩ | ⟨_, hC, _⟩ | ⟨_, hC, _⟩ | ⟨_, hC, _⟩
    · cases hN
    · injection hC with _ hD; subst hD; exact h2
    · injection hC with h0; cases h0
    · injection hC with h0; cases h0
    · injection hC with h0; cases h0
  · rcases (hT (.bvar 0 :: Δ) e).mpr (Or.inr (Or.inl ⟨Δ, rfl, h1⟩)) with
      ⟨hN, _⟩ | ⟨_, hC, h2⟩ | ⟨_, hC, _⟩ | ⟨_, hC, _⟩ | ⟨_, hC, _⟩
    · cases hN
    · injection hC with _ hD; subst hD; exact h2
    · injection hC with h0; cases h0
    · injection hC with h0; cases h0
    · injection hC with h0; cases h0
  · rcases (hT (.bvar 1 :: Δ) e).mp (Or.inr (Or.inr (Or.inl ⟨Δ, rfl, h1⟩))) with
      ⟨hN, _⟩ | ⟨_, hC, _⟩ | ⟨_, hC, h2⟩ | ⟨_, hC, _⟩ | ⟨_, hC, _⟩
    · cases hN
    · injection hC with h0; cases h0
    · injection hC with _ hD; subst hD; exact h2
    · injection hC with h0; cases h0
    · injection hC with h0; cases h0
  · rcases (hT (.bvar 1 :: Δ) e).mpr (Or.inr (Or.inr (Or.inl ⟨Δ, rfl, h1⟩))) with
      ⟨hN, _⟩ | ⟨_, hC, _⟩ | ⟨_, hC, h2⟩ | ⟨_, hC, _⟩ | ⟨_, hC, _⟩
    · cases hN
    · injection hC with h0; cases h0
    · injection hC with _ hD; subst hD; exact h2
    · injection hC with h0; cases h0
    · injection hC with h0; cases h0
  · rcases (hT (.bvar 2 :: Δ) e).mp (Or.inr (Or.inr (Or.inr (Or.inl ⟨Δ, rfl, h1⟩)))) with
      ⟨hN, _⟩ | ⟨_, hC, _⟩ | ⟨_, hC, _⟩ | ⟨_, hC, h2⟩ | ⟨_, hC, _⟩
    · cases hN
    · injection hC with h0; cases h0
    · injection hC with h0; cases h0
    · injection hC with _ hD; subst hD; exact h2
    · injection hC with h0; cases h0
  · rcases (hT (.bvar 2 :: Δ) e).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Δ, rfl, h1⟩)))) with
      ⟨hN, _⟩ | ⟨_, hC, _⟩ | ⟨_, hC, _⟩ | ⟨_, hC, h2⟩ | ⟨_, hC, _⟩
    · cases hN
    · injection hC with h0; cases h0
    · injection hC with h0; cases h0
    · injection hC with _ hD; subst hD; exact h2
    · injection hC with h0; cases h0
  · rcases (hT (.bvar 3 :: Δ) e).mp (Or.inr (Or.inr (Or.inr (Or.inr ⟨Δ, rfl, h1⟩)))) with
      ⟨hN, _⟩ | ⟨_, hC, _⟩ | ⟨_, hC, _⟩ | ⟨_, hC, _⟩ | ⟨_, hC, h2⟩
    · cases hN
    · injection hC with h0; cases h0
    · injection hC with h0; cases h0
    · injection hC with h0; cases h0
    · injection hC with _ hD; subst hD; exact h2
  · rcases (hT (.bvar 3 :: Δ) e).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Δ, rfl, h1⟩)))) with
      ⟨hN, _⟩ | ⟨_, hC, _⟩ | ⟨_, hC, _⟩ | ⟨_, hC, _⟩ | ⟨_, hC, h2⟩
    · cases hN
    · injection hC with h0; cases h0
    · injection hC with h0; cases h0
    · injection hC with h0; cases h0
    · injection hC with _ hD; subst hD; exact h2

theorem gWp_app_isDefEqB (hcl : env.Closed) {symNat b0Nat b1Nat workCap : Nat}
    (hE : GWpEnv bud env symNat b0Nat b1Nat workCap)
    {s b0 b1 w : H.Val} (hs : H.mem s (gNatCar H bud env U v))
    (hb0 : H.mem b0 (gNatCar H bud env U v)) (hb1 : H.mem b1 (gNatCar H bud env U v))
    (hw : H.mem w (gNatCar H bud env U v))
    {Δ : List VExpr} {es1 es2 eb01 eb02 eb11 eb12 ew1 ew2 : VExpr}
    (hRs1 : gEffRel H bud env U v (gStrTy H bud env U v) s Δ es1)
    (hRs2 : gEffRel H bud env U v (gStrTy H bud env U v) s Δ es2)
    (hRb01 : gEffRel H bud env U v (gBATy H bud env U v) b0 Δ eb01)
    (hRb02 : gEffRel H bud env U v (gBATy H bud env U v) b0 Δ eb02)
    (hRb11 : gEffRel H bud env U v (gBATy H bud env U v) b1 Δ eb11)
    (hRb12 : gEffRel H bud env U v (gBATy H bud env U v) b1 Δ eb12)
    (hRw1 : gEffRel H bud env U v (gNatType H bud env U v) w Δ ew1)
    (hRw2 : gEffRel H bud env U v (gNatType H bud env U v) w Δ ew2) :
    IsDefEqB InBound bud env U v Δ
      (VExpr.apps (.const vNameNativeBinWp []) [es1, eb01, eb11, ew1])
      (VExpr.apps (.const vNameNativeBinWp []) [es2, eb02, eb12, ew2]) (.sort .zero) := by
  have hStrM := (gStruct1Type_mem_gSortCar H bud env U v 5 vNameString vNameStringMk hcl hE.hStr).2
  have hBAM :=
    (gStruct1Type_mem_gSortCar H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hE.hBA).2
  have hNM := (gNatType_mem_gSortCar H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN
    hE.hStr.hokS).2
  have hCarStr := gEffCar_gStruct1Type H bud env U v 5 vNameString vNameStringMk hcl hE.hStr
  have hCarBA := gEffCar_gStruct1Type H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hE.hBA
  have hCarN := gEffCar_gNatType H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN hE.hStr.hokS
  have hStrSyn : decKSet H (gSyn H (gStrTy H bud env U v)) Δ (.const vNameString []) := by
    unfold gStrTy gStruct1Type; rw [gSyn_gType]
    exact gStruct1Syn_self H bud env U v vNameString hE.hStr.hcT hE.hStr.hokT Δ
  have hBASyn : decKSet H (gSyn H (gBATy H bud env U v)) Δ (.const vNameByteArray []) := by
    unfold gBATy gStruct1Type; rw [gSyn_gType]
    exact gStruct1Syn_self H bud env U v vNameByteArray hE.hBA.hcT hE.hBA.hokT Δ
  have hs12 := gEffRel_defeq_of_mem H bud env U v (l := .succ .zero) H.inBound_one hStrM
    (hCarStr.symm ▸ hs) hRs1 hRs2 hStrSyn
  have hb012 := gEffRel_defeq_of_mem H bud env U v (l := .succ .zero) H.inBound_one hBAM
    (hCarBA.symm ▸ hb0) hRb01 hRb02 hBASyn
  have hb112 := gEffRel_defeq_of_mem H bud env U v (l := .succ .zero) H.inBound_one hBAM
    (hCarBA.symm ▸ hb1) hRb11 hRb12 hBASyn
  have hw12 := gEffRel_defeq_of_mem H bud env U v (l := .succ .zero) H.inBound_one hNM
    (hCarN.symm ▸ hw) hRw1 hRw2 (gNatSyn_u64 H bud env U v hE Δ)
  have hC : HasTypeB InBound bud env U v Δ (.const vNameNativeBinWp []) wpIndTyK :=
    .constDF hE.hcWp rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hokWp
  have h1 := IsDefEqB.appDF hC hs12; simp [VExpr.inst] at h1
  have h2 := IsDefEqB.appDF h1 hb012; simp [VExpr.inst] at h2
  have h3 := IsDefEqB.appDF h2 hb112; simp [VExpr.inst] at h3
  simpa [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using IsDefEqB.appDF h3 hw12

theorem gWpSynP_isTySyn (hcl : env.Closed) {symNat b0Nat b1Nat workCap : Nat}
    (hE : GWpEnv bud env symNat b0Nat b1Nat workCap)
    {s b0 b1 w : H.Val} (hs : H.mem s (gNatCar H bud env U v))
    (hb0 : H.mem b0 (gNatCar H bud env U v)) (hb1 : H.mem b1 (gNatCar H bud env U v))
    (hw : H.mem w (gNatCar H bud env U v)) :
    IsTySyn InBound bud env U v .zero (gWpSynP H bud env U v s b0 b1 w) := by
  have hStrM := (gStruct1Type_mem_gSortCar H bud env U v 5 vNameString vNameStringMk hcl hE.hStr).2
  have hBAM :=
    (gStruct1Type_mem_gSortCar H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hE.hBA).2
  have hNM := (gNatType_mem_gSortCar H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN
    hE.hStr.hokS).2
  have hCarStr := gEffCar_gStruct1Type H bud env U v 5 vNameString vNameStringMk hcl hE.hStr
  have hCarBA := gEffCar_gStruct1Type H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hE.hBA
  have hCarN := gEffCar_gNatType H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN hE.hStr.hokS
  exact ⟨fun Δ T ⟨_, _, _, _, _, _, _, _, ht⟩ => ht.refl_l,
    fun Δ pre T ⟨es, eb0, eb1, ew, hRs, hRb0, hRb1, hRw, ht⟩ =>
      ⟨es.liftN pre.length 0, eb0.liftN pre.length 0, eb1.liftN pre.length 0, ew.liftN pre.length 0,
       gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ .zero) hcl H.inBound_one hStrM
         (hCarStr.symm ▸ hs) (.refl _) hRs,
       gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ .zero) hcl H.inBound_one hBAM
         (hCarBA.symm ▸ hb0) (.refl _) hRb0,
       gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ .zero) hcl H.inBound_one hBAM
         (hCarBA.symm ▸ hb1) (.refl _) hRb1,
       gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ .zero) hcl H.inBound_one hNM
         (hCarN.symm ▸ hw) (.refl _) hRw,
       by simpa [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using ht.weakenN hcl⟩,
    fun Δ1 Δ2 T hcc ⟨es, eb0, eb1, ew, hRs, hRb0, hRb1, hRw, ht⟩ =>
      ⟨es, eb0, eb1, ew,
       (by
         simpa [VExpr.liftN_zero] using gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ .zero)
           hcl H.inBound_one hStrM (hCarStr.symm ▸ hs) (pre := []) hcc hRs),
       (by
         simpa [VExpr.liftN_zero] using gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ .zero)
           hcl H.inBound_one hBAM (hCarBA.symm ▸ hb0) (pre := []) hcc hRb0),
       (by
         simpa [VExpr.liftN_zero] using gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ .zero)
           hcl H.inBound_one hBAM (hCarBA.symm ▸ hb1) (pre := []) hcc hRb1),
       (by
         simpa [VExpr.liftN_zero] using gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ .zero)
           hcl H.inBound_one hNM (hCarN.symm ▸ hw) (pre := []) hcc hRw),
       ht.ctxConvB hcl hcc⟩,
    fun Δ T1 T2 ⟨es1, eb01, eb11, ew1, hRs1, hRb01, hRb11, hRw1, ht1⟩
        ⟨es2, eb02, eb12, ew2, hRs2, hRb02, hRb12, hRw2, ht2⟩ =>
      ht1.trans ((TyEqGen.base ⟨.zero, trivial, VLevel.equiv_refl _,
        gWp_app_isDefEqB H bud env U v hcl hE hs hb0 hb1 hw hRs1 hRs2 hRb01 hRb02 hRb11 hRb12
          hRw1 hRw2⟩).trans ht2.symm),
    fun Δ T1 T2 ⟨es, eb0, eb1, ew, hRs, hRb0, hRb1, hRw, ht1⟩ h12 =>
      ⟨es, eb0, eb1, ew, hRs, hRb0, hRb1, hRw, h12.symm.trans ht1⟩⟩

theorem gWpType_mem_gSortCar (hcl : env.Closed) {symNat b0Nat b1Nat workCap : Nat}
    (hE : GWpEnv bud env symNat b0Nat b1Nat workCap)
    {s b0 b1 w : H.Val} (hs : H.mem s (gNatCar H bud env U v))
    (hb0 : H.mem b0 (gNatCar H bud env U v)) (hb1 : H.mem b1 (gNatCar H bud env U v))
    (hw : H.mem w (gNatCar H bud env U v)) :
    IsGTypeAt H bud env U v .zero (gWpType H bud env U v s b0 b1 w) ∧
    H.mem (gWpType H bud env U v s b0 b1 w) (gSortCar H bud env U v .zero) :=
  gPropType_mem_gSortCar H bud env U v hcl (gWpSynP_isTySyn H bud env U v hcl hE hs hb0 hb1 hw)

theorem gWpSynP_self (hcl : env.Closed) {symNat b0Nat b1Nat workCap : Nat}
    (hE : GWpEnv bud env symNat b0Nat b1Nat workCap)
    {s b0 b1 w : H.Val} (hs : H.mem s (gNatCar H bud env U v))
    (hb0 : H.mem b0 (gNatCar H bud env U v)) (hb1 : H.mem b1 (gNatCar H bud env U v))
    (hw : H.mem w (gNatCar H bud env U v))
    {Δ : List VExpr} {es eb0 eb1 ew : VExpr}
    (hRs : gEffRel H bud env U v (gStrTy H bud env U v) s Δ es)
    (hRb0 : gEffRel H bud env U v (gBATy H bud env U v) b0 Δ eb0)
    (hRb1 : gEffRel H bud env U v (gBATy H bud env U v) b1 Δ eb1)
    (hRw : gEffRel H bud env U v (gNatType H bud env U v) w Δ ew) :
    gWpSynP H bud env U v s b0 b1 w Δ
      (VExpr.apps (.const vNameNativeBinWp []) [es, eb0, eb1, ew]) :=
  ⟨es, eb0, eb1, ew, hRs, hRb0, hRb1, hRw, .base ⟨.zero, trivial, VLevel.equiv_refl _,
    gWp_app_isDefEqB H bud env U v hcl hE hs hb0 hb1 hw hRs hRs hRb0 hRb0 hRb1 hRb1 hRw hRw⟩⟩

theorem gWpType_syn_self (hcl : env.Closed) {symNat b0Nat b1Nat workCap : Nat}
    (hE : GWpEnv bud env symNat b0Nat b1Nat workCap)
    {s b0 b1 w : H.Val} (hs : H.mem s (gNatCar H bud env U v))
    (hb0 : H.mem b0 (gNatCar H bud env U v)) (hb1 : H.mem b1 (gNatCar H bud env U v))
    (hw : H.mem w (gNatCar H bud env U v))
    {Δ : List VExpr} {es eb0 eb1 ew : VExpr}
    (hRs : gEffRel H bud env U v (gStrTy H bud env U v) s Δ es)
    (hRb0 : gEffRel H bud env U v (gBATy H bud env U v) b0 Δ eb0)
    (hRb1 : gEffRel H bud env U v (gBATy H bud env U v) b1 Δ eb1)
    (hRw : gEffRel H bud env U v (gNatType H bud env U v) w Δ ew) :
    decKSet H (gSyn H (gWpType H bud env U v s b0 b1 w)) Δ
      (VExpr.apps (.const vNameNativeBinWp []) [es, eb0, eb1, ew]) := by
  unfold gWpType gPropType; dsimp only; rw [gSyn_gType, decKSet_encKSet]
  exact gWpSynP_self H bud env U v hcl hE hs hb0 hb1 hw hRs hRb0 hRb1 hRw

/-! ## 3. Glued `NativeBinWp` (`gWpVal`) & `NativeBinWp.mk_bv_unsat` (`H.empty`) -/

@[expose] noncomputable def gWpVal : H.Val :=
  gLam H bud env U v (gStrTy H bud env U v) fun s =>
    gLam H bud env U v (gBATy H bud env U v) fun b0 =>
      gLam H bud env U v (gBATy H bud env U v) fun b1 =>
        gLam H bud env U v (gNatType H bud env U v) fun w =>
          gWpType H bud env U v s b0 b1 w

theorem gWp_const_ok {M : VName → List VLevel → H.Val} (hcl : env.Closed)
    (hvPos : ∀ i < U, 1 ≤ v i) {symNat b0Nat b1Nat workCap : Nat}
    (hE : GWpEnv bud env symNat b0Nat b1Nat workCap)
    (hMN : M vNameNat [] = gNatType H bud env U v)
    (hMStr : M vNameString [] = gStrTy H bud env U v)
    (hMU : M vNameUInt64W [] = gNatType H bud env U v)
    (hMBA : M vNameByteArray [] = gBATy H bud env U v)
    (hMWp : M vNameNativeBinWp [] = gWpVal H bud env U v) (hB2 : InBound 2) :
    GConstOkAt H bud env U v M vNameNativeBinWp ⟨0, wpIndTyK⟩ [] := by
  have hStrM := (gStruct1Type_mem_gSortCar H bud env U v 5 vNameString vNameStringMk hcl hE.hStr).2
  have hBAM :=
    (gStruct1Type_mem_gSortCar H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hE.hBA).2
  have hNM := (gNatType_mem_gSortCar H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN
    hE.hStr.hokS).2
  have hS0M := (isGTypeAt_gSort H bud env U v hcl hvPos (l := .zero) trivial H.inBound_one).2
  have hCarStr := gEffCar_gStruct1Type H bud env U v 5 vNameString vNameStringMk hcl hE.hStr
  have hCarBA := gEffCar_gStruct1Type H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hE.hBA
  have hCarN := gEffCar_gNatType H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN hE.hStr.hokS
  let u1 := VLevel.imax (.succ .zero) (.succ .zero)
  let u2 := VLevel.imax (.succ .zero) u1
  let u3 := VLevel.imax (.succ .zero) u2
  let u4 := VLevel.imax (.succ .zero) u3
  have hBu1 : InBound (u1.eval v) := by simpa [u1, VLevel.eval] using H.inBound_one
  have hBu2 : InBound (u2.eval v) := by simpa [u2, u1, VLevel.eval] using H.inBound_one
  have hBu3 : InBound (u3.eval v) := by simpa [u3, u2, u1, VLevel.eval] using H.inBound_one
  have hBu4 : InBound (u4.eval v) := by simpa [u4, u3, u2, u1, VLevel.eval] using H.inBound_one
  let F3 := gPi H bud env U v (gNatType H bud env U v) fun _ => gSort H bud env U v .zero
  let F2 := gPi H bud env U v (gBATy H bud env U v) fun _ => F3
  let F1 := gPi H bud env U v (gBATy H bud env U v) fun _ => F2
  let Stot := gPi H bud env U v (gStrTy H bud env U v) fun _ => F1
  have hF3M : H.mem F3 (gSortCar H bud env U v u1) :=
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero) (w := .succ .zero)
      trivial trivial H.inBound_one H.inBound_one hNM (fun _ _ => hS0M)).2
  have hF2M : H.mem F2 (gSortCar H bud env U v u2) :=
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero) (w := u1)
      trivial ⟨trivial, trivial⟩ H.inBound_one hBu1 hBAM (fun _ _ => hF3M)).2
  have hF1M : H.mem F1 (gSortCar H bud env U v u3) :=
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero) (w := u2)
      trivial ⟨trivial, ⟨trivial, trivial⟩⟩ H.inBound_one hBu2 hBAM (fun _ _ => hF2M)).2
  have hStotM : H.mem Stot (gSortCar H bud env U v u4) :=
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero) (w := u3)
      trivial ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩ H.inBound_one hBu3 hStrM (fun _ _ => hF1M)).2
  let P : VName → List VLevel → Prop :=
    fun c ls => (c = vNameString ∨ c = vNameByteArray ∨ c = vNameUInt64W) ∧ ls = []
  have hOk : ∀ {c ci ls'}, env.constants c = some ci → ls'.length = ci.uvars →
      (∀ l' ∈ ls', l'.WF U) → bud.okConst c (ls'.map (VLevel.eval v)) → P c ls' →
      GConstOkAt H bud env U v M c ci ls' := by
    rintro c ci ls' hc _ _ _ ⟨rfl | rfl | rfl, rfl⟩
    · rw [hE.hStr.hcT] at hc; injection hc with hci; subst hci
      exact gStruct1_const_ok H bud env U v 5 vNameString vNameStringMk hcl hvPos hE.hStr hMStr hB2
    · rw [hE.hBA.hcT] at hc; injection hc with hci; subst hci
      exact gStruct1_const_ok H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hvPos hE.hBA
        hMBA hB2
    · rw [hE.hcU] at hc; injection hc with hci; subst hci
      exact gUInt64_const_ok H bud env U v hcl hvPos hE.hStr.hcN hE.hStr.hcS hE.hdU hE.hStr.hokN
        hE.hStr.hokS hE.hokDU hMN hMU hB2
  have hTyP : HasTypeBPure H bud env U v M P [] wpIndTyK (.sort u4) :=
    .forallE (u := .succ .zero) (w := u3) trivial ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩
      H.inBound_one hBu3 (.const hE.hStr.hcT rfl (fun _ h => nomatch h) hE.hStr.hokT
        ⟨Or.inl rfl, rfl⟩)
      (.forallE (u := .succ .zero) (w := u2) trivial ⟨trivial, ⟨trivial, trivial⟩⟩ H.inBound_one
        hBu2 (.const hE.hBA.hcT rfl (fun _ h => nomatch h) hE.hBA.hokT ⟨Or.inr (Or.inl rfl), rfl⟩)
        (.forallE (u := .succ .zero) (w := u1) trivial ⟨trivial, trivial⟩ H.inBound_one hBu1
          (.const hE.hBA.hcT rfl (fun _ h => nomatch h) hE.hBA.hokT ⟨Or.inr (Or.inl rfl), rfl⟩)
          (.forallE (u := .succ .zero) (w := .succ .zero) trivial trivial H.inBound_one
            H.inBound_one
            (.const hE.hcU rfl (fun _ h => nomatch h) hE.hokU ⟨Or.inr (Or.inr rfl), rfl⟩)
            (.sort trivial H.inBound_one))))
  obtain ⟨hU, hGT, hSp⟩ := gConst_ty_ok_of_pure H bud env U v hcl hvPos hOk (uT := u4)
    ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩ hBu4 hTyP
  have hEvTot : gEval H bud env U v M [] wpIndTyK = Stot := by
    simp [wpIndTyK, Stot, F1, F2, F3, gEval, hMStr, hMBA, hMU]
  have hMem : H.mem (gWpVal H bud env U v) (gEffCar H bud env U v Stot) :=
    gLam_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u3) trivial
      ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩ H.inBound_one hBu3 hStrM (fun _ _ => hF1M)
      fun s hs => gLam_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u2) trivial
        ⟨trivial, ⟨trivial, trivial⟩⟩ H.inBound_one hBu2 hBAM (fun _ _ => hF2M) fun b0 hb0 =>
        gLam_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u1) trivial
          ⟨trivial, trivial⟩ H.inBound_one hBu1 hBAM (fun _ _ => hF3M) fun b1 hb1 =>
          gLam_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := .succ .zero) trivial
            trivial H.inBound_one H.inBound_one hNM (fun _ _ => hS0M) fun w hw => by
              rw [gEffCar_gSort H bud env U v (l := .zero) trivial H.inBound_zero]
              exact (gWpType_mem_gSortCar H bud env U v hcl hE (hCarStr ▸ hs) (hCarBA ▸ hb0)
                (hCarBA ▸ hb1) (hCarN ▸ hw)).2
  have hInst : wpIndTyK.instL [] = wpIndTyK := rfl
  refine ⟨hInst.symm ▸ hU, hInst.symm ▸ hGT, by rw [hInst, hEvTot, hMWp]; exact hMem,
    fun Δ => hInst.symm ▸ hSp Δ, fun Δ => ?_⟩
  rw [hInst, hEvTot, hMWp]
  have hC0 : ∀ Δ', HasTypeB InBound bud env U v Δ' (.const vNameNativeBinWp []) wpIndTyK :=
    fun _ => .constDF hE.hcWp rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hokWp
  have hclTy : wpIndTyK.ClosedN 0 := (IsDefEqB.closedN hcl (hTyP.to_hasTypeB hcl)).1
  have hSyn0 : decKSet H (gPiSyn H bud env U v (gStrTy H bud env U v) fun _ => F1) Δ wpIndTyK := by
    have h1 := gSpineSyn_of_isGType H bud env U v M
      (hEvTot.symm ▸ isGType_of_mem_gSortCar H bud env U v hBu4 hStotM) (hSp Δ)
    rw [instSub_closed hclTy, hEvTot, gSyn_gPi] at h1; exact h1
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ .zero) (w := u3) trivial
    ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩ H.inBound_one hBu3 hStrM (fun _ _ => hF1M) hMem
    ⟨_, hSyn0, hC0 Δ⟩ fun pre1 Δ1 s es _ hs hRs => ?_
  have hSp1 := (hSp Δ1).2.2 [] Δ1 s es (.refl _) (by simpa [wpIndTyK, gEval, hMStr] using hs)
    (by simpa [wpIndTyK, gEval, hMStr] using hRs)
  have hEv1 : gEval H bud env U v M [s] (.forallE (.const vNameByteArray [])
      (.forallE (.const vNameByteArray []) (.forallE (.const vNameUInt64W []) (.sort .zero)))) =
      F1 := by simp [F1, F2, F3, gEval, hMBA, hMU]
  have hSyn1 := gSpineSyn_of_isGType H bud env U v M
    (hEv1.symm ▸ isGType_of_mem_gSortCar H bud env U v hBu3 hF1M) hSp1
  rw [hEv1, gSyn_gPi] at hSyn1
  have hStrSyn : ∀ Δ', decKSet H (gSyn H (gStrTy H bud env U v)) Δ' (.const vNameString []) :=
    fun Δ' => by unfold gStrTy gStruct1Type; rw [gSyn_gType]
                 exact gStruct1Syn_self H bud env U v vNameString hE.hStr.hcT hE.hStr.hokT Δ'
  have hBASyn : ∀ Δ', decKSet H (gSyn H (gBATy H bud env U v)) Δ' (.const vNameByteArray []) :=
    fun Δ' => by unfold gBATy gStruct1Type; rw [gSyn_gType]
                 exact gStruct1Syn_self H bud env U v vNameByteArray hE.hBA.hcT hE.hBA.hokT Δ'
  have hesTy1 := gEffRel_hasType_of_mem H bud env U v (l := .succ .zero) H.inBound_one hStrM hs
    hRs (hStrSyn Δ1)
  have hApp1 := IsDefEqB.appDF (hC0 Δ1) hesTy1
  have hMem1 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u3) trivial
    ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩ H.inBound_one hBu3 hStrM (fun _ _ => hF1M) hMem hs
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ .zero) (w := u2) trivial
    ⟨trivial, ⟨trivial, trivial⟩⟩ H.inBound_one hBu2 hBAM (fun _ _ => hF2M) hMem1
    ⟨_, hSyn1, by simpa [HasTypeB, vExprInstSub, VExpr.inst, VExpr.liftN] using hApp1⟩
    fun pre2 Δ2 b0 eb0 hcc2 hb0 hRb0 => ?_
  have hSp2 := hSp1.2.2 pre2 Δ2 b0 eb0 hcc2 (by simpa [gEval, hMBA] using hb0)
    (by simpa [gEval, hMBA] using hRb0)
  have hEv2 : gEval H bud env U v M [b0, s] (.forallE (.const vNameByteArray [])
      (.forallE (.const vNameUInt64W []) (.sort .zero))) = F2 := by simp [F2, F3, gEval, hMBA, hMU]
  have hSyn2 := gSpineSyn_of_isGType H bud env U v M
    (hEv2.symm ▸ isGType_of_mem_gSortCar H bud env U v hBu2 hF2M) hSp2
  rw [hEv2, gSyn_gPi] at hSyn2
  have hRs2 := gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ .zero) hcl H.inBound_one hStrM
    hs hcc2 hRs
  have hesTy2 := gEffRel_hasType_of_mem H bud env U v (l := .succ .zero) H.inBound_one hStrM hs
    hRs2 (hStrSyn Δ2)
  have heb0Ty2 := gEffRel_hasType_of_mem H bud env U v (l := .succ .zero) H.inBound_one hBAM hb0
    hRb0 (hBASyn Δ2)
  have hApp2 := IsDefEqB.appDF (by
    have h0 := IsDefEqB.appDF (hC0 Δ2) hesTy2; simp [VExpr.inst] at h0; exact h0) heb0Ty2
  have hMem2 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u2) trivial
    ⟨trivial, ⟨trivial, trivial⟩⟩ H.inBound_one hBu2 hBAM (fun _ _ => hF2M) hMem1 hb0
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ .zero) (w := u1) trivial
    ⟨trivial, trivial⟩ H.inBound_one hBu1 hBAM (fun _ _ => hF3M) hMem2
    ⟨_, hSyn2, by simpa [HasTypeB, vExprInstSub, VExpr.inst, VExpr.liftN] using hApp2⟩
    fun pre3 Δ3 b1 eb1 hcc3 hb1 hRb1 => ?_
  have hSp3 := hSp2.2.2 pre3 Δ3 b1 eb1 hcc3 (by simpa [gEval, hMBA] using hb1)
    (by simpa [gEval, hMBA] using hRb1)
  have hEv3 : gEval H bud env U v M [b1, b0, s] (.forallE (.const vNameUInt64W []) (.sort .zero)) =
      F3 := by simp [F3, gEval, hMU]
  have hSyn3 := gSpineSyn_of_isGType H bud env U v M
    (hEv3.symm ▸ isGType_of_mem_gSortCar H bud env U v hBu1 hF3M) hSp3
  rw [hEv3, gSyn_gPi] at hSyn3
  have hRs3 := gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ .zero) hcl H.inBound_one hStrM
    hs hcc3 hRs2
  have hRb03 := gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ .zero) hcl H.inBound_one hBAM
    hb0 hcc3 hRb0
  have hesTy3 := gEffRel_hasType_of_mem H bud env U v (l := .succ .zero) H.inBound_one hStrM hs
    hRs3 (hStrSyn Δ3)
  have heb0Ty3 := gEffRel_hasType_of_mem H bud env U v (l := .succ .zero) H.inBound_one hBAM hb0
    hRb03 (hBASyn Δ3)
  have heb1Ty3 := gEffRel_hasType_of_mem H bud env U v (l := .succ .zero) H.inBound_one hBAM hb1
    hRb1 (hBASyn Δ3)
  have hApp3 := IsDefEqB.appDF (by
    have h0 := IsDefEqB.appDF (hC0 Δ3) hesTy3; simp [VExpr.inst] at h0
    have h1 := IsDefEqB.appDF h0 heb0Ty3; simp [VExpr.inst] at h1; exact h1) heb1Ty3
  have hMem3 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u1) trivial
    ⟨trivial, trivial⟩ H.inBound_one hBu1 hBAM (fun _ _ => hF3M) hMem2 hb1
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ .zero) (w := .succ .zero) trivial
    trivial H.inBound_one H.inBound_one hNM (fun _ _ => hS0M) hMem3
    ⟨_, hSyn3, by simpa [HasTypeB, vExprInstSub, VExpr.inst, VExpr.liftN] using hApp3⟩
    fun pre4 Δ4 w ew hcc4 hw hRw => ?_
  have hApp4 : gApp H (gApp H (gApp H (gApp H (gWpVal H bud env U v) s) b0) b1) w =
      gWpType H bud env U v s b0 b1 w := by
    unfold gWpVal
    rw [gApp_gLam H bud env U v hs, gApp_gLam H bud env U v hb0, gApp_gLam H bud env U v hb1,
      gApp_gLam H bud env U v hw]
  rw [hApp4, gEffRel_gSort H bud env U v (l := .zero) trivial H.inBound_zero
    (gWpType_mem_gSortCar H bud env U v hcl hE (hCarStr ▸ hs) (hCarBA ▸ hb0) (hCarBA ▸ hb1)
      (hCarN ▸ hw)).2]
  have hRs4 := gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ .zero) hcl H.inBound_one hStrM
    hs hcc4 hRs3
  have hRb04 := gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ .zero) hcl H.inBound_one hBAM
    hb0 hcc4 hRb03
  have hRb14 := gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ .zero) hcl H.inBound_one hBAM
    hb1 hcc4 hRb1
  simpa [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
    gWpType_syn_self H bud env U v hcl hE (hCarStr ▸ hs) (hCarBA ▸ hb0) (hCarBA ▸ hb1)
      (hCarN ▸ hw) hRs4 hRb04 hRb14 hRw

theorem gWpCtor_const_ok {M : VName → List VLevel → H.Val} (hcl : env.Closed)
    {symNat b0Nat b1Nat workCap : Nat}
    (hE : GWpEnv bud env symNat b0Nat b1Nat workCap)
    (hMZ : M vNameNatZero [] = gNatZero H)
    (hMS : M vNameNatSucc [] = gNatSuccVal H bud env U v)
    (hMSmk : M vNameStringMk [] = gStruct1CtorVal H bud env U v)
    (hMBmk : M vNameByteArrayMk [] = gStruct1CtorVal H bud env U v)
    (hMWp : M vNameNativeBinWp [] = gWpVal H bud env U v)
    (hMCtor : M vNameNativeBinWpCtor [] = H.empty) :
    GConstOkAt H bud env U v M vNameNativeBinWpCtor
      ⟨0, wpCtorTyK symNat b0Nat b1Nat workCap⟩ [] := by
  have hCarStr := gEffCar_gStruct1Type H bud env U v 5 vNameString vNameStringMk hcl hE.hStr
  have hCarBA := gEffCar_gStruct1Type H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hE.hBA
  have hCarN := gEffCar_gNatType H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN hE.hStr.hokS
  have hNatM : ∀ n, H.mem (gNatElem H n H.empty) (gNatCar H bud env U v) := fun n =>
    (mem_gNatCar_iff H bud env U v).mpr
      ⟨n, H.empty, (mem_gNatBaseCar_iff H bud env U v).mpr (Or.inl rfl), rfl⟩
  let s0 := gNatElem H symNat H.empty
  let x0 := gNatElem H b0Nat H.empty
  let x1 := gNatElem H b1Nat H.empty
  let w0 := gNatElem H workCap H.empty
  have hInst : (wpCtorTyK symNat b0Nat b1Nat workCap).instL [] =
      wpCtorTyK symNat b0Nat b1Nat workCap := by
    simp [wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, vSymExpr_instL,
      vBAExpr_instL, trNatLit_instL]
  have hEv : gEval H bud env U v M [] (wpCtorTyK symNat b0Nat b1Nat workCap) =
      gWpType H bud env U v s0 x0 x1 w0 := by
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
  have hTyM := gWpType_mem_gSortCar H bud env U v hcl hE (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat)
    (hNatM workCap)
  have hSynAll : ∀ Δ, gWpSynP H bud env U v s0 x0 x1 w0 Δ (wpCtorTyK symNat b0Nat b1Nat workCap) :=
    fun Δ => gWpSynP_self H bud env U v hcl hE (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat)
      (hNatM workCap)
      (gEffRel_struct1Lit H bud env U v hcl hE hE.hStr Δ symNat)
      (gEffRel_struct1Lit H bud env U v hcl hE hE.hBA Δ b0Nat)
      (gEffRel_struct1Lit H bud env U v hcl hE hE.hBA Δ b1Nat)
      (gEffRel_trNatLit H bud env U v hcl hE Δ workCap)
  refine ⟨⟨.zero, trivial, H.inBound_zero, by rw [hInst, hEv]; exact hTyM.2⟩,
    ⟨.zero, trivial, H.inBound_zero, by rw [hInst, hEv]; exact hTyM.2⟩, ?_, fun Δ => ?_,
    fun Δ => ?_⟩
  · rw [hInst, hEv, hMCtor]; unfold gWpType
    rw [gEffCar_gPropType H bud env U v hcl
      (gWpSynP_isTySyn H bud env U v hcl hE (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat)
        (hNatM workCap))]
    exact H.mem_singleton.mpr rfl
  · rw [hInst]
    have hclC : (wpCtorTyK symNat b0Nat b1Nat workCap).ClosedN 0 :=
      ⟨⟨⟨⟨trivial, (vSymExpr_wf 0 0 symNat).2⟩, (vBAExpr_wf 0 0 b0Nat).2⟩,
        (vBAExpr_wf 0 0 b1Nat).2⟩, (trNatLit_wf 0 0 workCap).2⟩
    simp only [gSpineSyn, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil]
    rw [show gEval H bud env U v M [] (.app (.app (.app (.app (.const vNameNativeBinWp [])
        (vSymExpr symNat)) (vBAExpr b0Nat)) (vBAExpr b1Nat)) (trNatLit workCap)) =
        gWpType H bud env U v s0 x0 x1 w0 from hEv]
    rw [show vExprInstSub [] 0 (.app (.app (.app (.app (.const vNameNativeBinWp [])
        (vSymExpr symNat)) (vBAExpr b0Nat)) (vBAExpr b1Nat)) (trNatLit workCap)) =
        wpCtorTyK symNat b0Nat b1Nat workCap from instSub_closed hclC]
    unfold gWpType gPropType; dsimp only; rw [gSyn_gType, decKSet_encKSet]
    exact hSynAll Δ
  · rw [hInst, hEv, hMCtor]; unfold gWpType
    rw [gEffRel_gPropType_iff H bud env U v hcl
      (gWpSynP_isTySyn H bud env U v hcl hE (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat)
        (hNatM workCap))]
    exact ⟨wpCtorTyK symNat b0Nat b1Nat workCap, hSynAll Δ,
      by simpa [HasTypeB, hInst] using
        IsDefEqB.constDF (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v) (Γ := Δ)
          (ls1 := []) (ls2 := []) hE.hcCtor rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
          .nil hE.hokCtor⟩

/-! ## 4. `NativeBinWp.rec.{l}` Motive Helper, Congruence, & Glued Value -/

theorem gWp_mot_aux (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    {symNat b0Nat b1Nat workCap : Nat} (hE : GWpEnv bud env symNat b0Nat b1Nat workCap)
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1)) :
    let u0 := VLevel.imax .zero (.succ l)
    let u1 := VLevel.imax (.succ .zero) u0
    let u2 := VLevel.imax (.succ .zero) u1
    let u3 := VLevel.imax (.succ .zero) u2
    let u4 := VLevel.imax (.succ .zero) u3
    let Smot := gPi H bud env U v (gStrTy H bud env U v) fun s =>
      gPi H bud env U v (gBATy H bud env U v) fun b0 =>
        gPi H bud env U v (gBATy H bud env U v) fun b1 =>
          gPi H bud env U v (gNatType H bud env U v) fun w =>
            gPi H bud env U v (gWpType H bud env U v s b0 b1 w) fun _ => gSort H bud env U v l
    H.mem Smot (gSortCar H bud env U v u4) ∧
    (∀ {mot s b0 b1 w h}, H.mem mot (gEffCar H bud env U v Smot) →
      H.mem s (gNatCar H bud env U v) → H.mem b0 (gNatCar H bud env U v) →
      H.mem b1 (gNatCar H bud env U v) → H.mem w (gNatCar H bud env U v) →
      H.mem h (gEffCar H bud env U v (gWpType H bud env U v s b0 b1 w)) →
      H.mem (gApp H (gApp H (gApp H (gApp H (gApp H mot s) b0) b1) w) h)
        (gSortCar H bud env U v l)) ∧
    (∀ {mot : H.Val} {Δ : List VExpr} {em : VExpr} {s b0 b1 w h : H.Val}
        {es eb0 eb1 ew eh : VExpr},
      H.mem mot (gEffCar H bud env U v Smot) → gEffRel H bud env U v Smot mot Δ em →
      H.mem s (gNatCar H bud env U v) → gEffRel H bud env U v (gStrTy H bud env U v) s Δ es →
      H.mem b0 (gNatCar H bud env U v) → gEffRel H bud env U v (gBATy H bud env U v) b0 Δ eb0 →
      H.mem b1 (gNatCar H bud env U v) → gEffRel H bud env U v (gBATy H bud env U v) b1 Δ eb1 →
      H.mem w (gNatCar H bud env U v) → gEffRel H bud env U v (gNatType H bud env U v) w Δ ew →
      H.mem h (gEffCar H bud env U v (gWpType H bud env U v s b0 b1 w)) →
      gEffRel H bud env U v (gWpType H bud env U v s b0 b1 w) h Δ eh →
      decKSet H (gSyn H (gApp H (gApp H (gApp H (gApp H (gApp H mot s) b0) b1) w) h)) Δ
        (VExpr.apps em [es, eb0, eb1, ew, eh])) := by
  intro u0 u1 u2 u3 u4 Smot
  have hBl := H.inBound_down (Nat.le_succ _) hBs
  have hBu0 : InBound (u0.eval v) := inBound_imax H H.inBound_zero hBs
  have hBu1 : InBound (u1.eval v) := inBound_imax H H.inBound_one hBu0
  have hBu2 : InBound (u2.eval v) := inBound_imax H H.inBound_one hBu1
  have hBu3 : InBound (u3.eval v) := inBound_imax H H.inBound_one hBu2
  have hStrM := (gStruct1Type_mem_gSortCar H bud env U v 5 vNameString vNameStringMk hcl hE.hStr).2
  have hBAM :=
    (gStruct1Type_mem_gSortCar H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hE.hBA).2
  have hNM := (gNatType_mem_gSortCar H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN
    hE.hStr.hokS).2
  have hSlM := (isGTypeAt_gSort H bud env U v hcl hvPos hwl hBs).2
  have hCarStr := gEffCar_gStruct1Type H bud env U v 5 vNameString vNameStringMk hcl hE.hStr
  have hCarBA := gEffCar_gStruct1Type H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hE.hBA
  have hCarN := gEffCar_gNatType H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN hE.hStr.hokS
  have hM0 : ∀ {s b0 b1 w}, H.mem s (gNatCar H bud env U v) → H.mem b0 (gNatCar H bud env U v) →
      H.mem b1 (gNatCar H bud env U v) → H.mem w (gNatCar H bud env U v) →
      H.mem (gPi H bud env U v (gWpType H bud env U v s b0 b1 w) fun _ => gSort H bud env U v l)
        (gSortCar H bud env U v u0) := fun hs hb0 hb1 hw =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .zero) (w := .succ l) trivial hwl
      H.inBound_zero hBs (gWpType_mem_gSortCar H bud env U v hcl hE hs hb0 hb1 hw).2
      (fun _ _ => hSlM)).2
  have hM1 : ∀ {s b0 b1}, H.mem s (gNatCar H bud env U v) → H.mem b0 (gNatCar H bud env U v) →
      H.mem b1 (gNatCar H bud env U v) →
      H.mem (gPi H bud env U v (gNatType H bud env U v) fun w =>
        gPi H bud env U v (gWpType H bud env U v s b0 b1 w) fun _ => gSort H bud env U v l)
        (gSortCar H bud env U v u1) := fun hs hb0 hb1 =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero) (w := u0) trivial
      ⟨trivial, hwl⟩ H.inBound_one hBu0 hNM (fun _ hw => hM0 hs hb0 hb1 (hCarN ▸ hw))).2
  have hM2 : ∀ {s b0}, H.mem s (gNatCar H bud env U v) → H.mem b0 (gNatCar H bud env U v) →
      H.mem (gPi H bud env U v (gBATy H bud env U v) fun b1 =>
        gPi H bud env U v (gNatType H bud env U v) fun w =>
          gPi H bud env U v (gWpType H bud env U v s b0 b1 w) fun _ => gSort H bud env U v l)
        (gSortCar H bud env U v u2) := fun hs hb0 =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero) (w := u1) trivial
      ⟨trivial, ⟨trivial, hwl⟩⟩ H.inBound_one hBu1 hBAM (fun _ hb1 => hM1 hs hb0 (hCarBA ▸ hb1))).2
  have hM3 : ∀ {s}, H.mem s (gNatCar H bud env U v) →
      H.mem (gPi H bud env U v (gBATy H bud env U v) fun b0 =>
        gPi H bud env U v (gBATy H bud env U v) fun b1 =>
          gPi H bud env U v (gNatType H bud env U v) fun w =>
            gPi H bud env U v (gWpType H bud env U v s b0 b1 w) fun _ => gSort H bud env U v l)
        (gSortCar H bud env U v u3) := fun hs =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero) (w := u2) trivial
      ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩ H.inBound_one hBu2 hBAM
      (fun _ hb0 => hM2 hs (hCarBA ▸ hb0))).2
  have hSmotM : H.mem Smot (gSortCar H bud env U v u4) :=
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero) (w := u3) trivial
      ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩ H.inBound_one hBu3 hStrM
      (fun _ hs => hM3 (hCarStr ▸ hs))).2
  have hAppM : ∀ {mot s b0 b1 w h}, H.mem mot (gEffCar H bud env U v Smot) →
      H.mem s (gNatCar H bud env U v) → H.mem b0 (gNatCar H bud env U v) →
      H.mem b1 (gNatCar H bud env U v) → H.mem w (gNatCar H bud env U v) →
      H.mem h (gEffCar H bud env U v (gWpType H bud env U v s b0 b1 w)) →
      H.mem (gApp H (gApp H (gApp H (gApp H (gApp H mot s) b0) b1) w) h)
        (gSortCar H bud env U v l) := fun hm hs hb0 hb1 hw hh => by
    have h1 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u3) trivial
      ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩ H.inBound_one hBu3 hStrM
      (fun _ hs' => hM3 (hCarStr ▸ hs')) hm (hCarStr.symm ▸ hs)
    have h2 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u2) trivial
      ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩ H.inBound_one hBu2 hBAM
      (fun _ hb0' => hM2 hs (hCarBA ▸ hb0')) h1 (hCarBA.symm ▸ hb0)
    have h3 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u1) trivial
      ⟨trivial, ⟨trivial, hwl⟩⟩ H.inBound_one hBu1 hBAM
      (fun _ hb1' => hM1 hs hb0 (hCarBA ▸ hb1')) h2 (hCarBA.symm ▸ hb1)
    have h4 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u0) trivial
      ⟨trivial, hwl⟩ H.inBound_one hBu0 hNM
      (fun _ hw' => hM0 hs hb0 hb1 (hCarN ▸ hw')) h3 (hCarN.symm ▸ hw)
    have h5 := gApp_mem_gPi H bud env U v hcl hvPos (u := .zero) (w := .succ l) trivial hwl
      H.inBound_zero hBs (gWpType_mem_gSortCar H bud env U v hcl hE hs hb0 hb1 hw).2
      (fun _ _ => hSlM) h4 hh
    rwa [gEffCar_gSort H bud env U v hwl hBl] at h5
  refine ⟨hSmotM, fun hm hs hb0 hb1 hw hh => hAppM hm hs hb0 hb1 hw hh,
    fun {mot Δ em s b0 b1 w h es eb0 eb1 ew eh} hm hRm hs hRs hb0 hRb0 hb1 hRb1 hw hRw hh hRh => ?_⟩
  have h1 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u3) trivial
    ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩ H.inBound_one hBu3 hStrM
    (fun _ hs' => hM3 (hCarStr ▸ hs')) hm (hCarStr.symm ▸ hs)
  have h2 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u2) trivial
    ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩ H.inBound_one hBu2 hBAM
    (fun _ hb0' => hM2 hs (hCarBA ▸ hb0')) h1 (hCarBA.symm ▸ hb0)
  have h3 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u1) trivial
    ⟨trivial, ⟨trivial, hwl⟩⟩ H.inBound_one hBu1 hBAM
    (fun _ hb1' => hM1 hs hb0 (hCarBA ▸ hb1')) h2 (hCarBA.symm ▸ hb1)
  have h4 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u0) trivial
    ⟨trivial, hwl⟩ H.inBound_one hBu0 hNM (fun _ hw' => hM0 hs hb0 hb1 (hCarN ▸ hw')) h3
    (hCarN.symm ▸ hw)
  have r1 := gEffRel_gPi_elim H bud env U v hcl hvPos (u := .succ .zero) (w := u3) trivial
    ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩ H.inBound_one hBu3 hStrM
    (fun _ hs' => hM3 (hCarStr ▸ hs')) hm (hCarStr.symm ▸ hs) hRm hRs
  have r2 := gEffRel_gPi_elim H bud env U v hcl hvPos (u := .succ .zero) (w := u2) trivial
    ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩ H.inBound_one hBu2 hBAM
    (fun _ hb0' => hM2 hs (hCarBA ▸ hb0')) h1 (hCarBA.symm ▸ hb0) r1 hRb0
  have r3 := gEffRel_gPi_elim H bud env U v hcl hvPos (u := .succ .zero) (w := u1) trivial
    ⟨trivial, ⟨trivial, hwl⟩⟩ H.inBound_one hBu1 hBAM
    (fun _ hb1' => hM1 hs hb0 (hCarBA ▸ hb1')) h2 (hCarBA.symm ▸ hb1) r2 hRb1
  have r4 := gEffRel_gPi_elim H bud env U v hcl hvPos (u := .succ .zero) (w := u0) trivial
    ⟨trivial, hwl⟩ H.inBound_one hBu0 hNM (fun _ hw' => hM0 hs hb0 hb1 (hCarN ▸ hw')) h3
    (hCarN.symm ▸ hw) r3 hRw
  have r5 := gEffRel_gPi_elim H bud env U v hcl hvPos (u := .zero) (w := .succ l) trivial hwl
    H.inBound_zero hBs (gWpType_mem_gSortCar H bud env U v hcl hE hs hb0 hb1 hw).2
    (fun _ _ => hSlM) h4 hh r4 hRh
  rw [gEffRel_gSort H bud env U v hwl hBl (hAppM hm hs hb0 hb1 hw hh)] at r5
  simpa [VExpr.apps, List.foldl_cons, List.foldl_nil] using r5

theorem gWp_mot_syn (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    {symNat b0Nat b1Nat workCap : Nat} (hE : GWpEnv bud env symNat b0Nat b1Nat workCap)
    (hB2 : InBound 2) {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1))
    (Δ : List VExpr) :
    let Smot := gPi H bud env U v (gStrTy H bud env U v) fun s =>
      gPi H bud env U v (gBATy H bud env U v) fun b0 =>
        gPi H bud env U v (gBATy H bud env U v) fun b1 =>
          gPi H bud env U v (gNatType H bud env U v) fun w =>
            gPi H bud env U v (gWpType H bud env U v s b0 b1 w) fun _ => gSort H bud env U v l
    decKSet H (gSyn H Smot) Δ (wpMotTyK.instL [l]) := by
  intro Smot
  have hBu0 : InBound ((VLevel.imax .zero (.succ l)).eval v) := inBound_imax H H.inBound_zero hBs
  have hBu1 : InBound ((VLevel.imax (.succ .zero) (.imax .zero (.succ l))).eval v) :=
    inBound_imax H H.inBound_one hBu0
  have hBu2 : InBound ((VLevel.imax (.succ .zero) (.imax (.succ .zero)
      (.imax .zero (.succ l)))).eval v) := inBound_imax H H.inBound_one hBu1
  have hBu3 : InBound ((VLevel.imax (.succ .zero) (.imax (.succ .zero)
      (.imax (.succ .zero) (.imax .zero (.succ l))))).eval v) := inBound_imax H H.inBound_one hBu2
  have hBu4 : InBound ((VLevel.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
      (.imax (.succ .zero) (.imax .zero (.succ l)))))).eval v) := inBound_imax H H.inBound_one hBu3
  let M0 : VName → List VLevel → H.Val := fun c _ =>
    if c = vNameNativeBinWp then gWpVal H bud env U v
    else if c = vNameByteArray then gBATy H bud env U v
    else if c = vNameUInt64W then gNatType H bud env U v
    else if c = vNameString then gStrTy H bud env U v
    else if c = vNameNat then gNatType H bud env U v
    else H.empty
  let P : VName → List VLevel → Prop := fun c ls =>
    (c = vNameString ∨ c = vNameByteArray ∨ c = vNameUInt64W ∨ c = vNameNativeBinWp) ∧ ls = []
  have hne1 : ∀ s1 s2 : String, s1 ≠ s2 → VName.mkStr1 s1 ≠ VName.mkStr1 s2 := fun s1 s2 hne h => by
    injection h with _ h'; exact hne (String.toUTF8_toList_inj h')
  have hMN0 : M0 vNameNat [] = gNatType H bud env U v := by
    simp [M0, hne1 "Nat" "NativeBinWp" (by decide), hne1 "Nat" "ByteArray" (by decide),
      hne1 "Nat" "UInt64" (by decide), hne1 "Nat" "String" (by decide),
      vNameNat, vNameNativeBinWp, vNameByteArray, vNameUInt64W, vNameString]
  have hMStr0 : M0 vNameString [] = gStrTy H bud env U v := by
    simp [M0, hne1 "String" "NativeBinWp" (by decide), hne1 "String" "ByteArray" (by decide),
      hne1 "String" "UInt64" (by decide), vNameNativeBinWp, vNameByteArray, vNameUInt64W,
      vNameString]
  have hMU0 : M0 vNameUInt64W [] = gNatType H bud env U v := by
    simp [M0, hne1 "UInt64" "NativeBinWp" (by decide), hne1 "UInt64" "ByteArray" (by decide),
      vNameNativeBinWp, vNameByteArray, vNameUInt64W]
  have hMBA0 : M0 vNameByteArray [] = gBATy H bud env U v := by
    simp [M0, hne1 "ByteArray" "NativeBinWp" (by decide), vNameNativeBinWp, vNameByteArray]
  have hMWp0 : M0 vNameNativeBinWp [] = gWpVal H bud env U v := by simp [M0]
  have hOk : ∀ {c ci ls'}, env.constants c = some ci → ls'.length = ci.uvars →
      (∀ l' ∈ ls', l'.WF U) → bud.okConst c (ls'.map (VLevel.eval v)) → P c ls' →
      GConstOkAt H bud env U v M0 c ci ls' := by
    rintro c ci ls' hc _ _ _ ⟨rfl | rfl | rfl | rfl, rfl⟩
    · rw [hE.hStr.hcT] at hc; injection hc with hci; subst hci
      exact gStruct1_const_ok H bud env U v 5 vNameString vNameStringMk hcl hvPos hE.hStr hMStr0
        hB2
    · rw [hE.hBA.hcT] at hc; injection hc with hci; subst hci
      exact gStruct1_const_ok H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hvPos hE.hBA
        hMBA0 hB2
    · rw [hE.hcU] at hc; injection hc with hci; subst hci
      exact gUInt64_const_ok H bud env U v hcl hvPos hE.hStr.hcN hE.hStr.hcS hE.hdU hE.hStr.hokN
        hE.hStr.hokS hE.hokDU hMN0 hMU0 hB2
    · rw [hE.hcWp] at hc; injection hc with hci; subst hci
      exact gWp_const_ok H bud env U v hcl hvPos hE hMN0 hMStr0 hMU0 hMBA0 hMWp0 hB2
  let Γ4 := [VExpr.const vNameUInt64W [], .const vNameByteArray [], .const vNameByteArray [],
    .const vNameString []]
  have hWp4 : HasTypeBPure H bud env U v M0 P Γ4
      (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
      (.sort .zero) := by
    have h0 : HasTypeBPure H bud env U v M0 P Γ4 (.const vNameNativeBinWp []) wpIndTyK :=
      .const hE.hcWp rfl (fun _ h => nomatch h) hE.hokWp ⟨Or.inr (Or.inr (Or.inr rfl)), rfl⟩
    have h1 := HasTypeBPure.app h0 (by
      simpa [Γ4, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U)
        (v := v) (M := M0) (Pconst := P) (Γ := Γ4) (.succ (.succ (.succ .zero))))
    simp [VExpr.inst] at h1
    have h2 := HasTypeBPure.app h1 (by
      simpa [Γ4, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U)
        (v := v) (M := M0) (Pconst := P) (Γ := Γ4) (.succ (.succ .zero)))
    simp [VExpr.inst] at h2
    have h3 := HasTypeBPure.app h2 (by
      simpa [Γ4, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U)
        (v := v) (M := M0) (Pconst := P) (Γ := Γ4) (.succ .zero))
    simp [VExpr.inst] at h3
    have h4 := HasTypeBPure.app h3 (by
      simpa [Γ4, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U)
        (v := v) (M := M0) (Pconst := P) (Γ := Γ4) .zero)
    simpa [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using h4
  have hTyEq : wpMotTyK.instL [l] =
      .forallE (.const vNameString []) (.forallE (.const vNameByteArray [])
        (.forallE (.const vNameByteArray []) (.forallE (.const vNameUInt64W [])
          (.forallE (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
            (.sort l))))) := by
    simp [wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, VLevel.inst]
  let u4 := VLevel.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
    (.imax (.succ .zero) (.imax .zero (.succ l)))))
  have hTyP : HasTypeBPure H bud env U v M0 P [] (wpMotTyK.instL [l]) (.sort u4) := by
    rw [hTyEq]
    exact .forallE (u := .succ .zero) (w := .imax (.succ .zero) (.imax (.succ .zero)
        (.imax (.succ .zero) (.imax .zero (.succ l))))) trivial
      ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩ H.inBound_one hBu3
      (.const hE.hStr.hcT rfl (fun _ h => nomatch h) hE.hStr.hokT ⟨Or.inl rfl, rfl⟩)
      (.forallE (u := .succ .zero) (w := .imax (.succ .zero) (.imax (.succ .zero)
          (.imax .zero (.succ l)))) trivial ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩ H.inBound_one hBu2
        (.const hE.hBA.hcT rfl (fun _ h => nomatch h) hE.hBA.hokT ⟨Or.inr (Or.inl rfl), rfl⟩)
        (.forallE (u := .succ .zero) (w := .imax (.succ .zero) (.imax .zero (.succ l))) trivial
          ⟨trivial, ⟨trivial, hwl⟩⟩ H.inBound_one hBu1
          (.const hE.hBA.hcT rfl (fun _ h => nomatch h) hE.hBA.hokT ⟨Or.inr (Or.inl rfl), rfl⟩)
          (.forallE (u := .succ .zero) (w := .imax .zero (.succ l)) trivial ⟨trivial, hwl⟩
            H.inBound_one hBu0
            (.const hE.hcU rfl (fun _ h => nomatch h) hE.hokU ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩)
            (.forallE (u := .zero) (w := .succ l) trivial hwl H.inBound_zero hBs hWp4
              (.sort hwl hBs)))))
  obtain ⟨_, _, hSp⟩ := gConst_ty_ok_of_pure H bud env U v hcl hvPos hOk (uT := u4)
    ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwl⟩⟩⟩⟩⟩ hBu4 hTyP
  have hEv : gEval H bud env U v M0 [] (wpMotTyK.instL [l]) = Smot := by
    rw [hTyEq]
    simp only [Smot, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, hMStr0, hMBA0, hMU0,
      hMWp0, List.getD_cons_zero, List.getD_cons_succ]
    refine gPi_congr H bud env U v fun s hs => gPi_congr H bud env U v fun b0 hb0 =>
      gPi_congr H bud env U v fun b1 hb1 => gPi_congr H bud env U v fun w hw => ?_
    unfold gWpVal
    rw [gApp_gLam H bud env U v hs, gApp_gLam H bud env U v hb0, gApp_gLam H bud env U v hb1,
      gApp_gLam H bud env U v hw]
  have hSmotM := (gWp_mot_aux H bud env U v hcl hvPos hE hwl hBs).1
  have hclM : (wpMotTyK.instL [l]).ClosedN 0 := (IsDefEqB.closedN hcl (hTyP.to_hasTypeB hcl)).1
  have h1 := gSpineSyn_of_isGType H bud env U v M0
    (hEv.symm ▸ isGType_of_mem_gSortCar H bud env U v hBu4 hSmotM) (hSp Δ)
  rwa [instSub_closed hclM, hEv] at h1

theorem gWpRec_app_isDefEqB (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    {symNat b0Nat b1Nat workCap : Nat} (hE : GWpEnv bud env symNat b0Nat b1Nat workCap)
    {l1 l2 : VLevel} (hw1 : l1.WF U) (hw2 : l2.WF U) (heq : l1.Equiv l2)
    (hBs : InBound (l1.eval v + 1)) (hokRec : bud.okConst vNameNativeBinWp.mkRec [l1.eval v])
    (hMotSyn : ∀ Δ, decKSet H (gSyn H (gPi H bud env U v (gStrTy H bud env U v) fun s =>
      gPi H bud env U v (gBATy H bud env U v) fun b0 =>
        gPi H bud env U v (gBATy H bud env U v) fun b1 =>
          gPi H bud env U v (gNatType H bud env U v) fun w =>
            gPi H bud env U v (gWpType H bud env U v s b0 b1 w) fun _ =>
              gSort H bud env U v l1)) Δ (wpMotTyK.instL [l1]))
    {mot minor s b0 b1 w h : H.Val}
    (hm : H.mem mot (gEffCar H bud env U v (gPi H bud env U v (gStrTy H bud env U v) fun s' =>
      gPi H bud env U v (gBATy H bud env U v) fun b0' =>
        gPi H bud env U v (gBATy H bud env U v) fun b1' =>
          gPi H bud env U v (gNatType H bud env U v) fun w' =>
            gPi H bud env U v (gWpType H bud env U v s' b0' b1' w') fun _ =>
              gSort H bud env U v l1)))
    (hmin : H.mem minor (gEffCar H bud env U v (gApp H (gApp H (gApp H (gApp H (gApp H mot
      (gNatElem H symNat H.empty)) (gNatElem H b0Nat H.empty)) (gNatElem H b1Nat H.empty))
      (gNatElem H workCap H.empty)) H.empty)))
    (hs : H.mem s (gNatCar H bud env U v)) (hb0 : H.mem b0 (gNatCar H bud env U v))
    (hb1 : H.mem b1 (gNatCar H bud env U v)) (hw : H.mem w (gNatCar H bud env U v))
    (hh : H.mem h (gEffCar H bud env U v (gWpType H bud env U v s b0 b1 w)))
    {Δ : List VExpr} {em1 em2 emin1 emin2 es1 es2 eb01 eb02 eb11 eb12 ew1 ew2 eh1 eh2 T : VExpr}
    (hRm1 : gEffRel H bud env U v (gPi H bud env U v (gStrTy H bud env U v) fun s' =>
      gPi H bud env U v (gBATy H bud env U v) fun b0' =>
        gPi H bud env U v (gBATy H bud env U v) fun b1' =>
          gPi H bud env U v (gNatType H bud env U v) fun w' =>
            gPi H bud env U v (gWpType H bud env U v s' b0' b1' w') fun _ =>
              gSort H bud env U v l1) mot Δ em1)
    (hRm2 : gEffRel H bud env U v (gPi H bud env U v (gStrTy H bud env U v) fun s' =>
      gPi H bud env U v (gBATy H bud env U v) fun b0' =>
        gPi H bud env U v (gBATy H bud env U v) fun b1' =>
          gPi H bud env U v (gNatType H bud env U v) fun w' =>
            gPi H bud env U v (gWpType H bud env U v s' b0' b1' w') fun _ =>
              gSort H bud env U v l1) mot Δ em2)
    (hRmin1 : gEffRel H bud env U v (gApp H (gApp H (gApp H (gApp H (gApp H mot
      (gNatElem H symNat H.empty)) (gNatElem H b0Nat H.empty)) (gNatElem H b1Nat H.empty))
      (gNatElem H workCap H.empty)) H.empty) minor Δ emin1)
    (hRmin2 : gEffRel H bud env U v (gApp H (gApp H (gApp H (gApp H (gApp H mot
      (gNatElem H symNat H.empty)) (gNatElem H b0Nat H.empty)) (gNatElem H b1Nat H.empty))
      (gNatElem H workCap H.empty)) H.empty) minor Δ emin2)
    (hRs1 : gEffRel H bud env U v (gStrTy H bud env U v) s Δ es1)
    (hRs2 : gEffRel H bud env U v (gStrTy H bud env U v) s Δ es2)
    (hRb01 : gEffRel H bud env U v (gBATy H bud env U v) b0 Δ eb01)
    (hRb02 : gEffRel H bud env U v (gBATy H bud env U v) b0 Δ eb02)
    (hRb11 : gEffRel H bud env U v (gBATy H bud env U v) b1 Δ eb11)
    (hRb12 : gEffRel H bud env U v (gBATy H bud env U v) b1 Δ eb12)
    (hRw1 : gEffRel H bud env U v (gNatType H bud env U v) w Δ ew1)
    (hRw2 : gEffRel H bud env U v (gNatType H bud env U v) w Δ ew2)
    (hRh1 : gEffRel H bud env U v (gWpType H bud env U v s b0 b1 w) h Δ eh1)
    (hRh2 : gEffRel H bud env U v (gWpType H bud env U v s b0 b1 w) h Δ eh2)
    (hTS : decKSet H (gSyn H (gApp H (gApp H (gApp H (gApp H (gApp H mot s) b0) b1) w) h)) Δ T) :
    IsDefEqB InBound bud env U v Δ
      (VExpr.apps (.const vNameNativeBinWp.mkRec [l1]) [em1, emin1, es1, eb01, eb11, ew1, eh1])
      (VExpr.apps (.const vNameNativeBinWp.mkRec [l2]) [em2, emin2, es2, eb02, eb12, ew2, eh2])
      T := by
  have hBl := H.inBound_down (Nat.le_succ _) hBs
  have hBu4 : InBound ((VLevel.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
      (.imax (.succ .zero) (.imax .zero (.succ l1)))))).eval v) :=
    inBound_imax H H.inBound_one (inBound_imax H H.inBound_one (inBound_imax H H.inBound_one
      (inBound_imax H H.inBound_one (inBound_imax H H.inBound_zero hBs))))
  obtain ⟨hSmotM, hAppM, hAppSyn⟩ := gWp_mot_aux H bud env U v hcl hvPos hE hw1 hBs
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
  have hCtorRel : gEffRel H bud env U v (gWpType H bud env U v (gNatElem H symNat H.empty)
      (gNatElem H b0Nat H.empty) (gNatElem H b1Nat H.empty) (gNatElem H workCap H.empty))
      H.empty Δ (.const vNameNativeBinWpCtor []) := by
    unfold gWpType
    rw [gEffRel_gPropType_iff H bud env U v hcl
      (gWpSynP_isTySyn H bud env U v hcl hE (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat)
        (hNatM workCap))]
    refine ⟨wpCtorTyK symNat b0Nat b1Nat workCap,
      gWpSynP_self H bud env U v hcl hE (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat) (hNatM workCap)
        (gEffRel_struct1Lit H bud env U v hcl hE hE.hStr Δ symNat)
        (gEffRel_struct1Lit H bud env U v hcl hE hE.hBA Δ b0Nat)
        (gEffRel_struct1Lit H bud env U v hcl hE hE.hBA Δ b1Nat)
        (gEffRel_trNatLit H bud env U v hcl hE Δ workCap),
      by simpa [HasTypeB, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
          vSymExpr_instL, vBAExpr_instL, trNatLit_instL] using
        IsDefEqB.constDF (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v) (Γ := Δ)
          (ls1 := []) (ls2 := []) hE.hcCtor rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
          .nil hE.hokCtor⟩
  have hStrSyn : decKSet H (gSyn H (gStrTy H bud env U v)) Δ (.const vNameString []) := by
    unfold gStrTy gStruct1Type; rw [gSyn_gType]
    exact gStruct1Syn_self H bud env U v vNameString hE.hStr.hcT hE.hStr.hokT Δ
  have hBASyn : decKSet H (gSyn H (gBATy H bud env U v)) Δ (.const vNameByteArray []) := by
    unfold gBATy gStruct1Type; rw [gSyn_gType]
    exact gStruct1Syn_self H bud env U v vNameByteArray hE.hBA.hcT hE.hBA.hokT Δ
  have hm12 := gEffRel_defeq_of_mem H bud env U v hBu4 hSmotM hm hRm1 hRm2 (hMotSyn Δ)
  have hmin12 := gEffRel_defeq_of_mem H bud env U v hBl
    (hAppM hm (hNatM symNat) (hNatM b0Nat) (hNatM b1Nat) (hNatM workCap) hCtorM) hmin hRmin1 hRmin2
    (hAppSyn hm hRm1 (hNatM symNat) (gEffRel_struct1Lit H bud env U v hcl hE hE.hStr Δ symNat)
      (hNatM b0Nat) (gEffRel_struct1Lit H bud env U v hcl hE hE.hBA Δ b0Nat)
      (hNatM b1Nat) (gEffRel_struct1Lit H bud env U v hcl hE hE.hBA Δ b1Nat)
      (hNatM workCap) (gEffRel_trNatLit H bud env U v hcl hE Δ workCap) hCtorM hCtorRel)
  have hs12 := gEffRel_defeq_of_mem H bud env U v (l := .succ .zero) H.inBound_one hStrM
    (hCarStr.symm ▸ hs) hRs1 hRs2 hStrSyn
  have hb012 := gEffRel_defeq_of_mem H bud env U v (l := .succ .zero) H.inBound_one hBAM
    (hCarBA.symm ▸ hb0) hRb01 hRb02 hBASyn
  have hb112 := gEffRel_defeq_of_mem H bud env U v (l := .succ .zero) H.inBound_one hBAM
    (hCarBA.symm ▸ hb1) hRb11 hRb12 hBASyn
  have hw12 := gEffRel_defeq_of_mem H bud env U v (l := .succ .zero) H.inBound_one hNM
    (hCarN.symm ▸ hw) hRw1 hRw2 (gNatSyn_u64 H bud env U v hE Δ)
  have hh12 := gEffRel_defeq_of_mem H bud env U v (l := .zero) H.inBound_zero
    (gWpType_mem_gSortCar H bud env U v hcl hE hs hb0 hb1 hw).2 hh hRh1 hRh2
    (gWpType_syn_self H bud env U v hcl hE hs hb0 hb1 hw hRs1 hRb01 hRb11 hRw1)
  have hRecDF : IsDefEqB InBound bud env U v Δ (.const vNameNativeBinWp.mkRec [l1])
      (.const vNameNativeBinWp.mkRec [l2]) ((wpRecTyK symNat b0Nat b1Nat workCap).instL [l1]) :=
    .constDF hE.hcRec rfl rfl (fun _ h => by simp at h; exact h ▸ hw1)
      (fun _ h => by simp at h; exact h ▸ hw2) (.cons heq .nil) (by simpa using hokRec)
  have hL : ∀ (e a : VExpr) (n : Nat), (e.liftN (n + 1) 0).inst a n = e.liftN n 0 :=
    fun e a n => VExpr.inst_liftN_ge e a n 0 n (Nat.zero_le _) (by omega)
  simp only [wpRecTyK, wpMotTyK, wpMinorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil,
    VExpr.instL, VLevel.inst, vSymExpr_instL, vBAExpr_instL, trNatLit_instL,
    List.map_nil, List.getD_cons_zero] at hRecDF
  have h1 := IsDefEqB.appDF hRecDF (by
    simpa [wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, VLevel.inst,
      List.map_nil, List.getD_cons_zero] using hm12)
  simp [VExpr.inst, vSymExpr_inst, vBAExpr_inst, trNatLit_inst, VExpr.liftN_zero] at h1
  have h2 := IsDefEqB.appDF h1 (by
    simpa [vSymExpr, vBAExpr, VExpr.apps, List.foldl_cons, List.foldl_nil] using hmin12)
  simp [VExpr.inst, hL] at h2
  have h3 := IsDefEqB.appDF h2 hs12; simp [VExpr.inst, hL] at h3
  have h4 := IsDefEqB.appDF h3 hb012; simp [VExpr.inst, hL] at h4
  have h5 := IsDefEqB.appDF h4 hb112; simp [VExpr.inst, hL] at h5
  have h6 := IsDefEqB.appDF h5 hw12; simp [VExpr.inst, hL, VExpr.liftN_zero] at h6
  have h7 : IsDefEqB InBound bud env U v Δ
      (VExpr.apps (.const vNameNativeBinWp.mkRec [l1]) [em1, emin1, es1, eb01, eb11, ew1, eh1])
      (VExpr.apps (.const vNameNativeBinWp.mkRec [l2]) [em2, emin2, es2, eb02, eb12, ew2, eh2])
      (VExpr.apps em1 [es1, eb01, eb11, ew1, eh1]) := by
    have h7' := IsDefEqB.appDF h6
      (by simpa [VExpr.apps, List.foldl_cons, List.foldl_nil] using hh12)
    simpa [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, VExpr.inst_liftN,
      VExpr.liftN_zero] using h7'
  exact (gSyn_tyEqGen_of_mem H bud env U v (hAppM hm hs hb0 hb1 hw hh)
    (hAppSyn hm hRm1 hs hRs1 hb0 hRb01 hb1 hRb11 hw hRw1 hh hRh1) hTS).transfer_isDefEqB hBl h7

@[expose] def wpRecNeutSyn (symNat b0Nat b1Nat workCap : Nat) (l : VLevel)
    (mot minor s b0 b1 w h : H.Val) (Δ : List VExpr) (e : VExpr) : Prop :=
  let Smot := gPi H bud env U v (gStrTy H bud env U v) fun s' =>
    gPi H bud env U v (gBATy H bud env U v) fun b0' =>
      gPi H bud env U v (gBATy H bud env U v) fun b1' =>
        gPi H bud env U v (gNatType H bud env U v) fun w' =>
          gPi H bud env U v (gWpType H bud env U v s' b0' b1' w') fun _ => gSort H bud env U v l
  ∃ em emin es eb0 eb1 ew eh T,
    gEffRel H bud env U v Smot mot Δ em ∧
    gEffRel H bud env U v (gApp H (gApp H (gApp H (gApp H (gApp H mot
      (gNatElem H symNat H.empty)) (gNatElem H b0Nat H.empty)) (gNatElem H b1Nat H.empty))
      (gNatElem H workCap H.empty)) H.empty) minor Δ emin ∧
    gEffRel H bud env U v (gStrTy H bud env U v) s Δ es ∧
    gEffRel H bud env U v (gBATy H bud env U v) b0 Δ eb0 ∧
    gEffRel H bud env U v (gBATy H bud env U v) b1 Δ eb1 ∧
    gEffRel H bud env U v (gNatType H bud env U v) w Δ ew ∧
    gEffRel H bud env U v (gWpType H bud env U v s b0 b1 w) h Δ eh ∧
    decKSet H (gSyn H (gApp H (gApp H (gApp H (gApp H (gApp H mot s) b0) b1) w) h)) Δ T ∧
    IsDefEqB InBound bud env U v Δ e
      (VExpr.apps (.const vNameNativeBinWp.mkRec [l]) [em, emin, es, eb0, eb1, ew, eh]) T

@[expose] noncomputable def gWpRecVal (symNat b0Nat b1Nat workCap : Nat) (l : VLevel) : H.Val :=
  let Smot := gPi H bud env U v (gStrTy H bud env U v) fun s' =>
    gPi H bud env U v (gBATy H bud env U v) fun b0' =>
      gPi H bud env U v (gBATy H bud env U v) fun b1' =>
        gPi H bud env U v (gNatType H bud env U v) fun w' =>
          gPi H bud env U v (gWpType H bud env U v s' b0' b1' w') fun _ => gSort H bud env U v l
  gLam H bud env U v Smot fun mot =>
    gLam H bud env U v (gApp H (gApp H (gApp H (gApp H (gApp H mot
      (gNatElem H symNat H.empty)) (gNatElem H b0Nat H.empty)) (gNatElem H b1Nat H.empty))
      (gNatElem H workCap H.empty)) H.empty) fun minor =>
      gLam H bud env U v (gStrTy H bud env U v) fun s =>
        gLam H bud env U v (gBATy H bud env U v) fun b0 =>
          gLam H bud env U v (gBATy H bud env U v) fun b1 =>
            gLam H bud env U v (gNatType H bud env U v) fun w =>
              gLam H bud env U v (gWpType H bud env U v s b0 b1 w) fun h =>
                @ite _ (s = gNatElem H symNat H.empty ∧ b0 = gNatElem H b0Nat H.empty ∧
                    b1 = gNatElem H b1Nat H.empty ∧ w = gNatElem H workCap H.empty)
                  (Classical.propDecidable _) minor
                  (gEffRefl H bud env U v (gApp H (gApp H (gApp H (gApp H (gApp H mot s) b0) b1) w)
                    h) (encKSet H (wpRecNeutSyn H bud env U v symNat b0Nat b1Nat workCap l mot
                    minor s b0 b1 w h)))

theorem gWpRecVal_congr (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    {symNat b0Nat b1Nat workCap : Nat} (hE : GWpEnv bud env symNat b0Nat b1Nat workCap)
    (hB2 : InBound 2) {l1 l2 : VLevel} (hw1 : l1.WF U) (hw2 : l2.WF U) (heq : l1.Equiv l2)
    (hBs : InBound (l1.eval v + 1)) (hokRec : bud.okConst vNameNativeBinWp.mkRec [l1.eval v]) :
    gWpRecVal H bud env U v symNat b0Nat b1Nat workCap l1 =
    gWpRecVal H bud env U v symNat b0Nat b1Nat workCap l2 := by
  have hBl := H.inBound_down (Nat.le_succ _) hBs
  have hSl := gSort_congr_lvl H bud env U v hw1 hw2 heq hBl
  have hCarStr := gEffCar_gStruct1Type H bud env U v 5 vNameString vNameStringMk hcl hE.hStr
  have hCarBA := gEffCar_gStruct1Type H bud env U v 6 vNameByteArray vNameByteArrayMk hcl hE.hBA
  have hCarN := gEffCar_gNatType H bud env U v hcl hE.hStr.hcN hE.hStr.hcS hE.hStr.hokN hE.hStr.hokS
  have hMotSyn := gWp_mot_syn H bud env U v hcl hvPos hE hB2 hw1 hBs
  unfold gWpRecVal; simp only [hSl]
  refine gLam_congr H bud env U v fun mot hm => gLam_congr H bud env U v fun minor hmin =>
    gLam_congr H bud env U v fun s hs => gLam_congr H bud env U v fun b0 hb0 =>
    gLam_congr H bud env U v fun b1 hb1 => gLam_congr H bud env U v fun w hw =>
    gLam_congr H bud env U v fun h hh => ?_
  by_cases hEq : s = gNatElem H symNat H.empty ∧ b0 = gNatElem H b0Nat H.empty ∧
      b1 = gNatElem H b1Nat H.empty ∧ w = gNatElem H workCap H.empty
  · simp [hEq]
  · simp only [ite_eq_right hEq]; congr 1; apply encKSet_ext; intro Δ e
    have hm1 : H.mem mot (gEffCar H bud env U v (gPi H bud env U v (gStrTy H bud env U v) fun s' =>
        gPi H bud env U v (gBATy H bud env U v) fun b0' =>
          gPi H bud env U v (gBATy H bud env U v) fun b1' =>
            gPi H bud env U v (gNatType H bud env U v) fun w' =>
              gPi H bud env U v (gWpType H bud env U v s' b0' b1' w') fun _ =>
                gSort H bud env U v l1)) := by simpa only [hSl] using hm
    constructor
    · rintro ⟨em, emin, es, eb0, eb1, ew, eh, T, hRm, hRmin, hRs, hRb0, hRb1, hRw, hRh, hT, he⟩
      refine ⟨em, emin, es, eb0, eb1, ew, eh, T, by simpa only [hSl] using hRm, hRmin, hRs, hRb0,
        hRb1, hRw, hRh, hT, .trans he ?_⟩
      exact gWpRec_app_isDefEqB H bud env U v hcl hvPos hE hw1 hw2 heq hBs hokRec hMotSyn hm1 hmin
        (hCarStr ▸ hs) (hCarBA ▸ hb0) (hCarBA ▸ hb1) (hCarN ▸ hw) hh hRm hRm hRmin hRmin hRs hRs
        hRb0 hRb0 hRb1 hRb1 hRw hRw hRh hRh hT
    · rintro ⟨em, emin, es, eb0, eb1, ew, eh, T, hRm, hRmin, hRs, hRb0, hRb1, hRw, hRh, hT, he⟩
      have hRm1 : gEffRel H bud env U v (gPi H bud env U v (gStrTy H bud env U v) fun s' =>
          gPi H bud env U v (gBATy H bud env U v) fun b0' =>
            gPi H bud env U v (gBATy H bud env U v) fun b1' =>
              gPi H bud env U v (gNatType H bud env U v) fun w' =>
                gPi H bud env U v (gWpType H bud env U v s' b0' b1' w') fun _ =>
                  gSort H bud env U v l1) mot Δ em := by simpa only [hSl] using hRm
      refine ⟨em, emin, es, eb0, eb1, ew, eh, T, hRm1, hRmin, hRs, hRb0, hRb1, hRw, hRh, hT,
        .trans he (.symm ?_)⟩
      exact gWpRec_app_isDefEqB H bud env U v hcl hvPos hE hw1 hw2 heq hBs hokRec hMotSyn hm1 hmin
        (hCarStr ▸ hs) (hCarBA ▸ hb0) (hCarBA ▸ hb1) (hCarN ▸ hw) hh hRm1 hRm1 hRmin hRmin hRs hRs
        hRb0 hRb0 hRb1 hRb1 hRw hRw hRh hRh hT

end GWpSec

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 GWpEnv
#assert_std3 gStrTy
#assert_std3 gBATy
#assert_std3 hasTypeB_trNatLit
#assert_std3 gEffRel_trNatLit
#assert_std3 gEffRel_struct1Lit
#assert_std3 gNatSyn_u64
#assert_std3 gWpTagP
#assert_std3 gWpSynP
#assert_std3 gWpType
#assert_std3 gWpType_ne_gFalseType
#assert_std3 gWpType_ne_gEqType
#assert_std3 gWpType_tag_inj
#assert_std3 gWp_app_isDefEqB
#assert_std3 gWpSynP_isTySyn
#assert_std3 gWpType_mem_gSortCar
#assert_std3 gWpSynP_self
#assert_std3 gWpType_syn_self
#assert_std3 gWpVal
#assert_std3 gWp_const_ok
#assert_std3 gWpCtor_const_ok
#assert_std3 gWp_mot_aux
#assert_std3 gWp_mot_syn
#assert_std3 gWpRec_app_isDefEqB
#assert_std3 wpRecNeutSyn
#assert_std3 gWpRecVal
#assert_std3 gWpRecVal_congr

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelWp
