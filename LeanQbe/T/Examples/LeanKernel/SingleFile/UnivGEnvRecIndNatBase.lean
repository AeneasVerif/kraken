/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvRecIndCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool
public import LeanQbe.T.Examples.LeanKernel.Spec.Cert
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Concrete Recursive `Nat` `GEnvModel` Extension (`SingleFile/UnivGEnvRecIndNatBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) glued W-type model for recursive `Nat`
(`vNatDecl`: `Nat`, `Nat.zero`, `Nat.succ`, dependent `Nat.rec.{u}` with BOTH `zero` and `succ`
iota rules):

1. **Glued Recursive `Nat` Carrier (`gNatType`, `gNatZero`, `gNatSuccNode`, `gNatNeutNode`)**:
   - Built inside `H.U 1` via `gWSet` (`H.wtype_exists`) hosting canonical `zero`, recursive
     `succ`-trees (including `succ` applied to neutral `Nat` terms!), and neutral leaves!
   - Tagged with `gIndTag H vNameNat [] [] []` (tag `3`), immediately yielding `pi_ind_disj`,
     `sort_ind_disj`, and `ind_inj` uniformly via `UnivGEnvRecIndCore`!
2. **Dependent Eliminator `gNatRecVal l` & Exact Recursive Iota Reduction**:
   - Defined via `Acc.rec` on `NatChild`: reduces `zero ↦ cz`, `succ x ↦ cs x (rec x)` literally
     (for ALL `x ∈ gNatCar`, including neutrals!), and reflects neutral `Nat` terms via `gEffRefl`.
3. **Compositional `GEnvModelOn` Extension (`gEnvModelOn_addNat`, `gEnvModel_addNat`)**:
   - Extends ANY prior `GEnvModelOn` across `vNatDecl.addInduct env0` uniformly in BOTH
     `boundedHierarchy8` (`budNat7`) AND `SemHierarchy (fun _ => True)` (`VBudget.top`)!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvRecIndNatBase

open scoped LeanQbe.T.BvHom
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvRecIndCore

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivGEnvRecIndNatBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. Exact Synthesized `Nat.rec` Type & Both Iota `VDefEq`s -/

/-- Exact recursor type `vNatDecl.recTypeExpr 0 (vNatDecl.types[0])`. -/
@[expose] def natRecTyB : VExpr :=
  .forallE (.forallE (.const vNameNat []) (.sort (.param 0)))
    (.forallE (.app (.bvar 0) (.const vNameNatZero []))
      (.forallE (.forallE (.const vNameNat [])
          (.forallE (.app (.bvar 2) (.bvar 0))
            (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
        (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0)))))

/-- Exact `Nat.rec` `zero` $\iota$-reduction `VDefEq`. -/
@[expose] def natIotaZeroDfB : VDefEq :=
  ⟨1,
    .lam (.forallE (.const vNameNat []) (.sort (.param 0)))
      (.lam (.app (.bvar 0) (.const vNameNatZero []))
        (.lam (.forallE (.const vNameNat [])
            (.forallE (.app (.bvar 2) (.bvar 0))
              (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
          (.app (.app (.app (.app (.const vNameNat.mkRec [.param 0]) (.bvar 2)) (.bvar 1))
            (.bvar 0)) (.const vNameNatZero [])))),
    .lam (.forallE (.const vNameNat []) (.sort (.param 0)))
      (.lam (.app (.bvar 0) (.const vNameNatZero []))
        (.lam (.forallE (.const vNameNat [])
            (.forallE (.app (.bvar 2) (.bvar 0))
              (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
          (.bvar 1))),
    .forallE (.forallE (.const vNameNat []) (.sort (.param 0)))
      (.forallE (.app (.bvar 0) (.const vNameNatZero []))
        (.forallE (.forallE (.const vNameNat [])
            (.forallE (.app (.bvar 2) (.bvar 0))
              (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
          (.app (.bvar 2) (.const vNameNatZero []))))⟩

/-- Exact `Nat.rec` `succ` $\iota$-reduction `VDefEq`. -/
@[expose] def natIotaSuccDfB : VDefEq :=
  ⟨1,
    .lam (.forallE (.const vNameNat []) (.sort (.param 0)))
      (.lam (.app (.bvar 0) (.const vNameNatZero []))
        (.lam (.forallE (.const vNameNat [])
            (.forallE (.app (.bvar 2) (.bvar 0))
              (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
          (.lam (.const vNameNat [])
            (.app (.app (.app (.app (.const vNameNat.mkRec [.param 0]) (.bvar 3)) (.bvar 2))
              (.bvar 1)) (.app (.const vNameNatSucc []) (.bvar 0)))))),
    .lam (.forallE (.const vNameNat []) (.sort (.param 0)))
      (.lam (.app (.bvar 0) (.const vNameNatZero []))
        (.lam (.forallE (.const vNameNat [])
            (.forallE (.app (.bvar 2) (.bvar 0))
              (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
          (.lam (.const vNameNat [])
            (.app (.app (.bvar 1) (.bvar 0))
              (.app (.app (.app (.app (.const vNameNat.mkRec [.param 0]) (.bvar 3)) (.bvar 2))
                (.bvar 1)) (.bvar 0)))))),
    .forallE (.forallE (.const vNameNat []) (.sort (.param 0)))
      (.forallE (.app (.bvar 0) (.const vNameNatZero []))
        (.forallE (.forallE (.const vNameNat [])
            (.forallE (.app (.bvar 2) (.bvar 0))
              (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
          (.forallE (.const vNameNat [])
            (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 0))))))⟩

theorem vNatDecl_recType_eq :
    vNatDecl.recTypeExpr 0 (vNatDecl.types[0]'(by decide)) = natRecTyB := by
  simp [vNatDecl, VInductDecl.recTypeExpr, VInductDecl.motiveTele, VInductDecl.motiveBase,
    VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.allCtors, VInductDecl.allCtors.go,
    VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc,
    VInductDecl.parseRecField, VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp,
    VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, VInductDecl.indNames, VInductDecl.indLvls,
    VInductDecl.ihBase, VInductDecl.elimLevel, VInductDecl.indLvlsInRec, VInductDecl.shiftRec,
    VInductDecl.numParams, VExpr.foralls, VExpr.apps, VExpr.bvars,
    VExpr.liftN, VExpr.instL, VExpr.hasConst, VExpr.getAppFn, VExpr.getAppArgs,
    VExpr.getAppArgsAcc, VLevel.params, natRecTyB]

theorem vNatDecl_allDefEqs_eq :
    vNatDecl.allDefEqs = [natIotaZeroDfB, natIotaSuccDfB] := by
  simp [vNatDecl, VInductDecl.allDefEqs, VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go,
    VInductDecl.mkIotaDefEq, VInductDecl.mkRecCall, VInductDecl.kDefEq?,
    VInductDecl.structEtaDefEq?, VInductDecl.projRedDefEqs, VInductDecl.unitEqDefEq?,
    VInductDecl.motiveTele, VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.minorBase,
    VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.recFieldsOf,
    VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc, VInductDecl.parseRecField,
    VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp, VInductDecl.findIndIdx,
    VInductDecl.findIndIdx.go, VInductDecl.indNames, VInductDecl.indLvls, VInductDecl.ihBase,
    VInductDecl.elimLevel, VInductDecl.indLvlsInRec, VInductDecl.shiftRec, VInductDecl.recUvars,
    VInductDecl.numParams, VExpr.lams, VExpr.foralls, VExpr.apps, VExpr.bvars, VExpr.liftN,
    VExpr.instL, VExpr.hasConst, VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc,
    VLevel.params, VInductDecl.isUnitStruct, natIotaZeroDfB, natIotaSuccDfB]

/-! ## 2. Glued Recursive `Nat` W-Type Carrier (`gNatZero`, `gNatSuccNode`, `gNatNeutNode`) -/

section GNatWTypeSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound)

/-- Canonical `Nat.zero` W-type leaf. -/
@[expose] def gNatZero : H.Val :=
  H.pair (H.pair (H.natVal 0) H.empty) H.empty

/-- Canonical `Nat.succ` W-type node wrapping ANY `x` (canonical OR neutral!). -/
@[expose] noncomputable def gNatSuccNode (x : H.Val) : H.Val :=
  H.pair (H.pair (H.natVal 1) H.empty) (H.rawLam (H.singleton H.empty) fun _ => x)

/-- Neutral `Nat` W-type leaf wrapping syntactic predicate `φ ∈ P`. -/
@[expose] def gNatNeutNode (φ : H.Val) : H.Val :=
  H.pair (H.pair (H.natVal 2) φ) H.empty

theorem gNatZero_ne_empty : gNatZero H ≠ H.empty := H.pair_ne_empty _ _
theorem gNatSuccNode_ne_empty (x : H.Val) : gNatSuccNode H x ≠ H.empty := H.pair_ne_empty _ _
theorem gNatNeutNode_ne_empty (φ : H.Val) : gNatNeutNode H φ ≠ H.empty := H.pair_ne_empty _ _

theorem gNatZero_ne_succNode (x : H.Val) : gNatZero H ≠ gNatSuccNode H x := fun h =>
  (by decide : (0 : Nat) ≠ 1) (H.natVal_inj (H.pair_inj (H.pair_inj h).1).1)

theorem gNatZero_ne_neutNode (φ : H.Val) : gNatZero H ≠ gNatNeutNode H φ := fun h =>
  (by decide : (0 : Nat) ≠ 2) (H.natVal_inj (H.pair_inj (H.pair_inj h).1).1)

theorem gNatSuccNode_ne_neutNode (x φ : H.Val) : gNatSuccNode H x ≠ gNatNeutNode H φ := fun h =>
  (by decide : (1 : Nat) ≠ 2) (H.natVal_inj (H.pair_inj (H.pair_inj h).1).1)

theorem gNatSuccNode_inj {x y : H.Val} (h : gNatSuccNode H x = gNatSuccNode H y) : x = y := by
  have h2 := (H.pair_inj h).2
  have ha := congrArg (fun f => H.rawApp f H.empty) h2
  rwa [H.rawApp_rawLam (H.mem_singleton.mpr rfl),
    H.rawApp_rawLam (H.mem_singleton.mpr rfl)] at ha

theorem gNatNeutNode_inj {φ ψ : H.Val} (h : gNatNeutNode H φ = gNatNeutNode H ψ) : φ = ψ :=
  (H.pair_inj (H.pair_inj h).1).2

/-- Shape set for glued `Nat` W-type in `H.U 1`. -/
@[expose] noncomputable def gNatShapeSet : H.Val :=
  gUnion H (H.singleton (H.pair (H.natVal 0) H.empty))
    (gUnion H (H.singleton (H.pair (H.natVal 1) H.empty))
      (H.image (H.pair (H.natVal 2)) (H.powerset (encBaseW H))))

/-- Branching set for glued `Nat` W-type (`{∅}` on `succ`, `∅` on `zero`/`neut`). -/
@[expose] noncomputable def gNatBranch (s : H.Val) : H.Val :=
  @ite _ (s = H.pair (H.natVal 1) H.empty) (Classical.propDecidable _)
    (H.singleton H.empty) H.empty

theorem gNatShapeSet_mem_U1 : H.mem (gNatShapeSet H) (H.U 1 (Nat.le_refl 1) H.inBound_one) := by
  have hG1 := H.groth_U 1 (Nat.le_refl 1) H.inBound_one
  have hP := hG1.2.2.2.2.1 _ (encBaseW_mem_U1 H)
  exact gUnion_mem_U H (hG1.singleton_mem (hG1.pair_mem (hG1.natVal_mem 0) hG1.2.1))
    (gUnion_mem_U H (hG1.singleton_mem (hG1.pair_mem (hG1.natVal_mem 1) hG1.2.1))
      (hG1.2.2.2.2.2.2 _ _ hP fun φ hφ => hG1.pair_mem (hG1.natVal_mem 2) (hG1.1 _ _ hφ hP)))

theorem gNatBranch_mem_U1 (s : H.Val) (_ : H.mem s (gNatShapeSet H)) :
    H.mem (gNatBranch H s) (H.U 1 (Nat.le_refl 1) H.inBound_one) := by
  have hG1 := H.groth_U 1 (Nat.le_refl 1) H.inBound_one
  unfold gNatBranch; split
  · exact hG1.singleton_mem hG1.2.1
  · exact hG1.2.1

/-- Ambient W-type `gNatW ∈ H.U 1` hosting ALL canonical + neutral recursive `Nat` trees! -/
@[expose] noncomputable def gNatW : H.Val :=
  gWSet H (H.U 1 (Nat.le_refl 1) H.inBound_one)
    (Or.inr ⟨1, Nat.le_refl 1, H.inBound_one, rfl⟩)
    (gNatShapeSet H) (gNatBranch H) (gNatShapeSet_mem_U1 H) (gNatBranch_mem_U1 H)

theorem gNatW_mem_U1 : H.mem (gNatW H) (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
  gWSet_mem H _ _ _

/-- Direct child relation on `Nat` W-type trees (`y` is the predecessor of `gNatSuccNode y`). -/
@[expose] def NatChild (y x : H.Val) : Prop :=
  x = gNatSuccNode H y

end GNatWTypeSec

/-! ## 3. Glued `Nat` Type (`gNatSyn`, `ValidGNat`, `gNatCar`, `gNatRel`, `gNatType`) -/

section GNatTypeSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

@[expose] noncomputable def gNatSyn : H.Val :=
  encKSet H fun Δ T => TyEqGen InBound bud env U v (.succ .zero) Δ T (.const vNameNat [])

@[expose] noncomputable def gNatZeroSyn : H.Val :=
  encKSet H fun Δ e =>
    IsDefEqB InBound bud env U v Δ e (.const vNameNatZero []) (.const vNameNat [])

@[expose] noncomputable def gNatSuccSyn (prevRel : H.Val) : H.Val :=
  encKSet H fun Δ e =>
    ∃ ex, decKSet H prevRel Δ ex ∧
      IsDefEqB InBound bud env U v Δ e (.app (.const vNameNatSucc []) ex) (.const vNameNat [])

/-- Well-formed glued recursive `Nat` values (`zero`, `succ x`, or neutral `gNatNeutNode φ`). -/
inductive ValidGNat : H.Val → Prop where
  | zero : ValidGNat (gNatZero H)
  | succ {x : H.Val} : ValidGNat x → ValidGNat (gNatSuccNode H x)
  | neut {φ : H.Val} :
      H.mem φ (H.powerset (encBaseW H)) →
      IsTmSyn InBound bud env U v (decKSet H (gNatSyn H bud env U v)) (decKSet H φ) →
      ValidGNat (gNatNeutNode H φ)

theorem ValidGNat.mem_gNatW {x : H.Val} (h : ValidGNat H bud env U v x) :
    H.mem x (gNatW H) := by
  induction h with
  | zero =>
    have hs : H.mem (H.pair (H.natVal 0) H.empty) (gNatShapeSet H) :=
      (mem_gUnion_iff H).mpr (Or.inl (H.mem_singleton.mpr rfl))
    have hB : gNatBranch H (H.pair (H.natVal 0) H.empty) = H.empty := by
      unfold gNatBranch
      exact ite_eq_right fun h => (by decide : (0 : Nat) ≠ 1) (H.natVal_inj (H.pair_inj h).1)
    have hRawEmpty : ∀ (f : H.Val → H.Val), H.rawLam H.empty f = H.empty := fun f =>
      H.ext fun z =>
        ⟨fun h => by
           obtain ⟨x, hx, _⟩ := H.mem_rawLam.mp h; exact False.elim (H.not_mem_empty _ hx),
         fun h => False.elim (H.not_mem_empty _ h)⟩
    have hEq : H.pair (H.pair (H.natVal 0) H.empty)
        (H.rawLam (gNatBranch H (H.pair (H.natVal 0) H.empty)) fun _ => H.empty) = gNatZero H := by
      rw [hB, hRawEmpty]; rfl
    rw [← hEq]
    exact gWSet_intro H _ _ _ hs fun b hb => by
      rw [hB] at hb; exact False.elim (H.not_mem_empty _ hb)
  | @succ y _ ih =>
    have hs : H.mem (H.pair (H.natVal 1) H.empty) (gNatShapeSet H) :=
      (mem_gUnion_iff H).mpr (Or.inr ((mem_gUnion_iff H).mpr (Or.inl (H.mem_singleton.mpr rfl))))
    have hB : gNatBranch H (H.pair (H.natVal 1) H.empty) = H.singleton H.empty := by
      unfold gNatBranch; exact ite_eq_left rfl
    have hEq : H.pair (H.pair (H.natVal 1) H.empty)
        (H.rawLam (gNatBranch H (H.pair (H.natVal 1) H.empty)) fun _ => y) = gNatSuccNode H y := by
      rw [hB]; rfl
    rw [← hEq]
    exact gWSet_intro H _ _ _ hs (fun _ _ => ih)
  | @neut φ hφ _ =>
    have hs : H.mem (H.pair (H.natVal 2) φ) (gNatShapeSet H) :=
      (mem_gUnion_iff H).mpr (Or.inr ((mem_gUnion_iff H).mpr
        (Or.inr (H.mem_image.mpr ⟨φ, hφ, rfl⟩))))
    have hB : gNatBranch H (H.pair (H.natVal 2) φ) = H.empty := by
      unfold gNatBranch
      exact ite_eq_right fun h => (by decide : (2 : Nat) ≠ 1) (H.natVal_inj (H.pair_inj h).1)
    have hRawEmpty : ∀ (f : H.Val → H.Val), H.rawLam H.empty f = H.empty := fun f =>
      H.ext fun z =>
        ⟨fun h => by
           obtain ⟨x, hx, _⟩ := H.mem_rawLam.mp h; exact False.elim (H.not_mem_empty _ hx),
         fun h => False.elim (H.not_mem_empty _ h)⟩
    have hEq : H.pair (H.pair (H.natVal 2) φ)
        (H.rawLam (gNatBranch H (H.pair (H.natVal 2) φ)) fun _ => H.empty) =
        gNatNeutNode H φ := by
      rw [hB, hRawEmpty]; rfl
    rw [← hEq]
    exact gWSet_intro H _ _ _ hs fun b hb => by
      rw [hB] at hb; exact False.elim (H.not_mem_empty _ hb)

theorem ValidGNat.acc {x : H.Val} (h : ValidGNat H bud env U v x) : Acc (NatChild H) x := by
  induction h with
  | zero => exact Acc.intro _ fun y hy => False.elim (gNatZero_ne_succNode H y hy)
  | succ _ ih =>
    exact Acc.intro _ fun y hy => by
      have hEq := gNatSuccNode_inj H hy; subst hEq; exact ih
  | @neut φ _ _ =>
    exact Acc.intro _ fun y hy => False.elim (gNatSuccNode_ne_neutNode H y φ hy.symm)

theorem ValidGNat.ne_empty {x : H.Val} (h : ValidGNat H bud env U v x) : x ≠ H.empty := by
  cases h with
  | zero => exact gNatZero_ne_empty H
  | succ _ => exact gNatSuccNode_ne_empty H _
  | neut _ _ => exact gNatNeutNode_ne_empty H _

/-- Carrier of glued `Nat` (`H.sep ValidGNat gNatW ∈ H.U 1`). -/
@[expose] noncomputable def gNatCar : H.Val :=
  H.sep (ValidGNat H bud env U v) (gNatW H)

theorem mem_gNatCar_iff {x : H.Val} :
    H.mem x (gNatCar H bud env U v) ↔ ValidGNat H bud env U v x := by
  unfold gNatCar; rw [H.mem_sep]
  exact ⟨fun h => h.2, fun h => ⟨h.mem_gNatW H bud env U v, h⟩⟩

/-- Well-founded syntactic relation function on `Acc (NatChild H)` nodes! -/
@[expose] noncomputable def gNatRelAcc (x : H.Val) (hAcc : Acc (NatChild H) x) : H.Val :=
  WellFounded.fixF (C := fun _ => H.Val)
    (fun y recFn =>
      @ite _ (y = gNatZero H) (Classical.propDecidable _) (gNatZeroSyn H bud env U v)
        (@dite _ (∃ z, y = gNatSuccNode H z) (Classical.propDecidable _)
          (fun h =>
            gNatSuccSyn H bud env U v (recFn (Classical.choose h) (Classical.choose_spec h)))
          (fun _ =>
            @dite _ (∃ φ, H.mem φ (H.powerset (encBaseW H)) ∧ y = gNatNeutNode H φ)
              (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => H.empty))))
    x hAcc

@[expose] noncomputable def gNatRelVal (x : H.Val) : H.Val :=
  @dite _ (Acc (NatChild H) x) (Classical.propDecidable _)
    (gNatRelAcc H bud env U v x) (fun _ => H.empty)

theorem gNatRelVal_zero :
    gNatRelVal H bud env U v (gNatZero H) = gNatZeroSyn H bud env U v := by
  have hA : Acc (NatChild H) (gNatZero H) := ValidGNat.zero.acc H bud env U v
  unfold gNatRelVal; rw [dite_eq_left hA]
  unfold gNatRelAcc; rw [WellFounded.fixF_eq]; dsimp only; rw [ite_eq_left rfl]

theorem gNatRelVal_succ {x : H.Val} (hx : ValidGNat H bud env U v x) :
    gNatRelVal H bud env U v (gNatSuccNode H x) =
      gNatSuccSyn H bud env U v (gNatRelVal H bud env U v x) := by
  have hAx : Acc (NatChild H) x := hx.acc H bud env U v
  have hAs : Acc (NatChild H) (gNatSuccNode H x) := (ValidGNat.succ hx).acc H bud env U v
  unfold gNatRelVal; rw [dite_eq_left hAs, dite_eq_left hAx]
  unfold gNatRelAcc; rw [WellFounded.fixF_eq]; dsimp only
  rw [ite_eq_right (gNatZero_ne_succNode H x).symm]
  have hex : ∃ z, gNatSuccNode H x = gNatSuccNode H z := ⟨x, rfl⟩
  rw [dite_eq_left hex]
  have hzEq : Classical.choose hex = x := (gNatSuccNode_inj H (Classical.choose_spec hex)).symm
  have hEqAcc : ∀ {a b : H.Val} (h1 : Acc (NatChild H) a) (h2 : Acc (NatChild H) b),
      a = b → gNatRelAcc H bud env U v a h1 = gNatRelAcc H bud env U v b h2 := by
    rintro a _ h1 h2 rfl; rfl
  exact congrArg _ (hEqAcc _ _ hzEq)

theorem gNatRelVal_neut {φ : H.Val} (hφ : H.mem φ (H.powerset (encBaseW H)))
    (hTm : IsTmSyn InBound bud env U v (decKSet H (gNatSyn H bud env U v)) (decKSet H φ)) :
    gNatRelVal H bud env U v (gNatNeutNode H φ) = φ := by
  have hAn : Acc (NatChild H) (gNatNeutNode H φ) := (ValidGNat.neut hφ hTm).acc H bud env U v
  unfold gNatRelVal; rw [dite_eq_left hAn]
  unfold gNatRelAcc; rw [WellFounded.fixF_eq]; dsimp only
  rw [ite_eq_right (gNatZero_ne_neutNode H φ).symm]
  have hns : ¬ ∃ z, gNatNeutNode H φ = gNatSuccNode H z := fun ⟨z, hz⟩ =>
    gNatSuccNode_ne_neutNode H z φ hz.symm
  rw [dite_eq_right hns]
  have hex : ∃ ψ, H.mem ψ (H.powerset (encBaseW H)) ∧ gNatNeutNode H φ = gNatNeutNode H ψ :=
    ⟨φ, hφ, rfl⟩
  rw [dite_eq_left hex]
  exact (gNatNeutNode_inj H (Classical.choose_spec hex).2).symm

@[expose] noncomputable def gNatRel : H.Val :=
  H.rawLam (gNatCar H bud env U v) (gNatRelVal H bud env U v)

@[expose] noncomputable def gNatRefl : H.Val :=
  H.rawLam (H.powerset (encBaseW H)) fun φ =>
    @ite _ (IsTmSyn InBound bud env U v (decKSet H (gNatSyn H bud env U v)) (decKSet H φ))
      (Classical.propDecidable _) (gNatNeutNode H φ) (gNatZero H)

/-- Glued recursive `Nat` type in `gSortCar (.succ .zero)` (inside `H.U 1`), tagged with
`gIndTag H vNameNat [] [] []`! -/
@[expose] noncomputable def gNatType : H.Val :=
  gType H false (gIndTag H vNameNat [] [] [])
    (encLvlSet H fun l' => (VLevel.succ .zero).Equiv l')
    (gNatSyn H bud env U v) (gNatCar H bud env U v)
    (gNatRel H bud env U v) (gNatRefl H bud env U v) (gNatZero H)

theorem gTag_gNatType : gTag H (gNatType H bud env U v) = gIndTag H vNameNat [] [] [] := by
  unfold gNatType; exact gTag_gType H ..

theorem gNatSyn_isTySyn (hcl : env.Closed) :
    IsTySyn InBound bud env U v (.succ .zero) (decKSet H (gNatSyn H bud env U v)) := by
  have hiff : ∀ Δ T, decKSet H (gNatSyn H bud env U v) Δ T ↔
      TyEqGen InBound bud env U v (.succ .zero) Δ T (.const vNameNat []) := fun Δ T =>
    decKSet_encKSet H _ Δ T
  refine ⟨fun Δ T h => ((hiff Δ T).mp h).refl_l,
    fun Δ pre T h => (hiff _ _).mpr (by simpa [VExpr.liftN] using ((hiff Δ T).mp h).weakenN hcl),
    fun Δ1 Δ2 T hcc h => (hiff _ _).mpr (((hiff Δ1 T).mp h).ctxConvB hcl hcc),
    fun Δ T1 T2 h1 h2 => .trans ((hiff Δ T1).mp h1) (((hiff Δ T2).mp h2).symm),
    fun Δ T1 T2 h1 h12 => (hiff Δ T2).mpr (.trans h12.symm ((hiff Δ T1).mp h1))⟩

theorem gNatSyn_self (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hokN : bud.okConst vNameNat []) (Δ : List VExpr) :
    decKSet H (gNatSyn H bud env U v) Δ (.const vNameNat []) := by
  unfold gNatSyn; rw [decKSet_encKSet]
  exact .base ⟨.succ .zero, trivial, VLevel.equiv_refl _,
    .constDF hcN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokN⟩

private theorem gNatZeroSyn_isTmSyn (hcl : env.Closed)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hokN : bud.okConst vNameNat []) :
    IsTmSyn InBound bud env U v (decKSet H (gNatSyn H bud env U v))
      (decKSet H (gNatZeroSyn H bud env U v)) := by
  have hTy := gNatSyn_isTySyn H bud env U v hcl
  have hiff : ∀ Δ e, decKSet H (gNatZeroSyn H bud env U v) Δ e ↔
      IsDefEqB InBound bud env U v Δ e (.const vNameNatZero []) (.const vNameNat []) :=
    fun Δ e => decKSet_encKSet H _ Δ e
  refine ⟨fun Δ e h => ⟨.const vNameNat [], gNatSyn_self H bud env U v hcN hokN Δ,
      IsDefEqB.refl_l ((hiff Δ e).mp h)⟩,
    fun Δ pre e h => (hiff _ _).mpr (by
      simpa [VExpr.liftN] using IsDefEqB.weakenN (Δ := pre) hcl ((hiff Δ e).mp h)),
    fun Δ1 Δ2 e hcc h => (hiff _ _).mpr (isDefEqB_ctxConvB hcl hcc ((hiff Δ1 e).mp h)),
    fun Δ e1 e2 h1 h2 A hA => by
      have h12 := IsDefEqB.trans ((hiff Δ e1).mp h1) (.symm ((hiff Δ e2).mp h2))
      exact (hTy.2.2.2.1 Δ _ A (gNatSyn_self H bud env U v hcN hokN Δ) hA).transfer_isDefEqB
        (l := .succ .zero) H.inBound_one h12,
    fun Δ e1 e2 h1 ⟨A, hA, h12⟩ => (hiff _ _).mpr <| by
      have hAN : TyEqGen InBound bud env U v (.succ .zero) Δ A (.const vNameNat []) :=
        (decKSet_encKSet H _ Δ A).mp hA
      exact .trans (.symm (hAN.transfer_isDefEqB (l := .succ .zero) H.inBound_one h12))
        ((hiff Δ e1).mp h1)⟩

private theorem gNatSuccSyn_isTmSyn (hcl : env.Closed)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokN : bud.okConst vNameNat []) (hokS : bud.okConst vNameNatSucc [])
    {prev : H.Val}
    (hPrev : IsTmSyn InBound bud env U v (decKSet H (gNatSyn H bud env U v)) (decKSet H prev)) :
    IsTmSyn InBound bud env U v (decKSet H (gNatSyn H bud env U v))
      (decKSet H (gNatSuccSyn H bud env U v prev)) := by
  have hTy := gNatSyn_isTySyn H bud env U v hcl
  have hiff : ∀ Δ e, decKSet H (gNatSuccSyn H bud env U v prev) Δ e ↔
      ∃ ex, decKSet H prev Δ ex ∧
        IsDefEqB InBound bud env U v Δ e (.app (.const vNameNatSucc []) ex) (.const vNameNat []) :=
    fun Δ e => decKSet_encKSet H _ Δ e
  refine ⟨fun Δ e h => by
      obtain ⟨_, _, he⟩ := (hiff Δ e).mp h
      exact ⟨.const vNameNat [], gNatSyn_self H bud env U v hcN hokN Δ, IsDefEqB.refl_l he⟩,
    fun Δ pre e h => (hiff _ _).mpr <| by
      obtain ⟨ex, hex, he⟩ := (hiff Δ e).mp h
      exact ⟨ex.liftN pre.length 0, hPrev.2.1 Δ pre ex hex,
        by simpa [VExpr.liftN] using IsDefEqB.weakenN (Δ := pre) hcl he⟩,
    fun Δ1 Δ2 e hcc h => (hiff _ _).mpr <| by
      obtain ⟨ex, hex, he⟩ := (hiff Δ1 e).mp h
      exact ⟨ex, hPrev.2.2.1 _ _ _ hcc hex, isDefEqB_ctxConvB hcl hcc he⟩,
    fun Δ e1 e2 h1 h2 A hA => by
      obtain ⟨ex1, hx1, he1⟩ := (hiff Δ e1).mp h1
      obtain ⟨ex2, hx2, he2⟩ := (hiff Δ e2).mp h2
      have hx12 : IsDefEqB InBound bud env U v Δ ex1 ex2 (.const vNameNat []) :=
        hPrev.2.2.2.1 Δ ex1 ex2 hx1 hx2 (.const vNameNat []) (gNatSyn_self H bud env U v hcN hokN Δ)
      have hSC : HasTypeB InBound bud env U v Δ (.const vNameNatSucc [])
          (.forallE (.const vNameNat []) (.const vNameNat [])) :=
        .constDF hcS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokS
      have hS12 : IsDefEqB InBound bud env U v Δ (.app (.const vNameNatSucc []) ex1)
          (.app (.const vNameNatSucc []) ex2) (.const vNameNat []) := by
        simpa [VExpr.inst] using IsDefEqB.appDF hSC hx12
      have h12 : IsDefEqB InBound bud env U v Δ e1 e2 (.const vNameNat []) :=
        .trans he1 (.trans hS12 (.symm he2))
      exact (hTy.2.2.2.1 Δ _ A (gNatSyn_self H bud env U v hcN hokN Δ) hA).transfer_isDefEqB
        (l := .succ .zero) H.inBound_one h12,
    fun Δ e1 e2 h1 ⟨A, hA, h12⟩ => (hiff _ _).mpr <| by
      obtain ⟨ex, hex, he1⟩ := (hiff Δ e1).mp h1
      have hAN : TyEqGen InBound bud env U v (.succ .zero) Δ A (.const vNameNat []) :=
        (decKSet_encKSet H _ Δ A).mp hA
      exact ⟨ex, hex, .trans (.symm (hAN.transfer_isDefEqB (l := .succ .zero) H.inBound_one h12))
        he1⟩⟩

private theorem gNatRelVal_spec (hcl : env.Closed)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokN : bud.okConst vNameNat []) (hokS : bud.okConst vNameNatSucc [])
    {x : H.Val} (hx : ValidGNat H bud env U v x) :
    H.mem (gNatRelVal H bud env U v x) (H.powerset (encBaseW H)) ∧
    IsTmSyn InBound bud env U v (decKSet H (gNatSyn H bud env U v))
      (decKSet H (gNatRelVal H bud env U v x)) := by
  induction hx with
  | zero =>
    rw [gNatRelVal_zero]
    exact ⟨encKSet_mem_powerset H _, gNatZeroSyn_isTmSyn H bud env U v hcl hcN hokN⟩
  | succ hx' ih =>
    rw [gNatRelVal_succ H bud env U v hx']
    exact ⟨encKSet_mem_powerset H _,
      gNatSuccSyn_isTmSyn H bud env U v hcl hcN hcS hokN hokS ih.2⟩
  | neut hφ hTm =>
    rw [gNatRelVal_neut H bud env U v hφ hTm]; exact ⟨hφ, hTm⟩

theorem gNatType_mem_gSortCar (hcl : env.Closed)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokN : bud.okConst vNameNat []) (hokS : bud.okConst vNameNatSucc []) :
    IsGTypeAt H bud env U v (.succ .zero) (gNatType H bud env U v) ∧
    H.mem (gNatType H bud env U v) (gSortCar H bud env U v (.succ .zero)) := by
  have hG1 := H.groth_U 1 (Nat.le_refl 1) H.inBound_one
  have hP1 := hG1.2.2.2.2.1 _ (encBaseW_mem_U1 H)
  have htagU1 := gIndTag_mem_U1 H vNameNat [] [] []
  have hlvlU1 := encLvlSet_mem_U1 H (fun l' => (VLevel.succ .zero).Equiv l')
  have hsynU1 := encKSet_mem_U1 H (fun Δ T =>
    TyEqGen InBound bud env U v (.succ .zero) Δ T (.const vNameNat []))
  have hcarU1 : H.mem (gNatCar H bud env U v) (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    hG1.2.2.2.2.2.1 _ _ (gNatW_mem_U1 H)
  have hZ_mem : H.mem (gNatZero H) (gNatCar H bud env U v) :=
    (mem_gNatCar_iff H bud env U v).mpr .zero
  have hZ_U1 : H.mem (gNatZero H) (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    hG1.1 _ _ hZ_mem hcarU1
  have hrelU1 : H.mem (gNatRel H bud env U v) (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    hG1.rawLam_mem hcarU1 fun x hx =>
      hG1.1 _ _ (gNatRelVal_spec H bud env U v hcl hcN hcS hokN hokS
        ((mem_gNatCar_iff H bud env U v).mp hx)).1 hP1
  have hreflU1 : H.mem (gNatRefl H bud env U v) (H.U 1 (Nat.le_refl 1) H.inBound_one) := by
    refine hG1.rawLam_mem hP1 fun φ hφ => ?_
    by_cases hTm : IsTmSyn InBound bud env U v (decKSet H (gNatSyn H bud env U v)) (decKSet H φ)
    · rw [ite_eq_left hTm]
      exact hG1.1 _ _ ((mem_gNatCar_iff H bud env U v).mpr (.neut hφ hTm)) hcarU1
    · rw [ite_eq_right hTm]; exact hZ_U1
  have hGT : IsGTypeAt H bud env U v (.succ .zero) (gNatType H bud env U v) := by
    refine ⟨trivial, false, gIndTag H vNameNat [] [] [], gNatSyn H bud env U v,
      gNatCar H bud env U v, gNatRel H bud env U v, gNatRefl H bud env U v, gNatZero H,
      rfl, htagU1, encKSet_mem_powerset H _, gNatSyn_isTySyn H bud env U v hcl, hZ_mem,
      (fun ht => by cases ht), ?_, ?_, ?_⟩
    · intro _; refine ⟨by simp [VLevel.eval], fun hem =>
        ((mem_gNatCar_iff H bud env U v).mp hem).ne_empty H bud env U v rfl⟩
    · intro x hx
      unfold gNatRel; rw [H.rawApp_rawLam hx]
      exact gNatRelVal_spec H bud env U v hcl hcN hcS hokN hokS
        ((mem_gNatCar_iff H bud env U v).mp hx)
    · intro φ hφ
      unfold gNatRefl; rw [H.rawApp_rawLam hφ]
      by_cases hTm : IsTmSyn InBound bud env U v (decKSet H (gNatSyn H bud env U v)) (decKSet H φ)
      · rw [ite_eq_left hTm]
        have hmem : H.mem (gNatNeutNode H φ) (gNatCar H bud env U v) :=
          (mem_gNatCar_iff H bud env U v).mpr (.neut hφ hTm)
        refine ⟨hmem, fun _ Δ e he => ?_⟩
        unfold gNatRel; rw [H.rawApp_rawLam hmem, gNatRelVal_neut H bud env U v hφ hTm]
        exact he
      · rw [ite_eq_right hTm]; exact ⟨hZ_mem, fun h => False.elim (hTm h)⟩
  refine ⟨hGT, (mem_gSortCar_pos_iff H bud env U v (l := .succ .zero)
    (by simp [VLevel.eval]) H.inBound_one).mpr ⟨hGT, ?_, ?_⟩⟩
  · exact gType_mem_U H htagU1 hlvlU1 hsynU1 hcarU1 hrelU1 hreflU1 hZ_U1
  · unfold gNatType; rw [gCar_gType]; exact hcarU1

theorem gEffCar_gNatType (hcl : env.Closed)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokN : bud.okConst vNameNat []) (hokS : bud.okConst vNameNatSucc []) :
    gEffCar H bud env U v (gNatType H bud env U v) = gNatCar H bud env U v := by
  have hN := (gNatType_mem_gSortCar H bud env U v hcl hcN hcS hokN hokS).2
  rw [gEffCar_of_isGType H bud env U v
    (isGType_of_mem_gSortCar H bud env U v (l := .succ .zero) H.inBound_one hN)]
  unfold gNatType; exact gCar_gType H ..

theorem gEffRel_gNatType_iff (hcl : env.Closed)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokN : bud.okConst vNameNat []) (hokS : bud.okConst vNameNatSucc [])
    {x : H.Val} (hx : ValidGNat H bud env U v x) {Δ e} :
    gEffRel H bud env U v (gNatType H bud env U v) x Δ e ↔
      decKSet H (gNatRelVal H bud env U v x) Δ e := by
  have hN := (gNatType_mem_gSortCar H bud env U v hcl hcN hcS hokN hokS).2
  rw [gEffRel_of_isGType H bud env U v
    (isGType_of_mem_gSortCar H bud env U v (l := .succ .zero) H.inBound_one hN)]
  unfold gNatType; rw [gRelMap_gType]; unfold gNatRel
  rw [H.rawApp_rawLam ((mem_gNatCar_iff H bud env U v).mpr hx)]

/-- Glued semantic `Nat.succ` constructor (`gLam gNatType gNatSuccNode`). -/
@[expose] noncomputable def gNatSuccVal : H.Val :=
  gLam H bud env U v (gNatType H bud env U v) (gNatSuccNode H)

theorem gNatSuccVal_spec (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokN : bud.okConst vNameNat []) (hokS : bud.okConst vNameNatSucc []) :
    let N := gNatType H bud env U v
    let NN := gPi H bud env U v N (fun _ => N)
    H.mem NN (gSortCar H bud env U v (.imax (.succ .zero) (.succ .zero))) ∧
    H.mem (gNatSuccVal H bud env U v) (gEffCar H bud env U v NN) ∧
    (∀ Δ, decKSet H (gSyn H NN) Δ (.forallE (.const vNameNat []) (.const vNameNat []))) ∧
    (∀ Δ, gEffRel H bud env U v NN (gNatSuccVal H bud env U v) Δ (.const vNameNatSucc [])) := by
  intro N NN
  have hNT := (gNatType_mem_gSortCar H bud env U v hcl hcN hcS hokN hokS).2
  have hCarN := gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS
  have hNNMem := (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero)
    (w := .succ .zero) trivial trivial H.inBound_one H.inBound_one hNT (fun _ _ => hNT)).2
  have hSuccMem : H.mem (gNatSuccVal H bud env U v) (gEffCar H bud env U v NN) :=
    gLam_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := .succ .zero)
      trivial trivial H.inBound_one H.inBound_one hNT (fun _ _ => hNT) fun x hx => by
        rw [hCarN, mem_gNatCar_iff] at hx ⊢; exact .succ hx
  have hNNSyn : ∀ Δ,
      decKSet H (gSyn H NN) Δ (.forallE (.const vNameNat []) (.const vNameNat [])) := by
    intro Δ; rw [gSyn_gPi]; unfold gPiSyn; rw [decKSet_encKSet]
    refine ⟨.const vNameNat [], .const vNameNat [], .imax (.succ .zero) (.succ .zero),
      by unfold N gNatType; rw [gSyn_gType]; exact gNatSyn_self H bud env U v hcN hokN Δ,
      ?_, ?_, ?_⟩
    · unfold gPiBodySyn; rw [decKSet_encKSet]
      intro pre Δ' _ _ _ _ _
      unfold N gNatType; rw [gSyn_gType]; simpa [VExpr.liftN, VExpr.inst] using
        gNatSyn_self H bud env U v hcN hokN Δ'
    · unfold gPiLvl; rw [decLvlSet_encLvlSet]
      refine ⟨.succ .zero, .succ .zero, ?_, fun _ _ => ?_, VLevel.equiv_refl _⟩
      · unfold N gNatType; rw [gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
      · unfold N gNatType; rw [gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
    · exact .base ⟨.imax (.succ .zero) (.succ .zero), ⟨trivial, trivial⟩, VLevel.equiv_refl _,
        .forallEDF H.inBound_one H.inBound_one
          (.constDF hcN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokN)
          (.constDF hcN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokN)⟩
  refine ⟨hNNMem, hSuccMem, hNNSyn, fun Δ => ?_⟩
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ .zero) (w := .succ .zero)
    trivial trivial H.inBound_one H.inBound_one hNT (fun _ _ => hNT) hSuccMem ?_ ?_
  · exact ⟨.forallE (.const vNameNat []) (.const vNameNat []),
      by rw [← gSyn_gPi]; exact hNNSyn Δ,
      .constDF hcS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokS⟩
  · intro pre Δ' x ex _ hx hrx
    have hvx : ValidGNat H bud env U v x := by rwa [hCarN, mem_gNatCar_iff] at hx
    have hApp : gApp H (gNatSuccVal H bud env U v) x = gNatSuccNode H x :=
      gApp_gLam H bud env U v hx
    rw [hApp, gEffRel_gNatType_iff H bud env U v hcl hcN hcS hokN hokS (.succ hvx),
      gNatRelVal_succ H bud env U v hvx]
    unfold gNatSuccSyn; rw [decKSet_encKSet]
    have hex' : decKSet H (gNatRelVal H bud env U v x) Δ' ex :=
      (gEffRel_gNatType_iff H bud env U v hcl hcN hcS hokN hokS hvx).mp hrx
    have hexTy : HasTypeB InBound bud env U v Δ' ex (.const vNameNat []) :=
      isDefEqB_of_gEffRel_both H (l := .succ .zero) H.inBound_one hNT hx
        (by unfold gNatType; rw [gSyn_gType]; exact gNatSyn_self H bud env U v hcN hokN Δ')
        hrx hrx
    have hSC : HasTypeB InBound bud env U v Δ' (.const vNameNatSucc [])
        (.forallE (.const vNameNat []) (.const vNameNat [])) :=
      .constDF hcS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokS
    refine ⟨ex, hex', ?_⟩
    simpa [VExpr.liftN, VExpr.inst] using IsDefEqB.appDF hSC hexTy

end GNatTypeSec

/-! ## 4. Glued Dependent Recursor `gNatRecVal` & Exact `zero`/`succ` Iota Soundness -/

section GNatRecSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

/-- Glue type of `Nat.rec`'s motive `Nat → Sort l`. -/
@[expose] noncomputable def gNatMotTy (l : VLevel) : H.Val :=
  gPi H bud env U v (gNatType H bud env U v) (fun _ => gSort H bud env U v l)

/-- Glue type of `Nat.rec`'s `succ` minor premise `∀ k : Nat, mot k → mot (Nat.succ k)`. -/
@[expose] noncomputable def gNatSuccMinorTy (mot : H.Val) : H.Val :=
  gPi H bud env U v (gNatType H bud env U v) fun k =>
    gPi H bud env U v (gApp H mot k) fun _ => gApp H mot (gNatSuccNode H k)

/-- Neutral syntactic term set for `Nat.rec.{l} em ecz ecs en`. -/
@[expose] def natRecNeutSyn (l : VLevel) (mot cz cs n : H.Val) (Δ : List VExpr) (e : VExpr) :
    Prop :=
  let N := gNatType H bud env U v
  let S0 := gNatMotTy H bud env U v l
  let Ss := gNatSuccMinorTy H bud env U v mot
  ∃ em ecz ecs en T,
    gEffRel H bud env U v S0 mot Δ em ∧
    gEffRel H bud env U v (gApp H mot (gNatZero H)) cz Δ ecz ∧
    gEffRel H bud env U v Ss cs Δ ecs ∧
    gEffRel H bud env U v N n Δ en ∧
    decKSet H (gSyn H (gApp H mot n)) Δ T ∧
    IsDefEqB InBound bud env U v Δ e
      (.app (.app (.app (.app (.const vNameNat.mkRec [l]) em) ecz) ecs) en) T

/-- Well-founded recursor body on `Acc (NatChild H)` nodes! -/
@[expose] noncomputable def gNatRecAcc (l : VLevel) (mot cz cs : H.Val)
    (n : H.Val) (hAcc : Acc (NatChild H) n) : H.Val :=
  WellFounded.fixF (C := fun _ => H.Val)
    (fun y recFn =>
      @ite _ (y = gNatZero H) (Classical.propDecidable _) cz
        (@dite _ (∃ z, y = gNatSuccNode H z) (Classical.propDecidable _)
          (fun h =>
            let z := Classical.choose h
            gApp H (gApp H cs z) (recFn z (Classical.choose_spec h)))
          (fun _ =>
            gEffRefl H bud env U v (gApp H mot y)
              (encKSet H (natRecNeutSyn H bud env U v l mot cz cs y)))))
    n hAcc

@[expose] noncomputable def gNatRecStep (l : VLevel) (mot cz cs n : H.Val) : H.Val :=
  @dite _ (Acc (NatChild H) n) (Classical.propDecidable _)
    (gNatRecAcc H bud env U v l mot cz cs n) (fun _ => H.empty)

theorem gNatRecStep_zero (l : VLevel) (mot cz cs : H.Val) :
    gNatRecStep H bud env U v l mot cz cs (gNatZero H) = cz := by
  have hA : Acc (NatChild H) (gNatZero H) := ValidGNat.zero.acc H bud env U v
  unfold gNatRecStep; rw [dite_eq_left hA]
  unfold gNatRecAcc; rw [WellFounded.fixF_eq]; dsimp only; rw [ite_eq_left rfl]

theorem gNatRecStep_succ (l : VLevel) (mot cz cs : H.Val)
    {x : H.Val} (hx : ValidGNat H bud env U v x) :
    gNatRecStep H bud env U v l mot cz cs (gNatSuccNode H x) =
      gApp H (gApp H cs x) (gNatRecStep H bud env U v l mot cz cs x) := by
  have hAx : Acc (NatChild H) x := hx.acc H bud env U v
  have hAs : Acc (NatChild H) (gNatSuccNode H x) := (ValidGNat.succ hx).acc H bud env U v
  unfold gNatRecStep; rw [dite_eq_left hAs, dite_eq_left hAx]
  unfold gNatRecAcc; rw [WellFounded.fixF_eq]; dsimp only
  rw [ite_eq_right (gNatZero_ne_succNode H x).symm]
  have hex : ∃ z, gNatSuccNode H x = gNatSuccNode H z := ⟨x, rfl⟩
  rw [dite_eq_left hex]
  have hzEq : Classical.choose hex = x := (gNatSuccNode_inj H (Classical.choose_spec hex)).symm
  have hEqBoth : ∀ {a b : H.Val} (h1 : Acc (NatChild H) a) (h2 : Acc (NatChild H) b),
      a = b → gApp H (gApp H cs a) (gNatRecAcc H bud env U v l mot cz cs a h1) =
        gApp H (gApp H cs b) (gNatRecAcc H bud env U v l mot cz cs b h2) := by
    rintro a _ h1 h2 rfl; rfl
  exact hEqBoth _ hAx hzEq

theorem gNatRecStep_neut (l : VLevel) (mot cz cs : H.Val)
    {φ : H.Val} (hφ : H.mem φ (H.powerset (encBaseW H)))
    (hTm : IsTmSyn InBound bud env U v (decKSet H (gNatSyn H bud env U v)) (decKSet H φ)) :
    gNatRecStep H bud env U v l mot cz cs (gNatNeutNode H φ) =
      gEffRefl H bud env U v (gApp H mot (gNatNeutNode H φ))
        (encKSet H (natRecNeutSyn H bud env U v l mot cz cs (gNatNeutNode H φ))) := by
  have hAn : Acc (NatChild H) (gNatNeutNode H φ) := (ValidGNat.neut hφ hTm).acc H bud env U v
  unfold gNatRecStep; rw [dite_eq_left hAn]
  unfold gNatRecAcc; rw [WellFounded.fixF_eq]; dsimp only
  rw [ite_eq_right (gNatZero_ne_neutNode H φ).symm]
  have hns : ¬ ∃ z, gNatNeutNode H φ = gNatSuccNode H z := fun ⟨z, hz⟩ =>
    gNatSuccNode_ne_neutNode H z φ hz.symm
  rw [dite_eq_right hns]

/-- Glued dependent eliminator `Nat.rec.{l}`! -/
@[expose] noncomputable def gNatRecVal (l : VLevel) : H.Val :=
  let N := gNatType H bud env U v
  let S0 := gNatMotTy H bud env U v l
  gLam H bud env U v S0 fun mot =>
    gLam H bud env U v (gApp H mot (gNatZero H)) fun cz =>
      gLam H bud env U v (gNatSuccMinorTy H bud env U v mot) fun cs =>
        gLam H bud env U v N fun n =>
          gNatRecStep H bud env U v l mot cz cs n

theorem gNat_mot_aux (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokN : bud.okConst vNameNat []) (hokS : bud.okConst vNameNatSucc [])
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1)) :
    let N := gNatType H bud env U v
    let S0 := gNatMotTy H bud env U v l
    H.mem S0 (gSortCar H bud env U v (.imax (.succ .zero) (.succ l))) ∧
    (∀ Δ, decKSet H (gSyn H S0) Δ (.forallE (.const vNameNat []) (.sort l))) ∧
    (∀ {mot}, H.mem mot (gEffCar H bud env U v S0) →
      ∀ {n}, H.mem n (gEffCar H bud env U v N) →
        H.mem (gApp H mot n) (gSortCar H bud env U v l)) ∧
    (∀ {mot}, H.mem mot (gEffCar H bud env U v S0) →
      H.mem (gNatSuccMinorTy H bud env U v mot)
        (gSortCar H bud env U v (.imax (.succ .zero) (.imax l l)))) ∧
    (∀ {mot Δ em}, H.mem mot (gEffCar H bud env U v S0) →
      gEffRel H bud env U v S0 mot Δ em →
      HasTypeB InBound bud env U v Δ em (.forallE (.const vNameNat []) (.sort l)) ∧
      (∀ {em2}, gEffRel H bud env U v S0 mot Δ em2 →
        IsDefEqB InBound bud env U v Δ em em2 (.forallE (.const vNameNat []) (.sort l))) ∧
      (∀ {n en}, H.mem n (gEffCar H bud env U v N) → gEffRel H bud env U v N n Δ en →
        decKSet H (gSyn H (gApp H mot n)) Δ (.app em en)) ∧
      decKSet H (gSyn H (gNatSuccMinorTy H bud env U v mot)) Δ
        (.forallE (.const vNameNat [])
          (.forallE (.app (em.liftN 1 0) (.bvar 0))
            (.app (em.liftN 2 0) (.app (.const vNameNatSucc []) (.bvar 1)))))) := by
  intro N S0
  have hBl : InBound (l.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hBim0 : InBound ((VLevel.imax (.succ .zero) (.succ l)).eval v) :=
    inBound_imax H H.inBound_one hBs
  have hBimL : InBound ((VLevel.imax l l).eval v) := inBound_imax H hBl hBl
  have hNT := (gNatType_mem_gSortCar H bud env U v hcl hcN hcS hokN hokS).2
  have hCarN := gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS
  have hSMem := (isGTypeAt_gSort H bud env U v hcl hvPos hwl hBs).2
  have hS0Mem := (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero) (w := .succ l)
    trivial hwl H.inBound_one hBs hNT (fun _ _ => hSMem)).2
  have hS0Syn : ∀ Δ, decKSet H (gSyn H S0) Δ (.forallE (.const vNameNat []) (.sort l)) := by
    intro Δ; unfold S0 gNatMotTy; rw [gSyn_gPi]; unfold gPiSyn; rw [decKSet_encKSet]
    refine ⟨.const vNameNat [], .sort l, .imax (.succ .zero) (.succ l),
      by unfold gNatType; rw [gSyn_gType]; exact gNatSyn_self H bud env U v hcN hokN Δ,
      ?_, ?_, ?_⟩
    · unfold gPiBodySyn; rw [decKSet_encKSet]
      intro pre Δ' _ _ _ _ _
      unfold gSort; dsimp only; rw [gSyn_gType, decKSet_encKSet]
      exact gSortSyn_self InBound bud env U v hwl Δ'
    · unfold gPiLvl; rw [decLvlSet_encLvlSet]
      refine ⟨.succ .zero, .succ l, ?_, fun _ _ => ?_, VLevel.equiv_refl _⟩
      · unfold gNatType; rw [gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
      · unfold gSort; dsimp only; rw [gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
    · exact .base ⟨.imax (.succ .zero) (.succ l), ⟨trivial, hwl⟩, VLevel.equiv_refl _,
        .forallEDF H.inBound_one hBs
          (.constDF hcN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokN)
          (.sortDF hwl hwl (VLevel.equiv_refl l) hBs)⟩
  have hAppMem : ∀ {mot}, H.mem mot (gEffCar H bud env U v S0) →
      ∀ {n}, H.mem n (gEffCar H bud env U v N) →
        H.mem (gApp H mot n) (gSortCar H bud env U v l) := fun {mot} hmot {n} hn => by
    have h1 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := .succ l)
      trivial hwl H.inBound_one hBs hNT (fun _ _ => hSMem) hmot hn
    rwa [gEffCar_gSort H bud env U v hwl hBl] at h1
  have hSsMem : ∀ {mot}, H.mem mot (gEffCar H bud env U v S0) →
      H.mem (gNatSuccMinorTy H bud env U v mot)
        (gSortCar H bud env U v (.imax (.succ .zero) (.imax l l))) := fun {mot} hmot =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero) (w := .imax l l)
      trivial ⟨hwl, hwl⟩ H.inBound_one hBimL hNT fun k hk =>
        (gPi_mem_gSortCar_imax H bud env U v hcl hvPos hwl hwl hBl hBl
          (hAppMem hmot hk) fun _ _ =>
            hAppMem hmot (by rw [hCarN, mem_gNatCar_iff] at hk ⊢; exact .succ hk)).2).2
  refine ⟨hS0Mem, hS0Syn, hAppMem, hSsMem, fun {mot Δ em} hmot hrm => ?_⟩
  have hEmTy : HasTypeB InBound bud env U v Δ em (.forallE (.const vNameNat []) (.sort l)) :=
    isDefEqB_of_gEffRel_both H hBim0 hS0Mem hmot (hS0Syn Δ) hrm hrm
  have hEmEq : ∀ {em2}, gEffRel H bud env U v S0 mot Δ em2 →
      IsDefEqB InBound bud env U v Δ em em2 (.forallE (.const vNameNat []) (.sort l)) :=
    fun hrm2 => isDefEqB_of_gEffRel_both H hBim0 hS0Mem hmot (hS0Syn Δ) hrm hrm2
  have hEmApp : ∀ {n en}, H.mem n (gEffCar H bud env U v N) → gEffRel H bud env U v N n Δ en →
      decKSet H (gSyn H (gApp H mot n)) Δ (.app em en) := fun {n en} hn hrn => by
    have hr := gEffRel_gPi_elim H bud env U v hcl hvPos (u := .succ .zero) (w := .succ l)
      trivial hwl H.inBound_one hBs hNT (fun _ _ => hSMem) hmot hn hrm hrn
    rwa [gEffRel_gSort H bud env U v hwl hBl (hAppMem hmot hn)] at hr
  refine ⟨hEmTy, hEmEq, hEmApp, ?_⟩
  -- `gSyn (gNatSuccMinorTy mot) Δ (∀ k : Nat, em↑1 k → em↑2 (Nat.succ k))`
  have hNC : ∀ Δ', HasTypeB InBound bud env U v Δ' (.const vNameNat []) (.sort (.succ .zero)) :=
    fun Δ' => .constDF hcN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokN
  have hSC : ∀ Δ', HasTypeB InBound bud env U v Δ' (.const vNameNatSucc [])
      (.forallE (.const vNameNat []) (.const vNameNat [])) :=
    fun Δ' => .constDF hcS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokS
  have hEm1 : HasTypeB InBound bud env U v (.const vNameNat [] :: Δ) (em.liftN 1 0)
      (.forallE (.const vNameNat []) (.sort l)) := by
    simpa [HasTypeB, VExpr.liftN] using IsDefEqB.weakenN (Δ := [.const vNameNat []]) hcl hEmTy
  have hM0 : HasTypeB InBound bud env U v (.const vNameNat [] :: Δ)
      (.app (em.liftN 1 0) (.bvar 0)) (.sort l) := by
    simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hEm1 (.bvar .zero)
  have hEm2 : HasTypeB InBound bud env U v
      (.app (em.liftN 1 0) (.bvar 0) :: .const vNameNat [] :: Δ) (em.liftN 2 0)
      (.forallE (.const vNameNat []) (.sort l)) := by
    simpa [HasTypeB, VExpr.liftN] using
      IsDefEqB.weakenN (Δ := [.app (em.liftN 1 0) (.bvar 0), .const vNameNat []]) hcl hEmTy
  have hS1 : HasTypeB InBound bud env U v
      (.app (em.liftN 1 0) (.bvar 0) :: .const vNameNat [] :: Δ)
      (.app (.const vNameNatSucc []) (.bvar 1)) (.const vNameNat []) := by
    simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hSC _)
      (by simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (Γ := _ :: .const vNameNat [] :: Δ) (.succ .zero))
  have hMS1 : HasTypeB InBound bud env U v
      (.app (em.liftN 1 0) (.bvar 0) :: .const vNameNat [] :: Δ)
      (.app (em.liftN 2 0) (.app (.const vNameNatSucc []) (.bvar 1))) (.sort l) := by
    simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hEm2 hS1
  have hInnerTy : HasTypeB InBound bud env U v (.const vNameNat [] :: Δ)
      (.forallE (.app (em.liftN 1 0) (.bvar 0))
        (.app (em.liftN 2 0) (.app (.const vNameNatSucc []) (.bvar 1)))) (.sort (.imax l l)) :=
    .forallEDF hBl hBl hM0 hMS1
  unfold gNatSuccMinorTy; rw [gSyn_gPi]; unfold gPiSyn; rw [decKSet_encKSet]
  refine ⟨.const vNameNat [],
    .forallE (.app (em.liftN 1 0) (.bvar 0))
      (.app (em.liftN 2 0) (.app (.const vNameNatSucc []) (.bvar 1))),
    .imax (.succ .zero) (.imax l l),
    by unfold gNatType; rw [gSyn_gType]; exact gNatSyn_self H bud env U v hcN hokN Δ,
    ?_, ?_, .base ⟨.imax (.succ .zero) (.imax l l), ⟨trivial, hwl, hwl⟩, VLevel.equiv_refl _,
      .forallEDF H.inBound_one hBimL (hNC Δ) hInnerTy⟩⟩
  · unfold gPiBodySyn; rw [decKSet_encKSet]
    intro pre Δ' k ek hcc hk hrk
    have hvk : ValidGNat H bud env U v k := by rwa [hCarN, mem_gNatCar_iff] at hk
    have hrm' := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBim0 hS0Mem hmot hcc hrm
    have hEm' : HasTypeB InBound bud env U v Δ' (em.liftN pre.length 0)
        (.forallE (.const vNameNat []) (.sort l)) :=
      isDefEqB_of_gEffRel_both H hBim0 hS0Mem hmot (hS0Syn Δ') hrm' hrm'
    have hEkTy : HasTypeB InBound bud env U v Δ' ek (.const vNameNat []) :=
      isDefEqB_of_gEffRel_both H (l := .succ .zero) H.inBound_one hNT hk
        (by unfold gNatType; rw [gSyn_gType]; exact gNatSyn_self H bud env U v hcN hokN Δ')
        hrk hrk
    have hAppk : HasTypeB InBound bud env U v Δ' (.app (em.liftN pre.length 0) ek) (.sort l) := by
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hEm' hEkTy
    have hAppkSyn : decKSet H (gSyn H (gApp H mot k)) Δ' (.app (em.liftN pre.length 0) ek) := by
      have hr := gEffRel_gPi_elim H bud env U v hcl hvPos (u := .succ .zero) (w := .succ l)
        trivial hwl H.inBound_one hBs hNT (fun _ _ => hSMem) hmot hk hrm' hrk
      rwa [gEffRel_gSort H bud env U v hwl hBl (hAppMem hmot hk)] at hr
    have hLift1 : ((em.liftN 1 0).liftN pre.length 1).inst ek 0 = em.liftN pre.length 0 := by
      rw [VExpr.liftN_liftN_add em 1 pre.length 0 1 (Nat.zero_le 1) (Nat.le_refl 1),
        Nat.add_comm 1 pre.length, ← VExpr.liftN_liftN_same em pre.length 1 0]
      exact VExpr.inst_liftN _ _ 0
    have hLift2 : ((em.liftN 2 0).liftN pre.length 2).inst ek 1 =
        (em.liftN pre.length 0).liftN 1 0 := by
      rw [VExpr.liftN_liftN_add em 2 pre.length 0 2 (Nat.zero_le 2) (Nat.le_refl 2),
        show 2 + pre.length = (pre.length + 1) + 1 by omega,
        ← VExpr.liftN_liftN_add em (pre.length + 1) 1 0 1 (Nat.zero_le 1) (by omega),
        ← VExpr.liftN_liftN_same em pre.length 1 0]
      exact VExpr.inst_liftN _ _ 1
    simp only [VExpr.liftN, VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero,
      show ¬ (1 : Nat) ≤ 0 from by decide, show ¬ (2 : Nat) ≤ 1 from by decide,
      show (1 + 1 : Nat) = 2 from rfl, show (0 + 1 : Nat) = 1 from rfl, hLift1, hLift2]
    rw [gSyn_gPi]; unfold gPiSyn; rw [decKSet_encKSet]
    refine ⟨.app (em.liftN pre.length 0) ek,
      .app ((em.liftN pre.length 0).liftN 1 0) (.app (.const vNameNatSucc []) (ek.liftN 1 0)),
      .imax l l, hAppkSyn, ?_, ?_, ?_⟩
    · unfold gPiBodySyn; rw [decKSet_encKSet]
      intro pre2 Δ2 _ e2 hcc2 _ _
      have hrm2 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBim0 hS0Mem hmot hcc2 hrm'
      have hrk2 := gEffRel_weaken_ctxConv_aux H bud env U v hcl (l := .succ .zero)
        H.inBound_one hNT hk hcc2 hrk
      have hSmem : H.mem (gNatSuccNode H k) (gEffCar H bud env U v N) := by
        rw [hCarN, mem_gNatCar_iff]; exact .succ hvk
      have hSrel : gEffRel H bud env U v N (gNatSuccNode H k) Δ2
          (.app (.const vNameNatSucc []) (ek.liftN pre2.length 0)) := by
        rw [gEffRel_gNatType_iff H bud env U v hcl hcN hcS hokN hokS (.succ hvk),
          gNatRelVal_succ H bud env U v hvk]
        unfold gNatSuccSyn; rw [decKSet_encKSet]
        have hEk2 : HasTypeB InBound bud env U v Δ2 (ek.liftN pre2.length 0) (.const vNameNat []) :=
          isDefEqB_of_gEffRel_both H (l := .succ .zero) H.inBound_one hNT hk
            (by unfold gNatType; rw [gSyn_gType]; exact gNatSyn_self H bud env U v hcN hokN Δ2)
            hrk2 hrk2
        exact ⟨ek.liftN pre2.length 0,
          (gEffRel_gNatType_iff H bud env U v hcl hcN hcS hokN hokS hvk).mp hrk2,
          by simpa [VExpr.inst] using IsDefEqB.appDF (hSC Δ2) hEk2⟩
      have hr2 := gEffRel_gPi_elim H bud env U v hcl hvPos (u := .succ .zero) (w := .succ l)
        trivial hwl H.inBound_one hBs hNT (fun _ _ => hSMem) hmot hSmem hrm2 hSrel
      rw [gEffRel_gSort H bud env U v hwl hBl (hAppMem hmot hSmem)] at hr2
      have hL1 : (((em.liftN pre.length 0).liftN 1 0).liftN pre2.length 1).inst e2 0 =
          (em.liftN pre.length 0).liftN pre2.length 0 := by
        rw [VExpr.liftN_liftN_add _ 1 pre2.length 0 1 (Nat.zero_le 1) (Nat.le_refl 1),
          Nat.add_comm 1 pre2.length, ← VExpr.liftN_liftN_same _ pre2.length 1 0]
        exact VExpr.inst_liftN _ _ 0
      have hL2 : ((ek.liftN 1 0).liftN pre2.length 1).inst e2 0 = ek.liftN pre2.length 0 := by
        rw [VExpr.liftN_liftN_add _ 1 pre2.length 0 1 (Nat.zero_le 1) (Nat.le_refl 1),
          Nat.add_comm 1 pre2.length, ← VExpr.liftN_liftN_same _ pre2.length 1 0]
        exact VExpr.inst_liftN _ _ 0
      simpa only [VExpr.liftN, VExpr.inst, hL1, hL2] using hr2
    · unfold gPiLvl; rw [decLvlSet_encLvlSet]
      refine ⟨l, l, ?_, fun _ _ => ?_, VLevel.equiv_refl _⟩
      · obtain ⟨_, _, _, _, _, _, _, _, hEq, _⟩ :=
          mem_gSortCar_isGTypeAt H bud env U v (hAppMem hmot hk)
        rw [hEq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
      · obtain ⟨_, _, _, _, _, _, _, _, hEq, _⟩ :=
          mem_gSortCar_isGTypeAt H bud env U v
            (hAppMem hmot (by rw [hCarN, mem_gNatCar_iff]; exact .succ hvk))
        rw [hEq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
    · have hEmW : HasTypeB InBound bud env U v (.app (em.liftN pre.length 0) ek :: Δ')
          ((em.liftN pre.length 0).liftN 1 0) (.forallE (.const vNameNat []) (.sort l)) := by
        simpa [HasTypeB, VExpr.liftN] using
          IsDefEqB.weakenN (Δ := [.app (em.liftN pre.length 0) ek]) hcl hEm'
      have hEkW : HasTypeB InBound bud env U v (.app (em.liftN pre.length 0) ek :: Δ')
          (ek.liftN 1 0) (.const vNameNat []) := by
        simpa [HasTypeB, VExpr.liftN] using
          IsDefEqB.weakenN (Δ := [.app (em.liftN pre.length 0) ek]) hcl hEkTy
      have hSkW : HasTypeB InBound bud env U v (.app (em.liftN pre.length 0) ek :: Δ')
          (.app (.const vNameNatSucc []) (ek.liftN 1 0)) (.const vNameNat []) := by
        simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hSC _) hEkW
      have hBodyW : HasTypeB InBound bud env U v (.app (em.liftN pre.length 0) ek :: Δ')
          (.app ((em.liftN pre.length 0).liftN 1 0) (.app (.const vNameNatSucc []) (ek.liftN 1 0)))
          (.sort l) := by
        simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hEmW hSkW
      exact .base ⟨.imax l l, ⟨hwl, hwl⟩, VLevel.equiv_refl _,
        by simpa [VExpr.liftN, VExpr.inst, VExpr.liftN_zero,
            show ¬ (1 : Nat) ≤ 0 from by decide, show ¬ (2 : Nat) ≤ 1 from by decide,
            show (1 + 1 : Nat) = 2 from rfl, show (0 + 1 : Nat) = 1 from rfl, hLift2] using
          IsDefEqB.forallEDF hBl hBl hAppk hBodyW⟩
  · unfold gPiLvl; rw [decLvlSet_encLvlSet]
    refine ⟨.succ .zero, .imax l l, ?_, fun k hk => ?_, VLevel.equiv_refl _⟩
    · unfold gNatType; rw [gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
    · rw [gLvl_gPi, gPiLvl, decLvlSet_encLvlSet]
      refine ⟨l, l, ?_, fun _ _ => ?_, VLevel.equiv_refl _⟩
      · obtain ⟨_, _, _, _, _, _, _, _, hEq, _⟩ :=
          mem_gSortCar_isGTypeAt H bud env U v (hAppMem hmot hk)
        rw [hEq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
      · have hvk : ValidGNat H bud env U v k := by rwa [hCarN, mem_gNatCar_iff] at hk
        obtain ⟨_, _, _, _, _, _, _, _, hEq, _⟩ :=
          mem_gSortCar_isGTypeAt H bud env U v
            (hAppMem hmot (by rw [hCarN, mem_gNatCar_iff]; exact .succ hvk))
        rw [hEq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _

theorem gNatRec_app_isDefEqB (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hcR : env.constants vNameNat.mkRec = some ⟨1, natRecTyB⟩)
    (hokN : bud.okConst vNameNat []) (hokZ : bud.okConst vNameNatZero [])
    (hokS : bud.okConst vNameNatSucc [])
    {l1 l2 : VLevel} (hw1 : l1.WF U) (hw2 : l2.WF U) (heq : l1.Equiv l2)
    (hBs : InBound (l1.eval v + 1)) (hokR : bud.okConst vNameNat.mkRec [l1.eval v])
    {mot cz cs n : H.Val} {Δ : List VExpr} {em1 em2 ecz1 ecz2 ecs1 ecs2 en1 en2 T : VExpr}
    (hmot : H.mem mot (gEffCar H bud env U v (gNatMotTy H bud env U v l1)))
    (hcz : H.mem cz (gEffCar H bud env U v (gApp H mot (gNatZero H))))
    (hcs : H.mem cs (gEffCar H bud env U v (gNatSuccMinorTy H bud env U v mot)))
    (hn : H.mem n (gEffCar H bud env U v (gNatType H bud env U v)))
    (hm1 : gEffRel H bud env U v (gNatMotTy H bud env U v l1) mot Δ em1)
    (hm2 : gEffRel H bud env U v (gNatMotTy H bud env U v l1) mot Δ em2)
    (hz1 : gEffRel H bud env U v (gApp H mot (gNatZero H)) cz Δ ecz1)
    (hz2 : gEffRel H bud env U v (gApp H mot (gNatZero H)) cz Δ ecz2)
    (hs1 : gEffRel H bud env U v (gNatSuccMinorTy H bud env U v mot) cs Δ ecs1)
    (hs2 : gEffRel H bud env U v (gNatSuccMinorTy H bud env U v mot) cs Δ ecs2)
    (hn1 : gEffRel H bud env U v (gNatType H bud env U v) n Δ en1)
    (hn2 : gEffRel H bud env U v (gNatType H bud env U v) n Δ en2)
    (hT : decKSet H (gSyn H (gApp H mot n)) Δ T) :
    IsDefEqB InBound bud env U v Δ
      (.app (.app (.app (.app (.const vNameNat.mkRec [l1]) em1) ecz1) ecs1) en1)
      (.app (.app (.app (.app (.const vNameNat.mkRec [l2]) em2) ecz2) ecs2) en2) T := by
  have hBl : InBound (l1.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hBimL : InBound ((VLevel.imax l1 l1).eval v) := inBound_imax H hBl hBl
  have hBimS : InBound ((VLevel.imax (.succ .zero) (.imax l1 l1)).eval v) :=
    inBound_imax H H.inBound_one hBimL
  have hNT := (gNatType_mem_gSortCar H bud env U v hcl hcN hcS hokN hokS).2
  have hCarN := gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS
  have hZ_mem : H.mem (gNatZero H) (gEffCar H bud env U v (gNatType H bud env U v)) := by
    rw [hCarN, mem_gNatCar_iff]; exact .zero
  obtain ⟨_, _, hAppMem, hSsMem, hEmSpec⟩ :=
    gNat_mot_aux H bud env U v hcl hvPos hcN hcS hokN hokS hw1 hBs
  obtain ⟨_, hEmEq, hEmApp, hSsSyn⟩ := hEmSpec hmot hm1
  have hRecDF : IsDefEqB InBound bud env U v Δ
      (.const vNameNat.mkRec [l1]) (.const vNameNat.mkRec [l2]) (natRecTyB.instL [l1]) :=
    .constDF hcR rfl rfl (fun l' hl' => by simp at hl'; exact hl' ▸ hw1)
      (fun l' hl' => by simp at hl'; exact hl' ▸ hw2) (.cons heq .nil) (by simpa using hokR)
  have hZrel : gEffRel H bud env U v (gNatType H bud env U v) (gNatZero H) Δ
      (.const vNameNatZero []) := by
    rw [gEffRel_gNatType_iff H bud env U v hcl hcN hcS hokN hokS .zero, gNatRelVal_zero]
    unfold gNatZeroSyn; rw [decKSet_encKSet]
    exact .constDF hcZ rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokZ
  have hCzEq : IsDefEqB InBound bud env U v Δ ecz1 ecz2 (.app em1 (.const vNameNatZero [])) :=
    isDefEqB_of_gEffRel_both H hBl (hAppMem hmot hZ_mem) hcz (hEmApp hZ_mem hZrel) hz1 hz2
  have hCsEq : IsDefEqB InBound bud env U v Δ ecs1 ecs2
      (.forallE (.const vNameNat [])
        (.forallE (.app (em1.liftN 1 0) (.bvar 0))
          (.app (em1.liftN 2 0) (.app (.const vNameNatSucc []) (.bvar 1))))) :=
    isDefEqB_of_gEffRel_both H hBimS (hSsMem hmot) hcs hSsSyn hs1 hs2
  have hEnEq : IsDefEqB InBound bud env U v Δ en1 en2 (.const vNameNat []) :=
    isDefEqB_of_gEffRel_both H (l := .succ .zero) H.inBound_one hNT hn
      (by unfold gNatType; rw [gSyn_gType]; exact gNatSyn_self H bud env U v hcN hokN Δ) hn1 hn2
  have hInst1 : (natRecTyB.instL [l1]) =
      .forallE (.forallE (.const vNameNat []) (.sort l1))
        (.forallE (.app (.bvar 0) (.const vNameNatZero []))
          (.forallE (.forallE (.const vNameNat [])
              (.forallE (.app (.bvar 2) (.bvar 0))
                (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
            (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0))))) := by
    simp [natRecTyB, VExpr.instL, VLevel.inst]
  have h1 := IsDefEqB.appDF (hInst1 ▸ hRecDF) (hEmEq hm2)
  have h2 := IsDefEqB.appDF
    (by simpa [VExpr.inst, VExpr.liftN, VExpr.liftN_zero] using h1) hCzEq
  have h3 := IsDefEqB.appDF
    (by
      have hL1 : (em1.liftN 2 0).inst ecz1 1 = em1.liftN 1 0 := by
        rw [show (2 : Nat) = 1 + 1 from rfl,
          ← VExpr.liftN_liftN_add em1 1 1 0 1 (Nat.zero_le 1) (Nat.le_refl 1)]
        exact VExpr.inst_liftN _ _ 1
      have hL2 : (em1.liftN 3 0).inst ecz1 2 = em1.liftN 2 0 := by
        rw [show (3 : Nat) = 2 + 1 from rfl,
          ← VExpr.liftN_liftN_add em1 2 1 0 2 (Nat.zero_le 2) (Nat.le_refl 2)]
        exact VExpr.inst_liftN _ _ 2
      simpa [VExpr.inst, VExpr.liftN, VExpr.liftN_zero,
        show (0 + 1 : Nat) = 1 from rfl, show (1 + 1 : Nat) = 2 from rfl,
        hL1, hL2] using h2) hCsEq
  have h4 := IsDefEqB.appDF
    (by
      have hL3 : (em1.liftN 2 0).inst ecs1 1 = em1.liftN 1 0 := by
        rw [show (2 : Nat) = 1 + 1 from rfl,
          ← VExpr.liftN_liftN_add em1 1 1 0 1 (Nat.zero_le 1) (Nat.le_refl 1)]
        exact VExpr.inst_liftN _ _ 1
      simpa [VExpr.inst, VExpr.liftN, VExpr.liftN_zero,
        show (0 + 1 : Nat) = 1 from rfl, hL3] using h3) hEnEq
  have h4' : IsDefEqB InBound bud env U v Δ
      (.app (.app (.app (.app (.const vNameNat.mkRec [l1]) em1) ecz1) ecs1) en1)
      (.app (.app (.app (.app (.const vNameNat.mkRec [l2]) em2) ecz2) ecs2) en2)
      (.app em1 en1) := by
    have hL5 : (em1.liftN 1 0).inst en1 0 = em1 := VExpr.inst_liftN _ _ 0
    simpa [VExpr.inst, VExpr.liftN, VExpr.liftN_zero, hL5] using h4
  obtain ⟨_, _, _, synMn, _, _, _, _, hMneq, _, _, hTyMn, _⟩ :=
    mem_gSortCar_isGTypeAt H bud env U v (hAppMem hmot hn)
  have hEmn := hEmApp hn hn1
  rw [hMneq, gSyn_gType] at hEmn hT
  exact (hTyMn.2.2.2.1 Δ _ T hEmn hT).transfer_isDefEqB hBl h4'

theorem gNatRecVal_congr (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hcR : env.constants vNameNat.mkRec = some ⟨1, natRecTyB⟩)
    (hokN : bud.okConst vNameNat []) (hokZ : bud.okConst vNameNatZero [])
    (hokS : bud.okConst vNameNatSucc [])
    {l1 l2 : VLevel} (hw1 : l1.WF U) (hw2 : l2.WF U) (heq : l1.Equiv l2)
    (hBs : InBound (l1.eval v + 1)) (hokR : bud.okConst vNameNat.mkRec [l1.eval v]) :
    gNatRecVal H bud env U v l1 = gNatRecVal H bud env U v l2 := by
  have hB1 : InBound (l1.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hS_eq : gSort H bud env U v l1 = gSort H bud env U v l2 :=
    gSort_congr_lvl H bud env U v hw1 hw2 heq hB1
  have hM_eq : gNatMotTy H bud env U v l1 = gNatMotTy H bud env U v l2 := by
    unfold gNatMotTy; rw [hS_eq]
  have hCarN := gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS
  unfold gNatRecVal; simp only [hM_eq]
  refine gLam_congr H bud env U v fun mot hmot =>
    gLam_congr H bud env U v fun cz hcz =>
      gLam_congr H bud env U v fun cs hcs =>
        gLam_congr H bud env U v fun n hn => ?_
  have hmot1 : H.mem mot (gEffCar H bud env U v (gNatMotTy H bud env U v l1)) := by
    rwa [hM_eq]
  have hvn : ValidGNat H bud env U v n := by rwa [hCarN, mem_gNatCar_iff] at hn
  induction hvn with
  | zero => rw [gNatRecStep_zero, gNatRecStep_zero]
  | succ hvx ih =>
    rw [gNatRecStep_succ H bud env U v l1 mot cz cs hvx,
      gNatRecStep_succ H bud env U v l2 mot cz cs hvx, ih (by rwa [hCarN, mem_gNatCar_iff])]
  | neut hφ hTm =>
    rw [gNatRecStep_neut H bud env U v l1 mot cz cs hφ hTm,
      gNatRecStep_neut H bud env U v l2 mot cz cs hφ hTm]
    congr 1; apply encKSet_ext; intro Δ e
    constructor
    · rintro ⟨em, ecz, ecs, en, T, hm, hz, hs, hn', hT, he⟩
      exact ⟨em, ecz, ecs, en, T, by rwa [← hM_eq], hz, hs, hn', hT,
        .trans he (gNatRec_app_isDefEqB H bud env U v hcl hvPos hcN hcZ hcS hcR
          hokN hokZ hokS hw1 hw2 heq hBs hokR hmot1 hcz hcs hn hm hm hz hz hs hs hn' hn' hT)⟩
    · rintro ⟨em, ecz, ecs, en, T, hm, hz, hs, hn', hT, he⟩
      have hm1 : gEffRel H bud env U v (gNatMotTy H bud env U v l1) mot Δ em := by rwa [hM_eq]
      exact ⟨em, ecz, ecs, en, T, hm1, hz, hs, hn', hT,
        .trans he (.symm (gNatRec_app_isDefEqB H bud env U v hcl hvPos hcN hcZ hcS hcR
          hokN hokZ hokS hw1 hw2 heq hBs hokR hmot1 hcz hcs hn hm1 hm1 hz hz hs hs hn' hn' hT))⟩


end GNatRecSec

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 natRecTyB
#assert_std3 natIotaZeroDfB
#assert_std3 natIotaSuccDfB
#assert_std3 vNatDecl_recType_eq
#assert_std3 vNatDecl_allDefEqs_eq
#assert_std3 gNatZero
#assert_std3 gNatSuccNode
#assert_std3 gNatNeutNode
#assert_std3 gNatZero_ne_empty
#assert_std3 gNatSuccNode_ne_empty
#assert_std3 gNatNeutNode_ne_empty
#assert_std3 gNatZero_ne_succNode
#assert_std3 gNatZero_ne_neutNode
#assert_std3 gNatSuccNode_ne_neutNode
#assert_std3 gNatSuccNode_inj
#assert_std3 gNatNeutNode_inj
#assert_std3 gNatShapeSet
#assert_std3 gNatBranch
#assert_std3 gNatShapeSet_mem_U1
#assert_std3 gNatBranch_mem_U1
#assert_std3 gNatW
#assert_std3 gNatW_mem_U1
#assert_std3 NatChild
#assert_std3 gNatSyn
#assert_std3 gNatZeroSyn
#assert_std3 gNatSuccSyn
#assert_std3 ValidGNat
#assert_std3 ValidGNat.mem_gNatW
#assert_std3 ValidGNat.acc
#assert_std3 ValidGNat.ne_empty
#assert_std3 gNatCar
#assert_std3 mem_gNatCar_iff
#assert_std3 gNatRelAcc
#assert_std3 gNatRelVal
#assert_std3 gNatRelVal_zero
#assert_std3 gNatRelVal_succ
#assert_std3 gNatRelVal_neut
#assert_std3 gNatRel
#assert_std3 gNatRefl
#assert_std3 gNatType
#assert_std3 gTag_gNatType
#assert_std3 gNatSyn_isTySyn
#assert_std3 gNatSyn_self
#assert_std3 gNatType_mem_gSortCar
#assert_std3 gEffCar_gNatType
#assert_std3 gEffRel_gNatType_iff
#assert_std3 gNatSuccVal
#assert_std3 gNatSuccVal_spec
#assert_std3 gNatMotTy
#assert_std3 gNatSuccMinorTy
#assert_std3 natRecNeutSyn
#assert_std3 gNatRecAcc
#assert_std3 gNatRecStep
#assert_std3 gNatRecStep_zero
#assert_std3 gNatRecStep_succ
#assert_std3 gNatRecStep_neut
#assert_std3 gNatRecVal
#assert_std3 gNat_mot_aux
#assert_std3 gNatRec_app_isDefEqB
#assert_std3 gNatRecVal_congr

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvRecIndNatBase
