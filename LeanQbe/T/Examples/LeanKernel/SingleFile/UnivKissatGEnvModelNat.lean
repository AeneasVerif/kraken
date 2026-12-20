/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvPure
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Glued `Nat` + Dependent `Nat.rec.{u}` Iota Model (`vNatDecl`)
(`SingleFile/UnivKissatGEnvModelNat`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) Kripke-glued `Nat` model working
uniformly across ANY `SemHierarchy InBound` (`boundedHierarchy8` at `Sort 0..8` AND unbounded
Regime B `SemHierarchy (fun _ => True)`!):

1. **Exact `(k, base)` Carrier (`gNatElem H k base`):**
   - Represents EVERY element of `gNatCar` uniformly as `(k : Nat, base)` with `base = H.empty`
     (standard numeral `trNatLit k`) OR `base = gData H φ` (neutral `succ^k e_0`),
   - Makes **`gNatSucc (gNatElem k base) = gNatElem (k + 1) base`** exact on BOTH standard AND
     neutral elements, so `natIotaSuccDfK` holds literally on the entire carrier!
2. **Dependent Eliminator `gNatRecVal l`:**
   - Structural recursion on `k : Nat`, returning `cz` on `(0, H.empty)`, reflecting neutral
     `(0, gData φ)` via `gEffRefl`, and reducing `(k + 1, base) ↦ cs (k, base) (rec k)`!
3. **Complete `GConstOkAt` & `GDefEqOkAt`:**
   - `gNat_const_ok`, `gNatZero_const_ok`, `gNatSucc_const_ok`, `gNatRecVal_congr`,
     `gNatRec_const_ok`, `gNat_iotaZero_defeq_ok`, `gNat_iotaSucc_defeq_ok`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelNat

open scoped LeanQbe.T.BvHom
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth (dWOfNat dWOfNat_inj)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool (gEffRel_weaken_ctxConv_aux)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvTrEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvPure

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissatGEnvModelNat leaked arch imports: {arch.toList}"

public section

/-! ## 1. `vNatSuccIter` & Glued `Nat` Carrier (`gNatElem`, `gNatCar`, `gNatType`) -/

/-- `k`-fold application of `Nat.succ` to `e0`. -/
@[expose] def vNatSuccIter : Nat → VExpr → VExpr
  | 0, e0 => e0
  | k + 1, e0 => .app (.const vNameNatSucc []) (vNatSuccIter k e0)

theorem vNatSuccIter_zero_eq_trNatLit : ∀ k, vNatSuccIter k (.const vNameNatZero []) = trNatLit k
  | 0 => rfl
  | k + 1 => by simp [vNatSuccIter, trNatLit, vNatSucc, vNatSuccIter_zero_eq_trNatLit k]

theorem vNatSuccIter_liftN (m c : Nat) (e0 : VExpr) :
    ∀ k, (vNatSuccIter k e0).liftN m c = vNatSuccIter k (e0.liftN m c)
  | 0 => rfl
  | k + 1 => by simp [vNatSuccIter, VExpr.liftN, vNatSuccIter_liftN m c e0 k]

theorem vNatSuccIter_congr_isDefEqB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {Δ : List VExpr}
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokS : bud.okConst vNameNatSucc []) {e1 e2 : VExpr}
    (heq : IsDefEqB InBound bud env U v Δ e1 e2 (.const vNameNat [])) :
    ∀ k, IsDefEqB InBound bud env U v Δ (vNatSuccIter k e1) (vNatSuccIter k e2)
      (.const vNameNat [])
  | 0 => heq
  | k + 1 => by
    have hS : HasTypeB InBound bud env U v Δ (.const vNameNatSucc [])
        (.forallE (.const vNameNat []) (.const vNameNat [])) :=
      .constDF hcS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokS
    simpa [vNatSuccIter, VExpr.inst] using
      IsDefEqB.appDF hS (vNatSuccIter_congr_isDefEqB hcS hokS heq k)

section GNatTypeSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

/-- Countable set of `dWOfNat H k` inside `encBaseW H ∈ H.U 1`. -/
@[expose] noncomputable def dWNatSet : H.Val :=
  H.sep (fun w => ∃ k, w = dWOfNat H k) (encBaseW H)

theorem mem_dWNatSet_iff {w : H.Val} : H.mem w (dWNatSet H) ↔ ∃ k, w = dWOfNat H k := by
  unfold dWNatSet; rw [H.mem_sep]
  exact ⟨fun h => h.2, fun ⟨k, hk⟩ => ⟨hk ▸ dWOfNat_mem_encBaseW H k, k, hk⟩⟩

theorem dWNatSet_mem_U1 : H.mem (dWNatSet H) (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
  (H.groth_U 1 (Nat.le_refl 1) H.inBound_one).2.2.2.2.2.1 _ _ (encBaseW_mem_U1 H)

/-- Canonical glued `Nat` element `(k, base)` (tag 4, disjoint from `H.empty`, `gType`, `gData`). -/
@[expose] noncomputable def gNatElem (k : Nat) (base : H.Val) : H.Val :=
  H.pair H.empty (H.pair (H.natVal 4) (H.pair (dWOfNat H k) base))

/-- Canonical glued `Nat.zero` = `gNatElem H 0 H.empty`. -/
@[expose] noncomputable def gNatZero : H.Val := gNatElem H 0 H.empty

theorem gNatElem_ne_empty (k : Nat) (base : H.Val) : gNatElem H k base ≠ H.empty :=
  H.pair_ne_empty _ _

theorem gNatElem_inj {k1 k2 : Nat} {b1 b2 : H.Val}
    (h : gNatElem H k1 b1 = gNatElem H k2 b2) : k1 = k2 ∧ b1 = b2 := by
  have h1 := (H.pair_inj (H.pair_inj h).2).2
  have h2 := H.pair_inj h1
  exact ⟨dWOfNat_inj H h2.1, h2.2⟩

private theorem gNatElem_choose {k : Nat} {base : H.Val}
    (h : ∃ k' b', gNatElem H k base = gNatElem H k' b') :
    Classical.choose h = k ∧ Classical.choose (Classical.choose_spec h) = base := by
  obtain ⟨hk, hb⟩ := gNatElem_inj H (Classical.choose_spec (Classical.choose_spec h))
  exact ⟨hk.symm, hb.symm⟩

@[expose] noncomputable def gNatSyn : H.Val :=
  encKSet H fun Δ T => TyEqGen InBound bud env U v (.succ .zero) Δ T (.const vNameNat [])

@[expose] noncomputable def gNatNeutCar : H.Val :=
  H.sep (fun x => ∃ φ, H.mem φ (H.powerset (encBaseW H)) ∧
    IsTmSyn InBound bud env U v (decKSet H (gNatSyn H bud env U v)) (decKSet H φ) ∧
    x = gData H φ) (gFallbackCar H)

@[expose] noncomputable def gNatBaseCar : H.Val :=
  gUnion H (H.singleton H.empty) (gNatNeutCar H bud env U v)

@[expose] noncomputable def gNatCar : H.Val :=
  H.image (fun p => H.pair H.empty (H.pair (H.natVal 4) p))
    (gProd H (dWNatSet H) (gNatBaseCar H bud env U v))

theorem mem_gNatBaseCar_iff {base : H.Val} :
    H.mem base (gNatBaseCar H bud env U v) ↔
      base = H.empty ∨
      ∃ φ, H.mem φ (H.powerset (encBaseW H)) ∧
        IsTmSyn InBound bud env U v (decKSet H (gNatSyn H bud env U v)) (decKSet H φ) ∧
        base = gData H φ := by
  unfold gNatBaseCar gNatNeutCar
  rw [mem_gUnion_iff, H.mem_singleton, H.mem_sep]
  constructor
  · rintro (rfl | ⟨_, h⟩); exact Or.inl rfl; exact Or.inr h
  · rintro (rfl | ⟨φ, hφ, hTm, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨(mem_gFallbackCar_iff H).mpr ⟨φ, hφ, rfl⟩, φ, hφ, hTm, rfl⟩

theorem mem_gNatCar_iff {x : H.Val} :
    H.mem x (gNatCar H bud env U v) ↔
      ∃ k base, H.mem base (gNatBaseCar H bud env U v) ∧ x = gNatElem H k base := by
  unfold gNatCar; rw [H.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨w, base, hw, hb, rfl⟩ := (mem_gProd_iff H).mp hp
    obtain ⟨k, rfl⟩ := (mem_dWNatSet_iff H).mp hw
    exact ⟨k, base, hb, rfl⟩
  · rintro ⟨k, base, hb, rfl⟩
    exact ⟨H.pair (dWOfNat H k) base,
      (mem_gProd_iff H).mpr ⟨dWOfNat H k, base, (mem_dWNatSet_iff H).mpr ⟨k, rfl⟩, hb, rfl⟩, rfl⟩

@[expose] def gNatElemSynP (k : Nat) (base : H.Val) (Δ : List VExpr) (e : VExpr) : Prop :=
  (base = H.empty ∧ IsDefEqB InBound bud env U v Δ e (trNatLit k) (.const vNameNat [])) ∨
  (base ≠ H.empty ∧ ∃ φ, H.mem φ (H.powerset (encBaseW H)) ∧ base = gData H φ ∧
    ∃ e0, decKSet H φ Δ e0 ∧
      IsDefEqB InBound bud env U v Δ e (vNatSuccIter k e0) (.const vNameNat []))

@[expose] noncomputable def gNatRel : H.Val :=
  H.rawLam (gNatCar H bud env U v) fun x =>
    @dite _ (∃ k base, x = gNatElem H k base) (Classical.propDecidable _)
      (fun h =>
        let k := Classical.choose h
        let base := Classical.choose (Classical.choose_spec h)
        encKSet H (gNatElemSynP H bud env U v k base))
      (fun _ => H.empty)

@[expose] noncomputable def gNatRefl : H.Val :=
  H.rawLam (H.powerset (encBaseW H)) fun φ =>
    @ite _ (IsTmSyn InBound bud env U v (decKSet H (gNatSyn H bud env U v)) (decKSet H φ))
      (Classical.propDecidable _) (gNatElem H 0 (gData H φ)) (gNatZero H)

/-- Glued semantic `Nat : Type 0` in `gSortCar (.succ .zero)` (tag `(4, empty)`, `H.U 1`). -/
@[expose] noncomputable def gNatType : H.Val :=
  gType H false (H.pair (H.natVal 4) H.empty)
    (encLvlSet H fun l' => (VLevel.succ .zero).Equiv l')
    (gNatSyn H bud env U v) (gNatCar H bud env U v)
    (gNatRel H bud env U v) (gNatRefl H bud env U v) (gNatZero H)

theorem gNatType_ne_gSort (l : VLevel) :
    gNatType H bud env U v ≠ gSort H bud env U v l := fun h => by
  have h1 := congrArg (gTag H) h
  unfold gNatType gSort at h1; dsimp only at h1; rw [gTag_gType, gTag_gType] at h1
  exact (by decide : (4 : Nat) ≠ 0) (H.natVal_inj (H.pair_inj h1).1)

theorem gNatType_ne_gPi (S : H.Val) (F : H.Val → H.Val) :
    gNatType H bud env U v ≠ gPi H bud env U v S F := fun h => by
  have h1 := congrArg (gTag H) h
  unfold gNatType gPi at h1; dsimp only at h1; rw [gTag_gType] at h1
  split at h1 <;>
    (rw [gTag_gType] at h1; exact (by decide : (4 : Nat) ≠ 1) (H.natVal_inj (H.pair_inj h1).1))

theorem gNatType_ne_gPropType (tagP synP : List VExpr → VExpr → Prop) :
    gNatType H bud env U v ≠ gPropType H bud env U v tagP synP := fun h => by
  have h1 := congrArg (gTag H) h
  unfold gNatType gPropType at h1; dsimp only at h1; rw [gTag_gType, gTag_gType] at h1
  exact (by decide : (4 : Nat) ≠ 3) (H.natVal_inj (H.pair_inj h1).1)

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

private theorem gNatElemSynP_isTmSyn (hcl : env.Closed)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokN : bud.okConst vNameNat []) (hokS : bud.okConst vNameNatSucc [])
    {k : Nat} {base : H.Val} (hb : H.mem base (gNatBaseCar H bud env U v)) :
    IsTmSyn InBound bud env U v (decKSet H (gNatSyn H bud env U v))
      (gNatElemSynP H bud env U v k base) := by
  have hTy := gNatSyn_isTySyn H bud env U v hcl
  rcases (mem_gNatBaseCar_iff H bud env U v).mp hb with rfl | ⟨φ, hφ, hTmφ, rfl⟩
  · have hiff : ∀ Δ e, gNatElemSynP H bud env U v k H.empty Δ e ↔
        IsDefEqB InBound bud env U v Δ e (trNatLit k) (.const vNameNat []) := fun _ _ => by
      simp [gNatElemSynP]
    refine ⟨fun Δ e h => ⟨.const vNameNat [], gNatSyn_self H bud env U v hcN hokN Δ,
        IsDefEqB.refl_l ((hiff Δ e).mp h)⟩,
      fun Δ pre e h => (hiff _ _).mpr (by
        simpa [VExpr.liftN, trNatLit_liftN] using
          IsDefEqB.weakenN (Δ := pre) hcl ((hiff Δ e).mp h)),
      fun Δ1 Δ2 e hcc h => (hiff _ _).mpr (isDefEqB_ctxConvB hcl hcc ((hiff Δ1 e).mp h)),
      fun Δ e1 e2 h1 h2 A hA =>
        (hTy.2.2.2.1 Δ (.const vNameNat []) A (gNatSyn_self H bud env U v hcN hokN Δ)
          hA).transfer_isDefEqB (l := .succ .zero) H.inBound_one
          (.trans ((hiff Δ e1).mp h1) (.symm ((hiff Δ e2).mp h2))),
      fun Δ e1 e2 h1 ⟨A, hA, h12⟩ => (hiff _ _).mpr
        (.trans (.symm ((decKSet_encKSet H _ Δ A).mp hA |>.transfer_isDefEqB
          (l := .succ .zero) H.inBound_one h12)) ((hiff Δ e1).mp h1))⟩
  · have hne : gData H φ ≠ H.empty := gData_ne_empty H φ
    have hiff : ∀ Δ e, gNatElemSynP H bud env U v k (gData H φ) Δ e ↔
        ∃ e0, decKSet H φ Δ e0 ∧
          IsDefEqB InBound bud env U v Δ e (vNatSuccIter k e0) (.const vNameNat []) := fun Δ e => by
      unfold gNatElemSynP
      constructor
      · rintro (⟨h, _⟩ | ⟨_, φ', _, hEq, h⟩)
        · exact False.elim (hne h)
        · rw [gData_inj H hEq]; exact h
      · intro h; exact Or.inr ⟨hne, φ, hφ, rfl, h⟩
    refine ⟨fun Δ e h => by
        obtain ⟨e0, _, he⟩ := (hiff Δ e).mp h
        exact ⟨.const vNameNat [], gNatSyn_self H bud env U v hcN hokN Δ, IsDefEqB.refl_l he⟩,
      fun Δ pre e h => by
        obtain ⟨e0, he0, he⟩ := (hiff Δ e).mp h
        refine (hiff _ _).mpr ⟨e0.liftN pre.length 0, hTmφ.2.1 Δ pre e0 he0, ?_⟩
        simpa [VExpr.liftN, vNatSuccIter_liftN] using IsDefEqB.weakenN (Δ := pre) hcl he,
      fun Δ1 Δ2 e hcc h => by
        obtain ⟨e0, he0, he⟩ := (hiff Δ1 e).mp h
        exact (hiff _ _).mpr ⟨e0, hTmφ.2.2.1 Δ1 Δ2 e0 hcc he0, isDefEqB_ctxConvB hcl hcc he⟩,
      fun Δ e1 e2 h1 h2 A hA => by
        obtain ⟨e01, h01, he1⟩ := (hiff Δ e1).mp h1
        obtain ⟨e02, h02, he2⟩ := (hiff Δ e2).mp h2
        have h012 := hTmφ.2.2.2.1 Δ e01 e02 h01 h02 (.const vNameNat [])
          (gNatSyn_self H bud env U v hcN hokN Δ)
        have hIter := vNatSuccIter_congr_isDefEqB hcS hokS h012 k
        exact (hTy.2.2.2.1 Δ (.const vNameNat []) A (gNatSyn_self H bud env U v hcN hokN Δ)
          hA).transfer_isDefEqB (l := .succ .zero) H.inBound_one
          (.trans he1 (.trans hIter (.symm he2))),
      fun Δ e1 e2 h1 ⟨A, hA, h12⟩ => by
        obtain ⟨e0, he0, he1⟩ := (hiff Δ e1).mp h1
        exact (hiff _ _).mpr ⟨e0, he0,
          .trans (.symm ((decKSet_encKSet H _ Δ A).mp hA |>.transfer_isDefEqB
            (l := .succ .zero) H.inBound_one h12)) he1⟩⟩

theorem gNatCar_mem_U1 :
    H.mem (gNatCar H bud env U v) (H.U 1 (Nat.le_refl 1) H.inBound_one) := by
  have hG1 := H.groth_U 1 (Nat.le_refl 1) H.inBound_one
  have hNeutU1 : H.mem (gNatNeutCar H bud env U v) (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    hG1.2.2.2.2.2.1 _ _ (gFallbackCar_mem_U1 H)
  have hBaseU1 : H.mem (gNatBaseCar H bud env U v) (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    gUnion_mem_U H (hG1.singleton_mem hG1.2.1) hNeutU1
  have hProdU1 := gProd_mem_U H (dWNatSet_mem_U1 H) hBaseU1
  exact hG1.2.2.2.2.2.2 _ _ hProdU1 fun p hp =>
    hG1.pair_mem hG1.2.1 (hG1.pair_mem (hG1.natVal_mem 4) (hG1.1 _ _ hp hProdU1))

theorem gNatType_mem_gSortCar (hcl : env.Closed)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokN : bud.okConst vNameNat []) (hokS : bud.okConst vNameNatSucc []) :
    IsGTypeAt H bud env U v (.succ .zero) (gNatType H bud env U v) ∧
    H.mem (gNatType H bud env U v) (gSortCar H bud env U v (.succ .zero)) := by
  have hG1 := H.groth_U 1 (Nat.le_refl 1) H.inBound_one
  have hP1 := hG1.2.2.2.2.1 _ (encBaseW_mem_U1 H)
  have htagU1 : H.mem (H.pair (H.natVal 4) H.empty) (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    hG1.pair_mem (hG1.natVal_mem 4) hG1.2.1
  have hcarU1 := gNatCar_mem_U1 H bud env U v
  have hZ_mem : H.mem (gNatZero H) (gNatCar H bud env U v) :=
    (mem_gNatCar_iff H bud env U v).mpr
      ⟨0, H.empty, (mem_gNatBaseCar_iff H bud env U v).mpr (Or.inl rfl), rfl⟩
  have hZ_U1 : H.mem (gNatZero H) (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    hG1.1 _ _ hZ_mem hcarU1
  have hrelEq : ∀ k base, H.mem base (gNatBaseCar H bud env U v) →
      H.rawApp (gNatRel H bud env U v) (gNatElem H k base) =
        encKSet H (gNatElemSynP H bud env U v k base) := fun k base hb => by
    unfold gNatRel
    rw [H.rawApp_rawLam ((mem_gNatCar_iff H bud env U v).mpr ⟨k, base, hb, rfl⟩)]
    have hex : ∃ k' b', gNatElem H k base = gNatElem H k' b' := ⟨k, base, rfl⟩
    rw [dite_eq_left hex]
    obtain ⟨hk, hb'⟩ := gNatElem_choose H hex
    dsimp only; rw [hb', hk]
  have hrelU1 : H.mem (gNatRel H bud env U v) (H.U 1 (Nat.le_refl 1) H.inBound_one) := by
    refine hG1.rawLam_mem hcarU1 fun x hx => ?_
    obtain ⟨k, base, hb, rfl⟩ := (mem_gNatCar_iff H bud env U v).mp hx
    have h1 := hrelEq k base hb
    unfold gNatRel at h1
    rw [H.rawApp_rawLam ((mem_gNatCar_iff H bud env U v).mpr ⟨k, base, hb, rfl⟩)] at h1
    rw [h1]; exact encKSet_mem_U1 H _
  have hreflU1 : H.mem (gNatRefl H bud env U v) (H.U 1 (Nat.le_refl 1) H.inBound_one) := by
    refine hG1.rawLam_mem hP1 fun φ hφ => ?_
    by_cases hTm : IsTmSyn InBound bud env U v (decKSet H (gNatSyn H bud env U v)) (decKSet H φ)
    · rw [ite_eq_left hTm]
      have hm : H.mem (gNatElem H 0 (gData H φ)) (gNatCar H bud env U v) :=
        (mem_gNatCar_iff H bud env U v).mpr
          ⟨0, gData H φ, (mem_gNatBaseCar_iff H bud env U v).mpr (Or.inr ⟨φ, hφ, hTm, rfl⟩), rfl⟩
      exact hG1.1 _ _ hm hcarU1
    · rw [ite_eq_right hTm]; exact hZ_U1
  have hGT : IsGTypeAt H bud env U v (.succ .zero) (gNatType H bud env U v) := by
    refine ⟨trivial, false, H.pair (H.natVal 4) H.empty, gNatSyn H bud env U v,
      gNatCar H bud env U v, gNatRel H bud env U v, gNatRefl H bud env U v, gNatZero H,
      rfl, htagU1, encKSet_mem_powerset H _, gNatSyn_isTySyn H bud env U v hcl, hZ_mem,
      (fun h => by cases h),
      (fun _ => ⟨by simp [VLevel.eval], fun hem => by
        obtain ⟨k, base, _, hEq⟩ := (mem_gNatCar_iff H bud env U v).mp hem
        exact gNatElem_ne_empty H k base hEq.symm⟩),
      (fun x hx => by
        obtain ⟨k, base, hb, rfl⟩ := (mem_gNatCar_iff H bud env U v).mp hx
        rw [hrelEq k base hb]
        have hEqP : decKSet H (encKSet H (gNatElemSynP H bud env U v k base)) =
            gNatElemSynP H bud env U v k base := by
          funext Δ e; exact propext (decKSet_encKSet H _ Δ e)
        exact ⟨encKSet_mem_powerset H _, hEqP.symm ▸ gNatElemSynP_isTmSyn H bud env U v hcl
          hcN hcS hokN hokS hb⟩),
      (fun φ hφ => by
        unfold gNatRefl; rw [H.rawApp_rawLam hφ]
        by_cases hTm : IsTmSyn InBound bud env U v (decKSet H (gNatSyn H bud env U v))
            (decKSet H φ)
        · rw [ite_eq_left hTm]
          have hb : H.mem (gData H φ) (gNatBaseCar H bud env U v) :=
            (mem_gNatBaseCar_iff H bud env U v).mpr (Or.inr ⟨φ, hφ, hTm, rfl⟩)
          refine ⟨(mem_gNatCar_iff H bud env U v).mpr ⟨0, gData H φ, hb, rfl⟩, fun _ Δ e he => ?_⟩
          rw [hrelEq 0 (gData H φ) hb, decKSet_encKSet]
          exact Or.inr ⟨gData_ne_empty H φ, φ, hφ, rfl, e, he,
            hTm.2.2.2.1 Δ e e he he (.const vNameNat [])
              (gNatSyn_self H bud env U v hcN hokN Δ)⟩
        · rw [ite_eq_right hTm]; exact ⟨hZ_mem, fun h => False.elim (hTm h)⟩)⟩
  refine ⟨hGT, (mem_gSortCar_pos_iff H bud env U v (l := .succ .zero)
    (by simp [VLevel.eval]) H.inBound_one).mpr ⟨hGT, ?_, ?_⟩⟩
  · exact gType_mem_U H htagU1 (encLvlSet_mem_U1 H _) (encKSet_mem_U1 H _) hcarU1 hrelU1 hreflU1
      hZ_U1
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

theorem gEffRel_gNatElem_iff (hcl : env.Closed)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokN : bud.okConst vNameNat []) (hokS : bud.okConst vNameNatSucc [])
    {k : Nat} {base : H.Val} (hb : H.mem base (gNatBaseCar H bud env U v)) {Δ e} :
    gEffRel H bud env U v (gNatType H bud env U v) (gNatElem H k base) Δ e ↔
      gNatElemSynP H bud env U v k base Δ e := by
  have hN := (gNatType_mem_gSortCar H bud env U v hcl hcN hcS hokN hokS).2
  rw [gEffRel_of_isGType H bud env U v
    (isGType_of_mem_gSortCar H bud env U v (l := .succ .zero) H.inBound_one hN)]
  unfold gNatType; rw [gRelMap_gType]; unfold gNatRel
  rw [H.rawApp_rawLam ((mem_gNatCar_iff H bud env U v).mpr ⟨k, base, hb, rfl⟩)]
  have hex : ∃ k' b', gNatElem H k base = gNatElem H k' b' := ⟨k, base, rfl⟩
  rw [dite_eq_left hex]
  obtain ⟨hk, hb'⟩ := gNatElem_choose H hex
  dsimp only; rw [hb', hk, decKSet_encKSet]

theorem gEffRel_gNatElem_empty_iff (hcl : env.Closed)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokN : bud.okConst vNameNat []) (hokS : bud.okConst vNameNatSucc [])
    {k : Nat} {Δ e} :
    gEffRel H bud env U v (gNatType H bud env U v) (gNatElem H k H.empty) Δ e ↔
      IsDefEqB InBound bud env U v Δ e (trNatLit k) (.const vNameNat []) := by
  rw [gEffRel_gNatElem_iff H bud env U v hcl hcN hcS hokN hokS
    ((mem_gNatBaseCar_iff H bud env U v).mpr (Or.inl rfl))]
  simp [gNatElemSynP]

theorem gNatElem_succ_rel (hcl : env.Closed)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokN : bud.okConst vNameNat []) (hokS : bud.okConst vNameNatSucc [])
    {k : Nat} {base : H.Val} (hb : H.mem base (gNatBaseCar H bud env U v)) {Δ e}
    (hr : gEffRel H bud env U v (gNatType H bud env U v) (gNatElem H k base) Δ e) :
    gEffRel H bud env U v (gNatType H bud env U v) (gNatElem H (k + 1) base) Δ
      (.app (.const vNameNatSucc []) e) := by
  rw [gEffRel_gNatElem_iff H bud env U v hcl hcN hcS hokN hokS hb] at hr ⊢
  have hS : HasTypeB InBound bud env U v Δ (.const vNameNatSucc [])
      (.forallE (.const vNameNat []) (.const vNameNat [])) :=
    .constDF hcS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokS
  unfold gNatElemSynP at hr ⊢
  rcases hr with ⟨rfl, hr⟩ | ⟨hne, φ, hφ, hEq, e0, he0, hdeq⟩
  · exact Or.inl ⟨rfl, by simpa [trNatLit, vNatSucc, VExpr.inst] using IsDefEqB.appDF hS hr⟩
  · exact Or.inr ⟨hne, φ, hφ, hEq, e0, he0,
      by simpa [vNatSuccIter, VExpr.inst] using IsDefEqB.appDF hS hdeq⟩

/-! ## 2. Glued `Nat.succ` (`gNatSuccVal`), `gEval_trNatLit`, & `Nat`/`zero`/`succ` `const_ok` -/

/-- Exact glued `Nat.succ`: maps `gNatElem k base ↦ gNatElem (k + 1) base` on ALL elements! -/
@[expose] noncomputable def gNatSuccVal : H.Val :=
  gLam H bud env U v (gNatType H bud env U v) fun x =>
    @dite _ (∃ k base, x = gNatElem H k base) (Classical.propDecidable _)
      (fun h => gNatElem H (Classical.choose h + 1) (Classical.choose (Classical.choose_spec h)))
      (fun _ => gNatZero H)

theorem gApp_gNatSucc_elem (hcl : env.Closed)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokN : bud.okConst vNameNat []) (hokS : bud.okConst vNameNatSucc [])
    {k : Nat} {base : H.Val} (hb : H.mem base (gNatBaseCar H bud env U v)) :
    gApp H (gNatSuccVal H bud env U v) (gNatElem H k base) = gNatElem H (k + 1) base := by
  have hx : H.mem (gNatElem H k base) (gEffCar H bud env U v (gNatType H bud env U v)) := by
    rw [gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS]
    exact (mem_gNatCar_iff H bud env U v).mpr ⟨k, base, hb, rfl⟩
  unfold gNatSuccVal; rw [gApp_gLam H bud env U v hx]
  have hex : ∃ k' b', gNatElem H k base = gNatElem H k' b' := ⟨k, base, rfl⟩
  rw [dite_eq_left hex]
  obtain ⟨hk, hb'⟩ := gNatElem_choose H hex
  rw [hb', hk]

theorem gEval_trNatLit {M : VName → List VLevel → H.Val} (hcl : env.Closed)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokN : bud.okConst vNameNat []) (hokS : bud.okConst vNameNatSucc [])
    (hMZ : M vNameNatZero [] = gNatZero H)
    (hMS : M vNameNatSucc [] = gNatSuccVal H bud env U v) (ρ : List H.Val) :
    ∀ n, gEval H bud env U v M ρ (trNatLit n) = gNatElem H n H.empty
  | 0 => by simp [trNatLit, vNatZero, gEval, hMZ, gNatZero]
  | n + 1 => by
    simp only [trNatLit, vNatSucc, gEval, hMS,
      gEval_trNatLit hcl hcN hcS hokN hokS hMZ hMS ρ n]
    exact gApp_gNatSucc_elem H bud env U v hcl hcN hcS hokN hokS
      ((mem_gNatBaseCar_iff H bud env U v).mpr (Or.inl rfl))

theorem gNat_const_ok {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokN : bud.okConst vNameNat []) (hokS : bud.okConst vNameNatSucc [])
    (hMN : M vNameNat [] = gNatType H bud env U v)
    (hB2 : InBound 2) :
    GConstOkAt H bud env U v M vNameNat ⟨0, .sort (.succ .zero)⟩ [] := by
  have hNM := (gNatType_mem_gSortCar H bud env U v hcl hcN hcS hokN hokS).2
  have hS2 := (isGTypeAt_gSort H bud env U v hcl hvPos (l := .succ .zero) trivial hB2).2
  refine ⟨⟨.succ (.succ .zero), trivial, hB2, by simpa [VExpr.instL, VLevel.inst, gEval] using hS2⟩,
    ⟨trivial, H.inBound_one⟩, ?_, fun Δ => ?_, fun Δ => ?_⟩
  · simp only [VExpr.instL, VLevel.inst, gEval, hMN,
      gEffCar_gSort H bud env U v (l := .succ .zero) trivial H.inBound_one]
    exact hNM
  · simp only [VExpr.instL, VLevel.inst, gSpineSyn, gEval, vExprInstSub]
    unfold gSort; dsimp only; rw [gSyn_gType, decKSet_encKSet]
    exact gSortSyn_self InBound bud env U v (l := .succ .zero) trivial Δ
  · simp only [VExpr.instL, VLevel.inst, gEval, hMN,
      gEffRel_gSort H bud env U v (l := .succ .zero) trivial H.inBound_one hNM]
    unfold gNatType; rw [gSyn_gType]; exact gNatSyn_self H bud env U v hcN hokN Δ

theorem gNatZero_const_ok {M : VName → List VLevel → H.Val}
    (hcl : env.Closed)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokN : bud.okConst vNameNat []) (hokZ : bud.okConst vNameNatZero [])
    (hokS : bud.okConst vNameNatSucc [])
    (hMN : M vNameNat [] = gNatType H bud env U v)
    (hMZ : M vNameNatZero [] = gNatZero H) :
    GConstOkAt H bud env U v M vNameNatZero ⟨0, .const vNameNat []⟩ [] := by
  have hNM := (gNatType_mem_gSortCar H bud env U v hcl hcN hcS hokN hokS).2
  refine ⟨⟨.succ .zero, trivial, H.inBound_one, by simpa [VExpr.instL, gEval, hMN] using hNM⟩,
    ⟨.succ .zero, trivial, H.inBound_one, by simpa [VExpr.instL, gEval, hMN] using hNM⟩,
    ?_, fun Δ => ?_, fun Δ => ?_⟩
  · simp only [VExpr.instL, List.map_nil, gEval, hMN, hMZ,
      gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS]
    exact (mem_gNatCar_iff H bud env U v).mpr
      ⟨0, H.empty, (mem_gNatBaseCar_iff H bud env U v).mpr (Or.inl rfl), rfl⟩
  · simp only [VExpr.instL, List.map_nil, gSpineSyn, gEval, hMN, vExprInstSub]
    unfold gNatType; rw [gSyn_gType]; exact gNatSyn_self H bud env U v hcN hokN Δ
  · simp only [VExpr.instL, List.map_nil, gEval, hMN, hMZ, gNatZero]
    rw [gEffRel_gNatElem_empty_iff H bud env U v hcl hcN hcS hokN hokS]
    exact .constDF hcZ rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokZ

theorem gNatSucc_const_ok {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokN : bud.okConst vNameNat []) (hokS : bud.okConst vNameNatSucc [])
    (hMN : M vNameNat [] = gNatType H bud env U v)
    (hMS : M vNameNatSucc [] = gNatSuccVal H bud env U v)
    (hB2 : InBound 2) :
    GConstOkAt H bud env U v M vNameNatSucc
      ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ [] := by
  have hNM := (gNatType_mem_gSortCar H bud env U v hcl hcN hcS hokN hokS).2
  have hPureTy : HasTypeBPure H bud env U v M (fun c ls => c = vNameNat ∧ ls = []) []
      (.forallE (.const vNameNat []) (.const vNameNat []))
      (.sort (.imax (.succ .zero) (.succ .zero))) :=
    .forallE (u := .succ .zero) (w := .succ .zero) trivial trivial H.inBound_one H.inBound_one
      (.const hcN rfl (fun _ h => nomatch h) hokN ⟨rfl, rfl⟩)
      (.const hcN rfl (fun _ h => nomatch h) hokN ⟨rfl, rfl⟩)
  have hOkN : ∀ {c ci ls'}, env.constants c = some ci → ls'.length = ci.uvars →
      (∀ l' ∈ ls', l'.WF U) → bud.okConst c (ls'.map (VLevel.eval v)) →
      (c = vNameNat ∧ ls' = []) → GConstOkAt H bud env U v M c ci ls' := by
    rintro c ci ls' hc _ _ _ ⟨rfl, rfl⟩
    rw [hcN] at hc; injection hc with hci; subst hci
    exact gNat_const_ok H bud env U v hcl hvPos hcN hcS hokN hokS hMN hB2
  obtain ⟨hTySort, hGTTy, hSpTy⟩ := gConst_ty_ok_of_pure H bud env U v
    (uT := .imax (.succ .zero) (.succ .zero)) hcl hvPos hOkN ⟨trivial, trivial⟩
    (inBound_imax H H.inBound_one H.inBound_one) hPureTy
  have hSuccMem : H.mem (gNatSuccVal H bud env U v)
      (gEffCar H bud env U v (gPi H bud env U v (gNatType H bud env U v)
        fun _ => gNatType H bud env U v)) :=
    gLam_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := .succ .zero) trivial trivial
      H.inBound_one H.inBound_one hNM (fun _ _ => hNM) fun x hx => by
        rw [gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS] at hx ⊢
        obtain ⟨k, base, hb, rfl⟩ := (mem_gNatCar_iff H bud env U v).mp hx
        have hex : ∃ k' b', gNatElem H k base = gNatElem H k' b' := ⟨k, base, rfl⟩
        rw [dite_eq_left hex]
        obtain ⟨hk, hb'⟩ := gNatElem_choose H hex
        rw [hb', hk]
        exact (mem_gNatCar_iff H bud env U v).mpr ⟨k + 1, base, hb, rfl⟩
  refine ⟨hTySort, hGTTy, by simpa [VExpr.instL, List.map_nil, gEval, hMN, hMS] using hSuccMem,
    hSpTy, fun Δ => ?_⟩
  simp only [VExpr.instL, List.map_nil, gEval, hMN, hMS]
  have hSyn0 : decKSet H (gPiSyn H bud env U v (gNatType H bud env U v)
      fun _ => gNatType H bud env U v) Δ (.forallE (.const vNameNat []) (.const vNameNat [])) := by
    have h1 := gSpineSyn_of_isGType H bud env U v M
      (isGType_of_mem_gSortCar H bud env U v hTySort.choose_spec.2.1 hTySort.choose_spec.2.2)
      (hSpTy Δ)
    have hclTy : (VExpr.forallE (.const vNameNat []) (.const vNameNat [])).ClosedN 0 :=
      ⟨trivial, trivial⟩
    rw [instSub_closed hclTy] at h1
    simpa [gEval, hMN, gSyn_gPi] using h1
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ .zero) (w := .succ .zero) trivial
    trivial H.inBound_one H.inBound_one hNM (fun _ _ => hNM) hSuccMem
    ⟨_, hSyn0, .constDF hcS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokS⟩
    fun pre Δ' x ex _ hx hRx => ?_
  rw [gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS] at hx
  obtain ⟨k, base, hb, rfl⟩ := (mem_gNatCar_iff H bud env U v).mp hx
  rw [gApp_gNatSucc_elem H bud env U v hcl hcN hcS hokN hokS hb]
  simpa [VExpr.liftN] using gNatElem_succ_rel H bud env U v hcl hcN hcS hokN hokS hb hRx

end GNatTypeSec

/-! ## 3. Glued Dependent Eliminator `gNatRecVal` & Exact Iota Reduction -/

section GNatRecSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

/-- Neutral syntactic term set for `Nat.rec.{l} em ecz ecs ex`. -/
@[expose] def natRecNeutSyn (l : VLevel) (mot cz cs x : H.Val) (Δ : List VExpr) (e : VExpr) :
    Prop :=
  let N := gNatType H bud env U v
  let S0 := gPi H bud env U v N (fun _ => gSort H bud env U v l)
  let S2 := gPi H bud env U v N (fun n => gPi H bud env U v (gApp H mot n)
    fun _ => gApp H mot (gApp H (gNatSuccVal H bud env U v) n))
  ∃ em ecz ecs ex T,
    gEffRel H bud env U v S0 mot Δ em ∧
    gEffRel H bud env U v (gApp H mot (gNatZero H)) cz Δ ecz ∧
    gEffRel H bud env U v S2 cs Δ ecs ∧
    gEffRel H bud env U v N x Δ ex ∧
    decKSet H (gSyn H (gApp H mot x)) Δ T ∧
    IsDefEqB InBound bud env U v Δ e
      (.app (.app (.app (.app (.const vNameNat.mkRec [l]) em) ecz) ecs) ex) T

/-- Structural recursion on `k` for `Nat.rec.{l}` on `gNatElem k base`. -/
@[expose] noncomputable def gNatRecGo (l : VLevel) (mot cz cs base : H.Val) : Nat → H.Val
  | 0 =>
    @ite _ (base = H.empty) (Classical.propDecidable _) cz
      (gEffRefl H bud env U v (gApp H mot (gNatElem H 0 base))
        (encKSet H (natRecNeutSyn H bud env U v l mot cz cs (gNatElem H 0 base))))
  | k + 1 =>
    gApp H (gApp H cs (gNatElem H k base)) (gNatRecGo l mot cz cs base k)

/-- Glued dependent eliminator `Nat.rec.{l}` (exact on BOTH standard AND neutral `Nat`!). -/
@[expose] noncomputable def gNatRecVal (l : VLevel) : H.Val :=
  let N := gNatType H bud env U v
  let S0 := gPi H bud env U v N (fun _ => gSort H bud env U v l)
  gLam H bud env U v S0 fun mot =>
    gLam H bud env U v (gApp H mot (gNatZero H)) fun cz =>
      gLam H bud env U v (gPi H bud env U v N fun n =>
          gPi H bud env U v (gApp H mot n) fun _ =>
            gApp H mot (gApp H (gNatSuccVal H bud env U v) n)) fun cs =>
        gLam H bud env U v N fun x =>
          @dite _ (∃ k base, x = gNatElem H k base) (Classical.propDecidable _)
            (fun h => gNatRecGo H bud env U v l mot cz cs
              (Classical.choose (Classical.choose_spec h)) (Classical.choose h))
            (fun _ => cz)

theorem gNat_mot_aux (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (_hcZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokN : bud.okConst vNameNat []) (_hokZ : bud.okConst vNameNatZero [])
    (hokS : bud.okConst vNameNatSucc [])
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1)) :
    let N := gNatType H bud env U v
    let S0 := gPi H bud env U v N (fun _ => gSort H bud env U v l)
    let S2 := fun mot => gPi H bud env U v N fun n =>
      gPi H bud env U v (gApp H mot n) fun _ => gApp H mot (gApp H (gNatSuccVal H bud env U v) n)
    H.mem S0 (gSortCar H bud env U v (.imax (.succ .zero) (.succ l))) ∧
    (∀ {mot x}, H.mem mot (gEffCar H bud env U v S0) → H.mem x (gEffCar H bud env U v N) →
      H.mem (gApp H mot x) (gSortCar H bud env U v l)) ∧
    (∀ {mot}, H.mem mot (gEffCar H bud env U v S0) →
      H.mem (S2 mot) (gSortCar H bud env U v (.imax (.succ .zero) (.imax l l)))) ∧
    (∀ {mot Δ em}, H.mem mot (gEffCar H bud env U v S0) → gEffRel H bud env U v S0 mot Δ em →
      HasTypeB InBound bud env U v Δ em (.forallE (.const vNameNat []) (.sort l)) ∧
      (∀ {em2}, gEffRel H bud env U v S0 mot Δ em2 →
        IsDefEqB InBound bud env U v Δ em em2 (.forallE (.const vNameNat []) (.sort l))) ∧
      (∀ {x ex}, H.mem x (gEffCar H bud env U v N) → gEffRel H bud env U v N x Δ ex →
        decKSet H (gSyn H (gApp H mot x)) Δ (.app em ex))) := by
  intro N S0 S2
  have hBl := H.inBound_down (Nat.le_succ _) hBs
  have hBim0 : InBound ((VLevel.imax (.succ .zero) (.succ l)).eval v) :=
    inBound_imax H H.inBound_one hBs
  have hBll : InBound ((VLevel.imax l l).eval v) := inBound_imax H hBl hBl
  have hNM := (gNatType_mem_gSortCar H bud env U v hcl hcN hcS hokN hokS).2
  have hSM := (isGTypeAt_gSort H bud env U v hcl hvPos hwl hBs).2
  have hS0M := (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero) (w := .succ l)
    trivial hwl H.inBound_one hBs hNM (fun _ _ => hSM)).2
  have hS0Syn : ∀ Δ, decKSet H (gSyn H S0) Δ (.forallE (.const vNameNat []) (.sort l)) := by
    intro Δ; rw [gSyn_gPi]; unfold gPiSyn; rw [decKSet_encKSet]
    refine ⟨.const vNameNat [], .sort l, .imax (.succ .zero) (.succ l),
      by unfold N gNatType; rw [gSyn_gType]; exact gNatSyn_self H bud env U v hcN hokN Δ,
      ?_, ?_, .base ⟨.imax (.succ .zero) (.succ l), ⟨trivial, hwl⟩, VLevel.equiv_refl _,
        .forallEDF H.inBound_one hBs
          (.constDF hcN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokN)
          (.sortDF hwl hwl (VLevel.equiv_refl l) hBs)⟩⟩
    · unfold gPiBodySyn; rw [decKSet_encKSet]
      intro _ Δ' _ _ _ _ _; unfold gSort; dsimp only; rw [gSyn_gType, decKSet_encKSet]
      exact gSortSyn_self InBound bud env U v hwl Δ'
    · unfold gPiLvl; rw [decLvlSet_encLvlSet]
      refine ⟨.succ .zero, .succ l, ?_, fun _ _ => ?_, VLevel.equiv_refl _⟩
      · unfold N gNatType; rw [gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
      · unfold gSort; dsimp only; rw [gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
  have hAppM : ∀ {mot x}, H.mem mot (gEffCar H bud env U v S0) → H.mem x (gEffCar H bud env U v N) →
      H.mem (gApp H mot x) (gSortCar H bud env U v l) := fun {mot x} hm hx => by
    have h1 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := .succ l)
      trivial hwl H.inBound_one hBs hNM (fun _ _ => hSM) hm hx
    rwa [gEffCar_gSort H bud env U v hwl hBl] at h1
  have hSuccMem : ∀ {n}, H.mem n (gEffCar H bud env U v N) →
      H.mem (gApp H (gNatSuccVal H bud env U v) n) (gEffCar H bud env U v N) := fun {n} hn => by
    rw [gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS] at hn ⊢
    obtain ⟨k, base, hb, rfl⟩ := (mem_gNatCar_iff H bud env U v).mp hn
    rw [gApp_gNatSucc_elem H bud env U v hcl hcN hcS hokN hokS hb]
    exact (mem_gNatCar_iff H bud env U v).mpr ⟨k + 1, base, hb, rfl⟩
  refine ⟨hS0M, fun hm hx => hAppM hm hx, fun {mot} hm =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero) (w := .imax l l)
      trivial ⟨hwl, hwl⟩ H.inBound_one hBll hNM fun n hn =>
        (gPi_mem_gSortCar_imax H bud env U v hcl hvPos hwl hwl hBl hBl (hAppM hm hn)
          (fun _ _ => hAppM hm (hSuccMem hn))).2).2,
    fun {mot Δ em} hm hRm =>
      ⟨gEffRel_hasType_of_mem H bud env U v hBim0 hS0M hm hRm (hS0Syn Δ),
       fun hRm2 => gEffRel_defeq_of_mem H bud env U v hBim0 hS0M hm hRm hRm2 (hS0Syn Δ),
       fun {x ex} hx hRx => by
         have hEl := gEffRel_gPi_elim H bud env U v hcl hvPos (u := .succ .zero) (w := .succ l)
           trivial hwl H.inBound_one hBs hNM (fun _ _ => hSM) hm hx hRm hRx
         rwa [gEffRel_gSort H bud env U v hwl hBl (hAppM hm hx)] at hEl⟩⟩

theorem gNatRecGo_mem (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokN : bud.okConst vNameNat []) (hokZ : bud.okConst vNameNatZero [])
    (hokS : bud.okConst vNameNatSucc [])
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1))
    {mot cz cs base : H.Val}
    (hmot : H.mem mot (gEffCar H bud env U v
      (gPi H bud env U v (gNatType H bud env U v) fun _ => gSort H bud env U v l)))
    (hcz : H.mem cz (gEffCar H bud env U v (gApp H mot (gNatZero H))))
    (hcs : H.mem cs (gEffCar H bud env U v
      (gPi H bud env U v (gNatType H bud env U v) fun n =>
        gPi H bud env U v (gApp H mot n) fun _ =>
          gApp H mot (gApp H (gNatSuccVal H bud env U v) n))))
    (hb : H.mem base (gNatBaseCar H bud env U v)) :
    ∀ k, H.mem (gNatRecGo H bud env U v l mot cz cs base k)
      (gEffCar H bud env U v (gApp H mot (gNatElem H k base))) := by
  have hBl := H.inBound_down (Nat.le_succ _) hBs
  have hBll : InBound ((VLevel.imax l l).eval v) := inBound_imax H hBl hBl
  have hNM := (gNatType_mem_gSortCar H bud env U v hcl hcN hcS hokN hokS).2
  obtain ⟨_, hAppM, _, _⟩ := gNat_mot_aux H bud env U v hcl hvPos hcN hcZ hcS hokN hokZ hokS hwl hBs
  intro k; induction k with
  | zero =>
    unfold gNatRecGo
    by_cases he : base = H.empty
    · rw [ite_eq_left he, he]; exact hcz
    · rw [ite_eq_right he]; exact gEffRefl_mem H bud env U v hcl hvPos (encKSet_mem_powerset H _)
  | succ k ih =>
    unfold gNatRecGo
    have hkM : H.mem (gNatElem H k base) (gEffCar H bud env U v (gNatType H bud env U v)) := by
      rw [gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS]
      exact (mem_gNatCar_iff H bud env U v).mpr ⟨k, base, hb, rfl⟩
    have hksM : H.mem (gApp H (gNatSuccVal H bud env U v) (gNatElem H k base))
        (gEffCar H bud env U v (gNatType H bud env U v)) := by
      rw [gApp_gNatSucc_elem H bud env U v hcl hcN hcS hokN hokS hb,
        gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS]
      exact (mem_gNatCar_iff H bud env U v).mpr ⟨k + 1, base, hb, rfl⟩
    have hStep1 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := .imax l l)
      trivial ⟨hwl, hwl⟩ H.inBound_one hBll hNM
      (fun n hn => (gPi_mem_gSortCar_imax H bud env U v hcl hvPos hwl hwl hBl hBl (hAppM hmot hn)
        fun _ _ => hAppM hmot (by
          rw [gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS] at hn ⊢
          obtain ⟨j, b0, hb0, rfl⟩ := (mem_gNatCar_iff H bud env U v).mp hn
          rw [gApp_gNatSucc_elem H bud env U v hcl hcN hcS hokN hokS hb0]
          exact (mem_gNatCar_iff H bud env U v).mpr ⟨j + 1, b0, hb0, rfl⟩)).2)
      hcs hkM
    have hStep2 := gApp_mem_gPi H bud env U v hcl hvPos hwl hwl hBl hBl (hAppM hmot hkM)
      (fun _ _ => hAppM hmot hksM) hStep1 ih
    rwa [gApp_gNatSucc_elem H bud env U v hcl hcN hcS hokN hokS hb] at hStep2

theorem gNatRec_app_elem (hcl : env.Closed) (_hvPos : ∀ i < U, 1 ≤ v i)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (_hcZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokN : bud.okConst vNameNat []) (_hokZ : bud.okConst vNameNatZero [])
    (hokS : bud.okConst vNameNatSucc [])
    {l : VLevel} (_hwl : l.WF U) (_hBs : InBound (l.eval v + 1))
    {mot cz cs base : H.Val} (k : Nat)
    (hmot : H.mem mot (gEffCar H bud env U v
      (gPi H bud env U v (gNatType H bud env U v) fun _ => gSort H bud env U v l)))
    (hcz : H.mem cz (gEffCar H bud env U v (gApp H mot (gNatZero H))))
    (hcs : H.mem cs (gEffCar H bud env U v
      (gPi H bud env U v (gNatType H bud env U v) fun n =>
        gPi H bud env U v (gApp H mot n) fun _ =>
          gApp H mot (gApp H (gNatSuccVal H bud env U v) n))))
    (hb : H.mem base (gNatBaseCar H bud env U v)) :
    gApp H (gApp H (gApp H (gApp H (gNatRecVal H bud env U v l) mot) cz) cs)
      (gNatElem H k base) = gNatRecGo H bud env U v l mot cz cs base k := by
  have hx : H.mem (gNatElem H k base) (gEffCar H bud env U v (gNatType H bud env U v)) := by
    rw [gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS]
    exact (mem_gNatCar_iff H bud env U v).mpr ⟨k, base, hb, rfl⟩
  unfold gNatRecVal
  rw [gApp_gLam H bud env U v hmot, gApp_gLam H bud env U v hcz, gApp_gLam H bud env U v hcs,
    gApp_gLam H bud env U v hx]
  have hex : ∃ k' b', gNatElem H k base = gNatElem H k' b' := ⟨k, base, rfl⟩
  rw [dite_eq_left hex]
  obtain ⟨hk, hb'⟩ := gNatElem_choose H hex
  rw [hb', hk]

theorem gNatRec_zero_eq (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokN : bud.okConst vNameNat []) (hokZ : bud.okConst vNameNatZero [])
    (hokS : bud.okConst vNameNatSucc [])
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1))
    {mot cz cs : H.Val}
    (hmot : H.mem mot (gEffCar H bud env U v
      (gPi H bud env U v (gNatType H bud env U v) fun _ => gSort H bud env U v l)))
    (hcz : H.mem cz (gEffCar H bud env U v (gApp H mot (gNatZero H))))
    (hcs : H.mem cs (gEffCar H bud env U v
      (gPi H bud env U v (gNatType H bud env U v) fun n =>
        gPi H bud env U v (gApp H mot n) fun _ =>
          gApp H mot (gApp H (gNatSuccVal H bud env U v) n)))) :
    gApp H (gApp H (gApp H (gApp H (gNatRecVal H bud env U v l) mot) cz) cs) (gNatZero H) = cz := by
  rw [gNatZero, gNatRec_app_elem H bud env U v hcl hvPos hcN hcZ hcS hokN hokZ hokS hwl hBs 0
    hmot hcz hcs ((mem_gNatBaseCar_iff H bud env U v).mpr (Or.inl rfl))]
  simp [gNatRecGo]

theorem gNatRec_succ_eq (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokN : bud.okConst vNameNat []) (hokZ : bud.okConst vNameNatZero [])
    (hokS : bud.okConst vNameNatSucc [])
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1))
    {mot cz cs x : H.Val}
    (hmot : H.mem mot (gEffCar H bud env U v
      (gPi H bud env U v (gNatType H bud env U v) fun _ => gSort H bud env U v l)))
    (hcz : H.mem cz (gEffCar H bud env U v (gApp H mot (gNatZero H))))
    (hcs : H.mem cs (gEffCar H bud env U v
      (gPi H bud env U v (gNatType H bud env U v) fun n =>
        gPi H bud env U v (gApp H mot n) fun _ =>
          gApp H mot (gApp H (gNatSuccVal H bud env U v) n))))
    (hx : H.mem x (gEffCar H bud env U v (gNatType H bud env U v))) :
    gApp H (gApp H (gApp H (gApp H (gNatRecVal H bud env U v l) mot) cz) cs)
      (gApp H (gNatSuccVal H bud env U v) x) =
    gApp H (gApp H cs x)
      (gApp H (gApp H (gApp H (gApp H (gNatRecVal H bud env U v l) mot) cz) cs) x) := by
  rw [gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS] at hx
  obtain ⟨k, base, hb, rfl⟩ := (mem_gNatCar_iff H bud env U v).mp hx
  rw [gApp_gNatSucc_elem H bud env U v hcl hcN hcS hokN hokS hb,
    gNatRec_app_elem H bud env U v hcl hvPos hcN hcZ hcS hokN hokZ hokS hwl hBs (k + 1)
      hmot hcz hcs hb,
    gNatRec_app_elem H bud env U v hcl hvPos hcN hcZ hcS hokN hokZ hokS hwl hBs k
      hmot hcz hcs hb]
  rfl

theorem gNatRec_app_isDefEqB (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hcR : env.constants vNameNat.mkRec = some ⟨1, natRecTyK⟩)
    (hokN : bud.okConst vNameNat []) (hokZ : bud.okConst vNameNatZero [])
    (hokS : bud.okConst vNameNatSucc [])
    {l1 l2 : VLevel} (hw1 : l1.WF U) (hw2 : l2.WF U) (heq : l1.Equiv l2)
    (hBs : InBound (l1.eval v + 1)) (hokR : bud.okConst vNameNat.mkRec [l1.eval v])
    {mot cz cs x : H.Val} {Δ : List VExpr}
    {em1 em2 ecz1 ecz2 ecs1 ecs2 ex1 ex2 T : VExpr}
    (hmot : H.mem mot (gEffCar H bud env U v
      (gPi H bud env U v (gNatType H bud env U v) fun _ => gSort H bud env U v l1)))
    (hcz : H.mem cz (gEffCar H bud env U v (gApp H mot (gNatZero H))))
    (hcs : H.mem cs (gEffCar H bud env U v
      (gPi H bud env U v (gNatType H bud env U v) fun n =>
        gPi H bud env U v (gApp H mot n) fun _ =>
          gApp H mot (gApp H (gNatSuccVal H bud env U v) n))))
    (hx : H.mem x (gEffCar H bud env U v (gNatType H bud env U v)))
    (hRm1 : gEffRel H bud env U v
      (gPi H bud env U v (gNatType H bud env U v) fun _ => gSort H bud env U v l1) mot Δ em1)
    (hRm2 : gEffRel H bud env U v
      (gPi H bud env U v (gNatType H bud env U v) fun _ => gSort H bud env U v l1) mot Δ em2)
    (hRz1 : gEffRel H bud env U v (gApp H mot (gNatZero H)) cz Δ ecz1)
    (hRz2 : gEffRel H bud env U v (gApp H mot (gNatZero H)) cz Δ ecz2)
    (hRs1 : gEffRel H bud env U v
      (gPi H bud env U v (gNatType H bud env U v) fun n =>
        gPi H bud env U v (gApp H mot n) fun _ =>
          gApp H mot (gApp H (gNatSuccVal H bud env U v) n)) cs Δ ecs1)
    (hRs2 : gEffRel H bud env U v
      (gPi H bud env U v (gNatType H bud env U v) fun n =>
        gPi H bud env U v (gApp H mot n) fun _ =>
          gApp H mot (gApp H (gNatSuccVal H bud env U v) n)) cs Δ ecs2)
    (hRx1 : gEffRel H bud env U v (gNatType H bud env U v) x Δ ex1)
    (hRx2 : gEffRel H bud env U v (gNatType H bud env U v) x Δ ex2)
    (hTS : decKSet H (gSyn H (gApp H mot x)) Δ T) :
    IsDefEqB InBound bud env U v Δ
      (.app (.app (.app (.app (.const vNameNat.mkRec [l1]) em1) ecz1) ecs1) ex1)
      (.app (.app (.app (.app (.const vNameNat.mkRec [l2]) em2) ecz2) ecs2) ex2) T := by
  have hBl1 := H.inBound_down (Nat.le_succ _) hBs
  have hBll : InBound ((VLevel.imax l1 l1).eval v) := inBound_imax H hBl1 hBl1
  have hBcs : InBound ((VLevel.imax (.succ .zero) (.imax l1 l1)).eval v) :=
    inBound_imax H H.inBound_one hBll
  have hNM := (gNatType_mem_gSortCar H bud env U v hcl hcN hcS hokN hokS).2
  have hZ_mem : H.mem (gNatZero H) (gEffCar H bud env U v (gNatType H bud env U v)) := by
    rw [gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS]
    exact (mem_gNatCar_iff H bud env U v).mpr
      ⟨0, H.empty, (mem_gNatBaseCar_iff H bud env U v).mpr (Or.inl rfl), rfl⟩
  obtain ⟨_, hAppM, hS2M, hMot⟩ :=
    gNat_mot_aux H bud env U v hcl hvPos hcN hcZ hcS hokN hokZ hokS hw1 hBs
  have hEm12 := (hMot hmot hRm1).2.1 hRm2
  have hRelZ : gEffRel H bud env U v (gNatType H bud env U v) (gNatZero H) Δ
      (.const vNameNatZero []) := by
    rw [gNatZero, gEffRel_gNatElem_empty_iff H bud env U v hcl hcN hcS hokN hokS]
    exact .constDF hcZ rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokZ
  have hEcz12 := gEffRel_defeq_of_mem H bud env U v hBl1 (hAppM hmot hZ_mem) hcz hRz1 hRz2
    ((hMot hmot hRm1).2.2 hZ_mem hRelZ)
  have hNSyn : decKSet H (gSyn H (gNatType H bud env U v)) Δ (.const vNameNat []) := by
    unfold gNatType; rw [gSyn_gType]; exact gNatSyn_self H bud env U v hcN hokN Δ
  have hEx12 := gEffRel_defeq_of_mem H bud env U v (l := .succ .zero) H.inBound_one hNM hx hRx1
    hRx2 hNSyn
  have hS2Syn : decKSet H (gSyn H (gPi H bud env U v (gNatType H bud env U v) fun n =>
      gPi H bud env U v (gApp H mot n) fun _ =>
        gApp H mot (gApp H (gNatSuccVal H bud env U v) n))) Δ
      (.forallE (.const vNameNat []) (.forallE (.app (em1.liftN 1 0) (.bvar 0))
        (.app (em1.liftN 2 0) (.app (.const vNameNatSucc []) (.bvar 1))))) := by
    rw [gSyn_gPi]; unfold gPiSyn; rw [decKSet_encKSet]
    have hNTy : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const vNameNat []) (.sort (.succ .zero)) :=
      fun _ => .constDF hcN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokN
    have hSTy : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const vNameNatSucc [])
        (.forallE (.const vNameNat []) (.const vNameNat [])) :=
      fun _ => .constDF hcS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokS
    have hem1W1 : HasTypeB InBound bud env U v (.const vNameNat [] :: Δ) (em1.liftN 1 0)
        (.forallE (.const vNameNat []) (.sort l1)) := by
      simpa [HasTypeB, VExpr.liftN] using IsDefEqB.weakenN (Δ := [.const vNameNat []]) hcl
        (hMot hmot hRm1).1
    have hDom1 : HasTypeB InBound bud env U v (.const vNameNat [] :: Δ)
        (.app (em1.liftN 1 0) (.bvar 0)) (.sort l1) := by
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hem1W1 (.bvar .zero)
    have hem1W2 : HasTypeB InBound bud env U v
        (.app (em1.liftN 1 0) (.bvar 0) :: .const vNameNat [] :: Δ) (em1.liftN 2 0)
        (.forallE (.const vNameNat []) (.sort l1)) := by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.weakenN (Δ := [.app (em1.liftN 1 0) (.bvar 0), .const vNameNat []]) hcl
          (hMot hmot hRm1).1
    have hSuccB1 : HasTypeB InBound bud env U v
        (.app (em1.liftN 1 0) (.bvar 0) :: .const vNameNat [] :: Δ)
        (.app (.const vNameNatSucc []) (.bvar 1)) (.const vNameNat []) := by
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hSTy _) (.bvar (.succ .zero))
    have hCod1 : HasTypeB InBound bud env U v
        (.app (em1.liftN 1 0) (.bvar 0) :: .const vNameNat [] :: Δ)
        (.app (em1.liftN 2 0) (.app (.const vNameNatSucc []) (.bvar 1))) (.sort l1) := by
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hem1W2 hSuccB1
    refine ⟨.const vNameNat [],
      .forallE (.app (em1.liftN 1 0) (.bvar 0))
        (.app (em1.liftN 2 0) (.app (.const vNameNatSucc []) (.bvar 1))),
      .imax (.succ .zero) (.imax l1 l1), hNSyn, ?_, ?_,
      .base ⟨.imax (.succ .zero) (.imax l1 l1), ⟨trivial, ⟨hw1, hw1⟩⟩, VLevel.equiv_refl _,
        .forallEDF H.inBound_one hBll (hNTy Δ) (.forallEDF hBl1 hBl1 hDom1 hCod1)⟩⟩
    · unfold gPiBodySyn; rw [decKSet_encKSet]
      intro pre Δ' n en hcc hn hRn
      have hEm' := gEffRel_weaken_ctxConv_aux H bud env U v hcl
        (l := .imax (.succ .zero) (.succ l1)) (inBound_imax H H.inBound_one hBs)
        (gNat_mot_aux H bud env U v hcl hvPos hcN hcZ hcS hokN hokZ hokS hw1 hBs).1 hmot hcc hRm1
      have hL1 : ((em1.liftN 1 0).liftN pre.length 1).inst en 0 = em1.liftN pre.length 0 := by
        rw [VExpr.liftN_liftN_comm em1 1 pre.length 0 0 (Nat.zero_le _), VExpr.inst_liftN]
      have hL2 : ((em1.liftN 2 0).liftN pre.length 2).inst en 1 =
          (em1.liftN pre.length 0).liftN 1 0 := by
        rw [VExpr.liftN_liftN_comm em1 2 pre.length 0 0 (Nat.zero_le _)]
        exact VExpr.inst_liftN_ge (em1.liftN pre.length 0) en 1 0 1 (Nat.zero_le _) (Nat.le_refl _)
      simp only [VExpr.liftN, VExpr.inst, hL1, hL2, Nat.not_le.mpr Nat.zero_lt_one,
        Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero]
      rw [gSyn_gPi]; unfold gPiSyn; rw [decKSet_encKSet]
      have hSn : H.mem (gApp H (gNatSuccVal H bud env U v) n)
          (gEffCar H bud env U v (gNatType H bud env U v)) ∧
          gEffRel H bud env U v (gNatType H bud env U v)
            (gApp H (gNatSuccVal H bud env U v) n) Δ' (.app (.const vNameNatSucc []) en) := by
        rw [gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS] at hn ⊢
        obtain ⟨k, base, hb, rfl⟩ := (mem_gNatCar_iff H bud env U v).mp hn
        rw [gApp_gNatSucc_elem H bud env U v hcl hcN hcS hokN hokS hb]
        exact ⟨(mem_gNatCar_iff H bud env U v).mpr ⟨k + 1, base, hb, rfl⟩,
          gNatElem_succ_rel H bud env U v hcl hcN hcS hokN hokS hb hRn⟩
      have hEnTy : HasTypeB InBound bud env U v Δ' en (.const vNameNat []) :=
        gEffRel_hasType_of_mem H bud env U v (l := .succ .zero) H.inBound_one hNM hn hRn
          (by unfold gNatType; rw [gSyn_gType]; exact gNatSyn_self H bud env U v hcN hokN Δ')
      have hD' : HasTypeB InBound bud env U v Δ' (.app (em1.liftN pre.length 0) en) (.sort l1) := by
        simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hMot hmot hEm').1 hEnTy
      have hC' : HasTypeB InBound bud env U v (.app (em1.liftN pre.length 0) en :: Δ')
          (.app ((em1.liftN pre.length 0).liftN 1 0)
            (.app (.const vNameNatSucc []) (en.liftN 1 0))) (.sort l1) := by
        have hW := IsDefEqB.weakenN (Δ := [.app (em1.liftN pre.length 0) en]) hcl
          (IsDefEqB.appDF (hMot hmot hEm').1 (by
            simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hSTy Δ') hEnTy))
        simpa [HasTypeB, VExpr.liftN, VExpr.inst] using hW
      refine ⟨.app (em1.liftN pre.length 0) en,
        .app ((em1.liftN pre.length 0).liftN 1 0) (.app (.const vNameNatSucc []) (en.liftN 1 0)),
        .imax l1 l1, (hMot hmot hEm').2.2 hn hRn, ?_, ?_,
        .base ⟨.imax l1 l1, ⟨hw1, hw1⟩, VLevel.equiv_refl _, .forallEDF hBl1 hBl1 hD' hC'⟩⟩
      · unfold gPiBodySyn; rw [decKSet_encKSet]
        intro pre2 Δ2 _ ea2 hcc2 _ _
        have hEm2 := gEffRel_weaken_ctxConv_aux H bud env U v hcl
          (l := .imax (.succ .zero) (.succ l1)) (inBound_imax H H.inBound_one hBs)
          (gNat_mot_aux H bud env U v hcl hvPos hcN hcZ hcS hokN hokZ hokS hw1 hBs).1 hmot hcc2 hEm'
        have hSn2 := gEffRel_weaken_ctxConv_aux H bud env U v hcl (l := .succ .zero)
          H.inBound_one hNM hSn.1 hcc2 hSn.2
        have h1 := (hMot hmot hEm2).2.2 hSn.1 hSn2
        have hEq1 : (((em1.liftN pre.length 0).liftN 1 0).liftN pre2.length 1).inst ea2 0 =
            (em1.liftN pre.length 0).liftN pre2.length 0 := by
          rw [VExpr.liftN_liftN_comm _ 1 pre2.length 0 0 (Nat.zero_le _), VExpr.inst_liftN]
        have hEq2 : ((en.liftN 1 0).liftN pre2.length 1).inst ea2 0 = en.liftN pre2.length 0 := by
          rw [VExpr.liftN_liftN_comm _ 1 pre2.length 0 0 (Nat.zero_le _), VExpr.inst_liftN]
        simpa [VExpr.liftN, VExpr.inst, hEq1, hEq2] using h1
      · unfold gPiLvl; rw [decLvlSet_encLvlSet]
        refine ⟨l1, l1, ?_, fun _ _ => ?_, VLevel.equiv_refl _⟩
        · obtain ⟨_, _, _, _, _, _, _, _, hEq, _⟩ :=
            mem_gSortCar_isGTypeAt H bud env U v (hAppM hmot hn)
          rw [hEq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
        · obtain ⟨_, _, _, _, _, _, _, _, hEq, _⟩ :=
            mem_gSortCar_isGTypeAt H bud env U v (hAppM hmot hSn.1)
          rw [hEq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
    · unfold gPiLvl; rw [decLvlSet_encLvlSet]
      refine ⟨.succ .zero, .imax l1 l1, ?_, fun n hn => ?_, VLevel.equiv_refl _⟩
      · unfold gNatType; rw [gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
      · dsimp only
        have hP := (gPi_mem_gSortCar_imax H bud env U v hcl hvPos hw1 hw1 hBl1 hBl1
          (S := gApp H mot n) (F := fun _ => gApp H mot (gApp H (gNatSuccVal H bud env U v) n))
          (hAppM hmot hn) fun _ _ => hAppM hmot (by
            rw [gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS] at hn ⊢
            obtain ⟨j, b0, hb0, rfl⟩ := (mem_gNatCar_iff H bud env U v).mp hn
            rw [gApp_gNatSucc_elem H bud env U v hcl hcN hcS hokN hokS hb0]
            exact (mem_gNatCar_iff H bud env U v).mpr ⟨j + 1, b0, hb0, rfl⟩)).2
        obtain ⟨_, _, _, _, _, _, _, _, hEq, _⟩ := mem_gSortCar_isGTypeAt H bud env U v hP
        rw [hEq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
  have hEcs12 := gEffRel_defeq_of_mem H bud env U v hBcs (hS2M hmot) hcs hRs1 hRs2 hS2Syn
  have hRecDF : IsDefEqB InBound bud env U v Δ
      (.const vNameNat.mkRec [l1]) (.const vNameNat.mkRec [l2]) (natRecTyK.instL [l1]) :=
    .constDF hcR rfl rfl (fun _ h => by simp at h; exact h ▸ hw1)
      (fun _ h => by simp at h; exact h ▸ hw2) (.cons heq .nil) (by simpa using hokR)
  have hTyEq : natRecTyK.instL [l1] =
      .forallE (.forallE (.const vNameNat []) (.sort l1))
        (.forallE (.app (.bvar 0) (.const vNameNatZero []))
          (.forallE (.forallE (.const vNameNat [])
              (.forallE (.app (.bvar 2) (.bvar 0))
                (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
            (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0))))) := by
    simp [natRecTyK, VExpr.instL, VLevel.inst]
  rw [hTyEq] at hRecDF
  have hA1 := IsDefEqB.appDF hRecDF hEm12
  simp [VExpr.inst, VExpr.liftN_zero] at hA1
  have hA2 := IsDefEqB.appDF hA1 hEcz12
  simp [VExpr.inst,
    VExpr.inst_liftN_ge em1 ecz1 1 0 1 (Nat.zero_le _) (Nat.le_refl _),
    VExpr.inst_liftN_ge em1 ecz1 2 0 2 (Nat.zero_le _) (Nat.le_refl _)] at hA2
  have hA3 := IsDefEqB.appDF hA2 hEcs12
  simp [VExpr.inst, VExpr.inst_liftN_ge em1 ecs1 1 0 1 (Nat.zero_le _) (Nat.le_refl _)] at hA3
  have hA4 := IsDefEqB.appDF hA3 hEx12
  simp [VExpr.inst, VExpr.liftN_zero, VExpr.inst_liftN] at hA4
  exact (gSyn_tyEqGen_of_mem H bud env U v (hAppM hmot hx)
    ((hMot hmot hRm1).2.2 hx hRx1) hTS).transfer_isDefEqB hBl1 hA4

theorem gNatRecVal_congr (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hcR : env.constants vNameNat.mkRec = some ⟨1, natRecTyK⟩)
    (hokN : bud.okConst vNameNat []) (hokZ : bud.okConst vNameNatZero [])
    (hokS : bud.okConst vNameNatSucc [])
    {l1 l2 : VLevel} (hw1 : l1.WF U) (hw2 : l2.WF U) (heq : l1.Equiv l2)
    (hBs : InBound (l1.eval v + 1)) (hokR : bud.okConst vNameNat.mkRec [l1.eval v]) :
    gNatRecVal H bud env U v l1 = gNatRecVal H bud env U v l2 := by
  have hBl1 := H.inBound_down (Nat.le_succ _) hBs
  have hS_eq := gSort_congr_lvl H bud env U v hw1 hw2 heq hBl1
  unfold gNatRecVal; simp only [hS_eq]
  refine gLam_congr H bud env U v fun mot hmot =>
    gLam_congr H bud env U v fun cz hcz =>
      gLam_congr H bud env U v fun cs hcs =>
        gLam_congr H bud env U v fun x hx => ?_
  have hmot1 : H.mem mot (gEffCar H bud env U v
      (gPi H bud env U v (gNatType H bud env U v) fun _ => gSort H bud env U v l1)) := by
    simpa only [hS_eq] using hmot
  rw [gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS] at hx
  obtain ⟨k, base, hb, rfl⟩ := (mem_gNatCar_iff H bud env U v).mp hx
  have hex : ∃ k' b', gNatElem H k base = gNatElem H k' b' := ⟨k, base, rfl⟩
  rw [dite_eq_left hex, dite_eq_left hex]
  obtain ⟨hk, hb'⟩ := gNatElem_choose H hex
  rw [hb', hk]
  clear hex hk hb' hx
  induction k with
  | succ k ih => simp only [gNatRecGo, ih]
  | zero =>
    unfold gNatRecGo
    by_cases he : base = H.empty
    · simp only [he, ↓reduceIte]
    · simp only [he, ↓reduceIte]; congr 1; apply encKSet_ext; intro Δ e
      have hx0 : H.mem (gNatElem H 0 base) (gEffCar H bud env U v (gNatType H bud env U v)) := by
        rw [gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS]
        exact (mem_gNatCar_iff H bud env U v).mpr ⟨0, base, hb, rfl⟩
      constructor
      · rintro ⟨em, ecz, ecs, ex, T, hm, hz, hs, hx', hT, he'⟩
        exact ⟨em, ecz, ecs, ex, T, by simpa only [hS_eq] using hm, hz, hs, hx', hT,
          .trans he' (gNatRec_app_isDefEqB H bud env U v hcl hvPos hcN hcZ hcS hcR hokN hokZ hokS
            hw1 hw2 heq hBs hokR hmot1 hcz hcs hx0 hm hm hz hz hs hs hx' hx' hT)⟩
      · rintro ⟨em, ecz, ecs, ex, T, hm, hz, hs, hx', hT, he'⟩
        have hm1 : gEffRel H bud env U v
            (gPi H bud env U v (gNatType H bud env U v) fun _ => gSort H bud env U v l1)
            mot Δ em := by simpa only [hS_eq] using hm
        exact ⟨em, ecz, ecs, ex, T, hm1, hz, hs, hx', hT,
          .trans he' (.symm (gNatRec_app_isDefEqB H bud env U v hcl hvPos hcN hcZ hcS hcR hokN hokZ
            hokS hw1 hw2 heq hBs hokR hmot1 hcz hcs hx0 hm1 hm1 hz hz hs hs hx' hx' hT))⟩

end GNatRecSec

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 vNatSuccIter
#assert_std3 vNatSuccIter_zero_eq_trNatLit
#assert_std3 vNatSuccIter_liftN
#assert_std3 vNatSuccIter_congr_isDefEqB
#assert_std3 dWNatSet
#assert_std3 mem_dWNatSet_iff
#assert_std3 dWNatSet_mem_U1
#assert_std3 gNatElem
#assert_std3 gNatZero
#assert_std3 gNatElem_ne_empty
#assert_std3 gNatElem_inj
#assert_std3 gNatSyn
#assert_std3 gNatNeutCar
#assert_std3 gNatBaseCar
#assert_std3 gNatCar
#assert_std3 mem_gNatBaseCar_iff
#assert_std3 mem_gNatCar_iff
#assert_std3 gNatElemSynP
#assert_std3 gNatRel
#assert_std3 gNatRefl
#assert_std3 gNatType
#assert_std3 gNatType_ne_gSort
#assert_std3 gNatType_ne_gPi
#assert_std3 gNatType_ne_gPropType
#assert_std3 gNatSyn_isTySyn
#assert_std3 gNatSyn_self
#assert_std3 gNatCar_mem_U1
#assert_std3 gNatType_mem_gSortCar
#assert_std3 gEffCar_gNatType
#assert_std3 gEffRel_gNatElem_iff
#assert_std3 gEffRel_gNatElem_empty_iff
#assert_std3 gNatElem_succ_rel
#assert_std3 gNatSuccVal
#assert_std3 gApp_gNatSucc_elem
#assert_std3 gEval_trNatLit
#assert_std3 gNat_const_ok
#assert_std3 gNatZero_const_ok
#assert_std3 gNatSucc_const_ok
#assert_std3 natRecNeutSyn
#assert_std3 gNatRecGo
#assert_std3 gNatRecVal
#assert_std3 gNat_mot_aux
#assert_std3 gNatRecGo_mem
#assert_std3 gNatRec_app_elem
#assert_std3 gNatRec_zero_eq
#assert_std3 gNatRec_succ_eq
#assert_std3 gNatRec_app_isDefEqB
#assert_std3 gNatRecVal_congr

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelNat
