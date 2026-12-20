/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvRecIndGen
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecWitnessPrelude
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Zero-Hypothesis Recursive Inductive & W-Type Witnesses
(`SingleFile/UnivGEnvRecIndWitness`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) **`0`-hypothesis** (`!ty.isForall`,
compile-time `#eval`-verified!) concrete witnesses discharging full `GEnvModel`,
`WhnfRecSpineMetaCastBWf`, Church-Rosser, normalization, strengthening, AND the general glued
W-type combinator on recursive inductives (ZERO `→ False`!):

1. **`wit_genvRecInd_natOnly_bounded8_zero_hyp`** (`envNatOnly`, `budNat7`, `lkenvNatOnly`,
   `Sort 0..8` — recursive `Nat` with `Nat.zero`, `Nat.succ`, dependent `Nat.rec.{u}`, and BOTH
   iota rules):
   - `CastBTypeTo13Wf`, `PiDomTransferCastBWf`, `BetaOneSoundCastBWf`, full
     `WhnfRecSpineMetaCastBWf` (ALL 8 fields), `ctx_strengthen.1`, `StrengthenLcUninhWf` on all
     `lkExprNoLetProj`, PLUS concrete positive `Nat.zero`, `Nat.succ Nat.zero`, `natIotaZeroDfB`,
     and `natIotaSuccDfB` derivations!
2. **`wit_genvRecInd_natBoolId_bounded8_zero_hyp`** (`envNatBoolId`, `budNatBoolId7`,
   `lkenvNatBoolId`, `Sort 0..8` — compositional chaining of recursive `Nat` onto `Bool` +
   `myId.{u}` with ZERO re-gluing):
   - Full `CastBTypeTo13Wf`, `PiDomTransferCastBWf`, `BetaOneSoundCastBWf`, full
     `WhnfRecSpineMetaCastBWf` (ALL 8 fields for BOTH `Nat` AND `Bool`!), `ctx_strengthen.1`,
     `StrengthenLcUninhWf`, PLUS concrete positive `Nat.succ Nat.zero`, `Bool.true`,
     `natIotaSuccDfB`, and `boolIotaFalseDfB` derivations!
3. **`wit_genvRecInd_wtype_combinator_zero_hyp`** (`boundedHierarchy8`, `envNatOnly`, `budNat7`,
   `Sort 1` — concrete binary-branching W-type combinator instantiation):
   - Instantiates a 2-shape binary-tree W-type (`leaf` with `0` branches, `node` with `2`
     branches) tagged with `gIndTag`, proves `gRecWType_spec` (`IsGTypeAt`, `H.mem T (gSortCar)`,
     exact `gTag`/`gEffCar`/`gEffRel`), evaluates a genuinely binary-recursive `gRecWElim` via
     `gRecWElim_ctor` + `gRecWElim_neut` on `node leaf (node leaf neut)`, AND proves glued
     dependent-eliminator soundness into `gNatType` via `gRecWElim_sound`!
4. **`wit_genvRecInd_regimeB_unbounded`** (Regime B on `envNatBoolId` over ANY
   `H : SemHierarchy (fun _ => True)` at `VBudget.top`, NO `Sort 8` ceiling!):
   - Full `CastBTypeTo13Wf`, `PiDomTransferCastBWf`, `BetaOneSoundCastBWf`,
     `WhnfRecSpineMetaCastBWf`, AND unbounded 13-rule `envNatBoolId.HasType` strengthening
     (`ctx_strengthen_env_hasType_unbounded_of_gEnvModel`) on `CtxWf13`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvRecIndWitness

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase (lkExprLC)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase (lkExprNoLetProj)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase (InBound8)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicWitness hiding envNatBoolId
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecWitnessPrelude
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormModels
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBoolId
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvRecIndCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvRecIndNatBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvRecIndNat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvRecIndGen

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivGEnvRecIndWitness leaked arch imports: {arch.toList}"

public section

/-! ## Private Budget & Name Helpers -/

private theorem vName_str1_ne_w {s1 s2 : String} (h : s1 ≠ s2) :
    VName.mkStr1 s1 ≠ VName.mkStr1 s2 := fun heq => by
  injection heq with _ h'; exact h (String.toUTF8_toList_inj h')

private theorem vName_str2_ne_fst_w {a1 b1 a2 b2 : String} (h : a1 ≠ a2) :
    VName.mkStr2 a1 b1 ≠ VName.mkStr2 a2 b2 := fun heq => by
  injection heq with h1 _; exact vName_str1_ne_w h h1

private theorem vNatDecl_auxDefEqs_none_w :
    vNatDecl.kDefEq? = none ∧ vNatDecl.structEtaDefEq? = none ∧
    vNatDecl.projRedDefEqs = [] ∧ vNatDecl.unitEqDefEq? = none :=
  ⟨rfl, by simp [VInductDecl.structEtaDefEq?, vNatDecl],
   by simp [VInductDecl.projRedDefEqs, vNatDecl],
   by simp [VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct, vNatDecl]⟩

private theorem vNatDecl_iota_eq_w : vNatDecl.iotaDefEqs = [natIotaZeroDfB, natIotaSuccDfB] := by
  obtain ⟨hK, hE, hP, hU⟩ := vNatDecl_auxDefEqs_none_w
  simpa only [VInductDecl.allDefEqs, hK, hE, hP, hU, Option.toList_none, List.append_nil] using
    vNatDecl_allDefEqs_eq

private theorem budNatBoolId7_obligations :
    InBound8 2 ∧
    budNatBoolId7.okConst vNameBool [] ∧ budNatBoolId7.okConst vNameBoolFalse [] ∧
    budNatBoolId7.okConst vNameBoolTrue [] ∧
    (∀ k, budNatBoolId7.okConst vNameBool.mkRec [k] →
      InBound8 (k + 1) ∧ budNatBoolId7.okDefEq boolIotaFalseDfB [k] ∧
      budNatBoolId7.okDefEq boolIotaTrueDfB [k]) ∧
    (∀ k, budNatBoolId7.okConst vNameMyId [k] →
      InBound8 (k + 1) ∧ budNatBoolId7.okDefEq vMyIdDf [k]) ∧
    (∀ k, budNatBoolId7.okDefEq vMyIdDf [k] →
      InBound8 (k + 1) ∧ budNatBoolId7.okConst vNameMyId [k]) ∧
    (∀ k, budNatBoolId7.okDefEq boolIotaFalseDfB [k] →
      InBound8 (k + 1) ∧ budNatBoolId7.okConst vNameBool.mkRec [k]) ∧
    (∀ k, budNatBoolId7.okDefEq boolIotaTrueDfB [k] →
      InBound8 (k + 1) ∧ budNatBoolId7.okConst vNameBool.mkRec [k]) ∧
    budNatBoolId7.okConst vNameNat [] ∧ budNatBoolId7.okConst vNameNatZero [] ∧
    budNatBoolId7.okConst vNameNatSucc [] ∧
    (∀ k, budNatBoolId7.okConst vNameNat.mkRec [k] →
      InBound8 (k + 1) ∧ budNatBoolId7.okDefEq natIotaZeroDfB [k] ∧
      budNatBoolId7.okDefEq natIotaSuccDfB [k]) ∧
    (∀ k, budNatBoolId7.okDefEq natIotaZeroDfB [k] →
      InBound8 (k + 1) ∧ budNatBoolId7.okConst vNameNat.mkRec [k] ∧
      budNatBoolId7.okDefEq natIotaSuccDfB [k]) ∧
    (∀ k, budNatBoolId7.okDefEq natIotaSuccDfB [k] →
      InBound8 (k + 1) ∧ budNatBoolId7.okConst vNameNat.mkRec [k] ∧
      budNatBoolId7.okDefEq natIotaZeroDfB [k]) := by
  have hIotaN := vNatDecl_iota_eq_w
  have hIotaB : vBoolDecl.iotaDefEqs = [boolIotaFalseDfB, boolIotaTrueDfB] := rfl
  have hneBN : vNameBool ≠ vNameNat := vName_str1_ne_w (by decide)
  have hneB_NZ : vNameBool ≠ vNameNatZero := VName.mkStr1_ne_mkStr2 "Bool" "Nat" "zero"
  have hneB_NS : vNameBool ≠ vNameNatSucc := VName.mkStr1_ne_mkStr2 "Bool" "Nat" "succ"
  have hneB_NR : vNameBool ≠ vNameNat.mkRec := VName.mkStr1_ne_mkStr2 "Bool" "Nat" "rec"
  have hneId_N : vNameMyId ≠ vNameNat := vName_str1_ne_w (by decide)
  have hneId_NZ : vNameMyId ≠ vNameNatZero := VName.mkStr1_ne_mkStr2 "myId" "Nat" "zero"
  have hneId_NS : vNameMyId ≠ vNameNatSucc := VName.mkStr1_ne_mkStr2 "myId" "Nat" "succ"
  have hneId_NR : vNameMyId ≠ vNameNat.mkRec := VName.mkStr1_ne_mkStr2 "myId" "Nat" "rec"
  have hneBF_N : vNameBoolFalse ≠ vNameNat := (VName.mkStr1_ne_mkStr2 "Nat" "Bool" "false").symm
  have hneBT_N : vNameBoolTrue ≠ vNameNat := (VName.mkStr1_ne_mkStr2 "Nat" "Bool" "true").symm
  have hneBR_N : vNameBool.mkRec ≠ vNameNat := (VName.mkStr1_ne_mkStr2 "Nat" "Bool" "rec").symm
  have hneBF_NZ : vNameBoolFalse ≠ vNameNatZero := vName_str2_ne_fst_w (by decide)
  have hneBF_NS : vNameBoolFalse ≠ vNameNatSucc := vName_str2_ne_fst_w (by decide)
  have hneBF_NR : vNameBoolFalse ≠ vNameNat.mkRec := vName_str2_ne_fst_w (by decide)
  have hneBT_NZ : vNameBoolTrue ≠ vNameNatZero := vName_str2_ne_fst_w (by decide)
  have hneBT_NS : vNameBoolTrue ≠ vNameNatSucc := vName_str2_ne_fst_w (by decide)
  have hneBT_NR : vNameBoolTrue ≠ vNameNat.mkRec := vName_str2_ne_fst_w (by decide)
  have hneBR_NZ : vNameBool.mkRec ≠ vNameNatZero := vName_str2_ne_fst_w (by decide)
  have hneBR_NS : vNameBool.mkRec ≠ vNameNatSucc := vName_str2_ne_fst_w (by decide)
  have hneBR_NR : vNameBool.mkRec ≠ vNameNat.mkRec := vName_str2_ne_fst_w (by decide)
  have hneBR_B : vNameBool.mkRec ≠ vNameBool := (VName.mkStr1_ne_mkStr2 "Bool" "Bool" "rec").symm
  have hneBR_BF : vNameBool.mkRec ≠ vNameBoolFalse := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
  have hneBR_BT : vNameBool.mkRec ≠ vNameBoolTrue := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
  have hneBR_Id : vNameBool.mkRec ≠ vNameMyId := (VName.mkStr1_ne_mkStr2 "myId" "Bool" "rec").symm
  have hneId_B : vNameMyId ≠ vNameBool := vName_str1_ne_w (by decide)
  have hneId_BF : vNameMyId ≠ vNameBoolFalse := VName.mkStr1_ne_mkStr2 "myId" "Bool" "false"
  have hneId_BT : vNameMyId ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "myId" "Bool" "true"
  have hneNR_N : vNameNat.mkRec ≠ vNameNat := (VName.mkStr1_ne_mkStr2 "Nat" "Nat" "rec").symm
  have hneNR_NZ : vNameNat.mkRec ≠ vNameNatZero := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
  have hneNR_NS : vNameNat.mkRec ≠ vNameNatSucc := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
  have hneId_NZdf : vMyIdDf ≠ natIotaZeroDfB := fun h => by
    have := congrArg VDefEq.lhs h; cases this
  have hneId_NSdf : vMyIdDf ≠ natIotaSuccDfB := fun h => by
    have := congrArg VDefEq.lhs h; cases this
  have hneBF_NZdf : boolIotaFalseDfB ≠ natIotaZeroDfB := fun h => by
    have h1 := congrArg VDefEq.lhs h
    injection h1 with h2 _; injection h2 with h3 _; injection h3 with h4 _; exact hneBN h4
  have hneBF_NSdf : boolIotaFalseDfB ≠ natIotaSuccDfB := fun h => by
    have h1 := congrArg VDefEq.lhs h
    injection h1 with h2 _; injection h2 with h3 _; injection h3 with h4 _; exact hneBN h4
  have hneBT_NZdf : boolIotaTrueDfB ≠ natIotaZeroDfB := fun h => by
    have h1 := congrArg VDefEq.lhs h
    injection h1 with h2 _; injection h2 with h3 _; injection h3 with h4 _; exact hneBN h4
  have hneBT_NSdf : boolIotaTrueDfB ≠ natIotaSuccDfB := fun h => by
    have h1 := congrArg VDefEq.lhs h
    injection h1 with h2 _; injection h2 with h3 _; injection h3 with h4 _; exact hneBN h4
  have hneBF_Iddf : boolIotaFalseDfB ≠ vMyIdDf := fun h => by
    have := congrArg VDefEq.lhs h; cases this
  have hneBT_Iddf : boolIotaTrueDfB ≠ vMyIdDf := fun h => by
    have := congrArg VDefEq.lhs h; cases this
  have hBR_iff : ∀ k, budNatBoolId7.okConst vNameBool.mkRec [k] ↔ k ≤ 6 := fun k => by
    simp [budNatBoolId7, addInductBudget, VInductDecl.indNames, vNatDecl, budBoolId,
      hneBR_N, hneBR_NZ, hneBR_NS, hneBR_NR, hneBR_B, hneBR_BF, hneBR_BT, hneBR_Id]
  have hId_iff : ∀ k, budNatBoolId7.okConst vNameMyId [k] ↔ k ≤ 6 := fun k => by
    simp [budNatBoolId7, addInductBudget, VInductDecl.indNames, vNatDecl, budBoolId,
      hneId_N, hneId_NZ, hneId_NS, hneId_NR, hneId_B, hneId_BF, hneId_BT, hneBR_Id.symm]
  have hIdD_iff : ∀ k, budNatBoolId7.okDefEq vMyIdDf [k] ↔ k ≤ 6 := fun k => by
    rw [budNatBoolId7, addInductBudget]; dsimp only; rw [hIotaN]
    simp [budBoolId, hIotaB, vNatDecl_auxDefEqs_none_w, hneId_NZdf, hneId_NSdf,
      hneBF_Iddf.symm, hneBT_Iddf.symm]
  have hBF_iff : ∀ k, budNatBoolId7.okDefEq boolIotaFalseDfB [k] ↔ k ≤ 6 := fun k => by
    rw [budNatBoolId7, addInductBudget]; dsimp only; rw [hIotaN]
    simp [budBoolId, hIotaB, vNatDecl_auxDefEqs_none_w, hneBF_NZdf, hneBF_NSdf, hneBF_Iddf]
  have hBT_iff : ∀ k, budNatBoolId7.okDefEq boolIotaTrueDfB [k] ↔ k ≤ 6 := fun k => by
    rw [budNatBoolId7, addInductBudget]; dsimp only; rw [hIotaN]
    simp [budBoolId, hIotaB, vNatDecl_auxDefEqs_none_w, hneBT_NZdf, hneBT_NSdf, hneBT_Iddf]
  have hNR_iff : ∀ k, budNatBoolId7.okConst vNameNat.mkRec [k] ↔ k ≤ 7 := fun k => by
    simp [budNatBoolId7, addInductBudget, VInductDecl.indNames, elimUnivOfRec, vNatDecl,
      hneNR_N, hneNR_NZ, hneNR_NS]
  have hNZ_iff : ∀ k, budNatBoolId7.okDefEq natIotaZeroDfB [k] ↔ k ≤ 7 := fun k => by
    rw [budNatBoolId7, addInductBudget]; dsimp only; rw [hIotaN]; simp [elimUnivOfRec, vNatDecl]
  have hNS_iff : ∀ k, budNatBoolId7.okDefEq natIotaSuccDfB [k] ↔ k ≤ 7 := fun k => by
    rw [budNatBoolId7, addInductBudget]; dsimp only; rw [hIotaN]; simp [elimUnivOfRec, vNatDecl]
  refine ⟨by simp [InBound8],
    by simp [budNatBoolId7, addInductBudget, VInductDecl.indNames, vNatDecl, budBoolId,
      hneBN, hneB_NZ, hneB_NS, hneB_NR],
    by simp [budNatBoolId7, addInductBudget, VInductDecl.indNames, vNatDecl, budBoolId,
      hneBF_N, hneBF_NZ, hneBF_NS, hneBF_NR],
    by simp [budNatBoolId7, addInductBudget, VInductDecl.indNames, vNatDecl, budBoolId,
      hneBT_N, hneBT_NZ, hneBT_NS, hneBT_NR],
    fun k h => let hk := (hBR_iff k).mp h; ⟨by simp [InBound8]; omega, (hBF_iff k).mpr hk,
      (hBT_iff k).mpr hk⟩,
    fun k h => let hk := (hId_iff k).mp h; ⟨by simp [InBound8]; omega, (hIdD_iff k).mpr hk⟩,
    fun k h => let hk := (hIdD_iff k).mp h; ⟨by simp [InBound8]; omega, (hId_iff k).mpr hk⟩,
    fun k h => let hk := (hBF_iff k).mp h; ⟨by simp [InBound8]; omega, (hBR_iff k).mpr hk⟩,
    fun k h => let hk := (hBT_iff k).mp h; ⟨by simp [InBound8]; omega, (hBR_iff k).mpr hk⟩,
    by simp [budNatBoolId7, addInductBudget, VInductDecl.indNames, vNatDecl],
    by simp [budNatBoolId7, addInductBudget, VInductDecl.indNames, vNatDecl],
    by simp [budNatBoolId7, addInductBudget, VInductDecl.indNames, vNatDecl],
    fun k h => let hk := (hNR_iff k).mp h; ⟨by simp [InBound8]; omega, (hNZ_iff k).mpr hk,
      (hNS_iff k).mpr hk⟩,
    fun k h => let hk := (hNZ_iff k).mp h; ⟨by simp [InBound8]; omega, (hNR_iff k).mpr hk,
      (hNS_iff k).mpr hk⟩,
    fun k h => let hk := (hNS_iff k).mp h; ⟨by simp [InBound8]; omega, (hNR_iff k).mpr hk,
      (hNZ_iff k).mpr hk⟩⟩

/-! ## 1. Witness 1 (`0` Hypotheses, `Sort 0..8`): Recursive `Nat` (`envNatOnly`, `budNat7`) -/

/-- **Zero-Hypothesis Concrete Recursive `Nat` Witness (`envNatOnly` / `budNat7`, `Sort 0..8`):**
unconditionally inhabits `CastBTypeTo13Wf`, `PiDomTransferCastBWf`, `BetaOneSoundCastBWf`, ALL 8
fields of `WhnfRecSpineMetaCastBWf`, `ctx_strengthen.1`, `StrengthenLcUninhWf`, PLUS concrete
positive `Nat.zero`, `Nat.succ Nat.zero`, `natIotaZeroDfB`, and `natIotaSuccDfB` derivations! -/
theorem wit_genvRecInd_natOnly_bounded8_zero_hyp :
    CastBTypeTo13Wf InBound8 budNat7 UnivGEnvRecIndNat.envNatOnly
      (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    PiDomTransferCastBWf InBound8 budNat7 UnivGEnvRecIndNat.envNatOnly
      (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    BetaOneSoundCastBWf InBound8 budNat7 UnivGEnvRecIndNat.envNatOnly
      (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    WhnfRecSpineMetaCastBWf InBound8 budNat7 UnivGEnvRecIndNat.envNatOnly
      (fun _ _ _ _ _ _ => False) lkenvNatOnly (fun _ => 1) ∧
    (∀ {U Γ A e0 T},
      CtxWfCastB InBound8 budNat7 UnivGEnvRecIndNat.envNatOnly (fun _ _ _ _ _ _ => False)
        U (fun _ => 1) (A :: Γ) →
      HasTypeCastB InBound8 budNat7 UnivGEnvRecIndNat.envNatOnly (fun _ _ _ _ _ _ => False)
        U (fun _ => 1) (A :: Γ) (e0.liftN 1 0) T →
      ∃ T0, HasTypeCastB InBound8 budNat7 UnivGEnvRecIndNat.envNatOnly (fun _ _ _ _ _ _ => False)
        U (fun _ => 1) Γ e0 T0) ∧
    (∀ {lps : List LkName} {Δ : VLCtx} {A : VExpr} {e : LkExpr} {e' T : VExpr},
      CtxWfCastB InBound8 budNat7 UnivGEnvRecIndNat.envNatOnly (fun _ _ _ _ _ _ => False)
        lps.length (fun _ => 1) (A :: Δ.toVCtx) →
      lkExprNoLetProj e → lkExprLC e →
      TrExprS UnivGEnvRecIndNat.envNatOnly lkenvNatOnly lps (Δ.pushLam none A) e e' →
      HasTypeCastB InBound8 budNat7 UnivGEnvRecIndNat.envNatOnly (fun _ _ _ _ _ _ => False)
        lps.length (fun _ => 1) (A :: Δ.toVCtx) e' T →
      ∃ e0' T0, TrExprS UnivGEnvRecIndNat.envNatOnly lkenvNatOnly lps Δ e e0' ∧
        HasTypeCastB InBound8 budNat7 UnivGEnvRecIndNat.envNatOnly (fun _ _ _ _ _ _ => False)
          lps.length (fun _ => 1) Δ.toVCtx e0' T0 ∧
        IsDefEqCastB InBound8 budNat7 UnivGEnvRecIndNat.envNatOnly (fun _ _ _ _ _ _ => False)
          lps.length (fun _ => 1) (A :: Δ.toVCtx) e' (e0'.liftN 1 0) T) ∧
    (HasTypeCastB InBound8 budNat7 UnivGEnvRecIndNat.envNatOnly (fun _ _ _ _ _ _ => False)
       0 (fun _ => 1) [] (.const vNameNatZero []) (.const vNameNat []) ∧
     HasTypeCastB InBound8 budNat7 UnivGEnvRecIndNat.envNatOnly (fun _ _ _ _ _ _ => False)
       0 (fun _ => 1) [] (.app (.const vNameNatSucc []) (.const vNameNatZero []))
       (.const vNameNat []) ∧
     IsDefEqCastB InBound8 budNat7 UnivGEnvRecIndNat.envNatOnly (fun _ _ _ _ _ _ => False)
       0 (fun _ => 1) [] (natIotaZeroDfB.lhs.instL [.succ .zero])
       (natIotaZeroDfB.rhs.instL [.succ .zero]) (natIotaZeroDfB.type.instL [.succ .zero]) ∧
     IsDefEqCastB InBound8 budNat7 UnivGEnvRecIndNat.envNatOnly (fun _ _ _ _ _ _ => False)
       0 (fun _ => 1) [] (natIotaSuccDfB.lhs.instL [.succ .zero])
       (natIotaSuccDfB.rhs.instL [.succ .zero]) (natIotaSuccDfB.type.instL [.succ .zero])) := by
  let hH := boundedHierarchy8
  have hcl := envNatOnly_closed
  have hMU : ∀ U, GEnvModel hH budNat7 UnivGEnvRecIndNat.envNatOnly U (fun _ => 1)
      (gNatExtendM hH budNat7 UnivGEnvRecIndNat.envNatOnly U (fun _ => 1) fun _ _ => hH.empty) :=
    fun U => (gEnvModel_and_synInvB_natOnly_budNat7 (U := U) (v := fun _ => 1)
      (fun _ _ => Nat.le_refl 1)).1
  have hSyn : DefEqsSynInvB InBound8 budNat7 UnivGEnvRecIndNat.envNatOnly :=
    (gEnvModel_and_synInvB_natOnly_budNat7 (U := 0) (v := fun _ => 1)
      (fun _ _ => Nat.le_refl 1)).2
  have hM : ∀ U, ∃ M, GEnvModel hH budNat7 UnivGEnvRecIndNat.envNatOnly U (fun _ => 1) M :=
    fun U => ⟨_, hMU U⟩
  obtain ⟨_, _, hokZ, hokS, hR, _, _⟩ := budNat7_nat_obligations
  have hneZR : vNameNatZero ≠ vNameNat.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneZS : vNameNatZero ≠ vNameNatSucc := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneSR : vNameNatSucc ≠ vNameNat.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hcZ : UnivGEnvRecIndNat.envNatOnly.constants vNameNatZero =
      some ⟨0, .const vNameNat []⟩ := by
    rw [UnivGEnvRecIndNat.envNatOnly, vNatDecl_addInduct_const_eq]; simp [hneZR, hneZS]
  have hcS : UnivGEnvRecIndNat.envNatOnly.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ := by
    rw [UnivGEnvRecIndNat.envNatOnly, vNatDecl_addInduct_const_eq]; simp [hneSR]
  have hZTy : HasTypeCastB InBound8 budNat7 UnivGEnvRecIndNat.envNatOnly (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] (.const vNameNatZero []) (.const vNameNat []) :=
    .constDF hcZ rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokZ
  have hSTy : HasTypeCastB InBound8 budNat7 UnivGEnvRecIndNat.envNatOnly (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] (.const vNameNatSucc [])
      (.forallE (.const vNameNat []) (.const vNameNat [])) :=
    .constDF hcS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokS
  have hS1Ty : HasTypeCastB InBound8 budNat7 UnivGEnvRecIndNat.envNatOnly (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] (.app (.const vNameNatSucc []) (.const vNameNatZero []))
      (.const vNameNat []) := by
    simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.appDF hSTy hZTy
  have hokR1 : budNat7.okConst vNameNat.mkRec [1] := by
    have hneRN : vNameNat.mkRec ≠ vNameNat := (VName.mkStr1_ne_mkStr2 "Nat" "Nat" "rec").symm
    have hneRZ : vNameNat.mkRec ≠ vNameNatZero := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
    have hneRS : vNameNat.mkRec ≠ vNameNatSucc := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
    simp [budNat7, addInductBudget, VInductDecl.indNames, elimUnivOfRec, vNatDecl,
      hneRN, hneRZ, hneRS]
  have hIotaZ : IsDefEqCastB InBound8 budNat7 UnivGEnvRecIndNat.envNatOnly
      (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) [] (natIotaZeroDfB.lhs.instL [.succ .zero])
      (natIotaZeroDfB.rhs.instL [.succ .zero]) (natIotaZeroDfB.type.instL [.succ .zero]) :=
    .extra ((vNatDecl_addInduct_defeqs_iff Spec.VEnv.empty _).mpr (Or.inr (Or.inl rfl))) rfl
      (fun l hl => by simp at hl; subst hl; trivial) (hR 1 hokR1).2.1
  have hIotaS : IsDefEqCastB InBound8 budNat7 UnivGEnvRecIndNat.envNatOnly
      (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) [] (natIotaSuccDfB.lhs.instL [.succ .zero])
      (natIotaSuccDfB.rhs.instL [.succ .zero]) (natIotaSuccDfB.type.instL [.succ .zero]) :=
    .extra ((vNatDecl_addInduct_defeqs_iff Spec.VEnv.empty _).mpr (Or.inr (Or.inr rfl))) rfl
      (fun l hl => by simp at hl; subst hl; trivial) (hR 1 hokR1).2.2
  refine ⟨castBTypeTo13Wf_of_gEnvModel hH hcl (fun _ => Nat.le_refl 1) hM hSyn,
    piDomTransferCastBWf_of_gEnvModel hH hcl (fun _ => Nat.le_refl 1) hM hSyn,
    betaOneSoundCastBWf_of_gEnvModel hH hcl (fun _ => Nat.le_refl 1) hM hSyn,
    whnfRecSpineMetaCastBWf_natOnly hH (fun _ => Nat.le_refl 1) hMU hSyn,
    fun {U _ _ _ _} hwf h =>
      ctx_strengthen_castB_wf_of_gEnvModel hH budNat7 UnivGEnvRecIndNat.envNatOnly U (fun _ => 1)
        hcl (fun _ _ => Nat.le_refl 1) (hMU U) hSyn hwf h,
    fun hwf hnlp hlc htr hT =>
      strengthenLcUninhWf_noLetProj_of_gEnvModel hH budNat7 UnivGEnvRecIndNat.envNatOnly
        (fun _ => 1) hcl (fun _ => Nat.le_refl 1) hM hSyn hwf hnlp hlc htr hT,
    ⟨hZTy, hS1Ty, hIotaZ, hIotaS⟩⟩

/-! ## 2. Witness 2 (`0` Hypotheses, `Sort 0..8`): Compositional `envNatBoolId` -/

/-- **Zero-Hypothesis Compositional Witness (`envNatBoolId` / `budNatBoolId7`, `Sort 0..8` —
recursive `Nat` chained onto `Bool` + `myId.{u}` with ZERO re-gluing!):**
unconditionally inhabits `CastBTypeTo13Wf`, `PiDomTransferCastBWf`, `BetaOneSoundCastBWf`, ALL 8
fields of `WhnfRecSpineMetaCastBWf`, `ctx_strengthen.1`, `StrengthenLcUninhWf`, PLUS live positive
derivations exercising `Nat.succ Nat.zero`, `Bool.true`, `natIotaSuccDfB`, AND `boolIotaFalseDfB`!
-/
theorem wit_genvRecInd_natBoolId_bounded8_zero_hyp :
    CastBTypeTo13Wf InBound8 budNatBoolId7 envNatBoolId (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    PiDomTransferCastBWf InBound8 budNatBoolId7 envNatBoolId
      (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    BetaOneSoundCastBWf InBound8 budNatBoolId7 envNatBoolId
      (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    WhnfRecSpineMetaCastBWf InBound8 budNatBoolId7 envNatBoolId
      (fun _ _ _ _ _ _ => False) lkenvNatBoolId (fun _ => 1) ∧
    (∀ {U Γ A e0 T},
      CtxWfCastB InBound8 budNatBoolId7 envNatBoolId (fun _ _ _ _ _ _ => False)
        U (fun _ => 1) (A :: Γ) →
      HasTypeCastB InBound8 budNatBoolId7 envNatBoolId (fun _ _ _ _ _ _ => False)
        U (fun _ => 1) (A :: Γ) (e0.liftN 1 0) T →
      ∃ T0, HasTypeCastB InBound8 budNatBoolId7 envNatBoolId (fun _ _ _ _ _ _ => False)
        U (fun _ => 1) Γ e0 T0) ∧
    (∀ {lps : List LkName} {Δ : VLCtx} {A : VExpr} {e : LkExpr} {e' T : VExpr},
      CtxWfCastB InBound8 budNatBoolId7 envNatBoolId (fun _ _ _ _ _ _ => False)
        lps.length (fun _ => 1) (A :: Δ.toVCtx) →
      lkExprNoLetProj e → lkExprLC e →
      TrExprS envNatBoolId lkenvNatBoolId lps (Δ.pushLam none A) e e' →
      HasTypeCastB InBound8 budNatBoolId7 envNatBoolId (fun _ _ _ _ _ _ => False)
        lps.length (fun _ => 1) (A :: Δ.toVCtx) e' T →
      ∃ e0' T0, TrExprS envNatBoolId lkenvNatBoolId lps Δ e e0' ∧
        HasTypeCastB InBound8 budNatBoolId7 envNatBoolId (fun _ _ _ _ _ _ => False)
          lps.length (fun _ => 1) Δ.toVCtx e0' T0 ∧
        IsDefEqCastB InBound8 budNatBoolId7 envNatBoolId (fun _ _ _ _ _ _ => False)
          lps.length (fun _ => 1) (A :: Δ.toVCtx) e' (e0'.liftN 1 0) T) ∧
    (HasTypeCastB InBound8 budNatBoolId7 envNatBoolId (fun _ _ _ _ _ _ => False)
       0 (fun _ => 1) [] (.app (.const vNameNatSucc []) (.const vNameNatZero []))
       (.const vNameNat []) ∧
     HasTypeCastB InBound8 budNatBoolId7 envNatBoolId (fun _ _ _ _ _ _ => False)
       0 (fun _ => 1) [] (.const vNameBoolTrue []) (.const vNameBool []) ∧
     IsDefEqCastB InBound8 budNatBoolId7 envNatBoolId (fun _ _ _ _ _ _ => False)
       0 (fun _ => 1) [] (natIotaSuccDfB.lhs.instL [.succ .zero])
       (natIotaSuccDfB.rhs.instL [.succ .zero]) (natIotaSuccDfB.type.instL [.succ .zero]) ∧
     IsDefEqCastB InBound8 budNatBoolId7 envNatBoolId (fun _ _ _ _ _ _ => False)
       0 (fun _ => 1) [] (boolIotaFalseDfB.lhs.instL [.succ .zero])
       (boolIotaFalseDfB.rhs.instL [.succ .zero]) (boolIotaFalseDfB.type.instL [.succ .zero])) := by
  let hH := boundedHierarchy8
  have hcl := envNatBoolId_closed
  obtain ⟨hB2, hokB, hokF, hokT, hBRecB, hBIdC, hBIdD, hBIotaF, hBIotaT,
    hokN, hokZ, hokS, hBRecN, hBIotaZ, hBIotaS⟩ := budNatBoolId7_obligations
  have hMU : ∀ U, GEnvModel hH budNatBoolId7 envNatBoolId U (fun _ => 1)
      (gNatExtendM hH budNatBoolId7 envNatBoolId U (fun _ => 1)
        (gBoolIdOnM hH budNatBoolId7 envNatBoolId U (fun _ => 1))) := fun U =>
    gEnvModel_natBoolId hH (fun _ _ => Nat.le_refl 1) hB2 hokB hokF hokT hBRecB hBIdC hBIdD
      (fun k h => (hBIotaF k h).1) (fun k h => (hBIotaT k h).1)
      hokN hokZ hokS hBRecN hBIotaZ hBIotaS
  have hM : ∀ U, ∃ M, GEnvModel hH budNatBoolId7 envNatBoolId U (fun _ => 1) M :=
    fun U => ⟨_, hMU U⟩
  have hSyn := defEqsSynInvB_natBoolId hH hB2 hokB hokF hokT
    (fun k h => (hBRecB k h).1) (fun k h => (hBIdC k h).1) (fun k h => (hBIdD k h).1)
    hBIotaF hBIotaT hokN hokZ hokS (fun k h => (hBRecN k h).1)
    (fun k h => ⟨(hBIotaZ k h).1, (hBIotaZ k h).2.1⟩)
    (fun k h => ⟨(hBIotaS k h).1, (hBIotaS k h).2.1⟩)
  have hneZR : vNameNatZero ≠ vNameNat.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneZS : vNameNatZero ≠ vNameNatSucc := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneSR : vNameNatSucc ≠ vNameNat.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hcZ : envNatBoolId.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ := by
    rw [envNatBoolId, vNatDecl_addInduct_const_eq]; simp [hneZR, hneZS]
  have hcS : envNatBoolId.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ := by
    rw [envNatBoolId, vNatDecl_addInduct_const_eq]; simp [hneSR]
  have hcBT : envNatBoolId.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩ := by
    have hBT_NR : vNameBoolTrue ≠ vNameNat.mkRec := vName_str2_ne_fst_w (by decide)
    have hBT_NS : vNameBoolTrue ≠ vNameNatSucc := vName_str2_ne_fst_w (by decide)
    have hBT_NZ : vNameBoolTrue ≠ vNameNatZero := vName_str2_ne_fst_w (by decide)
    have hBT_N : vNameBoolTrue ≠ vNameNat := (VName.mkStr1_ne_mkStr2 "Nat" "Bool" "true").symm
    have hBT_Id : vNameBoolTrue ≠ vNameMyId := (VName.mkStr1_ne_mkStr2 "myId" "Bool" "true").symm
    have hBT_BR : vNameBoolTrue ≠ vNameBool.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
    rw [envNatBoolId, vNatDecl_addInduct_const_eq]
    simp only [hBT_NR, hBT_NS, hBT_NZ, hBT_N, ↓reduceIte]
    change (if vNameBoolTrue = vNameMyId then some (VConstant.mk 1 vMyIdTy)
      else if vNameBoolTrue = vNameBool.mkRec then some (VConstant.mk 1 boolRecTyB)
      else if vNameBoolTrue = vNameBoolTrue then some (VConstant.mk 0 (.const vNameBool []))
      else if vNameBoolTrue = vNameBoolFalse then some (VConstant.mk 0 (.const vNameBool []))
      else if vNameBoolTrue = vNameBool then some (VConstant.mk 0 (.sort (.succ .zero)))
      else none) = _
    simp [hBT_Id, hBT_BR]
  have hS1Ty : HasTypeCastB InBound8 budNatBoolId7 envNatBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] (.app (.const vNameNatSucc []) (.const vNameNatZero []))
      (.const vNameNat []) := by
    have hZ : HasTypeCastB InBound8 budNatBoolId7 envNatBoolId (fun _ _ _ _ _ _ => False)
        0 (fun _ => 1) [] (.const vNameNatZero []) (.const vNameNat []) :=
      .constDF hcZ rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokZ
    have hS : HasTypeCastB InBound8 budNatBoolId7 envNatBoolId (fun _ _ _ _ _ _ => False)
        0 (fun _ => 1) [] (.const vNameNatSucc [])
        (.forallE (.const vNameNat []) (.const vNameNat [])) :=
      .constDF hcS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokS
    simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.appDF hS hZ
  have hBTy : HasTypeCastB InBound8 budNatBoolId7 envNatBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] (.const vNameBoolTrue []) (.const vNameBool []) :=
    .constDF hcBT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokT
  have hokNS1 : budNatBoolId7.okDefEq natIotaSuccDfB [1] := by
    rw [budNatBoolId7, addInductBudget]; dsimp only; rw [vNatDecl_iota_eq_w]
    simp [elimUnivOfRec, vNatDecl]
  have hokBF1 : budNatBoolId7.okDefEq boolIotaFalseDfB [1] := by
    have hIotaB : vBoolDecl.iotaDefEqs = [boolIotaFalseDfB, boolIotaTrueDfB] := rfl
    have hneBN : vNameBool ≠ vNameNat := vName_str1_ne_w (by decide)
    have hne1 : boolIotaFalseDfB ≠ natIotaZeroDfB := fun h => by
      have h1 := congrArg VDefEq.lhs h
      injection h1 with h2 _; injection h2 with h3 _; injection h3 with h4 _; exact hneBN h4
    have hne2 : boolIotaFalseDfB ≠ natIotaSuccDfB := fun h => by
      have h1 := congrArg VDefEq.lhs h
      injection h1 with h2 _; injection h2 with h3 _; injection h3 with h4 _; exact hneBN h4
    rw [budNatBoolId7, addInductBudget]; dsimp only; rw [vNatDecl_iota_eq_w]
    simp [budBoolId, hIotaB, vNatDecl_auxDefEqs_none_w, hne1, hne2]
  have hIotaNS : IsDefEqCastB InBound8 budNatBoolId7 envNatBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] (natIotaSuccDfB.lhs.instL [.succ .zero])
      (natIotaSuccDfB.rhs.instL [.succ .zero]) (natIotaSuccDfB.type.instL [.succ .zero]) :=
    .extra ((vNatDecl_addInduct_defeqs_iff envBoolId _).mpr (Or.inr (Or.inr rfl))) rfl
      (fun l hl => by simp at hl; subst hl; trivial) hokNS1
  have hIotaBF : IsDefEqCastB InBound8 budNatBoolId7 envNatBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] (boolIotaFalseDfB.lhs.instL [.succ .zero])
      (boolIotaFalseDfB.rhs.instL [.succ .zero]) (boolIotaFalseDfB.type.instL [.succ .zero]) := by
    have hdF : envBoolId.defeqs boolIotaFalseDfB :=
      Or.inl (Or.inr (by
        rw [show vBoolDecl.allDefEqs = [boolIotaFalseDfB, boolIotaTrueDfB] from rfl]
        exact List.mem_cons_self ..))
    exact .extra ((vNatDecl_addInduct_defeqs_iff envBoolId _).mpr (Or.inl hdF)) rfl
      (fun l hl => by simp at hl; subst hl; trivial) hokBF1
  refine ⟨castBTypeTo13Wf_of_gEnvModel hH hcl (fun _ => Nat.le_refl 1) hM hSyn,
    piDomTransferCastBWf_of_gEnvModel hH hcl (fun _ => Nat.le_refl 1) hM hSyn,
    betaOneSoundCastBWf_of_gEnvModel hH hcl (fun _ => Nat.le_refl 1) hM hSyn,
    whnfRecSpineMetaCastBWf_natBoolId hH (fun _ => Nat.le_refl 1) hMU hSyn,
    fun {U _ _ _ _} hwf h =>
      ctx_strengthen_castB_wf_of_gEnvModel hH budNatBoolId7 envNatBoolId U (fun _ => 1)
        hcl (fun _ _ => Nat.le_refl 1) (hMU U) hSyn hwf h,
    fun hwf hnlp hlc htr hT =>
      strengthenLcUninhWf_noLetProj_of_gEnvModel hH budNatBoolId7 envNatBoolId
        (fun _ => 1) hcl (fun _ => Nat.le_refl 1) hM hSyn hwf hnlp hlc htr hT,
    ⟨hS1Ty, hBTy, hIotaNS, hIotaBF⟩⟩

/-! ## 3. Witness 3 (`0` Hypotheses, `Sort 1`): General Glued W-Type Binary-Tree Combinator -/

/-- Binary-tree W-type shape set (`0 = leaf`, `1 = node`) inside `boundedHierarchy8.U 1`. -/
@[expose] noncomputable def binTreeWShape : boundedHierarchy8.Val :=
  gUnion boundedHierarchy8
    (boundedHierarchy8.singleton (boundedHierarchy8.natVal 0))
    (boundedHierarchy8.singleton (boundedHierarchy8.natVal 1))

/-- Binary-tree W-type branching family (`leaf ↦ ∅`, `node ↦ {0, 1}`). -/
@[expose] noncomputable def binTreeWBranch (s : boundedHierarchy8.Val) : boundedHierarchy8.Val :=
  @ite _ (s = boundedHierarchy8.natVal 1) (Classical.propDecidable _)
    binTreeWShape boundedHierarchy8.empty

/-- Binary-recursive tree-structure eliminator step (`leaf ↦ 1`, `node ↦ ⟨ih 0, ih 1⟩`). -/
@[expose] noncomputable def binTreeStep (s : boundedHierarchy8.Val)
    (_f ih : boundedHierarchy8.Val → boundedHierarchy8.Val) : boundedHierarchy8.Val :=
  @ite _ (s = boundedHierarchy8.natVal 0) (Classical.propDecidable _)
    (boundedHierarchy8.natVal 1)
    (boundedHierarchy8.pair (ih (boundedHierarchy8.natVal 0)) (ih (boundedHierarchy8.natVal 1)))

/-- Leftmost-leaf `gNatType`-valued eliminator step (`leaf ↦ gNatZero`, `node ↦ ih 0`). -/
@[expose] noncomputable def binTreeLeftNatStep (s : boundedHierarchy8.Val)
    (_f ih : boundedHierarchy8.Val → boundedHierarchy8.Val) : boundedHierarchy8.Val :=
  @ite _ (s = boundedHierarchy8.natVal 0) (Classical.propDecidable _)
    (gNatZero boundedHierarchy8) (ih (boundedHierarchy8.natVal 0))

/-- **Zero-Hypothesis Concrete General Glued W-Type Combinator Witness (`Sort 1`):**
instantiates a genuinely binary-branching W-type (`leaf` 0-ary, `node` 2-ary) tagged with
`gIndTag` inside `boundedHierarchy8` over `envNatOnly`/`budNat7`, proving:
1. `gRecWType_spec` (`IsGTypeAt`, `H.mem T (gSortCar)`, exact `gTag`, `gEffCar = gRecWCar`, and
   `gEffRel` equation);
2. Concrete depth-2 tree `t := node leaf (node leaf neut)` and neutral leaf `neut` inhabit
   `gRecWCar`, and `gRecWElim` reduces `t` to `⟨1, ⟨1, 0⟩⟩` via `gRecWElim_ctor` + `gRecWElim_neut`;
3. `gRecWElim_sound` proves glued soundness of `binTreeLeftNatStep` into `gNatType` (preserving
   BOTH `gEffCar` AND `gEffRel` across ALL binary trees including neutrals)! -/
theorem wit_genvRecInd_wtype_combinator_zero_hyp :
    let H := boundedHierarchy8
    let env := UnivGEnvRecIndNat.envNatOnly
    let bud := budNat7
    let v : Nat → Nat := fun _ => 1
    let tag := gIndTag H (VName.mkStr1 "BinTree") [] [] []
    let syn := gNatSyn H bud env 0 v
    let leaf := gRecWCtorNode H (H.natVal 0) binTreeWBranch (fun _ => H.empty)
    let neut := gRecWEmptyNeut H
    let mkNode := fun l r => gRecWCtorNode H (H.natVal 1) binTreeWBranch
      (fun b => @ite _ (b = H.natVal 0) (Classical.propDecidable _) l r)
    let tree := mkNode leaf (mkNode leaf neut)
    (∃ (hS : H.mem binTreeWShape (H.U 1 (Nat.le_refl 1) H.inBound_one))
       (hB : ∀ s, H.mem s binTreeWShape → H.mem (binTreeWBranch s)
         (H.U 1 (Nat.le_refl 1) H.inBound_one)),
      let T := gRecWType H bud env 0 v (l := .succ .zero) (Nat.le_refl 1) H.inBound_one
        tag syn binTreeWShape binTreeWBranch hS hB (fun _ _ _ => encKSet H fun _ _ => False)
      IsGTypeAt H bud env 0 v (.succ .zero) T ∧
      H.mem T (gSortCar H bud env 0 v (.succ .zero)) ∧
      gTag H T = tag ∧
      gEffCar H bud env 0 v T = gRecWCar H bud env 0 v (Nat.le_refl 1) H.inBound_one
        binTreeWShape binTreeWBranch hS hB syn ∧
      H.mem tree (gEffCar H bud env 0 v T) ∧
      H.mem neut (gEffCar H bud env 0 v T)) ∧
    (gRecWElim H binTreeWShape binTreeWBranch binTreeStep (fun _ => H.natVal 0) tree =
      H.pair (H.natVal 1) (H.pair (H.natVal 1) (H.natVal 0)) ∧
     gRecWElim H binTreeWShape binTreeWBranch binTreeStep (fun _ => H.natVal 0) neut =
      H.natVal 0) ∧
    (∀ x, ValidGRecW H bud env 0 v binTreeWShape binTreeWBranch syn x →
      H.mem (gRecWElim H binTreeWShape binTreeWBranch binTreeLeftNatStep
          (fun _ => gNatZero H) x)
        (gEffCar H bud env 0 v (gNatType H bud env 0 v)) ∧
      ∀ Δ, gEffRel H bud env 0 v (gNatType H bud env 0 v)
        (gRecWElim H binTreeWShape binTreeWBranch binTreeLeftNatStep
          (fun _ => gNatZero H) x)
        Δ (.const vNameNatZero [])) := by
  intro H env bud v tag syn leaf neut mkNode tree
  have hG1 := H.groth_U 1 (Nat.le_refl 1) H.inBound_one
  have hS : H.mem binTreeWShape (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    gUnion_mem_U H (hG1.singleton_mem (hG1.natVal_mem 0)) (hG1.singleton_mem (hG1.natVal_mem 1))
  have hB : ∀ s, H.mem s binTreeWShape →
      H.mem (binTreeWBranch s) (H.U 1 (Nat.le_refl 1) H.inBound_one) := fun s _ => by
    unfold binTreeWBranch; by_cases h : s = H.natVal 1
    · rw [ite_eq_left h]; exact hS
    · rw [ite_eq_right h]; exact hG1.2.1
  have h0S : H.mem (H.natVal 0) binTreeWShape :=
    (mem_gUnion_iff H).mpr (Or.inl (H.mem_singleton.mpr rfl))
  have h1S : H.mem (H.natVal 1) binTreeWShape :=
    (mem_gUnion_iff H).mpr (Or.inr (H.mem_singleton.mpr rfl))
  have h01 : H.natVal 0 ≠ H.natVal 1 := fun h => (by decide : (0 : Nat) ≠ 1) (H.natVal_inj h)
  have hB0 : binTreeWBranch (H.natVal 0) = H.empty := by
    unfold binTreeWBranch; exact ite_eq_right h01
  have hB1 : binTreeWBranch (H.natVal 1) = binTreeWShape := by
    unfold binTreeWBranch; exact ite_eq_left rfl
  have hLeafV : ValidGRecW H bud env 0 v binTreeWShape binTreeWBranch syn leaf :=
    .ctor h0S fun b hb => by rw [hB0] at hb; exact False.elim (H.not_mem_empty _ hb)
  have hNeutV : ValidGRecW H bud env 0 v binTreeWShape binTreeWBranch syn neut :=
    validGRecW_emptyNeut H bud env 0 v binTreeWShape binTreeWBranch syn
  have hMkV : ∀ l r, ValidGRecW H bud env 0 v binTreeWShape binTreeWBranch syn l →
      ValidGRecW H bud env 0 v binTreeWShape binTreeWBranch syn r →
      ValidGRecW H bud env 0 v binTreeWShape binTreeWBranch syn (mkNode l r) := fun l r hl hr =>
    .ctor h1S fun b _ => by
      by_cases hb0 : b = H.natVal 0
      · rw [ite_eq_left hb0]; exact hl
      · rw [ite_eq_right hb0]; exact hr
  have hSubV : ValidGRecW H bud env 0 v binTreeWShape binTreeWBranch syn (mkNode leaf neut) :=
    hMkV leaf neut hLeafV hNeutV
  have hTreeV : ValidGRecW H bud env 0 v binTreeWShape binTreeWBranch syn tree :=
    hMkV leaf (mkNode leaf neut) hLeafV hSubV
  have hEmptyTm : H.mem (encKSet H fun _ _ => False) (H.powerset (encBaseW H)) ∧
      IsTmSyn InBound8 bud env 0 v (decKSet H syn) (decKSet H (encKSet H fun _ _ => False)) :=
    ⟨encKSet_mem_powerset H _,
     ⟨fun _ _ h => False.elim ((decKSet_encKSet H _ _ _).mp h),
      fun _ _ _ h => False.elim ((decKSet_encKSet H _ _ _).mp h),
      fun _ _ _ _ h => False.elim ((decKSet_encKSet H _ _ _).mp h),
      fun _ _ _ h => False.elim ((decKSet_encKSet H _ _ _).mp h),
      fun _ _ _ h => False.elim ((decKSet_encKSet H _ _ _).mp h)⟩⟩
  have hSpec := gRecWType_spec H bud env 0 v (l := .succ .zero) trivial (Nat.le_refl 1)
    H.inBound_one hS hB (gIndTag_mem_U1 H (VName.mkStr1 "BinTree") [] [] [])
    (encKSet_mem_powerset H _) (gNatSyn_isTySyn H bud env 0 v envNatOnly_closed)
    (fun _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => hEmptyTm)
  have hStepCongr : ∀ s f1 f2 ih1 ih2, H.mem s binTreeWShape →
      (∀ b, H.mem b (binTreeWBranch s) → f1 b = f2 b) →
      (∀ b, H.mem b (binTreeWBranch s) → ih1 b = ih2 b) →
      binTreeStep s f1 ih1 = binTreeStep s f2 ih2 := fun s _ _ ih1 ih2 hs _ hih => by
    unfold binTreeStep
    rcases (mem_gUnion_iff H).mp hs with hs0 | hs1
    · rw [H.mem_singleton.mp hs0, ite_eq_left rfl, ite_eq_left rfl]
    · have hs1' := H.mem_singleton.mp hs1; subst hs1'
      rw [hB1] at hih; rw [ite_eq_right h01.symm, ite_eq_right h01.symm, hih _ h0S, hih _ h1S]
  have hEvalNeut : gRecWElim H binTreeWShape binTreeWBranch binTreeStep
      (fun _ => H.natVal 0) neut = H.natVal 0 :=
    gRecWElim_neut H bud env 0 v hEmptyTm.1 hEmptyTm.2
  have hEvalLeaf : gRecWElim H binTreeWShape binTreeWBranch binTreeStep
      (fun _ => H.natVal 0) leaf = H.natVal 1 := by
    rw [gRecWElim_ctor H bud env 0 v (syn := syn) hStepCongr h0S
      (fun b hb => by rw [hB0] at hb; exact False.elim (H.not_mem_empty _ hb))]
    unfold binTreeStep; exact ite_eq_left rfl
  have hEvalNode : ∀ l r, ValidGRecW H bud env 0 v binTreeWShape binTreeWBranch syn l →
      ValidGRecW H bud env 0 v binTreeWShape binTreeWBranch syn r →
      gRecWElim H binTreeWShape binTreeWBranch binTreeStep (fun _ => H.natVal 0) (mkNode l r) =
      H.pair (gRecWElim H binTreeWShape binTreeWBranch binTreeStep (fun _ => H.natVal 0) l)
        (gRecWElim H binTreeWShape binTreeWBranch binTreeStep (fun _ => H.natVal 0) r) :=
    fun l r hl hr => by
      rw [gRecWElim_ctor H bud env 0 v (syn := syn) hStepCongr h1S fun b _ => by
        by_cases hb0 : b = H.natVal 0
        · rw [ite_eq_left hb0]; exact hl
        · rw [ite_eq_right hb0]; exact hr]
      unfold binTreeStep; dsimp only
      rw [ite_eq_right h01.symm, ite_eq_left rfl, ite_eq_right h01.symm]
  have hEvalTree : gRecWElim H binTreeWShape binTreeWBranch binTreeStep
      (fun _ => H.natVal 0) tree = H.pair (H.natVal 1) (H.pair (H.natVal 1) (H.natVal 0)) := by
    rw [hEvalNode leaf (mkNode leaf neut) hLeafV hSubV, hEvalNode leaf neut hLeafV hNeutV,
      hEvalLeaf, hEvalNeut]
  obtain ⟨_, hokN, hokZ, hokS, _, _, _⟩ := budNat7_nat_obligations
  have hneZR : vNameNatZero ≠ vNameNat.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneZS : vNameNatZero ≠ vNameNatSucc := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneSR : vNameNatSucc ≠ vNameNat.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ := by
    rw [show env = UnivGEnvRecIndNat.envNatOnly from rfl, UnivGEnvRecIndNat.envNatOnly,
      vNatDecl_addInduct_const_eq]
    simp [vNat_names_ne.1, vNat_names_ne.2.1, vNat_names_ne.2.2.1]
  have hcZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ := by
    rw [show env = UnivGEnvRecIndNat.envNatOnly from rfl, UnivGEnvRecIndNat.envNatOnly,
      vNatDecl_addInduct_const_eq]; simp [hneZR, hneZS]
  have hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ := by
    rw [show env = UnivGEnvRecIndNat.envNatOnly from rfl, UnivGEnvRecIndNat.envNatOnly,
      vNatDecl_addInduct_const_eq]; simp [hneSR]
  have hZeroCar : H.mem (gNatZero H) (gEffCar H bud env 0 v (gNatType H bud env 0 v)) := by
    rw [gEffCar_gNatType H bud env 0 v envNatOnly_closed hcN hcS hokN hokS]
    exact (mem_gNatCar_iff H bud env 0 v).mpr .zero
  have hZeroRel : ∀ Δ, gEffRel H bud env 0 v (gNatType H bud env 0 v)
      (gNatZero H) Δ (.const vNameNatZero []) := fun Δ => by
    rw [gEffRel_gNatType_iff H bud env 0 v envNatOnly_closed hcN hcS hokN hokS .zero,
      gNatRelVal_zero H bud env 0 v]
    unfold gNatZeroSyn; rw [decKSet_encKSet]
    exact .constDF hcZ rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokZ
  have hLeftCongr : ∀ s f1 f2 ih1 ih2, H.mem s binTreeWShape →
      (∀ b, H.mem b (binTreeWBranch s) → f1 b = f2 b) →
      (∀ b, H.mem b (binTreeWBranch s) → ih1 b = ih2 b) →
      binTreeLeftNatStep s f1 ih1 = binTreeLeftNatStep s f2 ih2 := fun s _ _ ih1 ih2 hs _ hih => by
    unfold binTreeLeftNatStep
    rcases (mem_gUnion_iff H).mp hs with hs0 | hs1
    · rw [H.mem_singleton.mp hs0, ite_eq_left rfl, ite_eq_left rfl]
    · have hs1' := H.mem_singleton.mp hs1; subst hs1'
      rw [hB1] at hih; rw [ite_eq_right h01.symm, ite_eq_right h01.symm, hih _ h0S]
  have hSound : ∀ x, ValidGRecW H bud env 0 v binTreeWShape binTreeWBranch syn x →
      H.mem (gRecWElim H binTreeWShape binTreeWBranch binTreeLeftNatStep
          (fun _ => gNatZero H) x)
        (gEffCar H bud env 0 v (gNatType H bud env 0 v)) ∧
      ∀ Δ e, gEffRel H bud env 0 v (gNatType H bud env 0 v)
        (gRecWElim H binTreeWShape binTreeWBranch binTreeLeftNatStep
          (fun _ => gNatZero H) x)
        Δ (.const vNameNatZero []) := fun x hx =>
    gRecWElim_sound H bud env 0 v (P := fun _ => gNatType H bud env 0 v)
      (elimSyn := fun _ => .const vNameNatZero []) hLeftCongr
      (fun s _ ih hs _ hih => by
        unfold binTreeLeftNatStep
        rcases (mem_gUnion_iff H).mp hs with hs0 | hs1
        · rw [H.mem_singleton.mp hs0, ite_eq_left rfl]; exact hZeroCar
        · have hs1' := H.mem_singleton.mp hs1; subst hs1'
          rw [ite_eq_right h01.symm]; exact hih _ (by rw [hB1]; exact h0S))
      (fun _ _ _ => hZeroCar)
      (fun s _ ih hs _ hih Δ e => by
        unfold binTreeLeftNatStep
        rcases (mem_gUnion_iff H).mp hs with hs0 | hs1
        · rw [H.mem_singleton.mp hs0, ite_eq_left rfl]; exact hZeroRel Δ
        · have hs1' := H.mem_singleton.mp hs1; subst hs1'
          rw [ite_eq_right h01.symm]; exact hih _ Δ e (by rw [hB1]; exact h0S))
      (fun _ _ _ Δ _ => hZeroRel Δ) hx
  have hCarEq : gEffCar H bud env 0 v
      (gRecWType H bud env 0 v (l := .succ .zero) (Nat.le_refl 1) H.inBound_one
        tag syn binTreeWShape binTreeWBranch hS hB (fun _ _ _ => encKSet H fun _ _ => False)) =
      gRecWCar H bud env 0 v (Nat.le_refl 1) H.inBound_one
        binTreeWShape binTreeWBranch hS hB syn := hSpec.2.2.2.1
  refine ⟨⟨hS, hB, hSpec.1, hSpec.2.1, hSpec.2.2.1, hCarEq,
      by rw [hCarEq]; exact (mem_gRecWCar_iff H bud env 0 v).mpr hTreeV,
      by rw [hCarEq]; exact (mem_gRecWCar_iff H bud env 0 v).mpr hNeutV⟩,
    ⟨hEvalTree, hEvalNeut⟩,
    fun x hx => ⟨(hSound x hx).1, fun Δ => (hSound x hx).2 Δ (.const vNameNatZero [])⟩⟩

/-! ## 4. Witness 4 (Regime B Unbounded): `envNatBoolId` over ANY `SemHierarchy (fun _ => True)` -/

/-- **Regime B Unbounded Recursive-Inductive CR & Normalization Witness (`envNatBoolId` at
`VBudget.top`, NO `Sort 8` ceiling!)**: for ANY unbounded `SemHierarchy (fun _ => True)`,
unconditionally discharges `CastBTypeTo13Wf`, `PiDomTransferCastBWf`, `BetaOneSoundCastBWf`,
ALL 8 fields of `WhnfRecSpineMetaCastBWf`, AND unbounded 13-rule `envNatBoolId.HasType`
strengthening on `CtxWf13`! -/
theorem wit_genvRecInd_regimeB_unbounded (H : SemHierarchy (fun _ => True)) :
    CastBTypeTo13Wf (fun _ => True) VBudget.top envNatBoolId
      (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    PiDomTransferCastBWf (fun _ => True) VBudget.top envNatBoolId
      (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    BetaOneSoundCastBWf (fun _ => True) VBudget.top envNatBoolId
      (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    WhnfRecSpineMetaCastBWf (fun _ => True) VBudget.top envNatBoolId
      (fun _ _ _ _ _ _ => False) lkenvNatBoolId (fun _ => 1) ∧
    (∀ {U k n Γ Γ' e0 T0},
      CtxWf13 envNatBoolId U Γ → CtxWf13 envNatBoolId U Γ' → CtxLift k n Γ Γ' →
      envNatBoolId.HasType U Γ' (e0.liftN n k) (T0.liftN n k) →
      envNatBoolId.HasType U Γ e0 T0) := by
  have hcl := envNatBoolId_closed
  have hMU : ∀ U, GEnvModel H VBudget.top envNatBoolId U (fun _ => 1)
      (gNatExtendM H VBudget.top envNatBoolId U (fun _ => 1)
        (gBoolIdOnM H VBudget.top envNatBoolId U (fun _ => 1))) := fun U =>
    gEnvModel_natBoolId H (fun _ _ => Nat.le_refl 1) trivial trivial trivial trivial
      (fun _ _ => ⟨trivial, trivial, trivial⟩) (fun _ _ => ⟨trivial, trivial⟩)
      (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ => trivial) (fun _ _ => trivial)
      trivial trivial trivial (fun _ _ => ⟨trivial, trivial, trivial⟩)
      (fun _ _ => ⟨trivial, trivial, trivial⟩) (fun _ _ => ⟨trivial, trivial, trivial⟩)
  have hM : ∀ U, ∃ M, GEnvModel H VBudget.top envNatBoolId U (fun _ => 1) M :=
    fun U => ⟨_, hMU U⟩
  have hSyn := defEqsSynInvB_natBoolId H (bud := VBudget.top) trivial trivial trivial trivial
    (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ => ⟨trivial, trivial⟩)
    trivial trivial trivial (fun _ _ => trivial)
    (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ => ⟨trivial, trivial⟩)
  refine ⟨castBTypeTo13Wf_of_gEnvModel H hcl (fun _ => Nat.le_refl 1) hM hSyn,
    piDomTransferCastBWf_of_gEnvModel H hcl (fun _ => Nat.le_refl 1) hM hSyn,
    betaOneSoundCastBWf_of_gEnvModel H hcl (fun _ => Nat.le_refl 1) hM hSyn,
    whnfRecSpineMetaCastBWf_natBoolId H (fun _ => Nat.le_refl 1) hMU hSyn,
    fun {U _ _ _ _ _ _} hwf hwf' hl h =>
      ctx_strengthen_env_hasType_unbounded_of_gEnvModel H hcl (fun _ _ => Nat.le_refl 1)
        (hMU U) hSyn hwf hwf' hl h⟩

end

/-! ## Compile-Time Zero-Hypothesis (`isForall = false`) Verification Guard -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nms := [
    ``wit_genvRecInd_natOnly_bounded8_zero_hyp,
    ``wit_genvRecInd_natBoolId_bounded8_zero_hyp,
    ``wit_genvRecInd_wtype_combinator_zero_hyp
  ]
  for nm in nms do
    let some ci := env.find? nm
      | throwError "missing witness declaration {nm}"
    if ci.type.isForall then
      throwError "witness {nm} MUST have 0 hypotheses (`isForall = false`), got: {ci.type}"

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 binTreeWShape
#assert_std3 binTreeWBranch
#assert_std3 binTreeStep
#assert_std3 binTreeLeftNatStep
#assert_std3 wit_genvRecInd_natOnly_bounded8_zero_hyp
#assert_std3 wit_genvRecInd_natBoolId_bounded8_zero_hyp
#assert_std3 wit_genvRecInd_wtype_combinator_zero_hyp
#assert_std3 wit_genvRecInd_regimeB_unbounded

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvRecIndWitness
