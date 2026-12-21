/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Concrete 10-Decl Mode-V `bs_kissat` Prefix Meta-Theory
(`SingleFile/UnivKissat10ModeVStepsMeta`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`) core prefix meta-theory
across all 11 prefixes `k = 0..10` of `bs_kissat` (`envKissat9ModeV`, `ret = 0` on decls 1–9) and
`bs_kissat_cic` / Mode-V faithful (`ret = 20` on decls 1–10):

1. `TrEnvCastB7` (`trEnvCastB7_kissatPrefix`) and `EnvFreshAligned`
   (`envFreshAligned_kissatPrefix`) across all `k = 0..10`.
2. `StdNatPreludeOk` (`stdNatPreludeOk_kissatPrefix`, `k = 2..10`), `Sort 0..8` `False`
   consistency (`kissatPrefix_consistent`), and honest obstruction
   `obstruct_sfMetaIndState7_kissatPrefix_ge3` (`k ≥ 3` declares `String` without `Char`).
3. `DEnvModel boundedHierarchy8` + `DOneCtorProjSem` (`dEnvModel_kissatPrefix`) across all
   `k = 0..10` for arbitrary `ret : Nat` (zero big-nat unfolding).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsMeta

open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Bounds
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepthInd
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitnessHelpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvTrEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelNat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelNatRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelStruct
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelEqRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelWpRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelDefns
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvHead
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvSynInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissat10ModeVStepsMeta leaked arch imports: {arch.toList}"

public section

/-! ## 1. `TrEnvCastB7`, `EnvFreshAligned`, `StdNatPreludeOk`, `DEnvModel`, & `SfMetaIndState7` -/

private def exprNoProj : LkExpr → Prop
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => True
  | .app f a => exprNoProj f ∧ exprNoProj a
  | .lam _ t b _ | .forallE _ t b _ => exprNoProj t ∧ exprNoProj b
  | .letE _ _ _ _ _ => False
  | .mdata _ e => exprNoProj e
  | .proj _ _ _ => False

private theorem trExprS_retarget {env1 env2 : Spec.VEnv} {lkenv1 lkenv2 : LkEnv}
    {lps : List LkName} {Δ : VLCtx} {e : LkExpr} {v : VExpr}
    (h : TrExprS env1 lkenv1 lps Δ e v) (hnp : exprNoProj e) :
    TrExprS env2 lkenv2 lps Δ e v := by
  induction h with
  | bvar h1 => exact .bvar h1
  | fvar h1 => exact .fvar h1
  | sort h1 => exact .sort h1
  | const h1 => exact .const h1
  | app _ _ ih1 ih2 => exact .app (ih1 hnp.1) (ih2 hnp.2)
  | lam _ _ ih1 ih2 => exact .lam (ih1 hnp.1) (ih2 hnp.2)
  | forallE _ _ ih1 ih2 => exact .forallE (ih1 hnp.1) (ih2 hnp.2)
  | letE => exact False.elim hnp
  | lit => exact .lit
  | mdata _ ih => exact .mdata (ih hnp)
  | proj => exact False.elim hnp

private theorem lkEnv_find?_mem_m {lkenv : LkEnv} {nm : LkName} {ci : LkConstInfo}
    (h : lkenv.find? nm = some ci) : (nm, ci) ∈ lkenv.constants := by
  unfold LkEnv.find? at h
  generalize lkenv.constants = cs at h
  induction cs with
  | nil => simp at h
  | cons hd tl ih =>
    simp only [List.find?] at h
    cases hb : (hd.1 == nm)
    · rw [hb] at h; exact List.mem_cons_of_mem _ (ih h)
    · rw [hb] at h; simp only [Option.map_some, Option.some.injEq] at h
      have h1 : hd.1 = nm := beq_iff_eq.mp hb
      rcases hd with ⟨k, v⟩; dsimp at h1 h; subst h1; subst h; exact List.mem_cons_self

private theorem lkEnv_find?_of_mem_nodup {lkenv : LkEnv} {nm : LkName} {ci : LkConstInfo}
    (hnd : (lkenv.constants.map Prod.fst).Nodup) (hm : (nm, ci) ∈ lkenv.constants) :
    lkenv.find? nm = some ci := by
  unfold LkEnv.find?
  generalize lkenv.constants = cs at hnd hm
  induction cs with
  | nil => cases hm
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?, List.mem_cons] at hm ⊢
    rcases hm with rfl | htl
    · simp
    · have hne : hd.1 ≠ nm := fun h => hnd.1 (h ▸ List.mem_map_of_mem htl)
      rw [beq_eq_false_iff_ne.mpr hne]; exact ih hnd.2 htl

private theorem trExprS_symM {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {Δ : VLCtx}
    (n : Nat) : TrExprS env lkenv lps Δ (lkSymExprK n) (vSymExpr n) :=
  .app (.const rfl) .lit

private theorem trExprS_baM {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {Δ : VLCtx}
    (n : Nat) : TrExprS env lkenv lps Δ (lkBAExprK n) (vBAExpr n) :=
  .app (.const rfl) .lit

private theorem trExprS_evalBinValM {env : Spec.VEnv} {lkenv : LkEnv} (ret : Nat) :
    TrExprS env lkenv [] .empty (lkEvalBinDefnValK ret).value (vEvalBinVal ret) :=
  .lam (.const rfl) (.lam (.const rfl) (.lam (.const rfl) (.lam (.const rfl)
    (.lam (.app (.app (.app (.app (.const rfl) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))
      (.bvar rfl)) .lit))))

private theorem trExprS_bvSolveValM {env : Spec.VEnv} {lkenv : LkEnv} (symNat : Nat) :
    TrExprS env lkenv [] .empty (lkBvSolveDefnValK symNat).value (vBvSolveVal symNat) :=
  .lam (.const rfl) (.lam (.const rfl) (.lam (.const rfl)
    (.lam (.app (.app (.app (.app (.const rfl) (trExprS_symM symNat)) (.bvar rfl)) (.bvar rfl))
      (.bvar rfl))
      (.app (.app (.app (.app (.app (.const rfl) (trExprS_symM symNat)) (.bvar rfl)) (.bvar rfl))
        (.bvar rfl)) (.bvar rfl)))))

private theorem trExprS_thmTyM {env : Spec.VEnv} {lkenv : LkEnv}
    (symNat b0Nat b1Nat workCap ret : Nat) :
    TrExprS env lkenv [] .empty (lkKissatThmValK symNat b0Nat b1Nat workCap ret).toConstantVal.type
      (vThmTy symNat b0Nat b1Nat workCap ret) :=
  .app (.app (.app (.const rfl) (.const rfl))
    (.app (.app (.app (.app (.app (.const rfl) (trExprS_symM symNat)) (trExprS_baM b0Nat))
      (trExprS_baM b1Nat)) .lit) (.const rfl))) .lit

private theorem kissatPrefixLkEnv_noProj (ret : Nat) :
    ∀ k ≤ 10, ∀ nm ci, (nm, ci) ∈ (kissatPrefixLkEnv ret k).constants →
      exprNoProj ci.toConstantVal.type := by
  intro k hk
  induction k with
  | zero => intro _ _ hm; cases hm
  | succ j ih =>
    have hj : j ≤ 10 := by omega
    intro nm ci hm
    have hStep : ∀ (a : LkName) (c0 : LkConstInfo),
        (nm = a ∧ ci = c0) → exprNoProj c0.toConstantVal.type →
        exprNoProj ci.toConstantVal.type := fun _ _ ⟨_, h2⟩ hp => h2 ▸ hp
    match j with
    | 0 =>
      simp only [kissatPrefixLkEnv, lkenvKissat1, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        simp [LkConstInfo.toConstantVal, lkFalseRecValK, lkFalseIndValK, exprNoProj]
    | 1 =>
      simp only [kissatPrefixLkEnv, lkenvKissat2, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ht
      · simp [LkConstInfo.toConstantVal, lkNatRecValW, exprNoProj]
      · simp [LkConstInfo.toConstantVal, lkNatSuccValW, exprNoProj]
      · simp [LkConstInfo.toConstantVal, lkNatZeroValW, exprNoProj]
      · simp [LkConstInfo.toConstantVal, lkNatIndValW, exprNoProj]
      · exact ih hj nm ci ht
    | 2 =>
      simp only [kissatPrefixLkEnv, lkenvKissat3, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ht
      · simp [LkConstInfo.toConstantVal, lkStruct1RecValK, exprNoProj]
      · simp [LkConstInfo.toConstantVal, lkStruct1MkValK, exprNoProj]
      · simp [LkConstInfo.toConstantVal, lkStruct1IndValK, exprNoProj]
      · exact ih hj nm ci ht
    | 3 =>
      simp only [kissatPrefixLkEnv, lkenvKissat4, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩ | ht
      · simp [LkConstInfo.toConstantVal, lkUInt64DefnValK, exprNoProj]
      · exact ih hj nm ci ht
    | 4 =>
      simp only [kissatPrefixLkEnv, lkenvKissat5, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ht
      · simp [LkConstInfo.toConstantVal, lkStruct1RecValK, exprNoProj]
      · simp [LkConstInfo.toConstantVal, lkStruct1MkValK, exprNoProj]
      · simp [LkConstInfo.toConstantVal, lkStruct1IndValK, exprNoProj]
      · exact ih hj nm ci ht
    | 5 =>
      simp only [kissatPrefixLkEnv, lkenvKissat6, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ht
      · simp [LkConstInfo.toConstantVal, lkEqRecValW, exprNoProj]
      · simp [LkConstInfo.toConstantVal, lkEqReflValW, exprNoProj]
      · simp [LkConstInfo.toConstantVal, lkEqIndValW, exprNoProj]
      · exact ih hj nm ci ht
    | 6 =>
      simp only [kissatPrefixLkEnv, lkenvKissat7Mk, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ht
      · simp [LkConstInfo.toConstantVal, lkWpRecValK, lkAppsK, lkSymExprK, lkBAExprK, exprNoProj]
      · simp [LkConstInfo.toConstantVal, lkWpCtorValK, lkAppsK, lkSymExprK, lkBAExprK, exprNoProj]
      · simp [LkConstInfo.toConstantVal, lkWpIndValK, exprNoProj]
      · exact ih hj nm ci ht
    | 7 =>
      simp only [kissatPrefixLkEnv, lkenvKissat8Mk, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩ | ht
      · simp [LkConstInfo.toConstantVal, lkEvalBinDefnValK, lkAppsK, exprNoProj]
      · exact ih hj nm ci ht
    | 8 =>
      simp only [kissatPrefixLkEnv, lkenvKissat9Mk, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩ | ht
      · simp [LkConstInfo.toConstantVal, lkBvSolveDefnValK, lkAppsK, lkSymExprK, exprNoProj]
      · exact ih hj nm ci ht
    | 9 =>
      simp only [kissatPrefixLkEnv, lkenvKissat10MkParam, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩ | ht
      · simp [LkConstInfo.toConstantVal, lkKissatThmValK, lkAppsK, lkSymExprK, lkBAExprK,
          exprNoProj]
      · exact ih hj nm ci ht
    | _ + 10 => omega

private theorem lkenvKissat6_nodup : (lkenvKissat6.constants.map Prod.fst).Nodup := by
  have hs : ∀ {a b : String}, a ≠ b → a.toByteArray.toList ≠ b.toByteArray.toList := fun h he =>
    h (String.toUTF8_toList_inj he)
  simp [lkenvKissat6, lkenvKissat5, lkenvKissat4, lkenvKissat3, lkenvKissat2, lkenvKissat1,
    lkStrName1, lkStrName2, List.nodup_cons, List.mem_cons,
    hs (by decide : "Eq" ≠ "ByteArray"), hs (by decide : "Eq" ≠ "UInt64"),
    hs (by decide : "Eq" ≠ "String"), hs (by decide : "Eq" ≠ "Nat"),
    hs (by decide : "Eq" ≠ "False"), hs (by decide : "ByteArray" ≠ "UInt64"),
    hs (by decide : "ByteArray" ≠ "String"), hs (by decide : "ByteArray" ≠ "Nat"),
    hs (by decide : "ByteArray" ≠ "False"), hs (by decide : "UInt64" ≠ "String"),
    hs (by decide : "UInt64" ≠ "Nat"), hs (by decide : "UInt64" ≠ "False"),
    hs (by decide : "String" ≠ "Nat"), hs (by decide : "String" ≠ "False"),
    hs (by decide : "Nat" ≠ "False"), hs (by decide : "rec" ≠ "refl"),
    hs (by decide : "rec" ≠ "mk"), hs (by decide : "rec" ≠ "succ"),
    hs (by decide : "rec" ≠ "zero"), hs (by decide : "succ" ≠ "zero")]

private theorem kissatPrefix_consts_tr (ret : Nat) :
    ∀ k ≤ 10, ∀ nm ci, (nm, ci) ∈ (kissatPrefixLkEnv ret k).constants →
      ∃ vc : VConstant,
        (kissatPrefixEnv ret k).constants (lkNameToVName nm) = some vc ∧
        ci.toConstantVal.levelParams.Nodup ∧
        vc.uvars = ci.toConstantVal.levelParams.length ∧
        TrExprS (kissatPrefixEnv ret k) (kissatPrefixLkEnv ret k)
          ci.toConstantVal.levelParams .empty ci.toConstantVal.type vc.type := by
  obtain ⟨_, _, _, _, htr6⟩ := trEnvCastB_kissat6
  obtain ⟨_, _, _, _, htr10⟩ := trEnvCastB_kissat10Mk
  intro k hk
  induction k with
  | zero => intro _ _ hm; cases hm
  | succ j ih =>
    have hj : j ≤ 10 := by omega
    have hLe := kissatPrefixEnv_le_step ret j (by omega)
    have hLift : ∀ nm ci, (nm, ci) ∈ (kissatPrefixLkEnv ret j).constants →
        ∃ vc : VConstant,
          (kissatPrefixEnv ret (j + 1)).constants (lkNameToVName nm) = some vc ∧
          ci.toConstantVal.levelParams.Nodup ∧
          vc.uvars = ci.toConstantVal.levelParams.length ∧
          TrExprS (kissatPrefixEnv ret (j + 1)) (kissatPrefixLkEnv ret (j + 1))
            ci.toConstantVal.levelParams .empty ci.toConstantVal.type vc.type := fun nm ci hm => by
      obtain ⟨vc, hvc, hnd, huv, htr⟩ := ih hj nm ci hm
      exact ⟨vc, hLe.1 _ _ hvc, hnd, huv,
        trExprS_retarget htr (kissatPrefixLkEnv_noProj ret j hj nm ci hm)⟩
    have hFrom6 : ∀ nm ci, (nm, ci) ∈ lkenvKissat6.constants →
        ∀ (hk6 : j + 1 ≤ 6), (kissatPrefixEnv ret (j + 1)).constants (lkNameToVName nm) ≠ none →
        ∃ vc : VConstant,
          (kissatPrefixEnv ret (j + 1)).constants (lkNameToVName nm) = some vc ∧
          ci.toConstantVal.levelParams.Nodup ∧
          vc.uvars = ci.toConstantVal.levelParams.length ∧
          TrExprS (kissatPrefixEnv ret (j + 1)) (kissatPrefixLkEnv ret (j + 1))
            ci.toConstantVal.levelParams .empty ci.toConstantVal.type vc.type := by
      intro nm ci hm6 hk6 hne
      obtain ⟨vc, hvc, hnd, huv, htr⟩ :=
        htr6.consts_tr _ _ (lkEnv_find?_of_mem_nodup lkenvKissat6_nodup hm6)
      obtain ⟨vc1, h1⟩ := Option.ne_none_iff_exists'.mp hne
      have h16 := (kissatPrefixEnv_le_of_le ret hk6 (by decide)).1 _ _ h1
      change envKissat6.constants (lkNameToVName nm) = some vc1 at h16
      rw [hvc] at h16; injection h16 with heq; subst heq
      exact ⟨vc, h1, hnd, huv,
        trExprS_retarget htr (kissatPrefixLkEnv_noProj ret 6 (by decide) _ _ hm6)⟩
    intro nm ci hm
    match j with
    | 0 =>
      simp only [kissatPrefixLkEnv, lkenvKissat1, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hFrom6 _ _ (by simp [lkenvKissat6, lkenvKissat5, lkenvKissat4, lkenvKissat3,
          lkenvKissat2, lkenvKissat1]) (by decide) (by
          change envKissat1.constants vNameFalse.mkRec ≠ none
          rw [envKissat1_const_eq]; simp)
      · exact hFrom6 _ _ (by simp [lkenvKissat6, lkenvKissat5, lkenvKissat4, lkenvKissat3,
          lkenvKissat2, lkenvKissat1]) (by decide) (by
          change envKissat1.constants vNameFalse ≠ none
          rw [envKissat1_const_eq]; split <;> simp)
    | 1 =>
      simp only [kissatPrefixLkEnv, lkenvKissat2, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ht
      · exact hFrom6 _ _ (by simp [lkenvKissat6, lkenvKissat5, lkenvKissat4, lkenvKissat3,
          lkenvKissat2]) (by decide) (by
          change envKissat2.constants vNameNat.mkRec ≠ none; rw [envKissat2_const_eq]; simp)
      · exact hFrom6 _ _ (by simp [lkenvKissat6, lkenvKissat5, lkenvKissat4, lkenvKissat3,
          lkenvKissat2]) (by decide) (by
          change envKissat2.constants vNameNatSucc ≠ none; rw [envKissat2_const_eq]
          split <;> simp)
      · exact hFrom6 _ _ (by simp [lkenvKissat6, lkenvKissat5, lkenvKissat4, lkenvKissat3,
          lkenvKissat2]) (by decide) (by
          change envKissat2.constants vNameNatZero ≠ none; rw [envKissat2_const_eq]
          repeat (first | simp | split))
      · exact hFrom6 _ _ (by simp [lkenvKissat6, lkenvKissat5, lkenvKissat4, lkenvKissat3,
          lkenvKissat2]) (by decide) (by
          change envKissat2.constants vNameNat ≠ none; rw [envKissat2_const_eq]
          repeat (first | simp | split))
      · exact hLift nm ci ht
    | 2 =>
      simp only [kissatPrefixLkEnv, lkenvKissat3, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ht
      · exact hFrom6 _ _ (by simp [lkenvKissat6, lkenvKissat5, lkenvKissat4, lkenvKissat3])
          (by decide) (by
          change envKissat3.constants vNameString.mkRec ≠ none; rw [envKissat3_const_eq]; simp)
      · exact hFrom6 _ _ (by simp [lkenvKissat6, lkenvKissat5, lkenvKissat4, lkenvKissat3])
          (by decide) (by
          change envKissat3.constants vNameStringMk ≠ none; rw [envKissat3_const_eq]
          split <;> simp)
      · exact hFrom6 _ _ (by simp [lkenvKissat6, lkenvKissat5, lkenvKissat4, lkenvKissat3])
          (by decide) (by
          change envKissat3.constants vNameString ≠ none; rw [envKissat3_const_eq]
          repeat (first | simp | split))
      · exact hLift nm ci ht
    | 3 =>
      simp only [kissatPrefixLkEnv, lkenvKissat4, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ht
      · exact hFrom6 _ _ (by simp [lkenvKissat6, lkenvKissat5, lkenvKissat4]) (by decide) (by
          change envKissat4.constants vNameUInt64W ≠ none; rw [envKissat4_const_eq]; simp)
      · exact hLift nm ci ht
    | 4 =>
      simp only [kissatPrefixLkEnv, lkenvKissat5, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ht
      · exact hFrom6 _ _ (by simp [lkenvKissat6, lkenvKissat5]) (by decide) (by
          change envKissat5.constants vNameByteArray.mkRec ≠ none; rw [envKissat5_const_eq]; simp)
      · exact hFrom6 _ _ (by simp [lkenvKissat6, lkenvKissat5]) (by decide) (by
          change envKissat5.constants vNameByteArrayMk ≠ none; rw [envKissat5_const_eq]
          split <;> simp)
      · exact hFrom6 _ _ (by simp [lkenvKissat6, lkenvKissat5]) (by decide) (by
          change envKissat5.constants vNameByteArray ≠ none; rw [envKissat5_const_eq]
          repeat (first | simp | split))
      · exact hLift nm ci ht
    | 5 =>
      simp only [kissatPrefixLkEnv, lkenvKissat6, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ht
      · exact hFrom6 _ _ (by simp [lkenvKissat6]) (by decide) (by
          change envKissat6.constants vNameEq.mkRec ≠ none; rw [envKissat6_const_eq]; simp)
      · exact hFrom6 _ _ (by simp [lkenvKissat6]) (by decide) (by
          change envKissat6.constants vNameEqRefl ≠ none; rw [envKissat6_const_eq]
          split <;> simp)
      · exact hFrom6 _ _ (by simp [lkenvKissat6]) (by decide) (by
          change envKissat6.constants vNameEq ≠ none; rw [envKissat6_const_eq]
          repeat (first | simp | split))
      · exact hLift nm ci ht
    | 6 =>
      simp only [kissatPrefixLkEnv, lkenvKissat7Mk, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ht
      · refine ⟨⟨1, wpRecTyK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap⟩,
          by change envKissat7.constants vNameNativeBinWp.mkRec = _
             rw [envKissat7, envKissat7Param_const_eq]; simp,
          by simp [LkConstInfo.toConstantVal, lkWpRecValK], rfl, ?_⟩
        obtain ⟨vc10, hvc10, _, _, htr⟩ :=
          htr10.consts_tr (lkStrName2 "NativeBinWp" "rec")
            (.recInfo (lkWpRecValK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap))
            (by
              have hne1 : (lkStrName1 "kissat_unsat_ok" == lkStrName2 "NativeBinWp" "rec") =
                  false := beq_false_of_ne (fun h => by cases h)
              have hne2 : (lkStrName1 "bvSolveRc" == lkStrName2 "NativeBinWp" "rec") = false :=
                beq_false_of_ne (fun h => by cases h)
              have hne3 : (lkStrName1 "evalNativeBinRc" == lkStrName2 "NativeBinWp" "rec") =
                  false := beq_false_of_ne (fun h => by cases h)
              simp only [LkEnv.find?, lkenvKissat10Mk, List.find?, hne1, hne2, hne3,
                beq_self_eq_true, Option.map_some])
        have h70 : (kissatPrefixEnv 20 7).constants vNameNativeBinWp.mkRec =
            some ⟨1, wpRecTyK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap⟩ := by
          change envKissat7.constants vNameNativeBinWp.mkRec = some _
          rw [envKissat7, envKissat7Param_const_eq]; simp
        have h7 := (kissatPrefixEnv_le_of_le 20 (by decide : 7 ≤ 10) (by decide)).1 _ _ h70
        change envKissat10.constants vNameNativeBinWp.mkRec = some _ at h7
        change envKissat10.constants vNameNativeBinWp.mkRec = some vc10 at hvc10
        rw [h7] at hvc10; injection hvc10 with h1; subst h1
        exact trExprS_retarget htr (by
          simp [LkConstInfo.toConstantVal, lkWpRecValK, lkAppsK, lkSymExprK, lkBAExprK, exprNoProj])
      · refine ⟨⟨0, wpCtorTyK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap⟩,
          by change envKissat7.constants vNameNativeBinWpCtor = _
             have hne : vNameNativeBinWpCtor ≠ vNameNativeBinWp.mkRec :=
               VName.mkStr2_ne_of_snd_ne (by decide)
             rw [envKissat7, envKissat7Param_const_eq, ite_eq_right hne]; simp,
          .nil, rfl,
          .app (.app (.app (.app (.const rfl) (trExprS_symM _)) (trExprS_baM _))
            (trExprS_baM _)) .lit⟩
      · refine ⟨⟨0, wpIndTyK⟩,
          by change envKissat7.constants vNameNativeBinWp = _
             have hne1 : vNameNativeBinWp ≠ vNameNativeBinWp.mkRec :=
               VName.mkStr1_ne_mkStr2 "NativeBinWp" "NativeBinWp" "rec"
             have hne2 : vNameNativeBinWp ≠ vNameNativeBinWpCtor :=
               VName.mkStr1_ne_mkStr2 "NativeBinWp" "NativeBinWp" "mk_bv_unsat"
             rw [envKissat7, envKissat7Param_const_eq, ite_eq_right hne1, ite_eq_right hne2]; simp,
          .nil, rfl,
          .forallE (.const rfl) (.forallE (.const rfl) (.forallE (.const rfl)
            (.forallE (.const rfl) (.sort rfl))))⟩
      · exact hLift nm ci ht
    | 7 =>
      simp only [kissatPrefixLkEnv, lkenvKissat8Mk, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ht
      · refine ⟨⟨0, vEvalBinTy⟩,
          by change (envKissat8Param _ _ _ _ ret).constants vNameEvalNativeBinRc = _
             rw [envKissat8Param_const_eq]; simp,
          .nil, rfl,
          .forallE (.const rfl) (.forallE (.const rfl) (.forallE (.const rfl)
            (.forallE (.const rfl) (.forallE
              (.app (.app (.app (.app (.const rfl) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))
                (.bvar rfl))
              (.const rfl)))))⟩
      · exact hLift nm ci ht
    | 8 =>
      simp only [kissatPrefixLkEnv, lkenvKissat9Mk, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ht
      · refine ⟨⟨0, vBvSolveTy kissatSymNat⟩,
          by change (envKissat9Param _ _ _ _ ret).constants vNameBvSolveRc = _
             rw [envKissat9Param_const_eq]; simp,
          .nil, rfl,
          .forallE (.const rfl) (.forallE (.const rfl) (.forallE (.const rfl)
            (.forallE (.app (.app (.app (.app (.const rfl) (trExprS_symM _)) (.bvar rfl))
              (.bvar rfl)) (.bvar rfl)) (.const rfl))))⟩
      · exact hLift nm ci ht
    | 9 =>
      simp only [kissatPrefixLkEnv, lkenvKissat10MkParam, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ht
      · refine ⟨⟨0, vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret⟩,
          by change (envKissat10Param _ _ _ _ ret ret).constants vNameKissatUnsatOk = _
             rw [envKissat10Param_const_eq]; simp,
          .nil, rfl, trExprS_thmTyM _ _ _ _ _⟩
      · exact hLift nm ci ht
    | _ + 10 => omega

private theorem kissatPrefix_defns_tr (ret : Nat) :
    ∀ k ≤ 10, ∀ nm dv, (nm, .defnInfo dv) ∈ (kissatPrefixLkEnv ret k).constants →
      ∃ (vc : VConstant) (val' : VExpr),
        (kissatPrefixEnv ret k).constants (lkNameToVName nm) = some vc ∧
        TrExprS (kissatPrefixEnv ret k) (kissatPrefixLkEnv ret k)
          dv.toConstantVal.levelParams .empty dv.value val' ∧
        (kissatPrefixEnv ret k).defeqs
          ⟨vc.uvars, .const (lkNameToVName nm) (VLevel.params vc.uvars), val', vc.type⟩ := by
  intro k hk
  induction k with
  | zero => intro _ _ hm; cases hm
  | succ j ih =>
    have hj : j ≤ 10 := by omega
    have hLe := kissatPrefixEnv_le_step ret j (by omega)
    have hLift : ∀ nm dv, (nm, .defnInfo dv) ∈ (kissatPrefixLkEnv ret j).constants →
        exprNoProj dv.value →
        ∃ (vc : VConstant) (val' : VExpr),
          (kissatPrefixEnv ret (j + 1)).constants (lkNameToVName nm) = some vc ∧
          TrExprS (kissatPrefixEnv ret (j + 1)) (kissatPrefixLkEnv ret (j + 1))
            dv.toConstantVal.levelParams .empty dv.value val' ∧
          (kissatPrefixEnv ret (j + 1)).defeqs
            ⟨vc.uvars, .const (lkNameToVName nm) (VLevel.params vc.uvars), val', vc.type⟩ :=
      fun nm dv hm hnp => by
        obtain ⟨vc, val', hvc, htr, hdf⟩ := ih hj nm dv hm
        exact ⟨vc, val', hLe.1 _ _ hvc, trExprS_retarget htr hnp, hLe.2 _ hdf⟩
    have hValNP : ∀ m ≤ 10, ∀ nm dv, (nm, .defnInfo dv) ∈ (kissatPrefixLkEnv ret m).constants →
        exprNoProj dv.value := by
      intro m hm'
      induction m with
      | zero => intro _ _ h; cases h
      | succ i ihi =>
        intro nm dv h
        match i with
        | 0 => simp [kissatPrefixLkEnv, lkenvKissat1] at h
        | 1 => simp only [kissatPrefixLkEnv, lkenvKissat2, List.mem_cons, Prod.mk.injEq] at h
               rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ht
               · cases h
               · cases h
               · cases h
               · cases h
               · exact ihi (by omega) _ _ ht
        | 2 => simp only [kissatPrefixLkEnv, lkenvKissat3, List.mem_cons, Prod.mk.injEq] at h
               rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ht
               · cases h
               · cases h
               · cases h
               · exact ihi (by omega) _ _ ht
        | 3 => simp only [kissatPrefixLkEnv, lkenvKissat4, List.mem_cons, Prod.mk.injEq] at h
               rcases h with ⟨_, h⟩ | ht
               · cases h; simp [lkUInt64DefnValK, exprNoProj]
               · exact ihi (by omega) _ _ ht
        | 4 => simp only [kissatPrefixLkEnv, lkenvKissat5, List.mem_cons, Prod.mk.injEq] at h
               rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ht
               · cases h
               · cases h
               · cases h
               · exact ihi (by omega) _ _ ht
        | 5 => simp only [kissatPrefixLkEnv, lkenvKissat6, List.mem_cons, Prod.mk.injEq] at h
               rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ht
               · cases h
               · cases h
               · cases h
               · exact ihi (by omega) _ _ ht
        | 6 => simp only [kissatPrefixLkEnv, lkenvKissat7Mk, List.mem_cons, Prod.mk.injEq] at h
               rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ht
               · cases h
               · cases h
               · cases h
               · exact ihi (by omega) _ _ ht
        | 7 => simp only [kissatPrefixLkEnv, lkenvKissat8Mk, List.mem_cons, Prod.mk.injEq] at h
               rcases h with ⟨_, h⟩ | ht
               · cases h; simp [lkEvalBinDefnValK, lkAppsK, exprNoProj]
               · exact ihi (by omega) _ _ ht
        | 8 => simp only [kissatPrefixLkEnv, lkenvKissat9Mk, List.mem_cons, Prod.mk.injEq] at h
               rcases h with ⟨_, h⟩ | ht
               · cases h; simp [lkBvSolveDefnValK, lkAppsK, lkSymExprK, exprNoProj]
               · exact ihi (by omega) _ _ ht
        | 9 =>
          simp only [kissatPrefixLkEnv, lkenvKissat10MkParam, List.mem_cons, Prod.mk.injEq] at h
          rcases h with ⟨_, h⟩ | ht
          · cases h
          · exact ihi (by omega) _ _ ht
        | _ + 10 => omega
    intro nm dv hm
    match j with
    | 0 => simp [kissatPrefixLkEnv, lkenvKissat1] at hm
    | 1 => simp only [kissatPrefixLkEnv, lkenvKissat2, List.mem_cons, Prod.mk.injEq] at hm
           rcases hm with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ht
           · cases h
           · cases h
           · cases h
           · cases h
           · exact hLift _ _ ht (hValNP 1 (by decide) _ _ ht)
    | 2 => simp only [kissatPrefixLkEnv, lkenvKissat3, List.mem_cons, Prod.mk.injEq] at hm
           rcases hm with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ht
           · cases h
           · cases h
           · cases h
           · exact hLift _ _ ht (hValNP 2 (by decide) _ _ ht)
    | 3 => simp only [kissatPrefixLkEnv, lkenvKissat4, List.mem_cons, Prod.mk.injEq] at hm
           rcases hm with ⟨rfl, h⟩ | ht
           · cases h
             exact ⟨⟨0, .sort (.succ .zero)⟩, .const vNameNat [],
               by change envKissat4.constants _ = _; rw [envKissat4_const_eq];
                  simp [lkNameToVName, lkStrName1, vNameUInt64W, VName.mkStr1],
               .const rfl,
               by change envKissat4.defeqs _; rw [envKissat4_defeqs_iff]; exact Or.inr rfl⟩
           · exact hLift _ _ ht (hValNP 3 (by decide) _ _ ht)
    | 4 => simp only [kissatPrefixLkEnv, lkenvKissat5, List.mem_cons, Prod.mk.injEq] at hm
           rcases hm with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ht
           · cases h
           · cases h
           · cases h
           · exact hLift _ _ ht (hValNP 4 (by decide) _ _ ht)
    | 5 => simp only [kissatPrefixLkEnv, lkenvKissat6, List.mem_cons, Prod.mk.injEq] at hm
           rcases hm with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ht
           · cases h
           · cases h
           · cases h
           · exact hLift _ _ ht (hValNP 5 (by decide) _ _ ht)
    | 6 => simp only [kissatPrefixLkEnv, lkenvKissat7Mk, List.mem_cons, Prod.mk.injEq] at hm
           rcases hm with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ht
           · cases h
           · cases h
           · cases h
           · exact hLift _ _ ht (hValNP 6 (by decide) _ _ ht)
    | 7 => simp only [kissatPrefixLkEnv, lkenvKissat8Mk, List.mem_cons, Prod.mk.injEq] at hm
           rcases hm with ⟨rfl, h⟩ | ht
           · cases h
             exact ⟨⟨0, vEvalBinTy⟩, vEvalBinVal ret,
               by change (envKissat8Param _ _ _ _ ret).constants _ = _;
                  rw [envKissat8Param_const_eq];
                  simp [lkNameToVName, lkStrName1, vNameEvalNativeBinRc, VName.mkStr1],
               trExprS_evalBinValM ret,
               by change (envKissat8Param _ _ _ _ ret).defeqs _;
                  rw [envKissat8Param_defeqs_iff]; exact Or.inr rfl⟩
           · exact hLift _ _ ht (hValNP 7 (by decide) _ _ ht)
    | 8 => simp only [kissatPrefixLkEnv, lkenvKissat9Mk, List.mem_cons, Prod.mk.injEq] at hm
           rcases hm with ⟨rfl, h⟩ | ht
           · cases h
             exact ⟨⟨0, vBvSolveTy kissatSymNat⟩, vBvSolveVal kissatSymNat,
               by change (envKissat9Param _ _ _ _ ret).constants _ = _;
                  rw [envKissat9Param_const_eq];
                  simp [lkNameToVName, lkStrName1, vNameBvSolveRc, VName.mkStr1],
               trExprS_bvSolveValM kissatSymNat,
               by change (envKissat9Param _ _ _ _ ret).defeqs _;
                  rw [envKissat9Param_defeqs_iff]; exact Or.inr rfl⟩
           · exact hLift _ _ ht (hValNP 8 (by decide) _ _ ht)
    | 9 => simp only [kissatPrefixLkEnv, lkenvKissat10MkParam, List.mem_cons, Prod.mk.injEq] at hm
           rcases hm with ⟨_, h⟩ | ht
           · cases h
           · exact hLift _ _ ht (hValNP 9 (by decide) _ _ ht)
    | _ + 10 => omega

/-- Exact `TrEnvCastB7` across ALL 11 prefixes `k = 0..10` for ANY `ret : Nat`. -/
theorem trEnvCastB7_kissatPrefix (ret k : Nat) (hk : k ≤ 10) :
    TrEnvCastB7 (kissatPrefixBud ret k) (kissatPrefixBud ret k)
      (kissatPrefixEnv ret k) (kissatPrefixOc k) (kissatPrefixLkEnv ret k) :=
  ⟨wfStd3CastB7_kissatPrefix ret k,
   fun nm ci hf => kissatPrefix_consts_tr ret k hk nm ci (lkEnv_find?_mem_m hf),
   fun hq => by
     match k with
     | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => cases hq
     | _ + 11 => omega,
   fun nm dv hf _ => by
     unfold LkEnv.findDefn? at hf
     cases hfd : (kissatPrefixLkEnv ret k).find? nm with
     | none => rw [hfd] at hf; cases hf
     | some ci =>
       rw [hfd] at hf
       cases ci with
       | defnInfo dv' =>
         simp only [Option.some.injEq] at hf; subst hf
         exact kissatPrefix_defns_tr ret k hk nm dv' (lkEnv_find?_mem_m hfd)
       | _ => cases hf⟩

/-- Exact `EnvFreshAligned` across ALL 11 prefixes `k = 0..10` for ANY `ret : Nat`. -/
theorem envFreshAligned_kissatPrefix (ret : Nat) :
    ∀ k ≤ 10, EnvFreshAligned (kissatPrefixLkEnv ret k) (kissatPrefixEnv ret k) := by
  intro k hk
  induction k with
  | zero => exact envFreshAligned_empty
  | succ j ih =>
    intro nm hf
    have hCons : ∀ (a : LkName) (c0 : LkConstInfo) (tl : List (LkName × LkConstInfo)),
        ({ constants := (a, c0) :: tl } : LkEnv).find? nm = none →
        lkNameToVName nm ≠ lkNameToVName a ∧ ({ constants := tl } : LkEnv).find? nm = none := by
      intro a c0 tl h
      unfold LkEnv.find? at h ⊢; simp only [List.find?_cons] at h
      cases hb : (a == nm)
      · rw [hb] at h; exact ⟨fun he => by
          have h1 := lkNameToVName_inj he; subst h1; simp at hb, h⟩
      · rw [hb] at h; cases h
    match j with
    | 0 =>
      have ⟨h1, hf1⟩ := hCons _ _ _ hf
      have ⟨h2, _⟩ := hCons _ _ _ hf1
      change envKissat1.constants _ = none
      rw [envKissat1_const_eq, ite_eq_right (show lkNameToVName nm ≠ vNameFalse.mkRec from h1),
        ite_eq_right (show lkNameToVName nm ≠ vNameFalse from h2)]
    | 1 =>
      have ⟨h1, hf1⟩ := hCons _ _ _ hf
      have ⟨h2, hf2⟩ := hCons _ _ _ hf1
      have ⟨h3, hf3⟩ := hCons _ _ _ hf2
      have ⟨h4, hf4⟩ := hCons _ _ _ hf3
      change envKissat2.constants _ = none
      rw [envKissat2_const_eq, ite_eq_right (show lkNameToVName nm ≠ vNameNat.mkRec from h1),
        ite_eq_right (show lkNameToVName nm ≠ vNameNatSucc from h2),
        ite_eq_right (show lkNameToVName nm ≠ vNameNatZero from h3),
        ite_eq_right (show lkNameToVName nm ≠ vNameNat from h4)]
      exact ih (by omega) nm hf4
    | 2 =>
      have ⟨h1, hf1⟩ := hCons _ _ _ hf
      have ⟨h2, hf2⟩ := hCons _ _ _ hf1
      have ⟨h3, hf3⟩ := hCons _ _ _ hf2
      change envKissat3.constants _ = none
      rw [envKissat3_const_eq, ite_eq_right (show lkNameToVName nm ≠ vNameString.mkRec from h1),
        ite_eq_right (show lkNameToVName nm ≠ vNameStringMk from h2),
        ite_eq_right (show lkNameToVName nm ≠ vNameString from h3)]
      exact ih (by omega) nm hf3
    | 3 =>
      have ⟨h1, hf1⟩ := hCons _ _ _ hf
      change envKissat4.constants _ = none
      rw [envKissat4_const_eq, ite_eq_right (show lkNameToVName nm ≠ vNameUInt64W from h1)]
      exact ih (by omega) nm hf1
    | 4 =>
      have ⟨h1, hf1⟩ := hCons _ _ _ hf
      have ⟨h2, hf2⟩ := hCons _ _ _ hf1
      have ⟨h3, hf3⟩ := hCons _ _ _ hf2
      change envKissat5.constants _ = none
      rw [envKissat5_const_eq, ite_eq_right (show lkNameToVName nm ≠ vNameByteArray.mkRec from h1),
        ite_eq_right (show lkNameToVName nm ≠ vNameByteArrayMk from h2),
        ite_eq_right (show lkNameToVName nm ≠ vNameByteArray from h3)]
      exact ih (by omega) nm hf3
    | 5 =>
      have ⟨h1, hf1⟩ := hCons _ _ _ hf
      have ⟨h2, hf2⟩ := hCons _ _ _ hf1
      have ⟨h3, hf3⟩ := hCons _ _ _ hf2
      change envKissat6.constants _ = none
      rw [envKissat6_const_eq, ite_eq_right (show lkNameToVName nm ≠ vNameEq.mkRec from h1),
        ite_eq_right (show lkNameToVName nm ≠ vNameEqRefl from h2),
        ite_eq_right (show lkNameToVName nm ≠ vNameEq from h3)]
      exact ih (by omega) nm hf3
    | 6 =>
      have ⟨h1, hf1⟩ := hCons _ _ _ hf
      have ⟨h2, hf2⟩ := hCons _ _ _ hf1
      have ⟨h3, hf3⟩ := hCons _ _ _ hf2
      change envKissat7.constants _ = none
      rw [envKissat7, envKissat7Param_const_eq,
        ite_eq_right (show lkNameToVName nm ≠ vNameNativeBinWp.mkRec from h1),
        ite_eq_right (show lkNameToVName nm ≠ vNameNativeBinWpCtor from h2),
        ite_eq_right (show lkNameToVName nm ≠ vNameNativeBinWp from h3)]
      exact ih (by omega) nm hf3
    | 7 =>
      have ⟨h1, hf1⟩ := hCons _ _ _ hf
      change (envKissat8Param _ _ _ _ ret).constants _ = none
      rw [envKissat8Param_const_eq,
        ite_eq_right (show lkNameToVName nm ≠ vNameEvalNativeBinRc from h1)]
      exact ih (by omega) nm hf1
    | 8 =>
      have ⟨h1, hf1⟩ := hCons _ _ _ hf
      change (envKissat9Param _ _ _ _ ret).constants _ = none
      rw [envKissat9Param_const_eq,
        ite_eq_right (show lkNameToVName nm ≠ vNameBvSolveRc from h1)]
      exact ih (by omega) nm hf1
    | 9 =>
      have ⟨h1, hf1⟩ := hCons _ _ _ hf
      change (envKissat10Param _ _ _ _ ret ret).constants _ = none
      rw [envKissat10Param_const_eq,
        ite_eq_right (show lkNameToVName nm ≠ vNameKissatUnsatOk from h1)]
      exact ih (by omega) nm hf1
    | _ + 10 => omega

/-- Exact `StdNatPreludeOk` across ALL 11 prefixes `k = 0..10` for ANY `ret : Nat`. -/
theorem stdNatPreludeOk_kissatPrefix (ret k : Nat) (hk : k ≤ 10) :
    StdNatPreludeOk (kissatPrefixBud ret k) (kissatPrefixEnv ret k) := by
  intro hne
  by_cases hk1 : k ≤ 1
  · exfalso
    have hNone : ∀ nm : VName, vNameRoot nm = some "Nat".toUTF8.toList →
        (kissatPrefixEnv ret k).constants nm = none := fun nm hr => by
      match k with
      | 0 => rfl
      | 1 =>
        change envKissat1.constants nm = none
        have h1 : nm ≠ vNameFalse.mkRec := fun h => by
          subst h; simp [vNameRoot, vNameFalse, VName.mkRec, VName.mkStr1, VName.appendStr] at hr
          exact (by decide : "False" ≠ "Nat") (String.toUTF8_toList_inj hr)
        have h2 : nm ≠ vNameFalse := fun h => by
          subst h; simp [vNameRoot, vNameFalse, VName.mkStr1] at hr
          exact (by decide : "False" ≠ "Nat") (String.toUTF8_toList_inj hr)
        rw [envKissat1_const_eq, ite_eq_right h1, ite_eq_right h2]
      | _ + 2 => omega
    rcases hne with h | h | h
    · exact h (hNone vNameNat rfl)
    · exact h (hNone vNameNatZero rfl)
    · exact h (hNone vNameNatSucc rfl)
  · have h2k : 2 ≤ k := by omega
    have hLe2 := kissatPrefixEnv_le_of_le ret h2k hk
    have hB10 := kissat10BudOk_param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret
    have hN2 : envKissat2.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ := by
      rw [envKissat2_const_eq]
      have h1 : vNameNat ≠ vNameNat.mkRec := VName.mkStr1_ne_mkStr2 "Nat" "Nat" "rec"
      have h2 : vNameNat ≠ vNameNatSucc := VName.mkStr1_ne_mkStr2 "Nat" "Nat" "succ"
      have h3 : vNameNat ≠ vNameNatZero := VName.mkStr1_ne_mkStr2 "Nat" "Nat" "zero"
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left rfl]
    have hZ2 : envKissat2.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ := by
      rw [envKissat2_const_eq]
      have h1 : vNameNatZero ≠ vNameNat.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
      have h2 : vNameNatZero ≠ vNameNatSucc := VName.mkStr2_ne_of_snd_ne (by decide)
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left rfl]
    have hS2 : envKissat2.constants vNameNatSucc =
        some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ := by
      rw [envKissat2_const_eq]
      have h1 : vNameNatSucc ≠ vNameNat.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
      rw [ite_eq_right h1, ite_eq_left rfl]
    have hNk := hLe2.1 _ _ hN2
    have hZk := hLe2.1 _ _ hZ2
    have hSk := hLe2.1 _ _ hS2
    exact ⟨hNk, (kissatPrefixBud_okConst_iff_10 ret k hk (by rw [hNk]; simp)).mpr hB10.hokN,
      hZk, (kissatPrefixBud_okConst_iff_10 ret k hk (by rw [hZk]; simp)).mpr hB10.hokZ,
      hSk, (kissatPrefixBud_okConst_iff_10 ret k hk (by rw [hSk]; simp)).mpr hB10.hokS⟩

/-- Exact `Sort 0..8` `<= std3` logical consistency (`¬ ∃ t, HasTypeCastB ... False`) across ALL
non-empty prefixes `1 ≤ k ≤ 10` for ANY `ret : Nat`. -/
theorem kissatPrefix_consistent (ret k : Nat) (h1 : 1 ≤ k) (hk : k ≤ 10) :
    ¬ ∃ t, HasTypeCastB InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k)
      (kissatPrefixOc k) 0 (fun _ => 0) [] t (.const stdFalseName []) := by
  have hF1 : envKissat1.constants stdFalseName = some ⟨0, .sort .zero⟩ := by
    change envKissat1.constants vNameFalse = some ⟨0, .sort .zero⟩
    rw [envKissat1_const_eq]
    have hne : vNameFalse ≠ vNameFalse.mkRec := VName.mkStr1_ne_mkStr2 "False" "False" "rec"
    rw [ite_eq_right hne, ite_eq_left rfl]
  exact wfStd3CastB7_consistent (wfStd3CastB7_kissatPrefix ret k)
    ((kissatPrefixEnv_le_of_le ret h1 hk).1 _ _ hF1)

/-- Honest Obstruction: for EVERY prefix `3 ≤ k ≤ 10` (once `String` is declared without `Char`),
`StdStringPreludeOk` fails and therefore NO `Msem` satisfies `SfMetaIndState7`! -/
theorem obstruct_sfMetaIndState7_kissatPrefix_ge3 (ret k : Nat) (h3 : 3 ≤ k) (hk : k ≤ 10) :
    ¬ ∃ Msem, SfMetaIndState7 (kissatPrefixBud ret k) (kissatPrefixBud ret k)
      (kissatPrefixEnv ret k) (kissatPrefixOc k) (kissatPrefixLkEnv ret k) Msem := by
  rintro ⟨Msem, hS⟩
  have hStr3 : envKissat3.constants vNameString = some ⟨0, .sort (.succ .zero)⟩ := by
    rw [envKissat3_const_eq]
    have h1 : vNameString ≠ vNameString.mkRec := VName.mkStr1_ne_mkStr2 "String" "String" "rec"
    have h2 : vNameString ≠ vNameStringMk := VName.mkStr1_ne_mkStr2 "String" "String" "mk"
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left rfl]
  have hStrK : (kissatPrefixEnv ret k).constants vNameString ≠ none := by
    rw [(kissatPrefixEnv_le_of_le ret h3 hk).1 _ _ hStr3]; simp
  have hChar10 : (kissatPrefixEnv ret 10).constants vNameChar = none := by
    apply envFreshAligned_kissatPrefix ret 10 (Nat.le_refl 10) (lkStrName1 "Char")
    have hne : ∀ s : String, s ≠ "Char" → (lkStrName1 s == lkStrName1 "Char") = false := fun s h =>
      beq_false_of_ne (fun he => by
        injection he with _ h2; exact h (String.toUTF8_toList_inj h2))
    have hne2 : ∀ a b : String, (lkStrName2 a b == lkStrName1 "Char") = false := fun _ _ =>
      beq_false_of_ne (fun h => by cases h)
    simp [LkEnv.find?, kissatPrefixLkEnv, lkenvKissat10MkParam, lkenvKissat9Mk, lkenvKissat8Mk,
      lkenvKissat7Mk, lkenvKissat6, lkenvKissat5, lkenvKissat4, lkenvKissat3, lkenvKissat2,
      lkenvKissat1, hne, hne2]
  have hCharK : (kissatPrefixEnv ret k).constants vNameChar = none := by
    cases hc : (kissatPrefixEnv ret k).constants vNameChar with
    | none => rfl
    | some ci =>
      have h10 := (kissatPrefixEnv_le_of_le ret hk (Nat.le_refl 10)).1 _ _ hc
      rw [hChar10] at h10; cases h10
  have hCharSome := (hS.hLit.2.1 hStrK).2.2.2.2.1
  rw [hCharK] at hCharSome; cases hCharSome

private theorem dEnvModel_kissatPrefix_le6 (ret k0 : Nat) (hk6 : k0 ≤ 6) :
    ∃ M : VName → List Nat → boundedHierarchy8.Val,
      DEnvModel boundedHierarchy8 (kissatPrefixBud ret k0) (kissatPrefixEnv ret k0) M ∧
      DOneCtorProjSem boundedHierarchy8 M (kissatPrefixOc k0) := by
  obtain ⟨M6, hD6, h1c6, _⟩ :=
    nv_indPreserve_bs_kissat_audit_and_chain_zero_hyp.{0}.2.2.2.2.2.2.1.2.2.2.1
  have hLe6 := kissatPrefixEnv_le_of_le ret hk6 (by decide)
  have hSubC : ∀ c us, (kissatPrefixEnv ret k0).constants c ≠ none →
      (kissatPrefixBud ret k0).okConst c us → budKissat6.okConst c us := by
    intro c us hne hok
    have h10 := (kissatPrefixBud_okConst_iff_10 ret k0 (by omega) hne).mp hok
    obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp hne
    have hne6 : (kissatPrefixEnv ret 6).constants c ≠ none := by rw [hLe6.1 _ _ hci]; simp
    exact (kissatPrefixBud_okConst_iff_10 ret 6 (by decide) hne6).mpr h10
  have hSubD : ∀ df us, (kissatPrefixEnv ret k0).defeqs df →
      (kissatPrefixBud ret k0).okDefEq df us → budKissat6.okDefEq df us := by
    intro df us hdf hok
    have h10 := (kissatPrefixBud_okDefEq_iff_10 ret k0 (by omega) hdf).mp hok
    exact (kissatPrefixBud_okDefEq_iff_10 ret 6 (by decide) (hLe6.2 _ hdf)).mpr h10
  refine ⟨M6,
    ⟨fun c ci us hc hl hok => hD6.consts_ok c ci us (hLe6.1 _ _ hc) hl
      (hSubC _ _ (by rw [hc]; simp) hok),
     fun df us hd hl hok => hD6.defeqs_ok df us (hLe6.2 _ hd) hl (hSubD _ _ hd hok)⟩,
    fun h => h1c6 ?_⟩
  match k0 with
  | 0 | 1 | 2 => exact False.elim h
  | 3 | 4 => exact Or.inl h
  | 5 | 6 => exact h
  | _ + 7 => omega

private theorem dEnvModel_kissatPrefix_step7 (ret : Nat) :
    ∃ M7 : VName → List Nat → boundedHierarchy8.Val,
      DEnvModel boundedHierarchy8 budKissat7 envKissat7 M7 ∧
      DOneCtorProjSem boundedHierarchy8 M7 ocKissat10 := by
  obtain ⟨M6, hD6, h1c6⟩ := dEnvModel_kissatPrefix_le6 ret 6 (Nat.le_refl 6)
  have hWpWFB := vWpDeclParam_inductWFB kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap
  obtain ⟨M7, hD7, hag67⟩ := dEnvModel_addInduct_propK boundedHierarchy8
    (fun _ => inBound7_to_inBound8) wfStd3CastB7_kissat6.closed
    wfStd3CastB7_kissat6.usesOnlyDeclared hD6 hWpWFB rfl rfl rfl rfl rfl rfl
  refine ⟨M7, hD7, dOneCtorProjSem_mono_M boundedHierarchy8 h1c6 (fun {I0 _ _ _ _ _} h => by
    have hNotWp : ∀ {nm : VName} {r : String}, vNameRoot nm = some r.toUTF8.toList →
        r ≠ "NativeBinWp" → nm ∉ (vWpDeclParam kissatSymNat kissatUnsatProgNat kissatFuelNat
          kissatWorkCap).allDeclaredNames := fun {nm r} hr hne hm => by
      simp only [VInductDecl.allDeclaredNames, vWpDeclParam, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;>
        (change some "NativeBinWp".toUTF8.toList = some r.toUTF8.toList at hr
         injection hr with h1; exact hne (String.toUTF8_toList_inj h1.symm))
    rcases h with h | h <;> (
      obtain ⟨_, _, hts, _, rfl, _⟩ := h
      simp [vStringDeclKw, vByteArrayDeclKw] at hts; subst hts)
    · exact ⟨fun us => hag67 _ us (hNotWp (r := "String") rfl (by decide)),
             fun us => hag67 _ us (hNotWp (r := "String") rfl (by decide))⟩
    · exact ⟨fun us => hag67 _ us (hNotWp (r := "ByteArray") rfl (by decide)),
             fun us => hag67 _ us (hNotWp (r := "ByteArray") rfl (by decide))⟩)⟩

private theorem dEnvModel_kissatPrefix_step8 (ret : Nat) :
    ∃ M8 : VName → List Nat → boundedHierarchy8.Val,
      DEnvModel boundedHierarchy8 (kissatPrefixBud ret 8) (kissatPrefixEnv ret 8) M8 ∧
      DOneCtorProjSem boundedHierarchy8 M8 ocKissat10 := by
  obtain ⟨M7, hD7, h1c7⟩ := dEnvModel_kissatPrefix_step7 ret
  have hWF7 := wfStd3CastB7_kissat7
  have hWF8 := wfStd3CastB7_kissatPrefix ret 8
  have hEvFr : envKissat7.constants vNameEvalNativeBinRc = none := by
    rw [envKissat7, envKissat7Param_const_eq]
    have h1 : vNameEvalNativeBinRc ≠ vNameNativeBinWp.mkRec :=
      VName.mkStr1_ne_mkStr2 "evalNativeBinRc" "NativeBinWp" "rec"
    have h2 : vNameEvalNativeBinRc ≠ vNameNativeBinWpCtor :=
      VName.mkStr1_ne_mkStr2 "evalNativeBinRc" "NativeBinWp" "mk_bv_unsat"
    have h3 : vNameEvalNativeBinRc ≠ vNameNativeBinWp := VName.mkStr1_ne_of_ne (by decide)
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    exact envKissat6_fresh_of_root (r := "evalNativeBinRc") rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hEvUses := hWF8.usesOnlyDeclared.2 (vEvalBinDf ret)
    (by change (envKissat8Param _ _ _ _ ret).defeqs _; rw [envKissat8Param_defeqs_iff]
        exact Or.inr rfl)
  have hEvTyH : vEvalBinTy.hasConst (fun nm => (envKissat7.constants nm).isNone) = false := by
    have h8 : vEvalBinTy.hasConst (fun nm => ((kissatPrefixEnv ret 8).constants nm).isNone) =
        false := hEvUses.2.2
    have hNoEv : vEvalBinTy.hasConst (fun nm => nm == vNameEvalNativeBinRc) = false := by
      have h1 : (vNameString == vNameEvalNativeBinRc) = false :=
        beq_eq_false_iff_ne.mpr (VName.mkStr1_ne_of_ne (by decide))
      have h2 : (vNameByteArray == vNameEvalNativeBinRc) = false :=
        beq_eq_false_iff_ne.mpr (VName.mkStr1_ne_of_ne (by decide))
      have h3 : (vNameUInt64W == vNameEvalNativeBinRc) = false :=
        beq_eq_false_iff_ne.mpr (VName.mkStr1_ne_of_ne (by decide))
      have h4 : (vNameNativeBinWp == vNameEvalNativeBinRc) = false :=
        beq_eq_false_iff_ne.mpr (VName.mkStr1_ne_of_ne (by decide))
      simp [vEvalBinTy, VExpr.apps, VExpr.hasConst, h1, h2, h3, h4]
    clear hEvUses
    revert h8 hNoEv; generalize vEvalBinTy = e; intro h8 hNoEv
    induction e with
    | bvar _ | sort _ => rfl
    | const nm _ =>
      simp only [VExpr.hasConst] at h8 hNoEv ⊢
      have hne : nm ≠ vNameEvalNativeBinRc := beq_eq_false_iff_ne.mp hNoEv
      change ((envKissat8Param _ _ _ _ ret).constants nm).isNone = false at h8
      rw [envKissat8Param_const_eq, ite_eq_right hne] at h8; exact h8
    | app _ _ i1 i2 | lam _ _ i1 i2 | forallE _ _ i1 i2 =>
      simp only [VExpr.hasConst, Bool.or_eq_false_iff] at h8 hNoEv ⊢
      exact ⟨i1 h8.1 hNoEv.1, i2 h8.2 hNoEv.2⟩
  have hWp7 : envKissat7.constants vNameNativeBinWp = some ⟨0, wpIndTyK⟩ := by
    have h1 : vNameNativeBinWp ≠ vNameNativeBinWp.mkRec :=
      VName.mkStr1_ne_mkStr2 "NativeBinWp" "NativeBinWp" "rec"
    have h2 : vNameNativeBinWp ≠ vNameNativeBinWpCtor :=
      VName.mkStr1_ne_mkStr2 "NativeBinWp" "NativeBinWp" "mk_bv_unsat"
    rw [envKissat7, envKissat7Param_const_eq, ite_eq_right h1, ite_eq_right h2, ite_eq_left rfl]
  have hL6 := (kissatPrefixEnv_le_of_le ret (by decide : 6 ≤ 7) (by decide)).1
  have h6 := envKissat6_const_lookups
  have hZ7 : envKissat7.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ :=
    hL6 _ _ h6.2.2.1
  have hS7 : envKissat7.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ := hL6 _ _ h6.2.2.2.1
  have hStr7 : envKissat7.constants vNameString = some ⟨0, .sort (.succ .zero)⟩ :=
    hL6 _ _ h6.2.2.2.2.1
  have hU7 : envKissat7.constants vNameUInt64W = some ⟨0, .sort (.succ .zero)⟩ :=
    hL6 _ _ h6.2.2.2.2.2.2.1
  have hBA7 : envKissat7.constants vNameByteArray = some ⟨0, .sort (.succ .zero)⟩ :=
    hL6 _ _ h6.2.2.2.2.2.2.2.1
  have hEvValH :
      (vEvalBinVal ret).hasConst (fun nm => (envKissat7.constants nm).isNone) = false := by
    have hNat :
        ∀ n, (trNatLit n).hasConst (fun nm => (envKissat7.constants nm).isNone) = false := by
      intro n; induction n with
      | zero => simp [trNatLit, vNatZero, VExpr.hasConst, hZ7]
      | succ m ihm => simp [trNatLit, vNatSucc, VExpr.hasConst, hS7, ihm]
    simp [vEvalBinVal, VExpr.apps, VExpr.hasConst, hStr7, hBA7, hU7, hWp7, hNat]
  have hEvT7 : HasTypeCastB InBound8 budKissat7 envKissat7 ocKissat10 0 (fun _ => 0) []
      (vEvalBinVal ret) vEvalBinTy := by
    have hB10 := kissat10BudOk_param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret
    have hOkC : ∀ c, envKissat7.constants c ≠ none →
        (budKissat10Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret).okConst
          c [] → budKissat7.okConst c [] := fun c hc hok =>
      (kissatPrefixBud_okConst_iff_10 ret 7 (by decide) hc).mpr hok
    have hOkDU7 : budKissat7.okDefEq vUInt64DfW [] :=
      (kissatPrefixBud_okDefEq_iff_10 ret 7 (by decide)
        ((kissatPrefixEnv_le_of_le ret (by decide : 6 ≤ 7) (by decide)).2 _
          h6.2.2.2.2.2.2.2.2.2.2.2)).mpr hB10.hokDU
    have hDU7 : envKissat7.defeqs vUInt64DfW :=
      (kissatPrefixEnv_le_of_le ret (by decide : 6 ≤ 7) (by decide)).2 _
        h6.2.2.2.2.2.2.2.2.2.2.2
    have hC : ∀ {Γ c ty}, envKissat7.constants c = some ⟨0, ty⟩ → budKissat7.okConst c [] →
        HasTypeCastB InBound8 budKissat7 envKissat7 ocKissat10 0 (fun _ => 0) Γ (.const c [])
          (ty.instL []) := fun hc hok =>
      .constDF hc rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hok
    have hStrT : ∀ Γ, HasTypeCastB InBound8 budKissat7 envKissat7 ocKissat10 0 (fun _ => 0) Γ
        (.const vNameString []) (.sort (.succ .zero)) := fun _ =>
      hC hStr7 (hOkC _ (by rw [hStr7]; simp) hB10.hokStr)
    have hBAT : ∀ Γ, HasTypeCastB InBound8 budKissat7 envKissat7 ocKissat10 0 (fun _ => 0) Γ
        (.const vNameByteArray []) (.sort (.succ .zero)) := fun _ =>
      hC hBA7 (hOkC _ (by rw [hBA7]; simp) hB10.hokBA)
    have hUT : ∀ Γ, HasTypeCastB InBound8 budKissat7 envKissat7 ocKissat10 0 (fun _ => 0) Γ
        (.const vNameUInt64W []) (.sort (.succ .zero)) := fun _ =>
      hC hU7 (hOkC _ (by rw [hU7]; simp) hB10.hokU)
    have hWpApp : ∀ Γ,
        HasTypeCastB InBound8 budKissat7 envKissat7 ocKissat10 0 (fun _ => 0)
          (.const vNameUInt64W [] :: .const vNameByteArray [] :: .const vNameByteArray [] ::
            .const vNameString [] :: Γ)
          (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
          (.sort .zero) := fun Γ => by
      have hw0 : HasTypeCastB InBound8 budKissat7 envKissat7 ocKissat10 0 (fun _ => 0)
          (.const vNameUInt64W [] :: .const vNameByteArray [] :: .const vNameByteArray [] ::
            .const vNameString [] :: Γ)
          (.const vNameNativeBinWp []) wpIndTyK :=
        hC hWp7 (hOkC _ (by rw [hWp7]; simp) hB10.hokWp)
      have h1 := IsDefEqCastB.appDF hw0 (.bvar (.succ (.succ (.succ .zero))))
      have h2 := IsDefEqCastB.appDF h1 (.bvar (.succ (.succ .zero)))
      have h3 := IsDefEqCastB.appDF h2 (.bvar (.succ .zero))
      have h4 := IsDefEqCastB.appDF h3 (.bvar .zero)
      exact h4
    have hNatLit : ∀ Γ (n : Nat),
        HasTypeCastB InBound8 budKissat7 envKissat7 ocKissat10 0 (fun _ => 0) Γ
          (trNatLit n) (.const vNameNat []) := by
      intro Γ n; induction n with
      | zero => exact hC hZ7 (hOkC _ (by rw [hZ7]; simp) hB10.hokZ)
      | succ m ihm =>
        have hsc : HasTypeCastB InBound8 budKissat7 envKissat7 ocKissat10 0 (fun _ => 0) Γ
            (.const vNameNatSucc []) (.forallE (.const vNameNat []) (.const vNameNat [])) :=
          hC hS7 (hOkC _ (by rw [hS7]; simp) hB10.hokS)
        exact IsDefEqCastB.appDF hsc ihm
    have hBodyU64 : HasTypeCastB InBound8 budKissat7 envKissat7 ocKissat10 0 (fun _ => 0)
        [VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0],
         .const vNameUInt64W [], .const vNameByteArray [], .const vNameByteArray [],
         .const vNameString []]
        (trNatLit ret) (.const vNameUInt64W []) :=
      IsDefEqCastB.defeq (u := .succ .zero) (by show 1 ≤ 8; omega)
        (IsDefEqCastB.symm (IsDefEqCastB.extra (ls := []) hDU7 rfl (fun _ h => nomatch h) hOkDU7))
        (hNatLit _ ret)
    have hB1 : InBound8 (VLevel.eval (fun _ => 0) (.succ .zero)) := by show 1 ≤ 8; omega
    have hB0 : InBound8 (VLevel.eval (fun _ => 0) .zero) := by show 0 ≤ 8; omega
    exact .lamDF hB1 (hStrT _)
      (.lamDF hB1 (hBAT _)
        (.lamDF hB1 (hBAT _)
          (.lamDF hB1 (hUT _)
            (.lamDF hB0 (hWpApp []) hBodyU64))))
  let M8 : VName → List Nat → boundedHierarchy8.Val := fun c us =>
    if c = vNameEvalNativeBinRc then
      dEval boundedHierarchy8 M7 (fun i => us.getD i 0) [] (vEvalBinVal ret)
    else M7 c us
  have hD8 : DEnvModel boundedHierarchy8 (kissatPrefixBud ret 8) (kissatPrefixEnv ret 8) M8 :=
    dEnvModel_addDefn_oc boundedHierarchy8 hWF7.closed hWF7.usesOnlyDeclared hD7 h1c7 hEvFr
      hEvTyH hEvValH
      (fun c us hc hok => by
        change (budAddDefn budKissat7 vNameEvalNativeBinRc (vEvalBinDf ret)
          (fun _ => True)).okConst c us at hok
        dsimp only [budAddDefn] at hok; rw [ite_eq_right hc] at hok; exact hok)
      (fun df us hd hok => by
        change df ≠ vEvalBinDf ret at hd
        change (budAddDefn budKissat7 vNameEvalNativeBinRc (vEvalBinDf ret)
          (fun _ => True)).okDefEq df us at hok
        dsimp only [budAddDefn] at hok; rw [ite_eq_right hd] at hok; exact hok)
      (fun us hl _ => by have hn := List.eq_nil_of_length_eq_zero hl; subst hn; exact hEvT7)
  have h1c8 : DOneCtorProjSem boundedHierarchy8 M8 ocKissat10 :=
    dOneCtorProjSem_mono_M boundedHierarchy8 h1c7 (fun {I0 _ _ _ _ _} h => by
      rcases h with h | h <;> (
        obtain ⟨_, _, hts, _, rfl, _⟩ := h
        simp [vStringDeclKw, vByteArrayDeclKw] at hts; subst hts)
      · exact ⟨fun us => by
            have hne : vNameString ≠ vNameEvalNativeBinRc := VName.mkStr1_ne_of_ne (by decide)
            simp [M8, hne],
          fun us => by
            have hne : vNameString.mkRec ≠ vNameEvalNativeBinRc :=
              (VName.mkStr1_ne_mkStr2 "evalNativeBinRc" "String" "rec").symm
            simp [M8, hne]⟩
      · exact ⟨fun us => by
            have hne : VName.mkStr1 "ByteArray" ≠ vNameEvalNativeBinRc :=
              VName.mkStr1_ne_of_ne (by decide)
            simp [M8, hne],
          fun us => by
            have hne : (VName.mkStr1 "ByteArray").mkRec ≠ vNameEvalNativeBinRc :=
              (VName.mkStr1_ne_mkStr2 "evalNativeBinRc" "ByteArray" "rec").symm
            simp [M8, hne]⟩)
  exact ⟨M8, hD8, h1c8⟩

private theorem dEnvModel_kissatPrefix_step9 (ret : Nat) :
    ∃ M9 : VName → List Nat → boundedHierarchy8.Val,
      DEnvModel boundedHierarchy8 (kissatPrefixBud ret 9) (kissatPrefixEnv ret 9) M9 ∧
      DOneCtorProjSem boundedHierarchy8 M9 ocKissat10 := by
  obtain ⟨M8, hD8, h1c8⟩ := dEnvModel_kissatPrefix_step8 ret
  have hWF8 := wfStd3CastB7_kissatPrefix ret 8
  have hWF9 := wfStd3CastB7_kissatPrefix ret 9
  have hBvFr : (kissatPrefixEnv ret 8).constants vNameBvSolveRc = none := by
    change (envKissat8Param _ _ _ _ ret).constants vNameBvSolveRc = none
    have h1 : vNameBvSolveRc ≠ vNameEvalNativeBinRc := VName.mkStr1_ne_of_ne (by decide)
    have h2 : vNameBvSolveRc ≠ vNameNativeBinWp.mkRec :=
      VName.mkStr1_ne_mkStr2 "bvSolveRc" "NativeBinWp" "rec"
    have h3 : vNameBvSolveRc ≠ vNameNativeBinWpCtor :=
      VName.mkStr1_ne_mkStr2 "bvSolveRc" "NativeBinWp" "mk_bv_unsat"
    have h4 : vNameBvSolveRc ≠ vNameNativeBinWp := VName.mkStr1_ne_of_ne (by decide)
    rw [envKissat8Param_const_eq, ite_eq_right h1, envKissat7Param_const_eq,
      ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
    exact envKissat6_fresh_of_root (r := "bvSolveRc") rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hBvUses := hWF9.usesOnlyDeclared.2 (vBvSolveDf kissatSymNat)
    (by change (envKissat9Param _ _ _ _ ret).defeqs _; rw [envKissat9Param_defeqs_iff]
        exact Or.inr rfl)
  have hNoBv : ∀ (e : VExpr),
      e.hasConst (fun nm => ((kissatPrefixEnv ret 9).constants nm).isNone) = false →
      e.hasConst (fun nm => nm == vNameBvSolveRc) = false →
      e.hasConst (fun nm => ((kissatPrefixEnv ret 8).constants nm).isNone) = false := by
    intro e h9 hnb; induction e with
    | bvar _ | sort _ => rfl
    | const nm _ =>
      simp only [VExpr.hasConst] at h9 hnb ⊢
      have hne : nm ≠ vNameBvSolveRc := beq_eq_false_iff_ne.mp hnb
      change ((envKissat9Param _ _ _ _ ret).constants nm).isNone = false at h9
      rw [envKissat9Param_const_eq, ite_eq_right hne] at h9; exact h9
    | app _ _ i1 i2 | lam _ _ i1 i2 | forallE _ _ i1 i2 =>
      simp only [VExpr.hasConst, Bool.or_eq_false_iff] at h9 hnb ⊢
      exact ⟨i1 h9.1 hnb.1, i2 h9.2 hnb.2⟩
  have hNatNoBv : ∀ n, (trNatLit n).hasConst (fun nm => nm == vNameBvSolveRc) = false := by
    have hz : (vNameNatZero == vNameBvSolveRc) = false :=
      beq_eq_false_iff_ne.mpr (VName.mkStr1_ne_mkStr2 "bvSolveRc" "Nat" "zero").symm
    have hs : (vNameNatSucc == vNameBvSolveRc) = false :=
      beq_eq_false_iff_ne.mpr (VName.mkStr1_ne_mkStr2 "bvSolveRc" "Nat" "succ").symm
    intro n; induction n with
    | zero => simp [trNatLit, vNatZero, VExpr.hasConst, hz]
    | succ m ihm => simp [trNatLit, vNatSucc, VExpr.hasConst, hs, ihm]
  have hSymNoBv : (vSymExpr kissatSymNat).hasConst (fun nm => nm == vNameBvSolveRc) = false := by
    have hsmk : (vNameStringMk == vNameBvSolveRc) = false :=
      beq_eq_false_iff_ne.mpr (VName.mkStr1_ne_mkStr2 "bvSolveRc" "String" "mk").symm
    simp [vSymExpr, VExpr.hasConst, hsmk, hNatNoBv]
  have hBvTyH : (vBvSolveTy kissatSymNat).hasConst
      (fun nm => ((kissatPrefixEnv ret 8).constants nm).isNone) = false :=
    hNoBv _ hBvUses.2.2 (by
      have h1 : (vNameByteArray == vNameBvSolveRc) = false :=
        beq_eq_false_iff_ne.mpr (VName.mkStr1_ne_of_ne (by decide))
      have h2 : (vNameUInt64W == vNameBvSolveRc) = false :=
        beq_eq_false_iff_ne.mpr (VName.mkStr1_ne_of_ne (by decide))
      have h3 : (vNameNativeBinWp == vNameBvSolveRc) = false :=
        beq_eq_false_iff_ne.mpr (VName.mkStr1_ne_of_ne (by decide))
      simp [vBvSolveTy, VExpr.apps, VExpr.hasConst, hSymNoBv, h1, h2, h3])
  have hBvValH : (vBvSolveVal kissatSymNat).hasConst
      (fun nm => ((kissatPrefixEnv ret 8).constants nm).isNone) = false :=
    hNoBv _ hBvUses.2.1 (by
      have h1 : (vNameByteArray == vNameBvSolveRc) = false :=
        beq_eq_false_iff_ne.mpr (VName.mkStr1_ne_of_ne (by decide))
      have h2 : (vNameUInt64W == vNameBvSolveRc) = false :=
        beq_eq_false_iff_ne.mpr (VName.mkStr1_ne_of_ne (by decide))
      have h3 : (vNameNativeBinWp == vNameBvSolveRc) = false :=
        beq_eq_false_iff_ne.mpr (VName.mkStr1_ne_of_ne (by decide))
      have h4 : (vNameEvalNativeBinRc == vNameBvSolveRc) = false :=
        beq_eq_false_iff_ne.mpr (VName.mkStr1_ne_of_ne (by decide))
      simp [vBvSolveVal, VExpr.apps, VExpr.hasConst, hSymNoBv, h1, h2, h3, h4])
  have hBvT8 : HasTypeCastB InBound8 (kissatPrefixBud ret 8) (kissatPrefixEnv ret 8)
      ocKissat10 0 (fun _ => 0) [] (vBvSolveVal kissatSymNat) (vBvSolveTy kissatSymNat) := by
    have hB10 := kissat10BudOk_param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret
    have hL6 := (kissatPrefixEnv_le_of_le ret (by decide : 6 ≤ 8) (by decide)).1
    have h6 := envKissat6_const_lookups
    have hZ8 := hL6 _ _ h6.2.2.1
    have hS8 := hL6 _ _ h6.2.2.2.1
    have hSMk8 := hL6 _ _ h6.2.2.2.2.2.1
    have hU8 := hL6 _ _ h6.2.2.2.2.2.2.1
    have hBA8 := hL6 _ _ h6.2.2.2.2.2.2.2.1
    have hWp8 : (kissatPrefixEnv ret 8).constants vNameNativeBinWp = some ⟨0, wpIndTyK⟩ :=
      (kissatPrefixEnv_le_step ret 7 (by decide)).1 _ _ (by
        change envKissat7.constants vNameNativeBinWp = some ⟨0, wpIndTyK⟩
        have h1 : vNameNativeBinWp ≠ vNameNativeBinWp.mkRec :=
          VName.mkStr1_ne_mkStr2 "NativeBinWp" "NativeBinWp" "rec"
        have h2 : vNameNativeBinWp ≠ vNameNativeBinWpCtor :=
          VName.mkStr1_ne_mkStr2 "NativeBinWp" "NativeBinWp" "mk_bv_unsat"
        rw [envKissat7, envKissat7Param_const_eq, ite_eq_right h1, ite_eq_right h2,
          ite_eq_left rfl])
    have hEv8 : (kissatPrefixEnv ret 8).constants vNameEvalNativeBinRc = some ⟨0, vEvalBinTy⟩ := by
      change (envKissat8Param _ _ _ _ ret).constants _ = _; rw [envKissat8Param_const_eq]; simp
    have hOkC : ∀ c, (kissatPrefixEnv ret 8).constants c ≠ none →
        (budKissat10Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret).okConst
          c [] → (kissatPrefixBud ret 8).okConst c [] := fun c hc hok =>
      (kissatPrefixBud_okConst_iff_10 ret 8 (by decide) hc).mpr hok
    have hC : ∀ {Γ c ty}, (kissatPrefixEnv ret 8).constants c = some ⟨0, ty⟩ →
        (kissatPrefixBud ret 8).okConst c [] →
        HasTypeCastB InBound8 (kissatPrefixBud ret 8) (kissatPrefixEnv ret 8) ocKissat10 0
          (fun _ => 0) Γ (.const c []) (ty.instL []) := fun hc hok =>
      .constDF hc rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hok
    have hNatLit : ∀ Γ (n : Nat),
        HasTypeCastB InBound8 (kissatPrefixBud ret 8) (kissatPrefixEnv ret 8) ocKissat10 0
          (fun _ => 0) Γ (trNatLit n) (.const vNameNat []) := by
      intro Γ n; induction n with
      | zero => exact hC hZ8 (hOkC _ (by rw [hZ8]; simp) hB10.hokZ)
      | succ m ihm =>
        have hsc : HasTypeCastB InBound8 (kissatPrefixBud ret 8) (kissatPrefixEnv ret 8)
            ocKissat10 0 (fun _ => 0) Γ (.const vNameNatSucc [])
            (.forallE (.const vNameNat []) (.const vNameNat [])) :=
          hC hS8 (hOkC _ (by rw [hS8]; simp) hB10.hokS)
        exact IsDefEqCastB.appDF hsc ihm
    have hSymT : ∀ Γ,
        HasTypeCastB InBound8 (kissatPrefixBud ret 8) (kissatPrefixEnv ret 8) ocKissat10 0
          (fun _ => 0) Γ (vSymExpr kissatSymNat) (.const vNameString []) := fun Γ => by
      have hsmk : HasTypeCastB InBound8 (kissatPrefixBud ret 8) (kissatPrefixEnv ret 8)
          ocKissat10 0 (fun _ => 0) Γ (.const vNameStringMk [])
          (.forallE (.const vNameNat []) (.const vNameString [])) :=
        hC hSMk8 (hOkC _ (by rw [hSMk8]; simp) hB10.hokSmk)
      exact IsDefEqCastB.appDF hsmk (hNatLit Γ kissatSymNat)
    have hBAT : ∀ Γ,
        HasTypeCastB InBound8 (kissatPrefixBud ret 8) (kissatPrefixEnv ret 8) ocKissat10 0
          (fun _ => 0) Γ (.const vNameByteArray []) (.sort (.succ .zero)) := fun _ =>
      hC hBA8 (hOkC _ (by rw [hBA8]; simp) hB10.hokBA)
    have hUT : ∀ Γ,
        HasTypeCastB InBound8 (kissatPrefixBud ret 8) (kissatPrefixEnv ret 8) ocKissat10 0
          (fun _ => 0) Γ (.const vNameUInt64W []) (.sort (.succ .zero)) := fun _ =>
      hC hU8 (hOkC _ (by rw [hU8]; simp) hB10.hokU)
    have hWp3 :
        HasTypeCastB InBound8 (kissatPrefixBud ret 8) (kissatPrefixEnv ret 8) ocKissat10 0
          (fun _ => 0)
          [.const vNameUInt64W [], .const vNameByteArray [], .const vNameByteArray []]
          (VExpr.apps (.const vNameNativeBinWp [])
            [vSymExpr kissatSymNat, .bvar 2, .bvar 1, .bvar 0]) (.sort .zero) := by
      have hw0 : HasTypeCastB InBound8 (kissatPrefixBud ret 8) (kissatPrefixEnv ret 8)
          ocKissat10 0 (fun _ => 0)
          [.const vNameUInt64W [], .const vNameByteArray [], .const vNameByteArray []]
          (.const vNameNativeBinWp []) wpIndTyK :=
        hC hWp8 (hOkC _ (by rw [hWp8]; simp) hB10.hokWp)
      have h1 := IsDefEqCastB.appDF hw0 (hSymT _)
      have h2 := IsDefEqCastB.appDF h1 (.bvar (.succ (.succ .zero)))
      have h3 := IsDefEqCastB.appDF h2 (.bvar (.succ .zero))
      have h4 := IsDefEqCastB.appDF h3 (.bvar .zero)
      exact h4
    have hBody :
        HasTypeCastB InBound8 (kissatPrefixBud ret 8) (kissatPrefixEnv ret 8) ocKissat10 0
          (fun _ => 0)
          [VExpr.apps (.const vNameNativeBinWp [])
            [vSymExpr kissatSymNat, .bvar 2, .bvar 1, .bvar 0],
           .const vNameUInt64W [], .const vNameByteArray [], .const vNameByteArray []]
          (VExpr.apps (.const vNameEvalNativeBinRc [])
            [vSymExpr kissatSymNat, .bvar 3, .bvar 2, .bvar 1, .bvar 0])
          (.const vNameUInt64W []) := by
      let Γb : List VExpr :=
        [VExpr.apps (.const vNameNativeBinWp [])
          [vSymExpr kissatSymNat, .bvar 2, .bvar 1, .bvar 0],
         .const vNameUInt64W [], .const vNameByteArray [], .const vNameByteArray []]
      have he0 : HasTypeCastB InBound8 (kissatPrefixBud ret 8) (kissatPrefixEnv ret 8)
          ocKissat10 0 (fun _ => 0) Γb (.const vNameEvalNativeBinRc []) vEvalBinTy :=
        hC hEv8 (hOkC _ (by rw [hEv8]; simp) hB10.hokEv)
      have h1 := IsDefEqCastB.appDF he0 (hSymT _)
      have h2 := IsDefEqCastB.appDF h1 (.bvar (.succ (.succ (.succ .zero))))
      have h3 := IsDefEqCastB.appDF h2 (.bvar (.succ (.succ .zero)))
      have h4 := IsDefEqCastB.appDF h3 (.bvar (.succ .zero))
      have h5 := IsDefEqCastB.appDF h4 (by
        have hb0 : IsDefEqCastB InBound8 (kissatPrefixBud ret 8) (kissatPrefixEnv ret 8)
            ocKissat10 0 (fun _ => 0) Γb (.bvar 0) (.bvar 0)
            ((VExpr.apps (.const vNameNativeBinWp [])
              [vSymExpr kissatSymNat, .bvar 2, .bvar 1, .bvar 0]).liftN 1 0) :=
          .bvar .zero
        simpa [VExpr.apps, VExpr.inst, VExpr.liftN, vSymExpr, trNatLit_liftN,
          trNatLit_inst] using hb0)
      exact h5
    have hB1 : InBound8 (VLevel.eval (fun _ => 0) (.succ .zero)) := by show 1 ≤ 8; omega
    have hB0 : InBound8 (VLevel.eval (fun _ => 0) .zero) := by show 0 ≤ 8; omega
    exact .lamDF hB1 (hBAT _) (.lamDF hB1 (hBAT _) (.lamDF hB1 (hUT _) (.lamDF hB0 hWp3 hBody)))
  let M9 : VName → List Nat → boundedHierarchy8.Val := fun c us =>
    if c = vNameBvSolveRc then
      dEval boundedHierarchy8 M8 (fun i => us.getD i 0) [] (vBvSolveVal kissatSymNat)
    else M8 c us
  have hD9 : DEnvModel boundedHierarchy8 (kissatPrefixBud ret 9) (kissatPrefixEnv ret 9) M9 :=
    dEnvModel_addDefn_oc boundedHierarchy8 hWF8.closed hWF8.usesOnlyDeclared hD8 h1c8 hBvFr
      hBvTyH hBvValH
      (fun c us hc hok => by
        change (budAddDefn (kissatPrefixBud ret 8) vNameBvSolveRc (vBvSolveDf kissatSymNat)
          (fun _ => True)).okConst c us at hok
        dsimp only [budAddDefn] at hok; rw [ite_eq_right hc] at hok; exact hok)
      (fun df us hd hok => by
        change df ≠ vBvSolveDf kissatSymNat at hd
        change (budAddDefn (kissatPrefixBud ret 8) vNameBvSolveRc (vBvSolveDf kissatSymNat)
          (fun _ => True)).okDefEq df us at hok
        dsimp only [budAddDefn] at hok; rw [ite_eq_right hd] at hok; exact hok)
      (fun us hl _ => by have hn := List.eq_nil_of_length_eq_zero hl; subst hn; exact hBvT8)
  have h1c9 : DOneCtorProjSem boundedHierarchy8 M9 ocKissat10 :=
    dOneCtorProjSem_mono_M boundedHierarchy8 h1c8 (fun {I0 _ _ _ _ _} h => by
      rcases h with h | h <;> (
        obtain ⟨_, _, hts, _, rfl, _⟩ := h
        simp [vStringDeclKw, vByteArrayDeclKw] at hts; subst hts)
      · exact ⟨fun us => by
            have hne : vNameString ≠ vNameBvSolveRc := VName.mkStr1_ne_of_ne (by decide)
            simp [M9, hne],
          fun us => by
            have hne : vNameString.mkRec ≠ vNameBvSolveRc :=
              (VName.mkStr1_ne_mkStr2 "bvSolveRc" "String" "rec").symm
            simp [M9, hne]⟩
      · exact ⟨fun us => by
            have hne : VName.mkStr1 "ByteArray" ≠ vNameBvSolveRc :=
              VName.mkStr1_ne_of_ne (by decide)
            simp [M9, hne],
          fun us => by
            have hne : (VName.mkStr1 "ByteArray").mkRec ≠ vNameBvSolveRc :=
              (VName.mkStr1_ne_mkStr2 "bvSolveRc" "ByteArray" "rec").symm
            simp [M9, hne]⟩)
  exact ⟨M9, hD9, h1c9⟩

private theorem dEnvModel_kissatPrefix_step10 (ret : Nat) :
    ∃ M10 : VName → List Nat → boundedHierarchy8.Val,
      DEnvModel boundedHierarchy8 (kissatPrefixBud ret 10) (kissatPrefixEnv ret 10) M10 ∧
      DOneCtorProjSem boundedHierarchy8 M10 ocKissat10 := by
  obtain ⟨M9, hD9, h1c9⟩ := dEnvModel_kissatPrefix_step9 ret
  have hWF9 := wfStd3CastB7_kissatPrefix ret 9
  have hOkFr : (kissatPrefixEnv ret 9).constants vNameKissatUnsatOk = none := by
    change (envKissat9Param _ _ _ _ ret).constants vNameKissatUnsatOk = none
    have h1 : vNameKissatUnsatOk ≠ vNameBvSolveRc := VName.mkStr1_ne_of_ne (by decide)
    have h2 : vNameKissatUnsatOk ≠ vNameEvalNativeBinRc := VName.mkStr1_ne_of_ne (by decide)
    have h3 : vNameKissatUnsatOk ≠ vNameNativeBinWp.mkRec :=
      VName.mkStr1_ne_mkStr2 "kissat_unsat_ok" "NativeBinWp" "rec"
    have h4 : vNameKissatUnsatOk ≠ vNameNativeBinWpCtor :=
      VName.mkStr1_ne_mkStr2 "kissat_unsat_ok" "NativeBinWp" "mk_bv_unsat"
    have h5 : vNameKissatUnsatOk ≠ vNameNativeBinWp := VName.mkStr1_ne_of_ne (by decide)
    rw [envKissat9Param_const_eq, ite_eq_right h1, envKissat8Param_const_eq, ite_eq_right h2,
      envKissat7Param_const_eq, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]
    exact envKissat6_fresh_of_root (r := "kissat_unsat_ok") rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hTy9 : (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap
      ret).hasConst (fun nm => ((kissatPrefixEnv ret 9).constants nm).isNone) = false := by
    have h10 : (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret).hasConst
        (fun nm => ((kissatPrefixEnv ret 10).constants nm).isNone) = false :=
      (wfStd3CastB7_kissatPrefix ret 10).usesOnlyDeclared.1 vNameKissatUnsatOk
        ⟨0, vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret⟩
        (by change (envKissat10Param _ _ _ _ ret ret).constants vNameKissatUnsatOk = some _
            rw [envKissat10Param_const_eq]; simp)
    have hNatNo : ∀ n, (trNatLit n).hasConst
        (fun nm => nm == vNameKissatUnsatOk) = false := by
      have hz : (vNameNatZero == vNameKissatUnsatOk) = false :=
        beq_eq_false_iff_ne.mpr (VName.mkStr1_ne_mkStr2 "kissat_unsat_ok" "Nat" "zero").symm
      have hs : (vNameNatSucc == vNameKissatUnsatOk) = false :=
        beq_eq_false_iff_ne.mpr (VName.mkStr1_ne_mkStr2 "kissat_unsat_ok" "Nat" "succ").symm
      intro n; induction n with
      | zero => simp [trNatLit, vNatZero, VExpr.hasConst, hz]
      | succ m ihm => simp [trNatLit, vNatSucc, VExpr.hasConst, hs, ihm]
    have hNoOk : (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap
        ret).hasConst (fun nm => nm == vNameKissatUnsatOk) = false := by
      have h1 : (vNameEq == vNameKissatUnsatOk) = false :=
        beq_eq_false_iff_ne.mpr (VName.mkStr1_ne_of_ne (by decide))
      have h2 : (vNameUInt64W == vNameKissatUnsatOk) = false :=
        beq_eq_false_iff_ne.mpr (VName.mkStr1_ne_of_ne (by decide))
      have h3 : (vNameEvalNativeBinRc == vNameKissatUnsatOk) = false :=
        beq_eq_false_iff_ne.mpr (VName.mkStr1_ne_of_ne (by decide))
      have h4 : (vNameStringMk == vNameKissatUnsatOk) = false :=
        beq_eq_false_iff_ne.mpr (VName.mkStr1_ne_mkStr2 "kissat_unsat_ok" "String" "mk").symm
      have h5 : (vNameByteArrayMk == vNameKissatUnsatOk) = false :=
        beq_eq_false_iff_ne.mpr (VName.mkStr1_ne_mkStr2 "kissat_unsat_ok" "ByteArray" "mk").symm
      have h6 : (vNameNativeBinWpCtor == vNameKissatUnsatOk) = false :=
        beq_eq_false_iff_ne.mpr
          (VName.mkStr1_ne_mkStr2 "kissat_unsat_ok" "NativeBinWp" "mk_bv_unsat").symm
      simp [vThmTy, VExpr.apps, vSymExpr, vBAExpr, VExpr.hasConst, hNatNo, h1, h2, h3, h4, h5, h6]
    revert h10 hNoOk
    generalize vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret = e
    intro h10 hNoOk; induction e with
    | bvar _ | sort _ => rfl
    | const nm _ =>
      simp only [VExpr.hasConst] at h10 hNoOk ⊢
      have hne : nm ≠ vNameKissatUnsatOk := beq_eq_false_iff_ne.mp hNoOk
      change ((envKissat10Param _ _ _ _ ret ret).constants nm).isNone = false at h10
      rw [envKissat10Param_const_eq, ite_eq_right hne] at h10; exact h10
    | app _ _ i1 i2 | lam _ _ i1 i2 | forallE _ _ i1 i2 =>
      simp only [VExpr.hasConst, Bool.or_eq_false_iff] at h10 hNoOk ⊢
      exact ⟨i1 h10.1 hNoOk.1, i2 h10.2 hNoOk.2⟩
  have hD10 := dEnvModel_addConst_fresh boundedHierarchy8 hWF9.usesOnlyDeclared hD9 hOkFr
    (ci := ⟨0, vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret⟩)
    (bud' := kissatPrefixBud ret 10) hTy9
    (fun c us hc hok => by
      change (budAddConst (kissatPrefixBud ret 9) vNameKissatUnsatOk
        (fun _ => True)).okConst c us at hok
      dsimp only [budAddConst] at hok; rw [ite_eq_right hc] at hok; exact hok)
    (fun _ _ h => h)
  let M10 : VName → List Nat → boundedHierarchy8.Val := fun c us =>
    if c = vNameKissatUnsatOk then
      effPt boundedHierarchy8 (dEval boundedHierarchy8 M9 (fun i => us.getD i 0) []
        (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret))
    else M9 c us
  have h1c10 : DOneCtorProjSem boundedHierarchy8 M10 ocKissat10 :=
    dOneCtorProjSem_mono_M boundedHierarchy8 h1c9 (fun {I0 _ _ _ _ _} h => by
      rcases h with h | h <;> (
        obtain ⟨_, _, hts, _, rfl, _⟩ := h
        simp [vStringDeclKw, vByteArrayDeclKw] at hts; subst hts)
      · exact ⟨fun us => by
            have hne : vNameString ≠ vNameKissatUnsatOk := VName.mkStr1_ne_of_ne (by decide)
            simp [M10, hne],
          fun us => by
            have hne : vNameString.mkRec ≠ vNameKissatUnsatOk :=
              (VName.mkStr1_ne_mkStr2 "kissat_unsat_ok" "String" "rec").symm
            simp [M10, hne]⟩
      · exact ⟨fun us => by
            have hne : VName.mkStr1 "ByteArray" ≠ vNameKissatUnsatOk :=
              VName.mkStr1_ne_of_ne (by decide)
            simp [M10, hne],
          fun us => by
            have hne : (VName.mkStr1 "ByteArray").mkRec ≠ vNameKissatUnsatOk :=
              (VName.mkStr1_ne_mkStr2 "kissat_unsat_ok" "ByteArray" "rec").symm
            simp [M10, hne]⟩)
  exact ⟨M10, hD10, h1c10⟩

/-- Exact `DEnvModel boundedHierarchy8` + `DOneCtorProjSem` across ALL 11 prefixes `k = 0..10`
for ANY `ret : Nat` (zero big-nat unfolding!). -/
theorem dEnvModel_kissatPrefix (ret k : Nat) (hk : k ≤ 10) :
    ∃ M : VName → List Nat → boundedHierarchy8.Val,
      DEnvModel boundedHierarchy8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k) M ∧
      DOneCtorProjSem boundedHierarchy8 M (kissatPrefixOc k) := by
  by_cases hk6 : k ≤ 6
  · exact dEnvModel_kissatPrefix_le6 ret k hk6
  · match k with
    | 7 => exact dEnvModel_kissatPrefix_step7 ret
    | 8 => exact dEnvModel_kissatPrefix_step8 ret
    | 9 => exact dEnvModel_kissatPrefix_step9 ret
    | 10 => exact dEnvModel_kissatPrefix_step10 ret
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 11 => omega

end

/-! ## 2. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 trEnvCastB7_kissatPrefix
#assert_std3 envFreshAligned_kissatPrefix
#assert_std3 stdNatPreludeOk_kissatPrefix
#assert_std3 kissatPrefix_consistent
#assert_std3 obstruct_sfMetaIndState7_kissatPrefix_ge3
#assert_std3 dEnvModel_kissatPrefix

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsMeta
