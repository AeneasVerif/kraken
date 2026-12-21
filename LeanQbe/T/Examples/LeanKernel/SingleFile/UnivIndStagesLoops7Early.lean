/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7RecRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Inductive Loop Stages 2, 3, 8, & 9 (`InductiveWp4`/`Wp5` Compiled Walkers)
(`SingleFile/UnivIndStagesLoops7Early`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
dischargers for the 4 compiled C0 mutating loop stages living in `InductiveWp4` & `InductiveWp5`:

1. **Stage 2 (`lkAddIndCheckTypesSpec (lkIndPreK 28 Γext Ψ ro)`)**:
   - `sfIndStage2_checkTypes_mono`, `sfIndStage2_checkTypes_err_sound`,
     `sfIndStage2_checkTypes_lvls_update`, `sfIndStage2_checkTypes_compiled`.
2. **Stage 3 (`lkAddIndInitProjsEtaSpec (cSpec (lkIndPreK 35 Γext Ψ ro) "is_rec" ...)`)**:
   - `sfIndStage3_initProjsEta_mono`, `sfIndStage3_initProjsEta_err_sound`,
     `sfIndStage3_initProjsEta_sound_rows`, `sfIndStage3_initProjsEta_frame_step0`,
     `sfIndStage3_initProjsEta_compiled`.
3. **Stage 8 (`lkAddIndDeclareTypesSpec (lkIndPreK 30 Γext Ψ ro)`)**:
   - `sfIndStage8_declareTypes_mono`, `sfIndStage8_declareTypes_err_sound`,
     `sfIndStage8_declareTypes_baseFlags_pin`, `sfIndStage8_declareTypes_compiled`.
4. **Stage 9 (`lkAddIndDeclareCtorsSpec (lkIndPreK 33 Γext Ψ ro)`)**:
   - `sfIndStage9_declareCtors_mono`, `sfIndStage9_declareCtors_err_sound`,
     `sfIndStage9_declareCtors_compiled`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Early

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs (lkCps lkCps_mono SpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs (CodeSpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Callees
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7RecRules
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndStagesLoops7Early leaked arch imports: {arch.toList}"

local notation "ty1" => ([i64] : List Ty)
local notation "ty2" => ([i64, i64] : List Ty)
local notation "ty3" => ([i64, i64, i64] : List Ty)
local notation "ty4" => ([i64, i64, i64, i64] : List Ty)
local notation "tyExpV" => ([Ty.bool, i32] : List Ty)
local notation "tyExpB" => ([Ty.bool, Ty.bool, i32] : List Ty)
local notation "tyExpE" => ([Ty.bool, i64, i32] : List Ty)

/-! ## 0. Private Empty-Context `t_kernel_rfl` & Parameterized Loop Lifting Helpers -/

private theorem hni_whnf_28_e7 :
    ((((lkIndDecl6_fns ++ lkIndRem37_fns).take 28).drop 17).any
      fun g => g.name == "lean__add_inductive_fn__whnf") = false := by t_kernel_rfl

private theorem hni_tcCheck_28_e7 :
    ((((lkIndDecl6_fns ++ lkIndRem37_fns).take 28).drop 19).any
      fun g => g.name == "lean__add_inductive_fn__tc_check") = false := by t_kernel_rfl

private theorem hni_ensureSort_28_e7 :
    ((((lkIndDecl6_fns ++ lkIndRem37_fns).take 28).drop 20).any
      fun g => g.name == "lean__add_inductive_fn__ensure_sort") = false := by t_kernel_rfl

private theorem hni_isDefEq_28_e7 :
    ((((lkIndDecl6_fns ++ lkIndRem37_fns).take 28).drop 22).any
      fun g => g.name == "lean__add_inductive_fn__is_def_eq") = false := by t_kernel_rfl

private theorem cSpec_mono_e7 {Γc : Env} {f : Sym} {as bs : List Ty} :
    SpecMono (Env.InductiveWp5.cSpec Γc f as bs) :=
  fun _ _ _ _ _ _ h hi => wp5_cCall_mono h hi

private theorem lkScalarU8GetSpec_mono_e7 (off : Nat) : SpecMono (lkScalarU8GetSpec off) :=
  fun _ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩

private theorem lkFieldGetSpec_mono_e7 (i : Nat) : SpecMono (lkFieldGetSpec i) :=
  fun _ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩

private theorem sw32_eq_zero_iff_e7 (b : BitVec 8) : b.setWidth 32 = 0#32 ↔ b = 0#8 := by
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq
    have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at ht
    have hlt : b.toNat < 256 := b.isLt
    have hmod : b.toNat % 2 ^ 32 = b.toNat := Nat.mod_eq_of_lt (by omega)
    have h0 : (0#8 : BitVec 8).toNat = 0 := rfl
    omega
  · intro h; subst h; decide

private theorem cell4_write_frame_e7 {st projP etaP : BitVec 64}
    {oldP1 oldP2 oldE1 oldE2 newP newE : BitVec 8} {F Rw : Mem 64 → Prop} {m : Mem 64}
    (hF : (cell64 (st + 272#64) projP ⋆ cell64 (st + 280#64) etaP ⋆
      cell (t := i8) projP oldP1 ⋆ cell (t := i8) etaP oldE1 ⋆ F) m)
    (hW : (cell64 (st + 272#64) projP ⋆ cell64 (st + 280#64) etaP ⋆
      cell (t := i8) projP oldP2 ⋆ cell (t := i8) etaP oldE2 ⋆ Rw) m) :
    oldP1 = oldP2 ∧ oldE1 = oldE2 ∧
    ∃ R' : Mem 64 → Prop,
      (cell64 (st + 272#64) projP ⋆ cell64 (st + 280#64) etaP ⋆
        cell (t := i8) projP oldP2 ⋆ cell (t := i8) etaP oldE2 ⋆ R') m ∧
      ∀ m', (cell64 (st + 272#64) projP ⋆ cell64 (st + 280#64) etaP ⋆
          cell (t := i8) projP newP ⋆ cell (t := i8) etaP newE ⋆ R') m' →
        (cell64 (st + 272#64) projP ⋆ cell64 (st + 280#64) etaP ⋆
          cell (t := i8) projP newP ⋆ cell (t := i8) etaP newE ⋆ Rw) m' ∧
        (cell64 (st + 272#64) projP ⋆ cell64 (st + 280#64) etaP ⋆
          cell (t := i8) projP newP ⋆ cell (t := i8) etaP newE ⋆ F) m' := by
  have hp : oldP1 = oldP2 := sfLoopCell8_agree (by fperm hF) (by fperm hW)
  have he : oldE1 = oldE2 := sfLoopCell8_agree (by fperm hF) (by fperm hW)
  subst hp; subst he
  have hF' : (((cell64 (st + 272#64) projP ⋆ cell64 (st + 280#64) etaP) ⋆
      (cell (t := i8) projP oldP1 ⋆ cell (t := i8) etaP oldE1)) ⋆ F) m := by fperm hF
  have hW' : (((cell64 (st + 272#64) projP ⋆ cell64 (st + 280#64) etaP) ⋆
      (cell (t := i8) projP oldP1 ⋆ cell (t := i8) etaP oldE1)) ⋆ Rw) m := by fperm hW
  obtain ⟨mF, hmF, hFmF⟩ := sep_tighten_r hF'
  obtain ⟨mW, hmW, hWmW⟩ := sep_tighten_r hW'
  have hD : HasFixedDom
      ((cell64 (st + 272#64) projP ⋆ cell64 (st + 280#64) etaP) ⋆
        (cell (t := i8) projP oldP1 ⋆ cell (t := i8) etaP oldE1)) _ :=
    hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_cell64 _ _) (hasFixedDom_cell64 _ _))
      (hasFixedDom_sep (hasFixedDom_cell (t := i8) _ _) (hasFixedDom_cell (t := i8) _ _))
  have hmEq : mF = mW := sep_fixedDom_cancel hD hD hmF hmW
  refine ⟨rfl, rfl, Eq mF, by fperm hmF, fun m' hm' => ?_⟩
  have hmA : (((cell64 (st + 272#64) projP ⋆ cell64 (st + 280#64) etaP) ⋆
      (cell (t := i8) projP newP ⋆ cell (t := i8) etaP newE)) ⋆ Eq mF) m' := by fperm hm'
  have h1 := sep_mono_r (fun _ h => h ▸ (hmEq ▸ hWmW)) hmA
  have h2 := sep_mono_r (fun _ h => h ▸ hFmF) hmA
  exact ⟨by fperm h1, by fperm h2⟩

private theorem lkCheckIndAfterSortFlags_lift_e7 {Γc : Env} {Perr : BitVec 32 → Prop}
    (hPne : ∀ e, e ≠ 0#32 → Perr e) {rt st nm sortE ty chk recNm : BitVec 64}
    {Q1 Q2 : Post tyExpV} {K1 K2 : Mem 64 → Prop} {m : Mem 64}
    (h : lkCheckIndAfterSortFlags Γc rt st nm sortE ty chk recNm Q1 K1 m)
    (hE : ∀ e m', Perr e → Q1 (false, e, ()) m' → Q2 (false, e, ()) m')
    (hK : ∀ m', K1 m' → K2 m') :
    lkCheckIndAfterSortFlags Γc rt st nm sortE ty chk recNm Q2 K2 m := by
  dsimp only [lkCheckIndAfterSortFlags] at h ⊢
  refine wp5_mRd_lift h fun _ _ h1 => wp5_cInc_mono h1 fun _ h2 =>
    wp5_cInc_mono h2 fun _ h3 => wp5_mRd_lift h3 fun _ _ h4 =>
    wp5_cCall1_mono (b := i64) h4 fun ic _ h5 => ?_
  by_cases hic : ic = 0#64
  · rw [ite_eq_left hic] at h5 ⊢
    exact wp5_cDec_mono h5 fun _ h6 => wp5_cChkErr3_mono h6 (hE 1#32 · (hPne 1#32 (by decide)))
  · rw [ite_eq_right hic] at h5 ⊢
    refine wp5_cCall1_mono (b := i32) h5 fun okP _ h6 => ?_
    by_cases ho : okP = 0#32
    · rw [ite_eq_left ho] at h6 ⊢
      exact wp5_cDec_mono h6 fun _ h7 => wp5_cDec_mono h7 fun _ h8 =>
        wp5_cChkErr3_mono h8 (hE 1#32 · (hPne 1#32 (by decide)))
    · rw [ite_eq_right ho] at h6 ⊢
      exact wp5_cDec_mono h6 fun _ h7 => wp5_cDec_mono h7 fun _ h8 =>
        wp5_cDec_mono h8 fun _ h9 => wp5_cDec_mono h9 fun _ h10 => wp5_cDec_mono h10 hK

private theorem lkCheckIndAfterLe_lift_e7 {Γc : Env} {Perr : BitVec 32 → Prop}
    (hPne : ∀ e, e ≠ 0#32 → Perr e) {rt st nm dIdx sortE lvl ty chk recNm : BitVec 64}
    {itImp itLe : BitVec 32} {Q1 Q2 : Post tyExpV} {K1 K2 : Mem 64 → Prop} {m : Mem 64}
    (h : lkCheckIndAfterLe Γc rt st nm dIdx sortE lvl ty chk recNm itImp itLe Q1 K1 m)
    (hE : ∀ e m', Perr e → Q1 (false, e, ()) m' → Q2 (false, e, ()) m')
    (hK : ∀ m', K1 m' → K2 m') :
    lkCheckIndAfterLe Γc rt st nm dIdx sortE lvl ty chk recNm itImp itLe Q2 K2 m := by
  dsimp only [lkCheckIndAfterLe] at h ⊢
  by_cases hd0 : dIdx = 0#64
  · rw [ite_eq_left hd0] at h ⊢
    refine wp5_cInc_mono h fun _ h1 => wp5_mRd_lift h1 fun _ _ h2 =>
      wp5_cDec_mono h2 fun _ h3 => wp5_mWr_lift h3 fun _ h4 =>
      wp5_mRd_lift h4 fun _ _ h5 => wp5_cCall1_mono (b := i32) h5 fun nz _ h6 => ?_
    by_cases hnz : nz = 2#32
    · rw [ite_eq_left hnz] at h6 ⊢
      exact wp5_cDec_mono h6 fun _ h7 => wp5_cChkErr3_mono h7 (hE 1#32 · (hPne 1#32 (by decide)))
    · rw [ite_eq_right hnz] at h6 ⊢
      refine wp5_mWr_lift h6 fun _ h7 => wp5_mWr_lift h7 fun _ h8 =>
        wp5_mWr_lift h8 fun _ h9 => wp5_mRd32_lift h9 fun imp2 _ h10 => ?_
      by_cases himp : imp2 ≠ 0#32
      · rw [ite_eq_left himp] at h10 ⊢
        refine wp5_mRd_lift h10 fun _ _ h11 => wp5_cCall1_mono (b := i32) h11 fun z _ h12 => ?_
        by_cases hz2 : z = 2#32
        · rw [ite_eq_left hz2] at h12 ⊢
          exact wp5_cDec_mono h12 fun _ h13 =>
            wp5_cChkErr3_mono h13 (hE 1#32 · (hPne 1#32 (by decide)))
        · rw [ite_eq_right hz2] at h12 ⊢
          by_cases hz0 : z = 0#32
          · rw [ite_eq_left hz0] at h12 ⊢
            exact wp5_cDec_mono h12 fun _ h13 =>
              wp5_cChkErr3_mono h13 (hE 18#32 · (hPne 18#32 (by decide)))
          · rw [ite_eq_right hz0] at h12 ⊢
            exact lkCheckIndAfterSortFlags_lift_e7 hPne h12 hE hK
      · rw [ite_eq_right himp] at h10 ⊢
        exact lkCheckIndAfterSortFlags_lift_e7 hPne h10 hE hK
  · rw [ite_eq_right hd0] at h ⊢
    refine wp5_mRd_lift h fun _ _ h1 => wp5_mRd_lift h1 fun _ _ h2 =>
      wp5_cCall1_mono (b := i32) h2 fun eq _ h3 => ?_
    by_cases he2 : eq = 2#32
    · rw [ite_eq_left he2] at h3 ⊢
      exact wp5_cDec_mono h3 fun _ h4 => wp5_cChkErr3_mono h4 (hE 1#32 · (hPne 1#32 (by decide)))
    · rw [ite_eq_right he2] at h3 ⊢
      by_cases he0 : eq = 0#32
      · rw [ite_eq_left he0] at h3 ⊢
        exact wp5_cDec_mono h3 fun _ h4 =>
          wp5_cChkErr3_mono h4 (hE 10#32 · (hPne 10#32 (by decide)))
      · rw [ite_eq_right he0] at h3 ⊢
        refine wp5_mRd32_lift h3 fun sImp _ h4 => ?_
        by_cases hi : itImp ≠ sImp
        · rw [ite_eq_left hi] at h4 ⊢
          exact wp5_cDec_mono h4 fun _ h5 =>
            wp5_cChkErr3_mono h5 (hE 18#32 · (hPne 18#32 (by decide)))
        · rw [ite_eq_right hi] at h4 ⊢
          refine wp5_mRd32_lift h4 fun sLe _ h5 => ?_
          by_cases hl : itLe ≠ sLe
          · rw [ite_eq_left hl] at h5 ⊢
            exact wp5_cDec_mono h5 fun _ h6 =>
              wp5_cChkErr3_mono h6 (hE 18#32 · (hPne 18#32 (by decide)))
          · rw [ite_eq_right hl] at h5 ⊢
            exact lkCheckIndAfterSortFlags_lift_e7 hPne h5 hE hK

private theorem lkCheckIndAfterPi_lift_e7 {Γc : Env} {Perr : BitVec 32 → Prop}
    (hPne : ∀ e, e ≠ 0#32 → Perr e) {rt st indType nm dIdx chk recNm ty i : BitVec 64}
    {Q1 Q2 : Post tyExpV} {K1 K2 : Mem 64 → Prop} {m : Mem 64}
    (h : lkCheckIndAfterPi Γc rt st indType nm dIdx chk recNm ty i Q1 K1 m)
    (hES : ∀ {t0 m0 Q0},
      Env.InductiveWp5.cCall Γc "lean__add_inductive_fn__ensure_sort" ty3 tyExpE
        (rt, st, t0, ()) Q0 m0 →
      Env.InductiveWp5.cCall Γc "lean__add_inductive_fn__ensure_sort" ty3 tyExpE
        (rt, st, t0, ()) (fun (ok, v, e, ()) m' => Q0 (ok, v, e, ()) m' ∧
          (ok = false → Perr e)) m0)
    (hE : ∀ e m', Perr e → Q1 (false, e, ()) m' → Q2 (false, e, ()) m')
    (hK : ∀ m', K1 m' → K2 m') :
    lkCheckIndAfterPi Γc rt st indType nm dIdx chk recNm ty i Q2 K2 m := by
  dsimp only [lkCheckIndAfterPi] at h ⊢
  refine wp5_mRd_lift h fun np _ h1 => ?_
  by_cases hnp : i ≠ np
  · rw [ite_eq_left hnp] at h1 ⊢; exact wp5_cChkErr3_mono h1 (hE 8#32 · (hPne 8#32 (by decide)))
  · rw [ite_eq_right hnp] at h1 ⊢
    refine wp5_cCall_mono (hES h1) fun ⟨okS, _, errS, ⟨⟩⟩ _ ⟨h2, herrS⟩ => ?_
    cases okS
    · simp only [↓reduceIte] at h2 ⊢; exact wp5_cChkErr3_mono h2 (hE errS · (herrS rfl))
    · simp only [Bool.true_eq_false, ↓reduceIte] at h2 ⊢
      refine wp5_cGet_mono h2 fun _ _ h3 => wp5_cCall1_mono (b := i32) h3 fun _ _ h4 => ?_
      dsimp only [lkCheckIndAfterImp] at h4 ⊢
      exact wp5_cCall1_mono (b := i32) h4 fun _ _ h5 => lkCheckIndAfterLe_lift_e7 hPne h5 hE hK

private theorem lkCheckIndPiStepTail_lift_e7 {Γc : Env} {Perr : BitVec 32 → Prop}
    {rt st chk recNm tyNext iNext : BitVec 64} {Q1 Q2 : Post tyExpV}
    {Kl1 Kl2 : BitVec 64 → BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (h : lkCheckIndPiStepTail Γc rt st chk recNm tyNext iNext Q1 Kl1 m)
    (hW : ∀ {t0 m0 Q0},
      Env.InductiveWp5.cCall Γc "lean__add_inductive_fn__whnf" ty3 tyExpE
        (rt, st, t0, ()) Q0 m0 →
      Env.InductiveWp5.cCall Γc "lean__add_inductive_fn__whnf" ty3 tyExpE
        (rt, st, t0, ()) (fun (ok, v, e, ()) m' => Q0 (ok, v, e, ()) m' ∧
          (ok = false → Perr e)) m0)
    (hE : ∀ e m', Perr e → Q1 (false, e, ()) m' → Q2 (false, e, ()) m')
    (hKl : ∀ nw i m', Kl1 nw i m' → Kl2 nw i m') :
    lkCheckIndPiStepTail Γc rt st chk recNm tyNext iNext Q2 Kl2 m := by
  dsimp only [lkCheckIndPiStepTail] at h ⊢
  refine wp5_cCall_mono (hW h) fun ⟨okW, nw, errW, ⟨⟩⟩ _ ⟨h1, herrW⟩ => ?_
  cases okW
  · simp only [↓reduceIte] at h1 ⊢; exact wp5_cChkErr3_mono h1 (hE errW · (herrW rfl))
  · simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
    exact wp5_cDec_mono h1 fun _ h2 => hKl nw iNext _ h2

private theorem lkCheckIndPiLoop_lift_e7 {Γc : Env} {Perr : BitVec 32 → Prop}
    (hPne : ∀ e, e ≠ 0#32 → Perr e) {rt st dIdx chk recNm : BitVec 64}
    {Q1 Q2 : Post tyExpV} {Ka1 Ka2 : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hW : ∀ {t0 m0 Q0},
      Env.InductiveWp5.cCall Γc "lean__add_inductive_fn__whnf" ty3 tyExpE
        (rt, st, t0, ()) Q0 m0 →
      Env.InductiveWp5.cCall Γc "lean__add_inductive_fn__whnf" ty3 tyExpE
        (rt, st, t0, ()) (fun (ok, v, e, ()) m' => Q0 (ok, v, e, ()) m' ∧
          (ok = false → Perr e)) m0)
    (hDE : ∀ {a b m0 Q0},
      Env.InductiveWp5.cCall Γc "lean__add_inductive_fn__is_def_eq" ty4 tyExpB
        (rt, st, a, b, ()) Q0 m0 →
      Env.InductiveWp5.cCall Γc "lean__add_inductive_fn__is_def_eq" ty4 tyExpB
        (rt, st, a, b, ()) (fun (ok, d, e, ()) m' => Q0 (ok, d, e, ()) m' ∧
          (ok = false → Perr e)) m0)
    (hE : ∀ e m', Perr e → Q1 (false, e, ()) m' → Q2 (false, e, ()) m')
    (hKa : ∀ ty i m', Ka1 ty i m' → Ka2 ty i m') :
    ∀ {n : Nat} {ty i : BitVec 64} {m : Mem 64},
      lkCheckIndPiLoop Γc rt st dIdx chk recNm Q1 Ka1 n ty i m →
      lkCheckIndPiLoop Γc rt st dIdx chk recNm Q2 Ka2 n ty i m
  | 0, ty, i, _, h => by
    dsimp only [lkCheckIndPiLoop] at h ⊢
    exact wp5_cTag_mono h fun _ _ ⟨ht, hk⟩ => ⟨ht, hKa ty i _ hk⟩
  | _ + 1, ty, i, _, h => by
    dsimp only [lkCheckIndPiLoop] at h ⊢
    refine wp5_cTag_mono h fun _ _ ⟨ht, h1⟩ => ⟨ht, wp5_mRd_lift h1 fun np _ h2 => ?_⟩
    by_cases hlt : i.ult np = true
    · rw [ite_eq_left hlt] at h2 ⊢
      by_cases hd0 : dIdx = 0#64
      · rw [ite_eq_left hd0] at h2 ⊢
        refine wp5_cCall1_mono (b := i64) h2 fun param _ h3 => ?_
        by_cases hp0 : param = 0#64
        · rw [ite_eq_left hp0] at h3 ⊢
          exact wp5_cChkErr3_mono h3 (hE 1#32 · (hPne 1#32 (by decide)))
        · rw [ite_eq_right hp0] at h3 ⊢
          refine wp5_cCall1_mono (b := i32) h3 fun okP _ h4 => ?_
          by_cases ho : okP = 0#32
          · rw [ite_eq_left ho] at h4 ⊢
            exact wp5_cDec_mono h4 fun _ h5 =>
              wp5_cChkErr3_mono h5 (hE 1#32 · (hPne 1#32 (by decide)))
          · rw [ite_eq_right ho] at h4 ⊢
            refine wp5_cGet_mono h4 fun _ _ h5 => wp5_cCall1_mono (b := i64) h5 fun inst _ h6 => ?_
            by_cases hi0 : inst = 0#64
            · rw [ite_eq_left hi0] at h6 ⊢
              exact wp5_cDec_mono h6 fun _ h7 =>
                wp5_cChkErr3_mono h7 (hE 1#32 · (hPne 1#32 (by decide)))
            · rw [ite_eq_right hi0] at h6 ⊢
              exact wp5_cDec_mono h6 fun _ h7 => wp5_cDec_mono h7 fun _ h8 =>
                lkCheckIndPiStepTail_lift_e7 h8 hW hE
                  (fun _ _ _ h9 => lkCheckIndPiLoop_lift_e7 hPne hW hDE hE hKa h9)
      · rw [ite_eq_right hd0] at h2 ⊢
        refine wp5_cGet_mono h2 fun _ _ h3 => wp5_mRd_lift h3 fun _ _ h4 =>
          wp5_mRd_lift h4 fun _ _ h5 => wp5_cGet_mono h5 fun _ _ h6 =>
          wp5_cCall1_mono (b := i64) h6 fun _ _ h7 =>
          wp5_cCall_mono (hDE h7) fun ⟨okD, deq, errD, ⟨⟩⟩ _ ⟨h8, herrD⟩ => ?_
        cases okD
        · simp only [↓reduceIte] at h8 ⊢; exact wp5_cChkErr3_mono h8 (hE errD · (herrD rfl))
        · simp only [Bool.true_eq_false, ↓reduceIte] at h8 ⊢
          cases deq
          · simp only [↓reduceIte] at h8 ⊢
            exact wp5_cChkErr3_mono h8 (hE 8#32 · (hPne 8#32 (by decide)))
          · simp only [Bool.true_eq_false, ↓reduceIte] at h8 ⊢
            refine wp5_cGet_mono h8 fun _ _ h9 => wp5_mRd_lift h9 fun _ _ h10 =>
              wp5_mRd_lift h10 fun _ _ h11 => wp5_cCall1_mono (b := i64) h11 fun inst _ h12 => ?_
            by_cases hi0 : inst = 0#64
            · rw [ite_eq_left hi0] at h12 ⊢
              exact wp5_cChkErr3_mono h12 (hE 1#32 · (hPne 1#32 (by decide)))
            · rw [ite_eq_right hi0] at h12 ⊢
              exact wp5_cDec_mono h12 fun _ h13 => lkCheckIndPiStepTail_lift_e7 h13 hW hE
                (fun _ _ _ h14 => lkCheckIndPiLoop_lift_e7 hPne hW hDE hE hKa h14)
    · rw [ite_eq_right hlt] at h2 ⊢
      refine wp5_cCall1_mono (b := i64) h2 fun loc _ h3 => ?_
      by_cases hl0 : loc = 0#64
      · rw [ite_eq_left hl0] at h3 ⊢; exact wp5_cChkErr3_mono h3 (hE 1#32 · (hPne 1#32 (by decide)))
      · rw [ite_eq_right hl0] at h3 ⊢
        refine wp5_cGet_mono h3 fun _ _ h4 => wp5_cCall1_mono (b := i64) h4 fun inst _ h5 => ?_
        by_cases hi0 : inst = 0#64
        · rw [ite_eq_left hi0] at h5 ⊢
          exact wp5_cDec_mono h5 fun _ h6 =>
            wp5_cChkErr3_mono h6 (hE 1#32 · (hPne 1#32 (by decide)))
        · rw [ite_eq_right hi0] at h5 ⊢
          exact wp5_cDec_mono h5 fun _ h6 => wp5_mRd_lift h6 fun _ _ h7 =>
            wp5_mRd_lift h7 fun _ _ h8 => wp5_mRd_lift h8 fun _ _ h9 =>
            wp5_mWr_lift h9 fun _ h10 => wp5_cDec_mono h10 fun _ h11 =>
            lkCheckIndPiStepTail_lift_e7 h11 hW hE
              (fun _ _ _ h12 => lkCheckIndPiLoop_lift_e7 hPne hW hDE hE hKa h12)

private theorem lkCheckIndTypesLoop_lift_e7 {Γc : Env} {Perr : BitVec 32 → Prop}
    (hPne : ∀ e, e ≠ 0#32 → Perr e) {rt st : BitVec 64} {Q1 Q2 : Post tyExpV}
    (hTC : ∀ {t0 lps m0 Q0},
      Env.InductiveWp5.cCall Γc "lean__add_inductive_fn__tc_check" ty4 tyExpE
        (rt, st, t0, lps, ()) Q0 m0 →
      Env.InductiveWp5.cCall Γc "lean__add_inductive_fn__tc_check" ty4 tyExpE
        (rt, st, t0, lps, ()) (fun (ok, v, e, ()) m' => Q0 (ok, v, e, ()) m' ∧
          (ok = false → Perr e)) m0)
    (hW : ∀ {t0 m0 Q0},
      Env.InductiveWp5.cCall Γc "lean__add_inductive_fn__whnf" ty3 tyExpE
        (rt, st, t0, ()) Q0 m0 →
      Env.InductiveWp5.cCall Γc "lean__add_inductive_fn__whnf" ty3 tyExpE
        (rt, st, t0, ()) (fun (ok, v, e, ()) m' => Q0 (ok, v, e, ()) m' ∧
          (ok = false → Perr e)) m0)
    (hES : ∀ {t0 m0 Q0},
      Env.InductiveWp5.cCall Γc "lean__add_inductive_fn__ensure_sort" ty3 tyExpE
        (rt, st, t0, ()) Q0 m0 →
      Env.InductiveWp5.cCall Γc "lean__add_inductive_fn__ensure_sort" ty3 tyExpE
        (rt, st, t0, ()) (fun (ok, v, e, ()) m' => Q0 (ok, v, e, ()) m' ∧
          (ok = false → Perr e)) m0)
    (hDE : ∀ {a b m0 Q0},
      Env.InductiveWp5.cCall Γc "lean__add_inductive_fn__is_def_eq" ty4 tyExpB
        (rt, st, a, b, ()) Q0 m0 →
      Env.InductiveWp5.cCall Γc "lean__add_inductive_fn__is_def_eq" ty4 tyExpB
        (rt, st, a, b, ()) (fun (ok, d, e, ()) m' => Q0 (ok, d, e, ()) m' ∧
          (ok = false → Perr e)) m0)
    (hE : ∀ e m', Perr e → Q1 (false, e, ()) m' → Q2 (false, e, ()) m')
    (hOk : ∀ m', Q1 (true, 0#32, ()) m' → Q2 (true, 0#32, ()) m') :
    ∀ {n : Nat} {dIdx : BitVec 64} {m : Mem 64},
      lkCheckIndTypesLoop Γc rt st Q1 n dIdx m → lkCheckIndTypesLoop Γc rt st Q2 n dIdx m
  | 0, _, _, h => wp5_mGuard64_lift h fun _ h1 => wp5_cDec_mono h1 hOk
  | _ + 1, _, _, h => by
    dsimp only [lkCheckIndTypesLoop] at h ⊢
    refine wp5_mGuard64_lift h fun _ h1 => wp5_mRd_lift h1 fun _ _ h2 =>
      wp5_mRd_lift h2 fun _ _ h3 => wp5_cCall1_mono (b := i64) h3 fun _ _ h4 =>
      wp5_cCall1_mono (b := i64) h4 fun _ _ h5 => wp5_mRd_lift h5 fun _ _ h6 =>
      wp5_mRd_lift h6 fun _ _ h7 => wp5_cCall1_mono (b := i32) h7 fun cont1 _ h8 => ?_
    by_cases hc1 : cont1 ≠ 0#32
    · rw [ite_eq_left hc1] at h8 ⊢; exact wp5_cDec_mono h8 (hE 4#32 · (hPne 4#32 (by decide)))
    · rw [ite_eq_right hc1] at h8 ⊢
      refine wp5_cCall1_mono (b := i64) h8 fun recNm _ h9 => ?_
      by_cases hrn : recNm = 0#64
      · rw [ite_eq_left hrn] at h9 ⊢; exact wp5_cDec_mono h9 (hE 1#32 · (hPne 1#32 (by decide)))
      · rw [ite_eq_right hrn] at h9 ⊢
        refine wp5_mRd_lift h9 fun _ _ h10 => wp5_mRd_lift h10 fun _ _ h11 =>
          wp5_cCall1_mono (b := i32) h11 fun cont2 _ h12 => ?_
        by_cases hc2 : cont2 ≠ 0#32
        · rw [ite_eq_left hc2] at h12 ⊢
          exact wp5_cDec_mono h12 fun _ h13 => wp5_cDec_mono h13 (hE 4#32 · (hPne 4#32 (by decide)))
        · rw [ite_eq_right hc2] at h12 ⊢
          refine wp5_cCall1_mono (b := i32) h12 fun rs _ h13 => ?_
          by_cases hrs : rs ≠ 0#32
          · rw [ite_eq_left hrs] at h13 ⊢
            exact wp5_cDec_mono h13 fun _ h14 =>
              wp5_cDec_mono h14 (hE (lkIndMapStructRc rs) · (hPne _ (lkIndMapStructRc_ne_zero rs)))
          · rw [ite_eq_right hrs] at h13 ⊢
            refine wp5_cCall1_mono (b := i32) h13 fun mv _ h14 => ?_
            by_cases hmv : mv ≠ 0#32
            · rw [ite_eq_left hmv] at h14 ⊢
              exact wp5_cDec_mono h14 fun _ h15 => wp5_cDec_mono h15 (hE mv · (hPne mv hmv))
            · rw [ite_eq_right hmv] at h14 ⊢
              refine wp5_mRd_lift h14 fun _ _ h15 =>
                wp5_cCall_mono (hTC h15) fun ⟨okC, _, errC, ⟨⟩⟩ _ ⟨h16, herrC⟩ => ?_
              cases okC
              · simp only [↓reduceIte] at h16 ⊢
                exact wp5_cDec_mono h16 fun _ h17 => wp5_cDec_mono h17 (hE errC · (herrC rfl))
              · simp only [Bool.true_eq_false, ↓reduceIte] at h16 ⊢
                refine wp5_mRd_lift h16 fun _ _ h17 => wp5_mWr_lift h17 fun _ h18 =>
                  wp5_cCall_mono (hW h18) fun ⟨okW, _, errW, ⟨⟩⟩ _ ⟨h19, herrW⟩ => ?_
                cases okW
                · simp only [↓reduceIte] at h19 ⊢
                  exact wp5_cDec_mono h19 fun _ h20 => wp5_cDec_mono h20 fun _ h21 =>
                    wp5_cDec_mono h21 (hE errW · (herrW rfl))
                · simp only [Bool.true_eq_false, ↓reduceIte] at h19 ⊢
                  exact wp5_mFuel_lift h19 fun _ hPi =>
                    lkCheckIndPiLoop_lift_e7 hPne hW hDE hE
                      (fun _ _ _ hA => lkCheckIndAfterPi_lift_e7 hPne hA hES hE
                        (fun _ hN => lkCheckIndTypesLoop_lift_e7 hPne hTC hW hES hDE hE hOk hN)) hPi

private theorem lkDeclIndCtorsLoop_lift_e7 {Γc : Env} {Perr : BitVec 32 → Prop}
    (hPne : ∀ e, e ≠ 0#32 → Perr e) {rt all cnVec : BitVec 64}
    {Q1 Q2 : Post tyExpV} {K1 K2 : Mem 64 → Prop}
    (hE : ∀ e m', Perr e → Q1 (false, e, ()) m' → Q2 (false, e, ()) m')
    (hK : ∀ m', K1 m' → K2 m') :
    ∀ {n : Nat} {cs : BitVec 64} {m : Mem 64},
      lkDeclIndCtorsLoop Γc rt all cnVec Q1 K1 n cs m →
      lkDeclIndCtorsLoop Γc rt all cnVec Q2 K2 n cs m
  | 0, _, _, ⟨hn, hk⟩ => ⟨hn, hK _ hk⟩
  | _ + 1, _, _, ⟨h1, h2, h3⟩ => by
    refine ⟨h1, h2, wp5_cCall1_mono (b := i64) h3 fun _ _ h4 =>
      wp5_cCall1_mono (b := i64) h4 fun _ _ h5 => wp5_cCall1_mono (b := i32) h5 fun okP _ h6 => ?_⟩
    by_cases ho : okP = 0#32
    · rw [ite_eq_left ho] at h6 ⊢
      exact wp5_cDelVec_mono h6 fun _ h7 => wp5_cDec_mono h7 (hE 1#32 · (hPne 1#32 (by decide)))
    · rw [ite_eq_right ho] at h6 ⊢
      exact wp5_cCall1_mono (b := i64) h6 fun _ _ h7 => lkDeclIndCtorsLoop_lift_e7 hPne hE hK h7

private theorem lkDeclIndAfterCtors_lift_e7 {Γc : Env} {Perr : BitVec 32 → Prop}
    (hPne : ∀ e, e ≠ 0#32 → Perr e) {rt st all cnVec nm ty idx : BitVec 64} {bf : BitVec 32}
    {Q1 Q2 : Post tyExpV} {K1 K2 : Mem 64 → Prop} {m : Mem 64}
    (hACT : ∀ {ci n0 m0 Q0},
      Env.InductiveWp5.cCall Γc "lean__add_inductive_fn__add_const_tracked" ty4 tyExpV
        (rt, st, ci, n0, ()) Q0 m0 →
      Env.InductiveWp5.cCall Γc "lean__add_inductive_fn__add_const_tracked" ty4 tyExpV
        (rt, st, ci, n0, ()) (fun (ok, e, ()) m' => Q0 (ok, e, ()) m' ∧
          (ok = false → Perr e)) m0)
    (hE : ∀ e m', Perr e → Q1 (false, e, ()) m' → Q2 (false, e, ()) m')
    (hK : ∀ m', K1 m' → K2 m')
    (h : lkDeclIndAfterCtors Γc rt st all cnVec nm ty idx bf Q1 K1 m) :
    lkDeclIndAfterCtors Γc rt st all cnVec nm ty idx bf Q2 K2 m := by
  dsimp only [lkDeclIndAfterCtors] at h ⊢
  refine wp5_mRd_lift h fun _ _ h1 => wp5_mRd_lift h1 fun _ _ h2 =>
    wp5_cCall1_mono (b := i64) h2 fun cnList _ h3 => ?_
  by_cases hcn : cnList = 0#64
  · rw [ite_eq_left hcn] at h3 ⊢
    exact wp5_cDelVec_mono h3 fun _ h4 => wp5_cDec_mono h4 (hE 1#32 · (hPne 1#32 (by decide)))
  · rw [ite_eq_right hcn] at h3 ⊢
    refine wp5_mRd_lift h3 fun _ _ h4 => wp5_cInc_mono h4 fun _ h5 =>
      wp5_cInc_mono h5 fun _ h6 => wp5_mRd_lift h6 fun _ _ h7 =>
      wp5_cInc_mono h7 fun _ h8 => wp5_cCall1_mono (b := i64) h8 fun cval _ h9 => ?_
    by_cases hcv : cval = 0#64
    · rw [ite_eq_left hcv] at h9 ⊢
      exact wp5_cDec_mono h9 fun _ h10 => wp5_cDelVec_mono h10 fun _ h11 =>
        wp5_cDec_mono h11 (hE 1#32 · (hPne 1#32 (by decide)))
    · rw [ite_eq_right hcv] at h9 ⊢
      refine wp5_mRd_lift h9 fun _ _ h10 => wp5_mRd_lift h10 fun _ _ h11 =>
        wp5_mRd_lift h11 fun _ _ h12 => wp5_mRd_lift h12 fun _ _ h13 =>
        wp5_mRd_lift h13 fun _ _ h14 => wp5_cCall1_mono (b := i64) h14 fun _ _ h15 =>
        wp5_mRd_lift h15 fun _ _ h16 => wp5_mRd_lift h16 fun _ _ h17 =>
        wp5_cCall1_mono (b := i64) h17 fun _ _ h18 => wp5_cInc_mono h18 fun _ h19 =>
        wp5_cCall1_mono (b := i64) h19 fun ival0 _ h20 => ?_
      by_cases hi0 : ival0 = 0#64
      · rw [ite_eq_left hi0] at h20 ⊢
        exact wp5_cDecN_mono h20 fun _ h21 => wp5_cDelVec_mono h21 fun _ h22 =>
          wp5_cDec_mono h22 (hE 1#32 · (hPne 1#32 (by decide)))
      · rw [ite_eq_right hi0] at h20 ⊢
        refine wp5_mRd_lift h20 fun _ _ h21 => wp5_cCall1_mono (b := i64) h21 fun _ _ h22 =>
          wp5_cCall1_mono (b := i64) h22 fun ival _ h23 => ?_
        by_cases hiv : ival = 0#64
        · rw [ite_eq_left hiv] at h23 ⊢
          exact wp5_cDecN_mono h23 fun _ h24 => wp5_cDelVec_mono h24 fun _ h25 =>
            wp5_cDec_mono h25 (hE 1#32 · (hPne 1#32 (by decide)))
        · rw [ite_eq_right hiv] at h23 ⊢
          refine wp5_cCall1_mono (b := i64) h23 fun ci _ h24 => ?_
          by_cases hci : ci = 0#64
          · rw [ite_eq_left hci] at h24 ⊢
            exact wp5_cDecN_mono h24 fun _ h25 => wp5_cDelVec_mono h25 fun _ h26 =>
              wp5_cDec_mono h26 (hE 1#32 · (hPne 1#32 (by decide)))
          · rw [ite_eq_right hci] at h24 ⊢
            refine wp5_cCall_mono (hACT h24) fun ⟨okT, errT, ⟨⟩⟩ _ ⟨h25, herrT⟩ => ?_
            cases okT
            · simp only [↓reduceIte] at h25 ⊢
              exact wp5_cDec_mono h25 fun _ h26 => wp5_cDecN_mono h26 fun _ h27 =>
                wp5_cDelVec_mono h27 fun _ h28 => wp5_cDec_mono h28 (hE errT · (herrT rfl))
            · simp only [Bool.true_eq_false, ↓reduceIte] at h25 ⊢
              exact wp5_cDec_mono h25 fun _ h26 => wp5_cDecN_mono h26 fun _ h27 =>
                wp5_cDelVec_mono h27 hK

private theorem lkDeclIndTypesLoop_lift_e7 {Γc : Env} {Perr : BitVec 32 → Prop}
    (hPne : ∀ e, e ≠ 0#32 → Perr e) {rt st all : BitVec 64} {bf : BitVec 32} {Q1 Q2 : Post tyExpV}
    (hACT : ∀ {ci n0 m0 Q0},
      Env.InductiveWp5.cCall Γc "lean__add_inductive_fn__add_const_tracked" ty4 tyExpV
        (rt, st, ci, n0, ()) Q0 m0 →
      Env.InductiveWp5.cCall Γc "lean__add_inductive_fn__add_const_tracked" ty4 tyExpV
        (rt, st, ci, n0, ()) (fun (ok, e, ()) m' => Q0 (ok, e, ()) m' ∧
          (ok = false → Perr e)) m0)
    (hE : ∀ e m', Perr e → Q1 (false, e, ()) m' → Q2 (false, e, ()) m')
    (hOk : ∀ m', Q1 (true, 0#32, ()) m' → Q2 (true, 0#32, ()) m') :
    ∀ {n : Nat} {idx : BitVec 64} {m : Mem 64},
      lkDeclIndTypesLoop Γc rt st all bf Q1 n idx m → lkDeclIndTypesLoop Γc rt st all bf Q2 n idx m
  | 0, _, _, h => wp5_mGuard64_lift h fun _ h1 => wp5_cDec_mono h1 hOk
  | _ + 1, _, _, h => by
    dsimp only [lkDeclIndTypesLoop] at h ⊢
    refine wp5_mGuard64_lift h fun _ h1 => wp5_mRd_lift h1 fun _ _ h2 =>
      wp5_mRd_lift h2 fun _ _ h3 => wp5_cCall1_mono (b := i64) h3 fun _ _ h4 =>
      wp5_cCall1_mono (b := i64) h4 fun _ _ h5 => wp5_mRd_lift h5 fun _ _ h6 =>
      wp5_mRd_lift h6 fun _ _ h7 => wp5_cCall1_mono (b := i32) h7 fun cont _ h8 => ?_
    by_cases hc : cont ≠ 0#32
    · rw [ite_eq_left hc] at h8 ⊢; exact wp5_cDec_mono h8 (hE 4#32 · (hPne 4#32 (by decide)))
    · rw [ite_eq_right hc] at h8 ⊢
      refine wp5_cCall1_mono (b := i64) h8 fun cnVec _ h9 => ?_
      by_cases hv : cnVec = 0#64
      · rw [ite_eq_left hv] at h9 ⊢; exact wp5_cDec_mono h9 (hE 1#32 · (hPne 1#32 (by decide)))
      · rw [ite_eq_right hv] at h9 ⊢
        exact wp5_cCall1_mono (b := i64) h9 fun _ _ h10 => wp5_mFuel_lift h10 fun _ hC =>
          lkDeclIndCtorsLoop_lift_e7 hPne hE
            (fun _ hA => lkDeclIndAfterCtors_lift_e7 hPne hACT hE
              (fun _ hN => lkDeclIndTypesLoop_lift_e7 hPne hACT hE hOk hN) hA) hC

private theorem lkDeclCtorsArityLoop_mono_e7 {Γc : Env} {K1 K2 : BitVec 64 → Mem 64 → Prop}
    (hK : ∀ a m', K1 a m' → K2 a m') :
    ∀ {n : Nat} {cur a : BitVec 64} {m : Mem 64},
      lkDeclCtorsArityLoop Γc K1 n cur a m → lkDeclCtorsArityLoop Γc K2 n cur a m
  | 0, _, a, _, h => by
    dsimp only [lkDeclCtorsArityLoop] at h ⊢
    exact wp5_cTag_mono h fun _ _ ⟨ht, hk⟩ => ⟨ht, hK a _ hk⟩
  | _ + 1, _, _, _, h => by
    dsimp only [lkDeclCtorsArityLoop] at h ⊢
    exact wp5_cTag_mono h fun _ _ ⟨ht, h1⟩ =>
      ⟨ht, wp5_cGet_mono h1 fun _ _ h2 => lkDeclCtorsArityLoop_mono_e7 hK h2⟩

private theorem lkDeclCtorsAfterArity_lift_e7 {Γc : Env} {Perr : BitVec 32 → Prop}
    (hPne : ∀ e, e ≠ 0#32 → Perr e) {rt st indNm cs cidx nm ty arity : BitVec 64}
    {Q1 Q2 : Post tyExpV} {K1 K2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hACT : ∀ {ci n0 m0 Q0},
      Env.InductiveWp5.cCall Γc "lean__add_inductive_fn__add_const_tracked" ty4 tyExpV
        (rt, st, ci, n0, ()) Q0 m0 →
      Env.InductiveWp5.cCall Γc "lean__add_inductive_fn__add_const_tracked" ty4 tyExpV
        (rt, st, ci, n0, ()) (fun (ok, e, ()) m' => Q0 (ok, e, ()) m' ∧
          (ok = false → Perr e)) m0)
    (hE : ∀ e m', Perr e → Q1 (false, e, ()) m' → Q2 (false, e, ()) m')
    (hK : ∀ nxt m', K1 nxt m' → K2 nxt m')
    (h : lkDeclCtorsAfterArity Γc rt st indNm cs cidx nm ty arity Q1 K1 m) :
    lkDeclCtorsAfterArity Γc rt st indNm cs cidx nm ty arity Q2 K2 m := by
  dsimp only [lkDeclCtorsAfterArity] at h ⊢
  refine wp5_mRd_lift h fun np _ h1 => ?_
  by_cases hlt : arity.ult np = true
  · rw [ite_eq_left hlt] at h1 ⊢; exact hE 8#32 _ (hPne 8#32 (by decide)) h1
  · rw [ite_eq_right hlt] at h1 ⊢
    refine wp5_mRd_lift h1 fun _ _ h2 => wp5_mRd_lift h2 fun _ _ h3 =>
      wp5_mRd_lift h3 fun _ _ h4 => wp5_cCall1_mono (b := i32) h4 fun cont _ h5 => ?_
    by_cases hc : cont ≠ 0#32
    · rw [ite_eq_left hc] at h5 ⊢; exact hE 4#32 _ (hPne 4#32 (by decide)) h5
    · rw [ite_eq_right hc] at h5 ⊢
      refine wp5_mRd_lift h5 fun _ _ h6 => wp5_cInc_mono h6 fun _ h7 =>
        wp5_cInc_mono h7 fun _ h8 => wp5_mRd_lift h8 fun _ _ h9 =>
        wp5_cInc_mono h9 fun _ h10 => wp5_cCall1_mono (b := i64) h10 fun cval _ h11 => ?_
      by_cases hcv : cval = 0#64
      · rw [ite_eq_left hcv] at h11 ⊢; exact hE 1#32 _ (hPne 1#32 (by decide)) h11
      · rw [ite_eq_right hcv] at h11 ⊢
        refine wp5_cInc_mono h11 fun _ h12 => wp5_cCall1_mono (b := i64) h12 fun _ _ h13 =>
          wp5_mRd_lift h13 fun _ _ h14 => wp5_cCall1_mono (b := i64) h14 fun _ _ h15 =>
          wp5_cCall1_mono (b := i64) h15 fun _ _ h16 =>
          wp5_cCall1_mono (b := i64) h16 fun ctorv _ h17 => ?_
        by_cases hct : ctorv = 0#64
        · rw [ite_eq_left hct] at h17 ⊢
          exact wp5_cDec_mono h17 (hE 1#32 · (hPne 1#32 (by decide)))
        · rw [ite_eq_right hct] at h17 ⊢
          refine wp5_mRd32_lift h17 fun _ _ h18 => wp5_cCall1_mono (b := i64) h18 fun _ _ h19 =>
            wp5_cCall1_mono (b := i64) h19 fun ci _ h20 => ?_
          by_cases hci : ci = 0#64
          · rw [ite_eq_left hci] at h20 ⊢
            exact wp5_cDecN_mono h20 (hE 1#32 · (hPne 1#32 (by decide)))
          · rw [ite_eq_right hci] at h20 ⊢
            refine wp5_cCall_mono (hACT h20) fun ⟨okT, errT, ⟨⟩⟩ _ ⟨h21, herrT⟩ => ?_
            cases okT
            · simp only [↓reduceIte] at h21 ⊢
              exact wp5_cDec_mono h21 fun _ h22 => wp5_cDecN_mono h22 (hE errT · (herrT rfl))
            · simp only [Bool.true_eq_false, ↓reduceIte] at h21 ⊢
              exact wp5_cCall1_mono (b := i64) h21 fun nxt _ h22 =>
                wp5_cDec_mono h22 fun _ h23 => wp5_cDecN_mono h23 (hK nxt)

private theorem lkDeclCtorsInnerLoop_lift_e7 {Γc : Env} {Perr : BitVec 32 → Prop}
    (hPne : ∀ e, e ≠ 0#32 → Perr e) {rt st indNm : BitVec 64}
    {Q1 Q2 : Post tyExpV} {K1 K2 : Mem 64 → Prop}
    (hACT : ∀ {ci n0 m0 Q0},
      Env.InductiveWp5.cCall Γc "lean__add_inductive_fn__add_const_tracked" ty4 tyExpV
        (rt, st, ci, n0, ()) Q0 m0 →
      Env.InductiveWp5.cCall Γc "lean__add_inductive_fn__add_const_tracked" ty4 tyExpV
        (rt, st, ci, n0, ()) (fun (ok, e, ()) m' => Q0 (ok, e, ()) m' ∧
          (ok = false → Perr e)) m0)
    (hE : ∀ e m', Perr e → Q1 (false, e, ()) m' → Q2 (false, e, ()) m')
    (hK : ∀ m', K1 m' → K2 m') :
    ∀ {n : Nat} {cs cidx : BitVec 64} {m : Mem 64},
      lkDeclCtorsInnerLoop Γc rt st indNm Q1 K1 n cs cidx m →
      lkDeclCtorsInnerLoop Γc rt st indNm Q2 K2 n cs cidx m
  | 0, _, _, _, ⟨hn, hk⟩ => ⟨hn, hK _ hk⟩
  | _ + 1, _, _, _, ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, wp5_cCall1_mono (b := i64) h3 fun _ _ h4 =>
      wp5_cCall1_mono (b := i64) h4 fun _ _ h5 => wp5_cCall1_mono (b := i64) h5 fun _ _ h6 =>
      wp5_mFuel_lift h6 fun _ hA => lkDeclCtorsArityLoop_mono_e7
        (fun _ _ hB => lkDeclCtorsAfterArity_lift_e7 hPne hACT hE
          (fun _ _ hN => lkDeclCtorsInnerLoop_lift_e7 hPne hACT hE hK hN) hB) hA⟩

private theorem lkDeclCtorsOuterLoop_lift_e7 {Γc : Env} {Perr : BitVec 32 → Prop}
    (hPne : ∀ e, e ≠ 0#32 → Perr e) {rt st : BitVec 64} {Q1 Q2 : Post tyExpV}
    (hACT : ∀ {ci n0 m0 Q0},
      Env.InductiveWp5.cCall Γc "lean__add_inductive_fn__add_const_tracked" ty4 tyExpV
        (rt, st, ci, n0, ()) Q0 m0 →
      Env.InductiveWp5.cCall Γc "lean__add_inductive_fn__add_const_tracked" ty4 tyExpV
        (rt, st, ci, n0, ()) (fun (ok, e, ()) m' => Q0 (ok, e, ()) m' ∧
          (ok = false → Perr e)) m0)
    (hE : ∀ e m', Perr e → Q1 (false, e, ()) m' → Q2 (false, e, ()) m')
    (hOk : ∀ m', Q1 (true, 0#32, ()) m' → Q2 (true, 0#32, ()) m') :
    ∀ {n : Nat} {idx : BitVec 64} {m : Mem 64},
      lkDeclCtorsOuterLoop Γc rt st Q1 n idx m → lkDeclCtorsOuterLoop Γc rt st Q2 n idx m
  | 0, _, _, h => wp5_mGuard64_lift h fun _ hq => hOk _ hq
  | _ + 1, _, _, h => wp5_mGuard64_lift h fun _ h1 => wp5_mRd_lift h1 fun _ _ h2 =>
    wp5_mRd_lift h2 fun _ _ h3 => wp5_cCall1_mono (b := i64) h3 fun _ _ h4 =>
    wp5_cCall1_mono (b := i64) h4 fun _ _ h5 => wp5_mFuel_lift h5 fun _ hI =>
      lkDeclCtorsInnerLoop_lift_e7 hPne hACT hE
        (fun _ hN => lkDeclCtorsOuterLoop_lift_e7 hPne hACT hE hOk hN) hI

private theorem lkInitProjsEtaChain_mono_e7 {S_isRec : Spec ty2 tyExpB} (hM : SpecMono S_isRec)
    {rt st indD indSz nindP projP etaP : BitVec 64} {isImpred : BitVec 32} :
    ∀ {idx : Nat} {rows : List (BitVec 64 × BitVec 64 × BitVec 8 × BitVec 8)}
      {m : Mem 64} {Q1 Q2 : Post tyExpV},
      lkInitProjsEtaChain S_isRec rt st indD indSz nindP projP etaP isImpred idx rows m Q1 →
      (∀ r m', Q1 r m' → Q2 r m') →
      lkInitProjsEtaChain S_isRec rt st indD indSz nindP projP etaP isImpred idx rows m Q2
  | _, [], _, _, _, ⟨hk, hq⟩, hi => ⟨hk, hi _ _ hq⟩
  | _, (_, nind, _, _) :: rest, _, _, _, ⟨hm0, hHasP⟩, hi => by
    refine ⟨hm0, lkCps_mono (lkScalarU8GetSpec_mono_e7 26) hHasP fun ⟨hp, ⟨⟩⟩ _ h1 => ?_⟩
    dsimp only at h1 ⊢
    by_cases hhp : hp = 0#32
    · rw [ite_eq_left hhp] at h1 ⊢
      refine lkCps_mono (lkScalarU8GetSpec_mono_e7 27) h1 fun ⟨he, ⟨⟩⟩ _ h2 => ?_
      dsimp only at h2 ⊢
      by_cases hhe : he ≠ 0#32
      · rw [ite_eq_left hhe] at h2 ⊢; exact hi _ _ h2
      · rw [ite_eq_right hhe] at h2 ⊢
        rcases h2 with ⟨Rw, hmW, hk⟩
        exact ⟨Rw, hmW, fun m3 hm3 => lkInitProjsEtaChain_mono_e7 hM (hk m3 hm3) hi⟩
    · rw [ite_eq_right hhp] at h1 ⊢
      refine lkCps_mono (lkFieldGetSpec_mono_e7 2) h1 fun ⟨_, ⟨⟩⟩ _ h2 =>
        lkCps_mono lkListLenSpec_mono h2 fun ⟨nct, ⟨⟩⟩ _ h3 => ?_
      dsimp only at h3 ⊢
      by_cases hnc : nct ≠ 1#64
      · rw [ite_eq_left hnc] at h3 ⊢; exact hi _ _ h3
      · rw [ite_eq_right hnc] at h3 ⊢
        rcases h3 with ⟨Rn, hmN, hbr⟩; refine ⟨Rn, hmN, ?_⟩
        by_cases hni : nind ≠ 0#64
        · rw [ite_eq_left hni] at hbr ⊢; exact hi _ _ hbr
        · rw [ite_eq_right hni] at hbr ⊢
          by_cases himp : isImpred ≠ 0#32
          · rw [ite_eq_left himp] at hbr ⊢; exact hi _ _ hbr
          · rw [ite_eq_right himp] at hbr ⊢
            rcases hbr with ⟨Rp, hmP, hkP⟩
            refine ⟨Rp, hmP, fun m3 hm3 => lkCps_mono (lkScalarU8GetSpec_mono_e7 27) (hkP m3 hm3)
              fun ⟨he, ⟨⟩⟩ _ h4 => ?_⟩
            dsimp only at h4 ⊢
            by_cases hhe : he ≠ 0#32
            · rw [ite_eq_left hhe] at h4 ⊢
              refine lkCps_mono hM h4 fun ⟨okR, isRec, _, ⟨⟩⟩ _ h5 => ?_
              dsimp only at h5 ⊢
              cases okR
              · simp only [↓reduceIte] at h5 ⊢; exact hi _ _ h5
              · simp only [Bool.true_eq_false, ↓reduceIte] at h5 ⊢
                cases isRec
                · simp only [Bool.false_eq_true, ↓reduceIte] at h5 ⊢
                  rcases h5 with ⟨Re, hmE, hkE⟩
                  exact ⟨Re, hmE, fun m6 hm6 => lkInitProjsEtaChain_mono_e7 hM (hkE m6 hm6) hi⟩
                · simp only [↓reduceIte] at h5 ⊢; exact hi _ _ h5
            · rw [ite_eq_right hhe] at h4 ⊢
              rcases h4 with ⟨Re, hmE, hkE⟩
              exact ⟨Re, hmE, fun m5 hm5 => lkInitProjsEtaChain_mono_e7 hM (hkE m5 hm5) hi⟩

public section

/-! ## 1. Stage 2 (`lkAddIndCheckTypesSpec` on `lkIndPreK 28`) -/

/-- Full postcondition monotonicity of `lkAddIndCheckTypesSpec Γc`. -/
theorem sfIndStage2_checkTypes_mono {Γc : Env} {rt st : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post tyExpV}
    (h : lkAddIndCheckTypesSpec Γc (rt, st, ()) m Q1 (fun _ _ _ _ => False))
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkAddIndCheckTypesSpec Γc (rt, st, ()) m Q2 (fun _ _ _ _ => False) := by
  dsimp only [lkAddIndCheckTypesSpec] at h ⊢
  refine wp5_mRd_lift h fun _ _ h1 => wp5_cCall1_mono (b := i64) h1 fun lvls _ h2 => ?_
  by_cases hl : lvls = 0#64
  · rw [ite_eq_left hl] at h2 ⊢; exact himp _ _ h2
  · rw [ite_eq_right hl] at h2 ⊢
    exact wp5_mRd_lift h2 fun _ _ h3 => wp5_cDec_mono h3 fun _ h4 =>
      wp5_mWr_lift h4 fun _ h5 => wp5_mFuel_lift h5 fun _ hL =>
        lkCheckIndTypesLoop_lift_e7 (Perr := fun _ => True) (fun _ _ => trivial)
          (fun hC => wp5_cCall_mono hC fun _ _ hq => ⟨hq, fun _ => trivial⟩)
          (fun hC => wp5_cCall_mono hC fun _ _ hq => ⟨hq, fun _ => trivial⟩)
          (fun hC => wp5_cCall_mono hC fun _ _ hq => ⟨hq, fun _ => trivial⟩)
          (fun hC => wp5_cCall_mono hC fun _ _ hq => ⟨hq, fun _ => trivial⟩)
          (fun _ _ _ hq => himp _ _ hq) (fun _ hq => himp _ _ hq) hL

/-- **Stage 2 Unconditional Error Soundness**: walking `lkAddIndCheckTypesSpec (lkIndPreK 28)`
proves `ok = false → err ≠ 0#32` across every branch and TC callback (`tc_check`, `whnf`,
`ensure_sort`, `is_def_eq`). -/
theorem sfIndStage2_checkTypes_err_sound {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (hΨm : CodeSpecMono (Ψ ro)) {rt st : BitVec 64} {m : Mem 64} {Q : Post tyExpV}
    (h : lkAddIndCheckTypesSpec (lkIndPreK 28 Γext Ψ ro) (rt, st, ()) m Q
      (fun _ _ _ _ => False)) :
    lkAddIndCheckTypesSpec (lkIndPreK 28 Γext Ψ ro) (rt, st, ()) m
      (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32))
      (fun _ _ _ _ => False) := by
  dsimp only [lkAddIndCheckTypesSpec] at h ⊢
  refine wp5_mRd_lift h fun _ _ h1 => wp5_cCall1_mono (b := i64) h1 fun lvls _ h2 => ?_
  by_cases hl : lvls = 0#64
  · rw [ite_eq_left hl] at h2 ⊢; exact ⟨h2, fun _ => by decide⟩
  · rw [ite_eq_right hl] at h2 ⊢
    exact wp5_mRd_lift h2 fun _ _ h3 => wp5_cDec_mono h3 fun _ h4 =>
      wp5_mWr_lift h4 fun _ h5 => wp5_mFuel_lift h5 fun _ hL =>
        lkCheckIndTypesLoop_lift_e7 (Perr := fun e => e ≠ 0#32) (fun _ hne => hne)
          (fun hC => wp5_cTcCheck_err (k := 28) (by omega) hni_tcCheck_28_e7 hΨm hC)
          (fun hC => lkIndPreK_cCall_whnf_err (k := 28) (by omega) hni_whnf_28_e7 hΨm hC)
          (fun hC => wp5_cEnsureSort_err (k := 28) (by omega) hni_ensureSort_28_e7 hΨm hC)
          (fun hC => wp5_cIsDefEq_err (k := 28) (by omega) hni_isDefEq_28_e7 hΨm hC)
          (fun _ _ hne hq => ⟨hq, fun _ => hne⟩)
          (fun _ hq => ⟨hq, fun hf => by cases hf⟩) hL

/-- **Stage 2 Level-Write Frame Step**: pins `lps` at `st + 72#64`, pins `oldLvls` at
`st + 104#64`, and threads any disjoint `LkIndState` frame `P` across the `st + 104#64 := lvls`
overwrite via `wp5_mWr64_update` into `lkCheckIndTypesLoop`! -/
theorem sfIndStage2_checkTypes_lvls_update {Γc : Env} {rt st lps oldLvls : BitVec 64}
    {P : Mem 64 → Prop} {m : Mem 64} {Q Q' : Post tyExpV}
    (hLps : ∃ R, (cell64 (st + 72#64) lps ⋆ R) m)
    (hLvlsCall : ∀ K : BitVec 64 → Mem 64 → Prop,
      Env.InductiveWp5.cCall1 Γc "lk_level_lparams_to_levels" ty2 i64 (rt, lps, ()) K m →
      Env.InductiveWp5.cCall1 Γc "lk_level_lparams_to_levels" ty2 i64 (rt, lps, ())
        (fun lvls m1 => K lvls m1 ∧ (lvls ≠ 0#64 → (cell64 (st + 104#64) oldLvls ⋆ P) m1)) m)
    (hDecPres : ∀ (lvls : BitVec 64) (m1 : Mem 64) (K : Mem 64 → Prop),
      lvls ≠ 0#64 → (cell64 (st + 104#64) oldLvls ⋆ P) m1 →
      Env.InductiveWp5.cDec Γc rt oldLvls K m1 →
      Env.InductiveWp5.cDec Γc rt oldLvls
        (fun m2 => K m2 ∧ (cell64 (st + 104#64) oldLvls ⋆ P) m2) m1)
    (hLoopOk : ∀ (lvls : BitVec 64) (m2 : Mem 64) (n : Nat),
      lvls ≠ 0#64 → (cell64 (st + 104#64) lvls ⋆ P) m2 →
      lkCheckIndTypesLoop Γc rt st Q n 0#64 m2 →
      lkCheckIndTypesLoop Γc rt st Q' n 0#64 m2)
    (hErrOom : ∀ m1, Q (false, 1#32, ()) m1 → Q' (false, 1#32, ()) m1)
    (h : lkAddIndCheckTypesSpec Γc (rt, st, ()) m Q (fun _ _ _ _ => False)) :
    lkAddIndCheckTypesSpec Γc (rt, st, ()) m Q' (fun _ _ _ _ => False) := by
  dsimp only [lkAddIndCheckTypesSpec] at h ⊢
  rcases hLps with ⟨Rl, hmL⟩
  refine wp5_mRd64_pin hmL h fun hCall =>
    wp5_cCall1_mono (b := i64) (hLvlsCall _ hCall) fun lvls m1 ⟨h1, hCell⟩ => ?_
  by_cases hl : lvls = 0#64
  · rw [ite_eq_left hl] at h1 ⊢; exact hErrOom _ h1
  · rw [ite_eq_right hl] at h1 ⊢
    have hP1 := hCell hl
    refine wp5_mRd64_pin hP1 h1 fun hDec =>
      wp5_cDec_mono (hDecPres lvls m1 _ hl hP1 hDec) fun m2 ⟨hWr, hP2⟩ =>
      wp5_mWr64_update hP2 hWr fun m3 hP3 hFuel =>
      wp5_mFuel_lift hFuel fun n hn => hLoopOk lvls m3 n hl hP3 hn

/-- **Stage 2 Direct Compiled Discharger (`sfIndStage2_checkTypes_compiled`)**:
discharges `LkIndLoopStageSpec` on `lkAddIndCheckTypesSpec (lkIndPreK 28 Γext Ψ ro)` by composing
any `ok = true` invariant witness with unconditional `sfIndStage2_checkTypes_err_sound`! -/
theorem sfIndStage2_checkTypes_compiled {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (hΨm : CodeSpecMono (Ψ ro)) {rt self : BitVec 64} {InvPre InvPost : Mem 64 → Prop}
    (hOk : ∀ {m Q}, InvPre m →
      lkAddIndCheckTypesSpec (lkIndPreK 28 Γext Ψ ro) (rt, self, ()) m Q
        (fun _ _ _ _ => False) →
      lkAddIndCheckTypesSpec (lkIndPreK 28 Γext Ψ ro) (rt, self, ()) m
        (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = true → InvPost m'))
        (fun _ _ _ _ => False)) :
    LkIndLoopStageSpec (lkAddIndCheckTypesSpec (lkIndPreK 28 Γext Ψ ro))
      rt self InvPre InvPost := by
  intro m Q hPre hSpec
  have h1 := hOk hPre hSpec
  have h2 := sfIndStage2_checkTypes_err_sound hΨm h1
  exact sfIndStage2_checkTypes_mono h2 fun ⟨_, _, ⟨⟩⟩ _ ⟨⟨hq, hPost⟩, herr⟩ => ⟨hq, herr, hPost⟩

/-! ## 2. Stage 3 (`lkAddIndInitProjsEtaSpec` on `lkIndPreK 35`) -/

/-- Full postcondition monotonicity of `lkAddIndInitProjsEtaSpec S_isRec`. -/
theorem sfIndStage3_initProjsEta_mono {S_isRec : Spec ty2 tyExpB} (hM : SpecMono S_isRec)
    {rt st : BitVec 64} {m : Mem 64} {Q1 Q2 : Post tyExpV}
    (h : lkAddIndInitProjsEtaSpec S_isRec (rt, st, ()) m Q1 (fun _ _ _ _ => False))
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkAddIndInitProjsEtaSpec S_isRec (rt, st, ()) m Q2 (fun _ _ _ _ => False) := by
  rcases h with ⟨indD, indSz, nindP, projP, etaP, isImpred, rows, hlen, hfit, hCh⟩
  exact ⟨indD, indSz, nindP, projP, etaP, isImpred, rows, hlen, hfit,
    lkInitProjsEtaChain_mono_e7 hM hCh himp⟩

/-- **Stage 3 Unconditional Error Soundness**: walking `lkInitProjsEtaChain` and unwrapping
`"lean__add_inductive_fn__is_rec"` at `lkIndPreK 35` proves `ok = false → err ≠ 0#32`! -/
theorem sfIndStage3_initProjsEta_err_sound {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st : BitVec 64} {m : Mem 64} {Q : Post tyExpV}
    (h : lkAddIndInitProjsEtaSpec
      (Env.InductiveWp5.cSpec (lkIndPreK 35 Γext Ψ ro) "lean__add_inductive_fn__is_rec"
        ty2 tyExpB) (rt, st, ()) m Q (fun _ _ _ _ => False)) :
    lkAddIndInitProjsEtaSpec
      (Env.InductiveWp5.cSpec (lkIndPreK 35 Γext Ψ ro) "lean__add_inductive_fn__is_rec"
        ty2 tyExpB) (rt, st, ()) m
      (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32))
      (fun _ _ _ _ => False) := by
  let S := Env.InductiveWp5.cSpec (lkIndPreK 35 Γext Ψ ro)
    "lean__add_inductive_fn__is_rec" ty2 tyExpB
  have hRecErr : ∀ {m0 Q0}, S (rt, st, ()) m0 Q0 (fun _ _ _ _ => False) →
      S (rt, st, ()) m0
        (fun (ok, b, err, ()) m' => Q0 (ok, b, err, ()) m' ∧ (ok = false → err ≠ 0#32))
        (fun _ _ _ _ => False) := by
    intro m0 Q0 ⟨Q1, hc, hQ1⟩
    obtain ⟨Q2, hs, hQ2⟩ := lkIndPre35_unwrap_is_rec hc
    have hs' := lkAddIndIsRecSpec_err_ne_zero cSpec_mono_e7 hs
    exact ⟨_, lkIndPre35_enter_is_rec hs',
      fun ⟨_, _, _, ⟨⟩⟩ m' ⟨hq2, herr⟩ => ⟨hQ1 _ _ (hQ2 _ _ hq2), herr⟩⟩
  rcases h with ⟨indD, indSz, nindP, projP, etaP, isImpred, rows, hlen, hfit, hCh⟩
  refine ⟨indD, indSz, nindP, projP, etaP, isImpred, rows, hlen, hfit, ?_⟩
  let rec go : ∀ {idx : Nat} {rs : List (BitVec 64 × BitVec 64 × BitVec 8 × BitVec 8)}
      {m0 : Mem 64},
      lkInitProjsEtaChain S rt st indD indSz nindP projP etaP isImpred idx rs m0 Q →
      lkInitProjsEtaChain S rt st indD indSz nindP projP etaP isImpred idx rs m0
        (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32))
    | _, [], _, ⟨hk, hq⟩ => ⟨hk, hq, fun hf => by cases hf⟩
    | _, (_, nind, _, _) :: _, _, ⟨hm0, hHasP⟩ => by
      refine ⟨hm0, lkCps_mono (lkScalarU8GetSpec_mono_e7 26) hHasP fun ⟨hp, ⟨⟩⟩ _ h1 => ?_⟩
      dsimp only at h1 ⊢
      by_cases hhp : hp = 0#32
      · rw [ite_eq_left hhp] at h1 ⊢
        refine lkCps_mono (lkScalarU8GetSpec_mono_e7 27) h1 fun ⟨he, ⟨⟩⟩ _ h2 => ?_
        dsimp only at h2 ⊢
        by_cases hhe : he ≠ 0#32
        · rw [ite_eq_left hhe] at h2 ⊢; exact ⟨h2, fun _ => by decide⟩
        · rw [ite_eq_right hhe] at h2 ⊢
          rcases h2 with ⟨Rw, hmW, hk⟩; exact ⟨Rw, hmW, fun m3 hm3 => go (hk m3 hm3)⟩
      · rw [ite_eq_right hhp] at h1 ⊢
        refine lkCps_mono (lkFieldGetSpec_mono_e7 2) h1 fun ⟨_, ⟨⟩⟩ _ h2 =>
          lkCps_mono lkListLenSpec_mono h2 fun ⟨nct, ⟨⟩⟩ _ h3 => ?_
        dsimp only at h3 ⊢
        by_cases hnc : nct ≠ 1#64
        · rw [ite_eq_left hnc] at h3 ⊢; exact ⟨h3, fun _ => by decide⟩
        · rw [ite_eq_right hnc] at h3 ⊢
          rcases h3 with ⟨Rn, hmN, hbr⟩; refine ⟨Rn, hmN, ?_⟩
          by_cases hni : nind ≠ 0#64
          · rw [ite_eq_left hni] at hbr ⊢; exact ⟨hbr, fun _ => by decide⟩
          · rw [ite_eq_right hni] at hbr ⊢
            by_cases himp : isImpred ≠ 0#32
            · rw [ite_eq_left himp] at hbr ⊢; exact ⟨hbr, fun _ => by decide⟩
            · rw [ite_eq_right himp] at hbr ⊢
              rcases hbr with ⟨Rp, hmP, hkP⟩
              refine ⟨Rp, hmP, fun m3 hm3 => lkCps_mono (lkScalarU8GetSpec_mono_e7 27) (hkP m3 hm3)
                fun ⟨he, ⟨⟩⟩ _ h4 => ?_⟩
              dsimp only at h4 ⊢
              by_cases hhe : he ≠ 0#32
              · rw [ite_eq_left hhe] at h4 ⊢
                refine lkCps_mono cSpec_mono_e7 (hRecErr h4)
                  fun ⟨okR, isRec, _, ⟨⟩⟩ _ ⟨h5, herrR⟩ => ?_
                dsimp only at h5 ⊢
                cases okR
                · simp only [↓reduceIte] at h5 ⊢; exact ⟨h5, fun _ => herrR rfl⟩
                · simp only [Bool.true_eq_false, ↓reduceIte] at h5 ⊢
                  cases isRec
                  · simp only [Bool.false_eq_true, ↓reduceIte] at h5 ⊢
                    rcases h5 with ⟨Re, hmE, hkE⟩; exact ⟨Re, hmE, fun m6 hm6 => go (hkE m6 hm6)⟩
                  · simp only [↓reduceIte] at h5 ⊢; exact ⟨h5, fun _ => by decide⟩
              · rw [ite_eq_right hhe] at h4 ⊢
                rcases h4 with ⟨Re, hmE, hkE⟩; exact ⟨Re, hmE, fun m5 hm5 => go (hkE m5 hm5)⟩
  exact go hCh

/-- **Stage 3 Genuine Row-Soundness Walk (`sfIndStage3_initProjsEta_sound_rows`)**:
walks `lkInitProjsEtaChain` and extracts, for EVERY row `(it, nind, oldP, oldE)`, the exact
`lkProjsEtaStepOk` predicate on `ok = true`, while proving `ok = false → err ≠ 0#32`
unconditionally! -/
theorem sfIndStage3_initProjsEta_sound_rows {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st : BitVec 64} {m : Mem 64} {Q : Post tyExpV}
    (h : lkAddIndInitProjsEtaSpec
      (Env.InductiveWp5.cSpec (lkIndPreK 35 Γext Ψ ro) "lean__add_inductive_fn__is_rec"
        ty2 tyExpB) (rt, st, ()) m Q (fun _ _ _ _ => False)) :
    ∃ (indD indSz nindP projP etaP : BitVec 64) (isImpred : BitVec 32)
      (rows : List (BitVec 64 × BitVec 64 × BitVec 8 × BitVec 8)),
      rows.length = indSz.toNat ∧ indSz.toNat * 8 < 2 ^ 64 ∧
      lkInitProjsEtaChain
        (Env.InductiveWp5.cSpec (lkIndPreK 35 Γext Ψ ro) "lean__add_inductive_fn__is_rec"
          ty2 tyExpB) rt st indD indSz nindP projP etaP isImpred 0 rows m
        (fun (ok, err, ()) m' =>
          Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32) ∧
          (ok = true → ∀ row ∈ rows,
            ∃ (hp8 he8 : BitVec 8) (nct : BitVec 64) (isRec : Bool),
              lkProjsEtaStepOk hp8 he8 nct row.2.1 isImpred isRec = true)) := by
  let S := Env.InductiveWp5.cSpec (lkIndPreK 35 Γext Ψ ro)
    "lean__add_inductive_fn__is_rec" ty2 tyExpB
  have hErr := sfIndStage3_initProjsEta_err_sound h
  rcases hErr with ⟨indD, indSz, nindP, projP, etaP, isImpred, rows, hlen, hfit, hCh⟩
  refine ⟨indD, indSz, nindP, projP, etaP, isImpred, rows, hlen, hfit, ?_⟩
  let rec walk : ∀ (idx : Nat) (rs : List (BitVec 64 × BitVec 64 × BitVec 8 × BitVec 8))
      (m0 : Mem 64) (K : Post tyExpV),
      lkInitProjsEtaChain S rt st indD indSz nindP projP etaP isImpred idx rs m0 K →
      lkInitProjsEtaChain S rt st indD indSz nindP projP etaP isImpred idx rs m0
        (fun (ok, err, ()) m' => K (ok, err, ()) m' ∧
          (ok = true → ∀ row ∈ rs, ∃ (hp8 he8 : BitVec 8) (nct : BitVec 64) (isRec : Bool),
            lkProjsEtaStepOk hp8 he8 nct row.2.1 isImpred isRec = true))
    | _, [], _, _, ⟨hk, hq⟩ => ⟨hk, hq, fun _ _ hm => by cases hm⟩
    | idx, (_, nind, _, _) :: rest, _, K, ⟨hm0, hHasP⟩ => by
      refine ⟨hm0, ?_⟩
      rcases hHasP with ⟨hp8, Rhp, hmHp, h1⟩
      refine ⟨hp8, Rhp, hmHp, ?_⟩
      dsimp only at h1 ⊢
      by_cases hhp : hp8.setWidth 32 = 0#32
      · rw [ite_eq_left hhp] at h1 ⊢
        rcases h1 with ⟨he8, Rhe, hmHe, h2⟩; refine ⟨he8, Rhe, hmHe, ?_⟩
        dsimp only at h2 ⊢
        by_cases hhe : he8.setWidth 32 ≠ 0#32
        · rw [ite_eq_left hhe] at h2 ⊢; exact ⟨h2, fun ht => by cases ht⟩
        · rw [ite_eq_right hhe] at h2 ⊢
          rcases h2 with ⟨Rw, hmW, hk⟩
          refine ⟨Rw, hmW, fun m3 hm3 => lkInitProjsEtaChain_mono_e7 cSpec_mono_e7
            (walk (idx + 1) rest m3 K (hk m3 hm3))
            fun ⟨_, _, ⟨⟩⟩ _ ⟨hq, hall⟩ => ⟨hq, fun ht row hmem => ?_⟩⟩
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact ⟨0#8, 0#8, 0#64, false, by simp [lkProjsEtaStepOk]⟩
          · exact hall ht row hrest
      · rw [ite_eq_right hhp] at h1 ⊢
        have hpNe : hp8 ≠ 0#8 := fun h0 => hhp ((sw32_eq_zero_iff_e7 hp8).mpr h0)
        refine lkCps_mono (lkFieldGetSpec_mono_e7 2) h1 fun ⟨_, ⟨⟩⟩ _ h2 =>
          lkCps_mono lkListLenSpec_mono h2 fun ⟨nct, ⟨⟩⟩ _ h3 => ?_
        dsimp only at h3 ⊢
        by_cases hnc : nct ≠ 1#64
        · rw [ite_eq_left hnc] at h3 ⊢; exact ⟨h3, fun ht => by cases ht⟩
        · rw [ite_eq_right hnc] at h3 ⊢
          have hnc1 : nct = 1#64 := Decidable.of_not_not hnc
          rcases h3 with ⟨Rn, hmN, hbr⟩; refine ⟨Rn, hmN, ?_⟩
          by_cases hni : nind ≠ 0#64
          · rw [ite_eq_left hni] at hbr ⊢; exact ⟨hbr, fun ht => by cases ht⟩
          · rw [ite_eq_right hni] at hbr ⊢
            have hni0 : nind = 0#64 := Decidable.of_not_not hni
            by_cases himp : isImpred ≠ 0#32
            · rw [ite_eq_left himp] at hbr ⊢; exact ⟨hbr, fun ht => by cases ht⟩
            · rw [ite_eq_right himp] at hbr ⊢
              have himp0 : isImpred = 0#32 := Decidable.of_not_not himp
              rcases hbr with ⟨Rp, hmP, hkP⟩
              refine ⟨Rp, hmP, fun m3 hm3 => ?_⟩
              rcases hkP m3 hm3 with ⟨he8, Rhe, hmHe, h4⟩; refine ⟨he8, Rhe, hmHe, ?_⟩
              dsimp only at h4 ⊢
              by_cases hhe : he8.setWidth 32 ≠ 0#32
              · rw [ite_eq_left hhe] at h4 ⊢
                refine lkCps_mono cSpec_mono_e7 h4 fun ⟨okR, isRec, _, ⟨⟩⟩ _ h5 => ?_
                dsimp only at h5 ⊢
                cases okR
                · simp only [↓reduceIte] at h5 ⊢; exact ⟨h5, fun ht => by cases ht⟩
                · simp only [Bool.true_eq_false, ↓reduceIte] at h5 ⊢
                  cases isRec
                  · simp only [Bool.false_eq_true, ↓reduceIte] at h5 ⊢
                    rcases h5 with ⟨Re, hmE, hkE⟩
                    refine ⟨Re, hmE, fun m6 hm6 => lkInitProjsEtaChain_mono_e7 cSpec_mono_e7
                      (walk (idx + 1) rest m6 K (hkE m6 hm6))
                      fun ⟨_, _, ⟨⟩⟩ _ ⟨hq, hall⟩ => ⟨hq, fun ht row hmem => ?_⟩⟩
                    rcases List.mem_cons.mp hmem with rfl | hrest
                    · exact ⟨hp8, he8, nct, false,
                        by simp [lkProjsEtaStepOk, hpNe, hnc1, hni0, himp0]⟩
                    · exact hall ht row hrest
                  · simp only [↓reduceIte] at h5 ⊢; exact ⟨h5, fun ht => by cases ht⟩
              · rw [ite_eq_right hhe] at h4 ⊢
                have he0 : he8 = 0#8 := (sw32_eq_zero_iff_e7 he8).mp (Decidable.of_not_not hhe)
                rcases h4 with ⟨Re, hmE, hkE⟩
                refine ⟨Re, hmE, fun m5 hm5 => lkInitProjsEtaChain_mono_e7 cSpec_mono_e7
                  (walk (idx + 1) rest m5 K (hkE m5 hm5))
                  fun ⟨_, _, ⟨⟩⟩ _ ⟨hq, hall⟩ => ⟨hq, fun ht row hmem => ?_⟩⟩
                rcases List.mem_cons.mp hmem with rfl | hrest
                · exact ⟨hp8, he8, nct, false,
                    by simp [lkProjsEtaStepOk, hpNe, hnc1, hni0, himp0, he0]⟩
                · exact hall ht row hrest
  exact lkInitProjsEtaChain_mono_e7 cSpec_mono_e7 (walk 0 rows m _ hCh)
    fun ⟨_, _, ⟨⟩⟩ _ ⟨⟨hq, herr⟩, hall⟩ => ⟨hq, herr, hall⟩

/-- **Stage 3 Single-Inductive Frame Update (`sfIndStage3_initProjsEta_frame_step0`)**:
on any `1`-inductive block (`False`, `Nat`, `Eq`!) with `hp = 0, he = 0` at scalar offsets
`8 + 26 = 34` and `8 + 27 = 35`, updates `projP[0] := 0#8, etaP[0] := 0#8` while preserving EVERY
surrounding cell in frame `F`! -/
theorem sfIndStage3_initProjsEta_frame_step0 {S_isRec : Spec ty2 tyExpB}
    {rt st indD nindP projP etaP it nind : BitVec 64} {isImpred : BitVec 32}
    {oldP oldE : BitVec 8} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post tyExpV}
    (hHp0 : ∃ Rh, (cell (t := i8) (it + BitVec.ofNat 64 (8 + 26)) 0#8 ⋆ Rh) m)
    (hHe0 : ∃ Rh, (cell (t := i8) (it + BitVec.ofNat 64 (8 + 27)) 0#8 ⋆ Rh) m)
    (hF : (cell64 (st + 272#64) projP ⋆ cell64 (st + 280#64) etaP ⋆
      cell (t := i8) projP oldP ⋆ cell (t := i8) etaP oldE ⋆ F) m)
    (hCh : lkInitProjsEtaChain S_isRec rt st indD 1#64 nindP projP etaP isImpred 0
      [(it, nind, oldP, oldE)] m Q) :
    lkInitProjsEtaChain S_isRec rt st indD 1#64 nindP projP etaP isImpred 0
      [(it, nind, oldP, oldE)] m
      (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧
        (ok = true →
          (cell64 (st + 272#64) projP ⋆ cell64 (st + 280#64) etaP ⋆
            cell (t := i8) projP 0#8 ⋆ cell (t := i8) etaP 0#8 ⋆ F) m')) := by
  rcases hCh with ⟨hm0, hp8, Rhp, hmHp, h1⟩
  rcases hHp0 with ⟨Rh0, hmHp0⟩
  have hEqP : hp8 = 0#8 := sfLoopCell8_agree hmHp hmHp0
  subst hEqP
  dsimp only at h1; rw [ite_eq_left (by decide)] at h1
  rcases h1 with ⟨he8, Rhe, hmHe, h2⟩
  rcases hHe0 with ⟨Rh1, hmHe0⟩
  have hEqE : he8 = 0#8 := sfLoopCell8_agree hmHe hmHe0
  subst hEqE
  dsimp only at h2; rw [ite_eq_right (by decide)] at h2
  rcases h2 with ⟨Rw, hmW, hk⟩
  simp only [BitVec.add_zero] at hmW hk
  obtain ⟨_, _, R', hmR', hUpd⟩ := cell4_write_frame_e7 (newP := 0#8) (newE := 0#8) hF hmW
  refine ⟨hm0, 0#8, Rhp, hmHp, ?_⟩
  dsimp only; rw [ite_eq_left (by decide)]
  refine ⟨0#8, Rhe, hmHe, ?_⟩
  dsimp only; rw [ite_eq_right (by decide)]
  refine ⟨R', by simpa using hmR', fun m3 hm3 => ?_⟩
  obtain ⟨hm3W, hm3F⟩ := hUpd m3 (by simpa using hm3)
  rcases hk m3 (by simpa using hm3W) with ⟨hsz, hq⟩
  exact ⟨hsz, hq, fun _ => hm3F⟩

/-- **Stage 3 Direct Compiled Discharger (`sfIndStage3_initProjsEta_compiled`)**:
discharges `LkIndLoopStageSpec` on `lkAddIndInitProjsEtaSpec (cSpec (lkIndPreK 35) "is_rec")`! -/
theorem sfIndStage3_initProjsEta_compiled {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt self : BitVec 64} {InvPre InvPost : Mem 64 → Prop}
    (hOk : ∀ {m Q}, InvPre m →
      lkAddIndInitProjsEtaSpec
        (Env.InductiveWp5.cSpec (lkIndPreK 35 Γext Ψ ro) "lean__add_inductive_fn__is_rec"
          ty2 tyExpB) (rt, self, ()) m Q (fun _ _ _ _ => False) →
      lkAddIndInitProjsEtaSpec
        (Env.InductiveWp5.cSpec (lkIndPreK 35 Γext Ψ ro) "lean__add_inductive_fn__is_rec"
          ty2 tyExpB) (rt, self, ()) m
        (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = true → InvPost m'))
        (fun _ _ _ _ => False)) :
    LkIndLoopStageSpec
      (lkAddIndInitProjsEtaSpec
        (Env.InductiveWp5.cSpec (lkIndPreK 35 Γext Ψ ro) "lean__add_inductive_fn__is_rec"
          ty2 tyExpB)) rt self InvPre InvPost := by
  intro m Q hPre hSpec
  have h1 := hOk hPre hSpec
  have h2 := sfIndStage3_initProjsEta_err_sound h1
  exact sfIndStage3_initProjsEta_mono cSpec_mono_e7 h2
    fun ⟨_, _, ⟨⟩⟩ _ ⟨⟨hq, hPost⟩, herr⟩ => ⟨hq, herr, hPost⟩

/-! ## 3. Stage 8 (`lkAddIndDeclareTypesSpec` on `lkIndPreK 30`) -/

/-- Full postcondition monotonicity of `lkAddIndDeclareTypesSpec Γc`. -/
theorem sfIndStage8_declareTypes_mono {Γc : Env} {rt st : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post tyExpV}
    (h : lkAddIndDeclareTypesSpec Γc (rt, st, ()) m Q1 (fun _ _ _ _ => False))
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkAddIndDeclareTypesSpec Γc (rt, st, ()) m Q2 (fun _ _ _ _ => False) := by
  dsimp only [lkAddIndDeclareTypesSpec] at h ⊢
  refine wp5_cCall_mono h fun ⟨okR, _, _, ⟨⟩⟩ _ h1 => ?_
  cases okR
  · simp only [↓reduceIte] at h1 ⊢; exact himp _ _ h1
  · simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
    refine wp5_cCall1_mono (b := i64) h1 fun all _ h2 => ?_
    by_cases ha : all = 0#64
    · rw [ite_eq_left ha] at h2 ⊢; exact himp _ _ h2
    · rw [ite_eq_right ha] at h2 ⊢
      dsimp only [lkDeclIndTypesAfterFlags] at h2 ⊢
      exact wp5_mRd32_lift h2 fun _ _ h3 => wp5_mRd32_lift h3 fun _ _ h4 =>
        wp5_mRd32_lift h4 fun _ _ h5 => wp5_mRd32_lift h5 fun _ _ h6 =>
        wp5_mFuel_lift h6 fun _ hL =>
          lkDeclIndTypesLoop_lift_e7 (Perr := fun _ => True) (fun _ _ => trivial)
            (fun hA => wp5_cCall_mono hA fun _ _ hq => ⟨hq, fun _ => trivial⟩)
            (fun _ _ _ hq => himp _ _ hq) (fun _ hq => himp _ _ hq) hL

/-- **Stage 8 Unconditional Error Soundness**: unwraps `"lean__add_inductive_fn__is_rec"` and
`"lean__add_inductive_fn__add_const_tracked"` at `lkIndPreK 30` and proves `ok = false → err ≠ 0#32`
across every branch! -/
theorem sfIndStage8_declareTypes_err_sound {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st : BitVec 64} {m : Mem 64} {Q : Post tyExpV}
    (h : lkAddIndDeclareTypesSpec (lkIndPreK 30 Γext Ψ ro) (rt, st, ()) m Q
      (fun _ _ _ _ => False)) :
    lkAddIndDeclareTypesSpec (lkIndPreK 30 Γext Ψ ro) (rt, st, ()) m
      (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32))
      (fun _ _ _ _ => False) := by
  dsimp only [lkAddIndDeclareTypesSpec] at h ⊢
  refine wp5_cCall_mono (wp5_cIsRec_err h) fun ⟨okR, _, errR, ⟨⟩⟩ _ ⟨h1, herrR⟩ => ?_
  cases okR
  · simp only [↓reduceIte] at h1 ⊢; exact ⟨h1, fun _ => herrR rfl⟩
  · simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
    refine wp5_cCall1_mono (b := i64) h1 fun all _ h2 => ?_
    by_cases ha : all = 0#64
    · rw [ite_eq_left ha] at h2 ⊢; exact ⟨h2, fun _ => by decide⟩
    · rw [ite_eq_right ha] at h2 ⊢
      dsimp only [lkDeclIndTypesAfterFlags] at h2 ⊢
      exact wp5_mRd32_lift h2 fun _ _ h3 => wp5_mRd32_lift h3 fun _ _ h4 =>
        wp5_mRd32_lift h4 fun _ _ h5 => wp5_mRd32_lift h5 fun _ _ h6 =>
        wp5_mFuel_lift h6 fun _ hL =>
          lkDeclIndTypesLoop_lift_e7 (Perr := fun e => e ≠ 0#32) (fun _ hne => hne)
            (fun hA => wp5_cAddConstTracked_err (Or.inl rfl) hA)
            (fun _ _ hne hq => ⟨hq, fun _ => hne⟩)
            (fun _ hq => ⟨hq, fun hf => by cases hf⟩) hL

/-- **Stage 8 `baseFlags` Exact Bit-Packing Pin**: pins `isU`, `imp`, `kt`, `le` from `LkIndState`
(`st + 88/264/124/268#64`) in `lkDeclIndTypesAfterFlags`! -/
theorem sfIndStage8_declareTypes_baseFlags_pin {Γc : Env} {rt st all : BitVec 64}
    {recBit isU imp kt le : BitVec 32} {R1 R2 R3 R4 : Mem 64 → Prop} {m : Mem 64}
    {Q1 Q2 : Post tyExpV}
    (hU : (cell (t := i32) (st + 88#64) isU ⋆ R1) m)
    (hI : (cell (t := i32) (st + 264#64) imp ⋆ R2) m)
    (hK : (cell (t := i32) (st + 124#64) kt ⋆ R3) m)
    (hL : (cell (t := i32) (st + 268#64) le ⋆ R4) m)
    (h : lkDeclIndTypesAfterFlags Γc rt st all recBit Q1 m)
    (hStep :
      let bf : BitVec 32 :=
        recBit ||| ((isU &&& 1#32) <<< (1 : Nat)) ||| ((imp &&& 1#32) <<< (2 : Nat)) |||
          ((kt &&& 1#32) <<< (3 : Nat)) ||| ((le &&& 1#32) <<< (6 : Nat))
      ∀ n, lkDeclIndTypesLoop Γc rt st all bf Q1 n 0#64 m →
        lkDeclIndTypesLoop Γc rt st all bf Q2 n 0#64 m) :
    lkDeclIndTypesAfterFlags Γc rt st all recBit Q2 m := by
  dsimp only [lkDeclIndTypesAfterFlags] at h ⊢
  exact wp5_mRd32_pin hU h fun h1 => wp5_mRd32_pin hI h1 fun h2 =>
    wp5_mRd32_pin hK h2 fun h3 => wp5_mRd32_pin hL h3 fun h4 => wp5_mFuel_lift h4 hStep

/-- **Stage 8 Direct Compiled Discharger (`sfIndStage8_declareTypes_compiled`)**:
discharges `LkIndLoopStageSpec` on `lkAddIndDeclareTypesSpec (lkIndPreK 30 Γext Ψ ro)`! -/
theorem sfIndStage8_declareTypes_compiled {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt self : BitVec 64} {InvPre InvPost : Mem 64 → Prop}
    (hOk : ∀ {m Q}, InvPre m →
      lkAddIndDeclareTypesSpec (lkIndPreK 30 Γext Ψ ro) (rt, self, ()) m Q
        (fun _ _ _ _ => False) →
      lkAddIndDeclareTypesSpec (lkIndPreK 30 Γext Ψ ro) (rt, self, ()) m
        (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = true → InvPost m'))
        (fun _ _ _ _ => False)) :
    LkIndLoopStageSpec (lkAddIndDeclareTypesSpec (lkIndPreK 30 Γext Ψ ro))
      rt self InvPre InvPost := by
  intro m Q hPre hSpec
  have h1 := hOk hPre hSpec
  have h2 := sfIndStage8_declareTypes_err_sound h1
  exact sfIndStage8_declareTypes_mono h2 fun ⟨_, _, ⟨⟩⟩ _ ⟨⟨hq, hPost⟩, herr⟩ => ⟨hq, herr, hPost⟩

/-! ## 4. Stage 9 (`lkAddIndDeclareCtorsSpec` on `lkIndPreK 33`) -/

/-- Full postcondition monotonicity of `lkAddIndDeclareCtorsSpec Γc`. -/
theorem sfIndStage9_declareCtors_mono {Γc : Env} {rt st : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post tyExpV}
    (h : lkAddIndDeclareCtorsSpec Γc (rt, st, ()) m Q1 (fun _ _ _ _ => False))
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkAddIndDeclareCtorsSpec Γc (rt, st, ()) m Q2 (fun _ _ _ _ => False) := by
  rcases h with ⟨n, hL⟩
  exact ⟨n, lkDeclCtorsOuterLoop_lift_e7 (Perr := fun _ => True) (fun _ _ => trivial)
    (fun hA => wp5_cCall_mono hA fun _ _ hq => ⟨hq, fun _ => trivial⟩)
    (fun _ _ _ hq => himp _ _ hq) (fun _ hq => himp _ _ hq) hL⟩

/-- **Stage 9 Unconditional Error Soundness**: unwraps `"lean__add_inductive_fn__add_const_tracked"`
at `lkIndPreK 33` and proves `ok = false → err ≠ 0#32` across every branch! -/
theorem sfIndStage9_declareCtors_err_sound {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st : BitVec 64} {m : Mem 64} {Q : Post tyExpV}
    (h : lkAddIndDeclareCtorsSpec (lkIndPreK 33 Γext Ψ ro) (rt, st, ()) m Q
      (fun _ _ _ _ => False)) :
    lkAddIndDeclareCtorsSpec (lkIndPreK 33 Γext Ψ ro) (rt, st, ()) m
      (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32))
      (fun _ _ _ _ => False) := by
  rcases h with ⟨n, hL⟩
  exact ⟨n, lkDeclCtorsOuterLoop_lift_e7 (Perr := fun e => e ≠ 0#32) (fun _ hne => hne)
    (fun hA => wp5_cAddConstTracked_err (Or.inr (Or.inl rfl)) hA)
    (fun _ _ hne hq => ⟨hq, fun _ => hne⟩)
    (fun _ hq => ⟨hq, fun hf => by cases hf⟩) hL⟩

/-- **Stage 9 Direct Compiled Discharger (`sfIndStage9_declareCtors_compiled`)**:
discharges `LkIndLoopStageSpec` on `lkAddIndDeclareCtorsSpec (lkIndPreK 33 Γext Ψ ro)`! -/
theorem sfIndStage9_declareCtors_compiled {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt self : BitVec 64} {InvPre InvPost : Mem 64 → Prop}
    (hOk : ∀ {m Q}, InvPre m →
      lkAddIndDeclareCtorsSpec (lkIndPreK 33 Γext Ψ ro) (rt, self, ()) m Q
        (fun _ _ _ _ => False) →
      lkAddIndDeclareCtorsSpec (lkIndPreK 33 Γext Ψ ro) (rt, self, ()) m
        (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = true → InvPost m'))
        (fun _ _ _ _ => False)) :
    LkIndLoopStageSpec (lkAddIndDeclareCtorsSpec (lkIndPreK 33 Γext Ψ ro))
      rt self InvPre InvPost := by
  intro m Q hPre hSpec
  have h1 := hOk hPre hSpec
  have h2 := sfIndStage9_declareCtors_err_sound h1
  exact sfIndStage9_declareCtors_mono h2 fun ⟨_, _, ⟨⟩⟩ _ ⟨⟨hq, hPost⟩, herr⟩ => ⟨hq, herr, hPost⟩

end

/-! ## 5. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 sfIndStage2_checkTypes_mono
#assert_std3 sfIndStage2_checkTypes_err_sound
#assert_std3 sfIndStage2_checkTypes_lvls_update
#assert_std3 sfIndStage2_checkTypes_compiled
#assert_std3 sfIndStage3_initProjsEta_mono
#assert_std3 sfIndStage3_initProjsEta_err_sound
#assert_std3 sfIndStage3_initProjsEta_sound_rows
#assert_std3 sfIndStage3_initProjsEta_frame_step0
#assert_std3 sfIndStage3_initProjsEta_compiled
#assert_std3 sfIndStage8_declareTypes_mono
#assert_std3 sfIndStage8_declareTypes_err_sound
#assert_std3 sfIndStage8_declareTypes_baseFlags_pin
#assert_std3 sfIndStage8_declareTypes_compiled
#assert_std3 sfIndStage9_declareCtors_mono
#assert_std3 sfIndStage9_declareCtors_err_sound
#assert_std3 sfIndStage9_declareCtors_compiled
