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
# Wave-E6 Inductive Loop Stages 7, 10, 11, & 12 (`InductiveWp6` Compiled Walkers)
(`SingleFile/UnivIndStagesLoops7Late`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
dischargers for the 4 compiled C0 mutating loop stages living in `InductiveWp6`:

1. **Stage 7 (`lkAddIndChkCtorsSpec (lkIndPreK 32 Γext Ψ ro)`)**:
   - `sfIndStage7_chkCtors_lift`, `sfIndStage7_chkCtors_err_sound`,
     `sfIndStage7_chkCtors_compiled`.
2. **Stage 10 (`lkAddIndMkRecInfosSpec (lkIndPreK 36 Γext Ψ ro)`)**:
   - `sfIndStage10_mkRecInfos_lift`, `sfIndStage10_mkRecInfos_err_sound`,
     `sfIndStage10_mkRecInfos_alloc_frame`, `sfIndStage10_mkRecInfos_compiled`.
3. **Stage 11 (`lkAddIndDeclRecsSpec (lkIndPreK 38 Γext Ψ ro)`)**:
   - `sfIndStage11_declareRecs_lift`, `sfIndStage11_declareRecs_err_sound`,
     `sfIndStage11_declareRecs_compiled`.
4. **Stage 12 (`lkAddIndChkRecsSpec (lkIndPreK 39 Γext Ψ ro)`)**:
   - `sfIndStage12_checkRecs_lift`, `sfIndStage12_checkRecs_err_sound`,
     `sfIndStage12_checkRecs_compiled`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Late

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Env
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs (CodeSpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp6
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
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
    throwError "SingleFile.UnivIndStagesLoops7Late leaked arch imports: {arch.toList}"

local notation "ty2" => ([i64, i64] : List Ty)
local notation "tyExpV" => ([Ty.bool, i32] : List Ty)

/-! ## 0. Private Empty-Context `t_kernel_rfl` Step-Disjointness Helpers -/

private theorem hni_tcCheck_32_l7 :
    ((((lkIndDecl6_fns ++ lkIndRem37_fns).take 32).drop 19).any
      fun g => g.name == "lean__add_inductive_fn__tc_check") = false := by t_kernel_rfl

private theorem hni_ensureType_32_l7 :
    ((((lkIndDecl6_fns ++ lkIndRem37_fns).take 32).drop 21).any
      fun g => g.name == "lean__add_inductive_fn__ensure_type") = false := by t_kernel_rfl

private theorem hni_isDefEq_32_l7 :
    ((((lkIndDecl6_fns ++ lkIndRem37_fns).take 32).drop 22).any
      fun g => g.name == "lean__add_inductive_fn__is_def_eq") = false := by t_kernel_rfl

private theorem hni_validApp_32_l7 :
    ((((lkIndDecl6_fns ++ lkIndRem37_fns).take 32).drop 23).any
      fun g => g.name == "lean__add_inductive_fn__is_valid_ind_app_i") = false := by t_kernel_rfl

private theorem hni_whnf_36_l7 :
    ((((lkIndDecl6_fns ++ lkIndRem37_fns).take 36).drop 17).any
      fun g => g.name == "lean__add_inductive_fn__whnf") = false := by t_kernel_rfl

private theorem hni_infer_36_l7 :
    ((((lkIndDecl6_fns ++ lkIndRem37_fns).take 36).drop 18).any
      fun g => g.name == "lean__add_inductive_fn__infer_type") = false := by t_kernel_rfl

private theorem hni_getIdxs_36_l7 :
    ((((lkIndDecl6_fns ++ lkIndRem37_fns).take 36).drop 27).any
      fun g => g.name == "lean__add_inductive_fn__get_I_indices") = false := by t_kernel_rfl

private theorem hni_isRecArg_36_l7 :
    ((((lkIndDecl6_fns ++ lkIndRem37_fns).take 36).drop 28).any
      fun g => g.name == "lean__add_inductive_fn__is_rec_argument") = false := by t_kernel_rfl

private theorem hni_collectCs_38_l7 :
    (((lkIndDecl6_fns ++ lkIndRem37_fns).take 38).any
      fun g => g.name == "lean__add_inductive_fn__collect_Cs") = false := by t_kernel_rfl

private theorem hni_collectMinors_38_l7 :
    (((lkIndDecl6_fns ++ lkIndRem37_fns).take 38).any
      fun g => g.name == "lean__add_inductive_fn__collect_minor_premises") = false := by
  t_kernel_rfl

private theorem hni_collectCs_39_l7 :
    (((lkIndDecl6_fns ++ lkIndRem37_fns).take 39).any
      fun g => g.name == "lean__add_inductive_fn__collect_Cs") = false := by t_kernel_rfl

private theorem hni_collectMinors_39_l7 :
    (((lkIndDecl6_fns ++ lkIndRem37_fns).take 39).any
      fun g => g.name == "lean__add_inductive_fn__collect_minor_premises") = false := by
  t_kernel_rfl

private theorem hni_getIdxs_39_l7 :
    ((((lkIndDecl6_fns ++ lkIndRem37_fns).take 39).drop 27).any
      fun g => g.name == "lean__add_inductive_fn__get_I_indices") = false := by t_kernel_rfl

/-! ## 0b. Private Stage 7 / 10 / 11 / 12 Loop-Lift Helpers -/

private theorem chkCtorsPiLoop_lift_l7 {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (hΨm : CodeSpecMono (Ψ ro)) {rt self idx : BitVec 64}
    {e1 e2 : BitVec 32 → BitVec 64 → Mem 64 → Prop} {d1 d2 : BitVec 64 → Mem 64 → Prop} :
    ∀ {n : Nat} {t i : BitVec 64} {m : Mem 64},
      lkAddIndChkCtorsPiLoop (lkIndPreK 32 Γext Ψ ro) rt self idx e1 d1 n t i m →
      (∀ e tc m', e ≠ 0#32 → e1 e tc m' → e2 e tc m') →
      (∀ tEnd m', d1 tEnd m' → d2 tEnd m') →
      lkAddIndChkCtorsPiLoop (lkIndPreK 32 Γext Ψ ro) rt self idx e2 d2 n t i m
  | 0, _, _, _, h, _, _ => False.elim h
  | n + 1, t, i, m, h, he, hd => by
    let Γ := lkIndPreK 32 Γext Ψ ro
    dsimp only [lkAddIndChkCtorsPiLoop] at h ⊢
    refine wp6_cCall1_mono (b := i32) h fun tag m0 h0 => ?_
    by_cases ht : tag ≠ 7#32
    · rw [ite_eq_left ht] at h0 ⊢; exact hd t m0 h0
    · rw [ite_eq_right ht] at h0 ⊢
      refine wp6_cCall1_mono (b := i64) h0 fun dom _ h1 => wp6_mRd64_lift h1 fun nparams _ h2 => ?_
      by_cases hlt : i.ult nparams = true
      · rw [ite_eq_left hlt] at h2 ⊢
        refine wp6_mArrAt_lift h2 fun _ h3 => wp6_cCall1_mono (b := i64) h3 fun _ _ h4 =>
          wp6_cCall1_mono (b := i64) h4 fun _ _ h5 =>
          wp6_cDefEq_err (k := 32) (by omega) hni_isDefEq_32_l7 hΨm h5
            (fun e m' hne => he e t m' hne) fun deq _ h6 => ?_
        cases deq
        · simp only [↓reduceIte] at h6 ⊢; exact he 8#32 t _ (by decide) h6
        · simp only [Bool.true_eq_false, ↓reduceIte] at h6 ⊢
          exact wp6_cCall1_mono (b := i64) h6 fun _ _ h7 => wp6_mArrAt_lift h7 fun _ h8 =>
            wp6_cAdopt_err h8 (fun e m' hne => he e t m' hne) fun _ _ h9 =>
            wp6_cDec_mono h9 fun _ h10 => chkCtorsPiLoop_lift_l7 hΨm h10 he hd
      · rw [ite_eq_right hlt] at h2 ⊢
        refine wp6_cEnsureType_err (k := 32) (by omega) hni_ensureType_32_l7 hΨm h2
          (fun e m' hne => he e t m' hne) fun s _ h3 => ?_
        have hErrS : ∀ e m', e ≠ 0#32 →
            Env.InductiveWp6.cDec Γ rt s (e1 e t) m' →
            Env.InductiveWp6.cDec Γ rt s (e2 e t) m' :=
          fun e _ hne hA => wp6_cDec_mono hA (he e t · hne)
        have hAfterPos : ∀ mA,
            (Env.InductiveWp6.cMkLocFor Γ self t (fun e => Env.InductiveWp6.cDec Γ rt s (e1 e t))
              fun loc => Env.InductiveWp6.cGet Γ t 2#32 fun body =>
              Env.InductiveWp6.cInst1 Γ rt body loc
                (fun e => Env.InductiveWp6.cDecs Γ rt [loc, s] (e1 e t)) fun inst =>
              Env.InductiveWp6.cDecs Γ rt [t, loc, s] <|
                lkAddIndChkCtorsPiLoop Γ rt self idx e1 d1 n inst (i + 1#64)) mA →
            (Env.InductiveWp6.cMkLocFor Γ self t (fun e => Env.InductiveWp6.cDec Γ rt s (e2 e t))
              fun loc => Env.InductiveWp6.cGet Γ t 2#32 fun body =>
              Env.InductiveWp6.cInst1 Γ rt body loc
                (fun e => Env.InductiveWp6.cDecs Γ rt [loc, s] (e2 e t)) fun inst =>
              Env.InductiveWp6.cDecs Γ rt [t, loc, s] <|
                lkAddIndChkCtorsPiLoop Γ rt self idx e2 d2 n inst (i + 1#64)) mA := fun _ hA =>
          wp6_cAdopt_err hA hErrS fun loc _ hB => wp6_cCall1_mono (b := i64) hB fun _ _ hC =>
            wp6_cAdopt_err hC (fun e _ hne hD => wp6_cDecs_mono hD (he e t · hne)) fun _ _ hD =>
            wp6_cDecs_mono hD fun _ hE => chkCtorsPiLoop_lift_l7 hΨm hE he hd
        have hAfterImp : ∀ mA,
            (Env.InductiveWp6.mRd32 (self + 88#64) fun iu m3 =>
              if iu = 0#32 then Env.InductiveWp6.cWrapRc Γ "lk_ind_check_positivity" ty2
                (self, dom, ()) (fun e => Env.InductiveWp6.cDec Γ rt s (e1 e t))
                (Env.InductiveWp6.cMkLocFor Γ self t
                  (fun e => Env.InductiveWp6.cDec Γ rt s (e1 e t))
                  fun loc => Env.InductiveWp6.cGet Γ t 2#32 fun body =>
                  Env.InductiveWp6.cInst1 Γ rt body loc
                    (fun e => Env.InductiveWp6.cDecs Γ rt [loc, s] (e1 e t)) fun inst =>
                  Env.InductiveWp6.cDecs Γ rt [t, loc, s] <|
                    lkAddIndChkCtorsPiLoop Γ rt self idx e1 d1 n inst (i + 1#64)) m3
              else (Env.InductiveWp6.cMkLocFor Γ self t
                  (fun e => Env.InductiveWp6.cDec Γ rt s (e1 e t))
                  fun loc => Env.InductiveWp6.cGet Γ t 2#32 fun body =>
                  Env.InductiveWp6.cInst1 Γ rt body loc
                    (fun e => Env.InductiveWp6.cDecs Γ rt [loc, s] (e1 e t)) fun inst =>
                  Env.InductiveWp6.cDecs Γ rt [t, loc, s] <|
                    lkAddIndChkCtorsPiLoop Γ rt self idx e1 d1 n inst (i + 1#64)) m3) mA →
            (Env.InductiveWp6.mRd32 (self + 88#64) fun iu m3 =>
              if iu = 0#32 then Env.InductiveWp6.cWrapRc Γ "lk_ind_check_positivity" ty2
                (self, dom, ()) (fun e => Env.InductiveWp6.cDec Γ rt s (e2 e t))
                (Env.InductiveWp6.cMkLocFor Γ self t
                  (fun e => Env.InductiveWp6.cDec Γ rt s (e2 e t))
                  fun loc => Env.InductiveWp6.cGet Γ t 2#32 fun body =>
                  Env.InductiveWp6.cInst1 Γ rt body loc
                    (fun e => Env.InductiveWp6.cDecs Γ rt [loc, s] (e2 e t)) fun inst =>
                  Env.InductiveWp6.cDecs Γ rt [t, loc, s] <|
                    lkAddIndChkCtorsPiLoop Γ rt self idx e2 d2 n inst (i + 1#64)) m3
              else (Env.InductiveWp6.cMkLocFor Γ self t
                  (fun e => Env.InductiveWp6.cDec Γ rt s (e2 e t))
                  fun loc => Env.InductiveWp6.cGet Γ t 2#32 fun body =>
                  Env.InductiveWp6.cInst1 Γ rt body loc
                    (fun e => Env.InductiveWp6.cDecs Γ rt [loc, s] (e2 e t)) fun inst =>
                  Env.InductiveWp6.cDecs Γ rt [t, loc, s] <|
                    lkAddIndChkCtorsPiLoop Γ rt self idx e2 d2 n inst (i + 1#64)) m3) mA :=
          fun _ hA => wp6_mRd32_lift hA fun iu _ hB => by
            by_cases hiu : iu = 0#32
            · rw [ite_eq_left hiu] at hB ⊢; exact wp6_cWrapRc_err hB hErrS hAfterPos
            · rw [ite_eq_right hiu] at hB ⊢; exact hAfterPos _ hB
        refine wp6_mRd32_lift h3 fun imp _ h4 => ?_
        by_cases himp : imp = 0#32
        · rw [ite_eq_left himp] at h4 ⊢
          refine wp6_mRd64_lift h4 fun _ _ h5 => wp6_mRd64_lift h5 fun _ _ h6 =>
            wp6_cCall1_mono (b := i64) h6 fun _ _ h7 =>
            wp6_cCall1_mono (b := i32) h7 fun geq _ h8 => ?_
          by_cases hg2 : geq = 2#32
          · rw [ite_eq_left hg2] at h8 ⊢; exact hErrS 1#32 _ (by decide) h8
          · rw [ite_eq_right hg2] at h8 ⊢
            by_cases hg0 : geq = 0#32
            · rw [ite_eq_left hg0] at h8 ⊢; exact hErrS 11#32 _ (by decide) h8
            · rw [ite_eq_right hg0] at h8 ⊢; exact hAfterImp _ h8
        · rw [ite_eq_right himp] at h4 ⊢; exact hAfterImp _ h4

private theorem chkCtorsCtorLoop_lift_l7 {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (hΨm : CodeSpecMono (Ψ ro)) {rt self idx seen : BitVec 64}
    {e1 e2 : BitVec 32 → Mem 64 → Prop} {d1 d2 : Mem 64 → Prop} :
    ∀ {n : Nat} {cs : BitVec 64} {m : Mem 64},
      lkAddIndChkCtorsCtorLoop (lkIndPreK 32 Γext Ψ ro) rt self idx seen e1 d1 n cs m →
      (∀ e m', e ≠ 0#32 → e1 e m' → e2 e m') → (∀ m', d1 m' → d2 m') →
      lkAddIndChkCtorsCtorLoop (lkIndPreK 32 Γext Ψ ro) rt self idx seen e2 d2 n cs m
  | 0, _, _, h, _, _ => False.elim h
  | _ + 1, cs, _, h, he, hd => by
    let Γ := lkIndPreK 32 Γext Ψ ro
    dsimp only [lkAddIndChkCtorsCtorLoop] at h ⊢
    by_cases hnil : cs = 0#64 ∨ (cs &&& 1#64) ≠ 0#64
    · rw [ite_eq_left hnil] at h ⊢; exact hd _ h
    · rw [ite_eq_right hnil] at h ⊢
      refine wp6_cCall1_mono (b := i64) h fun _ _ h1 => wp6_cCall1_mono (b := i64) h1 fun _ _ h2 =>
        wp6_cCall1_mono (b := i64) h2 fun _ _ h3 => wp6_mRd64_lift h3 fun _ _ h4 =>
        wp6_cCall1_mono (b := i32) h4 fun dup _ h5 => ?_
      by_cases hdup : dup ≠ 0#32
      · rw [ite_eq_left hdup] at h5 ⊢; exact he 2#32 _ (by decide) h5
      · rw [ite_eq_right hdup] at h5 ⊢
        refine wp6_cPushV_err h5 he fun _ h6 => wp6_mRd64_lift h6 fun _ _ h7 =>
          wp6_mRd64_lift h7 fun _ _ h8 => wp6_cCall1_mono (b := i32) h8 fun has _ h9 => ?_
        by_cases hhas : has ≠ 0#32
        · rw [ite_eq_left hhas] at h9 ⊢; exact he 4#32 _ (by decide) h9
        · rw [ite_eq_right hhas] at h9 ⊢
          refine wp6_cStructChk_err h9 he fun _ h10 => ?_
          dsimp only [lkAddIndChkCtorsAfterStruct] at h10 ⊢
          refine wp6_cWrapRc_err h10 he fun _ h11 => wp6_mRd64_lift h11 fun _ _ h12 =>
            wp6_cTcCheck_err (k := 32) (by omega) hni_tcCheck_32_l7 hΨm h12 he fun chk _ h13 =>
            wp6_mLctxEnter_mono h13 fun sh sn _ h14 => wp6_cCall0_mono h14 fun _ ⟨np, hPi⟩ => ?_
          have hErrL : ∀ e tc m', e ≠ 0#32 →
              (Env.InductiveWp6.cDec Γ rt tc <|
                Env.InductiveWp6.mLctxExit Γ rt (self + 48#64) sh sn
                  (Env.InductiveWp6.cDec Γ rt chk (e1 e))) m' →
              (Env.InductiveWp6.cDec Γ rt tc <|
                Env.InductiveWp6.mLctxExit Γ rt (self + 48#64) sh sn
                  (Env.InductiveWp6.cDec Γ rt chk (e2 e))) m' := fun e _ _ hne hA =>
            wp6_cDec_mono hA fun _ hB => wp6_mLctxExit_mono hB fun _ hC =>
              wp6_cDec_mono hC (he e · hne)
          refine ⟨np, chkCtorsPiLoop_lift_l7 hΨm hPi hErrL fun tEnd _ hRet => ?_⟩
          refine wp6_cValidIndAppI_err (k := 32) (by omega) hni_validApp_32_l7 hRet
            (fun e _ hne => hErrL e tEnd _ hne) fun okRet _ h15 => ?_
          cases okRet
          · simp only [↓reduceIte] at h15 ⊢; exact hErrL 13#32 tEnd _ (by decide) h15
          · simp only [Bool.true_eq_false, ↓reduceIte] at h15 ⊢
            exact wp6_cDec_mono h15 fun _ h16 => wp6_mLctxExit_mono h16 fun _ h17 =>
              wp6_cCall1_mono (b := i64) h17 fun _ _ h18 =>
              wp6_cDec_mono h18 fun _ h19 => chkCtorsCtorLoop_lift_l7 hΨm h19 he hd

private theorem mkRecInfosInit_lift_l7 {Γc : Env} {self M : BitVec 64} {d1 d2 : Mem 64 → Prop} :
    ∀ {n : Nat} {k : BitVec 64} {m : Mem 64},
      lkAddIndMkRecInfosInit Γc self M d1 n k m → (∀ m', d1 m' → d2 m') →
      lkAddIndMkRecInfosInit Γc self M d2 n k m
  | 0, _, _, h, _ => False.elim h
  | _ + 1, k, _, h, hd => by
    dsimp only [lkAddIndMkRecInfosInit] at h ⊢
    by_cases hlt : k.ult M = false
    · rw [ite_eq_left hlt] at h ⊢; exact hd _ h
    · rw [ite_eq_right hlt] at h ⊢
      exact wp6_mRd64_lift h fun _ _ h1 => wp6_mWr64_lift h1 fun _ h2 =>
        wp6_mRecWr_lift h2 fun _ h3 => wp6_mRd64_lift h3 fun _ _ h4 =>
        wp6_cCall0_mono h4 fun _ h5 => wp6_mRd64_lift h5 fun _ _ h6 =>
        wp6_cCall0_mono h6 fun _ h7 => mkRecInfosInit_lift_l7 h7 hd

private theorem mkRecInfosP1Pi_lift_l7 {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (hΨm : CodeSpecMono (Ψ ro)) {rt self dIdx : BitVec 64}
    {e1 e2 : BitVec 32 → BitVec 64 → Mem 64 → Prop} {d1 d2 : BitVec 64 → Mem 64 → Prop} :
    ∀ {n : Nat} {t i : BitVec 64} {m : Mem 64},
      lkAddIndMkRecInfosP1Pi (lkIndPreK 36 Γext Ψ ro) rt self dIdx e1 d1 n t i m →
      (∀ e tc m', e ≠ 0#32 → e1 e tc m' → e2 e tc m') →
      (∀ tEnd m', d1 tEnd m' → d2 tEnd m') →
      lkAddIndMkRecInfosP1Pi (lkIndPreK 36 Γext Ψ ro) rt self dIdx e2 d2 n t i m
  | 0, _, _, _, h, _, _ => False.elim h
  | n + 1, t, i, _, h, he, hd => by
    let Γ := lkIndPreK 36 Γext Ψ ro
    dsimp only [lkAddIndMkRecInfosP1Pi] at h ⊢
    refine wp6_cCall1_mono (b := i32) h fun tag _ h0 => ?_
    by_cases ht : tag ≠ 7#32
    · rw [ite_eq_left ht] at h0 ⊢; exact hd t _ h0
    · rw [ite_eq_right ht] at h0 ⊢
      have hStepW : ∀ t1 mA,
          (Env.InductiveWp6.cWhnf Γ rt self t1 (fun e => e1 e t1) fun nw =>
            Env.InductiveWp6.cDec Γ rt t1 <|
              lkAddIndMkRecInfosP1Pi Γ rt self dIdx e1 d1 n nw (i + 1#64)) mA →
          (Env.InductiveWp6.cWhnf Γ rt self t1 (fun e => e2 e t1) fun nw =>
            Env.InductiveWp6.cDec Γ rt t1 <|
              lkAddIndMkRecInfosP1Pi Γ rt self dIdx e2 d2 n nw (i + 1#64)) mA := fun t1 _ hW =>
        wp6_cWhnf_err (k := 36) (by omega) hni_whnf_36_l7 hΨm hW
          (fun e _ hne => he e t1 _ hne) fun _ _ h1 =>
          wp6_cDec_mono h1 fun _ h2 => mkRecInfosP1Pi_lift_l7 hΨm h2 he hd
      refine wp6_mRd64_lift h0 fun nparams _ h1 => ?_
      by_cases hlt : i.ult nparams = true
      · rw [ite_eq_left hlt] at h1 ⊢
        exact wp6_cCall1_mono (b := i64) h1 fun _ _ h2 => wp6_mArrAt_lift h2 fun _ h3 =>
          wp6_cAdopt_err h3 (fun e _ hne => he e t _ hne) fun nxt _ h4 =>
          wp6_cDec_mono h4 (hStepW nxt)
      · rw [ite_eq_right hlt] at h1 ⊢
        refine wp6_cAdopt_err h1 (fun e _ hne => he e t _ hne) fun _ _ h2 =>
          wp6_mRd64_lift h2 fun _ _ h3 => wp6_cCall1_mono (b := i32) h3 fun rc _ h4 => ?_
        by_cases hrc : rc = 0#32
        · rw [ite_eq_left hrc] at h4 ⊢; exact wp6_cDec_mono h4 (he 1#32 t · (by decide))
        · rw [ite_eq_right hrc] at h4 ⊢
          exact wp6_cCall1_mono (b := i64) h4 fun _ _ h5 =>
            wp6_cAdopt_err h5 (fun e _ hne h6 => wp6_cDec_mono h6 (he e t · hne)) fun nxt _ h6 =>
            wp6_cDecs_mono h6 (hStepW nxt)

private theorem mkRecInfosP1Tail_lift_l7 {Γc : Env}
    {rt self M nmT nmMot ihStr dIdx tEnd : BitVec 64} {Q1 Q2 : Post tyExpV} {k1 k2 : Mem 64 → Prop}
    {m : Mem 64}
    (hE : ∀ e m', e ≠ 0#32 → Q1 (false, e, ()) m' → Q2 (false, e, ()) m')
    (hk : ∀ m', k1 m' → k2 m')
    (h : lkAddIndMkRecInfosP1Tail Γc rt self M nmT nmMot ihStr dIdx tEnd Q1 k1 m) :
    lkAddIndMkRecInfosP1Tail Γc rt self M nmT nmMot ihStr dIdx tEnd Q2 k2 m := by
  have hET : ∀ e m', e ≠ 0#32 →
      (Env.InductiveWp6.cDec Γc rt tEnd <|
        Env.InductiveWp6.cDecs Γc rt [ihStr, nmMot, nmT] fun m2 => Q1 (false, e, ()) m2) m' →
      (Env.InductiveWp6.cDec Γc rt tEnd <|
        Env.InductiveWp6.cDecs Γc rt [ihStr, nmMot, nmT] fun m2 => Q2 (false, e, ()) m2) m' :=
    fun e _ hne hA => wp6_cDec_mono hA fun _ hB => wp6_cDecs_mono hB (hE e · hne)
  dsimp only [lkAddIndMkRecInfosP1Tail] at h ⊢
  refine wp6_mArrAt_lift h fun _ h1 => wp6_mVecSzDOff_lift h1 fun _ _ h2 =>
    wp6_cAdopt_err h2 hET fun _ _ h3 => wp6_mRecAt_lift h3 fun _ h4 =>
    wp6_mRecAt_lift h4 fun _ h5 =>
    wp6_cAdopt_err h5 (fun e _ hne h6 => wp6_cDec_mono h6 (hET e · hne)) fun mty _ h6 =>
    wp6_cAdopt_err h6 (fun e _ hne h7 => wp6_cDecs_mono h7 (hET e · hne)) fun _ _ h7 =>
    wp6_mRecWr_lift h7 fun _ h8 => wp6_mRd64_lift h8 fun _ _ h9 => wp6_cCall0_mono h9 fun _ h10 =>
    wp6_mRd64_lift h10 fun _ _ h11 =>
    wp6_cAdopt_err h11 (fun e _ hne h12 => wp6_cDecs_mono h12 (hET e · hne)) fun cty _ h12 =>
    wp6_mWr64_lift h12 fun _ h13 =>
    wp6_cMkBind_err h13 (fun e _ hne h14 => wp6_cDecs_mono h14 (hET e · hne)) fun cty1 _ h14 =>
    wp6_mRecAt_lift h14 fun _ h15 => wp6_mRecAt_lift h15 fun _ h16 =>
    wp6_cMkBind_err h16 (fun e _ hne h17 => wp6_cDecs_mono h17 (hET e · hne)) fun cty2 _ h17 => ?_
  have hAfter : ∀ cnm mA,
      (Env.InductiveWp6.cMkLoc Γc self cnm cty2
        (fun e => Env.InductiveWp6.cDecs Γc rt [cnm, cty2, cty1, cty, 1#64, mty, 1#64]
          (Env.InductiveWp6.cDec Γc rt tEnd <|
            Env.InductiveWp6.cDecs Γc rt [ihStr, nmMot, nmT] fun m2 => Q1 (false, e, ()) m2))
        fun cfv => Env.InductiveWp6.mRd64 (self + 152#64) fun ri4 =>
          Env.InductiveWp6.mWr64 (ri4 + dIdx * 64#64) cfv <|
            Env.InductiveWp6.cDecs Γc rt [1#64, cnm, cty2, cty1, cty, 1#64, mty, 1#64, tEnd] k1)
        mA →
      (Env.InductiveWp6.cMkLoc Γc self cnm cty2
        (fun e => Env.InductiveWp6.cDecs Γc rt [cnm, cty2, cty1, cty, 1#64, mty, 1#64]
          (Env.InductiveWp6.cDec Γc rt tEnd <|
            Env.InductiveWp6.cDecs Γc rt [ihStr, nmMot, nmT] fun m2 => Q2 (false, e, ()) m2))
        fun cfv => Env.InductiveWp6.mRd64 (self + 152#64) fun ri4 =>
          Env.InductiveWp6.mWr64 (ri4 + dIdx * 64#64) cfv <|
            Env.InductiveWp6.cDecs Γc rt [1#64, cnm, cty2, cty1, cty, 1#64, mty, 1#64, tEnd] k2)
        mA := fun _ _ hA =>
    wp6_cAdopt_err hA (fun e _ hne hB => wp6_cDecs_mono hB (hET e · hne)) fun _ _ hB =>
      wp6_mRd64_lift hB fun _ _ hC => wp6_mWr64_lift hC fun _ hD => wp6_cDecs_mono hD hk
  by_cases hM : (1#64 : BitVec 64).ult M = true
  · rw [ite_eq_left hM] at h17 ⊢
    exact wp6_cAdopt_err h17 (fun e _ hne h18 => wp6_cDecs_mono h18 (hET e · hne)) fun cnmI _ h18 =>
      wp6_cDec_mono h18 (hAfter cnmI)
  · rw [ite_eq_right hM] at h17 ⊢
    exact wp6_cCall0_mono h17 fun _ h18 => wp6_cDec_mono h18 (hAfter nmMot)

private theorem mkRecInfosP2AfterXs_lift_l7 {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt self ihStr vVec uiObj xs xsh xsn uInf uTy : BitVec 64}
    {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (he : ∀ e m', e ≠ 0#32 → e1 e m' → e2 e m') (hk : ∀ m', k1 m' → k2 m')
    (h : lkAddIndMkRecInfosP2AfterXs (lkIndPreK 36 Γext Ψ ro) rt self ihStr vVec uiObj xs xsh xsn
      uInf uTy e1 k1 m) :
    lkAddIndMkRecInfosP2AfterXs (lkIndPreK 36 Γext Ψ ro) rt self ihStr vVec uiObj xs xsh xsn
      uInf uTy e2 k2 m := by
  let Γ := lkIndPreK 36 Γext Ψ ro
  have hEXs : ∀ e m', e ≠ 0#32 →
      (Env.InductiveWp6.cVecDel Γ rt xs <| Env.InductiveWp6.mLctxExit Γ rt (self + 48#64) xsh xsn <|
        Env.InductiveWp6.cDecs Γ rt [1#64, uTy, uInf] (e1 e)) m' →
      (Env.InductiveWp6.cVecDel Γ rt xs <| Env.InductiveWp6.mLctxExit Γ rt (self + 48#64) xsh xsn <|
        Env.InductiveWp6.cDecs Γ rt [1#64, uTy, uInf] (e2 e)) m' := fun e _ hne hA =>
    wp6_cVecDel_mono hA fun _ hB => wp6_mLctxExit_mono hB fun _ hC => wp6_cDecs_mono hC (he e · hne)
  dsimp only [lkAddIndMkRecInfosP2AfterXs] at h ⊢
  refine wp6_cAdopt_err h hEXs fun uIdxs _ h1 => ?_
  have hEU : ∀ e m', e ≠ 0#32 →
      Env.InductiveWp6.cVecDel Γ rt uIdxs (Env.InductiveWp6.cVecDel Γ rt xs <|
        Env.InductiveWp6.mLctxExit Γ rt (self + 48#64) xsh xsn <|
        Env.InductiveWp6.cDecs Γ rt [1#64, uTy, uInf] (e1 e)) m' →
      Env.InductiveWp6.cVecDel Γ rt uIdxs (Env.InductiveWp6.cVecDel Γ rt xs <|
        Env.InductiveWp6.mLctxExit Γ rt (self + 48#64) xsh xsn <|
        Env.InductiveWp6.cDecs Γ rt [1#64, uTy, uInf] (e2 e)) m' :=
    fun e _ hne hA => wp6_cVecDel_mono hA (hEXs e · hne)
  exact wp6_cGetIdxs_err (k := 36) (by omega) hni_getIdxs_36_l7 h1
    (fun ue _ hne => hEU (if ue = 13#32 then 12#32 else ue) _
      (by by_cases h13 : ue = 13#32; · rw [ite_eq_left h13]; decide
          · rw [ite_eq_right h13]; exact hne))
    fun _ _ h2 => wp6_mRd64_lift h2 fun _ _ h3 => wp6_mRd64_lift h3 fun _ _ h4 =>
    wp6_mVecSzD_lift h4 fun _ _ h5 => wp6_cAdopt_err h5 hEU fun _ _ h6 =>
    wp6_mVecSzD_lift h6 fun _ _ h7 =>
    wp6_cAdopt_err h7 (fun e _ hne h8 => wp6_cDec_mono h8 (hEU e · hne)) fun _ _ h8 =>
    wp6_cAdopt_err h8 (fun e _ hne h9 => wp6_cDecs_mono h9 (hEU e · hne)) fun _ _ h9 =>
    wp6_mVecSzD_lift h9 fun _ _ h10 =>
    wp6_cMkBind_err h10 (fun e _ hne h11 => wp6_cDecs_mono h11 (hEU e · hne)) fun _ _ h11 =>
    wp6_cDecs_mono h11 fun _ h12 => wp6_cVecDel_mono h12 fun _ h13 =>
    wp6_cVecDel_mono h13 fun _ h14 => wp6_mLctxExit_mono h14 fun _ h15 =>
    wp6_cCall1_mono (b := i64) h15 fun _ _ h16 => wp6_cCall1_mono (b := i64) h16 fun _ _ h17 =>
    wp6_cCall1_mono (b := i64) h17 fun _ _ h18 =>
    wp6_cAdopt_err h18 (fun e _ hne h19 => wp6_cDecs_mono h19 (he e · hne)) fun _ _ h19 =>
    wp6_cAdopt_err h19 (fun e _ hne h20 => wp6_cDecs_mono h20 (he e · hne)) fun _ _ h20 =>
    wp6_cPushV_err h20 (fun e _ hne h21 => wp6_cDecs_mono h21 (he e · hne)) fun _ h21 =>
    wp6_cDecs_mono h21 hk

private theorem mkRecInfosP2AfterUi_lift_l7 {Γc : Env}
    {rt self dIdx indNm cnm sh sn bu uVec vVec tEnd itIdxs cApp cs : BitVec 64}
    {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (he : ∀ e m', e ≠ 0#32 → e1 e m' → e2 e m') (hk : ∀ nxt m', k1 nxt m' → k2 nxt m')
    (h : lkAddIndMkRecInfosP2AfterUi Γc rt self dIdx indNm cnm sh sn bu uVec vVec tEnd itIdxs cApp
      cs e1 k1 m) :
    lkAddIndMkRecInfosP2AfterUi Γc rt self dIdx indNm cnm sh sn bu uVec vVec tEnd itIdxs cApp
      cs e2 k2 m := by
  have hEC : ∀ e m', e ≠ 0#32 →
      (Env.InductiveWp6.cDecs Γc rt [cApp, 1#64, 1#64, 1#64, 1#64] <|
        Env.InductiveWp6.cVecDel Γc rt itIdxs <| Env.InductiveWp6.cDec Γc rt tEnd <|
        Env.InductiveWp6.cVecDel Γc rt vVec <| Env.InductiveWp6.cVecDel Γc rt uVec <|
        Env.InductiveWp6.cVecDel Γc rt bu <|
        Env.InductiveWp6.mLctxExit Γc rt (self + 48#64) sh sn <|
        Env.InductiveWp6.cDec Γc rt 1#64 (e1 e)) m' →
      (Env.InductiveWp6.cDecs Γc rt [cApp, 1#64, 1#64, 1#64, 1#64] <|
        Env.InductiveWp6.cVecDel Γc rt itIdxs <| Env.InductiveWp6.cDec Γc rt tEnd <|
        Env.InductiveWp6.cVecDel Γc rt vVec <| Env.InductiveWp6.cVecDel Γc rt uVec <|
        Env.InductiveWp6.cVecDel Γc rt bu <|
        Env.InductiveWp6.mLctxExit Γc rt (self + 48#64) sh sn <|
        Env.InductiveWp6.cDec Γc rt 1#64 (e2 e)) m' := fun e _ hne hA =>
    wp6_cDecs_mono hA fun _ hB => wp6_cVecDel_mono hB fun _ hC => wp6_cDec_mono hC fun _ hD =>
      wp6_cVecDel_mono hD fun _ hE => wp6_cVecDel_mono hE fun _ hF =>
      wp6_cVecDel_mono hF fun _ hG => wp6_mLctxExit_mono hG fun _ hH =>
      wp6_cDec_mono hH (he e · hne)
  dsimp only [lkAddIndMkRecInfosP2AfterUi] at h ⊢
  refine wp6_mVecSzD_lift h fun _ _ h1 => wp6_cMkBind_err h1 hEC fun _ _ h2 =>
    wp6_mVecSzD_lift h2 fun _ _ h3 =>
    wp6_cMkBind_err h3 (fun e _ hne h4 => wp6_cDec_mono h4 (hEC e · hne)) fun _ _ h4 =>
    wp6_cDecs_mono h4 fun _ h5 => wp6_cVecDel_mono h5 fun _ h6 => wp6_cDec_mono h6 fun _ h7 =>
    wp6_cVecDel_mono h7 fun _ h8 => wp6_cVecDel_mono h8 fun _ h9 => wp6_cVecDel_mono h9 fun _ h10 =>
    wp6_mLctxExit_mono h10 fun _ h11 => wp6_mRd64_lift h11 fun _ _ h12 =>
    wp6_cCall1_mono (b := i64) h12 fun _ _ h13 =>
    wp6_cAdopt_err h13 (fun e _ hne h14 => wp6_cDec_mono h14 (he e · hne)) fun _ _ h14 =>
    wp6_cAdopt_err h14 (fun e _ hne h15 => wp6_cDecs_mono h15 (he e · hne)) fun _ _ h15 =>
    wp6_mRd64_lift h15 fun _ _ h16 => wp6_cCall1_mono (b := i32) h16 fun rc _ h17 => ?_
  by_cases hrc : rc = 0#32
  · rw [ite_eq_left hrc] at h17 ⊢; exact wp6_cDecs_mono h17 (he 1#32 · (by decide))
  · rw [ite_eq_right hrc] at h17 ⊢
    exact wp6_cCall1_mono (b := i64) h17 fun nxt _ h18 => wp6_cDecs_mono h18 (hk nxt)

private theorem mkRecInfosP2Ctor_lift_l7 {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (hΨm : CodeSpecMono (Ψ ro)) {rt self ihStr dIdx indNm : BitVec 64}
    {e1 e2 : BitVec 32 → Mem 64 → Prop} {d1 d2 : Mem 64 → Prop} :
    ∀ {n : Nat} {cs : BitVec 64} {m : Mem 64},
      lkAddIndMkRecInfosP2Ctor (lkIndPreK 36 Γext Ψ ro) rt self ihStr dIdx indNm e1 d1 n cs m →
      (∀ e m', e ≠ 0#32 → e1 e m' → e2 e m') → (∀ m', d1 m' → d2 m') →
      lkAddIndMkRecInfosP2Ctor (lkIndPreK 36 Γext Ψ ro) rt self ihStr dIdx indNm e2 d2 n cs m
  | 0, _, _, h, _, _ => False.elim h
  | _ + 1, cs, _, h, he, hd => by
    let Γ := lkIndPreK 36 Γext Ψ ro
    dsimp only [lkAddIndMkRecInfosP2Ctor] at h ⊢
    by_cases hnil : cs = 0#64 ∨ (cs &&& 1#64) ≠ 0#64
    · rw [ite_eq_left hnil] at h ⊢; exact hd _ h
    · rw [ite_eq_right hnil] at h ⊢
      refine wp6_recCtorEnter_err (k := 36) (by omega) hni_isRecArg_36_l7 hΨm h he
        fun cnm sh sn bu uVec vVec tEnd _ h1 => ?_
      have hET : ∀ e m', e ≠ 0#32 →
          (Env.InductiveWp6.cDec Γ rt tEnd <| Env.InductiveWp6.cVecDel Γ rt vVec <|
            Env.InductiveWp6.cVecDel Γ rt uVec <| Env.InductiveWp6.cVecDel Γ rt bu <|
            Env.InductiveWp6.mLctxExit Γ rt (self + 48#64) sh sn <|
            Env.InductiveWp6.cDec Γ rt 1#64 (e1 e)) m' →
          (Env.InductiveWp6.cDec Γ rt tEnd <| Env.InductiveWp6.cVecDel Γ rt vVec <|
            Env.InductiveWp6.cVecDel Γ rt uVec <| Env.InductiveWp6.cVecDel Γ rt bu <|
            Env.InductiveWp6.mLctxExit Γ rt (self + 48#64) sh sn <|
            Env.InductiveWp6.cDec Γ rt 1#64 (e2 e)) m' := fun e _ hne hA =>
        wp6_cDec_mono hA fun _ hB => wp6_cVecDel_mono hB fun _ hC =>
          wp6_cVecDel_mono hC fun _ hD => wp6_cVecDel_mono hD fun _ hE =>
          wp6_mLctxExit_mono hE fun _ hF => wp6_cDec_mono hF (he e · hne)
      dsimp only [lkAddIndMkRecInfosP2AfterPi] at h1 ⊢
      refine wp6_cAdopt_err h1 hET fun itIdxs _ h2 => ?_
      have hEI : ∀ e m', e ≠ 0#32 →
          Env.InductiveWp6.cVecDel Γ rt itIdxs (Env.InductiveWp6.cDec Γ rt tEnd <|
            Env.InductiveWp6.cVecDel Γ rt vVec <| Env.InductiveWp6.cVecDel Γ rt uVec <|
            Env.InductiveWp6.cVecDel Γ rt bu <|
            Env.InductiveWp6.mLctxExit Γ rt (self + 48#64) sh sn <|
            Env.InductiveWp6.cDec Γ rt 1#64 (e1 e)) m' →
          Env.InductiveWp6.cVecDel Γ rt itIdxs (Env.InductiveWp6.cDec Γ rt tEnd <|
            Env.InductiveWp6.cVecDel Γ rt vVec <| Env.InductiveWp6.cVecDel Γ rt uVec <|
            Env.InductiveWp6.cVecDel Γ rt bu <|
            Env.InductiveWp6.mLctxExit Γ rt (self + 48#64) sh sn <|
            Env.InductiveWp6.cDec Γ rt 1#64 (e2 e)) m' :=
        fun e _ hne hA => wp6_cVecDel_mono hA (hET e · hne)
      refine wp6_cGetIdxs_err (k := 36) (by omega) hni_getIdxs_36_l7 h2 hEI fun _ _ h3 =>
        wp6_mRd64_lift h3 fun _ _ h4 => wp6_mRd64_lift h4 fun _ _ h5 =>
        wp6_mVecSzD_lift h5 fun _ _ h6 => wp6_cAdopt_err h6 hEI fun cApp0 _ h7 =>
        wp6_mRd64_lift h7 fun _ _ h8 => wp6_cCall0_mono h8 fun _ h9 =>
        wp6_cCall0_mono h9 fun _ h10 => wp6_mRd64_lift h10 fun _ _ h11 =>
        wp6_cAdopt_err h11 (fun e _ hne h12 => wp6_cDec_mono h12 (hEI e · hne)) fun _ _ h12 =>
        wp6_mVecSzDOff_lift h12 fun _ _ h13 =>
        wp6_cAdopt_err h13 (fun e _ hne h14 => wp6_cDecs_mono h14 (hEI e · hne)) fun _ _ h14 =>
        wp6_mVecSzD_lift h14 fun _ _ h15 =>
        wp6_cAdopt_err h15 (fun e _ hne h16 => wp6_cDecs_mono h16 (hEI e · hne)) fun _ _ h16 =>
        wp6_cAdopt_err h16 (fun e _ hne h17 => wp6_cDecs_mono h17 (hEI e · hne))
          fun cApp _ ⟨nu, hUi⟩ => ?_
      have hEC : ∀ e m', e ≠ 0#32 →
          (Env.InductiveWp6.cDecs Γ rt [cApp, 1#64, 1#64, 1#64, 1#64] <|
            Env.InductiveWp6.cVecDel Γ rt itIdxs <| Env.InductiveWp6.cDec Γ rt tEnd <|
            Env.InductiveWp6.cVecDel Γ rt vVec <| Env.InductiveWp6.cVecDel Γ rt uVec <|
            Env.InductiveWp6.cVecDel Γ rt bu <|
            Env.InductiveWp6.mLctxExit Γ rt (self + 48#64) sh sn <|
            Env.InductiveWp6.cDec Γ rt 1#64 (e1 e)) m' →
          (Env.InductiveWp6.cDecs Γ rt [cApp, 1#64, 1#64, 1#64, 1#64] <|
            Env.InductiveWp6.cVecDel Γ rt itIdxs <| Env.InductiveWp6.cDec Γ rt tEnd <|
            Env.InductiveWp6.cVecDel Γ rt vVec <| Env.InductiveWp6.cVecDel Γ rt uVec <|
            Env.InductiveWp6.cVecDel Γ rt bu <|
            Env.InductiveWp6.mLctxExit Γ rt (self + 48#64) sh sn <|
            Env.InductiveWp6.cDec Γ rt 1#64 (e2 e)) m' :=
        fun e _ hne hA => wp6_cDecs_mono hA (hEI e · hne)
      exact ⟨nu, wp6_recUiLoop_err (k := 36) (by omega) (by omega) hni_whnf_36_l7 hni_infer_36_l7
        hΨm hUi hEC
        (fun _ _ _ _ _ _ _ _ _ hk hA => mkRecInfosP2AfterXs_lift_l7 hEC hk hA)
        (fun _ hA => mkRecInfosP2AfterUi_lift_l7 he
          (fun _ _ hB => mkRecInfosP2Ctor_lift_l7 hΨm hB he hd) hA)⟩

private theorem chkRecPiLoop_lift_l7 {Γc : Env} {rt self bu : BitVec 64}
    {e1 e2 : BitVec 32 → BitVec 64 → Mem 64 → Prop} {d1 d2 : BitVec 64 → Mem 64 → Prop} :
    ∀ {n : Nat} {t i : BitVec 64} {m : Mem 64},
      lkAddIndChkRecPiLoop Γc rt self bu e1 d1 n t i m →
      (∀ e tc m', e ≠ 0#32 → e1 e tc m' → e2 e tc m') →
      (∀ tEnd m', d1 tEnd m' → d2 tEnd m') →
      lkAddIndChkRecPiLoop Γc rt self bu e2 d2 n t i m
  | 0, _, _, _, h, _, _ => False.elim h
  | _ + 1, t, i, _, h, he, hd => by
    dsimp only [lkAddIndChkRecPiLoop] at h ⊢
    refine wp6_cCall1_mono (b := i32) h fun tag _ h0 => ?_
    by_cases ht : tag ≠ 7#32
    · rw [ite_eq_left ht] at h0 ⊢; exact hd t _ h0
    · rw [ite_eq_right ht] at h0 ⊢
      refine wp6_mRd64_lift h0 fun nparams _ h1 => ?_
      by_cases hlt : i.ult nparams = true
      · rw [ite_eq_left hlt] at h1 ⊢
        exact wp6_cCall1_mono (b := i64) h1 fun _ _ h2 => wp6_mArrAt_lift h2 fun _ h3 =>
          wp6_cAdopt_err h3 (fun e _ hne => he e t _ hne) fun _ _ h4 =>
          wp6_cDec_mono h4 fun _ h5 => chkRecPiLoop_lift_l7 h5 he hd
      · rw [ite_eq_right hlt] at h1 ⊢
        exact wp6_cAdopt_err h1 (fun e _ hne => he e t _ hne) fun _ _ h2 =>
          wp6_cPushV_err h2 (fun e _ hne h3 => wp6_cDec_mono h3 (he e t · hne)) fun _ h3 =>
          wp6_cCall1_mono (b := i64) h3 fun _ _ h4 =>
          wp6_cAdopt_err h4 (fun e _ hne h5 => wp6_cDec_mono h5 (he e t · hne)) fun _ _ h5 =>
          wp6_cDecs_mono h5 fun _ h6 => chkRecPiLoop_lift_l7 h6 he hd

private theorem chkRecCtorLoop_lift_l7 {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt self recPre : BitVec 64} {e1 e2 : BitVec 32 → Mem 64 → Prop} {d1 d2 : Mem 64 → Prop} :
    ∀ {n : Nat} {cs : BitVec 64} {m : Mem 64},
      lkAddIndChkRecCtorLoop (lkIndPreK 39 Γext Ψ ro) rt self recPre e1 d1 n cs m →
      (∀ e m', e ≠ 0#32 → e1 e m' → e2 e m') → (∀ m', d1 m' → d2 m') →
      lkAddIndChkRecCtorLoop (lkIndPreK 39 Γext Ψ ro) rt self recPre e2 d2 n cs m
  | 0, _, _, h, _, _ => False.elim h
  | _ + 1, cs, _, h, he, hd => by
    let Γ := lkIndPreK 39 Γext Ψ ro
    dsimp only [lkAddIndChkRecCtorLoop] at h ⊢
    by_cases hnil : cs = 0#64 ∨ (cs &&& 1#64) ≠ 0#64
    · rw [ite_eq_left hnil] at h ⊢; exact hd _ h
    · rw [ite_eq_right hnil] at h ⊢
      refine wp6_cCall1_mono (b := i64) h fun _ _ h1 => wp6_cCall1_mono (b := i64) h1 fun _ _ h2 =>
        wp6_mLctxEnter_mono h2 fun sh sn _ h3 =>
        wp6_cAdopt_err h3 (fun e _ hne h4 => wp6_mLctxExit_mono h4 (he e · hne)) fun bu _ h4 =>
        wp6_cCall1_mono (b := i64) h4 fun _ _ h5 => wp6_cCall0_mono h5 fun _ ⟨np, hPi⟩ => ?_
      have hEB : ∀ e m', e ≠ 0#32 →
          (Env.InductiveWp6.cVecDel Γ rt bu <|
            Env.InductiveWp6.mLctxExit Γ rt (self + 48#64) sh sn (e1 e)) m' →
          (Env.InductiveWp6.cVecDel Γ rt bu <|
            Env.InductiveWp6.mLctxExit Γ rt (self + 48#64) sh sn (e2 e)) m' :=
        fun e _ hne hA => wp6_cVecDel_mono hA fun _ hB => wp6_mLctxExit_mono hB (he e · hne)
      refine ⟨np, chkRecPiLoop_lift_l7 hPi
        (fun e _ _ hne h6 => wp6_cDec_mono h6 (hEB e · hne)) fun tEnd _ hTail => ?_⟩
      have hEL : ∀ e m', e ≠ 0#32 →
          Env.InductiveWp6.cDec Γ rt tEnd (Env.InductiveWp6.cVecDel Γ rt bu <|
            Env.InductiveWp6.mLctxExit Γ rt (self + 48#64) sh sn (e1 e)) m' →
          Env.InductiveWp6.cDec Γ rt tEnd (Env.InductiveWp6.cVecDel Γ rt bu <|
            Env.InductiveWp6.mLctxExit Γ rt (self + 48#64) sh sn (e2 e)) m' :=
        fun e _ hne hA => wp6_cDec_mono hA (hEB e · hne)
      dsimp only [lkAddIndChkRecCtorTail] at hTail ⊢
      refine wp6_cAdopt_err hTail hEL fun itIdxs _ h6 => ?_
      have hEI : ∀ e m', e ≠ 0#32 →
          Env.InductiveWp6.cVecDel Γ rt itIdxs (Env.InductiveWp6.cDec Γ rt tEnd <|
            Env.InductiveWp6.cVecDel Γ rt bu <|
            Env.InductiveWp6.mLctxExit Γ rt (self + 48#64) sh sn (e1 e)) m' →
          Env.InductiveWp6.cVecDel Γ rt itIdxs (Env.InductiveWp6.cDec Γ rt tEnd <|
            Env.InductiveWp6.cVecDel Γ rt bu <|
            Env.InductiveWp6.mLctxExit Γ rt (self + 48#64) sh sn (e2 e)) m' :=
        fun e _ hne hA => wp6_cVecDel_mono hA (hEL e · hne)
      refine wp6_cGetIdxs_err (k := 39) (by omega) hni_getIdxs_39_l7 h6
        (fun ce _ hne => hEI (if ce = 13#32 then 15#32 else ce) _
          (by by_cases h13 : ce = 13#32; · rw [ite_eq_left h13]; decide
              · rw [ite_eq_right h13]; exact hne))
        fun _ _ h7 => wp6_mRd64_lift h7 fun _ _ h8 => wp6_cCall0_mono h8 fun _ h9 =>
        wp6_cCall0_mono h9 fun _ h10 => wp6_mRd64_lift h10 fun _ _ h11 =>
        wp6_cAdopt_err h11 hEI fun _ _ h12 => wp6_mVecSzDOff_lift h12 fun _ _ h13 =>
        wp6_cAdopt_err h13 (fun e _ hne h14 => wp6_cDec_mono h14 (hEI e · hne)) fun _ _ h14 =>
        wp6_mVecSzD_lift h14 fun _ _ h15 =>
        wp6_cAdopt_err h15 (fun e _ hne h16 => wp6_cDecs_mono h16 (hEI e · hne)) fun _ _ h16 =>
        wp6_mVecSzD_lift h16 fun _ _ h17 =>
        wp6_cAdopt_err h17 (fun e _ hne h18 => wp6_cDecs_mono h18 (hEI e · hne)) fun _ _ h18 =>
        wp6_cAdopt_err h18 (fun e _ hne h19 => wp6_cDecs_mono h19 (hEI e · hne)) fun _ _ h19 =>
        wp6_cTryE_mono h19 (fun _ _ h20 => wp6_cDecs_mono h20 (hEI 15#32 · (by decide)))
          fun _ _ h20 =>
        wp6_cTryE_mono h20 (fun _ _ h21 => wp6_cDec_mono h21 fun _ h22 =>
            wp6_cDecs_mono h22 (hEI 15#32 · (by decide))) fun _ _ h21 =>
        wp6_cTryE_mono h21 (fun _ _ h22 => wp6_cDecs_mono h22 fun _ h23 =>
            wp6_cDecs_mono h23 (hEI 15#32 · (by decide))) fun _ _ h22 =>
        wp6_cTryB_mono h22 (fun _ _ h23 => wp6_cDecs_mono h23 fun _ h24 =>
            wp6_cDecs_mono h24 (hEI 15#32 · (by decide))) fun eq _ h23 => ?_
      cases eq
      · simp only [↓reduceIte] at h23 ⊢
        exact wp6_cDecs_mono h23 fun _ h24 => wp6_cDecs_mono h24 (hEI 15#32 · (by decide))
      · simp only [Bool.true_eq_false, ↓reduceIte] at h23 ⊢
        exact wp6_cCall1_mono (b := i64) h23 fun _ _ h24 => wp6_cDecs_mono h24 fun _ h25 =>
          wp6_cVecDel_mono h25 fun _ h26 => wp6_cDec_mono h26 fun _ h27 =>
          wp6_cVecDel_mono h27 fun _ h28 => wp6_mLctxExit_mono h28 fun _ h29 =>
          chkRecCtorLoop_lift_l7 h29 he hd

public section

/-! ## 1. Stage 7 (`lkAddIndChkCtorsSpec` on `lkIndPreK 32`) -/

/-- **Stage 7 Unified Error-Guarded Lift**: walks `lkAddIndChkCtorsSpec (lkIndPreK 32)` across
`declare_inductive_types_as_axioms`, the outer ind loop, ctor loop, structural/mvar checks,
`tc_check`, Pi-field loop (`is_def_eq`, `ensure_type`, `check_positivity`, `is_valid_ind_app_i`),
and `lk_env_erase_vec`, proving `e ≠ 0#32` on EVERY error branch! -/
theorem sfIndStage7_chkCtors_lift {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (hΨm : CodeSpecMono (Ψ ro)) {rt self : BitVec 64} {m : Mem 64} {Q1 Q2 : Post tyExpV}
    (hE : ∀ e m', e ≠ 0#32 → Q1 (false, e, ()) m' → Q2 (false, e, ()) m')
    (hOk : ∀ m', Q1 (true, 0#32, ()) m' → Q2 (true, 0#32, ()) m')
    (h : lkAddIndChkCtorsSpec (lkIndPreK 32 Γext Ψ ro) (rt, self, ()) m Q1
      (fun _ _ _ _ => False)) :
    lkAddIndChkCtorsSpec (lkIndPreK 32 Γext Ψ ro) (rt, self, ()) m Q2
      (fun _ _ _ _ => False) := by
  let Γ := lkIndPreK 32 Γext Ψ ro
  dsimp only [lkAddIndChkCtorsSpec] at h ⊢
  refine wp6_cAdopt_err h hE fun axNames _ h1 => wp6_mRd64_lift h1 fun pool _ h2 =>
    wp6_mRd64_lift h2 fun env _ h3 => ?_
  have hEx : ∀ e m', e ≠ 0#32 →
      (Env.InductiveWp6.cEraseVec Γ rt pool env axNames <|
        Env.InductiveWp6.cVecDel Γ rt axNames fun m2 => Q1 (false, e, ()) m2) m' →
      (Env.InductiveWp6.cEraseVec Γ rt pool env axNames <|
        Env.InductiveWp6.cVecDel Γ rt axNames fun m2 => Q2 (false, e, ()) m2) m' :=
    fun e _ hne hA => wp6_cEraseVec_mono hA fun _ hB => wp6_cVecDel_mono hB (hE e · hne)
  refine wp6_cDeclAxioms_err h3 hEx fun _ ⟨n, hInd⟩ => ⟨n, ?_⟩
  let rec goInd : ∀ {k : Nat} {idx : BitVec 64} {m0 : Mem 64},
      lkAddIndChkCtorsIndLoop Γ rt self pool env axNames Q1 k idx m0 →
      lkAddIndChkCtorsIndLoop Γ rt self pool env axNames Q2 k idx m0
    | 0, _, _, h0 => False.elim h0
    | _ + 1, idx, _, h0 => by
      dsimp only [lkAddIndChkCtorsIndLoop] at h0 ⊢
      refine wp6_mRd64_lift h0 fun sz _ h4 => ?_
      by_cases hlt : idx.ult sz = false
      · rw [ite_eq_left hlt] at h4 ⊢
        exact wp6_cEraseVec_mono h4 fun _ h5 => wp6_cVecDel_mono h5 hOk
      · rw [ite_eq_right hlt] at h4 ⊢
        exact wp6_mArrAt_lift h4 fun _ h5 => wp6_cAdopt_err h5 hEx fun seen _ h6 =>
          wp6_cCall1_mono (b := i64) h6 fun _ _ ⟨nc, hC⟩ =>
          ⟨nc, chkCtorsCtorLoop_lift_l7 hΨm hC (fun e _ hne hA => wp6_cVecDel_mono hA (hEx e · hne))
            (fun _ hA => wp6_cVecDel_mono hA fun _ hB => goInd hB)⟩
  exact goInd hInd

/-- **Stage 7 Unconditional Error Soundness**: `ok = false → err ≠ 0#32` on `lkIndPreK 32`. -/
theorem sfIndStage7_chkCtors_err_sound {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (hΨm : CodeSpecMono (Ψ ro)) {rt self : BitVec 64} {m : Mem 64} {Q : Post tyExpV}
    (h : lkAddIndChkCtorsSpec (lkIndPreK 32 Γext Ψ ro) (rt, self, ()) m Q
      (fun _ _ _ _ => False)) :
    lkAddIndChkCtorsSpec (lkIndPreK 32 Γext Ψ ro) (rt, self, ()) m
      (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32))
      (fun _ _ _ _ => False) :=
  sfIndStage7_chkCtors_lift hΨm (fun _ _ hne hq => ⟨hq, fun _ => hne⟩)
    (fun _ hq => ⟨hq, fun hf => by cases hf⟩) h

/-- **Stage 7 Direct Compiled Discharger (`sfIndStage7_chkCtors_compiled`)**:
discharges `LkIndLoopStageSpec` on `lkAddIndChkCtorsSpec (lkIndPreK 32 Γext Ψ ro)`! -/
theorem sfIndStage7_chkCtors_compiled {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (hΨm : CodeSpecMono (Ψ ro)) {rt self : BitVec 64} {InvPre InvPost : Mem 64 → Prop}
    (hOk : ∀ {m Q}, InvPre m →
      lkAddIndChkCtorsSpec (lkIndPreK 32 Γext Ψ ro) (rt, self, ()) m Q
        (fun _ _ _ _ => False) →
      lkAddIndChkCtorsSpec (lkIndPreK 32 Γext Ψ ro) (rt, self, ()) m
        (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = true → InvPost m'))
        (fun _ _ _ _ => False)) :
    LkIndLoopStageSpec (lkAddIndChkCtorsSpec (lkIndPreK 32 Γext Ψ ro))
      rt self InvPre InvPost := fun hPre hSpec =>
  sfIndStage7_chkCtors_lift hΨm
    (fun _ _ hne ⟨hq, hP⟩ => ⟨hq, fun _ => hne, hP⟩)
    (fun _ ⟨hq, hP⟩ => ⟨hq, (fun hf => by cases hf), hP⟩) (hOk hPre hSpec)

/-! ## 2. Stage 10 (`lkAddIndMkRecInfosSpec` on `lkIndPreK 36`) -/

/-- **Stage 10 Unified Error-Guarded Lift**: walks `lkAddIndMkRecInfosSpec (lkIndPreK 36)` across
`malloc`, `Init`, `AfterInit`, `P1`/`P1Pi`/`P1Tail`, and `P2`/`P2Ctor`/`P2AfterPi`/`P2AfterUi`/
`P2AfterXs`, proving `e ≠ 0#32` on EVERY error branch! -/
theorem sfIndStage10_mkRecInfos_lift {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (hΨm : CodeSpecMono (Ψ ro)) {rt self : BitVec 64} {m : Mem 64} {Q1 Q2 : Post tyExpV}
    (hE : ∀ e m', e ≠ 0#32 → Q1 (false, e, ()) m' → Q2 (false, e, ()) m')
    (hOk : ∀ m', Q1 (true, 0#32, ()) m' → Q2 (true, 0#32, ()) m')
    (h : lkAddIndMkRecInfosSpec (lkIndPreK 36 Γext Ψ ro) (rt, self, ()) m Q1
      (fun _ _ _ _ => False)) :
    lkAddIndMkRecInfosSpec (lkIndPreK 36 Γext Ψ ro) (rt, self, ()) m Q2
      (fun _ _ _ _ => False) := by
  let Γ := lkIndPreK 36 Γext Ψ ro
  dsimp only [lkAddIndMkRecInfosSpec] at h ⊢
  refine wp6_mRd64_lift h fun M _ h1 => wp6_cCall1_mono (b := i64) h1 fun raw _ h2 => ?_
  by_cases hr0 : raw = 0#64
  · rw [ite_eq_left hr0] at h2 ⊢; exact hE 1#32 _ (by decide) h2
  · rw [ite_eq_right hr0] at h2 ⊢
    refine wp6_mWr64_lift h2 fun _ h3 => wp6_mWr64_lift h3 fun _ ⟨nk, hInit⟩ =>
      ⟨nk, mkRecInfosInit_lift_l7 hInit fun _ hAfter => ?_⟩
    dsimp only [lkAddIndMkRecInfosAfterInit] at hAfter ⊢
    refine wp6_cAdopt_err hAfter hE fun nmT _ h4 =>
      wp6_cAdopt_err h4 (fun e _ hne hA => wp6_cDec_mono hA (hE e · hne)) fun nmMot _ h5 =>
      wp6_cAdopt_err h5 (fun e _ hne hA => wp6_cDecs_mono hA (hE e · hne))
        fun ihStr _ ⟨n1, hP1⟩ => ?_
    have hEx : ∀ e m', e ≠ 0#32 →
        (Env.InductiveWp6.cDecs Γ rt [ihStr, nmMot, nmT] fun m2 => Q1 (false, e, ()) m2) m' →
        (Env.InductiveWp6.cDecs Γ rt [ihStr, nmMot, nmT] fun m2 => Q2 (false, e, ()) m2) m' :=
      fun e _ hne hA => wp6_cDecs_mono hA (hE e · hne)
    let rec goP2 : ∀ {k : Nat} {dIdx : BitVec 64} {m0 : Mem 64},
        lkAddIndMkRecInfosP2 Γ rt self M nmT nmMot ihStr Q1 k dIdx m0 →
        lkAddIndMkRecInfosP2 Γ rt self M nmT nmMot ihStr Q2 k dIdx m0
      | 0, _, _, h0 => False.elim h0
      | _ + 1, dIdx, _, h0 => by
        dsimp only [lkAddIndMkRecInfosP2] at h0 ⊢
        by_cases hlt : dIdx.ult M = false
        · rw [ite_eq_left hlt] at h0 ⊢; exact wp6_cDecs_mono h0 hOk
        · rw [ite_eq_right hlt] at h0 ⊢
          exact wp6_mArrAt_lift h0 fun _ hA => wp6_cCall1_mono (b := i64) hA fun _ _ hB =>
            wp6_cCall1_mono (b := i64) hB fun _ _ ⟨nc, hC⟩ =>
            ⟨nc, mkRecInfosP2Ctor_lift_l7 hΨm hC hEx fun _ hN => goP2 hN⟩
    let rec goP1 : ∀ {k : Nat} {dIdx : BitVec 64} {m0 : Mem 64},
        lkAddIndMkRecInfosP1 Γ rt self M nmT nmMot ihStr Q1
          (fun m3 => ∃ n2 : Nat, lkAddIndMkRecInfosP2 Γ rt self M nmT nmMot ihStr Q1 n2 0#64 m3)
          k dIdx m0 →
        lkAddIndMkRecInfosP1 Γ rt self M nmT nmMot ihStr Q2
          (fun m3 => ∃ n2 : Nat, lkAddIndMkRecInfosP2 Γ rt self M nmT nmMot ihStr Q2 n2 0#64 m3)
          k dIdx m0
      | 0, _, _, h0 => False.elim h0
      | _ + 1, dIdx, _, h0 => by
        dsimp only [lkAddIndMkRecInfosP1] at h0 ⊢
        by_cases hlt : dIdx.ult M = false
        · rw [ite_eq_left hlt] at h0 ⊢; rcases h0 with ⟨n2, h2⟩; exact ⟨n2, goP2 h2⟩
        · rw [ite_eq_right hlt] at h0 ⊢
          exact wp6_mArrAt_lift h0 fun _ hA => wp6_cCall1_mono (b := i64) hA fun _ _ hB =>
            wp6_cWhnf_err (k := 36) (by omega) hni_whnf_36_l7 hΨm hB hEx fun _ _ ⟨np, hPi⟩ =>
            ⟨np, mkRecInfosP1Pi_lift_l7 hΨm hPi (fun e _ _ hne hC => wp6_cDec_mono hC (hEx e · hne))
              fun _ _ hT => mkRecInfosP1Tail_lift_l7 hE (fun _ hN => goP1 hN) hT⟩
    exact ⟨n1, goP1 hP1⟩

/-- **Stage 10 Unconditional Error Soundness**: `ok = false → err ≠ 0#32` on `lkIndPreK 36`. -/
theorem sfIndStage10_mkRecInfos_err_sound {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (hΨm : CodeSpecMono (Ψ ro)) {rt self : BitVec 64} {m : Mem 64} {Q : Post tyExpV}
    (h : lkAddIndMkRecInfosSpec (lkIndPreK 36 Γext Ψ ro) (rt, self, ()) m Q
      (fun _ _ _ _ => False)) :
    lkAddIndMkRecInfosSpec (lkIndPreK 36 Γext Ψ ro) (rt, self, ()) m
      (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32))
      (fun _ _ _ _ => False) :=
  sfIndStage10_mkRecInfos_lift hΨm (fun _ _ hne hq => ⟨hq, fun _ => hne⟩)
    (fun _ hq => ⟨hq, fun hf => by cases hf⟩) h

/-- **Stage 10 Allocation Frame Step**: pins `M` at `self + 176#64` and threads any disjoint
`LkIndState` frame `P` across the `self + 152#64 := raw` and `self + 160#64 := M` writes via
`wp6_mWr64_update`! -/
theorem sfIndStage10_mkRecInfos_alloc_frame {Γc : Env} {rt self M oldRecPtr oldRecLen : BitVec 64}
    {P : Mem 64 → Prop} {m : Mem 64} {Q Q' : Post tyExpV}
    (hM : ∃ R, (cell64 (self + 176#64) M ⋆ R) m)
    (hAlloc : ∀ K : BitVec 64 → Mem 64 → Prop,
      Env.InductiveWp6.cCall1 Γc "c0_mheap_malloc" ty2 i64 (rt, M * 64#64, ()) K m →
      Env.InductiveWp6.cCall1 Γc "c0_mheap_malloc" ty2 i64 (rt, M * 64#64, ())
        (fun raw m0 => K raw m0 ∧
          (raw ≠ 0#64 → (cell64 (self + 152#64) oldRecPtr ⋆
            cell64 (self + 160#64) oldRecLen ⋆ P) m0)) m)
    (hInitOk : ∀ (raw : BitVec 64) (m1 : Mem 64) (nk : Nat),
      raw ≠ 0#64 → (cell64 (self + 152#64) raw ⋆ cell64 (self + 160#64) M ⋆ P) m1 →
      lkAddIndMkRecInfosInit Γc self M (lkAddIndMkRecInfosAfterInit Γc rt self M Q) nk 0#64 m1 →
      lkAddIndMkRecInfosInit Γc self M (lkAddIndMkRecInfosAfterInit Γc rt self M Q') nk 0#64 m1)
    (hErrOom : ∀ m0, Q (false, 1#32, ()) m0 → Q' (false, 1#32, ()) m0)
    (h : lkAddIndMkRecInfosSpec Γc (rt, self, ()) m Q (fun _ _ _ _ => False)) :
    lkAddIndMkRecInfosSpec Γc (rt, self, ()) m Q' (fun _ _ _ _ => False) := by
  dsimp only [lkAddIndMkRecInfosSpec] at h ⊢
  rcases hM with ⟨Rm, hmM⟩
  refine wp6_mRd64_pin hmM h fun hCall =>
    wp6_cCall1_mono (b := i64) (hAlloc _ hCall) fun raw m0 ⟨h0, hCell⟩ => ?_
  by_cases hr0 : raw = 0#64
  · rw [ite_eq_left hr0] at h0 ⊢; exact hErrOom _ h0
  · rw [ite_eq_right hr0] at h0 ⊢
    have hP0 : (cell64 (self + 152#64) oldRecPtr ⋆
        (cell64 (self + 160#64) oldRecLen ⋆ P)) m0 := by
      have h := hCell hr0; fperm h
    refine wp6_mWr64_update hP0 h0 fun m1 hP1 hWr2 => ?_
    have hP1' : (cell64 (self + 160#64) oldRecLen ⋆
        (cell64 (self + 152#64) raw ⋆ P)) m1 := by fperm hP1
    refine wp6_mWr64_update hP1' hWr2 fun m2 hP2 ⟨nk, hIn⟩ =>
      ⟨nk, hInitOk raw m2 nk hr0 (by fperm hP2) hIn⟩

/-- **Stage 10 Direct Compiled Discharger (`sfIndStage10_mkRecInfos_compiled`)**:
discharges `LkIndLoopStageSpec` on `lkAddIndMkRecInfosSpec (lkIndPreK 36 Γext Ψ ro)`! -/
theorem sfIndStage10_mkRecInfos_compiled {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (hΨm : CodeSpecMono (Ψ ro)) {rt self : BitVec 64} {InvPre InvPost : Mem 64 → Prop}
    (hOk : ∀ {m Q}, InvPre m →
      lkAddIndMkRecInfosSpec (lkIndPreK 36 Γext Ψ ro) (rt, self, ()) m Q
        (fun _ _ _ _ => False) →
      lkAddIndMkRecInfosSpec (lkIndPreK 36 Γext Ψ ro) (rt, self, ()) m
        (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = true → InvPost m'))
        (fun _ _ _ _ => False)) :
    LkIndLoopStageSpec (lkAddIndMkRecInfosSpec (lkIndPreK 36 Γext Ψ ro))
      rt self InvPre InvPost := fun hPre hSpec =>
  sfIndStage10_mkRecInfos_lift hΨm
    (fun _ _ hne ⟨hq, hP⟩ => ⟨hq, fun _ => hne, hP⟩)
    (fun _ ⟨hq, hP⟩ => ⟨hq, (fun hf => by cases hf), hP⟩) (hOk hPre hSpec)

/-! ## 3. Stage 11 (`lkAddIndDeclRecsSpec` on `lkIndPreK 38`) -/

/-- **Stage 11 Unified Error-Guarded Lift**: walks `lkAddIndDeclRecsSpec (lkIndPreK 38)` across
`collect_Cs`, `collect_minor_premises`, `mk_rec_rules`, `lkAddIndDeclRecsLoop`/`Tail`, and
`add_const_tracked`, proving `e ≠ 0#32` on EVERY error branch! -/
theorem sfIndStage11_declareRecs_lift {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (hΨm : CodeSpecMono (Ψ ro)) {rt self : BitVec 64} {m : Mem 64} {Q1 Q2 : Post tyExpV}
    (hE : ∀ e m', e ≠ 0#32 → Q1 (false, e, ()) m' → Q2 (false, e, ()) m')
    (hOk : ∀ m', Q1 (true, 0#32, ()) m' → Q2 (true, 0#32, ()) m')
    (h : lkAddIndDeclRecsSpec (lkIndPreK 38 Γext Ψ ro) (rt, self, ()) m Q1
      (fun _ _ _ _ => False)) :
    lkAddIndDeclRecsSpec (lkIndPreK 38 Γext Ψ ro) (rt, self, ()) m Q2
      (fun _ _ _ _ => False) := by
  let Γ := lkIndPreK 38 Γext Ψ ro
  dsimp only [lkAddIndDeclRecsSpec] at h ⊢
  refine wp6_cAdopt_err h hE fun cs _ h1 =>
    wp6_cAdopt_err h1 (fun e _ hne hA => wp6_cVecDel_mono hA (hE e · hne)) fun minors _ h2 => ?_
  have hCl2 : ∀ e m', e ≠ 0#32 →
      (Env.InductiveWp6.cVecDel Γ rt minors <|
        Env.InductiveWp6.cVecDel Γ rt cs fun m2 => Q1 (false, e, ()) m2) m' →
      (Env.InductiveWp6.cVecDel Γ rt minors <|
        Env.InductiveWp6.cVecDel Γ rt cs fun m2 => Q2 (false, e, ()) m2) m' :=
    fun e _ hne hA => wp6_cVecDel_mono hA fun _ hB => wp6_cVecDel_mono hB (hE e · hne)
  refine wp6_cCollectCs_err (k := 38) hni_collectCs_38_l7 h2 hCl2 fun _ h3 =>
    wp6_cCollectMinors_err (k := 38) hni_collectMinors_38_l7 h3 hCl2 fun _ h4 =>
    wp6_cAdopt_err h4 hCl2 fun all _ h5 => ?_
  have hCl3 : ∀ e m', e ≠ 0#32 →
      Env.InductiveWp6.cDec Γ rt all (Env.InductiveWp6.cVecDel Γ rt minors <|
        Env.InductiveWp6.cVecDel Γ rt cs fun m2 => Q1 (false, e, ()) m2) m' →
      Env.InductiveWp6.cDec Γ rt all (Env.InductiveWp6.cVecDel Γ rt minors <|
        Env.InductiveWp6.cVecDel Γ rt cs fun m2 => Q2 (false, e, ()) m2) m' :=
    fun e _ hne hA => wp6_cDec_mono hA (hCl2 e · hne)
  refine wp6_cAdopt_err h5 hCl3 fun recLps _ h6 =>
    wp6_cAdopt_err h6 (fun e _ hne hA => wp6_cDec_mono hA (hCl3 e · hne)) fun midx _ h7 =>
    wp6_mWr64_lift h7 fun _ h8 => wp6_mRd32_lift h8 fun kt _ h9 =>
    wp6_mRd32_lift h9 fun iu _ ⟨n, hL⟩ => ⟨n, ?_⟩
  let flags : BitVec 32 := (kt &&& 1#32) ||| ((iu &&& 1#32) <<< (1#32 : BitVec 32))
  have hEx : ∀ e m', e ≠ 0#32 →
      (Env.InductiveWp6.cFree Γ rt midx <| Env.InductiveWp6.cDecs Γ rt [recLps, all] <|
        Env.InductiveWp6.cVecDel Γ rt minors <|
        Env.InductiveWp6.cVecDel Γ rt cs fun m2 => Q1 (false, e, ()) m2) m' →
      (Env.InductiveWp6.cFree Γ rt midx <| Env.InductiveWp6.cDecs Γ rt [recLps, all] <|
        Env.InductiveWp6.cVecDel Γ rt minors <|
        Env.InductiveWp6.cVecDel Γ rt cs fun m2 => Q2 (false, e, ()) m2) m' :=
    fun e _ hne hA => wp6_cCall0_mono hA fun _ hB => wp6_cDecs_mono hB (hCl2 e · hne)
  let rec go : ∀ {k : Nat} {dIdx : BitVec 64} {m0 : Mem 64},
      lkAddIndDeclRecsLoop Γ rt self cs minors all recLps midx flags Q1 k dIdx m0 →
      lkAddIndDeclRecsLoop Γ rt self cs minors all recLps midx flags Q2 k dIdx m0
    | 0, _, _, h0 => False.elim h0
    | _ + 1, dIdx, _, h0 => by
      dsimp only [lkAddIndDeclRecsLoop] at h0 ⊢
      refine wp6_mRd64_lift h0 fun sz _ hA => ?_
      by_cases hlt : dIdx.ult sz = false
      · rw [ite_eq_left hlt] at hA ⊢
        exact wp6_cCall0_mono hA fun _ hB => wp6_cDecs_mono hB fun _ hC =>
          wp6_cVecDel_mono hC fun _ hD => wp6_cVecDel_mono hD hOk
      · rw [ite_eq_right hlt] at hA ⊢
        refine wp6_mRd64_lift hA fun _ _ hB => wp6_mRd64_lift hB fun _ _ hC =>
          wp6_mVecSzDOff_lift hC fun _ _ hD => wp6_cAdopt_err hD hEx fun _ _ hE =>
          wp6_mRd64_lift hE fun _ _ hF => wp6_cCall0_mono hF fun _ hG =>
          wp6_mRd64_lift hG fun _ _ hH =>
          wp6_cAdopt_err hH (fun e _ hne hI => wp6_cDec_mono hI (hEx e · hne)) fun _ _ hI =>
          wp6_mRd64_lift hI fun _ _ hJ => wp6_mWr64_lift hJ fun _ hK =>
          wp6_cMkBind_err hK (fun e _ hne hL' => wp6_cDecs_mono hL' (hEx e · hne)) fun _ _ hL' =>
          wp6_mVecSzDOff_lift hL' fun _ _ hM =>
          wp6_cMkBind_err hM (fun e _ hne hN => wp6_cDecs_mono hN (hEx e · hne)) fun _ _ hN =>
          wp6_mVecSzD_lift hN fun _ _ hO =>
          wp6_cMkBind_err hO (fun e _ hne hP => wp6_cDecs_mono hP (hEx e · hne)) fun _ _ hP =>
          wp6_mVecSzD_lift hP fun _ _ hQ =>
          wp6_cMkBind_err hQ (fun e _ hne hR => wp6_cDecs_mono hR (hEx e · hne)) fun _ _ hR =>
          wp6_mVecSzDOff_lift hR fun _ _ hS =>
          wp6_cMkBind_err hS (fun e _ hne hT => wp6_cDecs_mono hT (hEx e · hne)) fun _ _ hT =>
          wp6_cAdopt_err hT (fun e _ hne hU => wp6_cDecs_mono hU (hEx e · hne)) fun _ _ hU =>
          wp6_cMkRecRules_err hΨm hU (fun e _ hne hV => wp6_cDecs_mono hV (hEx e · hne))
            fun _ _ hV => wp6_mArrAt_lift hV fun _ hW =>
          wp6_cCall1_mono (b := i64) hW fun _ _ hX =>
          wp6_cAdopt_err hX (fun e _ hne hY => wp6_cDecs_mono hY (hEx e · hne)) fun _ _ hY => ?_
        dsimp only [lkAddIndDeclRecsTail] at hY ⊢
        refine wp6_mRd64_lift hY fun _ _ hZ => wp6_mRd64_lift hZ fun _ _ h1' =>
          wp6_cCall1_mono (b := i32) h1' fun has _ h2' => ?_
        by_cases hhas : has ≠ 0#32
        · rw [ite_eq_left hhas] at h2' ⊢; exact wp6_cDecs_mono h2' (hEx 4#32 · (by decide))
        · rw [ite_eq_right hhas] at h2' ⊢
          exact wp6_cCall0_mono h2' fun _ h3' => wp6_cCall0_mono h3' fun _ h4' =>
            wp6_cAdopt_err h4' (fun e _ hne h5' => wp6_cDecs_mono h5' (hEx e · hne)) fun _ _ h5' =>
            wp6_cCall0_mono h5' fun _ h6' => wp6_mRd64_lift h6' fun _ _ h7' =>
            wp6_cCall1_mono (b := i64) h7' fun _ _ h8' => wp6_mArrAt_lift h8' fun _ h9' =>
            wp6_cCall1_mono (b := i64) h9' fun _ _ h10' => wp6_mRd64_lift h10' fun _ _ h11' =>
            wp6_cCall1_mono (b := i64) h11' fun _ _ h12' =>
            wp6_cAdopt_err h12' (fun e _ hne h13' => wp6_cDecs_mono h13' (hEx e · hne))
              fun _ _ h13' => wp6_mRd64_lift h13' fun _ _ h14' =>
            wp6_cCall1_mono (b := i64) h14' fun _ _ h15' =>
            wp6_cAdopt_err h15' (fun e _ hne h16' => wp6_cDecs_mono h16' (hEx e · hne))
              fun _ _ h16' =>
            wp6_cAdopt_err h16' (fun e _ hne h17' => wp6_cDecs_mono h17' (hEx e · hne))
              fun _ _ h17' =>
            wp6_cAddConstTracked_err (Or.inr (Or.inr rfl)) h17'
              (fun e _ hne h18' => wp6_cDecs_mono h18' (hEx e · hne))
              (fun _ h18' => wp6_cDecs_mono h18' fun _ h19' => go h19')
  exact go hL

/-- **Stage 11 Unconditional Error Soundness**: `ok = false → err ≠ 0#32` on `lkIndPreK 38`. -/
theorem sfIndStage11_declareRecs_err_sound {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (hΨm : CodeSpecMono (Ψ ro)) {rt self : BitVec 64} {m : Mem 64} {Q : Post tyExpV}
    (h : lkAddIndDeclRecsSpec (lkIndPreK 38 Γext Ψ ro) (rt, self, ()) m Q
      (fun _ _ _ _ => False)) :
    lkAddIndDeclRecsSpec (lkIndPreK 38 Γext Ψ ro) (rt, self, ()) m
      (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32))
      (fun _ _ _ _ => False) :=
  sfIndStage11_declareRecs_lift hΨm (fun _ _ hne hq => ⟨hq, fun _ => hne⟩)
    (fun _ hq => ⟨hq, fun hf => by cases hf⟩) h

/-- **Stage 11 Direct Compiled Discharger (`sfIndStage11_declareRecs_compiled`)**:
discharges `LkIndLoopStageSpec` on `lkAddIndDeclRecsSpec (lkIndPreK 38 Γext Ψ ro)`! -/
theorem sfIndStage11_declareRecs_compiled {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (hΨm : CodeSpecMono (Ψ ro)) {rt self : BitVec 64} {InvPre InvPost : Mem 64 → Prop}
    (hOk : ∀ {m Q}, InvPre m →
      lkAddIndDeclRecsSpec (lkIndPreK 38 Γext Ψ ro) (rt, self, ()) m Q
        (fun _ _ _ _ => False) →
      lkAddIndDeclRecsSpec (lkIndPreK 38 Γext Ψ ro) (rt, self, ()) m
        (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = true → InvPost m'))
        (fun _ _ _ _ => False)) :
    LkIndLoopStageSpec (lkAddIndDeclRecsSpec (lkIndPreK 38 Γext Ψ ro))
      rt self InvPre InvPost := fun hPre hSpec =>
  sfIndStage11_declareRecs_lift hΨm
    (fun _ _ hne ⟨hq, hP⟩ => ⟨hq, fun _ => hne, hP⟩)
    (fun _ ⟨hq, hP⟩ => ⟨hq, (fun hf => by cases hf), hP⟩) (hOk hPre hSpec)

/-! ## 4. Stage 12 (`lkAddIndChkRecsSpec` on `lkIndPreK 39`) -/

/-- **Stage 12 Unified Error-Guarded Lift**: walks `lkAddIndChkRecsSpec (lkIndPreK 39)` across
`collect_Cs`, `collect_minor_premises`, `lkAddIndChkRecIndLoop`, `lkAddIndChkRecCtorLoop`,
`lkAddIndChkRecPiLoop`, and `lkAddIndChkRecCtorTail`, proving `e ≠ 0#32` on EVERY error branch! -/
theorem sfIndStage12_checkRecs_lift {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt self : BitVec 64} {m : Mem 64} {Q1 Q2 : Post tyExpV}
    (hE : ∀ e m', e ≠ 0#32 → Q1 (false, e, ()) m' → Q2 (false, e, ()) m')
    (hOk : ∀ m', Q1 (true, 0#32, ()) m' → Q2 (true, 0#32, ()) m')
    (h : lkAddIndChkRecsSpec (lkIndPreK 39 Γext Ψ ro) (rt, self, ()) m Q1
      (fun _ _ _ _ => False)) :
    lkAddIndChkRecsSpec (lkIndPreK 39 Γext Ψ ro) (rt, self, ()) m Q2
      (fun _ _ _ _ => False) := by
  let Γ := lkIndPreK 39 Γext Ψ ro
  dsimp only [lkAddIndChkRecsSpec] at h ⊢
  refine wp6_cAdopt_err h hE fun cs _ h1 =>
    wp6_cAdopt_err h1 (fun e _ hne hA => wp6_cVecDel_mono hA (hE e · hne)) fun minors _ h2 => ?_
  have hCl2 : ∀ e m', e ≠ 0#32 →
      (Env.InductiveWp6.cVecDel Γ rt minors <|
        Env.InductiveWp6.cVecDel Γ rt cs fun m2 => Q1 (false, e, ()) m2) m' →
      (Env.InductiveWp6.cVecDel Γ rt minors <|
        Env.InductiveWp6.cVecDel Γ rt cs fun m2 => Q2 (false, e, ()) m2) m' :=
    fun e _ hne hA => wp6_cVecDel_mono hA fun _ hB => wp6_cVecDel_mono hB (hE e · hne)
  refine wp6_cCollectCs_err (k := 39) hni_collectCs_39_l7 h2 hCl2 fun _ h3 =>
    wp6_cCollectMinors_err (k := 39) hni_collectMinors_39_l7 h3 hCl2 fun _ h4 =>
    wp6_cAdopt_err h4 hCl2 fun recLps _ h5 =>
    wp6_cAdopt_err h5 (fun e _ hne hA => wp6_cDec_mono hA (hCl2 e · hne))
      fun recLvls _ ⟨n, hL⟩ => ?_
  have hEx : ∀ e m', e ≠ 0#32 →
      (Env.InductiveWp6.cDecs Γ rt [recLvls, recLps] <|
        Env.InductiveWp6.cVecDel Γ rt minors <|
        Env.InductiveWp6.cVecDel Γ rt cs fun m2 => Q1 (false, e, ()) m2) m' →
      (Env.InductiveWp6.cDecs Γ rt [recLvls, recLps] <|
        Env.InductiveWp6.cVecDel Γ rt minors <|
        Env.InductiveWp6.cVecDel Γ rt cs fun m2 => Q2 (false, e, ()) m2) m' :=
    fun e _ hne hA => wp6_cDecs_mono hA (hCl2 e · hne)
  refine ⟨n, ?_⟩
  let rec go : ∀ {k : Nat} {dIdx : BitVec 64} {m0 : Mem 64},
      lkAddIndChkRecIndLoop Γ rt self cs minors recLps recLvls Q1 k dIdx m0 →
      lkAddIndChkRecIndLoop Γ rt self cs minors recLps recLvls Q2 k dIdx m0
    | 0, _, _, h0 => False.elim h0
    | _ + 1, dIdx, _, h0 => by
      dsimp only [lkAddIndChkRecIndLoop] at h0 ⊢
      refine wp6_mRd64_lift h0 fun sz _ hA => ?_
      by_cases hlt : dIdx.ult sz = false
      · rw [ite_eq_left hlt] at hA ⊢
        exact wp6_cDecs_mono hA fun _ hB => wp6_cVecDel_mono hB fun _ hC =>
          wp6_cVecDel_mono hC hOk
      · rw [ite_eq_right hlt] at hA ⊢
        refine wp6_mArrAt_lift hA fun _ hB => wp6_cCall1_mono (b := i64) hB fun _ _ hC =>
          wp6_cAdopt_err hC hEx fun rnm _ hD => wp6_mRd64_lift hD fun _ _ hE' =>
          wp6_mRd64_lift hE' fun _ _ hF => wp6_cCall1_mono (b := i64) hF fun recCi _ hG => ?_
        have hErrR : ∀ e m', e ≠ 0#32 →
            Env.InductiveWp6.cDec Γ rt rnm (Env.InductiveWp6.cDecs Γ rt [recLvls, recLps] <|
              Env.InductiveWp6.cVecDel Γ rt minors <|
              Env.InductiveWp6.cVecDel Γ rt cs fun m2 => Q1 (false, e, ()) m2) m' →
            Env.InductiveWp6.cDec Γ rt rnm (Env.InductiveWp6.cDecs Γ rt [recLvls, recLps] <|
              Env.InductiveWp6.cVecDel Γ rt minors <|
              Env.InductiveWp6.cVecDel Γ rt cs fun m2 => Q2 (false, e, ()) m2) m' :=
          fun e _ hne h1' => wp6_cDec_mono h1' (hEx e · hne)
        by_cases hci : recCi = 0#64
        · rw [ite_eq_left hci] at hG ⊢; exact hErrR 15#32 _ (by decide) hG
        · rw [ite_eq_right hci] at hG ⊢
          refine wp6_cCall1_mono (b := i64) hG fun _ _ hH =>
            wp6_cTryE_mono hH (fun _ _ => hErrR 15#32 _ (by decide)) fun chkV _ hI => ?_
          have hErrC : ∀ e m', e ≠ 0#32 →
              Env.InductiveWp6.cDec Γ rt chkV (Env.InductiveWp6.cDec Γ rt rnm <|
                Env.InductiveWp6.cDecs Γ rt [recLvls, recLps] <|
                Env.InductiveWp6.cVecDel Γ rt minors <|
                Env.InductiveWp6.cVecDel Γ rt cs fun m2 => Q1 (false, e, ()) m2) m' →
              Env.InductiveWp6.cDec Γ rt chkV (Env.InductiveWp6.cDec Γ rt rnm <|
                Env.InductiveWp6.cDecs Γ rt [recLvls, recLps] <|
                Env.InductiveWp6.cVecDel Γ rt minors <|
                Env.InductiveWp6.cVecDel Γ rt cs fun m2 => Q2 (false, e, ()) m2) m' :=
            fun e _ hne h1' => wp6_cDec_mono h1' (hErrR e · hne)
          exact wp6_cCall0_mono hI fun _ hJ => wp6_cCall0_mono hJ fun _ hK =>
            wp6_cAdopt_err hK hErrC fun _ _ hL' => wp6_mVecSzDOff_lift hL' fun _ _ hM =>
            wp6_cAdopt_err hM (fun e _ hne hN => wp6_cDec_mono hN (hErrC e · hne)) fun _ _ hN =>
            wp6_mVecSzD_lift hN fun _ _ hO =>
            wp6_cAdopt_err hO (fun e _ hne hP => wp6_cDecs_mono hP (hErrC e · hne)) fun _ _ hP =>
            wp6_mVecSzD_lift hP fun _ _ hQ =>
            wp6_cAdopt_err hQ (fun e _ hne hR => wp6_cDecs_mono hR (hErrC e · hne)) fun _ _ hR =>
            wp6_cCall1_mono (b := i64) hR fun _ _ ⟨nc, hC⟩ =>
            ⟨nc, chkRecCtorLoop_lift_l7 hC (fun e _ hne hS => wp6_cDecs_mono hS (hEx e · hne))
              (fun _ hS => wp6_cDecs_mono hS fun _ hT => go hT)⟩
  exact go hL

/-- **Stage 12 Unconditional Error Soundness**: `ok = false → err ≠ 0#32` on `lkIndPreK 39`. -/
theorem sfIndStage12_checkRecs_err_sound {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt self : BitVec 64} {m : Mem 64} {Q : Post tyExpV}
    (h : lkAddIndChkRecsSpec (lkIndPreK 39 Γext Ψ ro) (rt, self, ()) m Q
      (fun _ _ _ _ => False)) :
    lkAddIndChkRecsSpec (lkIndPreK 39 Γext Ψ ro) (rt, self, ()) m
      (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32))
      (fun _ _ _ _ => False) :=
  sfIndStage12_checkRecs_lift (fun _ _ hne hq => ⟨hq, fun _ => hne⟩)
    (fun _ hq => ⟨hq, fun hf => by cases hf⟩) h

/-- **Stage 12 Direct Compiled Discharger (`sfIndStage12_checkRecs_compiled`)**:
discharges `LkIndLoopStageSpec` on `lkAddIndChkRecsSpec (lkIndPreK 39 Γext Ψ ro)`! -/
theorem sfIndStage12_checkRecs_compiled {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt self : BitVec 64} {InvPre InvPost : Mem 64 → Prop}
    (hOk : ∀ {m Q}, InvPre m →
      lkAddIndChkRecsSpec (lkIndPreK 39 Γext Ψ ro) (rt, self, ()) m Q
        (fun _ _ _ _ => False) →
      lkAddIndChkRecsSpec (lkIndPreK 39 Γext Ψ ro) (rt, self, ()) m
        (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = true → InvPost m'))
        (fun _ _ _ _ => False)) :
    LkIndLoopStageSpec (lkAddIndChkRecsSpec (lkIndPreK 39 Γext Ψ ro))
      rt self InvPre InvPost := fun hPre hSpec =>
  sfIndStage12_checkRecs_lift
    (fun _ _ hne ⟨hq, hP⟩ => ⟨hq, fun _ => hne, hP⟩)
    (fun _ ⟨hq, hP⟩ => ⟨hq, (fun hf => by cases hf), hP⟩) (hOk hPre hSpec)

end

/-! ## 5. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 sfIndStage7_chkCtors_lift
#assert_std3 sfIndStage7_chkCtors_err_sound
#assert_std3 sfIndStage7_chkCtors_compiled
#assert_std3 sfIndStage10_mkRecInfos_lift
#assert_std3 sfIndStage10_mkRecInfos_err_sound
#assert_std3 sfIndStage10_mkRecInfos_alloc_frame
#assert_std3 sfIndStage10_mkRecInfos_compiled
#assert_std3 sfIndStage11_declareRecs_lift
#assert_std3 sfIndStage11_declareRecs_err_sound
#assert_std3 sfIndStage11_declareRecs_compiled
#assert_std3 sfIndStage12_checkRecs_lift
#assert_std3 sfIndStage12_checkRecs_err_sound
#assert_std3 sfIndStage12_checkRecs_compiled
