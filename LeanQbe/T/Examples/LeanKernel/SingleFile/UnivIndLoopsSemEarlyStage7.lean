/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarlyBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Stage-7 `check_constructors` Heap-Denotation Semantics
(`SingleFile/UnivIndLoopsSemEarlyStage7`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
shard discharging the `ok = true` heap-denotation semantic invariant of Stage 7
(`lkAddIndChkCtorsSpec` on `lkIndPreK 32`) transitioning `Inv6` → `SfIndEarlySt7`:

1. **Stage-7 Compiled Callback & Sub-Call Bridges on `lkIndPreK 32`**:
   - `SfIndStage7TcOps`: semantic callback bundle over `Ψ ro` for `tc_check` (`off=16`),
     `ensure_type` (`off=32`), and `is_def_eq` (`off=40`).
   - `sfIndStage7_cTcCheck_sem`, `sfIndStage7_cEnsureType_sem`, `sfIndStage7_cIsDefEq_sem`,
     `sfIndStage7_cPositivity_sem`, `sfIndStage7_cValidIndAppI_sem`, `sfIndStage7_cDeclAxioms_sem`:
     direct unwrap/strengthen combinators on `lkIndPreK 32` via `lkIndPreK_unwrap_*`,
     `lkIndPre32_unwrap_check_positivity`, and `lkIndPre32_unwrap_decl_axioms`!
2. **Stage-7 Compiled Constructor-Pi & Constructor-List Walkers**:
   - `sfIndStage7_piLoop_sem`: walks compiled `lkAddIndChkCtorsPiLoop (lkIndPreK 32)` by induction
     on fuel, pinning `nparams` (`st + 80`), `isUnsafe` (`st + 88`), and `isImpred` (`st + 264`),
     and threading `PiInv` across parameter `is_def_eq` and field `ensure_type`/`level_is_geq`/
     `check_positivity` steps into `onDone' tEnd`.
   - `sfIndStage7_ctorLoop_sem`: walks compiled `lkAddIndChkCtorsCtorLoop (lkIndPreK 32)` by
     induction on fuel across duplicate-name (`ind_name_in_vec`), freshness (`lk_env_contains`),
     structural/mvar checks, `tc_check`, `mLctxEnter`/`Exit`, `lkAddIndChkCtorsPiLoop`, and
     `is_valid_ind_app_i` into `onDone'`.
3. **Stage-7 `LkIndLoopOkSpec` & `LkIndLoopStageSpec` Dischargers**:
   - `SfIndStage7LoopSem`, `sfIndStage7_chkCtors_ok_sem`, `sfIndStage7_chkCtors_sem_compiled`:
     walk compiled `lkAddIndChkCtorsSpec` / `lkAddIndChkCtorsIndLoop` (`lkIndPreK 32`) and compose
     with `MR 108`'s `sfIndStage7_chkCtors_compiled` to discharge `LkIndLoopStageSpec` into
     `SfIndEarlySt7`!
-/

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarlyStage7

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs (CodeSpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp6
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Stages
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Callees
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Late
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Top
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarly
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Architecture-free import guard: zero ISA imports permitted.
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndLoopsSemEarlyStage7 leaked arch imports: {arch.toList}"

local notation "ty1" => ([i64] : List Ty)
local notation "ty2" => ([i64, i64] : List Ty)
local notation "ty3" => ([i64, i64, i64] : List Ty)
local notation "ty4" => ([i64, i64, i64, i64] : List Ty)
local notation "tyExpV" => ([Ty.bool, i32] : List Ty)
local notation "tyExpE" => ([Ty.bool, i64, i32] : List Ty)
local notation "tyExpB" => ([Ty.bool, Ty.bool, i32] : List Ty)

/-! ## Private `lkIndPreK 32` Non-Membership Guards & WP6 Combinator Mono -/

private theorem hni_tcCheck_32_s7 :
    ((((lkIndDecl6_fns ++ lkIndRem37_fns).take 32).drop 19).any
      fun g => g.name == "lean__add_inductive_fn__tc_check") = false := by t_kernel_rfl

private theorem hni_ensureType_32_s7 :
    ((((lkIndDecl6_fns ++ lkIndRem37_fns).take 32).drop 21).any
      fun g => g.name == "lean__add_inductive_fn__ensure_type") = false := by t_kernel_rfl

private theorem hni_isDefEq_32_s7 :
    ((((lkIndDecl6_fns ++ lkIndRem37_fns).take 32).drop 22).any
      fun g => g.name == "lean__add_inductive_fn__is_def_eq") = false := by t_kernel_rfl

private theorem hni_validApp_32_s7 :
    ((((lkIndDecl6_fns ++ lkIndRem37_fns).take 32).drop 23).any
      fun g => g.name == "lean__add_inductive_fn__is_valid_ind_app_i") = false := by t_kernel_rfl

private theorem wp6_mArrAt_lift_s7 {a off i : BitVec 64} {k1 k2 : BitVec 64 → Mem 64 → Prop}
    {m : Mem 64} (h : Env.InductiveWp6.mArrAt a off i k1 m)
    (hk : ∀ v m', k1 v m' → k2 v m') : Env.InductiveWp6.mArrAt a off i k2 m :=
  wp6_mRd64_lift h fun _ _ h1 => wp6_mRd64_lift h1 fun v _ hv => hk v m hv

private theorem wp6_cTryB_mono_s7 {Γc : Env} {f : Sym} {as : List Ty} {xs : Tup Val as}
    {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : Bool → Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.cTryB Γc f as xs e1 k1 m)
    (he : ∀ e m', e1 e m' → e2 e m') (hk : ∀ b m', k1 b m' → k2 b m') :
    Env.InductiveWp6.cTryB Γc f as xs e2 k2 m :=
  wp6_cCall_mono h fun ⟨ok, b, e, ⟨⟩⟩ m' h1 => by
    cases ok <;> simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
    · exact he e m' h1
    · exact hk b m' h1

private theorem wp6_cWrapRc_mono_s7 {Γc : Env} {f : Sym} {as : List Ty} {xs : Tup Val as}
    {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.cWrapRc Γc f as xs e1 k1 m)
    (he : ∀ e m', e1 e m' → e2 e m') (hk : ∀ m', k1 m' → k2 m') :
    Env.InductiveWp6.cWrapRc Γc f as xs e2 k2 m := by
  dsimp only [Env.InductiveWp6.cWrapRc] at h ⊢
  exact wp6_cCall1_mono (b := i32) h fun rc m' h1 => by
    by_cases hrc : rc ≠ 0#32
    · rw [ite_eq_left hrc] at h1 ⊢; exact he rc m' h1
    · rw [ite_eq_right hrc] at h1 ⊢; exact hk m' h1

private theorem wp6_cPushV_mono_s7 {Γc : Env} {f : Sym} {as : List Ty} {xs : Tup Val as}
    {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.cPushV Γc f as xs e1 k1 m)
    (he : ∀ e m', e1 e m' → e2 e m') (hk : ∀ m', k1 m' → k2 m') :
    Env.InductiveWp6.cPushV Γc f as xs e2 k2 m := by
  dsimp only [Env.InductiveWp6.cPushV] at h ⊢
  exact wp6_cCall1_mono (b := i32) h fun rc m' h1 => by
    by_cases hrc : rc = 0#32
    · rw [ite_eq_left hrc] at h1 ⊢; exact he 1#32 m' h1
    · rw [ite_eq_right hrc] at h1 ⊢; exact hk m' h1

private theorem wp6_cStructChk_mono_s7 {Γc : Env} {rt e : BitVec 64}
    {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.cStructChk Γc rt e e1 k1 m)
    (he : ∀ err m', e1 err m' → e2 err m') (hk : ∀ m', k1 m' → k2 m') :
    Env.InductiveWp6.cStructChk Γc rt e e2 k2 m := by
  dsimp only [Env.InductiveWp6.cStructChk] at h ⊢
  exact wp6_cCall1_mono (b := i32) h fun rc m' h1 => by
    by_cases hrc : rc = 0#32
    · rw [ite_eq_left hrc] at h1 ⊢; exact hk m' h1
    · rw [ite_eq_right hrc] at h1 ⊢; exact he (lkIndMapStructRc rc) m' h1

private theorem wp6_mLctxEnter_mono_s7 {Γc : Env} {lctx : BitVec 64}
    {k1 k2 : BitVec 64 → BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.mLctxEnter Γc lctx k1 m)
    (hk : ∀ sh sn m', k1 sh sn m' → k2 sh sn m') :
    Env.InductiveWp6.mLctxEnter Γc lctx k2 m :=
  wp6_mRd64_lift h fun sh _ h1 => wp6_mRd64_lift h1 fun sn _ h2 =>
    wp6_cCall0_mono h2 (hk sh sn)

private theorem wp6_mLctxExit_mono_s7 {Γc : Env} {rt lctx sh sn : BitVec 64}
    {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.mLctxExit Γc rt lctx sh sn k1 m)
    (hk : ∀ m', k1 m' → k2 m') :
    Env.InductiveWp6.mLctxExit Γc rt lctx sh sn k2 m :=
  wp6_mRd64_lift h fun _ _ h1 => wp6_mWr64_lift h1 fun _ h2 =>
    wp6_mWr64_lift h2 fun _ h3 => wp6_cDec_mono h3 hk

private theorem chkCtorsPiLoop_mono_s7 {Γc : Env} {rt st idx : BitVec 64}
    {e1 e2 : BitVec 32 → BitVec 64 → Mem 64 → Prop} {d1 d2 : BitVec 64 → Mem 64 → Prop}
    (he : ∀ err tc m', e1 err tc m' → e2 err tc m') (hd : ∀ tEnd m', d1 tEnd m' → d2 tEnd m') :
    ∀ {n : Nat} {t i : BitVec 64} {m : Mem 64},
      lkAddIndChkCtorsPiLoop Γc rt st idx e1 d1 n t i m →
      lkAddIndChkCtorsPiLoop Γc rt st idx e2 d2 n t i m
  | 0, _, _, _, h => False.elim h
  | n + 1, t, i, _, h => by
    dsimp only [lkAddIndChkCtorsPiLoop] at h ⊢
    refine wp6_cCall1_mono (b := i32) h fun tag m0 h0 => ?_
    by_cases ht : tag ≠ 7#32
    · rw [ite_eq_left ht] at h0 ⊢; exact hd t m0 h0
    · rw [ite_eq_right ht] at h0 ⊢
      refine wp6_cCall1_mono (b := i64) h0 fun dom _ h1 => wp6_mRd64_lift h1 fun np _ h2 => ?_
      by_cases hlt : i.ult np = true
      · rw [ite_eq_left hlt] at h2 ⊢
        refine wp6_mArrAt_lift_s7 h2 fun _ _ h3 => wp6_cCall1_mono (b := i64) h3 fun _ _ h4 =>
          wp6_cCall1_mono (b := i64) h4 fun _ _ h5 =>
          wp6_cTryB_mono_s7 h5 (fun e m' => he e t m') fun deq _ h6 => ?_
        cases deq
        · simp only [↓reduceIte] at h6 ⊢; exact he 8#32 t _ h6
        · simp only [Bool.true_eq_false, ↓reduceIte] at h6 ⊢
          exact wp6_cCall1_mono (b := i64) h6 fun _ _ h7 => wp6_mArrAt_lift_s7 h7 fun _ _ h8 =>
            wp6_cAdopt_mono h8 (fun e m' => he e t m') fun _ _ h9 =>
            wp6_cDec_mono h9 fun _ h10 => chkCtorsPiLoop_mono_s7 he hd h10
      · rw [ite_eq_right hlt] at h2 ⊢
        refine wp6_cTryE_mono h2 (fun e m' => he e t m') fun s _ h3 => ?_
        have hErrS : ∀ e m', Env.InductiveWp6.cDec Γc rt s (e1 e t) m' →
            Env.InductiveWp6.cDec Γc rt s (e2 e t) m' :=
          fun e _ hA => wp6_cDec_mono hA (he e t)
        have hAP : ∀ mA,
            (Env.InductiveWp6.cMkLocFor Γc st t (fun e => Env.InductiveWp6.cDec Γc rt s (e1 e t))
              fun loc => Env.InductiveWp6.cGet Γc t 2#32 fun body =>
              Env.InductiveWp6.cInst1 Γc rt body loc
                (fun e => Env.InductiveWp6.cDecs Γc rt [loc, s] (e1 e t)) fun inst =>
              Env.InductiveWp6.cDecs Γc rt [t, loc, s] <|
                lkAddIndChkCtorsPiLoop Γc rt st idx e1 d1 n inst (i + 1#64)) mA →
            (Env.InductiveWp6.cMkLocFor Γc st t (fun e => Env.InductiveWp6.cDec Γc rt s (e2 e t))
              fun loc => Env.InductiveWp6.cGet Γc t 2#32 fun body =>
              Env.InductiveWp6.cInst1 Γc rt body loc
                (fun e => Env.InductiveWp6.cDecs Γc rt [loc, s] (e2 e t)) fun inst =>
              Env.InductiveWp6.cDecs Γc rt [t, loc, s] <|
                lkAddIndChkCtorsPiLoop Γc rt st idx e2 d2 n inst (i + 1#64)) mA :=
          fun _ hA => wp6_cAdopt_mono hA hErrS fun loc _ hB =>
            wp6_cCall1_mono (b := i64) hB fun _ _ hC =>
            wp6_cAdopt_mono hC (fun e _ hD => wp6_cDecs_mono hD (he e t)) fun _ _ hD =>
            wp6_cDecs_mono hD fun _ hE => chkCtorsPiLoop_mono_s7 he hd hE
        have hAI : ∀ mA,
            (Env.InductiveWp6.mRd32 (st + 88#64) fun iu m3 =>
              if iu = 0#32 then Env.InductiveWp6.cWrapRc Γc "lk_ind_check_positivity" ty2
                (st, dom, ()) (fun e => Env.InductiveWp6.cDec Γc rt s (e1 e t))
                (Env.InductiveWp6.cMkLocFor Γc st t
                  (fun e => Env.InductiveWp6.cDec Γc rt s (e1 e t)) fun loc =>
                  Env.InductiveWp6.cGet Γc t 2#32 fun body =>
                  Env.InductiveWp6.cInst1 Γc rt body loc
                    (fun e => Env.InductiveWp6.cDecs Γc rt [loc, s] (e1 e t)) fun inst =>
                  Env.InductiveWp6.cDecs Γc rt [t, loc, s] <|
                    lkAddIndChkCtorsPiLoop Γc rt st idx e1 d1 n inst (i + 1#64)) m3
              else (Env.InductiveWp6.cMkLocFor Γc st t
                  (fun e => Env.InductiveWp6.cDec Γc rt s (e1 e t)) fun loc =>
                  Env.InductiveWp6.cGet Γc t 2#32 fun body =>
                  Env.InductiveWp6.cInst1 Γc rt body loc
                    (fun e => Env.InductiveWp6.cDecs Γc rt [loc, s] (e1 e t)) fun inst =>
                  Env.InductiveWp6.cDecs Γc rt [t, loc, s] <|
                    lkAddIndChkCtorsPiLoop Γc rt st idx e1 d1 n inst (i + 1#64)) m3) mA →
            (Env.InductiveWp6.mRd32 (st + 88#64) fun iu m3 =>
              if iu = 0#32 then Env.InductiveWp6.cWrapRc Γc "lk_ind_check_positivity" ty2
                (st, dom, ()) (fun e => Env.InductiveWp6.cDec Γc rt s (e2 e t))
                (Env.InductiveWp6.cMkLocFor Γc st t
                  (fun e => Env.InductiveWp6.cDec Γc rt s (e2 e t)) fun loc =>
                  Env.InductiveWp6.cGet Γc t 2#32 fun body =>
                  Env.InductiveWp6.cInst1 Γc rt body loc
                    (fun e => Env.InductiveWp6.cDecs Γc rt [loc, s] (e2 e t)) fun inst =>
                  Env.InductiveWp6.cDecs Γc rt [t, loc, s] <|
                    lkAddIndChkCtorsPiLoop Γc rt st idx e2 d2 n inst (i + 1#64)) m3
              else (Env.InductiveWp6.cMkLocFor Γc st t
                  (fun e => Env.InductiveWp6.cDec Γc rt s (e2 e t)) fun loc =>
                  Env.InductiveWp6.cGet Γc t 2#32 fun body =>
                  Env.InductiveWp6.cInst1 Γc rt body loc
                    (fun e => Env.InductiveWp6.cDecs Γc rt [loc, s] (e2 e t)) fun inst =>
                  Env.InductiveWp6.cDecs Γc rt [t, loc, s] <|
                    lkAddIndChkCtorsPiLoop Γc rt st idx e2 d2 n inst (i + 1#64)) m3) mA := by
          intro _ hA
          refine wp6_mRd32_lift hA fun iu _ hB => ?_
          by_cases hiu : iu = 0#32
          · rw [ite_eq_left hiu] at hB ⊢; exact wp6_cWrapRc_mono_s7 hB hErrS hAP
          · rw [ite_eq_right hiu] at hB ⊢; exact hAP _ hB
        refine wp6_mRd32_lift h3 fun imp _ h4 => ?_
        by_cases himp : imp = 0#32
        · rw [ite_eq_left himp] at h4 ⊢
          refine wp6_mRd64_lift h4 fun _ _ h5 => wp6_mRd64_lift h5 fun _ _ h6 =>
            wp6_cCall1_mono (b := i64) h6 fun _ _ h7 =>
            wp6_cCall1_mono (b := i32) h7 fun geq _ h8 => ?_
          by_cases hg2 : geq = 2#32
          · rw [ite_eq_left hg2] at h8 ⊢; exact hErrS 1#32 _ h8
          · rw [ite_eq_right hg2] at h8 ⊢
            by_cases hg0 : geq = 0#32
            · rw [ite_eq_left hg0] at h8 ⊢; exact hErrS 11#32 _ h8
            · rw [ite_eq_right hg0] at h8 ⊢; exact hAI _ h8
        · rw [ite_eq_right himp] at h4 ⊢; exact hAI _ h4

private theorem chkCtorsCtorLoop_mono_s7 {Γc : Env} {rt st idx seen : BitVec 64}
    {e1 e2 : BitVec 32 → Mem 64 → Prop} {d1 d2 : Mem 64 → Prop}
    (he : ∀ e m', e1 e m' → e2 e m') (hd : ∀ m', d1 m' → d2 m') :
    ∀ {nc : Nat} {cs : BitVec 64} {m : Mem 64},
      lkAddIndChkCtorsCtorLoop Γc rt st idx seen e1 d1 nc cs m →
      lkAddIndChkCtorsCtorLoop Γc rt st idx seen e2 d2 nc cs m
  | 0, _, _, h => False.elim h
  | _ + 1, cs, _, h => by
    dsimp only [lkAddIndChkCtorsCtorLoop] at h ⊢
    by_cases hnil : cs = 0#64 ∨ (cs &&& 1#64) ≠ 0#64
    · rw [ite_eq_left hnil] at h ⊢; exact hd _ h
    · rw [ite_eq_right hnil] at h ⊢
      refine wp6_cCall1_mono (b := i64) h fun _ _ h1 => wp6_cCall1_mono (b := i64) h1 fun _ _ h2 =>
        wp6_cCall1_mono (b := i64) h2 fun _ _ h3 => wp6_mRd64_lift h3 fun _ _ h4 =>
        wp6_cCall1_mono (b := i32) h4 fun dup _ h5 => ?_
      by_cases hdup : dup ≠ 0#32
      · rw [ite_eq_left hdup] at h5 ⊢; exact he 2#32 _ h5
      · rw [ite_eq_right hdup] at h5 ⊢
        refine wp6_cPushV_mono_s7 h5 he fun _ h6 => wp6_mRd64_lift h6 fun _ _ h7 =>
          wp6_mRd64_lift h7 fun _ _ h8 => wp6_cCall1_mono (b := i32) h8 fun has _ h9 => ?_
        by_cases hhas : has ≠ 0#32
        · rw [ite_eq_left hhas] at h9 ⊢; exact he 4#32 _ h9
        · rw [ite_eq_right hhas] at h9 ⊢
          refine wp6_cStructChk_mono_s7 h9 he fun _ h10 => ?_
          dsimp only [lkAddIndChkCtorsAfterStruct] at h10 ⊢
          refine wp6_cWrapRc_mono_s7 h10 he fun _ h11 => wp6_mRd64_lift h11 fun _ _ h12 =>
            wp6_cTryE_mono h12 he fun chk _ h13 =>
            wp6_mLctxEnter_mono_s7 h13 fun sh sn _ h14 => wp6_cCall0_mono h14 fun _ ⟨np, hPi⟩ => ?_
          have hErrL : ∀ e tc m',
              (Env.InductiveWp6.cDec Γc rt tc <|
                Env.InductiveWp6.mLctxExit Γc rt (st + 48#64) sh sn
                  (Env.InductiveWp6.cDec Γc rt chk (e1 e))) m' →
              (Env.InductiveWp6.cDec Γc rt tc <|
                Env.InductiveWp6.mLctxExit Γc rt (st + 48#64) sh sn
                  (Env.InductiveWp6.cDec Γc rt chk (e2 e))) m' := fun e _ _ hA =>
            wp6_cDec_mono hA fun _ hB => wp6_mLctxExit_mono_s7 hB fun _ hC =>
              wp6_cDec_mono hC (he e)
          refine ⟨np, chkCtorsPiLoop_mono_s7 hErrL (fun tEnd _ hRet => ?_) hPi⟩
          refine wp6_cTryB_mono_s7 hRet (fun e _ => hErrL e tEnd _) fun okRet _ h15 => ?_
          cases okRet
          · simp only [↓reduceIte] at h15 ⊢; exact hErrL 13#32 tEnd _ h15
          · simp only [Bool.true_eq_false, ↓reduceIte] at h15 ⊢
            exact wp6_cDec_mono h15 fun _ h16 => wp6_mLctxExit_mono_s7 h16 fun _ h17 =>
              wp6_cCall1_mono (b := i64) h17 fun _ _ h18 => wp6_cDec_mono h18 fun _ h19 =>
              chkCtorsCtorLoop_mono_s7 he hd h19

public section

/-! ## 1. Stage-7 `TcOps`, Positivity, `is_valid_ind_app_i` & Axiom-Decl Bridges -/

/-- Semantic callback bundle over `Ψ` for the three `TcOps` function-pointer callbacks invoked by
Stage 7 (`check_constructors`): `tc_check` (`off=16`), `ensure_type` (`off=32`), and `is_def_eq`
(`off=40`).
Retained fields: `psi_mono`, `tcCheck_sem`, `ensureType_sem`, `isDefEq_sem`. -/
structure SfIndStage7TcOps (Ψ : CodeSpecEnv) (st : BitVec 64)
    (PostCheck PostEType : BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (PostDefEq : BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (PreCheck PreEType : BitVec 64 → Mem 64 → Prop)
    (PreDefEq : BitVec 64 → BitVec 64 → Mem 64 → Prop) : Prop where
  psi_mono : CodeSpecMono Ψ
  tcCheck_sem :
    ∀ {ops fnPtr tcCtx env t lps : BitVec 64} {safety : BitVec 32} {m : Mem 64} {Q : Post ty1},
      PreCheck t m →
      (∃ R, (cell64 (st + 24#64) ops ⋆ cell64 (ops + 16#64) fnPtr ⋆ cell64 (ops + 48#64) tcCtx ⋆
        cell64 (st + 16#64) env ⋆ cell (t := i32) (st + 92#64) safety ⋆ R) m) →
      Ψ fnPtr [i64, i64, i64, i32, i64, i64] ty1
        (tcCtx, env, st + 48#64, safety, t, lps, ()) m Q (fun _ _ _ _ => False) →
      Ψ fnPtr [i64, i64, i64, i32, i64, i64] ty1
        (tcCtx, env, st + 48#64, safety, t, lps, ()) m
        (fun (r, ()) m1 => Q (r, ()) m1 ∧ (r ≠ 0#64 → PostCheck t r m1))
        (fun _ _ _ _ => False)
  ensureType_sem :
    ∀ {ops fnPtr tcCtx env t : BitVec 64} {safety : BitVec 32} {m : Mem 64} {Q : Post ty1},
      PreEType t m →
      (∃ R, (cell64 (st + 24#64) ops ⋆ cell64 (ops + 32#64) fnPtr ⋆ cell64 (ops + 48#64) tcCtx ⋆
        cell64 (st + 16#64) env ⋆ cell (t := i32) (st + 92#64) safety ⋆ R) m) →
      Ψ fnPtr [i64, i64, i64, i32, i64] ty1
        (tcCtx, env, st + 48#64, safety, t, ()) m Q (fun _ _ _ _ => False) →
      Ψ fnPtr [i64, i64, i64, i32, i64] ty1
        (tcCtx, env, st + 48#64, safety, t, ()) m
        (fun (r, ()) m1 => Q (r, ()) m1 ∧ (r ≠ 0#64 → PostEType t r m1))
        (fun _ _ _ _ => False)
  isDefEq_sem :
    ∀ {ops fnPtr tcCtx env a b : BitVec 64} {safety : BitVec 32} {m : Mem 64} {Q : Post [i32]},
      PreDefEq a b m →
      (∃ R, (cell64 (st + 24#64) ops ⋆ cell64 (ops + 40#64) fnPtr ⋆ cell64 (ops + 48#64) tcCtx ⋆
        cell64 (st + 16#64) env ⋆ cell (t := i32) (st + 92#64) safety ⋆ R) m) →
      Ψ fnPtr [i64, i64, i64, i32, i64, i64] [i32]
        (tcCtx, env, st + 48#64, safety, a, b, ()) m Q (fun _ _ _ _ => False) →
      Ψ fnPtr [i64, i64, i64, i32, i64, i64] [i32]
        (tcCtx, env, st + 48#64, safety, a, b, ()) m
        (fun (r, ()) m1 => Q (r, ()) m1 ∧ (r = 1#32 → PostDefEq a b m1))
        (fun _ _ _ _ => False)

/-- Unwrap & semantically strengthen `cTryE (lkIndPreK 32) "lean__add_inductive_fn__tc_check"`. -/
theorem sfIndStage7_cTcCheck_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st t lps : BitVec 64} {m : Mem 64}
    {PostCheck PostEType PostDefEq : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {PreCheck PreEType : BitVec 64 → Mem 64 → Prop}
    {PreDefEq : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hOps : SfIndStage7TcOps (Ψ ro) st PostCheck PostEType PostDefEq PreCheck PreEType PreDefEq)
    (hPre : PreCheck t m)
    (hc : Env.InductiveWp6.cTryE (lkIndPreK 32 Γext Ψ ro) "lean__add_inductive_fn__tc_check"
      ty4 (rt, st, t, lps, ()) onErr onOk m) :
    Env.InductiveWp6.cTryE (lkIndPreK 32 Γext Ψ ro) "lean__add_inductive_fn__tc_check"
      ty4 (rt, st, t, lps, ()) onErr (fun chk m1 => onOk chk m1 ∧ PostCheck t chk m1) m := by
  rcases hc with ⟨Q0, h0, hQ0⟩
  obtain ⟨Q1, ⟨ops, fnPtr, tcCtx, env, safety, R, hm, hCall⟩, hQ1⟩ :=
    lkIndPreK_unwrap_tc_check (k := 32) (by omega) hni_tcCheck_32_s7 h0
  have hS := hOps.tcCheck_sem hPre ⟨R, hm⟩ hCall
  refine ⟨fun (ok, r, err, ()) m1 => Q1 (ok, r, err, ()) m1 ∧ (ok = true → PostCheck t r m1),
    lkIndPreK_enter_tc_check (k := 32) (by omega) hni_tcCheck_32_s7
      ⟨ops, fnPtr, tcCtx, env, safety, R, hm, ?_⟩,
    fun ⟨ok, r, err, ⟨⟩⟩ m1 ⟨hq, hp⟩ => by
      have hBase := hQ0 (ok, r, err, ()) m1 (hQ1 (ok, r, err, ()) m1 hq)
      cases ok <;> simp only [Bool.true_eq_false, ↓reduceIte] at hBase ⊢
      · exact hBase
      · exact ⟨hBase, hp rfl⟩⟩
  exact hOps.psi_mono fnPtr _ _ _ m _ _ hS fun ⟨r, ⟨⟩⟩ m1 ⟨hq, hpost⟩ => by
    dsimp only at hq ⊢
    by_cases hr : r = 0#64
    · rw [ite_eq_left hr] at hq ⊢; exact ⟨hq, fun ht => by cases ht⟩
    · rw [ite_eq_right hr] at hq ⊢; exact ⟨hq, fun _ => hpost hr⟩

/-- Unwrap & strengthen `cTryE (lkIndPreK 32) "lean__add_inductive_fn__ensure_type"`. -/
theorem sfIndStage7_cEnsureType_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st t : BitVec 64} {m : Mem 64}
    {PostCheck PostEType PostDefEq : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {PreCheck PreEType : BitVec 64 → Mem 64 → Prop}
    {PreDefEq : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hOps : SfIndStage7TcOps (Ψ ro) st PostCheck PostEType PostDefEq PreCheck PreEType PreDefEq)
    (hPre : PreEType t m)
    (hc : Env.InductiveWp6.cTryE (lkIndPreK 32 Γext Ψ ro) "lean__add_inductive_fn__ensure_type"
      ty3 (rt, st, t, ()) onErr onOk m) :
    Env.InductiveWp6.cTryE (lkIndPreK 32 Γext Ψ ro) "lean__add_inductive_fn__ensure_type"
      ty3 (rt, st, t, ()) onErr (fun s m1 => onOk s m1 ∧ PostEType t s m1) m := by
  rcases hc with ⟨Q0, h0, hQ0⟩
  obtain ⟨Q1, ⟨ops, fnPtr, tcCtx, env, safety, R, hm, hCall⟩, hQ1⟩ :=
    lkIndPreK_unwrap_ensure_type (k := 32) (by omega) hni_ensureType_32_s7 h0
  have hS := hOps.ensureType_sem hPre ⟨R, hm⟩ hCall
  refine ⟨fun (ok, r, err, ()) m1 => Q1 (ok, r, err, ()) m1 ∧ (ok = true → PostEType t r m1),
    lkIndPreK_enter_ensure_type (k := 32) (by omega) hni_ensureType_32_s7
      ⟨ops, fnPtr, tcCtx, env, safety, R, hm, ?_⟩,
    fun ⟨ok, r, err, ⟨⟩⟩ m1 ⟨hq, hp⟩ => by
      have hBase := hQ0 (ok, r, err, ()) m1 (hQ1 (ok, r, err, ()) m1 hq)
      cases ok <;> simp only [Bool.true_eq_false, ↓reduceIte] at hBase ⊢
      · exact hBase
      · exact ⟨hBase, hp rfl⟩⟩
  exact hOps.psi_mono fnPtr _ _ _ m _ _ hS fun ⟨r, ⟨⟩⟩ m1 ⟨hq, hpost⟩ => by
    dsimp only at hq ⊢
    by_cases hr : r = 0#64
    · rw [ite_eq_left hr] at hq ⊢; exact ⟨hq, fun ht => by cases ht⟩
    · rw [ite_eq_right hr] at hq ⊢; exact ⟨hq, fun _ => hpost hr⟩

/-- Unwrap & semantically strengthen `cDefEq (lkIndPreK 32)`. -/
theorem sfIndStage7_cIsDefEq_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st a b : BitVec 64} {m : Mem 64}
    {PostCheck PostEType PostDefEq : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {PreCheck PreEType : BitVec 64 → Mem 64 → Prop}
    {PreDefEq : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Bool → Mem 64 → Prop}
    (hOps : SfIndStage7TcOps (Ψ ro) st PostCheck PostEType PostDefEq PreCheck PreEType PreDefEq)
    (hPre : PreDefEq a b m)
    (hc : Env.InductiveWp6.cDefEq (lkIndPreK 32 Γext Ψ ro) rt st a b onErr onOk m) :
    Env.InductiveWp6.cDefEq (lkIndPreK 32 Γext Ψ ro) rt st a b onErr
      (fun deq m1 => onOk deq m1 ∧ (deq = true → PostDefEq a b m1)) m := by
  rcases hc with ⟨Q0, h0, hQ0⟩
  obtain ⟨Q1, ⟨ops, fnPtr, tcCtx, env, safety, R, hm, hCall⟩, hQ1⟩ :=
    lkIndPreK_unwrap_is_def_eq (k := 32) (by omega) hni_isDefEq_32_s7 h0
  have hS := hOps.isDefEq_sem hPre ⟨R, hm⟩ hCall
  refine ⟨fun (ok, deq, err, ()) m1 =>
      Q1 (ok, deq, err, ()) m1 ∧ (ok = true → deq = true → PostDefEq a b m1),
    lkIndPreK_enter_is_def_eq (k := 32) (by omega) hni_isDefEq_32_s7
      ⟨ops, fnPtr, tcCtx, env, safety, R, hm, ?_⟩,
    fun ⟨ok, deq, err, ⟨⟩⟩ m1 ⟨hq, hp⟩ => by
      have hBase := hQ0 (ok, deq, err, ()) m1 (hQ1 (ok, deq, err, ()) m1 hq)
      cases ok <;> simp only [Bool.true_eq_false, ↓reduceIte] at hBase ⊢
      · exact hBase
      · exact ⟨hBase, hp rfl⟩⟩
  exact hOps.psi_mono fnPtr _ _ _ m _ _ hS fun ⟨r, ⟨⟩⟩ m1 ⟨hq, hpost⟩ => by
    dsimp only at hq ⊢
    by_cases hr : r = 2#32
    · rw [ite_eq_left hr] at hq ⊢; exact ⟨hq, fun ht _ => by cases ht⟩
    · rw [ite_eq_right hr] at hq ⊢; exact ⟨hq, fun _ hd => hpost (by simpa using hd)⟩

/-- Unwrap & semantically strengthen `cWrapRc (lkIndPreK 32) "lk_ind_check_positivity"` via
`lkIndPre32_unwrap_check_positivity` / `lkIndPre32_enter_check_positivity`! -/
theorem sfIndStage7_cPositivity_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {st dom : BitVec 64} {m : Mem 64} {PostPos : Mem 64 → Prop}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Mem 64 → Prop}
    (hPos : ∀ {Q : Post [i32]},
      lkIndCheckPositivitySpec
        (Env.InductiveWp5.cSpec (lkIndPreK 25 Γext Ψ ro) "lean__add_inductive_fn__whnf" ty3 tyExpE)
        (Env.InductiveWp5.cSpec (lkIndPreK 25 Γext Ψ ro) "lk_ind_has_ind_occ" ty2 [i32])
        (Env.InductiveWp5.cSpec (lkIndPreK 25 Γext Ψ ro) "lk_ind_mk_local_decl_for" ty2 ty1)
        (Env.InductiveWp5.cSpec (lkIndPreK 25 Γext Ψ ro) "lk_expr_instantiate1" ty3 ty1)
        (Env.InductiveWp5.cSpec (lkIndPreK 25 Γext Ψ ro) "lk_ind_is_valid_ind_app" ty2 ty1)
        (st, dom, ()) m Q (fun _ _ _ _ => False) →
      lkIndCheckPositivitySpec
        (Env.InductiveWp5.cSpec (lkIndPreK 25 Γext Ψ ro) "lean__add_inductive_fn__whnf" ty3 tyExpE)
        (Env.InductiveWp5.cSpec (lkIndPreK 25 Γext Ψ ro) "lk_ind_has_ind_occ" ty2 [i32])
        (Env.InductiveWp5.cSpec (lkIndPreK 25 Γext Ψ ro) "lk_ind_mk_local_decl_for" ty2 ty1)
        (Env.InductiveWp5.cSpec (lkIndPreK 25 Γext Ψ ro) "lk_expr_instantiate1" ty3 ty1)
        (Env.InductiveWp5.cSpec (lkIndPreK 25 Γext Ψ ro) "lk_ind_is_valid_ind_app" ty2 ty1)
        (st, dom, ()) m (fun (rc, ()) m1 => Q (rc, ()) m1 ∧ (rc = 0#32 → PostPos m1))
        (fun _ _ _ _ => False))
    (hc : Env.InductiveWp6.cWrapRc (lkIndPreK 32 Γext Ψ ro) "lk_ind_check_positivity"
      ty2 (st, dom, ()) onErr onOk m) :
    Env.InductiveWp6.cWrapRc (lkIndPreK 32 Γext Ψ ro) "lk_ind_check_positivity"
      ty2 (st, dom, ()) onErr (fun m1 => onOk m1 ∧ PostPos m1) m := by
  rcases hc with ⟨Q0, h0, hQ0⟩
  obtain ⟨Q1, h1, hQ1⟩ := lkIndPre32_unwrap_check_positivity h0
  refine ⟨_, lkIndPre32_enter_check_positivity (hPos h1), fun ⟨rc, ⟨⟩⟩ m1 ⟨hq, hp⟩ => ?_⟩
  have hBase := hQ0 (rc, ()) m1 (hQ1 (rc, ()) m1 hq)
  dsimp only at hBase ⊢
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc] at hBase ⊢; exact hBase
  · rw [ite_eq_right hrc] at hBase ⊢; exact ⟨hBase, hp (Decidable.of_not_not hrc)⟩

/-- Unwrap & strengthen `cTryB (lkIndPreK 32) "lean__add_inductive_fn__is_valid_ind_app_i"`. -/
theorem sfIndStage7_cValidIndAppI_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st t idx : BitVec 64} {m : Mem 64} {PostVal : Mem 64 → Prop}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Bool → Mem 64 → Prop}
    (hVal : ∀ {Q : Post tyExpB},
      lkAddIndIsValidIndAppISpec (lkIndPreK 22 Γext Ψ ro) (rt, st, t, idx, ()) m Q
        (fun _ _ _ _ => False) →
      lkAddIndIsValidIndAppISpec (lkIndPreK 22 Γext Ψ ro) (rt, st, t, idx, ()) m
        (fun (ok, ret, err, ()) m1 =>
          Q (ok, ret, err, ()) m1 ∧ (ok = true → ret = true → PostVal m1))
        (fun _ _ _ _ => False))
    (hc : Env.InductiveWp6.cTryB (lkIndPreK 32 Γext Ψ ro)
      "lean__add_inductive_fn__is_valid_ind_app_i" ty4 (rt, st, t, idx, ()) onErr onOk m) :
    Env.InductiveWp6.cTryB (lkIndPreK 32 Γext Ψ ro)
      "lean__add_inductive_fn__is_valid_ind_app_i" ty4 (rt, st, t, idx, ()) onErr
      (fun ret m1 => onOk ret m1 ∧ (ret = true → PostVal m1)) m := by
  rcases hc with ⟨Q0, h0, hQ0⟩
  obtain ⟨Q1, h1, hQ1⟩ :=
    lkIndPreK_unwrap_is_valid_ind_app_i (k := 32) (by omega) hni_validApp_32_s7 h0
  refine ⟨_, lkIndPreK_enter_is_valid_ind_app_i (k := 32) (by omega) hni_validApp_32_s7 (hVal h1),
    fun ⟨ok, ret, err, ⟨⟩⟩ m1 ⟨hq, hp⟩ => ?_⟩
  have hBase := hQ0 (ok, ret, err, ()) m1 (hQ1 (ok, ret, err, ()) m1 hq)
  cases ok <;> simp only [Bool.true_eq_false, ↓reduceIte] at hBase ⊢
  · exact hBase
  · exact ⟨hBase, hp rfl⟩

/-- Unwrap & semantically strengthen
`cTryV (lkIndPreK 32) "lean__add_inductive_fn__declare_inductive_types_as_axioms"` via
`lkIndPre32_unwrap_decl_axioms` / `lkIndPre32_enter_decl_axioms`! -/
theorem sfIndStage7_cDeclAxioms_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st axNames : BitVec 64} {m : Mem 64} {PostAx : Mem 64 → Prop}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Mem 64 → Prop}
    (hAx : ∀ {Q : Post tyExpV},
      lkAddIndDeclareAxiomsSpec (lkIndPreK 31 Γext Ψ ro) (rt, st, axNames, ()) m Q
        (fun _ _ _ _ => False) →
      lkAddIndDeclareAxiomsSpec (lkIndPreK 31 Γext Ψ ro) (rt, st, axNames, ()) m
        (fun (ok, err, ()) m1 => Q (ok, err, ()) m1 ∧ (ok = true → PostAx m1))
        (fun _ _ _ _ => False))
    (hc : Env.InductiveWp6.cTryV (lkIndPreK 32 Γext Ψ ro)
      "lean__add_inductive_fn__declare_inductive_types_as_axioms" ty3
      (rt, st, axNames, ()) onErr onOk m) :
    Env.InductiveWp6.cTryV (lkIndPreK 32 Γext Ψ ro)
      "lean__add_inductive_fn__declare_inductive_types_as_axioms" ty3
      (rt, st, axNames, ()) onErr (fun m1 => onOk m1 ∧ PostAx m1) m := by
  rcases hc with ⟨Q0, h0, hQ0⟩
  obtain ⟨Q1, h1, hQ1⟩ := lkIndPre32_unwrap_decl_axioms h0
  refine ⟨_, lkIndPre32_enter_decl_axioms (hAx h1), fun ⟨ok, err, ⟨⟩⟩ m1 ⟨hq, hp⟩ => ?_⟩
  have hBase := hQ0 (ok, err, ()) m1 (hQ1 (ok, err, ()) m1 hq)
  cases ok <;> simp only [Bool.true_eq_false, ↓reduceIte] at hBase ⊢
  · exact hBase
  · exact ⟨hBase, hp rfl⟩

/-! ## 2. Stage-7 Compiled Constructor-Pi & Constructor-List Walkers -/

/-- **Compiled Stage-7 Constructor-Pi Walker (`sfIndStage7_piLoop_sem`)**:
walks compiled `lkAddIndChkCtorsPiLoop (lkIndPreK 32 Γext Ψ ro)` by induction on `n`, pinning
`st + 80#64 = np`, unwrapping `ensure_type` (`sfIndStage7_cEnsureType_sem`) on field steps,
threading parameter (`i < np`) and field (`i ≥ np`) semantic steps, and delivering `PiInv` into
`onDone' tEnd`! -/
theorem sfIndStage7_piLoop_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st idx np : BitVec 64}
    {PostCheck PostEType PostDefEq : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {PreCheck PreEType : BitVec 64 → Mem 64 → Prop}
    {PreDefEq : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {PiInv : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {onErr : BitVec 32 → BitVec 64 → Mem 64 → Prop}
    {onDone onDone' : BitVec 64 → Mem 64 → Prop}
    (hOps : SfIndStage7TcOps (Ψ ro) st PostCheck PostEType PostDefEq PreCheck PreEType PreDefEq)
    (hTagPres : ∀ i t m (k : BitVec 32 → Mem 64 → Prop), PiInv i t m →
      Env.InductiveWp6.cTag (lkIndPreK 32 Γext Ψ ro) t k m →
      Env.InductiveWp6.cTag (lkIndPreK 32 Γext Ψ ro) t (fun tg m0 => k tg m0 ∧ PiInv i t m0) m)
    (hDomPin : ∀ i t m0 (k : BitVec 64 → Mem 64 → Prop), PiInv i t m0 →
      Env.InductiveWp6.cGet (lkIndPreK 32 Γext Ψ ro) t 1#32 k m0 →
      Env.InductiveWp6.cGet (lkIndPreK 32 Γext Ψ ro) t 1#32
        (fun dom m1 => k dom m1 ∧ PiInv i t m1 ∧ (∃ R, (cell64 (st + 80#64) np ⋆ R) m1) ∧
          (i.ult np = false → PreEType dom m1)) m0)
    (hParamStep : ∀ i t dom m1 (K : BitVec 64 → Mem 64 → Prop),
      PiInv i t m1 → i.ult np = true →
      (Env.InductiveWp6.mParamAt st i fun pI =>
       Env.InductiveWp6.cGet (lkIndPreK 32 Γext Ψ ro) pI 0#32 fun pNm =>
       Env.InductiveWp6.cCall1 (lkIndPreK 32 Γext Ψ ro) "lk_lctx_get_type" ty2 i64
         (st + 48#64, pNm, ()) fun pTy =>
       Env.InductiveWp6.cDefEq (lkIndPreK 32 Γext Ψ ro) rt st dom pTy (fun e => onErr e t)
         fun deq m2 =>
           if deq = false then onErr 8#32 t m2
           else
             (Env.InductiveWp6.cGet (lkIndPreK 32 Γext Ψ ro) t 2#32 fun body =>
              Env.InductiveWp6.mParamAt st i fun pI2 =>
              Env.InductiveWp6.cInst1 (lkIndPreK 32 Γext Ψ ro) rt body pI2 (fun e => onErr e t)
                fun inst => Env.InductiveWp6.cDec (lkIndPreK 32 Γext Ψ ro) rt t (K inst)) m2) m1 →
      (Env.InductiveWp6.mParamAt st i fun pI =>
       Env.InductiveWp6.cGet (lkIndPreK 32 Γext Ψ ro) pI 0#32 fun pNm =>
       Env.InductiveWp6.cCall1 (lkIndPreK 32 Γext Ψ ro) "lk_lctx_get_type" ty2 i64
         (st + 48#64, pNm, ()) fun pTy =>
       Env.InductiveWp6.cDefEq (lkIndPreK 32 Γext Ψ ro) rt st dom pTy (fun e => onErr e t)
         fun deq m2 =>
           if deq = false then onErr 8#32 t m2
           else
             (Env.InductiveWp6.cGet (lkIndPreK 32 Γext Ψ ro) t 2#32 fun body =>
              Env.InductiveWp6.mParamAt st i fun pI2 =>
              Env.InductiveWp6.cInst1 (lkIndPreK 32 Γext Ψ ro) rt body pI2 (fun e => onErr e t)
                fun inst => Env.InductiveWp6.cDec (lkIndPreK 32 Γext Ψ ro) rt t
                  (fun m3 => K inst m3 ∧ PiInv (i + 1#64) inst m3)) m2) m1)
    (hFieldStep : ∀ i t dom s m2 (K : BitVec 64 → Mem 64 → Prop),
      i.ult np = false → PostEType dom s m2 →
      (let errS e := Env.InductiveWp6.cDec (lkIndPreK 32 Γext Ψ ro) rt s (onErr e t)
       let afterPos := Env.InductiveWp6.cMkLocFor (lkIndPreK 32 Γext Ψ ro) st t errS fun loc =>
         Env.InductiveWp6.cGet (lkIndPreK 32 Γext Ψ ro) t 2#32 fun body =>
         Env.InductiveWp6.cInst1 (lkIndPreK 32 Γext Ψ ro) rt body loc
           (fun e => Env.InductiveWp6.cDecs (lkIndPreK 32 Γext Ψ ro) rt [loc, s] (onErr e t))
           fun inst => Env.InductiveWp6.cDecs (lkIndPreK 32 Γext Ψ ro) rt [t, loc, s] (K inst)
       let afterImp := Env.InductiveWp6.mRd32 (st + 88#64) fun iu m3 =>
         if iu = 0#32 then Env.InductiveWp6.cWrapRc (lkIndPreK 32 Γext Ψ ro)
           "lk_ind_check_positivity" ty2 (st, dom, ()) errS afterPos m3 else afterPos m3
       Env.InductiveWp6.mRd32 (st + 264#64) fun imp m2' =>
         if imp = 0#32 then
           (Env.InductiveWp6.mRd64 (st + 8#64) fun pool =>
            Env.InductiveWp6.mRd64 (st + 112#64) fun rLvl =>
            Env.InductiveWp6.cGet (lkIndPreK 32 Γext Ψ ro) s 0#32 fun sLvl =>
            Env.InductiveWp6.cCall1 (lkIndPreK 32 Γext Ψ ro) "lk_level_is_geq" ty4 i32
              (rt, pool, rLvl, sLvl, ()) fun geq m3 =>
                if geq = 2#32 then errS 1#32 m3
                else if geq = 0#32 then errS 11#32 m3 else afterImp m3) m2'
         else afterImp m2') m2 →
      (let errS e := Env.InductiveWp6.cDec (lkIndPreK 32 Γext Ψ ro) rt s (onErr e t)
       let afterPos := Env.InductiveWp6.cMkLocFor (lkIndPreK 32 Γext Ψ ro) st t errS fun loc =>
         Env.InductiveWp6.cGet (lkIndPreK 32 Γext Ψ ro) t 2#32 fun body =>
         Env.InductiveWp6.cInst1 (lkIndPreK 32 Γext Ψ ro) rt body loc
           (fun e => Env.InductiveWp6.cDecs (lkIndPreK 32 Γext Ψ ro) rt [loc, s] (onErr e t))
           fun inst => Env.InductiveWp6.cDecs (lkIndPreK 32 Γext Ψ ro) rt [t, loc, s]
             (fun m3 => K inst m3 ∧ PiInv (i + 1#64) inst m3)
       let afterImp := Env.InductiveWp6.mRd32 (st + 88#64) fun iu m3 =>
         if iu = 0#32 then Env.InductiveWp6.cWrapRc (lkIndPreK 32 Γext Ψ ro)
           "lk_ind_check_positivity" ty2 (st, dom, ()) errS afterPos m3 else afterPos m3
       Env.InductiveWp6.mRd32 (st + 264#64) fun imp m2' =>
         if imp = 0#32 then
           (Env.InductiveWp6.mRd64 (st + 8#64) fun pool =>
            Env.InductiveWp6.mRd64 (st + 112#64) fun rLvl =>
            Env.InductiveWp6.cGet (lkIndPreK 32 Γext Ψ ro) s 0#32 fun sLvl =>
            Env.InductiveWp6.cCall1 (lkIndPreK 32 Γext Ψ ro) "lk_level_is_geq" ty4 i32
              (rt, pool, rLvl, sLvl, ()) fun geq m3 =>
                if geq = 2#32 then errS 1#32 m3
                else if geq = 0#32 then errS 11#32 m3 else afterImp m3) m2'
         else afterImp m2') m2)
    (hDone : ∀ i t m, PiInv i t m → onDone t m → onDone' t m) :
    ∀ (n : Nat) (t i : BitVec 64) (m : Mem 64),
      PiInv i t m →
      lkAddIndChkCtorsPiLoop (lkIndPreK 32 Γext Ψ ro) rt st idx onErr onDone n t i m →
      lkAddIndChkCtorsPiLoop (lkIndPreK 32 Γext Ψ ro) rt st idx onErr onDone' n t i m
  | 0, _, _, _, _, h => False.elim h
  | n + 1, t, i, m, hInv, hL => by
    let Γ := lkIndPreK 32 Γext Ψ ro
    dsimp only [lkAddIndChkCtorsPiLoop] at hL ⊢
    refine wp6_cCall1_mono (b := i32) (hTagPres i t m _ hInv hL) fun tag m0 ⟨h0, hInv0⟩ => ?_
    by_cases ht : tag ≠ 7#32
    · rw [ite_eq_left ht] at h0 ⊢; exact hDone i t m0 hInv0 h0
    · rw [ite_eq_right ht] at h0 ⊢
      refine wp6_cCall1_mono (b := i64) (hDomPin i t m0 _ hInv0 h0)
        fun dom m1 ⟨h1, hInv1, ⟨Rn, hmNp⟩, hPreET⟩ => ?_
      refine wp6_mRd64_pin hmNp h1 fun hBr => ?_
      by_cases hlt : i.ult np = true
      · rw [ite_eq_left hlt] at hBr ⊢
        have hP := hParamStep i t dom m1
          (fun inst m3 => lkAddIndChkCtorsPiLoop Γ rt st idx onErr onDone n inst (i + 1#64) m3)
          hInv1 hlt hBr
        refine wp6_mArrAt_lift_s7 hP fun _ _ h2 => wp6_cCall1_mono (b := i64) h2 fun _ _ h3 =>
          wp6_cCall1_mono (b := i64) h3 fun _ _ h4 =>
          wp6_cTryB_mono_s7 h4 (fun _ _ hx => hx) fun deq _ h5 => ?_
        cases deq
        · simp only [↓reduceIte] at h5 ⊢; exact h5
        · simp only [Bool.true_eq_false, ↓reduceIte] at h5 ⊢
          exact wp6_cCall1_mono (b := i64) h5 fun _ _ h6 => wp6_mArrAt_lift_s7 h6 fun _ _ h7 =>
            wp6_cAdopt_mono h7 (fun _ _ hx => hx) fun inst _ h8 =>
            wp6_cDec_mono h8 fun m3 ⟨hRec, hInvN⟩ =>
              sfIndStage7_piLoop_sem hOps hTagPres hDomPin hParamStep hFieldStep hDone
                n inst (i + 1#64) m3 hInvN hRec
      · rw [ite_eq_right hlt] at hBr ⊢
        have hFlt : i.ult np = false := Bool.eq_false_iff.mpr hlt
        refine wp6_cTryE_mono (sfIndStage7_cEnsureType_sem hOps (hPreET hFlt) hBr)
          (fun _ _ hx => hx) fun s m2 ⟨h2, hPostET⟩ => ?_
        have hF := hFieldStep i t dom s m2
          (fun inst m3 => lkAddIndChkCtorsPiLoop Γ rt st idx onErr onDone n inst (i + 1#64) m3)
          hFlt hPostET h2
        have hAP : ∀ mA,
            (Env.InductiveWp6.cMkLocFor Γ st t (fun e => Env.InductiveWp6.cDec Γ rt s (onErr e t))
              fun loc => Env.InductiveWp6.cGet Γ t 2#32 fun body =>
              Env.InductiveWp6.cInst1 Γ rt body loc
                (fun e => Env.InductiveWp6.cDecs Γ rt [loc, s] (onErr e t)) fun inst =>
              Env.InductiveWp6.cDecs Γ rt [t, loc, s] fun m3 =>
                lkAddIndChkCtorsPiLoop Γ rt st idx onErr onDone n inst (i + 1#64) m3 ∧
                  PiInv (i + 1#64) inst m3) mA →
            (Env.InductiveWp6.cMkLocFor Γ st t (fun e => Env.InductiveWp6.cDec Γ rt s (onErr e t))
              fun loc => Env.InductiveWp6.cGet Γ t 2#32 fun body =>
              Env.InductiveWp6.cInst1 Γ rt body loc
                (fun e => Env.InductiveWp6.cDecs Γ rt [loc, s] (onErr e t)) fun inst =>
              Env.InductiveWp6.cDecs Γ rt [t, loc, s] <|
                lkAddIndChkCtorsPiLoop Γ rt st idx onErr onDone' n inst (i + 1#64)) mA :=
          fun _ hA => wp6_cAdopt_mono hA (fun _ _ hx => hx) fun loc _ hB =>
            wp6_cCall1_mono (b := i64) hB fun _ _ hC =>
            wp6_cAdopt_mono hC (fun _ _ hx => hx) fun inst _ hD =>
            wp6_cDecs_mono hD fun m3 ⟨hRec, hInvN⟩ =>
              sfIndStage7_piLoop_sem hOps hTagPres hDomPin hParamStep hFieldStep hDone
                n inst (i + 1#64) m3 hInvN hRec
        have hAI : ∀ mA,
            (Env.InductiveWp6.mRd32 (st + 88#64) fun iu m3 =>
              if iu = 0#32 then Env.InductiveWp6.cWrapRc Γ "lk_ind_check_positivity" ty2
                (st, dom, ()) (fun e => Env.InductiveWp6.cDec Γ rt s (onErr e t))
                (Env.InductiveWp6.cMkLocFor Γ st t
                  (fun e => Env.InductiveWp6.cDec Γ rt s (onErr e t)) fun loc =>
                  Env.InductiveWp6.cGet Γ t 2#32 fun body =>
                  Env.InductiveWp6.cInst1 Γ rt body loc
                    (fun e => Env.InductiveWp6.cDecs Γ rt [loc, s] (onErr e t)) fun inst =>
                  Env.InductiveWp6.cDecs Γ rt [t, loc, s] fun m4 =>
                    lkAddIndChkCtorsPiLoop Γ rt st idx onErr onDone n inst (i + 1#64) m4 ∧
                      PiInv (i + 1#64) inst m4) m3
              else (Env.InductiveWp6.cMkLocFor Γ st t
                  (fun e => Env.InductiveWp6.cDec Γ rt s (onErr e t)) fun loc =>
                  Env.InductiveWp6.cGet Γ t 2#32 fun body =>
                  Env.InductiveWp6.cInst1 Γ rt body loc
                    (fun e => Env.InductiveWp6.cDecs Γ rt [loc, s] (onErr e t)) fun inst =>
                  Env.InductiveWp6.cDecs Γ rt [t, loc, s] fun m4 =>
                    lkAddIndChkCtorsPiLoop Γ rt st idx onErr onDone n inst (i + 1#64) m4 ∧
                      PiInv (i + 1#64) inst m4) m3) mA →
            (Env.InductiveWp6.mRd32 (st + 88#64) fun iu m3 =>
              if iu = 0#32 then Env.InductiveWp6.cWrapRc Γ "lk_ind_check_positivity" ty2
                (st, dom, ()) (fun e => Env.InductiveWp6.cDec Γ rt s (onErr e t))
                (Env.InductiveWp6.cMkLocFor Γ st t
                  (fun e => Env.InductiveWp6.cDec Γ rt s (onErr e t)) fun loc =>
                  Env.InductiveWp6.cGet Γ t 2#32 fun body =>
                  Env.InductiveWp6.cInst1 Γ rt body loc
                    (fun e => Env.InductiveWp6.cDecs Γ rt [loc, s] (onErr e t)) fun inst =>
                  Env.InductiveWp6.cDecs Γ rt [t, loc, s] <|
                    lkAddIndChkCtorsPiLoop Γ rt st idx onErr onDone' n inst (i + 1#64)) m3
              else (Env.InductiveWp6.cMkLocFor Γ st t
                  (fun e => Env.InductiveWp6.cDec Γ rt s (onErr e t)) fun loc =>
                  Env.InductiveWp6.cGet Γ t 2#32 fun body =>
                  Env.InductiveWp6.cInst1 Γ rt body loc
                    (fun e => Env.InductiveWp6.cDecs Γ rt [loc, s] (onErr e t)) fun inst =>
                  Env.InductiveWp6.cDecs Γ rt [t, loc, s] <|
                    lkAddIndChkCtorsPiLoop Γ rt st idx onErr onDone' n inst (i + 1#64)) m3) mA := by
          intro _ hA
          refine wp6_mRd32_lift hA fun iu _ hB => ?_
          by_cases hiu : iu = 0#32
          · rw [ite_eq_left hiu] at hB ⊢; exact wp6_cWrapRc_mono_s7 hB (fun _ _ hx => hx) hAP
          · rw [ite_eq_right hiu] at hB ⊢; exact hAP _ hB
        refine wp6_mRd32_lift hF fun imp _ h3 => ?_
        by_cases himp : imp = 0#32
        · rw [ite_eq_left himp] at h3 ⊢
          refine wp6_mRd64_lift h3 fun _ _ h4 => wp6_mRd64_lift h4 fun _ _ h5 =>
            wp6_cCall1_mono (b := i64) h5 fun _ _ h6 =>
            wp6_cCall1_mono (b := i32) h6 fun geq _ h7 => ?_
          by_cases hg2 : geq = 2#32
          · rw [ite_eq_left hg2] at h7 ⊢; exact h7
          · rw [ite_eq_right hg2] at h7 ⊢
            by_cases hg0 : geq = 0#32
            · rw [ite_eq_left hg0] at h7 ⊢; exact h7
            · rw [ite_eq_right hg0] at h7 ⊢; exact hAI _ h7
        · rw [ite_eq_right himp] at h3 ⊢; exact hAI _ h3

/-- **Compiled Stage-7 Constructor-List Walker (`sfIndStage7_ctorLoop_sem`)**:
walks compiled `lkAddIndChkCtorsCtorLoop (lkIndPreK 32 Γext Ψ ro)` by induction on `nc`, threading
`CtorInv cs m` across each constructor (`ind_name_in_vec`, `lk_env_contains`, `cStructChk`,
`lkAddIndChkCtorsAfterStruct`) and delivering `CtorInv cs m` into `onDone' m` when `cs` is nil! -/
theorem sfIndStage7_ctorLoop_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st idx seen : BitVec 64} {CtorInv : BitVec 64 → Mem 64 → Prop}
    {onErr : BitVec 32 → Mem 64 → Prop} {onDone onDone' : Mem 64 → Prop}
    (hStep : ∀ (cs : BitVec 64) (m : Mem 64) (K : BitVec 64 → Mem 64 → Prop),
      CtorInv cs m → ¬ (cs = 0#64 ∨ (cs &&& 1#64) ≠ 0#64) →
      (Env.InductiveWp6.cListHead (lkIndPreK 32 Γext Ψ ro) cs fun cnstr =>
       Env.InductiveWp6.cCtorName (lkIndPreK 32 Γext Ψ ro) cnstr fun nm =>
       Env.InductiveWp6.cCtorType (lkIndPreK 32 Γext Ψ ro) cnstr fun t0 =>
       Env.InductiveWp6.mRd64 (st + 8#64) fun pool =>
       Env.InductiveWp6.cCall1 (lkIndPreK 32 Γext Ψ ro) "ind_name_in_vec" ty3 i32
         (pool, seen, nm, ()) fun dup m1 =>
         if dup ≠ 0#32 then onErr 2#32 m1
         else
           (Env.InductiveWp6.cPushBor (lkIndPreK 32 Γext Ψ ro) rt seen nm onErr <|
            Env.InductiveWp6.mRd64 (st + 8#64) fun pool2 =>
            Env.InductiveWp6.mRd64 (st + 16#64) fun env2 =>
            Env.InductiveWp6.cCall1 (lkIndPreK 32 Γext Ψ ro) "lk_env_contains" ty3 i32
              (pool2, env2, nm, ()) fun has m2 =>
              if has ≠ 0#32 then onErr 4#32 m2
              else Env.InductiveWp6.cStructChk (lkIndPreK 32 Γext Ψ ro) rt t0 onErr
                (lkAddIndChkCtorsAfterStruct (lkIndPreK 32 Γext Ψ ro) rt st idx cs t0 onErr K) m2)
             m1) m →
      (Env.InductiveWp6.cListHead (lkIndPreK 32 Γext Ψ ro) cs fun cnstr =>
       Env.InductiveWp6.cCtorName (lkIndPreK 32 Γext Ψ ro) cnstr fun nm =>
       Env.InductiveWp6.cCtorType (lkIndPreK 32 Γext Ψ ro) cnstr fun t0 =>
       Env.InductiveWp6.mRd64 (st + 8#64) fun pool =>
       Env.InductiveWp6.cCall1 (lkIndPreK 32 Γext Ψ ro) "ind_name_in_vec" ty3 i32
         (pool, seen, nm, ()) fun dup m1 =>
         if dup ≠ 0#32 then onErr 2#32 m1
         else
           (Env.InductiveWp6.cPushBor (lkIndPreK 32 Γext Ψ ro) rt seen nm onErr <|
            Env.InductiveWp6.mRd64 (st + 8#64) fun pool2 =>
            Env.InductiveWp6.mRd64 (st + 16#64) fun env2 =>
            Env.InductiveWp6.cCall1 (lkIndPreK 32 Γext Ψ ro) "lk_env_contains" ty3 i32
              (pool2, env2, nm, ()) fun has m2 =>
              if has ≠ 0#32 then onErr 4#32 m2
              else Env.InductiveWp6.cStructChk (lkIndPreK 32 Γext Ψ ro) rt t0 onErr
                (lkAddIndChkCtorsAfterStruct (lkIndPreK 32 Γext Ψ ro) rt st idx cs t0 onErr
                  (fun csNxt m3 => K csNxt m3 ∧ CtorInv csNxt m3)) m2) m1) m)
    (hDone : ∀ cs m, CtorInv cs m → (cs = 0#64 ∨ (cs &&& 1#64) ≠ 0#64) → onDone m → onDone' m) :
    ∀ (nc : Nat) (cs : BitVec 64) (m : Mem 64),
      CtorInv cs m →
      lkAddIndChkCtorsCtorLoop (lkIndPreK 32 Γext Ψ ro) rt st idx seen onErr onDone nc cs m →
      lkAddIndChkCtorsCtorLoop (lkIndPreK 32 Γext Ψ ro) rt st idx seen onErr onDone' nc cs m
  | 0, _, _, _, h => False.elim h
  | nc + 1, cs, m, hInv, hL => by
    let Γ := lkIndPreK 32 Γext Ψ ro
    dsimp only [lkAddIndChkCtorsCtorLoop] at hL ⊢
    by_cases hnil : cs = 0#64 ∨ (cs &&& 1#64) ≠ 0#64
    · rw [ite_eq_left hnil] at hL ⊢; exact hDone cs m hInv hnil hL
    · rw [ite_eq_right hnil] at hL ⊢
      have hS := hStep cs m (lkAddIndChkCtorsCtorLoop Γ rt st idx seen onErr onDone nc) hInv hnil hL
      refine wp6_cCall1_mono (b := i64) hS fun _ _ h1 => wp6_cCall1_mono (b := i64) h1 fun _ _ h2 =>
        wp6_cCall1_mono (b := i64) h2 fun _ _ h3 => wp6_mRd64_lift h3 fun _ _ h4 =>
        wp6_cCall1_mono (b := i32) h4 fun dup _ h5 => ?_
      by_cases hdup : dup ≠ 0#32
      · rw [ite_eq_left hdup] at h5 ⊢; exact h5
      · rw [ite_eq_right hdup] at h5 ⊢
        refine wp6_cPushV_mono_s7 h5 (fun _ _ hx => hx) fun _ h6 =>
          wp6_mRd64_lift h6 fun _ _ h7 => wp6_mRd64_lift h7 fun _ _ h8 =>
          wp6_cCall1_mono (b := i32) h8 fun has _ h9 => ?_
        by_cases hhas : has ≠ 0#32
        · rw [ite_eq_left hhas] at h9 ⊢; exact h9
        · rw [ite_eq_right hhas] at h9 ⊢
          refine wp6_cStructChk_mono_s7 h9 (fun _ _ hx => hx) fun _ h10 => ?_
          dsimp only [lkAddIndChkCtorsAfterStruct] at h10 ⊢
          refine wp6_cWrapRc_mono_s7 h10 (fun _ _ hx => hx) fun _ h11 =>
            wp6_mRd64_lift h11 fun _ _ h12 =>
            wp6_cTryE_mono h12 (fun _ _ hx => hx) fun chk _ h13 =>
            wp6_mLctxEnter_mono_s7 h13 fun sh sn _ h14 => wp6_cCall0_mono h14 fun _ ⟨np, hPi⟩ => ?_
          refine ⟨np, chkCtorsPiLoop_mono_s7 (fun _ _ _ hx => hx) (fun tEnd _ hRet => ?_) hPi⟩
          refine wp6_cTryB_mono_s7 hRet (fun _ _ hx => hx) fun okRet _ h15 => ?_
          cases okRet
          · simp only [↓reduceIte] at h15 ⊢; exact h15
          · simp only [Bool.true_eq_false, ↓reduceIte] at h15 ⊢
            exact wp6_cDec_mono h15 fun _ h16 => wp6_mLctxExit_mono_s7 h16 fun _ h17 =>
              wp6_cCall1_mono (b := i64) h17 fun csNxt _ h18 =>
              wp6_cDec_mono h18 fun m3 ⟨hRec, hInvN⟩ =>
                sfIndStage7_ctorLoop_sem hStep hDone nc csNxt m3 hInvN hRec

/-! ## 3. Stage-7 `LkIndLoopOkSpec` & `LkIndLoopStageSpec` Dischargers -/

/-- Structured semantic soundness bundle for Stage 7 (`check_constructors` on `lkIndPreK 32`):
connects `Inv6` across temporary axiom declaration (`declare_inductive_types_as_axioms`), per-ind
constructor verification (`lkAddIndChkCtorsCtorLoop`), and axiom erasure (`cEraseVec` + `cVecDel`)
into `SfIndEarlySt7`.
Retained fields: `axioms_enter`, `ind_sz_pin`, `ind_exit`, `ind_step`. -/
structure SfIndStage7LoopSem (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (den : LkHeapDen) (env : Spec.VEnv) (lkenv : LkEnv)
    (rt pool envPtr opsPtr st : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType) (vd : VInductDecl)
    (Inv6 : Mem 64 → Prop) (indSz : BitVec 64)
    (IndLoopI : BitVec 64 → BitVec 64 → Mem 64 → Prop) : Prop where
  axioms_enter : ∀ {m : Mem 64} {onErr : BitVec 32 → Mem 64 → Prop}
      {onOk : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop},
    Inv6 m →
    (Env.InductiveWp6.cNewVec (lkIndPreK 32 Γext Ψ ro) rt onErr fun axNames =>
     Env.InductiveWp6.mRd64 (st + 8#64) fun pool1 =>
     Env.InductiveWp6.mRd64 (st + 16#64) fun env1 =>
     Env.InductiveWp6.cTryV (lkIndPreK 32 Γext Ψ ro)
       "lean__add_inductive_fn__declare_inductive_types_as_axioms" ty3 (rt, st, axNames, ())
       (fun e => Env.InductiveWp6.cEraseVec (lkIndPreK 32 Γext Ψ ro) rt pool1 env1 axNames <|
         Env.InductiveWp6.cVecDel (lkIndPreK 32 Γext Ψ ro) rt axNames (onErr e))
       (onOk pool1 env1 axNames)) m →
    (Env.InductiveWp6.cNewVec (lkIndPreK 32 Γext Ψ ro) rt onErr fun axNames =>
     Env.InductiveWp6.mRd64 (st + 8#64) fun pool1 =>
     Env.InductiveWp6.mRd64 (st + 16#64) fun env1 =>
     Env.InductiveWp6.cTryV (lkIndPreK 32 Γext Ψ ro)
       "lean__add_inductive_fn__declare_inductive_types_as_axioms" ty3 (rt, st, axNames, ())
       (fun e => Env.InductiveWp6.cEraseVec (lkIndPreK 32 Γext Ψ ro) rt pool1 env1 axNames <|
         Env.InductiveWp6.cVecDel (lkIndPreK 32 Γext Ψ ro) rt axNames (onErr e))
       (fun m1 => onOk pool1 env1 axNames m1 ∧ pool1 = pool ∧ env1 = envPtr ∧
         IndLoopI axNames 0#64 m1)) m
  ind_sz_pin : ∀ {axNames idx : BitVec 64} {m : Mem 64},
    IndLoopI axNames idx m → ∃ R, (cell64 (st + 176#64) indSz ⋆ R) m
  ind_exit : ∀ {axNames idx : BitVec 64} {m : Mem 64} {K : Mem 64 → Prop},
    IndLoopI axNames idx m → idx.ult indSz = false →
    (Env.InductiveWp6.cEraseVec (lkIndPreK 32 Γext Ψ ro) rt pool envPtr axNames <|
      Env.InductiveWp6.cVecDel (lkIndPreK 32 Γext Ψ ro) rt axNames K) m →
    (Env.InductiveWp6.cEraseVec (lkIndPreK 32 Γext Ψ ro) rt pool envPtr axNames <|
      Env.InductiveWp6.cVecDel (lkIndPreK 32 Γext Ψ ro) rt axNames
        (fun m' => K m' ∧
          SfIndEarlySt7 den env lkenv rt pool envPtr opsPtr st lps np tys vd m')) m
  ind_step : ∀ {axNames idx : BitVec 64} {m : Mem 64}
      {onErr : BitVec 32 → Mem 64 → Prop} {onNext : Mem 64 → Prop},
    IndLoopI axNames idx m → idx.ult indSz = true →
    (Env.InductiveWp6.mIndAt st idx fun it =>
     Env.InductiveWp6.cNewVec (lkIndPreK 32 Γext Ψ ro) rt onErr fun seen =>
     Env.InductiveWp6.cIndCtors (lkIndPreK 32 Γext Ψ ro) it fun cs0 m1 =>
       ∃ nc : Nat, lkAddIndChkCtorsCtorLoop (lkIndPreK 32 Γext Ψ ro) rt st idx seen
         (fun e => Env.InductiveWp6.cVecDel (lkIndPreK 32 Γext Ψ ro) rt seen (onErr e))
         (Env.InductiveWp6.cVecDel (lkIndPreK 32 Γext Ψ ro) rt seen onNext) nc cs0 m1) m →
    (Env.InductiveWp6.mIndAt st idx fun it =>
     Env.InductiveWp6.cNewVec (lkIndPreK 32 Γext Ψ ro) rt onErr fun seen =>
     Env.InductiveWp6.cIndCtors (lkIndPreK 32 Γext Ψ ro) it fun cs0 m1 =>
       ∃ nc : Nat, lkAddIndChkCtorsCtorLoop (lkIndPreK 32 Γext Ψ ro) rt st idx seen
         (fun e => Env.InductiveWp6.cVecDel (lkIndPreK 32 Γext Ψ ro) rt seen (onErr e))
         (Env.InductiveWp6.cVecDel (lkIndPreK 32 Γext Ψ ro) rt seen
           (fun m2 => onNext m2 ∧ IndLoopI axNames (idx + 1#64) m2)) nc cs0 m1) m

/-- **Stage-7 Pure `ok = true` Invariant Discharger (`sfIndStage7_chkCtors_ok_sem`)**:
walks real compiled `lkAddIndChkCtorsSpec (lkIndPreK 32 Γext Ψ ro)` and `lkAddIndChkCtorsIndLoop`
by induction on fuel `n` to discharge `LkIndLoopOkSpec` into `SfIndEarlySt7`! -/
theorem sfIndStage7_chkCtors_ok_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : LkHeapDen} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr opsPtr st : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {vd : VInductDecl}
    {Inv6 : Mem 64 → Prop} {indSz : BitVec 64}
    {IndLoopI : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hSem : SfIndStage7LoopSem Γext Ψ ro den env lkenv rt pool envPtr opsPtr st
      lps np tys vd Inv6 indSz IndLoopI) :
    LkIndLoopOkSpec (lkAddIndChkCtorsSpec (lkIndPreK 32 Γext Ψ ro))
      rt st Inv6 (SfIndEarlySt7 den env lkenv rt pool envPtr opsPtr st lps np tys vd) := by
  let Γ := lkIndPreK 32 Γext Ψ ro
  intro m Q hPre hSpec
  let Q' : Post tyExpV := fun (ok, err, ()) m' =>
    Q (ok, err, ()) m' ∧
    (ok = true → SfIndEarlySt7 den env lkenv rt pool envPtr opsPtr st lps np tys vd m')
  have hErrQ : ∀ e m', Q (false, e, ()) m' → Q' (false, e, ()) m' :=
    fun _ _ hq => ⟨hq, fun hf => by cases hf⟩
  have hIndWalk : ∀ (axNames : BitVec 64) (n : Nat) (idx : BitVec 64) (mx : Mem 64),
      IndLoopI axNames idx mx →
      lkAddIndChkCtorsIndLoop Γ rt st pool envPtr axNames Q n idx mx →
      lkAddIndChkCtorsIndLoop Γ rt st pool envPtr axNames Q' n idx mx := by
    intro axNames n; induction n with
    | zero => intro _ _ _ h; exact False.elim h
    | succ n ih =>
      intro idx mx hI hL
      dsimp only [lkAddIndChkCtorsIndLoop] at hL ⊢
      obtain ⟨Rs, hmS⟩ := hSem.ind_sz_pin hI
      refine wp6_mRd64_pin hmS hL fun hBr => ?_
      by_cases hlt : idx.ult indSz = false
      · rw [ite_eq_left hlt] at hBr ⊢
        exact wp6_cEraseVec_mono (hSem.ind_exit hI hlt hBr) fun _ h1 =>
          wp6_cVecDel_mono h1 fun m' ⟨hq, hst7⟩ => ⟨hq, fun _ => hst7⟩
      · rw [ite_eq_right hlt] at hBr ⊢
        have hTlt : idx.ult indSz = true := by cases h : idx.ult indSz <;> simp_all
        have hStep := hSem.ind_step hI hTlt hBr
        have hExLift : ∀ e m',
            (Env.InductiveWp6.cEraseVec Γ rt pool envPtr axNames <|
              Env.InductiveWp6.cVecDel Γ rt axNames fun m2 => Q (false, e, ()) m2) m' →
            (Env.InductiveWp6.cEraseVec Γ rt pool envPtr axNames <|
              Env.InductiveWp6.cVecDel Γ rt axNames fun m2 => Q' (false, e, ()) m2) m' :=
          fun e _ hA => wp6_cEraseVec_mono hA fun _ hB => wp6_cVecDel_mono hB (hErrQ e)
        refine wp6_mArrAt_lift_s7 hStep fun _ _ h1 =>
          wp6_cAdopt_mono h1 hExLift fun seen _ h2 =>
          wp6_cCall1_mono (b := i64) h2 fun cs0 _ ⟨nc, hC⟩ =>
          ⟨nc, chkCtorsCtorLoop_mono_s7
            (fun e _ hA => wp6_cVecDel_mono hA (hExLift e))
            (fun _ hA => wp6_cVecDel_mono hA fun m2 ⟨hRec, hIn⟩ => ih (idx + 1#64) m2 hIn hRec) hC⟩
  dsimp only [lkAddIndChkCtorsSpec] at hSpec ⊢
  have hAx := hSem.axioms_enter hPre hSpec
  refine wp6_cAdopt_mono hAx hErrQ fun axNames _ h1 =>
    wp6_mRd64_lift h1 fun pool1 _ h2 => wp6_mRd64_lift h2 fun env1 _ h3 =>
    wp6_cTryV_mono h3
      (fun e _ hA => wp6_cEraseVec_mono hA fun _ hB => wp6_cVecDel_mono hB (hErrQ e))
      (fun m1 ⟨⟨n, hInd⟩, hPeq, hEeq, hI0⟩ => by
        subst hPeq; subst hEeq; exact ⟨n, hIndWalk axNames n 0#64 m1 hI0 hInd⟩)

/-- Postcondition monotonicity for `lkAddIndChkCtorsSpec Γc` (zero `CodeSpecMono` needed). -/
theorem sfIndStage7_chkCtors_mono {Γc : Env} {rt st : BitVec 64} {m : Mem 64} {Q1 Q2 : Post tyExpV}
    (hImp : ∀ r m', Q1 r m' → Q2 r m')
    (h : lkAddIndChkCtorsSpec Γc (rt, st, ()) m Q1 (fun _ _ _ _ => False)) :
    lkAddIndChkCtorsSpec Γc (rt, st, ()) m Q2 (fun _ _ _ _ => False) := by
  dsimp only [lkAddIndChkCtorsSpec] at h ⊢
  refine wp6_cAdopt_mono h (fun e m' => hImp (false, e, ()) m') fun axNames _ h1 =>
    wp6_mRd64_lift h1 fun pool _ h2 => wp6_mRd64_lift h2 fun env _ h3 => ?_
  have hEx : ∀ e m',
      (Env.InductiveWp6.cEraseVec Γc rt pool env axNames <|
        Env.InductiveWp6.cVecDel Γc rt axNames fun m2 => Q1 (false, e, ()) m2) m' →
      (Env.InductiveWp6.cEraseVec Γc rt pool env axNames <|
        Env.InductiveWp6.cVecDel Γc rt axNames fun m2 => Q2 (false, e, ()) m2) m' :=
    fun e _ hA => wp6_cEraseVec_mono hA fun _ hB => wp6_cVecDel_mono hB (hImp (false, e, ()))
  refine wp6_cTryV_mono h3 hEx fun _ ⟨n, hInd⟩ => ⟨n, ?_⟩
  let rec goInd : ∀ {k : Nat} {idx : BitVec 64} {m0 : Mem 64},
      lkAddIndChkCtorsIndLoop Γc rt st pool env axNames Q1 k idx m0 →
      lkAddIndChkCtorsIndLoop Γc rt st pool env axNames Q2 k idx m0
    | 0, _, _, h0 => False.elim h0
    | _ + 1, idx, _, h0 => by
      dsimp only [lkAddIndChkCtorsIndLoop] at h0 ⊢
      refine wp6_mRd64_lift h0 fun sz _ h4 => ?_
      by_cases hlt : idx.ult sz = false
      · rw [ite_eq_left hlt] at h4 ⊢
        exact wp6_cEraseVec_mono h4 fun _ h5 => wp6_cVecDel_mono h5 (hImp (true, 0#32, ()))
      · rw [ite_eq_right hlt] at h4 ⊢
        exact wp6_mArrAt_lift_s7 h4 fun _ _ h5 => wp6_cAdopt_mono h5 hEx fun seen _ h6 =>
          wp6_cCall1_mono (b := i64) h6 fun _ _ ⟨nc, hC⟩ =>
          ⟨nc, chkCtorsCtorLoop_mono_s7
            (fun e _ hA => wp6_cVecDel_mono hA (hEx e))
            (fun _ hA => wp6_cVecDel_mono hA fun _ hB => goInd hB) hC⟩
  exact goInd hInd

/-- **Stage-7 Full Compiled Semantic Discharger (`sfIndStage7_chkCtors_sem_compiled`)**:
composes `sfIndStage7_chkCtors_ok_sem` with `MR 108`'s `sfIndStage7_chkCtors_compiled` to
discharge `LkIndLoopStageSpec` on `lkAddIndChkCtorsSpec (lkIndPreK 32 Γext Ψ ro)`! -/
theorem sfIndStage7_chkCtors_sem_compiled {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (hΨm : CodeSpecMono (Ψ ro)) {den : LkHeapDen} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr opsPtr st : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {vd : VInductDecl}
    {Inv6 : Mem 64 → Prop} {indSz : BitVec 64}
    {IndLoopI : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hSem : SfIndStage7LoopSem Γext Ψ ro den env lkenv rt pool envPtr opsPtr st
      lps np tys vd Inv6 indSz IndLoopI) :
    LkIndLoopStageSpec (lkAddIndChkCtorsSpec (lkIndPreK 32 Γext Ψ ro))
      rt st Inv6 (SfIndEarlySt7 den env lkenv rt pool envPtr opsPtr st lps np tys vd) :=
  sfIndStage7_chkCtors_compiled hΨm (sfIndStage7_chkCtors_ok_sem hSem)

end

/-! ## 4. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 SfIndStage7TcOps
#assert_std3 sfIndStage7_cTcCheck_sem
#assert_std3 sfIndStage7_cEnsureType_sem
#assert_std3 sfIndStage7_cIsDefEq_sem
#assert_std3 sfIndStage7_cPositivity_sem
#assert_std3 sfIndStage7_cValidIndAppI_sem
#assert_std3 sfIndStage7_cDeclAxioms_sem
#assert_std3 sfIndStage7_piLoop_sem
#assert_std3 sfIndStage7_ctorLoop_sem
#assert_std3 SfIndStage7LoopSem
#assert_std3 sfIndStage7_chkCtors_ok_sem
#assert_std3 sfIndStage7_chkCtors_mono
#assert_std3 sfIndStage7_chkCtors_sem_compiled

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarlyStage7
