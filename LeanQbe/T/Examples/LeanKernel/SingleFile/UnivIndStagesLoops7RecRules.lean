/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Callees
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
# Wave-E6 Inductive Loop Stages RecRules: `is_rec_argument`, `mk_rec_rules`, & Callee Error Wrappers
(`SingleFile/UnivIndStagesLoops7RecRules`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
recursive-rule & `lkIndPreK` callee error-soundness shard:

1. **`is_rec_argument` & Shared Recursor-Loop Error Soundness**:
   - `lkAddIndIsRecArgSpec_err_ne_zero`, `wp6_cIsRecArg_err`, `wp6_recPiLoop_err`,
     `wp6_recXsLoop_err`, `wp6_recUiLoop_err`, `wp6_recCtorEnter_err`.
2. **`mk_rec_rules` Unconditional Error Soundness**:
   - `lkAddIndMkRecRulesSpec_err_ne_zero`, `wp6_cMkRecRules_err`.
3. **Direct `lkIndPreK` `cCall` / `cTry*` Error-Soundness Wrappers**:
   - `wp5_cAddConstTracked_err`, `wp5_cIsRec_err`, `wp5_cTcCheck_err`, `wp5_cEnsureSort_err`,
     `wp5_cIsDefEq_err`, `wp6_cDeclAxioms_err`, `wp6_cCollectCs_err`, `wp6_cCollectMinors_err`,
     `wp6_cAddConstTracked_err`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7RecRules

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Env
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs (lkCps lkCps_mono SpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs (CodeSpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp6
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Callees
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndStagesLoops7RecRules leaked arch imports: {arch.toList}"

local notation "ty1" => ([i64] : List Ty)
local notation "ty2" => ([i64, i64] : List Ty)
local notation "ty3" => ([i64, i64, i64] : List Ty)
local notation "ty4" => ([i64, i64, i64, i64] : List Ty)
local notation "ty6" => ([i64, i64, i64, i64, i64, i64] : List Ty)
local notation "tyExpV" => ([Ty.bool, i32] : List Ty)
local notation "tyExpB" => ([Ty.bool, Ty.bool, i32] : List Ty)
local notation "tyExpE" => ([Ty.bool, i64, i32] : List Ty)
local notation "tyExpOE" => ([Ty.bool, Ty.bool, i64, i32] : List Ty)

/-! ## 0. Private Empty-Context `t_kernel_rfl` Step-Disjointness & `cSpec` Monotonicity -/

private theorem hni_whnf_27_r7 :
    ((((lkIndDecl6_fns ++ lkIndRem37_fns).take 27).drop 17).any
      fun g => g.name == "lean__add_inductive_fn__whnf") = false := by t_kernel_rfl

private theorem hni_whnf_37_r7 :
    ((((lkIndDecl6_fns ++ lkIndRem37_fns).take 37).drop 17).any
      fun g => g.name == "lean__add_inductive_fn__whnf") = false := by t_kernel_rfl

private theorem hni_infer_37_r7 :
    ((((lkIndDecl6_fns ++ lkIndRem37_fns).take 37).drop 18).any
      fun g => g.name == "lean__add_inductive_fn__infer_type") = false := by t_kernel_rfl

private theorem hni_getIdxs_37_r7 :
    ((((lkIndDecl6_fns ++ lkIndRem37_fns).take 37).drop 27).any
      fun g => g.name == "lean__add_inductive_fn__get_I_indices") = false := by t_kernel_rfl

private theorem hni_isRecArg_37_r7 :
    ((((lkIndDecl6_fns ++ lkIndRem37_fns).take 37).drop 28).any
      fun g => g.name == "lean__add_inductive_fn__is_rec_argument") = false := by t_kernel_rfl

private theorem cSpec_mono_r7 {Γc : Env} {f : Sym} {as bs : List Ty} :
    SpecMono (Env.InductiveWp5.cSpec Γc f as bs) :=
  fun _ _ _ _ _ _ h hi => wp5_cCall_mono h hi

public section

/-! ## 1. `is_rec_argument` & Shared Recursor-Loop Error Soundness -/

/-- Unconditional error-code soundness for `lkAddIndIsRecArgSpec (lkIndPreK 27 Γext Ψ ro)`. -/
theorem lkAddIndIsRecArgSpec_err_ne_zero {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (hΨm : CodeSpecMono (Ψ ro)) {xs : Tup Val ty3} {m : Mem 64} {Q : Post tyExpOE}
    (h : lkAddIndIsRecArgSpec (lkIndPreK 27 Γext Ψ ro) xs m Q (fun _ _ _ _ => False)) :
    lkAddIndIsRecArgSpec (lkIndPreK 27 Γext Ψ ro) xs m
      (fun (ok, hv, v, err, ()) m' => Q (ok, hv, v, err, ()) m' ∧ (ok = false → err ≠ 0#32))
      (fun _ _ _ _ => False) := by
  rcases xs with ⟨rt, st, t, ⟨⟩⟩
  let Q' : Post tyExpOE := fun (ok, hv, v, err, ()) m' =>
    Q (ok, hv, v, err, ()) m' ∧ (ok = false → err ≠ 0#32)
  have hLoop : ∀ (sh sn : BitVec 64) (n : Nat) (cur : BitVec 64) (m0 : Mem 64),
      lkIsRecArgLoop (lkIndPreK 27 Γext Ψ ro) rt st sh sn Q n cur m0 →
      lkIsRecArgLoop (lkIndPreK 27 Γext Ψ ro) rt st sh sn Q' n cur m0 := by
    intro sh sn n; induction n with
    | zero =>
      intro cur m0 h0
      dsimp only [lkIsRecArgLoop] at h0 ⊢
      refine wp5_cTag_mono h0 fun tg _ ⟨htg, h1⟩ =>
        ⟨htg, wp5_cCall1_mono (b := i64) h1 fun r _ h2 =>
          wp5_cDec_mono h2 fun _ h3 => wp5_mScopedLctxExit_mono h3 fun _ h4 => ?_⟩
      by_cases h1f : r = 0xFFFFFFFFFFFFFFFF#64
      · rw [ite_eq_left h1f] at h4 ⊢; exact ⟨h4, fun _ => by decide⟩
      · rw [ite_eq_right h1f] at h4 ⊢
        by_cases h2f : r = 0xFFFFFFFFFFFFFFFE#64
        · rw [ite_eq_left h2f] at h4 ⊢; exact ⟨h4, fun hf => by cases hf⟩
        · rw [ite_eq_right h2f] at h4 ⊢; exact ⟨h4, fun hf => by cases hf⟩
    | succ k ih =>
      intro cur m0 h0
      dsimp only [lkIsRecArgLoop] at h0 ⊢
      refine wp5_cTag_mono h0 fun tg _ ⟨htg, h1⟩ =>
        ⟨htg, wp5_cCall1_mono (b := i64) h1 fun loc _ h2 => ?_⟩
      by_cases hl : loc = 0#64
      · rw [ite_eq_left hl] at h2 ⊢
        exact wp5_cDec_mono h2 fun _ h3 => wp5_mScopedLctxExit_mono h3 fun _ hq =>
          ⟨hq, fun _ => by decide⟩
      · rw [ite_eq_right hl] at h2 ⊢
        refine wp5_cGet_mono h2 fun _ _ h3 => wp5_cCall1_mono (b := i64) h3 fun inst _ h4 => ?_
        by_cases hi : inst = 0#64
        · rw [ite_eq_left hi] at h4 ⊢
          exact wp5_cDec_mono h4 fun _ h5 => wp5_cDec_mono h5 fun _ h6 =>
            wp5_mScopedLctxExit_mono h6 fun _ hq => ⟨hq, fun _ => by decide⟩
        · rw [ite_eq_right hi] at h4 ⊢
          have hw := lkIndPreK_cCall_whnf_err (k := 27) (by omega) hni_whnf_27_r7 hΨm h4
          refine wp5_cCall_mono hw fun ⟨okW, nw, errW, ⟨⟩⟩ _ ⟨h5, herrW⟩ => ?_
          cases okW
          · simp only [↓reduceIte] at h5 ⊢
            exact wp5_cDec_mono h5 fun _ h6 => wp5_cDec_mono h6 fun _ h7 =>
              wp5_cDec_mono h7 fun _ h8 => wp5_mScopedLctxExit_mono h8 fun _ hq =>
                ⟨hq, fun _ => herrW rfl⟩
          · simp only [Bool.true_eq_false, ↓reduceIte] at h5 ⊢
            exact wp5_cDec_mono h5 fun _ h6 => wp5_cDec_mono h6 fun _ h7 =>
              wp5_cDec_mono h7 fun m5 h8 => ih nw m5 h8
  dsimp only [lkAddIndIsRecArgSpec] at h ⊢
  refine wp5_mScopedLctxEnter_mono h fun sh sn _ h1 => ?_
  have hw := lkIndPreK_cCall_whnf_err (k := 27) (by omega) hni_whnf_27_r7 hΨm h1
  refine wp5_cCall_mono hw fun ⟨ok0, cur0, err0, ⟨⟩⟩ m2 ⟨h2, herr0⟩ => ?_
  cases ok0
  · simp only [↓reduceIte] at h2 ⊢
    exact wp5_mScopedLctxExit_mono h2 fun _ hq => ⟨hq, fun _ => herr0 rfl⟩
  · simp only [Bool.true_eq_false, ↓reduceIte] at h2 ⊢
    rcases h2 with ⟨n, hn⟩; exact ⟨n, hLoop sh sn n cur0 m2 hn⟩

/-- `InductiveWp6.cTryOU` error-code nonzero monotonicity for
`"lean__add_inductive_fn__is_rec_argument"` in `lkIndPreK k` (`27 < k`). -/
theorem wp6_cIsRecArg_err {k : Nat} (hlt : 27 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 28).any
      fun g => g.name == "lean__add_inductive_fn__is_rec_argument") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} (hΨm : CodeSpecMono (Ψ ro))
    {rt st t : BitVec 64} {e1 e2 : BitVec 32 → Mem 64 → Prop}
    {k1 k2 : Bool → BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.cTryOU (lkIndPreK k Γext Ψ ro)
      "lean__add_inductive_fn__is_rec_argument" ty3 (rt, st, t, ()) e1 k1 m)
    (he : ∀ e m', e ≠ 0#32 → e1 e m' → e2 e m') (hk : ∀ hv v m', k1 hv v m' → k2 hv v m') :
    Env.InductiveWp6.cTryOU (lkIndPreK k Γext Ψ ro)
      "lean__add_inductive_fn__is_rec_argument" ty3 (rt, st, t, ()) e2 k2 m := by
  rcases h with ⟨Q0, hc, hQ0⟩
  obtain ⟨Q1, hs, hQ1⟩ := lkIndPreK_unwrap_is_rec_argument hlt hni hc
  have hs' := lkAddIndIsRecArgSpec_err_ne_zero hΨm hs
  refine ⟨_, lkIndPreK_enter_is_rec_argument hlt hni hs',
    fun ⟨ok, hv, v, err, ⟨⟩⟩ m' ⟨hq1, herr⟩ => ?_⟩
  have h0 := hQ0 _ _ (hQ1 _ _ hq1)
  cases ok
  · simp only [↓reduceIte] at h0 ⊢; exact he err m' (herr rfl) h0
  · simp only [Bool.true_eq_false, ↓reduceIte] at h0 ⊢; exact hk hv v m' h0

/-- `InductiveWp6.lkAddIndRecPiLoop` error-code nonzero monotonicity in `lkIndPreK k` (`27 < k`). -/
theorem wp6_recPiLoop_err {k : Nat} (hlt : 27 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 28).any
      fun g => g.name == "lean__add_inductive_fn__is_rec_argument") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} (hΨm : CodeSpecMono (Ψ ro))
    {rt self bu uVec : BitVec 64}
    {e1 e2 : BitVec 32 → BitVec 64 → Mem 64 → Prop}
    {d1 d2 : BitVec 64 → Mem 64 → Prop} :
    ∀ {n : Nat} {t i : BitVec 64} {m : Mem 64},
      lkAddIndRecPiLoop (lkIndPreK k Γext Ψ ro) rt self bu uVec e1 d1 n t i m →
      (∀ e tc m', e ≠ 0#32 → e1 e tc m' → e2 e tc m') →
      (∀ tEnd m', d1 tEnd m' → d2 tEnd m') →
      lkAddIndRecPiLoop (lkIndPreK k Γext Ψ ro) rt self bu uVec e2 d2 n t i m
  | 0, _, _, _, h, _, _ => False.elim h
  | n + 1, t, i, m, h, he, hd => by
    dsimp only [lkAddIndRecPiLoop] at h ⊢
    refine wp6_cCall1_mono (b := i32) h fun tag m0 h0 => ?_
    by_cases ht : tag ≠ 7#32
    · rw [ite_eq_left ht] at h0 ⊢; exact hd t m0 h0
    · rw [ite_eq_right ht] at h0 ⊢
      refine wp6_mRd64_lift h0 fun nparams _ h1 => ?_
      by_cases hltP : i.ult nparams = true
      · rw [ite_eq_left hltP] at h1 ⊢
        exact wp6_cCall1_mono (b := i64) h1 fun _ _ h2 =>
          wp6_mArrAt_lift h2 fun _ h3 =>
          wp6_cAdopt_err h3 (fun e m' hne => he e t m' hne) fun _ _ h4 =>
          wp6_cDec_mono h4 fun _ h5 => wp6_recPiLoop_err hlt hni hΨm h5 he hd
      · rw [ite_eq_right hltP] at h1 ⊢
        refine wp6_cAdopt_err h1 (fun e m' hne => he e t m' hne) fun l _ h2 =>
          wp6_cPushV_err h2 (fun e _ hne h3 => wp6_cDec_mono h3 (he e t · hne)) fun _ h3 =>
          wp6_cCall1_mono (b := i64) h3 fun _ _ h4 =>
          wp6_cIsRecArg_err hlt hni hΨm h4 (fun e _ hne h5 => wp6_cDec_mono h5 (he e t · hne))
            fun hv _ m2 h5 => ?_
        have hAfter : ∀ mA,
            (Env.InductiveWp6.cGet (lkIndPreK k Γext Ψ ro) t 2#32 fun body =>
              Env.InductiveWp6.cInst1 (lkIndPreK k Γext Ψ ro) rt body l
                (fun e => Env.InductiveWp6.cDec (lkIndPreK k Γext Ψ ro) rt 1#64 (e1 e t))
                fun nxt => Env.InductiveWp6.cDecs (lkIndPreK k Γext Ψ ro) rt [t, 1#64] <|
                  lkAddIndRecPiLoop (lkIndPreK k Γext Ψ ro) rt self bu uVec e1 d1 n nxt
                    (i + 1#64)) mA →
            (Env.InductiveWp6.cGet (lkIndPreK k Γext Ψ ro) t 2#32 fun body =>
              Env.InductiveWp6.cInst1 (lkIndPreK k Γext Ψ ro) rt body l
                (fun e => Env.InductiveWp6.cDec (lkIndPreK k Γext Ψ ro) rt 1#64 (e2 e t))
                fun nxt => Env.InductiveWp6.cDecs (lkIndPreK k Γext Ψ ro) rt [t, 1#64] <|
                  lkAddIndRecPiLoop (lkIndPreK k Γext Ψ ro) rt self bu uVec e2 d2 n nxt
                    (i + 1#64)) mA := fun _ hA =>
          wp6_cCall1_mono (b := i64) hA fun _ _ hB =>
            wp6_cAdopt_err hB (fun e _ hne hC => wp6_cDec_mono hC (he e t · hne)) fun _ _ hC =>
            wp6_cDecs_mono hC fun _ hD => wp6_recPiLoop_err hlt hni hΨm hD he hd
        by_cases hhv : hv = true
        · rw [ite_eq_left hhv] at h5 ⊢
          exact wp6_cPushV_err h5 (fun e _ hne h6 => wp6_cDec_mono h6 (he e t · hne)) hAfter
        · rw [ite_eq_right hhv] at h5 ⊢; exact hAfter m2 h5

/-- `InductiveWp6.lkAddIndRecXsLoop` error-code nonzero monotonicity in `lkIndPreK k` (`16 < k`). -/
theorem wp6_recXsLoop_err {k : Nat} (hlt : 16 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 17).any
      fun g => g.name == "lean__add_inductive_fn__whnf") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} (hΨm : CodeSpecMono (Ψ ro))
    {rt self xs : BitVec 64}
    {e1 e2 : BitVec 32 → BitVec 64 → Mem 64 → Prop}
    {d1 d2 : BitVec 64 → Mem 64 → Prop} :
    ∀ {n : Nat} {uTy : BitVec 64} {m : Mem 64},
      lkAddIndRecXsLoop (lkIndPreK k Γext Ψ ro) rt self xs e1 d1 n uTy m →
      (∀ e u m', e ≠ 0#32 → e1 e u m' → e2 e u m') →
      (∀ uEnd m', d1 uEnd m' → d2 uEnd m') →
      lkAddIndRecXsLoop (lkIndPreK k Γext Ψ ro) rt self xs e2 d2 n uTy m
  | 0, _, _, h, _, _ => False.elim h
  | n + 1, uTy, m, h, he, hd => by
    dsimp only [lkAddIndRecXsLoop] at h ⊢
    refine wp6_cCall1_mono (b := i32) h fun tag m0 h0 => ?_
    by_cases ht : tag ≠ 7#32
    · rw [ite_eq_left ht] at h0 ⊢; exact hd uTy m0 h0
    · rw [ite_eq_right ht] at h0 ⊢
      exact wp6_cAdopt_err h0 (fun e m' hne => he e uTy m' hne) fun _ _ h1 =>
        wp6_cPushV_err h1 (fun e _ hne h2 => wp6_cDec_mono h2 (he e uTy · hne)) fun _ h2 =>
        wp6_cCall1_mono (b := i64) h2 fun _ _ h3 =>
        wp6_cAdopt_err h3 (fun e _ hne h4 => wp6_cDec_mono h4 (he e uTy · hne)) fun _ _ h4 =>
        wp6_cWhnf_err hlt hni hΨm h4
          (fun e _ hne h5 => wp6_cDec_mono h5 fun _ h6 => wp6_cDec_mono h6 (he e uTy · hne))
          fun _ _ h5 => wp6_cDecs_mono h5 fun _ h6 => wp6_recXsLoop_err hlt hni hΨm h6 he hd

/-- `InductiveWp6.lkAddIndRecUiLoop` error-code nonzero monotonicity in `lkIndPreK k` (`17 < k`). -/
theorem wp6_recUiLoop_err {k : Nat} (hltW : 16 < k) (hltI : 17 < k)
    (hniW : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 17).any
      fun g => g.name == "lean__add_inductive_fn__whnf") = false)
    (hniI : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 18).any
      fun g => g.name == "lean__add_inductive_fn__infer_type") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} (hΨm : CodeSpecMono (Ψ ro))
    {rt self uVec : BitVec 64} {e1 e2 : BitVec 32 → Mem 64 → Prop}
    {onItem1 onItem2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      (Mem 64 → Prop) → Mem 64 → Prop}
    {d1 d2 : Mem 64 → Prop} :
    ∀ {n : Nat} {ui : BitVec 64} {m : Mem 64},
      lkAddIndRecUiLoop (lkIndPreK k Γext Ψ ro) rt self uVec e1 onItem1 d1 n ui m →
      (∀ e m', e ≠ 0#32 → e1 e m' → e2 e m') →
      (∀ uiObj xs xsh xsn uInf uTy k1 k2 m',
        (∀ m2, k1 m2 → k2 m2) → onItem1 uiObj xs xsh xsn uInf uTy k1 m' →
        onItem2 uiObj xs xsh xsn uInf uTy k2 m') →
      (∀ m', d1 m' → d2 m') →
      lkAddIndRecUiLoop (lkIndPreK k Γext Ψ ro) rt self uVec e2 onItem2 d2 n ui m
  | 0, _, _, h, _, _, _ => False.elim h
  | n + 1, ui, m, h, he, hItem, hd => by
    dsimp only [lkAddIndRecUiLoop] at h ⊢
    refine wp6_mRd64_lift h fun uSz _ h0 => ?_
    by_cases hlt : ui.ult uSz = false
    · rw [ite_eq_left hlt] at h0 ⊢; exact hd m h0
    · rw [ite_eq_right hlt] at h0 ⊢
      refine wp6_mRd64_lift h0 fun _ _ h1 => wp6_mRd64_lift h1 fun uiObj _ h2 =>
        wp6_cInfer_err hltI hniI hΨm h2 he fun uInf _ h3 =>
        wp6_cWhnf_err hltW hniW hΨm h3 (fun e _ hne h4 => wp6_cDec_mono h4 (he e · hne))
          fun uTy0 _ h4 => wp6_mLctxEnter_mono h4 fun xsh xsn _ h5 =>
        wp6_cAdopt_err h5
          (fun e _ hne h6 => wp6_mLctxExit_mono h6 fun _ h7 => wp6_cDecs_mono h7 (he e · hne))
          fun xs m1 ⟨nx, hXs⟩ =>
        ⟨nx, wp6_recXsLoop_err hltW hniW hΨm hXs
          (fun e _ _ hne h6 => wp6_cVecDel_mono h6 fun _ h7 =>
            wp6_mLctxExit_mono h7 fun _ h8 => wp6_cDecs_mono h8 (he e · hne))
          (fun uTy m2 h6 => hItem uiObj xs xsh xsn uInf uTy _ _ m2
            (fun m3 h7 => wp6_recUiLoop_err hltW hltI hniW hniI hΨm h7 he hItem hd) h6)⟩

/-- `InductiveWp6.lkAddIndRecCtorEnter` error-code nonzero monotonicity (`27 < k`). -/
theorem wp6_recCtorEnter_err {k : Nat} (hlt : 27 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 28).any
      fun g => g.name == "lean__add_inductive_fn__is_rec_argument") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} (hΨm : CodeSpecMono (Ψ ro))
    {rt self cs : BitVec 64} {e1 e2 : BitVec 32 → Mem 64 → Prop}
    {k1 k2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (h : lkAddIndRecCtorEnter (lkIndPreK k Γext Ψ ro) rt self cs e1 k1 m)
    (he : ∀ e m', e ≠ 0#32 → e1 e m' → e2 e m')
    (hk : ∀ cnm sh sn bu uVec vVec tEnd m',
      k1 cnm sh sn bu uVec vVec tEnd m' → k2 cnm sh sn bu uVec vVec tEnd m') :
    lkAddIndRecCtorEnter (lkIndPreK k Γext Ψ ro) rt self cs e2 k2 m := by
  dsimp only [lkAddIndRecCtorEnter] at h ⊢
  refine wp6_cCall1_mono (b := i64) h fun _ _ h1 => wp6_cCall1_mono (b := i64) h1 fun cnm _ h2 =>
    wp6_mLctxEnter_mono h2 fun sh sn _ h3 =>
    wp6_cAdopt_err h3
      (fun e _ hne h4 => wp6_mLctxExit_mono h4 fun _ h5 => wp6_cDec_mono h5 (he e · hne))
      fun bu _ h4 =>
    wp6_cAdopt_err h4 (fun e _ hne h5 => wp6_cVecDel_mono h5 fun _ h6 =>
      wp6_mLctxExit_mono h6 fun _ h7 => wp6_cDec_mono h7 (he e · hne)) fun uVec _ h5 =>
    wp6_cAdopt_err h5 (fun e _ hne h6 => wp6_cVecDel_mono h6 fun _ h7 =>
      wp6_cVecDel_mono h7 fun _ h8 => wp6_mLctxExit_mono h8 fun _ h9 =>
        wp6_cDec_mono h9 (he e · hne)) fun vVec _ h6 =>
    wp6_cCall1_mono (b := i64) h6 fun _ _ h7 => wp6_cCall0_mono h7 fun m1 ⟨np, hPi⟩ =>
    ⟨np, wp6_recPiLoop_err hlt hni hΨm hPi
      (fun e _ _ hne h8 => wp6_cDec_mono h8 fun _ h9 => wp6_cVecDel_mono h9 fun _ h10 =>
        wp6_cVecDel_mono h10 fun _ h11 => wp6_cVecDel_mono h11 fun _ h12 =>
        wp6_mLctxExit_mono h12 fun _ h13 => wp6_cDec_mono h13 (he e · hne))
      (fun tEnd m2 h8 => hk cnm sh sn bu uVec vVec tEnd m2 h8)⟩

/-! ## 2. `mk_rec_rules` Unconditional Error Soundness -/

/-- Unconditional error-code soundness for `lkAddIndMkRecRulesSpec (lkIndPreK 37 Γext Ψ ro)`. -/
theorem lkAddIndMkRecRulesSpec_err_ne_zero {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (hΨm : CodeSpecMono (Ψ ro)) {xs : Tup Val ty6} {m : Mem 64} {Q : Post tyExpE}
    (h : lkAddIndMkRecRulesSpec (lkIndPreK 37 Γext Ψ ro) xs m Q (fun _ _ _ _ => False)) :
    lkAddIndMkRecRulesSpec (lkIndPreK 37 Γext Ψ ro) xs m
      (fun (ok, v, err, ()) m' => Q (ok, v, err, ()) m' ∧ (ok = false → err ≠ 0#32))
      (fun _ _ _ _ => False) := by
  rcases xs with ⟨rt, self, dIdx, csVec, minors, midxP, ⟨⟩⟩
  let Γ := lkIndPreK 37 Γext Ψ ro
  let Q' : Post tyExpE := fun (ok, v, err, ()) m' =>
    Q (ok, v, err, ()) m' ∧ (ok = false → err ≠ 0#32)
  have hAfterXs : ∀ (recLvls vVec uiObj xs xsh xsn uInf uTy : BitVec 64)
      (e1 e2 : BitVec 32 → Mem 64 → Prop) (k1 k2 : Mem 64 → Prop) (m0 : Mem 64),
      (∀ e m', e ≠ 0#32 → e1 e m' → e2 e m') → (∀ m', k1 m' → k2 m') →
      lkAddIndMkRecRulesAfterXs Γ rt self csVec minors recLvls vVec uiObj xs xsh xsn uInf uTy
        e1 k1 m0 →
      lkAddIndMkRecRulesAfterXs Γ rt self csVec minors recLvls vVec uiObj xs xsh xsn uInf uTy
        e2 k2 m0 := by
    intro recLvls vVec uiObj xs xsh xsn uInf uTy e1 e2 k1 k2 m0 he hk h0
    have hEXs : ∀ e m', e ≠ 0#32 →
        (Env.InductiveWp6.cVecDel Γ rt xs <|
          Env.InductiveWp6.mLctxExit Γ rt (self + 48#64) xsh xsn <|
          Env.InductiveWp6.cDecs Γ rt [1#64, uTy, uInf] (e1 e)) m' →
        (Env.InductiveWp6.cVecDel Γ rt xs <|
          Env.InductiveWp6.mLctxExit Γ rt (self + 48#64) xsh xsn <|
          Env.InductiveWp6.cDecs Γ rt [1#64, uTy, uInf] (e2 e)) m' := fun e _ hne h1 =>
      wp6_cVecDel_mono h1 fun _ h2 => wp6_mLctxExit_mono h2 fun _ h3 =>
        wp6_cDecs_mono h3 (he e · hne)
    dsimp only [lkAddIndMkRecRulesAfterXs] at h0 ⊢
    refine wp6_cAdopt_err h0 hEXs fun uIdxs _ h1 => ?_
    have hEU : ∀ e m', e ≠ 0#32 →
        Env.InductiveWp6.cVecDel Γ rt uIdxs (Env.InductiveWp6.cVecDel Γ rt xs <|
          Env.InductiveWp6.mLctxExit Γ rt (self + 48#64) xsh xsn <|
          Env.InductiveWp6.cDecs Γ rt [1#64, uTy, uInf] (e1 e)) m' →
        Env.InductiveWp6.cVecDel Γ rt uIdxs (Env.InductiveWp6.cVecDel Γ rt xs <|
          Env.InductiveWp6.mLctxExit Γ rt (self + 48#64) xsh xsn <|
          Env.InductiveWp6.cDecs Γ rt [1#64, uTy, uInf] (e2 e)) m' := fun e _ hne hA =>
      wp6_cVecDel_mono hA (hEXs e · hne)
    refine wp6_cGetIdxs_err (k := 37) (by omega) hni_getIdxs_37_r7 h1
      (fun ue _ hne => hEU (if ue = 13#32 then 14#32 else ue) _
        (by by_cases h13 : ue = 13#32; · rw [ite_eq_left h13]; decide
            · rw [ite_eq_right h13]; exact hne))
      fun _ _ h2 =>
      wp6_mArrAt_lift h2 fun _ h3 => wp6_cCall1_mono (b := i64) h3 fun _ _ h4 =>
      wp6_cAdopt_err h4 hEU fun _ _ h5 => wp6_cCall0_mono h5 fun _ h6 =>
      wp6_cAdopt_err h6 (fun e _ hne h7 => wp6_cDec_mono h7 (hEU e · hne)) fun _ _ h7 =>
      wp6_mVecSzDOff_lift h7 fun _ _ h8 =>
      wp6_cAdopt_err h8 (fun e _ hne h9 => wp6_cDecs_mono h9 (hEU e · hne)) fun _ _ h9 =>
      wp6_mVecSzD_lift h9 fun _ _ h10 =>
      wp6_cAdopt_err h10 (fun e _ hne h11 => wp6_cDecs_mono h11 (hEU e · hne)) fun _ _ h11 =>
      wp6_mVecSzD_lift h11 fun _ _ h12 =>
      wp6_cAdopt_err h12 (fun e _ hne h13 => wp6_cDecs_mono h13 (hEU e · hne)) fun _ _ h13 =>
      wp6_mVecSzD_lift h13 fun _ _ h14 =>
      wp6_cAdopt_err h14 (fun e _ hne h15 => wp6_cDecs_mono h15 (hEU e · hne)) fun _ _ h15 =>
      wp6_mVecSzD_lift h15 fun _ _ h16 =>
      wp6_cAdopt_err h16 (fun e _ hne h17 => wp6_cDecs_mono h17 (hEU e · hne)) fun _ _ h17 =>
      wp6_cAdopt_err h17 (fun e _ hne h18 => wp6_cDecs_mono h18 (hEU e · hne)) fun _ _ h18 =>
      wp6_mVecSzD_lift h18 fun _ _ h19 =>
      wp6_cMkBind_err h19 (fun e _ hne h20 => wp6_cDecs_mono h20 (hEU e · hne)) fun _ _ h20 =>
      wp6_cDecs_mono h20 fun _ h21 => wp6_cVecDel_mono h21 fun _ h22 =>
      wp6_cVecDel_mono h22 fun _ h23 => wp6_mLctxExit_mono h23 fun _ h24 =>
      wp6_cPushV_err h24 (fun e _ hne h25 => wp6_cDecs_mono h25 (he e · hne)) fun _ h25 =>
      wp6_cDecs_mono h25 hk
  have hAfterUi : ∀ (rules cnm sh sn bu uVec vVec tEnd nfields cs : BitVec 64)
      (e1 e2 : BitVec 32 → Mem 64 → Prop) (k1 k2 : BitVec 64 → Mem 64 → Prop) (m0 : Mem 64),
      (∀ e m', e ≠ 0#32 → e1 e m' → e2 e m') → (∀ nxt m', k1 nxt m' → k2 nxt m') →
      lkAddIndMkRecRulesAfterUi Γ rt self csVec minors midxP rules cnm sh sn bu uVec vVec
        tEnd nfields cs e1 k1 m0 →
      lkAddIndMkRecRulesAfterUi Γ rt self csVec minors midxP rules cnm sh sn bu uVec vVec
        tEnd nfields cs e2 k2 m0 := by
    intro rules cnm sh sn bu uVec vVec tEnd nfields cs e1 e2 k1 k2 m0 he hk h0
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
    dsimp only [lkAddIndMkRecRulesAfterUi] at h0 ⊢
    exact wp6_mRd64_lift h0 fun _ _ h1 => wp6_mRd64_lift h1 fun _ _ h2 =>
      wp6_mRd64_lift h2 fun _ _ h3 => wp6_mVecSzD_lift h3 fun _ _ h4 =>
      wp6_cAdopt_err h4 hET fun _ _ h5 => wp6_mVecSzD_lift h5 fun _ _ h6 =>
      wp6_cAdopt_err h6 (fun e _ hne h7 => wp6_cDec_mono h7 (hET e · hne)) fun _ _ h7 =>
      wp6_mVecSzD_lift h7 fun _ _ h8 =>
      wp6_cMkBind_err h8 (fun e _ hne h9 => wp6_cDecs_mono h9 (hET e · hne)) fun _ _ h9 =>
      wp6_mVecSzD_lift h9 fun _ _ h10 =>
      wp6_cMkBind_err h10 (fun e _ hne h11 => wp6_cDecs_mono h11 (hET e · hne)) fun _ _ h11 =>
      wp6_mVecSzD_lift h11 fun _ _ h12 =>
      wp6_cMkBind_err h12 (fun e _ hne h13 => wp6_cDecs_mono h13 (hET e · hne)) fun _ _ h13 =>
      wp6_mVecSzDOff_lift h13 fun _ _ h14 =>
      wp6_cMkBind_err h14 (fun e _ hne h15 => wp6_cDecs_mono h15 (hET e · hne)) fun _ _ h15 =>
      wp6_cDecs_mono h15 fun _ h16 => wp6_cVecDel_mono h16 fun _ h17 =>
      wp6_cVecDel_mono h17 fun _ h18 => wp6_cVecDel_mono h18 fun _ h19 =>
      wp6_mLctxExit_mono h19 fun _ h20 => wp6_cCall0_mono h20 fun _ h21 =>
      wp6_cCall1_mono (b := i64) h21 fun _ _ h22 =>
      wp6_cAdopt_err h22 (fun e _ hne h23 => wp6_cDec_mono h23 (he e · hne)) fun _ _ h23 =>
      wp6_cPushV_err h23 (fun e _ hne h24 => wp6_cDecs_mono h24 (he e · hne)) fun _ h24 =>
      wp6_mRd64_lift h24 fun _ _ h25 => wp6_mWr64_lift h25 fun _ h26 =>
      wp6_cCall1_mono (b := i64) h26 fun nxt _ h27 => wp6_cDecs_mono h27 (hk nxt)
  have hLoop : ∀ (recLvls rules : BitVec 64) (n : Nat) (cs : BitVec 64) (m0 : Mem 64),
      lkAddIndMkRecRulesLoop Γ rt self csVec minors midxP recLvls rules Q n cs m0 →
      lkAddIndMkRecRulesLoop Γ rt self csVec minors midxP recLvls rules Q' n cs m0 := by
    intro recLvls rules n; induction n with
    | zero => intro _ _ h0; exact False.elim h0
    | succ k ih =>
      intro cs m0 h0
      dsimp only [lkAddIndMkRecRulesLoop] at h0 ⊢
      have hEx : ∀ e m', e ≠ 0#32 →
          (Env.InductiveWp6.cVecDel Γ rt rules <| Env.InductiveWp6.cDec Γ rt recLvls fun m2 =>
            Q (false, 0#64, e, ()) m2) m' →
          (Env.InductiveWp6.cVecDel Γ rt rules <| Env.InductiveWp6.cDec Γ rt recLvls fun m2 =>
            Q' (false, 0#64, e, ()) m2) m' := fun e _ hne hA =>
        wp6_cVecDel_mono hA fun _ hB => wp6_cDec_mono hB fun _ hq => ⟨hq, fun _ => hne⟩
      by_cases hnil : cs = 0#64 ∨ (cs &&& 1#64) ≠ 0#64
      · rw [ite_eq_left hnil] at h0 ⊢
        exact wp6_mRd64_lift h0 fun _ _ h1 => wp6_mRd64_lift h1 fun _ _ h2 =>
          wp6_cAdopt_err h2 hEx fun _ _ h3 => wp6_cVecDel_mono h3 fun _ h4 =>
            wp6_cDec_mono h4 fun _ hq => ⟨hq, fun hf => by cases hf⟩
      · rw [ite_eq_right hnil] at h0 ⊢
        refine wp6_recCtorEnter_err (k := 37) (by omega) hni_isRecArg_37_r7 hΨm h0 hEx
          fun cnm sh sn bu uVec vVec tEnd _ h1 => ?_
        have hET : ∀ e m', e ≠ 0#32 →
            (Env.InductiveWp6.cDec Γ rt tEnd <| Env.InductiveWp6.cVecDel Γ rt vVec <|
              Env.InductiveWp6.cVecDel Γ rt uVec <| Env.InductiveWp6.cVecDel Γ rt bu <|
              Env.InductiveWp6.mLctxExit Γ rt (self + 48#64) sh sn <|
              Env.InductiveWp6.cDec Γ rt 1#64 <| Env.InductiveWp6.cVecDel Γ rt rules <|
              Env.InductiveWp6.cDec Γ rt recLvls fun m2 => Q (false, 0#64, e, ()) m2) m' →
            (Env.InductiveWp6.cDec Γ rt tEnd <| Env.InductiveWp6.cVecDel Γ rt vVec <|
              Env.InductiveWp6.cVecDel Γ rt uVec <| Env.InductiveWp6.cVecDel Γ rt bu <|
              Env.InductiveWp6.mLctxExit Γ rt (self + 48#64) sh sn <|
              Env.InductiveWp6.cDec Γ rt 1#64 <| Env.InductiveWp6.cVecDel Γ rt rules <|
              Env.InductiveWp6.cDec Γ rt recLvls fun m2 => Q' (false, 0#64, e, ()) m2) m' :=
          fun e _ hne hA =>
            wp6_cDec_mono hA fun _ hB => wp6_cVecDel_mono hB fun _ hC =>
              wp6_cVecDel_mono hC fun _ hD => wp6_cVecDel_mono hD fun _ hE =>
              wp6_mLctxExit_mono hE fun _ hF => wp6_cDec_mono hF (hEx e · hne)
        refine wp6_mRd64_lift h1 fun nfields _ ⟨nu, hUi⟩ =>
          ⟨nu, wp6_recUiLoop_err (k := 37) (by omega) (by omega) hni_whnf_37_r7 hni_infer_37_r7
            hΨm hUi hET
            (fun uiObj xs xsh xsn uInf uTy k1 k2 m2 hk hA =>
              hAfterXs recLvls vVec uiObj xs xsh xsn uInf uTy _ _ k1 k2 m2 hET hk hA)
            (fun m2 hA => hAfterUi rules cnm sh sn bu uVec vVec tEnd nfields cs _ _ _ _ m2 hEx
              (fun nxt m3 hB => ih nxt m3 hB) hA)⟩
  dsimp only [lkAddIndMkRecRulesSpec] at h ⊢
  refine wp6_mRd32_lift h fun mle _ h0 => ?_
  by_cases hmle : mle = 0#32
  · rw [ite_eq_left hmle] at h0 ⊢
    exact wp6_cCall1_mono (b := i64) h0 fun _ _ hq => ⟨hq, fun hf => by cases hf⟩
  · rw [ite_eq_right hmle] at h0 ⊢
    exact wp6_cAdopt_err h0 (fun e _ hne hq => ⟨hq, fun _ => hne⟩) fun recLvls _ h1 =>
      wp6_cAdopt_err h1 (fun e _ hne h2 => wp6_cDec_mono h2 fun _ hq => ⟨hq, fun _ => hne⟩)
        fun rules _ h2 => wp6_mArrAt_lift h2 fun _ h3 =>
        wp6_cCall1_mono (b := i64) h3 fun cs0 m1 ⟨n, hn⟩ => ⟨n, hLoop recLvls rules n cs0 m1 hn⟩

/-- `InductiveWp6.cTryE` error-code nonzero monotonicity for
`"lean__add_inductive_fn__mk_rec_rules"` in `lkIndPreK 38`. -/
theorem wp6_cMkRecRules_err {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (hΨm : CodeSpecMono (Ψ ro)) {rt self dIdx cs minors midx : BitVec 64}
    {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.cTryE (lkIndPreK 38 Γext Ψ ro) "lean__add_inductive_fn__mk_rec_rules"
      ty6 (rt, self, dIdx, cs, minors, midx, ()) e1 k1 m)
    (he : ∀ e m', e ≠ 0#32 → e1 e m' → e2 e m') (hk : ∀ v m', k1 v m' → k2 v m') :
    Env.InductiveWp6.cTryE (lkIndPreK 38 Γext Ψ ro) "lean__add_inductive_fn__mk_rec_rules"
      ty6 (rt, self, dIdx, cs, minors, midx, ()) e2 k2 m := by
  rcases h with ⟨Q0, hc, hQ0⟩
  obtain ⟨Q1, hs, hQ1⟩ := lkIndPre38_unwrap_mk_rec_rules hc
  have hs' := lkAddIndMkRecRulesSpec_err_ne_zero hΨm hs
  refine ⟨_, lkIndPre38_enter_mk_rec_rules hs', fun ⟨ok, v, err, ⟨⟩⟩ m' ⟨hq1, herr⟩ => ?_⟩
  have h0 := hQ0 _ _ (hQ1 _ _ hq1)
  cases ok
  · simp only [↓reduceIte] at h0 ⊢; exact he err m' (herr rfl) h0
  · simp only [Bool.true_eq_false, ↓reduceIte] at h0 ⊢; exact hk v m' h0

/-! ## 3. Direct `lkIndPreK` `cCall` / `cTry*` Error-Soundness Wrappers -/

/-- `InductiveWp5.cCall` error-code soundness for `"lean__add_inductive_fn__add_const_tracked"`
at `lkIndPreK k` (`k ∈ {30, 33, 38}`). -/
theorem wp5_cAddConstTracked_err {k : Nat} (hk : k = 30 ∨ k = 33 ∨ k = 38)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st ci nm : BitVec 64} {m : Mem 64} {Q : Post tyExpV}
    (h : Env.InductiveWp5.cCall (lkIndPreK k Γext Ψ ro)
      "lean__add_inductive_fn__add_const_tracked" ty4 tyExpV (rt, st, ci, nm, ()) Q m) :
    Env.InductiveWp5.cCall (lkIndPreK k Γext Ψ ro)
      "lean__add_inductive_fn__add_const_tracked" ty4 tyExpV (rt, st, ci, nm, ())
      (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32)) m := by
  rcases h with ⟨Q0, hc, hQ0⟩
  obtain ⟨Q1, hs, hQ1⟩ := lkIndPreK_unwrap_add_const_tracked hk hc
  have hs' := lkAddIndAddConstTrackedSpec_err_ne_zero cSpec_mono_r7 hs
  exact ⟨_, lkIndPreK_enter_add_const_tracked hk hs',
    fun ⟨_, _, ⟨⟩⟩ m' ⟨hq1, herr⟩ => ⟨hQ0 _ _ (hQ1 _ _ hq1), herr⟩⟩

/-- `InductiveWp5.cCall` error-code soundness for `"lean__add_inductive_fn__is_rec"` at
`lkIndPreK 30`. -/
theorem wp5_cIsRec_err {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st : BitVec 64} {m : Mem 64} {Q : Post tyExpB}
    (h : Env.InductiveWp5.cCall (lkIndPreK 30 Γext Ψ ro) "lean__add_inductive_fn__is_rec"
      ty2 tyExpB (rt, st, ()) Q m) :
    Env.InductiveWp5.cCall (lkIndPreK 30 Γext Ψ ro) "lean__add_inductive_fn__is_rec"
      ty2 tyExpB (rt, st, ())
      (fun (ok, b, err, ()) m' => Q (ok, b, err, ()) m' ∧ (ok = false → err ≠ 0#32)) m := by
  rcases h with ⟨Q0, hc, hQ0⟩
  obtain ⟨Q1, hs, hQ1⟩ := lkIndPre30_unwrap_is_rec hc
  have hs' := lkAddIndIsRecSpec_err_ne_zero cSpec_mono_r7 hs
  exact ⟨_, lkIndPre30_enter_is_rec hs',
    fun ⟨_, _, _, ⟨⟩⟩ m' ⟨hq1, herr⟩ => ⟨hQ0 _ _ (hQ1 _ _ hq1), herr⟩⟩

/-- `InductiveWp5.cCall` error-code soundness for `"lean__add_inductive_fn__tc_check"`
(`18 < k`). -/
theorem wp5_cTcCheck_err {k : Nat} (hlt : 18 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 19).any
      fun g => g.name == "lean__add_inductive_fn__tc_check") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} (hΨm : CodeSpecMono (Ψ ro))
    {rt st t lps : BitVec 64} {m : Mem 64} {Q : Post tyExpE}
    (h : Env.InductiveWp5.cCall (lkIndPreK k Γext Ψ ro) "lean__add_inductive_fn__tc_check"
      ty4 tyExpE (rt, st, t, lps, ()) Q m) :
    Env.InductiveWp5.cCall (lkIndPreK k Γext Ψ ro) "lean__add_inductive_fn__tc_check"
      ty4 tyExpE (rt, st, t, lps, ())
      (fun (ok, v, err, ()) m' => Q (ok, v, err, ()) m' ∧ (ok = false → err ≠ 0#32)) m := by
  rcases h with ⟨Q0, hc, hQ0⟩
  obtain ⟨Q1, hs, hQ1⟩ := lkIndPreK_unwrap_tc_check hlt hni hc
  have hs' := lkIndTcCheckSpec_err_ne_zero hΨm hs
  exact ⟨_, lkIndPreK_enter_tc_check hlt hni hs',
    fun ⟨_, _, _, ⟨⟩⟩ m' ⟨hq1, herr⟩ => ⟨hQ0 _ _ (hQ1 _ _ hq1), herr⟩⟩

/-- `InductiveWp5.cCall` error-code soundness for `"lean__add_inductive_fn__ensure_sort"`
(`19 < k`). -/
theorem wp5_cEnsureSort_err {k : Nat} (hlt : 19 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 20).any
      fun g => g.name == "lean__add_inductive_fn__ensure_sort") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} (hΨm : CodeSpecMono (Ψ ro))
    {rt st t : BitVec 64} {m : Mem 64} {Q : Post tyExpE}
    (h : Env.InductiveWp5.cCall (lkIndPreK k Γext Ψ ro) "lean__add_inductive_fn__ensure_sort"
      ty3 tyExpE (rt, st, t, ()) Q m) :
    Env.InductiveWp5.cCall (lkIndPreK k Γext Ψ ro) "lean__add_inductive_fn__ensure_sort"
      ty3 tyExpE (rt, st, t, ())
      (fun (ok, v, err, ()) m' => Q (ok, v, err, ()) m' ∧ (ok = false → err ≠ 0#32)) m := by
  rcases h with ⟨Q0, hc, hQ0⟩
  obtain ⟨Q1, hs, hQ1⟩ := lkIndPreK_unwrap_ensure_sort hlt hni hc
  have hs' := lkIndTcExpr5Spec_err_ne_zero hΨm (by decide) hs
  exact ⟨_, lkIndPreK_enter_ensure_sort hlt hni hs',
    fun ⟨_, _, _, ⟨⟩⟩ m' ⟨hq1, herr⟩ => ⟨hQ0 _ _ (hQ1 _ _ hq1), herr⟩⟩

/-- `InductiveWp5.cCall` error-code soundness for `"lean__add_inductive_fn__is_def_eq"`
(`21 < k`). -/
theorem wp5_cIsDefEq_err {k : Nat} (hlt : 21 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 22).any
      fun g => g.name == "lean__add_inductive_fn__is_def_eq") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} (hΨm : CodeSpecMono (Ψ ro))
    {rt st a b : BitVec 64} {m : Mem 64} {Q : Post tyExpB}
    (h : Env.InductiveWp5.cCall (lkIndPreK k Γext Ψ ro) "lean__add_inductive_fn__is_def_eq"
      ty4 tyExpB (rt, st, a, b, ()) Q m) :
    Env.InductiveWp5.cCall (lkIndPreK k Γext Ψ ro) "lean__add_inductive_fn__is_def_eq"
      ty4 tyExpB (rt, st, a, b, ())
      (fun (ok, d, err, ()) m' => Q (ok, d, err, ()) m' ∧ (ok = false → err ≠ 0#32)) m := by
  rcases h with ⟨Q0, hc, hQ0⟩
  obtain ⟨Q1, hs, hQ1⟩ := lkIndPreK_unwrap_is_def_eq hlt hni hc
  have hs' := lkIndTcIsDefEqSpec_err_ne_zero hΨm hs
  exact ⟨_, lkIndPreK_enter_is_def_eq hlt hni hs',
    fun ⟨_, _, _, ⟨⟩⟩ m' ⟨hq1, herr⟩ => ⟨hQ0 _ _ (hQ1 _ _ hq1), herr⟩⟩

/-- `InductiveWp6.cTryV` error-code nonzero monotonicity for
`"lean__add_inductive_fn__declare_inductive_types_as_axioms"` in `lkIndPreK 32`. -/
theorem wp6_cDeclAxioms_err {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt self axNames : BitVec 64} {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : Mem 64 → Prop}
    {m : Mem 64}
    (h : Env.InductiveWp6.cTryV (lkIndPreK 32 Γext Ψ ro)
      "lean__add_inductive_fn__declare_inductive_types_as_axioms" ty3 (rt, self, axNames, ())
      e1 k1 m)
    (he : ∀ e m', e ≠ 0#32 → e1 e m' → e2 e m') (hk : ∀ m', k1 m' → k2 m') :
    Env.InductiveWp6.cTryV (lkIndPreK 32 Γext Ψ ro)
      "lean__add_inductive_fn__declare_inductive_types_as_axioms" ty3 (rt, self, axNames, ())
      e2 k2 m := by
  rcases h with ⟨Q0, hc, hQ0⟩
  obtain ⟨Q1, hs, hQ1⟩ := lkIndPre32_unwrap_decl_axioms hc
  have hs' := lkAddIndDeclareAxiomsSpec_err_ne_zero hs
  refine ⟨_, lkIndPre32_enter_decl_axioms hs', fun ⟨ok, err, ⟨⟩⟩ m' ⟨hq1, herr⟩ => ?_⟩
  have h0 := hQ0 _ _ (hQ1 _ _ hq1)
  cases ok
  · simp only [↓reduceIte] at h0 ⊢; exact he err m' (herr rfl) h0
  · simp only [Bool.true_eq_false, ↓reduceIte] at h0 ⊢; exact hk m' h0

/-- `InductiveWp6.cTryV` error-code nonzero monotonicity for
`"lean__add_inductive_fn__collect_Cs"` in `lkIndPreK k` (`k ≤ 39`). -/
theorem wp6_cCollectCs_err {k : Nat}
    (hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any
      fun g => g.name == "lean__add_inductive_fn__collect_Cs") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt self cs : BitVec 64} {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : Mem 64 → Prop}
    {m : Mem 64}
    (h : Env.InductiveWp6.cTryV (lkIndPreK k Γext Ψ ro) "lean__add_inductive_fn__collect_Cs" ty3
      (rt, self, cs, ()) e1 k1 m)
    (he : ∀ e m', e ≠ 0#32 → e1 e m' → e2 e m') (hk : ∀ m', k1 m' → k2 m') :
    Env.InductiveWp6.cTryV (lkIndPreK k Γext Ψ ro) "lean__add_inductive_fn__collect_Cs" ty3
      (rt, self, cs, ()) e2 k2 m := by
  rcases h with ⟨Q0, hc, hQ0⟩
  obtain ⟨Q1, hs, hQ1⟩ := lkIndPreK_unwrap_collect_Cs hniK hc
  have hs' := lkAddIndCollectCsSpec_err_ne_zero hs
  refine ⟨_, lkIndPreK_enter_collect_Cs hniK hs', fun ⟨ok, err, ⟨⟩⟩ m' ⟨hq1, herr⟩ => ?_⟩
  have h0 := hQ0 _ _ (hQ1 _ _ hq1)
  cases ok
  · simp only [↓reduceIte] at h0 ⊢; exact he err m' (herr rfl) h0
  · simp only [Bool.true_eq_false, ↓reduceIte] at h0 ⊢; exact hk m' h0

/-- `InductiveWp6.cTryV` error-code nonzero monotonicity for
`"lean__add_inductive_fn__collect_minor_premises"` in `lkIndPreK k` (`k ≤ 39`). -/
theorem wp6_cCollectMinors_err {k : Nat}
    (hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any
      fun g => g.name == "lean__add_inductive_fn__collect_minor_premises") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt self minors : BitVec 64} {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : Mem 64 → Prop}
    {m : Mem 64}
    (h : Env.InductiveWp6.cTryV (lkIndPreK k Γext Ψ ro)
      "lean__add_inductive_fn__collect_minor_premises" ty3 (rt, self, minors, ()) e1 k1 m)
    (he : ∀ e m', e ≠ 0#32 → e1 e m' → e2 e m') (hk : ∀ m', k1 m' → k2 m') :
    Env.InductiveWp6.cTryV (lkIndPreK k Γext Ψ ro)
      "lean__add_inductive_fn__collect_minor_premises" ty3 (rt, self, minors, ()) e2 k2 m := by
  rcases h with ⟨Q0, hc, hQ0⟩
  obtain ⟨Q1, hs, hQ1⟩ := lkIndPreK_unwrap_collect_minors hniK hc
  have hs' := lkAddIndCollectMinorsSpec_err_ne_zero hs
  refine ⟨_, lkIndPreK_enter_collect_minors hniK hs', fun ⟨ok, err, ⟨⟩⟩ m' ⟨hq1, herr⟩ => ?_⟩
  have h0 := hQ0 _ _ (hQ1 _ _ hq1)
  cases ok
  · simp only [↓reduceIte] at h0 ⊢; exact he err m' (herr rfl) h0
  · simp only [Bool.true_eq_false, ↓reduceIte] at h0 ⊢; exact hk m' h0

/-- `InductiveWp6.cTryV` error-code nonzero monotonicity for
`"lean__add_inductive_fn__add_const_tracked"` in `lkIndPreK k` (`k ∈ {30, 33, 38}`). -/
theorem wp6_cAddConstTracked_err {k : Nat} (hk : k = 30 ∨ k = 33 ∨ k = 38)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt self ci nm : BitVec 64} {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : Mem 64 → Prop}
    {m : Mem 64}
    (h : Env.InductiveWp6.cTryV (lkIndPreK k Γext Ψ ro)
      "lean__add_inductive_fn__add_const_tracked" ty4 (rt, self, ci, nm, ()) e1 k1 m)
    (he : ∀ e m', e ≠ 0#32 → e1 e m' → e2 e m') (hk' : ∀ m', k1 m' → k2 m') :
    Env.InductiveWp6.cTryV (lkIndPreK k Γext Ψ ro)
      "lean__add_inductive_fn__add_const_tracked" ty4 (rt, self, ci, nm, ()) e2 k2 m := by
  rcases h with ⟨Q0, hc, hQ0⟩
  obtain ⟨Q1, hs, hQ1⟩ := lkIndPreK_unwrap_add_const_tracked hk hc
  have hs' := lkAddIndAddConstTrackedSpec_err_ne_zero cSpec_mono_r7 hs
  refine ⟨_, lkIndPreK_enter_add_const_tracked hk hs',
    fun ⟨ok, err, ⟨⟩⟩ m' ⟨hq1, herr⟩ => ?_⟩
  have h0 := hQ0 _ _ (hQ1 _ _ hq1)
  cases ok
  · simp only [↓reduceIte] at h0 ⊢; exact he err m' (herr rfl) h0
  · simp only [Bool.true_eq_false, ↓reduceIte] at h0 ⊢; exact hk' m' h0

end

/-! ## 4. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 lkAddIndIsRecArgSpec_err_ne_zero
#assert_std3 wp6_cIsRecArg_err
#assert_std3 wp6_recPiLoop_err
#assert_std3 wp6_recXsLoop_err
#assert_std3 wp6_recUiLoop_err
#assert_std3 wp6_recCtorEnter_err
#assert_std3 lkAddIndMkRecRulesSpec_err_ne_zero
#assert_std3 wp6_cMkRecRules_err
#assert_std3 wp5_cAddConstTracked_err
#assert_std3 wp5_cIsRec_err
#assert_std3 wp5_cTcCheck_err
#assert_std3 wp5_cEnsureSort_err
#assert_std3 wp5_cIsDefEq_err
#assert_std3 wp6_cDeclAxioms_err
#assert_std3 wp6_cCollectCs_err
#assert_std3 wp6_cCollectMinors_err
#assert_std3 wp6_cAddConstTracked_err
