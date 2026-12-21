/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Base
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
# Wave-E6 Inductive Loop Stages Callees: CPS Combinators, `lkIndPreK` Unwrap/Enter, & Errors
(`SingleFile/UnivIndStagesLoops7Callees`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
inner-callee shard for the compiled C0 mutating loop stages (`2`, `3`, `7`–`12`) over `lkIndPreK`:

1. **Complete `InductiveWp5` & `InductiveWp6` CPS Combinator Lemmas**:
   - `lkIndMapStructRc_ne_zero`, `wp5_mRd32_lift`, `wp5_mRd32_pin`, `wp5_cCall0_mono`,
     `wp5_cInc_mono`, `wp5_cDecN_mono`, `wp5_cDelVec_mono`, `wp5_cGet_mono`, `wp5_cTag_mono`,
     `wp5_cChkErr3_mono`, `wp5_mScopedLctxEnter_mono`, `wp5_mScopedLctxExit_mono`.
   - `wp6_cTryB_mono`, `wp6_cTryOU_mono`, `wp6_cWrapRc_mono`, `wp6_cWrapRc_err`,
     `wp6_cPushV_mono`, `wp6_cPushV_err`, `wp6_cAdopt_err`, `wp6_cStructChk_mono`,
     `wp6_cStructChk_err`, `wp6_cMkBind_mono`, `wp6_cMkBind_err`, `wp6_mLctxEnter_mono`,
     `wp6_mLctxExit_mono`, `wp6_mVecSzD_lift`, `wp6_mVecSzDOff_lift`, `wp6_mArrAt_lift`,
     `wp6_mRecAt_lift`, `wp6_mRecWr_lift`.
2. **Exact Parameterized `lkIndPreK` Unwrap & Enter Lemmas (`k ≤ 39`)**:
   - All `6` TC callbacks (`whnf`, `infer_type`, `tc_check`, `ensure_sort`, `ensure_type`,
     `is_def_eq`), `is_valid_ind_app_i`, `get_I_indices`, `is_rec_argument`, `collect_Cs`, and
     `collect_minor_premises`.
3. **Unconditional `ok = false → err ≠ 0#32` Error Soundness on Core Inner Callees**:
   - `lkIndTcExpr5Spec_err_ne_zero`, `lkIndTcCheckSpec_err_ne_zero`,
     `lkIndTcIsDefEqSpec_err_ne_zero`, `lkAddIndAddConstTrackedSpec_err_ne_zero`,
     `lkAddIndIsRecSpec_err_ne_zero`, `lkAddIndDeclareAxiomsSpec_err_ne_zero`,
     `lkAddIndCollectCsSpec_err_ne_zero`, `lkAddIndCollectMinorsSpec_err_ne_zero`,
     `lkAddIndIsValidIndAppISpec_err_ne_zero`, `lkAddIndGetIIndicesSpec_err_ne_zero`, plus
     `lkIndPreK_cCall_whnf_err`, `wp6_cWhnf_err`, `wp6_cInfer_err`, `wp6_cTcCheck_err`,
     `wp6_cEnsureType_err`, `wp6_cDefEq_err`, `wp6_cValidIndAppI_err`, `wp6_cGetIdxs_err`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Callees

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
  (lkCps lkCps_mono SpecMono lkIncSpec_mono lkDecCoreSpec_mono)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs (CodeSpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp6
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Base
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndStagesLoops7Callees leaked arch imports: {arch.toList}"

local notation "ty1" => ([i64] : List Ty)
local notation "ty2" => ([i64, i64] : List Ty)
local notation "ty3" => ([i64, i64, i64] : List Ty)
local notation "ty4" => ([i64, i64, i64, i64] : List Ty)
local notation "tyExpV" => ([Ty.bool, i32] : List Ty)
local notation "tyExpB" => ([Ty.bool, Ty.bool, i32] : List Ty)
local notation "tyExpE" => ([Ty.bool, i64, i32] : List Ty)
local notation "tyExpOE" => ([Ty.bool, Ty.bool, i64, i32] : List Ty)

/-! ## 0. Private `envFold`, Split, & Monotonicity Helpers -/

private theorem list_not_mem_of_any_false_c7 {fs : List Fn} {nm : Sym}
    (h : (fs.any fun g => g.name == nm) = false) : nm ∉ fs.map Fn.name := by
  intro hm
  obtain ⟨g, hg, hEq⟩ := List.mem_map.mp hm
  have ht : (fs.any fun g => g.name == nm) = true :=
    List.any_eq_true.mpr ⟨g, hg, beq_iff_eq.mpr hEq⟩
  rw [ht] at h; cases h

private theorem list_take_split_at_c7 {α : Type 1} (l : List α) {i k : Nat}
    (hik : i < k) (hil : i < l.length) :
    l.take k = l.take i ++ l[i] :: (l.take k).drop (i + 1) := by
  have hlt : i < (l.take k).length := by rw [List.length_take]; exact Nat.lt_min.mpr ⟨hik, hil⟩
  have hdrop : (l.take k).drop i = (l.take k)[i] :: (l.take k).drop (i + 1) :=
    List.drop_eq_getElem_cons hlt
  have h1 : (l.take k).take i ++ (l.take k).drop i = l.take k := List.take_append_drop i (l.take k)
  rw [hdrop, List.take_take, Nat.min_eq_left (Nat.le_of_lt hik), List.getElem_take] at h1
  exact h1.symm

private theorem envFoldI_append_cons_c7 (Γ₀ : Env) (pre post : List Env.InductiveWp5.EnvStep)
    (s : Env.InductiveWp5.EnvStep) :
    Env.InductiveWp5.envFold Γ₀ (pre ++ s :: post) =
      Env.InductiveWp5.envFold
        (Env.InductiveWp5.envBind (Env.InductiveWp5.envFold Γ₀ pre) s.fn.name s.fn.as s.fn.rs
          (s.mkSpec (Env.InductiveWp5.envFold Γ₀ pre)))
        post := by
  induction pre generalizing Γ₀ with
  | nil => rfl
  | cons a rest ih => exact ih _

private theorem envFold_extract_i_c7 {Γ₀ : Env} {pre post : List Env.InductiveWp5.EnvStep}
    {s : Env.InductiveWp5.EnvStep} (hni : s.fn.name ∉ post.map (·.fn.name))
    {xs : Tup Val s.fn.as} {m : Mem 64} {Q : Post s.fn.rs} {X : XPost}
    (h : Env.InductiveWp5.envFold Γ₀ (pre ++ s :: post) s.fn.name s.fn.as s.fn.rs xs m Q X) :
    ∃ Q' : Post s.fn.rs,
      s.mkSpec (Env.InductiveWp5.envFold Γ₀ pre) xs m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  rw [envFoldI_append_cons_c7,
    Env.InductiveWp5.envFold_notin _ post s.fn.name s.fn.as s.fn.rs hni] at h
  dsimp only [Env.InductiveWp5.envBind] at h
  simp only [and_self, ↓reduceDIte] at h
  exact h

private theorem envFold_enter_i_c7 {Γ₀ : Env} {pre post : List Env.InductiveWp5.EnvStep}
    {s : Env.InductiveWp5.EnvStep} (hni : s.fn.name ∉ post.map (·.fn.name))
    {xs : Tup Val s.fn.as} {m : Mem 64} {Q : Post s.fn.rs} {X : XPost}
    (h : s.mkSpec (Env.InductiveWp5.envFold Γ₀ pre) xs m Q (fun _ _ _ _ => False)) :
    Env.InductiveWp5.envFold Γ₀ (pre ++ s :: post) s.fn.name s.fn.as s.fn.rs xs m Q X := by
  rw [envFoldI_append_cons_c7,
    Env.InductiveWp5.envFold_notin _ post s.fn.name s.fn.as s.fn.rs hni]
  dsimp only [Env.InductiveWp5.envBind]
  simp only [and_self, ↓reduceDIte]
  exact ⟨Q, h, fun _ _ hx => hx⟩

private theorem lkIndSteps_all_names_c7 (Ψ : CodeSpecEnv) :
    (lkIndSteps Ψ).map (·.fn.name) = (lkIndDecl6_fns ++ lkIndRem37_fns).map Fn.name := by
  change (lkIndSteps Ψ).map (Fn.name ∘ Env.InductiveWp5.EnvStep.fn) = _
  rw [← List.map_map]; rfl

private theorem lkIndSteps_drop_take_names_c7 (Ψ : CodeSpecEnv) (d t : Nat) :
    (((lkIndSteps Ψ).take t).drop d).map (·.fn.name) =
      (((lkIndDecl6_fns ++ lkIndRem37_fns).take t).drop d).map Fn.name := by
  rw [List.map_drop, List.map_take, lkIndSteps_all_names_c7, ← List.map_take, ← List.map_drop]

private theorem lkIndSteps_len_c7 (Ψ : CodeSpecEnv) : (lkIndSteps Ψ).length = 43 := rfl

private theorem mem_collect_Cs_w4_c7 :
    ⟨"lean__add_inductive_fn__collect_Cs", ty3, tyExpV, lkAddIndCollectCsSpec, false⟩ ∈
      lkIndWp4CertSpecs :=
  List.mem_append_right _ (List.mem_of_getElem? (i := 3) rfl)

private theorem mem_collect_minors_w4_c7 :
    ⟨"lean__add_inductive_fn__collect_minor_premises", ty3, tyExpV,
      lkAddIndCollectMinorsSpec, false⟩ ∈ lkIndWp4CertSpecs :=
  List.mem_append_right _ (List.mem_of_getElem? (i := 4) rfl)

private theorem hniOwn_collect_Cs_c7 :
    (lkIndOwnNames.any fun n => n == "lean__add_inductive_fn__collect_Cs") = false := by
  t_kernel_rfl
private theorem hInW4_collect_Cs_c7 :
    (lkIndWp4CertMod.fns.any fun g => g.name == "lean__add_inductive_fn__collect_Cs") = true := by
  t_kernel_rfl
private theorem hniOwn_collect_minors_c7 :
    (lkIndOwnNames.any fun n => n == "lean__add_inductive_fn__collect_minor_premises") = false := by
  t_kernel_rfl
private theorem hInW4_collect_minors_c7 :
    (lkIndWp4CertMod.fns.any
      fun g => g.name == "lean__add_inductive_fn__collect_minor_premises") = true := by
  t_kernel_rfl
private theorem lkFieldGetSpec_mono_c7 (i : Nat) : SpecMono (lkFieldGetSpec i) :=
  fun _ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩
private theorem lkListHeadSpec_mono_c7 : SpecMono lkListHeadSpec :=
  fun _ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩
private theorem lkListTailSpec_mono_c7 : SpecMono lkListTailSpec :=
  fun _ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩

private theorem lkIndObjVecPushOwnedSpec_mono_c7 : SpecMono lkIndObjVecPushOwnedSpec := by
  rintro ⟨rt, v, o, ⟨⟩⟩ m Q1 Q2 _ _ ⟨data, sz, cap, R, hm, hbr⟩ himp
  refine ⟨data, sz, cap, R, hm, ?_⟩
  by_cases hsc : sz = cap
  · rw [ite_eq_left hsc] at hbr ⊢; dsimp only at hbr ⊢
    let ncap := if cap = 0#64 then 8#64 else cap <<< (1 : BitVec 64)
    by_cases hov : ncap.ule cap = true ∨ (0x01000000#64 : BitVec 64).ult ncap = true
    · rw [ite_eq_left hov] at hbr ⊢
      exact lkCps_mono lkDecCoreSpec_mono hbr fun _ _ hq => himp _ _ hq
    · rw [ite_eq_right hov] at hbr ⊢
      have hPost : ∀ raw m1,
          (if raw = 0#64 then lkCps lkDecCoreSpec (rt, o, ()) (fun _ m2 => Q1 (0#32, ()) m2) m1
           else ∃ old R1, (lkIndObjVecMem v data sz cap ⋆ cell64 (raw + sz * 8#64) old ⋆ R1) m1 ∧
             ∀ m2, (lkIndObjVecMem v raw (sz + 1#64) ncap ⋆ cell64 (raw + sz * 8#64) o ⋆ R1) m2 →
               Q1 (1#32, ()) m2) →
          (if raw = 0#64 then lkCps lkDecCoreSpec (rt, o, ()) (fun _ m2 => Q2 (0#32, ()) m2) m1
           else ∃ old R1, (lkIndObjVecMem v data sz cap ⋆ cell64 (raw + sz * 8#64) old ⋆ R1) m1 ∧
             ∀ m2, (lkIndObjVecMem v raw (sz + 1#64) ncap ⋆ cell64 (raw + sz * 8#64) o ⋆ R1) m2 →
               Q2 (1#32, ()) m2) := by
        intro raw m1 h1; by_cases hr0 : raw = 0#64
        · rw [ite_eq_left hr0] at h1 ⊢
          exact lkCps_mono lkDecCoreSpec_mono h1 fun _ _ hq => himp _ _ hq
        · rw [ite_eq_right hr0] at h1 ⊢; rcases h1 with ⟨old, R1, hm1, hk1⟩
          exact ⟨old, R1, hm1, fun m2 hm2 => himp _ _ (hk1 m2 hm2)⟩
      by_cases hd0 : data = 0#64
      · rw [ite_eq_left hd0] at hbr ⊢
        exact lkCps_mono c0MheapMallocSpec_mono hbr fun ⟨raw, ⟨⟩⟩ m1 h1 => hPost raw m1 h1
      · rw [ite_eq_right hd0] at hbr ⊢
        exact lkCps_mono c0MheapReallocSpec_mono hbr fun ⟨raw, ⟨⟩⟩ m1 h1 => hPost raw m1 h1
  · rw [ite_eq_right hsc] at hbr ⊢; rcases hbr with ⟨old, R1, hm1, hk1⟩
    exact ⟨old, R1, hm1, fun m1 hm1' => himp _ _ (hk1 m1 hm1')⟩

private theorem lkIndObjVecPushBorrowedSpec_mono_c7 : SpecMono lkIndObjVecPushBorrowedSpec :=
  fun _ _ _ _ _ _ h himp =>
    lkCps_mono lkIncSpec_mono h fun () _ h1 =>
      lkCps_mono lkIndObjVecPushOwnedSpec_mono_c7 h1 himp

private theorem lkIndPushExpVoidList_mono_c7 {rt dst : BitVec 64} {Keep : Mem 64 → Prop} :
    ∀ (xs : List (BitVec 64)) (m : Mem 64) (K1 K2 : Post tyExpV),
      lkIndPushExpVoidList rt dst Keep xs m K1 → (∀ r m', K1 r m' → K2 r m') →
      lkIndPushExpVoidList rt dst Keep xs m K2
  | [], _, _, _, ⟨hk, hq⟩, hi => ⟨hk, hi _ _ hq⟩
  | _ :: rest, _, _, _, ⟨hk, hs⟩, hi =>
    ⟨hk, lkCps_mono lkIndObjVecPushBorrowedSpec_mono_c7 hs fun ⟨ok, ⟨⟩⟩ m1 h1 => by
      dsimp only at h1 ⊢
      by_cases h0 : ok = 0#32
      · rw [ite_eq_left h0] at h1 ⊢; exact hi _ _ h1
      · rw [ite_eq_right h0] at h1 ⊢; exact lkIndPushExpVoidList_mono_c7 rest m1 _ _ h1 hi⟩

private theorem lkIndPushExpVoidList_err_c7 {rt dst : BitVec 64} {Keep : Mem 64 → Prop} :
    ∀ (xs : List (BitVec 64)) (m : Mem 64) (Q : Post tyExpV),
      lkIndPushExpVoidList rt dst Keep xs m Q →
      lkIndPushExpVoidList rt dst Keep xs m
        (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32))
  | [], _, _, ⟨hK, hQ⟩ => ⟨hK, hQ, fun h => by cases h⟩
  | _ :: rest, _, Q, ⟨hK, hStep⟩ =>
    ⟨hK, lkCps_mono lkIndObjVecPushBorrowedSpec_mono_c7 hStep fun ⟨ok, ⟨⟩⟩ m1 h1 => by
      dsimp only at h1 ⊢
      by_cases hok0 : ok = 0#32
      · rw [ite_eq_left hok0] at h1 ⊢; exact ⟨h1, fun _ => by decide⟩
      · rw [ite_eq_right hok0] at h1 ⊢; exact lkIndPushExpVoidList_err_c7 rest m1 Q h1⟩

private theorem lkAddIndCollectMinorsChain_err_c7 {rt msDst : BitVec 64} {Keep : Mem 64 → Prop} :
    ∀ (mls : List (List (BitVec 64))) (m : Mem 64) (Q : Post tyExpV),
      lkAddIndCollectMinorsChain rt msDst Keep mls m Q →
      lkAddIndCollectMinorsChain rt msDst Keep mls m
        (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32))
  | [], _, _, ⟨hK, hQ⟩ => ⟨hK, hQ, fun h => by cases h⟩
  | ms :: rest, m, Q, ⟨hK, hPush⟩ =>
    ⟨hK, lkIndPushExpVoidList_mono_c7 ms m _ _ (lkIndPushExpVoidList_err_c7 ms m _ hPush)
      fun ⟨ok, err, ⟨⟩⟩ m1 ⟨h1, hne⟩ => by
        dsimp only at h1 ⊢
        cases ok
        · simp only [↓reduceIte] at h1 ⊢; exact ⟨h1, fun _ => hne rfl⟩
        · simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
          exact lkAddIndCollectMinorsChain_err_c7 rest m1 Q h1⟩

private theorem lkIsRecPiLoop_err_c7 {S_hasOcc : Spec ty2 [i32]} (hM : SpecMono S_hasOcc)
    {st : BitVec 64} :
    ∀ (fuel : Nat) (t : BitVec 64) (m : Mem 64) (Q : Post tyExpB) (K1 K2 : Mem 64 → Prop),
      lkIsRecPiLoop S_hasOcc st fuel t m Q K1 → (∀ m', K1 m' → K2 m') →
      lkIsRecPiLoop S_hasOcc st fuel t m
        (fun (ok, b, err, ()) m' => Q (ok, b, err, ()) m' ∧ (ok = false → err ≠ 0#32)) K2
  | 0, _, _, _, _, _, h, _ => False.elim h
  | fuel + 1, _, _, Q, K1, K2, h, hK =>
    lkCps_mono lkObjTagSpec_mono h fun ⟨tag, ⟨⟩⟩ m1 h1 => by
      dsimp only at h1 ⊢
      by_cases ht : tag = 7#32
      · rw [ite_eq_left ht] at h1 ⊢
        exact lkCps_mono lkCtorGetSpec_mono h1 fun ⟨_, ⟨⟩⟩ _ h1' =>
          lkCps_mono hM h1' fun ⟨ho, ⟨⟩⟩ m2 h2 => by
            dsimp only at h2 ⊢
            by_cases h2e : ho = 2#32
            · rw [ite_eq_left h2e] at h2 ⊢; exact ⟨h2, fun _ => by decide⟩
            · rw [ite_eq_right h2e] at h2 ⊢
              by_cases hne0 : ho ≠ 0#32
              · rw [ite_eq_left hne0] at h2 ⊢; exact ⟨h2, fun hf => by cases hf⟩
              · rw [ite_eq_right hne0] at h2 ⊢
                exact lkCps_mono lkCtorGetSpec_mono h2 fun ⟨bd, ⟨⟩⟩ m3 h3 =>
                  lkIsRecPiLoop_err_c7 hM fuel bd m3 Q K1 K2 h3 hK
      · rw [ite_eq_right ht] at h1 ⊢; exact hK m1 h1

private theorem lkIsRecCtorLoop_err_c7 {S_hasOcc : Spec ty2 [i32]} (hM : SpecMono S_hasOcc)
    {st : BitVec 64} :
    ∀ (n : Nat) (cs : BitVec 64) (m : Mem 64) (Q : Post tyExpB) (K1 K2 : Mem 64 → Prop),
      lkIsRecCtorLoop S_hasOcc st n cs m Q K1 → (∀ m', K1 m' → K2 m') →
      lkIsRecCtorLoop S_hasOcc st n cs m
        (fun (ok, b, err, ()) m' => Q (ok, b, err, ()) m' ∧ (ok = false → err ≠ 0#32)) K2
  | 0, _, m, _, _, _, ⟨hnil, hk⟩, hK => ⟨hnil, hK m hk⟩
  | n + 1, _, _, Q, K1, K2, ⟨h1, h2, hStep⟩, hK =>
    ⟨h1, h2, lkCps_mono lkListHeadSpec_mono_c7 hStep fun ⟨_, ⟨⟩⟩ _ h0 =>
      lkCps_mono (lkFieldGetSpec_mono_c7 1) h0 fun ⟨cty, ⟨⟩⟩ m1 ⟨fuel, hPi⟩ =>
        ⟨fuel, lkIsRecPiLoop_err_c7 hM fuel cty m1 Q _ _ hPi fun _ h2 =>
          lkCps_mono lkListTailSpec_mono_c7 h2 fun ⟨nxt, ⟨⟩⟩ m3 h3 =>
            lkIsRecCtorLoop_err_c7 hM n nxt m3 Q K1 K2 h3 hK⟩⟩

private theorem lkIsRecOuterLoop_err_c7 {S_hasOcc : Spec ty2 [i32]} (hM : SpecMono S_hasOcc)
    {st : BitVec 64} {Keep : Mem 64 → Prop} :
    ∀ (its : List (BitVec 64)) (m : Mem 64) (Q : Post tyExpB),
      lkIsRecOuterLoop S_hasOcc st Keep its m Q →
      lkIsRecOuterLoop S_hasOcc st Keep its m
        (fun (ok, b, err, ()) m' => Q (ok, b, err, ()) m' ∧ (ok = false → err ≠ 0#32))
  | [], _, _, ⟨hK, hQ⟩ => ⟨hK, hQ, fun h => by cases h⟩
  | _ :: rest, _, Q, ⟨hK, hStep⟩ =>
    ⟨hK, lkCps_mono (lkFieldGetSpec_mono_c7 2) hStep fun ⟨cs, ⟨⟩⟩ m1 ⟨n, hC⟩ =>
      ⟨n, lkIsRecCtorLoop_err_c7 hM n cs m1 Q _ _ hC fun m2 h2 =>
        lkIsRecOuterLoop_err_c7 hM rest m2 Q h2⟩⟩

public section

/-! ## 1. Complete `InductiveWp5` & `InductiveWp6` CPS Combinator Lemmas -/

/-- `lkIndMapStructRc` ALWAYS returns a nonzero `KernelErr` code (`1`, `2`, `5`, or `20`). -/
theorem lkIndMapStructRc_ne_zero (r : BitVec 32) : lkIndMapStructRc r ≠ 0#32 := by
  dsimp only [lkIndMapStructRc]
  by_cases h1 : r = 15#32; · rw [ite_eq_left h1]; decide
  rw [ite_eq_right h1]; by_cases h2 : r = 4#32; · rw [ite_eq_left h2]; decide
  rw [ite_eq_right h2]; by_cases h3 : r = 5#32; · rw [ite_eq_left h3]; decide
  rw [ite_eq_right h3]; decide

/-- `InductiveWp5.mRd32` continuation monotonicity. -/
theorem wp5_mRd32_lift {a : BitVec 64} {k1 k2 : BitVec 32 → Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp5.mRd32 a k1 m)
    (himp : ∀ v, (∃ R, (cell (t := i32) a v ⋆ R) m) → k1 v m → k2 v m) :
    Env.InductiveWp5.mRd32 a k2 m :=
  wp5_mRd_lift h himp

/-- Pin an `InductiveWp5.mRd32` value against a known `cell (t := i32) a v ⋆ P` witness. -/
theorem wp5_mRd32_pin {a : BitVec 64} {v : BitVec 32} {P : Mem 64 → Prop}
    {k1 k2 : BitVec 32 → Mem 64 → Prop} {m : Mem 64} (hP : (cell (t := i32) a v ⋆ P) m)
    (h : Env.InductiveWp5.mRd32 a k1 m) (himp : k1 v m → k2 v m) :
    Env.InductiveWp5.mRd32 a k2 m := by
  rcases h with ⟨v', R, hm, hk⟩
  have hv : v' = v := sfLoopCell32_agree hm hP
  cases hv; exact ⟨v, R, hm, himp hk⟩

/-- `InductiveWp5.cCall0` continuation monotonicity. -/
theorem wp5_cCall0_mono {Γc : Env} {f : Sym} {as : List Ty} {xs : Tup Val as}
    {k1 k2 : Mem 64 → Prop} {m : Mem 64} (h : Env.InductiveWp5.cCall0 Γc f as xs k1 m)
    (himp : ∀ m', k1 m' → k2 m') : Env.InductiveWp5.cCall0 Γc f as xs k2 m :=
  wp5_cCall_mono h (fun _ m' hq => himp m' hq)

/-- `InductiveWp5.cInc` continuation monotonicity. -/
theorem wp5_cInc_mono {Γc : Env} {o : BitVec 64} {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp5.cInc Γc o k1 m) (himp : ∀ m', k1 m' → k2 m') :
    Env.InductiveWp5.cInc Γc o k2 m := wp5_cCall0_mono h himp
/-- `InductiveWp5.cDecN` continuation monotonicity. -/
theorem wp5_cDecN_mono {Γc : Env} {rt : BitVec 64} :
    ∀ {n : Nat} {k1 k2 : Mem 64 → Prop} {m : Mem 64},
      Env.InductiveWp5.cDecN Γc rt n k1 m → (∀ m', k1 m' → k2 m') →
      Env.InductiveWp5.cDecN Γc rt n k2 m
  | 0, _, _, _, h, himp => himp _ h
  | _ + 1, _, _, _, h, himp => wp5_cDec_mono h fun _ h' => wp5_cDecN_mono h' himp
/-- `InductiveWp5.cDelVec` continuation monotonicity. -/
theorem wp5_cDelVec_mono {Γc : Env} {rt v : BitVec 64} {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp5.cDelVec Γc rt v k1 m) (himp : ∀ m', k1 m' → k2 m') :
    Env.InductiveWp5.cDelVec Γc rt v k2 m := wp5_cCall0_mono h himp
/-- `InductiveWp5.cGet` continuation monotonicity. -/
theorem wp5_cGet_mono {Γc : Env} {e : BitVec 64} {i : BitVec 32}
    {k1 k2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp5.cGet Γc e i k1 m) (himp : ∀ v m', k1 v m' → k2 v m') :
    Env.InductiveWp5.cGet Γc e i k2 m := wp5_cCall1_mono (b := i64) h himp
/-- `InductiveWp5.cTag` continuation monotonicity. -/
theorem wp5_cTag_mono {Γc : Env} {e : BitVec 64} {k1 k2 : BitVec 32 → Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp5.cTag Γc e k1 m) (himp : ∀ t m', k1 t m' → k2 t m') :
    Env.InductiveWp5.cTag Γc e k2 m := wp5_cCall1_mono (b := i32) h himp

/-- `InductiveWp5.cChkErr3` postcondition monotonicity. -/
theorem wp5_cChkErr3_mono {Γc : Env} {rt ty chk recNm : BitVec 64} {err : BitVec 32}
    {Q1 Q2 : Post tyExpV} {m : Mem 64}
    (h : Env.InductiveWp5.cChkErr3 Γc rt ty chk recNm err Q1 m)
    (himp : ∀ m', Q1 (false, err, ()) m' → Q2 (false, err, ()) m') :
    Env.InductiveWp5.cChkErr3 Γc rt ty chk recNm err Q2 m :=
  wp5_cDec_mono h fun _ h1 => wp5_cDec_mono h1 fun _ h2 =>
    wp5_cDec_mono h2 fun _ h3 => wp5_cDec_mono h3 himp

/-- `InductiveWp5.mScopedLctxEnter` continuation monotonicity. -/
theorem wp5_mScopedLctxEnter_mono {Γc : Env} {lctx : BitVec 64}
    {k1 k2 : BitVec 64 → BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp5.mScopedLctxEnter Γc lctx k1 m)
    (himp : ∀ sh sn m', k1 sh sn m' → k2 sh sn m') :
    Env.InductiveWp5.mScopedLctxEnter Γc lctx k2 m :=
  wp5_mRd_lift h fun sh _ h1 => wp5_mRd_lift h1 fun sn _ h2 => wp5_cInc_mono h2 (himp sh sn)

/-- `InductiveWp5.mScopedLctxExit` continuation monotonicity. -/
theorem wp5_mScopedLctxExit_mono {Γc : Env} {rt lctx sh sn : BitVec 64}
    {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp5.mScopedLctxExit Γc rt lctx sh sn k1 m)
    (himp : ∀ m', k1 m' → k2 m') :
    Env.InductiveWp5.mScopedLctxExit Γc rt lctx sh sn k2 m :=
  wp5_mRd_lift h fun _ _ h1 => wp5_mWr_lift h1 fun _ h2 =>
    wp5_mWr_lift h2 fun _ h3 => wp5_cDec_mono h3 himp

/-- `InductiveWp6.cTryB` continuation monotonicity. -/
theorem wp6_cTryB_mono {Γc : Env} {f : Sym} {as : List Ty} {xs : Tup Val as}
    {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : Bool → Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.cTryB Γc f as xs e1 k1 m)
    (he : ∀ e m', e1 e m' → e2 e m') (hk : ∀ b m', k1 b m' → k2 b m') :
    Env.InductiveWp6.cTryB Γc f as xs e2 k2 m :=
  wp6_cCall_mono h fun ⟨ok, b, err, ⟨⟩⟩ m' hq => by
    cases ok
    · simpa using he err m' (by simpa using hq)
    · simpa using hk b m' (by simpa using hq)

/-- `InductiveWp6.cTryOU` continuation monotonicity. -/
theorem wp6_cTryOU_mono {Γc : Env} {f : Sym} {as : List Ty} {xs : Tup Val as}
    {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : Bool → BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.cTryOU Γc f as xs e1 k1 m)
    (he : ∀ e m', e1 e m' → e2 e m') (hk : ∀ hv v m', k1 hv v m' → k2 hv v m') :
    Env.InductiveWp6.cTryOU Γc f as xs e2 k2 m :=
  wp6_cCall_mono h fun ⟨ok, hv, v, err, ⟨⟩⟩ m' hq => by
    cases ok
    · simpa using he err m' (by simpa using hq)
    · simpa using hk hv v m' (by simpa using hq)

/-- `InductiveWp6.cWrapRc` continuation monotonicity. -/
theorem wp6_cWrapRc_mono {Γc : Env} {f : Sym} {as : List Ty} {xs : Tup Val as}
    {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.cWrapRc Γc f as xs e1 k1 m)
    (he : ∀ e m', e1 e m' → e2 e m') (hk : ∀ m', k1 m' → k2 m') :
    Env.InductiveWp6.cWrapRc Γc f as xs e2 k2 m := by
  dsimp only [Env.InductiveWp6.cWrapRc] at h ⊢
  exact wp6_cCall1_mono (b := i32) h fun rc m' hq => by
    by_cases hr : rc ≠ 0#32
    · rw [ite_eq_left hr] at hq ⊢; exact he rc m' hq
    · rw [ite_eq_right hr] at hq ⊢; exact hk m' hq

/-- `InductiveWp6.cWrapRc` error-code nonzero monotonicity. -/
theorem wp6_cWrapRc_err {Γc : Env} {f : Sym} {as : List Ty} {xs : Tup Val as}
    {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.cWrapRc Γc f as xs e1 k1 m)
    (he : ∀ e m', e ≠ 0#32 → e1 e m' → e2 e m') (hk : ∀ m', k1 m' → k2 m') :
    Env.InductiveWp6.cWrapRc Γc f as xs e2 k2 m := by
  dsimp only [Env.InductiveWp6.cWrapRc] at h ⊢
  exact wp6_cCall1_mono (b := i32) h fun rc m' hq => by
    by_cases hr : rc ≠ 0#32
    · rw [ite_eq_left hr] at hq ⊢; exact he rc m' hr hq
    · rw [ite_eq_right hr] at hq ⊢; exact hk m' hq

/-- `InductiveWp6.cPushV` continuation monotonicity. -/
theorem wp6_cPushV_mono {Γc : Env} {f : Sym} {as : List Ty} {xs : Tup Val as}
    {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.cPushV Γc f as xs e1 k1 m)
    (he : ∀ e m', e1 e m' → e2 e m') (hk : ∀ m', k1 m' → k2 m') :
    Env.InductiveWp6.cPushV Γc f as xs e2 k2 m := by
  dsimp only [Env.InductiveWp6.cPushV] at h ⊢
  exact wp6_cCall1_mono (b := i32) h fun rc m' hq => by
    by_cases hr : rc = 0#32
    · rw [ite_eq_left hr] at hq ⊢; exact he 1#32 m' hq
    · rw [ite_eq_right hr] at hq ⊢; exact hk m' hq

/-- `InductiveWp6.cPushV` error-code nonzero monotonicity (`1#32 ≠ 0#32`). -/
theorem wp6_cPushV_err {Γc : Env} {f : Sym} {as : List Ty} {xs : Tup Val as}
    {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.cPushV Γc f as xs e1 k1 m)
    (he : ∀ e m', e ≠ 0#32 → e1 e m' → e2 e m') (hk : ∀ m', k1 m' → k2 m') :
    Env.InductiveWp6.cPushV Γc f as xs e2 k2 m := by
  dsimp only [Env.InductiveWp6.cPushV] at h ⊢
  exact wp6_cCall1_mono (b := i32) h fun rc m' hq => by
    by_cases hr : rc = 0#32
    · rw [ite_eq_left hr] at hq ⊢; exact he 1#32 m' (by decide) hq
    · rw [ite_eq_right hr] at hq ⊢; exact hk m' hq

/-- `InductiveWp6.cAdopt` error-code nonzero monotonicity (`1#32 ≠ 0#32`). -/
theorem wp6_cAdopt_err {Γc : Env} {f : Sym} {as : List Ty} {xs : Tup Val as}
    {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.cAdopt Γc f as xs e1 k1 m)
    (he : ∀ e m', e ≠ 0#32 → e1 e m' → e2 e m') (hk : ∀ v m', k1 v m' → k2 v m') :
    Env.InductiveWp6.cAdopt Γc f as xs e2 k2 m := by
  dsimp only [Env.InductiveWp6.cAdopt] at h ⊢
  exact wp6_cCall1_mono (b := i64) h fun v m' hq => by
    by_cases hv : v = 0#64
    · rw [ite_eq_left hv] at hq ⊢; exact he 1#32 m' (by decide) hq
    · rw [ite_eq_right hv] at hq ⊢; exact hk v m' hq

/-- `InductiveWp6.cStructChk` continuation monotonicity. -/
theorem wp6_cStructChk_mono {Γc : Env} {rt e : BitVec 64}
    {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.cStructChk Γc rt e e1 k1 m)
    (he : ∀ err m', e1 err m' → e2 err m') (hk : ∀ m', k1 m' → k2 m') :
    Env.InductiveWp6.cStructChk Γc rt e e2 k2 m := by
  dsimp only [Env.InductiveWp6.cStructChk] at h ⊢
  exact wp6_cCall1_mono (b := i32) h fun r m' hq => by
    by_cases hr : r = 0#32
    · rw [ite_eq_left hr] at hq ⊢; exact hk m' hq
    · rw [ite_eq_right hr] at hq ⊢; exact he (lkIndMapStructRc r) m' hq

/-- `InductiveWp6.cStructChk` error-code nonzero monotonicity (`lkIndMapStructRc r ≠ 0#32`). -/
theorem wp6_cStructChk_err {Γc : Env} {rt e : BitVec 64}
    {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.cStructChk Γc rt e e1 k1 m)
    (he : ∀ err m', err ≠ 0#32 → e1 err m' → e2 err m') (hk : ∀ m', k1 m' → k2 m') :
    Env.InductiveWp6.cStructChk Γc rt e e2 k2 m := by
  dsimp only [Env.InductiveWp6.cStructChk] at h ⊢
  exact wp6_cCall1_mono (b := i32) h fun r m' hq => by
    by_cases hr : r = 0#32
    · rw [ite_eq_left hr] at hq ⊢; exact hk m' hq
    · rw [ite_eq_right hr] at hq ⊢
      exact he (lkIndMapStructRc r) m' (lkIndMapStructRc_ne_zero r) hq

/-- `InductiveWp6.cMkBind` continuation monotonicity. -/
theorem wp6_cMkBind_mono {Γc : Env} {mkFn : Sym} {rt lctx n fvs body : BitVec 64}
    {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.cMkBind Γc mkFn rt lctx n fvs body e1 k1 m)
    (he : ∀ err m', e1 err m' → e2 err m') (hk : ∀ v m', k1 v m' → k2 v m') :
    Env.InductiveWp6.cMkBind Γc mkFn rt lctx n fvs body e2 k2 m := by
  dsimp only [Env.InductiveWp6.cMkBind] at h ⊢
  exact wp6_cCall1_mono (b := i32) h fun v m1 h1 => by
    by_cases hv : v = 0#32
    · rw [ite_eq_left hv] at h1 ⊢; exact he 2#32 m1 h1
    · rw [ite_eq_right hv] at h1 ⊢
      exact wp6_cCall1_mono (b := i64) h1 fun raw m2 h2 => by
        by_cases hr : raw = 0#64
        · rw [ite_eq_left hr] at h2 ⊢; exact he 1#32 m2 h2
        · rw [ite_eq_right hr] at h2 ⊢; exact hk raw m2 h2

/-- `InductiveWp6.cMkBind` error-code nonzero monotonicity (`2#32 ≠ 0#32`, `1#32 ≠ 0#32`). -/
theorem wp6_cMkBind_err {Γc : Env} {mkFn : Sym} {rt lctx n fvs body : BitVec 64}
    {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.cMkBind Γc mkFn rt lctx n fvs body e1 k1 m)
    (he : ∀ err m', err ≠ 0#32 → e1 err m' → e2 err m') (hk : ∀ v m', k1 v m' → k2 v m') :
    Env.InductiveWp6.cMkBind Γc mkFn rt lctx n fvs body e2 k2 m := by
  dsimp only [Env.InductiveWp6.cMkBind] at h ⊢
  exact wp6_cCall1_mono (b := i32) h fun v m1 h1 => by
    by_cases hv : v = 0#32
    · rw [ite_eq_left hv] at h1 ⊢; exact he 2#32 m1 (by decide) h1
    · rw [ite_eq_right hv] at h1 ⊢
      exact wp6_cCall1_mono (b := i64) h1 fun raw m2 h2 => by
        by_cases hr : raw = 0#64
        · rw [ite_eq_left hr] at h2 ⊢; exact he 1#32 m2 (by decide) h2
        · rw [ite_eq_right hr] at h2 ⊢; exact hk raw m2 h2

/-- `InductiveWp6.mLctxEnter` continuation monotonicity. -/
theorem wp6_mLctxEnter_mono {Γc : Env} {lctx : BitVec 64}
    {k1 k2 : BitVec 64 → BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.mLctxEnter Γc lctx k1 m)
    (himp : ∀ sh sn m', k1 sh sn m' → k2 sh sn m') :
    Env.InductiveWp6.mLctxEnter Γc lctx k2 m :=
  wp6_mRd64_lift h fun sh _ h1 => wp6_mRd64_lift h1 fun sn _ h2 => wp6_cCall0_mono h2 (himp sh sn)

/-- `InductiveWp6.mLctxExit` continuation monotonicity. -/
theorem wp6_mLctxExit_mono {Γc : Env} {rt lctx sh sn : BitVec 64}
    {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.mLctxExit Γc rt lctx sh sn k1 m)
    (himp : ∀ m', k1 m' → k2 m') :
    Env.InductiveWp6.mLctxExit Γc rt lctx sh sn k2 m :=
  wp6_mRd64_lift h fun _ _ h1 => wp6_mWr64_lift h1 fun _ h2 =>
    wp6_mWr64_lift h2 fun _ h3 => wp6_cDec_mono h3 himp

/-- `InductiveWp6.mVecSzD` continuation monotonicity. -/
theorem wp6_mVecSzD_lift {v : BitVec 64} {k1 k2 : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {m : Mem 64} (h : Env.InductiveWp6.mVecSzD v k1 m)
    (himp : ∀ sz d, k1 sz d m → k2 sz d m) :
    Env.InductiveWp6.mVecSzD v k2 m :=
  wp6_mRd64_lift h fun sz _ h1 => wp6_mRd64_lift h1 fun d _ h2 => himp sz d h2

/-- `InductiveWp6.mVecSzDOff` continuation monotonicity. -/
theorem wp6_mVecSzDOff_lift {a o1 o2 : BitVec 64} {k1 k2 : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {m : Mem 64} (h : Env.InductiveWp6.mVecSzDOff a o1 o2 k1 m)
    (himp : ∀ sz d, k1 sz d m → k2 sz d m) :
    Env.InductiveWp6.mVecSzDOff a o1 o2 k2 m :=
  wp6_mRd64_lift h fun sz _ h1 => wp6_mRd64_lift h1 fun d _ h2 => himp sz d h2

/-- `InductiveWp6.mArrAt` continuation monotonicity. -/
theorem wp6_mArrAt_lift {a off i : BitVec 64} {k1 k2 : BitVec 64 → Mem 64 → Prop}
    {m : Mem 64} (h : Env.InductiveWp6.mArrAt a off i k1 m)
    (himp : ∀ el, k1 el m → k2 el m) :
    Env.InductiveWp6.mArrAt a off i k2 m :=
  wp6_mRd64_lift h fun _ _ h1 => wp6_mRd64_lift h1 fun el _ h2 => himp el h2

/-- `InductiveWp6.mRecAt` continuation monotonicity. -/
theorem wp6_mRecAt_lift {self i off : BitVec 64} {k1 k2 : BitVec 64 → Mem 64 → Prop}
    {m : Mem 64} (h : Env.InductiveWp6.mRecAt self i off k1 m)
    (himp : ∀ v, k1 v m → k2 v m) :
    Env.InductiveWp6.mRecAt self i off k2 m :=
  wp6_mRd64_lift h fun _ _ h1 => wp6_mRd64_lift h1 fun v _ h2 => himp v h2

/-- `InductiveWp6.mRecWr` continuation monotonicity. -/
theorem wp6_mRecWr_lift {self i off v : BitVec 64} {k1 k2 : Mem 64 → Prop}
    {m : Mem 64} (h : Env.InductiveWp6.mRecWr self i off v k1 m)
    (himp : ∀ m', k1 m' → k2 m') :
    Env.InductiveWp6.mRecWr self i off v k2 m :=
  wp6_mRd64_lift h fun _ _ h1 => wp6_mWr64_lift h1 himp

/-! ## 2. Exact Parameterized `lkIndPreK` Unwrap & Enter Lemmas (`k ≤ 39`) -/

/-- Unwrap `"lean__add_inductive_fn__whnf"` (step `16`) from `lkIndPreK k` (`16 < k`). -/
theorem lkIndPreK_unwrap_whnf {k : Nat} (hlt : 16 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 17).any
      fun g => g.name == "lean__add_inductive_fn__whnf") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st t : BitVec 64} {m : Mem 64} {Q : Post tyExpE} {X : XPost}
    (h : lkIndPreK k Γext Ψ ro "lean__add_inductive_fn__whnf" ty3 tyExpE (rt, st, t, ()) m Q X) :
    ∃ Q' : Post tyExpE,
      lkIndTcExpr5Spec (Ψ ro) 0#64 14#32 (rt, st, t, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp := list_take_split_at_c7 (lkIndSteps (Ψ ro)) hlt (by rw [lkIndSteps_len_c7]; omega)
  have hg : (lkIndSteps (Ψ ro))[16]'(by rw [lkIndSteps_len_c7]; omega) =
      ⟨lean__add_inductive_fn__whnf, fun _ => lkIndTcExpr5Spec (Ψ ro) 0#64 14#32⟩ := rfl
  rw [hg] at hsp; dsimp only [lkIndPreK] at h; rw [hsp] at h
  exact envFold_extract_i_c7
    (by rw [lkIndSteps_drop_take_names_c7]; exact list_not_mem_of_any_false_c7 hni) h

/-- Enter `"lean__add_inductive_fn__whnf"` (step `16`) into `lkIndPreK k` (`16 < k`). -/
theorem lkIndPreK_enter_whnf {k : Nat} (hlt : 16 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 17).any
      fun g => g.name == "lean__add_inductive_fn__whnf") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st t : BitVec 64} {m : Mem 64} {Q : Post tyExpE} {X : XPost}
    (h : lkIndTcExpr5Spec (Ψ ro) 0#64 14#32 (rt, st, t, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK k Γext Ψ ro "lean__add_inductive_fn__whnf" ty3 tyExpE (rt, st, t, ()) m Q X := by
  have hsp := list_take_split_at_c7 (lkIndSteps (Ψ ro)) hlt (by rw [lkIndSteps_len_c7]; omega)
  have hg : (lkIndSteps (Ψ ro))[16]'(by rw [lkIndSteps_len_c7]; omega) =
      ⟨lean__add_inductive_fn__whnf, fun _ => lkIndTcExpr5Spec (Ψ ro) 0#64 14#32⟩ := rfl
  rw [hg] at hsp; dsimp only [lkIndPreK]; rw [hsp]
  exact envFold_enter_i_c7
    (by rw [lkIndSteps_drop_take_names_c7]; exact list_not_mem_of_any_false_c7 hni) h

/-- Unwrap `"lean__add_inductive_fn__infer_type"` (step `17`) from `lkIndPreK k` (`17 < k`). -/
theorem lkIndPreK_unwrap_infer_type {k : Nat} (hlt : 17 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 18).any
      fun g => g.name == "lean__add_inductive_fn__infer_type") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st t : BitVec 64} {m : Mem 64} {Q : Post tyExpE} {X : XPost}
    (h : lkIndPreK k Γext Ψ ro "lean__add_inductive_fn__infer_type" ty3 tyExpE
      (rt, st, t, ()) m Q X) :
    ∃ Q' : Post tyExpE,
      lkIndTcExpr5Spec (Ψ ro) 8#64 14#32 (rt, st, t, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp := list_take_split_at_c7 (lkIndSteps (Ψ ro)) hlt (by rw [lkIndSteps_len_c7]; omega)
  have hg : (lkIndSteps (Ψ ro))[17]'(by rw [lkIndSteps_len_c7]; omega) =
      ⟨lean__add_inductive_fn__infer_type, fun _ => lkIndTcExpr5Spec (Ψ ro) 8#64 14#32⟩ := rfl
  rw [hg] at hsp; dsimp only [lkIndPreK] at h; rw [hsp] at h
  exact envFold_extract_i_c7
    (by rw [lkIndSteps_drop_take_names_c7]; exact list_not_mem_of_any_false_c7 hni) h

/-- Enter `"lean__add_inductive_fn__infer_type"` (step `17`) into `lkIndPreK k` (`17 < k`). -/
theorem lkIndPreK_enter_infer_type {k : Nat} (hlt : 17 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 18).any
      fun g => g.name == "lean__add_inductive_fn__infer_type") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st t : BitVec 64} {m : Mem 64} {Q : Post tyExpE} {X : XPost}
    (h : lkIndTcExpr5Spec (Ψ ro) 8#64 14#32 (rt, st, t, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK k Γext Ψ ro "lean__add_inductive_fn__infer_type" ty3 tyExpE
      (rt, st, t, ()) m Q X := by
  have hsp := list_take_split_at_c7 (lkIndSteps (Ψ ro)) hlt (by rw [lkIndSteps_len_c7]; omega)
  have hg : (lkIndSteps (Ψ ro))[17]'(by rw [lkIndSteps_len_c7]; omega) =
      ⟨lean__add_inductive_fn__infer_type, fun _ => lkIndTcExpr5Spec (Ψ ro) 8#64 14#32⟩ := rfl
  rw [hg] at hsp; dsimp only [lkIndPreK]; rw [hsp]
  exact envFold_enter_i_c7
    (by rw [lkIndSteps_drop_take_names_c7]; exact list_not_mem_of_any_false_c7 hni) h

/-- Unwrap `"lean__add_inductive_fn__tc_check"` (step `18`) from `lkIndPreK k` (`18 < k`). -/
theorem lkIndPreK_unwrap_tc_check {k : Nat} (hlt : 18 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 19).any
      fun g => g.name == "lean__add_inductive_fn__tc_check") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st t lps : BitVec 64} {m : Mem 64} {Q : Post tyExpE} {X : XPost}
    (h : lkIndPreK k Γext Ψ ro "lean__add_inductive_fn__tc_check" ty4 tyExpE
      (rt, st, t, lps, ()) m Q X) :
    ∃ Q' : Post tyExpE,
      lkIndTcCheckSpec (Ψ ro) (rt, st, t, lps, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp := list_take_split_at_c7 (lkIndSteps (Ψ ro)) hlt (by rw [lkIndSteps_len_c7]; omega)
  have hg : (lkIndSteps (Ψ ro))[18]'(by rw [lkIndSteps_len_c7]; omega) =
      ⟨lean__add_inductive_fn__tc_check, fun _ => lkIndTcCheckSpec (Ψ ro)⟩ := rfl
  rw [hg] at hsp; dsimp only [lkIndPreK] at h; rw [hsp] at h
  exact envFold_extract_i_c7
    (by rw [lkIndSteps_drop_take_names_c7]; exact list_not_mem_of_any_false_c7 hni) h

/-- Enter `"lean__add_inductive_fn__tc_check"` (step `18`) into `lkIndPreK k` (`18 < k`). -/
theorem lkIndPreK_enter_tc_check {k : Nat} (hlt : 18 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 19).any
      fun g => g.name == "lean__add_inductive_fn__tc_check") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st t lps : BitVec 64} {m : Mem 64} {Q : Post tyExpE} {X : XPost}
    (h : lkIndTcCheckSpec (Ψ ro) (rt, st, t, lps, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK k Γext Ψ ro "lean__add_inductive_fn__tc_check" ty4 tyExpE
      (rt, st, t, lps, ()) m Q X := by
  have hsp := list_take_split_at_c7 (lkIndSteps (Ψ ro)) hlt (by rw [lkIndSteps_len_c7]; omega)
  have hg : (lkIndSteps (Ψ ro))[18]'(by rw [lkIndSteps_len_c7]; omega) =
      ⟨lean__add_inductive_fn__tc_check, fun _ => lkIndTcCheckSpec (Ψ ro)⟩ := rfl
  rw [hg] at hsp; dsimp only [lkIndPreK]; rw [hsp]
  exact envFold_enter_i_c7
    (by rw [lkIndSteps_drop_take_names_c7]; exact list_not_mem_of_any_false_c7 hni) h

/-- Unwrap `"lean__add_inductive_fn__ensure_sort"` (step `19`) from `lkIndPreK k` (`19 < k`). -/
theorem lkIndPreK_unwrap_ensure_sort {k : Nat} (hlt : 19 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 20).any
      fun g => g.name == "lean__add_inductive_fn__ensure_sort") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st t : BitVec 64} {m : Mem 64} {Q : Post tyExpE} {X : XPost}
    (h : lkIndPreK k Γext Ψ ro "lean__add_inductive_fn__ensure_sort" ty3 tyExpE
      (rt, st, t, ()) m Q X) :
    ∃ Q' : Post tyExpE,
      lkIndTcExpr5Spec (Ψ ro) 24#64 9#32 (rt, st, t, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp := list_take_split_at_c7 (lkIndSteps (Ψ ro)) hlt (by rw [lkIndSteps_len_c7]; omega)
  have hg : (lkIndSteps (Ψ ro))[19]'(by rw [lkIndSteps_len_c7]; omega) =
      ⟨lean__add_inductive_fn__ensure_sort, fun _ => lkIndTcExpr5Spec (Ψ ro) 24#64 9#32⟩ := rfl
  rw [hg] at hsp; dsimp only [lkIndPreK] at h; rw [hsp] at h
  exact envFold_extract_i_c7
    (by rw [lkIndSteps_drop_take_names_c7]; exact list_not_mem_of_any_false_c7 hni) h

/-- Enter `"lean__add_inductive_fn__ensure_sort"` (step `19`) into `lkIndPreK k` (`19 < k`). -/
theorem lkIndPreK_enter_ensure_sort {k : Nat} (hlt : 19 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 20).any
      fun g => g.name == "lean__add_inductive_fn__ensure_sort") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st t : BitVec 64} {m : Mem 64} {Q : Post tyExpE} {X : XPost}
    (h : lkIndTcExpr5Spec (Ψ ro) 24#64 9#32 (rt, st, t, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK k Γext Ψ ro "lean__add_inductive_fn__ensure_sort" ty3 tyExpE
      (rt, st, t, ()) m Q X := by
  have hsp := list_take_split_at_c7 (lkIndSteps (Ψ ro)) hlt (by rw [lkIndSteps_len_c7]; omega)
  have hg : (lkIndSteps (Ψ ro))[19]'(by rw [lkIndSteps_len_c7]; omega) =
      ⟨lean__add_inductive_fn__ensure_sort, fun _ => lkIndTcExpr5Spec (Ψ ro) 24#64 9#32⟩ := rfl
  rw [hg] at hsp; dsimp only [lkIndPreK]; rw [hsp]
  exact envFold_enter_i_c7
    (by rw [lkIndSteps_drop_take_names_c7]; exact list_not_mem_of_any_false_c7 hni) h

/-- Unwrap `"lean__add_inductive_fn__ensure_type"` (step `20`) from `lkIndPreK k` (`20 < k`). -/
theorem lkIndPreK_unwrap_ensure_type {k : Nat} (hlt : 20 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 21).any
      fun g => g.name == "lean__add_inductive_fn__ensure_type") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st t : BitVec 64} {m : Mem 64} {Q : Post tyExpE} {X : XPost}
    (h : lkIndPreK k Γext Ψ ro "lean__add_inductive_fn__ensure_type" ty3 tyExpE
      (rt, st, t, ()) m Q X) :
    ∃ Q' : Post tyExpE,
      lkIndTcExpr5Spec (Ψ ro) 32#64 9#32 (rt, st, t, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp := list_take_split_at_c7 (lkIndSteps (Ψ ro)) hlt (by rw [lkIndSteps_len_c7]; omega)
  have hg : (lkIndSteps (Ψ ro))[20]'(by rw [lkIndSteps_len_c7]; omega) =
      ⟨lean__add_inductive_fn__ensure_type, fun _ => lkIndTcExpr5Spec (Ψ ro) 32#64 9#32⟩ := rfl
  rw [hg] at hsp; dsimp only [lkIndPreK] at h; rw [hsp] at h
  exact envFold_extract_i_c7
    (by rw [lkIndSteps_drop_take_names_c7]; exact list_not_mem_of_any_false_c7 hni) h

/-- Enter `"lean__add_inductive_fn__ensure_type"` (step `20`) into `lkIndPreK k` (`20 < k`). -/
theorem lkIndPreK_enter_ensure_type {k : Nat} (hlt : 20 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 21).any
      fun g => g.name == "lean__add_inductive_fn__ensure_type") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st t : BitVec 64} {m : Mem 64} {Q : Post tyExpE} {X : XPost}
    (h : lkIndTcExpr5Spec (Ψ ro) 32#64 9#32 (rt, st, t, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK k Γext Ψ ro "lean__add_inductive_fn__ensure_type" ty3 tyExpE
      (rt, st, t, ()) m Q X := by
  have hsp := list_take_split_at_c7 (lkIndSteps (Ψ ro)) hlt (by rw [lkIndSteps_len_c7]; omega)
  have hg : (lkIndSteps (Ψ ro))[20]'(by rw [lkIndSteps_len_c7]; omega) =
      ⟨lean__add_inductive_fn__ensure_type, fun _ => lkIndTcExpr5Spec (Ψ ro) 32#64 9#32⟩ := rfl
  rw [hg] at hsp; dsimp only [lkIndPreK]; rw [hsp]
  exact envFold_enter_i_c7
    (by rw [lkIndSteps_drop_take_names_c7]; exact list_not_mem_of_any_false_c7 hni) h

/-- Unwrap `"lean__add_inductive_fn__is_def_eq"` (step `21`) from `lkIndPreK k` (`21 < k`). -/
theorem lkIndPreK_unwrap_is_def_eq {k : Nat} (hlt : 21 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 22).any
      fun g => g.name == "lean__add_inductive_fn__is_def_eq") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st a b : BitVec 64} {m : Mem 64} {Q : Post tyExpB} {X : XPost}
    (h : lkIndPreK k Γext Ψ ro "lean__add_inductive_fn__is_def_eq" ty4 tyExpB
      (rt, st, a, b, ()) m Q X) :
    ∃ Q' : Post tyExpB,
      lkIndTcIsDefEqSpec (Ψ ro) (rt, st, a, b, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp := list_take_split_at_c7 (lkIndSteps (Ψ ro)) hlt (by rw [lkIndSteps_len_c7]; omega)
  have hg : (lkIndSteps (Ψ ro))[21]'(by rw [lkIndSteps_len_c7]; omega) =
      ⟨lean__add_inductive_fn__is_def_eq, fun _ => lkIndTcIsDefEqSpec (Ψ ro)⟩ := rfl
  rw [hg] at hsp; dsimp only [lkIndPreK] at h; rw [hsp] at h
  exact envFold_extract_i_c7
    (by rw [lkIndSteps_drop_take_names_c7]; exact list_not_mem_of_any_false_c7 hni) h

/-- Enter `"lean__add_inductive_fn__is_def_eq"` (step `21`) into `lkIndPreK k` (`21 < k`). -/
theorem lkIndPreK_enter_is_def_eq {k : Nat} (hlt : 21 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 22).any
      fun g => g.name == "lean__add_inductive_fn__is_def_eq") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st a b : BitVec 64} {m : Mem 64} {Q : Post tyExpB} {X : XPost}
    (h : lkIndTcIsDefEqSpec (Ψ ro) (rt, st, a, b, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK k Γext Ψ ro "lean__add_inductive_fn__is_def_eq" ty4 tyExpB
      (rt, st, a, b, ()) m Q X := by
  have hsp := list_take_split_at_c7 (lkIndSteps (Ψ ro)) hlt (by rw [lkIndSteps_len_c7]; omega)
  have hg : (lkIndSteps (Ψ ro))[21]'(by rw [lkIndSteps_len_c7]; omega) =
      ⟨lean__add_inductive_fn__is_def_eq, fun _ => lkIndTcIsDefEqSpec (Ψ ro)⟩ := rfl
  rw [hg] at hsp; dsimp only [lkIndPreK]; rw [hsp]
  exact envFold_enter_i_c7
    (by rw [lkIndSteps_drop_take_names_c7]; exact list_not_mem_of_any_false_c7 hni) h

/-- Unwrap `"lean__add_inductive_fn__is_valid_ind_app_i"` (step `22`) from `lkIndPreK k`. -/
theorem lkIndPreK_unwrap_is_valid_ind_app_i {k : Nat} (hlt : 22 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 23).any
      fun g => g.name == "lean__add_inductive_fn__is_valid_ind_app_i") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st t idx : BitVec 64} {m : Mem 64} {Q : Post tyExpB} {X : XPost}
    (h : lkIndPreK k Γext Ψ ro "lean__add_inductive_fn__is_valid_ind_app_i" ty4 tyExpB
      (rt, st, t, idx, ()) m Q X) :
    ∃ Q' : Post tyExpB,
      lkAddIndIsValidIndAppISpec (lkIndPreK 22 Γext Ψ ro) (rt, st, t, idx, ()) m Q'
        (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp := list_take_split_at_c7 (lkIndSteps (Ψ ro)) hlt (by rw [lkIndSteps_len_c7]; omega)
  have hg : (lkIndSteps (Ψ ro))[22]'(by rw [lkIndSteps_len_c7]; omega) =
      ⟨lean__add_inductive_fn__is_valid_ind_app_i, lkAddIndIsValidIndAppISpec⟩ := rfl
  rw [hg] at hsp; dsimp only [lkIndPreK] at h; rw [hsp] at h
  exact envFold_extract_i_c7
    (by rw [lkIndSteps_drop_take_names_c7]; exact list_not_mem_of_any_false_c7 hni) h

/-- Enter `"lean__add_inductive_fn__is_valid_ind_app_i"` (step `22`) into `lkIndPreK k`. -/
theorem lkIndPreK_enter_is_valid_ind_app_i {k : Nat} (hlt : 22 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 23).any
      fun g => g.name == "lean__add_inductive_fn__is_valid_ind_app_i") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st t idx : BitVec 64} {m : Mem 64} {Q : Post tyExpB} {X : XPost}
    (h : lkAddIndIsValidIndAppISpec (lkIndPreK 22 Γext Ψ ro) (rt, st, t, idx, ()) m Q
      (fun _ _ _ _ => False)) :
    lkIndPreK k Γext Ψ ro "lean__add_inductive_fn__is_valid_ind_app_i" ty4 tyExpB
      (rt, st, t, idx, ()) m Q X := by
  have hsp := list_take_split_at_c7 (lkIndSteps (Ψ ro)) hlt (by rw [lkIndSteps_len_c7]; omega)
  have hg : (lkIndSteps (Ψ ro))[22]'(by rw [lkIndSteps_len_c7]; omega) =
      ⟨lean__add_inductive_fn__is_valid_ind_app_i, lkAddIndIsValidIndAppISpec⟩ := rfl
  rw [hg] at hsp; dsimp only [lkIndPreK]; rw [hsp]
  exact envFold_enter_i_c7
    (by rw [lkIndSteps_drop_take_names_c7]; exact list_not_mem_of_any_false_c7 hni) h

/-- Unwrap `"lean__add_inductive_fn__get_I_indices"` (step `26`) from `lkIndPreK k` (`26 < k`). -/
theorem lkIndPreK_unwrap_get_I_indices {k : Nat} (hlt : 26 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 27).any
      fun g => g.name == "lean__add_inductive_fn__get_I_indices") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st t outIdx : BitVec 64} {m : Mem 64} {Q : Post tyExpE} {X : XPost}
    (h : lkIndPreK k Γext Ψ ro "lean__add_inductive_fn__get_I_indices" ty4 tyExpE
      (rt, st, t, outIdx, ()) m Q X) :
    ∃ Q' : Post tyExpE,
      lkAddIndGetIIndicesSpec (lkIndPreK 26 Γext Ψ ro) (rt, st, t, outIdx, ()) m Q'
        (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp := list_take_split_at_c7 (lkIndSteps (Ψ ro)) hlt (by rw [lkIndSteps_len_c7]; omega)
  have hg : (lkIndSteps (Ψ ro))[26]'(by rw [lkIndSteps_len_c7]; omega) =
      ⟨lean__add_inductive_fn__get_I_indices, lkAddIndGetIIndicesSpec⟩ := rfl
  rw [hg] at hsp; dsimp only [lkIndPreK] at h; rw [hsp] at h
  exact envFold_extract_i_c7
    (by rw [lkIndSteps_drop_take_names_c7]; exact list_not_mem_of_any_false_c7 hni) h

/-- Enter `"lean__add_inductive_fn__get_I_indices"` (step `26`) into `lkIndPreK k` (`26 < k`). -/
theorem lkIndPreK_enter_get_I_indices {k : Nat} (hlt : 26 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 27).any
      fun g => g.name == "lean__add_inductive_fn__get_I_indices") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st t outIdx : BitVec 64} {m : Mem 64} {Q : Post tyExpE} {X : XPost}
    (h : lkAddIndGetIIndicesSpec (lkIndPreK 26 Γext Ψ ro) (rt, st, t, outIdx, ()) m Q
      (fun _ _ _ _ => False)) :
    lkIndPreK k Γext Ψ ro "lean__add_inductive_fn__get_I_indices" ty4 tyExpE
      (rt, st, t, outIdx, ()) m Q X := by
  have hsp := list_take_split_at_c7 (lkIndSteps (Ψ ro)) hlt (by rw [lkIndSteps_len_c7]; omega)
  have hg : (lkIndSteps (Ψ ro))[26]'(by rw [lkIndSteps_len_c7]; omega) =
      ⟨lean__add_inductive_fn__get_I_indices, lkAddIndGetIIndicesSpec⟩ := rfl
  rw [hg] at hsp; dsimp only [lkIndPreK]; rw [hsp]
  exact envFold_enter_i_c7
    (by rw [lkIndSteps_drop_take_names_c7]; exact list_not_mem_of_any_false_c7 hni) h

/-- Unwrap `"lean__add_inductive_fn__is_rec_argument"` (step `27`) from `lkIndPreK k`. -/
theorem lkIndPreK_unwrap_is_rec_argument {k : Nat} (hlt : 27 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 28).any
      fun g => g.name == "lean__add_inductive_fn__is_rec_argument") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st t : BitVec 64} {m : Mem 64} {Q : Post tyExpOE} {X : XPost}
    (h : lkIndPreK k Γext Ψ ro "lean__add_inductive_fn__is_rec_argument" ty3 tyExpOE
      (rt, st, t, ()) m Q X) :
    ∃ Q' : Post tyExpOE,
      lkAddIndIsRecArgSpec (lkIndPreK 27 Γext Ψ ro) (rt, st, t, ()) m Q'
        (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp := list_take_split_at_c7 (lkIndSteps (Ψ ro)) hlt (by rw [lkIndSteps_len_c7]; omega)
  have hg : (lkIndSteps (Ψ ro))[27]'(by rw [lkIndSteps_len_c7]; omega) =
      ⟨lean__add_inductive_fn__is_rec_argument, lkAddIndIsRecArgSpec⟩ := rfl
  rw [hg] at hsp; dsimp only [lkIndPreK] at h; rw [hsp] at h
  exact envFold_extract_i_c7
    (by rw [lkIndSteps_drop_take_names_c7]; exact list_not_mem_of_any_false_c7 hni) h

/-- Enter `"lean__add_inductive_fn__is_rec_argument"` (step `27`) into `lkIndPreK k`. -/
theorem lkIndPreK_enter_is_rec_argument {k : Nat} (hlt : 27 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 28).any
      fun g => g.name == "lean__add_inductive_fn__is_rec_argument") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st t : BitVec 64} {m : Mem 64} {Q : Post tyExpOE} {X : XPost}
    (h : lkAddIndIsRecArgSpec (lkIndPreK 27 Γext Ψ ro) (rt, st, t, ()) m Q
      (fun _ _ _ _ => False)) :
    lkIndPreK k Γext Ψ ro "lean__add_inductive_fn__is_rec_argument" ty3 tyExpOE
      (rt, st, t, ()) m Q X := by
  have hsp := list_take_split_at_c7 (lkIndSteps (Ψ ro)) hlt (by rw [lkIndSteps_len_c7]; omega)
  have hg : (lkIndSteps (Ψ ro))[27]'(by rw [lkIndSteps_len_c7]; omega) =
      ⟨lean__add_inductive_fn__is_rec_argument, lkAddIndIsRecArgSpec⟩ := rfl
  rw [hg] at hsp; dsimp only [lkIndPreK]; rw [hsp]
  exact envFold_enter_i_c7
    (by rw [lkIndSteps_drop_take_names_c7]; exact list_not_mem_of_any_false_c7 hni) h

/-- Unwrap `"lean__add_inductive_fn__collect_Cs"` from `lkIndPreK k` (`k ≤ 39`). -/
theorem lkIndPreK_unwrap_collect_Cs {k : Nat}
    (hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any
      fun g => g.name == "lean__add_inductive_fn__collect_Cs") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st csDst : BitVec 64} {m : Mem 64} {Q : Post tyExpV}
    (h : lkIndPreK k Γext Ψ ro "lean__add_inductive_fn__collect_Cs" ty3 tyExpV
      (rt, st, csDst, ()) m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post tyExpV,
      lkAddIndCollectCsSpec (rt, st, csDst, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndPreK_unwrap_w4_loops
    (e := ⟨"lean__add_inductive_fn__collect_Cs", ty3, tyExpV, lkAddIndCollectCsSpec, false⟩)
    hniK hniOwn_collect_Cs_c7 hInW4_collect_Cs_c7 mem_collect_Cs_w4_c7 h

/-- Enter `"lean__add_inductive_fn__collect_Cs"` into `lkIndPreK k` (`k ≤ 39`). -/
theorem lkIndPreK_enter_collect_Cs {k : Nat}
    (hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any
      fun g => g.name == "lean__add_inductive_fn__collect_Cs") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st csDst : BitVec 64} {m : Mem 64} {Q : Post tyExpV} {X : XPost}
    (h : lkAddIndCollectCsSpec (rt, st, csDst, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK k Γext Ψ ro "lean__add_inductive_fn__collect_Cs" ty3 tyExpV
      (rt, st, csDst, ()) m Q X :=
  lkIndPreK_enter_w4_loops
    (e := ⟨"lean__add_inductive_fn__collect_Cs", ty3, tyExpV, lkAddIndCollectCsSpec, false⟩)
    hniK hniOwn_collect_Cs_c7 hInW4_collect_Cs_c7 mem_collect_Cs_w4_c7 h

/-- Unwrap `"lean__add_inductive_fn__collect_minor_premises"` from `lkIndPreK k` (`k ≤ 39`). -/
theorem lkIndPreK_unwrap_collect_minors {k : Nat}
    (hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any
      fun g => g.name == "lean__add_inductive_fn__collect_minor_premises") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st msDst : BitVec 64} {m : Mem 64} {Q : Post tyExpV}
    (h : lkIndPreK k Γext Ψ ro "lean__add_inductive_fn__collect_minor_premises" ty3 tyExpV
      (rt, st, msDst, ()) m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post tyExpV,
      lkAddIndCollectMinorsSpec (rt, st, msDst, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndPreK_unwrap_w4_loops
    (e := ⟨"lean__add_inductive_fn__collect_minor_premises", ty3, tyExpV,
      lkAddIndCollectMinorsSpec, false⟩)
    hniK hniOwn_collect_minors_c7 hInW4_collect_minors_c7 mem_collect_minors_w4_c7 h

/-- Enter `"lean__add_inductive_fn__collect_minor_premises"` into `lkIndPreK k` (`k ≤ 39`). -/
theorem lkIndPreK_enter_collect_minors {k : Nat}
    (hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any
      fun g => g.name == "lean__add_inductive_fn__collect_minor_premises") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st msDst : BitVec 64} {m : Mem 64} {Q : Post tyExpV} {X : XPost}
    (h : lkAddIndCollectMinorsSpec (rt, st, msDst, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK k Γext Ψ ro "lean__add_inductive_fn__collect_minor_premises" ty3 tyExpV
      (rt, st, msDst, ()) m Q X :=
  lkIndPreK_enter_w4_loops
    (e := ⟨"lean__add_inductive_fn__collect_minor_premises", ty3, tyExpV,
      lkAddIndCollectMinorsSpec, false⟩)
    hniK hniOwn_collect_minors_c7 hInW4_collect_minors_c7 mem_collect_minors_w4_c7 h

/-! ## 3. Unconditional `ok = false → err ≠ 0#32` Error Soundness on Core Inner Callees -/

/-- Unconditional error-code soundness for `lkIndTcExpr5Spec Ψ off errCode` (`errCode ≠ 0#32`). -/
theorem lkIndTcExpr5Spec_err_ne_zero {Ψ : CodeSpecEnv} (hΨm : CodeSpecMono Ψ)
    {off : BitVec 64} {errCode : BitVec 32} (herr : errCode ≠ 0#32)
    {xs : Tup Val ty3} {m : Mem 64} {Q : Post tyExpE}
    (h : lkIndTcExpr5Spec Ψ off errCode xs m Q (fun _ _ _ _ => False)) :
    lkIndTcExpr5Spec Ψ off errCode xs m
      (fun (ok, v, err, ()) m' => Q (ok, v, err, ()) m' ∧ (ok = false → err ≠ 0#32))
      (fun _ _ _ _ => False) := by
  rcases xs with ⟨rt, st, t, ⟨⟩⟩
  rcases h with ⟨ops, fnPtr, tcCtx, env, safety, R, hm, hCall⟩
  refine ⟨ops, fnPtr, tcCtx, env, safety, R, hm,
    hΨm fnPtr _ _ _ m _ _ hCall ?_⟩
  rintro ⟨r, ⟨⟩⟩ m1 hq; dsimp only at hq ⊢
  by_cases hr : r = 0#64
  · rw [ite_eq_left hr] at hq ⊢; exact ⟨hq, fun _ => herr⟩
  · rw [ite_eq_right hr] at hq ⊢; exact ⟨hq, fun hf => by cases hf⟩

/-- Unconditional error-code soundness for `lkIndTcCheckSpec Ψ` (`err = 14#32 ≠ 0#32`). -/
theorem lkIndTcCheckSpec_err_ne_zero {Ψ : CodeSpecEnv} (hΨm : CodeSpecMono Ψ)
    {xs : Tup Val ty4} {m : Mem 64} {Q : Post tyExpE}
    (h : lkIndTcCheckSpec Ψ xs m Q (fun _ _ _ _ => False)) :
    lkIndTcCheckSpec Ψ xs m
      (fun (ok, v, err, ()) m' => Q (ok, v, err, ()) m' ∧ (ok = false → err ≠ 0#32))
      (fun _ _ _ _ => False) := by
  rcases xs with ⟨rt, st, t, lps, ⟨⟩⟩
  rcases h with ⟨ops, fnPtr, tcCtx, env, safety, R, hm, hCall⟩
  refine ⟨ops, fnPtr, tcCtx, env, safety, R, hm,
    hΨm fnPtr _ _ _ m _ _ hCall ?_⟩
  rintro ⟨r, ⟨⟩⟩ m1 hq; dsimp only at hq ⊢
  by_cases hr : r = 0#64
  · rw [ite_eq_left hr] at hq ⊢; exact ⟨hq, fun _ => by decide⟩
  · rw [ite_eq_right hr] at hq ⊢; exact ⟨hq, fun hf => by cases hf⟩

/-- Unconditional error-code soundness for `lkIndTcIsDefEqSpec Ψ` (`err = 14#32 ≠ 0#32`). -/
theorem lkIndTcIsDefEqSpec_err_ne_zero {Ψ : CodeSpecEnv} (hΨm : CodeSpecMono Ψ)
    {xs : Tup Val ty4} {m : Mem 64} {Q : Post tyExpB}
    (h : lkIndTcIsDefEqSpec Ψ xs m Q (fun _ _ _ _ => False)) :
    lkIndTcIsDefEqSpec Ψ xs m
      (fun (ok, b, err, ()) m' => Q (ok, b, err, ()) m' ∧ (ok = false → err ≠ 0#32))
      (fun _ _ _ _ => False) := by
  rcases xs with ⟨rt, st, a, b, ⟨⟩⟩
  rcases h with ⟨ops, fnPtr, tcCtx, env, safety, R, hm, hCall⟩
  refine ⟨ops, fnPtr, tcCtx, env, safety, R, hm,
    hΨm fnPtr _ _ _ m _ _ hCall ?_⟩
  rintro ⟨r, ⟨⟩⟩ m1 hq; dsimp only at hq ⊢
  by_cases hr : r = 2#32
  · rw [ite_eq_left hr] at hq ⊢; exact ⟨hq, fun _ => by decide⟩
  · rw [ite_eq_right hr] at hq ⊢; exact ⟨hq, fun hf => by cases hf⟩

/-- Unconditional error-code soundness for `lkAddIndAddConstTrackedSpec` (`err ∈ {1, 4} ≠ 0`). -/
theorem lkAddIndAddConstTrackedSpec_err_ne_zero {S_add : Spec ty4 [i32]} (hM : SpecMono S_add)
    {xs : Tup Val ty4} {m : Mem 64} {Q : Post tyExpV}
    (h : lkAddIndAddConstTrackedSpec S_add xs m Q (fun _ _ _ _ => False)) :
    lkAddIndAddConstTrackedSpec S_add xs m
      (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32))
      (fun _ _ _ _ => False) := by
  rcases xs with ⟨rt, st, ci, nm, ⟨⟩⟩
  rcases h with ⟨pool, env, R0, hm0, hAdd⟩
  refine ⟨pool, env, R0, hm0, lkCps_mono hM hAdd fun ⟨rc, ⟨⟩⟩ m1 h1 => ?_⟩
  dsimp only at h1 ⊢
  by_cases h2 : rc = 2#32
  · rw [ite_eq_left h2] at h1 ⊢; exact ⟨h1, fun _ => by decide⟩
  · rw [ite_eq_right h2] at h1 ⊢
    by_cases h0 : rc ≠ 0#32
    · rw [ite_eq_left h0] at h1 ⊢; exact ⟨h1, fun _ => by decide⟩
    · rw [ite_eq_right h0] at h1 ⊢
      exact lkCps_mono lkIndObjVecPushBorrowedSpec_mono_c7 h1 fun ⟨ok, ⟨⟩⟩ m2 h2' => by
        dsimp only at h2' ⊢
        by_cases hok0 : ok = 0#32
        · rw [ite_eq_left hok0] at h2' ⊢
          rcases h2' with ⟨p2, e2, R2, hm2, hEr⟩
          exact ⟨p2, e2, R2, hm2, lkCps_mono lkEnvEraseCoreSpec_mono hEr
            fun _ _ h3 => ⟨h3, fun _ => by decide⟩⟩
        · rw [ite_eq_right hok0] at h2' ⊢; exact ⟨h2', fun hf => by cases hf⟩

/-- Unconditional error-code soundness for `lkAddIndIsRecSpec` (`err = 1#32 ≠ 0#32`). -/
theorem lkAddIndIsRecSpec_err_ne_zero {S_hasOcc : Spec ty2 [i32]} (hM : SpecMono S_hasOcc)
    {xs : Tup Val ty2} {m : Mem 64} {Q : Post tyExpB}
    (h : lkAddIndIsRecSpec S_hasOcc xs m Q (fun _ _ _ _ => False)) :
    lkAddIndIsRecSpec S_hasOcc xs m
      (fun (ok, b, err, ()) m' => Q (ok, b, err, ()) m' ∧ (ok = false → err ≠ 0#32))
      (fun _ _ _ _ => False) := by
  rcases xs with ⟨rt, st, ⟨⟩⟩
  rcases h with ⟨indData, indSz, its, hlen, hfit, hOut⟩
  exact ⟨indData, indSz, its, hlen, hfit, lkIsRecOuterLoop_err_c7 hM its m Q hOut⟩

/-- Unconditional error-code soundness for `lkAddIndDeclareAxiomsSpec` (`err ∈ {1, 4} ≠ 0`). -/
theorem lkAddIndDeclareAxiomsSpec_err_ne_zero {Γc : Env} {xs : Tup Val ty3} {m : Mem 64}
    {Q : Post tyExpV} (h : lkAddIndDeclareAxiomsSpec Γc xs m Q (fun _ _ _ _ => False)) :
    lkAddIndDeclareAxiomsSpec Γc xs m
      (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32))
      (fun _ _ _ _ => False) := by
  rcases xs with ⟨rt, st, axNames, ⟨⟩⟩
  rcases h with ⟨n, hL⟩
  refine ⟨n, ?_⟩
  let Q' : Post tyExpV := fun (ok, err, ()) m' =>
    Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32)
  have hLoop : ∀ (k : Nat) (idx : BitVec 64) (m0 : Mem 64),
      lkDeclIndAsAxiomsLoop Γc rt st axNames Q k idx m0 →
      lkDeclIndAsAxiomsLoop Γc rt st axNames Q' k idx m0 := by
    intro k; induction k with
    | zero => intro _ _ h0; exact wp5_mGuard64_lift h0 fun _ hq => ⟨hq, fun hf => by cases hf⟩
    | succ k ih =>
      intro idx m0 h0
      refine wp5_mGuard64_lift h0 fun _ h1 => wp5_mRd_lift h1 fun _ _ h2 =>
        wp5_mRd_lift h2 fun _ _ h3 => wp5_cCall1_mono (b := i64) h3 fun _ _ h4 =>
        wp5_cCall1_mono (b := i64) h4 fun _ _ h5 => wp5_mRd_lift h5 fun _ _ h6 =>
        wp5_mRd_lift h6 fun _ _ h7 => wp5_cCall1_mono (b := i32) h7 fun cont _ h8 => ?_
      by_cases hc : cont ≠ 0#32
      · rw [ite_eq_left hc] at h8 ⊢; exact ⟨h8, fun _ => by decide⟩
      · rw [ite_eq_right hc] at h8 ⊢
        refine wp5_mRd_lift h8 fun _ _ h9 => wp5_cInc_mono h9 fun _ h10 =>
          wp5_cInc_mono h10 fun _ h11 => wp5_mRd_lift h11 fun _ _ h12 =>
          wp5_cInc_mono h12 fun _ h13 => wp5_cCall1_mono (b := i64) h13 fun cval _ h14 => ?_
        by_cases hcv : cval = 0#64
        · rw [ite_eq_left hcv] at h14 ⊢; exact ⟨h14, fun _ => by decide⟩
        · rw [ite_eq_right hcv] at h14 ⊢
          refine wp5_mRd32_lift h14 fun _ _ h15 =>
            wp5_cCall1_mono (b := i64) h15 fun aval _ h16 => ?_
          by_cases hav : aval = 0#64
          · rw [ite_eq_left hav] at h16 ⊢
            exact wp5_cDec_mono h16 fun _ hq => ⟨hq, fun _ => by decide⟩
          · rw [ite_eq_right hav] at h16 ⊢
            refine wp5_cCall1_mono (b := i64) h16 fun ci _ h17 => ?_
            by_cases hci : ci = 0#64
            · rw [ite_eq_left hci] at h17 ⊢
              exact wp5_cDec_mono h17 fun _ h18 =>
                wp5_cDec_mono h18 fun _ hq => ⟨hq, fun _ => by decide⟩
            · rw [ite_eq_right hci] at h17 ⊢
              refine wp5_mRd_lift h17 fun _ _ h18 => wp5_mRd_lift h18 fun _ _ h19 =>
                wp5_cCall1_mono (b := i32) h19 fun arc _ h20 => ?_
              by_cases ha : arc ≠ 0#32
              · rw [ite_eq_left ha] at h20 ⊢
                exact wp5_cDec_mono h20 fun _ h21 => wp5_cDec_mono h21 fun _ h22 =>
                  wp5_cDec_mono h22 fun _ hq =>
                    ⟨hq, fun _ => by
                      by_cases h2 : arc = 2#32
                      · rw [ite_eq_left h2]; decide
                      · rw [ite_eq_right h2]; decide⟩
              · rw [ite_eq_right ha] at h20 ⊢
                refine wp5_cCall1_mono (b := i32) h20 fun okP _ h21 => ?_
                by_cases ho : okP = 0#32
                · rw [ite_eq_left ho] at h21 ⊢
                  exact wp5_mRd_lift h21 fun _ _ h22 => wp5_mRd_lift h22 fun _ _ h23 =>
                    wp5_cCall_mono h23 fun _ _ h24 => wp5_cDec_mono h24 fun _ h25 =>
                      wp5_cDec_mono h25 fun _ h26 => wp5_cDec_mono h26 fun _ hq =>
                        ⟨hq, fun _ => by decide⟩
                · rw [ite_eq_right ho] at h21 ⊢
                  exact wp5_cDec_mono h21 fun _ h22 => wp5_cDec_mono h22 fun _ h23 =>
                    wp5_cDec_mono h23 fun m8 h24 => ih (idx + 1#64) m8 h24
  exact hLoop n 0#64 m hL

/-- Unconditional error-code soundness for `lkAddIndCollectCsSpec` (`err = 1#32 ≠ 0#32`). -/
theorem lkAddIndCollectCsSpec_err_ne_zero {xs : Tup Val ty3} {m : Mem 64} {Q : Post tyExpV}
    (h : lkAddIndCollectCsSpec xs m Q (fun _ _ _ _ => False)) :
    lkAddIndCollectCsSpec xs m
      (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32))
      (fun _ _ _ _ => False) := by
  rcases xs with ⟨rt, st, csDst, ⟨⟩⟩
  rcases h with ⟨recPtr, recLen, infos, hlen, hfit, hCh⟩
  exact ⟨recPtr, recLen, infos, hlen, hfit, lkIndPushExpVoidList_err_c7 _ m Q hCh⟩

/-- Unconditional error-code soundness for `lkAddIndCollectMinorsSpec` (`err = 1#32 ≠ 0#32`). -/
theorem lkAddIndCollectMinorsSpec_err_ne_zero {xs : Tup Val ty3} {m : Mem 64} {Q : Post tyExpV}
    (h : lkAddIndCollectMinorsSpec xs m Q (fun _ _ _ _ => False)) :
    lkAddIndCollectMinorsSpec xs m
      (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32))
      (fun _ _ _ _ => False) := by
  rcases xs with ⟨rt, st, msDst, ⟨⟩⟩
  rcases h with ⟨recPtr, recLen, infos, minorLists, hl1, hl2, hfit, hbd, hCh⟩
  exact ⟨recPtr, recLen, infos, minorLists, hl1, hl2, hfit, hbd,
    lkAddIndCollectMinorsChain_err_c7 minorLists m Q hCh⟩

/-- Unconditional error-code soundness for `lkAddIndIsValidIndAppISpec` (`err = 1#32 ≠ 0#32`). -/
theorem lkAddIndIsValidIndAppISpec_err_ne_zero {Γc : Env} {xs : Tup Val ty4} {m : Mem 64}
    {Q : Post tyExpB} (h : lkAddIndIsValidIndAppISpec Γc xs m Q (fun _ _ _ _ => False)) :
    lkAddIndIsValidIndAppISpec Γc xs m
      (fun (ok, b, err, ()) m' => Q (ok, b, err, ()) m' ∧ (ok = false → err ≠ 0#32))
      (fun _ _ _ _ => False) := by
  rcases xs with ⟨rt, st, t, idx, ⟨⟩⟩
  let Q' : Post tyExpB := fun (ok, b, err, ()) m' =>
    Q (ok, b, err, ()) m' ∧ (ok = false → err ≠ 0#32)
  have hIdx : ∀ (args : BitVec 64) (n : Nat) (i : BitVec 64) (m0 : Mem 64),
      lkIsValidIndAppIdxLoop Γc rt st args Q n i m0 →
      lkIsValidIndAppIdxLoop Γc rt st args Q' n i m0 := by
    intro args n; induction n with
    | zero =>
      intro i m0 h0; exact wp5_mGuard64_lift h0 fun _ h1 =>
        wp5_cDelVec_mono h1 fun _ hq => ⟨hq, fun hf => by cases hf⟩
    | succ k ih =>
      intro i m0 h0; refine wp5_mGuard64_lift h0 fun _ h1 =>
        wp5_mRd_lift h1 fun _ _ h2 => wp5_mRd_lift h2 fun _ _ h3 =>
        wp5_cCall1_mono (b := i32) h3 fun ho m2 h4 => ?_
      by_cases h2 : ho = 2#32
      · rw [ite_eq_left h2] at h4 ⊢
        exact wp5_cDelVec_mono h4 fun _ hq => ⟨hq, fun _ => by decide⟩
      · rw [ite_eq_right h2] at h4 ⊢
        by_cases h0' : ho ≠ 0#32
        · rw [ite_eq_left h0'] at h4 ⊢
          exact wp5_cDelVec_mono h4 fun _ hq => ⟨hq, fun hf => by cases hf⟩
        · rw [ite_eq_right h0'] at h4 ⊢; exact ih (i + 1#64) m2 h4
  have hParam : ∀ (args : BitVec 64) (n : Nat) (i : BitVec 64) (m0 : Mem 64),
      lkIsValidIndAppParamLoop Γc rt st args Q n i m0 →
      lkIsValidIndAppParamLoop Γc rt st args Q' n i m0 := by
    intro args n; induction n with
    | zero =>
      intro i m0 h0; exact wp5_mGuard64_lift h0 fun _ h1 =>
        wp5_mFuel_lift h1 fun n2 hn2 => hIdx args n2 i m0 hn2
    | succ k ih =>
      intro i m0 h0; refine wp5_mGuard64_lift h0 fun _ h1 =>
        wp5_mRd_lift h1 fun _ _ h2 => wp5_mRd_lift h2 fun _ _ h3 =>
        wp5_mRd_lift h3 fun _ _ h4 => wp5_mRd_lift h4 fun _ _ h5 =>
        wp5_mRd_lift h5 fun _ _ h6 => wp5_cCall1_mono (b := i32) h6 fun peq m2 h7 => ?_
      by_cases h2 : peq = 2#32
      · rw [ite_eq_left h2] at h7 ⊢
        exact wp5_cDelVec_mono h7 fun _ hq => ⟨hq, fun _ => by decide⟩
      · rw [ite_eq_right h2] at h7 ⊢
        by_cases h0' : peq = 0#32
        · rw [ite_eq_left h0'] at h7 ⊢
          exact wp5_cDelVec_mono h7 fun _ hq => ⟨hq, fun hf => by cases hf⟩
        · rw [ite_eq_right h0'] at h7 ⊢; exact ih (i + 1#64) m2 h7
  dsimp only [lkAddIndIsValidIndAppISpec] at h ⊢
  refine wp5_cCall1_mono (b := i64) h fun args m0 h0 => ?_
  by_cases ha : args = 0#64
  · rw [ite_eq_left ha] at h0 ⊢; exact ⟨h0, fun _ => by decide⟩
  · rw [ite_eq_right ha] at h0 ⊢
    refine wp5_cCall1_mono (b := i64) h0 fun hd m1 h1 => ?_
    by_cases hhd : hd = 0#64
    · rw [ite_eq_left hhd] at h1 ⊢
      exact wp5_cDelVec_mono h1 fun _ hq => ⟨hq, fun _ => by decide⟩
    · rw [ite_eq_right hhd] at h1 ⊢
      refine wp5_mRd_lift h1 fun asz _ h2 => wp5_mRd_lift h2 fun np _ h3 =>
        wp5_mRd_lift h3 fun _ _ h4 => wp5_mRd_lift h4 fun ni _ h5 => ?_
      by_cases hsz : asz ≠ np + ni
      · rw [ite_eq_left hsz] at h5 ⊢
        exact wp5_cDelVec_mono h5 fun _ hq => ⟨hq, fun hf => by cases hf⟩
      · rw [ite_eq_right hsz] at h5 ⊢
        refine wp5_mRd_lift h5 fun _ _ h6 => wp5_mRd_lift h6 fun _ _ h7 =>
          wp5_mRd_lift h7 fun _ _ h8 => wp5_cCall1_mono (b := i32) h8 fun heq m3 h9 => ?_
        by_cases h2 : heq = 2#32
        · rw [ite_eq_left h2] at h9 ⊢
          exact wp5_cDelVec_mono h9 fun _ hq => ⟨hq, fun _ => by decide⟩
        · rw [ite_eq_right h2] at h9 ⊢
          by_cases h0' : heq = 0#32
          · rw [ite_eq_left h0'] at h9 ⊢
            exact wp5_cDelVec_mono h9 fun _ hq => ⟨hq, fun hf => by cases hf⟩
          · rw [ite_eq_right h0'] at h9 ⊢
            rcases h9 with ⟨n1, hn1⟩; exact ⟨n1, hParam args n1 0#64 m3 hn1⟩

/-- Unconditional error-code soundness for `lkAddIndGetIIndicesSpec` (`err ∈ {1, 13} ≠ 0`). -/
theorem lkAddIndGetIIndicesSpec_err_ne_zero {Γc : Env} {xs : Tup Val ty4} {m : Mem 64}
    {Q : Post tyExpE} (h : lkAddIndGetIIndicesSpec Γc xs m Q (fun _ _ _ _ => False)) :
    lkAddIndGetIIndicesSpec Γc xs m
      (fun (ok, v, err, ()) m' => Q (ok, v, err, ()) m' ∧ (ok = false → err ≠ 0#32))
      (fun _ _ _ _ => False) := by
  rcases xs with ⟨rt, st, t, outIdx, ⟨⟩⟩
  let Q' : Post tyExpE := fun (ok, v, err, ()) m' =>
    Q (ok, v, err, ()) m' ∧ (ok = false → err ≠ 0#32)
  have hLoop : ∀ (allArgs r : BitVec 64) (n : Nat) (i : BitVec 64) (m0 : Mem 64),
      lkGetIIndicesLoop Γc rt outIdx allArgs r Q n i m0 →
      lkGetIIndicesLoop Γc rt outIdx allArgs r Q' n i m0 := by
    intro allArgs r n; induction n with
    | zero =>
      intro i m0 h0; exact wp5_mGuard64_lift h0 fun _ h1 =>
        wp5_cDelVec_mono h1 fun _ hq => ⟨hq, fun hf => by cases hf⟩
    | succ k ih =>
      intro i m0 h0; refine wp5_mGuard64_lift h0 fun _ h1 =>
        wp5_mRd_lift h1 fun _ _ h2 => wp5_mRd_lift h2 fun _ _ h3 =>
        wp5_cCall1_mono (b := i32) h3 fun ok m2 h4 => ?_
      by_cases ho : ok = 0#32
      · rw [ite_eq_left ho] at h4 ⊢
        exact wp5_cDelVec_mono h4 fun _ hq => ⟨hq, fun _ => by decide⟩
      · rw [ite_eq_right ho] at h4 ⊢; exact ih (i + 1#64) m2 h4
  dsimp only [lkAddIndGetIIndicesSpec] at h ⊢
  refine wp5_cCall1_mono (b := i64) h fun r m0 h0 => ?_
  by_cases hr1 : r = 0xFFFFFFFFFFFFFFFF#64
  · rw [ite_eq_left hr1] at h0 ⊢; exact ⟨h0, fun _ => by decide⟩
  · rw [ite_eq_right hr1] at h0 ⊢
    by_cases hr2 : r = 0xFFFFFFFFFFFFFFFE#64
    · rw [ite_eq_left hr2] at h0 ⊢; exact ⟨h0, fun _ => by decide⟩
    · rw [ite_eq_right hr2] at h0 ⊢
      refine wp5_cCall1_mono (b := i64) h0 fun allArgs m1 h1 => ?_
      by_cases ha : allArgs = 0#64
      · rw [ite_eq_left ha] at h1 ⊢; exact ⟨h1, fun _ => by decide⟩
      · rw [ite_eq_right ha] at h1 ⊢
        refine wp5_cCall1_mono (b := i64) h1 fun hd m2 h2 => ?_
        by_cases hhd : hd = 0#64
        · rw [ite_eq_left hhd] at h2 ⊢
          exact wp5_cDelVec_mono h2 fun _ hq => ⟨hq, fun _ => by decide⟩
        · rw [ite_eq_right hhd] at h2 ⊢
          exact wp5_mRd_lift h2 fun np _ h3 =>
            wp5_mFuel_lift h3 fun n hn => hLoop allArgs r n np m2 hn

/-- `cCall`-level unconditional error soundness for `"lean__add_inductive_fn__whnf"` (`16 < k`). -/
theorem lkIndPreK_cCall_whnf_err {k : Nat} (hlt : 16 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 17).any
      fun g => g.name == "lean__add_inductive_fn__whnf") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} (hΨm : CodeSpecMono (Ψ ro))
    {rt st t : BitVec 64} {m : Mem 64} {Q : Post tyExpE}
    (h : Env.InductiveWp5.cCall (lkIndPreK k Γext Ψ ro) "lean__add_inductive_fn__whnf"
      ty3 tyExpE (rt, st, t, ()) Q m) :
    Env.InductiveWp5.cCall (lkIndPreK k Γext Ψ ro) "lean__add_inductive_fn__whnf"
      ty3 tyExpE (rt, st, t, ())
      (fun (ok, v, err, ()) m' => Q (ok, v, err, ()) m' ∧ (ok = false → err ≠ 0#32)) m := by
  rcases h with ⟨Q0, hc, hQ0⟩
  obtain ⟨Q1, hs, hQ1⟩ := lkIndPreK_unwrap_whnf hlt hni hc
  have hs' := lkIndTcExpr5Spec_err_ne_zero hΨm (by decide) hs
  exact ⟨_, lkIndPreK_enter_whnf hlt hni hs',
    fun ⟨_, _, _, ⟨⟩⟩ m' ⟨hq1, he⟩ => ⟨hQ0 _ _ (hQ1 _ _ hq1), he⟩⟩

/-- `InductiveWp6.cWhnf` error-code nonzero monotonicity in `lkIndPreK k` (`16 < k`). -/
theorem wp6_cWhnf_err {k : Nat} (hlt : 16 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 17).any
      fun g => g.name == "lean__add_inductive_fn__whnf") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} (hΨm : CodeSpecMono (Ψ ro))
    {rt st t : BitVec 64} {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : BitVec 64 → Mem 64 → Prop}
    {m : Mem 64} (h : Env.InductiveWp6.cWhnf (lkIndPreK k Γext Ψ ro) rt st t e1 k1 m)
    (he : ∀ e m', e ≠ 0#32 → e1 e m' → e2 e m') (hk : ∀ v m', k1 v m' → k2 v m') :
    Env.InductiveWp6.cWhnf (lkIndPreK k Γext Ψ ro) rt st t e2 k2 m := by
  rcases h with ⟨Q0, hc, hQ0⟩
  obtain ⟨Q1, hs, hQ1⟩ := lkIndPreK_unwrap_whnf hlt hni hc
  have hs' := lkIndTcExpr5Spec_err_ne_zero hΨm (by decide) hs
  refine ⟨_, lkIndPreK_enter_whnf hlt hni hs', fun ⟨ok, v, err, ⟨⟩⟩ m' ⟨hq1, herr⟩ => ?_⟩
  have h0 := hQ0 _ _ (hQ1 _ _ hq1)
  cases ok
  · simp only [↓reduceIte] at h0 ⊢; exact he err m' (herr rfl) h0
  · simp only [Bool.true_eq_false, ↓reduceIte] at h0 ⊢; exact hk v m' h0

/-- `InductiveWp6.cInfer` error-code nonzero monotonicity in `lkIndPreK k` (`17 < k`). -/
theorem wp6_cInfer_err {k : Nat} (hlt : 17 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 18).any
      fun g => g.name == "lean__add_inductive_fn__infer_type") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} (hΨm : CodeSpecMono (Ψ ro))
    {rt st t : BitVec 64} {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : BitVec 64 → Mem 64 → Prop}
    {m : Mem 64} (h : Env.InductiveWp6.cInfer (lkIndPreK k Γext Ψ ro) rt st t e1 k1 m)
    (he : ∀ e m', e ≠ 0#32 → e1 e m' → e2 e m') (hk : ∀ v m', k1 v m' → k2 v m') :
    Env.InductiveWp6.cInfer (lkIndPreK k Γext Ψ ro) rt st t e2 k2 m := by
  rcases h with ⟨Q0, hc, hQ0⟩
  obtain ⟨Q1, hs, hQ1⟩ := lkIndPreK_unwrap_infer_type hlt hni hc
  have hs' := lkIndTcExpr5Spec_err_ne_zero hΨm (by decide) hs
  refine ⟨_, lkIndPreK_enter_infer_type hlt hni hs', fun ⟨ok, v, err, ⟨⟩⟩ m' ⟨hq1, herr⟩ => ?_⟩
  have h0 := hQ0 _ _ (hQ1 _ _ hq1)
  cases ok
  · simp only [↓reduceIte] at h0 ⊢; exact he err m' (herr rfl) h0
  · simp only [Bool.true_eq_false, ↓reduceIte] at h0 ⊢; exact hk v m' h0

/-- `InductiveWp6.cTryE` error-code nonzero monotonicity for `"lean__add_inductive_fn__tc_check"`
in `lkIndPreK k` (`18 < k`). -/
theorem wp6_cTcCheck_err {k : Nat} (hlt : 18 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 19).any
      fun g => g.name == "lean__add_inductive_fn__tc_check") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} (hΨm : CodeSpecMono (Ψ ro))
    {rt st t lps : BitVec 64} {e1 e2 : BitVec 32 → Mem 64 → Prop}
    {k1 k2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.cTryE (lkIndPreK k Γext Ψ ro) "lean__add_inductive_fn__tc_check" ty4
      (rt, st, t, lps, ()) e1 k1 m)
    (he : ∀ e m', e ≠ 0#32 → e1 e m' → e2 e m') (hk : ∀ v m', k1 v m' → k2 v m') :
    Env.InductiveWp6.cTryE (lkIndPreK k Γext Ψ ro) "lean__add_inductive_fn__tc_check" ty4
      (rt, st, t, lps, ()) e2 k2 m := by
  rcases h with ⟨Q0, hc, hQ0⟩
  obtain ⟨Q1, hs, hQ1⟩ := lkIndPreK_unwrap_tc_check hlt hni hc
  have hs' := lkIndTcCheckSpec_err_ne_zero hΨm hs
  refine ⟨_, lkIndPreK_enter_tc_check hlt hni hs', fun ⟨ok, v, err, ⟨⟩⟩ m' ⟨hq1, herr⟩ => ?_⟩
  have h0 := hQ0 _ _ (hQ1 _ _ hq1)
  cases ok
  · simp only [↓reduceIte] at h0 ⊢; exact he err m' (herr rfl) h0
  · simp only [Bool.true_eq_false, ↓reduceIte] at h0 ⊢; exact hk v m' h0

/-- `InductiveWp6.cTryE` error-code nonzero monotonicity for
`"lean__add_inductive_fn__ensure_type"` in `lkIndPreK k` (`20 < k`). -/
theorem wp6_cEnsureType_err {k : Nat} (hlt : 20 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 21).any
      fun g => g.name == "lean__add_inductive_fn__ensure_type") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} (hΨm : CodeSpecMono (Ψ ro))
    {rt st t : BitVec 64} {e1 e2 : BitVec 32 → Mem 64 → Prop}
    {k1 k2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.cTryE (lkIndPreK k Γext Ψ ro) "lean__add_inductive_fn__ensure_type" ty3
      (rt, st, t, ()) e1 k1 m)
    (he : ∀ e m', e ≠ 0#32 → e1 e m' → e2 e m') (hk : ∀ v m', k1 v m' → k2 v m') :
    Env.InductiveWp6.cTryE (lkIndPreK k Γext Ψ ro) "lean__add_inductive_fn__ensure_type" ty3
      (rt, st, t, ()) e2 k2 m := by
  rcases h with ⟨Q0, hc, hQ0⟩
  obtain ⟨Q1, hs, hQ1⟩ := lkIndPreK_unwrap_ensure_type hlt hni hc
  have hs' := lkIndTcExpr5Spec_err_ne_zero hΨm (by decide) hs
  refine ⟨_, lkIndPreK_enter_ensure_type hlt hni hs', fun ⟨ok, v, err, ⟨⟩⟩ m' ⟨hq1, herr⟩ => ?_⟩
  have h0 := hQ0 _ _ (hQ1 _ _ hq1)
  cases ok
  · simp only [↓reduceIte] at h0 ⊢; exact he err m' (herr rfl) h0
  · simp only [Bool.true_eq_false, ↓reduceIte] at h0 ⊢; exact hk v m' h0

/-- `InductiveWp6.cDefEq` error-code nonzero monotonicity in `lkIndPreK k` (`21 < k`). -/
theorem wp6_cDefEq_err {k : Nat} (hlt : 21 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 22).any
      fun g => g.name == "lean__add_inductive_fn__is_def_eq") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} (hΨm : CodeSpecMono (Ψ ro))
    {rt st a b : BitVec 64} {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : Bool → Mem 64 → Prop}
    {m : Mem 64} (h : Env.InductiveWp6.cDefEq (lkIndPreK k Γext Ψ ro) rt st a b e1 k1 m)
    (he : ∀ e m', e ≠ 0#32 → e1 e m' → e2 e m') (hk : ∀ d m', k1 d m' → k2 d m') :
    Env.InductiveWp6.cDefEq (lkIndPreK k Γext Ψ ro) rt st a b e2 k2 m := by
  rcases h with ⟨Q0, hc, hQ0⟩
  obtain ⟨Q1, hs, hQ1⟩ := lkIndPreK_unwrap_is_def_eq hlt hni hc
  have hs' := lkIndTcIsDefEqSpec_err_ne_zero hΨm hs
  refine ⟨_, lkIndPreK_enter_is_def_eq hlt hni hs', fun ⟨ok, d, err, ⟨⟩⟩ m' ⟨hq1, herr⟩ => ?_⟩
  have h0 := hQ0 _ _ (hQ1 _ _ hq1)
  cases ok
  · simp only [↓reduceIte] at h0 ⊢; exact he err m' (herr rfl) h0
  · simp only [Bool.true_eq_false, ↓reduceIte] at h0 ⊢; exact hk d m' h0

/-- `InductiveWp6.cTryB` error-code nonzero monotonicity for
`"lean__add_inductive_fn__is_valid_ind_app_i"` in `lkIndPreK k` (`22 < k`). -/
theorem wp6_cValidIndAppI_err {k : Nat} (hlt : 22 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 23).any
      fun g => g.name == "lean__add_inductive_fn__is_valid_ind_app_i") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st t idx : BitVec 64} {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : Bool → Mem 64 → Prop}
    {m : Mem 64}
    (h : Env.InductiveWp6.cTryB (lkIndPreK k Γext Ψ ro)
      "lean__add_inductive_fn__is_valid_ind_app_i" ty4 (rt, st, t, idx, ()) e1 k1 m)
    (he : ∀ e m', e ≠ 0#32 → e1 e m' → e2 e m') (hk : ∀ d m', k1 d m' → k2 d m') :
    Env.InductiveWp6.cTryB (lkIndPreK k Γext Ψ ro)
      "lean__add_inductive_fn__is_valid_ind_app_i" ty4 (rt, st, t, idx, ()) e2 k2 m := by
  rcases h with ⟨Q0, hc, hQ0⟩
  obtain ⟨Q1, hs, hQ1⟩ := lkIndPreK_unwrap_is_valid_ind_app_i hlt hni hc
  have hs' := lkAddIndIsValidIndAppISpec_err_ne_zero hs
  refine ⟨_, lkIndPreK_enter_is_valid_ind_app_i hlt hni hs',
    fun ⟨ok, d, err, ⟨⟩⟩ m' ⟨hq1, herr⟩ => ?_⟩
  have h0 := hQ0 _ _ (hQ1 _ _ hq1)
  cases ok
  · simp only [↓reduceIte] at h0 ⊢; exact he err m' (herr rfl) h0
  · simp only [Bool.true_eq_false, ↓reduceIte] at h0 ⊢; exact hk d m' h0

/-- `InductiveWp6.cGetIdxs` error-code nonzero monotonicity in `lkIndPreK k` (`26 < k`). -/
theorem wp6_cGetIdxs_err {k : Nat} (hlt : 26 < k)
    (hni : ((((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop 27).any
      fun g => g.name == "lean__add_inductive_fn__get_I_indices") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st t outIdx : BitVec 64} {e1 e2 : BitVec 32 → Mem 64 → Prop}
    {k1 k2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.cGetIdxs (lkIndPreK k Γext Ψ ro) rt st t outIdx e1 k1 m)
    (he : ∀ e m', e ≠ 0#32 → e1 e m' → e2 e m') (hk : ∀ v m', k1 v m' → k2 v m') :
    Env.InductiveWp6.cGetIdxs (lkIndPreK k Γext Ψ ro) rt st t outIdx e2 k2 m := by
  rcases h with ⟨Q0, hc, hQ0⟩
  obtain ⟨Q1, hs, hQ1⟩ := lkIndPreK_unwrap_get_I_indices hlt hni hc
  have hs' := lkAddIndGetIIndicesSpec_err_ne_zero hs
  refine ⟨_, lkIndPreK_enter_get_I_indices hlt hni hs', fun ⟨ok, v, err, ⟨⟩⟩ m' ⟨hq1, herr⟩ => ?_⟩
  have h0 := hQ0 _ _ (hQ1 _ _ hq1)
  cases ok
  · simp only [↓reduceIte] at h0 ⊢; exact he err m' (herr rfl) h0
  · simp only [Bool.true_eq_false, ↓reduceIte] at h0 ⊢; exact hk v m' h0

end

/-! ## 4. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 lkIndMapStructRc_ne_zero
#assert_std3 wp5_mRd32_lift
#assert_std3 wp5_mRd32_pin
#assert_std3 wp5_cCall0_mono
#assert_std3 wp5_cInc_mono
#assert_std3 wp5_cDecN_mono
#assert_std3 wp5_cDelVec_mono
#assert_std3 wp5_cGet_mono
#assert_std3 wp5_cTag_mono
#assert_std3 wp5_cChkErr3_mono
#assert_std3 wp5_mScopedLctxEnter_mono
#assert_std3 wp5_mScopedLctxExit_mono
#assert_std3 wp6_cTryB_mono
#assert_std3 wp6_cTryOU_mono
#assert_std3 wp6_cWrapRc_mono
#assert_std3 wp6_cWrapRc_err
#assert_std3 wp6_cPushV_mono
#assert_std3 wp6_cPushV_err
#assert_std3 wp6_cAdopt_err
#assert_std3 wp6_cStructChk_mono
#assert_std3 wp6_cStructChk_err
#assert_std3 wp6_cMkBind_mono
#assert_std3 wp6_cMkBind_err
#assert_std3 wp6_mLctxEnter_mono
#assert_std3 wp6_mLctxExit_mono
#assert_std3 wp6_mVecSzD_lift
#assert_std3 wp6_mVecSzDOff_lift
#assert_std3 wp6_mArrAt_lift
#assert_std3 wp6_mRecAt_lift
#assert_std3 wp6_mRecWr_lift
#assert_std3 lkIndPreK_unwrap_whnf
#assert_std3 lkIndPreK_enter_whnf
#assert_std3 lkIndPreK_unwrap_infer_type
#assert_std3 lkIndPreK_enter_infer_type
#assert_std3 lkIndPreK_unwrap_tc_check
#assert_std3 lkIndPreK_enter_tc_check
#assert_std3 lkIndPreK_unwrap_ensure_sort
#assert_std3 lkIndPreK_enter_ensure_sort
#assert_std3 lkIndPreK_unwrap_ensure_type
#assert_std3 lkIndPreK_enter_ensure_type
#assert_std3 lkIndPreK_unwrap_is_def_eq
#assert_std3 lkIndPreK_enter_is_def_eq
#assert_std3 lkIndPreK_unwrap_is_valid_ind_app_i
#assert_std3 lkIndPreK_enter_is_valid_ind_app_i
#assert_std3 lkIndPreK_unwrap_get_I_indices
#assert_std3 lkIndPreK_enter_get_I_indices
#assert_std3 lkIndPreK_unwrap_is_rec_argument
#assert_std3 lkIndPreK_enter_is_rec_argument
#assert_std3 lkIndPreK_unwrap_collect_Cs
#assert_std3 lkIndPreK_enter_collect_Cs
#assert_std3 lkIndPreK_unwrap_collect_minors
#assert_std3 lkIndPreK_enter_collect_minors
#assert_std3 lkIndTcExpr5Spec_err_ne_zero
#assert_std3 lkIndTcCheckSpec_err_ne_zero
#assert_std3 lkIndTcIsDefEqSpec_err_ne_zero
#assert_std3 lkAddIndAddConstTrackedSpec_err_ne_zero
#assert_std3 lkAddIndIsRecSpec_err_ne_zero
#assert_std3 lkAddIndDeclareAxiomsSpec_err_ne_zero
#assert_std3 lkAddIndCollectCsSpec_err_ne_zero
#assert_std3 lkAddIndCollectMinorsSpec_err_ne_zero
#assert_std3 lkAddIndIsValidIndAppISpec_err_ne_zero
#assert_std3 lkAddIndGetIIndicesSpec_err_ne_zero
#assert_std3 lkIndPreK_cCall_whnf_err
#assert_std3 wp6_cWhnf_err
#assert_std3 wp6_cInfer_err
#assert_std3 wp6_cTcCheck_err
#assert_std3 wp6_cEnsureType_err
#assert_std3 wp6_cDefEq_err
#assert_std3 wp6_cValidIndAppI_err
#assert_std3 wp6_cGetIdxs_err
