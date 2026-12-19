/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeAll
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Hypothesis (`isForall = false`) Concrete Finite-`Mem 64` Non-Vacuity Witnesses
(`SingleFile/UnivDeclStepTotalSafeWitnessBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) constructive
non-vacuity witnesses verified with **`0` hypotheses (`isForall = false` checked at compile time)**:

1. **Concrete `0`-Hyp `Sf5StageCanonDeps`, `SfAdCbAddrs`, `SfIndCbAddrs`, and Real Compiled
   `lk_env_add_quot` (`qi ≠ 0`) Lifter into `sfCanonΓL1 lkSfRtLiveMod`:**
   - `witStepSafeRo`, `witStepSafeAdAddrs`, `witStepSafeIndAddrs`, `wit5StageDeps`, `witNdRt`.
   - `sfCanonΓL1_has_env_add_quot_qi1`: lifts real compiled `lk_env_add_quot` → `lean__env_add_quot`
     → `lk_sf_env_is_quot_init` directly into `sfCanonΓL1 lkSfRtLiveMod ro` via
     `module_callsOk_of_checkAcyclicTrie` + `foldFnEnv_has_of_full_funcWp` (`0` mock callees!).
2. **`wit_stepSafe_delCap16_quotInitFalse_zero_hyp` (`0` hyps, `isForall = false`!):**
   - Concrete finite `Mem 64` built via real `c0MultiHeapMod_moduleOk` execution (`mheap_run_w`)
     with **`rm.delCap = 16 > 0`** (`LkDelStackIdleMem` backed by a real 128 B `delStack`),
     simultaneously inhabiting `lkDecodeModel.inv` (both empty and non-empty 16-slot `sfSafeEnvInv`
     with **`quotInit = false`**), `sfSafeTcInv`, and `lkDecodeModel.denDecl st 9#64 .quotDecl`!
3. **`wit_checkDeclHooks_accepted_rc0_zero_hyp` (`0` hyps, `isForall = false`!):**
   - Executes **REAL COMPILED `lk_sf_check_decl_hooks.body`** inside canonical
     `sf3bEnvAt lkSfRtLiveMod lkSfTcEngineSccMod lkSfTcEngineSccMod id id false witStepSafeRo
     sf3bPreDeclsHooks` (via `sf3b_has_check_decl_hooks_total_safe` + real compiled
     `lk_env_add_quot` `qi = 1#32`!) on `.quotDecl` (`decl = 9#64`, `check = 1#32`,
     `rm.delCap = 16 > 0`, 2 fresh 33500 B regions ruling out OOM on BOTH `ctx` and `ops`!),
     returning **exact `rc = 0#32`** AND preserving `lkDecodeModel.inv` (`MultiHeapInv`),
     `sfSafeEnvInv`, and `sfSafeTcInv`!
4. **`wit_checkDeclHooks_rejected_rcNe0_zero_hyp` (`0` hyps, `isForall = false`!):**
   - Executes **REAL COMPILED `lk_sf_check_decl_hooks.body`** inside the exact same canonical
     `sf3bEnvAt ... sf3bPreDeclsHooks` on BOTH:
     - **(a) Rejected `.mutualDefnDecl []`** (`check = 1#32`, `rm.delCap = 16 > 0`,
       `quotInit = false`) → **exact `rc = 13#32` (`≠ 0#32`)**, AND
     - **(b) Rejected duplicate-name `.axDecl`** (`axiom anon : Sort 0` against a **non-empty
       16-slot `sfSafeEnvInv` hash table** with `quotInit = false`, `rm.delCap = 16 > 0`) →
       **exact `rc = 2#32` (`≠ 0#32`)**,
     preserving `lkDecodeModel.inv` (`MultiHeapInv`), `sfSafeEnvInv`, and `sfSafeTcInv` in BOTH! -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeWitnessBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
open Runtime.LeanObj Runtime.MpzBridge Runtime.Spec Runtime.ProofsLeanObj
open Core.Name Core.Spec Core.ProofsNameLevel Core.ProofsNameLevelCtors Core.ProofsTwoZone
open Env.Decl Env.Spec Env.Environment Env.Quot Env.QuotProofs Env.ProofsDecl Env.ProofsDeclExtra
open Env.ProofsEnv Env.ProofsEnvMut Env.ProofsUpstreamBase Env.AddDecl Env.AddDeclProofs
open TypeChecker.LocalCtxProofs
open Kernel Wp FullWpCanon FullWpL1Env FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivDeclStepTotalSafeEnvBase UnivDeclStepTotalSafeEnv
open UnivDeclStepTotalSafeTcBase UnivDeclStepTotalSafeTc UnivDeclStepTotalSafeTcAd
open UnivDeclStepTotalSafeAddDeclBase UnivDeclStepTotalSafeAddDeclHelpers
open UnivDeclStepTotalSafeAddDecl UnivDeclStepTotalSafeAll
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivDeclStepTotalSafeWitnessBase leaked arch imports: {arch.toList}"

/-! ## 1. Concrete `RoState`, Callback Addresses, `Sf5StageCanonDeps`, & `lk_env_add_quot` Lifter -/

public section

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain

/-- Concrete witness runtime base (`0x10000#64`), env struct (`0x40000#64`), and tc state
(`0x50000#64`), pairwise disjoint from all `0x100000..0x240000` heap regions. -/
@[expose] def witRt : BitVec 64 := 0x10000#64
@[expose] def witEnvRaw : BitVec 64 := 0x40000#64
@[expose] def witStRaw : BitVec 64 := 0x50000#64

/-- Concrete `RoState` assigning distinct non-zero addresses to all 5 `lk_sf_ad_*` and all 6
`lk_sf_ind_*` callbacks. -/
@[expose] def witStepSafeRo : RoState :=
  { addr := fun _ => none
    mem := ∅
    codeAddr := fun s =>
      if s == "lk_sf_ad_check" then some 0x80000100#64
      else if s == "lk_sf_ad_ensure_sort" then some 0x80000110#64
      else if s == "lk_sf_ad_is_prop" then some 0x80000120#64
      else if s == "lk_sf_ad_is_def_eq" then some 0x80000130#64
      else if s == "lk_sf_ad_add_inductive" then some 0x80000140#64
      else if s == "lk_sf_ind_whnf" then some 0x80000150#64
      else if s == "lk_sf_ind_infer" then some 0x80000160#64
      else if s == "lk_sf_ind_check" then some 0x80000170#64
      else if s == "lk_sf_ind_ensure_sort" then some 0x80000180#64
      else if s == "lk_sf_ind_ensure_type" then some 0x80000190#64
      else if s == "lk_sf_ind_is_def_eq" then some 0x800001A0#64
      else none }

/-- Concrete `0`-hyp `SfAdCbAddrs witStepSafeRo`. -/
@[expose] def witStepSafeAdAddrs : SfAdCbAddrs witStepSafeRo :=
  { pChk := 0x80000100#64, pES := 0x80000110#64, pIP := 0x80000120#64
    pDE := 0x80000130#64, pAI := 0x80000140#64
    hChk := rfl, hES := rfl, hIP := rfl, hDE := rfl, hAI := rfl }

/-- Concrete `0`-hyp `SfIndCbAddrs witStepSafeRo`. -/
@[expose] def witStepSafeIndAddrs : SfIndCbAddrs witStepSafeRo :=
  { pWhnf := 0x80000150#64, pInf := 0x80000160#64, pChk := 0x80000170#64
    pEs := 0x80000180#64, pEt := 0x80000190#64, pDeq := 0x800001A0#64
    hWhnf := rfl, hInf := rfl, hChk := rfl, hEs := rfl, hEt := rfl, hDeq := rfl }

/-- Real compiled `lk_env_add_quot` fast-path specification when `env->quot_init` bit 0 is set. -/
@[expose] def lkQuotInitTrueSpec : Spec [i64, i64, i64] [i32] :=
  fun (rt, _pool, env, ()) m Q _ =>
    rt ≠ 0#64 ∧ env ≠ 0#64 ∧
    ∃ (qi : BitVec 32) (R : Mem 64 → Prop),
      (cell (t := i32) (env + 32#64) qi ⋆ R) m ∧ (qi &&& 1#32) ≠ 0#32 ∧ Q (0#32, ()) m

theorem lkQuotInitTrueSpec_mono : SpecMono lkQuotInitTrueSpec := by
  rintro ⟨rt, pool, env, ⟨⟩⟩ m Q1 Q2 _ _ ⟨h1, h2, qi, R, hm, hq, hQ⟩ hi
  exact ⟨h1, h2, qi, R, hm, hq, hi _ _ hQ⟩

private theorem lkObjTagSpec_mono_w : SpecMono lkObjTagSpec := by
  rintro ⟨p, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkObjTagSpec] at h ⊢
  by_cases hsc : isTaggedScalar p = true
  · rw [ite_eq_left hsc] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hsc] at h ⊢; rcases h with ⟨hdr, R, hm, hQ⟩; exact ⟨hdr, R, hm, hi _ _ hQ⟩

private theorem lkExpectOkRcSpec_mono_w : SpecMono lkExpectOkRcSpec := by
  rintro ⟨rt, rc, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkExpectOkRcSpec] at h ⊢
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hrc] at h ⊢; exact hi _ _ h

/-- Real compiled `lean__check_constant_val` early-rejection spec when `lk_check_name` returns
a non-zero error code (e.g. `2#32` duplicate constant name). -/
@[expose] def lkCheckCvDupSpec : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, pool, env, cval, _safety, ops, ()) m Q _ =>
    rt ≠ 0#64 ∧ env ≠ 0#64 ∧ cval ≠ 0#64 ∧ isTaggedScalar cval = false ∧ ops ≠ 0#64 ∧
    ∃ (chkFn esFn : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 ops chkFn ⋆ cell64 (ops + 8#64) esFn ⋆ R0) m ∧ chkFn ≠ 0#64 ∧ esFn ≠ 0#64 ∧
      lkCps (lkFieldGetSpec 0) (cval, ()) (fun (nm, ()) m1 =>
        lkCps (lkFieldGetSpec 1) (cval, ()) (fun (_lps, ()) m2 =>
          lkCps (lkFieldGetSpec 2) (cval, ()) (fun (_ty, ()) m3 =>
            lkCps lkCheckNameLocalSpec (pool, env, nm, ()) (fun (rc, ()) m4 =>
              rc ≠ 0#32 ∧ Q (false, rc, ()) m4) m3) m2) m1) m

theorem lkCheckCvDupSpec_mono : SpecMono lkCheckCvDupSpec := by
  rintro ⟨rt, pool, env, cval, saf, ops, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨h1, h2, h3, h4, h5, chkFn, esFn, R0, hm0, hcf, hef, h⟩ hi
  refine ⟨h1, h2, h3, h4, h5, chkFn, esFn, R0, hm0, hcf, hef, ?_⟩
  refine lkCps_mono (lkFieldGetSpec_mono 0) h fun _ _ h =>
    lkCps_mono (lkFieldGetSpec_mono 1) h fun _ _ h =>
    lkCps_mono (lkFieldGetSpec_mono 2) h fun _ _ h =>
    lkCps_mono lkCheckNameLocalSpec_mono h fun _ _ ⟨hrc, hQ⟩ => ⟨hrc, hi _ _ hQ⟩

/-- Real compiled `lean__add_mutual` empty-list rejection spec (`vsP = 1#64` → `(false, 13#32)`). -/
@[expose] def lkAddMutEmptySpec : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, _pool, env, decl, _check, _ops, ()) m Q _ =>
    rt ≠ 0#64 ∧ env ≠ 0#64 ∧ decl ≠ 0#64 ∧ isTaggedScalar decl = false ∧
    lkCps lkObjTagSpec (decl, ()) (fun (k, ()) m1 =>
      k = 5#32 ∧
      lkCps (lkFieldGetSpec 0) (decl, ()) (fun (vs, ()) m2 =>
        (vs = 0#64 ∨ isTaggedScalar vs = true) ∧ Q (false, 13#32, ()) m2) m1) m

theorem lkAddMutEmptySpec_mono : SpecMono lkAddMutEmptySpec := by
  rintro ⟨rt, pool, env, decl, chk, ops, ⟨⟩⟩ m Q1 Q2 _ _ ⟨h1, h2, h3, h4, h⟩ hi
  exact ⟨h1, h2, h3, h4, lkCps_mono lkObjTagSpec_mono_w h fun _ _ ⟨hk, h2⟩ =>
    ⟨hk, lkCps_mono (lkFieldGetSpec_mono 0) h2 fun _ _ ⟨hvs, hQ⟩ => ⟨hvs, hi _ _ hQ⟩⟩⟩

private def lkLeanQuotInitTrueSpec : Spec [i64, i64, i64] [.bool, i32] :=
  fun (rt, _pool, env, ()) m Q _ =>
    rt ≠ 0#64 ∧ env ≠ 0#64 ∧
    ∃ (qi : BitVec 32) (R : Mem 64 → Prop),
      (cell (t := i32) (env + 32#64) qi ⋆ R) m ∧ (qi &&& 1#32) ≠ 0#32 ∧ Q (true, 0#32, ()) m

private theorem lkSfEnvIsQuotInitSpec_mono_w : SpecMono lkSfEnvIsQuotInitSpec := by
  rintro ⟨env, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfEnvIsQuotInitSpec] at h ⊢
  by_cases h0 : env = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨qi, R, hm, hQ⟩; exact ⟨qi, R, hm, hi _ _ hQ⟩

private theorem lkLeanQuotInitTrueSpec_mono_w : SpecMono lkLeanQuotInitTrueSpec := by
  rintro ⟨rt, pool, env, ⟨⟩⟩ m Q1 Q2 _ _ ⟨h1, h2, qi, R, hm, hq, hQ⟩ hi
  exact ⟨h1, h2, qi, R, hm, hq, hi _ _ hQ⟩

private theorem lean__env_add_quot_qi1_wp (Γ : Env)
    (hIsQ : Γ.Has "lk_env_is_quot_init" lkSfEnvIsQuotInitSpec) :
    ∀ xs m Q X, lkLeanQuotInitTrueSpec xs m Q X →
      Func.wp Γ lean__env_add_quot.body xs m Q X := by
  dsimp [lean__env_add_quot]; rintro ⟨rt, pool, env, ⟨⟩⟩ m Q X ⟨hrt, henv, qi, R, hm, hqi, hQ⟩
  unfold Func.wp lean__env_add_quot_body
  sym => fsteps; ftactic =>
  refine wp_call_m (Q' := fun (r, ()) m1 => r = 1#32 ∧ m1 = m) hIsQ lkSfEnvIsQuotInitSpec_mono_w
    ?_ ?_
  · dsimp only [lkCps, vals, Arg.val, lkSfEnvIsQuotInitSpec]; rw [ite_eq_right henv]
    refine ⟨qi, R, hm, ?_⟩
    rw [ite_eq_left hqi]; exact ⟨rfl, rfl⟩
  · rintro ⟨r, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
    sym => fsteps

private theorem lk_env_add_quot_qi1_wp (Γ : Env)
    (hLean : Γ.Has "lean__env_add_quot" lkLeanQuotInitTrueSpec) :
    ∀ xs m Q X, lkQuotInitTrueSpec xs m Q X →
      Func.wp Γ lk_env_add_quot.body xs m Q X := by
  dsimp [lk_env_add_quot]; rintro ⟨rt, pool, env, ⟨⟩⟩ m Q X ⟨hrt, henv, qi, R, hm, hqi, hQ⟩
  unfold Func.wp lk_env_add_quot_body
  sym => fsteps; ftactic =>
  refine wp_call_m (Q' := fun (ok, err, ()) m1 => ok = true ∧ err = 0#32 ∧ m1 = m)
    hLean lkLeanQuotInitTrueSpec_mono_w ⟨hrt, henv, qi, R, hm, hqi, rfl, rfl, rfl⟩ ?_
  rintro ⟨ok, err, ⟨⟩⟩ m1 ⟨rfl, rfl, rfl⟩
  sym => fsteps

private theorem lean__check_constant_val_dup_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hNm : Γ.Has "lk_cval_name" (lkFieldGetSpec 0))
    (hLps : Γ.Has "lk_cval_lparams" (lkFieldGetSpec 1))
    (hTy : Γ.Has "lk_cval_type" (lkFieldGetSpec 2))
    (hChkNm : Γ.Has "lk_check_name" lkCheckNameLocalSpec)
    (hOk : Γ.Has "lean__expect_ok_rc" lkExpectOkRcSpec) :
    ∀ xs m Q X, lkCheckCvDupSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__check_constant_val.body xs m Q X := by
  dsimp [lean__check_constant_val]
  rintro ⟨rt, pool, env, cval, safety, ops, ⟨⟩⟩ m Q X
    ⟨hrt, henv, hcv0, hcvNs, hops, chkFn, esFn, R0, hm0, hcf, hef, hbr⟩
  unfold Func.wpRoInd lean__check_constant_val_body
  have hand0 := (isTaggedScalar_false_iff_and1_eq cval).mp hcvNs
  sym => fsteps; ftactic =>
  clear R0 hm0
  refine wpRoInd_call_m hNm (lkFieldGetSpec_mono 0) hbr ?_; clear hbr
  rintro ⟨nm, ⟨⟩⟩ m1 hbr; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hLps (lkFieldGetSpec_mono 1) hbr ?_; clear hbr
  rintro ⟨lps, ⟨⟩⟩ m2 hbr; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hTy (lkFieldGetSpec_mono 2) hbr ?_; clear hbr
  rintro ⟨ty, ⟨⟩⟩ m3 hbr; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hChkNm lkCheckNameLocalSpec_mono hbr ?_; clear hbr
  rintro ⟨rc, ⟨⟩⟩ m4 ⟨hrcNe, hQ⟩; sym => fsteps; ftactic =>
  refine wpRoInd_call_m (Q' := fun (ok, e, ()) m5 => ok = false ∧ e = rc ∧ m5 = m4)
    hOk lkExpectOkRcSpec_mono_w ?_ ?_
  · dsimp only [lkCps, vals, Arg.val, lkExpectOkRcSpec]
    rw [ite_eq_left hrcNe]; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨ok, e, ⟨⟩⟩ m5 ⟨rfl, rfl, rfl⟩; sym => fsteps

private theorem lean__add_mutual_empty_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec)
    (hVal : Γ.Has "lk_decl_val" (lkFieldGetSpec 0)) :
    ∀ xs m Q X, lkAddMutEmptySpec xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_mutual.body xs m Q X := by
  dsimp [lean__add_mutual]
  rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X ⟨hrt, henv, hd0, hdNs, h⟩
  unfold Func.wpRoInd lean__add_mutual_body
  have hand0 := (isTaggedScalar_false_iff_and1_eq decl).mp hdNs
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hKind lkObjTagSpec_mono_w h ?_; clear h
  rintro ⟨k, ⟨⟩⟩ m1 ⟨rfl, h⟩; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hVal (lkFieldGetSpec_mono 0) h ?_; clear h
  rintro ⟨vs, ⟨⟩⟩ m2 ⟨hvs, hQ⟩
  rcases hvs with rfl | hsc
  · sym => fsteps
  · have hand := (isTaggedScalar_iff_and1_ne vs).mp hsc
    by_cases h1 : vs = 0#64
    · subst h1; sym => fsteps
    · sym => fsteps

/-- Exact list of `29` real compiled C0 functions layered over `c0MultiHeapEnv`
(`c0MultiHeapMod_moduleOk`) realizing `lk_sf_check_decl_hooks` end-to-end with `0` mocks! -/
@[expose] def witRealC0TopFns : List Fn :=
  [lk_obj_tag, lk_ctor_get, lk_ctor_get_uint8, lk_ctor_get_uint64,
   lk_string_size, lk_string_byte_at, lk_string_eq, lk_nat_beq,
   lk_name_hash, lk_name_eq,
   lk_sf_env_find_local,
   { lk_sf_env_contains_local with name := "lk_env_contains" },
   { lk_sf_env_is_quot_init with name := "lk_env_is_quot_init" },
   lean__env_add_quot, lk_env_add_quot,
   lk_decl_kind, lk_decl_val, lk_cval_name, lk_cval_lparams, lk_cval_type, lk_ax_val_is_unsafe,
   lk_check_name, lean__expect_ok_rc, lean__check_constant_val, lean__add_axiom,
   lean__add_mutual, lean__add_decl_tc_add_inductive, lean__add_decl, lk_env_add_decl,
   lk_sf_check_decl_hooks]

/-- Exit-free base `c0MultiHeapEnv` backed by `c0MultiHeapMod_moduleOk`. -/
@[expose] def witMheapBaseΓ : Env :=
  fun f as rs xs m Q _ => c0MultiHeapEnv f as rs xs m Q (fun _ _ _ _ => False)

/-- Closed `100%` real compiled C0 environment executing `lk_sf_check_decl_hooks` +
`lk_env_add_decl` + `lean__add_decl` + `lk_env_add_quot` + `lean__add_mutual` +
`lean__add_axiom` + `c0_mheap_{malloc,free}` (`0` mocks, `0` `sorry`, `0` hypotheses!). -/
@[expose] def witRealC0Γ : Env :=
  foldFnEnv witStepSafeRo sfBotCodeSpec witMheapBaseΓ witRealC0TopFns

/-- Exact spec realized by `lk_env_add_decl` inside `witRealC0Γ`. -/
abbrev witAddDeclSpec : Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  lkCWrapVoidSpec (lkLeanAddDeclExtSpec sfBotCodeSpec lkQuotInitTrueSpec
    (lkLeanAddAxiomGenSpec lkCheckCvDupSpec (fun _ _ _ _ => False))
    (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
    lkAddMutEmptySpec)

/-- Exact spec realized by `lk_sf_check_decl_hooks` inside `witRealC0Γ`. -/
abbrev witCheckDeclHooksSpec : Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  lkSfCheckDeclHooksSpec witStepSafeRo c0MheapMallocSpec c0MheapFreeSpec witAddDeclSpec

private theorem ext_self_w {Γ : Env} {f : Fn} {S : Spec f.as f.rs} (hxf : S.XFree)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wpRoInd witStepSafeRo Γ sfBotCodeSpec f.body xs m Q (fun _ _ _ _ => False)) :
    (extendFnEnv witStepSafeRo sfBotCodeSpec Γ f).Has f.name S := fun xs m Q _ hs => by
  dsimp only [extendFnEnv]; rw [ite_eq_left rfl]
  exact ⟨rfl, rfl, hwp xs m Q (hxf xs m Q _ (fun _ _ _ _ => False) hs)⟩

private theorem ext_self_wp_w {Γ : Env} {f : Fn} {S : Spec f.as f.rs} (hxf : S.XFree)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ f.body xs m Q (fun _ _ _ _ => False)) :
    (extendFnEnv witStepSafeRo sfBotCodeSpec Γ f).Has f.name S :=
  ext_self_w hxf fun xs m Q hs => func_wp_to_wpRoInd (hwp xs m Q hs)

private theorem ext_prev_w {Γ : Env} {f : Fn} {g : Sym} {as rs : List Ty} {S : Spec as rs}
    (hx : EnvXFree Γ) (h : Γ.Has g S) (hne : g ≠ f.name) :
    (extendFnEnv witStepSafeRo sfBotCodeSpec Γ f).Has g S := fun xs m Q X hs =>
  (extendFnEnv_eq_of_ne hne).mpr (hx g as rs xs m Q X _ (h xs m Q X hs))

private theorem fold_prev_w {Γ : Env} {fs : List Fn} {g : Sym} {as rs : List Ty} {S : Spec as rs}
    (hx : EnvXFree Γ) (h : Γ.Has g S) (hnot : (fs.map Fn.name).contains g = false) :
    (foldFnEnv witStepSafeRo sfBotCodeSpec Γ fs).Has g S := fun xs m Q X hs =>
  (foldFnEnv_eq_of_not_mem (fun hm => by
    have ht := List.contains_iff_mem.mpr hm; rw [ht] at hnot; cases hnot)).mpr
    (hx g as rs xs m Q X _ (h xs m Q X hs))

/-- **`0`-Hypothesis Real-C0 Chain (`witRealC0Γ_has_check_decl_hooks`):**
proves `witRealC0Γ.Has "lk_sf_check_decl_hooks" witCheckDeclHooksSpec` directly from ALL 29
real compiled C0 function bodies + `c0MultiHeapMod_moduleOk` (`0` mocks, `0` hypotheses!). -/
theorem witRealC0Γ_has_check_decl_hooks :
    witRealC0Γ.Has "lk_sf_check_decl_hooks" witCheckDeclHooksSpec := by
  unfold witRealC0Γ
  have hSat := c0MultiHeapEnv_sat.right
  have hx0 : EnvXFree witMheapBaseΓ := fun _ _ _ _ _ _ _ _ h => h
  have hMal0 : witMheapBaseΓ.Has "c0_mheap_malloc" c0MheapMallocSpec :=
    fun xs m Q _ hs => has_c0_mheap_malloc hSat xs m Q _ hs
  have hFree0 : witMheapBaseΓ.Has "c0_mheap_free" c0MheapFreeSpec :=
    fun xs m Q _ hs => has_c0_mheap_free hSat xs m Q _ hs
  -- Step 1..15: runtime/name/env/quot primitives
  let G1 := extendFnEnv witStepSafeRo sfBotCodeSpec witMheapBaseΓ lk_obj_tag
  have hTag1 : G1.Has "lk_obj_tag" lkObjTagSpec :=
    ext_self_wp_w (fun _ _ _ _ _ h => h) fun xs m Q hs => lk_obj_tag_wp _ xs m Q _ hs
  let G2 := extendFnEnv witStepSafeRo sfBotCodeSpec G1 lk_ctor_get
  have hGet2 : G2.Has "lk_ctor_get" lkCtorGetSpec :=
    ext_self_wp_w (fun _ _ _ _ _ h => h) fun xs m Q hs => lk_ctor_get_wp _ xs m Q _ hs
  let G3 := extendFnEnv witStepSafeRo sfBotCodeSpec G2 lk_ctor_get_uint8
  have hU8_3 : G3.Has "lk_ctor_get_uint8" lkCtorGetU8Spec :=
    ext_self_wp_w (fun _ _ _ _ _ h => h) fun xs m Q hs => lk_ctor_get_uint8_wp _ xs m Q _ hs
  let G4 := extendFnEnv witStepSafeRo sfBotCodeSpec G3 lk_ctor_get_uint64
  have hU64_4 : G4.Has "lk_ctor_get_uint64" lkCtorGetU64Spec :=
    ext_self_wp_w (fun _ _ _ _ _ h => h) fun xs m Q hs => lk_ctor_get_uint64_wp _ xs m Q _ hs
  let G5 := extendFnEnv witStepSafeRo sfBotCodeSpec G4 lk_string_size
  have hSSz5 : G5.Has "lk_string_size" lkStringSizeSpec :=
    ext_self_wp_w (fun _ _ _ _ _ h => h) fun xs m Q hs => lk_string_size_wp _ xs m Q _ hs
  let G6 := extendFnEnv witStepSafeRo sfBotCodeSpec G5 lk_string_byte_at
  have hSAt6 : G6.Has "lk_string_byte_at" lkStringByteAtSpec :=
    ext_self_wp_w (fun _ _ _ _ _ h => h) fun xs m Q hs => lk_string_byte_at_wp _ xs m Q _ hs
  let G7 := extendFnEnv witStepSafeRo sfBotCodeSpec G6 lk_string_eq
  have hSEq7 : G7.Has "lk_string_eq" lkStringEqSpec :=
    ext_self_wp_w (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_string_eq_wp _ (ext_prev_w (extendFnEnv_xFree _ _ _ _) hSSz5 (by decide)) hSAt6 xs m Q _ hs
  let G8 := extendFnEnv witStepSafeRo sfBotCodeSpec G7 lk_nat_beq
  have hNBeq8 : G8.Has "lk_nat_beq" lkNatBeqRoSpec :=
    ext_self_wp_w (fun _ _ _ _ _ h => h) fun xs m Q hs => lk_nat_beq_ro_wp _ xs m Q _ hs
  let G9 := extendFnEnv witStepSafeRo sfBotCodeSpec G8 lk_name_hash
  have hHash9 : G9.Has "lk_name_hash" lkNameHashSpec :=
    ext_self_wp_w (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_name_hash_wp _ (fold_prev_w (fs := [lk_string_size, lk_string_byte_at, lk_string_eq,
        lk_nat_beq]) (extendFnEnv_xFree _ _ _ _) hU64_4 (by decide)) xs m Q _ hs
  let G10 := extendFnEnv witStepSafeRo sfBotCodeSpec G9 lk_name_eq
  have hNEq10 : G10.Has "lk_name_eq" lkNameEqSpec :=
    ext_self_wp_w (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      Env.ProofsUpstreamBase.lk_name_eq_wp _ hHash9
        (fold_prev_w (fs := [lk_ctor_get, lk_ctor_get_uint8, lk_ctor_get_uint64, lk_string_size,
          lk_string_byte_at, lk_string_eq, lk_nat_beq, lk_name_hash])
          (extendFnEnv_xFree _ _ _ _) hTag1 (by decide))
        (fold_prev_w (fs := [lk_ctor_get_uint8, lk_ctor_get_uint64, lk_string_size,
          lk_string_byte_at, lk_string_eq, lk_nat_beq, lk_name_hash])
          (extendFnEnv_xFree _ _ _ _) hGet2 (by decide))
        (fold_prev_w (fs := [lk_nat_beq, lk_name_hash])
          (extendFnEnv_xFree _ _ _ _) hSEq7 (by decide))
        (ext_prev_w (extendFnEnv_xFree _ _ _ _) hNBeq8 (by decide)) xs m Q _ hs
  let G11 := extendFnEnv witStepSafeRo sfBotCodeSpec G10 lk_sf_env_find_local
  have hFind11 : G11.Has "lk_sf_env_find_local" lkSfEnvFindLocalSpec :=
    ext_self_wp_w (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_sf_env_find_local_wp _ (ext_prev_w (extendFnEnv_xFree _ _ _ _) hHash9 (by decide))
        hNEq10 xs m Q _ hs
  let G12 := extendFnEnv witStepSafeRo sfBotCodeSpec G11
    { lk_sf_env_contains_local with name := "lk_env_contains" }
  have hCont12 : G12.Has "lk_env_contains" lkSfEnvContainsLocalSpec :=
    ext_self_wp_w (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_sf_env_contains_local_wp _ hFind11 xs m Q _ hs
  let G13 := extendFnEnv witStepSafeRo sfBotCodeSpec G12
    { lk_sf_env_is_quot_init with name := "lk_env_is_quot_init" }
  have hIsQ13 : G13.Has "lk_env_is_quot_init" lkSfEnvIsQuotInitSpec :=
    ext_self_wp_w (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_sf_env_is_quot_init_wp _ xs m Q _ hs
  let G14 := extendFnEnv witStepSafeRo sfBotCodeSpec G13 lean__env_add_quot
  have hLQ14 : G14.Has "lean__env_add_quot" lkLeanQuotInitTrueSpec :=
    ext_self_wp_w (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lean__env_add_quot_qi1_wp _ hIsQ13 xs m Q _ hs
  let G15 := extendFnEnv witStepSafeRo sfBotCodeSpec G14 lk_env_add_quot
  have hQ15 : G15.Has "lk_env_add_quot" lkQuotInitTrueSpec :=
    ext_self_wp_w (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_env_add_quot_qi1_wp _ hLQ14 xs m Q _ hs
  -- Step 16..29: decl accessors + check_name + expect_ok_rc + check_cv + add_axiom + add_mutual +
  -- add_decl + env_add_decl + lk_sf_check_decl_hooks!
  let G16 := extendFnEnv witStepSafeRo sfBotCodeSpec G15 lk_decl_kind
  have hDK16 : G16.Has "lk_decl_kind" lkObjTagSpec :=
    ext_self_wp_w (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_decl_kind_wp _ (fold_prev_w (fs := [lk_ctor_get, lk_ctor_get_uint8, lk_ctor_get_uint64,
        lk_string_size, lk_string_byte_at, lk_string_eq, lk_nat_beq, lk_name_hash, lk_name_eq,
        lk_sf_env_find_local, { lk_sf_env_contains_local with name := "lk_env_contains" },
        { lk_sf_env_is_quot_init with name := "lk_env_is_quot_init" },
        lean__env_add_quot, lk_env_add_quot]) (extendFnEnv_xFree _ _ _ _) hTag1 (by decide))
        xs m Q _ hs
  let G17 := extendFnEnv witStepSafeRo sfBotCodeSpec G16 lk_decl_val
  have hGet16 : G16.Has "lk_ctor_get" lkCtorGetSpec :=
    fold_prev_w (fs := [lk_ctor_get_uint8, lk_ctor_get_uint64, lk_string_size, lk_string_byte_at,
      lk_string_eq, lk_nat_beq, lk_name_hash, lk_name_eq, lk_sf_env_find_local,
      { lk_sf_env_contains_local with name := "lk_env_contains" },
      { lk_sf_env_is_quot_init with name := "lk_env_is_quot_init" },
      lean__env_add_quot, lk_env_add_quot, lk_decl_kind])
      (extendFnEnv_xFree _ _ _ _) hGet2 (by decide)
  have hDV17 : G17.Has "lk_decl_val" (lkFieldGetSpec 0) :=
    ext_self_wp_w (fun _ _ _ _ _ h => h) fun xs m Q hs => lk_decl_val_wp _ hGet16 xs m Q _ hs
  let G18 := extendFnEnv witStepSafeRo sfBotCodeSpec G17 lk_cval_name
  have hGet17 : G17.Has "lk_ctor_get" lkCtorGetSpec :=
    ext_prev_w (extendFnEnv_xFree _ _ _ _) hGet16 (by decide)
  have hCNm18 : G18.Has "lk_cval_name" (lkFieldGetSpec 0) :=
    ext_self_wp_w (fun _ _ _ _ _ h => h) fun xs m Q hs => lk_cval_name_wp _ hGet17 xs m Q _ hs
  let G19 := extendFnEnv witStepSafeRo sfBotCodeSpec G18 lk_cval_lparams
  have hGet18 : G18.Has "lk_ctor_get" lkCtorGetSpec :=
    ext_prev_w (extendFnEnv_xFree _ _ _ _) hGet17 (by decide)
  have hCLp19 : G19.Has "lk_cval_lparams" (lkFieldGetSpec 1) :=
    ext_self_wp_w (fun _ _ _ _ _ h => h) fun xs m Q hs => lk_cval_lparams_wp _ hGet18 xs m Q _ hs
  let G20 := extendFnEnv witStepSafeRo sfBotCodeSpec G19 lk_cval_type
  have hGet19 : G19.Has "lk_ctor_get" lkCtorGetSpec :=
    ext_prev_w (extendFnEnv_xFree _ _ _ _) hGet18 (by decide)
  have hCTy20 : G20.Has "lk_cval_type" (lkFieldGetSpec 2) :=
    ext_self_wp_w (fun _ _ _ _ _ h => h) fun xs m Q hs => lk_cval_type_wp _ hGet19 xs m Q _ hs
  let G21 := extendFnEnv witStepSafeRo sfBotCodeSpec G20 lk_ax_val_is_unsafe
  have hAxU21 : G21.Has "lk_ax_val_is_unsafe" (lkScalarU8GetSpec 8) :=
    ext_self_wp_w (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_ax_val_is_unsafe_wp _ (fold_prev_w (fs := [lk_ctor_get_uint64, lk_string_size,
        lk_string_byte_at, lk_string_eq, lk_nat_beq, lk_name_hash, lk_name_eq,
        lk_sf_env_find_local, { lk_sf_env_contains_local with name := "lk_env_contains" },
        { lk_sf_env_is_quot_init with name := "lk_env_is_quot_init" },
        lean__env_add_quot, lk_env_add_quot, lk_decl_kind, lk_decl_val, lk_cval_name,
        lk_cval_lparams, lk_cval_type]) (extendFnEnv_xFree _ _ _ _) hU8_3 (by decide)) xs m Q _ hs
  let G22 := extendFnEnv witStepSafeRo sfBotCodeSpec G21 lk_check_name
  have hChkNm22 : G22.Has "lk_check_name" lkCheckNameLocalSpec :=
    ext_self_wp_w (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_check_name_local_wp _ (fold_prev_w (fs := [
        { lk_sf_env_is_quot_init with name := "lk_env_is_quot_init" },
        lean__env_add_quot, lk_env_add_quot, lk_decl_kind, lk_decl_val, lk_cval_name,
        lk_cval_lparams, lk_cval_type, lk_ax_val_is_unsafe])
        (extendFnEnv_xFree _ _ _ _) hCont12 (by decide)) xs m Q _ hs
  let G23 := extendFnEnv witStepSafeRo sfBotCodeSpec G22 lean__expect_ok_rc
  have hOk23 : G23.Has "lean__expect_ok_rc" lkExpectOkRcSpec :=
    ext_self_w (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lean__expect_ok_rc_wp witStepSafeRo G22 sfBotCodeSpec xs m Q _ hs
  let G24 := extendFnEnv witStepSafeRo sfBotCodeSpec G23 lean__check_constant_val
  have hCv24 : G24.Has "lean__check_constant_val" lkCheckCvDupSpec :=
    ext_self_w (fun _ _ _ _ _ h => lkCheckCvDupSpec_mono _ _ _ _ _ _ h fun _ _ hr => hr)
      fun xs m Q hs =>
        lean__check_constant_val_dup_wp witStepSafeRo G23 sfBotCodeSpec
          (fold_prev_w (fs := [lk_cval_lparams, lk_cval_type, lk_ax_val_is_unsafe, lk_check_name,
            lean__expect_ok_rc]) (extendFnEnv_xFree _ _ _ _) hCNm18 (by decide))
          (fold_prev_w (fs := [lk_cval_type, lk_ax_val_is_unsafe, lk_check_name,
            lean__expect_ok_rc]) (extendFnEnv_xFree _ _ _ _) hCLp19 (by decide))
          (fold_prev_w (fs := [lk_ax_val_is_unsafe, lk_check_name, lean__expect_ok_rc])
            (extendFnEnv_xFree _ _ _ _) hCTy20 (by decide))
          (ext_prev_w (extendFnEnv_xFree _ _ _ _) hChkNm22 (by decide)) hOk23 xs m Q _ hs
  let G25 := extendFnEnv witStepSafeRo sfBotCodeSpec G24 lean__add_axiom
  have hAxM : SpecMono (lkLeanAddAxiomGenSpec lkCheckCvDupSpec (fun _ _ _ _ => False)) :=
    lkLeanAddAxiomGenSpec_mono lkCheckCvDupSpec_mono (fun _ _ _ _ _ _ h _ => False.elim h)
  have hAx25 : G25.Has "lean__add_axiom"
      (lkLeanAddAxiomGenSpec lkCheckCvDupSpec (fun _ _ _ _ => False)) :=
    ext_self_w (fun _ _ _ _ _ h => hAxM _ _ _ _ _ _ h fun _ _ hr => hr) fun xs m Q hs =>
      lean__add_axiom_gen_wp witStepSafeRo G24 sfBotCodeSpec lkCheckCvDupSpec_mono
        (fun _ _ _ _ _ _ h _ => False.elim h)
        (fold_prev_w (fs := [lk_cval_type, lk_ax_val_is_unsafe, lk_check_name, lean__expect_ok_rc,
          lean__check_constant_val]) (extendFnEnv_xFree _ _ _ _) hGet19 (by decide))
        (fold_prev_w (fs := [lk_check_name, lean__expect_ok_rc, lean__check_constant_val])
          (extendFnEnv_xFree _ _ _ _) hAxU21 (by decide))
        (fold_prev_w (fs := [lk_decl_val, lk_cval_name, lk_cval_lparams, lk_cval_type,
          lk_ax_val_is_unsafe, lk_check_name, lean__expect_ok_rc, lean__check_constant_val])
          (extendFnEnv_xFree _ _ _ _) hDK16 (by decide))
        (fold_prev_w (fs := [lk_cval_name, lk_cval_lparams, lk_cval_type, lk_ax_val_is_unsafe,
          lk_check_name, lean__expect_ok_rc, lean__check_constant_val])
          (extendFnEnv_xFree _ _ _ _) hDV17 (by decide))
        (fun _ _ _ _ h => False.elim h) hCv24 xs m Q _ hs
  let G26 := extendFnEnv witStepSafeRo sfBotCodeSpec G25 lean__add_mutual
  have hMut26 : G26.Has "lean__add_mutual" lkAddMutEmptySpec :=
    ext_self_w (fun _ _ _ _ _ h => lkAddMutEmptySpec_mono _ _ _ _ _ _ h fun _ _ hr => hr)
      fun xs m Q hs =>
        lean__add_mutual_empty_wp witStepSafeRo G25 sfBotCodeSpec
          (fold_prev_w (fs := [lk_decl_val, lk_cval_name, lk_cval_lparams, lk_cval_type,
            lk_ax_val_is_unsafe, lk_check_name, lean__expect_ok_rc, lean__check_constant_val,
            lean__add_axiom]) (extendFnEnv_xFree _ _ _ _) hDK16 (by decide))
          (fold_prev_w (fs := [lk_cval_name, lk_cval_lparams, lk_cval_type, lk_ax_val_is_unsafe,
            lk_check_name, lean__expect_ok_rc, lean__check_constant_val, lean__add_axiom])
            (extendFnEnv_xFree _ _ _ _) hDV17 (by decide)) xs m Q _ hs
  let G26b := extendFnEnv witStepSafeRo sfBotCodeSpec G26 lean__add_decl_tc_add_inductive
  have hInd26b : G26b.Has "lean__add_decl_tc_add_inductive"
      (lkTcAddInductiveExtSpec sfBotCodeSpec) :=
    ext_self_w (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lean__add_decl_tc_add_inductive_ext_wp witStepSafeRo G26 sfBotCodeSpec xs m Q _ hs
  let G27 := extendFnEnv witStepSafeRo sfBotCodeSpec G26b lean__add_decl
  have hBotM : SpecMono (as := [i64, i64, i64, i64, i32, i64]) (bs := [.bool, i32])
      (fun _ _ _ _ => False) :=
    fun _ _ _ _ _ _ h _ => False.elim h
  have hLdM := lkLeanAddDeclExtSpec_mono sfBotCodeSpec lkQuotInitTrueSpec_mono hAxM hBotM hBotM
    hBotM lkAddMutEmptySpec_mono
  have hLd27 : G27.Has "lean__add_decl"
      (lkLeanAddDeclExtSpec sfBotCodeSpec lkQuotInitTrueSpec
        (lkLeanAddAxiomGenSpec lkCheckCvDupSpec (fun _ _ _ _ => False))
        (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
        lkAddMutEmptySpec) :=
    ext_self_w (fun _ _ _ _ _ h => hLdM _ _ _ _ _ _ h fun _ _ hr => hr) fun xs m Q hs =>
      lean__add_decl_ext_wp witStepSafeRo G26b sfBotCodeSpec lkQuotInitTrueSpec_mono hAxM hBotM
        hBotM hBotM lkAddMutEmptySpec_mono
        (fold_prev_w (fs := [lk_decl_val, lk_cval_name, lk_cval_lparams, lk_cval_type,
          lk_ax_val_is_unsafe, lk_check_name, lean__expect_ok_rc, lean__check_constant_val,
          lean__add_axiom, lean__add_mutual, lean__add_decl_tc_add_inductive])
          (extendFnEnv_xFree _ _ _ _) hDK16 (by decide))
        (fold_prev_w (fs := [lean__check_constant_val, lean__add_axiom, lean__add_mutual,
          lean__add_decl_tc_add_inductive])
          (extendFnEnv_xFree _ _ _ _) hOk23 (by decide))
        (fold_prev_w (fs := [lk_decl_kind, lk_decl_val, lk_cval_name, lk_cval_lparams, lk_cval_type,
          lk_ax_val_is_unsafe, lk_check_name, lean__expect_ok_rc, lean__check_constant_val,
          lean__add_axiom, lean__add_mutual, lean__add_decl_tc_add_inductive])
          (extendFnEnv_xFree _ _ _ _) hQ15 (by decide))
        (fold_prev_w (fs := [lean__add_mutual, lean__add_decl_tc_add_inductive])
          (extendFnEnv_xFree _ _ _ _) hAx25 (by decide))
        (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
        (fun _ _ _ _ h => False.elim h)
        (ext_prev_w (extendFnEnv_xFree _ _ _ _) hMut26 (by decide)) hInd26b
        xs m Q _ hs
  let G28 := extendFnEnv witStepSafeRo sfBotCodeSpec G27 lk_env_add_decl
  have hAdM : SpecMono witAddDeclSpec :=
    fun _ _ _ _ _ _ h hi => lkCps_mono hLdM h fun _ _ h' => hi _ _ h'
  have hAd28 : G28.Has "lk_env_add_decl" witAddDeclSpec :=
    ext_self_w (fun _ _ _ _ _ h => hAdM _ _ _ _ _ _ h fun _ _ hr => hr) fun xs m Q hs =>
      lk_env_add_decl_wp witStepSafeRo G27 sfBotCodeSpec _ hLdM hLd27 xs m Q _ hs
  have hMal28 : G28.Has "c0_mheap_malloc" c0MheapMallocSpec :=
    fold_prev_w (fs := witRealC0TopFns.dropLast) hx0 hMal0 (by decide)
  have hFree28 : G28.Has "c0_mheap_free" c0MheapFreeSpec :=
    fold_prev_w (fs := witRealC0TopFns.dropLast) hx0 hFree0 (by decide)
  have hHkM := lkSfCheckDeclHooksSpec_mono (ro := witStepSafeRo)
    c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 hAdM
  exact ext_self_w (fun _ _ _ _ _ h => hHkM _ _ _ _ _ _ h fun _ _ hr => hr) fun xs m Q hs =>
    lk_sf_check_decl_hooks_wp witStepSafeRo G28 sfBotCodeSpec
      c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 hAdM hMal28 hFree28 hAd28 xs m Q _ hs

end

/-! ## 2. Concrete Finite-`Mem 64` MultiHeap & Object Builders (`mheap_run_w`, `rm.delCap = 16`) -/

private theorem mheap_run_w {fn : Fn} (hfn : fn ∈ c0MultiHeapMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    (hspec : c0MultiHeapEnv fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) :
    ∃ r m', Q r m' := by
  haveI : ModuleNoStackAlloc c0MultiHeapMod := ⟨by decide⟩
  have hsig : fn.sig ∈ c0MultiHeapMod.sigs := by
    simp only [Module.sigs, List.mem_append]; exact Or.inl (List.mem_map.mpr ⟨fn, hfn, rfl⟩)
  obtain ⟨_, _, _, res, _, hne, hok⟩ :=
    envTerminates_of_moduleOk c0MultiHeapMod_moduleOk rfl fn.name fn.as fn.rs xs m Q
      (fun _ _ _ _ => False) ⟨hsig, hspec⟩
  cases res with
  | outOfFuel => exact False.elim (hne rfl)
  | ub | exit _ _ _ => exact False.elim hok
  | ok r m' => exact ⟨r, m', hok⟩

private theorem mem_c0Mheap_w {f : Fn} (hf : f ∈ c0_mheap_fns) : f ∈ c0MultiHeapMod.fns := by
  rw [c0MultiHeapMod_fns]; exact List.mem_append_right _ hf

private theorem region_to_mheapSlot_w (mh : BitVec 64) {m : Mem 64} (hm : region mh 1552 m) :
    mheapSlot mh m := by
  rw [show (1552 : Nat) = 8 + (8 + (512 + (512 + 512))) from rfl] at hm
  rw [region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide)] at hm
  have e1 : mh + 8#64 + 8#64 = mh + 16#64 := by rw [BitVec.add_assoc]; rfl
  have e2 : mh + 16#64 + 512#64 = mh + 528#64 := by rw [BitVec.add_assoc]; rfl
  have e3 : mh + 528#64 + 512#64 = mh + 1040#64 := by rw [BitVec.add_assoc]; rfl
  rw [e1, e2, e3] at hm
  obtain ⟨m1, m2345, hu1, hd1, h1, h2345⟩ := sep_iff.mp hm
  obtain ⟨m2, m345, hu2, hd2, h2, h345⟩ := sep_iff.mp h2345
  obtain ⟨m3, m45, hu3, hd3, h3, h45⟩ := sep_iff.mp h345
  obtain ⟨m4, m5, hu4, hd4, h4, h5⟩ := sep_iff.mp h45
  obtain ⟨w1, hml1, hm1⟩ := region_to_array64 1 (by decide) h1
  obtain ⟨w2, hml2, hm2⟩ := region_to_array64 1 (by decide) h2
  obtain ⟨hs, hhs, hmh⟩ := region_to_array64 64 (by decide) h3
  obtain ⟨bs, hbs, hmb⟩ := region_to_array64 64 (by decide) h4
  obtain ⟨es, hes, hme⟩ := region_to_array64 64 (by decide) h5
  rcases w1 with _ | ⟨nr, _ | _⟩ <;> try cases hml1
  rcases w2 with _ | ⟨act, _ | _⟩ <;> try cases hml2
  rw [array64_cons, array64_nil, sep_emp] at hm1 hm2
  refine ⟨nr, act, hs, bs, es, hhs, hbs, hes, ?_⟩
  have hall : (cell64 mh nr ⋆ (cell64 (mh + 8#64) act ⋆
      (array64 (mh + 16#64) hs ⋆ (array64 (mh + 528#64) bs ⋆ array64 (mh + 1040#64) es)))) m :=
    sep_iff.mpr ⟨m1, m2345, hu1, hd1, hm1,
      sep_iff.mpr ⟨m2, m345, hu2, hd2, hm2,
        sep_iff.mpr ⟨m3, m45, hu3, hd3, hmh,
          sep_iff.mpr ⟨m4, m5, hu4, hd4, hmb, hme⟩⟩⟩⟩
  fperm hall

public theorem region_replace_w {a : BitVec 64} {n : Nat} {F P : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a n ⋆ F) m) (mNew : Mem 64) (hP : P mNew) (hReg : region a n mNew) :
    ∃ m', (P ⋆ F) m' := by
  obtain ⟨m1, m2, _, hd, ⟨bs1, hl1, rfl⟩, hF⟩ := sep_iff.mp hm
  obtain ⟨bs2, hl2, rfl⟩ := hReg
  have hd' : (bs2.At a).inter m2 = ∅ := by
    apply Std.ExtHashMap.ext_getElem?; intro k; rw [getElem?_empty]
    cases hk : ((bs2.At a).inter m2)[k]? with
    | none => rfl
    | some _ =>
      have hmem : k ∈ (bs2.At a).inter m2 :=
        Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl)
      rw [inter_eq, mem_inter_iff] at hmem
      have h1 : k ∈ bs1.At a := by
        obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs2 a k).mp hmem.1
        exact (mem_At_iff bs1 a _).mpr ⟨i, by omega, rfl⟩
      have hbad : k ∈ (bs1.At a).inter m2 := by rw [inter_eq, mem_inter_iff]; exact ⟨h1, hmem.2⟩
      rw [hd] at hbad; exact absurd hbad (by simp)
  exact ⟨(bs2.At a).union m2, sep_iff.mpr ⟨bs2.At a, m2, rfl, hd', hP, hF⟩⟩

private theorem wit_add_region_w (regs : List RegionEntry) {live : AllocMap}
    {F : Mem 64 → Prop} {base : BitVec 64} {m : Mem 64}
    (hlen : regs.length < mheapMaxRegions)
    (hbaseFit : base.toNat + 33500 < 2 ^ 64) (hpad0 : initPad base = 0)
    (hBnd : ∀ r ∈ regs, r.base.toNat + r.cap ≤ base.toNat)
    (hm : (MultiHeapInv witRt regs live ⋆ region base 33500 ⋆ F) m) :
    let rNew : RegionEntry :=
      { h := base + BitVec.ofNat 64 (initPad base), base := base, cap := 33500
        live := AllocMap.empty }
    ∃ m1 : Mem 64, (MultiHeapInv witRt (regs ++ [rNew]) live ⋆ F) m1 := by
  have hSat := c0MultiHeapEnv_sat.right
  have hcap33500 : (33500#64 : BitVec 64).toNat = 33500 := rfl
  let rNew : RegionEntry :=
    { h := base + BitVec.ofNat 64 (initPad base), base := base, cap := 33500
      live := AllocMap.empty }
  obtain ⟨⟨_, ⟨⟩⟩, m1, hm1⟩ := mheap_run_w (fn := c0_mheap_add_region)
    (mem_c0Mheap_w (by simp [c0_mheap_fns]))
    (has_c0_mheap_add_region hSat (witRt, base, 33500#64, ()) m
      (fun (_, ()) m1 => (MultiHeapInv witRt (regs ++ [rNew]) live ⋆ F) m1) _
      ⟨regs, live, F, by rw [hcap33500]; fperm hm, fun _ m1 hres => by
        rcases hres with ⟨_, hbad, _⟩ | ⟨_, _, _, _, _, _, hm1⟩
        · exfalso; rcases hbad with h1 | h2 | h3 | h4 | ⟨r, hr, hnd⟩
          · omega
          · exact absurd h2 (by decide)
          · rw [hcap33500] at h3; omega
          · rw [hcap33500, hpad0] at h4; unfold heapBytes pageStride at h4; omega
          · rw [hcap33500] at hnd; exact hnd (Or.inr (hBnd r hr))
        · rw [hcap33500] at hm1; exact hm1⟩)
  exact ⟨m1, hm1⟩

private theorem wit_add_and_alloc_w (regs : List RegionEntry) {live : AllocMap}
    {F : Mem 64 → Prop} {base sz : BitVec 64} {m : Mem 64}
    (hlen : regs.length < mheapMaxRegions)
    (hbaseFit : base.toNat + 33500 < 2 ^ 64) (hpad0 : initPad base = 0)
    (hBnd : ∀ r ∈ regs, r.base.toNat + r.cap ≤ base.toNat)
    (hszPos : 0 < sz.toNat) (hszLe : sz.toNat ≤ 512)
    (hm : (MultiHeapInv witRt regs live ⋆ region base 33500 ⋆ F) m) :
    ∃ (p : BitVec 64) (regs' : List RegionEntry) (m' : Mem 64),
      p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧ live p = none ∧
      p.toNat + allocCap sz.toNat < 2 ^ 64 ∧ p.toNat < base.toNat + 33500 ∧
      (∀ r ∈ regs', r.base.toNat + r.cap ≤ base.toNat + 33500) ∧
      regs'.length = regs.length + 1 ∧
      (MultiHeapInv witRt regs' (live.insert p (allocCap sz.toNat)) ⋆
       region p (allocCap sz.toNat) ⋆ F) m' := by
  have hSat := c0MultiHeapEnv_sat.right
  let rNew : RegionEntry :=
    { h := base + BitVec.ofNat 64 (initPad base), base := base, cap := 33500
      live := AllocMap.empty }
  obtain ⟨m1, hm1⟩ := wit_add_region_w regs hlen hbaseFit hpad0 hBnd hm
  obtain ⟨⟨p, ⟨⟩⟩, m2, hp0, hpal, hnw, hnone, regs', hgeom, hm2⟩ :=
    mheap_run_w (fn := c0_mheap_malloc) (mem_c0Mheap_w (by simp [c0_mheap_fns]))
      (has_c0_mheap_malloc hSat (witRt, sz, ()) m1
        (fun (p, ()) m2 => p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + allocCap sz.toNat < 2 ^ 64 ∧
          live p = none ∧ ∃ regs', SameRegionsGeom (regs ++ [rNew]) regs' ∧
            (MultiHeapInv witRt regs' (live.insert p (allocCap sz.toNat)) ⋆
             region p (allocCap sz.toNat) ⋆ F) m2) _
        ⟨regs ++ [rNew], live, F, hm1, fun p m2 hres => by
          rcases hres with ⟨_, hoom, _⟩ |
              ⟨regs', cap', hgeom, hp0, hpal, _, hcapAc, _, _, hnw, hnone, hm2⟩
          · exfalso
            have hrM : rNew ∈ regs ++ [rNew] := List.mem_append_right _ List.mem_cons_self
            exact not_mayOom_small_empty (by omega) (hoom rNew hrM)
          · subst hcapAc; exact ⟨hp0, hpal, hnw, hnone, regs', hgeom, hm2⟩⟩)
  have hpNs : isTaggedScalar p = false := by
    unfold isTaggedScalar; simp only [bne_eq_false_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
    change p.toNat % 2 = 0; omega
  have hlen' : regs'.length = regs.length + 1 := by have := hgeom.1; simp at this; omega
  have hBnd' : ∀ r ∈ regs', r.base.toNat + r.cap ≤ base.toNat + 33500 := by
    intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have hi0 : i < (regs ++ [rNew]).length := by rw [← hgeom.1]; exact hi
    have hgi := hgeom.2 i hi0 hi; have hmem0 := List.getElem_mem hi0
    rw [hgi.2.1, hgi.2.2]
    rcases List.mem_append.mp hmem0 with hL | hR
    · exact Nat.le_trans (hBnd _ hL) (Nat.le_add_right _ _)
    · rw [List.mem_singleton] at hR; rw [hR]; exact Nat.le_refl _
  have hpLt : p.toNat < base.toNat + 33500 := by
    obtain ⟨mA, _, _, _, hA, _⟩ := sep_iff.mp hm2
    obtain ⟨_, _, _, _, ⟨stM, hwfM, rfl, hmlM, _⟩, _⟩ := sep_iff.mp hA
    have hIn : multiLive stM.regs p = some (allocCap sz.toNat) := by
      rw [hmlM, AllocMap.insert_self]
    have hFind : ∀ (rs : List RegionEntry),
        (∀ r ∈ rs, r.Wf ∧ r.base.toNat + r.cap ≤ base.toNat + 33500) →
        multiLive rs p = some (allocCap sz.toNat) → p.toNat < base.toNat + 33500 := by
      intro rs; induction rs with
      | nil => intro _ h; cases h
      | cons r rs ih =>
        intro hall h; dsimp only [multiLive] at h
        cases hrp : r.live p with
        | some c =>
          have ⟨hrw, hrb⟩ := hall r List.mem_cons_self
          have hct := hrw.2.2.2.2.2 p c hrp
          exact Nat.lt_of_lt_of_le hct.2 hrb
        | none =>
          rw [hrp] at h
          exact ih (fun r' hr' => hall r' (List.mem_cons_of_mem _ hr')) h
    exact hFind stM.regs (fun r hr => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
      exact ⟨(hwfM.2.2.2.2.2.2.2 i hi).1, hBnd' _ (List.getElem_mem hi)⟩) hIn
  exact ⟨p, regs', m2, hp0, hpal, hpNs, hnone, hnw, hpLt, hBnd', hlen', hm2⟩

private theorem multiLive_some_of_mem_w :
    ∀ {rs : List RegionEntry} {r : RegionEntry} {p : BitVec 64} {c : Nat},
      r ∈ rs → r.live p = some c → ∃ c', multiLive rs p = some c'
  | [], _, _, _, h, _ => absurd h (List.not_mem_nil)
  | r0 :: rs, r, p, c, hmem, hrp => by
    dsimp only [multiLive]
    cases h0 : r0.live p with
    | some c0 => exact ⟨c0, rfl⟩
    | none =>
      rcases List.mem_cons.mp hmem with rfl | htl
      · rw [hrp] at h0; cases h0
      · exact multiLive_some_of_mem_w htl hrp

/-- Two fresh 33500 B regions at `0x200000#64` and `0x220000#64` guarantee ZERO OOM for BOTH
`c0_mheap_malloc(40)` AND `c0_mheap_malloc(56)`! -/
public theorem not_oom_of_two_fresh_regions_w {ctxRaw : BitVec 64} {ctxCap sz : Nat}
    {regs0 regs1 : List RegionEntry} {live0 : AllocMap} {R : Mem 64 → Prop} {m : Mem 64}
    (hsz : sz ≤ 128)
    (h1 : ∃ i, ∃ hi : i < regs0.length,
      (regs0[i]'hi).base = 0x200000#64 ∧ (regs0[i]'hi).cap = 33500)
    (h2 : ∃ j, ∃ hj : j < regs0.length,
      (regs0[j]'hj).base = 0x220000#64 ∧ (regs0[j]'hj).cap = 33500)
    (hliveLt : ∀ p c, live0 p = some c → p.toNat < 0x200000)
    (hgeom : SameRegionsGeom regs0 regs1)
    (hm : (MultiHeapInv witRt regs1 (live0.insert ctxRaw ctxCap) ⋆ R) m) :
    ¬ MultiMayOom regs1 sz := by
  intro hoom
  obtain ⟨mA, _, _, _, ⟨stM, hwfM, rfl, hmlM, _⟩, _⟩ := sep_iff.mp hm
  obtain ⟨i, hi, hb1, hc1⟩ := h1
  obtain ⟨j, hj, hb2, hc2⟩ := h2
  have hi1 : i < stM.regs.length := hgeom.1 ▸ hi
  have hj1 : j < stM.regs.length := hgeom.1 ▸ hj
  let rA := stM.regs[i]'hi1
  let rB := stM.regs[j]'hj1
  have hrAWf : rA.Wf := (hwfM.2.2.2.2.2.2.2 i hi1).1
  have hrBWf : rB.Wf := (hwfM.2.2.2.2.2.2.2 j hj1).1
  have hrABase : rA.base = 0x200000#64 := (hgeom.2 i hi hi1).2.1.trans hb1
  have hrACap : rA.cap = 33500 := (hgeom.2 i hi hi1).2.2.trans hc1
  have hrBBase : rB.base = 0x220000#64 := (hgeom.2 j hj hj1).2.1.trans hb2
  have hrBCap : rB.cap = 33500 := (hgeom.2 j hj hj1).2.2.trans hc2
  have hEmptyKill : ∀ (r : RegionEntry), r ∈ stM.regs → r.live = AllocMap.empty →
      initPad r.base = 0 → r.cap = 33500 → r.h = r.base + BitVec.ofNat 64 (initPad r.base) →
      False := fun r hrm hle hpad hrc hrh => by
    have hmo := hoom r hrm; rw [hle, hrc, hrh, hpad] at hmo
    exact not_mayOom_small_empty (by omega) hmo
  by_cases hInA : 0x200000 ≤ ctxRaw.toNat ∧ ctxRaw.toNat < 0x200000 + 33500
  · have hBEmpty : rB.live = AllocMap.empty := by
      funext p; cases hp : rB.live p with
      | none => rfl
      | some c =>
        exfalso
        have hct := hrBWf.2.2.2.2.2 p c hp
        dsimp only [RegionEntry.contains] at hct
        rw [hrBBase, hrBCap] at hct
        change 0x220000 ≤ p.toNat ∧ p.toNat < 0x220000 + 33500 at hct
        have ⟨c', hml⟩ := multiLive_some_of_mem_w (List.getElem_mem hj1) hp
        rw [hmlM] at hml
        have hpNe : p ≠ ctxRaw := fun heq => by subst heq; omega
        rw [AllocMap.insert_ne _ hpNe] at hml
        have hlt := hliveLt p c' hml; omega
    exact hEmptyKill rB (List.getElem_mem hj1) hBEmpty (by rw [hrBBase]; decide) hrBCap hrBWf.2.1
  · have hAEmpty : rA.live = AllocMap.empty := by
      funext p; cases hp : rA.live p with
      | none => rfl
      | some c =>
        exfalso
        have hct := hrAWf.2.2.2.2.2 p c hp
        dsimp only [RegionEntry.contains] at hct
        rw [hrABase, hrACap] at hct
        change 0x200000 ≤ p.toNat ∧ p.toNat < 0x200000 + 33500 at hct
        have ⟨c', hml⟩ := multiLive_some_of_mem_w (List.getElem_mem hi1) hp
        rw [hmlM] at hml
        have hpNe : p ≠ ctxRaw := fun heq => by
          subst heq; exact hInA ⟨hct.1, hct.2⟩
        rw [AllocMap.insert_ne _ hpNe] at hml
        have hlt := hliveLt p c' hml; omega
    exact hEmptyKill rA (List.getElem_mem hi1) hAEmpty (by rw [hrABase]; decide) hrACap hrAWf.2.1

public theorem ctorObj_mem_bytes_w {p : BitVec 64} {hdr : LeanObjHdr} {cap : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (hfit : 8 + objs.length * 8 + sc.length ≤ cap) (hcapLt : cap < 2 ^ 64) :
    let o : LkHeapObj := ⟨hdr, cap, .ctor objs sc⟩
    ∃ mObj : Mem 64, o.atPtr p mObj ∧ region p cap mObj := by
  let padLen := cap - (8 + objs.length * 8 + sc.length)
  let bsH := LeanObjHdr.bytesRep.toBytes hdr
  let bsO := bytes64 objs
  let bsP : List UInt8 := List.replicate padLen 0
  let bsAll := bsH ++ bsO ++ sc ++ bsP
  have hH : bsH.length = 8 := LeanObjHdr.bytesRep.toBytes_length hdr
  have hO : bsO.length = objs.length * 8 := by rw [bytes64_length, Nat.mul_comm]
  have hP : bsP.length = padLen := List.length_replicate
  have hAllLen : bsAll.length = cap := by
    simp only [bsAll, List.length_append, hH, hO, hP, padLen]; omega
  refine ⟨bsAll.At p, ?_, ⟨bsAll, hAllLen, rfl⟩⟩
  have hSep : (bytes p bsH ⋆ bytes (p + 8#64) bsO ⋆
      bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
      bytes (p + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length)) bsP) (bsAll.At p) := by
    have h0 : bytes p ((bsH ++ bsO ++ sc) ++ bsP) (bsAll.At p) := rfl
    have hspA := Mem.At_append_sep (bsH ++ bsO ++ sc) bsP p (by simp [hH, hO, hP, padLen]; omega)
    have hl1 : (bsH ++ bsO ++ sc).length = 8 + objs.length * 8 + sc.length := by
      simp only [List.length_append, hH, hO]
    rw [hl1] at hspA
    have hspB := Mem.At_append_sep (bsH ++ bsO) sc p (by simp [hH, hO]; omega)
    have hl2 : (bsH ++ bsO).length = 8 + objs.length * 8 := by
      simp only [List.length_append, hH, hO]
    rw [hl2] at hspB
    have hspC := Mem.At_append_sep bsH bsO p (by simp [hH, hO]; omega)
    rw [hH] at hspC
    unfold bytes at h0 ⊢
    rw [hspA, hspB, hspC] at h0; fperm h0
  dsimp only [LkHeapObj.atPtr, LkObjPayload.atPtr]
  have hHdr : bytes p bsH = LeanObjHdr.bytesRep.atPtr p hdr :=
    (LeanObjHdr.bytesRep.atPtr_eq_bytes p hdr).symm
  have hArr : bytes (p + 8#64) bsO = array64 (p + 8#64) objs := by
    funext m; exact propext ⟨fun h => by rw [← h]; exact array64_bytes _ _ (by omega),
      fun h => by
        have hb := array64_bytes (p + 8#64) objs (by omega)
        have hdet : ∀ {a : BitVec 64} {xs : List (BitVec 64)} {m1 m2 : Mem 64},
            array64 a xs m1 → array64 a xs m2 → m1 = m2 := by
          intro a xs; induction xs generalizing a with
          | nil => intro _ _ h1 h2; exact (emp_iff.mp h1).trans (emp_iff.mp h2).symm
          | cons x xs ih =>
            intro _ _ h1 h2
            obtain ⟨a1, a2, rfl, _, ha1, ha2⟩ := sep_iff.mp h1
            obtain ⟨b1, b2, rfl, _, hb1, hb2⟩ := sep_iff.mp h2
            have e1 : a1 = b1 := ha1.symm.trans hb1
            rw [e1, ih ha2 hb2]
        exact hdet hb h⟩
  rw [hHdr, hArr] at hSep
  have hReg : ∀ mP, bytes (p + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length)) bsP mP →
      region (p + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length)) padLen mP :=
    fun _ hp => ⟨bsP, hP, hp.symm⟩
  have hFin := sep_mono hReg (by fperm hSep)
  fperm hFin

public theorem envSlots_mem_bytes_w {p : BitVec 64} {slots : List LkEnvSlot}
    (hlen : slots.length * 32 < 2 ^ 64) :
    ∃ mS : Mem 64, lkEnvSlots p slots mS ∧ region p (slots.length * 32) mS := by
  induction slots generalizing p with
  | nil =>
    exact ⟨∅, emp_iff.mpr rfl, by change region p 0 ∅; rw [region_zero]; exact emp_iff.mpr rfl⟩
  | cons s ss ih =>
    have hlt : ss.length * 32 < 2 ^ 64 := by simp at hlen; omega
    obtain ⟨mTl, hTl, ⟨bsTl, hbsTl, rfl⟩⟩ := ih (p := p + 32#64) hlt
    let bsS := bytes64 [s.name, s.hash, s.cinfo, s.state]
    have hbsS : bsS.length = 32 := by simp [bsS, bytes64_length]
    have hAtS : s.atPtr p (bsS.At p) := by
      have h := array64_bytes p [s.name, s.hash, s.cinfo, s.state] (by simp)
      rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at h
      change (cell64 p s.name ⋆ (cell64 (p + 8#64) s.hash ⋆
        (cell64 (p + 8#64 + 8#64) s.cinfo ⋆ cell64 (p + 8#64 + 8#64 + 8#64) s.state))) _ at h
      rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
        show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at h
      unfold LkEnvSlot.atPtr; fperm h
    have hSp := Mem.At_append_sep bsS bsTl p (by simp [hbsS, hbsTl] at hlen ⊢; omega)
    rw [hbsS] at hSp
    have hComb : (bytes p bsS ⋆ bytes (p + 32#64) bsTl) ((bsS ++ bsTl).At p) := by
      have h0 : bytes p (bsS ++ bsTl) ((bsS ++ bsTl).At p) := rfl
      unfold bytes at h0 ⊢; rwa [hSp] at h0
    have hSlot : (s.atPtr p ⋆ lkEnvSlots (p + 32#64) ss) ((bsS ++ bsTl).At p) := by
      have h1 := sep_mono (P := bytes p bsS) (fun _ hx => hx ▸ hAtS) hComb
      have h2 := sep_mono (P := bytes (p + 32#64) bsTl) (fun _ hx => hx ▸ hTl) (by fperm h1)
      fperm h2
    exact ⟨(bsS ++ bsTl).At p, hSlot, ⟨bsS ++ bsTl, by simp [hbsS, hbsTl]; omega, rfl⟩⟩

public theorem envStruct_mem_bytes_w (envRaw es cap len tombs : BitVec 64) (qi tl : BitVec 32)
    (ver upGen : BitVec 64) :
    ∃ mE : Mem 64, lkEnvFullMem envRaw es cap len tombs qi tl ver 0#64 upGen mE ∧
      region envRaw 64 mE := by
  let b1 := bytes64 [es, cap, len, tombs]
  let b2 := bytesOf (t := i32) [qi, tl]
  let b3 := bytes64 [ver, 0#64, upGen]
  have hb1 : b1.length = 32 := by simp [b1, bytes64_length]
  have hb2 : b2.length = 8 := by simp [b2, bytesOf, Ty.bytes, Ty.size]
  have hb3 : b3.length = 24 := by simp [b3, bytes64_length]
  have h1 : (cell64 envRaw es ⋆ cell64 (envRaw + 8#64) cap ⋆ cell64 (envRaw + 16#64) len ⋆
      cell64 (envRaw + 24#64) tombs) (b1.At envRaw) := by
    have h := array64_bytes envRaw [es, cap, len, tombs] (by simp)
    rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at h
    change (cell64 envRaw es ⋆ (cell64 (envRaw + 8#64) cap ⋆
      (cell64 (envRaw + 8#64 + 8#64) len ⋆ cell64 (envRaw + 8#64 + 8#64 + 8#64) tombs))) _ at h
    rw [show envRaw + 8#64 + 8#64 = envRaw + 16#64 by rw [BitVec.add_assoc]; rfl,
      show envRaw + 16#64 + 8#64 = envRaw + 24#64 by rw [BitVec.add_assoc]; rfl] at h; fperm h
  have h2 : (cell (t := i32) (envRaw + 32#64) qi ⋆ cell (t := i32) (envRaw + 36#64) tl)
      (b2.At (envRaw + 32#64)) := by
    have h := array_bytes (t := i32) (envRaw + 32#64) [qi, tl] (by simp [Ty.bytes, Ty.size])
    rw [array_cons, array_cons, array_nil, sep_emp] at h
    change (cell (t := i32) (envRaw + 32#64) qi ⋆ cell (t := i32) (envRaw + 32#64 + 4#64) tl) _ at h
    rw [show envRaw + 32#64 + 4#64 = envRaw + 36#64 by rw [BitVec.add_assoc]; rfl] at h; exact h
  have h3 : (cell64 (envRaw + 40#64) ver ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
      cell64 (envRaw + 56#64) upGen) (b3.At (envRaw + 40#64)) := by
    have h := array64_bytes (envRaw + 40#64) [ver, 0#64, upGen] (by simp)
    rw [array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at h
    change (cell64 (envRaw + 40#64) ver ⋆ (cell64 (envRaw + 40#64 + 8#64) 0#64 ⋆
      cell64 (envRaw + 40#64 + 8#64 + 8#64) upGen)) _ at h
    rw [show envRaw + 40#64 + 8#64 = envRaw + 48#64 by rw [BitVec.add_assoc]; rfl,
      show envRaw + 48#64 + 8#64 = envRaw + 56#64 by rw [BitVec.add_assoc]; rfl] at h; fperm h
  have hSp12 := Mem.At_append_sep b1 b2 envRaw (by omega)
  have hSpAll := Mem.At_append_sep (b1 ++ b2) b3 envRaw (by simp [hb1, hb2, hb3])
  rw [hb1] at hSp12; rw [show (b1 ++ b2).length = 40 by simp [hb1, hb2]] at hSpAll
  have hComb : (bytes envRaw b1 ⋆ bytes (envRaw + 32#64) b2 ⋆ bytes (envRaw + 40#64) b3)
      (((b1 ++ b2) ++ b3).At envRaw) := by
    have h0 : bytes envRaw ((b1 ++ b2) ++ b3) (((b1 ++ b2) ++ b3).At envRaw) := rfl
    unfold bytes at h0 ⊢; rwa [hSpAll, hSp12] at h0
  have s1 := sep_mono (P := bytes envRaw b1) (fun _ hx => hx ▸ h1) (by fperm hComb)
  have s2 := sep_mono (P := bytes (envRaw + 32#64) b2) (fun _ hx => hx ▸ h2) (by fperm s1)
  have s3 := sep_mono (P := bytes (envRaw + 40#64) b3) (fun _ hx => hx ▸ h3) (by fperm s2)
  refine ⟨((b1 ++ b2) ++ b3).At envRaw, ?_, ⟨(b1 ++ b2) ++ b3, by simp [hb1, hb2, hb3], rfl⟩⟩
  unfold lkEnvFullMem lkEnvStructMem; fperm s3

public theorem tcInit_mem_bytes_w (st : DecodeSt) (stRaw rt envRaw ngPfx envVer : BitVec 64) :
    ∃ mT : Mem 64, (LkDecodeTcStateData.init ngPfx envVer).mem st stRaw rt 0#64 envRaw mT ∧
      region stRaw 216 mT := by
  let ws : List (BitVec 64) :=
    [rt, 0#64, envRaw, ngPfx, 0#64,
     0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
     0#64, 0#64, 0#64, 0#64, 0#64, 0#64, envVer]
  have hlen : ws.length = 27 := rfl
  have hArr := array64_bytes stRaw ws (by simp [hlen])
  have hmem : TypeChecker.EngineWpState.lkTcStateMem stRaw rt 0#64 envRaw ngPfx 0#64
      0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
      0#64 0#64 0#64 0#64 0#64 0#64 envVer ((bytes64 ws).At stRaw) := by
    dsimp only [ws] at hArr
    simp only [array64_cons, array64_nil, sep_emp] at hArr
    have ha : ∀ (a b c : BitVec 64), a + b + c = a + (b + c) := fun a b c => BitVec.add_assoc a b c
    simp only [ha] at hArr
    unfold TypeChecker.EngineWpState.lkTcStateMem lkNameGenMem
      TypeChecker.EngineWpState.lkExprMapMem TypeChecker.EngineWpState.lkExprPsetMem
    simp only [ha]
    fperm hArr
  exact ⟨(bytes64 ws).At stRaw, LkDecodeTcStateData.init_mem st hmem,
    ⟨bytes64 ws, by simp [bytes64_length, hlen], rfl⟩⟩

public theorem rtMeta_mem_bytes_w (rt : BitVec 64) (rm : LkRtMeta) :
    ∃ mR : Mem 64, lkRtMetaMem rt rm mR ∧ region (rt + 1552#64) 48 mR := by
  let ws : List (BitVec 64) :=
    [rm.delStack, BitVec.ofNat 64 rm.delLen, BitVec.ofNat 64 rm.delCap,
     BitVec.ofNat 64 rm.liveObjs, BitVec.ofNat 64 rm.liveMpzLimbs, BitVec.ofNat 64 rm.oomDrops]
  have hArr := array64_bytes (rt + 1552#64) ws (by simp [ws])
  dsimp only [ws] at hArr
  simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at hArr
  refine ⟨(bytes64 ws).At (rt + 1552#64), ?_, ⟨bytes64 ws, by simp [bytes64_length, ws], rfl⟩⟩
  unfold lkRtMetaMem; fperm hArr

/-- Concrete `0`-hyp MultiHeap foundation with `8` disjoint regions:
- `0x100000..0x1E0000`: 6 regions allocating `delStack` (128 B → `rm.delCap = 16 > 0`),
  `pMut` (16 B), `pSort` (32 B), `pCval` (32 B), `pAxVal` (32 B), `pAxDecl` (16 B), and
  `pSlots` (512 B, 16-slot env table);
- `0x200000#64` and `0x220000#64`: 2 fresh empty 33500 B regions ensuring BOTH
  `c0_mheap_malloc(40)` and `c0_mheap_malloc(56)` succeed unconditionally with ZERO OOM! -/
public theorem wit_base_9reg_heap :
    ∃ (pDs pMut pSort pCval pAxVal pAxDecl pSlots : BitVec 64)
      (regs : List RegionEntry) (m : Mem 64),
      let live :=
        (((((AllocMap.empty.insert pDs 128).insert pMut 16).insert pSort 32).insert
          pCval 32).insert pAxVal 32).insert pAxDecl 16 |>.insert pSlots 512
      pDs ≠ 0#64 ∧ pDs.toNat % 16 = 0 ∧ pDs.toNat + 128 < 2 ^ 64 ∧ pDs.toNat < 0x200000 ∧
      pMut ≠ 0#64 ∧ pMut.toNat % 16 = 0 ∧ isTaggedScalar pMut = false ∧ pMut.toNat < 0x200000 ∧
      pSort ≠ 0#64 ∧ pSort.toNat % 16 = 0 ∧ isTaggedScalar pSort = false ∧ pSort.toNat < 0x200000 ∧
      pCval ≠ 0#64 ∧ pCval.toNat % 16 = 0 ∧ isTaggedScalar pCval = false ∧ pCval.toNat < 0x200000 ∧
      pAxVal ≠ 0#64 ∧ pAxVal.toNat % 16 = 0 ∧ isTaggedScalar pAxVal = false ∧
        pAxVal.toNat < 0x200000 ∧
      pAxDecl ≠ 0#64 ∧ pAxDecl.toNat % 16 = 0 ∧ isTaggedScalar pAxDecl = false ∧
        pAxDecl.toNat < 0x200000 ∧
      pSlots ≠ 0#64 ∧ pSlots.toNat % 16 = 0 ∧ pSlots.toNat + 512 < 2 ^ 64 ∧
        pSlots.toNat < 0x200000 ∧
      [pDs, pMut, pSort, pCval, pAxVal, pAxDecl, pSlots].Nodup ∧
      (∃ i, ∃ hi : i < regs.length,
        (regs[i]'hi).base = 0x200000#64 ∧ (regs[i]'hi).cap = 33500 ∧
        (regs[i]'hi).live = AllocMap.empty) ∧
      (∃ j, ∃ hj : j < regs.length,
        (regs[j]'hj).base = 0x220000#64 ∧ (regs[j]'hj).cap = 33500 ∧
        (regs[j]'hj).live = AllocMap.empty) ∧
      (MultiHeapInv witRt regs live ⋆
       region (witRt + 1552#64) 48 ⋆ region witEnvRaw 64 ⋆ region witStRaw 216 ⋆
       region pDs 128 ⋆ region pMut 16 ⋆ region pSort 32 ⋆ region pCval 32 ⋆
       region pAxVal 32 ⋆ region pAxDecl 16 ⋆ region pSlots 512) m := by
  -- Combine all 13 strictly ordered disjoint byte blocks via a single `List.At` split:
  have hMk : ∀ (xs : List (BitVec 64 × Nat)),
      (∀ i (hi : i + 1 < xs.length),
        (xs[i]'(by omega)).1.toNat + (xs[i]'(by omega)).2 ≤ (xs[i + 1]'hi).1.toNat) →
      (∀ x ∈ xs, x.1.toNat + x.2 < 2 ^ 64) →
      ∃ m : Mem 64, (xs.foldr (fun x acc => region x.1 x.2 ⋆ acc) emp) m := by
    intro xs; induction xs with
    | nil => intro _ _; exact ⟨∅, emp_iff.mpr rfl⟩
    | cons x xs ih =>
      intro hord hfit
      have hord' : ∀ i (hi : i + 1 < xs.length),
          (xs[i]'(by omega)).1.toNat + (xs[i]'(by omega)).2 ≤ (xs[i + 1]'hi).1.toNat :=
        fun i hi => hord (i + 1) (by simpa using hi)
      obtain ⟨mTl, hmTl⟩ := ih hord' (fun y hy => hfit y (List.mem_cons_of_mem _ hy))
      have hAllGe : ∀ y ∈ xs, x.1.toNat + x.2 ≤ y.1.toNat := by
        intro y hy; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
        have hstep : ∀ n (hn : n < xs.length), x.1.toNat + x.2 ≤ (xs[n]'hn).1.toNat := by
          intro n; induction n with
          | zero => intro hn; exact hord 0 (by simpa using hn)
          | succ n ihn =>
            intro hn
            have h1 := ihn (by omega)
            have h2 := hord' n (by simpa using hn)
            omega
        exact hstep k hk
      have hDomTl : ∀ q ∈ mTl, x.1.toNat + x.2 ≤ q.toNat := by
        have hgo : ∀ (ys : List (BitVec 64 × Nat)) (my : Mem 64),
            (∀ y ∈ ys, x.1.toNat + x.2 ≤ y.1.toNat ∧ y.1.toNat + y.2 < 2 ^ 64) →
            (ys.foldr (fun y acc => region y.1 y.2 ⋆ acc) emp) my →
            ∀ q ∈ my, x.1.toNat + x.2 ≤ q.toNat := by
          intro ys; induction ys with
          | nil => intro my _ hm q hq; rw [emp_iff.mp hm] at hq; simp at hq
          | cons y ys ihy =>
            intro my hya hm q hq
            obtain ⟨m1, m2, rfl, _, ⟨bs, hbs, rfl⟩, h2⟩ := sep_iff.mp hm
            rcases (Std.ExtHashMap.mem_union_iff.mp hq) with hq1 | hq2
            · obtain ⟨idx, hidx, rfl⟩ := (mem_At_iff bs y.1 q).mp hq1
              have ⟨hge, hlt⟩ := hya y List.mem_cons_self
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega)]
              omega
            · exact ihy m2 (fun z hz => hya z (List.mem_cons_of_mem _ hz)) h2 q hq2
        exact hgo xs mTl (fun y hy => ⟨hAllGe y hy, hfit y (List.mem_cons_of_mem _ hy)⟩) hmTl
      let mX := (List.replicate x.2 (0 : UInt8)).At x.1
      have hfitX : x.1.toNat + x.2 < 2 ^ 64 := hfit x List.mem_cons_self
      have hdisj : mX.inter mTl = ∅ := by
        apply Std.ExtHashMap.ext_getElem?; intro k; rw [getElem?_empty]
        cases hk : (mX.inter mTl)[k]? with
        | none => rfl
        | some _ =>
          have hmem : k ∈ mX.inter mTl :=
            Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl)
          rw [inter_eq, mem_inter_iff] at hmem
          obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ x.1 k).mp hmem.1
          rw [List.length_replicate] at hi
          have hge := hDomTl _ hmem.2
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at hge
          omega
      exact ⟨mX.union mTl, sep_iff.mpr ⟨mX, mTl, rfl, hdisj,
        ⟨List.replicate x.2 0, List.length_replicate, rfl⟩, hmTl⟩⟩
  let blocks : List (BitVec 64 × Nat) :=
    [(witRt, 1552), (witRt + 1552#64, 48), (witEnvRaw, 64), (witStRaw, 216),
     (0x100000#64, 33500), (0x120000#64, 33500), (0x140000#64, 33500),
     (0x160000#64, 33500), (0x180000#64, 33500), (0x1A0000#64, 33500),
     (0x1C0000#64, 33500), (0x200000#64, 33500), (0x220000#64, 33500)]
  have hOrdBlocks : ∀ i (hi : i + 1 < blocks.length),
      (blocks[i]'(by omega)).1.toNat + (blocks[i]'(by omega)).2 ≤ (blocks[i + 1]'hi).1.toNat := by
    intro i hi
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
      simp only [blocks, List.getElem_cons_zero, List.getElem_cons_succ]; decide
    | n + 12 => simp only [blocks, List.length_cons, List.length_nil] at hi; omega
  obtain ⟨m0, hm0⟩ := hMk blocks hOrdBlocks (by decide)
  dsimp only [blocks, List.foldr] at hm0; rw [sep_emp] at hm0
  have hSat := c0MultiHeapEnv_sat.right
  have hmr : mheapMaxRegions = 64 := rfl
  have h0l : ([] : List RegionEntry).length = 0 := rfl
  obtain ⟨⟨⟩, mInit, hmInit⟩ := mheap_run_w (fn := c0_mheap_init)
    (mem_c0Mheap_w (by simp [c0_mheap_fns]))
    (has_c0_mheap_init hSat (witRt, ()) m0
      (fun () m1 => (MultiHeapInv witRt [] AllocMap.empty ⋆
        region (witRt + 1552#64) 48 ⋆ region witEnvRaw 64 ⋆ region witStRaw 216 ⋆
        region 0x100000#64 33500 ⋆ region 0x120000#64 33500 ⋆ region 0x140000#64 33500 ⋆
        region 0x160000#64 33500 ⋆ region 0x180000#64 33500 ⋆ region 0x1A0000#64 33500 ⋆
        region 0x1C0000#64 33500 ⋆ region 0x200000#64 33500 ⋆ region 0x220000#64 33500) m1) _
      ⟨region (witRt + 1552#64) 48 ⋆ region witEnvRaw 64 ⋆ region witStRaw 216 ⋆
        region 0x100000#64 33500 ⋆ region 0x120000#64 33500 ⋆ region 0x140000#64 33500 ⋆
        region 0x160000#64 33500 ⋆ region 0x180000#64 33500 ⋆ region 0x1A0000#64 33500 ⋆
        region 0x1C0000#64 33500 ⋆ region 0x200000#64 33500 ⋆ region 0x220000#64 33500,
       sep_mono (fun _ hr => region_to_mheapSlot_w witRt hr) (by fperm hm0),
       fun m1 hm1 => by dsimp only; fperm hm1⟩)
  -- Allocate 7 blocks on 7 disjoint regions (< 0x200000):
  obtain ⟨pDs, rg1, m1, hDs0, hDsAl, _, _, hDsNw, hDsLt, hB1, hL1, hm1⟩ :=
    wit_add_and_alloc_w [] (base := 0x100000#64) (sz := 128#64) (by decide) (by decide)
      (by decide) (by simp) (by decide) (by decide) (by fperm hmInit)
  have hAc128 : allocCap (128#64 : BitVec 64).toNat = 128 := by decide
  rw [hAc128] at hDsNw hm1
  obtain ⟨pMut, rg2, m2, hMut0, hMutAl, hMutNs, hMutN, _, hMutLt, hB2, hL2, hm2⟩ :=
    wit_add_and_alloc_w rg1 (base := 0x120000#64) (sz := 16#64) (by omega) (by decide) (by decide)
      (fun r hr => Nat.le_trans (hB1 r hr) (by decide)) (by decide) (by decide) (by fperm hm1)
  have hAc16 : allocCap (16#64 : BitVec 64).toNat = 16 := by decide
  rw [hAc16] at hm2
  obtain ⟨pSort, rg3, m3, hSort0, hSortAl, hSortNs, hSortN, _, hSortLt, hB3, hL3, hm3⟩ :=
    wit_add_and_alloc_w rg2 (base := 0x140000#64) (sz := 24#64) (by omega) (by decide) (by decide)
      (fun r hr => Nat.le_trans (hB2 r hr) (by decide)) (by decide) (by decide) (by fperm hm2)
  have hAc24 : allocCap (24#64 : BitVec 64).toNat = 32 := by decide
  rw [hAc24] at hm3
  obtain ⟨pCval, rg4, m4, hCv0, hCvAl, hCvNs, hCvN, _, hCvLt, hB4, hL4, hm4⟩ :=
    wit_add_and_alloc_w rg3 (base := 0x160000#64) (sz := 32#64) (by omega) (by decide) (by decide)
      (fun r hr => Nat.le_trans (hB3 r hr) (by decide)) (by decide) (by decide) (by fperm hm3)
  have hAc32 : allocCap (32#64 : BitVec 64).toNat = 32 := by decide
  rw [hAc32] at hm4
  obtain ⟨pAxVal, rg5, m5, hAv0, hAvAl, hAvNs, hAvN, _, hAvLt, hB5, hL5, hm5⟩ :=
    wit_add_and_alloc_w rg4 (base := 0x180000#64) (sz := 17#64) (by omega) (by decide) (by decide)
      (fun r hr => Nat.le_trans (hB4 r hr) (by decide)) (by decide) (by decide) (by fperm hm4)
  have hAc17 : allocCap (17#64 : BitVec 64).toNat = 32 := by decide
  rw [hAc17] at hm5
  obtain ⟨pAxDecl, rg6, m6, hAd0, hAdAl, hAdNs, hAdN, _, hAdLt, hB6, hL6, hm6⟩ :=
    wit_add_and_alloc_w rg5 (base := 0x1A0000#64) (sz := 16#64) (by omega) (by decide) (by decide)
      (fun r hr => Nat.le_trans (hB5 r hr) (by decide)) (by decide) (by decide) (by fperm hm5)
  rw [hAc16] at hm6
  obtain ⟨pSlots, rg7, m7, hSl0, hSlAl, _, hSlN, hSlNw, hSlLt, hB7, hL7, hm7⟩ :=
    wit_add_and_alloc_w rg6 (base := 0x1C0000#64) (sz := 512#64) (by omega) (by decide) (by decide)
      (fun r hr => Nat.le_trans (hB6 r hr) (by decide)) (by decide) (by decide) (by fperm hm6)
  have hAc512 : allocCap (512#64 : BitVec 64).toNat = 512 := by decide
  rw [hAc512] at hSlNw hm7
  -- Add the 2 fresh empty 33500 B regions at `0x200000#64` and `0x220000#64`:
  obtain ⟨m8, hm8⟩ := wit_add_region_w rg7 (base := 0x200000#64) (by omega) (by decide)
    (by decide) (fun r hr => Nat.le_trans (hB7 r hr) (by decide)) (by fperm hm7)
  let rFreshA : RegionEntry :=
    { h := 0x200000#64 + BitVec.ofNat 64 (initPad 0x200000#64)
      base := 0x200000#64, cap := 33500, live := AllocMap.empty }
  have hB8 : ∀ r ∈ rg7 ++ [rFreshA],
      r.base.toNat + r.cap ≤ (0x220000#64 : BitVec 64).toNat := by
    intro r hr; rcases List.mem_append.mp hr with hL | hR
    · exact Nat.le_trans (hB7 r hL) (by decide)
    · rw [List.mem_singleton] at hR; rw [hR]; decide
  obtain ⟨m9, hm9⟩ := wit_add_region_w (rg7 ++ [rFreshA]) (base := 0x220000#64)
    (by simp; omega) (by decide) (by decide) hB8 (by fperm hm8)
  have hnd7 : [pDs, pMut, pSort, pCval, pAxVal, pAxDecl, pSlots].Nodup := by
    have hIns : ∀ {L : AllocMap} {a b : BitVec 64} {c : Nat},
        (L.insert a c) b = none → b ≠ a ∧ L b = none := by
      intro L a b c h
      have hne : b ≠ a := fun heq => by subst heq; simp [AllocMap.insert] at h
      exact ⟨hne, by rwa [AllocMap.insert_ne _ hne] at h⟩
    have h1 := (hIns hMutN).1
    obtain ⟨h2b, h2r⟩ := hIns hSortN; have h2a := (hIns h2r).1
    obtain ⟨h3c, h3r1⟩ := hIns hCvN; obtain ⟨h3b, h3r2⟩ := hIns h3r1; have h3a := (hIns h3r2).1
    obtain ⟨h4d, h4r1⟩ := hIns hAvN; obtain ⟨h4c, h4r2⟩ := hIns h4r1
    obtain ⟨h4b, h4r3⟩ := hIns h4r2; have h4a := (hIns h4r3).1
    obtain ⟨h5e, h5r1⟩ := hIns hAdN; obtain ⟨h5d, h5r2⟩ := hIns h5r1
    obtain ⟨h5c, h5r3⟩ := hIns h5r2; obtain ⟨h5b, h5r4⟩ := hIns h5r3; have h5a := (hIns h5r4).1
    obtain ⟨h6f, h6r1⟩ := hIns hSlN; obtain ⟨h6e, h6r2⟩ := hIns h6r1
    obtain ⟨h6d, h6r3⟩ := hIns h6r2; obtain ⟨h6c, h6r4⟩ := hIns h6r3
    obtain ⟨h6b, h6r5⟩ := hIns h6r4; have h6a := (hIns h6r5).1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨h1.symm, h2a.symm, h3a.symm, h4a.symm, h5a.symm, h6a.symm⟩,
      ⟨h2b.symm, h3b.symm, h4b.symm, h5b.symm, h6b.symm⟩,
      ⟨h3c.symm, h4c.symm, h5c.symm, h6c.symm⟩,
      ⟨h4d.symm, h5d.symm, h6d.symm⟩,
      ⟨h5e.symm, h6e.symm⟩, h6f.symm⟩
  let rFreshB : RegionEntry :=
    { h := 0x220000#64 + BitVec.ofNat 64 (initPad 0x220000#64)
      base := 0x220000#64, cap := 33500, live := AllocMap.empty }
  refine ⟨pDs, pMut, pSort, pCval, pAxVal, pAxDecl, pSlots, (rg7 ++ [rFreshA]) ++ [rFreshB], m9,
    hDs0, hDsAl, hDsNw, Nat.lt_of_lt_of_le hDsLt (by decide),
    hMut0, hMutAl, hMutNs, Nat.lt_of_lt_of_le hMutLt (by decide),
    hSort0, hSortAl, hSortNs, Nat.lt_of_lt_of_le hSortLt (by decide),
    hCv0, hCvAl, hCvNs, Nat.lt_of_lt_of_le hCvLt (by decide),
    hAv0, hAvAl, hAvNs, Nat.lt_of_lt_of_le hAvLt (by decide),
    hAd0, hAdAl, hAdNs, Nat.lt_of_lt_of_le hAdLt (by decide),
    hSl0, hSlAl, hSlNw, Nat.lt_of_lt_of_le hSlLt (by decide), hnd7,
    ⟨rg7.length, by simp, ?_, ?_, ?_⟩,
    ⟨rg7.length + 1, by simp, ?_, ?_, ?_⟩, by fperm hm9⟩
  · rw [List.getElem_append_left (by simp), List.getElem_append_right (Nat.le_refl _)]
    simp [rFreshA]
  · rw [List.getElem_append_left (by simp), List.getElem_append_right (Nat.le_refl _)]
    simp [rFreshA]
  · rw [List.getElem_append_left (by simp), List.getElem_append_right (Nat.le_refl _)]
    simp [rFreshA]
  · rw [List.getElem_append_right (by simp)]
    simp [rFreshB]
  · rw [List.getElem_append_right (by simp)]
    simp [rFreshB]
  · rw [List.getElem_append_right (by simp)]
    simp [rFreshB]


/-! ## 3. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 witRt
#assert_std3 witEnvRaw
#assert_std3 witStRaw
#assert_std3 witStepSafeRo
#assert_std3 witStepSafeAdAddrs
#assert_std3 witStepSafeIndAddrs
#assert_std3 lkQuotInitTrueSpec
#assert_std3 lkQuotInitTrueSpec_mono
#assert_std3 lkCheckCvDupSpec
#assert_std3 lkCheckCvDupSpec_mono
#assert_std3 lkAddMutEmptySpec
#assert_std3 lkAddMutEmptySpec_mono
#assert_std3 witRealC0TopFns
#assert_std3 witMheapBaseΓ
#assert_std3 witRealC0Γ
#assert_std3 witAddDeclSpec
#assert_std3 witCheckDeclHooksSpec
#assert_std3 witRealC0Γ_has_check_decl_hooks
#assert_std3 region_replace_w
#assert_std3 not_oom_of_two_fresh_regions_w
#assert_std3 ctorObj_mem_bytes_w
#assert_std3 envSlots_mem_bytes_w
#assert_std3 envStruct_mem_bytes_w
#assert_std3 tcInit_mem_bytes_w
#assert_std3 rtMeta_mem_bytes_w
#assert_std3 wit_base_9reg_heap

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeWitnessBase
