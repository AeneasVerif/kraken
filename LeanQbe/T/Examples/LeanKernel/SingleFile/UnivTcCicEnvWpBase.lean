/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap2
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Concrete `Env`/`LocalCtx`/`State` FrameCalc WPs & `UnivHeapDen` Bridges (`UnivTcCicEnvWpBase`)

Architecture-free (`0` ISA imports, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`,
direct `#assert_std3` on 100% of public declarations) foundation supporting `UnivTcCicEnvWp`:

1. **Missing Compiled C0/C++0 FrameCalc WP Proofs (`set_option framecalc.check true`)**:
   - `LocalCtx`: `lk_lctx_is_let_fvar_wp`, `lk_lctx_get_let_value_wp`, `lk_lctx_whnf_fvar_wp`
   - `SingleFile` local-only `LkEnv` (`0` `lk_up_*`!): `lk_sf_env_is_quot_init_wp`,
     `lk_sf_env_find_local_wp`, `lk_sf_env_find_rt_local_wp`
   - `Env/WhnfLit`: `lk_is_str_oflist_app_wp`
   - `SingleFile` Mode-V-aware unfold: `lk_sf_tc_unfold_app_spine_wp`,
     `lk_sf_tc_unfold_definition_wp`
2. **Tracked-`LkHeapMap` (`UnivHeapDen.lean`) → Low-Level Memory-View & Spec Bridges**:
   - Constructor/string/nat/name/lctx/env extraction under `LkLiveHeapInv rt H`
   - `liveVLCtxChainWf_to_chainAt` (using pinned `fid.hash`!)
   - `lkEnvLiveMem` → `lkEnvIsQuotInitSpec`, `lkSfEnvIsQuotInitSpec`, and `lkSfEnvFindLocalSpec`
3. **Pure CIC Semantic Bridges (`<= std3`)**:
   - `LkExpr.eqv` invariance of `TrExprS`, `TcCheckRule`, `TcInferPre`, and `TcInferPost`
   - Exact packed-ASCII decoding for `Bool.true`, `Nat.zero`, `Nat.succ`
   - `trExprS_lkStrLitToCtorPure`, `trExprS_weaken_{lam,let,empty}`, `trExprS_empty_closedN`,
     `lkLevelToVLevel_of_paramsIn`, and `vLCtx_wf_to_ctxWF`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap2
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCicEnvWpBase leaked arch imports: {arch.toList}"

/-! ## 1. Compiled C0/C++0 FrameCalc WP Proofs (`LocalCtx`, `SfEnv`, `WhnfLit`, `SfUnfold`) -/

private theorem lkLctxFindDeclFvarSpec_mono' : SpecMono lkLctxFindDeclFvarSpec := by
  rintro ⟨lctx, e, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkLctxFindDeclFvarSpec] at h ⊢
  by_cases h0 : lctx = 0#64 ∨ e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left h0] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨hdr, Rh, hm, hbr⟩
    refine ⟨hdr, Rh, hm, ?_⟩
    by_cases ht : hdr.tag ≠ 1#8
    · rw [ite_eq_left ht] at hbr ⊢; exact himp _ _ hbr
    · rw [ite_eq_right ht] at hbr ⊢
      rcases hbr with ⟨fid, Rf, hmf, hfd⟩
      refine ⟨fid, Rf, hmf, ?_⟩
      dsimp only [lkLctxFindDeclSpec] at hfd ⊢
      by_cases h1 : lctx = 0#64 ∨ fid = 0#64
      · rw [ite_eq_left h1] at hfd ⊢; exact himp _ _ hfd
      · rw [ite_eq_right h1] at hfd ⊢
        rcases hfd with ⟨NatAt, target, head, numIdx, pool, nodes, Rctx, h1', h2, h3, h4, h5, hq⟩
        exact ⟨NatAt, target, head, numIdx, pool, nodes, Rctx, h1', h2, h3, h4, h5, himp _ _ hq⟩

private theorem lkNameIsStr1Spec_mono' : SpecMono lkNameIsStr1Spec := by
  rintro ⟨nm, len, w0, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkNameIsStr1Spec] at h ⊢
  by_cases hsc : (nm &&& 1#64) ≠ 0#64
  · rw [ite_eq_left hsc] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hsc] at h ⊢
    refine lkCps_mono lkObjTagSpec_mono h fun (t, ()) _ h1 => ?_; dsimp only at h1 ⊢
    by_cases ht : t ≠ 1#32
    · rw [ite_eq_left ht] at h1 ⊢; exact himp _ _ h1
    · rw [ite_eq_right ht] at h1 ⊢
      refine lkCps_mono lkCtorGetSpec_mono h1 fun (pre, ()) _ h2 => ?_; dsimp only at h2 ⊢
      by_cases hp : (pre &&& 1#64) = 0#64
      · rw [ite_eq_left hp] at h2 ⊢; exact himp _ _ h2
      · rw [ite_eq_right hp] at h2 ⊢
        refine lkCps_mono lkCtorGetSpec_mono h2 fun (s, ()) _ h3 => ?_
        have hStrM : SpecMono lkStrEqU64LeSpec := by
          rintro ⟨s', len', w0', w1', ⟨⟩⟩ m' Q1' Q2' _ _ hs' imp'
          dsimp only [lkStrEqU64LeSpec] at hs' ⊢
          refine lkCps_mono lkStringSizeSpec_mono hs' fun (sz, ()) m1 hs1 => ?_
          dsimp only at hs1 ⊢
          by_cases hne : sz ≠ len' + 1#64
          · rw [ite_eq_left hne] at hs1 ⊢; exact imp' _ _ hs1
          · rw [ite_eq_right hne] at hs1 ⊢
            suffices ∀ (i rem : Nat) (m0 : Mem 64),
                lkStrEqU64LeLoop s' len' w0' w1' i rem Q1' m0 →
                lkStrEqU64LeLoop s' len' w0' w1' i rem Q2' m0 from this 0 len'.toNat m1 hs1
            intro i rem
            induction rem generalizing i with
            | zero => intro m0 h0; exact imp' _ _ h0
            | succ r ih =>
              intro m0 hr
              exact lkCps_mono lkStringByteAtSpec_mono hr fun (b, ()) m2 h2' => by
                dsimp only at h2' ⊢
                by_cases hb : b ≠ lkU64LeWant (BitVec.ofNat 64 i) w0' w1'
                · rw [ite_eq_left hb] at h2' ⊢; exact imp' _ _ h2'
                · rw [ite_eq_right hb] at h2' ⊢; exact ih (i + 1) m2 h2'
        exact lkCps_mono hStrM h3 himp

public section

/-- Exact exit-insensitive WP spec for `lk_lctx_is_let_fvar(lctx, e)` (`LocalCtx.lean:582`). -/
@[expose] def lkLctxIsLetFvarSpec : Spec [i64, i64] [i32] :=
  fun (lctx, e, ()) m Q _ =>
    lkCps lkLctxFindDeclFvarSpec (lctx, e, ()) (fun (d, ()) m1 =>
      if d = 0#64 then Q (0#32, ()) m1
      else lkCps lkObjTagSpec (d, ()) (fun (t, ()) m2 =>
        Q (if t = 1#32 then 1#32 else 0#32, ()) m2) m1) m

theorem lk_lctx_is_let_fvar_wp (Γ : Env)
    (hFindFvar : Γ.Has "lk_lctx_find_decl_fvar" lkLctxFindDeclFvarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) :
    ∀ xs m Q X, lkLctxIsLetFvarSpec xs m Q X → Func.wp Γ lk_lctx_is_let_fvar.body xs m Q X := by
  dsimp [lk_lctx_is_let_fvar]; rintro ⟨lctx, e, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_lctx_is_let_fvar_body; dsimp only [lkLctxIsLetFvarSpec] at hspec
  refine wp_call_m hFindFvar lkLctxFindDeclFvarSpec_mono' hspec fun (d, ()) _ h1 => ?_
  dsimp only at h1
  by_cases hd0 : d = 0#64
  · rw [ite_eq_left hd0] at h1; subst hd0; sym => fsteps
  · rw [ite_eq_right hd0] at h1
    sym => fsteps; ftactic =>
      refine wp_call_m hTag lkObjTagSpec_mono h1 fun (t, ()) _ h2 => ?_; dsimp only at h2
      by_cases ht1 : t = 1#32
      · rw [ite_eq_left ht1] at h2; subst ht1; sym => fsteps
      · rw [ite_eq_right ht1] at h2; sym => fsteps

/-- Exact exit-insensitive WP spec for `lk_lctx_get_let_value(lctx, e)` (`LocalCtx.lean:590`). -/
@[expose] def lkLctxGetLetValueSpec : Spec [i64, i64] [i64] :=
  fun (lctx, e, ()) m Q _ =>
    lkCps lkLctxFindDeclFvarSpec (lctx, e, ()) (fun (d, ()) m1 =>
      if d = 0#64 then Q (0#64, ()) m1
      else lkCps lkObjTagSpec (d, ()) (fun (t, ()) m2 =>
        if t ≠ 1#32 then Q (0#64, ()) m2
        else lkCps lkCtorGetSpec (d, 4#32, ()) Q m2) m1) m

theorem lkLctxGetLetValueSpec_mono : SpecMono lkLctxGetLetValueSpec := by
  rintro ⟨lctx, e, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkLctxGetLetValueSpec] at h ⊢
  refine lkCps_mono lkLctxFindDeclFvarSpec_mono' h fun (d, ()) _ h1 => ?_; dsimp only at h1 ⊢
  by_cases hd0 : d = 0#64
  · rw [ite_eq_left hd0] at h1 ⊢; exact himp _ _ h1
  · rw [ite_eq_right hd0] at h1 ⊢
    refine lkCps_mono lkObjTagSpec_mono h1 fun (t, ()) _ h2 => ?_; dsimp only at h2 ⊢
    by_cases ht1 : t ≠ 1#32
    · rw [ite_eq_left ht1] at h2 ⊢; exact himp _ _ h2
    · rw [ite_eq_right ht1] at h2 ⊢; exact lkCps_mono lkCtorGetSpec_mono h2 himp

theorem lk_lctx_get_let_value_wp (Γ : Env)
    (hFindFvar : Γ.Has "lk_lctx_find_decl_fvar" lkLctxFindDeclFvarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkLctxGetLetValueSpec xs m Q X → Func.wp Γ lk_lctx_get_let_value.body xs m Q X := by
  dsimp [lk_lctx_get_let_value]; rintro ⟨lctx, e, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_lctx_get_let_value_body; dsimp only [lkLctxGetLetValueSpec] at hspec
  refine wp_call_m hFindFvar lkLctxFindDeclFvarSpec_mono' hspec fun (d, ()) _ h1 => ?_
  dsimp only at h1
  by_cases hd0 : d = 0#64
  · rw [ite_eq_left hd0] at h1; subst hd0; sym => fsteps
  · rw [ite_eq_right hd0] at h1
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_m hTag lkObjTagSpec_mono h1 fun (t, ()) _ h2 => ?_; dsimp only at h2
      by_cases ht1 : t ≠ 1#32
      · rw [ite_eq_left ht1] at h2; sym => fsteps
      · rw [ite_eq_right ht1] at h2
        have htEq : t = 1#32 := Decidable.of_not_not ht1; subst htEq
        sym => fsteps_nogrp; ftactic => apply wp_call_of_spec; apply hGet; exact h2

/-- Exact exit-insensitive WP spec for `lk_lctx_whnf_fvar(lctx, e)` (`LocalCtx.lean:600`). -/
@[expose] def lkLctxWhnfFvarSpec : Spec [i64, i64] [i64] :=
  fun (lctx, e, ()) m Q _ =>
    lkCps lkLctxGetLetValueSpec (lctx, e, ()) (fun (v, ()) m1 =>
      if v = 0#64 then Q (0#64, ()) m1
      else lkCps lkIncSpec (v, ()) (fun () m2 => Q (v, ()) m2) m1) m

theorem lk_lctx_whnf_fvar_wp (Γ : Env)
    (hLetVal : Γ.Has "lk_lctx_get_let_value" lkLctxGetLetValueSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) :
    ∀ xs m Q X, lkLctxWhnfFvarSpec xs m Q X → Func.wp Γ lk_lctx_whnf_fvar.body xs m Q X := by
  dsimp [lk_lctx_whnf_fvar]; rintro ⟨lctx, e, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_lctx_whnf_fvar_body; dsimp only [lkLctxWhnfFvarSpec] at hspec
  refine wp_call_m hLetVal lkLctxGetLetValueSpec_mono hspec fun (v, ()) _ h1 => ?_
  dsimp only at h1
  by_cases hv0 : v = 0#64
  · rw [ite_eq_left hv0] at h1; subst hv0; sym => fsteps
  · rw [ite_eq_right hv0] at h1
    sym => fsteps_nogrp; ftactic =>
      exact wp_call_m hInc lkIncSpec_mono h1 fun () _ h2 => by sym => fsteps

/-- Exact WP spec for local-only `lk_sf_env_is_quot_init(env)` (`SingleFile/Kernel.lean:163`). -/
@[expose] def lkSfEnvIsQuotInitSpec : Spec [i64] [i32] :=
  fun (envP, ()) m Q _ =>
    if envP = 0#64 then Q (0#32, ()) m
    else
      ∃ (qi : BitVec 32) (R : Mem 64 → Prop),
        (cell (t := i32) (envP + 32#64) qi ⋆ R) m ∧
        Q (if (qi &&& 1#32) ≠ 0#32 then 1#32 else 0#32, ()) m

theorem lk_sf_env_is_quot_init_wp (Γ : Env) :
    ∀ xs m Q X, lkSfEnvIsQuotInitSpec xs m Q X →
      Func.wp Γ lk_sf_env_is_quot_init.body xs m Q X := by
  dsimp [lk_sf_env_is_quot_init]; rintro ⟨envP, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_sf_env_is_quot_init_body; dsimp only [lkSfEnvIsQuotInitSpec] at hspec
  by_cases h0 : envP = 0#64
  · rw [ite_eq_left h0] at hspec; subst h0; sym => fsteps
  · rw [ite_eq_right h0] at hspec
    rcases hspec with ⟨qi, R, hm, hQ⟩
    by_cases hbit : (qi &&& 1#32) ≠ 0#32
    · rw [ite_eq_left hbit] at hQ; sym => fsteps
    · rw [ite_eq_right hbit] at hQ
      have hbz : (qi &&& 1#32) = 0#32 := Decidable.of_not_not hbit
      sym => fsteps

/-- Exact WP spec for local-only `lk_sf_env_find_local(pool, env, name)` (`0` `lk_up_*`!). -/
@[expose] def lkSfEnvFindLocalSpec : Spec [i64, i64, i64] [i64] :=
  fun (_pool, envP, name, ()) m Q _ =>
    if envP = 0#64 ∨ name = 0#64 then Q (0#64, ()) m
    else
      ∃ (es cap : BitVec 64) (R1 : Mem 64 → Prop),
        (cell64 envP es ⋆ cell64 (envP + 8#64) cap ⋆ R1) m ∧
        if cap ≠ 0#64 ∧ es ≠ 0#64 then
          ∃ (slots : List LkEnvSlot) (kns : Nat → Option LkName) (qnm : LkName)
            (Rs : Mem 64 → Prop),
            (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 ∧
            slots.length = cap.toNat ∧
            (lkEnvSlots es slots ⋆ Rs) m ∧
            UpNameAt m name qnm ∧ LkEnvSlotsMeta m slots kns ∧
            match lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64)
                (qnm.hash &&& (cap - 1#64)) cap.toNat with
            | some j => Q ((slots[j]!).cinfo, ()) m
            | none => Q (0#64, ()) m
        else Q (0#64, ()) m

theorem lk_sf_env_find_local_wp (Γ : Env)
    (hHash : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec) :
    ∀ xs m Q X, lkSfEnvFindLocalSpec xs m Q X →
      Func.wp Γ lk_sf_env_find_local.body xs m Q X := by
  dsimp [lk_sf_env_find_local]; rintro ⟨pool, envP, name, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_sf_env_find_local_body; dsimp only [lkSfEnvFindLocalSpec] at hspec
  by_cases hbad : envP = 0#64 ∨ name = 0#64
  · rw [ite_eq_left hbad] at hspec
    rcases hbad with rfl | rfl
    · sym => fsteps
    · by_cases he0 : envP = 0#64
      · subst he0; sym => fsteps
      · sym => fsteps
  · rw [ite_eq_right hbad] at hspec
    have ⟨he0, hn0⟩ := not_or.mp hbad
    rcases hspec with ⟨es, cap, R1, hm1, hbr⟩
    by_cases hloc : cap ≠ 0#64 ∧ es ≠ 0#64
    · rw [ite_eq_left hloc] at hbr
      rcases hbr with ⟨slots, kns, qnm, Rs, hpow, hclt, hslen, hms, hQnm, hMeta, hRes⟩
      have hcap0 := hloc.1; have hes0 := hloc.2
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
          have hHashQ : lkNameHashSpec (name, ()) m (fun r m1 => r = (qnm.hash, ()) ∧ m1 = m)
              (fun _ _ _ _ => False) := by
            dsimp only [lkNameHashSpec]
            cases qnm with
            | anonymous =>
              rw [hQnm]; rw [ite_eq_left (by decide : isTaggedScalar 1#64 = true)]; exact ⟨rfl, rfl⟩
            | str pre bs =>
              rcases hQnm with ⟨_, hns, _, _, _, _, _, ⟨Rh, hmH⟩, _, _⟩
              rw [ite_eq_right (by simp [hns])]; exact ⟨_, Rh, hmH, ⟨rfl, rfl⟩⟩
            | num pre n =>
              rcases hQnm with ⟨_, hns, _, _, _, _, _, ⟨Rh, hmH⟩, _, _⟩
              rw [ite_eq_right (by simp [hns])]; exact ⟨_, Rh, hmH, ⟨rfl, rfl⟩⟩
          refine lkNameHashSpec_mono _ _ _ _ _ _ hHashQ fun (h0, ()) m1 ⟨hheq, hm1eq⟩ => ?_
          injection hheq with h0eq; subst h0eq; cases hm1eq
          let mask := cap - 1#64
          let target := lkEnvFindSlot slots kns qnm.hash qnm mask (qnm.hash &&& mask) cap.toNat
          have hRes' : match target with
              | some j => Q ((slots[j]!).cinfo, ()) m
              | none => Q (0#64, ()) m := hRes
          clear hRes
          sym => fsteps_nogrp; ftactic =>
            rintro ⟨_Jbr, ⟨⟩⟩ ⟨hJbr, _⟩; dsimp only [Blocks.get] at hJbr
            have hBreak : ∀ a b, Q (0#64, ()) m → _Jbr (a, b, ()) m :=
              fun a b hq => hJbr (a, b, ()) m (by apply hJ; sym => fsteps)
            refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
              (fun s => (s.1, s.2, ())) (fun s => cap.toNat - s.2.toNat)
              (fun s => s.2.toNat ≤ cap.toNat ∧ s.1.toNat < cap.toNat ∧
                lkEnvFindSlot slots kns qnm.hash qnm mask s.1 (cap.toNat - s.2.toNat) = target)
              (fun _ => Eq m) emp
              (fun _L hL => by
                dsimp only [wp, vals, Arg.val]
                exact hL (qnm.hash &&& mask, 0#64) m
                  ⟨Nat.zero_le _, bv64_and_mask_lt hcap0 hpow, rfl⟩ (by rw [sep_emp]))
              fun _L ⟨idx, step⟩ m2 ⟨hsle, hilt, hfind⟩ hm2 ih => ?_
            rw [sep_emp] at hm2; cases hm2
            dsimp only [Blocks.get] at hsle hilt hfind ⊢
            by_cases hslt : step.toNat < cap.toNat
            · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
              have hidxB : idx.toNat < slots.length := by omega
              have hstep1 : (step + 1#64).toNat = step.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hm32 : idx * 32#64 = BitVec.ofNat 64 (idx.toNat * 32) :=
                bv64_mul32_eq idx (by omega)
              have hsp := hms
              rw [lkEnvSlots_split es slots idx.toNat hidxB, ← hm32] at hsp
              unfold LkEnvSlot.atPtr at hsp
              rw [show cap.toNat - step.toNat = (cap.toNat - (step.toNat + 1)) + 1 by omega]
                at hfind
              unfold lkEnvFindSlot at hfind
              rw [List.getElem?_eq_getElem hidxB] at hfind; dsimp only at hfind
              let ent := slots[idx.toNat]'hidxB
              by_cases hst0 : (ent.state &&& 3#64) = 0#64
              · rw [ite_eq_left hst0] at hfind
                have hnone : target = none := hfind.symm
                rw [hnone] at hRes'; dsimp only at hRes'
                have hgo := hBreak idx step hRes'; clear ih hBreak hJ hJbr; sym => fsteps
              · rw [ite_eq_right hst0] at hfind
                have hgoNext : lkEnvFindSlot slots kns qnm.hash qnm mask
                    ((idx + 1#64) &&& mask) (cap.toNat - (step.toNat + 1)) = target →
                    _L ((idx + 1#64) &&& mask, step + 1#64, ()) m := fun hfn =>
                  ih ((idx + 1#64) &&& mask, step + 1#64) m (by dsimp only; omega)
                    ⟨by dsimp only; omega, bv64_and_mask_lt hcap0 hpow, by simpa [hstep1] using hfn⟩
                    (by rw [sep_emp])
                clear ih hBreak hJ hJbr
                by_cases hst1 : (ent.state &&& 3#64) = 1#64
                · by_cases hheq : ent.hash = qnm.hash
                  · obtain ⟨knm, hkn, _, hUpKn⟩ := hMeta idx.toNat hidxB hst1
                    by_cases hpeq : ent.name = name
                    · have hnmEq : knm = qnm := upNameAt_det (hpeq ▸ hUpKn) hQnm
                      rw [ite_eq_left ⟨hst1, hheq, hnmEq ▸ hkn⟩] at hfind
                      have hsome : target = some idx.toNat := hfind.symm
                      rw [hsome] at hRes'; dsimp only at hRes'
                      rw [List.getElem!_eq_getElem?_getD,
                        List.getElem?_eq_getElem hidxB] at hRes'
                      clear hgoNext; sym => fsteps
                    · sym => fsteps; ftactic =>
                        apply wp_call_of_spec; apply hEq
                        dsimp only [vals, Arg.val, Env.ProofsUpstreamBase.lkNameEqSpec]
                        refine ⟨knm, qnm, hUpKn, hQnm, ?_⟩
                        by_cases hnmEq : knm = qnm
                        · rw [ite_eq_left hnmEq]
                          rw [ite_eq_left ⟨hst1, hheq, hnmEq ▸ hkn⟩] at hfind
                          have hsome : target = some idx.toNat := hfind.symm
                          rw [hsome] at hRes'; dsimp only at hRes'
                          rw [List.getElem!_eq_getElem?_getD,
                            List.getElem?_eq_getElem hidxB] at hRes'
                          clear hgoNext; sym => fsteps
                        · rw [ite_eq_right hnmEq]
                          rw [ite_eq_right (fun h =>
                            hnmEq (Option.some.inj (hkn.symm.trans h.2.2)))] at hfind
                          have hg := hgoNext hfind; clear hgoNext; sym => fsteps
                  · rw [ite_eq_right (fun h => hheq h.2.1)] at hfind
                    have hg := hgoNext hfind; clear hgoNext; sym => fsteps
                · rw [ite_eq_right (fun h => hst1 h.1)] at hfind
                  have hg := hgoNext hfind; clear hgoNext; sym => fsteps
            · have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
              rw [show cap.toNat - step.toNat = 0 by omega] at hfind
              unfold lkEnvFindSlot at hfind
              have hnone : target = none := hfind.symm
              rw [hnone] at hRes'; dsimp only at hRes'
              have hgo := hBreak idx step hRes'; clear ih hBreak hJ hJbr; sym => fsteps
    · rw [ite_eq_right hloc] at hbr
      by_cases hc0 : cap = 0#64
      · subst hc0; sym => fsteps
      · have hes0 : es = 0#64 := Classical.byContradiction fun h => hloc ⟨hc0, h⟩
        subst hes0; sym => fsteps
where
  lkNameHashSpec_mono : SpecMono lkNameHashSpec := by
    rintro ⟨n, ⟨⟩⟩ m0 Q1 Q2 _ _ h himp; dsimp only [lkNameHashSpec] at h ⊢
    by_cases hs : isTaggedScalar n = true
    · rw [ite_eq_left hs] at h ⊢; exact himp _ _ h
    · rw [ite_eq_right hs] at h ⊢
      rcases h with ⟨hh, R, hm, hq⟩; exact ⟨hh, R, hm, himp _ _ hq⟩

/-- Exact WP spec for local-only `lk_sf_env_find_rt_local(rt, pool, env, name)`. -/
@[expose] def lkSfEnvFindRtLocalSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (_rt, pool, envP, name, ()) m Q X => lkSfEnvFindLocalSpec (pool, envP, name, ()) m Q X

theorem lk_sf_env_find_rt_local_wp (Γ : Env)
    (hFind : Γ.Has "lk_sf_env_find_local" lkSfEnvFindLocalSpec) :
    ∀ xs m Q X, lkSfEnvFindRtLocalSpec xs m Q X →
      Func.wp Γ lk_sf_env_find_rt_local.body xs m Q X := by
  dsimp [lk_sf_env_find_rt_local]; rintro ⟨rt, pool, envP, name, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_sf_env_find_rt_local_body; dsimp only [lkSfEnvFindRtLocalSpec] at hspec
  apply wp_call_of_spec; apply hFind; exact hspec

/-- Exact exit-insensitive WP spec for `lk_is_str_oflist_app(e)` (`Env/WhnfLit.lean:583`). -/
@[expose] def lkIsStrOfListAppSpec : Spec [i64] [i32] :=
  fun (e, ()) m Q _ =>
    if e = 0#64 ∨ (e &&& 1#64) ≠ 0#64 then Q (0#32, ()) m
    else lkCps lkObjTagSpec (e, ()) (fun (t, ()) m1 =>
      if t ≠ 5#32 then Q (0#32, ()) m1
      else lkCps lkCtorGetSpec (e, 0#32, ()) (fun (fn, ()) m2 =>
        if fn = 0#64 ∨ (fn &&& 1#64) ≠ 0#64 then Q (0#32, ()) m2
        else lkCps lkObjTagSpec (fn, ()) (fun (ft, ()) m3 =>
          if ft ≠ 4#32 then Q (0#32, ()) m3
          else lkCps lkCtorGetSpec (fn, 1#32, ()) (fun (us, ()) m4 =>
            if (us &&& 1#64) = 0#64 then Q (0#32, ()) m4
            else lkCps lkCtorGetSpec (fn, 0#32, ()) (fun (nm, ()) m5 =>
              if (nm &&& 1#64) ≠ 0#64 then Q (0#32, ()) m5
              else lkCps lkObjTagSpec (nm, ()) (fun (nt, ()) m6 =>
                if nt ≠ 1#32 then Q (0#32, ()) m6
                else lkCps lkCtorGetSpec (nm, 0#32, ()) (fun (pre, ()) =>
                  lkCps lkNameIsStr1Spec (pre, 6#64, 0x0000676E69727453#64, ()) (fun (isS, ()) m8 =>
                    if isS = 0#32 then Q (0#32, ()) m8
                    else lkCps lkCtorGetSpec (nm, 1#32, ()) (fun (s, ()) =>
                      lkCps lkStrEqU64LeSpec
                        (s, 6#64, 0x00007473694C666F#64, 0#64, ()) Q) m8)) m6) m5) m4) m3) m2) m1) m

theorem lk_is_str_oflist_app_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hStr1 : Γ.Has "lk_name_is_str1" lkNameIsStr1Spec)
    (hStr : Γ.Has "lk_str_eq_u64_le" lkStrEqU64LeSpec) :
    ∀ xs m Q X, lkIsStrOfListAppSpec xs m Q X → Func.wp Γ lk_is_str_oflist_app.body xs m Q X := by
  dsimp [lk_is_str_oflist_app]; rintro ⟨e, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_is_str_oflist_app_body; dsimp only [lkIsStrOfListAppSpec] at hspec
  by_cases he0 : e = 0#64
  · rw [ite_eq_left (Or.inl he0)] at hspec; subst he0; sym => fsteps
  · by_cases hesc : (e &&& 1#64) ≠ 0#64
    · rw [ite_eq_left (Or.inr hesc)] at hspec; sym => fsteps
    · rw [ite_eq_right (fun h => h.elim he0 hesc)] at hspec
      have hesc0 : (e &&& 1#64) = 0#64 := Decidable.of_not_not hesc
      sym => fsteps_nogrp; ftactic =>
        refine wp_call_m hTag lkObjTagSpec_mono hspec fun (t, ()) _ h1 => ?_; dsimp only at h1
        by_cases ht5 : t ≠ 5#32
        · rw [ite_eq_left ht5] at h1; sym => fsteps
        · rw [ite_eq_right ht5] at h1; have htEq : t = 5#32 := Decidable.of_not_not ht5; subst htEq
          sym => fsteps_nogrp; ftactic =>
            refine wp_call_m hGet lkCtorGetSpec_mono h1 fun (fn, ()) _ h2 => ?_; dsimp only at h2
            by_cases hf0 : fn = 0#64
            · rw [ite_eq_left (Or.inl hf0)] at h2; subst hf0; sym => fsteps
            · by_cases hfsc : (fn &&& 1#64) ≠ 0#64
              · rw [ite_eq_left (Or.inr hfsc)] at h2; sym => fsteps
              · rw [ite_eq_right (fun h => h.elim hf0 hfsc)] at h2
                have hfsc0 : (fn &&& 1#64) = 0#64 := Decidable.of_not_not hfsc
                sym => fsteps_nogrp; ftactic =>
                  refine wp_call_m hTag lkObjTagSpec_mono h2 fun (ft, ()) _ h3 => ?_
                  dsimp only at h3
                  by_cases hft4 : ft ≠ 4#32
                  · rw [ite_eq_left hft4] at h3; sym => fsteps
                  · rw [ite_eq_right hft4] at h3
                    have hftEq : ft = 4#32 := Decidable.of_not_not hft4; subst hftEq
                    sym => fsteps_nogrp; ftactic =>
                      refine wp_call_m hGet lkCtorGetSpec_mono h3 fun (us, ()) _ h4 => ?_
                      dsimp only at h4
                      by_cases hus0 : (us &&& 1#64) = 0#64
                      · rw [ite_eq_left hus0] at h4; sym => fsteps
                      · rw [ite_eq_right hus0] at h4
                        sym => fsteps_nogrp; ftactic =>
                          refine wp_call_m hGet lkCtorGetSpec_mono h4 fun (nm, ()) _ h5 => ?_
                          dsimp only at h5
                          by_cases hnsc : (nm &&& 1#64) ≠ 0#64
                          · rw [ite_eq_left hnsc] at h5; sym => fsteps
                          · rw [ite_eq_right hnsc] at h5
                            have hnsc0 : (nm &&& 1#64) = 0#64 := Decidable.of_not_not hnsc
                            sym => fsteps_nogrp; ftactic =>
                              refine wp_call_m hTag lkObjTagSpec_mono h5 fun (nt, ()) _ h6 => ?_
                              dsimp only at h6
                              by_cases hnt1 : nt ≠ 1#32
                              · rw [ite_eq_left hnt1] at h6; sym => fsteps
                              · rw [ite_eq_right hnt1] at h6
                                have hntEq : nt = 1#32 := Decidable.of_not_not hnt1; subst hntEq
                                sym => fsteps_nogrp; ftactic =>
                                  refine wp_call_m hGet lkCtorGetSpec_mono h6
                                    fun (pre, ()) _ h7 => ?_
                                  refine wp_call_m hStr1 lkNameIsStr1Spec_mono' h7
                                    fun (isS, ()) _ h8 => ?_
                                  dsimp only at h8
                                  by_cases hs0 : isS = 0#32
                                  · rw [ite_eq_left hs0] at h8; subst hs0; sym => fsteps
                                  · rw [ite_eq_right hs0] at h8
                                    sym => fsteps_nogrp; ftactic =>
                                      refine wp_call_m hGet lkCtorGetSpec_mono h8
                                        fun (s, ()) _ h9 => ?_
                                      apply wp_call_of_spec; apply hStr; exact h9

/-- Exact WP spec for SingleFile's `lk_sf_tc_unfold_app_spine(tc, e)` (`Kernel.lean:467`),
parametric over `SUnfoldCore`, `SDec`, and `SRevApp`. -/
@[expose] def lkSfTcUnfoldAppSpineSpec
    (SUnfoldCore : Spec [i64, i64] [i64])
    (SDec : Spec [i64, i64] [i32])
    (SRevApp : Spec [i64, i64, i64, i64] [i64]) :
    Spec [i64, i64] [i64] :=
  fun (tc, e, ()) m Q _ =>
    ∃ (st rt : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 tc st ⋆ cell64 st rt ⋆ R0) m ∧
      lkCps lkExprGetAppFnSpec (e, ()) (fun (f0, ()) =>
      lkCps SUnfoldCore (tc, f0, ()) (fun (f, ()) m2 =>
        if f = 0#64 then Q (0#64, ()) m2
        else lkCps lkExprGetAppNumArgsSpec (e, ()) (fun (n, ()) m3 =>
          let cont (data sz ret : BitVec 64) (m4 : Mem 64) : Prop :=
            if ret = 0#64 then
              lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
              lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
              lkCps SDec (rt, f, ()) (fun _ m7 => Q (0#64, ()) m7))) m4
            else
              lkCps SRevApp (rt, f, data, sz, ()) (fun (out, ()) m5 =>
                if out = 0#64 then
                  lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
                  lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
                  lkCps SDec (rt, 1#64, ()) (fun _ m8 => Q (0#64, ()) m8))) m5
                else
                  lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
                  lkCps SDec (rt, 1#64, ()) (fun _ m7 => Q (out, ()) m7)) m5) m4
          if n = 0#64 then cont 0#64 0#64 e m3
          else lkCps lkTcU64VecAllocSpec (rt, 0#64, n, ()) (fun (raw, ()) m4 =>
            if raw = 0#64 then cont 0#64 0#64 0#64 m4
            else lkCps lkTcU64VecFillRevSpec (e, raw, n, ()) (fun (hd, ()) m5 =>
              cont raw n hd m5) m4) m3) m2)) m

theorem lk_sf_tc_unfold_app_spine_wp (Γ : Env)
    (SUnfoldCore : Spec [i64, i64] [i64]) (hUCoreM : SpecMono SUnfoldCore)
    (SDec : Spec [i64, i64] [i32]) (hDecM : SpecMono SDec)
    (SRevApp : Spec [i64, i64, i64, i64] [i64]) (hRevAppM : SpecMono SRevApp)
    (hFn : Γ.Has "lk_expr_get_app_fn" lkExprGetAppFnSpec)
    (hUCore : Γ.Has "lk_tc_unfold_definition_core" SUnfoldCore)
    (hNargs : Γ.Has "lk_expr_get_app_num_args" lkExprGetAppNumArgsSpec)
    (hVAlloc : Γ.Has "lk_tc_u64_vec_alloc" lkTcU64VecAllocSpec)
    (hVFill : Γ.Has "lk_tc_u64_vec_fill_rev" lkTcU64VecFillRevSpec)
    (hSetErr : Γ.Has "lk_tc_set_err" lkTcSetErrSpec)
    (hVFree : Γ.Has "lk_tc_u64_vec_free" lkTcU64VecFreeSpec)
    (hDec : Γ.Has "lk_dec" SDec)
    (hRevApp : Γ.Has "lk_apply_rev_args" SRevApp) :
    ∀ xs m Q X, lkSfTcUnfoldAppSpineSpec SUnfoldCore SDec SRevApp xs m Q X →
      Func.wp Γ lk_sf_tc_unfold_app_spine.body xs m Q X := by
  dsimp [lk_sf_tc_unfold_app_spine]; rintro ⟨tc, e, ⟨⟩⟩ m Q X ⟨st, rt, R0, hm0, hspec⟩
  unfold Func.wp lk_sf_tc_unfold_app_spine_body
  sym => fsteps_nogrp; ftactic =>
    refine wp_call_m hFn lkExprGetAppFnSpec_mono hspec fun (f0, ()) _ h1 => ?_
    refine wp_call_m hUCore hUCoreM h1 fun (f, ()) _ h2 => ?_; dsimp only at h2
    by_cases hf0 : f = 0#64
    · rw [ite_eq_left hf0] at h2; subst hf0; sym => fsteps
    · rw [ite_eq_right hf0] at h2
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_Jc, ⟨⟩⟩ ⟨hJc, _⟩; dsimp only [Blocks.get] at hJc
        have hCont : ∀ data sz cap ret m4,
            (if ret = 0#64 then
              lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
              lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
              lkCps (as := [i64, i64]) (bs := [i32]) SDec (rt, f, ())
                (fun _ m7 => Q (0#64, ()) m7))) m4
            else
              lkCps (as := [i64, i64, i64, i64]) (bs := [i64]) SRevApp (rt, f, data, sz, ())
                (fun (out, ()) m5 =>
                  if out = 0#64 then
                    lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
                    lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
                    lkCps (as := [i64, i64]) (bs := [i32]) SDec (rt, 1#64, ())
                      (fun _ m8 => Q (0#64, ()) m8))) m5
                  else
                    lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
                    lkCps (as := [i64, i64]) (bs := [i32]) SDec (rt, 1#64, ())
                      (fun _ m7 => Q (out, ()) m7)) m5) m4) →
            _Jc (rt, data, sz, cap, ret, ()) m4 := by
          intro data sz cap ret m4 hC; apply hJc
          by_cases hr0 : ret = 0#64
          · rw [ite_eq_left hr0] at hC; subst hr0
            sym => fsteps_nogrp; ftactic =>
              refine wp_call_m hSetErr lkTcSetErrSpec_mono hC fun () _ h => ?_
              refine wp_call_m hVFree lkTcU64VecFreeSpec_mono h fun () _ h => ?_
              exact wp_call_m hDec hDecM h fun _ _ h => by sym => fsteps
          · rw [ite_eq_right hr0] at hC
            sym => fsteps_nogrp; ftactic =>
              refine wp_call_m hRevApp hRevAppM hC fun (out, ()) _ h => ?_
              dsimp only at h
              by_cases ho0 : out = 0#64
              · rw [ite_eq_left ho0] at h; subst ho0
                sym => fsteps_nogrp; ftactic =>
                  refine wp_call_m hSetErr lkTcSetErrSpec_mono h fun () _ h => ?_
                  refine wp_call_m hVFree lkTcU64VecFreeSpec_mono h fun () _ h => ?_
                  exact wp_call_m hDec hDecM h fun _ _ h => h
              · rw [ite_eq_right ho0] at h
                sym => fsteps_nogrp; ftactic =>
                  refine wp_call_m hVFree lkTcU64VecFreeSpec_mono h fun () _ h => ?_
                  exact wp_call_m hDec hDecM h fun _ _ h => h
        clear hJc
        refine wp_call_m hNargs lkExprGetAppNumArgsSpec_mono h2 fun (n, ()) m3 h3 => ?_
        dsimp only at h3
        by_cases hn0 : n = 0#64
        · rw [ite_eq_left hn0] at h3; subst hn0
          have hg := hCont 0#64 0#64 0#64 e m3 h3; clear hCont; sym => fsteps
        · rw [ite_eq_right hn0] at h3
          have hgt0 : (0#64 : BitVec 64).ult n = true := by
            unfold BitVec.ult; simp only [BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq]
            cases h : n.toNat with
            | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hn0
            | succ _ => exact Nat.succ_pos _
          sym => fsteps_nogrp; ftactic =>
            rintro ⟨_Jf, ⟨⟩⟩ ⟨hJf, _⟩; dsimp only [Blocks.get] at hJf
            sym => fsteps; ftactic =>
              refine wp_call_m hVAlloc lkTcU64VecAllocSpec_mono h3 fun (raw, ()) m4 h4 => ?_
              dsimp only at h4
              by_cases hraw0 : raw = 0#64
              · rw [ite_eq_left hraw0] at h4; subst hraw0
                have hg := hCont 0#64 0#64 0#64 0#64 m4 h4; clear hCont hJf; sym => fsteps
              · rw [ite_eq_right hraw0] at h4
                have hg : _Jf (raw, n, ()) m4 := by
                  apply hJf
                  refine wp_call_m hVFill lkTcU64VecFillRevSpec_mono h4 fun (hd, ()) m5 h5 => ?_
                  exact hCont raw n n hd m5 h5
                clear hCont hJf; sym => fsteps

/-- Exact WP spec for SingleFile Mode-V-aware `lk_sf_tc_unfold_definition(tc, e)`
(`SingleFile/Kernel.lean:488`), parametric over `SAccel`, `SAppSpine`, `SUnfoldCore`, `SDec`. -/
@[expose] def lkSfTcUnfoldDefinitionSpec
    (SAccel SAppSpine SUnfoldCore : Spec [i64, i64] [i64])
    (SDec : Spec [i64, i64] [i32]) : Spec [i64, i64] [i64] :=
  fun (tc, e, ()) m Q _ =>
    ∃ (st rt hooks : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (tc + 104#64) hooks ⋆ R0) m ∧
      let afterAccel (m1 : Mem 64) : Prop :=
        lkCps lkObjTagSpec (e, ()) (fun (t, ()) m2 =>
          if t = 5#32 then lkCps SAppSpine (tc, e, ()) Q m2
          else lkCps SUnfoldCore (tc, e, ()) Q m2) m1
      if hooks = 0#64 then afterAccel m
      else lkCps SAccel (tc, e, ()) (fun (ar, ()) m1 =>
        ∃ (err : BitVec 32) (Re : Mem 64 → Prop),
          (cell (t := i32) (tc + 72#64) err ⋆ Re) m1 ∧
          if err ≠ 0#32 then
            if ar ≠ 0#64 then lkCps SDec (rt, ar, ()) (fun _ m2 => Q (0#64, ()) m2) m1
            else Q (0#64, ()) m1
          else if ar ≠ 0#64 then Q (ar, ()) m1
          else afterAccel m1) m

theorem lk_sf_tc_unfold_definition_wp (Γ : Env)
    (SAccel SAppSpine SUnfoldCore : Spec [i64, i64] [i64])
    (SDec : Spec [i64, i64] [i32])
    (hAccelM : SpecMono SAccel)
    (hAppSpineM : SpecMono SAppSpine)
    (hUCoreM : SpecMono SUnfoldCore)
    (hDecM : SpecMono SDec)
    (hAccel : Γ.Has "lk_tc_accel_dispatch" SAccel)
    (hDec : Γ.Has "lk_dec" SDec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hAppSpine : Γ.Has "lk_sf_tc_unfold_app_spine" SAppSpine)
    (hUCore : Γ.Has "lk_tc_unfold_definition_core" SUnfoldCore) :
    ∀ xs m Q X, lkSfTcUnfoldDefinitionSpec SAccel SAppSpine SUnfoldCore SDec xs m Q X →
      Func.wp Γ lk_sf_tc_unfold_definition.body xs m Q X := by
  dsimp [lk_sf_tc_unfold_definition]; rintro ⟨tc, e, ⟨⟩⟩ m Q X ⟨st, rt, hooks, R0, hm0, hspec⟩
  unfold Func.wp lk_sf_tc_unfold_definition_body
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_Ja, ⟨⟩⟩ ⟨hJa, _⟩; dsimp only [Blocks.get] at hJa
    have hAfter : ∀ m1,
        lkCps lkObjTagSpec (e, ()) (fun (t, ()) m2 =>
          if t = 5#32 then lkCps (as := [i64, i64]) (bs := [i64]) SAppSpine (tc, e, ()) Q m2
          else lkCps (as := [i64, i64]) (bs := [i64]) SUnfoldCore (tc, e, ()) Q m2) m1 →
        _Ja () m1 := fun m1 hA => by
      apply hJa
      refine wp_call_m hTag lkObjTagSpec_mono
        (Q' := fun (t, ()) m2 =>
          if t = 5#32 then lkCps (as := [i64, i64]) (bs := [i64]) SAppSpine (tc, e, ()) Q m2
          else lkCps (as := [i64, i64]) (bs := [i64]) SUnfoldCore (tc, e, ()) Q m2)
        hA fun r m2 h2 => ?_
      rcases r with ⟨t, ⟨⟩⟩; dsimp only at h2
      by_cases ht5 : t = 5#32
      · rw [ite_eq_left ht5] at h2; subst ht5
        sym => fsteps_nogrp; ftactic =>
          exact wp_call_m hAppSpine hAppSpineM h2 fun _ _ h => h
      · rw [ite_eq_right ht5] at h2
        sym => fsteps_nogrp; ftactic =>
          exact wp_call_m hUCore hUCoreM h2 fun _ _ h => h
    clear hJa
    by_cases hh0 : hooks = 0#64
    · rw [ite_eq_left hh0] at hspec; subst hh0
      have hg := hAfter m hspec; clear hAfter; sym => fsteps
    · rw [ite_eq_right hh0] at hspec
      sym => fsteps_nogrp; ftactic =>
        refine wp_call_m hAccel hAccelM hspec fun (ar, ()) m1 ⟨err, Re, hme, hbr⟩ => ?_
        by_cases herr : err ≠ 0#32
        · rw [ite_eq_left herr] at hbr; clear hAfter
          by_cases har0 : ar ≠ 0#64
          · rw [ite_eq_left har0] at hbr
            sym => fsteps; ftactic =>
              exact wp_call_m hDec hDecM hbr fun _ _ h => by sym => fsteps
          · rw [ite_eq_right har0] at hbr
            have haEq : ar = 0#64 := Decidable.of_not_not har0; subst haEq
            sym => fsteps
        · rw [ite_eq_right herr] at hbr
          have he0 : err = 0#32 := Decidable.of_not_not herr; subst he0
          by_cases har0 : ar ≠ 0#64
          · rw [ite_eq_left har0] at hbr; clear hAfter; sym => fsteps
          · rw [ite_eq_right har0] at hbr
            have haEq : ar = 0#64 := Decidable.of_not_not har0; subst haEq
            have hg := hAfter m1 hbr; clear hAfter; sym => fsteps

/-! ## 2. Tracked-`LkHeapMap` (`UnivHeapDen`) → Memory-View & Spec Bridges -/

/-- Extract header, object-field `array64`, and scalar `bytes` of any live constructor in `H`. -/
theorem liveCtor_sep {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    ∃ (hdr : LeanObjHdr) (F : Mem 64 → Prop),
      hdr.tag.toNat = tag ∧ hdr.other.toNat = objs.length ∧
      8 + objs.length * 8 + sc.length ≤ 2 ^ 64 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ array64 (p + 8#64) objs ⋆
       bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆ F) m := by
  rcases hc with ⟨_, _, ⟨o, ho, htag, hoth, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨F0, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
    have hwf : o.pay.Wf o.hdr o.cap := by
      rcases hinv with ⟨_, hsep⟩
      obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hw, _⟩, _⟩ := sep_iff.mp hsep
      exact (hw p o ho).2.2.2.2.2.1
    rw [hpay] at hwf
    dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj
    dsimp only [LkObjPayload.atPtr] at hobj
    exact ⟨o.hdr, region (p + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
        (o.cap - (8 + objs.length * 8 + sc.length)) ⋆ F0,
      htag, hoth, by have := hwf.2.2.2.1; have := hwf.2.2.2.2; omega, by fperm hobj⟩
  · cases hp

private theorem array64_split_at (base : BitVec 64) (xs : List (BitVec 64))
    {i : Nat} (hi : i < xs.length) :
    array64 base xs = (array64 base (xs.take i) ⋆
      cell64 (base + BitVec.ofNat 64 (i * 8)) (xs[i]'hi) ⋆
      array64 (base + BitVec.ofNat 64 ((i + 1) * 8)) (xs.drop (i + 1))) := by
  have heq : xs = xs.take i ++ (xs[i]'hi :: xs.drop (i + 1)) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  conv => lhs; rw [heq]
  rw [array64_append, List.length_take_of_le (by omega)]; simp only [array64]
  have ha1 : base + BitVec.ofNat 64 (8 * i) = base + BitVec.ofNat 64 (i * 8) := by rw [Nat.mul_comm]
  have ha2 : base + BitVec.ofNat 64 (8 * i) + 8 = base + BitVec.ofNat 64 ((i + 1) * 8) := by
    rw [BitVec.add_assoc, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      ← BitVec.ofNat_add, show 8 * i + 8 = (i + 1) * 8 by omega]
  rw [ha2, ha1]; ac_rfl

/-- Extract `cell64` at field index `i` of a live constructor in `H`. -/
theorem liveCtor_field_cell64 {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {i : Nat} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hi : i < objs.length) :
    ∃ F : Mem 64 → Prop, (cell64 (p + BitVec.ofNat 64 (8 + i * 8)) (objs[i]'hi) ⋆ F) m := by
  obtain ⟨hdr, F, _, _, _, hm⟩ := liveCtor_sep hinv hc
  rw [array64_split_at (p + 8#64) objs hi,
    show p + 8#64 + BitVec.ofNat 64 (i * 8) = p + BitVec.ofNat 64 (8 + i * 8) by
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        ← BitVec.ofNat_add]] at hm
  exact ⟨_, by fperm hm⟩

/-- Bridge `LiveStrIn H p bs` under `LkLiveHeapInv rt H m` directly to `lkStringMemAt p bs m`. -/
theorem liveStrIn_to_lkStringMemAt {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {bs : List UInt8} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hs : LiveStrIn H p bs) :
    lkStringMemAt p bs m := by
  rcases hs with ⟨_, _, hlt, ⟨o, sz, arrCap, ulen, ho, _, hpay, rfl⟩ | ⟨_, _, _, _, hp, _⟩⟩
  · obtain ⟨F0, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj
    dsimp only [LkObjPayload.atPtr] at hobj
    have hwf : o.pay.Wf o.hdr o.cap := by
      rcases hinv with ⟨_, hsep⟩
      obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hw, _⟩, _⟩ := sep_iff.mp hsep
      exact (hw p o ho).2.2.2.2.2.1
    rw [hpay] at hwf
    have hfit : bs.length + 1 ≤ 2 ^ 64 := by omega
    rw [show bytes (p + 32#64) (bs ++ [0]) =
        (bytes (p + 32#64) bs ⋆ bytes (p + 32#64 + BitVec.ofNat 64 bs.length) [0]) from
      eq_append_At (p + 32#64) bs [0] (by simpa using hfit)] at hobj
    exact ⟨hlt, _, by fperm hobj⟩
  · cases hp

/-- Exact `lk_tc_to_proj_idx` arithmetic bridge from `LiveNatIn H idxNat n`. -/
theorem liveNatIn_toProjIdx {H : LkHeapMap} {idxNat : BitVec 64} {n : Nat}
    (hwf : LkHeapWf H) (hn : LiveNatIn H idxNat n)
    (hne : (if (idxNat &&& 1#64) = 0#64 then 0xFFFFFFFFFFFFFFFF#64 else idxNat >>> 1#64) ≠
      0xFFFFFFFFFFFFFFFF#64) :
    (if (idxNat &&& 1#64) = 0#64 then 0xFFFFFFFFFFFFFFFF#64 else idxNat >>> 1#64).toNat = n := by
  by_cases hz : (idxNat &&& 1#64) = 0#64
  · rw [ite_eq_left hz] at hne; exact absurd rfl hne
  · rw [ite_eq_right hz]
    rcases hn with (⟨hle, rfl⟩ | ⟨_, o, _, _, _, _, _, ho, _⟩) | ⟨_, _, _, _, hp, _⟩
    · have hlt : n < 2 ^ 63 := by unfold lkMaxSmallNat at hle; omega
      have hbv : (lkBox (BitVec.ofNat 64 n) >>> 1#64) = BitVec.ofNat 64 n := by
        simpa [lkUnbox] using lkBox_unbox_small (BitVec.ofNat 64 n)
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hle)
      rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · have hsc := (hwf idxNat o ho).2
      have hz' : (idxNat &&& 1#64) = 0#64 := by
        unfold isTaggedScalar at hsc; simpa using hsc
      exact absurd hz' hz
    · cases hp

/-- Bounded-MPZ-limb invariant on tracked mutable heap `H` (`limbs.length < lkMaxMpzLimbs`). -/
@[expose] def LkHeapMpzBounded (H : LkHeapMap) : Prop :=
  ∀ p o ma ms md ls lc, H p = some o → o.pay = .mpz ma ms md ls lc → ls.length < lkMaxMpzLimbs

/-- Bridge `LiveNatIn H p n` under `LkLiveHeapInv rt H m` directly to `UpNatAt m p n`. -/
theorem liveNatIn_to_upNatAt {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64} {n : Nat}
    {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (hlimb : LkHeapMpzBounded H)
    (hn : LiveNatIn H p n) : UpNatAt m p n := by
  rcases hn with (⟨hle, rfl⟩ | ⟨hgt, o, ma, ms, md, limbs, lcap, ho, _, hpay, hmd, hms, hpos,
      htop, hval⟩) | ⟨_, _, _, _, hp, _⟩
  · unfold UpNatAt; rw [ite_eq_left hle]
  · unfold UpNatAt; rw [ite_eq_right (by omega : ¬ n ≤ lkMaxSmallNat)]
    have hwf := lkLiveHeapInv_wf hinv p o ho
    obtain ⟨F0, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj
    dsimp only [LkObjPayload.atPtr] at hobj
    have hszLt : limbs.length < 2 ^ 31 := by
      have hl := hlimb p o ma ms md limbs lcap ho hpay
      unfold lkMaxMpzLimbs at hl; omega
    have hmsEq : ms = BitVec.ofNat 32 limbs.length := by
      apply BitVec.eq_of_toNat_eq
      rw [hms, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hmsEq, ite_eq_right hmd] at hobj
    refine ⟨hwf.1, hwf.2, limbs, md, hpos, hszLt, htop, hval,
      ⟨_, by fperm hobj⟩, ⟨_, by fperm hobj⟩, fun i hi => ?_⟩
    rw [array64_split_at md limbs hi] at hobj
    exact ⟨_, by fperm hobj⟩
  · cases hp

private theorem bytes_u64_at24 (p h : BitVec 64) :
    bytes (p + BitVec.ofNat 64 (8 + 2 * 8)) (scalarToBytes i64 h) = cell64 (p + 24#64) h := rfl

/-- Bridge `LiveNameIn H p nm` under `LkLiveHeapInv rt H m` directly to `UpNameAt m p nm`. -/
theorem liveNameIn_to_upNameAt {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hlimb : LkHeapMpzBounded H) :
    ∀ {p : BitVec 64} {nm : LkName}, LiveNameIn H p nm → UpNameAt m p nm
  | p, .anonymous, h => h
  | p, .str pre bs, ⟨pp, sp, hc, hpre, hs⟩ => by
    obtain ⟨hdr, F, htag, _, _, hm⟩ := liveCtor_sep hinv hc
    have htag8 : hdr.tag = 1#8 := BitVec.eq_of_toNat_eq htag
    rw [array64_cons, array64_cons, array64_nil,
      show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show [pp, sp].length = 2 from rfl, bytes_u64_at24] at hm
    exact ⟨hc.1, hc.2.1, ⟨hdr, htag8, _, by fperm hm⟩, pp, sp,
      ⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩,
      liveNameIn_to_upNameAt hinv hlimb hpre, liveStrIn_to_lkStringMemAt hinv hs⟩
  | p, .num pre n, ⟨pp, np, hc, hpre, hn⟩ => by
    obtain ⟨hdr, F, htag, _, _, hm⟩ := liveCtor_sep hinv hc
    have htag8 : hdr.tag = 2#8 := BitVec.eq_of_toNat_eq htag
    rw [array64_cons, array64_cons, array64_nil,
      show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show [pp, np].length = 2 from rfl, bytes_u64_at24] at hm
    exact ⟨hc.1, hc.2.1, ⟨hdr, htag8, _, by fperm hm⟩, pp, np,
      ⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩,
      liveNameIn_to_upNameAt hinv hlimb hpre, liveNatIn_to_upNatAt hinv hlimb hn⟩

/-- Bridge `LiveNameIn H p nm` under `LkLiveHeapInv rt H m` directly to `lkNameMemAt`. -/
theorem liveNameIn_to_lkNameMemAt {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) :
    ∀ {p : BitVec 64} {nm : LkName},
      LiveNameIn H p nm → lkNameMemAt (LiveNatIn H) m nm p
  | _, .anonymous, h => h
  | p, .str pre bs, ⟨pp, sp, hc, hpre, hs⟩ => by
    obtain ⟨hdr, F, htag, _, _, hm⟩ := liveCtor_sep hinv hc
    have htag8 : hdr.tag = 1#8 := BitVec.eq_of_toNat_eq htag
    rw [array64_cons, array64_cons, array64_nil,
      show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show [pp, sp].length = 2 from rfl, bytes_u64_at24] at hm
    exact ⟨hc.2.1, hdr, pp, sp, emp ⋆ F, htag8, by fperm hm,
      liveNameIn_to_lkNameMemAt hinv hpre, liveStrIn_to_lkStringMemAt hinv hs⟩
  | p, .num pre n, ⟨pp, np, hc, hpre, hn⟩ => by
    obtain ⟨hdr, F, htag, _, _, hm⟩ := liveCtor_sep hinv hc
    have htag8 : hdr.tag = 2#8 := BitVec.eq_of_toNat_eq htag
    rw [array64_cons, array64_cons, array64_nil,
      show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show [pp, np].length = 2 from rfl, bytes_u64_at24] at hm
    exact ⟨hc.2.1, hdr, pp, np, emp ⋆ F, htag8, by fperm hm,
      liveNameIn_to_lkNameMemAt hinv hpre, hn⟩

/-- Determinism of `lkNameMemAt (LiveNatIn H) m` for any `LkHeapWf H`. -/
theorem lkNameMemAt_det_of_wf {H : LkHeapMap} {m : Mem 64} (hwf : LkHeapWf H) :
    LkNameMemDet (LiveNatIn H) m :=
  lkNameMemDet_of_nat_det (fun _ _ _ h1 h2 => liveNatIn_func hwf h1 h2)

/-- `LkNatPairCompat (LiveNatIn H) m` under `LkLiveHeapInv rt H m` with bounded MPZ limbs. -/
theorem lkNatPairCompat_of_liveHeapInv {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m)
    (hlimb : ∀ p o ma ms md ls lc, H p = some o → o.pay = .mpz ma ms md ls lc →
      ls.length < lkMaxMpzLimbs) :
    LkNatPairCompat (LiveNatIn H) m := by
  refine ⟨fun p1 p2 k1 k2 h1 h2 => ?_, fun _ _ _ h1 h2 =>
    liveNatIn_func (lkLiveHeapInv_wf hinv) h1 h2⟩
  rcases h1 with h1' | ⟨_, _, _, _, hp, _⟩
  · rcases h2 with h2' | ⟨_, _, _, _, hp, _⟩
    · rcases hinv with ⟨F0, hsep⟩
      obtain ⟨m1, m2, hu, hd, ⟨regs, live, rm, addrs, hnd, hdom, hwf, hm1⟩, hF0⟩ := sep_iff.mp hsep
      have hmAll : (lkHeapObjsMem H addrs ⋆
          (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ F0)) m := by
        have hcomb : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) ⋆
            F0) m := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hF0⟩
        fperm hcomb
      exact lkHeapObjsMem_to_lkNatPairMem hnd hdom
        (fun p o ho => ⟨(hwf p o ho).2.1, (hwf p o ho).2.2.2.2.2.1,
          fun ma ms md ls lc hp => hlimb p o ma ms md ls lc ho hp⟩)
        h1' h2' hmAll
    · cases hp
  · cases hp

/-- Exact `lkEnvLiveMem` → `lkEnvIsQuotInitSpec` discharge (`upEnv = 0#64`!). -/
theorem lkEnvLiveMem_to_isQuotInit {H : LkHeapMap} {envP : BitVec 64} {lkenv : LkEnv}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hEnv : (lkEnvLiveMem H envP lkenv ⋆ F) m)
    (hQ : ∀ qi, (qi ≠ 0#32 → lkenv.quotInit = true) → Q (qi, ()) m) :
    lkEnvIsQuotInitSpec (envP, ()) m Q X := by
  obtain ⟨m1, m2, hu, hd, ⟨_, entries, cap, len, tomb, ver, upGen, qi, tl, slots,
    hq, _, _, _, _, _, hm1⟩, hF⟩ := sep_iff.mp hEnv
  have hm : ((lkEnvStructMem envP entries cap len tomb qi tl ⋆
      cell64 (envP + 40#64) ver ⋆ cell64 (envP + 48#64) 0#64 ⋆
      cell64 (envP + 56#64) upGen ⋆
      (if cap = 0#64 then emp else lkEnvEntriesMem entries slots)) ⋆ F) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hF⟩
  unfold lkEnvStructMem at hm
  refine ⟨qi, 0#64, _, by fperm hm, ?_⟩
  by_cases hbit : (qi &&& 1#32) ≠ 0#32
  · rw [ite_eq_left hbit]
    exact hQ 1#32 fun _ => by rw [← hq]; exact bne_iff_ne.mpr hbit
  · rw [ite_eq_right hbit, ite_eq_left rfl]
    exact hQ 0#32 fun hc => (hc rfl).elim

/-- Exact `lkEnvLiveMem` → `lkSfEnvIsQuotInitSpec` discharge. -/
theorem lkEnvLiveMem_to_sfIsQuotInit {H : LkHeapMap} {envP : BitVec 64} {lkenv : LkEnv}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hEnv : (lkEnvLiveMem H envP lkenv ⋆ F) m)
    (hQ : ∀ qi, (qi ≠ 0#32 → lkenv.quotInit = true) → Q (qi, ()) m) :
    lkSfEnvIsQuotInitSpec (envP, ()) m Q X := by
  obtain ⟨m1, m2, hu, hd, ⟨hNe, entries, cap, len, tomb, ver, upGen, qi, tl, slots,
    hq, _, _, _, _, _, hm1⟩, hF⟩ := sep_iff.mp hEnv
  have hm : ((lkEnvStructMem envP entries cap len tomb qi tl ⋆
      cell64 (envP + 40#64) ver ⋆ cell64 (envP + 48#64) 0#64 ⋆
      cell64 (envP + 56#64) upGen ⋆
      (if cap = 0#64 then emp else lkEnvEntriesMem entries slots)) ⋆ F) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hF⟩
  unfold lkEnvStructMem at hm
  dsimp only [lkSfEnvIsQuotInitSpec]
  rw [ite_eq_right hNe]
  refine ⟨qi, _, by fperm hm, hQ _ fun hne => ?_⟩
  by_cases hbit : (qi &&& 1#32) ≠ 0#32
  · rw [← hq]; exact bne_iff_ne.mpr hbit
  · rw [ite_eq_right hbit] at hne; exact absurd rfl hne

/-- Convert `LkEnvEntryVal` list from `Env/Spec` to `LkEnvSlot` list from `Env/ProofsEnv`. -/
@[expose] def lkEnvEntryToSlot (e : LkEnvEntryVal) : LkEnvSlot :=
  ⟨e.name, e.hash, e.cinfo, e.state⟩

theorem lkEnvEntriesMem_eq_slots (base : BitVec 64) (slots : List LkEnvEntryVal) :
    lkEnvEntriesMem base slots = lkEnvSlots base (slots.map lkEnvEntryToSlot) := by
  induction slots generalizing base with
  | nil => rfl
  | cons e es ih =>
    simp only [lkEnvEntriesMem, List.map_cons, lkEnvSlots, LkEnvEntryVal.atPtr,
      LkEnvSlot.atPtr, lkEnvEntryToSlot, ih]

/-- Soundness of `lkEnvFindSlot`: any returned index `j` has `USED` slot matching `(h, qnm)`. -/
theorem lkEnvFindSlot_some_props (slots : List LkEnvSlot) (kns : Nat → Option LkName)
    (h : BitVec 64) (qnm : LkName) (mask : BitVec 64) :
    ∀ (fuel : Nat) (idx : BitVec 64) (j : Nat),
      lkEnvFindSlot slots kns h qnm mask idx fuel = some j →
      ∃ hi : j < slots.length,
        ((slots[j]'hi).state &&& 3#64) = 1#64 ∧
        (slots[j]'hi).hash = h ∧ kns j = some qnm
  | 0, _, _, hf => by cases hf
  | fuel + 1, idx, j, hf => by
    unfold lkEnvFindSlot at hf
    cases hget : slots[idx.toNat]? with
    | none => rw [hget] at hf; cases hf
    | some ent =>
      rw [hget] at hf; dsimp only at hf
      have hlt : idx.toNat < slots.length := Classical.byContradiction fun hge => by
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
      have hent : slots[idx.toNat]'hlt = ent := by
        rw [List.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
      by_cases h0 : (ent.state &&& 3#64) = 0#64
      · rw [ite_eq_left h0] at hf; cases hf
      · rw [ite_eq_right h0] at hf
        by_cases h1 : (ent.state &&& 3#64) = 1#64 ∧ ent.hash = h ∧ kns idx.toNat = some qnm
        · rw [ite_eq_left h1] at hf
          injection hf with hj; subst hj
          exact ⟨hlt, hent ▸ h1.1, hent ▸ h1.2.1, h1.2.2⟩
        · rw [ite_eq_right h1] at hf
          exact lkEnvFindSlot_some_props slots kns h qnm mask fuel _ j hf

/-- Exact `lkEnvLiveMem` → `lkSfEnvFindLocalSpec` soundness bridge: any non-zero returned `ciP`
realizes a `ci : LkConstInfo` in `H` with `lkenv.find? qnm = some ci`! -/
theorem lkEnvLiveMem_to_sfEnvFindLocal {rt : BitVec 64} {H : LkHeapMap}
    {pool envP nameP : BitVec 64} {lkenv : LkEnv} {qnm : LkName}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hlimb : LkHeapMpzBounded H) (hnm : LiveNameIn H nameP qnm)
    (hEnv : (lkEnvLiveMem H envP lkenv ⋆ F) m)
    (hPow : ∀ (cap : BitVec 64) (Rc : Mem 64 → Prop),
      (cell64 (envP + 8#64) cap ⋆ Rc) m → cap ≠ 0#64 →
      (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59)
    (hQ : ∀ ciP, (ciP ≠ 0#64 → ∃ ci, LiveCInfoIn H ciP ci ∧ lkenv.find? qnm = some ci) →
      Q (ciP, ()) m) :
    lkSfEnvFindLocalSpec (pool, envP, nameP, ()) m Q X := by
  dsimp only [lkSfEnvFindLocalSpec]
  obtain ⟨m1, m2, hu, hd, ⟨hEnvNe, entries, cap, len, tomb, ver, upGen, qi, tl, slots,
    _, _, hsl, _, hsnd, _, hm1⟩, hF⟩ := sep_iff.mp hEnv
  have hUpQ := liveNameIn_to_upNameAt hinv hlimb hnm
  have hNmNe : nameP ≠ 0#64 := hUpQ.ne_zero
  rw [ite_eq_right (fun h => h.elim hEnvNe hNmNe)]
  have hm : ((lkEnvStructMem envP entries cap len tomb qi tl ⋆
      cell64 (envP + 40#64) ver ⋆ cell64 (envP + 48#64) 0#64 ⋆
      cell64 (envP + 56#64) upGen ⋆
      (if cap = 0#64 then emp else lkEnvEntriesMem entries slots)) ⋆ F) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hF⟩
  unfold lkEnvStructMem at hm
  refine ⟨entries, cap, _, by fperm hm, ?_⟩
  by_cases hloc : cap ≠ 0#64 ∧ entries ≠ 0#64
  · rw [ite_eq_left hloc]
    obtain ⟨hpow, hclt⟩ := hPow cap _ (by fperm hm) hloc.1
    rw [ite_eq_right hloc.1, lkEnvEntriesMem_eq_slots] at hm
    let mslots := slots.map lkEnvEntryToSlot
    let kns : Nat → Option LkName := fun i =>
      if h : i < slots.length then
        if hst : (slots[i].state &&& 3#64) = 1#64 then
          some (hsnd slots[i] (List.getElem_mem h) hst).choose
        else none
      else none
    have hMeta : LkEnvSlotsMeta m mslots kns := by
      intro i hi hst
      have hi' : i < slots.length := by simpa [mslots] using hi
      have hst' : (slots[i].state &&& 3#64) = 1#64 := by
        simpa [mslots, lkEnvEntryToSlot] using hst
      have hspec := (hsnd slots[i] (List.getElem_mem hi') hst').choose_spec
      obtain ⟨ci, hnmI, _, _, _, _⟩ := hspec
      have hUpI := liveNameIn_to_upNameAt hinv hlimb hnmI
      refine ⟨(hsnd slots[i] (List.getElem_mem hi') hst').choose, ?_,
        by simpa [mslots, lkEnvEntryToSlot] using hUpI.ne_zero,
        by simpa [mslots, lkEnvEntryToSlot] using hUpI⟩
      simp [kns, hi', hst']
    refine ⟨mslots, kns, qnm, _, hpow, hclt, by simp [mslots, hsl], by fperm hm, hUpQ, hMeta, ?_⟩
    cases hfs : lkEnvFindSlot mslots kns qnm.hash qnm (cap - 1#64)
        (qnm.hash &&& (cap - 1#64)) cap.toNat with
    | none => exact hQ 0#64 fun hc => (hc rfl).elim
    | some j =>
      obtain ⟨hj, hstJ, _, hkJ⟩ := lkEnvFindSlot_some_props mslots kns qnm.hash qnm _ _ _ j hfs
      have hj' : j < slots.length := by simpa [mslots] using hj
      have hstJ' : (slots[j].state &&& 3#64) = 1#64 := by
        simpa [mslots, lkEnvEntryToSlot] using hstJ
      have hkEq : (hsnd slots[j] (List.getElem_mem hj') hstJ').choose = qnm := by
        simp only [kns, hj', hstJ', ↓reduceDIte, Option.some.injEq] at hkJ; exact hkJ
      obtain ⟨ci, _, _, hci, _, hfind⟩ := (hsnd slots[j] (List.getElem_mem hj') hstJ').choose_spec
      rw [hkEq] at hfind
      have hciEq : (mslots[j]!).cinfo = slots[j].cinfo := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        simp [mslots, lkEnvEntryToSlot]
      dsimp only; rw [hciEq]
      exact hQ slots[j].cinfo fun _ => ⟨ci, hci, hfind⟩
  · rw [ite_eq_right hloc]
    exact hQ 0#64 fun hc => (hc rfl).elim

/-! ## 3. Pure CIC Semantic Bridges (`eqv`, `strLit`, `Nat`, `Bool`, `Level`, `VLCtx`, `Unfold`) -/

/-- `TrExprS` is invariant under `LkExpr.eqv`. -/
theorem trExprS_of_eqv {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {e1 e2 : LkExpr} {v : VExpr}
    (heq : e1.eqv e2 = true) (h1 : TrExprS env lkenv lps Δ e1 v) :
    TrExprS env lkenv lps Δ e2 v := by
  induction h1 generalizing e2 with
  | bvar hlu =>
    cases e2 <;> try cases heq
    simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at heq; subst heq; exact .bvar hlu
  | fvar hlu =>
    cases e2 <;> try cases heq
    simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at heq; subst heq; exact .fvar hlu
  | sort hu =>
    cases e2 <;> try cases heq
    simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at heq; subst heq; exact .sort hu
  | const hus =>
    cases e2 <;> try cases heq
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true, beq_iff_eq] at heq
    rcases heq with ⟨rfl, rfl⟩; exact .const hus
  | app _ _ ihf iha =>
    cases e2 <;> try cases heq
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at heq
    exact .app (ihf heq.1) (iha heq.2)
  | lam _ _ iht ihb =>
    cases e2 <;> try cases heq
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
      Bool.and_eq_true] at heq
    exact .lam (iht heq.1) (ihb heq.2)
  | forallE _ _ iht ihb =>
    cases e2 <;> try cases heq
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
      Bool.and_eq_true] at heq
    exact .forallE (iht heq.1) (ihb heq.2)
  | letE _ _ htyT hvalT _ iht ihv ihb =>
    cases e2 <;> try cases heq
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.and_true,
      Bool.and_eq_true, beq_iff_eq] at heq
    exact .letE (iht heq.1.1.2) (ihv heq.1.2) htyT hvalT (ihb heq.2)
  | lit =>
    cases e2 <;> try cases heq
    simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at heq; subst heq; exact .lit
  | mdata _ ihe =>
    cases e2 <;> try cases heq
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at heq
    exact .mdata (ihe heq.2)
  | proj _ heT hpr ihe =>
    cases e2 <;> try cases heq
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true, beq_iff_eq] at heq
    rcases heq with ⟨⟨rfl, rfl⟩, he2⟩; exact .proj (ihe he2) heT hpr

theorem trTyping_of_eqv {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {e1 e2 ty : LkExpr} (heq : e1.eqv e2 = true) (h1 : TrTyping env lkenv lps Δ e1 ty) :
    TrTyping env lkenv lps Δ e2 ty :=
  let ⟨e', ty', htrE, htrT, hT⟩ := h1; ⟨e', ty', trExprS_of_eqv heq htrE, htrT, hT⟩

/-- Outer `.lam` binder compatibility for `TcCheckRule` transport across `eqv`. -/
@[expose] def LkExprLamBinderMatch (e1 e2 : LkExpr) : Prop :=
  match e1, e2 with
  | .lam nm1 A1 _ bi1, .lam nm2 A2 _ bi2 => nm1 = nm2 ∧ A1 = A2 ∧ bi1 = bi2
  | .mdata _ c1, .mdata _ c2 => LkExprLamBinderMatch c1 c2
  | _, _ => True

theorem tcCheckRule_of_eqv {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {e1 e2 ty : LkExpr} (heq : e1.eqv e2 = true) (hlam : LkExprLamBinderMatch e1 e2)
    (h1 : TcCheckRule env lkenv lps Δ e1 ty) : TcCheckRule env lkenv lps Δ e2 ty := by
  induction h1 generalizing e2 with
  | bvar hlu hty hT =>
    cases e2 <;> try cases heq
    simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at heq; subst heq; exact .bvar hlu hty hT
  | fvar hlu hty hT =>
    cases e2 <;> try cases heq
    simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at heq; subst heq; exact .fvar hlu hty hT
  | sort hu =>
    cases e2 <;> try cases heq
    simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at heq; subst heq; exact .sort hu
  | const hf hvc hus hlen hty =>
    cases e2 <;> try cases heq
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true, beq_iff_eq] at heq
    rcases heq with ⟨rfl, rfl⟩; exact .const hf hvc hus hlen hty
  | app hf ha hfT haT hconv hret =>
    cases e2 <;> try cases heq
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at heq
    exact .app (trExprS_of_eqv heq.1 hf) (trExprS_of_eqv heq.2 ha) hfT haT hconv hret
  | lam hA hb hB hAT hbT =>
    cases e2 <;> try cases heq
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
      Bool.and_eq_true] at heq
    rcases hlam with ⟨rfl, rfl, rfl⟩
    exact .lam (trExprS_of_eqv heq.1 hA) (trExprS_of_eqv heq.2 hb) hB hAT hbT
  | forallE hA hB hu hv hAT hBT =>
    cases e2 <;> try cases heq
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
      Bool.and_eq_true] at heq
    exact .forallE (trExprS_of_eqv heq.1 hA) (trExprS_of_eqv heq.2 hB) hu hv hAT hBT
  | letE hty hval htyT hvalT hbody hbodyTy hbT =>
    cases e2 <;> try cases heq
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.and_true,
      Bool.and_eq_true, beq_iff_eq] at heq
    exact .letE (trExprS_of_eqv heq.1.1.2 hty) (trExprS_of_eqv heq.1.2 hval) htyT hvalT
      (trExprS_of_eqv heq.2 hbody) hbodyTy hbT
  | lit hty hT =>
    cases e2 <;> try cases heq
    simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at heq; subst heq; exact .lit hty hT
  | mdata _ ih =>
    cases e2 <;> try cases heq
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at heq
    exact .mdata (ih heq.2 hlam)
  | proj he heT hpr hty =>
    cases e2 <;> try cases heq
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true, beq_iff_eq] at heq
    rcases heq with ⟨⟨rfl, rfl⟩, he2⟩; exact .proj (trExprS_of_eqv he2 he) heT hpr hty

theorem tcInferPre_of_eqv {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {io : Bool} {e1 e2 : LkExpr}
    (heq : e1.eqv e2 = true) (h : TcInferPre env lkenv lps Δ io e1) :
    TcInferPre env lkenv lps Δ io e2 := fun hio =>
  let ⟨e', T, htr, hT⟩ := h hio
  ⟨e', T, trExprS_of_eqv heq htr, hT⟩

theorem tcInferPost_of_eqv {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {denE : BitVec 64 → LkExpr → Prop} {Δ : VLCtx} {e1 e2 : LkExpr} {r : BitVec 64}
    (heq : e1.eqv e2 = true) (hlam : LkExprLamBinderMatch e1 e2)
    (h : TcInferPost env lkenv lps denE Δ e1 r) :
    TcInferPost env lkenv lps denE Δ e2 r :=
  let ⟨rE, e', r', u, hdr, hchk, htrE, htrR, hT, hS⟩ := h
  ⟨rE, e', r', u, hdr, tcCheckRule_of_eqv heq hlam hchk, trExprS_of_eqv heq htrE, htrR, hT, hS⟩

/-- Exact `TrExprS` translation of `lkStrLitToCtorPure bs` equals `trStrLit bs`! -/
theorem trExprS_lkStrLitToCtorPure {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} (bs : List UInt8) :
    TrExprS env lkenv lps Δ (lkStrLitToCtorPure bs) (trStrLit bs) := by
  unfold lkStrLitToCtorPure trStrLit
  have hchar : TrExprS env lkenv lps Δ (.const (lkStrName1 "Char") []) (.const vNameChar []) :=
    .const rfl
  have hnil : TrExprS env lkenv lps Δ
      (.app (.const (lkStrName2 "List" "nil") [.zero]) (.const (lkStrName1 "Char") []))
      (.app (.const vNameListNil [.zero]) (.const vNameChar [])) :=
    .app (.const rfl) hchar
  have hcons : TrExprS env lkenv lps Δ
      (.app (.const (lkStrName2 "List" "cons") [.zero]) (.const (lkStrName1 "Char") []))
      (.app (.const vNameListCons [.zero]) (.const vNameChar [])) :=
    .app (.const rfl) hchar
  have hofNat : TrExprS env lkenv lps Δ
      (.const (lkStrName2 "Char" "ofNat") []) (.const vNameCharOfNat []) :=
    .const rfl
  have hofList : TrExprS env lkenv lps Δ
      (.const (lkStrName2 "String" "ofList") []) (.const vNameStringOfList []) :=
    .const rfl
  refine .app hofList ?_
  generalize lkUtf8CodePoints bs = cps
  induction cps with
  | nil => exact hnil
  | cons cp rest ih => exact .app (.app hcons (.app hofNat .lit)) ih

/-- Exact `VLevel` existence when `u` has no `.mvar` and every `.param` occurs in `lps`. -/
theorem lkLookupParamIdx_isSome_of_mem {lps : List LkName} {nm : LkName} (h : nm ∈ lps) :
    ∃ i, lkLookupParamIdx lps nm = some i := by
  induction lps with
  | nil => cases h
  | cons p ps ih =>
    unfold lkLookupParamIdx
    by_cases hp : (p == nm) = true
    · exact ⟨0, by simp [hp]⟩
    · rcases List.mem_cons.mp h with rfl | hm
      · exact absurd (beq_self_eq_true nm) hp
      · obtain ⟨j, hj⟩ := ih hm
        exact ⟨j + 1, by simp [hp, hj]⟩

/-- Predicate asserting every `.param nm` in `u` belongs to `lps` and `u` has no `.mvar`. -/
@[expose] def LkLevelParamsIn (lps : List LkName) : LkLevel → Prop
  | .zero => True
  | .succ u => LkLevelParamsIn lps u
  | .max u v => LkLevelParamsIn lps u ∧ LkLevelParamsIn lps v
  | .imax u v => LkLevelParamsIn lps u ∧ LkLevelParamsIn lps v
  | .param nm => nm ∈ lps
  | .mvar _ => False

theorem lkLevelToVLevel_of_paramsIn {lps : List LkName} {u : LkLevel}
    (h : LkLevelParamsIn lps u) : ∃ u', lkLevelToVLevel lps u = some u' := by
  induction u with
  | zero => exact ⟨.zero, rfl⟩
  | succ u ih =>
    obtain ⟨u', hu'⟩ := ih h
    exact ⟨.succ u', by simp [lkLevelToVLevel, hu']⟩
  | max u v ihu ihv =>
    obtain ⟨u', hu'⟩ := ihu h.1; obtain ⟨v', hv'⟩ := ihv h.2
    exact ⟨.max u' v', by simp [lkLevelToVLevel, hu', hv']⟩
  | imax u v ihu ihv =>
    obtain ⟨u', hu'⟩ := ihu h.1; obtain ⟨v', hv'⟩ := ihv h.2
    exact ⟨.imax u' v', by simp [lkLevelToVLevel, hu', hv']⟩
  | param nm =>
    obtain ⟨i, hi⟩ := lkLookupParamIdx_isSome_of_mem h
    exact ⟨.param i, by simp [lkLevelToVLevel, hi]⟩
  | mvar _ => exact False.elim h

/-- Exact byte-pattern verification for `lkStrEqU64Le` on ASCII keywords (`≤ 8` bytes). -/
@[expose] def lkBytesMatchU64Le (bs : List UInt8) (len : Nat) (w0 w1 : BitVec 64) : Prop :=
  ∃ hlen : bs.length = len,
    ∀ i (hi : i < len),
      (bs[i]'(hlen.symm ▸ hi)).toBitVec.setWidth 32 = lkU64LeWant (BitVec.ofNat 64 i) w0 w1

private theorem ui8_eq_of_setWidth32 (b : UInt8) (v : BitVec 32) (c : UInt8)
    (h1 : b.toBitVec.setWidth 32 = v) (h2 : c.toBitVec.setWidth 32 = v) : b = c := by
  have hbv : b.toBitVec = c.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    have ht := congrArg BitVec.toNat (h1.trans h2.symm)
    have hbL := b.toBitVec.isLt; have hcL := c.toBitVec.isLt
    simpa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : b.toBitVec.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : c.toBitVec.toNat < 2 ^ 32)] using ht
  cases b; cases c; exact congrArg UInt8.ofBitVec hbv

private theorem lkBytesMatch4 {bs : List UInt8} {w0 : BitVec 64} {c0 c1 c2 c3 : UInt8}
    (h : lkBytesMatchU64Le bs 4 w0 0#64)
    (h0 : c0.toBitVec.setWidth 32 = lkU64LeWant 0#64 w0 0#64)
    (h1 : c1.toBitVec.setWidth 32 = lkU64LeWant 1#64 w0 0#64)
    (h2 : c2.toBitVec.setWidth 32 = lkU64LeWant 2#64 w0 0#64)
    (h3 : c3.toBitVec.setWidth 32 = lkU64LeWant 3#64 w0 0#64) : bs = [c0, c1, c2, c3] := by
  rcases h with ⟨hlen, hb⟩
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> try (simp at hlen)
  rw [ui8_eq_of_setWidth32 b0 _ c0 (hb 0 (by decide)) h0,
      ui8_eq_of_setWidth32 b1 _ c1 (hb 1 (by decide)) h1,
      ui8_eq_of_setWidth32 b2 _ c2 (hb 2 (by decide)) h2,
      ui8_eq_of_setWidth32 b3 _ c3 (hb 3 (by decide)) h3]

theorem lkBytesMatchU64Le_bool {bs : List UInt8}
    (h : lkBytesMatchU64Le bs 4 0x000000006C6F6F42#64 0#64) : bs = "Bool".toUTF8.toList := by
  rw [lkBytesMatch4 h (c0 := 0x42) (c1 := 0x6F) (c2 := 0x6F) (c3 := 0x6C)
    (by decide) (by decide) (by decide) (by decide), byteArray_toList_eq_data_toList]; decide

theorem lkBytesMatchU64Le_true {bs : List UInt8}
    (h : lkBytesMatchU64Le bs 4 0x0000000065757274#64 0#64) : bs = "true".toUTF8.toList := by
  rw [lkBytesMatch4 h (c0 := 0x74) (c1 := 0x72) (c2 := 0x75) (c3 := 0x65)
    (by decide) (by decide) (by decide) (by decide), byteArray_toList_eq_data_toList]; decide

theorem lkBytesMatchU64Le_nat {bs : List UInt8}
    (h : lkBytesMatchU64Le bs 3 0x000000000074614E#64 0#64) : bs = "Nat".toUTF8.toList := by
  rcases h with ⟨hlen, hb⟩
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩⟩ <;> try (simp at hlen)
  rw [ui8_eq_of_setWidth32 b0 _ 0x4E (hb 0 (by decide)) (by decide),
      ui8_eq_of_setWidth32 b1 _ 0x61 (hb 1 (by decide)) (by decide),
      ui8_eq_of_setWidth32 b2 _ 0x74 (hb 2 (by decide)) (by decide),
      byteArray_toList_eq_data_toList]; decide

theorem lkBytesMatchU64Le_zero {bs : List UInt8}
    (h : lkBytesMatchU64Le bs 4 0x000000006F72657A#64 0#64) : bs = "zero".toUTF8.toList := by
  rw [lkBytesMatch4 h (c0 := 0x7A) (c1 := 0x65) (c2 := 0x72) (c3 := 0x6F)
    (by decide) (by decide) (by decide) (by decide), byteArray_toList_eq_data_toList]; decide

theorem lkBytesMatchU64Le_succ {bs : List UInt8}
    (h : lkBytesMatchU64Le bs 4 0x0000000063637573#64 0#64) : bs = "succ".toUTF8.toList := by
  rw [lkBytesMatch4 h (c0 := 0x73) (c1 := 0x75) (c2 := 0x63) (c3 := 0x63)
    (by decide) (by decide) (by decide) (by decide), byteArray_toList_eq_data_toList]; decide

/-- `VLCtx.WF` directly implies Layer 1A `VEnv.CtxWF` on `vLCtxToVCtx`. -/
theorem vLCtx_wf_to_ctxWF {env : SpecVEnv} {U : Nat} {es : List (Option LkName × VLocalDecl)}
    (hwf : VLCtx.WF env U es) : env.CtxWF U (vLCtxToVCtx es) := by
  induction hwf with
  | nil => exact .nil
  | vlam _ hty ih => exact .cons ih hty
  | vlet _ _ _ ih => exact ih

/-- Distinct-`fvar` invariant for `VLCtx` (guaranteed by `LkNameGen` freshness). -/
@[expose] def VLCtx.FVarsNodup : List (Option LkName × VLocalDecl) → Prop
  | [] => True
  | (none, _) :: rest => VLCtx.FVarsNodup rest
  | (some fv, _) :: rest =>
    (∀ entry ∈ rest, entry.1 ≠ some fv) ∧ VLCtx.FVarsNodup rest

/-- Every entry type/value in `LiveVLCtxChainIn` is `bvar`-closed (`structLooseBVarRange = 0`)
and has a `VLCtx.WF` proof; this bundled predicate holds for every Lean 4 kernel `LocalCtx`. -/
@[expose] def LiveVLCtxChainWf (env : SpecVEnv) (lkenv : LkEnv) (lps : List LkName)
    (H : LkHeapMap) : BitVec 64 → List (Option LkName × VLocalDecl) → Prop
  | p, [] => p = 1#64
  | p, (fv?, .vlam ty') :: rest =>
    ∃ (dp np idxp fidp unp typ : BitVec 64) (idx : Nat) (fid un : LkName)
      (tyE : LkExpr) (bi : LkBinderInfo),
      LkTwoZoneCtor H LkPersistMap.empty p 0 [dp, np] (scalarToBytes i64 fid.hash) ∧
      LkTwoZoneCtor H LkPersistMap.empty dp 0
        [idxp, fidp, unp, typ] [bi.toU8.toNat.toUInt8] ∧
      LiveNatIn H idxp idx ∧ LiveNameIn H fidp fid ∧ LiveNameIn H unp un ∧
      LiveExprIn H typ tyE ∧ fv? = some fid ∧
      tyE.structLooseBVarRange = 0 ∧
      TrExprS env lkenv lps ⟨rest⟩ tyE ty' ∧
      LiveVLCtxChainWf env lkenv lps H np rest
  | p, (fv?, .vlet ty' val') :: rest =>
    ∃ (dp np idxp fidp unp typ valp : BitVec 64) (idx : Nat) (fid un : LkName)
      (tyE valE : LkExpr),
      LkTwoZoneCtor H LkPersistMap.empty p 0 [dp, np] (scalarToBytes i64 fid.hash) ∧
      LkTwoZoneCtor H LkPersistMap.empty dp 1 [idxp, fidp, unp, typ, valp] [] ∧
      LiveNatIn H idxp idx ∧ LiveNameIn H fidp fid ∧ LiveNameIn H unp un ∧
      LiveExprIn H typ tyE ∧ LiveExprIn H valp valE ∧ fv? = some fid ∧
      tyE.structLooseBVarRange = 0 ∧ valE.structLooseBVarRange = 0 ∧
      TrExprS env lkenv lps ⟨rest⟩ tyE ty' ∧ TrExprS env lkenv lps ⟨rest⟩ valE val' ∧
      LiveVLCtxChainWf env lkenv lps H np rest

theorem liveVLCtxChainWf_to_chainIn {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {H : LkHeapMap} :
    ∀ {p : BitVec 64} {es : List (Option LkName × VLocalDecl)},
      LiveVLCtxChainWf env lkenv lps H p es → LiveVLCtxChainIn env lkenv lps H p ⟨es⟩
  | _, [], h => by unfold LiveVLCtxChainIn; exact h
  | _, (_, .vlam _) :: _, ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi,
      hc, hdc, hi, hf, hu, ht, hfv, _, htr, hr⟩ => by
    unfold LiveVLCtxChainIn
    exact ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi,
      hc, hdc, hi, hf, hu, ht, hfv, htr, liveVLCtxChainWf_to_chainIn hr⟩
  | _, (_, .vlet _ _) :: _, ⟨dp, np, idxp, fidp, unp, typ, valp, idx, fid, un, tyE, valE,
      hc, hdc, hi, hf, hu, ht, hv, hfv, _, _, htrt, htrv, hr⟩ => by
    unfold LiveVLCtxChainIn
    exact ⟨dp, np, idxp, fidp, unp, typ, valp, idx, fid, un, tyE, valE,
      hc, hdc, hi, hf, hu, ht, hv, hfv, htrt, htrv, liveVLCtxChainWf_to_chainIn hr⟩

/-- Any `fvar` resolved by `vLCtxLookupFVar es id = some _` appears in `es`. -/
theorem vLCtxLookupFVar_mem_entries {es : List (Option LkName × VLocalDecl)} {id : LkName}
    {v : VExpr} (h : vLCtxLookupFVar es id = some v) : ∃ d, (some id, d) ∈ es := by
  induction es generalizing v with
  | nil => cases h
  | cons entry rest ih =>
    rcases entry with ⟨fv?, d⟩; cases d <;> cases fv? <;> simp only [vLCtxLookupFVar] at h
    · cases hm : vLCtxLookupFVar rest id <;> rw [hm] at h <;> try cases h
      exact let ⟨d', h'⟩ := ih hm; ⟨d', List.mem_cons_of_mem _ h'⟩
    · rename_i fv; by_cases heq : (fv == id) = true
      · rw [beq_iff_eq.mp heq]; exact ⟨_, List.mem_cons_self⟩
      · rw [ite_eq_right (by simp [heq])] at h
        cases hm : vLCtxLookupFVar rest id <;> rw [hm] at h <;> try cases h
        exact let ⟨d', h'⟩ := ih hm; ⟨d', List.mem_cons_of_mem _ h'⟩
    · exact let ⟨d', h'⟩ := ih h; ⟨d', List.mem_cons_of_mem _ h'⟩
    · rename_i fv; by_cases heq : (fv == id) = true
      · rw [beq_iff_eq.mp heq]; exact ⟨_, List.mem_cons_self⟩
      · rw [ite_eq_right (by simp [heq])] at h
        exact let ⟨d', h'⟩ := ih h; ⟨d', List.mem_cons_of_mem _ h'⟩

private theorem vExpr_lams_liftN (tys : List VExpr) (body : VExpr) (n k : Nat) :
    (VExpr.lams tys body).liftN n k =
      VExpr.lams (tys.mapIdx fun i t => t.liftN n (k + i)) (body.liftN n (k + tys.length)) := by
  induction tys generalizing k with
  | nil => simp [VExpr.lams]
  | cons t ts ih =>
    rw [List.mapIdx_cons]
    change (VExpr.lam t (VExpr.lams ts body)).liftN n k =
      VExpr.lam (t.liftN n (k + 0))
        (VExpr.lams (ts.mapIdx fun i s => s.liftN n (k + (i + 1)))
          (body.liftN n (k + (ts.length + 1))))
    simp only [VExpr.liftN, Nat.add_zero]
    rw [ih (k + 1), show k + 1 + ts.length = k + (ts.length + 1) by omega]
    congr 2
    apply List.ext_getElem (by simp)
    intro i _ _
    simp only [List.getElem_mapIdx]
    congr 1; omega

private theorem vExpr_hasBVar_liftN (e : VExpr) :
    ∀ (n k idx : Nat), idx < k → (e.liftN n k).hasBVar idx = e.hasBVar idx := by
  induction e with
  | bvar i =>
    intro n k idx hlt; dsimp only [VExpr.liftN]
    by_cases hki : k ≤ i
    · rw [ite_eq_left hki]; simp only [VExpr.hasBVar]
      have h1 : i ≠ idx := by omega
      have h2 : i + n ≠ idx := by omega
      simp [beq_false_of_ne h1, beq_false_of_ne h2]
    · rw [ite_eq_right hki]
  | sort _ | const _ _ => intro _ _ _ _; rfl
  | app f a ihf iha =>
    intro n k idx hlt; simp only [VExpr.liftN, VExpr.hasBVar, ihf n k idx hlt, iha n k idx hlt]
  | lam ty b iht ihb =>
    intro n k idx hlt
    simp only [VExpr.liftN, VExpr.hasBVar, iht n k idx hlt, ihb n (k + 1) (idx + 1) (by omega)]
  | forallE ty b iht ihb =>
    intro n k idx hlt
    simp only [VExpr.liftN, VExpr.hasBVar, iht n k idx hlt, ihb n (k + 1) (idx + 1) (by omega)]

private theorem trProjPeelParams_liftN {env : SpecVEnv} {U k n : Nat}
    {Γ Γ' : List VExpr} {r rOut : VExpr} {ps : List VExpr}
    (hcl : env.Closed)
    (h : TrProjPeelParams env U Γ r ps rOut)
    (hl : CtxLift k n Γ Γ') :
    TrProjPeelParams env U Γ' (r.liftN n k) (ps.map (fun p => p.liftN n k)) (rOut.liftN n k) := by
  induction h with
  | nil => exact .nil
  | @cons r0 dom0 body0 p0 ps0 rOut0 u0 hdeq hp _ ih =>
    have hdeq' := hdeq.liftN hcl hl
    have hp' := hp.liftN hcl hl
    simp only [VExpr.liftN] at hdeq'
    have hinst := VExpr.liftN_inst_le body0 p0 n 0 k (Nat.zero_le k)
    simp only [Nat.sub_zero] at hinst
    exact .cons hdeq' hp' (hinst ▸ ih)

private theorem trProjFields_liftN {env : SpecVEnv} {U k n : Nat}
    {Γ Γ' : List VExpr} {I : VName} {ls : List VLevel} {params idxs : List VExpr} {e' : VExpr}
    {isRec : Bool} {nfields : Nat} {isPropType : Prop} {r : VExpr} {curIdx rem : Nat}
    {projE projTy : VExpr} (hcl : env.Closed)
    (h : TrProjFields env U Γ I ls params idxs e' isRec nfields isPropType r curIdx rem
      projE projTy)
    (hl : CtxLift k n Γ Γ') :
    TrProjFields env U Γ' I ls (params.map (fun p => p.liftN n k))
      (idxs.map (fun p => p.liftN n k)) (e'.liftN n k) isRec nfields isPropType
      (r.liftN n k) curIdx rem (projE.liftN n k) (projTy.liftN n k) := by
  have hRec : ∀ {curIdx0 s0 projE0 dom0},
      IsRecProjApp env U Γ I ls params idxs e' isRec nfields curIdx0 s0 projE0 dom0 →
      IsRecProjApp env U Γ' I ls (params.map (fun p => p.liftN n k))
        (idxs.map (fun p => p.liftN n k)) (e'.liftN n k) isRec nfields curIdx0 s0
        (projE0.liftN n k) (dom0.liftN n k) := by
    intro curIdx0 s0 projE0 dom0
      ⟨rci, recLs, motive, minor, mDom, mBody, fTys, ihTys,
        hrc, hls, hlen, hwf, hmd, hmeq, hmdef, hlt, hft, hih, hmin, hpeq, hty⟩
    refine ⟨rci, recLs, motive.liftN n k, minor.liftN n k,
      mDom.mapIdx (fun i t => t.liftN n (k + i)), mBody.liftN n (k + mDom.length),
      fTys.mapIdx (fun i t => t.liftN n (k + i)),
      ihTys.mapIdx (fun i t => t.liftN n (k + fTys.length + i)),
      hrc, hls, hlen, hwf, by simp [hmd],
      by rw [hmeq, vExpr_lams_liftN],
      ?_, hlt, by simp [hft], fun hnr => by simp [hih hnr], ?_, ?_, hty.liftN hcl hl⟩
    · have hd := hmdef.liftN hcl hl
      rw [VExpr.liftN_apps, List.map_append] at hd
      simpa [VExpr.liftN] using hd
    · rw [hmin, vExpr_lams_liftN]
      have hidx : ¬ k + (fTys ++ ihTys).length ≤ ihTys.length + (nfields - 1 - curIdx0) := by
        simp only [List.length_append, hft]; omega
      simp only [VExpr.liftN, ite_eq_right hidx, List.length_mapIdx]
      congr 1
      apply List.ext_getElem (by simp)
      intro j hj1 hj2
      by_cases hltF : j < fTys.length
      · have hltM : j < (fTys.mapIdx fun i t => t.liftN n (k + i)).length := by simpa using hltF
        rw [List.getElem_mapIdx, List.getElem_append_left hltF, List.getElem_append_left hltM,
          List.getElem_mapIdx]
      · have hgeF : fTys.length ≤ j := Nat.le_of_not_lt hltF
        have hgeM : (fTys.mapIdx fun i t => t.liftN n (k + i)).length ≤ j := by simpa using hgeF
        rw [List.getElem_mapIdx, List.getElem_append_right hgeF, List.getElem_append_right hgeM,
          List.getElem_mapIdx]
        simp only [List.length_mapIdx]
        have hadd : k + j = k + fTys.length + (j - fTys.length) := by omega
        rw [hadd]
    · rw [hpeq, VExpr.liftN_apps]
      simp [VExpr.liftN, List.map_append]
  induction h with
  | done hdeq hdom hguard hrec =>
    have hdeq' := hdeq.liftN hcl hl; simp only [VExpr.liftN] at hdeq'
    exact .done hdeq' (hdom.liftN hcl hl) (fun hp => (hguard hp).liftN hcl hl) (hRec hrec)
  | @stepNonDep r0 dom0 body0 _ _ _ _ _ hdeq hnb _ ih =>
    have hdeq' := hdeq.liftN hcl hl; simp only [VExpr.liftN] at hdeq'
    have hinst := VExpr.liftN_inst_le body0 (.sort .zero) n 0 k (Nat.zero_le k)
    simp only [VExpr.liftN] at hinst
    exact .stepNonDep hdeq'
      (by rw [vExpr_hasBVar_liftN _ n (k + 1) 0 (Nat.zero_lt_succ k)]; exact hnb)
      (hinst ▸ ih)
  | @stepDep r0 dom0 body0 projCur0 _ _ _ _ _ _ hdeq hb hdom hguard hrec _ ih =>
    have hdeq' := hdeq.liftN hcl hl; simp only [VExpr.liftN] at hdeq'
    have hinst := VExpr.liftN_inst_le body0 projCur0 n 0 k (Nat.zero_le k)
    simp only [Nat.sub_zero] at hinst
    exact .stepDep hdeq'
      (by rw [vExpr_hasBVar_liftN _ n (k + 1) 0 (Nat.zero_lt_succ k)]; exact hb)
      (hdom.liftN hcl hl) (fun hp => (hguard hp).liftN hcl hl) (hRec hrec) (hinst ▸ ih)

/-- Generalized `TrProj` lifting under arbitrary de Bruijn `CtxLift k n Γ Γ'`. -/
theorem trProj_liftN {env : SpecVEnv} {lkenv : LkEnv} {U k n : Nat}
    {Γ Γ' : List VExpr} {sname : LkName} {idx : Nat} {e' eTy projE projTy : VExpr}
    (hcl : env.Closed)
    (h : TrProj env lkenv U Γ sname idx e' eTy projE projTy)
    (hl : CtxLift k n Γ Γ') :
    TrProj env lkenv U Γ' sname idx (e'.liftN n k) (eTy.liftN n k)
      (projE.liftN n k) (projTy.liftN n k) := by
  obtain ⟨iv, ctorNm, cv, cci, ls, params, idxs, uTy, rFields,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hdeq, hpeel, hfields⟩ := h
  have hclC : (cci.type.instL ls).ClosedN 0 := VExpr.closedN_instL (hcl.1 _ _ h7).2
  have hdeq' := hdeq.liftN hcl hl
  rw [VExpr.liftN_apps, List.map_append] at hdeq'
  simp only [VExpr.liftN] at hdeq'
  have hpeel' := trProjPeelParams_liftN hcl hpeel hl
  rw [VExpr.liftN_closed (VExpr.closedN_mono (Nat.zero_le k) hclC)] at hpeel'
  exact ⟨iv, ctorNm, cv, cci, ls, params.map (fun p => p.liftN n k),
    idxs.map (fun p => p.liftN n k), uTy, rFields.liftN n k,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, by simp [h10], by simp [h11],
    hdeq', hpeel', trProjFields_liftN hcl hfields hl⟩

private theorem vLCtxToVCtx_append (xs ys : List (Option LkName × VLocalDecl)) :
    vLCtxToVCtx (xs ++ ys) = vLCtxToVCtx xs ++ vLCtxToVCtx ys := by
  induction xs with
  | nil => rfl
  | cons entry xs ih =>
    rcases entry with ⟨_, d⟩
    cases d <;> simp [vLCtxToVCtx, ih]

/-- Auxiliary prefix lifting for `TrExprS` weakening across pushing a `.vlam B` below `pref`. -/
private def liftPref (k0 : Nat) : List (Option LkName × VLocalDecl) →
    List (Option LkName × VLocalDecl)
  | [] => []
  | (fv?, .vlam ty) :: ps =>
    (fv?, .vlam (ty.liftN 1 (k0 + (vLCtxToVCtx ps).length))) :: liftPref k0 ps
  | (fv?, .vlet ty val) :: ps =>
    (fv?, .vlet (ty.liftN 1 (k0 + (vLCtxToVCtx ps).length))
                (val.liftN 1 (k0 + (vLCtxToVCtx ps).length))) :: liftPref k0 ps

private theorem ctxLift_liftPref (ps : List (Option LkName × VLocalDecl))
    (Γ₂ : List VExpr) (B : VExpr) :
    CtxLift (vLCtxToVCtx ps).length 1 (vLCtxToVCtx ps ++ Γ₂)
      (vLCtxToVCtx (liftPref 0 ps) ++ B :: Γ₂) := by
  induction ps with
  | nil => exact CtxLift.zero (Δ := [B]) rfl
  | cons entry ps ih =>
    rcases entry with ⟨_, d⟩
    cases d with
    | vlet _ _ => simpa [liftPref, vLCtxToVCtx] using ih
    | vlam ty =>
      simpa [liftPref, vLCtxToVCtx, Nat.zero_add] using CtxLift.succ (A := ty) ih

private theorem vLCtxLookupBVar_liftPref {ps rest : List (Option LkName × VLocalDecl)}
    {fv? : Option LkName} {B : VExpr} :
    ∀ {i : Nat} {e' : VExpr}, i < ps.length → vLCtxLookupBVar (ps ++ rest) i = some e' →
      vLCtxLookupBVar (liftPref 0 ps ++ (fv?, .vlam B) :: rest) i =
        some (e'.liftN 1 (vLCtxToVCtx ps).length) := by
  induction ps with
  | nil => intro _ _ hi; cases hi
  | cons entry ps ih =>
    rcases entry with ⟨_, d⟩; intro i e' hi hlu
    cases d <;> cases i <;> simp only [List.cons_append, liftPref, vLCtxLookupBVar] at hlu ⊢
    · cases hlu; simp [vLCtxToVCtx, VExpr.liftN]
    · rename_i j; cases hm : vLCtxLookupBVar (ps ++ rest) j <;> rw [hm] at hlu <;> try cases hlu
      rw [ih (Nat.lt_of_succ_lt_succ hi) hm]; simp only [Option.map_some, Option.some.injEq,
        vLCtxToVCtx, List.length_cons]
      simpa [Nat.add_comm] using
        (VExpr.liftN_liftN_comm _ 1 1 0 (vLCtxToVCtx ps).length (Nat.zero_le _)).symm
    · cases hlu; simp [vLCtxToVCtx]
    · exact ih (Nat.lt_of_succ_lt_succ hi) hlu

private theorem vLCtxLookupFVar_liftPref {ps rest : List (Option LkName × VLocalDecl)}
    {fv? : Option LkName} {B : VExpr}
    (hFresh : ∀ fv, fv? = some fv → ∀ entry ∈ rest, entry.1 ≠ some fv)
    (hPsNone : ∀ entry ∈ ps, entry.1 = none) :
    ∀ {id : LkName} {e' : VExpr}, vLCtxLookupFVar (ps ++ rest) id = some e' →
      vLCtxLookupFVar (liftPref 0 ps ++ (fv?, .vlam B) :: rest) id =
        some (e'.liftN 1 (vLCtxToVCtx ps).length) := by
  induction ps with
  | nil =>
    intro id e' hlu; simp only [liftPref, List.nil_append, vLCtxToVCtx, List.length_nil] at hlu ⊢
    cases fv? with
    | none => simp [vLCtxLookupFVar, hlu]
    | some fv =>
      obtain ⟨d, hmem⟩ := vLCtxLookupFVar_mem_entries hlu
      have hne : fv ≠ id := fun heq => hFresh fv rfl (some id, d) hmem (by rw [heq])
      simp [vLCtxLookupFVar, beq_false_of_ne hne, hlu]
  | cons entry ps ih =>
    rcases entry with ⟨efv?, d⟩; have := hPsNone (efv?, d) List.mem_cons_self; subst this
    have hR : ∀ x ∈ ps, x.1 = none := fun x hx => hPsNone x (List.mem_cons_of_mem _ hx)
    intro id e' hlu; cases d <;> simp only [List.cons_append, liftPref, vLCtxLookupFVar] at hlu ⊢
    · cases hm : vLCtxLookupFVar (ps ++ rest) id <;> rw [hm] at hlu <;> try cases hlu
      rw [ih hR hm]; simp only [Option.map_some, Option.some.injEq, vLCtxToVCtx, List.length_cons]
      simpa [Nat.add_comm] using
        (VExpr.liftN_liftN_comm _ 1 1 0 (vLCtxToVCtx ps).length (Nat.zero_le _)).symm
    · exact ih hR hlu

private theorem trExprS_weaken_lam_aux {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {fv? : Option LkName} {B : VExpr} {rest : List (Option LkName × VLocalDecl)}
    (hcl : env.Closed) :
    ∀ {ps : List (Option LkName × VLocalDecl)} {e : LkExpr} {e' : VExpr},
      (e.structHasFVar = false ∨ ∀ fv, fv? = some fv → ∀ entry ∈ rest, entry.1 ≠ some fv) →
      (∀ entry ∈ ps, entry.1 = none) → e.structLooseBVarRange ≤ ps.length →
      TrExprS env lkenv lps ⟨ps ++ rest⟩ e e' →
      TrExprS env lkenv lps ⟨liftPref 0 ps ++ (fv?, .vlam B) :: rest⟩ e
        (e'.liftN 1 (vLCtxToVCtx ps).length) := by
  intro ps e e' hFvOk hPsNone hbvr htr; generalize hΔ : (⟨ps ++ rest⟩ : VLCtx) = Δ at htr
  induction htr generalizing ps with
  | bvar hlu => subst hΔ; exact .bvar (vLCtxLookupBVar_liftPref hbvr hlu)
  | fvar hlu =>
    subst hΔ; rcases hFvOk with hnf | hFr
    · cases hnf
    · exact .fvar (vLCtxLookupFVar_liftPref hFr hPsNone hlu)
  | sort hu => exact .sort hu
  | const hus => exact .const hus
  | app _ _ ihf iha =>
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hbvr
    have h1 : _ ∧ _ := hFvOk.elim
      (fun h => by simp [LkExpr.structHasFVar] at h; exact ⟨Or.inl h.1, Or.inl h.2⟩)
      (fun h => ⟨Or.inr h, Or.inr h⟩)
    exact .app (ihf h1.1 hPsNone hbvr.1 hΔ) (iha h1.2 hPsNone hbvr.2 hΔ)
  | @lam _ _ _ _ _ ty' _ _ _ iht ihb | @forallE _ _ _ _ _ ty' _ _ _ iht ihb =>
    subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hbvr
    have h1 : _ ∧ _ := hFvOk.elim
      (fun h => by simp [LkExpr.structHasFVar] at h; exact ⟨Or.inl h.1, Or.inl h.2⟩)
      (fun h => ⟨Or.inr h, Or.inr h⟩)
    have hty := iht h1.1 hPsNone hbvr.1 rfl
    have hbody := ihb h1.2 (fun x hx => (List.mem_cons.mp hx).elim (fun h => by rw [h]) (hPsNone x))
      (by simp; omega) rfl
    simp only [liftPref, vLCtxToVCtx, List.cons_append, List.length_cons, Nat.zero_add] at hbody
    first | exact .lam hty hbody | exact .forallE hty hbody
  | @letE _ _ _ _ _ _ ty' val' _ _ _ _ htyT hvalT _ iht ihv ihb =>
    subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hbvr
    have h1 : _ ∧ _ ∧ _ := hFvOk.elim
      (fun h => by simp [LkExpr.structHasFVar] at h; exact ⟨Or.inl h.1.1, Or.inl h.1.2, Or.inl h.2⟩)
      (fun h => ⟨Or.inr h, Or.inr h, Or.inr h⟩)
    have hL : CtxLift (vLCtxToVCtx ps).length 1 (vLCtxToVCtx (ps ++ rest))
        (vLCtxToVCtx (liftPref 0 ps ++ (fv?, .vlam B) :: rest)) := by
      rw [vLCtxToVCtx_append, vLCtxToVCtx_append]; exact ctxLift_liftPref ps _ B
    have hbody := ihb h1.2.2
      (fun x hx => (List.mem_cons.mp hx).elim (fun h => by rw [h]) (hPsNone x)) (by simp; omega) rfl
    simp only [liftPref, vLCtxToVCtx, List.cons_append, Nat.zero_add] at hbody
    exact .letE (iht h1.1 hPsNone hbvr.1.1 rfl) (ihv h1.2.1 hPsNone hbvr.1.2 rfl)
      (htyT.liftN hcl hL) (hvalT.liftN hcl hL) hbody
  | lit =>
    rename_i l
    have hclL : (trLit l).ClosedN 0 := by
      cases l with
      | natVal _ => exact (trNatLit_wf 0 0 _).2
      | strVal _ => exact (trStrLit_wf 0 0 _).2
    rw [VExpr.liftN_closed (VExpr.closedN_mono (Nat.zero_le _) hclL)]; exact .lit
  | mdata _ ihe => exact .mdata (ihe hFvOk hPsNone hbvr hΔ)
  | proj _ heT hpr ihe =>
    subst hΔ
    have hL : CtxLift (vLCtxToVCtx ps).length 1 (vLCtxToVCtx (ps ++ rest))
        (vLCtxToVCtx (liftPref 0 ps ++ (fv?, .vlam B) :: rest)) := by
      rw [vLCtxToVCtx_append, vLCtxToVCtx_append]; exact ctxLift_liftPref ps _ B
    exact .proj (ihe hFvOk hPsNone hbvr rfl) (heT.liftN hcl hL) (trProj_liftN hcl hpr hL)

theorem trExprS_weaken_lam {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {fv : LkName} {B : VExpr} {rest : List (Option LkName × VLocalDecl)} {e : LkExpr} {e' : VExpr}
    (hcl : env.Closed) (hFresh : ∀ entry ∈ rest, entry.1 ≠ some fv)
    (hbvr : e.structLooseBVarRange = 0) (htr : TrExprS env lkenv lps ⟨rest⟩ e e') :
    TrExprS env lkenv lps ⟨(some fv, .vlam B) :: rest⟩ e (e'.liftN 1 0) :=
  trExprS_weaken_lam_aux (ps := []) hcl
    (Or.inr fun _ h => by injection h with h'; subst h'; exact hFresh)
    (fun _ h => by cases h) (by omega) htr

private theorem vLCtxLookupBVar_insert_let {ps rest : List (Option LkName × VLocalDecl)}
    {fv? : Option LkName} {ty val : VExpr} :
    ∀ {i : Nat} {e' : VExpr}, i < ps.length → vLCtxLookupBVar (ps ++ rest) i = some e' →
      vLCtxLookupBVar (ps ++ (fv?, .vlet ty val) :: rest) i = some e' := by
  induction ps with
  | nil => intro _ _ hi; cases hi
  | cons entry ps ih =>
    rcases entry with ⟨_, d⟩; intro i e' hi hlu
    cases d <;> cases i <;> simp only [List.cons_append, vLCtxLookupBVar] at hlu ⊢
    · exact hlu
    · rename_i j
      cases hm : vLCtxLookupBVar (ps ++ rest) j with
      | none => rw [hm] at hlu; cases hlu
      | some _ => rw [hm] at hlu; rw [ih (Nat.lt_of_succ_lt_succ hi) hm]; exact hlu
    · exact hlu
    · exact ih (Nat.lt_of_succ_lt_succ hi) hlu

private theorem vLCtxLookupFVar_insert_let {ps rest : List (Option LkName × VLocalDecl)}
    {fv? : Option LkName} {ty val : VExpr}
    (hFresh : ∀ fv, fv? = some fv → ∀ entry ∈ rest, entry.1 ≠ some fv)
    (hPsNone : ∀ entry ∈ ps, entry.1 = none) :
    ∀ {id : LkName} {e' : VExpr}, vLCtxLookupFVar (ps ++ rest) id = some e' →
      vLCtxLookupFVar (ps ++ (fv?, .vlet ty val) :: rest) id = some e' := by
  induction ps with
  | nil =>
    intro id e' hlu; simp only [List.nil_append] at hlu ⊢
    cases fv? with
    | none => exact hlu
    | some fv =>
      obtain ⟨d, hmem⟩ := vLCtxLookupFVar_mem_entries hlu
      have hne : fv ≠ id := fun heq => hFresh fv rfl (some id, d) hmem (by rw [heq])
      simp [vLCtxLookupFVar, beq_false_of_ne hne, hlu]
  | cons entry ps ih =>
    rcases entry with ⟨efv?, d⟩; have := hPsNone (efv?, d) List.mem_cons_self; subst this
    have hR : ∀ x ∈ ps, x.1 = none := fun x hx => hPsNone x (List.mem_cons_of_mem _ hx)
    intro id e' hlu; cases d <;> simp only [List.cons_append, vLCtxLookupFVar] at hlu ⊢
    · cases hm : vLCtxLookupFVar (ps ++ rest) id with
      | none => rw [hm] at hlu; cases hlu
      | some _ => rw [hm] at hlu; rw [ih hR hm]; exact hlu
    · exact ih hR hlu

private theorem trExprS_weaken_let_aux {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {fv? : Option LkName} {ty val : VExpr} {rest : List (Option LkName × VLocalDecl)} :
    ∀ {ps : List (Option LkName × VLocalDecl)} {e : LkExpr} {e' : VExpr},
      (e.structHasFVar = false ∨ ∀ fv, fv? = some fv → ∀ entry ∈ rest, entry.1 ≠ some fv) →
      (∀ entry ∈ ps, entry.1 = none) → e.structLooseBVarRange ≤ ps.length →
      TrExprS env lkenv lps ⟨ps ++ rest⟩ e e' →
      TrExprS env lkenv lps ⟨ps ++ (fv?, .vlet ty val) :: rest⟩ e e' := by
  intro ps e e' hFvOk hPsNone hbvr htr
  have hVCtxEq : ∀ xs, vLCtxToVCtx (xs ++ (fv?, .vlet ty val) :: rest) = vLCtxToVCtx (xs ++ rest) :=
    fun xs => by rw [vLCtxToVCtx_append, vLCtxToVCtx_append]; rfl
  generalize hΔ : (⟨ps ++ rest⟩ : VLCtx) = Δ at htr
  induction htr generalizing ps with
  | bvar hlu => subst hΔ; exact .bvar (vLCtxLookupBVar_insert_let hbvr hlu)
  | fvar hlu =>
    subst hΔ; rcases hFvOk with hnf | hFr
    · cases hnf
    · exact .fvar (vLCtxLookupFVar_insert_let hFr hPsNone hlu)
  | sort hu => exact .sort hu
  | const hus => exact .const hus
  | app _ _ ihf iha =>
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hbvr
    have h1 : _ ∧ _ := hFvOk.elim
      (fun h => by simp [LkExpr.structHasFVar] at h; exact ⟨Or.inl h.1, Or.inl h.2⟩)
      (fun h => ⟨Or.inr h, Or.inr h⟩)
    exact .app (ihf h1.1 hPsNone hbvr.1 hΔ) (iha h1.2 hPsNone hbvr.2 hΔ)
  | @lam _ _ _ _ _ ty' _ _ _ iht ihb | @forallE _ _ _ _ _ ty' _ _ _ iht ihb =>
    subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hbvr
    have h1 : _ ∧ _ := hFvOk.elim
      (fun h => by simp [LkExpr.structHasFVar] at h; exact ⟨Or.inl h.1, Or.inl h.2⟩)
      (fun h => ⟨Or.inr h, Or.inr h⟩)
    have hty := iht h1.1 hPsNone hbvr.1 rfl
    have hbody := ihb h1.2 (fun x hx => (List.mem_cons.mp hx).elim (fun h => by rw [h]) (hPsNone x))
      (by simp; omega) rfl
    first | exact .lam hty hbody | exact .forallE hty hbody
  | @letE _ _ _ _ _ _ ty' val' _ _ _ _ htyT hvalT _ iht ihv ihb =>
    subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hbvr
    have h1 : _ ∧ _ ∧ _ := hFvOk.elim
      (fun h => by simp [LkExpr.structHasFVar] at h; exact ⟨Or.inl h.1.1, Or.inl h.1.2, Or.inl h.2⟩)
      (fun h => ⟨Or.inr h, Or.inr h, Or.inr h⟩)
    exact .letE (iht h1.1 hPsNone hbvr.1.1 rfl) (ihv h1.2.1 hPsNone hbvr.1.2 rfl)
      (by simpa [VLCtx.toVCtx, hVCtxEq ps] using htyT)
      (by simpa [VLCtx.toVCtx, hVCtxEq ps] using hvalT)
      (ihb h1.2.2 (fun x hx => (List.mem_cons.mp hx).elim (fun h => by rw [h]) (hPsNone x))
        (by simp; omega) rfl)
  | lit => exact .lit
  | mdata _ ihe => exact .mdata (ihe hFvOk hPsNone hbvr hΔ)
  | proj _ heT hpr ihe =>
    subst hΔ; exact .proj (ihe hFvOk hPsNone hbvr rfl)
      (by simpa [VLCtx.toVCtx, hVCtxEq ps] using heT)
      (by simpa [VLCtx.toVCtx, hVCtxEq ps] using hpr)

theorem trExprS_weaken_let {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {fv : LkName} {ty val : VExpr} {rest : List (Option LkName × VLocalDecl)}
    {e : LkExpr} {e' : VExpr}
    (hFresh : ∀ entry ∈ rest, entry.1 ≠ some fv) (hbvr : e.structLooseBVarRange = 0)
    (htr : TrExprS env lkenv lps ⟨rest⟩ e e') :
    TrExprS env lkenv lps ⟨(some fv, .vlet ty val) :: rest⟩ e e' :=
  trExprS_weaken_let_aux (ps := [])
    (Or.inr fun _ h => by injection h with h'; subst h'; exact hFresh)
    (fun _ h => by cases h) (by omega) htr

/-- **Exact `LiveVLCtxChainWf` → `lkLctxChainAt` & Semantic Lookup Theorem!**
Links the concrete C0 `LkLocalCtx` cons chain (with pinned `fid.hash` scalar cache from
`UnivHeapDen.lean`) directly to `lkLctxChainLookup`, discharging BOTH `lctxFindDeclFvar_ok`
(type lookup → `TcInferPost`) AND `lctxWhnfFvar_ok` (let-value lookup → `TrExprS`)! -/
theorem liveVLCtxChainWf_to_chainAt {rt : BitVec 64} {env : SpecVEnv} {lkenv : LkEnv}
    {lps : List LkName} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hcl : env.Closed) :
    ∀ {head : BitVec 64} {es : List (Option LkName × VLocalDecl)},
      VLCtx.WF env lps.length es → VLCtx.FVarsNodup es → LiveVLCtxChainWf env lkenv lps H head es →
      ∃ nodes : List LkLctxNode, lkLctxChainAt (LiveNatIn H) m nodes head ∧
        (∀ nd ∈ nodes, nd.hashVal = nd.fvarName.hash ∧ nd.declPtr ≠ 0#64) ∧
        (∀ id d, lkLctxChainLookup id.hash id nodes = d → d ≠ 0#64 →
          ∃ (hdr : LeanObjHdr) (typ : BitVec 64) (tyE : LkExpr) (e' ty' : VExpr) (u : VLevel),
            isTaggedScalar d = false ∧ (∃ R, (LeanObjHdr.bytesRep.atPtr d hdr ⋆ R) m) ∧
            (∃ R, (cell64 (d + 32#64) typ ⋆ R) m) ∧ LiveExprIn H typ tyE ∧
            tyE.structLooseBVarRange = 0 ∧ vLCtxLookupFVar es id = some e' ∧
            TrExprS env lkenv lps ⟨es⟩ tyE ty' ∧
            env.HasType lps.length (vLCtxToVCtx es) e' ty' ∧
            env.HasType lps.length (vLCtxToVCtx es) ty' (.sort u) ∧
            (hdr.tag = 1#8 → ∃ (valp : BitVec 64) (valE : LkExpr),
              (∃ R, (cell64 (d + 40#64) valp ⋆ R) m) ∧ LiveExprIn H valp valE ∧
              valE.structLooseBVarRange = 0 ∧ TrExprS env lkenv lps ⟨es⟩ valE e')) := by
  intro head es hwf hnd hch
  induction es generalizing head with
  | nil =>
    exact ⟨[], Or.inr (by rw [hch]; decide), (fun _ h => by cases h),
      (fun _ _ hlu hne => by simp [lkLctxChainLookup] at hlu; exact absurd hlu.symm hne)⟩
  | cons entry rest ih =>
    rcases entry with ⟨fv?, decl⟩
    cases decl with
    | vlam ty' =>
      rcases hch with ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi,
        hc, hdc, _, hfid, _, htyE, rfl, htyBvr, htyTr, hrest⟩
      cases hwf with | vlam hwfR htySort =>
      rcases hnd with ⟨hFresh, hndR⟩
      obtain ⟨nodesR, hchR, hmetaR, hsemR⟩ := ih hwfR hndR hrest
      obtain ⟨chdr, F1, _, _, _, hmNode⟩ := liveCtor_sep hinv hc
      rw [array64_cons, array64_cons, array64_nil,
        show head + 8#64 + 8 = head + 16#64 by rw [BitVec.add_assoc]; rfl,
        show [dp, np].length = 2 from rfl, bytes_u64_at24] at hmNode
      obtain ⟨dhdr, F2, hdtag, _, _, hmDecl⟩ := liveCtor_sep hinv hdc
      rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil,
        show dp + 8#64 + 8 = dp + 16#64 by rw [BitVec.add_assoc]; rfl,
        show dp + 16#64 + 8 = dp + 24#64 by rw [BitVec.add_assoc]; rfl,
        show dp + 24#64 + 8 = dp + 32#64 by rw [BitVec.add_assoc]; rfl] at hmDecl
      let nd : LkLctxNode := ⟨dp, fid.hash, fidp, fid⟩
      refine ⟨nd :: nodesR,
        ⟨hc.1, hc.2.1, ⟨_, by fperm hmNode⟩, ⟨_, by fperm hmNode⟩, ⟨_, by fperm hmDecl⟩,
          liveNameIn_to_lkNameMemAt hinv hfid, np, _, by fperm hmNode, hchR⟩,
        fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ⟨rfl, hdc.1⟩) (hmetaR x),
        fun id d hlu hne => ?_⟩
      unfold lkLctxChainLookup at hlu; dsimp only [nd] at hlu
      by_cases hfidEq : fid = id
      · subst hfidEq; rw [ite_eq_left rfl, ite_eq_left (beq_self_eq_true fid)] at hlu; subst hlu
        have hdtag0 : dhdr.tag = 0#8 := BitVec.eq_of_toNat_eq hdtag
        exact ⟨dhdr, typ, tyE, .bvar 0, ty'.liftN 1 0, _, hdc.2.1, ⟨_, by fperm hmDecl⟩,
          ⟨_, by fperm hmDecl⟩, htyE, htyBvr, by simp [vLCtxLookupFVar],
          trExprS_weaken_lam hcl hFresh htyBvr htyTr, .bvar .zero, .weaken hcl htySort,
          fun ht1 => by rw [hdtag0] at ht1; cases ht1⟩
      · have hluR : lkLctxChainLookup id.hash id nodesR = d := by
          by_cases hh : fid.hash = id.hash
          · rw [ite_eq_left hh, ite_eq_right (by simp [beq_false_of_ne hfidEq])] at hlu; exact hlu
          · rw [ite_eq_right hh] at hlu; exact hlu
        obtain ⟨hdr', typ', tyE', eR, tyR, uR, hsc', hmH', hmT', htyE', htyBvr', hfvR, htrR,
          hTR, hSR, hletR⟩ := hsemR id d hluR hne
        exact ⟨hdr', typ', tyE', eR.liftN 1 0, tyR.liftN 1 0, uR, hsc', hmH', hmT', htyE', htyBvr',
          by simp [vLCtxLookupFVar, beq_false_of_ne hfidEq, hfvR],
          trExprS_weaken_lam hcl hFresh htyBvr' htrR, .weaken hcl hTR, .weaken hcl hSR,
          fun ht1 => let ⟨vp, vE, hmV, hvE, hvB, hvT⟩ := hletR ht1
            ⟨vp, vE, hmV, hvE, hvB, trExprS_weaken_lam hcl hFresh hvB hvT⟩⟩
    | vlet ty' val' =>
      rcases hch with ⟨dp, np, idxp, fidp, unp, typ, valp, idx, fid, un, tyE, valE,
        hc, hdc, _, hfid, _, htyE, hvalE, rfl, htyBvr, hvalBvr, htyTr, hvalTr, hrest⟩
      cases hwf with | vlet hwfR htySort hvalT =>
      rcases hnd with ⟨hFresh, hndR⟩
      obtain ⟨nodesR, hchR, hmetaR, hsemR⟩ := ih hwfR hndR hrest
      obtain ⟨chdr, F1, _, _, _, hmNode⟩ := liveCtor_sep hinv hc
      rw [array64_cons, array64_cons, array64_nil,
        show head + 8#64 + 8 = head + 16#64 by rw [BitVec.add_assoc]; rfl,
        show [dp, np].length = 2 from rfl, bytes_u64_at24] at hmNode
      obtain ⟨dhdr, F2, hdtag, _, _, hmDecl⟩ := liveCtor_sep hinv hdc
      rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_cons, array64_nil,
        show dp + 8#64 + 8 = dp + 16#64 by rw [BitVec.add_assoc]; rfl,
        show dp + 16#64 + 8 = dp + 24#64 by rw [BitVec.add_assoc]; rfl,
        show dp + 24#64 + 8 = dp + 32#64 by rw [BitVec.add_assoc]; rfl,
        show dp + 32#64 + 8 = dp + 40#64 by rw [BitVec.add_assoc]; rfl] at hmDecl
      let nd : LkLctxNode := ⟨dp, fid.hash, fidp, fid⟩
      refine ⟨nd :: nodesR,
        ⟨hc.1, hc.2.1, ⟨_, by fperm hmNode⟩, ⟨_, by fperm hmNode⟩, ⟨_, by fperm hmDecl⟩,
          liveNameIn_to_lkNameMemAt hinv hfid, np, _, by fperm hmNode, hchR⟩,
        fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ⟨rfl, hdc.1⟩) (hmetaR x),
        fun id d hlu hne => ?_⟩
      unfold lkLctxChainLookup at hlu; dsimp only [nd] at hlu
      by_cases hfidEq : fid = id
      · subst hfidEq; rw [ite_eq_left rfl, ite_eq_left (beq_self_eq_true fid)] at hlu; subst hlu
        have hmVal : ∃ R, (cell64 (dp + 40#64) valp ⋆ R) m :=
          ⟨LeanObjHdr.bytesRep.atPtr dp dhdr ⋆ cell64 (dp + 8#64) idxp ⋆
            cell64 (dp + 16#64) fidp ⋆ cell64 (dp + 24#64) unp ⋆ cell64 (dp + 32#64) typ ⋆
            bytes (dp + BitVec.ofNat 64 (8 + [idxp, fidp, unp, typ, valp].length * 8)) [] ⋆ F2,
            by fperm hmDecl⟩
        exact ⟨dhdr, typ, tyE, val', ty', _, hdc.2.1, ⟨_, by fperm hmDecl⟩, ⟨_, by fperm hmDecl⟩,
          htyE, htyBvr, by simp [vLCtxLookupFVar], trExprS_weaken_let hFresh htyBvr htyTr, hvalT,
          htySort, fun _ => ⟨valp, valE, hmVal, hvalE, hvalBvr,
            trExprS_weaken_let hFresh hvalBvr hvalTr⟩⟩
      · have hluR : lkLctxChainLookup id.hash id nodesR = d := by
          by_cases hh : fid.hash = id.hash
          · rw [ite_eq_left hh, ite_eq_right (by simp [beq_false_of_ne hfidEq])] at hlu; exact hlu
          · rw [ite_eq_right hh] at hlu; exact hlu
        obtain ⟨hdr', typ', tyE', eR, tyR, uR, hsc', hmH', hmT', htyE', htyBvr', hfvR, htrR,
          hTR, hSR, hletR⟩ := hsemR id d hluR hne
        exact ⟨hdr', typ', tyE', eR, tyR, uR, hsc', hmH', hmT', htyE', htyBvr',
          by simp [vLCtxLookupFVar, beq_false_of_ne hfidEq, hfvR],
          trExprS_weaken_let hFresh htyBvr' htrR, hTR, hSR,
          fun ht1 => let ⟨vp, vE, hmV, hvE, hvB, hvT⟩ := hletR ht1
            ⟨vp, vE, hmV, hvE, hvB, trExprS_weaken_let hFresh hvB hvT⟩⟩

private theorem vLCtx_noFVars_closedN {es : List (Option LkName × VLocalDecl)}
    (hLetCl : ∀ pref fv? ty val rest, es = pref ++ (fv?, .vlet ty val) :: rest →
      val.ClosedN (vLCtxToVCtx rest).length) :
    ∀ {i : Nat} {e' : VExpr}, vLCtxLookupBVar es i = some e' →
      e'.ClosedN (vLCtxToVCtx es).length := by
  induction es with
  | nil => intro _ _ h; cases h
  | cons entry rest ih =>
    rcases entry with ⟨fv?, d⟩; intro i e' hlu
    have hRest : ∀ pref fv?' ty' val' r', rest = pref ++ (fv?', .vlet ty' val') :: r' →
        val'.ClosedN (vLCtxToVCtx r').length :=
      fun pref fv?' ty' val' r' heq => hLetCl ((fv?, d) :: pref) fv?' ty' val' r' (by simp [heq])
    cases d <;> cases i
    · cases hlu; exact Nat.zero_lt_succ _
    · rename_i j; simp only [vLCtxLookupBVar] at hlu
      cases hm : vLCtxLookupBVar rest j <;> rw [hm] at hlu <;> try cases hlu
      exact VExpr.closedN_liftN (ih hRest hm)
    · cases hlu; exact hLetCl [] fv? _ _ rest rfl
    · exact ih hRest hlu

private theorem trExprS_closedN_aux {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    (hcl : env.Closed) :
    ∀ {Δ : VLCtx} {e : LkExpr} {e' : VExpr}, Δ.NoFVars →
      (∀ pref fv? ty val rest, Δ.entries = pref ++ (fv?, .vlet ty val) :: rest →
        val.ClosedN (vLCtxToVCtx rest).length) →
      TrExprS env lkenv lps Δ e e' → e'.ClosedN Δ.toVCtx.length := by
  intro Δ e e' hnf hLet htr
  induction htr with
  | bvar hlu => exact vLCtx_noFVars_closedN hLet hlu
  | fvar hlu => rw [VLCtx.lookupFVar, vLCtxLookupFVar_none_of_noFVars hnf] at hlu; cases hlu
  | sort _ | const _ => trivial
  | app _ _ ihf iha => exact ⟨ihf hnf hLet, iha hnf hLet⟩
  | @lam Δ0 _ _ _ _ ty' _ _ _ iht ihb | @forallE Δ0 _ _ _ _ ty' _ _ _ iht ihb =>
    refine ⟨iht hnf hLet, ihb (fun x hx => (List.mem_cons.mp hx).elim (fun h => by rw [h]) (hnf x))
      fun pref fv? ty val rest heq => ?_⟩
    cases pref with
    | nil => cases heq
    | cons _ ps => injection heq with _ htl; exact hLet ps fv? ty val rest htl
  | @letE Δ0 _ _ _ _ _ ty' val' _ _ _ _ _ hvalT _ _ _ ihb =>
    refine ihb (fun x hx => (List.mem_cons.mp hx).elim (fun h => by rw [h]) (hnf x))
      fun pref fv? ty val rest heq => ?_
    cases pref with
    | nil =>
      injection heq with hh ht; injection hh with _ hd; injection hd with _ hv; subst hv; subst ht
      exact (specVEnv_isDefEq_closedN hcl hvalT).1
    | cons _ ps => injection heq with _ htl; exact hLet ps fv? ty val rest htl
  | lit =>
    rename_i l; cases l with
    | natVal n => exact VExpr.closedN_mono (Nat.zero_le _) (trNatLit_wf 0 0 n).2
    | strVal bs => exact VExpr.closedN_mono (Nat.zero_le _) (trStrLit_wf 0 0 bs).2
  | mdata _ ihe => exact ihe hnf hLet
  | proj _ _ hpr _ => exact (specVEnv_isDefEq_closedN hcl (trProj_sound hpr).1).1

/-- Any `LkExpr` translated in `.empty` translates to a de Bruijn-closed `VExpr` (`ClosedN 0`). -/
theorem trExprS_empty_closedN {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {e : LkExpr} {e' : VExpr} (hcl : env.Closed) (htr : TrExprS env lkenv lps .empty e e') :
    e'.ClosedN 0 :=
  trExprS_closedN_aux hcl (fun _ h => by cases h) (fun pref _ _ _ _ h => by cases pref <;> cases h)
    htr

/-- Any `LkExpr` translated in `.empty` weakens identically to ANY local context `Δ : VLCtx`! -/
theorem trExprS_weaken_empty {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {e : LkExpr} {e' : VExpr} (hcl : env.Closed) (htr : TrExprS env lkenv lps .empty e e')
    (Δ : VLCtx) : TrExprS env lkenv lps Δ e e' := by
  have ⟨hbvr, _, _, hnf, _⟩ := htr.bvar_and_flags
  have hb0 : e.structLooseBVarRange = 0 := Nat.eq_zero_of_le_zero hbvr
  have hfv0 : e.structHasFVar = false := hnf (fun _ h => by cases h)
  have hcl0 : e'.ClosedN 0 := trExprS_empty_closedN hcl htr
  rcases Δ with ⟨es⟩
  induction es with
  | nil => exact htr
  | cons entry rest ih =>
    rcases entry with ⟨fv?, d⟩; cases d with
    | vlam B =>
      have hw := trExprS_weaken_lam_aux (fv? := fv?) (B := B) (ps := []) hcl (Or.inl hfv0)
        (fun _ h => by cases h) (by omega) ih
      simpa [liftPref, vLCtxToVCtx, VExpr.liftN_closed hcl0] using hw
    | vlet ty val =>
      exact trExprS_weaken_let_aux (fv? := fv?) (ty := ty) (val := val) (ps := [])
        (Or.inl hfv0) (fun _ h => by cases h) (by omega) ih

/-! ## 4. Tracked-Heap `SfHeapCore`, Live Specs, & CIC Unfold Metatheory (`SfTcCicEnvMeta`) -/

/-- Well-formedness of a tracked mutable heap `H` backed by `MultiHeapInv rt regs live`
(allowing non-`H` cache/scratch buffers to coexist in `live`). -/
@[expose] def SfHeapWf (live : AllocMap) (H : LkHeapMap) (addrs : List (BitVec 64)) : Prop :=
  addrs.Nodup ∧ (∀ p, (∃ o, H p = some o) ↔ p ∈ addrs) ∧ LkHeapMpzBounded H ∧
  ∀ p o, H p = some o →
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧ o.hdr.rc ≠ 0#32 ∧
    live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧ LkObjCsSzWf o ∧
    (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
      mpD ≠ 0#64 ∧ mpD ≠ p ∧ live mpD = some lcap)

/-- Exact-footprint spatial heap core (`MultiHeapInv ⋆ lkRtMetaMem ⋆ lkHeapObjsMem`). -/
@[expose] def SfHeapCore (rt : BitVec 64) (regs : List RegionEntry) (live : AllocMap)
    (rm : LkRtMeta) (H : LkHeapMap) (addrs : List (BitVec 64)) (m : Mem 64) : Prop :=
  SfHeapWf live H addrs ∧
  (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) m

theorem sfHeapCore_to_liveHeapInvCore {rt : BitVec 64} {regs : List RegionEntry} {live : AllocMap}
    {rm : LkRtMeta} {H : LkHeapMap} {addrs : List (BitVec 64)} {m : Mem 64}
    (h : SfHeapCore rt regs live rm H addrs m) : LkLiveHeapInvCore rt H m :=
  ⟨regs, live, rm, addrs, h.1.1, h.1.2.1, h.1.2.2.2, h.2⟩

theorem sfHeapCore_to_liveHeapInv {rt : BitVec 64} {regs : List RegionEntry} {live : AllocMap}
    {rm : LkRtMeta} {H : LkHeapMap} {addrs : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (SfHeapCore rt regs live rm H addrs ⋆ F) m) : LkLiveHeapInv rt H m :=
  lkLiveHeapInv_of_core (sep_mono (fun _ hc => sfHeapCore_to_liveHeapInvCore hc) h)

theorem sfHeapWf_lkHeapWf {live : AllocMap} {H : LkHeapMap} {addrs : List (BitVec 64)}
    (h : SfHeapWf live H addrs) : LkHeapWf H :=
  fun p o ho => ⟨(h.2.2.2 p o ho).1, (h.2.2.2 p o ho).2.1⟩

/-- Disjointness of a raw `c0_mheap_malloc` buffer address `b` from all `H` objects & MPZ limbs. -/
@[expose] def SfBufNotInH (H : LkHeapMap) (b : BitVec 64) : Prop :=
  b ≠ 0#64 → H b = none ∧ ∀ p o, H p = some o → ∀ lcap, o.pay.mpzBuf? ≠ some (b, lcap)

theorem sfBufNotInH_of_live_none {live : AllocMap} {H : LkHeapMap} {addrs : List (BitVec 64)}
    (hwf : SfHeapWf live H addrs) {b : BitVec 64} (hnone : live b = none) : SfBufNotInH H b := by
  intro _
  refine ⟨?_, fun p o ho lcap hmp => ?_⟩
  · cases hHb : H b with
    | none => rfl
    | some o => have := (hwf.2.2.2 b o hHb).2.2.2.2.1; rw [hnone] at this; cases this
  · have h := (hwf.2.2.2 p o ho).2.2.2.2.2.2.2 b lcap hmp; rw [hnone] at h; cases h.2.2

theorem sfHeapWf_erase_buf {live : AllocMap} {H : LkHeapMap} {addrs : List (BitVec 64)}
    (hwf : SfHeapWf live H addrs) {b : BitVec 64} (hb : SfBufNotInH H b) :
    SfHeapWf (live.erase b) H addrs := by
  refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, fun p o ho => ?_⟩
  have w := hwf.2.2.2 p o ho
  by_cases hb0 : b = 0#64
  · subst hb0
    exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, by simp [AllocMap.erase, w.1, w.2.2.2.2.1],
      w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, fun md lc hmp =>
        let wm := w.2.2.2.2.2.2.2 md lc hmp
        ⟨wm.1, wm.2.1, by simp [AllocMap.erase, wm.1, wm.2.2]⟩⟩
  · obtain ⟨hHb, hMp⟩ := hb hb0
    have hpb : p ≠ b := fun heq => by rw [heq, hHb] at ho; cases ho
    refine ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, by simp [AllocMap.erase, hpb, w.2.2.2.2.1],
      w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, fun md lc hmp => ?_⟩
    have wm := w.2.2.2.2.2.2.2 md lc hmp
    have hmdb : md ≠ b := fun heq => by subst heq; exact hMp p o ho lc hmp
    exact ⟨wm.1, wm.2.1, by simp [AllocMap.erase, hmdb, wm.2.2]⟩

theorem sfHeapWf_insert_buf {live : AllocMap} {H : LkHeapMap} {addrs : List (BitVec 64)}
    (hwf : SfHeapWf live H addrs) {b : BitVec 64} {c : Nat} (hnone : live b = none) :
    SfHeapWf (live.insert b c) H addrs := by
  refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, fun p o ho => ?_⟩
  have w := hwf.2.2.2 p o ho
  have hpb : p ≠ b := fun heq => by subst heq; rw [hnone] at w; cases w.2.2.2.2.1
  refine ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, by simp [AllocMap.insert, hpb, w.2.2.2.2.1],
    w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, fun md lc hmp => ?_⟩
  have wm := w.2.2.2.2.2.2.2 md lc hmp
  have hmdb : md ≠ b := fun heq => by subst heq; rw [hnone] at wm; cases wm.2.2
  exact ⟨wm.1, wm.2.1, by simp [AllocMap.insert, hmdb, wm.2.2]⟩

private theorem lkHeapObjsMem_insert_not_mem (H : LkHeapMap) (p : BitVec 64) (o : LkHeapObj) :
    ∀ {xs : List (BitVec 64)}, p ∉ xs → lkHeapObjsMem (H.insert p o) xs = lkHeapObjsMem H xs
  | [], _ => rfl
  | x :: xs, h => by
    have hxp : x ≠ p := fun heq => h (heq ▸ List.mem_cons_self)
    simp only [lkHeapObjsMem, LkHeapMap.insert, hxp, ↓reduceIte,
      lkHeapObjsMem_insert_not_mem H p o (fun hm => h (List.mem_cons_of_mem _ hm))]

private theorem lkHeapObjsMem_focus_hdr {H : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {p : BitVec 64} {o : LkHeapObj} {m : Mem 64},
      addrs.Nodup → p ∈ addrs → H p = some o → lkHeapObjsMem H addrs m →
      ∃ R : Mem 64 → Prop, (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ R) m ∧
        ∀ (hdr' : LeanObjHdr) (m' : Mem 64), (LeanObjHdr.bytesRep.atPtr p hdr' ⋆ R) m' →
          lkHeapObjsMem (H.insert p { o with hdr := hdr' }) addrs m'
  | [], _, _, _, _, hmem, _, _ => by cases hmem
  | a :: as, p, o, m, hnd, hmem, ho, hm => by
    obtain ⟨hNotIn, hnd'⟩ := List.nodup_cons.mp hnd; dsimp only [lkHeapObjsMem] at hm
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [ho] at hm; dsimp only [LkHeapObj.atPtr] at hm
      refine ⟨o.pay.atPtr p o.cap ⋆ lkHeapObjsMem H as, by fperm hm, fun hdr' m' hm' => ?_⟩
      dsimp only [lkHeapObjsMem]
      simp only [LkHeapMap.insert, ↓reduceIte, lkHeapObjsMem_insert_not_mem H p _ hNotIn]
      dsimp only [LkHeapObj.atPtr]; fperm hm'
    · have hap : a ≠ p := fun h => hNotIn (h ▸ hmem')
      obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
      obtain ⟨R, hR, hCl⟩ := lkHeapObjsMem_focus_hdr hnd' hmem' ho h2
      refine ⟨Eq m1 ⋆ R, by
          have hc : (Eq m1 ⋆ (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ R)) m :=
            sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR⟩; fperm hc,
        fun hdr' m' hm' => ?_⟩
      obtain ⟨m1', m2', hu', hd', hm1', hm2'⟩ :=
        sep_iff.mp (by fperm hm' : (Eq m1 ⋆ (LeanObjHdr.bytesRep.atPtr p hdr' ⋆ R)) m')
      subst hm1'; dsimp only [lkHeapObjsMem]; simp only [LkHeapMap.insert, hap, ↓reduceIte]
      exact sep_iff.mpr ⟨m1, m2', hu', hd', h1, hCl hdr' m2' hm2'⟩

private theorem sfHeapCore_update_hdr {rt o : BitVec 64} {regs : List RegionEntry}
    {live : AllocMap} {rm : LkRtMeta} {H : LkHeapMap} {addrs : List (BitVec 64)}
    {obj : LkHeapObj} {hdr' : LeanObjHdr} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (SfHeapCore rt regs live rm H addrs ⋆ F) m) (hHo : H o = some obj)
    (hrc : hdr'.rc ≠ 0#32) (ht : hdr'.tag = obj.hdr.tag)
    (ho : hdr'.other = obj.hdr.other) (hc : hdr'.csSz = obj.hdr.csSz) :
    ∃ R : Mem 64 → Prop, (LeanObjHdr.bytesRep.atPtr o obj.hdr ⋆ R) m ∧
      ∀ m', (LeanObjHdr.bytesRep.atPtr o hdr' ⋆ R) m' →
        (SfHeapCore rt regs live rm (H.insert o { obj with hdr := hdr' }) addrs ⋆ F) m' := by
  obtain ⟨mC, mF, hu, hd, ⟨hwf, hmC⟩, hF⟩ := sep_iff.mp hm
  obtain ⟨mM, mO, hu1, hd1, hmM, hmO⟩ := sep_iff.mp hmC
  obtain ⟨R, hR, hCl⟩ := lkHeapObjsMem_focus_hdr hwf.1 ((hwf.2.1 o).mp ⟨obj, hHo⟩) hHo hmO
  have hwf' : SfHeapWf live (H.insert o { obj with hdr := hdr' }) addrs := by
    refine ⟨hwf.1, fun p => ?_, fun p o' ma ms md ls lc hp hpay => ?_, fun p o' hp => ?_⟩
    · by_cases hpo : p = o
      · subst hpo; simp [LkHeapMap.insert, (hwf.2.1 p).mp ⟨obj, hHo⟩]
      · simp [LkHeapMap.insert, hpo, hwf.2.1 p]
    · by_cases hpo : p = o
      · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
        exact hwf.2.2.1 p obj ma ms md ls lc hHo hpay
      · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp
        exact hwf.2.2.1 p o' ma ms md ls lc hp hpay
    · by_cases hpo : p = o
      · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
        have w := hwf.2.2.2 p obj hHo
        have hpw : obj.pay.Wf hdr' obj.cap := by
          have hw0 := w.2.2.2.2.2.1
          cases hpy : obj.pay <;> rw [hpy] at hw0 <;>
            simp only [LkObjPayload.Wf, ht, ho] at hw0 ⊢ <;> exact hw0
        exact ⟨w.1, w.2.1, w.2.2.1, hrc, w.2.2.2.2.1, hpw,
          fun objs sc hpay => hc ▸ w.2.2.2.2.2.2.1 objs sc hpay, w.2.2.2.2.2.2.2⟩
      · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp; exact hwf.2.2.2 p o' hp
  refine ⟨R ⋆ (Eq mM ⋆ F), by
      have ha : (Eq mM ⋆ (LeanObjHdr.bytesRep.atPtr o obj.hdr ⋆ R)) mC :=
        sep_iff.mpr ⟨mM, mO, hu1, hd1, rfl, hR⟩
      have hb : ((Eq mM ⋆ (LeanObjHdr.bytesRep.atPtr o obj.hdr ⋆ R)) ⋆ F) m :=
        sep_iff.mpr ⟨mC, mF, hu, hd, ha, hF⟩; fperm hb,
    fun m' hm' => ?_⟩
  obtain ⟨mC', mF', hu', hd', hmC', hF'⟩ :=
    sep_iff.mp (by fperm hm' : ((Eq mM ⋆ (LeanObjHdr.bytesRep.atPtr o hdr' ⋆ R)) ⋆ F) m')
  obtain ⟨mM', mO', hu1', hd1', hmM', hmO'⟩ := sep_iff.mp hmC'; subst hmM'
  exact sep_iff.mpr ⟨mC', mF', hu', hd', ⟨hwf',
    sep_iff.mpr ⟨mM, mO', hu1', hd1', hmM, hCl hdr' mO' hmO'⟩⟩, hF'⟩

theorem sfHeapCore_inc {rt o : BitVec 64} {regs : List RegionEntry} {live : AllocMap}
    {rm : LkRtMeta} {H : LkHeapMap} {addrs : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post []} {X : XPost}
    (hm : (SfHeapCore rt regs live rm H addrs ⋆ F) m)
    (hok : o = 0#64 ∨ isTaggedScalar o = true ∨ ∃ obj, H o = some obj)
    (hQ : ∀ m', (SfHeapCore rt regs live rm (H.incAtN o 1) addrs ⋆ F) m' → Q () m') :
    lkIncSpec (o, ()) m Q X := by
  dsimp only [lkIncSpec]
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hskip]
    have hnone : H o = none := by
      cases ho : H o with
      | none => rfl
      | some obj =>
        obtain ⟨_, _, _, _, hC, _⟩ := sep_iff.mp hm; have w := hC.1.2.2.2 o obj ho
        rcases hskip with h0 | hs
        · exact absurd h0 w.1
        · rw [w.2.1] at hs; cases hs
    exact hQ m (by unfold LkHeapMap.incAtN; rw [hnone]; exact hm)
  · rw [ite_eq_right hskip]
    obtain ⟨obj, hHo⟩ : ∃ obj, H o = some obj :=
      hok.elim (fun h => absurd (Or.inl h) hskip)
        (fun h => h.elim (fun s => absurd (Or.inr s) hskip) id)
    obtain ⟨_, _, _, _, hC, _⟩ := sep_iff.mp hm; have w := hC.1.2.2.2 o obj hHo
    have hle := lkHeapLe_of_incAtN H o 1
    have hincEq : H.incAtN o 1 = H.insert o { obj with hdr := lkIncRcN obj.hdr 1 } := by
      unfold LkHeapMap.incAtN; rw [hHo]
    obtain ⟨o1, h1, _, ht1, ho1, hc1⟩ := hle o obj trivial hHo
    rw [hincEq] at h1; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at h1; subst h1
    obtain ⟨R, hR, hCl⟩ := sfHeapCore_update_hdr hm hHo (lkIncRcN_never_zero obj.hdr 1 w.2.2.2.1)
      ht1 ho1 hc1
    exact ⟨obj.hdr, R, hR, fun m' hm' => hQ m' (by rw [hincEq]; exact hCl m' hm')⟩

theorem sfHeapCore_insert_fresh {rt p : BitVec 64} {_regs regs' : List RegionEntry}
    {live : AllocMap} {_rm rm' : LkRtMeta} {H : LkHeapMap} {addrs : List (BitVec 64)}
    {o : LkHeapObj} {F : Mem 64 → Prop} {m' : Mem 64}
    (hwf : SfHeapWf live H addrs) (hpNe : p ≠ 0#64) (hpNs : isTaggedScalar p = false)
    (hpAl : p.toNat % 16 = 0) (hrc : o.hdr.rc ≠ 0#32) (hnone : live p = none)
    (hpayWf : o.pay.Wf o.hdr o.cap) (hcsWf : LkObjCsSzWf o) (hnoMpz : o.pay.mpzBuf? = none)
    (hmpzB : ∀ ma ms md ls lc, o.pay = .mpz ma ms md ls lc → ls.length < lkMaxMpzLimbs)
    (hm' : (MultiHeapInv rt regs' (live.insert p o.cap) ⋆ lkRtMetaMem rt rm' ⋆
      o.atPtr p ⋆ lkHeapObjsMem H addrs ⋆ F) m') :
    H p = none ∧ H ⊆_heap H.insert p o ∧
    (SfHeapCore rt regs' (live.insert p o.cap) rm' (H.insert p o) (p :: addrs) ⋆ F) m' := by
  have hHp : H p = none := by
    cases h : H p with
    | none => rfl
    | some ob => have := (hwf.2.2.2 p ob h).2.2.2.2.1; rw [hnone] at this; cases this
  have hpNot : p ∉ addrs := fun hmem => by
    obtain ⟨ob, h⟩ := (hwf.2.1 p).mpr hmem; rw [hHp] at h; cases h
  have hwf' : SfHeapWf (live.insert p o.cap) (H.insert p o) (p :: addrs) := by
    have hbase := sfHeapWf_insert_buf hwf (c := o.cap) hnone
    refine ⟨List.nodup_cons.mpr ⟨hpNot, hwf.1⟩, fun q => ?_, fun q ob ma ms md ls lc hq hpay => ?_,
      fun q ob hq => ?_⟩
    · by_cases hqp : q = p
      · subst hqp; simp [LkHeapMap.insert]
      · simp [LkHeapMap.insert, hqp, hwf.2.1 q]
    · by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        exact hmpzB ma ms md ls lc hpay
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
        exact hwf.2.2.1 q ob ma ms md ls lc hq hpay
    · by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        exact ⟨hpNe, hpNs, hpAl, hrc, by simp [AllocMap.insert], hpayWf, hcsWf,
          fun md lc hmp => by rw [hnoMpz] at hmp; cases hmp⟩
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hbase.2.2.2 q ob hq
  refine ⟨hHp, lkHeapLe_of_alloc hHp, sep_mono (fun _ hc => ⟨hwf', hc⟩) ?_⟩
  change ((MultiHeapInv rt regs' (live.insert p o.cap) ⋆ lkRtMetaMem rt rm' ⋆
    lkHeapObjsMem (H.insert p o) (p :: addrs)) ⋆ F) m'
  dsimp only [lkHeapObjsMem]
  simp only [LkHeapMap.insert, ↓reduceIte, lkHeapObjsMem_insert_not_mem H p o hpNot]; fperm hm'

theorem liveExprIn_to_exprHash {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64} {e : BitVec 64}
    {eE : LkExpr} {Q : Post [i32]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H e eE)
    (hQ : Q (lkDataHash eE.data, ()) m) : lkExprHashSpec (e, ()) m Q X := by
  have hct : ∃ tag objs tail, LkTwoZoneCtor H LkPersistMap.empty e tag objs
      (scalarToBytes i64 eE.data ++ tail) := by
    cases eE with
    | bvar _ => rcases he with ⟨a, hc, _, _⟩; exact ⟨0, [a], [], by simpa using hc⟩
    | fvar _ => rcases he with ⟨a, hc, _⟩; exact ⟨1, [a], [], by simpa using hc⟩
    | mvar _ => rcases he with ⟨a, hc, _⟩; exact ⟨2, [a], [], by simpa using hc⟩
    | sort _ => rcases he with ⟨a, hc, _, _⟩; exact ⟨3, [a], [], by simpa using hc⟩
    | const _ _ => rcases he with ⟨a, b, hc, _, _, _⟩; exact ⟨4, [a, b], [], by simpa using hc⟩
    | app _ _ => rcases he with ⟨a, b, hc, _, _⟩; exact ⟨5, [a, b], [], by simpa using hc⟩
    | lam _ _ _ bi =>
      rcases he with ⟨a, b, c, hc, _, _, _⟩; exact ⟨6, [a, b, c], [bi.toU8.toNat.toUInt8], hc⟩
    | forallE _ _ _ bi =>
      rcases he with ⟨a, b, c, hc, _, _, _⟩; exact ⟨7, [a, b, c], [bi.toU8.toNat.toUInt8], hc⟩
    | letE _ _ _ _ nd =>
      rcases he with ⟨a, b, c, d, hc, _, _, _, _⟩
      exact ⟨8, [a, b, c, d], [if nd then 1 else 0], hc⟩
    | lit _ => rcases he with ⟨a, hc, _⟩; exact ⟨9, [a], [], by simpa using hc⟩
    | mdata _ _ => rcases he with ⟨a, b, hc, _, _⟩; exact ⟨10, [a, b], [], by simpa using hc⟩
    | proj _ _ _ =>
      rcases he with ⟨a, b, c, hc, _, _, _⟩; exact ⟨11, [a, b, c], [], by simpa using hc⟩
  obtain ⟨tag, objs, tail, hc⟩ := hct
  obtain ⟨hdr, F, _, hoth, _, hm⟩ := liveCtor_sep hinv hc
  have hfit : (scalarToBytes i64 eE.data).length + tail.length ≤ 2 ^ 64 := by
    rcases hc.2.2 with ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩
    · rcases hinv with ⟨_, hsep⟩
      obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hw, _⟩, _⟩ := sep_iff.mp hsep
      have hwO := (hw e o ho).2.2.2.2.2.1; rw [hpay] at hwO
      have h4 := hwO.2.2.2.1; have h5 := hwO.2.2.2.2; simp at h4; omega
    · cases hp
  rw [show bytes (e + BitVec.ofNat 64 (8 + objs.length * 8)) (scalarToBytes i64 eE.data ++ tail) =
      (cell64 (e + BitVec.ofNat 64 (8 + objs.length * 8)) eE.data ⋆
       bytes (e + BitVec.ofNat 64 (8 + objs.length * 8) +
         BitVec.ofNat 64 (scalarToBytes i64 eE.data).length) tail) from eq_append_At _ _ _ hfit]
    at hm
  have hoff : e + 8#64 + (hdr.other.setWidth 64 <<< 3) =
      e + BitVec.ofNat 64 (8 + objs.length * 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have hlt := hdr.other.isLt
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : hdr.other.toNat < 2 ^ 64),
      Nat.shiftLeft_eq, show 2 ^ 3 = 8 from rfl, hoth,
      Nat.mod_eq_of_lt (by omega : 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : objs.length * 8 < 2 ^ 64)]
  exact ⟨hdr, eE.data, _, by rw [hoff]; fperm hm, hQ⟩

/-- Tracked-`LkHeapMap` live spec for `lk_expr_eqv(rt, pool, a, b)` (ZERO `LkExprMemDet`). -/
@[expose] def SfExprEqvSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ea eb : LkExpr) (regs : List RegionEntry) (live : AllocMap) (mR : Mem 64),
      LkHeapWf H ∧ (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      (∃ rm addrs R, (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆ R) mR) ∧
      LiveExprIn H a ea ∧ LiveExprIn H b eb ∧
      ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' → (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        (res = (if ea.eqv eb then 1#32 else 0#32) ∨ res = 2#32) → Q (res, ()) m'

theorem sfExprEqvSpec_mono : SpecMono SfExprEqvSpec := by
  rintro ⟨rt, pool, a, b, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨H, ea, eb, regs, live, mR, hwf, hm, hmR, ha, hb, hQ⟩ himp
  exact ⟨H, ea, eb, regs, live, mR, hwf, hm, hmR, ha, hb,
    fun res regs' m' hg hm' hres => himp _ _ (hQ res regs' m' hg hm' hres)⟩

/-- Tracked-`LkHeapMap` live specification for `lk_dec(rt, o)` over `SfHeapCore` allowing coexisting
non-`H` buffers `extraLive` and preserving closed subgraph `S` (`LkHeapLeOn S H H'`). -/
@[expose] def SfDecLiveSpec : Spec [i64, i64] [i32] :=
  fun (rt, o, ()) m Q _ =>
    ∃ (S : BitVec 64 → Prop) (regs : List RegionEntry) (live extraLive : AllocMap)
      (rm : LkRtMeta) (H : LkHeapMap) (addrs : List (BitVec 64)) (F : Mem 64 → Prop),
      HeapClosed H S ∧ (∀ b c, extraLive b = some c → live b = some c ∧ SfBufNotInH H b) ∧
      (o = 0#64 ∨ isTaggedScalar o = true ∨
        ∃ obj, H o = some obj ∧ (lkRcIsLastRef obj.hdr.rc = false ∨ ¬ S o)) ∧
      (SfHeapCore rt regs live rm H addrs ⋆ F) m ∧
      ∀ (r : BitVec 32) (regs' : List RegionEntry) (live' : AllocMap) (rm' : LkRtMeta)
        (H' : LkHeapMap) (addrs' : List (BitVec 64)) (m' : Mem 64),
        SameRegionsGeom regs regs' → LkHeapLeOn S H H' →
        (∀ b c, extraLive b = some c → live' b = some c ∧ SfBufNotInH H' b) →
        (SfHeapCore rt regs' live' rm' H' addrs' ⋆ F) m' → Q (r, ()) m'

theorem sfDecLiveSpec_mono : SpecMono SfDecLiveSpec := by
  rintro ⟨rt, o, ⟨⟩⟩ m Q1 Q2 _ _ ⟨S, regs, live, exL, rm, H, addrs, F, hcl, hex, hok, hm, hQ⟩ himp
  exact ⟨S, regs, live, exL, rm, H, addrs, F, hcl, hex, hok, hm,
    fun r regs' live' rm' H' addrs' m' hg hle hex' hm' =>
      himp _ _ (hQ r regs' live' rm' H' addrs' m' hg hle hex' hm')⟩

theorem lkDecCoreSpec_to_sfDecLive_nonFree {rt o : BitVec 64} {S : BitVec 64 → Prop}
    {regs : List RegionEntry} {live extraLive : AllocMap} {rm : LkRtMeta}
    {H : LkHeapMap} {addrs : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hex : ∀ b c, extraLive b = some c → live b = some c ∧ SfBufNotInH H b)
    (hnf : o = 0#64 ∨ isTaggedScalar o = true ∨
      ∃ obj, H o = some obj ∧ lkRcIsLastRef obj.hdr.rc = false)
    (hm : (SfHeapCore rt regs live rm H addrs ⋆ F) m)
    (hQ : ∀ m', LkHeapLeOn S H (H.decSharedAt o) →
      (∀ b c, extraLive b = some c → live b = some c ∧ SfBufNotInH (H.decSharedAt o) b) →
      (SfHeapCore rt regs live rm (H.decSharedAt o) addrs ⋆ F) m' → Q (0#32, ()) m') :
    lkDecCoreSpec (rt, o, ()) m Q X := by
  right; dsimp only [lkDecNonFreeSpec]
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hskip]
    have hnone : H o = none := by
      cases ho : H o with
      | none => rfl
      | some obj =>
        obtain ⟨_, _, _, _, hC, _⟩ := sep_iff.mp hm; have w := hC.1.2.2.2 o obj ho
        rcases hskip with h0 | hs
        · exact absurd h0 w.1
        · rw [w.2.1] at hs; cases hs
    have hd : H.decSharedAt o = H := by unfold LkHeapMap.decSharedAt; rw [hnone]
    exact hQ m (by rw [hd]; exact LkHeapLeOn.refl S H) (by simpa [hd] using hex) (by rwa [hd])
  · rw [ite_eq_right hskip]
    obtain ⟨obj, hHo, hnl⟩ : ∃ obj, H o = some obj ∧ lkRcIsLastRef obj.hdr.rc = false :=
      hnf.elim (fun h => absurd (Or.inl h) hskip)
        (fun h => h.elim (fun s => absurd (Or.inr s) hskip) id)
    obtain ⟨_, _, _, _, hC, _⟩ := sep_iff.mp hm; have w := hC.1.2.2.2 o obj hHo
    have hle := lkHeapLe_of_decSharedAt H o
    have hdecEq : H.decSharedAt o = H.insert o { obj with hdr := lkDecRc1 obj.hdr } := by
      unfold LkHeapMap.decSharedAt; rw [hHo]
    obtain ⟨o1, h1, _, ht1, ho1, hc1⟩ := hle o obj trivial hHo
    rw [hdecEq] at h1; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at h1; subst h1
    obtain ⟨R, hR, hCl⟩ := sfHeapCore_update_hdr hm hHo (lkDecRc1_never_zero obj.hdr w.2.2.2.1)
      ht1 ho1 hc1
    have hex' : ∀ b c, extraLive b = some c →
        live b = some c ∧ SfBufNotInH (H.decSharedAt o) b := by
      intro b c hbc; obtain ⟨hlb, hnb⟩ := hex b c hbc
      refine ⟨hlb, fun hb0 => ?_⟩; obtain ⟨hHb, hMp⟩ := hnb hb0
      have hbo : b ≠ o := fun heq => by rw [heq, hHo] at hHb; cases hHb
      rw [hdecEq]; refine ⟨by simp [LkHeapMap.insert, hbo, hHb], fun p o' hp lc hmp => ?_⟩
      by_cases hpo : p = o
      · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
        exact hMp p obj hHo lc hmp
      · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp; exact hMp p o' hp lc hmp
    exact ⟨obj.hdr, R, hnl, hR, fun m' hm' =>
      hQ m' hle.to_on hex' (by rw [hdecEq]; exact hCl m' hm')⟩

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkLctxIsLetFvarSpec
#assert_std3 lk_lctx_is_let_fvar_wp
#assert_std3 lkLctxGetLetValueSpec
#assert_std3 lkLctxGetLetValueSpec_mono
#assert_std3 lk_lctx_get_let_value_wp
#assert_std3 lkLctxWhnfFvarSpec
#assert_std3 lk_lctx_whnf_fvar_wp
#assert_std3 lkSfEnvIsQuotInitSpec
#assert_std3 lk_sf_env_is_quot_init_wp
#assert_std3 lkSfEnvFindLocalSpec
#assert_std3 lk_sf_env_find_local_wp
#assert_std3 lkSfEnvFindRtLocalSpec
#assert_std3 lk_sf_env_find_rt_local_wp
#assert_std3 lkIsStrOfListAppSpec
#assert_std3 lk_is_str_oflist_app_wp
#assert_std3 lkSfTcUnfoldAppSpineSpec
#assert_std3 lk_sf_tc_unfold_app_spine_wp
#assert_std3 lkSfTcUnfoldDefinitionSpec
#assert_std3 lk_sf_tc_unfold_definition_wp
#assert_std3 liveCtor_sep
#assert_std3 liveCtor_field_cell64
#assert_std3 liveStrIn_to_lkStringMemAt
#assert_std3 liveNatIn_toProjIdx
#assert_std3 LkHeapMpzBounded
#assert_std3 liveNatIn_to_upNatAt
#assert_std3 liveNameIn_to_upNameAt
#assert_std3 liveNameIn_to_lkNameMemAt
#assert_std3 lkNameMemAt_det_of_wf
#assert_std3 lkNatPairCompat_of_liveHeapInv
#assert_std3 lkEnvLiveMem_to_isQuotInit
#assert_std3 lkEnvLiveMem_to_sfIsQuotInit
#assert_std3 lkEnvEntryToSlot
#assert_std3 lkEnvEntriesMem_eq_slots
#assert_std3 lkEnvFindSlot_some_props
#assert_std3 lkEnvLiveMem_to_sfEnvFindLocal
#assert_std3 trExprS_of_eqv
#assert_std3 trTyping_of_eqv
#assert_std3 LkExprLamBinderMatch
#assert_std3 tcCheckRule_of_eqv
#assert_std3 tcInferPre_of_eqv
#assert_std3 tcInferPost_of_eqv
#assert_std3 trExprS_lkStrLitToCtorPure
#assert_std3 lkLookupParamIdx_isSome_of_mem
#assert_std3 LkLevelParamsIn
#assert_std3 lkLevelToVLevel_of_paramsIn
#assert_std3 lkBytesMatchU64Le
#assert_std3 lkBytesMatchU64Le_bool
#assert_std3 lkBytesMatchU64Le_true
#assert_std3 lkBytesMatchU64Le_nat
#assert_std3 lkBytesMatchU64Le_zero
#assert_std3 lkBytesMatchU64Le_succ
#assert_std3 vLCtx_wf_to_ctxWF
#assert_std3 VLCtx.FVarsNodup
#assert_std3 LiveVLCtxChainWf
#assert_std3 liveVLCtxChainWf_to_chainIn
#assert_std3 vLCtxLookupFVar_mem_entries
#assert_std3 trProj_liftN
#assert_std3 trExprS_weaken_lam
#assert_std3 trExprS_weaken_let
#assert_std3 liveVLCtxChainWf_to_chainAt
#assert_std3 trExprS_empty_closedN
#assert_std3 trExprS_weaken_empty
#assert_std3 SfHeapWf
#assert_std3 SfHeapCore
#assert_std3 sfHeapCore_to_liveHeapInvCore
#assert_std3 sfHeapCore_to_liveHeapInv
#assert_std3 sfHeapWf_lkHeapWf
#assert_std3 SfBufNotInH
#assert_std3 sfBufNotInH_of_live_none
#assert_std3 sfHeapWf_erase_buf
#assert_std3 sfHeapWf_insert_buf
#assert_std3 sfHeapCore_inc
#assert_std3 sfHeapCore_insert_fresh
#assert_std3 liveExprIn_to_exprHash
#assert_std3 SfExprEqvSpec
#assert_std3 sfExprEqvSpec_mono
#assert_std3 SfDecLiveSpec
#assert_std3 sfDecLiveSpec_mono
#assert_std3 lkDecCoreSpec_to_sfDecLive_nonFree

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
