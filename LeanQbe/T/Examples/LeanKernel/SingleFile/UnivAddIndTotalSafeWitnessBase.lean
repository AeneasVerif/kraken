/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeWrap
import LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Concrete Finite-`Mem 64` Witness Infrastructure (`SingleFile/UnivAddIndTotalSafeWitnessBase`)

100% architecture-free (`0` ISA imports, `XPost := False`, `0` `sorry`, `0` `axiom`, `0` `unsafe`,
`0` `maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`) shared concrete finite-`Mem 64`
foundation for `SingleFile/UnivAddIndTotalSafeWitness`:

1. Fixed concrete runtime addresses, `witRo`, `witFalseIndDecl` (`False : Prop`),
   `witPopCacheAddIndSpec` (unit-harness `S_addInd` for Cases 3 & 5b), `witAddIndEnv`,
   `witNestedCoreEnv`, `witRejMalformedCalleeEnv` (zero-mock Case 2), and `witRejNestedCalleeEnv`
   (5 inner unit-harness stubs for Case 4).
2. Concrete `c0MultiHeapMod` runtime builders (`wit_oom_mem_exists` with `regs = []`,
   `wit_ind_mem_exists` with `8` regions realizing both `False : Prop` and boxed non-induct
   `pBadObj` with `¬ MultiMayOom regs8 46 ∧ ¬ MultiMayOom regs8 32`, and
   `wit_post_tcInit_mem_exists` constructing concrete post-`ok = 1#32` `SfOwnedTcStateExtData`),
   plus reusable `witPopCacheAddIndSpec_step_w` (allocating a real `24`-B `c0` cache buffer with
   occupied `st = 1#32` slot AND shared `ngPfx` `rc ≥ 2`)! -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeWitnessBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open UnivHeapDen (LkObjCsSzWf)
open Core.Spec Core.ExprMap
open Env.Spec Env.ProofsEnv Env.AddDeclProofs
open Env.Inductive Env.InductiveNested Env.InductiveNestedWp
open Env.InductiveNestedWp2 Env.InductiveNestedWp4
open TypeChecker.State TypeChecker.LocalCtxProofs TypeChecker.EngineWpState
open Kernel Wp Wp2 FullWpCanon FullWpL2Api FullWpL3Plain
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivAddIndTotalSafeBase UnivAddIndTotalSafeCb UnivAddIndTotalSafeCore UnivAddIndTotalSafeWrap
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndTotalSafeWitnessBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. Fixed Concrete Addresses, `RoState`, & `False : Prop` Declaration Constants -/

@[expose] def witRt : BitVec 64 := 0x10000#64
@[expose] def witEnv : BitVec 64 := 0x10800#64
@[expose] def witCtx : BitVec 64 := 0x10900#64
@[expose] def witSt : BitVec 64 := 0x10A00#64
@[expose] def witErr : BitVec 64 := 0x10C00#64

@[expose] def witIndName : LkName := .str .anonymous [70, 97, 108, 115, 101]
@[expose] def witFalseIndType : LkInductiveType :=
  { name := witIndName, type := .sort .zero, ctors := [] }
@[expose] def witFalseIndDecl : LkDecl := .inductDecl [] 0 [witFalseIndType] false

@[expose] def witRo : RoState :=
  { addr := fun _ => none
  , mem := ∅
  , codeAddr := fun
      | "lk_sf_ind_whnf" => some 0x400100#64
      | "lk_sf_ind_infer" => some 0x400200#64
      | "lk_sf_ind_check" => some 0x400300#64
      | "lk_sf_ind_ensure_sort" => some 0x400400#64
      | "lk_sf_ind_ensure_type" => some 0x400500#64
      | "lk_sf_ind_is_def_eq" => some 0x400600#64
      | "lk_sf_ad_check" => some 0x400700#64
      | "lk_sf_ad_ensure_sort" => some 0x400800#64
      | "lk_sf_ad_is_prop" => some 0x400900#64
      | "lk_sf_ad_is_def_eq" => some 0x400A00#64
      | "lk_sf_ad_add_inductive" => some 0x400B00#64
      | _ => none }

@[expose] def witPopCacheAddIndSpec (pExpr : BitVec 64) :
    Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, _env, _decl, ops, ()) m Q _ =>
    ∃ (indCtx indSt ngPfx ngIdx c0Es c0Cap c0Len : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 (ops + 48#64) indCtx ⋆ cell64 indCtx indSt ⋆
       cell64 (indSt + 24#64) ngPfx ⋆ cell64 (indSt + 32#64) ngIdx ⋆
       lkExprMapMem (indSt + 40#64) c0Es c0Cap c0Len ⋆ R0) m ∧
      if c0Es = 0#64 then
        lkCps c0MheapMallocSpec (rt, 24#64, ()) (fun (esBuf, ()) m1 =>
          if esBuf = 0#64 then Q (1#32, ()) m1
          else
            lkCps lkIncSpec (ngPfx, ()) (fun () m2 =>
            lkCps lkIncSpec (pExpr, ()) (fun () m3 =>
            lkCps lkIncSpec (pExpr, ()) (fun () m4 =>
              ∃ (s0 s1 : BitVec 64) (s2 s3 : BitVec 32) (Rs : Mem 64 → Prop),
                (cell64 esBuf s0 ⋆ cell64 (esBuf + 8#64) s1 ⋆
                 cell (t := i32) (esBuf + 16#64) s2 ⋆ cell (t := i32) (esBuf + 20#64) s3 ⋆
                 lkExprMapMem (indSt + 40#64) 0#64 c0Cap c0Len ⋆ Rs) m4 ∧
                ∀ m5,
                  (cell64 esBuf pExpr ⋆ cell64 (esBuf + 8#64) pExpr ⋆
                   cell (t := i32) (esBuf + 16#64) 0#32 ⋆ cell (t := i32) (esBuf + 20#64) 1#32 ⋆
                   lkExprMapMem (indSt + 40#64) esBuf 1#64 1#64 ⋆ Rs) m5 →
                  Q (0#32, ()) m5) m3) m2) m1) m
      else Q (0#32, ()) m

theorem witPopCacheAddIndSpec_mono (pExpr : BitVec 64) :
    SpecMono (witPopCacheAddIndSpec pExpr) := by
  rintro ⟨rt, pool, env, decl, ops, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨ic, ist, np, ni, ce, cc, cl, R0, hm0, hk⟩ himp
  refine ⟨ic, ist, np, ni, ce, cc, cl, R0, hm0, ?_⟩
  by_cases hce : ce = 0#64
  · rw [ite_eq_left hce] at hk ⊢
    refine lkCps_mono c0MheapMallocSpec_mono_d2 hk fun ⟨esBuf, ⟨⟩⟩ m1 h1 => ?_
    dsimp only at h1 ⊢
    by_cases h0 : esBuf = 0#64
    · rw [ite_eq_left h0] at h1 ⊢; exact himp _ _ h1
    · rw [ite_eq_right h0] at h1 ⊢
      refine lkCps_mono lkIncSpec_mono h1 fun () m2 h2 =>
        lkCps_mono lkIncSpec_mono h2 fun () m3 h3 =>
          lkCps_mono lkIncSpec_mono h3 fun () m4 ⟨s0, s1, s2, s3, Rs, hm4, hk5⟩ =>
            ⟨s0, s1, s2, s3, Rs, hm4, fun m5 hm5 => himp _ _ (hk5 m5 hm5)⟩
  · rw [ite_eq_right hce] at hk ⊢; exact himp _ _ hk

/-- Real compiled `LkEnv`-backed `Env` for `lk_sf_ad_add_inductive` parameterized on any
`SpecMono S_addInd`, wiring `lk_sf_ad_add_inductive_run` directly through real compiled
`lk_sf_ad_add_inductive_run.body` (`lk_sf_ad_add_inductive_run_wp`) and real
`(c0MheapMallocSpec, c0MheapFreeSpec, lkTcStateInitExtSpec, lkTcStateDestroyExtSpec,
lkSfResolveIndErrSpec)`! -/
@[expose] def witAddIndEnv (S_addInd : Spec [i64, i64, i64, i64, i64] [i32]) : Env :=
  fun f as bs xs m Q X =>
    if h1 : f = "c0_mheap_malloc" ∧ as = [i64, i64] ∧ bs = [i64] then
      c0MheapMallocSpec (h1.2.1 ▸ xs) m (h1.2.2 ▸ Q) X
    else if h2 : f = "c0_mheap_free" ∧ as = [i64, i64] ∧ bs = [] then
      c0MheapFreeSpec (h2.2.1 ▸ xs) m (h2.2.2 ▸ Q) X
    else if h3 : f = "lk_tc_state_init" ∧ as = [i64, i64, i64, i64] ∧ bs = [i32] then
      lkTcStateInitExtSpec (h3.2.1 ▸ xs) m (h3.2.2 ▸ Q) X
    else if h4 : f = "lk_tc_state_destroy" ∧ as = [i64] ∧ bs = [] then
      lkTcStateDestroyExtSpec (h4.2.1 ▸ xs) m (h4.2.2 ▸ Q) X
    else if h5 : f = "lk_sf_resolve_ind_err" ∧ as = [i32, i32] ∧ bs = [i32] then
      lkSfResolveIndErrSpec (h5.2.1 ▸ xs) m (h5.2.2 ▸ Q) X
    else if h6 : f = "lk_env_add_inductive" ∧ as = [i64, i64, i64, i64, i64] ∧ bs = [i32] then
      S_addInd (h6.2.1 ▸ xs) m (h6.2.2 ▸ Q) X
    else if h7 : f = "lk_sf_ad_add_inductive_run" ∧
        as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i32] then
      lkSfAdAddInductiveRunSpec witRo lkTcStateDestroyExtSpec c0MheapFreeSpec S_addInd
        (h7.2.1 ▸ xs) m (h7.2.2 ▸ Q) X
    else False

/-- Real compiled `Env` for `lk_env_add_inductive` → `lean__env_add_inductive` with any inner
callee env `Γc`! -/
@[expose] def witNestedCoreEnv (Γc : Env) : Env :=
  fun f as bs xs m Q X =>
    if h1 : f = "lean__env_add_inductive" ∧ as = t5 ∧ bs = tExpV then
      lkLeanEnvAddInductiveSpec Γc (h1.2.1 ▸ xs) m (h1.2.2 ▸ Q) X
    else Γc f as bs xs m Q X

/-- Minimal real callee env for Case 2 (rejected malformed decl): ONLY `lk_is_scalar` and
`lk_decl_kind` (`False` for every deeper function — proving real `lean__env_add_inductive.body`
exits at `tag ≠ 6#32` without ever calling anything deeper!). -/
@[expose] def witRejMalformedCalleeEnv : Env :=
  fun f as bs xs m Q X =>
    if h1 : f = "lk_is_scalar" ∧ as = [i64] ∧ bs = [i32] then
      lkIsScalarSpec (h1.2.1 ▸ xs) m (h1.2.2 ▸ Q) X
    else if h2 : f = "lk_decl_kind" ∧ as = [i64] ∧ bs = [i32] then
      lkObjTagSpec (h2.2.1 ▸ xs) m (h2.2.2 ▸ Q) X
    else False

/-- Real callee env for Case 4 (rejected nested Phase-1 `allowNested := false` decl): real
`lk_is_scalar`, real `lk_decl_kind`, real `lk_decl_induct_nparams`, real `lk_dec` (`lkDecCoreSpec`),
real `c0MheapMallocSpec` / `c0MheapFreeSpec` for nested state `stN`, and `nnested = 1#64 ≠ 0#64`
cleanly rejected by `lk_env_clone_for_nested = 0#64`! -/
@[expose] def witRejNestedCalleeEnv (pDecl : BitVec 64) : Env :=
  fun f as bs xs m Q X =>
    if h1 : f = "lk_is_scalar" ∧ as = [i64] ∧ bs = [i32] then
      lkIsScalarSpec (h1.2.1 ▸ xs) m (h1.2.2 ▸ Q) X
    else if h2 : f = "lk_decl_kind" ∧ as = [i64] ∧ bs = [i32] then
      lkObjTagSpec (h2.2.1 ▸ xs) m (h2.2.2 ▸ Q) X
    else if h3 : f = "lk_decl_induct_nparams" ∧ as = [i64] ∧ bs = [i64] then
      lkFieldGetSpec 1 (h3.2.1 ▸ xs) m (h3.2.2 ▸ Q) X
    else if h4 : f = "lean__precheck_decl" ∧ as = [i64, i64, i64] ∧ bs = [.bool, i32] then
      (h4.2.2 ▸ Q) (true, 0#32, ()) m
    else if h5 : f = "lk_nested_state_new" ∧ as = [i64, i64, i64, i64, i64] ∧ bs = [i64] then
      let (rt, _, _, _, _, ()) := h5.2.1 ▸ xs
      c0MheapMallocSpec (rt, 192#64, ()) m (h5.2.2 ▸ Q) X
    else if h6 : f = "lean__elim_nested_inductive_fn__run" ∧ as = [i64, i64] ∧
        bs = [.bool, i64, i32] then
      let (_rt, stN, ()) := h6.2.1 ▸ xs
      ∃ (old : BitVec 64) (Rn : Mem 64 → Prop),
        (cell64 (stN + 184#64) old ⋆ Rn) m ∧
        ∀ m1, (cell64 (stN + 184#64) 1#64 ⋆ Rn) m1 →
          lkCps lkIncSpec (pDecl, ()) (fun () m2 =>
            (h6.2.2 ▸ Q) (true, pDecl, 0#32, ()) m2) m1
    else if h7 : f = "lk_env_clone_for_nested" ∧ as = [i64, i64, i64] ∧ bs = [i64] then
      (h7.2.2 ▸ Q) (0#64, ()) m
    else if h8 : f = "lk_dec" ∧ as = [i64, i64] ∧ bs = [i32] then
      lkDecObjSpec lkDecodeModel (h8.2.1 ▸ xs) m (h8.2.2 ▸ Q) X
    else if h9 : f = "lk_nested_state_destroy" ∧ as = [i64, i32] ∧ bs = [] then
      let (stN, _, ()) := h9.2.1 ▸ xs
      c0MheapFreeSpec (witRt, stN, ()) m (h9.2.2 ▸ Q) X
    else False

end

/-! ## 2. Private Concrete Finite-`Mem 64` Helpers (`c0MultiHeapMod` Execution) -/

public theorem witRo_ind_match :
    SfIndOpsRoMatch witRo 0x400100#64 0x400200#64 0x400300#64 0x400400#64 0x400500#64
      0x400600#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem witRo_ad_match :
    SfAdOpsRoMatch witRo 0x400700#64 0x400800#64 0x400900#64 0x400A00#64 0x400B00#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

public theorem witAddIndEnv_has_all {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]} :
    (witAddIndEnv S_addInd).Has "c0_mheap_malloc" c0MheapMallocSpec ∧
    (witAddIndEnv S_addInd).Has "c0_mheap_free" c0MheapFreeSpec ∧
    (witAddIndEnv S_addInd).Has "lk_tc_state_init" lkTcStateInitExtSpec ∧
    (witAddIndEnv S_addInd).Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec ∧
    (witAddIndEnv S_addInd).Has "lk_sf_resolve_ind_err" lkSfResolveIndErrSpec ∧
    (witAddIndEnv S_addInd).Has "lk_env_add_inductive" S_addInd ∧
    (witAddIndEnv S_addInd).Has "lk_sf_ad_add_inductive_run"
      (lkSfAdAddInductiveRunSpec witRo lkTcStateDestroyExtSpec c0MheapFreeSpec S_addInd) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro xs m Q X h; simp [witAddIndEnv]; exact h)

public theorem wit_run_sound {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    (hAiM : SpecMono S_addInd) :
    ∀ xs m Q X,
      lkSfAdAddInductiveRunSpec witRo lkTcStateDestroyExtSpec c0MheapFreeSpec S_addInd xs m Q X →
      Func.wpRoInd witRo (witAddIndEnv S_addInd) (fun _ _ _ _ _ _ _ => False)
        lk_sf_ad_add_inductive_run.body xs m Q X := by
  have ⟨_, hFr, _, hSd, hRs, hAi, _⟩ := witAddIndEnv_has_all (S_addInd := S_addInd)
  exact lk_sf_ad_add_inductive_run_wp witRo (witAddIndEnv S_addInd) (fun _ _ _ _ _ _ _ => False)
    lkTcStateDestroyExtSpec_mono c0MheapFreeSpec_mono_d2 hAiM hSd hFr hAi hRs

public theorem lkLeanEnvAddInductiveSpec_mono_w (Γc : Env)
    (hNoCore : ∀ xs m Q X, ¬ Γc "lean__add_inductive_core" t6 tExpV xs m Q X) :
    SpecMono (lkLeanEnvAddInductiveSpec Γc) := by
  have hCC : ∀ {f as bs xs} {m : Mem 64} {Q1 Q2 : Post bs},
      cCall Γc f as bs xs Q1 m → (∀ r m', Q1 r m' → Q2 r m') → cCall Γc f as bs xs Q2 m :=
    fun ⟨Q', h1, h2⟩ hi => ⟨Q', h1, fun r m' h => hi r m' (h2 r m' h)⟩
  have hC1 : ∀ {f as b xs} {m : Mem 64} {Q1 Q2 : Val b → Mem 64 → Prop},
      cCall1 Γc f as b xs Q1 m → (∀ v m', Q1 v m' → Q2 v m') → cCall1 Γc f as b xs Q2 m :=
    fun h hi => hCC h fun ⟨v, ⟨⟩⟩ m' hv => hi v m' hv
  have hC0 : ∀ {f as xs} {m : Mem 64} {Q1 Q2 : Mem 64 → Prop},
      cCall0 Γc f as xs Q1 m → (∀ m', Q1 m' → Q2 m') → cCall0 Γc f as xs Q2 m :=
    fun h hi => hCC h fun () m' hv => hi m' hv
  have hCD : ∀ {rt o} {m : Mem 64} {Q1 Q2 : Mem 64 → Prop},
      cDec Γc rt o Q1 m → (∀ m', Q1 m' → Q2 m') → cDec Γc rt o Q2 m :=
    fun h hi => hCC h fun _ m' hv => hi m' hv
  rintro ⟨rt, pool, env, decl, ops, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkLeanEnvAddInductiveSpec] at h ⊢
  by_cases h0 : env = 0#64 ∨ ops = 0#64 ∨ decl = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢
  refine hC1 h fun isSc m1 h1 => ?_
  by_cases hsc : isSc ≠ 0#32
  · rw [ite_eq_left hsc] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hsc] at h1 ⊢
  refine hC1 h1 fun dk m2 h2 => ?_
  by_cases hdk : dk ≠ 6#32
  · rw [ite_eq_left hdk] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right hdk] at h2 ⊢
  refine hC1 h2 fun np m2b h2b => hC1 h2b fun npSc m3 h3 => ?_
  by_cases hnp : npSc = 0#32
  · rw [ite_eq_left hnp] at h3 ⊢; exact hi _ _ h3
  rw [ite_eq_right hnp] at h3 ⊢
  refine hCC h3 fun ⟨okPre, errPre, ⟨⟩⟩ m4 h4 => ?_
  cases okPre
  · simp only [↓reduceIte] at h4 ⊢; exact hi _ _ h4
  simp only [Bool.true_eq_false, ↓reduceIte] at h4 ⊢
  refine hC1 h4 fun st m5 h5 => ?_
  by_cases hst : st = 0#64
  · rw [ite_eq_left hst] at h5 ⊢; exact hi _ _ h5
  rw [ite_eq_right hst] at h5 ⊢
  refine hCC h5 fun ⟨okR, decl', errR, ⟨⟩⟩ m6 h6 => ?_
  cases okR
  · simp only [↓reduceIte] at h6 ⊢; exact hC0 h6 fun m7 => hi _ _
  simp only [Bool.true_eq_false, ↓reduceIte] at h6 ⊢
  rcases h6 with ⟨nn, Rn, hm6, h7⟩
  refine ⟨nn, Rn, hm6, ?_⟩
  by_cases hnn : nn = 0#64
  · rw [ite_eq_left hnn] at h7 ⊢
    rcases h7 with ⟨_, hc, _⟩; exact False.elim (hNoCore _ _ _ _ hc)
  rw [ite_eq_right hnn] at h7 ⊢
  refine hC1 h7 fun auxEnv m8 h8 => ?_
  by_cases ha : auxEnv = 0#64
  · rw [ite_eq_left ha] at h8 ⊢
    exact hCD h8 fun m8b h8b => hC0 h8b fun m9 => hi _ _
  · rw [ite_eq_right ha] at h8 ⊢
    rcases h8 with ⟨_, hc, _⟩; exact False.elim (hNoCore _ _ _ _ hc)

public theorem lkSfAdAddInductiveRunSpec_mono_wit {ro : RoState} {S_stDest : Spec [i64] []}
    {S_free : Spec [i64, i64] []} {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    (hSd : SpecMono S_stDest) (hFr : SpecMono S_free) (hAi : SpecMono S_addInd) :
    SpecMono (lkSfAdAddInductiveRunSpec ro S_stDest S_free S_addInd) := by
  rintro ⟨par, ist, icx, iop, dcl, oer, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  rcases h with ⟨rt, pool, env, pH, pM, pF, pW, pI, pC, pS, pT, pD,
    c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Rm, hW, hI, hC, hS, hT, hD, hm0, hk1⟩
  refine ⟨rt, pool, env, pH, pM, pF, pW, pI, pC, pS, pT, pD,
    c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Rm, hW, hI, hC, hS, hT, hD, hm0,
    fun m1 hm1 => lkCps_mono hAi (hk1 m1 hm1) fun ⟨irc, ⟨⟩⟩ m2 ⟨inE, Ri, hm2, hd2⟩ =>
      ⟨inE, Ri, hm2, lkCps_mono hSd hd2 fun () _ h3 =>
        lkCps_mono hFr h3 fun () _ h4 =>
          lkCps_mono hFr h4 fun () _ h5 =>
            lkCps_mono hFr h5 fun () m6 h6 => by
              dsimp only [sfWriteOptU32] at h6 ⊢
              by_cases ho : oer = 0#64
              · rw [ite_eq_left ho] at h6 ⊢; exact hi _ _ h6
              · rw [ite_eq_right ho] at h6 ⊢; rcases h6 with ⟨old, R, hm, hk⟩
                exact ⟨old, R, hm, fun m7 hm7 => hi _ _ (hk m7 hm7)⟩⟩⟩

public theorem lkEnvAddInductiveSpec_mono_w (Γc : Env)
    (hNoCore : ∀ xs m Q X, ¬ Γc "lean__add_inductive_core" t6 tExpV xs m Q X) :
    SpecMono (lkEnvAddInductiveSpec (lkLeanEnvAddInductiveSpec Γc)) := by
  rintro ⟨rt, pool, env, decl, ops, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkEnvAddInductiveSpec, Env.QuotProofs.lkCps, lkCps] at h ⊢
  by_cases hrt : rt = 0#64
  · rw [ite_eq_left hrt] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hrt] at h ⊢
  refine lkLeanEnvAddInductiveSpec_mono_w Γc hNoCore _ m _ _ _ _ h fun ⟨ok, err, ⟨⟩⟩ m' h' => ?_
  cases ok <;> (simp only [↓reduceIte] at h' ⊢; exact hi _ _ h')

public theorem wit_nested_env_sound (Γc : Env)
    (hNoSelf : ∀ xs m Q X, ¬ Γc "lean__env_add_inductive" t5 tExpV xs m Q X)
    (hNoCore : ∀ xs m Q X, ¬ Γc "lean__add_inductive_core" t6 tExpV xs m Q X) :
    (∀ xs m Q X, lkLeanEnvAddInductiveSpec Γc xs m Q X →
      Func.wpRoInd witRo (witNestedCoreEnv Γc) (fun _ _ _ _ _ _ _ => False)
        lean__env_add_inductive.body xs m Q X) ∧
    (∀ xs m Q X, lkEnvAddInductiveSpec (lkLeanEnvAddInductiveSpec Γc) xs m Q X →
      Func.wpRoInd witRo (witNestedCoreEnv Γc) (fun _ _ _ _ _ _ _ => False)
        lk_env_add_inductive.body xs m Q X) := by
  have hSub : EnvSub Γc (witNestedCoreEnv Γc) := by
    intro f as bs xs m Q X h; unfold witNestedCoreEnv
    split
    · rename_i h1; rcases h1 with ⟨rfl, rfl, rfl⟩; exact False.elim (hNoSelf xs m Q X h)
    · exact h
  exact ⟨fun xs m Q X h => func_wp_to_wpRoInd (lean__env_add_inductive_wp _ _ hSub xs m Q X h),
    fun xs m Q X h => func_wp_to_wpRoInd (lk_env_add_inductive_wp _ _
      (lkLeanEnvAddInductiveSpec_mono_w Γc hNoCore)
      (fun xs' m' Q' X' h' => by simp [witNestedCoreEnv]; exact h') xs m Q X h)⟩

private theorem at_append_sep_w {a b : BitVec 64} {bs1 bs2 : List UInt8} {n1 n2 : Nat}
    {P1 P2 : Mem 64 → Prop} (hl1 : bs1.length = n1) (hl2 : bs2.length = n2)
    (hfit : n1 + n2 ≤ 2 ^ 64) (hb : a + BitVec.ofNat 64 n1 = b)
    (h1 : P1 (bs1.At a)) (h2 : P2 (bs2.At b)) : (P1 ⋆ P2) ((bs1 ++ bs2).At a) := by
  have hs := Mem.At_append_sep bs1 bs2 a (by omega)
  rw [hl1, hb] at hs
  have h0 : (Eq (bs1.At a) ⋆ Eq (bs2.At b)) ((bs1 ++ bs2).At a) := hs ▸ rfl
  exact sep_mono (fun _ h => h ▸ h1) (sep_mono_r (fun _ h => h ▸ h2) h0)

private theorem array64_2_w (p a b : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b) ((bytes64 [a, b]).At p) := by
  have h := array64_bytes p [a, b] (by simp)
  rw [array64_cons, array64_cons, array64_nil, sep_emp] at h; exact h

private theorem array64_3_w (p a b c : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c) ((bytes64 [a, b, c]).At p) := by
  have h := array64_bytes p [a, b, c] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at h
  change (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆ cell64 (p + 8#64 + 8#64) c)) _ at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl] at h; fperm h

private theorem array64_4_w (p a b c d : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c ⋆ cell64 (p + 24#64) d)
      ((bytes64 [a, b, c, d]).At p) := by
  have h := array64_bytes p [a, b, c, d] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at h
  change (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆
    (cell64 (p + 8#64 + 8#64) c ⋆ cell64 (p + 8#64 + 8#64 + 8#64) d))) _ at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at h; fperm h

private theorem array64_6_w (p a b c d e f : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c ⋆
     cell64 (p + 24#64) d ⋆ cell64 (p + 32#64) e ⋆ cell64 (p + 40#64) f)
      ((bytes64 [a, b, c, d, e, f]).At p) := by
  have h := array64_bytes p [a, b, c, d, e, f] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_cons, array64_cons,
    array64_nil, sep_emp] at h
  change (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆ (cell64 (p + 8#64 + 8#64) c ⋆
    (cell64 (p + 8#64 + 8#64 + 8#64) d ⋆ (cell64 (p + 8#64 + 8#64 + 8#64 + 8#64) e ⋆
     cell64 (p + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) f))))) _ at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
    show p + 24#64 + 8#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl,
    show p + 32#64 + 8#64 = p + 40#64 by rw [BitVec.add_assoc]; rfl] at h; fperm h

private theorem i32_pair_w (p : BitVec 64) (a b : BitVec 32) :
    (cell (t := i32) p a ⋆ cell (t := i32) (p + 4#64) b) ((bytesOf (t := i32) [a, b]).At p) := by
  have h := array_bytes (t := i32) p [a, b] (by simp [Ty.bytes, Ty.size])
  rw [array_cons, array_cons, array_nil, sep_emp] at h; exact h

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

private theorem wit_add_region_w (regs : List RegionEntry) {live : AllocMap}
    {F : Mem 64 → Prop} {base : BitVec 64} {m : Mem 64}
    (hlen : regs.length < mheapMaxRegions)
    (hbaseFit : base.toNat + 33500 < 2 ^ 64) (hpad0 : initPad base = 0)
    (hdisjR : ∀ r ∈ regs,
      base.toNat + 33500 ≤ r.base.toNat ∨ r.base.toNat + r.cap ≤ base.toNat)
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
          · rw [hcap33500] at hnd; exact hnd (hdisjR r hr)
        · rw [hcap33500] at hm1; exact hm1⟩)
  exact ⟨m1, hm1⟩

private theorem wit_add_and_alloc_w (regs : List RegionEntry) {live : AllocMap}
    {F : Mem 64 → Prop} {base sz : BitVec 64} {m : Mem 64}
    (hlen : regs.length < mheapMaxRegions)
    (hbaseFit : base.toNat + 33500 < 2 ^ 64) (hpad0 : initPad base = 0)
    (hBnd : ∀ r ∈ regs, r.base.toNat + r.cap ≤ base.toNat)
    (hszPos : 0 < sz.toNat) (hszLe : sz.toNat ≤ 128)
    (hm : (MultiHeapInv witRt regs live ⋆ region base 33500 ⋆ F) m) :
    ∃ (p : BitVec 64) (regs' : List RegionEntry) (m' : Mem 64),
      p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧ live p = none ∧
      (∀ r ∈ regs', r.base.toNat + r.cap ≤ base.toNat + 33500) ∧
      regs'.length = regs.length + 1 ∧
      (MultiHeapInv witRt regs' (live.insert p (allocCap sz.toNat)) ⋆
       region p (allocCap sz.toNat) ⋆ F) m' := by
  have hSat := c0MultiHeapEnv_sat.right
  let rNew : RegionEntry :=
    { h := base + BitVec.ofNat 64 (initPad base), base := base, cap := 33500
      live := AllocMap.empty }
  obtain ⟨m1, hm1⟩ := wit_add_region_w regs hlen hbaseFit hpad0 (fun r hr => Or.inr (hBnd r hr)) hm
  obtain ⟨⟨p, ⟨⟩⟩, m2, hp0, hpal, hnone, regs', hgeom, hm2⟩ :=
    mheap_run_w (fn := c0_mheap_malloc) (mem_c0Mheap_w (by simp [c0_mheap_fns]))
      (has_c0_mheap_malloc hSat (witRt, sz, ()) m1
        (fun (p, ()) m2 => p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ live p = none ∧
          ∃ regs', SameRegionsGeom (regs ++ [rNew]) regs' ∧
            (MultiHeapInv witRt regs' (live.insert p (allocCap sz.toNat)) ⋆
             region p (allocCap sz.toNat) ⋆ F) m2) _
        ⟨regs ++ [rNew], live, F, hm1, fun p m2 hres => by
          rcases hres with ⟨_, hoom, _⟩ |
              ⟨regs', cap', hgeom, hp0, hpal, _, hcapAc, _, _, _, hnone, hm2⟩
          · exfalso
            have hrM : rNew ∈ regs ++ [rNew] := List.mem_append_right _ List.mem_cons_self
            exact not_mayOom_small_empty (by omega) (hoom rNew hrM)
          · subst hcapAc; exact ⟨hp0, hpal, hnone, regs', hgeom, hm2⟩⟩)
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
  exact ⟨p, regs', m2, hp0, hpal, hpNs, hnone, hBnd', hlen', hm2⟩

public theorem wit_region_split {a : BitVec 64} {n₁ n₂ : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : n₁ + n₂ ≤ 2 ^ 64) (hm : (region a (n₁ + n₂) ⋆ R) m) :
    (region a n₁ ⋆ region (a + BitVec.ofNat 64 n₁) n₂ ⋆ R) m := by
  rw [region_split h] at hm; fperm hm

public theorem wit_region_merge {a : BitVec 64} {n₁ n₂ : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : n₁ + n₂ ≤ 2 ^ 64) (hm : (region a n₁ ⋆ region (a + BitVec.ofNat 64 n₁) n₂ ⋆ R) m) :
    (region a (n₁ + n₂) ⋆ R) m := by
  have hm' : ((region a n₁ ⋆ region (a + BitVec.ofNat 64 n₁) n₂) ⋆ R) m := by fperm hm
  rwa [← region_split h] at hm'

public theorem lkDecodeInv_of_empty_w {rt : BitVec 64} {regs : List RegionEntry} {m : Mem 64}
    (hm : (MultiHeapInv rt regs AllocMap.empty ⋆
      lkRtMetaMem rt { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0
                     , liveMpzLimbs := 0, oomDrops := 0 }) m) :
    lkDecodeModel.inv rt (LkHeapMap.empty, AllocMap.empty) bagEmpty m := by
  let rm0 : LkRtMeta :=
    { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 }
  let w : LkDecodeZoneData rt LkHeapMap.empty LkHeapMap.empty [] AllocMap.empty 0 AllocMap.empty :=
    { regs := regs, live := AllocMap.empty, rm := rm0, addrs := [], dsRest := [], dsCapBytes := 0
    , nd := List.nodup_nil, qnd := List.nodup_nil
    , disjHQ := fun _ => Or.inl rfl
    , domH := fun _ => ⟨(fun ⟨_, h⟩ => by cases h), (fun h => by cases h)⟩
    , domQ := fun _ => ⟨(fun ⟨_, h⟩ => by cases h), (fun h => by cases h)⟩
    , delLen := rfl, delLe := Nat.le_refl 0, liveObjs := rfl
    , cap0 := fun _ => ⟨rfl, rfl, rfl⟩, capPos := fun h => absurd h (Nat.lt_irrefl 0)
    , rawInLive := fun _ _ h => (by cases h)
    , popInLive := fun _ _ h => (by cases h)
    , rawDisj := fun _ _ h => (by cases h)
    , rawDisjPop := fun _ _ h => (by cases h)
    , objWf := fun _ _ h => h.elim (fun h1 => by cases h1) (fun h2 => by cases h2)
    , mpzWf := fun _ _ _ _ _ _ _ h => h.elim (fun h1 => by cases h1) (fun h2 => by cases h2)
    , liveDom := fun _ => ⟨(fun ⟨_, h⟩ => by cases h), (fun h => by
        rcases h with h | h | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, _⟩
        · cases h
        · cases h
        · exact absurd h (Nat.lt_irrefl 0)
        · cases h
        · cases h
        · exact h.elim (fun h1 => by cases h1) (fun h2 => by cases h2))⟩ }
  refine ⟨w, (fun _ h => by simp [bagEmpty] at h), (fun _ _ h => by cases h),
    (fun _ _ h => by cases h), ?_⟩
  dsimp only [LkDecodeZoneData.mem, w, rm0, lkDelStackMem, lkHeapObjsMem]
  simp only [↓reduceIte, sep_emp]; exact hm

private theorem wit_rtMeta_mem :
    ∃ mMeta, lkRtMetaMem witRt
        { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0
        , liveMpzLimbs := 0, oomDrops := 0 } mMeta ∧
      region (witRt + 1552#64) 48 mMeta := by
  let bs := bytes64 [0#64, 0#64, 0#64, 0#64, 0#64, 0#64]
  refine ⟨bs.At (witRt + 1552#64), ?_, ⟨bs, by simp [bs, bytes64_length], rfl⟩⟩
  have h := array64_6_w (witRt + 1552#64) 0#64 0#64 0#64 0#64 0#64 0#64
  unfold lkRtMetaMem; dsimp only [bs]
  simp only [BitVec.add_assoc, show (1552#64 : BitVec 64) + 8#64 = 1560#64 by decide,
    show (1552#64 : BitVec 64) + 16#64 = 1568#64 by decide,
    show (1552#64 : BitVec 64) + 24#64 = 1576#64 by decide,
    show (1552#64 : BitVec 64) + 32#64 = 1584#64 by decide,
    show (1552#64 : BitVec 64) + 40#64 = 1592#64 by decide] at h ⊢
  fperm h

private theorem wit_emptyEnv_mem (st : DecodeSt) :
    ∃ mE, LkDecodeEnvData.empty.mem st witEnv mE ∧ region witEnv 64 mE := by
  let bs := bytes64 [0#64, 0#64, 0#64, 0#64] ++ bytesOf (t := i32) [256#32, 0#32] ++
    bytes64 [0#64, 0#64, 0#64]
  have hl : bs.length = 64 := by simp [bs, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
  refine ⟨bs.At witEnv, ?_, ⟨bs, hl, rfl⟩⟩
  have h1 := array64_4_w witEnv 0#64 0#64 0#64 0#64
  have h2 := i32_pair_w (witEnv + 32#64) 256#32 0#32
  have h3 := array64_3_w (witEnv + 40#64) 0#64 0#64 0#64
  have s23 := at_append_sep_w (n1 := 8) (n2 := 24)
    (by simp [bytesOf_length, Ty.bytes, Ty.size]) (by simp [bytes64_length]) (by decide)
    (by decide) h2 h3
  have s123 := at_append_sep_w (n1 := 32) (n2 := 32) (by simp [bytes64_length])
    (by simp [bytesOf_length, bytes64_length, Ty.bytes, Ty.size]) (by decide) rfl h1 s23
  rw [← List.append_assoc] at s123
  refine LkDecodeEnvData.empty_mem st ?_
  unfold lkEnvFullMem lkEnvStructMem; dsimp only [bs]
  simp only [BitVec.add_assoc, show (32#64 : BitVec 64) + 4#64 = 36#64 by decide,
    show (40#64 : BitVec 64) + 8#64 = 48#64 by decide,
    show (40#64 : BitVec 64) + 16#64 = 56#64 by decide] at s123 ⊢
  fperm s123

private theorem wit_ctx_mem :
    ∃ mC, lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 mC ∧ region witCtx 40 mC := by
  let bs := bytes64 [witSt, 0#64, 100#64, 100#64] ++ bytesOf (t := i32) [0#32, 0#32]
  have hl : bs.length = 40 := by simp [bs, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
  refine ⟨bs.At witCtx, ?_, ⟨bs, hl, rfl⟩⟩
  have h1 := array64_4_w witCtx witSt 0#64 100#64 100#64
  have h2 := i32_pair_w (witCtx + 32#64) 0#32 0#32
  have s := at_append_sep_w (n1 := 32) (n2 := 8) (by simp [bytes64_length])
    (by simp [bytesOf_length, Ty.bytes, Ty.size]) (by decide) rfl h1 h2
  rw [show witCtx + 32#64 + 4#64 = witCtx + 36#64 by decide] at s
  unfold lkSfCtxMem; dsimp only [bs]; fperm s

private theorem wit_err_mem :
    ∃ mErr, cell (t := i32) witErr 0#32 mErr ∧ region witErr 4 mErr := by
  let bs := scalarToBytes i32 0#32
  have hl : bs.length = 4 := scalarToBytes_length i32 0#32
  refine ⟨bs.At witErr, ?_, ⟨bs, hl, rfl⟩⟩
  exact rfl

/-! ## 3. Concrete OOM Runtime (`mOom`) & Concrete 8-Region `False : Prop` Runtime (`mInd`) -/

public theorem wit_oom_mem_exists :
    ∃ (mOom : Mem 64) (Rsl : Mem 64 → Prop),
      (MultiHeapInv witRt [] AllocMap.empty ⋆
       lkRtMetaMem witRt
         { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0
         , liveMpzLimbs := 0, oomDrops := 0 } ⋆
       LkDecodeEnvData.empty.mem (LkHeapMap.empty, AllocMap.empty) witEnv ⋆
       lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
       region witSt 216 ⋆ cell (t := i32) witErr 0#32 ⋆ Rsl) mOom := by
  let slab0 : Mem 64 := (List.replicate 0x20000 0).At 0#64
  have h0 : region 0#64 0x20000 slab0 := ⟨List.replicate 0x20000 0, List.length_replicate, rfl⟩
  rw [show (0x20000 : Nat) = 0x10000 + (1552 + (48 + (448 + (64 + (192 + (40 + (216 + (216 +
      (296 + (4 + 62460)))))))))) from rfl] at h0
  rw [region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide)] at h0
  have a1 : (0#64 : BitVec 64) + BitVec.ofNat 64 0x10000 = witRt := by decide
  have a2 : witRt + BitVec.ofNat 64 1552 + BitVec.ofNat 64 48 + BitVec.ofNat 64 448 = witEnv := by
    decide
  have a3 : witEnv + BitVec.ofNat 64 64 + BitVec.ofNat 64 192 = witCtx := by decide
  have a4 : witCtx + BitVec.ofNat 64 40 + BitVec.ofNat 64 216 = witSt := by decide
  have a5 : witSt + BitVec.ofNat 64 216 + BitVec.ofNat 64 296 = witErr := by decide
  rw [a1, a2, a3, a4, a5] at h0
  let Rsl : Mem 64 → Prop :=
    region 0#64 0x10000 ⋆ region (witRt + 1552#64 + 48#64) 448 ⋆ region (witEnv + 64#64) 192 ⋆
    region (witCtx + 40#64) 216 ⋆ region (witSt + 216#64) 296 ⋆ region (witErr + 4#64) 62460
  have hInit : (mheapSlot witRt ⋆
      (region (witRt + 1552#64) 48 ⋆ region witEnv 64 ⋆ region witCtx 40 ⋆
       region witSt 216 ⋆ region witErr 4 ⋆ Rsl)) slab0 := by
    dsimp only [Rsl]; sep_frame h0; exact fun _ => region_to_mheapSlot_w witRt
  have hSat := c0MultiHeapEnv_sat.right
  obtain ⟨_, m1, hm1⟩ := mheap_run_w (fn := c0_mheap_init)
    (mem_c0Mheap_w (by simp [c0_mheap_fns]))
    (has_c0_mheap_init hSat (witRt, ()) slab0
      (fun () m1 => (MultiHeapInv witRt [] AllocMap.empty ⋆
        (region (witRt + 1552#64) 48 ⋆ region witEnv 64 ⋆ region witCtx 40 ⋆
         region witSt 216 ⋆ region witErr 4 ⋆ Rsl)) m1) _
      ⟨_, hInit, fun _ h => h⟩)
  obtain ⟨mMeta, hMeta, hMetaR⟩ := wit_rtMeta_mem
  obtain ⟨mE, hE, hER⟩ := wit_emptyEnv_mem (LkHeapMap.empty, AllocMap.empty)
  obtain ⟨mC, hC, hCR⟩ := wit_ctx_mem
  obtain ⟨mErr, hErr, hErrR⟩ := wit_err_mem
  obtain ⟨m2, hm2⟩ := region_replace_w (by fperm hm1) mMeta hMeta hMetaR
  obtain ⟨m3, hm3⟩ := region_replace_w (by fperm hm2) mE hE hER
  obtain ⟨m4, hm4⟩ := region_replace_w (by fperm hm3) mC hC hCR
  obtain ⟨m5, hm5⟩ := region_replace_w (by fperm hm4) mErr hErr hErrR
  exact ⟨m5, Rsl, by fperm hm5⟩

/-! ### Concrete `LkHeapObj` definitions for `witFalseIndDecl` (`False : Prop`) + `pBadObj` -/

private def witStrObj : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 0#16, other := 0#8, tag := BitVec.ofNat 8 lkTagString }
    pay := .string 6 6 5 [70, 97, 108, 115, 101, 0], cap := 48 }

private def witNmObj (pStr : BitVec 64) : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 32#16, other := 2#8, tag := 1#8 }
    pay := .ctor [1#64, pStr] (scalarToBytes i64 witIndName.hash), cap := 32 }

private def witSort0Obj : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 24#16, other := 1#8, tag := 3#8 }
    pay := .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data), cap := 32 }

private def witIndTyObj (pNm pSort : BitVec 64) : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 37#16, other := 3#8, tag := 0#8 }
    pay := .ctor [pNm, pSort, 1#64] [0, 0, 0, 0, 0], cap := 48 }

private def witTysConsObj (pIndTy : BitVec 64) : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 24#16, other := 2#8, tag := 1#8 }
    pay := .ctor [pIndTy, 1#64] [], cap := 32 }

private def witDeclObj (pTysCons : BitVec 64) : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 33#16, other := 3#8, tag := 6#8 }
    pay := .ctor [1#64, 1#64, pTysCons] [0], cap := 48 }

private theorem wit_obj_mems (pStr pNm pSort pIndTy pTysCons pDecl pBad : BitVec 64) :
    (∃ m0, witStrObj.atPtr pStr m0 ∧ region pStr 48 m0) ∧
    (∃ m1, (witNmObj pStr).atPtr pNm m1 ∧ region pNm 32 m1) ∧
    (∃ m2, witSort0Obj.atPtr pSort m2 ∧ region pSort 32 m2) ∧
    (∃ m3, (witIndTyObj pNm pSort).atPtr pIndTy m3 ∧ region pIndTy 48 m3) ∧
    (∃ m4, (witTysConsObj pIndTy).atPtr pTysCons m4 ∧ region pTysCons 32 m4) ∧
    (∃ m5, (witDeclObj pTysCons).atPtr pDecl m5 ∧ region pDecl 48 m5) ∧
    (∃ m6, witSort0Obj.atPtr pBad m6 ∧ region pBad 32 m6) := by
  have hscNm : (scalarToBytes i64 witIndName.hash).length = 8 := scalarToBytes_length i64 _
  have hscSort : (scalarToBytes i64 (LkExpr.sort .zero).data).length = 8 :=
    scalarToBytes_length i64 _
  have mkSort : ∀ p : BitVec 64, ∃ mE, witSort0Obj.atPtr p mE ∧ region p 32 mE := fun p => by
    let bs : List UInt8 :=
      bytes64 [witSort0Obj.hdr.toWord, 1#64] ++ scalarToBytes i64 (LkExpr.sort .zero).data ++
      List.replicate 8 0
    refine ⟨bs.At p, ?_, ⟨bs, by simp [bs, bytes64_length, hscSort], rfl⟩⟩
    have h1 := array64_2_w p witSort0Obj.hdr.toWord 1#64
    have h2 : bytes (p + 16#64) (scalarToBytes i64 (LkExpr.sort .zero).data)
        ((scalarToBytes i64 (LkExpr.sort .zero).data).At (p + 16#64)) := rfl
    have h3 : region (p + 24#64) 8 ((List.replicate 8 0).At (p + 24#64)) :=
      ⟨List.replicate 8 0, List.length_replicate, rfl⟩
    have s2 := at_append_sep_w (n1 := 8) (n2 := 8) hscSort List.length_replicate (by decide)
      (by rw [BitVec.add_assoc]; rfl) h2 h3
    have s1 := at_append_sep_w (n1 := 16) (n2 := 16) (by simp [bytes64_length])
      (by simp [hscSort]) (by decide) rfl h1 s2
    unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [witSort0Obj, bs] at s1 ⊢
    change (cell64 p _ ⋆ _) _
    simp only [array64_cons, array64_nil, sep_emp, List.length_cons, List.length_nil, hscSort,
      show (32 : Nat) - (8 + (0 + 1) * 8 + 8) = 8 from rfl, List.append_assoc]
    fperm s1
  refine ⟨?_, ?_, mkSort pSort, ?_, ?_, ?_, mkSort pBad⟩
  · -- `witStrObj` ("False")
    let bs : List UInt8 :=
      bytes64 [witStrObj.hdr.toWord, 6#64, 6#64, 5#64] ++
      [70, 97, 108, 115, 101, 0] ++ List.replicate 10 0
    refine ⟨bs.At pStr, ?_, ⟨bs, by simp [bs, bytes64_length], rfl⟩⟩
    have h1 := array64_4_w pStr witStrObj.hdr.toWord 6#64 6#64 5#64
    have h2 : bytes (pStr + 32#64) [70, 97, 108, 115, 101, 0]
        (([70, 97, 108, 115, 101, 0] : List UInt8).At (pStr + 32#64)) := rfl
    have h3 : region (pStr + 38#64) 10 ((List.replicate 10 0).At (pStr + 38#64)) :=
      ⟨List.replicate 10 0, List.length_replicate, rfl⟩
    have s2 := at_append_sep_w (n1 := 6) (n2 := 10) rfl List.length_replicate (by decide)
      (by rw [BitVec.add_assoc]; rfl) h2 h3
    have s1 := at_append_sep_w (n1 := 32) (n2 := 16) (by simp [bytes64_length]) (by simp)
      (by decide) rfl h1 s2
    unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [witStrObj, bs] at s1 ⊢
    change (cell64 pStr _ ⋆ _) _; simp only [List.append_assoc]; fperm s1
  · -- `witNmObj`
    let bs : List UInt8 :=
      bytes64 [(witNmObj pStr).hdr.toWord, 1#64, pStr] ++ scalarToBytes i64 witIndName.hash
    refine ⟨bs.At pNm, ?_, ⟨bs, by simp [bs, bytes64_length, hscNm], rfl⟩⟩
    have h1 := array64_3_w pNm (witNmObj pStr).hdr.toWord 1#64 pStr
    have h2 : bytes (pNm + 24#64) (scalarToBytes i64 witIndName.hash)
        ((scalarToBytes i64 witIndName.hash).At (pNm + 24#64)) := rfl
    have s1 := at_append_sep_w (n1 := 24) (n2 := 8) (by simp [bytes64_length]) hscNm
      (by decide) rfl h1 h2
    unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [witNmObj, bs] at s1 ⊢
    change (cell64 pNm _ ⋆ _) _
    simp only [array64_cons, array64_nil, sep_emp, List.length_cons, List.length_nil, hscNm,
      show (32 : Nat) - (8 + (0 + 1 + 1) * 8 + 8) = 0 from rfl, region_zero,
      show pNm + 8#64 + 8 = pNm + 16#64 by rw [BitVec.add_assoc]; rfl]
    fperm s1
  · -- `witIndTyObj`
    let bs : List UInt8 :=
      bytes64 [(witIndTyObj pNm pSort).hdr.toWord, pNm, pSort, 1#64] ++
      [0, 0, 0, 0, 0] ++ List.replicate 11 0
    refine ⟨bs.At pIndTy, ?_, ⟨bs, by simp [bs, bytes64_length], rfl⟩⟩
    have h1 := array64_4_w pIndTy (witIndTyObj pNm pSort).hdr.toWord pNm pSort 1#64
    have h2 : bytes (pIndTy + 32#64) [0, 0, 0, 0, 0]
        (([0, 0, 0, 0, 0] : List UInt8).At (pIndTy + 32#64)) := rfl
    have h3 : region (pIndTy + 37#64) 11 ((List.replicate 11 0).At (pIndTy + 37#64)) :=
      ⟨List.replicate 11 0, List.length_replicate, rfl⟩
    have s2 := at_append_sep_w (n1 := 5) (n2 := 11) rfl List.length_replicate (by decide)
      (by rw [BitVec.add_assoc]; rfl) h2 h3
    have s1 := at_append_sep_w (n1 := 32) (n2 := 16) (by simp [bytes64_length]) (by simp)
      (by decide) rfl h1 s2
    unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [witIndTyObj, bs] at s1 ⊢
    change (cell64 pIndTy _ ⋆ _) _
    simp only [array64_cons, array64_nil, sep_emp, List.length_cons, List.length_nil,
      List.append_assoc, show (48 : Nat) - (8 + (0 + 1 + 1 + 1) * 8 + 5) = 11 from rfl,
      show pIndTy + 8#64 + 8 = pIndTy + 16#64 by rw [BitVec.add_assoc]; rfl,
      show pIndTy + 16#64 + 8 = pIndTy + 24#64 by rw [BitVec.add_assoc]; rfl]
    fperm s1
  · -- `witTysConsObj`
    let bs : List UInt8 :=
      bytes64 [(witTysConsObj pIndTy).hdr.toWord, pIndTy, 1#64] ++ List.replicate 8 0
    refine ⟨bs.At pTysCons, ?_, ⟨bs, by simp [bs, bytes64_length], rfl⟩⟩
    have h1 := array64_3_w pTysCons (witTysConsObj pIndTy).hdr.toWord pIndTy 1#64
    have h2 : region (pTysCons + 24#64) 8 ((List.replicate 8 0).At (pTysCons + 24#64)) :=
      ⟨List.replicate 8 0, List.length_replicate, rfl⟩
    have s1 := at_append_sep_w (n1 := 24) (n2 := 8) (by simp [bytes64_length])
      List.length_replicate (by decide) rfl h1 h2
    unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [witTysConsObj, bs] at s1 ⊢
    change (cell64 pTysCons _ ⋆ _) _
    simp only [array64_cons, array64_nil, sep_emp, List.length_cons, List.length_nil,
      bytes_nil, show (32 : Nat) - (8 + (0 + 1 + 1) * 8 + 0) = 8 from rfl,
      show pTysCons + 8#64 + 8 = pTysCons + 16#64 by rw [BitVec.add_assoc]; rfl]
    fperm s1
  · -- `witDeclObj`
    let bs : List UInt8 :=
      bytes64 [(witDeclObj pTysCons).hdr.toWord, 1#64, 1#64, pTysCons] ++ [0] ++ List.replicate 15 0
    refine ⟨bs.At pDecl, ?_, ⟨bs, by simp [bs, bytes64_length], rfl⟩⟩
    have h1 := array64_4_w pDecl (witDeclObj pTysCons).hdr.toWord 1#64 1#64 pTysCons
    have h2 : bytes (pDecl + 32#64) [0] (([0] : List UInt8).At (pDecl + 32#64)) := rfl
    have h3 : region (pDecl + 33#64) 15 ((List.replicate 15 0).At (pDecl + 33#64)) :=
      ⟨List.replicate 15 0, List.length_replicate, rfl⟩
    have s2 := at_append_sep_w (n1 := 1) (n2 := 15) rfl List.length_replicate (by decide)
      (by rw [BitVec.add_assoc]; rfl) h2 h3
    have s1 := at_append_sep_w (n1 := 32) (n2 := 16) (by simp [bytes64_length]) (by simp)
      (by decide) rfl h1 s2
    unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [witDeclObj, bs] at s1 ⊢
    change (cell64 pDecl _ ⋆ _) _
    simp only [array64_cons, array64_nil, sep_emp, List.length_cons, List.length_nil,
      List.append_assoc, show (48 : Nat) - (8 + (0 + 1 + 1 + 1) * 8 + 1) = 15 from rfl,
      show pDecl + 8#64 + 8 = pDecl + 16#64 by rw [BitVec.add_assoc]; rfl,
      show pDecl + 16#64 + 8 = pDecl + 24#64 by rw [BitVec.add_assoc]; rfl]
    fperm s1

/-- Concrete `8`-region `c0MultiHeapMod` allocation & byte-write helper for `wit_ind_mem_exists`. -/
private theorem wit_ind_alloc7_exists :
    ∃ (pStr pNm pSort pIndTy pTys pDecl pBad : BitVec 64)
      (r7 : List RegionEntry) (m20 : Mem 64) (Rsl : Mem 64 → Prop),
      pStr ≠ 0#64 ∧ pStr.toNat % 16 = 0 ∧ isTaggedScalar pStr = false ∧
      pNm ≠ 0#64 ∧ pNm.toNat % 16 = 0 ∧ isTaggedScalar pNm = false ∧
      pSort ≠ 0#64 ∧ pSort.toNat % 16 = 0 ∧ isTaggedScalar pSort = false ∧
      pIndTy ≠ 0#64 ∧ pIndTy.toNat % 16 = 0 ∧ isTaggedScalar pIndTy = false ∧
      pTys ≠ 0#64 ∧ pTys.toNat % 16 = 0 ∧ isTaggedScalar pTys = false ∧
      pDecl ≠ 0#64 ∧ pDecl.toNat % 16 = 0 ∧ isTaggedScalar pDecl = false ∧
      pBad ≠ 0#64 ∧ pBad.toNat % 16 = 0 ∧ isTaggedScalar pBad = false ∧
      pNm ≠ pStr ∧ pSort ≠ pStr ∧ pSort ≠ pNm ∧
      pIndTy ≠ pStr ∧ pIndTy ≠ pNm ∧ pIndTy ≠ pSort ∧
      pTys ≠ pStr ∧ pTys ≠ pNm ∧ pTys ≠ pSort ∧ pTys ≠ pIndTy ∧
      pDecl ≠ pStr ∧ pDecl ≠ pNm ∧ pDecl ≠ pSort ∧ pDecl ≠ pIndTy ∧ pDecl ≠ pTys ∧
      pBad ≠ pStr ∧ pBad ≠ pNm ∧ pBad ≠ pSort ∧ pBad ≠ pIndTy ∧ pBad ≠ pTys ∧ pBad ≠ pDecl ∧
      let H : LkHeapMap :=
        ((((((LkHeapMap.empty.insert pStr witStrObj).insert pNm (witNmObj pStr)).insert
          pSort witSort0Obj).insert pIndTy (witIndTyObj pNm pSort)).insert
          pTys (witTysConsObj pIndTy)).insert pDecl (witDeclObj pTys)).insert pBad witSort0Obj
      let stInd : DecodeSt := (H, AllocMap.empty)
      let rm7 : LkRtMeta :=
        { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 7
        , liveMpzLimbs := 0, oomDrops := 0 }
      let regs8 : List RegionEntry :=
        r7 ++ [{ h := 0x90000#64 + BitVec.ofNat 64 (initPad 0x90000#64)
               , base := 0x90000#64, cap := 33500, live := AllocMap.empty }]
      let live7 : AllocMap :=
        ((((((AllocMap.empty.insert pStr 48).insert pNm 32).insert pSort 32).insert
          pIndTy 48).insert pTys 32).insert pDecl 48).insert pBad 32
      (cell (t := i32) witErr 0#32 ⋆ lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
       LkDecodeEnvData.empty.mem stInd witEnv ⋆ lkRtMetaMem witRt rm7 ⋆
       witSort0Obj.atPtr pBad ⋆ (witDeclObj pTys).atPtr pDecl ⋆
       (witTysConsObj pIndTy).atPtr pTys ⋆ (witIndTyObj pNm pSort).atPtr pIndTy ⋆
       witSort0Obj.atPtr pSort ⋆ (witNmObj pStr).atPtr pNm ⋆ witStrObj.atPtr pStr ⋆
       MultiHeapInv witRt regs8 live7 ⋆ region witSt 216 ⋆ Rsl) m20 := by
  -- Start with a `0xA0000`-byte concrete zeroed slab holding `witRt`, `witEnv`, `witCtx`, `witSt`,
  -- `witErr`, AND `8` disjoint `33500`-B regions at `0x20000, 0x30000, ..., 0x90000`!
  let slab0 : Mem 64 := (List.replicate 0xA0000 0).At 0#64
  have h0 : region 0#64 0xA0000 slab0 := ⟨List.replicate 0xA0000 0, List.length_replicate, rfl⟩
  rw [show (0xA0000 : Nat) = 0x10000 + (1552 + (48 + (448 + (64 + (192 + (40 + (216 + (216 +
      (296 + (4 + (62460 + (33500 + (32036 + (33500 + (32036 + (33500 + (32036 + (33500 +
      (32036 + (33500 + (32036 + (33500 + (32036 + (33500 + (32036 + (33500 +
      32036)))))))))))))))))))))))))) from rfl] at h0
  rw [region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide)] at h0
  have a1 : (0#64 : BitVec 64) + BitVec.ofNat 64 0x10000 = witRt := by decide
  have a2 : witRt + BitVec.ofNat 64 1552 + BitVec.ofNat 64 48 + BitVec.ofNat 64 448 = witEnv := by
    decide
  have a3 : witEnv + BitVec.ofNat 64 64 + BitVec.ofNat 64 192 = witCtx := by decide
  have a4 : witCtx + BitVec.ofNat 64 40 + BitVec.ofNat 64 216 = witSt := by decide
  have a5 : witSt + BitVec.ofNat 64 216 + BitVec.ofNat 64 296 = witErr := by decide
  have a6 : witErr + BitVec.ofNat 64 4 + BitVec.ofNat 64 62460 = 0x20000#64 := by decide
  have a7 : 0x20000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x30000#64 := by decide
  have a8 : 0x30000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x40000#64 := by decide
  have a9 : 0x40000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x50000#64 := by decide
  have a10 : 0x50000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x60000#64 := by decide
  have a11 : 0x60000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x70000#64 := by decide
  have a12 : 0x70000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x80000#64 := by decide
  have a13 : 0x80000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x90000#64 := by decide
  rw [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] at h0
  let Rsl : Mem 64 → Prop :=
    region 0#64 0x10000 ⋆ region (witRt + 1552#64 + 48#64) 448 ⋆ region (witEnv + 64#64) 192 ⋆
    region (witCtx + 40#64) 216 ⋆ region (witSt + 216#64) 296 ⋆ region (witErr + 4#64) 62460 ⋆
    region (0x20000#64 + 33500#64) 32036 ⋆ region (0x30000#64 + 33500#64) 32036 ⋆
    region (0x40000#64 + 33500#64) 32036 ⋆ region (0x50000#64 + 33500#64) 32036 ⋆
    region (0x60000#64 + 33500#64) 32036 ⋆ region (0x70000#64 + 33500#64) 32036 ⋆
    region (0x80000#64 + 33500#64) 32036 ⋆ region (0x90000#64 + 33500#64) 32036
  let Fstat : Mem 64 → Prop :=
    region (witRt + 1552#64) 48 ⋆ region witEnv 64 ⋆ region witCtx 40 ⋆
    region witSt 216 ⋆ region witErr 4 ⋆ Rsl
  have hInit : (mheapSlot witRt ⋆
      (Fstat ⋆ region 0x20000#64 33500 ⋆ region 0x30000#64 33500 ⋆ region 0x40000#64 33500 ⋆
       region 0x50000#64 33500 ⋆ region 0x60000#64 33500 ⋆ region 0x70000#64 33500 ⋆
       region 0x80000#64 33500 ⋆ region 0x90000#64 33500)) slab0 := by
    dsimp only [Fstat, Rsl]; sep_frame h0; exact fun _ => region_to_mheapSlot_w witRt
  have hSat := c0MultiHeapEnv_sat.right
  obtain ⟨_, m1, hm1⟩ := mheap_run_w (fn := c0_mheap_init)
    (mem_c0Mheap_w (by simp [c0_mheap_fns]))
    (has_c0_mheap_init hSat (witRt, ()) slab0
      (fun () m1 => (MultiHeapInv witRt [] AllocMap.empty ⋆
        (Fstat ⋆ region 0x20000#64 33500 ⋆ region 0x30000#64 33500 ⋆ region 0x40000#64 33500 ⋆
         region 0x50000#64 33500 ⋆ region 0x60000#64 33500 ⋆ region 0x70000#64 33500 ⋆
         region 0x80000#64 33500 ⋆ region 0x90000#64 33500)) m1) _
      ⟨_, hInit, fun _ h => h⟩)
  -- Allocate the `7` objects directly with `wit_add_and_alloc_w` + region #8!
  have hac48 : allocCap (48#64 : BitVec 64).toNat = 48 := by decide
  have hac32 : allocCap (32#64 : BitVec 64).toNat = 32 := by decide
  obtain ⟨pStr, r1, m2, hS0, hSal, hSns, _, hB1, hRl1, hm2⟩ :=
    wit_add_and_alloc_w [] (base := 0x20000#64) (sz := 48#64)
      (F := Fstat ⋆ region 0x30000#64 33500 ⋆ region 0x40000#64 33500 ⋆ region 0x50000#64 33500 ⋆
        region 0x60000#64 33500 ⋆ region 0x70000#64 33500 ⋆ region 0x80000#64 33500 ⋆
        region 0x90000#64 33500)
      (by decide) (by decide) (by decide) (fun _ h => by cases h) (by decide) (by decide)
      (by fperm hm1)
  rw [hac48] at hm2
  obtain ⟨pNm, r2, m3, hN0, hNal, hNns, hNnone, hB2, hRl2, hm3⟩ :=
    wit_add_and_alloc_w r1 (base := 0x30000#64) (sz := 32#64)
      (F := region pStr 48 ⋆ Fstat ⋆ region 0x40000#64 33500 ⋆ region 0x50000#64 33500 ⋆
        region 0x60000#64 33500 ⋆ region 0x70000#64 33500 ⋆ region 0x80000#64 33500 ⋆
        region 0x90000#64 33500)
      (by rw [hRl1]; decide) (by decide) (by decide)
      (fun r hr => Nat.le_trans (hB1 r hr) (by decide)) (by decide) (by decide) (by fperm hm2)
  rw [hac32] at hm3
  obtain ⟨pSort, r3, m4, hE0, hEal, hEns, hEnone, hB3, hRl3, hm4⟩ :=
    wit_add_and_alloc_w r2 (base := 0x40000#64) (sz := 32#64)
      (F := region pNm 32 ⋆ region pStr 48 ⋆ Fstat ⋆ region 0x50000#64 33500 ⋆
        region 0x60000#64 33500 ⋆ region 0x70000#64 33500 ⋆ region 0x80000#64 33500 ⋆
        region 0x90000#64 33500)
      (by rw [hRl2, hRl1]; decide) (by decide) (by decide)
      (fun r hr => Nat.le_trans (hB2 r hr) (by decide)) (by decide) (by decide) (by fperm hm3)
  rw [hac32] at hm4
  obtain ⟨pIndTy, r4, m5, hT0, hTal, hTns, hTnone, hB4, hRl4, hm5⟩ :=
    wit_add_and_alloc_w r3 (base := 0x50000#64) (sz := 48#64)
      (F := region pSort 32 ⋆ region pNm 32 ⋆ region pStr 48 ⋆ Fstat ⋆
        region 0x60000#64 33500 ⋆ region 0x70000#64 33500 ⋆ region 0x80000#64 33500 ⋆
        region 0x90000#64 33500)
      (by rw [hRl3, hRl2, hRl1]; decide) (by decide) (by decide)
      (fun r hr => Nat.le_trans (hB3 r hr) (by decide)) (by decide) (by decide) (by fperm hm4)
  rw [hac48] at hm5
  obtain ⟨pTys, r5, m6, hL0, hLal, hLns, hLnone, hB5, hRl5, hm6⟩ :=
    wit_add_and_alloc_w r4 (base := 0x60000#64) (sz := 32#64)
      (F := region pIndTy 48 ⋆ region pSort 32 ⋆ region pNm 32 ⋆ region pStr 48 ⋆ Fstat ⋆
        region 0x70000#64 33500 ⋆ region 0x80000#64 33500 ⋆ region 0x90000#64 33500)
      (by rw [hRl4, hRl3, hRl2, hRl1]; decide) (by decide) (by decide)
      (fun r hr => Nat.le_trans (hB4 r hr) (by decide)) (by decide) (by decide) (by fperm hm5)
  rw [hac32] at hm6
  obtain ⟨pDecl, r6, m7, hD0, hDal, hDns, hDnone, hB6, hRl6, hm7⟩ :=
    wit_add_and_alloc_w r5 (base := 0x70000#64) (sz := 48#64)
      (F := region pTys 32 ⋆ region pIndTy 48 ⋆ region pSort 32 ⋆ region pNm 32 ⋆
        region pStr 48 ⋆ Fstat ⋆ region 0x80000#64 33500 ⋆ region 0x90000#64 33500)
      (by rw [hRl5, hRl4, hRl3, hRl2, hRl1]; decide) (by decide) (by decide)
      (fun r hr => Nat.le_trans (hB5 r hr) (by decide)) (by decide) (by decide) (by fperm hm6)
  rw [hac48] at hm7
  obtain ⟨pBad, r7, m8, hB0, hBal, hBns, hBnone, hB7, hRl7, hm8⟩ :=
    wit_add_and_alloc_w r6 (base := 0x80000#64) (sz := 32#64)
      (F := region pDecl 48 ⋆ region pTys 32 ⋆ region pIndTy 48 ⋆ region pSort 32 ⋆
        region pNm 32 ⋆ region pStr 48 ⋆ Fstat ⋆ region 0x90000#64 33500)
      (by rw [hRl6, hRl5, hRl4, hRl3, hRl2, hRl1]; decide) (by decide) (by decide)
      (fun r hr => Nat.le_trans (hB6 r hr) (by decide)) (by decide) (by decide) (by fperm hm7)
  rw [hac32] at hm8
  -- Add the 8th fresh empty `33500`-B region at `0x90000#64`!
  obtain ⟨m9, hm9⟩ := wit_add_region_w r7 (base := 0x90000#64)
    (F := region pBad 32 ⋆ region pDecl 48 ⋆ region pTys 32 ⋆ region pIndTy 48 ⋆
      region pSort 32 ⋆ region pNm 32 ⋆ region pStr 48 ⋆ Fstat)
    (by rw [hRl7, hRl6, hRl5, hRl4, hRl3, hRl2, hRl1]; decide) (by decide) (by decide)
    (fun r hr => Or.inr (Nat.le_trans (hB7 r hr) (by decide))) (by fperm hm8)
  -- Pairwise distinctness of all 7 allocated pointers!
  have hNS : pNm ≠ pStr := fun h => by subst h; simp [AllocMap.insert] at hNnone
  have hES : pSort ≠ pStr := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hNS] at hEnone
  have hEN : pSort ≠ pNm := fun h => by subst h; simp [AllocMap.insert] at hEnone
  have hTS : pIndTy ≠ pStr := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hNS, Ne.symm hES] at hTnone
  have hTN : pIndTy ≠ pNm := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hEN] at hTnone
  have hTE : pIndTy ≠ pSort := fun h => by subst h; simp [AllocMap.insert] at hTnone
  have hLS : pTys ≠ pStr := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hNS, Ne.symm hES, Ne.symm hTS] at hLnone
  have hLN : pTys ≠ pNm := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hEN, Ne.symm hTN] at hLnone
  have hLE : pTys ≠ pSort := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hTE] at hLnone
  have hLT : pTys ≠ pIndTy := fun h => by subst h; simp [AllocMap.insert] at hLnone
  have hDS : pDecl ≠ pStr := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hNS, Ne.symm hES, Ne.symm hTS, Ne.symm hLS] at hDnone
  have hDN : pDecl ≠ pNm := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hEN, Ne.symm hTN, Ne.symm hLN] at hDnone
  have hDE : pDecl ≠ pSort := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hTE, Ne.symm hLE] at hDnone
  have hDT : pDecl ≠ pIndTy := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hLT] at hDnone
  have hDL : pDecl ≠ pTys := fun h => by subst h; simp [AllocMap.insert] at hDnone
  have hBS : pBad ≠ pStr := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hNS, Ne.symm hES, Ne.symm hTS, Ne.symm hLS,
      Ne.symm hDS] at hBnone
  have hBN : pBad ≠ pNm := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hEN, Ne.symm hTN, Ne.symm hLN, Ne.symm hDN] at hBnone
  have hBE : pBad ≠ pSort := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hTE, Ne.symm hLE, Ne.symm hDE] at hBnone
  have hBT : pBad ≠ pIndTy := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hLT, Ne.symm hDT] at hBnone
  have hBL : pBad ≠ pTys := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hDL] at hBnone
  have hBD : pBad ≠ pDecl := fun h => by subst h; simp [AllocMap.insert] at hBnone
  -- Populate all 7 concrete `LkHeapObj`s + `lkRtMetaMem (liveObjs := 7)` + `env`/`ctx`/`err`!
  obtain ⟨⟨mS, hSm, hSr⟩, ⟨mN, hNm, hNr⟩, ⟨mE, hEm, hEr⟩, ⟨mT, hTm, hTr⟩,
    ⟨mL, hLm, hLr⟩, ⟨mD, hDm, hDr⟩, ⟨mB, hBm, hBr⟩⟩ :=
    wit_obj_mems pStr pNm pSort pIndTy pTys pDecl pBad
  let rm7 : LkRtMeta :=
    { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 7, liveMpzLimbs := 0, oomDrops := 0 }
  have hMeta7 : ∃ mM, lkRtMetaMem witRt rm7 mM ∧ region (witRt + 1552#64) 48 mM := by
    let bs := bytes64 [0#64, 0#64, 0#64, 7#64, 0#64, 0#64]
    refine ⟨bs.At (witRt + 1552#64), ?_, ⟨bs, by simp [bs, bytes64_length], rfl⟩⟩
    have h := array64_6_w (witRt + 1552#64) 0#64 0#64 0#64 7#64 0#64 0#64
    unfold lkRtMetaMem; dsimp only [rm7, bs]
    simp only [BitVec.add_assoc, show (1552#64 : BitVec 64) + 8#64 = 1560#64 by decide,
      show (1552#64 : BitVec 64) + 16#64 = 1568#64 by decide,
      show (1552#64 : BitVec 64) + 24#64 = 1576#64 by decide,
      show (1552#64 : BitVec 64) + 32#64 = 1584#64 by decide,
      show (1552#64 : BitVec 64) + 40#64 = 1592#64 by decide] at h ⊢
    fperm h
  let H : LkHeapMap :=
    ((((((LkHeapMap.empty.insert pStr witStrObj).insert pNm (witNmObj pStr)).insert
      pSort witSort0Obj).insert pIndTy (witIndTyObj pNm pSort)).insert
      pTys (witTysConsObj pIndTy)).insert pDecl (witDeclObj pTys)).insert pBad witSort0Obj
  let stInd : DecodeSt := (H, AllocMap.empty)
  obtain ⟨mM, hMm, hMr⟩ := hMeta7
  obtain ⟨mEnv, hEnvm, hEnvr⟩ := wit_emptyEnv_mem stInd
  obtain ⟨mCtx, hCtxm, hCtxr⟩ := wit_ctx_mem
  obtain ⟨mErr, hErrm, hErrr⟩ := wit_err_mem
  dsimp only [Fstat] at hm9
  obtain ⟨m10, hm10⟩ := region_replace_w (by fperm hm9) mS hSm hSr
  obtain ⟨m11, hm11⟩ := region_replace_w (by fperm hm10) mN hNm hNr
  obtain ⟨m12, hm12⟩ := region_replace_w (by fperm hm11) mE hEm hEr
  obtain ⟨m13, hm13⟩ := region_replace_w (by fperm hm12) mT hTm hTr
  obtain ⟨m14, hm14⟩ := region_replace_w (by fperm hm13) mL hLm hLr
  obtain ⟨m15, hm15⟩ := region_replace_w (by fperm hm14) mD hDm hDr
  obtain ⟨m16, hm16⟩ := region_replace_w (by fperm hm15) mB hBm hBr
  obtain ⟨m17, hm17⟩ := region_replace_w (by fperm hm16) mM hMm hMr
  obtain ⟨m18, hm18⟩ := region_replace_w (by fperm hm17) mEnv hEnvm hEnvr
  obtain ⟨m19, hm19⟩ := region_replace_w (by fperm hm18) mCtx hCtxm hCtxr
  obtain ⟨m20, hm20⟩ := region_replace_w (by fperm hm19) mErr hErrm hErrr
  exact ⟨pStr, pNm, pSort, pIndTy, pTys, pDecl, pBad, r7, m20, Rsl,
    hS0, hSal, hSns, hN0, hNal, hNns, hE0, hEal, hEns, hT0, hTal, hTns,
    hL0, hLal, hLns, hD0, hDal, hDns, hB0, hBal, hBns,
    hNS, hES, hEN, hTS, hTN, hTE, hLS, hLN, hLE, hLT, hDS, hDN, hDE, hDT, hDL,
    hBS, hBN, hBE, hBT, hBL, hBD, by dsimp only; fperm hm20⟩

/-- **Concrete `8`-Region Finite-`Mem 64` Runtime Builder (`wit_ind_mem_exists`)**:
builds an explicit concrete finite `mInd : Mem 64` containing BOTH a live valid decoded
`False : Prop` `.inductDecl` (`pDecl`) AND a live boxed non-induct `LkExpr.sort .zero` (`pBadObj`,
`tag = 3#8 ≠ 6#8`), plus an `8`-th fresh empty `33500`-B region proving
`¬ MultiMayOom regs8 46 ∧ ¬ MultiMayOom regs8 32` via `not_mayOom_small_empty`! -/
public theorem wit_ind_mem_exists :
    ∃ (mInd : Mem 64) (stInd : DecodeSt) (pDecl pBadObj : BitVec 64) (Rsl : Mem 64 → Prop),
      stInd.2 = AllocMap.empty ∧
      pDecl ≠ 0#64 ∧ isTaggedScalar pDecl = false ∧
      pBadObj ≠ 0#64 ∧ isTaggedScalar pBadObj = false ∧
      lkDecodeModel.denDecl stInd pDecl witFalseIndDecl ∧
      lkDecodeModel.denExpr stInd pBadObj (.sort .zero) ∧
      (∃ eo, stInd.1 pBadObj = some eo ∧ eo.hdr.tag = 3#8) ∧
      (∃ ks : List (BitVec 64), ks.length = 7 ∧ ∀ p o, stInd.1 p = some o → p ∈ ks) ∧
      (∃ regs8 live7 Rmh, (MultiHeapInv witRt regs8 live7 ⋆ Rmh) mInd ∧
        ¬ MultiMayOom regs8 46 ∧ ¬ MultiMayOom regs8 32) ∧
      (lkDecodeModel.inv witRt stInd (bagAdd (bagSingle pBadObj) (bagSingle pDecl)) ⋆
       LkDecodeEnvData.empty.mem stInd witEnv ⋆
       lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
       region witSt 216 ⋆ cell (t := i32) witErr 0#32 ⋆ Rsl) mInd := by
  obtain ⟨pStr, pNm, pSort, pIndTy, pTys, pDecl, pBad, r7, m20, Rsl,
    hS0, hSal, hSns, hN0, hNal, hNns, hE0, hEal, hEns, hT0, hTal, hTns,
    hL0, hLal, hLns, hD0, hDal, hDns, hB0, hBal, hBns,
    hNS, hES, hEN, hTS, hTN, hTE, hLS, hLN, hLE, hLT, hDS, hDN, hDE, hDT, hDL,
    hBS, hBN, hBE, hBT, hBL, hBD, hm20⟩ := wit_ind_alloc7_exists
  dsimp only at hm20
  let H : LkHeapMap :=
    ((((((LkHeapMap.empty.insert pStr witStrObj).insert pNm (witNmObj pStr)).insert
      pSort witSort0Obj).insert pIndTy (witIndTyObj pNm pSort)).insert
      pTys (witTysConsObj pIndTy)).insert pDecl (witDeclObj pTys)).insert pBad witSort0Obj
  let stInd : DecodeSt := (H, AllocMap.empty)
  let rm7 : LkRtMeta :=
    { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 7, liveMpzLimbs := 0, oomDrops := 0 }
  -- Pack `LkDecodeZoneData` directly for our exact 7-object `H`!
  let addrs : List (BitVec 64) := [pBad, pDecl, pTys, pIndTy, pSort, pNm, pStr]
  let live7 : AllocMap :=
    ((((((AllocMap.empty.insert pStr 48).insert pNm 32).insert pSort 32).insert
      pIndTy 48).insert pTys 32).insert pDecl 48).insert pBad 32
  have hH_bad : H pBad = some witSort0Obj := by simp [H, LkHeapMap.insert]
  have hH_decl : H pDecl = some (witDeclObj pTys) := by simp [H, LkHeapMap.insert, Ne.symm hBD]
  have hH_tys : H pTys = some (witTysConsObj pIndTy) := by
    simp [H, LkHeapMap.insert, Ne.symm hBL, Ne.symm hDL]
  have hH_ind : H pIndTy = some (witIndTyObj pNm pSort) := by
    simp [H, LkHeapMap.insert, Ne.symm hBT, Ne.symm hDT, Ne.symm hLT]
  have hH_sort : H pSort = some witSort0Obj := by
    simp [H, LkHeapMap.insert, Ne.symm hBE, Ne.symm hDE, Ne.symm hLE, Ne.symm hTE]
  have hH_nm : H pNm = some (witNmObj pStr) := by
    simp [H, LkHeapMap.insert, Ne.symm hBN, Ne.symm hDN, Ne.symm hLN, Ne.symm hTN, Ne.symm hEN]
  have hH_str : H pStr = some witStrObj := by
    simp [H, LkHeapMap.insert, Ne.symm hBS, Ne.symm hDS, Ne.symm hLS, Ne.symm hTS, Ne.symm hES,
      Ne.symm hNS]
  have hNd : addrs.Nodup := by
    dsimp only [addrs]
    simp [List.nodup_cons, hBD, hBL, hBT, hBE, hBN, hBS, hDL, hDT, hDE, hDN, hDS,
      hLT, hLE, hLN, hLS, hTE, hTN, hTS, hEN, hES, hNS]
  let regs8 : List RegionEntry :=
    r7 ++ [{ h := 0x90000#64 + BitVec.ofNat 64 (initPad 0x90000#64)
           , base := 0x90000#64, cap := 33500, live := AllocMap.empty }]
  have hObjsMem : (lkHeapObjsMem H addrs ⋆
      (MultiHeapInv witRt regs8 live7 ⋆ lkRtMetaMem witRt rm7 ⋆
       LkDecodeEnvData.empty.mem stInd witEnv ⋆
       lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
       region witSt 216 ⋆ cell (t := i32) witErr 0#32 ⋆ Rsl)) m20 := by
    dsimp only [addrs, lkHeapObjsMem]
    rw [hH_bad, hH_decl, hH_tys, hH_ind, hH_sort, hH_nm, hH_str]
    dsimp only [regs8]; rw [sep_emp]; fperm hm20
  have hDomH : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs := fun q => by
    dsimp only [H, addrs, LkHeapMap.insert]
    by_cases h1 : q = pBad
    · subst h1; simp
    by_cases h2 : q = pDecl
    · subst h2; simp [h1]
    by_cases h3 : q = pTys
    · subst h3; simp [h1, h2]
    by_cases h4 : q = pIndTy
    · subst h4; simp [h1, h2, h3]
    by_cases h5 : q = pSort
    · subst h5; simp [h1, h2, h3, h4]
    by_cases h6 : q = pNm
    · subst h6; simp [h1, h2, h3, h4, h5]
    by_cases h7 : q = pStr
    · subst h7; simp [h1, h2, h3, h4, h5, h6]
    simp [h1, h2, h3, h4, h5, h6, h7, LkHeapMap.empty]
  have hObjWf : ∀ q o, (H q = some o ∨ LkHeapMap.empty q = some o) →
      q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ live7 q = some o.cap ∧
      o.pay.Wf o.hdr o.cap ∧ LkObjCsSzWf o ∧
      (∀ lp lc, o.pay.mpzBuf? = some (lp, lc) → False) := by
    intro q o hqo; rcases hqo with hq | hq
    · have hmem := (hDomH q).mp ⟨o, hq⟩
      have hscNm : (scalarToBytes i64 witIndName.hash).length = 8 := scalarToBytes_length i64 _
      have hscSort : (scalarToBytes i64 (LkExpr.sort .zero).data).length = 8 :=
        scalarToBytes_length i64 _
      dsimp only [addrs] at hmem; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hH_bad] at hq; injection hq with hEq; subst hEq
        refine ⟨hB0, hBns, hBal, by decide, by simp [live7, witSort0Obj],
          ⟨by decide, by decide, by decide, by simp [witSort0Obj, hscSort], by decide⟩,
          by simp [LkObjCsSzWf, witSort0Obj, hscSort], fun _ _ h => by cases h⟩
      · rw [hH_decl] at hq; injection hq with hEq; subst hEq
        dsimp only [witDeclObj]
        refine ⟨hD0, hDns, hDal, by decide, by simp [live7, AllocMap.insert, Ne.symm hBD],
          ⟨by decide, by simp, by simp [lkMaxCtorNumObjs], by simp, by decide⟩,
          by simp [LkObjCsSzWf], fun _ _ h => by cases h⟩
      · rw [hH_tys] at hq; injection hq with hEq; subst hEq
        dsimp only [witTysConsObj]
        refine ⟨hL0, hLns, hLal, by decide,
          by simp [live7, AllocMap.insert, Ne.symm hBL, Ne.symm hDL],
          ⟨by decide, by simp, by simp [lkMaxCtorNumObjs], by simp, by decide⟩,
          by simp [LkObjCsSzWf], fun _ _ h => by cases h⟩
      · rw [hH_ind] at hq; injection hq with hEq; subst hEq
        dsimp only [witIndTyObj]
        refine ⟨hT0, hTns, hTal, by decide,
          by simp [live7, AllocMap.insert, Ne.symm hBT, Ne.symm hDT, Ne.symm hLT],
          ⟨by decide, by simp, by simp [lkMaxCtorNumObjs], by simp, by decide⟩,
          by simp [LkObjCsSzWf], fun _ _ h => by cases h⟩
      · rw [hH_sort] at hq; injection hq with hEq; subst hEq
        refine ⟨hE0, hEns, hEal, by decide,
          by simp [live7, AllocMap.insert, witSort0Obj, Ne.symm hBE, Ne.symm hDE, Ne.symm hLE,
            Ne.symm hTE],
          ⟨by decide, by decide, by decide, by simp [witSort0Obj, hscSort], by decide⟩,
          by simp [LkObjCsSzWf, witSort0Obj, hscSort], fun _ _ h => by cases h⟩
      · rw [hH_nm] at hq; injection hq with hEq; subst hEq
        dsimp only [witNmObj]
        refine ⟨hN0, hNns, hNal, by decide,
          by simp [live7, AllocMap.insert, Ne.symm hBN, Ne.symm hDN, Ne.symm hLN, Ne.symm hTN,
            Ne.symm hEN],
          ⟨by decide, by simp, by simp [lkMaxCtorNumObjs], by simp [hscNm], by decide⟩,
          by simp [LkObjCsSzWf, hscNm], fun _ _ h => by cases h⟩
      · rw [hH_str] at hq; injection hq with hEq; subst hEq
        refine ⟨hS0, hSns, hSal, by decide,
          by simp [live7, AllocMap.insert, witStrObj, Ne.symm hBS, Ne.symm hDS, Ne.symm hLS,
            Ne.symm hTS, Ne.symm hES, Ne.symm hNS],
          ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
          by simp [LkObjCsSzWf, witStrObj], fun _ _ h => by cases h⟩
    · cases hq
  let w : LkDecodeZoneData witRt H LkHeapMap.empty [] AllocMap.empty 0 AllocMap.empty :=
    { regs := regs8
    , live := live7, rm := rm7, addrs := addrs, dsRest := [], dsCapBytes := 0
    , nd := hNd, qnd := List.nodup_nil
    , disjHQ := fun _ => Or.inr rfl
    , domH := hDomH
    , domQ := fun _ => ⟨(fun ⟨_, h⟩ => by cases h), (fun h => by cases h)⟩
    , delLen := rfl, delLe := Nat.le_refl 0, liveObjs := rfl
    , cap0 := fun _ => ⟨rfl, rfl, rfl⟩, capPos := fun h => absurd h (Nat.lt_irrefl 0)
    , rawInLive := fun _ _ h => (by cases h)
    , popInLive := fun _ _ h => (by cases h)
    , rawDisj := fun _ _ h => (by cases h)
    , rawDisjPop := fun _ _ h => (by cases h)
    , objWf := fun q o hqo =>
        let ⟨a, b, c, d, e, f, g, h⟩ := hObjWf q o hqo
        ⟨a, b, c, d, e, f, g, fun lp lc hm => False.elim (h lp lc hm)⟩
    , mpzWf := (fun q o ma ms md ls lc hqo hmpz => by
        rcases hqo with hq | hq
        · have hmem := (hDomH q).mp ⟨o, hq⟩
          dsimp only [addrs] at hmem; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [hH_bad, hH_decl, hH_tys, hH_ind, hH_sort, hH_nm, hH_str,
              witSort0Obj, witDeclObj, witTysConsObj, witIndTyObj, witNmObj, witStrObj] at hq <;>
            (subst hq; cases hmpz)
        · cases hq)
    , liveDom := (fun q => by
        constructor
        · intro hlv
          have hmem : q ∈ addrs := by
            dsimp only [live7, AllocMap.insert, addrs] at hlv ⊢
            by_cases h1 : q = pBad; · simp [h1]
            by_cases h2 : q = pDecl; · simp [h2]
            by_cases h3 : q = pTys; · simp [h3]
            by_cases h4 : q = pIndTy; · simp [h4]
            by_cases h5 : q = pSort; · simp [h5]
            by_cases h6 : q = pNm; · simp [h6]
            by_cases h7 : q = pStr; · simp [h7]
            simp [h1, h2, h3, h4, h5, h6, h7, AllocMap.empty] at hlv
          exact Or.inl hmem
        · intro h; rcases h with hmem | h | ⟨h0, _⟩ | ⟨_, hraw⟩ | ⟨_, hpop⟩ |
            ⟨q0, o, lc, hqo, hmpz⟩
          · obtain ⟨o, ho⟩ := (hDomH q).mpr hmem
            exact ⟨o.cap, (hObjWf q o (Or.inl ho)).2.2.2.2.1⟩
          · cases h
          · exact absurd h0 (Nat.lt_irrefl 0)
          · cases hraw
          · cases hpop
          · exact False.elim ((hObjWf q0 o hqo).2.2.2.2.2.2.2 q lc hmpz)) }
  -- Verify `hrl`, `hnd`, and `hrc` (`rc = 1` for every one of our 7 objects!)
  have hrl : ∀ q, 0 < bagAdd (bagSingle pBad) (bagSingle pDecl) q → LkDecodeLiveAt H q := by
    intro q hq; dsimp only [bagAdd, bagSingle] at hq
    by_cases hb : q = pBad
    · subst hb; exact Or.inr (Or.inr ⟨witSort0Obj, hH_bad⟩)
    · rw [ite_eq_right hb, Nat.zero_add] at hq
      by_cases hd : q = pDecl
      · subst hd; exact Or.inr (Or.inr ⟨witDeclObj pTys, hH_decl⟩)
      · rw [ite_eq_right hd] at hq; omega
  have hnd : LkDecodeNoDangling H := by
    intro q o hq c hc
    have hmem := (hDomH q).mp ⟨o, hq⟩
    dsimp only [addrs] at hmem; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hH_bad] at hq; injection hq with hEq; subst hEq
      dsimp only [witSort0Obj, LkObjPayload.children] at hc
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
      subst hc; exact Or.inr (Or.inl (by decide))
    · rw [hH_decl] at hq; injection hq with hEq; subst hEq
      dsimp only [witDeclObj, LkObjPayload.children] at hc
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr ⟨witTysConsObj pIndTy, hH_tys⟩)
    · rw [hH_tys] at hq; injection hq with hEq; subst hEq
      dsimp only [witTysConsObj, LkObjPayload.children] at hc
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl
      · exact Or.inr (Or.inr ⟨witIndTyObj pNm pSort, hH_ind⟩)
      · exact Or.inr (Or.inl (by decide))
    · rw [hH_ind] at hq; injection hq with hEq; subst hEq
      dsimp only [witIndTyObj, LkObjPayload.children] at hc
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact Or.inr (Or.inr ⟨witNmObj pStr, hH_nm⟩)
      · exact Or.inr (Or.inr ⟨witSort0Obj, hH_sort⟩)
      · exact Or.inr (Or.inl (by decide))
    · rw [hH_sort] at hq; injection hq with hEq; subst hEq
      dsimp only [witSort0Obj, LkObjPayload.children] at hc
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
      subst hc; exact Or.inr (Or.inl (by decide))
    · rw [hH_nm] at hq; injection hq with hEq; subst hEq
      dsimp only [witNmObj, LkObjPayload.children] at hc
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr ⟨witStrObj, hH_str⟩)
    · rw [hH_str] at hq; injection hq with hEq; subst hEq
      dsimp only [witStrObj, LkObjPayload.children] at hc; cases hc
  have hrc : LkDecodeRcCons H w.addrs (bagAdd (bagSingle pBad) (bagSingle pDecl)) := by
    intro q eo hq
    have hmem := (hDomH q).mp ⟨eo, hq⟩
    have h1ne : ∀ x : BitVec 64, isTaggedScalar x = false → x ≠ 1#64 := fun x hns heq => by
      subst heq; simp [isTaggedScalar] at hns
    have h1B := h1ne pBad hBns; have h1D := h1ne pDecl hDns; have h1L := h1ne pTys hLns
    have h1T := h1ne pIndTy hTns; have h1E := h1ne pSort hEns; have h1N := h1ne pNm hNns
    have h1S := h1ne pStr hSns
    dsimp only [addrs] at hmem; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hH_bad] at hq; injection hq with hEq; subst hEq; right
      dsimp only [w, addrs]
      simp [internalRefsAux, hH_bad, hH_decl, hH_tys, hH_ind, hH_sort, hH_nm, hH_str,
        witSort0Obj, witDeclObj, witTysConsObj, witIndTyObj, witNmObj, witStrObj,
        LkObjPayload.children, countPtr, bagAdd, bagSingle,
        hBD, Ne.symm hBL, Ne.symm hBT, Ne.symm hBE, Ne.symm hBN, Ne.symm hBS, Ne.symm h1B]
    · rw [hH_decl] at hq; injection hq with hEq; subst hEq; right
      dsimp only [w, addrs]
      simp [internalRefsAux, hH_bad, hH_decl, hH_tys, hH_ind, hH_sort, hH_nm, hH_str,
        witSort0Obj, witDeclObj, witTysConsObj, witIndTyObj, witNmObj, witStrObj,
        LkObjPayload.children, countPtr, bagAdd, bagSingle,
        Ne.symm hBD, Ne.symm hDL, Ne.symm hDT, Ne.symm hDE, Ne.symm hDN, Ne.symm hDS, Ne.symm h1D]
    · rw [hH_tys] at hq; injection hq with hEq; subst hEq; right
      dsimp only [w, addrs]
      simp [internalRefsAux, hH_bad, hH_decl, hH_tys, hH_ind, hH_sort, hH_nm, hH_str,
        witSort0Obj, witDeclObj, witTysConsObj, witIndTyObj, witNmObj, witStrObj,
        LkObjPayload.children, countPtr, bagAdd, bagSingle,
        Ne.symm hBL, Ne.symm hDL, Ne.symm hLT, Ne.symm hLE, Ne.symm hLN, Ne.symm hLS, Ne.symm h1L]
    · rw [hH_ind] at hq; injection hq with hEq; subst hEq; right
      dsimp only [w, addrs]
      simp [internalRefsAux, hH_bad, hH_decl, hH_tys, hH_ind, hH_sort, hH_nm, hH_str,
        witSort0Obj, witDeclObj, witTysConsObj, witIndTyObj, witNmObj, witStrObj,
        LkObjPayload.children, countPtr, bagAdd, bagSingle,
        Ne.symm hBT, Ne.symm hDT, hLT, Ne.symm hTE, Ne.symm hTN, Ne.symm hTS, Ne.symm h1T]
    · rw [hH_sort] at hq; injection hq with hEq; subst hEq; right
      dsimp only [w, addrs]
      simp [internalRefsAux, hH_bad, hH_decl, hH_tys, hH_ind, hH_sort, hH_nm, hH_str,
        witSort0Obj, witDeclObj, witTysConsObj, witIndTyObj, witNmObj, witStrObj,
        LkObjPayload.children, countPtr, bagAdd, bagSingle,
        Ne.symm hBE, Ne.symm hDE, hLE, hTE, Ne.symm hEN, Ne.symm hES, Ne.symm h1E]
    · rw [hH_nm] at hq; injection hq with hEq; subst hEq; right
      dsimp only [w, addrs]
      simp [internalRefsAux, hH_bad, hH_decl, hH_tys, hH_ind, hH_sort, hH_nm, hH_str,
        witSort0Obj, witDeclObj, witTysConsObj, witIndTyObj, witNmObj, witStrObj,
        LkObjPayload.children, countPtr, bagAdd, bagSingle,
        Ne.symm hBN, Ne.symm hDN, hLN, hTN, hEN, Ne.symm hNS, Ne.symm h1N]
    · rw [hH_str] at hq; injection hq with hEq; subst hEq; right
      dsimp only [w, addrs]
      simp [internalRefsAux, hH_bad, hH_decl, hH_tys, hH_ind, hH_sort, hH_nm, hH_str,
        witSort0Obj, witDeclObj, witTysConsObj, witIndTyObj, witNmObj, witStrObj,
        LkObjPayload.children, countPtr, bagAdd, bagSingle,
        Ne.symm hBS, Ne.symm hDS, hLS, hTS, hES, hNS, Ne.symm h1S]
  -- Verify `denDecl stInd pDecl witFalseIndDecl` and `denExpr stInd pBad (.sort .zero)`!
  have hCtor : ∀ (p : BitVec 64) (tag : Nat) (fs : List (BitVec 64)) (sc : List UInt8)
      (o : LkHeapObj),
      p ≠ 0#64 → isTaggedScalar p = false → H p = some o → o.hdr.tag.toNat = tag →
      o.hdr.other.toNat = fs.length → o.pay = .ctor fs sc →
      LkTwoZoneCtor H LkPersistMap.empty p tag fs sc :=
    fun p tag fs sc o hp0 hns hH ht hoth hpay => ⟨hp0, hns, Or.inl ⟨o, hH, ht, hoth, hpay⟩⟩
  have hZeroDb : LkLevel.zero.DepthBounded := by unfold LkLevel.DepthBounded; decide
  have hDenBad : lkDecodeModel.denExpr stInd pBad (.sort .zero) :=
    ⟨hB0, 1#64, hCtor pBad 3 [1#64] _ witSort0Obj hB0 hBns hH_bad rfl rfl rfl, rfl, hZeroDb⟩
  have hDenSort : LkExpr.Realizes H LkPersistMap.empty (.sort .zero) pSort :=
    ⟨1#64, hCtor pSort 3 [1#64] _ witSort0Obj hE0 hEns hH_sort rfl rfl rfl, rfl, hZeroDb⟩
  have hDenNm : LkName.Realizes H LkPersistMap.empty witIndName pNm :=
    ⟨1#64, pStr, hCtor pNm 1 [1#64, pStr] _ (witNmObj pStr) hN0 hNns hH_nm rfl rfl rfl,
      rfl, hS0, hSns, by decide, Or.inl ⟨witStrObj, 6, 6, 5, hH_str, by decide, rfl, rfl⟩⟩
  have hDenIndTy : LkInductiveType.Realizes H LkPersistMap.empty witFalseIndType pIndTy :=
    ⟨pNm, pSort, 1#64, hCtor pIndTy 0 [pNm, pSort, 1#64] [0, 0, 0, 0, 0]
      (witIndTyObj pNm pSort) hT0 hTns hH_ind rfl rfl rfl, hDenNm, hDenSort, rfl⟩
  have hDenDecl : lkDecodeModel.denDecl stInd pDecl witFalseIndDecl :=
    ⟨hD0, 1#64, 1#64, pTys, hCtor pDecl 6 [1#64, 1#64, pTys] [0] (witDeclObj pTys) hD0 hDns
      hH_decl rfl rfl rfl, rfl, Or.inl (Or.inl ⟨by simp [lkMaxSmallNat], by simp [lkBox]⟩),
      ⟨pIndTy, 1#64, hCtor pTys 1 [pIndTy, 1#64] [] (witTysConsObj pIndTy) hL0 hLns hH_tys
        rfl rfl rfl, hDenIndTy, rfl⟩⟩
  have hInv : (lkDecodeModel.inv witRt stInd (bagAdd (bagSingle pBad) (bagSingle pDecl)) ⋆
      LkDecodeEnvData.empty.mem stInd witEnv ⋆
      lkSfCtxMem witCtx witSt 0#64 100#64 100#64 0#32 0#32 ⋆
      region witSt 216 ⋆ cell (t := i32) witErr 0#32 ⋆ Rsl) m20 := by
    have hPack : ∀ mx, (MultiHeapInv witRt w.regs w.live ⋆ lkRtMetaMem witRt w.rm ⋆
        lkHeapObjsMem H addrs) mx →
        lkDecodeModel.inv witRt stInd (bagAdd (bagSingle pBad) (bagSingle pDecl)) mx :=
      fun mx hmx => ⟨w, hrl, hnd, hrc, by
        dsimp only [LkDecodeZoneData.mem, w, rm7, lkDelStackMem, lkHeapObjsMem]
        simp only [↓reduceIte, sep_emp]; fperm hmx⟩
    have t := sep_mono hPack (by fperm hObjsMem)
    fperm t
  have hNoOom46 : ¬ MultiMayOom regs8 46 := fun hoom => by
    let r8 : RegionEntry :=
      { h := 0x90000#64 + BitVec.ofNat 64 (initPad 0x90000#64)
      , base := 0x90000#64, cap := 33500, live := AllocMap.empty }
    have hr8 : r8 ∈ regs8 := List.mem_append_right _ List.mem_cons_self
    exact not_mayOom_small_empty (by decide) (hoom r8 hr8)
  have hNoOom32 : ¬ MultiMayOom regs8 32 := fun hoom => by
    let r8 : RegionEntry :=
      { h := 0x90000#64 + BitVec.ofNat 64 (initPad 0x90000#64)
      , base := 0x90000#64, cap := 33500, live := AllocMap.empty }
    have hr8 : r8 ∈ regs8 := List.mem_append_right _ List.mem_cons_self
    exact not_mayOom_small_empty (by decide) (hoom r8 hr8)
  exact ⟨m20, stInd, pDecl, pBad, Rsl, rfl, hD0, hDns, hB0, hBns, hDenDecl, hDenBad,
    ⟨witSort0Obj, hH_bad, rfl⟩,
    ⟨addrs, rfl, fun p o ho => (hDomH p).mp ⟨o, ho⟩⟩,
    ⟨regs8, live7, _, by fperm hObjsMem, hNoOom46, hNoOom32⟩, hInv⟩

/-- **Concrete Post-`lk_tc_state_init` (`ok = 1#32`) `SfOwnedTcStateExtData` State Builder**:
executes real `c0MultiHeapMod` (`c0_mheap_init`, `3 × c0_mheap_add_region`, `2 × c0_mheap_malloc`
via `not_mayOom_small_empty`) to allocate genuine owned `"_kernel_fresh"` string (`48` B) and name
(`32` B) objects + live `d.structMem witSt witRt 0#64 witEnv`, enabling unconditional
`lkTcStateDestroyExt_twoZoneExt_owned` execution with ZERO `ok = 0#32` escape hatch! -/
public theorem wit_post_tcInit_mem_exists :
    ∃ (mPost : Mem 64) (d : SfOwnedTcStateExtData LkHeapMap.empty) (Rsl : Mem 64 → Prop),
      d.envVer = lkTcEnvVerTag witEnv 0#64 ∧
      (LkTwoZoneExtInv witRt d.heap LkPersistMap.empty AllocMap.empty ⋆
       d.structMem witSt witRt 0#64 witEnv ⋆
       lkEnvFullMem witEnv 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆ Rsl) mPost := by
  let slab0 : Mem 64 := (List.replicate 0x50000 0).At 0#64
  have h0 : region 0#64 0x50000 slab0 := ⟨List.replicate 0x50000 0, List.length_replicate, rfl⟩
  rw [show (0x50000 : Nat) = 0x10000 + (1552 + (48 + (448 + (64 + (192 + (40 + (216 + (216 +
      (296 + (4 + (62460 + (33500 + (32036 + (33500 + (32036 + (33500 +
      32036)))))))))))))))) from rfl] at h0
  rw [region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide)] at h0
  have a1 : (0#64 : BitVec 64) + BitVec.ofNat 64 0x10000 = witRt := by decide
  have a2 : witRt + BitVec.ofNat 64 1552 + BitVec.ofNat 64 48 + BitVec.ofNat 64 448 = witEnv := by
    decide
  have a3 : witEnv + BitVec.ofNat 64 64 + BitVec.ofNat 64 192 = witCtx := by decide
  have a4 : witCtx + BitVec.ofNat 64 40 + BitVec.ofNat 64 216 = witSt := by decide
  have a5 : witSt + BitVec.ofNat 64 216 + BitVec.ofNat 64 296 = witErr := by decide
  have a6 : witErr + BitVec.ofNat 64 4 + BitVec.ofNat 64 62460 = 0x20000#64 := by decide
  have a7 : 0x20000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x30000#64 := by decide
  have a8 : 0x30000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x40000#64 := by decide
  rw [a1, a2, a3, a4, a5, a6, a7, a8] at h0
  let Rsl : Mem 64 → Prop :=
    region 0#64 0x10000 ⋆ region (witRt + 1552#64 + 48#64) 448 ⋆ region (witEnv + 64#64) 192 ⋆
    region witCtx 40 ⋆ region (witCtx + 40#64) 216 ⋆ region (witSt + 216#64) 296 ⋆
    region witErr 4 ⋆ region (witErr + 4#64) 62460 ⋆
    region (0x20000#64 + 33500#64) 32036 ⋆ region (0x30000#64 + 33500#64) 32036 ⋆
    region (0x40000#64 + 33500#64) 32036
  let Fstat : Mem 64 → Prop :=
    region (witRt + 1552#64) 48 ⋆ region witEnv 64 ⋆ region witSt 216 ⋆ Rsl
  have hInit : (mheapSlot witRt ⋆
      (Fstat ⋆ region 0x20000#64 33500 ⋆ region 0x30000#64 33500 ⋆
        region 0x40000#64 33500)) slab0 := by
    dsimp only [Fstat, Rsl]; sep_frame h0; exact fun _ => region_to_mheapSlot_w witRt
  have hSat := c0MultiHeapEnv_sat.right
  obtain ⟨_, m1, hm1⟩ := mheap_run_w (fn := c0_mheap_init)
    (mem_c0Mheap_w (by simp [c0_mheap_fns]))
    (has_c0_mheap_init hSat (witRt, ()) slab0
      (fun () m1 => (MultiHeapInv witRt [] AllocMap.empty ⋆
        (Fstat ⋆ region 0x20000#64 33500 ⋆ region 0x30000#64 33500 ⋆
         region 0x40000#64 33500)) m1) _ ⟨_, hInit, fun _ h => h⟩)
  have hac46 : allocCap (46#64 : BitVec 64).toNat = 48 := by decide
  have hac32 : allocCap (32#64 : BitVec 64).toNat = 32 := by decide
  obtain ⟨pS, r1, m2, hS0, hSal, hSns, _, hB1, hRl1, hm2⟩ :=
    wit_add_and_alloc_w [] (base := 0x20000#64) (sz := 46#64)
      (F := Fstat ⋆ region 0x30000#64 33500 ⋆ region 0x40000#64 33500)
      (by decide) (by decide) (by decide) (fun _ h => by cases h) (by decide) (by decide)
      (by fperm hm1)
  rw [hac46] at hm2
  obtain ⟨pNm, r2, m3, hN0, hNal, hNns, hNnone, hB2, hRl2, hm3⟩ :=
    wit_add_and_alloc_w r1 (base := 0x30000#64) (sz := 32#64)
      (F := region pS 48 ⋆ Fstat ⋆ region 0x40000#64 33500)
      (by rw [hRl1]; decide) (by decide) (by decide)
      (fun r hr => Nat.le_trans (hB1 r hr) (by decide)) (by decide) (by decide) (by fperm hm2)
  rw [hac32] at hm3
  obtain ⟨m4, hm4⟩ := wit_add_region_w r2 (base := 0x40000#64)
    (F := region pNm 32 ⋆ region pS 48 ⋆ Fstat)
    (by rw [hRl2, hRl1]; decide) (by decide) (by decide)
    (fun r hr => Or.inr (Nat.le_trans (hB2 r hr) (by decide))) (by fperm hm3)
  have hSNeNm : pS ≠ pNm := fun h => by subst h; simp [AllocMap.insert] at hNnone
  let d : SfOwnedTcStateExtData LkHeapMap.empty :=
    { s := pS, nm := pNm, capS := 48, capNm := 32, envVer := lkTcEnvVerTag witEnv 0#64
    , sNeNm := hSNeNm, sFresh := rfl, nmFresh := rfl
    , h46 := by decide, hcapS := by decide, h32 := by decide, hcapNm := by decide }
  -- Build exact byte footprints for `d.strObj`, `d.nmObj`, `rm2`, `env`, and `d.structMem`!
  have hStrMem : ∃ mS, d.strObj.atPtr pS mS ∧ region pS 48 mS := by
    let bs : List UInt8 :=
      bytes64 [d.strObj.hdr.toWord, 14#64, 14#64, 13#64] ++ lkKernelFreshBytes ++
      List.replicate 2 0
    have hlKf : lkKernelFreshBytes.length = 14 := rfl
    refine ⟨bs.At pS, ?_, ⟨bs, by simp [bs, bytes64_length, hlKf], rfl⟩⟩
    have h1 := array64_4_w pS d.strObj.hdr.toWord 14#64 14#64 13#64
    have h2 : bytes (pS + 32#64) lkKernelFreshBytes (lkKernelFreshBytes.At (pS + 32#64)) := rfl
    have h3 : region (pS + 46#64) 2 ((List.replicate 2 0).At (pS + 46#64)) :=
      ⟨List.replicate 2 0, List.length_replicate, rfl⟩
    have s2 := at_append_sep_w (n1 := 14) (n2 := 2) hlKf List.length_replicate (by decide)
      (by rw [BitVec.add_assoc]; rfl) h2 h3
    have s1 := at_append_sep_w (n1 := 32) (n2 := 16) (by simp [bytes64_length])
      (by simp [hlKf]) (by decide) rfl h1 s2
    unfold LkHeapObj.atPtr LkObjPayload.atPtr SfOwnedTcStateExtData.strObj
    dsimp only [d, bs] at s1 ⊢; change (cell64 pS _ ⋆ _) _
    simp only [List.append_assoc, hlKf]; fperm s1
  have hNmMem : ∃ mN, d.nmObj.atPtr pNm mN ∧ region pNm 32 mN := by
    let hashV := lkMixHash 1723#64 (lkHashStrBytes (lkKernelFreshBytes.take 13) 11#64)
    have hscH : (scalarToBytes i64 hashV).length = 8 := scalarToBytes_length i64 _
    let bs : List UInt8 :=
      bytes64 [(lkMkCtorHdr 1 2 8).toWord, 1#64, pS] ++ scalarToBytes i64 hashV
    refine ⟨bs.At pNm, ?_, ⟨bs, by simp [bs, bytes64_length, hscH], rfl⟩⟩
    have h1 := array64_3_w pNm (lkMkCtorHdr 1 2 8).toWord 1#64 pS
    have h2 : bytes (pNm + 24#64) (scalarToBytes i64 hashV)
        ((scalarToBytes i64 hashV).At (pNm + 24#64)) := rfl
    have s1 := at_append_sep_w (n1 := 24) (n2 := 8) (by simp [bytes64_length]) hscH
      (by decide) rfl h1 h2
    unfold LkHeapObj.atPtr LkObjPayload.atPtr SfOwnedTcStateExtData.nmObj
    dsimp only [d, bs, hashV] at s1 ⊢; change (cell64 pNm _ ⋆ _) _
    simp only [array64_cons, array64_nil, sep_emp, List.length_cons, List.length_nil,
      scalarToBytes_length, show i64.bytes = 8 from rfl,
      show (32 : Nat) - (8 + (0 + 1 + 1) * 8 + 8) = 0 from rfl, region_zero,
      show pNm + 8#64 + 8 = pNm + 16#64 by rw [BitVec.add_assoc]; rfl]
    fperm s1
  let rm2 : LkRtMeta :=
    { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 2, liveMpzLimbs := 0, oomDrops := 0 }
  have hMeta2 : ∃ mM, lkRtMetaMem witRt rm2 mM ∧ region (witRt + 1552#64) 48 mM := by
    let bs := bytes64 [0#64, 0#64, 0#64, 2#64, 0#64, 0#64]
    refine ⟨bs.At (witRt + 1552#64), ?_, ⟨bs, by simp [bs, bytes64_length], rfl⟩⟩
    have h := array64_6_w (witRt + 1552#64) 0#64 0#64 0#64 2#64 0#64 0#64
    unfold lkRtMetaMem; dsimp only [rm2, bs]
    simp only [BitVec.add_assoc, show (1552#64 : BitVec 64) + 8#64 = 1560#64 by decide,
      show (1552#64 : BitVec 64) + 16#64 = 1568#64 by decide,
      show (1552#64 : BitVec 64) + 24#64 = 1576#64 by decide,
      show (1552#64 : BitVec 64) + 32#64 = 1584#64 by decide,
      show (1552#64 : BitVec 64) + 40#64 = 1592#64 by decide] at h ⊢
    fperm h
  have hStMem : ∃ mSt, d.structMem witSt witRt 0#64 witEnv mSt ∧ region witSt 216 mSt := by
    let vals : List (BitVec 64) := [witRt, 0#64, witEnv, pNm, 0#64,
      0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
      0#64, 0#64, 0#64, 0#64, 0#64, 0#64, d.envVer]
    let bs := bytes64 vals
    refine ⟨bs.At witSt, ?_, ⟨bs, by simp [bs, vals, bytes64_length], rfl⟩⟩
    have hArr := array64_bytes witSt vals (by simp [vals])
    unfold SfOwnedTcStateExtData.structMem lkTcStateMem lkNameGenMem lkExprMapMem lkExprPsetMem
    dsimp only [d, vals] at hArr ⊢
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at hArr ⊢
    fperm [witSt] hArr
  obtain ⟨mS, hSm, hSr⟩ := hStrMem
  obtain ⟨mN, hNm, hNr⟩ := hNmMem
  obtain ⟨mM, hMm, hMr⟩ := hMeta2
  obtain ⟨mSt, hStm, hStr⟩ := hStMem
  obtain ⟨mEnv, hEnvm, hEnvr⟩ := wit_emptyEnv_mem (LkHeapMap.empty, AllocMap.empty)
  have hEnvRaw : lkEnvFullMem witEnv 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 mEnv := by
    unfold LkDecodeEnvData.mem LkDecodeEnvData.empty at hEnvm; rw [ite_eq_left rfl] at hEnvm
    exact hEnvm.2.2
  dsimp only [Fstat] at hm4
  obtain ⟨m5, hm5⟩ := region_replace_w (by fperm hm4) mS hSm hSr
  obtain ⟨m6, hm6⟩ := region_replace_w (by fperm hm5) mN hNm hNr
  obtain ⟨m7, hm7⟩ := region_replace_w (by fperm hm6) mM hMm hMr
  obtain ⟨m8, hm8⟩ := region_replace_w (by fperm hm7) mEnv hEnvRaw hEnvr
  obtain ⟨m9, hm9⟩ := region_replace_w (by fperm hm8) mSt hStm hStr
  -- Pack `LkZoneCoreData` + `LkTwoZoneExtInv witRt d.heap LkPersistMap.empty AllocMap.empty`!
  let regs3 : List RegionEntry :=
    r2 ++ [{ h := 0x40000#64 + BitVec.ofNat 64 (initPad 0x40000#64)
           , base := 0x40000#64, cap := 33500, live := AllocMap.empty }]
  let live2 : AllocMap := (AllocMap.empty.insert pS 48).insert pNm 32
  have hH_nm : d.heap pNm = some d.nmObj := by
    simp [SfOwnedTcStateExtData.heap, d, LkHeapMap.insert]
  have hH_s : d.heap pS = some d.strObj := by
    simp [SfOwnedTcStateExtData.heap, d, LkHeapMap.insert, hSNeNm]
  have hDom : ∀ q, (∃ o, d.heap q = some o) ↔ q ∈ [pNm, pS] := fun q => by
    dsimp only [SfOwnedTcStateExtData.heap, d, LkHeapMap.insert]
    by_cases h1 : q = pNm; · subst h1; simp
    by_cases h2 : q = pS; · subst h2; simp [h1]
    simp [h1, h2, LkHeapMap.empty]
  let w2 : Runtime.ProofsLeanObjDec.LkZoneCoreData witRt d.heap [] LkHeapMap.empty 0
      AllocMap.empty 0 :=
    { regs := regs3, live := live2, rm := rm2, addrs := [pNm, pS], dsRest := [], dsCapBytes := 0
    , nd := by simp [List.nodup_cons, Ne.symm hSNeNm], qnd := List.nodup_nil
    , disjHQ := fun _ => Or.inr rfl
    , domH := hDom
    , domQ := fun _ => ⟨(fun ⟨_, h⟩ => by cases h), (fun h => by cases h)⟩
    , delLen := rfl, delLe := Nat.le_refl 0, hMinCap := Nat.le_refl 0, liveObjs := rfl
    , cap0 := fun _ => ⟨rfl, rfl, rfl⟩, capPos := fun h => absurd h (Nat.lt_irrefl 0)
    , extra := fun _ _ h => (by cases h)
    , objWf := (fun q o hqo => by
        rcases hqo with hq | hq
        · have hmem := (hDom q).mp ⟨o, hq⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
          rcases hmem with rfl | rfl
          · rw [hH_nm] at hq; injection hq with hEq; subst hEq
            dsimp only [SfOwnedTcStateExtData.nmObj, d]
            refine ⟨hN0, hNns, hNal, by decide, by simp [live2],
              ⟨by decide, by simp; decide, by simp [lkMaxCtorNumObjs],
                by simp [scalarToBytes_length, show i64.bytes = 8 from rfl], by decide⟩,
              fun _ _ h => by cases h⟩
          · rw [hH_s] at hq; injection hq with hEq; subst hEq
            dsimp only [SfOwnedTcStateExtData.strObj, d]
            refine ⟨hS0, hSns, hSal, by decide, by simp [live2, AllocMap.insert, hSNeNm],
              ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
              fun _ _ h => by cases h⟩
        · cases hq)
    , liveDom := (fun q => by
        constructor
        · intro hlv
          have hmem : q ∈ [pNm, pS] := by
            dsimp only [live2, AllocMap.insert] at hlv
            by_cases h1 : q = pNm; · simp [h1]
            by_cases h2 : q = pS; · simp [h2]
            simp [h1, h2, AllocMap.empty] at hlv
          exact Or.inl hmem
        · intro h
          rcases h with hmem | h | ⟨h0, _⟩ | ⟨_, hE⟩ | ⟨q0, o, lc, hqo, hmpz⟩
          · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
            rcases hmem with rfl | rfl
            · exact ⟨32, by simp [live2]⟩
            · exact ⟨48, by simp [live2, AllocMap.insert, hSNeNm]⟩
          · cases h
          · exact absurd h0 (Nat.lt_irrefl 0)
          · cases hE
          · rcases hqo with hq | hq
            · have hmem := (hDom q0).mp ⟨o, hq⟩
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
              rcases hmem with rfl | rfl
              · rw [hH_nm] at hq; injection hq with hEq; subst hEq; cases hmpz
              · rw [hH_s] at hq; injection hq with hEq; subst hEq; cases hmpz
            · cases hq) }
  have hZone : (LkTwoZoneExtInv witRt d.heap LkPersistMap.empty AllocMap.empty ⋆
      d.structMem witSt witRt 0#64 witEnv ⋆
      lkEnvFullMem witEnv 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆ Rsl) m9 := by
    have hCore : (LkZoneCoreInv witRt d.heap [] LkHeapMap.empty 0 AllocMap.empty ⋆
        (d.structMem witSt witRt 0#64 witEnv ⋆
         lkEnvFullMem witEnv 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆ Rsl)) m9 :=
      Runtime.ProofsLeanObjDec.lkZoneCore_pack w2 (by
        dsimp only [Runtime.ProofsLeanObjDec.LkZoneCoreData.mem, w2, rm2,
          lkDelStackMem, lkHeapObjsMem]
        rw [hH_nm, hH_s]; simp only [↓reduceIte, sep_emp]
        dsimp only [regs3, live2]; fperm hm9)
    have hPEmp : LkPersistMem LkPersistMap.empty = emp := by
      funext m; apply propext; simp only [LkPersistMem, LkPersistMap.empty, emp_iff]
      constructor
      · rintro ⟨ps, _, hd, _, hm⟩
        cases ps with
        | nil => exact emp_iff.mp hm
        | cons x _ => obtain ⟨_, hx⟩ := (hd x).mpr List.mem_cons_self; cases hx
      · intro h
        refine ⟨[], List.nodup_nil, ?_, ?_, emp_iff.mpr h⟩
        · intro p; constructor
          · rintro ⟨_, hx⟩; cases hx
          · intro hm; cases hm
        · intro _ _ hx; cases hx
    have hTz : (LkTwoZoneExtInv witRt d.heap LkPersistMap.empty AllocMap.empty ⋆
        (d.structMem witSt witRt 0#64 witEnv ⋆
         lkEnvFullMem witEnv 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆ Rsl)) m9 :=
      sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by rw [hPEmp, sep_emp]; fperm hCore⟩
    fperm hTz
  exact ⟨m9, d, Rsl, rfl, hZone⟩

/-! ## 4. Reusable Populated-`c0` + Shared-`ngPfx` Step Lemma -/

/-- Reusable step lemma for `witPopCacheAddIndSpec pExpr` (allocating a real 24-B `c0` cache
buffer at `stRaw' + 40`, populating slot 0 with occupied `st = 1#32` via `2× lkIncSpec pExpr`, AND
incrementing `ngPfx.rc` to `≥ 2` via `lkIncSpec ngPfx`, shared by Case 3 and Case 5b!). -/
public theorem witPopCacheAddIndSpec_step_w
    {pExpr stRaw' ctxRaw' opsRaw' declPtr pM pF : BitVec 64}
    {st4 : DecodeSt} {rest4 : Bag} {indTc0 : LkDecodeTcStateData}
    {Fcall : Mem 64 → Prop} {m4 : Mem 64} {K : Post [i32]}
    (hExprPos : 0 < rest4 pExpr)
    (hOpsCtx : ∀ mx, Fcall mx →
      ∃ Ro, (cell64 (opsRaw' + 48#64) ctxRaw' ⋆ Ro) mx)
    (hm4 : (lkDecodeModel.inv witRt st4 (bagAdd LkDecodeEnvData.empty.bag
        (bagAdd indTc0.bag (bagAdd bagEmpty rest4))) ⋆
      LkDecodeEnvData.empty.mem st4 witEnv ⋆ indTc0.mem st4 stRaw' witRt 0#64 witEnv ⋆
      lkSfCtxMem ctxRaw' stRaw' 0#64 pM pF 0#32 0#32 ⋆ sfPlainHookInv st4 bagEmpty ⋆ Fcall) m4)
    (hK : ∀ (irc : BitVec 32) (st5 : DecodeSt) (ex5 : Bag) (indTc' : LkDecodeTcStateData)
        (m5 : Mem 64),
      (irc = 0#32 ∨ irc = 1#32) →
      LkDecodePreservesOn st4 st5 rest4
        (fun q => q = witEnv ∨ q = stRaw' ∨ q = ctxRaw' ∨ q = opsRaw' ∨
          False ∨ ∀ mF, Fcall mF → q ∈ mF) →
      (lkDecodeModel.inv witRt st5 (bagAdd ex5 (bagAdd LkDecodeEnvData.empty.bag
          (bagAdd indTc'.bag (bagAdd bagEmpty rest4)))) ⋆
        LkDecodeEnvData.empty.mem st5 witEnv ⋆ indTc'.mem st5 stRaw' witRt 0#64 witEnv ⋆
        lkSfCtxMem ctxRaw' stRaw' 0#64 pM pF 0#32 0#32 ⋆ sfPlainHookInv st5 bagEmpty ⋆ Fcall) m5 →
      K (irc, ()) m5) :
    witPopCacheAddIndSpec pExpr (witRt, 0#64, witEnv, declPtr, opsRaw', ()) m4 K
      (fun _ _ _ _ => False) := by
  have hRead4 : ∃ R0, (cell64 (opsRaw' + 48#64) ctxRaw' ⋆ cell64 ctxRaw' stRaw' ⋆
      cell64 (stRaw' + 24#64) indTc0.ngPfx ⋆ cell64 (stRaw' + 32#64) indTc0.ngIdx ⋆
      lkExprMapMem (stRaw' + 40#64) indTc0.c0.es indTc0.c0.cap indTc0.c0.len ⋆ R0) m4 := by
    obtain ⟨mFc, mOth, huF, hdF, hFc, hOth⟩ := sep_iff.mp (by fperm hm4 :
      (Fcall ⋆ (lkDecodeModel.inv witRt st4 (bagAdd LkDecodeEnvData.empty.bag
          (bagAdd indTc0.bag (bagAdd bagEmpty rest4))) ⋆
        LkDecodeEnvData.empty.mem st4 witEnv ⋆ indTc0.mem st4 stRaw' witRt 0#64 witEnv ⋆
        lkSfCtxMem ctxRaw' stRaw' 0#64 pM pF 0#32 0#32 ⋆ sfPlainHookInv st4 bagEmpty)) m4)
    obtain ⟨Ro, hOpsCell⟩ := hOpsCtx mFc hFc
    have hm4' := sep_iff.mpr ⟨mFc, mOth, huF, hdF, hOpsCell, hOth⟩
    unfold LkDecodeTcStateData.mem lkNameGenMem lkSfCtxMem at hm4'
    simp only [BitVec.add_assoc, show (24#64 : BitVec 64) + 8#64 = 32#64 by decide] at hm4'
    obtain ⟨mC0, mR0, hu0, hd0, hC0m, hR0⟩ := sep_iff.mp (by fperm hm4' :
      (indTc0.c0.mem st4 (stRaw' + 40#64) ⋆
       (Ro ⋆ cell64 (opsRaw' + 48#64) ctxRaw' ⋆
        lkDecodeModel.inv witRt st4 (bagAdd LkDecodeEnvData.empty.bag
          (bagAdd indTc0.bag (bagAdd bagEmpty rest4))) ⋆
        LkDecodeEnvData.empty.mem st4 witEnv ⋆
        cell64 stRaw' witRt ⋆ cell64 (stRaw' + 8#64) 0#64 ⋆ cell64 (stRaw' + 16#64) witEnv ⋆
        cell64 (stRaw' + 24#64) indTc0.ngPfx ⋆ cell64 (stRaw' + 32#64) indTc0.ngIdx ⋆
        indTc0.c1.mem st4 (stRaw' + 64#64) ⋆ indTc0.c2.mem st4 (stRaw' + 88#64) ⋆
        indTc0.c3.mem st4 (stRaw' + 112#64) ⋆ indTc0.c4.mem st4 (stRaw' + 136#64) ⋆
        indTc0.s0.mem st4 (stRaw' + 160#64) ⋆ indTc0.s1.mem st4 (stRaw' + 184#64) ⋆
        cell64 (stRaw' + 208#64) indTc0.envVer ⋆
        cell64 ctxRaw' stRaw' ⋆ cell64 (ctxRaw' + 8#64) 0#64 ⋆
        cell64 (ctxRaw' + 16#64) pM ⋆ cell64 (ctxRaw' + 24#64) pF ⋆
        cell (t := i32) (ctxRaw' + 32#64) 0#32 ⋆ cell (t := i32) (ctxRaw' + 36#64) 0#32 ⋆
        sfPlainHookInv st4 bagEmpty)) m4)
    unfold LkDecodeExprMapData.mem at hC0m
    by_cases hce : indTc0.c0.es = 0#64
    · rw [ite_eq_left hce] at hC0m
      rw [hce]; have t := sep_iff.mpr ⟨mC0, mR0, hu0, hd0, hC0m.2.2, hR0⟩
      exact ⟨_, by fperm t⟩
    · rw [ite_eq_right hce] at hC0m
      cases htk : indTc0.c0.tokEs with
      | none => rw [htk] at hC0m; exact False.elim hC0m
      | some tok =>
        rw [htk] at hC0m
        have t := sep_iff.mpr ⟨mC0, mR0, hu0, hd0, hC0m.2.2.2, hR0⟩
        exact ⟨_, by fperm t⟩
  obtain ⟨R0, hR0⟩ := hRead4
  refine ⟨ctxRaw', stRaw', indTc0.ngPfx, indTc0.ngIdx, indTc0.c0.es, indTc0.c0.cap,
    indTc0.c0.len, R0, hR0, ?_⟩
  by_cases hce : indTc0.c0.es = 0#64
  · rw [ite_eq_left hce]
    let rts4 := bagAdd LkDecodeEnvData.empty.bag (bagAdd indTc0.bag (bagAdd bagEmpty rest4))
    let F4 := LkDecodeEnvData.empty.mem st4 witEnv ⋆ indTc0.mem st4 stRaw' witRt 0#64 witEnv ⋆
      lkSfCtxMem ctxRaw' stRaw' 0#64 pM pF 0#32 0#32 ⋆ sfPlainHookInv st4 bagEmpty ⋆ Fcall
    refine lkDecodeInv_mheap_malloc ⟨by decide, st4, rts4, F4, by dsimp only [rts4, F4]; fperm hm4,
      fun stO mO hpO hmO => by
        dsimp only; rw [ite_eq_left rfl]
        have hmO' : (lkDecodeModel.inv witRt stO (bagAdd bagEmpty rts4) ⋆
            LkDecodeEnvData.empty.mem stO witEnv ⋆ indTc0.mem stO stRaw' witRt 0#64 witEnv ⋆
            lkSfCtxMem ctxRaw' stRaw' 0#64 pM pF 0#32 0#32 ⋆
            sfPlainHookInv stO bagEmpty ⋆ Fcall) mO := by
          rw [bagAdd_empty_left]; dsimp only [F4] at hmO
          have te := LkDecodeEnvData.empty.preserve (st' := stO)
            (fun _ _ _ hl => hpO.2 _ _ _ hl)
            (by fperm hmO : (LkDecodeEnvData.empty.mem st4 witEnv ⋆ _) mO)
          have tt := sep_mono (P := indTc0.mem st4 stRaw' witRt 0#64 witEnv)
            (fun _ h => lkDecodeTcStateData_preserve_on h (fun _ _ _ _ hl => hpO.2 _ _ _ hl))
            (by fperm te)
          fperm [sfPlainHookInv] tt
        exact hK 1#32 stO bagEmpty indTc0 mO (Or.inr rfl)
          (LkDecodePreservesOn.of_preservesRoots
            (hpO.mono fun _ hq => by dsimp only [rts4, bagAdd]; omega)) hmO',
      fun esBuf stA tokBuf mA hBufNe hp4A hBufLiveA _ hmA => ?_⟩
    dsimp only; rw [ite_eq_right hBufNe]
    have h24 : (24#64 : BitVec 64).toNat = 24 := rfl
    rw [h24] at hBufLiveA hmA
    have hNgPos : 0 < rts4 indTc0.ngPfx := by
      dsimp only [rts4, LkDecodeTcStateData.bag, bagAdd, bagSingle]; simp; omega
    refine lkDecodeInv_inc ⟨witRt, stA, rts4,
      region esBuf 24 ⋆ lkDecodeModel.rawSlack esBuf 24 tokBuf ⋆ F4,
      hNgPos, by fperm hmA, fun stB mB hpAB hmB => ?_⟩
    have hExprPosB : 0 < bagAdd (bagSingle indTc0.ngPfx) rts4 pExpr := by
      dsimp only [rts4, bagAdd]; omega
    refine lkDecodeInv_inc ⟨witRt, stB, bagAdd (bagSingle indTc0.ngPfx) rts4,
      region esBuf 24 ⋆ lkDecodeModel.rawSlack esBuf 24 tokBuf ⋆ F4,
      hExprPosB, by fperm hmB, fun stC mC hpBC hmC => ?_⟩
    have hExprPosC : 0 < bagAdd (bagSingle pExpr) (bagAdd (bagSingle indTc0.ngPfx) rts4) pExpr := by
      dsimp only [rts4, bagAdd, bagSingle]; simp; omega
    refine lkDecodeInv_inc ⟨witRt, stC,
      bagAdd (bagSingle pExpr) (bagAdd (bagSingle indTc0.ngPfx) rts4),
      region esBuf 24 ⋆ lkDecodeModel.rawSlack esBuf 24 tokBuf ⋆ F4,
      hExprPosC, by fperm hmC, fun stD mD hpCD hmD => ?_⟩
    have hp4D : lkDecodeModel.PreservesRoots st4 stD rts4 :=
      hp4A.trans (hpAB.trans ((hpBC.mono fun _ hq => by dsimp only [bagAdd]; omega).trans
        (hpCD.mono fun _ hq => by dsimp only [bagAdd]; omega)))
    have hBufLiveD : lkDecodeModel.rawLive stD esBuf 24 tokBuf :=
      hpCD.2 esBuf 24 tokBuf (hpBC.2 esBuf 24 tokBuf (hpAB.2 esBuf 24 tokBuf hBufLiveA))
    have hs1 := wit_region_split (a := esBuf) (n₁ := 8) (n₂ := 16) (by decide) (m := mD)
      (by fperm hmD)
    have hs2 := wit_region_split (a := esBuf + 8#64) (n₁ := 8) (n₂ := 8) (by decide) (m := mD)
      (by fperm hs1)
    have hs3 := wit_region_split (a := esBuf + 16#64) (n₁ := 4) (n₂ := 4) (by decide) (m := mD)
      (by simp only [BitVec.add_assoc] at hs2; fperm hs2)
    obtain ⟨s0, hS0⟩ := sep_ex_l.mp (sep_mono (P := region esBuf 8)
      (fun _ h => region_to_cell_bits (b := 8) h)
      (by simp only [BitVec.add_assoc] at hs3; fperm hs3))
    obtain ⟨s1, hS1⟩ := sep_ex_l.mp (sep_mono (P := region (esBuf + 8#64) 8)
      (fun _ h => region_to_cell_bits (b := 8) h) (by fperm hS0))
    obtain ⟨s2, hS2⟩ := sep_ex_l.mp (sep_mono (P := region (esBuf + 16#64) 4)
      (fun _ h => region_to_cell_bits (b := 4) h) (by fperm hS1))
    obtain ⟨s3, hS3⟩ := sep_ex_l.mp (sep_mono (P := region (esBuf + 20#64) 4)
      (fun _ h => region_to_cell_bits (b := 4) h) (by fperm hS2))
    let tcRest : Mem 64 → Prop :=
      cell64 stRaw' witRt ⋆ cell64 (stRaw' + 8#64) 0#64 ⋆ cell64 (stRaw' + 16#64) witEnv ⋆
      lkNameGenMem (stRaw' + 24#64) indTc0.ngPfx indTc0.ngIdx ⋆
      indTc0.c1.mem st4 (stRaw' + 64#64) ⋆ indTc0.c2.mem st4 (stRaw' + 88#64) ⋆
      indTc0.c3.mem st4 (stRaw' + 112#64) ⋆ indTc0.c4.mem st4 (stRaw' + 136#64) ⋆
      indTc0.s0.mem st4 (stRaw' + 160#64) ⋆ indTc0.s1.mem st4 (stRaw' + 184#64) ⋆
      cell64 (stRaw' + 208#64) indTc0.envVer
    have hC0Decomp : indTc0.c0.slots = [] ∧
        (cell64 esBuf s0 ⋆ cell64 (esBuf + 8#64) s1 ⋆
         cell (t := i32) (esBuf + 16#64) s2 ⋆ cell (t := i32) (esBuf + 20#64) s3 ⋆
         lkExprMapMem (stRaw' + 40#64) 0#64 indTc0.c0.cap indTc0.c0.len ⋆
         (tcRest ⋆ lkDecodeModel.rawSlack esBuf 24 tokBuf ⋆
          lkDecodeModel.inv witRt stD (bagAdd (bagSingle pExpr) (bagAdd (bagSingle pExpr)
            (bagAdd (bagSingle indTc0.ngPfx) rts4))) ⋆
          LkDecodeEnvData.empty.mem st4 witEnv ⋆
          lkSfCtxMem ctxRaw' stRaw' 0#64 pM pF 0#32 0#32 ⋆
          sfPlainHookInv st4 bagEmpty ⋆ Fcall)) mD := by
      dsimp only [F4] at hS3; unfold LkDecodeTcStateData.mem at hS3
      obtain ⟨mC0, mR0, hu0, hd0, hC0m, hR0⟩ := sep_iff.mp (by dsimp only [tcRest]; fperm hS3 :
        (indTc0.c0.mem st4 (stRaw' + 40#64) ⋆
         (cell (t := i64) esBuf s0 ⋆ cell (t := i64) (esBuf + 8#64) s1 ⋆
          cell (t := i32) (esBuf + 16#64) s2 ⋆ cell (t := i32) (esBuf + 20#64) s3 ⋆
          tcRest ⋆ lkDecodeModel.rawSlack esBuf 24 tokBuf ⋆
          lkDecodeModel.inv witRt stD (bagAdd (bagSingle pExpr) (bagAdd (bagSingle pExpr)
            (bagAdd (bagSingle indTc0.ngPfx) rts4))) ⋆
          LkDecodeEnvData.empty.mem st4 witEnv ⋆
          lkSfCtxMem ctxRaw' stRaw' 0#64 pM pF 0#32 0#32 ⋆
          sfPlainHookInv st4 bagEmpty ⋆ Fcall)) mD)
      unfold LkDecodeExprMapData.mem at hC0m; rw [ite_eq_left hce] at hC0m
      have t := sep_iff.mpr ⟨mC0, mR0, hu0, hd0, hC0m.2.2, hR0⟩
      have t' : (cell (t := i64) esBuf s0 ⋆ cell (t := i64) (esBuf + 8#64) s1 ⋆
          cell (t := i32) (esBuf + 16#64) s2 ⋆ cell (t := i32) (esBuf + 20#64) s3 ⋆
          lkExprMapMem (stRaw' + 40#64) 0#64 indTc0.c0.cap indTc0.c0.len ⋆
          (tcRest ⋆ lkDecodeModel.rawSlack esBuf 24 tokBuf ⋆
           lkDecodeModel.inv witRt stD (bagAdd (bagSingle pExpr) (bagAdd (bagSingle pExpr)
             (bagAdd (bagSingle indTc0.ngPfx) rts4))) ⋆
           LkDecodeEnvData.empty.mem st4 witEnv ⋆
           lkSfCtxMem ctxRaw' stRaw' 0#64 pM pF 0#32 0#32 ⋆
           sfPlainHookInv st4 bagEmpty ⋆ Fcall)) mD := by fperm t
      exact ⟨hC0m.1, t'⟩
    obtain ⟨hC0SlotsNil, hSplitC0⟩ := hC0Decomp
    refine ⟨s0, s1, s2, s3, _, hSplitC0, fun m5 hm5 => ?_⟩
    let c0' : LkDecodeExprMapData :=
      { es := esBuf, cap := 1#64, len := 1#64
      , slots := [{ key := pExpr, val := pExpr, kh := 0#32, st := 1#32 }]
      , tokEs := some tokBuf }
    let indTc' : LkDecodeTcStateData := { indTc0 with c0 := c0' }
    have hPackC0 : ∀ mx, (lkExprMapMem (stRaw' + 40#64) esBuf 1#64 1#64 ⋆
        cell64 esBuf pExpr ⋆ cell64 (esBuf + 8#64) pExpr ⋆
        cell (t := i32) (esBuf + 16#64) 0#32 ⋆ cell (t := i32) (esBuf + 20#64) 1#32 ⋆
        lkDecodeModel.rawSlack esBuf 24 tokBuf) mx →
        c0'.mem stD (stRaw' + 40#64) mx := fun mx hmx => by
      unfold LkDecodeExprMapData.mem; dsimp only [c0']; rw [ite_eq_right hBufNe]
      refine ⟨rfl, by decide, by simpa using hBufLiveD, ?_⟩
      rw [show (1#64 : BitVec 64).toNat * 24 = 24 from rfl]
      unfold lkExprMapSlotsMem LkExprMapSlot.atPtr; simp only [lkExprMapSlotsMem, sep_emp]
      fperm hmx
    have hC0Mem' := sep_mono hPackC0 (by fperm hm5)
    have hBagD : bagAdd (bagSingle pExpr) (bagAdd (bagSingle pExpr)
          (bagAdd (bagSingle indTc0.ngPfx) rts4)) =
        bagAdd (bagSingle indTc0.ngPfx) (bagAdd LkDecodeEnvData.empty.bag
          (bagAdd indTc'.bag (bagAdd bagEmpty rest4))) := by
      funext q
      have hC0Old : indTc0.c0.bag q = 0 := by
        simp [LkDecodeExprMapData.bag, hC0SlotsNil, bagOfExprMapSlots, bagEmpty]
      have hC0New : c0'.bag q = bagAdd (bagSingle pExpr) (bagSingle pExpr) q := by
        simp [c0', LkDecodeExprMapData.bag, bagOfExprMapSlots, bagAdd, bagEmpty]
      dsimp only [rts4, indTc', LkDecodeTcStateData.bag, bagAdd]
      rw [hC0Old, hC0New]; dsimp only [bagAdd]; omega
    rw [hBagD] at hC0Mem'
    have tE := LkDecodeEnvData.empty.preserve (st' := stD) (fun _ _ _ hl => hp4D.2 _ _ _ hl)
      (by fperm hC0Mem' : (LkDecodeEnvData.empty.mem st4 witEnv ⋆ _) m5)
    dsimp only [tcRest] at tE
    have t1 := indTc0.c1.preserve (st' := stD) (fun _ _ _ hl => hp4D.2 _ _ _ hl) (by fperm tE)
    have t2 := indTc0.c2.preserve (st' := stD) (fun _ _ _ hl => hp4D.2 _ _ _ hl) (by fperm t1)
    have t3 := indTc0.c3.preserve (st' := stD) (fun _ _ _ hl => hp4D.2 _ _ _ hl) (by fperm t2)
    have t4 := indTc0.c4.preserve (st' := stD) (fun _ _ _ hl => hp4D.2 _ _ _ hl) (by fperm t3)
    have t5 := indTc0.s0.preserve (st' := stD) (fun _ _ _ hl => hp4D.2 _ _ _ hl) (by fperm t4)
    have t6 := indTc0.s1.preserve (st' := stD) (fun _ _ _ hl => hp4D.2 _ _ _ hl) (by fperm t5)
    have hTcMem5 : (lkDecodeModel.inv witRt stD (bagAdd (bagSingle indTc0.ngPfx)
          (bagAdd LkDecodeEnvData.empty.bag (bagAdd indTc'.bag (bagAdd bagEmpty rest4)))) ⋆
        LkDecodeEnvData.empty.mem stD witEnv ⋆ indTc'.mem stD stRaw' witRt 0#64 witEnv ⋆
        lkSfCtxMem ctxRaw' stRaw' 0#64 pM pF 0#32 0#32 ⋆
        sfPlainHookInv stD bagEmpty ⋆ Fcall) m5 := by
      unfold LkDecodeTcStateData.mem; dsimp only [indTc']; fperm [sfPlainHookInv] t6
    exact hK 0#32 stD (bagSingle indTc0.ngPfx) indTc' m5 (Or.inl rfl)
      (LkDecodePreservesOn.of_preservesRoots
        (hp4D.mono fun _ hq => by dsimp only [rts4, bagAdd]; omega)) hTcMem5
  · rw [ite_eq_right hce]
    have hm4' : (lkDecodeModel.inv witRt st4 (bagAdd bagEmpty (bagAdd LkDecodeEnvData.empty.bag
          (bagAdd indTc0.bag (bagAdd bagEmpty rest4)))) ⋆
        LkDecodeEnvData.empty.mem st4 witEnv ⋆ indTc0.mem st4 stRaw' witRt 0#64 witEnv ⋆
        lkSfCtxMem ctxRaw' stRaw' 0#64 pM pF 0#32 0#32 ⋆
        sfPlainHookInv st4 bagEmpty ⋆ Fcall) m4 := by
      rw [bagAdd_empty_left]; exact hm4
    exact hK 0#32 st4 bagEmpty indTc0 m4 (Or.inl rfl) (LkDecodePreservesOn.refl _ _ _) hm4'

/-! ## Direct `#assert_std3` Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 witRt
#assert_std3 witEnv
#assert_std3 witCtx
#assert_std3 witSt
#assert_std3 witErr
#assert_std3 witIndName
#assert_std3 witFalseIndType
#assert_std3 witFalseIndDecl
#assert_std3 witRo
#assert_std3 witPopCacheAddIndSpec
#assert_std3 witPopCacheAddIndSpec_mono
#assert_std3 witAddIndEnv
#assert_std3 witNestedCoreEnv
#assert_std3 witRejMalformedCalleeEnv
#assert_std3 witRejNestedCalleeEnv
#assert_std3 witRo_ind_match
#assert_std3 witRo_ad_match
#assert_std3 witAddIndEnv_has_all
#assert_std3 wit_run_sound
#assert_std3 lkLeanEnvAddInductiveSpec_mono_w
#assert_std3 lkSfAdAddInductiveRunSpec_mono_wit
#assert_std3 lkEnvAddInductiveSpec_mono_w
#assert_std3 wit_nested_env_sound
#assert_std3 region_replace_w
#assert_std3 wit_region_split
#assert_std3 wit_region_merge
#assert_std3 lkDecodeInv_of_empty_w
#assert_std3 wit_oom_mem_exists
#assert_std3 wit_ind_mem_exists
#assert_std3 wit_post_tcInit_mem_exists
#assert_std3 witPopCacheAddIndSpec_step_w

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeWitnessBase
