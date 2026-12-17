/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `DefEq` Delta, `try_unfold_proj_app`, & Post-Delta Soundness (`SingleFile/UnivTcDefEqDeltaWp`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) Wave-B `SF-2db` closure proving the
**SECOND HALF** of `EngineWpFullCic3.TcLowerDefEqInv` backed by `SingleFile/UnivHeapDen.lean`
(`LkLiveHeapInvCore`, `LkLiveHeapInv`, `LkConcreteHeapDen`, `LkHeapLeOn S`, `HeapClosed H0 S`)
and the real compiled specs in `TypeChecker/EngineWpDefEq{,2,3}.lean`, `EngineWpCore2.lean`, and
`EngineWpState2.lean`:

1. **`TcLowerDefEqDeltaPart`**:
   - `lazy_delta_step_realizes` (exact verbatim `TcLowerDefEqInv` field) &
     `lazy_delta_step_realizes_strong` (preserving `(a1, b1)` reduction invariants on ALL `st`,
     including `st = 3#32` / `LK_DELTA_DEF_DIFF`),
   - `lazy_delta_proj_realizes_strong` (walking compiled `leanTcLazyDeltaProjReductionSpec` +
     `leanTcLazyDeltaProjLoop` by fuel induction using `lazy_delta_step_realizes_strong`),
   - `try_unfold_proj_app_realizes` (walking compiled `leanTcTryUnfoldProjAppSpec`),
   - `const_after_delta_ok`, `fvar_after_delta_ok`, `proj_match_after_delta_ok` (exact verbatim
     `TcLowerDefEqInv` fields walking the post-delta continuations of `leanTcDefEqCoreAfterDelta`).
2. **Concrete `LkLiveHeapInv` / `LkHeapLeOn S` Discharge**:
   - `TcDeltaLowerOps` (minimal concrete lower-layer extern interface),
   - `TcLiveHeapBacked` & `TcLiveDeltaExterns` (connecting `LkLiveHeapInv` directly to the real
     compiled specs `lkCtorGetSpec`, `lkNameEqSpec`, `lkNatBeqRoSpec`, `lkExprGetAppFnSpec`,
     `lkCinfoCValFieldSpec 0`, `lkCinfoHintsSpec`, `lkRhCompareSpec`, `lkRhIsTagSpec 2#32`,
     `lkTcLevelListEquivSpec`, `lkTcIsDeltaSpec`),
   - `toTcDenOn` & `tcLiveHeapBacked_of_heapLeOn` (footprint-scoped `LkHeapLeOn S H0 H` +
     `HeapClosed H0 S` instantiation via `SingleFile/UnivHeapDen.lean`),
   - `tcDeltaLowerOps_of_liveHeap`, `tcLowerDefEqDeltaPart_of_lower`,
     `tcLowerDefEqDeltaPart_of_liveHeap`, and `tcLowerDefEqDeltaPart_of_heapLeOn`.
3. **Closed `lkTcFullRecEnv` Rank-4/Rank-5 Composition & Candid Obstruction Theorem**:
   - `rank4_lazyDeltaStep_strong` & `rank5_lazyDeltaProj_strong` directly on `lkTcFullRecEnv Γext`,
   - `TcLowerDefEqDeltaPart.assemble_tcLowerDefEqInv` (clean assembly with `SF-2c`'s prefix),
   - `lazy_delta_proj_realizes_st3_obstruction`: formal `0`-`sorry` proof that the legacy
     `st ≠ 3#32 →` guard in `EngineWpFullCic3.lean:347` makes the unfixed
     `TcLowerDefEqInv.lazy_delta_proj_realizes` unprovable on any non-vacuous `TrProj` state with
     `tc->fuel ≠ 0#64` (because `leanTcLazyDeltaProjLoop` calls `lk_tc_reduce_proj_core` and
     `lean__tc_is_def_eq_core` on `st = 1#32 ∨ st = 3#32`!), while `lazy_delta_proj_realizes_strong`
     closes it completely once `EngineWpFullCic3.lean:328,347` drops `st ≠ 3#32 →`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWp

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.FC LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcDefEqDeltaWp leaked arch imports: {arch.toList}"

/-! ## 0. Internal `ExtSub` Dispatch & CPS Combinator Helpers -/

private theorem ext_mem_by_anyD (ex : Extern)
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true) :
    ex ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm, as, rs⟩
  rcases ex with ⟨nm', as', rs'⟩
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
  exact he

private theorem cCall_extD {Γext Γc : Env} (hext : ExtSub Γext Γc)
    {nm : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {cont : Post bs}
    (h : Γext nm as bs xs m cont (fun _ _ _ _ => False))
    (hex : (lkTcFullRecExterns.any fun e =>
      e.name == nm && Ty.listBeq e.as as && Ty.listBeq e.rs bs) = true) :
    cCall Γc nm as bs xs cont m :=
  ⟨cont, hext (Extern.mk nm as bs) (ext_mem_by_anyD _ hex) xs m cont (fun _ _ _ _ => False) h,
    fun _ _ hq => hq⟩

private theorem cCall_direct {Γc : Env} {nm : Sym} {as bs : List Ty} {xs : Tup Val as}
    {m : Mem 64} {cont : Post bs} (h : Γc nm as bs xs m cont (fun _ _ _ _ => False)) :
    cCall Γc nm as bs xs cont m :=
  ⟨cont, h, fun _ _ hq => hq⟩

local macro "ecallD" hext:ident h:term : tactic =>
  `(tactic| (refine cCall_extD $hext ($h) (by decide)))

local macro "mlistD" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem extFail_inv {env lkenv tc inv den M Γext Γc}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext) (hext : ExtSub Γext Γc)
    {fl : Nat} {Δ : VLCtx} {lps : List LkName} {c : BitVec 32} {e1 e2 nm : BitVec 64}
    {m : Mem 64} {cont : BitVec 32 → Mem 64 → Prop}
    (hm : inv Δ lps fl m) (hcont : ∀ ec m', inv Δ lps fl m' → cont ec m') :
    mTcFail Γc tc c e1 e2 nm cont m := by
  dsimp only [mTcFail]
  ecallD hext hs.setErr_ok Δ lps fl c e1 e2 nm m _ hm fun m1 hm1 =>
    let ⟨err, R, hme⟩ := hs.inv_err Δ lps fl m1 hm1
    ⟨err, R, hme, hcont _ m1 hm1⟩

private theorem extErrCode_inv {env lkenv tc inv den M Γext Γc}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext) (hext : ExtSub Γext Γc)
    {fl : Nat} {Δ : VLCtx} {lps : List LkName} {fb : BitVec 32} {m : Mem 64}
    {cont : BitVec 32 → Mem 64 → Prop}
    (hm : inv Δ lps fl m) (hcont : ∀ ec m', inv Δ lps fl m' → cont ec m') :
    mTcErrCode Γc tc fb cont m := by
  obtain ⟨err, R, hme⟩ := hs.inv_err Δ lps fl m hm
  refine ⟨err, R, hme, ?_⟩; dsimp only
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he]; exact hcont err m hm
  · rw [ite_eq_right he]; exact extFail_inv hs hext hm hcont

private theorem extAdoptTcRes_inv {env lkenv tc inv den M Γext Γc}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext) (hext : ExtSub Γext Γc)
    {fl : Nat} {Δ : VLCtx} {lps : List LkName} {rt raw : BitVec 64} {m : Mem 64}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hm : inv Δ lps fl m) (herr : ∀ ec m', inv Δ lps fl m' → onErr ec m')
    (hok : raw ≠ 0#64 → onOk raw m) :
    mAdoptTcRes Γc rt tc raw onErr onOk m := by
  obtain ⟨e1, R1, hme1⟩ := hs.inv_err Δ lps fl m hm
  refine ⟨e1, R1, hme1, ?_⟩; dsimp only
  by_cases he : e1 ≠ 0#32
  · rw [ite_eq_left he]
    by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr]
      ecallD hext hs.dec_ok Δ lps fl rt raw m _ hm fun _ m2 hm2 =>
        let ⟨e2, R2, hme2⟩ := hs.inv_err Δ lps fl m2 hm2
        ⟨e2, R2, hme2, herr e2 m2 hm2⟩
    · rw [ite_eq_right hr]; exact herr e1 m hm
  · rw [ite_eq_right he]
    by_cases hr0 : raw = 0#64
    · rw [ite_eq_left hr0]; exact extFail_inv hs hext hm herr
    · rw [ite_eq_right hr0]; exact hok hr0

private theorem extAdoptTcOptRes_inv {env lkenv tc inv den M Γext Γc}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext) (hext : ExtSub Γext Γc)
    {fl : Nat} {Δ : VLCtx} {lps : List LkName} {rt raw : BitVec 64} {m : Mem 64}
    {onErr : BitVec 32 → Mem 64 → Prop} {onNone : Mem 64 → Prop}
    {onSome : BitVec 64 → Mem 64 → Prop}
    (hm : inv Δ lps fl m) (herr : ∀ ec m', inv Δ lps fl m' → onErr ec m')
    (hnone : onNone m) (hsome : raw ≠ 0#64 → onSome raw m) :
    mAdoptTcOptRes Γc rt tc raw onErr onNone onSome m := by
  obtain ⟨e1, R1, hme1⟩ := hs.inv_err Δ lps fl m hm
  refine ⟨e1, R1, hme1, ?_⟩; dsimp only
  by_cases he : e1 ≠ 0#32
  · rw [ite_eq_left he]
    by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr]
      ecallD hext hs.dec_ok Δ lps fl rt raw m _ hm fun _ m2 hm2 =>
        let ⟨e2, R2, hme2⟩ := hs.inv_err Δ lps fl m2 hm2
        ⟨e2, R2, hme2, herr e2 m2 hm2⟩
    · rw [ite_eq_right hr]; exact herr e1 m hm
  · rw [ite_eq_right he]
    by_cases hr0 : raw = 0#64
    · rw [ite_eq_left hr0]; exact hnone
    · rw [ite_eq_right hr0]; exact hsome hr0

private theorem extDec1N_inv {env lkenv tc inv den M Γext Γc}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext) (hext : ExtSub Γext Γc)
    {fl : Nat} {Δ : VLCtx} {lps : List LkName} {rt : BitVec 64} {cont : Mem 64 → Prop} :
    ∀ (n : Nat) {m : Mem 64}, inv Δ lps fl m → (∀ m', inv Δ lps fl m' → cont m') →
      cDec1N Γc rt n cont m
  | 0, _, hm, hc => hc _ hm
  | n + 1, _, hm, hc => by
      dsimp only [cDec1N]
      ecallD hext hs.dec_ok Δ lps fl rt 1#64 _ _ hm fun _ m1 hm1 =>
        extDec1N_inv hs hext n hm1 hc

private theorem extPsetInsert_inv {env lkenv tc inv den M Γext Γc}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext) (hext : ExtSub Γext Γc)
    {fl : Nat} {Δ : VLCtx} {lps : List LkName} {rt ps a b : BitVec 64} {m : Mem 64}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Mem 64 → Prop}
    (hm : inv Δ lps fl m)
    (hErr : ∀ ec m', inv Δ lps fl m' → onErr ec m')
    (hOk : ∀ m', inv Δ lps fl m' → onOk m') :
    mTcPsetInsert Γc rt tc ps a b onErr onOk m := by
  dsimp only [mTcPsetInsert, mTcStPool, mRd64]
  obtain ⟨st, R1, h1, _, _, _, pool, R3, h3, _, _, _, _⟩ := hs.inv_ptrs Δ lps fl m hm
  refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
  ecallD hext hs.psetInsert_ok Δ lps fl rt pool ps a b m _ hm fun (r, ()) m1 hm1 => ?_
  dsimp only
  by_cases hr2 : r = 2#32
  · rw [ite_eq_left hr2]; exact extFail_inv hs hext hm1 hErr
  · rw [ite_eq_right hr2]; exact hOk m1 hm1

private theorem extUnfoldWhnfCore_inv {env lkenv tc inv den M Γext Γc}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext) (hext : ExtSub Γext Γc)
    {k : Nat} {Δ : VLCtx} {lps : List LkName} {rt x : BitVec 64} {x' T : VExpr} {m : Mem 64}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hm : inv Δ lps k m) (hdx : denVOf env lkenv lps den.expr Δ x x')
    (hxT : env.HasType lps.length Δ.toVCtx x' T)
    (hWhnfCore : ∀ {z z' Tz cr' cp' m' Q'}, inv Δ lps k m' →
      denVOf env lkenv lps den.expr Δ z z' → env.HasType lps.length Δ.toVCtx z' Tz →
      (∀ r m'', inv Δ lps k m'' →
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx z' r' Tz) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf_core" t2ii t1 (tc, z, cr', cp', ()) m' Q' (fun _ _ _ _ => False))
    (hErr : ∀ ec m', inv Δ lps k m' → onErr ec m')
    (hOk : ∀ w m', inv Δ lps k m' →
      (∃ w', denVOf env lkenv lps den.expr Δ w w' ∧
        env.IsDefEq lps.length Δ.toVCtx x' w' T) → onOk w m') :
    mTcUnfoldWhnfCore Γc rt tc x onErr onOk m := by
  dsimp only [mTcUnfoldWhnfCore]
  ecallD hext hs.unfoldDef_sound Δ lps k x x' T m _ hm hdx hxT fun rawU m1 hm1 hunf => ?_
  refine extAdoptTcRes_inv hs hext hm1 hErr fun hu0 => ?_
  obtain ⟨u', hdu, hEqU⟩ := hunf hu0
  refine cCall_direct (hWhnfCore hm1 hdu hEqU.refl_r fun rawW m2 hm2 hwhnf => ?_)
  refine extAdoptTcRes_inv hs hext hm2
    (fun ec m' hm' => by
      ecallD hext hs.dec_ok Δ lps k rt rawU m' _ hm' fun _ m3 hm3 => hErr ec m3 hm3)
    fun hw0 => ?_
  obtain ⟨w', hdw, hEqW⟩ := hwhnf hw0
  ecallD hext hs.dec_ok Δ lps k rt rawU m2 _ hm2 fun _ m3 hm3 =>
    hOk rawW m3 hm3 ⟨w', hdw, .trans hEqU hEqW⟩

public section

/-! ## 1. Second Half of `TcLowerDefEqInv` (`TcLowerDefEqDeltaPart`) -/

/-- **Second Half (`SF-2db`) of `EngineWpFullCic3.TcLowerDefEqInv`**:
holds ALL `lazy_delta*`, `try_unfold_proj_app`, and post-delta `const`/`fvar`/`proj` contracts
(strictly disjoint from `SF-2c`'s prefix fields):
- `lazy_delta_step_realizes` (exact verbatim `TcLowerDefEqInv.lazy_delta_step_realizes`),
- `lazy_delta_step_realizes_strong` (preserving `(a1, b1)` reduction invariants on ALL `st`,
  including `st = 3#32` / `LK_DELTA_DEF_DIFF`),
- `lazy_delta_proj_realizes_strong` (matching `EngineWpFullCic3.lean:335-375` with the 1-line
  `st ≠ 3#32` fix on `hStep`, directly discharged by `lazy_delta_step_realizes_strong`!),
- `try_unfold_proj_app_realizes` (walking compiled `leanTcTryUnfoldProjAppSpec`),
- `const_after_delta_ok`, `fvar_after_delta_ok`, `proj_match_after_delta_ok` (exact verbatim
  `TcLowerDefEqInv` fields). -/
structure TcLowerDefEqDeltaPart (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (inv : VLCtx → List LkName → Nat → Mem 64 → Prop)
    (den : TcDen) (Γext : Env) : Prop where
  lazy_delta_step_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps rt a b a' b' A Ts m Q}, inv Δ lps k m →
    denVOf env lkenv lps den.expr Δ a a' → denVOf env lkenv lps den.expr Δ b b' →
    env.HasType lps.length Δ.toVCtx a' A → env.HasType lps.length Δ.toVCtx b' Ts →
    (∀ {x y x' y' T m' Q'}, inv Δ lps k m' →
      denVOf env lkenv lps den.expr Δ x x' → denVOf env lkenv lps den.expr Δ y y' →
      env.HasType lps.length Δ.toVCtx x' T → (∃ Ty, env.HasType lps.length Δ.toVCtx y' Ty) →
      (∀ ok r err m'', inv Δ lps k m'' →
        (ok = true → r = 1#32 → env.IsDefEq lps.length Δ.toVCtx x' y' T) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_quick_is_def_eq" t4 tExpU (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {x x' T cr' cp' m' Q'}, inv Δ lps k m' →
      denVOf env lkenv lps den.expr Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ r m'', inv Δ lps k m'' →
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf_core" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {x y x' y' T m' Q'}, inv Δ lps k m' →
      SameAppHead lps den.expr x y →
      denVOf env lkenv lps den.expr Δ x x' → denVOf env lkenv lps den.expr Δ y y' →
      env.HasType lps.length Δ.toVCtx x' T → (∃ Ty, env.HasType lps.length Δ.toVCtx y' Ty) →
      (∀ ok eq err m'', inv Δ lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx x' y' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq_args" t4 tExpB (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {x x' T m' Q'}, inv Δ lps k m' →
      denVOf env lkenv lps den.expr Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ ok hv r err m'', inv Δ lps k m'' →
        (ok = true → hv = true → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_try_unfold_proj_app" t3 tExpOE (rt, tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ a1 b1 st err m', inv Δ lps k m' →
      (err = 0#32 →
        (st = 2#32 → env.IsDefEq lps.length Δ.toVCtx a' b' A) ∧
        (st ≠ 2#32 → st ≠ 3#32 →
          ∃ a1' b1', denVOf env lkenv lps den.expr Δ a1 a1' ∧
            denVOf env lkenv lps den.expr Δ b1 b1' ∧
            env.IsDefEq lps.length Δ.toVCtx a' a1' A ∧
            env.IsDefEq lps.length Δ.toVCtx b' b1' Ts)) →
      Q (a1, b1, st, err, ()) m') →
    leanTcLazyDeltaReductionStepSpec Γc (rt, tc, a, b, ()) m Q (fun _ _ _ _ => False)
  lazy_delta_step_realizes_strong : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps rt a b a' b' A Ts m Q}, inv Δ lps k m →
    denVOf env lkenv lps den.expr Δ a a' → denVOf env lkenv lps den.expr Δ b b' →
    env.HasType lps.length Δ.toVCtx a' A → env.HasType lps.length Δ.toVCtx b' Ts →
    (∀ {x y x' y' T m' Q'}, inv Δ lps k m' →
      denVOf env lkenv lps den.expr Δ x x' → denVOf env lkenv lps den.expr Δ y y' →
      env.HasType lps.length Δ.toVCtx x' T → (∃ Ty, env.HasType lps.length Δ.toVCtx y' Ty) →
      (∀ ok r err m'', inv Δ lps k m'' →
        (ok = true → r = 1#32 → env.IsDefEq lps.length Δ.toVCtx x' y' T) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_quick_is_def_eq" t4 tExpU (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {x x' T cr' cp' m' Q'}, inv Δ lps k m' →
      denVOf env lkenv lps den.expr Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ r m'', inv Δ lps k m'' →
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf_core" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {x y x' y' T m' Q'}, inv Δ lps k m' →
      SameAppHead lps den.expr x y →
      denVOf env lkenv lps den.expr Δ x x' → denVOf env lkenv lps den.expr Δ y y' →
      env.HasType lps.length Δ.toVCtx x' T → (∃ Ty, env.HasType lps.length Δ.toVCtx y' Ty) →
      (∀ ok eq err m'', inv Δ lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx x' y' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq_args" t4 tExpB (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {x x' T m' Q'}, inv Δ lps k m' →
      denVOf env lkenv lps den.expr Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ ok hv r err m'', inv Δ lps k m'' →
        (ok = true → hv = true → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_try_unfold_proj_app" t3 tExpOE (rt, tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ a1 b1 st err m', inv Δ lps k m' →
      (err = 0#32 →
        (st = 2#32 → env.IsDefEq lps.length Δ.toVCtx a' b' A) ∧
        (∃ a1' b1', denVOf env lkenv lps den.expr Δ a1 a1' ∧
          denVOf env lkenv lps den.expr Δ b1 b1' ∧
          env.IsDefEq lps.length Δ.toVCtx a' a1' A ∧
          env.IsDefEq lps.length Δ.toVCtx b' b1' Ts)) →
      Q (a1, b1, st, err, ()) m') →
    leanTcLazyDeltaReductionStepSpec Γc (rt, tc, a, b, ()) m Q (fun _ _ _ _ => False)
  lazy_delta_proj_realizes_strong : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps rt te se sn idx snN idxN teE seE tN' sN' A Ts m Q}, inv Δ lps k m →
    den.expr te teE → den.expr se seE → den.name sn snN → den.nat idx idxN →
    TrExprS env lkenv lps Δ (.proj snN idxN teE) tN' →
    TrExprS env lkenv lps Δ (.proj snN idxN seE) sN' →
    env.HasType lps.length Δ.toVCtx tN' A → env.HasType lps.length Δ.toVCtx sN' Ts →
    (∀ {k' a b a' b' T1 T2 m' Q'}, k' ≤ k → inv Δ lps k' m' →
      denVOf env lkenv lps den.expr Δ a a' → denVOf env lkenv lps den.expr Δ b b' →
      env.HasType lps.length Δ.toVCtx a' T1 → env.HasType lps.length Δ.toVCtx b' T2 →
      (∀ a1 b1 st err m'', inv Δ lps k' m'' →
        (err = 0#32 →
          (st = 2#32 → env.IsDefEq lps.length Δ.toVCtx a' b' T1) ∧
          (∃ a1' b1', denVOf env lkenv lps den.expr Δ a1 a1' ∧
            denVOf env lkenv lps den.expr Δ b1 b1' ∧
            env.IsDefEq lps.length Δ.toVCtx a' a1' T1 ∧
            env.IsDefEq lps.length Δ.toVCtx b' b1' T2)) →
        Q' (a1, b1, st, err, ()) m'') →
      Γc "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes (rt, tc, a, b, ()) m' Q'
        (fun _ _ _ _ => False)) →
    (∀ {k' c sn0 idx0 snN0 idxN0 inner' innerTy c' proj' projTy T m' Q'}, k' ≤ k →
      inv Δ lps k' m' →
      denVOf env lkenv lps den.expr Δ c c' → den.name sn0 snN0 → idx0.toNat = idxN0 →
      env.IsDefEq lps.length Δ.toVCtx inner' c' innerTy →
      TrProj env lkenv lps.length Δ.toVCtx snN0 idxN0 inner' innerTy proj' projTy →
      env.HasType lps.length Δ.toVCtx proj' T →
      (∀ r m'', inv Δ lps k' m'' →
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx proj' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_reduce_proj_core" t4 t1 (tc, c, sn0, idx0, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {k' a b a' b' T m' Q'}, k' ≤ k → inv Δ lps k' m' →
      denVOf env lkenv lps den.expr Δ a a' → denVOf env lkenv lps den.expr Δ b b' →
      env.HasType lps.length Δ.toVCtx a' T → (∃ Ty, env.HasType lps.length Δ.toVCtx b' Ty) →
      (∀ ok eq err m'', inv Δ lps k' m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok eq err m', inv Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx tN' sN' A) →
      Q (ok, eq, err, ()) m') →
    leanTcLazyDeltaProjReductionSpec Γc (rt, tc, te, se, sn, idx, ()) m Q (fun _ _ _ _ => False)
  try_unfold_proj_app_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps rt e e' A m Q}, inv Δ lps k m →
    denVOf env lkenv lps den.expr Δ e e' → env.HasType lps.length Δ.toVCtx e' A →
    (∀ {x x' T cr' cp' m' Q'}, inv Δ lps k m' →
      denVOf env lkenv lps den.expr Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ r m'', inv Δ lps k m'' →
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf_core" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok hv r err m', inv Δ lps k m' →
      (ok = true → hv = true → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, hv, r, err, ()) m') →
    leanTcTryUnfoldProjAppSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  const_after_delta_ok : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps pool tN sN n1 l1 n2 l2 tN' sN' A m} {onErr : BitVec 32 → Mem 64 → Prop}
      {onNoName onNoLvl onEq : Mem 64 → Prop},
    inv Δ lps k m → den.expr tN (.const n1 l1) → den.expr sN (.const n2 l2) →
    TrExprS env lkenv lps Δ (.const n1 l1) tN' → TrExprS env lkenv lps Δ (.const n2 l2) sN' →
    env.HasType lps.length Δ.toVCtx tN' A → (∃ Ts, env.HasType lps.length Δ.toVCtx sN' Ts) →
    (∀ ec m', inv Δ lps k m' → onErr ec m') → (∀ m', inv Δ lps k m' → onNoName m') →
    (∀ m', inv Δ lps k m' → onNoLvl m') →
    (∀ m', inv Δ lps k m' → env.IsDefEq lps.length Δ.toVCtx tN' sN' A → onEq m') →
    cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
      mNameEq Γc pool tn sn (fun neq m3 =>
        if neq = false then onNoName m3
        else cGet Γc tN 1#32 (fun tl => cGet Γc sN 1#32 (fun sl =>
          mTcLevelListEquiv Γc tc tl sl onErr (fun leq m4 =>
            if leq = true then onEq m4 else onNoLvl m4))) m3))) m
  fvar_after_delta_ok : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps pool tN sN id1 id2 tN' sN' A m} {onNo onEq : Mem 64 → Prop},
    inv Δ lps k m → den.expr tN (.fvar id1) → den.expr sN (.fvar id2) →
    TrExprS env lkenv lps Δ (.fvar id1) tN' → TrExprS env lkenv lps Δ (.fvar id2) sN' →
    env.HasType lps.length Δ.toVCtx tN' A →
    (∀ m', inv Δ lps k m' → onNo m') →
    (∀ m', inv Δ lps k m' → env.IsDefEq lps.length Δ.toVCtx tN' sN' A → onEq m') →
    cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
      mNameEq Γc pool tn sn (fun neq m4 => if neq = true then onEq m4 else onNo m4))) m
  proj_match_after_delta_ok : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps pool tN sN sn1 i1 teE sn2 i2 seE m} {onNo : Mem 64 → Prop}
      {onMatch : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop},
    inv Δ lps k m → den.expr tN (.proj sn1 i1 teE) → den.expr sN (.proj sn2 i2 seE) →
    (∀ m', inv Δ lps k m' → onNo m') →
    (∀ te se sn2P ti2P m', inv Δ lps k m' → den.expr te teE → den.expr se seE →
      den.name sn2P sn1 → den.nat ti2P i1 → sn1 = sn2 → i1 = i2 → onMatch te se sn2P ti2P m') →
    cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
      mNameEq Γc pool tn sn (fun neq m4 =>
        if neq = false then onNo m4
        else cGet Γc tN 1#32 (fun ti => cGet Γc sN 1#32 (fun si =>
          cCall1 Γc "lk_nat_beq" t3 i64 (pool, ti, si, ()) (fun ib m5 =>
            if ib = 0#64 then onNo m5
            else cGet Γc tN 2#32 (fun te => cGet Γc sN 2#32 (fun se =>
              cGet Γc tN 0#32 (fun sn2P => cGet Γc tN 1#32 (fun ti2P =>
                onMatch te se sn2P ti2P)))) m5))) m4))) m

/-! ## 2. Minimal Lower-Layer Delta Extern Interface (`TcDeltaLowerOps`) -/

/-- Minimal concrete lower-layer extern contracts needed alongside `TcLowerCicInv` to prove
every field of `TcLowerDefEqDeltaPart`. Discharged directly from `LkLiveHeapInv` + compiled
lower-layer specs in `tcDeltaLowerOps_of_liveHeap`! -/
structure TcDeltaLowerOps (tc : BitVec 64)
    (inv : VLCtx → List LkName → Nat → Mem 64 → Prop)
    (den : TcDen) (denLevels : BitVec 64 → List LkLevel → Prop)
    (denCInfo : BitVec 64 → LkConstInfo → Prop)
    (denRh : BitVec 64 → LkReducibilityHints → Prop) (Γext : Env) : Prop where
  denName_func : ∀ p n1 n2, den.name p n1 → den.name p n2 → n1 = n2
  denCInfo_func : ∀ p c1 c2, denCInfo p c1 → denCInfo p c2 → c1 = c2
  st_det : ∀ Δ1 Δ2 lps1 lps2 k1 k2 m1 m2 st1 st2 R1 R2,
    inv Δ1 lps1 k1 m1 → inv Δ2 lps2 k2 m2 →
    (cell64 tc st1 ⋆ R1) m1 → (cell64 tc st2 ⋆ R2) m2 → st1 = st2
  ctorGet_const0 : ∀ Δ lps k o nm ls m (Q : Post t1), inv Δ lps k m →
    den.expr o (.const nm ls) →
    (∀ v m', inv Δ lps k m' → den.name v nm → Q (v, ()) m') →
    Γext "lk_ctor_get" [i64, i32] t1 (o, 0#32, ()) m Q (fun _ _ _ _ => False)
  ctorGet_const1 : ∀ Δ lps k o nm ls m (Q : Post t1), inv Δ lps k m →
    den.expr o (.const nm ls) →
    (∀ v m', inv Δ lps k m' → denLevels v ls → Q (v, ()) m') →
    Γext "lk_ctor_get" [i64, i32] t1 (o, 1#32, ()) m Q (fun _ _ _ _ => False)
  ctorGet_fvar0 : ∀ Δ lps k o id m (Q : Post t1), inv Δ lps k m →
    den.expr o (.fvar id) →
    (∀ v m', inv Δ lps k m' → den.name v id → Q (v, ()) m') →
    Γext "lk_ctor_get" [i64, i32] t1 (o, 0#32, ()) m Q (fun _ _ _ _ => False)
  nameEq_ok : ∀ Δ lps k pool a b n1 n2 m (Q : Post [i32]), inv Δ lps k m →
    den.name a n1 → den.name b n2 →
    (∀ r m', inv Δ lps k m' → (r ≠ 0#32 → n1 = n2) → Q (r, ()) m') →
    Γext "lk_name_eq" t3 [i32] (pool, a, b, ()) m Q (fun _ _ _ _ => False)
  natBeq_ok : ∀ Δ lps k pool a b i1 i2 m (Q : Post t1), inv Δ lps k m →
    den.nat a i1 → den.nat b i2 →
    (∀ r m', inv Δ lps k m' → (r ≠ 0#64 → i1 = i2) → Q (r, ()) m') →
    Γext "lk_nat_beq" t3 t1 (pool, a, b, ()) m Q (fun _ _ _ _ => False)
  levelListEquiv_ok : ∀ Δ lps k tl sl l1 l2 m (Q : Post [i32]), inv Δ lps k m →
    denLevels tl l1 → denLevels sl l2 →
    (∀ r m', inv Δ lps k m' →
      (r = 1#32 → ∀ us1 us2, lkLevelsToVLevels lps l1 = some us1 →
        lkLevelsToVLevels lps l2 = some us2 → VLevel.ListEquiv us1 us2) →
      Q (r, ()) m') →
    Γext "lk_tc_level_list_equiv" t3 [i32] (tc, tl, sl, ()) m Q (fun _ _ _ _ => False)
  getAppFn_const_ok : ∀ Δ lps k e nm ls (args : List LkExpr) m (Q : Post t1), inv Δ lps k m →
    den.expr e (args.foldl .app (.const nm ls)) →
    (∀ f m', inv Δ lps k m' → den.expr f (.const nm ls) → Q (f, ()) m') →
    Γext "lk_expr_get_app_fn" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  isDelta_ok : ∀ Δ lps k e eE m (Q : Post t1), inv Δ lps k m → den.expr e eE →
    (∀ ci m', inv Δ lps k m' →
      (ci ≠ 0#64 → ∃ (ciV : LkConstInfo) (nm : LkName) (ls : List LkLevel) (args : List LkExpr),
        denCInfo ci ciV ∧ eE = args.foldl .app (.const nm ls) ∧ ciV.name = nm) →
      Q (ci, ()) m') →
    Γext "lk_tc_is_delta" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)
  cinfoName_ok : ∀ Δ lps k ci ciV m (Q : Post t1), inv Δ lps k m → denCInfo ci ciV →
    (∀ nm m', inv Δ lps k m' → den.name nm ciV.name → Q (nm, ()) m') →
    Γext "lk_cinfo_name" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoHints_ok : ∀ Δ lps k ci ciV m (Q : Post t1), inv Δ lps k m → denCInfo ci ciV →
    (∀ hp m', inv Δ lps k m' → (∃ rh, denRh hp rh) → Q (hp, ()) m') →
    Γext "lk_cinfo_hints" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  rhCompare_ok : ∀ Δ lps k h1 h2 rh1 rh2 m (Q : Post [i32]), inv Δ lps k m →
    denRh h1 rh1 → denRh h2 rh2 →
    (∀ r m', inv Δ lps k m' → Q (r, ()) m') →
    Γext "lk_rh_compare" t2 [i32] (h1, h2, ()) m Q (fun _ _ _ _ => False)
  rhIsRegular_ok : ∀ Δ lps k h rh m (Q : Post [i32]), inv Δ lps k m → denRh h rh →
    (∀ r m', inv Δ lps k m' → Q (r, ()) m') →
    Γext "lk_rh_is_regular" t1 [i32] (h, ()) m Q (fun _ _ _ _ => False)
  psetContains_fail_ok : ∀ Δ lps k rt pool st a b m (Q : Post [i32]), inv Δ lps k m →
    (∃ R1, (cell64 tc st ⋆ R1) m) →
    (∀ r m', inv Δ lps k m' → Q (r, ()) m') →
    Γext "lk_expr_pset_contains" t5 [i32] (rt, pool, st + 184#64, a, b, ()) m Q
      (fun _ _ _ _ => False)

end

/-! ## 3. Direct Compiled-Spec Proofs (`try_unfold_proj_app`, Post-Delta, `lazy_delta*`) -/

private theorem extNameEq_inv {tc inv den denLevels denCInfo denRh Γext Γc}
    (ho : TcDeltaLowerOps tc inv den denLevels denCInfo denRh Γext) (hext : ExtSub Γext Γc)
    {k Δ lps pool a b n1 n2 m} {cont : Bool → Mem 64 → Prop}
    (hm : inv Δ lps k m) (ha : den.name a n1) (hb : den.name b n2)
    (hcont : ∀ eq m', inv Δ lps k m' → (eq = true → n1 = n2) → cont eq m') :
    mNameEq Γc pool a b cont m := by
  dsimp only [mNameEq]
  by_cases hab : a = b
  · rw [ite_eq_left hab]; subst hab
    exact hcont true m hm fun _ => ho.denName_func a n1 n2 ha hb
  · rw [ite_eq_right hab]
    ecallD hext ho.nameEq_ok Δ lps k pool a b n1 n2 m _ hm ha hb fun r m1 hm1 heq =>
      hcont (decide (r ≠ 0#32)) m1 hm1 fun ht => heq (of_decide_eq_true ht)

private theorem extLevelListEquiv_inv {env lkenv tc inv den M denLevels denCInfo denRh Γext Γc}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (ho : TcDeltaLowerOps tc inv den denLevels denCInfo denRh Γext) (hext : ExtSub Γext Γc)
    {k Δ lps tl sl l1 l2 m} {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Bool → Mem 64 → Prop}
    (hm : inv Δ lps k m) (h1 : denLevels tl l1) (h2 : denLevels sl l2)
    (hErr : ∀ ec m', inv Δ lps k m' → onErr ec m')
    (hOk : ∀ leq m', inv Δ lps k m' →
      (leq = true → ∀ us1 us2, lkLevelsToVLevels lps l1 = some us1 →
        lkLevelsToVLevels lps l2 = some us2 → VLevel.ListEquiv us1 us2) →
      onOk leq m') :
    mTcLevelListEquiv Γc tc tl sl onErr onOk m := by
  dsimp only [mTcLevelListEquiv]
  ecallD hext ho.levelListEquiv_ok Δ lps k tl sl l1 l2 m _ hm h1 h2 fun r m1 hm1 hle => ?_
  dsimp only
  by_cases hr2 : r = 2#32
  · rw [ite_eq_left hr2]; exact extErrCode_inv hs hext hm1 hErr
  · rw [ite_eq_right hr2]
    exact hOk (decide (r = 1#32)) m1 hm1 fun ht => hle (of_decide_eq_true ht)

private theorem extPsetContains_fail_inv {env lkenv tc inv den M denLevels denCInfo denRh Γext Γc}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (ho : TcDeltaLowerOps tc inv den denLevels denCInfo denRh Γext) (hext : ExtSub Γext Γc)
    {k Δ lps rt st a b m0 m} {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Bool → Mem 64 → Prop}
    (hm0 : inv Δ lps k m0) (hst0 : ∃ R0, (cell64 tc st ⋆ R0) m0) (hm : inv Δ lps k m)
    (hErr : ∀ ec m', inv Δ lps k m' → onErr ec m')
    (hOk : ∀ r m', inv Δ lps k m' → onOk r m') :
    mTcPsetContains Γc rt tc (st + 184#64) a b onErr onOk m := by
  dsimp only [mTcPsetContains, mTcStPool, mRd64]
  obtain ⟨st1, R1, h1, _, _, _, pool, R3, h3, _, _, _, _⟩ := hs.inv_ptrs Δ lps k m hm
  obtain ⟨R0, h0⟩ := hst0
  have hsteq : st1 = st := ho.st_det Δ Δ lps lps k k m m0 st1 st R1 R0 hm hm0 h1 h0
  subst hsteq
  refine ⟨st1, R1, h1, pool, R3, h3, ?_⟩
  ecallD hext ho.psetContains_fail_ok Δ lps k rt pool st1 a b m _ hm ⟨R1, h1⟩ fun r m1 hm1 => ?_
  dsimp only
  by_cases hr2 : r = 2#32
  · rw [ite_eq_left hr2]; exact extFail_inv hs hext hm1 hErr
  · rw [ite_eq_right hr2]; exact hOk (decide (r ≠ 0#32)) m1 hm1

public section

/-- Direct proof of `lean__tc_try_unfold_proj_app` walking compiled `leanTcTryUnfoldProjAppSpec`
(`EngineWpCore2.lean:143`) over arbitrary `Γc` with `ExtSub Γext Γc`. -/
theorem try_unfold_proj_app_realizes_of_lower {env lkenv tc inv den M Γext Γc}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext) (hext : ExtSub Γext Γc)
    {k Δ lps rt e e' A m Q} (hm : inv Δ lps k m)
    (hd : denVOf env lkenv lps den.expr Δ e e') (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hWhnfCore : ∀ {x x' T cr' cp' m' Q'}, inv Δ lps k m' →
      denVOf env lkenv lps den.expr Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ r m'', inv Δ lps k m'' →
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf_core" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ ok hv r err m', inv Δ lps k m' →
      (ok = true → hv = true → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, hv, r, err, ()) m') :
    leanTcTryUnfoldProjAppSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [leanTcTryUnfoldProjAppSpec]
  ecallD hext hs.getAppFn_ok Δ lps k e m _ hm fun (f, ()) m1 hm1 => ?_
  ecallD hext hs.tag_ok Δ lps k f m1 _ hm1 fun ft m2 hm2 _ _ _ _ _ _ _ _ _ _ _ => ?_
  dsimp only
  by_cases hft : ft ≠ 11#32
  · rw [ite_eq_left hft]; exact hQ true false 0#64 0#32 m2 hm2 fun _ hc => by cases hc
  · rw [ite_eq_right hft]
    refine cCall_direct (hWhnfCore hm2 hd heT fun rawEn m3 hm3 hen => ?_)
    refine extAdoptTcRes_inv hs hext hm3
      (fun ec m' hm' => hQ false false 0#64 ec m' hm' fun hc => by cases hc) fun hne0 => ?_
    by_cases hsame : rawEn = e
    · rw [ite_eq_left hsame]
      ecallD hext hs.dec_ok Δ lps k rt rawEn m3 _ hm3 fun _ m4 hm4 =>
        hQ true false 0#64 0#32 m4 hm4 fun _ hc => by cases hc
    · rw [ite_eq_right hsame]
      obtain ⟨st, R1, h1, _, _, _, pool, R3, h3, _, _, _, _⟩ := hs.inv_ptrs Δ lps k m3 hm3
      refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
      ecallD hext hs.exprEqv_ok Δ lps k rt pool rawEn e m3 _ hm3 fun eqv m4 hm4 _ => ?_
      dsimp only
      by_cases he2 : eqv = 2#32
      · rw [ite_eq_left he2]
        refine extFail_inv hs hext hm4 fun ec m5 hm5 => ?_
        ecallD hext hs.dec_ok Δ lps k rt rawEn m5 _ hm5 fun _ m6 hm6 =>
          hQ false false 0#64 ec m6 hm6 fun hc => by cases hc
      · rw [ite_eq_right he2]
        by_cases he0 : eqv = 0#32
        · rw [ite_eq_left he0]; exact hQ true true rawEn 0#32 m4 hm4 fun _ _ => hen hne0
        · rw [ite_eq_right he0]
          ecallD hext hs.dec_ok Δ lps k rt rawEn m4 _ hm4 fun _ m5 hm5 =>
            hQ true false 0#64 0#32 m5 hm5 fun _ hc => by cases hc

/-- Direct proof of `TcLowerDefEqInv.const_after_delta_ok` walking the exact post-delta `.const`
continuation of `leanTcDefEqCoreAfterDelta` (`EngineWpDefEq3.lean:180-186`). -/
theorem const_after_delta_ok_of_lower {env lkenv tc inv den M denLevels denCInfo denRh Γext Γc}
    (hdm : TcDeltaCicMeta env lkenv) (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (ho : TcDeltaLowerOps tc inv den denLevels denCInfo denRh Γext) (hext : ExtSub Γext Γc)
    {k Δ lps pool tN sN n1 l1 n2 l2 tN' sN' A m} {onErr : BitVec 32 → Mem 64 → Prop}
    {onNoName onNoLvl onEq : Mem 64 → Prop}
    (hm : inv Δ lps k m) (hdT : den.expr tN (.const n1 l1)) (hdS : den.expr sN (.const n2 l2))
    (htrT : TrExprS env lkenv lps Δ (.const n1 l1) tN')
    (htrS : TrExprS env lkenv lps Δ (.const n2 l2) sN')
    (htT : env.HasType lps.length Δ.toVCtx tN' A)
    (_hsT : ∃ Ts, env.HasType lps.length Δ.toVCtx sN' Ts)
    (hErr : ∀ ec m', inv Δ lps k m' → onErr ec m')
    (hNoName : ∀ m', inv Δ lps k m' → onNoName m')
    (hNoLvl : ∀ m', inv Δ lps k m' → onNoLvl m')
    (hEq : ∀ m', inv Δ lps k m' → env.IsDefEq lps.length Δ.toVCtx tN' sN' A → onEq m') :
    cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
      mNameEq Γc pool tn sn (fun neq m3 =>
        if neq = false then onNoName m3
        else cGet Γc tN 1#32 (fun tl => cGet Γc sN 1#32 (fun sl =>
          mTcLevelListEquiv Γc tc tl sl onErr (fun leq m4 =>
            if leq = true then onEq m4 else onNoLvl m4))) m3))) m := by
  have hwf := hs.inv_ctx_wf Δ lps k m hm
  ecallD hext ho.ctorGet_const0 Δ lps k tN n1 l1 m _ hm hdT fun tn m1 hm1 htn => ?_
  ecallD hext ho.ctorGet_const0 Δ lps k sN n2 l2 m1 _ hm1 hdS fun sn m2 hm2 hsn => ?_
  refine extNameEq_inv ho hext hm2 htn hsn fun neq m3 hm3 hneq => ?_
  cases neq
  · simp only [↓reduceIte]; exact hNoName m3 hm3
  · simp only [Bool.true_eq_false, ↓reduceIte]
    have hnEq : n1 = n2 := hneq rfl
    subst hnEq
    ecallD hext ho.ctorGet_const1 Δ lps k tN n1 l1 m3 _ hm3 hdT fun tl m4 hm4 htl => ?_
    ecallD hext ho.ctorGet_const1 Δ lps k sN n1 l2 m4 _ hm4 hdS fun sl m5 hm5 hsl => ?_
    refine extLevelListEquiv_inv hs ho hext hm5 htl hsl hErr fun leq m6 hm6 hleq => ?_
    cases leq
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hNoLvl m6 hm6
    · simp only [↓reduceIte]
      exact hEq m6 hm6 (const_after_delta_isDefEq hdm hwf htrT htrS htT (hleq rfl))

/-- Direct proof of `TcLowerDefEqInv.fvar_after_delta_ok` walking the exact post-delta `.fvar`
continuation of `leanTcDefEqCoreAfterDelta` (`EngineWpDefEq3.lean:173-175`). -/
theorem fvar_after_delta_ok_of_lower {env lkenv tc inv den denLevels denCInfo denRh Γext Γc}
    (ho : TcDeltaLowerOps tc inv den denLevels denCInfo denRh Γext) (hext : ExtSub Γext Γc)
    {k Δ lps pool tN sN id1 id2 tN' sN' A m} {onNo onEq : Mem 64 → Prop}
    (hm : inv Δ lps k m) (hdT : den.expr tN (.fvar id1)) (hdS : den.expr sN (.fvar id2))
    (htrT : TrExprS env lkenv lps Δ (.fvar id1) tN')
    (htrS : TrExprS env lkenv lps Δ (.fvar id2) sN')
    (htT : env.HasType lps.length Δ.toVCtx tN' A)
    (hNo : ∀ m', inv Δ lps k m' → onNo m')
    (hEq : ∀ m', inv Δ lps k m' → env.IsDefEq lps.length Δ.toVCtx tN' sN' A → onEq m') :
    cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
      mNameEq Γc pool tn sn (fun neq m4 => if neq = true then onEq m4 else onNo m4))) m := by
  ecallD hext ho.ctorGet_fvar0 Δ lps k tN id1 m _ hm hdT fun tn m1 hm1 htn => ?_
  ecallD hext ho.ctorGet_fvar0 Δ lps k sN id2 m1 _ hm1 hdS fun sn m2 hm2 hsn => ?_
  refine extNameEq_inv ho hext hm2 htn hsn fun neq m3 hm3 hneq => ?_
  cases neq
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hNo m3 hm3
  · simp only [↓reduceIte]
    have hid : id1 = id2 := hneq rfl
    subst hid
    exact hEq m3 hm3 (fvar_after_delta_isDefEq htrT htrS htT)

/-- Direct proof of `TcLowerDefEqInv.proj_match_after_delta_ok` walking the exact post-delta
`.proj` matching continuation of `leanTcDefEqCoreAfterDelta` (`EngineWpDefEq3.lean:155-167`). -/
theorem proj_match_after_delta_ok_of_lower {env lkenv tc inv den M denLevels denCInfo denRh Γext Γc}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (ho : TcDeltaLowerOps tc inv den denLevels denCInfo denRh Γext) (hext : ExtSub Γext Γc)
    {k Δ lps pool tN sN sn1 i1 teE sn2 i2 seE m} {onNo : Mem 64 → Prop}
    {onMatch : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hm : inv Δ lps k m) (hdT : den.expr tN (.proj sn1 i1 teE))
    (hdS : den.expr sN (.proj sn2 i2 seE))
    (hNo : ∀ m', inv Δ lps k m' → onNo m')
    (hMatch : ∀ te se sn2P ti2P m', inv Δ lps k m' → den.expr te teE → den.expr se seE →
      den.name sn2P sn1 → den.nat ti2P i1 → sn1 = sn2 → i1 = i2 → onMatch te se sn2P ti2P m') :
    cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
      mNameEq Γc pool tn sn (fun neq m4 =>
        if neq = false then onNo m4
        else cGet Γc tN 1#32 (fun ti => cGet Γc sN 1#32 (fun si =>
          cCall1 Γc "lk_nat_beq" t3 i64 (pool, ti, si, ()) (fun ib m5 =>
            if ib = 0#64 then onNo m5
            else cGet Γc tN 2#32 (fun te => cGet Γc sN 2#32 (fun se =>
              cGet Γc tN 0#32 (fun sn2P => cGet Γc tN 1#32 (fun ti2P =>
                onMatch te se sn2P ti2P)))) m5))) m4))) m := by
  ecallD hext hs.ctorGet_ok Δ lps k tN 0#32 m _ hm fun tn m1 hm1 _ _ _ _ _ _ _ _ _ htn _ _ => ?_
  ecallD hext hs.ctorGet_ok Δ lps k sN 0#32 m1 _ hm1 fun sn m2 hm2 _ _ _ _ _ _ _ _ _ hsn _ _ => ?_
  refine extNameEq_inv ho hext hm2 (htn rfl sn1 i1 teE hdT) (hsn rfl sn2 i2 seE hdS)
    fun neq m3 hm3 hneq => ?_
  cases neq
  · simp only [↓reduceIte]; exact hNo m3 hm3
  · simp only [Bool.true_eq_false, ↓reduceIte]
    have hsnEq : sn1 = sn2 := hneq rfl
    ecallD hext hs.ctorGet_ok Δ lps k tN 1#32 m3 _ hm3 fun ti m4 hm4 _ _ _ _ _ _ _ _ _ _ hti _ => ?_
    ecallD hext hs.ctorGet_ok Δ lps k sN 1#32 m4 _ hm4 fun si m5 hm5 _ _ _ _ _ _ _ _ _ _ hsi _ => ?_
    ecallD hext ho.natBeq_ok Δ lps k pool ti si i1 i2 m5 _ hm5
      (hti rfl sn1 i1 teE hdT) (hsi rfl sn2 i2 seE hdS) fun ib m6 hm6 hib => ?_
    dsimp only
    by_cases hib0 : ib = 0#64
    · rw [ite_eq_left hib0]; exact hNo m6 hm6
    · rw [ite_eq_right hib0]
      have hiEq : i1 = i2 := hib hib0
      ecallD hext hs.ctorGet_ok Δ lps k tN 2#32 m6 _ hm6
        fun te m7 hm7 _ _ _ _ _ _ _ _ _ _ _ hte => ?_
      ecallD hext hs.ctorGet_ok Δ lps k sN 2#32 m7 _ hm7
        fun se m8 hm8 _ _ _ _ _ _ _ _ _ _ _ hse => ?_
      ecallD hext hs.ctorGet_ok Δ lps k tN 0#32 m8 _ hm8
        fun sn2P m9 hm9 _ _ _ _ _ _ _ _ _ hsn2P _ _ => ?_
      ecallD hext hs.ctorGet_ok Δ lps k tN 1#32 m9 _ hm9
        fun ti2P m10 hm10 _ _ _ _ _ _ _ _ _ _ hti2P _ => ?_
      exact hMatch te se sn2P ti2P m10 hm10
        (hte rfl sn1 i1 teE hdT) (hse rfl sn2 i2 seE hdS)
        (hsn2P rfl sn1 i1 teE hdT) (hti2P rfl sn1 i1 teE hdT) hsnEq hiEq

end

private theorem deltaStepQuick_strong {env lkenv tc inv den M Γext Γc}
    (hmE : TcEnvMeta env lkenv den.expr) (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hext : ExtSub Γext Γc)
    {k Δ lps rt b a1 b1 a' b' a1' b1' A Ts m Q}
    (hm : inv Δ lps k m)
    (hdb : denVOf env lkenv lps den.expr Δ b b')
    (hda1 : denVOf env lkenv lps den.expr Δ a1 a1')
    (hdb1 : denVOf env lkenv lps den.expr Δ b1 b1')
    (hEqA : env.IsDefEq lps.length Δ.toVCtx a' a1' A)
    (hEqB : env.IsDefEq lps.length Δ.toVCtx b' b1' Ts)
    (hQuick : ∀ {x y x' y' T m' Q'}, inv Δ lps k m' →
      denVOf env lkenv lps den.expr Δ x x' → denVOf env lkenv lps den.expr Δ y y' →
      env.HasType lps.length Δ.toVCtx x' T → (∃ Ty, env.HasType lps.length Δ.toVCtx y' Ty) →
      (∀ ok r err m'', inv Δ lps k m'' →
        (ok = true → r = 1#32 → env.IsDefEq lps.length Δ.toVCtx x' y' T) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_quick_is_def_eq" t4 tExpU (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ x y st err m', inv Δ lps k m' →
      (err = 0#32 →
        (st = 2#32 → env.IsDefEq lps.length Δ.toVCtx a' b' A) ∧
        (∃ x' y', denVOf env lkenv lps den.expr Δ x x' ∧
          denVOf env lkenv lps den.expr Δ y y' ∧
          env.IsDefEq lps.length Δ.toVCtx a' x' A ∧
          env.IsDefEq lps.length Δ.toVCtx b' y' Ts)) →
      Q (x, y, st, err, ()) m') :
    leanTcDeltaStepQuick Γc rt tc a1 b1 Q m := by
  have hwf := hs.inv_ctx_wf Δ lps k m hm
  have hred : ∃ x' y', denVOf env lkenv lps den.expr Δ a1 x' ∧
      denVOf env lkenv lps den.expr Δ b1 y' ∧
      env.IsDefEq lps.length Δ.toVCtx a' x' A ∧ env.IsDefEq lps.length Δ.toVCtx b' y' Ts :=
    ⟨a1', b1', hda1, hdb1, hEqA, hEqB⟩
  dsimp only [leanTcDeltaStepQuick]
  refine cCall_direct (hQuick hm hda1 hdb1 hEqA.refl_r ⟨_, hEqB.refl_r⟩
    fun ok q err m1 hm1 hq => ?_)
  dsimp only
  cases ok
  · simp only [↓reduceIte]
    exact extDec1N_inv hs hext 4 hm1 fun m2 hm2 =>
      hQ a1 b1 4#32 err m2 hm2 fun _ => ⟨fun hc => absurd hc (by decide), hred⟩
  · simp only [Bool.true_eq_false, ↓reduceIte]
    by_cases hq1 : q = 1#32
    · rw [ite_eq_left hq1]
      have h1 := hq rfl hq1
      have hB1B := hmE.defeq_cast hwf hdb1 hdb (.symm hEqB) h1.refl_r
      exact extDec1N_inv hs hext 4 hm1 fun m2 hm2 =>
        hQ a1 b1 2#32 0#32 m2 hm2 fun _ => ⟨fun _ => .trans hEqA (.trans h1 hB1B), hred⟩
    · rw [ite_eq_right hq1]
      by_cases hq0 : q = 0#32
      · rw [ite_eq_left hq0]
        exact extDec1N_inv hs hext 4 hm1 fun m2 hm2 =>
          hQ a1 b1 3#32 0#32 m2 hm2 fun _ => ⟨fun hc => absurd hc (by decide), hred⟩
      · rw [ite_eq_right hq0]
        exact extDec1N_inv hs hext 4 hm1 fun m2 hm2 =>
          hQ a1 b1 0#32 0#32 m2 hm2 fun _ => ⟨fun hc => absurd hc (by decide), hred⟩

private theorem deltaStepEqHints_strong {env lkenv tc inv den M denLevels denCInfo denRh Γext Γc}
    (hmE : TcEnvMeta env lkenv den.expr) (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (ho : TcDeltaLowerOps tc inv den denLevels denCInfo denRh Γext) (hext : ExtSub Γext Γc)
    {k Δ lps rt st pool dt ds a b aE bE a' b' A Ts m0 m Q}
    {ciT ciS : LkConstInfo} {nmT nmS : LkName} {lsT lsS : List LkLevel} {argsT argsS : List LkExpr}
    (hm0 : inv Δ lps k m0) (hst0 : ∃ R0, (cell64 tc st ⋆ R0) m0) (hm : inv Δ lps k m)
    (hdAE : den.expr a aE) (hdBE : den.expr b bE)
    (htrA : TrExprS env lkenv lps Δ aE a') (htrB : TrExprS env lkenv lps Δ bE b')
    (haT : env.HasType lps.length Δ.toVCtx a' A) (hbT : env.HasType lps.length Δ.toVCtx b' Ts)
    (hdtCi : denCInfo dt ciT) (hdsCi : denCInfo ds ciS)
    (haEq : aE = argsT.foldl .app (.const nmT lsT))
    (hbEq : bE = argsS.foldl .app (.const nmS lsS))
    (hnmT : ciT.name = nmT) (hnmS : ciS.name = nmS)
    (hQuick : ∀ {x y x' y' T m' Q'}, inv Δ lps k m' →
      denVOf env lkenv lps den.expr Δ x x' → denVOf env lkenv lps den.expr Δ y y' →
      env.HasType lps.length Δ.toVCtx x' T → (∃ Ty, env.HasType lps.length Δ.toVCtx y' Ty) →
      (∀ ok r err m'', inv Δ lps k m'' →
        (ok = true → r = 1#32 → env.IsDefEq lps.length Δ.toVCtx x' y' T) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_quick_is_def_eq" t4 tExpU (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False))
    (hWhnfCore : ∀ {x x' T cr' cp' m' Q'}, inv Δ lps k m' →
      denVOf env lkenv lps den.expr Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ r m'', inv Δ lps k m'' →
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf_core" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False))
    (hDefEqArgs : ∀ {x y x' y' T m' Q'}, inv Δ lps k m' →
      SameAppHead lps den.expr x y →
      denVOf env lkenv lps den.expr Δ x x' → denVOf env lkenv lps den.expr Δ y y' →
      env.HasType lps.length Δ.toVCtx x' T → (∃ Ty, env.HasType lps.length Δ.toVCtx y' Ty) →
      (∀ ok eq err m'', inv Δ lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx x' y' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq_args" t4 tExpB (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ a1 b1 st err m', inv Δ lps k m' →
      (err = 0#32 →
        (st = 2#32 → env.IsDefEq lps.length Δ.toVCtx a' b' A) ∧
        (∃ a1' b1', denVOf env lkenv lps den.expr Δ a1 a1' ∧
          denVOf env lkenv lps den.expr Δ b1 b1' ∧
          env.IsDefEq lps.length Δ.toVCtx a' a1' A ∧
          env.IsDefEq lps.length Δ.toVCtx b' b1' Ts)) →
      Q (a1, b1, st, err, ()) m') :
    leanTcDeltaStepEqHints Γc rt tc st pool dt ds a b Q m := by
  have hda : denVOf env lkenv lps den.expr Δ a a' := ⟨aE, hdAE, htrA⟩
  have hdb : denVOf env lkenv lps den.expr Δ b b' := ⟨bE, hdBE, htrB⟩
  have hred0 : ∃ a1' b1', denVOf env lkenv lps den.expr Δ a a1' ∧
      denVOf env lkenv lps den.expr Δ b b1' ∧
      env.IsDefEq lps.length Δ.toVCtx a' a1' A ∧ env.IsDefEq lps.length Δ.toVCtx b' b1' Ts :=
    ⟨a', b', hda, hdb, haT, hbT⟩
  let retD (x y : BitVec 64) (s e : BitVec 32) :=
    cDec1N Γc rt 4 (fun m' => Q (x, y, s, e, ()) m')
  let unfoldBoth (x y : BitVec 64) (m1 : Mem 64) : Prop :=
    mTcUnfoldWhnfCore Γc rt tc x (fun ec => retD x y 4#32 ec) (fun wt =>
      cDec Γc rt x (cDec Γc rt 1#64 (
        mTcUnfoldWhnfCore Γc rt tc y (fun ec => retD wt y 4#32 ec) (fun ws =>
          cDec Γc rt y (cDec Γc rt 1#64 (leanTcDeltaStepQuick Γc rt tc wt ws Q)))))) m1
  have hretErr0 : ∀ ec m', inv Δ lps k m' → retD a b 4#32 ec m' := fun ec m' hm' =>
    extDec1N_inv hs hext 4 hm' fun m'' hm'' =>
      hQ a b 4#32 ec m'' hm'' fun _ => ⟨fun hc => absurd hc (by decide), hred0⟩
  have hunfoldBoth : ∀ m1, inv Δ lps k m1 → unfoldBoth a b m1 := fun m1 hm1 => by
    dsimp only [unfoldBoth]
    refine extUnfoldWhnfCore_inv hs hext hm1 hda haT hWhnfCore hretErr0
      fun wt m2 hm2 ⟨wt', hdwt, hEqWt⟩ => ?_
    ecallD hext hs.dec_ok Δ lps k rt a m2 _ hm2 fun _ m3 hm3 => ?_
    ecallD hext hs.dec_ok Δ lps k rt 1#64 m3 _ hm3 fun _ m4 hm4 => ?_
    refine extUnfoldWhnfCore_inv hs hext hm4 hdb hbT hWhnfCore
      (fun ec m' hm' => extDec1N_inv hs hext 4 hm' fun m'' hm'' =>
        hQ wt b 4#32 ec m'' hm'' fun _ =>
          ⟨fun hc => absurd hc (by decide), ⟨wt', b', hdwt, hdb, hEqWt, hbT⟩⟩)
      fun ws m5 hm5 ⟨ws', hdws, hEqWs⟩ => ?_
    ecallD hext hs.dec_ok Δ lps k rt b m5 _ hm5 fun _ m6 hm6 => ?_
    ecallD hext hs.dec_ok Δ lps k rt 1#64 m6 _ hm6 fun _ m7 hm7 => ?_
    exact deltaStepQuick_strong hmE hs hext hm7 hdb hdwt hdws hEqWt hEqWs hQuick hQ
  have hafterSame : ∀ sameDecl m1, inv Δ lps k m1 → (sameDecl = true → nmT = nmS) →
      cTag Γc a (fun tag0 m2 =>
        if tag0 ≠ 5#32 then unfoldBoth a b m2
        else cTag Γc b (fun tag1 m3 =>
          if tag1 ≠ 5#32 then unfoldBoth a b m3
          else if sameDecl = false then unfoldBoth a b m3
          else cCall1 Γc "lk_cinfo_hints" t1 i64 (dt, ()) (fun h2 =>
            cCall1 Γc "lk_rh_is_regular" t1 i32 (h2, ()) (fun reg m4 =>
              if reg = 0#32 then unfoldBoth a b m4
              else mTcPsetContains Γc rt tc (st + 184#64) a b (fun ec => retD a b 4#32 ec)
                (fun inFail m5 =>
                  if inFail = true then unfoldBoth a b m5
                  else cCall1 Γc "lk_expr_get_app_fn" t1 i64 (a, ()) (fun ft =>
                    cCall1 Γc "lk_expr_get_app_fn" t1 i64 (b, ()) (fun fs =>
                    cGet Γc ft 1#32 (fun lt => cGet Γc fs 1#32 (fun ls =>
                    mTcLevelListEquiv Γc tc lt ls (fun ec => retD a b 4#32 ec) (fun leq m6 =>
                      let afterArgs (okA : Bool) (m7 : Mem 64) : Prop :=
                        if okA = true then retD a b 2#32 0#32 m7
                        else mTcPsetInsert Γc rt tc (st + 184#64) a b (fun ec => retD a b 4#32 ec)
                          (unfoldBoth a b) m7
                      if leq = true then
                        cCall Γc "lean__tc_is_def_eq_args" t4 tExpB (rt, tc, a, b, ())
                          (fun (ok, aeq, err, ()) m7 =>
                            if ok = false then retD a b 4#32 err m7 else afterArgs aeq m7) m6
                      else afterArgs false m6))))) m5) m4)) m3) m2) m1 := by
    intro sameDecl m1 hm1 hnmEq
    ecallD hext hs.tag_ok Δ lps k a m1 _ hm1 fun tag0 m2 hm2 _ _ _ _ _ _ _ _ _ _ _ => ?_
    dsimp only
    by_cases ht0 : tag0 ≠ 5#32
    · rw [ite_eq_left ht0]; exact hunfoldBoth m2 hm2
    · rw [ite_eq_right ht0]
      ecallD hext hs.tag_ok Δ lps k b m2 _ hm2 fun tag1 m3 hm3 _ _ _ _ _ _ _ _ _ _ _ => ?_
      dsimp only
      by_cases ht1 : tag1 ≠ 5#32
      · rw [ite_eq_left ht1]; exact hunfoldBoth m3 hm3
      · rw [ite_eq_right ht1]
        cases sameDecl
        · simp only [↓reduceIte]; exact hunfoldBoth m3 hm3
        · simp only [Bool.true_eq_false, ↓reduceIte]
          have hnmSame : nmT = nmS := hnmEq rfl
          ecallD hext ho.cinfoHints_ok Δ lps k dt ciT m3 _ hm3 hdtCi
            fun h2 m4 hm4 ⟨rh2, hrh2⟩ => ?_
          ecallD hext ho.rhIsRegular_ok Δ lps k h2 rh2 m4 _ hm4 hrh2 fun reg m5 hm5 => ?_
          dsimp only
          by_cases hreg : reg = 0#32
          · rw [ite_eq_left hreg]; exact hunfoldBoth m5 hm5
          · rw [ite_eq_right hreg]
            refine extPsetContains_fail_inv hs ho hext hm0 hst0 hm5 hretErr0
              fun inFail m6 hm6 => ?_
            cases inFail
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hdAF : den.expr a (argsT.foldl .app (.const nmT lsT)) := haEq ▸ hdAE
              have hdBF : den.expr b (argsS.foldl .app (.const nmS lsS)) := hbEq ▸ hdBE
              ecallD hext ho.getAppFn_const_ok Δ lps k a nmT lsT argsT m6 _ hm6 hdAF
                fun ft m7 hm7 hft => ?_
              ecallD hext ho.getAppFn_const_ok Δ lps k b nmS lsS argsS m7 _ hm7 hdBF
                fun fs m8 hm8 hfs => ?_
              ecallD hext ho.ctorGet_const1 Δ lps k ft nmT lsT m8 _ hm8 hft
                fun lt m9 hm9 hlt => ?_
              ecallD hext ho.ctorGet_const1 Δ lps k fs nmS lsS m9 _ hm9 hfs
                fun ls m10 hm10 hls => ?_
              refine extLevelListEquiv_inv hs ho hext hm10 hlt hls hretErr0
                fun leq m11 hm11 hleq => ?_
              have hafterArgsF : ∀ m', inv Δ lps k m' →
                  mTcPsetInsert Γc rt tc (st + 184#64) a b (fun ec => retD a b 4#32 ec)
                    (unfoldBoth a b) m' := fun m' hm' =>
                extPsetInsert_inv hs hext hm' hretErr0 hunfoldBoth
              cases leq
              · simp only [Bool.false_eq_true, ↓reduceIte]; exact hafterArgsF m11 hm11
              · simp only [↓reduceIte]
                obtain ⟨us1, hus1⟩ := trExprS_foldl_app_const (haEq ▸ htrA)
                obtain ⟨us2, hus2⟩ := trExprS_foldl_app_const (hbEq ▸ htrB)
                have hsame : SameAppHead lps den.expr a b :=
                  ⟨nmT, lsT, lsS, argsT, argsS, hdAF, hnmSame ▸ hdBF,
                    us1, us2, hus1, hus2, hleq rfl us1 us2 hus1 hus2⟩
                refine cCall_direct (hDefEqArgs hm11 hsame hda hdb haT ⟨_, hbT⟩
                  fun ok aeq err m12 hm12 haeq => ?_)
                dsimp only
                cases ok
                · simp only [↓reduceIte]; exact hretErr0 err m12 hm12
                · simp only [Bool.true_eq_false, ↓reduceIte]
                  cases aeq
                  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hafterArgsF m12 hm12
                  · simp only [↓reduceIte]
                    exact extDec1N_inv hs hext 4 hm12 fun m13 hm13 =>
                      hQ a b 2#32 0#32 m13 hm13 fun _ => ⟨fun _ => haeq rfl rfl, hred0⟩
            · simp only [↓reduceIte]; exact hunfoldBoth m6 hm6
  dsimp only [leanTcDeltaStepEqHints]
  by_cases hds : dt = ds
  · rw [ite_eq_left hds]
    refine hafterSame true m hm fun _ => ?_
    have hciEq : ciT = ciS := ho.denCInfo_func dt ciT ciS hdtCi (hds ▸ hdsCi)
    rw [← hnmT, hciEq, hnmS]
  · rw [ite_eq_right hds]
    ecallD hext ho.cinfoName_ok Δ lps k dt ciT m _ hm hdtCi fun nt m1 hm1 hnt => ?_
    ecallD hext ho.cinfoName_ok Δ lps k ds ciS m1 _ hm1 hdsCi fun ns m2 hm2 hns => ?_
    refine extNameEq_inv ho hext hm2 hnt hns fun neq m3 hm3 hneq =>
      hafterSame neq m3 hm3 fun ht => by rw [← hnmT, hneq ht, hnmS]

public section

/-- **Strengthened `lazy_delta_reduction_step` soundness** walking compiled
`leanTcLazyDeltaReductionStepSpec` (`EngineWpDefEq2.lean:582`): establishes that `(a1, b1)` ALWAYS
denote valid reductions of `(a, b)` on EVERY non-error status (including `st = 3#32` /
`LK_DELTA_DEF_DIFF`!), discharging BOTH `TcLowerDefEqInv.lazy_delta_step_realizes` and
`lazy_delta_proj_realizes_strong`! -/
theorem lazy_delta_step_realizes_strong_of_lower
    {env lkenv tc inv den M denLevels denCInfo denRh Γext Γc}
    (hmE : TcEnvMeta env lkenv den.expr) (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (ho : TcDeltaLowerOps tc inv den denLevels denCInfo denRh Γext) (hext : ExtSub Γext Γc)
    {k Δ lps rt a b a' b' A Ts m Q} (hm : inv Δ lps k m)
    (hda : denVOf env lkenv lps den.expr Δ a a') (hdb : denVOf env lkenv lps den.expr Δ b b')
    (haT : env.HasType lps.length Δ.toVCtx a' A) (hbT : env.HasType lps.length Δ.toVCtx b' Ts)
    (hQuick : ∀ {x y x' y' T m' Q'}, inv Δ lps k m' →
      denVOf env lkenv lps den.expr Δ x x' → denVOf env lkenv lps den.expr Δ y y' →
      env.HasType lps.length Δ.toVCtx x' T → (∃ Ty, env.HasType lps.length Δ.toVCtx y' Ty) →
      (∀ ok r err m'', inv Δ lps k m'' →
        (ok = true → r = 1#32 → env.IsDefEq lps.length Δ.toVCtx x' y' T) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_quick_is_def_eq" t4 tExpU (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False))
    (hWhnfCore : ∀ {x x' T cr' cp' m' Q'}, inv Δ lps k m' →
      denVOf env lkenv lps den.expr Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ r m'', inv Δ lps k m'' →
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf_core" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False))
    (hDefEqArgs : ∀ {x y x' y' T m' Q'}, inv Δ lps k m' →
      SameAppHead lps den.expr x y →
      denVOf env lkenv lps den.expr Δ x x' → denVOf env lkenv lps den.expr Δ y y' →
      env.HasType lps.length Δ.toVCtx x' T → (∃ Ty, env.HasType lps.length Δ.toVCtx y' Ty) →
      (∀ ok eq err m'', inv Δ lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx x' y' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq_args" t4 tExpB (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False))
    (hUnfProj : ∀ {x x' T m' Q'}, inv Δ lps k m' →
      denVOf env lkenv lps den.expr Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ ok hv r err m'', inv Δ lps k m'' →
        (ok = true → hv = true → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_try_unfold_proj_app" t3 tExpOE (rt, tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ a1 b1 st err m', inv Δ lps k m' →
      (err = 0#32 →
        (st = 2#32 → env.IsDefEq lps.length Δ.toVCtx a' b' A) ∧
        (∃ a1' b1', denVOf env lkenv lps den.expr Δ a1 a1' ∧
          denVOf env lkenv lps den.expr Δ b1 b1' ∧
          env.IsDefEq lps.length Δ.toVCtx a' a1' A ∧
          env.IsDefEq lps.length Δ.toVCtx b' b1' Ts)) →
      Q (a1, b1, st, err, ()) m') :
    leanTcLazyDeltaReductionStepSpec Γc (rt, tc, a, b, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨aE, hdAE, htrA⟩ := hda
  obtain ⟨bE, hdBE, htrB⟩ := hdb
  have hdaV : denVOf env lkenv lps den.expr Δ a a' := ⟨aE, hdAE, htrA⟩
  have hdbV : denVOf env lkenv lps den.expr Δ b b' := ⟨bE, hdBE, htrB⟩
  have hred0 : ∃ a1' b1', denVOf env lkenv lps den.expr Δ a a1' ∧
      denVOf env lkenv lps den.expr Δ b b1' ∧
      env.IsDefEq lps.length Δ.toVCtx a' a1' A ∧ env.IsDefEq lps.length Δ.toVCtx b' b1' Ts :=
    ⟨a', b', hdaV, hdbV, haT, hbT⟩
  have hretErr0 : ∀ ec m', inv Δ lps k m' →
      cDec1N Γc rt 4 (fun m'' => Q (a, b, 4#32, ec, ()) m'') m' := fun ec m' hm' =>
    extDec1N_inv hs hext 4 hm' fun m'' hm'' =>
      hQ a b 4#32 ec m'' hm'' fun _ => ⟨fun hc => absurd hc (by decide), hred0⟩
  have hunfLeft : ∀ m', inv Δ lps k m' →
      mTcUnfoldWhnfCore Γc rt tc a
        (fun ec => cDec1N Γc rt 4 (fun m'' => Q (a, b, 4#32, ec, ()) m''))
        (fun wt => cDec Γc rt a (cDec Γc rt 1#64 (leanTcDeltaStepQuick Γc rt tc wt b Q))) m' :=
    fun m' hm' => by
      refine extUnfoldWhnfCore_inv hs hext hm' hdaV haT hWhnfCore hretErr0
        fun wt m2 hm2 ⟨wt', hdwt, hEqWt⟩ => ?_
      ecallD hext hs.dec_ok Δ lps k rt a m2 _ hm2 fun _ m3 hm3 => ?_
      ecallD hext hs.dec_ok Δ lps k rt 1#64 m3 _ hm3 fun _ m4 hm4 => ?_
      exact deltaStepQuick_strong hmE hs hext hm4 hdbV hdwt hdbV hEqWt hbT hQuick hQ
  have hunfRight : ∀ m', inv Δ lps k m' →
      mTcUnfoldWhnfCore Γc rt tc b
        (fun ec => cDec1N Γc rt 4 (fun m'' => Q (a, b, 4#32, ec, ()) m''))
        (fun ws => cDec Γc rt b (cDec Γc rt 1#64 (leanTcDeltaStepQuick Γc rt tc a ws Q))) m' :=
    fun m' hm' => by
      refine extUnfoldWhnfCore_inv hs hext hm' hdbV hbT hWhnfCore hretErr0
        fun ws m2 hm2 ⟨ws', hdws, hEqWs⟩ => ?_
      ecallD hext hs.dec_ok Δ lps k rt b m2 _ hm2 fun _ m3 hm3 => ?_
      ecallD hext hs.dec_ok Δ lps k rt 1#64 m3 _ hm3 fun _ m4 hm4 => ?_
      exact deltaStepQuick_strong hmE hs hext hm4 hdbV hdaV hdws haT hEqWs hQuick hQ
  dsimp only [leanTcLazyDeltaReductionStepSpec, mTcStPool, mRd64]
  obtain ⟨st, R1, h1, _, _, _, pool, R3, h3, _, _, _, _⟩ := hs.inv_ptrs Δ lps k m hm
  refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
  ecallD hext ho.isDelta_ok Δ lps k a aE m _ hm hdAE fun dt m1 hm1 hdt => ?_
  ecallD hext ho.isDelta_ok Δ lps k b bE m1 _ hm1 hdBE fun ds m2 hm2 hds => ?_
  dsimp only
  by_cases h00 : dt = 0#64 ∧ ds = 0#64
  · rw [ite_eq_left h00]
    exact extDec1N_inv hs hext 4 hm2 fun m3 hm3 =>
      hQ a b 1#32 0#32 m3 hm3 fun _ => ⟨fun hc => absurd hc (by decide), hred0⟩
  · rw [ite_eq_right h00]
    by_cases h10 : dt ≠ 0#64 ∧ ds = 0#64
    · rw [ite_eq_left h10]
      refine cCall_direct (hUnfProj hm2 hdbV hbT fun ok hv sn err m3 hm3 hsn => ?_)
      dsimp only; cases ok
      · simp only [↓reduceIte]; exact hretErr0 err m3 hm3
      · simp only [Bool.true_eq_false, ↓reduceIte]; cases hv
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hunfLeft m3 hm3
        · simp only [↓reduceIte]
          obtain ⟨sn', hdsn, hEqSn⟩ := hsn rfl rfl
          ecallD hext hs.dec_ok Δ lps k rt b m3 _ hm3 fun _ m4 hm4 => ?_
          ecallD hext hs.dec_ok Δ lps k rt 1#64 m4 _ hm4 fun _ m5 hm5 => ?_
          exact deltaStepQuick_strong hmE hs hext hm5 hdbV hdaV hdsn haT hEqSn hQuick hQ
    · rw [ite_eq_right h10]
      by_cases h01 : dt = 0#64 ∧ ds ≠ 0#64
      · rw [ite_eq_left h01]
        refine cCall_direct (hUnfProj hm2 hdaV haT fun ok hv tn err m3 hm3 htn => ?_)
        dsimp only; cases ok
        · simp only [↓reduceIte]; exact hretErr0 err m3 hm3
        · simp only [Bool.true_eq_false, ↓reduceIte]; cases hv
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact hunfRight m3 hm3
          · simp only [↓reduceIte]
            obtain ⟨tn', hdtn, hEqTn⟩ := htn rfl rfl
            ecallD hext hs.dec_ok Δ lps k rt a m3 _ hm3 fun _ m4 hm4 => ?_
            ecallD hext hs.dec_ok Δ lps k rt 1#64 m4 _ hm4 fun _ m5 hm5 => ?_
            exact deltaStepQuick_strong hmE hs hext hm5 hdbV hdtn hdbV hEqTn hbT hQuick hQ
      · rw [ite_eq_right h01]
        have hdtNe : dt ≠ 0#64 := fun hz => h01 ⟨hz, fun hs0 => h00 ⟨hz, hs0⟩⟩
        have hdsNe : ds ≠ 0#64 := fun hz => h10 ⟨hdtNe, hz⟩
        obtain ⟨ciT, nmT, lsT, argsT, hdtCi, haEq, hnmT⟩ := hdt hdtNe
        obtain ⟨ciS, nmS, lsS, argsS, hdsCi, hbEq, hnmS⟩ := hds hdsNe
        ecallD hext ho.cinfoHints_ok Δ lps k dt ciT m2 _ hm2 hdtCi fun ht m3 hm3 ⟨rhT, hrhT⟩ => ?_
        ecallD hext ho.cinfoHints_ok Δ lps k ds ciS m3 _ hm3 hdsCi fun hsH m4 hm4 ⟨rhS, hrhS⟩ => ?_
        ecallD hext ho.rhCompare_ok Δ lps k ht hsH rhT rhS m4 _ hm4 hrhT hrhS fun cmp m5 hm5 => ?_
        dsimp only
        by_cases hc0 : cmp = 0#32
        · rw [ite_eq_left hc0]; exact hunfLeft m5 hm5
        · rw [ite_eq_right hc0]
          by_cases hc2 : cmp = 2#32
          · rw [ite_eq_left hc2]; exact hunfRight m5 hm5
          · rw [ite_eq_right hc2]
            exact deltaStepEqHints_strong hmE hs ho hext hm ⟨R1, h1⟩ hm5 hdAE hdBE htrA htrB
              haT hbT hdtCi hdsCi haEq hbEq hnmT hnmS hQuick hWhnfCore hDefEqArgs hQ

/-- Exact `TcLowerDefEqInv.lazy_delta_step_realizes` corollary of
`lazy_delta_step_realizes_strong_of_lower`. -/
theorem lazy_delta_step_realizes_of_lower
    {env lkenv tc inv den M denLevels denCInfo denRh Γext Γc}
    (hmE : TcEnvMeta env lkenv den.expr) (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (ho : TcDeltaLowerOps tc inv den denLevels denCInfo denRh Γext) (hext : ExtSub Γext Γc)
    {k Δ lps rt a b a' b' A Ts m Q} (hm : inv Δ lps k m)
    (hda : denVOf env lkenv lps den.expr Δ a a') (hdb : denVOf env lkenv lps den.expr Δ b b')
    (haT : env.HasType lps.length Δ.toVCtx a' A) (hbT : env.HasType lps.length Δ.toVCtx b' Ts)
    (hQuick : ∀ {x y x' y' T m' Q'}, inv Δ lps k m' →
      denVOf env lkenv lps den.expr Δ x x' → denVOf env lkenv lps den.expr Δ y y' →
      env.HasType lps.length Δ.toVCtx x' T → (∃ Ty, env.HasType lps.length Δ.toVCtx y' Ty) →
      (∀ ok r err m'', inv Δ lps k m'' →
        (ok = true → r = 1#32 → env.IsDefEq lps.length Δ.toVCtx x' y' T) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_quick_is_def_eq" t4 tExpU (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False))
    (hWhnfCore : ∀ {x x' T cr' cp' m' Q'}, inv Δ lps k m' →
      denVOf env lkenv lps den.expr Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ r m'', inv Δ lps k m'' →
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf_core" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False))
    (hDefEqArgs : ∀ {x y x' y' T m' Q'}, inv Δ lps k m' →
      SameAppHead lps den.expr x y →
      denVOf env lkenv lps den.expr Δ x x' → denVOf env lkenv lps den.expr Δ y y' →
      env.HasType lps.length Δ.toVCtx x' T → (∃ Ty, env.HasType lps.length Δ.toVCtx y' Ty) →
      (∀ ok eq err m'', inv Δ lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx x' y' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq_args" t4 tExpB (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False))
    (hUnfProj : ∀ {x x' T m' Q'}, inv Δ lps k m' →
      denVOf env lkenv lps den.expr Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ ok hv r err m'', inv Δ lps k m'' →
        (ok = true → hv = true → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_try_unfold_proj_app" t3 tExpOE (rt, tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ a1 b1 st err m', inv Δ lps k m' →
      (err = 0#32 →
        (st = 2#32 → env.IsDefEq lps.length Δ.toVCtx a' b' A) ∧
        (st ≠ 2#32 → st ≠ 3#32 →
          ∃ a1' b1', denVOf env lkenv lps den.expr Δ a1 a1' ∧
            denVOf env lkenv lps den.expr Δ b1 b1' ∧
            env.IsDefEq lps.length Δ.toVCtx a' a1' A ∧
            env.IsDefEq lps.length Δ.toVCtx b' b1' Ts)) →
      Q (a1, b1, st, err, ()) m') :
    leanTcLazyDeltaReductionStepSpec Γc (rt, tc, a, b, ()) m Q (fun _ _ _ _ => False) :=
  lazy_delta_step_realizes_strong_of_lower hmE hs ho hext hm hda hdb haT hbT
    hQuick hWhnfCore hDefEqArgs hUnfProj fun a1 b1 st err m' hm' h =>
      hQ a1 b1 st err m' hm' fun h0 => let ⟨h2, hred⟩ := h h0; ⟨h2, fun _ _ => hred⟩

end

private theorem lazyDeltaProjLoop_strong_aux {env lkenv tc inv den M Γext Γc}
    (hdm : TcDeltaCicMeta env lkenv) (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hext : ExtSub Γext Γc)
    {kOut Δ lps rt sn idx snN idxN te' se' teTy seTy tN' sN' tProjTy sProjTy A Ts Q}
    (hsn : den.name sn snN) (hidx : den.nat idx idxN)
    (htrPT : TrProj env lkenv lps.length Δ.toVCtx snN idxN te' teTy tN' tProjTy)
    (htrPS : TrProj env lkenv lps.length Δ.toVCtx snN idxN se' seTy sN' sProjTy)
    (htT : env.HasType lps.length Δ.toVCtx tN' A)
    (hsT : env.HasType lps.length Δ.toVCtx sN' Ts)
    (hStep : ∀ {k' a b a' b' T1 T2 m' Q'}, k' ≤ kOut → inv Δ lps k' m' →
      denVOf env lkenv lps den.expr Δ a a' → denVOf env lkenv lps den.expr Δ b b' →
      env.HasType lps.length Δ.toVCtx a' T1 → env.HasType lps.length Δ.toVCtx b' T2 →
      (∀ a1 b1 st err m'', inv Δ lps k' m'' →
        (err = 0#32 →
          (st = 2#32 → env.IsDefEq lps.length Δ.toVCtx a' b' T1) ∧
          (∃ a1' b1', denVOf env lkenv lps den.expr Δ a1 a1' ∧
            denVOf env lkenv lps den.expr Δ b1 b1' ∧
            env.IsDefEq lps.length Δ.toVCtx a' a1' T1 ∧
            env.IsDefEq lps.length Δ.toVCtx b' b1' T2)) →
        Q' (a1, b1, st, err, ()) m'') →
      Γc "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes (rt, tc, a, b, ()) m' Q'
        (fun _ _ _ _ => False))
    (hReduceProj : ∀ {k' c sn0 idx0 snN0 idxN0 inner' innerTy c' proj' projTy T m' Q'},
      k' ≤ kOut → inv Δ lps k' m' →
      denVOf env lkenv lps den.expr Δ c c' → den.name sn0 snN0 → idx0.toNat = idxN0 →
      env.IsDefEq lps.length Δ.toVCtx inner' c' innerTy →
      TrProj env lkenv lps.length Δ.toVCtx snN0 idxN0 inner' innerTy proj' projTy →
      env.HasType lps.length Δ.toVCtx proj' T →
      (∀ r m'', inv Δ lps k' m'' →
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx proj' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_reduce_proj_core" t4 t1 (tc, c, sn0, idx0, ()) m' Q' (fun _ _ _ _ => False))
    (hDefEqCore : ∀ {k' a b a' b' T m' Q'}, k' ≤ kOut → inv Δ lps k' m' →
      denVOf env lkenv lps den.expr Δ a a' → denVOf env lkenv lps den.expr Δ b b' →
      env.HasType lps.length Δ.toVCtx a' T → (∃ Ty, env.HasType lps.length Δ.toVCtx b' Ty) →
      (∀ ok eq err m'', inv Δ lps k' m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ ok eq err m', inv Δ lps kOut m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx tN' sN' A) →
      Q (ok, eq, err, ()) m')
    (k : Nat) (hk : k ≤ kOut) (a b : BitVec 64) (a' b' : VExpr) (m : Mem 64)
    (hm : inv Δ lps k m)
    (hda : denVOf env lkenv lps den.expr Δ a a') (hdb : denVOf env lkenv lps den.expr Δ b b')
    (hdeqA : env.IsDefEq lps.length Δ.toVCtx te' a' teTy)
    (hdeqB : env.IsDefEq lps.length Δ.toVCtx se' b' seTy) :
    leanTcLazyDeltaProjLoop Γc rt tc sn idx Q (k + 1) a b m := by
  have hwf := hs.inv_ctx_wf Δ lps k m hm
  dsimp only [leanTcLazyDeltaProjLoop]
  obtain ⟨flV, Rfl, hmfl, hfle, hupd⟩ := hs.inv_fuel Δ lps k m hm
  refine ⟨flV, Rfl, hmfl, ?_⟩
  by_cases hfl0 : flV = 0#64
  · rw [ite_eq_left hfl0]
    refine extFail_inv hs hext hm fun ec m1 hm1 => ?_
    ecallD hext hs.dec_ok Δ lps k rt a m1 _ hm1 fun _ m2 hm2 => ?_
    ecallD hext hs.dec_ok Δ lps k rt b m2 _ hm2 fun _ m3 hm3 =>
      hQ false false ec m3 (hs.inv_mono hk hm3) fun hc => by cases hc
  · rw [ite_eq_right hfl0]; intro m1 hm1
    have hflpos : 0 < flV.toNat := by
      have : flV.toNat ≠ 0 := fun hz => hfl0 (BitVec.eq_of_toNat_eq hz); omega
    cases k with
    | zero => omega
    | succ k' =>
      have hk'le : k' ≤ kOut := by omega
      have hm1' : inv Δ lps k' m1 := hs.inv_mono (by omega) (hupd hfl0 m1 hm1)
      refine cCall_direct (hStep hk'le hm1' hda hdb hdeqA.refl_r hdeqB.refl_r
        fun a1 b1 st err m2 hm2 hstep => ?_)
      have hdecPair : ∀ res m', inv Δ lps k' m' →
          (res.1 = true → res.2.1 = true → env.IsDefEq lps.length Δ.toVCtx tN' sN' A) →
          cDec1N Γc rt 2 (cDec Γc rt a1 (cDec Γc rt b1 (fun m'' => Q res m''))) m' := by
        rintro ⟨ok, eq, errR, ⟨⟩⟩ m' hm' hres
        refine extDec1N_inv hs hext 2 hm' fun m3 hm3 => ?_
        ecallD hext hs.dec_ok Δ lps k' rt a1 m3 _ hm3 fun _ m4 hm4 => ?_
        ecallD hext hs.dec_ok Δ lps k' rt b1 m4 _ hm4 fun _ m5 hm5 =>
          hQ ok eq errR m5 (hs.inv_mono hk'le hm5) hres
      refine extDec1N_inv hs hext 4 hm2 fun m3 hm3 => ?_
      by_cases herr : err ≠ 0#32
      · rw [ite_eq_left herr]; exact hdecPair (false, false, err, ()) m3 hm3 fun hc => by cases hc
      · rw [ite_eq_right herr]
        obtain ⟨hEq2, hRed⟩ := hstep (Decidable.of_not_not herr)
        by_cases hs2 : st = 2#32
        · rw [ite_eq_left hs2]
          have hAB := hEq2 hs2
          have hBSe := hdm.defeq_cast_expr hwf (.symm hdeqB) hAB.refl_r
          have hTeSe : env.IsDefEq lps.length Δ.toVCtx te' se' teTy :=
            .trans hdeqA (.trans hAB hBSe)
          exact hdecPair (true, true, 0#32, ()) m3 hm3 fun _ _ =>
            hdm.proj_congr hwf htrPT htrPS hTeSe htT
        · rw [ite_eq_right hs2]
          obtain ⟨a1', b1', hda1, hdb1, hdaEq, hdbEq⟩ := hRed
          have hdeqA1 : env.IsDefEq lps.length Δ.toVCtx te' a1' teTy := .trans hdeqA hdaEq
          have hdeqB1 : env.IsDefEq lps.length Δ.toVCtx se' b1' seTy := .trans hdeqB hdbEq
          by_cases h13 : st = 1#32 ∨ st = 3#32
          · rw [ite_eq_left h13]
            have hfb : ∀ m4, inv Δ lps k' m4 →
                cCall Γc "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, a1, b1, ())
                  (fun res => cDec1N Γc rt 2 (cDec Γc rt a1 (cDec Γc rt b1
                    (fun m'' => Q res m'')))) m4 := fun m4 hm4 =>
              cCall_direct (hDefEqCore hk'le hm4 hda1 hdb1 hdeqA1.refl_r ⟨_, hdeqB1.refl_r⟩
                fun ok eq errD m5 hm5 hdeqD =>
                  hdecPair (ok, eq, errD, ()) m5 hm5 fun hok heq => by
                    have hA1B1 := hdeqD hok heq
                    have hB1Se := hdm.defeq_cast_expr hwf (.symm hdeqB1) hA1B1.refl_r
                    exact hdm.proj_congr hwf htrPT htrPS (.trans hdeqA1 (.trans hA1B1 hB1Se)) htT)
            ecallD hext hs.toProjIdx_ok Δ lps k' idx idxN m3 _ hm3 hidx fun idxV m4 hm4 hidxV => ?_
            dsimp only
            by_cases hff : idxV = 0xFFFFFFFFFFFFFFFF#64
            · rw [ite_eq_left hff]; exact hfb m4 hm4
            · rw [ite_eq_right hff]
              have hidxEq : idxV.toNat = idxN := hidxV hff
              refine cCall_direct (hReduceProj hk'le hm4 hda1 hsn hidxEq hdeqA1 htrPT htT
                fun rawPt m5 hm5 hpt => ?_)
              refine extAdoptTcOptRes_inv hs hext hm5
                (fun ec m' hm' => hdecPair (false, false, ec, ()) m' hm' fun hc => by cases hc)
                (hfb m5 hm5) fun hpt0 => ?_
              obtain ⟨pt', hdpt, hEqPt⟩ := hpt hpt0
              refine cCall_direct (hReduceProj hk'le hm5 hdb1 hsn hidxEq hdeqB1 htrPS hsT
                fun rawPs m6 hm6 hps => ?_)
              refine extAdoptTcOptRes_inv hs hext hm6
                (fun ec m' hm' => by
                  ecallD hext hs.dec_ok Δ lps k' rt rawPt m' _ hm' fun _ m7 hm7 =>
                    hdecPair (false, false, ec, ()) m7 hm7 fun hc => by cases hc)
                (by
                  ecallD hext hs.dec_ok Δ lps k' rt rawPt m6 _ hm6 fun _ m7 hm7 => hfb m7 hm7)
                fun hps0 => ?_
              obtain ⟨ps', hdps, hEqPs⟩ := hps hps0
              refine cCall_direct (hDefEqCore hk'le hm6 hdpt hdps hEqPt.refl_r ⟨_, hEqPs.refl_r⟩
                fun ok eq errD m7 hm7 hptps => ?_)
              ecallD hext hs.dec_ok Δ lps k' rt rawPs m7 _ hm7 fun _ m8 hm8 => ?_
              ecallD hext hs.dec_ok Δ lps k' rt rawPt m8 _ hm8 fun _ m9 hm9 => ?_
              exact hdecPair (ok, eq, errD, ()) m9 hm9 fun hok heq => by
                have hPtPs := hptps hok heq
                have hPsS := hdm.defeq_cast_expr hwf (.symm hEqPs) hPtPs.refl_r
                exact .trans hEqPt (.trans hPtPs hPsS)
          · rw [ite_eq_right h13]
            exact extDec1N_inv hs hext 2 hm3 fun m4 hm4 =>
              lazyDeltaProjLoop_strong_aux hdm hs hext hsn hidx htrPT htrPS htT hsT
                hStep hReduceProj hDefEqCore hQ k' hk'le a1 b1 a1' b1' m4 hm4 hda1 hdb1
                hdeqA1 hdeqB1
termination_by k

public section

/-- Direct fuel-induction proof of `lean__tc_lazy_delta_proj_reduction` walking compiled
`leanTcLazyDeltaProjReductionSpec` + `leanTcLazyDeltaProjLoop` (`EngineWpDefEq2.lean:1210-1250`). -/
theorem lazy_delta_proj_realizes_strong_of_lower {env lkenv tc inv den M Γext Γc}
    (hdm : TcDeltaCicMeta env lkenv) (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hext : ExtSub Γext Γc)
    {k Δ lps rt te se sn idx snN idxN teE seE tN' sN' A Ts m Q} (hm : inv Δ lps k m)
    (hdte : den.expr te teE) (hdse : den.expr se seE)
    (hsn : den.name sn snN) (hidx : den.nat idx idxN)
    (htrT : TrExprS env lkenv lps Δ (.proj snN idxN teE) tN')
    (htrS : TrExprS env lkenv lps Δ (.proj snN idxN seE) sN')
    (htT : env.HasType lps.length Δ.toVCtx tN' A)
    (hsT : env.HasType lps.length Δ.toVCtx sN' Ts)
    (hStep : ∀ {k' a b a' b' T1 T2 m' Q'}, k' ≤ k → inv Δ lps k' m' →
      denVOf env lkenv lps den.expr Δ a a' → denVOf env lkenv lps den.expr Δ b b' →
      env.HasType lps.length Δ.toVCtx a' T1 → env.HasType lps.length Δ.toVCtx b' T2 →
      (∀ a1 b1 st err m'', inv Δ lps k' m'' →
        (err = 0#32 →
          (st = 2#32 → env.IsDefEq lps.length Δ.toVCtx a' b' T1) ∧
          (∃ a1' b1', denVOf env lkenv lps den.expr Δ a1 a1' ∧
            denVOf env lkenv lps den.expr Δ b1 b1' ∧
            env.IsDefEq lps.length Δ.toVCtx a' a1' T1 ∧
            env.IsDefEq lps.length Δ.toVCtx b' b1' T2)) →
        Q' (a1, b1, st, err, ()) m'') →
      Γc "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes (rt, tc, a, b, ()) m' Q'
        (fun _ _ _ _ => False))
    (hReduceProj : ∀ {k' c sn0 idx0 snN0 idxN0 inner' innerTy c' proj' projTy T m' Q'},
      k' ≤ k → inv Δ lps k' m' →
      denVOf env lkenv lps den.expr Δ c c' → den.name sn0 snN0 → idx0.toNat = idxN0 →
      env.IsDefEq lps.length Δ.toVCtx inner' c' innerTy →
      TrProj env lkenv lps.length Δ.toVCtx snN0 idxN0 inner' innerTy proj' projTy →
      env.HasType lps.length Δ.toVCtx proj' T →
      (∀ r m'', inv Δ lps k' m'' →
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx proj' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_reduce_proj_core" t4 t1 (tc, c, sn0, idx0, ()) m' Q' (fun _ _ _ _ => False))
    (hDefEqCore : ∀ {k' a b a' b' T m' Q'}, k' ≤ k → inv Δ lps k' m' →
      denVOf env lkenv lps den.expr Δ a a' → denVOf env lkenv lps den.expr Δ b b' →
      env.HasType lps.length Δ.toVCtx a' T → (∃ Ty, env.HasType lps.length Δ.toVCtx b' Ty) →
      (∀ ok eq err m'', inv Δ lps k' m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ ok eq err m', inv Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx tN' sN' A) →
      Q (ok, eq, err, ()) m') :
    leanTcLazyDeltaProjReductionSpec Γc (rt, tc, te, se, sn, idx, ()) m Q
      (fun _ _ _ _ => False) := by
  cases htrT with
  | proj htrTe hteTy htrPT =>
    cases htrS with
    | proj htrSe hseTy htrPS =>
      dsimp only [leanTcLazyDeltaProjReductionSpec]
      ecallD hext hs.inc_ok Δ lps k te m _ hm fun m1 hm1 => ?_
      ecallD hext hs.inc_ok Δ lps k se m1 _ hm1 fun m2 hm2 => ?_
      exact ⟨k + 1, lazyDeltaProjLoop_strong_aux hdm hs hext hsn hidx htrPT htrPS htT hsT
        hStep hReduceProj hDefEqCore hQ k (Nat.le_refl k) te se _ _ m2 hm2
        ⟨teE, hdte, htrTe⟩ ⟨seE, hdse, htrSe⟩ hteTy hseTy⟩

/-- Master constructor of `TcLowerDefEqDeltaPart` from `(TcEnvMeta, TcDeltaCicMeta, TcLowerCicInv,
TcDeltaLowerOps)`. -/
theorem tcLowerDefEqDeltaPart_of_lower {env lkenv tc inv den M denLevels denCInfo denRh Γext}
    (hmE : TcEnvMeta env lkenv den.expr) (hdm : TcDeltaCicMeta env lkenv)
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (ho : TcDeltaLowerOps tc inv den denLevels denCInfo denRh Γext) :
    TcLowerDefEqDeltaPart env lkenv tc inv den Γext where
  lazy_delta_step_realizes := fun hext =>
    lazy_delta_step_realizes_of_lower hmE hs ho hext
  lazy_delta_step_realizes_strong := fun hext =>
    lazy_delta_step_realizes_strong_of_lower hmE hs ho hext
  lazy_delta_proj_realizes_strong := fun hext =>
    lazy_delta_proj_realizes_strong_of_lower hdm hs hext
  try_unfold_proj_app_realizes := fun hext =>
    try_unfold_proj_app_realizes_of_lower hs hext
  const_after_delta_ok := fun hext =>
    const_after_delta_ok_of_lower hdm hs ho hext
  fvar_after_delta_ok := fun hext =>
    fvar_after_delta_ok_of_lower ho hext
  proj_match_after_delta_ok := fun hext =>
    proj_match_after_delta_ok_of_lower hs ho hext

/-! ## 4. Concrete `SingleFile/UnivHeapDen.lean` (`LkLiveHeapInv` / `LkHeapLeOn S`) Discharge -/

/-- Footprint-scoped `TcDen` over a live closed subgraph `S` of tracked heap `H0`. -/
@[expose] def toTcDenOn (H0 : LkHeapMap) (S : BitVec 64 → Prop) : TcDen where
  expr  := fun p e  => S p ∧ LiveExprIn H0 p e
  level := fun p u  => S p ∧ LiveLevelIn H0 p u
  lit   := fun p l  => S p ∧ LiveLitIn H0 p l
  lps   := fun p xs => S p ∧ LiveLpsIn H0 p xs
  name  := fun p nm => S p ∧ LiveNameIn H0 p nm
  nat   := fun p n  => S p ∧ LiveNatIn H0 p n

/-- Footprint-scoped `List LkLevel` denotation over `(H0, S)`. -/
@[expose] def toDenLevelsOn (H0 : LkHeapMap) (S : BitVec 64 → Prop)
    (p : BitVec 64) (ls : List LkLevel) : Prop :=
  S p ∧ LiveLevelsIn H0 p ls

/-- Footprint-scoped `LkConstInfo` denotation over `(H0, S)`. -/
@[expose] def toDenCInfoOn (H0 : LkHeapMap) (S : BitVec 64 → Prop)
    (p : BitVec 64) (ci : LkConstInfo) : Prop :=
  S p ∧ LiveCInfoIn H0 p ci

/-- Footprint-scoped `LkReducibilityHints` denotation over `(H0, S)` (tagged scalars `1#64`/`3#64`
need no heap membership; boxed `.regularHint` pointers live inside `S`). -/
@[expose] def toDenRhOn (H0 : LkHeapMap) (S : BitVec 64 → Prop)
    (p : BitVec 64) (rh : LkReducibilityHints) : Prop :=
  rh.Realizes H0 LkPersistMap.empty p ∧ (isTaggedScalar p = false → S p)

/-- Concrete `LkLiveHeapInv`-backed heap contract linking an abstract TypeChecker invariant
`inv Δ lps k m` to a tracked live heap `H : LkHeapMap` (`UnivHeapDen.LkLiveHeapInv rt H m`),
disjoint `tc -> st -> (rt, pool, env)` cells, and child-closed denotations. -/
structure TcLiveHeapBacked (rt st tc : BitVec 64)
    (inv : VLCtx → List LkName → Nat → Mem 64 → Prop)
    (den : TcDen) (denLevels : BitVec 64 → List LkLevel → Prop)
    (denCInfo : BitVec 64 → LkConstInfo → Prop)
    (denRh : BitVec 64 → LkReducibilityHints → Prop) : Prop where
  denName_func : ∀ p n1 n2, den.name p n1 → den.name p n2 → n1 = n2
  denCInfo_func : ∀ p c1 c2, denCInfo p c1 → denCInfo p c2 → c1 = c2
  inv_live : ∀ {Δ lps k m}, inv Δ lps k m →
    ∃ (H : LkHeapMap) (pool envP : BitVec 64) (R : Mem 64 → Prop),
      LkLiveHeapInv rt H m ∧ LkHeapMpzWf H ∧
      (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
        cell64 (st + 16#64) envP ⋆ R) m ∧
      (∀ p e, den.expr p e → LiveExprIn H p e) ∧
      (∀ p nm, den.name p nm → LiveNameIn H p nm) ∧
      (∀ p n, den.nat p n → LiveNatIn H p n) ∧
      (∀ p ls, denLevels p ls → LiveLevelsIn H p ls) ∧
      (∀ p ci, denCInfo p ci → LiveCInfoIn H p ci) ∧
      (∀ p rh, denRh p rh → lkRhValAt p rh m) ∧
      (∀ p nm ls np, den.expr p (.const nm ls) → UpCell64 m (p + 8#64) np → den.name np nm) ∧
      (∀ p nm ls lp, den.expr p (.const nm ls) → UpCell64 m (p + 16#64) lp → denLevels lp ls) ∧
      (∀ p id np, den.expr p (.fvar id) → UpCell64 m (p + 8#64) np → den.name np id) ∧
      (∀ p nm ls (args : List LkExpr) hdP,
        den.expr p (args.foldl .app (.const nm ls)) →
        lkAppSpineMem m p hdP args.length → den.expr hdP (.const nm ls)) ∧
      (∀ ci ciV np, denCInfo ci ciV → LiveNameIn H np ciV.name →
        (∃ vp cvp, UpCell64 m (ci + 8#64) vp ∧ UpCell64 m (vp + 8#64) cvp ∧
          UpCell64 m (cvp + 8#64) np) → den.name np ciV.name) ∧
      (∀ ci ciV hp rh, denCInfo ci ciV → lkRhValAt hp rh m →
        ((hp = 1#64 ∧ rh = .opaqueHint) ∨
         ((∃ dv, ciV = .defnInfo dv) ∧
          ∃ vp, UpCell64 m (ci + 8#64) vp ∧ UpCell64 m (vp + 24#64) hp)) → denRh hp rh)

/-- Real compiled lower-layer specs satisfied by `Γext` (matching `Runtime/Spec.lean`,
`Env/ProofsUpstreamBase.lean`, `Core/ProofsCoreAlgReplace.lean`, `Env/Spec.lean`, and
`TypeChecker/EngineWpState2.lean`). -/
structure TcLiveDeltaExterns (rt st tc : BitVec 64)
    (inv : VLCtx → List LkName → Nat → Mem 64 → Prop)
    (denCInfo : BitVec 64 → LkConstInfo → Prop)
    (SLevEqv : Spec [i64, i64, i64, i64] [i32])
    (SFind : Spec [i64, i64, i64, i64] [i64]) (Γext : Env) : Prop where
  ctorGet_spec : Γext.Has "lk_ctor_get" lkCtorGetSpec
  nameEq_spec : Γext.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec
  natBeq_spec : Γext.Has "lk_nat_beq" Env.ProofsUpstreamBase.lkNatBeqRoSpec
  getAppFn_spec : Γext.Has "lk_expr_get_app_fn" lkExprGetAppFnSpec
  cinfoName_spec : Γext.Has "lk_cinfo_name" (lkCinfoCValFieldSpec 0)
  cinfoHints_spec : Γext.Has "lk_cinfo_hints" lkCinfoHintsSpec
  rhCompare_spec : Γext.Has "lk_rh_compare" lkRhCompareSpec
  rhIsRegular_spec : Γext.Has "lk_rh_is_regular" (lkRhIsTagSpec 2#32)
  levelListEquiv_spec : Γext.Has "lk_tc_level_list_equiv" (lkTcLevelListEquivSpec SLevEqv)
  isDelta_spec : Γext.Has "lk_tc_is_delta" (lkTcIsDeltaSpec SFind)
  levEqv_ok : ∀ Δ lps k pool q1 q2 u1 u2 H m (Q' : Post [i32]),
    inv Δ lps k m → LkLiveHeapInv rt H m → LiveLevelIn H q1 u1 → LiveLevelIn H q2 u2 →
    (∀ r m', inv Δ lps k m' → (∃ H', LkLiveHeapInv rt H' m' ∧ H ⊆_heap H') →
      (r ≠ 2#32 → r ≠ 0#32 → ∀ v1 v2,
        lkLevelToVLevel lps u1 = some v1 → lkLevelToVLevel lps u2 = some v2 → v1.Equiv v2) →
      Q' (r, ()) m') →
    lkCps SLevEqv (rt, pool, q1, q2, ()) Q' m
  setErr_spec : ∀ Δ lps k m (Q' : Post []), inv Δ lps k m →
    (∀ m', inv Δ lps k m' → Q' () m') →
    lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ()) Q' m
  envFind_ok : ∀ Δ lps k pool envP nmP nm H m (Q' : Post [i64]),
    inv Δ lps k m → LkLiveHeapInv rt H m → LiveNameIn H nmP nm →
    (∀ ci m', inv Δ lps k m' →
      (∃ H', LkLiveHeapInv rt H' m' ∧ H ⊆_heap H' ∧
        (ci ≠ 0#64 → ∃ ciV, LiveCInfoIn H' ci ciV ∧ denCInfo ci ciV ∧ ciV.name = nm)) →
      Q' (ci, ()) m') →
    lkCps SFind (rt, pool, envP, nmP, ()) Q' m
  psetContains_fail_ok : ∀ Δ lps k rt' pool a b m (Q : Post [i32]), inv Δ lps k m →
    (∀ r m', inv Δ lps k m' → Q (r, ()) m') →
    Γext "lk_expr_pset_contains" t5 [i32] (rt', pool, st + 184#64, a, b, ()) m Q
      (fun _ _ _ _ => False)

end

private theorem lkExprAppDecomp_foldl_app :
    ∀ (args : List LkExpr) (hd : LkExpr),
      lkExprAppDecomp (args.foldl .app hd) =
        ((lkExprAppDecomp hd).1, (lkExprAppDecomp hd).2 ++ args)
  | [], hd => by simp only [List.foldl_nil, List.append_nil]
  | a :: rest, hd => by
    have ih := lkExprAppDecomp_foldl_app rest (.app hd a)
    dsimp only [List.foldl_cons, lkExprAppDecomp] at ih ⊢
    rw [ih, List.append_assoc]; rfl

private theorem lkExprAppDecomp_foldl_const (nm : LkName) (ls : List LkLevel)
    (args : List LkExpr) :
    lkExprAppDecomp (args.foldl .app (.const nm ls)) = (.const nm ls, args) := by
  have h := lkExprAppDecomp_foldl_app args (.const nm ls)
  simpa only [lkExprAppDecomp, List.nil_append] using h

private theorem lkAppSpineMem_det {m : Mem 64} :
    ∀ {k : Nat} {p hd1 hd2 : BitVec 64},
      lkAppSpineMem m p hd1 k → lkAppSpineMem m p hd2 k → hd1 = hd2
  | 0, _, _, _, h1, h2 => h1.1.symm.trans h2.1
  | k + 1, p, hd1, hd2, h1, h2 => by
    rcases h1 with ⟨_, hdr1, fn1, R1, _, hm1, hs1⟩
    rcases h2 with ⟨_, hdr2, fn2, R2, _, hm2, hs2⟩
    have hc1 : UpCell64 m (p + 8#64) fn1 :=
      ⟨LeanObjHdr.bytesRep.atPtr p hdr1 ⋆ R1, by fperm hm1⟩
    have hc2 : UpCell64 m (p + 8#64) fn2 :=
      ⟨LeanObjHdr.bytesRep.atPtr p hdr2 ⋆ R2, by fperm hm2⟩
    have hfn : fn1 = fn2 := upCell64_det hc1 hc2
    exact lkAppSpineMem_det hs1 (hfn ▸ hs2)

private theorem liveExprIn_appSpine_on {rt : BitVec 64} {S : BitVec 64 → Prop}
    {H0 H : LkHeapMap} {m : Mem 64}
    (hle : LkHeapLeOn S H0 H) (hcl : HeapClosed H0 S) (hlive : LkLiveHeapInv rt H m) :
    ∀ {p : BitVec 64} {e : LkExpr}, S p → LiveExprIn H0 p e →
      ∃ hdP : BitVec 64,
        S hdP ∧ lkAppSpineMem m p hdP (lkExprAppDecomp e).2.length ∧
        LiveExprIn H0 hdP (lkExprAppDecomp e).1
  | p, .app f a, hSp, he => by
    have ⟨fp, ap, hc, hf, _⟩ := he
    have hSfp : S fp := hcl p fp hSp (Or.inl ⟨5, [fp, ap], _, hc, by simp⟩)
    have hcH := lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hSp hc
    obtain ⟨hdP, hShd, hsp, hhd⟩ := liveExprIn_appSpine_on hle hcl hlive hSfp hf
    obtain ⟨Rf, hRf⟩ := liveCtor_upField hlive hcH (i := 0) (by simp)
    obtain ⟨hdP', hsp', _⟩ :=
      liveExprIn_appSpine hlive (liveExprIn_mono_on hle hcl hSp (e := .app f a) he)
    have hlen : (lkExprAppDecomp (.app f a)).2.length = (lkExprAppDecomp f).2.length + 1 := by
      simp [lkExprAppDecomp]
    rw [hlen] at hsp'
    have heq : hdP' = hdP := by
      rcases hsp' with ⟨_, hdr', fp', R', _, hm', hspF⟩
      have hfpEq : fp' = fp := upCell64_det
        ⟨LeanObjHdr.bytesRep.atPtr p hdr' ⋆ R', by fperm hm'⟩ ⟨Rf, hRf⟩
      exact lkAppSpineMem_det (hfpEq ▸ hspF) hsp
    exact ⟨hdP, hShd, by rw [hlen, ← heq]; exact hsp', hhd⟩
  | p, .bvar _, hSp, he | p, .fvar _, hSp, he | p, .mvar _, hSp, he | p, .sort _, hSp, he
  | p, .const _ _, hSp, he | p, .lam _ _ _ _, hSp, he | p, .forallE _ _ _ _, hSp, he
  | p, .letE _ _ _ _ _, hSp, he | p, .lit _, hSp, he | p, .mdata _ _, hSp, he
  | p, .proj _ _ _, hSp, he => by
    obtain ⟨hdP, hsp, _⟩ := liveExprIn_appSpine hlive (liveExprIn_mono_on hle hcl hSp he)
    have hEq : hdP = p := hsp.1.symm
    exact ⟨p, hSp, hEq ▸ hsp, he⟩

private theorem rh_realizes_mono_on {S : BitVec 64 → Prop} {H0 H : LkHeapMap}
    (hle : LkHeapLeOn S H0 H) {p : BitVec 64} {rh : LkReducibilityHints}
    (h : toDenRhOn H0 S p rh) : rh.Realizes H LkPersistMap.empty p := by
  cases rh with
  | opaqueHint | abbrevHint => exact h.1
  | regularHint _ =>
    exact lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn (h.2 h.1.2.1) h.1

public section

/-- Direct footprint-scoped instantiation of `TcLiveHeapBacked` from `SingleFile/UnivHeapDen.lean`
(`LkHeapLeOn S H0 H` + `HeapClosed H0 S` + `LkLiveHeapInv rt H m`), permitting arbitrary fresh
allocations, `lk_inc`, shared `lk_dec`, and freeing dead temporaries outside `S`! -/
theorem tcLiveHeapBacked_of_heapLeOn {rt st tc : BitVec 64}
    {H0 : LkHeapMap} {S : BitVec 64 → Prop}
    {inv : VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hwf0 : LkHeapWf H0) (hcl0 : HeapClosed H0 S)
    (hinv : ∀ {Δ lps k m}, inv Δ lps k m →
      ∃ (H : LkHeapMap) (pool envP : BitVec 64) (R : Mem 64 → Prop),
        LkLiveHeapInv rt H m ∧ LkHeapMpzWf H ∧ LkHeapLeOn S H0 H ∧
        (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
          cell64 (st + 16#64) envP ⋆ R) m) :
    TcLiveHeapBacked rt st tc inv (toTcDenOn H0 S) (toDenLevelsOn H0 S)
      (toDenCInfoOn H0 S) (toDenRhOn H0 S) where
  denName_func := fun _ _ _ h1 h2 => liveNameIn_func hwf0 h1.2 h2.2
  denCInfo_func := fun _ _ _ h1 h2 => liveCInfoIn_func hwf0 h1.2 h2.2
  inv_live := fun {Δ lps k m} hm => by
    obtain ⟨H, pool, envP, R, hlive, hmpz, hle, hptrs⟩ := hinv hm
    refine ⟨H, pool, envP, R, hlive, hmpz, hptrs,
      fun _ _ h => liveExprIn_mono_on hle hcl0 h.1 h.2,
      fun _ _ h => liveNameIn_mono_on hle hcl0 h.1 h.2,
      fun _ _ h => liveNatIn_mono_on hle h.1 h.2,
      fun _ _ h => liveLevelsIn_mono_on hle hcl0 h.1 h.2,
      fun _ _ h => liveCInfoIn_mono_on hle hcl0 h.1 h.2,
      fun _ _ h => liveRh_lkRhValAt hlive (rh_realizes_mono_on hle h),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p nm ls np ⟨hSp, hce⟩ hcell
      rcases hce with ⟨np0, lp0, hc, hnm, _, _⟩
      have hSnp : S np0 := hcl0 p np0 hSp (Or.inl ⟨4, [np0, lp0], _, hc, by simp⟩)
      have hcH := lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hSp hc
      have h0 := liveCtor_upField hlive hcH (i := 0) (by simp)
      have heq : np = np0 := upCell64_det hcell h0
      exact heq ▸ ⟨hSnp, hnm⟩
    · intro p nm ls lp ⟨hSp, hce⟩ hcell
      rcases hce with ⟨np0, lp0, hc, _, hls, _⟩
      have hSlp : S lp0 := hcl0 p lp0 hSp (Or.inl ⟨4, [np0, lp0], _, hc, by simp⟩)
      have hcH := lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hSp hc
      have h1 := liveCtor_upField hlive hcH (i := 1) (by simp)
      have heq : lp = lp0 := upCell64_det hcell h1
      exact heq ▸ ⟨hSlp, hls⟩
    · intro p id np ⟨hSp, hfe⟩ hcell
      rcases hfe with ⟨np0, hc, hnm⟩
      have hSnp : S np0 := hcl0 p np0 hSp (Or.inl ⟨1, [np0], _, hc, by simp⟩)
      have hcH := lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hSp hc
      have h0 := liveCtor_upField hlive hcH (i := 0) (by simp)
      have heq : np = np0 := upCell64_det hcell h0
      exact heq ▸ ⟨hSnp, hnm⟩
    · intro p nm ls args hdP ⟨hSp, he⟩ hsp
      obtain ⟨hdP0, hShd, hsp0, hhd⟩ := liveExprIn_appSpine_on hle hcl0 hlive hSp he
      rw [lkExprAppDecomp_foldl_const] at hsp0 hhd
      have heq : hdP = hdP0 := lkAppSpineMem_det hsp hsp0
      exact heq ▸ ⟨hShd, hhd⟩
    · intro ci ciV np ⟨hSci, hci⟩ _ ⟨vp, cvp, hvp, hcvp, hnp⟩
      have hciH : LiveCInfoIn H ci ciV := liveCInfoIn_mono_on hle hcl0 hSci hci
      have hCVal : ∃ vp0 cvp0 np0, S np0 ∧ LiveNameIn H0 np0 ciV.name ∧
          UpCell64 m (ci + 8#64) vp0 ∧ UpCell64 m (vp0 + 8#64) cvp0 ∧
          UpCell64 m (cvp0 + 8#64) np0 := by
        have hstep : ∀ {vp0 cvp0 : BitVec 64} {tag : Nat} {objs : List (BitVec 64)}
            {sc : List UInt8},
            S vp0 →
            LkTwoZoneCtor H0 LkPersistMap.empty ci tag [vp0] [] →
            LkTwoZoneCtor H0 LkPersistMap.empty vp0 0 (cvp0 :: objs) sc →
            ciV.toConstantVal.Realizes H0 LkPersistMap.empty cvp0 →
            ∃ vp1 cvp1 np0, S np0 ∧ LiveNameIn H0 np0 ciV.name ∧
              UpCell64 m (ci + 8#64) vp1 ∧ UpCell64 m (vp1 + 8#64) cvp1 ∧
              UpCell64 m (cvp1 + 8#64) np0 := by
          intro vp0 cvp0 tag objs sc hSvp hc hvc hcv
          have hScvp : S cvp0 := hcl0 vp0 cvp0 hSvp (Or.inl ⟨0, cvp0 :: objs, sc, hvc, by simp⟩)
          rcases hcvEq : ciV.toConstantVal with ⟨nm, lps, ty⟩
          rw [hcvEq] at hcv
          rcases hcv with ⟨np0, lp0, tp0, hcvc, hnm, _, _⟩
          have hSnp : S np0 := hcl0 cvp0 np0 hScvp (Or.inl ⟨0, [np0, lp0, tp0], [], hcvc, by simp⟩)
          have hnmEq : nm = ciV.name := by unfold LkConstInfo.name; rw [hcvEq]
          exact ⟨vp0, cvp0, np0, hSnp, hnmEq ▸ hnm,
            liveCtor_upField hlive (lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hSci hc)
              (i := 0) (by simp),
            liveCtor_upField hlive (lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hSvp hvc)
              (i := 0) (by simp),
            liveCtor_upField hlive (lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hScvp hcvc)
              (i := 0) (by simp)⟩
        cases ciV with
        | axInfo v =>
          rcases v with ⟨cv, _⟩; rcases hci with ⟨vp0, hc, cvp0, hvc, hcv⟩
          exact hstep (hcl0 ci vp0 hSci (Or.inl ⟨0, [vp0], [], hc, by simp⟩)) hc hvc hcv
        | defnInfo v =>
          rcases v with ⟨cv, _, _, _, _⟩
          rcases hci with ⟨vp0, hc, cvp0, _, _, _, hvc, hcv, _, _, _⟩
          exact hstep (hcl0 ci vp0 hSci (Or.inl ⟨1, [vp0], [], hc, by simp⟩)) hc hvc hcv
        | thmInfo v =>
          rcases v with ⟨cv, _, _⟩; rcases hci with ⟨vp0, hc, cvp0, _, _, hvc, hcv, _, _⟩
          exact hstep (hcl0 ci vp0 hSci (Or.inl ⟨2, [vp0], [], hc, by simp⟩)) hc hvc hcv
        | opaqueInfo v =>
          rcases v with ⟨cv, _, _, _⟩; rcases hci with ⟨vp0, hc, cvp0, _, _, hvc, hcv, _, _⟩
          exact hstep (hcl0 ci vp0 hSci (Or.inl ⟨3, [vp0], [], hc, by simp⟩)) hc hvc hcv
        | quotInfo v =>
          rcases v with ⟨cv, _⟩; rcases hci with ⟨vp0, hc, cvp0, hvc, hcv⟩
          exact hstep (hcl0 ci vp0 hSci (Or.inl ⟨4, [vp0], [], hc, by simp⟩)) hc hvc hcv
        | inductInfo v =>
          rcases v with ⟨cv, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
          rcases hci with ⟨vp0, hc, _, cvp0, _, _, _, _, _, hvc, hcv, _, _, _, _, _⟩
          exact hstep (hcl0 ci vp0 hSci (Or.inl ⟨5, [vp0], [], hc, by simp⟩)) hc hvc hcv
        | ctorInfo v =>
          rcases v with ⟨cv, _, _, _, _, _⟩
          rcases hci with ⟨vp0, hc, cvp0, _, _, _, _, hvc, hcv, _, _, _, _⟩
          exact hstep (hcl0 ci vp0 hSci (Or.inl ⟨6, [vp0], [], hc, by simp⟩)) hc hvc hcv
        | recInfo v =>
          rcases v with ⟨cv, _, _, _, _, _, _, _, _⟩
          rcases hci with ⟨vp0, hc, cvp0, _, _, _, _, _, _, hvc, hcv, _, _, _, _, _, _⟩
          exact hstep (hcl0 ci vp0 hSci (Or.inl ⟨7, [vp0], [], hc, by simp⟩)) hc hvc hcv
      obtain ⟨vp0, cvp0, np0, hSnp, hnm, h1, h2, h3⟩ := hCVal
      have he1 : vp = vp0 := upCell64_det hvp h1; subst he1
      have he2 : cvp = cvp0 := upCell64_det hcvp h2; subst he2
      have he3 : np = np0 := upCell64_det hnp h3; subst he3
      exact ⟨hSnp, hnm⟩
    · intro ci ciV hp rh ⟨hSci, hci⟩ hrhVal hsrc
      rcases hsrc with ⟨rfl, rfl⟩ | ⟨⟨dv0, hdvEq⟩, vp, hvp, hhp⟩
      · exact ⟨rfl, fun hns => by simp [isTaggedScalar] at hns⟩
      · subst hdvEq
        rcases dv0 with ⟨_, _, rh0, _, _⟩
        rcases hci with ⟨vp0, hc, _, _, hp0, _, hvc, _, _, hrh0, _⟩
        have hSvp : S vp0 := hcl0 ci vp0 hSci (Or.inl ⟨1, [vp0], [], hc, by simp⟩)
        have hShp : S hp0 := hcl0 vp0 hp0 hSvp (Or.inl ⟨0, _, _, hvc, by simp⟩)
        have h1 := liveCtor_upField hlive
          (lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hSci hc) (i := 0) (by simp)
        have h2 := liveCtor_upField hlive
          (lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hSvp hvc) (i := 2) (by simp)
        have he1 : vp = vp0 := upCell64_det hvp h1; subst he1
        have he2 : hp = hp0 := upCell64_det hhp h2; subst he2
        have hrhAt0 : lkRhValAt hp rh0 m :=
          liveRh_lkRhValAt hlive (rh_realizes_mono_on hle ⟨hrh0, fun _ => hShp⟩)
        have hrhEq : rh = rh0 := by
          cases rh with
          | opaqueHint =>
            cases rh0 with
            | opaqueHint => rfl
            | abbrevHint => rw [hrhVal] at hrhAt0; cases hrhAt0
            | regularHint _ => rw [hrhVal] at hrhAt0; exact absurd hrhAt0.1 (by decide)
          | abbrevHint =>
            cases rh0 with
            | opaqueHint => rw [hrhVal] at hrhAt0; cases hrhAt0
            | abbrevHint => rfl
            | regularHint _ => rw [hrhVal] at hrhAt0; exact absurd hrhAt0.1 (by decide)
          | regularHint ht1 =>
            cases rh0 with
            | opaqueHint => rw [hrhAt0] at hrhVal; exact absurd hrhVal.1 (by decide)
            | abbrevHint => rw [hrhAt0] at hrhVal; exact absurd hrhVal.1 (by decide)
            | regularHint ht0 =>
              rcases hrhVal with ⟨_, hdr1, F1, _, hm1⟩
              rcases hrhAt0 with ⟨_, hdr0, F0, _, hm0⟩
              have hc1 : UpCell32 m (hp + 8#64) ht1 :=
                ⟨LeanObjHdr.bytesRep.atPtr hp hdr1 ⋆ F1, by fperm hm1⟩
              have hc0 : UpCell32 m (hp + 8#64) ht0 :=
                ⟨LeanObjHdr.bytesRep.atPtr hp hdr0 ⋆ F0, by fperm hm0⟩
              rw [upCell32_det hc1 hc0]
        exact hrhEq ▸ ⟨hrh0, fun _ => hShp⟩

/-- **Concrete `LkLiveHeapInv` Discharge of `TcDeltaLowerOps`**:
walks the REAL compiled specs (`lkCtorGetSpec`, `lkNameEqSpec`, `lkNatBeqRoSpec`,
`lkExprGetAppFnSpec`, `lkCinfoCValFieldSpec 0`, `lkCinfoHintsSpec`, `lkRhCompareSpec`,
`lkRhIsTagSpec 2#32`, `lkTcLevelListEquivSpec`, `lkTcIsDeltaSpec`) backed by `LkLiveHeapInv`! -/
theorem tcDeltaLowerOps_of_liveHeap {rt st tc : BitVec 64}
    {inv : VLCtx → List LkName → Nat → Mem 64 → Prop}
    {den : TcDen} {denLevels : BitVec 64 → List LkLevel → Prop}
    {denCInfo : BitVec 64 → LkConstInfo → Prop}
    {denRh : BitVec 64 → LkReducibilityHints → Prop} {SLevEqv SFind} {Γext : Env}
    (hb : TcLiveHeapBacked rt st tc inv den denLevels denCInfo denRh)
    (he : TcLiveDeltaExterns rt st tc inv denCInfo SLevEqv SFind Γext) :
    TcDeltaLowerOps tc inv den denLevels denCInfo denRh Γext where
  denName_func := hb.denName_func
  denCInfo_func := hb.denCInfo_func
  st_det := fun _ _ _ _ _ _ _ _ st1 st2 R1 R2 hm1 hm2 h1 h2 => by
    obtain ⟨_, p1, e1, R1', _, _, hp1, _⟩ := hb.inv_live hm1
    obtain ⟨_, p2, e2, R2', _, _, hp2, _⟩ := hb.inv_live hm2
    have hst1 : st1 = st := upCell64_det ⟨R1, h1⟩
      ⟨cell64 st rt ⋆ cell64 (st + 8#64) p1 ⋆ cell64 (st + 16#64) e1 ⋆ R1',
        by fperm hp1⟩
    have hst2 : st2 = st := upCell64_det ⟨R2, h2⟩
      ⟨cell64 st rt ⋆ cell64 (st + 8#64) p2 ⋆ cell64 (st + 16#64) e2 ⋆ R2',
        by fperm hp2⟩
    exact hst1.trans hst2.symm
  ctorGet_const0 := fun _ _ _ o nm ls m Q hm hd hQ => by
    obtain ⟨H, _, _, _, hlive, _, _, hE, _, _, _, _, _, hC0, _, _, _, _, _⟩ := hb.inv_live hm
    apply he.ctorGet_spec
    have hce : LiveExprIn H o (.const nm ls) := hE o _ hd
    rcases hce with ⟨np, lp, hc, hnm, _, _⟩
    have h0 := liveCtor_upField hlive hc (i := 0) (by simp)
    exact liveCtor_ctorGetSpec hlive hc (i := 0) (by simp) (by decide)
      (hQ np m hm (hC0 o nm ls np hd h0))
  ctorGet_const1 := fun _ _ _ o nm ls m Q hm hd hQ => by
    obtain ⟨H, _, _, _, hlive, _, _, hE, _, _, _, _, _, _, hC1, _, _, _, _⟩ := hb.inv_live hm
    apply he.ctorGet_spec
    have hce : LiveExprIn H o (.const nm ls) := hE o _ hd
    rcases hce with ⟨np, lp, hc, _, hls, _⟩
    have h1 := liveCtor_upField hlive hc (i := 1) (by simp)
    exact liveCtor_ctorGetSpec hlive hc (i := 1) (by simp) (by decide)
      (hQ lp m hm (hC1 o nm ls lp hd h1))
  ctorGet_fvar0 := fun _ _ _ o id m Q hm hd hQ => by
    obtain ⟨H, _, _, _, hlive, _, _, hE, _, _, _, _, _, _, _, hF0, _, _, _⟩ := hb.inv_live hm
    apply he.ctorGet_spec
    have hfe : LiveExprIn H o (.fvar id) := hE o _ hd
    rcases hfe with ⟨np, hc, hnm⟩
    have h0 := liveCtor_upField hlive hc (i := 0) (by simp)
    exact liveCtor_ctorGetSpec hlive hc (i := 0) (by simp) (by decide)
      (hQ np m hm (hF0 o id np hd h0))
  nameEq_ok := fun _ _ _ _ a b n1 n2 m Q hm h1 h2 hQ => by
    obtain ⟨H, _, _, _, hlive, hmpz, _, _, hN, _⟩ := hb.inv_live hm
    apply he.nameEq_spec
    exact liveNameIn_lkNameEqSpec hlive hmpz (hN a n1 h1) (hN b n2 h2)
      (hQ _ m hm fun hr => by
        by_cases heq : n1 = n2
        · exact heq
        · rw [ite_eq_right heq] at hr; exact (hr rfl).elim)
  natBeq_ok := fun _ _ _ _ a b i1 i2 m Q hm h1 h2 hQ => by
    obtain ⟨H, _, _, _, hlive, hmpz, _, _, _, hNat, _⟩ := hb.inv_live hm
    apply he.natBeq_spec
    exact liveNatIn_lkNatBeqRoSpec hlive hmpz (hNat a i1 h1) (hNat b i2 h2)
      (hQ _ m hm fun hr => by
        by_cases heq : i1 = i2
        · exact heq
        · rw [ite_eq_right heq] at hr; exact (hr rfl).elim)
  levelListEquiv_ok := fun Δ lps k tl sl l1 l2 m Q hm h1 h2 hQ => by
    obtain ⟨H, pool, envP, R, hlive, _, hptrs, _, _, _, hL, _⟩ := hb.inv_live hm
    apply he.levelListEquiv_spec
    exact liveLevelsIn_lkTcLevelListEquivSpec (st := st) (R := cell64 (st + 16#64) envP ⋆ R)
      (invM := inv Δ lps k) (lps := lps)
      hm hlive (by fperm hptrs) (hL tl l1 h1) (hL sl l2 h2)
      (fun q1 q2 u1 u2 H0 m0 Q' hm0 hl0 hq1 hq2 hQ' =>
        he.levEqv_ok Δ lps k pool q1 q2 u1 u2 H0 m0 Q' hm0 hl0 hq1 hq2 hQ')
      (fun m0 Q' hm0 hQ' => he.setErr_spec Δ lps k m0 Q' hm0 hQ') hQ
  getAppFn_const_ok := fun _ _ _ e nm ls args m Q hm hd hQ => by
    obtain ⟨H, _, _, _, hlive, _, _, hE, _, _, _, _, _, _, _, _, hApp, _, _⟩ := hb.inv_live hm
    apply he.getAppFn_spec
    obtain ⟨hdP, hsp, _⟩ := liveExprIn_appSpine hlive (hE e _ hd)
    rw [lkExprAppDecomp_foldl_const] at hsp
    exact ⟨hdP, args.length, hsp, hQ hdP m hm (hApp e nm ls args hdP hd hsp)⟩
  isDelta_ok := fun Δ lps k e eE m Q hm hd hQ => by
    obtain ⟨H, pool, envP, R, hlive, _, hptrs, hE, _⟩ := hb.inv_live hm
    apply he.isDelta_spec
    -- Directly walk `lkTcIsDeltaSpec` keeping `denCInfo` from `he.envFind_ok`!
    dsimp only [lkTcIsDeltaSpec]
    refine liveExprIn_lkExprGetAppFnSpec hlive (hE e eE hd) fun hdP hhd => ?_
    refine liveExprIn_lkObjTagSpec hlive hhd ?_
    dsimp only
    cases hdec : (lkExprAppDecomp eE).1 with
    | const nm ls =>
      rw [hdec] at hhd
      have h4 : BitVec.ofNat 32 (lkExprTag (.const nm ls)) = 4#32 := rfl
      rw [h4, ite_eq_right (by decide : ¬ (4#32 : BitVec 32) ≠ 4#32)]
      refine ⟨st, envP, cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ R,
        by fperm hptrs, ?_⟩
      by_cases henv : envP = 0#64
      · rw [ite_eq_left henv]; exact hQ 0#64 m hm fun h0 => (h0 rfl).elim
      · rw [ite_eq_right henv]
        refine ⟨rt, pool, R, hptrs, ?_⟩
        refine liveExprIn_const_ctorGet0 hlive hhd fun nmP hnm => ?_
        refine he.envFind_ok Δ lps k pool envP nmP nm H m _ hm hlive hnm
          fun ci m4 hm4 ⟨H4, hlive4, hle4, hci⟩ => ?_
        dsimp only
        by_cases hci0 : ci = 0#64
        · rw [ite_eq_left hci0]; exact hQ 0#64 m4 hm4 fun h0 => (h0 rfl).elim
        · rw [ite_eq_right hci0]
          obtain ⟨ciV, hciLive, hciDen, hciNm⟩ := hci hci0
          refine liveCInfoIn_lkCinfoHasValueSpec hlive4 hciLive fun hv => ?_
          dsimp only
          by_cases hhv0 : hv = 0#32
          · rw [ite_eq_left hhv0]; exact hQ 0#64 m4 hm4 fun h0 => (h0 rfl).elim
          · rw [ite_eq_right hhv0]
            have hhd4 : LiveExprIn H4 hdP (.const nm ls) := liveExprIn_mono hle4 hhd
            refine liveExprIn_const_ctorGet1 hlive4 hhd4 fun usP hus => ?_
            refine ⟨ls.length, liveList_lkListChainAt hlive4 hus, ?_⟩
            refine liveCInfoIn_lkCinfoNumLParamsSpec hlive4 hciLive ?_
            by_cases hlen : BitVec.ofNat 64 ls.length ≠
                BitVec.ofNat 64 ciV.toConstantVal.levelParams.length
            · rw [ite_eq_left hlen]; exact hQ 0#64 m4 hm4 fun h0 => (h0 rfl).elim
            · rw [ite_eq_right hlen]
              have heEq : eE = (lkExprAppDecomp eE).2.foldl .app (.const nm ls) := by
                rw [← hdec, lkExprAppDecomp_eq]
              exact hQ ci m4 hm4 fun _ =>
                ⟨ciV, nm, ls, (lkExprAppDecomp eE).2, hciDen, heEq, hciNm⟩
    | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      split
      · exact hQ 0#64 m hm fun h0 => (h0 rfl).elim
      · next hc => exact (hc (by dsimp only [lkExprTag]; decide)).elim
  cinfoName_ok := fun _ _ _ ci ciV m Q hm hci hQ => by
    obtain ⟨H, _, _, _, hlive, _, _, _, _, _, _, hCi, _, _, _, _, _, hCiNm, _⟩ := hb.inv_live hm
    apply he.cinfoName_spec
    have hspec := liveCInfoIn_lkCinfoNameSpec hlive (hCi ci ciV hci)
      (Q := fun (np, ()) m' => m' = m ∧ LiveNameIn H np ciV.name) (X := fun _ _ _ _ => False)
      fun np hnm => ⟨rfl, hnm⟩
    rcases hspec with ⟨vp, cvp, np, R1, R2, R3, h1, h2, h3, _, hnm⟩
    exact ⟨vp, cvp, np, R1, R2, R3, h1, h2, h3,
      hQ np m hm (hCiNm ci ciV np hci hnm ⟨vp, cvp, ⟨R1, h1⟩, ⟨R2, h2⟩, ⟨R3, h3⟩⟩)⟩
  cinfoHints_ok := fun _ _ _ ci ciV m Q hm hci hQ => by
    obtain ⟨H, _, _, _, hlive, _, _, _, _, _, _, hCi, _, _, _, _, _, _, hCiRh⟩ := hb.inv_live hm
    apply he.cinfoHints_spec
    have hciH := hCi ci ciV hci
    obtain ⟨hns, hdr, R, hR, hbr⟩ := liveCInfoIn_lkCinfoHintsSpec hlive hciH
      (Q := fun (hp, ()) m' => m' = m ∧ ∃ rh, lkRhValAt hp rh m) (X := fun _ _ _ _ => False)
      fun hp rh hrh => ⟨rfl, rh, hrh⟩
    refine ⟨hns, hdr, R, hR, ?_⟩
    by_cases h1 : hdr.tag = 1#8
    · rw [ite_eq_left h1] at hbr ⊢
      rcases hbr with ⟨vp, hp, R1, R2, h1c, h2c, _, rh, hrh⟩
      have hdefn : ∃ dv, ciV = .defnInfo dv := by
        have hbadTag : ∀ {vp0 : BitVec 64} {tag : Nat}, tag ≠ 1 →
            LkTwoZoneCtor H LkPersistMap.empty ci tag [vp0] [] → False := by
          intro vp0 tag hne1 hc
          obtain ⟨_, _, hdr0, htag0, hhdr0⟩ := liveCtor_upHdrAt hlive hc
          have hhdrEq : hdr = hdr0 := upHdrAt_det ⟨R, hR⟩ hhdr0
          rw [hhdrEq] at h1
          exact hne1 (by rw [← htag0, h1]; rfl)
        cases ciV with
        | defnInfo dv => exact ⟨dv, rfl⟩
        | axInfo _ => rcases hciH with ⟨_, hc, _⟩; exact (hbadTag (by decide) hc).elim
        | thmInfo _ => rcases hciH with ⟨_, hc, _⟩; exact (hbadTag (by decide) hc).elim
        | opaqueInfo _ => rcases hciH with ⟨_, hc, _⟩; exact (hbadTag (by decide) hc).elim
        | quotInfo _ => rcases hciH with ⟨_, hc, _⟩; exact (hbadTag (by decide) hc).elim
        | inductInfo _ => rcases hciH with ⟨_, hc, _⟩; exact (hbadTag (by decide) hc).elim
        | ctorInfo _ => rcases hciH with ⟨_, hc, _⟩; exact (hbadTag (by decide) hc).elim
        | recInfo _ => rcases hciH with ⟨_, hc, _⟩; exact (hbadTag (by decide) hc).elim
      exact ⟨vp, hp, R1, R2, h1c, h2c,
        hQ hp m hm ⟨rh, hCiRh ci ciV hp rh hci hrh (Or.inr ⟨hdefn, vp, ⟨R1, h1c⟩, ⟨R2, h2c⟩⟩)⟩⟩
    · rw [ite_eq_right h1] at hbr ⊢
      exact hQ 1#64 m hm ⟨.opaqueHint, hCiRh ci ciV 1#64 .opaqueHint hci rfl (Or.inl ⟨rfl, rfl⟩)⟩
  rhCompare_ok := fun _ _ _ h1 h2 rh1 rh2 m Q hm hr1 hr2 hQ => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hRh, _⟩ := hb.inv_live hm
    apply he.rhCompare_spec
    exact lkRhValAt_lkRhCompareSpec (hRh h1 rh1 hr1) (hRh h2 rh2 hr2) (hQ _ m hm)
  rhIsRegular_ok := fun _ _ _ h rh m Q hm hr hQ => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hRh, _⟩ := hb.inv_live hm
    apply he.rhIsRegular_spec
    exact lkRhValAt_lkRhIsRegularSpec (hRh h rh hr) fun r => hQ r m hm
  psetContains_fail_ok := fun Δ lps k rt' pool st' a b m Q hm ⟨Rs, hRs⟩ hQ => by
    obtain ⟨_, p0, e0, R, _, _, hptrs, _⟩ := hb.inv_live hm
    have hsteq : st' = st := upCell64_det ⟨Rs, hRs⟩
      ⟨cell64 st rt ⋆ cell64 (st + 8#64) p0 ⋆ cell64 (st + 16#64) e0 ⋆ R,
        by fperm hptrs⟩
    subst hsteq
    exact he.psetContains_fail_ok Δ lps k rt' pool a b m Q hm hQ

/-- **Concrete `LkLiveHeapInv`-Backed `TcLowerDefEqDeltaPart` Construction**:
constructs the entire second half of `TcLowerDefEqInv` from `(TcEnvMeta, TcDeltaCicMeta,
TcLowerCicInv, TcLiveHeapBacked, TcLiveDeltaExterns)`! -/
theorem tcLowerDefEqDeltaPart_of_liveHeap
    {env lkenv rt st tc inv den M denLevels denCInfo denRh SLevEqv SFind Γext}
    (hmE : TcEnvMeta env lkenv den.expr) (hdm : TcDeltaCicMeta env lkenv)
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hb : TcLiveHeapBacked rt st tc inv den denLevels denCInfo denRh)
    (he : TcLiveDeltaExterns rt st tc inv denCInfo SLevEqv SFind Γext) :
    TcLowerDefEqDeltaPart env lkenv tc inv den Γext :=
  tcLowerDefEqDeltaPart_of_lower hmE hdm hs (tcDeltaLowerOps_of_liveHeap hb he)

/-- **Direct `LkHeapLeOn S`-Backed `TcLowerDefEqDeltaPart` Construction**:
specializes `tcLowerDefEqDeltaPart_of_liveHeap` directly to `SingleFile/UnivHeapDen.lean`'s
footprint-scoped `LkHeapLeOn S H0 H` + `HeapClosed H0 S`! -/
theorem tcLowerDefEqDeltaPart_of_heapLeOn {env lkenv rt st tc H0 S inv M SLevEqv SFind Γext}
    (hwf0 : LkHeapWf H0) (hcl0 : HeapClosed H0 S)
    (hinv : ∀ {Δ lps k m}, inv Δ lps k m →
      ∃ (H : LkHeapMap) (pool envP : BitVec 64) (R : Mem 64 → Prop),
        LkLiveHeapInv rt H m ∧ LkHeapMpzWf H ∧ LkHeapLeOn S H0 H ∧
        (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
          cell64 (st + 16#64) envP ⋆ R) m)
    (hmE : TcEnvMeta env lkenv (toTcDenOn H0 S).expr) (hdm : TcDeltaCicMeta env lkenv)
    (hs : TcLowerCicInv env lkenv tc inv (toTcDenOn H0 S) M Γext)
    (he : TcLiveDeltaExterns rt st tc inv (toDenCInfoOn H0 S) SLevEqv SFind Γext) :
    TcLowerDefEqDeltaPart env lkenv tc inv (toTcDenOn H0 S) Γext :=
  tcLowerDefEqDeltaPart_of_liveHeap hmE hdm hs (tcLiveHeapBacked_of_heapLeOn hwf0 hcl0 hinv) he

/-- Direct `TcLowerDefEqInv.denE_func` witness on `toTcDenOn H0 S`. -/
theorem toTcDenOn_expr_func {H0 : LkHeapMap} {S : BitVec 64 → Prop} (hwf0 : LkHeapWf H0)
    (p : BitVec 64) (e1 e2 : LkExpr)
    (h1 : (toTcDenOn H0 S).expr p e1) (h2 : (toTcDenOn H0 S).expr p e2) : e1 = e2 :=
  liveExprIn_func hwf0 h1.2 h2.2

/-- **Direct `LkConcreteHeapDen` / `LkLiveHeapInvCore` Specialization**:
discharges `TcLowerDefEqDeltaPart` directly from `SingleFile/UnivHeapDen.lean`'s
`LkLiveHeapInvCore rt H ⋆ ...` + `(lkConcreteHeapDen rt).heapLeOn S H0 H` +
`(lkConcreteHeapDen rt).closedOn H0 S`! -/
theorem tcLowerDefEqDeltaPart_of_concreteHeapCore
    {env lkenv rt st tc H0 S inv M SLevEqv SFind Γext}
    (hwf0 : LkHeapWf H0) (hcl0 : (lkConcreteHeapDen rt).closedOn H0 S)
    (hinv : ∀ {Δ lps k m}, inv Δ lps k m →
      ∃ (H : LkHeapMap) (pool envP : BitVec 64) (R : Mem 64 → Prop),
        LkHeapMpzWf H ∧ (lkConcreteHeapDen rt).heapLeOn S H0 H ∧
        ((lkConcreteHeapDen rt).heapCore H ⋆ cell64 tc st ⋆ cell64 st rt ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆ R) m)
    (hmE : TcEnvMeta env lkenv (toTcDenOn H0 S).expr) (hdm : TcDeltaCicMeta env lkenv)
    (hs : TcLowerCicInv env lkenv tc inv (toTcDenOn H0 S) M Γext)
    (he : TcLiveDeltaExterns rt st tc inv (toDenCInfoOn H0 S) SLevEqv SFind Γext) :
    TcLowerDefEqDeltaPart env lkenv tc inv (toTcDenOn H0 S) Γext :=
  tcLowerDefEqDeltaPart_of_heapLeOn hwf0 hcl0 (fun hm => by
    obtain ⟨H, pool, envP, R, hmpz, hle, hsep⟩ := hinv hm
    have hlive : LkLiveHeapInv rt H _ :=
      (lkConcreteHeapDen rt).heapInv_of_core
        (F := cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
          cell64 (st + 16#64) envP ⋆ R)
        (by fperm hsep)
    exact ⟨H, pool, envP, (lkConcreteHeapDen rt).heapCore H ⋆ R, hlive, hmpz, hle,
      by fperm hsep⟩) hmE hdm hs he

/-! ## 5. Closed `lkTcFullRecEnv` Rank-4/Rank-5 Proofs, Assembly, & `st = 3#32` Obstruction -/

/-- Direct Rank-4 `lkTcFullRecEnv` proof for `lean__tc_lazy_delta_reduction_step` with strengthened
postcondition (preserving `(a1, b1)` reduction invariants on `st = 3#32` as well!). -/
theorem rank4_lazyDeltaStep_strong {env lkenv tc inv den M Γext fl}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext)
    (hDelta : TcLowerDefEqDeltaPart env lkenv tc inv den Γext)
    (hfull : TcFullCicAt env lkenv tc inv den M Γext fl)
    {k Δ lps rt a b a' b' A Ts m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hda : denVOf env lkenv lps den.expr Δ a a')
    (hdb : denVOf env lkenv lps den.expr Δ b b')
    (haT : env.HasType lps.length Δ.toVCtx a' A)
    (hbT : env.HasType lps.length Δ.toVCtx b' Ts)
    (hQ : ∀ a1 b1 st err m', inv Δ lps k m' →
      (err = 0#32 →
        (st = 2#32 → env.IsDefEq lps.length Δ.toVCtx a' b' A) ∧
        (∃ a1' b1', denVOf env lkenv lps den.expr Δ a1 a1' ∧
          denVOf env lkenv lps den.expr Δ b1 b1' ∧
          env.IsDefEq lps.length Δ.toVCtx a' a1' A ∧
          env.IsDefEq lps.length Δ.toVCtx b' b1' Ts)) →
      Q (a1, b1, st, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes
      (rt, tc, a, b, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_lazy_delta_reduction_step ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mlistD
  have hmemQ : lean__tc_quick_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistD)
  have hmemW : lk_tc_whnf_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistD)
  have hmemA : lean__tc_is_def_eq_args ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistD)
  have hmemU : lean__tc_try_unfold_proj_app ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistD)
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_lazy_delta_reduction_step) hmem ?_
  dsimp only [lkTcDefEqExtStepEnv, lean__tc_lazy_delta_reduction_step]
  exact hDelta.lazy_delta_step_realizes_strong (extSub_stepPrev Γext _) hm hda hdb haT hbT
    (fun hm' hx hy hxT hyT hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemQ
        (rank3_quickIsDefEq hmE hs hdE hfull hk hm' hx hy hxT hyT hQ'))
    (fun hm' hx hxT hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemW
        (hfull.lkWhnfCore_ok hk hm' hx hxT hQ'))
    (fun hm' hsame hx hy hxT hyT hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemA
        (rank2_isDefEqArgs hdE hfull hk hm' hsame hx hy hxT hyT hQ'))
    (fun hm' hx hxT hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemU
        (hfull.tryUnfoldProjApp_ok hk hm' hx hxT hQ')) hQ

/-- Direct Rank-5 `lkTcFullRecEnv` proof for `lean__tc_lazy_delta_proj_reduction` wiring
`rank4_lazyDeltaStep_strong` directly into `hDelta.lazy_delta_proj_realizes_strong`! -/
theorem rank5_lazyDeltaProj_strong {env lkenv tc inv den M Γext fl}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hdI : TcLowerDeepInv env lkenv tc inv den Γext)
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext)
    (hDelta : TcLowerDefEqDeltaPart env lkenv tc inv den Γext)
    (hfull : TcFullCicAt env lkenv tc inv den M Γext fl)
    {k Δ lps rt te se sn idx snN idxN teE seE tN' sN' A Ts m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hdte : den.expr te teE) (hdse : den.expr se seE)
    (hsn : den.name sn snN) (hidx : den.nat idx idxN)
    (htrT : TrExprS env lkenv lps Δ (.proj snN idxN teE) tN')
    (htrS : TrExprS env lkenv lps Δ (.proj snN idxN seE) sN')
    (htT : env.HasType lps.length Δ.toVCtx tN' A)
    (hsT : env.HasType lps.length Δ.toVCtx sN' Ts)
    (hQ : ∀ ok eq err m', inv Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx tN' sN' A) →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_lazy_delta_proj_reduction" t6 tExpB
      (rt, tc, te, se, sn, idx, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_lazy_delta_proj_reduction ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mlistD
  have hmemS : lean__tc_lazy_delta_reduction_step ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlistD)
  have hmemP : lk_tc_reduce_proj_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlistD)
  have hmemD : lean__tc_is_def_eq_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlistD)
  have hpos := kBudget_pos M k 5 0
  rw [show kBudget M k 5 0 = (kBudget M k 5 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_lazy_delta_proj_reduction) hmem ?_
  dsimp only [lkTcDefEqExtStepEnv, lean__tc_lazy_delta_proj_reduction]
  have hltS : ∀ {k'}, k' ≤ k → kBudget M k' 4 0 ≤ kBudget M k 5 0 - 1 := fun {k'} hk' => by
    rcases Nat.eq_or_lt_of_le hk' with rfl | hlt
    · exact kBudget_sub1_rank (by omega) (Nat.zero_le M)
    · exact kBudget_sub1_fuel hlt (by omega) (Nat.zero_le M)
  have hltD : ∀ {k'}, k' ≤ k → kBudget M k' 0 0 ≤ kBudget M k 5 0 - 1 := fun {k'} hk' => by
    rcases Nat.eq_or_lt_of_le hk' with rfl | hlt
    · exact kBudget_sub1_rank (by omega) (Nat.zero_le M)
    · exact kBudget_sub1_fuel hlt (by omega) (Nat.zero_le M)
  exact hDelta.lazy_delta_proj_realizes_strong (extSub_stepPrev Γext _) hm hdte hdse hsn hidx
    htrT htrS htT hsT
    (fun hk' hm' ha hb haT hbT hQ' =>
      lkTcFullStepPrev_fn (hltS hk') hmemS
        (rank4_lazyDeltaStep_strong hmE hs hdE hDelta hfull (Nat.le_trans hk' hk)
          hm' ha hb haT hbT hQ'))
    (fun hk' hm' hc hsn0 hidx0 hdeqC htrP hprojT hQ' =>
      lkTcFullStepPrev_fn (hltS hk') hmemP
        (rank4_lkReduceProjCore hs hdI hfull (Nat.le_trans hk' hk) hm' hc hsn0 hidx0 hdeqC htrP
          hprojT hQ'))
    (fun hk' hm' ha hb haT hbT hQ' =>
      lkTcFullStepPrev_fn (hltD hk') hmemD
        (hfull.cut.isDefEqCore_ok (Nat.le_trans hk' hk) hm' ha hb haT hbT hQ')) hQ

/-- Type-level compatibility witness plugging `TcLowerDefEqDeltaPart`'s 4 exact verbatim fields
(`lazy_delta_step_realizes`, `const_after_delta_ok`, `fvar_after_delta_ok`,
`proj_match_after_delta_ok`) directly into `EngineWpFullCic3.TcLowerDefEqInv`! -/
theorem TcLowerDefEqDeltaPart.patch_tcLowerDefEqInv {env lkenv tc inv den Γext}
    (hdE0 : TcLowerDefEqInv env lkenv tc inv den Γext)
    (hDelta : TcLowerDefEqDeltaPart env lkenv tc inv den Γext) :
    TcLowerDefEqInv env lkenv tc inv den Γext :=
  { hdE0 with
    lazy_delta_step_realizes := hDelta.lazy_delta_step_realizes
    const_after_delta_ok := hDelta.const_after_delta_ok
    fvar_after_delta_ok := hDelta.fvar_after_delta_ok
    proj_match_after_delta_ok := hDelta.proj_match_after_delta_ok }

end

private theorem sep_cell64_write_exists {a v v' : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a v ⋆ R) m) : ∃ m', (cell64 a v' ⋆ R) m' :=
  ⟨storeMem m i64 a v', (store_cell64 v' h).2⟩

private theorem not_extern_deltaStep :
    ∀ ex ∈ lkTcFullRecMod.externs, ex.name ≠ "lean__tc_lazy_delta_reduction_step" := by
  intro ex hex hEq
  have hmem : ex.name ∈ lkTcFullRecFns.map Fn.name := by
    rw [hEq]
    refine List.mem_map.mpr ⟨lean__tc_lazy_delta_reduction_step, ?_, rfl⟩
    exact lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlistD)
  exact lkTcFullRecExterns_no_internal ex hex hmem

private theorem not_extern_reduceProjCore :
    ∀ ex ∈ lkTcFullRecMod.externs, ex.name ≠ "lk_tc_reduce_proj_core" := by
  intro ex hex hEq
  have hmem : ex.name ∈ lkTcFullRecFns.map Fn.name := by
    rw [hEq]
    refine List.mem_map.mpr ⟨lk_tc_reduce_proj_core, ?_, rfl⟩
    exact lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlistD)
  exact lkTcFullRecExterns_no_internal ex hex hmem

private theorem not_extern_isDefEqCore :
    ∀ ex ∈ lkTcFullRecMod.externs, ex.name ≠ "lean__tc_is_def_eq_core" := by
  intro ex hex hEq
  have hmem : ex.name ∈ lkTcFullRecFns.map Fn.name := by
    rw [hEq]
    refine List.mem_map.mpr ⟨lean__tc_is_def_eq_core, ?_, rfl⟩
    exact lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlistD)
  exact lkTcFullRecExterns_no_internal ex hex hmem

public section

/-- **Candid Formal Obstruction (`lazy_delta_proj_realizes_st3_obstruction`, `0` `sorry`):**
Proves mathematically why the legacy `st ≠ 3#32 →` guard inside
`EngineWpFullCic3.TcLowerDefEqInv.lazy_delta_proj_realizes` (`EngineWpFullCic3.lean:347`) is
**uninhabitable** on ANY non-vacuous `TrProj` state with `tc->fuel ≠ 0#64` and an invalid pointer
`bad` (`∀ e', ¬ denVOf Δ bad e'`):
- `leanTcLazyDeltaProjLoop` (`EngineWpDefEq2.lean:1227`) branches on `st = 1#32 ∨ st = 3#32` and
  passes the returned `(a', b')` from `lean__tc_lazy_delta_reduction_step` to
  `lk_tc_reduce_proj_core` and `lean__tc_is_def_eq_core`.
- Because `EngineWpFullCic3.lean:347` guards `(a1, b1)` by `st ≠ 3#32 →`, an adversarial `Γc`
  satisfying `ExtSub Γext Γc` and `hStep` can return `(bad, bad, 3#32, 0#32)`, crashing both
  `lk_tc_reduce_proj_core` and `lean__tc_is_def_eq_core`!
- Dropping the redundant `st ≠ 3#32 →` guard at `EngineWpFullCic3.lean:328,347` (matching our
  proved `lazy_delta_step_realizes_strong` and `lazy_delta_proj_realizes_strong`) resolves the
  obstruction completely! -/
theorem lazy_delta_proj_realizes_st3_obstruction {env lkenv tc inv den Γext}
    {k Δ lps} {rt : BitVec 64} {te se sn idx snN idxN teE seE tN' sN' A Ts fl bad m}
    {Rfl : Mem 64 → Prop}
    (hm : inv Δ lps k m) (hdte : den.expr te teE) (hdse : den.expr se seE)
    (hsn : den.name sn snN) (hidx : den.nat idx idxN)
    (htrT : TrExprS env lkenv lps Δ (.proj snN idxN teE) tN')
    (htrS : TrExprS env lkenv lps Δ (.proj snN idxN seE) sN')
    (htT : env.HasType lps.length Δ.toVCtx tN' A)
    (hsT : env.HasType lps.length Δ.toVCtx sN' Ts)
    (hfl : (cell64 (tc + 64#64) fl ⋆ Rfl) m) (hflNe : fl ≠ 0#64)
    (hbad : ∀ e', ¬ denVOf env lkenv lps den.expr Δ bad e')
    (hIncId : ∀ x m0 Q, Γext "lk_inc" t1 [] (x, ()) m0 Q (fun _ _ _ _ => False) → Q () m0)
    (hDecId : ∀ r x m0 Q, Γext "lk_dec" t2 [i32] (r, x, ()) m0 Q (fun _ _ _ _ => False) →
      ∃ v, Q (v, ()) m0)
    (hIdxId : ∀ x m0 Q, Γext "lk_tc_to_proj_idx" t1 t1 (x, ()) m0 Q (fun _ _ _ _ => False) →
      ∃ v, Q (v, ()) m0)
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext) : False := by
  let Γc : Env := fun f as bs xs m' Q' X' =>
    if h1 : f = "lean__tc_lazy_delta_reduction_step" ∧ as = t4 ∧ bs = tDeltaRes then
      Q' (h1.2.2 ▸ (bad, bad, 3#32, 0#32, ())) m'
    else if h2 : f = "lk_tc_reduce_proj_core" ∧ as = t4 ∧ bs = t1 then
      (∃ c', denVOf env lkenv lps den.expr Δ (h2.2.1 ▸ xs).2.1 c') ∧
      Q' (h2.2.2 ▸ (0#64, ())) m'
    else if h3 : f = "lean__tc_is_def_eq_core" ∧ as = t4 ∧ bs = tExpB then
      (∃ a', denVOf env lkenv lps den.expr Δ (h3.2.1 ▸ xs).2.2.1 a') ∧
      (∃ b', denVOf env lkenv lps den.expr Δ (h3.2.1 ▸ xs).2.2.2.1 b') ∧
      Q' (h3.2.2 ▸ (true, false, 0#32, ())) m'
    else Γext f as bs xs m' Q' X'
  have hext : ExtSub Γext Γc := by
    intro ex hex xs m' Q' X' h
    dsimp only [Γc]
    rw [dite_eq_right (fun hc => not_extern_deltaStep ex hex hc.1),
      dite_eq_right (fun hc => not_extern_reduceProjCore ex hex hc.1),
      dite_eq_right (fun hc => not_extern_isDefEqCore ex hex hc.1)]
    exact h
  have hStep : ∀ {k' a b a' b' T1 T2 m' Q'}, k' ≤ k → inv Δ lps k' m' →
      denVOf env lkenv lps den.expr Δ a a' → denVOf env lkenv lps den.expr Δ b b' →
      env.HasType lps.length Δ.toVCtx a' T1 → env.HasType lps.length Δ.toVCtx b' T2 →
      (∀ a1 b1 st err m'', inv Δ lps k' m'' →
        (err = 0#32 →
          (st = 2#32 → env.IsDefEq lps.length Δ.toVCtx a' b' T1) ∧
          (st ≠ 2#32 → st ≠ 3#32 →
            ∃ a1' b1', denVOf env lkenv lps den.expr Δ a1 a1' ∧
              denVOf env lkenv lps den.expr Δ b1 b1' ∧
              env.IsDefEq lps.length Δ.toVCtx a' a1' T1 ∧
              env.IsDefEq lps.length Δ.toVCtx b' b1' T2)) →
        Q' (a1, b1, st, err, ()) m'') →
      Γc "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes (rt, tc, a, b, ()) m' Q'
        (fun _ _ _ _ => False) := by
    intro k' a b a' b' T1 T2 m' Q' _ hm' _ _ _ _ hQ'
    dsimp only [Γc]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
    exact hQ' bad bad 3#32 0#32 m' hm' fun _ =>
      ⟨fun hc => absurd hc (by decide), fun _ hne => absurd rfl hne⟩
  have hReduceProj : ∀ {k' c sn0 idx0 snN0 idxN0 inner' innerTy c' proj' projTy T m' Q'},
      k' ≤ k → inv Δ lps k' m' →
      denVOf env lkenv lps den.expr Δ c c' → den.name sn0 snN0 → idx0.toNat = idxN0 →
      env.IsDefEq lps.length Δ.toVCtx inner' c' innerTy →
      TrProj env lkenv lps.length Δ.toVCtx snN0 idxN0 inner' innerTy proj' projTy →
      env.HasType lps.length Δ.toVCtx proj' T →
      (∀ r m'', inv Δ lps k' m'' →
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx proj' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_reduce_proj_core" t4 t1 (tc, c, sn0, idx0, ()) m' Q'
        (fun _ _ _ _ => False) := by
    intro k' c sn0 idx0 snN0 idxN0 inner' innerTy c' proj' projTy T m' Q' _ hm' hc _ _ _ _ _ hQ'
    dsimp only [Γc]
    rw [dite_eq_right (by intro h; cases h.1), dite_eq_left ⟨rfl, rfl, rfl⟩]
    exact ⟨⟨c', hc⟩, hQ' 0#64 m' hm' fun h0 => (h0 rfl).elim⟩
  have hDefEqCore : ∀ {k' a b a' b' T m' Q'}, k' ≤ k → inv Δ lps k' m' →
      denVOf env lkenv lps den.expr Δ a a' → denVOf env lkenv lps den.expr Δ b b' →
      env.HasType lps.length Δ.toVCtx a' T → (∃ Ty, env.HasType lps.length Δ.toVCtx b' Ty) →
      (∀ ok eq err m'', inv Δ lps k' m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, a, b, ()) m' Q'
        (fun _ _ _ _ => False) := by
    intro k' a b a' b' T m' Q' _ hm' ha hb _ _ hQ'
    dsimp only [Γc]
    rw [dite_eq_right (by intro h; cases h.1), dite_eq_right (by intro h; cases h.1),
      dite_eq_left ⟨rfl, rfl, rfl⟩]
    exact ⟨⟨a', ha⟩, ⟨b', hb⟩, hQ' true false 0#32 m' hm' fun _ hc => by cases hc⟩
  have hspec := hdE.lazy_delta_proj_realizes (Q := fun _ _ => True) hext hm hdte hdse hsn hidx
    htrT htrS htT hsT hStep hReduceProj hDefEqCore (fun _ _ _ _ _ _ => trivial)
  dsimp only [leanTcLazyDeltaProjReductionSpec, cInc, cCall0, cCall] at hspec
  obtain ⟨Q1, h1, h1m⟩ := hspec
  dsimp only [Γc] at h1
  rw [dite_eq_right (by intro h; cases h.1), dite_eq_right (by intro h; cases h.1),
    dite_eq_right (by intro h; cases h.1)] at h1
  have h2 := h1m () m (hIncId te m Q1 h1)
  obtain ⟨Q2, h2c, h2m⟩ := h2
  dsimp only [Γc] at h2c
  rw [dite_eq_right (by intro h; cases h.1), dite_eq_right (by intro h; cases h.1),
    dite_eq_right (by intro h; cases h.1)] at h2c
  obtain ⟨n, hn⟩ := h2m () m (hIncId se m Q2 h2c)
  cases n with
  | zero => exact hn
  | succ n' =>
    dsimp only [leanTcLazyDeltaProjLoop] at hn
    obtain ⟨fl', Rfl', hfl', hbody⟩ := hn
    have hflEq : fl' = fl := upCell64_det ⟨Rfl', hfl'⟩ ⟨Rfl, hfl⟩
    subst hflEq
    rw [ite_eq_right hflNe] at hbody
    obtain ⟨m1, hm1⟩ := sep_cell64_write_exists (v' := fl' - 1#64) hfl'
    have h3 := hbody m1 hm1
    obtain ⟨Q3, h3c, h3m⟩ := h3
    dsimp only [Γc] at h3c; rw [dite_eq_left ⟨rfl, rfl, rfl⟩] at h3c
    have h4 := h3m (bad, bad, 3#32, 0#32, ()) m1 h3c
    -- Step through `cDec1N Γc rt 4` (4 `lk_dec` calls)
    have hdecStep : ∀ {m0 : Mem 64} {k0 : Mem 64 → Prop},
        cDec Γc rt 1#64 k0 m0 → k0 m0 := fun {m0 _} h => by
      obtain ⟨Qd, hdc, hdm'⟩ := h
      dsimp only [Γc] at hdc
      rw [dite_eq_right (by intro h; cases h.1), dite_eq_right (by intro h; cases h.1),
        dite_eq_right (by intro h; cases h.1)] at hdc
      obtain ⟨v, hv⟩ := hDecId rt 1#64 m0 Qd hdc
      exact hdm' (v, ()) m0 hv
    dsimp only [cDec1N] at h4
    have h5 := hdecStep (hdecStep (hdecStep (hdecStep h4)))
    rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32),
      ite_eq_right (by decide : ¬ (3#32 : BitVec 32) = 2#32),
      ite_eq_left (Or.inr rfl : (3#32 : BitVec 32) = 1#32 ∨ (3#32 : BitVec 32) = 3#32)] at h5
    obtain ⟨Q5, h5c, h5m⟩ := h5
    dsimp only [Γc] at h5c
    rw [dite_eq_right (by intro h; cases h.1), dite_eq_right (by intro h; cases h.1),
      dite_eq_right (by intro h; cases h.1)] at h5c
    obtain ⟨idxV, hidxV⟩ := hIdxId idx m1 Q5 h5c
    have h6 := h5m (idxV, ()) m1 hidxV
    dsimp only at h6
    by_cases hff : idxV = 0xFFFFFFFFFFFFFFFF#64
    · rw [ite_eq_left hff] at h6
      obtain ⟨Q6, h6c, _⟩ := h6
      dsimp only [Γc] at h6c
      rw [dite_eq_right (by intro h; cases h.1), dite_eq_right (by intro h; cases h.1),
        dite_eq_left ⟨rfl, rfl, rfl⟩] at h6c
      obtain ⟨⟨a', ha'⟩, _, _⟩ := h6c
      exact hbad a' ha'
    · rw [ite_eq_right hff] at h6
      obtain ⟨Q6, h6c, _⟩ := h6
      dsimp only [Γc] at h6c
      rw [dite_eq_right (by intro h; cases h.1), dite_eq_left ⟨rfl, rfl, rfl⟩] at h6c
      obtain ⟨⟨c', hc'⟩, _⟩ := h6c
      exact hbad c' hc'

end

/-! ## 6. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 TcLowerDefEqDeltaPart
#assert_std3 TcDeltaLowerOps
#assert_std3 try_unfold_proj_app_realizes_of_lower
#assert_std3 const_after_delta_ok_of_lower
#assert_std3 fvar_after_delta_ok_of_lower
#assert_std3 proj_match_after_delta_ok_of_lower
#assert_std3 lazy_delta_step_realizes_strong_of_lower
#assert_std3 lazy_delta_step_realizes_of_lower
#assert_std3 lazy_delta_proj_realizes_strong_of_lower
#assert_std3 tcLowerDefEqDeltaPart_of_lower
#assert_std3 toTcDenOn
#assert_std3 toDenLevelsOn
#assert_std3 toDenCInfoOn
#assert_std3 toDenRhOn
#assert_std3 TcLiveHeapBacked
#assert_std3 TcLiveDeltaExterns
#assert_std3 tcLiveHeapBacked_of_heapLeOn
#assert_std3 tcDeltaLowerOps_of_liveHeap
#assert_std3 tcLowerDefEqDeltaPart_of_liveHeap
#assert_std3 tcLowerDefEqDeltaPart_of_heapLeOn
#assert_std3 toTcDenOn_expr_func
#assert_std3 tcLowerDefEqDeltaPart_of_concreteHeapCore
#assert_std3 rank4_lazyDeltaStep_strong
#assert_std3 rank5_lazyDeltaProj_strong
#assert_std3 TcLowerDefEqDeltaPart.patch_tcLowerDefEqInv
#assert_std3 lazy_delta_proj_realizes_st3_obstruction

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWp
