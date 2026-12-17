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
`<= std3`, `#assert_std3` on 100% of public declarations) Wave-B `SF-2d` closure proving the
**SECOND HALF** of `EngineWpFullCic3.TcLowerDefEqInv` parametrically over `TcDeltaLowerOps` and
the real compiled specs in `TypeChecker/EngineWpDefEq{,2,3}.lean`, `EngineWpCore2.lean`, and
`EngineWpState2.lean` (with the heap-indexed `SingleFile/UnivHeapDen.lean` concrete discharge in
`SingleFile/UnivTcDefEqDeltaWp2.lean`):

1. **`TcLowerDefEqDeltaPart`**:
   - `lazy_delta_step_realizes` (exact verbatim `TcLowerDefEqInv` field) &
     `lazy_delta_step_realizes_strong` (preserving `(a1, b1)` reduction invariants on ALL `st`,
     including `st = 3#32` / `LK_DELTA_DEF_DIFF`),
   - `lazy_delta_proj_realizes_strong` (matching `EngineWpFullCic3.lean:335-375` with ONLY the
     1-line `st ≠ 3#32 →` guard dropped on `hStep`, preserving `st ≠ 2#32 →` polarity!),
   - `try_unfold_proj_app_realizes` (walking compiled `leanTcTryUnfoldProjAppSpec`),
   - `const_after_delta_ok`, `fvar_after_delta_ok`, `proj_match_after_delta_ok` (exact verbatim
     `TcLowerDefEqInv` fields walking the post-delta continuations of `leanTcDefEqCoreAfterDelta`).
2. **Parametric Lower-Layer Discharge (`TcDeltaLowerOps`)**:
   - Minimal lower-layer extern interface with constrained `psetContains_fail_ok`
     (`den.expr a aE`, `den.expr b bE`, `cell64 tc st`, `cell64 (st + 8#64) pool`),
   - `tcLowerDefEqDeltaPart_of_lower` assembling all fields of `TcLowerDefEqDeltaPart`.
3. **Closed `lkTcFullRecEnv` Rank-4/Rank-5 Composition & Candid Obstruction Theorem**:
   - `rank4_lazyDeltaStep_strong` & `rank5_lazyDeltaProj_strong` directly on `lkTcFullRecEnv Γext`,
   - `TcLowerDefEqDeltaPart.patch_tcLowerDefEqInv` (plugging verbatim fields into
     `TcLowerDefEqInv`),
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
          (st ≠ 2#32 →
            ∃ a1' b1', denVOf env lkenv lps den.expr Δ a1 a1' ∧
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
  psetContains_fail_ok : ∀ Δ lps k rt pool st a b aE bE m (Q : Post [i32]), inv Δ lps k m →
    (∃ R1, (cell64 tc st ⋆ R1) m) → (∃ R3, (cell64 (st + 8#64) pool ⋆ R3) m) →
    den.expr a aE → den.expr b bE →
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
    {k Δ lps rt st a b aE bE m0 m} {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Bool → Mem 64 → Prop}
    (hm0 : inv Δ lps k m0) (hst0 : ∃ R0, (cell64 tc st ⋆ R0) m0) (hm : inv Δ lps k m)
    (hda : den.expr a aE) (hdb : den.expr b bE)
    (hErr : ∀ ec m', inv Δ lps k m' → onErr ec m')
    (hOk : ∀ r m', inv Δ lps k m' → onOk r m') :
    mTcPsetContains Γc rt tc (st + 184#64) a b onErr onOk m := by
  dsimp only [mTcPsetContains, mTcStPool, mRd64]
  obtain ⟨st1, R1, h1, _, _, _, pool, R3, h3, _, _, _, _⟩ := hs.inv_ptrs Δ lps k m hm
  obtain ⟨R0, h0⟩ := hst0
  have hsteq : st1 = st := ho.st_det Δ Δ lps lps k k m m0 st1 st R1 R0 hm hm0 h1 h0
  subst hsteq
  refine ⟨st1, R1, h1, pool, R3, h3, ?_⟩
  ecallD hext ho.psetContains_fail_ok Δ lps k rt pool st1 a b aE bE m _ hm ⟨R1, h1⟩ ⟨R3, h3⟩
    hda hdb fun r m1 hm1 => ?_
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
            refine extPsetContains_fail_inv hs ho hext hm0 hst0 hm5 hdAE hdBE hretErr0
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
          (st ≠ 2#32 →
            ∃ a1' b1', denVOf env lkenv lps den.expr Δ a1 a1' ∧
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
          obtain ⟨a1', b1', hda1, hdb1, hdaEq, hdbEq⟩ := hRed hs2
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
          (st ≠ 2#32 →
            ∃ a1' b1', denVOf env lkenv lps den.expr Δ a1 a1' ∧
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

/-! ## 4. Closed `lkTcFullRecEnv` Rank-4/Rank-5 Proofs, Patch, & `st = 3#32` Obstruction -/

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
          hm' ha hb haT hbT fun a1 b1 st err m'' hm'' h =>
            hQ' a1 b1 st err m'' hm'' fun h0 => let ⟨h2, hred⟩ := h h0; ⟨h2, fun _ => hred⟩))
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

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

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
#assert_std3 rank4_lazyDeltaStep_strong
#assert_std3 rank5_lazyDeltaProj_strong
#assert_std3 TcLowerDefEqDeltaPart.patch_tcLowerDefEqInv
#assert_std3 lazy_delta_proj_realizes_st3_obstruction

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWp
