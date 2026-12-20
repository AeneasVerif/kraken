/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Memory-Safety-Only Inductive TC Callbacks & `sfCanonΓ3aPre` Lifters
(`SingleFile/UnivAddIndTotalSafeCb`)

100% architecture-free (`0` ISA imports, `XPost := False`, `0` `sorry`, `0` `axiom`, `0` `unsafe`,
`0` `maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`) Wave-E5 Track `hSafe-A2` callback
module:

1. **Memory-Safety-Only TC Callback Contract (`SfIndCbMemSafe`) & `SfTcCoreMemSafe`:**
   - Cleanly parameterizes all 6 `LkIndTcOps` callbacks (`whnf`, `infer`, `check`, `ensure_sort`,
     `ensure_type`, `is_def_eq`) purely by no-UB memory-safe termination over `lkDecodeModel.inv` +
     `LkDecodeEnvData` + `LkDecodeTcStateData` + `lkSfCtxMem` (ZERO semantic CIC typing needed!).
2. **Real Compiled 6-Wrapper Discharge (`sfIndCbMemSafe_of_compiled_wrappers`):**
   - Proves all 6 real compiled C0 wrappers in `SingleFile/Kernel.lean` (`lk_sf_ind_{whnf,infer,
     check,ensure_sort,ensure_type,is_def_eq}`, backed by `lk_sf_alloc_tc`, `lk_sf_free_tc`,
     `lk_sf_sync_ctx_env`, and `lk_sf_tc_err_to_ad_err`) satisfy `SfIndCbMemSafe` directly from
     `SfTcCoreMemSafe`, covering EVERY OOM, cache-clear, `lctx->head` inc, error-mapping, and
     teardown branch!
3. **Real Compiled `sfCanonΓ3aPre` Lifters:**
   - Lifts `lk_sf_tc_err_to_ad_err`, `lk_sf_ind_err_to_ad_err`, `lk_sf_resolve_ind_err`, and all 6
     `lk_sf_ind_*` callbacks directly into `sfCanonΓ3aPre` (and therefore into `sfIndCodeSpec`). -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeCb

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec
open Env.Spec Env.ProofsEnv
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.State TypeChecker.Spec
open TypeChecker.EngineProofs TypeChecker.EngineWpState
open Kernel Wp Wp2 FullWpBadHdr FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL3Plain
open UnivHeapDen (LiveExprIn LiveLpsIn)
open UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivAddIndTotalSafeBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndTotalSafeCb leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain

public section

/-! ## 3. Memory-Safety-Only TC Callback Contract (`SfIndCbMemSafe`) & Compiled 6-Wrapper Bridge -/

/-- Optional `LkLocalCtx` descriptor at `lctxPtr` over `lkDecodeModel`:
either `lctxPtr = 0#64` (`emp`), or a live 24-byte `LkLocalCtx` struct whose `head` is rooted via
`bagOfOpt head`! -/
structure LkDecodeLctxData where
  head  : BitVec 64
  numId : BitVec 64
  pool  : BitVec 64

/-- Root bag of `LkDecodeLctxData` at `lctxPtr`. -/
@[expose] def LkDecodeLctxData.bag (lctxPtr : BitVec 64) (d : LkDecodeLctxData) : Bag :=
  if lctxPtr = 0#64 then bagEmpty else bagOfOpt d.head

/-- Spatial footprint of `LkDecodeLctxData` at `lctxPtr`. -/
@[expose] def LkDecodeLctxData.mem (lctxPtr : BitVec 64) (d : LkDecodeLctxData) : Mem 64 → Prop :=
  if lctxPtr = 0#64 then emp else lkLocalCtxMem lctxPtr d.head d.numId d.pool

/-- **Memory-Safety-Only TC Callback Contract (`SfIndCbMemSafe`)**:
cleanly parameterizes ALL 6 `LkIndTcOps` callbacks (`whnf`, `infer`, `check`, `ensure_sort`,
`ensure_type`, `is_def_eq`) purely by no-UB memory-safe termination over `lkDecodeModel.inv` +
`LkDecodeEnvData` + `LkDecodeTcStateData` + `lkSfCtxMem` (ZERO semantic CIC typing needed!). -/
structure SfIndCbMemSafe
    (EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop)
    (TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop)
    (rt pool envRaw indSt indCtx pH pM pF : BitVec 64)
    (KeepRawOuter : BitVec 64 → Prop)
    (S_whnf S_infer S_ensureSort S_ensureType : Spec [i64, i64, i64, i32, i64] [i64])
    (S_check : Spec [i64, i64, i64, i32, i64, i64] [i64])
    (S_isDefEq : Spec [i64, i64, i64, i32, i64, i64] [i32]) : Prop where
  whnf_mono : SpecMono S_whnf
  infer_mono : SpecMono S_infer
  check_mono : SpecMono S_check
  ensureSort_mono : SpecMono S_ensureSort
  ensureType_mono : SpecMono S_ensureType
  isDefEq_mono : SpecMono S_isDefEq
  whnf_safe :
    ∀ {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
      {lctxPtr e : BitVec 64} {expr : LkExpr} {lctxData : LkDecodeLctxData}
      {safety lastErr pad : BitVec 32} {restRoots : Bag}
      {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]},
      EnvInv st envRaw envData → TcInv st indSt envRaw indTc →
      LiveExprIn st.1 e expr → 0 < restRoots e →
      (lkDecodeModel.inv rt st
          (bagAdd envData.bag (bagAdd indTc.bag (bagAdd (lctxData.bag lctxPtr) restRoots))) ⋆
        envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ lctxData.mem lctxPtr ⋆ F) m →
      (∀ (r : BitVec 64) (st' : DecodeSt) (ex' : Bag) (indTc' : LkDecodeTcStateData)
          (lastErr' : BitVec 32) (m' : Mem 64),
        LkDecodePreservesOn st st' (bagAdd envData.bag (bagAdd (lctxData.bag lctxPtr) restRoots))
          (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
            ∀ mF, F mF → q ∈ mF) →
        EnvInv st' envRaw envData → TcInv st' indSt envRaw indTc' →
        (lkDecodeModel.inv rt st'
            (bagAdd (bagOfOpt r) (bagAdd ex' (bagAdd envData.bag
              (bagAdd indTc'.bag (bagAdd (lctxData.bag lctxPtr) restRoots))))) ⋆
          envData.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
          lkSfCtxMem indCtx indSt pH pM pF lastErr' pad ⋆ lctxData.mem lctxPtr ⋆ F) m' →
        Q (r, ()) m') →
      S_whnf (indCtx, envRaw, lctxPtr, safety, e, ()) m Q (fun _ _ _ _ => False)
  infer_safe :
    ∀ {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
      {lctxPtr e : BitVec 64} {expr : LkExpr} {lctxData : LkDecodeLctxData}
      {safety lastErr pad : BitVec 32} {restRoots : Bag}
      {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]},
      EnvInv st envRaw envData → TcInv st indSt envRaw indTc →
      LiveExprIn st.1 e expr → 0 < restRoots e →
      (lkDecodeModel.inv rt st
          (bagAdd envData.bag (bagAdd indTc.bag (bagAdd (lctxData.bag lctxPtr) restRoots))) ⋆
        envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ lctxData.mem lctxPtr ⋆ F) m →
      (∀ (r : BitVec 64) (st' : DecodeSt) (ex' : Bag) (indTc' : LkDecodeTcStateData)
          (lastErr' : BitVec 32) (m' : Mem 64),
        LkDecodePreservesOn st st' (bagAdd envData.bag (bagAdd (lctxData.bag lctxPtr) restRoots))
          (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
            ∀ mF, F mF → q ∈ mF) →
        EnvInv st' envRaw envData → TcInv st' indSt envRaw indTc' →
        (lkDecodeModel.inv rt st'
            (bagAdd (bagOfOpt r) (bagAdd ex' (bagAdd envData.bag
              (bagAdd indTc'.bag (bagAdd (lctxData.bag lctxPtr) restRoots))))) ⋆
          envData.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
          lkSfCtxMem indCtx indSt pH pM pF lastErr' pad ⋆ lctxData.mem lctxPtr ⋆ F) m' →
        Q (r, ()) m') →
      S_infer (indCtx, envRaw, lctxPtr, safety, e, ()) m Q (fun _ _ _ _ => False)
  check_safe :
    ∀ {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
      {lctxPtr e lps : BitVec 64} {expr : LkExpr} {lpsVal : List LkName}
      {lctxData : LkDecodeLctxData} {safety lastErr pad : BitVec 32}
      {restRoots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]},
      EnvInv st envRaw envData → TcInv st indSt envRaw indTc →
      LiveExprIn st.1 e expr → 0 < restRoots e →
      LiveLpsIn st.1 lps lpsVal → 0 < restRoots lps →
      (lkDecodeModel.inv rt st
          (bagAdd envData.bag (bagAdd indTc.bag (bagAdd (lctxData.bag lctxPtr) restRoots))) ⋆
        envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ lctxData.mem lctxPtr ⋆ F) m →
      (∀ (r : BitVec 64) (st' : DecodeSt) (ex' : Bag) (indTc' : LkDecodeTcStateData)
          (lastErr' : BitVec 32) (m' : Mem 64),
        LkDecodePreservesOn st st' (bagAdd envData.bag (bagAdd (lctxData.bag lctxPtr) restRoots))
          (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
            ∀ mF, F mF → q ∈ mF) →
        EnvInv st' envRaw envData → TcInv st' indSt envRaw indTc' →
        (lkDecodeModel.inv rt st'
            (bagAdd (bagOfOpt r) (bagAdd ex' (bagAdd envData.bag
              (bagAdd indTc'.bag (bagAdd (lctxData.bag lctxPtr) restRoots))))) ⋆
          envData.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
          lkSfCtxMem indCtx indSt pH pM pF lastErr' pad ⋆ lctxData.mem lctxPtr ⋆ F) m' →
        Q (r, ()) m') →
      S_check (indCtx, envRaw, lctxPtr, safety, e, lps, ()) m Q (fun _ _ _ _ => False)
  ensureSort_safe :
    ∀ {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
      {lctxPtr e : BitVec 64} {expr : LkExpr} {lctxData : LkDecodeLctxData}
      {safety lastErr pad : BitVec 32} {restRoots : Bag}
      {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]},
      EnvInv st envRaw envData → TcInv st indSt envRaw indTc →
      LiveExprIn st.1 e expr → 0 < restRoots e →
      (lkDecodeModel.inv rt st
          (bagAdd envData.bag (bagAdd indTc.bag (bagAdd (lctxData.bag lctxPtr) restRoots))) ⋆
        envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ lctxData.mem lctxPtr ⋆ F) m →
      (∀ (r : BitVec 64) (st' : DecodeSt) (ex' : Bag) (indTc' : LkDecodeTcStateData)
          (lastErr' : BitVec 32) (m' : Mem 64),
        LkDecodePreservesOn st st' (bagAdd envData.bag (bagAdd (lctxData.bag lctxPtr) restRoots))
          (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
            ∀ mF, F mF → q ∈ mF) →
        EnvInv st' envRaw envData → TcInv st' indSt envRaw indTc' →
        (lkDecodeModel.inv rt st'
            (bagAdd (bagOfOpt r) (bagAdd ex' (bagAdd envData.bag
              (bagAdd indTc'.bag (bagAdd (lctxData.bag lctxPtr) restRoots))))) ⋆
          envData.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
          lkSfCtxMem indCtx indSt pH pM pF lastErr' pad ⋆ lctxData.mem lctxPtr ⋆ F) m' →
        Q (r, ()) m') →
      S_ensureSort (indCtx, envRaw, lctxPtr, safety, e, ()) m Q (fun _ _ _ _ => False)
  ensureType_safe :
    ∀ {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
      {lctxPtr e : BitVec 64} {expr : LkExpr} {lctxData : LkDecodeLctxData}
      {safety lastErr pad : BitVec 32} {restRoots : Bag}
      {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]},
      EnvInv st envRaw envData → TcInv st indSt envRaw indTc →
      LiveExprIn st.1 e expr → 0 < restRoots e →
      (lkDecodeModel.inv rt st
          (bagAdd envData.bag (bagAdd indTc.bag (bagAdd (lctxData.bag lctxPtr) restRoots))) ⋆
        envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ lctxData.mem lctxPtr ⋆ F) m →
      (∀ (r : BitVec 64) (st' : DecodeSt) (ex' : Bag) (indTc' : LkDecodeTcStateData)
          (lastErr' : BitVec 32) (m' : Mem 64),
        LkDecodePreservesOn st st' (bagAdd envData.bag (bagAdd (lctxData.bag lctxPtr) restRoots))
          (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
            ∀ mF, F mF → q ∈ mF) →
        EnvInv st' envRaw envData → TcInv st' indSt envRaw indTc' →
        (lkDecodeModel.inv rt st'
            (bagAdd (bagOfOpt r) (bagAdd ex' (bagAdd envData.bag
              (bagAdd indTc'.bag (bagAdd (lctxData.bag lctxPtr) restRoots))))) ⋆
          envData.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
          lkSfCtxMem indCtx indSt pH pM pF lastErr' pad ⋆ lctxData.mem lctxPtr ⋆ F) m' →
        Q (r, ()) m') →
      S_ensureType (indCtx, envRaw, lctxPtr, safety, e, ()) m Q (fun _ _ _ _ => False)
  isDefEq_safe :
    ∀ {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
      {lctxPtr a b : BitVec 64} {ea eb : LkExpr} {lctxData : LkDecodeLctxData}
      {safety lastErr pad : BitVec 32} {restRoots : Bag}
      {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]},
      EnvInv st envRaw envData → TcInv st indSt envRaw indTc →
      LiveExprIn st.1 a ea → 0 < restRoots a →
      LiveExprIn st.1 b eb → 0 < restRoots b →
      (lkDecodeModel.inv rt st
          (bagAdd envData.bag (bagAdd indTc.bag (bagAdd (lctxData.bag lctxPtr) restRoots))) ⋆
        envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ lctxData.mem lctxPtr ⋆ F) m →
      (∀ (r : BitVec 32) (st' : DecodeSt) (ex' : Bag) (indTc' : LkDecodeTcStateData)
          (lastErr' : BitVec 32) (m' : Mem 64),
        LkDecodePreservesOn st st' (bagAdd envData.bag (bagAdd (lctxData.bag lctxPtr) restRoots))
          (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
            ∀ mF, F mF → q ∈ mF) →
        EnvInv st' envRaw envData → TcInv st' indSt envRaw indTc' →
        (lkDecodeModel.inv rt st'
            (bagAdd ex' (bagAdd envData.bag
              (bagAdd indTc'.bag (bagAdd (lctxData.bag lctxPtr) restRoots)))) ⋆
          envData.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
          lkSfCtxMem indCtx indSt pH pM pF lastErr' pad ⋆ lctxData.mem lctxPtr ⋆ F) m' →
        Q (r, ()) m') →
      S_isDefEq (indCtx, envRaw, lctxPtr, safety, a, b, ()) m Q (fun _ _ _ _ => False)

/-- Memory-safety-only contract on the underlying TypeChecker engine operations (`lk_tc_state_clear`
`lk_tc_init`, `lk_tc_destroy`, and the 6 core TC operations) over `lkDecodeModel.inv`, used to
discharge all 6 real compiled C0 `lk_sf_ind_*` wrappers into `SfIndCbMemSafe`! -/
structure SfTcCoreMemSafe
    (EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop)
    (TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop)
    (tcObjMem : DecodeSt → BitVec 64 → Bag → Mem 64 → Prop)
    (rt pool envRaw indSt indCtx pH pM pF : BitVec 64)
    (KeepRawOuter : BitVec 64 → Prop)
    (S_clr : Spec [i64] [])
    (S_tcInit : Spec [i64, i64, i32, i64, i64, i64] [])
    (S_tcDest : Spec [i64] [])
    (S_whnfCore S_inferCore S_ensureTypeCore : Spec [i64, i64] [i64])
    (S_ensureSortCore S_checkCore : Spec [i64, i64, i64] [i64])
    (S_isDefEqCore : Spec [i64, i64, i64] [i32]) : Prop where
  indCtx_ne : indCtx ≠ 0#64
  indSt_ne : indSt ≠ 0#64
  envRaw_ne : envRaw ≠ 0#64
  clr_mono : SpecMono S_clr
  tcInit_mono : SpecMono S_tcInit
  tcDest_mono : SpecMono S_tcDest
  whnf_mono : SpecMono S_whnfCore
  infer_mono : SpecMono S_inferCore
  check_mono : SpecMono S_checkCore
  ensureSort_mono : SpecMono S_ensureSortCore
  ensureType_mono : SpecMono S_ensureTypeCore
  isDefEq_mono : SpecMono S_isDefEqCore
  envInv_pres :
    ∀ {st st' : DecodeSt} {envData : LkDecodeEnvData} {roots : Bag} {KeepRaw : BitVec 64 → Prop},
      EnvInv st envRaw envData →
      (∀ q, 0 < envData.bag q → 0 < roots q) → KeepRaw envRaw →
      LkDecodePreservesOn st st' roots KeepRaw → EnvInv st' envRaw envData
  tcInv_pres :
    ∀ {st st' : DecodeSt} {indTc : LkDecodeTcStateData} {roots : Bag} {KeepRaw : BitVec 64 → Prop},
      TcInv st indSt envRaw indTc →
      (∀ q, 0 < indTc.bag q → 0 < roots q) → KeepRaw indSt →
      LkDecodePreservesOn st st' roots KeepRaw → TcInv st' indSt envRaw indTc
  tcInv_setEnvVer :
    ∀ {st : DecodeSt} {indTc : LkDecodeTcStateData} (newVer : BitVec 64),
      TcInv st indSt envRaw indTc → TcInv st indSt envRaw { indTc with envVer := newVer }
  clr_safe :
    ∀ {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
      {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []},
      EnvInv st envRaw envData → TcInv st indSt envRaw indTc →
      (lkDecodeModel.inv rt st (bagAdd indTc.bag roots) ⋆
        indTc.mem st indSt rt pool envRaw ⋆ F) m →
      (∀ (st' : DecodeSt) (ex' : Bag) (indTc' : LkDecodeTcStateData) (m' : Mem 64),
        LkDecodePreservesOn st st' roots
          (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
            ∀ mF, F mF → q ∈ mF) →
        TcInv st' indSt envRaw indTc' →
        (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd indTc'.bag roots)) ⋆
          indTc'.mem st' indSt rt pool envRaw ⋆ F) m' → Q () m') →
      S_clr (indSt, ()) m Q (fun _ _ _ _ => False)
  tcInit_safe :
    ∀ {st : DecodeSt} {indTc : LkDecodeTcStateData} {tc : BitVec 64} {safety : BitVec 32}
      {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []},
      tc ≠ 0#64 →
      (lkDecodeModel.inv rt st (bagAdd indTc.bag roots) ⋆
        indTc.mem st indSt rt pool envRaw ⋆ region tc 120 ⋆ F) m →
      (∀ (st' : DecodeSt) (tcBag : Bag) (oh on op : BitVec 64) (Rtc : Mem 64 → Prop) (m' : Mem 64),
        LkDecodePreservesOn st st' (bagAdd indTc.bag roots)
          (fun q => q = tc ∨ q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
            ∀ mF, F mF → q ∈ mF) →
        (∀ mTc, (cell64 (tc + 8#64) oh ⋆ cell64 (tc + 16#64) on ⋆
            cell64 (tc + 24#64) op ⋆ Rtc) mTc → tcObjMem st' tc tcBag mTc) →
        (∀ (st1 : DecodeSt) (lh ln lp : BitVec 64) (mTc : Mem 64),
          LkDecodePreservesOn st' st1 (bagAdd tcBag (bagAdd indTc.bag roots))
            (fun q => q = tc ∨ q ∈ mTc) →
          (cell64 (tc + 8#64) lh ⋆ cell64 (tc + 16#64) ln ⋆
            cell64 (tc + 24#64) lp ⋆ Rtc) mTc →
          tcObjMem st1 tc (bagAdd (bagOfOpt lh) tcBag) mTc) →
        (lkDecodeModel.inv rt st' (bagAdd tcBag (bagAdd indTc.bag roots)) ⋆
          indTc.mem st' indSt rt pool envRaw ⋆
          cell64 (tc + 8#64) oh ⋆ cell64 (tc + 16#64) on ⋆ cell64 (tc + 24#64) op ⋆ Rtc ⋆ F) m' →
        Q () m') →
      S_tcInit (tc, indSt, safety, pM, pF, pH, ()) m Q (fun _ _ _ _ => False)
  tcObjMem_fields :
    ∀ {st : DecodeSt} {tc : BitVec 64} {tcBag : Bag} {m : Mem 64},
      tcObjMem st tc tcBag m →
      ∃ (te : BitVec 32) (R1 R2 : Mem 64 → Prop),
        (cell64 tc indSt ⋆ R1) m ∧ (cell (t := i32) (tc + 72#64) te ⋆ R2) m
  tcDest_safe :
    ∀ {st : DecodeSt} {indTc : LkDecodeTcStateData} {tc : BitVec 64} {tcBag roots : Bag}
      {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []},
      tc ≠ 0#64 →
      (lkDecodeModel.inv rt st (bagAdd tcBag (bagAdd indTc.bag roots)) ⋆
        indTc.mem st indSt rt pool envRaw ⋆ tcObjMem st tc tcBag ⋆ F) m →
      (∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkDecodePreservesOn st st' (bagAdd indTc.bag roots)
          (fun q => q = tc ∨ q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
            ∀ mF, F mF → q ∈ mF) →
        (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd indTc.bag roots)) ⋆
          indTc.mem st' indSt rt pool envRaw ⋆ region tc 120 ⋆ F) m' → Q () m') →
      S_tcDest (tc, ()) m Q (fun _ _ _ _ => False)
  whnfCore_safe :
    ∀ {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
      {tc e : BitVec 64} {expr : LkExpr} {tcBag rest : Bag}
      {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]},
      tc ≠ 0#64 → EnvInv st envRaw envData → TcInv st indSt envRaw indTc →
      LiveExprIn st.1 e expr → 0 < rest e →
      (lkDecodeModel.inv rt st (bagAdd tcBag (bagAdd envData.bag (bagAdd indTc.bag rest))) ⋆
        envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆ tcObjMem st tc tcBag ⋆ F) m →
      (∀ (r : BitVec 64) (st' : DecodeSt) (ex' tcBag' : Bag) (indTc' : LkDecodeTcStateData)
          (m' : Mem 64),
        LkDecodePreservesOn st st' (bagAdd envData.bag rest)
          (fun q => q = tc ∨ q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
            ∀ mF, F mF → q ∈ mF) →
        EnvInv st' envRaw envData → TcInv st' indSt envRaw indTc' →
        (lkDecodeModel.inv rt st' (bagAdd (bagOfOpt r) (bagAdd ex' (bagAdd tcBag'
            (bagAdd envData.bag (bagAdd indTc'.bag rest))))) ⋆
          envData.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
          tcObjMem st' tc tcBag' ⋆ F) m' → Q (r, ()) m') →
      S_whnfCore (tc, e, ()) m Q (fun _ _ _ _ => False)
  inferCore_safe :
    ∀ {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
      {tc e : BitVec 64} {expr : LkExpr} {tcBag rest : Bag}
      {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]},
      tc ≠ 0#64 → EnvInv st envRaw envData → TcInv st indSt envRaw indTc →
      LiveExprIn st.1 e expr → 0 < rest e →
      (lkDecodeModel.inv rt st (bagAdd tcBag (bagAdd envData.bag (bagAdd indTc.bag rest))) ⋆
        envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆ tcObjMem st tc tcBag ⋆ F) m →
      (∀ (r : BitVec 64) (st' : DecodeSt) (ex' tcBag' : Bag) (indTc' : LkDecodeTcStateData)
          (m' : Mem 64),
        LkDecodePreservesOn st st' (bagAdd envData.bag rest)
          (fun q => q = tc ∨ q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
            ∀ mF, F mF → q ∈ mF) →
        EnvInv st' envRaw envData → TcInv st' indSt envRaw indTc' →
        (lkDecodeModel.inv rt st' (bagAdd (bagOfOpt r) (bagAdd ex' (bagAdd tcBag'
            (bagAdd envData.bag (bagAdd indTc'.bag rest))))) ⋆
          envData.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
          tcObjMem st' tc tcBag' ⋆ F) m' → Q (r, ()) m') →
      S_inferCore (tc, e, ()) m Q (fun _ _ _ _ => False)
  checkCore_safe :
    ∀ {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
      {tc e lps : BitVec 64} {expr : LkExpr} {lpsVal : List LkName} {tcBag rest : Bag}
      {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]},
      tc ≠ 0#64 → EnvInv st envRaw envData → TcInv st indSt envRaw indTc →
      LiveExprIn st.1 e expr → 0 < rest e →
      LiveLpsIn st.1 lps lpsVal → 0 < rest lps →
      (lkDecodeModel.inv rt st (bagAdd tcBag (bagAdd envData.bag (bagAdd indTc.bag rest))) ⋆
        envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆ tcObjMem st tc tcBag ⋆ F) m →
      (∀ (r : BitVec 64) (st' : DecodeSt) (ex' tcBag' : Bag) (indTc' : LkDecodeTcStateData)
          (m' : Mem 64),
        LkDecodePreservesOn st st' (bagAdd envData.bag rest)
          (fun q => q = tc ∨ q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
            ∀ mF, F mF → q ∈ mF) →
        EnvInv st' envRaw envData → TcInv st' indSt envRaw indTc' →
        (lkDecodeModel.inv rt st' (bagAdd (bagOfOpt r) (bagAdd ex' (bagAdd tcBag'
            (bagAdd envData.bag (bagAdd indTc'.bag rest))))) ⋆
          envData.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
          tcObjMem st' tc tcBag' ⋆ F) m' → Q (r, ()) m') →
      S_checkCore (tc, e, lps, ()) m Q (fun _ _ _ _ => False)
  ensureSortCore_safe :
    ∀ {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
      {tc e : BitVec 64} {expr : LkExpr} {tcBag rest : Bag}
      {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]},
      tc ≠ 0#64 → EnvInv st envRaw envData → TcInv st indSt envRaw indTc →
      LiveExprIn st.1 e expr → 0 < rest e →
      (lkDecodeModel.inv rt st (bagAdd tcBag (bagAdd envData.bag (bagAdd indTc.bag rest))) ⋆
        envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆ tcObjMem st tc tcBag ⋆ F) m →
      (∀ (r : BitVec 64) (st' : DecodeSt) (ex' tcBag' : Bag) (indTc' : LkDecodeTcStateData)
          (m' : Mem 64),
        LkDecodePreservesOn st st' (bagAdd envData.bag rest)
          (fun q => q = tc ∨ q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
            ∀ mF, F mF → q ∈ mF) →
        EnvInv st' envRaw envData → TcInv st' indSt envRaw indTc' →
        (lkDecodeModel.inv rt st' (bagAdd (bagOfOpt r) (bagAdd ex' (bagAdd tcBag'
            (bagAdd envData.bag (bagAdd indTc'.bag rest))))) ⋆
          envData.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
          tcObjMem st' tc tcBag' ⋆ F) m' → Q (r, ()) m') →
      S_ensureSortCore (tc, e, e, ()) m Q (fun _ _ _ _ => False)
  ensureTypeCore_safe :
    ∀ {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
      {tc e : BitVec 64} {expr : LkExpr} {tcBag rest : Bag}
      {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]},
      tc ≠ 0#64 → EnvInv st envRaw envData → TcInv st indSt envRaw indTc →
      LiveExprIn st.1 e expr → 0 < rest e →
      (lkDecodeModel.inv rt st (bagAdd tcBag (bagAdd envData.bag (bagAdd indTc.bag rest))) ⋆
        envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆ tcObjMem st tc tcBag ⋆ F) m →
      (∀ (r : BitVec 64) (st' : DecodeSt) (ex' tcBag' : Bag) (indTc' : LkDecodeTcStateData)
          (m' : Mem 64),
        LkDecodePreservesOn st st' (bagAdd envData.bag rest)
          (fun q => q = tc ∨ q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
            ∀ mF, F mF → q ∈ mF) →
        EnvInv st' envRaw envData → TcInv st' indSt envRaw indTc' →
        (lkDecodeModel.inv rt st' (bagAdd (bagOfOpt r) (bagAdd ex' (bagAdd tcBag'
            (bagAdd envData.bag (bagAdd indTc'.bag rest))))) ⋆
          envData.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
          tcObjMem st' tc tcBag' ⋆ F) m' → Q (r, ()) m') →
      S_ensureTypeCore (tc, e, ()) m Q (fun _ _ _ _ => False)
  isDefEqCore_safe :
    ∀ {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
      {tc a b : BitVec 64} {ea eb : LkExpr} {tcBag rest : Bag}
      {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]},
      tc ≠ 0#64 → EnvInv st envRaw envData → TcInv st indSt envRaw indTc →
      LiveExprIn st.1 a ea → 0 < rest a →
      LiveExprIn st.1 b eb → 0 < rest b →
      (lkDecodeModel.inv rt st (bagAdd tcBag (bagAdd envData.bag (bagAdd indTc.bag rest))) ⋆
        envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆ tcObjMem st tc tcBag ⋆ F) m →
      (∀ (r : BitVec 32) (st' : DecodeSt) (ex' tcBag' : Bag) (indTc' : LkDecodeTcStateData)
          (m' : Mem 64),
        LkDecodePreservesOn st st' (bagAdd envData.bag rest)
          (fun q => q = tc ∨ q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
            ∀ mF, F mF → q ∈ mF) →
        EnvInv st' envRaw envData → TcInv st' indSt envRaw indTc' →
        (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd tcBag'
            (bagAdd envData.bag (bagAdd indTc'.bag rest)))) ⋆
          envData.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
          tcObjMem st' tc tcBag' ⋆ F) m' → Q (r, ()) m') →
      S_isDefEqCore (tc, a, b, ()) m Q (fun _ _ _ _ => False)

private theorem liveExprIn_ne_zero_i {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (h : LiveExprIn H p e) : p ≠ 0#64 := by
  cases e with
  | bvar _ => exact h.choose_spec.1.1
  | fvar _ => exact h.choose_spec.1.1
  | mvar _ => exact h.choose_spec.1.1
  | sort _ => exact h.choose_spec.1.1
  | const _ _ => exact h.choose_spec.choose_spec.1.1
  | app _ _ => exact h.choose_spec.choose_spec.1.1
  | lam _ _ _ _ => exact h.choose_spec.choose_spec.choose_spec.1.1
  | forallE _ _ _ _ => exact h.choose_spec.choose_spec.choose_spec.1.1
  | letE _ _ _ _ _ => exact h.choose_spec.choose_spec.choose_spec.choose_spec.1.1
  | lit _ => exact h.choose_spec.1.1
  | mdata _ _ => exact h.choose_spec.choose_spec.1.1
  | proj _ _ _ => exact h.choose_spec.choose_spec.choose_spec.1.1

private theorem liveLpsIn_ne_zero_i {H : LkHeapMap} {p : BitVec 64} {lps : List LkName}
    (h : LiveLpsIn H p lps) : p ≠ 0#64 := by
  cases lps with
  | nil => rw [h]; decide
  | cons _ _ => exact h.choose_spec.choose_spec.1.1

private theorem lkSfIndPostU64Spec_mono_i {S_free : Spec [i64] []} (hFrM : SpecMono S_free)
    {ctx tc r : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i64]}
    (h : lkSfIndPostU64Spec S_free ctx tc r m Q1) (hi : ∀ x m', Q1 x m' → Q2 x m') :
    lkSfIndPostU64Spec S_free ctx tc r m Q2 := by
  rcases h with ⟨te, R1, hm1, hte⟩
  refine ⟨te, R1, hm1, ?_⟩
  by_cases h0 : te ≠ 0#32
  · rw [ite_eq_left h0] at hte ⊢; rcases hte with ⟨oldLe, R2, hm2, hbr⟩
    refine ⟨oldLe, R2, hm2, ?_⟩
    by_cases hc : lkSfTcErrToAdErr te = 15#32 ∨ oldLe = 0#32
    · rw [ite_eq_left hc] at hbr ⊢
      exact fun m1 hm1 => lkCps_mono hFrM (hbr m1 hm1) fun () m2 hq => hi _ _ hq
    · rw [ite_eq_right hc] at hbr ⊢
      exact lkCps_mono hFrM hbr fun () m2 hq => hi _ _ hq
  · rw [ite_eq_right h0] at hte ⊢
    exact lkCps_mono hFrM hte fun () m2 hq => hi _ _ hq

private theorem lkSfIndUnarySpec_mono_i {S_alloc : Spec [i64, i64, i64, i32] [i64]}
    {S_op : Spec [i64, i64] [i64]} {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hOpM : SpecMono S_op) (hFrM : SpecMono S_free) :
    SpecMono (lkSfIndUnarySpec S_alloc S_op S_free) := by
  rintro ⟨ctx, env, lctx, saf, e, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  refine lkCps_mono hAlM h fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h1 ⊢
    by_cases hc : ctx = 0#64
    · rw [ite_eq_left hc] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right hc] at h1 ⊢; rcases h1 with ⟨old, R, hm, hk⟩
      exact ⟨old, R, hm, fun m2 hm2 => hi _ _ (hk m2 hm2)⟩
  · rw [ite_eq_right htc] at h1 ⊢
    exact lkCps_mono hOpM h1 fun ⟨r, ⟨⟩⟩ m2 hp => lkSfIndPostU64Spec_mono_i hFrM hp hi

private theorem lkSfIndEnsureSortSpec_mono_i {S_alloc : Spec [i64, i64, i64, i32] [i64]}
    {S_op : Spec [i64, i64, i64] [i64]} {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hOpM : SpecMono S_op) (hFrM : SpecMono S_free) :
    SpecMono (lkSfIndEnsureSortSpec S_alloc S_op S_free) := by
  rintro ⟨ctx, env, lctx, saf, e, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  refine lkCps_mono hAlM h fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h1 ⊢
    by_cases hc : ctx = 0#64
    · rw [ite_eq_left hc] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right hc] at h1 ⊢; rcases h1 with ⟨old, R, hm, hk⟩
      exact ⟨old, R, hm, fun m2 hm2 => hi _ _ (hk m2 hm2)⟩
  · rw [ite_eq_right htc] at h1 ⊢
    exact lkCps_mono hOpM h1 fun ⟨r, ⟨⟩⟩ m2 hp => lkSfIndPostU64Spec_mono_i hFrM hp hi

private theorem lkSfIndCheckSpec_mono_i {S_alloc : Spec [i64, i64, i64, i32] [i64]}
    {S_op : Spec [i64, i64, i64] [i64]} {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hOpM : SpecMono S_op) (hFrM : SpecMono S_free) :
    SpecMono (lkSfIndCheckSpec S_alloc S_op S_free) := by
  rintro ⟨ctx, env, lctx, saf, e, lps, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  refine lkCps_mono hAlM h fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h1 ⊢
    by_cases hc : ctx = 0#64
    · rw [ite_eq_left hc] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right hc] at h1 ⊢; rcases h1 with ⟨old, R, hm, hk⟩
      exact ⟨old, R, hm, fun m2 hm2 => hi _ _ (hk m2 hm2)⟩
  · rw [ite_eq_right htc] at h1 ⊢
    exact lkCps_mono hOpM h1 fun ⟨r, ⟨⟩⟩ m2 hp => lkSfIndPostU64Spec_mono_i hFrM hp hi

private theorem lkSfIndIsDefEqSpec_mono_i {S_alloc : Spec [i64, i64, i64, i32] [i64]}
    {S_op : Spec [i64, i64, i64] [i32]} {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hOpM : SpecMono S_op) (hFrM : SpecMono S_free) :
    SpecMono (lkSfIndIsDefEqSpec S_alloc S_op S_free) := by
  rintro ⟨ctx, env, lctx, saf, a, b, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  refine lkCps_mono hAlM h fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h1 ⊢
    by_cases hc : ctx = 0#64
    · rw [ite_eq_left hc] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right hc] at h1 ⊢; rcases h1 with ⟨old, R, hm, hk⟩
      exact ⟨old, R, hm, fun m2 hm2 => hi _ _ (hk m2 hm2)⟩
  · rw [ite_eq_right htc] at h1 ⊢
    refine lkCps_mono hOpM h1 fun ⟨r, ⟨⟩⟩ m2 ⟨te, R1, hm1, hte⟩ => ⟨te, R1, hm1, ?_⟩
    by_cases h0 : te ≠ 0#32
    · rw [ite_eq_left h0] at hte ⊢; rcases hte with ⟨oldLe, R2, hm2, hbr⟩
      refine ⟨oldLe, R2, hm2, ?_⟩
      by_cases hc : lkSfTcErrToAdErr te = 15#32 ∨ oldLe = 0#32
      · rw [ite_eq_left hc] at hbr ⊢
        exact fun m3 hm3 => lkCps_mono hFrM (hbr m3 hm3) fun () m4 hq => hi _ _ hq
      · rw [ite_eq_right hc] at hbr ⊢
        exact lkCps_mono hFrM hbr fun () m4 hq => hi _ _ hq
    · rw [ite_eq_right h0] at hte ⊢
      exact lkCps_mono hFrM hte fun () m4 hq => hi _ _ hq

private theorem lkDecodeEnvData_mem_base_i {d : LkDecodeEnvData} {st : DecodeSt}
    {envRaw : BitVec 64} {m : Mem 64} (hm : d.mem st envRaw m) : envRaw ∈ m := by
  unfold LkDecodeEnvData.mem at hm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hm; unfold lkEnvFullMem lkEnvStructMem at hm
    exact sep_mem_of_left (by fperm hm.2.2 : (cell64 envRaw 0#64 ⋆ _) m) fun _ => cell64_mem_base
  · rw [ite_eq_right hes] at hm
    cases htk : d.tokEs with
    | none => rw [htk] at hm; exact False.elim hm
    | some _ =>
      rw [htk] at hm; unfold lkEnvFullMem lkEnvStructMem at hm
      exact sep_mem_of_left (by fperm hm.2.2 : (cell64 envRaw d.es ⋆ _) m) fun _ => cell64_mem_base

private theorem lkSfAllocFree_bracket_i
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {tcObjMem : DecodeSt → BitVec 64 → Bag → Mem 64 → Prop}
    {rt pool envRaw indSt indCtx pH pM pF : BitVec 64}
    {KeepRawOuter : BitVec 64 → Prop}
    {S_clr : Spec [i64] []} {S_tcInit : Spec [i64, i64, i32, i64, i64, i64] []}
    {S_tcDest : Spec [i64] []}
    {S_w S_i S_et : Spec [i64, i64] [i64]} {S_es S_ch : Spec [i64, i64, i64] [i64]}
    {S_de : Spec [i64, i64, i64] [i32]}
    (hc : SfTcCoreMemSafe EnvInv TcInv tcObjMem rt pool envRaw indSt indCtx pH pM pF KeepRawOuter
      S_clr S_tcInit S_tcDest S_w S_i S_et S_es S_ch S_de)
    {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
    {lctxPtr : BitVec 64} {lctxData : LkDecodeLctxData} {safety lastErr pad : BitVec 32}
    {restRoots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hEnv : EnvInv st envRaw envData) (hTc : TcInv st indSt envRaw indTc)
    (hm : (lkDecodeModel.inv rt st
        (bagAdd envData.bag (bagAdd indTc.bag (bagAdd (lctxData.bag lctxPtr) restRoots))) ⋆
      envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆
      lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ lctxData.mem lctxPtr ⋆ F) m)
    (hOom : ∀ (st' : DecodeSt) (ex' : Bag) (indTc' : LkDecodeTcStateData) (m' : Mem 64),
      LkDecodePreservesOn st st' (bagAdd envData.bag (bagAdd (lctxData.bag lctxPtr) restRoots))
        (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
          ∀ mF, F mF → q ∈ mF) →
      EnvInv st' envRaw envData → TcInv st' indSt envRaw indTc' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData.bag
          (bagAdd indTc'.bag (bagAdd (lctxData.bag lctxPtr) restRoots)))) ⋆
        envData.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ lctxData.mem lctxPtr ⋆ F) m' →
      Q (0#64, ()) m')
    (hBody : ∀ (tc : BitVec 64) (tokT : Nat) (st' : DecodeSt) (ex' tcBag : Bag)
        (indTc' : LkDecodeTcStateData) (m' : Mem 64),
      tc ≠ 0#64 → lkDecodeModel.rawLive st' tc 120 tokT →
      (∀ q sz tk,
        (q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨ ∀ mF, F mF → q ∈ mF) →
        lkDecodeModel.rawLive st q sz tk → q ≠ tc) →
      LkDecodePreservesOn st st' (bagAdd envData.bag (bagAdd (lctxData.bag lctxPtr) restRoots))
        (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
          ∀ mF, F mF → q ∈ mF) →
      EnvInv st' envRaw envData → TcInv st' indSt envRaw indTc' →
      (lkDecodeModel.inv rt st' (bagAdd tcBag (bagAdd envData.bag
          (bagAdd indTc'.bag (bagAdd ex' (bagAdd (lctxData.bag lctxPtr) restRoots))))) ⋆
        envData.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
        tcObjMem st' tc tcBag ⋆ lkDecodeModel.rawSlack tc 120 tokT ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ lctxData.mem lctxPtr ⋆ F) m' →
      Q (tc, ()) m') :
    lkSfAllocTcSpec (lkSfSyncCtxEnvSpec S_clr) c0MheapMallocSpec S_tcInit
      (indCtx, envRaw, lctxPtr, safety, ()) m Q (fun _ _ _ _ => False) := by
  let Keep := fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨ ∀ mF, F mF → q ∈ mF
  let outRts := bagAdd envData.bag (bagAdd (lctxData.bag lctxPtr) restRoots)
  have hAfterSync : ∀ (st1 : DecodeSt) (ex1 : Bag) (indTc1 : LkDecodeTcStateData) (m1 : Mem 64),
      LkDecodePreservesOn st st1 outRts Keep →
      EnvInv st1 envRaw envData → TcInv st1 indSt envRaw indTc1 →
      (lkDecodeModel.inv rt st1 (bagAdd ex1 (bagAdd envData.bag
          (bagAdd indTc1.bag (bagAdd (lctxData.bag lctxPtr) restRoots)))) ⋆
        envData.mem st1 envRaw ⋆ indTc1.mem st1 indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ lctxData.mem lctxPtr ⋆ F) m1 →
      ∃ (rt1 : BitVec 64) (R1 : Mem 64 → Prop), (cell64 indSt rt1 ⋆ R1) m1 ∧
      lkCps c0MheapMallocSpec (rt1, 120#64, ()) (fun (raw, ()) m2 =>
        if raw = 0#64 then Q (0#64, ()) m2
        else ∃ (hooks mrd fuel : BitVec 64) (R2 : Mem 64 → Prop),
          (cell64 (indCtx + 8#64) hooks ⋆ cell64 (indCtx + 16#64) mrd ⋆
           cell64 (indCtx + 24#64) fuel ⋆ R2) m2 ∧
          lkCps S_tcInit (raw, indSt, safety, mrd, fuel, hooks, ()) (fun () m3 =>
            if lctxPtr = 0#64 then Q (raw, ()) m3
            else ∃ (lh : BitVec 64) (R3 : Mem 64 → Prop), (cell64 lctxPtr lh ⋆ R3) m3 ∧
              lkCps lkIncSpec (lh, ()) (fun () m4 =>
                ∃ (lh2 ln2 lp2 oh on op : BitVec 64) (R4 : Mem 64 → Prop),
                  (cell64 lctxPtr lh2 ⋆ cell64 (lctxPtr + 8#64) ln2 ⋆
                   cell64 (lctxPtr + 16#64) lp2 ⋆ cell64 (raw + 8#64) oh ⋆
                   cell64 (raw + 16#64) on ⋆ cell64 (raw + 24#64) op ⋆ R4) m4 ∧
                  ∀ m5, (cell64 lctxPtr lh2 ⋆ cell64 (lctxPtr + 8#64) ln2 ⋆
                         cell64 (lctxPtr + 16#64) lp2 ⋆ cell64 (raw + 8#64) lh2 ⋆
                         cell64 (raw + 16#64) ln2 ⋆ cell64 (raw + 24#64) lp2 ⋆ R4) m5 →
                    Q (raw, ()) m5) m3) m2) m1 := by
    intro st1 ex1 indTc1 m1 hp01 hEnv1 hTc1 hm1
    obtain ⟨Rh1, hmHdr1⟩ := indTc1.header (R := lkDecodeModel.inv rt st1 (bagAdd ex1
        (bagAdd envData.bag (bagAdd indTc1.bag (bagAdd (lctxData.bag lctxPtr) restRoots)))) ⋆
      envData.mem st1 envRaw ⋆ lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆
      lctxData.mem lctxPtr ⋆ F) (by fperm hm1)
    refine ⟨rt, cell64 (indSt + 8#64) pool ⋆ cell64 (indSt + 16#64) envRaw ⋆ Rh1,
      by fperm hmHdr1, ?_⟩
    let rts1 := bagAdd ex1 (bagAdd envData.bag
      (bagAdd indTc1.bag (bagAdd (lctxData.bag lctxPtr) restRoots)))
    let Fmal := envData.mem st1 envRaw ⋆ indTc1.mem st1 indSt rt pool envRaw ⋆
      lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ lctxData.mem lctxPtr ⋆ F
    refine lkDecodeInv_mheap_malloc ⟨by decide, st1, rts1, Fmal,
      by dsimp only [rts1, Fmal]; fperm hm1,
      fun stO mO hpO hmO => by
        dsimp only; rw [ite_eq_left rfl]
        have hpO' : LkDecodePreservesOn st1 stO rts1 Keep :=
          LkDecodePreservesOn.of_preservesRoots hpO
        have hEnvO : EnvInv stO envRaw envData := hc.envInv_pres hEnv1
          (fun _ hq => by dsimp only [rts1, bagAdd]; omega) (Or.inl rfl) hpO'
        have hTcO : TcInv stO indSt envRaw indTc1 := hc.tcInv_pres hTc1
          (fun _ hq => by dsimp only [rts1, bagAdd]; omega) (Or.inr (Or.inl rfl)) hpO'
        have hmO' : (lkDecodeModel.inv rt stO rts1 ⋆ envData.mem stO envRaw ⋆
            indTc1.mem stO indSt rt pool envRaw ⋆
            lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ lctxData.mem lctxPtr ⋆ F) mO := by
          dsimp only [Fmal] at hmO
          have t1 := envData.preserve (st' := stO) (fun _ _ _ hl => hpO.2 _ _ _ hl)
            (by fperm hmO : (envData.mem st1 envRaw ⋆ _) mO)
          have t2 := sep_mono (P := indTc1.mem st1 indSt rt pool envRaw)
            (fun _ h => lkDecodeTcStateData_preserve_on h (fun _ _ _ _ hl => hpO.2 _ _ _ hl))
            (by fperm t1)
          fperm t2
        exact hOom stO ex1 indTc1 mO
          (hp01.trans (hpO'.mono (fun _ hq => by dsimp only [outRts, rts1, bagAdd] at *; omega)
            fun _ h => h)) hEnvO hTcO (by dsimp only [rts1] at hmO'; exact hmO'),
      fun tc st2 tokT m2 htcNe hp12 hTcLive hTcFresh hm2 => ?_⟩
    dsimp only; rw [ite_eq_right htcNe]
    have h120 : (120#64 : BitVec 64).toNat = 120 := rfl
    rw [h120] at hTcLive hm2
    have hp12' : LkDecodePreservesOn st1 st2 rts1 Keep := LkDecodePreservesOn.of_preservesRoots hp12
    have hEnv2 : EnvInv st2 envRaw envData := hc.envInv_pres hEnv1
      (fun _ hq => by dsimp only [rts1, bagAdd]; omega) (Or.inl rfl) hp12'
    have hTc2 : TcInv st2 indSt envRaw indTc1 := hc.tcInv_pres hTc1
      (fun _ hq => by dsimp only [rts1, bagAdd]; omega) (Or.inr (Or.inl rfl)) hp12'
    have hFresh0 : ∀ q sz tk, Keep q → lkDecodeModel.rawLive st q sz tk → q ≠ tc :=
      fun q sz tk hK hl => hTcFresh q sz tk (hp01.2 q sz tk hK hl)
    have hm2' : (lkDecodeModel.inv rt st2 (bagAdd indTc1.bag (bagAdd ex1 outRts)) ⋆
        indTc1.mem st2 indSt rt pool envRaw ⋆ region tc 120 ⋆
        (envData.mem st2 envRaw ⋆ lkDecodeModel.rawSlack tc 120 tokT ⋆
         lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ lctxData.mem lctxPtr ⋆ F)) m2 := by
      have hBag : rts1 = bagAdd indTc1.bag (bagAdd ex1 outRts) := by
        funext q; dsimp only [rts1, outRts, bagAdd]; omega
      rw [hBag] at hm2; dsimp only [Fmal] at hm2
      have t1 := envData.preserve (st' := st2) (fun _ _ _ hl => hp12.2 _ _ _ hl)
        (by fperm hm2 : (envData.mem st1 envRaw ⋆ _) m2)
      have t2 := sep_mono (P := indTc1.mem st1 indSt rt pool envRaw)
        (fun _ h => lkDecodeTcStateData_preserve_on h (fun _ _ _ _ hl => hp12.2 _ _ _ hl))
        (by fperm t1)
      fperm t2
    refine ⟨pH, pM, pF, _, by unfold lkSfCtxMem at hm2'; fperm hm2', ?_⟩
    let Finit := envData.mem st2 envRaw ⋆ lkDecodeModel.rawSlack tc 120 tokT ⋆
      lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ lctxData.mem lctxPtr ⋆ F
    refine hc.tcInit_safe (F := Finit) htcNe (by dsimp only [Finit]; exact hm2')
      fun st3 tcBag oh on op Rtc m3 hp23 hTcNoL hTcWithL hm3 => ?_
    have hSubK3 : ∀ q, Keep q →
        (q = tc ∨ q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
         ∀ mF, Finit mF → q ∈ mF) := fun q hK => by
      rcases hK with rfl | rfl | rfl | hO | hF
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hO))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mF hmF =>
          sep_mem_of_left (by
            dsimp only [Finit] at hmF
            fperm hmF : (F ⋆ (envData.mem st2 envRaw ⋆ lkDecodeModel.rawSlack tc 120 tokT ⋆
              lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ lctxData.mem lctxPtr)) mF) hF))))
    have hp23Out : LkDecodePreservesOn st2 st3 outRts Keep :=
      hp23.mono (fun _ hq => by dsimp only [bagAdd]; omega) hSubK3
    have hp03 : LkDecodePreservesOn st st3 outRts Keep :=
      hp01.trans ((hp12'.mono (fun _ hq => by dsimp only [rts1, outRts, bagAdd] at *; omega)
        fun _ h => h).trans hp23Out)
    have hTcLive3 : lkDecodeModel.rawLive st3 tc 120 tokT := hp23.2 tc 120 tokT (Or.inl rfl) hTcLive
    have hEnv3 : EnvInv st3 envRaw envData := hc.envInv_pres hEnv2
      (fun _ hq => by dsimp only [outRts, bagAdd]; omega) (Or.inl rfl) hp23Out
    have hTc3 : TcInv st3 indSt envRaw indTc1 := hc.tcInv_pres hTc2
      (fun _ hq => by dsimp only [bagAdd]; omega) (Or.inr (Or.inr (Or.inl rfl))) hp23
    have hm3e : (lkDecodeModel.inv rt st3 (bagAdd tcBag (bagAdd indTc1.bag (bagAdd ex1 outRts))) ⋆
        indTc1.mem st3 indSt rt pool envRaw ⋆
        (cell64 (tc + 8#64) oh ⋆ cell64 (tc + 16#64) on ⋆ cell64 (tc + 24#64) op ⋆ Rtc) ⋆
        envData.mem st3 envRaw ⋆ lkDecodeModel.rawSlack tc 120 tokT ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ lctxData.mem lctxPtr ⋆ F) m3 := by
      have hm3f : (envData.mem st2 envRaw ⋆
          (lkDecodeModel.inv rt st3 (bagAdd tcBag (bagAdd indTc1.bag (bagAdd ex1 outRts))) ⋆
           indTc1.mem st3 indSt rt pool envRaw ⋆
           cell64 (tc + 8#64) oh ⋆ cell64 (tc + 16#64) on ⋆ cell64 (tc + 24#64) op ⋆ Rtc ⋆
           lkDecodeModel.rawSlack tc 120 tokT ⋆
           lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ lctxData.mem lctxPtr ⋆ F)) m3 := by
        dsimp only [Finit] at hm3; fperm hm3
      have te := envData.preserve (st' := st3) (fun sz tk hne hl =>
        hp23.2 envData.es sz tk (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mF hmF =>
          sep_mem_of_left (by
            dsimp only [Finit] at hmF
            fperm hmF : (envData.mem st2 envRaw ⋆ (lkDecodeModel.rawSlack tc 120 tokT ⋆
              lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ lctxData.mem lctxPtr ⋆ F)) mF)
            fun _ hmE => lkDecodeEnvData_es_mem hne hmE))))) hl) hm3f
      fperm te
    by_cases hl0 : lctxPtr = 0#64
    · rw [ite_eq_left hl0]
      have hPack3 := sep_mono (P := cell64 (tc + 8#64) oh ⋆ cell64 (tc + 16#64) on ⋆
          cell64 (tc + 24#64) op ⋆ Rtc) (P' := tcObjMem st3 tc tcBag) hTcNoL (by fperm hm3e)
      have hBag3 : bagAdd tcBag (bagAdd indTc1.bag (bagAdd ex1 outRts)) =
          bagAdd tcBag (bagAdd envData.bag (bagAdd indTc1.bag (bagAdd ex1
            (bagAdd (lctxData.bag lctxPtr) restRoots)))) := by
        funext q; dsimp only [outRts, bagAdd]; omega
      rw [hBag3] at hPack3
      exact hBody tc tokT st3 ex1 tcBag indTc1 m3 htcNe hTcLive3 hFresh0 hp03 hEnv3 hTc3
        (by fperm hPack3)
    · rw [ite_eq_right hl0]
      unfold LkDecodeLctxData.mem at hm3e; rw [ite_eq_right hl0] at hm3e
      refine ⟨lctxData.head, _, by unfold lkLocalCtxMem at hm3e; fperm hm3e, ?_⟩
      by_cases hlh0 : lctxData.head = 0#64
      · dsimp only [lkCps]; unfold lkIncSpec; dsimp only; rw [ite_eq_left (Or.inl hlh0)]
        refine ⟨lctxData.head, lctxData.numId, lctxData.pool, oh, on, op, _,
          by unfold lkLocalCtxMem at hm3e; fperm hm3e, fun m5 hm5 => ?_⟩
        have hBagOpt : bagOfOpt lctxData.head = bagEmpty := by simp [bagOfOpt, hlh0]
        have hPack5 := sep_mono (P := cell64 (tc + 8#64) lctxData.head ⋆
            cell64 (tc + 16#64) lctxData.numId ⋆ cell64 (tc + 24#64) lctxData.pool ⋆ Rtc)
          (P' := tcObjMem st3 tc (bagAdd (bagOfOpt lctxData.head) tcBag))
          (fun _ hx => hTcWithL st3 lctxData.head lctxData.numId lctxData.pool _
            (LkDecodePreservesOn.refl _ _ _) hx) (by fperm hm5)
        have hBag5 : bagAdd tcBag (bagAdd indTc1.bag (bagAdd ex1 outRts)) =
            bagAdd (bagAdd (bagOfOpt lctxData.head) tcBag) (bagAdd envData.bag
              (bagAdd indTc1.bag (bagAdd ex1 (bagAdd (lctxData.bag lctxPtr) restRoots)))) := by
          funext q; rw [hBagOpt]; dsimp only [outRts, bagAdd, bagEmpty]; omega
        rw [hBag5] at hPack5
        exact hBody tc tokT st3 ex1 (bagAdd (bagOfOpt lctxData.head) tcBag) indTc1 m5
          htcNe hTcLive3 hFresh0 hp03 hEnv3 hTc3
          (by unfold LkDecodeLctxData.mem; rw [ite_eq_right hl0]
              unfold lkLocalCtxMem; fperm hPack5)
      · have hPosH : 0 < (bagAdd tcBag (bagAdd indTc1.bag (bagAdd ex1 outRts))) lctxData.head := by
          dsimp only [outRts, bagAdd]; unfold LkDecodeLctxData.bag
          rw [ite_eq_right hl0]; simp only [bagOfOpt, hlh0, ↓reduceIte, bagSingle]; omega
        refine lkDecodeInv_inc ⟨rt, st3, bagAdd tcBag (bagAdd indTc1.bag (bagAdd ex1 outRts)), _,
          hPosH, by fperm hm3e, fun st4 m4 hp34 hm4 => ?_⟩
        refine ⟨lctxData.head, lctxData.numId, lctxData.pool, oh, on, op, _,
          by unfold lkLocalCtxMem at hm4; fperm hm4, fun m5 hm5 => ?_⟩
        have hOptS : bagOfOpt lctxData.head = bagSingle lctxData.head := by
          unfold bagOfOpt; rw [ite_eq_right hlh0]
        have hPack5 := sep_mono (P := cell64 (tc + 8#64) lctxData.head ⋆
            cell64 (tc + 16#64) lctxData.numId ⋆ cell64 (tc + 24#64) lctxData.pool ⋆ Rtc)
          (P' := tcObjMem st4 tc (bagAdd (bagOfOpt lctxData.head) tcBag))
          (fun _ hx => hTcWithL st4 lctxData.head lctxData.numId lctxData.pool _
            (LkDecodePreservesOn.of_preservesRoots
              (hp34.mono fun _ hq => by dsimp only [bagAdd] at *; omega)) hx) (by fperm hm5)
        have hEnv4 : EnvInv st4 envRaw envData := hc.envInv_pres hEnv3
          (KeepRaw := fun _ => True)
          (fun _ hq => by dsimp only [outRts, bagAdd]; omega) trivial
          (LkDecodePreservesOn.of_preservesRoots hp34)
        have hTc4 : TcInv st4 indSt envRaw indTc1 := hc.tcInv_pres hTc3
          (KeepRaw := fun _ => True)
          (fun _ hq => by dsimp only [bagAdd]; omega) trivial
          (LkDecodePreservesOn.of_preservesRoots hp34)
        have hm5' : (lkDecodeModel.inv rt st4 (bagAdd (bagAdd (bagOfOpt lctxData.head) tcBag)
            (bagAdd envData.bag (bagAdd indTc1.bag (bagAdd ex1
              (bagAdd (lctxData.bag lctxPtr) restRoots))))) ⋆
            envData.mem st4 envRaw ⋆ indTc1.mem st4 indSt rt pool envRaw ⋆
            tcObjMem st4 tc (bagAdd (bagOfOpt lctxData.head) tcBag) ⋆
            lkDecodeModel.rawSlack tc 120 tokT ⋆
            lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ lctxData.mem lctxPtr ⋆ F) m5 := by
          have hBag5 : bagAdd (bagSingle lctxData.head)
              (bagAdd tcBag (bagAdd indTc1.bag (bagAdd ex1 outRts))) =
              bagAdd (bagAdd (bagOfOpt lctxData.head) tcBag) (bagAdd envData.bag
                (bagAdd indTc1.bag (bagAdd ex1 (bagAdd (lctxData.bag lctxPtr) restRoots)))) := by
            funext q; rw [hOptS]; dsimp only [outRts, bagAdd]; omega
          rw [hBag5] at hPack5
          have t1 := envData.preserve (st' := st4) (fun _ _ _ hl => hp34.2 _ _ _ hl)
            (by fperm hPack5 : (envData.mem st3 envRaw ⋆ _) m5)
          have t2 := sep_mono (P := indTc1.mem st3 indSt rt pool envRaw)
            (fun _ h => lkDecodeTcStateData_preserve_on h (fun _ _ _ _ hl => hp34.2 _ _ _ hl))
            (by fperm t1)
          unfold LkDecodeLctxData.mem; rw [ite_eq_right hl0]; unfold lkLocalCtxMem; fperm t2
        exact hBody tc tokT st4 ex1 (bagAdd (bagOfOpt lctxData.head) tcBag) indTc1 m5
          htcNe (hp34.2 tc 120 tokT hTcLive3) hFresh0
          (hp03.trans (LkDecodePreservesOn.of_preservesRoots
            (hp34.mono fun _ hq => by dsimp only [outRts, bagAdd] at *; omega)))
          hEnv4 hTc4 hm5'
  dsimp only [lkSfAllocTcSpec, lkCps]
  rw [ite_eq_right hc.indCtx_ne]
  refine ⟨indSt, _, by unfold lkSfCtxMem at hm; fperm hm, ?_⟩
  rw [ite_eq_right hc.indSt_ne]
  obtain ⟨Fenv, hEnvEq⟩ := envData.ver_eq (st := st) (envRaw := envRaw)
  have hSyncMem : ∃ R0, (cell64 (indSt + 16#64) envRaw ⋆ cell64 (indSt + 208#64) indTc.envVer ⋆
      (if envRaw = 0#64 then emp else cell64 (envRaw + 40#64) envData.ver) ⋆ R0) m := by
    rw [ite_eq_right hc.envRaw_ne]
    have hmV : (cell64 (envRaw + 40#64) envData.ver ⋆ Fenv ⋆
        lkDecodeModel.inv rt st
          (bagAdd envData.bag (bagAdd indTc.bag (bagAdd (lctxData.bag lctxPtr) restRoots))) ⋆
        indTc.mem st indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ lctxData.mem lctxPtr ⋆ F) m := by
      rw [hEnvEq] at hm; fperm hm
    unfold LkDecodeTcStateData.mem at hmV; exact ⟨_, by fperm hmV⟩
  obtain ⟨R0sync, hmSync⟩ := hSyncMem
  refine ⟨envRaw, indTc.envVer, envData.ver, R0sync, hmSync, ?_⟩
  dsimp only
  rw [ite_eq_right (fun h => h rfl)]
  let wantVer := lkSfMixEnvVer envRaw envData.ver
  by_cases hv : indTc.envVer ≠ wantVer
  · rw [ite_eq_left hv]
    have hBag0 : bagAdd envData.bag (bagAdd indTc.bag (bagAdd (lctxData.bag lctxPtr) restRoots)) =
        bagAdd indTc.bag outRts := by funext q; dsimp only [outRts, bagAdd]; omega
    rw [hBag0] at hm
    let Fclr := envData.mem st envRaw ⋆ lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆
      lctxData.mem lctxPtr ⋆ F
    refine hc.clr_safe (F := Fclr) hEnv hTc (by dsimp only [Fclr]; fperm hm)
      fun st1 ex1 indTc1 m1 hp1 hTc1 hm1 => ?_
    have hKeepClr : ∀ q, Keep q →
        (q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨ ∀ mF, Fclr mF → q ∈ mF) :=
      fun q hK => by
        rcases hK with rfl | rfl | rfl | hO | hF
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hO)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr fun mF hmF =>
            sep_mem_of_left (by
              dsimp only [Fclr] at hmF
              fperm hmF : (F ⋆ (envData.mem st envRaw ⋆
                lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ lctxData.mem lctxPtr)) mF) hF)))
    have hp1K : LkDecodePreservesOn st st1 outRts Keep := hp1.mono (fun _ h => h) hKeepClr
    have hEnv1 : EnvInv st1 envRaw envData := hc.envInv_pres hEnv
      (fun _ hq => by dsimp only [outRts, bagAdd]; omega) (Or.inl rfl) hp1K
    have hm1e : (lkDecodeModel.inv rt st1 (bagAdd ex1 (bagAdd envData.bag
        (bagAdd indTc1.bag (bagAdd (lctxData.bag lctxPtr) restRoots)))) ⋆
        envData.mem st1 envRaw ⋆ indTc1.mem st1 indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ lctxData.mem lctxPtr ⋆ F) m1 := by
      have hBag1 : bagAdd ex1 (bagAdd indTc1.bag outRts) =
          bagAdd ex1 (bagAdd envData.bag (bagAdd indTc1.bag
            (bagAdd (lctxData.bag lctxPtr) restRoots))) := by
        funext q; dsimp only [outRts, bagAdd]; omega
      rw [hBag1] at hm1
      have hm1f : (envData.mem st envRaw ⋆
          (lkDecodeModel.inv rt st1 (bagAdd ex1 (bagAdd envData.bag
            (bagAdd indTc1.bag (bagAdd (lctxData.bag lctxPtr) restRoots)))) ⋆
           indTc1.mem st1 indSt rt pool envRaw ⋆
           lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ lctxData.mem lctxPtr ⋆ F)) m1 := by
        dsimp only [Fclr] at hm1; fperm hm1
      have te := envData.preserve (st' := st1) (fun sz tk hne hl =>
        hp1.2 envData.es sz tk (Or.inr (Or.inr (Or.inr (Or.inr fun mF hmF =>
          sep_mem_of_left (by
            dsimp only [Fclr] at hmF
            fperm hmF : (envData.mem st envRaw ⋆ (lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆
              lctxData.mem lctxPtr ⋆ F)) mF) fun _ hmE =>
            lkDecodeEnvData_es_mem hne hmE)))) hl) hm1f
      fperm te
    refine ⟨indTc1.envVer, _, by unfold LkDecodeTcStateData.mem at hm1e; fperm hm1e,
      fun m2 hm2 => ?_⟩
    let indTc2 : LkDecodeTcStateData := { indTc1 with envVer := wantVer }
    have hBag2 : indTc2.bag = indTc1.bag := rfl
    have hTc2 : TcInv st1 indSt envRaw indTc2 := hc.tcInv_setEnvVer wantVer hTc1
    exact hAfterSync st1 ex1 indTc2 m2 hp1K hEnv1 hTc2
      (by rw [hBag2]; unfold LkDecodeTcStateData.mem; dsimp only [indTc2]; fperm hm2)
  · rw [ite_eq_right hv]
    exact hAfterSync st bagEmpty indTc m (LkDecodePreservesOn.refl _ _ _) hEnv hTc
      (by rw [bagAdd_empty_left]; exact hm)

private theorem lkSfFreeTc_post_i
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {tcObjMem : DecodeSt → BitVec 64 → Bag → Mem 64 → Prop}
    {rt pool envRaw indSt indCtx pH pM pF : BitVec 64}
    {KeepRawOuter : BitVec 64 → Prop}
    {S_clr : Spec [i64] []} {S_tcInit : Spec [i64, i64, i32, i64, i64, i64] []}
    {S_tcDest : Spec [i64] []}
    {S_w S_i S_et : Spec [i64, i64] [i64]} {S_es S_ch : Spec [i64, i64, i64] [i64]}
    {S_de : Spec [i64, i64, i64] [i32]}
    (hc : SfTcCoreMemSafe EnvInv TcInv tcObjMem rt pool envRaw indSt indCtx pH pM pF KeepRawOuter
      S_clr S_tcInit S_tcDest S_w S_i S_et S_es S_ch S_de)
    {st0 st2 : DecodeSt} {envData : LkDecodeEnvData} {indTc2 : LkDecodeTcStateData}
    {tc lctxPtr : BitVec 64} {tokT : Nat} {lctxData : LkDecodeLctxData}
    {lastErr2 pad : BitVec 32} {outBag ex2 tcBag2 restRoots : Bag}
    {F : Mem 64 → Prop} {m2 : Mem 64} {Q : Post []}
    (htcNe : tc ≠ 0#64) (hTcLive2 : lkDecodeModel.rawLive st2 tc 120 tokT)
    (hFresh0 : ∀ q sz tk,
      (q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨ ∀ mF, F mF → q ∈ mF) →
      lkDecodeModel.rawLive st0 q sz tk → q ≠ tc)
    (hp02 : LkDecodePreservesOn st0 st2
      (bagAdd envData.bag (bagAdd (lctxData.bag lctxPtr) restRoots))
      (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨ ∀ mF, F mF → q ∈ mF))
    (hEnv2 : EnvInv st2 envRaw envData) (hTc2 : TcInv st2 indSt envRaw indTc2)
    (hm2 : (lkDecodeModel.inv rt st2 (bagAdd outBag (bagAdd ex2 (bagAdd tcBag2
        (bagAdd envData.bag (bagAdd indTc2.bag (bagAdd (lctxData.bag lctxPtr) restRoots)))))) ⋆
      envData.mem st2 envRaw ⋆ indTc2.mem st2 indSt rt pool envRaw ⋆
      tcObjMem st2 tc tcBag2 ⋆ lkDecodeModel.rawSlack tc 120 tokT ⋆
      lkSfCtxMem indCtx indSt pH pM pF lastErr2 pad ⋆ lctxData.mem lctxPtr ⋆ F) m2)
    (hQ : ∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st0 st' (bagAdd envData.bag (bagAdd (lctxData.bag lctxPtr) restRoots))
        (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
          ∀ mF, F mF → q ∈ mF) →
      EnvInv st' envRaw envData → TcInv st' indSt envRaw indTc2 →
      (lkDecodeModel.inv rt st' (bagAdd outBag (bagAdd ex' (bagAdd envData.bag
          (bagAdd indTc2.bag (bagAdd (lctxData.bag lctxPtr) restRoots))))) ⋆
        envData.mem st' envRaw ⋆ indTc2.mem st' indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr2 pad ⋆ lctxData.mem lctxPtr ⋆ F) m' →
      Q () m') :
    lkSfFreeTcSpec S_tcDest c0MheapFreeSpec (tc, ()) m2 Q (fun _ _ _ _ => False) := by
  let Keep := fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨ ∀ mF, F mF → q ∈ mF
  let outRts := bagAdd envData.bag (bagAdd (lctxData.bag lctxPtr) restRoots)
  dsimp only [lkSfFreeTcSpec, lkCps]; rw [ite_eq_right htcNe]
  have hCellTcSt : ∃ Rcs, (cell64 tc indSt ⋆ cell64 indSt rt ⋆ Rcs) m2 := by
    have h1 := sep_mono (P := tcObjMem st2 tc tcBag2)
      (P' := fun mx => ∃ R1, (cell64 tc indSt ⋆ R1) mx)
      (fun _ h => let ⟨_, R1, _, hC, _⟩ := hc.tcObjMem_fields h; ⟨R1, hC⟩)
      (by fperm hm2 : (tcObjMem st2 tc tcBag2 ⋆ _) m2)
    obtain ⟨R1, hm1⟩ := sep_ex_l.mp h1
    unfold LkDecodeTcStateData.mem at hm1; exact ⟨_, by fperm hm1⟩
  obtain ⟨Rcs, hmCs⟩ := hCellTcSt
  refine ⟨indSt, rt, Rcs, hmCs, ?_⟩
  let rts2 := bagAdd outBag (bagAdd ex2 outRts)
  have hBag2 : bagAdd outBag (bagAdd ex2 (bagAdd tcBag2
      (bagAdd envData.bag (bagAdd indTc2.bag (bagAdd (lctxData.bag lctxPtr) restRoots))))) =
      bagAdd tcBag2 (bagAdd indTc2.bag rts2) := by
    funext q; dsimp only [rts2, outRts, bagAdd]; omega
  rw [hBag2] at hm2
  let Fdest := envData.mem st2 envRaw ⋆ lkDecodeModel.rawSlack tc 120 tokT ⋆
    lkSfCtxMem indCtx indSt pH pM pF lastErr2 pad ⋆ lctxData.mem lctxPtr ⋆ F
  refine hc.tcDest_safe (F := Fdest) htcNe (by dsimp only [Fdest]; fperm hm2)
    fun st3 ex3 m3 hp23 hm3 => ?_
  have hSubK3 : ∀ q, Keep q →
      (q = tc ∨ q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨ ∀ mF, Fdest mF → q ∈ mF) :=
    fun q hK => by
      rcases hK with rfl | rfl | rfl | hO | hF
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hO))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mF hmF =>
          sep_mem_of_left (by
            dsimp only [Fdest] at hmF
            fperm hmF : (F ⋆ (envData.mem st2 envRaw ⋆ lkDecodeModel.rawSlack tc 120 tokT ⋆
              lkSfCtxMem indCtx indSt pH pM pF lastErr2 pad ⋆ lctxData.mem lctxPtr)) mF) hF))))
  have hTcLive3 : lkDecodeModel.rawLive st3 tc 120 tokT := hp23.2 tc 120 tokT (Or.inl rfl) hTcLive2
  have hm3e : (lkDecodeModel.inv rt st3 (bagAdd ex3 (bagAdd indTc2.bag rts2)) ⋆
      region tc 120 ⋆ lkDecodeModel.rawSlack tc 120 tokT ⋆
      (envData.mem st3 envRaw ⋆ indTc2.mem st3 indSt rt pool envRaw ⋆
       lkSfCtxMem indCtx indSt pH pM pF lastErr2 pad ⋆ lctxData.mem lctxPtr ⋆ F)) m3 := by
    have hm3f : (envData.mem st2 envRaw ⋆
        (lkDecodeModel.inv rt st3 (bagAdd ex3 (bagAdd indTc2.bag rts2)) ⋆
         indTc2.mem st3 indSt rt pool envRaw ⋆ region tc 120 ⋆
         lkDecodeModel.rawSlack tc 120 tokT ⋆
         lkSfCtxMem indCtx indSt pH pM pF lastErr2 pad ⋆ lctxData.mem lctxPtr ⋆ F)) m3 := by
      dsimp only [Fdest] at hm3; fperm hm3
    have te := envData.preserve (st' := st3) (fun sz tk hne hl =>
      hp23.2 envData.es sz tk (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mF hmF =>
        sep_mem_of_left (by
          dsimp only [Fdest] at hmF
          fperm hmF : (envData.mem st2 envRaw ⋆ (lkDecodeModel.rawSlack tc 120 tokT ⋆
            lkSfCtxMem indCtx indSt pH pM pF lastErr2 pad ⋆ lctxData.mem lctxPtr ⋆ F)) mF)
          fun _ hmE => lkDecodeEnvData_es_mem hne hmE))))) hl) hm3f
    fperm te
  obtain ⟨mInvTc, mRest, hu3, hd3, hmInvTc, hmRest⟩ := sep_iff.mp (by fperm hm3e :
    ((lkDecodeModel.inv rt st3 (bagAdd ex3 (bagAdd indTc2.bag rts2)) ⋆
      region tc 120 ⋆ lkDecodeModel.rawSlack tc 120 tokT) ⋆
     (envData.mem st3 envRaw ⋆ indTc2.mem st3 indSt rt pool envRaw ⋆
      lkSfCtxMem indCtx indSt pH pM pF lastErr2 pad ⋆ lctxData.mem lctxPtr ⋆ F)) m3)
  have hTcInInv : tc ∈ mInvTc :=
    sep_mem_of_left (by fperm hmInvTc :
      ((region tc 120 ⋆ lkDecodeModel.rawSlack tc 120 tokT) ⋆
       lkDecodeModel.inv rt st3 (bagAdd ex3 (bagAdd indTc2.bag rts2))) mInvTc)
      (fun _ hr => lkDecodeRawLive_region_mem_base hTcLive3 hr)
  have hRestNotTc : ∀ q, q ∈ mRest → q ≠ tc := fun q hq heq =>
    (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd3 tc)
      (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hTcInInv, heq ▸ hq⟩)
  have hm3Eq : (lkDecodeModel.inv rt st3 (bagAdd ex3 (bagAdd indTc2.bag rts2)) ⋆
      region tc 120 ⋆ lkDecodeModel.rawSlack tc 120 tokT ⋆ Eq mRest) m3 := by
    have t := sep_iff.mpr ⟨mInvTc, mRest, hu3, hd3, hmInvTc, rfl⟩; fperm t
  refine lkDecodeInv_mheap_free ⟨st3, bagAdd ex3 (bagAdd indTc2.bag rts2), 120, tokT, Eq mRest,
    hTcLive3, hm3Eq, fun st4 m4 hp34 hm4 => ?_⟩
  have hBag4 : bagAdd ex3 (bagAdd indTc2.bag rts2) =
      bagAdd outBag (bagAdd (bagAdd ex3 ex2) (bagAdd envData.bag
        (bagAdd indTc2.bag (bagAdd (lctxData.bag lctxPtr) restRoots)))) := by
    funext q; dsimp only [rts2, outRts, bagAdd]; omega
  rw [hBag4] at hm4
  have hRest4 : (envData.mem st4 envRaw ⋆ indTc2.mem st4 indSt rt pool envRaw ⋆
      lkSfCtxMem indCtx indSt pH pM pF lastErr2 pad ⋆ lctxData.mem lctxPtr ⋆ F) mRest := by
    obtain ⟨mE, mR1, huE, hdE, hE, hR1⟩ := sep_iff.mp (by fperm hmRest :
      (envData.mem st3 envRaw ⋆ (indTc2.mem st3 indSt rt pool envRaw ⋆
       (lkSfCtxMem indCtx indSt pH pM pF lastErr2 pad ⋆ lctxData.mem lctxPtr ⋆ F))) mRest)
    obtain ⟨mT, mR2, huT, hdT, hT, hR2⟩ := sep_iff.mp hR1
    have hE4 : envData.mem st4 envRaw mE :=
      lkDecodeEnvData_preserve_on hE fun q sz tk hq hl =>
        hp34.2 q sz tk (hRestNotTc q (by
          rw [← huE, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl hq)) hl
    have hT4 : indTc2.mem st4 indSt rt pool envRaw mT :=
      lkDecodeTcStateData_preserve_on hT fun q sz tk hq hl =>
        hp34.2 q sz tk (hRestNotTc q (by
          rw [← huE, ← huT, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff,
              Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
          exact Or.inr (Or.inl hq))) hl
    have hComb := sep_iff.mpr ⟨mE, mR1, huE, hdE, hE4, sep_iff.mpr ⟨mT, mR2, huT, hdT, hT4, hR2⟩⟩
    fperm hComb
  have hEnvNeTc : envRaw ≠ tc :=
    hRestNotTc envRaw (sep_mem_of_left (by fperm hmRest :
      (envData.mem st3 envRaw ⋆ (indTc2.mem st3 indSt rt pool envRaw ⋆
       lkSfCtxMem indCtx indSt pH pM pF lastErr2 pad ⋆ lctxData.mem lctxPtr ⋆ F)) mRest)
      (fun _ hE => lkDecodeEnvData_mem_base_i hE))
  have hStNeTc : indSt ≠ tc :=
    hRestNotTc indSt (sep_mem_of_left (by fperm hmRest :
      (indTc2.mem st3 indSt rt pool envRaw ⋆ (envData.mem st3 envRaw ⋆
       lkSfCtxMem indCtx indSt pH pM pF lastErr2 pad ⋆ lctxData.mem lctxPtr ⋆ F)) mRest)
      (fun _ hT => LkDecodeTcStateData.mem_base hT))
  have hp24 : LkDecodePreservesOn st2 st4 (bagAdd indTc2.bag rts2)
      (fun q => q = envRaw ∨ q = indSt) :=
    ⟨fun q v hq hd => hp34.1 q v (by dsimp only [bagAdd] at *; omega) (hp23.1 q v hq hd),
     fun q sz tk hk hl => by
       have hqNe : q ≠ tc := by rcases hk with rfl | rfl; exact hEnvNeTc; exact hStNeTc
       have hK3 : q = tc ∨ q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
           ∀ mF, Fdest mF → q ∈ mF := by
         rcases hk with rfl | rfl
         · exact Or.inr (Or.inl rfl)
         · exact Or.inr (Or.inr (Or.inl rfl))
       exact hp34.2 q sz tk hqNe (hp23.2 q sz tk hK3 hl)⟩
  have hEnv4 : EnvInv st4 envRaw envData := hc.envInv_pres hEnv2
    (fun _ hq => by dsimp only [rts2, outRts, bagAdd]; omega) (Or.inl rfl) hp24
  have hTc4 : TcInv st4 indSt envRaw indTc2 := hc.tcInv_pres hTc2
    (fun _ hq => by dsimp only [bagAdd]; omega) (Or.inr rfl) hp24
  have hp04 : LkDecodePreservesOn st0 st4 outRts Keep :=
    ⟨fun q v hq hd => hp34.1 q v (by dsimp only [rts2, bagAdd]; omega)
      (hp23.1 q v (by dsimp only [rts2, bagAdd]; omega) (hp02.1 q v hq hd)),
     fun q sz tk hK hl => hp34.2 q sz tk (hFresh0 q sz tk hK hl)
      (hp23.2 q sz tk (hSubK3 q hK) (hp02.2 q sz tk hK hl))⟩
  have hm4' : (lkDecodeModel.inv rt st4 (bagAdd outBag (bagAdd (bagAdd ex3 ex2)
      (bagAdd envData.bag (bagAdd indTc2.bag (bagAdd (lctxData.bag lctxPtr) restRoots))))) ⋆
      (envData.mem st4 envRaw ⋆ indTc2.mem st4 indSt rt pool envRaw ⋆
       lkSfCtxMem indCtx indSt pH pM pF lastErr2 pad ⋆ lctxData.mem lctxPtr ⋆ F)) m4 :=
    sep_mono_r (Q := Eq mRest) (fun _ h => h ▸ hRest4) hm4
  exact hQ st4 (bagAdd ex3 ex2) m4 hp04 hEnv4 hTc4 (by fperm hm4')

private theorem lkSfIndPostU64_safe_i
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {tcObjMem : DecodeSt → BitVec 64 → Bag → Mem 64 → Prop}
    {rt pool envRaw indSt indCtx pH pM pF : BitVec 64}
    {KeepRawOuter : BitVec 64 → Prop}
    {S_clr : Spec [i64] []} {S_tcInit : Spec [i64, i64, i32, i64, i64, i64] []}
    {S_tcDest : Spec [i64] []}
    {S_w S_i S_et : Spec [i64, i64] [i64]} {S_es S_ch : Spec [i64, i64, i64] [i64]}
    {S_de : Spec [i64, i64, i64] [i32]}
    (hc : SfTcCoreMemSafe EnvInv TcInv tcObjMem rt pool envRaw indSt indCtx pH pM pF KeepRawOuter
      S_clr S_tcInit S_tcDest S_w S_i S_et S_es S_ch S_de)
    {st0 st2 : DecodeSt} {envData : LkDecodeEnvData} {indTc2 : LkDecodeTcStateData}
    {tc lctxPtr r : BitVec 64} {tokT : Nat} {lctxData : LkDecodeLctxData}
    {lastErr pad : BitVec 32} {ex2 tcBag2 restRoots : Bag}
    {F : Mem 64 → Prop} {m2 : Mem 64} {Q : Post [i64]}
    (htcNe : tc ≠ 0#64) (hTcLive2 : lkDecodeModel.rawLive st2 tc 120 tokT)
    (hFresh0 : ∀ q sz tk,
      (q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨ ∀ mF, F mF → q ∈ mF) →
      lkDecodeModel.rawLive st0 q sz tk → q ≠ tc)
    (hp02 : LkDecodePreservesOn st0 st2
      (bagAdd envData.bag (bagAdd (lctxData.bag lctxPtr) restRoots))
      (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨ ∀ mF, F mF → q ∈ mF))
    (hEnv2 : EnvInv st2 envRaw envData) (hTc2 : TcInv st2 indSt envRaw indTc2)
    (hm2 : (lkDecodeModel.inv rt st2 (bagAdd (bagOfOpt r) (bagAdd ex2 (bagAdd tcBag2
        (bagAdd envData.bag (bagAdd indTc2.bag (bagAdd (lctxData.bag lctxPtr) restRoots)))))) ⋆
      envData.mem st2 envRaw ⋆ indTc2.mem st2 indSt rt pool envRaw ⋆
      tcObjMem st2 tc tcBag2 ⋆ lkDecodeModel.rawSlack tc 120 tokT ⋆
      lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ lctxData.mem lctxPtr ⋆ F) m2)
    (hQ : ∀ (st' : DecodeSt) (ex' : Bag) (lastErr' : BitVec 32) (m' : Mem 64),
      LkDecodePreservesOn st0 st' (bagAdd envData.bag (bagAdd (lctxData.bag lctxPtr) restRoots))
        (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
          ∀ mF, F mF → q ∈ mF) →
      EnvInv st' envRaw envData → TcInv st' indSt envRaw indTc2 →
      (lkDecodeModel.inv rt st' (bagAdd (bagOfOpt r) (bagAdd ex' (bagAdd envData.bag
          (bagAdd indTc2.bag (bagAdd (lctxData.bag lctxPtr) restRoots))))) ⋆
        envData.mem st' envRaw ⋆ indTc2.mem st' indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr' pad ⋆ lctxData.mem lctxPtr ⋆ F) m' →
      Q (r, ()) m') :
    lkSfIndPostU64Spec (lkSfFreeTcSpec S_tcDest c0MheapFreeSpec) indCtx tc r m2 Q := by
  have hTeCell : ∃ (te : BitVec 32) (R1 : Mem 64 → Prop),
      (cell (t := i32) (tc + 72#64) te ⋆ R1) m2 := by
    have h1 := sep_mono (P := tcObjMem st2 tc tcBag2)
      (P' := fun mx => ∃ te R2, (cell (t := i32) (tc + 72#64) te ⋆ R2) mx)
      (fun _ h => let ⟨te, _, R2, _, hT⟩ := hc.tcObjMem_fields h; ⟨te, R2, hT⟩)
      (by fperm hm2 : (tcObjMem st2 tc tcBag2 ⋆ _) m2)
    obtain ⟨te, h2⟩ := sep_ex_l.mp h1
    obtain ⟨R2, h3⟩ := sep_ex_l.mp h2
    exact ⟨te, _, by fperm h3⟩
  obtain ⟨te, R1, hmTe⟩ := hTeCell
  refine ⟨te, R1, hmTe, ?_⟩
  by_cases hte : te ≠ 0#32
  · rw [ite_eq_left hte]
    refine ⟨lastErr, _, by unfold lkSfCtxMem at hm2; fperm hm2, ?_⟩
    by_cases hcond : lkSfTcErrToAdErr te = 15#32 ∨ lastErr = 0#32
    · rw [ite_eq_left hcond]; intro m3 hm3
      exact lkSfFreeTc_post_i hc htcNe hTcLive2 hFresh0 hp02 hEnv2 hTc2
        (by unfold lkSfCtxMem; fperm hm3) fun st' ex' m' hp' hE' hT' hm' =>
        hQ st' ex' (lkSfTcErrToAdErr te) m' hp' hE' hT' hm'
    · rw [ite_eq_right hcond]
      exact lkSfFreeTc_post_i hc htcNe hTcLive2 hFresh0 hp02 hEnv2 hTc2 hm2
        fun st' ex' m' hp' hE' hT' hm' => hQ st' ex' lastErr m' hp' hE' hT' hm'
  · rw [ite_eq_right hte]
    exact lkSfFreeTc_post_i hc htcNe hTcLive2 hFresh0 hp02 hEnv2 hTc2 hm2
      fun st' ex' m' hp' hE' hT' hm' => hQ st' ex' lastErr m' hp' hE' hT' hm'

/-- **Real Compiled 6-Wrapper Discharge (`sfIndCbMemSafe_of_compiled_wrappers`)**:
proves ALL 6 real compiled C0 `LkIndTcOps` callback specs from `SingleFile/Wp.lean`
(`lk_sf_ind_{whnf,infer,check,ensure_sort,ensure_type,is_def_eq}`, backed by `lk_sf_alloc_tc`,
`lk_sf_free_tc`, `lk_sf_sync_ctx_env`, and `lk_sf_tc_err_to_ad_err`) satisfy `SfIndCbMemSafe`
directly from `SfTcCoreMemSafe` — covering EVERY OOM, cache-clear, `lctx->head` inc, error-mapping,
and teardown path with ZERO semantic CIC typing! -/
theorem sfIndCbMemSafe_of_compiled_wrappers
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {tcObjMem : DecodeSt → BitVec 64 → Bag → Mem 64 → Prop}
    {rt pool envRaw indSt indCtx pH pM pF : BitVec 64}
    {KeepRawOuter : BitVec 64 → Prop}
    {S_clr : Spec [i64] []} {S_tcInit : Spec [i64, i64, i32, i64, i64, i64] []}
    {S_tcDest : Spec [i64] []}
    {S_w S_i S_et : Spec [i64, i64] [i64]} {S_es S_ch : Spec [i64, i64, i64] [i64]}
    {S_de : Spec [i64, i64, i64] [i32]}
    (hc : SfTcCoreMemSafe EnvInv TcInv tcObjMem rt pool envRaw indSt indCtx pH pM pF KeepRawOuter
      S_clr S_tcInit S_tcDest S_w S_i S_et S_es S_ch S_de) :
    let S_alloc := lkSfAllocTcSpec (lkSfSyncCtxEnvSpec S_clr) c0MheapMallocSpec S_tcInit
    let S_free := lkSfFreeTcSpec S_tcDest c0MheapFreeSpec
    SfIndCbMemSafe EnvInv TcInv rt pool envRaw indSt indCtx pH pM pF KeepRawOuter
      (lkSfIndUnarySpec S_alloc S_w S_free)
      (lkSfIndUnarySpec S_alloc S_i S_free)
      (lkSfIndEnsureSortSpec S_alloc S_es S_free)
      (lkSfIndUnarySpec S_alloc S_et S_free)
      (lkSfIndCheckSpec S_alloc S_ch S_free)
      (lkSfIndIsDefEqSpec S_alloc S_de S_free) := by
  let S_alloc := lkSfAllocTcSpec (lkSfSyncCtxEnvSpec S_clr) c0MheapMallocSpec S_tcInit
  let S_free := lkSfFreeTcSpec S_tcDest c0MheapFreeSpec
  have hAlM : SpecMono S_alloc :=
    lkSfAllocTcSpec_mono (lkSfSyncCtxEnvSpec_mono hc.clr_mono) c0MheapMallocSpec_mono_d2
      hc.tcInit_mono
  have hFrM : SpecMono S_free := lkSfFreeTcSpec_mono hc.tcDest_mono c0MheapFreeSpec_mono_d2
  have hOomU64 : ∀ {envData : LkDecodeEnvData} {indTc' : LkDecodeTcStateData}
      {lctxPtr : BitVec 64} {lctxData : LkDecodeLctxData} {lastErr pad : BitVec 32}
      {st' : DecodeSt} {ex' restRoots : Bag} {F : Mem 64 → Prop} {m' : Mem 64} {Q : Post [i64]},
      (∀ m2, (lkDecodeModel.inv rt st' (bagAdd (bagOfOpt 0#64) (bagAdd ex' (bagAdd envData.bag
          (bagAdd indTc'.bag (bagAdd (lctxData.bag lctxPtr) restRoots))))) ⋆
        envData.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF 15#32 pad ⋆ lctxData.mem lctxPtr ⋆ F) m2 →
        Q (0#64, ()) m2) →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData.bag
          (bagAdd indTc'.bag (bagAdd (lctxData.bag lctxPtr) restRoots)))) ⋆
        envData.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ lctxData.mem lctxPtr ⋆ F) m' →
      (if indCtx = 0#64 then Q (0#64, ()) m'
       else ∃ (old : BitVec 32) (R : Mem 64 → Prop),
         (cell (t := i32) (indCtx + 32#64) old ⋆ R) m' ∧
         ∀ m2, (cell (t := i32) (indCtx + 32#64) 15#32 ⋆ R) m2 → Q (0#64, ()) m2) := by
    intro envData indTc' lctxPtr lctxData lastErr pad st' ex' restRoots F m' Q hQ hm'
    rw [ite_eq_right hc.indCtx_ne]
    refine ⟨lastErr, _, by unfold lkSfCtxMem at hm'; fperm hm', fun m2 hm2 => ?_⟩
    exact hQ m2
      (by simp only [bagOfOpt, ↓reduceIte, bagAdd_empty_left]; unfold lkSfCtxMem; fperm hm2)
  have hStepU64 : ∀ {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
      {lctxPtr : BitVec 64} {lctxData : LkDecodeLctxData} {safety lastErr pad : BitVec 32}
      {restRoots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
      (Op : BitVec 64 → Mem 64 → Post [i64] → Prop),
      EnvInv st envRaw envData → TcInv st indSt envRaw indTc →
      (lkDecodeModel.inv rt st
          (bagAdd envData.bag (bagAdd indTc.bag (bagAdd (lctxData.bag lctxPtr) restRoots))) ⋆
        envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ lctxData.mem lctxPtr ⋆ F) m →
      (∀ (tc : BitVec 64) (st1 : DecodeSt) (tcBag1 rest1 : Bag) (indTc1 : LkDecodeTcStateData)
          (F1 : Mem 64 → Prop) (m1 : Mem 64) (K : Post [i64]),
        tc ≠ 0#64 →
        LkDecodePreservesOn st st1 (bagAdd envData.bag (bagAdd (lctxData.bag lctxPtr) restRoots))
          (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
            ∀ mF, F mF → q ∈ mF) →
        (∀ q, 0 < restRoots q → 0 < rest1 q) →
        EnvInv st1 envRaw envData → TcInv st1 indSt envRaw indTc1 →
        (lkDecodeModel.inv rt st1 (bagAdd tcBag1 (bagAdd envData.bag (bagAdd indTc1.bag rest1))) ⋆
          envData.mem st1 envRaw ⋆ indTc1.mem st1 indSt rt pool envRaw ⋆
          tcObjMem st1 tc tcBag1 ⋆ F1) m1 →
        (∀ (r : BitVec 64) (st2 : DecodeSt) (ex2 tcBag2 : Bag) (indTc2 : LkDecodeTcStateData)
            (m2 : Mem 64),
          LkDecodePreservesOn st1 st2 (bagAdd envData.bag rest1)
            (fun q => q = tc ∨ q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
              ∀ mF, F1 mF → q ∈ mF) →
          EnvInv st2 envRaw envData → TcInv st2 indSt envRaw indTc2 →
          (lkDecodeModel.inv rt st2 (bagAdd (bagOfOpt r) (bagAdd ex2 (bagAdd tcBag2
              (bagAdd envData.bag (bagAdd indTc2.bag rest1))))) ⋆
            envData.mem st2 envRaw ⋆ indTc2.mem st2 indSt rt pool envRaw ⋆
            tcObjMem st2 tc tcBag2 ⋆ F1) m2 → K (r, ()) m2) →
        Op tc m1 K) →
      (∀ (r : BitVec 64) (st' : DecodeSt) (ex' : Bag) (indTc' : LkDecodeTcStateData)
          (lastErr' : BitVec 32) (m' : Mem 64),
        LkDecodePreservesOn st st' (bagAdd envData.bag (bagAdd (lctxData.bag lctxPtr) restRoots))
          (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
            ∀ mF, F mF → q ∈ mF) →
        EnvInv st' envRaw envData → TcInv st' indSt envRaw indTc' →
        (lkDecodeModel.inv rt st'
            (bagAdd (bagOfOpt r) (bagAdd ex' (bagAdd envData.bag
              (bagAdd indTc'.bag (bagAdd (lctxData.bag lctxPtr) restRoots))))) ⋆
          envData.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
          lkSfCtxMem indCtx indSt pH pM pF lastErr' pad ⋆ lctxData.mem lctxPtr ⋆ F) m' →
        Q (r, ()) m') →
      lkCps S_alloc (indCtx, envRaw, lctxPtr, safety, ()) (fun (tc, ()) m1 =>
        if tc = 0#64 then
          if indCtx = 0#64 then Q (0#64, ()) m1
          else ∃ (old : BitVec 32) (R : Mem 64 → Prop),
            (cell (t := i32) (indCtx + 32#64) old ⋆ R) m1 ∧
            ∀ m2, (cell (t := i32) (indCtx + 32#64) 15#32 ⋆ R) m2 → Q (0#64, ()) m2
        else Op tc m1 (fun (r, ()) m2 => lkSfIndPostU64Spec S_free indCtx tc r m2 Q)) m := by
    intro st envData indTc lctxPtr lctxData safety lastErr pad restRoots F m Q Op hEnv hTc hm hOp hQ
    dsimp only [S_alloc, S_free, lkCps]
    refine lkSfAllocFree_bracket_i hc hEnv hTc hm
      (fun st' ex' indTc' m' hp' hE' hT' hm' => by
        rw [ite_eq_left rfl]
        exact hOomU64 (fun m2 hm2 => hQ 0#64 st' ex' indTc' 15#32 m2 hp' hE' hT' hm2) hm')
      (fun tc tokT st1 ex1 tcBag1 indTc1 m1 htcNe hTcLive1 hFresh0 hp01 hEnv1 hTc1 hm1 => by
        rw [ite_eq_right htcNe]
        let F1 := lkDecodeModel.rawSlack tc 120 tokT ⋆
          lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ lctxData.mem lctxPtr ⋆ F
        let rest1 := bagAdd ex1 (bagAdd (lctxData.bag lctxPtr) restRoots)
        refine hOp tc st1 tcBag1 rest1 indTc1 F1 m1 _ htcNe hp01
          (fun _ hq => by dsimp only [rest1, bagAdd]; omega) hEnv1 hTc1
          (by dsimp only [F1, rest1]; fperm hm1)
          fun r st2 ex2 tcBag2 indTc2 m2 hp12 hEnv2 hTc2 hm2 => ?_
        have hSubK : ∀ q,
            (q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨ ∀ mF, F mF → q ∈ mF) →
            (q = tc ∨ q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
             ∀ mF, F1 mF → q ∈ mF) := fun q hK => by
          rcases hK with rfl | rfl | rfl | hO | hF
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hO))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mF hmF =>
              sep_mem_of_left (by
                dsimp only [F1] at hmF
                fperm hmF : (F ⋆ (lkDecodeModel.rawSlack tc 120 tokT ⋆
                  lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ lctxData.mem lctxPtr)) mF) hF))))
        have hp02 : LkDecodePreservesOn st st2
            (bagAdd envData.bag (bagAdd (lctxData.bag lctxPtr) restRoots))
            (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
              ∀ mF, F mF → q ∈ mF) :=
          hp01.trans (hp12.mono (fun _ hq => by dsimp only [rest1, bagAdd] at *; omega) hSubK)
        have hBag2 : bagAdd (bagOfOpt r) (bagAdd ex2 (bagAdd tcBag2
            (bagAdd envData.bag (bagAdd indTc2.bag rest1)))) =
            bagAdd (bagOfOpt r) (bagAdd (bagAdd ex2 ex1) (bagAdd tcBag2
              (bagAdd envData.bag (bagAdd indTc2.bag
                (bagAdd (lctxData.bag lctxPtr) restRoots))))) := by
          funext q; dsimp only [rest1, bagAdd]; omega
        rw [hBag2] at hm2
        exact lkSfIndPostU64_safe_i hc htcNe (hp12.2 tc 120 tokT (Or.inl rfl) hTcLive1)
          hFresh0 hp02 hEnv2 hTc2 (by dsimp only [F1] at hm2; fperm hm2)
          fun st' ex' lastErr' m' hp' hE' hT' hm' =>
            hQ r st' ex' indTc2 lastErr' m' hp' hE' hT' hm')
  refine ⟨lkSfIndUnarySpec_mono_i hAlM hc.whnf_mono hFrM,
    lkSfIndUnarySpec_mono_i hAlM hc.infer_mono hFrM,
    lkSfIndCheckSpec_mono_i hAlM hc.check_mono hFrM,
    lkSfIndEnsureSortSpec_mono_i hAlM hc.ensureSort_mono hFrM,
    lkSfIndUnarySpec_mono_i hAlM hc.ensureType_mono hFrM,
    lkSfIndIsDefEqSpec_mono_i hAlM hc.isDefEq_mono hFrM,
    fun hE hT hEx hExR hm hQ =>
      hStepU64 (fun tc m1 K => S_w (tc, _, ()) m1 K (fun _ _ _ _ => False)) hE hT hm
        (fun tc _ _ _ _ _ _ _ htc hp01 hSub hE1 hT1 hm1 hK =>
          hc.whnfCore_safe htc hE1 hT1
            (hp01.1 _ (.expr _) (by dsimp only [bagAdd]; omega) ⟨liveExprIn_ne_zero_i hEx, hEx⟩).2
            (hSub _ hExR) hm1 hK) hQ,
    fun hE hT hEx hExR hm hQ =>
      hStepU64 (fun tc m1 K => S_i (tc, _, ()) m1 K (fun _ _ _ _ => False)) hE hT hm
        (fun tc _ _ _ _ _ _ _ htc hp01 hSub hE1 hT1 hm1 hK =>
          hc.inferCore_safe htc hE1 hT1
            (hp01.1 _ (.expr _) (by dsimp only [bagAdd]; omega) ⟨liveExprIn_ne_zero_i hEx, hEx⟩).2
            (hSub _ hExR) hm1 hK) hQ,
    fun hE hT hEx hExR hLp hLpR hm hQ =>
      hStepU64 (fun tc m1 K => S_ch (tc, _, _, ()) m1 K (fun _ _ _ _ => False)) hE hT hm
        (fun tc _ _ _ _ _ _ _ htc hp01 hSub hE1 hT1 hm1 hK =>
          hc.checkCore_safe htc hE1 hT1
            (hp01.1 _ (.expr _) (by dsimp only [bagAdd]; omega) ⟨liveExprIn_ne_zero_i hEx, hEx⟩).2
            (hSub _ hExR)
            (hp01.1 _ (.nameList _) (by dsimp only [bagAdd]; omega)
              ⟨liveLpsIn_ne_zero_i hLp, hLp⟩).2
            (hSub _ hLpR) hm1 hK) hQ,
    fun hE hT hEx hExR hm hQ =>
      hStepU64 (fun tc m1 K => S_es (tc, _, _, ()) m1 K (fun _ _ _ _ => False)) hE hT hm
        (fun tc _ _ _ _ _ _ _ htc hp01 hSub hE1 hT1 hm1 hK =>
          hc.ensureSortCore_safe htc hE1 hT1
            (hp01.1 _ (.expr _) (by dsimp only [bagAdd]; omega) ⟨liveExprIn_ne_zero_i hEx, hEx⟩).2
            (hSub _ hExR) hm1 hK) hQ,
    fun hE hT hEx hExR hm hQ =>
      hStepU64 (fun tc m1 K => S_et (tc, _, ()) m1 K (fun _ _ _ _ => False)) hE hT hm
        (fun tc _ _ _ _ _ _ _ htc hp01 hSub hE1 hT1 hm1 hK =>
          hc.ensureTypeCore_safe htc hE1 hT1
            (hp01.1 _ (.expr _) (by dsimp only [bagAdd]; omega) ⟨liveExprIn_ne_zero_i hEx, hEx⟩).2
            (hSub _ hExR) hm1 hK) hQ,
    ?_⟩
  intro st envData indTc lctxPtr a b ea eb lctxData safety lastErr pad restRoots F m Q
    hEnv hTc hEa hEaR hEb hEbR hm hQ
  dsimp only [lkSfIndIsDefEqSpec, S_alloc, S_free, lkCps]
  refine lkSfAllocFree_bracket_i hc hEnv hTc hm
    (fun st' ex' indTc' m' hp' hE' hT' hm' => by
      rw [ite_eq_left rfl, ite_eq_right hc.indCtx_ne]
      refine ⟨lastErr, _, by unfold lkSfCtxMem at hm'; fperm hm', fun m2 hm2 => ?_⟩
      exact hQ 2#32 st' ex' indTc' 15#32 m2 hp' hE' hT' (by unfold lkSfCtxMem; fperm hm2))
    (fun tc tokT st1 ex1 tcBag1 indTc1 m1 htcNe hTcLive1 hFresh0 hp01 hEnv1 hTc1 hm1 => by
      rw [ite_eq_right htcNe]
      let F1 := lkDecodeModel.rawSlack tc 120 tokT ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ lctxData.mem lctxPtr ⋆ F
      let rest1 := bagAdd ex1 (bagAdd (lctxData.bag lctxPtr) restRoots)
      have hEa1 : LiveExprIn st1.1 a ea :=
        (hp01.1 a (.expr ea) (by dsimp only [bagAdd]; omega) ⟨liveExprIn_ne_zero_i hEa, hEa⟩).2
      have hEb1 : LiveExprIn st1.1 b eb :=
        (hp01.1 b (.expr eb) (by dsimp only [bagAdd]; omega) ⟨liveExprIn_ne_zero_i hEb, hEb⟩).2
      refine hc.isDefEqCore_safe (rest := rest1) (F := F1) htcNe hEnv1 hTc1 hEa1
        (by dsimp only [rest1, bagAdd]; omega) hEb1 (by dsimp only [rest1, bagAdd]; omega)
        (by dsimp only [F1, rest1]; fperm hm1)
        fun r st2 ex2 tcBag2 indTc2 m2 hp12 hEnv2 hTc2 hm2 => ?_
      have hSubK : ∀ q,
          (q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨ ∀ mF, F mF → q ∈ mF) →
          (q = tc ∨ q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
           ∀ mF, F1 mF → q ∈ mF) := fun q hK => by
        rcases hK with rfl | rfl | rfl | hO | hF
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hO))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mF hmF =>
            sep_mem_of_left (by
              dsimp only [F1] at hmF
              fperm hmF : (F ⋆ (lkDecodeModel.rawSlack tc 120 tokT ⋆
                lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ lctxData.mem lctxPtr)) mF) hF))))
      have hp02 : LkDecodePreservesOn st st2
          (bagAdd envData.bag (bagAdd (lctxData.bag lctxPtr) restRoots))
          (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
            ∀ mF, F mF → q ∈ mF) :=
        hp01.trans (hp12.mono (fun _ hq => by dsimp only [rest1, bagAdd] at *; omega) hSubK)
      have hBag2 : bagAdd ex2 (bagAdd tcBag2 (bagAdd envData.bag (bagAdd indTc2.bag rest1))) =
          bagAdd bagEmpty (bagAdd (bagAdd ex2 ex1) (bagAdd tcBag2
            (bagAdd envData.bag (bagAdd indTc2.bag
              (bagAdd (lctxData.bag lctxPtr) restRoots))))) := by
        funext q; dsimp only [rest1, bagAdd, bagEmpty]; omega
      rw [hBag2] at hm2
      have hTeCell : ∃ (te : BitVec 32) (R1 : Mem 64 → Prop),
          (cell (t := i32) (tc + 72#64) te ⋆ R1) m2 := by
        have h1 := sep_mono (P := tcObjMem st2 tc tcBag2)
          (P' := fun mx => ∃ te R2, (cell (t := i32) (tc + 72#64) te ⋆ R2) mx)
          (fun _ h => let ⟨te, _, R2, _, hT⟩ := hc.tcObjMem_fields h; ⟨te, R2, hT⟩)
          (by fperm hm2 : (tcObjMem st2 tc tcBag2 ⋆ _) m2)
        obtain ⟨te, h2⟩ := sep_ex_l.mp h1
        obtain ⟨R2, h3⟩ := sep_ex_l.mp h2
        exact ⟨te, _, by fperm h3⟩
      obtain ⟨te, R1, hmTe⟩ := hTeCell
      have hTcLive2 := hp12.2 tc 120 tokT (Or.inl rfl) hTcLive1
      refine ⟨te, R1, hmTe, ?_⟩
      by_cases hte : te ≠ 0#32
      · rw [ite_eq_left hte]
        refine ⟨lastErr, _, by dsimp only [F1] at hm2; unfold lkSfCtxMem at hm2; fperm hm2, ?_⟩
        by_cases hcond : lkSfTcErrToAdErr te = 15#32 ∨ lastErr = 0#32
        · rw [ite_eq_left hcond]; intro m3 hm3
          exact lkSfFreeTc_post_i hc htcNe hTcLive2 hFresh0 hp02 hEnv2 hTc2
            (by unfold lkSfCtxMem; fperm hm3) fun st' ex' m' hp' hE' hT' hm' =>
            hQ r st' ex' indTc2 (lkSfTcErrToAdErr te) m' hp' hE' hT'
              (by rw [bagAdd_empty_left] at hm'; exact hm')
        · rw [ite_eq_right hcond]
          exact lkSfFreeTc_post_i hc htcNe hTcLive2 hFresh0 hp02 hEnv2 hTc2
            (by dsimp only [F1] at hm2; fperm hm2) fun st' ex' m' hp' hE' hT' hm' =>
            hQ r st' ex' indTc2 lastErr m' hp' hE' hT' (by rw [bagAdd_empty_left] at hm'; exact hm')
      · rw [ite_eq_right hte]
        exact lkSfFreeTc_post_i hc htcNe hTcLive2 hFresh0 hp02 hEnv2 hTc2
          (by dsimp only [F1] at hm2; fperm hm2) fun st' ex' m' hp' hE' hT' hm' =>
          hQ r st' ex' indTc2 lastErr m' hp' hE' hT' (by rw [bagAdd_empty_left] at hm'; exact hm'))

/-! ## 4. Real Compiled `sfCanonΓ3aPre` Lifters (Error Helpers & All 6 `lk_sf_ind_*` Callbacks) -/

/-- Lift full `lk_sf_tc_err_to_ad_err` (`lkSfTcErrToAdErrSpec` for ALL `tcErr : BitVec 32`) into
`sfCanonΓ3aPre`. -/
theorem sfCanonΓ3aPre_has_tc_err_to_ad_err_full {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} (modeV : Bool) (ro : RoState) :
    (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_tc_err_to_ad_err" lkSfTcErrToAdErrSpec := by
  unfold sfCanonΓ3aPre
  change (foldFnEnv ro sfBotCodeSpec _ ([] ++ lk_sf_tc_err_to_ad_err ::
    [lk_sf_ind_err_to_ad_err, lk_sf_resolve_ind_err, lk_sf_sync_ctx_env, lk_sf_alloc_tc,
     lk_sf_free_tc, lk_sf_ind_whnf, lk_sf_ind_infer, lk_sf_ind_check, lk_sf_ind_ensure_sort,
     lk_sf_ind_ensure_type, lk_sf_ind_is_def_eq])).Has
    "lk_sf_tc_err_to_ad_err" lkSfTcErrToAdErrSpec
  exact foldFnEnv_has_of_funcWp_split (by unfold sfCanonΓ2; exact extendSemEnv_xFree _ _ _)
    (by decide) (fun xs m Q h => lk_sf_tc_err_to_ad_err_wp _ xs m Q _ h) (fun _ _ _ _ _ h => h)

/-- Lift `lk_sf_ind_err_to_ad_err` (`lkSfIndErrToAdErrSpec`) into `sfCanonΓ3aPre`. -/
theorem sfCanonΓ3aPre_has_ind_err_to_ad_err {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} (modeV : Bool) (ro : RoState) :
    (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_ind_err_to_ad_err" lkSfIndErrToAdErrSpec := by
  unfold sfCanonΓ3aPre
  change (foldFnEnv ro sfBotCodeSpec _ ([lk_sf_tc_err_to_ad_err] ++ lk_sf_ind_err_to_ad_err ::
    [lk_sf_resolve_ind_err, lk_sf_sync_ctx_env, lk_sf_alloc_tc, lk_sf_free_tc, lk_sf_ind_whnf,
     lk_sf_ind_infer, lk_sf_ind_check, lk_sf_ind_ensure_sort, lk_sf_ind_ensure_type,
     lk_sf_ind_is_def_eq])).Has "lk_sf_ind_err_to_ad_err" lkSfIndErrToAdErrSpec
  exact foldFnEnv_has_of_funcWp_split (by unfold sfCanonΓ2; exact extendSemEnv_xFree _ _ _)
    (by decide) (fun xs m Q h => lk_sf_ind_err_to_ad_err_wp _ xs m Q _ h) (fun _ _ _ _ _ h => h)

/-- Lift `lk_sf_resolve_ind_err` (`lkSfResolveIndErrSpec`) into `sfCanonΓ3aPre`! -/
theorem sfCanonΓ3aPre_has_resolve_ind_err {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} (modeV : Bool) (ro : RoState) :
    (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_resolve_ind_err" lkSfResolveIndErrSpec := by
  have hxb : EnvXFree (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
    unfold sfCanonΓ2; exact extendSemEnv_xFree _ _ _
  have hMap : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      [lk_sf_tc_err_to_ad_err, lk_sf_ind_err_to_ad_err]).Has
      "lk_sf_ind_err_to_ad_err" lkSfIndErrToAdErrSpec := by
    change (foldFnEnv ro sfBotCodeSpec _
      ([lk_sf_tc_err_to_ad_err] ++ lk_sf_ind_err_to_ad_err :: [])).Has _ _
    exact foldFnEnv_has_of_funcWp_split hxb (by decide)
      (fun xs m Q h => lk_sf_ind_err_to_ad_err_wp _ xs m Q _ h) (fun _ _ _ _ _ h => h)
  unfold sfCanonΓ3aPre
  change (foldFnEnv ro sfBotCodeSpec _
    ([lk_sf_tc_err_to_ad_err, lk_sf_ind_err_to_ad_err] ++ lk_sf_resolve_ind_err ::
     [lk_sf_sync_ctx_env, lk_sf_alloc_tc, lk_sf_free_tc, lk_sf_ind_whnf, lk_sf_ind_infer,
      lk_sf_ind_check, lk_sf_ind_ensure_sort, lk_sf_ind_ensure_type, lk_sf_ind_is_def_eq])).Has
    "lk_sf_resolve_ind_err" lkSfResolveIndErrSpec
  exact foldFnEnv_has_of_wpRoInd_split hxb (by decide)
    (fun xs m Q h => lk_sf_resolve_ind_err_wp ro _ _ hMap xs m Q _ h) (fun _ _ _ _ _ h => h)

/-- Lift ALL 6 compiled `lk_sf_ind_*` callbacks directly into `sfCanonΓ3aPre` (and therefore into
`sfIndCodeSpec`) from any `(S_clr, S_tcInit, S_tcDest, S_w, S_i, S_ch, S_es, S_et, S_de)` held in
`sfCanonΓ2` + `sfCanonΓL1`! -/
theorem sfCanonΓ3aPre_has_ind_cbs {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {S_clr : Spec [i64] []} (hClrM : SpecMono S_clr)
    (hClr : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_tc_state_clear_caches" S_clr)
    {S_tcInit : Spec [i64, i64, i32, i64, i64, i64] []} (hInM : SpecMono S_tcInit)
    (hTcInit : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_tc_init" S_tcInit)
    {S_tcDest : Spec [i64] []} (hDsM : SpecMono S_tcDest)
    (hTcDest : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_tc_destroy" S_tcDest)
    {S_w S_i S_et : Spec [i64, i64] [i64]} {S_es S_ch : Spec [i64, i64, i64] [i64]}
    {S_de : Spec [i64, i64, i64] [i32]}
    (hWM : SpecMono S_w) (hIM : SpecMono S_i) (hCM : SpecMono S_ch)
    (hSM : SpecMono S_es) (hTM : SpecMono S_et) (hDM : SpecMono S_de)
    (hW : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has "lk_tc_whnf" S_w)
    (hI : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has "lk_tc_infer" S_i)
    (hC : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has "lk_tc_check" S_ch)
    (hS : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_tc_ensure_sort" S_es)
    (hT : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_tc_ensure_type" S_et)
    (hD : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has "lk_tc_is_def_eq" S_de) :
    let Γ3 := sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
    let S_alloc := lkSfAllocTcSpec (lkSfSyncCtxEnvSpec S_clr) c0MheapMallocSpec S_tcInit
    let S_free := lkSfFreeTcSpec S_tcDest c0MheapFreeSpec
    Γ3.Has "lk_sf_ind_whnf" (lkSfIndUnarySpec S_alloc S_w S_free) ∧
    Γ3.Has "lk_sf_ind_infer" (lkSfIndUnarySpec S_alloc S_i S_free) ∧
    Γ3.Has "lk_sf_ind_check" (lkSfIndCheckSpec S_alloc S_ch S_free) ∧
    Γ3.Has "lk_sf_ind_ensure_sort" (lkSfIndEnsureSortSpec S_alloc S_es S_free) ∧
    Γ3.Has "lk_sf_ind_ensure_type" (lkSfIndUnarySpec S_alloc S_et S_free) ∧
    Γ3.Has "lk_sf_ind_is_def_eq" (lkSfIndIsDefEqSpec S_alloc S_de S_free) := by
  let Γ2 := sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
  have hxb : EnvXFree Γ2 := by dsimp only [Γ2]; unfold sfCanonΓ2; exact extendSemEnv_xFree _ _ _
  have hLift2 : ∀ {pre : List Fn} {g : Sym} {a b : List Ty} {S : Spec a b},
      Γ2.Has g S → g ∉ pre.map Fn.name → (foldFnEnv ro sfBotCodeSpec Γ2 pre).Has g S :=
    fun hg hni xs m Q X hs => by
      rw [foldFnEnv_eq_of_not_mem hni]; exact hxb _ _ _ _ _ _ _ _ (hg _ _ _ _ hs)
  have hLift1 : ∀ {pre : List Fn} {g : Sym} {a b : List Ty} {S : Spec a b},
      (sfCanonΓL1 lkSfRtLiveMod ro).Has g S → g ∉ pre.map Fn.name →
      (foldFnEnv ro sfBotCodeSpec Γ2 pre).Has g S :=
    fun h1 hni => hLift2 (fun xs m Q X hs => sfCanonΓ2_of_L1 deps modeV ro hL1Le _ _ _ _ _ _ _
      (h1 xs m Q X hs)) hni
  let S_sync := lkSfSyncCtxEnvSpec S_clr
  let S_alloc := lkSfAllocTcSpec S_sync c0MheapMallocSpec S_tcInit
  let S_free := lkSfFreeTcSpec S_tcDest c0MheapFreeSpec
  have hSyM : SpecMono S_sync := lkSfSyncCtxEnvSpec_mono hClrM
  have hAlM : SpecMono S_alloc := lkSfAllocTcSpec_mono hSyM c0MheapMallocSpec_mono_d2 hInM
  have hFrM : SpecMono S_free := lkSfFreeTcSpec_mono hDsM c0MheapFreeSpec_mono_d2
  have hErrAt : ∀ (tail : List Fn), "lk_sf_tc_err_to_ad_err" ∉ tail.map Fn.name →
      (foldFnEnv ro sfBotCodeSpec Γ2 (lk_sf_tc_err_to_ad_err :: tail)).Has
        "lk_sf_tc_err_to_ad_err" lkSfTcErrToAdErrSpec := fun tail hni => by
    change (foldFnEnv ro sfBotCodeSpec Γ2 ([] ++ lk_sf_tc_err_to_ad_err :: tail)).Has _ _
    exact foldFnEnv_has_of_funcWp_split hxb hni
      (fun xs m Q h => lk_sf_tc_err_to_ad_err_wp _ xs m Q _ h) (fun _ _ _ _ _ h => h)
  let preSync := [lk_sf_tc_err_to_ad_err, lk_sf_ind_err_to_ad_err, lk_sf_resolve_ind_err]
  have hSync : (foldFnEnv ro sfBotCodeSpec Γ2 (preSync ++ [lk_sf_sync_ctx_env])).Has
      "lk_sf_sync_ctx_env" S_sync :=
    foldFnEnv_has_of_funcWp_split hxb (by decide) (fun xs m Q h =>
      lk_sf_sync_ctx_env_wp _ hClrM (hLift2 hClr (by decide)) xs m Q _ h) (fun _ _ _ _ _ h => h)
  have hAllocAt : ∀ (tail : List Fn), "lk_sf_alloc_tc" ∉ tail.map Fn.name →
      (foldFnEnv ro sfBotCodeSpec Γ2
        ((preSync ++ [lk_sf_sync_ctx_env]) ++ lk_sf_alloc_tc :: tail)).Has
        "lk_sf_alloc_tc" S_alloc := fun tail hni =>
    foldFnEnv_has_of_funcWp_split hxb hni (fun xs m Q h =>
      lk_sf_alloc_tc_wp _ hSyM c0MheapMallocSpec_mono_d2 hInM hSync
        (hLift1 (sfCanonΓL1_has_mheap_malloc ro hndRt) (by decide))
        (hLift2 hTcInit (by decide))
        (hLift1 (sfCanonΓL1_has_inc ro hndRt) (by decide)) xs m Q _ h) (fun _ _ _ _ _ h => h)
  have hFreeAt : ∀ (tail : List Fn), "lk_sf_free_tc" ∉ tail.map Fn.name →
      (foldFnEnv ro sfBotCodeSpec Γ2
        ((preSync ++ [lk_sf_sync_ctx_env, lk_sf_alloc_tc]) ++ lk_sf_free_tc :: tail)).Has
        "lk_sf_free_tc" S_free := fun tail hni =>
    foldFnEnv_has_of_funcWp_split hxb hni (fun xs m Q h =>
      lk_sf_free_tc_wp _ hDsM c0MheapFreeSpec_mono_d2
        (hLift2 hTcDest (by decide))
        (hLift1 (sfCanonΓL1_has_mheap_free ro hndRt) (by decide)) xs m Q _ h)
      (fun _ _ _ _ _ h => h)
  let p0 := [lk_sf_tc_err_to_ad_err, lk_sf_ind_err_to_ad_err, lk_sf_resolve_ind_err,
    lk_sf_sync_ctx_env, lk_sf_alloc_tc, lk_sf_free_tc]
  have hHas3 : ∀ (extra : List Fn),
      "lk_sf_alloc_tc" ∉ extra.map Fn.name → "lk_sf_free_tc" ∉ extra.map Fn.name →
      "lk_sf_tc_err_to_ad_err" ∉ extra.map Fn.name →
      (foldFnEnv ro sfBotCodeSpec Γ2 (p0 ++ extra)).Has "lk_sf_alloc_tc" S_alloc ∧
      (foldFnEnv ro sfBotCodeSpec Γ2 (p0 ++ extra)).Has "lk_sf_free_tc" S_free ∧
      (foldFnEnv ro sfBotCodeSpec Γ2 (p0 ++ extra)).Has
        "lk_sf_tc_err_to_ad_err" lkSfTcErrToAdErrSpec := fun extra h1 h2 h3 => by
    have hAllocP : (foldFnEnv ro sfBotCodeSpec Γ2 (p0 ++ extra)).Has "lk_sf_alloc_tc" S_alloc := by
      have h := hAllocAt (lk_sf_free_tc :: extra) (fun hm => by
        rcases List.mem_cons.mp hm with h | h
        · cases h
        · exact h1 h)
      simpa only [p0, preSync, List.append_assoc, List.cons_append, List.nil_append] using h
    have hFreeP : (foldFnEnv ro sfBotCodeSpec Γ2 (p0 ++ extra)).Has "lk_sf_free_tc" S_free := by
      simpa only [p0, preSync, List.append_assoc, List.cons_append, List.nil_append] using
        hFreeAt extra h2
    have hErrP : (foldFnEnv ro sfBotCodeSpec Γ2 (p0 ++ extra)).Has
        "lk_sf_tc_err_to_ad_err" lkSfTcErrToAdErrSpec := by
      have h := hErrAt ([lk_sf_ind_err_to_ad_err, lk_sf_resolve_ind_err, lk_sf_sync_ctx_env,
          lk_sf_alloc_tc, lk_sf_free_tc] ++ extra) (fun hm => by
        rw [List.map_append] at hm
        rcases List.mem_append.mp hm with h | h
        · exact absurd h (by decide)
        · exact h3 h)
      simpa only [p0, List.cons_append] using h
    exact ⟨hAllocP, hFreeP, hErrP⟩
  have hStep : ∀ (pre post : List Fn) (fn : Fn) {S : Spec fn.as fn.rs},
      lkSfIndHelperSrc_fns = (p0 ++ pre) ++ fn :: post →
      fn.name ∉ post.map Fn.name →
      S.XFree →
      (∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
        Func.wp (foldFnEnv ro sfBotCodeSpec Γ2 (p0 ++ pre)) fn.body xs m Q
          (fun _ _ _ _ => False)) →
      (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has fn.name S :=
    fun pre post fn {_} hEq hni hxf hwp => by
      unfold sfCanonΓ3aPre; rw [hEq]
      exact foldFnEnv_has_of_funcWp_split hxb hni hwp hxf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ⟨ha, hf, he⟩ := hHas3 [] (by decide) (by decide) (by decide)
    exact hStep [] [lk_sf_ind_infer, lk_sf_ind_check, lk_sf_ind_ensure_sort,
      lk_sf_ind_ensure_type, lk_sf_ind_is_def_eq] lk_sf_ind_whnf rfl (by decide)
      (fun _ _ _ _ _ h => h)
      fun xs m Q h => lk_sf_ind_whnf_wp _ hAlM hWM hFrM ha (hLift2 hW (by decide)) he hf xs m Q _ h
  · have ⟨ha, hf, he⟩ := hHas3 [lk_sf_ind_whnf] (by decide) (by decide) (by decide)
    exact hStep [lk_sf_ind_whnf] [lk_sf_ind_check, lk_sf_ind_ensure_sort,
      lk_sf_ind_ensure_type, lk_sf_ind_is_def_eq] lk_sf_ind_infer rfl (by decide)
      (fun _ _ _ _ _ h => h)
      fun xs m Q h => lk_sf_ind_infer_wp _ hAlM hIM hFrM ha (hLift2 hI (by decide)) he hf xs m Q _ h
  · have ⟨ha, hf, he⟩ := hHas3 [lk_sf_ind_whnf, lk_sf_ind_infer] (by decide) (by decide) (by decide)
    exact hStep [lk_sf_ind_whnf, lk_sf_ind_infer] [lk_sf_ind_ensure_sort,
      lk_sf_ind_ensure_type, lk_sf_ind_is_def_eq] lk_sf_ind_check rfl (by decide)
      (fun _ _ _ _ _ h => h)
      fun xs m Q h => lk_sf_ind_check_wp _ hAlM hCM hFrM ha (hLift2 hC (by decide)) he hf xs m Q _ h
  · have ⟨ha, hf, he⟩ := hHas3 [lk_sf_ind_whnf, lk_sf_ind_infer, lk_sf_ind_check]
      (by decide) (by decide) (by decide)
    exact hStep [lk_sf_ind_whnf, lk_sf_ind_infer, lk_sf_ind_check]
      [lk_sf_ind_ensure_type, lk_sf_ind_is_def_eq] lk_sf_ind_ensure_sort rfl (by decide)
      (fun _ _ _ _ _ h => h)
      fun xs m Q h =>
        lk_sf_ind_ensure_sort_wp _ hAlM hSM hFrM ha (hLift2 hS (by decide)) he hf xs m Q _ h
  · have ⟨ha, hf, he⟩ := hHas3 [lk_sf_ind_whnf, lk_sf_ind_infer, lk_sf_ind_check,
      lk_sf_ind_ensure_sort] (by decide) (by decide) (by decide)
    exact hStep [lk_sf_ind_whnf, lk_sf_ind_infer, lk_sf_ind_check, lk_sf_ind_ensure_sort]
      [lk_sf_ind_is_def_eq] lk_sf_ind_ensure_type rfl (by decide)
      (fun _ _ _ _ _ h => h)
      fun xs m Q h =>
        lk_sf_ind_ensure_type_wp _ hAlM hTM hFrM ha (hLift2 hT (by decide)) he hf xs m Q _ h
  · have ⟨ha, hf, he⟩ := hHas3 [lk_sf_ind_whnf, lk_sf_ind_infer, lk_sf_ind_check,
      lk_sf_ind_ensure_sort, lk_sf_ind_ensure_type] (by decide) (by decide) (by decide)
    exact hStep [lk_sf_ind_whnf, lk_sf_ind_infer, lk_sf_ind_check, lk_sf_ind_ensure_sort,
      lk_sf_ind_ensure_type] [] lk_sf_ind_is_def_eq rfl (by decide)
      (fun _ _ _ _ _ h => h)
      fun xs m Q h =>
        lk_sf_ind_is_def_eq_wp _ hAlM hDM hFrM ha (hLift2 hD (by decide)) he hf xs m Q _ h

end

/-! ## 3. Direct `#assert_std3` Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 LkDecodeLctxData
#assert_std3 LkDecodeLctxData.bag
#assert_std3 LkDecodeLctxData.mem
#assert_std3 SfIndCbMemSafe
#assert_std3 SfTcCoreMemSafe
#assert_std3 sfIndCbMemSafe_of_compiled_wrappers
#assert_std3 sfCanonΓ3aPre_has_tc_err_to_ad_err_full
#assert_std3 sfCanonΓ3aPre_has_ind_err_to_ad_err
#assert_std3 sfCanonΓ3aPre_has_resolve_ind_err
#assert_std3 sfCanonΓ3aPre_has_ind_cbs
end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeCb
