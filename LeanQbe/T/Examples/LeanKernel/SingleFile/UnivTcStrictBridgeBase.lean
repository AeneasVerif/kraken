/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgDefEq
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpRc
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 Strict Exact-RC TypeChecker Bridge: Foundation (`SingleFile/UnivTcStrictBridgeBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) foundation for Wave-E5 Worker
`SF-E5-TcStrictBridge` (Track `hTc-A2`), eliminating the 4 root mismatches between `SF-E1`'s
`SfAssemblyInvH` and real compiled C0 proofs in `sfFullCompiledTcEnv Ψ` (`0` `Γrem`, `0` mocks,
`0` `Env.override`!):

1. **Root-Fixed Exact-RC Invariants (`SfStrictTcInvHAt`, `SfStrictTcInvH`, `SfStrictTcInvHLe`,
   `SfStrictTcOwned`, `SfStrictTcLctxInvH`):**
   - Fixes Mismatch 1: carries `LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem` unconditionally.
   - Fixes Mismatch 2: drops obsolete `LkHeapLevelSizeWf` (`lkLevelSize < 2^60`) AND unclosed
     `lkExprAppNumArgs < 2^61` (matching `SfAssemblyCoreBodyAt` / `SfAssemblyInvHExt`).
   - Fixes Mismatch 3: provides BOTH strict `< lkMaxMpzLimbs` (`SfStrictTcInvHAt` /
     `SfStrictTcInvH`, consumed directly by all pre-compiled `sfFullCompiledTcEnv Ψ` specs) AND
     inclusive `≤ lkMaxMpzLimbs` (`SfStrictTcInvHAtLe` / `SfStrictTcInvHLe`, unconditionally
     preserved across `lk_nat_succ` and `lk_reduce_nat_binop` with `0` limb-bound hyps!).
   - Fixes Mismatch 4: tracks exact caller ownership via `SfStrictTcInvHAt` (`R`-indexed) and
     `SfStrictTcOwned` (`rcAddList R owned`, generalizing `SfAssemblyDropOwned`), PLUS exact
     `LkAllStuck` no-op/consuming bridges where `SF-C2` asks for `LkDecDropSafe` /
     `ConsumingStep*H` / `FreshOwnedH`!
2. **Unpack/Repack & `SF-D3` / `SF-E3` / `SF-E4` Bridges:**
   - `sfStrictBodyAt_unpack`, `sfStrictBodyAtLe_unpack`, `sfStrict_repack_leOn`,
     `sfStrict_repack_freshRc`, `sfStrictInvH_frame_sep`, `sfStrictInvH_sep_P`,
     `SfStrictTcInvHAt.to_sfUnifiedInvAt`, `SfStrictTcLctxInvH.to_strictAt`.
3. **General Unconditional `FreshOwnedH` from `LkFreshRcOk` & `LkAllStuck` `ConsumingStep*H`:**
   - **`freshOwnedH_of_lkFreshRcOk`**: for ANY self-contained fresh allocation `LkFreshRcOk H0 H1
     [r]` (`lk_lit_type`, `lk_str_lit_to_ctor`, etc.), proves **`BorrowStepH S H0 H1` AND
     `FreshOwnedH H0 H1 S r`** with **ZERO `LkAllStuck`**!
   - **`consumingStep_of_allStuck_freshCtor`**: under `LkAllStuck H`, proves `ConsumingStep1H`,
     `Consuming2To1H`, and `ConsumingStepListH` for every stealing 1-child and 2-child real C0
     constructor (`lk_level_mk_succ`, `lk_expr_mk_sort`, `lk_lit_mk_nat`, `lk_expr_mk_lit`,
     `lk_expr_mk_const`, `lk_expr_mk_app`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkLocalCtxMem lkNameGenMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs (lkTypeCheckerMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (lkTcEnvVerTag)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
  (lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_objs_mem)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore (sfu_extFramed)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (LkRcInv LkRcAcc rcAdd1 rcFull rcSupp lkInDeg rc_le_add1 rcSupp_sub_add1 rcAdd1_self_pos
   heapReach_mono_root heapReach_of_heapLeOn)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (allocMapUnion LkHeapMpzBoundWf lkRcAcc_drop_oom_safe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase (Consuming2To1H)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase (ConsumingStepListH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase (ConsumingStep1H)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase (LkAlgRcState rcAddList)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase hiding rcAddList
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpScope (LkAllStuck)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcStrictBridgeBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. Root-Fixed Exact-RC Strict TypeChecker Invariants -/

/-- Root-fixed exact-RC TypeChecker body (`LkExtFramed A F` + `SfAssemblyCoreBodyAt`, strict
`< lkMaxMpzLimbs`, live `lkNameGenMem`, `rcUnit dyn.head` + `rcUnit ngPfx`, `dyn.lpP` coverage,
ZERO obsolete `LkHeapLevelSizeWf`, ZERO unclosed `lkExprAppNumArgs < 2^61`!). -/
@[expose] def SfStrictTcBodyAt {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
    (F : Mem 64 → Prop) (Δ : VLCtx) (lps : List LkName) (k : Nat) (m : Mem 64) : Prop :=
  LkExtFramed A F ∧
  SfAssemblyCoreBodyAt cfg Ψ fvSt H R A F Δ lps k m

/-- Inclusive-MPZ (`≤ lkMaxMpzLimbs`) mirror of `SfStrictTcBodyAt` (unconditionally preserved by
`lk_nat_succ` & `lk_reduce_nat_binop` with `0` limb-bound hyps!). -/
@[expose] def SfStrictTcBodyAtLe {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
    (F : Mem 64 → Prop) (Δ : VLCtx) (lps : List LkName) (k : Nat) (m : Mem 64) : Prop :=
  LkExtFramed A F ∧
  SfAssemblyCoreBodyAtLe cfg Ψ fvSt H R A F Δ lps k m

/-- Exact `R`-indexed root-fixed TypeChecker invariant (`SfStrictTcInvHAt`), carrying `Fr :
SfAssemblyFrame` with `LkExtFramed` and optional `Fr.headPin`. -/
@[expose] def SfStrictTcInvHAt {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (Fr : SfAssemblyFrame)
    (Δ : VLCtx) (lps : List LkName) (k : Nat) (m : Mem 64) : Prop :=
  SfStrictTcBodyAt cfg Ψ fvSt H R Fr.tcFr.allocs Fr.tcFr.mem Δ lps k m ∧
  (∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m)

/-- Inclusive-MPZ (`≤ lkMaxMpzLimbs`) exact `R`-indexed invariant (`SfStrictTcInvHAtLe`). -/
@[expose] def SfStrictTcInvHAtLe {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (Fr : SfAssemblyFrame)
    (Δ : VLCtx) (lps : List LkName) (k : Nat) (m : Mem 64) : Prop :=
  SfStrictTcBodyAtLe cfg Ψ fvSt H R Fr.tcFr.allocs Fr.tcFr.mem Δ lps k m ∧
  (∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m)

/-- **Root-Fixed Existential-`R` Strict TypeChecker Invariant (`SfStrictTcInvH`)**:
fixes ALL 4 root mismatches of `SF-E1`'s `SfAssemblyInvH` (`LkExtFramed`, dropped
`LkHeapLevelSizeWf`/`lkExprAppNumArgs < 2^61`, exact `dyn.head` + `ngPfx` + `dyn.lpP` RC
accounting, and `SfStrictTcOwned` / `LkAllStuck` drop/consume bridges!). -/
@[expose] def SfStrictTcInvH {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (H : LkHeapMap) (Fr : SfAssemblyFrame) (Δ : VLCtx) (lps : List LkName)
    (k : Nat) (m : Mem 64) : Prop :=
  ∃ fvSt R, SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m

/-- Inclusive-MPZ (`≤ lkMaxMpzLimbs`) existential-`R` strict invariant (`SfStrictTcInvHLe`). -/
@[expose] def SfStrictTcInvHLe {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (H : LkHeapMap) (Fr : SfAssemblyFrame) (Δ : VLCtx) (lps : List LkName)
    (k : Nat) (m : Mem 64) : Prop :=
  ∃ fvSt R, SfStrictTcInvHAtLe cfg Ψ fvSt H R Fr Δ lps k m

/-- Exact caller-owned root wrapper for `SfStrictTcInvHAt`: pins caller-owned handles `owned`
as `+1` roots in `rcAddList R owned`, generalizing BOTH `SfAssemblyDropOwned` (`owned = [o]`)
and `SfAssemblyCoreOwned` (`owned = [a, b, ...]`)! -/
@[expose] def SfStrictTcOwned {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (H : LkHeapMap) (Fr : SfAssemblyFrame) (Δ : VLCtx) (lps : List LkName)
    (k : Nat) (owned : List (BitVec 64)) (m : Mem 64) : Prop :=
  ∃ fvSt R, SfStrictTcInvHAt cfg Ψ fvSt H (rcAddList R owned) Fr Δ lps k m

/-- `LocalCtx`-enriched `SfStrictTcInvHAt` (`SfStrictTcLctxInvH`): wraps `SfAssemblyLctxCoreH`
(live `lkNameGenMem`, `LkNameGenModel` freshness, `SfFVarStorePrefCoh`, `LkExtFramed`, exact
`LkRcInv`, optional `Fr.headPin`), projecting directly to BOTH `SfStrictTcInvHAt` and
`SfStrictTcInvH`! -/
@[expose] def SfStrictTcLctxInvH {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (fvSt : SfFVarStore) (ng : LkNameGenModel) (H : LkHeapMap) (R : BitVec 64 → Nat)
    (Fr : SfAssemblyFrame) (Δ : VLCtx) (lps : List LkName) (k : Nat) (m : Mem 64) : Prop :=
  SfAssemblyLctxCoreH cfg Ψ fvSt ng H R Fr Δ lps k m

/-! ## 2. Projections, Conversions, & Frame Separation Laws -/

theorem SfStrictTcBodyAt.to_le {InBound bud env oc lkenv v okV cfg Ψ fvSt H R A F Δ lps k m}
    (h : SfStrictTcBodyAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H R A F Δ lps k m) :
    SfStrictTcBodyAtLe cfg Ψ fvSt H R A F Δ lps k m :=
  ⟨h.1, h.2.to_le⟩

theorem SfStrictTcBodyAtLe.to_strict {InBound bud env oc lkenv v okV cfg Ψ fvSt H R A F Δ lps k m}
    (h : SfStrictTcBodyAtLe (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H R A F Δ lps k m)
    (hmpzB : LkHeapMpzBoundWf H) :
    SfStrictTcBodyAt cfg Ψ fvSt H R A F Δ lps k m := by
  rcases h with ⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hLe, hcs, hfl, hcompat, hndV,
    hch, hlp, hrlp, hng, hmem⟩
  exact ⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hLe.to_strict hmpzB, hcs, hfl, hcompat,
    hndV, hch, hlp, hrlp, hng, hmem⟩

theorem SfStrictTcInvHAt.to_le {InBound bud env oc lkenv v okV cfg Ψ fvSt H R Fr Δ lps k m}
    (h : SfStrictTcInvHAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H R Fr Δ lps k m) :
    SfStrictTcInvHAtLe cfg Ψ fvSt H R Fr Δ lps k m :=
  ⟨h.1.to_le, h.2⟩

theorem SfStrictTcInvHAtLe.to_strict {InBound bud env oc lkenv v okV cfg Ψ fvSt H R Fr Δ lps k m}
    (h : SfStrictTcInvHAtLe (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H R Fr Δ lps k m)
    (hmpzB : LkHeapMpzBoundWf H) :
    SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m :=
  ⟨h.1.to_strict hmpzB, h.2⟩

theorem SfStrictTcInvH.to_le {InBound bud env oc lkenv v okV cfg Ψ H Fr Δ lps k m}
    (h : SfStrictTcInvH (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ H Fr Δ lps k m) :
    SfStrictTcInvHLe cfg Ψ H Fr Δ lps k m :=
  let ⟨fvSt, R, hat⟩ := h; ⟨fvSt, R, hat.to_le⟩

theorem SfStrictTcInvHLe.to_strict {InBound bud env oc lkenv v okV cfg Ψ H Fr Δ lps k m}
    (h : SfStrictTcInvHLe (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ H Fr Δ lps k m)
    (hmpzB : LkHeapMpzBoundWf H) :
    SfStrictTcInvH cfg Ψ H Fr Δ lps k m :=
  let ⟨fvSt, R, hat⟩ := h; ⟨fvSt, R, hat.to_strict hmpzB⟩

theorem SfStrictTcInvHAt.to_invH {InBound bud env oc lkenv v okV cfg Ψ fvSt H R Fr Δ lps k m}
    (h : SfStrictTcInvHAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H R Fr Δ lps k m) :
    SfStrictTcInvH cfg Ψ H Fr Δ lps k m :=
  ⟨fvSt, R, h⟩

theorem SfStrictTcInvH.to_extFramed {InBound bud env oc lkenv v okV cfg Ψ H Fr Δ lps k m}
    (h : SfStrictTcInvH (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ H Fr Δ lps k m) :
    LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem :=
  let ⟨_, _, ⟨hFr, _⟩, _⟩ := h; hFr

theorem SfStrictTcInvH.to_assemblyCore {InBound bud env oc lkenv v okV cfg Ψ H Fr Δ lps k m}
    (h : SfStrictTcInvH (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ H Fr Δ lps k m) :
    SfAssemblyInvHCore cfg Ψ H Fr Δ lps k m :=
  let ⟨fvSt, R, ⟨_, hb⟩, hp⟩ := h; ⟨fvSt, R, hb, hp⟩

theorem SfStrictTcInvHLe.to_assemblyCoreLe {InBound bud env oc lkenv v okV cfg Ψ H Fr Δ lps k m}
    (h : SfStrictTcInvHLe (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ H Fr Δ lps k m) :
    SfAssemblyInvHCoreLe cfg Ψ H Fr Δ lps k m :=
  let ⟨fvSt, R, ⟨_, hb⟩, hp⟩ := h; ⟨fvSt, R, hb, hp⟩

theorem SfStrictTcInvH.of_assemblyCore {InBound bud env oc lkenv v okV cfg Ψ H Fr Δ lps k m}
    (hFr : LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem)
    (h : SfAssemblyInvHCore (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ H Fr Δ lps k m) :
    SfStrictTcInvH cfg Ψ H Fr Δ lps k m :=
  let ⟨fvSt, R, hb, hp⟩ := h; ⟨fvSt, R, ⟨hFr, hb⟩, hp⟩

theorem SfStrictTcInvHLe.of_assemblyCoreLe {InBound bud env oc lkenv v okV cfg Ψ H Fr Δ lps k m}
    (hFr : LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem)
    (h : SfAssemblyInvHCoreLe (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ H Fr Δ lps k m) :
    SfStrictTcInvHLe cfg Ψ H Fr Δ lps k m :=
  let ⟨fvSt, R, hb, hp⟩ := h; ⟨fvSt, R, ⟨hFr, hb⟩, hp⟩

theorem SfStrictTcOwned.to_assemblyCoreOwned {InBound bud env oc lkenv v okV cfg Ψ H Fr Δ lps k
    owned m}
    (h : SfStrictTcOwned (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ H Fr Δ lps k owned m) :
    LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem ∧
    UnivTcZeroAlgWhnf.SfAssemblyCoreOwned cfg Ψ H Fr Δ lps k owned m :=
  let ⟨fvSt, R, ⟨hFr, hb⟩, hp⟩ := h; ⟨hFr, fvSt, R, hb, hp⟩

theorem SfStrictTcOwned.to_strict {InBound bud env oc lkenv v okV cfg Ψ H Fr Δ lps k owned m}
    (h : SfStrictTcOwned (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ H Fr Δ lps k owned m) :
    SfStrictTcInvH cfg Ψ H Fr Δ lps k m :=
  let ⟨fvSt, R, hat⟩ := h; ⟨fvSt, rcAddList R owned, hat⟩

theorem SfStrictTcInvHAt.to_liveHeapInv {InBound bud env oc lkenv v okV cfg Ψ fvSt H R Fr Δ lps k m}
    (h : SfStrictTcInvHAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H R Fr Δ lps k m) :
    LkLiveHeapInv cfg.base.rt H m := by
  rcases h with ⟨⟨_, _, _, _, _, _, _, _, hSt, _, _, _, _, _, _, _, _, hm⟩, _⟩
  exact lkTwoZoneExt_to_liveHeapInv (by fperm hm) hSt.2.2.2.2.2.1

theorem SfStrictTcInvH.to_liveHeapInv {InBound bud env oc lkenv v okV cfg Ψ H Fr Δ lps k m}
    (h : SfStrictTcInvH (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ H Fr Δ lps k m) :
    LkLiveHeapInv cfg.base.rt H m :=
  let ⟨_, _, hat⟩ := h; hat.to_liveHeapInv

theorem SfStrictTcInvH.to_heapWf {InBound bud env oc lkenv v okV cfg Ψ H Fr Δ lps k m}
    (h : SfStrictTcInvH (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ H Fr Δ lps k m) : LkHeapWf H := by
  rcases h with ⟨_, _, ⟨_, _, _, _, _, _, _, _, hSt, _⟩, _⟩; exact hSt.1

theorem SfStrictTcInvH.to_noDangling {InBound bud env oc lkenv v okV cfg Ψ H Fr Δ lps k m}
    (h : SfStrictTcInvH (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ H Fr Δ lps k m) : LkHeapNoDanglingH H := by
  rcases h with ⟨_, _, ⟨_, _, _, _, _, _, _, _, hSt, _⟩, _⟩; exact hSt.2.1

theorem SfStrictTcInvH.to_mpzBound {InBound bud env oc lkenv v okV cfg Ψ H Fr Δ lps k m}
    (h : SfStrictTcInvH (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ H Fr Δ lps k m) : LkHeapMpzBoundWf H := by
  rcases h with ⟨_, _, ⟨_, _, _, _, _, _, _, _, hSt, _⟩, _⟩; exact hSt.2.2.2.2.1

theorem SfStrictTcInvHAt.to_sfUnifiedInvAt {InBound bud env oc lkenv v okV cfg Ψ fvSt H R Fr Δ lps
    k m}
    (h : SfStrictTcInvHAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H R Fr Δ lps k m) :
    SfUnifiedTcInvAt cfg Ψ fvSt H (R, Fr.tcFr.allocs, Fr.tcFr.mem) Δ lps k m := by
  rcases h with ⟨⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, _, hdisj, hSt, hcs, hfl, hcompat, hndV,
    hch, hlp, hrlp, _, hmem⟩, _⟩
  let R_pin' : BitVec 64 → Nat := fun p => R_pin p + rcUnit ngPfx p
  have hEq : (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin' p) +
        rcFull cfg.R_env R p) =
      (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) +
        rcFull cfg.R_env R p) := by
    funext p; dsimp only [R_pin']; omega
  have hrlp' :
      dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin' q + cfg.R_env q)) dyn.lpP :=
    hrlp.imp id (heapReach_mono_root (fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_pin'] at hq ⊢; omega) dyn.lpP)
  have hmem' : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
      (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
        cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
        dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
      cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem) m := by
    have h1 := sep_mono (fun _ => lkNameGenMem_to_region_a)
      (by fperm hmem : (lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ _) m)
    fperm h1
  exact ⟨hFr, dyn, cs, R_pin', hdisj, hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1,
    hSt.2.2.2.2.2.1, hEq.symm ▸ hSt.2.2.2.2.2.2.1, hEq.symm ▸ hSt.2.2.2.2.2.2.2,
    sfUnifiedCachesWf_mono_Rpin (fun _ => Nat.le_add_right _ _) hcs, hfl, hcompat, hndV,
    hch, hlp, hrlp', hmem'⟩

theorem SfStrictTcLctxInvH.to_strictAt {InBound bud env oc lkenv v okV cfg Ψ fvSt ng H R Fr Δ lps
    k m}
    (h : SfStrictTcLctxInvH (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng H R Fr Δ lps k m) :
    SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m := by
  rcases h with ⟨⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, hdisj, hwf, hnd, htc, hmpz, hmpzB, hcs0, hrc,
    hRlive, hcs, hfl, hcompat, _, hndV, hch, hlp, hrlp, hng, _, _, _, _, _, hmem⟩, hp⟩
  have hEq : (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) +
        rcFull cfg.R_env R p) =
      (fun p => (rcUnit dyn.head p + rcUnit ngPfx p + sfTcCachesMapRc cs p + R_pin p) +
        rcFull cfg.R_env R p) := by
    funext p; unfold rcFull; omega
  exact ⟨⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, ng.pfx, hdisj,
    ⟨hwf, hnd, htc, hmpz, hmpzB, hcs0, hEq.symm ▸ hrc, hEq.symm ▸ hRlive⟩,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hng, hmem⟩, hp⟩

theorem SfStrictTcLctxInvH.to_strict {InBound bud env oc lkenv v okV cfg Ψ fvSt ng H R Fr Δ lps k m}
    (h : SfStrictTcLctxInvH (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng H R Fr Δ lps k m) :
    SfStrictTcInvH cfg Ψ H Fr Δ lps k m :=
  h.to_strictAt.to_invH

theorem SfStrictTcInvH.dropHeadPin {InBound bud env oc lkenv v okV cfg Ψ H Fr Δ lps k m}
    (h : SfStrictTcInvH (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ H Fr Δ lps k m) :
    SfStrictTcInvH cfg Ψ H ⟨Fr.tcFr, none⟩ Δ lps k m :=
  let ⟨fvSt, R, hb, _⟩ := h; ⟨fvSt, R, hb, fun _ hh => by cases hh⟩

theorem sfStrictTcBodyAt_repack_freshRc {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H H' R A F Δ lps k}
    {dyn : SfTcDyn} {cs : SfTcCaches} {R_pin : BitVec 64 → Nat}
    {ngPfx ngIdx : BitVec 64} {pfxNm : LkName} {roots : List (BitVec 64)} {m m' : Mem 64}
    (hFr : LkExtFramed A F)
    (hdisj : ∀ p, cs.bufLive p = none ∨ A p = none)
    (hSt : LkAlgRcState cfg.base.M H
      (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) +
        rcFull cfg.R_env R p))
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H R_pin cs)
    (hfl : dyn.fl.toNat ≤ k)
    (hcompat : SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ)
    (hndV : VLCtx.FVarsNodup Δ.entries)
    (hch : LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries)
    (hlp : LiveLpsIn H dyn.lpP lps)
    (hrlp : dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP)
    (hng : LiveNameIn H ngPfx pfxNm)
    (hHeadM : ∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) → h = dyn.head)
    (hFresh : LkFreshRcOk H H' roots)
    (hm' : (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
      cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ F) m') :
    LkHeapExt H H' ∧
    SfStrictTcBodyAt cfg Ψ fvSt H' (fun p => R p + roots.count p) A F Δ lps k m' ∧
    (∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) →
      ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m') := by
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  have hle : H ⊆_heap H' := lkFreshRcOk_to_heapLe hFresh
  have hext : LkHeapExt H H' :=
    ⟨hle, fun p o o' _ hp hp' hgt => by
      have heq := (hFresh.1 p o hp).2.2; rw [hp'] at heq; cases heq; exact hgt⟩
  have htc' : UnivTcCicRuntimeWpCore.LkHeapTcWf cfg.base.M H' :=
    lkFreshRcOk_to_heapTcWf hSt.2.2.1 hFresh
  have hcs0' : ∀ p o, H' p = some o → LkObjCsSzWf o :=
    lkFreshRcOk_to_csSzWf hSt.2.2.2.2.2.1 hFresh
  obtain ⟨hwf', hnd', hmpz', hmpzB', hrc0', hRlive0'⟩ :=
    lkFreshRcOk_to_lkRcAcc hSt.1 hSt.2.1 hSt.2.2.2.1 hSt.2.2.2.2.1 hSt.2.2.2.2.2.2.1
      hSt.2.2.2.2.2.2.2 hFresh
  have hEqR : (fun p => R_tot p + roots.count p) =
      (fun p => R_loc p + rcFull cfg.R_env (fun q => R q + roots.count q) p) := by
    funext p; dsimp only [R_tot, rcFull]; omega
  have hSt' : LkAlgRcState cfg.base.M H'
      (fun p => R_loc p + rcFull cfg.R_env (fun q => R q + roots.count q) p) :=
    ⟨hwf', hnd', htc', hmpz', hmpzB', hcs0', hEqR ▸ hrc0', hEqR ▸ hRlive0'⟩
  have hcs' := sfUnifiedCachesWf_mono_on hSt.2.1
    (fun q hq => hSt.2.2.2.2.2.2.2 q (by unfold rcSupp at hq ⊢; dsimp only [R_loc] at hq ⊢; omega))
    hle.to_on hcs
  have hch' := liveVLCtxChainWfCastB_mono_on hle (heapClosed_true H) trivial hch
  have hlp' := liveLpsIn_mono hle hlp
  have hng' := liveNameIn_mono hle hng
  have hfpPinEnv : LiveFootprint H (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) :=
    liveFootprint_reach hSt.2.1 fun q hq =>
      hSt.2.2.2.2.2.2.2 q (by
        unfold rcSupp at hq ⊢; dsimp only [R_loc] at hq ⊢; unfold rcFull; omega)
  have hrlp' :
      dyn.lpP = 1#64 ∨ HeapReach H' (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP :=
    hrlp.imp id fun hhr =>
      heapReach_of_heapLeOn ⟨hfpPinEnv.2, hfpPinEnv.1⟩ hle.to_on
        (fun _ hp => TwoZoneReach.root hp) dyn.lpP hhr
  have hmEnv : (lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
       lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
         cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
         dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
       lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
       cs.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       SfUnifiedHooksMem cfg Ψ ⋆ F)) m' :=
    sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hSt.2.1
      (fun p hp => hSt.2.2.2.2.2.2.2 p (by
        unfold rcSupp at hp ⊢; dsimp only [R_loc] at hp ⊢; unfold rcFull; omega))
      hle.to_on hx) (by fperm hm')
  refine ⟨hext, ⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt', hcs', hfl, hcompat, hndV,
    hch', hlp', hrlp', hng', by fperm hmEnv⟩, fun h hc => ?_⟩
  rw [hHeadM h hc]; unfold lkTypeCheckerMem lkLocalCtxMem at hmEnv; exact ⟨_, by fperm hmEnv⟩

/-- Exact `SF-D5a` frame separation on `SfStrictTcInvH` (whenever the new frame `F'` also
satisfies `LkExtFramed Fr.tcFr.allocs F'`). -/
theorem sfStrictTcInvH_frame_sep {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k m}
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m) :
    ∃ Core : Mem 64 → Prop, (Core ⋆ Fr.tcFr.mem) m ∧
      ∀ (F' : Mem 64 → Prop) m', LkExtFramed Fr.tcFr.allocs F' → (Core ⋆ F') m' →
        SfStrictTcInvH cfg Ψ H { Fr with tcFr := ⟨Fr.tcFr.allocs, F'⟩ } Δ lps k m' := by
  obtain ⟨fvSt, R, ⟨_, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat, hndV,
    hch, hlp, hrlp, hng, hmem⟩, hpin⟩ := hm
  let Core : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
      cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
      dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
    lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
    cs.mem cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ
  have hHeadEq : ∀ h, Fr.headPin = some h → h = dyn.head := fun h hh => by
    obtain ⟨R0, hR0⟩ := hpin h hh
    exact Option.some.inj ((loadVal_cell64 hR0).symm.trans
      (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
  refine ⟨Core, by dsimp only [Core]; fperm hmem, fun F' m' hFr' hm' =>
    ⟨fvSt, R, ⟨hFr', dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat, hndV,
      hch, hlp, hrlp, hng, by dsimp only [Core] at hm'; fperm hm'⟩, fun h hh => ?_⟩⟩
  rw [hHeadEq h hh]; dsimp only [Core] at hm'; unfold lkTypeCheckerMem lkLocalCtxMem at hm'
  exact ⟨_, by fperm hm'⟩

end

/-! ## 3. Unconditional `FreshOwnedH` from `LkFreshRcOk` & `LkAllStuck` `ConsumingStep*H` -/

private theorem lkHeapLe_of_fresh_sub_b {H0 H1 H2 : LkHeapMap}
    (hsub : ∀ p o, H0 p = some o → H1 p = some o) (hext : LkHeapExt H1 H2) :
    H0 ⊆_heap H2 := fun p o _ hp => hext.1 p o trivial (hsub p o hp)

private theorem reach_in_H0_of_noDangling_b {H0 H2 : LkHeapMap} {R : BitVec 64 → Prop}
    (hnd0 : LkHeapNoDanglingH H0) (hle : H0 ⊆_heap H2)
    (hR : ∀ p, R p → LkLiveObjAtH H0 p) :
    ∀ p, HeapReach H2 R p → LkLiveObjAtH H0 p := by
  intro p hp; induction hp with
  | root hr => exact hR _ hr
  | step _ he ih =>
    rcases he with ⟨_, objs, _, ⟨hp0, hpns, ⟨o2, ho2, _, _, hpay2⟩ | ⟨_, hp', _⟩⟩, hmem⟩ |
        ⟨elems, ⟨hp0, hpns, ⟨o2, _, ho2, _, hpay2⟩ | ⟨_, _, _, hp', _⟩⟩, hmem⟩
    · rcases ih with h0 | hsc | ⟨o0, ho0⟩
      · exact False.elim (hp0 h0)
      · rw [hpns] at hsc; cases hsc
      · obtain ⟨o2', ho2', hpay', _, _, _⟩ := hle _ o0 trivial ho0
        rw [ho2] at ho2'; cases ho2'
        exact hnd0 _ o0 ho0 _ (by rw [← hpay', hpay2]; exact hmem)
    · cases hp'
    · rcases ih with h0 | hsc | ⟨o0, ho0⟩
      · exact False.elim (hp0 h0)
      · rw [hpns] at hsc; cases hsc
      · obtain ⟨o2', ho2', hpay', _, _, _⟩ := hle _ o0 trivial ho0
        rw [ho2] at ho2'; cases ho2'
        exact hnd0 _ o0 ho0 _ (by rw [← hpay', hpay2]; exact hmem)
    · cases hp'

private def FreshSubAgree (D : BitVec 64 → Prop) (H_bg H_c H_all : LkHeapMap) : Prop :=
  (∀ p, D p → H_all p = H_c p) ∧
  (∀ p, ¬ D p → H_all p = H_bg p) ∧
  (∀ p, ¬ D p → H_c p = none) ∧
  (∀ p obj, D p → H_c p = some obj →
    ∀ c ∈ obj.pay.children, c = 0#64 ∨ isTaggedScalar c = true ∨ D c)

private theorem freshSubAgree_erase {D : BitVec 64 → Prop} {H_bg H_c H_all : LkHeapMap}
    {c : BitVec 64} (hrel : FreshSubAgree D H_bg H_c H_all) (hDc : D c) :
    FreshSubAgree D H_bg (H_c.erase c) (H_all.erase c) := by
  refine ⟨fun p hDp => ?_, fun p hnotD => ?_, fun p hnotD => ?_, fun p obj hDp hp ch hch => ?_⟩
  · by_cases hpc : p = c
    · subst hpc; simp [LkHeapMap.erase]
    · simp only [LkHeapMap.erase, hpc, ↓reduceIte]; exact hrel.1 p hDp
  · simp only [LkHeapMap.erase, show p ≠ c from fun h => hnotD (h ▸ hDc), ↓reduceIte]
    exact hrel.2.1 p hnotD
  · simp only [LkHeapMap.erase, show p ≠ c from fun h => hnotD (h ▸ hDc), ↓reduceIte]
    exact hrel.2.2.1 p hnotD
  · by_cases hpc : p = c
    · subst hpc; simp [LkHeapMap.erase] at hp
    · simp only [LkHeapMap.erase, hpc, ↓reduceIte] at hp; exact hrel.2.2.2 p obj hDp hp ch hch

private theorem freshSubAgree_insert_hdr {D : BitVec 64 → Prop} {H_bg H_c H_all : LkHeapMap}
    {c : BitVec 64} {eo : LkHeapObj} {hdr' : LeanObjHdr}
    (hrel : FreshSubAgree D H_bg H_c H_all) (hDc : D c) (hc : H_c c = some eo) :
    FreshSubAgree D H_bg (H_c.insert c { eo with hdr := hdr' })
      (H_all.insert c { eo with hdr := hdr' }) := by
  refine ⟨fun p hDp => ?_, fun p hnotD => ?_, fun p hnotD => ?_, fun p obj hDp hp ch hch => ?_⟩
  · by_cases hpc : p = c
    · subst hpc; simp [LkHeapMap.insert]
    · simp only [LkHeapMap.insert, hpc, ↓reduceIte]; exact hrel.1 p hDp
  · simp only [LkHeapMap.insert, show p ≠ c from fun h => hnotD (h ▸ hDc), ↓reduceIte]
    exact hrel.2.1 p hnotD
  · simp only [LkHeapMap.insert, show p ≠ c from fun h => hnotD (h ▸ hDc), ↓reduceIte]
    exact hrel.2.2.1 p hnotD
  · by_cases hpc : p = c
    · subst hpc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
      exact hrel.2.2.2 p eo hDp hc ch hch
    · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at hp; exact hrel.2.2.2 p obj hDp hp ch hch

private theorem lkDecChildOomPost_freshSub {D : BitVec 64 → Prop} {H_bg H_c H_all Hq : LkHeapMap}
    {Q : List (BitVec 64)} {c : BitVec 64}
    {Pc Pall : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hrel : FreshSubAgree D H_bg H_c H_all)
    (hcD : c = 0#64 ∨ isTaggedScalar c = true ∨ D c)
    (hP : ∀ Hc' Hall' Q' Hq', FreshSubAgree D H_bg Hc' Hall' →
      Pc Hc' Q' Hq' → Pall Hall' Q' Hq')
    (h : LkDecChildOomPost H_c Hq LkPersistMap.empty Q c Pc) :
    LkDecChildOomPost H_all Hq LkPersistMap.empty Q c Pall := by
  unfold LkDecChildOomPost at h ⊢
  by_cases hc : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left hc] at h ⊢; exact hP _ _ _ _ hrel h
  · rw [ite_eq_right hc] at h ⊢
    have hDc : D c := by
      rcases hcD with rfl | hsc | hd
      · exact False.elim (hc (Or.inl rfl))
      · exact False.elim (hc (Or.inr hsc))
      · exact hd
    dsimp only [LkPersistMap.empty] at h ⊢
    cases hcMap : H_c c with
    | none => rw [hcMap] at h; exact False.elim h
    | some eo =>
      have hAllC : H_all c = some eo := (hrel.1 c hDc).trans hcMap
      rw [hcMap] at h; rw [hAllC]; dsimp only at h ⊢
      by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
      · rw [ite_eq_left hlast] at h ⊢
        exact ⟨hP _ _ _ _ (freshSubAgree_erase hrel hDc) h.1,
          hP _ _ _ _ (freshSubAgree_insert_hdr hrel hDc hcMap) h.2⟩
      · rw [ite_eq_right hlast] at h ⊢
        have hdecC : H_c.decSharedAt c = H_c.insert c { eo with hdr := lkDecRc1 eo.hdr } := by
          unfold LkHeapMap.decSharedAt; rw [hcMap]
        have hdecA : H_all.decSharedAt c = H_all.insert c { eo with hdr := lkDecRc1 eo.hdr } := by
          unfold LkHeapMap.decSharedAt; rw [hAllC]
        rw [hdecC] at h; rw [hdecA]
        exact hP _ _ _ _ (freshSubAgree_insert_hdr hrel hDc hcMap) h

private theorem lkDecChildrenOomPost_freshSub {D : BitVec 64 → Prop} {H_bg : LkHeapMap} :
    ∀ (cs : List (BitVec 64)) {H_c H_all Hq : LkHeapMap} {Q : List (BitVec 64)}
      {Pc Pall : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      FreshSubAgree D H_bg H_c H_all →
      (∀ c ∈ cs, c = 0#64 ∨ isTaggedScalar c = true ∨ D c) →
      (∀ Hc' Hall' Q' Hq', FreshSubAgree D H_bg Hc' Hall' →
        Pc Hc' Q' Hq' → Pall Hall' Q' Hq') →
      LkDecChildrenOomPost LkPersistMap.empty H_c Q Hq cs Pc →
      LkDecChildrenOomPost LkPersistMap.empty H_all Q Hq cs Pall
  | [], _, _, _, _, _, _, hrel, _, hP, h => hP _ _ _ _ hrel h
  | c :: cs, _, _, _, _, _, _, hrel, hcs, hP, h =>
    lkDecChildOomPost_freshSub hrel (hcs c List.mem_cons_self)
      (fun _ _ _ _ hrel' h1 =>
        lkDecChildrenOomPost_freshSub cs hrel' (fun x hx => hcs x (List.mem_cons_of_mem c hx))
          hP h1) h

private theorem lkWorklistDropOomSafe_freshSub {D : BitVec 64 → Prop} {H_bg : LkHeapMap}
    {PostC PostAll : LkHeapMap → Prop}
    (hPost : ∀ Hc' Hall', FreshSubAgree D H_bg Hc' Hall' → PostC Hc' → PostAll Hall') :
    ∀ (steps : Nat) {cur : BitVec 64} {o_cur : LkHeapObj}
      {H_c H_all Hq : LkHeapMap} {Q : List (BitVec 64)},
      FreshSubAgree D H_bg H_c H_all →
      (∀ c ∈ o_cur.pay.children, c = 0#64 ∨ isTaggedScalar c = true ∨ D c) →
      (∀ q oq, Hq q = some oq → ∀ c ∈ oq.pay.children, c = 0#64 ∨ isTaggedScalar c = true ∨ D c) →
      LkWorklistDropOomSafe LkPersistMap.empty PostC steps cur o_cur H_c Q Hq →
      LkWorklistDropOomSafe LkPersistMap.empty PostAll steps cur o_cur H_all Q Hq
  | 0, _, _, _, _, _, _, hrel, hch, _, h =>
    lkDecChildrenOomPost_freshSub _ hrel hch
      (fun _ _ _ _ hrel' ⟨hQ, hHq, hp⟩ => ⟨hQ, hHq, hPost _ _ hrel' hp⟩) h
  | k + 1, _, _, _, _, _, _, hrel, hch, hqCh, h => by
    -- Track `hqCh` across child pushes via conjunction!
    have hCarry : ∀ (cs : List (BitVec 64)) {Hc0 Hall0 Hq0 : LkHeapMap} {Q0 : List (BitVec 64)}
        {Pc Pall : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
        FreshSubAgree D H_bg Hc0 Hall0 →
        (∀ c ∈ cs, c = 0#64 ∨ isTaggedScalar c = true ∨ D c) →
        (∀ q oq, Hq0 q = some oq → ∀ c ∈ oq.pay.children,
          c = 0#64 ∨ isTaggedScalar c = true ∨ D c) →
        (∀ Hc' Hall' Q' Hq', FreshSubAgree D H_bg Hc' Hall' →
          (∀ q oq, Hq' q = some oq → ∀ c ∈ oq.pay.children,
            c = 0#64 ∨ isTaggedScalar c = true ∨ D c) →
          Pc Hc' Q' Hq' → Pall Hall' Q' Hq') →
        LkDecChildrenOomPost LkPersistMap.empty Hc0 Q0 Hq0 cs Pc →
        LkDecChildrenOomPost LkPersistMap.empty Hall0 Q0 Hq0 cs Pall := by
      intro cs; induction cs with
      | nil => intro _ _ _ _ _ _ hrel0 _ hq0 hP0 h0; exact hP0 _ _ _ _ hrel0 hq0 h0
      | cons c rest ihC =>
        intro Hc0 Hall0 Hq0 Q0 Pc Pall hrel0 hcs0 hq0 hP0 h0
        unfold LkDecChildrenOomPost at h0 ⊢
        unfold LkDecChildOomPost at h0 ⊢
        by_cases hc : c = 0#64 ∨ isTaggedScalar c = true
        · rw [ite_eq_left hc] at h0 ⊢
          exact ihC hrel0 (fun x hx => hcs0 x (List.mem_cons_of_mem c hx)) hq0 hP0 h0
        · rw [ite_eq_right hc] at h0 ⊢
          have hDc : D c := by
            rcases hcs0 c List.mem_cons_self with rfl | hsc | hd
            · exact False.elim (hc (Or.inl rfl))
            · exact False.elim (hc (Or.inr hsc))
            · exact hd
          dsimp only [LkPersistMap.empty] at h0 ⊢
          cases hcMap : Hc0 c with
          | none => rw [hcMap] at h0; exact False.elim h0
          | some eo =>
            have hAllC : Hall0 c = some eo := (hrel0.1 c hDc).trans hcMap
            rw [hcMap] at h0; rw [hAllC]; dsimp only at h0 ⊢
            by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
            · rw [ite_eq_left hlast] at h0 ⊢
              refine ⟨ihC (freshSubAgree_erase hrel0 hDc)
                  (fun x hx => hcs0 x (List.mem_cons_of_mem c hx))
                  (fun q oq hoq => by
                    by_cases hqc : q = c
                    · subst hqc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hoq
                      subst hoq; exact hrel0.2.2.2 q eo hDc hcMap
                    · simp only [LkHeapMap.insert, hqc, ↓reduceIte] at hoq; exact hq0 q oq hoq)
                  hP0 h0.1,
                ihC (freshSubAgree_insert_hdr hrel0 hDc hcMap)
                  (fun x hx => hcs0 x (List.mem_cons_of_mem c hx)) hq0 hP0 h0.2⟩
            · rw [ite_eq_right hlast] at h0 ⊢
              have hdecC : Hc0.decSharedAt c = Hc0.insert c { eo with hdr := lkDecRc1 eo.hdr } :=
                by unfold LkHeapMap.decSharedAt; rw [hcMap]
              have hdecA : Hall0.decSharedAt c =
                  Hall0.insert c { eo with hdr := lkDecRc1 eo.hdr } := by
                unfold LkHeapMap.decSharedAt; rw [hAllC]
              rw [hdecC] at h0; rw [hdecA]
              exact ihC (freshSubAgree_insert_hdr hrel0 hDc hcMap)
                (fun x hx => hcs0 x (List.mem_cons_of_mem c hx)) hq0 hP0 h0
    exact hCarry _ hrel hch hqCh (fun _ _ _ _ hrel' hq' h1 => h1.elim
      (fun ⟨hQ, hHq, hp⟩ => Or.inl ⟨hQ, hHq, hPost _ _ hrel' hp⟩)
      (fun ⟨Q1', nxt, o_nxt, hQ, hHq, hrec⟩ =>
        Or.inr ⟨Q1', nxt, o_nxt, hQ, hHq,
          lkWorklistDropOomSafe_freshSub hPost k hrel' (hq' nxt o_nxt hHq)
            (fun q oq hoq => by
              by_cases hqn : q = nxt
              · subst hqn; simp [LkHeapMap.erase] at hoq
              · simp only [LkHeapMap.erase, hqn, ↓reduceIte] at hoq; exact hq' q oq hoq)
            hrec⟩)) h

private theorem lkInDeg_filter_D {H_sub H1 : LkHeapMap} {D : BitVec 64 → Prop} [DecidablePred D]
    (hSub : ∀ q, H_sub q = if D q then H1 q else none) :
    ∀ (l : List (BitVec 64)) (p : BitVec 64),
      lkInDeg H_sub (l.filter fun q => decide (D q)) p =
      (l.map fun q => if D q then match H1 q with | some o => o.pay.children.count p | none => 0
                      else 0).sum
  | [], _ => rfl
  | q :: rest, p => by
    by_cases hq : D q
    · rw [List.filter_cons, ite_eq_left (decide_eq_true hq), lkInDeg, hSub q, ite_eq_left hq,
        List.map_cons, List.sum_cons, ite_eq_left hq, lkInDeg_filter_D hSub rest p]
      cases H1 q <;> rfl
    · simp only [List.filter_cons, decide_eq_false hq, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons, lkInDeg_filter_D hSub rest p]
      rw [ite_eq_right hq, Nat.zero_add]

private theorem twoZoneEdge_of_ctorOrArray_b {H : LkHeapMap} {p c : BitVec 64} {eo : LkHeapObj}
    (hwf : LkHeapWf H) (hp : H p = some eo) (hpwf : eo.pay.Wf eo.hdr eo.cap)
    (hca : (∃ objs sc, eo.pay = .ctor objs sc) ∨ (∃ arrCap elems, eo.pay = .array arrCap elems))
    (hc : c ∈ eo.pay.children) : TwoZoneEdge H LkPersistMap.empty p c := by
  obtain ⟨hp0, hpNs⟩ := hwf p eo hp
  rcases hca with ⟨objs, sc, hpay⟩ | ⟨arrCap, elems, hpay⟩
  · rw [hpay] at hpwf hc
    exact Or.inl ⟨eo.hdr.tag.toNat, objs, sc, ⟨hp0, hpNs, Or.inl ⟨eo, hp, rfl, hpwf.2.1, hpay⟩⟩, hc⟩
  · rw [hpay] at hpwf hc
    exact Or.inr ⟨elems, ⟨hp0, hpNs, Or.inl ⟨eo, arrCap, hp, hpwf.1, hpay⟩⟩, hc⟩

private def FreshModInvB (H2 : LkHeapMap) (S_prot : BitVec 64 → Prop) (r : BitVec 64)
    (Hcur : LkHeapMap) : Prop :=
  ∀ p, Hcur p = H2 p ∨
    (HeapReach H2 (fun q => q = r) p ∧
     (∀ o0, H2 p = some o0 → o0.hdr.rc ≠ lkRcStuckSt) ∧
     ((¬ S_prot p ∧ Hcur p = none) ∨
      ∃ o0 o1, H2 p = some o0 ∧ Hcur p = some o1 ∧
        o1.pay = o0.pay ∧ o1.hdr.tag = o0.hdr.tag ∧
        o1.hdr.other = o0.hdr.other ∧ o1.hdr.csSz = o0.hdr.csSz))

private theorem freshModInvB_erase {H2 Hcur : LkHeapMap} {S_prot : BitVec 64 → Prop}
    {r p : BitVec 64} (hinv : FreshModInvB H2 S_prot r Hcur)
    (hr : HeapReach H2 (fun q => q = r) p) (hnp : ¬ S_prot p)
    (hns : ∀ o0, H2 p = some o0 → o0.hdr.rc ≠ lkRcStuckSt) :
    FreshModInvB H2 S_prot r (Hcur.erase p) := fun q => by
  by_cases hqp : q = p
  · subst hqp; right; exact ⟨hr, hns, Or.inl ⟨hnp, by simp [LkHeapMap.erase]⟩⟩
  · rw [show (Hcur.erase p) q = Hcur q by simp [LkHeapMap.erase, hqp]]; exact hinv q

private theorem freshModInvB_freeze {H2 Hcur : LkHeapMap} {S_prot : BitVec 64 → Prop}
    {r p : BitVec 64} {eo : LkHeapObj} (hinv : FreshModInvB H2 S_prot r Hcur)
    (hr : HeapReach H2 (fun q => q = r) p) (hp : Hcur p = some eo)
    (hns : ∀ o0, H2 p = some o0 → o0.hdr.rc ≠ lkRcStuckSt) :
    FreshModInvB H2 S_prot r
      (Hcur.insert p { eo with hdr := { eo.hdr with rc := lkRcStuckSt } }) := fun q => by
  by_cases hqp : q = p
  · subst hqp; right
    rcases hinv q with heq | ⟨_, _, ⟨_, hnone⟩ | ⟨o0, o1, h0, h1, hpay, ht, ho, hcs⟩⟩
    · rw [heq] at hp
      exact ⟨hr, hns, Or.inr ⟨eo, { eo with hdr := { eo.hdr with rc := lkRcStuckSt } }, hp,
        by simp [LkHeapMap.insert], rfl, rfl, rfl, rfl⟩⟩
    · rw [hnone] at hp; cases hp
    · rw [h1] at hp; cases hp
      exact ⟨hr, hns, Or.inr ⟨o0, { eo with hdr := { eo.hdr with rc := lkRcStuckSt } }, h0,
        by simp [LkHeapMap.insert], hpay, ht, ho, hcs⟩⟩
  · rw [show (Hcur.insert p { eo with hdr := { eo.hdr with rc := lkRcStuckSt } }) q = Hcur q by
      simp [LkHeapMap.insert, hqp]]
    exact hinv q

private theorem freshModInvB_decShared {H2 Hcur : LkHeapMap} {S_prot : BitVec 64 → Prop}
    {r p : BitVec 64} {eo : LkHeapObj} (hinv : FreshModInvB H2 S_prot r Hcur)
    (hr : HeapReach H2 (fun q => q = r) p) (hp : Hcur p = some eo) :
    FreshModInvB H2 S_prot r (Hcur.decSharedAt p) := fun q => by
  by_cases hqp : q = p
  · subst hqp
    by_cases hsk : eo.hdr.rc = lkRcStuckSt
    · have hEq : (Hcur.decSharedAt q) q = Hcur q := by
        unfold LkHeapMap.decSharedAt; rw [hp]
        have hdec : lkDecRc1 eo.hdr = eo.hdr := by
          unfold lkDecRc1; simp [hsk, lkRcStuckSt, lkRcStickyDrop]
        simp [LkHeapMap.insert, hdec]
      rw [hEq]; exact hinv q
    · right
      have hDec : (Hcur.decSharedAt q) q = some { eo with hdr := lkDecRc1 eo.hdr } := by
        unfold LkHeapMap.decSharedAt; rw [hp]; simp [LkHeapMap.insert]
      have hf : (lkDecRc1 eo.hdr).tag = eo.hdr.tag ∧ (lkDecRc1 eo.hdr).other = eo.hdr.other ∧
          (lkDecRc1 eo.hdr).csSz = eo.hdr.csSz := by
        unfold lkDecRc1; split <;> (try split) <;> exact ⟨rfl, rfl, rfl⟩
      rcases hinv q with heq | ⟨_, hns, ⟨_, hnone⟩ | ⟨o0, o1, h0, h1, hpay, ht, ho, hcs⟩⟩
      · rw [heq] at hp
        exact ⟨hr, fun o0 h0 => by rw [hp] at h0; cases h0; exact hsk,
          Or.inr ⟨eo, _, hp, hDec, rfl, hf.1, hf.2.1, hf.2.2⟩⟩
      · rw [hnone] at hp; cases hp
      · rw [h1] at hp; cases hp
        exact ⟨hr, hns, Or.inr ⟨o0, _, h0, hDec, hpay, hf.1.trans ht, hf.2.1.trans ho,
          hf.2.2.trans hcs⟩⟩
  · rw [show (Hcur.decSharedAt p) q = Hcur q by
      unfold LkHeapMap.decSharedAt; rw [hp]; simp [LkHeapMap.insert, hqp]]
    exact hinv q

private theorem freshModInvB_to_decStep {H2 Hcur : LkHeapMap} {S_prot : BitVec 64 → Prop}
    {r : BitVec 64} {eoR : LkHeapObj} (hR : H2 r = some eoR)
    (hlast : lkRcIsLastRef eoR.hdr.rc = true) (hinv : FreshModInvB H2 S_prot r Hcur) :
    LkDecStep S_prot r H2 Hcur := by
  refine ⟨fun p o0 hpS h0 => ?_, fun p o0 o1 h0 h1 => ?_, fun p o0 h0 hnr => ?_,
    fun objA hA hgt => ?_, fun p o0 h0 hsk => ?_⟩
  · rcases hinv p with heq | ⟨_, _, ⟨hns, _⟩ | ⟨o0', o1, h0', h1, hp, ht, ho, hcs⟩⟩
    · exact ⟨o0, heq.trans h0, rfl, rfl, rfl, rfl⟩
    · exact absurd hpS hns
    · rw [h0] at h0'; cases h0'; exact ⟨o1, h1, hp, ht, ho, hcs⟩
  · rcases hinv p with heq | ⟨_, _, ⟨_, hnone⟩ | ⟨o0', o1', h0', h1', hp, _⟩⟩
    · rw [heq, h0] at h1; cases h1; rfl
    · rw [hnone] at h1; cases h1
    · rw [h0] at h0'; cases h0'; rw [h1] at h1'; cases h1'; exact hp
  · rcases hinv p with heq | ⟨hr, _⟩
    · exact heq.trans h0
    · exact absurd hr hnr
  · rw [hR] at hA; cases hA
    rcases hgt with ⟨hlt, hub⟩ | hsk
    · simp only [lkRcIsLastRef, lkRcLastMt, Bool.or_eq_true, beq_iff_eq] at hlast
      rcases hlast with h1 | hm
      · rw [h1] at hlt; simp at hlt
      · rw [hm] at hub; simp at hub
    · rw [hsk] at hlast; simp [lkRcIsLastRef, lkRcStuckSt, lkRcLastMt] at hlast
  · rcases hinv p with heq | ⟨_, hns, _⟩
    · exact heq.trans h0
    · exact absurd hsk (hns o0 h0)

private theorem lkWorklistDropOomSafe_freshMod {D : BitVec 64 → Prop} {S_prot : BitVec 64 → Prop}
    {r : BitVec 64} {H1 H2 : LkHeapMap} {PostC : LkHeapMap → Prop}
    (hDisj : ∀ p, S_prot p → ¬ D p)
    (hEdgeD : ∀ q o2, D q → HeapReach H1 (fun x => x = r) q → H2 q = some o2 →
      ∀ c ∈ o2.pay.children, TwoZoneEdge H1 LkPersistMap.empty q c ∧
        TwoZoneEdge H2 LkPersistMap.empty q c) :
    ∀ (steps : Nat) {cur : BitVec 64} {o_cur : LkHeapObj}
      {H_c H_all Hq : LkHeapMap} {Q : List (BitVec 64)},
      FreshSubAgree D H2 H_c H_all →
      FreshModInvB H2 S_prot r H_all →
      D cur →
      HeapReach H1 (fun q => q = r) cur →
      HeapReach H2 (fun q => q = r) cur →
      (∃ o2, H2 cur = some o2 ∧ o_cur.pay = o2.pay) →
      (∀ c ∈ o_cur.pay.children, c = 0#64 ∨ isTaggedScalar c = true ∨ D c) →
      (∀ q oq, Hq q = some oq → D q ∧ HeapReach H1 (fun x => x = r) q ∧
        HeapReach H2 (fun x => x = r) q ∧
        (∃ o2, H2 q = some o2 ∧ oq.pay = o2.pay) ∧
        ∀ c ∈ oq.pay.children, c = 0#64 ∨ isTaggedScalar c = true ∨ D c) →
      LkWorklistDropOomSafe LkPersistMap.empty PostC steps cur o_cur H_c Q Hq →
      LkWorklistDropOomSafe LkPersistMap.empty (FreshModInvB H2 S_prot r)
        steps cur o_cur H_all Q Hq := by
  have hCarry : ∀ (cs : List (BitVec 64)) {Hc0 Hall0 Hq0 : LkHeapMap} {Q0 : List (BitVec 64)}
      {Pc Pall : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      FreshSubAgree D H2 Hc0 Hall0 →
      FreshModInvB H2 S_prot r Hall0 →
      (∀ c ∈ cs, c = 0#64 ∨ isTaggedScalar c = true ∨
        (D c ∧ HeapReach H1 (fun x => x = r) c ∧ HeapReach H2 (fun x => x = r) c)) →
      (∀ q oq, Hq0 q = some oq → D q ∧ HeapReach H1 (fun x => x = r) q ∧
        HeapReach H2 (fun x => x = r) q ∧
        (∃ o2, H2 q = some o2 ∧ oq.pay = o2.pay) ∧
        ∀ c ∈ oq.pay.children, c = 0#64 ∨ isTaggedScalar c = true ∨ D c) →
      (∀ Hc' Hall' Q' Hq', FreshSubAgree D H2 Hc' Hall' → FreshModInvB H2 S_prot r Hall' →
        (∀ q oq, Hq' q = some oq → D q ∧ HeapReach H1 (fun x => x = r) q ∧
          HeapReach H2 (fun x => x = r) q ∧
          (∃ o2, H2 q = some o2 ∧ oq.pay = o2.pay) ∧
          ∀ c ∈ oq.pay.children, c = 0#64 ∨ isTaggedScalar c = true ∨ D c) →
        Pc Hc' Q' Hq' → Pall Hall' Q' Hq') →
      LkDecChildrenOomPost LkPersistMap.empty Hc0 Q0 Hq0 cs Pc →
      LkDecChildrenOomPost LkPersistMap.empty Hall0 Q0 Hq0 cs Pall := by
    intro cs; induction cs with
    | nil => intro _ _ _ _ _ _ hrel0 hmod0 _ hq0 hP0 h0; exact hP0 _ _ _ _ hrel0 hmod0 hq0 h0
    | cons c rest ihC =>
      intro Hc0 Hall0 Hq0 Q0 Pc Pall hrel0 hmod0 hcs0 hq0 hP0 h0
      unfold LkDecChildrenOomPost at h0 ⊢; unfold LkDecChildOomPost at h0 ⊢
      by_cases hc : c = 0#64 ∨ isTaggedScalar c = true
      · rw [ite_eq_left hc] at h0 ⊢
        exact ihC hrel0 hmod0 (fun x hx => hcs0 x (List.mem_cons_of_mem c hx)) hq0 hP0 h0
      · rw [ite_eq_right hc] at h0 ⊢
        obtain ⟨hDc, hR1c, hRc⟩ :
            D c ∧ HeapReach H1 (fun x => x = r) c ∧ HeapReach H2 (fun x => x = r) c := by
          rcases hcs0 c List.mem_cons_self with rfl | hsc | hpair
          · exact False.elim (hc (Or.inl rfl))
          · exact False.elim (hc (Or.inr hsc))
          · exact hpair
        dsimp only [LkPersistMap.empty] at h0 ⊢
        cases hcMap : Hc0 c with
        | none => rw [hcMap] at h0; exact False.elim h0
        | some eo =>
          have hAllC : Hall0 c = some eo := (hrel0.1 c hDc).trans hcMap
          rw [hcMap] at h0; rw [hAllC]; dsimp only at h0 ⊢
          have hPayC : ∃ o2, H2 c = some o2 ∧ eo.pay = o2.pay := by
            rcases hmod0 c with heq | ⟨_, _, ⟨_, hnone⟩ | ⟨o0, o1, h0', h1', hpay, _⟩⟩
            · rw [heq] at hAllC; exact ⟨eo, hAllC, rfl⟩
            · rw [hnone] at hAllC; cases hAllC
            · rw [h1'] at hAllC; cases hAllC; exact ⟨o0, h0', hpay⟩
          by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
          · rw [ite_eq_left hlast] at h0 ⊢
            have hns : ∀ o0, H2 c = some o0 → o0.hdr.rc ≠ lkRcStuckSt := by
              intro o0 ho0 hsk
              rcases hmod0 c with heq | ⟨_, hns0, _⟩
              · rw [heq, ho0] at hAllC; cases hAllC
                rw [hsk] at hlast; simp [lkRcIsLastRef, lkRcStuckSt, lkRcLastMt] at hlast
              · exact hns0 o0 ho0 hsk
            refine ⟨ihC (freshSubAgree_erase hrel0 hDc)
                (freshModInvB_erase hmod0 hRc (fun hS => hDisj c hS hDc) hns)
                (fun x hx => hcs0 x (List.mem_cons_of_mem c hx))
                (fun q oq hoq => by
                  by_cases hqc : q = c
                  · subst hqc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hoq
                    subst hoq; exact ⟨hDc, hR1c, hRc, hPayC, hrel0.2.2.2 q eo hDc hcMap⟩
                  · simp only [LkHeapMap.insert, hqc, ↓reduceIte] at hoq; exact hq0 q oq hoq)
                hP0 h0.1,
              ihC (freshSubAgree_insert_hdr hrel0 hDc hcMap)
                (freshModInvB_freeze hmod0 hRc hAllC hns)
                (fun x hx => hcs0 x (List.mem_cons_of_mem c hx)) hq0 hP0 h0.2⟩
          · rw [ite_eq_right hlast] at h0 ⊢
            have hdecC : Hc0.decSharedAt c = Hc0.insert c { eo with hdr := lkDecRc1 eo.hdr } :=
              by unfold LkHeapMap.decSharedAt; rw [hcMap]
            have hdecA : Hall0.decSharedAt c =
                Hall0.insert c { eo with hdr := lkDecRc1 eo.hdr } := by
              unfold LkHeapMap.decSharedAt; rw [hAllC]
            rw [hdecC] at h0; rw [hdecA]
            exact ihC (freshSubAgree_insert_hdr hrel0 hDc hcMap)
              (hdecA ▸ freshModInvB_decShared hmod0 hRc hAllC)
              (fun x hx => hcs0 x (List.mem_cons_of_mem c hx)) hq0 hP0 h0
  intro steps; induction steps with
  | zero =>
    intro cur o_cur H_c H_all Hq Q hrel hmod hDcur hR1cur hRcur ⟨o2, ho2, hpay2⟩ hch hqCh h
    have hchR : ∀ c ∈ o_cur.pay.children,
        c = 0#64 ∨ isTaggedScalar c = true ∨
          (D c ∧ HeapReach H1 (fun x => x = r) c ∧ HeapReach H2 (fun x => x = r) c) :=
      fun c hc => (hch c hc).imp id fun h1 => h1.imp id fun hDc =>
        let ⟨he1, he2⟩ := hEdgeD cur o2 hDcur hR1cur ho2 c (hpay2 ▸ hc)
        ⟨hDc, TwoZoneReach.step hR1cur he1, TwoZoneReach.step hRcur he2⟩
    exact hCarry _ hrel hmod hchR hqCh
      (fun _ _ _ _ _ hmod' _ ⟨hQ, hHq, _⟩ => ⟨hQ, hHq, hmod'⟩) h
  | succ k ih =>
    intro cur o_cur H_c H_all Hq Q hrel hmod hDcur hR1cur hRcur ⟨o2, ho2, hpay2⟩ hch hqCh h
    have hchR : ∀ c ∈ o_cur.pay.children,
        c = 0#64 ∨ isTaggedScalar c = true ∨
          (D c ∧ HeapReach H1 (fun x => x = r) c ∧ HeapReach H2 (fun x => x = r) c) :=
      fun c hc => (hch c hc).imp id fun h1 => h1.imp id fun hDc =>
        let ⟨he1, he2⟩ := hEdgeD cur o2 hDcur hR1cur ho2 c (hpay2 ▸ hc)
        ⟨hDc, TwoZoneReach.step hR1cur he1, TwoZoneReach.step hRcur he2⟩
    exact hCarry _ hrel hmod hchR hqCh
      (fun _ _ _ _ hrel' hmod' hq' h1 => h1.elim
        (fun ⟨hQ, hHq, _⟩ => Or.inl ⟨hQ, hHq, hmod'⟩)
        (fun ⟨Q1', nxt, o_nxt, hQ, hHq, hrec⟩ =>
          let ⟨hDnxt, hR1nxt, hRnxt, hPayNxt, hChNxt⟩ := hq' nxt o_nxt hHq
          Or.inr ⟨Q1', nxt, o_nxt, hQ, hHq, ih hrel' hmod' hDnxt hR1nxt hRnxt hPayNxt hChNxt
            (fun q oq hoq => by
              by_cases hqn : q = nxt
              · subst hqn; simp [LkHeapMap.erase] at hoq
              · simp only [LkHeapMap.erase, hqn, ↓reduceIte] at hoq; exact hq' q oq hoq) hrec⟩)) h

private theorem lkWorklistDropOomSafe_mono_b {Hp : LkPersistMap} {P1 P2 : LkHeapMap → Prop}
    (hP : ∀ H', P1 H' → P2 H') :
    ∀ (steps : Nat) {o eo H Q Hq},
      LkWorklistDropOomSafe Hp P1 steps o eo H Q Hq →
      LkWorklistDropOomSafe Hp P2 steps o eo H Q Hq := by
  have hChild : ∀ {H Hq : LkHeapMap} {Q : List (BitVec 64)} {c : BitVec 64}
      {R1 R2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      (∀ a b d, R1 a b d → R2 a b d) → LkDecChildOomPost H Hq Hp Q c R1 →
      LkDecChildOomPost H Hq Hp Q c R2 := by
    intro H Hq Q c R1 R2 hR h; unfold LkDecChildOomPost at h ⊢
    by_cases hsc : c = 0#64 ∨ isTaggedScalar c = true
    · simp only [hsc, ↓reduceIte] at h ⊢; exact hR _ _ _ h
    · simp only [hsc, ↓reduceIte] at h ⊢
      cases hP0 : Hp c with
      | some _ => rw [hP0] at h; exact hR _ _ _ h
      | none =>
        rw [hP0] at h; cases hH : H c with
        | none => rw [hH] at h; exact False.elim h
        | some eo =>
          rw [hH] at h; by_cases hl : lkRcIsLastRef eo.hdr.rc = true
          · simp only [hl, ↓reduceIte] at h ⊢; exact ⟨hR _ _ _ h.1, hR _ _ _ h.2⟩
          · simp only [hl] at h ⊢; exact hR _ _ _ h
  have hChs : ∀ (cs : List (BitVec 64)) {H Q Hq}
      {R1 R2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      (∀ a b d, R1 a b d → R2 a b d) → LkDecChildrenOomPost Hp H Q Hq cs R1 →
      LkDecChildrenOomPost Hp H Q Hq cs R2 := by
    intro cs; induction cs with
    | nil => intro _ _ _ _ _ hR h; exact hR _ _ _ h
    | cons _ rest ih => intro _ _ _ _ _ hR h; exact hChild (fun _ _ _ h' => ih hR h') h
  intro steps; induction steps with
  | zero => intro _ _ _ _ _ h; exact hChs _ (fun _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, hP _ h3⟩) h
  | succ k ih =>
    intro _ _ _ _ _ h
    exact hChs _ (fun _ _ _ hbr =>
      hbr.elim (fun ⟨h1, h2, h3⟩ => Or.inl ⟨h1, h2, hP _ h3⟩)
        (fun ⟨Q', nxt, o1, h1, h2, hw⟩ => Or.inr ⟨Q', nxt, o1, h1, h2, ih hw⟩)) h

private theorem lkFreshRcOk_dropSafe_on_ext {H0 H1 H2 : LkHeapMap} {S_prot : BitVec 64 → Prop}
    {r : BitVec 64}
    (hwf1 : LkHeapWf H1) (hwf2 : LkHeapWf H2) (hFresh : LkFreshRcOk H0 H1 [r])
    (hPayWf1 : ∀ q o, H1 q = some o → o.pay.Wf o.hdr o.cap)
    (hCtorArr1 : ∀ q o, H0 q = none → H1 q = some o → HeapReach H1 (fun x => x = r) q →
      ∀ c ∈ o.pay.children, (∃ objs sc, o.pay = .ctor objs sc) ∨ (∃ ac es, o.pay = .array ac es))
    (hExtD : ∀ q o1, H0 q = none → H1 q = some o1 →
      ∃ o2, H2 q = some o2 ∧ o2.pay = o1.pay ∧ o2.hdr.tag = o1.hdr.tag ∧
        o2.hdr.other = o1.hdr.other ∧ o2.hdr.csSz = o1.hdr.csSz ∧
        ∀ n, lkRcGt n o1.hdr.rc → lkRcGt n o2.hdr.rc)
    (hDisj : ∀ p, S_prot p → ¬ (H0 p = none ∧ ∃ o1, H1 p = some o1)) :
    LkDecDropSafe H2 S_prot r := by
  classical
  rcases hFresh.2.2.2.2.2.2.2.2.1 r List.mem_cons_self with rfl | hsc | ⟨hrFresh, eo1, hH1r⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hsc)
  · obtain ⟨eo2, hH2r, hpayR, _, _, _, hrcR⟩ := hExtD r eo1 hrFresh hH1r
    obtain ⟨addrs1, hnd1, hdom1, hacc1⟩ := hFresh.2.2.2.2.2.2.2.2.2
    by_cases hlast : lkRcIsLastRef eo2.hdr.rc = true
    · let D : BitVec 64 → Prop := fun q => H0 q = none ∧ ∃ o1, H1 q = some o1
      have hDr : D r := ⟨hrFresh, eo1, hH1r⟩
      let H_sub : LkHeapMap := fun q => if D q then H2 q else none
      let addrsD : List (BitVec 64) := addrs1.filter fun q => decide (D q)
      have hndD : addrsD.Nodup := hnd1.filter _
      have hdomD : ∀ q, (∃ o, H_sub q = some o) ↔ q ∈ addrsD := fun q => by
        dsimp only [H_sub, addrsD]; rw [List.mem_filter, decide_eq_true_iff]
        constructor
        · rintro ⟨o, ho⟩; by_cases hDq : D q
          · rw [ite_eq_left hDq] at ho; exact ⟨(hdom1 q).mp hDq.2, hDq⟩
          · rw [ite_eq_right hDq] at ho; cases ho
        · rintro ⟨_, hDq⟩; rw [ite_eq_left hDq]
          obtain ⟨o1, ho1⟩ := hDq.2; obtain ⟨o2, ho2, _⟩ := hExtD q o1 hDq.1 ho1; exact ⟨o2, ho2⟩
      have hwfSub : LkHeapWf H_sub := fun q o hq => by
        dsimp only [H_sub] at hq; split at hq
        · exact hwf2 q o hq
        · cases hq
      have hndSub : LkHeapNoDanglingH H_sub := fun q o hq c hc => by
        dsimp only [H_sub] at hq; by_cases hDq : D q
        · rw [ite_eq_left hDq] at hq
          obtain ⟨o1, ho1⟩ := hDq.2; obtain ⟨o2, ho2, hpay2, _⟩ := hExtD q o1 hDq.1 ho1
          rw [hq] at ho2; cases ho2
          rcases (hFresh.2.2.2.2.2.1 q o1 ho1 hDq.1).2.2.2.2.2 c (hpay2 ▸ hc) with
              rfl | hsc' | ⟨hc0, oc1, hoc1⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hsc')
          · obtain ⟨oc2, hoc2, _⟩ := hExtD c oc1 hc0 hoc1
            exact Or.inr (Or.inr ⟨oc2, by
              dsimp only [H_sub]; rw [ite_eq_left ⟨hc0, oc1, hoc1⟩]; exact hoc2⟩)
        · rw [ite_eq_right hDq] at hq; cases hq
      let R_ex : BitVec 64 → Nat := fun q =>
        if h : D q then
          match H1 q, H2 q with
          | some o1, some o2 =>
            if o2.hdr.rc = lkRcStuckSt then 0 else o2.hdr.rc.toNat - o1.hdr.rc.toNat
          | _, _ => 0
        else 0
      have hAccSub : LkRcAcc H_sub addrsD (rcAdd1 R_ex r) := by
        refine ⟨hndD, hdomD, fun q o2 hq => ?_⟩
        dsimp only [H_sub] at hq
        by_cases hDq : D q
        · rw [ite_eq_left hDq] at hq
          obtain ⟨o1, ho1⟩ := hDq.2
          obtain ⟨o2', ho2', hpay2, _, _, _, hrc2⟩ := hExtD q o1 hDq.1 ho1
          rw [hq] at ho2'; cases ho2'
          by_cases hsk2 : o2.hdr.rc = lkRcStuckSt
          · exact Or.inl hsk2
          · right
            have haccQ := hacc1 q o1 ho1 hDq.1
            rcases haccQ with hsk1 | ⟨hpos1, hub1, heq1⟩
            · exact False.elim (by
                rcases hrc2 (2 ^ 31) (Or.inr hsk1) with ⟨hlt', hub'⟩ | hsk2''
                · omega
                · exact hsk2 hsk2'')
            · have hrcGt1 : lkRcGt (o1.hdr.rc.toNat - 1) o1.hdr.rc := Or.inl ⟨by omega, hub1⟩
              rcases hrc2 (o1.hdr.rc.toNat - 1) hrcGt1 with ⟨hge2, hub2⟩ | hsk2'
              · have hInDegEq : lkInDeg H_sub addrsD q = lkFreshMapRefs H0 H1 addrs1 q := by
                  dsimp only [addrsD]
                  rw [lkInDeg_filter_D (H_sub := H_sub) (H1 := H2) (D := D) (fun _ => rfl) addrs1 q]
                  unfold lkFreshMapRefs; congr 1
                  refine List.map_congr_left fun x hx => ?_
                  unfold lkFreshObjRefs
                  by_cases hx0 : H0 x = none
                  · obtain ⟨ox1, hox1⟩ := (hdom1 x).mpr hx
                    have hDx : D x := ⟨hx0, ox1, hox1⟩
                    obtain ⟨ox2, hox2, hpayx, _⟩ := hExtD x ox1 hx0 hox1
                    have hIsN : (H0 x).isNone = true := by rw [hx0]; rfl
                    rw [ite_eq_left hDx, ite_eq_left hIsN, hox2, hox1]; dsimp only; rw [hpayx]
                  · have hnDx : ¬ D x := fun h => hx0 h.1
                    have hIsNf : (H0 x).isNone = false := by
                      cases h : H0 x with
                      | none => exact absurd h hx0
                      | some _ => rfl
                    rw [ite_eq_right hnDx, ite_eq_right (by rw [hIsNf]; decide)]
                have hCnt : ([r] : List (BitVec 64)).count q = if q = r then 1 else 0 := by
                  by_cases hqr : q = r
                  · subst hqr; simp
                  · rw [ite_eq_right hqr, List.count_eq_zero]; simp [hqr]
                have hRex : R_ex q = o2.hdr.rc.toNat - o1.hdr.rc.toNat := by
                  dsimp only [R_ex]; rw [dite_eq_left hDq, ho1, hq]; exact ite_eq_right hsk2
                simp only [List.count_nil, lkFreshMapRefs, List.map_nil, List.sum_nil,
                  Nat.add_zero] at heq1
                have heq1' : o1.hdr.rc.toNat =
                    (if q = r then 1 else 0) + lkFreshMapRefs H0 H1 addrs1 q := by
                  rw [← hCnt]; exact heq1
                rw [hInDegEq]; unfold rcAdd1; rw [hRex]
                exact ⟨by omega, by omega, hub2⟩
              · exact False.elim (hsk2 hsk2')
        · rw [ite_eq_right hDq] at hq; cases hq
      have hSubR : H_sub r = some eo2 := by dsimp only [H_sub]; rw [ite_eq_left hDr]; exact hH2r
      have hDropSub := lkRcAcc_drop_oom_safe hwfSub hndSub hAccSub hSubR hlast
      have hRel0 : FreshSubAgree D H2 (H_sub.erase r) (H2.erase r) := by
        refine freshSubAgree_erase ⟨fun p hDp => by dsimp only [H_sub]; rw [ite_eq_left hDp],
          fun _ _ => rfl, fun p hnDp => by dsimp only [H_sub]; rw [ite_eq_right hnDp],
          fun p obj hDp hp c hc => ?_⟩ hDr
        dsimp only [H_sub] at hp; rw [ite_eq_left hDp] at hp
        obtain ⟨o1, ho1⟩ := hDp.2; obtain ⟨o2, ho2, hpay2, _⟩ := hExtD p o1 hDp.1 ho1
        rw [hp] at ho2; cases ho2
        exact (hFresh.2.2.2.2.2.1 p o1 ho1 hDp.1).2.2.2.2.2 c (hpay2 ▸ hc)
      have hMod0 : FreshModInvB H2 S_prot r (H2.erase r) :=
        freshModInvB_erase (fun _ => Or.inl rfl) (TwoZoneReach.root rfl)
          (fun hS => hDisj r hS hDr)
          (fun o0 ho0 hsk => by
            rw [hH2r] at ho0; cases ho0; rw [hsk] at hlast
            simp [lkRcIsLastRef, lkRcStuckSt, lkRcLastMt] at hlast)
      have hEdgeD : ∀ q o2, D q → HeapReach H1 (fun x => x = r) q → H2 q = some o2 →
          ∀ c ∈ o2.pay.children, TwoZoneEdge H1 LkPersistMap.empty q c ∧
            TwoZoneEdge H2 LkPersistMap.empty q c := by
        intro q o2 hDq hR1q hq c hc
        obtain ⟨o1, ho1⟩ := hDq.2
        obtain ⟨o2', ho2', hpay2, ht2, hoth2, _, _⟩ := hExtD q o1 hDq.1 ho1
        rw [hq] at ho2'; cases ho2'
        have hw1 := hPayWf1 q o1 ho1
        have hc1 : c ∈ o1.pay.children := hpay2 ▸ hc
        have hca := hCtorArr1 q o1 hDq.1 ho1 hR1q c hc1
        obtain ⟨hq0, hqns⟩ := hwf2 q o2 hq
        refine ⟨twoZoneEdge_of_ctorOrArray_b hwf1 ho1 hw1 hca hc1, ?_⟩
        rcases hca with ⟨objs, sc, hp1⟩ | ⟨arrCap, elems, hp1⟩
        · have hp2 : o2.pay = .ctor objs sc := hpay2.trans hp1
          rw [hp1] at hw1; rw [hp2] at hc
          exact Or.inl ⟨o2.hdr.tag.toNat, objs, sc,
            ⟨hq0, hqns, Or.inl ⟨o2, hq, rfl, by rw [hoth2]; exact hw1.2.1, hp2⟩⟩, hc⟩
        · have hp2 : o2.pay = .array arrCap elems := hpay2.trans hp1
          rw [hp1] at hw1; rw [hp2] at hc
          exact Or.inr ⟨elems,
            ⟨hq0, hqns, Or.inl ⟨o2, arrCap, hq, by rw [ht2]; exact hw1.1, hp2⟩⟩, hc⟩
      have hDropAll := lkWorklistDropOomSafe_freshMod hDisj hEdgeD _ hRel0 hMod0 hDr
        (TwoZoneReach.root rfl) (TwoZoneReach.root rfl) ⟨eo2, hH2r, rfl⟩
        (fun c hc => (hFresh.2.2.2.2.2.1 r eo1 hH1r hrFresh).2.2.2.2.2 c (hpayR ▸ hc))
        (fun _ _ h => by cases h) hDropSub
      exact Or.inr (Or.inr (Or.inr ⟨eo2, _, hH2r, hlast,
        lkWorklistDropOomSafe_mono_b (fun _ => freshModInvB_to_decStep hH2r hlast) _ hDropAll⟩))
    · have hgt1 : lkRcGt 1 eo2.hdr.rc := by
        have hrc0 : lkRcGt 0 eo2.hdr.rc := by
          rcases hacc1 r eo1 hH1r hrFresh with hsk1 | ⟨hpos1, hub1, _⟩
          · exact hrcR 0 (Or.inr hsk1)
          · exact hrcR 0 (Or.inl ⟨hpos1, hub1⟩)
        rcases hrc0 with ⟨hlt, hub⟩ | hsk
        · have hne1 : eo2.hdr.rc ≠ 1#32 := fun h1 => hlast (by simp [lkRcIsLastRef, h1])
          exact Or.inl ⟨by
            have : eo2.hdr.rc.toNat ≠ 1 := fun ht => hne1 (BitVec.eq_of_toNat_eq ht); omega, hub⟩
        · exact Or.inr hsk
      exact Or.inr (Or.inr (Or.inl ⟨eo2, hH2r, hgt1⟩))

private theorem heapReach_back_H0_b {H0 H' : LkHeapMap} {R : BitVec 64 → Prop}
    (hnd0 : LkHeapNoDanglingH H0) (hext : LkHeapExt H0 H')
    (hR : ∀ p, R p → LkLiveObjAtH H0 p) :
    ∀ {p : BitVec 64}, HeapReach H' R p → HeapReach H0 R p := by
  intro p hp; induction hp with
  | root hrt => exact TwoZoneReach.root hrt
  | step _ he ih =>
    have hLivePrev := reach_in_H0_of_noDangling_b hnd0 (LkHeapLe.refl H0) hR _ ih
    rcases he with ⟨tag, objs, sc, ⟨hp0', hpns', ⟨o2, ho2, ht2, ho2', hpay2⟩ | ⟨_, hp', _⟩⟩, hmem⟩ |
        ⟨elems, ⟨hp0', hpns', ⟨o2, arrCap, ho2, ht2, hpay2⟩ | ⟨_, _, _, hp', _⟩⟩, hmem⟩
    · rcases hLivePrev with h0 | hsc | ⟨o0, ho0⟩
      · exact False.elim (hp0' h0)
      · rw [hpns'] at hsc; cases hsc
      · obtain ⟨o2', ho2'', hpay', ht', ho'', _⟩ := hext.1 _ o0 trivial ho0
        rw [ho2] at ho2''; cases ho2''
        exact TwoZoneReach.step ih (Or.inl ⟨tag, objs, sc,
          ⟨hp0', hpns', Or.inl ⟨o0, ho0, (congrArg BitVec.toNat ht').symm.trans ht2,
            (congrArg BitVec.toNat ho'').symm.trans ho2', hpay'.symm.trans hpay2⟩⟩, hmem⟩)
    · cases hp'
    · rcases hLivePrev with h0 | hsc | ⟨o0, ho0⟩
      · exact False.elim (hp0' h0)
      · rw [hpns'] at hsc; cases hsc
      · obtain ⟨o2', ho2'', hpay', ht', _, _⟩ := hext.1 _ o0 trivial ho0
        rw [ho2] at ho2''; cases ho2''
        exact TwoZoneReach.step ih (Or.inr ⟨elems,
          ⟨hp0', hpns', Or.inl ⟨o0, arrCap, ho0, (congrArg BitVec.toNat ht').symm.trans ht2,
            hpay'.symm.trans hpay2⟩⟩, hmem⟩)
    · cases hp'

private theorem heapReach_split_r_b {H' : LkHeapMap} {S0 : BitVec 64 → Prop}
    {rest hs2 : List (BitVec 64)} {r : BitVec 64} :
    ∀ {p : BitVec 64}, HeapReach H' (fun q => S0 q ∨ ∃ x ∈ rest ++ r :: hs2, q = x) p →
      HeapReach H' (fun q => S0 q ∨ ∃ x ∈ rest ++ hs2, q = x) p ∨
        HeapReach H' (fun q => q = r) p := by
  intro p hp; induction hp with
  | root hrt =>
    rcases hrt with hS | ⟨x, hx, hxp⟩
    · exact Or.inl (TwoZoneReach.root (Or.inl hS))
    · subst hxp
      rcases List.mem_append.mp hx with h1 | h2
      · exact Or.inl (TwoZoneReach.root (Or.inr ⟨_, List.mem_append_left _ h1, rfl⟩))
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact Or.inr (TwoZoneReach.root rfl)
        · exact Or.inl (TwoZoneReach.root (Or.inr ⟨_, List.mem_append_right _ h2', rfl⟩))
  | step _ he ih =>
    exact ih.elim (fun h1 => Or.inl (TwoZoneReach.step h1 he))
      (fun h2 => Or.inr (TwoZoneReach.step h2 he))

private theorem lkFreshRcOk_insert_handles {H0Base H1 : LkHeapMap} {r : BitVec 64}
    (hwf1 : LkHeapWf H1) (hFresh : LkFreshRcOk H0Base H1 [r])
    (hPayWf1 : ∀ q o, H1 q = some o → o.pay.Wf o.hdr o.cap)
    (hCtorArr1 : ∀ q o, H0Base q = none → H1 q = some o → HeapReach H1 (fun x => x = r) q →
      ∀ c ∈ o.pay.children, (∃ objs sc, o.pay = .ctor objs sc) ∨ (∃ ac es, o.pay = .array ac es))
    (hs1 hs2 : List (BitVec 64)) :
    ∀ {H0 Hcur : LkHeapMap} {S0 : BitVec 64 → Prop},
      LkHeapWf H0 → LkHeapNoDanglingH H0 →
      (∀ p, H0 p ≠ none → H0Base p ≠ none) →
      LkHeapExt H0 Hcur →
      (∀ q o1, H0Base q = none → H1 q = some o1 →
        ∃ o2, Hcur q = some o2 ∧ o2.pay = o1.pay ∧ o2.hdr.tag = o1.hdr.tag ∧
          o2.hdr.other = o1.hdr.other ∧ o2.hdr.csSz = o1.hdr.csSz ∧
          ∀ n, lkRcGt n o1.hdr.rc → lkRcGt n o2.hdr.rc) →
      LiveFootprint H0 S0 →
      (∀ x ∈ hs1 ++ hs2, LkLiveObjAtH H0 x) →
      LkHandlesSafe H0 S0 (hs1 ++ hs2) →
      LkHandlesSafe Hcur S0 (hs1 ++ r :: hs2) := by
  induction hs1 with
  | nil =>
    intro H0 Hcur S0 hwf0 hnd0 hSub0 hext0C hExtD hfp0 hLive2 hSafe H2 hwf2 hnd2 hextC2
    have hext02 := hext0C.trans hextC2
    have hExtD2 : ∀ q o1, H0Base q = none → H1 q = some o1 →
        ∃ o2, H2 q = some o2 ∧ o2.pay = o1.pay ∧ o2.hdr.tag = o1.hdr.tag ∧
          o2.hdr.other = o1.hdr.other ∧ o2.hdr.csSz = o1.hdr.csSz ∧
          ∀ n, lkRcGt n o1.hdr.rc → lkRcGt n o2.hdr.rc := by
      intro q o1 hq0 hq1
      obtain ⟨oc, hoc, hpayC, htC, hoC, hcsC, hrcC⟩ := hExtD q o1 hq0 hq1
      obtain ⟨o2, ho2, hpay2, ht2, ho2', hcs2⟩ := hextC2.1 q oc trivial hoc
      exact ⟨o2, ho2, hpay2.trans hpayC, ht2.trans htC, ho2'.trans hoC, hcs2.trans hcsC,
        fun n hn => hextC2.2 q oc o2 n hoc ho2 (hrcC n hn)⟩
    have hNotD_live0 : ∀ p, LkLiveObjAtH H0 p → ¬ (H0Base p = none ∧ ∃ o1, H1 p = some o1) := by
      intro p hp ⟨hp0, o1, ho1⟩
      rcases hp with rfl | hsc | ⟨o0, ho0⟩
      · exact (hFresh.2.2.2.2.2.1 0#64 o1 ho1 hp0).1 rfl
      · rw [(hFresh.2.2.2.2.2.1 p o1 ho1 hp0).2.1] at hsc; cases hsc
      · exact hSub0 p (by simp [ho0]) hp0
    have hDisj : ∀ p, HeapReach H2 (fun q => S0 q ∨ ∃ x ∈ hs2, q = x) p →
        ¬ (H0Base p = none ∧ ∃ o1, H1 p = some o1) := fun p hp =>
      hNotD_live0 p (reach_in_H0_of_noDangling_b hnd0 hext02.1
        (fun q hq => hq.elim (hfp0.2 q) (fun ⟨x, hx, hqx⟩ => hqx ▸ hLive2 x hx)) p hp)
    refine ⟨lkFreshRcOk_dropSafe_on_ext hwf1 hwf2 hFresh hPayWf1 hCtorArr1 hExtD2 hDisj,
      fun H' _ _ hst => ?_⟩
    have hext0' : LkHeapExt H0 H' := by
      have hnrAll : ∀ p o0, H0 p = some o0 → ¬ HeapReach H2 (fun q => q = r) p :=
        fun p o0 hp0 hr => by
        have hSubReach : ∀ q, HeapReach H2 (fun x => x = r) q →
            q = 0#64 ∨ isTaggedScalar q = true ∨ (H0Base q = none ∧ ∃ o1, H1 q = some o1) := by
          intro q hq; induction hq with
          | root hrt => rw [hrt]; exact hFresh.2.2.2.2.2.2.2.2.1 r List.mem_cons_self
          | step _ he ih =>
            rcases he with ⟨_, objs, _, ⟨hp0', hpns', ⟨o2, ho2, _, _, hpay2⟩ | ⟨_, hp', _⟩⟩, hmem⟩ |
                ⟨elems, ⟨hp0', hpns', ⟨o2, _, ho2, _, hpay2⟩ | ⟨_, _, _, hp', _⟩⟩, hmem⟩
            · rcases ih with h0 | hsc | ⟨h0b, o1, ho1⟩
              · exact False.elim (hp0' h0)
              · rw [hpns'] at hsc; cases hsc
              · obtain ⟨o2', ho2', hpay', _⟩ := hExtD2 _ o1 h0b ho1
                rw [ho2] at ho2'; cases ho2'
                exact (hFresh.2.2.2.2.2.1 _ o1 ho1 h0b).2.2.2.2.2 _
                  (by rw [← hpay', hpay2]; exact hmem)
            · cases hp'
            · rcases ih with h0 | hsc | ⟨h0b, o1, ho1⟩
              · exact False.elim (hp0' h0)
              · rw [hpns'] at hsc; cases hsc
              · obtain ⟨o2', ho2', hpay', _⟩ := hExtD2 _ o1 h0b ho1
                rw [ho2] at ho2'; cases ho2'
                exact (hFresh.2.2.2.2.2.1 _ o1 ho1 h0b).2.2.2.2.2 _
                  (by rw [← hpay', hpay2]; exact hmem)
            · cases hp'
        rcases hSubReach p hr with rfl | hsc | ⟨hb0, _⟩
        · exact (hwf0 0#64 o0 hp0).1 rfl
        · rw [(hwf0 p o0 hp0).2] at hsc; cases hsc
        · exact hSub0 p (by simp [hp0]) hb0
      refine ⟨fun p o0 _ hp0 => ?_, fun p o0 o' _ hp0 hp' hrc => ?_⟩
      · obtain ⟨o2, ho2, hpay, ht, ho, hcs⟩ := hext02.1 p o0 trivial hp0
        exact ⟨o2, hst.2.2.1 p o2 ho2 (hnrAll p o0 hp0), hpay, ht, ho, hcs⟩
      · obtain ⟨o2, ho2, _⟩ := hext02.1 p o0 trivial hp0
        have heq := hst.2.2.1 p o2 ho2 (hnrAll p o0 hp0)
        have hEqO : o' = o2 := Option.some.inj (hp'.symm.trans heq)
        subst hEqO; exact hext02.2 p o0 o' _ hp0 ho2 hrc
    exact lkHandlesSafe_mono_ext hext0' hSafe
  | cons a rest ih =>
    intro H0 Hcur S0 hwf0 hnd0 hSub0 hext0C hExtD hfp0 hLiveAll hSafe H' hwf' hnd' hextC'
    have hext0' := hext0C.trans hextC'
    let Hclean : LkHeapMap := fun p => match H0 p with | none => none | some _ => H' p
    have hext0C' : LkHeapExt H0 Hclean := by
      refine ⟨fun p o0 _ hp0 => ?_, fun p o0 o' _ hp0 hp' hrc => ?_⟩
      · obtain ⟨o', hp', rest'⟩ := hext0'.1 p o0 trivial hp0
        exact ⟨o', by dsimp only [Hclean]; rw [hp0]; exact hp', rest'⟩
      · dsimp only [Hclean] at hp'; rw [hp0] at hp'; exact hext0'.2 p o0 o' _ hp0 hp' hrc
    have hextCl' : LkHeapExt Hclean H' :=
      ⟨fun p o _ hp => by
          dsimp only [Hclean] at hp; cases h0 : H0 p with
          | none => rw [h0] at hp; cases hp
          | some _ => rw [h0] at hp; exact ⟨o, hp, rfl, rfl, rfl, rfl⟩,
       fun p o o' _ hp hp' hrc => by
          dsimp only [Hclean] at hp; cases h0 : H0 p with
          | none => rw [h0] at hp; cases hp
          | some _ => rw [h0] at hp; dsimp only at hp; rw [hp] at hp'; cases hp'; exact hrc⟩
    have hwfC : LkHeapWf Hclean := fun p o hp => by
      dsimp only [Hclean] at hp; cases h0 : H0 p with
      | none => rw [h0] at hp; cases hp
      | some _ => rw [h0] at hp; exact hwf' p o hp
    have hndC : LkHeapNoDanglingH Hclean := fun q o hq c hc => by
      dsimp only [Hclean] at hq; cases h0 : H0 q with
      | none => rw [h0] at hq; cases hq
      | some o0 =>
        rw [h0] at hq; dsimp only at hq
        obtain ⟨o', hq', hpay', _⟩ := hext0'.1 q o0 trivial h0
        rw [hq] at hq'; cases hq'
        rcases hnd0 q o0 h0 c (hpay' ▸ hc) with rfl | hsc | ⟨oc0, hoc0⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hsc)
        · obtain ⟨oc', hoc', _⟩ := hext0'.1 c oc0 trivial hoc0
          exact Or.inr (Or.inr ⟨oc', by dsimp only [Hclean]; rw [hoc0]; exact hoc'⟩)
    have h0step := hSafe Hclean hwfC hndC hext0C'
    have hLiveA : LkLiveObjAtH H0 a := hLiveAll a List.mem_cons_self
    have hRestLive0 : ∀ x ∈ rest ++ hs2, LkLiveObjAtH H0 x :=
      fun x hx => hLiveAll x (List.mem_cons_of_mem a hx)
    have hRa' : ∀ p, HeapReach H' (fun q => q = a) p → LkLiveObjAtH H0 p :=
      reach_in_H0_of_noDangling_b hnd0 hext0'.1 (fun _ h => h ▸ hLiveA)
    have hDropA : LkDecDropSafe H' (HeapReach H' (fun p => S0 p ∨ ∃ x ∈ rest ++ r :: hs2, p = x))
        a := by
      rcases h0step.1 with rfl | hsc | ⟨obj, hA, hgt1⟩ | ⟨eoA, steps, hA, hlast, hdrop⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · obtain ⟨obj', hA', _⟩ := hextCl'.1 a obj trivial hA
        exact Or.inr (Or.inr (Or.inl ⟨obj', hA', hextCl'.2 a obj obj' 1 hA hA' hgt1⟩))
      · have hDa : H0 a ≠ none := by
          dsimp only [Hclean] at hA; cases h0 : H0 a with
          | none => rw [h0] at hA; cases hA
          | some _ => simp
        have hA' : H' a = some eoA := by
          dsimp only [Hclean] at hA; cases h0 : H0 a with
          | none => exact absurd h0 hDa
          | some _ => rw [h0] at hA; exact hA
        have hrel0 : FreshSubAgree (fun p => H0 p ≠ none) H' (Hclean.erase a) (H'.erase a) :=
          freshSubAgree_erase
            ⟨fun p hDp => by
                dsimp only [Hclean]; cases h0 : H0 p with
                | none => exact absurd h0 hDp
                | some _ => rfl,
             fun _ _ => rfl,
             fun p hnDp => by
                dsimp only [Hclean]; cases h0 : H0 p with
                | none => rfl
                | some _ => exact absurd (by simp [h0]) hnDp,
             fun p obj hDp hp c hc => by
                dsimp only [Hclean] at hp; cases h0 : H0 p with
                | none => exact absurd h0 hDp
                | some o0 =>
                  rw [h0] at hp; dsimp only at hp
                  obtain ⟨o', hp', hpay', _⟩ := hext0'.1 p o0 trivial h0
                  rw [hp] at hp'; cases hp'
                  rcases hnd0 p o0 h0 c (hpay' ▸ hc) with rfl | hsc | ⟨oc0, hoc0⟩
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl hsc)
                  · exact Or.inr (Or.inr (by simp [hoc0]))⟩ hDa
        have hPost : ∀ Hc' Hall', FreshSubAgree (fun p => H0 p ≠ none) H' Hc' Hall' →
            LkDecStep (HeapReach Hclean (fun p => S0 p ∨ ∃ x ∈ rest ++ hs2, p = x)) a Hclean Hc' →
            LkDecStep (HeapReach H' (fun p => S0 p ∨ ∃ x ∈ rest ++ r :: hs2, p = x))
              a H' Hall' := by
          intro Hc' Hall' hrel hstC
          have hSplitR : ∀ p, HeapReach H' (fun q => S0 q ∨ ∃ x ∈ rest ++ r :: hs2, q = x) p →
              H0 p ≠ none → HeapReach Hclean (fun q => S0 q ∨ ∃ x ∈ rest ++ hs2, q = x) p := by
            intro p hp hp0
            have hNotFromR : ∀ q, HeapReach H' (fun x => x = r) q → H0 q = none := by
              intro q hq
              have hExtD' : ∀ w ow1, H0Base w = none → H1 w = some ow1 →
                  ∃ ow2, H' w = some ow2 ∧ ow2.pay = ow1.pay := fun w ow1 hw0 hw1 => by
                obtain ⟨oc, hoc, hpC, _⟩ := hExtD w ow1 hw0 hw1
                obtain ⟨ow2, how2, hp2, _⟩ := hextC'.1 w oc trivial hoc
                exact ⟨ow2, how2, hp2.trans hpC⟩
              have hSubR : ∀ w, HeapReach H' (fun x => x = r) w →
                  w = 0#64 ∨ isTaggedScalar w = true ∨
                    (H0Base w = none ∧ ∃ ow1, H1 w = some ow1) := by
                intro w hw; induction hw with
                | root hrt => rw [hrt]; exact hFresh.2.2.2.2.2.2.2.2.1 r List.mem_cons_self
                | step _ he ihw =>
                  rcases he with
                      ⟨_, objs, _, ⟨hp0', hpns', ⟨o2, ho2, _, _, hpay2⟩ | ⟨_, hp', _⟩⟩, hmem⟩ |
                      ⟨elems, ⟨hp0', hpns', ⟨o2, _, ho2, _, hpay2⟩ | ⟨_, _, _, hp', _⟩⟩, hmem⟩
                  · rcases ihw with h0 | hsc | ⟨h0b, o1, ho1⟩
                    · exact False.elim (hp0' h0)
                    · rw [hpns'] at hsc; cases hsc
                    · obtain ⟨o2', ho2', hpay'⟩ := hExtD' _ o1 h0b ho1
                      rw [ho2] at ho2'; cases ho2'
                      exact (hFresh.2.2.2.2.2.1 _ o1 ho1 h0b).2.2.2.2.2 _
                        (by rw [← hpay', hpay2]; exact hmem)
                  · cases hp'
                  · rcases ihw with h0 | hsc | ⟨h0b, o1, ho1⟩
                    · exact False.elim (hp0' h0)
                    · rw [hpns'] at hsc; cases hsc
                    · obtain ⟨o2', ho2', hpay'⟩ := hExtD' _ o1 h0b ho1
                      rw [ho2] at ho2'; cases ho2'
                      exact (hFresh.2.2.2.2.2.1 _ o1 ho1 h0b).2.2.2.2.2 _
                        (by rw [← hpay', hpay2]; exact hmem)
                  · cases hp'
              rcases hSubR q hq with rfl | hsc | ⟨hb0, _⟩
              · cases h : H0 0#64 with
                | none => rfl
                | some o => exact False.elim ((hwf0 0#64 o h).1 rfl)
              · cases h : H0 q with
                | none => rfl
                | some o => rw [(hwf0 q o h).2] at hsc; cases hsc
              · cases h : H0 q with
                | none => rfl
                | some o => exact False.elim (hSub0 q (by simp [h]) hb0)
            have hIn1 := (heapReach_split_r_b hp).resolve_right fun hrr => hp0 (hNotFromR p hrr)
            have hBack0 := heapReach_back_H0_b hnd0 hext0'
              (fun q hq => hq.elim (hfp0.2 q) (fun ⟨x, hx, hqx⟩ => hqx ▸ hRestLive0 x hx)) hIn1
            exact heapReach_fwd_of_leOn hext0C'.1.to_on (fun _ h => h) hBack0
          refine ⟨fun p o hpS hp => ?_, fun p o o' hp hp' => ?_, fun p obj hp hnr => ?_,
            fun oA hObjA hgt1 => ?_, fun p obj hp hst => ?_⟩
          · by_cases hDp : H0 p ≠ none
            · have hpC : Hclean p = some o := by
                dsimp only [Hclean]; cases h0 : H0 p with
                | none => exact absurd h0 hDp
                | some _ => exact hp
              obtain ⟨o', hpC', rest'⟩ := hstC.1 p o (hSplitR p hpS hDp) hpC
              exact ⟨o', (hrel.1 p hDp).trans hpC', rest'⟩
            · exact ⟨o, (hrel.2.1 p hDp).trans hp, rfl, rfl, rfl, rfl⟩
          · by_cases hDp : H0 p ≠ none
            · have hpC : Hclean p = some o := by
                dsimp only [Hclean]; cases h0 : H0 p with
                | none => exact absurd h0 hDp
                | some _ => exact hp
              exact hstC.2.1 p o o' hpC ((hrel.1 p hDp).symm.trans hp')
            · rw [hrel.2.1 p hDp, hp] at hp'; cases hp'; rfl
          · by_cases hDp : H0 p ≠ none
            · have hpC : Hclean p = some obj := by
                dsimp only [Hclean]; cases h0 : H0 p with
                | none => exact absurd h0 hDp
                | some _ => exact hp
              have hnrC : ¬ HeapReach Hclean (fun q => q = a) p := fun hrC =>
                hnr (heapReach_fwd_of_leOn hextCl'.1.to_on (fun _ h => h) hrC)
              exact (hrel.1 p hDp).trans (hstC.2.2.1 p obj hpC hnrC)
            · exact (hrel.2.1 p hDp).trans hp
          · rw [hA'] at hObjA; cases hObjA
            have hnl := UnivTcDefEqDeltaWpRc.lkRcGt_not_lastRef (Nat.le_refl 1) hgt1
            rw [hlast] at hnl; cases hnl
          · by_cases hDp : H0 p ≠ none
            · have hpC : Hclean p = some obj := by
                dsimp only [Hclean]; cases h0 : H0 p with
                | none => exact absurd h0 hDp
                | some _ => exact hp
              exact (hrel.1 p hDp).trans (hstC.2.2.2.2 p obj hpC hst)
            · exact (hrel.2.1 p hDp).trans hp
        exact Or.inr (Or.inr (Or.inr ⟨eoA, steps, hA', hlast,
          lkWorklistDropOomSafe_freshSub hPost steps hrel0
            (by
              dsimp only [Hclean] at hA; cases h0 : H0 a with
              | none => exact absurd h0 hDa
              | some o0 =>
                rw [h0] at hA; dsimp only at hA
                obtain ⟨o', hA'', hpay', _⟩ := hext0'.1 a o0 trivial h0
                rw [hA] at hA''; cases hA''
                intro c hc
                rcases hnd0 a o0 h0 c (hpay' ▸ hc) with rfl | hsc | ⟨oc0, hoc0⟩
                · exact Or.inl rfl
                · exact Or.inr (Or.inl hsc)
                · exact Or.inr (Or.inr (by simp [hoc0])))
            (fun _ _ h => by cases h) hdrop⟩))
    refine ⟨hDropA, fun H'' hwf'' hnd'' hst => ?_⟩
    let H''clean : LkHeapMap := fun p => match H0 p with | none => none | some _ => H'' p
    have hwf''C : LkHeapWf H''clean := fun p o hp => by
      dsimp only [H''clean] at hp; cases h0 : H0 p with
      | none => rw [h0] at hp; cases hp
      | some _ => rw [h0] at hp; exact hwf'' p o hp
    have hnd''C : LkHeapNoDanglingH H''clean := fun q o hq c hc => by
      dsimp only [H''clean] at hq; cases h0 : H0 q with
      | none => rw [h0] at hq; cases hq
      | some o0 =>
        rw [h0] at hq
        obtain ⟨o', hq', hp', _⟩ := hext0'.1 q o0 trivial h0
        have hpayEq : o.pay = o0.pay := (hst.2.1 q o' o hq' hq).trans hp'
        rw [hpayEq] at hc
        rcases hnd0 q o0 h0 c hc with rfl | hsc | ⟨oc, hoc⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hsc)
        · rcases hnd'' q o hq c (hpayEq.symm ▸ hc) with rfl | hsc | ⟨oc', hoc'⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hsc)
          · exact Or.inr (Or.inr ⟨oc', by dsimp only [H''clean]; rw [hoc]; exact hoc'⟩)
    have hstC : LkDecStep (HeapReach Hclean (fun p => S0 p ∨ ∃ x ∈ rest ++ hs2, p = x))
        a Hclean H''clean := by
      refine ⟨fun p o hSp hp => ?_, fun p o o' hp hp' => ?_,
        fun p o hp hnr => ?_, fun oA hA hgt1 => ?_, fun p o hp hst0 => ?_⟩
      · dsimp only [Hclean] at hp; cases h0 : H0 p with
        | none => rw [h0] at hp; cases hp
        | some _ =>
          rw [h0] at hp
          have hSp' : HeapReach H' (fun q => S0 q ∨ ∃ x ∈ rest ++ r :: hs2, q = x) p :=
            heapReach_fwd_of_leOn hextCl'.1.to_on
              (fun q hq => hq.elim Or.inl fun ⟨x, hx, hqx⟩ =>
                Or.inr ⟨x, by
                  rcases List.mem_append.mp hx with hx1 | hx2
                  · exact List.mem_append_left _ hx1
                  · exact List.mem_append_right _ (List.mem_cons_of_mem _ hx2), hqx⟩) hSp
          obtain ⟨o', hp', rest'⟩ := hst.1 p o hSp' hp
          exact ⟨o', by dsimp only [H''clean]; rw [h0]; exact hp', rest'⟩
      · dsimp only [Hclean] at hp; dsimp only [H''clean] at hp'; cases h0 : H0 p with
        | none => rw [h0] at hp; cases hp
        | some _ => rw [h0] at hp hp'; exact hst.2.1 p o o' hp hp'
      · dsimp only [Hclean] at hp; cases h0 : H0 p with
        | none => rw [h0] at hp; cases hp
        | some _ =>
          rw [h0] at hp
          have hnr' : ¬ HeapReach H' (fun q => q = a) p := fun hr' =>
            hnr (heapReach_fwd_of_leOn hext0C'.1.to_on (fun _ h => h)
              (heapReach_back_H0_b hnd0 hext0' (fun q (h : q = a) => h ▸ hLiveA) hr'))
          dsimp only [H''clean]; rw [h0]; exact hst.2.2.1 p o hp hnr'
      · dsimp only [Hclean] at hA; cases h0 : H0 a with
        | none => rw [h0] at hA; cases hA
        | some _ =>
          rw [h0] at hA
          obtain ⟨hother, oA', hA', hhdr'⟩ := hst.2.2.2.1 oA hA hgt1
          refine ⟨fun p o hne hp => ?_, oA', by dsimp only [H''clean]; rw [h0]; exact hA', hhdr'⟩
          dsimp only [Hclean] at hp; cases h0p : H0 p with
          | none => rw [h0p] at hp; cases hp
          | some _ => rw [h0p] at hp; dsimp only [H''clean]; rw [h0p]; exact hother p o hne hp
      · dsimp only [Hclean] at hp; cases h0 : H0 p with
        | none => rw [h0] at hp; cases hp
        | some _ => rw [h0] at hp; dsimp only [H''clean]; rw [h0]; exact hst.2.2.2.2 p o hp hst0
    have hhs'' := h0step.2 H''clean hwf''C hnd''C hstC
    have hext'' : LkHeapExt H''clean H'' :=
      ⟨fun p o _ ho => by
          dsimp only [H''clean] at ho; cases h0 : H0 p with
          | none => rw [h0] at ho; cases ho
          | some _ => rw [h0] at ho; exact ⟨o, ho, rfl, rfl, rfl, rfl⟩,
       fun p o o' _ ho ho' hrc => by
          dsimp only [H''clean] at ho; cases h0 : H0 p with
          | none => rw [h0] at ho; cases ho
          | some _ => rw [h0] at ho; dsimp only at ho; rw [ho] at ho'; cases ho'; exact hrc⟩
    have hExtD'' : ∀ q o1, H0Base q = none → H1 q = some o1 →
        ∃ o2, H'' q = some o2 ∧ o2.pay = o1.pay ∧ o2.hdr.tag = o1.hdr.tag ∧
          o2.hdr.other = o1.hdr.other ∧ o2.hdr.csSz = o1.hdr.csSz ∧
          ∀ n, lkRcGt n o1.hdr.rc → lkRcGt n o2.hdr.rc := by
      intro q o1 hq0 hq1
      obtain ⟨oc, hoc, hpC, htC, hoC, hcsC, hrcC⟩ := hExtD q o1 hq0 hq1
      obtain ⟨o', ho', hp', ht', ho'', hcs'⟩ := hextC'.1 q oc trivial hoc
      have hnrQ : ¬ HeapReach H' (fun x => x = a) q := fun hr => by
        rcases hRa' q hr with rfl | hsc | ⟨o0, ho0⟩
        · exact (hFresh.2.2.2.2.2.1 0#64 o1 hq1 hq0).1 rfl
        · rw [(hFresh.2.2.2.2.2.1 q o1 hq1 hq0).2.1] at hsc; cases hsc
        · exact hSub0 q (by simp [ho0]) hq0
      exact ⟨o', hst.2.2.1 q o' ho' hnrQ, hp'.trans hpC, ht'.trans htC, ho''.trans hoC,
        hcs'.trans hcsC, fun n hn => hextC'.2 q oc o' n hoc ho' (hrcC n hn)⟩
    have hle0''C :
        LkHeapLeOn (HeapReach H0 (fun p => S0 p ∨ ∃ x ∈ rest ++ hs2, p = x)) H0 H''clean :=
      LkHeapLeOn.trans hext0C'.1.to_on
        (LkHeapLeOn.anti
          (fun _ hp => heapReach_fwd_of_leOn hext0C'.1.to_on (fun _ h => h) hp) hstC.1)
    exact ih hwf''C hnd''C
      (fun p hp => by
        dsimp only [H''clean] at hp; cases h0 : H0 p with
        | none => rw [h0] at hp; exact absurd rfl hp
        | some _ => exact hSub0 p (by simp [h0]))
      hext'' hExtD''
      (liveFootprint_mono_on hfp0
        (LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hle0''C))
      (fun x hx =>
        lkLiveObjAtH_mono_on hle0''C (TwoZoneReach.root (Or.inr ⟨x, hx, rfl⟩)) (hRestLive0 x hx))
      hhs''

public section

/-- **General Unconditional `0`-`LkAllStuck` `FreshOwnedH` from `LkFreshRcOk`:**
For ANY self-contained fresh allocation `LkFreshRcOk H0 H1 [r]` (`lk_lit_type`,
`lk_str_lit_to_ctor`, etc.) with `H1` payloads well-formed (`hPayWf1`, extracted automatically
from `LkTwoZoneExtInv`) and reachable fresh nodes ctor/array (`hCtorArr1`, discharged for EVERY
`LiveExprIn` AST by `liveExprIn_ctorOnly_reach`), proves **BOTH `BorrowStepH S H0 H1` AND
`FreshOwnedH H0 H1 S r`** with **ZERO `LkAllStuck`**! -/
theorem freshOwnedH_of_lkFreshRcOk {H0 H1 : LkHeapMap} {S : BitVec 64 → Prop} {r : BitVec 64}
    (hwf0 : LkHeapWf H0) (hnd0 : LkHeapNoDanglingH H0) (hfpS : LiveFootprint H0 S)
    (hFresh : LkFreshRcOk H0 H1 [r])
    (hPayWf1 : ∀ q o, H1 q = some o → o.pay.Wf o.hdr o.cap)
    (hCtorArr1 : ∀ q o, H0 q = none → H1 q = some o → HeapReach H1 (fun x => x = r) q →
      ∀ c ∈ o.pay.children, (∃ objs sc, o.pay = .ctor objs sc) ∨ (∃ ac es, o.pay = .array ac es)) :
    BorrowStepH S H0 H1 ∧ FreshOwnedH H0 H1 S r := by
  have hext : LkHeapExt H0 H1 :=
    ⟨lkFreshRcOk_to_heapLe hFresh, fun p o o' _ hp hp' hrc => by
      have heq := (hFresh.1 p o hp).2.2; rw [hp'] at heq; cases heq; exact hrc⟩
  have hwf1 : LkHeapWf H1 := fun q o hq => by
    cases h0 : H0 q with
    | some o0 => exact hwf0 q o0 h0
    | none => exact ⟨(hFresh.2.2.2.2.2.1 q o hq h0).1, (hFresh.2.2.2.2.2.1 q o hq h0).2.1⟩
  have hNotD_S : ∀ p, S p → ¬ (H0 p = none ∧ ∃ o1, H1 p = some o1) := fun p hSp ⟨hp0, o1, ho1⟩ => by
    rcases hfpS.2 p hSp with rfl | hsc | ⟨o0, ho0⟩
    · exact (hFresh.2.2.2.2.2.1 0#64 o1 ho1 hp0).1 rfl
    · rw [(hFresh.2.2.2.2.2.1 p o1 ho1 hp0).2.1] at hsc; cases hsc
    · rw [hp0] at ho0; cases ho0
  have hDropS : LkDecDropSafe H1 S r :=
    lkFreshRcOk_dropSafe_on_ext hwf1 hwf1 hFresh hPayWf1 hCtorArr1
      (fun q o1 _ hq1 => ⟨o1, hq1, rfl, rfl, rfl, rfl, fun _ h => h⟩) hNotD_S
  have hIns : ∀ (S0 : BitVec 64 → Prop) (hs1 hs2 : List (BitVec 64)),
      LiveFootprint H0 S0 → (∀ p, S0 p → S p) → (∀ x ∈ hs1 ++ hs2, S x) →
      LkHandlesSafe H0 S0 (hs1 ++ hs2) → LkHandlesSafe H1 S0 (hs1 ++ r :: hs2) :=
    fun S0 hs1 hs2 hfp0 _ hhsS hSafe =>
      lkFreshRcOk_insert_handles hwf1 hFresh hPayWf1 hCtorArr1 hs1 hs2 hwf0 hnd0 (fun _ h => h)
        hext (fun q o1 _ hq1 => ⟨o1, hq1, rfl, rfl, rfl, rfl, fun _ h => h⟩)
        hfp0 (fun x hx => hfpS.2 x (hhsS x hx)) hSafe
  exact ⟨borrowStepH_of_heapExt hext, borrowStepH_of_heapExt hext, hDropS, hIns⟩

/-! ## 4. `LkAllStuck` No-Op Drop & Stealing-Constructor `ConsumingStep*H` Combinators -/

/-- Under `LkAllStuck H`, any list of handles live in `H` is unconditionally `LkHandlesSafe` in
any `LkHeapExt H Hcur`. -/
theorem lkHandlesSafe_of_allStuck_b {H : LkHeapMap} {S0 : BitVec 64 → Prop}
    (hStuck : LkAllStuck H) :
    ∀ {l : List (BitVec 64)} {Hcur : LkHeapMap},
      LkHeapExt H Hcur → (∀ x ∈ l, LkLiveObjAtH H x) → LkHandlesSafe Hcur S0 l
  | [], _, _, _ => trivial
  | a :: rest, Hcur, hextC, hAll => by
    intro H0 hwf0 _ hext0
    have hextH0 := hextC.trans hext0
    have hsk0 : ∀ p oH o0, H p = some oH → H0 p = some o0 → o0.hdr.rc = lkRcStuckSt :=
      fun p oH o0 hp hp0 => by
        rcases hextH0.2 p oH o0 (2 ^ 31) hp hp0 (Or.inr (hStuck p oH trivial hp)) with
            ⟨hlt, hub⟩ | hsk'
        · omega
        · exact hsk'
    have ha0 : a = 0#64 ∨ isTaggedScalar a = true ∨
        ∃ oa, H0 a = some oa ∧ oa.hdr.rc = lkRcStuckSt := by
      rcases hAll a List.mem_cons_self with rfl | hsc | ⟨oa, hoa⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · obtain ⟨oa0, hoa0, _⟩ := hextH0.1 a oa trivial hoa
        exact Or.inr (Or.inr ⟨oa0, hoa0, hsk0 a oa oa0 hoa hoa0⟩)
    refine ⟨?_, fun H1 _ _ hst => ?_⟩
    · rcases ha0 with rfl | hsc | ⟨oa, hoa, hsk⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · exact Or.inr (Or.inr (Or.inl ⟨oa, hoa, Or.inr hsk⟩))
    · have hextH1 : LkHeapExt H H1 := by
        refine ⟨fun p oH _ hp => ?_, fun p oH o1 _ hp hp1 _ => ?_⟩
        · obtain ⟨o0, ho0, hpay0, ht0, ho0', hcs0⟩ := hextH0.1 p oH trivial hp
          exact ⟨o0, hst.2.2.2.2 p o0 ho0 (hsk0 p oH o0 hp ho0), hpay0, ht0, ho0', hcs0⟩
        · obtain ⟨o0, ho0, _⟩ := hextH0.1 p oH trivial hp
          have heq := hst.2.2.2.2 p o0 ho0 (hsk0 p oH o0 hp ho0)
          have hEqO : o1 = o0 := Option.some.inj (hp1.symm.trans heq)
          subst hEqO; exact Or.inr (hsk0 p oH o1 hp ho0)
      exact lkHandlesSafe_of_allStuck_b hStuck hextH1 fun x hx => hAll x (List.mem_cons_of_mem _ hx)

/-- Under `LkAllStuck H`, `lk_dec(rt, o)` on ANY `LkLiveObjAtH H o` is a no-op `LkDecStep S o H H`.
-/
theorem lkDecStep_of_allStuck_noop {H : LkHeapMap} {S : BitVec 64 → Prop} {o : BitVec 64}
    (hStuck : LkAllStuck H) : LkDecStep S o H H := by
  refine ⟨LkHeapLeOn.refl S H, fun _ _ _ h1 h2 => (by rw [h1] at h2; cases h2; rfl),
    fun _ _ h _ => h, fun objA hA _ => ?_, fun _ _ h _ => h⟩
  have hsk := hStuck o objA trivial hA
  have hnoop : lkDecRc1 objA.hdr = objA.hdr := by
    unfold lkDecRc1; simp [hsk, lkRcStuckSt, lkRcStickyDrop]
  exact ⟨fun _ _ _ h => h, objA, hA, hnoop.symm⟩

/-- Under `LkAllStuck H`, inserting ANY fresh `rc = 1#32` constructor `eo` whose children are all
live in `H` (`∀ c ∈ eo.pay.children, LkLiveObjAtH H c`) yields **`BorrowStepH`**,
**`FreshOwnedH`**, **`ConsumingStep1H`**, **`Consuming2To1H`**, AND **`ConsumingStepListH`**
simultaneously! -/
theorem consumingStep_of_allStuck_freshCtor {H : LkHeapMap} {S : BitVec 64 → Prop}
    {r : BitVec 64} {eo : LkHeapObj}
    (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H) (hStuck : LkAllStuck H)
    (hfpS : LiveFootprint H S)
    (hr0 : r ≠ 0#64) (hrNs : isTaggedScalar r = false) (hfresh : H r = none)
    (hrc1 : eo.hdr.rc = 1#32) (hch : ∀ c ∈ eo.pay.children, LkLiveObjAtH H c) :
    let H' := H.insert r eo
    BorrowStepH S H H' ∧
    FreshOwnedH H H' S r ∧
    (∀ o, ConsumingStep1H S H H' o r) ∧
    (∀ a b, Consuming2To1H S H H' a b r) ∧
    (∀ cs, ConsumingStepListH S H H' cs r) := by
  intro H'
  have hext : LkHeapExt H H' := lkHeapExt_of_alloc hfresh
  have hDropR_ext : ∀ (H0 : LkHeapMap) (S_prot : BitVec 64 → Prop),
      LkHeapWf H0 → LkHeapExt H' H0 → (∀ p, S_prot p → LkLiveObjAtH H p) →
      LkDecDropSafe H0 S_prot r := by
    intro H0 S_prot hwf0 hext0 hProt
    have hextH0 := hext.trans hext0
    have hH'r : H' r = some eo := by simp [H', LkHeapMap.insert]
    obtain ⟨eo0, hH0r, hpay0, _, _, _⟩ := hext0.1 r eo trivial hH'r
    by_cases hlast : lkRcIsLastRef eo0.hdr.rc = true
    · have hnotProt : ¬ S_prot r := fun hSr => by
        rcases hProt r hSr with h0 | hsc | ⟨oH, hoH⟩
        · exact hr0 h0
        · rw [hrNs] at hsc; cases hsc
        · rw [hfresh] at hoH; cases hoH
      have hChNoop : ∀ (cs : List (BitVec 64))
          (P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop),
          (∀ c ∈ cs, LkLiveObjAtH H c) → P (H0.erase r) [] LkHeapMap.empty →
          LkDecChildrenOomPost LkPersistMap.empty (H0.erase r) [] LkHeapMap.empty cs P := by
        intro cs; induction cs with
        | nil => intro P _ hP; exact hP
        | cons c rest ih =>
          intro P hcs hP
          unfold LkDecChildrenOomPost LkDecChildOomPost
          rcases hcs c List.mem_cons_self with rfl | hsc | ⟨ocH, hocH⟩
          · rw [ite_eq_left (Or.inl rfl)]
            exact ih P (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) hP
          · rw [ite_eq_left (Or.inr hsc)]
            exact ih P (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) hP
          · by_cases hskip : c = 0#64 ∨ isTaggedScalar c = true
            · rw [ite_eq_left hskip]; exact ih P (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) hP
            · rw [ite_eq_right hskip]; dsimp only [LkPersistMap.empty]
              have hcr : c ≠ r := fun heq => by subst heq; rw [hfresh] at hocH; cases hocH
              obtain ⟨oc0, hoc0, _⟩ := hextH0.1 c ocH trivial hocH
              have hsk : oc0.hdr.rc = lkRcStuckSt := by
                rcases hextH0.2 c ocH oc0 (2 ^ 31) hocH hoc0 (Or.inr (hStuck c ocH trivial hocH))
                    with ⟨hlt, hub⟩ | hsk'
                · omega
                · exact hsk'
              have hEc : (H0.erase r) c = some oc0 := by simp [LkHeapMap.erase, hcr, hoc0]
              rw [hEc]; dsimp only
              have hnl : lkRcIsLastRef oc0.hdr.rc = false := by rw [hsk]; decide
              rw [ite_eq_right (by rw [hnl]; decide)]
              have hdecEq : (H0.erase r).decSharedAt c = H0.erase r := by
                funext q; unfold LkHeapMap.decSharedAt; rw [hEc]
                have hdec : lkDecRc1 oc0.hdr = oc0.hdr := by
                  unfold lkDecRc1; simp [hsk, lkRcStuckSt, lkRcStickyDrop]
                by_cases hqc : q = c
                · subst hqc; simp [LkHeapMap.insert, hdec, hEc]
                · simp [LkHeapMap.insert, hqc]
              rw [hdecEq]; exact ih P (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) hP
      have hStep : LkDecStep S_prot r H0 (H0.erase r) := by
        refine ⟨fun p o hpS hp0 => ?_, fun p o0 o' hp0 hp' => ?_, fun p o hp0 hnr => ?_,
          fun objA hA hgt => ?_, fun p o hp0 hsk => ?_⟩
        · have hpr : p ≠ r := fun heq => hnotProt (heq ▸ hpS)
          exact ⟨o, by simp [LkHeapMap.erase, hpr, hp0], rfl, rfl, rfl, rfl⟩
        · by_cases hpr : p = r
          · subst hpr; simp [LkHeapMap.erase] at hp'
          · simp only [LkHeapMap.erase, hpr, ↓reduceIte] at hp'; rw [hp0] at hp'; cases hp'; rfl
        · have hpr : p ≠ r := fun heq => hnr (heq ▸ TwoZoneReach.root rfl)
          simp [LkHeapMap.erase, hpr, hp0]
        · rw [hH0r] at hA; cases hA
          rcases hgt with ⟨hlt, hub⟩ | hsk
          · simp only [lkRcIsLastRef, lkRcLastMt, Bool.or_eq_true, beq_iff_eq] at hlast
            rcases hlast with h1 | hm
            · rw [h1] at hlt; simp at hlt
            · rw [hm] at hub; simp at hub
          · rw [hsk] at hlast; simp [lkRcIsLastRef, lkRcStuckSt, lkRcLastMt] at hlast
        · have hpr : p ≠ r := fun heq => by
            subst heq; rw [hH0r] at hp0; cases hp0; rw [hsk] at hlast
            simp [lkRcIsLastRef, lkRcStuckSt, lkRcLastMt] at hlast
          simp [LkHeapMap.erase, hpr, hp0]
      exact Or.inr (Or.inr (Or.inr ⟨eo0, 0, hH0r, hlast,
        hChNoop eo0.pay.children _ (fun c hc => hch c (hpay0 ▸ hc)) ⟨rfl, rfl, hStep⟩⟩))
    · have hgt1 : lkRcGt 1 eo0.hdr.rc := by
        have hrc0 : lkRcGt 0 eo0.hdr.rc :=
          hext0.2 r eo eo0 0 hH'r hH0r (Or.inl (by rw [hrc1]; exact ⟨by decide, by decide⟩))
        rcases hrc0 with ⟨hlt, hub⟩ | hsk
        · have hne1 : eo0.hdr.rc ≠ 1#32 := fun h1 => hlast (by simp [lkRcIsLastRef, h1])
          exact Or.inl ⟨by
            have : eo0.hdr.rc.toNat ≠ 1 := fun ht => hne1 (BitVec.eq_of_toNat_eq ht); omega, hub⟩
        · exact Or.inr hsk
      exact Or.inr (Or.inr (Or.inl ⟨eo0, hH0r, hgt1⟩))
  have hInsR : ∀ (S0 : BitVec 64 → Prop) (hs1 hs2 : List (BitVec 64)),
      (∀ p, S0 p → S p) → (∀ x ∈ hs1 ++ hs2, S x) →
      LkHandlesSafe H' S0 (hs1 ++ r :: hs2) := by
    intro S0 hs1 hs2 hS0 hhs
    have hPre : ∀ (l1 : List (BitVec 64)) (Hcur : LkHeapMap),
        LkHeapExt H' Hcur → (∀ x ∈ l1, S x) → LkHandlesSafe Hcur S0 (l1 ++ r :: hs2) := by
      intro l1; induction l1 with
      | nil =>
        intro Hcur hextC _ H0 hwf0 hnd0 hext0
        have hext'0 := hextC.trans hext0
        have hextH0 := hext.trans hext'0
        have hProt : ∀ p, HeapReach H0 (fun q => S0 q ∨ ∃ x ∈ hs2, q = x) p → LkLiveObjAtH H p :=
          reach_in_H0_of_noDangling_b hnd hextH0.1 fun q hq =>
            hq.elim (fun hS => hfpS.2 q (hS0 q hS))
              (fun ⟨x, hx, hqx⟩ => hqx ▸ hfpS.2 x (hhs x (List.mem_append_right _ hx)))
        refine ⟨hDropR_ext H0 _ hwf0 hext'0 hProt, fun H1 _ _ hst => ?_⟩
        have hextH1 : LkHeapExt H H1 := by
          refine ⟨fun p oH _ hp => ?_, fun p oH o1 _ hp hp1 _ => ?_⟩
          · obtain ⟨o0, ho0, hpay0, ht0, ho0', hcs0⟩ := hextH0.1 p oH trivial hp
            have hsk : o0.hdr.rc = lkRcStuckSt := by
              rcases hextH0.2 p oH o0 (2 ^ 31) hp ho0 (Or.inr (hStuck p oH trivial hp))
                  with ⟨hlt, hub⟩ | hsk'
              · omega
              · exact hsk'
            exact ⟨o0, hst.2.2.2.2 p o0 ho0 hsk, hpay0, ht0, ho0', hcs0⟩
          · obtain ⟨o0, ho0, _⟩ := hextH0.1 p oH trivial hp
            have hsk : o0.hdr.rc = lkRcStuckSt := by
              rcases hextH0.2 p oH o0 (2 ^ 31) hp ho0 (Or.inr (hStuck p oH trivial hp))
                  with ⟨hlt, hub⟩ | hsk'
              · omega
              · exact hsk'
            have heq := hst.2.2.2.2 p o0 ho0 hsk
            rw [heq] at hp1; cases hp1; exact Or.inr hsk
        exact lkHandlesSafe_of_allStuck_b hStuck hextH1 fun x hx =>
          hfpS.2 x (hhs x (List.mem_append_right _ hx))
      | cons a rest ih =>
        intro Hcur hextC hl1 H0 hwf0 _ hext0
        have hext'0 := hextC.trans hext0
        have hextH0 := hext.trans hext'0
        have hsk0 : ∀ p oH o0, H p = some oH → H0 p = some o0 → o0.hdr.rc = lkRcStuckSt :=
          fun p oH o0 hp hp0 => by
            rcases hextH0.2 p oH o0 (2 ^ 31) hp hp0 (Or.inr (hStuck p oH trivial hp))
                with ⟨hlt, hub⟩ | hsk'
            · omega
            · exact hsk'
        have ha0 : a = 0#64 ∨ isTaggedScalar a = true ∨
            ∃ oa, H0 a = some oa ∧ oa.hdr.rc = lkRcStuckSt := by
          rcases hfpS.2 a (hl1 a List.mem_cons_self) with rfl | hsc | ⟨oa, hoa⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hsc)
          · obtain ⟨oa0, hoa0, _⟩ := hextH0.1 a oa trivial hoa
            exact Or.inr (Or.inr ⟨oa0, hoa0, hsk0 a oa oa0 hoa hoa0⟩)
        refine ⟨?_, fun H1 _ _ hst => ?_⟩
        · rcases ha0 with rfl | hsc | ⟨oa, hoa, hsk⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hsc)
          · exact Or.inr (Or.inr (Or.inl ⟨oa, hoa, Or.inr hsk⟩))
        · have hext01 : LkHeapExt H0 H1 := by
            rcases ha0 with rfl | hsc | ⟨oa, hoa, hsk⟩
            · have hnone : H0 0#64 = none := by
                cases h : H0 0#64 with
                | none => rfl | some o => exact False.elim ((hwf0 0#64 o h).1 rfl)
              have hnr : ∀ q o, H0 q = some o → ¬ HeapReach H0 (fun x => x = 0#64) q :=
                fun q o hq hr => by
                have hgo : ∀ {w}, HeapReach H0 (fun x => x = 0#64) w → H0 w = none := by
                  intro w hw; induction hw with
                  | root hrt => subst hrt; exact hnone
                  | step _ hc ih' =>
                    rcases hc with ⟨_, _, _, ⟨_, _, ⟨o1, ho1, _⟩ | ⟨_, hp1, _⟩⟩, _⟩ |
                        ⟨_, ⟨_, _, ⟨o1, _, ho1, _⟩ | ⟨_, _, _, hp1, _⟩⟩, _⟩ <;>
                      (try cases hp1) <;> (rw [ih'] at ho1; cases ho1)
                rw [hgo hr] at hq; cases hq
              refine ⟨fun q o _ hq => ⟨o, hst.2.2.1 q o hq (hnr q o hq), rfl, rfl, rfl, rfl⟩,
                fun q o o' _ hq hq' hrc => ?_⟩
              have heq := hst.2.2.1 q o hq (hnr q o hq); rw [heq] at hq'; cases hq'; exact hrc
            · have hnone : H0 a = none := by
                cases h : H0 a with
                | none => rfl | some o => rw [(hwf0 a o h).2] at hsc; cases hsc
              have hnr : ∀ q o, H0 q = some o → ¬ HeapReach H0 (fun x => x = a) q :=
                fun q o hq hr => by
                have hgo : ∀ {w}, HeapReach H0 (fun x => x = a) w → H0 w = none := by
                  intro w hw; induction hw with
                  | root hrt => subst hrt; exact hnone
                  | step _ hc ih' =>
                    rcases hc with ⟨_, _, _, ⟨_, _, ⟨o1, ho1, _⟩ | ⟨_, hp1, _⟩⟩, _⟩ |
                        ⟨_, ⟨_, _, ⟨o1, _, ho1, _⟩ | ⟨_, _, _, hp1, _⟩⟩, _⟩ <;>
                      (try cases hp1) <;> (rw [ih'] at ho1; cases ho1)
                rw [hgo hr] at hq; cases hq
              refine ⟨fun q o _ hq => ⟨o, hst.2.2.1 q o hq (hnr q o hq), rfl, rfl, rfl, rfl⟩,
                fun q o o' _ hq hq' hrc => ?_⟩
              have heq := hst.2.2.1 q o hq (hnr q o hq); rw [heq] at hq'; cases hq'; exact hrc
            · obtain ⟨hNe, _, _, _⟩ := hst.2.2.2.1 oa hoa (Or.inr hsk)
              have hEqA := hst.2.2.2.2 a oa hoa hsk
              refine ⟨fun q o _ hq => ?_, fun q o o' _ hq hq' hrc => ?_⟩
              · by_cases hqa : q = a
                · subst hqa; rw [hoa] at hq; cases hq; exact ⟨oa, hEqA, rfl, rfl, rfl, rfl⟩
                · exact ⟨o, hNe q o hqa hq, rfl, rfl, rfl, rfl⟩
              · by_cases hqa : q = a
                · subst hqa; rw [hoa] at hq; cases hq; rw [hEqA] at hq'; cases hq'; exact hrc
                · have heq := hNe q o hqa hq; rw [heq] at hq'; cases hq'; exact hrc
          exact ih H1 (hext'0.trans hext01) (fun x hx => hl1 x (List.mem_cons_of_mem _ hx))
    exact hPre hs1 H' (LkHeapExt.refl H') fun x hx => hhs x (List.mem_append_left _ hx)
  have hwf' : LkHeapWf H' := fun q o hq => by
    by_cases hqr : q = r
    · subst hqr; exact ⟨hr0, hrNs⟩
    · simp only [H', LkHeapMap.insert, hqr, ↓reduceIte] at hq; exact hwf q o hq
  have hDropS : LkDecDropSafe H' S r :=
    hDropR_ext H' S hwf' (LkHeapExt.refl H') fun p hSp => hfpS.2 p hSp
  have hSafePlain : ∀ (S0 : BitVec 64 → Prop) (hs1 hs2 : List (BitVec 64)),
      (∀ x ∈ hs1 ++ hs2, S x) → LkHandlesSafe H' S0 (hs1 ++ hs2) := fun S0 hs1 hs2 hhs =>
    lkHandlesSafe_of_allStuck_b hStuck hext fun x hx => hfpS.2 x (hhs x hx)
  exact ⟨borrowStepH_of_heapExt hext,
    ⟨borrowStepH_of_heapExt hext, hDropS, fun S0 hs1 hs2 _ hS0 hhs _ => hInsR S0 hs1 hs2 hS0 hhs⟩,
    fun _ => ⟨hext.1.to_on, fun S0 hs1 hs2 _ hS0 hhs _ =>
      ⟨fun h => absurd h hr0, fun _ => hInsR S0 hs1 hs2 hS0 hhs, hSafePlain S0 hs1 hs2 hhs⟩⟩,
    fun _ _ => ⟨hext.1.to_on, fun S0 hs1 hs2 _ hS0 hhs _ =>
      ⟨fun h => absurd h hr0, fun _ => hInsR S0 hs1 hs2 hS0 hhs, hSafePlain S0 hs1 hs2 hhs⟩⟩,
    fun _ => ⟨hext.1.to_on, fun S0 hs1 hs2 _ hS0 hhs _ =>
      ⟨hSafePlain S0 hs1 hs2 hhs, fun _ => hInsR S0 hs1 hs2 hS0 hhs⟩⟩⟩

/-- Under `LkAllStuck H`, an OOM return (`r = 0#64`, `H' = H`) immediately satisfies
`ConsumingStep1H`, `Consuming2To1H`, AND `ConsumingStepListH`! -/
theorem consumingStep_of_allStuck_oom {H : LkHeapMap} {S : BitVec 64 → Prop}
    (hStuck : LkAllStuck H) (hfpS : LiveFootprint H S) :
    (∀ o, ConsumingStep1H S H H o 0#64) ∧
    (∀ a b, Consuming2To1H S H H a b 0#64) ∧
    (∀ cs, ConsumingStepListH S H H cs 0#64) := by
  have hPlain : ∀ (S0 : BitVec 64 → Prop) (hs1 hs2 : List (BitVec 64)),
      (∀ x ∈ hs1 ++ hs2, S x) → LkHandlesSafe H S0 (hs1 ++ hs2) := fun S0 hs1 hs2 hhs =>
    lkHandlesSafe_of_allStuck_b hStuck (LkHeapExt.refl H) fun x hx => hfpS.2 x (hhs x hx)
  exact ⟨fun _ => ⟨LkHeapLeOn.refl S H, fun S0 hs1 hs2 _ _ hhs _ =>
      ⟨fun _ => hPlain S0 hs1 hs2 hhs, fun h => absurd rfl h, hPlain S0 hs1 hs2 hhs⟩⟩,
    fun _ _ => ⟨LkHeapLeOn.refl S H, fun S0 hs1 hs2 _ _ hhs _ =>
      ⟨fun _ => hPlain S0 hs1 hs2 hhs, fun h => absurd rfl h, hPlain S0 hs1 hs2 hhs⟩⟩,
    fun _ => ⟨LkHeapLeOn.refl S H, fun S0 hs1 hs2 _ _ hhs _ =>
      ⟨hPlain S0 hs1 hs2 hhs, fun h => absurd rfl h⟩⟩⟩

/-- Every node reachable from a `LiveExprIn H r e` (with empty mdata, e.g. from `lk_lit_type` or
`lk_str_lit_to_ctor`) has only `.ctor` / empty-children payloads, discharging `hCtorArr1` of
`freshOwnedH_of_lkFreshRcOk` automatically! -/
theorem liveExprIn_ctorOnly_reach {H : LkHeapMap}
    (hwf : LkHeapWf H) (hemd : ∀ p e, LiveExprIn H p e → LkExprEmptyMData e) :
    ∀ {r : BitVec 64} {e : LkExpr}, LiveExprIn H r e →
      ∀ q o, H q = some o → HeapReach H (fun x => x = r) q →
        ∀ c ∈ o.pay.children,
          (∃ objs sc, o.pay = .ctor objs sc) ∨ (∃ ac es, o.pay = .array ac es) := by
  have hStep : ∀ {p q : BitVec 64} {objs : List (BitVec 64)} {tag : Nat} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty p tag objs sc →
      (∀ x ∈ objs, ∀ q o, H q = some o → HeapReach H (fun z => z = x) q →
        ∀ c ∈ o.pay.children,
          (∃ os s, o.pay = .ctor os s) ∨ (∃ ac es, o.pay = .array ac es)) →
      ∀ o, H q = some o → HeapReach H (fun z => z = p) q →
        ∀ c ∈ o.pay.children,
          (∃ os s, o.pay = .ctor os s) ∨ (∃ ac es, o.pay = .array ac es) := by
    intro p q objs tag sc hc hCh o hqo hr c hcm
    rcases hc with ⟨_, _, ⟨op, hop, _, _, hpayp⟩ | ⟨_, hp', _⟩⟩
    · have hSplit : ∀ {w}, HeapReach H (fun z => z = p) w →
          w = p ∨ ∃ x ∈ objs, HeapReach H (fun z => z = x) w := by
        intro w hw; induction hw with
        | root hrt => exact Or.inl hrt
        | step _ he ih =>
          rcases ih with rfl | ⟨x, hx, hrx⟩
          · rcases he with ⟨_, os', _, ⟨_, _, ⟨op', hop', _, _, hpay'⟩ | ⟨_, hp'', _⟩⟩, hmem⟩ |
                ⟨_, ⟨_, _, ⟨op', _, hop', _, hpay'⟩ | ⟨_, _, _, hp'', _⟩⟩, _⟩
            · rw [hop] at hop'; cases hop'; rw [hpayp] at hpay'; cases hpay'
              exact Or.inr ⟨_, hmem, TwoZoneReach.root rfl⟩
            · cases hp''
            · rw [hop] at hop'; cases hop'; rw [hpayp] at hpay'; cases hpay'
            · cases hp''
          · exact Or.inr ⟨x, hx, TwoZoneReach.step hrx he⟩
      rcases hSplit hr with rfl | ⟨x, hx, hrx⟩
      · rw [hop] at hqo; cases hqo; exact Or.inl ⟨objs, sc, hpayp⟩
      · exact hCh x hx q o hqo hrx c hcm
    · cases hp'
  have hScalar : ∀ {p q : BitVec 64}, (p = 0#64 ∨ isTaggedScalar p = true) →
      ∀ o, H q = some o → HeapReach H (fun z => z = p) q →
        ∀ c ∈ o.pay.children,
          (∃ os s, o.pay = .ctor os s) ∨ (∃ ac es, o.pay = .array ac es) := by
    intro p q hsc o hqo hr
    have hnone : H p = none := by
      cases h : H p with
      | none => rfl
      | some o0 =>
        rcases hsc with rfl | hs
        · exact False.elim ((hwf 0#64 o0 h).1 rfl)
        · rw [(hwf p o0 h).2] at hs; cases hs
    have hgo : ∀ {w}, HeapReach H (fun z => z = p) w → H w = none := by
      intro w hw; induction hw with
      | root hrt => rw [hrt]; exact hnone
      | step _ he ih =>
        rcases he with ⟨_, _, _, ⟨_, _, ⟨o1, ho1, _⟩ | ⟨_, hp1, _⟩⟩, _⟩ |
            ⟨_, ⟨_, _, ⟨o1, _, ho1, _⟩ | ⟨_, _, _, hp1, _⟩⟩, _⟩ <;>
          (try cases hp1) <;> (rw [ih] at ho1; cases ho1)
    rw [hgo hr] at hqo; cases hqo
  have hStr : ∀ {p s q o}, LiveStrIn H p s → H q = some o → HeapReach H (fun z => z = p) q →
      ∀ c ∈ o.pay.children,
        (∃ os s, o.pay = .ctor os s) ∨ (∃ ac es, o.pay = .array ac es) := by
    intro p s q o hs hqo hr c hcm
    rcases hs with ⟨_, _, _, ⟨os, _, _, _, hos, _, hpays, _⟩ | ⟨_, _, _, _, hp', _⟩⟩
    · have hEq : ∀ {w}, HeapReach H (fun z => z = p) w → w = p := by
        intro w hw; induction hw with
        | root hrt => exact hrt
        | step _ he ih =>
          subst ih
          rcases he with ⟨_, _, _, ⟨_, _, ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hp', _⟩⟩, _⟩ |
              ⟨_, ⟨_, _, ⟨o1, _, ho1, _, hp1⟩ | ⟨_, _, _, hp', _⟩⟩, _⟩ <;>
            (try cases hp') <;> (rw [hos] at ho1; cases ho1; rw [hpays] at hp1; cases hp1)
      rw [hEq hr, hos] at hqo; cases hqo; rw [hpays] at hcm; cases hcm
    · cases hp'
  have hNat : ∀ {p n q o}, LiveNatIn H p n → H q = some o → HeapReach H (fun z => z = p) q →
      ∀ c ∈ o.pay.children,
        (∃ os s, o.pay = .ctor os s) ∨ (∃ ac es, o.pay = .array ac es) := by
    intro p n q o hn hqo hr c hcm
    rcases hn with (⟨_, rfl⟩ | ⟨_, om, _, _, _, _, _, hom, _, hpaym, _⟩) | ⟨_, _, _, _, hp', _⟩
    · exact hScalar (Or.inr (UnivAlgLctxWpFreshCore.lkBox_isTaggedScalar_f _)) o hqo hr c hcm
    · have hEq : ∀ {w}, HeapReach H (fun z => z = p) w → w = p := by
        intro w hw; induction hw with
        | root hrt => exact hrt
        | step _ he ih =>
          subst ih
          rcases he with ⟨_, _, _, ⟨_, _, ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hp', _⟩⟩, _⟩ |
              ⟨_, ⟨_, _, ⟨o1, _, ho1, _, hp1⟩ | ⟨_, _, _, hp', _⟩⟩, _⟩ <;>
            (try cases hp') <;> (rw [hom] at ho1; cases ho1; rw [hpaym] at hp1; cases hp1)
      rw [hEq hr, hom] at hqo; cases hqo; rw [hpaym] at hcm; cases hcm
    · cases hp'
  have hName : ∀ {nm : LkName} {p q o}, LiveNameIn H p nm → H q = some o →
      HeapReach H (fun z => z = p) q → ∀ c ∈ o.pay.children,
        (∃ os s, o.pay = .ctor os s) ∨ (∃ ac es, o.pay = .array ac es) := by
    intro nm; induction nm with
    | anonymous =>
      intro p q o h hqo hr; rw [h] at hr; exact hScalar (p := 1#64) (Or.inr (by decide)) o hqo hr
    | str _ _ ih =>
      intro p q o ⟨pp, sp, hc, hp, hs⟩ hqo hr
      exact hStep hc (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact fun q o hq hr => ih hp hq hr
        · exact fun q o hq hr => hStr hs hq hr) o hqo hr
    | num _ _ ih =>
      intro p q o ⟨pp, np, hc, hp, hn⟩ hqo hr
      exact hStep hc (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact fun q o hq hr => ih hp hq hr
        · exact fun q o hq hr => hNat hn hq hr) o hqo hr
  have hLvl : ∀ {u : LkLevel} {p q o}, LiveLevelIn H p u → H q = some o →
      HeapReach H (fun z => z = p) q → ∀ c ∈ o.pay.children,
        (∃ os s, o.pay = .ctor os s) ∨ (∃ ac es, o.pay = .array ac es) := by
    intro u; induction u with
    | zero =>
      intro p q o h hqo hr; rw [h] at hr; exact hScalar (p := 1#64) (Or.inr (by decide)) o hqo hr
    | succ _ ih =>
      intro p q o ⟨up, hc, hu⟩ hqo hr
      exact hStep hc (fun x hx => by
        simp at hx; subst hx; exact fun q o hq hr => ih hu hq hr) o hqo hr
    | max _ _ ih1 ih2 | imax _ _ ih1 ih2 =>
      intro p q o ⟨p1, p2, hc, h1, h2⟩ hqo hr
      exact hStep hc (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact fun q o hq hr => ih1 h1 hq hr
        · exact fun q o hq hr => ih2 h2 hq hr) o hqo hr
    | param _ | mvar _ =>
      intro p q o ⟨np, hc, hn⟩ hqo hr
      exact hStep hc (fun x hx => by
        simp at hx; subst hx; exact fun q o hq hr => hName hn hq hr) o hqo hr
  have hLvls : ∀ {us : List LkLevel} {p q o}, LiveLevelsIn H p us → H q = some o →
      HeapReach H (fun z => z = p) q → ∀ c ∈ o.pay.children,
        (∃ os s, o.pay = .ctor os s) ∨ (∃ ac es, o.pay = .array ac es) := by
    intro us; induction us with
    | nil =>
      intro p q o h hqo hr; rw [h] at hr; exact hScalar (p := 1#64) (Or.inr (by decide)) o hqo hr
    | cons _ _ ih =>
      intro p q o ⟨hp, tp, hc, hu, ht⟩ hqo hr
      exact hStep hc (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact fun q o hq hr => hLvl hu hq hr
        · exact fun q o hq hr => ih ht hq hr) o hqo hr
  have hLit : ∀ {l : LkLiteral} {p q o}, LiveLitIn H p l → H q = some o →
      HeapReach H (fun z => z = p) q → ∀ c ∈ o.pay.children,
        (∃ os s, o.pay = .ctor os s) ∨ (∃ ac es, o.pay = .array ac es) := by
    intro l p q o hl hqo hr; cases l with
    | natVal _ =>
      rcases hl with ⟨np, hc, hn⟩
      exact hStep hc (fun x hx => by
        simp at hx; subst hx; exact fun q o hq hr => hNat hn hq hr) o hqo hr
    | strVal _ =>
      rcases hl with ⟨sp, hc, hs⟩
      exact hStep hc (fun x hx => by
        simp at hx; subst hx; exact fun q o hq hr => hStr hs hq hr) o hqo hr
  intro r e; induction e generalizing r with
  | bvar _ =>
    intro ⟨np, hc, hn, _⟩
    exact fun q o hq hr => hStep hc (fun x hx => by
      simp at hx; subst hx; exact fun q o hq hr => hNat hn hq hr) o hq hr
  | fvar _ | mvar _ =>
    intro ⟨np, hc, hn⟩
    exact fun q o hq hr => hStep hc (fun x hx => by
      simp at hx; subst hx; exact fun q o hq hr => hName hn hq hr) o hq hr
  | sort _ =>
    intro ⟨up, hc, hu, _⟩
    exact fun q o hq hr => hStep hc (fun x hx => by
      simp at hx; subst hx; exact fun q o hq hr => hLvl hu hq hr) o hq hr
  | const _ _ =>
    intro ⟨np, usp, hc, hn, hus, _⟩
    exact fun q o hq hr => hStep hc (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact fun q o hq hr => hName hn hq hr
      · exact fun q o hq hr => hLvls hus hq hr) o hq hr
  | app _ _ ihf iha =>
    intro ⟨fp, ap, hc, hf, ha⟩
    exact fun q o hq hr => hStep hc (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact fun q o hq hr => ihf hf q o hq hr
      · exact fun q o hq hr => iha ha q o hq hr) o hq hr
  | lam _ _ _ _ iht ihb | forallE _ _ _ _ iht ihb =>
    intro ⟨np, tp, bp, hc, hn, ht, hb⟩
    exact fun q o hq hr => hStep hc (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact fun q o hq hr => hName hn hq hr
      · exact fun q o hq hr => iht ht q o hq hr
      · exact fun q o hq hr => ihb hb q o hq hr) o hq hr
  | letE _ _ _ _ _ iht ihv ihb =>
    intro ⟨np, tp, vp, bp, hc, hn, ht, hv, hb⟩
    exact fun q o hq hr => hStep hc (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact fun q o hq hr => hName hn hq hr
      · exact fun q o hq hr => iht ht q o hq hr
      · exact fun q o hq hr => ihv hv q o hq hr
      · exact fun q o hq hr => ihb hb q o hq hr) o hq hr
  | lit _ =>
    intro ⟨lp, hc, hl⟩
    exact fun q o hq hr => hStep hc (fun x hx => by
      simp at hx; subst hx; exact fun q o hq hr => hLit hl hq hr) o hq hr
  | mdata md ch ih =>
    intro hme
    have hmdNil : md = [] := (hemd r (.mdata md ch) hme).1
    subst hmdNil
    rcases hme with ⟨mp, cp, hc, hmd, hch⟩
    exact fun q o hq hr => hStep hc (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rw [hmd]; exact fun q o hq hr => hScalar (Or.inr (by decide)) o hq hr
      · exact fun q o hq hr => ih hch q o hq hr) o hq hr
  | proj _ _ _ ih =>
    intro ⟨np, ip, ep, hc, hn, hi, he⟩
    exact fun q o hq hr => hStep hc (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact fun q o hq hr => hName hn hq hr
      · exact fun q o hq hr => hNat hi hq hr
      · exact fun q o hq hr => ih he q o hq hr) o hq hr

/-- Extract `∀ p o, H p = some o → o.pay.Wf o.hdr o.cap` from `SfStrictTcBodyAt`. -/
theorem sfStrictTcBodyAt_to_payWf {InBound bud env oc lkenv v okV cfg Ψ fvSt H R A F Δ lps k m}
    (h : SfStrictTcBodyAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H R A F Δ lps k m) :
    ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm⟩
  obtain ⟨_, _, _, _, hwfO, _⟩ := lkTwoZoneExt_objs_mem (by fperm hm)
  exact hwfO

/-- Unpack `SfStrictTcBodyAt` into `LkTwoZoneExtInv` + `LkAlgRcState` + repack continuity! -/
theorem sfStrictBodyAt_unpack {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R A F Δ lps k m}
    (hm : SfStrictTcBodyAt cfg Ψ fvSt H R A F Δ lps k m) :
    ∃ (dyn : SfTcDyn) (cs : SfTcCaches) (R_pin : BitVec 64 → Nat)
      (ngPfx : BitVec 64) (Frest : Mem 64 → Prop),
      let R_loc : BitVec 64 → Nat :=
        fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
      LkExtFramed (allocMapUnion cs.bufLive A) Frest ∧
      LkAlgRcState cfg.base.M H (fun p => R_loc p + rcFull cfg.R_env R p) ∧
      (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆ Frest) m ∧
      (∀ (R' : BitVec 64 → Nat) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (fun p => R_loc p + rcFull cfg.R_env R p))) H H' →
        LkAlgRcState cfg.base.M H' (fun p => R_loc p + rcFull cfg.R_env R' p) →
        (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆ Frest)
          m' →
        SfStrictTcBodyAt cfg Ψ fvSt H' R' A F Δ lps k m' ∧
        (∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) →
          ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m')) := by
  obtain ⟨dyn, cs, R_pin, ngPfx, Frest, hExtFr, hSt, hmTZ, hRepack⟩ :=
    sfAssemblyCoreBodyAt_unpack hm.1 hm.2
  exact ⟨dyn, cs, R_pin, ngPfx, Frest, hExtFr, hSt, hmTZ, fun R' H' m' hle hSt' hm' =>
    let ⟨hb', hp'⟩ := hRepack R' H' m' hle hSt' hm'
    ⟨⟨hm.1, hb'⟩, hp'⟩⟩

/-- Unpack `SfStrictTcBodyAtLe` into `LkTwoZoneExtInv` + `LkAlgHeapInvLe` + repack continuity! -/
theorem sfStrictBodyAtLe_unpack {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R A F Δ lps k m}
    (hm : SfStrictTcBodyAtLe cfg Ψ fvSt H R A F Δ lps k m) :
    ∃ (dyn : SfTcDyn) (cs : SfTcCaches) (R_pin : BitVec 64 → Nat)
      (ngPfx : BitVec 64) (Frest : Mem 64 → Prop),
      let R_loc : BitVec 64 → Nat :=
        fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
      LkExtFramed (allocMapUnion cs.bufLive A) Frest ∧
      LkAlgHeapInvLe cfg.base.M H (fun p => R_loc p + rcFull cfg.R_env R p) ∧
      (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆ Frest) m ∧
      (∀ (R' : BitVec 64 → Nat) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (fun p => R_loc p + rcFull cfg.R_env R p))) H H' →
        LkAlgHeapInvLe cfg.base.M H' (fun p => R_loc p + rcFull cfg.R_env R' p) →
        (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆ Frest)
          m' →
        SfStrictTcBodyAtLe cfg Ψ fvSt H' R' A F Δ lps k m' ∧
        (∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) →
          ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m')) := by
  obtain ⟨dyn, cs, R_pin, ngPfx, Frest, hExtFr, hSt, hmTZ, hRepack⟩ :=
    sfAssemblyCoreBodyAtLe_unpack hm.1 hm.2
  exact ⟨dyn, cs, R_pin, ngPfx, Frest, hExtFr, hSt, hmTZ, fun R' H' m' hle hSt' hm' =>
    let ⟨hb', hp'⟩ := hRepack R' H' m' hle hSt' hm'
    ⟨⟨hm.1, hb'⟩, hp'⟩⟩

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 SfStrictTcBodyAt
#assert_std3 SfStrictTcBodyAtLe
#assert_std3 SfStrictTcInvHAt
#assert_std3 SfStrictTcInvHAtLe
#assert_std3 SfStrictTcInvH
#assert_std3 SfStrictTcInvHLe
#assert_std3 SfStrictTcOwned
#assert_std3 SfStrictTcLctxInvH
#assert_std3 SfStrictTcBodyAt.to_le
#assert_std3 SfStrictTcBodyAtLe.to_strict
#assert_std3 SfStrictTcInvHAt.to_le
#assert_std3 SfStrictTcInvHAtLe.to_strict
#assert_std3 SfStrictTcInvH.to_le
#assert_std3 SfStrictTcInvHLe.to_strict
#assert_std3 SfStrictTcInvHAt.to_invH
#assert_std3 SfStrictTcInvH.to_extFramed
#assert_std3 SfStrictTcInvH.to_assemblyCore
#assert_std3 SfStrictTcInvHLe.to_assemblyCoreLe
#assert_std3 SfStrictTcInvH.of_assemblyCore
#assert_std3 SfStrictTcInvHLe.of_assemblyCoreLe
#assert_std3 SfStrictTcOwned.to_assemblyCoreOwned
#assert_std3 SfStrictTcOwned.to_strict
#assert_std3 SfStrictTcInvHAt.to_liveHeapInv
#assert_std3 SfStrictTcInvH.to_liveHeapInv
#assert_std3 SfStrictTcInvH.to_heapWf
#assert_std3 SfStrictTcInvH.to_noDangling
#assert_std3 SfStrictTcInvH.to_mpzBound
#assert_std3 SfStrictTcInvHAt.to_sfUnifiedInvAt
#assert_std3 SfStrictTcLctxInvH.to_strictAt
#assert_std3 SfStrictTcLctxInvH.to_strict
#assert_std3 SfStrictTcInvH.dropHeadPin
#assert_std3 sfStrictTcBodyAt_repack_freshRc
#assert_std3 sfStrictTcInvH_frame_sep
#assert_std3 freshOwnedH_of_lkFreshRcOk
#assert_std3 liveExprIn_ctorOnly_reach
#assert_std3 lkHandlesSafe_of_allStuck_b
#assert_std3 lkDecStep_of_allStuck_noop
#assert_std3 consumingStep_of_allStuck_freshCtor
#assert_std3 consumingStep_of_allStuck_oom
#assert_std3 sfStrictTcBodyAt_to_payWf
#assert_std3 sfStrictBodyAt_unpack
#assert_std3 sfStrictBodyAtLe_unpack

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
