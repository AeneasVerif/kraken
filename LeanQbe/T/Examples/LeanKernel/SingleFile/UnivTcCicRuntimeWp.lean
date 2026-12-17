/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Std.Alloc.Spec.Base
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel5
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalBase
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalMain
public import LeanQbe.T.Examples.LeanKernel.Core.Cert
public import LeanQbe.T.Examples.LeanKernel.Core.FullCert
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Concrete `LkLiveHeapInvCore` TypeChecker Invariant & `Runtime`/`Core` Extern Proofs
(`SingleFile/UnivTcCicRuntimeWp`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `0` `sorry`,
`0` `maxHeartbeats`, `#assert_std3` on 100% of public declarations) realization of the
**11 structural `inv_*` fields + `denE_mdata_le` + ALL `Runtime`/`Core` extern fields** of
`TypeChecker/EngineWpFullCic.TcLowerCicInv` backed by `SingleFile/UnivHeapDen.lean`:

1. **Concrete `LkTypeChecker` (`120` B) & `LkTcState` Header (`24` B) Layout + `lkUnivTcInv`**:
   - Combines `LkLiveHeapInvCore cfg.rt H`, `lkEnvLiveMem H cfg.envP cfg.lkenv`,
     `LiveVLCtxChainIn cfg.env cfg.lkenv lps H sh Δ` (`LiveVLCtxIn`), `LiveLpsIn H lp lps`,
     exact `LkTypeChecker` cells (`0..120` B), `LkTcState` header cells (`0..24` B), composable
     `cfg.stTail H` (`24..216` B, owned by `SF-2a2`), and separated frame `cfg.F`.
   - Footprint-scoped monotonicity `lkUnivTcInv_mono_on` across `LkHeapLeOn S H H'` (plus global
     `lkUnivTcInv_mono` across `H ⊆_heap H'`) and `LkTwoZoneInv`-strengthened `lkUnivTcZoneInv`
     for OOM-safe freeing `lk_dec` and 3-allocation `lk_lit_type`.
2. **`structure TcLowerCicRuntimePart`**:
   - Covers ALL `11` structural `inv_*` fields (`inv_mono`, `inv_ctx_wf`, `inv_ptrs`, `inv_err`,
     `inv_hooks`, `inv_eager`, `inv_lparams`, `inv_fuel`, `inv_rec`, `inv_rec_exit`,
     `inv_lctx_save`), `denE_mdata_le`, ALL `15` `Runtime`/`Core` externs of `TcLowerCicInv`
     (`inc_ok`, `dec_ok`, `dec_free_ok`, `tag_ok`, `ctorGet_ok`, `natSizeInBytes_ok`,
     `hasLooseBvars_ok`, `hasFvar_ok`, `getAppFn_ok`, `normZero_ok`, `levelEquiv_world_ok`,
     `levelEquiv_eq_ok`, `levelMkSucc_ok`, `exprMkSort_ok`, `exprEqv_ok`, `litEq_ok`,
     `litType_ok`), PLUS `10` companion `Runtime`/`Core` externs (`nameEq_ok`, `stringEq_ok`,
     `natBeq_ok`, `natToU64Sat_ok`, `exprData_ok`, `exprBinderInfo_ok`, `exprGetAppNumArgs_ok`,
     `listHead_ok`, `listTail_ok`, `box_ok`).
3. **Instantiation Against REAL Compiled `Runtime`/`Core` FrameCalc Specs & `lkCoreFullCertEnv`**:
   - `lkUnivTcCicRuntimePart_of_specs`: proves `TcLowerCicRuntimePart` directly from
     `LkRuntimeCoreSpecs Γext` (real compiled FrameCalc specs) + `TcEnvMeta` + `EnvLitTypesOk`.
   - `lkUnivRuntimeCoreEnv`: closed compiled `Env` combining `Core/FullCert.lkCoreFullCertEnv`
     (`246` compiled C0 functions) with compiled `lk_nat_size_in_bytes` and `lk_nat_to_u64_sat`
     (ZERO mocks!), proving `lkUnivRuntimeCoreEnv_specs` & `lkUnivTcCicRuntimePart_compiled`!
   - `tcLowerCicInv_raw_tag_ok_unmapped_obstruction`: candid proof explaining why raw
     unconstrained `TcLowerCicInv.tag_ok` requires pointer-validity (`LiveExprIn H`) on finite
     memories.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel5
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalBase
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalMain
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Core.FullCert
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)
local notation "t3" => ([i64, i64, i64] : List Ty)
local notation "t4" => ([i64, i64, i64, i64] : List Ty)

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCicRuntimeWp leaked arch imports: {arch.toList}"

public section

/-! ## 1. Concrete `LkTypeChecker` (`120` B) & `LkTcState` Header (`24` B) Layout + `lkUnivTcInv` -/

/-- Exact 120-byte spatial layout of `LkTypeChecker` (`TypeChecker/State.lean:233-258`) with every
scalar/pointer field separated by `⋆`. -/
@[expose] def lkTcFieldsMem (tc st sh sn lctxPool : BitVec 64)
    (defSafety er : BitVec 32) (lp rd maxRd fl : BitVec 64)
    (err diagPad : BitVec 32) (diagE1 diagE2 diagNm hooks natMaxSize : BitVec 64) :
    Mem 64 → Prop :=
  cell64 tc st ⋆
  cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ cell64 (tc + 24#64) lctxPool ⋆
  cell (t := i32) (tc + 32#64) defSafety ⋆ cell (t := i32) (tc + 36#64) er ⋆
  cell64 (tc + 40#64) lp ⋆ cell64 (tc + 48#64) rd ⋆
  cell64 (tc + 56#64) maxRd ⋆ cell64 (tc + 64#64) fl ⋆
  cell (t := i32) (tc + 72#64) err ⋆ cell (t := i32) (tc + 76#64) diagPad ⋆
  cell64 (tc + 80#64) diagE1 ⋆ cell64 (tc + 88#64) diagE2 ⋆ cell64 (tc + 96#64) diagNm ⋆
  cell64 (tc + 104#64) hooks ⋆ cell64 (tc + 112#64) natMaxSize

/-- Exact 24-byte header spatial layout of `LkTcState` (`rt`, `pool`, `env`, offsets `0..24`). -/
@[expose] def lkTcStateHdrMem (st rt pool envP : BitVec 64) : Mem 64 → Prop :=
  cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP

/-- No live object in `H` holds a dangling pointer to an unmapped non-scalar address. -/
@[expose] def LkHeapNoDangling (H : LkHeapMap) : Prop :=
  ∀ q o, H q = some o → ∀ c ∈ o.pay.children, LkLiveObjAt H c

/-- Heap-level structural invariants on tracked mutable heap `H`:
1. `LkHeapMpzBounded H` (`limbs.length < lkMaxMpzLimbs`),
2. `LkHeapNoDangling H` (every child pointer of every live object in `H` is live/scalar/null),
3. Every live `LkExpr` in `H` has `lkMDataDepth e ≤ M` and `LkExprEmptyMData e`. -/
@[expose] def LkHeapTcWf (M : Nat) (H : LkHeapMap) : Prop :=
  LkHeapMpzBounded H ∧
  LkHeapNoDangling H ∧
  (∀ p e, LiveExprIn H p e → lkMDataDepth e ≤ M ∧ LkExprEmptyMData e)

/-- Immutable configuration bundle for `lkUnivTcInv`, exposing a composable `stTail : LkHeapMap →
Mem 64 → Prop` (holding `LkTcState` offsets `+24..+216` for `SF-2a2`'s caches/`ngen`/`env_ver`)
and arbitrary separated frame `F`. -/
structure LkUnivTcCfg where
  env    : SpecVEnv
  lkenv  : LkEnv
  tc     : BitVec 64
  st     : BitVec 64
  rt     : BitVec 64
  pool   : BitVec 64
  envP   : BitVec 64
  M      : Nat
  stTail : LkHeapMap → Mem 64 → Prop
  F      : Mem 64 → Prop
  stTail_mono_on : ∀ {S H H' m}, LkHeapLeOn S H H' → HeapClosed H S →
    stTail H m → stTail H' m

/-- Concrete `LkLiveHeapInvCore`-backed TypeChecker invariant (`lkUnivTcInv`) combining
`LkLiveHeapInvCore cfg.rt H`, `lkEnvLiveMem H cfg.envP cfg.lkenv`, `LiveVLCtxChainIn` (`tc + 8`),
`LiveLpsIn` (`tc + 40`), concrete `LkTypeChecker` (`120` B) & `LkTcState` header (`24` B) cells,
`cfg.stTail H`, and separated frame `cfg.F`! -/
@[expose] def lkUnivTcInv (cfg : LkUnivTcCfg) (H : LkHeapMap)
    (Δ : VLCtx) (lps : List LkName) (k : Nat) (m : Mem 64) : Prop :=
  cfg.env.CtxWF lps.length Δ.toVCtx ∧
  cfg.tc + 8#64 ≠ 0#64 ∧
  LkHeapTcWf cfg.M H ∧
  ∃ (sh sn lctxPool lp rd maxRd fl diagE1 diagE2 diagNm hooks natMaxSize : BitVec 64)
    (defSafety er err diagPad : BitVec 32),
    fl.toNat ≤ k ∧
    LiveVLCtxChainIn cfg.env cfg.lkenv lps H sh Δ ∧
    LiveLpsIn H lp lps ∧
    (LkLiveHeapInvCore cfg.rt H ⋆
     lkEnvLiveMem H cfg.envP cfg.lkenv ⋆
     lkTcFieldsMem cfg.tc cfg.st sh sn lctxPool defSafety er lp rd maxRd fl
       err diagPad diagE1 diagE2 diagNm hooks natMaxSize ⋆
     lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆
     cfg.stTail H ⋆ cfg.F) m

/-- `LkTwoZoneInv`-strengthened variant of `lkUnivTcInv` carrying `LkTwoZoneInv cfg.rt H empty`
(exact `del_stack` ownership for OOM-safe freeing `lk_dec` and 3-allocation `lk_lit_type`). -/
@[expose] def lkUnivTcZoneInv (cfg : LkUnivTcCfg) (H : LkHeapMap)
    (Δ : VLCtx) (lps : List LkName) (k : Nat) (m : Mem 64) : Prop :=
  cfg.env.CtxWF lps.length Δ.toVCtx ∧
  cfg.tc + 8#64 ≠ 0#64 ∧
  LkHeapTcWf cfg.M H ∧
  (∀ p o, H p = some o → LkObjCsSzWf o) ∧
  ∃ (sh sn lctxPool lp rd maxRd fl diagE1 diagE2 diagNm hooks natMaxSize : BitVec 64)
    (defSafety er err diagPad : BitVec 32),
    fl.toNat ≤ k ∧
    LiveVLCtxChainIn cfg.env cfg.lkenv lps H sh Δ ∧
    LiveLpsIn H lp lps ∧
    (LkTwoZoneInv cfg.rt H LkPersistMap.empty ⋆
     lkEnvLiveMem H cfg.envP cfg.lkenv ⋆
     lkTcFieldsMem cfg.tc cfg.st sh sn lctxPool defSafety er lp rd maxRd fl
       err diagPad diagE1 diagE2 diagNm hooks natMaxSize ⋆
     lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆
     cfg.stTail H ⋆ cfg.F) m

theorem lkUnivTcInv_liveHeapInv {cfg : LkUnivTcCfg} {H : LkHeapMap} {Δ : VLCtx}
    {lps : List LkName} {k : Nat} {m : Mem 64}
    (hm : lkUnivTcInv cfg H Δ lps k m) : LkLiveHeapInv cfg.rt H m := by
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsep⟩
  exact lkLiveHeapInv_of_core (by fperm hsep)

theorem lkUnivTcInv_heapWf {cfg : LkUnivTcCfg} {H : LkHeapMap} {Δ : VLCtx}
    {lps : List LkName} {k : Nat} {m : Mem 64}
    (hm : lkUnivTcInv cfg H Δ lps k m) : LkHeapWf H :=
  lkLiveHeapInv_wf (lkUnivTcInv_liveHeapInv hm)

theorem lkUnivTcInv_liveVLCtxIn {cfg : LkUnivTcCfg} {H : LkHeapMap} {Δ : VLCtx}
    {lps : List LkName} {k : Nat} {m : Mem 64}
    (hm : lkUnivTcInv cfg H Δ lps k m) :
    LiveVLCtxIn cfg.env cfg.lkenv lps H m (cfg.tc + 8#64) Δ := by
  rcases hm with ⟨_, hne8, _, sh, sn, lctxPool, lp, rd, maxRd, fl, d1, d2, dn, hk, nm,
    ds, er, err, dp, _, hchain, _, hsep⟩
  unfold lkTcFieldsMem at hsep
  refine ⟨hne8, sh, sn, lctxPool, ⟨_, by fperm hsep⟩, ?_, ?_, hchain⟩
  · have ha : cfg.tc + 8#64 + 8#64 = cfg.tc + 16#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha]; exact ⟨_, by fperm hsep⟩
  · have ha : cfg.tc + 8#64 + 16#64 = cfg.tc + 24#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha]; exact ⟨_, by fperm hsep⟩

theorem lkUnivTcZoneInv_liveHeapInv {cfg : LkUnivTcCfg} {H : LkHeapMap} {Δ : VLCtx}
    {lps : List LkName} {k : Nat} {m : Mem 64}
    (hm : lkUnivTcZoneInv cfg H Δ lps k m) : LkLiveHeapInv cfg.rt H m := by
  rcases hm with ⟨_, _, _, hcs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsep⟩
  obtain ⟨m1, m2, hu, hd, htz, _⟩ := sep_iff.mp (by fperm hsep :
    (LkTwoZoneInv cfg.rt H LkPersistMap.empty ⋆ _) m)
  obtain ⟨F0, hF0⟩ := lkTwoZoneInv_to_liveHeapInv htz hcs
  exact ⟨F0 ⋆ Eq m2, by rw [← sep_assoc]; exact sep_iff.mpr ⟨m1, m2, hu, hd, hF0, rfl⟩⟩

/-- Shared frame monotonicity helper for `lkEnvLiveMem ⋆ lkTcFieldsMem ⋆ lkTcStateHdrMem ⋆`
`stTail ⋆ F`. -/
private theorem lkTcTailFrame_mono_on {Core : LkHeapMap → Mem 64 → Prop} {cfg : LkUnivTcCfg}
    {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    {sh sn lctxPool lp rd maxRd fl d1 d2 dn hk nm : BitVec 64}
    {ds er err dp : BitVec 32} {m' : Mem 64}
    (hle : LkHeapLeOn S H H') (hcl : HeapClosed H S)
    (hcovNm : ∀ p nm, LiveNameIn H p nm → cfg.lkenv.find? nm ≠ none → S p)
    (hcovCi : ∀ p ci, LiveCInfoIn H p ci → (∃ nm, cfg.lkenv.find? nm = some ci) → S p)
    (h2 : (Core H' ⋆
      (lkEnvLiveMem H cfg.envP cfg.lkenv ⋆
       lkTcFieldsMem cfg.tc cfg.st sh sn lctxPool ds er lp rd maxRd fl
         err dp d1 d2 dn hk nm ⋆
       lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆
       cfg.stTail H ⋆ cfg.F)) m') :
    (Core H' ⋆
      lkEnvLiveMem H' cfg.envP cfg.lkenv ⋆
      lkTcFieldsMem cfg.tc cfg.st sh sn lctxPool ds er lp rd maxRd fl
        err dp d1 d2 dn hk nm ⋆
      lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆
      cfg.stTail H' ⋆ cfg.F) m' := by
  have h2' : (Core H' ⋆
      (lkEnvLiveMem H cfg.envP cfg.lkenv ⋆
       (lkTcFieldsMem cfg.tc cfg.st sh sn lctxPool ds er lp rd maxRd fl err dp d1 d2 dn hk nm ⋆
        (lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆
         (cfg.stTail H ⋆ cfg.F))))) m' := by fperm h2
  obtain ⟨mA, mB, hu, hd, hCore', hRest⟩ := sep_iff.mp h2'
  obtain ⟨mE, mR1, hu1, hd1, hEnvM, hR1⟩ := sep_iff.mp hRest
  obtain ⟨mT, mR2, hu2, hd2, hTcM, hR2⟩ := sep_iff.mp hR1
  obtain ⟨mS, mR3, hu3, hd3, hStM, hR3⟩ := sep_iff.mp hR2
  obtain ⟨mTail, mF, hu4, hd4, hTailM, hFM⟩ := sep_iff.mp hR3
  have hr3' := sep_iff.mpr ⟨mTail, mF, hu4, hd4, cfg.stTail_mono_on hle hcl hTailM, hFM⟩
  have hr2' := sep_iff.mpr ⟨mS, mR3, hu3, hd3, hStM, hr3'⟩
  have hr1' := sep_iff.mpr ⟨mT, mR2, hu2, hd2, hTcM, hr2'⟩
  have hrest' := sep_iff.mpr ⟨mE, mR1, hu1, hd1,
    lkEnvLiveMem_mono_on hle hcl hcovNm hcovCi hEnvM, hr1'⟩
  have htop := sep_iff.mpr ⟨mA, mB, hu, hd, hCore', hrest'⟩
  fperm htop

/-- Footprint-scoped monotonicity of `lkUnivTcInv` across `LkHeapLeOn S H H'` (covering `lk_inc`,
shared/freeing `lk_dec`, and fresh allocations!) whenever `S` is closed in `H` and covers `lkenv`,
the local-context spine `sh`, and `lparams` `lp`! -/
theorem lkUnivTcInv_mono_on {cfg : LkUnivTcCfg} {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    {Δ : VLCtx} {lps : List LkName} {k : Nat} {m m' : Mem 64}
    (hm : lkUnivTcInv cfg H Δ lps k m)
    (hle : LkHeapLeOn S H H') (hcl : HeapClosed H S)
    (hwf' : LkHeapTcWf cfg.M H')
    (hcovNm : ∀ p nm, LiveNameIn H p nm → cfg.lkenv.find? nm ≠ none → S p)
    (hcovCi : ∀ p ci, LiveCInfoIn H p ci → (∃ nm, cfg.lkenv.find? nm = some ci) → S p)
    (hcovSh : ∀ sh, LiveVLCtxChainIn cfg.env cfg.lkenv lps H sh Δ → S sh)
    (hcovLp : ∀ lp, LiveLpsIn H lp lps → S lp)
    (hStep : ∀ P, (LkLiveHeapInvCore cfg.rt H ⋆ P) m → (LkLiveHeapInvCore cfg.rt H' ⋆ P) m') :
    lkUnivTcInv cfg H' Δ lps k m' := by
  rcases hm with ⟨hctx, hne8, _, sh, sn, lctxPool, lp, rd, maxRd, fl, d1, d2, dn, hk, nm,
    ds, er, err, dp, hfl, hchain, hlp, hsep⟩
  exact ⟨hctx, hne8, hwf', sh, sn, lctxPool, lp, rd, maxRd, fl, d1, d2, dn, hk, nm,
    ds, er, err, dp, hfl,
    liveVLCtxChainIn_mono_on hle hcl (hcovSh sh hchain) hchain,
    liveLpsIn_mono_on hle hcl (hcovLp lp hlp) hlp,
    lkTcTailFrame_mono_on hle hcl hcovNm hcovCi (hStep _ (by fperm hsep))⟩

/-- Global monotonicity corollary of `lkUnivTcInv` across `H ⊆_heap H'`. -/
theorem lkUnivTcInv_mono {cfg : LkUnivTcCfg} {H H' : LkHeapMap}
    {Δ : VLCtx} {lps : List LkName} {k : Nat} {m m' : Mem 64}
    (hm : lkUnivTcInv cfg H Δ lps k m) (hle : H ⊆_heap H') (hwf' : LkHeapTcWf cfg.M H')
    (hStep : ∀ P, (LkLiveHeapInvCore cfg.rt H ⋆ P) m → (LkLiveHeapInvCore cfg.rt H' ⋆ P) m') :
    lkUnivTcInv cfg H' Δ lps k m' :=
  lkUnivTcInv_mono_on hm hle.to_on (heapClosed_true H) hwf'
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ => trivial) hStep

/-- Footprint-scoped monotonicity of `lkUnivTcZoneInv` across `LkHeapLeOn S H H'`. -/
theorem lkUnivTcZoneInv_mono_on {cfg : LkUnivTcCfg} {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    {Δ : VLCtx} {lps : List LkName} {k : Nat} {m m' : Mem 64}
    (hm : lkUnivTcZoneInv cfg H Δ lps k m)
    (hle : LkHeapLeOn S H H') (hcl : HeapClosed H S)
    (hwf' : LkHeapTcWf cfg.M H') (hcs' : ∀ p o, H' p = some o → LkObjCsSzWf o)
    (hcovNm : ∀ p nm, LiveNameIn H p nm → cfg.lkenv.find? nm ≠ none → S p)
    (hcovCi : ∀ p ci, LiveCInfoIn H p ci → (∃ nm, cfg.lkenv.find? nm = some ci) → S p)
    (hcovSh : ∀ sh, LiveVLCtxChainIn cfg.env cfg.lkenv lps H sh Δ → S sh)
    (hcovLp : ∀ lp, LiveLpsIn H lp lps → S lp)
    (hStep : ∀ P, (LkTwoZoneInv cfg.rt H LkPersistMap.empty ⋆ P) m →
      (LkTwoZoneInv cfg.rt H' LkPersistMap.empty ⋆ P) m') :
    lkUnivTcZoneInv cfg H' Δ lps k m' := by
  rcases hm with ⟨hctx, hne8, _, _, sh, sn, lctxPool, lp, rd, maxRd, fl, d1, d2, dn, hk, nm,
    ds, er, err, dp, hfl, hchain, hlp, hsep⟩
  exact ⟨hctx, hne8, hwf', hcs', sh, sn, lctxPool, lp, rd, maxRd, fl, d1, d2, dn, hk, nm,
    ds, er, err, dp, hfl,
    liveVLCtxChainIn_mono_on hle hcl (hcovSh sh hchain) hchain,
    liveLpsIn_mono_on hle hcl (hcovLp lp hlp) hlp,
    lkTcTailFrame_mono_on (Core := fun H0 => LkTwoZoneInv cfg.rt H0 LkPersistMap.empty)
      hle hcl hcovNm hcovCi (hStep _ (by fperm hsep))⟩

/-! ## 2. `TcLowerCicRuntimePart` & Real Compiled `Runtime`/`Core` Spec Bundle -/

/-- Exact bundle of real compiled FrameCalc specs (`Γext.Has`) for ALL `Runtime` and `Core`
externs referenced by `TcLowerCicRuntimePart` (leaving `Env`/`State`/`HashMap`/`PSet`/`LocalCtx`/
`AccelHook` strictly disjoint for `SF-2a2`). -/
structure LkRuntimeCoreSpecs (Γext : Env) : Prop where
  inc_has : Γext.Has "lk_inc" lkIncSpec
  dec_has : Γext.Has "lk_dec" lkDecCoreSpec
  tag_has : Γext.Has "lk_obj_tag" lkObjTagSpec
  ctorGet_has : Γext.Has "lk_ctor_get" lkCtorGetSpec
  natSizeInBytes_has : Γext.Has "lk_nat_size_in_bytes" lkNatSizeInBytesSpec
  hasLooseBvars_has : Γext.Has "lk_expr_has_loose_bvars" lkExprHasLooseBVarsSpec
  hasFvar_has : Γext.Has "lk_expr_has_fvar" lkExprHasFVarSpec
  getAppFn_has : Γext.Has "lk_expr_get_app_fn" lkExprGetAppFnSpec
  normZero_has : Γext.Has "lk_level_normalizes_to_zero" lkLevelNormalizesToZeroSpec
  levelEquiv_has : Γext.Has "lk_level_is_equivalent" lkLevelIsEquivalentSpec
  levelEq_has : Γext.Has "lk_level_eq" lkLevelEqSpec
  levelMkSucc_has : Γext.Has "lk_level_mk_succ" lkLevelMkSuccSpec
  exprMkSort_has : Γext.Has "lk_expr_mk_sort" lkExprMkSortSpec
  exprEqv_has : Γext.Has "lk_expr_eqv" lkExprEqvSpec
  litEq_has : Γext.Has "lk_lit_eq" lkLitEqSpec
  litType_has : Γext.Has "lk_lit_type" lkLitTypeSpec
  -- Companion Runtime/Core externs for `TcLowerDeepInv` / `TcLowerDefEqInv` / `State`
  nameEq_has : Γext.Has "lk_name_eq" Core.ProofsCoreAlgName.lkNameEqSpec
  stringEq_has : Γext.Has "lk_string_eq" lkStringEqSpec
  natBeq_has : Γext.Has "lk_nat_beq" lkNatBeqSpec
  natToU64Sat_has : Γext.Has "lk_nat_to_u64_sat" lkNatToU64SatSpec
  exprData_has : Γext.Has "lk_expr_data" lkExprDataSpec
  exprBinderInfo_has : Γext.Has "lk_expr_binder_info" lkExprBinderInfoSpec
  exprGetAppNumArgs_has : Γext.Has "lk_expr_get_app_num_args" lkExprGetAppNumArgsSpec
  listHead_has : Γext.Has "lk_list_head" lkListHeadSpec
  listTail_has : Γext.Has "lk_list_tail" lkListTailSpec
  box_has : Γext.Has "lk_box" lkBoxSpec

/-- **Heap-Indexed `TcLowerCicRuntimePart` (`SF-2a1b` Deliverable):**
Covers ALL `11` structural `inv_*` fields + `denE_mdata_le` + ALL `Runtime`/`Core` extern fields
of `EngineWpFullCic.TcLowerCicInv` (plus `10` companion `Runtime`/`Core` externs), backed by
`SingleFile/UnivHeapDen` (`LkLiveHeapInvCore`, `LkHeapLeOn S`, `Live*In H`) and instantiated
directly against the real compiled `Runtime`/`Core` FrameCalc specs! -/
structure TcLowerCicRuntimePart (cfg : LkUnivTcCfg)
    (inv : LkHeapMap → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (zoneInv : LkHeapMap → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γext : Env) : Prop where
  -- All 11 structural `inv_*` fields of `TcLowerCicInv`
  inv_mono : ∀ {H Δ lps k1 k2 m}, k1 ≤ k2 → inv H Δ lps k1 m → inv H Δ lps k2 m
  inv_ctx_wf : ∀ H Δ lps k m, inv H Δ lps k m → cfg.env.CtxWF lps.length Δ.toVCtx
  inv_ptrs : ∀ H Δ lps k m, inv H Δ lps k m →
    ∃ st R1, (cell64 cfg.tc st ⋆ R1) m ∧
    ∃ rt R2, (cell64 st rt ⋆ R2) m ∧
    ∃ pool R3, (cell64 (st + 8#64) pool ⋆ R3) m ∧
    ∃ envP R4, (cell64 (st + 16#64) envP ⋆ R4) m ∧ True
  inv_err : ∀ H Δ lps k m, inv H Δ lps k m →
    ∃ err R, (cell (t := i32) (cfg.tc + 72#64) err ⋆ R) m
  inv_hooks : ∀ H Δ lps k m, inv H Δ lps k m →
    ∃ hooks R, (cell64 (cfg.tc + 104#64) hooks ⋆ R) m
  inv_eager : ∀ H Δ lps k m, inv H Δ lps k m →
    ∃ er R, (cell (t := i32) (cfg.tc + 36#64) er ⋆ R) m ∧
      ∀ v m', (cell (t := i32) (cfg.tc + 36#64) v ⋆ R) m' → inv H Δ lps k m'
  inv_lparams : ∀ H Δ lpsOld lpsNew lp k m, inv H Δ lpsOld k m → LiveLpsIn H lp lpsNew →
    (Δ = .empty ∨ lpsOld = lpsNew) →
    ∃ prevLp R, (cell64 (cfg.tc + 40#64) prevLp ⋆ R) m ∧
      (∀ m1, (cell64 (cfg.tc + 40#64) lp ⋆ R) m1 → inv H Δ lpsNew k m1) ∧
      (∀ H2 S k' m2, inv H2 Δ lpsNew k' m2 → LkHeapLeOn S H H2 → HeapClosed H S → S prevLp →
        ∃ curLp R2, (cell64 (cfg.tc + 40#64) curLp ⋆ R2) m2 ∧
          ∀ m3, (cell64 (cfg.tc + 40#64) prevLp ⋆ R2) m3 → inv H2 Δ lpsOld k' m3)
  inv_fuel : ∀ H Δ lps k m, inv H Δ lps k m →
    ∃ fl R, (cell64 (cfg.tc + 64#64) fl ⋆ R) m ∧ fl.toNat ≤ k ∧
      (fl ≠ 0#64 → ∀ m', (cell64 (cfg.tc + 64#64) (fl - 1#64) ⋆ R) m' →
        inv H Δ lps (fl.toNat - 1) m')
  inv_rec : ∀ H Δ lps k m, inv H Δ lps k m →
    ∃ rd maxRd fl R,
      (cell64 (cfg.tc + 48#64) rd ⋆ cell64 (cfg.tc + 56#64) maxRd ⋆
       cell64 (cfg.tc + 64#64) fl ⋆ R) m ∧
      fl.toNat ≤ k ∧
      (rd.ult maxRd = true → fl ≠ 0#64 →
        ∀ m1, (cell64 (cfg.tc + 48#64) (rd + 1#64) ⋆ cell64 (cfg.tc + 56#64) maxRd ⋆
               cell64 (cfg.tc + 64#64) (fl - 1#64) ⋆ R) m1 → inv H Δ lps (fl.toNat - 1) m1)
  inv_rec_exit : ∀ H Δ lps k m, inv H Δ lps k m →
    ∃ rd R, (cell64 (cfg.tc + 48#64) rd ⋆ R) m ∧
      ∀ m', (cell64 (cfg.tc + 48#64) (rd - 1#64) ⋆ R) m' → inv H Δ lps k m'
  inv_lctx_save : ∀ H Δ lps k m, inv H Δ lps k m →
    ∃ sh sn R, (cell64 (cfg.tc + 8#64) sh ⋆ cell64 (cfg.tc + 16#64) sn ⋆ R) m ∧
      ∀ H' S Δ' k' m', inv H' Δ' lps k' m' → LkHeapLeOn S H H' → HeapClosed H S → S sh →
        ∃ cur oldN R', (cell64 (cfg.tc + 8#64) cur ⋆ cell64 (cfg.tc + 16#64) oldN ⋆ R') m' ∧
          ∀ m'', (cell64 (cfg.tc + 8#64) sh ⋆ cell64 (cfg.tc + 16#64) sn ⋆ R') m'' →
            inv H' Δ lps k' m''
  -- Structural `.mdata` depth bound
  denE_mdata_le : ∀ H Δ lps k m p eE, inv H Δ lps k m → LiveExprIn H p eE → lkMDataDepth eE ≤ cfg.M
  -- All 15 Runtime / Core extern fields of `TcLowerCicInv`
  inc_ok : ∀ H Δ lps k o m (Q : Post []), inv H Δ lps k m → LkLiveObjAt H o →
    (∀ H' m', H ⊆_heap H' → inv H' Δ lps k m' → Q () m') →
    Γext "lk_inc" t1 [] (o, ()) m Q (fun _ _ _ _ => False)
  dec_ok : ∀ H Δ lps k o m (Q : Post [i32]), inv H Δ lps k m → LkDecNonFreeAt H o →
    (∀ r H' m', H ⊆_heap H' → inv H' Δ lps k m' → Q (r, ()) m') →
    Γext "lk_dec" t2 [i32] (cfg.rt, o, ()) m Q (fun _ _ _ _ => False)
  dec_free_ok : ∀ H S Δ lps k o eo steps m (Q : Post [i32]),
    zoneInv H Δ lps k m → H o = some eo → lkRcIsLastRef eo.hdr.rc = true →
    HeapClosed H S →
    (∀ p nm, LiveNameIn H p nm → cfg.lkenv.find? nm ≠ none → S p) →
    (∀ p ci, LiveCInfoIn H p ci → (∃ nm, cfg.lkenv.find? nm = some ci) → S p) →
    (∀ sh, LiveVLCtxChainIn cfg.env cfg.lkenv lps H sh Δ → S sh) →
    (∀ lp, LiveLpsIn H lp lps → S lp) →
    LkWorklistDropOomSafe LkPersistMap.empty
      (fun H' => LkHeapLeOn S H H' ∧ LkHeapTcWf cfg.M H' ∧
        ∀ p obj, H' p = some obj → LkObjCsSzWf obj)
      steps o eo (H.erase o) [] LkHeapMap.empty →
    (∀ r H' m', LkHeapLeOn S H H' → zoneInv H' Δ lps k m' → Q (r, ()) m') →
    Γext "lk_dec" t2 [i32] (cfg.rt, o, ()) m Q (fun _ _ _ _ => False)
  hasLooseBvars_ok : ∀ H Δ lps k e eE m (Q : Post [i32]), inv H Δ lps k m → LiveExprIn H e eE →
    (∀ r m', inv H Δ lps k m' →
      r = (if lkDataLooseBVarRange eE.data ≠ 0 then 1#32 else 0#32) → Q (r, ()) m') →
    Γext "lk_expr_has_loose_bvars" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  hasFvar_ok : ∀ H Δ lps k e eE m (Q : Post [i32]), inv H Δ lps k m → LiveExprIn H e eE →
    (∀ r m', inv H Δ lps k m' →
      r = (if lkDataHasFVar eE.data then 1#32 else 0#32) → Q (r, ()) m') →
    Γext "lk_expr_has_fvar" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  natSizeInBytes_ok : ∀ H Δ lps k n nVal m (Q : Post t1), inv H Δ lps k m → LiveNatIn H n nVal →
    (∀ r m', inv H Δ lps k m' → r = lkNatSizeInBytes nVal → Q (r, ()) m') →
    Γext "lk_nat_size_in_bytes" t1 t1 (n, ()) m Q (fun _ _ _ _ => False)
  getAppFn_ok : ∀ H Δ lps k e eE m (Q : Post t1), inv H Δ lps k m → LiveExprIn H e eE →
    (∀ r m', inv H Δ lps k m' → LiveExprIn H r (lkExprAppHead eE) → Q (r, ()) m') →
    Γext "lk_expr_get_app_fn" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  tag_ok : ∀ H Δ lps k e eE m (Q : Post [i32]), inv H Δ lps k m → LiveExprIn H e eE →
    (∀ t m', inv H Δ lps k m' →
      (t = 3#32 → ∀ eE', LiveExprIn H e eE' → ∃ uE, eE' = .sort uE) →
      (t = 10#32 → ∀ eE', LiveExprIn H e eE' → ∃ md ch, eE' = .mdata md ch) →
      (t = 6#32 → ∀ eE', LiveExprIn H e eE' → ∃ nm dom b bi, eE' = .lam nm dom b bi) →
      (t = 7#32 → ∀ eE', LiveExprIn H e eE' → ∃ nm dom b bi, eE' = .forallE nm dom b bi) →
      (t = 8#32 → ∀ eE', LiveExprIn H e eE' → ∃ nm ty v b nd, eE' = .letE nm ty v b nd) →
      (t = 5#32 → ∀ eE', LiveExprIn H e eE' → ∃ f a, eE' = .app f a) →
      (t = 11#32 → ∀ eE', LiveExprIn H e eE' → ∃ sn idx pe, eE' = .proj sn idx pe) →
      (t = 4#32 → ∀ eE', LiveExprIn H e eE' → ∃ nm us, eE' = .const nm us) →
      (t = 1#32 → ∀ eE', LiveExprIn H e eE' → ∃ id, eE' = .fvar id) →
      (t = 9#32 → ∀ eE', LiveExprIn H e eE' → ∃ l, eE' = .lit l) →
      (∀ eE', LiveExprIn H e eE' →
        (t = 0#32 ∨ t = 3#32 ∨ t = 2#32 ∨ t = 7#32 ∨ t = 4#32 ∨ t = 6#32 ∨
          t = 9#32 ∨ t = 10#32 ∨ t = 1#32 ∨ t = 11#32 ∨ t = 5#32) ∨
        ∃ nm ty v b nd, eE' = .letE nm ty v b nd) →
      Q (t, ()) m') →
    Γext "lk_obj_tag" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  ctorGet_ok : ∀ H Δ lps k o idx obj objs sc m (Q : Post t1), inv H Δ lps k m →
    H o = some obj → obj.pay = .ctor objs sc → idx.toNat < objs.length →
    (∀ v m', inv H Δ lps k m' →
      (idx = 0#32 → ∀ uE, LiveExprIn H o (.sort uE) → LiveLevelIn H v uE) →
      (idx = 0#32 → ∀ l, LiveExprIn H o (.lit l) → LiveLitIn H v l) →
      (idx = 1#32 → ∀ md ch, LiveExprIn H o (.mdata md ch) → LiveExprIn H v ch) →
      (idx = 0#32 → ∀ f a, LiveExprIn H o (.app f a) → LiveExprIn H v f) →
      (idx = 1#32 → ∀ f a, LiveExprIn H o (.app f a) → LiveExprIn H v a) →
      (idx = 1#32 → ∀ nm d b bi, LiveExprIn H o (.forallE nm d b bi) → LiveExprIn H v d) →
      (idx = 2#32 → ∀ nm d b bi, LiveExprIn H o (.forallE nm d b bi) → LiveExprIn H v b) →
      (idx = 2#32 → ∀ nm ty val b nd, LiveExprIn H o (.letE nm ty val b nd) →
        LiveExprIn H v val) →
      (idx = 3#32 → ∀ nm ty val b nd, LiveExprIn H o (.letE nm ty val b nd) →
        LiveExprIn H v b) →
      (idx = 0#32 → ∀ sn i pe, LiveExprIn H o (.proj sn i pe) → LiveNameIn H v sn) →
      (idx = 1#32 → ∀ sn i pe, LiveExprIn H o (.proj sn i pe) → LiveNatIn H v i) →
      (idx = 2#32 → ∀ sn i pe, LiveExprIn H o (.proj sn i pe) → LiveExprIn H v pe) →
      Q (v, ()) m') →
    Γext "lk_ctor_get" [i64, i32] t1 (o, idx, ()) m Q (fun _ _ _ _ => False)
  normZero_ok : ∀ H Δ lps k u uE m (Q : Post [i32]), inv H Δ lps k m → LiveLevelIn H u uE →
    (∀ z m', inv H Δ lps k m' →
      (z ≠ 2#32 → z ≠ 0#32 → ∀ u', denUOf lps (LiveLevelIn H) u u' → u'.IsZero) → Q (z, ()) m') →
    Γext "lk_level_normalizes_to_zero" t2 [i32] (cfg.rt, u, ()) m Q (fun _ _ _ _ => False)
  levelEquiv_world_ok : ∀ (σ : Type) (W : LkBaseWorld cfg.rt cfg.pool σ)
    (_ : LkLevelWorldOps W) (_ : LkLevelNormLtOk W) (_ : LkLevelCanonOps W)
    (s : σ) (ext : AllocMap) (lps : List LkName) (u1 u2 : BitVec 64) (lu1 lu2 : LkLevel)
    (Fw : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]),
    (∀ s' p a b, W.RealL s' a p → W.RealL s' b p → a = b) →
    lkLevelSize lu1 < 2 ^ 60 → lkLevelSize lu2 < 2 ^ 60 →
    (W.Inv s ext ⋆ Fw) m → W.RealL s lu1 u1 → W.RealL s lu2 u2 →
    (∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ Fw) m' →
      (r ≠ 2#32 → r ≠ 0#32 →
        ∀ l1 l2, lkLevelToVLevel lps lu1 = some l1 → lkLevelToVLevel lps lu2 = some l2 →
          l1.Equiv l2) →
      Q (r, ()) m') →
    Γext "lk_level_is_equivalent" t4 [i32] (cfg.rt, cfg.pool, u1, u2, ()) m Q (fun _ _ _ _ => False)
  levelEquiv_eq_ok : ∀ H Δ lps k u1 u2 lu1 lu2 m (Q : Post [i32]), inv H Δ lps k m →
    LiveLevelIn H u1 lu1 → LiveLevelIn H u2 lu2 →
    (∀ r m', inv H Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 →
        ∀ l1 l2, denUOf lps (LiveLevelIn H) u1 l1 → denUOf lps (LiveLevelIn H) u2 l2 →
          l1.Equiv l2) →
      Q (r, ()) m') →
    Γext "lk_level_eq" t4 [i32] (cfg.rt, cfg.pool, u1, u2, ()) m Q (fun _ _ _ _ => False)
  levelMkSucc_ok : ∀ H Δ lps k u uE m (Q : Post t1), inv H Δ lps k m →
    LiveLevelIn H u uE → uE.DepthBounded → LkDecNonFreeAt H u →
    (∀ r H' m', H ⊆_heap H' → inv H' Δ lps k m' →
      (r ≠ 0#64 → LiveLevelIn H' r (.succ uE) ∧ (LkLevel.succ uE).DepthBounded) → Q (r, ()) m') →
    Γext "lk_level_mk_succ" t2 t1 (cfg.rt, u, ()) m Q (fun _ _ _ _ => False)
  exprMkSort_ok : ∀ H Δ lps k u uE m (Q : Post t1), inv H Δ lps k m →
    LiveLevelIn H u uE → uE.DepthBounded → LkDecNonFreeAt H u →
    (∀ r H' m', H ⊆_heap H' → inv H' Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_sort" t2 t1 (cfg.rt, u, ()) m Q (fun _ _ _ _ => False)
  exprEqv_ok : ∀ H Δ lps k a b ea eb m (Q : Post [i32]), inv H Δ lps k m →
    LiveExprIn H a ea → LiveExprIn H b eb →
    (∀ p (hdr : LeanObjHdr) (mp : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 10#8 → (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) mp ⋆ R) m →
      mp = 1#64) →
    (∀ r m', inv H Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → ∀ a' b' A,
        denVOf cfg.env cfg.lkenv lps (LiveExprIn H) Δ a a' →
        denVOf cfg.env cfg.lkenv lps (LiveExprIn H) Δ b b' →
        cfg.env.HasType lps.length Δ.toVCtx a' A →
        cfg.env.IsDefEq lps.length Δ.toVCtx a' b' A) →
      Q (r, ()) m') →
    Γext "lk_expr_eqv" t4 [i32] (cfg.rt, cfg.pool, a, b, ()) m Q (fun _ _ _ _ => False)
  litEq_ok : ∀ H Δ lps k l1 l2 v1 v2 m (Q : Post [i32]), inv H Δ lps k m →
    LiveLitIn H l1 v1 → LiveLitIn H l2 v2 →
    (∀ r m', inv H Δ lps k m' → (r ≠ 0#32 → v1 = v2) → Q (r, ()) m') →
    Γext "lk_lit_eq" t3 [i32] (cfg.pool, l1, l2, ()) m Q (fun _ _ _ _ => False)
  litType_ok : ∀ H Δ lps k lit l m (Q : Post t1), zoneInv H Δ lps k m → LiveLitIn H lit l →
    (∀ ty H' m', H ⊆_heap H' → zoneInv H' Δ lps k m' →
      (ty ≠ 0#64 → TcInferPost cfg.env cfg.lkenv lps (LiveExprIn H') Δ (.lit l) ty) →
      Q (ty, ()) m') →
    Γext "lk_lit_type" t2 t1 (cfg.rt, lit, ()) m Q (fun _ _ _ _ => False)
  -- Companion Runtime/Core externs (`name*`, `string*`, `nat*`, `expr*`, `list*`, `box`)
  nameEq_ok : ∀ H Δ lps k a b na nb m (Q : Post [i32]), inv H Δ lps k m →
    LiveNameIn H a na → LiveNameIn H b nb →
    (∀ r m', inv H Δ lps k m' → r = (if na == nb then 1#32 else 0#32) → Q (r, ()) m') →
    Γext "lk_name_eq" t3 [i32] (cfg.pool, a, b, ()) m Q (fun _ _ _ _ => False)
  stringEq_ok : ∀ H Δ lps k a b sa sb m (Q : Post [i32]), inv H Δ lps k m →
    LiveStrIn H a sa → LiveStrIn H b sb →
    (∀ r m', inv H Δ lps k m' → r = (if sa == sb then 1#32 else 0#32) → Q (r, ()) m') →
    Γext "lk_string_eq" t2 [i32] (a, b, ()) m Q (fun _ _ _ _ => False)
  natBeq_ok : ∀ H Δ lps k a b na nb m (Q : Post t1), inv H Δ lps k m →
    LiveNatIn H a na → LiveNatIn H b nb →
    (∀ r m', inv H Δ lps k m' → r = (if na = nb then 1#64 else 0#64) → Q (r, ()) m') →
    Γext "lk_nat_beq" t3 t1 (cfg.pool, a, b, ()) m Q (fun _ _ _ _ => False)
  natToU64Sat_ok : ∀ H Δ lps k a n m (Q : Post t1), inv H Δ lps k m → LiveNatIn H a n →
    (∀ r m', inv H Δ lps k m' → r = lkNatToU64Sat n → Q (r, ()) m') →
    Γext "lk_nat_to_u64_sat" t1 t1 (a, ()) m Q (fun _ _ _ _ => False)
  exprData_ok : ∀ H Δ lps k e eE m (Q : Post t1), inv H Δ lps k m → LiveExprIn H e eE →
    (∀ d m', inv H Δ lps k m' → d = eE.data → Q (d, ()) m') →
    Γext "lk_expr_data" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  exprBinderInfo_ok : ∀ H Δ lps k e eE m (Q : Post [i32]), inv H Δ lps k m → LiveExprIn H e eE →
    (∀ r m', inv H Δ lps k m' →
      (∀ nm ty b bi, eE = .lam nm ty b bi → r = bi.toU8.setWidth 32) →
      (∀ nm ty b bi, eE = .forallE nm ty b bi → r = bi.toU8.setWidth 32) →
      Q (r, ()) m') →
    Γext "lk_expr_binder_info" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  exprGetAppNumArgs_ok : ∀ H Δ lps k e eE m (Q : Post t1), inv H Δ lps k m → LiveExprIn H e eE →
    (∀ r m', inv H Δ lps k m' → r = BitVec.ofNat 64 (lkExprAppNumArgs eE) → Q (r, ()) m') →
    Γext "lk_expr_get_app_num_args" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  listHead_ok : ∀ {α : Type} {R : α → BitVec 64 → Prop} H Δ lps k p x xs m (Q : Post t1),
    inv H Δ lps k m → LkListRealizes H LkPersistMap.empty R (x :: xs) p →
    (∀ v m', inv H Δ lps k m' → R x v → Q (v, ()) m') →
    Γext "lk_list_head" t1 t1 (p, ()) m Q (fun _ _ _ _ => False)
  listTail_ok : ∀ {α : Type} {R : α → BitVec 64 → Prop} H Δ lps k p x xs m (Q : Post t1),
    inv H Δ lps k m → LkListRealizes H LkPersistMap.empty R (x :: xs) p →
    (∀ v m', inv H Δ lps k m' → LkListRealizes H LkPersistMap.empty R xs v → Q (v, ()) m') →
    Γext "lk_list_tail" t1 t1 (p, ()) m Q (fun _ _ _ _ => False)
  box_ok : ∀ H Δ lps k n m (Q : Post t1), inv H Δ lps k m →
    (∀ r m', inv H Δ lps k m' → r = lkBox n → Q (r, ()) m') →
    Γext "lk_box" t1 t1 (n, ()) m Q (fun _ _ _ _ => False)

end

/-! ## 3. Private Proof Helpers (`LkHeapTcWf` Preservation, `LkTwoZoneInv` Alloc, & `mR` Lifting) -/

private theorem bv64_sub1_toNat {fl : BitVec 64} (hfl : fl ≠ 0#64) :
    (fl - 1#64).toNat = fl.toNat - 1 := by
  have hne : fl.toNat ≠ 0 := fun hz => hfl (BitVec.eq_of_toNat_eq hz)
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp only [BitVec.toNat_ofNat]; omega))]
  simp only [BitVec.toNat_ofNat]

private theorem bv8_sw32_toNat (b : BitVec 8) : (b.setWidth 32).toNat = b.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide))

private theorem bv8_sw32_eq_ofNat_iff (b : BitVec 8) {n : Nat} (hn : n < 256) :
    b.setWidth 32 = BitVec.ofNat 32 n ↔ b.toNat = n := by
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    rw [bv8_sw32_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide))] at ht
    exact ht
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [bv8_sw32_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide))]
    exact h

private theorem lkHeapTcWf_of_rcOnly {M : Nat} {H : LkHeapMap} {q : BitVec 64} {o : LkHeapObj}
    {hdr' : LeanObjHdr} (hwf : LkHeapTcWf M H) (hq : H q = some o)
    (ht : hdr'.tag = o.hdr.tag) (hoth : hdr'.other = o.hdr.other) :
    LkHeapTcWf M (H.insert q { o with hdr := hdr' }) := by
  have hrev : LkHeapMono (H.insert q { o with hdr := hdr' }) H := by
    intro p o1 ho1
    by_cases hpq : p = q
    · subst hpq; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho1; subst ho1
      exact ⟨o, hq, ht.symm, hoth.symm, rfl⟩
    · simp only [LkHeapMap.insert, hpq, ↓reduceIte] at ho1
      exact ⟨o1, ho1, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, fun p e he => hwf.2.2 p e (lkExpr_realizes_mono hrev he)⟩
  · intro p o1 mpA mpS mpD ls lc hp hpay
    by_cases hpq : p = q
    · subst hpq; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
      exact hwf.1 p o mpA mpS mpD ls lc hq hpay
    · simp only [LkHeapMap.insert, hpq, ↓reduceIte] at hp
      exact hwf.1 p o1 mpA mpS mpD ls lc hp hpay
  · intro p o1 hp c hc
    have hcH : LkLiveObjAt H c := by
      by_cases hpq : p = q
      · subst hpq; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
        exact hwf.2.1 p o hq c hc
      · simp only [LkHeapMap.insert, hpq, ↓reduceIte] at hp
        exact hwf.2.1 p o1 hp c hc
    rcases hcH with rfl | hsc | ⟨oc, hoc⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · by_cases hcq : c = q
      · subst hcq; exact Or.inr (Or.inr ⟨{ o with hdr := hdr' }, by simp [LkHeapMap.insert]⟩)
      · exact Or.inr (Or.inr ⟨oc, by simp [LkHeapMap.insert, hcq, hoc]⟩)

private theorem lkHeapTcWf_of_fresh_insert {M : Nat} {H : LkHeapMap} {p : BitVec 64}
    {eo : LkHeapObj} (hwf : LkHeapTcWf M H) (hfresh : H p = none)
    (hp0 : p ≠ 0#64) (hns : isTaggedScalar p = false)
    (hnotMpz : ∀ a b c d e, eo.pay ≠ .mpz a b c d e)
    (hchLive : ∀ c ∈ eo.pay.children, LkLiveObjAt H c)
    (hpExpr : ∀ e, LiveExprIn (H.insert p eo) p e → lkMDataDepth e ≤ M ∧ LkExprEmptyMData e) :
    LkHeapTcWf M (H.insert p eo) := by
  have hle : H ⊆_heap H.insert p eo := lkHeapLe_of_alloc hfresh
  have hmono : LkHeapMonoOn (fun r => r ≠ p) (H.insert p eo) H := by
    intro r obj hr hobj
    simp only [LkHeapMap.insert, hr, ↓reduceIte] at hobj
    exact ⟨obj, hobj, rfl, rfl, rfl⟩
  have hcl : TwoZoneClosed (H.insert p eo) LkPersistMap.empty (fun r => r ≠ p) := by
    intro r s hr hedge hsp; subst hsp
    rcases hedge with ⟨_, objs, sc, hc, hsIn⟩ | ⟨elems, ha, hsIn⟩
    · rcases hc with ⟨_, _, ⟨obj, hobj, _, _, hpay⟩ | ⟨_, hpers, _⟩⟩
      · simp only [LkHeapMap.insert, hr, ↓reduceIte] at hobj
        have hch : s ∈ obj.pay.children := by rw [hpay]; exact hsIn
        rcases hwf.2.1 r obj hobj s hch with h0 | hsc | ⟨os, hos⟩
        · exact hp0 h0
        · rw [hns] at hsc; cases hsc
        · rw [hfresh] at hos; cases hos
      · cases hpers
    · rcases ha with ⟨_, _, ⟨obj, _, hobj, _, hpay⟩ | ⟨_, _, _, hpers, _⟩⟩
      · simp only [LkHeapMap.insert, hr, ↓reduceIte] at hobj
        have hch : s ∈ obj.pay.children := by rw [hpay]; exact hsIn
        rcases hwf.2.1 r obj hobj s hch with h0 | hsc | ⟨os, hos⟩
        · exact hp0 h0
        · rw [hns] at hsc; cases hsc
        · rw [hfresh] at hos; cases hos
      · cases hpers
  refine ⟨?_, ?_, ?_⟩
  · intro q oq a b c d e hq hpay
    by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      exact absurd hpay (hnotMpz a b c d e)
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
      exact hwf.1 q oq a b c d e hq hpay
  · intro q oq hq c hc
    by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      exact lkLiveObjAt_mono hle (hchLive c hc)
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
      exact lkLiveObjAt_mono hle (hwf.2.1 q oq hq c hc)
  · intro q e he
    by_cases hqp : q = p
    · subst hqp; exact hpExpr e he
    · exact hwf.2.2 q e (lkExpr_realizes_monoOn hmono hcl hqp he)

private theorem liveExprIn_hdr_tag {H : LkHeapMap} {e : BitVec 64} {eE : LkExpr}
    (he : LiveExprIn H e eE) :
    ∃ o : LkHeapObj, H e = some o ∧ o.hdr.tag.toNat = (lkExprTag eE).toNat := by
  have ext : ∀ {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty e tag objs sc →
      ∃ o, H e = some o ∧ o.hdr.tag.toNat = tag := fun hc => by
    rcases hc with ⟨_, _, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩
    · exact ⟨o, ho, ht⟩
    · cases hp
  cases eE with
  | bvar _ => rcases he with ⟨_, hc, _, _⟩; exact ext hc
  | fvar _ | mvar _ | lit _ => rcases he with ⟨_, hc, _⟩; exact ext hc
  | sort _ => rcases he with ⟨_, hc, _, _⟩; exact ext hc
  | const _ _ => rcases he with ⟨_, _, hc, _, _, _⟩; exact ext hc
  | app _ _ | mdata _ _ => rcases he with ⟨_, _, hc, _, _⟩; exact ext hc
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _, _, _⟩; exact ext hc
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _, _, _, _⟩; exact ext hc

private theorem ctor_objs_eq {H : LkHeapMap} {o : BitVec 64} {obj : LkHeapObj}
    {objs1 objs2 : List (BitVec 64)} {sc1 sc2 : List UInt8} {tag : Nat}
    (ho : H o = some obj) (hpay : obj.pay = .ctor objs1 sc1)
    (hc : LkTwoZoneCtor H LkPersistMap.empty o tag objs2 sc2) :
    objs1 = objs2 := by
  rcases hc with ⟨_, _, ⟨o', ho', _, _, hpay'⟩ | ⟨_, hp, _⟩⟩
  · rw [ho] at ho'; injection ho' with heq; subst heq
    rw [hpay] at hpay'; injection hpay'
  · cases hp

private theorem sep_lift_mid {A R F : Mem 64 → Prop} {mR m : Mem 64}
    (hF : (F ⋆ Eq mR) m) (h : (A ⋆ R) mR) : (A ⋆ R ⋆ F) m := by
  have h1 := sep_eq_lift h hF; fperm h1

/-! ### `LkTwoZoneInv` Fresh-Object Allocation Helpers (for `lk_lit_type`) -/

private theorem not_mem_erase_of_nodup (N : Nat) :
    ∀ {xs : List Nat}, xs.Nodup → N ∉ xs.erase N
  | [], _ => by simp
  | a :: as, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    by_cases ha : a = N
    · subst ha; simp [List.erase_cons_head, hnd'.1]
    · simp only [List.erase_cons, beq_iff_eq, ha, ↓reduceIte, List.mem_cons, not_or]
      exact ⟨Ne.symm ha, not_mem_erase_of_nodup N hnd'.2⟩

private theorem nodup_nat_lt_bound :
    ∀ (N : Nat) (xs : List Nat), xs.Nodup → (∀ x ∈ xs, x < N) → xs.length ≤ N
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, hlt => absurd (hlt x List.mem_cons_self) (Nat.not_lt_zero _)
  | N + 1, xs, hnd, hlt => by
    by_cases hmem : N ∈ xs
    · have hnotMem : N ∉ xs.erase N := not_mem_erase_of_nodup N hnd
      have hlen := List.length_erase_of_mem hmem
      have hpos := List.length_pos_of_mem hmem
      have hlt' : ∀ x ∈ xs.erase N, x < N := fun x hx => by
        have hne : x ≠ N := fun h => hnotMem (h ▸ hx)
        have := hlt x (List.mem_of_mem_erase hx); omega
      have ih := nodup_nat_lt_bound N (xs.erase N) (hnd.erase N) hlt'
      omega
    · have hlt' : ∀ x ∈ xs, x < N := fun x hx => by
        have hne : x ≠ N := fun h => hmem (h ▸ hx)
        have := hlt x hx; omega
      exact Nat.le_trans (nodup_nat_lt_bound N xs hnd hlt') (Nat.le_succ N)

private theorem addrs_aligned_length_le {addrs : List (BitVec 64)}
    (hnd : addrs.Nodup) (hal : ∀ p ∈ addrs, p.toNat % 16 = 0) :
    addrs.length ≤ 2 ^ 60 := by
  let xs : List Nat := addrs.map (fun p => p.toNat / 16)
  have hxsNd : xs.Nodup := by
    induction addrs with
    | nil => exact List.Pairwise.nil
    | cons a as ih =>
      have hnd' := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨fun hmem => ?_,
        ih hnd'.2 fun q hq => hal q (List.mem_cons_of_mem _ hq)⟩
      obtain ⟨b, hb, hdiv⟩ := List.mem_map.mp hmem
      dsimp only at hdiv
      have ha16 := hal a List.mem_cons_self
      have hb16 := hal b (List.mem_cons_of_mem _ hb)
      have heq : a = b := BitVec.eq_of_toNat_eq (by omega)
      exact hnd'.1 (heq ▸ hb)
  have hxsLt : ∀ x ∈ xs, x < 2 ^ 60 := fun x hx => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    have := p.isLt; omega
  have hle := nodup_nat_lt_bound (2 ^ 60) xs hxsNd hxsLt
  simpa [xs] using hle

private theorem lkTwoZoneInv_of_heapZone {rt : BitVec 64} {H : LkHeapMap} {m1 : Mem 64}
    (hhz : LkHeapZoneInv rt H [] LkHeapMap.empty m1) :
    LkTwoZoneInv rt H LkPersistMap.empty m1 := by
  have hpersEmp : LkPersistMem LkPersistMap.empty ∅ :=
    ⟨[], List.Pairwise.nil, (fun _ => by simp [LkPersistMap.empty]),
      (fun _ _ h => by cases h), emp_iff.mpr rfl⟩
  have h : (LkHeapZoneInv rt H [] LkHeapMap.empty ⋆ emp) m1 := by rw [sep_emp]; exact hhz
  obtain ⟨ma, mb, hu, hd, h1, h2⟩ := sep_iff.mp h
  exact ⟨fun _ => Or.inr rfl, sep_iff.mpr ⟨ma, mb, hu, hd, h1, emp_iff.mp h2 ▸ hpersEmp⟩⟩

private theorem lkTwoZoneInv_alloc_obj {rt p : BitVec 64} {H : LkHeapMap}
    {regs' : List RegionEntry} {live : AllocMap} {rm : LkRtMeta}
    {addrs dsRest : List (BitVec 64)} {dsCapBytes : Nat} {eo : LkHeapObj}
    {F : Mem 64 → Prop} {m' : Mem 64}
    (hnd : addrs.Nodup) (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hdelLen : rm.delLen = 0) (hdelLe : rm.delLen ≤ rm.delCap)
    (hliveObjs : rm.liveObjs = addrs.length)
    (hcap0 : rm.delCap = 0 → rm.delStack = 0#64 ∧ dsRest = [] ∧ dsCapBytes = 0)
    (hcapPos : 0 < rm.delCap →
      rm.delStack ≠ 0#64 ∧ live rm.delStack = some dsCapBytes ∧
      rm.delCap * 8 ≤ dsCapBytes ∧ dsCapBytes ≤ 2 ^ 64 ∧ dsRest.length = rm.delCap)
    (hwf : ∀ q o, H q = some o →
      q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ live q = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ q ∧ live mpD = some lcap))
    (hliveDom : ∀ q, (∃ c, live q = some c) ↔
      (q ∈ addrs ∨ (0 < rm.delCap ∧ q = rm.delStack) ∨
        ∃ q0 o lcap, H q0 = some o ∧ o.pay.mpzBuf? = some (q, lcap)))
    (hp0 : p ≠ 0#64) (hns : isTaggedScalar p = false) (hal : p.toNat % 16 = 0)
    (hrc : eo.hdr.rc ≠ 0#32) (hliveNone : live p = none)
    (heoWf : eo.pay.Wf eo.hdr eo.cap) (heoMpz : eo.pay.mpzBuf? = none)
    (hm' : (MultiHeapInv rt regs' (live.insert p eo.cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆
      eo.atPtr p ⋆ lkHeapObjsMem H addrs ⋆ F) m') :
    H p = none ∧ H ⊆_heap H.insert p eo ∧
    (LkTwoZoneInv rt (H.insert p eo) LkPersistMap.empty ⋆ F) m' := by
  have hHnone : H p = none := by
    cases hp : H p with
    | none => rfl
    | some o => have hl := (hwf p o hp).2.2.2.2.1; rw [hliveNone] at hl; cases hl
  have hpNotMem : p ∉ addrs := fun hm => by
    obtain ⟨o, ho⟩ := (hdom p).mpr hm; rw [hHnone] at ho; cases ho
  have hlenBound : addrs.length ≤ 2 ^ 60 := addrs_aligned_length_le hnd fun q hq => by
    obtain ⟨o, ho⟩ := (hdom q).mpr hq; exact (hwf q o ho).2.2.1
  have hliveInc : (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat = addrs.length + 1 := by
    rw [hliveObjs, BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : addrs.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : addrs.length + 1 < 2 ^ 64)]
  have hcongr : lkHeapObjsMem (H.insert p eo) addrs = lkHeapObjsMem H addrs := by
    suffices ∀ xs : List (BitVec 64), p ∉ xs →
        lkHeapObjsMem (H.insert p eo) xs = lkHeapObjsMem H xs from this addrs hpNotMem
    intro xs hnot; induction xs with
    | nil => rfl
    | cons y ys ih =>
      funext m0; dsimp only [lkHeapObjsMem]
      have hne : y ≠ p := fun h => hnot (h ▸ List.mem_cons_self)
      rw [show (H.insert p eo) y = H y by simp [LkHeapMap.insert, hne],
        ih fun hm => hnot (List.mem_cons_of_mem _ hm)]
  refine ⟨hHnone, lkHeapLe_of_alloc hHnone, ?_⟩
  let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
  have hdsEq : lkDelStackMem rm [] dsRest dsCapBytes = lkDelStackMem rm' [] dsRest dsCapBytes := rfl
  have hcoreMem : ((MultiHeapInv rt regs' (live.insert p eo.cap) ⋆ lkRtMetaMem rt rm' ⋆
      lkDelStackMem rm' [] dsRest dsCapBytes ⋆
      lkHeapObjsMem (H.insert p eo) (p :: addrs) ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆ F) m' := by
    dsimp only [lkHeapObjsMem]
    rw [show (H.insert p eo) p = some eo by simp [LkHeapMap.insert], hcongr, ← hdsEq]
    have h1 : ((MultiHeapInv rt regs' (live.insert p eo.cap) ⋆ lkRtMetaMem rt rm' ⋆
        lkDelStackMem rm [] dsRest dsCapBytes ⋆
        (eo.atPtr p ⋆ lkHeapObjsMem H addrs) ⋆ emp) ⋆ F) m' := by
      rw [sep_emp]; fperm hm'
    exact h1
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hcoreMem
  refine sep_iff.mpr ⟨m1, m2, hu, hd, lkTwoZoneInv_of_heapZone ?_, h2⟩
  refine ⟨regs', live.insert p eo.cap, rm', p :: addrs, dsRest, dsCapBytes,
    List.nodup_cons.mpr ⟨hpNotMem, hnd⟩, List.Pairwise.nil, fun _ => Or.inr rfl,
    ?_, fun _ => by simp [LkHeapMap.empty], hdelLen, hdelLe, by simp [rm', hliveInc],
    hcap0, fun hcp => ?_, fun q oq hq => ?_, fun q => ?_, h1⟩
  · intro q
    by_cases hqp : q = p
    · subst hqp; simp [LkHeapMap.insert]
    · simp [LkHeapMap.insert, hqp, hdom q]
  · obtain ⟨h1', h2', h3', h4', h5'⟩ := hcapPos hcp
    have hdsNe : rm.delStack ≠ p := fun hc => by rw [hc, hliveNone] at h2'; cases h2'
    exact ⟨h1', by dsimp only [rm']; simp [AllocMap.insert, hdsNe, h2'], h3', h4',
      by simpa using h5'⟩
  · rcases hq with hq | hq
    · by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        exact ⟨hp0, hns, hal, hrc, by simp [AllocMap.insert], heoWf,
          fun _ _ hc => by rw [heoMpz] at hc; cases hc⟩
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
        have w := hwf q oq hq
        refine ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, by simp [AllocMap.insert, hqp, w.2.2.2.2.1],
          w.2.2.2.2.2.1, fun mpD lcap hmb => ?_⟩
        have wm := w.2.2.2.2.2.2 mpD lcap hmb
        have hmpNe : mpD ≠ p := fun hc => by rw [hc, hliveNone] at wm; cases wm.2.2
        exact ⟨wm.1, wm.2.1, by simp [AllocMap.insert, hmpNe, wm.2.2]⟩
    · cases hq
  · constructor
    · rintro ⟨c, hc⟩
      by_cases hqp : q = p
      · subst hqp; exact Or.inl List.mem_cons_self
      · simp only [AllocMap.insert, hqp, ↓reduceIte] at hc
        rcases (hliveDom q).mp ⟨c, hc⟩ with hA | hD | ⟨q0, o0, lc, hq0, hmb⟩
        · exact Or.inl (List.mem_cons_of_mem _ hA)
        · exact Or.inr (Or.inr (Or.inl hD))
        · have hq0ne : q0 ≠ p := fun h => by rw [h, hHnone] at hq0; cases hq0
          exact Or.inr (Or.inr (Or.inr ⟨q0, o0, lc,
            Or.inl (by simp [LkHeapMap.insert, hq0ne, hq0]), hmb⟩))
    · intro hr
      rcases hr with hmem | hq | hds | ⟨q0, o0, lc, hq0 | hq0, hmb⟩
      · rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact ⟨eo.cap, by simp [AllocMap.insert]⟩
        · obtain ⟨c, hc⟩ := (hliveDom q).mpr (Or.inl hmem')
          by_cases hqp : q = p
          · subst hqp; exact ⟨eo.cap, by simp [AllocMap.insert]⟩
          · exact ⟨c, by simp [AllocMap.insert, hqp, hc]⟩
      · cases hq
      · obtain ⟨c, hc⟩ := (hliveDom q).mpr (Or.inr (Or.inl hds))
        by_cases hqp : q = p
        · subst hqp; exact ⟨eo.cap, by simp [AllocMap.insert]⟩
        · exact ⟨c, by simp [AllocMap.insert, hqp, hc]⟩
      · by_cases hq0p : q0 = p
        · subst hq0p
          simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq0; subst hq0
          rw [heoMpz] at hmb; cases hmb
        · simp only [LkHeapMap.insert, hq0p, ↓reduceIte] at hq0
          obtain ⟨c, hc⟩ := (hliveDom q).mpr (Or.inr (Or.inr ⟨q0, o0, lc, hq0, hmb⟩))
          by_cases hqp : q = p
          · subst hqp; exact ⟨eo.cap, by simp [AllocMap.insert]⟩
          · exact ⟨c, by simp [AllocMap.insert, hqp, hc]⟩
      · cases hq0

private theorem lkTwoZoneInv_unpack {rt : BitVec 64} {H : LkHeapMap} {P : Mem 64 → Prop}
    {m : Mem 64} (hm : (LkTwoZoneInv rt H LkPersistMap.empty ⋆ P) m) :
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (addrs dsRest : List (BitVec 64)) (dsCapBytes : Nat),
      addrs.Nodup ∧ (∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) ∧
      rm.delLen = 0 ∧ rm.delLen ≤ rm.delCap ∧ rm.liveObjs = addrs.length ∧
      (rm.delCap = 0 → rm.delStack = 0#64 ∧ dsRest = [] ∧ dsCapBytes = 0) ∧
      (0 < rm.delCap →
        rm.delStack ≠ 0#64 ∧ live rm.delStack = some dsCapBytes ∧
        rm.delCap * 8 ≤ dsCapBytes ∧ dsCapBytes ≤ 2 ^ 64 ∧ dsRest.length = rm.delCap) ∧
      (∀ q o, H q = some o →
        q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧
        o.hdr.rc ≠ 0#32 ∧ live q = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
        (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
          mpD ≠ 0#64 ∧ mpD ≠ q ∧ live mpD = some lcap)) ∧
      (∀ q, (∃ c, live q = some c) ↔
        (q ∈ addrs ∨ (0 < rm.delCap ∧ q = rm.delStack) ∨
          ∃ q0 o lcap, H q0 = some o ∧ o.pay.mpzBuf? = some (q, lcap))) ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
        lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆ P) m := by
  obtain ⟨m1, m2, hu, hd, ⟨_, hsep1⟩, hP⟩ := sep_iff.mp hm
  obtain ⟨mZ, mP, hu1, hd1, hZ, hPers⟩ := sep_iff.mp hsep1
  rcases hPers with ⟨paddrs, _, hpdom, _, hPemp⟩
  have hpNil : paddrs = [] := by
    cases paddrs with
    | nil => rfl
    | cons a _ => obtain ⟨_, hc⟩ := (hpdom a).mpr List.mem_cons_self; cases hc
  subst hpNil; dsimp only [lkPersistObjsMem] at hPemp
  have hmP : mP = ∅ := emp_iff.mp hPemp
  have hZ1 : LkHeapZoneInv rt H [] LkHeapMap.empty m1 := by
    have h0 : (LkHeapZoneInv rt H [] LkHeapMap.empty ⋆ emp) m1 :=
      sep_iff.mpr ⟨mZ, mP, hu1, hd1, hZ, emp_iff.mpr hmP⟩
    rw [sep_emp] at h0; exact h0
  rcases hZ1 with ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, _, _, hdom, _,
    hdelLen, hdelLe, hliveObjs, hcap0, hcapPos, hwf, hliveDom, hmZ⟩
  have hmZ' : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs) m1 := by
    dsimp only [lkHeapObjsMem] at hmZ; rw [sep_emp] at hmZ; exact hmZ
  have hfull : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs) ⋆ P) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hmZ', hP⟩
  refine ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, hdom,
    by simpa using hdelLen, hdelLe, by simpa using hliveObjs, hcap0,
    fun hcp => by obtain ⟨a, b, c, d, e⟩ := hcapPos hcp; exact ⟨a, b, c, d, by simpa using e⟩,
    fun q o hq => hwf q o (Or.inl hq), fun q => ?_, by fperm hfull⟩
  rw [hliveDom q]
  constructor
  · rintro (h1 | h2 | h3 | ⟨q0, o0, lc, hq0 | hq0, hmb⟩)
    · exact Or.inl h1
    · cases h2
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr ⟨q0, o0, lc, hq0, hmb⟩)
    · cases hq0
  · rintro (h1 | h2 | ⟨q0, o0, lc, hq0, hmb⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr ⟨q0, o0, lc, Or.inl hq0, hmb⟩))

private theorem lkTwoZoneInv_pack_same {rt : BitVec 64} {H : LkHeapMap}
    {regs : List RegionEntry} {live : AllocMap} {rm : LkRtMeta}
    {addrs dsRest : List (BitVec 64)} {dsCapBytes : Nat} {Fr : Mem 64 → Prop} {m1 : Mem 64}
    (hnd : addrs.Nodup) (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hdelLen : rm.delLen = 0) (hdelLe : rm.delLen ≤ rm.delCap)
    (hliveObjs : rm.liveObjs = addrs.length)
    (hcap0 : rm.delCap = 0 → rm.delStack = 0#64 ∧ dsRest = [] ∧ dsCapBytes = 0)
    (hcapPos : 0 < rm.delCap →
      rm.delStack ≠ 0#64 ∧ live rm.delStack = some dsCapBytes ∧
      rm.delCap * 8 ≤ dsCapBytes ∧ dsCapBytes ≤ 2 ^ 64 ∧ dsRest.length = rm.delCap)
    (hwfO : ∀ q o, H q = some o →
      q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ live q = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ q ∧ live mpD = some lcap))
    (hliveDom : ∀ q, (∃ c, live q = some c) ↔
      (q ∈ addrs ∨ (0 < rm.delCap ∧ q = rm.delStack) ∨
        ∃ q0 o lcap, H q0 = some o ∧ o.pay.mpzBuf? = some (q, lcap)))
    (hm1 : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      (lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆ Fr)) m1) :
    (LkTwoZoneInv rt H LkPersistMap.empty ⋆ Fr) m1 := by
  have h1 : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆
      lkHeapObjsMem LkHeapMap.empty []) ⋆ Fr) m1 := by
    dsimp only [lkHeapObjsMem]; rw [sep_emp]; fperm hm1
  obtain ⟨ma, mb, hua, hda, ha, hb⟩ := sep_iff.mp h1
  have hlive' : ∀ q, (∃ c, live q = some c) ↔
      (q ∈ addrs ∨ q ∈ ([] : List (BitVec 64)) ∨ (0 < rm.delCap ∧ q = rm.delStack) ∨
        ∃ q0 o lcap, (H q0 = some o ∨ LkHeapMap.empty q0 = some o) ∧
          o.pay.mpzBuf? = some (q, lcap)) := fun q => by
    rw [hliveDom q]
    constructor
    · rintro (a | b | ⟨q0, o0, lc, hq0, hmb⟩)
      · exact Or.inl a
      · exact Or.inr (Or.inr (Or.inl b))
      · exact Or.inr (Or.inr (Or.inr ⟨q0, o0, lc, Or.inl hq0, hmb⟩))
    · rintro (a | b | c | ⟨q0, o0, lc, hq0 | hq0, hmb⟩)
      · exact Or.inl a
      · cases b
      · exact Or.inr (Or.inl c)
      · exact Or.inr (Or.inr ⟨q0, o0, lc, hq0, hmb⟩)
      · cases hq0
  have hhz : LkHeapZoneInv rt H [] LkHeapMap.empty ma :=
    ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, List.Pairwise.nil, (fun _ => Or.inr rfl),
      hdom, (fun _ => by simp [LkHeapMap.empty]), hdelLen, hdelLe, (by simpa using hliveObjs),
      hcap0, (fun hcp => by
        obtain ⟨a, b, c, d, e⟩ := hcapPos hcp; exact ⟨a, b, c, d, by simpa using e⟩),
      (fun q o hq => by rcases hq with hq | hq; exact hwfO q o hq; cases hq), hlive', ha⟩
  exact sep_iff.mpr ⟨ma, mb, hua, hda, lkTwoZoneInv_of_heapZone hhz, hb⟩

private theorem ctor1_u64_atPtr (p f0 d : BitVec 64) (tag : Nat) (cap : Nat) :
    ({ hdr := lkMkCtorHdr tag 1 8, cap := cap,
       pay := .ctor [f0] (scalarToBytes i64 d) } : LkHeapObj).atPtr p =
    (LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag 1 8) ⋆
      cell64 (p + 8#64) f0 ⋆ cell64 (p + 16#64) d ⋆ region (p + 24#64) (cap - 24)) := by
  funext mx; dsimp only [LkHeapObj.atPtr, LkObjPayload.atPtr]
  rw [array64_cons, array64_nil,
    show p + BitVec.ofNat 64 (8 + [f0].length * 8) = p + 16#64 from rfl,
    show bytes (p + 16#64) (scalarToBytes i64 d) = cell64 (p + 16#64) d from rfl,
    show (scalarToBytes i64 d).length = 8 from scalarToBytes_length _ _,
    show 8 + [f0].length * 8 + 8 = 24 from rfl]
  exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem ctor2_u64_atPtr (p f0 f1 d : BitVec 64) (tag : Nat) (cap : Nat) :
    ({ hdr := lkMkCtorHdr tag 2 8, cap := cap,
       pay := .ctor [f0, f1] (scalarToBytes i64 d) } : LkHeapObj).atPtr p =
    (LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag 2 8) ⋆
      cell64 (p + 8#64) f0 ⋆ cell64 (p + 16#64) f1 ⋆ cell64 (p + 24#64) d ⋆
      region (p + 32#64) (cap - 32)) := by
  funext mx; dsimp only [LkHeapObj.atPtr, LkObjPayload.atPtr]
  rw [array64_cons, array64_cons, array64_nil,
    show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + BitVec.ofNat 64 (8 + [f0, f1].length * 8) = p + 24#64 from rfl,
    show bytes (p + 24#64) (scalarToBytes i64 d) = cell64 (p + 24#64) d from rfl,
    show (scalarToBytes i64 d).length = 8 from scalarToBytes_length _ _,
    show 8 + [f0, f1].length * 8 + 8 = 32 from rfl]
  exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem ctor1_u64_wf_cs (f0 d : BitVec 64) (tag : Nat) {cap : Nat}
    (htag : tag ≤ lkMaxCtorTag) (hcapLo : 24 ≤ cap) (hcapHi : cap ≤ 2 ^ 64) :
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr tag 1 8, cap := cap, pay := .ctor [f0] (scalarToBytes i64 d) }
    eo.pay.Wf eo.hdr eo.cap ∧ LkObjCsSzWf eo ∧
      eo.hdr.rc ≠ 0#32 ∧ eo.hdr.tag.toNat = tag ∧ eo.hdr.other.toNat = 1 := by
  dsimp only
  have hlen : (scalarToBytes i64 d).length = 8 := scalarToBytes_length i64 d
  have htEq : (lkMkCtorHdr tag 1 8).tag.toNat = tag := by
    dsimp only [lkMkCtorHdr, lkMaxCtorTag] at htag ⊢
    rw [BitVec.toNat_ofNat]; omega
  have hoth : (lkMkCtorHdr tag 1 8).other.toNat = 1 := by
    dsimp only [lkMkCtorHdr]; decide
  have hrc : (lkMkCtorHdr tag 1 8).rc ≠ 0#32 := by
    dsimp only [lkMkCtorHdr]; decide
  have hcs : (lkMkCtorHdr tag 1 8).csSz.toNat = 24 := by
    dsimp only [lkMkCtorHdr, lkCtorAlignedSize, lkAlign8, lkCtorRawSize]; decide
  refine ⟨⟨by rw [htEq]; exact htag, by rw [hoth]; rfl,
    by dsimp only [List.length_cons, List.length_nil, lkMaxCtorNumObjs]; omega, ?_, hcapHi⟩,
    ?_, hrc, htEq, hoth⟩
  · dsimp only [List.length_cons, List.length_nil]; rw [hlen]; omega
  · intro objs' sc' heq; injection heq with h1 h2; subst h1; subst h2
    dsimp only [List.length_cons, List.length_nil]; rw [hlen, hcs]; omega

private theorem ctor2_u64_wf_cs (f0 f1 d : BitVec 64) (tag : Nat) {cap : Nat}
    (htag : tag ≤ lkMaxCtorTag) (hcapLo : 32 ≤ cap) (hcapHi : cap ≤ 2 ^ 64) :
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr tag 2 8, cap := cap, pay := .ctor [f0, f1] (scalarToBytes i64 d) }
    eo.pay.Wf eo.hdr eo.cap ∧ LkObjCsSzWf eo ∧
      eo.hdr.rc ≠ 0#32 ∧ eo.hdr.tag.toNat = tag ∧ eo.hdr.other.toNat = 2 := by
  dsimp only
  have hlen : (scalarToBytes i64 d).length = 8 := scalarToBytes_length i64 d
  have htEq : (lkMkCtorHdr tag 2 8).tag.toNat = tag := by
    dsimp only [lkMkCtorHdr, lkMaxCtorTag] at htag ⊢
    rw [BitVec.toNat_ofNat]; omega
  have hoth : (lkMkCtorHdr tag 2 8).other.toNat = 2 := by
    dsimp only [lkMkCtorHdr]; decide
  have hrc : (lkMkCtorHdr tag 2 8).rc ≠ 0#32 := by
    dsimp only [lkMkCtorHdr]; decide
  have hcs : (lkMkCtorHdr tag 2 8).csSz.toNat = 32 := by
    dsimp only [lkMkCtorHdr, lkCtorAlignedSize, lkAlign8, lkCtorRawSize]; decide
  refine ⟨⟨by rw [htEq]; exact htag, by rw [hoth]; rfl,
    by dsimp only [List.length_cons, List.length_nil, lkMaxCtorNumObjs]; omega, ?_, hcapHi⟩,
    ?_, hrc, htEq, hoth⟩
  · dsimp only [List.length_cons, List.length_nil]; rw [hlen]; omega
  · intro objs' sc' heq; injection heq with h1 h2; subst h1; subst h2
    dsimp only [List.length_cons, List.length_nil]; rw [hlen, hcs]; omega

private theorem lkUnivTcInv_split_multiHeap {cfg : LkUnivTcCfg} {H : LkHeapMap}
    {Δ : VLCtx} {lps : List LkName} {k : Nat} {m : Mem 64}
    (hm : lkUnivTcInv cfg H Δ lps k m) :
    ∃ (regs : List RegionEntry) (live : AllocMap) (addrs : List (BitVec 64))
      (mR : Mem 64) (F0 : Mem 64 → Prop),
      addrs.Nodup ∧ (∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) ∧
      (∀ q o, H q = some o → o.pay.Wf o.hdr o.cap) ∧
      (MultiHeapInv cfg.rt regs live ⋆ Eq mR) m ∧
      (lkHeapObjsMem H addrs ⋆ F0) mR ∧
      (∀ regs' m', (MultiHeapInv cfg.rt regs' live ⋆ Eq mR) m' →
        lkUnivTcInv cfg H Δ lps k m') := by
  rcases hm with ⟨hctx, hne8, hwfTc, sh, sn, lctxPool, lp, rd, maxRd, fl, d1, d2, dn, hk, nm,
    ds, er, err, dp, hfl, hchain, hlp, hsep⟩
  let Fr : Mem 64 → Prop :=
    lkEnvLiveMem H cfg.envP cfg.lkenv ⋆
    lkTcFieldsMem cfg.tc cfg.st sh sn lctxPool ds er lp rd maxRd fl err dp d1 d2 dn hk nm ⋆
    lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆ cfg.stTail H ⋆ cfg.F
  have hcoreF : (LkLiveHeapInvCore cfg.rt H ⋆ Fr) m := by dsimp only [Fr]; fperm hsep
  obtain ⟨mC, mFr, huCF, hdCF, ⟨regs, live, rm, addrs, hnd, hdom, hwfO, hmC⟩, hFr⟩ :=
    sep_iff.mp hcoreF
  have hsplit : (MultiHeapInv cfg.rt regs live ⋆
      (lkHeapObjsMem H addrs ⋆ lkRtMetaMem cfg.rt rm ⋆ Fr)) m := by
    have h0 : ((MultiHeapInv cfg.rt regs live ⋆ lkRtMetaMem cfg.rt rm ⋆
        lkHeapObjsMem H addrs) ⋆ Fr) m := sep_iff.mpr ⟨mC, mFr, huCF, hdCF, hmC, hFr⟩
    fperm h0
  obtain ⟨mA, mR, huR, hdR, hA, hR⟩ := sep_iff.mp hsplit
  refine ⟨regs, live, addrs, mR, lkRtMetaMem cfg.rt rm ⋆ Fr, hnd, hdom,
    fun q o hq => (hwfO q o hq).2.2.2.2.2.1, sep_iff.mpr ⟨mA, mR, huR, hdR, hA, rfl⟩,
    by fperm hR, fun regs' m' hm' => ?_⟩
  obtain ⟨mA', mR', hu', hd', hA', hR'⟩ := sep_iff.mp hm'; subst hR'
  have h0 : ((MultiHeapInv cfg.rt regs' live ⋆ lkRtMetaMem cfg.rt rm ⋆
      lkHeapObjsMem H addrs) ⋆ Fr) m' := by
    have hc := sep_iff.mpr ⟨mA', mR, hu', hd', hA', hR⟩; fperm hc
  obtain ⟨m1, m2, hu1, hd1, h1, h2⟩ := sep_iff.mp h0
  have hsep' : (LkLiveHeapInvCore cfg.rt H ⋆ Fr) m' :=
    sep_iff.mpr ⟨m1, m2, hu1, hd1, ⟨regs', live, rm, addrs, hnd, hdom, hwfO, h1⟩, h2⟩
  exact ⟨hctx, hne8, hwfTc, sh, sn, lctxPool, lp, rd, maxRd, fl, d1, d2, dn, hk, nm,
    ds, er, err, dp, hfl, hchain, hlp, by dsimp only [Fr] at hsep'; fperm hsep'⟩

private theorem lkUnivTcInv_objs_mem {cfg : LkUnivTcCfg} {H : LkHeapMap}
    {Δ : VLCtx} {lps : List LkName} {k : Nat} {m : Mem 64}
    (hm : lkUnivTcInv cfg H Δ lps k m) :
    ∃ (addrs : List (BitVec 64)) (F0 : Mem 64 → Prop),
      addrs.Nodup ∧ (∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) ∧
      (∀ q o, H q = some o → o.pay.Wf o.hdr o.cap) ∧ (lkHeapObjsMem H addrs ⋆ F0) m := by
  obtain ⟨_, _, addrs, mR, F0, hnd, hdom, hwfO, hLift, hR, _⟩ := lkUnivTcInv_split_multiHeap hm
  exact ⟨addrs, F0 ⋆ _, hnd, hdom, hwfO, by have h := sep_lift_mid hLift hR; fperm h⟩

/-! ## 4. Main Instantiation Theorem (`lkUnivTcCicRuntimePart_of_specs`) -/

private theorem lkHeapTcWf_incAtN {M : Nat} {H : LkHeapMap} (hwf : LkHeapTcWf M H)
    (o : BitVec 64) (n : Nat) : LkHeapTcWf M (H.incAtN o n) := by
  unfold LkHeapMap.incAtN
  cases ho : H o with
  | none => exact hwf
  | some obj =>
    have hf : (lkIncRcN obj.hdr n).tag = obj.hdr.tag ∧
        (lkIncRcN obj.hdr n).other = obj.hdr.other := by
      unfold lkIncRcN; split
      · exact ⟨rfl, rfl⟩
      · split
        · split <;> exact ⟨rfl, rfl⟩
        · split
          · exact ⟨rfl, rfl⟩
          · split <;> exact ⟨rfl, rfl⟩
    exact lkHeapTcWf_of_rcOnly hwf ho hf.1 hf.2

private theorem lkHeapTcWf_decSharedAt {M : Nat} {H : LkHeapMap} (hwf : LkHeapTcWf M H)
    (o : BitVec 64) : LkHeapTcWf M (H.decSharedAt o) := by
  unfold LkHeapMap.decSharedAt
  cases ho : H o with
  | none => exact hwf
  | some obj =>
    have hf : (lkDecRc1 obj.hdr).tag = obj.hdr.tag ∧
        (lkDecRc1 obj.hdr).other = obj.hdr.other := by
      unfold lkDecRc1; split
      · exact ⟨rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl⟩
    exact lkHeapTcWf_of_rcOnly hwf ho hf.1 hf.2

private theorem lkUnivTcInv_repack {cfg : LkUnivTcCfg} {H H' : LkHeapMap}
    {Δ : VLCtx} {lps : List LkName} {k : Nat}
    {sh sn lctxPool lp rd maxRd fl d1 d2 dn hk nm : BitVec 64}
    {ds er err dp : BitVec 32} {m' : Mem 64}
    (hctx : cfg.env.CtxWF lps.length Δ.toVCtx) (hne8 : cfg.tc + 8#64 ≠ 0#64)
    (hwf' : LkHeapTcWf cfg.M H') (hfl : fl.toNat ≤ k)
    (hchain : LiveVLCtxChainIn cfg.env cfg.lkenv lps H sh Δ)
    (hlp : LiveLpsIn H lp lps) (hle : H ⊆_heap H')
    (hCore' : (LkLiveHeapInvCore cfg.rt H' ⋆
      (lkEnvLiveMem H cfg.envP cfg.lkenv ⋆
       lkTcFieldsMem cfg.tc cfg.st sh sn lctxPool ds er lp rd maxRd fl
         err dp d1 d2 dn hk nm ⋆
       lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆ cfg.stTail H ⋆ cfg.F)) m') :
    lkUnivTcInv cfg H' Δ lps k m' :=
  ⟨hctx, hne8, hwf', sh, sn, lctxPool, lp, rd, maxRd, fl, d1, d2, dn, hk, nm,
    ds, er, err, dp, hfl, liveVLCtxChainIn_mono hle hchain, liveLpsIn_mono hle hlp,
    lkTcTailFrame_mono_on hle.to_on (heapClosed_true H)
      (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) hCore'⟩

private theorem lkUnivTcZoneInv_repack {cfg : LkUnivTcCfg} {H H' : LkHeapMap}
    {Δ : VLCtx} {lps : List LkName} {k : Nat}
    {sh sn lctxPool lp rd maxRd fl d1 d2 dn hk nm : BitVec 64}
    {ds er err dp : BitVec 32} {m' : Mem 64}
    (hctx : cfg.env.CtxWF lps.length Δ.toVCtx) (hne8 : cfg.tc + 8#64 ≠ 0#64)
    (hwf' : LkHeapTcWf cfg.M H') (hcs' : ∀ p o, H' p = some o → LkObjCsSzWf o)
    (hfl : fl.toNat ≤ k)
    (hchain : LiveVLCtxChainIn cfg.env cfg.lkenv lps H sh Δ)
    (hlp : LiveLpsIn H lp lps) (hle : H ⊆_heap H')
    (hTz' : (LkTwoZoneInv cfg.rt H' LkPersistMap.empty ⋆
      (lkEnvLiveMem H cfg.envP cfg.lkenv ⋆
       lkTcFieldsMem cfg.tc cfg.st sh sn lctxPool ds er lp rd maxRd fl
         err dp d1 d2 dn hk nm ⋆
       lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆ cfg.stTail H ⋆ cfg.F)) m') :
    lkUnivTcZoneInv cfg H' Δ lps k m' :=
  ⟨hctx, hne8, hwf', hcs', sh, sn, lctxPool, lp, rd, maxRd, fl, d1, d2, dn, hk, nm,
    ds, er, err, dp, hfl, liveVLCtxChainIn_mono hle hchain, liveLpsIn_mono hle hlp,
    lkTcTailFrame_mono_on (Core := fun H0 => LkTwoZoneInv cfg.rt H0 LkPersistMap.empty)
      hle.to_on (heapClosed_true H) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) hTz'⟩

private theorem lkLevelSuccData_eq {uE : LkLevel} (_ : uE.DepthBounded) :
    lkLevelSuccData uE.data = (LkLevel.succ uE).data := rfl

private theorem lkExprSortData_eq {uE : LkLevel} (hb : uE.DepthBounded) :
    lkExprSortData uE.data = (LkExpr.sort uE).data := by
  have hi := lkLevel_data_invariant uE hb
  dsimp only [lkExprSortData, LkExpr.data]
  rw [hi.1, hi.2.1]
  cases uE.structHasMVar <;> cases uE.structHasParam <;> rfl

private theorem lkUnivTcInv_levelMkSucc_step {cfg : LkUnivTcCfg} {Γext : Env}
    (hSpec : Γext.Has "lk_level_mk_succ" lkLevelMkSuccSpec)
    {H : LkHeapMap} {Δ : VLCtx} {lps : List LkName} {k : Nat} {u : BitVec 64} {uE : LkLevel}
    {m : Mem 64} {Q : Post t1}
    (hm : lkUnivTcInv cfg H Δ lps k m) (hu : LiveLevelIn H u uE)
    (hdb : uE.DepthBounded) (hnf : LkDecNonFreeAt H u)
    (hQ : ∀ r H' m', H ⊆_heap H' → lkUnivTcInv cfg H' Δ lps k m' →
      (r ≠ 0#64 → LiveLevelIn H' r (.succ uE) ∧ (LkLevel.succ uE).DepthBounded) → Q (r, ()) m') :
    Γext "lk_level_mk_succ" t2 t1 (cfg.rt, u, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkLevelMkSuccSpec]
  have hinv := lkUnivTcInv_liveHeapInv hm
  refine ⟨uE.data, lkLiveHeapInv_extract_level_data hinv hu, ?_⟩
  rcases hm with ⟨hctx, hne8, hwfTc, sh, sn, lctxPool, lp, rd, maxRd, fl, d1, d2, dn, hk, nm,
    ds, er, err, dp, hfl, hchain, hlp, hsep⟩
  let Fr : Mem 64 → Prop :=
    lkEnvLiveMem H cfg.envP cfg.lkenv ⋆
    lkTcFieldsMem cfg.tc cfg.st sh sn lctxPool ds er lp rd maxRd fl err dp d1 d2 dn hk nm ⋆
    lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆ cfg.stTail H ⋆ cfg.F
  have hcoreF : (LkLiveHeapInvCore cfg.rt H ⋆ Fr) m := by dsimp only [Fr]; fperm hsep
  have hdecOom : ∀ m1, (LkLiveHeapInvCore cfg.rt H ⋆ Fr) m1 →
      lkDecCoreSpec (cfg.rt, u, ()) m1 (fun _ m2 => Q (0#64, ()) m2) (fun _ _ _ _ => False) := by
    intro m1 hm1
    exact lkLiveHeapInvCore_dec_nonfree_step hnf hm1 fun _ m2 hm2 =>
      hQ 0#64 (H.decSharedAt u) m2 (lkHeapLe_of_decSharedAt H u)
        (lkUnivTcInv_repack hctx hne8 (lkHeapTcWf_decSharedAt hwfTc u) hfl hchain hlp
          (lkHeapLe_of_decSharedAt H u) hm2)
        (fun hc => absurd rfl hc)
  by_cases hbig : lkLevelMaxDepth < lkLvlDataDepth uE.data + 1
  · rw [ite_eq_left hbig]; exact hdecOom m hcoreF
  · rw [ite_eq_right hbig]
    have hdbSucc : (LkLevel.succ uE).DepthBounded := by
      have hi := lkLevel_data_invariant uE hdb
      change uE.structDepth + 1 ≤ lkLevelMaxDepth
      rw [← hi.2.2]; exact Nat.le_of_not_lt hbig
    obtain ⟨mC, mFr, huCF, hdCF, ⟨regs, live, rm, addrs, hnd, hdom, hwfO, hmC⟩, hFr⟩ :=
      sep_iff.mp hcoreF
    have hpack : (MultiHeapInv cfg.rt regs live ⋆ lkRtMetaMem cfg.rt rm ⋆
        (lkHeapObjsMem H addrs ⋆ Fr)) m := by
      have h0 : ((MultiHeapInv cfg.rt regs live ⋆ lkRtMetaMem cfg.rt rm ⋆
          lkHeapObjsMem H addrs) ⋆ Fr) m := sep_iff.mpr ⟨mC, mFr, huCF, hdCF, hmC, hFr⟩
      fperm h0
    refine ⟨regs, live, rm, lkHeapObjsMem H addrs ⋆ Fr, hpack, fun m1 _ hm1 => ?_,
      fun p m' hres => ?_⟩
    · refine hdecOom m1 ?_
      have h0 : ((MultiHeapInv cfg.rt regs live ⋆ lkRtMetaMem cfg.rt rm ⋆
          lkHeapObjsMem H addrs) ⋆ Fr) m1 := by fperm hm1
      obtain ⟨m1a, m1b, hu1, hd1, h1a, h1b⟩ := sep_iff.mp h0
      exact sep_iff.mpr ⟨m1a, m1b, hu1, hd1, ⟨regs, live, rm, addrs, hnd, hdom, hwfO, h1a⟩, h1b⟩
    · rcases hres with ⟨regs', cap, _, hp0, hal, hns, h24, hcapEq, hliveNone, hm'⟩
      have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
      let eo : LkHeapObj :=
        { hdr := lkMkCtorHdr 1 1 8, cap := cap,
          pay := .ctor [u] (scalarToBytes i64 (lkLevelSuccData uE.data)) }
      obtain ⟨heoWf, heoCs, heoRc, heoTag, heoOth⟩ :=
        ctor1_u64_wf_cs u (lkLevelSuccData uE.data) 1 (by decide) h24 hcapLt
      have hm'Eo : (MultiHeapInv cfg.rt regs' (live.insert p eo.cap) ⋆
          lkRtMetaMem cfg.rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
          eo.atPtr p ⋆ lkHeapObjsMem H addrs ⋆ Fr) m' := by
        dsimp only [eo]; rw [ctor1_u64_atPtr]; fperm hm'
      obtain ⟨hfresh, hle, hCore'⟩ := lkLiveHeapInvCore_alloc_obj hnd hdom hwfO hp0 hns hal
        heoRc hliveNone heoWf heoCs rfl hm'Eo
      have hwfTc' : LkHeapTcWf cfg.M (H.insert p eo) := by
        refine lkHeapTcWf_of_fresh_insert hwfTc hfresh hp0 hns
          (fun _ _ _ _ _ hc => by cases hc)
          (fun c hc => by
            dsimp only [eo, LkObjPayload.children] at hc
            simp only [List.mem_singleton] at hc; subst hc
            exact liveLevelIn_liveObjAt hu)
          (fun e he => ?_)
        obtain ⟨obj, hobj, htag⟩ := liveExprIn_hdr_tag he
        simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hobj; subst hobj
        have ht1 : (lkExprTag e).toNat = 1 := by rw [← htag, heoTag]
        cases e <;> simp [lkExprTag] at ht1; exact ⟨Nat.zero_le _, trivial⟩
      have hinv' := lkUnivTcInv_repack hctx hne8 hwfTc' hfl hchain hlp hle hCore'
      have hsuccReal : LiveLevelIn (H.insert p eo) p (.succ uE) :=
        ⟨u, ⟨hp0, hns, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth,
          by dsimp only [eo]; rw [lkLevelSuccData_eq hdb]⟩⟩, liveLevelIn_mono hle hu⟩
      exact hQ p (H.insert p eo) m' hle hinv' fun _ => ⟨hsuccReal, hdbSucc⟩

private theorem lkUnivTcInv_exprMkSort_step {cfg : LkUnivTcCfg} {Γext : Env}
    (hSpec : Γext.Has "lk_expr_mk_sort" lkExprMkSortSpec)
    {H : LkHeapMap} {Δ : VLCtx} {lps : List LkName} {k : Nat} {u : BitVec 64} {uE : LkLevel}
    {m : Mem 64} {Q : Post t1}
    (hm : lkUnivTcInv cfg H Δ lps k m) (hu : LiveLevelIn H u uE)
    (hdb : uE.DepthBounded) (hnf : LkDecNonFreeAt H u)
    (hQ : ∀ r H' m', H ⊆_heap H' → lkUnivTcInv cfg H' Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.sort uE)) → Q (r, ()) m') :
    Γext "lk_expr_mk_sort" t2 t1 (cfg.rt, u, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkExprMkSortSpec]
  have hinv := lkUnivTcInv_liveHeapInv hm
  have hLAt := lkLiveHeapInv_extract_level_data hinv hu
  rcases hm with ⟨hctx, hne8, hwfTc, sh, sn, lctxPool, lp, rd, maxRd, fl, d1, d2, dn, hk, nm,
    ds, er, err, dp, hfl, hchain, hlp, hsep⟩
  let Fr : Mem 64 → Prop :=
    lkEnvLiveMem H cfg.envP cfg.lkenv ⋆
    lkTcFieldsMem cfg.tc cfg.st sh sn lctxPool ds er lp rd maxRd fl err dp d1 d2 dn hk nm ⋆
    lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆ cfg.stTail H ⋆ cfg.F
  have hcoreF : (LkLiveHeapInvCore cfg.rt H ⋆ Fr) m := by dsimp only [Fr]; fperm hsep
  obtain ⟨mC, mFr, huCF, hdCF, ⟨regs, live, rm, addrs, hnd, hdom, hwfO, hmC⟩, hFr⟩ :=
    sep_iff.mp hcoreF
  have hpack : (MultiHeapInv cfg.rt regs live ⋆ lkRtMetaMem cfg.rt rm ⋆
      (lkHeapObjsMem H addrs ⋆ Fr)) m := by
    have h0 : ((MultiHeapInv cfg.rt regs live ⋆ lkRtMetaMem cfg.rt rm ⋆
        lkHeapObjsMem H addrs) ⋆ Fr) m := sep_iff.mpr ⟨mC, mFr, huCF, hdCF, hmC, hFr⟩
    fperm h0
  refine ⟨uE.data, regs, live, rm, lkHeapObjsMem H addrs ⋆ Fr, hLAt, hpack, fun m1 _ hm1 => ?_,
    fun p m' hres => ?_⟩
  · have hcore1 : (LkLiveHeapInvCore cfg.rt H ⋆ Fr) m1 := by
      have h0 : ((MultiHeapInv cfg.rt regs live ⋆ lkRtMetaMem cfg.rt rm ⋆
          lkHeapObjsMem H addrs) ⋆ Fr) m1 := by fperm hm1
      obtain ⟨m1a, m1b, hu1, hd1, h1a, h1b⟩ := sep_iff.mp h0
      exact sep_iff.mpr ⟨m1a, m1b, hu1, hd1, ⟨regs, live, rm, addrs, hnd, hdom, hwfO, h1a⟩, h1b⟩
    exact lkLiveHeapInvCore_dec_nonfree_step hnf hcore1 fun _ m2 hm2 =>
      hQ 0#64 (H.decSharedAt u) m2 (lkHeapLe_of_decSharedAt H u)
        (lkUnivTcInv_repack hctx hne8 (lkHeapTcWf_decSharedAt hwfTc u) hfl hchain hlp
          (lkHeapLe_of_decSharedAt H u) hm2)
        (fun hc => absurd rfl hc)
  · rcases hres with ⟨regs', cap, _, hp0, hal, hns, h24, hcapEq, hliveNone, hm'⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 3 1 8, cap := cap,
        pay := .ctor [u] (scalarToBytes i64 (lkExprSortData uE.data)) }
    obtain ⟨heoWf, heoCs, heoRc, heoTag, heoOth⟩ :=
      ctor1_u64_wf_cs u (lkExprSortData uE.data) 3 (by decide) h24 hcapLt
    have hm'Eo : (MultiHeapInv cfg.rt regs' (live.insert p eo.cap) ⋆
        lkRtMetaMem cfg.rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        eo.atPtr p ⋆ lkHeapObjsMem H addrs ⋆ Fr) m' := by
      dsimp only [eo]; rw [ctor1_u64_atPtr]; fperm hm'
    obtain ⟨hfresh, hle, hCore'⟩ := lkLiveHeapInvCore_alloc_obj hnd hdom hwfO hp0 hns hal
      heoRc hliveNone heoWf heoCs rfl hm'Eo
    have hwfTc' : LkHeapTcWf cfg.M (H.insert p eo) := by
      refine lkHeapTcWf_of_fresh_insert hwfTc hfresh hp0 hns
        (fun _ _ _ _ _ hc => by cases hc)
        (fun c hc => by
          dsimp only [eo, LkObjPayload.children] at hc
          simp only [List.mem_singleton] at hc; subst hc
          exact liveLevelIn_liveObjAt hu)
        (fun e he => ?_)
      obtain ⟨obj, hobj, htag⟩ := liveExprIn_hdr_tag he
      simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hobj; subst hobj
      have ht3 : (lkExprTag e).toNat = 3 := by rw [← htag, heoTag]
      cases e <;> simp [lkExprTag] at ht3; exact ⟨Nat.zero_le _, trivial⟩
    have hinv' := lkUnivTcInv_repack hctx hne8 hwfTc' hfl hchain hlp hle hCore'
    have hsortReal : LiveExprIn (H.insert p eo) p (.sort uE) :=
      ⟨u, ⟨hp0, hns, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth,
        by dsimp only [eo]; rw [lkExprSortData_eq hdb]⟩⟩, liveLevelIn_mono hle hu, hdb⟩
    exact hQ p (H.insert p eo) m' hle hinv' fun _ => hsortReal

private theorem lkUnivTcZoneInv_litType_step {cfg : LkUnivTcCfg} {Γext : Env}
    (hSpec : Γext.Has "lk_lit_type" lkLitTypeSpec) (hLit : EnvLitTypesOk cfg.env)
    {H : LkHeapMap} {Δ : VLCtx} {lps : List LkName} {k : Nat} {lit : BitVec 64} {l : LkLiteral}
    {m : Mem 64} {Q : Post t1}
    (hm : lkUnivTcZoneInv cfg H Δ lps k m) (hl : LiveLitIn H lit l)
    (hQ : ∀ ty H' m', H ⊆_heap H' → lkUnivTcZoneInv cfg H' Δ lps k m' →
      (ty ≠ 0#64 → TcInferPost cfg.env cfg.lkenv lps (LiveExprIn H') Δ (.lit l) ty) →
      Q (ty, ()) m') :
    Γext "lk_lit_type" t2 t1 (cfg.rt, lit, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkLitTypeSpec]
  have hinvL := lkUnivTcZoneInv_liveHeapInv hm
  have hlitTag : ∃ (tag : BitVec 32) (o : LkHeapObj),
      isTaggedScalar lit = false ∧ H lit = some o ∧ o.hdr.tag.setWidth 32 = tag ∧
      lkLitTypePure l = .const (.str .anonymous (lkLitTypeBytes tag)) [] := by
    cases l with
    | natVal _ =>
      rcases hl with ⟨_, ⟨_, hns, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact ⟨0#32, o, hns, ho, (bv8_sw32_eq_ofNat_iff o.hdr.tag (by decide)).mpr ht, rfl⟩
      · cases hp
    | strVal _ =>
      rcases hl with ⟨_, ⟨_, hns, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact ⟨1#32, o, hns, ho, (bv8_sw32_eq_ofNat_iff o.hdr.tag (by decide)).mpr ht, rfl⟩
      · cases hp
  obtain ⟨tag, olit, hnsLit, holit, htagEq, hpureEq⟩ := hlitTag
  obtain ⟨Rlit, hRlit⟩ := lkLiveHeapInv_extract_hdr hinvL holit
  dsimp only [lkObjTagSpec]; rw [ite_eq_right (by simp [hnsLit])]
  refine ⟨olit.hdr, Rlit, hRlit, ?_⟩
  rw [htagEq]
  let bs := lkLitTypeBytes tag
  have hbsLen : bs.length = 3 ∨ bs.length = 6 := by
    dsimp only [bs, lkLitTypeBytes]; split
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hm with ⟨hctx, hne8, hwfTc, hcs0, sh, sn, lctxPool, lp, rd, maxRd, fl, d1, d2, dn, hk, nm,
    ds, er, err, dp, hfl, hchain, hlp, hsep⟩
  let Fr : Mem 64 → Prop :=
    lkEnvLiveMem H cfg.envP cfg.lkenv ⋆
    lkTcFieldsMem cfg.tc cfg.st sh sn lctxPool ds er lp rd maxRd fl err dp d1 d2 dn hk nm ⋆
    lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆ cfg.stTail H ⋆ cfg.F
  have htzF : (LkTwoZoneInv cfg.rt H LkPersistMap.empty ⋆ Fr) m := by dsimp only [Fr]; fperm hsep
  obtain ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, hdom, hdelLen, hdelLe, hliveObjs,
    hcap0, hcapPos, hwfO, hliveDom, hmUnp⟩ := lkTwoZoneInv_unpack htzF
  refine ⟨regs, live, rm, lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆ Fr,
    by fperm hmUnp, fun m1 _ hm1 => ?_, fun s regs1 capS m2 _ hs0 halS hnsS htotS hcapSEq
      _ _ hfitS hliveNoneS hm2 => ?_⟩
  · -- OOM at step 1 (`lk_alloc_string`)
    have htz1 := lkTwoZoneInv_pack_same hnd hdom hdelLen hdelLe hliveObjs hcap0 hcapPos hwfO
      hliveDom hm1
    exact hQ 0#64 H m1 (LkHeapLe.refl H)
      (lkUnivTcZoneInv_repack hctx hne8 hwfTc hcs0 hfl hchain hlp (LkHeapLe.refl H) htz1)
      fun hc => absurd rfl hc
  · -- Step 1 succeeded: `s` allocated as `eo_s := lkFreshAsciiStrObj bs capS`
    let eoS : LkHeapObj := lkFreshAsciiStrObj bs capS
    have heoSWf : eoS.pay.Wf eoS.hdr eoS.cap := by
      dsimp only [eoS, lkFreshAsciiStrObj, LkObjPayload.Wf]
      refine ⟨by decide, by omega, Nat.le_refl _, by simp, by omega, by omega⟩
    have heoSCs : LkObjCsSzWf eoS := fun _ _ hc => by cases hc
    obtain ⟨hfreshS, hle1, htz1⟩ := lkTwoZoneInv_alloc_obj hnd hdom hdelLen hdelLe hliveObjs
      hcap0 hcapPos hwfO hliveDom hs0 hnsS halS (by dsimp only [eoS, lkFreshAsciiStrObj]; decide)
      hliveNoneS heoSWf rfl (by dsimp only [eoS, lkFreshAsciiStrObj]; fperm hm2)
    let H1 := H.insert s eoS
    have hcs1 : ∀ q o, H1 q = some o → LkObjCsSzWf o := fun q o hq => by
      by_cases hqs : q = s
      · subst hqs; simp only [H1, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
        subst hq; exact heoSCs
      · simp only [H1, LkHeapMap.insert, hqs, ↓reduceIte] at hq; exact hcs0 q o hq
    have hwfTc1 : LkHeapTcWf cfg.M H1 :=
      lkHeapTcWf_of_fresh_insert hwfTc hfreshS hs0 hnsS (fun _ _ _ _ _ hc => by cases hc)
        (fun _ hc => by cases hc)
        (fun e he => by
          obtain ⟨obj, hobj, htag⟩ := liveExprIn_hdr_tag he
          simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hobj; subst hobj
          have ht249 : (lkExprTag e).toNat = 249 := by rw [← htag]; rfl
          cases e <;> simp [lkExprTag] at ht249)
    -- Step 2: `lkNameMkStrSpec (cfg.rt, 1#64, s, ())`
    obtain ⟨regs1', live1, rm1, addrs1, dsRest1, dsCapBytes1, hnd1, hdom1, hdelLen1, hdelLe1,
      hliveObjs1, hcap01, hcapPos1, hwfO1, hliveDom1, hm2Unp⟩ := lkTwoZoneInv_unpack htz1
    have heoSTag : eoS.hdr.tag.toNat = lkTagString := by
      dsimp only [eoS, lkFreshAsciiStrObj]; decide
    have heoSLast : lkRcIsLastRef eoS.hdr.rc = true := by
      dsimp only [eoS, lkFreshAsciiStrObj]; decide
    have hstrMemAt : lkStringMemAt s bs m2 := by
      refine lkHeapObjsMem_to_stringMemAt hdom1 (fun q o hq => (hwfO1 q o hq).2.2.2.2.2.1)
        (by fperm hm2Unp) ⟨hs0, hnsS, by omega, Or.inl ⟨eoS, bs.length + 1, bs.length + 1,
          bs.length, by simp [LkHeapMap.insert], heoSTag, rfl, rfl⟩⟩
    dsimp only [lkNameMkStrSpec]
    refine ⟨(LkName.anonymous).hash, bs, regs1', live1, rm1,
      lkDelStackMem rm1 [] dsRest1 dsCapBytes1 ⋆ lkHeapObjsMem H1 addrs1 ⋆ Fr,
      by dsimp only [lkNameHashAt]; rw [ite_eq_left (by decide)]; rfl, hstrMemAt,
      by fperm hm2Unp, fun m3 _ hm3 => ?_, fun nmP m3 hresNm => ?_⟩
    · -- OOM at step 2 (`lk_name_mk_str`): dec `1#64` (scalar), dec `s` (free `eoS`, restore `H`!)
      right; dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr (by decide))]
      left; right; dsimp only [lkDecUncondSpec]
      have htz3 := lkTwoZoneInv_pack_same hnd1 hdom1 hdelLen1 hdelLe1 hliveObjs1 hcap01 hcapPos1
        hwfO1 hliveDom1 hm3
      have heraseS : H1.erase s = H := by
        funext q; by_cases hqs : q = s
        · subst hqs; simp [LkHeapMap.erase, hfreshS]
        · simp [H1, LkHeapMap.erase, LkHeapMap.insert, hqs]
      refine ⟨H1, LkPersistMap.empty, Fr, htz3, Or.inr (Or.inr ⟨eoS, 0, fun H' => H' = H,
        by simp [H1, LkHeapMap.insert], heoSLast, ?_, fun H' m4 hEq htz4 => ?_⟩)⟩
      · dsimp only [LkWorklistDropOomSafe, eoS, lkFreshAsciiStrObj, LkObjPayload.children,
          LkDecChildrenOomPost]
        exact ⟨rfl, rfl, heraseS⟩
      · rw [hEq] at htz4
        exact hQ 0#64 H m4 (LkHeapLe.refl H)
          (lkUnivTcZoneInv_repack hctx hne8 hwfTc hcs0 hfl hchain hlp (LkHeapLe.refl H) htz4)
          fun hc => absurd rfl hc
    · -- Step 2 succeeded: `nmP` allocated as `Name.str .anonymous bs`
      rcases hresNm with ⟨regs2, capNm, _, hnm0, halNm, hnsNm, h32Nm, hcapNmEq, hliveNoneNm, hm3⟩
      have hcapNmLt : capNm ≤ 2 ^ 64 := by subst hcapNmEq; decide
      let eoNm : LkHeapObj :=
        { hdr := lkMkCtorHdr 1 2 8, cap := capNm,
          pay := .ctor [1#64, s] (scalarToBytes i64 (LkName.str .anonymous bs).hash) }
      obtain ⟨heoNmWf, heoNmCs, heoNmRc, heoNmTag, heoNmOth⟩ :=
        ctor2_u64_wf_cs 1#64 s (LkName.str .anonymous bs).hash 1 (by decide) h32Nm hcapNmLt
      have hm3Eo : (MultiHeapInv cfg.rt regs2 (live1.insert nmP eoNm.cap) ⋆
          lkRtMetaMem cfg.rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
          lkDelStackMem rm1 [] dsRest1 dsCapBytes1 ⋆
          eoNm.atPtr nmP ⋆ lkHeapObjsMem H1 addrs1 ⋆ Fr) m3 := by
        dsimp only [eoNm]; rw [ctor2_u64_atPtr]; fperm hm3
      obtain ⟨hfreshNm, hle2, htz2⟩ := lkTwoZoneInv_alloc_obj hnd1 hdom1 hdelLen1 hdelLe1
        hliveObjs1 hcap01 hcapPos1 hwfO1 hliveDom1 hnm0 hnsNm halNm heoNmRc hliveNoneNm
        heoNmWf rfl hm3Eo
      let H2 := H1.insert nmP eoNm
      have hle12 : H ⊆_heap H2 := hle1.trans hle2
      have hcs2 : ∀ q o, H2 q = some o → LkObjCsSzWf o := fun q o hq => by
        by_cases hqnm : q = nmP
        · subst hqnm; simp only [H2, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
          subst hq; exact heoNmCs
        · simp only [H2, LkHeapMap.insert, hqnm, ↓reduceIte] at hq; exact hcs1 q o hq
      have hwfTc2 : LkHeapTcWf cfg.M H2 :=
        lkHeapTcWf_of_fresh_insert hwfTc1 hfreshNm hnm0 hnsNm (fun _ _ _ _ _ hc => by cases hc)
          (fun c hc => by
            dsimp only [eoNm, LkObjPayload.children] at hc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · exact Or.inr (Or.inl (by decide))
            · exact Or.inr (Or.inr ⟨eoS, by simp [H1, LkHeapMap.insert]⟩))
          (fun e he => by
            obtain ⟨obj, hobj, htag⟩ := liveExprIn_hdr_tag he
            simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hobj; subst hobj
            have ht1 : (lkExprTag e).toNat = 1 := by rw [← htag, heoNmTag]
            cases e <;> simp [lkExprTag] at ht1; exact ⟨Nat.zero_le _, trivial⟩)
      -- Step 3: `lkExprMkConstSpec (cfg.rt, nmP, 1#64, ())`
      rw [ite_eq_right hnm0]
      obtain ⟨regs2', live2, rm2, addrs2, dsRest2, dsCapBytes2, hnd2, hdom2, hdelLen2, hdelLe2,
        hliveObjs2, hcap02, hcapPos2, hwfO2, hliveDom2, hm3Unp⟩ := lkTwoZoneInv_unpack htz2
      have hnmHashAt : lkNameHashAt nmP (LkName.str .anonymous bs).hash m3 := by
        dsimp only [lkNameHashAt]; rw [ite_eq_right (by simp [hnsNm])]
        obtain ⟨Rnm, hRnm⟩ := lkLiveHeapInv_obj_sep
          (lkUnivTcZoneInv_liveHeapInv (lkUnivTcZoneInv_repack hctx hne8 hwfTc2 hcs2 hfl
            hchain hlp hle12 htz2))
          (by simp [H2, LkHeapMap.insert] : H2 nmP = some eoNm)
        dsimp only [eoNm] at hRnm; rw [ctor2_u64_atPtr] at hRnm
        exact ⟨_, by fperm hRnm⟩
      dsimp only [lkExprMkConstSpec]
      refine ⟨(LkName.str .anonymous bs).hash, [], regs2', live2, rm2,
        lkDelStackMem rm2 [] dsRest2 dsCapBytes2 ⋆ lkHeapObjsMem H2 addrs2 ⋆ Fr,
        hnmHashAt, rfl, by fperm hm3Unp, fun m4 _ hm4 => ?_, fun tyP m4 hresTy => ?_⟩
      · -- OOM at step 3 (`lk_expr_mk_const`): dec `nmP` (children `[1#64, s]`), then dec `1#64`!
        left; right; dsimp only [lkDecUncondSpec]
        have htz4 := lkTwoZoneInv_pack_same hnd2 hdom2 hdelLen2 hdelLe2 hliveObjs2 hcap02 hcapPos2
          hwfO2 hliveDom2 hm4
        let eoSFrozen : LkHeapObj := { eoS with hdr := { eoS.hdr with rc := lkRcStuckSt } }
        let PostH : LkHeapMap → Prop := fun H' => H' = H ∨ H' = H.insert s eoSFrozen
        have heraseNm : H2.erase nmP = H1 := by
          funext q; by_cases hq : q = nmP
          · subst hq
            rw [show (H2.erase q) q = none by simp [LkHeapMap.erase],
              show H1 q = none from hfreshNm]
          · simp [H2, LkHeapMap.erase, LkHeapMap.insert, hq]
        have heraseS : H1.erase s = H := by
          funext q; by_cases hqs : q = s
          · subst hqs; simp [LkHeapMap.erase, hfreshS]
          · simp [H1, LkHeapMap.erase, LkHeapMap.insert, hqs]
        have hinsFrozen : H1.insert s eoSFrozen = H.insert s eoSFrozen := by
          funext q; by_cases hqs : q = s
          · subst hqs; simp [LkHeapMap.insert]
          · simp [H1, LkHeapMap.insert, hqs]
        have heoNmLast : lkRcIsLastRef eoNm.hdr.rc = true := by
          dsimp only [eoNm, lkMkCtorHdr]; decide
        refine ⟨H2, LkPersistMap.empty, Fr, htz4, Or.inr (Or.inr ⟨eoNm, 1, PostH,
          by simp [H2, LkHeapMap.insert], heoNmLast, ?_, fun H' m5 hPost htz5 => ?_⟩)⟩
        · dsimp only [LkWorklistDropOomSafe, eoNm, LkObjPayload.children, LkDecChildrenOomPost,
            LkDecChildOomPost]
          have hnsNot : ¬ (s = 0#64 ∨ isTaggedScalar s = true) := by
            rintro (h0 | hsc)
            · exact hs0 h0
            · rw [hnsS] at hsc; cases hsc
          rw [ite_eq_left (Or.inr (by decide)), ite_eq_right hnsNot]
          rw [heraseNm]; dsimp only [LkPersistMap.empty]
          rw [show H1 s = some eoS by simp [H1, LkHeapMap.insert]]; dsimp only
          rw [ite_eq_left heoSLast]
          refine ⟨Or.inr ⟨[], s, eoS, rfl, by simp [LkHeapMap.insert], ?_⟩,
            Or.inl ⟨rfl, rfl, Or.inr hinsFrozen⟩⟩
          dsimp only [LkWorklistDropOomSafe, eoS, lkFreshAsciiStrObj, LkObjPayload.children,
            LkDecChildrenOomPost]
          exact ⟨rfl, by funext q; by_cases hq : q = s <;>
            simp [LkHeapMap.erase, LkHeapMap.insert, LkHeapMap.empty, hq], Or.inl heraseS⟩
        · right; dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr (by decide))]
          rcases hPost with hEq | hEq
          · rw [hEq] at htz5
            exact hQ 0#64 H m5 (LkHeapLe.refl H)
              (lkUnivTcZoneInv_repack hctx hne8 hwfTc hcs0 hfl hchain hlp (LkHeapLe.refl H) htz5)
              fun hc => absurd rfl hc
          · rw [hEq] at htz5
            have hleF : H ⊆_heap H.insert s eoSFrozen := lkHeapLe_of_alloc hfreshS
            have hcsF : ∀ q o, (H.insert s eoSFrozen) q = some o → LkObjCsSzWf o := fun q o hq => by
              by_cases hqs : q = s
              · subst hqs; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
                subst hq; intro _ _ hc; cases hc
              · simp only [LkHeapMap.insert, hqs, ↓reduceIte] at hq; exact hcs0 q o hq
            have hwfF : LkHeapTcWf cfg.M (H.insert s eoSFrozen) :=
              lkHeapTcWf_of_fresh_insert hwfTc hfreshS hs0 hnsS (fun _ _ _ _ _ hc => by cases hc)
                (fun _ hc => by cases hc)
                (fun e he => by
                  obtain ⟨obj, hobj, htag⟩ := liveExprIn_hdr_tag he
                  simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hobj; subst hobj
                  have ht249 : (lkExprTag e).toNat = 249 := by rw [← htag]; rfl
                  cases e <;> simp [lkExprTag] at ht249)
            exact hQ 0#64 (H.insert s eoSFrozen) m5 hleF
              (lkUnivTcZoneInv_repack hctx hne8 hwfF hcsF hfl hchain hlp hleF htz5)
              fun hc => absurd rfl hc
      · -- Step 3 succeeded: `tyP` allocated as `Expr.const (.str .anonymous bs) []`!
        rcases hresTy with ⟨regs3, capTy, _, hty0, halTy, hnsTy, h32Ty, hcapTyEq, hliveNoneTy, hm4⟩
        have hcapTyLt : capTy ≤ 2 ^ 64 := by subst hcapTyEq; decide
        let eoTy : LkHeapObj :=
          { hdr := lkMkCtorHdr 4 2 8, cap := capTy,
            pay := .ctor [nmP, 1#64]
              (scalarToBytes i64 (lkExprConstData (LkName.str .anonymous bs).hash [])) }
        obtain ⟨heoTyWf, heoTyCs, heoTyRc, heoTyTag, heoTyOth⟩ := ctor2_u64_wf_cs nmP 1#64
          (lkExprConstData (LkName.str .anonymous bs).hash []) 4 (by decide) h32Ty hcapTyLt
        have hm4Eo : (MultiHeapInv cfg.rt regs3 (live2.insert tyP eoTy.cap) ⋆
            lkRtMetaMem cfg.rt
              { rm2 with liveObjs := (BitVec.ofNat 64 rm2.liveObjs + 1#64).toNat } ⋆
            lkDelStackMem rm2 [] dsRest2 dsCapBytes2 ⋆
            eoTy.atPtr tyP ⋆ lkHeapObjsMem H2 addrs2 ⋆ Fr) m4 := by
          dsimp only [eoTy]; rw [ctor2_u64_atPtr]; fperm hm4
        obtain ⟨hfreshTy, hle3, htz3⟩ := lkTwoZoneInv_alloc_obj hnd2 hdom2 hdelLen2 hdelLe2
          hliveObjs2 hcap02 hcapPos2 hwfO2 hliveDom2 hty0 hnsTy halTy heoTyRc hliveNoneTy
          heoTyWf rfl hm4Eo
        let H3 := H2.insert tyP eoTy
        have hle123 : H ⊆_heap H3 := hle12.trans hle3
        have hcs3 : ∀ q o, H3 q = some o → LkObjCsSzWf o := fun q o hq => by
          by_cases hqty : q = tyP
          · subst hqty; simp only [H3, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
            subst hq; exact heoTyCs
          · simp only [H3, LkHeapMap.insert, hqty, ↓reduceIte] at hq; exact hcs2 q o hq
        have hwfTc3 : LkHeapTcWf cfg.M H3 :=
          lkHeapTcWf_of_fresh_insert hwfTc2 hfreshTy hty0 hnsTy (fun _ _ _ _ _ hc => by cases hc)
            (fun c hc => by
              dsimp only [eoTy, LkObjPayload.children] at hc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
              rcases hc with rfl | rfl
              · exact Or.inr (Or.inr ⟨eoNm, by simp [H2, LkHeapMap.insert]⟩)
              · exact Or.inr (Or.inl (by decide)))
            (fun e he => by
              obtain ⟨obj, hobj, htag⟩ := liveExprIn_hdr_tag he
              simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hobj; subst hobj
              have ht4 : (lkExprTag e).toNat = 4 := by rw [← htag, heoTyTag]
              cases e <;> simp [lkExprTag] at ht4; exact ⟨Nat.zero_le _, trivial⟩)
        have hinv3 := lkUnivTcZoneInv_repack hctx hne8 hwfTc3 hcs3 hfl hchain hlp hle123 htz3
        have hstrReal3 : LiveStrIn H3 s bs :=
          liveStrIn_mono (hle2.trans hle3)
            ⟨hs0, hnsS, by omega, Or.inl ⟨eoS, bs.length + 1, bs.length + 1, bs.length,
              by simp [LkHeapMap.insert], heoSTag, rfl, rfl⟩⟩
        have hnmReal3 : LiveNameIn H3 nmP (.str .anonymous bs) :=
          ⟨1#64, s,
            ⟨hnm0, hnsNm, Or.inl ⟨eoNm, by
              have hne : nmP ≠ tyP := fun h => by
                have h2p : H2 tyP = some eoNm := by rw [← h]; simp [H2, LkHeapMap.insert]
                rw [show H2 tyP = none from hfreshTy] at h2p; cases h2p
              simp [H3, H2, LkHeapMap.insert, hne], heoNmTag, heoNmOth, rfl⟩⟩,
            rfl, hstrReal3⟩
        have htyReal3 : LiveExprIn H3 tyP (lkLitTypePure l) := by
          rw [hpureEq]
          exact ⟨nmP, 1#64, ⟨hty0, hnsTy, Or.inl ⟨eoTy, by simp [H3, LkHeapMap.insert],
            heoTyTag, heoTyOth, rfl⟩⟩, hnmReal3, rfl, fun _ hc => nomatch hc⟩
        exact hQ tyP H3 m4 hle123 hinv3 fun _ => tcInferPost_of_litTypePure hLit htyReal3

private theorem bv8_sw32_disj11 {b : BitVec 8}
    (h : b.toNat = 0 ∨ b.toNat = 3 ∨ b.toNat = 2 ∨ b.toNat = 7 ∨ b.toNat = 4 ∨ b.toNat = 6 ∨
      b.toNat = 9 ∨ b.toNat = 10 ∨ b.toNat = 1 ∨ b.toNat = 11 ∨ b.toNat = 5) :
    b.setWidth 32 = 0#32 ∨ b.setWidth 32 = 3#32 ∨ b.setWidth 32 = 2#32 ∨ b.setWidth 32 = 7#32 ∨
    b.setWidth 32 = 4#32 ∨ b.setWidth 32 = 6#32 ∨ b.setWidth 32 = 9#32 ∨ b.setWidth 32 = 10#32 ∨
    b.setWidth 32 = 1#32 ∨ b.setWidth 32 = 11#32 ∨ b.setWidth 32 = 5#32 := by
  have mk : ∀ {n : Nat}, n < 256 → b.toNat = n → b.setWidth 32 = BitVec.ofNat 32 n :=
    fun hn heq => (bv8_sw32_eq_ofNat_iff b hn).mpr heq
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (mk (by decide) h)
  · exact Or.inr (Or.inl (mk (by decide) h))
  · exact Or.inr (Or.inr (Or.inl (mk (by decide) h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (mk (by decide) h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mk (by decide) h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mk (by decide) h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mk (by decide) h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mk (by decide) h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (mk (by decide) h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (mk (by decide) h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (mk (by decide) h))))))))))

private theorem lkUnivTcInv_tag_step {cfg : LkUnivTcCfg} {Γext : Env}
    (hSpec : Γext.Has "lk_obj_tag" lkObjTagSpec)
    {H : LkHeapMap} {Δ : VLCtx} {lps : List LkName} {k : Nat} {e : BitVec 64} {eE : LkExpr}
    {m : Mem 64} {Q : Post [i32]} (hm : lkUnivTcInv cfg H Δ lps k m) (he : LiveExprIn H e eE)
    (hQ : ∀ t m', lkUnivTcInv cfg H Δ lps k m' →
      (t = 3#32 → ∀ eE', LiveExprIn H e eE' → ∃ uE, eE' = .sort uE) →
      (t = 10#32 → ∀ eE', LiveExprIn H e eE' → ∃ md ch, eE' = .mdata md ch) →
      (t = 6#32 → ∀ eE', LiveExprIn H e eE' → ∃ nm dom b bi, eE' = .lam nm dom b bi) →
      (t = 7#32 → ∀ eE', LiveExprIn H e eE' → ∃ nm dom b bi, eE' = .forallE nm dom b bi) →
      (t = 8#32 → ∀ eE', LiveExprIn H e eE' → ∃ nm ty v b nd, eE' = .letE nm ty v b nd) →
      (t = 5#32 → ∀ eE', LiveExprIn H e eE' → ∃ f a, eE' = .app f a) →
      (t = 11#32 → ∀ eE', LiveExprIn H e eE' → ∃ sn idx pe, eE' = .proj sn idx pe) →
      (t = 4#32 → ∀ eE', LiveExprIn H e eE' → ∃ nm us, eE' = .const nm us) →
      (t = 1#32 → ∀ eE', LiveExprIn H e eE' → ∃ id, eE' = .fvar id) →
      (t = 9#32 → ∀ eE', LiveExprIn H e eE' → ∃ l, eE' = .lit l) →
      (∀ eE', LiveExprIn H e eE' →
        (t = 0#32 ∨ t = 3#32 ∨ t = 2#32 ∨ t = 7#32 ∨ t = 4#32 ∨ t = 6#32 ∨
          t = 9#32 ∨ t = 10#32 ∨ t = 1#32 ∨ t = 11#32 ∨ t = 5#32) ∨
        ∃ nm ty v b nd, eE' = .letE nm ty v b nd) →
      Q (t, ()) m') :
    Γext "lk_obj_tag" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkObjTagSpec]
  have hwfH := lkUnivTcInv_heapWf hm
  rw [ite_eq_right (by simp [(liveExprIn_heap_some he).2.1])]
  obtain ⟨o, ho, ht⟩ := liveExprIn_hdr_tag he
  obtain ⟨R, hR⟩ := lkLiveHeapInv_extract_hdr (lkUnivTcInv_liveHeapInv hm) ho
  have toN : ∀ {n : Nat}, n < 256 → o.hdr.tag.setWidth 32 = BitVec.ofNat 32 n →
      (lkExprTag eE).toNat = n := fun hn heq => ht ▸ (bv8_sw32_eq_ofNat_iff o.hdr.tag hn).mp heq
  refine ⟨o.hdr, R, hR, hQ (o.hdr.tag.setWidth 32) m hm
    (fun h _ he' => by
      rw [← liveExprIn_func hwfH he he']; have h' := toN (by decide) h
      cases eE <;> simp [lkExprTag] at h'; exact ⟨_, rfl⟩)
    (fun h _ he' => by
      rw [← liveExprIn_func hwfH he he']; have h' := toN (by decide) h
      cases eE <;> simp [lkExprTag] at h'; exact ⟨_, _, rfl⟩)
    (fun h _ he' => by
      rw [← liveExprIn_func hwfH he he']; have h' := toN (by decide) h
      cases eE <;> simp [lkExprTag] at h'; exact ⟨_, _, _, _, rfl⟩)
    (fun h _ he' => by
      rw [← liveExprIn_func hwfH he he']; have h' := toN (by decide) h
      cases eE <;> simp [lkExprTag] at h'; exact ⟨_, _, _, _, rfl⟩)
    (fun h _ he' => by
      rw [← liveExprIn_func hwfH he he']; have h' := toN (by decide) h
      cases eE <;> simp [lkExprTag] at h'; exact ⟨_, _, _, _, _, rfl⟩)
    (fun h _ he' => by
      rw [← liveExprIn_func hwfH he he']; have h' := toN (by decide) h
      cases eE <;> simp [lkExprTag] at h'; exact ⟨_, _, rfl⟩)
    (fun h _ he' => by
      rw [← liveExprIn_func hwfH he he']; have h' := toN (by decide) h
      cases eE <;> simp [lkExprTag] at h'; exact ⟨_, _, _, rfl⟩)
    (fun h _ he' => by
      rw [← liveExprIn_func hwfH he he']; have h' := toN (by decide) h
      cases eE <;> simp [lkExprTag] at h'; exact ⟨_, _, rfl⟩)
    (fun h _ he' => by
      rw [← liveExprIn_func hwfH he he']; have h' := toN (by decide) h
      cases eE <;> simp [lkExprTag] at h'; exact ⟨_, rfl⟩)
    (fun h _ he' => by
      rw [← liveExprIn_func hwfH he he']; have h' := toN (by decide) h
      cases eE <;> simp [lkExprTag] at h'; exact ⟨_, rfl⟩)
    (fun _ he' => by
      rw [← liveExprIn_func hwfH he he']
      cases eE with
      | letE nm ty v b nd => exact Or.inr ⟨nm, ty, v, b, nd, rfl⟩
      | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
      | forallE _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
        exact Or.inl (bv8_sw32_disj11 (by simp [ht, lkExprTag])))⟩

private theorem lkUnivTcInv_normZero_step {cfg : LkUnivTcCfg} {Γext : Env}
    (hSpec : Γext.Has "lk_level_normalizes_to_zero" lkLevelNormalizesToZeroSpec)
    {H : LkHeapMap} {Δ : VLCtx} {lps : List LkName} {k : Nat} {u : BitVec 64} {uE : LkLevel}
    {m : Mem 64} {Q : Post [i32]} (hm : lkUnivTcInv cfg H Δ lps k m) (hu : LiveLevelIn H u uE)
    (hQ : ∀ z m', lkUnivTcInv cfg H Δ lps k m' →
      (z ≠ 2#32 → z ≠ 0#32 → ∀ u', denUOf lps (LiveLevelIn H) u u' → u'.IsZero) → Q (z, ()) m') :
    Γext "lk_level_normalizes_to_zero" t2 [i32] (cfg.rt, u, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkLevelNormalizesToZeroSpec, lkLevelIsAlwaysZeroSpec]
  have hwfH := lkUnivTcInv_heapWf hm
  obtain ⟨regs, live, addrs, mR, F0, _, hdom, hwfO, hLift, hR, hRepack⟩ :=
    lkUnivTcInv_split_multiHeap hm
  refine ⟨LiveNatIn H, uE, regs, live, mR, hLift,
    lkHeapObjsMem_to_levelMemAt hdom hwfO hR hu, fun res regs' m' _ hm' hres => ?_⟩
  refine hQ res m' (hRepack regs' m' hm') fun hne2 hne0 u' ⟨uE', hu', htr⟩ => ?_
  have heq := liveLevelIn_func hwfH hu hu'; subst heq
  rcases hres with rfl | rfl
  · cases hz : uE.isAlwaysZero with
    | true => exact lkLevel_isAlwaysZero_toVLevel hz htr
    | false => rw [hz] at hne0; exact absurd rfl hne0
  · exact absurd rfl hne2

private theorem lkUnivTcInv_levelEq_step {cfg : LkUnivTcCfg} {Γext : Env}
    (hSpec : Γext.Has "lk_level_eq" lkLevelEqSpec)
    {H : LkHeapMap} {Δ : VLCtx} {lps : List LkName} {k : Nat} {u1 u2 : BitVec 64}
    {lu1 lu2 : LkLevel} {m : Mem 64} {Q : Post [i32]}
    (hm : lkUnivTcInv cfg H Δ lps k m) (hu1 : LiveLevelIn H u1 lu1) (hu2 : LiveLevelIn H u2 lu2)
    (hQ : ∀ r m', lkUnivTcInv cfg H Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 →
        ∀ l1 l2, denUOf lps (LiveLevelIn H) u1 l1 → denUOf lps (LiveLevelIn H) u2 l2 →
          l1.Equiv l2) → Q (r, ()) m') :
    Γext "lk_level_eq" t4 [i32] (cfg.rt, cfg.pool, u1, u2, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkLevelEqSpec]
  have hwfH := lkUnivTcInv_heapWf hm
  have hmpz := hm.2.2.1.1
  obtain ⟨regs, live, addrs, mR, F0, hnd, hdom, hwfO, hLift, hR, hRepack⟩ :=
    lkUnivTcInv_split_multiHeap hm
  have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom hwfH hwfO hmpz hR
  refine ⟨LiveNatIn H, lu1, lu2, regs, live, mR, hLift, hNC, lkLevelMemDet_of_nat_det hNC.2,
    lkHeapObjsMem_to_levelMemAt hdom hwfO hR hu1,
    lkHeapObjsMem_to_levelMemAt hdom hwfO hR hu2, fun res regs' m' _ hm' hres => ?_⟩
  refine hQ res m' (hRepack regs' m' hm')
    fun hne2 hne0 l1 l2 ⟨u1', hu1', hl1⟩ ⟨u2', hu2', hl2⟩ => ?_
  have heq1 := liveLevelIn_func hwfH hu1 hu1'; subst heq1
  have heq2 := liveLevelIn_func hwfH hu2 hu2'; subst heq2
  rcases hres with rfl | rfl
  · cases hb : (lu1 == lu2) with
    | true =>
      have heq := beq_iff_eq.mp hb; subst heq
      rw [hl1] at hl2; injection hl2 with heql; subst heql; exact VLevel.equiv_refl _
    | false => rw [hb] at hne0; exact absurd rfl hne0
  · exact absurd rfl hne2

private theorem lkUnivTcInv_exprEqv_step {cfg : LkUnivTcCfg} {Γext : Env}
    (hSpec : Γext.Has "lk_expr_eqv" lkExprEqvSpec)
    (hTrDefEq : ∀ {lps Δ e e1 e2 T}, cfg.env.CtxWF lps.length Δ.toVCtx →
      TrExprS cfg.env cfg.lkenv lps Δ e e1 → TrExprS cfg.env cfg.lkenv lps Δ e e2 →
      cfg.env.HasType lps.length Δ.toVCtx e1 T → cfg.env.IsDefEq lps.length Δ.toVCtx e1 e2 T)
    {H : LkHeapMap} {Δ : VLCtx} {lps : List LkName} {k : Nat} {a b : BitVec 64}
    {ea eb : LkExpr} {m : Mem 64} {Q : Post [i32]}
    (hm : lkUnivTcInv cfg H Δ lps k m) (ha : LiveExprIn H a ea) (hb : LiveExprIn H b eb)
    (hEmptyMd : ∀ p (hdr : LeanObjHdr) (mp : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 10#8 → (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) mp ⋆ R) m →
      mp = 1#64)
    (hQ : ∀ r m', lkUnivTcInv cfg H Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → ∀ a' b' A,
        denVOf cfg.env cfg.lkenv lps (LiveExprIn H) Δ a a' →
        denVOf cfg.env cfg.lkenv lps (LiveExprIn H) Δ b b' →
        cfg.env.HasType lps.length Δ.toVCtx a' A →
        cfg.env.IsDefEq lps.length Δ.toVCtx a' b' A) → Q (r, ()) m') :
    Γext "lk_expr_eqv" t4 [i32] (cfg.rt, cfg.pool, a, b, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkExprEqvSpec]
  have hctx := hm.1; have hwfTc := hm.2.2.1; have hwfH := lkUnivTcInv_heapWf hm
  obtain ⟨regs, live, addrs, mR, F0, hnd, hdom, hwfO, hLift, hR, hRepack⟩ :=
    lkUnivTcInv_split_multiHeap hm
  have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom hwfH hwfO hwfTc.1 hR
  have hDetR : LkExprMemDet (LiveNatIn H) (fun _ _ => False) mR :=
    lkExprMemDet_of_empty_mdata hNC.2 fun p hdr mp R ht hmR =>
      hEmptyMd p hdr mp (R ⋆ MultiHeapInv cfg.rt regs live) ht (by
        have h1 := sep_lift_mid hLift (by fperm hmR :
          ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) mp) ⋆ R) mR)
        fperm h1)
  refine ⟨LiveNatIn H, fun _ _ => False, ea, eb, regs, live, mR, hLift, hNC,
    lkIntPairCompat_false mR, lkLevelMemDet_of_nat_det hNC.2, hDetR,
    lkHeapObjsMem_to_exprMemAt hdom hwfO hR ha (hwfTc.2.2 a ea ha).2,
    lkHeapObjsMem_to_exprMemAt hdom hwfO hR hb (hwfTc.2.2 b eb hb).2,
    fun res regs' m' _ hm' hres => ?_⟩
  refine hQ res m' (hRepack regs' m' hm')
    fun hne2 hne0 a' b' A ⟨ea', ha', htra⟩ ⟨eb', hb', htrb⟩ haT => ?_
  have heqa := liveExprIn_func hwfH ha ha'; subst heqa
  have heqb := liveExprIn_func hwfH hb hb'; subst heqb
  rcases hres with rfl | rfl
  · cases heqv : ea.eqv eb with
    | true => exact hTrDefEq hctx htra (trExprS_of_eqv heqv htrb) haT
    | false => rw [heqv] at hne0; exact absurd rfl hne0
  · exact absurd rfl hne2

private theorem lkUnivTcInv_litEq_step {cfg : LkUnivTcCfg} {Γext : Env}
    (hSpec : Γext.Has "lk_lit_eq" lkLitEqSpec)
    {H : LkHeapMap} {Δ : VLCtx} {lps : List LkName} {k : Nat} {l1 l2 : BitVec 64}
    {v1 v2 : LkLiteral} {m : Mem 64} {Q : Post [i32]}
    (hm : lkUnivTcInv cfg H Δ lps k m) (h1 : LiveLitIn H l1 v1) (h2 : LiveLitIn H l2 v2)
    (hQ : ∀ r m', lkUnivTcInv cfg H Δ lps k m' → (r ≠ 0#32 → v1 = v2) → Q (r, ()) m') :
    Γext "lk_lit_eq" t3 [i32] (cfg.pool, l1, l2, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkLitEqSpec]
  have hwfH := lkUnivTcInv_heapWf hm
  by_cases heq : l1 = l2
  · rw [ite_eq_left heq]; subst heq; exact hQ 1#32 m hm fun _ => liveLitIn_func hwfH h1 h2
  · rw [ite_eq_right heq]
    obtain ⟨addrs, F0, hnd, hdom, hwfO, hObjsM⟩ := lkUnivTcInv_objs_mem hm
    have hLit1 := lkHeapObjsMem_to_literalMemAt hdom hwfO hObjsM h1
    have hLit2 := lkHeapObjsMem_to_literalMemAt hdom hwfO hObjsM h2
    have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom hwfH hwfO hm.2.2.1.1 hObjsM
    cases v1 <;> cases v2
    · rename_i n1 n2
      rcases hLit1 with ⟨hns1, hdr1, np1, R1, ht1, hm1, hn1⟩
      rcases hLit2 with ⟨hns2, hdr2, np2, R2, ht2, hm2, hn2⟩
      refine ⟨hns1, hns2, hdr1, hdr2, np1, np2, R1, R2, hm1, hm2, ?_⟩
      rw [ite_eq_right (by rw [ht1, ht2]; simp), ite_eq_left ht1]
      dsimp only [lkNatBeqSpec]
      obtain ⟨Rnp, hRnp⟩ := hNC.1 np1 np2 n1 n2 hn1 hn2
      refine ⟨n1, n2, Rnp, hRnp, ?_⟩
      by_cases hne : n1 = n2
      · subst hne; exact hQ _ m hm fun _ => rfl
      · rw [ite_eq_right hne, ite_eq_right (by intro hc; exact hc rfl)]
        exact hQ 0#32 m hm fun hc => absurd rfl hc
    · rcases hLit1 with ⟨hns1, hdr1, np1, R1, ht1, hm1, _⟩
      rcases hLit2 with ⟨hns2, hdr2, sp2, R2, ht2, hm2, _⟩
      refine ⟨hns1, hns2, hdr1, hdr2, np1, sp2, R1, R2, hm1, hm2, ?_⟩
      rw [ite_eq_left (by rw [ht1, ht2]; decide)]
      exact hQ 0#32 m hm fun hc => absurd rfl hc
    · rcases hLit1 with ⟨hns1, hdr1, sp1, R1, ht1, hm1, _⟩
      rcases hLit2 with ⟨hns2, hdr2, np2, R2, ht2, hm2, _⟩
      refine ⟨hns1, hns2, hdr1, hdr2, sp1, np2, R1, R2, hm1, hm2, ?_⟩
      rw [ite_eq_left (by rw [ht1, ht2]; decide)]
      exact hQ 0#32 m hm fun hc => absurd rfl hc
    · rename_i s1 s2
      rcases hLit1 with ⟨hns1, hdr1, sp1, R1, ht1, hm1, hs1⟩
      rcases hLit2 with ⟨hns2, hdr2, sp2, R2, ht2, hm2, hs2⟩
      refine ⟨hns1, hns2, hdr1, hdr2, sp1, sp2, R1, R2, hm1, hm2, ?_⟩
      rw [ite_eq_right (by rw [ht1, ht2]; simp), ite_eq_right (by rw [ht1]; decide)]
      dsimp only [lkStringEqSpec]
      by_cases hsp : sp1 = sp2
      · rw [ite_eq_left hsp]; subst hsp
        have hsEq : s1 = s2 := by
          rcases hs1 with ⟨hl1, _, hms1⟩; rcases hs2 with ⟨hl2, _, hms2⟩
          have hlenEq : s1.length = s2.length := by
            have hbv := congrArg BitVec.toNat (upCell64_det
              (⟨_, by fperm hms1⟩ : UpCell64 m (sp1 + 8#64) (BitVec.ofNat 64 (s1.length + 1)))
              (⟨_, by fperm hms2⟩ : UpCell64 m (sp1 + 8#64) (BitVec.ofNat 64 (s2.length + 1))))
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hl1, Nat.mod_eq_of_lt hl2] at hbv; omega
          apply List.ext_getElem hlenEq; intro i hi1 hi2
          obtain ⟨_, ha⟩ := bytes_get_cell hi1 (by omega)
            (by fperm hms1 : (bytes (sp1 + 32#64) s1 ⋆ _) m)
          obtain ⟨_, hb⟩ := bytes_get_cell hi2 (by omega)
            (by fperm hms2 : (bytes (sp1 + 32#64) s2 ⋆ _) m)
          have h8 := loadVal_cell (t := i8) (by decide) ha
          have h8' := loadVal_cell (t := i8) (by decide) hb
          rw [h8] at h8'; exact UInt8.eq_of_toBitVec_eq (Option.some.inj h8')
        subst hsEq; exact hQ 1#32 m hm fun _ => rfl
      · rw [ite_eq_right hsp]
        refine ⟨s1, s2, hs1, hs2, hQ _ m hm fun hne => ?_⟩
        cases hbe : (s1 == s2) with
        | true => rw [beq_iff_eq.mp hbe]
        | false => rw [hbe] at hne; exact absurd rfl hne

private theorem lkUnivTcInv_natToU64Sat_step {cfg : LkUnivTcCfg} {Γext : Env}
    (hSpec : Γext.Has "lk_nat_to_u64_sat" lkNatToU64SatSpec)
    {H : LkHeapMap} {Δ : VLCtx} {lps : List LkName} {k : Nat} {a : BitVec 64} {n : Nat}
    {m : Mem 64} {Q : Post t1} (hm : lkUnivTcInv cfg H Δ lps k m) (hn : LiveNatIn H a n)
    (hQ : ∀ r m', lkUnivTcInv cfg H Δ lps k m' → r = lkNatToU64Sat n → Q (r, ()) m') :
    Γext "lk_nat_to_u64_sat" t1 t1 (a, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkNatToU64SatSpec]
  rcases hn with (⟨hsm, ha⟩ | ⟨_, o, mpA, mpS, mpD, ls, lc, ho, _, hpay, hmpD, hsz, hpos,
      htop, hval⟩) | ⟨_, _, _, _, hpers, _⟩
  · have hsc : isTaggedScalar a = true := by
      rw [ha]; unfold isTaggedScalar lkBox
      have h1 : (((BitVec.ofNat 64 n <<< 1) ||| 1#64) &&& 1#64) = 1#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        cases j with
        | zero => simp
        | succ r =>
          have hr : (1#64 : BitVec 64).getLsbD (r + 1) = false := by simp [BitVec.getLsbD_one]
          simp [BitVec.getLsbD_and, hr]
      rw [h1]; rfl
    rw [ite_eq_left hsc]
    have hlt63 : n < 2 ^ 63 := Nat.lt_of_le_of_lt hsm (by decide)
    have hunb : lkUnbox a = lkNatToU64Sat n := by
      unfold lkNatToU64Sat; rw [ite_eq_left (Nat.lt_trans hlt63 (by decide)), ha]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      unfold lkUnbox lkBox
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_one]
      by_cases hj63 : j + 1 < 64
      · simp [show 1 + j < 64 by omega]
      · have hj63eq : j = 63 := by omega
        subst hj63eq
        simp only [show ¬ (63 + 1 < 64) by decide, BitVec.getLsbD_ofNat]
        change false = Nat.testBit n 63
        unfold Nat.testBit; rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt63]; rfl
    exact hQ (lkUnbox a) m hm hunb
  · have hwfH := lkUnivTcInv_heapWf hm
    rw [ite_eq_right (by simp [(hwfH a o ho).2])]
    have hwfPay : o.pay.Wf o.hdr o.cap := by
      rcases lkUnivTcInv_liveHeapInv hm with ⟨_, hsep⟩
      obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hsep
      exact (hwf a o ho).2.2.2.2.2.1
    obtain ⟨R, hR⟩ := lkLiveHeapInv_obj_sep (lkUnivTcInv_liveHeapInv hm) ho
    exact ⟨o, mpA, mpS, mpD, ls, lc, R, hpay, hwfPay, hmpD, hsz, hpos, htop, hR,
      hQ _ m hm (by rw [hval])⟩
  · cases hpers

private theorem extract_binder_info_cell {H : LkHeapMap} {rt e np tp bp : BitVec 64}
    {o : LkHeapObj} {d : BitVec 64} {bi : LkBinderInfo} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (ho : H e = some o)
    (hpay : o.pay = .ctor [np, tp, bp] (scalarToBytes i64 d ++ [bi.toU8.toNat.toUInt8])) :
    ∃ R, (LeanObjHdr.bytesRep.atPtr e o.hdr ⋆ cell (t := i8) (e + 40#64) bi.toU8 ⋆ R) m := by
  obtain ⟨F, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
  dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj; dsimp only [LkObjPayload.atPtr] at hobj
  have hlen8 : (scalarToBytes i64 d).length = 8 := scalarToBytes_length i64 _
  have h1 := eq_append_At (e + 32#64) (scalarToBytes i64 d) [bi.toU8.toNat.toUInt8]
    (by rw [hlen8]; exact (by decide : 8 + 1 ≤ 2 ^ 64))
  have hcell8 : bytes (e + 40#64) [bi.toU8.toNat.toUInt8] = cell (t := i8) (e + 40#64) bi.toU8 := by
    funext mx
    have hb := bi.toU8.isLt
    have htb : Int.toBytes 1 bi.toU8.toInt = [bi.toU8.toNat.toUInt8] := by
      change [UInt8.ofNat (bi.toU8.toInt % 256).toNat] = [UInt8.ofNat bi.toU8.toNat]
      congr 2; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    change (bytes (e + 40#64) [bi.toU8.toNat.toUInt8] mx) =
      (Eq ((Int.toBytes 1 bi.toU8.toInt).At (e + 40#64)) mx)
    rw [htb]; rfl
  rw [show e + BitVec.ofNat 64 (8 + [np, tp, bp].length * 8) = e + 32#64 from rfl,
    show bytes (e + 32#64) (scalarToBytes i64 d ++ [bi.toU8.toNat.toUInt8]) =
      (bytes (e + 32#64) (scalarToBytes i64 d) ⋆
       bytes (e + 32#64 + BitVec.ofNat 64 (scalarToBytes i64 d).length) [bi.toU8.toNat.toUInt8])
      from h1,
    hlen8, show e + 32#64 + 8#64 = e + 40#64 by rw [BitVec.add_assoc]; rfl, hcell8] at hobj
  exact ⟨_, by fperm hobj⟩

private theorem lkUnivTcInv_exprBinderInfo_step {cfg : LkUnivTcCfg} {Γext : Env}
    (hSpec : Γext.Has "lk_expr_binder_info" lkExprBinderInfoSpec)
    {H : LkHeapMap} {Δ : VLCtx} {lps : List LkName} {k : Nat} {e : BitVec 64} {eE : LkExpr}
    {m : Mem 64} {Q : Post [i32]} (hm : lkUnivTcInv cfg H Δ lps k m) (he : LiveExprIn H e eE)
    (hQ : ∀ r m', lkUnivTcInv cfg H Δ lps k m' →
      (∀ nm ty b bi, eE = .lam nm ty b bi → r = bi.toU8.setWidth 32) →
      (∀ nm ty b bi, eE = .forallE nm ty b bi → r = bi.toU8.setWidth 32) → Q (r, ()) m') :
    Γext "lk_expr_binder_info" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkExprBinderInfoSpec]
  refine ⟨(liveExprIn_heap_some he).2.1, ?_⟩
  cases eE with
  | lam _ _ _ bi =>
    rcases he with ⟨_, _, _, ⟨_, _, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩, _, _, _⟩
    · obtain ⟨R, hR⟩ := extract_binder_info_cell (lkUnivTcInv_liveHeapInv hm) ho hpay
      refine ⟨o.hdr, R, ?_⟩
      rw [ite_eq_left (Or.inl (BitVec.eq_of_toNat_eq (by rw [ht]; rfl)))]
      exact ⟨bi.toU8, hR, hQ _ m hm (fun _ _ _ _ h => by cases h; rfl)
        (fun _ _ _ _ h => by cases h)⟩
    · cases hp
  | forallE _ _ _ bi =>
    rcases he with ⟨_, _, _, ⟨_, _, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩, _, _, _⟩
    · obtain ⟨R, hR⟩ := extract_binder_info_cell (lkUnivTcInv_liveHeapInv hm) ho hpay
      refine ⟨o.hdr, R, ?_⟩
      rw [ite_eq_left (Or.inr (BitVec.eq_of_toNat_eq (by rw [ht]; rfl)))]
      exact ⟨bi.toU8, hR, hQ _ m hm (fun _ _ _ _ h => by cases h)
        (fun _ _ _ _ h => by cases h; rfl)⟩
    · cases hp
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | letE _ _ _ _ _ | lit _
  | mdata _ _ | proj _ _ _ =>
    obtain ⟨o, ho, ht⟩ := liveExprIn_hdr_tag he
    obtain ⟨R, hR⟩ := lkLiveHeapInv_extract_hdr (lkUnivTcInv_liveHeapInv hm) ho
    have hne67 : ¬ (o.hdr.tag = 6#8 ∨ o.hdr.tag = 7#8) := by
      rintro (h | h) <;> (have h' := congrArg BitVec.toNat h; simp [ht, lkExprTag] at h')
    refine ⟨o.hdr, R, ?_⟩
    rw [ite_eq_right hne67]
    exact ⟨hR, hQ 0#32 m hm (fun _ _ _ _ hc => by cases hc) (fun _ _ _ _ hc => by cases hc)⟩

public section

/-- **Master `SF-2a1b` Instantiation Theorem (`lkUnivTcCicRuntimePart_of_specs`):**
Instantiates ALL `11` structural `inv_*` fields, `denE_mdata_le`, ALL `15` `Runtime`/`Core` extern
fields of `TcLowerCicInv`, AND `10` companion `Runtime`/`Core` externs directly against the REAL
compiled FrameCalc specifications (`LkRuntimeCoreSpecs Γext`), backed by `SingleFile/UnivHeapDen`!
-/
theorem lkUnivTcCicRuntimePart_of_specs (cfg : LkUnivTcCfg) {Γext : Env}
    (hSpecs : LkRuntimeCoreSpecs Γext)
    (hTrDefEq : ∀ {lps Δ e e1 e2 T}, cfg.env.CtxWF lps.length Δ.toVCtx →
      TrExprS cfg.env cfg.lkenv lps Δ e e1 → TrExprS cfg.env cfg.lkenv lps Δ e e2 →
      cfg.env.HasType lps.length Δ.toVCtx e1 T → cfg.env.IsDefEq lps.length Δ.toVCtx e1 e2 T)
    (hLit : EnvLitTypesOk cfg.env) :
    TcLowerCicRuntimePart cfg (lkUnivTcInv cfg) (lkUnivTcZoneInv cfg) Γext where
  inv_mono := fun hle ⟨h1, h2, h3, sh, sn, lp0, lp, rd, mrd, fl, d1, d2, dn, hk, nm,
      ds, er, err, dp, hfl, hc, hl, hsep⟩ =>
    ⟨h1, h2, h3, sh, sn, lp0, lp, rd, mrd, fl, d1, d2, dn, hk, nm,
      ds, er, err, dp, Nat.le_trans hfl hle, hc, hl, hsep⟩
  inv_ctx_wf := fun _ _ _ _ _ hm => hm.1
  inv_ptrs := fun _ _ _ _ _ ⟨_, _, _, sh, sn, lp0, lp, rd, mrd, fl, d1, d2, dn, hk, nm,
      ds, er, err, dp, _, _, _, hsep⟩ => by
    unfold lkTcFieldsMem lkTcStateHdrMem at hsep
    exact ⟨cfg.st, _, by fperm hsep, cfg.rt, _, by fperm hsep,
      cfg.pool, _, by fperm hsep, cfg.envP, _, by fperm hsep, trivial⟩
  inv_err := fun _ _ _ _ _ ⟨_, _, _, sh, sn, lp0, lp, rd, mrd, fl, d1, d2, dn, hk, nm,
      ds, er, err, dp, _, _, _, hsep⟩ => by
    unfold lkTcFieldsMem at hsep; exact ⟨err, _, by fperm hsep⟩
  inv_hooks := fun _ _ _ _ _ ⟨_, _, _, sh, sn, lp0, lp, rd, mrd, fl, d1, d2, dn, hk, nm,
      ds, er, err, dp, _, _, _, hsep⟩ => by
    unfold lkTcFieldsMem at hsep; exact ⟨hk, _, by fperm hsep⟩
  inv_eager := fun _ _ _ _ _ ⟨h1, h2, h3, sh, sn, lp0, lp, rd, mrd, fl, d1, d2, dn, hk, nm,
      ds, er, err, dp, hfl, hc, hl, hsep⟩ => by
    unfold lkTcFieldsMem at hsep
    refine ⟨er, _, by fperm hsep, fun v m' hm' =>
      ⟨h1, h2, h3, sh, sn, lp0, lp, rd, mrd, fl, d1, d2, dn, hk, nm, ds, v, err, dp,
        hfl, hc, hl, by unfold lkTcFieldsMem; fperm hm'⟩⟩
  inv_lparams := fun H Δ lpsOld lpsNew lpNew k m ⟨hctx, h2, h3, sh, sn, lp0, prevLp, rd, mrd, fl,
      d1, d2, dn, hk, nm, ds, er, err, dp, hfl, hchain, hprevLp, hsep⟩ hlpNew hcase => by
    unfold lkTcFieldsMem at hsep
    have hctxNew : cfg.env.CtxWF lpsNew.length Δ.toVCtx := by
      rcases hcase with rfl | rfl; exact .nil; exact hctx
    have hchainNew : LiveVLCtxChainIn cfg.env cfg.lkenv lpsNew H sh Δ := by
      rcases hcase with rfl | rfl
      · simp only [VLCtx.empty, LiveVLCtxChainIn] at hchain ⊢; exact hchain
      · exact hchain
    refine ⟨prevLp, _, by fperm hsep,
      fun m1 hm1 => ⟨hctxNew, h2, h3, sh, sn, lp0, lpNew, rd, mrd, fl, d1, d2, dn, hk, nm,
        ds, er, err, dp, hfl, hchainNew, hlpNew, by unfold lkTcFieldsMem; fperm hm1⟩,
      fun H2 S k' m2 ⟨hctx2, h2', h3', sh2, sn2, lp02, curLp, rd2, mrd2, fl2, d12, d22, dn2,
          hk2, nm2, ds2, er2, err2, dp2, hfl2, hchain2, _, hsep2⟩ hle hcl hSprev => by
        unfold lkTcFieldsMem at hsep2
        have hctxOld : cfg.env.CtxWF lpsOld.length Δ.toVCtx := by
          rcases hcase with rfl | rfl; exact .nil; exact hctx2
        have hchainOld : LiveVLCtxChainIn cfg.env cfg.lkenv lpsOld H2 sh2 Δ := by
          rcases hcase with rfl | rfl
          · simp only [VLCtx.empty, LiveVLCtxChainIn] at hchain2 ⊢; exact hchain2
          · exact hchain2
        exact ⟨curLp, _, by fperm hsep2, fun m3 hm3 =>
          ⟨hctxOld, h2', h3', sh2, sn2, lp02, prevLp, rd2, mrd2, fl2, d12, d22, dn2, hk2, nm2,
            ds2, er2, err2, dp2, hfl2, hchainOld, liveLpsIn_mono_on hle hcl hSprev hprevLp,
            by unfold lkTcFieldsMem; fperm hm3⟩⟩⟩
  inv_fuel := fun _ _ _ _ _ ⟨h1, h2, h3, sh, sn, lp0, lp, rd, mrd, fl, d1, d2, dn, hk, nm,
      ds, er, err, dp, hfl, hc, hl, hsep⟩ => by
    unfold lkTcFieldsMem at hsep
    refine ⟨fl, _, by fperm hsep, hfl, fun hfl0 m' hm' =>
      ⟨h1, h2, h3, sh, sn, lp0, lp, rd, mrd, fl - 1#64, d1, d2, dn, hk, nm, ds, er, err, dp,
        by rw [bv64_sub1_toNat hfl0]; exact Nat.le_refl _, hc, hl,
        by unfold lkTcFieldsMem; fperm hm'⟩⟩
  inv_rec := fun _ _ _ _ _ ⟨h1, h2, h3, sh, sn, lp0, lp, rd, mrd, fl, d1, d2, dn, hk, nm,
      ds, er, err, dp, hfl, hc, hl, hsep⟩ => by
    unfold lkTcFieldsMem at hsep
    refine ⟨rd, mrd, fl, _, by fperm hsep, hfl, fun _ hfl0 m1 hm1 =>
      ⟨h1, h2, h3, sh, sn, lp0, lp, rd + 1#64, mrd, fl - 1#64, d1, d2, dn, hk, nm, ds, er, err, dp,
        by rw [bv64_sub1_toNat hfl0]; exact Nat.le_refl _, hc, hl,
        by unfold lkTcFieldsMem; fperm hm1⟩⟩
  inv_rec_exit := fun _ _ _ _ _ ⟨h1, h2, h3, sh, sn, lp0, lp, rd, mrd, fl, d1, d2, dn, hk, nm,
      ds, er, err, dp, hfl, hc, hl, hsep⟩ => by
    unfold lkTcFieldsMem at hsep
    refine ⟨rd, _, by fperm hsep, fun m' hm' =>
      ⟨h1, h2, h3, sh, sn, lp0, lp, rd - 1#64, mrd, fl, d1, d2, dn, hk, nm, ds, er, err, dp,
        hfl, hc, hl, by unfold lkTcFieldsMem; fperm hm'⟩⟩
  inv_lctx_save := fun H Δ lps k m ⟨hctx, h2, h3, sh, sn, lp0, lp, rd, mrd, fl, d1, d2, dn, hk, nm,
      ds, er, err, dp, hfl, hchain, hl, hsep⟩ => by
    unfold lkTcFieldsMem at hsep
    refine ⟨sh, sn, _, by fperm hsep, fun H' S Δ' k' m' ⟨_, h2', h3', cur, oldN, lp0', lp', rd',
        mrd', fl', d1', d2', dn', hk', nm', ds', er', err', dp', hfl', _, hl', hsep'⟩
        hle hcl hSsh => by
      unfold lkTcFieldsMem at hsep'
      exact ⟨cur, oldN, _, by fperm hsep', fun m'' hm'' =>
        ⟨hctx, h2', h3', sh, sn, lp0', lp', rd', mrd', fl', d1', d2', dn', hk', nm',
          ds', er', err', dp', hfl', liveVLCtxChainIn_mono_on hle hcl hSsh hchain, hl',
          by unfold lkTcFieldsMem; fperm hm''⟩⟩⟩
  denE_mdata_le := fun _ _ _ _ _ p eE hm he => (hm.2.2.1.2.2 p eE he).1
  inc_ok := fun H Δ lps k o m Q hm hobj hQ => by
    apply hSpecs.inc_has
    rcases hm with ⟨hctx, hne8, hwfTc, sh, sn, lctxPool, lp, rd, maxRd, fl, d1, d2, dn, hk, nm,
      ds, er, err, dp, hfl, hchain, hlp, hsep⟩
    exact lkLiveHeapInvCore_inc_step hobj (by fperm hsep) fun m' hm' =>
      hQ (H.incAtN o 1) m' (lkHeapLe_of_incAtN H o 1)
        (lkUnivTcInv_repack hctx hne8 (lkHeapTcWf_incAtN hwfTc o 1) hfl hchain hlp
          (lkHeapLe_of_incAtN H o 1) hm')
  dec_ok := fun H Δ lps k o m Q hm hnf hQ => by
    apply hSpecs.dec_has
    rcases hm with ⟨hctx, hne8, hwfTc, sh, sn, lctxPool, lp, rd, maxRd, fl, d1, d2, dn, hk, nm,
      ds, er, err, dp, hfl, hchain, hlp, hsep⟩
    exact lkLiveHeapInvCore_dec_nonfree_step hnf (by fperm hsep) fun r m' hm' =>
      hQ r (H.decSharedAt o) m' (lkHeapLe_of_decSharedAt H o)
        (lkUnivTcInv_repack hctx hne8 (lkHeapTcWf_decSharedAt hwfTc o) hfl hchain hlp
          (lkHeapLe_of_decSharedAt H o) hm')
  dec_free_ok := fun H S Δ lps k o eo steps m Q hm ho hlast hcl hcovNm hcovCi hcovSh hcovLp
      hdrop hQ => by
    apply hSpecs.dec_has; left; right; dsimp only [lkDecUncondSpec]
    rcases hm with ⟨hctx, hne8, _, _, sh, sn, lctxPool, lp, rd, maxRd, fl, d1, d2, dn, hk,
      nm, ds, er, err, dp, hfl, hchain, hlp, hsep⟩
    refine ⟨H, LkPersistMap.empty, _, by fperm hsep,
      Or.inr (Or.inr ⟨eo, steps, _, ho, hlast, hdrop, fun H' m' ⟨hle, hwf', hcs'⟩ htz' =>
        hQ 1#32 H' m' hle ⟨hctx, hne8, hwf', hcs', sh, sn, lctxPool, lp, rd, maxRd, fl, d1, d2,
          dn, hk, nm, ds, er, err, dp, hfl,
          liveVLCtxChainIn_mono_on hle hcl (hcovSh sh hchain) hchain,
          liveLpsIn_mono_on hle hcl (hcovLp lp hlp) hlp,
          lkTcTailFrame_mono_on (Core := fun H0 => LkTwoZoneInv cfg.rt H0 LkPersistMap.empty)
            hle hcl hcovNm hcovCi htz'⟩⟩)⟩
  hasLooseBvars_ok := fun H Δ lps k e eE m Q hm he hQ => by
    apply hSpecs.hasLooseBvars_has; dsimp only [lkExprHasLooseBVarsSpec, lkExprDataSpec]
    obtain ⟨hdr, R, hR⟩ := lkLiveHeapInv_extract_expr_data (lkUnivTcInv_liveHeapInv hm) he
    exact ⟨hdr, eE.data, R, hR, hQ _ m hm rfl⟩
  hasFvar_ok := fun H Δ lps k e eE m Q hm he hQ => by
    apply hSpecs.hasFvar_has; dsimp only [lkExprHasFVarSpec, lkExprDataSpec]
    obtain ⟨hdr, R, hR⟩ := lkLiveHeapInv_extract_expr_data (lkUnivTcInv_liveHeapInv hm) he
    exact ⟨hdr, eE.data, R, hR, hQ _ m hm rfl⟩
  natSizeInBytes_ok := fun H Δ lps k n nVal m Q hm hn hQ => by
    apply hSpecs.natSizeInBytes_has; dsimp only [lkNatSizeInBytesSpec]
    obtain ⟨R, hR⟩ := lkLiveHeapInv_to_natMem (lkUnivTcInv_liveHeapInv hm) hm.2.2.1.1 hn
    exact ⟨nVal, R, hR, hQ _ m hm rfl⟩
  getAppFn_ok := fun H Δ lps k e eE m Q hm he hQ => by
    apply hSpecs.getAppFn_has; dsimp only [lkExprGetAppFnSpec]
    obtain ⟨hd, hsp, hhd⟩ := lkLiveHeapInv_to_appSpineMem (lkUnivTcInv_liveHeapInv hm) he
    exact ⟨hd, lkExprAppNumArgs eE, hsp, hQ hd m hm hhd⟩
  tag_ok := fun _ _ _ _ _ _ _ _ hm he hQ => lkUnivTcInv_tag_step hSpecs.tag_has hm he hQ
  ctorGet_ok := fun H Δ lps k o idx obj objs sc m Q hm ho hpay hi hQ => by
    apply hSpecs.ctorGet_has; dsimp only [lkCtorGetSpec]
    obtain ⟨R, hR⟩ := lkLiveHeapInv_extract_ctor_field (lkUnivTcInv_liveHeapInv hm) ho hpay hi
    refine ⟨objs[idx.toNat]'hi, R, hR,
      hQ (objs[idx.toNat]'hi) m hm
        (fun h _ ⟨_, hc, hu, _⟩ => h ▸ ctor_objs_eq ho hpay hc ▸ hu)
        (fun h _ ⟨_, hc, hl⟩ => h ▸ ctor_objs_eq ho hpay hc ▸ hl)
        (fun h _ _ ⟨_, _, hc, _, hch⟩ => h ▸ ctor_objs_eq ho hpay hc ▸ hch)
        (fun h _ _ ⟨_, _, hc, hf, _⟩ => h ▸ ctor_objs_eq ho hpay hc ▸ hf)
        (fun h _ _ ⟨_, _, hc, _, ha⟩ => h ▸ ctor_objs_eq ho hpay hc ▸ ha)
        (fun h _ _ _ _ ⟨_, _, _, hc, _, ht, _⟩ => h ▸ ctor_objs_eq ho hpay hc ▸ ht)
        (fun h _ _ _ _ ⟨_, _, _, hc, _, _, hb⟩ => h ▸ ctor_objs_eq ho hpay hc ▸ hb)
        (fun h _ _ _ _ _ ⟨_, _, _, _, hc, _, _, hv, _⟩ => h ▸ ctor_objs_eq ho hpay hc ▸ hv)
        (fun h _ _ _ _ _ ⟨_, _, _, _, hc, _, _, _, hb⟩ => h ▸ ctor_objs_eq ho hpay hc ▸ hb)
        (fun h _ _ _ ⟨_, _, _, hc, hsn, _, _⟩ => h ▸ ctor_objs_eq ho hpay hc ▸ hsn)
        (fun h _ _ _ ⟨_, _, _, hc, _, hidx, _⟩ => h ▸ ctor_objs_eq ho hpay hc ▸ hidx)
        (fun h _ _ _ ⟨_, _, _, hc, _, _, hpe⟩ => h ▸ ctor_objs_eq ho hpay hc ▸ hpe)⟩
  normZero_ok := fun _ _ _ _ _ _ _ _ hm hu hQ =>
    lkUnivTcInv_normZero_step hSpecs.normZero_has hm hu hQ
  levelEquiv_world_ok := fun σ W ops hNlt cops s ext lps u1 u2 lu1 lu2 Fw m Q hDet hs1 hs2
      hmW hu1 hu2 hQ => by
    apply hSpecs.levelEquiv_has; dsimp only [lkLevelIsEquivalentSpec, lkLevelIsEquivalentSpec438]
    refine ⟨σ, W, ops, hNlt, cops, s, ext, lu1, lu2, Fw, hDet, hs1, hs2, hmW, hu1, hu2,
      fun r s' m' hst hm' hres => hQ r s' m' hst hm' fun hne2 hne0 l1 l2 hl1 hl2 => ?_⟩
    rcases hres with rfl | rfl
    · cases hb : ((lu1 == lu2) || (lkLevelNormalizeLex lu1 == lkLevelNormalizeLex lu2) ||
          (lkLevelIsGeqBool lu1 lu2 && lkLevelIsGeqBool lu2 lu1)) with
      | true => exact lkLevelEquivBool_sound hb hl1 hl2
      | false => rw [hb] at hne0; exact absurd rfl hne0
    · exact absurd rfl hne2
  levelEquiv_eq_ok := fun _ _ _ _ _ _ _ _ _ _ hm hu1 hu2 hQ =>
    lkUnivTcInv_levelEq_step hSpecs.levelEq_has hm hu1 hu2 hQ
  levelMkSucc_ok := fun _ _ _ _ _ _ _ _ hm hu hdb hnf hQ =>
    lkUnivTcInv_levelMkSucc_step hSpecs.levelMkSucc_has hm hu hdb hnf hQ
  exprMkSort_ok := fun _ _ _ _ _ _ _ _ hm hu hdb hnf hQ =>
    lkUnivTcInv_exprMkSort_step hSpecs.exprMkSort_has hm hu hdb hnf hQ
  exprEqv_ok := fun _ _ _ _ _ _ _ _ _ _ hm ha hb hDetM hQ =>
    lkUnivTcInv_exprEqv_step hSpecs.exprEqv_has hTrDefEq hm ha hb hDetM hQ
  litEq_ok := fun _ _ _ _ _ _ _ _ _ _ hm h1 h2 hQ =>
    lkUnivTcInv_litEq_step hSpecs.litEq_has hm h1 h2 hQ
  litType_ok := fun _ _ _ _ _ _ _ _ hm hl hQ =>
    lkUnivTcZoneInv_litType_step hSpecs.litType_has hLit hm hl hQ
  nameEq_ok := fun H Δ lps k a b na nb m Q hm ha hb hQ => by
    apply hSpecs.nameEq_has; dsimp only [Core.ProofsCoreAlgName.lkNameEqSpec]
    obtain ⟨addrs, _, hnd, hdom, hwfO, hObjsM⟩ := lkUnivTcInv_objs_mem hm
    have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom (lkUnivTcInv_heapWf hm) hwfO
      hm.2.2.1.1 hObjsM
    exact ⟨LiveNatIn H, na, nb, hNC, lkNameMemDet_of_nat_det hNC.2,
      lkHeapObjsMem_to_nameMemAt hdom hwfO hObjsM ha,
      lkHeapObjsMem_to_nameMemAt hdom hwfO hObjsM hb, hQ _ m hm rfl⟩
  stringEq_ok := fun H Δ lps k a b sa sb m Q hm ha hb hQ => by
    apply hSpecs.stringEq_has; dsimp only [lkStringEqSpec]
    by_cases hab : a = b
    · rw [ite_eq_left hab]; subst hab
      have hEq := liveStrIn_func (lkUnivTcInv_heapWf hm) ha hb; subst hEq
      exact hQ 1#32 m hm (by simp)
    · rw [ite_eq_right hab]
      obtain ⟨addrs, _, _, hdom, hwfO, hObjsM⟩ := lkUnivTcInv_objs_mem hm
      exact ⟨sa, sb, lkHeapObjsMem_to_stringMemAt hdom hwfO hObjsM ha,
        lkHeapObjsMem_to_stringMemAt hdom hwfO hObjsM hb, hQ _ m hm rfl⟩
  natBeq_ok := fun H Δ lps k a b na nb m Q hm ha hb hQ => by
    apply hSpecs.natBeq_has; dsimp only [lkNatBeqSpec]
    obtain ⟨addrs, _, hnd, hdom, hwfO, hObjsM⟩ := lkUnivTcInv_objs_mem hm
    have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom (lkUnivTcInv_heapWf hm) hwfO
      hm.2.2.1.1 hObjsM
    obtain ⟨R, hR⟩ := hNC.1 a b na nb ha hb
    exact ⟨na, nb, R, hR, hQ _ m hm rfl⟩
  natToU64Sat_ok := fun _ _ _ _ _ _ _ _ hm hn hQ =>
    lkUnivTcInv_natToU64Sat_step hSpecs.natToU64Sat_has hm hn hQ
  exprData_ok := fun H Δ lps k e eE m Q hm he hQ => by
    apply hSpecs.exprData_has; dsimp only [lkExprDataSpec]
    obtain ⟨hdr, R, hR⟩ := lkLiveHeapInv_extract_expr_data (lkUnivTcInv_liveHeapInv hm) he
    exact ⟨hdr, eE.data, R, hR, hQ eE.data m hm rfl⟩
  exprBinderInfo_ok := fun _ _ _ _ _ _ _ _ hm he hQ =>
    lkUnivTcInv_exprBinderInfo_step hSpecs.exprBinderInfo_has hm he hQ
  exprGetAppNumArgs_ok := fun H Δ lps k e eE m Q hm he hQ => by
    apply hSpecs.exprGetAppNumArgs_has; dsimp only [lkExprGetAppNumArgsSpec]
    obtain ⟨hd, hsp, _⟩ := lkLiveHeapInv_to_appSpineMem (lkUnivTcInv_liveHeapInv hm) he
    exact ⟨hd, lkExprAppNumArgs eE, hsp, hQ _ m hm rfl⟩
  listHead_ok := fun H Δ lps k p x xs m Q hm hlist hQ => by
    apply hSpecs.listHead_has; dsimp only [lkListHeadSpec]
    rcases hlist with ⟨hp, tp, ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hpers, _⟩⟩, hx, _⟩
    · obtain ⟨R, hR⟩ := lkLiveHeapInv_extract_ctor_field (lkUnivTcInv_liveHeapInv hm) ho hpay
        (idx := 0#32) (by simp)
      have h0 : p + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 := by
        rw [show ((0#32 : BitVec 32).setWidth 64 <<< 3) = 0#64 by decide, BitVec.add_zero]
      rw [h0] at hR; exact ⟨hp, R, hR, hQ hp m hm hx⟩
    · cases hpers
  listTail_ok := fun H Δ lps k p x xs m Q hm hlist hQ => by
    apply hSpecs.listTail_has; dsimp only [lkListTailSpec]
    rcases hlist with ⟨hp, tp, ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hpers, _⟩⟩, _, htl⟩
    · obtain ⟨R, hR⟩ := lkLiveHeapInv_extract_ctor_field (lkUnivTcInv_liveHeapInv hm) ho hpay
        (idx := 1#32) (by simp)
      have h1 : p + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< 3) = p + 16#64 := by
        rw [show ((1#32 : BitVec 32).setWidth 64 <<< 3) = 8#64 by decide, BitVec.add_assoc]; rfl
      rw [h1] at hR; exact ⟨tp, R, hR, hQ tp m hm htl⟩
    · cases hpers
  box_ok := fun H Δ lps k n m Q hm hQ => by
    apply hSpecs.box_has; exact hQ (lkBox n) m hm rfl

/-! ## 5. Direct Instantiation on Compiled `lkCoreFullCertEnv` + `lk_nat_*` -/

/-- Closed compiled `Runtime` + `Core` extra specs (`lk_nat_size_in_bytes`, `lk_nat_to_u64_sat`)
appended to `Core/FullCert.lkCoreFullCertSpecs` (`246` fns) to form the `248`-fn compiled C0
environment `lkUnivRtCoreEnv` (ZERO mocks!). -/
@[expose] def lkUnivRtCoreExtraSpecs : List SpecEntry :=
  [ ⟨"lk_nat_size_in_bytes", [i64], [i64], lkNatSizeInBytesSpec, false⟩
  , ⟨"lk_nat_to_u64_sat", [i64], [i64], lkNatToU64SatSpec, false⟩ ]

@[expose] def lkUnivRtCoreSpecsTable : List SpecEntry :=
  lkCoreFullCertSpecs ++ lkUnivRtCoreExtraSpecs

@[expose] def lkUnivRtCoreMod : LeanQbe.T.Module :=
  { fns := lkCoreFullCertMod.fns ++ [lk_nat_size_in_bytes, lk_nat_to_u64_sat]
    externs := []
    exits := [] }

/-- Closed compiled `Env` over `lkUnivRtCoreSpecsTable` (`248` real compiled C0 functions). -/
abbrev lkUnivRtCoreEnv : Env := Env.ofTable lkUnivRtCoreSpecsTable

private theorem sat_append_split_u {Γ : Env} {s1 s2 : List SpecEntry}
    (h : Γ.Sat (s1 ++ s2)) : Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left s2 he),
   fun e he => h e (List.mem_append_right s1 he)⟩

private theorem has_of_sat_mem_u {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

local macro "mem_spec_u" tbl:ident : tactic =>
  `(tactic|
    dsimp only [$tbl:ident] <;>
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem lkUnivRtCoreSpecs_nodup : (lkUnivRtCoreSpecsTable.map SpecEntry.name).Nodup := by
  have h2 : (lkUnivRtCoreExtraSpecs.map SpecEntry.name).Nodup := by decide
  have hdisj : ∀ nm ∈ lkUnivRtCoreExtraSpecs.map SpecEntry.name,
      nm ∉ lkCoreFullCertSpecs.map SpecEntry.name := by
    have hEq : lkCoreFullCertSpecs.map SpecEntry.name = lkCoreFullCertMod.fns.map Fn.name := by
      have h := congrArg (List.map Prod.fst) lkCoreFullCertSpecs_sigs
      simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h
    rw [hEq]
    intro nm hnm hmem
    have hchk : (lkCoreFullCertMod.fns.any fun f =>
        f.name == "lk_nat_size_in_bytes" || f.name == "lk_nat_to_u64_sat") = false := by
      t_kernel_rfl
    have hnot := List.any_eq_false.mp hchk
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hmem
    simp only [lkUnivRtCoreExtraSpecs, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hnm
    have hf0 := hnot f hf
    rcases hnm with hEq | hEq <;> simp [hEq] at hf0
  rw [lkUnivRtCoreSpecsTable, List.map_append]
  exact List.nodup_append.mpr
    ⟨lkCoreFullCertSpecs_nodup, h2, fun a ha b hb hab => hdisj b hb (hab ▸ ha)⟩

/-- Every one of the `248` compiled C0 functions in `lkUnivRtCoreMod` satisfies its specification
in `lkUnivRtCoreEnv` (`TableImpl`, ZERO mocks!). -/
theorem lkUnivRtCoreMod_tableImpl :
    TableImpl lkUnivRtCoreEnv lkUnivRtCoreMod.fns lkUnivRtCoreSpecsTable := by
  have hsatAll : lkUnivRtCoreEnv.Sat lkUnivRtCoreSpecsTable :=
    Env.Sat.ofTable_self lkUnivRtCoreSpecs_nodup
  obtain ⟨hsatCore, _⟩ := sat_append_split_u hsatAll
  have hFull := lkCoreFullCert lkUnivRtCoreEnv (Env.Sat.nil lkUnivRtCoreEnv) hsatCore
  have hExtra : TableImpl lkUnivRtCoreEnv [lk_nat_size_in_bytes, lk_nat_to_u64_sat]
      lkUnivRtCoreExtraSpecs :=
    ⟨⟨⟨rfl, rfl, rfl⟩, lk_nat_size_in_bytes_wp lkUnivRtCoreEnv⟩,
     ⟨⟨rfl, rfl, rfl⟩, lk_nat_to_u64_sat_wp lkUnivRtCoreEnv⟩, trivial⟩
  have hLenCore : lkCoreFullCertMod.fns.length = lkCoreFullCertSpecs.length := by
    have h := congrArg List.length lkCoreFullCertSpecs_sigs
    simp only [List.length_map] at h; exact h.symm
  have hJoin : ∀ {fs1 fs2 : List Fn} {ss1 ss2 : List SpecEntry}, fs1.length = ss1.length →
      TableImpl lkUnivRtCoreEnv fs1 ss1 → TableImpl lkUnivRtCoreEnv fs2 ss2 →
      TableImpl lkUnivRtCoreEnv (fs1 ++ fs2) (ss1 ++ ss2) := by
    intro fs1 fs2 ss1 ss2 hlen h1 h2
    induction fs1 generalizing ss1 with
    | nil => cases ss1 with | nil => exact h2 | cons _ _ => simp at hlen
    | cons _ _ ih =>
      cases ss1 with
      | nil => simp at hlen
      | cons _ _ => exact ⟨h1.1, ih (by simpa using hlen) h1.2⟩
  exact hJoin hLenCore hFull hExtra

/-- **Direct Compiled `LkRuntimeCoreSpecs lkUnivRtCoreEnv` Discharge (0 Mocks!):**
Every one of the `26` `Runtime`/`Core` specs in `LkRuntimeCoreSpecs` is directly satisfied by
the closed `248`-function compiled C0 environment `lkUnivRtCoreEnv`! -/
theorem lkUnivRtCoreEnv_specs : LkRuntimeCoreSpecs lkUnivRtCoreEnv := by
  have hsatAll : lkUnivRtCoreEnv.Sat lkUnivRtCoreSpecsTable :=
    Env.Sat.ofTable_self lkUnivRtCoreSpecs_nodup
  obtain ⟨hsatFull, hsatExtra⟩ := sat_append_split_u hsatAll
  obtain ⟨h0, _⟩ := sat_append_split_u hsatFull
  obtain ⟨h1, hsatLi⟩ := sat_append_split_u h0
  obtain ⟨h2, hsatBase⟩ := sat_append_split_u h1
  obtain ⟨hsatCore, _⟩ := sat_append_split_u h2
  obtain ⟨hC0, hsatStr⟩ := sat_append_split_u hsatCore
  obtain ⟨hC1, hsatExpr⟩ := sat_append_split_u hC0
  obtain ⟨hC2, hsatNmLv⟩ := sat_append_split_u hC1
  obtain ⟨_, hsatObj⟩ := sat_append_split_u hC2
  exact
    { inc_has := has_of_sat_mem_u hsatObj (by mem_spec_u lkCoreLeanObjSpecs)
      dec_has := has_of_sat_mem_u hsatObj (by mem_spec_u lkCoreLeanObjSpecs)
      tag_has := has_of_sat_mem_u hsatObj (by mem_spec_u lkCoreLeanObjSpecs)
      ctorGet_has := has_of_sat_mem_u hsatObj (by mem_spec_u lkCoreLeanObjSpecs)
      natSizeInBytes_has := has_of_sat_mem_u hsatExtra (by mem_spec_u lkUnivRtCoreExtraSpecs)
      hasLooseBvars_has := has_of_sat_mem_u hsatExpr (by mem_spec_u lkCoreExprReplaceSpecs)
      hasFvar_has := has_of_sat_mem_u hsatExpr (by mem_spec_u lkCoreExprReplaceSpecs)
      getAppFn_has := has_of_sat_mem_u hsatStr (by mem_spec_u lkCoreStrUpdatersSpecs)
      normZero_has := has_of_sat_mem_u hsatStr (by mem_spec_u lkCoreStrUpdatersSpecs)
      levelEquiv_has := has_of_sat_mem_u hsatLi (by mem_spec_u lkCoreAlgLevelInstSpecs)
      levelEq_has := has_of_sat_mem_u hsatStr (by mem_spec_u lkCoreStrUpdatersSpecs)
      levelMkSucc_has := has_of_sat_mem_u hsatNmLv (by mem_spec_u lkCoreNameLevelSpecs)
      exprMkSort_has := has_of_sat_mem_u hsatExpr (by mem_spec_u lkCoreExprReplaceSpecs)
      exprEqv_has := has_of_sat_mem_u hsatBase (by mem_spec_u lkCoreAlgBaseSpecs)
      litEq_has := has_of_sat_mem_u hsatStr (by mem_spec_u lkCoreStrUpdatersSpecs)
      litType_has := has_of_sat_mem_u hsatBase (by mem_spec_u lkCoreAlgBaseSpecs)
      nameEq_has := has_of_sat_mem_u hsatStr (by mem_spec_u lkCoreStrUpdatersSpecs)
      stringEq_has := has_of_sat_mem_u hsatNmLv (by mem_spec_u lkCoreNameLevelSpecs)
      natBeq_has := has_of_sat_mem_u hsatObj (by mem_spec_u lkCoreLeanObjSpecs)
      natToU64Sat_has := has_of_sat_mem_u hsatExtra (by mem_spec_u lkUnivRtCoreExtraSpecs)
      exprData_has := has_of_sat_mem_u hsatObj (by mem_spec_u lkCoreLeanObjSpecs)
      exprBinderInfo_has := has_of_sat_mem_u hsatExpr (by mem_spec_u lkCoreExprReplaceSpecs)
      exprGetAppNumArgs_has := has_of_sat_mem_u hsatStr (by mem_spec_u lkCoreStrUpdatersSpecs)
      listHead_has := has_of_sat_mem_u hsatNmLv (by mem_spec_u lkCoreNameLevelSpecs)
      listTail_has := has_of_sat_mem_u hsatNmLv (by mem_spec_u lkCoreNameLevelSpecs)
      box_has := has_of_sat_mem_u hsatObj (by mem_spec_u lkCoreLeanObjSpecs) }

/-- **End-to-End Compiled Instantiation (`lkUnivTcCicRuntimePart_compiled`):**
Instantiates `TcLowerCicRuntimePart` directly on `lkUnivTcInv`, `lkUnivTcZoneInv`, and the real
`248`-function compiled C0 `lkUnivRtCoreEnv`! -/
theorem lkUnivTcCicRuntimePart_compiled (cfg : LkUnivTcCfg)
    (hTrDefEq : ∀ {lps Δ e e1 e2 T}, cfg.env.CtxWF lps.length Δ.toVCtx →
      TrExprS cfg.env cfg.lkenv lps Δ e e1 → TrExprS cfg.env cfg.lkenv lps Δ e e2 →
      cfg.env.HasType lps.length Δ.toVCtx e1 T → cfg.env.IsDefEq lps.length Δ.toVCtx e1 e2 T)
    (hLit : EnvLitTypesOk cfg.env) :
    TcLowerCicRuntimePart cfg (lkUnivTcInv cfg) (lkUnivTcZoneInv cfg) lkUnivRtCoreEnv :=
  lkUnivTcCicRuntimePart_of_specs cfg lkUnivRtCoreEnv_specs hTrDefEq hLit

/-! ## 6. Candid Obstruction: Unmapped-Pointer Quantification in Raw `TcLowerCicInv.tag_ok` -/

/-- **Candid Mathematical Obstruction (`tcLowerCicInv_raw_tag_ok_unmapped_obstruction`):**
On ANY memory `m : Mem 64` and ANY unmapped non-scalar address `e : BitVec 64` (`e ∉ m`),
compiled `lkObjTagSpec (e, ()) m Q X` is provably `False`. Consequently, instantiating
`EngineWpFullCic.TcLowerCicInv` against real compiled C0 `Func.wp` genuinely requires
pointer-validity preconditions (`LiveExprIn H e eE` / `LkLiveObjAt H o`) and heap-indexed
monotonicity (`LkHeapLeOn S H H'`), exactly as formalized in `TcLowerCicRuntimePart`! -/
theorem tcLowerCicInv_raw_tag_ok_unmapped_obstruction {e : BitVec 64} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hns : isTaggedScalar e = false) (hunmapped : m[e]? = none) :
    ¬ lkObjTagSpec (e, ()) m Q X := by
  intro hspec
  dsimp only [lkObjTagSpec] at hspec
  rw [ite_eq_right (by simp [hns])] at hspec
  rcases hspec with ⟨hdr, R, hhdr, _⟩
  obtain ⟨m1, m2, hu, _, hm1, _⟩ := sep_iff.mp hhdr
  have h1 : m1[e]? ≠ none := by
    have heq : m1 = (LeanObjHdr.bytesRep.toBytes hdr).At e := hm1.symm
    have hlen : (LeanObjHdr.bytesRep.toBytes hdr).length = 8 :=
      LeanObjHdr.bytesRep.toBytes_length hdr
    have hmem : e ∈ m1 := by
      rw [heq, mem_At_iff, hlen]; exact ⟨0, by omega, (BitVec.add_zero e).symm⟩
    exact Option.isSome_iff_ne_none.mp (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hmem)
  rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union] at hunmapped
  cases h2e : m2[e]? <;> cases h1e : m1[e]? <;>
    simp [h1e, h2e] at hunmapped
  exact h1 h1e

end

/-! ## 7. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkTcFieldsMem
#assert_std3 lkTcStateHdrMem
#assert_std3 LkHeapNoDangling
#assert_std3 LkHeapTcWf
#assert_std3 LkUnivTcCfg
#assert_std3 lkUnivTcInv
#assert_std3 lkUnivTcZoneInv
#assert_std3 lkUnivTcInv_liveHeapInv
#assert_std3 lkUnivTcInv_heapWf
#assert_std3 lkUnivTcInv_liveVLCtxIn
#assert_std3 lkUnivTcZoneInv_liveHeapInv
#assert_std3 lkUnivTcInv_mono_on
#assert_std3 lkUnivTcInv_mono
#assert_std3 lkUnivTcZoneInv_mono_on
#assert_std3 LkRuntimeCoreSpecs
#assert_std3 TcLowerCicRuntimePart
#assert_std3 lkUnivTcCicRuntimePart_of_specs
#assert_std3 lkUnivRtCoreExtraSpecs
#assert_std3 lkUnivRtCoreSpecsTable
#assert_std3 lkUnivRtCoreMod
#assert_std3 lkUnivRtCoreEnv
#assert_std3 lkUnivRtCoreMod_tableImpl
#assert_std3 lkUnivRtCoreEnv_specs
#assert_std3 lkUnivTcCicRuntimePart_compiled
#assert_std3 tcLowerCicInv_raw_tag_ok_unmapped_obstruction

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
