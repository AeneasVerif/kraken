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
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6Base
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
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Unified `TcLowerCicRuntimePart` & Real Compiled `Runtime`/`Core` Instantiation
(`SingleFile/UnivTcCicRuntimeWp`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `0` `sorry`,
`0` `maxHeartbeats`, `#assert_std3` on 100% of public declarations) realization of ALL `11`
structural `inv_*` fields, `denE_mdata_le`, ALL `15` `Runtime`/`Core` extern fields of
`TypeChecker/EngineWpFullCic.TcLowerCicInv`, and `10` companion `Runtime`/`Core` externs over
ONE unified `LkTwoZoneInv`-backed invariant (`UnivTcCicRuntimeWpCore.lkUnivTcZoneInv`):

1. **`LkRuntimeCoreSpecs` & Unified `TcLowerCicRuntimePart`**:
   - ONE unified `inv := lkUnivTcZoneInv cfg` across every structural `inv_*` field and every
     `Runtime`/`Core` extern (no `inv` vs `zoneInv` split!).
   - Composable `cfg.stTailCov H S` + exact stored-pointer coverage `LkEnvSlotsCov` /
     `LkTcRootsCov` in `dec_free_ok` and `LkDecOomSafeOn` (supporting freeing fresh temporaries
     that share a constant `Name` like `` `Nat `` or `` `String ``).
   - OOM-freeing `levelMkSucc_ok` & `exprMkSort_ok` via `LkDecOomSafeOn` (handling BOTH shared
     and fresh `rc = 1#32` levels stolen into `lk_expr_mk_sort` at
     `TypeChecker/Infer.lean:268,529`), plus public composition theorem
     `tcLowerCicRuntimePart_inc_succ_mkSort_chain`.
   - `exprEqv_ok` via `LkNoNonMissingSyntaxMData (LiveNatIn H) m` (ZERO byte-scanning `hEmptyMd`!).
   - `levelEquiv_zone_ok` connecting `"lk_level_is_equivalent"` (`lkLevelIsEquivalentSpec438`)
     directly to `lkUnivTcZoneInv` via `lkTwoZoneExpWorld`, alongside `levelEquiv_eq_ok` and
     `levelEquiv_world_ok`.
2. **Closed `248`-Fn Compiled C0 Instantiation (`lkUnivRtCoreEnv`, ZERO Mocks!)**:
   - `lkUnivRtCoreMod_tableImpl`, `lkUnivRtCoreEnv_specs`, and `lkUnivTcCicRuntimePart_compiled`.
3. **Candid Mathematical Obstruction Theorems**:
   - `tcLowerCicInv_raw_tag_ok_unmapped_obstruction`: raw unconstrained `TcLowerCicInv.tag_ok`
     is `False` on unmapped non-scalar pointers.
   - `lkBaseWorld_allocating_twoZone_obstruction`: no `LkBaseWorld` + `LkLevelWorldOps` can
     survive freeing an allocated `rc = 1` level (`W.realL_mono` + `ops.level_tag_ok` -> `False`).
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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore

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

/-! ## 1. `LkRuntimeCoreSpecs` & Unified `TcLowerCicRuntimePart` -/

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

/-- **Unified Heap-Indexed `TcLowerCicRuntimePart` (`SF-2a1b` Deliverable):**
Covers ALL `11` structural `inv_*` fields + `denE_mdata_le` + ALL `15` `Runtime`/`Core` extern
fields of `EngineWpFullCic.TcLowerCicInv` + `10` companion `Runtime`/`Core` externs over **ONE**
unified `LkTwoZoneInv`-backed invariant (`inv := lkUnivTcZoneInv cfg`), instantiated directly
against the real compiled `Runtime`/`Core` FrameCalc specs! -/
structure TcLowerCicRuntimePart (cfg : LkUnivTcCfg)
    (inv : LkHeapMap → VLCtx → List LkName → Nat → Mem 64 → Prop)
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
  -- Structural `.mdata` depth bound & heap well-formedness projection
  denE_mdata_le : ∀ H Δ lps k m p eE, inv H Δ lps k m → LiveExprIn H p eE → lkMDataDepth eE ≤ cfg.M
  inv_heap_wf : ∀ H Δ lps k m, inv H Δ lps k m →
    LkHeapTcWf cfg.M H ∧ ∀ p o, H p = some o → LkObjCsSzWf o
  -- All 15 Runtime / Core extern fields of `TcLowerCicInv` (all unified over `inv`!)
  inc_ok : ∀ H Δ lps k o m (Q : Post []), inv H Δ lps k m → LkLiveObjAt H o →
    (∀ H' m', H ⊆_heap H' → LkDecNonFreeAt H' o → inv H' Δ lps k m' → Q () m') →
    Γext "lk_inc" t1 [] (o, ()) m Q (fun _ _ _ _ => False)
  dec_ok : ∀ H Δ lps k o m (Q : Post [i32]), inv H Δ lps k m → LkDecNonFreeAt H o →
    (∀ r H' m', H ⊆_heap H' → inv H' Δ lps k m' → Q (r, ()) m') →
    Γext "lk_dec" t2 [i32] (cfg.rt, o, ()) m Q (fun _ _ _ _ => False)
  dec_free_ok : ∀ H S Δ lps k o eo steps m (Q : Post [i32]),
    inv H Δ lps k m → H o = some eo → lkRcIsLastRef eo.hdr.rc = true →
    HeapClosed H S → LkEnvSlotsCov cfg.envP m S → LkTcRootsCov cfg.tc m S →
    cfg.stTailCov H m S →
    LkWorklistDropOomSafe LkPersistMap.empty
      (fun H' => LkHeapLeOn S H H' ∧ LkHeapTcWf cfg.M H' ∧
        ∀ p obj, H' p = some obj → LkObjCsSzWf obj)
      steps o eo (H.erase o) [] LkHeapMap.empty →
    (∀ r H' m', LkHeapLeOn S H H' → inv H' Δ lps k m' → Q (r, ()) m') →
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
  levelEquiv_zone_ok : ∀ H Δ lps k u1 u2 lu1 lu2 m (Q : Post [i32]),
    inv H Δ lps k m →
    (∃ mZ mB, mZ.union mB = m ∧ mZ.inter mB = ∅ ∧ LkZoneImmortalFull cfg.rt H mZ ∧
      (∀ mZ' m', mZ'.union mB = m' → mZ'.inter mB = ∅ → LkZoneImmortalFull cfg.rt H mZ' →
        inv H Δ lps k m')) →
    LiveLevelIn H u1 lu1 → LiveLevelIn H u2 lu2 →
    lkLevelIsExplicit lu1 → lkLevelIsExplicit lu2 →
    lu1.DepthBounded → lu2.DepthBounded →
    lkLevelSize lu1 < 2 ^ 60 → lkLevelSize lu2 < 2 ^ 60 →
    (∀ r m', inv H Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 →
        ∀ l1 l2, denUOf lps (LiveLevelIn H) u1 l1 → denUOf lps (LiveLevelIn H) u2 l2 →
          l1.Equiv l2) →
      Q (r, ()) m') →
    Γext "lk_level_is_equivalent" t4 [i32] (cfg.rt, cfg.pool, u1, u2, ()) m Q (fun _ _ _ _ => False)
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
  levelMkSucc_ok : ∀ H S Δ lps k u uE m (Q : Post t1), inv H Δ lps k m →
    LiveLevelIn H u uE → uE.DepthBounded → LkDecOomSafeOn cfg H S m u →
    (∀ r H' m', LkHeapLeOn S H H' → inv H' Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveLevelIn H' r (.succ uE) ∧ (LkLevel.succ uE).DepthBounded ∧
        H r = none ∧ u ≠ r ∧
        (∃ eo sc, H' = H.insert r eo ∧ lkRcIsLastRef eo.hdr.rc = true ∧ eo.pay = .ctor [u] sc) ∧
        HeapClosed H' (fun q => q ≠ r) ∧ LkEnvSlotsCov cfg.envP m' (fun q => q ≠ r) ∧
        LkTcRootsCov cfg.tc m' (fun q => q ≠ r) ∧ cfg.stTailCov H' m' (fun q => q ≠ r) ∧
        (∀ q o, q ≠ r → H' q = some o → r ∉ o.pay.children)) →
      Q (r, ()) m') →
    Γext "lk_level_mk_succ" t2 t1 (cfg.rt, u, ()) m Q (fun _ _ _ _ => False)
  exprMkSort_ok : ∀ H S Δ lps k u uE m (Q : Post t1), inv H Δ lps k m →
    LiveLevelIn H u uE → uE.DepthBounded → LkDecOomSafeOn cfg H S m u →
    (∀ r H' m', LkHeapLeOn S H H' → inv H' Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.sort uE) ∧
        H r = none ∧ u ≠ r ∧
        (∃ eo sc, H' = H.insert r eo ∧ lkRcIsLastRef eo.hdr.rc = true ∧ eo.pay = .ctor [u] sc) ∧
        HeapClosed H' (fun q => q ≠ r) ∧ LkEnvSlotsCov cfg.envP m' (fun q => q ≠ r) ∧
        LkTcRootsCov cfg.tc m' (fun q => q ≠ r) ∧ cfg.stTailCov H' m' (fun q => q ≠ r) ∧
        (∀ q o, q ≠ r → H' q = some o → r ∉ o.pay.children)) →
      Q (r, ()) m') →
    Γext "lk_expr_mk_sort" t2 t1 (cfg.rt, u, ()) m Q (fun _ _ _ _ => False)
  exprEqv_ok : ∀ H Δ lps k a b ea eb m (Q : Post [i32]), inv H Δ lps k m →
    LiveExprIn H a ea → LiveExprIn H b eb →
    LkNoNonMissingSyntaxMData (LiveNatIn H) m →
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
  litType_ok : ∀ H Δ lps k lit l m (Q : Post t1), inv H Δ lps k m → LiveLitIn H lit l →
    (∀ ty H' m', H ⊆_heap H' → inv H' Δ lps k m' →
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

/-! ## 2. Private Step Helpers (Allocators, Read-Only Lifting, & Per-Extern WP Proofs) -/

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
    dsimp only [lkMkCtorHdr, lkMaxCtorTag] at htag ⊢; rw [BitVec.toNat_ofNat]; omega
  have hoth : (lkMkCtorHdr tag 1 8).other.toNat = 1 := by dsimp only [lkMkCtorHdr]; decide
  have hrc : (lkMkCtorHdr tag 1 8).rc ≠ 0#32 := by dsimp only [lkMkCtorHdr]; decide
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
    dsimp only [lkMkCtorHdr, lkMaxCtorTag] at htag ⊢; rw [BitVec.toNat_ofNat]; omega
  have hoth : (lkMkCtorHdr tag 2 8).other.toNat = 2 := by dsimp only [lkMkCtorHdr]; decide
  have hrc : (lkMkCtorHdr tag 2 8).rc ≠ 0#32 := by dsimp only [lkMkCtorHdr]; decide
  have hcs : (lkMkCtorHdr tag 2 8).csSz.toNat = 32 := by
    dsimp only [lkMkCtorHdr, lkCtorAlignedSize, lkAlign8, lkCtorRawSize]; decide
  refine ⟨⟨by rw [htEq]; exact htag, by rw [hoth]; rfl,
    by dsimp only [List.length_cons, List.length_nil, lkMaxCtorNumObjs]; omega, ?_, hcapHi⟩,
    ?_, hrc, htEq, hoth⟩
  · dsimp only [List.length_cons, List.length_nil]; rw [hlen]; omega
  · intro objs' sc' heq; injection heq with h1 h2; subst h1; subst h2
    dsimp only [List.length_cons, List.length_nil]; rw [hlen, hcs]; omega

private theorem lkLevelSuccData_eq {uE : LkLevel} (_ : uE.DepthBounded) :
    lkLevelSuccData uE.data = (LkLevel.succ uE).data := rfl

private theorem lkExprSortData_eq {uE : LkLevel} (hb : uE.DepthBounded) :
    lkExprSortData uE.data = (LkExpr.sort uE).data := by
  have hi := lkLevel_data_invariant uE hb
  dsimp only [lkExprSortData, LkExpr.data]
  rw [hi.1, hi.2.1]; cases uE.structHasMVar <;> cases uE.structHasParam <;> rfl

private theorem lkStringMemAt_lift_sep {F : Mem 64 → Prop} {mR m : Mem 64}
    (hF : (F ⋆ Eq mR) m) {p : BitVec 64} {s : List UInt8} (hs : lkStringMemAt p s mR) :
    lkStringMemAt p s m := by
  rcases hs with ⟨hl, R, hm⟩
  exact ⟨hl, R ⋆ F, by
    have h2 := sep_lift_mid hF (by fperm hm :
      ((cell64 (p + 8#64) (BitVec.ofNat 64 (s.length + 1)) ⋆ bytes (p + 32#64) s) ⋆ R) mR)
    fperm h2⟩

private theorem lkListMemAt_lift_sep {α : Type} {E1 E2 : BitVec 64 → α → Prop}
    {F : Mem 64 → Prop} {mR m : Mem 64} (hF : (F ⋆ Eq mR) m)
    (hE : ∀ q a, E1 q a → E2 q a) :
    ∀ {xs : List α} {p : BitVec 64}, lkListMemAt E1 mR xs p → lkListMemAt E2 m xs p
  | [], _, h => h
  | _ :: _, _, ⟨hns, hdr, hp, tp, R, ht, hm, hx, htl⟩ =>
    ⟨hns, hdr, hp, tp, R ⋆ F, ht, by
      have h2 := sep_lift_mid hF (by fperm hm :
        ((LeanObjHdr.bytesRep.atPtr _ hdr ⋆ cell64 (_ + 8#64) hp ⋆ cell64 (_ + 16#64) tp) ⋆ R) mR)
      fperm h2, hE _ _ hx, lkListMemAt_lift_sep hF hE htl⟩

private theorem lkSyntaxMemAt_lift_sep {NatAt : BitVec 64 → Nat → Prop} {F : Mem 64 → Prop}
    {mR m : Mem 64} (hF : (F ⋆ Eq mR) m) :
    (∀ s q, lkSyntaxMemAt NatAt mR s q → lkSyntaxMemAt NatAt m s q) ∧
    (∀ ss qs, lkSyntaxListMemAt NatAt mR ss qs → lkSyntaxListMemAt NatAt m ss qs) := by
  have hSub : ∀ {q : BitVec 64} {ss : LkSubstringRaw},
      lkSubstringRawAt q ss mR → lkSubstringRawAt q ss m := fun {q ss} ⟨sp, bp, ep', R', hm', hs',
      h1', h2', h3', h4'⟩ =>
    ⟨sp, bp, ep', R' ⋆ F, by
      have h2 := sep_lift_mid hF (by fperm hm' :
        ((cell64 (q + 8#64) sp ⋆ cell64 (q + 16#64) bp ⋆ cell64 (q + 24#64) ep') ⋆ R') mR)
      fperm h2, lkStringMemAt_lift_sep hF hs', h1', h2', h3', h4'⟩
  have hPr : ∀ q pr, lkSyntaxPreresolvedMemAt NatAt mR pr q →
      lkSyntaxPreresolvedMemAt NatAt m pr q := fun q pr hpr => by
    cases pr with
    | «namespace» _ =>
      rcases hpr with ⟨hnsP, hdrP, npP, RP, htP, hmP, hnP⟩
      exact ⟨hnsP, hdrP, npP, RP ⋆ F, htP, by
        have h2 := sep_lift_mid hF (by fperm hmP :
          ((LeanObjHdr.bytesRep.atPtr q hdrP ⋆ cell64 (q + 8#64) npP) ⋆ RP) mR)
        fperm h2, lkNameMemAt_lift_m hF hnP⟩
    | decl _ _ =>
      rcases hpr with ⟨hnsP, hdrP, npP, fpP, RP, htP, hmP, hnP, hfP⟩
      exact ⟨hnsP, hdrP, npP, fpP, RP ⋆ F, htP, by
        have h2 := sep_lift_mid hF (by fperm hmP :
          ((LeanObjHdr.bytesRep.atPtr q hdrP ⋆ cell64 (q + 8#64) npP ⋆
            cell64 (q + 16#64) fpP) ⋆ RP) mR)
        fperm h2, lkNameMemAt_lift_m hF hnP,
        lkListMemAt_lift_sep hF (fun _ _ hs => lkStringMemAt_lift_sep hF hs) hfP⟩
  have rec1 : ∀ (n : Nat),
      (∀ s q, sizeOf s ≤ n → lkSyntaxMemAt NatAt mR s q → lkSyntaxMemAt NatAt m s q) ∧
      (∀ ss qs, sizeOf ss ≤ n →
        lkSyntaxListMemAt NatAt mR ss qs → lkSyntaxListMemAt NatAt m ss qs) := by
    intro n; induction n with
    | zero =>
      exact ⟨fun s _ hs => by cases s <;> simp at hs, fun ss _ hss => by cases ss <;> simp at hss⟩
    | succ n ih =>
      refine ⟨fun s q hs hmem => ?_, fun ss qs hss hmem => ?_⟩
      · cases s with
        | missing => exact hmem
        | node _ _ args =>
          rcases hmem with ⟨hnsS, hdrS, ipS, kpS, apS, elems, RS, Ra, htS, hmS, hkS, hlS, haS, hA⟩
          exact ⟨hnsS, hdrS, ipS, kpS, apS, elems, RS ⋆ F, Ra ⋆ F, htS,
            by have h2 := sep_lift_mid hF (by fperm hmS :
                ((LeanObjHdr.bytesRep.atPtr q hdrS ⋆ cell64 (q + 8#64) ipS ⋆
                  cell64 (q + 16#64) kpS ⋆ cell64 (q + 24#64) apS) ⋆ RS) mR)
               fperm h2,
            lkNameMemAt_lift_m hF hkS, hlS,
            by have h2 := sep_lift_mid hF (by fperm haS :
                ((cell64 (apS + 8#64) (BitVec.ofNat 64 elems.length) ⋆
                  array64 (apS + 24#64) elems) ⋆ Ra) mR)
               fperm h2,
            ih.2 args elems (by simp at hs; omega) hA⟩
        | atom _ _ =>
          rcases hmem with ⟨hnsS, hdrS, ipS, vpS, RS, htS, hmS, hvS⟩
          exact ⟨hnsS, hdrS, ipS, vpS, RS ⋆ F, htS, by
            have h2 := sep_lift_mid hF (by fperm hmS :
              ((LeanObjHdr.bytesRep.atPtr q hdrS ⋆ cell64 (q + 8#64) ipS ⋆
                cell64 (q + 16#64) vpS) ⋆ RS) mR)
            fperm h2, lkStringMemAt_lift_sep hF hvS⟩
        | ident _ _ _ _ =>
          rcases hmem with ⟨hnsS, hdrS, ipS, rpS, vpS, ppS, RS, htS, hmS, hrS, hvS, hpS⟩
          exact ⟨hnsS, hdrS, ipS, rpS, vpS, ppS, RS ⋆ F, htS, by
            have h2 := sep_lift_mid hF (by fperm hmS :
              ((LeanObjHdr.bytesRep.atPtr q hdrS ⋆ cell64 (q + 8#64) ipS ⋆
                cell64 (q + 16#64) rpS ⋆ cell64 (q + 24#64) vpS ⋆
                cell64 (q + 32#64) ppS) ⋆ RS) mR)
            fperm h2, hSub hrS, lkNameMemAt_lift_m hF hvS,
            lkListMemAt_lift_sep hF (fun q' p' => hPr q' p') hpS⟩
      · cases ss with
        | nil => cases qs <;> exact hmem
        | cons s rest =>
          cases qs with
          | nil => exact hmem
          | cons q' qs' =>
            exact ⟨ih.1 s q' (by simp at hss; omega) hmem.1,
              ih.2 rest qs' (by simp at hss; omega) hmem.2⟩
  exact ⟨fun s q h => (rec1 (sizeOf s)).1 s q (Nat.le_refl _) h,
    fun ss qs h => (rec1 (sizeOf ss)).2 ss qs (Nat.le_refl _) h⟩

private theorem lkExprMemAt_lift_sep {NatAt : BitVec 64 → Nat → Prop} {F : Mem 64 → Prop}
    {mR m : Mem 64} (hF : (F ⋆ Eq mR) m) :
    ∀ {e : LkExpr} {p : BitVec 64},
      lkExprMemAt NatAt (fun _ _ => False) mR e p → lkExprMemAt NatAt (fun _ _ => False) m e p
  | .bvar _, p, ⟨hns, hlt, hdr, ip, R, ht, ho, hm, hn, hsc, hunb⟩ =>
    ⟨hns, hlt, hdr, ip, R ⋆ F, ht, ho, by
      have h2 := sep_lift_mid hF (by fperm hm :
        ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) ip ⋆ cell64 (p + 16#64) _) ⋆ R) mR)
      fperm h2, hn, hsc, hunb⟩
  | .fvar _, p, ⟨hns, hdr, np, R, ht, ho, hm, hnm⟩ =>
    ⟨hns, hdr, np, R ⋆ F, ht, ho, by
      have h2 := sep_lift_mid hF (by fperm hm :
        ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) _) ⋆ R) mR)
      fperm h2, lkNameMemAt_lift_m hF hnm⟩
  | .mvar _, p, ⟨hns, hdr, np, R, ht, ho, hm, hnm⟩ =>
    ⟨hns, hdr, np, R ⋆ F, ht, ho, by
      have h2 := sep_lift_mid hF (by fperm hm :
        ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) _) ⋆ R) mR)
      fperm h2, lkNameMemAt_lift_m hF hnm⟩
  | .sort _, p, ⟨hns, hdr, up, R, ht, ho, hm, hu⟩ =>
    ⟨hns, hdr, up, R ⋆ F, ht, ho, by
      have h2 := sep_lift_mid hF (by fperm hm :
        ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) _) ⋆ R) mR)
      fperm h2, lkLevelMemAt_lift_m hF hu⟩
  | .const _ _, p, ⟨hns, hdr, np, usp, R, ht, ho, hm, hnm, hus⟩ =>
    ⟨hns, hdr, np, usp, R ⋆ F, ht, ho, by
      have h2 := sep_lift_mid hF (by fperm hm :
        ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆
          cell64 (p + 16#64) usp ⋆ cell64 (p + 24#64) _) ⋆ R) mR)
      fperm h2, lkNameMemAt_lift_m hF hnm,
      lkListMemAt_lift_sep hF (fun _ _ h => lkLevelMemAt_lift_m hF h) hus⟩
  | .app _ _, p, ⟨hns, hdr, fp, ap, R, ht, ho, hm, hf, ha⟩ =>
    ⟨hns, hdr, fp, ap, R ⋆ F, ht, ho, by
      have h2 := sep_lift_mid hF (by fperm hm :
        ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) fp ⋆
          cell64 (p + 16#64) ap ⋆ cell64 (p + 24#64) _) ⋆ R) mR)
      fperm h2, lkExprMemAt_lift_sep hF hf, lkExprMemAt_lift_sep hF ha⟩
  | .lam _ _ _ bi, p, ⟨hns, hdr, np, tp, bp, R, ht, ho, hm, hnm, hty, hb⟩ =>
    ⟨hns, hdr, np, tp, bp, R ⋆ F, ht, ho, by
      have h2 := sep_lift_mid hF (by fperm hm :
        ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) tp ⋆
          cell64 (p + 24#64) bp ⋆ cell64 (p + 32#64) _ ⋆
          cell (t := i8) (p + 40#64) bi.toU8) ⋆ R) mR)
      fperm h2, lkNameMemAt_lift_m hF hnm,
      lkExprMemAt_lift_sep hF hty, lkExprMemAt_lift_sep hF hb⟩
  | .forallE _ _ _ bi, p, ⟨hns, hdr, np, tp, bp, R, ht, ho, hm, hnm, hty, hb⟩ =>
    ⟨hns, hdr, np, tp, bp, R ⋆ F, ht, ho, by
      have h2 := sep_lift_mid hF (by fperm hm :
        ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) tp ⋆
          cell64 (p + 24#64) bp ⋆ cell64 (p + 32#64) _ ⋆
          cell (t := i8) (p + 40#64) bi.toU8) ⋆ R) mR)
      fperm h2, lkNameMemAt_lift_m hF hnm,
      lkExprMemAt_lift_sep hF hty, lkExprMemAt_lift_sep hF hb⟩
  | .letE _ _ _ _ nd, p, ⟨hns, hdr, np, tp, vp, bp, R, ht, ho, hm, hnm, hty, hv, hb⟩ =>
    ⟨hns, hdr, np, tp, vp, bp, R ⋆ F, ht, ho, by
      have h2 := sep_lift_mid hF (by fperm hm :
        ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) tp ⋆
          cell64 (p + 24#64) vp ⋆ cell64 (p + 32#64) bp ⋆ cell64 (p + 40#64) _ ⋆
          cell (t := i8) (p + 48#64) (if nd then 1#8 else 0#8)) ⋆ R) mR)
      fperm h2, lkNameMemAt_lift_m hF hnm, lkExprMemAt_lift_sep hF hty,
      lkExprMemAt_lift_sep hF hv, lkExprMemAt_lift_sep hF hb⟩
  | .lit l, p, ⟨hns, hdr, lp, R, ht, ho, hm, hl⟩ =>
    ⟨hns, hdr, lp, R ⋆ F, ht, ho, by
      have h2 := sep_lift_mid hF (by fperm hm :
        ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) lp ⋆ cell64 (p + 16#64) _) ⋆ R) mR)
      fperm h2, by
        cases l with
        | natVal _ =>
          rcases hl with ⟨hnsL, hdrL, npL, RL, htL, hmL, hnL⟩
          exact ⟨hnsL, hdrL, npL, RL ⋆ F, htL, by
            have h2 := sep_lift_mid hF (by fperm hmL :
              ((LeanObjHdr.bytesRep.atPtr lp hdrL ⋆ cell64 (lp + 8#64) npL) ⋆ RL) mR)
            fperm h2, hnL⟩
        | strVal _ =>
          rcases hl with ⟨hnsL, hdrL, spL, RL, htL, hmL, hsL⟩
          exact ⟨hnsL, hdrL, spL, RL ⋆ F, htL, by
            have h2 := sep_lift_mid hF (by fperm hmL :
              ((LeanObjHdr.bytesRep.atPtr lp hdrL ⋆ cell64 (lp + 8#64) spL) ⋆ RL) mR)
            fperm h2, lkStringMemAt_lift_sep hF hsL⟩⟩
  | .mdata md ch, p, ⟨hns, hdr, mp, ep, R, ht, ho, hm, hmd, hch⟩ =>
    ⟨hns, hdr, mp, ep, R ⋆ F, ht, ho, by
      have h2 := sep_lift_mid hF (by fperm hm :
        ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) mp ⋆
          cell64 (p + 16#64) ep ⋆ cell64 (p + 24#64) _) ⋆ R) mR)
      fperm h2,
      lkListMemAt_lift_sep hF (fun q ⟨_, v0⟩ ⟨hnsE, hdrE, kpE, vpE, RE, hmE, hkE, hvE⟩ =>
        ⟨hnsE, hdrE, kpE, vpE, RE ⋆ F, by
          have h2 := sep_lift_mid hF (by fperm hmE :
            ((LeanObjHdr.bytesRep.atPtr q hdrE ⋆ cell64 (q + 8#64) kpE ⋆
              cell64 (q + 16#64) vpE) ⋆ RE) mR)
          fperm h2, lkNameMemAt_lift_m hF hkE, by
            cases v0 with
            | ofString _ =>
              rcases hvE with ⟨h1, h2, sD, RD, h3, h4, h5⟩
              exact ⟨h1, h2, sD, RD ⋆ F, h3, by
                have h6 := sep_lift_mid hF (by fperm h4 :
                  ((LeanObjHdr.bytesRep.atPtr vpE h2 ⋆ cell64 (vpE + 8#64) sD) ⋆ RD) mR)
                fperm h6, lkStringMemAt_lift_sep hF h5⟩
            | ofBool b =>
              rcases hvE with ⟨h1, h2, RD, h3, h4⟩
              exact ⟨h1, h2, RD ⋆ F, h3, by
                have h6 := sep_lift_mid hF (by fperm h4 :
                  ((LeanObjHdr.bytesRep.atPtr vpE h2 ⋆
                    cell (t := i8) (vpE + 8#64) (if b then 1#8 else 0#8)) ⋆ RD) mR)
                fperm h6⟩
            | ofName _ =>
              rcases hvE with ⟨h1, h2, nD, RD, h3, h4, h5⟩
              exact ⟨h1, h2, nD, RD ⋆ F, h3, by
                have h6 := sep_lift_mid hF (by fperm h4 :
                  ((LeanObjHdr.bytesRep.atPtr vpE h2 ⋆ cell64 (vpE + 8#64) nD) ⋆ RD) mR)
                fperm h6, lkNameMemAt_lift_m hF h5⟩
            | ofNat _ =>
              rcases hvE with ⟨h1, h2, nD, RD, h3, h4, h5⟩
              exact ⟨h1, h2, nD, RD ⋆ F, h3, by
                have h6 := sep_lift_mid hF (by fperm h4 :
                  ((LeanObjHdr.bytesRep.atPtr vpE h2 ⋆ cell64 (vpE + 8#64) nD) ⋆ RD) mR)
                fperm h6, h5⟩
            | ofInt _ => rcases hvE with ⟨_, _, _, _, _, _, hf⟩; exact False.elim hf
            | ofSyntax _ =>
              rcases hvE with ⟨h1, h2, sD, RD, h3, h4, h5⟩
              exact ⟨h1, h2, sD, RD ⋆ F, h3, by
                have h6 := sep_lift_mid hF (by fperm h4 :
                  ((LeanObjHdr.bytesRep.atPtr vpE h2 ⋆ cell64 (vpE + 8#64) sD) ⋆ RD) mR)
                fperm h6, (lkSyntaxMemAt_lift_sep hF).1 _ _ h5⟩⟩) hmd,
      lkExprMemAt_lift_sep hF hch⟩
  | .proj _ _ _, p, ⟨hns, hdr, sp, ip, ep, R, ht, ho, hm, hsn, hi, hch⟩ =>
    ⟨hns, hdr, sp, ip, ep, R ⋆ F, ht, ho, by
      have h2 := sep_lift_mid hF (by fperm hm :
        ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) sp ⋆ cell64 (p + 16#64) ip ⋆
          cell64 (p + 24#64) ep ⋆ cell64 (p + 32#64) _) ⋆ R) mR)
      fperm h2, lkNameMemAt_lift_m hF hsn, hi, lkExprMemAt_lift_sep hF hch⟩

private theorem lkUnivTcZoneInv_levelMkSucc_step {cfg : LkUnivTcCfg} {Γext : Env}
    (hSpec : Γext.Has "lk_level_mk_succ" lkLevelMkSuccSpec)
    {H : LkHeapMap} {S : BitVec 64 → Prop} {Δ : VLCtx} {lps : List LkName} {k : Nat}
    {u : BitVec 64} {uE : LkLevel} {m : Mem 64} {Q : Post t1}
    (hm : lkUnivTcZoneInv cfg H Δ lps k m) (hu : LiveLevelIn H u uE)
    (hdb : uE.DepthBounded) (hOom : LkDecOomSafeOn cfg H S m u)
    (hQ : ∀ r H' m', LkHeapLeOn S H H' → lkUnivTcZoneInv cfg H' Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveLevelIn H' r (.succ uE) ∧ (LkLevel.succ uE).DepthBounded ∧
        H r = none ∧ u ≠ r ∧
        (∃ eo sc, H' = H.insert r eo ∧ lkRcIsLastRef eo.hdr.rc = true ∧ eo.pay = .ctor [u] sc) ∧
        HeapClosed H' (fun q => q ≠ r) ∧ LkEnvSlotsCov cfg.envP m' (fun q => q ≠ r) ∧
        LkTcRootsCov cfg.tc m' (fun q => q ≠ r) ∧ cfg.stTailCov H' m' (fun q => q ≠ r) ∧
        (∀ q o, q ≠ r → H' q = some o → r ∉ o.pay.children)) →
      Q (r, ()) m') :
    Γext "lk_level_mk_succ" t2 t1 (cfg.rt, u, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkLevelMkSuccSpec]
  have hinv := lkUnivTcZoneInv_liveHeapInv hm
  refine ⟨uE.data, lkLiveHeapInv_extract_level_data hinv hu, ?_⟩
  rcases hm with ⟨hctx, hne8, hwfTc, hcs0, sh, sn, lctxPool, lp, rd, maxRd, fl, d1, d2, dn, hk, nm,
    ds, er, err, dp, hfl, hchain, hlp, hsep⟩
  have hsplit : (LkTwoZoneInv cfg.rt H LkPersistMap.empty ⋆
      (lkEnvLiveMem H cfg.envP cfg.lkenv ⋆
       lkTcFieldsMem cfg.tc cfg.st sh sn lctxPool ds er lp rd maxRd fl err dp d1 d2 dn hk nm ⋆
       lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆ cfg.stTail H ⋆ cfg.F)) m := by fperm hsep
  obtain ⟨mA0, mB0, hu0, hd0, hA0, hB0⟩ := sep_iff.mp hsplit
  have htz0 : (LkTwoZoneInv cfg.rt H LkPersistMap.empty ⋆ Eq mB0) m :=
    sep_iff.mpr ⟨mA0, mB0, hu0, hd0, hA0, rfl⟩
  have hdecOom : ∀ m1, (LkTwoZoneInv cfg.rt H LkPersistMap.empty ⋆ Eq mB0) m1 →
      lkDecCoreSpec (cfg.rt, u, ()) m1 (fun _ m2 => Q (0#64, ()) m2) (fun _ _ _ _ => False) :=
    fun m1 hm1 => lkUnivTcZoneInv_dec_oom_step hctx hne8 hwfTc hcs0 hfl hchain hlp hu0 hd0 hA0 hB0
      hOom hm1 fun _ H' m2 hle hinv' => hQ 0#64 H' m2 hle hinv' (fun hc => absurd rfl hc)
  by_cases hbig : lkLevelMaxDepth < lkLvlDataDepth uE.data + 1
  · rw [ite_eq_left hbig]; exact hdecOom m htz0
  · rw [ite_eq_right hbig]
    have hdbSucc : (LkLevel.succ uE).DepthBounded := by
      have hi := lkLevel_data_invariant uE hdb
      change uE.structDepth + 1 ≤ lkLevelMaxDepth
      rw [← hi.2.2]; exact Nat.le_of_not_lt hbig
    obtain ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, hdom, hdelLen, hdelLe, hliveObjs,
      hcap0, hcapPos, hwfO, hliveDom, hmUnp⟩ := lkTwoZoneInv_unpack htz0
    refine ⟨regs, live, rm, lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆ Eq mB0,
      by fperm hmUnp, fun m1 _ hm1 => hdecOom m1 (lkTwoZoneInv_pack_same hnd hdom hdelLen hdelLe
        hliveObjs hcap0 hcapPos hwfO hliveDom hm1), fun p m' hres => ?_⟩
    rcases hres with ⟨regs', cap, _, hp0, hal, hns, h24, hcapEq, hliveNone, hm'⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 1 1 8, cap := cap,
        pay := .ctor [u] (scalarToBytes i64 (lkLevelSuccData uE.data)) }
    obtain ⟨heoWf, heoCs, heoRc, heoTag, heoOth⟩ :=
      ctor1_u64_wf_cs u (lkLevelSuccData uE.data) 1 (by decide) h24 hcapLt
    have hm'Eo : (MultiHeapInv cfg.rt regs' (live.insert p eo.cap) ⋆
        lkRtMetaMem cfg.rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        lkDelStackMem rm [] dsRest dsCapBytes ⋆
        eo.atPtr p ⋆ lkHeapObjsMem H addrs ⋆ Eq mB0) m' := by
      dsimp only [eo]; rw [ctor1_u64_atPtr]; fperm hm'
    obtain ⟨hfresh, hle, hTz'⟩ := lkTwoZoneInv_alloc_obj hnd hdom hdelLen hdelLe hliveObjs hcap0
      hcapPos hwfO hliveDom hp0 hns hal heoRc hliveNone heoWf rfl hm'Eo
    have hcs' : ∀ q o, (H.insert p eo) q = some o → LkObjCsSzWf o := fun q o hq => by
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
        subst hq; exact heoCs
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hcs0 q o hq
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
    obtain ⟨mA', mB', hu', hd', hA', hmB'⟩ := sep_iff.mp hTz'; subst hmB'
    have hinv' := lkUnivTcZoneInv_repack hctx hne8 hwfTc' hcs' hfl hchain hlp hle
      (sep_iff.mpr ⟨mA', mB0, hu', hd', hA', hB0⟩)
    obtain ⟨hcl', hcovEnv', hcovTc', hcovTail', hunref'⟩ :=
      lkUnivTcZoneInv_fresh_cov (eo := eo) hwfTc.2.1 hfresh hp0 hns hchain hlp hu' hd' hB0
    have hsuccReal : LiveLevelIn (H.insert p eo) p (.succ uE) :=
      ⟨u, ⟨hp0, hns, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth,
        by dsimp only [eo]; rw [lkLevelSuccData_eq hdb]⟩⟩, liveLevelIn_mono hle hu⟩
    have heoLast : lkRcIsLastRef eo.hdr.rc = true := by dsimp only [eo, lkMkCtorHdr]; decide
    exact hQ p (H.insert p eo) m' hle.to_on hinv' fun _ =>
      ⟨hle, hsuccReal, hdbSucc, hfresh, lkLiveObjAt_ne_of_fresh hfresh hp0 hns
        (liveLevelIn_liveObjAt hu), ⟨eo, _, rfl, heoLast, rfl⟩,
        hcl', hcovEnv', hcovTc', hcovTail', hunref'⟩

private theorem lkUnivTcZoneInv_exprMkSort_step {cfg : LkUnivTcCfg} {Γext : Env}
    (hSpec : Γext.Has "lk_expr_mk_sort" lkExprMkSortSpec)
    {H : LkHeapMap} {S : BitVec 64 → Prop} {Δ : VLCtx} {lps : List LkName} {k : Nat}
    {u : BitVec 64} {uE : LkLevel} {m : Mem 64} {Q : Post t1}
    (hm : lkUnivTcZoneInv cfg H Δ lps k m) (hu : LiveLevelIn H u uE)
    (hdb : uE.DepthBounded) (hOom : LkDecOomSafeOn cfg H S m u)
    (hQ : ∀ r H' m', LkHeapLeOn S H H' → lkUnivTcZoneInv cfg H' Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.sort uE) ∧
        H r = none ∧ u ≠ r ∧
        (∃ eo sc, H' = H.insert r eo ∧ lkRcIsLastRef eo.hdr.rc = true ∧ eo.pay = .ctor [u] sc) ∧
        HeapClosed H' (fun q => q ≠ r) ∧ LkEnvSlotsCov cfg.envP m' (fun q => q ≠ r) ∧
        LkTcRootsCov cfg.tc m' (fun q => q ≠ r) ∧ cfg.stTailCov H' m' (fun q => q ≠ r) ∧
        (∀ q o, q ≠ r → H' q = some o → r ∉ o.pay.children)) →
      Q (r, ()) m') :
    Γext "lk_expr_mk_sort" t2 t1 (cfg.rt, u, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkExprMkSortSpec]
  have hLAt := lkLiveHeapInv_extract_level_data (lkUnivTcZoneInv_liveHeapInv hm) hu
  rcases hm with ⟨hctx, hne8, hwfTc, hcs0, sh, sn, lctxPool, lp, rd, maxRd, fl, d1, d2, dn, hk, nm,
    ds, er, err, dp, hfl, hchain, hlp, hsep⟩
  have hsplit : (LkTwoZoneInv cfg.rt H LkPersistMap.empty ⋆
      (lkEnvLiveMem H cfg.envP cfg.lkenv ⋆
       lkTcFieldsMem cfg.tc cfg.st sh sn lctxPool ds er lp rd maxRd fl err dp d1 d2 dn hk nm ⋆
       lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆ cfg.stTail H ⋆ cfg.F)) m := by fperm hsep
  obtain ⟨mA0, mB0, hu0, hd0, hA0, hB0⟩ := sep_iff.mp hsplit
  have htz0 : (LkTwoZoneInv cfg.rt H LkPersistMap.empty ⋆ Eq mB0) m :=
    sep_iff.mpr ⟨mA0, mB0, hu0, hd0, hA0, rfl⟩
  obtain ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, hdom, hdelLen, hdelLe, hliveObjs,
    hcap0, hcapPos, hwfO, hliveDom, hmUnp⟩ := lkTwoZoneInv_unpack htz0
  refine ⟨uE.data, regs, live, rm,
    lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆ Eq mB0, hLAt,
    by fperm hmUnp, fun m1 _ hm1 => lkUnivTcZoneInv_dec_oom_step hctx hne8 hwfTc hcs0 hfl hchain
      hlp hu0 hd0 hA0 hB0 hOom
      (lkTwoZoneInv_pack_same hnd hdom hdelLen hdelLe hliveObjs hcap0 hcapPos hwfO hliveDom hm1)
      fun _ H' m2 hle hinv' => hQ 0#64 H' m2 hle hinv' (fun hc => absurd rfl hc),
    fun p m' hres => ?_⟩
  rcases hres with ⟨regs', cap, _, hp0, hal, hns, h24, hcapEq, hliveNone, hm'⟩
  have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
  let eo : LkHeapObj :=
    { hdr := lkMkCtorHdr 3 1 8, cap := cap,
      pay := .ctor [u] (scalarToBytes i64 (lkExprSortData uE.data)) }
  obtain ⟨heoWf, heoCs, heoRc, heoTag, heoOth⟩ :=
    ctor1_u64_wf_cs u (lkExprSortData uE.data) 3 (by decide) h24 hcapLt
  have hm'Eo : (MultiHeapInv cfg.rt regs' (live.insert p eo.cap) ⋆
      lkRtMetaMem cfg.rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆
      eo.atPtr p ⋆ lkHeapObjsMem H addrs ⋆ Eq mB0) m' := by
    dsimp only [eo]; rw [ctor1_u64_atPtr]; fperm hm'
  obtain ⟨hfresh, hle, hTz'⟩ := lkTwoZoneInv_alloc_obj hnd hdom hdelLen hdelLe hliveObjs hcap0
    hcapPos hwfO hliveDom hp0 hns hal heoRc hliveNone heoWf rfl hm'Eo
  have hcs' : ∀ q o, (H.insert p eo) q = some o → LkObjCsSzWf o := fun q o hq => by
    by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
      subst hq; exact heoCs
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hcs0 q o hq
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
  obtain ⟨mA', mB', hu', hd', hA', hmB'⟩ := sep_iff.mp hTz'; subst hmB'
  have hinv' := lkUnivTcZoneInv_repack hctx hne8 hwfTc' hcs' hfl hchain hlp hle
    (sep_iff.mpr ⟨mA', mB0, hu', hd', hA', hB0⟩)
  obtain ⟨hcl', hcovEnv', hcovTc', hcovTail', hunref'⟩ :=
    lkUnivTcZoneInv_fresh_cov (eo := eo) hwfTc.2.1 hfresh hp0 hns hchain hlp hu' hd' hB0
  have hsortReal : LiveExprIn (H.insert p eo) p (.sort uE) :=
    ⟨u, ⟨hp0, hns, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth,
      by dsimp only [eo]; rw [lkExprSortData_eq hdb]⟩⟩, liveLevelIn_mono hle hu, hdb⟩
  have heoLast : lkRcIsLastRef eo.hdr.rc = true := by dsimp only [eo, lkMkCtorHdr]; decide
  exact hQ p (H.insert p eo) m' hle.to_on hinv' fun _ =>
    ⟨hle, hsortReal, hfresh, lkLiveObjAt_ne_of_fresh hfresh hp0 hns (liveLevelIn_liveObjAt hu),
      ⟨eo, _, rfl, heoLast, rfl⟩, hcl', hcovEnv', hcovTc', hcovTail', hunref'⟩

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
  · have htz1 := lkTwoZoneInv_pack_same hnd hdom hdelLen hdelLe hliveObjs hcap0 hcapPos hwfO
      hliveDom hm1
    exact hQ 0#64 H m1 (LkHeapLe.refl H)
      (lkUnivTcZoneInv_repack hctx hne8 hwfTc hcs0 hfl hchain hlp (LkHeapLe.refl H) htz1)
      fun hc => absurd rfl hc
  · let eoS : LkHeapObj := lkFreshAsciiStrObj bs capS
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
    · right; dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr (by decide))]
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
    · rcases hresNm with ⟨regs2, capNm, _, hnm0, halNm, hnsNm, h32Nm, hcapNmEq, hliveNoneNm, hm3⟩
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
      · left; right; dsimp only [lkDecUncondSpec]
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
      · rcases hresTy with ⟨regs3, capTy, _, hty0, halTy, hnsTy, h32Ty, hcapTyEq, hliveNoneTy, hm4⟩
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

private theorem lkUnivTcZoneInv_tag_step {cfg : LkUnivTcCfg} {Γext : Env}
    (hSpec : Γext.Has "lk_obj_tag" lkObjTagSpec)
    {H : LkHeapMap} {Δ : VLCtx} {lps : List LkName} {k : Nat} {e : BitVec 64} {eE : LkExpr}
    {m : Mem 64} {Q : Post [i32]} (hm : lkUnivTcZoneInv cfg H Δ lps k m) (he : LiveExprIn H e eE)
    (hQ : ∀ t m', lkUnivTcZoneInv cfg H Δ lps k m' →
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
  have hwfH := lkUnivTcZoneInv_heapWf hm
  rw [ite_eq_right (by simp [(liveExprIn_heap_some he).2.1])]
  obtain ⟨o, ho, ht⟩ := liveExprIn_hdr_tag he
  obtain ⟨R, hR⟩ := lkLiveHeapInv_extract_hdr (lkUnivTcZoneInv_liveHeapInv hm) ho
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

private theorem lkUnivTcZoneInv_normZero_step {cfg : LkUnivTcCfg} {Γext : Env}
    (hSpec : Γext.Has "lk_level_normalizes_to_zero" lkLevelNormalizesToZeroSpec)
    {H : LkHeapMap} {Δ : VLCtx} {lps : List LkName} {k : Nat} {u : BitVec 64} {uE : LkLevel}
    {m : Mem 64} {Q : Post [i32]} (hm : lkUnivTcZoneInv cfg H Δ lps k m) (hu : LiveLevelIn H u uE)
    (hQ : ∀ z m', lkUnivTcZoneInv cfg H Δ lps k m' →
      (z ≠ 2#32 → z ≠ 0#32 → ∀ u', denUOf lps (LiveLevelIn H) u u' → u'.IsZero) → Q (z, ()) m') :
    Γext "lk_level_normalizes_to_zero" t2 [i32] (cfg.rt, u, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkLevelNormalizesToZeroSpec, lkLevelIsAlwaysZeroSpec]
  have hwfH := lkUnivTcZoneInv_heapWf hm
  obtain ⟨regs, live, addrs, mR, F0, _, hdom, hwfO, hLift, hR, hRepack⟩ :=
    lkUnivTcZoneInv_split_multiHeap hm
  refine ⟨LiveNatIn H, uE, regs, live, mR, hLift,
    lkHeapObjsMem_to_levelMemAt hdom hwfO hR hu, fun res regs' m' _ hm' hres => ?_⟩
  refine hQ res m' (hRepack regs' m' hm') fun hne2 hne0 u' ⟨uE', hu', htr⟩ => ?_
  have heq := liveLevelIn_func hwfH hu hu'; subst heq
  rcases hres with rfl | rfl
  · cases hz : uE.isAlwaysZero with
    | true => exact lkLevel_isAlwaysZero_toVLevel hz htr
    | false => rw [hz] at hne0; exact absurd rfl hne0
  · exact absurd rfl hne2

private theorem lkUnivTcZoneInv_levelEquiv_zone_step {cfg : LkUnivTcCfg} {Γext : Env}
    (hSpec : Γext.Has "lk_level_is_equivalent" lkLevelIsEquivalentSpec)
    {H : LkHeapMap} {Δ : VLCtx} {lps : List LkName} {k : Nat} {u1 u2 : BitVec 64}
    {lu1 lu2 : LkLevel} {m : Mem 64} {Q : Post [i32]}
    (hm : lkUnivTcZoneInv cfg H Δ lps k m)
    (hImm : ∃ mZ mB, mZ.union mB = m ∧ mZ.inter mB = ∅ ∧ LkZoneImmortalFull cfg.rt H mZ ∧
      (∀ mZ' m', mZ'.union mB = m' → mZ'.inter mB = ∅ → LkZoneImmortalFull cfg.rt H mZ' →
        lkUnivTcZoneInv cfg H Δ lps k m'))
    (hu1 : LiveLevelIn H u1 lu1) (hu2 : LiveLevelIn H u2 lu2)
    (he1 : lkLevelIsExplicit lu1) (he2 : lkLevelIsExplicit lu2)
    (hdb1 : lu1.DepthBounded) (hdb2 : lu2.DepthBounded)
    (hs1 : lkLevelSize lu1 < 2 ^ 60) (hs2 : lkLevelSize lu2 < 2 ^ 60)
    (hQ : ∀ r m', lkUnivTcZoneInv cfg H Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 →
        ∀ l1 l2, denUOf lps (LiveLevelIn H) u1 l1 → denUOf lps (LiveLevelIn H) u2 l2 →
          l1.Equiv l2) → Q (r, ()) m') :
    Γext "lk_level_is_equivalent" t4 [i32] (cfg.rt, cfg.pool, u1, u2, ()) m Q
      (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkLevelIsEquivalentSpec, lkLevelIsEquivalentSpec438]
  have hwfH := lkUnivTcZoneInv_heapWf hm
  obtain ⟨mZ, mB, hu, hd, hZ, hRep⟩ := hImm
  let W := lkTwoZoneExpWorld cfg.rt cfg.pool H
  refine ⟨Unit, W, lkTwoZoneExpLevelWorldOps cfg.rt cfg.pool H,
    lkTwoZoneExp_normLtOk cfg.rt cfg.pool H, lkTwoZoneExp_canonOps cfg.rt cfg.pool H,
    (), AllocMap.empty, lu1, lu2, Eq mB,
    (fun _ _ _ _ ha hb => liveLevelIn_func hwfH ha.1 hb.1), hs1, hs2,
    sep_iff.mpr ⟨mZ, mB, hu, hd, ⟨rfl, hZ⟩, rfl⟩, ⟨hu1, he1, hdb1⟩, ⟨hu2, he2, hdb2⟩,
    fun r _ m' _ hm' hres => ?_⟩
  obtain ⟨mZ', mB', hu', hd', ⟨_, hZ'⟩, hmB'⟩ := sep_iff.mp hm'; subst hmB'
  refine hQ r m' (hRep mZ' m' hu' hd' hZ')
    fun hne2 hne0 l1 l2 ⟨u1', hu1', hl1⟩ ⟨u2', hu2', hl2⟩ => ?_
  have heq1 := liveLevelIn_func hwfH hu1 hu1'; subst heq1
  have heq2 := liveLevelIn_func hwfH hu2 hu2'; subst heq2
  rcases hres with rfl | rfl
  · cases hb : ((lu1 == lu2) || (lkLevelNormalizeLex lu1 == lkLevelNormalizeLex lu2) ||
        (lkLevelIsGeqBool lu1 lu2 && lkLevelIsGeqBool lu2 lu1)) with
    | true => exact lkLevelEquivBool_sound hb hl1 hl2
    | false => rw [hb] at hne0; exact absurd rfl hne0
  · exact absurd rfl hne2

private theorem lkUnivTcZoneInv_levelEq_step {cfg : LkUnivTcCfg} {Γext : Env}
    (hSpec : Γext.Has "lk_level_eq" lkLevelEqSpec)
    {H : LkHeapMap} {Δ : VLCtx} {lps : List LkName} {k : Nat} {u1 u2 : BitVec 64}
    {lu1 lu2 : LkLevel} {m : Mem 64} {Q : Post [i32]}
    (hm : lkUnivTcZoneInv cfg H Δ lps k m) (hu1 : LiveLevelIn H u1 lu1) (hu2 : LiveLevelIn H u2 lu2)
    (hQ : ∀ r m', lkUnivTcZoneInv cfg H Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 →
        ∀ l1 l2, denUOf lps (LiveLevelIn H) u1 l1 → denUOf lps (LiveLevelIn H) u2 l2 →
          l1.Equiv l2) → Q (r, ()) m') :
    Γext "lk_level_eq" t4 [i32] (cfg.rt, cfg.pool, u1, u2, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkLevelEqSpec]
  have hwfH := lkUnivTcZoneInv_heapWf hm; have hmpz := hm.2.2.1.1
  obtain ⟨regs, live, addrs, mR, F0, hnd, hdom, hwfO, hLift, hR, hRepack⟩ :=
    lkUnivTcZoneInv_split_multiHeap hm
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

private theorem lkUnivTcZoneInv_exprEqv_step {cfg : LkUnivTcCfg} {Γext : Env}
    (hSpec : Γext.Has "lk_expr_eqv" lkExprEqvSpec)
    (hTrDefEq : ∀ {lps Δ e e1 e2 T}, cfg.env.CtxWF lps.length Δ.toVCtx →
      TrExprS cfg.env cfg.lkenv lps Δ e e1 → TrExprS cfg.env cfg.lkenv lps Δ e e2 →
      cfg.env.HasType lps.length Δ.toVCtx e1 T → cfg.env.IsDefEq lps.length Δ.toVCtx e1 e2 T)
    {H : LkHeapMap} {Δ : VLCtx} {lps : List LkName} {k : Nat} {a b : BitVec 64}
    {ea eb : LkExpr} {m : Mem 64} {Q : Post [i32]}
    (hm : lkUnivTcZoneInv cfg H Δ lps k m) (ha : LiveExprIn H a ea) (hb : LiveExprIn H b eb)
    (hNoSyn : LkNoNonMissingSyntaxMData (LiveNatIn H) m)
    (hQ : ∀ r m', lkUnivTcZoneInv cfg H Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → ∀ a' b' A,
        denVOf cfg.env cfg.lkenv lps (LiveExprIn H) Δ a a' →
        denVOf cfg.env cfg.lkenv lps (LiveExprIn H) Δ b b' →
        cfg.env.HasType lps.length Δ.toVCtx a' A →
        cfg.env.IsDefEq lps.length Δ.toVCtx a' b' A) → Q (r, ()) m') :
    Γext "lk_expr_eqv" t4 [i32] (cfg.rt, cfg.pool, a, b, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkExprEqvSpec]
  have hctx := hm.1; have hwfTc := hm.2.2.1; have hwfH := lkUnivTcZoneInv_heapWf hm
  obtain ⟨regs, live, addrs, mR, F0, hnd, hdom, hwfO, hLift, hR, hRepack⟩ :=
    lkUnivTcZoneInv_split_multiHeap hm
  have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom hwfH hwfO hwfTc.1 hR
  have hDetR : LkExprMemDet (LiveNatIn H) (fun _ _ => False) mR :=
    lkExprMemDet_of_no_nonmissing_syntax hNC.2
      (fun p md e' k s hExpr hMem => hNoSyn p md e' k s (lkExprMemAt_lift_sep hLift hExpr) hMem)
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

private theorem lkUnivTcZoneInv_litEq_step {cfg : LkUnivTcCfg} {Γext : Env}
    (hSpec : Γext.Has "lk_lit_eq" lkLitEqSpec)
    {H : LkHeapMap} {Δ : VLCtx} {lps : List LkName} {k : Nat} {l1 l2 : BitVec 64}
    {v1 v2 : LkLiteral} {m : Mem 64} {Q : Post [i32]}
    (hm : lkUnivTcZoneInv cfg H Δ lps k m) (h1 : LiveLitIn H l1 v1) (h2 : LiveLitIn H l2 v2)
    (hQ : ∀ r m', lkUnivTcZoneInv cfg H Δ lps k m' → (r ≠ 0#32 → v1 = v2) → Q (r, ()) m') :
    Γext "lk_lit_eq" t3 [i32] (cfg.pool, l1, l2, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkLitEqSpec]
  have hwfH := lkUnivTcZoneInv_heapWf hm
  by_cases heq : l1 = l2
  · rw [ite_eq_left heq]; subst heq; exact hQ 1#32 m hm fun _ => liveLitIn_func hwfH h1 h2
  · rw [ite_eq_right heq]
    obtain ⟨addrs, F0, hnd, hdom, hwfO, hObjsM⟩ := lkUnivTcZoneInv_objs_mem hm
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

private theorem lkUnivTcZoneInv_natToU64Sat_step {cfg : LkUnivTcCfg} {Γext : Env}
    (hSpec : Γext.Has "lk_nat_to_u64_sat" lkNatToU64SatSpec)
    {H : LkHeapMap} {Δ : VLCtx} {lps : List LkName} {k : Nat} {a : BitVec 64} {n : Nat}
    {m : Mem 64} {Q : Post t1} (hm : lkUnivTcZoneInv cfg H Δ lps k m) (hn : LiveNatIn H a n)
    (hQ : ∀ r m', lkUnivTcZoneInv cfg H Δ lps k m' → r = lkNatToU64Sat n → Q (r, ()) m') :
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
  · have hwfH := lkUnivTcZoneInv_heapWf hm
    rw [ite_eq_right (by simp [(hwfH a o ho).2])]
    have hwfPay : o.pay.Wf o.hdr o.cap := by
      rcases lkUnivTcZoneInv_liveHeapInv hm with ⟨_, hsep⟩
      obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hsep
      exact (hwf a o ho).2.2.2.2.2.1
    obtain ⟨R, hR⟩ := lkLiveHeapInv_obj_sep (lkUnivTcZoneInv_liveHeapInv hm) ho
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

private theorem lkUnivTcZoneInv_exprBinderInfo_step {cfg : LkUnivTcCfg} {Γext : Env}
    (hSpec : Γext.Has "lk_expr_binder_info" lkExprBinderInfoSpec)
    {H : LkHeapMap} {Δ : VLCtx} {lps : List LkName} {k : Nat} {e : BitVec 64} {eE : LkExpr}
    {m : Mem 64} {Q : Post [i32]} (hm : lkUnivTcZoneInv cfg H Δ lps k m) (he : LiveExprIn H e eE)
    (hQ : ∀ r m', lkUnivTcZoneInv cfg H Δ lps k m' →
      (∀ nm ty b bi, eE = .lam nm ty b bi → r = bi.toU8.setWidth 32) →
      (∀ nm ty b bi, eE = .forallE nm ty b bi → r = bi.toU8.setWidth 32) → Q (r, ()) m') :
    Γext "lk_expr_binder_info" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkExprBinderInfoSpec]
  refine ⟨(liveExprIn_heap_some he).2.1, ?_⟩
  cases eE with
  | lam _ _ _ bi =>
    rcases he with ⟨_, _, _, ⟨_, _, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩, _, _, _⟩
    · obtain ⟨R, hR⟩ := extract_binder_info_cell (lkUnivTcZoneInv_liveHeapInv hm) ho hpay
      refine ⟨o.hdr, R, ?_⟩
      rw [ite_eq_left (Or.inl (BitVec.eq_of_toNat_eq (by rw [ht]; rfl)))]
      exact ⟨bi.toU8, hR, hQ _ m hm (fun _ _ _ _ h => by cases h; rfl)
        (fun _ _ _ _ h => by cases h)⟩
    · cases hp
  | forallE _ _ _ bi =>
    rcases he with ⟨_, _, _, ⟨_, _, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩, _, _, _⟩
    · obtain ⟨R, hR⟩ := extract_binder_info_cell (lkUnivTcZoneInv_liveHeapInv hm) ho hpay
      refine ⟨o.hdr, R, ?_⟩
      rw [ite_eq_left (Or.inr (BitVec.eq_of_toNat_eq (by rw [ht]; rfl)))]
      exact ⟨bi.toU8, hR, hQ _ m hm (fun _ _ _ _ h => by cases h)
        (fun _ _ _ _ h => by cases h; rfl)⟩
    · cases hp
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | letE _ _ _ _ _ | lit _
  | mdata _ _ | proj _ _ _ =>
    obtain ⟨o, ho, ht⟩ := liveExprIn_hdr_tag he
    obtain ⟨R, hR⟩ := lkLiveHeapInv_extract_hdr (lkUnivTcZoneInv_liveHeapInv hm) ho
    have hne67 : ¬ (o.hdr.tag = 6#8 ∨ o.hdr.tag = 7#8) := by
      rintro (h | h) <;> (have h' := congrArg BitVec.toNat h; simp [ht, lkExprTag] at h')
    refine ⟨o.hdr, R, ?_⟩
    rw [ite_eq_right hne67]
    exact ⟨hR, hQ 0#32 m hm (fun _ _ _ _ hc => by cases hc) (fun _ _ _ _ hc => by cases hc)⟩

public section

/-! ## 3. Master Unified Instantiation Theorem (`lkUnivTcCicRuntimePart_of_specs`) -/

/-- **Master `SF-2a1b` Instantiation Theorem (`lkUnivTcCicRuntimePart_of_specs`):**
Instantiates ALL `11` structural `inv_*` fields, `denE_mdata_le`, ALL `15` `Runtime`/`Core` extern
fields of `TcLowerCicInv`, AND `10` companion `Runtime`/`Core` externs over **ONE unified
`lkUnivTcZoneInv`** directly against the REAL compiled FrameCalc specs (`LkRuntimeCoreSpecs Γext`)!
-/
theorem lkUnivTcCicRuntimePart_of_specs (cfg : LkUnivTcCfg) {Γext : Env}
    (hSpecs : LkRuntimeCoreSpecs Γext)
    (hTrDefEq : ∀ {lps Δ e e1 e2 T}, cfg.env.CtxWF lps.length Δ.toVCtx →
      TrExprS cfg.env cfg.lkenv lps Δ e e1 → TrExprS cfg.env cfg.lkenv lps Δ e e2 →
      cfg.env.HasType lps.length Δ.toVCtx e1 T → cfg.env.IsDefEq lps.length Δ.toVCtx e1 e2 T)
    (hLit : EnvLitTypesOk cfg.env) :
    TcLowerCicRuntimePart cfg (lkUnivTcZoneInv cfg) Γext where
  inv_mono := fun hle ⟨h1, h2, h3, h4, sh, sn, lp0, lp, rd, mrd, fl, d1, d2, dn, hk, nm,
      ds, er, err, dp, hfl, hc, hl, hsep⟩ =>
    ⟨h1, h2, h3, h4, sh, sn, lp0, lp, rd, mrd, fl, d1, d2, dn, hk, nm,
      ds, er, err, dp, Nat.le_trans hfl hle, hc, hl, hsep⟩
  inv_ctx_wf := fun _ _ _ _ _ hm => hm.1
  inv_ptrs := fun _ _ _ _ _ ⟨_, _, _, _, sh, sn, lp0, lp, rd, mrd, fl, d1, d2, dn, hk, nm,
      ds, er, err, dp, _, _, _, hsep⟩ => by
    unfold lkTcFieldsMem lkTcStateHdrMem at hsep
    exact ⟨cfg.st, _, by fperm hsep, cfg.rt, _, by fperm hsep,
      cfg.pool, _, by fperm hsep, cfg.envP, _, by fperm hsep, trivial⟩
  inv_err := fun _ _ _ _ _ ⟨_, _, _, _, sh, sn, lp0, lp, rd, mrd, fl, d1, d2, dn, hk, nm,
      ds, er, err, dp, _, _, _, hsep⟩ => by
    unfold lkTcFieldsMem at hsep; exact ⟨err, _, by fperm hsep⟩
  inv_hooks := fun _ _ _ _ _ ⟨_, _, _, _, sh, sn, lp0, lp, rd, mrd, fl, d1, d2, dn, hk, nm,
      ds, er, err, dp, _, _, _, hsep⟩ => by
    unfold lkTcFieldsMem at hsep; exact ⟨hk, _, by fperm hsep⟩
  inv_eager := fun _ _ _ _ _ ⟨h1, h2, h3, h4, sh, sn, lp0, lp, rd, mrd, fl, d1, d2, dn, hk, nm,
      ds, er, err, dp, hfl, hc, hl, hsep⟩ => by
    unfold lkTcFieldsMem at hsep
    refine ⟨er, _, by fperm hsep, fun v m' hm' =>
      ⟨h1, h2, h3, h4, sh, sn, lp0, lp, rd, mrd, fl, d1, d2, dn, hk, nm, ds, v, err, dp,
        hfl, hc, hl, by unfold lkTcFieldsMem; fperm hm'⟩⟩
  inv_lparams := fun H Δ lpsOld lpsNew lpNew k m ⟨hctx, h2, h3, h4, sh, sn, lp0, prevLp, rd, mrd,
      fl, d1, d2, dn, hk, nm, ds, er, err, dp, hfl, hchain, hprevLp, hsep⟩ hlpNew hcase => by
    unfold lkTcFieldsMem at hsep
    have hctxNew : cfg.env.CtxWF lpsNew.length Δ.toVCtx := by
      rcases hcase with rfl | rfl; exact .nil; exact hctx
    have hchainNew : LiveVLCtxChainIn cfg.env cfg.lkenv lpsNew H sh Δ := by
      rcases hcase with rfl | rfl
      · simp only [VLCtx.empty, LiveVLCtxChainIn] at hchain ⊢; exact hchain
      · exact hchain
    refine ⟨prevLp, _, by fperm hsep,
      fun m1 hm1 => ⟨hctxNew, h2, h3, h4, sh, sn, lp0, lpNew, rd, mrd, fl, d1, d2, dn, hk, nm,
        ds, er, err, dp, hfl, hchainNew, hlpNew, by unfold lkTcFieldsMem; fperm hm1⟩,
      fun H2 S k' m2 ⟨hctx2, h2', h3', h4', sh2, sn2, lp02, curLp, rd2, mrd2, fl2, d12, d22, dn2,
          hk2, nm2, ds2, er2, err2, dp2, hfl2, hchain2, _, hsep2⟩ hle hcl hSprev => by
        unfold lkTcFieldsMem at hsep2
        have hctxOld : cfg.env.CtxWF lpsOld.length Δ.toVCtx := by
          rcases hcase with rfl | rfl; exact .nil; exact hctx2
        have hchainOld : LiveVLCtxChainIn cfg.env cfg.lkenv lpsOld H2 sh2 Δ := by
          rcases hcase with rfl | rfl
          · simp only [VLCtx.empty, LiveVLCtxChainIn] at hchain2 ⊢; exact hchain2
          · exact hchain2
        exact ⟨curLp, _, by fperm hsep2, fun m3 hm3 =>
          ⟨hctxOld, h2', h3', h4', sh2, sn2, lp02, prevLp, rd2, mrd2, fl2, d12, d22, dn2, hk2, nm2,
            ds2, er2, err2, dp2, hfl2, hchainOld, liveLpsIn_mono_on hle hcl hSprev hprevLp,
            by unfold lkTcFieldsMem; fperm hm3⟩⟩⟩
  inv_fuel := fun _ _ _ _ _ ⟨h1, h2, h3, h4, sh, sn, lp0, lp, rd, mrd, fl, d1, d2, dn, hk, nm,
      ds, er, err, dp, hfl, hc, hl, hsep⟩ => by
    unfold lkTcFieldsMem at hsep
    refine ⟨fl, _, by fperm hsep, hfl, fun hfl0 m' hm' =>
      ⟨h1, h2, h3, h4, sh, sn, lp0, lp, rd, mrd, fl - 1#64, d1, d2, dn, hk, nm, ds, er, err, dp,
        by rw [bv64_sub1_toNat hfl0]; exact Nat.le_refl _, hc, hl,
        by unfold lkTcFieldsMem; fperm hm'⟩⟩
  inv_rec := fun _ _ _ _ _ ⟨h1, h2, h3, h4, sh, sn, lp0, lp, rd, mrd, fl, d1, d2, dn, hk, nm,
      ds, er, err, dp, hfl, hc, hl, hsep⟩ => by
    unfold lkTcFieldsMem at hsep
    refine ⟨rd, mrd, fl, _, by fperm hsep, hfl, fun _ hfl0 m1 hm1 =>
      ⟨h1, h2, h3, h4, sh, sn, lp0, lp, rd + 1#64, mrd, fl - 1#64, d1, d2, dn, hk, nm, ds, er, err,
        dp, by rw [bv64_sub1_toNat hfl0]; exact Nat.le_refl _, hc, hl,
        by unfold lkTcFieldsMem; fperm hm1⟩⟩
  inv_rec_exit := fun _ _ _ _ _ ⟨h1, h2, h3, h4, sh, sn, lp0, lp, rd, mrd, fl, d1, d2, dn, hk, nm,
      ds, er, err, dp, hfl, hc, hl, hsep⟩ => by
    unfold lkTcFieldsMem at hsep
    refine ⟨rd, _, by fperm hsep, fun m' hm' =>
      ⟨h1, h2, h3, h4, sh, sn, lp0, lp, rd - 1#64, mrd, fl, d1, d2, dn, hk, nm, ds, er, err, dp,
        hfl, hc, hl, by unfold lkTcFieldsMem; fperm hm'⟩⟩
  inv_lctx_save := fun H Δ lps k m ⟨hctx, h2, h3, h4, sh, sn, lp0, lp, rd, mrd, fl, d1, d2, dn, hk,
      nm, ds, er, err, dp, hfl, hchain, hl, hsep⟩ => by
    unfold lkTcFieldsMem at hsep
    refine ⟨sh, sn, _, by fperm hsep, fun H' S Δ' k' m' ⟨_, h2', h3', h4', cur, oldN, lp0', lp',
        rd', mrd', fl', d1', d2', dn', hk', nm', ds', er', err', dp', hfl', _, hl', hsep'⟩
        hle hcl hSsh => by
      unfold lkTcFieldsMem at hsep'
      exact ⟨cur, oldN, _, by fperm hsep', fun m'' hm'' =>
        ⟨hctx, h2', h3', h4', sh, sn, lp0', lp', rd', mrd', fl', d1', d2', dn', hk', nm',
          ds', er', err', dp', hfl', liveVLCtxChainIn_mono_on hle hcl hSsh hchain, hl',
          by unfold lkTcFieldsMem; fperm hm''⟩⟩⟩
  denE_mdata_le := fun _ _ _ _ _ p eE hm he => (hm.2.2.1.2.2 p eE he).1
  inv_heap_wf := fun _ _ _ _ _ hm => ⟨hm.2.2.1, hm.2.2.2.1⟩
  inc_ok := fun H Δ lps k o m Q hm hobj hQ => by
    apply hSpecs.inc_has
    rcases hm with ⟨hctx, hne8, hwfTc, hcs0, sh, sn, lctxPool, lp, rd, maxRd, fl, d1, d2, dn, hk,
      nm, ds, er, err, dp, hfl, hchain, hlp, hsep⟩
    have htz0 : (LkTwoZoneInv cfg.rt H LkPersistMap.empty ⋆
        (lkEnvLiveMem H cfg.envP cfg.lkenv ⋆
         lkTcFieldsMem cfg.tc cfg.st sh sn lctxPool ds er lp rd maxRd fl err dp d1 d2 dn hk nm ⋆
         lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆ cfg.stTail H ⋆ cfg.F)) m := by
      fperm hsep
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hwfO, _, _⟩ := lkTwoZoneInv_unpack htz0
    have hnf' : LkDecNonFreeAt (H.incAtN o 1) o :=
      lkDecNonFreeAt_incAtN1 (fun q obj hq => (hwfO q obj hq).2.2.2.1) hobj
    exact lkTwoZoneInv_inc_step hobj (by fperm hsep) fun m' hm' =>
      hQ (H.incAtN o 1) m' (lkHeapLe_of_incAtN H o 1) hnf'
        (lkUnivTcZoneInv_repack hctx hne8 (lkHeapTcWf_incAtN hwfTc o 1)
          (lkObjCsSzWf_incAtN hcs0 o 1) hfl hchain hlp (lkHeapLe_of_incAtN H o 1) hm')
  dec_ok := fun H Δ lps k o m Q hm hnf hQ => by
    apply hSpecs.dec_has
    rcases hm with ⟨hctx, hne8, hwfTc, hcs0, sh, sn, lctxPool, lp, rd, maxRd, fl, d1, d2, dn, hk,
      nm, ds, er, err, dp, hfl, hchain, hlp, hsep⟩
    exact lkTwoZoneInv_dec_nonfree_step hnf (by fperm hsep) fun r m' hm' =>
      hQ r (H.decSharedAt o) m' (lkHeapLe_of_decSharedAt H o)
        (lkUnivTcZoneInv_repack hctx hne8 (lkHeapTcWf_decSharedAt hwfTc o)
          (lkObjCsSzWf_decSharedAt hcs0 o) hfl hchain hlp (lkHeapLe_of_decSharedAt H o) hm')
  dec_free_ok := fun H S Δ lps k o eo steps m Q hm ho hlast hcl hcovEnv hcovTc hcovTail hdrop
      hQ => by
    apply hSpecs.dec_has; left; right; dsimp only [lkDecUncondSpec]
    rcases hm with ⟨hctx, hne8, _, _, sh, sn, lctxPool, lp, rd, maxRd, fl, d1, d2, dn, hk,
      nm, ds, er, err, dp, hfl, hchain, hlp, hsep⟩
    obtain ⟨hSsh, hSlp, mA, mB, hu, hd, htz, hBUp⟩ :=
      lkTcTailFrame_extract_cov hcovEnv hcovTc hsep
    refine ⟨H, LkPersistMap.empty, Eq mB, sep_iff.mpr ⟨mA, mB, hu, hd, htz, rfl⟩,
      Or.inr (Or.inr ⟨eo, steps, _, ho, hlast, hdrop, fun H' m' ⟨hle, hwf', hcs'⟩ htz' => ?_⟩)⟩
    obtain ⟨mA', mB', hu', hd', hA', hmB'⟩ := sep_iff.mp htz'; subst hmB'
    have hcomb := sep_iff.mpr ⟨mA', mB, hu', hd', hA', hBUp H' hle hcl hcovTail⟩
    exact hQ 1#32 H' m' hle ⟨hctx, hne8, hwf', hcs', sh, sn, lctxPool, lp, rd, maxRd, fl,
      d1, d2, dn, hk, nm, ds, er, err, dp, hfl,
      liveVLCtxChainIn_mono_on hle hcl hSsh hchain,
      liveLpsIn_mono_on hle hcl hSlp hlp, by fperm hcomb⟩
  hasLooseBvars_ok := fun H Δ lps k e eE m Q hm he hQ => by
    apply hSpecs.hasLooseBvars_has; dsimp only [lkExprHasLooseBVarsSpec, lkExprDataSpec]
    obtain ⟨hdr, R, hR⟩ := lkLiveHeapInv_extract_expr_data (lkUnivTcZoneInv_liveHeapInv hm) he
    exact ⟨hdr, eE.data, R, hR, hQ _ m hm rfl⟩
  hasFvar_ok := fun H Δ lps k e eE m Q hm he hQ => by
    apply hSpecs.hasFvar_has; dsimp only [lkExprHasFVarSpec, lkExprDataSpec]
    obtain ⟨hdr, R, hR⟩ := lkLiveHeapInv_extract_expr_data (lkUnivTcZoneInv_liveHeapInv hm) he
    exact ⟨hdr, eE.data, R, hR, hQ _ m hm rfl⟩
  natSizeInBytes_ok := fun H Δ lps k n nVal m Q hm hn hQ => by
    apply hSpecs.natSizeInBytes_has; dsimp only [lkNatSizeInBytesSpec]
    obtain ⟨R, hR⟩ := lkLiveHeapInv_to_natMem (lkUnivTcZoneInv_liveHeapInv hm) hm.2.2.1.1 hn
    exact ⟨nVal, R, hR, hQ _ m hm rfl⟩
  getAppFn_ok := fun H Δ lps k e eE m Q hm he hQ => by
    apply hSpecs.getAppFn_has; dsimp only [lkExprGetAppFnSpec]
    obtain ⟨hd, hsp, hhd⟩ := lkLiveHeapInv_to_appSpineMem (lkUnivTcZoneInv_liveHeapInv hm) he
    exact ⟨hd, lkExprAppNumArgs eE, hsp, hQ hd m hm hhd⟩
  tag_ok := fun _ _ _ _ _ _ _ _ hm he hQ => lkUnivTcZoneInv_tag_step hSpecs.tag_has hm he hQ
  ctorGet_ok := fun H Δ lps k o idx obj objs sc m Q hm ho hpay hi hQ => by
    apply hSpecs.ctorGet_has; dsimp only [lkCtorGetSpec]
    obtain ⟨R, hR⟩ := lkLiveHeapInv_extract_ctor_field (lkUnivTcZoneInv_liveHeapInv hm) ho hpay hi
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
    lkUnivTcZoneInv_normZero_step hSpecs.normZero_has hm hu hQ
  levelEquiv_zone_ok := fun _ _ _ _ _ _ _ _ _ _ hm hImm hu1 hu2 he1 he2 hdb1 hdb2 hs1 hs2 hQ =>
    lkUnivTcZoneInv_levelEquiv_zone_step hSpecs.levelEquiv_has hm hImm hu1 hu2 he1 he2 hdb1 hdb2
      hs1 hs2 hQ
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
    lkUnivTcZoneInv_levelEq_step hSpecs.levelEq_has hm hu1 hu2 hQ
  levelMkSucc_ok := fun _ _ _ _ _ _ _ _ _ hm hu hdb hOom hQ =>
    lkUnivTcZoneInv_levelMkSucc_step hSpecs.levelMkSucc_has hm hu hdb hOom hQ
  exprMkSort_ok := fun _ _ _ _ _ _ _ _ _ hm hu hdb hOom hQ =>
    lkUnivTcZoneInv_exprMkSort_step hSpecs.exprMkSort_has hm hu hdb hOom hQ
  exprEqv_ok := fun _ _ _ _ _ _ _ _ _ _ hm ha hb hNoSyn hQ =>
    lkUnivTcZoneInv_exprEqv_step hSpecs.exprEqv_has hTrDefEq hm ha hb hNoSyn hQ
  litEq_ok := fun _ _ _ _ _ _ _ _ _ _ hm h1 h2 hQ =>
    lkUnivTcZoneInv_litEq_step hSpecs.litEq_has hm h1 h2 hQ
  litType_ok := fun _ _ _ _ _ _ _ _ hm hl hQ =>
    lkUnivTcZoneInv_litType_step hSpecs.litType_has hLit hm hl hQ
  nameEq_ok := fun H Δ lps k a b na nb m Q hm ha hb hQ => by
    apply hSpecs.nameEq_has; dsimp only [Core.ProofsCoreAlgName.lkNameEqSpec]
    obtain ⟨addrs, _, hnd, hdom, hwfO, hObjsM⟩ := lkUnivTcZoneInv_objs_mem hm
    have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom (lkUnivTcZoneInv_heapWf hm) hwfO
      hm.2.2.1.1 hObjsM
    exact ⟨LiveNatIn H, na, nb, hNC, lkNameMemDet_of_nat_det hNC.2,
      lkHeapObjsMem_to_nameMemAt hdom hwfO hObjsM ha,
      lkHeapObjsMem_to_nameMemAt hdom hwfO hObjsM hb, hQ _ m hm rfl⟩
  stringEq_ok := fun H Δ lps k a b sa sb m Q hm ha hb hQ => by
    apply hSpecs.stringEq_has; dsimp only [lkStringEqSpec]
    by_cases hab : a = b
    · rw [ite_eq_left hab]; subst hab
      have hEq := liveStrIn_func (lkUnivTcZoneInv_heapWf hm) ha hb; subst hEq
      exact hQ 1#32 m hm (by simp)
    · rw [ite_eq_right hab]
      obtain ⟨addrs, _, _, hdom, hwfO, hObjsM⟩ := lkUnivTcZoneInv_objs_mem hm
      exact ⟨sa, sb, lkHeapObjsMem_to_stringMemAt hdom hwfO hObjsM ha,
        lkHeapObjsMem_to_stringMemAt hdom hwfO hObjsM hb, hQ _ m hm rfl⟩
  natBeq_ok := fun H Δ lps k a b na nb m Q hm ha hb hQ => by
    apply hSpecs.natBeq_has; dsimp only [lkNatBeqSpec]
    obtain ⟨addrs, _, hnd, hdom, hwfO, hObjsM⟩ := lkUnivTcZoneInv_objs_mem hm
    have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom (lkUnivTcZoneInv_heapWf hm) hwfO
      hm.2.2.1.1 hObjsM
    obtain ⟨R, hR⟩ := hNC.1 a b na nb ha hb
    exact ⟨na, nb, R, hR, hQ _ m hm rfl⟩
  natToU64Sat_ok := fun _ _ _ _ _ _ _ _ hm hn hQ =>
    lkUnivTcZoneInv_natToU64Sat_step hSpecs.natToU64Sat_has hm hn hQ
  exprData_ok := fun H Δ lps k e eE m Q hm he hQ => by
    apply hSpecs.exprData_has; dsimp only [lkExprDataSpec]
    obtain ⟨hdr, R, hR⟩ := lkLiveHeapInv_extract_expr_data (lkUnivTcZoneInv_liveHeapInv hm) he
    exact ⟨hdr, eE.data, R, hR, hQ eE.data m hm rfl⟩
  exprBinderInfo_ok := fun _ _ _ _ _ _ _ _ hm he hQ =>
    lkUnivTcZoneInv_exprBinderInfo_step hSpecs.exprBinderInfo_has hm he hQ
  exprGetAppNumArgs_ok := fun H Δ lps k e eE m Q hm he hQ => by
    apply hSpecs.exprGetAppNumArgs_has; dsimp only [lkExprGetAppNumArgsSpec]
    obtain ⟨hd, hsp, _⟩ := lkLiveHeapInv_to_appSpineMem (lkUnivTcZoneInv_liveHeapInv hm) he
    exact ⟨hd, lkExprAppNumArgs eE, hsp, hQ _ m hm rfl⟩
  listHead_ok := fun H Δ lps k p x xs m Q hm hlist hQ => by
    apply hSpecs.listHead_has; dsimp only [lkListHeadSpec]
    rcases hlist with ⟨hp, tp, ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hpers, _⟩⟩, hx, _⟩
    · obtain ⟨R, hR⟩ := lkLiveHeapInv_extract_ctor_field (lkUnivTcZoneInv_liveHeapInv hm) ho hpay
        (idx := 0#32) (by simp)
      have h0 : p + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 := by
        rw [show ((0#32 : BitVec 32).setWidth 64 <<< 3) = 0#64 by decide, BitVec.add_zero]
      rw [h0] at hR; exact ⟨hp, R, hR, hQ hp m hm hx⟩
    · cases hpers
  listTail_ok := fun H Δ lps k p x xs m Q hm hlist hQ => by
    apply hSpecs.listTail_has; dsimp only [lkListTailSpec]
    rcases hlist with ⟨hp, tp, ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hpers, _⟩⟩, _, htl⟩
    · obtain ⟨R, hR⟩ := lkLiveHeapInv_extract_ctor_field (lkUnivTcZoneInv_liveHeapInv hm) ho hpay
        (idx := 1#32) (by simp)
      have h1 : p + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< 3) = p + 16#64 := by
        rw [show ((1#32 : BitVec 32).setWidth 64 <<< 3) = 8#64 by decide, BitVec.add_assoc]; rfl
      rw [h1] at hR; exact ⟨tp, R, hR, hQ tp m hm htl⟩
    · cases hpers
  box_ok := fun H Δ lps k n m Q hm hQ => by
    apply hSpecs.box_has; exact hQ (lkBox n) m hm rfl

/-- **End-to-End Public Composition Witness (`TypeChecker/Infer.lean:268,529`):**
chains `inc_ok` → `levelMkSucc_ok` → `lkDecOomSafeOn_fresh_1child` → `exprMkSort_ok` using ONLY
the public `TcLowerCicRuntimePart` interface (handling OOM at both `lk_level_mk_succ` and
`lk_expr_mk_sort` while genuinely freeing the fresh `rc = 1` `Level.succ` on `exprMkSort` OOM and
preserving `H ⊆_heap H_final`)! -/
theorem tcLowerCicRuntimePart_inc_succ_mkSort_chain {cfg : LkUnivTcCfg}
    {inv : LkHeapMap → VLCtx → List LkName → Nat → Mem 64 → Prop} {Γext : Env}
    (R : TcLowerCicRuntimePart cfg inv Γext)
    {H : LkHeapMap} {Δ : VLCtx} {lps : List LkName} {k : Nat}
    {u : BitVec 64} {uE : LkLevel} {m : Mem 64} {Q : Post t1}
    (hm : inv H Δ lps k m) (hu : LiveLevelIn H u uE) (hdb : uE.DepthBounded)
    (hQ : ∀ s H' m', H ⊆_heap H' → inv H' Δ lps k m' →
      (s ≠ 0#64 → LiveExprIn H' s (.sort (.succ uE))) → Q (s, ()) m') :
    Γext "lk_inc" t1 [] (u, ()) m
      (fun _ m1 =>
        Γext "lk_level_mk_succ" t2 t1 (cfg.rt, u, ()) m1
          (fun (u1, ()) m2 =>
            if u1 = 0#64 then Q (0#64, ()) m2
            else Γext "lk_expr_mk_sort" t2 t1 (cfg.rt, u1, ()) m2 Q (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  refine R.inc_ok H Δ lps k u m _ hm (liveLevelIn_liveObjAt hu) fun H1 m1 hle01 hnf1 hm1 => ?_
  refine R.levelMkSucc_ok H1 (fun _ => True) Δ lps k u uE m1 _ hm1 (liveLevelIn_mono hle01 hu)
    hdb (lkDecOomSafeOn_of_nonfree hnf1) fun u1 H2 m2 hle12 hm2 hres1 => ?_
  dsimp only
  by_cases hu10 : u1 = 0#64
  · rw [ite_eq_left hu10]; subst hu10
    exact hQ 0#64 H2 m2 (hle01.trans hle12) hm2 (fun hc => absurd rfl hc)
  · rw [ite_eq_right hu10]
    obtain ⟨hle12', hu1Real, hdb1, hfresh1, huNe, ⟨eo, sc, hH2Eq, hlast, hpay⟩,
      hcl2, hcovEnv2, hcovTc2, hcovTail2, hunref2⟩ := hres1 hu10
    have hwf2 := R.inv_heap_wf H2 Δ lps k m2 hm2
    have hu1Map : H2 u1 = some eo := by rw [hH2Eq]; simp [LkHeapMap.insert]
    have hnf2 : LkDecNonFreeAt H2 u := by
      rcases hnf1 with rfl | hsc | ⟨ou, hou, hnl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · exact Or.inr (Or.inr ⟨ou, by rw [hH2Eq]; simp [LkHeapMap.insert, huNe, hou], hnl⟩)
    have hOom2 : LkDecOomSafeOn cfg H2 (fun q => q ≠ u1) m2 u1 :=
      lkDecOomSafeOn_fresh_1child hwf2.1 hwf2.2 hu1Map hlast hpay huNe hnf2
        (fun h => h rfl) hcl2 hcovEnv2 hcovTc2 hcovTail2 hunref2
    refine R.exprMkSort_ok H2 (fun q => q ≠ u1) Δ lps k u1 (.succ uE) m2 _ hm2 hu1Real hdb1 hOom2
      fun s H3 m3 hle23 hm3 hres2 => ?_
    have hle03 : H ⊆_heap H3 := fun p o _ hp => by
      obtain ⟨o1, ho1, hp1, ht1, hoth1, hcs1⟩ := hle01 p o trivial hp
      have hpNe : p ≠ u1 := fun h => by rw [h, hfresh1] at ho1; cases ho1
      obtain ⟨o2, ho2, hp2, ht2, hoth2, hcs2⟩ := hle12' p o1 trivial ho1
      obtain ⟨o3, ho3, hp3, ht3, hoth3, hcs3⟩ := hle23 p o2 hpNe ho2
      exact ⟨o3, ho3, hp3.trans (hp2.trans hp1), ht3.trans (ht2.trans ht1),
        hoth3.trans (hoth2.trans hoth1), hcs3.trans (hcs2.trans hcs1)⟩
    exact hQ s H3 m3 hle03 hm3 fun hs0 => (hres2 hs0).2.1

/-! ## 4. Direct Instantiation on Compiled `lkCoreFullCertEnv` + `lk_nat_*` -/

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
Instantiates unified `TcLowerCicRuntimePart` directly on `lkUnivTcZoneInv` and the real
`248`-function compiled C0 `lkUnivRtCoreEnv`! -/
theorem lkUnivTcCicRuntimePart_compiled (cfg : LkUnivTcCfg)
    (hTrDefEq : ∀ {lps Δ e e1 e2 T}, cfg.env.CtxWF lps.length Δ.toVCtx →
      TrExprS cfg.env cfg.lkenv lps Δ e e1 → TrExprS cfg.env cfg.lkenv lps Δ e e2 →
      cfg.env.HasType lps.length Δ.toVCtx e1 T → cfg.env.IsDefEq lps.length Δ.toVCtx e1 e2 T)
    (hLit : EnvLitTypesOk cfg.env) :
    TcLowerCicRuntimePart cfg (lkUnivTcZoneInv cfg) lkUnivRtCoreEnv :=
  lkUnivTcCicRuntimePart_of_specs cfg lkUnivRtCoreEnv_specs hTrDefEq hLit

/-! ## 5. Candid Mathematical Obstructions (Unmapped Pointers & Allocating `LkBaseWorld`) -/

/-- **Candid Mathematical Obstruction 1 (`tcLowerCicInv_raw_tag_ok_unmapped_obstruction`):**
On ANY memory `m : Mem 64` and ANY unmapped non-scalar address `e : BitVec 64` (`m[e]? = none`),
compiled `lkObjTagSpec (e, ()) m Q X` is provably `False`. Consequently, instantiating
`EngineWpFullCic.TcLowerCicInv` against real compiled C0 `Func.wp` genuinely requires
pointer-validity preconditions (`LiveExprIn H e eE` / `LkLiveObjAt H o`) and heap-indexed
monotonicity (`LkHeapLeOn S H H'`), as formalized in `TcLowerCicRuntimePart`. -/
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
  cases h2e : m2[e]? <;> cases h1e : m1[e]? <;> simp [h1e, h2e] at hunmapped
  exact h1 h1e

/-- **Candid Mathematical Obstruction 2 (`lkBaseWorld_allocating_twoZone_obstruction`):**
On ANY `W : LkBaseWorld rt pool σ` with `ops : LkLevelWorldOps W`, if an allocated
`Level.succ .zero` at `p` (`W.RealL s1 (.succ .zero) p`) is subsequently freed across a `W.Step`
transition to `m2` where byte `p + 7#64` (the `m_tag` header byte) is unmapped or differs from `1`,
then `W.realL_mono` + `ops.level_tag_ok` provably yield `False`! Thus extending
`"lk_level_is_equivalent"` beyond immortal/full-capacity sub-regimes requires refactoring
`Core.LkBaseWorld.realL_mono` to footprint-scoped `StepOn S`. -/
theorem lkBaseWorld_allocating_twoZone_obstruction {rt pool : BitVec 64} {σ : Type}
    (W : LkBaseWorld rt pool σ) (ops : LkLevelWorldOps W)
    {s1 s2 : σ} {ext : AllocMap} {p : BitVec 64} {F : Mem 64 → Prop} {m2 : Mem 64}
    (hpReal : W.RealL s1 (.succ .zero) p) (hstep : W.Step s1 s2)
    (hm2 : (W.Inv s2 ext ⋆ F) m2) (hfreed : m2[p + 7#64]? = none) : False := by
  have hpReal2 : W.RealL s2 (.succ .zero) p := W.realL_mono hstep hpReal
  have hns : isTaggedScalar p = false := by
    have hiff := (ops.level_zero_iff hpReal2).2
    cases h : isTaggedScalar p with
    | false => rfl
    | true => cases hiff.mp h
  have htag : lkObjTagSpec (p, ()) m2 (fun r _ => r.1 = 1#32) (fun _ _ _ _ => False) :=
    ops.level_tag_ok hpReal2 hm2 rfl
  dsimp only [lkObjTagSpec] at htag
  rw [ite_eq_right (by simp [hns])] at htag
  rcases htag with ⟨hdr, R, hhdr, _⟩
  obtain ⟨m1, mR, hu, _, hm1, _⟩ := sep_iff.mp hhdr
  have h1 : m1[p + 7#64]? ≠ none := by
    have heq : m1 = (LeanObjHdr.bytesRep.toBytes hdr).At p := hm1.symm
    have hlen : (LeanObjHdr.bytesRep.toBytes hdr).length = 8 :=
      LeanObjHdr.bytesRep.toBytes_length hdr
    have hmem : p + 7#64 ∈ m1 := by
      rw [heq, mem_At_iff, hlen]; exact ⟨7, by omega, rfl⟩
    exact Option.isSome_iff_ne_none.mp (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hmem)
  rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union] at hfreed
  cases hmRe : mR[p + 7#64]? <;> cases hm1e : m1[p + 7#64]? <;> simp [hm1e, hmRe] at hfreed
  exact h1 hm1e

end

/-! ## 6. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 LkRuntimeCoreSpecs
#assert_std3 TcLowerCicRuntimePart
#assert_std3 lkUnivTcCicRuntimePart_of_specs
#assert_std3 tcLowerCicRuntimePart_inc_succ_mkSort_chain
#assert_std3 lkUnivRtCoreExtraSpecs
#assert_std3 lkUnivRtCoreSpecsTable
#assert_std3 lkUnivRtCoreMod
#assert_std3 lkUnivRtCoreEnv
#assert_std3 lkUnivRtCoreMod_tableImpl
#assert_std3 lkUnivRtCoreEnv_specs
#assert_std3 lkUnivTcCicRuntimePart_compiled
#assert_std3 tcLowerCicInv_raw_tag_ok_unmapped_obstruction
#assert_std3 lkBaseWorld_allocating_twoZone_obstruction

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
