/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3OpaqueBridgeTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3SafeOpaqueWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.MainLinkSccAuto
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Hypothesis (`isForall = false`) Stage-3 V3 Safe-Opaque & Arbitrary-Fuel Bridge Witness

Arch-free (`0` ISA imports), `<= std3`, `0`-hypothesis (`isForall = false` verified at compile time
by `#eval` MetaM guard) concrete execution witness (`nv_univV3OpaqueBridge_zero_hyp`) uniting:

1. **Compiled `KernelV3Opaque.lk_sf_v3o_check_std3_decl.body`** (`XPost := False`, `0` leaks):
   - Concrete safe opaque `String.Internal.append` (`isUnsafe = 0`) -> **`1#32` (ADMITTED)**,
   - Concrete unsafe opaque (`isUnsafe = 1`) -> **`0#32` (REJECTED)**,
   - Concrete `Quot` / `Eq` / `False`-shadowing opaques -> **`0#32` (REJECTED)**,
   - Concrete null-pointer guard (`rt = 0#64`) -> **`0#32`**.
2. **Compiled `KernelV3Opaque.lk_sf_v3o_alloc_tc.body` + ALL `4` `lk_sf_v3o_ad_*` adapters**
   (`check`, `ensure_sort`, `is_prop`, `is_def_eq`) on concrete `(max_rd = 128, fuel = 262144)`
   success path AND OOM path (`*out_err := 15#32`).
3. **Compiled `SimpleInductV3.lk_sf_v3_alloc_tc_budget.body` + ALL `5` `lk_v2_ind_tc_*` adapters**
   (`whnf`, `infer`, `check`, `ensure_sort`, `is_def_eq`) on `(max_rd = 128, fuel = 65536)`!
4. **`MR 149` `fl = 262144` (AND `65536`) inside `8 MiB` `SfL2BudgetApi` (`rdCap = 128`,
   `ndCap = 64`)** via `sfStackBelowSpec_has_all6_sfCanonΓ2_and_withNb` on concrete
   `sfCanonΓ2` & Pass-2 `sfCanonΓWithNb`!
5. **`MR 144` safe-opaque `WFStd3CastB` + `TrEnvCastB` + `EnvModel` + `Sort 0..8` consistency** for
   `String.Internal.append`!
-/

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3OpaqueBridgeWitness

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL3Plain
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCanonAxiomsWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundScc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundLift
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpSc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundHelpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3SafeOpaqueWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3SafeOpaqueWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3OpaqueBridgeGate
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3OpaqueBridgeBudget
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3OpaqueBridgeTop
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m => let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then throwError "UnivV3OpaqueBridgeWitness leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓWithNb

private theorem at_disj_of_lt {a1 a2 : BitVec 64} {bs1 bs2 : List UInt8}
    (h1 : a1.toNat + bs1.length ≤ a2.toNat) (h2 : a2.toNat + bs2.length < 2 ^ 64) :
    (bs1.At a1).inter (bs2.At a2) = ∅ := by
  apply Std.ExtHashMap.ext_getElem?; intro k
  rw [Std.ExtHashMap.getElem?_empty]
  by_cases hm : k ∈ (bs1.At a1).inter (bs2.At a2)
  · exfalso
    have hmem := Std.ExtHashMap.mem_inter_iff.mp hm
    obtain ⟨i1, hi1, he1⟩ := (mem_At_iff _ _ _).mp hmem.1
    obtain ⟨i2, hi2, he2⟩ := (mem_At_iff _ _ _).mp hmem.2
    have hk1 : k.toNat = a1.toNat + i1 := by
      rw [he1, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hk2 : k.toNat = a2.toNat + i2 := by
      rw [he2, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    omega
  · exact Std.ExtHashMap.getElem?_eq_none hm

private theorem sep_union_of_inter_empty {P Q : Mem 64 → Prop} {m1 m2 : Mem 64}
    (hd : m1.inter m2 = ∅) (hp : P m1) (hq : Q m2) : (P ⋆ Q) (m1.union m2) :=
  sep_iff.mpr ⟨m1, m2, rfl, hd, hp, hq⟩

private theorem inter_union_left_empty {m1 m2 m3 : Mem 64}
    (h13 : m1.inter m3 = ∅) (h23 : m2.inter m3 = ∅) : (m1.union m2).inter m3 = ∅ := by
  apply Std.ExtHashMap.ext_getElem?; intro k
  rw [Std.ExtHashMap.getElem?_empty]
  by_cases hm : k ∈ (m1.union m2).inter m3
  · exfalso
    have h := Std.ExtHashMap.mem_inter_iff.mp hm
    rcases Std.ExtHashMap.mem_union_iff.mp h.1 with h1 | h2
    · have hc : k ∈ m1.inter m3 := Std.ExtHashMap.mem_inter_iff.mpr ⟨h1, h.2⟩
      rw [h13] at hc; exact Std.ExtHashMap.not_mem_empty hc
    · have hc : k ∈ m2.inter m3 := Std.ExtHashMap.mem_inter_iff.mpr ⟨h2, h.2⟩
      rw [h23] at hc; exact Std.ExtHashMap.not_mem_empty hc
  · exact Std.ExtHashMap.getElem?_eq_none hm

private theorem cell64_at_w (a v : BitVec 64) : cell64 a v ((scalarToBytes i64 v).At a) := rfl

private theorem cell32_at_w (a : BitVec 64) (v : BitVec 32) :
    cell (t := i32) a v ((scalarToBytes i32 v).At a) := rfl

private theorem cell8_at_w (a : BitVec 64) (v : BitVec 8) :
    cell (t := i8) a v ((scalarToBytes i8 v).At a) := rfl

public section

/-! ## 1. Concrete Closed Execution Environments & Memories (`KernelV3Opaque` + `SimpleInductV3`) -/

/-- Concrete name map for the `4` witness opaque names tested on compiled
`KernelV3Opaque.lk_sf_v3o_check_std3_decl.body`:
`0x10300 ↦ String.Internal.append`, `0x10400 ↦ Quot`, `0x10500 ↦ Eq`, `0x10600 ↦ False`. -/
@[expose] def witV3oGateNameOf (p : BitVec 64) : LkName :=
  if p = 0x10400#64 then lkStrName1 "Quot"
  else if p = 0x10500#64 then lkStrName1 "Eq"
  else if p = 0x10600#64 then lkStrName1 "False"
  else witStrAppendLkName

/-- Concrete closed environment binding the callees of compiled
`KernelV3Opaque.lk_sf_v3o_check_std3_decl.body` (`lkIsScalarSpec`, `lkObjTagSpec`,
`lkCtorGetSpec`, `lkScalarU8GetSpec 24`, plus exact `LkName` checks for `lk_sc_std_quot_tag` and
`lk_sc_name_is_str1`). -/
@[expose] def witV3oGateEnv : Env := fun f as bs xs m Q X =>
  if h1 : f = "lk_is_scalar" ∧ as = [i64] ∧ bs = [i32] then
    lkIsScalarSpec (cast (by rw [h1.2.1]) xs) m (fun r => Q (cast (by rw [h1.2.2]) r)) X
  else if h2 : f = "lk_decl_kind" ∧ as = [i64] ∧ bs = [i32] then
    lkObjTagSpec (cast (by rw [h2.2.1]) xs) m (fun r => Q (cast (by rw [h2.2.2]) r)) X
  else if h3 : f = "lk_ctor_get" ∧ as = [i64, i32] ∧ bs = [i64] then
    lkCtorGetSpec (cast (by rw [h3.2.1]) xs) m (fun r => Q (cast (by rw [h3.2.2]) r)) X
  else if h4 : f = "lk_opaque_val_is_unsafe" ∧ as = [i64] ∧ bs = [i32] then
    lkScalarU8GetSpec 24 (cast (by rw [h4.2.1]) xs) m (fun r => Q (cast (by rw [h4.2.2]) r)) X
  else if h5 : f = "lk_sc_std_quot_tag" ∧ as = [i64] ∧ bs = [i32] then
    let nm : BitVec 64 := (cast (show Tup Val as = Tup Val [i64] by rw [h5.2.1]) xs).1
    Q (cast (by rw [h5.2.2]) (if nm = 0x10400#64 then 1#32 else 0#32, ())) m
  else if h6 : f = "lk_sc_name_is_str1" ∧ as = [i64, i64, i64, i64] ∧ bs = [i32] then
    let a : Tup Val [i64, i64, i64, i64] := cast (by rw [h6.2.1]) xs
    let ok := roNameIsStr1Pure (lkNameToRo (witV3oGateNameOf a.1)) a.2.1 a.2.2.1 a.2.2.2.1
    Q (cast (by rw [h6.2.2]) (if ok then 1#32 else 0#32, ())) m
  else False

/-- Concrete heap memory for one `LK_DECL_OPAQUE` object at `0x10000#64` (`tag = 3`),
`LkOpaqueVal` at `0x10100#64` (scalar `isUnsafe` byte `isu` at `0x10120#64`), and
`LkConstantVal` at `0x10200#64` (name pointer `nmPtr` at `0x10208#64`). -/
@[expose] def witV3oGateMem (isu : BitVec 8) (nmPtr : BitVec 64) : Mem 64 :=
  let mHdr := (LeanObjHdr.bytesRep.toBytes (lkMkCtorHdr 3 1 0)).At 0x10000#64
  let mF0 := (scalarToBytes i64 0x10100#64).At 0x10008#64
  let mV0 := (scalarToBytes i64 0x10200#64).At 0x10108#64
  let mVU := (scalarToBytes i8 isu).At 0x10120#64
  let mC0 := (scalarToBytes i64 nmPtr).At 0x10208#64
  (((mHdr.union mF0).union mV0).union mVU).union mC0

/-- Concrete closed environment executing compiled `KernelV3Opaque.lk_sf_v3o_alloc_tc.body` and
ALL `4` compiled `KernelV3Opaque.lk_sf_v3o_ad_*` adapters on the Stage-3 `(128, 262144)` path
(`lk_tc_init` explicitly checks `max_rd = 128#64 ∧ fuel = 262144#64`!). -/
@[expose] def witV3oExecEnv : Env := fun f as bs xs m Q _ =>
  if h1 : f = "lk_sf_v2_sync_ctx_env" ∧ as = [i64, i64] ∧ bs = [] then
    Q (cast (by rw [h1.2.2]) ()) m
  else if h2 : f = "c0_mheap_malloc" ∧ as = [i64, i64] ∧ bs = [i64] then
    let a : Tup Val [i64, i64] := cast (by rw [h2.2.1]) xs
    a.2.1 = 120#64 ∧ Q (cast (by rw [h2.2.2]) (0x40000#64, ())) m
  else if h3 : f = "lk_tc_init" ∧ as = [i64, i64, i32, i64, i64, i64] ∧ bs = [] then
    let a : Tup Val [i64, i64, i32, i64, i64, i64] := cast (by rw [h3.2.1]) xs
    a.1 = 0x40000#64 ∧ a.2.2.2.1 = 128#64 ∧ a.2.2.2.2.1 = 262144#64 ∧
      Q (cast (by rw [h3.2.2]) ()) m
  else if h4 : f = "lk_inc" ∧ as = [i64] ∧ bs = [] then
    lkIncSpec (cast (by rw [h4.2.1]) xs) m (fun r => Q (cast (by rw [h4.2.2]) r))
      (fun _ _ _ _ => False)
  else if h5 : f = "lk_sf_v3o_alloc_tc" ∧ as = [i64, i64, i64, i32] ∧ bs = [i64] then
    Q (cast (by rw [h5.2.2]) (0x40000#64, ())) m
  else if h6 : (f = "lk_tc_check" ∨ f = "lk_tc_ensure_sort") ∧
      as = [i64, i64, i64] ∧ bs = [i64] then
    Q (cast (by rw [h6.2.2]) (0x70000#64, ())) m
  else if h7 : f = "lk_tc_is_prop" ∧ as = [i64, i64] ∧ bs = [i32] then
    Q (cast (by rw [h7.2.2]) (1#32, ())) m
  else if h8 : f = "lk_tc_is_def_eq" ∧ as = [i64, i64, i64] ∧ bs = [i32] then
    Q (cast (by rw [h8.2.2]) (1#32, ())) m
  else if h9 : f = "lk_sf_v2_tc_err_to_ad_err" ∧ as = [i32] ∧ bs = [i32] then
    let te : BitVec 32 := (cast (show Tup Val as = Tup Val [i32] by rw [h9.2.1]) xs).1
    Q (cast (by rw [h9.2.2]) (lkSfTcErrToAdErr te, ())) m
  else if h10 : f = "lk_sf_v2_free_tc" ∧ as = [i64] ∧ bs = [] then
    Q (cast (by rw [h10.2.2]) ()) m
  else False

/-- Concrete closed OOM environment for compiled `KernelV3Opaque.lk_sf_v3o_ad_*` adapters
(`lk_sf_v3o_alloc_tc` returns `0#64`, exercising concrete `*out_err := 15#32`). -/
@[expose] def witV3oOomEnv : Env := fun f as bs xs m Q _ =>
  if h1 : f = "lk_sf_v3o_alloc_tc" ∧ as = [i64, i64, i64, i32] ∧ bs = [i64] then
    Q (cast (by rw [h1.2.2]) (0#64, ())) m
  else if h2 : f = "lk_sf_v2_tc_err_to_ad_err" ∧ as = [i32] ∧ bs = [i32] then
    let te : BitVec 32 := (cast (show Tup Val as = Tup Val [i32] by rw [h2.2.1]) xs).1
    Q (cast (by rw [h2.2.2]) (lkSfTcErrToAdErr te, ())) m
  else False

/-- Concrete memory for `KernelV3Opaque.lk_sf_v3o_alloc_tc` at `ctx = 0x10000#64` with
`(st = 0x20000#64, hooks = 0#64, max_rec_depth = 128#64, fuel = 262144#64)` and `st->rt =
0x30000#64`. -/
@[expose] def witV3oAllocMem : Mem 64 :=
  let m0 := (scalarToBytes i64 0x20000#64).At 0x10000#64
  let m1 := (scalarToBytes i64 0#64).At 0x10008#64
  let m2 := (scalarToBytes i64 128#64).At 0x10010#64
  let m3 := (scalarToBytes i64 262144#64).At 0x10018#64
  let m4 := (scalarToBytes i64 0x30000#64).At 0x20000#64
  (((m0.union m1).union m2).union m3).union m4

/-- Concrete memory for `KernelV3Opaque.lk_sf_v3o_ad_*` success path (`tc->diag.err = 0#32` at
`0x40048#64`, `*out_err = 99#32` at `0x50000#64`). -/
@[expose] def witV3oAdMem : Mem 64 :=
  ((scalarToBytes i32 0#32).At 0x40048#64).union ((scalarToBytes i32 99#32).At 0x50000#64)

/-- Concrete closed environment executing compiled `SimpleInductV3.lk_sf_v3_alloc_tc_budget.body`
(`lk_tc_init` explicitly checks `max_rd = 128#64 ∧ fuel = 65536#64`!) AND ALL `5` compiled
`SimpleInductV3.lk_v2_ind_tc_*` adapters (`whnf`, `infer`, `check`, `ensure_sort`, `is_def_eq`). -/
@[expose] def witV3IndExecEnv : Env := fun f as bs xs m Q _ =>
  if h1 : f = "lk_sf_v2_sync_ctx_env" ∧ as = [i64, i64] ∧ bs = [] then
    Q (cast (by rw [h1.2.2]) ()) m
  else if h2 : f = "c0_mheap_malloc" ∧ as = [i64, i64] ∧ bs = [i64] then
    let a : Tup Val [i64, i64] := cast (by rw [h2.2.1]) xs
    a.2.1 = 120#64 ∧ Q (cast (by rw [h2.2.2]) (0x40000#64, ())) m
  else if h3 : f = "lk_tc_init" ∧ as = [i64, i64, i32, i64, i64, i64] ∧ bs = [] then
    let a : Tup Val [i64, i64, i32, i64, i64, i64] := cast (by rw [h3.2.1]) xs
    a.1 = 0x40000#64 ∧ a.2.2.2.1 = 128#64 ∧ a.2.2.2.2.1 = 65536#64 ∧
      Q (cast (by rw [h3.2.2]) ()) m
  else if h4 : f = "lk_inc" ∧ as = [i64] ∧ bs = [] then
    lkIncSpec (cast (by rw [h4.2.1]) xs) m (fun r => Q (cast (by rw [h4.2.2]) r))
      (fun _ _ _ _ => False)
  else if h5 : f = "lk_sf_v3_alloc_tc_budget" ∧ as = [i64, i64, i64, i32] ∧ bs = [i64] then
    Q (cast (by rw [h5.2.2]) (0x40000#64, ())) m
  else if h6 : (f = "lk_tc_whnf" ∨ f = "lk_tc_infer") ∧ as = [i64, i64] ∧ bs = [i64] then
    Q (cast (by rw [h6.2.2]) (0x70000#64, ())) m
  else if h7 : (f = "lk_tc_check" ∨ f = "lk_tc_ensure_sort") ∧
      as = [i64, i64, i64] ∧ bs = [i64] then
    Q (cast (by rw [h7.2.2]) (0x70000#64, ())) m
  else if h8 : f = "lk_tc_is_def_eq" ∧ as = [i64, i64, i64] ∧ bs = [i32] then
    Q (cast (by rw [h8.2.2]) (1#32, ())) m
  else if h9 : f = "lk_sf_v2_free_tc" ∧ as = [i64] ∧ bs = [] then
    Q (cast (by rw [h9.2.2]) ()) m
  else False

/-- Concrete memory for `SimpleInductV3.lk_sf_v3_alloc_tc_budget` at `ctx = 0x10000#64` with
`(st = 0x20000#64, hooks = 0#64, max_rec_depth = 128#64, fuel = 65536#64)` and `st->rt =
0x30000#64`. -/
@[expose] def witV3IndAllocMem : Mem 64 :=
  let m0 := (scalarToBytes i64 0x20000#64).At 0x10000#64
  let m1 := (scalarToBytes i64 0#64).At 0x10008#64
  let m2 := (scalarToBytes i64 128#64).At 0x10010#64
  let m3 := (scalarToBytes i64 65536#64).At 0x10018#64
  let m4 := (scalarToBytes i64 0x30000#64).At 0x20000#64
  (((m0.union m1).union m2).union m3).union m4

/-- Concrete memory for all `5` `SimpleInductV3.lk_v2_ind_tc_*` adapters (`st = 0x20000#64`,
`st->env = 0x30000#64` at `st + 16`, `st->tmp_err = 99#32` at `st + 164`, `tc->diag.err = 0#32` at
`0x40048#64`). -/
@[expose] def witV3IndStMem : Mem 64 :=
  let mEnv := (scalarToBytes i64 0x30000#64).At 0x20010#64
  let mErr := (scalarToBytes i32 99#32).At 0x200A4#64
  let mTe := (scalarToBytes i32 0#32).At 0x40048#64
  (mEnv.union mErr).union mTe

end

/-! ## 2. Private Concrete Execution & `8 MiB` `SfL2BudgetApi` Proof Helpers -/

private theorem witV3Gate_sep (isu : BitVec 8) (nmPtr : BitVec 64) :
    (LeanObjHdr.bytesRep.atPtr 0x10000#64 (lkMkCtorHdr 3 1 0) ⋆
     cell64 0x10008#64 0x10100#64 ⋆ cell64 0x10108#64 0x10200#64 ⋆
     cell (t := i8) 0x10120#64 isu ⋆ cell64 0x10208#64 nmPtr) (witV3oGateMem isu nmPtr) := by
  have hLenHdr : (LeanObjHdr.bytesRep.toBytes (lkMkCtorHdr 3 1 0)).length = 8 := by decide
  have hLen64 : ∀ v : BitVec 64, (scalarToBytes i64 v).length = 8 :=
    fun v => scalarToBytes_length i64 v
  have hLen8 : (scalarToBytes i8 isu).length = 1 := scalarToBytes_length i8 isu
  have hd01 := at_disj_of_lt (a1 := 0x10000#64) (a2 := 0x10008#64)
    (bs1 := LeanObjHdr.bytesRep.toBytes (lkMkCtorHdr 3 1 0)) (bs2 := scalarToBytes i64 0x10100#64)
    (by rw [hLenHdr]; decide) (by rw [hLen64]; decide)
  have hd02 := at_disj_of_lt (a1 := 0x10000#64) (a2 := 0x10108#64)
    (bs1 := LeanObjHdr.bytesRep.toBytes (lkMkCtorHdr 3 1 0)) (bs2 := scalarToBytes i64 0x10200#64)
    (by rw [hLenHdr]; decide) (by rw [hLen64]; decide)
  have hd12 := at_disj_of_lt (a1 := 0x10008#64) (a2 := 0x10108#64)
    (bs1 := scalarToBytes i64 0x10100#64) (bs2 := scalarToBytes i64 0x10200#64)
    (by rw [hLen64]; decide) (by rw [hLen64]; decide)
  have hd03 := at_disj_of_lt (a1 := 0x10000#64) (a2 := 0x10120#64)
    (bs1 := LeanObjHdr.bytesRep.toBytes (lkMkCtorHdr 3 1 0)) (bs2 := scalarToBytes i8 isu)
    (by rw [hLenHdr]; decide) (by rw [hLen8]; decide)
  have hd13 := at_disj_of_lt (a1 := 0x10008#64) (a2 := 0x10120#64)
    (bs1 := scalarToBytes i64 0x10100#64) (bs2 := scalarToBytes i8 isu)
    (by rw [hLen64]; decide) (by rw [hLen8]; decide)
  have hd23 := at_disj_of_lt (a1 := 0x10108#64) (a2 := 0x10120#64)
    (bs1 := scalarToBytes i64 0x10200#64) (bs2 := scalarToBytes i8 isu)
    (by rw [hLen64]; decide) (by rw [hLen8]; decide)
  have hd04 := at_disj_of_lt (a1 := 0x10000#64) (a2 := 0x10208#64)
    (bs1 := LeanObjHdr.bytesRep.toBytes (lkMkCtorHdr 3 1 0)) (bs2 := scalarToBytes i64 nmPtr)
    (by rw [hLenHdr]; decide) (by rw [hLen64]; decide)
  have hd14 := at_disj_of_lt (a1 := 0x10008#64) (a2 := 0x10208#64)
    (bs1 := scalarToBytes i64 0x10100#64) (bs2 := scalarToBytes i64 nmPtr)
    (by rw [hLen64]; decide) (by rw [hLen64]; decide)
  have hd24 := at_disj_of_lt (a1 := 0x10108#64) (a2 := 0x10208#64)
    (bs1 := scalarToBytes i64 0x10200#64) (bs2 := scalarToBytes i64 nmPtr)
    (by rw [hLen64]; decide) (by rw [hLen64]; decide)
  have hd34 := at_disj_of_lt (a1 := 0x10120#64) (a2 := 0x10208#64)
    (bs1 := scalarToBytes i8 isu) (bs2 := scalarToBytes i64 nmPtr)
    (by rw [hLen8]; decide) (by rw [hLen64]; decide)
  have h1 := sep_union_of_inter_empty
    (P := LeanObjHdr.bytesRep.atPtr 0x10000#64 (lkMkCtorHdr 3 1 0))
    hd01 rfl (cell64_at_w 0x10008#64 0x10100#64)
  have h2 := sep_union_of_inter_empty (inter_union_left_empty hd02 hd12) h1
    (cell64_at_w 0x10108#64 0x10200#64)
  have h3 := sep_union_of_inter_empty
    (inter_union_left_empty (inter_union_left_empty hd03 hd13) hd23) h2
    (cell8_at_w 0x10120#64 isu)
  have h4 := sep_union_of_inter_empty
    (inter_union_left_empty (inter_union_left_empty (inter_union_left_empty hd04 hd14) hd24) hd34)
    h3 (cell64_at_w 0x10208#64 nmPtr)
  unfold witV3oGateMem; fperm h4

private theorem witV3Gate_exec (isu : BitVec 8) (nmPtr : BitVec 64) (rc : BitVec 32)
    (hWant : (if isu ≠ 0#8 then 0#32
      else if nmPtr = 0x10400#64 then 0#32
      else if roNameIsStr1Pure (lkNameToRo (witV3oGateNameOf nmPtr)) 3 0x0000000000007145 0 then
        0#32
      else if roNameIsStr1Pure (lkNameToRo (witV3oGateNameOf nmPtr)) 4 0x0000000000666649 0 then
        0#32
      else if roNameIsStr1Pure (lkNameToRo (witV3oGateNameOf nmPtr)) 9 0x7974706D656E6F4E 0 then
        0#32
      else if roNameIsStr1Pure (lkNameToRo (witV3oGateNameOf nmPtr)) 6 0x00000065736C6146 0 then
        0#32
      else 1#32) = rc) :
    Func.wp witV3oGateEnv lk_sf_v3o_check_std3_decl.body
      (0x1000#64, 0#64, 0x2000#64, 0x10000#64, ()) (witV3oGateMem isu nmPtr)
      (fun r m' => r = (rc, ()) ∧ m' = witV3oGateMem isu nmPtr) (fun _ _ _ _ => False) := by
  have hm := witV3Gate_sep isu nmPtr
  dsimp [lk_sf_v3o_check_std3_decl]; unfold Func.wp lk_sf_v3o_check_std3_decl_body
  c0_hsteps
  -- lk_is_scalar(0x10000) -> 0
  apply wp_call_of_spec
  dsimp only [witV3oGateEnv, vals, Arg.val]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
  dsimp only [cast_eq, lkIsScalarSpec]; rw [ite_eq_right (by decide)]; c0_hsteps
  -- lk_decl_kind(0x10000) -> 3
  apply wp_call_of_spec
  dsimp only [witV3oGateEnv, vals, Arg.val]
  rw [dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
  dsimp only [cast_eq, lkObjTagSpec]; rw [ite_eq_right (by decide)]
  refine ⟨lkMkCtorHdr 3 1 0,
    cell64 0x10008#64 0x10100#64 ⋆ cell64 0x10108#64 0x10200#64 ⋆
    cell (t := i8) 0x10120#64 isu ⋆ cell64 0x10208#64 nmPtr, by fperm hm, ?_⟩
  change wp _ _ _ _ _; dsimp only [cast_eq, lkMkCtorHdr]; c0_hsteps
  -- lk_ctor_get(0x10000, 0) -> 0x10100
  apply wp_call_of_spec
  dsimp only [witV3oGateEnv, vals, Arg.val]
  rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
  dsimp only [cast_eq, lkCtorGetSpec]
  refine ⟨0x10100#64,
    LeanObjHdr.bytesRep.atPtr 0x10000#64 (lkMkCtorHdr 3 1 0) ⋆ cell64 0x10108#64 0x10200#64 ⋆
    cell (t := i8) 0x10120#64 isu ⋆ cell64 0x10208#64 nmPtr, by fperm hm, ?_⟩
  c0_hsteps
  -- lk_is_scalar(0x10100) -> 0
  apply wp_call_of_spec
  dsimp only [witV3oGateEnv, vals, Arg.val]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
  dsimp only [cast_eq, lkIsScalarSpec]; rw [ite_eq_right (by decide)]; c0_hsteps
  -- lk_opaque_val_is_unsafe(0x10100) -> isu
  apply wp_call_of_spec
  dsimp only [witV3oGateEnv, vals, Arg.val]
  rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
      dite_eq_left ⟨rfl, rfl, rfl⟩]
  dsimp only [cast_eq, lkScalarU8GetSpec]
  refine ⟨isu,
    LeanObjHdr.bytesRep.atPtr 0x10000#64 (lkMkCtorHdr 3 1 0) ⋆ cell64 0x10008#64 0x10100#64 ⋆
    cell64 0x10108#64 0x10200#64 ⋆ cell64 0x10208#64 nmPtr, by fperm hm, ?_⟩
  by_cases hisu : isu ≠ 0#8
  · have hsw : isu.setWidth 32 ≠ 0#32 := by
      intro h; apply hisu; apply BitVec.eq_of_toNat_eq
      have h' := congrArg BitVec.toNat h
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h' ⊢
      have hlt : isu.toNat < 256 := isu.isLt; omega
    rw [ite_eq_left hisu] at hWant; subst hWant
    c0_hsteps; exact ⟨rfl, rfl⟩
  · have hisu0 : isu = 0#8 := Classical.not_not.mp hisu; subst hisu0
    rw [ite_eq_right (by decide)] at hWant; c0_hsteps
    -- lk_ctor_get(0x10100, 0) -> 0x10200
    apply wp_call_of_spec
    dsimp only [witV3oGateEnv, vals, Arg.val]
    rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
    dsimp only [cast_eq, lkCtorGetSpec]
    refine ⟨0x10200#64,
      LeanObjHdr.bytesRep.atPtr 0x10000#64 (lkMkCtorHdr 3 1 0) ⋆ cell64 0x10008#64 0x10100#64 ⋆
      cell (t := i8) 0x10120#64 0#8 ⋆ cell64 0x10208#64 nmPtr, by fperm hm, ?_⟩
    c0_hsteps
    -- lk_is_scalar(0x10200) -> 0
    apply wp_call_of_spec
    dsimp only [witV3oGateEnv, vals, Arg.val]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
    dsimp only [cast_eq, lkIsScalarSpec]; rw [ite_eq_right (by decide)]; c0_hsteps
    -- lk_ctor_get(0x10200, 0) -> nmPtr
    apply wp_call_of_spec
    dsimp only [witV3oGateEnv, vals, Arg.val]
    rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
    dsimp only [cast_eq, lkCtorGetSpec]
    refine ⟨nmPtr,
      LeanObjHdr.bytesRep.atPtr 0x10000#64 (lkMkCtorHdr 3 1 0) ⋆ cell64 0x10008#64 0x10100#64 ⋆
      cell64 0x10108#64 0x10200#64 ⋆ cell (t := i8) 0x10120#64 0#8, by fperm hm, ?_⟩
    c0_hsteps
    -- lk_sc_std_quot_tag(nmPtr)
    apply wp_call_of_spec
    dsimp only [witV3oGateEnv, vals, Arg.val]
    rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
        dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
    dsimp only [cast_eq]
    by_cases hq : nmPtr = 0x10400#64
    · subst hq; rw [ite_eq_left rfl] at hWant; subst hWant
      simp only [↓reduceIte]; c0_hsteps; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hq] at hWant; simp only [hq, ↓reduceIte]; c0_hsteps
      -- 4× lk_sc_name_is_str1
      apply wp_call_of_spec
      dsimp only [witV3oGateEnv, vals, Arg.val]
      rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
          dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
      dsimp only [cast_eq]
      by_cases h1 : roNameIsStr1Pure (lkNameToRo (witV3oGateNameOf nmPtr))
          3 0x0000000000007145 0 = true
      · rw [ite_eq_left h1] at hWant; subst hWant
        simp only [h1, ↓reduceIte]; c0_hsteps; exact ⟨rfl, rfl⟩
      · rw [ite_eq_right h1] at hWant; simp only [h1]; c0_hsteps
        apply wp_call_of_spec
        dsimp only [witV3oGateEnv, vals, Arg.val]
        rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
            dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
        dsimp only [cast_eq]
        by_cases h2 : roNameIsStr1Pure (lkNameToRo (witV3oGateNameOf nmPtr))
            4 0x0000000000666649 0 = true
        · rw [ite_eq_left h2] at hWant; subst hWant
          simp only [h2, ↓reduceIte]; c0_hsteps; exact ⟨rfl, rfl⟩
        · rw [ite_eq_right h2] at hWant; simp only [h2]; c0_hsteps
          apply wp_call_of_spec
          dsimp only [witV3oGateEnv, vals, Arg.val]
          rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
              dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
          dsimp only [cast_eq]
          by_cases h3 : roNameIsStr1Pure (lkNameToRo (witV3oGateNameOf nmPtr))
              9 0x7974706D656E6F4E 0 = true
          · rw [ite_eq_left h3] at hWant; subst hWant
            simp only [h3, ↓reduceIte]; c0_hsteps; exact ⟨rfl, rfl⟩
          · rw [ite_eq_right h3] at hWant; simp only [h3]; c0_hsteps
            apply wp_call_of_spec
            dsimp only [witV3oGateEnv, vals, Arg.val]
            rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
                dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
            dsimp only [cast_eq]
            by_cases h4 : roNameIsStr1Pure (lkNameToRo (witV3oGateNameOf nmPtr))
                6 0x00000065736C6146 0 = true
            · rw [ite_eq_left h4] at hWant; subst hWant
              simp only [h4, ↓reduceIte]; c0_hsteps; exact ⟨rfl, rfl⟩
            · rw [ite_eq_right h4] at hWant; subst hWant
              simp only [h4]; c0_hsteps; exact ⟨rfl, rfl⟩

private theorem witV3AllocMem_sep (fl : BitVec 64) :
    (cell64 0x10000#64 0x20000#64 ⋆ cell64 0x10008#64 0#64 ⋆
     cell64 0x10010#64 128#64 ⋆ cell64 0x10018#64 fl ⋆
     cell64 0x20000#64 0x30000#64)
      ((((((scalarToBytes i64 0x20000#64).At 0x10000#64).union
          ((scalarToBytes i64 0#64).At 0x10008#64)).union
         ((scalarToBytes i64 128#64).At 0x10010#64)).union
        ((scalarToBytes i64 fl).At 0x10018#64)).union
       ((scalarToBytes i64 0x30000#64).At 0x20000#64)) := by
  have hLen : ∀ v : BitVec 64, (scalarToBytes i64 v).length = 8 :=
    fun v => scalarToBytes_length i64 v
  have hd01 := at_disj_of_lt (a1 := 0x10000#64) (a2 := 0x10008#64)
    (bs1 := scalarToBytes i64 0x20000#64) (bs2 := scalarToBytes i64 0#64)
    (by rw [hLen]; decide) (by rw [hLen]; decide)
  have hd02 := at_disj_of_lt (a1 := 0x10000#64) (a2 := 0x10010#64)
    (bs1 := scalarToBytes i64 0x20000#64) (bs2 := scalarToBytes i64 128#64)
    (by rw [hLen]; decide) (by rw [hLen]; decide)
  have hd12 := at_disj_of_lt (a1 := 0x10008#64) (a2 := 0x10010#64)
    (bs1 := scalarToBytes i64 0#64) (bs2 := scalarToBytes i64 128#64)
    (by rw [hLen]; decide) (by rw [hLen]; decide)
  have hd03 := at_disj_of_lt (a1 := 0x10000#64) (a2 := 0x10018#64)
    (bs1 := scalarToBytes i64 0x20000#64) (bs2 := scalarToBytes i64 fl)
    (by rw [hLen]; decide) (by rw [hLen]; decide)
  have hd13 := at_disj_of_lt (a1 := 0x10008#64) (a2 := 0x10018#64)
    (bs1 := scalarToBytes i64 0#64) (bs2 := scalarToBytes i64 fl)
    (by rw [hLen]; decide) (by rw [hLen]; decide)
  have hd23 := at_disj_of_lt (a1 := 0x10010#64) (a2 := 0x10018#64)
    (bs1 := scalarToBytes i64 128#64) (bs2 := scalarToBytes i64 fl)
    (by rw [hLen]; decide) (by rw [hLen]; decide)
  have hd04 := at_disj_of_lt (a1 := 0x10000#64) (a2 := 0x20000#64)
    (bs1 := scalarToBytes i64 0x20000#64) (bs2 := scalarToBytes i64 0x30000#64)
    (by rw [hLen]; decide) (by rw [hLen]; decide)
  have hd14 := at_disj_of_lt (a1 := 0x10008#64) (a2 := 0x20000#64)
    (bs1 := scalarToBytes i64 0#64) (bs2 := scalarToBytes i64 0x30000#64)
    (by rw [hLen]; decide) (by rw [hLen]; decide)
  have hd24 := at_disj_of_lt (a1 := 0x10010#64) (a2 := 0x20000#64)
    (bs1 := scalarToBytes i64 128#64) (bs2 := scalarToBytes i64 0x30000#64)
    (by rw [hLen]; decide) (by rw [hLen]; decide)
  have hd34 := at_disj_of_lt (a1 := 0x10018#64) (a2 := 0x20000#64)
    (bs1 := scalarToBytes i64 fl) (bs2 := scalarToBytes i64 0x30000#64)
    (by rw [hLen]; decide) (by rw [hLen]; decide)
  have h1 := sep_union_of_inter_empty hd01 (cell64_at_w 0x10000#64 0x20000#64)
    (cell64_at_w 0x10008#64 0#64)
  have h2 := sep_union_of_inter_empty (inter_union_left_empty hd02 hd12) h1
    (cell64_at_w 0x10010#64 128#64)
  have h3 := sep_union_of_inter_empty
    (inter_union_left_empty (inter_union_left_empty hd03 hd13) hd23) h2
    (cell64_at_w 0x10018#64 fl)
  have h4 := sep_union_of_inter_empty
    (inter_union_left_empty (inter_union_left_empty (inter_union_left_empty hd04 hd14) hd24) hd34)
    h3 (cell64_at_w 0x20000#64 0x30000#64)
  fperm h4

private theorem witV3AdMem_sep :
    (cell (t := i32) 0x40048#64 0#32 ⋆ cell (t := i32) 0x50000#64 99#32) witV3oAdMem := by
  have hLen : ∀ v : BitVec 32, (scalarToBytes i32 v).length = 4 :=
    fun v => scalarToBytes_length i32 v
  have hd := at_disj_of_lt (a1 := 0x40048#64) (a2 := 0x50000#64)
    (bs1 := scalarToBytes i32 0#32) (bs2 := scalarToBytes i32 99#32)
    (by rw [hLen]; decide) (by rw [hLen]; decide)
  exact sep_union_of_inter_empty hd (cell32_at_w 0x40048#64 0#32) (cell32_at_w 0x50000#64 99#32)

private theorem witV3IndStMem_sep :
    (cell64 0x20010#64 0x30000#64 ⋆ cell (t := i32) 0x200A4#64 99#32 ⋆
     cell (t := i32) 0x40048#64 0#32) witV3IndStMem := by
  have hLen64 : (scalarToBytes i64 0x30000#64).length = 8 :=
    scalarToBytes_length i64 0x30000#64
  have hLen32 : ∀ v : BitVec 32, (scalarToBytes i32 v).length = 4 :=
    fun v => scalarToBytes_length i32 v
  have hd01 := at_disj_of_lt (a1 := 0x20010#64) (a2 := 0x200A4#64)
    (bs1 := scalarToBytes i64 0x30000#64) (bs2 := scalarToBytes i32 99#32)
    (by rw [hLen64]; decide) (by rw [hLen32]; decide)
  have hd02 := at_disj_of_lt (a1 := 0x20010#64) (a2 := 0x40048#64)
    (bs1 := scalarToBytes i64 0x30000#64) (bs2 := scalarToBytes i32 0#32)
    (by rw [hLen64]; decide) (by rw [hLen32]; decide)
  have hd12 := at_disj_of_lt (a1 := 0x200A4#64) (a2 := 0x40048#64)
    (bs1 := scalarToBytes i32 99#32) (bs2 := scalarToBytes i32 0#32)
    (by rw [hLen32]; decide) (by rw [hLen32]; decide)
  have h1 := sep_union_of_inter_empty hd01 (cell64_at_w 0x20010#64 0x30000#64)
    (cell32_at_w 0x200A4#64 99#32)
  have h2 := sep_union_of_inter_empty (inter_union_left_empty hd02 hd12) h1
    (cell32_at_w 0x40048#64 0#32)
  unfold witV3IndStMem; fperm h2

private theorem witBudSemAt_mono_v3 (Γ₁ Γ₂ : Env) (k : Nat) (hle : Env.le Γ₁ Γ₂) :
    Env.le (witBudSemAt Γ₁ k) (witBudSemAt Γ₂ k) := by
  induction k with
  | zero => exact fun _ _ _ _ _ _ _ ⟨hs, hn, h⟩ => ⟨hs, hn, hle _ _ _ _ _ _ _ h⟩
  | succ _ ih =>
    intro _ _ _ _ _ _ _ h; rcases h with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
    · exact Or.inl (ih _ _ _ _ _ _ _ h1)
    · exact Or.inr ⟨f, hf, rfl, rfl, rfl, wp_env_mono ih (f.body Val Cont _) _ hwp⟩

private theorem witBudSemAt_bmono_v3 (Γ₀ : Env) (k₁ k₂ : Nat) (hle : k₁ ≤ k₂) :
    Env.le (witBudSemAt Γ₀ k₁) (witBudSemAt Γ₀ k₂) := by
  induction k₂ with
  | zero => cases Nat.le_zero.mp hle; exact fun _ _ _ _ _ _ _ h => h
  | succ _ ih =>
    exact (Nat.le_succ_iff.mp hle).elim
      (fun h _ _ _ _ _ _ _ hx => Or.inl (ih h _ _ _ _ _ _ _ hx))
      fun he => he ▸ fun _ _ _ _ _ _ _ hx => hx

private theorem witBudSemAt_xMono_v3 (Γ₀ : Env) (hx : EnvXMono Γ₀) :
    ∀ k, EnvXMono (witBudSemAt Γ₀ k)
  | 0 => fun _ _ _ _ _ _ _ _ hE ⟨hs, hn, h⟩ => ⟨hs, hn, hx _ _ _ _ _ _ _ _ hE h⟩
  | k + 1 => fun _ _ _ _ _ _ _ _ hE h => by
    rcases h with h1 | ⟨g, hg, rfl, rfl, rfl, hwp⟩
    · exact Or.inl (witBudSemAt_xMono_v3 Γ₀ hx k _ _ _ _ _ _ _ _ hE h1)
    · exact Or.inr ⟨g, hg, rfl, rfl, rfl, wp_mono (fun _ _ hq => hq) hE (g.body Val Cont _) _ hwp⟩

private theorem witV3StackApi :
    SfL2BudgetApi witStackSemL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      2048 0 8388608 witStackSemAt where
  hmono Γ₁ Γ₂ k hle := witBudSemAt_mono_v3 Γ₁ Γ₂ (k / 2048) hle
  hbmono Γ₀ k₁ k₂ hle := witBudSemAt_bmono_v3 Γ₀ (k₁ / 2048) (k₂ / 2048) (Nat.div_le_div_right hle)
  hsem _ _ _ _ _ _ _ _ h := h
  hext Γ₀ k _ _ _ hsig hnin _ _ _ _ h := by
    unfold witStackSemAt
    induction (k / 2048) with
    | zero => exact ⟨hsig, hnin, h⟩
    | succ _ ih => exact Or.inl ih
  hstep Γ₀ k f hf _ hsc _ xs m Q X hwp := by
    unfold witStackSemAt at hwp ⊢
    have hdiv : k / 2048 = (k - 2048) / 2048 + 1 := by omega
    rw [hdiv]; exact Or.inr ⟨f, hf, rfl, rfl, rfl, hwp⟩

private theorem witV3Stack_disj {xs ys : List String} {p : String → Bool}
    (hb : xs.all (fun s => p s && !ys.contains s) = true) :
    ∀ a ∈ xs, ∀ b ∈ ys, a ≠ b := fun a ha b hbM heq => by
  subst heq; have h1 := List.all_eq_true.mp hb a ha
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  rw [List.contains_iff_mem.mpr hbM] at h1; cases h1.2

private theorem witV3StackL2Mod_fns_eq :
    witBudL2Mod.fns = (sccOrder lkSfTcEngine_fns).flatten := by
  simp only [witBudL2Mod]

private theorem witV3Stack_l2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ witBudL2Mod.fns := by
  rw [witV3StackL2Mod_fns_eq]
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  intro f hf; obtain ⟨g, hg, hgnm⟩ := List.mem_map.mp
    (List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf)))
  have hEq : ∀ {fs : List Fn}, (fs.map Fn.name).Nodup → ∀ {a b}, a ∈ fs → b ∈ fs →
      a.name = b.name → a = b := by
    intro fs hnd; induction fs with | nil => exact fun ha => nomatch ha | cons _ _ ih =>
      rw [List.map_cons, List.nodup_cons] at hnd; intro a b ha hb hnm
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact (hnd.1 (hnm ▸ List.mem_map_of_mem hb')).elim
      · exact (hnd.1 (hnm.symm ▸ List.mem_map_of_mem ha')).elim
      · exact ih hnd.2 ha' hb' hnm
  exact hEq (listNodup_nodup hS.2) (mem_of_mem_sccOrder_flatten hg) hf hgnm ▸ hg

private theorem witV3StackDeps :
    Sf5StageCanonDeps lkSfRtLiveMod witBudL2Mod witBudL2Mod witStackSemL2 witStackSemL2 where
  hL1Wf := lkSfRtLive_fns_wf
  hL2PlainNames := congrArg (List.map Fn.name) witV3StackL2Mod_fns_eq
  hL2Names := congrArg (List.map Fn.name) witV3StackL2Mod_fns_eq
  hAllNodup := by
    rw [witV3StackL2Mod_fns_eq]
    have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
    have hD := sfBudSccCovers_b.2; simp only [sfCheckDisj5, Bool.and_eq_true] at hD
    have hNotLive : ∀ {s}, sfLiveTree.mem s = false → s ∉ lkSfRtLiveMod.fns.map Fn.name :=
      fun hf hm => by
        obtain ⟨f, hfm, rfl⟩ := List.mem_map.mp hm
        have h1 := List.all_eq_true.mp hD.1.1.1.1.1.1.1 f.name
          (List.contains_iff_mem.mp (List.mem_filter.mp hfm).2); rw [hf] at h1; cases h1
    have hSub2 : ∀ s ∈ (sccOrder lkSfTcEngine_fns).flatten.map Fn.name,
        s ∈ lkSfTcEngine_fns.map Fn.name := fun _ hs => let ⟨_, hf, hEq⟩ := List.mem_map.mp hs
      hEq ▸ List.mem_map_of_mem (mem_of_mem_sccOrder_flatten hf)
    have h3ab := List.nodup_append.mpr
      ⟨sfAddIndLayer3a_nodup, listNodup_nodup hD.1.1.1.1.2, witV3Stack_disj hD.1.2⟩
    have h23 := List.nodup_append.mpr
      ⟨listNodup_nodup hS.1.2, h3ab,
        fun a ha b hb => witV3Stack_disj hD.1.1.2 a (hSub2 a ha) b hb⟩
    have h1b23 := List.nodup_append.mpr ⟨listNodup_nodup hD.1.1.1.1.1.2, h23, fun a ha b hb =>
      witV3Stack_disj hD.1.1.1.2 a ha b (by
        simp only [List.mem_append] at hb ⊢; rcases hb with h2 | h3a | h3b
        · exact Or.inl (Or.inl (hSub2 b h2))
        · exact Or.inl (Or.inr h3a)
        · exact Or.inr h3b)⟩
    have hL {xs ys : List String} (h : (xs.all fun s => !sfLiveTree.mem s && !ys.contains s) = true)
        {a} (ha : a ∈ xs) : sfLiveTree.mem a = false := by
      have h1 := List.all_eq_true.mp h a ha
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1; exact h1.1
    have hAll := List.nodup_append.mpr ⟨UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup, h1b23,
      fun a ha b hb heq => by
        subst heq; simp only [List.mem_append] at hb; rcases hb with h1b | h2 | h3a | h3b
        · exact hNotLive (hL hD.1.1.1.2 h1b) ha
        · exact hNotLive (hL hD.1.1.2 (hSub2 a h2)) ha
        · exact hNotLive (hL hD.1.2 h3a) ha
        · exact hNotLive (by simpa using List.all_eq_true.mp hD.2 a h3b) ha⟩
    simpa only [lkSfRtLiveMod, lkSfIndLayerMod, List.append_assoc] using hAll
  hSemPlainMono _ _ h := witBudSemAt_mono_v3 _ _ _ h
  hSemPlainXMono _ h := witBudSemAt_xMono_v3 _ h _
  hSemMono _ _ h := witBudSemAt_mono_v3 _ _ _ h
  hSemXMono _ h := witBudSemAt_xMono_v3 _ h _

private theorem witV3o_part3_exec :
    let mOom : Mem 64 := (scalarToBytes i32 0#32).At 0x50000#64
    Func.wp witV3oExecEnv lk_sf_v3o_alloc_tc.body
        (0x10000#64, 0x2000#64, 0#64, 1#32, ()) witV3oAllocMem
        (fun r m' => r = (0x40000#64, ()) ∧ m' = witV3oAllocMem) (fun _ _ _ _ => False) ∧
    Func.wp witV3oExecEnv lk_sf_v3o_ad_check.body
        (0x10000#64, 0x2000#64, 1#32, 0x3000#64, 0x4000#64, 0x50000#64, ()) witV3oAdMem
        (fun r m' => r = (0x70000#64, ()) ∧
          (cell (t := i32) 0x40048#64 0#32 ⋆ cell (t := i32) 0x50000#64 0#32) m')
        (fun _ _ _ _ => False) ∧
    Func.wp witV3oExecEnv lk_sf_v3o_ad_ensure_sort.body
        (0x10000#64, 0x2000#64, 1#32, 0x3000#64, 0x4000#64, 0x50000#64, ()) witV3oAdMem
        (fun r m' => r = (0x70000#64, ()) ∧
          (cell (t := i32) 0x40048#64 0#32 ⋆ cell (t := i32) 0x50000#64 0#32) m')
        (fun _ _ _ _ => False) ∧
    Func.wp witV3oExecEnv lk_sf_v3o_ad_is_prop.body
        (0x10000#64, 0x2000#64, 1#32, 0x3000#64, 0x50000#64, ()) witV3oAdMem
        (fun r m' => r = (1#32, ()) ∧
          (cell (t := i32) 0x40048#64 0#32 ⋆ cell (t := i32) 0x50000#64 0#32) m')
        (fun _ _ _ _ => False) ∧
    Func.wp witV3oExecEnv lk_sf_v3o_ad_is_def_eq.body
        (0x10000#64, 0x2000#64, 1#32, 0x3000#64, 0x4000#64, 0x50000#64, ()) witV3oAdMem
        (fun r m' => r = (1#32, ()) ∧
          (cell (t := i32) 0x40048#64 0#32 ⋆ cell (t := i32) 0x50000#64 0#32) m')
        (fun _ _ _ _ => False) ∧
    Func.wp witV3oOomEnv lk_sf_v3o_ad_check.body
        (0x10000#64, 0x2000#64, 1#32, 0x3000#64, 0x4000#64, 0x50000#64, ()) mOom
        (fun r m' => r = (0#64, ()) ∧ cell (t := i32) 0x50000#64 15#32 m')
        (fun _ _ _ _ => False) ∧
    Func.wp witV3oOomEnv lk_sf_v3o_ad_is_def_eq.body
        (0x10000#64, 0x2000#64, 1#32, 0x3000#64, 0x4000#64, 0x50000#64, ()) mOom
        (fun r m' => r = (2#32, ()) ∧ cell (t := i32) 0x50000#64 15#32 m')
        (fun _ _ _ _ => False) := by
  let S_sy : Spec [i64, i64] [] := fun _ m Q _ => Q () m
  let S_ma : Spec [i64, i64] [i64] := fun a m Q _ => a.2.1 = 120#64 ∧ Q (0x40000#64, ()) m
  let S_inO : Spec [i64, i64, i32, i64, i64, i64] [] := fun a m Q _ =>
    a.1 = 0x40000#64 ∧ a.2.2.2.1 = 128#64 ∧ a.2.2.2.2.1 = 262144#64 ∧ Q () m
  let S_alOk : Spec [i64, i64, i64, i32] [i64] := fun _ m Q _ => Q (0x40000#64, ()) m
  let S_opE : Spec [i64, i64, i64] [i64] := fun _ m Q _ => Q (0x70000#64, ()) m
  let S_opP : Spec [i64, i64] [i32] := fun _ m Q _ => Q (1#32, ()) m
  let S_opD : Spec [i64, i64, i64] [i32] := fun _ m Q _ => Q (1#32, ()) m
  let S_fr : Spec [i64] [] := fun _ m Q _ => Q () m
  have hSyM : SpecMono S_sy := fun _ _ _ _ _ _ h hi => hi _ _ h
  have hMaM : SpecMono S_ma := fun _ _ _ _ _ _ h hi => ⟨h.1, hi _ _ h.2⟩
  have hInOM : SpecMono S_inO := fun _ _ _ _ _ _ h hi => ⟨h.1, h.2.1, h.2.2.1, hi _ _ h.2.2.2⟩
  have hAlOkM : SpecMono S_alOk := fun _ _ _ _ _ _ h hi => hi _ _ h
  have hOpEM : SpecMono S_opE := fun _ _ _ _ _ _ h hi => hi _ _ h
  have hOpPM : SpecMono S_opP := fun _ _ _ _ _ _ h hi => hi _ _ h
  have hOpDM : SpecMono S_opD := fun _ _ _ _ _ _ h hi => hi _ _ h
  have hFrM : SpecMono S_fr := fun _ _ _ _ _ _ h hi => hi _ _ h
  have hV3oAlloc : Func.wp witV3oExecEnv lk_sf_v3o_alloc_tc.body
      (0x10000#64, 0x2000#64, 0#64, 1#32, ()) witV3oAllocMem
      (fun r m' => r = (0x40000#64, ()) ∧ m' = witV3oAllocMem) (fun _ _ _ _ => False) := by
    refine lk_sf_v3o_alloc_tc_wp witV3oExecEnv hSyM hMaM hInOM
      (fun _ _ _ _ h => by dsimp only [witV3oExecEnv]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]; exact h)
      (fun _ _ _ _ h => by
        dsimp only [witV3oExecEnv]; rw [dite_eq_right (by decide),
          dite_eq_left ⟨rfl, rfl, rfl⟩]; exact h)
      (fun _ _ _ _ h => by
        dsimp only [witV3oExecEnv]
        rw [dite_eq_right (by decide), dite_eq_right (by decide),
          dite_eq_left ⟨rfl, rfl, rfl⟩]; exact h)
      (fun _ _ _ _ h => by
        dsimp only [witV3oExecEnv]
        rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
            dite_eq_left ⟨rfl, rfl, rfl⟩]
        exact h) _ _ _ _ ?_
    dsimp only [lkSfV3AllocTcSpec, S_sy, S_ma, S_inO, lkCps]
    rw [ite_eq_right (by decide)]
    have hM := witV3AllocMem_sep 262144#64
    refine ⟨0x20000#64, cell64 0x10008#64 0#64 ⋆ cell64 0x10010#64 128#64 ⋆
      cell64 0x10018#64 262144#64 ⋆ cell64 0x20000#64 0x30000#64,
      by unfold witV3oAllocMem; fperm hM, ?_⟩
    rw [ite_eq_right (by decide)]
    refine ⟨0x30000#64, cell64 0x10000#64 0x20000#64 ⋆ cell64 0x10008#64 0#64 ⋆
      cell64 0x10010#64 128#64 ⋆ cell64 0x10018#64 262144#64,
      by unfold witV3oAllocMem; fperm hM, rfl, ?_⟩
    rw [ite_eq_right (by decide)]
    refine ⟨0#64, 128#64, 262144#64, cell64 0x10000#64 0x20000#64 ⋆ cell64 0x20000#64 0x30000#64,
      by unfold witV3oAllocMem; fperm hM, rfl, by decide, by decide, ?_⟩
    rw [ite_eq_left rfl]; exact ⟨rfl, rfl⟩
  have hAlExec : witV3oExecEnv.Has "lk_sf_v3o_alloc_tc" S_alOk := fun _ _ _ _ h => by
    dsimp only [witV3oExecEnv]
    rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
      dite_eq_right (by decide),
        dite_eq_left ⟨rfl, rfl, rfl⟩]; exact h
  have hMapExec : witV3oExecEnv.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec := by
    rintro ⟨te, ⟨⟩⟩ m Q _ h; dsimp only [witV3oExecEnv]
    rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
      dite_eq_right (by decide),
        dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
          dite_eq_right (by decide),
        dite_eq_left ⟨rfl, rfl, rfl⟩]; exact h
  have hFrExec : witV3oExecEnv.Has "lk_sf_v2_free_tc" S_fr := fun _ _ _ _ h => by
    dsimp only [witV3oExecEnv]
    rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
      dite_eq_right (by decide),
        dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
          dite_eq_right (by decide),
        dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]; exact h
  have hAdChk : Func.wp witV3oExecEnv lk_sf_v3o_ad_check.body
      (0x10000#64, 0x2000#64, 1#32, 0x3000#64, 0x4000#64, 0x50000#64, ()) witV3oAdMem
      (fun r m' => r = (0x70000#64, ()) ∧
        (cell (t := i32) 0x40048#64 0#32 ⋆ cell (t := i32) 0x50000#64 0#32) m')
      (fun _ _ _ _ => False) := by
    refine lk_sf_v3o_ad_check_wp witV3oExecEnv hAlOkM hOpEM hFrM hAlExec
      (fun _ _ _ _ h => by
        dsimp only [witV3oExecEnv]
        rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
          dite_eq_right (by decide),
            dite_eq_right (by decide), dite_eq_left ⟨Or.inl rfl, rfl, rfl⟩]; exact h)
      hMapExec hFrExec _ _ _ _ ?_
    dsimp only [lkSfAdExprCbSpec, S_alOk, S_opE, S_fr, lkCps, sfWriteOptU32]
    rw [ite_eq_right (by decide)]
    refine ⟨0#32, cell (t := i32) 0x50000#64 99#32, witV3AdMem_sep, ?_⟩
    rw [ite_eq_right (by decide)]
    exact ⟨99#32, cell (t := i32) 0x40048#64 0#32, by fperm witV3AdMem_sep,
      fun m' hm' => ⟨rfl, by fperm hm'⟩⟩
  have hAdEs : Func.wp witV3oExecEnv lk_sf_v3o_ad_ensure_sort.body
      (0x10000#64, 0x2000#64, 1#32, 0x3000#64, 0x4000#64, 0x50000#64, ()) witV3oAdMem
      (fun r m' => r = (0x70000#64, ()) ∧
        (cell (t := i32) 0x40048#64 0#32 ⋆ cell (t := i32) 0x50000#64 0#32) m')
      (fun _ _ _ _ => False) := by
    refine lk_sf_v3o_ad_ensure_sort_wp witV3oExecEnv hAlOkM hOpEM hFrM hAlExec
      (fun _ _ _ _ h => by
        dsimp only [witV3oExecEnv]
        rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
          dite_eq_right (by decide),
            dite_eq_right (by decide), dite_eq_left ⟨Or.inr rfl, rfl, rfl⟩]; exact h)
      hMapExec hFrExec _ _ _ _ ?_
    dsimp only [lkSfAdExprCbSpec, S_alOk, S_opE, S_fr, lkCps, sfWriteOptU32]
    rw [ite_eq_right (by decide)]
    refine ⟨0#32, cell (t := i32) 0x50000#64 99#32, witV3AdMem_sep, ?_⟩
    rw [ite_eq_right (by decide)]
    exact ⟨99#32, cell (t := i32) 0x40048#64 0#32, by fperm witV3AdMem_sep,
      fun m' hm' => ⟨rfl, by fperm hm'⟩⟩
  have hAdIp : Func.wp witV3oExecEnv lk_sf_v3o_ad_is_prop.body
      (0x10000#64, 0x2000#64, 1#32, 0x3000#64, 0x50000#64, ()) witV3oAdMem
      (fun r m' => r = (1#32, ()) ∧
        (cell (t := i32) 0x40048#64 0#32 ⋆ cell (t := i32) 0x50000#64 0#32) m')
      (fun _ _ _ _ => False) := by
    refine lk_sf_v3o_ad_is_prop_wp witV3oExecEnv hAlOkM hOpPM hFrM hAlExec
      (fun _ _ _ _ h => by
        dsimp only [witV3oExecEnv]
        rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
          dite_eq_right (by decide),
            dite_eq_right (by decide), dite_eq_right (by decide),
              dite_eq_left ⟨rfl, rfl, rfl⟩]; exact h)
      hMapExec hFrExec _ _ _ _ ?_
    dsimp only [lkSfV3oAdIsPropSpec, S_alOk, S_opP, S_fr, lkCps, sfWriteOptU32]
    rw [ite_eq_right (by decide)]
    refine ⟨0#32, cell (t := i32) 0x50000#64 99#32, witV3AdMem_sep, ?_⟩
    rw [ite_eq_right (by decide)]
    exact ⟨99#32, cell (t := i32) 0x40048#64 0#32, by fperm witV3AdMem_sep,
      fun m' hm' => ⟨rfl, by fperm hm'⟩⟩
  have hAdDe : Func.wp witV3oExecEnv lk_sf_v3o_ad_is_def_eq.body
      (0x10000#64, 0x2000#64, 1#32, 0x3000#64, 0x4000#64, 0x50000#64, ()) witV3oAdMem
      (fun r m' => r = (1#32, ()) ∧
        (cell (t := i32) 0x40048#64 0#32 ⋆ cell (t := i32) 0x50000#64 0#32) m')
      (fun _ _ _ _ => False) := by
    refine lk_sf_v3o_ad_is_def_eq_wp witV3oExecEnv hAlOkM hOpDM hFrM hAlExec
      (fun _ _ _ _ h => by
        dsimp only [witV3oExecEnv]
        rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
          dite_eq_right (by decide),
            dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
            dite_eq_left ⟨rfl, rfl, rfl⟩]; exact h)
      hMapExec hFrExec _ _ _ _ ?_
    dsimp only [lkSfV3oAdIsDefEqSpec, S_alOk, S_opD, S_fr, lkCps, sfWriteOptU32]
    rw [ite_eq_right (by decide)]
    refine ⟨0#32, cell (t := i32) 0x50000#64 99#32, witV3AdMem_sep, ?_⟩
    rw [ite_eq_right (by decide)]
    exact ⟨99#32, cell (t := i32) 0x40048#64 0#32, by fperm witV3AdMem_sep,
      fun m' hm' => ⟨rfl, by fperm hm'⟩⟩
  -- OOM checks on `witV3oOomEnv`
  let S_al0 : Spec [i64, i64, i64, i32] [i64] := fun _ m Q _ => Q (0#64, ()) m
  have hmOom : (cell (t := i32) 0x50000#64 0#32 ⋆ emp)
      ((scalarToBytes i32 0#32).At 0x50000#64) := by
    rw [Std.ExtHashMap.sep_emp]; exact cell32_at_w 0x50000#64 0#32
  have hOomAl : witV3oOomEnv.Has "lk_sf_v3o_alloc_tc" S_al0 := fun _ _ _ _ h => by
    dsimp only [witV3oOomEnv]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]; exact h
  have hOomMap : witV3oOomEnv.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec := by
    rintro ⟨te, ⟨⟩⟩ m Q _ h; dsimp only [witV3oOomEnv]
    rw [dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]; exact h
  have hOomChk : Func.wp witV3oOomEnv lk_sf_v3o_ad_check.body
      (0x10000#64, 0x2000#64, 1#32, 0x3000#64, 0x4000#64, 0x50000#64, ())
      ((scalarToBytes i32 0#32).At 0x50000#64)
      (fun r m' => r = (0#64, ()) ∧ cell (t := i32) 0x50000#64 15#32 m')
      (fun _ _ _ _ => False) := by
    refine lk_sf_v3o_ad_check_wp witV3oOomEnv (S_alloc := S_al0)
      (S_op := fun _ _ _ _ => False) (S_free := fun _ _ _ _ => False)
      (fun _ _ _ _ _ _ h hi => hi _ _ h) (fun _ _ _ _ _ _ h _ => h.elim)
      (fun _ _ _ _ _ _ h _ => h.elim) hOomAl (fun _ _ _ _ h => h.elim) hOomMap
      (fun _ _ _ _ h => h.elim) _ _ _ _ ?_
    dsimp only [lkSfAdExprCbSpec, S_al0, lkCps, sfWriteOptU32]
    rw [ite_eq_left rfl, ite_eq_right (by decide)]
    exact ⟨0#32, emp, hmOom, fun m1 h1 => ⟨rfl, by rwa [Std.ExtHashMap.sep_emp] at h1⟩⟩
  have hOomDe : Func.wp witV3oOomEnv lk_sf_v3o_ad_is_def_eq.body
      (0x10000#64, 0x2000#64, 1#32, 0x3000#64, 0x4000#64, 0x50000#64, ())
      ((scalarToBytes i32 0#32).At 0x50000#64)
      (fun r m' => r = (2#32, ()) ∧ cell (t := i32) 0x50000#64 15#32 m')
      (fun _ _ _ _ => False) := by
    refine lk_sf_v3o_ad_is_def_eq_wp witV3oOomEnv (S_alloc := S_al0)
      (S_op := fun _ _ _ _ => False) (S_free := fun _ _ _ _ => False)
      (fun _ _ _ _ _ _ h hi => hi _ _ h) (fun _ _ _ _ _ _ h _ => h.elim)
      (fun _ _ _ _ _ _ h _ => h.elim) hOomAl (fun _ _ _ _ h => h.elim) hOomMap
      (fun _ _ _ _ h => h.elim) _ _ _ _ ?_
    dsimp only [lkSfV3oAdIsDefEqSpec, S_al0, lkCps, sfWriteOptU32]
    rw [ite_eq_left rfl, ite_eq_right (by decide)]
    exact ⟨0#32, emp, hmOom, fun m1 h1 => ⟨rfl, by rwa [Std.ExtHashMap.sep_emp] at h1⟩⟩
  exact ⟨hV3oAlloc, hAdChk, hAdEs, hAdIp, hAdDe, hOomChk, hOomDe⟩

private theorem witV3Ind_part4_exec :
    Func.wp witV3IndExecEnv lk_sf_v3_alloc_tc_budget.body
        (0x10000#64, 0x2000#64, 0#64, 1#32, ()) witV3IndAllocMem
        (fun r m' => r = (0x40000#64, ()) ∧ m' = witV3IndAllocMem) (fun _ _ _ _ => False) ∧
    Func.wp witV3IndExecEnv SimpleInductV3.lk_v2_ind_tc_whnf.body
        (0x20000#64, 0x3000#64, ()) witV3IndStMem
        (fun r m' => r = (0x70000#64, ()) ∧
          (cell64 0x20010#64 0x30000#64 ⋆ cell (t := i32) 0x200A4#64 0#32 ⋆
           cell (t := i32) 0x40048#64 0#32) m') (fun _ _ _ _ => False) ∧
    Func.wp witV3IndExecEnv SimpleInductV3.lk_v2_ind_tc_infer.body
        (0x20000#64, 0x3000#64, ()) witV3IndStMem
        (fun r m' => r = (0x70000#64, ()) ∧
          (cell64 0x20010#64 0x30000#64 ⋆ cell (t := i32) 0x200A4#64 0#32 ⋆
           cell (t := i32) 0x40048#64 0#32) m') (fun _ _ _ _ => False) ∧
    Func.wp witV3IndExecEnv SimpleInductV3.lk_v2_ind_tc_check.body
        (0x20000#64, 0x3000#64, 0x4000#64, ()) witV3IndStMem
        (fun r m' => r = (0x70000#64, ()) ∧
          (cell64 0x20010#64 0x30000#64 ⋆ cell (t := i32) 0x200A4#64 0#32 ⋆
           cell (t := i32) 0x40048#64 0#32) m') (fun _ _ _ _ => False) ∧
    Func.wp witV3IndExecEnv SimpleInductV3.lk_v2_ind_tc_ensure_sort.body
        (0x20000#64, 0x3000#64, ()) witV3IndStMem
        (fun r m' => r = (0x70000#64, ()) ∧
          (cell64 0x20010#64 0x30000#64 ⋆ cell (t := i32) 0x200A4#64 0#32 ⋆
           cell (t := i32) 0x40048#64 0#32) m') (fun _ _ _ _ => False) ∧
    Func.wp witV3IndExecEnv SimpleInductV3.lk_v2_ind_tc_is_def_eq.body
        (0x20000#64, 0x3000#64, 0x4000#64, ()) witV3IndStMem
        (fun r m' => r = (1#32, ()) ∧
          (cell64 0x20010#64 0x30000#64 ⋆ cell (t := i32) 0x200A4#64 0#32 ⋆
           cell (t := i32) 0x40048#64 0#32) m') (fun _ _ _ _ => False) := by
  let S_sy : Spec [i64, i64] [] := fun _ m Q _ => Q () m
  let S_ma : Spec [i64, i64] [i64] := fun a m Q _ => a.2.1 = 120#64 ∧ Q (0x40000#64, ()) m
  have hSyM : SpecMono S_sy := fun _ _ _ _ _ _ h hi => hi _ _ h
  have hMaM : SpecMono S_ma := fun _ _ _ _ _ _ h hi => ⟨h.1, hi _ _ h.2⟩
  let S_inI : Spec [i64, i64, i32, i64, i64, i64] [] := fun a m Q _ =>
    a.1 = 0x40000#64 ∧ a.2.2.2.1 = 128#64 ∧ a.2.2.2.2.1 = 65536#64 ∧ Q () m
  have hInIM : SpecMono S_inI := fun _ _ _ _ _ _ h hi => ⟨h.1, h.2.1, h.2.2.1, hi _ _ h.2.2.2⟩
  have hIndAlloc : Func.wp witV3IndExecEnv lk_sf_v3_alloc_tc_budget.body
      (0x10000#64, 0x2000#64, 0#64, 1#32, ()) witV3IndAllocMem
      (fun r m' => r = (0x40000#64, ()) ∧ m' = witV3IndAllocMem) (fun _ _ _ _ => False) := by
    refine lk_sf_v3_alloc_tc_budget_wp witV3IndExecEnv hSyM hMaM hInIM
      (fun _ _ _ _ h => by dsimp only [witV3IndExecEnv]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]; exact h)
      (fun _ _ _ _ h => by
        dsimp only [witV3IndExecEnv]; rw [dite_eq_right (by decide),
          dite_eq_left ⟨rfl, rfl, rfl⟩]; exact h)
      (fun _ _ _ _ h => by
        dsimp only [witV3IndExecEnv]
        rw [dite_eq_right (by decide), dite_eq_right (by decide),
          dite_eq_left ⟨rfl, rfl, rfl⟩]; exact h)
      (fun _ _ _ _ h => by
        dsimp only [witV3IndExecEnv]
        rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
            dite_eq_left ⟨rfl, rfl, rfl⟩]
        exact h) _ _ _ _ ?_
    dsimp only [lkSfV3AllocTcSpec, S_sy, S_ma, S_inI, lkCps]
    rw [ite_eq_right (by decide)]
    have hM := witV3AllocMem_sep 65536#64
    refine ⟨0x20000#64, cell64 0x10008#64 0#64 ⋆ cell64 0x10010#64 128#64 ⋆
      cell64 0x10018#64 65536#64 ⋆ cell64 0x20000#64 0x30000#64,
      by unfold witV3IndAllocMem; fperm hM, ?_⟩
    rw [ite_eq_right (by decide)]
    refine ⟨0x30000#64, cell64 0x10000#64 0x20000#64 ⋆ cell64 0x10008#64 0#64 ⋆
      cell64 0x10010#64 128#64 ⋆ cell64 0x10018#64 65536#64,
      by unfold witV3IndAllocMem; fperm hM, rfl, ?_⟩
    rw [ite_eq_right (by decide)]
    refine ⟨0#64, 128#64, 65536#64, cell64 0x10000#64 0x20000#64 ⋆ cell64 0x20000#64 0x30000#64,
      by unfold witV3IndAllocMem; fperm hM, rfl, by decide, by decide, ?_⟩
    rw [ite_eq_left rfl]; exact ⟨rfl, rfl⟩
  have hSubSelf : v2EnvSub witV3IndExecEnv witV3IndExecEnv := fun _ _ _ _ _ _ _ h => h
  have hIC : ∀ {f : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs}
      (r : Tup Val bs),
      witV3IndExecEnv f as bs xs m (fun r' m' => r' = r ∧ m' = m) (fun _ _ _ _ => False) →
      Q r m → v2Call witV3IndExecEnv f as bs xs Q m :=
    fun {_ _ _ _ m _} r h hk => ⟨fun r' m' => r' = r ∧ m' = m, h, fun _ _ ⟨hr, hm⟩ => hr ▸ hm ▸ hk⟩
  have hAlInd : ∀ {xs m},
      witV3IndExecEnv "lk_sf_v3_alloc_tc_budget" [i64, i64, i64, i32] [i64] xs m
        (fun r' m' => r' = (0x40000#64, ()) ∧ m' = m) (fun _ _ _ _ => False) := by
    intro _ _; dsimp only [witV3IndExecEnv]
    rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
        dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
    exact ⟨rfl, rfl⟩
  have hFrInd : ∀ {xs m},
      witV3IndExecEnv "lk_sf_v2_free_tc" [i64] [] xs m
        (fun r' m' => r' = () ∧ m' = m) (fun _ _ _ _ => False) := by
    intro _ _; dsimp only [witV3IndExecEnv]
    rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
        dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
        dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
    exact ⟨rfl, rfl⟩
  have hIndWhnf : Func.wp witV3IndExecEnv SimpleInductV3.lk_v2_ind_tc_whnf.body
      (0x20000#64, 0x3000#64, ()) witV3IndStMem
      (fun r m' => r = (0x70000#64, ()) ∧
        (cell64 0x20010#64 0x30000#64 ⋆ cell (t := i32) 0x200A4#64 0#32 ⋆
         cell (t := i32) 0x40048#64 0#32) m') (fun _ _ _ _ => False) := by
    refine lk_v3_ind_tc_whnf_wp hSubSelf _ _ _ _ ?_
    dsimp only [v3IndTcWhnfSpec, v3IndTcExprWrapSpec, v2Wr32, v2Rd64, v2Rd32, v2Call1, v2Call0,
      v2IndTcExprTail]
    refine ⟨99#32, cell64 0x20010#64 0x30000#64 ⋆ cell (t := i32) 0x40048#64 0#32,
      by fperm witV3IndStMem_sep,
      fun m0 hm0 => ⟨0x30000#64, cell (t := i32) 0x200A4#64 0#32 ⋆ cell (t := i32) 0x40048#64 0#32,
        by fperm hm0, hIC (0x40000#64, ()) hAlInd ?_⟩⟩
    rw [ite_eq_right (by decide)]
    refine hIC (0x70000#64, ()) (by
      dsimp only [witV3IndExecEnv]
      rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
          dite_eq_right (by decide), dite_eq_right (by decide),
          dite_eq_left ⟨Or.inl rfl, rfl, rfl⟩]
      exact ⟨rfl, rfl⟩)
      ⟨0#32, cell64 0x20010#64 0x30000#64 ⋆ cell (t := i32) 0x200A4#64 0#32, by fperm hm0,
        hIC () hFrInd (by
          dsimp only [v2IndTcExprTail]; rw [ite_eq_right (by decide)]; exact ⟨rfl, by fperm hm0⟩)⟩
  have hIndInf : Func.wp witV3IndExecEnv SimpleInductV3.lk_v2_ind_tc_infer.body
      (0x20000#64, 0x3000#64, ()) witV3IndStMem
      (fun r m' => r = (0x70000#64, ()) ∧
        (cell64 0x20010#64 0x30000#64 ⋆ cell (t := i32) 0x200A4#64 0#32 ⋆
         cell (t := i32) 0x40048#64 0#32) m') (fun _ _ _ _ => False) := by
    refine lk_v3_ind_tc_infer_wp hSubSelf _ _ _ _ ?_
    dsimp only [v3IndTcInferSpec, v3IndTcExprWrapSpec, v2Wr32, v2Rd64, v2Rd32, v2Call1, v2Call0,
      v2IndTcExprTail]
    refine ⟨99#32, cell64 0x20010#64 0x30000#64 ⋆ cell (t := i32) 0x40048#64 0#32,
      by fperm witV3IndStMem_sep,
      fun m0 hm0 => ⟨0x30000#64, cell (t := i32) 0x200A4#64 0#32 ⋆ cell (t := i32) 0x40048#64 0#32,
        by fperm hm0, hIC (0x40000#64, ()) hAlInd ?_⟩⟩
    rw [ite_eq_right (by decide)]
    refine hIC (0x70000#64, ()) (by
      dsimp only [witV3IndExecEnv]
      rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
          dite_eq_right (by decide), dite_eq_right (by decide),
          dite_eq_left ⟨Or.inr rfl, rfl, rfl⟩]
      exact ⟨rfl, rfl⟩)
      ⟨0#32, cell64 0x20010#64 0x30000#64 ⋆ cell (t := i32) 0x200A4#64 0#32, by fperm hm0,
        hIC () hFrInd (by
          dsimp only [v2IndTcExprTail]; rw [ite_eq_right (by decide)]; exact ⟨rfl, by fperm hm0⟩)⟩
  have hIndChk : Func.wp witV3IndExecEnv SimpleInductV3.lk_v2_ind_tc_check.body
      (0x20000#64, 0x3000#64, 0x4000#64, ()) witV3IndStMem
      (fun r m' => r = (0x70000#64, ()) ∧
        (cell64 0x20010#64 0x30000#64 ⋆ cell (t := i32) 0x200A4#64 0#32 ⋆
         cell (t := i32) 0x40048#64 0#32) m') (fun _ _ _ _ => False) := by
    refine lk_v3_ind_tc_check_wp hSubSelf _ _ _ _ ?_
    dsimp only [v3IndTcCheckSpec, v3IndTcExprWrapSpec, v2Wr32, v2Rd64, v2Rd32, v2Call1, v2Call0,
      v2IndTcExprTail]
    refine ⟨99#32, cell64 0x20010#64 0x30000#64 ⋆ cell (t := i32) 0x40048#64 0#32,
      by fperm witV3IndStMem_sep,
      fun m0 hm0 => ⟨0x30000#64, cell (t := i32) 0x200A4#64 0#32 ⋆ cell (t := i32) 0x40048#64 0#32,
        by fperm hm0, hIC (0x40000#64, ()) hAlInd ?_⟩⟩
    rw [ite_eq_right (by decide)]
    refine hIC (0x70000#64, ()) (by
      dsimp only [witV3IndExecEnv]
      rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
          dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
          dite_eq_left ⟨Or.inl rfl, rfl, rfl⟩]
      exact ⟨rfl, rfl⟩)
      ⟨0#32, cell64 0x20010#64 0x30000#64 ⋆ cell (t := i32) 0x200A4#64 0#32, by fperm hm0,
        hIC () hFrInd (by
          dsimp only [v2IndTcExprTail]; rw [ite_eq_right (by decide)]; exact ⟨rfl, by fperm hm0⟩)⟩
  have hIndEs : Func.wp witV3IndExecEnv SimpleInductV3.lk_v2_ind_tc_ensure_sort.body
      (0x20000#64, 0x3000#64, ()) witV3IndStMem
      (fun r m' => r = (0x70000#64, ()) ∧
        (cell64 0x20010#64 0x30000#64 ⋆ cell (t := i32) 0x200A4#64 0#32 ⋆
         cell (t := i32) 0x40048#64 0#32) m') (fun _ _ _ _ => False) := by
    refine lk_v3_ind_tc_ensure_sort_wp hSubSelf _ _ _ _ ?_
    dsimp only [v3IndTcEnsureSortSpec, v3IndTcExprWrapSpec, v2Wr32, v2Rd64, v2Rd32, v2Call1,
      v2Call0, v2IndTcExprTail]
    refine ⟨99#32, cell64 0x20010#64 0x30000#64 ⋆ cell (t := i32) 0x40048#64 0#32,
      by fperm witV3IndStMem_sep,
      fun m0 hm0 => ⟨0x30000#64, cell (t := i32) 0x200A4#64 0#32 ⋆ cell (t := i32) 0x40048#64 0#32,
        by fperm hm0, hIC (0x40000#64, ()) hAlInd ?_⟩⟩
    rw [ite_eq_right (by decide)]
    refine hIC (0x70000#64, ()) (by
      dsimp only [witV3IndExecEnv]
      rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
          dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
          dite_eq_left ⟨Or.inr rfl, rfl, rfl⟩]
      exact ⟨rfl, rfl⟩)
      ⟨0#32, cell64 0x20010#64 0x30000#64 ⋆ cell (t := i32) 0x200A4#64 0#32, by fperm hm0,
        hIC () hFrInd (by
          dsimp only [v2IndTcExprTail]; rw [ite_eq_right (by decide)]; exact ⟨rfl, by fperm hm0⟩)⟩
  have hIndDe : Func.wp witV3IndExecEnv SimpleInductV3.lk_v2_ind_tc_is_def_eq.body
      (0x20000#64, 0x3000#64, 0x4000#64, ()) witV3IndStMem
      (fun r m' => r = (1#32, ()) ∧
        (cell64 0x20010#64 0x30000#64 ⋆ cell (t := i32) 0x200A4#64 0#32 ⋆
         cell (t := i32) 0x40048#64 0#32) m') (fun _ _ _ _ => False) := by
    refine lk_v3_ind_tc_is_def_eq_wp hSubSelf _ _ _ _ ?_
    dsimp only [v3IndTcIsDefEqSpec, v2Wr32, v2Rd64, v2Rd32, v2Call1, v2Call0]
    refine ⟨99#32, cell64 0x20010#64 0x30000#64 ⋆ cell (t := i32) 0x40048#64 0#32,
      by fperm witV3IndStMem_sep,
      fun m0 hm0 => ⟨0x30000#64, cell (t := i32) 0x200A4#64 0#32 ⋆ cell (t := i32) 0x40048#64 0#32,
        by fperm hm0, hIC (0x40000#64, ()) hAlInd ?_⟩⟩
    rw [ite_eq_right (by decide)]
    refine hIC (1#32, ()) (by
      dsimp only [witV3IndExecEnv]
      rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
          dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
          dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
      exact ⟨rfl, rfl⟩)
      ⟨0#32, cell64 0x20010#64 0x30000#64 ⋆ cell (t := i32) 0x200A4#64 0#32, by fperm hm0,
        hIC () hFrInd (by
          rw [ite_eq_right (by decide)]; simp only [↓reduceIte]; exact ⟨rfl, by fperm hm0⟩)⟩
  exact ⟨hIndAlloc, hIndWhnf, hIndInf, hIndChk, hIndEs, hIndDe⟩

public section

/-! ## 3. Master `0`-Hypothesis (`isForall = false`) Stage-3 V3 Bridge Witness -/

/-- **Zero-Hypothesis (`isForall = false`, `<= std3`, `0` ISA imports) Master Stage-3 V3 Safe-Opaque
& Arbitrary-Fuel Bridge Witness:** concretely executes:
1. Compiled `KernelV3Opaque.lk_sf_v3o_check_std3_decl.body` (`XPost := False`, `0` leaks) on
   concrete memory: ADMITS safe `String.Internal.append` (`rc = 1#32`), REJECTS unsafe
   (`isUnsafe = 1`), `Quot`-shadowing, `Eq`-shadowing, `False`-shadowing, and null-pointer inputs
   (`rc = 0#32`).
2. Compiled `KernelV3Opaque.lk_sf_v3o_alloc_tc.body` AND ALL `4` `lk_sf_v3o_ad_*` adapters on
   concrete `(max_rd = 128, fuel = 262144)` success path (`*out_err := 0#32`) AND OOM path
   (`*out_err := 15#32`).
3. Compiled `SimpleInductV3.lk_sf_v3_alloc_tc_budget.body` AND ALL `5` `lk_v2_ind_tc_*` adapters on
   concrete `(max_rd = 128, fuel = 65536)`.
4. `MR 149` `fl = 262144` (AND `fl = 65536`) inside `8 MiB` `SfL2BudgetApi` (`rdCap = 128`,
   `ndCap = 64`) on concrete `sfCanonΓ2` & Pass-2 `sfCanonΓWithNb` (`6/6` `lk_tc_*` specs!).
5. `MR 144` safe-opaque `WFStd3CastB` + `TrEnvCastB` + `EnvModel` + `Sort 0..8` consistency for
   `String.Internal.append`! -/
theorem nv_univV3OpaqueBridge_zero_hyp :
    let mOom : Mem 64 := (scalarToBytes i32 0#32).At 0x50000#64
    let Γ262k := sfStackBelowSpec 0x60000#64 128 64 0 (fun _ => 0)
      (sfTcCompiledExtEnv sfBotCodeSpec) (kBudget 0 262144 6 0 + 1)
    let Γ65k := sfStackBelowSpec 0x60000#64 128 64 0 (fun _ => 0)
      (sfTcCompiledExtEnv sfBotCodeSpec) (kBudget 0 65536 6 0 + 1)
    let Γ2 := sfCanonΓ2 lkSfRtLiveMod witBudL2Mod witBudL2Mod witStackSemL2 witStackSemL2
      true witBudRo
    let Γnb := sfCanonΓWithNb lkSfRtLiveMod witBudL2Mod witBudL2Mod witStackSemL2 witStackSemL2
      [bvSolveVerifiedBin] witBudRo
    -- 1. Stage-3 `8 MiB` stack decoupling (`rdCap = 128`, `ndCap = 64`) & exact clamping
    ((sfTcNonRecDepth + kStackBudget 0 128 0 6 0) * 2048 ≤ 8388608 ∧
     (sfTcNonRecDepth + kStackBudget 0 128 64 6 0) * 2048 ≤ 8388608 ∧
     8388608 < sfTcSoundBudgetC 0 * (65536 + 1) * 2048 ∧
     8388608 < sfTcSoundBudgetC 0 * (262144 + 1) * 2048 ∧
     lkSfV3oClampMrd 0#64 = 128#64 ∧ lkSfV3oClampFuel 262144#64 = 262144#64 ∧
     lkSfV3IndClampMrd 0#64 = 128#64 ∧ lkSfV3IndClampFuel 65536#64 = 65536#64) ∧
    -- 2. Concrete compiled `KernelV3Opaque.lk_sf_v3o_check_std3_decl.body` execution (`X := False`)
    (Func.wp witV3oGateEnv lk_sf_v3o_check_std3_decl.body
        (0x1000#64, 0#64, 0x2000#64, 0x10000#64, ()) (witV3oGateMem 0#8 0x10300#64)
        (fun r m' => r = (1#32, ()) ∧ m' = witV3oGateMem 0#8 0x10300#64)
        (fun _ _ _ _ => False) ∧
     Func.wp witV3oGateEnv lk_sf_v3o_check_std3_decl.body
        (0x1000#64, 0#64, 0x2000#64, 0x10000#64, ()) (witV3oGateMem 1#8 0x10300#64)
        (fun r m' => r = (0#32, ()) ∧ m' = witV3oGateMem 1#8 0x10300#64)
        (fun _ _ _ _ => False) ∧
     Func.wp witV3oGateEnv lk_sf_v3o_check_std3_decl.body
        (0x1000#64, 0#64, 0x2000#64, 0x10000#64, ()) (witV3oGateMem 0#8 0x10400#64)
        (fun r m' => r = (0#32, ()) ∧ m' = witV3oGateMem 0#8 0x10400#64)
        (fun _ _ _ _ => False) ∧
     Func.wp witV3oGateEnv lk_sf_v3o_check_std3_decl.body
        (0x1000#64, 0#64, 0x2000#64, 0x10000#64, ()) (witV3oGateMem 0#8 0x10500#64)
        (fun r m' => r = (0#32, ()) ∧ m' = witV3oGateMem 0#8 0x10500#64)
        (fun _ _ _ _ => False) ∧
     Func.wp witV3oGateEnv lk_sf_v3o_check_std3_decl.body
        (0x1000#64, 0#64, 0x2000#64, 0x10000#64, ()) (witV3oGateMem 0#8 0x10600#64)
        (fun r m' => r = (0#32, ()) ∧ m' = witV3oGateMem 0#8 0x10600#64)
        (fun _ _ _ _ => False) ∧
     Func.wp witV3oGateEnv lk_sf_v3o_check_std3_decl.body
        (0#64, 0#64, 0x2000#64, 0x10000#64, ()) ∅
        (fun r m' => r = (0#32, ()) ∧ m' = ∅) (fun _ _ _ _ => False)) ∧
    -- 3. Compiled `lk_sf_v3o_alloc_tc` + ALL 4 `lk_sf_v3o_ad_*` (`(128, 262144)` + OOM)
    (Func.wp witV3oExecEnv lk_sf_v3o_alloc_tc.body
        (0x10000#64, 0x2000#64, 0#64, 1#32, ()) witV3oAllocMem
        (fun r m' => r = (0x40000#64, ()) ∧ m' = witV3oAllocMem) (fun _ _ _ _ => False) ∧
     Func.wp witV3oExecEnv lk_sf_v3o_ad_check.body
        (0x10000#64, 0x2000#64, 1#32, 0x3000#64, 0x4000#64, 0x50000#64, ()) witV3oAdMem
        (fun r m' => r = (0x70000#64, ()) ∧
          (cell (t := i32) 0x40048#64 0#32 ⋆ cell (t := i32) 0x50000#64 0#32) m')
        (fun _ _ _ _ => False) ∧
     Func.wp witV3oExecEnv lk_sf_v3o_ad_ensure_sort.body
        (0x10000#64, 0x2000#64, 1#32, 0x3000#64, 0x4000#64, 0x50000#64, ()) witV3oAdMem
        (fun r m' => r = (0x70000#64, ()) ∧
          (cell (t := i32) 0x40048#64 0#32 ⋆ cell (t := i32) 0x50000#64 0#32) m')
        (fun _ _ _ _ => False) ∧
     Func.wp witV3oExecEnv lk_sf_v3o_ad_is_prop.body
        (0x10000#64, 0x2000#64, 1#32, 0x3000#64, 0x50000#64, ()) witV3oAdMem
        (fun r m' => r = (1#32, ()) ∧
          (cell (t := i32) 0x40048#64 0#32 ⋆ cell (t := i32) 0x50000#64 0#32) m')
        (fun _ _ _ _ => False) ∧
     Func.wp witV3oExecEnv lk_sf_v3o_ad_is_def_eq.body
        (0x10000#64, 0x2000#64, 1#32, 0x3000#64, 0x4000#64, 0x50000#64, ()) witV3oAdMem
        (fun r m' => r = (1#32, ()) ∧
          (cell (t := i32) 0x40048#64 0#32 ⋆ cell (t := i32) 0x50000#64 0#32) m')
        (fun _ _ _ _ => False) ∧
     Func.wp witV3oOomEnv lk_sf_v3o_ad_check.body
        (0x10000#64, 0x2000#64, 1#32, 0x3000#64, 0x4000#64, 0x50000#64, ()) mOom
        (fun r m' => r = (0#64, ()) ∧ cell (t := i32) 0x50000#64 15#32 m')
        (fun _ _ _ _ => False) ∧
     Func.wp witV3oOomEnv lk_sf_v3o_ad_is_def_eq.body
        (0x10000#64, 0x2000#64, 1#32, 0x3000#64, 0x4000#64, 0x50000#64, ()) mOom
        (fun r m' => r = (2#32, ()) ∧ cell (t := i32) 0x50000#64 15#32 m')
        (fun _ _ _ _ => False)) ∧
    -- 4. Compiled `SimpleInductV3.lk_sf_v3_alloc_tc_budget` + ALL 5 `lk_v2_ind_tc_*` (128, 65536)
    (Func.wp witV3IndExecEnv lk_sf_v3_alloc_tc_budget.body
        (0x10000#64, 0x2000#64, 0#64, 1#32, ()) witV3IndAllocMem
        (fun r m' => r = (0x40000#64, ()) ∧ m' = witV3IndAllocMem) (fun _ _ _ _ => False) ∧
     Func.wp witV3IndExecEnv SimpleInductV3.lk_v2_ind_tc_whnf.body
        (0x20000#64, 0x3000#64, ()) witV3IndStMem
        (fun r m' => r = (0x70000#64, ()) ∧
          (cell64 0x20010#64 0x30000#64 ⋆ cell (t := i32) 0x200A4#64 0#32 ⋆
           cell (t := i32) 0x40048#64 0#32) m') (fun _ _ _ _ => False) ∧
     Func.wp witV3IndExecEnv SimpleInductV3.lk_v2_ind_tc_infer.body
        (0x20000#64, 0x3000#64, ()) witV3IndStMem
        (fun r m' => r = (0x70000#64, ()) ∧
          (cell64 0x20010#64 0x30000#64 ⋆ cell (t := i32) 0x200A4#64 0#32 ⋆
           cell (t := i32) 0x40048#64 0#32) m') (fun _ _ _ _ => False) ∧
     Func.wp witV3IndExecEnv SimpleInductV3.lk_v2_ind_tc_check.body
        (0x20000#64, 0x3000#64, 0x4000#64, ()) witV3IndStMem
        (fun r m' => r = (0x70000#64, ()) ∧
          (cell64 0x20010#64 0x30000#64 ⋆ cell (t := i32) 0x200A4#64 0#32 ⋆
           cell (t := i32) 0x40048#64 0#32) m') (fun _ _ _ _ => False) ∧
     Func.wp witV3IndExecEnv SimpleInductV3.lk_v2_ind_tc_ensure_sort.body
        (0x20000#64, 0x3000#64, ()) witV3IndStMem
        (fun r m' => r = (0x70000#64, ()) ∧
          (cell64 0x20010#64 0x30000#64 ⋆ cell (t := i32) 0x200A4#64 0#32 ⋆
           cell (t := i32) 0x40048#64 0#32) m') (fun _ _ _ _ => False) ∧
     Func.wp witV3IndExecEnv SimpleInductV3.lk_v2_ind_tc_is_def_eq.body
        (0x20000#64, 0x3000#64, 0x4000#64, ()) witV3IndStMem
        (fun r m' => r = (1#32, ()) ∧
          (cell64 0x20010#64 0x30000#64 ⋆ cell (t := i32) 0x200A4#64 0#32 ⋆
           cell (t := i32) 0x40048#64 0#32) m') (fun _ _ _ _ => False)) ∧
    -- 5. `MR 149` `fl = 262144` & `fl = 65536` inside `8 MiB` `SfL2BudgetApi` (`rdCap = 128`)
    ((Γ2.Has "lk_tc_whnf" (Γ262k "lk_tc_whnf" [i64, i64] [i64]) ∧
      Γ2.Has "lk_tc_infer" (Γ262k "lk_tc_infer" [i64, i64] [i64]) ∧
      Γ2.Has "lk_tc_check" (Γ262k "lk_tc_check" [i64, i64, i64] [i64]) ∧
      Γ2.Has "lk_tc_ensure_sort" (Γ262k "lk_tc_ensure_sort" [i64, i64, i64] [i64]) ∧
      Γ2.Has "lk_tc_is_prop" (Γ262k "lk_tc_is_prop" [i64, i64] [i32]) ∧
      Γ2.Has "lk_tc_is_def_eq" (Γ262k "lk_tc_is_def_eq" [i64, i64, i64] [i32])) ∧
     (Γnb.Has "lk_tc_whnf" (Γ262k "lk_tc_whnf" [i64, i64] [i64]) ∧
      Γnb.Has "lk_tc_infer" (Γ262k "lk_tc_infer" [i64, i64] [i64]) ∧
      Γnb.Has "lk_tc_check" (Γ262k "lk_tc_check" [i64, i64, i64] [i64]) ∧
      Γnb.Has "lk_tc_ensure_sort" (Γ262k "lk_tc_ensure_sort" [i64, i64, i64] [i64]) ∧
      Γnb.Has "lk_tc_is_prop" (Γ262k "lk_tc_is_prop" [i64, i64] [i32]) ∧
      Γnb.Has "lk_tc_is_def_eq" (Γ262k "lk_tc_is_def_eq" [i64, i64, i64] [i32])) ∧
     (Γnb.Has "lk_tc_whnf" (Γ65k "lk_tc_whnf" [i64, i64] [i64]) ∧
      Γnb.Has "lk_tc_infer" (Γ65k "lk_tc_infer" [i64, i64] [i64]) ∧
      Γnb.Has "lk_tc_check" (Γ65k "lk_tc_check" [i64, i64, i64] [i64]) ∧
      Γnb.Has "lk_tc_ensure_sort" (Γ65k "lk_tc_ensure_sort" [i64, i64, i64] [i64]) ∧
      Γnb.Has "lk_tc_is_prop" (Γ65k "lk_tc_is_prop" [i64, i64] [i32]) ∧
      Γnb.Has "lk_tc_is_def_eq" (Γ65k "lk_tc_is_def_eq" [i64, i64, i64] [i32]))) ∧
    -- 6. `MR 144` safe-opaque `WFStd3CastB` + `TrEnvCastB` + `EnvModel` + `Sort 0..8` consistency
    (LkDeclStd3GateV3Ok 16 (fun _ => none) LkDecodeEnvData.empty (.opaqueDecl witStrAppendOv) ∧
     WFStd3CastB (fun k => k ≤ 8) witBud3 witBud3 witEnv3 witBaseOc ∧
     TrEnvCastB (fun k => k ≤ 8) witBud3 witBud3 witEnv3 witBaseOc witLkEnv3 ∧
     (∃ M3, EnvModel boundedHierarchy8 witBud3 witEnv3 M3) ∧
     (¬ ∃ t, HasTypeB (fun k => k ≤ 8) witBud3 witEnv3 0 (fun _ => 0) [] t
       (.const stdFalseName []))) := by
  -- Part 1: Stage-3 `8 MiB` stack bounds & exact clamps
  have hBnd := sfTcStackFuel_8MiB_v3_stage3_bounds
  have hP1 : (sfTcNonRecDepth + kStackBudget 0 128 0 6 0) * 2048 ≤ 8388608 ∧
      (sfTcNonRecDepth + kStackBudget 0 128 64 6 0) * 2048 ≤ 8388608 ∧
      8388608 < sfTcSoundBudgetC 0 * (65536 + 1) * 2048 ∧
      8388608 < sfTcSoundBudgetC 0 * (262144 + 1) * 2048 ∧
      lkSfV3oClampMrd 0#64 = 128#64 ∧ lkSfV3oClampFuel 262144#64 = 262144#64 ∧
      lkSfV3IndClampMrd 0#64 = 128#64 ∧ lkSfV3IndClampFuel 65536#64 = 65536#64 :=
    ⟨hBnd.2.2.2.1, hBnd.2.2.2.2.1, hBnd.2.2.2.2.2.2.2.1, hBnd.2.2.2.2.2.2.2.2,
     by decide, by decide, by decide, by decide⟩
  -- Part 2: Concrete compiled `KernelV3Opaque.lk_sf_v3o_check_std3_decl.body` execution
  have hGateNull : Func.wp witV3oGateEnv lk_sf_v3o_check_std3_decl.body
      (0#64, 0#64, 0x2000#64, 0x10000#64, ()) ∅
      (fun r m' => r = (0#32, ()) ∧ m' = ∅) (fun _ _ _ _ => False) := by
    dsimp [lk_sf_v3o_check_std3_decl]; unfold Func.wp lk_sf_v3o_check_std3_decl_body
    c0_hsteps; exact ⟨rfl, rfl⟩
  have hP2 := And.intro
    (witV3Gate_exec 0#8 0x10300#64 1#32 (by
      simp only [witV3oGateNameOf, witStrAppendLkName, lkStrName1, roNameIsStr1Pure,
        LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide))
    (And.intro (witV3Gate_exec 1#8 0x10300#64 0#32 (by decide))
    (And.intro (witV3Gate_exec 0#8 0x10400#64 0#32 (by decide))
    (And.intro (witV3Gate_exec 0#8 0x10500#64 0#32 (by
      simp only [witV3oGateNameOf, lkStrName1, roNameIsStr1Pure,
        LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide))
    (And.intro (witV3Gate_exec 0#8 0x10600#64 0#32 (by
      simp only [witV3oGateNameOf, lkStrName1, roNameIsStr1Pure,
        LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide))
      hGateNull))))
  -- Part 5: `MR 149` `fl = 262144` & `fl = 65536` inside `8 MiB` `SfL2BudgetApi` (`rdCap = 128`)
  have hΨM : ∀ p as bs, SpecMono (sfBotCodeSpec p as bs) := fun _ _ _ _ _ _ _ _ _ h => h.elim
  have hΨLe : CodeSpecLe sfBotCodeSpec
      (sfCanonΨ1b lkSfRtLiveMod witBudL2Mod witStackSemL2 true witBudRo) :=
    fun _ _ _ _ _ _ _ h => h.elim
  have h262 := sfStackBelowSpec_has_all6_sfCanonΓ2_and_withNb witV3StackDeps witV3StackApi
    witV3Stack_l2Sub [bvSolveVerifiedBin] witBudRo (fun _ _ _ _ _ _ _ h => h) hΨM hΨLe
    0x60000#64 0 128 64 262144 (fun _ => 0) (fun _ => Nat.le_refl 0) hBnd.2.2.2.2.1
  have h65 := (sfStackBelowSpec_has_all6_sfCanonΓ2_and_withNb witV3StackDeps witV3StackApi
    witV3Stack_l2Sub [bvSolveVerifiedBin] witBudRo (fun _ _ _ _ _ _ _ h => h) hΨM hΨLe
    0x60000#64 0 128 64 65536 (fun _ => 0) (fun _ => Nat.le_refl 0) hBnd.2.2.2.2.1).2
  -- Part 6: `MR 144` safe-opaque `WFStd3CastB` + `TrEnvCastB` + `EnvModel` + `Sort 0..8`
  have hSO := wit_v3_safe_opaque_soundness_zero_hyp
  exact ⟨hP1, hP2, witV3o_part3_exec, witV3Ind_part4_exec,
    ⟨h262.1, h262.2, h65⟩,
    ⟨hSO.2.2.1, hSO.2.2.2.2.2.2.2.2.2.2.1, hSO.2.2.2.2.2.2.2.2.2.2.2.1,
     hSO.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hSO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

end

#eval show Lean.MetaM Unit from do
  let nm := ``nv_univV3OpaqueBridge_zero_hyp
  let some ci := (← Lean.getEnv).find? nm | throwError "missing {nm}"
  if ci.type.isForall || (← Lean.Meta.whnf ci.type).isForall then
    throwError "{nm} must be 0-hypothesis (isForall = false), got: {ci.type}"

#assert_std3 witV3oGateNameOf
#assert_std3 witV3oGateEnv
#assert_std3 witV3oGateMem
#assert_std3 witV3oExecEnv
#assert_std3 witV3oOomEnv
#assert_std3 witV3oAllocMem
#assert_std3 witV3oAdMem
#assert_std3 witV3IndExecEnv
#assert_std3 witV3IndAllocMem
#assert_std3 witV3IndStMem
#assert_std3 nv_univV3OpaqueBridge_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3OpaqueBridgeWitness
