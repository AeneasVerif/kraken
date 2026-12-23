/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Hypothesis (`isForall = false`) Concrete Witness for V2 Depth/`M = 0` & `<= std3` Gates
(`SingleFile/UnivV2Std3GateWpWitness`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, `0` mocks, `0` `Env.override`,
compile-time `#eval`-verified **`isForall = false`**!) non-vacuity certification exercising BOTH
real compiled V2 declaration gates inside `sfV2Std3GateEnv`:
1. **`lk_sf_v2_decl_depth_no_mdata`** (depth + `M = 0` `no_mdata` + `roExprNamesDepthOk`),
2. **`lk_sf_v2_check_std3_decl`** (`<= std3` canonical-env & safe-decl gate + `WFStd3CastB` bridge),
on a concrete finite `Mem 64` hosting a valid `LkRuntime` (`MultiHeapInv` + `lkRtMetaMem`) and
valid `LkEnv` (`LkDecodeEnvData.empty`, `sfSafeEnvInv`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpWitness

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Abstract Core.Spec
open Env.Spec Env.Decl Env.ProofsEnv Env.ProofsUpstreamBase
open Accel.Hook.ProofGateSpec TypeChecker.EngineWpState TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Model
open Kernel KernelV2 Wp FullWpCanon
open UnivHeapDen UnivCanonAxiomsWpBase UnivTcCicRuntimeWpBase
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivModeVTotalSafeRo
open UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase UnivAddDeclLeafTotalSafeBase
open UnivLeafQuotSafeWitness
open UnivTcFullCicBase UnivTcFullCicCastEnv
open UnivV2Std3GateWpBase UnivV2Std3GateWpSc UnivV2Std3GateWpEnv UnivV2Std3GateWpTop
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Std3GateWpWitness leaked arch imports: {arch.toList}"

private def zbytes (a : BitVec 64) (n : Nat) : Mem 64 → Prop :=
  Eq ((List.replicate n (0 : UInt8)).At a)

private theorem replicate_add {α : Type} (n1 n2 : Nat) (x : α) :
    List.replicate (n1 + n2) x = List.replicate n1 x ++ List.replicate n2 x := by
  induction n1 with
  | zero => simp
  | succ n ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem zbytes_split {a : BitVec 64} (n1 n2 : Nat) (h : n1 + n2 ≤ 2 ^ 64) :
    zbytes a (n1 + n2) = (zbytes a n1 ⋆ zbytes (a + BitVec.ofNat 64 n1) n2) := by
  unfold zbytes
  have hlen : (List.replicate n1 (0 : UInt8)).length +
      (List.replicate n2 (0 : UInt8)).length ≤ 2 ^ 64 := by
    simp only [List.length_replicate]; exact h
  have e := Mem.At_append_sep (List.replicate n1 (0 : UInt8))
    (List.replicate n2 (0 : UInt8)) a hlen
  rw [← replicate_add, List.length_replicate] at e; exact e

private theorem zbytes_8 (a : BitVec 64) : zbytes a 8 = cell64 a 0#64 := by
  rw [cell64_eq_word8]; unfold zbytes word8; congr 2

private theorem zbytes_4 (a : BitVec 64) : zbytes a 4 = cell (t := i32) a 0#32 := by
  unfold zbytes cell; congr 2

private theorem bytes_qi256 (a : BitVec 64) :
    Eq (([0, 1, 0, 0] : List UInt8).At a) = cell (t := i32) a 256#32 := by
  unfold cell; congr 2

private theorem zbytes_array64 (a : BitVec 64) :
    ∀ (k : Nat), 8 * k ≤ 2 ^ 64 → zbytes a (8 * k) = array64 a (List.replicate k 0#64)
  | 0, _ => by
    unfold zbytes; simp only [Nat.mul_zero, List.replicate_zero, array64_nil]
    rw [list_At_nil_eq_empty, eq_empty_eq_emp]
  | k + 1, hk => by
    rw [Nat.mul_succ, Nat.add_comm (8 * k) 8, zbytes_split 8 (8 * k) (by omega),
      zbytes_8, List.replicate_succ, array64_cons]
    exact congrArg (cell64 a 0#64 ⋆ ·) (zbytes_array64 (a + 8#64) k (by omega))

private theorem wit_mheap_rt_mem (rt : BitVec 64) {m : Mem 64} (hm : zbytes rt 1600 m) :
    (MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt ⟨0#64, 0, 0, 0, 0, 0⟩) m := by
  have h1 : (zbytes rt 8 ⋆ zbytes (rt + 8#64) 8 ⋆ zbytes (rt + 16#64) 512 ⋆
      zbytes (rt + 528#64) 512 ⋆ zbytes (rt + 1040#64) 512 ⋆
      zbytes (rt + 1552#64) 8 ⋆ zbytes (rt + 1560#64) 8 ⋆ zbytes (rt + 1568#64) 8 ⋆
      zbytes (rt + 1576#64) 8 ⋆ zbytes (rt + 1584#64) 8 ⋆ zbytes (rt + 1592#64) 8) m := by
    have s0 : zbytes rt 1600 = (zbytes rt 8 ⋆ zbytes (rt + 8#64) 1592) :=
      zbytes_split 8 1592 (by decide)
    have s1 : zbytes (rt + 8#64) 1592 = (zbytes (rt + 8#64) 8 ⋆ zbytes (rt + 16#64) 1584) := by
      simpa [BitVec.add_assoc] using zbytes_split (a := rt + 8#64) 8 1584 (by decide)
    have s2 : zbytes (rt + 16#64) 1584 =
        (zbytes (rt + 16#64) 512 ⋆ zbytes (rt + 528#64) 1072) := by
      simpa [BitVec.add_assoc] using zbytes_split (a := rt + 16#64) 512 1072 (by decide)
    have s3 : zbytes (rt + 528#64) 1072 =
        (zbytes (rt + 528#64) 512 ⋆ zbytes (rt + 1040#64) 560) := by
      simpa [BitVec.add_assoc] using zbytes_split (a := rt + 528#64) 512 560 (by decide)
    have s4 : zbytes (rt + 1040#64) 560 =
        (zbytes (rt + 1040#64) 512 ⋆ zbytes (rt + 1552#64) 48) := by
      simpa [BitVec.add_assoc] using zbytes_split (a := rt + 1040#64) 512 48 (by decide)
    have s5 : zbytes (rt + 1552#64) 48 =
        (zbytes (rt + 1552#64) 8 ⋆ zbytes (rt + 1560#64) 40) := by
      simpa [BitVec.add_assoc] using zbytes_split (a := rt + 1552#64) 8 40 (by decide)
    have s6 : zbytes (rt + 1560#64) 40 =
        (zbytes (rt + 1560#64) 8 ⋆ zbytes (rt + 1568#64) 32) := by
      simpa [BitVec.add_assoc] using zbytes_split (a := rt + 1560#64) 8 32 (by decide)
    have s7 : zbytes (rt + 1568#64) 32 =
        (zbytes (rt + 1568#64) 8 ⋆ zbytes (rt + 1576#64) 24) := by
      simpa [BitVec.add_assoc] using zbytes_split (a := rt + 1568#64) 8 24 (by decide)
    have s8 : zbytes (rt + 1576#64) 24 =
        (zbytes (rt + 1576#64) 8 ⋆ zbytes (rt + 1584#64) 16) := by
      simpa [BitVec.add_assoc] using zbytes_split (a := rt + 1576#64) 8 16 (by decide)
    have s9 : zbytes (rt + 1584#64) 16 =
        (zbytes (rt + 1584#64) 8 ⋆ zbytes (rt + 1592#64) 8) := by
      simpa [BitVec.add_assoc] using zbytes_split (a := rt + 1584#64) 8 8 (by decide)
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9] at hm; framecalc using hm
  simp only [zbytes_8, show (512 : Nat) = 8 * 64 by rfl, zbytes_array64 _ 64 (by decide)] at h1
  let stMh : MultiHeapState :=
    ⟨0, List.replicate 64 0#64, List.replicate 64 0#64, List.replicate 64 0#64, []⟩
  have hWf : stMh.Wf :=
    ⟨by decide, by simp [stMh, mheapMaxRegions], by simp [stMh, mheapMaxRegions],
      by simp [stMh, mheapMaxRegions], fun _ => rfl, fun h => absurd h (by decide),
      fun _ _ hi => absurd hi (Nat.not_lt_zero _), fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  have hmMh : (mheapMem rt stMh ⋆ lkRtMetaMem rt ⟨0#64, 0, 0, 0, 0, 0⟩) m := by
    unfold mheapMem lkRtMetaMem; dsimp only [stMh, regionsMem]; framecalc using h1
  exact sep_mono (fun _ hx => ⟨stMh, hWf, rfl, rfl, hx⟩) hmMh

private theorem wit_empty_env_mem (envRaw : BitVec 64) {m : Mem 64}
    (hm : (zbytes envRaw 32 ⋆ Eq (([0, 1, 0, 0] : List UInt8).At (envRaw + 32#64)) ⋆
      zbytes (envRaw + 36#64) 28) m) :
    LkDecodeEnvData.empty.mem (LkHeapMap.empty, AllocMap.empty) envRaw m := by
  have s0 : zbytes envRaw 32 = (zbytes envRaw 8 ⋆ zbytes (envRaw + 8#64) 24) :=
    zbytes_split 8 24 (by decide)
  have s1 : zbytes (envRaw + 8#64) 24 =
      (zbytes (envRaw + 8#64) 8 ⋆ zbytes (envRaw + 16#64) 16) := by
    simpa [BitVec.add_assoc] using zbytes_split (a := envRaw + 8#64) 8 16 (by decide)
  have s2 : zbytes (envRaw + 16#64) 16 =
      (zbytes (envRaw + 16#64) 8 ⋆ zbytes (envRaw + 24#64) 8) := by
    simpa [BitVec.add_assoc] using zbytes_split (a := envRaw + 16#64) 8 8 (by decide)
  have s3 : zbytes (envRaw + 36#64) 28 =
      (zbytes (envRaw + 36#64) 4 ⋆ zbytes (envRaw + 40#64) 24) := by
    simpa [BitVec.add_assoc] using zbytes_split (a := envRaw + 36#64) 4 24 (by decide)
  have s4 : zbytes (envRaw + 40#64) 24 =
      (zbytes (envRaw + 40#64) 8 ⋆ zbytes (envRaw + 48#64) 16) := by
    simpa [BitVec.add_assoc] using zbytes_split (a := envRaw + 40#64) 8 16 (by decide)
  have s5 : zbytes (envRaw + 48#64) 16 =
      (zbytes (envRaw + 48#64) 8 ⋆ zbytes (envRaw + 56#64) 8) := by
    simpa [BitVec.add_assoc] using zbytes_split (a := envRaw + 48#64) 8 8 (by decide)
  rw [s0, s1, s2, s3, s4, s5, bytes_qi256] at hm
  simp only [zbytes_8, zbytes_4] at hm
  unfold LkDecodeEnvData.mem LkDecodeEnvData.empty
  simp only [↓reduceIte]; refine ⟨trivial, trivial, ?_⟩
  unfold lkEnvFullMem lkEnvStructMem; framecalc using hm

public section

/-- Concrete read-only state (`{}`) and empty indirect-call table for the `0`-hyp witnesses. -/
@[expose] def witV2GateRo : RoState := ⟨fun _ => none, ∅, fun _ => none⟩

@[expose] def witV2GateΨ : CodeSpecEnv := fun _ _ _ _ _ _ _ => False

/-- `0`-hypothesis (`isForall = false`) membership of BOTH real compiled V2 gates
(`lk_sf_v2_decl_depth_no_mdata` & `lk_sf_v2_check_std3_decl`) inside `sfV2Std3GateEnv` (`0` mocks,
`0` `Env.override`). -/
theorem wit_sfV2Std3GateEnv_has_both_zero_hyp :
    (sfV2Std3GateEnv witV2GateRo witV2GateΨ).Has
      "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec ∧
    (sfV2Std3GateEnv witV2GateRo witV2GateΨ).Has
      "lk_sf_v2_check_std3_decl" lkSfV2CheckStd3DeclSpec :=
  let h := sfV2Std3GateEnv_has_all witV2GateRo witV2GateΨ lkSfRtLiveMod_fns_nodup
  ⟨h.1, h.2.2.2.2.2⟩

/-- **Master `0`-Hypothesis (`isForall = false`) Concrete Finite-`Mem 64` Dual-Gate Witness:**
Constructs a concrete finite `Mem 64` (`1,664` bytes at `0x100000#64`) hosting a valid
`LkRuntime` (`MultiHeapInv` + `lkRtMetaMem`) and a valid `LkEnv` (`LkDecodeEnvData.empty`,
`sfSafeEnvInv`), and fires **BOTH REAL COMPILED V2 GATES** directly inside
`sfV2Std3GateEnv witV2GateRo witV2GateΨ` (`0` mocks, `0` `Env.override`, `XPost := False`):
1. `lk_sf_v2_decl_depth_no_mdata(rt, 9#64, 64#64)` (`LkDeclGuardOk 64 .quotDecl`, `M = 0`,
   exact `lkDecodeModel.inv` preservation, `0` leaks),
2. `lk_sf_v2_check_std3_decl(rt, 0#64, envRaw, 9#64)` (`LkDeclStd3GateOk`, `sfSafeEnvInv`,
   `PreservesRoots`, `LkHeapLeOn`, tracked `lkDecReachSpec` `extra : Bag` inside
   `lkDecodeModel.inv`, matching `UnivV2Std3GateWpTop`),
3. Null-guard rejections (`decl = 0#64`) on both gates returning exact `0#32` and unchanged `m0`. -/
theorem wit_v2_both_gates_exec_zero_hyp :
    ∃ (rt envRaw : BitVec 64) (ed : LkDecodeEnvData) (st : DecodeSt) (m : Mem 64),
      sfSafeEnvInv st envRaw ed ∧
      LiveDeclIn st.1 9#64 .quotDecl ∧
      (lkDecodeModel.inv rt st (bagAdd ed.bag bagEmpty) ⋆ ed.mem st envRaw ⋆ emp) m ∧
      (sfV2Std3GateEnv witV2GateRo witV2GateΨ) "lk_sf_v2_decl_depth_no_mdata"
        [i64, i64, i64] [i32] (rt, 9#64, 64#64, ()) m
        (fun (rc, ()) m' =>
          (rc = 0#32 ∨ rc = 1#32 ∨ rc = 2#32) ∧
          (rc = 1#32 → LkDeclGuardOk 64 .quotDecl ∧
            ∀ e ∈ lkDeclAllExprs .quotDecl, lkMDataDepth e = 0 ∧ LkExprEmptyMData e ∧
              roExprNamesDepthOk (lkExprToRo e)) ∧
          (lkDecodeModel.inv rt st (bagAdd ed.bag bagEmpty) ⋆ ed.mem st envRaw ⋆ emp) m')
        (fun _ _ _ _ => False) ∧
      (sfV2Std3GateEnv witV2GateRo witV2GateΨ) "lk_sf_v2_check_std3_decl"
        [i64, i64, i64, i64] [i32] (rt, 0#64, envRaw, 9#64, ()) m
        (fun (rc, ()) m' =>
          ∃ (st' : DecodeSt) (ex' : Bag),
            (rc = 0#32 ∨ rc = 1#32 ∨ rc = 2#32) ∧
            lkDecodeModel.PreservesRoots st st' (bagAdd ed.bag bagEmpty) ∧
            LkHeapLeOn (HeapReach st.1 (fun q => 0 < bagAdd ed.bag bagEmpty q)) st.1 st'.1 ∧
            sfSafeEnvInv st' envRaw ed ∧
            (rc = 1#32 → LkDeclStd3GateOk st.1 ed .quotDecl ∧
              LkDeclStd3GateOk st'.1 ed .quotDecl) ∧
            (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd ed.bag bagEmpty)) ⋆
              ed.mem st' envRaw ⋆ emp) m')
        (fun _ _ _ _ => False) ∧
      (sfV2Std3GateEnv witV2GateRo witV2GateΨ) "lk_sf_v2_decl_depth_no_mdata"
        [i64, i64, i64] [i32] (rt, 0#64, 64#64, ()) m
        (fun (rc, ()) m' => rc = 0#32 ∧ m' = m) (fun _ _ _ _ => False) ∧
      (sfV2Std3GateEnv witV2GateRo witV2GateΨ) "lk_sf_v2_check_std3_decl"
        [i64, i64, i64, i64] [i32] (rt, 0#64, envRaw, 0#64, ()) m
        (fun (rc, ()) m' => rc = 0#32 ∧ m' = m) (fun _ _ _ _ => False) := by
  let rt : BitVec 64 := 0x100000#64
  let envRaw : BitVec 64 := 0x100640#64
  let st : DecodeSt := (LkHeapMap.empty, AllocMap.empty)
  let bs : List UInt8 :=
    List.replicate 1600 0 ++ (List.replicate 32 0 ++ ([0, 1, 0, 0] ++ List.replicate 28 0))
  let m0 : Mem 64 := bs.At rt
  have h1 : (zbytes rt 1600 ⋆
      (zbytes envRaw 32 ⋆ Eq (([0, 1, 0, 0] : List UInt8).At (envRaw + 32#64)) ⋆
       zbytes (envRaw + 36#64) 28)) m0 := by
    have e1 := Mem.At_append_sep (List.replicate 1600 (0 : UInt8))
      (List.replicate 32 0 ++ ([0, 1, 0, 0] ++ List.replicate 28 0)) rt
      (by simp only [List.length_append, List.length_replicate, List.length_cons,
        List.length_nil]; decide)
    have e2 := Mem.At_append_sep (List.replicate 32 (0 : UInt8))
      ([0, 1, 0, 0] ++ List.replicate 28 0) envRaw
      (by simp only [List.length_append, List.length_replicate, List.length_cons,
        List.length_nil]; decide)
    have e3 := Mem.At_append_sep ([0, 1, 0, 0] : List UInt8)
      (List.replicate 28 (0 : UInt8)) (envRaw + 32#64)
      (by simp only [List.length_replicate, List.length_cons, List.length_nil]; decide)
    have h0 : Eq ((List.replicate 1600 (0 : UInt8) ++
        (List.replicate 32 0 ++ ([0, 1, 0, 0] ++ List.replicate 28 0))).At rt) m0 := rfl
    have hadd1 : rt + BitVec.ofNat 64 (List.replicate 1600 (0 : UInt8)).length = envRaw := by
      rw [List.length_replicate]; decide
    have hadd2 : envRaw + BitVec.ofNat 64 (List.replicate 32 (0 : UInt8)).length =
        envRaw + 32#64 := by rw [List.length_replicate]
    have hadd3 : envRaw + 32#64 + BitVec.ofNat 64 ([0, 1, 0, 0] : List UInt8).length =
        envRaw + 36#64 := by decide
    rw [e1, hadd1, e2, hadd2, e3, hadd3] at h0; unfold zbytes; framecalc using h0
  let w0 : LkDecodeZoneData rt st.1 LkHeapMap.empty [] st.2 0 AllocMap.empty :=
    { regs := [], live := AllocMap.empty, rm := ⟨0#64, 0, 0, 0, 0, 0⟩, addrs := [],
      dsRest := [], dsCapBytes := 0, nd := List.nodup_nil, qnd := List.nodup_nil,
      disjHQ := fun _ => Or.inl rfl,
      domH := fun _ => by simp [st, LkHeapMap.empty],
      domQ := fun _ => by simp [LkHeapMap.empty],
      delLen := rfl, delLe := Nat.le_refl 0, liveObjs := rfl,
      cap0 := fun _ => ⟨rfl, rfl, rfl⟩, capPos := fun h => absurd h (Nat.not_lt_zero _),
      rawInLive := fun _ _ h => by simp [st, AllocMap.empty] at h,
      popInLive := fun _ _ h => by simp [AllocMap.empty] at h,
      rawDisj := fun _ _ h => by simp [st, AllocMap.empty] at h,
      rawDisjPop := fun _ _ h => by simp [st, AllocMap.empty] at h,
      objWf := fun _ _ h => by simp [st, LkHeapMap.empty] at h,
      mpzWf := fun _ _ _ _ _ _ _ h => by simp [st, LkHeapMap.empty] at h,
      liveDom := fun _ => by simp [st, AllocMap.empty, LkHeapMap.empty] }
  have hInv : ∀ m1, zbytes rt 1600 m1 →
      lkDecodeModel.inv rt st (bagAdd LkDecodeEnvData.empty.bag bagEmpty) m1 := by
    intro m1 hm1
    have hmh := wit_mheap_rt_mem rt hm1
    refine ⟨w0, fun _ h => ?_, fun _ _ h => by simp [st, LkHeapMap.empty] at h,
      fun _ _ h => by simp [st, LkHeapMap.empty] at h, ?_⟩
    · simp [LkDecodeEnvData.bag, LkDecodeEnvData.empty, bagOfEnvSlots, bagAdd, bagEmpty] at h
    · unfold LkDecodeZoneData.mem lkDelStackMem lkHeapObjsMem
      simp only [w0, ↓reduceIte, sep_emp]; exact hmh
  have hmAll : (lkDecodeModel.inv rt st (bagAdd LkDecodeEnvData.empty.bag bagEmpty) ⋆
      LkDecodeEnvData.empty.mem st envRaw ⋆ emp) m0 := by
    have h2 := sep_mono hInv (sep_mono_r (fun _ hx => wit_empty_env_mem envRaw hx) h1)
    rw [sep_emp]; exact h2
  have hEnv : sfSafeEnvInv st envRaw LkDecodeEnvData.empty :=
    sfSafeEnvInv_empty st envRaw (by decide)
  obtain ⟨hGuard, hStd3⟩ := wit_sfV2Std3GateEnv_has_both_zero_hyp
  refine ⟨rt, envRaw, LkDecodeEnvData.empty, st, m0, hEnv, rfl, hmAll, ?_, ?_, ?_, ?_⟩
  · refine hGuard (rt, 9#64, 64#64, ()) m0 _ (fun _ _ _ _ => False) ?_
    dsimp only [lkSfV2DeclDepthNoMDataSpec]; rw [ite_eq_right (by decide)]
    exact ⟨st, bagAdd LkDecodeEnvData.empty.bag bagEmpty, .quotDecl,
      LkDecodeEnvData.empty.mem st envRaw ⋆ emp, rfl, by framecalc using hmAll,
      fun rc m' hrc hok hm' =>
        ⟨hrc, fun h1 =>
          let h64 : LkDeclGuardOk 64 .quotDecl := hok h1
          ⟨h64, fun e he =>
            let ⟨hm0, hem, hnd⟩ := lkDeclGuardOk_no_mdata_all h64 e he
            ⟨hm0, hem, hnd (by decide)⟩⟩, by framecalc using hm'⟩⟩
  · refine hStd3 (rt, 0#64, envRaw, 9#64, ()) m0 _ (fun _ _ _ _ => False) ?_
    dsimp only [lkSfV2CheckStd3DeclSpec]; rw [ite_eq_right (by decide)]
    exact ⟨st, bagEmpty, LkDecodeEnvData.empty, .quotDecl, emp, hEnv, rfl, hmAll,
      fun rc st' ex' m' hrc _ hpr hle hEnv' hok hm' =>
        ⟨st', ex', hrc, hpr, hle, hEnv', hok, hm'⟩⟩
  · refine hGuard (rt, 0#64, 64#64, ()) m0 _ (fun _ _ _ _ => False) ?_
    dsimp only [lkSfV2DeclDepthNoMDataSpec]; rw [ite_eq_left (by decide)]; exact ⟨rfl, rfl⟩
  · refine hStd3 (rt, 0#64, envRaw, 0#64, ()) m0 _ (fun _ _ _ _ => False) ?_
    dsimp only [lkSfV2CheckStd3DeclSpec]; rw [ite_eq_left (by decide)]; exact ⟨rfl, rfl⟩

/-- `0`-hypothesis (`isForall = false`) pure non-vacuity witness for `sfV2Std3GateFns`,
`LkDeclGuardOk` (`M = 0` on a concrete non-trivial theorem), `LkDeclStd3GateOk` acceptance of
safe non-`Quot*` declarations and rejection of unsafe/partial/opaque/mutual declarations, and
`TrEnvCastB` on `VEnv.empty`. -/
theorem wit_v2_gate_soundness_properties_zero_hyp :
    (∀ f ∈ sfV2Std3GateFns, f ∈ lkSfV2AdLayerMod.fns) ∧
    (∃ d : LkDecl, LkDeclGuardOk 64 d ∧
      LkDeclStd3GateOk LkHeapMap.empty LkDecodeEnvData.empty d ∧
      ∀ e ∈ lkDeclAllExprs d, lkMDataDepth e = 0 ∧ LkExprEmptyMData e ∧
        roExprNamesDepthOk (lkExprToRo e)) ∧
    (∀ ov, ¬ LkDeclStd3GateOk LkHeapMap.empty LkDecodeEnvData.empty (.opaqueDecl ov)) ∧
    (∀ vs, ¬ LkDeclStd3GateOk LkHeapMap.empty LkDecodeEnvData.empty (.mutualDefnDecl vs)) ∧
    (∀ dv, dv.safety ≠ .safeDef →
      ¬ LkDeclStd3GateOk LkHeapMap.empty LkDecodeEnvData.empty (.defnDecl dv)) ∧
    (∀ lps np tys,
      ¬ LkDeclStd3GateOk LkHeapMap.empty LkDecodeEnvData.empty (.inductDecl lps np tys true)) ∧
    TrEnvCastB (fun k => k ≤ 8) VBudget.top VBudget.top Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} := by
  let ty : LkExpr := .forallE .anonymous (.sort .zero) (.sort .zero) .default
  let d : LkDecl := .thmDecl ⟨⟨.anonymous, [], ty⟩, .sort .zero, []⟩
  have hOk : LkDeclGuardOk 64 d := by
    dsimp only [LkDeclGuardOk, LkCValGuardOk, LkExprGuardOk, lkNameDepth, d, ty]
    exact ⟨by decide,
      ⟨by decide, (fun _ h => by cases h), by decide, by decide, by decide, by decide⟩, by decide⟩
  have hStd3Ok : LkDeclStd3GateOk LkHeapMap.empty LkDecodeEnvData.empty d :=
    ⟨⟨(fun h => by cases h), (fun h => by cases h),
      (fun h => by cases h), (fun h => by cases h)⟩,
     ⟨(fun h => by cases h), (fun h => by cases h),
      (fun h => by cases h), (fun h => by cases h)⟩⟩
  have hRej :=
    lkDeclStd3GateOk_rejects_unsafe (H := LkHeapMap.empty) (envD := LkDecodeEnvData.empty)
  exact ⟨sfV2Std3GateFns_subset_adLayer,
    ⟨d, hOk, hStd3Ok, fun e he => let ⟨h1, h2, h3⟩ := lkDeclGuardOk_no_mdata_all hOk e he
      ⟨h1, h2, h3 (by decide)⟩⟩,
    hRej.1, hRej.2.1, hRej.2.2.1, hRej.2.2.2,
    trEnvCastB_empty rfl (fun _ _ h => h)⟩

end

/-! ## Compile-Time `0`-Hypothesis (`isForall = false`) & Direct `#assert_std3` Guards -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [``wit_sfV2Std3GateEnv_has_both_zero_hyp,
             ``wit_v2_both_gates_exec_zero_hyp,
             ``wit_v2_gate_soundness_properties_zero_hyp] do
    let some info := env.find? nm | throwError "missing {nm}"
    if info.type.isForall then
      throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

#assert_std3 witV2GateRo
#assert_std3 witV2GateΨ
#assert_std3 wit_sfV2Std3GateEnv_has_both_zero_hyp
#assert_std3 wit_v2_both_gates_exec_zero_hyp
#assert_std3 wit_v2_gate_soundness_properties_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpWitness
