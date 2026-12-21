/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Hypothesis (`isForall = false`) Witness & Slot Discharge for `lk_env_add_quot`
(`SingleFile/UnivLeafQuotSafeWitness`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, `0` hypotheses
verified at compile time with `isForall = false`!):

1. **Direct `lk_env_add_quot` Slot Discharge (`SfAddDeclLeafQuotSlot`):**
   - `SfAddDeclLeafQuotSlot`: exact 4-field `lk_env_add_quot` contract slot shared by
     `SfAddDeclLeafTotalSafe`, `SfAddDeclLeafUpdQuotSlot`, and `SfSafeSnapLeaf2Slot` (`S_quot`,
     `hQM`, `hQuotHas`, `hQuotSafe`, `XPost := False`).
   - `sfAddDeclLeafQuotSlot_canon`: unconditional discharge directly inside
     `sfCanonΓL1 lkSfRtLiveMod ro` from `sfCanonΓL1_has_env_add_quot_safe`,
     `lkEnvAddQuotSafeSpec_mono`, and `lkEnvAddQuotSafeSpec_hQuotSafe` (`0` mocks).
2. **Concrete `0`-Hypothesis (`isForall = false`) Real-C0 Execution Witnesses:**
   - `lkSfRtLiveMod_fns_nodup`: `0`-hyp proof of `(lkSfRtLiveMod.fns.map Fn.name).Nodup`.
   - `wit_sfCanonΓL1_has_env_add_quot_zero_hyp`: `0`-hyp canonical `sfCanonΓL1` membership of
     real compiled `lk_env_add_quot` with `lkEnvAddQuotSafeSpec` (`0` mocks, `0` `Env.override`).
   - `wit_env_add_quot_safe_zero_hyp`: constructs a concrete finite `Mem 64` hosting a valid
     `LkRuntime` (`MultiHeapInv` + `lkRtMetaMem`) at `0x100000#64` and a valid empty `LkEnv`
     (`LkDecodeEnvData.empty`, `qi = 256#32`, i.e., `quot_init = false`, `clean_valid = true`) at
     `0x100640#64`, and fires **REAL COMPILED `lk_env_add_quot`** directly inside
     `sfCanonΓL1 lkSfRtLiveMod witQuotRo` (`0` mocks, `XPost := False`), preserving
     `LkDecodePreservesReach`, `sfSafeEnvInv`, and `lkDecodeModel.inv`! -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Env.Spec Env.ProofsEnv Env.QuotProofs Kernel FullWpCanon
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivDeclStepTotalSafeAddDeclBase UnivLeafQuotSafeCore
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivLeafQuotSafeWitness leaked arch imports: {arch.toList}"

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
  rw [← replicate_add, List.length_replicate] at e
  exact e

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
  simp only [↓reduceIte]
  refine ⟨trivial, trivial, ?_⟩
  unfold lkEnvFullMem lkEnvStructMem
  framecalc using hm

public section

attribute [local irreducible] sfCanonΓL1

/-! ## 1. Direct `lk_env_add_quot` Slot Discharge (`SfAddDeclLeafQuotSlot`) -/

/-- Exact 4-field `lk_env_add_quot` contract slot shared by `SfAddDeclLeafTotalSafe`,
`SfAddDeclLeafUpdQuotSlot`, and `SfSafeSnapLeaf2Slot` (`XPost := False`, OOM-safe). -/
structure SfAddDeclLeafQuotSlot (Γ1 : Env) (rt : BitVec 64) where
  S_quot : Spec [i64, i64, i64] [i32]
  hQM : SpecMono S_quot
  hQuotHas : Γ1.Has "lk_env_add_quot" S_quot
  hQuotSafe : ∀ {pool envRaw : BitVec 64} {envData : LkDecodeEnvData}
      {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]},
    sfSafeEnvInv st envRaw envData →
    (lkDecodeModel.inv rt st (bagAdd envData.bag rest) ⋆ envData.mem st envRaw ⋆ F) m →
    (∀ (rc : BitVec 32) (st' : DecodeSt) (ex' : Bag) (envData' : LkDecodeEnvData) (m' : Mem 64),
      LkDecodePreservesReach st st' rest (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv st' envRaw envData' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData'.bag rest)) ⋆
       envData'.mem st' envRaw ⋆ F) m' → Q (rc, ()) m') →
    S_quot (rt, pool, envRaw, ()) m Q (fun _ _ _ _ => False)

/-- Unconditional discharge of `SfAddDeclLeafQuotSlot` directly inside
`sfCanonΓL1 lkSfRtLiveMod ro` from real compiled `lk_env_add_quot` (`0` mocks)! -/
@[expose] def sfAddDeclLeafQuotSlot_canon (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (rt : BitVec 64) :
    SfAddDeclLeafQuotSlot (sfCanonΓL1 lkSfRtLiveMod ro) rt where
  S_quot := lkEnvAddQuotSafeSpec
  hQM := lkEnvAddQuotSafeSpec_mono
  hQuotHas := sfCanonΓL1_has_env_add_quot_safe ro hnd
  hQuotSafe := fun hEnv hm hQ => lkEnvAddQuotSafeSpec_hQuotSafe hEnv hm hQ

/-! ## 2. Zero-Hypothesis (`isForall = false`) Concrete Finite-`Mem 64` Execution Witnesses -/

private theorem map_filter_key {α : Type 1} {β : Type 0} (g : α → β) (p : β → Bool) :
    ∀ xs : List α, (xs.filter (fun x => p (g x))).map g = (xs.map g).filter p
  | [] => rfl
  | x :: xs => by
    simp only [List.filter_cons, List.map_cons]
    cases p (g x) <;> simp [map_filter_key g p xs]

private def nameOnlyMod (fns : List Fn) : LeanQbe.T.Module :=
  { fns := fns.map (fun f => ⟨f.name, [], [], fun _ _ _ => .ret ()⟩)
    externs := []
    exits := [] }

/-- Empty read-only segment state used for `0`-hypothesis concrete execution witnesses. -/
@[expose] def witQuotRo : RoState := ⟨fun _ => none, ∅, fun _ => none⟩

/-- `0`-hypothesis proof that `lkSfRtLiveMod`'s function names are duplicate-free. -/
theorem lkSfRtLiveMod_fns_nodup : (lkSfRtLiveMod.fns.map Fn.name).Nodup := by
  have hCore : ((nameOnlyMod lkSfRtCoreEnv_fns).fns.map Fn.name).Nodup :=
    Module.fns_namesNodup_of_checkAcyclicTrie (by t_kernel_rfl)
  have hMap : (nameOnlyMod lkSfRtCoreEnv_fns).fns.map Fn.name =
      lkSfRtCoreEnv_fns.map Fn.name := by
    simp [nameOnlyMod, List.map_map]
  rw [hMap] at hCore
  have hF : (lkSfRtCoreEnv_fns.filter (fun f => lkSfRtLiveNames.contains f.name)).map Fn.name =
      (lkSfRtCoreEnv_fns.map Fn.name).filter (fun nm => lkSfRtLiveNames.contains nm) :=
    map_filter_key Fn.name (fun nm => lkSfRtLiveNames.contains nm) lkSfRtCoreEnv_fns
  change ((lkSfRtCoreEnv_fns.filter (fun f => lkSfRtLiveNames.contains f.name)).map Fn.name).Nodup
  exact hF ▸ hCore.filter _

/-- `0`-hypothesis (`isForall = false`) canonical `sfCanonΓL1` membership of real compiled
`lk_env_add_quot` with `lkEnvAddQuotSafeSpec` (`0` mocks, `0` `Env.override`). -/
theorem wit_sfCanonΓL1_has_env_add_quot_zero_hyp :
    (sfCanonΓL1 lkSfRtLiveMod witQuotRo).Has "lk_env_add_quot" lkEnvAddQuotSafeSpec :=
  sfCanonΓL1_has_env_add_quot_safe witQuotRo lkSfRtLiveMod_fns_nodup

/-- **Master `0`-Hypothesis (`isForall = false`) Concrete Finite-`Mem 64` Witness:**
Constructs a concrete finite `Mem 64` hosting a valid `LkRuntime` (`MultiHeapInv` + `lkRtMetaMem`)
at `0x100000#64` and a valid empty `LkEnv` (`LkDecodeEnvData.empty`, `qi = 256#32`, i.e.,
`quot_init = false`, `clean_valid = true`) at `0x100640#64`, and fires **REAL COMPILED
`lk_env_add_quot`** directly inside `sfCanonΓL1 lkSfRtLiveMod witQuotRo` (`0` mocks, `0`
`Env.override`, `XPost := False`), preserving `LkDecodePreservesReach`, `sfSafeEnvInv`, and
`lkDecodeModel.inv`! -/
theorem wit_env_add_quot_safe_zero_hyp :
    ∃ (rt envRaw : BitVec 64) (ed : LkDecodeEnvData) (st : DecodeSt) (rest : Bag)
      (F : Mem 64 → Prop) (m : Mem 64),
      (ed.qi &&& 1#32) = 0#32 ∧
      sfSafeEnvInv st envRaw ed ∧
      (lkDecodeModel.inv rt st (bagAdd ed.bag rest) ⋆ ed.mem st envRaw ⋆ F) m ∧
      (sfCanonΓL1 lkSfRtLiveMod witQuotRo) "lk_env_add_quot" [i64, i64, i64] [i32]
        (rt, 0#64, envRaw, ()) m
        (fun (_, ()) m' =>
          ∃ (st' : DecodeSt) (ex' : Bag) (ed' : LkDecodeEnvData),
            LkDecodePreservesReach st st' rest (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF) ∧
            sfSafeEnvInv st' envRaw ed' ∧
            (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd ed'.bag rest)) ⋆
              ed'.mem st' envRaw ⋆ F) m')
        (fun _ _ _ _ => False) := by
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
    rw [e1, hadd1, e2, hadd2, e3, hadd3] at h0
    unfold zbytes; framecalc using h0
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
  refine ⟨rt, envRaw, LkDecodeEnvData.empty, st, bagEmpty, emp, m0, by decide, hEnv, hmAll, ?_⟩
  exact wit_sfCanonΓL1_has_env_add_quot_zero_hyp _ _ _ _
    (lkEnvAddQuotSafeSpec_hQuotSafe hEnv hmAll fun _ st' ex' ed' _ hpr hEnv' hm' =>
      ⟨st', ex', ed', hpr, hEnv', hm'⟩)

end

/-! ## 3. Compile-Time `0`-Hypothesis (`isForall = false`) & Direct `#assert_std3` Guards -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [``lkSfRtLiveMod_fns_nodup,
             ``wit_sfCanonΓL1_has_env_add_quot_zero_hyp,
             ``wit_env_add_quot_safe_zero_hyp] do
    let some info := env.find? nm | throwError "missing {nm}"
    if info.type.isForall then
      throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

#assert_std3 SfAddDeclLeafQuotSlot
#assert_std3 sfAddDeclLeafQuotSlot_canon
#assert_std3 witQuotRo
#assert_std3 lkSfRtLiveMod_fns_nodup
#assert_std3 wit_sfCanonΓL1_has_env_add_quot_zero_hyp
#assert_std3 wit_env_add_quot_safe_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
