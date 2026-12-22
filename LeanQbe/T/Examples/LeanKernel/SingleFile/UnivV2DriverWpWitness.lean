/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpTop
import LeanQbe.T.StepSimp
import LeanQbe.T.RodataLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Single-File Driver — `0`-Hypothesis Concrete `Mem 64` Witness
(`SingleFile/UnivV2DriverWpWitness`)

Compile-time `#eval`-verified **`0`-hypothesis (`isForall = false`)** witness (`0` ISA imports,
`framecalc.check true`, `autoImplicit false`, `XPost := False`, `100%` direct `#assert_std3`,
`0` `sorry`/`axiom`/`unsafe`/`maxHeartbeats`, `0` new `structure`/`inductive`/`class`/`abbrev`)
exercising on concrete `Mem 64`:
1. Concrete relocated `.rodata`/`.data.rel.ro` `v2WitRo` conforming to the 1-entry Kissat V2
   module `lkSfV2FullModWithRodata "lk_sf_native_bin_table"` (`[bvSolveVerifiedBin.toTableEntry
   "bv_solve_trig"]`, including baked-in `2,018`-byte `mv_kissat`).
2. All `4` compiled PIC accessors (`lk_sf_v2_native_bin_table_ptr`,
   `lk_sf_v2_native_bin_table_count`, `lk_sf_v2_builtin_mv_ptr`, `lk_sf_v2_builtin_mv_len`) under
   `Func.wpRoInd v2WitRo v2WitEmptyEnv v2WitPsi`.
3. Baked-in `mv_kissat` decode (`lk_sf_decode_mode_v_blob_builtin_mv_ro_wp`) on concrete
   `v2WitMemDec` inhabiting `lkDecodeModel.inv` + `sfModeVSpecMem` (`np = 12`, `"evalNativeBinRc"`,
   `"NativeBinWp"`, `"ByteArray.mk"` pin handle, `SfModeVBlobSafeMeta`).
4. TRUE 1-input `lk_sf_v2_check_single_file_std3` under compiled `Func.wpRoInd v2WitRo v2WitEnv
   v2WitPsi` on concrete `v2WitMemSf` (valid `20`-byte `.lk` stream `v2WitFileBs`, `4,096`-byte
   slab, `8`-byte `outHits`), enforcing `XPost := False`, `0` leaks, and `CastB` soundness.
-/

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.StepSimp
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Core.Spec
open Env.Decl Env.Spec Env.ProofsEnv Env.DeclCicBridge Env.AddDeclProofs Env.QuotProofs
open TypeChecker.Spec
open _root_.LeanQbe.T.Examples.LeanKernel.Spec
open Spec.Model Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open Kernel KernelV2 Wp Wp2 FullWpBadHdr FullWpPlain FullWpDecode FullWpL1Check
open KissatWitness NativeBinCb NativeBinSpec NativeBinWpCore NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp2 UnivDecodeHelpersWp6
open UnivDecodeHelpersWp7 UnivDecodeHelpersWp8 UnivDecodeHelpersWp9
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivSingleFileTcBase UnivSingleFileDeclLoop UnivModeVTotalSafeAll
open UnivV2DriverWpRo UnivV2DriverWpDeclStep UnivV2DriverWpLoop UnivV2DriverWpModeV
open UnivV2DriverWpTopBase UnivV2DriverWpTop
open scoped LeanQbe.T.FC

set_option framecalc.check true
set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2DriverWpWitness leaked arch imports: {arch.toList}"

/-! ## 0. Compact Private Range, Zero-Memory & Empty-Decode-Zone Helpers -/

private theorem v2w_mem_At_range {base a : BitVec 64} {bs : List UInt8}
    (hnw : base.toNat + bs.length < 2 ^ 64) (hm : a ∈ bs.At base) :
    base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + bs.length := by
  obtain ⟨i, hi, heq⟩ := (mem_At_iff _ _ _).mp hm
  have hTo : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [heq, hTo]; omega

private theorem v2w_inter_empty {m1 m2 : Mem 64} (h : ∀ a, a ∈ m1 → a ∉ m2) :
    m1.inter m2 = ∅ := by
  apply Std.ExtHashMap.ext_getElem?; intro k
  rw [Std.ExtHashMap.getElem?_empty]
  refine Std.ExtHashMap.getElem?_eq_none fun hm => ?_
  have ⟨h1, h2⟩ := Std.ExtHashMap.mem_inter_iff.mp hm
  exact h k h1 h2

private theorem v2w_At_inter_empty {p1 p2 : BitVec 64} {b1 b2 : List UInt8}
    (hnw1 : p1.toNat + b1.length < 2 ^ 64) (hnw2 : p2.toNat + b2.length < 2 ^ 64)
    (hsep : p1.toNat + b1.length ≤ p2.toNat ∨ p2.toNat + b2.length ≤ p1.toNat) :
    (b1.At p1).inter (b2.At p2) = ∅ :=
  v2w_inter_empty fun _ h1 h2 => by
    have r1 := v2w_mem_At_range hnw1 h1; have r2 := v2w_mem_At_range hnw2 h2; omega

private theorem v2w_zero_cell64 (p : BitVec 64) :
    cell64 p 0#64 ((List.replicate 8 (0 : UInt8)).At p) := by
  change (Int.toBytes 8 (0#64 : BitVec 64).toInt).At p = (List.replicate 8 (0 : UInt8)).At p
  rw [show Int.toBytes 8 (0#64 : BitVec 64).toInt = List.replicate 8 (0 : UInt8) by decide]

private theorem v2w_zero_cell32 (p : BitVec 64) :
    cell (t := i32) p 0#32 ((List.replicate 4 (0 : UInt8)).At p) := by
  change (Int.toBytes 4 (0#32 : BitVec 32).toInt).At p = (List.replicate 4 (0 : UInt8)).At p
  rw [show Int.toBytes 4 (0#32 : BitVec 32).toInt = List.replicate 4 (0 : UInt8) by decide]

private theorem v2w_replicate_add {α : Type} (a b : Nat) (x : α) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem v2w_zero_split {a b : Nat} {p : BitVec 64} {P Q : Mem 64 → Prop}
    (hfit : a + b ≤ 2 ^ 64)
    (hP : P ((List.replicate a (0 : UInt8)).At p))
    (hQ : Q ((List.replicate b (0 : UInt8)).At (p + BitVec.ofNat 64 a))) :
    (P ⋆ Q) ((List.replicate (a + b) (0 : UInt8)).At p) := by
  have heq : Eq ((List.replicate (a + b) (0 : UInt8)).At p) =
      (Eq ((List.replicate a (0 : UInt8)).At p) ⋆
       Eq ((List.replicate b (0 : UInt8)).At (p + BitVec.ofNat 64 a))) := by
    rw [v2w_replicate_add]
    simpa [List.length_replicate] using
      eq_append_At p (List.replicate a 0) (List.replicate b 0) (by simp [hfit])
  have h1 : (Eq ((List.replicate a (0 : UInt8)).At p) ⋆
      Eq ((List.replicate b (0 : UInt8)).At (p + BitVec.ofNat 64 a)))
      ((List.replicate (a + b) (0 : UInt8)).At p) := heq ▸ rfl
  exact sep_mono (fun _ h => h ▸ hP) (sep_mono_r (fun _ h => h ▸ hQ) h1)

private theorem v2w_zero_array64 : ∀ (n : Nat) (p : BitVec 64), n * 8 ≤ 2 ^ 64 →
    array64 p (List.replicate n 0#64) ((List.replicate (n * 8) (0 : UInt8)).At p)
  | 0, p, _ => by
      rw [Nat.zero_mul, List.replicate_zero, List.replicate_zero, array64_nil]
      exact (eq_nil_At p).symm ▸ rfl
  | n + 1, p, hfit => by
      rw [List.replicate_succ, array64_cons, show (n + 1) * 8 = 8 + n * 8 by omega]
      exact v2w_zero_split (by omega) (v2w_zero_cell64 p)
        (v2w_zero_array64 n (p + 8#64) (by omega))

private theorem v2w_zero_mheapInv (p : BitVec 64) :
    MultiHeapInv p [] AllocMap.empty ((List.replicate 1552 (0 : UInt8)).At p) := by
  let st0 : MultiHeapState :=
    { active := 0, heaps := List.replicate 64 0#64, bases := List.replicate 64 0#64
    , ends := List.replicate 64 0#64, regs := [] }
  refine ⟨st0, ?_, rfl, rfl, ?_⟩
  · refine ⟨by decide, by simp [st0, mheapMaxRegions], by simp [st0, mheapMaxRegions],
      by simp [st0, mheapMaxRegions], fun _ => rfl, fun h => absurd h (Nat.lt_irrefl 0),
      fun _ _ hi => absurd hi (Nat.not_lt_zero _),
      fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  · have h512 : ∀ q, array64 q (List.replicate 64 0#64)
        ((List.replicate 512 (0 : UInt8)).At q) :=
      fun q => v2w_zero_array64 64 q (by decide)
    have h4 : (array64 (p + 528#64) (List.replicate 64 0#64) ⋆
        array64 (p + 1040#64) (List.replicate 64 0#64))
        ((List.replicate (512 + 512) (0 : UInt8)).At (p + 528#64)) := by
      have h512b : array64 (p + 1040#64) (List.replicate 64 0#64)
          ((List.replicate 512 (0 : UInt8)).At (p + 528#64 + BitVec.ofNat 64 512)) := by
        rw [show p + 528#64 + BitVec.ofNat 64 512 = p + 1040#64 by
          rw [BitVec.add_assoc]; rfl]
        exact h512 (p + 1040#64)
      exact v2w_zero_split (a := 512) (b := 512) (p := p + 528#64) (by decide)
        (h512 (p + 528#64)) h512b
    have h3 : (array64 (p + 16#64) (List.replicate 64 0#64) ⋆
        array64 (p + 528#64) (List.replicate 64 0#64) ⋆
        array64 (p + 1040#64) (List.replicate 64 0#64))
        ((List.replicate (512 + (512 + 512)) (0 : UInt8)).At (p + 16#64)) := by
      have h4b : (array64 (p + 528#64) (List.replicate 64 0#64) ⋆
          array64 (p + 1040#64) (List.replicate 64 0#64))
          ((List.replicate (512 + 512) (0 : UInt8)).At (p + 16#64 + BitVec.ofNat 64 512)) := by
        rw [show p + 16#64 + BitVec.ofNat 64 512 = p + 528#64 by rw [BitVec.add_assoc]; rfl]
        exact h4
      have t := v2w_zero_split (a := 512) (b := 512 + 512) (p := p + 16#64) (by decide)
        (h512 (p + 16#64)) h4b
      fperm t
    have h2 : (cell64 (p + 8#64) 0#64 ⋆ array64 (p + 16#64) (List.replicate 64 0#64) ⋆
        array64 (p + 528#64) (List.replicate 64 0#64) ⋆
        array64 (p + 1040#64) (List.replicate 64 0#64))
        ((List.replicate (8 + (512 + (512 + 512))) (0 : UInt8)).At (p + 8#64)) := by
      have h3b : (array64 (p + 16#64) (List.replicate 64 0#64) ⋆
          array64 (p + 528#64) (List.replicate 64 0#64) ⋆
          array64 (p + 1040#64) (List.replicate 64 0#64))
          ((List.replicate (512 + (512 + 512)) (0 : UInt8)).At
            (p + 8#64 + BitVec.ofNat 64 8)) := by
        rw [show p + 8#64 + BitVec.ofNat 64 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl]
        exact h3
      have t := v2w_zero_split (a := 8) (b := 512 + (512 + 512)) (p := p + 8#64) (by decide)
        (v2w_zero_cell64 (p + 8#64)) h3b
      fperm t
    have h1 := v2w_zero_split (a := 8) (b := 8 + (512 + (512 + 512))) (p := p) (by decide)
      (v2w_zero_cell64 p) h2
    unfold mheapMem; dsimp only [st0, regionsMem]; rw [sep_emp]; fperm h1

private theorem v2w_zero_rtMeta (p : BitVec 64) :
    lkRtMetaMem p
      { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0
      , liveMpzLimbs := 0, oomDrops := 0 }
      ((List.replicate 48 (0 : UInt8)).At (p + 1552#64)) := by
  have h : array64 (p + 1552#64) [0#64, 0#64, 0#64, 0#64, 0#64, 0#64]
      ((List.replicate 48 (0 : UInt8)).At (p + 1552#64)) :=
    v2w_zero_array64 6 (p + 1552#64) (by decide)
  simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h
  unfold lkRtMetaMem; fperm h

private theorem v2w_zero_modeVSpec (p : BitVec 64) :
    FullWpDecode.sfModeVSpecMem p 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32
      ((List.replicate 72 (0 : UInt8)).At p) := by
  have h8 : array64 p [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]
      ((List.replicate 64 (0 : UInt8)).At p) :=
    v2w_zero_array64 8 p (by decide)
  simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h8
  have hTail : (cell (t := i32) (p + 64#64) 0#32 ⋆ cell (t := i32) (p + 68#64) 0#32)
      ((List.replicate (4 + 4) (0 : UInt8)).At (p + 64#64)) := by
    have hc2 : cell (t := i32) (p + 68#64) 0#32
        ((List.replicate 4 (0 : UInt8)).At (p + 64#64 + BitVec.ofNat 64 4)) := by
      rw [show p + 64#64 + BitVec.ofNat 64 4 = p + 68#64 by rw [BitVec.add_assoc]; rfl]
      exact v2w_zero_cell32 (p + 68#64)
    exact v2w_zero_split (a := 4) (b := 4) (p := p + 64#64) (by decide)
      (v2w_zero_cell32 (p + 64#64)) hc2
  have hAll := v2w_zero_split (a := 64) (b := 8) (p := p) (by decide) h8 hTail
  unfold FullWpDecode.sfModeVSpecMem; fperm hAll

private theorem v2w_zero_decodeInv (rt : BitVec 64) :
    lkDecodeModel.inv rt (LkHeapMap.empty, AllocMap.empty) bagEmpty
      ((List.replicate 1600 (0 : UInt8)).At rt) := by
  have hm := v2w_zero_split (a := 1552) (b := 48) (p := rt) (by decide)
    (v2w_zero_mheapInv rt) (v2w_zero_rtMeta rt)
  let rm0 : LkRtMeta :=
    { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0
    , liveMpzLimbs := 0, oomDrops := 0 }
  let w : LkDecodeZoneData rt LkHeapMap.empty LkHeapMap.empty [] AllocMap.empty 0 AllocMap.empty :=
    { regs := [], live := AllocMap.empty, rm := rm0, addrs := [], dsRest := [], dsCapBytes := 0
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

public section

/-! ## 1. Concrete Relocated `.rodata`/`.data.rel.ro` (`v2WitRo`) & `RoConformsAt` -/

/-- Concrete 1-entry Kissat V2 module with `.data.rel.ro` dispatch table + baked-in `mv_kissat`. -/
@[expose] def v2WitMod : LeanQbe.T.Module :=
  lkSfV2FullModWithRodata "lk_sf_native_bin_table"
    [bvSolveVerifiedBin.toTableEntry "bv_solve_trig"]

@[expose] def v2WitTrigPtr : BitVec 64 := 0x10000#64
@[expose] def v2WitTblPtr : BitVec 64 := 0x10100#64
@[expose] def v2WitCntPtr : BitVec 64 := 0x10200#64
@[expose] def v2WitMvPtr : BitVec 64 := 0x100000#64
@[expose] def v2WitMvLenPtr : BitVec 64 := 0x200000#64
@[expose] def v2WitBvFnPtr : BitVec 64 := 0x400000#64
@[expose] def v2WitAccelCbPtr : BitVec 64 := 0x401000#64
@[expose] def v2WitExecCbPtr : BitVec 64 := 0x402000#64

@[expose] def v2WitTrigBs : List UInt8 := bvSolveVerifiedBin.triggerName.toUTF8.data.toList

@[expose] def v2WitTblBs : List UInt8 :=
  u64ToLeBytes v2WitTrigPtr ++
  u64ToLeBytes (BitVec.ofNat 64 bvSolveVerifiedBin.triggerName.utf8ByteSize) ++
  u64ToLeBytes v2WitBvFnPtr ++
  u64ToLeBytes (BitVec.ofNat 64 bvSolveVerifiedBin.maxWorkCap) ++
  u64ToLeBytes (BitVec.ofNat 64 bvSolveVerifiedBin.outLen)

@[expose] def v2WitCntBs : List UInt8 := u64ToLeBytes 1#64

@[expose] def v2WitMvLenBs : List UInt8 := u64ToLeBytes (BitVec.ofNat 64 mv_kissat.length)

/-- Concrete `RoState` mapping all `5` `.rodata`/`.data.rel.ro` objects of `v2WitMod` into
disjoint low addresses `[0x10000, 0x200008)`. -/
@[expose] def v2WitRo : RoState where
  mem :=
    (v2WitTrigBs.At v2WitTrigPtr).union
      ((v2WitTblBs.At v2WitTblPtr).union
        ((v2WitCntBs.At v2WitCntPtr).union
          ((mv_kissat.At v2WitMvPtr).union (v2WitMvLenBs.At v2WitMvLenPtr))))
  addr := fun s =>
    if s = "bv_solve_trig" then some v2WitTrigPtr
    else if s = "lk_sf_native_bin_table" then some v2WitTblPtr
    else if s = "lk_sf_native_bin_count" then some v2WitCntPtr
    else if s = "lk_sf_v2_builtin_mv_bytes" then some v2WitMvPtr
    else if s = "lk_sf_v2_builtin_mv_len_val" then some v2WitMvLenPtr
    else none
  codeAddr := fun s =>
    if s = bvSolveVerifiedBin.fn then some v2WitBvFnPtr
    else if s = "lk_sf_v2_accel_cb" then some v2WitAccelCbPtr
    else if s = "lk_sf_corevm_exec_cb" then some v2WitExecCbPtr
    else none

private theorem v2WitRo_mem_lt {a : BitVec 64} (hm : a ∈ v2WitRo.mem) : a.toNat < 0x200008 := by
  dsimp only [v2WitRo] at hm
  simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hm
  have h1 : v2WitTrigBs.length = 49 := by decide
  have h2 : v2WitTblBs.length = 40 := by decide
  have h3 : v2WitCntBs.length = 8 := rfl
  have h4 : mv_kissat.length = 2018 := mv_kissat_length_eq
  have h5 : v2WitMvLenBs.length = 8 := rfl
  rcases hm with h | h | h | h | h
  · have r := v2w_mem_At_range (by simp [v2WitTrigPtr, h1]) h; simp [v2WitTrigPtr, h1] at r; omega
  · have r := v2w_mem_At_range (by simp [v2WitTblPtr, h2]) h; simp [v2WitTblPtr, h2] at r; omega
  · have r := v2w_mem_At_range (by simp [v2WitCntPtr, h3]) h; simp [v2WitCntPtr, h3] at r; omega
  · have r := v2w_mem_At_range (by simp [v2WitMvPtr, h4]) h; simp [v2WitMvPtr, h4] at r; omega
  · have r := v2w_mem_At_range (by simp [v2WitMvLenPtr, h5]) h
    simp [v2WitMvLenPtr, h5] at r; omega

private theorem v2WitRo_disj_hi {m : Mem 64}
    (hhi : ∀ a, a ∈ m → 0x200008 ≤ a.toNat) : m.inter v2WitRo.mem = ∅ :=
  v2w_inter_empty fun a hm hr => by
    have h1 := hhi a hm; have h2 := v2WitRo_mem_lt hr; omega

/-- Concrete `RoConformsAt v2WitMod v2WitRo` proof (all `5` `.rodata`/`.data.rel.ro` sections,
including `.roPtr`/`.fnPtr` relocations and `2,018`-byte baked-in `mv_kissat`). -/
theorem v2WitRo_conforms : RoConformsAt v2WitMod v2WitRo := by
  have hTrigL : v2WitTrigBs.length = 49 := by decide
  have hTblL : v2WitTblBs.length = 40 := by decide
  have hCntL : v2WitCntBs.length = 8 := rfl
  have hMvL : mv_kissat.length = 2018 := mv_kissat_length_eq
  have hLenL : v2WitMvLenBs.length = 8 := rfl
  have hMvNe : mv_kissat.isEmpty = false := by
    cases h : mv_kissat with
    | nil => exact absurd (congrArg List.length h) (by rw [mv_kissat_length_eq]; decide)
    | cons _ _ => rfl
  have hNodup : v2WitMod.roNames.Nodup := by
    dsimp [v2WitMod, lkSfV2FullModWithRodata, Module.roNames, mkLkSfV2NativeBinRodataDefs,
      mkNativeBinRodataDefs, mkLkSfV2BuiltinMvRodataDefs, VerifiedNativeBin.toTableEntry]
    decide
  refine ⟨hNodup, emp, ?_⟩
  rw [sep_emp]
  dsimp only [v2WitMod, lkSfV2FullModWithRodata, mkLkSfV2NativeBinRodataDefs,
    mkNativeBinRodataDefs, mkLkSfV2BuiltinMvRodataDefs, VerifiedNativeBin.toTableEntry,
    List.map, List.flatMap, List.append_nil, List.cons_append, List.nil_append]
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.cons_append,
    List.nil_append, List.flatten_cons, List.flatten_nil, List.length_cons, List.length_nil,
    Nat.zero_add]
  rw [hMvNe]; simp only [Bool.false_eq_true, ↓reduceIte]
  have h45 : (Eq (mv_kissat.At v2WitMvPtr) ⋆ Eq (v2WitMvLenBs.At v2WitMvLenPtr))
      ((mv_kissat.At v2WitMvPtr).union (v2WitMvLenBs.At v2WitMvLenPtr)) :=
    sep_iff.mpr ⟨_, _, rfl, v2w_At_inter_empty (by simp [v2WitMvPtr, hMvL])
      (by simp [v2WitMvLenPtr, hLenL]) (Or.inl (by simp [v2WitMvPtr, v2WitMvLenPtr, hMvL])),
      rfl, rfl⟩
  have h345 : (Eq (v2WitCntBs.At v2WitCntPtr) ⋆
      (Eq (mv_kissat.At v2WitMvPtr) ⋆ Eq (v2WitMvLenBs.At v2WitMvLenPtr)))
      ((v2WitCntBs.At v2WitCntPtr).union
        ((mv_kissat.At v2WitMvPtr).union (v2WitMvLenBs.At v2WitMvLenPtr))) :=
    sep_iff.mpr ⟨_, _, rfl, v2w_inter_empty fun a ha hb => by
      have r1 := v2w_mem_At_range (by simp [v2WitCntPtr, hCntL]) ha
      simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hb
      rcases hb with h | h
      · have r2 := v2w_mem_At_range (by simp [v2WitMvPtr, hMvL]) h
        simp [v2WitCntPtr, v2WitMvPtr, hCntL, hMvL] at r1 r2; omega
      · have r2 := v2w_mem_At_range (by simp [v2WitMvLenPtr, hLenL]) h
        simp [v2WitCntPtr, v2WitMvLenPtr, hCntL, hLenL] at r1 r2; omega, rfl, h45⟩
  have h2345 : (Eq (v2WitTblBs.At v2WitTblPtr) ⋆
      (Eq (v2WitCntBs.At v2WitCntPtr) ⋆
        (Eq (mv_kissat.At v2WitMvPtr) ⋆ Eq (v2WitMvLenBs.At v2WitMvLenPtr))))
      ((v2WitTblBs.At v2WitTblPtr).union
        ((v2WitCntBs.At v2WitCntPtr).union
          ((mv_kissat.At v2WitMvPtr).union (v2WitMvLenBs.At v2WitMvLenPtr)))) :=
    sep_iff.mpr ⟨_, _, rfl, v2w_inter_empty fun a ha hb => by
      have r1 := v2w_mem_At_range (by simp [v2WitTblPtr, hTblL]) ha
      simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hb
      rcases hb with h | h | h
      · have r2 := v2w_mem_At_range (by simp [v2WitCntPtr, hCntL]) h
        simp [v2WitTblPtr, v2WitCntPtr, hTblL, hCntL] at r1 r2; omega
      · have r2 := v2w_mem_At_range (by simp [v2WitMvPtr, hMvL]) h
        simp [v2WitTblPtr, v2WitMvPtr, hTblL, hMvL] at r1 r2; omega
      · have r2 := v2w_mem_At_range (by simp [v2WitMvLenPtr, hLenL]) h
        simp [v2WitTblPtr, v2WitMvLenPtr, hTblL, hLenL] at r1 r2; omega, rfl, h345⟩
  have hAll : (Eq (v2WitTrigBs.At v2WitTrigPtr) ⋆
      (Eq (v2WitTblBs.At v2WitTblPtr) ⋆
        (Eq (v2WitCntBs.At v2WitCntPtr) ⋆
          (Eq (mv_kissat.At v2WitMvPtr) ⋆ Eq (v2WitMvLenBs.At v2WitMvLenPtr)))))
      v2WitRo.mem :=
    sep_iff.mpr ⟨_, _, rfl, v2w_inter_empty fun a ha hb => by
      have r1 := v2w_mem_At_range (by simp [v2WitTrigPtr, hTrigL]) ha
      simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hb
      rcases hb with h | h | h | h
      · have r2 := v2w_mem_At_range (by simp [v2WitTblPtr, hTblL]) h
        simp [v2WitTrigPtr, v2WitTblPtr, hTrigL, hTblL] at r1 r2; omega
      · have r2 := v2w_mem_At_range (by simp [v2WitCntPtr, hCntL]) h
        simp [v2WitTrigPtr, v2WitCntPtr, hTrigL, hCntL] at r1 r2; omega
      · have r2 := v2w_mem_At_range (by simp [v2WitMvPtr, hMvL]) h
        simp [v2WitTrigPtr, v2WitMvPtr, hTrigL, hMvL] at r1 r2; omega
      · have r2 := v2w_mem_At_range (by simp [v2WitMvLenPtr, hLenL]) h
        simp [v2WitTrigPtr, v2WitMvLenPtr, hTrigL, hLenL] at r1 r2; omega, rfl, h2345⟩
  have hev0 : (RodataDef.ofBytes "bv_solve_trig" bvSolveVerifiedBin.triggerName.toUTF8
      (align := 1) (isGlobal := false)).evalBytesAt v2WitRo.addr v2WitRo.codeAddr =
      some v2WitTrigBs := by
    simp [RodataDef.ofBytes, RodataDef.evalBytesAt, RodataItem.listEvalBytesAt,
      RodataItem.evalBytesAt, v2WitTrigBs]
  have hev1 : RodataDef.evalBytesAt v2WitRo.addr v2WitRo.codeAddr
      { name := "lk_sf_native_bin_table", align := 8
      , items :=
          [ .roPtr "bv_solve_trig" 0
          , .bytes (ByteArray.mk
              (u64ToLeBytes (BitVec.ofNat 64 bvSolveVerifiedBin.triggerName.utf8ByteSize)).toArray)
          , .fnPtr bvSolveVerifiedBin.fn
          , .bytes (ByteArray.mk
              (u64ToLeBytes (BitVec.ofNat 64 bvSolveVerifiedBin.maxWorkCap)).toArray)
          , .bytes (ByteArray.mk
              (u64ToLeBytes (BitVec.ofNat 64 bvSolveVerifiedBin.outLen)).toArray) ]
      , isGlobal := true } = some v2WitTblBs := by
    simp [RodataDef.evalBytesAt, RodataItem.listEvalBytesAt, RodataItem.evalBytesAt,
      v2WitRo, v2WitTblBs, List.append_assoc]
  have hev2 : RodataDef.evalBytesAt v2WitRo.addr v2WitRo.codeAddr
      { name := "lk_sf_native_bin_count", align := 8
      , items := [.bytes (ByteArray.mk (u64ToLeBytes 1#64).toArray)], isGlobal := true } =
      some v2WitCntBs := by
    simp [RodataDef.evalBytesAt, RodataItem.listEvalBytesAt, RodataItem.evalBytesAt, v2WitCntBs]
  have hev3 : RodataDef.evalBytesAt v2WitRo.addr v2WitRo.codeAddr
      { name := "lk_sf_v2_builtin_mv_bytes", align := 8
      , items := [.bytes (ByteArray.mk mv_kissat.toArray)], isGlobal := true } =
      some mv_kissat := by
    simp [RodataDef.evalBytesAt, RodataItem.listEvalBytesAt, RodataItem.evalBytesAt]
  have hev4 : RodataDef.evalBytesAt v2WitRo.addr v2WitRo.codeAddr
      { name := "lk_sf_v2_builtin_mv_len_val", align := 8
      , items := [.bytes (ByteArray.mk (u64ToLeBytes (BitVec.ofNat 64 mv_kissat.length)).toArray)]
      , isGlobal := true } = some v2WitMvLenBs := by
    simp [RodataDef.evalBytesAt, RodataItem.listEvalBytesAt, RodataItem.evalBytesAt, v2WitMvLenBs]
  unfold rodataMemAt
  refine ⟨v2WitTrigPtr, v2WitTrigBs, rfl, hev0, by decide, by decide,
    by rw [← RodataDef.evalBytesAt_length hev0, hTrigL]; decide,
    sep_mono_r (fun _ h => ?_) hAll⟩
  refine ⟨v2WitTblPtr, v2WitTblBs, rfl, hev1, by decide, by decide,
    by rw [← RodataDef.evalBytesAt_length hev1, hTblL]; decide,
    sep_mono_r (fun _ h => ?_) h⟩
  refine ⟨v2WitCntPtr, v2WitCntBs, rfl, hev2, by decide, by decide,
    by rw [← RodataDef.evalBytesAt_length hev2, hCntL]; decide,
    sep_mono_r (fun _ h => ?_) h⟩
  refine ⟨v2WitMvPtr, mv_kissat, rfl, hev3, by decide, by decide,
    by rw [← RodataDef.evalBytesAt_length hev3, hMvL]; decide,
    sep_mono_r (fun _ h => ?_) h⟩
  refine ⟨v2WitMvLenPtr, v2WitMvLenBs, rfl, hev4, by decide, by decide,
    by rw [← RodataDef.evalBytesAt_length hev4, hLenL]; decide,
    by dsimp only [rodataMemAt]; rw [sep_emp]; exact h⟩

/-! ## 2. Concrete Mutable Memories (`v2WitMemDec`, `v2WitMemSf`) & Compiled `Env` (`v2WitEnv`) -/

/-- Valid `20`-byte empty-stream `.lk` file (`sfMagic = "LKSF"`, `0` names/levels/exprs/decls). -/
@[expose] def v2WitFileBs : List UInt8 := [0x4C, 0x4B, 0x53, 0x46] ++ List.replicate 16 0

theorem v2WitFileBs_decode : sfDecodeFilePure v2WitFileBs = some [] := rfl

@[expose] def v2WitRt : BitVec 64 := 0x1000000#64
@[expose] def v2WitOutMv : BitVec 64 := 0x1000640#64
@[expose] def v2WitFilePtr : BitVec 64 := 0x2000000#64
@[expose] def v2WitSlabPtr : BitVec 64 := 0x2010000#64
@[expose] def v2WitHitsPtr : BitVec 64 := 0x2020000#64

/-- Concrete `1,672`-byte mutable `Mem 64` at `0x1000000#64` inhabiting
`lkDecodeModel.inv v2WitRt (LkHeapMap.empty, AllocMap.empty) bagEmpty ⋆ sfModeVSpecMem`. -/
@[expose] def v2WitMemDec : Mem 64 := (List.replicate 1672 (0 : UInt8)).At v2WitRt

/-- Concrete mutable `Mem 64` for TRUE 1-input `lk_sf_v2_check_single_file_std3`:
`20`-byte valid `.lk` stream + `4,096`-byte slab + `8`-byte `outHits` cell. -/
@[expose] def v2WitMemSf : Mem 64 :=
  (v2WitFileBs.At v2WitFilePtr).union
    (((List.replicate 4096 (0 : UInt8)).At v2WitSlabPtr).union
      ((List.replicate 8 (0 : UInt8)).At v2WitHitsPtr))

@[expose] def v2WitPsi : CodeSpecEnv := fun _ _ _ _ _ _ _ => False

@[expose] def v2WitEmptyEnv : Env := fun _ _ _ _ _ _ _ => False

private def v2WitEnv0 : Env :=
  fun f as bs xs m Q X =>
    (∃ (_ : f = "c0_mheap_malloc") (ha : [i64, i64] = as) (hr : [i64] = bs),
      c0MheapMallocSpec (ha ▸ xs) m (fun r m' => Q (hr ▸ r) m') X ∨
      lkSfV2RoDisjSpec v2WitRo.mem c0MheapMallocSpec
        (ha ▸ xs) m (fun r m' => Q (hr ▸ r) m') X) ∨
    (∃ (_ : f = "c0_mheap_free") (ha : [i64, i64] = as) (hr : [] = bs),
      c0MheapFreeSpec (ha ▸ xs) m (fun r m' => Q (hr ▸ r) m') X) ∨
    (∃ (_ : f = "lk_env_init") (ha : [i64, i32] = as) (hr : [] = bs),
      sfEnvInitSpec (ha ▸ xs) m (fun r m' => Q (hr ▸ r) m') X) ∨
    (∃ (_ : f = "lk_env_destroy") (ha : [i64, i64] = as) (hr : [] = bs),
      lkEnvDestroyExtSpec (ha ▸ xs) m (fun r m' => Q (hr ▸ r) m') X) ∨
    (∃ (_ : f = "lk_tc_state_init") (ha : [i64, i64, i64, i64] = as) (hr : [i32] = bs),
      lkTcStateInitExtSpec (ha ▸ xs) m (fun r m' => Q (hr ▸ r) m') X) ∨
    (∃ (_ : f = "lk_tc_state_destroy") (ha : [i64] = as) (hr : [] = bs),
      lkTcStateDestroyExtSpec (ha ▸ xs) m (fun r m' => Q (hr ▸ r) m') X) ∨
    (∃ (_ : f = "lk_cpp0_accel_hooks_init") (ha : [i64, i64, i64, i32] = as) (hr : [] = bs),
      lkCpp0AccelHooksInitSpec (ha ▸ xs) m (fun r m' => Q (hr ▸ r) m') X) ∨
    (∃ (_ : f = "lk_rt_init") (ha : [i64] = as) (hr : [] = bs),
      lkSfV2RoDisjSpec v2WitRo.mem lkRtInitSpec (ha ▸ xs) m (fun r m' => Q (hr ▸ r) m') X) ∨
    (∃ (_ : f = "lk_rt_add_region") (ha : [i64, i64, i64] = as) (hr : [i64] = bs),
      lkSfV2RoDisjSpec v2WitRo.mem lkRtAddRegionSpec
        (ha ▸ xs) m (fun r m' => Q (hr ▸ r) m') X) ∨
    (∃ (_ : f = "lk_rt_destroy") (ha : [i64] = as) (hr : [] = bs),
      lkRtDestroySpec (ha ▸ xs) m (fun r m' => Q (hr ▸ r) m') X) ∨
    (∃ (_ : f = "lk_sf_decode_file") (ha : [i64, i64, i64, i64, i64] = as) (hr : [i32] = bs),
      lkSfV2RoDisjSpec v2WitRo.mem (univDecodeFileSpec lkDecodeModel)
        (ha ▸ xs) m (fun r m' => Q (hr ▸ r) m') X) ∨
    (∃ (_ : f = "lk_sf_decode_mode_v_blob") (ha : [i64, i64, i64] = as) (hr : [i32] = bs),
      lkSfV2RoDisjSpec v2WitRo.mem (univDecodeModeVBlobRoSpec v2WitRo lkDecodeModel)
        (ha ▸ xs) m (fun r m' => Q (hr ▸ r) m') X) ∨
    (∃ (_ : f = "lk_sf_free_mode_v_spec") (ha : [i64, i64] = as) (hr : [] = bs),
      univFreeModeVSpecSpec lkDecodeModel (ha ▸ xs) m (fun r m' => Q (hr ▸ r) m') X) ∨
    (∃ (_ : f = "lk_sf_free_obj_array") (ha : [i64, i64, i64] = as) (hr : [] = bs),
      univFreeObjArraySpec lkDecodeModel (ha ▸ xs) m (fun r m' => Q (hr ▸ r) m') X)

private def v2WitFns : List Fn :=
  [ lk_sf_v2_native_bin_table_ptr, lk_sf_v2_native_bin_table_count
  , lk_sf_v2_builtin_mv_ptr, lk_sf_v2_builtin_mv_len
  , lk_sf_v2_check_decls_hooks, lk_sf_v2_check_file_from_empty
  , lk_sf_v2_check_file_mode_v_with_jit, lk_sf_v2_run_arena_decoded
  , lk_sf_v2_check_arena_native ]

private def v2WitClosed (Γ : Env) : Prop :=
  Env.le v2WitEnv0 Γ ∧
  ∀ fn ∈ v2WitFns, ∀ (as bs : List Ty) (xs : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost)
    (ha : fn.as = as) (hr : fn.rs = bs),
    Func.wpRoInd v2WitRo Γ v2WitPsi fn.body (ha ▸ xs) m (fun r m' => Q (hr ▸ r) m') X →
    Γ fn.name as bs xs m Q X

/-- Least fixed-point `Env` closing `v2WitEnv0` under compiled `Func.wpRoInd` of all `4` PIC
accessors and all `5` compiled V2 driver functions (`0` stubbed V2 driver functions!). -/
def v2WitEnv : Env :=
  fun f as bs xs m Q X => ∀ Γ : Env, v2WitClosed Γ → Γ f as bs xs m Q X

private theorem v2WitEnv_base : Env.le v2WitEnv0 v2WitEnv :=
  fun _ _ _ _ _ _ _ h0 _ hCl => hCl.1 _ _ _ _ _ _ _ h0

private theorem v2WitEnv_fn {fn : Fn} (hmem : fn ∈ v2WitFns) :
    ∀ xs m Q X, Func.wpRoInd v2WitRo v2WitEnv v2WitPsi fn.body xs m Q X →
      v2WitEnv fn.name fn.as fn.rs xs m Q X :=
  fun xs m Q X hwp Γ hCl =>
    hCl.2 fn hmem fn.as fn.rs xs m Q X rfl rfl
      (wpRoInd_conseq (RoState.CodeExtends.refl v2WitRo) (fun _ _ _ _ _ _ _ h => h Γ hCl)
        (fun _ _ _ _ _ _ _ h => h) (fun _ _ h => h) (fun _ _ _ _ h => h) _ m hwp)

/-! ## 3. Compile-Time `#eval`-Verified `0`-Hypothesis Concrete `Mem 64` Witness -/

/-- **Flagship `0`-Hypothesis (`isForall = false`) Concrete `Mem 64` Witness** exercising:
1. `RoConformsAt v2WitMod v2WitRo` (1-entry Kissat `.data.rel.ro` table + baked-in `mv_kissat`).
2. All `4` compiled PIC accessors under `Func.wpRoInd v2WitRo v2WitEmptyEnv v2WitPsi`
   on `v2WitMemSf`.
3. Baked-in `mv_kissat` decode (`univDecodeModeVBlobRoSpec`) on concrete `v2WitMemDec` yielding
   `univDecodeModeVBlobPure mv_kissat = some mvM`, `np = 12#64`, `"evalNativeBinRc"`,
   `"NativeBinWp"`, `"ByteArray.mk"` pin handle, and `SfModeVBlobSafeMeta mvM`.
4. TRUE 1-input compiled `lk_sf_v2_check_single_file_std3.body` on concrete `v2WitMemSf`
   (`XPost := False`, `0` leaks, `outHits` updated, `rc = 0#64 → CastB` soundness) + well-formed
   5-arg `NativeAbi` (`lkSfV2SingleFileStd3Abi 4096`) & `lkSfV2SingleFileStd3Dom` membership! -/
theorem lk_sf_v2_driver_wp_zero_hyp_witness :
    RoConformsAt v2WitMod v2WitRo ∧
    Func.wpRoInd v2WitRo v2WitEmptyEnv v2WitPsi lk_sf_v2_native_bin_table_ptr.body () v2WitMemSf
      (fun (r, ()) m' => r = v2WitTblPtr ∧ m' = v2WitMemSf) (fun _ _ _ _ => False) ∧
    Func.wpRoInd v2WitRo v2WitEmptyEnv v2WitPsi lk_sf_v2_native_bin_table_count.body () v2WitMemSf
      (fun (r, ()) m' => r = 1#64 ∧ m' = v2WitMemSf) (fun _ _ _ _ => False) ∧
    Func.wpRoInd v2WitRo v2WitEmptyEnv v2WitPsi lk_sf_v2_builtin_mv_ptr.body () v2WitMemSf
      (fun (r, ()) m' => r = v2WitMvPtr ∧ m' = v2WitMemSf) (fun _ _ _ _ => False) ∧
    Func.wpRoInd v2WitRo v2WitEmptyEnv v2WitPsi lk_sf_v2_builtin_mv_len.body () v2WitMemSf
      (fun (r, ()) m' => r = 2018#64 ∧ m' = v2WitMemSf) (fun _ _ _ _ => False) ∧
    Func.wp UnivDecodeBridgeWpSpecs.lkDecodeBridgeEnv Decode.lk_sf_decode_mode_v_blob.body
      (v2WitRt, v2WitMvPtr, v2WitOutMv, ()) (v2WitMemDec.union v2WitRo.mem)
      (fun rets m' =>
        ((fun _ => match rets with
          | (rc, ()) => rc ≠ 0#32 ∨
            ∃ (st' : DecodeSt) (ev cs pins : BitVec 64) (pes : List PinEntryTuple)
              (mvM : UnivModeVBlob),
              univDecodeModeVBlobPure mv_kissat = some mvM ∧
              pins ≠ 0#64 ∧ pes.length = 12 ∧
              lkDecodeModel.den st' ev (.name (lkStrName1 "evalNativeBinRc")) ∧
              lkDecodeModel.den st' cs (.expr (.const (lkStrName1 "NativeBinWp") [])) ∧
              (∃ pe ∈ pes, pe.1 ≠ 0#64 ∧
                lkDecodeModel.den st' pe.1 (.name (lkStrName2 "ByteArray" "mk"))) ∧
              SfModeVBlobSafeMeta mvM) ⋆ Eq v2WitRo.mem) m')
      (fun _ _ _ _ => False) ∧
    Func.wpRoInd v2WitRo v2WitEnv v2WitPsi lk_sf_v2_check_single_file_std3.body
      (v2WitSlabPtr, 4096#64, v2WitFilePtr, BitVec.ofNat 64 v2WitFileBs.length, v2WitHitsPtr, ())
      v2WitMemSf
      (fun (rc64, ()) m' =>
        (∃ (hits : BitVec 64) (Rh : Mem 64 → Prop), (cell64 v2WitHitsPtr hits ⋆ Rh) m') ∧
        (rc64 = 0#64 →
          ∃ ds : List LkDecl, sfDecodeFilePure v2WitFileBs = some ds ∧ SfStreamSoundCastB8))
      (fun _ _ _ _ => False) ∧
    (lkSfV2SingleFileStd3Abi 4096).wellFormed 1 = true ∧
    lkSfV2SingleFileStd3Dom 4096 maxNativeArenaBytes #[v2WitFileBs] = true := by
  have hconf := v2WitRo_conforms
  obtain ⟨pTbl, pCnt, pMv, pLen, _, _, _, _, haTbl, haCnt, haMv, haLen, _, _, _, _, hlds⟩ :=
    rodataMemAt_extract_v2_bvSolveTable "bv_solve_trig" hconf
  have hpTbl : pTbl = v2WitTblPtr := Option.some.inj (by simpa [v2WitRo] using haTbl.symm)
  have hpCnt : pCnt = v2WitCntPtr := Option.some.inj (by simpa [v2WitRo] using haCnt.symm)
  have hpMv : pMv = v2WitMvPtr := Option.some.inj (by simpa [v2WitRo] using haMv.symm)
  have hpLen : pLen = v2WitMvLenPtr := Option.some.inj (by simpa [v2WitRo] using haLen.symm)
  subst hpTbl; subst hpCnt; subst hpMv; subst hpLen
  have hSfDisj : v2WitMemSf.inter v2WitRo.mem = ∅ := v2WitRo_disj_hi fun a hm => by
    dsimp only [v2WitMemSf] at hm
    simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hm
    rcases hm with h | h | h
    · have r := v2w_mem_At_range (by simp [v2WitFilePtr, v2WitFileBs]) h
      simp only [v2WitFilePtr, BitVec.toNat_ofNat] at r; omega
    · have r := v2w_mem_At_range
        (by rw [List.length_replicate]; decide) h
      simp only [v2WitSlabPtr, BitVec.toNat_ofNat] at r; omega
    · have r := v2w_mem_At_range
        (by rw [List.length_replicate]; decide) h
      simp only [v2WitHitsPtr, BitVec.toNat_ofNat] at r; omega
  have hDecDisj : v2WitMemDec.inter v2WitRo.mem = ∅ := v2WitRo_disj_hi fun a hm => by
    have r := v2w_mem_At_range (by rw [List.length_replicate]; decide) hm
    simp only [v2WitRt, BitVec.toNat_ofNat] at r; omega
  have hLoadSf := hlds v2WitMemSf hSfDisj
  -- 1. All 4 compiled PIC accessors under `v2WitEmptyEnv`:
  have hPic1 := lk_sf_v2_native_bin_table_ptr_wpRoInd v2WitRo v2WitEmptyEnv v2WitPsi () v2WitMemSf
    (fun (r, ()) m' => r = v2WitTblPtr ∧ m' = v2WitMemSf) (fun _ _ _ _ => False)
    ⟨v2WitTblPtr, haTbl, rfl, rfl⟩
  have hPic2 := lk_sf_v2_native_bin_table_count_wpRoInd v2WitRo v2WitEmptyEnv v2WitPsi () v2WitMemSf
    (fun (r, ()) m' => r = 1#64 ∧ m' = v2WitMemSf) (fun _ _ _ _ => False)
    ⟨v2WitCntPtr, 1#64, haCnt, hLoadSf.1, rfl, rfl⟩
  have hPic3 := lk_sf_v2_builtin_mv_ptr_wpRoInd v2WitRo v2WitEmptyEnv v2WitPsi () v2WitMemSf
    (fun (r, ()) m' => r = v2WitMvPtr ∧ m' = v2WitMemSf) (fun _ _ _ _ => False)
    ⟨v2WitMvPtr, haMv, rfl, rfl⟩
  have hPic4 := lk_sf_v2_builtin_mv_len_wpRoInd v2WitRo v2WitEmptyEnv v2WitPsi () v2WitMemSf
    (fun (r, ()) m' => r = 2018#64 ∧ m' = v2WitMemSf) (fun _ _ _ _ => False)
    ⟨v2WitMvLenPtr, BitVec.ofNat 64 mv_kissat.length, haLen, hLoadSf.2,
      ⟨by rw [mv_kissat_length_eq], rfl⟩⟩
  -- 2. Baked-in `mv_kissat` decode on concrete `v2WitMemDec`:
  have hmDec : (lkDecodeModel.inv v2WitRt (LkHeapMap.empty, AllocMap.empty) bagEmpty ⋆
      FullWpDecode.sfModeVSpecMem v2WitOutMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
      emp) v2WitMemDec := by
    rw [sep_emp]
    have hMv0 : FullWpDecode.sfModeVSpecMem v2WitOutMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
        0#32 0#32 ((List.replicate 72 (0 : UInt8)).At (v2WitRt + BitVec.ofNat 64 1600)) := by
      rw [show v2WitRt + BitVec.ofNat 64 1600 = v2WitOutMv by decide]
      exact v2w_zero_modeVSpec v2WitOutMv
    exact v2w_zero_split (a := 1600) (b := 72) (p := v2WitRt) (by decide)
      (v2w_zero_decodeInv v2WitRt) hMv0
  have hMvSub : ∀ d ∈ mkLkSfV2BuiltinMvRodataDefs mv_kissat, d ∈ v2WitMod.rodata := fun d hd => by
    dsimp only [v2WitMod, lkSfV2FullModWithRodata, mkLkSfV2NativeBinRodataDefs]
    exact List.mem_append_right _ hd
  obtain ⟨_, Rro0, hro0⟩ := v2WitRo_conforms
  have hMvDec := lk_sf_decode_mode_v_blob_builtin_mv_ro_wp
    (Q := fun (rc, ()) _ => rc ≠ 0#32 ∨
      ∃ (st' : DecodeSt) (ev cs pins : BitVec 64) (pes : List PinEntryTuple)
        (mvM : UnivModeVBlob),
        univDecodeModeVBlobPure mv_kissat = some mvM ∧
        pins ≠ 0#64 ∧ pes.length = 12 ∧
        lkDecodeModel.den st' ev (.name (lkStrName1 "evalNativeBinRc")) ∧
        lkDecodeModel.den st' cs (.expr (.const (lkStrName1 "NativeBinWp") [])) ∧
        (∃ pe ∈ pes, pe.1 ≠ 0#64 ∧
          lkDecodeModel.den st' pe.1 (.name (lkStrName2 "ByteArray" "mk"))) ∧
        SfModeVBlobSafeMeta mvM)
    (hrt := by decide) (hpMv := by decide) (hout := by decide) hDecDisj hMvSub hro0 haMv hmDec
    (hErr := fun _ _ _ _ hne _ _ => Or.inl hne)
    (hOk := fun st' _ ev cs pins _ pes _ mvM _ _ hPure hPr =>
      Or.inr ⟨st', ev, cs, pins, pes, mvM, hPure, hPr.2.1, hPr.2.2.1,
        hPr.2.2.2.2.2.1, hPr.2.2.2.2.2.2.2.1, hPr.2.2.2.2.2.2.2.2.1,
        hPr.2.2.2.2.2.2.2.2.2.2.2.1⟩)
  -- 3. TRUE 1-input compiled `lk_sf_v2_check_single_file_std3` on concrete `v2WitMemSf`:
  have hmSf : (bytes v2WitFilePtr v2WitFileBs ⋆ region v2WitSlabPtr (4096#64 : BitVec 64).toNat ⋆
      (if v2WitHitsPtr = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 v2WitHitsPtr old m) ⋆
      emp) v2WitMemSf := by
    rw [sep_emp, ite_eq_right (by decide : v2WitHitsPtr ≠ 0#64)]
    have h23 : (region v2WitSlabPtr 4096 ⋆
        (fun m => ∃ old : BitVec 64, cell64 v2WitHitsPtr old m))
        (((List.replicate 4096 (0 : UInt8)).At v2WitSlabPtr).union
          ((List.replicate 8 (0 : UInt8)).At v2WitHitsPtr)) :=
      sep_iff.mpr ⟨_, _, rfl, v2w_At_inter_empty (by rw [List.length_replicate]; decide)
        (by rw [List.length_replicate]; decide)
        (Or.inl (by rw [List.length_replicate]; decide)),
        ⟨List.replicate 4096 0, List.length_replicate, rfl⟩, ⟨0#64, v2w_zero_cell64 v2WitHitsPtr⟩⟩
    have h123 : (bytes v2WitFilePtr v2WitFileBs ⋆
        (region v2WitSlabPtr 4096 ⋆ (fun m => ∃ old : BitVec 64, cell64 v2WitHitsPtr old m)))
        v2WitMemSf :=
      sep_iff.mpr ⟨_, _, rfl, v2w_inter_empty fun a ha hb => by
        have r1 := v2w_mem_At_range (by simp [v2WitFilePtr, v2WitFileBs]) ha
        simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hb
        rcases hb with h | h
        · have r2 := v2w_mem_At_range (by rw [List.length_replicate]; decide) h
          simp only [v2WitFilePtr, v2WitSlabPtr, v2WitFileBs, List.length_cons,
            List.length_nil, List.length_append, List.length_replicate, BitVec.toNat_ofNat] at r1 r2
          omega
        · have r2 := v2w_mem_At_range (by rw [List.length_replicate]; decide) h
          simp only [v2WitFilePtr, v2WitHitsPtr, v2WitFileBs, List.length_cons,
            List.length_nil, List.length_append, List.length_replicate, BitVec.toNat_ofNat] at r1 r2
          omega, rfl, h23⟩
    have h4096 : (4096#64 : BitVec 64).toNat = 4096 := rfl
    rw [h4096]; fperm h123
  have hInM : SpecMono (fun _ _ _ _ => False : Spec [i64, i64, i64, i64, i32, i64] [i32]) :=
    fun _ _ _ _ _ _ h _ => False.elim h
  have hSfWp := lk_sf_v2_check_single_file_std3_total_safe_and_sound v2WitRo v2WitEnv v2WitPsi
    (S_declIn := fun _ _ _ _ => False) (S_declOut := fun _ _ _ _ => False)
    (DeclPre := fun _ => False)
    (EnvInv := fun _ _ _ => True) (TcInv := fun _ _ _ _ => True) (MvTcInv := fun _ _ _ _ => True)
    hInM hInM
    (fun xs m Q X h => v2WitEnv_base _ _ _ xs m Q X (Or.inl ⟨rfl, rfl, rfl, Or.inl h⟩))
    (fun xs m Q X h => v2WitEnv_base _ _ _ xs m Q X (Or.inr (Or.inl ⟨rfl, rfl, rfl, h⟩)))
    (fun xs m Q X h => v2WitEnv_base _ _ _ xs m Q X (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h⟩))))
    (fun xs m Q X h => v2WitEnv_base _ _ _ xs m Q X
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h⟩)))))
    (fun _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    (fun xs m Q X h => v2WitEnv_base _ _ _ xs m Q X
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h⟩))))))
    (fun xs m Q X h => v2WitEnv_base _ _ _ xs m Q X
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h⟩)))))))
    (fun xs m Q X h => v2WitEnv_base _ _ _ xs m Q X
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h⟩))))))))
    (fun xs m Q X h => v2WitEnv_fn (fn := lk_sf_v2_native_bin_table_ptr)
      (by simp [v2WitFns]) xs m Q X
      (lk_sf_v2_native_bin_table_ptr_wpRoInd v2WitRo v2WitEnv v2WitPsi xs m Q X h))
    (fun xs m Q X h => v2WitEnv_fn (fn := lk_sf_v2_native_bin_table_count)
      (by simp [v2WitFns]) xs m Q X
      (lk_sf_v2_native_bin_table_count_wpRoInd v2WitRo v2WitEnv v2WitPsi xs m Q X h))
    (fun xs m Q X h => v2WitEnv_base _ _ _ xs m Q X
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h⟩)))))))))
    (fun xs m Q X h => v2WitEnv_base _ _ _ xs m Q X
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨rfl, rfl, rfl, h⟩))))))))))
    (fun xs m Q X h => v2WitEnv_base _ _ _ xs m Q X
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h⟩)))))))))))
    (fun xs m Q X h => v2WitEnv_base _ _ _ xs m Q X (Or.inl ⟨rfl, rfl, rfl, Or.inr h⟩))
    (v2WitEnv_fn (fn := lk_sf_v2_run_arena_decoded) (by simp [v2WitFns]))
    (fun xs m Q X h => v2WitEnv_base _ _ _ xs m Q X
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h⟩))))))))))))
    (fun xs m Q X h => v2WitEnv_base _ _ _ xs m Q X
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h⟩)))))))))))))
    (fun xs m Q X h => v2WitEnv_base _ _ _ xs m Q X
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h⟩))))))))))))))
    (fun xs m Q X h => v2WitEnv_base _ _ _ xs m Q X
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, h⟩))))))))))))))
    (fun _ _ _ _ h => False.elim h)
    (v2WitEnv_fn (fn := lk_sf_v2_check_decls_hooks) (by simp [v2WitFns]))
    (v2WitEnv_fn (fn := lk_sf_v2_check_file_from_empty) (by simp [v2WitFns]))
    (v2WitEnv_fn (fn := lk_sf_v2_check_file_mode_v_with_jit) (by simp [v2WitFns]))
    hconf (by decide)
    (fun p hp => by
      have heq : p = v2WitMvPtr := Option.some.inj (by simpa [v2WitRo] using hp.symm)
      rw [heq]; decide)
    (fun xs m Q X h => v2WitEnv_fn (fn := lk_sf_v2_builtin_mv_len)
      (by simp [v2WitFns]) xs m Q X
      (lk_sf_v2_builtin_mv_len_wpRoInd v2WitRo v2WitEnv v2WitPsi xs m Q X h))
    (fun xs m Q X h => v2WitEnv_fn (fn := lk_sf_v2_builtin_mv_ptr)
      (by simp [v2WitFns]) xs m Q X
      (lk_sf_v2_builtin_mv_ptr_wpRoInd v2WitRo v2WitEnv v2WitPsi xs m Q X h))
    (fun xs m Q X h => v2WitEnv_fn (fn := lk_sf_v2_check_arena_native) (by simp [v2WitFns]) xs m Q X
      (wpRoInd_mono (fun _ _ hq => hq) (fun _ _ _ _ hf => False.elim hf) _ m h))
    (pCb := v2WitAccelCbPtr) (by simp [v2WitRo, bvSolveVerifiedBin])
    (pExec := v2WitExecCbPtr) (by simp [v2WitRo, bvSolveVerifiedBin])
    (fun _ _ _ _ _ => trivial)
    (by decide) (by simp [v2WitFileBs]) hSfDisj
    (fun ds hds d hd => by rw [v2WitFileBs_decode] at hds; cases hds; cases hd)
    (by intros; unfold SfMvTcInvLocal; intros; trivial)
    (by intros; unfold SfDeclStepTotalSafe; intros; exfalso; assumption)
    (by intros; unfold lkSfV2LoopStepSoundCastB; intros; exfalso; assumption)
    hmSf
    (Q := fun (_, ()) m' => ∃ (hits : BitVec 64) (Rh : Mem 64 → Prop),
      (cell64 v2WitHitsPtr hits ⋆ Rh) m')
    (fun _ hits _ Rh hm' => by
      rw [ite_eq_right (by decide : v2WitHitsPtr ≠ 0#64)] at hm'
      exact ⟨hits, emp ⋆ Rh, by fperm hm'⟩)
  exact ⟨hconf, hPic1, hPic2, hPic3, hPic4, hMvDec, hSfWp,
    lkSfV2SingleFileStd3Abi_wellFormed_one 4096,
    lkSfV2SingleFileStd3Dom_of_len (by decide) (by simp [v2WitFileBs, maxNativeArenaBytes])⟩

end

/-! ## 4. Compile-Time `0`-Hypothesis (`isForall = false`) & `100%` `#assert_std3` Guards -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nm := ``lk_sf_v2_driver_wp_zero_hyp_witness
  let some info := env.find? nm | throwError "missing {nm}"
  if info.type.isForall then
    throwError "{nm} must be 0-hypothesis (isForall = false), got: {info.type}"

#assert_std3 v2WitMod
#assert_std3 v2WitTrigPtr
#assert_std3 v2WitTblPtr
#assert_std3 v2WitCntPtr
#assert_std3 v2WitMvPtr
#assert_std3 v2WitMvLenPtr
#assert_std3 v2WitBvFnPtr
#assert_std3 v2WitAccelCbPtr
#assert_std3 v2WitExecCbPtr
#assert_std3 v2WitTrigBs
#assert_std3 v2WitTblBs
#assert_std3 v2WitCntBs
#assert_std3 v2WitMvLenBs
#assert_std3 v2WitRo
#assert_std3 v2WitRo_conforms
#assert_std3 v2WitFileBs
#assert_std3 v2WitFileBs_decode
#assert_std3 v2WitRt
#assert_std3 v2WitOutMv
#assert_std3 v2WitFilePtr
#assert_std3 v2WitSlabPtr
#assert_std3 v2WitHitsPtr
#assert_std3 v2WitMemDec
#assert_std3 v2WitMemSf
#assert_std3 v2WitPsi
#assert_std3 v2WitEmptyEnv
#assert_std3 v2WitEnv
#assert_std3 lk_sf_v2_driver_wp_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpWitness
