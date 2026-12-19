/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeAll
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Proofs
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Hypothesis Concrete Finite-`Mem 64` Non-Vacuity Witnesses for Mode-V Total Safety
(`SingleFile/UnivModeVTotalSafeWitness`)

100% architecture-free (`0` ISA imports `#eval` guard, `0` hypotheses `isForall = false` on ALL
headline witness theorems!, `0` mocks, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`):

1. **Concrete Invariants & Mode-V Hook Block (`mvWit_concrete_invariants_zeroHyp`, `0` hyps!):**
   Inhabits `sfSafeEnvInv`, `sfSafeMvTcInv`, `SfMvTcInvLocal`, `lkDecodeModeVBlkInv sfSafeMvTcInv`,
   `lkDecodeModeVBlkInv_safe_local`, `lkDecodeModeVBlkInv_sync_mvEnv`, and anti-vacuity rejections
   (`¬ sfSafeMvTcInv ...`) on a concrete finite `Mem 64` (`witBlkMem`) and concrete 4-object heap
   `witSt0` (`QuotInfo` pin + `Sort 0`).
2. **Real Compiled `lk_sf_native_bin_cb.body` Execution (`mvWit_real_native_bin_cb_exec_zeroHyp`,
   `0` hyps, `0` mocks!):**
   Directly executes REAL compiled **`lk_sf_native_bin_cb.body`** on concrete finite `Mem 64` across
   null args (`rt = 0#64`), upstream env (`upEnv = 0xDEAD#64`), malformed ctx (`nBins = 0#64`), AND
   scalar trigger `e = 1#64` through REAL compiled **`lk_sf_nb_recognize_trigger.body`** → REAL
   compiled **`lk_ro_is_ptr.body`**, plus unconditional `bvSolve_universal_alignedSlabIndep` &
   `multi5_universal_alignedSlabIndep` positive witnesses!
3. **Real Compiled `lk_sf_nat_from_sized_bytes`, `lk_sf_corevm_exec_cb`, `lk_sf_mode_v_cb`, &
   `lk_tc_accel_dispatch` Execution (`mvWit_real_corevm_and_modev_cb_exec_zeroHyp`, `0` hyps,
   `0` mocks!):**
   Directly executes REAL compiled `lk_sf_nat_from_sized_bytes.body` (`[0x42]` → `lkBox 0x142#64`),
   `lk_sf_corevm_exec_cb.body` (`scrLen = 16385#64` → `0#32`), `lk_sf_mode_v_cb.body`
   (`upEnv = 0x1234#64` → `0#64`), and `lkTcAccelDispatch_modeV_total_safe` (Plain & Mode-V)!
4. **Concrete `#[bs_kissat, mv_kissat]` & Malformed Mode-V Arena Total-Safety Witness
   (`mvWit_kissat_modeV_arena_safeInv_zeroHyp`, `0` hyps!):**
   Instantiates `lkSfModeVArenaSpec_univ_total_safe_domSafe` on real `#[bs_kissat, mv_kissat]` and
   `#[bs_kissat_bad_hdr, mv_kissat]` using concrete `sfSafeEnvInv`, `sfSafeMvTcInv`, and `witRo`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeWitness

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Core.Expr Core.ExprMap
open Env.Spec Env.ProofsEnv
open TypeChecker.AccelHook TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.EngineWpState TypeChecker.LiveAccelWp
open Accel.Hook.Codec Accel.Hook.Spec Accel.Hook.Proofs
open Decode Kernel Wp Wp2 ByteSemBridge KissatWitness
open FullWpCanon FullWpBadHdr FullWpPlain
open NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti
open UnivCanonAxiomsWpBase
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp6 UnivDecodeHelpersWp7
open UnivDecodeHelpersWp8 UnivDecodeHelpersWp9
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps UnivDecodeBridgeWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop UnivArenaTotalSafetyWpAll
open UnivPolicyEnforceWpBase UnivPolicyEnforceWpAll UnivPolicyEnforceWpArena
open UnivNativeBinSlabIndepBitblast UnivNativeBinSlabIndepAll
open UnivModeVTotalSafeBase UnivModeVTotalSafeCb UnivModeVTotalSafeAll
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivModeVTotalSafeWitness leaked arch imports: {arch.toList}"

private theorem wit_cell64_bytes_eq (a v : BitVec 64) :
    cell64 a v ((Int.toBytes 8 v.toInt).At a) := rfl

private theorem wit_cell32_bytes_eq (a : BitVec 64) (v : BitVec 32) :
    cell (t := i32) a v ((Int.toBytes 4 v.toInt).At a) := rfl

private theorem wit_disj_at_of_lt {a b : BitVec 64} {xs ys : List UInt8}
    (hlt : a.toNat + xs.length ≤ b.toNat) (hfit : b.toNat + ys.length < 2 ^ 64) :
    (xs.At a).inter (ys.At b) = ∅ := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]
  intro k hk
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
  obtain ⟨i, hi, rfl⟩ := (mem_At_iff xs a k).mp hk.1
  obtain ⟨j, hj, heq⟩ := (mem_At_iff ys b _).mp hk.2
  have h1 := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  omega

private theorem wit_union_assoc (m1 m2 m3 : Mem 64) :
    (m1.union m2).union m3 = m1.union (m2.union m3) := by
  apply ExtHashMap.ext_getElem?; intro k
  simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
  exact (Option.or_assoc).symm

private theorem wit_disj_union_left {m1 m2 m3 : Mem 64}
    (h13 : m1.inter m3 = ∅) (h23 : m2.inter m3 = ∅) :
    (m1.union m2).inter m3 = ∅ := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
    ExtHashMap.mem_union_iff] at hk
  rcases hk.1 with h1 | h2
  · exact ExtHashMap.eq_empty_iff_forall_not_mem.mp h13 k
      (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h1, hk.2⟩)
  · exact ExtHashMap.eq_empty_iff_forall_not_mem.mp h23 k
      (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h2, hk.2⟩)

private theorem wit_sep_at_union {a b : BitVec 64} {xs ys : List UInt8}
    {P Q : Mem 64 → Prop} (hP : P (xs.At a)) (hQ : Q (ys.At b))
    (hlt : a.toNat + xs.length ≤ b.toNat) (hfit : b.toNat + ys.length < 2 ^ 64) :
    (P ⋆ Q) ((xs.At a).union (ys.At b)) :=
  sep_iff.mpr ⟨xs.At a, ys.At b, rfl, wit_disj_at_of_lt hlt hfit, hP, hQ⟩

private theorem wit_at_append (p : BitVec 64) (xs ys : List UInt8) (P Q : Mem 64 → Prop)
    (hfit : xs.length + ys.length ≤ 2 ^ 64) (hP : P (xs.At p))
    (hQ : Q (ys.At (p + BitVec.ofNat 64 xs.length))) :
    (P ⋆ Q) ((xs ++ ys).At p) := by
  have hm := Mem.At_append_sep xs ys p hfit
  have heq : Eq ((xs ++ ys).At p) ((xs ++ ys).At p) := rfl
  rw [hm] at heq
  exact sep_mono (fun _ h => h ▸ hP) (sep_mono_r (fun _ h => h ▸ hQ) heq)

private theorem wit_at_append_eq (p q : BitVec 64) (xs ys : List UInt8) (P Q : Mem 64 → Prop)
    (hq : q = p + BitVec.ofNat 64 xs.length) (hfit : xs.length + ys.length ≤ 2 ^ 64)
    (hP : P (xs.At p)) (hQ : Q (ys.At q)) : (P ⋆ Q) ((xs ++ ys).At p) := by
  subst hq; exact wit_at_append p xs ys P Q hfit hP hQ

private theorem wit_replicate_add {α : Type _} (x : α) :
    ∀ m n : Nat, List.replicate (m + n) x = List.replicate m x ++ List.replicate n x
  | 0, _ => by simp
  | m + 1, n => by
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append,
      wit_replicate_add x m n]

private theorem wit_zeros_cell64 (a : BitVec 64) :
    cell64 a 0#64 ((List.replicate 8 (0 : UInt8)).At a) := by
  have h : List.replicate 8 (0 : UInt8) = Int.toBytes 8 (0#64 : BitVec 64).toInt := by decide
  rw [h]; exact rfl

private theorem wit_zeros_cell32 (a : BitVec 64) :
    cell (t := i32) a 0#32 ((List.replicate 4 (0 : UInt8)).At a) := by
  have h : List.replicate 4 (0 : UInt8) = Int.toBytes 4 (0#32 : BitVec 32).toInt := by decide
  rw [h]; exact rfl

private theorem wit_zeros_split_u64 (a : BitVec 64) (k : Nat) (hfit : k * 8 + 8 ≤ 2 ^ 64) :
    Eq ((List.replicate (8 + k * 8) (0 : UInt8)).At a) =
      (cell64 a 0#64 ⋆ Eq ((List.replicate (k * 8) (0 : UInt8)).At (a + 8#64))) := by
  have hrep : List.replicate (8 + k * 8) (0 : UInt8) =
      List.replicate 8 0 ++ List.replicate (k * 8) 0 := wit_replicate_add 0 8 (k * 8)
  rw [hrep, Mem.At_append_sep _ _ a (by simp; omega)]
  have h0 : Eq ((List.replicate 8 (0 : UInt8)).At a) = cell64 a 0#64 := by
    have hr : List.replicate 8 (0 : UInt8) = Int.toBytes 8 (0#64 : BitVec 64).toInt := by decide
    rw [hr]; rfl
  simp only [List.length_replicate, h0]

public section

/-! ## 1. Concrete `RoState`, 4-Object `DecodeSt`, & Finite-`Mem 64` Mode-V Block -/

/-- Concrete read-only code-address table mapping all 4 Mode-V / NativeBin callbacks to non-null
addresses (`rfl`-computable, `0` hypotheses!). -/
@[expose] def witRo : RoState :=
  { mem := ∅
  , addr := fun _ => none
  , codeAddr := fun s =>
      if s = "lk_sf_mode_v_cb" then some 0x90000#64
      else if s = "lk_sf_corevm_exec_cb" then some 0x91000#64
      else if s = "lk_sf_native_bin_cb" then some 0x92000#64
      else if s = "bv_solve_bytes_buf" then some 0x93000#64
      else none }

@[expose] def witRtPtr : BitVec 64 := 0x100000#64
@[expose] def witEnvPtr : BitVec 64 := 0x200000#64
@[expose] def witBlkPtr : BitVec 64 := 0x201000#64
@[expose] def witPinsPtr : BitVec 64 := 0x202000#64
@[expose] def witWctxPtr : BitVec 64 := 0x203000#64
@[expose] def witCbCtxPtr : BitVec 64 := 0x204000#64
@[expose] def witSort0Ptr : BitVec 64 := 0x300000#64
@[expose] def witCvPtr : BitVec 64 := 0x300040#64
@[expose] def witQvPtr : BitVec 64 := 0x300080#64
@[expose] def witCiPtr : BitVec 64 := 0x3000C0#64

@[expose] def witSort0Obj : LkHeapObj :=
  { hdr := ⟨1#32, 0#16, 1#8, 3#8⟩, cap := 32,
    pay := .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data) }

@[expose] def witCvObj : LkHeapObj :=
  { hdr := ⟨1#32, 0#16, 3#8, 0#8⟩, cap := 32, pay := .ctor [1#64, 1#64, witSort0Ptr] [] }

@[expose] def witQvObj : LkHeapObj :=
  { hdr := ⟨1#32, 0#16, 1#8, 0#8⟩, cap := 32, pay := .ctor [witCvPtr] [0] }

@[expose] def witCiObj : LkHeapObj :=
  { hdr := ⟨1#32, 0#16, 1#8, 4#8⟩, cap := 32, pay := .ctor [witQvPtr] [] }

/-- Concrete 4-object `LkHeapMap` hosting `QuotInfo (.type)` at `witCiPtr = 0x3000C0#64`. -/
@[expose] def witHeapMap : LkHeapMap :=
  (((LkHeapMap.empty.insert witSort0Ptr witSort0Obj).insert witCvPtr witCvObj).insert
    witQvPtr witQvObj).insert witCiPtr witCiObj

/-- Concrete `DecodeSt` for zero-hypothesis invariant & Mode-V block witnesses. -/
@[expose] def witSt0 : DecodeSt := (witHeapMap, AllocMap.empty)

@[expose] def witQuotCi : LkConstInfo :=
  .quotInfo { toConstantVal := { name := .anonymous, levelParams := [], type := .sort .zero },
              kind := .type }

@[expose] def witPinTuple : PinEntryTuple :=
  (1#64, witCiPtr, 0#32, 0#32, 0#64)

@[expose] def witMvBlob : UnivModeVBlob :=
  { rslWpName := some .anonymous, evalWpName := some .anonymous,
    resOkHead := none, prodMkHead := none, csWithinHead := none, csHead := none,
    pins := [{ name := .anonymous, expected := witQuotCi, pinKind := 0 }] }

/-- Concrete `448`-byte byte image for the initialized Mode-V hook block at `witBlkPtr`:
- `+0..216`: `LkDecodeTcStateData.init 1#64 0#64` (`rt = witRtPtr`, `ngPfx = 1#64`, empty caches),
- `+216..248`: `LkSfHookCfg` (`rsl = 1#64`, `ev = 1#64`, `pins = witPinsPtr`, `np = 1#64`),
- `+248..296`: zeroed `LkSfWpTrigger`,
- `+296..400`: `LkSfModeVCtx` (`blk`, `blk+216`, `blk+248`, `0,0,0,0`, `0x91000`, `0..0`),
- `+400..448`: quiescent `LkAccelHooks` (`0x90000`, `blk+296`, `inHook=0`, `wpMode=1`, `0,0,0`). -/
@[expose] def witBlkBytes : List UInt8 :=
  Int.toBytes 8 witRtPtr.toInt ++ List.replicate 16 0 ++
  Int.toBytes 8 (1#64 : BitVec 64).toInt ++ List.replicate 184 0 ++
  Int.toBytes 8 (1#64 : BitVec 64).toInt ++ Int.toBytes 8 (1#64 : BitVec 64).toInt ++
  Int.toBytes 8 witPinsPtr.toInt ++ Int.toBytes 8 (1#64 : BitVec 64).toInt ++
  List.replicate 48 0 ++
  Int.toBytes 8 witBlkPtr.toInt ++ Int.toBytes 8 (witBlkPtr + 216#64).toInt ++
  Int.toBytes 8 (witBlkPtr + 248#64).toInt ++ List.replicate 32 0 ++
  Int.toBytes 8 (0x91000#64 : BitVec 64).toInt ++ List.replicate 40 0 ++
  Int.toBytes 8 (0x90000#64 : BitVec 64).toInt ++ Int.toBytes 8 (witBlkPtr + 296#64).toInt ++
  Int.toBytes 4 (0#32 : BitVec 32).toInt ++ Int.toBytes 4 (1#32 : BitVec 32).toInt ++
  List.replicate 24 0

/-- Concrete `32`-byte pin-array image at `witPinsPtr` holding `witPinTuple`. -/
@[expose] def witPinsBytes : List UInt8 :=
  Int.toBytes 8 (1#64 : BitVec 64).toInt ++ Int.toBytes 8 witCiPtr.toInt ++
  Int.toBytes 4 (0#32 : BitVec 32).toInt ++ Int.toBytes 4 (0#32 : BitVec 32).toInt ++
  Int.toBytes 8 (0#64 : BitVec 64).toInt

/-- Concrete finite `Mem 64` hosting the entire `448`-B Mode-V hook block + `32`-B pin array. -/
@[expose] def witModeVBlkMem : Mem 64 :=
  (witBlkBytes.At witBlkPtr).union (witPinsBytes.At witPinsPtr)

end

private theorem wit_denName_anon : lkDecodeModel.denName witSt0 1#64 .anonymous :=
  ⟨by decide, rfl⟩

private theorem wit_denCinfo_quot : lkDecodeModel.denCinfo witSt0 witCiPtr witQuotCi := by
  refine ⟨by decide, witQvPtr, ⟨by decide, by decide, Or.inl ⟨witCiObj, ?_, rfl, rfl, rfl⟩⟩,
    witCvPtr, ⟨by decide, by decide, Or.inl ⟨witQvObj, ?_, rfl, rfl, rfl⟩⟩,
    1#64, 1#64, witSort0Ptr, ⟨by decide, by decide, Or.inl ⟨witCvObj, ?_, rfl, rfl, rfl⟩⟩,
    rfl, rfl, 1#64, ⟨by decide, by decide, Or.inl ⟨witSort0Obj, ?_, rfl, rfl, rfl⟩⟩,
    rfl, by unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide⟩
  · dsimp only [witSt0, witHeapMap]; exact lkHeapMap_insert_self _ _ _
  · dsimp only [witSt0, witHeapMap]
    rw [lkHeapMap_insert_ne _ (by decide : witQvPtr ≠ witCiPtr)]
    exact lkHeapMap_insert_self _ _ _
  · dsimp only [witSt0, witHeapMap]
    rw [lkHeapMap_insert_ne _ (by decide : witCvPtr ≠ witCiPtr),
      lkHeapMap_insert_ne _ (by decide : witCvPtr ≠ witQvPtr)]
    exact lkHeapMap_insert_self _ _ _
  · dsimp only [witSt0, witHeapMap]
    rw [lkHeapMap_insert_ne _ (by decide : witSort0Ptr ≠ witCiPtr),
      lkHeapMap_insert_ne _ (by decide : witSort0Ptr ≠ witQvPtr),
      lkHeapMap_insert_ne _ (by decide : witSort0Ptr ≠ witCvPtr)]
    exact lkHeapMap_insert_self _ _ _

private theorem wit_modeVBlobDen :
    ModeVBlobDen lkDecodeModel witSt0 1#64 1#64 0#64 0#64 0#64 0#64 [witPinTuple] witMvBlob := by
  refine ⟨⟨by decide, wit_denName_anon⟩, ⟨by decide, wit_denName_anon⟩,
    rfl, rfl, rfl, rfl, rfl, fun i hi1 _ => ?_⟩
  cases i with
  | zero =>
    exact ⟨by dsimp only [List.getElem_cons_zero, witPinTuple]; decide,
      by dsimp only [List.getElem_cons_zero, witPinTuple]; decide,
      rfl, rfl, wit_denName_anon, wit_denCinfo_quot, rfl⟩
  | succ _ => simp at hi1

private theorem wit_tcInit_mem :
    (LkDecodeTcStateData.init 1#64 0#64).mem witSt0 witBlkPtr witRtPtr 0#64 0#64
      ((Int.toBytes 8 witRtPtr.toInt ++ List.replicate 16 0 ++
        Int.toBytes 8 (1#64 : BitVec 64).toInt ++ List.replicate 184 0).At witBlkPtr) := by
  have hMap0 : ∀ p : BitVec 64,
      LkDecodeExprMapData.empty.mem witSt0 p ((List.replicate 24 (0 : UInt8)).At p) := fun p => by
    unfold LkDecodeExprMapData.mem LkDecodeExprMapData.empty lkExprMapMem
    rw [ite_eq_left rfl]
    refine ⟨rfl, rfl, ?_⟩
    have h1 := wit_zeros_split_u64 p 2 (by decide)
    have h2 := wit_zeros_split_u64 (p + 8#64) 1 (by decide)
    have h3 : Eq ((List.replicate 8 (0 : UInt8)).At (p + 16#64)) = cell64 (p + 16#64) 0#64 := by
      have hr : List.replicate 8 (0 : UInt8) = Int.toBytes 8 (0#64 : BitVec 64).toInt := by decide
      rw [hr]; rfl
    have heq : Eq ((List.replicate 24 (0 : UInt8)).At p) ((List.replicate 24 0).At p) := rfl
    rw [show (24 : Nat) = 8 + 2 * 8 from rfl, h1, show (2 * 8 : Nat) = 8 + 1 * 8 from rfl, h2,
      show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl, show 1 * 8 = 8 from rfl,
      h3] at heq
    framecalc using heq
  have hSet0 : ∀ p : BitVec 64,
      LkDecodeExprPsetData.empty.mem witSt0 p ((List.replicate 24 (0 : UInt8)).At p) := fun p => by
    unfold LkDecodeExprPsetData.mem LkDecodeExprPsetData.empty lkExprPsetMem
    rw [ite_eq_left rfl]
    refine ⟨rfl, rfl, ?_⟩
    have h1 := wit_zeros_split_u64 p 2 (by decide)
    have h2 := wit_zeros_split_u64 (p + 8#64) 1 (by decide)
    have h3 : Eq ((List.replicate 8 (0 : UInt8)).At (p + 16#64)) = cell64 (p + 16#64) 0#64 := by
      have hr : List.replicate 8 (0 : UInt8) = Int.toBytes 8 (0#64 : BitVec 64).toInt := by decide
      rw [hr]; rfl
    have heq : Eq ((List.replicate 24 (0 : UInt8)).At p) ((List.replicate 24 0).At p) := rfl
    rw [show (24 : Nat) = 8 + 2 * 8 from rfl, h1, show (2 * 8 : Nat) = 8 + 1 * 8 from rfl, h2,
      show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl, show 1 * 8 = 8 from rfl,
      h3] at heq
    framecalc using heq
  have h184 : (cell64 (witBlkPtr + 32#64) 0#64 ⋆
      LkDecodeExprMapData.empty.mem witSt0 (witBlkPtr + 40#64) ⋆
      LkDecodeExprMapData.empty.mem witSt0 (witBlkPtr + 64#64) ⋆
      LkDecodeExprMapData.empty.mem witSt0 (witBlkPtr + 88#64) ⋆
      LkDecodeExprMapData.empty.mem witSt0 (witBlkPtr + 112#64) ⋆
      LkDecodeExprMapData.empty.mem witSt0 (witBlkPtr + 136#64) ⋆
      LkDecodeExprPsetData.empty.mem witSt0 (witBlkPtr + 160#64) ⋆
      LkDecodeExprPsetData.empty.mem witSt0 (witBlkPtr + 184#64) ⋆
      cell64 (witBlkPtr + 208#64) 0#64)
      ((List.replicate 184 (0 : UInt8)).At (witBlkPtr + 32#64)) := by
    have hrep : List.replicate 184 (0 : UInt8) =
        List.replicate 8 0 ++ (List.replicate 24 0 ++ (List.replicate 24 0 ++
        (List.replicate 24 0 ++ (List.replicate 24 0 ++ (List.replicate 24 0 ++
        (List.replicate 24 0 ++ (List.replicate 24 0 ++ List.replicate 8 0))))))) := by
      simp only [← wit_replicate_add]
    rw [hrep]
    have ht := wit_at_append (witBlkPtr + 32#64) (List.replicate 8 0) _ _ _
      (by simp only [List.length_append, List.length_replicate]; omega) (wit_zeros_cell64 _)
      (wit_at_append _ (List.replicate 24 0) _ _ _
        (by simp only [List.length_append, List.length_replicate]; omega) (hMap0 _)
      (wit_at_append _ (List.replicate 24 0) _ _ _
        (by simp only [List.length_append, List.length_replicate]; omega) (hMap0 _)
      (wit_at_append _ (List.replicate 24 0) _ _ _
        (by simp only [List.length_append, List.length_replicate]; omega) (hMap0 _)
      (wit_at_append _ (List.replicate 24 0) _ _ _
        (by simp only [List.length_append, List.length_replicate]; omega) (hMap0 _)
      (wit_at_append _ (List.replicate 24 0) _ _ _
        (by simp only [List.length_append, List.length_replicate]; omega) (hMap0 _)
      (wit_at_append _ (List.replicate 24 0) _ _ _
        (by simp only [List.length_append, List.length_replicate]; omega) (hSet0 _)
      (wit_at_append _ (List.replicate 24 0) _ _ _
        (by simp only [List.length_replicate]; omega) (hSet0 _)
        (wit_zeros_cell64 _))))))))
    simp only [List.length_replicate, BitVec.add_assoc] at ht; framecalc using ht
  have h16 : (cell64 (witBlkPtr + 8#64) 0#64 ⋆ cell64 (witBlkPtr + 16#64) 0#64)
      ((List.replicate 16 (0 : UInt8)).At (witBlkPtr + 8#64)) := by
    have hr : List.replicate 16 (0 : UInt8) = List.replicate 8 0 ++ List.replicate 8 0 := by
      simp only [← wit_replicate_add]
    rw [hr]
    have ht := wit_at_append (witBlkPtr + 8#64) (List.replicate 8 0) (List.replicate 8 0) _ _
      (by simp only [List.length_replicate]; omega) (wit_zeros_cell64 _) (wit_zeros_cell64 _)
    simp only [List.length_replicate, BitVec.add_assoc] at ht; exact ht
  have hHead := wit_at_append witBlkPtr (Int.toBytes 8 witRtPtr.toInt ++ List.replicate 16 0 ++
      Int.toBytes 8 (1#64 : BitVec 64).toInt) (List.replicate 184 0) _ _
      (by simp only [List.length_append, List.length_replicate, Int.toBytes_length]; omega)
    (wit_at_append witBlkPtr (Int.toBytes 8 witRtPtr.toInt ++ List.replicate 16 0)
      (Int.toBytes 8 (1#64 : BitVec 64).toInt) _ _
      (by simp only [List.length_append, List.length_replicate, Int.toBytes_length]; omega)
      (wit_at_append witBlkPtr (Int.toBytes 8 witRtPtr.toInt) (List.replicate 16 0) _ _
        (by simp only [List.length_replicate, Int.toBytes_length]; omega)
        (wit_cell64_bytes_eq _ _) h16) (wit_cell64_bytes_eq _ _)) h184
  unfold LkDecodeTcStateData.mem LkDecodeTcStateData.init TypeChecker.LocalCtxProofs.lkNameGenMem
  simp only [List.length_append, List.length_replicate, Int.toBytes_length,
    BitVec.add_assoc] at hHead ⊢
  framecalc using hHead

private theorem wit_mid_mem :
    lkDecodeModeVBlkMidMem witBlkPtr 1#64 1#64 0#64 0#64 0#64 0#64 witPinsPtr 1#64
      0x90000#64 0x91000#64 0#64
      ((Int.toBytes 8 (1#64 : BitVec 64).toInt ++ Int.toBytes 8 (1#64 : BitVec 64).toInt ++
        Int.toBytes 8 witPinsPtr.toInt ++ Int.toBytes 8 (1#64 : BitVec 64).toInt ++
        List.replicate 48 0 ++
        Int.toBytes 8 witBlkPtr.toInt ++ Int.toBytes 8 (witBlkPtr + 216#64).toInt ++
        Int.toBytes 8 (witBlkPtr + 248#64).toInt ++ List.replicate 32 0 ++
        Int.toBytes 8 (0x91000#64 : BitVec 64).toInt ++ List.replicate 40 0 ++
        Int.toBytes 8 (0x90000#64 : BitVec 64).toInt ++ Int.toBytes 8 (witBlkPtr + 296#64).toInt ++
        Int.toBytes 4 (0#32 : BitVec 32).toInt ++ Int.toBytes 4 (1#32 : BitVec 32).toInt ++
        List.replicate 24 0).At (witBlkPtr + 216#64)) := by
  have hCfg : lkSfHookCfgMem (witBlkPtr + 216#64) 1#64 1#64 witPinsPtr 1#64
      ((Int.toBytes 8 (1#64 : BitVec 64).toInt ++ Int.toBytes 8 (1#64 : BitVec 64).toInt ++
        Int.toBytes 8 witPinsPtr.toInt ++ Int.toBytes 8 (1#64 : BitVec 64).toInt).At
        (witBlkPtr + 216#64)) := by
    have ht := wit_at_append (witBlkPtr + 216#64)
      (Int.toBytes 8 (1#64 : BitVec 64).toInt ++ Int.toBytes 8 (1#64 : BitVec 64).toInt ++
        Int.toBytes 8 witPinsPtr.toInt) (Int.toBytes 8 (1#64 : BitVec 64).toInt) _ _
        (by simp only [List.length_append, Int.toBytes_length]; omega)
      (wit_at_append _ (Int.toBytes 8 (1#64 : BitVec 64).toInt ++
          Int.toBytes 8 (1#64 : BitVec 64).toInt)
        (Int.toBytes 8 witPinsPtr.toInt) _ _
        (by simp only [List.length_append, Int.toBytes_length]; omega)
        (wit_at_append _ (Int.toBytes 8 (1#64 : BitVec 64).toInt)
          (Int.toBytes 8 (1#64 : BitVec 64).toInt) _ _
          (by simp only [Int.toBytes_length]; omega)
          (wit_cell64_bytes_eq _ _) (wit_cell64_bytes_eq _ _))
        (wit_cell64_bytes_eq _ _)) (wit_cell64_bytes_eq _ _)
    unfold lkSfHookCfgMem
    simp only [List.length_append, Int.toBytes_length, BitVec.add_assoc] at ht; framecalc using ht
  have hTrig : lkSfWpTriggerMem (witBlkPtr + 248#64) 0#32 0#32 0#64 0#64 0#64 0#64 0#64
      ((List.replicate 48 0).At (witBlkPtr + 248#64)) := by
    have hr : List.replicate 48 (0 : UInt8) = List.replicate 4 0 ++ (List.replicate 4 0 ++
        (List.replicate 8 0 ++ (List.replicate 8 0 ++ (List.replicate 8 0 ++
        (List.replicate 8 0 ++ List.replicate 8 0))))) := by simp only [← wit_replicate_add]
    rw [hr]
    have ht := wit_at_append (witBlkPtr + 248#64) (List.replicate 4 0) _ _ _
      (by simp only [List.length_append, List.length_replicate]; omega) (wit_zeros_cell32 _)
      (wit_at_append _ (List.replicate 4 0) _ _ _
        (by simp only [List.length_append, List.length_replicate]; omega) (wit_zeros_cell32 _)
      (wit_at_append _ (List.replicate 8 0) _ _ _
        (by simp only [List.length_append, List.length_replicate]; omega) (wit_zeros_cell64 _)
      (wit_at_append _ (List.replicate 8 0) _ _ _
        (by simp only [List.length_append, List.length_replicate]; omega) (wit_zeros_cell64 _)
      (wit_at_append _ (List.replicate 8 0) _ _ _
        (by simp only [List.length_append, List.length_replicate]; omega) (wit_zeros_cell64 _)
      (wit_at_append _ (List.replicate 8 0) _ _ _
        (by simp only [List.length_replicate]; omega) (wit_zeros_cell64 _)
        (wit_zeros_cell64 _))))))
    unfold lkSfWpTriggerMem
    simp only [List.length_replicate, BitVec.add_assoc] at ht; framecalc using ht
  have hCtx : lkSfModeVCtxMem (witBlkPtr + 296#64) witBlkPtr (witBlkPtr + 216#64)
      (witBlkPtr + 248#64) 0#64 0#64 0#64 0#64 0x91000#64 0#64 0#64 0#64 0#64 0#64
      ((Int.toBytes 8 witBlkPtr.toInt ++ Int.toBytes 8 (witBlkPtr + 216#64).toInt ++
        Int.toBytes 8 (witBlkPtr + 248#64).toInt ++ List.replicate 32 0 ++
        Int.toBytes 8 (0x91000#64 : BitVec 64).toInt ++ List.replicate 40 0).At
        (witBlkPtr + 296#64)) := by
    have h32 : (cell64 (witBlkPtr + 320#64) 0#64 ⋆ cell64 (witBlkPtr + 328#64) 0#64 ⋆
        cell64 (witBlkPtr + 336#64) 0#64 ⋆ cell64 (witBlkPtr + 344#64) 0#64)
        ((List.replicate 32 0).At (witBlkPtr + 320#64)) := by
      have hr : List.replicate 32 (0 : UInt8) = List.replicate 8 0 ++ (List.replicate 8 0 ++
          (List.replicate 8 0 ++ List.replicate 8 0)) := by simp only [← wit_replicate_add]
      rw [hr]
      have ht := wit_at_append (witBlkPtr + 320#64) (List.replicate 8 0) _ _ _
        (by simp only [List.length_append, List.length_replicate]; omega) (wit_zeros_cell64 _)
        (wit_at_append _ (List.replicate 8 0) _ _ _
          (by simp only [List.length_append, List.length_replicate]; omega) (wit_zeros_cell64 _)
        (wit_at_append _ (List.replicate 8 0) _ _ _
          (by simp only [List.length_replicate]; omega) (wit_zeros_cell64 _)
          (wit_zeros_cell64 _)))
      simp only [List.length_replicate, BitVec.add_assoc] at ht; framecalc using ht
    have h40 : (cell64 (witBlkPtr + 360#64) 0#64 ⋆ cell64 (witBlkPtr + 368#64) 0#64 ⋆
        cell64 (witBlkPtr + 376#64) 0#64 ⋆ cell64 (witBlkPtr + 384#64) 0#64 ⋆
        cell64 (witBlkPtr + 392#64) 0#64) ((List.replicate 40 0).At (witBlkPtr + 360#64)) := by
      have hr : List.replicate 40 (0 : UInt8) = List.replicate 8 0 ++ (List.replicate 8 0 ++
          (List.replicate 8 0 ++ (List.replicate 8 0 ++ List.replicate 8 0))) := by
        simp only [← wit_replicate_add]
      rw [hr]
      have ht := wit_at_append (witBlkPtr + 360#64) (List.replicate 8 0) _ _ _
        (by simp only [List.length_append, List.length_replicate]; omega) (wit_zeros_cell64 _)
        (wit_at_append _ (List.replicate 8 0) _ _ _
          (by simp only [List.length_append, List.length_replicate]; omega) (wit_zeros_cell64 _)
        (wit_at_append _ (List.replicate 8 0) _ _ _
          (by simp only [List.length_append, List.length_replicate]; omega) (wit_zeros_cell64 _)
        (wit_at_append _ (List.replicate 8 0) _ _ _
          (by simp only [List.length_replicate]; omega) (wit_zeros_cell64 _)
          (wit_zeros_cell64 _))))
      simp only [List.length_replicate, BitVec.add_assoc] at ht; framecalc using ht
    have ht := wit_at_append (witBlkPtr + 296#64)
      (Int.toBytes 8 witBlkPtr.toInt ++ Int.toBytes 8 (witBlkPtr + 216#64).toInt ++
        Int.toBytes 8 (witBlkPtr + 248#64).toInt ++ List.replicate 32 0 ++
        Int.toBytes 8 (0x91000#64 : BitVec 64).toInt) (List.replicate 40 0) _ _
        (by simp only [List.length_append, List.length_replicate, Int.toBytes_length]; omega)
      (wit_at_append _ (Int.toBytes 8 witBlkPtr.toInt ++ Int.toBytes 8 (witBlkPtr + 216#64).toInt ++
        Int.toBytes 8 (witBlkPtr + 248#64).toInt ++ List.replicate 32 0)
        (Int.toBytes 8 (0x91000#64 : BitVec 64).toInt) _ _
        (by simp only [List.length_append, List.length_replicate, Int.toBytes_length]; omega)
        (wit_at_append _ (Int.toBytes 8 witBlkPtr.toInt ++
            Int.toBytes 8 (witBlkPtr + 216#64).toInt ++ Int.toBytes 8 (witBlkPtr + 248#64).toInt)
          (List.replicate 32 0) _ _
          (by simp only [List.length_append, List.length_replicate, Int.toBytes_length]; omega)
          (wit_at_append _ (Int.toBytes 8 witBlkPtr.toInt ++
              Int.toBytes 8 (witBlkPtr + 216#64).toInt)
            (Int.toBytes 8 (witBlkPtr + 248#64).toInt) _ _
            (by simp only [List.length_append, Int.toBytes_length]; omega)
            (wit_at_append _ (Int.toBytes 8 witBlkPtr.toInt)
              (Int.toBytes 8 (witBlkPtr + 216#64).toInt) _ _
              (by simp only [Int.toBytes_length]; omega)
              (wit_cell64_bytes_eq _ _) (wit_cell64_bytes_eq _ _))
            (wit_cell64_bytes_eq _ _)) h32) (wit_cell64_bytes_eq _ _)) h40
    unfold lkSfModeVCtxMem
    simp only [List.length_append, List.length_replicate, Int.toBytes_length,
      BitVec.add_assoc] at ht ⊢
    framecalc using ht
  have hHk : lkAccelHooksMem (witBlkPtr + 400#64) 0x90000#64 (witBlkPtr + 296#64) 0#32 1#32
      0#64 0#64 0#64
      ((Int.toBytes 8 (0x90000#64 : BitVec 64).toInt ++ Int.toBytes 8 (witBlkPtr + 296#64).toInt ++
        Int.toBytes 4 (0#32 : BitVec 32).toInt ++ Int.toBytes 4 (1#32 : BitVec 32).toInt ++
        List.replicate 24 0).At (witBlkPtr + 400#64)) := by
    have h24 : (cell64 (witBlkPtr + 424#64) 0#64 ⋆ cell64 (witBlkPtr + 432#64) 0#64 ⋆
        cell64 (witBlkPtr + 440#64) 0#64) ((List.replicate 24 0).At (witBlkPtr + 424#64)) := by
      have hr : List.replicate 24 (0 : UInt8) =
          List.replicate 8 0 ++ (List.replicate 8 0 ++ List.replicate 8 0) := by
        simp only [← wit_replicate_add]
      rw [hr]
      have ht := wit_at_append (witBlkPtr + 424#64) (List.replicate 8 0) _ _ _
        (by simp only [List.length_append, List.length_replicate]; omega) (wit_zeros_cell64 _)
        (wit_at_append _ (List.replicate 8 0) _ _ _
          (by simp only [List.length_replicate]; omega) (wit_zeros_cell64 _)
          (wit_zeros_cell64 _))
      simp only [List.length_replicate, BitVec.add_assoc] at ht; framecalc using ht
    have ht := wit_at_append (witBlkPtr + 400#64)
      (Int.toBytes 8 (0x90000#64 : BitVec 64).toInt ++ Int.toBytes 8 (witBlkPtr + 296#64).toInt ++
        Int.toBytes 4 (0#32 : BitVec 32).toInt ++ Int.toBytes 4 (1#32 : BitVec 32).toInt)
      (List.replicate 24 0) _ _
      (by simp only [List.length_append, List.length_replicate, Int.toBytes_length]; omega)
      (wit_at_append _ (Int.toBytes 8 (0x90000#64 : BitVec 64).toInt ++
          Int.toBytes 8 (witBlkPtr + 296#64).toInt ++ Int.toBytes 4 (0#32 : BitVec 32).toInt)
        (Int.toBytes 4 (1#32 : BitVec 32).toInt) _ _
        (by simp only [List.length_append, Int.toBytes_length]; omega)
        (wit_at_append _ (Int.toBytes 8 (0x90000#64 : BitVec 64).toInt ++
            Int.toBytes 8 (witBlkPtr + 296#64).toInt)
          (Int.toBytes 4 (0#32 : BitVec 32).toInt) _ _
          (by simp only [List.length_append, Int.toBytes_length]; omega)
          (wit_at_append _ (Int.toBytes 8 (0x90000#64 : BitVec 64).toInt)
            (Int.toBytes 8 (witBlkPtr + 296#64).toInt) _ _
            (by simp only [Int.toBytes_length]; omega)
            (wit_cell64_bytes_eq _ _) (wit_cell64_bytes_eq _ _))
          (wit_cell32_bytes_eq _ _)) (wit_cell32_bytes_eq _ _)) h24
    unfold lkAccelHooksMem
    simp only [List.length_append, Int.toBytes_length, BitVec.add_assoc] at ht ⊢
    framecalc using ht
  have hAll := wit_at_append_eq (witBlkPtr + 216#64) (witBlkPtr + 400#64)
    (Int.toBytes 8 (1#64 : BitVec 64).toInt ++ Int.toBytes 8 (1#64 : BitVec 64).toInt ++
      Int.toBytes 8 witPinsPtr.toInt ++ Int.toBytes 8 (1#64 : BitVec 64).toInt ++
      List.replicate 48 0 ++
      Int.toBytes 8 witBlkPtr.toInt ++ Int.toBytes 8 (witBlkPtr + 216#64).toInt ++
      Int.toBytes 8 (witBlkPtr + 248#64).toInt ++ List.replicate 32 0 ++
      Int.toBytes 8 (0x91000#64 : BitVec 64).toInt ++ List.replicate 40 0)
    (Int.toBytes 8 (0x90000#64 : BitVec 64).toInt ++ Int.toBytes 8 (witBlkPtr + 296#64).toInt ++
      Int.toBytes 4 (0#32 : BitVec 32).toInt ++ Int.toBytes 4 (1#32 : BitVec 32).toInt ++
      List.replicate 24 0) _ _
    (by simp only [List.length_append, List.length_replicate, Int.toBytes_length,
      BitVec.add_assoc]; decide)
    (by simp only [List.length_append, List.length_replicate, Int.toBytes_length]; omega)
    (wit_at_append_eq (witBlkPtr + 216#64) (witBlkPtr + 296#64)
      (Int.toBytes 8 (1#64 : BitVec 64).toInt ++ Int.toBytes 8 (1#64 : BitVec 64).toInt ++
        Int.toBytes 8 witPinsPtr.toInt ++ Int.toBytes 8 (1#64 : BitVec 64).toInt ++
        List.replicate 48 0)
      (Int.toBytes 8 witBlkPtr.toInt ++ Int.toBytes 8 (witBlkPtr + 216#64).toInt ++
        Int.toBytes 8 (witBlkPtr + 248#64).toInt ++ List.replicate 32 0 ++
        Int.toBytes 8 (0x91000#64 : BitVec 64).toInt ++ List.replicate 40 0) _ _
      (by simp only [List.length_append, List.length_replicate, Int.toBytes_length,
        BitVec.add_assoc]; decide)
      (by simp only [List.length_append, List.length_replicate, Int.toBytes_length]; omega)
      (wit_at_append_eq (witBlkPtr + 216#64) (witBlkPtr + 248#64)
        (Int.toBytes 8 (1#64 : BitVec 64).toInt ++ Int.toBytes 8 (1#64 : BitVec 64).toInt ++
          Int.toBytes 8 witPinsPtr.toInt ++ Int.toBytes 8 (1#64 : BitVec 64).toInt)
        (List.replicate 48 0) _ _
        (by simp only [List.length_append, Int.toBytes_length, BitVec.add_assoc]; decide)
        (by simp only [List.length_append, List.length_replicate, Int.toBytes_length]; omega)
        hCfg hTrig) hCtx) hHk
  refine ⟨0#32, 0#32, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, ?_⟩
  simp only [List.append_assoc] at hAll ⊢
  framecalc using hAll

private theorem wit_pins_mem :
    univPinArrayMem witPinsPtr [witPinTuple] (witPinsBytes.At witPinsPtr) := by
  dsimp only [univPinArrayMem, witPinTuple]; rw [sep_emp]; unfold witPinsBytes univPinEntryMem
  have ht := wit_at_append witPinsPtr
    (Int.toBytes 8 (1#64 : BitVec 64).toInt ++ Int.toBytes 8 witCiPtr.toInt ++
      Int.toBytes 4 (0#32 : BitVec 32).toInt ++ Int.toBytes 4 (0#32 : BitVec 32).toInt)
    (Int.toBytes 8 (0#64 : BitVec 64).toInt) _ _
    (by simp only [List.length_append, Int.toBytes_length]; omega)
    (wit_at_append _ (Int.toBytes 8 (1#64 : BitVec 64).toInt ++ Int.toBytes 8 witCiPtr.toInt ++
        Int.toBytes 4 (0#32 : BitVec 32).toInt)
      (Int.toBytes 4 (0#32 : BitVec 32).toInt) _ _
      (by simp only [List.length_append, Int.toBytes_length]; omega)
      (wit_at_append _ (Int.toBytes 8 (1#64 : BitVec 64).toInt ++ Int.toBytes 8 witCiPtr.toInt)
        (Int.toBytes 4 (0#32 : BitVec 32).toInt) _ _
        (by simp only [List.length_append, Int.toBytes_length]; omega)
        (wit_at_append _ (Int.toBytes 8 (1#64 : BitVec 64).toInt) (Int.toBytes 8 witCiPtr.toInt)
          _ _ (by simp only [Int.toBytes_length]; omega)
          (wit_cell64_bytes_eq _ _) (wit_cell64_bytes_eq _ _))
        (wit_cell32_bytes_eq _ _)) (wit_cell32_bytes_eq _ _)) (wit_cell64_bytes_eq _ _)
  simp only [List.length_append, Int.toBytes_length] at ht
  framecalc using ht

public section

/-! ## 2. Headline `0`-Hypothesis (`isForall = false`) Concrete Finite-`Mem 64` Witnesses -/

/-- **Witness 1 (`0` Hypotheses, `isForall = false`):**
inhabits concrete `sfSafeEnvInv`, `sfSafeMvTcInv`, `SfMvTcInvLocal`, `lkDecodeModeVBlkInv
sfSafeMvTcInv` on concrete finite `witModeVBlkMem : Mem 64`, `lkDecodeModeVBlkInv_safe_local`,
`lkDecodeModeVBlkInv_sync_mvEnv`, AND anti-vacuity rejections of malformed `LkTcState` descriptors!
-/
theorem mvWit_concrete_invariants_zeroHyp :
    sfSafeEnvInv witSt0 witEnvPtr LkDecodeEnvData.empty ∧
    sfSafeMvTcInv witSt0 witBlkPtr 0#64 (LkDecodeTcStateData.init 1#64 0#64) ∧
    SfMvTcInvLocal witRtPtr witBlkPtr sfSafeMvTcInv ∧
    lkDecodeModeVBlkInv sfSafeMvTcInv witRtPtr witBlkPtr 1#64 1#64 0#64 0#64 0#64 0#64
      witPinsPtr 1#64 0x90000#64 0x91000#64 [witPinTuple] witMvBlob witSt0
      (LkDecodeTcStateData.init 1#64 0#64).bag witModeVBlkMem ∧
    ¬ sfSafeMvTcInv witSt0 witBlkPtr 0#64 (LkDecodeTcStateData.init 0#64 0#64) ∧
    ¬ sfSafeMvTcInv witSt0 witBlkPtr 0#64
      { LkDecodeTcStateData.init 1#64 0#64 with
        c0 := { es := 0#64, cap := 4#64, len := 0#64, slots := [], tokEs := none } } := by
  have hMvInv : sfSafeMvTcInv witSt0 witBlkPtr 0#64 (LkDecodeTcStateData.init 1#64 0#64) :=
    ⟨by decide, by decide, ⟨.anonymous, wit_denName_anon⟩, fun _ => rfl,
     sfSafeExprMapInv_empty _, sfSafeExprMapInv_empty _, sfSafeExprMapInv_empty _,
     sfSafeExprMapInv_empty _, sfSafeExprMapInv_empty _,
     sfSafeExprPsetInv_empty _, sfSafeExprPsetInv_empty _⟩
  have hBlk448 : ((LkDecodeTcStateData.init 1#64 0#64).mem witSt0 witBlkPtr witRtPtr 0#64 0#64 ⋆
      lkDecodeModeVBlkMidMem witBlkPtr 1#64 1#64 0#64 0#64 0#64 0#64 witPinsPtr 1#64
        0x90000#64 0x91000#64 0#64) (witBlkBytes.At witBlkPtr) := by
    have hcat : witBlkBytes =
        (Int.toBytes 8 witRtPtr.toInt ++ List.replicate 16 0 ++
          Int.toBytes 8 (1#64 : BitVec 64).toInt ++ List.replicate 184 0) ++
        (Int.toBytes 8 (1#64 : BitVec 64).toInt ++ Int.toBytes 8 (1#64 : BitVec 64).toInt ++
          Int.toBytes 8 witPinsPtr.toInt ++ Int.toBytes 8 (1#64 : BitVec 64).toInt ++
          List.replicate 48 0 ++
          Int.toBytes 8 witBlkPtr.toInt ++ Int.toBytes 8 (witBlkPtr + 216#64).toInt ++
          Int.toBytes 8 (witBlkPtr + 248#64).toInt ++ List.replicate 32 0 ++
          Int.toBytes 8 (0x91000#64 : BitVec 64).toInt ++ List.replicate 40 0 ++
          Int.toBytes 8 (0x90000#64 : BitVec 64).toInt ++
          Int.toBytes 8 (witBlkPtr + 296#64).toInt ++
          Int.toBytes 4 (0#32 : BitVec 32).toInt ++ Int.toBytes 4 (1#32 : BitVec 32).toInt ++
          List.replicate 24 0) := by unfold witBlkBytes; simp only [List.append_assoc]
    rw [hcat]
    exact wit_at_append_eq witBlkPtr (witBlkPtr + 216#64) _ _ _ _
      (by simp only [List.length_append, List.length_replicate, Int.toBytes_length])
      (by simp only [List.length_append, List.length_replicate, Int.toBytes_length]; omega)
      wit_tcInit_mem wit_mid_mem
  have hFullMem : ((LkDecodeTcStateData.init 1#64 0#64).mem witSt0 witBlkPtr witRtPtr 0#64 0#64 ⋆
      lkDecodeModeVBlkMidMem witBlkPtr 1#64 1#64 0#64 0#64 0#64 0#64 witPinsPtr 1#64
        0x90000#64 0x91000#64 0#64 ⋆
      univPinArrayMem witPinsPtr [witPinTuple]) witModeVBlkMem := by
    have hBlkL : witBlkBytes.length = 448 := by
      unfold witBlkBytes; simp only [List.length_append, List.length_replicate, Int.toBytes_length]
    have hPinsL : witPinsBytes.length = 32 := by
      unfold witPinsBytes; simp only [List.length_append, Int.toBytes_length]
    have h0 := wit_sep_at_union hBlk448 wit_pins_mem
      (by rw [hBlkL]; decide) (by rw [hPinsL]; decide)
    unfold witModeVBlkMem; framecalc using h0
  exact ⟨sfSafeEnvInv_empty witSt0 witEnvPtr (by decide), hMvInv,
    sfSafeMvTcInv_mvLocal witRtPtr witBlkPtr (by decide),
    ⟨by decide, by decide, by decide, rfl, wit_modeVBlobDen,
      LkDecodeTcStateData.init 1#64 0#64, 0#64, 0#64, rfl, hMvInv, hFullMem⟩,
    sfSafeMvTcInv_rejects_null_ngPfx witSt0 witBlkPtr 0#64 (LkDecodeTcStateData.init 0#64 0#64) rfl,
    sfSafeMvTcInv_rejects_bad_c0 witSt0 witBlkPtr 0#64 _ rfl (by decide)⟩

/-- **Witness 2 (`0` Hypotheses, `0` Mocks, `isForall = false`):**
directly executes REAL compiled **`lk_sf_native_bin_cb.body`** (`Func.wpRoInd`) on concrete finite
`Mem 64` across 4 real paths (null `rt`, upstream env `upEnv ≠ 0`, `nBins = 0`, and scalar trigger
`e = 1#64` stepping through REAL compiled **`lk_sf_nb_recognize_trigger.body`** → REAL compiled
**`lk_ro_is_ptr.body`**!), plus unconditional `bvSolve` & `multi5` `NativeBinAlignedSlabIndep`! -/
theorem mvWit_real_native_bin_cb_exec_zeroHyp :
    let Γbot : Env := fun _ _ _ _ _ _ _ => False
    let Ψbot : CodeSpecEnv := fun _ _ _ _ _ _ _ => False
    let ΓnbReal : Env :=
      foldFnEnv witRo Ψbot (foldFnEnv witRo Ψbot Γbot [lk_ro_is_ptr]) [lk_sf_nb_recognize_trigger]
    let mUpEnv : Mem 64 :=
      ((Int.toBytes 8 witEnvPtr.toInt).At witWctxPtr).union
        ((Int.toBytes 8 (0xDEAD#64 : BitVec 64).toInt).At (witEnvPtr + 48#64))
    let mCtxBad : Mem 64 :=
      ((Int.toBytes 8 witEnvPtr.toInt).At witWctxPtr).union
        (((Int.toBytes 8 (0#64 : BitVec 64).toInt).At (witEnvPtr + 48#64)).union
          ((List.replicate 104 (0 : UInt8)).At witCbCtxPtr))
    let nctxGoodBytes : List UInt8 :=
      Int.toBytes 8 witBlkPtr.toInt ++ Int.toBytes 8 witPinsPtr.toInt ++
      Int.toBytes 8 (1#64 : BitVec 64).toInt ++ Int.toBytes 8 (0x205000#64 : BitVec 64).toInt ++
      Int.toBytes 8 (1#64 : BitVec 64).toInt ++ Int.toBytes 8 (0x206000#64 : BitVec 64).toInt ++
      Int.toBytes 8 (0x207000#64 : BitVec 64).toInt ++
      Int.toBytes 8 (0x208000#64 : BitVec 64).toInt ++
      Int.toBytes 8 (0x209000#64 : BitVec 64).toInt ++
      Int.toBytes 8 (0x20A000#64 : BitVec 64).toInt ++
      List.replicate 24 0
    let mScalTrig : Mem 64 :=
      ((Int.toBytes 8 witEnvPtr.toInt).At witWctxPtr).union
        (((Int.toBytes 8 (0#64 : BitVec 64).toInt).At (witEnvPtr + 48#64)).union
          (nctxGoodBytes.At witCbCtxPtr))
    Func.wpRoInd witRo Γbot Ψbot lk_sf_native_bin_cb.body
      (0#64, witWctxPtr, 1#64, witCbCtxPtr, ()) ∅ (fun r m' => r = (0#64, ()) ∧ m' = ∅)
      (fun _ _ _ _ => False) ∧
    Func.wpRoInd witRo Γbot Ψbot lk_sf_native_bin_cb.body
      (witRtPtr, witWctxPtr, 1#64, witCbCtxPtr, ()) mUpEnv
      (fun r m' => r = (0#64, ()) ∧ m' = mUpEnv) (fun _ _ _ _ => False) ∧
    Func.wpRoInd witRo Γbot Ψbot lk_sf_native_bin_cb.body
      (witRtPtr, witWctxPtr, 1#64, witCbCtxPtr, ()) mCtxBad
      (fun r m' => r = (0#64, ()) ∧ m' = mCtxBad) (fun _ _ _ _ => False) ∧
    Func.wpRoInd witRo ΓnbReal Ψbot lk_sf_native_bin_cb.body
      (witRtPtr, witWctxPtr, 1#64, witCbCtxPtr, ()) mScalTrig
      (fun r m' => r = (0#64, ()) ∧ m' = mScalTrig) (fun _ _ _ _ => False) ∧
    (∃ rc : UInt64, NativeBinAlignedSlabIndep bvSolveVerifiedBin
      ByteArray.empty ByteArray.empty 0 rc) ∧
    multi5VerifiedBins.length = 5 := by
  let Γbot : Env := fun _ _ _ _ _ _ _ => False
  let Ψbot : CodeSpecEnv := fun _ _ _ _ _ _ _ => False
  have hBotM : ∀ (as bs : List Ty), SpecMono (fun (_ : Tup Val as) (_ : Mem 64)
      (_ : Post bs) (_ : XPost) => False) := fun _ _ _ _ _ _ _ _ h _ => False.elim h
  have hBotHas : ∀ (g : Sym) (as bs : List Ty), Γbot.Has g
      (fun (_ : Tup Val as) (_ : Mem 64) (_ : Post bs) (_ : XPost) => False) :=
    fun _ _ _ _ _ _ _ h => False.elim h
  have h1 : Func.wpRoInd witRo Γbot Ψbot lk_sf_native_bin_cb.body
      (0#64, witWctxPtr, 1#64, witCbCtxPtr, ()) ∅ (fun r m' => r = (0#64, ()) ∧ m' = ∅)
      (fun _ _ _ _ => False) :=
    lk_sf_native_bin_cb_wp witRo Γbot Ψbot (hBotM _ _) (hBotM _ _) (hBotHas _ _ _) (hBotHas _ _ _)
      _ _ _ _ (by dsimp only [lkSfNativeBinCbSpec]; rw [ite_eq_left (Or.inl rfl)]; exact ⟨rfl, rfl⟩)
  let mUpEnv : Mem 64 :=
    ((Int.toBytes 8 witEnvPtr.toInt).At witWctxPtr).union
      ((Int.toBytes 8 (0xDEAD#64 : BitVec 64).toInt).At (witEnvPtr + 48#64))
  have h2 : Func.wpRoInd witRo Γbot Ψbot lk_sf_native_bin_cb.body
      (witRtPtr, witWctxPtr, 1#64, witCbCtxPtr, ()) mUpEnv
      (fun r m' => r = (0#64, ()) ∧ m' = mUpEnv) (fun _ _ _ _ => False) := by
    apply lk_sf_native_bin_cb_wp witRo Γbot Ψbot (hBotM _ _) (hBotM _ _)
      (hBotHas _ _ _) (hBotHas _ _ _)
    dsimp only [lkSfNativeBinCbSpec]
    rw [ite_eq_right (by decide)]
    refine ⟨witEnvPtr, 0xDEAD#64, emp, ?_, ?_⟩
    · rw [ite_eq_right (by decide), sep_emp]
      have h0 := wit_sep_at_union (wit_cell64_bytes_eq (witEnvPtr + 48#64) 0xDEAD#64)
        (wit_cell64_bytes_eq witWctxPtr witEnvPtr) (by decide) (by decide)
      have hcomm : ((Int.toBytes 8 (0xDEAD#64 : BitVec 64).toInt).At (witEnvPtr + 48#64)).union
          ((Int.toBytes 8 witEnvPtr.toInt).At witWctxPtr) = mUpEnv := by
        dsimp only [mUpEnv]
        have hd := wit_disj_at_of_lt (a := witEnvPtr + 48#64) (b := witWctxPtr)
          (xs := Int.toBytes 8 (0xDEAD#64 : BitVec 64).toInt)
          (ys := Int.toBytes 8 witEnvPtr.toInt) (by decide) (by decide)
        exact union_comm_of_disjoint _ _ hd
      rw [hcomm] at h0; fperm h0
    · rw [ite_eq_left (Or.inr (by decide))]; exact ⟨rfl, rfl⟩
  let mCtxBad : Mem 64 :=
    ((Int.toBytes 8 witEnvPtr.toInt).At witWctxPtr).union
      (((Int.toBytes 8 (0#64 : BitVec 64).toInt).At (witEnvPtr + 48#64)).union
        ((List.replicate 104 (0 : UInt8)).At witCbCtxPtr))
  have h3 : Func.wpRoInd witRo Γbot Ψbot lk_sf_native_bin_cb.body
      (witRtPtr, witWctxPtr, 1#64, witCbCtxPtr, ()) mCtxBad
      (fun r m' => r = (0#64, ()) ∧ m' = mCtxBad) (fun _ _ _ _ => False) := by
    apply lk_sf_native_bin_cb_wp witRo Γbot Ψbot (hBotM _ _) (hBotM _ _)
      (hBotHas _ _ _) (hBotHas _ _ _)
    dsimp only [lkSfNativeBinCbSpec]; rw [ite_eq_right (by decide)]
    have hSep1 : ((cell64 (witEnvPtr + 48#64) 0#64 ⋆ cell64 witWctxPtr witEnvPtr) ⋆
        Eq ((List.replicate 104 (0 : UInt8)).At witCbCtxPtr)) mCtxBad := by
      have hd1 := wit_disj_at_of_lt (a := witEnvPtr + 48#64) (b := witWctxPtr)
        (xs := Int.toBytes 8 (0#64 : BitVec 64).toInt) (ys := Int.toBytes 8 witEnvPtr.toInt)
        (by decide) (by decide)
      have h12 := sep_iff.mpr ⟨_, _, rfl, hd1, wit_cell64_bytes_eq (witEnvPtr + 48#64) 0#64,
        wit_cell64_bytes_eq witWctxPtr witEnvPtr⟩
      have hsub : (((Int.toBytes 8 (0#64 : BitVec 64).toInt).At (witEnvPtr + 48#64)).union
          ((Int.toBytes 8 witEnvPtr.toInt).At witWctxPtr)).inter
          ((List.replicate 104 (0 : UInt8)).At witCbCtxPtr) = ∅ :=
        wit_disj_union_left
          (wit_disj_at_of_lt (by simp only [Int.toBytes_length]; decide)
            (by simp only [List.length_replicate]; decide))
          (wit_disj_at_of_lt (by simp only [Int.toBytes_length]; decide)
            (by simp only [List.length_replicate]; decide))
      have h3m := sep_iff.mpr ⟨_, _, rfl, hsub, h12, rfl⟩
      have hEqM : (((Int.toBytes 8 (0#64 : BitVec 64).toInt).At (witEnvPtr + 48#64)).union
          ((Int.toBytes 8 witEnvPtr.toInt).At witWctxPtr)).union
          ((List.replicate 104 (0 : UInt8)).At witCbCtxPtr) = mCtxBad := by
        dsimp only [mCtxBad]
        rw [union_comm_of_disjoint _ _ hd1, wit_union_assoc]
      rwa [hEqM] at h3m
    refine ⟨witEnvPtr, 0#64, Eq ((List.replicate 104 (0 : UInt8)).At witCbCtxPtr),
      by rw [ite_eq_right (by decide)]; framecalc using hSep1, ?_⟩
    rw [ite_eq_right (by decide)]
    have h104 : lkSfNativeBinCtxMem witCbCtxPtr 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
        0#64 0#64 0#64 ((List.replicate 104 (0 : UInt8)).At witCbCtxPtr) := by
      have heq : Eq ((List.replicate 104 (0 : UInt8)).At witCbCtxPtr)
          ((List.replicate 104 0).At witCbCtxPtr) := rfl
      rw [show (104 : Nat) = 8 + 12 * 8 from rfl, wit_zeros_split_u64 _ 12 (by decide),
        show (12 * 8 : Nat) = 8 + 11 * 8 from rfl, wit_zeros_split_u64 _ 11 (by decide),
        show (11 * 8 : Nat) = 8 + 10 * 8 from rfl, wit_zeros_split_u64 _ 10 (by decide),
        show (10 * 8 : Nat) = 8 + 9 * 8 from rfl, wit_zeros_split_u64 _ 9 (by decide),
        show (9 * 8 : Nat) = 8 + 8 * 8 from rfl, wit_zeros_split_u64 _ 8 (by decide),
        show (8 * 8 : Nat) = 8 + 7 * 8 from rfl, wit_zeros_split_u64 _ 7 (by decide),
        show (7 * 8 : Nat) = 8 + 6 * 8 from rfl, wit_zeros_split_u64 _ 6 (by decide),
        show (6 * 8 : Nat) = 8 + 5 * 8 from rfl, wit_zeros_split_u64 _ 5 (by decide),
        show (5 * 8 : Nat) = 8 + 4 * 8 from rfl, wit_zeros_split_u64 _ 4 (by decide),
        show (4 * 8 : Nat) = 8 + 3 * 8 from rfl, wit_zeros_split_u64 _ 3 (by decide),
        show (3 * 8 : Nat) = 8 + 2 * 8 from rfl, wit_zeros_split_u64 _ 2 (by decide),
        show (2 * 8 : Nat) = 8 + 1 * 8 from rfl, wit_zeros_split_u64 _ 1 (by decide)] at heq
      have h8z : ∀ p : BitVec 64,
          Eq ((List.replicate (1 * 8) (0 : UInt8)).At p) = cell64 p 0#64 := fun p => by
        have hr : List.replicate (1 * 8) (0 : UInt8) = Int.toBytes 8 (0#64 : BitVec 64).toInt := by
          decide
        rw [hr]; rfl
      rw [h8z] at heq; unfold lkSfNativeBinCtxMem
      simp only [BitVec.add_assoc] at heq; framecalc using heq
    have hSep2 := sep_mono_r (fun _ heq => heq ▸ h104) hSep1
    refine ⟨0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, _,
      by framecalc using hSep2, ?_⟩
    rw [ite_eq_left (Or.inl rfl)]; exact ⟨rfl, rfl⟩
  let nctxGoodBytes : List UInt8 :=
    Int.toBytes 8 witBlkPtr.toInt ++ Int.toBytes 8 witPinsPtr.toInt ++
    Int.toBytes 8 (1#64 : BitVec 64).toInt ++ Int.toBytes 8 (0x205000#64 : BitVec 64).toInt ++
    Int.toBytes 8 (1#64 : BitVec 64).toInt ++ Int.toBytes 8 (0x206000#64 : BitVec 64).toInt ++
    Int.toBytes 8 (0x207000#64 : BitVec 64).toInt ++
    Int.toBytes 8 (0x208000#64 : BitVec 64).toInt ++
    Int.toBytes 8 (0x209000#64 : BitVec 64).toInt ++
    Int.toBytes 8 (0x20A000#64 : BitVec 64).toInt ++
    List.replicate 24 0
  let mScalTrig : Mem 64 :=
    ((Int.toBytes 8 witEnvPtr.toInt).At witWctxPtr).union
      (((Int.toBytes 8 (0#64 : BitVec 64).toInt).At (witEnvPtr + 48#64)).union
        (nctxGoodBytes.At witCbCtxPtr))
  let Γ1 : Env := foldFnEnv witRo Ψbot Γbot [lk_ro_is_ptr]
  let ΓnbReal : Env := foldFnEnv witRo Ψbot Γ1 [lk_sf_nb_recognize_trigger]
  have hxb0 : EnvXFree Γbot := fun _ _ _ _ _ _ _ _ h => False.elim h
  have hIsPtr1 : Γ1.Has "lk_ro_is_ptr" lkRoIsPtrSpec :=
    foldFnEnv_has_of_wpRoInd_split (pre := []) (post := []) hxb0 (by decide)
      (fun xs m Q hs => FullWpCanon.func_wp_to_wpRoInd (lk_ro_is_ptr_wp _ xs m Q _ hs))
      (fun _ _ _ _ _ h => h)
  have hxb1 : EnvXFree Γ1 := foldFnEnv_xFree _ _ _ _
  have hIsPtrM : SpecMono lkRoIsPtrSpec := fun _ _ _ _ _ _ h hi => hi _ _ h
  have hRecogS : ΓnbReal.Has "lk_sf_nb_recognize_trigger"
      (lkSfNbRecognizeTriggerSpec witRo lkRoIsPtrSpec
        (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
        (fun _ _ _ _ => False) (fun _ _ _ _ => False)) :=
    foldFnEnv_has_of_wpRoInd_split (pre := []) (post := []) hxb1 (by decide)
      (fun xs m Q hs => lk_sf_nb_recognize_trigger_wp witRo _ Ψbot hIsPtrM
        (hBotM _ _) (hBotM _ _) (hBotM _ _) (hBotM _ _) (hBotM _ _)
        (fun x m' Q' _ h' => hIsPtr1 x m' Q' (fun _ _ _ _ => False) h')
        (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
        (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
        (fun _ _ _ _ h => False.elim h) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hRecogM : SpecMono (lkSfNbRecognizeTriggerSpec witRo lkRoIsPtrSpec
      (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
      (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := fun _ _ _ _ _ _ h hi => by
    dsimp only [lkSfNbRecognizeTriggerSpec, lkCps] at h ⊢
    refine hIsPtrM _ _ _ _ _ _ h fun ⟨ip, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
    by_cases hip : ip = 0#32; · rw [ite_eq_left hip] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right hip] at h1 ⊢; exact False.elim h1
  have h4 : Func.wpRoInd witRo ΓnbReal Ψbot lk_sf_native_bin_cb.body
      (witRtPtr, witWctxPtr, 1#64, witCbCtxPtr, ()) mScalTrig
      (fun r m' => r = (0#64, ()) ∧ m' = mScalTrig) (fun _ _ _ _ => False) := by
    apply lk_sf_native_bin_cb_wp witRo ΓnbReal Ψbot hRecogM (hBotM _ _) hRecogS
      (fun _ _ _ _ h => False.elim h)
    dsimp only [lkSfNativeBinCbSpec]; rw [ite_eq_right (by decide)]
    have hSep1 : ((cell64 (witEnvPtr + 48#64) 0#64 ⋆ cell64 witWctxPtr witEnvPtr) ⋆
        Eq (nctxGoodBytes.At witCbCtxPtr)) mScalTrig := by
      have hd1 := wit_disj_at_of_lt (a := witEnvPtr + 48#64) (b := witWctxPtr)
        (xs := Int.toBytes 8 (0#64 : BitVec 64).toInt) (ys := Int.toBytes 8 witEnvPtr.toInt)
        (by decide) (by decide)
      have h12 := sep_iff.mpr ⟨_, _, rfl, hd1, wit_cell64_bytes_eq (witEnvPtr + 48#64) 0#64,
        wit_cell64_bytes_eq witWctxPtr witEnvPtr⟩
      have hLen104 : nctxGoodBytes.length = 104 := by
        dsimp only [nctxGoodBytes]
        simp only [List.length_append, List.length_replicate, Int.toBytes_length]
      have hsub : (((Int.toBytes 8 (0#64 : BitVec 64).toInt).At (witEnvPtr + 48#64)).union
          ((Int.toBytes 8 witEnvPtr.toInt).At witWctxPtr)).inter
          (nctxGoodBytes.At witCbCtxPtr) = ∅ :=
        wit_disj_union_left
          (wit_disj_at_of_lt (by simp only [Int.toBytes_length]; decide)
            (by rw [hLen104]; decide))
          (wit_disj_at_of_lt (by simp only [Int.toBytes_length]; decide)
            (by rw [hLen104]; decide))
      have h3m := sep_iff.mpr ⟨_, _, rfl, hsub, h12, rfl⟩
      have hEqM : (((Int.toBytes 8 (0#64 : BitVec 64).toInt).At (witEnvPtr + 48#64)).union
          ((Int.toBytes 8 witEnvPtr.toInt).At witWctxPtr)).union
          (nctxGoodBytes.At witCbCtxPtr) = mScalTrig := by
        dsimp only [mScalTrig]
        rw [union_comm_of_disjoint _ _ hd1, wit_union_assoc]
      rwa [hEqM] at h3m
    refine ⟨witEnvPtr, 0#64, Eq (nctxGoodBytes.At witCbCtxPtr),
      by rw [ite_eq_right (by decide)]; framecalc using hSep1, ?_⟩
    rw [ite_eq_right (by decide)]
    have h24 : (cell64 (witCbCtxPtr + 80#64) 0#64 ⋆ cell64 (witCbCtxPtr + 88#64) 0#64 ⋆
        cell64 (witCbCtxPtr + 96#64) 0#64) ((List.replicate 24 0).At (witCbCtxPtr + 80#64)) := by
      have hr : List.replicate 24 (0 : UInt8) =
          List.replicate 8 0 ++ (List.replicate 8 0 ++ List.replicate 8 0) := by
        simp only [← wit_replicate_add]
      rw [hr]
      have ht := wit_at_append (witCbCtxPtr + 80#64) (List.replicate 8 0) _ _ _
        (by simp only [List.length_append, List.length_replicate]; omega) (wit_zeros_cell64 _)
        (wit_at_append _ (List.replicate 8 0) _ _ _
          (by simp only [List.length_replicate]; omega) (wit_zeros_cell64 _)
          (wit_zeros_cell64 _))
      simp only [List.length_replicate, BitVec.add_assoc] at ht; framecalc using ht
    have hCtxGood : lkSfNativeBinCtxMem witCbCtxPtr witBlkPtr witPinsPtr 1#64 0x205000#64 1#64
        0x206000#64 0x207000#64 0x208000#64 0x209000#64 0x20A000#64 0#64 0#64 0#64
        (nctxGoodBytes.At witCbCtxPtr) := by
      dsimp only [nctxGoodBytes]
      have ht := wit_at_append witCbCtxPtr _ (List.replicate 24 0) _ _
        (by simp only [List.length_append, List.length_replicate, Int.toBytes_length]; omega)
        (wit_at_append _ _ (Int.toBytes 8 (0x20A000#64 : BitVec 64).toInt) _ _
          (by simp only [List.length_append, Int.toBytes_length]; omega)
        (wit_at_append _ _ (Int.toBytes 8 (0x209000#64 : BitVec 64).toInt) _ _
          (by simp only [List.length_append, Int.toBytes_length]; omega)
        (wit_at_append _ _ (Int.toBytes 8 (0x208000#64 : BitVec 64).toInt) _ _
          (by simp only [List.length_append, Int.toBytes_length]; omega)
        (wit_at_append _ _ (Int.toBytes 8 (0x207000#64 : BitVec 64).toInt) _ _
          (by simp only [List.length_append, Int.toBytes_length]; omega)
        (wit_at_append _ _ (Int.toBytes 8 (0x206000#64 : BitVec 64).toInt) _ _
          (by simp only [List.length_append, Int.toBytes_length]; omega)
        (wit_at_append _ _ (Int.toBytes 8 (1#64 : BitVec 64).toInt) _ _
          (by simp only [List.length_append, Int.toBytes_length]; omega)
        (wit_at_append _ _ (Int.toBytes 8 (0x205000#64 : BitVec 64).toInt) _ _
          (by simp only [List.length_append, Int.toBytes_length]; omega)
        (wit_at_append _ _ (Int.toBytes 8 (1#64 : BitVec 64).toInt) _ _
          (by simp only [List.length_append, Int.toBytes_length]; omega)
        (wit_at_append _ (Int.toBytes 8 witBlkPtr.toInt) (Int.toBytes 8 witPinsPtr.toInt) _ _
          (by simp only [Int.toBytes_length]; omega)
          (wit_cell64_bytes_eq _ _) (wit_cell64_bytes_eq _ _))
        (wit_cell64_bytes_eq _ _)) (wit_cell64_bytes_eq _ _)) (wit_cell64_bytes_eq _ _))
        (wit_cell64_bytes_eq _ _)) (wit_cell64_bytes_eq _ _)) (wit_cell64_bytes_eq _ _))
        (wit_cell64_bytes_eq _ _)) (wit_cell64_bytes_eq _ _)) h24
      unfold lkSfNativeBinCtxMem
      simp only [List.length_append, Int.toBytes_length] at ht; framecalc using ht
    have hSep2 := sep_mono_r (fun _ heq => heq ▸ hCtxGood) hSep1
    refine ⟨witBlkPtr, witPinsPtr, 1#64, 0x205000#64, 1#64, 0x206000#64, 0x207000#64,
      0x208000#64, 0x209000#64, 0x20A000#64, 0#64, 0#64, 0#64, _, by framecalc using hSep2, ?_⟩
    rw [ite_eq_right (by decide)]
    dsimp only [lkSfNbRecognizeTriggerSpec, lkRoIsPtrSpec, lkCps]
    simp only [show ((1#64 : BitVec 64) != 0#64 && ((1#64 : BitVec 64) &&& 1#64) == 0#64) = false by
      decide, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, trivial⟩
  exact ⟨h1, h2, h3, h4,
    bvSolve_universal_alignedSlabIndep ByteArray.empty ByteArray.empty 0
      (NativeBinMulti.bvSolve_nonvacuous_empty.2), rfl⟩

/-- **Witness 3 (`0` Hypotheses, `0` Mocks, `isForall = false`):**
directly executes REAL compiled `lk_sf_nat_from_sized_bytes.body` (`[0x42]` → tagged `lkBox 0x142`),
REAL compiled `lk_sf_corevm_exec_cb.body` (`scrLen = 16385 > 16384` → `0#32`), and REAL compiled
`lk_sf_mode_v_cb.body` (`upEnv = 0x1234` → `0#64`) on concrete finite `Mem 64` with `Γ = ⊥`! -/
theorem mvWit_real_corevm_and_modev_cb_exec_zeroHyp :
    let Γbot : Env := fun _ _ _ _ _ _ _ => False
    let Ψbot : CodeSpecEnv := fun _ _ _ _ _ _ _ => False
    let mByte : Mem 64 := ([0x42].At 0x300000#64)
    let mUpEnv : Mem 64 :=
      ((Int.toBytes 8 witEnvPtr.toInt).At witWctxPtr).union
        ((Int.toBytes 8 (0x1234#64 : BitVec 64).toInt).At (witEnvPtr + 48#64))
    Func.wp Γbot lk_sf_nat_from_sized_bytes.body (witRtPtr, 0x300000#64, 1#64, ()) mByte
      (fun r m' => r = (lkBox 0x142#64, ()) ∧ m' = mByte) (fun _ _ _ _ => False) ∧
    Func.wp Γbot lk_sf_corevm_exec_cb.body
      (witRtPtr, 1#64, 1#64, 16385#64, 0x300000#64, 0x300008#64, ()) ∅
      (fun r m' => r = (0#32, ()) ∧ m' = ∅) (fun _ _ _ _ => False) ∧
    Func.wpRoInd witRo Γbot Ψbot lk_sf_mode_v_cb.body
      (witRtPtr, witWctxPtr, 1#64, witBlkPtr + 296#64, ()) mUpEnv
      (fun r m' => r = (0#64, ()) ∧ m' = mUpEnv) (fun _ _ _ _ => False) := by
  let Γbot : Env := fun _ _ _ _ _ _ _ => False
  let Ψbot : CodeSpecEnv := fun _ _ _ _ _ _ _ => False
  have hBotM : ∀ (as bs : List Ty), SpecMono (fun (_ : Tup Val as) (_ : Mem 64)
      (_ : Post bs) (_ : XPost) => False) := fun _ _ _ _ _ _ _ _ h _ => False.elim h
  have hBotHas : ∀ (g : Sym) (as bs : List Ty), Γbot.Has g
      (fun (_ : Tup Val as) (_ : Mem 64) (_ : Post bs) (_ : XPost) => False) :=
    fun _ _ _ _ _ _ _ h => False.elim h
  have h1 : Func.wp Γbot lk_sf_nat_from_sized_bytes.body (witRtPtr, 0x300000#64, 1#64, ())
      ([0x42].At 0x300000#64) (fun r m' => r = (lkBox 0x142#64, ()) ∧ m' = [0x42].At 0x300000#64)
      (fun _ _ _ _ => False) := by
    apply lk_sf_nat_from_sized_bytes_wp Γbot (hBotM _ _) (hBotM _ _)
      (hBotHas _ _ _) (hBotHas _ _ _)
    dsimp only [lkSfNatFromSizedBytesSpec]
    rw [ite_eq_right (by decide)]
    refine ⟨[0x42], emp, rfl, by unfold bytes; rw [sep_emp], ?_⟩
    rw [ite_eq_left (by decide)]
    exact ⟨by unfold sfPackSmallSizedBytes lkBox; rfl, rfl⟩
  have h2 : Func.wp Γbot lk_sf_corevm_exec_cb.body
      (witRtPtr, 1#64, 1#64, 16385#64, 0x300000#64, 0x300008#64, ()) ∅
      (fun r m' => r = (0#32, ()) ∧ m' = ∅) (fun _ _ _ _ => False) := by
    apply lk_sf_corevm_exec_cb_wp Γbot (hBotM _ _) (hBotM _ _) (hBotM _ _) (hBotM _ _) (hBotM _ _)
      (hBotM _ _) (hBotM _ _) (hBotM _ _) (hBotM _ _) (hBotM _ _)
      (hBotHas _ _ _) (hBotHas _ _ _) (hBotHas _ _ _) (hBotHas _ _ _) (hBotHas _ _ _)
      (hBotHas _ _ _) (hBotHas _ _ _) (hBotHas _ _ _) (hBotHas _ _ _) (hBotHas _ _ _)
    dsimp only [lkSfCoreVmExecCbSpec]
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    exact ⟨rfl, rfl⟩
  let mUpEnv : Mem 64 :=
    ((Int.toBytes 8 witEnvPtr.toInt).At witWctxPtr).union
      ((Int.toBytes 8 (0x1234#64 : BitVec 64).toInt).At (witEnvPtr + 48#64))
  have h3 : Func.wpRoInd witRo Γbot Ψbot lk_sf_mode_v_cb.body
      (witRtPtr, witWctxPtr, 1#64, witBlkPtr + 296#64, ()) mUpEnv
      (fun r m' => r = (0#64, ()) ∧ m' = mUpEnv) (fun _ _ _ _ => False) := by
    apply lk_sf_mode_v_cb_wp witRo Γbot Ψbot (hBotM _ _) (hBotM _ _)
      (hBotHas _ _ _) (hBotHas _ _ _)
    dsimp only [lkSfModeVCbSpec]; rw [ite_eq_right (by decide)]
    refine ⟨witEnvPtr, 0x1234#64, emp, ?_, ?_⟩
    · rw [ite_eq_right (by decide), sep_emp]
      have h0 := wit_sep_at_union (wit_cell64_bytes_eq (witEnvPtr + 48#64) 0x1234#64)
        (wit_cell64_bytes_eq witWctxPtr witEnvPtr) (by decide) (by decide)
      have hd := wit_disj_at_of_lt (a := witEnvPtr + 48#64) (b := witWctxPtr)
        (xs := Int.toBytes 8 (0x1234#64 : BitVec 64).toInt)
        (ys := Int.toBytes 8 witEnvPtr.toInt) (by decide) (by decide)
      rw [union_comm_of_disjoint _ _ hd] at h0; fperm h0
    · rw [ite_eq_left (Or.inr (by decide))]; exact ⟨rfl, rfl⟩
  exact ⟨h1, h2, h3⟩

/-- **Witness 4 (`0` Hypotheses, `isForall = false`):**
concrete `#[bs_kissat, mv_kissat]` AND `#[bs_kissat_bad_hdr, mv_kissat]` Mode-V arena total-safety
witness instantiating `witRo`, `sfUnivModeVArenaDomChecked`, `sfUnivStepStreamPolicyOk`, and
`nv_kissat_modeV_arena_total_safe_concrete_mem` / `nv_bad_hdr_modeV_arena_total_safe_concrete_mem`!
-/
theorem mvWit_kissat_modeV_arena_safeInv_zeroHyp :
    let ins : NativeInputs := #[bs_kissat, mv_kissat]
    let mvAddr : BitVec 64 := 0x140008#64 + BitVec.ofNat 64 bs_kissat.length
    let inBufs : List (BitVec 64 × List UInt8) := [(0x140008#64, bs_kissat), (mvAddr, mv_kissat)]
    let scrBufs : List (BitVec 64 × List UInt8) :=
      [(0x100000#64, List.replicate sfSlabLen 0), (0x140000#64, List.replicate 8 0)]
    let m0 := nvModeVArenaMem bs_kissat mv_kissat
    sfUnivModeVArenaDomChecked ins = true ∧
    sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat ∧
    sfDecodeFilePure bs_kissat = some bs_kissat_decls ∧
    bs_kissat_decls.length = 10 ∧
    (arenaMem inBufs ⋆ arenaMem scrBufs) m0 ∧
    lkSfModeVArenaSpec witRo lkTcStateDestroyExtSpec (nvPosModeVDeclStepSpec 0#32)
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun _ m' => ∃ (hits : BitVec 64) (Rh : Mem 64 → Prop),
        (cell64 0x140000#64 hits ⋆ Rh) m') (fun _ _ _ _ => False) ∧
    (sfDecodeFilePure bs_kissat_bad_hdr = none ∧
      let mvAddrB : BitVec 64 := 0x140008#64 + BitVec.ofNat 64 bs_kissat_bad_hdr.length
      let inBufsB : List (BitVec 64 × List UInt8) :=
        [(0x140008#64, bs_kissat_bad_hdr), (mvAddrB, mv_kissat)]
      lkSfModeVArenaSpec witRo lkTcStateDestroyExtSpec (fun _ _ _ _ => False)
        (nativeArgs inBufsB scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList)
        (nvModeVArenaMem bs_kissat_bad_hdr mv_kissat)
        (fun _ m' => ∃ (hits : BitVec 64) (Rh : Mem 64 → Prop),
          (cell64 0x140000#64 hits ⋆ Rh) m') (fun _ _ _ _ => False)) := by
  have hCb : witRo.codeAddr "lk_sf_mode_v_cb" = some 0x90000#64 := rfl
  have hEx : witRo.codeAddr "lk_sf_corevm_exec_cb" = some 0x91000#64 := rfl
  obtain ⟨_, hDec, hLen, hmArena, hSpec⟩ :=
    nv_kissat_modeV_arena_total_safe_concrete_mem witRo hCb hEx
  obtain ⟨_, hBadDec, _, hBadSpec⟩ :=
    nv_bad_hdr_modeV_arena_total_safe_concrete_mem witRo hCb hEx
  exact ⟨sfUnivModeVArenaDomChecked_bs_mv_kissat, sfUnivStepStreamPolicyOk_bs_kissat,
    hDec, hLen, hmArena, hSpec, hBadDec, hBadSpec⟩

end

-- Compile-time `isForall = false` (0-hypothesis!) verification on ALL 4 headline witnesses!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [``mvWit_concrete_invariants_zeroHyp,
             ``mvWit_real_native_bin_cb_exec_zeroHyp,
             ``mvWit_real_corevm_and_modev_cb_exec_zeroHyp,
             ``mvWit_kissat_modeV_arena_safeInv_zeroHyp] do
    let some info := env.find? nm | throwError "missing {nm}"
    if info.type.isForall then
      throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

/-! ## 3. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 witRo
#assert_std3 witRtPtr
#assert_std3 witEnvPtr
#assert_std3 witBlkPtr
#assert_std3 witPinsPtr
#assert_std3 witWctxPtr
#assert_std3 witCbCtxPtr
#assert_std3 witSort0Ptr
#assert_std3 witCvPtr
#assert_std3 witQvPtr
#assert_std3 witCiPtr
#assert_std3 witSort0Obj
#assert_std3 witCvObj
#assert_std3 witQvObj
#assert_std3 witCiObj
#assert_std3 witHeapMap
#assert_std3 witSt0
#assert_std3 witQuotCi
#assert_std3 witPinTuple
#assert_std3 witMvBlob
#assert_std3 witBlkBytes
#assert_std3 witPinsBytes
#assert_std3 witModeVBlkMem
#assert_std3 mvWit_concrete_invariants_zeroHyp
#assert_std3 mvWit_real_native_bin_cb_exec_zeroHyp
#assert_std3 mvWit_real_corevm_and_modev_cb_exec_zeroHyp
#assert_std3 mvWit_kissat_modeV_arena_safeInv_zeroHyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeWitness
