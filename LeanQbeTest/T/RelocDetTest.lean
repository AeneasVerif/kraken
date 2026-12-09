/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Det.Reloc
import LeanQbe.T.Det.RelocCheck
import LeanQbe.T.Det.RelocLockstep
import LeanQbe.T.Det.RelocInfer
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Kissat.Src.Congruence
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.CopyWiden

/-!
# Theorem B Relocation Determinism Test Suite (`RelocDetTest`)

End-to-end verification and axiom audit for `LeanQbe.T.Det.Reloc*`:
1. Synthetic `Func` / `Fn` / `Module` kernel `t_kernel_rfl` checks + `Fn.relocCheck_sound`,
   `Module.relocCheck_sound`, and `Fn.detOutcome_reloc_any_valid` (`V_mid` chaining) covering:
   - pointer-header dereference, array load/store, and multi-function `.call`,
   - Ext-1 nullable pointer `P? r ± S` (`optPtr` → `optPtrOff`) + null-check refinement,
   - Ext-2 homogeneous pointer array `tm[tc]` + store/load `fieldRange` invariant `tc ∈ [0, 1]`,
   - Ext-4 aligned `& ~31` carve & `& 31` low-bit extract under `64 ∣ δ`,
   - Ext-4 bounded pointer loop with both materialized `BlockHints` and
     `RelocInfer.inferBlockHints`,
   - negative rejection tests (ptr leak, ptr XOR, cross-region cmp, out-of-range store, bad mask),
   - concrete two-placement `GoodPair` / `RelocMidFit` + `FnRelocOK` instantiation.
2. Real Kissat C0 kernel `Eq.refl` (`t_kernel_rfl`, `0` `native_decide`) checks on `Src.Congruence`
   functions including the 375-line `kissat_congruence_eval_gate` + untrusted `inferHdrPtrSlots`.
3. `#print axioms` audit strictly `<= std3` (`propext`, `Classical.choice`, `Quot.sound`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.RelocDetTest

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Congruence

/-! ## 1. Synthetic Multi-Region Configuration (Header + Arrays + Ext-1/Ext-2/Ext-4) -/

/-- Region 0: 32-byte header with slot 0 = `ptr 1`, slot 1 = `optPtr 2`, slots 2..3 = scalar. -/
def hdr0Desc : StructDesc where
  size := 32
  ptrCells := ((Trie.empty.insert 0 (.ptr 1 false)).insert 1 (.optPtr 2 false))
  fieldRanges := []

/-- Region 3: 32-byte Ext-2 struct with homogeneous pointer array `tm[0..1]` at slots 0..1
and scalar selector `tc ∈ [0, 1]` at offset 16 (width 8). -/
def hdr3Desc : StructDesc where
  size := 32
  ptrCells := ((Trie.empty.insert 0 (.ptr 1 false)).insert 1 (.ptr 1 false))
  fieldRanges := [⟨16, 8, 0, 1⟩]

/-- Four-region test config:
- Region 0: `hdr0Desc` (8-byte aligned)
- Region 1: scalar array buffer (64-byte aligned, `alignLog2 := 6`)
- Region 2: optional scalar buffer (64-byte aligned, `alignLog2 := 6`)
- Region 3: `hdr3Desc` (8-byte aligned, Ext-2 homogeneous ptr array + `fieldRange`) -/
def testCfg : RelocCfg where
  regions := [
    ⟨3, some hdr0Desc⟩,
    ⟨6, none⟩,
    ⟨6, none⟩,
    ⟨3, some hdr3Desc⟩
  ]

theorem testCfg_fieldRangesScalar : testCfg.fieldRangesScalar = true := by t_kernel_rfl

/-! ## 2. Multi-Function Header-Deref + Array Load/Store + `.call` -/

/-- Helper: loads `arr[idx]`, adds `delta`, stores back, returns updated `i32`. -/
def fnArrReadAdd : Fn :=
  ⟨"arr_read_add", [i64, i64, i32], [i32], fun _ _ (p, idx, delta, ()) =>
    .let_ ⟨.shl i64, (.var idx, .imm 2#64, ())⟩ fun (byteOff, ()) =>
    .let_ ⟨.add i64, (.var p, .var byteOff, ())⟩ fun (elemAddr, ()) =>
    .load i32 (.var elemAddr) fun v =>
    .let_ ⟨.add i32, (.var v, .var delta, ())⟩ fun (v', ()) =>
    .store (.var v') (.var elemAddr) (.ret (.var v', ()))⟩

/-- Caller: dereferences `h->arr` (slot 0), calls `arr_read_add(arr, idx, 7)`, stores scalar
result into `h->out` (offset 16), and returns it. -/
def fnHdrCall : Fn :=
  ⟨"hdr_call", [i64, i64], [i32], fun _ _ (h, idx, ()) =>
    .load i64 (.var h) fun arr =>
    .call "arr_read_add" (as := [i64, i64, i32]) (bs := [i32])
      (.var arr, .var idx, .imm 7#32, ()) fun (res, ()) =>
    .let_ ⟨.add i64, (.var h, .imm 16#64, ())⟩ fun (outAddr, ()) =>
    .store (.var res) (.var outAddr) (.ret (.var res, ()))⟩

def sigArrReadAdd : RelocSig :=
  ⟨[.ptr 1 .unbnd, .scal .any, .scal .any], [.scal .any]⟩

def sigHdrCall : RelocSig :=
  ⟨[.hdr 0 0 0 0, .scal .any], [.scal .any]⟩

def multiSigTbl : SigTable :=
  [("arr_read_add", sigArrReadAdd), ("hdr_call", sigHdrCall)]

def multiFnMod : Module := { fns := [fnArrReadAdd, fnHdrCall] }

theorem multiFnMod_relocCheck :
    multiFnMod.relocCheck testCfg multiSigTbl (fun _ => .empty) = true := by t_kernel_rfl

theorem multiFnMod_opsDet : multiFnMod.opsDet = true :=
  Module.opsDet_of_relocCheck multiFnMod_relocCheck

/-- `FnRelocOK` for `fnHdrCall` across any `GoodPair` and arbitrary fuels. -/
theorem fnHdrCall_reloc_sound : FnRelocOK testCfg multiFnMod fnHdrCall sigHdrCall :=
  Module.relocCheck_sound multiFnMod_relocCheck (by simp [multiFnMod]) rfl

/-- End-to-end `V_mid` chaining (`Fn.detOutcome_reloc_any_valid`) for `fnHdrCall` across ANY two
valid placements `ρ₁, ρ₂` (zero `GoodPair` hypothesis): bit-exact equal return `i32` and identical
scalar output bytes independent of buffer base addresses. -/
theorem fnHdrCall_detOutcome_any_valid
    {ρ₁ ρ₂ : Placement} (hV₁ : ValidPlacement testCfg ρ₁) (hV₂ : ValidPlacement testCfg ρ₂)
    (hsz : ∀ r < testCfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hfit : RelocMidFit testCfg ρ₁)
    {fuel : Nat} {args₁ args₂ : Tup Val fnHdrCall.as} {m₁ m₂ : Mem 64}
    {r₁ : Tup Val fnHdrCall.rs} {m₁' : Mem 64}
    (hargs : TupValRel testCfg ρ₁ ρ₂ sigHdrCall.argKinds fnHdrCall.as args₁ args₂)
    (hm : MemRel testCfg ρ₁ ρ₂ m₁ m₂)
    (h1 : interpFn multiFnMod fuel fnHdrCall args₁ m₁ = .ok r₁ m₁')
    (hno_ub : ∀ (ρ : Placement) (args : Tup Val fnHdrCall.as) (m : Mem 64),
      ValidPlacement testCfg ρ →
      (∀ r < testCfg.numRegions, ρ₁.size r = ρ.size r) →
      TupValRel testCfg ρ₁ ρ sigHdrCall.argKinds fnHdrCall.as args₁ args →
      MemRel testCfg ρ₁ ρ m₁ m →
      interpFn multiFnMod fuel fnHdrCall args m ≠ .ub) :
    (detOutcome multiFnMod fnHdrCall args₁ m₁).1 =
      (detOutcome multiFnMod fnHdrCall args₂ m₂).1 ∧
    (∀ r < testCfg.numRegions, ∀ off < ρ₁.size r, testCfg.isScalarByte r off = true →
      logicalByte ρ₁ (detOutcome multiFnMod fnHdrCall args₁ m₁).2 r off =
        logicalByte ρ₂ (detOutcome multiFnMod fnHdrCall args₂ m₂).2 r off) := by
  have hlock := Module.relocCheck_lockstep multiFnMod_relocCheck (fn := fnHdrCall)
    (by simp [multiFnMod]) rfl
  obtain ⟨r₂, m₂', _, heq₁, heq₂, hret, hm'⟩ :=
    Fn.detOutcome_reloc_any_valid hlock hV₁ hV₂ hsz hfit testCfg_fieldRangesScalar
      rfl rfl hargs hm h1 hno_ub
  rw [heq₁, heq₂]
  exact ⟨TupValRel.eq_of_all_scal rfl hret,
    fun r hr off hoff hs => hm'.scalarBytes r hr off hoff hs⟩

/-! ## 3. Ext-1 (`optPtr ± S` + Null Refinement), Ext-2 (`homogPtrArray + fieldRange`),
Ext-4 (`& ~31` Carve & Bounded Pointer Loop + `RelocInfer`) -/

/-- Ext-1 test: loads nullable `q = h->opt_out` (`.optPtr 2 .unbnd`), computes `q + off`
(`.optPtrOff 2`), guards `q != 0` (`ptrNonNull`), stores and reloads `val` via `q + off`. -/
def fnOptPtrStore : Fn :=
  ⟨"opt_ptr_store", [i64, i64, i32], [i32], fun _ _ (h, off, val, ()) =>
    .let_ ⟨.add i64, (.var h, .imm 8#64, ())⟩ fun (slotAddr, ()) =>
    .load i64 (.var slotAddr) fun q =>
    .let_ ⟨.add i64, (.var q, .var off, ())⟩ fun (qShifted, ()) =>
    .let_ ⟨.cmp .ne i64 .bool rfl, (.var q, .imm 0#64, ())⟩ fun (nonNull, ()) =>
    .jnz (.var nonNull)
      (.store (.var val) (.var qShifted)
        (.load i32 (.var qShifted) fun loaded => .ret (.var loaded, ())))
      (.ret (.imm 0#32, ()))⟩

def sigOptPtrStore : RelocSig :=
  ⟨[.hdr 0 0 0 0, .scal .any, .scal .any], [.scal .any]⟩

theorem fnOptPtrStore_relocCheck :
    fnOptPtrStore.relocCheck testCfg (fun _ => none) .empty sigOptPtrStore = true := by
  t_kernel_rfl

theorem fnOptPtrStore_reloc_sound :
    FnRelocOK testCfg { fns := [fnOptPtrStore] } fnOptPtrStore sigOptPtrStore :=
  Fn.relocCheck_sound (sigs := fun _ => none) (fun _ _ _ _ _ _ h => by cases h)
    fnOptPtrStore_relocCheck

/-- Ext-2 test: masks `tc = sel & 1` (`[0, 1]`), stores `tc` into `h3 + 16` (validated against
`FieldRange ⟨16, 8, 0, 1⟩`), reloads `tc2` (recovering `[0, 1]`), indexes homogeneous pointer
array `h3 + (tc2 << 3)` (`.hdr 3 0 8 8` → `ptr 1 .unbnd`), stores and reloads `v`. -/
def fnHomogPtrArr : Fn :=
  ⟨"homog_ptr_arr", [i64, i64, i32], [i32], fun _ _ (h3, sel, v, ()) =>
    .let_ ⟨.and i64, (.var sel, .imm 1#64, ())⟩ fun (tc, ()) =>
    .let_ ⟨.add i64, (.var h3, .imm 16#64, ())⟩ fun (tcAddr, ()) =>
    .store (.var tc) (.var tcAddr)
      (.load i64 (.var tcAddr) fun tc2 =>
      .let_ ⟨.shl i64, (.var tc2, .imm 3#64, ())⟩ fun (slotOff, ()) =>
      .let_ ⟨.add i64, (.var h3, .var slotOff, ())⟩ fun (ptrSlot, ()) =>
      .load i64 (.var ptrSlot) fun arr =>
      .store (.var v) (.var arr)
        (.load i32 (.var arr) fun out => .ret (.var out, ())))⟩

def sigHomogPtrArr : RelocSig :=
  ⟨[.hdr 3 0 0 0, .scal .any, .scal .any], [.scal .any]⟩

theorem fnHomogPtrArr_relocCheck :
    fnHomogPtrArr.relocCheck testCfg (fun _ => none) .empty sigHomogPtrArr = true := by
  t_kernel_rfl

theorem fnHomogPtrArr_reloc_sound :
    FnRelocOK testCfg { fns := [fnHomogPtrArr] } fnHomogPtrArr sigHomogPtrArr :=
  Fn.relocCheck_sound (sigs := fun _ => none) (fun _ _ _ _ _ _ h => by cases h)
    fnHomogPtrArr_relocCheck

/-- Ext-4 alignment mask test: on 64-byte aligned region 1 (`alignLog2 = 6`), extracts
`rem = p & 31` (`2^5 ∣ δ` → scalar `[0, 31]`), aligns `aligned = (p + 31) & ~31` (`ptr 1`),
stores `rem` at `aligned`, and returns `rem`. -/
def fnAlignCarve : Fn :=
  ⟨"align_carve", [i64], [i64], fun _ _ (p, ()) =>
    .let_ ⟨.and i64, (.var p, .imm 31#64, ())⟩ fun (rem, ()) =>
    .let_ ⟨.add i64, (.var p, .imm 31#64, ())⟩ fun (pPlus, ()) =>
    .let_ ⟨.and i64, (.var pPlus, .imm (~~~31#64), ())⟩ fun (aligned, ()) =>
    .store (.var rem) (.var aligned) (.ret (.var rem, ()))⟩

def sigAlignCarve : RelocSig :=
  ⟨[.ptr 1 .unbnd], [.scal .any]⟩

theorem fnAlignCarve_relocCheck :
    fnAlignCarve.relocCheck testCfg (fun _ => none) .empty sigAlignCarve = true := by
  t_kernel_rfl

theorem fnAlignCarve_reloc_sound :
    FnRelocOK testCfg { fns := [fnAlignCarve] } fnAlignCarve sigAlignCarve :=
  Fn.relocCheck_sound (sigs := fun _ => none) (fun _ _ _ _ _ _ h => by cases h)
    fnAlignCarve_relocCheck

/-- Ext-4 bounded pointer loop with non-scalar `BlockHints`:
`while (p <u endP) { acc += *(u32 *)p; p += 4; } return acc;` -/
def fnPtrLoop : Fn :=
  ⟨"ptr_loop", [i64, i64], [i32], fun _ _ (p0, endP, ()) =>
    .group (sig := [[i64, i32]])
      (fun (loopL, ()) =>
        .cons (fun (p, acc, ()) =>
          .let_ ⟨.cmp .ult i64 .bool rfl, (.var p, .var endP, ())⟩ fun (cond, ()) =>
          .jnz (.var cond)
            (.load i32 (.var p) fun v =>
              .let_ ⟨.add i32, (.var acc, .var v, ())⟩ fun (acc', ()) =>
              .let_ ⟨.add i64, (.var p, .imm 4#64, ())⟩ fun (p', ()) =>
              .jump loopL (.var p', .var acc', ()))
            (.ret (.var acc, ())))
        .nil)
      (fun (loopL, ()) =>
        .jump loopL (.var p0, .imm 0#32, ()))⟩

def sigPtrLoop : RelocSig :=
  ⟨[.ptr 1 (.bnd 0 0), .ptr 1 (.bnd 0 0)], [.scal .any]⟩

def ptrLoopHints : BlockHints :=
  Trie.empty.insert 0 [.ptr 1 (.bnd 0 4), .scal .any]

/-- Verified single-pass kernel check with materialized `BlockHints`. -/
theorem fnPtrLoop_relocCheck :
    fnPtrLoop.relocCheck testCfg (fun _ => none) ptrLoopHints sigPtrLoop = true := by
  t_kernel_rfl

/-- Untrusted `RelocInfer.inferBlockHints` automatically infers valid loop hints that pass the
verified checker! -/
theorem fnPtrLoop_relocCheck_inferred :
    fnPtrLoop.relocCheckWithInfer testCfg (fun _ => none) sigPtrLoop = true := by
  t_kernel_rfl

theorem fnPtrLoop_reloc_sound :
    FnRelocOK testCfg { fns := [fnPtrLoop] } fnPtrLoop sigPtrLoop :=
  Fn.relocCheck_sound (sigs := fun _ => none) (fun _ _ _ _ _ _ h => by cases h)
    fnPtrLoop_relocCheck

/-! ## 4. Negative Rejection Sanity Checks (Must Reject Unrelocatable IR) -/

/-- Pointer-to-scalar return leak must be rejected. -/
def fnBadLeak : Fn :=
  ⟨"bad_leak", [i64], [i64], fun _ _ (p, ()) => .ret (.var p, ())⟩

theorem fnBadLeak_rejected :
    fnBadLeak.relocCheck testCfg (fun _ => none) .empty ⟨[.ptr 1 .unbnd], [.scal .any]⟩ = false :=
  by t_kernel_rfl

/-- Bitwise XOR on a pointer must be rejected. -/
def fnBadXor : Fn :=
  ⟨"bad_xor", [i64], [i64], fun _ _ (p, ()) =>
    .let_ ⟨.xor i64, (.var p, .imm 123#64, ())⟩ fun (x, ()) => .ret (.var x, ())⟩

theorem fnBadXor_rejected :
    fnBadXor.relocCheck testCfg (fun _ => none) .empty ⟨[.ptr 1 .unbnd], [.scal .any]⟩ = false :=
  by t_kernel_rfl

/-- Cross-region pointer ordering (`ptr 1 <u ptr 2`) must be rejected. -/
def fnBadCrossCmp : Fn :=
  ⟨"bad_cross_cmp", [i64, i64], [.bool], fun _ _ (p1, p2, ()) =>
    .let_ ⟨.cmp .ult i64 .bool rfl, (.var p1, .var p2, ())⟩ fun (b, ()) => .ret (.var b, ())⟩

theorem fnBadCrossCmp_rejected :
    fnBadCrossCmp.relocCheck testCfg (fun _ => none) .empty
      ⟨[.ptr 1 (.bnd 0 0), .ptr 2 (.bnd 0 0)], [.scal .any]⟩ = false := by t_kernel_rfl

/-- Storing out-of-range scalar `5` into Ext-2 `fieldRange` `[0, 1]` must be rejected. -/
def fnBadFieldRangeStore : Fn :=
  ⟨"bad_fr_store", [i64], [], fun _ _ (h3, ()) =>
    .let_ ⟨.add i64, (.var h3, .imm 16#64, ())⟩ fun (a, ()) =>
    .store (t := i64) (.imm 5#64) (.var a) (.ret ())⟩

theorem fnBadFieldRangeStore_rejected :
    fnBadFieldRangeStore.relocCheck testCfg (fun _ => none) .empty
      ⟨[.hdr 3 0 0 0], []⟩ = false := by t_kernel_rfl

/-- Masking `& ~127` on a 64-byte aligned region (`alignLog2 = 6 < 7`) must be rejected. -/
def fnBadMask : Fn :=
  ⟨"bad_mask", [i64], [i64], fun _ _ (p, ()) =>
    .let_ ⟨.and i64, (.var p, .imm (~~~127#64), ())⟩ fun (q, ()) => .ret (.var q, ())⟩

theorem fnBadMask_rejected :
    fnBadMask.relocCheck testCfg (fun _ => none) .empty
      ⟨[.ptr 1 .unbnd], [.ptr 1 .unbnd]⟩ = false := by t_kernel_rfl

/-! ## 5. Concrete Two-Placement Validity & `RelocMidFit` Witness -/

/-- Concrete valid placement `ρ₁` for `testCfg` at bases `0x10000`, `0x20000`, `0x30000`,
`0x40000` (each 256 bytes, 64-byte aligned). -/
def concretePlacement1 : Placement where
  base := fun r =>
    match r with
    | 0 => 0x10000#64
    | 1 => 0x20000#64
    | 2 => 0x30000#64
    | _ => 0x40000#64
  size := fun _ => 256

/-- Concrete valid placement `ρ₂` for `testCfg` at shifted bases `0x50000`, `0x90000`, `0xD0000`,
`0x110000` (each 256 bytes, 64-byte aligned). -/
def concretePlacement2 : Placement where
  base := fun r =>
    match r with
    | 0 => 0x50000#64
    | 1 => 0x90000#64
    | 2 => 0xD0000#64
    | _ => 0x110000#64
  size := fun _ => 256

private theorem concretePlacement1_valid : ValidPlacement testCfg concretePlacement1 where
  nonnull := fun r hr => by
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ => decide
  alignBound := fun r hr => by
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ => decide
  aligned := fun r hr => by
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ => decide
  structSize := fun r hr sd hsd => by
    match r, hr with
    | 0, _ | 3, _ => cases hsd; decide
    | 1, _ | 2, _ => cases hsd
  fits := fun r hr => by
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ => decide
  totalSize := by decide
  disjoint := fun r₁ hr₁ r₂ hr₂ hne p ⟨o₁, ho₁, h1⟩ ⟨o₂, ho₂, h2⟩ => by
    have heq := congrArg BitVec.toNat (h1.symm.trans h2)
    match r₁, hr₁, r₂, hr₂ with
    | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ => exact hne rfl
    | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
    | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ =>
      dsimp only [concretePlacement1] at ho₁ ho₂ heq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at heq
      omega

private theorem concretePlacement2_valid : ValidPlacement testCfg concretePlacement2 where
  nonnull := fun r hr => by
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ => decide
  alignBound := fun r hr => by
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ => decide
  aligned := fun r hr => by
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ => decide
  structSize := fun r hr sd hsd => by
    match r, hr with
    | 0, _ | 3, _ => cases hsd; decide
    | 1, _ | 2, _ => cases hsd
  fits := fun r hr => by
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ => decide
  totalSize := by decide
  disjoint := fun r₁ hr₁ r₂ hr₂ hne p ⟨o₁, ho₁, h1⟩ ⟨o₂, ho₂, h2⟩ => by
    have heq := congrArg BitVec.toNat (h1.symm.trans h2)
    match r₁, hr₁, r₂, hr₂ with
    | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ => exact hne rfl
    | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
    | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ =>
      dsimp only [concretePlacement2] at ho₁ ho₂ heq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at heq
      omega

private theorem concretePlacement1_midFit : RelocMidFit testCfg concretePlacement1 := by
  unfold RelocMidFit
  decide

/-- Concrete instantiation of `V_mid` chaining (`fnHdrCall_detOutcome_any_valid`) on
`concretePlacement1` and `concretePlacement2`: ZERO `GoodPair` hypothesis required! -/
theorem fnHdrCall_concrete_placements_reloc
    {fuel : Nat} {args₁ args₂ : Tup Val fnHdrCall.as} {m₁ m₂ : Mem 64}
    {r₁ : Tup Val fnHdrCall.rs} {m₁' : Mem 64}
    (hargs : TupValRel testCfg concretePlacement1 concretePlacement2
      sigHdrCall.argKinds fnHdrCall.as args₁ args₂)
    (hm : MemRel testCfg concretePlacement1 concretePlacement2 m₁ m₂)
    (h1 : interpFn multiFnMod fuel fnHdrCall args₁ m₁ = .ok r₁ m₁')
    (hno_ub : ∀ (ρ : Placement) (args : Tup Val fnHdrCall.as) (m : Mem 64),
      ValidPlacement testCfg ρ →
      (∀ r < testCfg.numRegions, concretePlacement1.size r = ρ.size r) →
      TupValRel testCfg concretePlacement1 ρ sigHdrCall.argKinds fnHdrCall.as args₁ args →
      MemRel testCfg concretePlacement1 ρ m₁ m →
      interpFn multiFnMod fuel fnHdrCall args m ≠ .ub) :
    (detOutcome multiFnMod fnHdrCall args₁ m₁).1 =
      (detOutcome multiFnMod fnHdrCall args₂ m₂).1 :=
  (fnHdrCall_detOutcome_any_valid concretePlacement1_valid concretePlacement2_valid
    (fun _ _ => rfl) concretePlacement1_midFit hargs hm h1 hno_ub).1

/-! ## 6. Real Kissat C0 Kernel `Eq.refl` Verification (`Src.Congruence`) -/

/-- Exact 42 pointer word indices (`q = off / 8`) inside `FullHdr` (`1152` bytes = `144` words). -/
def fullHdrPtrSlots : List Nat :=
  [ 2,
    8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
    25, 26, 27, 28, 29, 30,
    45, 46, 47, 48, 49, 50, 51, 52, 53, 54,
    100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112,
    115, 117 ]

def fullHdrPtrTrie : Trie CellKind :=
  fullHdrPtrSlots.foldl (fun t q => t.insert q (.ptr 1 false)) .empty

/-- `FullHdr` struct layout (`1152` bytes) + single scalar work arena (region 1). -/
def kissatFullHdrCfg : RelocCfg where
  regions := [
    ⟨3, some ⟨1152, fullHdrPtrTrie, []⟩⟩,
    ⟨6, none⟩
  ]

private def hdrSig (extraScalArgs : Nat) (retScal : Bool := true) : RelocSig :=
  ⟨.hdr 0 0 0 0 :: List.replicate extraScalArgs (.scal .any),
    if retScal then [.scal .any] else []⟩

/-- Callee signature table for the verified `Src.Congruence` slice. -/
def congSigTbl : SigTable :=
  [ ("kissat_congruence_find", ⟨[.ptr 1 .unbnd, .scal .any], [.scal .any]⟩)
  , ("kissat_congruence_merge", hdrSig 2 true)
  , ("kissat_congruence_mark_trail", hdrSig 2 false)
  , ("kissat_congruence_unit_fold", hdrSig 2 true)
  , ("kissat_congruence_equiv_fold", hdrSig 3 true)
  , ("kissat_congruence_eval_equiv", hdrSig 4 true)
  , ("kissat_congruence_match_and", hdrSig 3 true)
  , ("kissat_congruence_match_xor", hdrSig 3 true)
  , ("kissat_congruence_ht_remove", hdrSig 4 false)
  , ("kissat_congruence_enqueue_var", hdrSig 2 false)
  , ("kissat_congruence_eval_gate", hdrSig 5 true)
  , ("kissat_sort_u32", ⟨[.ptr 1 .unbnd, .scal .any], []⟩)
  , ("kissat_assign_unit", hdrSig 1 true)
  , ("kissat_new_binary_clause", hdrSig 2 true)
  , ("kissat_dense_propagate", hdrSig 0 true) ]

theorem kissat_congruence_find_relocCheck :
    kissat_congruence_find.relocCheckTbl kissatFullHdrCfg congSigTbl .empty = true := by
  t_kernel_rfl

theorem kissat_congruence_merge_relocCheck :
    kissat_congruence_merge.relocCheckTbl kissatFullHdrCfg congSigTbl .empty = true := by
  t_kernel_rfl

theorem kissat_congruence_mark_trail_relocCheck :
    kissat_congruence_mark_trail.relocCheckTbl kissatFullHdrCfg congSigTbl .empty = true := by
  t_kernel_rfl

theorem kissat_congruence_unit_fold_relocCheck :
    kissat_congruence_unit_fold.relocCheckTbl kissatFullHdrCfg congSigTbl .empty = true := by
  t_kernel_rfl

theorem kissat_congruence_equiv_fold_relocCheck :
    kissat_congruence_equiv_fold.relocCheckTbl kissatFullHdrCfg congSigTbl .empty = true := by
  t_kernel_rfl

theorem kissat_congruence_enqueue_var_relocCheck :
    kissat_congruence_enqueue_var.relocCheckTbl kissatFullHdrCfg congSigTbl .empty = true := by
  t_kernel_rfl

/-- Real 375-line Kissat C0 heavy function `kissat_congruence_eval_gate`: kernel `Eq.refl`
(`t_kernel_rfl`, zero `native_decide`, zero block-param hints!). -/
theorem kissat_congruence_eval_gate_relocCheck :
    kissat_congruence_eval_gate.relocCheckTbl kissatFullHdrCfg congSigTbl .empty = true := by
  t_kernel_rfl

/-- Soundness instantiation on real Kissat `kissat_congruence_eval_gate`. -/
theorem kissat_congruence_eval_gate_reloc_sound {M : Module}
    (hcal : CalleeRelocChecked kissatFullHdrCfg congSigTbl.lookup M) :
    FnRelocOK kissatFullHdrCfg M kissat_congruence_eval_gate (hdrSig 5 true) :=
  Fn.relocCheck_sound hcal kissat_congruence_eval_gate_relocCheck

def evalGateInferredSlots : List Nat :=
  kissat_congruence_eval_gate.inferHdrPtrSlots 1152

def mergeInferredSlots : List Nat :=
  kissat_congruence_merge.inferHdrPtrSlots 1152

def markTrailInferredSlots : List Nat :=
  kissat_congruence_mark_trail.inferHdrPtrSlots 1152

/-- Untrusted IR header pointer-slot discovery on real Kissat `kissat_congruence_eval_gate`,
`kissat_congruence_merge`, and `kissat_congruence_mark_trail` discovers their directly
dereferenced header pointer fields (`values=8, trail=12, tmp_lits=17, repr=102,
tarjan_mark=108, scratch_buf=115`). -/
theorem kissat_congruence_inferSlots :
    (evalGateInferredSlots.contains 8 && evalGateInferredSlots.contains 17 &&
     evalGateInferredSlots.contains 115 && mergeInferredSlots.contains 102 &&
     markTrailInferredSlots.contains 12 && markTrailInferredSlots.contains 108) = true := by
  t_kernel_rfl

/-! ## 7. Axiom Audit (`<= std3`: `propext`, `Classical.choice`, `Quot.sound`) -/

#assert_std3 LeanQbe.T.GoodPair.exists_mid
#assert_std3 LeanQbe.T.relocCheckFlatAux_lockstep
#assert_std3 LeanQbe.T.Fn.relocCheck_lockstep
#assert_std3 LeanQbe.T.Fn.relocCheck_sound
#assert_std3 LeanQbe.T.Module.relocCheck_lockstep
#assert_std3 LeanQbe.T.Module.relocCheck_sound
#assert_std3 LeanQbe.T.Fn.detOutcome_reloc_goodPair
#assert_std3 LeanQbe.T.Fn.detOutcome_reloc_any_valid
#assert_std3 LeanQbe.T.Module.detOutcome_reloc_moduleOk
#assert_std3 multiFnMod_relocCheck
#assert_std3 fnHdrCall_reloc_sound
#assert_std3 fnHdrCall_detOutcome_any_valid
#assert_std3 fnOptPtrStore_reloc_sound
#assert_std3 fnHomogPtrArr_reloc_sound
#assert_std3 fnAlignCarve_reloc_sound
#assert_std3 fnPtrLoop_reloc_sound
#assert_std3 kissat_congruence_eval_gate_relocCheck
#assert_std3 kissat_congruence_eval_gate_reloc_sound

end LeanQbeTest.T.RelocDetTest
