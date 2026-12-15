/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.Mem
public import LeanQbe.T.FastInterp.Frame
public import LeanQbe.T.FastInterp.FuseLive
public import LeanQbe.T.FastInterp.MemKernel

/-!
# Generic Verified `MemBitKernel` Word-Copy & Bitwise Loop Recognizer

Standalone M1-clean specification, pure-Lean `ByteArray` execution (`ByteArray.copySlice` for
`memcpyCmpI` and zero-bounds-check `u32`/`u64` loops for `membitU64` bitwise updates and bitwise
scans), and pure symbolic loop recognizer/validator for:
- `memcpyCmpI`: `cmpI`-bounded and `jult`/`juge`-bounded `u32`/`u64` array copy loops, including
  loops that recompute invariant affine expressions (`mulI`/`subI`/`addI`, e.g. Arisca `ar_dcanon`)
  or reload invariant struct-field pointers/offsets (`ld8`/`ld8d`, e.g. Arisca `ar_install_rule`)
- `membitUpdate`: word-wise `u32`/`u64` bitwise array updates (`dst[i] := src[i] OP mask` and
  `dst[i] := srcA[i] OP srcB[i]` for `OP ∈ {and, or, xor}`)
- `membitScan`: word-wise `u32`/`u64` bitwise early-exit scans (`(arr[i] &&& mask) != 0`,
  `(arr[i] &&& mask) == 0`, `arr[i] == target`, `arr[i] != target`, e.g. Arisca `ar_apply`)

With `O(1)` runtime guards (trip-count wrap, address range bounds, `InvExpr` load disjointness,
and non-overlap for `memcpy`), falling through safely (`none`) to standard bytecode execution if
any guard fails.
-/

namespace LeanQbe.T.FastInterp

set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false

/-! ## 1. Kernel Descriptor & Invariant Expressions -/

/-- Loop-invariant 64-bit value expression resolved once at loop entry. -/
public inductive InvExpr where
  | slot (s : Slot)
  | const (c : UInt64)
  | mulI (e : InvExpr) (imm mask : UInt64)
  | subI (e : InvExpr) (imm mask : UInt64)
  | addI (e : InvExpr) (imm mask : UInt64)
  | load8 (sPtr : Slot) (disp : UInt64)
  deriving DecidableEq, Repr, Inhabited

/-- Indexed memory address using loop-invariant `InvExpr` base and optional element offset:
`addr(idx) = base + (((off + idx) &&& offMask) <<< w.shift) + disp`. -/
public structure BitAddrSpec where
  base : InvExpr
  off? : Option InvExpr := none
  off32 : Bool := false
  disp : UInt64 := 0
  deriving DecidableEq, Repr, Inhabited

/-- Word-wise bitwise binary operator (`and`, `or`, `xor`). -/
public inductive BitOp where
  | and
  | or
  | xor
  deriving DecidableEq, Repr, Inhabited

/-- Evaluate a `BitOp` on two `UInt64` words. -/
@[expose, inline] public def evalBitOp : BitOp → UInt64 → UInt64 → UInt64
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b

/-- Early-exit predicate for a word-wise bitwise scan loop. -/
public inductive BitScanPred where
  | andNz
  | andZero
  | eqVal
  | neVal
  deriving DecidableEq, Repr, Inhabited

/-- Evaluate a `BitScanPred` on loaded element `v` and invariant argument `arg`. -/
@[expose, inline] public def evalBitScanPred : BitScanPred → UInt64 → UInt64 → Bool
  | .andNz, v, arg => (v &&& arg) != 0
  | .andZero, v, arg => (v &&& arg) == 0
  | .eqVal, v, arg => v == arg
  | .neVal, v, arg => v != arg

/-- Operation performed by each iteration of a `MemBitKernel` loop. -/
public inductive MemBitOp where
  | memcpy (src : BitAddrSpec)
  | bitUnary (op : BitOp) (src : BitAddrSpec) (mask : InvExpr)
  | bitBinary (op : BitOp) (srcA srcB : BitAddrSpec)
  | bitScan (pred : BitScanPred) (arr : BitAddrSpec) (arg : InvExpr) (foundOff : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Canonical classification of `MemBitKernel` operations. -/
public inductive MemBitKind where
  | memcpy4 | memcpy8
  | membitUnary4 | membitUnary8
  | membitBinary4 | membitBinary8
  | membitScan4 | membitScan8
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Exit branch taken by `MemBitKernel`. -/
public inductive MemBitExit where
  | done
  | found
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Verified word-copy / word-wise bitwise loop descriptor for a function `fn`. -/
public structure MemBitKernelDesc where
  width : MemWidth
  op : MemBitOp
  dst? : Option BitAddrSpec := none
  sIdx : Slot
  lim : MemLim
  inclusive : Bool := false
  idx32 : Bool := false
  headerOff : Nat
  bodyOff : Nat
  exitOff : Nat
  isRotated : Bool := false
  deriving DecidableEq, Repr, Inhabited

@[expose] public section
deriving instance BEq for InvExpr, BitAddrSpec, BitOp, BitScanPred, MemBitOp, MemBitKernelDesc
end

/-- Classify a `MemBitKernelDesc` into its canonical kind. -/
@[inline] public def MemBitKernelDesc.kind (d : MemBitKernelDesc) : MemBitKind :=
  match d.width, d.op with
  | .w8, .memcpy _ => .memcpy8
  | _, .memcpy _ => .memcpy4
  | .w8, .bitUnary .. => .membitUnary8
  | _, .bitUnary .. => .membitUnary4
  | .w8, .bitBinary .. => .membitBinary8
  | _, .bitBinary .. => .membitBinary4
  | .w8, .bitScan .. => .membitScan8
  | _, .bitScan .. => .membitScan4

/-- Target exit offset for a `MemBitKernelDesc` given exit outcome. -/
@[expose, inline] public def MemBitKernelDesc.targetOff (d : MemBitKernelDesc) : MemBitExit → Nat
  | .done => d.exitOff
  | .found =>
    match d.op with
    | .bitScan _ _ _ fOff => fOff
    | _ => d.exitOff

/-- Evaluate a `BitAddrSpec` given already-resolved `base` and `off` values. -/
@[expose, inline] public def evalBitAddr (w : MemWidth) (spec : BitAddrSpec)
    (base off idx : UInt64) : UInt64 :=
  let elemIdx : UInt64 := match spec.off? with
    | none => idx
    | some _ => if spec.off32 then (off + idx) &&& 0xffffffff else off + idx
  base + (elemIdx <<< w.shift.toUInt64) + spec.disp

/-! ## 2. `InvExpr` Evaluation & Disjointness Guards -/

/-- Check that every slot referenced by `e` is `< ns` and unwritten in `written`. -/
@[expose] public def invExprInvariant (written : Array Bool) (ns : Nat) : InvExpr → Bool
  | .slot s => s.toNat < ns && !(written.getD s.toNat false)
  | .const _ => true
  | .mulI e _ _ | .subI e _ _ | .addI e _ _ => invExprInvariant written ns e
  | .load8 sPtr _ => sPtr.toNat < ns && !(written.getD sPtr.toNat false)

/-- Check that all slots referenced by `e` are live in `row`. -/
@[expose] public def invExprSlotsLive (row : Array Bool) : InvExpr → Bool
  | .slot s => row.getD s.toNat false
  | .const _ => true
  | .mulI e _ _ | .subI e _ _ | .addI e _ _ => invExprSlotsLive row e
  | .load8 sPtr _ => row.getD sPtr.toNat false

/-- Check `BitAddrSpec` invariance. -/
@[expose] public def bitAddrInvariant (written : Array Bool) (ns : Nat) (addr : BitAddrSpec) :
    Bool :=
  invExprInvariant written ns addr.base &&
    match addr.off? with
    | none => true
    | some e => invExprInvariant written ns e

/-- Check `BitAddrSpec` slot liveness. -/
@[expose] public def bitAddrSlotsLive (row : Array Bool) (addr : BitAddrSpec) : Bool :=
  invExprSlotsLive row addr.base &&
    match addr.off? with
    | none => true
    | some e => invExprSlotsLive row e

/-- Unboxed `UInt64` byte length `mem.usize.toUInt64` (equals `mem.size.toUInt64` under `hsz`). -/
@[always_inline] public def membitU64Size (mem : @& ByteArray) : UInt64 :=
  mem.usize.toUInt64

private theorem mb_usize_toNat_u64 {sz : Nat} (hsz : sz < USize.size) : sz.toUInt64.toNat = sz := by
  rw [Nat.toUInt64, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hsz USize.size_le)

public theorem membitU64Size_eq {mem : ByteArray} (hsz : mem.size < USize.size) :
    membitU64Size mem = mem.size.toUInt64 := by
  apply UInt64.toNat.inj
  have hhiu : mem.usize.toNat = mem.size := by
    rw [ByteArray.usize, USize.toNat_ofNat', Nat.mod_eq_of_lt hsz]
  rw [membitU64Size, USize.toNat_toUInt64, hhiu, mb_usize_toNat_u64 hsz]

private theorem invLoad8_bounds {mem : ByteArray} (hmem : mem.size < USize.size) {b disp : UInt64}
    (h1 : (b ≤ mem.size.toUInt64 && disp ≤ mem.size.toUInt64 - b) = true)
    (h2 : 8 ≤ mem.size.toUInt64 - (b + disp)) :
    (b + disp).toNat = b.toNat + disp.toNat ∧
    (b + disp).toUSize.toNat = (b + disp).toNat ∧
    (b + disp).toNat + 8 ≤ mem.size := by
  have hszNat := mb_usize_toNat_u64 hmem
  obtain ⟨hb, hd⟩ := (Bool.and_eq_true _ _).mp h1
  have hbL : b ≤ mem.size.toUInt64 := of_decide_eq_true hb
  have hdL : disp ≤ mem.size.toUInt64 - b := of_decide_eq_true hd
  have hbN : b.toNat ≤ mem.size := hszNat ▸ hbL
  have hsubB : (mem.size.toUInt64 - b).toNat = mem.size - b.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hbL, hszNat]
  have hdN : disp.toNat ≤ mem.size - b.toNat := hsubB ▸ hdL
  have hleSz : b.toNat + disp.toNat ≤ mem.size :=
    Nat.add_comm disp.toNat b.toNat ▸ Nat.add_le_of_le_sub hbN hdN
  have haNat : (b + disp).toNat = b.toNat + disp.toNat := by
    rw [UInt64.toNat_add,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hleSz (Nat.lt_of_lt_of_le hmem USize.size_le))]
  have haLe : b + disp ≤ mem.size.toUInt64 :=
    UInt64.le_iff_toNat_le.mpr (by rw [haNat, hszNat]; exact hleSz)
  have hsubA : (mem.size.toUInt64 - (b + disp)).toNat = mem.size - (b + disp).toNat := by
    rw [UInt64.toNat_sub_of_le _ _ haLe, hszNat]
  have h8 : 8 ≤ mem.size - (b + disp).toNat := hsubA ▸ h2
  have haFit : (b + disp).toNat + 8 ≤ mem.size :=
    Nat.add_comm 8 _ ▸ Nat.add_le_of_le_sub (haNat.symm ▸ hleSz) h8
  have haUsz : (b + disp).toUSize.toNat = (b + disp).toNat := by
    rw [UInt64.toNat_toUSize, ← USize.size_eq_two_pow,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (haNat.symm ▸ hleSz) hmem)]
  exact ⟨haNat, haUsz, haFit⟩

public theorem invLoad8_fit {mem : ByteArray} (hmem : mem.size < USize.size) {b disp : UInt64}
    (h1 : (b ≤ membitU64Size mem && disp ≤ membitU64Size mem - b) = true)
    (h2 : 8 ≤ membitU64Size mem - (b + disp)) :
    (b + disp).toUSize.toNat + 7 < mem.size := by
  rw [membitU64Size_eq hmem] at h1 h2
  have hb := invLoad8_bounds hmem h1 h2
  rw [hb.2.1]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hb.2.2

/-- Evaluate an `InvExpr` against a slot reader `getSlot` and memory `mem`.
Returns `none` iff a slot is out of bounds or a `.load8` address is out of bounds / wraps. -/
@[expose] public def evalInvExpr (getSlot : Slot → Option UInt64) (mem : ByteArray)
    (hmem : mem.size < USize.size) : InvExpr → Option UInt64
  | .slot s => getSlot s
  | .const c => some c
  | .mulI e imm mask =>
    match evalInvExpr getSlot mem hmem e with
    | none => none
    | some v => some ((v * imm) &&& mask)
  | .subI e imm mask =>
    match evalInvExpr getSlot mem hmem e with
    | none => none
    | some v => some ((v - imm) &&& mask)
  | .addI e imm mask =>
    match evalInvExpr getSlot mem hmem e with
    | none => none
    | some v => some ((v + imm) &&& mask)
  | .load8 sPtr disp =>
    match getSlot sPtr with
    | none => none
    | some b =>
      let sz := mem.size.toUInt64
      if h1 : b ≤ sz && disp ≤ sz - b then
        let addr := b + disp
        if h2 : 8 ≤ sz - addr then
          some (ld8 mem addr.toUSize
            (invLoad8_fit hmem (membitU64Size_eq hmem ▸ h1) (membitU64Size_eq hmem ▸ h2)) hmem)
        else none
      else none

/-- Strict disjointness check for every `.load8` address in `e` against
`[dstStart, dstStart + byteLen)`. Assumes `dstStart + byteLen ≤ mem.size` and every `.load8` has
`addr + 8 ≤ mem.size`. -/
@[expose] public def invExprDisjRange (getSlot : Slot → Option UInt64) (dstStart byteLen : UInt64) :
    InvExpr → Bool
  | .slot _ | .const _ => true
  | .mulI e _ _ | .subI e _ _ | .addI e _ _ => invExprDisjRange getSlot dstStart byteLen e
  | .load8 sPtr disp =>
    match getSlot sPtr with
    | none => false
    | some b =>
      let addr := b + disp
      decide (dstStart + byteLen ≤ addr) || decide (addr + 8 ≤ dstStart)

/-- Check `invExprDisjRange` on both `base` and optional `off?` of `BitAddrSpec`. -/
@[expose] public def bitAddrDisjRange (getSlot : Slot → Option UInt64) (dstStart byteLen : UInt64)
    (addr : BitAddrSpec) : Bool :=
  invExprDisjRange getSlot dstStart byteLen addr.base &&
    match addr.off? with
    | none => true
    | some e => invExprDisjRange getSlot dstStart byteLen e

/-! ## 3. Zero-Bounds-Check Pure-Lean Bitwise Update & Bitwise Scan Cores -/

/-- Pure-`USize` slot-in-bounds predicate `s.toUSize * 8 + 7 < hiSz` (`0` boxed `Nat`). -/
@[always_inline] public def membitSlotByteOkU (hiSz : USize) (s : Slot) : Bool :=
  s.toUSize * 8 + 7 < hiSz

public theorem membitSlotByteOkU_iff {hi : ByteArray} (hhi : hi.size < USize.size) (s : Slot) :
    membitSlotByteOkU hi.usize s = true ↔ s.toNat * 8 + 7 < hi.size := by
  have h16 : s.toNat < 2 ^ 16 := s.toNat_lt
  have h32 : 2 ^ 32 ≤ USize.size := USize.le_size
  have h8 : (8 : USize).toNat = 8 := by
    rw [show (8 : USize) = USize.ofNat 8 from rfl, USize.toNat_ofNat',
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) h32)]
  have h7 : (7 : USize).toNat = 7 := by
    rw [show (7 : USize) = USize.ofNat 7 from rfl, USize.toNat_ofNat',
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) h32)]
  have hmulLt : s.toNat * 8 < USize.size :=
    Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h16 (by decide)) (by decide)) h32
  have haddLt : s.toNat * 8 + 7 < USize.size :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right h16 (by decide)) 7)
      (Nat.le_trans (by decide) h32)
  have hmul : (s.toUSize * 8).toNat = s.toNat * 8 := by
    rw [USize.toNat_mul, UInt16.toNat_toUSize, h8, Nat.mod_eq_of_lt hmulLt]
  have hadd : (s.toUSize * 8 + 7).toNat = s.toNat * 8 + 7 := by
    rw [USize.toNat_add, hmul, h7, Nat.mod_eq_of_lt haddLt]
  have hhiu : hi.usize.toNat = hi.size := by
    rw [ByteArray.usize, USize.toNat_ofNat', Nat.mod_eq_of_lt hhi]
  dsimp only [membitSlotByteOkU]
  rw [decide_eq_true_iff, USize.lt_iff_toNat_lt, hadd, hhiu]

/-- Pure-`USize` `Decidable` instance for `s.toNat * 8 + 7 < hi.size` given
`hi.size < USize.size`. -/
@[always_inline] public def decMemBitSlotOk (hi : @& ByteArray) (hhi : hi.size < USize.size)
    (s : Slot) : Decidable (s.toNat * 8 + 7 < hi.size) :=
  if h : membitSlotByteOkU hi.usize s then
    isTrue ((membitSlotByteOkU_iff hhi s).mp h)
  else
    isFalse fun hs => h ((membitSlotByteOkU_iff hhi s).mpr hs)

/-- Inlined width-parameterized `ByteArray` store matching `storeWidthBA`. -/
@[always_inline] private def storeWidthU (w : MemWidth) (mem : ByteArray) (off : USize)
    (val : UInt64) (h : off.toNat + w.bytes ≤ mem.size) (hsz : mem.size < USize.size) :
    ByteArray :=
  match w with
  | .w1 => st1 mem off val (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h)
  | .w4 => st4 mem off val (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) h) hsz
  | .w8 => st8 mem off val (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) h) hsz

/-- Inlined width-parameterized `ByteArray` load matching `loadWidthBA`. -/
@[always_inline] private def loadWidthU (w : MemWidth) (mem : ByteArray) (off : USize)
    (h : off.toNat + w.bytes ≤ mem.size) (hsz : mem.size < USize.size) : UInt64 :=
  match w with
  | .w1 => ld1 mem off (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h)
  | .w4 => ld4 mem off (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) h) hsz
  | .w8 => ld8 mem off (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) h) hsz

private theorem storeWidthU_eq (w : MemWidth) (mem : ByteArray) (off : USize) (val : UInt64)
    (h : off.toNat + w.bytes ≤ mem.size) (hsz : mem.size < USize.size) :
    storeWidthU w mem off val h hsz = storeWidthBA w mem off val h hsz := by
  cases w <;> rfl

private theorem loadWidthU_eq (w : MemWidth) (mem : ByteArray) (off : USize)
    (h : off.toNat + w.bytes ≤ mem.size) (hsz : mem.size < USize.size) :
    loadWidthU w mem off h hsz = loadWidthBA w mem off h hsz := by
  cases w <;> rfl

private theorem storeWidthU_size (w : MemWidth) (mem : ByteArray) (off : USize) (val : UInt64)
    (h : off.toNat + w.bytes ≤ mem.size) (hsz : mem.size < USize.size) :
    (storeWidthU w mem off val h hsz).size = mem.size := by
  rw [storeWidthU_eq]; exact storeWidthBA_size w mem off val h hsz

private theorem bitUSize_rem_pos {rem : USize} (h0 : ¬ (rem == 0) = true) :
    0 < rem.toNat ∧ (rem - 1).toNat = rem.toNat - 1 := by
  have hnz : rem.toNat ≠ 0 := fun hz =>
    h0 (beq_iff_eq.mpr (USize.toNat.inj (hz.trans USize.toNat_zero.symm)))
  have hpos := Nat.pos_of_ne_zero hnz
  have h1 : (1 : USize).toNat = 1 := by
    rw [show (1 : USize) = USize.ofNat 1 from rfl, USize.toNat_ofNat',
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) USize.le_size)]
  exact ⟨hpos, by rw [USize.toNat_sub_of_le rem 1 (USize.le_iff_toNat_le.mpr (h1.symm ▸ hpos)), h1]⟩

private theorem bitUSize_off_add {w : MemWidth} {off step rem : USize} {sz : Nat}
    (hsz : sz < USize.size) (hstep : step.toNat = w.bytes)
    (hrem : 0 < rem.toNat) (hfit : off.toNat + rem.toNat * w.bytes ≤ sz) :
    off.toNat + w.bytes ≤ sz ∧ (off + step).toNat = off.toNat + w.bytes ∧
      (off + step).toNat + (rem.toNat - 1) * w.bytes ≤ sz := by
  have hmul : w.bytes ≤ rem.toNat * w.bytes := Nat.le_mul_of_pos_left w.bytes hrem
  have hle1 : off.toNat + w.bytes ≤ sz := Nat.le_trans (Nat.add_le_add_left hmul _) hfit
  have hadd : (off + step).toNat = off.toNat + w.bytes := by
    rw [USize.toNat_add, hstep, ← USize.size_eq_two_pow,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle1 hsz)]
  have hstepMul : w.bytes + (rem.toNat - 1) * w.bytes = rem.toNat * w.bytes := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.add_sub_of_le hmul]
  exact ⟨hle1, hadd, by rw [hadd, Nat.add_assoc, hstepMul]; exact hfit⟩

private abbrev BitCpyOk (w : MemWidth) (dstOff srcOff rem : USize) (sz : Nat) : Prop :=
  sz < USize.size ∧ dstOff.toNat + rem.toNat * w.bytes ≤ sz ∧
    srcOff.toNat + rem.toNat * w.bytes ≤ sz

private abbrev BitBinOk (w : MemWidth) (dstOff srcAOff srcBOff rem : USize) (sz : Nat) : Prop :=
  sz < USize.size ∧ dstOff.toNat + rem.toNat * w.bytes ≤ sz ∧
    srcAOff.toNat + rem.toNat * w.bytes ≤ sz ∧ srcBOff.toNat + rem.toNat * w.bytes ≤ sz

private theorem bitCpyOk_step {w : MemWidth} {dstOff srcOff step rem : USize} {mem : ByteArray}
    {val : UInt64} (hstep : step.toNat = w.bytes) (h0 : ¬ (rem == 0) = true)
    (h : BitCpyOk w dstOff srcOff rem mem.size) :
    let hrem := bitUSize_rem_pos h0
    let hd := bitUSize_off_add h.1 hstep hrem.1 h.2.1
    BitCpyOk w (dstOff + step) (srcOff + step) (rem - 1)
      (storeWidthU w mem dstOff val hd.1 h.1).size := by
  have hrem := bitUSize_rem_pos h0
  have hd := bitUSize_off_add h.1 hstep hrem.1 h.2.1
  have hs := bitUSize_off_add h.1 hstep hrem.1 h.2.2
  have hsz' := storeWidthU_size w mem dstOff val hd.1 h.1
  exact ⟨hsz'.symm ▸ h.1, hsz'.symm ▸ hrem.2.symm ▸ hd.2.2, hsz'.symm ▸ hrem.2.symm ▸ hs.2.2⟩

private theorem bitBinOk_step {w : MemWidth} {dstOff srcAOff srcBOff step rem : USize}
    {mem : ByteArray} {val : UInt64} (hstep : step.toNat = w.bytes) (h0 : ¬ (rem == 0) = true)
    (h : BitBinOk w dstOff srcAOff srcBOff rem mem.size) :
    let hrem := bitUSize_rem_pos h0
    let hd := bitUSize_off_add h.1 hstep hrem.1 h.2.1
    BitBinOk w (dstOff + step) (srcAOff + step) (srcBOff + step) (rem - 1)
      (storeWidthU w mem dstOff val hd.1 h.1).size := by
  have hrem := bitUSize_rem_pos h0
  have hd := bitUSize_off_add h.1 hstep hrem.1 h.2.1
  have ha := bitUSize_off_add h.1 hstep hrem.1 h.2.2.1
  have hb := bitUSize_off_add h.1 hstep hrem.1 h.2.2.2
  have hsz' := storeWidthU_size w mem dstOff val hd.1 h.1
  exact ⟨hsz'.symm ▸ h.1, hsz'.symm ▸ hrem.2.symm ▸ hd.2.2,
    hsz'.symm ▸ hrem.2.symm ▸ ha.2.2, hsz'.symm ▸ hrem.2.symm ▸ hb.2.2⟩

private theorem bitUSize_dec {rem : USize} (h0 : ¬ (rem == 0) = true) :
    (rem - 1).toNat < rem.toNat :=
  have h := bitUSize_rem_pos h0; h.2.symm ▸ Nat.sub_lt h.1 Nat.one_pos

private def membitCpyLoopGo (w : MemWidth) (step : USize) (hstep : step.toNat = w.bytes)
    (dstOff srcOff rem : USize) (mem : ByteArray)
    (h : BitCpyOk w dstOff srcOff rem mem.size) : ByteArray :=
  if h0 : rem == 0 then mem
  else
    have hrem := bitUSize_rem_pos h0
    have hd := bitUSize_off_add h.1 hstep hrem.1 h.2.1
    have hs := bitUSize_off_add h.1 hstep hrem.1 h.2.2
    let v := loadWidthU w mem srcOff hs.1 h.1
    let mem' := storeWidthU w mem dstOff v hd.1 h.1
    membitCpyLoopGo w step hstep (dstOff + step) (srcOff + step) (rem - 1) mem'
      (bitCpyOk_step hstep h0 h)
termination_by rem.toNat
decreasing_by exact bitUSize_dec h0

/-- Unboxed `USize` word-copy loop (`memcpy`) matching `seqMemCpyBA` with zero boxed `Nat`. -/
public def membitCpyLoopUSize (w : MemWidth) (dstOff srcOff step rem : USize)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hstep : step.toNat = w.bytes)
    (hfitD : dstOff.toNat + rem.toNat * w.bytes ≤ mem.size)
    (hfitS : srcOff.toNat + rem.toNat * w.bytes ≤ mem.size) : ByteArray :=
  membitCpyLoopGo w step hstep dstOff srcOff rem mem ⟨hsz, hfitD, hfitS⟩

private def membitUnaryGo (w : MemWidth) (op : BitOp) (mask : UInt64) (step : USize)
    (hstep : step.toNat = w.bytes) (dstOff srcOff rem : USize) (mem : ByteArray)
    (h : BitCpyOk w dstOff srcOff rem mem.size) : ByteArray :=
  if h0 : rem == 0 then mem
  else
    have hrem := bitUSize_rem_pos h0
    have hd := bitUSize_off_add h.1 hstep hrem.1 h.2.1
    have hs := bitUSize_off_add h.1 hstep hrem.1 h.2.2
    let v := loadWidthU w mem srcOff hs.1 h.1
    let mem' := storeWidthU w mem dstOff (evalBitOp op v mask) hd.1 h.1
    membitUnaryGo w op mask step hstep (dstOff + step) (srcOff + step) (rem - 1) mem'
      (bitCpyOk_step hstep h0 h)
termination_by rem.toNat
decreasing_by exact bitUSize_dec h0

/-- Unboxed `USize` word-wise unary bitwise update (`dst[k] := op (src[k]) mask`). -/
public def membitUnaryLoopUSize (w : MemWidth) (op : BitOp) (mask : UInt64)
    (dstOff srcOff step rem : USize) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hstep : step.toNat = w.bytes)
    (hfitD : dstOff.toNat + rem.toNat * w.bytes ≤ mem.size)
    (hfitS : srcOff.toNat + rem.toNat * w.bytes ≤ mem.size) : ByteArray :=
  membitUnaryGo w op mask step hstep dstOff srcOff rem mem ⟨hsz, hfitD, hfitS⟩

private def membitBinaryGo (w : MemWidth) (op : BitOp) (step : USize)
    (hstep : step.toNat = w.bytes) (dstOff srcAOff srcBOff rem : USize) (mem : ByteArray)
    (h : BitBinOk w dstOff srcAOff srcBOff rem mem.size) : ByteArray :=
  if h0 : rem == 0 then mem
  else
    have hrem := bitUSize_rem_pos h0
    have hd := bitUSize_off_add h.1 hstep hrem.1 h.2.1
    have ha := bitUSize_off_add h.1 hstep hrem.1 h.2.2.1
    have hb := bitUSize_off_add h.1 hstep hrem.1 h.2.2.2
    let vA := loadWidthU w mem srcAOff ha.1 h.1
    let vB := loadWidthU w mem srcBOff hb.1 h.1
    let mem' := storeWidthU w mem dstOff (evalBitOp op vA vB) hd.1 h.1
    membitBinaryGo w op step hstep (dstOff + step) (srcAOff + step) (srcBOff + step) (rem - 1)
      mem' (bitBinOk_step hstep h0 h)
termination_by rem.toNat
decreasing_by exact bitUSize_dec h0

/-- Unboxed `USize` word-wise binary bitwise update (`dst[k] := op (srcA[k]) (srcB[k])`). -/
public def membitBinaryLoopUSize (w : MemWidth) (op : BitOp)
    (dstOff srcAOff srcBOff step rem : USize) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hstep : step.toNat = w.bytes)
    (hfitD : dstOff.toNat + rem.toNat * w.bytes ≤ mem.size)
    (hfitA : srcAOff.toNat + rem.toNat * w.bytes ≤ mem.size)
    (hfitB : srcBOff.toNat + rem.toNat * w.bytes ≤ mem.size) : ByteArray :=
  membitBinaryGo w op step hstep dstOff srcAOff srcBOff rem mem ⟨hsz, hfitD, hfitA, hfitB⟩

/-- Unboxed `USize` early-exit scan loop returning remaining `rem` on match (`0` = not found). -/
public def membitScanLoopUSize (w : MemWidth) (pred : BitScanPred) (arg : UInt64)
    (arrOff step rem : USize) (mem : @& ByteArray) (hsz : mem.size < USize.size)
    (hstep : step.toNat = w.bytes)
    (hfit : arrOff.toNat + rem.toNat * w.bytes ≤ mem.size) : USize :=
  if h0 : rem == 0 then 0
  else
    have hrem := bitUSize_rem_pos h0
    have ha := bitUSize_off_add hsz hstep hrem.1 hfit
    let v := loadWidthU w mem arrOff ha.1 hsz
    if evalBitScanPred pred v arg then rem
    else membitScanLoopUSize w pred arg (arrOff + step) step (rem - 1) mem hsz hstep
      (hrem.2 ▸ ha.2.2)
termination_by rem.toNat
decreasing_by exact bitUSize_dec h0

public theorem memWidth_bytes_toUSize (w : MemWidth) : w.bytes.toUSize.toNat = w.bytes := by
  have hw : w.bytes < USize.size :=
    Nat.lt_of_lt_of_le (by cases w <;> decide) USize.le_size
  rw [show w.bytes.toUSize = USize.ofNat w.bytes from rfl, USize.toNat_ofNat', Nat.mod_eq_of_lt hw]

public theorem bit_off_add_bytes {w : MemWidth} {off : USize} {sz : Nat}
    (hsz : sz < USize.size) (hfit : off.toNat + w.bytes ≤ sz) :
    (off + w.bytes.toUSize).toNat = off.toNat + w.bytes := by
  rw [USize.toNat_add, memWidth_bytes_toUSize w, ← USize.size_eq_two_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hfit hsz)]

public theorem bit_rem_lt_usize {w : MemWidth} {off rem sz : Nat}
    (hsz : sz < USize.size) (hfit : off + rem * w.bytes ≤ sz) :
    rem < USize.size ∧ rem.toUSize.toNat = rem := by
  have hwb : 1 ≤ w.bytes := by cases w <;> decide
  have hlt : rem < USize.size :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_right rem hwb)
      (Nat.le_trans (Nat.le_add_left _ off) hfit)) hsz
  exact ⟨hlt, by
    rw [show rem.toUSize = USize.ofNat rem from rfl, USize.toNat_ofNat', Nat.mod_eq_of_lt hlt]⟩

private theorem bit_usize_eq0 {rem : USize} (h : rem.toNat = 0) : (rem == 0) = true :=
  beq_iff_eq.mpr (USize.toNat.inj (h.trans USize.toNat_zero.symm))

private theorem bit_usize_ne0 {rem : USize} {k : Nat} (h : rem.toNat = k + 1) :
    ¬ (rem == 0) = true := fun h0 => by
  have hz := (congrArg USize.toNat (beq_iff_eq.mp h0)).trans USize.toNat_zero
  rw [h] at hz; exact Nat.succ_ne_zero k hz

private theorem membitUnaryGo_size (w : MemWidth) (op : BitOp) (mask : UInt64) (step : USize)
    (hstep : step.toNat = w.bytes) :
    ∀ (n : Nat) (dstOff srcOff rem : USize) (mem : ByteArray)
      (h : BitCpyOk w dstOff srcOff rem mem.size), rem.toNat = n →
      (membitUnaryGo w op mask step hstep dstOff srcOff rem mem h).size = mem.size
  | 0, _, _, _, _, _, hn => by unfold membitUnaryGo; rw [dite_eq_left (bit_usize_eq0 hn)]
  | k + 1, _, _, _, _, _, hn => by
    have h0 := bit_usize_ne0 hn; unfold membitUnaryGo; rw [dite_eq_right h0]
    exact (membitUnaryGo_size w op mask step hstep k _ _ _ _ _
      (by rw [(bitUSize_rem_pos h0).2, hn]; rfl)).trans (storeWidthU_size ..)

private theorem membitBinaryGo_size (w : MemWidth) (op : BitOp) (step : USize)
    (hstep : step.toNat = w.bytes) :
    ∀ (n : Nat) (dstOff srcAOff srcBOff rem : USize) (mem : ByteArray)
      (h : BitBinOk w dstOff srcAOff srcBOff rem mem.size), rem.toNat = n →
      (membitBinaryGo w op step hstep dstOff srcAOff srcBOff rem mem h).size = mem.size
  | 0, _, _, _, _, _, _, hn => by unfold membitBinaryGo; rw [dite_eq_left (bit_usize_eq0 hn)]
  | k + 1, _, _, _, _, _, _, hn => by
    have h0 := bit_usize_ne0 hn; unfold membitBinaryGo; rw [dite_eq_right h0]
    exact (membitBinaryGo_size w op step hstep k _ _ _ _ _ _
      (by rw [(bitUSize_rem_pos h0).2, hn]; rfl)).trans (storeWidthU_size ..)

private theorem membitScanLoopUSize_le_aux (w : MemWidth) (pred : BitScanPred) (arg : UInt64)
    (step : USize) (mem : ByteArray) (hsz : mem.size < USize.size) (hstep : step.toNat = w.bytes) :
    ∀ (n : Nat) (arrOff rem : USize) (hfit : arrOff.toNat + rem.toNat * w.bytes ≤ mem.size),
      rem.toNat = n →
      (membitScanLoopUSize w pred arg arrOff step rem mem hsz hstep hfit).toNat ≤ rem.toNat
  | 0, _, _, _, hn => by
    unfold membitScanLoopUSize; rw [dite_eq_left (bit_usize_eq0 hn)]; exact Nat.zero_le _
  | k + 1, arrOff, rem, hfit, hn => by
    have h0 := bit_usize_ne0 hn; unfold membitScanLoopUSize; rw [dite_eq_right h0]
    have hrem := bitUSize_rem_pos h0; have ha := bitUSize_off_add hsz hstep hrem.1 hfit
    by_cases hp : evalBitScanPred pred (loadWidthU w mem arrOff ha.1 hsz) arg = true
    · rw [ite_eq_left hp]; exact Nat.le_refl _
    · rw [ite_eq_right hp]
      exact Nat.le_trans
        (membitScanLoopUSize_le_aux w pred arg step mem hsz hstep k _ _ _ (by rw [hrem.2, hn]; rfl))
        (hrem.2 ▸ Nat.sub_le _ _)

public theorem membitCpyLoopUSize_eq_seq (w : MemWidth) (remN : Nat)
    (dstOff srcOff step rem : USize)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hstep : step.toNat = w.bytes)
    (hremEq : rem.toNat = remN)
    (hfitD : dstOff.toNat + rem.toNat * w.bytes ≤ mem.size)
    (hfitS : srcOff.toNat + rem.toNat * w.bytes ≤ mem.size) :
    membitCpyLoopUSize w dstOff srcOff step rem mem hsz hstep hfitD hfitS =
      seqMemCpyBA w dstOff.toNat srcOff.toNat remN mem hsz
        (hremEq ▸ hfitD) (hremEq ▸ hfitS) := by
  induction remN generalizing dstOff srcOff rem mem with
  | zero =>
    unfold membitCpyLoopUSize membitCpyLoopGo; rw [dite_eq_left (bit_usize_eq0 hremEq)]; rfl
  | succ k ih =>
    have h0 := bit_usize_ne0 hremEq
    unfold membitCpyLoopUSize membitCpyLoopGo; rw [dite_eq_right h0]
    dsimp only [seqMemCpyBA]
    have hrem := bitUSize_rem_pos h0; have hd := bitUSize_off_add hsz hstep hrem.1 hfitD
    have hs := bitUSize_off_add hsz hstep hrem.1 hfitS
    have hsubEq : (rem - 1).toNat = k := by rw [hrem.2, hremEq]; rfl
    have hmem1Sz := storeWidthU_size w mem dstOff (loadWidthU w mem srcOff hs.1 hsz) hd.1 hsz
    have hrec := ih (dstOff + step) (srcOff + step) (rem - 1) _ (hmem1Sz.symm ▸ hsz) hsubEq
      (hmem1Sz.symm ▸ hrem.2.symm ▸ hd.2.2) (hmem1Sz.symm ▸ hrem.2.symm ▸ hs.2.2)
    unfold membitCpyLoopUSize at hrec; rw [hrec]
    congr 1
    · exact hd.2.1
    · exact hs.2.1
    · simp only [USize.ofNat_toNat, loadWidthU_eq, storeWidthU_eq]

public theorem membitScanLoopUSize_le (w : MemWidth) (pred : BitScanPred) (arg : UInt64)
    (arrOff step rem : USize) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hstep : step.toNat = w.bytes) (hfit : arrOff.toNat + rem.toNat * w.bytes ≤ mem.size) :
    (membitScanLoopUSize w pred arg arrOff step rem mem hsz hstep hfit).toNat ≤ rem.toNat :=
  membitScanLoopUSize_le_aux w pred arg step mem hsz hstep rem.toNat arrOff rem hfit rfl

private theorem bit_fit_head {w : MemWidth} {off rem' sz : Nat}
    (h : off + (rem' + 1) * w.bytes ≤ sz) : off + w.bytes ≤ sz :=
  Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left w.bytes (Nat.succ_pos _)) _) h

private theorem bit_fit_tail {w : MemWidth} {off : USize} {rem' sz sz' : Nat}
    (hfit : off.toNat + (rem' + 1) * w.bytes ≤ sz)
    (hadd : (off + w.bytes.toUSize).toNat = off.toNat + w.bytes) (hsz' : sz' = sz) :
    (off + w.bytes.toUSize).toNat + rem' * w.bytes ≤ sz' := by
  rw [hadd, hsz', Nat.add_assoc, Nat.add_comm w.bytes, ← Nat.succ_mul]; exact hfit

private theorem bit_succ_usize_props {w : MemWidth} {off rem' sz : Nat} (hsz : sz < USize.size)
    (hfit : off + (rem' + 1) * w.bytes ≤ sz) :
    off + w.bytes + rem' * w.bytes ≤ sz ∧
    ¬ ((rem' + 1).toUSize == 0) = true ∧
    (rem' + 1).toUSize - 1 = rem'.toUSize := by
  have hfitR : off + w.bytes + rem' * w.bytes ≤ sz := by
    rw [Nat.add_assoc, Nat.add_comm w.bytes, ← Nat.succ_mul]; exact hfit
  have hrem := bit_rem_lt_usize hsz hfit
  have h0 := bit_usize_ne0 hrem.2
  have hremP := bitUSize_rem_pos h0
  have hrem' := bit_rem_lt_usize (w := w) (off := off + w.bytes) (rem := rem') hsz hfitR
  exact ⟨hfitR, h0, USize.toNat.inj (by rw [hremP.2, hrem.2, hrem'.2]; rfl)⟩

private theorem bit_zero_usize_beq : ((0 : Nat).toUSize == 0) = true :=
  bit_usize_eq0 (by
    rw [show (0 : Nat).toUSize = USize.ofNat 0 from rfl, USize.toNat_ofNat', Nat.zero_mod])

/-- Zero-bounds-check tail-recursive word-wise unary bitwise update:
`dst[k] := evalBitOp op (src[k]) mask` for `k = 0 .. rem-1`. -/
@[expose, always_inline]
public def membitUnaryLoopCore (w : MemWidth) (op : BitOp) (mask : UInt64)
    (dstOff srcOff : USize) (rem : Nat) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstOff.toNat + rem * w.bytes ≤ mem.size)
    (hfitS : srcOff.toNat + rem * w.bytes ≤ mem.size) : ByteArray :=
  have hrem := bit_rem_lt_usize hsz hfitD
  membitUnaryLoopUSize w op mask dstOff srcOff w.bytes.toUSize rem.toUSize mem hsz
    (memWidth_bytes_toUSize w) (hrem.2.symm ▸ hfitD) (hrem.2.symm ▸ hfitS)

public theorem membitUnaryLoopCore_zero (w : MemWidth) (op : BitOp) (mask : UInt64)
    (dstOff srcOff : USize) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstOff.toNat + 0 * w.bytes ≤ mem.size)
    (hfitS : srcOff.toNat + 0 * w.bytes ≤ mem.size) :
    membitUnaryLoopCore w op mask dstOff srcOff 0 mem hsz hfitD hfitS = mem := by
  unfold membitUnaryLoopCore membitUnaryLoopUSize membitUnaryGo
  rw [dite_eq_left bit_zero_usize_beq]

public theorem membitUnaryLoopCore_succ (w : MemWidth) (op : BitOp) (mask : UInt64)
    (dstOff srcOff : USize) (rem' : Nat) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstOff.toNat + (rem' + 1) * w.bytes ≤ mem.size)
    (hfitS : srcOff.toNat + (rem' + 1) * w.bytes ≤ mem.size) :
    membitUnaryLoopCore w op mask dstOff srcOff (rem' + 1) mem hsz hfitD hfitS =
      have hmul : (rem' + 1) * w.bytes = rem' * w.bytes + w.bytes := Nat.succ_mul rem' w.bytes
      let v := loadWidthBA w mem srcOff
        (Nat.le_trans
          (Nat.add_le_add_left (Nat.le_mul_of_pos_left w.bytes (Nat.succ_pos _)) _) hfitS) hsz
      let mem' := storeWidthBA w mem dstOff (evalBitOp op v mask)
        (Nat.le_trans
          (Nat.add_le_add_left (Nat.le_mul_of_pos_left w.bytes (Nat.succ_pos _)) _) hfitD) hsz
      have hmem' : mem'.size = mem.size := storeWidthBA_size w mem dstOff _
        (Nat.le_trans
          (Nat.add_le_add_left (Nat.le_mul_of_pos_left w.bytes (Nat.succ_pos _)) _) hfitD) hsz
      let step := w.bytes.toUSize
      have haddD : (dstOff + step).toNat = dstOff.toNat + w.bytes :=
        bit_off_add_bytes hsz
          (Nat.le_trans
            (Nat.add_le_add_left (Nat.le_mul_of_pos_left w.bytes (Nat.succ_pos _)) _) hfitD)
      have haddS : (srcOff + step).toNat = srcOff.toNat + w.bytes :=
        bit_off_add_bytes hsz
          (Nat.le_trans
            (Nat.add_le_add_left (Nat.le_mul_of_pos_left w.bytes (Nat.succ_pos _)) _) hfitS)
      membitUnaryLoopCore w op mask (dstOff + step) (srcOff + step) rem' mem' (hmem' ▸ hsz)
        (by rw [haddD, hmem', Nat.add_assoc, Nat.add_comm w.bytes, ← hmul]; exact hfitD)
        (by rw [haddS, hmem', Nat.add_assoc, Nat.add_comm w.bytes, ← hmul]; exact hfitS) := by
  obtain ⟨_, h0, hsubU⟩ := bit_succ_usize_props hsz hfitD
  conv => lhs; unfold membitUnaryLoopCore membitUnaryLoopUSize membitUnaryGo
  rw [dite_eq_right h0]
  conv => rhs; unfold membitUnaryLoopCore membitUnaryLoopUSize
  simp only [hsubU, loadWidthU_eq, storeWidthU_eq]

/-- Zero-bounds-check tail-recursive word-wise binary bitwise update:
`dst[k] := evalBitOp op (srcA[k]) (srcB[k])` for `k = 0 .. rem-1`. -/
@[expose, always_inline]
public def membitBinaryLoopCore (w : MemWidth) (op : BitOp)
    (dstOff srcAOff srcBOff : USize) (rem : Nat) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstOff.toNat + rem * w.bytes ≤ mem.size)
    (hfitA : srcAOff.toNat + rem * w.bytes ≤ mem.size)
    (hfitB : srcBOff.toNat + rem * w.bytes ≤ mem.size) : ByteArray :=
  have hrem := bit_rem_lt_usize hsz hfitD
  membitBinaryLoopUSize w op dstOff srcAOff srcBOff w.bytes.toUSize rem.toUSize mem hsz
    (memWidth_bytes_toUSize w)
    (hrem.2.symm ▸ hfitD) (hrem.2.symm ▸ hfitA) (hrem.2.symm ▸ hfitB)

public theorem membitBinaryLoopCore_zero (w : MemWidth) (op : BitOp)
    (dstOff srcAOff srcBOff : USize) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstOff.toNat + 0 * w.bytes ≤ mem.size)
    (hfitA : srcAOff.toNat + 0 * w.bytes ≤ mem.size)
    (hfitB : srcBOff.toNat + 0 * w.bytes ≤ mem.size) :
    membitBinaryLoopCore w op dstOff srcAOff srcBOff 0 mem hsz hfitD hfitA hfitB = mem := by
  unfold membitBinaryLoopCore membitBinaryLoopUSize membitBinaryGo
  rw [dite_eq_left bit_zero_usize_beq]

public theorem membitBinaryLoopCore_succ (w : MemWidth) (op : BitOp)
    (dstOff srcAOff srcBOff : USize) (rem' : Nat) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstOff.toNat + (rem' + 1) * w.bytes ≤ mem.size)
    (hfitA : srcAOff.toNat + (rem' + 1) * w.bytes ≤ mem.size)
    (hfitB : srcBOff.toNat + (rem' + 1) * w.bytes ≤ mem.size) :
    membitBinaryLoopCore w op dstOff srcAOff srcBOff (rem' + 1) mem hsz hfitD hfitA hfitB =
      have hmul : (rem' + 1) * w.bytes = rem' * w.bytes + w.bytes := Nat.succ_mul rem' w.bytes
      let vA := loadWidthBA w mem srcAOff
        (Nat.le_trans
          (Nat.add_le_add_left (Nat.le_mul_of_pos_left w.bytes (Nat.succ_pos _)) _) hfitA) hsz
      let vB := loadWidthBA w mem srcBOff
        (Nat.le_trans
          (Nat.add_le_add_left (Nat.le_mul_of_pos_left w.bytes (Nat.succ_pos _)) _) hfitB) hsz
      let mem' := storeWidthBA w mem dstOff (evalBitOp op vA vB)
        (Nat.le_trans
          (Nat.add_le_add_left (Nat.le_mul_of_pos_left w.bytes (Nat.succ_pos _)) _) hfitD) hsz
      have hmem' : mem'.size = mem.size := storeWidthBA_size w mem dstOff _
        (Nat.le_trans
          (Nat.add_le_add_left (Nat.le_mul_of_pos_left w.bytes (Nat.succ_pos _)) _) hfitD) hsz
      let step := w.bytes.toUSize
      have haddD : (dstOff + step).toNat = dstOff.toNat + w.bytes :=
        bit_off_add_bytes hsz
          (Nat.le_trans
            (Nat.add_le_add_left (Nat.le_mul_of_pos_left w.bytes (Nat.succ_pos _)) _) hfitD)
      have haddA : (srcAOff + step).toNat = srcAOff.toNat + w.bytes :=
        bit_off_add_bytes hsz
          (Nat.le_trans
            (Nat.add_le_add_left (Nat.le_mul_of_pos_left w.bytes (Nat.succ_pos _)) _) hfitA)
      have haddB : (srcBOff + step).toNat = srcBOff.toNat + w.bytes :=
        bit_off_add_bytes hsz
          (Nat.le_trans
            (Nat.add_le_add_left (Nat.le_mul_of_pos_left w.bytes (Nat.succ_pos _)) _) hfitB)
      membitBinaryLoopCore w op (dstOff + step) (srcAOff + step) (srcBOff + step) rem' mem'
        (hmem' ▸ hsz)
        (by rw [haddD, hmem', Nat.add_assoc, Nat.add_comm w.bytes, ← hmul]; exact hfitD)
        (by rw [haddA, hmem', Nat.add_assoc, Nat.add_comm w.bytes, ← hmul]; exact hfitA)
        (by rw [haddB, hmem', Nat.add_assoc, Nat.add_comm w.bytes, ← hmul]; exact hfitB) := by
  obtain ⟨_, h0, hsubU⟩ := bit_succ_usize_props hsz hfitD
  conv => lhs; unfold membitBinaryLoopCore membitBinaryLoopUSize membitBinaryGo
  rw [dite_eq_right h0]
  conv => rhs; unfold membitBinaryLoopCore membitBinaryLoopUSize
  simp only [hsubU, loadWidthU_eq, storeWidthU_eq]

/-- Zero-bounds-check tail-recursive word-wise bitwise scan:
returns `some k` for the smallest `0 ≤ k < rem` where `evalBitScanPred pred arr[k] arg = true`,
or `none` if no element matches. -/
@[expose, always_inline]
public def membitScanLoopCore (w : MemWidth) (pred : BitScanPred) (arg : UInt64)
    (arrOff : USize) (done rem : Nat) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfit : arrOff.toNat + rem * w.bytes ≤ mem.size) : Option Nat :=
  have hrem := bit_rem_lt_usize hsz hfit
  let left := membitScanLoopUSize w pred arg arrOff w.bytes.toUSize rem.toUSize mem hsz
    (memWidth_bytes_toUSize w) (hrem.2.symm ▸ hfit)
  if left == 0 then none else some (done + (rem - left.toNat))

public theorem membitScanLoopCore_zero (w : MemWidth) (pred : BitScanPred) (arg : UInt64)
    (arrOff : USize) (done : Nat) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfit : arrOff.toNat + 0 * w.bytes ≤ mem.size) :
    membitScanLoopCore w pred arg arrOff done 0 mem hsz hfit = none := by
  unfold membitScanLoopCore membitScanLoopUSize; dsimp only
  rw [dite_eq_left bit_zero_usize_beq]; rfl

public theorem membitScanLoopCore_succ (w : MemWidth) (pred : BitScanPred) (arg : UInt64)
    (arrOff : USize) (done rem' : Nat) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfit : arrOff.toNat + (rem' + 1) * w.bytes ≤ mem.size) :
    membitScanLoopCore w pred arg arrOff done (rem' + 1) mem hsz hfit =
      have hmul : (rem' + 1) * w.bytes = rem' * w.bytes + w.bytes := Nat.succ_mul rem' w.bytes
      let v := loadWidthBA w mem arrOff
        (Nat.le_trans
          (Nat.add_le_add_left (Nat.le_mul_of_pos_left w.bytes (Nat.succ_pos _)) _) hfit) hsz
      if evalBitScanPred pred v arg then
        some done
      else
        let step := w.bytes.toUSize
        have haddA : (arrOff + step).toNat = arrOff.toNat + w.bytes :=
          bit_off_add_bytes hsz
            (Nat.le_trans
              (Nat.add_le_add_left (Nat.le_mul_of_pos_left w.bytes (Nat.succ_pos _)) _) hfit)
        membitScanLoopCore w pred arg (arrOff + step) (done + 1) rem' mem hsz
          (by rw [haddA, Nat.add_assoc, Nat.add_comm w.bytes, ← hmul]; exact hfit) := by
  obtain ⟨hfitAr, h0, hsubU⟩ := bit_succ_usize_props hsz hfit
  have hrem := bit_rem_lt_usize hsz hfit
  have hle1 := bit_fit_head hfit
  have haddA := bit_off_add_bytes hsz hle1
  have hfitNext := bit_fit_tail hfit haddA rfl
  have hrem'' := bit_rem_lt_usize hsz hfitNext
  conv => lhs; unfold membitScanLoopCore membitScanLoopUSize
  dsimp only; rw [dite_eq_right h0]; simp only [loadWidthU_eq]
  by_cases hp : evalBitScanPred pred (loadWidthBA w mem arrOff hle1 hsz) arg = true
  · rw [ite_eq_left hp, ite_eq_left hp, ite_eq_right h0, hrem.2, Nat.sub_self, Nat.add_zero]
  · rw [ite_eq_right hp, ite_eq_right hp]
    conv => rhs; unfold membitScanLoopCore
    simp only [hsubU]
    have hle := Nat.le_trans
      (membitScanLoopUSize_le w pred arg (arrOff + w.bytes.toUSize) w.bytes.toUSize
        rem'.toUSize mem hsz (memWidth_bytes_toUSize w) (hrem''.2.symm ▸ hfitNext))
      (Nat.le_of_eq hrem''.2)
    generalize membitScanLoopUSize w pred arg (arrOff + w.bytes.toUSize) w.bytes.toUSize
      rem'.toUSize mem hsz (memWidth_bytes_toUSize w) (hrem''.2.symm ▸ hfitNext) = left at hle ⊢
    by_cases hl0 : (left == 0) = true
    · rw [ite_eq_left hl0, ite_eq_left hl0]
    · rw [ite_eq_right hl0, ite_eq_right hl0]
      have hsub1 : rem' + 1 - left.toNat = (rem' - left.toNat) + 1 := Nat.sub_add_comm hle
      rw [hsub1, ← Nat.add_assoc, Nat.add_right_comm]

/-! ## 4. Concrete Flat-`ByteArray` & Abstract-Frame Execution -/

/-- Zero-allocation CPS `computeTripCount?`. -/
@[expose, always_inline] public def withComputeTripCount {α : Type} (i0 limVal : UInt64)
    (inclusive idx32 isRotated : Bool) (onFail : Unit → α) (onOk : UInt64 → UInt64 → α) : α :=
  let finish : UInt64 → α := fun effLim =>
    if isRotated then
      let canInc := if idx32 then i0 < 0xffffffff else i0 < 0xffffffffffffffff
      if canInc then
        let i1 := i0 + 1
        if i1 < effLim then onOk (effLim - i0) effLim else onOk 1 i1
      else onFail ()
    else
      if i0 < effLim then onOk (effLim - i0) effLim else onOk 0 i0
  if idx32 then
    if inclusive then
      if limVal < 0xffffffff then finish (limVal + 1) else onFail ()
    else
      if limVal ≤ 0xffffffff then finish limVal else onFail ()
  else
    if inclusive then
      if limVal < 0xffffffffffffffff then finish (limVal + 1) else onFail ()
    else finish limVal

/-- Zero-allocation CPS `checkAddrRangeU64` passing proof witness to avoid redundant checks. -/
@[expose, always_inline] public def withCheckAddrRangeU64 {α : Type} (sz : UInt64) (w : MemWidth)
    (idx0 nU64 base off disp : UInt64) (hasOff off32 : Bool) (onFail : Unit → α)
    (onOk : (start : UInt64) →
      checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = some start → α) : α :=
  let checkBase : (e0 eEnd : UInt64) →
      (if hasOff then
        if off ≤ 0xffffffffffffffff - idx0 then
          let e0 := off + idx0
          if nU64 ≤ 0xffffffffffffffff - e0 then
            let eEnd := e0 + nU64
            if !off32 || eEnd ≤ 0x100000000 then some (e0, eEnd) else none
          else none
        else none
      else if nU64 ≤ 0xffffffffffffffff - idx0 then some (idx0, idx0 + nU64) else none) =
        some (e0, eEnd) → α := fun e0 eEnd he0 =>
    if h1 : base ≤ sz && disp ≤ sz - base then
      let baseDisp := base + disp
      let rem := sz - baseDisp
      if h2 : eEnd ≤ (rem >>> w.shift.toUInt64) then
        onOk (baseDisp + (e0 <<< w.shift.toUInt64)) (by
          dsimp only [baseDisp, rem] at h2 ⊢
          unfold checkAddrRangeU64; dsimp only; rw [he0]; dsimp only
          simp only [h1, h2, ↓reduceIte])
      else onFail ()
    else onFail ()
  if hhas : hasOff then
    if hle1 : off ≤ 0xffffffffffffffff - idx0 then
      let e0 := off + idx0
      if hle2 : nU64 ≤ 0xffffffffffffffff - e0 then
        let eEnd := e0 + nU64
        if hoff32 : !off32 || eEnd ≤ 0x100000000 then
          checkBase e0 eEnd (by
            dsimp only [e0, eEnd] at hle2 hoff32 ⊢
            simp only [hhas, hle1, hle2, hoff32, ↓reduceIte])
        else onFail ()
      else onFail ()
    else onFail ()
  else
    if hle2 : nU64 ≤ 0xffffffffffffffff - idx0 then
      checkBase idx0 (idx0 + nU64) (by
        simp only [eq_false hhas, hle2, ↓reduceIte])
    else onFail ()

/-- Zero-alloc unboxed validity checker for `InvExpr` over flat `hi`/`mem`. -/
@[expose, specialize] public def evalInvExprOkHi (hi mem : @& ByteArray)
    (hhi : hi.size < USize.size) (hsz : mem.size < USize.size) : InvExpr → Bool
  | .slot s => membitSlotByteOkU hi.usize s
  | .const _ => true
  | .mulI e _ _ | .subI e _ _ | .addI e _ _ => evalInvExprOkHi hi mem hhi hsz e
  | .load8 sPtr disp =>
    if hs : membitSlotByteOkU hi.usize sPtr then
      let b := Frame.get hi sPtr ((membitSlotByteOkU_iff hhi sPtr).mp hs) hhi
      let sz := membitU64Size mem
      if b ≤ sz && disp ≤ sz - b then 8 ≤ sz - (b + disp) else false
    else false

/-- Zero-alloc unboxed `UInt64` value evaluator for `InvExpr` (valid when `evalInvExprOkHi`). -/
@[expose, specialize] public def evalInvExprValHi (hi mem : @& ByteArray)
    (hhi : hi.size < USize.size) (hsz : mem.size < USize.size) : InvExpr → UInt64
  | .slot s =>
    if hs : membitSlotByteOkU hi.usize s then
      Frame.get hi s ((membitSlotByteOkU_iff hhi s).mp hs) hhi
    else 0
  | .const c => c
  | .mulI e imm mask => (evalInvExprValHi hi mem hhi hsz e * imm) &&& mask
  | .subI e imm mask => (evalInvExprValHi hi mem hhi hsz e - imm) &&& mask
  | .addI e imm mask => (evalInvExprValHi hi mem hhi hsz e + imm) &&& mask
  | .load8 sPtr disp =>
    if hs : membitSlotByteOkU hi.usize sPtr then
      let b := Frame.get hi sPtr ((membitSlotByteOkU_iff hhi sPtr).mp hs) hhi
      let sz := membitU64Size mem
      if h1 : b ≤ sz && disp ≤ sz - b then
        let addr := b + disp
        if h2 : 8 ≤ sz - addr then
          ld8 mem addr.toUSize (invLoad8_fit hsz h1 h2) hsz
        else 0
      else 0
    else 0

/-- Zero-alloc CPS evaluator for `InvExpr` over flat `hi`/`mem`. -/
@[expose, always_inline] public def withEvalInvExprHi {α : Type} (hi mem : @& ByteArray)
    (hhi : hi.size < USize.size) (hsz : mem.size < USize.size) (e : InvExpr)
    (onNone : Unit → α) (onSome : UInt64 → α) : α :=
  match e with
  | .const c => onSome c
  | .slot s =>
    if hs : membitSlotByteOkU hi.usize s then
      onSome (Frame.get hi s ((membitSlotByteOkU_iff hhi s).mp hs) hhi)
    else onNone ()
  | .load8 sPtr disp =>
    if hs : membitSlotByteOkU hi.usize sPtr then
      let b := Frame.get hi sPtr ((membitSlotByteOkU_iff hhi sPtr).mp hs) hhi
      let sz := membitU64Size mem
      if h1 : b ≤ sz && disp ≤ sz - b then
        let addr := b + disp
        if h2 : 8 ≤ sz - addr then
          onSome (ld8 mem addr.toUSize (invLoad8_fit hsz h1 h2) hsz)
        else onNone ()
      else onNone ()
    else onNone ()
  | _ =>
    if evalInvExprOkHi hi mem hhi hsz e then onSome (evalInvExprValHi hi mem hhi hsz e)
    else onNone ()

/-- Zero-closure `invExprDisjRange` specialized on flat `ByteArray` `hi`. -/
@[expose, specialize] public def invExprDisjHi (hi : @& ByteArray) (hhi : hi.size < USize.size)
    (dstStart byteLen : UInt64) : InvExpr → Bool
  | .slot _ | .const _ => true
  | .mulI e _ _ | .subI e _ _ | .addI e _ _ => invExprDisjHi hi hhi dstStart byteLen e
  | .load8 sPtr disp =>
    if hs : membitSlotByteOkU hi.usize sPtr then
      let addr := Frame.get hi sPtr ((membitSlotByteOkU_iff hhi sPtr).mp hs) hhi + disp
      decide (dstStart + byteLen ≤ addr) || decide (addr + 8 ≤ dstStart)
    else false

/-- Zero-closure `bitAddrDisjRange` specialized on flat `ByteArray` `hi`. -/
@[expose, always_inline] public def bitAddrDisjHi (hi : @& ByteArray) (hhi : hi.size < USize.size)
    (dstStart byteLen : UInt64) (addr : BitAddrSpec) : Bool :=
  invExprDisjHi hi hhi dstStart byteLen addr.base &&
    match addr.off? with
    | none => true
    | some e => invExprDisjHi hi hhi dstStart byteLen e

/-- Resolve `(baseVal, offVal)` of a `BitAddrSpec` using `evalInvExpr`. -/
@[expose] public def evalBitAddrSpec? (getSlot : Slot → Option UInt64) (mem : @& ByteArray)
    (hmem : mem.size < USize.size) (spec : BitAddrSpec) : Option (UInt64 × UInt64) :=
  match evalInvExpr getSlot mem hmem spec.base with
  | none => none
  | some b =>
    match spec.off? with
    | none => some (b, 0)
    | some eOff =>
      match evalInvExpr getSlot mem hmem eOff with
      | none => none
      | some o => some (b, o)

/-- Zero-alloc CPS `BitAddrSpec` resolver over flat `hi`/`mem`. -/
@[expose, always_inline] public def withBitAddrSpecHi {α : Type} (hi mem : @& ByteArray)
    (hhi : hi.size < USize.size) (hsz : mem.size < USize.size) (spec : BitAddrSpec)
    (onNone : Unit → α) (onSome : UInt64 → UInt64 → α) : α :=
  withEvalInvExprHi hi mem hhi hsz spec.base onNone fun b =>
    match spec.off? with
    | none => onSome b 0
    | some eOff => withEvalInvExprHi hi mem hhi hsz eOff onNone fun o => onSome b o

public theorem bit_start_toUSize {w : MemWidth} {mem : ByteArray} {s n : UInt64}
    (hsz : mem.size < USize.size) (hfit : s.toNat + n.toNat * w.bytes ≤ mem.size) :
    s.toUSize.toNat = s.toNat := by
  rw [UInt64.toNat_toUSize, ← USize.size_eq_two_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hfit) hsz)]

public theorem checkAddrRangeU64_fitU {mem : ByteArray} {w : MemWidth}
    {idx0 nU64 base off disp startAddr : UInt64} {hasOff off32 : Bool}
    (hsz : mem.size < USize.size)
    (hok : checkAddrRangeU64 (membitU64Size mem) w idx0 nU64 base off disp hasOff off32 =
      some startAddr) :
    startAddr.toNat + nU64.toNat * w.bytes ≤ mem.size :=
  checkAddrRangeU64_fit hsz (membitU64Size_eq hsz ▸ hok)

/-- Generic execution engine parameterized by slot reader `getSlot` (shared by `execMemBitKernelHi`
and `execMemBitKernelFrame`). Returns `some (exit, idxFinal, mem')` on guard success, or `none`
for safe fallthrough to bytecode. -/
@[expose, inline] public def runMemBitCore (desc : MemBitKernelDesc)
    (getSlot : Slot → Option UInt64) (mem : ByteArray) : Option (MemBitExit × UInt64 × ByteArray) :=
  if hmem : mem.size < USize.size then
    let onIdxLim : UInt64 → UInt64 → Option (MemBitExit × UInt64 × ByteArray) :=
      fun i0 limVal =>
        withComputeTripCount i0 limVal desc.inclusive desc.idx32 desc.isRotated (fun _ => none)
          fun nU64 iEnd =>
            if nU64 == 0 then
              some (.done, i0, mem)
            else
              let byteLen : UInt64 := nU64 <<< desc.width.shift.toUInt64
              let stepU : USize := desc.width.bytes.toUSize
              match desc.op with
              | .bitScan pred arr arg _ =>
                match evalBitAddrSpec? getSlot mem hmem arr, evalInvExpr getSlot mem hmem arg with
                | some (arrBase, arrOff), some argVal =>
                  withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 arrBase arrOff
                      arr.disp arr.off?.isSome arr.off32 (fun _ => none) fun arrStart harr =>
                    have hfitA : arrStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                      checkAddrRangeU64_fitU hmem harr
                    have hremU := bit_rem_lt_usize hmem hfitA
                    have hUszA := bit_start_toUSize hmem hfitA
                    let left := membitScanLoopUSize desc.width pred argVal arrStart.toUSize stepU
                      nU64.toUSize mem hmem (memWidth_bytes_toUSize _) (hUszA ▸ hremU.2 ▸ hfitA)
                    if left == 0 then some (.done, iEnd, mem)
                    else some (.found, i0 + (nU64 - left.toUInt64), mem)
                | _, _ => none
              | .memcpy src =>
                match desc.dst? with
                | none => none
                | some dst =>
                  match evalBitAddrSpec? getSlot mem hmem dst,
                        evalBitAddrSpec? getSlot mem hmem src with
                  | some (dstBase, dstOff), some (srcBase, srcOff) =>
                    withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 dstBase dstOff
                        dst.disp dst.off?.isSome dst.off32 (fun _ => none) fun dstStart hdst =>
                      withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 srcBase srcOff
                          src.disp src.off?.isSome src.off32 (fun _ => none) fun srcStart hsrc =>
                        if checkNoOverlapU64 dstStart srcStart byteLen &&
                            bitAddrDisjRange getSlot dstStart byteLen dst &&
                            bitAddrDisjRange getSlot dstStart byteLen src then
                          if dstStart == srcStart then some (.done, iEnd, mem)
                          else
                            have hfitD :
                                dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                              checkAddrRangeU64_fitU hmem hdst
                            have hfitS :
                                srcStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                              checkAddrRangeU64_fitU hmem hsrc
                            have hremU := bit_rem_lt_usize hmem hfitD
                            have hUszD := bit_start_toUSize hmem hfitD
                            have hUszS := bit_start_toUSize hmem hfitS
                            some (.done, iEnd, membitCpyLoopUSize desc.width dstStart.toUSize
                              srcStart.toUSize stepU nU64.toUSize mem hmem
                              (memWidth_bytes_toUSize _)
                              (hUszD ▸ hremU.2 ▸ hfitD) (hUszS ▸ hremU.2 ▸ hfitS))
                        else none
                  | _, _ => none
              | .bitUnary op src mask =>
                match desc.dst? with
                | none => none
                | some dst =>
                  match evalBitAddrSpec? getSlot mem hmem dst,
                        evalBitAddrSpec? getSlot mem hmem src,
                        evalInvExpr getSlot mem hmem mask with
                  | some (dstBase, dstOff), some (srcBase, srcOff), some maskVal =>
                    withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 dstBase dstOff
                        dst.disp dst.off?.isSome dst.off32 (fun _ => none) fun dstStart hdst =>
                      withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 srcBase srcOff
                          src.disp src.off?.isSome src.off32 (fun _ => none) fun srcStart hsrc =>
                        if bitAddrDisjRange getSlot dstStart byteLen dst &&
                            bitAddrDisjRange getSlot dstStart byteLen src &&
                            invExprDisjRange getSlot dstStart byteLen mask then
                          have hfitD :
                              dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                            checkAddrRangeU64_fitU hmem hdst
                          have hfitS :
                              srcStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                            checkAddrRangeU64_fitU hmem hsrc
                          have hremU := bit_rem_lt_usize hmem hfitD
                          have hUszD := bit_start_toUSize hmem hfitD
                          have hUszS := bit_start_toUSize hmem hfitS
                          some (.done, iEnd, membitUnaryLoopUSize desc.width op maskVal
                            dstStart.toUSize srcStart.toUSize stepU nU64.toUSize mem hmem
                            (memWidth_bytes_toUSize _) (hUszD ▸ hremU.2 ▸ hfitD)
                            (hUszS ▸ hremU.2 ▸ hfitS))
                        else none
                  | _, _, _ => none
              | .bitBinary op srcA srcB =>
                match desc.dst? with
                | none => none
                | some dst =>
                  match evalBitAddrSpec? getSlot mem hmem dst,
                        evalBitAddrSpec? getSlot mem hmem srcA,
                        evalBitAddrSpec? getSlot mem hmem srcB with
                  | some (dstBase, dstOff), some (aBase, aOff), some (bBase, bOff) =>
                    withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 dstBase dstOff
                        dst.disp dst.off?.isSome dst.off32 (fun _ => none) fun dstStart hdst =>
                      withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 aBase aOff
                          srcA.disp srcA.off?.isSome srcA.off32 (fun _ => none) fun aStart hA =>
                        withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 bBase bOff
                            srcB.disp srcB.off?.isSome srcB.off32 (fun _ => none) fun bStart hB =>
                          if bitAddrDisjRange getSlot dstStart byteLen dst &&
                              bitAddrDisjRange getSlot dstStart byteLen srcA &&
                              bitAddrDisjRange getSlot dstStart byteLen srcB then
                            have hfitD :
                                dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                              checkAddrRangeU64_fitU hmem hdst
                            have hfitA : aStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                              checkAddrRangeU64_fitU hmem hA
                            have hfitB : bStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                              checkAddrRangeU64_fitU hmem hB
                            have hremU := bit_rem_lt_usize hmem hfitD
                            have hUszD := bit_start_toUSize hmem hfitD
                            have hUszA := bit_start_toUSize hmem hfitA
                            have hUszB := bit_start_toUSize hmem hfitB
                            some (.done, iEnd, membitBinaryLoopUSize desc.width op
                              dstStart.toUSize aStart.toUSize bStart.toUSize stepU nU64.toUSize mem
                              hmem (memWidth_bytes_toUSize _) (hUszD ▸ hremU.2 ▸ hfitD)
                              (hUszA ▸ hremU.2 ▸ hfitA) (hUszB ▸ hremU.2 ▸ hfitB))
                          else none
                  | _, _, _ => none
    match getSlot desc.sIdx with
    | none => none
    | some i0 =>
      match desc.lim with
      | .imm v => onIdxLim i0 v
      | .slot s =>
        match getSlot s with
        | none => none
        | some v => onIdxLim i0 v
  else none

/-- Zero-closure CPS execution engine over flat concrete `ByteArray` `hi` and `mem`. -/
@[expose, always_inline] public def withMemBitHiCPS {α : Type} (desc : @& MemBitKernelDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size) (hsIdx : desc.sIdx.toNat * 8 + 7 < hi.size)
    (onFail : Unit → α) (onOk : MemBitExit → UInt64 → ByteArray → α) : α :=
  if hmem : mem.size < USize.size then
    let i0 : UInt64 := Frame.get hi desc.sIdx hsIdx hhi
    let onLim : UInt64 → α := fun limVal =>
      withComputeTripCount i0 limVal desc.inclusive desc.idx32 desc.isRotated onFail
        fun nU64 iEnd =>
          if nU64 == 0 then
            onOk MemBitExit.done i0 mem
          else
            let byteLen : UInt64 := nU64 <<< desc.width.shift.toUInt64
            let stepU : USize := desc.width.bytes.toUSize
            match desc.op with
            | .bitScan pred arr arg _ =>
              withBitAddrSpecHi hi mem hhi hmem arr onFail fun arrBase arrOff =>
                withEvalInvExprHi hi mem hhi hmem arg onFail fun argVal =>
                  withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 arrBase arrOff
                      arr.disp arr.off?.isSome arr.off32 onFail fun arrStart harr =>
                    have hfitA : arrStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                      checkAddrRangeU64_fitU hmem harr
                    have hremU := bit_rem_lt_usize hmem hfitA
                    have hUszA := bit_start_toUSize hmem hfitA
                    let left := membitScanLoopUSize desc.width pred argVal arrStart.toUSize stepU
                      nU64.toUSize mem hmem (memWidth_bytes_toUSize _) (hUszA ▸ hremU.2 ▸ hfitA)
                    if left == 0 then onOk MemBitExit.done iEnd mem
                    else onOk MemBitExit.found (i0 + (nU64 - left.toUInt64)) mem
            | .memcpy src =>
              match desc.dst? with
              | none => onFail ()
              | some dst =>
                withBitAddrSpecHi hi mem hhi hmem dst onFail fun dstBase dstOff =>
                  withBitAddrSpecHi hi mem hhi hmem src onFail fun srcBase srcOff =>
                    withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 dstBase dstOff
                        dst.disp dst.off?.isSome dst.off32 onFail fun dstStart hdst =>
                      withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 srcBase srcOff
                          src.disp src.off?.isSome src.off32 onFail fun srcStart hsrc =>
                        if checkNoOverlapU64 dstStart srcStart byteLen &&
                            bitAddrDisjHi hi hhi dstStart byteLen dst &&
                            bitAddrDisjHi hi hhi dstStart byteLen src then
                          if dstStart == srcStart then onOk MemBitExit.done iEnd mem
                          else
                            have hfitD :
                                dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                              checkAddrRangeU64_fitU hmem hdst
                            have hfitS :
                                srcStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                              checkAddrRangeU64_fitU hmem hsrc
                            have hremU := bit_rem_lt_usize hmem hfitD
                            have hUszD := bit_start_toUSize hmem hfitD
                            have hUszS := bit_start_toUSize hmem hfitS
                            onOk MemBitExit.done iEnd
                              (membitCpyLoopUSize desc.width dstStart.toUSize srcStart.toUSize
                                stepU nU64.toUSize mem hmem (memWidth_bytes_toUSize _)
                                (hUszD ▸ hremU.2 ▸ hfitD) (hUszS ▸ hremU.2 ▸ hfitS))
                        else onFail ()
            | .bitUnary op src mask =>
              match desc.dst? with
              | none => onFail ()
              | some dst =>
                withBitAddrSpecHi hi mem hhi hmem dst onFail fun dstBase dstOff =>
                  withBitAddrSpecHi hi mem hhi hmem src onFail fun srcBase srcOff =>
                    withEvalInvExprHi hi mem hhi hmem mask onFail fun maskVal =>
                      withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 dstBase dstOff
                          dst.disp dst.off?.isSome dst.off32 onFail fun dstStart hdst =>
                        withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 srcBase srcOff
                            src.disp src.off?.isSome src.off32 onFail fun srcStart hsrc =>
                          if bitAddrDisjHi hi hhi dstStart byteLen dst &&
                              bitAddrDisjHi hi hhi dstStart byteLen src &&
                              invExprDisjHi hi hhi dstStart byteLen mask then
                            have hfitD :
                                dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                              checkAddrRangeU64_fitU hmem hdst
                            have hfitS :
                                srcStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                              checkAddrRangeU64_fitU hmem hsrc
                            have hremU := bit_rem_lt_usize hmem hfitD
                            have hUszD := bit_start_toUSize hmem hfitD
                            have hUszS := bit_start_toUSize hmem hfitS
                            onOk MemBitExit.done iEnd (membitUnaryLoopUSize desc.width op maskVal
                              dstStart.toUSize srcStart.toUSize stepU nU64.toUSize mem hmem
                              (memWidth_bytes_toUSize _) (hUszD ▸ hremU.2 ▸ hfitD)
                              (hUszS ▸ hremU.2 ▸ hfitS))
                          else onFail ()
            | .bitBinary op srcA srcB =>
              match desc.dst? with
              | none => onFail ()
              | some dst =>
                withBitAddrSpecHi hi mem hhi hmem dst onFail fun dstBase dstOff =>
                  withBitAddrSpecHi hi mem hhi hmem srcA onFail fun aBase aOff =>
                    withBitAddrSpecHi hi mem hhi hmem srcB onFail fun bBase bOff =>
                      withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 dstBase dstOff
                          dst.disp dst.off?.isSome dst.off32 onFail fun dstStart hdst =>
                        withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 aBase aOff
                            srcA.disp srcA.off?.isSome srcA.off32 onFail fun aStart hA =>
                          withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 bBase bOff
                              srcB.disp srcB.off?.isSome srcB.off32 onFail fun bStart hB =>
                            if bitAddrDisjHi hi hhi dstStart byteLen dst &&
                                bitAddrDisjHi hi hhi dstStart byteLen srcA &&
                                bitAddrDisjHi hi hhi dstStart byteLen srcB then
                              have hfitD :
                                  dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                                checkAddrRangeU64_fitU hmem hdst
                              have hfitA :
                                  aStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                                checkAddrRangeU64_fitU hmem hA
                              have hfitB :
                                  bStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                                checkAddrRangeU64_fitU hmem hB
                              have hremU := bit_rem_lt_usize hmem hfitD
                              have hUszD := bit_start_toUSize hmem hfitD
                              have hUszA := bit_start_toUSize hmem hfitA
                              have hUszB := bit_start_toUSize hmem hfitB
                              onOk MemBitExit.done iEnd
                                (membitBinaryLoopUSize desc.width op dstStart.toUSize
                                  aStart.toUSize bStart.toUSize stepU nU64.toUSize mem hmem
                                  (memWidth_bytes_toUSize _) (hUszD ▸ hremU.2 ▸ hfitD)
                                  (hUszA ▸ hremU.2 ▸ hfitA) (hUszB ▸ hremU.2 ▸ hfitB))
                            else onFail ()
    match desc.lim with
    | .imm v => onLim v
    | .slot s =>
      if hs : membitSlotByteOkU hi.usize s then
        onLim (Frame.get hi s ((membitSlotByteOkU_iff hhi s).mp hs) hhi)
      else onFail ()
  else onFail ()

/-- Execute a `MemBitKernelDesc` directly on a concrete flat `ByteArray` register frame `hi` and
linear memory `mem`, threading `hi` and `mem` linearly (`KernelLinOut MemBitExit`) with zero
descriptor refcount traffic, pure-`USize` loops, and zero closure allocation. -/
@[expose, noinline] public def execMemBitKernelHi (desc : @& MemBitKernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut MemBitExit :=
  @dite _ _ (decMemBitSlotOk hi hhi desc.sIdx)
    (fun hsIdx =>
      withMemBitHiCPS desc hi mem hhi hsIdx (fun _ => .fallback hi mem) fun ex iEnd mem' =>
        .ok ex (Frame.set hi desc.sIdx iEnd hsIdx hhi) mem')
    (fun _ => .fallback hi mem)

private theorem mb_ite_prop {α : Type} {P : α → Prop} {q : Prop} [Decidable q] {t e : α}
    (ht : P t) (he : P e) : P (if q then t else e) :=
  if hq : q then ite_eq_left hq ▸ ht else ite_eq_right hq ▸ he

private theorem mb_dite_prop {α : Type} {P : α → Prop} {q : Prop} [Decidable q]
    {t : q → α} {e : ¬ q → α} (ht : ∀ h, P (t h)) (he : ∀ h, P (e h)) :
    P (if h : q then t h else e h) :=
  if hq : q then dite_eq_left hq ▸ ht hq else dite_eq_right hq ▸ he hq

private theorem withComputeTripCount_prop {α : Type} (P : α → Prop) {i0 limVal : UInt64}
    {inclusive idx32 isRotated : Bool} {onFail : Unit → α} {onOk : UInt64 → UInt64 → α}
    (hf : P (onFail ())) (hok : ∀ n i, P (onOk n i)) :
    P (withComputeTripCount i0 limVal inclusive idx32 isRotated onFail onOk) := by
  dsimp only [withComputeTripCount]
  have hfin (effLim : UInt64) :
      P (if isRotated then
          if (if idx32 then i0 < 0xffffffff else i0 < 0xffffffffffffffff) then
            if i0 + 1 < effLim then onOk (effLim - i0) effLim else onOk 1 (i0 + 1)
          else onFail ()
        else if i0 < effLim then onOk (effLim - i0) effLim else onOk 0 i0) :=
    mb_ite_prop (mb_ite_prop (mb_ite_prop (hok _ _) (hok _ _)) hf)
      (mb_ite_prop (hok _ _) (hok _ _))
  exact mb_ite_prop (mb_ite_prop (mb_ite_prop (hfin _) hf) (mb_ite_prop (hfin _) hf))
    (mb_ite_prop (mb_ite_prop (hfin _) hf) (hfin _))

private theorem withCheckAddrRangeU64_prop {α : Type} (P : α → Prop) {sz : UInt64} {w : MemWidth}
    {idx0 nU64 base off disp : UInt64} {hasOff off32 : Bool} {onFail : Unit → α}
    {onOk : (start : UInt64) →
      checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = some start → α}
    (hf : P (onFail ())) (hok : ∀ s hs, P (onOk s hs)) :
    P (withCheckAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 onFail onOk) := by
  dsimp only [withCheckAddrRangeU64]
  have hcb (e0 eEnd : UInt64)
      (f : (base ≤ sz && disp ≤ sz - base) = true →
        eEnd ≤ ((sz - (base + disp)) >>> w.shift.toUInt64) →
        checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 =
          some ((base + disp) + (e0 <<< w.shift.toUInt64))) :
      P (if h1 : (base ≤ sz && disp ≤ sz - base) = true then
          if h2 : eEnd ≤ ((sz - (base + disp)) >>> w.shift.toUInt64) then
            onOk ((base + disp) + (e0 <<< w.shift.toUInt64)) (f h1 h2)
          else onFail ()
        else onFail ()) :=
    mb_dite_prop (fun _ => mb_dite_prop (fun _ => hok _ _) (fun _ => hf)) (fun _ => hf)
  exact mb_dite_prop
    (fun _ => mb_dite_prop (fun _ => mb_dite_prop (fun _ =>
      mb_dite_prop (fun _ => hcb _ _ _) (fun _ => hf)) (fun _ => hf)) (fun _ => hf))
    (fun _ => mb_dite_prop (fun _ => hcb _ _ _) (fun _ => hf))

private theorem withEvalInvExprHi_prop {α : Type} (P : α → Prop) {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hsz : mem.size < USize.size} {e : InvExpr}
    {onFail : Unit → α} {onSome : UInt64 → α}
    (hf : P (onFail ())) (hok : ∀ v, P (onSome v)) :
    P (withEvalInvExprHi hi mem hhi hsz e onFail onSome) := by
  cases e with
  | const c => exact hok c
  | slot _ => exact mb_dite_prop (fun _ => hok _) (fun _ => hf)
  | load8 _ _ =>
    exact mb_dite_prop (fun _ => mb_dite_prop (fun _ => mb_dite_prop (fun _ => hok _)
      (fun _ => hf)) (fun _ => hf)) (fun _ => hf)
  | mulI _ _ _ | subI _ _ _ | addI _ _ _ => exact mb_ite_prop (hok _) hf

private theorem withBitAddrSpecHi_prop {α : Type} (P : α → Prop) {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hsz : mem.size < USize.size} {spec : BitAddrSpec}
    {onFail : Unit → α} {onSome : UInt64 → UInt64 → α}
    (hf : P (onFail ())) (hok : ∀ b o, P (onSome b o)) :
    P (withBitAddrSpecHi hi mem hhi hsz spec onFail onSome) := by
  dsimp only [withBitAddrSpecHi]
  refine withEvalInvExprHi_prop P hf fun b => ?_
  cases spec.off? with
  | none => exact hok b 0
  | some _ => exact withEvalInvExprHi_prop P hf fun o => hok b o

private theorem withMemBitHiCPS_prop {α : Type} (P : α → Prop)
    (desc : MemBitKernelDesc) (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (hsIdx : desc.sIdx.toNat * 8 + 7 < hi.size)
    (onFail : Unit → α) (onOk : MemBitExit → UInt64 → ByteArray → α)
    (hf : P (onFail ())) (hok : ∀ ex iEnd mem1, P (onOk ex iEnd mem1)) :
    P (withMemBitHiCPS desc hi mem hhi hsIdx onFail onOk) := by
  unfold withMemBitHiCPS
  refine mb_dite_prop (fun hmem => ?_) (fun _ => hf)
  suffices hLim : ∀ limVal, P (withComputeTripCount (Frame.get hi desc.sIdx hsIdx hhi) limVal
      desc.inclusive desc.idx32 desc.isRotated onFail _) by
    cases desc.lim with
    | imm v => exact hLim v
    | slot _ => exact mb_dite_prop (fun _ => hLim _) (fun _ => hf)
  intro limVal
  refine withComputeTripCount_prop P hf fun nU64 iEnd => mb_ite_prop (hok _ _ _) ?_
  cases desc.op with
  | bitScan _ _ _ _ =>
    exact withBitAddrSpecHi_prop P hf fun _ _ =>
      withEvalInvExprHi_prop P hf fun _ =>
        withCheckAddrRangeU64_prop P hf fun _ _ => mb_ite_prop (hok _ _ _) (hok _ _ _)
  | memcpy _ =>
    cases desc.dst? with
    | none => exact hf
    | some _ =>
      exact withBitAddrSpecHi_prop P hf fun _ _ =>
        withBitAddrSpecHi_prop P hf fun _ _ =>
          withCheckAddrRangeU64_prop P hf fun _ _ =>
            withCheckAddrRangeU64_prop P hf fun _ _ =>
              mb_ite_prop (mb_ite_prop (hok _ _ _) (hok _ _ _)) hf
  | bitUnary _ _ _ =>
    cases desc.dst? with
    | none => exact hf
    | some _ =>
      exact withBitAddrSpecHi_prop P hf fun _ _ =>
        withBitAddrSpecHi_prop P hf fun _ _ =>
          withEvalInvExprHi_prop P hf fun _ =>
            withCheckAddrRangeU64_prop P hf fun _ _ =>
              withCheckAddrRangeU64_prop P hf fun _ _ => mb_ite_prop (hok _ _ _) hf
  | bitBinary _ _ _ =>
    cases desc.dst? with
    | none => exact hf
    | some _ =>
      exact withBitAddrSpecHi_prop P hf fun _ _ =>
        withBitAddrSpecHi_prop P hf fun _ _ =>
          withBitAddrSpecHi_prop P hf fun _ _ =>
            withCheckAddrRangeU64_prop P hf fun _ _ =>
              withCheckAddrRangeU64_prop P hf fun _ _ =>
                withCheckAddrRangeU64_prop P hf fun _ _ => mb_ite_prop (hok _ _ _) hf

private theorem memBit_dite_fb {P : Prop} {inst : Decidable P}
    {hi mem hi' mem' : ByteArray} {t : P → KernelLinOut MemBitExit}
    (h : @dite _ P inst t (fun _ => KernelLinOut.fallback hi mem) = .fallback hi' mem')
    (ht : ∀ hp, t hp = .fallback hi' mem' → hi' = hi ∧ mem' = mem) :
    hi' = hi ∧ mem' = mem := by
  cases inst with
  | isTrue hp => exact ht hp h
  | isFalse _ => cases h; exact ⟨rfl, rfl⟩

public theorem execMemBitKernelHi_fallback_eq {desc : MemBitKernelDesc}
    {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    (h : execMemBitKernelHi desc hi mem hhi = .fallback hi' mem') :
    hi' = hi ∧ mem' = mem := by
  unfold execMemBitKernelHi at h
  exact memBit_dite_fb h fun hsIdx h =>
    withMemBitHiCPS_prop
      (fun out : KernelLinOut MemBitExit => out = .fallback hi' mem' → hi' = hi ∧ mem' = mem)
      desc hi mem hhi hsIdx _ _
      (fun hf => by cases hf; exact ⟨rfl, rfl⟩) (fun _ _ _ hok => by cases hok) h

/-- Execute a `MemBitKernelDesc` on an abstract frame `List UInt64` and `ByteArray`. -/
@[expose, inline] public def execMemBitKernelFrame (desc : MemBitKernelDesc) (f : List UInt64)
    (mem : ByteArray) : Option (MemBitExit × List UInt64 × ByteArray) :=
  match runMemBitCore desc (fun s => some (AVM.frameGet f s)) mem with
  | none => none
  | some (ex, iEnd, mem') =>
    some (ex, AVM.frameSet f desc.sIdx iEnd, mem')

/-! ## 5. Symbolic Straight-Line Loop Recognizer & Decidable Validator -/

/-- Symbolic value tracked within a single `MemBitKernel` loop body iteration. -/
public inductive BitSymVal where
  | unk
  | inv (e : InvExpr)
  | offIdx (idxSlot : Slot) (off? : Option InvExpr) (off32 : Bool)
  | byteOff (w : MemWidth) (idxSlot : Slot) (off? : Option InvExpr) (off32 : Bool)
  | ptrAddr (w : MemWidth) (idxSlot : Slot) (addr : BitAddrSpec)
  | loaded (w : MemWidth) (src : BitAddrSpec)
  | bitUnaryVal (w : MemWidth) (op : BitOp) (src : BitAddrSpec) (mask : InvExpr)
  | bitBinaryVal (w : MemWidth) (op : BitOp) (srcA srcB : BitAddrSpec)
  | nextIdx (idxSlot : Slot) (idx32 : Bool)
  deriving Inhabited

@[expose] public section
deriving instance BEq for BitSymVal
end

/-- Symbolic state accumulated while walking a single `MemBitKernel` loop body. -/
public structure BitSymState where
  slots : Array BitSymVal
  written : Array Bool
  writtenPreScan : Array Bool
  elemLoads : List (MemWidth × BitAddrSpec)
  invLoads : List (Slot × UInt64)
  stored : Bool
  scanned : Bool
  width? : Option MemWidth
  dstAddr? : Option BitAddrSpec
  op? : Option MemBitOp

/-- Initial symbolic state at loop body entry (`slots[s] = .inv (.slot s)`). -/
@[expose] public def initBitSymState (ns : Nat) (hCmp? : Option Slot) : BitSymState :=
  let slots0 := Array.ofFn (n := ns) fun s => BitSymVal.inv (.slot (UInt16.ofNat s.val))
  let written0 := Array.replicate ns false
  let (slots, written) := match hCmp? with
    | none => (slots0, written0)
    | some hc =>
      if hc.toNat < ns then
        (slots0.set! hc.toNat .unk, written0.set! hc.toNat true)
      else (slots0, written0)
  { slots := slots
    written := written
    writtenPreScan := written
    elemLoads := []
    invLoads := []
    stored := false
    scanned := false
    width? := none
    dstAddr? := none
    op? := none }

/-- Write symbolic value `v` to slot `d` and mark `d` as written. -/
@[expose] public def BitSymState.setSlot (st : BitSymState) (d : Slot) (v : BitSymVal) :
    Option BitSymState :=
  if d.toNat < st.slots.size && st.slots.size == st.written.size &&
      st.slots.size == st.writtenPreScan.size then
    some { st with
      slots := st.slots.set! d.toNat v
      written := st.written.set! d.toNat true
      writtenPreScan :=
        if st.scanned then st.writtenPreScan else st.writtenPreScan.set! d.toNat true }
  else none

/-- Resolve a slot's symbolic value as an indexed `w4`/`w8` address. -/
@[expose] public def resolveBitPtr? (w : MemWidth) (v : BitSymVal) :
    Option (Slot × BitAddrSpec) :=
  match v with
  | .ptrAddr w' idx addr => if w' == w then some (idx, addr) else none
  | _ => none

/-- Resolve `(baseSlot, idxSlot)` of an indexed `ld4x`/`st4x` instruction. -/
@[expose] public def resolveBitIndexed4? (st : BitSymState) (b i : Slot) (disp : UInt64) :
    Option (Slot × BitAddrSpec) :=
  match st.slots.getD b.toNat .unk, st.slots.getD i.toNat .unk with
  | .inv eBase, .inv (.slot idx) =>
    some (idx, { base := eBase, off? := none, off32 := false, disp := disp })
  | .inv eBase, .offIdx idx off? off32 =>
    some (idx, { base := eBase, off? := off?, off32 := off32, disp := disp })
  | _, _ => none

/-- Step a word-wise bitwise binary instruction (`and`, `or`, `xor`) on `(d, a, b)`. -/
@[expose] public def stepBitBinOp (op : BitOp) (st : BitSymState) (d a b : Slot) :
    Option BitSymState :=
  if st.stored || st.scanned then none
  else
    let va := st.slots.getD a.toNat .unk
    let vb := st.slots.getD b.toNat .unk
    match va, vb with
    | .loaded w src, .inv mask | .inv mask, .loaded w src =>
      st.setSlot d (.bitUnaryVal w op src mask)
    | .loaded wA srcA, .loaded wB srcB =>
      if wA == wB then st.setSlot d (.bitBinaryVal wA op srcA srcB) else none
    | _, _ => none

/-- Step a word-wise immediate bitwise instruction (`andI`, `orI`, `xorI`) on `(d, a, imm)`. -/
@[expose] public def stepBitImmOp (op : BitOp) (st : BitSymState) (d a : Slot) (imm : UInt64) :
    Option BitSymState :=
  if st.stored || st.scanned then none
  else
    match st.slots.getD a.toNat .unk with
    | .loaded w src => st.setSlot d (.bitUnaryVal w op src (.const imm))
    | _ => none

/-- Record a `w4`/`w8` store at `(dstIdx, dstAddr)` with value slot `vSlot`. -/
@[expose] public def stepBitStore (sIdx : Slot) (st : BitSymState) (w : MemWidth) (dstIdx : Slot)
    (dstAddr : BitAddrSpec) (vSlot : Slot) : Option BitSymState :=
  if st.stored || st.scanned || dstIdx != sIdx then none
  else
    let op? : Option MemBitOp :=
      match st.slots.getD vSlot.toNat .unk with
      | .loaded w' src => if w' == w then some (.memcpy src) else none
      | .bitUnaryVal w' op src mask => if w' == w then some (.bitUnary op src mask) else none
      | .bitBinaryVal w' op srcA srcB => if w' == w then some (.bitBinary op srcA srcB) else none
      | _ => none
    match op? with
    | none => none
    | some op =>
      some { st with
        stored := true
        width? := some w
        dstAddr? := some dstAddr
        op? := some op }

/-- Record an early-exit scan branch targeting `foundOff`. -/
@[expose] public def stepBitScanBranch (fnEntry sliceSize : Nat) (st : BitSymState) (w : MemWidth)
    (pred : BitScanPred) (arr : BitAddrSpec) (arg : InvExpr) (tgtPc : UInt32) :
    Option BitSymState :=
  if st.stored || st.scanned || tgtPc.toNat < fnEntry then none
  else
    let fOff := tgtPc.toNat - fnEntry
    if fOff < sliceSize then
      some { st with
        scanned := true
        width? := some w
        dstAddr? := none
        op? := some (.bitScan pred arr arg fOff) }
    else none

/-- Step one instruction inside a candidate `MemBitKernel` loop body. -/
@[expose] public def stepBitSym (fnEntry sliceSize : Nat) (sIdx : Slot) (st : BitSymState)
    (ins : Instr) :
    Option BitSymState :=
  match ins with
  | .mov d a | .zext d a =>
    if a.toNat < st.slots.size then st.setSlot d (st.slots.getD a.toNat .unk)
    else none
  | .movI d imm =>
    st.setSlot d (.inv (.const imm))
  | .trunc d a mask =>
    match st.slots.getD a.toNat .unk with
    | .loaded w src => if mask == w.loadMask then st.setSlot d (.loaded w src) else none
    | .bitUnaryVal .w8 op src m =>
      if mask == 0xffffffffffffffff then st.setSlot d (.bitUnaryVal .w8 op src m) else none
    | .bitBinaryVal w op sA sB =>
      if mask == w.loadMask then st.setSlot d (.bitBinaryVal w op sA sB) else none
    | _ => none
  | .shlI d a amt mask =>
    if mask == 0xffffffffffffffff then
      let w? : Option MemWidth :=
        if amt == 2 then some .w4 else if amt == 3 then some .w8 else none
      match w? with
      | none => none
      | some w =>
        match st.slots.getD a.toNat .unk with
        | .inv (.slot idx) =>
          if idx == sIdx then st.setSlot d (.byteOff w idx none false) else none
        | .offIdx idx off? off32 => st.setSlot d (.byteOff w idx off? off32)
        | _ => none
    else none
  | .mulI d a imm mask =>
    if mask == 0xffffffffffffffff && (imm == 4 || imm == 8) then
      let w : MemWidth := if imm == 4 then .w4 else .w8
      match st.slots.getD a.toNat .unk with
      | .inv (.slot idx) =>
        if idx == sIdx then st.setSlot d (.byteOff w idx none false)
        else st.setSlot d (.inv (.mulI (.slot idx) imm mask))
      | .offIdx idx off? off32 => st.setSlot d (.byteOff w idx off? off32)
      | .inv e => st.setSlot d (.inv (.mulI e imm mask))
      | _ => none
    else
      match st.slots.getD a.toNat .unk with
      | .inv (.slot idx) =>
        if idx != sIdx then st.setSlot d (.inv (.mulI (.slot idx) imm mask)) else none
      | .inv e => st.setSlot d (.inv (.mulI e imm mask))
      | _ => none
  | .subI d a imm mask =>
    match st.slots.getD a.toNat .unk with
    | .inv (.slot idx) =>
      if idx != sIdx then st.setSlot d (.inv (.subI (.slot idx) imm mask)) else none
    | .inv e => st.setSlot d (.inv (.subI e imm mask))
    | _ => none
  | .addM d a b mask =>
    let va := st.slots.getD a.toNat .unk
    let vb := st.slots.getD b.toNat .unk
    if mask == 0xffffffffffffffff then
      match va, vb with
      | .inv eBase, .byteOff w idx off? off32
      | .byteOff w idx off? off32, .inv eBase =>
        st.setSlot d (.ptrAddr w idx { base := eBase, off? := off?, off32 := off32, disp := 0 })
      | .inv eA, .inv (.slot sB) =>
        if sB == sIdx && eA != .slot sIdx then st.setSlot d (.offIdx sIdx (some eA) false)
        else none
      | .inv (.slot sA), .inv eB =>
        if sA == sIdx && eB != .slot sIdx then st.setSlot d (.offIdx sIdx (some eB) false)
        else none
      | _, _ => none
    else if mask == 0xffffffff then
      match va, vb with
      | .inv eA, .inv (.slot sB) =>
        if sB == sIdx && eA != .slot sIdx then st.setSlot d (.offIdx sIdx (some eA) true)
        else none
      | .inv (.slot sA), .inv eB =>
        if sA == sIdx && eB != .slot sIdx then st.setSlot d (.offIdx sIdx (some eB) true)
        else none
      | _, _ => none
    else none
  | .addI d a imm mask =>
    if imm == 1 && (mask == 0xffffffffffffffff || mask == 0xffffffff) then
      match st.slots.getD a.toNat .unk with
      | .inv (.slot idx) =>
        if idx == sIdx then st.setSlot d (.nextIdx idx (mask == 0xffffffff))
        else st.setSlot d (.inv (.addI (.slot idx) imm mask))
      | .inv e => st.setSlot d (.inv (.addI e imm mask))
      | _ => none
    else if mask == 0xffffffffffffffff then
      match st.slots.getD a.toNat .unk with
      | .ptrAddr w idx addr =>
        st.setSlot d (.ptrAddr w idx { addr with disp := addr.disp + imm })
      | .inv (.slot idx) =>
        if idx != sIdx then st.setSlot d (.inv (.addI (.slot idx) imm mask)) else none
      | .inv e => st.setSlot d (.inv (.addI e imm mask))
      | _ => none
    else
      match st.slots.getD a.toNat .unk with
      | .inv (.slot idx) =>
        if idx != sIdx then st.setSlot d (.inv (.addI (.slot idx) imm mask)) else none
      | .inv e => st.setSlot d (.inv (.addI e imm mask))
      | _ => none
  | .and d a b => stepBitBinOp .and st d a b
  | .or d a b => stepBitBinOp .or st d a b
  | .xor d a b => stepBitBinOp .xor st d a b
  | .andI d a imm => stepBitImmOp .and st d a imm
  | .orI d a imm => stepBitImmOp .or st d a imm
  | .xorI d a imm => stepBitImmOp .xor st d a imm
  | .ld4 d a mask =>
    if !st.stored && !st.scanned && mask == 0xffffffff then
      match resolveBitPtr? .w4 (st.slots.getD a.toNat .unk) with
      | some (idx, addr) =>
        if idx == sIdx then
          ({ st with elemLoads := (.w4, addr) :: st.elemLoads }).setSlot d (.loaded .w4 addr)
        else none
      | none => none
    else none
  | .ld8 d a mask =>
    if !st.stored && !st.scanned && mask == 0xffffffffffffffff then
      match resolveBitPtr? .w8 (st.slots.getD a.toNat .unk) with
      | some (idx, addr) =>
        if idx == sIdx then
          ({ st with elemLoads := (.w8, addr) :: st.elemLoads }).setSlot d (.loaded .w8 addr)
        else none
      | none =>
        match st.slots.getD a.toNat .unk with
        | .inv (.slot sPtr) =>
          if sPtr != sIdx then
            ({ st with invLoads := (sPtr, 0) :: st.invLoads }).setSlot d (.inv (.load8 sPtr 0))
          else none
        | _ => none
    else none
  | .ld4x d b i disp mask =>
    if !st.stored && !st.scanned && mask == 0xffffffff then
      match resolveBitIndexed4? st b i disp with
      | some (idx, addr) =>
        if idx == sIdx then
          ({ st with elemLoads := (.w4, addr) :: st.elemLoads }).setSlot d (.loaded .w4 addr)
        else none
      | none => none
    else none
  | .ld8d d b disp mask =>
    if !st.stored && !st.scanned && mask == 0xffffffffffffffff then
      match resolveBitPtr? .w8 (st.slots.getD b.toNat .unk) with
      | some (idx, addr) =>
        if idx == sIdx then
          let addr' := { addr with disp := addr.disp + disp }
          ({ st with elemLoads := (.w8, addr') :: st.elemLoads }).setSlot d (.loaded .w8 addr')
        else none
      | none =>
        match st.slots.getD b.toNat .unk with
        | .inv (.slot sPtr) =>
          if sPtr != sIdx then
            ({ st with invLoads := (sPtr, disp) :: st.invLoads }).setSlot d
              (.inv (.load8 sPtr disp))
          else none
        | _ => none
    else none
  | .st4 v a =>
    match resolveBitPtr? .w4 (st.slots.getD a.toNat .unk) with
    | some (idx, addr) => stepBitStore sIdx st .w4 idx addr v
    | none => none
  | .st8 v a =>
    match resolveBitPtr? .w8 (st.slots.getD a.toNat .unk) with
    | some (idx, addr) => stepBitStore sIdx st .w8 idx addr v
    | none => none
  | .st4x v b i disp =>
    match resolveBitIndexed4? st b i disp with
    | some (idx, addr) => stepBitStore sIdx st .w4 idx addr v
    | none => none
  | .st8d v b disp =>
    match resolveBitPtr? .w8 (st.slots.getD b.toNat .unk) with
    | some (idx, addr) => stepBitStore sIdx st .w8 idx { addr with disp := addr.disp + disp } v
    | none => none
  | .jneI a 0 tgtPc =>
    match st.slots.getD a.toNat .unk with
    | .bitUnaryVal w .and arr mask =>
      stepBitScanBranch fnEntry sliceSize st w .andNz arr mask tgtPc
    | .loaded w arr =>
      stepBitScanBranch fnEntry sliceSize st w .neVal arr (.const 0) tgtPc
    | _ => none
  | .jeqI a 0 tgtPc =>
    match st.slots.getD a.toNat .unk with
    | .bitUnaryVal w .and arr mask =>
      stepBitScanBranch fnEntry sliceSize st w .andZero arr mask tgtPc
    | .loaded w arr =>
      stepBitScanBranch fnEntry sliceSize st w .eqVal arr (.const 0) tgtPc
    | _ => none
  | .jneI a imm tgtPc =>
    match st.slots.getD a.toNat .unk with
    | .loaded w arr => stepBitScanBranch fnEntry sliceSize st w .neVal arr (.const imm) tgtPc
    | _ => none
  | .jeqI a imm tgtPc =>
    match st.slots.getD a.toNat .unk with
    | .loaded w arr => stepBitScanBranch fnEntry sliceSize st w .eqVal arr (.const imm) tgtPc
    | _ => none
  | .jtst a imm tgtPc =>
    match st.slots.getD a.toNat .unk with
    | .loaded w arr => stepBitScanBranch fnEntry sliceSize st w .andNz arr (.const imm) tgtPc
    | _ => none
  | .jntst a imm tgtPc =>
    match st.slots.getD a.toNat .unk with
    | .loaded w arr => stepBitScanBranch fnEntry sliceSize st w .andZero arr (.const imm) tgtPc
    | _ => none
  | .jeq a b tgtPc =>
    match st.slots.getD a.toNat .unk, st.slots.getD b.toNat .unk with
    | .loaded w arr, .inv arg | .inv arg, .loaded w arr =>
      stepBitScanBranch fnEntry sliceSize st w .eqVal arr arg tgtPc
    | _, _ => none
  | .jne a b tgtPc =>
    match st.slots.getD a.toNat .unk, st.slots.getD b.toNat .unk with
    | .loaded w arr, .inv arg | .inv arg, .loaded w arr =>
      stepBitScanBranch fnEntry sliceSize st w .neVal arr arg tgtPc
    | _, _ => none
  | _ => none

/-- Walk a straight-line (or single-early-exit scan) loop body until `.jmp stopOff`
(`stopAtExact = false`) or `cur == stopOff` (`stopAtExact = true`). -/
@[expose] public def evalBitBody (fnEntry : Nat) (slice : Array Instr) (sIdx : Slot) (stopOff : Nat)
    (stopAtExact : Bool := false) : Nat → Nat → BitSymState → Option BitSymState
  | 0, _, _ => none
  | fuel + 1, cur, st =>
    if stopAtExact && cur == stopOff then some st
    else if stopAtExact && stopOff < cur then none
    else match slice[cur]? with
    | none => none
    | some (.jmp tgtPc) =>
      if !stopAtExact && fnEntry ≤ tgtPc.toNat && tgtPc.toNat - fnEntry == stopOff then
        some st
      else none
    | some ins =>
      match stepBitSym fnEntry slice.size sIdx st ins with
      | none => none
      | some st' => evalBitBody fnEntry slice sIdx stopOff stopAtExact fuel (cur + 1) st'

/-- Check that all invariant slots referenced by `op` are `< ns` and unwritten in `written`. -/
@[expose] public def memBitOpInvariant (written : Array Bool) (ns : Nat) : MemBitOp → Bool
  | .memcpy src => bitAddrInvariant written ns src
  | .bitUnary _ src mask => bitAddrInvariant written ns src && invExprInvariant written ns mask
  | .bitBinary _ srcA srcB =>
    bitAddrInvariant written ns srcA && bitAddrInvariant written ns srcB
  | .bitScan _ arr arg _ => bitAddrInvariant written ns arr && invExprInvariant written ns arg

/-- Check whether `(sPtr, disp)` occurs as `.load8 sPtr disp` inside `e`. -/
@[expose] public def invExprHasLoad8 (sPtr : Slot) (disp : UInt64) : InvExpr → Bool
  | .load8 p d => p == sPtr && d == disp
  | .mulI e _ _ | .subI e _ _ | .addI e _ _ => invExprHasLoad8 sPtr disp e
  | .slot _ | .const _ => false

/-- Check whether `(sPtr, disp)` occurs inside `addr`. -/
@[expose] public def bitAddrHasLoad8 (sPtr : Slot) (disp : UInt64) (addr : BitAddrSpec) : Bool :=
  invExprHasLoad8 sPtr disp addr.base ||
    match addr.off? with
    | none => false
    | some e => invExprHasLoad8 sPtr disp e

/-- Check that every element load and invariant load performed in the body is covered by
`(w, dst?, op)`. -/
@[expose] public def memBitLoadsCovered (w : MemWidth) (dst? : Option BitAddrSpec) (op : MemBitOp)
    (elemLoads : List (MemWidth × BitAddrSpec)) (invLoads : List (Slot × UInt64)) : Bool :=
  let elemOk := elemLoads.all fun (wL, srcL) =>
    wL == w &&
      match op with
      | .memcpy src => srcL == src
      | .bitUnary _ src _ => srcL == src
      | .bitBinary _ srcA srcB => srcL == srcA || srcL == srcB
      | .bitScan _ arr _ _ => srcL == arr
  let invOk := invLoads.all fun (sP, disp) =>
    (match dst? with | none => false | some dst => bitAddrHasLoad8 sP disp dst) ||
    match op with
    | .memcpy src => bitAddrHasLoad8 sP disp src
    | .bitUnary _ src mask => bitAddrHasLoad8 sP disp src || invExprHasLoad8 sP disp mask
    | .bitBinary _ srcA srcB => bitAddrHasLoad8 sP disp srcA || bitAddrHasLoad8 sP disp srcB
    | .bitScan _ arr arg _ => bitAddrHasLoad8 sP disp arr || invExprHasLoad8 sP disp arg
  elemOk && invOk

/-- Validate symbolic end-of-body state `st` for a `MemBitKernelDesc`. -/
@[expose] public def validateBitState (fn : FnInfo) (liveIn : Array (Array Bool))
    (hdr bodyOff exitOff : Nat) (sIdx : Slot) (lim : MemLim) (inclusive isRotated : Bool)
    (hCmp? : Option Slot) (st : BitSymState) : Option MemBitKernelDesc :=
  let ns := fn.numSlots.toNat
  if ns == 0 || 65536 < ns || !(st.stored || st.scanned) then none
  else
    match st.width?, st.op? with
    | some w, some op =>
      if w == .w1 then none
      else
        let idx32? : Option Bool :=
          match st.slots.getD sIdx.toNat .unk with
          | .nextIdx si b32 => if si == sIdx then some b32 else none
          | _ => none
        match idx32? with
        | none => none
        | some idx32 =>
          let hdrLive := liveIn.getD hdr #[]
          let exitLive := liveIn.getD exitOff #[]
          let hCmpOk := match hCmp? with
            | none => true
            | some hc =>
              hc != sIdx && hc.toNat < ns &&
                (match lim with | .imm _ => true | .slot sL => hc != sL)
          let dstOk := match op, st.dstAddr? with
            | .bitScan .., none => true
            | .bitScan .., some _ => false
            | _, none => false
            | _, some dst => bitAddrInvariant st.written ns dst
          let scanLiveOk := match op with
            | .bitScan _ _ _ fOff =>
              let fLive := liveIn.getD fOff #[]
              fLive.size == ns &&
                !(st.writtenPreScan.getD sIdx.toNat false) &&
                allBelow ns (fun v =>
                  (!(st.writtenPreScan.getD v false) &&
                    (!(st.written.getD v false) || v == sIdx.toNat)) ||
                  !(fLive.getD v false))
            | _ => true
          if sIdx.toNat < ns && hCmpOk && dstOk && scanLiveOk &&
              memBitLoadsCovered w st.dstAddr? op st.elemLoads st.invLoads &&
              hdrLive.size == ns && exitLive.size == ns &&
              st.written.size == ns && st.slots.size == ns &&
              memLimInvariant lim st.written ns &&
              memBitOpInvariant st.written ns op &&
              allBelow ns (fun v =>
                !(st.written.getD v false) || v == sIdx.toNat ||
                  (!(hdrLive.getD v false) && !(exitLive.getD v false))) then
            some {
              width := w
              op := op
              dst? := st.dstAddr?
              sIdx := sIdx
              lim := lim
              inclusive := inclusive
              idx32 := idx32
              headerOff := hdr
              bodyOff := bodyOff
              exitOff := exitOff
              isRotated := isRotated }
          else none
    | _, _ => none

/-- Step a rotated latch symbolically on `stBody`. -/
@[expose] public def stepBitRotLatchSym (linfo : MemRotLatchInfo) (stBody : BitSymState) :
    Option BitSymState :=
  if linfo.isIncJlt then
    if stBody.slots.getD linfo.sIdx.toNat .unk == .inv (.slot linfo.sIdx) then
      stBody.setSlot linfo.sIdx (.nextIdx linfo.sIdx false)
    else none
  else
    match linfo.hCmp? with
    | none => some stBody
    | some hc => stBody.setSlot hc .unk

/-- Try a list of top-tested header candidates at `hdr`. -/
@[expose] public def tryBitHeaders (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (hdr : Nat) : List MemHeaderInfo → Option MemBitKernelDesc
  | [] => none
  | hinfo :: rest =>
    let initSt := initBitSymState fn.numSlots.toNat hinfo.hCmp?
    match evalBitBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size
        hinfo.bodyOff initSt with
    | some st =>
      match validateBitState fn liveIn hdr hinfo.bodyOff hinfo.exitOff hinfo.sIdx
          hinfo.lim hinfo.inclusive false hinfo.hCmp? st with
      | some desc => some desc
      | none => tryBitHeaders fn slice liveIn hdr rest
    | none => tryBitHeaders fn slice liveIn hdr rest

/-- Decidable recognizer & validator for a candidate `MemBitKernel` loop at offset `hdr` inside `fn`
(reuses `matchMemHeaders?` and `findMemRotLatchAux` from `MemKernel`). -/
@[expose] public def checkMemBitKernelAt (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (hdr : Nat) : Option MemBitKernelDesc :=
  let _ := fns
  let ns := fn.numSlots.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size then none
  else
    let cands := matchMemHeaders? fn.entry.toNat slice hdr
    match tryBitHeaders fn slice liveIn hdr cands with
    | some desc => some desc
    | none =>
      match findMemRotLatchAux fn.entry.toNat slice hdr (slice.size - hdr) hdr with
      | none => none
      | some linfo =>
        let initSt := initBitSymState ns none
        match evalBitBody fn.entry.toNat slice linfo.sIdx linfo.latchOff true
            slice.size hdr initSt with
        | none => none
        | some stBody =>
          match stepBitRotLatchSym linfo stBody with
          | none => none
          | some stEnd =>
            validateBitState fn liveIn hdr hdr linfo.exitOff linfo.sIdx
              linfo.lim linfo.inclusive true linfo.hCmp? stEnd

/-- Fast linear filter checking whether an instruction can appear in a `MemBitKernel` (`w4`/`w8`
store or `w4`/`w8` load for scan). -/
@[inline] public def isMemBitTriggerInstr : Instr → Bool
  | .st4 .. | .st8 .. | .st4x .. | .st8d ..
  | .ld4 .. | .ld8 .. | .ld4x .. | .ld8d .. => true
  | _ => false

private def recognizeFnMemBitLoop (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) : Nat → Nat → Array MemBitKernelDesc → Array MemBitKernelDesc
  | 0, _, acc => acc
  | n + 1, hdr, acc =>
    let acc' := match checkMemBitKernelAt fns fn slice liveIn hdr with
      | none => acc
      | some desc => acc.push desc
    recognizeFnMemBitLoop fns fn slice liveIn n (hdr + 1) acc'

/-- Discover and validate all generic `MemBitKernel` loops in function `fn`. -/
public def recognizeFnMemBitKernels (P : Prog) (fn : FnInfo) : Array MemBitKernelDesc :=
  let slice := extractSlice P.code fn
  if !slice.any isMemBitTriggerInstr then #[]
  else
    let liveIn := computeLiveHints P.fns fn slice
    if !checkFnLive P.fns fn slice liveIn then #[]
    else recognizeFnMemBitLoop P.fns fn slice liveIn slice.size 0 #[]

private def pushFnDescs (fnIdx : Nat) (ds : Array MemBitKernelDesc) :
    Nat → Array (Nat × MemBitKernelDesc) → Array (Nat × MemBitKernelDesc)
  | 0, acc => acc
  | n + 1, acc => pushFnDescs fnIdx ds n (acc.push (fnIdx, ds[ds.size - 1 - n]!))

private def recognizeProgMemBitLoop (P : Prog) :
    Nat → Nat → Array (Nat × MemBitKernelDesc) → Array (Nat × MemBitKernelDesc)
  | 0, _, acc => acc
  | n + 1, fnIdx, acc =>
    let ds := recognizeFnMemBitKernels P P.fns[fnIdx]!
    recognizeProgMemBitLoop P n (fnIdx + 1) (pushFnDescs fnIdx ds ds.size acc)

/-- Discover and validate all generic `MemBitKernel` loops across program `P`. -/
public def recognizeProgMemBitKernels (P : Prog) : Array (Nat × MemBitKernelDesc) :=
  recognizeProgMemBitLoop P P.fns.size 0 #[]

/-! ## 6. Side-Table Liveness & Validation Helpers (Wave-2 `Pack64` Interface) -/

/-- Check that every frame slot read by `execMemBitKernelHi` is live in `row`. -/
@[expose] public def memBitDescSlotsLive (row : Array Bool) (d : MemBitKernelDesc) : Bool :=
  row.getD d.sIdx.toNat false &&
    (match d.lim with | .imm _ => true | .slot sL => row.getD sL.toNat false) &&
    (match d.dst? with | none => true | some dst => bitAddrSlotsLive row dst) &&
    match d.op with
    | .memcpy src => bitAddrSlotsLive row src
    | .bitUnary _ src mask => bitAddrSlotsLive row src && invExprSlotsLive row mask
    | .bitBinary _ srcA srcB => bitAddrSlotsLive row srcA && bitAddrSlotsLive row srcB
    | .bitScan _ arr arg _ => bitAddrSlotsLive row arr && invExprSlotsLive row arg

/-- Validate an array of `(fnIdx, MemBitKernelDesc)` side-table entries against `P`. -/
@[expose] public def checkMemBitSideTable (P : Prog) (entries : Array (Nat × MemBitKernelDesc)) :
    Bool :=
  allBelow entries.size fun i =>
    let (fnIdx, d) := entries.getD i (0, default)
    match P.fns[fnIdx]? with
    | none => false
    | some fn =>
      let slice := extractSlice P.code fn
      let liveIn := computeLiveHints P.fns fn slice
      checkFnLive P.fns fn slice liveIn &&
        checkMemBitKernelAt P.fns fn slice liveIn d.headerOff == some d &&
        memBitDescSlotsLive (liveIn.getD d.headerOff #[]) d

/-! ## 7. Pure Helper Lemmas for `MemBitKernelLemmas` -/

/-- `evalInvExpr` is unchanged by any store whose modified byte range `[off, off + w.bytes)` is
disjoint from every `.load8` address in `e`. -/
public theorem evalInvExpr_store_disj {getSlot : Slot → Option UInt64} {mem : ByteArray}
    {w : MemWidth} {off : USize} {val dstStart byteLen : UInt64}
    (hmem : mem.size < USize.size) (hfit : off.toNat + w.bytes ≤ mem.size)
    (hinRange : dstStart.toNat ≤ off.toNat ∧ off.toNat + w.bytes ≤ dstStart.toNat + byteLen.toNat)
    (hdstFit : dstStart.toNat + byteLen.toNat ≤ mem.size)
    {e : InvExpr} (hdisj : invExprDisjRange getSlot dstStart byteLen e = true) :
    evalInvExpr getSlot (storeWidthBA w mem off val hfit hmem)
        (storeWidthBA_size w mem off val hfit hmem ▸ hmem) e =
      evalInvExpr getSlot mem hmem e := by
  induction e with
  | slot _ | const _ => rfl
  | mulI e imm mask ih =>
    dsimp only [invExprDisjRange] at hdisj; dsimp only [evalInvExpr]; rw [ih hdisj]
  | subI e imm mask ih =>
    dsimp only [invExprDisjRange] at hdisj; dsimp only [evalInvExpr]; rw [ih hdisj]
  | addI e imm mask ih =>
    dsimp only [invExprDisjRange] at hdisj; dsimp only [evalInvExpr]; rw [ih hdisj]
  | load8 sPtr disp =>
    dsimp only [invExprDisjRange] at hdisj; dsimp only [evalInvExpr]
    cases hg : getSlot sPtr with
    | none => rfl
    | some b =>
      rw [hg] at hdisj; dsimp only at hdisj ⊢
      have hszEq : (storeWidthBA w mem off val hfit hmem).size = mem.size :=
        storeWidthBA_size w mem off val hfit hmem
      simp only [hszEq]
      by_cases h1 : (b ≤ mem.size.toUInt64 && disp ≤ mem.size.toUInt64 - b) = true
      · rw [dite_eq_left h1, dite_eq_left h1]
        by_cases h2 : 8 ≤ mem.size.toUInt64 - (b + disp)
        · rw [dite_eq_left h2, dite_eq_left h2]; congr 1
          obtain ⟨_, haUsz, haFit⟩ := invLoad8_bounds hmem h1 h2
          have hmem64 : mem.size < 2 ^ 64 := Nat.lt_of_lt_of_le hmem USize.size_le
          have hdisjNat :
              dstStart.toNat + byteLen.toNat ≤ (b + disp).toNat ∨
              (b + disp).toNat + 8 ≤ dstStart.toNat := by
            rcases (Bool.or_eq_true _ _).mp hdisj with hd1 | hd2
            · left
              have hle : (dstStart + byteLen).toNat ≤ (b + disp).toNat := of_decide_eq_true hd1
              rw [UInt64.toNat_add, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hdstFit hmem64)] at hle
              exact hle
            · right
              have hle : (b + disp + 8).toNat ≤ dstStart.toNat := of_decide_eq_true hd2
              rw [UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl,
                Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt haFit hmem64)] at hle
              exact hle
          have hbyteEq : ∀ (k : Nat) (hk : k < 8),
              (storeWidthBA w mem off val hfit hmem)[(b + disp).toUSize.toNat + k]'(hszEq.symm ▸
                Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (haUsz.symm ▸ haFit)) =
              mem[(b + disp).toUSize.toNat + k]'(
                Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (haUsz.symm ▸ haFit)) :=
            fun k hk => by
              rw [storeWidthBA_getElem]
              have hnot : ¬ (off.toNat ≤ (b + disp).toUSize.toNat + k ∧
                  (b + disp).toUSize.toNat + k < off.toNat + w.bytes) := fun ⟨hlo, hhi⟩ => by
                rw [haUsz] at hlo hhi
                rcases hdisjNat with hd1 | hd2
                · exact Nat.not_lt_of_ge
                    (Nat.le_trans hinRange.2 (Nat.le_trans hd1 (Nat.le_add_right _ _))) hhi
                · exact Nat.not_lt_of_ge (Nat.le_trans hd2 hinRange.1)
                    (Nat.lt_of_le_of_lt hlo (Nat.add_lt_add_left hk _))
              rw [ite_eq_right hnot]
          have hbyteEq0 := hbyteEq 0 (by decide)
          simp only [Nat.add_zero] at hbyteEq0
          unfold ld8
          rw [ByteArray.ugetUInt64LE_eq_bytes, ByteArray.ugetUInt64LE_eq_bytes,
            hbyteEq0, hbyteEq 1 (by decide), hbyteEq 2 (by decide), hbyteEq 3 (by decide),
            hbyteEq 4 (by decide), hbyteEq 5 (by decide), hbyteEq 6 (by decide),
            hbyteEq 7 (by decide)]
        · rw [dite_eq_right h2, dite_eq_right h2]
      · rw [dite_eq_right h1, dite_eq_right h1]

/-- `membitUnaryLoopCore` preserves `mem.size`. -/
public theorem membitUnaryLoopCore_size (w : MemWidth) (op : BitOp) (mask : UInt64)
    (dstOff srcOff : USize) (rem : Nat) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstOff.toNat + rem * w.bytes ≤ mem.size)
    (hfitS : srcOff.toNat + rem * w.bytes ≤ mem.size) :
    (membitUnaryLoopCore w op mask dstOff srcOff rem mem hsz hfitD hfitS).size = mem.size := by
  unfold membitUnaryLoopCore membitUnaryLoopUSize
  exact membitUnaryGo_size w op mask w.bytes.toUSize (memWidth_bytes_toUSize w) rem dstOff srcOff
    rem.toUSize mem _ (bit_rem_lt_usize hsz hfitD).2

/-- `membitBinaryLoopCore` preserves `mem.size`. -/
public theorem membitBinaryLoopCore_size (w : MemWidth) (op : BitOp)
    (dstOff srcAOff srcBOff : USize) (rem : Nat) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstOff.toNat + rem * w.bytes ≤ mem.size)
    (hfitA : srcAOff.toNat + rem * w.bytes ≤ mem.size)
    (hfitB : srcBOff.toNat + rem * w.bytes ≤ mem.size) :
    (membitBinaryLoopCore w op dstOff srcAOff srcBOff rem mem hsz hfitD hfitA hfitB).size =
      mem.size := by
  unfold membitBinaryLoopCore membitBinaryLoopUSize
  exact membitBinaryGo_size w op w.bytes.toUSize (memWidth_bytes_toUSize w) rem dstOff srcAOff
    srcBOff rem.toUSize mem _ (bit_rem_lt_usize hsz hfitD).2

/-- `evalBitAddr` matches `evalMemAddr` for the same `(base, off, off?, off32, disp)`. -/
public theorem evalBitAddr_eq_evalMemAddr (w : MemWidth) (spec : BitAddrSpec)
    (base off idx : UInt64) (sB : Slot) (sO? : Option Slot) (hsO : sO?.isSome = spec.off?.isSome) :
    evalBitAddr w spec base off idx =
      evalMemAddr w { sBase := sB, sOff? := sO?, off32 := spec.off32, disp := spec.disp }
        base off idx := by
  unfold evalBitAddr evalMemAddr
  cases h1 : spec.off? <;> cases h2 : sO? <;> simp [h1, h2] at hsO ⊢

private theorem mb_setBang_size {α : Type} (a : Array α) (i : Nat) (v : α) :
    (a.set! i v).size = a.size := by
  unfold Array.set! Array.setIfInBounds
  by_cases h : i < a.size
  · rw [dite_eq_left h, Array.size_set]
  · rw [dite_eq_right h]

/-- `BitSymState.setSlot` basic size/lookup properties. -/
public theorem bitSetSlot_props {st st' : BitSymState} {d : Slot} {v : BitSymVal} {ns : Nat}
    (hsz : st.slots.size = ns ∧ st.written.size = ns ∧ st.writtenPreScan.size = ns)
    (hs : st.setSlot d v = some st') :
    d.toNat < ns ∧
    st'.slots.size = ns ∧ st'.written.size = ns ∧ st'.writtenPreScan.size = ns ∧
    st'.stored = st.stored ∧ st'.scanned = st.scanned ∧
    st'.elemLoads = st.elemLoads ∧ st'.invLoads = st.invLoads ∧
    st'.width? = st.width? ∧ st'.dstAddr? = st.dstAddr? ∧ st'.op? = st.op? ∧
    (∀ j, st'.slots.getD j .unk = if j = d.toNat then v else st.slots.getD j .unk) ∧
    (∀ j, st'.written.getD j false = if j = d.toNat then true else st.written.getD j false) ∧
    (∀ j, st'.writtenPreScan.getD j false =
      if st.scanned then st.writtenPreScan.getD j false
      else if j = d.toNat then true else st.writtenPreScan.getD j false) := by
  unfold BitSymState.setSlot at hs
  by_cases hc : (d.toNat < st.slots.size && st.slots.size == st.written.size &&
      st.slots.size == st.writtenPreScan.size) = true
  · rw [ite_eq_left hc] at hs; injection hs with hst'; subst hst'
    have hdLtS : d.toNat < st.slots.size :=
      of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hc).1).1
    have hd : d.toNat < ns := by omega
    refine ⟨hd, (mb_setBang_size ..).trans hsz.1, (mb_setBang_size ..).trans hsz.2.1,
      (by cases st.scanned; exact (mb_setBang_size ..).trans hsz.2.2; exact hsz.2.2),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun j => array_getD_setBang st.slots d.toNat j v .unk hdLtS,
      fun j => array_getD_setBang st.written d.toNat j true false (hsz.2.1.symm ▸ hd),
      fun j => by
        cases hsc : st.scanned with
        | true => rfl
        | false =>
          dsimp only
          exact array_getD_setBang st.writtenPreScan d.toNat j true false (hsz.2.2.symm ▸ hd)⟩
  · rw [ite_eq_right hc] at hs; cases hs

end LeanQbe.T.FastInterp
