/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.Mem
public import LeanQbe.T.FastInterp.Frame
public import LeanQbe.T.FastInterp.Fuse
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

@[expose] public section

/-! ## 1. Kernel Descriptor & Invariant Expressions -/

/-- Loop-invariant 64-bit value expression resolved once at loop entry. -/
inductive InvExpr where
  | slot (s : Slot)
  | const (c : UInt64)
  | mulI (e : InvExpr) (imm mask : UInt64)
  | subI (e : InvExpr) (imm mask : UInt64)
  | addI (e : InvExpr) (imm mask : UInt64)
  | load8 (sPtr : Slot) (disp : UInt64)
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Indexed memory address using loop-invariant `InvExpr` base and optional element offset:
`addr(idx) = base + (((off + idx) &&& offMask) <<< w.shift) + disp`. -/
structure BitAddrSpec where
  base : InvExpr
  off? : Option InvExpr := none
  off32 : Bool := false
  disp : UInt64 := 0
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Word-wise bitwise binary operator (`and`, `or`, `xor`). -/
inductive BitOp where
  | and
  | or
  | xor
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Evaluate a `BitOp` on two `UInt64` words. -/
@[inline] def evalBitOp : BitOp → UInt64 → UInt64 → UInt64
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b

/-- Early-exit predicate for a word-wise bitwise scan loop. -/
inductive BitScanPred where
  | andNz
  | andZero
  | eqVal
  | neVal
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Evaluate a `BitScanPred` on loaded element `v` and invariant argument `arg`. -/
@[inline] def evalBitScanPred : BitScanPred → UInt64 → UInt64 → Bool
  | .andNz, v, arg => (v &&& arg) != 0
  | .andZero, v, arg => (v &&& arg) == 0
  | .eqVal, v, arg => v == arg
  | .neVal, v, arg => v != arg

/-- Operation performed by each iteration of a `MemBitKernel` loop. -/
inductive MemBitOp where
  | memcpy (src : BitAddrSpec)
  | bitUnary (op : BitOp) (src : BitAddrSpec) (mask : InvExpr)
  | bitBinary (op : BitOp) (srcA srcB : BitAddrSpec)
  | bitScan (pred : BitScanPred) (arr : BitAddrSpec) (arg : InvExpr) (foundOff : Nat)
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Canonical classification of `MemBitKernel` operations. -/
inductive MemBitKind where
  | memcpy4 | memcpy8
  | membitUnary4 | membitUnary8
  | membitBinary4 | membitBinary8
  | membitScan4 | membitScan8
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Exit branch taken by `MemBitKernel`. -/
inductive MemBitExit where
  | done
  | found
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Verified word-copy / word-wise bitwise loop descriptor for a function `fn`. -/
structure MemBitKernelDesc where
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
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Classify a `MemBitKernelDesc` into its canonical kind. -/
@[inline] def MemBitKernelDesc.kind (d : MemBitKernelDesc) : MemBitKind :=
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
@[inline] def MemBitKernelDesc.targetOff (d : MemBitKernelDesc) : MemBitExit → Nat
  | .done => d.exitOff
  | .found =>
    match d.op with
    | .bitScan _ _ _ fOff => fOff
    | _ => d.exitOff

/-- Evaluate a `BitAddrSpec` given already-resolved `base` and `off` values. -/
@[inline] def evalBitAddr (w : MemWidth) (spec : BitAddrSpec)
    (base off idx : UInt64) : UInt64 :=
  let elemIdx : UInt64 := match spec.off? with
    | none => idx
    | some _ => if spec.off32 then (off + idx) &&& 0xffffffff else off + idx
  base + (elemIdx <<< w.shift.toUInt64) + spec.disp

/-! ## 2. `InvExpr` Evaluation & Disjointness Guards -/

/-- Check that every slot referenced by `e` is `< ns` and unwritten in `written`. -/
def invExprInvariant (written : Array Bool) (ns : Nat) : InvExpr → Bool
  | .slot s => s.toNat < ns && !(written.getD s.toNat false)
  | .const _ => true
  | .mulI e _ _ | .subI e _ _ | .addI e _ _ => invExprInvariant written ns e
  | .load8 sPtr _ => sPtr.toNat < ns && !(written.getD sPtr.toNat false)

/-- Check that all slots referenced by `e` are live in `row`. -/
def invExprSlotsLive (row : Array Bool) : InvExpr → Bool
  | .slot s => row.getD s.toNat false
  | .const _ => true
  | .mulI e _ _ | .subI e _ _ | .addI e _ _ => invExprSlotsLive row e
  | .load8 sPtr _ => row.getD sPtr.toNat false

/-- Check `BitAddrSpec` invariance. -/
def bitAddrInvariant (written : Array Bool) (ns : Nat) (addr : BitAddrSpec) : Bool :=
  invExprInvariant written ns addr.base &&
    match addr.off? with
    | none => true
    | some e => invExprInvariant written ns e

/-- Check `BitAddrSpec` slot liveness. -/
def bitAddrSlotsLive (row : Array Bool) (addr : BitAddrSpec) : Bool :=
  invExprSlotsLive row addr.base &&
    match addr.off? with
    | none => true
    | some e => invExprSlotsLive row e

/-- Evaluate an `InvExpr` against a slot reader `getSlot` and memory `mem`.
Returns `none` iff a slot is out of bounds or a `.load8` address is out of bounds / wraps. -/
def evalInvExpr (getSlot : Slot → Option UInt64) (mem : ByteArray)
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
          have hfit : addr.toUSize.toNat + 7 < mem.size := by
            have husz : USize.size ≤ 2 ^ 64 := USize.size_le
            have hszNat : sz.toNat = mem.size := by
              change (UInt64.ofNat mem.size).toNat = mem.size
              rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
            have hbNat : b.toNat ≤ mem.size := by rw [← hszNat]; exact h1.1
            have hsubB : (sz - b).toNat = mem.size - b.toNat := by
              rw [UInt64.toNat_sub_of_le _ _ h1.1, hszNat]
            have hdNat : disp.toNat ≤ mem.size - b.toNat := by rw [← hsubB]; exact h1.2
            have haNat : addr.toNat = b.toNat + disp.toNat := by
              rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
            have haLe : addr ≤ sz := by rw [UInt64.le_iff_toNat_le, haNat, hszNat]; omega
            have hsubA : (sz - addr).toNat = mem.size - addr.toNat := by
              rw [UInt64.toNat_sub_of_le _ _ haLe, hszNat]
            have h8 : 8 ≤ mem.size - addr.toNat := by
              have : (8 : UInt64).toNat ≤ (sz - addr).toNat := h2
              rwa [hsubA] at this
            have huszEq : addr.toUSize.toNat = addr.toNat := by
              have hsz2 : mem.size < 2 ^ System.Platform.numBits := hmem
              rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (by omega)]
            omega
          some (ld8 mem addr.toUSize hfit hmem)
        else none
      else none

/-- Strict disjointness check for every `.load8` address in `e` against
`[dstStart, dstStart + byteLen)`. Assumes `dstStart + byteLen ≤ mem.size` and every `.load8` has
`addr + 8 ≤ mem.size`. -/
def invExprDisjRange (getSlot : Slot → Option UInt64) (dstStart byteLen : UInt64) :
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
def bitAddrDisjRange (getSlot : Slot → Option UInt64) (dstStart byteLen : UInt64)
    (addr : BitAddrSpec) : Bool :=
  invExprDisjRange getSlot dstStart byteLen addr.base &&
    match addr.off? with
    | none => true
    | some e => invExprDisjRange getSlot dstStart byteLen e

/-- Closure-free borrowed-`hi`/`mem` version of `evalInvExpr`. -/
def evalInvExprHi (hi : @& ByteArray) (hhi : hi.size < USize.size) (mem : @& ByteArray)
    (hmem : mem.size < USize.size) : (@& InvExpr) → Option UInt64
  | .slot s => memReadSlot hi hhi s
  | .const c => some c
  | .mulI e imm mask =>
    match evalInvExprHi hi hhi mem hmem e with
    | none => none
    | some v => some ((v * imm) &&& mask)
  | .subI e imm mask =>
    match evalInvExprHi hi hhi mem hmem e with
    | none => none
    | some v => some ((v - imm) &&& mask)
  | .addI e imm mask =>
    match evalInvExprHi hi hhi mem hmem e with
    | none => none
    | some v => some ((v + imm) &&& mask)
  | .load8 sPtr disp =>
    match memReadSlot hi hhi sPtr with
    | none => none
    | some b =>
      let sz := mem.size.toUInt64
      if h1 : b ≤ sz && disp ≤ sz - b then
        let addr := b + disp
        if h2 : 8 ≤ sz - addr then
          have hfit : addr.toUSize.toNat + 7 < mem.size := by
            have husz : USize.size ≤ 2 ^ 64 := USize.size_le
            have hszNat : sz.toNat = mem.size := by
              change (UInt64.ofNat mem.size).toNat = mem.size
              rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
            have hbNat : b.toNat ≤ mem.size := by rw [← hszNat]; exact h1.1
            have hsubB : (sz - b).toNat = mem.size - b.toNat := by
              rw [UInt64.toNat_sub_of_le _ _ h1.1, hszNat]
            have hdNat : disp.toNat ≤ mem.size - b.toNat := by rw [← hsubB]; exact h1.2
            have haNat : addr.toNat = b.toNat + disp.toNat := by
              rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
            have haLe : addr ≤ sz := by rw [UInt64.le_iff_toNat_le, haNat, hszNat]; omega
            have hsubA : (sz - addr).toNat = mem.size - addr.toNat := by
              rw [UInt64.toNat_sub_of_le _ _ haLe, hszNat]
            have h8 : 8 ≤ mem.size - addr.toNat := by
              have : (8 : UInt64).toNat ≤ (sz - addr).toNat := h2
              rwa [hsubA] at this
            have huszEq : addr.toUSize.toNat = addr.toNat := by
              have hsz2 : mem.size < 2 ^ System.Platform.numBits := hmem
              rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (by omega)]
            omega
          some (ld8 mem addr.toUSize hfit hmem)
        else none
      else none

/-- Closure-free borrowed-`hi` version of `invExprDisjRange`. -/
def invExprDisjHi (hi : @& ByteArray) (hhi : hi.size < USize.size)
    (dstStart byteLen : UInt64) : (@& InvExpr) → Bool
  | .slot _ | .const _ => true
  | .mulI e _ _ | .subI e _ _ | .addI e _ _ => invExprDisjHi hi hhi dstStart byteLen e
  | .load8 sPtr disp =>
    match memReadSlot hi hhi sPtr with
    | none => false
    | some b =>
      let addr := b + disp
      decide (dstStart + byteLen ≤ addr) || decide (addr + 8 ≤ dstStart)

/-- Closure-free borrowed-`hi` version of `bitAddrDisjRange`. -/
@[inline] def bitAddrDisjHi (hi : @& ByteArray) (hhi : hi.size < USize.size)
    (dstStart byteLen : UInt64) (addr : @& BitAddrSpec) : Bool :=
  invExprDisjHi hi hhi dstStart byteLen addr.base &&
    match addr.off? with
    | none => true
    | some e => invExprDisjHi hi hhi dstStart byteLen e

/-- Closure-free borrowed-`hi`/`mem` version of `evalBitAddrSpec?`. -/
@[inline] def evalBitAddrSpecHi (hi : @& ByteArray) (hhi : hi.size < USize.size)
    (mem : @& ByteArray) (hmem : mem.size < USize.size) (spec : @& BitAddrSpec) :
    Option (UInt64 × UInt64) :=
  match evalInvExprHi hi hhi mem hmem spec.base with
  | none => none
  | some b =>
    match spec.off? with
    | none => some (b, 0)
    | some eOff =>
      match evalInvExprHi hi hhi mem hmem eOff with
      | none => none
      | some o => some (b, o)

private theorem evalInvExprHi_eq (hi : ByteArray) (hhi : hi.size < USize.size)
    (mem : ByteArray) (hmem : mem.size < USize.size) (e : InvExpr) :
    evalInvExprHi hi hhi mem hmem e = evalInvExpr (memReadSlot hi hhi) mem hmem e := by
  induction e with
  | slot _ | const _ | load8 _ _ => rfl
  | mulI _ _ _ ih | subI _ _ _ ih | addI _ _ _ ih =>
    simp only [evalInvExprHi, evalInvExpr, ih]

private theorem invExprDisjHi_eq (hi : ByteArray) (hhi : hi.size < USize.size)
    (dstStart byteLen : UInt64) (e : InvExpr) :
    invExprDisjHi hi hhi dstStart byteLen e =
      invExprDisjRange (memReadSlot hi hhi) dstStart byteLen e := by
  induction e with
  | slot _ | const _ | load8 _ _ => rfl
  | mulI _ _ _ ih | subI _ _ _ ih | addI _ _ _ ih =>
    simp only [invExprDisjHi, invExprDisjRange, ih]

private theorem bitAddrDisjHi_eq (hi : ByteArray) (hhi : hi.size < USize.size)
    (dstStart byteLen : UInt64) (addr : BitAddrSpec) :
    bitAddrDisjHi hi hhi dstStart byteLen addr =
      bitAddrDisjRange (memReadSlot hi hhi) dstStart byteLen addr := by
  unfold bitAddrDisjHi bitAddrDisjRange
  cases addr.off? <;> simp [invExprDisjHi_eq]

/-! ## 3. Zero-Bounds-Check Pure-Lean Bitwise Update & Bitwise Scan Cores -/

/-- Zero-bounds-check tail-recursive word-wise unary bitwise update:
`dst[k] := evalBitOp op (src[k]) mask` for `k = 0 .. rem-1`. -/
@[specialize 1 2]
def membitUnaryLoopCore (w : MemWidth) (op : BitOp) (mask : UInt64)
    (dstOff srcOff : USize) (rem : Nat) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstOff.toNat + rem * w.bytes ≤ mem.size)
    (hfitS : srcOff.toNat + rem * w.bytes ≤ mem.size) : ByteArray :=
  match rem with
  | 0 => mem
  | rem' + 1 =>
    have hmul : (rem' + 1) * w.bytes = rem' * w.bytes + w.bytes := Nat.succ_mul rem' w.bytes
    let v := loadWidthBA w mem srcOff (by omega) hsz
    let res := evalBitOp op v mask
    let mem' := storeWidthBA w mem dstOff res (by omega) hsz
    have hmem' : mem'.size = mem.size := storeWidthBA_size w mem dstOff res (by omega) hsz
    let step : USize := w.bytes.toUSize
    have hstepNat : step.toNat = w.bytes := by
      have h32 : 2 ^ 32 ≤ USize.size := USize.le_size
      have hw : w.bytes ≤ 8 := by cases w <;> decide
      change w.bytes % USize.size = w.bytes; exact Nat.mod_eq_of_lt (by omega)
    have hsz2 : mem.size < 2 ^ System.Platform.numBits := hsz
    have hw : 1 ≤ w.bytes := by cases w <;> decide
    have haddD : (dstOff + step).toNat = dstOff.toNat + w.bytes := by
      rw [USize.toNat_add, hstepNat, Nat.mod_eq_of_lt (by omega)]
    have haddS : (srcOff + step).toNat = srcOff.toNat + w.bytes := by
      rw [USize.toNat_add, hstepNat, Nat.mod_eq_of_lt (by omega)]
    membitUnaryLoopCore w op mask (dstOff + step) (srcOff + step) rem' mem' (hmem' ▸ hsz)
      (by rw [haddD, hmem']; omega) (by rw [haddS, hmem']; omega)

/-- Zero-bounds-check tail-recursive word-wise binary bitwise update:
`dst[k] := evalBitOp op (srcA[k]) (srcB[k])` for `k = 0 .. rem-1`. -/
@[specialize 1 2]
def membitBinaryLoopCore (w : MemWidth) (op : BitOp)
    (dstOff srcAOff srcBOff : USize) (rem : Nat) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstOff.toNat + rem * w.bytes ≤ mem.size)
    (hfitA : srcAOff.toNat + rem * w.bytes ≤ mem.size)
    (hfitB : srcBOff.toNat + rem * w.bytes ≤ mem.size) : ByteArray :=
  match rem with
  | 0 => mem
  | rem' + 1 =>
    have hmul : (rem' + 1) * w.bytes = rem' * w.bytes + w.bytes := Nat.succ_mul rem' w.bytes
    let vA := loadWidthBA w mem srcAOff (by omega) hsz
    let vB := loadWidthBA w mem srcBOff (by omega) hsz
    let res := evalBitOp op vA vB
    let mem' := storeWidthBA w mem dstOff res (by omega) hsz
    have hmem' : mem'.size = mem.size := storeWidthBA_size w mem dstOff res (by omega) hsz
    let step : USize := w.bytes.toUSize
    have hstepNat : step.toNat = w.bytes := by
      have h32 : 2 ^ 32 ≤ USize.size := USize.le_size
      have hw : w.bytes ≤ 8 := by cases w <;> decide
      change w.bytes % USize.size = w.bytes; exact Nat.mod_eq_of_lt (by omega)
    have hsz2 : mem.size < 2 ^ System.Platform.numBits := hsz
    have hw : 1 ≤ w.bytes := by cases w <;> decide
    have haddD : (dstOff + step).toNat = dstOff.toNat + w.bytes := by
      rw [USize.toNat_add, hstepNat, Nat.mod_eq_of_lt (by omega)]
    have haddA : (srcAOff + step).toNat = srcAOff.toNat + w.bytes := by
      rw [USize.toNat_add, hstepNat, Nat.mod_eq_of_lt (by omega)]
    have haddB : (srcBOff + step).toNat = srcBOff.toNat + w.bytes := by
      rw [USize.toNat_add, hstepNat, Nat.mod_eq_of_lt (by omega)]
    membitBinaryLoopCore w op (dstOff + step) (srcAOff + step) (srcBOff + step) rem' mem'
      (hmem' ▸ hsz) (by rw [haddD, hmem']; omega) (by rw [haddA, hmem']; omega)
      (by rw [haddB, hmem']; omega)

/-- Zero-bounds-check tail-recursive word-wise bitwise scan:
returns `some k` for the smallest `0 ≤ k < rem` where `evalBitScanPred pred arr[k] arg = true`,
or `none` if no element matches. -/
@[specialize 1 2]
def membitScanLoopCore (w : MemWidth) (pred : BitScanPred) (arg : UInt64)
    (arrOff : USize) (done rem : Nat) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfit : arrOff.toNat + rem * w.bytes ≤ mem.size) : Option Nat :=
  match rem with
  | 0 => none
  | rem' + 1 =>
    have hmul : (rem' + 1) * w.bytes = rem' * w.bytes + w.bytes := Nat.succ_mul rem' w.bytes
    let v := loadWidthBA w mem arrOff (by omega) hsz
    if evalBitScanPred pred v arg then
      some done
    else
      let step : USize := w.bytes.toUSize
      have hstepNat : step.toNat = w.bytes := by
        have h32 : 2 ^ 32 ≤ USize.size := USize.le_size
        have hw : w.bytes ≤ 8 := by cases w <;> decide
        change w.bytes % USize.size = w.bytes; exact Nat.mod_eq_of_lt (by omega)
      have hsz2 : mem.size < 2 ^ System.Platform.numBits := hsz
      have hw : 1 ≤ w.bytes := by cases w <;> decide
      have haddA : (arrOff + step).toNat = arrOff.toNat + w.bytes := by
        rw [USize.toNat_add, hstepNat, Nat.mod_eq_of_lt (by omega)]
      membitScanLoopCore w pred arg (arrOff + step) (done + 1) rem' mem hsz
        (by rw [haddA]; omega)

/-! ## 4. Concrete Flat-`ByteArray` & Abstract-Frame Execution -/

/-- Resolve `(baseVal, offVal)` of a `BitAddrSpec` using `evalInvExpr`. -/
@[inline] def evalBitAddrSpec? (getSlot : Slot → Option UInt64) (mem : ByteArray)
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

private theorem evalBitAddrSpecHi_eq (hi : ByteArray) (hhi : hi.size < USize.size)
    (mem : ByteArray) (hmem : mem.size < USize.size) (spec : BitAddrSpec) :
    evalBitAddrSpecHi hi hhi mem hmem spec =
      evalBitAddrSpec? (memReadSlot hi hhi) mem hmem spec := by
  unfold evalBitAddrSpecHi evalBitAddrSpec?
  simp only [evalInvExprHi_eq]

/-- Generic execution engine parameterized by slot reader `getSlot` (shared by `execMemBitKernelHi`
and `execMemBitKernelFrame`). Returns `some (exit, idxFinal, mem')` on guard success, or `none`
for safe fallthrough to bytecode. -/
@[inline] def runMemBitCore (desc : MemBitKernelDesc) (getSlot : Slot → Option UInt64)
    (mem : ByteArray) : Option (MemBitExit × UInt64 × ByteArray) :=
  if hmem : mem.size < USize.size then
    let limOpt : Option UInt64 :=
      match desc.lim with
      | .imm v => some v
      | .slot s => getSlot s
    match getSlot desc.sIdx, limOpt with
    | some i0, some limVal =>
      match computeTripCount? i0 limVal desc.inclusive desc.idx32 desc.isRotated with
      | none => none
      | some (nU64, iEnd) =>
        if nU64 == 0 then
          some (.done, i0, mem)
        else
          let sz : UInt64 := mem.size.toUInt64
          let byteLen : UInt64 := nU64 <<< desc.width.shift.toUInt64
          match desc.op with
          | .bitScan pred arr arg _ =>
            match evalBitAddrSpec? getSlot mem hmem arr, evalInvExpr getSlot mem hmem arg with
            | some (arrBase, arrOff), some argVal =>
              match harr : checkAddrRangeU64 sz desc.width i0 nU64 arrBase arrOff
                  arr.disp arr.off?.isSome arr.off32 with
              | none => none
              | some arrStart =>
                have hfitA : arrStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                  checkAddrRangeU64_fit hmem harr
                have hUszA : arrStart.toUSize.toNat = arrStart.toNat := by
                  have hsz2 : mem.size < 2 ^ System.Platform.numBits := hmem
                  rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (by omega)]
                match membitScanLoopCore desc.width pred argVal arrStart.toUSize 0 nU64.toNat
                    mem hmem (by rw [hUszA]; exact hfitA) with
                | some k => some (.found, i0 + UInt64.ofNat k, mem)
                | none => some (.done, iEnd, mem)
            | _, _ => none
          | .memcpy src =>
            match desc.dst? with
            | none => none
            | some dst =>
              match evalBitAddrSpec? getSlot mem hmem dst,
                    evalBitAddrSpec? getSlot mem hmem src with
              | some (dstBase, dstOff), some (srcBase, srcOff) =>
                match hdst : checkAddrRangeU64 sz desc.width i0 nU64 dstBase dstOff
                    dst.disp dst.off?.isSome dst.off32,
                      hsrc : checkAddrRangeU64 sz desc.width i0 nU64 srcBase srcOff
                    src.disp src.off?.isSome src.off32 with
                | some dstStart, some srcStart =>
                  if checkNoOverlapU64 dstStart srcStart byteLen &&
                      bitAddrDisjRange getSlot dstStart byteLen dst &&
                      bitAddrDisjRange getSlot dstStart byteLen src then
                    some (.done, iEnd, runMemCpy desc.width dstStart srcStart nU64.toNat mem)
                  else none
                | _, _ => none
              | _, _ => none
          | .bitUnary op src mask =>
            match desc.dst? with
            | none => none
            | some dst =>
              match evalBitAddrSpec? getSlot mem hmem dst,
                    evalBitAddrSpec? getSlot mem hmem src,
                    evalInvExpr getSlot mem hmem mask with
              | some (dstBase, dstOff), some (srcBase, srcOff), some maskVal =>
                match hdst : checkAddrRangeU64 sz desc.width i0 nU64 dstBase dstOff
                    dst.disp dst.off?.isSome dst.off32,
                      hsrc : checkAddrRangeU64 sz desc.width i0 nU64 srcBase srcOff
                    src.disp src.off?.isSome src.off32 with
                | some dstStart, some srcStart =>
                  if bitAddrDisjRange getSlot dstStart byteLen dst &&
                      bitAddrDisjRange getSlot dstStart byteLen src &&
                      invExprDisjRange getSlot dstStart byteLen mask then
                    have hfitD : dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                      checkAddrRangeU64_fit hmem hdst
                    have hfitS : srcStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                      checkAddrRangeU64_fit hmem hsrc
                    have hsz2 : mem.size < 2 ^ System.Platform.numBits := hmem
                    have hUszD : dstStart.toUSize.toNat = dstStart.toNat := by
                      rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (by omega)]
                    have hUszS : srcStart.toUSize.toNat = srcStart.toNat := by
                      rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (by omega)]
                    some (.done, iEnd, membitUnaryLoopCore desc.width op maskVal
                      dstStart.toUSize srcStart.toUSize nU64.toNat mem hmem
                      (by rw [hUszD]; exact hfitD) (by rw [hUszS]; exact hfitS))
                  else none
                | _, _ => none
              | _, _, _ => none
          | .bitBinary op srcA srcB =>
            match desc.dst? with
            | none => none
            | some dst =>
              match evalBitAddrSpec? getSlot mem hmem dst,
                    evalBitAddrSpec? getSlot mem hmem srcA,
                    evalBitAddrSpec? getSlot mem hmem srcB with
              | some (dstBase, dstOff), some (aBase, aOff), some (bBase, bOff) =>
                match hdst : checkAddrRangeU64 sz desc.width i0 nU64 dstBase dstOff
                    dst.disp dst.off?.isSome dst.off32,
                      hA : checkAddrRangeU64 sz desc.width i0 nU64 aBase aOff
                    srcA.disp srcA.off?.isSome srcA.off32,
                      hB : checkAddrRangeU64 sz desc.width i0 nU64 bBase bOff
                    srcB.disp srcB.off?.isSome srcB.off32 with
                | some dstStart, some aStart, some bStart =>
                  if bitAddrDisjRange getSlot dstStart byteLen dst &&
                      bitAddrDisjRange getSlot dstStart byteLen srcA &&
                      bitAddrDisjRange getSlot dstStart byteLen srcB then
                    have hfitD : dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                      checkAddrRangeU64_fit hmem hdst
                    have hfitA : aStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                      checkAddrRangeU64_fit hmem hA
                    have hfitB : bStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                      checkAddrRangeU64_fit hmem hB
                    have hsz2 : mem.size < 2 ^ System.Platform.numBits := hmem
                    have hUszD : dstStart.toUSize.toNat = dstStart.toNat := by
                      rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (by omega)]
                    have hUszA : aStart.toUSize.toNat = aStart.toNat := by
                      rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (by omega)]
                    have hUszB : bStart.toUSize.toNat = bStart.toNat := by
                      rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (by omega)]
                    some (.done, iEnd, membitBinaryLoopCore desc.width op
                      dstStart.toUSize aStart.toUSize bStart.toUSize nU64.toNat mem hmem
                      (by rw [hUszD]; exact hfitD) (by rw [hUszA]; exact hfitA)
                      (by rw [hUszB]; exact hfitB))
                  else none
                | _, _, _ => none
              | _, _, _ => none
    | _, _ => none
  else none

/-- Linear core outcome for `runMemBitHi` handing `mem` back on both paths without `Option`. -/
public inductive MemBitRunOut where
  | ok (ex : MemBitExit) (iEnd : UInt64) (mem : ByteArray)
  | fallback (mem : ByteArray)

/-- Convert `MemBitRunOut` back to `Option (MemBitExit × UInt64 × ByteArray)` for specs. -/
def MemBitRunOut.toOpt : MemBitRunOut → Option (MemBitExit × UInt64 × ByteArray)
  | .ok ex iEnd mem => some (ex, iEnd, mem)
  | .fallback _ => none

/-- Closure-free, linear-`mem`, borrowed-`hi` version of `runMemBitCore` for `execMemBitKernelHi`. -/
@[inline] def runMemBitHi (desc : @& MemBitKernelDesc) (hi : @& ByteArray)
    (hhi : hi.size < USize.size) (mem : ByteArray) : MemBitRunOut :=
  if hmem : mem.size < USize.size then
    let limOpt : Option UInt64 :=
      match desc.lim with
      | .imm v => some v
      | .slot s => memReadSlot hi hhi s
    match memReadSlot hi hhi desc.sIdx, limOpt with
    | some i0, some limVal =>
      match computeTripCount? i0 limVal desc.inclusive desc.idx32 desc.isRotated with
      | none => .fallback mem
      | some (nU64, iEnd) =>
        if nU64 == 0 then
          .ok .done i0 mem
        else
          let sz : UInt64 := mem.size.toUInt64
          let byteLen : UInt64 := nU64 <<< desc.width.shift.toUInt64
          match desc.op with
          | .bitScan pred arr arg _ =>
            match evalBitAddrSpecHi hi hhi mem hmem arr, evalInvExprHi hi hhi mem hmem arg with
            | some (arrBase, arrOff), some argVal =>
              match harr : checkAddrRangeU64 sz desc.width i0 nU64 arrBase arrOff
                  arr.disp arr.off?.isSome arr.off32 with
              | none => .fallback mem
              | some arrStart =>
                have hfitA : arrStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                  checkAddrRangeU64_fit hmem harr
                have hUszA : arrStart.toUSize.toNat = arrStart.toNat := by
                  have hsz2 : mem.size < 2 ^ System.Platform.numBits := hmem
                  rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (by omega)]
                match membitScanLoopCore desc.width pred argVal arrStart.toUSize 0 nU64.toNat
                    mem hmem (by rw [hUszA]; exact hfitA) with
                | some k => .ok .found (i0 + UInt64.ofNat k) mem
                | none => .ok .done iEnd mem
            | _, _ => .fallback mem
          | .memcpy src =>
            match desc.dst? with
            | none => .fallback mem
            | some dst =>
              match evalBitAddrSpecHi hi hhi mem hmem dst,
                    evalBitAddrSpecHi hi hhi mem hmem src with
              | some (dstBase, dstOff), some (srcBase, srcOff) =>
                match hdst : checkAddrRangeU64 sz desc.width i0 nU64 dstBase dstOff
                    dst.disp dst.off?.isSome dst.off32,
                      hsrc : checkAddrRangeU64 sz desc.width i0 nU64 srcBase srcOff
                    src.disp src.off?.isSome src.off32 with
                | some dstStart, some srcStart =>
                  if checkNoOverlapU64 dstStart srcStart byteLen &&
                      bitAddrDisjHi hi hhi dstStart byteLen dst &&
                      bitAddrDisjHi hi hhi dstStart byteLen src then
                    .ok .done iEnd (runMemCpy desc.width dstStart srcStart nU64.toNat mem)
                  else .fallback mem
                | _, _ => .fallback mem
              | _, _ => .fallback mem
          | .bitUnary op src mask =>
            match desc.dst? with
            | none => .fallback mem
            | some dst =>
              match evalBitAddrSpecHi hi hhi mem hmem dst,
                    evalBitAddrSpecHi hi hhi mem hmem src,
                    evalInvExprHi hi hhi mem hmem mask with
              | some (dstBase, dstOff), some (srcBase, srcOff), some maskVal =>
                match hdst : checkAddrRangeU64 sz desc.width i0 nU64 dstBase dstOff
                    dst.disp dst.off?.isSome dst.off32,
                      hsrc : checkAddrRangeU64 sz desc.width i0 nU64 srcBase srcOff
                    src.disp src.off?.isSome src.off32 with
                | some dstStart, some srcStart =>
                  if bitAddrDisjHi hi hhi dstStart byteLen dst &&
                      bitAddrDisjHi hi hhi dstStart byteLen src &&
                      invExprDisjHi hi hhi dstStart byteLen mask then
                    have hfitD : dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                      checkAddrRangeU64_fit hmem hdst
                    have hfitS : srcStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                      checkAddrRangeU64_fit hmem hsrc
                    have hsz2 : mem.size < 2 ^ System.Platform.numBits := hmem
                    have hUszD : dstStart.toUSize.toNat = dstStart.toNat := by
                      rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (by omega)]
                    have hUszS : srcStart.toUSize.toNat = srcStart.toNat := by
                      rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (by omega)]
                    .ok .done iEnd (membitUnaryLoopCore desc.width op maskVal
                      dstStart.toUSize srcStart.toUSize nU64.toNat mem hmem
                      (by rw [hUszD]; exact hfitD) (by rw [hUszS]; exact hfitS))
                  else .fallback mem
                | _, _ => .fallback mem
              | _, _, _ => .fallback mem
          | .bitBinary op srcA srcB =>
            match desc.dst? with
            | none => .fallback mem
            | some dst =>
              match evalBitAddrSpecHi hi hhi mem hmem dst,
                    evalBitAddrSpecHi hi hhi mem hmem srcA,
                    evalBitAddrSpecHi hi hhi mem hmem srcB with
              | some (dstBase, dstOff), some (aBase, aOff), some (bBase, bOff) =>
                match hdst : checkAddrRangeU64 sz desc.width i0 nU64 dstBase dstOff
                    dst.disp dst.off?.isSome dst.off32,
                      hA : checkAddrRangeU64 sz desc.width i0 nU64 aBase aOff
                    srcA.disp srcA.off?.isSome srcA.off32,
                      hB : checkAddrRangeU64 sz desc.width i0 nU64 bBase bOff
                    srcB.disp srcB.off?.isSome srcB.off32 with
                | some dstStart, some aStart, some bStart =>
                  if bitAddrDisjHi hi hhi dstStart byteLen dst &&
                      bitAddrDisjHi hi hhi dstStart byteLen srcA &&
                      bitAddrDisjHi hi hhi dstStart byteLen srcB then
                    have hfitD : dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                      checkAddrRangeU64_fit hmem hdst
                    have hfitA : aStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                      checkAddrRangeU64_fit hmem hA
                    have hfitB : bStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                      checkAddrRangeU64_fit hmem hB
                    have hsz2 : mem.size < 2 ^ System.Platform.numBits := hmem
                    have hUszD : dstStart.toUSize.toNat = dstStart.toNat := by
                      rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (by omega)]
                    have hUszA : aStart.toUSize.toNat = aStart.toNat := by
                      rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (by omega)]
                    have hUszB : bStart.toUSize.toNat = bStart.toNat := by
                      rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (by omega)]
                    .ok .done iEnd (membitBinaryLoopCore desc.width op
                      dstStart.toUSize aStart.toUSize bStart.toUSize nU64.toNat mem hmem
                      (by rw [hUszD]; exact hfitD) (by rw [hUszA]; exact hfitA)
                      (by rw [hUszB]; exact hfitB))
                  else .fallback mem
                | _, _, _ => .fallback mem
              | _, _, _ => .fallback mem
    | _, _ => .fallback mem
  else .fallback mem

private theorem runMemBitHi_fallback_eq {desc : MemBitKernelDesc} {hi mem mem' : ByteArray}
    {hhi : hi.size < USize.size} (h : runMemBitHi desc hi hhi mem = .fallback mem') :
    mem' = mem := by
  unfold runMemBitHi at h
  by_cases hmem : mem.size < USize.size
  · simp only [dite_eq_left hmem] at h
    cases hIdx : memReadSlot hi hhi desc.sIdx with
    | none => simp only [hIdx] at h; cases h; rfl
    | some i0 =>
      cases hLim : (match desc.lim with
          | .imm v => some v | .slot s => memReadSlot hi hhi s) with
      | none => simp only [hIdx, hLim] at h; cases h; rfl
      | some limVal =>
        simp only [hIdx, hLim] at h
        cases htc : computeTripCount? i0 limVal desc.inclusive desc.idx32 desc.isRotated <;>
          simp only [htc] at h
        · cases h; rfl
        · rename_i tc; rcases tc with ⟨nU64, iEnd⟩; dsimp only at h
          by_cases hz : (nU64 == 0) = true <;> simp only [hz, ↓reduceIte, Bool.false_eq_true] at h
          · cases h
          · cases hOp : desc.op with
            | bitScan pred arr arg _ =>
              simp only [hOp] at h
              cases h1 : evalBitAddrSpecHi hi hhi mem hmem arr <;> simp only [h1] at h
              · cases h; rfl
              · cases h2 : evalInvExprHi hi hhi mem hmem arg <;> simp only [h2] at h
                · cases h; rfl
                · split at h
                  · cases h; rfl
                  · split at h
                    · cases h
                    · cases h
            | memcpy src =>
              simp only [hOp] at h
              cases hDst : desc.dst?
              · simp only [hDst] at h; cases h; rfl
              · rename_i dst; simp only [hDst] at h
                cases h1 : evalBitAddrSpecHi hi hhi mem hmem dst <;> simp only [h1] at h
                · cases h; rfl
                · cases h2 : evalBitAddrSpecHi hi hhi mem hmem src <;> simp only [h2] at h
                  · cases h; rfl
                  · split at h
                    · split at h <;> cases h <;> rfl
                    · cases h; rfl
            | bitUnary op src mask =>
              simp only [hOp] at h
              cases hDst : desc.dst?
              · simp only [hDst] at h; cases h; rfl
              · rename_i dst; simp only [hDst] at h
                cases h1 : evalBitAddrSpecHi hi hhi mem hmem dst <;> simp only [h1] at h
                · cases h; rfl
                · cases h2 : evalBitAddrSpecHi hi hhi mem hmem src <;> simp only [h2] at h
                  · cases h; rfl
                  · cases h3 : evalInvExprHi hi hhi mem hmem mask <;> simp only [h3] at h
                    · cases h; rfl
                    · split at h
                      · split at h <;> cases h <;> rfl
                      · cases h; rfl
            | bitBinary op srcA srcB =>
              simp only [hOp] at h
              cases hDst : desc.dst?
              · simp only [hDst] at h; cases h; rfl
              · rename_i dst; simp only [hDst] at h
                cases h1 : evalBitAddrSpecHi hi hhi mem hmem dst <;> simp only [h1] at h
                · cases h; rfl
                · cases h2 : evalBitAddrSpecHi hi hhi mem hmem srcA <;> simp only [h2] at h
                  · cases h; rfl
                  · cases h3 : evalBitAddrSpecHi hi hhi mem hmem srcB <;> simp only [h3] at h
                    · cases h; rfl
                    · split at h
                      · split at h <;> cases h <;> rfl
                      · cases h; rfl
  · simp only [dite_eq_right hmem] at h; cases h; rfl

public theorem runMemBitHi_toOpt_eq (desc : MemBitKernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) :
    (runMemBitHi desc hi hhi mem).toOpt = runMemBitCore desc (memReadSlot hi hhi) mem := by
  unfold runMemBitHi runMemBitCore
  by_cases hmem : mem.size < USize.size
  · simp only [dite_eq_left hmem, evalBitAddrSpecHi_eq, evalInvExprHi_eq, bitAddrDisjHi_eq,
      invExprDisjHi_eq]
    cases memReadSlot hi hhi desc.sIdx <;>
      cases (match desc.lim with | .imm v => some v | .slot s => memReadSlot hi hhi s) <;>
      dsimp only <;> try rfl
    cases computeTripCount? .. with
    | none => rfl
    | some p =>
      rcases p with ⟨nU64, iEnd⟩; dsimp only
      by_cases hz : (nU64 == 0) = true <;> simp only [hz, ↓reduceIte, Bool.false_eq_true]
      · rfl
      · cases desc.op with
        | bitScan pred arr arg _ =>
          dsimp only
          cases evalBitAddrSpec? .. <;> cases evalInvExpr .. <;> dsimp only <;> try rfl
          split <;> try rfl
          cases membitScanLoopCore .. <;> rfl
        | memcpy src =>
          dsimp only
          cases desc.dst? <;> dsimp only <;> try rfl
          cases evalBitAddrSpec? .. <;> cases evalBitAddrSpec? .. <;> dsimp only <;> try rfl
          split <;> try rfl
          split <;> rfl
        | bitUnary op src mask =>
          dsimp only
          cases desc.dst? <;> dsimp only <;> try rfl
          cases evalBitAddrSpec? .. <;> cases evalBitAddrSpec? .. <;>
            cases evalInvExpr .. <;> dsimp only <;> try rfl
          split <;> try rfl
          split <;> rfl
        | bitBinary op srcA srcB =>
          dsimp only
          cases desc.dst? <;> dsimp only <;> try rfl
          cases evalBitAddrSpec? .. <;> cases evalBitAddrSpec? .. <;>
            cases evalBitAddrSpec? .. <;> dsimp only <;> try rfl
          split <;> try rfl
          split <;> rfl
  · simp only [dite_eq_right hmem]; rfl

/-- Execute a `MemBitKernelDesc` directly on a concrete flat `ByteArray` register frame `hi` and
linear memory `mem`, threading `hi` and `mem` linearly (`KernelLinOut MemBitExit`) with zero
descriptor refcount traffic or closure allocation. -/
@[noinline] def execMemBitKernelHi (desc : @& MemBitKernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut MemBitExit :=
  if hsIdx : desc.sIdx.toNat * 8 + 7 < hi.size then
    match runMemBitHi desc hi hhi mem with
    | .fallback mem' => .fallback hi mem'
    | .ok ex iEnd mem' =>
      .ok ex (Frame.set hi desc.sIdx iEnd hsIdx hhi) mem'
  else .fallback hi mem

public theorem execMemBitKernelHi_fallback_eq {desc : MemBitKernelDesc}
    {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    (h : execMemBitKernelHi desc hi mem hhi = .fallback hi' mem') :
    hi' = hi ∧ mem' = mem := by
  unfold execMemBitKernelHi at h
  by_cases hsIdx : desc.sIdx.toNat * 8 + 7 < hi.size <;> simp only [hsIdx, ↓reduceDIte] at h
  · split at h
    · rename_i hrun
      cases h
      exact ⟨rfl, runMemBitHi_fallback_eq hrun⟩
    · cases h
  · cases h; exact ⟨rfl, rfl⟩

/-- Execute a `MemBitKernelDesc` on an abstract frame `List UInt64` and `ByteArray`. -/
@[inline] def execMemBitKernelFrame (desc : MemBitKernelDesc) (f : List UInt64)
    (mem : ByteArray) : Option (MemBitExit × List UInt64 × ByteArray) :=
  match runMemBitCore desc (fun s => some (AVM.frameGet f s)) mem with
  | none => none
  | some (ex, iEnd, mem') =>
    some (ex, AVM.frameSet f desc.sIdx iEnd, mem')

/-! ## 5. Symbolic Straight-Line Loop Recognizer & Decidable Validator -/

/-- Symbolic value tracked within a single `MemBitKernel` loop body iteration. -/
inductive BitSymVal where
  | unk
  | inv (e : InvExpr)
  | offIdx (idxSlot : Slot) (off? : Option InvExpr) (off32 : Bool)
  | byteOff (w : MemWidth) (idxSlot : Slot) (off? : Option InvExpr) (off32 : Bool)
  | ptrAddr (w : MemWidth) (idxSlot : Slot) (addr : BitAddrSpec)
  | loaded (w : MemWidth) (src : BitAddrSpec)
  | bitUnaryVal (w : MemWidth) (op : BitOp) (src : BitAddrSpec) (mask : InvExpr)
  | bitBinaryVal (w : MemWidth) (op : BitOp) (srcA srcB : BitAddrSpec)
  | nextIdx (idxSlot : Slot) (idx32 : Bool)
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Symbolic state accumulated while walking a single `MemBitKernel` loop body. -/
structure BitSymState where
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
  deriving DecidableEq, Repr, BEq

/-- Initial symbolic state at loop body entry (`slots[s] = .inv (.slot s)`). -/
def initBitSymState (ns : Nat) (hCmp? : Option Slot) : BitSymState :=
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
def BitSymState.setSlot (st : BitSymState) (d : Slot) (v : BitSymVal) : Option BitSymState :=
  if d.toNat < st.slots.size && st.slots.size == st.written.size &&
      st.slots.size == st.writtenPreScan.size then
    some { st with
      slots := st.slots.set! d.toNat v
      written := st.written.set! d.toNat true
      writtenPreScan :=
        if st.scanned then st.writtenPreScan else st.writtenPreScan.set! d.toNat true }
  else none

/-- Resolve a slot's symbolic value as an indexed `w4`/`w8` address. -/
def resolveBitPtr? (w : MemWidth) (v : BitSymVal) : Option (Slot × BitAddrSpec) :=
  match v with
  | .ptrAddr w' idx addr => if w' == w then some (idx, addr) else none
  | _ => none

/-- Resolve `(baseSlot, idxSlot)` of an indexed `ld4x`/`st4x` instruction. -/
def resolveBitIndexed4? (st : BitSymState) (b i : Slot) (disp : UInt64) :
    Option (Slot × BitAddrSpec) :=
  match st.slots.getD b.toNat .unk, st.slots.getD i.toNat .unk with
  | .inv eBase, .inv (.slot idx) =>
    some (idx, { base := eBase, off? := none, off32 := false, disp := disp })
  | .inv eBase, .offIdx idx off? off32 =>
    some (idx, { base := eBase, off? := off?, off32 := off32, disp := disp })
  | _, _ => none

/-- Step a word-wise bitwise binary instruction (`and`, `or`, `xor`) on `(d, a, b)`. -/
def stepBitBinOp (op : BitOp) (st : BitSymState) (d a b : Slot) : Option BitSymState :=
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
def stepBitImmOp (op : BitOp) (st : BitSymState) (d a : Slot) (imm : UInt64) : Option BitSymState :=
  if st.stored || st.scanned then none
  else
    match st.slots.getD a.toNat .unk with
    | .loaded w src => st.setSlot d (.bitUnaryVal w op src (.const imm))
    | _ => none

/-- Record a `w4`/`w8` store at `(dstIdx, dstAddr)` with value slot `vSlot`. -/
def stepBitStore (sIdx : Slot) (st : BitSymState) (w : MemWidth) (dstIdx : Slot)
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
def stepBitScanBranch (fnEntry sliceSize : Nat) (st : BitSymState) (w : MemWidth)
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
def stepBitSym (fnEntry sliceSize : Nat) (sIdx : Slot) (st : BitSymState) (ins : Instr) :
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
def evalBitBody (fnEntry : Nat) (slice : Array Instr) (sIdx : Slot) (stopOff : Nat)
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
def memBitOpInvariant (written : Array Bool) (ns : Nat) : MemBitOp → Bool
  | .memcpy src => bitAddrInvariant written ns src
  | .bitUnary _ src mask => bitAddrInvariant written ns src && invExprInvariant written ns mask
  | .bitBinary _ srcA srcB =>
    bitAddrInvariant written ns srcA && bitAddrInvariant written ns srcB
  | .bitScan _ arr arg _ => bitAddrInvariant written ns arr && invExprInvariant written ns arg

/-- Check whether `(sPtr, disp)` occurs as `.load8 sPtr disp` inside `e`. -/
def invExprHasLoad8 (sPtr : Slot) (disp : UInt64) : InvExpr → Bool
  | .load8 p d => p == sPtr && d == disp
  | .mulI e _ _ | .subI e _ _ | .addI e _ _ => invExprHasLoad8 sPtr disp e
  | .slot _ | .const _ => false

/-- Check whether `(sPtr, disp)` occurs inside `addr`. -/
def bitAddrHasLoad8 (sPtr : Slot) (disp : UInt64) (addr : BitAddrSpec) : Bool :=
  invExprHasLoad8 sPtr disp addr.base ||
    match addr.off? with
    | none => false
    | some e => invExprHasLoad8 sPtr disp e

/-- Check that every element load and invariant load performed in the body is covered by
`(w, dst?, op)`. -/
def memBitLoadsCovered (w : MemWidth) (dst? : Option BitAddrSpec) (op : MemBitOp)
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
def validateBitState (fn : FnInfo) (liveIn : Array (Array Bool))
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
def stepBitRotLatchSym (linfo : MemRotLatchInfo) (stBody : BitSymState) : Option BitSymState :=
  if linfo.isIncJlt then
    if stBody.slots.getD linfo.sIdx.toNat .unk == .inv (.slot linfo.sIdx) then
      stBody.setSlot linfo.sIdx (.nextIdx linfo.sIdx false)
    else none
  else
    match linfo.hCmp? with
    | none => some stBody
    | some hc => stBody.setSlot hc .unk

/-- Try a list of top-tested header candidates at `hdr`. -/
def tryBitHeaders (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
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
def checkMemBitKernelAt (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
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
@[inline] def isMemBitTriggerInstr : Instr → Bool
  | .st4 .. | .st8 .. | .st4x .. | .st8d ..
  | .ld4 .. | .ld8 .. | .ld4x .. | .ld8d .. => true
  | _ => false

/-- Discover and validate all generic `MemBitKernel` loops in function `fn`. -/
def recognizeFnMemBitKernels (P : Prog) (fn : FnInfo) : Array MemBitKernelDesc :=
  let slice := extractSlice P.code fn
  if !slice.any isMemBitTriggerInstr then #[]
  else
    let liveIn := computeLiveHints P.fns fn slice
    if !checkFnLive P.fns fn slice liveIn then #[]
    else
      Id.run do
        let mut acc : Array MemBitKernelDesc := #[]
        for hdr in [:slice.size] do
          match checkMemBitKernelAt P.fns fn slice liveIn hdr with
          | none => pure ()
          | some desc => acc := acc.push desc
        return acc

/-- Discover and validate all generic `MemBitKernel` loops across program `P`. -/
def recognizeProgMemBitKernels (P : Prog) : Array (Nat × MemBitKernelDesc) :=
  Id.run do
    let mut acc : Array (Nat × MemBitKernelDesc) := #[]
    for fnIdx in [:P.fns.size] do
      let fn := P.fns[fnIdx]!
      for d in recognizeFnMemBitKernels P fn do
        acc := acc.push (fnIdx, d)
    return acc

/-! ## 6. Side-Table Liveness & Validation Helpers (Wave-2 `Pack64` Interface) -/

/-- Check that every frame slot read by `execMemBitKernelHi` is live in `row`. -/
def memBitDescSlotsLive (row : Array Bool) (d : MemBitKernelDesc) : Bool :=
  row.getD d.sIdx.toNat false &&
    (match d.lim with | .imm _ => true | .slot sL => row.getD sL.toNat false) &&
    (match d.dst? with | none => true | some dst => bitAddrSlotsLive row dst) &&
    match d.op with
    | .memcpy src => bitAddrSlotsLive row src
    | .bitUnary _ src mask => bitAddrSlotsLive row src && invExprSlotsLive row mask
    | .bitBinary _ srcA srcB => bitAddrSlotsLive row srcA && bitAddrSlotsLive row srcB
    | .bitScan _ arr arg _ => bitAddrSlotsLive row arr && invExprSlotsLive row arg

/-- Validate an array of `(fnIdx, MemBitKernelDesc)` side-table entries against `P`. -/
def checkMemBitSideTable (P : Prog) (entries : Array (Nat × MemBitKernelDesc)) : Bool :=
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

end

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
    unfold invExprDisjRange at hdisj; unfold evalInvExpr; rw [ih hdisj]
  | subI e imm mask ih =>
    unfold invExprDisjRange at hdisj; unfold evalInvExpr; rw [ih hdisj]
  | addI e imm mask ih =>
    unfold invExprDisjRange at hdisj; unfold evalInvExpr; rw [ih hdisj]
  | load8 sPtr disp =>
    unfold invExprDisjRange at hdisj
    unfold evalInvExpr
    cases hg : getSlot sPtr with
    | none => simp [hg] at hdisj
    | some b =>
      simp only [hg, Bool.or_eq_true, decide_eq_true_eq] at hdisj ⊢
      have hszEq : (storeWidthBA w mem off val hfit hmem).size = mem.size :=
        storeWidthBA_size w mem off val hfit hmem
      simp only [hszEq]
      split
      · rename_i h1
        split
        · rename_i h2
          congr 1
          have husz : USize.size ≤ 2 ^ 64 := USize.size_le
          have hszNat : mem.size.toUInt64.toNat = mem.size := by
            change (UInt64.ofNat mem.size).toNat = mem.size
            rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          have hbNat : b.toNat ≤ mem.size := by rw [← hszNat]; exact h1.1
          have hsubB : (mem.size.toUInt64 - b).toNat = mem.size - b.toNat := by
            rw [UInt64.toNat_sub_of_le _ _ h1.1, hszNat]
          have hdNat : disp.toNat ≤ mem.size - b.toNat := by rw [← hsubB]; exact h1.2
          have haNat : (b + disp).toNat = b.toNat + disp.toNat := by
            rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
          have haLe : b + disp ≤ mem.size.toUInt64 := by
            rw [UInt64.le_iff_toNat_le, haNat, hszNat]; omega
          have hsubA : (mem.size.toUInt64 - (b + disp)).toNat = mem.size - (b + disp).toNat := by
            rw [UInt64.toNat_sub_of_le _ _ haLe, hszNat]
          have h8 : 8 ≤ mem.size - (b + disp).toNat := by
            have : (8 : UInt64).toNat ≤ (mem.size.toUInt64 - (b + disp)).toNat := h2
            rwa [hsubA] at this
          have hsz2 : mem.size < 2 ^ System.Platform.numBits := hmem
          have haUsz : (b + disp).toUSize.toNat = (b + disp).toNat := by
            rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (by omega)]
          have hdisjNat :
              dstStart.toNat + byteLen.toNat ≤ (b + disp).toNat ∨
              (b + disp).toNat + 8 ≤ dstStart.toNat := by
            rcases hdisj with hd1 | hd2
            · left
              have : (dstStart + byteLen).toNat ≤ (b + disp).toNat := hd1
              rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)] at this; exact this
            · right
              have : (b + disp + 8).toNat ≤ dstStart.toNat := hd2
              rw [UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl,
                Nat.mod_eq_of_lt (by omega)] at this; exact this
          have hbyteEq : ∀ k (hk : k < 8),
              (storeWidthBA w mem off val hfit hmem)[(b + disp).toUSize.toNat + k]'(by
                rw [hszEq]; omega) =
                mem[(b + disp).toUSize.toNat + k]'(by omega) := fun k hk => by
            rw [storeWidthBA_getElem]
            simp only [show ¬ (off.toNat ≤ (b + disp).toUSize.toNat + k ∧
              (b + disp).toUSize.toNat + k < off.toNat + w.bytes) by omega, ↓reduceIte]
          have hbyteEq0 :
              (storeWidthBA w mem off val hfit hmem)[(b + disp).toUSize.toNat]'(by
                rw [hszEq]; omega) =
                mem[(b + disp).toUSize.toNat]'(by omega) := by
            simpa using hbyteEq 0 (by decide)
          unfold ld8
          rw [ByteArray.ugetUInt64LE_eq_bytes, ByteArray.ugetUInt64LE_eq_bytes]
          simp only [hbyteEq0, hbyteEq 1 (by decide), hbyteEq 2 (by decide),
            hbyteEq 3 (by decide), hbyteEq 4 (by decide), hbyteEq 5 (by decide),
            hbyteEq 6 (by decide), hbyteEq 7 (by decide)]
        · rfl
      · rfl

/-- `membitUnaryLoopCore` preserves `mem.size`. -/
public theorem membitUnaryLoopCore_size (w : MemWidth) (op : BitOp) (mask : UInt64)
    (dstOff srcOff : USize) (rem : Nat) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstOff.toNat + rem * w.bytes ≤ mem.size)
    (hfitS : srcOff.toNat + rem * w.bytes ≤ mem.size) :
    (membitUnaryLoopCore w op mask dstOff srcOff rem mem hsz hfitD hfitS).size = mem.size := by
  induction rem generalizing dstOff srcOff mem with
  | zero => rfl
  | succ k ih =>
    unfold membitUnaryLoopCore; dsimp only
    exact (ih _ _ _ _ _ _).trans (storeWidthBA_size ..)

/-- `membitBinaryLoopCore` preserves `mem.size`. -/
public theorem membitBinaryLoopCore_size (w : MemWidth) (op : BitOp)
    (dstOff srcAOff srcBOff : USize) (rem : Nat) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstOff.toNat + rem * w.bytes ≤ mem.size)
    (hfitA : srcAOff.toNat + rem * w.bytes ≤ mem.size)
    (hfitB : srcBOff.toNat + rem * w.bytes ≤ mem.size) :
    (membitBinaryLoopCore w op dstOff srcAOff srcBOff rem mem hsz hfitD hfitA hfitB).size =
      mem.size := by
  induction rem generalizing dstOff srcAOff srcBOff mem with
  | zero => rfl
  | succ k ih =>
    unfold membitBinaryLoopCore; dsimp only
    exact (ih _ _ _ _ _ _ _ _).trans (storeWidthBA_size ..)

/-- `evalBitAddr` matches `evalMemAddr` for the same `(base, off, off?, off32, disp)`. -/
public theorem evalBitAddr_eq_evalMemAddr (w : MemWidth) (spec : BitAddrSpec)
    (base off idx : UInt64) (sB : Slot) (sO? : Option Slot) (hsO : sO?.isSome = spec.off?.isSome) :
    evalBitAddr w spec base off idx =
      evalMemAddr w { sBase := sB, sOff? := sO?, off32 := spec.off32, disp := spec.disp }
        base off idx := by
  unfold evalBitAddr evalMemAddr
  cases h1 : spec.off? <;> cases h2 : sO? <;> simp [h1, h2] at hsO ⊢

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
  · simp only [hc, ↓reduceIte, Option.some.injEq] at hs
    subst hs
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    have hd : d.toNat < ns := by omega
    have hsetS : st.slots.set! d.toNat v = st.slots.set d.toNat v (by omega) := by
      simp [Array.set!, Array.setIfInBounds, show d.toNat < st.slots.size by omega]
    have hsetW : st.written.set! d.toNat true = st.written.set d.toNat true (by omega) := by
      simp [Array.set!, Array.setIfInBounds, show d.toNat < st.written.size by omega]
    have hsetP : st.writtenPreScan.set! d.toNat true =
        st.writtenPreScan.set d.toNat true (by omega) := by
      simp [Array.set!, Array.setIfInBounds, show d.toNat < st.writtenPreScan.size by omega]
    refine ⟨hd, by rw [hsetS, Array.size_set]; exact hsz.1,
      by rw [hsetW, Array.size_set]; exact hsz.2.1,
      by cases hsc : st.scanned
         · simp only [Bool.false_eq_true, ↓reduceIte, hsetP, Array.size_set, hsz.2.2]
         · simp only [↓reduceIte, hsz.2.2],
      rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun j => array_getD_setBang st.slots d.toNat j v .unk (by omega),
      fun j => array_getD_setBang st.written d.toNat j true false (by omega),
      fun j => by
        cases hsc : st.scanned with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact array_getD_setBang st.writtenPreScan d.toNat j true false (by omega)⟩
  · simp [hc] at hs

end LeanQbe.T.FastInterp
