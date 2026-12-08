/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.Word
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.Mem
public import LeanQbe.T.FastInterp.Frame
public import LeanQbe.T.FastInterp.FuseLive

/-!
# Generic Verified `AddMulKernel` BigNum Multiply-Add Loop Accelerator

Standalone `M1`-clean (`0` proof imports) recognizer, validator, unboxed `USize`/`UInt64` linear
`ByteArray` core loops, and `AVM.State` reference evaluator for counted BigNum `mul_1` and
`addmul_1` loops (both `1x` `incjlt` and `4x`-unrolled `addI 4 + jult` forms, with either
hoisted `sZero = 0` or in-loop `movI sZero 0`, and either trailing `jmp` or fallthrough exit).

Core loops (`mul1Core`, `addMul1Core`) carry zero boxed `Nat` values and thread linear memory
`mem : ByteArray` uniquely with `0` `lean_inc_ref(v_mem)` via `O(1)` up-front `USize`/`UInt64`
bounds validation (`checkAddMulBoundsU`).
-/

namespace LeanQbe.T.FastInterp

set_option autoImplicit false

@[expose] public section

/-! ## 1. Descriptor & Bytecode Match Layout -/

/-- Architectural & CFG descriptor for a recognized BigNum `mul_1` / `addmul_1` loop. -/
structure AddMulDesc where
  sIdx : Slot
  sLim : Slot
  sB : Slot
  sO : Slot
  sMul : Slot
  sCarry : Slot
  sZero : Slot
  isAddMul : Bool
  unroll4 : Bool
  hasZeroInit : Bool
  headerOff : Nat
  exitOff : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Check that every slot read upon entering `execAddMulHi` is marked live in `row`. -/
@[inline] def addMulDescSlotsLive (row : Array Bool) (d : AddMulDesc) : Bool :=
  row.getD d.sIdx.toNat false &&
  row.getD d.sLim.toNat false &&
  row.getD d.sB.toNat false &&
  row.getD d.sO.toNat false &&
  row.getD d.sMul.toNat false &&
  row.getD d.sCarry.toNat false &&
  (if d.hasZeroInit then true else row.getD d.sZero.toNat false)

/-- Matched per-limb instruction operand slots and commutativity flags for a single limb (`m=0..3`)
inside a recognized `mul_1` / `addmul_1` loop. -/
structure AddMulLimbLay where
  m : Nat
  jSlot : Slot
  tmpIdx : Slot
  bAddr : Slot
  bVal : Slot
  lo : Slot
  hi : Slot
  loA : Slot
  cA : Slot
  dstAddr : Slot
  ov : Slot
  sum : Slot
  cB : Slot
  addBComm : Bool
  mulComm : Bool
  addcAComm : Bool
  addOComm : Bool
  addcBComm : Bool
  zeroInitHere : Bool
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Full matched bytecode layout returned alongside `AddMulDesc` by `matchAddMulAt`. -/
structure AddMulLayout where
  l0 : AddMulLimbLay
  tail3? : Option (AddMulLimbLay × AddMulLimbLay × AddMulLimbLay)
  tFold : Slot
  deadC1 : Slot
  deadC2 : Slot
  foldCarrySwap : Bool
  fold1Comm : Bool
  fold2Comm : Bool
  loopBodyLen : Nat
  hasJmp : Bool
  deriving DecidableEq, Repr, BEq, Inhabited

/-! ## 2. Pure Word Helpers & Linear-Memory `USize`/`UInt64` Loop Cores -/

/-- Module-local `@[noinline]` 64x64 -> high-64 unsigned product (`= Word.mulHi64`), preventing
Lean LCNF CSE of the 32-bit halves across `a * b` and `addMulHi64 a b` in `clang -O3`. -/
@[noinline] def addMulHi64 (a b : UInt64) : UInt64 :=
  let a0 := a &&& 0xFFFFFFFF
  let a1 := a >>> 32
  let b0 := b &&& 0xFFFFFFFF
  let b1 := b >>> 32
  let p00 := a0 * b0
  let p01 := a0 * b1
  let p10 := a1 * b0
  let p11 := a1 * b1
  let mid := (p00 >>> 32) + (p01 &&& 0xFFFFFFFF) + (p10 &&& 0xFFFFFFFF)
  p11 + (p01 >>> 32) + (p10 >>> 32) + (mid >>> 32)

/-- Single-limb `mul_1` transition: `bv * mul + carry = sum + carryOut * 2^64`. -/
@[inline] def mul1Step (bv mul carry : UInt64) : UInt64 × UInt64 :=
  let lo := bv * mul
  let hi := addMulHi64 bv mul
  let s0 := lo + carry
  let c0 : UInt64 := if s0 < lo then 1 else 0
  (s0, hi + c0)

/-- Single-limb `addmul_1` transition: `bv * mul + carry + ov = sum + carryOut * 2^64`. -/
@[inline] def addMul1Step (bv ov mul carry : UInt64) : UInt64 × UInt64 :=
  let lo := bv * mul
  let hi := addMulHi64 bv mul
  let loA := lo + carry
  let cA : UInt64 := if loA < lo then 1 else 0
  let sum := ov + loA
  let cB : UInt64 := if sum < ov then 1 else 0
  (sum, hi + cA + cB)

/-- Fast `USize` slot bounds predicate equivalent to `Frame.SlotOk hi s`. -/
@[inline] def slotOkFast (hi : ByteArray) (hhi : hi.size < USize.size) (s : Slot) : Bool :=
  let _ := hhi
  s.toUSize * 8 + 7 < hi.usize

/-- `O(1)` unboxed `USize`/`UInt64` guard ensuring wrap-free iteration (`cnt ≥ 1`, divisible by `4`
when `unroll4 = true`) and
`[bPtr + idx0*8, bPtr + lim*8) ∪ [oPtr + idx0*8, oPtr + lim*8) ⊆ [0, sz)`. -/
@[inline] def checkAddMulBoundsU (unroll4 : Bool) (sz : USize)
    (idx0 lim bPtr oPtr : UInt64) : Bool :=
  let sz64 := sz.toUInt64
  let maxLim := sz64 >>> 3
  if idx0 < lim && lim ≤ maxLim then
    let cnt := lim - idx0
    let u4Ok := !unroll4 || ((cnt &&& 3) == 0)
    let limBytes := lim <<< 3
    u4Ok && bPtr ≤ sz64 && limBytes ≤ sz64 - bPtr &&
      oPtr ≤ sz64 && limBytes ≤ sz64 - oPtr
  else
    false

end

public theorem addMulHi64_eq_mulHi64 (a b : UInt64) : addMulHi64 a b = mulHi64 a b := rfl

public theorem usize_byteArray_toNat {b : ByteArray} (h : b.size < USize.size) :
    b.usize.toNat = b.size := by
  have hszBit : USize.size = 2 ^ System.Platform.numBits := rfl
  change (USize.ofNat b.size).toNat = b.size
  rw [USize.toNat_ofNat', ← hszBit]
  exact Nat.mod_eq_of_lt h

public theorem slotOkFast_sound {hi : ByteArray} {hhi : hi.size < USize.size} {s : Slot}
    (h : slotOkFast hi hhi s = true) : Frame.SlotOk hi s := by
  have hszBit : USize.size = 2 ^ System.Platform.numBits := rfl
  have hs : s.toNat < 65536 := s.toBitVec.isLt
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h7_lt : 7 < 2 ^ System.Platform.numBits := Nat.lt_of_lt_of_le (by decide) h32
  have h7 : (7 : USize).toNat = 7 := by
    change (7 % USize.size) = 7
    rw [Nat.mod_eq_of_lt (by simpa [USize.size] using h7_lt)]
  have hadd : (s.toUSize * 8 + 7).toNat = s.toNat * 8 + 7 := by
    rw [USize.toNat_add, show (s.toUSize * 8).toNat = s.toNat * 8 from Frame.slotOff_toNat s,
      h7, Nat.mod_eq_of_lt (by omega)]
  have hhiu : hi.usize.toNat = hi.size := usize_byteArray_toNat hhi
  have hlt : (s.toUSize * 8 + 7).toNat < hi.usize.toNat :=
    USize.lt_iff_toNat_lt.mp (of_decide_eq_true h)
  rw [hadd, hhiu] at hlt
  exact hlt

public theorem usize_add8_toNat {off : USize} {cnt sz : Nat}
    (hcnt : 1 ≤ cnt) (hsz : sz < USize.size) (hfit : off.toNat + cnt * 8 ≤ sz) :
    (off + 8).toNat = off.toNat + 8 := by
  have hszBit : USize.size = 2 ^ System.Platform.numBits := rfl
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h8_lt : 8 < 2 ^ System.Platform.numBits := Nat.lt_of_lt_of_le (by decide) h32
  have h8 : (8 : USize).toNat = 8 := by
    change (8 % USize.size) = 8
    rw [Nat.mod_eq_of_lt (by simpa [USize.size] using h8_lt)]
  have hmul : 8 ≤ cnt * 8 := by omega
  rw [USize.toNat_add, h8, Nat.mod_eq_of_lt (by omega)]

public theorem usize_sub1_toNat {cnt : USize} (hpos : 1 ≤ cnt.toNat) :
    (cnt - 1).toNat = cnt.toNat - 1 := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h1_lt : 1 < 2 ^ System.Platform.numBits := Nat.lt_of_lt_of_le (by decide) h32
  have h1 : (1 : USize).toNat = 1 := by
    change (1 % USize.size) = 1
    rw [Nat.mod_eq_of_lt (by simpa [USize.size] using h1_lt)]
  have hle : (1 : USize) ≤ cnt := by
    rw [USize.le_iff_toNat_le, h1]; exact hpos
  rw [USize.toNat_sub_of_le _ _ hle, h1]

public theorem frameSet_slotOk {hi : ByteArray} {s d : Slot} {v : UInt64}
    {hd : Frame.SlotOk hi d} {hhi : hi.size < USize.size}
    (hs : Frame.SlotOk hi s) : Frame.SlotOk (Frame.set hi d v hd hhi) s := by
  unfold Frame.SlotOk; rw [Frame.set_size]; exact hs

@[expose] public section

/-- Helper finishing frame update (`sCarry`, optional `sZero := 0`) at kernel loop exit. -/
@[inline] def finishAddMulHi (hi : ByteArray) (sCarry sZero : Slot) (hasZeroInit : Bool)
    (carry : UInt64) (okCarry : Frame.SlotOk hi sCarry) (okZero : Frame.SlotOk hi sZero)
    (hhi : hi.size < USize.size) : ByteArray :=
  let hi1 := Frame.set hi sCarry carry okCarry hhi
  if hasZeroInit then
    have hsz1 : hi1.size < USize.size :=
      (Frame.set_size hi sCarry carry okCarry hhi).symm ▸ hhi
    Frame.set hi1 sZero 0 (frameSet_slotOk okZero) hsz1
  else
    hi1

/-- Zero-bounds-check tail-recursive `mul_1` loop in linear `mem : ByteArray` (`USize` cursor,
`0` boxed `Nat`, `0` `lean_inc_ref(v_mem)`). -/
def mul1Core (hi : ByteArray) (sCarry sZero : Slot) (hasZeroInit : Bool)
    (okCarry : Frame.SlotOk hi sCarry) (okZero : Frame.SlotOk hi sZero)
    (hhi : hi.size < USize.size)
    (bOff oOff cnt : USize) (mul carry : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size)
    (hfitB : bOff.toNat + cnt.toNat * 8 ≤ mem.size)
    (hfitO : oOff.toNat + cnt.toNat * 8 ≤ mem.size) : Option (ByteArray × ByteArray) :=
  if h0 : cnt == 0 then
    some (finishAddMulHi hi sCarry sZero hasZeroInit carry okCarry okZero hhi, mem)
  else
    have hpos : 1 ≤ cnt.toNat := by
      have hne : cnt ≠ 0 := by intro he; simp [he] at h0
      exact Nat.pos_of_ne_zero fun hz => hne (USize.toNat.inj hz)
    have hmul : 8 ≤ cnt.toNat * 8 := by omega
    let bv := ld8 mem bOff (by omega) hsz
    let p := mul1Step bv mul carry
    let mem' := st8 mem oOff p.1 (by omega) hsz
    have hmem' : mem'.size = mem.size := ByteArray.size_usetUInt64LE mem oOff p.1 (by omega)
    have hsub : (cnt - 1).toNat = cnt.toNat - 1 := usize_sub1_toNat hpos
    have haddB : (bOff + 8).toNat = bOff.toNat + 8 := usize_add8_toNat hpos hsz hfitB
    have haddO : (oOff + 8).toNat = oOff.toNat + 8 := usize_add8_toNat hpos hsz hfitO
    have hrem : (cnt.toNat - 1) * 8 + 8 = cnt.toNat * 8 := by
      calc (cnt.toNat - 1) * 8 + 8
          = (cnt.toNat - 1 + 1) * 8 := by rw [Nat.add_mul, Nat.one_mul]
        _ = cnt.toNat * 8 := by rw [Nat.sub_add_cancel hpos]
    mul1Core hi sCarry sZero hasZeroInit okCarry okZero hhi
      (bOff + 8) (oOff + 8) (cnt - 1) mul p.2 mem' (hmem' ▸ hsz)
      (by rw [haddB, hsub, hmem']; omega)
      (by rw [haddO, hsub, hmem']; omega)
termination_by cnt.toNat
decreasing_by
  have hpos : 1 ≤ cnt.toNat := by
    have hne : cnt ≠ 0 := by intro he; simp [he] at h0
    exact Nat.pos_of_ne_zero fun hz => hne (USize.toNat.inj hz)
  rw [usize_sub1_toNat hpos]; omega

/-- Zero-bounds-check tail-recursive `addmul_1` loop in linear `mem : ByteArray` (`USize` cursor,
`0` boxed `Nat`, `0` `lean_inc_ref(v_mem)`). -/
def addMul1Core (hi : ByteArray) (sCarry sZero : Slot) (hasZeroInit : Bool)
    (okCarry : Frame.SlotOk hi sCarry) (okZero : Frame.SlotOk hi sZero)
    (hhi : hi.size < USize.size)
    (bOff oOff cnt : USize) (mul carry : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size)
    (hfitB : bOff.toNat + cnt.toNat * 8 ≤ mem.size)
    (hfitO : oOff.toNat + cnt.toNat * 8 ≤ mem.size) : Option (ByteArray × ByteArray) :=
  if h0 : cnt == 0 then
    some (finishAddMulHi hi sCarry sZero hasZeroInit carry okCarry okZero hhi, mem)
  else
    have hpos : 1 ≤ cnt.toNat := by
      have hne : cnt ≠ 0 := by intro he; simp [he] at h0
      exact Nat.pos_of_ne_zero fun hz => hne (USize.toNat.inj hz)
    have hmul : 8 ≤ cnt.toNat * 8 := by omega
    let bv := ld8 mem bOff (by omega) hsz
    let ov := ld8 mem oOff (by omega) hsz
    let p := addMul1Step bv ov mul carry
    let mem' := st8 mem oOff p.1 (by omega) hsz
    have hmem' : mem'.size = mem.size := ByteArray.size_usetUInt64LE mem oOff p.1 (by omega)
    have hsub : (cnt - 1).toNat = cnt.toNat - 1 := usize_sub1_toNat hpos
    have haddB : (bOff + 8).toNat = bOff.toNat + 8 := usize_add8_toNat hpos hsz hfitB
    have haddO : (oOff + 8).toNat = oOff.toNat + 8 := usize_add8_toNat hpos hsz hfitO
    have hrem : (cnt.toNat - 1) * 8 + 8 = cnt.toNat * 8 := by
      calc (cnt.toNat - 1) * 8 + 8
          = (cnt.toNat - 1 + 1) * 8 := by rw [Nat.add_mul, Nat.one_mul]
        _ = cnt.toNat * 8 := by rw [Nat.sub_add_cancel hpos]
    addMul1Core hi sCarry sZero hasZeroInit okCarry okZero hhi
      (bOff + 8) (oOff + 8) (cnt - 1) mul p.2 mem' (hmem' ▸ hsz)
      (by rw [haddB, hsub, hmem']; omega)
      (by rw [haddO, hsub, hmem']; omega)
termination_by cnt.toNat
decreasing_by
  have hpos : 1 ≤ cnt.toNat := by
    have hne : cnt ≠ 0 := by intro he; simp [he] at h0
    exact Nat.pos_of_ne_zero fun hz => hne (USize.toNat.inj hz)
  rw [usize_sub1_toNat hpos]; omega

end

/-- Exact `Nat` arithmetic guarantees derived from `checkAddMulBoundsU`. -/
public structure AddMulBoundsSpec (unroll4 : Bool) (sz : Nat)
    (idx0 lim bPtr oPtr : UInt64) : Prop where
  idx_lt : idx0.toNat < lim.toNat
  lim_mul8_le : lim.toNat * 8 ≤ sz
  cnt_toNat : (lim - idx0).toUSize.toNat = lim.toNat - idx0.toNat
  cnt_pos : 1 ≤ lim.toNat - idx0.toNat
  u4_dvd : unroll4 = true → (lim.toNat - idx0.toNat) % 4 = 0
  b_end_le : bPtr.toNat + lim.toNat * 8 ≤ sz
  o_end_le : oPtr.toNat + lim.toNat * 8 ≤ sz
  idxBytes_toNat : (idx0 <<< 3).toUSize.toNat = idx0.toNat * 8
  bStart_toNat : (bPtr.toUSize + (idx0 <<< 3).toUSize).toNat = bPtr.toNat + idx0.toNat * 8
  oStart_toNat : (oPtr.toUSize + (idx0 <<< 3).toUSize).toNat = oPtr.toNat + idx0.toNat * 8
  b_fit : (bPtr.toUSize + (idx0 <<< 3).toUSize).toNat + (lim - idx0).toUSize.toNat * 8 ≤ sz
  o_fit : (oPtr.toUSize + (idx0 <<< 3).toUSize).toNat + (lim - idx0).toUSize.toNat * 8 ≤ sz

public theorem checkAddMulBoundsU_spec {unroll4 : Bool} {mem : ByteArray}
    {idx0 lim bPtr oPtr : UInt64} (hsz : mem.size < USize.size)
    (hb : checkAddMulBoundsU unroll4 mem.usize idx0 lim bPtr oPtr = true) :
    AddMulBoundsSpec unroll4 mem.size idx0 lim bPtr oPtr := by
  have hszBit : USize.size = 2 ^ System.Platform.numBits := rfl
  have husz64 : USize.size ≤ 2 ^ 64 := USize.size_le
  have hmemU : mem.usize.toNat = mem.size := usize_byteArray_toNat hsz
  have hsz64 : mem.usize.toUInt64.toNat = mem.size := by
    rw [USize.toNat_toUInt64, hmemU]
  have hmax : (mem.usize.toUInt64 >>> 3).toNat = mem.size / 8 := by
    rw [UInt64.toNat_shiftRight, show (3 : UInt64).toNat % 64 = 3 by decide,
      Nat.shiftRight_eq_div_pow, hsz64]
  unfold checkAddMulBoundsU at hb
  dsimp only at hb
  split at hb
  · next hltLim =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hltLim
    obtain ⟨hidxLt, hlimLe⟩ := hltLim
    have hidxN : idx0.toNat < lim.toNat := hidxLt
    have hlimN : lim.toNat * 8 ≤ mem.size := by
      have : lim.toNat ≤ (mem.usize.toUInt64 >>> 3).toNat := UInt64.le_iff_toNat_le.mp hlimLe
      rw [hmax] at this
      omega
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq, decide_eq_true_eq] at hb
    rcases hb with ⟨⟨⟨⟨hu4, hbLe⟩, hlb⟩, hoLe⟩, hlo⟩
    have hbN : bPtr.toNat ≤ mem.size := by
      have : bPtr.toNat ≤ mem.usize.toUInt64.toNat := UInt64.le_iff_toNat_le.mp hbLe
      rwa [hsz64] at this
    have hoN : oPtr.toNat ≤ mem.size := by
      have : oPtr.toNat ≤ mem.usize.toUInt64.toNat := UInt64.le_iff_toNat_le.mp hoLe
      rwa [hsz64] at this
    have hlimBytes : (lim <<< 3).toNat = lim.toNat * 8 := by
      rw [UInt64.toNat_shiftLeft, show (3 : UInt64).toNat % 64 = 3 by decide,
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    have hsubB : (mem.usize.toUInt64 - bPtr).toNat = mem.size - bPtr.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ hbLe, hsz64]
    have hsubO : (mem.usize.toUInt64 - oPtr).toNat = mem.size - oPtr.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ hoLe, hsz64]
    have hbEnd : bPtr.toNat + lim.toNat * 8 ≤ mem.size := by
      have : (lim <<< 3).toNat ≤ (mem.usize.toUInt64 - bPtr).toNat := UInt64.le_iff_toNat_le.mp hlb
      rw [hlimBytes, hsubB] at this; omega
    have hoEnd : oPtr.toNat + lim.toNat * 8 ≤ mem.size := by
      have : (lim <<< 3).toNat ≤ (mem.usize.toUInt64 - oPtr).toNat := UInt64.le_iff_toNat_le.mp hlo
      rw [hlimBytes, hsubO] at this; omega
    have hcnt64 : (lim - idx0).toNat = lim.toNat - idx0.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hidxLt)
    have hcntU : (lim - idx0).toUSize.toNat = lim.toNat - idx0.toNat := by
      rw [UInt64.toNat_toUSize, hcnt64, ← hszBit, Nat.mod_eq_of_lt (by omega)]
    have hidxBytes : (idx0 <<< 3).toNat = idx0.toNat * 8 := by
      rw [UInt64.toNat_shiftLeft, show (3 : UInt64).toNat % 64 = 3 by decide,
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    have hidxBytesU : (idx0 <<< 3).toUSize.toNat = idx0.toNat * 8 := by
      rw [UInt64.toNat_toUSize, hidxBytes, ← hszBit, Nat.mod_eq_of_lt (by omega)]
    have hbPtrU : bPtr.toUSize.toNat = bPtr.toNat := by
      rw [UInt64.toNat_toUSize, ← hszBit, Nat.mod_eq_of_lt (by omega)]
    have hoPtrU : oPtr.toUSize.toNat = oPtr.toNat := by
      rw [UInt64.toNat_toUSize, ← hszBit, Nat.mod_eq_of_lt (by omega)]
    have hbStart : (bPtr.toUSize + (idx0 <<< 3).toUSize).toNat = bPtr.toNat + idx0.toNat * 8 := by
      rw [USize.toNat_add, hbPtrU, hidxBytesU, ← hszBit, Nat.mod_eq_of_lt (by omega)]
    have hoStart : (oPtr.toUSize + (idx0 <<< 3).toUSize).toNat = oPtr.toNat + idx0.toNat * 8 := by
      rw [USize.toNat_add, hoPtrU, hidxBytesU, ← hszBit, Nat.mod_eq_of_lt (by omega)]
    have hU4Mod : unroll4 = true → (lim.toNat - idx0.toNat) % 4 = 0 := by
      intro htr
      rcases hu4 with hf | hand
      · rw [htr] at hf; cases hf
      · have h0 := congrArg UInt64.toNat hand
        rw [UInt64.toNat_and, hcnt64] at h0
        change (lim.toNat - idx0.toNat) &&& (2 ^ 2 - 1) = 0 at h0
        rwa [Nat.and_two_pow_sub_one_eq_mod] at h0
    have hmulEq : (lim.toNat - idx0.toNat) * 8 = lim.toNat * 8 - idx0.toNat * 8 := by
      rw [Nat.sub_mul]
    refine ⟨hidxN, hlimN, hcntU, by omega, hU4Mod, hbEnd, hoEnd, hidxBytesU, hbStart, hoStart,
      ?_, ?_⟩
    · rw [hbStart, hcntU, hmulEq]; omega
    · rw [hoStart, hcntU, hmulEq]; omega
  · cases hb

@[expose] public section

/-- Core flat-`ByteArray` kernel executor with known `hmem : mem.size < USize.size` (`0` boxed
`Nat` operations, linear `v_mem`). -/
@[inline] def execAddMulHiWithMem (desc : AddMulDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) (hmem : mem.size < USize.size) :
    Option (ByteArray × ByteArray) :=
  if hIdx : slotOkFast hi hhi desc.sIdx then
  if hLim : slotOkFast hi hhi desc.sLim then
  if hB : slotOkFast hi hhi desc.sB then
  if hO : slotOkFast hi hhi desc.sO then
  if hMul : slotOkFast hi hhi desc.sMul then
  if hCarry : slotOkFast hi hhi desc.sCarry then
  if hZero : slotOkFast hi hhi desc.sZero then
    let okIdx := slotOkFast_sound hIdx
    let okLim := slotOkFast_sound hLim
    let okB := slotOkFast_sound hB
    let okO := slotOkFast_sound hO
    let okMul := slotOkFast_sound hMul
    let okCarry := slotOkFast_sound hCarry
    let okZero := slotOkFast_sound hZero
    let idx0 := Frame.get hi desc.sIdx okIdx hhi
    let lim := Frame.get hi desc.sLim okLim hhi
    let bPtr := Frame.get hi desc.sB okB hhi
    let oPtr := Frame.get hi desc.sO okO hhi
    let mul := Frame.get hi desc.sMul okMul hhi
    let carry0 := Frame.get hi desc.sCarry okCarry hhi
    let zeroOk := desc.hasZeroInit || (Frame.get hi desc.sZero okZero hhi == 0)
    if !zeroOk then none
    else if hbd : checkAddMulBoundsU desc.unroll4 mem.usize idx0 lim bPtr oPtr then
      have hspec := checkAddMulBoundsU_spec hmem hbd
      let cnt := (lim - idx0).toUSize
      let idxBytes := (idx0 <<< 3).toUSize
      let bOff := bPtr.toUSize + idxBytes
      let oOff := oPtr.toUSize + idxBytes
      let hi1 := Frame.set hi desc.sIdx lim okIdx hhi
      have hsz1 : hi1.size < USize.size := (Frame.set_size hi desc.sIdx lim okIdx hhi).symm ▸ hhi
      have okCarry1 : Frame.SlotOk hi1 desc.sCarry := frameSet_slotOk okCarry
      have okZero1 : Frame.SlotOk hi1 desc.sZero := frameSet_slotOk okZero
      if desc.isAddMul then
        addMul1Core hi1 desc.sCarry desc.sZero desc.hasZeroInit okCarry1 okZero1 hsz1
          bOff oOff cnt mul carry0 mem hmem hspec.b_fit hspec.o_fit
      else
        mul1Core hi1 desc.sCarry desc.sZero desc.hasZeroInit okCarry1 okZero1 hsz1
          bOff oOff cnt mul carry0 mem hmem hspec.b_fit hspec.o_fit
    else none
  else none
  else none
  else none
  else none
  else none
  else none
  else none

/-- Flat-`ByteArray` executor for `AddMulDesc` (Wave-4/5 `exec*Hi` signature). -/
@[inline] def execAddMulHi (desc : AddMulDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : Option (ByteArray × ByteArray) :=
  if hmem : mem.size < USize.size then
    execAddMulHiWithMem desc hi mem hhi hmem
  else
    none

/-! ## 3. Abstract `Mem 64` / `AVM.State` Reference Evaluators -/

/-- Execute `n` iterations of `mul_1` or `addmul_1` on `Mem 64` starting at index `j`. -/
def loopAddMulMem64 (isAddMul : Bool) (bPtr oPtr mul : UInt64) (m : Mem 64) :
    Nat → UInt64 → UInt64 → Option (Mem 64 × UInt64)
  | 0, _, carry => some (m, carry)
  | n + 1, j, carry =>
    let off := j <<< 3
    match AVM.memLoad m 8 false (bPtr + off) 0xffffffffffffffff with
    | none => none
    | some bv =>
      if isAddMul then
        match AVM.memLoad m 8 false (oPtr + off) 0xffffffffffffffff with
        | none => none
        | some ov =>
          let p := addMul1Step bv ov mul carry
          match AVM.memStore m 8 (oPtr + off) p.1 with
          | none => none
          | some m' => loopAddMulMem64 isAddMul bPtr oPtr mul m' n (j + 1) p.2
      else
        let p := mul1Step bv mul carry
        match AVM.memStore m 8 (oPtr + off) p.1 with
        | none => none
        | some m' => loopAddMulMem64 isAddMul bPtr oPtr mul m' n (j + 1) p.2

/-- Reference `List UInt64` frame + `Mem 64` transition matching `execAddMulHi`. -/
def execAddMulFrame (desc : AddMulDesc) (f : List UInt64) (m : Mem 64) :
    Option (List UInt64 × Mem 64) :=
  let idx0 := AVM.frameGet f desc.sIdx
  let lim := AVM.frameGet f desc.sLim
  let bPtr := AVM.frameGet f desc.sB
  let oPtr := AVM.frameGet f desc.sO
  let mul := AVM.frameGet f desc.sMul
  let carry0 := AVM.frameGet f desc.sCarry
  if !(desc.hasZeroInit || AVM.frameGet f desc.sZero == 0) then none
  else if !(idx0 < lim) then none
  else
    let cnt := lim - idx0
    if desc.unroll4 && ((cnt &&& 3) != 0) then none
    else
      match loopAddMulMem64 desc.isAddMul bPtr oPtr mul m cnt.toNat idx0 carry0 with
      | none => none
      | some (m', carryF) =>
        let f1 := AVM.frameSet f desc.sIdx lim
        let f2 := AVM.frameSet f1 desc.sCarry carryF
        let f3 := if desc.hasZeroInit then AVM.frameSet f2 desc.sZero 0 else f2
        some (f3, m')

/-- Whole macro-op transition in `AVM.State` for `AddMulDesc`. -/
def execAddMulAVM (desc : AddMulDesc) (fnEntry : Nat) (s : AVM.State) : Option AVM.State :=
  match execAddMulFrame desc s.frame s.mem with
  | none => none
  | some (f', m') => some { s with pc := fnEntry + desc.exitOff, frame := f', mem := m' }

/-! ## 4. Bytecode Loop Recognizer & Validator -/

/-- Architectural & carry slots carried between `matchLimb?` invocations. -/
structure AddMulMatchArch where
  sIdx : Slot
  sB : Slot
  sO : Slot
  sMul : Slot
  sZero : Slot
  isAddMul : Bool
  hasZeroInit : Bool
  sCarry : Slot
  hiPrev : Slot
  cAPrev : Slot
  cBPrev : Slot
  deriving DecidableEq, Repr, Inhabited

def matchAddM2? (ins : Instr) (base exp : Slot) : Option (Slot × Bool) :=
  match ins with
  | .addM dst a b 0xffffffffffffffff =>
    if a == base && b == exp then some (dst, false)
    else if a == exp && b == base then some (dst, true)
    else none
  | _ => none

def matchAddc2? (ins : Instr) (x0 y0 c0 : Slot) : Option (Slot × Slot × Bool) :=
  match ins with
  | .addc d0 d1 a b c 64 0xffffffffffffffff =>
    if c != c0 then none
    else if a == x0 && b == y0 then some (d0, d1, false)
    else if a == y0 && b == x0 then some (d0, d1, true)
    else none
  | _ => none

def matchLimbHdr? (slice : Array Instr) (off m : Nat) (arch? : Option AddMulMatchArch) :
    Option (Slot × Nat) :=
  if m == 0 then
    match slice[off]? with
    | some (.shlI _ sIdx 3 0xffffffffffffffff) => some (sIdx, off)
    | _ => none
  else
    match arch? with
    | none => none
    | some a =>
      match slice[off]? with
      | some (.addI jSlot sIdx' imm 0xffffffffffffffff) =>
        if sIdx' == a.sIdx && imm == UInt64.ofNat m then some (jSlot, off + 1) else none
      | _ => none

def matchAddMOpt? (ins : Instr) (tmpIdx : Slot) (arch? : Option AddMulMatchArch)
    (getSlot : AddMulMatchArch → Slot) : Option (Slot × Slot × Bool) :=
  match arch? with
  | none =>
    match ins with
    | .addM dst a b 0xffffffffffffffff =>
      if a == tmpIdx && b != tmpIdx then some (dst, b, true)
      else if b == tmpIdx && a != tmpIdx then some (dst, a, false)
      else none
    | _ => none
  | some arch =>
    match matchAddM2? ins (getSlot arch) tmpIdx with
    | some (dst, comm) => some (dst, getSlot arch, comm)
    | none => none

def matchMulOp? (mx my bVal : Slot) (arch? : Option AddMulMatchArch) : Option (Slot × Bool) :=
  match arch? with
  | none =>
    if mx == bVal && my != bVal then some (my, false)
    else if my == bVal && mx != bVal then some (mx, true)
    else none
  | some arch =>
    if mx == bVal && my == arch.sMul then some (arch.sMul, false)
    else if my == bVal && mx == arch.sMul then some (arch.sMul, true)
    else none

def matchZAndSZero? (slice : Array Instr) (off0 m : Nat) (arch? : Option AddMulMatchArch) :
    Option (Bool × Nat × Slot) :=
  let (zInitHere, zCand?, off1) :=
    if m == 0 then
      match slice[off0 + 4]? with
      | some (.movI sZ 0) => (true, some sZ, off0 + 5)
      | _ => (false, none, off0 + 4)
    else (false, none, off0 + 4)
  match arch? with
  | some arch => some (zInitHere, off1, arch.sZero)
  | none =>
    match slice[off1]? with
    | some (.addc _ _ _ _ c 64 0xffffffffffffffff) =>
      if zCand?.all (· == c) then some (zInitHere, off1, c) else none
    | _ => none

def matchAddcFromOpt? (slice : Array Instr) (off : Nat) (sZero : Slot)
    (cinWord? : Option Slot) (lo cInBit : Slot) :
    Option (Slot × Slot × Slot × Bool) :=
  match cinWord?, slice[off]? with
  | some cinW, some (.addc d0 d1 a b c 64 0xffffffffffffffff) =>
    if c != cInBit then none
    else if a == lo && b == cinW then some (d0, d1, cinW, false)
    else if a == cinW && b == lo then some (d0, d1, cinW, true)
    else none
  | none, some (.addc d0 d1 a b c 64 0xffffffffffffffff) =>
    if c != sZero then none
    else if a == lo && b != lo then some (d0, d1, b, false)
    else if b == lo && a != lo then some (d0, d1, a, true)
    else none
  | _, _ => none

def matchLimbOAndStore? (slice : Array Instr) (off1 m : Nat) (jSlot tmpIdx : Slot)
    (bAddr bVal lo hi loA cA sB sMul sZero sCarryOrHi : Slot)
    (addBComm mulComm addcAComm zInitHere : Bool)
    (arch? : Option AddMulMatchArch) :
    Option (AddMulLimbLay × Nat × AddMulMatchArch) :=
  let oMatch? : Option (Slot × Slot × Bool) :=
    match slice[off1 + 1]? with
    | none => none
    | some insAddO => matchAddMOpt? insAddO tmpIdx arch? (·.sO)
  match oMatch? with
  | none => none
  | some (dstAddr, sO, addOComm) =>
    match slice[off1 + 2]? with
    | some (.st8 sum' dstAddr') =>
      if arch?.all (!·.isAddMul) && sum' == loA && dstAddr' == dstAddr then
        let lay : AddMulLimbLay :=
          { m, jSlot, tmpIdx, bAddr, bVal, lo, hi, loA, cA, dstAddr,
            ov := 0, sum := loA, cB := cA, addBComm, mulComm, addcAComm,
            addOComm, addcBComm := false, zeroInitHere := zInitHere }
        let archOut : AddMulMatchArch :=
          match arch? with
          | none =>
            { sIdx := jSlot, sB, sO, sMul, sZero, isAddMul := false,
              hasZeroInit := zInitHere, sCarry := sCarryOrHi,
              hiPrev := hi, cAPrev := cA, cBPrev := cA }
          | some a => { a with hiPrev := hi, cAPrev := cA, cBPrev := cA }
        some (lay, off1 + 3, archOut)
      else none
    | some (.ld8 ov dstAddr' 0xffffffffffffffff) =>
      if arch?.all (·.isAddMul) && dstAddr' == dstAddr then
        let cinBitB := match arch? with | none => sZero | some a => a.cBPrev
        match slice[off1 + 3]?, slice[off1 + 4]? with
        | some insAddcB, some (.st8 sum' dstAddr'') =>
          match matchAddc2? insAddcB ov loA cinBitB with
          | none => none
          | some (sum, cB, addcBComm) =>
            if sum' == sum && dstAddr'' == dstAddr then
              let lay : AddMulLimbLay :=
                { m, jSlot, tmpIdx, bAddr, bVal, lo, hi, loA, cA, dstAddr,
                  ov, sum, cB, addBComm, mulComm, addcAComm,
                  addOComm, addcBComm, zeroInitHere := zInitHere }
              let archOut : AddMulMatchArch :=
                match arch? with
                | none =>
                  { sIdx := jSlot, sB, sO, sMul, sZero, isAddMul := true,
                    hasZeroInit := zInitHere, sCarry := sCarryOrHi,
                    hiPrev := hi, cAPrev := cA, cBPrev := cB }
                | some a => { a with hiPrev := hi, cAPrev := cA, cBPrev := cB }
              some (lay, off1 + 5, archOut)
            else none
        | _, _ => none
      else none
    | _ => none

/-- Match one limb (`m = 0` or `m ∈ {1,2,3}`) starting at `off`. -/
def matchLimb? (slice : Array Instr) (off m : Nat) (arch? : Option AddMulMatchArch) :
    Option (AddMulLimbLay × Nat × AddMulMatchArch) :=
  match matchLimbHdr? slice off m arch? with
  | none => none
  | some (jSlot, off0) =>
    match slice[off0]?, slice[off0 + 1]?, slice[off0 + 2]?, slice[off0 + 3]? with
    | some (.shlI tmpIdx jSlot' 3 0xffffffffffffffff),
      some insAddB,
      some (.ld8 bVal bAddr' 0xffffffffffffffff),
      some (.umulw lo hi mx my 64 0xffffffffffffffff) =>
      if jSlot' != jSlot then none
      else
        match matchAddMOpt? insAddB tmpIdx arch? (·.sB) with
        | none => none
        | some (bAddr, sB, addBComm) =>
          if bAddr' != bAddr then none
          else
            match matchMulOp? mx my bVal arch? with
            | none => none
            | some (sMul, mulComm) =>
              match matchZAndSZero? slice off0 m arch? with
              | none => none
              | some (zInitHere, off1, sZero) =>
                let cinW? := arch?.map (·.hiPrev)
                let cinBitA := match arch? with | none => sZero | some a => a.cAPrev
                match matchAddcFromOpt? slice off1 sZero cinW? lo cinBitA with
                | none => none
                | some (loA, cA, sCarryOrHi, addcAComm) =>
                  matchLimbOAndStore? slice off1 m jSlot tmpIdx bAddr bVal lo hi loA cA
                    sB sMul sZero sCarryOrHi addBComm mulComm addcAComm zInitHere arch?
    | _, _, _, _ => none

def matchFoldAndLatch? (fnEntry : Nat) (slice : Array Instr) (hdr foldOff : Nat)
    (arch : AddMulMatchArch) (unroll4 : Bool) :
    Option (Slot × Slot × Slot × Slot × Bool × Bool × Bool × Nat × Nat × Bool) :=
  let foldRes? :=
    if !arch.isAddMul then
      match slice[foldOff]? with
      | some insF1 =>
        match matchAddc2? insF1 arch.hiPrev arch.sZero arch.cAPrev with
        | some (sC, deadC1, comm1) =>
          if sC == arch.sCarry then
            some (sC, deadC1, (0 : Slot), false, comm1, false, foldOff + 1)
          else none
        | none => none
      | none => none
    else
      match slice[foldOff]?, slice[foldOff + 1]? with
      | some insF1, some insF2 =>
        let tryOrder (cFirst cSecond : Slot) (swapped : Bool) :=
          match matchAddc2? insF1 arch.hiPrev arch.sZero cFirst with
          | some (tFold, deadC1, comm1) =>
            match matchAddc2? insF2 tFold arch.sZero cSecond with
            | some (sC, deadC2, comm2) =>
              if sC == arch.sCarry then
                some (tFold, deadC1, deadC2, swapped, comm1, comm2, foldOff + 2)
              else none
            | none => none
          | none => none
        match tryOrder arch.cAPrev arch.cBPrev false with
        | some r => some r
        | none => tryOrder arch.cBPrev arch.cAPrev true
      | _, _ => none
  match foldRes? with
  | none => none
  | some (tFold, deadC1, deadC2, foldCarrySwap, fold1Comm, fold2Comm, latchOff) =>
    let latchRes? : Option (Slot × Nat) :=
      if !unroll4 then
        match slice[latchOff]? with
        | some (.incjlt sI sLim backPc) =>
          if sI == arch.sIdx && fnEntry ≤ backPc.toNat && backPc.toNat - fnEntry == hdr then
            some (sLim, latchOff + 1 - hdr)
          else none
        | _ => none
      else
        match slice[latchOff]?, slice[latchOff + 1]? with
        | some (.addI sI0 sI1 4 0xffffffffffffffff), some (.jult sI2 sLim backPc) =>
          if sI0 == arch.sIdx && sI1 == arch.sIdx && sI2 == arch.sIdx &&
              fnEntry ≤ backPc.toNat && backPc.toNat - fnEntry == hdr then
            some (sLim, latchOff + 2 - hdr)
          else none
        | _, _ => none
    match latchRes? with
    | none => none
    | some (sLim, bodyLen) =>
      let afterOff := hdr + bodyLen
      if afterOff ≤ slice.size then
        match slice[afterOff]? with
        | some (.jmp exitPc) =>
          if fnEntry ≤ exitPc.toNat && exitPc.toNat - fnEntry < slice.size then
            some (sLim, tFold, deadC1, deadC2, foldCarrySwap, fold1Comm, fold2Comm,
              bodyLen, exitPc.toNat - fnEntry, true)
          else
            if afterOff < slice.size then
              some (sLim, tFold, deadC1, deadC2, foldCarrySwap, fold1Comm, fold2Comm,
                bodyLen, afterOff, false)
            else none
        | _ =>
          if afterOff < slice.size then
            some (sLim, tFold, deadC1, deadC2, foldCarrySwap, fold1Comm, fold2Comm,
              bodyLen, afterOff, false)
          else none
      else none

/-- All slots written inside one limb `l` (excluding `sZero` when `l.zeroInitHere`). -/
def limbWrittenSlots (isAddMul : Bool) (l : AddMulLimbLay) : List Slot :=
  (if l.m == 0 then [] else [l.jSlot]) ++
  [l.tmpIdx, l.bAddr, l.bVal, l.lo, l.hi, l.loA, l.cA, l.dstAddr] ++
  (if isAddMul then [l.ov, l.sum, l.cB] else [])

/-- Check slot distinctness, invariant preservation, and intra-limb non-clobbering for one limb.
-/
def validateLimb (ns : Nat) (d : AddMulDesc) (exitLive : Array Bool)
    (prevCarries : List Slot) (l : AddMulLimbLay) : Option (List Slot) :=
  let inv : List Slot := [d.sIdx, d.sLim, d.sB, d.sO, d.sMul, d.sZero]
  let wr := limbWrittenSlots d.isAddMul l
  let allInBounds := wr.all fun s => s.toNat < ns
  let noInvWrite := wr.all fun s => !inv.contains s
  let noDeadExitClobber := wr.all fun s => s == d.sCarry || !(exitLive.getD s.toNat false)
  let jOk := l.m == 0 || !prevCarries.contains l.jSlot
  let cBOnly := if d.isAddMul && l.m != 0 then [prevCarries.getD 2 d.sCarry] else []
  let intraOk :=
    !prevCarries.contains l.tmpIdx &&
    !prevCarries.contains l.bAddr && l.bAddr != l.tmpIdx &&
    !prevCarries.contains l.bVal && l.bVal != l.tmpIdx &&
    l.lo != l.hi && !prevCarries.contains l.lo && !prevCarries.contains l.hi &&
    l.lo != l.tmpIdx && l.hi != l.tmpIdx &&
    (!l.zeroInitHere ||
      (!prevCarries.contains d.sZero && d.sZero != l.tmpIdx &&
       d.sZero != l.lo && d.sZero != l.hi)) &&
    l.loA != l.cA && l.loA != l.tmpIdx && l.cA != l.tmpIdx &&
    l.loA != l.hi && l.cA != l.hi &&
    !cBOnly.contains l.loA && !cBOnly.contains l.cA &&
    l.dstAddr != l.loA && l.dstAddr != l.hi && l.dstAddr != l.cA &&
    !cBOnly.contains l.dstAddr &&
    (!d.isAddMul ||
      (l.ov != l.dstAddr && l.ov != l.loA && l.ov != l.hi && l.ov != l.cA &&
       !cBOnly.contains l.ov &&
       l.sum != l.cB && l.sum != l.dstAddr && l.cB != l.dstAddr &&
       l.sum != l.hi && l.cB != l.hi && l.sum != l.cA && l.cB != l.cA))
  if allInBounds && noInvWrite && noDeadExitClobber && jOk && intraOk then
    some (if d.isAddMul then [l.hi, l.cA, l.cB] else [l.hi, l.cA])
  else
    none

/-- Validate all distinctness, bounds, and liveness constraints for `(d, lay)`. -/
def validateAddMul (ns : Nat) (liveIn : Array (Array Bool))
    (d : AddMulDesc) (lay : AddMulLayout) : Bool :=
  let inv : List Slot := [d.sIdx, d.sLim, d.sB, d.sO, d.sMul, d.sZero]
  let archOk :=
    d.sIdx.toNat < ns && d.sLim.toNat < ns && d.sB.toNat < ns && d.sO.toNat < ns &&
    d.sMul.toNat < ns && d.sCarry.toNat < ns && d.sZero.toNat < ns &&
    d.sIdx != d.sLim && d.sIdx != d.sB && d.sIdx != d.sO &&
    d.sIdx != d.sMul && d.sIdx != d.sCarry && d.sIdx != d.sZero &&
    (!d.hasZeroInit ||
      (d.sZero != d.sLim && d.sZero != d.sB && d.sZero != d.sO && d.sZero != d.sMul)) &&
    !inv.contains d.sCarry
  let hdrLive := liveIn.getD d.headerOff #[]
  let exitLive := liveIn.getD d.exitOff #[]
  let liveOk :=
    hdrLive.size == ns && exitLive.size == ns && addMulDescSlotsLive hdrLive d
  let carriesOut? : Option (List Slot) :=
    match validateLimb ns d exitLive [d.sCarry] lay.l0, lay.tail3? with
    | some c0, none => some c0
    | some c0, some (l1, l2, l3) =>
      match validateLimb ns d exitLive c0 l1 with
      | none => none
      | some c1 =>
        match validateLimb ns d exitLive c1 l2 with
        | none => none
        | some c2 => validateLimb ns d exitLive c2 l3
    | _, _ => none
  match archOk && liveOk, carriesOut? with
  | true, some cLast =>
    if !d.isAddMul then
      lay.deadC1.toNat < ns && lay.deadC1 != d.sCarry && !inv.contains lay.deadC1 &&
      !(exitLive.getD lay.deadC1.toNat false)
    else
      let secondC := if lay.foldCarrySwap then cLast.getD 1 0 else cLast.getD 2 0
      lay.tFold.toNat < ns && lay.deadC1.toNat < ns && lay.deadC2.toNat < ns &&
      lay.deadC1 != lay.tFold && lay.tFold != secondC && lay.deadC1 != secondC &&
      !inv.contains lay.tFold && !inv.contains lay.deadC1 &&
      lay.deadC2 != d.sCarry && !inv.contains lay.deadC2 &&
      (lay.tFold == d.sCarry || !(exitLive.getD lay.tFold.toNat false)) &&
      !(exitLive.getD lay.deadC1.toNat false) &&
      !(exitLive.getD lay.deadC2.toNat false)
  | _, _ => false

/-- Recognize and validate a `mul_1` or `addmul_1` (`1x` or `4x`) loop at offset `hdr` inside `fn`,
returning both `AddMulDesc` and the matched `AddMulLayout` for proof replay. -/
def matchAddMulAt (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (hdr : Nat) : Option (AddMulDesc × AddMulLayout) :=
  let _ := fns
  let ns := fn.numSlots.toNat
  let fnEntry := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size then none
  else
    match matchLimb? slice hdr 0 none with
    | none => none
    | some (l0, off1, arch0) =>
      let tryKind (unroll4 : Bool) : Option (AddMulDesc × AddMulLayout) :=
        let tailRes? : Option (Option (AddMulLimbLay × AddMulLimbLay × AddMulLimbLay) ×
            Nat × AddMulMatchArch) :=
          if !unroll4 then some (none, off1, arch0)
          else
            match matchLimb? slice off1 1 (some arch0) with
            | none => none
            | some (l1, off2, arch1) =>
              match matchLimb? slice off2 2 (some arch1) with
              | none => none
              | some (l2, off3, arch2) =>
                match matchLimb? slice off3 3 (some arch2) with
                | none => none
                | some (l3, off4, arch3) => some (some (l1, l2, l3), off4, arch3)
        match tailRes? with
        | none => none
        | some (tail3?, foldOff, archF) =>
          match matchFoldAndLatch? fnEntry slice hdr foldOff archF unroll4 with
          | none => none
          | some (sLim, tFold, deadC1, deadC2, foldCarrySwap, fold1Comm, fold2Comm,
              loopBodyLen, exitOff, hasJmp) =>
            let d : AddMulDesc :=
              { sIdx := archF.sIdx, sLim, sB := archF.sB, sO := archF.sO,
                sMul := archF.sMul, sCarry := archF.sCarry, sZero := archF.sZero,
                isAddMul := archF.isAddMul, unroll4, hasZeroInit := archF.hasZeroInit,
                headerOff := hdr, exitOff }
            let lay : AddMulLayout :=
              { l0, tail3?, tFold, deadC1, deadC2, foldCarrySwap, fold1Comm, fold2Comm,
                loopBodyLen, hasJmp }
            if validateAddMul ns liveIn d lay then some (d, lay) else none
      match tryKind true with
      | some res => some res
      | none => tryKind false

/-- Decidable recognizer & validator for an `AddMulKernel` loop at offset `hdr` inside `fn`. -/
def checkAddMulAt (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (hdr : Nat) : Option AddMulDesc :=
  (matchAddMulAt fns fn slice liveIn hdr).map Prod.fst

/-- Fast linear filter checking whether an instruction is a 64-bit widening multiply (`umulw`). -/
@[inline] def isAddMulTriggerInstr : Instr → Bool
  | .umulw _ _ _ _ 64 0xffffffffffffffff => true
  | _ => false

/-- Discover and validate all `AddMulKernel` loops in function `fn`. -/
def recognizeFnAddMul (P : Prog) (fn : FnInfo) : Array AddMulDesc :=
  let slice := extractSlice P.code fn
  if !slice.any isAddMulTriggerInstr then #[]
  else
    let liveIn := computeLiveHints P.fns fn slice
    if !checkFnLive P.fns fn slice liveIn then #[]
    else
      Id.run do
        let mut acc : Array AddMulDesc := #[]
        for hdr in [:slice.size] do
          match checkAddMulAt P.fns fn slice liveIn hdr with
          | none => pure ()
          | some desc => acc := acc.push desc
        return acc

/-- Discover and validate all `AddMulKernel` loops across program `P`. -/
def recognizeProgAddMul (P : Prog) : Array (Nat × AddMulDesc) :=
  Id.run do
    let mut acc : Array (Nat × AddMulDesc) := #[]
    for fnIdx in [:P.fns.size] do
      let fn := P.fns[fnIdx]!
      for d in recognizeFnAddMul P fn do
        acc := acc.push (fnIdx, d)
    return acc

/-- Validate an array of `(fnIdx, AddMulDesc)` side-table entries against `P`. -/
def checkAddMulSideTable (P : Prog) (entries : Array (Nat × AddMulDesc)) : Bool :=
  allBelow entries.size fun i =>
    let (fnIdx, d) := entries.getD i (0, default)
    match P.fns[fnIdx]? with
    | none => false
    | some fn =>
      let slice := extractSlice P.code fn
      let liveIn := computeLiveHints P.fns fn slice
      checkFnLive P.fns fn slice liveIn &&
        checkAddMulAt P.fns fn slice liveIn d.headerOff == some d &&
        addMulDescSlotsLive (liveIn.getD d.headerOff #[]) d

end

end LeanQbe.T.FastInterp
