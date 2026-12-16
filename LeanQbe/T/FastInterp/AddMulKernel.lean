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

public section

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
  deriving Repr, Inhabited

@[expose] section
deriving instance BEq for AddMulDesc
end

theorem addMulDesc_beq_iff (a b : AddMulDesc) : (a == b) = true ↔ a = b := by
  cases a; cases b
  change (_ && _) = true ↔ _
  simp only [Bool.and_eq_true, beq_iff_eq, AddMulDesc.mk.injEq]

instance : DecidableEq AddMulDesc := fun a b =>
  if h : (a == b) = true then isTrue ((addMulDesc_beq_iff a b).mp h)
  else isFalse fun heq => h ((addMulDesc_beq_iff a b).mpr heq)

/-- Check that every slot read upon entering `execAddMulHi` is marked live in `row`. -/
@[expose, inline] def addMulDescSlotsLive (row : Array Bool) (d : AddMulDesc) : Bool :=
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
  deriving BEq, Inhabited

theorem addMulLimbLay_beq_iff (a b : AddMulLimbLay) : (a == b) = true ↔ a = b := by
  cases a; cases b
  change (_ && _) = true ↔ _
  simp only [Bool.and_eq_true, beq_iff_eq, AddMulLimbLay.mk.injEq]

instance : DecidableEq AddMulLimbLay := fun a b =>
  if h : (a == b) = true then isTrue ((addMulLimbLay_beq_iff a b).mp h)
  else isFalse fun heq => h ((addMulLimbLay_beq_iff a b).mpr heq)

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
  deriving BEq, Inhabited

theorem addMulLayout_beq_iff (a b : AddMulLayout) : (a == b) = true ↔ a = b := by
  haveI : ReflBEq AddMulLimbLay := ⟨fun {x} => (addMulLimbLay_beq_iff x x).mpr rfl⟩
  haveI : LawfulBEq AddMulLimbLay := ⟨fun {x y} h => (addMulLimbLay_beq_iff x y).mp h⟩
  cases a; cases b
  change (_ && _) = true ↔ _
  simp only [Bool.and_eq_true, beq_iff_eq, AddMulLayout.mk.injEq]

instance : DecidableEq AddMulLayout := fun a b =>
  if h : (a == b) = true then isTrue ((addMulLayout_beq_iff a b).mp h)
  else isFalse fun heq => h ((addMulLayout_beq_iff a b).mpr heq)

/-! ## 2. Pure Word Helpers & Linear-Memory `USize`/`UInt64` Loop Cores -/

/-- Module-local `@[noinline]` 64x64 -> high-64 unsigned product (`= Word.mulHi64`), preventing
Lean LCNF CSE of the 32-bit halves across `a * b` and `addMulHi64 a b` in `clang -O3`. -/
@[expose, noinline] def addMulHi64 (a b : UInt64) : UInt64 :=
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
@[expose, inline] def mul1Step (bv mul carry : UInt64) : UInt64 × UInt64 :=
  let lo := bv * mul
  let hi := addMulHi64 bv mul
  let s0 := lo + carry
  let c0 : UInt64 := if s0 < lo then 1 else 0
  (s0, hi + c0)

/-- Single-limb `addmul_1` transition: `bv * mul + carry + ov = sum + carryOut * 2^64`. -/
@[expose, inline] def addMul1Step (bv ov mul carry : UInt64) : UInt64 × UInt64 :=
  let lo := bv * mul
  let hi := addMulHi64 bv mul
  let loA := lo + carry
  let cA : UInt64 := if loA < lo then 1 else 0
  let sum := ov + loA
  let cB : UInt64 := if sum < ov then 1 else 0
  (sum, hi + cA + cB)

/-- Fast `USize` slot bounds predicate equivalent to `Frame.SlotOk hi s`. -/
@[expose, inline] def slotOkFast (hi : ByteArray) (hhi : hi.size < USize.size) (s : Slot) : Bool :=
  let _ := hhi
  s.toUSize * 8 + 7 < hi.usize

/-- `O(1)` unboxed `USize`/`UInt64` guard ensuring wrap-free iteration (`cnt ≥ 1`, divisible by `4`
when `unroll4 = true`) and
`[bPtr + idx0*8, bPtr + lim*8) ∪ [oPtr + idx0*8, oPtr + lim*8) ⊆ [0, sz)`. -/
@[expose, inline] def checkAddMulBoundsU (unroll4 : Bool) (sz : USize)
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

private theorem usize_ofNat_small (n : Nat) (hn : n < 2 ^ 32) : (USize.ofNat n).toNat = n := by
  have hszBit : USize.size = 2 ^ System.Platform.numBits := rfl
  rw [USize.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hn (hszBit ▸ USize.le_size))]

public theorem usize_byteArray_toNat {b : ByteArray} (h : b.size < USize.size) :
    b.usize.toNat = b.size := by
  have hszBit : USize.size = 2 ^ System.Platform.numBits := rfl
  change (USize.ofNat b.size).toNat = b.size
  rw [USize.toNat_ofNat', ← hszBit, Nat.mod_eq_of_lt h]

public theorem slotOkFast_sound {hi : ByteArray} {hhi : hi.size < USize.size} {s : Slot}
    (h : slotOkFast hi hhi s = true) : Frame.SlotOk hi s := by
  have hs : s.toNat < 65536 := s.toBitVec.isLt
  have hlt32 : s.toNat * 8 + 7 < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hs (by decide)) 7)
      (by decide)
  have h7 : (7 : USize).toNat = 7 := usize_ofNat_small 7 (by decide)
  have hhiu : hi.usize.toNat = hi.size := usize_byteArray_toNat hhi
  have hadd : (s.toUSize * 8 + 7).toNat = s.toNat * 8 + 7 := by
    rw [USize.toNat_add, show (s.toUSize * 8).toNat = s.toNat * 8 from Frame.slotOff_toNat s,
      h7, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt32 USize.le_size)]
  have hlt : (s.toUSize * 8 + 7).toNat < hi.usize.toNat :=
    USize.lt_iff_toNat_lt.mp (of_decide_eq_true h)
  rw [hadd, hhiu] at hlt; exact hlt

public theorem usize_add8_toNat {off : USize} {cnt sz : Nat}
    (hcnt : 1 ≤ cnt) (hsz : sz < USize.size) (hfit : off.toNat + cnt * 8 ≤ sz) :
    (off + 8).toNat = off.toNat + 8 := by
  have h8 : (8 : USize).toNat = 8 := usize_ofNat_small 8 (by decide)
  have hmul : 8 ≤ cnt * 8 := Nat.one_mul 8 ▸ Nat.mul_le_mul_right 8 hcnt
  have hlt : off.toNat + 8 < 2 ^ System.Platform.numBits :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left hmul _) hfit) hsz
  rw [USize.toNat_add, h8, Nat.mod_eq_of_lt hlt]

public theorem usize_sub1_toNat {cnt : USize} (hpos : 1 ≤ cnt.toNat) :
    (cnt - 1).toNat = cnt.toNat - 1 := by
  have h1 : (1 : USize).toNat = 1 := usize_ofNat_small 1 (by decide)
  rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, h1]; exact hpos), h1]

public theorem frameSet_slotOk {hi : ByteArray} {s d : Slot} {v : UInt64}
    {hd : Frame.SlotOk hi d} {hhi : hi.size < USize.size}
    (hs : Frame.SlotOk hi s) : Frame.SlotOk (Frame.set hi d v hd hhi) s := by
  unfold Frame.SlotOk; rw [Frame.set_size]; exact hs

public theorem cnt_pos_of_bne0 {cnt : USize} (h0 : ¬ (cnt == 0) = true) : 1 ≤ cnt.toNat :=
  Nat.pos_of_ne_zero fun hz => h0 (beq_iff_eq.mpr (USize.toNat.inj hz))

public theorem off_add7_lt_of_fit {off cnt sz : Nat} (hpos : 1 ≤ cnt)
    (hfit : off + cnt * 8 ≤ sz) : off + 7 < sz := by
  have hmul : 8 ≤ cnt * 8 := Nat.one_mul 8 ▸ Nat.mul_le_mul_right 8 hpos
  exact Nat.lt_of_succ_le (Nat.le_trans (Nat.add_le_add_left hmul off) hfit)

public theorem off_add8_le_of_fit {off cnt sz : Nat} (hpos : 1 ≤ cnt)
    (hfit : off + cnt * 8 ≤ sz) : off + 8 ≤ sz :=
  Nat.le_trans (Nat.add_le_add_left (Nat.one_mul 8 ▸ Nat.mul_le_mul_right 8 hpos) off) hfit

public theorem fit_step_add8 {off cnt : USize} {sz sz' : Nat} (hpos : 1 ≤ cnt.toNat)
    (hsz : sz < USize.size) (hfit : off.toNat + cnt.toNat * 8 ≤ sz) (hsz' : sz' = sz) :
    (off + 8).toNat + (cnt - 1).toNat * 8 ≤ sz' := by
  rw [usize_add8_toNat hpos hsz hfit, usize_sub1_toNat hpos, hsz', Nat.add_assoc,
    Nat.add_comm 8 ((cnt.toNat - 1) * 8), ← Nat.succ_mul, Nat.succ_eq_add_one,
    Nat.sub_add_cancel hpos]
  exact hfit

private theorem cnt_sub1_lt {cnt : USize} (h0 : ¬ (cnt == 0) = true) :
    (cnt - 1).toNat < cnt.toNat := by
  have hpos := cnt_pos_of_bne0 h0
  rw [usize_sub1_toNat hpos]
  exact Nat.sub_lt hpos (by decide)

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
    have hpos : 1 ≤ cnt.toNat := cnt_pos_of_bne0 h0
    let bv := ld8 mem bOff (off_add7_lt_of_fit hpos hfitB) hsz
    let p := mul1Step bv mul carry
    let mem' := st8 mem oOff p.1 (off_add7_lt_of_fit hpos hfitO) hsz
    have hmem' : mem'.size = mem.size :=
      ByteArray.size_usetUInt64LE mem oOff p.1 (off_add8_le_of_fit hpos hfitO)
    mul1Core hi sCarry sZero hasZeroInit okCarry okZero hhi
      (bOff + 8) (oOff + 8) (cnt - 1) mul p.2 mem' (hmem' ▸ hsz)
      (fit_step_add8 hpos hsz hfitB hmem')
      (fit_step_add8 hpos hsz hfitO hmem')
termination_by cnt.toNat
decreasing_by exact cnt_sub1_lt h0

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
    have hpos : 1 ≤ cnt.toNat := cnt_pos_of_bne0 h0
    let bv := ld8 mem bOff (off_add7_lt_of_fit hpos hfitB) hsz
    let ov := ld8 mem oOff (off_add7_lt_of_fit hpos hfitO) hsz
    let p := addMul1Step bv ov mul carry
    let mem' := st8 mem oOff p.1 (off_add7_lt_of_fit hpos hfitO) hsz
    have hmem' : mem'.size = mem.size :=
      ByteArray.size_usetUInt64LE mem oOff p.1 (off_add8_le_of_fit hpos hfitO)
    addMul1Core hi sCarry sZero hasZeroInit okCarry okZero hhi
      (bOff + 8) (oOff + 8) (cnt - 1) mul p.2 mem' (hmem' ▸ hsz)
      (fit_step_add8 hpos hsz hfitB hmem')
      (fit_step_add8 hpos hsz hfitO hmem')
termination_by cnt.toNat
decreasing_by exact cnt_sub1_lt h0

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
  have hsz64 : mem.usize.toUInt64.toNat = mem.size := by
    rw [USize.toNat_toUInt64, usize_byteArray_toNat hsz]
  have hmax : (mem.usize.toUInt64 >>> 3).toNat = mem.size / 8 := by
    rw [UInt64.toNat_shiftRight, show (3 : UInt64).toNat % 64 = 3 by decide,
      Nat.shiftRight_eq_div_pow, hsz64]
  unfold checkAddMulBoundsU at hb; dsimp only at hb; split at hb
  · next hltLim =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hltLim
    obtain ⟨hidxLt, hlimLe⟩ := hltLim
    have hidxN : idx0.toNat < lim.toNat := hidxLt
    have hlimN : lim.toNat * 8 ≤ mem.size := by
      have hle : lim.toNat ≤ (mem.usize.toUInt64 >>> 3).toNat := UInt64.le_iff_toNat_le.mp hlimLe
      rw [hmax] at hle
      exact Nat.le_trans (Nat.mul_le_mul_right 8 hle) (Nat.div_mul_le_self mem.size 8)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq, decide_eq_true_eq] at hb
    rcases hb with ⟨⟨⟨⟨hu4, hbLe⟩, hlb⟩, hoLe⟩, hlo⟩
    have hmem64 : mem.size < 2 ^ 64 := Nat.lt_of_lt_of_le hsz husz64
    have shl3 : ∀ {x : UInt64}, x.toNat * 8 ≤ mem.size → (x <<< 3).toNat = x.toNat * 8 := by
      intro x hx; rw [UInt64.toNat_shiftLeft, show (3 : UInt64).toNat % 64 = 3 by decide,
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hx hmem64)]
    have toUS : ∀ {x : UInt64}, x.toNat ≤ mem.size → x.toUSize.toNat = x.toNat := by
      intro x hx; rw [UInt64.toNat_toUSize, ← hszBit, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hx hsz)]
    have hlimBytes := shl3 hlimN
    have hcnt64 : (lim - idx0).toNat = lim.toNat - idx0.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hidxLt)
    have hlimLeMem : lim.toNat ≤ mem.size :=
      Nat.le_trans (Nat.le_mul_of_pos_right lim.toNat (by decide)) hlimN
    have hcntU := toUS (by
      rw [hcnt64]; exact Nat.le_trans (Nat.sub_le _ _) hlimLeMem : (lim - idx0).toNat ≤ mem.size)
    rw [hcnt64] at hcntU
    have hidxMulLe : idx0.toNat * 8 ≤ mem.size :=
      Nat.le_trans (Nat.mul_le_mul_right 8 (Nat.le_of_lt hidxN)) hlimN
    have hidxBytes := shl3 hidxMulLe
    have hidxBytesU := toUS (by rw [hidxBytes]; exact hidxMulLe : (idx0 <<< 3).toNat ≤ mem.size)
    rw [hidxBytes] at hidxBytesU
    have ptrOk : ∀ {ptr : UInt64}, ptr ≤ mem.usize.toUInt64 →
        (lim <<< 3) ≤ mem.usize.toUInt64 - ptr → ptr.toNat + lim.toNat * 8 ≤ mem.size ∧
        (ptr.toUSize + (idx0 <<< 3).toUSize).toNat = ptr.toNat + idx0.toNat * 8 := by
      intro ptr hpLe hlp
      have hpN : ptr.toNat ≤ mem.size := by
        have := UInt64.le_iff_toNat_le.mp hpLe; rwa [hsz64] at this
      have hsub : (mem.usize.toUInt64 - ptr).toNat = mem.size - ptr.toNat := by
        rw [UInt64.toNat_sub_of_le _ _ hpLe, hsz64]
      have hEnd : ptr.toNat + lim.toNat * 8 ≤ mem.size := by
        have hle := UInt64.le_iff_toNat_le.mp hlp
        rw [hlimBytes, hsub] at hle
        exact Nat.add_comm (lim.toNat * 8) ptr.toNat ▸ Nat.add_le_of_le_sub hpN hle
      have hStartLt : ptr.toNat + idx0.toNat * 8 < USize.size :=
        Nat.lt_of_le_of_lt
          (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 (Nat.le_of_lt hidxN)) _) hEnd)
          hsz
      exact ⟨hEnd, by
        rw [USize.toNat_add, toUS hpN, hidxBytesU, ← hszBit, Nat.mod_eq_of_lt hStartLt]⟩
    obtain ⟨hbEnd, hbStart⟩ := ptrOk hbLe hlb; obtain ⟨hoEnd, hoStart⟩ := ptrOk hoLe hlo
    have hU4Mod : unroll4 = true → (lim.toNat - idx0.toNat) % 4 = 0 := fun htr => by
      rcases hu4 with hf | hand; · rw [htr] at hf; cases hf
      · have h0 := congrArg UInt64.toNat hand; rw [UInt64.toNat_and, hcnt64] at h0
        change (lim.toNat - idx0.toNat) &&& (2 ^ 2 - 1) = 0 at h0
        rwa [Nat.and_two_pow_sub_one_eq_mod] at h0
    have hmulEq : (lim.toNat - idx0.toNat) * 8 = lim.toNat * 8 - idx0.toNat * 8 := Nat.sub_mul ..
    have hidxLeLim8 : idx0.toNat * 8 ≤ lim.toNat * 8 := Nat.mul_le_mul_right 8 (Nat.le_of_lt hidxN)
    have hAddSub : ∀ {p : Nat}, p + lim.toNat * 8 ≤ mem.size →
        p + idx0.toNat * 8 + (lim.toNat * 8 - idx0.toNat * 8) ≤ mem.size := fun {p} hp => by
      rw [Nat.add_assoc, Nat.add_sub_of_le hidxLeLim8]; exact hp
    refine ⟨hidxN, hlimN, hcntU, Nat.sub_pos_of_lt hidxN, hU4Mod, hbEnd, hoEnd, hidxBytesU,
      hbStart, hoStart, by rw [hbStart, hcntU, hmulEq]; exact hAddSub hbEnd,
      by rw [hoStart, hcntU, hmulEq]; exact hAddSub hoEnd⟩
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
    let okIdx := slotOkFast_sound hIdx; let okLim := slotOkFast_sound hLim
    let okB := slotOkFast_sound hB; let okO := slotOkFast_sound hO
    let okMul := slotOkFast_sound hMul; let okCarry := slotOkFast_sound hCarry
    let okZero := slotOkFast_sound hZero; let idx0 := Frame.get hi desc.sIdx okIdx hhi
    let lim := Frame.get hi desc.sLim okLim hhi; let bPtr := Frame.get hi desc.sB okB hhi
    let oPtr := Frame.get hi desc.sO okO hhi; let mul := Frame.get hi desc.sMul okMul hhi
    let carry0 := Frame.get hi desc.sCarry okCarry hhi
    let zeroOk := desc.hasZeroInit || (Frame.get hi desc.sZero okZero hhi == 0)
    if !zeroOk then none
    else if hbd : checkAddMulBoundsU desc.unroll4 mem.usize idx0 lim bPtr oPtr then
      have hspec := checkAddMulBoundsU_spec hmem hbd; let cnt := (lim - idx0).toUSize
      let idxBytes := (idx0 <<< 3).toUSize; let bOff := bPtr.toUSize + idxBytes
      let oOff := oPtr.toUSize + idxBytes; let hi1 := Frame.set hi desc.sIdx lim okIdx hhi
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
  else none else none else none else none else none else none else none

/-- Flat-`ByteArray` executor for `AddMulDesc` (Wave-4/5 `exec*Hi` signature). -/
@[inline] def execAddMulHi (desc : AddMulDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : Option (ByteArray × ByteArray) :=
  if hmem : mem.size < USize.size then execAddMulHiWithMem desc hi mem hhi hmem else none

/-! ## 3. Abstract `Mem 64` / `AVM.State` Reference Evaluators -/
/-- Execute `n` iterations of `mul_1` or `addmul_1` on `Mem 64` starting at index `j`. -/
def loopAddMulMem64 (isAddMul : Bool) (bPtr oPtr mul : UInt64) (m : Mem 64) :
    Nat → UInt64 → UInt64 → Option (Mem 64 × UInt64)
  | 0, _, carry => some (m, carry)
  | n + 1, j, carry =>
    let off := j <<< 3
    match AVM.memLoad m 8 false (bPtr + off) 0xffffffffffffffff with
    | none => none | some bv =>
      if isAddMul then
        match AVM.memLoad m 8 false (oPtr + off) 0xffffffffffffffff with
        | none => none | some ov =>
          let p := addMul1Step bv ov mul carry
          match AVM.memStore m 8 (oPtr + off) p.1 with
          | none => none | some m' => loopAddMulMem64 isAddMul bPtr oPtr mul m' n (j + 1) p.2
      else
        let p := mul1Step bv mul carry
        match AVM.memStore m 8 (oPtr + off) p.1 with
        | none => none | some m' => loopAddMulMem64 isAddMul bPtr oPtr mul m' n (j + 1) p.2

/-- Reference `List UInt64` frame + `Mem 64` transition matching `execAddMulHi`. -/
def execAddMulFrame (desc : AddMulDesc) (f : List UInt64) (m : Mem 64) :
    Option (List UInt64 × Mem 64) :=
  let idx0 := AVM.frameGet f desc.sIdx; let lim := AVM.frameGet f desc.sLim
  let bPtr := AVM.frameGet f desc.sB; let oPtr := AVM.frameGet f desc.sO
  let mul := AVM.frameGet f desc.sMul; let carry0 := AVM.frameGet f desc.sCarry
  if !(desc.hasZeroInit || AVM.frameGet f desc.sZero == 0) || !(idx0 < lim) then none else
    let cnt := lim - idx0
    if desc.unroll4 && ((cnt &&& 3) != 0) then none else
      match loopAddMulMem64 desc.isAddMul bPtr oPtr mul m cnt.toNat idx0 carry0 with
      | none => none | some (m', carryF) =>
        let f2 := AVM.frameSet (AVM.frameSet f desc.sIdx lim) desc.sCarry carryF
        some (if desc.hasZeroInit then AVM.frameSet f2 desc.sZero 0 else f2, m')

/-- Whole macro-op transition in `AVM.State` for `AddMulDesc`. -/
def execAddMulAVM (desc : AddMulDesc) (fnEntry : Nat) (s : AVM.State) : Option AVM.State :=
  match execAddMulFrame desc s.frame s.mem with
  | none => none
  | some (f', m') => some { s with pc := fnEntry + desc.exitOff, frame := f', mem := m' }

end

public section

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
  deriving BEq, Inhabited

theorem addMulMatchArch_beq_iff (a b : AddMulMatchArch) : (a == b) = true ↔ a = b := by
  cases a; cases b
  change (_ && _) = true ↔ _
  simp only [Bool.and_eq_true, beq_iff_eq, AddMulMatchArch.mk.injEq]

instance : DecidableEq AddMulMatchArch := fun a b =>
  if h : (a == b) = true then isTrue ((addMulMatchArch_beq_iff a b).mp h)
  else isFalse fun heq => h ((addMulMatchArch_beq_iff a b).mpr heq)

/-- Compact view covering the 11 `Instr` constructors recognized by `AddMulKernel`. -/
inductive AddMulInstrView where
  | addM (d a b : Slot)
  | addc (d0 d1 a b c : Slot)
  | shlI (d a : Slot)
  | addI (d a : Slot) (imm : UInt64)
  | movI0 (d : Slot)
  | ld8 (d a : Slot)
  | st8 (v a : Slot)
  | umulw (d0 d1 a b : Slot)
  | incjlt (i lim : Slot) (tgt : UInt32)
  | jult (a b : Slot) (tgt : UInt32)
  | jmp (tgt : UInt32)
  | other

end

@[expose] public section

/-- Project an `Instr` into `AddMulInstrView` (single `Instr` dispatch table for `AddMulKernel`). -/
def toAddMulInstrView : Instr → AddMulInstrView
  | .addM d a b m => if m == 0xffffffffffffffff then .addM d a b else .other
  | .addc d0 d1 a b c n m =>
    if n == 64 && m == 0xffffffffffffffff then .addc d0 d1 a b c else .other
  | .shlI d a amt m => if amt == 3 && m == 0xffffffffffffffff then .shlI d a else .other
  | .addI d a imm m => if m == 0xffffffffffffffff then .addI d a imm else .other
  | .movI d imm => if imm == 0 then .movI0 d else .other
  | .ld8 d a m => if m == 0xffffffffffffffff then .ld8 d a else .other
  | .st8 v a => .st8 v a
  | .umulw d0 d1 a b n m =>
    if n == 64 && m == 0xffffffffffffffff then .umulw d0 d1 a b else .other
  | .incjlt i lim tgt => .incjlt i lim tgt
  | .jult a b tgt => .jult a b tgt
  | .jmp tgt => .jmp tgt
  | _ => .other

/-- Project `slice[off]?` into `AddMulInstrView`, returning `.other` when out of bounds. -/
def viewAt (slice : Array Instr) (off : Nat) : AddMulInstrView :=
  match slice[off]? with | none => .other | some ins => toAddMulInstrView ins

@[inline] def AddMulInstrView.addM? : AddMulInstrView → Option (Slot × Slot × Slot)
  | .addM d a b => some (d, a, b) | _ => none
@[inline] def AddMulInstrView.addc? : AddMulInstrView → Option (Slot × Slot × Slot × Slot × Slot)
  | .addc d0 d1 a b c => some (d0, d1, a, b, c) | _ => none
@[inline] def AddMulInstrView.shlI? : AddMulInstrView → Option (Slot × Slot)
  | .shlI d a => some (d, a) | _ => none
@[inline] def AddMulInstrView.addI? : AddMulInstrView → Option (Slot × Slot × UInt64)
  | .addI d a imm => some (d, a, imm) | _ => none
@[inline] def AddMulInstrView.movI0? : AddMulInstrView → Option Slot
  | .movI0 d => some d | _ => none
@[inline] def AddMulInstrView.ld8? : AddMulInstrView → Option (Slot × Slot)
  | .ld8 d a => some (d, a) | _ => none
@[inline] def AddMulInstrView.st8? : AddMulInstrView → Option (Slot × Slot)
  | .st8 v a => some (v, a) | _ => none
@[inline] def AddMulInstrView.umulw? : AddMulInstrView → Option (Slot × Slot × Slot × Slot)
  | .umulw d0 d1 a b => some (d0, d1, a, b) | _ => none
@[inline] def AddMulInstrView.incjlt? : AddMulInstrView → Option (Slot × Slot × UInt32)
  | .incjlt i lim tgt => some (i, lim, tgt) | _ => none
@[inline] def AddMulInstrView.jult? : AddMulInstrView → Option (Slot × Slot × UInt32)
  | .jult a b tgt => some (a, b, tgt) | _ => none
@[inline] def AddMulInstrView.jmp? : AddMulInstrView → Option UInt32
  | .jmp tgt => some tgt | _ => none

def matchAddM2? (ins : Instr) (base exp : Slot) : Option (Slot × Bool) :=
  ((toAddMulInstrView ins).addM?).bind fun (dst, a, b) =>
    if a == base && b == exp then some (dst, false)
    else if a == exp && b == base then some (dst, true) else none
def matchAddc2? (ins : Instr) (x0 y0 c0 : Slot) : Option (Slot × Slot × Bool) :=
  ((toAddMulInstrView ins).addc?).bind fun (d0, d1, a, b, c) =>
    if c != c0 then none
    else if a == x0 && b == y0 then some (d0, d1, false)
    else if a == y0 && b == x0 then some (d0, d1, true) else none
def matchLimbHdr? (slice : Array Instr) (off m : Nat) (arch? : Option AddMulMatchArch) :
    Option (Slot × Nat) :=
  if m == 0 then ((viewAt slice off).shlI?).bind fun (_, sIdx) => some (sIdx, off)
  else arch?.bind fun a => ((viewAt slice off).addI?).bind fun (jSlot, sIdx', imm) =>
    if sIdx' == a.sIdx && imm == UInt64.ofNat m then some (jSlot, off + 1) else none
def matchAddMOpt? (ins : Instr) (tmpIdx : Slot) (arch? : Option AddMulMatchArch)
    (getSlot : AddMulMatchArch → Slot) : Option (Slot × Slot × Bool) :=
  match arch? with
  | none => ((toAddMulInstrView ins).addM?).bind fun (dst, a, b) =>
    if a == tmpIdx && b != tmpIdx then some (dst, b, true)
    else if b == tmpIdx && a != tmpIdx then some (dst, a, false) else none
  | some arch =>
    (matchAddM2? ins (getSlot arch) tmpIdx).bind fun (dst, comm) => some (dst, getSlot arch, comm)
def matchMulOp? (mx my bVal : Slot) (arch? : Option AddMulMatchArch) : Option (Slot × Bool) :=
  match arch? with
  | none =>
    if mx == bVal && my != bVal then some (my, false)
    else if my == bVal && mx != bVal then some (mx, true) else none
  | some arch =>
    if mx == bVal && my == arch.sMul then some (arch.sMul, false)
    else if my == bVal && mx == arch.sMul then some (arch.sMul, true) else none
def matchZAndSZero? (slice : Array Instr) (off0 m : Nat) (arch? : Option AddMulMatchArch) :
    Option (Bool × Nat × Slot) :=
  let (zInitHere, zCand?, off1) :=
    if m == 0 then ((viewAt slice (off0 + 4)).movI0?).elim (false, none, off0 + 4) fun sZ =>
      (true, some sZ, off0 + 5)
    else (false, none, off0 + 4)
  match arch? with
  | some arch => some (zInitHere, off1, arch.sZero)
  | none => ((viewAt slice off1).addc?).bind fun (_, _, _, _, c) =>
    if zCand?.all (· == c) then some (zInitHere, off1, c) else none
def matchAddcFromOpt? (slice : Array Instr) (off : Nat) (sZero : Slot)
    (cinWord? : Option Slot) (lo cInBit : Slot) : Option (Slot × Slot × Slot × Bool) :=
  ((viewAt slice off).addc?).bind fun (d0, d1, a, b, c) =>
    match cinWord? with
    | some cinW =>
      if c != cInBit then none else if a == lo && b == cinW then some (d0, d1, cinW, false)
      else if a == cinW && b == lo then some (d0, d1, cinW, true) else none
    | none =>
      if c != sZero then none else if a == lo && b != lo then some (d0, d1, b, false)
      else if b == lo && a != lo then some (d0, d1, a, true) else none
def matchLimbOAndStore? (slice : Array Instr) (off1 m : Nat) (jSlot tmpIdx : Slot)
    (bAddr bVal lo hi loA cA sB sMul sZero sCarryOrHi : Slot)
    (addBComm mulComm addcAComm zInitHere : Bool) (arch? : Option AddMulMatchArch) :
    Option (AddMulLimbLay × Nat × AddMulMatchArch) :=
  ((slice[off1 + 1]?).bind fun insAddO => matchAddMOpt? insAddO tmpIdx arch? (·.sO)).bind
    fun (dstAddr, sO, addOComm) =>
      let layBase (ov sum cB : Slot) (addcBComm : Bool) : AddMulLimbLay :=
        { m, jSlot, tmpIdx, bAddr, bVal, lo, hi, loA, cA, dstAddr, ov, sum, cB, addBComm, mulComm,
          addcAComm, addOComm, addcBComm, zeroInitHere := zInitHere }
      let archBase (isAddMul : Bool) (cBPrev : Slot) : AddMulMatchArch :=
        match arch? with
        | none =>
          { sIdx := jSlot, sB, sO, sMul, sZero, isAddMul, hasZeroInit := zInitHere,
            sCarry := sCarryOrHi, hiPrev := hi, cAPrev := cA, cBPrev }
        | some a => { a with hiPrev := hi, cAPrev := cA, cBPrev }
      let stArm := ((viewAt slice (off1 + 2)).st8?).bind fun (sum', dstAddr') =>
        if arch?.all (!·.isAddMul) && sum' == loA && dstAddr' == dstAddr then
          some (layBase 0 loA cA false, off1 + 3, archBase false cA) else none
      let ldArm := ((viewAt slice (off1 + 2)).ld8?).bind fun (ov, dstAddr') =>
        if !(arch?.all (·.isAddMul) && dstAddr' == dstAddr) then none else
        (slice[off1 + 3]?).bind fun insAddcB =>
        ((viewAt slice (off1 + 4)).st8?).bind fun (sum', dstAddr'') =>
        (matchAddc2? insAddcB ov loA (arch?.elim sZero (·.cBPrev))).bind
          fun (sum, cB, addcBComm) =>
            if sum' == sum && dstAddr'' == dstAddr then
              some (layBase ov sum cB addcBComm, off1 + 5, archBase true cB) else none
      stArm.or ldArm
/-- Match one limb (`m = 0` or `m ∈ {1,2,3}`) starting at `off`. -/
def matchLimb? (slice : Array Instr) (off m : Nat) (arch? : Option AddMulMatchArch) :
    Option (AddMulLimbLay × Nat × AddMulMatchArch) :=
  (matchLimbHdr? slice off m arch?).bind fun (jSlot, off0) =>
  ((viewAt slice off0).shlI?).bind fun (tmpIdx, jSlot') => if jSlot' != jSlot then none else
  (slice[off0 + 1]?).bind fun insAddB =>
  (matchAddMOpt? insAddB tmpIdx arch? (·.sB)).bind fun (bAddr, sB, addBComm) =>
  ((viewAt slice (off0 + 2)).ld8?).bind fun (bVal, bAddr') => if bAddr' != bAddr then none else
  ((viewAt slice (off0 + 3)).umulw?).bind fun (lo, hi, mx, my) =>
  (matchMulOp? mx my bVal arch?).bind fun (sMul, mulComm) =>
  (matchZAndSZero? slice off0 m arch?).bind fun (zInitHere, off1, sZero) =>
  (matchAddcFromOpt? slice off1 sZero (arch?.map (·.hiPrev)) lo (arch?.elim sZero (·.cAPrev))).bind
    fun (loA, cA, sCarryOrHi, addcAComm) =>
      matchLimbOAndStore? slice off1 m jSlot tmpIdx bAddr bVal lo hi loA cA
        sB sMul sZero sCarryOrHi addBComm mulComm addcAComm zInitHere arch?
def matchFoldAndLatch? (fnEntry : Nat) (slice : Array Instr) (hdr foldOff : Nat)
    (arch : AddMulMatchArch) (unroll4 : Bool) :
    Option (Slot × Slot × Slot × Slot × Bool × Bool × Bool × Nat × Nat × Bool) :=
  let foldRes? := if !arch.isAddMul then
      (slice[foldOff]?).bind fun insF1 =>
      (matchAddc2? insF1 arch.hiPrev arch.sZero arch.cAPrev).bind fun (sC, deadC1, comm1) =>
      if sC == arch.sCarry then some (sC, deadC1, (0 : Slot), false, comm1, false, foldOff + 1)
      else none
    else
      (slice[foldOff]?).bind fun insF1 => (slice[foldOff + 1]?).bind fun insF2 =>
      let tryOrder (cFirst cSecond : Slot) (swapped : Bool) :=
        (matchAddc2? insF1 arch.hiPrev arch.sZero cFirst).bind fun (tFold, deadC1, comm1) =>
        (matchAddc2? insF2 tFold arch.sZero cSecond).bind fun (sC, deadC2, comm2) =>
        if sC == arch.sCarry then some (tFold, deadC1, deadC2, swapped, comm1, comm2, foldOff + 2)
        else none
      (tryOrder arch.cAPrev arch.cBPrev false).or (tryOrder arch.cBPrev arch.cAPrev true)
  foldRes?.bind fun (tFold, deadC1, deadC2, foldCarrySwap, fold1Comm, fold2Comm, latchOff) =>
  let latchRes? : Option (Slot × Nat) := if !unroll4 then
      ((viewAt slice latchOff).incjlt?).bind fun (sI, sLim, backPc) =>
      if sI == arch.sIdx && fnEntry ≤ backPc.toNat && backPc.toNat - fnEntry == hdr then
        some (sLim, latchOff + 1 - hdr) else none
    else
      ((viewAt slice latchOff).addI?).bind fun (sI0, sI1, imm) => if imm != 4 then none else
      ((viewAt slice (latchOff + 1)).jult?).bind fun (sI2, sLim, backPc) =>
      if sI0 == arch.sIdx && sI1 == arch.sIdx && sI2 == arch.sIdx &&
          fnEntry ≤ backPc.toNat && backPc.toNat - fnEntry == hdr then
        some (sLim, latchOff + 2 - hdr) else none
  latchRes?.bind fun (sLim, bodyLen) =>
  let afterOff := hdr + bodyLen
  if afterOff ≤ slice.size then
    let fallthrough := if afterOff < slice.size then some (sLim, tFold, deadC1, deadC2,
      foldCarrySwap, fold1Comm, fold2Comm, bodyLen, afterOff, false) else none
    let jmpArm := ((viewAt slice afterOff).jmp?).bind fun exitPc =>
      if fnEntry ≤ exitPc.toNat && exitPc.toNat - fnEntry < slice.size then some (sLim, tFold,
        deadC1, deadC2, foldCarrySwap, fold1Comm, fold2Comm, bodyLen, exitPc.toNat - fnEntry, true)
      else none
    jmpArm.or fallthrough
  else none
/-- All slots written inside one limb `l` (excluding `sZero` when `l.zeroInitHere`). -/
def limbWrittenSlots (isAddMul : Bool) (l : AddMulLimbLay) : List Slot :=
  (if l.m == 0 then [] else [l.jSlot]) ++
  [l.tmpIdx, l.bAddr, l.bVal, l.lo, l.hi, l.loA, l.cA, l.dstAddr] ++
  (if isAddMul then [l.ov, l.sum, l.cB] else [])
/-- Check slot distinctness, invariant preservation, and intra-limb non-clobbering for one limb. -/
def validateLimb (ns : Nat) (d : AddMulDesc) (exitLive : Array Bool)
    (prevCarries : List Slot) (l : AddMulLimbLay) : Option (List Slot) :=
  let inv : List Slot := [d.sIdx, d.sLim, d.sB, d.sO, d.sMul, d.sZero]
  let wr := limbWrittenSlots d.isAddMul l; let allInBounds := wr.all fun s => s.toNat < ns
  let noInvWrite := wr.all fun s => !inv.contains s
  let noDeadExitClobber := wr.all fun s => s == d.sCarry || !(exitLive.getD s.toNat false)
  let jOk := l.m == 0 || !prevCarries.contains l.jSlot
  let cBOnly := if d.isAddMul && l.m != 0 then [prevCarries.getD 2 d.sCarry] else []
  let intraOk := !prevCarries.contains l.tmpIdx &&
    !prevCarries.contains l.bAddr && l.bAddr != l.tmpIdx &&
    !prevCarries.contains l.bVal && l.bVal != l.tmpIdx &&
    l.lo != l.hi && !prevCarries.contains l.lo && !prevCarries.contains l.hi &&
    l.lo != l.tmpIdx && l.hi != l.tmpIdx && (!l.zeroInitHere ||
      (!prevCarries.contains d.sZero && d.sZero != l.tmpIdx && d.sZero != l.lo &&
        d.sZero != l.hi)) &&
    l.loA != l.cA && l.loA != l.tmpIdx && l.cA != l.tmpIdx && l.loA != l.hi && l.cA != l.hi &&
    !cBOnly.contains l.loA && !cBOnly.contains l.cA && l.dstAddr != l.loA && l.dstAddr != l.hi &&
    l.dstAddr != l.cA && !cBOnly.contains l.dstAddr && (!d.isAddMul ||
      (l.ov != l.dstAddr && l.ov != l.loA && l.ov != l.hi && l.ov != l.cA &&
       !cBOnly.contains l.ov && l.sum != l.cB && l.sum != l.dstAddr && l.cB != l.dstAddr &&
       l.sum != l.hi && l.cB != l.hi && l.sum != l.cA && l.cB != l.cA))
  if allInBounds && noInvWrite && noDeadExitClobber && jOk && intraOk then
    some (if d.isAddMul then [l.hi, l.cA, l.cB] else [l.hi, l.cA]) else none
/-- Validate all distinctness, bounds, and liveness constraints for `(d, lay)`. -/
def validateAddMul (ns : Nat) (liveIn : Array (Array Bool))
    (d : AddMulDesc) (lay : AddMulLayout) : Bool :=
  let inv : List Slot := [d.sIdx, d.sLim, d.sB, d.sO, d.sMul, d.sZero]
  let archOk := d.sIdx.toNat < ns && d.sLim.toNat < ns && d.sB.toNat < ns && d.sO.toNat < ns &&
    d.sMul.toNat < ns && d.sCarry.toNat < ns && d.sZero.toNat < ns && d.sIdx != d.sLim &&
    d.sIdx != d.sB && d.sIdx != d.sO && d.sIdx != d.sMul && d.sIdx != d.sCarry &&
    d.sIdx != d.sZero && (!d.hasZeroInit ||
      (d.sZero != d.sLim && d.sZero != d.sB && d.sZero != d.sO && d.sZero != d.sMul)) &&
    !inv.contains d.sCarry
  let hdrLive := liveIn.getD d.headerOff #[]; let exitLive := liveIn.getD d.exitOff #[]
  let liveOk := hdrLive.size == ns && exitLive.size == ns && addMulDescSlotsLive hdrLive d
  let carriesOut? : Option (List Slot) :=
    (validateLimb ns d exitLive [d.sCarry] lay.l0).bind fun c0 =>
    match lay.tail3? with
    | none => some c0
    | some (l1, l2, l3) =>
      (validateLimb ns d exitLive c0 l1).bind fun c1 =>
      (validateLimb ns d exitLive c1 l2).bind fun c2 => validateLimb ns d exitLive c2 l3
  if !(archOk && liveOk) then false else
    carriesOut?.elim false fun cLast =>
      if !d.isAddMul then
        lay.deadC1.toNat < ns && lay.deadC1 != d.sCarry && !inv.contains lay.deadC1 &&
        !(exitLive.getD lay.deadC1.toNat false)
      else let secondC := if lay.foldCarrySwap then cLast.getD 1 0 else cLast.getD 2 0
        lay.tFold.toNat < ns && lay.deadC1.toNat < ns && lay.deadC2.toNat < ns &&
        lay.deadC1 != lay.tFold && lay.tFold != secondC && lay.deadC1 != secondC &&
        !inv.contains lay.tFold && !inv.contains lay.deadC1 && lay.deadC2 != d.sCarry &&
        !inv.contains lay.deadC2 &&
        (lay.tFold == d.sCarry || !(exitLive.getD lay.tFold.toNat false)) &&
        !(exitLive.getD lay.deadC1.toNat false) && !(exitLive.getD lay.deadC2.toNat false)
/-- Recognize and validate a `mul_1` or `addmul_1` (`1x` or `4x`) loop at offset `hdr` inside `fn`,
returning both `AddMulDesc` and the matched `AddMulLayout` for proof replay. -/
def matchAddMulAt (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (hdr : Nat) : Option (AddMulDesc × AddMulLayout) :=
  let _ := fns; let ns := fn.numSlots.toNat; let fnEntry := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size then none else
    (matchLimb? slice hdr 0 none).bind fun (l0, off1, arch0) =>
    let tryKind (unroll4 : Bool) : Option (AddMulDesc × AddMulLayout) :=
      let tailRes? := if !unroll4 then some (none, off1, arch0) else
        (matchLimb? slice off1 1 (some arch0)).bind fun (l1, off2, arch1) =>
        (matchLimb? slice off2 2 (some arch1)).bind fun (l2, off3, arch2) =>
        (matchLimb? slice off3 3 (some arch2)).bind fun (l3, off4, arch3) =>
        some (some (l1, l2, l3), off4, arch3)
      tailRes?.bind fun (tail3?, foldOff, archF) =>
      (matchFoldAndLatch? fnEntry slice hdr foldOff archF unroll4).bind
        fun (sLim, tFold, deadC1, deadC2, foldCarrySwap, fold1Comm, fold2Comm,
            loopBodyLen, exitOff, hasJmp) =>
          let d : AddMulDesc :=
            { sIdx := archF.sIdx, sLim, sB := archF.sB, sO := archF.sO, sMul := archF.sMul,
              sCarry := archF.sCarry, sZero := archF.sZero, isAddMul := archF.isAddMul,
              unroll4, hasZeroInit := archF.hasZeroInit, headerOff := hdr, exitOff }
          let lay : AddMulLayout :=
            { l0, tail3?, tFold, deadC1, deadC2, foldCarrySwap, fold1Comm, fold2Comm,
              loopBodyLen, hasJmp }
          if validateAddMul ns liveIn d lay then some (d, lay) else none
    (tryKind true).or (tryKind false)
/-- Decidable recognizer & validator for an `AddMulKernel` loop at offset `hdr` inside `fn`. -/
def checkAddMulAt (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (hdr : Nat) : Option AddMulDesc :=
  (matchAddMulAt fns fn slice liveIn hdr).map Prod.fst
/-- Validate an array of `(fnIdx, AddMulDesc)` side-table entries against `P`. -/
def checkAddMulSideTable (P : Prog) (entries : Array (Nat × AddMulDesc)) : Bool :=
  allBelow entries.size fun i =>
    let (fnIdx, d) := entries.getD i (0, default)
    match P.fns[fnIdx]? with
    | none => false | some fn =>
      let slice := extractSlice P.code fn; let liveIn := computeLiveHints P.fns fn slice
      checkFnLive P.fns fn slice liveIn &&
        checkAddMulAt P.fns fn slice liveIn d.headerOff == some d &&
        addMulDescSlotsLive (liveIn.getD d.headerOff #[]) d

end

private def recognizeFnAddMulLoop (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) : Nat → Nat → Array AddMulDesc → Array AddMulDesc
  | 0, _, acc => acc
  | rem + 1, hdr, acc =>
    let acc' := match checkAddMulAt fns fn slice liveIn hdr with
      | none => acc | some desc => acc.push desc
    recognizeFnAddMulLoop fns fn slice liveIn rem (hdr + 1) acc'

private def recognizeProgAddMulLoop (P : Prog) :
    Nat → Nat → Array (Nat × AddMulDesc) → Array (Nat × AddMulDesc)
  | 0, _, acc => acc
  | rem + 1, fnIdx, acc =>
    let fn := P.fns[fnIdx]!
    let slice := extractSlice P.code fn
    let acc' :=
      if !slice.any (fun ins => ((toAddMulInstrView ins).umulw?).isSome) then acc
      else
        let liveIn := computeLiveHints P.fns fn slice
        if !checkFnLive P.fns fn slice liveIn then acc
        else (recognizeFnAddMulLoop P.fns fn slice liveIn slice.size 0 #[]).foldl
          (fun a d => a.push (fnIdx, d)) acc
    recognizeProgAddMulLoop P rem (fnIdx + 1) acc'

public section

/-- Fast linear filter checking whether an instruction is a 64-bit widening multiply (`umulw`). -/
def isAddMulTriggerInstr (ins : Instr) : Bool :=
  ((toAddMulInstrView ins).umulw?).isSome
/-- Discover and validate all `AddMulKernel` loops in function `fn`. -/
def recognizeFnAddMul (P : Prog) (fn : FnInfo) : Array AddMulDesc :=
  let slice := extractSlice P.code fn
  if !slice.any isAddMulTriggerInstr then #[] else
    let liveIn := computeLiveHints P.fns fn slice
    if !checkFnLive P.fns fn slice liveIn then #[] else
      recognizeFnAddMulLoop P.fns fn slice liveIn slice.size 0 #[]
/-- Discover and validate all `AddMulKernel` loops across program `P`. -/
def recognizeProgAddMul (P : Prog) : Array (Nat × AddMulDesc) :=
  recognizeProgAddMulLoop P P.fns.size 0 #[]

end

end LeanQbe.T.FastInterp
