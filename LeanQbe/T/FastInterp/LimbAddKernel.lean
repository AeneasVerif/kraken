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
public import LeanQbe.T.FastInterp.AddMulKernel
import LeanQbe.T.FastInterp.KernelMatchKit

/-!
# Generic Pure-Lean Multi-Limb `mpn_add_n` Carry-Chain Kernel (`LeanQbe.T.FastInterp.LimbAddKernel`)

Standalone M1-clean (zero proof imports, zero `@[extern]`, zero `unsafe`, zero `partial`)
generic multi-limb addition kernel (`mpn_add_n`) covering:
1. 17-op rotated conditional-source `addc` carry-chain loops (matching BigNum `bn_add` tail after
   `fiPrepass` + `fuse`, where `srcA` and `srcB` zero-extend past `alen` / `blen`).
2. 11-op rotated unconditional-source `addc` carry-chain loops (equal-length `mpn_add_n`).
3. 18-op rotated 4×-unrolled `ld8x`/`st8x` unconditional-source `addc` carry-chain loops
   (matching BigNum `bn_add` main `4×`-unrolled loop after `fiPrepass` + `fuse` / `RB64`).

Provides:
- `LimbAddDesc`: compact scalar descriptor ready for `Pack64` side-table attachment.
- `execLimbAddAVM`: abstract `Mem 64` / `AVM.State` reference semantics.
- `limbAddN` / `runLimbAddRaw`: zero-bounds-check pure-Lean `ByteArray` counted carry-chain loop
  with `O(1)` up-front bounds checking.
- `execLimbAddFrame` & `execLimbAddHi`: abstract-frame (`List UInt64`) and flat-frame
  (`ByteArray`) executors ready to plug directly into `Pack64VM`.
- `checkLimbAddAt`, `recognizeFnLimbAdd`, `recognizeProgLimbAdd`: decidable structural
  pattern recognizer and liveness validator over FastInterp `Prog` bytecode.
-/

namespace LeanQbe.T.FastInterp

set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false

public section

/-! ## 1. Descriptor & Abstract `Mem 64` Semantics -/

/-- Verified descriptor for a rotated multi-limb `mpn_add_n` carry-chain loop.
Executes at least `1` iteration starting at `sIdx`, reading `sAbase[i]` (zero-extended if
`sAlen? = some alen` and `i ≥ alen`) and `sBbase[i]` (zero-extended if `sBlen? = some blen`
and `i ≥ blen`), computing 64-bit add-with-carry `(sum, cout)` against `sCarry`, storing
`sObase[i] := sum`, incrementing `sIdx := sIdx + 1`, and repeating while `sIdx < sLim`. -/
structure LimbAddDesc where
  sIdx : Slot
  sLim : Slot
  sAbase : Slot
  sAlen? : Option Slot
  sBbase : Slot
  sBlen? : Option Slot
  sObase : Slot
  sCarry : Slot
  headerOff : Nat
  exitOff : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

end

@[expose] public section

/-- Single 64-bit limb add-with-carry step matching `evalAddc 64 0xffffffffffffffff`. -/
@[always_inline] def limbAddStep (a b c : UInt64) : UInt64 × UInt64 :=
  let cin : UInt64 := if c != 0 then 1 else 0
  let s1 := a + b
  let s2 := s1 + cin
  let cout : UInt64 := if s1 < a || s2 < s1 then 1 else 0
  (s2, cout)

/-- Resolved 64-bit limb byte address `base + (i <<< 3)` (= `base + i * 8` mod `2^64`). -/
@[always_inline] def limbAddAddr (base i : UInt64) : UInt64 :=
  base + (i <<< 3)

/-- Read one limb from abstract `Mem 64`, returning `some 0` when guarded by `some len` and
`i ≥ len`. -/
def readLimbAddMem64 (m : Mem 64) (base : UInt64) (len? : Option UInt64) (i : UInt64) :
    Option UInt64 :=
  match len? with
  | none => AVM.memLoad m 8 false (limbAddAddr base i) 0xffffffffffffffff
  | some len =>
    if i < len then
      AVM.memLoad m 8 false (limbAddAddr base i) 0xffffffffffffffff
    else
      some 0

/-- Single limb-addition iteration over abstract `Mem 64`. -/
@[inline] def stepLimbAddMem64 (desc : LimbAddDesc) (f : List UInt64) (i c : UInt64)
    (m : Mem 64) : Option (UInt64 × Mem 64) :=
  let aBase := AVM.frameGet f desc.sAbase
  let aLen? := desc.sAlen?.map (AVM.frameGet f)
  let bBase := AVM.frameGet f desc.sBbase
  let bLen? := desc.sBlen?.map (AVM.frameGet f)
  let oBase := AVM.frameGet f desc.sObase
  match readLimbAddMem64 m aBase aLen? i with
  | none => none
  | some av =>
    match readLimbAddMem64 m bBase bLen? i with
    | none => none
    | some bv =>
      let (sum, cout) := limbAddStep av bv c
      match AVM.memStore m 8 (limbAddAddr oBase i) sum with
      | none => none
      | some m' => some (cout, m')

/-- `n`-iteration carry-chain loop over abstract `Mem 64` for indices `< lim`. -/
def limbAddLoopMem64 (desc : LimbAddDesc) (f : List UInt64) (lim : UInt64) :
    Nat → UInt64 → UInt64 → Mem 64 → Option (UInt64 × Mem 64)
  | 0, _, c, m => some (c, m)
  | n + 1, i, c, m =>
    if i < lim then
      match stepLimbAddMem64 desc f i c m with
      | none => none
      | some (cout, m') => limbAddLoopMem64 desc f lim n (i + 1) cout m'
    else
      some (c, m)

/-- Whole rotated macro-op transition in `AVM.State` from `fnEntry + desc.headerOff`. -/
def execLimbAddAVM (desc : LimbAddDesc) (fnEntry : Nat) (s : AVM.State) :
    Option AVM.State :=
  let i0 := AVM.frameGet s.frame desc.sIdx
  let lim := AVM.frameGet s.frame desc.sLim
  let c0 := AVM.frameGet s.frame desc.sCarry
  match stepLimbAddMem64 desc s.frame i0 c0 s.mem with
  | none => none
  | some (c1, m1) =>
    let i1 := i0 + 1
    if i1 < lim then
      let n := lim.toNat - i1.toNat
      match limbAddLoopMem64 desc s.frame lim n i1 c1 m1 with
      | none => none
      | some (c', m') =>
        let f1 := AVM.frameSet s.frame desc.sIdx lim
        let f2 := AVM.frameSet f1 desc.sCarry c'
        some { s with pc := fnEntry + desc.exitOff, frame := f2, mem := m' }
    else
      let f1 := AVM.frameSet s.frame desc.sIdx i1
      let f2 := AVM.frameSet f1 desc.sCarry c1
      some { s with pc := fnEntry + desc.exitOff, frame := f2, mem := m1 }

/-! ## 2. Zero-Bounds-Check Pure-Lean `ByteArray` `mpn_add_n` Kernel -/

/-- Required byte-range safety for `[base, base + hi * 8)` inside `memSize` whenever `lo < hi`. -/
def limbAddRangeSafe (lo hi base : UInt64) (memSize : Nat) : Prop :=
  lo < hi → base.toNat + hi.toNat * 8 ≤ memSize

/-- Source byte-range safety for `[i, lim)` with optional length guard (`isCond`). -/
def limbAddSrcSafe (isCond : Bool) (i lim base len : UInt64) (memSize : Nat) : Prop :=
  if isCond then
    limbAddRangeSafe i (if len < lim then len else lim) base memSize
  else
    limbAddRangeSafe i lim base memSize

/-- Combined erased bounds invariant for zero-check execution across `[i, lim)`. -/
def LimbAddLoopSafe (condA condB : Bool) (i lim pA na pB nb pOut : UInt64)
    (memSize : Nat) : Prop :=
  memSize < USize.size ∧
    (i < lim →
      limbAddSrcSafe condA i lim pA na memSize ∧
      limbAddSrcSafe condB i lim pB nb memSize ∧
      limbAddRangeSafe i lim pOut memSize)

/-- `O(1)` unboxed `UInt64` check for `limbAddRangeSafe lo hi base sz.toNat`. -/
@[always_inline] def limbAddRangeOkU64 (sz lo hi base : UInt64) : Bool :=
  !(lo < hi) || (base ≤ sz && hi ≤ ((sz - base) >>> 3))

/-- `O(1)` unboxed `UInt64` check for `limbAddSrcSafe`. -/
@[always_inline] def limbAddSrcOkU64 (isCond : Bool) (sz i lim base len : UInt64) : Bool :=
  if isCond then
    limbAddRangeOkU64 sz i (if len < lim then len else lim) base
  else
    limbAddRangeOkU64 sz i lim base

/-- `O(1)` unboxed single 8-byte access range check for `[addr, addr + 8) ⊆ [0, sz)`. -/
@[always_inline] def limbAddAddr8OkU64 (sz addr : UInt64) : Bool :=
  addr ≤ sz && 8 ≤ sz - addr

/-- `O(1)` single-iteration source check at index `i`. -/
@[always_inline] def limbAddSrc1OkU64 (isCond : Bool) (sz i base len : UInt64) : Bool :=
  if isCond then !(i < len) || limbAddAddr8OkU64 sz (limbAddAddr base i)
  else limbAddAddr8OkU64 sz (limbAddAddr base i)

/-- Mode alignment guard for `LimbAddDesc`: trivially `true` for `1×` loops (`(true, true)`
conditional and `(false, false)` unconditional), and requires `i < lim` with
`((lim - i) &&& 3) == 0` for `4×`-unrolled `ld8x`/`st8x` loops (`(true, false)` with
`sAlen? = some sLim`). -/
@[always_inline] def limbAddUnroll4AlignOk (condA condB : Bool) (i lim : UInt64) : Bool :=
  !condA || condB || (i < lim && ((lim - i) &&& 3) == 0)

/-- Combined mode-alignment and iteration-0 source-A bounds check. -/
@[always_inline] def limbAddSrc1ModeOkU64 (condA condB : Bool)
    (sz i lim base len : UInt64) : Bool :=
  limbAddUnroll4AlignOk condA condB i lim && limbAddSrc1OkU64 condA sz i base len

/-- `O(1)` up-front bounds check for `[i, lim)`. -/
@[always_inline] def checkLimbAddTailBounds (condA condB : Bool)
    (i lim pA na pB nb pOut : UInt64) (mem : ByteArray) : Bool :=
  if _hsz : mem.size < USize.size then
    let sz := mem.size.toUInt64
    !(i < lim) ||
      (limbAddSrcOkU64 condA sz i lim pA na &&
       limbAddSrcOkU64 condB sz i lim pB nb &&
       limbAddRangeOkU64 sz i lim pOut)
  else
    false

/-- `O(1)` up-front bounds check for rotated `mpn_add_n`: iteration `0` at `i`, then
`[i + 1, lim)`. -/
@[always_inline] def checkLimbAddBounds (condA condB : Bool)
    (i lim pA na pB nb pOut : UInt64) (mem : ByteArray) : Bool :=
  if _hsz : mem.size < USize.size then
    let sz := mem.size.toUInt64
    limbAddSrc1ModeOkU64 condA condB sz i lim pA na &&
      limbAddSrc1OkU64 condB sz i pB nb &&
      limbAddAddr8OkU64 sz (limbAddAddr pOut i) &&
      checkLimbAddTailBounds condA condB (i + 1) lim pA na pB nb pOut mem
  else
    false

end

public theorem limbAddSrc1ModeOkU64_to_align {condA condB : Bool}
    {sz i lim base len : UInt64}
    (h : limbAddSrc1ModeOkU64 condA condB sz i lim base len = true) :
    limbAddUnroll4AlignOk condA condB i lim = true := by
  unfold limbAddSrc1ModeOkU64 at h
  simp only [Bool.and_eq_true] at h
  exact h.1

public theorem limbAddSrc1ModeOkU64_to_src1 {condA condB : Bool}
    {sz i lim base len : UInt64}
    (h : limbAddSrc1ModeOkU64 condA condB sz i lim base len = true) :
    limbAddSrc1OkU64 condA sz i base len = true := by
  unfold limbAddSrc1ModeOkU64 at h
  simp only [Bool.and_eq_true] at h
  exact h.2

private theorem nat_toUInt64_toNat_of_lt_usize {n : Nat} (h : n < USize.size) :
    n.toUInt64.toNat = n := by
  rw [Nat.toUInt64, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h USize.size_le)

private theorem u64_add1_toNat_of_lt {i lim : UInt64} (hlt : i < lim) :
    (i + 1).toNat = i.toNat + 1 := by
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hlt lim.toNat_lt)

private theorem st8_size_eq (mem : ByteArray) (a : USize) (v : UInt64)
    (ha : a.toNat + 7 < mem.size) (hsz : mem.size < USize.size) :
    (st8 mem a v ha hsz).size = mem.size :=
  ByteArray.size_usetUInt64LE mem a v (Nat.succ_le_of_lt ha)

private theorem limbAdd_src1_ok_true {isCond : Bool} {sz i base len : UInt64}
    (hcnd : isCond = true) (hc : i < len) (hok : limbAddSrc1OkU64 isCond sz i base len = true) :
    limbAddAddr8OkU64 sz (limbAddAddr base i) = true := by
  rw [limbAddSrc1OkU64, hcnd, ite_eq_left rfl, decide_eq_true hc] at hok
  exact hok

private theorem limbAdd_src1_ok_false {isCond : Bool} {sz i base len : UInt64}
    (hcnd : ¬ isCond = true) (hok : limbAddSrc1OkU64 isCond sz i base len = true) :
    limbAddAddr8OkU64 sz (limbAddAddr base i) = true := by
  rw [limbAddSrc1OkU64, ite_eq_right hcnd] at hok; exact hok

private theorem limbAdd_lt_min {i len lim : UInt64} (hc : i < len) (hlt : i < lim) :
    i < (if len < lim then len else lim) := by
  by_cases h : len < lim
  · rw [ite_eq_left h]; exact hc
  · rw [ite_eq_right h]; exact hlt

private theorem limbAdd_src_safe_true {isCond : Bool} {i lim base len : UInt64} {sz : Nat}
    (hcnd : isCond = true) (hs : limbAddSrcSafe isCond i lim base len sz) :
    limbAddRangeSafe i (if len < lim then len else lim) base sz := by
  rw [limbAddSrcSafe, hcnd, ite_eq_left rfl] at hs; exact hs

private theorem limbAdd_src_safe_false {isCond : Bool} {i lim base len : UInt64} {sz : Nat}
    (hcnd : ¬ isCond = true) (hs : limbAddSrcSafe isCond i lim base len sz) :
    limbAddRangeSafe i lim base sz := by
  rw [limbAddSrcSafe, ite_eq_right hcnd] at hs; exact hs

public theorem limbAddAddr8OkU64_lt {memSize : Nat} {addr : UInt64}
    (hsz : memSize < USize.size) (hok : limbAddAddr8OkU64 memSize.toUInt64 addr = true) :
    addr.toUSize.toNat + 7 < memSize := by
  unfold limbAddAddr8OkU64 at hok
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hok
  have hleU : addr ≤ memSize.toUInt64 := of_decide_eq_true h1
  have h8U : 8 ≤ memSize.toUInt64 - addr := of_decide_eq_true h2
  have hszNat : memSize.toUInt64.toNat = memSize := nat_toUInt64_toNat_of_lt_usize hsz
  have hle : addr.toNat ≤ memSize := hszNat ▸ hleU
  have hdiff : (memSize.toUInt64 - addr).toNat = memSize - addr.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hleU, hszNat]
  have h8 : 8 ≤ memSize - addr.toNat := hdiff ▸ h8U
  have h8le : addr.toNat + 8 ≤ memSize := Nat.add_comm 8 _ ▸ Nat.add_le_of_le_sub hle h8
  have hltUsz : addr.toNat < USize.size :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 8) h8le) hsz
  have hUsz : addr.toUSize.toNat = addr.toNat := by
    rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt hltUsz]
  rw [hUsz]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) h8le

public theorem limbAddRangeSafe_addr_ok {i hi base : UInt64} {memSize : Nat}
    (hsafe : limbAddRangeSafe i hi base memSize) (hsz : memSize < USize.size)
    (hlt : i < hi) :
    (limbAddAddr base i).toUSize.toNat + 7 < memSize := by
  have hfit : base.toNat + hi.toNat * 8 ≤ memSize := hsafe hlt
  have hltNat : i.toNat < hi.toNat := hlt
  have hfit8 : base.toNat + i.toNat * 8 + 8 ≤ memSize := by
    have h1 : (i.toNat + 1) * 8 ≤ hi.toNat * 8 := Nat.mul_le_mul_right 8 hltNat
    rw [Nat.add_mul, Nat.one_mul] at h1
    exact Nat.le_trans
      (Nat.add_assoc base.toNat (i.toNat * 8) 8 ▸ Nat.add_le_add_left h1 base.toNat) hfit
  have hsumLt : base.toNat + i.toNat * 8 < memSize :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hfit8
  have hsumUsz : base.toNat + i.toNat * 8 < USize.size := Nat.lt_trans hsumLt hsz
  have hsum64 : base.toNat + i.toNat * 8 < 2 ^ 64 := Nat.lt_of_lt_of_le hsumUsz USize.size_le
  have hshl3 : (i <<< 3).toNat = i.toNat * 8 := by
    have hm : UInt64.toNat 3 % 64 = 3 := by decide
    rw [UInt64.toNat_shiftLeft, hm, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hsum64)
  have haddrNat : (limbAddAddr base i).toNat = base.toNat + i.toNat * 8 := by
    unfold limbAddAddr
    rw [UInt64.toNat_add, hshl3, Nat.mod_eq_of_lt hsum64]
  have haddrUsz : (limbAddAddr base i).toUSize.toNat = base.toNat + i.toNat * 8 := by
    rw [UInt64.toNat_toUSize, haddrNat, Nat.mod_eq_of_lt hsumUsz]
  rw [haddrUsz]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hfit8

public theorem limbAddLoopSafe_step {condA condB : Bool}
    {i lim pA na pB nb pOut : UInt64} {memSize : Nat}
    (hsafe : LimbAddLoopSafe condA condB i lim pA na pB nb pOut memSize) (hlt : i < lim) :
    LimbAddLoopSafe condA condB (i + 1) lim pA na pB nb pOut memSize := by
  refine ⟨hsafe.1, fun _ => ?_⟩
  have hstep : (i + 1).toNat = i.toNat + 1 := u64_add1_toNat_of_lt hlt
  obtain ⟨hA, hB, hO⟩ := hsafe.2 hlt
  have keepPtr : ∀ {hi base : UInt64},
      limbAddRangeSafe i hi base memSize → limbAddRangeSafe (i + 1) hi base memSize := by
    intro hi base hp hlt2
    have hlt2' : i.toNat + 1 < hi.toNat := hstep ▸ hlt2
    exact hp (show i.toNat < hi.toNat from Nat.lt_trans (Nat.lt_succ_self _) hlt2')
  refine ⟨?_, ?_, keepPtr hO⟩
  · cases condA <;> simpa [limbAddSrcSafe] using keepPtr (by simpa [limbAddSrcSafe] using hA)
  · cases condB <;> simpa [limbAddSrcSafe] using keepPtr (by simpa [limbAddSrcSafe] using hB)

/-- Pure-`USize` slot-in-bounds check `s.toUSize * 8 + 7 < hiSz` (`0` boxed `Nat`). -/
@[always_inline] private def limbAddSlotByteOkU (hiSz : USize) (s : Slot) : Bool :=
  s.toUSize * 8 + 7 < hiSz

private theorem limbAddSlotByteOkU_iff {hi : ByteArray} (hhi : hi.size < USize.size) (s : Slot) :
    limbAddSlotByteOkU hi.usize s = true ↔ s.toNat * 8 + 7 < hi.size := by
  have h16 : s.toNat < 2 ^ 16 := s.toNat_lt
  have h32 : 2 ^ 32 ≤ USize.size := USize.le_size
  have haddLt : s.toNat * 8 + 7 < USize.size :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right h16
      (by decide)) 7) (by decide)) h32
  have hmulLt : s.toNat * 8 < USize.size :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ 7) haddLt
  have h8lt : 8 < USize.size := Nat.lt_of_lt_of_le (by decide) h32
  have h7lt : 7 < USize.size := Nat.lt_of_lt_of_le (by decide) h32
  have hs : s.toUSize.toNat = s.toNat := UInt16.toNat_toUSize s
  have h8 : (8 : USize).toNat = 8 := by
    change (USize.ofNat 8).toNat = 8; rw [USize.toNat_ofNat', Nat.mod_eq_of_lt h8lt]
  have h7 : (7 : USize).toNat = 7 := by
    change (USize.ofNat 7).toNat = 7; rw [USize.toNat_ofNat', Nat.mod_eq_of_lt h7lt]
  have hmul : (s.toUSize * 8).toNat = s.toNat * 8 := by
    rw [USize.toNat_mul, hs, h8, Nat.mod_eq_of_lt hmulLt]
  have hadd : (s.toUSize * 8 + 7).toNat = s.toNat * 8 + 7 := by
    rw [USize.toNat_add, hmul, h7, Nat.mod_eq_of_lt haddLt]
  have hhiu : hi.usize.toNat = hi.size := by
    rw [ByteArray.usize, USize.toNat_ofNat', Nat.mod_eq_of_lt hhi]
  unfold limbAddSlotByteOkU
  simp only [decide_eq_true_eq, USize.lt_iff_toNat_lt, hadd, hhiu]

/-- Pure-`USize` `Decidable` instance for `s.toNat * 8 + 7 < hi.size` given
`hi.size < USize.size`. -/
@[always_inline] public def decLimbAddSlotOk (hi : @& ByteArray) (hhi : hi.size < USize.size)
    (s : Slot) : Decidable (s.toNat * 8 + 7 < hi.size) :=
  if h : limbAddSlotByteOkU hi.usize s then
    isTrue ((limbAddSlotByteOkU_iff hhi s).mp h)
  else
    isFalse fun hs => h ((limbAddSlotByteOkU_iff hhi s).mpr hs)

private theorem limbAdd_dec_step {i lim : UInt64} (hlt : i < lim) :
    lim.toNat - (i + 1).toNat < lim.toNat - i.toNat := by
  rw [u64_add1_toNat_of_lt hlt]
  exact Nat.sub_lt_sub_left hlt (Nat.lt_succ_self _)

private theorem limbAddRangeSafe_of_ok {memSize : Nat} {lo hi base : UInt64}
    (hsz : memSize < USize.size) (hok : limbAddRangeOkU64 memSize.toUInt64 lo hi base = true) :
    limbAddRangeSafe lo hi base memSize := by
  intro hlt2
  unfold limbAddRangeOkU64 at hok
  rw [decide_eq_true hlt2, Bool.not_true, Bool.false_or] at hok
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hok
  have hb : base ≤ memSize.toUInt64 := of_decide_eq_true h1
  have hhi : hi ≤ (memSize.toUInt64 - base) >>> 3 := of_decide_eq_true h2
  have hszNat : memSize.toUInt64.toNat = memSize := nat_toUInt64_toNat_of_lt_usize hsz
  have hbNat : base.toNat ≤ memSize := hszNat ▸ hb
  have hsub : (memSize.toUInt64 - base).toNat = memSize - base.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hb, hszNat]
  have hshr : ((memSize.toUInt64 - base) >>> 3).toNat = (memSize - base.toNat) / 8 := by
    have hm : UInt64.toNat 3 % 64 = 3 := by decide
    rw [UInt64.toNat_shiftRight, hm, hsub, Nat.shiftRight_eq_div_pow]
  have hhiNat : hi.toNat ≤ (memSize - base.toNat) / 8 := hshr ▸ hhi
  have hmul : hi.toNat * 8 ≤ memSize - base.toNat :=
    Nat.le_trans (Nat.mul_le_mul_right 8 hhiNat) (Nat.div_mul_le_self _ 8)
  exact Nat.add_comm (hi.toNat * 8) base.toNat ▸ Nat.add_le_of_le_sub hbNat hmul

private theorem limbAddLoopSafe_of_tailBounds {condA condB : Bool}
    {i lim pA na pB nb pOut : UInt64} {mem : ByteArray} (hlt : i < lim)
    (hchk : checkLimbAddTailBounds condA condB i lim pA na pB nb pOut mem = true) :
    LimbAddLoopSafe condA condB i lim pA na pB nb pOut mem.size := by
  by_cases hsz : mem.size < USize.size
  · refine ⟨hsz, fun _ => ?_⟩
    unfold checkLimbAddTailBounds at hchk
    rw [dite_eq_left hsz, decide_eq_true hlt, Bool.not_true, Bool.false_or] at hchk
    obtain ⟨hAB, hO⟩ := (Bool.and_eq_true _ _).mp hchk
    obtain ⟨hA, hB⟩ := (Bool.and_eq_true _ _).mp hAB
    have srcOf : ∀ {isCond : Bool} {base len : UInt64},
        limbAddSrcOkU64 isCond mem.size.toUInt64 i lim base len = true →
        limbAddSrcSafe isCond i lim base len mem.size := by
      intro isCond base len hs
      cases isCond <;> exact limbAddRangeSafe_of_ok hsz hs
    exact ⟨srcOf hA, srcOf hB, limbAddRangeSafe_of_ok hsz hO⟩
  · unfold checkLimbAddTailBounds at hchk; rw [dite_eq_right hsz] at hchk; cases hchk

private theorem checkLimbAddBounds_split {condA condB : Bool}
    {i lim pA na pB nb pOut : UInt64} {mem : ByteArray}
    (hchk : checkLimbAddBounds condA condB i lim pA na pB nb pOut mem = true) :
    mem.size < USize.size ∧
      limbAddSrc1ModeOkU64 condA condB mem.size.toUInt64 i lim pA na = true ∧
      limbAddSrc1OkU64 condB mem.size.toUInt64 i pB nb = true ∧
      limbAddAddr8OkU64 mem.size.toUInt64 (limbAddAddr pOut i) = true ∧
      checkLimbAddTailBounds condA condB (i + 1) lim pA na pB nb pOut mem = true := by
  by_cases hsz : mem.size < USize.size
  · unfold checkLimbAddBounds at hchk; rw [dite_eq_left hsz] at hchk
    obtain ⟨h123, h4⟩ := (Bool.and_eq_true _ _).mp hchk
    obtain ⟨h12, h3⟩ := (Bool.and_eq_true _ _).mp h123
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h12
    exact ⟨hsz, h1, h2, h3, h4⟩
  · unfold checkLimbAddBounds at hchk; rw [dite_eq_right hsz] at hchk; cases hchk

private theorem checkLimbAddTailBounds_size_congr {condA condB : Bool}
    {i lim pA na pB nb pOut : UInt64} {m1 m2 : ByteArray} (hsz : m1.size = m2.size)
    (h : checkLimbAddTailBounds condA condB i lim pA na pB nb pOut m2 = true) :
    checkLimbAddTailBounds condA condB i lim pA na pB nb pOut m1 = true := by
  unfold checkLimbAddTailBounds at h ⊢; rw [hsz]; exact h

private theorem limbAdd_slotOk_set {hi : ByteArray} {d s : Slot} {v : UInt64}
    (hd : Frame.SlotOk hi d) (hhi : hi.size < USize.size) (hs : Frame.SlotOk hi s) :
    Frame.SlotOk (Frame.set hi d v hd hhi) s := by
  unfold Frame.SlotOk at hs ⊢; rw [Frame.set_size]; exact hs

@[expose] public section

/-- Read one limb for pre-checked iteration `0` at index `i`. -/
@[always_inline] def readLimbAddFast1 (isCond : Bool) (i base len : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hok : limbAddSrc1OkU64 isCond mem.size.toUInt64 i base len = true) : UInt64 :=
  if hcnd : isCond then
    if hc : i < len then
      let addr := limbAddAddr base i
      ld8 mem addr.toUSize
        (limbAddAddr8OkU64_lt hsz (by exact limbAdd_src1_ok_true hcnd hc hok)) hsz
    else
      0
  else
    let addr := limbAddAddr base i
    ld8 mem addr.toUSize
      (limbAddAddr8OkU64_lt hsz (by exact limbAdd_src1_ok_false hcnd hok)) hsz

/-- Read one limb in zero-check register-resident execution inside `[i, lim)`. -/
@[always_inline] def readLimbAddFast (isCond : Bool) (i lim base len : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hlt : i < lim)
    (hsafe : limbAddSrcSafe isCond i lim base len mem.size) : UInt64 :=
  if hcnd : isCond then
    if hc : i < len then
      let addr := limbAddAddr base i
      ld8 mem addr.toUSize (by
        exact limbAddRangeSafe_addr_ok (limbAdd_src_safe_true hcnd hsafe) hsz
          (limbAdd_lt_min hc hlt)) hsz
    else
      0
  else
    let addr := limbAddAddr base i
    ld8 mem addr.toUSize
      (by exact limbAddRangeSafe_addr_ok (limbAdd_src_safe_false hcnd hsafe) hsz hlt) hsz

/-- Zero-bounds-check tail-recursive pure-Lean `ByteArray` `mpn_add_n` carry-chain loop. -/
@[specialize 1 2]
def limbAddNCore (condA condB : Bool)
    (i lim c pA na pB nb pOut : UInt64) (mem : ByteArray)
    (hsafe : LimbAddLoopSafe condA condB i lim pA na pB nb pOut mem.size) :
    UInt64 × ByteArray :=
  if hlt : i < lim then
    let av := readLimbAddFast condA i lim pA na mem hsafe.1 hlt (hsafe.2 hlt).1
    let bv := readLimbAddFast condB i lim pB nb mem hsafe.1 hlt (hsafe.2 hlt).2.1
    let (sum, cout) := limbAddStep av bv c
    let outAddr := limbAddAddr pOut i
    let mem' := st8 mem outAddr.toUSize sum
      (limbAddRangeSafe_addr_ok (hsafe.2 hlt).2.2 hsafe.1 hlt) hsafe.1
    limbAddNCore condA condB (i + 1) lim cout pA na pB nb pOut mem'
      (by exact (st8_size_eq mem outAddr.toUSize sum _ hsafe.1).symm ▸
        limbAddLoopSafe_step hsafe hlt)
  else
    (c, mem)
termination_by lim.toNat - i.toNat
decreasing_by exact limbAdd_dec_step hlt

/-- Execute the verified tail `[i, lim)` of `mpn_add_n` linearly without `Option`. -/
@[inline] def runLimbAddTailOk (condA condB : Bool)
    (i lim c pA na pB nb pOut : UInt64) (mem : ByteArray)
    (hchk : checkLimbAddTailBounds condA condB i lim pA na pB nb pOut mem = true) :
    UInt64 × UInt64 × ByteArray :=
  if hlt : i < lim then
    have hsafe : LimbAddLoopSafe condA condB i lim pA na pB nb pOut mem.size := by
      exact limbAddLoopSafe_of_tailBounds hlt hchk
    let (c', mem') :=
      match condA, condB with
      | true, true => limbAddNCore true true i lim c pA na pB nb pOut mem hsafe
      | true, false => limbAddNCore true false i lim c pA na pB nb pOut mem hsafe
      | false, true => limbAddNCore false true i lim c pA na pB nb pOut mem hsafe
      | false, false => limbAddNCore false false i lim c pA na pB nb pOut mem hsafe
    (lim, c', mem')
  else
    (i, c, mem)

/-- Execute the tail `[i, lim)` of `mpn_add_n` in zero-check `ByteArray` mode. -/
@[always_inline] def runLimbAddTail (condA condB : Bool)
    (i lim c pA na pB nb pOut : UInt64) (mem : ByteArray) :
    Option (UInt64 × UInt64 × ByteArray) :=
  if hchk : checkLimbAddTailBounds condA condB i lim pA na pB nb pOut mem then
    some (runLimbAddTailOk condA condB i lim c pA na pB nb pOut mem hchk)
  else
    none

/-- Verified linear rotated `mpn_add_n` executor (`hchk` proven upfront, zero `Option` after
`st8`, so `mem` retains `m_rc == 1`). -/
@[specialize 1 2]
def runLimbAddRawOk (condA condB : Bool)
    (i lim c pA na pB nb pOut : UInt64) (mem : ByteArray)
    (hchk : checkLimbAddBounds condA condB i lim pA na pB nb pOut mem = true) :
    UInt64 × UInt64 × ByteArray :=
  have hsz : mem.size < USize.size := by exact (checkLimbAddBounds_split hchk).1
  let av := readLimbAddFast1 condA i pA na mem hsz
    (by exact limbAddSrc1ModeOkU64_to_src1 (checkLimbAddBounds_split hchk).2.1)
  let bv := readLimbAddFast1 condB i pB nb mem hsz
    (by exact (checkLimbAddBounds_split hchk).2.2.1)
  let (sum, c1) := limbAddStep av bv c
  let outAddr := limbAddAddr pOut i
  let mem1 := st8 mem outAddr.toUSize sum
    (by exact limbAddAddr8OkU64_lt hsz (checkLimbAddBounds_split hchk).2.2.2.1) hsz
  runLimbAddTailOk condA condB (i + 1) lim c1 pA na pB nb pOut mem1
    (by
      exact checkLimbAddTailBounds_size_congr (st8_size_eq mem outAddr.toUSize sum _ hsz)
        (checkLimbAddBounds_split hchk).2.2.2.2)

/-- Execute rotated `mpn_add_n` (`1` iteration at `i`, then `[i + 1, lim)`) with `0` per-limb
bounds checks. Returns `none` iff the `O(1)` up-front bounds check fails. -/
@[always_inline] def runLimbAddRaw (condA condB : Bool)
    (i lim c pA na pB nb pOut : UInt64) (mem : ByteArray) :
    Option (UInt64 × UInt64 × ByteArray) :=
  if hchk : checkLimbAddBounds condA condB i lim pA na pB nb pOut mem then
    some (runLimbAddRawOk condA condB i lim c pA na pB nb pOut mem hchk)
  else
    none

/-- Specialized pure-Lean `mpn_add_n` entry point (conditional-source `bn_add` form). -/
@[inline] def limbAddN (i lim c pA na pB nb pOut : UInt64) (mem : ByteArray) :
    Option (UInt64 × UInt64 × ByteArray) :=
  runLimbAddRaw true true i lim c pA na pB nb pOut mem

/-- Execute a `LimbAddDesc` on an abstract frame `List UInt64` and `ByteArray`. -/
@[inline] def execLimbAddFrame (desc : LimbAddDesc) (f : List UInt64) (mem : ByteArray) :
    Option (List UInt64 × ByteArray) :=
  let i0 := AVM.frameGet f desc.sIdx
  let lim := AVM.frameGet f desc.sLim
  let c0 := AVM.frameGet f desc.sCarry
  let pA := AVM.frameGet f desc.sAbase
  let (condA, na) := match desc.sAlen? with
    | some s => (true, AVM.frameGet f s)
    | none => (false, 0)
  let pB := AVM.frameGet f desc.sBbase
  let (condB, nb) := match desc.sBlen? with
    | some s => (true, AVM.frameGet f s)
    | none => (false, 0)
  let pOut := AVM.frameGet f desc.sObase
  match runLimbAddRaw condA condB i0 lim c0 pA na pB nb pOut mem with
  | none => none
  | some (i', c', mem') =>
    let f1 := AVM.frameSet f desc.sIdx i'
    let f2 := AVM.frameSet f1 desc.sCarry c'
    some (f2, mem')

@[inline] def limbReadCondSlot (hi : @& ByteArray) (hhi : hi.size < USize.size)
    (s? : Option Slot) : Option (Bool × UInt64) :=
  match s? with
  | none => some (false, 0)
  | some s =>
    @dite _ _ (decLimbAddSlotOk hi hhi s)
      (fun hs => some (true, Frame.get hi s hs hhi))
      (fun _ => none)

/-- Execute a `LimbAddDesc` directly on a flat `ByteArray` register frame `hi` and linear
memory `mem`, threading `hi` and `mem` linearly (`KernelLinOut Unit`, zero `Option` COW)
with pure-`USize` slot bounds checks. -/
@[noinline] def execLimbAddHi (desc : @& LimbAddDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Unit :=
  @dite _ _ (decLimbAddSlotOk hi hhi desc.sIdx) (fun hsIdx =>
    @dite _ _ (decLimbAddSlotOk hi hhi desc.sLim) (fun hsLim =>
      @dite _ _ (decLimbAddSlotOk hi hhi desc.sCarry) (fun hsCarry =>
        @dite _ _ (decLimbAddSlotOk hi hhi desc.sAbase) (fun hsA =>
          @dite _ _ (decLimbAddSlotOk hi hhi desc.sBbase) (fun hsB =>
            @dite _ _ (decLimbAddSlotOk hi hhi desc.sObase) (fun hsO =>
              match limbReadCondSlot hi hhi desc.sAlen?, limbReadCondSlot hi hhi desc.sBlen? with
              | some (condA, na), some (condB, nb) =>
                let i0 := Frame.get hi desc.sIdx hsIdx hhi
                let lim := Frame.get hi desc.sLim hsLim hhi
                let c0 := Frame.get hi desc.sCarry hsCarry hhi
                let pA := Frame.get hi desc.sAbase hsA hhi
                let pB := Frame.get hi desc.sBbase hsB hhi
                let pOut := Frame.get hi desc.sObase hsO hhi
                if hchk : checkLimbAddBounds condA condB i0 lim pA na pB nb pOut mem then
                  let (i', c', mem') :=
                    runLimbAddRawOk condA condB i0 lim c0 pA na pB nb pOut mem hchk
                  let hi1 := Frame.set hi desc.sIdx i' hsIdx hhi
                  .ok () (Frame.set hi1 desc.sCarry c'
                    (by exact limbAdd_slotOk_set hsIdx hhi hsCarry)
                    (by exact (Frame.set_size hi desc.sIdx i' hsIdx hhi).symm ▸ hhi)) mem'
                else .fallback hi mem
              | _, _ => .fallback hi mem
            ) (fun _ => .fallback hi mem)
          ) (fun _ => .fallback hi mem)
        ) (fun _ => .fallback hi mem)
      ) (fun _ => .fallback hi mem)
    ) (fun _ => .fallback hi mem)
  ) (fun _ => .fallback hi mem)

private theorem limbAdd_fallback_ite {P : Prop} {inst : Decidable P}
    {hi mem hi' mem' : ByteArray} {t : P → KernelLinOut Unit}
    (h : @dite _ P inst t (fun _ => KernelLinOut.fallback hi mem) = .fallback hi' mem')
    (ht : ∀ hp, t hp = .fallback hi' mem' → hi' = hi ∧ mem' = mem) :
    hi' = hi ∧ mem' = mem := by
  cases inst with
  | isTrue hp => exact ht hp h
  | isFalse _ => cases h; exact ⟨rfl, rfl⟩

public theorem execLimbAddHi_fallback_eq {desc : LimbAddDesc} {hi mem hi' mem' : ByteArray}
    {hhi : hi.size < USize.size}
    (h : execLimbAddHi desc hi mem hhi = .fallback hi' mem') :
    hi' = hi ∧ mem' = mem := by
  unfold execLimbAddHi at h; dsimp only at h
  refine limbAdd_fallback_ite h fun _ h => limbAdd_fallback_ite h fun _ h =>
    limbAdd_fallback_ite h fun _ h => limbAdd_fallback_ite h fun _ h =>
    limbAdd_fallback_ite h fun _ h => limbAdd_fallback_ite h fun _ h => ?_
  split at h <;> try (cases h; exact ⟨rfl, rfl⟩)
  split at h; · cases h
  · cases h; exact ⟨rfl, rfl⟩

/-! ## 3. Decidable Structural Pattern Recognizer & Validator -/

/-- Extract the base operand from a commutative `addM d a b fullMask64` where exactly one
operand equals `offSlot`. -/
@[inline] def matchBaseAdd? (a b offSlot : Slot) : Option Slot :=
  if a == offSlot && b != offSlot then some b
  else if b == offSlot && a != offSlot then some a
  else none

/-- Check that `s` is not in a small list of forbidden slots. -/
@[inline] def slotNotIn (s : Slot) (xs : List Slot) : Bool :=
  xs.all (· != s)

end

private theorem kmOpt_eq {α : Type} {f : Instr → Option α} {o : Option Instr} {v : α}
    {g : α → Instr}
    (hf : ∀ {i v}, f i = some v → i = g v) (h : o.bind f = some v) : o = some (g v) := by
  cases o with
  | none => cases h
  | some i => exact congrArg some (hf h)

private theorem kmAddc64_eq' {i d0 d1 a b c} :
    kmAddc64 i = some (d0, d1, a, b, c) → i = .addc d0 d1 a b c 64 0xffffffffffffffff := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨⟨rfl, rfl⟩, ⟨⟩⟩ := km_eq2 h; rfl

private theorem la_lt_of_ge_false {a b : Nat} {c : Bool}
    (h : (c || decide (b ≤ a)) = false) : a < b :=
  Nat.lt_of_not_ge (of_decide_eq_false (Bool.or_eq_false_iff.mp h).2)

/-- Recognize the 17-op rotated conditional-source `mpn_add_n` carry-chain loop at `st`. -/
public def checkLimbAddCondAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option LimbAddDesc :=
  let ns := fn.numSlots.toNat
  let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 17 ≥ slice.size then none
  else
    let exitOff := st + 17
    let exitLive := liveIn.getD exitOff #[]
    if exitLive.size != ns then none
    else
      slice[st]?.bind kmJult >>= fun (idx0, alen, pc3) =>
      slice[st + 1]?.bind kmMovI0 >>= fun va0 =>
      slice[st + 2]?.bind kmJmp >>= fun pc6 =>
      slice[st + 3]?.bind kmShlI3 >>= fun (t1, idx3) =>
      slice[st + 4]?.bind kmAddM64 >>= fun (t1', a4, b4) =>
      slice[st + 5]?.bind kmLd8_64 >>= fun (va5, t1'5) =>
      slice[st + 6]?.bind kmJult >>= fun (idx6, blen, pc9) =>
      slice[st + 7]?.bind kmMovI0 >>= fun vb0 =>
      slice[st + 8]?.bind kmJmp >>= fun pc12 =>
      slice[st + 9]?.bind kmShlI3 >>= fun (t2, idx9) =>
      slice[st + 10]?.bind kmAddM64 >>= fun (t2', a10, b10) =>
      slice[st + 11]?.bind kmLd8_64 >>= fun (vb11, t2'11) =>
      slice[st + 12]?.bind kmAddc64 >>= fun (sSum, sCarry, argA, argB, cIn) =>
      slice[st + 13]?.bind kmShlI3 >>= fun (t3, idx13) =>
      slice[st + 14]?.bind kmAddM64 >>= fun (t3', a14, b14) =>
      slice[st + 15]?.bind kmSt8 >>= fun (sum15, t3'15) =>
      slice[st + 16]?.bind kmIncjlt >>= fun (sIdx, sLim, backPc) =>
      matchBaseAdd? a4 b4 t1 >>= fun sAbase =>
      matchBaseAdd? a10 b10 t2 >>= fun sBbase =>
      matchBaseAdd? a14 b14 t3 >>= fun sObase =>
      let pcsOk :=
        pc3.toNat == e + (st + 3) && pc6.toNat == e + (st + 6) &&
        pc9.toNat == e + (st + 9) && pc12.toNat == e + (st + 12) && backPc.toNat == e + st
      let idxOk :=
        idx0 == sIdx && idx3 == sIdx && idx6 == sIdx && idx9 == sIdx && idx13 == sIdx
      let regsOk :=
        va0 == va5 && vb0 == vb11 && t1'5 == t1' && t2'11 == t2' &&
        t3'15 == t3' && sum15 == sSum && cIn == sCarry &&
        ((argA == va5 && argB == vb11) || (argA == vb11 && argB == va5))
      let invs : List Slot := [sLim, sAbase, alen, sBbase, blen, sObase]
      let temps : List Slot := [t1, t1', va5, t2, t2', vb11, sSum, t3, t3']
      let boundsOk :=
        sIdx.toNat < ns && sCarry.toNat < ns &&
        invs.all (·.toNat < ns) && temps.all (·.toNat < ns)
      let disjointOk :=
        sIdx != sCarry && slotNotIn sIdx invs && slotNotIn sCarry invs &&
        temps.all (fun t => t != sIdx && t != sCarry && slotNotIn t invs) &&
        t2 != va5 && t2' != va5 && vb11 != va5 && t3 != sSum && t3' != sSum
      let deadOk := temps.all (fun t => !(exitLive.getD t.toNat false))
      if pcsOk && idxOk && regsOk && boundsOk && disjointOk && deadOk then
        some { sIdx := sIdx, sLim := sLim, sAbase := sAbase, sAlen? := some alen,
               sBbase := sBbase, sBlen? := some blen, sObase := sObase, sCarry := sCarry,
               headerOff := st, exitOff := exitOff }
      else none

/-- Recognize the 11-op rotated unconditional-source `mpn_add_n` carry-chain loop at `st`. -/
public def checkLimbAddUncondAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option LimbAddDesc :=
  let ns := fn.numSlots.toNat
  let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 11 ≥ slice.size then none
  else
    let exitOff := st + 11
    let exitLive := liveIn.getD exitOff #[]
    if exitLive.size != ns then none
    else
      slice[st]?.bind kmShlI3 >>= fun (t1, idx0) =>
      slice[st + 1]?.bind kmAddM64 >>= fun (t1', a1, b1) =>
      slice[st + 2]?.bind kmLd8_64 >>= fun (va, t1'2) =>
      slice[st + 3]?.bind kmShlI3 >>= fun (t2, idx3) =>
      slice[st + 4]?.bind kmAddM64 >>= fun (t2', a4, b4) =>
      slice[st + 5]?.bind kmLd8_64 >>= fun (vb, t2'5) =>
      slice[st + 6]?.bind kmAddc64 >>= fun (sSum, sCarry, argA, argB, cIn) =>
      slice[st + 7]?.bind kmShlI3 >>= fun (t3, idx7) =>
      slice[st + 8]?.bind kmAddM64 >>= fun (t3', a8, b8) =>
      slice[st + 9]?.bind kmSt8 >>= fun (sum9, t3'9) =>
      slice[st + 10]?.bind kmIncjlt >>= fun (sIdx, sLim, backPc) =>
      matchBaseAdd? a1 b1 t1 >>= fun sAbase =>
      matchBaseAdd? a4 b4 t2 >>= fun sBbase =>
      matchBaseAdd? a8 b8 t3 >>= fun sObase =>
      let pcsOk := backPc.toNat == e + st
      let idxOk := idx0 == sIdx && idx3 == sIdx && idx7 == sIdx
      let regsOk :=
        t1'2 == t1' && t2'5 == t2' && t3'9 == t3' && sum9 == sSum && cIn == sCarry &&
        ((argA == va && argB == vb) || (argA == vb && argB == va))
      let invs : List Slot := [sLim, sAbase, sBbase, sObase]
      let temps : List Slot := [t1, t1', va, t2, t2', vb, sSum, t3, t3']
      let boundsOk :=
        sIdx.toNat < ns && sCarry.toNat < ns &&
        invs.all (·.toNat < ns) && temps.all (·.toNat < ns)
      let disjointOk :=
        sIdx != sCarry && slotNotIn sIdx invs && slotNotIn sCarry invs &&
        temps.all (fun t => t != sIdx && t != sCarry && slotNotIn t invs) &&
        t2 != va && t2' != va && vb != va && t3 != sSum && t3' != sSum
      let deadOk := temps.all (fun t => !(exitLive.getD t.toNat false))
      if pcsOk && idxOk && regsOk && boundsOk && disjointOk && deadOk then
        some { sIdx := sIdx, sLim := sLim, sAbase := sAbase, sAlen? := none,
               sBbase := sBbase, sBlen? := none, sObase := sObase, sCarry := sCarry,
               headerOff := st, exitOff := exitOff }
      else none

public theorem checkLimbAddCondAt_unpack {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : LimbAddDesc} {R : Prop}
    (hchk : checkLimbAddCondAt fn slice liveIn st = some desc)
    (k : ∀ (sIdx sLim sAbase alen sBbase blen sObase sCarry : Slot)
      (t1 t1' va0 t2 t2' vb0 sSum argA argB t3 t3' : Slot)
      (a4 b4 a10 b10 a14 b14 : Slot) (pc3 pc6 pc9 pc12 backPc : UInt32),
      st + 17 < slice.size →
      (liveIn.getD (st + 17) #[]).size = fn.numSlots.toNat →
      slice[st]? = some (.jult sIdx alen pc3) →
      slice[st + 1]? = some (.movI va0 0) →
      slice[st + 2]? = some (.jmp pc6) →
      slice[st + 3]? = some (.shlI t1 sIdx 3 0xffffffffffffffff) →
      slice[st + 4]? = some (.addM t1' a4 b4 0xffffffffffffffff) →
      slice[st + 5]? = some (.ld8 va0 t1' 0xffffffffffffffff) →
      slice[st + 6]? = some (.jult sIdx blen pc9) →
      slice[st + 7]? = some (.movI vb0 0) →
      slice[st + 8]? = some (.jmp pc12) →
      slice[st + 9]? = some (.shlI t2 sIdx 3 0xffffffffffffffff) →
      slice[st + 10]? = some (.addM t2' a10 b10 0xffffffffffffffff) →
      slice[st + 11]? = some (.ld8 vb0 t2' 0xffffffffffffffff) →
      slice[st + 12]? = some (.addc sSum sCarry argA argB sCarry 64 0xffffffffffffffff) →
      slice[st + 13]? = some (.shlI t3 sIdx 3 0xffffffffffffffff) →
      slice[st + 14]? = some (.addM t3' a14 b14 0xffffffffffffffff) →
      slice[st + 15]? = some (.st8 sSum t3') →
      slice[st + 16]? = some (.incjlt sIdx sLim backPc) →
      matchBaseAdd? a4 b4 t1 = some sAbase →
      matchBaseAdd? a10 b10 t2 = some sBbase →
      matchBaseAdd? a14 b14 t3 = some sObase →
      ((argA = va0 ∧ argB = vb0) ∨ (argA = vb0 ∧ argB = va0)) →
      (let ns := fn.numSlots.toNat; let e := fn.entry.toNat
       let exitLive := liveIn.getD (st + 17) #[]
       let invs : List Slot := [sLim, sAbase, alen, sBbase, blen, sObase]
       let temps : List Slot := [t1, t1', va0, t2, t2', vb0, sSum, t3, t3']
       (pc3.toNat == e + (st + 3) && pc6.toNat == e + (st + 6) &&
        pc9.toNat == e + (st + 9) && pc12.toNat == e + (st + 12) && backPc.toNat == e + st) &&
       (sIdx.toNat < ns && sCarry.toNat < ns &&
        invs.all (·.toNat < ns) && temps.all (·.toNat < ns)) &&
       (sIdx != sCarry && slotNotIn sIdx invs && slotNotIn sCarry invs &&
        temps.all (fun t => t != sIdx && t != sCarry && slotNotIn t invs) &&
        t2 != va0 && t2' != va0 && vb0 != va0 && t3 != sSum && t3' != sSum) &&
       temps.all (fun t => !(exitLive.getD t.toNat false))) = true →
      desc = { sIdx, sLim, sAbase, sAlen? := some alen, sBbase, sBlen? := some blen,
               sObase, sCarry, headerOff := st, exitOff := st + 17 } → R) : R := by
  unfold checkLimbAddCondAt at hchk; obtain ⟨hpreF, h⟩ := km_ite_none hchk
  obtain ⟨hliveSzF, h⟩ := km_ite_none h
  have hst17 : st + 17 < slice.size := la_lt_of_ge_false hpreF
  have hExitSz : (liveIn.getD (st + 17) #[]).size = fn.numSlots.toNat :=
    bne_eq_false_iff_eq.mp hliveSzF
  refine km_bind3 h fun idx0 alen pc3 h0 h => km_bind1 h fun va0 h1 h => km_bind1 h fun pc6 h2 h =>
    km_bind2 h fun t1 idx3 h3 h => km_bind3 h fun t1' a4 b4 h4 h => km_bind2 h fun va5 t1'5 h5 h =>
    km_bind3 h fun idx6 blen pc9 h6 h => km_bind1 h fun vb0 h7 h => km_bind1 h fun pc12 h8 h =>
    km_bind2 h fun t2 idx9 h9 h => km_bind3 h fun t2' a10 b10 h10 h =>
    km_bind2 h fun vb11 t2'11 h11 h =>
    km_bind5 h fun sSum sCarry argA argB cIn h12 h => km_bind2 h fun t3 idx13 h13 h =>
    km_bind3 h fun t3' a14 b14 h14 h => km_bind2 h fun sum15 t3'15 h15 h =>
    km_bind3 h fun sIdx sLim backPc h16 h => km_bind1 h fun sAbase hmA h =>
    km_bind1 h fun sBbase hmB h => km_bind1 h fun sObase hmO h => ?_
  dsimp only at h
  obtain ⟨hcond0, hdEq⟩ := km_ite_some h
  have hC := Bool.and_eq_true .. |>.mp hcond0; have hC1 := Bool.and_eq_true .. |>.mp hC.1
  have hC2 := Bool.and_eq_true .. |>.mp hC1.1; have hC3 := Bool.and_eq_true .. |>.mp hC2.1
  have hC4 := Bool.and_eq_true .. |>.mp hC3.1
  have hIdxs := hC4.2; have hRegs := hC3.2
  let i4 := hIdxs; let i3 := km_and_eq_true_left i4; let i2 := km_and_eq_true_left i3
  let i1 := km_and_eq_true_left i2
  let r7 := km_and_eq_true_left hRegs; let r6 := km_and_eq_true_left r7
  let r5 := km_and_eq_true_left r6; let r4 := km_and_eq_true_left r5
  let r3 := km_and_eq_true_left r4; let r2 := km_and_eq_true_left r3
  have heqVa : va0 = va5 := beq_iff_eq.mp (km_and_eq_true_left r2)
  have heqVb : vb0 = vb11 := km_beq_right r2
  have hArg : (argA = va0 ∧ argB = vb0) ∨ (argA = vb0 ∧ argB = va0) := by
    have ho := km_and_eq_true_right hRegs
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, ← heqVa, ← heqVb] at ho
    exact ho
  have hs0 := kmOpt_eq (g := fun p => .jult p.1 p.2.1 p.2.2) (fun h => kmJult_eq h) h0
  rw [beq_iff_eq.mp (km_and_eq_true_left i1)] at hs0
  have hs3 := kmOpt_eq (g := fun p => .shlI p.1 p.2 3 0xffffffffffffffff) (fun h => kmShlI3_eq h) h3
  rw [km_beq_right i1] at hs3
  have hs5 := kmOpt_eq (g := fun p => .ld8 p.1 p.2 0xffffffffffffffff) (fun h => kmLd8_64_eq h) h5
  rw [← heqVa, km_beq_right r3] at hs5
  have hs6 := kmOpt_eq (g := fun p => .jult p.1 p.2.1 p.2.2) (fun h => kmJult_eq h) h6
  rw [km_beq_right i2] at hs6
  have hs9 := kmOpt_eq (g := fun p => .shlI p.1 p.2 3 0xffffffffffffffff) (fun h => kmShlI3_eq h) h9
  rw [km_beq_right i3] at hs9
  have hs11 := kmOpt_eq (g := fun p => .ld8 p.1 p.2 0xffffffffffffffff) (fun h => kmLd8_64_eq h) h11
  rw [← heqVb, km_beq_right r4] at hs11
  have hs12 := kmOpt_eq
    (g := fun p => .addc p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 64 0xffffffffffffffff)
    (fun h => kmAddc64_eq' h) h12
  rw [km_beq_right r7] at hs12
  have hs13 := kmOpt_eq (g := fun p => .shlI p.1 p.2 3 0xffffffffffffffff)
    (fun h => kmShlI3_eq h) h13
  rw [km_beq_right i4] at hs13
  have hs15 := kmOpt_eq (g := fun p => .st8 p.1 p.2) (fun h => kmSt8_eq h) h15
  rw [km_beq_right r6, km_beq_right r5] at hs15
  have hcond : (let ns := fn.numSlots.toNat; let e := fn.entry.toNat
       let exitLive := liveIn.getD (st + 17) #[]
       let invs : List Slot := [sLim, sAbase, alen, sBbase, blen, sObase]
       let temps : List Slot := [t1, t1', va0, t2, t2', vb0, sSum, t3, t3']
       (pc3.toNat == e + (st + 3) && pc6.toNat == e + (st + 6) &&
        pc9.toNat == e + (st + 9) && pc12.toNat == e + (st + 12) && backPc.toNat == e + st) &&
       (sIdx.toNat < ns && sCarry.toNat < ns &&
        invs.all (·.toNat < ns) && temps.all (·.toNat < ns)) &&
       (sIdx != sCarry && slotNotIn sIdx invs && slotNotIn sCarry invs &&
        temps.all (fun t => t != sIdx && t != sCarry && slotNotIn t invs) &&
        t2 != va0 && t2' != va0 && vb0 != va0 && t3 != sSum && t3' != sSum) &&
       temps.all (fun t => !(exitLive.getD t.toNat false))) = true := by
    dsimp only; rw [heqVa, heqVb]
    exact Bool.and_eq_true .. |>.mpr ⟨Bool.and_eq_true .. |>.mpr
      ⟨Bool.and_eq_true .. |>.mpr ⟨hC4.1, hC2.2⟩, hC1.2⟩, hC.2⟩
  exact k sIdx sLim sAbase alen sBbase blen sObase sCarry t1 t1' va0 t2 t2' vb0 sSum argA argB
    t3 t3' a4 b4 a10 b10 a14 b14 pc3 pc6 pc9 pc12 backPc hst17 hExitSz
    hs0 (kmOpt_eq (g := fun d => .movI d 0) (fun h => kmMovI0_eq h) h1)
    (kmOpt_eq (g := .jmp) (fun h => kmJmp_eq h) h2) hs3
    (kmOpt_eq (g := fun p => .addM p.1 p.2.1 p.2.2 0xffffffffffffffff) (fun h => kmAddM64_eq h) h4)
    hs5 hs6 (kmOpt_eq (g := fun d => .movI d 0) (fun h => kmMovI0_eq h) h7)
    (kmOpt_eq (g := .jmp) (fun h => kmJmp_eq h) h8) hs9
    (kmOpt_eq (g := fun p => .addM p.1 p.2.1 p.2.2 0xffffffffffffffff) (fun h => kmAddM64_eq h) h10)
    hs11 hs12 hs13
    (kmOpt_eq (g := fun p => .addM p.1 p.2.1 p.2.2 0xffffffffffffffff) (fun h => kmAddM64_eq h) h14)
    hs15 (kmOpt_eq (g := fun p => .incjlt p.1 p.2.1 p.2.2) (fun h => kmIncjlt_eq h) h16)
    hmA hmB hmO hArg hcond hdEq.symm

public theorem checkLimbAddUncondAt_unpack {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : LimbAddDesc} {R : Prop}
    (hchk : checkLimbAddUncondAt fn slice liveIn st = some desc)
    (k : ∀ (sIdx sLim sAbase sBbase sObase sCarry : Slot)
      (t1 t1' va t2 t2' vb sSum argA argB t3 t3' : Slot)
      (a1 b1 a4 b4 a8 b8 : Slot) (backPc : UInt32),
      st + 11 < slice.size →
      (liveIn.getD (st + 11) #[]).size = fn.numSlots.toNat →
      slice[st]? = some (.shlI t1 sIdx 3 0xffffffffffffffff) →
      slice[st + 1]? = some (.addM t1' a1 b1 0xffffffffffffffff) →
      slice[st + 2]? = some (.ld8 va t1' 0xffffffffffffffff) →
      slice[st + 3]? = some (.shlI t2 sIdx 3 0xffffffffffffffff) →
      slice[st + 4]? = some (.addM t2' a4 b4 0xffffffffffffffff) →
      slice[st + 5]? = some (.ld8 vb t2' 0xffffffffffffffff) →
      slice[st + 6]? = some (.addc sSum sCarry argA argB sCarry 64 0xffffffffffffffff) →
      slice[st + 7]? = some (.shlI t3 sIdx 3 0xffffffffffffffff) →
      slice[st + 8]? = some (.addM t3' a8 b8 0xffffffffffffffff) →
      slice[st + 9]? = some (.st8 sSum t3') →
      slice[st + 10]? = some (.incjlt sIdx sLim backPc) →
      matchBaseAdd? a1 b1 t1 = some sAbase →
      matchBaseAdd? a4 b4 t2 = some sBbase →
      matchBaseAdd? a8 b8 t3 = some sObase →
      ((argA = va ∧ argB = vb) ∨ (argA = vb ∧ argB = va)) →
      (let ns := fn.numSlots.toNat; let e := fn.entry.toNat
       let exitLive := liveIn.getD (st + 11) #[]
       let invs : List Slot := [sLim, sAbase, sBbase, sObase]
       let temps : List Slot := [t1, t1', va, t2, t2', vb, sSum, t3, t3']
       (backPc.toNat == e + st) &&
       (sIdx.toNat < ns && sCarry.toNat < ns &&
        invs.all (·.toNat < ns) && temps.all (·.toNat < ns)) &&
       (sIdx != sCarry && slotNotIn sIdx invs && slotNotIn sCarry invs &&
        temps.all (fun t => t != sIdx && t != sCarry && slotNotIn t invs) &&
        t2 != va && t2' != va && vb != va && t3 != sSum && t3' != sSum) &&
       temps.all (fun t => !(exitLive.getD t.toNat false))) = true →
      desc = { sIdx, sLim, sAbase, sAlen? := none, sBbase, sBlen? := none,
               sObase, sCarry, headerOff := st, exitOff := st + 11 } → R) : R := by
  unfold checkLimbAddUncondAt at hchk; obtain ⟨hpreF, h⟩ := km_ite_none hchk
  obtain ⟨hliveSzF, h⟩ := km_ite_none h
  have hst11 : st + 11 < slice.size := la_lt_of_ge_false hpreF
  have hExitSz : (liveIn.getD (st + 11) #[]).size = fn.numSlots.toNat :=
    bne_eq_false_iff_eq.mp hliveSzF
  refine km_bind2 h fun t1 idx0 h0 h => km_bind3 h fun t1' a1 b1 h1 h =>
    km_bind2 h fun va t1'2 h2 h =>
    km_bind2 h fun t2 idx3 h3 h => km_bind3 h fun t2' a4 b4 h4 h => km_bind2 h fun vb t2'5 h5 h =>
    km_bind5 h fun sSum sCarry argA argB cIn h6 h => km_bind2 h fun t3 idx7 h7 h =>
    km_bind3 h fun t3' a8 b8 h8 h => km_bind2 h fun sum9 t3'9 h9 h =>
    km_bind3 h fun sIdx sLim backPc h10 h => km_bind1 h fun sAbase hmA h =>
    km_bind1 h fun sBbase hmB h => km_bind1 h fun sObase hmO h => ?_
  dsimp only at h
  obtain ⟨hcond0, hdEq⟩ := km_ite_some h
  have hC := Bool.and_eq_true .. |>.mp hcond0; have hC1 := Bool.and_eq_true .. |>.mp hC.1
  have hC2 := Bool.and_eq_true .. |>.mp hC1.1; have hC3 := Bool.and_eq_true .. |>.mp hC2.1
  have hC4 := Bool.and_eq_true .. |>.mp hC3.1
  have hIdxs := hC4.2; have hRegs := hC3.2
  let i1 := km_and_eq_true_left hIdxs
  let r5 := km_and_eq_true_left hRegs; let r4 := km_and_eq_true_left r5
  let r3 := km_and_eq_true_left r4; let r2 := km_and_eq_true_left r3
  have hArg : (argA = va ∧ argB = vb) ∨ (argA = vb ∧ argB = va) := by
    have ho := km_and_eq_true_right hRegs
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ho; exact ho
  have hs0 := kmOpt_eq (g := fun p => .shlI p.1 p.2 3 0xffffffffffffffff) (fun h => kmShlI3_eq h) h0
  rw [beq_iff_eq.mp (km_and_eq_true_left i1)] at hs0
  have hs2 := kmOpt_eq (g := fun p => .ld8 p.1 p.2 0xffffffffffffffff) (fun h => kmLd8_64_eq h) h2
  rw [beq_iff_eq.mp (km_and_eq_true_left r2)] at hs2
  have hs3 := kmOpt_eq (g := fun p => .shlI p.1 p.2 3 0xffffffffffffffff) (fun h => kmShlI3_eq h) h3
  rw [km_beq_right i1] at hs3
  have hs5 := kmOpt_eq (g := fun p => .ld8 p.1 p.2 0xffffffffffffffff) (fun h => kmLd8_64_eq h) h5
  rw [km_beq_right r2] at hs5
  have hs6 := kmOpt_eq
    (g := fun p => .addc p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 64 0xffffffffffffffff)
    (fun h => kmAddc64_eq' h) h6
  rw [km_beq_right r5] at hs6
  have hs7 := kmOpt_eq (g := fun p => .shlI p.1 p.2 3 0xffffffffffffffff) (fun h => kmShlI3_eq h) h7
  rw [km_beq_right hIdxs] at hs7
  have hs9 := kmOpt_eq (g := fun p => .st8 p.1 p.2) (fun h => kmSt8_eq h) h9
  rw [km_beq_right r4, km_beq_right r3] at hs9
  have hcond := Bool.and_eq_true .. |>.mpr ⟨Bool.and_eq_true .. |>.mpr
    ⟨Bool.and_eq_true .. |>.mpr ⟨hC4.1, hC2.2⟩, hC1.2⟩, hC.2⟩
  exact k sIdx sLim sAbase sBbase sObase sCarry t1 t1' va t2 t2' vb sSum argA argB t3 t3'
    a1 b1 a4 b4 a8 b8 backPc hst11 hExitSz hs0
    (kmOpt_eq (g := fun p => .addM p.1 p.2.1 p.2.2 0xffffffffffffffff) (fun h => kmAddM64_eq h) h1)
    hs2 hs3
    (kmOpt_eq (g := fun p => .addM p.1 p.2.1 p.2.2 0xffffffffffffffff) (fun h => kmAddM64_eq h) h4)
    hs5 hs6 hs7
    (kmOpt_eq (g := fun p => .addM p.1 p.2.1 p.2.2 0xffffffffffffffff) (fun h => kmAddM64_eq h) h8)
    hs9 (kmOpt_eq (g := fun p => .incjlt p.1 p.2.1 p.2.2) (fun h => kmIncjlt_eq h) h10)
    hmA hmB hmO hArg hcond hdEq.symm

@[expose] public section

@[always_inline] def u4InstrCase {α : Type}
    (fLd8x : Slot → Slot → Slot → UInt64 → UInt64 → Option α)
    (fSt8x : Slot → Slot → Slot → UInt64 → Option α)
    (fAddc : Slot → Slot → Slot → Slot → Slot → UInt8 → UInt64 → Option α)
    (fAddI : Slot → Slot → UInt64 → UInt64 → Option α)
    (fJult : Slot → Slot → UInt32 → Option α) : Option Instr → Option α
  | some (.ld8x d b i disp m) => fLd8x d b i disp m
  | some (.st8x v b i disp) => fSt8x v b i disp
  | some (.addc d0 d1 a b c n m) => fAddc d0 d1 a b c n m
  | some (.addI d a imm m) => fAddI d a imm m
  | some (.jult a b tgt) => fJult a b tgt
  | _ => none

/-- Extract `(d, b, i, disp)` from `some (.ld8x d b i disp 0xffffffffffffffff)`. -/
@[inline] def asLd8xU4? (o : Option Instr) : Option (Slot × Slot × Slot × UInt64) :=
  u4InstrCase
    (fun d b i disp m => if m == 0xffffffffffffffff then some (d, b, i, disp) else none)
    (fun _ _ _ _ => none) (fun _ _ _ _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ => none) o

/-- Extract `(v, b, i, disp)` from `some (.st8x v b i disp)`. -/
@[inline] def asSt8xU4? (o : Option Instr) : Option (Slot × Slot × Slot × UInt64) :=
  u4InstrCase
    (fun _ _ _ _ _ => none) (fun v b i disp => some (v, b, i, disp))
    (fun _ _ _ _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ => none) o

/-- Extract `(d0, d1, a, b, c)` from `some (.addc d0 d1 a b c 64 0xffffffffffffffff)`. -/
@[inline] def asAddc64U4? (o : Option Instr) : Option (Slot × Slot × Slot × Slot × Slot) :=
  u4InstrCase
    (fun _ _ _ _ _ => none) (fun _ _ _ _ => none)
    (fun d0 d1 a b c n m =>
      if n == 64 && m == 0xffffffffffffffff then some (d0, d1, a, b, c) else none)
    (fun _ _ _ _ => none) (fun _ _ _ => none) o

/-- Extract `(d, a)` from `some (.addI d a 4 0xffffffffffffffff)`. -/
@[inline] def asAddI4U4? (o : Option Instr) : Option (Slot × Slot) :=
  u4InstrCase
    (fun _ _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ _ _ _ => none)
    (fun d a imm m => if imm == 4 && m == 0xffffffffffffffff then some (d, a) else none)
    (fun _ _ _ => none) o

/-- Extract `(a, b, tgt)` from `some (.jult a b tgt)`. -/
@[inline] def asJultU4? (o : Option Instr) : Option (Slot × Slot × UInt32) :=
  u4InstrCase
    (fun _ _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ _ _ _ => none)
    (fun _ _ _ _ => none) (fun a b tgt => some (a, b, tgt)) o

end

/-- Matched per-limb temporary slots for one 4-op `ld8x; ld8x; addc; st8x` block inside a
4×-unrolled `mpn_add_n` carry-chain loop. -/
public structure LimbAddU4Step where
  va : Slot
  vb : Slot
  sSum : Slot
  cOut : Slot
  deriving DecidableEq, Repr, BEq, Inhabited

@[expose] public section

/-- Match and validate one 4-op `ld8x; ld8x; addc; st8x` limb at `off` with byte displacement
`disp`, fixed `[sIdx, sLim, sAbase, sBbase, sObase]`, incoming carry slot `cIn`, slot bound `ns`,
and exit liveness `exitLive` (allowing `sCarry` to be written and live at exit). -/
def matchLimbAddU4Step? (slice : Array Instr) (ns : Nat) (exitLive : Array Bool)
    (sIdx sLim sAbase sBbase sObase sCarry cIn : Slot) (off : Nat) (disp : UInt64) :
    Option LimbAddU4Step :=
  match asLd8xU4? slice[off]? with
  | none => none
  | some (va, aBase, idxA, dispA) =>
    match asLd8xU4? slice[off + 1]? with
    | none => none
    | some (vb, bBase, idxB, dispB) =>
      match asAddc64U4? slice[off + 2]? with
      | none => none
      | some (sSum, cOut, argA, argB, cInOp) =>
        match asSt8xU4? slice[off + 3]? with
        | none => none
        | some (sumSt, oBase, idxO, dispO) =>
          let invs : List Slot := [sIdx, sLim, sAbase, sBbase, sObase]
          let wrs : List Slot := [va, vb, sSum, cOut]
          let opsOk :=
            aBase == sAbase && bBase == sBbase && oBase == sObase &&
            idxA == sIdx && idxB == sIdx && idxO == sIdx &&
            dispA == disp && dispB == disp && dispO == disp &&
            cInOp == cIn && sumSt == sSum &&
            ((argA == va && argB == vb) || (argA == vb && argB == va))
          let bdsOk := wrs.all (·.toNat < ns)
          let disjOk :=
            wrs.all (fun t => slotNotIn t invs) &&
            va != cIn && vb != va && vb != cIn && sSum != cOut
          let deadOk :=
            wrs.all (fun t => t == sCarry || !(exitLive.getD t.toNat false))
          if opsOk && bdsOk && disjOk && deadOk then
            some { va := va, vb := vb, sSum := sSum, cOut := cOut }
          else none

/-- Recognize the 18-op rotated 4×-unrolled `ld8x`/`st8x` `mpn_add_n` carry-chain loop at `st`:
4 back-to-back `(ld8x a; ld8x b; addc; st8x out)` blocks at displacements `0, 8, 16, 24`
followed by `addI idx idx 4; jult idx lim -> st`. Encodes `unroll4` mode via
`sAlen? = some sLim, sBlen? = none` for lossless `.p64` side-table serialization. -/
def checkLimbAddUnroll4At (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option LimbAddDesc :=
  let ns := fn.numSlots.toNat
  let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 18 ≥ slice.size then none
  else
    let exitOff := st + 18
    let exitLive := liveIn.getD exitOff #[]
    if exitLive.size != ns then none
    else
      match asLd8xU4? slice[st]? with
      | none => none
      | some (_, sAbase, sIdx, _) =>
        match asLd8xU4? slice[st + 1]? with
        | none => none
        | some (_, sBbase, _, _) =>
          match asAddc64U4? slice[st + 2]? with
          | none => none
          | some (_, _, _, _, sCarry) =>
            match asSt8xU4? slice[st + 3]? with
            | none => none
            | some (_, sObase, _, _) =>
              match asAddI4U4? slice[st + 16]? with
              | none => none
              | some (idxAddDst, idxAddSrc) =>
                match asJultU4? slice[st + 17]? with
                | none => none
                | some (idxCmp, sLim, backPc) =>
                  let baseInvs : List Slot := [sLim, sAbase, sBbase, sObase]
                  let invs : List Slot := sIdx :: baseInvs
                  let hdrOk :=
                    idxAddDst == sIdx && idxAddSrc == sIdx && idxCmp == sIdx &&
                    backPc.toNat == e + st &&
                    sIdx != sCarry && slotNotIn sIdx baseInvs && slotNotIn sCarry invs &&
                    sCarry.toNat < ns && invs.all (·.toNat < ns)
                  if !hdrOk then none
                  else
                    match matchLimbAddU4Step? slice ns exitLive sIdx sLim sAbase sBbase sObase
                            sCarry sCarry st 0 with
                    | none => none
                    | some l0 =>
                      match matchLimbAddU4Step? slice ns exitLive sIdx sLim sAbase sBbase sObase
                              sCarry l0.cOut (st + 4) 8 with
                      | none => none
                      | some l1 =>
                        match matchLimbAddU4Step? slice ns exitLive sIdx sLim sAbase sBbase sObase
                                sCarry l1.cOut (st + 8) 16 with
                        | none => none
                        | some l2 =>
                          match matchLimbAddU4Step? slice ns exitLive sIdx sLim sAbase sBbase sObase
                                  sCarry l2.cOut (st + 12) 24 with
                          | none => none
                          | some l3 =>
                            if l3.cOut == sCarry then
                              some {
                                sIdx := sIdx, sLim := sLim,
                                sAbase := sAbase, sAlen? := some sLim,
                                sBbase := sBbase, sBlen? := none,
                                sObase := sObase, sCarry := sCarry,
                                headerOff := st, exitOff := exitOff
                              }
                            else none

/-- Unified decidable recognizer for `mpn_add_n` carry-chain loops at offset `st`. -/
def checkLimbAddAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option LimbAddDesc :=
  match checkLimbAddCondAt fn slice liveIn st with
  | some d => some d
  | none =>
    match checkLimbAddUncondAt fn slice liveIn st with
    | some d => some d
    | none => checkLimbAddUnroll4At fn slice liveIn st

end

public section

/-- Fast linear filter checking whether an instruction is a 64-bit `addc`. -/
@[inline] def isAddc64Instr : Instr → Bool
  | .addc _ _ _ _ _ 64 0xffffffffffffffff => true
  | _ => false

/-- Optional CFG isolation check: no instruction outside `[st, exitOff)` targets an interior
offset strictly inside `(st, exitOff)`. -/
def checkLimbAddRegionIsolated (fn : FnInfo) (slice : Array Instr)
    (desc : LimbAddDesc) : Bool :=
  allBelow slice.size fun k =>
    if desc.headerOff ≤ k && k < desc.exitOff then true
    else
      match instrTgt? (slice.getD k .trap) with
      | none => true
      | some tgt =>
        if fn.entry.toNat ≤ tgt.toNat then
          let off := tgt.toNat - fn.entry.toNat
          !(desc.headerOff < off && off < desc.exitOff)
        else true

/-- Discover and validate all `mpn_add_n` carry-chain kernels in function `fn`. -/
private def recognizeFnLimbAdd (P : Prog) (fn : FnInfo) : Array LimbAddDesc :=
  let slice := extractSlice P.code fn
  if !slice.any isAddc64Instr then #[]
  else
    let liveIn := computeLiveHints P.fns fn slice
    if !checkFnLive P.fns fn slice liveIn then #[]
    else
      Id.run do
        let mut acc : Array LimbAddDesc := #[]
        for st in [:slice.size] do
          match checkLimbAddAt fn slice liveIn st with
          | none => pure ()
          | some desc => acc := acc.push desc
        return acc

/-- Discover and validate all `mpn_add_n` carry-chain kernels across program `P`. -/
def recognizeProgLimbAdd (P : Prog) : Array (Nat × LimbAddDesc) :=
  Id.run do
    let mut acc : Array (Nat × LimbAddDesc) := #[]
    for fnIdx in [:P.fns.size] do
      let fn := P.fns[fnIdx]!
      let ks := recognizeFnLimbAdd P fn
      for d in ks do
        acc := acc.push (fnIdx, d)
    return acc

end

public section

/-! ## Zero-Allocation CPS Flat-Frame Executor for `AddMulDesc` (`subop = 9`) -/

/-- Local `@[noinline]` 64x64->high-64 product (`= addMulHi64 = mulHi64`) keeping `Pack64StdKernel`
self-contained inside `PACK64_VM_CLOSURE_MODULES` while letting `clang -O3 -flto=thin` lower
`(bv * mul, addMulHi64Fast bv mul)` directly to a single hardware `mulq` / `mul+umulh`. -/
@[noinline] private def addMulHi64Fast (a b : UInt64) : UInt64 :=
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

@[always_inline] private def addMulSlotOkFast (hi : @& ByteArray) (hhi : hi.size < USize.size)
    (s : Slot) : Bool :=
  let _ := hhi
  s.toUSize * 8 + 7 < hi.usize

@[always_inline] private def checkAddMulBoundsUFast (unroll4 : Bool) (sz : USize)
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

@[always_inline] private def finishAddMulHiFast (hi : ByteArray) (sCarry sZero : Slot)
    (hasZeroInit : Bool) (carry : UInt64) (okCarry : Frame.SlotOk hi sCarry)
    (okZero : Frame.SlotOk hi sZero) (hhi : hi.size < USize.size) : ByteArray :=
  let hi1 := Frame.set hi sCarry carry okCarry hhi
  if hasZeroInit then
    have hsz1 : hi1.size < USize.size :=
      (Frame.set_size hi sCarry carry okCarry hhi).symm ▸ hhi
    Frame.set hi1 sZero 0 (frameSet_slotOk okZero) hsz1
  else
    hi1

private theorem am_cnt_pos {cnt : USize} (h0 : ¬ (cnt == 0) = true) : 1 ≤ cnt.toNat :=
  Nat.pos_of_ne_zero fun hz => h0 (beq_iff_eq.mpr (USize.toNat.inj hz))

private theorem am_head_lt {off cnt : USize} {sz : Nat}
    (hpos : 1 ≤ cnt.toNat) (hfit : off.toNat + cnt.toNat * 8 ≤ sz) : off.toNat + 7 < sz := by
  have h8 : 8 ≤ cnt.toNat * 8 := Nat.le_mul_of_pos_left 8 hpos
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _)
    (Nat.le_trans (Nat.add_le_add_left h8 _) hfit)

private theorem am_next_fit {off cnt : USize} {sz sz' : Nat}
    (hpos : 1 ≤ cnt.toNat) (hsz : sz < USize.size) (hfit : off.toNat + cnt.toNat * 8 ≤ sz)
    (heq : sz' = sz) : (off + 8).toNat + (cnt - 1).toNat * 8 ≤ sz' := by
  have hrem : 8 + (cnt.toNat - 1) * 8 = cnt.toNat * 8 := by
    rw [Nat.add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
  rw [heq, usize_add8_toNat hpos hsz hfit, usize_sub1_toNat hpos, Nat.add_assoc, hrem]
  exact hfit

private theorem am_cnt_dec {cnt : USize} (h0 : ¬ (cnt == 0) = true) :
    (cnt - 1).toNat < cnt.toNat := by
  have hpos := am_cnt_pos h0
  rw [usize_sub1_toNat hpos]
  exact Nat.sub_lt hpos (by decide)

private def Mul1LoopInv (P : UInt64 → ByteArray → Prop) (mul : UInt64)
    (bOff oOff cnt : USize) (carry : UInt64) (mem : ByteArray) : Prop :=
  ∃ (hsz : mem.size < USize.size) (hfitB : bOff.toNat + cnt.toNat * 8 ≤ mem.size)
    (hfitO : oOff.toNat + cnt.toNat * 8 ≤ mem.size),
    ∀ carryF mem',
      (∀ hi sCarry sZero hasZeroInit okCarry okZero hhi,
        mul1Core hi sCarry sZero hasZeroInit okCarry okZero hhi
          bOff oOff cnt mul carry mem hsz hfitB hfitO =
          some (finishAddMulHi hi sCarry sZero hasZeroInit carryF okCarry okZero hhi, mem')) →
      P carryF mem'

private def AddMul1LoopInv (P : UInt64 → ByteArray → Prop) (mul : UInt64)
    (bOff oOff cnt : USize) (carry : UInt64) (mem : ByteArray) : Prop :=
  ∃ (hsz : mem.size < USize.size) (hfitB : bOff.toNat + cnt.toNat * 8 ≤ mem.size)
    (hfitO : oOff.toNat + cnt.toNat * 8 ≤ mem.size),
    ∀ carryF mem',
      (∀ hi sCarry sZero hasZeroInit okCarry okZero hhi,
        addMul1Core hi sCarry sZero hasZeroInit okCarry okZero hhi
          bOff oOff cnt mul carry mem hsz hfitB hfitO =
          some (finishAddMulHi hi sCarry sZero hasZeroInit carryF okCarry okZero hhi, mem')) →
      P carryF mem'

private theorem mul1Inv_base {P : UInt64 → ByteArray → Prop} {mul carry : UInt64}
    {bOff oOff cnt : USize} {mem : ByteArray} (h0 : (cnt == 0) = true)
    (hinv : Mul1LoopInv P mul bOff oOff cnt carry mem) : P carry mem := by
  obtain ⟨_, _, _, hi⟩ := hinv
  exact hi carry mem fun hi sCarry sZero hasZeroInit okCarry okZero hhi => by
    rw [mul1Core, dite_eq_left h0]

private theorem mul1Inv_step {P : UInt64 → ByteArray → Prop} {mul carry : UInt64}
    {bOff oOff cnt : USize} {mem : ByteArray} (h0 : ¬ (cnt == 0) = true)
    (hinv : Mul1LoopInv P mul bOff oOff cnt carry mem) :
    let hpos := am_cnt_pos h0
    let hsz : mem.size < USize.size := hinv.1
    let bv := ld8 mem bOff (am_head_lt hpos hinv.2.1) hsz
    let lo := bv * mul
    let hiW := addMulHi64Fast bv mul
    let s0 := lo + carry
    let c0 : UInt64 := if s0 < lo then 1 else 0
    let carry' := hiW + c0
    let mem' := st8 mem oOff s0 (am_head_lt hpos hinv.2.2.1) hsz
    Mul1LoopInv P mul (bOff + 8) (oOff + 8) (cnt - 1) carry' mem' := by
  dsimp only
  obtain ⟨hsz, hfitB, hfitO, hi⟩ := hinv
  have hpos := am_cnt_pos h0
  have hmem' : (st8 mem oOff (ld8 mem bOff (am_head_lt hpos hfitB) hsz * mul + carry)
      (am_head_lt hpos hfitO) hsz).size = mem.size :=
    st8_size_eq mem oOff _ (am_head_lt hpos hfitO) hsz
  refine ⟨hmem'.symm ▸ hsz, am_next_fit hpos hsz hfitB hmem', am_next_fit hpos hsz hfitO hmem', ?_⟩
  intro carryF memF hrec
  exact hi carryF memF fun hi sCarry sZero hasZeroInit okCarry okZero hhi => by
    rw [mul1Core, dite_eq_right h0]
    exact hrec hi sCarry sZero hasZeroInit okCarry okZero hhi

private theorem addMul1Inv_base {P : UInt64 → ByteArray → Prop} {mul carry : UInt64}
    {bOff oOff cnt : USize} {mem : ByteArray} (h0 : (cnt == 0) = true)
    (hinv : AddMul1LoopInv P mul bOff oOff cnt carry mem) : P carry mem := by
  obtain ⟨_, _, _, hi⟩ := hinv
  exact hi carry mem fun hi sCarry sZero hasZeroInit okCarry okZero hhi => by
    rw [addMul1Core, dite_eq_left h0]

private theorem addMul1Inv_step {P : UInt64 → ByteArray → Prop} {mul carry : UInt64}
    {bOff oOff cnt : USize} {mem : ByteArray} (h0 : ¬ (cnt == 0) = true)
    (hinv : AddMul1LoopInv P mul bOff oOff cnt carry mem) :
    let hpos := am_cnt_pos h0
    let hsz : mem.size < USize.size := hinv.1
    let bv := ld8 mem bOff (am_head_lt hpos hinv.2.1) hsz
    let ov := ld8 mem oOff (am_head_lt hpos hinv.2.2.1) hsz
    let lo := bv * mul
    let hiW := addMulHi64Fast bv mul
    let loA := lo + carry
    let cA : UInt64 := if loA < lo then 1 else 0
    let sum := ov + loA
    let cB : UInt64 := if sum < ov then 1 else 0
    let carry' := hiW + cA + cB
    let mem' := st8 mem oOff sum (am_head_lt hpos hinv.2.2.1) hsz
    AddMul1LoopInv P mul (bOff + 8) (oOff + 8) (cnt - 1) carry' mem' := by
  dsimp only
  obtain ⟨hsz, hfitB, hfitO, hi⟩ := hinv
  have hpos := am_cnt_pos h0
  have hmem' : (st8 mem oOff (ld8 mem oOff (am_head_lt hpos hfitO) hsz +
      (ld8 mem bOff (am_head_lt hpos hfitB) hsz * mul + carry))
      (am_head_lt hpos hfitO) hsz).size = mem.size :=
    st8_size_eq mem oOff _ (am_head_lt hpos hfitO) hsz
  refine ⟨hmem'.symm ▸ hsz, am_next_fit hpos hsz hfitB hmem', am_next_fit hpos hsz hfitO hmem', ?_⟩
  intro carryF memF hrec
  exact hi carryF memF fun hi sCarry sZero hasZeroInit okCarry okZero hhi => by
    rw [addMul1Core, dite_eq_right h0]
    exact hrec hi sCarry sZero hasZeroInit okCarry okZero hhi

/-- Zero-allocation, zero-closure, zero-bounds-check tail-recursive CPS `mul_1` loop (`0` `Option`/
`Prod`/`lam` allocations, `0` `lean_inc_ref(v_mem)`, `0` boxed `Nat`). -/
@[specialize] private def mul1LoopCPS {α : Type}
    (P : UInt64 → ByteArray → Prop)
    (k : (carryF : UInt64) → (mem' : ByteArray) → P carryF mem' → α)
    (mul : UInt64) (bOff oOff cnt : USize) (carry : UInt64) (mem : ByteArray)
    (hinv : Mul1LoopInv P mul bOff oOff cnt carry mem) : α :=
  if h0 : cnt == 0 then
    k carry mem (mul1Inv_base h0 hinv)
  else
    let bv := ld8 mem bOff (am_head_lt (am_cnt_pos h0) hinv.2.1) hinv.1
    let lo := bv * mul
    let hiW := addMulHi64Fast bv mul
    let s0 := lo + carry
    let c0 : UInt64 := if s0 < lo then 1 else 0
    let carry' := hiW + c0
    let mem' := st8 mem oOff s0 (am_head_lt (am_cnt_pos h0) hinv.2.2.1) hinv.1
    mul1LoopCPS P k mul (bOff + 8) (oOff + 8) (cnt - 1) carry' mem' (mul1Inv_step h0 hinv)
termination_by cnt.toNat
decreasing_by exact am_cnt_dec h0

/-- Zero-allocation, zero-closure, zero-bounds-check tail-recursive CPS `addmul_1` loop (`0`
`Option`/`Prod`/`lam` allocations, `0` `lean_inc_ref(v_mem)`, `0` boxed `Nat`). -/
@[specialize] private def addMul1LoopCPS {α : Type}
    (P : UInt64 → ByteArray → Prop)
    (k : (carryF : UInt64) → (mem' : ByteArray) → P carryF mem' → α)
    (mul : UInt64) (bOff oOff cnt : USize) (carry : UInt64) (mem : ByteArray)
    (hinv : AddMul1LoopInv P mul bOff oOff cnt carry mem) : α :=
  if h0 : cnt == 0 then
    k carry mem (addMul1Inv_base h0 hinv)
  else
    let bv := ld8 mem bOff (am_head_lt (am_cnt_pos h0) hinv.2.1) hinv.1
    let ov := ld8 mem oOff (am_head_lt (am_cnt_pos h0) hinv.2.2.1) hinv.1
    let lo := bv * mul
    let hiW := addMulHi64Fast bv mul
    let loA := lo + carry
    let cA : UInt64 := if loA < lo then 1 else 0
    let sum := ov + loA
    let cB : UInt64 := if sum < ov then 1 else 0
    let carry' := hiW + cA + cB
    let mem' := st8 mem oOff sum (am_head_lt (am_cnt_pos h0) hinv.2.2.1) hinv.1
    addMul1LoopCPS P k mul (bOff + 8) (oOff + 8) (cnt - 1) carry' mem' (addMul1Inv_step h0 hinv)
termination_by cnt.toNat
decreasing_by exact am_cnt_dec h0

private theorem dite_slotOk_pos {hi : ByteArray} {hhi : hi.size < USize.size} {s : Slot}
    {α : Type} {t : slotOkFast hi hhi s = true → α} {e : ¬ slotOkFast hi hhi s = true → α}
    (h : addMulSlotOkFast hi hhi s = true) :
    dite (slotOkFast hi hhi s = true) t e = t (show slotOkFast hi hhi s = true from h) :=
  dite_eq_left (c := slotOkFast hi hhi s = true) (show slotOkFast hi hhi s = true from h)

private theorem dite_slotOk_neg {hi : ByteArray} {hhi : hi.size < USize.size} {s : Slot}
    {α : Type} {t : slotOkFast hi hhi s = true → α} {e : ¬ slotOkFast hi hhi s = true → α}
    (h : ¬ addMulSlotOkFast hi hhi s = true) :
    dite (slotOkFast hi hhi s = true) t e = e (show ¬ slotOkFast hi hhi s = true from h) :=
  dite_eq_right (c := slotOkFast hi hhi s = true) (show ¬ slotOkFast hi hhi s = true from h)

private theorem dite_addMulBounds_pos {u4 : Bool} {sz : USize} {idx0 lim bPtr oPtr : UInt64}
    {α : Type} {t : checkAddMulBoundsU u4 sz idx0 lim bPtr oPtr = true → α}
    {e : ¬ checkAddMulBoundsU u4 sz idx0 lim bPtr oPtr = true → α}
    (h : checkAddMulBoundsUFast u4 sz idx0 lim bPtr oPtr = true) :
    dite (checkAddMulBoundsU u4 sz idx0 lim bPtr oPtr = true) t e =
      t (show checkAddMulBoundsU u4 sz idx0 lim bPtr oPtr = true from h) :=
  dite_eq_left (c := checkAddMulBoundsU u4 sz idx0 lim bPtr oPtr = true)
    (show checkAddMulBoundsU u4 sz idx0 lim bPtr oPtr = true from h)

private theorem dite_addMulBounds_neg {u4 : Bool} {sz : USize} {idx0 lim bPtr oPtr : UInt64}
    {α : Type} {t : checkAddMulBoundsU u4 sz idx0 lim bPtr oPtr = true → α}
    {e : ¬ checkAddMulBoundsU u4 sz idx0 lim bPtr oPtr = true → α}
    (h : ¬ checkAddMulBoundsUFast u4 sz idx0 lim bPtr oPtr = true) :
    dite (checkAddMulBoundsU u4 sz idx0 lim bPtr oPtr = true) t e =
      e (show ¬ checkAddMulBoundsU u4 sz idx0 lim bPtr oPtr = true from h) :=
  dite_eq_right (c := checkAddMulBoundsU u4 sz idx0 lim bPtr oPtr = true)
    (show ¬ checkAddMulBoundsU u4 sz idx0 lim bPtr oPtr = true from h)

private theorem execAddMulHi_unfold_slots {desc : AddMulDesc} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} (hmem : mem.size < USize.size)
    (hIdx : addMulSlotOkFast hi hhi desc.sIdx = true)
    (hLim : addMulSlotOkFast hi hhi desc.sLim = true)
    (hB : addMulSlotOkFast hi hhi desc.sB = true)
    (hO : addMulSlotOkFast hi hhi desc.sO = true)
    (hMul : addMulSlotOkFast hi hhi desc.sMul = true)
    (hCarry : addMulSlotOkFast hi hhi desc.sCarry = true)
    (hZero : addMulSlotOkFast hi hhi desc.sZero = true) :
    execAddMulHi desc hi mem hhi =
      let okIdx := slotOkFast_sound (hhi := hhi) hIdx
      let okLim := slotOkFast_sound (hhi := hhi) hLim
      let okB := slotOkFast_sound (hhi := hhi) hB
      let okO := slotOkFast_sound (hhi := hhi) hO
      let okMul := slotOkFast_sound (hhi := hhi) hMul
      let okCarry := slotOkFast_sound (hhi := hhi) hCarry
      let okZero := slotOkFast_sound (hhi := hhi) hZero
      let idx0 := Frame.get hi desc.sIdx okIdx hhi
      let lim := Frame.get hi desc.sLim okLim hhi
      let bPtr := Frame.get hi desc.sB okB hhi
      let oPtr := Frame.get hi desc.sO okO hhi
      let mul := Frame.get hi desc.sMul okMul hhi
      let carry0 := Frame.get hi desc.sCarry okCarry hhi
      let zeroOk := desc.hasZeroInit || (Frame.get hi desc.sZero okZero hhi == 0)
      if !zeroOk then none
      else if hbd : checkAddMulBoundsU desc.unroll4 mem.usize idx0 lim bPtr oPtr then
        let hspec := checkAddMulBoundsU_spec hmem hbd
        let cnt := (lim - idx0).toUSize
        let idxBytes := (idx0 <<< 3).toUSize
        let bOff := bPtr.toUSize + idxBytes
        let oOff := oPtr.toUSize + idxBytes
        let hi1 := Frame.set hi desc.sIdx lim okIdx hhi
        have hsz1 : hi1.size < USize.size :=
          (Frame.set_size hi desc.sIdx lim okIdx hhi).symm ▸ hhi
        have okCarry1 : Frame.SlotOk hi1 desc.sCarry := frameSet_slotOk okCarry
        have okZero1 : Frame.SlotOk hi1 desc.sZero := frameSet_slotOk okZero
        if desc.isAddMul then
          addMul1Core hi1 desc.sCarry desc.sZero desc.hasZeroInit okCarry1 okZero1 hsz1
            bOff oOff cnt mul carry0 mem hmem hspec.b_fit hspec.o_fit
        else
          mul1Core hi1 desc.sCarry desc.sZero desc.hasZeroInit okCarry1 okZero1 hsz1
            bOff oOff cnt mul carry0 mem hmem hspec.b_fit hspec.o_fit
      else none := by
  unfold execAddMulHi execAddMulHiWithMem
  rw [dite_eq_left hmem, dite_slotOk_pos hIdx, dite_slotOk_pos hLim, dite_slotOk_pos hB,
    dite_slotOk_pos hO, dite_slotOk_pos hMul, dite_slotOk_pos hCarry, dite_slotOk_pos hZero]

private theorem execAddMulHi_of_addMul {desc : AddMulDesc} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} (hmem : mem.size < USize.size)
    (hIdx : addMulSlotOkFast hi hhi desc.sIdx = true)
    (hLim : addMulSlotOkFast hi hhi desc.sLim = true)
    (hB : addMulSlotOkFast hi hhi desc.sB = true)
    (hO : addMulSlotOkFast hi hhi desc.sO = true)
    (hMul : addMulSlotOkFast hi hhi desc.sMul = true)
    (hCarry : addMulSlotOkFast hi hhi desc.sCarry = true)
    (hZero : addMulSlotOkFast hi hhi desc.sZero = true)
    (hzOk : ¬ (!(desc.hasZeroInit ||
      (Frame.get hi desc.sZero (slotOkFast_sound (hhi := hhi) hZero) hhi == 0))) = true)
    (hbd : checkAddMulBoundsUFast desc.unroll4 mem.usize
      (Frame.get hi desc.sIdx (slotOkFast_sound (hhi := hhi) hIdx) hhi)
      (Frame.get hi desc.sLim (slotOkFast_sound (hhi := hhi) hLim) hhi)
      (Frame.get hi desc.sB (slotOkFast_sound (hhi := hhi) hB) hhi)
      (Frame.get hi desc.sO (slotOkFast_sound (hhi := hhi) hO) hhi) = true)
    (hAdd : desc.isAddMul = true) :
    let okIdx := slotOkFast_sound (hhi := hhi) hIdx
    let okLim := slotOkFast_sound (hhi := hhi) hLim
    let okB := slotOkFast_sound (hhi := hhi) hB
    let okO := slotOkFast_sound (hhi := hhi) hO
    let okMul := slotOkFast_sound (hhi := hhi) hMul
    let okCarry := slotOkFast_sound (hhi := hhi) hCarry
    let okZero := slotOkFast_sound (hhi := hhi) hZero
    let idx0 := Frame.get hi desc.sIdx okIdx hhi
    let lim := Frame.get hi desc.sLim okLim hhi
    let bPtr := Frame.get hi desc.sB okB hhi
    let oPtr := Frame.get hi desc.sO okO hhi
    let mul := Frame.get hi desc.sMul okMul hhi
    let carry0 := Frame.get hi desc.sCarry okCarry hhi
    let cnt := (lim - idx0).toUSize
    let idxBytes := (idx0 <<< 3).toUSize
    let hi1 := Frame.set hi desc.sIdx lim okIdx hhi
    have hsz1 : hi1.size < USize.size := (Frame.set_size hi desc.sIdx lim okIdx hhi).symm ▸ hhi
    have okCarry1 : Frame.SlotOk hi1 desc.sCarry := frameSet_slotOk okCarry
    have okZero1 : Frame.SlotOk hi1 desc.sZero := frameSet_slotOk okZero
    AddMul1LoopInv (fun carryF mem' =>
      execAddMulHi desc hi mem hhi =
        some (finishAddMulHiFast hi1 desc.sCarry desc.sZero desc.hasZeroInit carryF
          okCarry1 okZero1 hsz1, mem'))
      mul (bPtr.toUSize + idxBytes) (oPtr.toUSize + idxBytes) cnt carry0 mem := by
  have hspec := checkAddMulBoundsU_spec hmem hbd
  refine ⟨hmem, hspec.b_fit, hspec.o_fit, fun carryF mem' hcore => ?_⟩
  rw [execAddMulHi_unfold_slots hmem hIdx hLim hB hO hMul hCarry hZero]
  dsimp only
  rw [ite_eq_right hzOk, dite_addMulBounds_pos hbd, ite_eq_left hAdd]
  exact hcore _ desc.sCarry desc.sZero desc.hasZeroInit _ _ _

private theorem execAddMulHi_of_mul {desc : AddMulDesc} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} (hmem : mem.size < USize.size)
    (hIdx : addMulSlotOkFast hi hhi desc.sIdx = true)
    (hLim : addMulSlotOkFast hi hhi desc.sLim = true)
    (hB : addMulSlotOkFast hi hhi desc.sB = true)
    (hO : addMulSlotOkFast hi hhi desc.sO = true)
    (hMul : addMulSlotOkFast hi hhi desc.sMul = true)
    (hCarry : addMulSlotOkFast hi hhi desc.sCarry = true)
    (hZero : addMulSlotOkFast hi hhi desc.sZero = true)
    (hzOk : ¬ (!(desc.hasZeroInit ||
      (Frame.get hi desc.sZero (slotOkFast_sound (hhi := hhi) hZero) hhi == 0))) = true)
    (hbd : checkAddMulBoundsUFast desc.unroll4 mem.usize
      (Frame.get hi desc.sIdx (slotOkFast_sound (hhi := hhi) hIdx) hhi)
      (Frame.get hi desc.sLim (slotOkFast_sound (hhi := hhi) hLim) hhi)
      (Frame.get hi desc.sB (slotOkFast_sound (hhi := hhi) hB) hhi)
      (Frame.get hi desc.sO (slotOkFast_sound (hhi := hhi) hO) hhi) = true)
    (hAdd : ¬ desc.isAddMul = true) :
    let okIdx := slotOkFast_sound (hhi := hhi) hIdx
    let okLim := slotOkFast_sound (hhi := hhi) hLim
    let okB := slotOkFast_sound (hhi := hhi) hB
    let okO := slotOkFast_sound (hhi := hhi) hO
    let okMul := slotOkFast_sound (hhi := hhi) hMul
    let okCarry := slotOkFast_sound (hhi := hhi) hCarry
    let okZero := slotOkFast_sound (hhi := hhi) hZero
    let idx0 := Frame.get hi desc.sIdx okIdx hhi
    let lim := Frame.get hi desc.sLim okLim hhi
    let bPtr := Frame.get hi desc.sB okB hhi
    let oPtr := Frame.get hi desc.sO okO hhi
    let mul := Frame.get hi desc.sMul okMul hhi
    let carry0 := Frame.get hi desc.sCarry okCarry hhi
    let cnt := (lim - idx0).toUSize
    let idxBytes := (idx0 <<< 3).toUSize
    let hi1 := Frame.set hi desc.sIdx lim okIdx hhi
    have hsz1 : hi1.size < USize.size := (Frame.set_size hi desc.sIdx lim okIdx hhi).symm ▸ hhi
    have okCarry1 : Frame.SlotOk hi1 desc.sCarry := frameSet_slotOk okCarry
    have okZero1 : Frame.SlotOk hi1 desc.sZero := frameSet_slotOk okZero
    Mul1LoopInv (fun carryF mem' =>
      execAddMulHi desc hi mem hhi =
        some (finishAddMulHiFast hi1 desc.sCarry desc.sZero desc.hasZeroInit carryF
          okCarry1 okZero1 hsz1, mem'))
      mul (bPtr.toUSize + idxBytes) (oPtr.toUSize + idxBytes) cnt carry0 mem := by
  have hspec := checkAddMulBoundsU_spec hmem hbd
  refine ⟨hmem, hspec.b_fit, hspec.o_fit, fun carryF mem' hcore => ?_⟩
  rw [execAddMulHi_unfold_slots hmem hIdx hLim hB hO hMul hCarry hZero]
  dsimp only
  rw [ite_eq_right hzOk, dite_addMulBounds_pos hbd, ite_eq_right hAdd]
  exact hcore _ desc.sCarry desc.sZero desc.hasZeroInit _ _ _

/-- Zero-allocation CPS flat-frame executor for `AddMulDesc` (`subop = 9`), matching `execAddMulHi`
bit-for-bit with zero `Option`/`Prod`/`BankOut` allocations and zero `lean_inc_ref(v_mem)`. -/
@[always_inline] def execAddMulHiCPS {α : Type} (desc : @& AddMulDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (hi' mem' : ByteArray) → execAddMulHi desc hi mem hhi = some (hi', mem') → α)
    (kFail : (hi' mem' : ByteArray) → hi' = hi → mem' = mem →
      execAddMulHi desc hi mem hhi = none → α) : α :=
  if hmem : mem.size < USize.size then
    if hIdx : addMulSlotOkFast hi hhi desc.sIdx then
    if hLim : addMulSlotOkFast hi hhi desc.sLim then
    if hB : addMulSlotOkFast hi hhi desc.sB then
    if hO : addMulSlotOkFast hi hhi desc.sO then
    if hMul : addMulSlotOkFast hi hhi desc.sMul then
    if hCarry : addMulSlotOkFast hi hhi desc.sCarry then
    if hZero : addMulSlotOkFast hi hhi desc.sZero then
      let okIdx := slotOkFast_sound (hhi := hhi) hIdx
      let okLim := slotOkFast_sound (hhi := hhi) hLim
      let okB := slotOkFast_sound (hhi := hhi) hB
      let okO := slotOkFast_sound (hhi := hhi) hO
      let okMul := slotOkFast_sound (hhi := hhi) hMul
      let okCarry := slotOkFast_sound (hhi := hhi) hCarry
      let okZero := slotOkFast_sound (hhi := hhi) hZero
      let idx0 := Frame.get hi desc.sIdx okIdx hhi
      let lim := Frame.get hi desc.sLim okLim hhi
      let bPtr := Frame.get hi desc.sB okB hhi
      let oPtr := Frame.get hi desc.sO okO hhi
      let mul := Frame.get hi desc.sMul okMul hhi
      let carry0 := Frame.get hi desc.sCarry okCarry hhi
      let zeroOk := desc.hasZeroInit || (Frame.get hi desc.sZero okZero hhi == 0)
      if hzOk : !zeroOk then
        kFail hi mem rfl rfl (by
          rw [execAddMulHi_unfold_slots hmem hIdx hLim hB hO hMul hCarry hZero]
          exact ite_eq_left hzOk)
      else if hbd : checkAddMulBoundsUFast desc.unroll4 mem.usize idx0 lim bPtr oPtr then
        let cnt := (lim - idx0).toUSize
        let idxBytes := (idx0 <<< 3).toUSize
        let bOff := bPtr.toUSize + idxBytes
        let oOff := oPtr.toUSize + idxBytes
        let hi1 := Frame.set hi desc.sIdx lim okIdx hhi
        have hsz1 : hi1.size < USize.size :=
          (Frame.set_size hi desc.sIdx lim okIdx hhi).symm ▸ hhi
        have okCarry1 : Frame.SlotOk hi1 desc.sCarry := frameSet_slotOk okCarry
        have okZero1 : Frame.SlotOk hi1 desc.sZero := frameSet_slotOk okZero
        let P (carryF : UInt64) (mem' : ByteArray) : Prop :=
          execAddMulHi desc hi mem hhi =
            some (finishAddMulHiFast hi1 desc.sCarry desc.sZero desc.hasZeroInit carryF
              okCarry1 okZero1 hsz1, mem')
        let kFinish (carryF : UInt64) (mem' : ByteArray) (hP : P carryF mem') : α :=
          let hi' := finishAddMulHiFast hi1 desc.sCarry desc.sZero desc.hasZeroInit carryF
            okCarry1 okZero1 hsz1
          kOk hi' mem' hP
        if hAdd : desc.isAddMul then
          addMul1LoopCPS P kFinish mul bOff oOff cnt carry0 mem
            (execAddMulHi_of_addMul hmem hIdx hLim hB hO hMul hCarry hZero hzOk hbd hAdd)
        else
          mul1LoopCPS P kFinish mul bOff oOff cnt carry0 mem
            (execAddMulHi_of_mul hmem hIdx hLim hB hO hMul hCarry hZero hzOk hbd hAdd)
      else
        kFail hi mem rfl rfl (by
          rw [execAddMulHi_unfold_slots hmem hIdx hLim hB hO hMul hCarry hZero]
          dsimp only; rw [ite_eq_right hzOk, dite_addMulBounds_neg hbd])
    else kFail hi mem rfl rfl (by
      unfold execAddMulHi execAddMulHiWithMem
      rw [dite_eq_left hmem, dite_slotOk_pos hIdx, dite_slotOk_pos hLim, dite_slotOk_pos hB,
        dite_slotOk_pos hO, dite_slotOk_pos hMul, dite_slotOk_pos hCarry, dite_slotOk_neg hZero])
    else kFail hi mem rfl rfl (by
      unfold execAddMulHi execAddMulHiWithMem
      rw [dite_eq_left hmem, dite_slotOk_pos hIdx, dite_slotOk_pos hLim, dite_slotOk_pos hB,
        dite_slotOk_pos hO, dite_slotOk_pos hMul, dite_slotOk_neg hCarry])
    else kFail hi mem rfl rfl (by
      unfold execAddMulHi execAddMulHiWithMem
      rw [dite_eq_left hmem, dite_slotOk_pos hIdx, dite_slotOk_pos hLim, dite_slotOk_pos hB,
        dite_slotOk_pos hO, dite_slotOk_neg hMul])
    else kFail hi mem rfl rfl (by
      unfold execAddMulHi execAddMulHiWithMem
      rw [dite_eq_left hmem, dite_slotOk_pos hIdx, dite_slotOk_pos hLim, dite_slotOk_pos hB,
        dite_slotOk_neg hO])
    else kFail hi mem rfl rfl (by
      unfold execAddMulHi execAddMulHiWithMem
      rw [dite_eq_left hmem, dite_slotOk_pos hIdx, dite_slotOk_pos hLim, dite_slotOk_neg hB])
    else kFail hi mem rfl rfl (by
      unfold execAddMulHi execAddMulHiWithMem
      rw [dite_eq_left hmem, dite_slotOk_pos hIdx, dite_slotOk_neg hLim])
    else kFail hi mem rfl rfl (by
      unfold execAddMulHi execAddMulHiWithMem
      rw [dite_eq_left hmem, dite_slotOk_neg hIdx])
  else kFail hi mem rfl rfl (by
    unfold execAddMulHi; rw [dite_eq_right hmem])

@[expose] def addMulOutDispatch {α : Type} (o : Option (ByteArray × ByteArray))
    (hi mem : ByteArray)
    (kOk : (hi' mem' : ByteArray) → o = some (hi', mem') → α)
    (kFail : (hi' mem' : ByteArray) → hi' = hi → mem' = mem → o = none → α) : α :=
  @Option.casesOn (ByteArray × ByteArray) (fun x => o = x → α) o
    (fun h => kFail hi mem rfl rfl h)
    (fun p h => kOk p.1 p.2 h)
    rfl

private theorem addMulOutDispatch_some {α : Type} {o : Option (ByteArray × ByteArray)}
    {hi mem hi' mem' : ByteArray}
    (kOk : (hi' mem' : ByteArray) → o = some (hi', mem') → α)
    (kFail : (hi' mem' : ByteArray) → hi' = hi → mem' = mem → o = none → α)
    (h : o = some (hi', mem')) :
    kOk hi' mem' h = addMulOutDispatch o hi mem kOk kFail := by
  subst h; rfl

private theorem addMulOutDispatch_none {α : Type} {o : Option (ByteArray × ByteArray)}
    {hi mem : ByteArray}
    (kOk : (hi' mem' : ByteArray) → o = some (hi', mem') → α)
    (kFail : (hi' mem' : ByteArray) → hi' = hi → mem' = mem → o = none → α)
    (h : o = none) :
    kFail hi mem rfl rfl h = addMulOutDispatch o hi mem kOk kFail := by
  subst h; rfl

private theorem mul1LoopCPS_eq_const_go {α : Type} {res : α}
    (P : UInt64 → ByteArray → Prop)
    (k : (carryF : UInt64) → (mem' : ByteArray) → P carryF mem' → α)
    (mul : UInt64) (hk : ∀ carryF mem' h, k carryF mem' h = res) :
    ∀ (n : Nat) (bOff oOff cnt : USize) (carry : UInt64) (mem : ByteArray)
      (hinv : Mul1LoopInv P mul bOff oOff cnt carry mem), cnt.toNat = n →
      mul1LoopCPS P k mul bOff oOff cnt carry mem hinv = res
  | 0, bOff, oOff, cnt, carry, mem, hinv, hcnt => by
    rw [mul1LoopCPS]
    have h0 : (cnt == 0) = true := beq_iff_eq.mpr (USize.toNat.inj hcnt)
    rw [dite_eq_left h0]; exact hk _ _ _
  | n + 1, bOff, oOff, cnt, carry, mem, hinv, hcnt => by
    rw [mul1LoopCPS]
    have h0 : ¬ (cnt == 0) = true := fun h => by
      have := congrArg USize.toNat (beq_iff_eq.mp h); rw [hcnt] at this; cases this
    rw [dite_eq_right h0]
    have hsub : (cnt - 1).toNat = n := by
      rw [usize_sub1_toNat (am_cnt_pos h0), hcnt]; rfl
    exact mul1LoopCPS_eq_const_go P k mul hk n _ _ _ _ _ _ hsub

private theorem addMul1LoopCPS_eq_const_go {α : Type} {res : α}
    (P : UInt64 → ByteArray → Prop)
    (k : (carryF : UInt64) → (mem' : ByteArray) → P carryF mem' → α)
    (mul : UInt64) (hk : ∀ carryF mem' h, k carryF mem' h = res) :
    ∀ (n : Nat) (bOff oOff cnt : USize) (carry : UInt64) (mem : ByteArray)
      (hinv : AddMul1LoopInv P mul bOff oOff cnt carry mem), cnt.toNat = n →
      addMul1LoopCPS P k mul bOff oOff cnt carry mem hinv = res
  | 0, bOff, oOff, cnt, carry, mem, hinv, hcnt => by
    rw [addMul1LoopCPS]
    have h0 : (cnt == 0) = true := beq_iff_eq.mpr (USize.toNat.inj hcnt)
    rw [dite_eq_left h0]; exact hk _ _ _
  | n + 1, bOff, oOff, cnt, carry, mem, hinv, hcnt => by
    rw [addMul1LoopCPS]
    have h0 : ¬ (cnt == 0) = true := fun h => by
      have := congrArg USize.toNat (beq_iff_eq.mp h); rw [hcnt] at this; cases this
    rw [dite_eq_right h0]
    have hsub : (cnt - 1).toNat = n := by
      rw [usize_sub1_toNat (am_cnt_pos h0), hcnt]; rfl
    exact addMul1LoopCPS_eq_const_go P k mul hk n _ _ _ _ _ _ hsub

private theorem addMul_dite_const {p : Prop} [Decidable p] {α : Type} {x : α}
    {t : p → α} {e : ¬ p → α} (ht : ∀ h, t h = x) (he : ∀ h, e h = x) :
    dite p t e = x := by
  by_cases h : p
  · rw [dite_eq_left h]; exact ht h
  · rw [dite_eq_right h]; exact he h

public theorem execAddMulHiCPS_eq {α : Type} (desc : AddMulDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (hi' mem' : ByteArray) → execAddMulHi desc hi mem hhi = some (hi', mem') → α)
    (kFail : (hi' mem' : ByteArray) → hi' = hi → mem' = mem →
      execAddMulHi desc hi mem hhi = none → α) :
    execAddMulHiCPS desc hi mem hhi kOk kFail =
      addMulOutDispatch (execAddMulHi desc hi mem hhi) hi mem kOk kFail := by
  unfold execAddMulHiCPS
  refine addMul_dite_const (fun _ => addMul_dite_const (fun _ => addMul_dite_const (fun _ =>
    addMul_dite_const (fun _ => addMul_dite_const (fun _ => addMul_dite_const (fun _ =>
    addMul_dite_const (fun _ => addMul_dite_const (fun _ =>
      addMul_dite_const (fun _ => addMulOutDispatch_none kOk kFail _) fun _ =>
      addMul_dite_const (fun _ =>
        addMul_dite_const
          (fun _ => addMul1LoopCPS_eq_const_go _ _ _
            (fun _ _ _ => addMulOutDispatch_some kOk kFail _) _ _ _ _ _ _ _ rfl)
          (fun _ => mul1LoopCPS_eq_const_go _ _ _ (fun _ _ _ => addMulOutDispatch_some kOk kFail _)
            _ _ _ _ _ _ _ rfl))
        (fun _ => addMulOutDispatch_none kOk kFail _))
    (fun _ => addMulOutDispatch_none kOk kFail _))
    (fun _ => addMulOutDispatch_none kOk kFail _))
    (fun _ => addMulOutDispatch_none kOk kFail _))
    (fun _ => addMulOutDispatch_none kOk kFail _))
    (fun _ => addMulOutDispatch_none kOk kFail _))
    (fun _ => addMulOutDispatch_none kOk kFail _))
    (fun _ => addMulOutDispatch_none kOk kFail _))
    (fun _ => addMulOutDispatch_none kOk kFail _)

end

end LeanQbe.T.FastInterp
