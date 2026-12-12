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

public theorem limbAddAddr8OkU64_lt {memSize : Nat} {addr : UInt64}
    (hsz : memSize < USize.size) (hok : limbAddAddr8OkU64 memSize.toUInt64 addr = true) :
    addr.toUSize.toNat + 7 < memSize := by
  unfold limbAddAddr8OkU64 at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hszNat : memSize.toUInt64.toNat = memSize := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hle : addr.toNat ≤ memSize := by
    have : addr.toNat ≤ memSize.toUInt64.toNat := hok.1; omega
  have hdiff : (memSize.toUInt64 - addr).toNat = memSize - addr.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hok.1, hszNat]
  have h8 : 8 ≤ (memSize.toUInt64 - addr).toNat := hok.2
  have hltUsz : addr.toNat < USize.size := by omega
  have hUsz : addr.toUSize.toNat = addr.toNat := by
    rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt hltUsz]
  omega

public theorem limbAddRangeSafe_addr_ok {i hi base : UInt64} {memSize : Nat}
    (hsafe : limbAddRangeSafe i hi base memSize) (hsz : memSize < USize.size)
    (hlt : i < hi) :
    (limbAddAddr base i).toUSize.toNat + 7 < memSize := by
  have hfit : base.toNat + hi.toNat * 8 ≤ memSize := hsafe hlt
  have hltNat : i.toNat < hi.toNat := hlt
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hshl3 : (i <<< 3).toNat = i.toNat * 8 := by
    have hm : UInt64.toNat 3 % 64 = 3 := by decide
    rw [UInt64.toNat_shiftLeft, hm]
    simp only [Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have haddrNat : (limbAddAddr base i).toNat = base.toNat + i.toNat * 8 := by
    unfold limbAddAddr
    rw [UInt64.toNat_add, hshl3, Nat.mod_eq_of_lt (by omega)]
  have hsum_ltUsz : base.toNat + i.toNat * 8 < USize.size := by omega
  have haddrUsz : (limbAddAddr base i).toUSize.toNat = base.toNat + i.toNat * 8 := by
    rw [UInt64.toNat_toUSize, haddrNat, Nat.mod_eq_of_lt hsum_ltUsz]
  omega

public theorem limbAddLoopSafe_step {condA condB : Bool}
    {i lim pA na pB nb pOut : UInt64} {memSize : Nat}
    (hsafe : LimbAddLoopSafe condA condB i lim pA na pB nb pOut memSize) (hlt : i < lim) :
    LimbAddLoopSafe condA condB (i + 1) lim pA na pB nb pOut memSize := by
  refine ⟨hsafe.1, fun hlt' => ?_⟩
  have hltNat : i.toNat < lim.toNat := hlt
  have hno : i.toNat + 1 < 2 ^ 64 := by have := lim.toNat_lt; omega
  have hstep : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
  obtain ⟨hA, hB, hO⟩ := hsafe.2 hlt
  have keepPtr : ∀ {hi base : UInt64},
      limbAddRangeSafe i hi base memSize → limbAddRangeSafe (i + 1) hi base memSize := by
    intro hi base hp hlt2
    have hlt2Nat : (i + 1).toNat < hi.toNat := hlt2
    exact hp (show i.toNat < hi.toNat by omega)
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
  have hsLt : s.toNat < USize.size := by omega
  have hmulLt : s.toNat * 8 < USize.size := by omega
  have haddLt : s.toNat * 8 + 7 < USize.size := by omega
  have h8lt : 8 < USize.size := by omega
  have h7lt : 7 < USize.size := by omega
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

@[expose] public section

/-- Read one limb for pre-checked iteration `0` at index `i`. -/
@[always_inline] def readLimbAddFast1 (isCond : Bool) (i base len : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hok : limbAddSrc1OkU64 isCond mem.size.toUInt64 i base len = true) : UInt64 :=
  if hcnd : isCond then
    if hc : i < len then
      let addr := limbAddAddr base i
      have hok' : limbAddAddr8OkU64 mem.size.toUInt64 addr = true := by
        have hnc : (!(i < len)) = false := by simp [hc]
        simpa [limbAddSrc1OkU64, hcnd, hnc] using hok
      ld8 mem addr.toUSize (limbAddAddr8OkU64_lt hsz hok') hsz
    else
      0
  else
    let addr := limbAddAddr base i
    have hok' : limbAddAddr8OkU64 mem.size.toUInt64 addr = true := by
      simpa [limbAddSrc1OkU64, hcnd] using hok
    ld8 mem addr.toUSize (limbAddAddr8OkU64_lt hsz hok') hsz

/-- Read one limb in zero-check register-resident execution inside `[i, lim)`. -/
@[always_inline] def readLimbAddFast (isCond : Bool) (i lim base len : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hlt : i < lim)
    (hsafe : limbAddSrcSafe isCond i lim base len mem.size) : UInt64 :=
  if hcnd : isCond then
    if hc : i < len then
      let hi := if len < lim then len else lim
      have hltHi : i < hi := by
        dsimp only [hi]
        split
        · exact hc
        · exact hlt
      have hs' : limbAddRangeSafe i hi base mem.size := by
        simpa [limbAddSrcSafe, hcnd, hi] using hsafe
      let addr := limbAddAddr base i
      ld8 mem addr.toUSize (limbAddRangeSafe_addr_ok hs' hsz hltHi) hsz
    else
      0
  else
    have hs' : limbAddRangeSafe i lim base mem.size := by
      simpa [limbAddSrcSafe, hcnd] using hsafe
    let addr := limbAddAddr base i
    ld8 mem addr.toUSize (limbAddRangeSafe_addr_ok hs' hsz hlt) hsz

/-- Zero-bounds-check tail-recursive pure-Lean `ByteArray` `mpn_add_n` carry-chain loop. -/
@[specialize 1 2]
def limbAddNCore (condA condB : Bool)
    (i lim c pA na pB nb pOut : UInt64) (mem : ByteArray)
    (hsafe : LimbAddLoopSafe condA condB i lim pA na pB nb pOut mem.size) :
    UInt64 × ByteArray :=
  if hlt : i < lim then
    let hsz : mem.size < USize.size := hsafe.1
    let ⟨hA, hB, hO⟩ := hsafe.2 hlt
    let av := readLimbAddFast condA i lim pA na mem hsz hlt hA
    let bv := readLimbAddFast condB i lim pB nb mem hsz hlt hB
    let (sum, cout) := limbAddStep av bv c
    let outAddr := limbAddAddr pOut i
    let hOut : outAddr.toUSize.toNat + 7 < mem.size := limbAddRangeSafe_addr_ok hO hsz hlt
    let mem' := st8 mem outAddr.toUSize sum hOut hsz
    have hmem' : mem'.size = mem.size := by
      unfold mem' st8; exact ByteArray.size_usetUInt64LE mem outAddr.toUSize sum (by omega)
    have hsafe' : LimbAddLoopSafe condA condB (i + 1) lim pA na pB nb pOut mem'.size := by
      rw [hmem']; exact limbAddLoopSafe_step hsafe hlt
    limbAddNCore condA condB (i + 1) lim cout pA na pB nb pOut mem' hsafe'
  else
    (c, mem)
termination_by lim.toNat - i.toNat
decreasing_by
  have hltNat : i.toNat < lim.toNat := hlt
  have hno : i.toNat + 1 < 2 ^ 64 := by have := lim.toNat_lt; omega
  have hstep : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
  omega

/-- Execute the verified tail `[i, lim)` of `mpn_add_n` linearly without `Option`. -/
@[inline] def runLimbAddTailOk (condA condB : Bool)
    (i lim c pA na pB nb pOut : UInt64) (mem : ByteArray)
    (hchk : checkLimbAddTailBounds condA condB i lim pA na pB nb pOut mem = true) :
    UInt64 × UInt64 × ByteArray :=
  if hlt : i < lim then
    have hsafe : LimbAddLoopSafe condA condB i lim pA na pB nb pOut mem.size := by
      by_cases hsz : mem.size < USize.size
      · refine ⟨hsz, fun _ => ?_⟩
        have hltD : decide (i < lim) = true := decide_eq_true hlt
        simp only [checkLimbAddTailBounds, hsz, ↓reduceDIte, hltD, Bool.not_true, Bool.false_or,
          Bool.and_eq_true] at hchk
        rcases hchk with ⟨⟨hA, hB⟩, hO⟩
        have rangeOf : ∀ {lo hi base : UInt64},
            limbAddRangeOkU64 mem.size.toUInt64 lo hi base = true →
            limbAddRangeSafe lo hi base mem.size := by
          intro lo hi base hok hlt2
          have hlt2D : decide (lo < hi) = true := decide_eq_true hlt2
          unfold limbAddRangeOkU64 at hok
          simp only [hlt2D, Bool.not_true, Bool.false_or, Bool.and_eq_true,
            decide_eq_true_eq] at hok
          rcases hok with ⟨hb, hhi⟩
          have hszNat : mem.size.toUInt64.toNat = mem.size := by
            have := USize.size_le
            rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
          have hbNat : base.toNat ≤ mem.size.toUInt64.toNat := hb
          have hsub : (mem.size.toUInt64 - base).toNat = mem.size - base.toNat := by
            rw [UInt64.toNat_sub_of_le _ _ hb, hszNat]
          have hshr : ((mem.size.toUInt64 - base) >>> 3).toNat =
              (mem.size - base.toNat) / 8 := by
            have hm : UInt64.toNat 3 % 64 = 3 := by decide
            rw [UInt64.toNat_shiftRight, hm, hsub]; simp [Nat.shiftRight_eq_div_pow]
          have hhiNat : hi.toNat ≤ ((mem.size.toUInt64 - base) >>> 3).toNat := hhi
          omega
        have srcOf : ∀ {isCond : Bool} {base len : UInt64},
            limbAddSrcOkU64 isCond mem.size.toUInt64 i lim base len = true →
            limbAddSrcSafe isCond i lim base len mem.size := by
          intro isCond base len hs
          cases isCond <;> simpa [limbAddSrcSafe, limbAddSrcOkU64] using rangeOf (by
            simpa [limbAddSrcOkU64] using hs)
        exact ⟨srcOf hA, srcOf hB, rangeOf hO⟩
      · simp [checkLimbAddTailBounds, hsz] at hchk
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
  have hsz : mem.size < USize.size := by
    by_cases h : mem.size < USize.size
    · exact h
    · simp [checkLimbAddBounds, h] at hchk
  have hparts : limbAddSrc1ModeOkU64 condA condB mem.size.toUInt64 i lim pA na = true ∧
      limbAddSrc1OkU64 condB mem.size.toUInt64 i pB nb = true ∧
      limbAddAddr8OkU64 mem.size.toUInt64 (limbAddAddr pOut i) = true ∧
      checkLimbAddTailBounds condA condB (i + 1) lim pA na pB nb pOut mem = true := by
    simpa [checkLimbAddBounds, hsz, Bool.and_eq_true, and_assoc] using hchk
  let av := readLimbAddFast1 condA i pA na mem hsz (limbAddSrc1ModeOkU64_to_src1 hparts.1)
  let bv := readLimbAddFast1 condB i pB nb mem hsz hparts.2.1
  let (sum, c1) := limbAddStep av bv c
  let outAddr := limbAddAddr pOut i
  let hOut : outAddr.toUSize.toNat + 7 < mem.size := limbAddAddr8OkU64_lt hsz hparts.2.2.1
  let mem1 := st8 mem outAddr.toUSize sum hOut hsz
  have hsz1 : mem1.size = mem.size := by
    unfold mem1 st8; exact ByteArray.size_usetUInt64LE mem outAddr.toUSize sum (by omega)
  runLimbAddTailOk condA condB (i + 1) lim c1 pA na pB nb pOut mem1
    (by simpa [checkLimbAddTailBounds, hsz1] using hparts.2.2.2)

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
                  have hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sIdx i' hsIdx hhi
                  have hsCarry1 : Frame.SlotOk hi1 desc.sCarry := by
                    unfold Frame.SlotOk; rw [hsz1]; exact hsCarry
                  .ok () (Frame.set hi1 desc.sCarry c' hsCarry1 (hsz1 ▸ hhi)) mem'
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

@[inline] private def laJult : Option Instr → Option (Slot × Slot × UInt32)
  | some (.jult a b t) => some (a, b, t) | _ => none
@[inline] private def laMovI0 : Option Instr → Option Slot
  | some (.movI d imm) => if imm == 0 then some d else none | _ => none
@[inline] private def laJmp : Option Instr → Option UInt32
  | some (.jmp t) => some t | _ => none
@[inline] private def laShlI3 : Option Instr → Option (Slot × Slot)
  | some (.shlI d a s m) => if s == 3 && m == 0xffffffffffffffff then some (d, a) else none
  | _ => none
@[inline] private def laAddM64 : Option Instr → Option (Slot × Slot × Slot)
  | some (.addM d a b m) => if m == 0xffffffffffffffff then some (d, a, b) else none | _ => none
@[inline] private def laLd8_64 : Option Instr → Option (Slot × Slot)
  | some (.ld8 d a m) => if m == 0xffffffffffffffff then some (d, a) else none | _ => none
@[inline] private def laAddc64 : Option Instr → Option (Slot × Slot × Slot × Slot × Slot)
  | some (.addc d0 d1 a b c n m) =>
    if n == 64 && m == 0xffffffffffffffff then some (d0, d1, a, b, c) else none
  | _ => none
@[inline] private def laSt8 : Option Instr → Option (Slot × Slot)
  | some (.st8 v a) => some (v, a) | _ => none
@[inline] private def laIncjlt : Option Instr → Option (Slot × Slot × UInt32)
  | some (.incjlt a b t) => some (a, b, t) | _ => none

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
      laJult slice[st]? >>= fun (idx0, alen, pc3) =>
      laMovI0 slice[st + 1]? >>= fun va0 =>
      laJmp slice[st + 2]? >>= fun pc6 =>
      laShlI3 slice[st + 3]? >>= fun (t1, idx3) =>
      laAddM64 slice[st + 4]? >>= fun (t1', a4, b4) =>
      laLd8_64 slice[st + 5]? >>= fun (va5, t1'5) =>
      laJult slice[st + 6]? >>= fun (idx6, blen, pc9) =>
      laMovI0 slice[st + 7]? >>= fun vb0 =>
      laJmp slice[st + 8]? >>= fun pc12 =>
      laShlI3 slice[st + 9]? >>= fun (t2, idx9) =>
      laAddM64 slice[st + 10]? >>= fun (t2', a10, b10) =>
      laLd8_64 slice[st + 11]? >>= fun (vb11, t2'11) =>
      laAddc64 slice[st + 12]? >>= fun (sSum, sCarry, argA, argB, cIn) =>
      laShlI3 slice[st + 13]? >>= fun (t3, idx13) =>
      laAddM64 slice[st + 14]? >>= fun (t3', a14, b14) =>
      laSt8 slice[st + 15]? >>= fun (sum15, t3'15) =>
      laIncjlt slice[st + 16]? >>= fun (sIdx, sLim, backPc) =>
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
      laShlI3 slice[st]? >>= fun (t1, idx0) =>
      laAddM64 slice[st + 1]? >>= fun (t1', a1, b1) =>
      laLd8_64 slice[st + 2]? >>= fun (va, t1'2) =>
      laShlI3 slice[st + 3]? >>= fun (t2, idx3) =>
      laAddM64 slice[st + 4]? >>= fun (t2', a4, b4) =>
      laLd8_64 slice[st + 5]? >>= fun (vb, t2'5) =>
      laAddc64 slice[st + 6]? >>= fun (sSum, sCarry, argA, argB, cIn) =>
      laShlI3 slice[st + 7]? >>= fun (t3, idx7) =>
      laAddM64 slice[st + 8]? >>= fun (t3', a8, b8) =>
      laSt8 slice[st + 9]? >>= fun (sum9, t3'9) =>
      laIncjlt slice[st + 10]? >>= fun (sIdx, sLim, backPc) =>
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

private theorem la_none {α : Type} {P : Prop} {x : α} (h : (none : Option α) = some x) : P :=
  nomatch h
private theorem la_ite_none {c : Bool} {α : Type} {e : Option α} {r : α}
    (h : (if c then none else e) = some r) : c = false ∧ e = some r := by
  cases c with | true => cases h | false => exact ⟨rfl, h⟩
private theorem la_ite_some {c : Bool} {α : Type} {x y : α}
    (h : (if c then some x else none) = some y) : c = true ∧ x = y := by
  cases c with | false => cases h | true => exact ⟨rfl, Option.some.inj h⟩
private theorem la_b1 {α β : Type} {o : Option α} {f : α → Option β} {y : β} {R : Prop}
    (h : (o >>= f) = some y) (k : ∀ a, o = some a → f a = some y → R) : R := by
  cases o with | none => cases h | some a => exact k a rfl h
private theorem la_b2 {α₁ α₂ β : Type} {o : Option (α₁ × α₂)} {f : α₁ × α₂ → Option β}
    {y : β} {R : Prop} (h : (o >>= f) = some y)
    (k : ∀ a₁ a₂, o = some (a₁, a₂) → f (a₁, a₂) = some y → R) : R := by
  cases o with | none => cases h | some p => rcases p with ⟨a₁, a₂⟩; exact k a₁ a₂ rfl h
private theorem la_b3 {α₁ α₂ α₃ β : Type} {o : Option (α₁ × α₂ × α₃)}
    {f : α₁ × α₂ × α₃ → Option β} {y : β} {R : Prop} (h : (o >>= f) = some y)
    (k : ∀ a₁ a₂ a₃, o = some (a₁, a₂, a₃) → f (a₁, a₂, a₃) = some y → R) : R := by
  cases o with | none => cases h | some p => rcases p with ⟨a₁, a₂, a₃⟩; exact k a₁ a₂ a₃ rfl h
private theorem la_b5 {α₁ α₂ α₃ α₄ α₅ β : Type} {o : Option (α₁ × α₂ × α₃ × α₄ × α₅)}
    {f : α₁ × α₂ × α₃ × α₄ × α₅ → Option β} {y : β} {R : Prop} (h : (o >>= f) = some y)
    (k : ∀ a₁ a₂ a₃ a₄ a₅, o = some (a₁, a₂, a₃, a₄, a₅) →
      f (a₁, a₂, a₃, a₄, a₅) = some y → R) : R := by
  cases o with
  | none => cases h
  | some p => rcases p with ⟨a₁, a₂, a₃, a₄, a₅⟩; exact k a₁ a₂ a₃ a₄ a₅ rfl h

private theorem laJult_eq {o : Option Instr} {a b : Slot} {t : UInt32}
    (h : laJult o = some (a, b, t)) : o = some (.jult a b t) := by
  rcases o with _ | i; · exact la_none h
  cases i <;> first | (cases h; rfl) | exact la_none h
private theorem laMovI0_eq {o : Option Instr} {d : Slot} (h : laMovI0 o = some d) :
    o = some (.movI d 0) := by
  rcases o with _ | i; · exact la_none h
  cases i <;> try exact la_none h
  obtain ⟨hc, rfl⟩ := la_ite_some h; rw [beq_iff_eq.mp hc]
private theorem laJmp_eq {o : Option Instr} {t : UInt32} (h : laJmp o = some t) :
    o = some (.jmp t) := by
  rcases o with _ | i; · exact la_none h
  cases i <;> first | (cases h; rfl) | exact la_none h
private theorem laShlI3_eq {o : Option Instr} {d a : Slot} (h : laShlI3 o = some (d, a)) :
    o = some (.shlI d a 3 0xffffffffffffffff) := by
  rcases o with _ | i; · exact la_none h
  cases i <;> try exact la_none h
  obtain ⟨hc, ⟨⟩⟩ := la_ite_some h; simp only [Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with ⟨rfl, rfl⟩; rfl
private theorem laAddM64_eq {o : Option Instr} {d a b : Slot} (h : laAddM64 o = some (d, a, b)) :
    o = some (.addM d a b 0xffffffffffffffff) := by
  rcases o with _ | i; · exact la_none h
  cases i <;> try exact la_none h
  obtain ⟨hc, ⟨⟩⟩ := la_ite_some h; rw [beq_iff_eq.mp hc]
private theorem laLd8_64_eq {o : Option Instr} {d a : Slot} (h : laLd8_64 o = some (d, a)) :
    o = some (.ld8 d a 0xffffffffffffffff) := by
  rcases o with _ | i; · exact la_none h
  cases i <;> try exact la_none h
  obtain ⟨hc, ⟨⟩⟩ := la_ite_some h; rw [beq_iff_eq.mp hc]
private theorem laAddc64_eq {o : Option Instr} {d0 d1 a b c : Slot}
    (h : laAddc64 o = some (d0, d1, a, b, c)) :
    o = some (.addc d0 d1 a b c 64 0xffffffffffffffff) := by
  rcases o with _ | i; · exact la_none h
  cases i <;> try exact la_none h
  obtain ⟨hc, ⟨⟩⟩ := la_ite_some h; simp only [Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with ⟨rfl, rfl⟩; rfl
private theorem laSt8_eq {o : Option Instr} {v a : Slot} (h : laSt8 o = some (v, a)) :
    o = some (.st8 v a) := by
  rcases o with _ | i; · exact la_none h
  cases i <;> first | (cases h; rfl) | exact la_none h
private theorem laIncjlt_eq {o : Option Instr} {a b : Slot} {t : UInt32}
    (h : laIncjlt o = some (a, b, t)) : o = some (.incjlt a b t) := by
  rcases o with _ | i; · exact la_none h
  cases i <;> first | (cases h; rfl) | exact la_none h

private theorem lband_l {a b : Bool} (h : (a && b) = true) : a = true :=
  (Bool.and_eq_true a b).mp h |>.1
private theorem lband_r {a b : Bool} (h : (a && b) = true) : b = true :=
  (Bool.and_eq_true a b).mp h |>.2
private theorem lbeq_r {α : Type} [BEq α] [LawfulBEq α] {x : Bool} {a b : α}
    (h : (x && (a == b)) = true) : a = b := beq_iff_eq.mp (lband_r h)
private theorem lbeq_0 {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : (a == b) = true) : a = b :=
  beq_iff_eq.mp h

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
  unfold checkLimbAddCondAt at hchk; obtain ⟨hpreF, h⟩ := la_ite_none hchk
  obtain ⟨hliveSzF, h⟩ := la_ite_none h
  have hst17 : st + 17 < slice.size := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hpreF; omega
  have hExitSz : (liveIn.getD (st + 17) #[]).size = fn.numSlots.toNat := by
    simpa [bne_eq_false_iff_eq] using hliveSzF
  refine la_b3 h fun idx0 alen pc3 h0 h => la_b1 h fun va0 h1 h => la_b1 h fun pc6 h2 h =>
    la_b2 h fun t1 idx3 h3 h => la_b3 h fun t1' a4 b4 h4 h => la_b2 h fun va5 t1'5 h5 h =>
    la_b3 h fun idx6 blen pc9 h6 h => la_b1 h fun vb0 h7 h => la_b1 h fun pc12 h8 h =>
    la_b2 h fun t2 idx9 h9 h => la_b3 h fun t2' a10 b10 h10 h => la_b2 h fun vb11 t2'11 h11 h =>
    la_b5 h fun sSum sCarry argA argB cIn h12 h => la_b2 h fun t3 idx13 h13 h =>
    la_b3 h fun t3' a14 b14 h14 h => la_b2 h fun sum15 t3'15 h15 h =>
    la_b3 h fun sIdx sLim backPc h16 h => la_b1 h fun sAbase hmA h =>
    la_b1 h fun sBbase hmB h => la_b1 h fun sObase hmO h => ?_
  dsimp only at h
  obtain ⟨hcond0, hdEq⟩ := la_ite_some h
  have hC := Bool.and_eq_true .. |>.mp hcond0; have hC1 := Bool.and_eq_true .. |>.mp hC.1
  have hC2 := Bool.and_eq_true .. |>.mp hC1.1; have hC3 := Bool.and_eq_true .. |>.mp hC2.1
  have hC4 := Bool.and_eq_true .. |>.mp hC3.1
  have hIdxs := hC4.2; have hRegs := hC3.2
  let i4 := hIdxs; let i3 := lband_l i4; let i2 := lband_l i3; let i1 := lband_l i2
  let r7 := lband_l hRegs; let r6 := lband_l r7; let r5 := lband_l r6; let r4 := lband_l r5
  let r3 := lband_l r4; let r2 := lband_l r3
  have heqVa : va0 = va5 := lbeq_0 (lband_l r2)
  have heqVb : vb0 = vb11 := lbeq_r r2
  have hArg : (argA = va0 ∧ argB = vb0) ∨ (argA = vb0 ∧ argB = va0) := by
    have ho := lband_r hRegs
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, ← heqVa, ← heqVb] at ho
    exact ho
  have hs0 := laJult_eq h0; rw [lbeq_0 (lband_l i1)] at hs0
  have hs3 := laShlI3_eq h3; rw [lbeq_r i1] at hs3
  have hs5 := laLd8_64_eq h5; rw [← heqVa, lbeq_r r3] at hs5
  have hs6 := laJult_eq h6; rw [lbeq_r i2] at hs6
  have hs9 := laShlI3_eq h9; rw [lbeq_r i3] at hs9
  have hs11 := laLd8_64_eq h11; rw [← heqVb, lbeq_r r4] at hs11
  have hs12 := laAddc64_eq h12; rw [lbeq_r r7] at hs12
  have hs13 := laShlI3_eq h13; rw [lbeq_r i4] at hs13
  have hs15 := laSt8_eq h15; rw [lbeq_r r6, lbeq_r r5] at hs15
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
    hs0 (laMovI0_eq h1) (laJmp_eq h2) hs3 (laAddM64_eq h4) hs5
    hs6 (laMovI0_eq h7) (laJmp_eq h8) hs9 (laAddM64_eq h10)
    hs11 hs12 hs13 (laAddM64_eq h14) hs15 (laIncjlt_eq h16) hmA hmB hmO hArg hcond hdEq.symm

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
  unfold checkLimbAddUncondAt at hchk; obtain ⟨hpreF, h⟩ := la_ite_none hchk
  obtain ⟨hliveSzF, h⟩ := la_ite_none h
  have hst11 : st + 11 < slice.size := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hpreF; omega
  have hExitSz : (liveIn.getD (st + 11) #[]).size = fn.numSlots.toNat := by
    simpa [bne_eq_false_iff_eq] using hliveSzF
  refine la_b2 h fun t1 idx0 h0 h => la_b3 h fun t1' a1 b1 h1 h => la_b2 h fun va t1'2 h2 h =>
    la_b2 h fun t2 idx3 h3 h => la_b3 h fun t2' a4 b4 h4 h => la_b2 h fun vb t2'5 h5 h =>
    la_b5 h fun sSum sCarry argA argB cIn h6 h => la_b2 h fun t3 idx7 h7 h =>
    la_b3 h fun t3' a8 b8 h8 h => la_b2 h fun sum9 t3'9 h9 h =>
    la_b3 h fun sIdx sLim backPc h10 h => la_b1 h fun sAbase hmA h =>
    la_b1 h fun sBbase hmB h => la_b1 h fun sObase hmO h => ?_
  dsimp only at h
  obtain ⟨hcond0, hdEq⟩ := la_ite_some h
  have hC := Bool.and_eq_true .. |>.mp hcond0; have hC1 := Bool.and_eq_true .. |>.mp hC.1
  have hC2 := Bool.and_eq_true .. |>.mp hC1.1; have hC3 := Bool.and_eq_true .. |>.mp hC2.1
  have hC4 := Bool.and_eq_true .. |>.mp hC3.1
  have hIdxs := hC4.2; have hRegs := hC3.2
  let i1 := lband_l hIdxs
  let r5 := lband_l hRegs; let r4 := lband_l r5; let r3 := lband_l r4; let r2 := lband_l r3
  have hArg : (argA = va ∧ argB = vb) ∨ (argA = vb ∧ argB = va) := by
    have ho := lband_r hRegs
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ho; exact ho
  have hs0 := laShlI3_eq h0; rw [lbeq_0 (lband_l i1)] at hs0
  have hs2 := laLd8_64_eq h2; rw [lbeq_0 (lband_l r2)] at hs2
  have hs3 := laShlI3_eq h3; rw [lbeq_r i1] at hs3
  have hs5 := laLd8_64_eq h5; rw [lbeq_r r2] at hs5
  have hs6 := laAddc64_eq h6; rw [lbeq_r r5] at hs6
  have hs7 := laShlI3_eq h7; rw [lbeq_r hIdxs] at hs7
  have hs9 := laSt8_eq h9; rw [lbeq_r r4, lbeq_r r3] at hs9
  have hcond := Bool.and_eq_true .. |>.mpr ⟨Bool.and_eq_true .. |>.mpr
    ⟨Bool.and_eq_true .. |>.mpr ⟨hC4.1, hC2.2⟩, hC1.2⟩, hC.2⟩
  exact k sIdx sLim sAbase sBbase sObase sCarry t1 t1' va t2 t2' vb sSum argA argB t3 t3'
    a1 b1 a4 b4 a8 b8 backPc hst11 hExitSz
    hs0 (laAddM64_eq h1) hs2 hs3 (laAddM64_eq h4) hs5 hs6 hs7 (laAddM64_eq h8) hs9
    (laIncjlt_eq h10) hmA hmB hmO hArg hcond hdEq.symm

@[expose] public section

/-- Extract `(d, b, i, disp)` from `some (.ld8x d b i disp 0xffffffffffffffff)`. -/
@[inline] def asLd8xU4? : Option Instr → Option (Slot × Slot × Slot × UInt64)
  | some (.ld8x d b i disp m) => if m == 0xffffffffffffffff then some (d, b, i, disp) else none
  | _ => none

/-- Extract `(v, b, i, disp)` from `some (.st8x v b i disp)`. -/
@[inline] def asSt8xU4? : Option Instr → Option (Slot × Slot × Slot × UInt64)
  | some (.st8x v b i disp) => some (v, b, i, disp)
  | _ => none

/-- Extract `(d0, d1, a, b, c)` from `some (.addc d0 d1 a b c 64 0xffffffffffffffff)`. -/
@[inline] def asAddc64U4? : Option Instr → Option (Slot × Slot × Slot × Slot × Slot)
  | some (.addc d0 d1 a b c n m) =>
    if n == 64 && m == 0xffffffffffffffff then some (d0, d1, a, b, c) else none
  | _ => none

/-- Extract `(d, a)` from `some (.addI d a 4 0xffffffffffffffff)`. -/
@[inline] def asAddI4U4? : Option Instr → Option (Slot × Slot)
  | some (.addI d a imm m) =>
    if imm == 4 && m == 0xffffffffffffffff then some (d, a) else none
  | _ => none

/-- Extract `(a, b, tgt)` from `some (.jult a b tgt)`. -/
@[inline] def asJultU4? : Option Instr → Option (Slot × Slot × UInt32)
  | some (.jult a b tgt) => some (a, b, tgt)
  | _ => none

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

/-- Zero-allocation, zero-closure, zero-bounds-check tail-recursive CPS `mul_1` loop (`0` `Option`/
`Prod`/`lam` allocations, `0` `lean_inc_ref(v_mem)`, `0` boxed `Nat`). -/
@[specialize] private def mul1LoopCPS {α : Type}
    (P : UInt64 → ByteArray → Prop)
    (k : (carryF : UInt64) → (mem' : ByteArray) → P carryF mem' → α)
    (bOff oOff cnt : USize) (mul carry : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size)
    (hfitB : bOff.toNat + cnt.toNat * 8 ≤ mem.size)
    (hfitO : oOff.toNat + cnt.toNat * 8 ≤ mem.size)
    (hinv : ∀ carryF mem',
      (∀ hi sCarry sZero hasZeroInit okCarry okZero hhi,
        mul1Core hi sCarry sZero hasZeroInit okCarry okZero hhi
          bOff oOff cnt mul carry mem hsz hfitB hfitO =
          some (finishAddMulHi hi sCarry sZero hasZeroInit carryF okCarry okZero hhi, mem')) →
      P carryF mem') : α :=
  if h0 : cnt == 0 then
    k carry mem (hinv carry mem fun hi sCarry sZero hasZeroInit okCarry okZero hhi => by
      rw [mul1Core, dite_eq_left h0])
  else
    have hpos : 1 ≤ cnt.toNat := by
      have hne : cnt ≠ 0 := by intro he; simp [he] at h0
      exact Nat.pos_of_ne_zero fun hz => hne (USize.toNat.inj hz)
    have hmul : 8 ≤ cnt.toNat * 8 := by omega
    let bv := ld8 mem bOff (by omega) hsz
    let lo := bv * mul
    let hiW := addMulHi64Fast bv mul
    let s0 := lo + carry
    let c0 : UInt64 := if s0 < lo then 1 else 0
    let carry' := hiW + c0
    let mem' := st8 mem oOff s0 (by omega) hsz
    have hmem' : mem'.size = mem.size := ByteArray.size_usetUInt64LE mem oOff s0 (by omega)
    have hsub : (cnt - 1).toNat = cnt.toNat - 1 := usize_sub1_toNat hpos
    have haddB : (bOff + 8).toNat = bOff.toNat + 8 := usize_add8_toNat hpos hsz hfitB
    have haddO : (oOff + 8).toNat = oOff.toNat + 8 := usize_add8_toNat hpos hsz hfitO
    have hrem : (cnt.toNat - 1) * 8 + 8 = cnt.toNat * 8 := by
      calc (cnt.toNat - 1) * 8 + 8
          = (cnt.toNat - 1 + 1) * 8 := by rw [Nat.add_mul, Nat.one_mul]
        _ = cnt.toNat * 8 := by rw [Nat.sub_add_cancel hpos]
    mul1LoopCPS P k (bOff + 8) (oOff + 8) (cnt - 1) mul carry' mem' (hmem' ▸ hsz)
      (by rw [haddB, hsub, hmem']; omega)
      (by rw [haddO, hsub, hmem']; omega)
      fun carryF memF hrec =>
        hinv carryF memF fun hi sCarry sZero hasZeroInit okCarry okZero hhi => by
          rw [mul1Core, dite_eq_right h0]
          exact hrec hi sCarry sZero hasZeroInit okCarry okZero hhi
termination_by cnt.toNat
decreasing_by
  have hpos : 1 ≤ cnt.toNat := by
    have hne : cnt ≠ 0 := by intro he; simp [he] at h0
    exact Nat.pos_of_ne_zero fun hz => hne (USize.toNat.inj hz)
  rw [usize_sub1_toNat hpos]; omega

/-- Zero-allocation, zero-closure, zero-bounds-check tail-recursive CPS `addmul_1` loop (`0`
`Option`/`Prod`/`lam` allocations, `0` `lean_inc_ref(v_mem)`, `0` boxed `Nat`). -/
@[specialize] private def addMul1LoopCPS {α : Type}
    (P : UInt64 → ByteArray → Prop)
    (k : (carryF : UInt64) → (mem' : ByteArray) → P carryF mem' → α)
    (bOff oOff cnt : USize) (mul carry : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size)
    (hfitB : bOff.toNat + cnt.toNat * 8 ≤ mem.size)
    (hfitO : oOff.toNat + cnt.toNat * 8 ≤ mem.size)
    (hinv : ∀ carryF mem',
      (∀ hi sCarry sZero hasZeroInit okCarry okZero hhi,
        addMul1Core hi sCarry sZero hasZeroInit okCarry okZero hhi
          bOff oOff cnt mul carry mem hsz hfitB hfitO =
          some (finishAddMulHi hi sCarry sZero hasZeroInit carryF okCarry okZero hhi, mem')) →
      P carryF mem') : α :=
  if h0 : cnt == 0 then
    k carry mem (hinv carry mem fun hi sCarry sZero hasZeroInit okCarry okZero hhi => by
      rw [addMul1Core, dite_eq_left h0])
  else
    have hpos : 1 ≤ cnt.toNat := by
      have hne : cnt ≠ 0 := by intro he; simp [he] at h0
      exact Nat.pos_of_ne_zero fun hz => hne (USize.toNat.inj hz)
    have hmul : 8 ≤ cnt.toNat * 8 := by omega
    let bv := ld8 mem bOff (by omega) hsz
    let ov := ld8 mem oOff (by omega) hsz
    let lo := bv * mul
    let hiW := addMulHi64Fast bv mul
    let loA := lo + carry
    let cA : UInt64 := if loA < lo then 1 else 0
    let sum := ov + loA
    let cB : UInt64 := if sum < ov then 1 else 0
    let carry' := hiW + cA + cB
    let mem' := st8 mem oOff sum (by omega) hsz
    have hmem' : mem'.size = mem.size := ByteArray.size_usetUInt64LE mem oOff sum (by omega)
    have hsub : (cnt - 1).toNat = cnt.toNat - 1 := usize_sub1_toNat hpos
    have haddB : (bOff + 8).toNat = bOff.toNat + 8 := usize_add8_toNat hpos hsz hfitB
    have haddO : (oOff + 8).toNat = oOff.toNat + 8 := usize_add8_toNat hpos hsz hfitO
    have hrem : (cnt.toNat - 1) * 8 + 8 = cnt.toNat * 8 := by
      calc (cnt.toNat - 1) * 8 + 8
          = (cnt.toNat - 1 + 1) * 8 := by rw [Nat.add_mul, Nat.one_mul]
        _ = cnt.toNat * 8 := by rw [Nat.sub_add_cancel hpos]
    addMul1LoopCPS P k (bOff + 8) (oOff + 8) (cnt - 1) mul carry' mem' (hmem' ▸ hsz)
      (by rw [haddB, hsub, hmem']; omega)
      (by rw [haddO, hsub, hmem']; omega)
      fun carryF memF hrec =>
        hinv carryF memF fun hi sCarry sZero hasZeroInit okCarry okZero hhi => by
          rw [addMul1Core, dite_eq_right h0]
          exact hrec hi sCarry sZero hasZeroInit okCarry okZero hhi
termination_by cnt.toNat
decreasing_by
  have hpos : 1 ≤ cnt.toNat := by
    have hne : cnt ≠ 0 := by intro he; simp [he] at h0
    exact Nat.pos_of_ne_zero fun hz => hne (USize.toNat.inj hz)
  rw [usize_sub1_toNat hpos]; omega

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
          unfold execAddMulHi execAddMulHiWithMem
          rw [dite_eq_left hmem, dite_slotOk_pos hIdx, dite_slotOk_pos hLim, dite_slotOk_pos hB,
            dite_slotOk_pos hO, dite_slotOk_pos hMul, dite_slotOk_pos hCarry, dite_slotOk_pos hZero]
          exact ite_eq_left hzOk)
      else if hbd : checkAddMulBoundsUFast desc.unroll4 mem.usize idx0 lim bPtr oPtr then
        have hspec := checkAddMulBoundsU_spec hmem hbd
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
          addMul1LoopCPS P kFinish bOff oOff cnt mul carry0 mem hmem hspec.b_fit hspec.o_fit
            fun carryF mem' hcore => by
              unfold P execAddMulHi execAddMulHiWithMem
              rw [dite_eq_left hmem, dite_slotOk_pos hIdx, dite_slotOk_pos hLim,
                dite_slotOk_pos hB, dite_slotOk_pos hO, dite_slotOk_pos hMul,
                dite_slotOk_pos hCarry, dite_slotOk_pos hZero]
              dsimp only
              rw [ite_eq_right hzOk, dite_addMulBounds_pos hbd, ite_eq_left hAdd]
              exact hcore hi1 desc.sCarry desc.sZero desc.hasZeroInit okCarry1 okZero1 hsz1
        else
          mul1LoopCPS P kFinish bOff oOff cnt mul carry0 mem hmem hspec.b_fit hspec.o_fit
            fun carryF mem' hcore => by
              unfold P execAddMulHi execAddMulHiWithMem
              rw [dite_eq_left hmem, dite_slotOk_pos hIdx, dite_slotOk_pos hLim,
                dite_slotOk_pos hB, dite_slotOk_pos hO, dite_slotOk_pos hMul,
                dite_slotOk_pos hCarry, dite_slotOk_pos hZero]
              dsimp only
              rw [ite_eq_right hzOk, dite_addMulBounds_pos hbd, ite_eq_right hAdd]
              exact hcore hi1 desc.sCarry desc.sZero desc.hasZeroInit okCarry1 okZero1 hsz1
      else
        kFail hi mem rfl rfl (by
          unfold execAddMulHi execAddMulHiWithMem
          rw [dite_eq_left hmem, dite_slotOk_pos hIdx, dite_slotOk_pos hLim, dite_slotOk_pos hB,
            dite_slotOk_pos hO, dite_slotOk_pos hMul, dite_slotOk_pos hCarry, dite_slotOk_pos hZero]
          dsimp only
          rw [ite_eq_right hzOk, dite_addMulBounds_neg hbd])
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

private theorem mul1LoopCPS_eq_const {α : Type} {res : α}
    (P : UInt64 → ByteArray → Prop)
    (k : (carryF : UInt64) → (mem' : ByteArray) → P carryF mem' → α)
    (bOff oOff cnt : USize) (mul carry : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size)
    (hfitB : bOff.toNat + cnt.toNat * 8 ≤ mem.size)
    (hfitO : oOff.toNat + cnt.toNat * 8 ≤ mem.size)
    (hinv : ∀ carryF mem',
      (∀ hi sCarry sZero hasZeroInit okCarry okZero hhi,
        mul1Core hi sCarry sZero hasZeroInit okCarry okZero hhi
          bOff oOff cnt mul carry mem hsz hfitB hfitO =
          some (finishAddMulHi hi sCarry sZero hasZeroInit carryF okCarry okZero hhi, mem')) →
      P carryF mem')
    (hk : ∀ carryF mem' h, k carryF mem' h = res) :
    mul1LoopCPS P k bOff oOff cnt mul carry mem hsz hfitB hfitO hinv = res := by
  rw [mul1LoopCPS]
  by_cases h0 : (cnt == 0) = true
  · rw [dite_eq_left h0]; exact hk _ _ _
  · rw [dite_eq_right h0]
    exact mul1LoopCPS_eq_const P k _ _ _ _ _ _ _ _ _ _ hk
termination_by cnt.toNat
decreasing_by
  have hpos : 1 ≤ cnt.toNat := by
    have hne : cnt ≠ 0 := by intro he; simp [he] at h0
    exact Nat.pos_of_ne_zero fun hz => hne (USize.toNat.inj hz)
  rw [usize_sub1_toNat hpos]; omega

private theorem addMul1LoopCPS_eq_const {α : Type} {res : α}
    (P : UInt64 → ByteArray → Prop)
    (k : (carryF : UInt64) → (mem' : ByteArray) → P carryF mem' → α)
    (bOff oOff cnt : USize) (mul carry : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size)
    (hfitB : bOff.toNat + cnt.toNat * 8 ≤ mem.size)
    (hfitO : oOff.toNat + cnt.toNat * 8 ≤ mem.size)
    (hinv : ∀ carryF mem',
      (∀ hi sCarry sZero hasZeroInit okCarry okZero hhi,
        addMul1Core hi sCarry sZero hasZeroInit okCarry okZero hhi
          bOff oOff cnt mul carry mem hsz hfitB hfitO =
          some (finishAddMulHi hi sCarry sZero hasZeroInit carryF okCarry okZero hhi, mem')) →
      P carryF mem')
    (hk : ∀ carryF mem' h, k carryF mem' h = res) :
    addMul1LoopCPS P k bOff oOff cnt mul carry mem hsz hfitB hfitO hinv = res := by
  rw [addMul1LoopCPS]
  by_cases h0 : (cnt == 0) = true
  · rw [dite_eq_left h0]; exact hk _ _ _
  · rw [dite_eq_right h0]
    exact addMul1LoopCPS_eq_const P k _ _ _ _ _ _ _ _ _ _ hk
termination_by cnt.toNat
decreasing_by
  have hpos : 1 ≤ cnt.toNat := by
    have hne : cnt ≠ 0 := by intro he; simp [he] at h0
    exact Nat.pos_of_ne_zero fun hz => hne (USize.toNat.inj hz)
  rw [usize_sub1_toNat hpos]; omega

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
          (fun _ => addMul1LoopCPS_eq_const _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ =>
            addMulOutDispatch_some kOk kFail _)
          (fun _ => mul1LoopCPS_eq_const _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ =>
            addMulOutDispatch_some kOk kFail _))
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
