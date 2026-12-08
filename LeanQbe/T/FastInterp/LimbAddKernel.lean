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

/-!
# Generic Pure-Lean Multi-Limb `mpn_add_n` Carry-Chain Kernel (`LeanQbe.T.FastInterp.LimbAddKernel`)

Standalone M1-clean (zero proof imports, zero `@[extern]`, zero `unsafe`, zero `partial`)
generic multi-limb addition kernel (`mpn_add_n`) covering:
1. 17-op rotated conditional-source `addc` carry-chain loops (matching BigNum `bn_add` after
   `fiPrepass` + `fuse`, where `srcA` and `srcB` zero-extend past `alen` / `blen`).
2. 11-op rotated unconditional-source `addc` carry-chain loops (equal-length `mpn_add_n`).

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

@[expose] public section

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
    limbAddSrc1OkU64 condA sz i pA na &&
      limbAddSrc1OkU64 condB sz i pB nb &&
      limbAddAddr8OkU64 sz (limbAddAddr pOut i) &&
      checkLimbAddTailBounds condA condB (i + 1) lim pA na pB nb pOut mem
  else
    false

end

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

@[expose] public section

/-- Pure-`USize` slot-in-bounds check `s.toUSize * 8 + 7 < hiSz` (`0` boxed `Nat`). -/
@[always_inline] def limbAddSlotByteOkU (hiSz : USize) (s : Slot) : Bool :=
  s.toUSize * 8 + 7 < hiSz

theorem limbAddSlotByteOkU_iff {hi : ByteArray} (hhi : hi.size < USize.size) (s : Slot) :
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
@[always_inline] def decLimbAddSlotOk (hi : @& ByteArray) (hhi : hi.size < USize.size)
    (s : Slot) : Decidable (s.toNat * 8 + 7 < hi.size) :=
  if h : limbAddSlotByteOkU hi.usize s then
    isTrue ((limbAddSlotByteOkU_iff hhi s).mp h)
  else
    isFalse fun hs => h ((limbAddSlotByteOkU_iff hhi s).mpr hs)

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
      | false, false => limbAddNCore false false i lim c pA na pB nb pOut mem hsafe
      | cA, cB => limbAddNCore cA cB i lim c pA na pB nb pOut mem hsafe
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
  have hparts : limbAddSrc1OkU64 condA mem.size.toUInt64 i pA na = true ∧
      limbAddSrc1OkU64 condB mem.size.toUInt64 i pB nb = true ∧
      limbAddAddr8OkU64 mem.size.toUInt64 (limbAddAddr pOut i) = true ∧
      checkLimbAddTailBounds condA condB (i + 1) lim pA na pB nb pOut mem = true := by
    simpa [checkLimbAddBounds, hsz, Bool.and_eq_true, and_assoc] using hchk
  let av := readLimbAddFast1 condA i pA na mem hsz hparts.1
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

/-- Recognize the 17-op rotated conditional-source `mpn_add_n` carry-chain loop at `st`:
```
0:  jult   idx, alen -> st + 3
1:  movI   va, 0
2:  jmp    -> st + 6
3:  shlI   t1, idx, 3, ~0
4:  addM   t1', abase, t1, ~0
5:  ld8    va, t1', ~0
6:  jult   idx, blen -> st + 9
7:  movI   vb, 0
8:  jmp    -> st + 12
9:  shlI   t2, idx, 3, ~0
10: addM   t2', bbase, t2, ~0
11: ld8    vb, t2', ~0
12: addc   sum, carry, va, vb, carry, 64, ~0
13: shlI   t3, idx, 3, ~0
14: addM   t3', obase, t3, ~0
15: st8    sum, t3'
16: incjlt idx, lim -> st
``` -/
def checkLimbAddCondAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option LimbAddDesc :=
  let ns := fn.numSlots.toNat
  let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 17 ≥ slice.size then none
  else
    let exitOff := st + 17
    let exitLive := liveIn.getD exitOff #[]
    if exitLive.size != ns then none
    else
      match slice[st]?, slice[st + 1]?, slice[st + 2]?, slice[st + 3]?,
            slice[st + 4]?, slice[st + 5]?, slice[st + 6]?, slice[st + 7]?,
            slice[st + 8]?, slice[st + 9]?, slice[st + 10]?, slice[st + 11]?,
            slice[st + 12]?, slice[st + 13]?, slice[st + 14]?, slice[st + 15]?,
            slice[st + 16]? with
      | some (.jult idx0 alen pc3),
        some (.movI va0 0),
        some (.jmp pc6),
        some (.shlI t1 idx3 3 0xffffffffffffffff),
        some (.addM t1' a4 b4 0xffffffffffffffff),
        some (.ld8 va5 t1'5 0xffffffffffffffff),
        some (.jult idx6 blen pc9),
        some (.movI vb0 0),
        some (.jmp pc12),
        some (.shlI t2 idx9 3 0xffffffffffffffff),
        some (.addM t2' a10 b10 0xffffffffffffffff),
        some (.ld8 vb11 t2'11 0xffffffffffffffff),
        some (.addc sSum sCarry argA argB cIn 64 0xffffffffffffffff),
        some (.shlI t3 idx13 3 0xffffffffffffffff),
        some (.addM t3' a14 b14 0xffffffffffffffff),
        some (.st8 sum15 t3'15),
        some (.incjlt sIdx sLim backPc) =>
        match matchBaseAdd? a4 b4 t1, matchBaseAdd? a10 b10 t2, matchBaseAdd? a14 b14 t3 with
        | some sAbase, some sBbase, some sObase =>
          let pcsOk :=
            pc3.toNat == e + (st + 3) &&
            pc6.toNat == e + (st + 6) &&
            pc9.toNat == e + (st + 9) &&
            pc12.toNat == e + (st + 12) &&
            backPc.toNat == e + st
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
            sIdx != sCarry &&
            slotNotIn sIdx invs &&
            slotNotIn sCarry invs &&
            temps.all (fun t => t != sIdx && t != sCarry && slotNotIn t invs) &&
            t2 != va5 && t2' != va5 && vb11 != va5 &&
            t3 != sSum && t3' != sSum
          let deadOk :=
            temps.all (fun t => !(exitLive.getD t.toNat false))
          if pcsOk && idxOk && regsOk && boundsOk && disjointOk && deadOk then
            some {
              sIdx := sIdx, sLim := sLim,
              sAbase := sAbase, sAlen? := some alen,
              sBbase := sBbase, sBlen? := some blen,
              sObase := sObase, sCarry := sCarry,
              headerOff := st, exitOff := exitOff
            }
          else none
        | _, _, _ => none
      | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => none

/-- Recognize the 11-op rotated unconditional-source `mpn_add_n` carry-chain loop at `st`. -/
def checkLimbAddUncondAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option LimbAddDesc :=
  let ns := fn.numSlots.toNat
  let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 11 ≥ slice.size then none
  else
    let exitOff := st + 11
    let exitLive := liveIn.getD exitOff #[]
    if exitLive.size != ns then none
    else
      match slice[st]?, slice[st + 1]?, slice[st + 2]?,
            slice[st + 3]?, slice[st + 4]?, slice[st + 5]?,
            slice[st + 6]?, slice[st + 7]?, slice[st + 8]?,
            slice[st + 9]?, slice[st + 10]? with
      | some (.shlI t1 idx0 3 0xffffffffffffffff),
        some (.addM t1' a1 b1 0xffffffffffffffff),
        some (.ld8 va t1'2 0xffffffffffffffff),
        some (.shlI t2 idx3 3 0xffffffffffffffff),
        some (.addM t2' a4 b4 0xffffffffffffffff),
        some (.ld8 vb t2'5 0xffffffffffffffff),
        some (.addc sSum sCarry argA argB cIn 64 0xffffffffffffffff),
        some (.shlI t3 idx7 3 0xffffffffffffffff),
        some (.addM t3' a8 b8 0xffffffffffffffff),
        some (.st8 sum9 t3'9),
        some (.incjlt sIdx sLim backPc) =>
        match matchBaseAdd? a1 b1 t1, matchBaseAdd? a4 b4 t2, matchBaseAdd? a8 b8 t3 with
        | some sAbase, some sBbase, some sObase =>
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
            sIdx != sCarry &&
            slotNotIn sIdx invs &&
            slotNotIn sCarry invs &&
            temps.all (fun t => t != sIdx && t != sCarry && slotNotIn t invs) &&
            t2 != va && t2' != va && vb != va &&
            t3 != sSum && t3' != sSum
          let deadOk :=
            temps.all (fun t => !(exitLive.getD t.toNat false))
          if pcsOk && idxOk && regsOk && boundsOk && disjointOk && deadOk then
            some {
              sIdx := sIdx, sLim := sLim,
              sAbase := sAbase, sAlen? := none,
              sBbase := sBbase, sBlen? := none,
              sObase := sObase, sCarry := sCarry,
              headerOff := st, exitOff := exitOff
            }
          else none
        | _, _, _ => none
      | _, _, _, _, _, _, _, _, _, _, _ => none

/-- Unified decidable recognizer for `mpn_add_n` carry-chain loops at offset `st`. -/
def checkLimbAddAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option LimbAddDesc :=
  match checkLimbAddCondAt fn slice liveIn st with
  | some d => some d
  | none => checkLimbAddUncondAt fn slice liveIn st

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
def recognizeFnLimbAdd (P : Prog) (fn : FnInfo) : Array LimbAddDesc :=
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

end LeanQbe.T.FastInterp
