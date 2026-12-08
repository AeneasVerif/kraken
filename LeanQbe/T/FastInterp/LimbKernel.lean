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

/-!
# Counted Carry-Chain Limb-Loop Macro-Op Kernels (`LeanQbe.T.FastInterp.LimbKernel`)

Standalone M1-clean specification, zero-bounds-check `ByteArray` counted-loop kernels,
and pure symbolic pattern recognizer/validator for BigNum counted carry-chain loops
(`bn_add`, `bn_sub`, `bn_add_one`, `bn_sub_one`, and `bn_divmod` inner `subb` loops).

Designed to remain independent of `VM.CallStk` / `VM.LoopOut` so `Pack64VM` can plug
into `runLimbKernelRaw` / `recognizeProgLimbKernels` without coupling to control-stack
refactors.
-/

namespace LeanQbe.T.FastInterp

set_option autoImplicit false

@[expose] public section

/-! ## 1. Kernel Descriptor & Abstract `Mem 64` Reference Semantics -/

/-- Arithmetic operation performed by a counted carry-chain limb loop. -/
inductive CarryOp where
  | add
  | sub
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Shape of a per-limb source operand (controls bounds checking and specialization). -/
inductive LimbSrcKind where
  | zero
  | uncond
  | cond
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Source operand descriptor inside a frame (`ptr` / `len` refer to invariant slots). -/
inductive LimbSrc where
  | zero
  | uncond (ptr : Slot)
  | cond (ptr len : Slot)
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Extract the branch-free shape tag of a `LimbSrc`. -/
@[inline] def LimbSrc.kind : LimbSrc → LimbSrcKind
  | .zero => .zero
  | .uncond _ => .uncond
  | .cond _ _ => .cond

/-- Read pointer slot (or `0` when `.zero`). -/
@[inline] def LimbSrc.ptrSlot : LimbSrc → Slot
  | .zero => 0
  | .uncond p => p
  | .cond p _ => p

/-- Read length slot (or `0` when not `.cond`). -/
@[inline] def LimbSrc.lenSlot : LimbSrc → Slot
  | .zero => 0
  | .uncond _ => 0
  | .cond _ l => l

/-- Verified counted carry-chain limb-loop descriptor for a function `fn`.
Semantics from `(fnEntry + headerOff)`: while `sIdx < sLim` (unsigned `UInt64`), execute
`n = lim - idx` iterations reading `srcA[i]` and `srcB[i]`, updating `sCarry` and
storing `sOut[i] := sum`, then exit to `(fnEntry + exitOff)` with `sIdx = max idx lim`
and `sCarry = cFinal`. -/
structure LimbKernelDesc where
  op : CarryOp
  srcA : LimbSrc
  srcB : LimbSrc
  sOut : Slot
  sIdx : Slot
  sLim : Slot
  sCarry : Slot
  headerOff : Nat
  bodyOff : Nat
  exitOff : Nat
  isRotated : Bool := false
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Single 64-bit limb carry/borrow step matching `evalAddc` (`bits = 64`) and `evalSubb`. -/
@[inline] def stepCarry (op : CarryOp) (a b c : UInt64) : UInt64 × UInt64 :=
  let cin : UInt64 := if c != 0 then 1 else 0
  match op with
  | .add =>
    let s1 := a + b
    let s2 := s1 + cin
    let cout : UInt64 := if s1 < a || s2 < s1 then 1 else 0
    (s2, cout)
  | .sub =>
    let bout : UInt64 := if a < b || (a == b && cin != 0) then 1 else 0
    (a - b - cin, bout)

/-- Resolved 64-bit byte address `base + (i <<< 3)` (= `base + i * 8` mod `2^64`). -/
@[inline] def limbAddr (base i : UInt64) : UInt64 :=
  base + (i <<< 3)

/-- Read one limb source from abstract `Mem 64` at frame `f` and index `i`. -/
def readLimbMem64 (m : Mem 64) (src : LimbSrc) (f : List UInt64) (i : UInt64) :
    Option UInt64 :=
  match src with
  | .zero => some 0
  | .uncond ptr =>
    let base := AVM.frameGet f ptr
    AVM.memLoad m 8 false (limbAddr base i) 0xffffffffffffffff
  | .cond ptr len =>
    let l := AVM.frameGet f len
    if i < l then
      let base := AVM.frameGet f ptr
      AVM.memLoad m 8 false (limbAddr base i) 0xffffffffffffffff
    else
      some 0

/-- Single limb iteration over `Mem 64`: load `srcA[i]`/`srcB[i]`, compute `stepCarry`, and
store to `sOut[i]`. Returns `none` iff any active 8-byte access traps. -/
@[inline] def stepCarryMem64 (op : CarryOp) (srcA srcB : LimbSrc) (sOut : Slot)
    (f : List UInt64) (i c : UInt64) (m : Mem 64) : Option (UInt64 × Mem 64) :=
  match readLimbMem64 m srcA f i with
  | none => none
  | some av =>
    match readLimbMem64 m srcB f i with
    | none => none
    | some bv =>
      let (sum, cout) := stepCarry op av bv c
      let outBase := AVM.frameGet f sOut
      match AVM.memStore m 8 (limbAddr outBase i) sum with
      | none => none
      | some m' => some (cout, m')

/-- Abstract `n`-iteration carry/borrow loop over `Mem 64`.
Traps (`none`) iff any active 8-byte load or store fails in `m`. -/
def carryLoopMem64 (op : CarryOp) (srcA srcB : LimbSrc) (sOut : Slot)
    (f : List UInt64) (lim : UInt64) :
    Nat → UInt64 → UInt64 → Mem 64 → Option (UInt64 × Mem 64)
  | 0, _, c, m => some (c, m)
  | n + 1, i, c, m =>
    if i < lim then
      match stepCarryMem64 op srcA srcB sOut f i c m with
      | none => none
      | some (cout, m') => carryLoopMem64 op srcA srcB sOut f lim n (i + 1) cout m'
    else
      some (c, m)

/-- Whole macro-op transition in `AVM.State` from `fnEntry + desc.headerOff`. -/
def execLimbKernelAVM (desc : LimbKernelDesc) (fnEntry : Nat) (s : AVM.State) :
    Option AVM.State :=
  let i0 := AVM.frameGet s.frame desc.sIdx
  let lim := AVM.frameGet s.frame desc.sLim
  let c0 := AVM.frameGet s.frame desc.sCarry
  if desc.isRotated then
    match stepCarryMem64 desc.op desc.srcA desc.srcB desc.sOut s.frame i0 c0 s.mem with
    | none => none
    | some (c1, m1) =>
      let i1 := i0 + 1
      if i1 < lim then
        let n := lim.toNat - i1.toNat
        match carryLoopMem64 desc.op desc.srcA desc.srcB desc.sOut s.frame lim n i1 c1 m1 with
        | none => none
        | some (c', m') =>
          let f1 := AVM.frameSet s.frame desc.sIdx lim
          let f2 := AVM.frameSet f1 desc.sCarry c'
          some { s with pc := fnEntry + desc.exitOff, frame := f2, mem := m' }
      else
        let f1 := AVM.frameSet s.frame desc.sIdx i1
        let f2 := AVM.frameSet f1 desc.sCarry c1
        some { s with pc := fnEntry + desc.exitOff, frame := f2, mem := m1 }
  else
    if i0 < lim then
      let n := lim.toNat - i0.toNat
      match carryLoopMem64 desc.op desc.srcA desc.srcB desc.sOut s.frame lim n i0 c0 s.mem with
      | none => none
      | some (c', m') =>
        let f1 := AVM.frameSet s.frame desc.sIdx lim
        let f2 := AVM.frameSet f1 desc.sCarry c'
        some { s with pc := fnEntry + desc.exitOff, frame := f2, mem := m' }
    else
      some { s with pc := fnEntry + desc.exitOff }

/-! ## 2. Zero-Bounds-Check `ByteArray` Counted-Loop Kernels -/

/-- Required byte-range safety for `[base, base + hi * 8)` inside `memSize` whenever `lo < hi`. -/
def ptrRangeSafe (lo hi base : UInt64) (memSize : Nat) : Prop :=
  lo < hi → base.toNat + hi.toNat * 8 ≤ memSize

/-- Source byte-range safety for `[i, lim)` with shape `k`. -/
def srcRangeSafe (k : LimbSrcKind) (i lim base len : UInt64) (memSize : Nat) : Prop :=
  match k with
  | .zero => True
  | .uncond => ptrRangeSafe i lim base memSize
  | .cond => ptrRangeSafe i (if len < lim then len else lim) base memSize

/-- Combined erased bounds invariant preserving zero-check execution across all remaining
iterations `[i, lim)`. -/
def LimbLoopSafe (kA kB : LimbSrcKind) (i lim pA na pB nb pOut : UInt64)
    (memSize : Nat) : Prop :=
  memSize < USize.size ∧
    (i < lim →
      srcRangeSafe kA i lim pA na memSize ∧
      srcRangeSafe kB i lim pB nb memSize ∧
      ptrRangeSafe i lim pOut memSize)

/-- `O(1)` unboxed `UInt64` check for `ptrRangeSafe lo hi base sz.toNat`. -/
@[inline] def rangeOkU64 (sz lo hi base : UInt64) : Bool :=
  !(lo < hi) || (base ≤ sz && hi ≤ ((sz - base) >>> 3))

/-- `O(1)` unboxed `UInt64` check for `srcRangeSafe k i lim base len sz.toNat`. -/
@[inline] def srcOkU64 (k : LimbSrcKind) (sz i lim base len : UInt64) : Bool :=
  match k with
  | .zero => true
  | .uncond => rangeOkU64 sz i lim base
  | .cond => rangeOkU64 sz i (if len < lim then len else lim) base

/-- `O(1)` up-front bounds check sufficient for `LimbLoopSafe` when `mem.size < USize.size`. -/
@[inline] def checkLimbBounds (kA kB : LimbSrcKind) (i lim pA na pB nb pOut : UInt64)
    (mem : ByteArray) : Bool :=
  if _hsz : mem.size < USize.size then
    let sz : UInt64 := mem.size.toUInt64
    !(i < lim) ||
      (srcOkU64 kA sz i lim pA na &&
       srcOkU64 kB sz i lim pB nb &&
       rangeOkU64 sz i lim pOut)
  else
    false

/-- `O(1)` unboxed single 8-byte access range check for `[addr, addr + 8) ⊆ [0, sz)`. -/
@[inline] def addr8OkU64 (sz addr : UInt64) : Bool :=
  addr ≤ sz && 8 ≤ sz - addr

/-- `O(1)` single-iteration source range check at index `i`. -/
@[inline] def srcAddr1OkU64 (k : LimbSrcKind) (sz i base len : UInt64) : Bool :=
  match k with
  | .zero => true
  | .uncond => addr8OkU64 sz (limbAddr base i)
  | .cond => !(i < len) || addr8OkU64 sz (limbAddr base i)

/-- `O(1)` up-front bounds check for rotated do-while loops: 1 iteration at `i`, then
remaining iterations `[i + 1, lim)`. -/
@[inline] def checkLimbBoundsRot (kA kB : LimbSrcKind) (i lim pA na pB nb pOut : UInt64)
    (mem : ByteArray) : Bool :=
  if _hsz : mem.size < USize.size then
    let sz : UInt64 := mem.size.toUInt64
    srcAddr1OkU64 kA sz i pA na &&
      srcAddr1OkU64 kB sz i pB nb &&
      addr8OkU64 sz (limbAddr pOut i) &&
      checkLimbBounds kA kB (i + 1) lim pA na pB nb pOut mem
  else
    false

end

/-- Proof helper converting `addr8OkU64` to the `ld8`/`st8` array bound. -/
public theorem addr8OkU64_lt {memSize : Nat} {addr : UInt64}
    (hsz : memSize < USize.size) (hok : addr8OkU64 memSize.toUInt64 addr = true) :
    addr.toUSize.toNat + 7 < memSize := by
  unfold addr8OkU64 at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hszNat : memSize.toUInt64.toNat = memSize := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hle : addr.toNat ≤ memSize := by have : addr.toNat ≤ memSize.toUInt64.toNat := hok.1; omega
  have hdiff : (memSize.toUInt64 - addr).toNat = memSize - addr.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hok.1, hszNat]
  have h8 : 8 ≤ (memSize.toUInt64 - addr).toNat := hok.2
  have hltUsz : addr.toNat < USize.size := by omega
  have hUsz : addr.toUSize.toNat = addr.toNat := by
    rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt hltUsz]
  omega

@[expose] public section

/-- Read one limb for a single pre-checked iteration at index `i`. -/
@[inline] def readLimbFast1 (k : LimbSrcKind) (i base len : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hok : srcAddr1OkU64 k mem.size.toUInt64 i base len = true) : UInt64 :=
  match k with
  | .zero => 0
  | .uncond =>
    let addr := limbAddr base i
    ld8 mem addr.toUSize (addr8OkU64_lt hsz hok) hsz
  | .cond =>
    if hc : i < len then
      let addr := limbAddr base i
      have hok' : addr8OkU64 mem.size.toUInt64 addr = true := by
        have hnc : (!(i < len)) = false := by simp [hc]
        simpa [srcAddr1OkU64, hnc] using hok
      ld8 mem addr.toUSize (addr8OkU64_lt hsz hok') hsz
    else
      0

end

/-! ### Proof Helpers for Zero-Check `ld8` / `st8` Inside `carryLoopCore` -/

public theorem ptrRangeSafe_addr_ok {i hi base : UInt64} {memSize : Nat}
    (hsafe : ptrRangeSafe i hi base memSize) (hsz : memSize < USize.size)
    (hlt : i < hi) :
    (limbAddr base i).toUSize.toNat + 7 < memSize := by
  have hfit : base.toNat + hi.toNat * 8 ≤ memSize := hsafe hlt
  have hltNat : i.toNat < hi.toNat := hlt
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hmul_lt : i.toNat * 8 + 8 ≤ memSize := by omega
  have hshl3 : (i <<< 3).toNat = i.toNat * 8 := by
    have hm : UInt64.toNat 3 % 64 = 3 := by decide
    rw [UInt64.toNat_shiftLeft, hm]
    simp only [Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hsum_lt64 : base.toNat + i.toNat * 8 < 2 ^ 64 := by omega
  have hsum_ltUsz : base.toNat + i.toNat * 8 < USize.size := by omega
  have haddrNat : (limbAddr base i).toNat = base.toNat + i.toNat * 8 := by
    unfold limbAddr
    rw [UInt64.toNat_add, hshl3, Nat.mod_eq_of_lt hsum_lt64]
  have haddrUsz : (limbAddr base i).toUSize.toNat = base.toNat + i.toNat * 8 := by
    rw [UInt64.toNat_toUSize, haddrNat, Nat.mod_eq_of_lt hsum_ltUsz]
  omega

public theorem limbLoopSafe_step {kA kB : LimbSrcKind}
    {i lim pA na pB nb pOut : UInt64} {memSize : Nat}
    (hsafe : LimbLoopSafe kA kB i lim pA na pB nb pOut memSize) (hlt : i < lim) :
    LimbLoopSafe kA kB (i + 1) lim pA na pB nb pOut memSize := by
  refine ⟨hsafe.1, fun hlt' => ?_⟩
  have hltNat : i.toNat < lim.toNat := hlt
  have hno : i.toNat + 1 < 2 ^ 64 := by have := lim.toNat_lt; omega
  have hstep : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
  obtain ⟨hA, hB, hO⟩ := hsafe.2 hlt
  have keepPtr : ∀ {hi base : UInt64},
      ptrRangeSafe i hi base memSize → ptrRangeSafe (i + 1) hi base memSize := by
    intro hi base hp hlt2
    have hlt2Nat : (i + 1).toNat < hi.toNat := hlt2
    exact hp (show i.toNat < hi.toNat by omega)
  refine ⟨?_, ?_, keepPtr hO⟩
  · cases kA with
    | zero => trivial
    | uncond => exact keepPtr hA
    | cond => exact keepPtr hA
  · cases kB with
    | zero => trivial
    | uncond => exact keepPtr hB
    | cond => exact keepPtr hB

@[expose] public section

/-- Read one limb in zero-check register-resident execution using `LimbSrcKind`. -/
@[inline] def readLimbFast (k : LimbSrcKind) (i lim base len : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hlt : i < lim)
    (hsafe : srcRangeSafe k i lim base len mem.size) : UInt64 :=
  match k with
  | .zero => 0
  | .uncond =>
    let addr := limbAddr base i
    ld8 mem addr.toUSize (ptrRangeSafe_addr_ok hsafe hsz hlt) hsz
  | .cond =>
    if hc : i < len then
      let hi := if len < lim then len else lim
      have hltHi : i < hi := by
        dsimp only [hi]
        split
        · exact hc
        · exact hlt
      let addr := limbAddr base i
      ld8 mem addr.toUSize (ptrRangeSafe_addr_ok hsafe hsz hltHi) hsz
    else
      0

/-- Register-resident zero-bounds-check `ByteArray` counted carry-chain loop.
Specializing `(op, kA, kB)` eliminates all operand-shape branching and closure allocations
inside the hot loop while running tail-recursively with `0` per-limb bounds checks. -/
@[specialize 1 2 3]
def carryLoopCore (op : CarryOp) (kA kB : LimbSrcKind)
    (i lim c pA na pB nb pOut : UInt64) (mem : ByteArray)
    (hsafe : LimbLoopSafe kA kB i lim pA na pB nb pOut mem.size) :
    UInt64 × ByteArray :=
  if hlt : i < lim then
    let hsz : mem.size < USize.size := hsafe.1
    let ⟨hA, hB, hO⟩ := hsafe.2 hlt
    let av := readLimbFast kA i lim pA na mem hsz hlt hA
    let bv := readLimbFast kB i lim pB nb mem hsz hlt hB
    let (sum, cout) := stepCarry op av bv c
    let outAddr := limbAddr pOut i
    let hOut : outAddr.toUSize.toNat + 7 < mem.size := ptrRangeSafe_addr_ok hO hsz hlt
    let mem' := st8 mem outAddr.toUSize sum hOut hsz
    have hmem' : mem'.size = mem.size := by
      unfold mem' st8; exact ByteArray.size_usetUInt64LE mem outAddr.toUSize sum (by omega)
    have hsafe' : LimbLoopSafe kA kB (i + 1) lim pA na pB nb pOut mem'.size := by
      rw [hmem']; exact limbLoopSafe_step hsafe hlt
    carryLoopCore op kA kB (i + 1) lim cout pA na pB nb pOut mem' hsafe'
  else
    (c, mem)
termination_by lim.toNat - i.toNat
decreasing_by
  have hltNat : i.toNat < lim.toNat := hlt
  have hno : i.toNat + 1 < 2 ^ 64 := by have := lim.toNat_lt; omega
  have hstep : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
  omega

/-- Execute counted carry-chain loop in `UInt64` registers and concrete `ByteArray` `mem`.
Returns `none` iff the up-front `O(1)` bounds check fails; otherwise returns
`some (iEnd, cEnd, mem')` with `iEnd = if i < lim then lim else i`. -/
@[inline] def runLimbKernelRaw (op : CarryOp) (kA kB : LimbSrcKind)
    (i lim c pA na pB nb pOut : UInt64) (mem : ByteArray) :
    Option (UInt64 × UInt64 × ByteArray) :=
  if hchk : checkLimbBounds kA kB i lim pA na pB nb pOut mem then
    if hlt : i < lim then
      have hsafe : LimbLoopSafe kA kB i lim pA na pB nb pOut mem.size := by
        by_cases hsz : mem.size < USize.size
        · refine ⟨hsz, fun _ => ?_⟩
          have hltD : decide (i < lim) = true := decide_eq_true hlt
          simp only [checkLimbBounds, hsz, ↓reduceDIte, hltD, Bool.not_true, Bool.false_or,
            Bool.and_eq_true] at hchk
          rcases hchk with ⟨⟨hA, hB⟩, hO⟩
          have rangeOf : ∀ {lo hi base : UInt64},
              rangeOkU64 mem.size.toUInt64 lo hi base = true →
              ptrRangeSafe lo hi base mem.size := by
            intro lo hi base hok hlt2
            have hlt2D : decide (lo < hi) = true := decide_eq_true hlt2
            unfold rangeOkU64 at hok
            simp only [hlt2D, Bool.not_true, Bool.false_or, Bool.and_eq_true,
              decide_eq_true_eq] at hok
            rcases hok with ⟨hb, hhi⟩
            have hszNat : mem.size.toUInt64.toNat = mem.size := by
              have := USize.size_le
              rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
            have hbNat : base.toNat ≤ mem.size.toUInt64.toNat := hb
            have hb' : base.toNat ≤ mem.size := by omega
            have hsub : (mem.size.toUInt64 - base).toNat = mem.size - base.toNat := by
              rw [UInt64.toNat_sub_of_le _ _ hb, hszNat]
            have hshr : ((mem.size.toUInt64 - base) >>> 3).toNat =
                (mem.size - base.toNat) / 8 := by
              have hm : UInt64.toNat 3 % 64 = 3 := by decide
              rw [UInt64.toNat_shiftRight, hm, hsub]; simp [Nat.shiftRight_eq_div_pow]
            have hhiNat : hi.toNat ≤ ((mem.size.toUInt64 - base) >>> 3).toNat := hhi
            have hhi' : hi.toNat ≤ (mem.size - base.toNat) / 8 := by omega
            omega
          have srcOf : ∀ {k : LimbSrcKind} {base len : UInt64},
              srcOkU64 k mem.size.toUInt64 i lim base len = true →
              srcRangeSafe k i lim base len mem.size := by
            intro k base len hs
            cases k with
            | zero => trivial
            | uncond => exact rangeOf hs
            | cond => exact rangeOf hs
          exact ⟨srcOf hA, srcOf hB, rangeOf hO⟩
        · simp [checkLimbBounds, hsz] at hchk
      let (c', mem') :=
        match op, kA, kB with
        | .add, .cond, .cond =>
          carryLoopCore .add .cond .cond i lim c pA na pB nb pOut mem hsafe
        | .sub, .uncond, .cond =>
          carryLoopCore .sub .uncond .cond i lim c pA na pB nb pOut mem hsafe
        | .sub, .uncond, .uncond =>
          carryLoopCore .sub .uncond .uncond i lim c pA na pB nb pOut mem hsafe
        | .add, .uncond, .zero =>
          carryLoopCore .add .uncond .zero i lim c pA na pB nb pOut mem hsafe
        | .sub, .uncond, .zero =>
          carryLoopCore .sub .uncond .zero i lim c pA na pB nb pOut mem hsafe
        | op, kA, kB =>
          carryLoopCore op kA kB i lim c pA na pB nb pOut mem hsafe
      some (lim, c', mem')
    else
      some (i, c, mem)
  else
    none

/-- Execute a rotated do-while carry-chain loop (1 iteration at `i`, then `[i + 1, lim)`) with
zero per-limb bounds checks. -/
@[inline] def runLimbKernelRot (op : CarryOp) (kA kB : LimbSrcKind)
    (i lim c pA na pB nb pOut : UInt64) (mem : ByteArray) :
    Option (UInt64 × UInt64 × ByteArray) :=
  if hchk : checkLimbBoundsRot kA kB i lim pA na pB nb pOut mem then
    have hsz : mem.size < USize.size := by
      by_cases h : mem.size < USize.size
      · exact h
      · simp [checkLimbBoundsRot, h] at hchk
    have hparts : srcAddr1OkU64 kA mem.size.toUInt64 i pA na = true ∧
        srcAddr1OkU64 kB mem.size.toUInt64 i pB nb = true ∧
        addr8OkU64 mem.size.toUInt64 (limbAddr pOut i) = true ∧
        checkLimbBounds kA kB (i + 1) lim pA na pB nb pOut mem = true := by
      simpa [checkLimbBoundsRot, hsz, Bool.and_eq_true, and_assoc] using hchk
    let av := readLimbFast1 kA i pA na mem hsz hparts.1
    let bv := readLimbFast1 kB i pB nb mem hsz hparts.2.1
    let (sum, c1) := stepCarry op av bv c
    let outAddr := limbAddr pOut i
    let hOut : outAddr.toUSize.toNat + 7 < mem.size := addr8OkU64_lt hsz hparts.2.2.1
    let mem1 := st8 mem outAddr.toUSize sum hOut hsz
    runLimbKernelRaw op kA kB (i + 1) lim c1 pA na pB nb pOut mem1
  else
    none

/-- Execute a `LimbKernelDesc` directly on an abstract frame `List UInt64` and `ByteArray`. -/
@[inline] def execLimbKernelFrame (desc : LimbKernelDesc) (f : List UInt64) (mem : ByteArray) :
    Option (List UInt64 × ByteArray) :=
  let i0 := AVM.frameGet f desc.sIdx
  let lim := AVM.frameGet f desc.sLim
  let c0 := AVM.frameGet f desc.sCarry
  let pA := AVM.frameGet f desc.srcA.ptrSlot
  let na := AVM.frameGet f desc.srcA.lenSlot
  let pB := AVM.frameGet f desc.srcB.ptrSlot
  let nb := AVM.frameGet f desc.srcB.lenSlot
  let pOut := AVM.frameGet f desc.sOut
  if desc.isRotated then
    match runLimbKernelRot desc.op desc.srcA.kind desc.srcB.kind
        i0 lim c0 pA na pB nb pOut mem with
    | none => none
    | some (i', c', mem') =>
      let f1 := AVM.frameSet f desc.sIdx i'
      let f2 := AVM.frameSet f1 desc.sCarry c'
      some (f2, mem')
  else
    match runLimbKernelRaw desc.op desc.srcA.kind desc.srcB.kind
        i0 lim c0 pA na pB nb pOut mem with
    | none => none
    | some (i', c', mem') =>
      if i0 < lim then
        let f1 := AVM.frameSet f desc.sIdx i'
        let f2 := AVM.frameSet f1 desc.sCarry c'
        some (f2, mem')
      else
        some (f, mem')

/-- Execute a `LimbKernelDesc` directly on a concrete flat `ByteArray` register frame `hi`
and linear memory `mem` (avoiding `List UInt64` allocation for the `Pack64VM` macro-op wire).
Returns `none` iff any required slot is out of bounds for `hi` or the up-front `O(1)` memory
bounds check fails; otherwise returns `some (hi', mem')` with updated `sIdx` and `sCarry`. -/
@[inline] def limbSlotByteOkU (hiSz sU : USize) : Bool :=
  sU * 8 + 7 < hiSz

public theorem limbSlotByteOkU_iff {hi : ByteArray} {s : Slot}
    (hhi : hi.size < USize.size) :
    limbSlotByteOkU hi.usize s.toUSize = true ↔ s.toNat * 8 + 7 < hi.size := by
  have hsLt : s.toNat < 65536 := s.toNat_lt
  have husz : 2 ^ 32 ≤ USize.size := USize.le_size
  have hsU : s.toUSize.toNat = s.toNat := by simp
  have h8 : (8 : USize).toNat = 8 := by
    change (USize.ofNat 8).toNat = 8
    rw [USize.toNat_ofNat', ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]
  have h7 : (7 : USize).toNat = 7 := by
    change (USize.ofNat 7).toNat = 7
    rw [USize.toNat_ofNat', ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]
  have hmul : (s.toUSize * 8).toNat = s.toNat * 8 := by
    rw [USize.toNat_mul, h8, hsU, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]
  have hadd : (s.toUSize * 8 + 7).toNat = s.toNat * 8 + 7 := by
    rw [USize.toNat_add, h7, hmul, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]
  have hhiU : hi.usize.toNat = hi.size := by
    rw [ByteArray.usize, USize.toNat_ofNat', ← USize.size_eq_two_pow, Nat.mod_eq_of_lt hhi]
  unfold limbSlotByteOkU
  rw [decide_eq_true_iff, USize.lt_iff_toNat_lt, hadd, hhiU]

@[always_inline] def decLimbSlotOk (hi : @& ByteArray) (s : Slot)
    (hhi : hi.size < USize.size) : Decidable (s.toNat * 8 + 7 < hi.size) :=
  match h : limbSlotByteOkU hi.usize s.toUSize with
  | true => isTrue ((limbSlotByteOkU_iff hhi).mp h)
  | false => isFalse (fun hok =>
      Bool.noConfusion (h.symm.trans ((limbSlotByteOkU_iff hhi).mpr hok)))

@[inline] def execLimbKernelHi (desc : LimbKernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : Option (ByteArray × ByteArray) :=
  @dite _ (desc.sIdx.toNat * 8 + 7 < hi.size) (decLimbSlotOk hi desc.sIdx hhi) (fun hsIdx =>
    @dite _ (desc.sLim.toNat * 8 + 7 < hi.size) (decLimbSlotOk hi desc.sLim hhi) (fun hsLim =>
      @dite _ (desc.sCarry.toNat * 8 + 7 < hi.size) (decLimbSlotOk hi desc.sCarry hhi)
        (fun hsCarry =>
          @dite _ (desc.sOut.toNat * 8 + 7 < hi.size) (decLimbSlotOk hi desc.sOut hhi)
            (fun hsOut =>
              let runCore (pA na pB nb : UInt64) : Option (ByteArray × ByteArray) :=
                let i0 := Frame.get hi desc.sIdx hsIdx hhi
                let lim := Frame.get hi desc.sLim hsLim hhi
                let c0 := Frame.get hi desc.sCarry hsCarry hhi
                let pOut := Frame.get hi desc.sOut hsOut hhi
                if desc.isRotated then
                  match runLimbKernelRot desc.op desc.srcA.kind desc.srcB.kind
                      i0 lim c0 pA na pB nb pOut mem with
                  | none => none
                  | some (i', c', mem') =>
                    let hi1 := Frame.set hi desc.sIdx i' hsIdx hhi
                    have hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sIdx i' hsIdx hhi
                    have hsCarry1 : Frame.SlotOk hi1 desc.sCarry := by
                      unfold Frame.SlotOk; rw [hsz1]; exact hsCarry
                    let hi2 := Frame.set hi1 desc.sCarry c' hsCarry1 (hsz1 ▸ hhi)
                    some (hi2, mem')
                else
                  match runLimbKernelRaw desc.op desc.srcA.kind desc.srcB.kind
                      i0 lim c0 pA na pB nb pOut mem with
                  | none => none
                  | some (i', c', mem') =>
                    if i0 < lim then
                      let hi1 := Frame.set hi desc.sIdx i' hsIdx hhi
                      have hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sIdx i' hsIdx hhi
                      have hsCarry1 : Frame.SlotOk hi1 desc.sCarry := by
                        unfold Frame.SlotOk; rw [hsz1]; exact hsCarry
                      let hi2 := Frame.set hi1 desc.sCarry c' hsCarry1 (hsz1 ▸ hhi)
                      some (hi2, mem')
                    else
                      some (hi, mem')
              let afterA (pA na : UInt64) : Option (ByteArray × ByteArray) :=
                match desc.srcB with
                | .zero => runCore pA na 0 0
                | .uncond ptrB =>
                  @dite _ (ptrB.toNat * 8 + 7 < hi.size) (decLimbSlotOk hi ptrB hhi)
                    (fun hpB => runCore pA na (Frame.get hi ptrB hpB hhi) 0) (fun _ => none)
                | .cond ptrB lenB =>
                  @dite _ (ptrB.toNat * 8 + 7 < hi.size) (decLimbSlotOk hi ptrB hhi)
                    (fun hpB =>
                      @dite _ (lenB.toNat * 8 + 7 < hi.size) (decLimbSlotOk hi lenB hhi)
                        (fun hlB =>
                          runCore pA na (Frame.get hi ptrB hpB hhi) (Frame.get hi lenB hlB hhi))
                        (fun _ => none)) (fun _ => none)
              match desc.srcA with
              | .zero => afterA 0 0
              | .uncond ptrA =>
                @dite _ (ptrA.toNat * 8 + 7 < hi.size) (decLimbSlotOk hi ptrA hhi)
                  (fun hpA => afterA (Frame.get hi ptrA hpA hhi) 0) (fun _ => none)
              | .cond ptrA lenA =>
                @dite _ (ptrA.toNat * 8 + 7 < hi.size) (decLimbSlotOk hi ptrA hhi)
                  (fun hpA =>
                    @dite _ (lenA.toNat * 8 + 7 < hi.size) (decLimbSlotOk hi lenA hhi)
                      (fun hlA =>
                        afterA (Frame.get hi ptrA hpA hhi) (Frame.get hi lenA hlA hhi))
                      (fun _ => none)) (fun _ => none))
            (fun _ => none)) (fun _ => none)) (fun _ => none)) (fun _ => none)

private theorem checkLimbBounds_mem_size (kA kB : LimbSrcKind) (i lim pA na pB nb pOut : UInt64)
    {m1 m2 : ByteArray} (hsz : m1.size = m2.size) :
    checkLimbBounds kA kB i lim pA na pB nb pOut m1 =
      checkLimbBounds kA kB i lim pA na pB nb pOut m2 := by
  unfold checkLimbBounds; simp only [hsz]

/-- Linear unboxed `runLimbKernelRaw` kernel given pre-checked `checkLimbBounds`. -/
@[inline] def runLimbKernelRawOk (op : CarryOp) (kA kB : LimbSrcKind)
    (i lim c pA na pB nb pOut : UInt64) (mem : ByteArray)
    (hchk : checkLimbBounds kA kB i lim pA na pB nb pOut mem = true) :
    UInt64 × UInt64 × ByteArray :=
  if hlt : i < lim then
    have hsafe : LimbLoopSafe kA kB i lim pA na pB nb pOut mem.size := by
      by_cases hsz : mem.size < USize.size
      · refine ⟨hsz, fun _ => ?_⟩
        have hltD : decide (i < lim) = true := decide_eq_true hlt
        simp only [checkLimbBounds, hsz, ↓reduceDIte, hltD, Bool.not_true, Bool.false_or,
          Bool.and_eq_true] at hchk
        rcases hchk with ⟨⟨hA, hB⟩, hO⟩
        have rangeOf : ∀ {lo hi base : UInt64},
            rangeOkU64 mem.size.toUInt64 lo hi base = true →
            ptrRangeSafe lo hi base mem.size := by
          intro lo hi base hok hlt2
          have hlt2D : decide (lo < hi) = true := decide_eq_true hlt2
          unfold rangeOkU64 at hok
          simp only [hlt2D, Bool.not_true, Bool.false_or, Bool.and_eq_true,
            decide_eq_true_eq] at hok
          rcases hok with ⟨hb, hhi⟩
          have hszNat : mem.size.toUInt64.toNat = mem.size := by
            have := USize.size_le
            rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
          have hbNat : base.toNat ≤ mem.size.toUInt64.toNat := hb
          have hb' : base.toNat ≤ mem.size := by omega
          have hsub : (mem.size.toUInt64 - base).toNat = mem.size - base.toNat := by
            rw [UInt64.toNat_sub_of_le _ _ hb, hszNat]
          have hshr : ((mem.size.toUInt64 - base) >>> 3).toNat =
              (mem.size - base.toNat) / 8 := by
            have hm : UInt64.toNat 3 % 64 = 3 := by decide
            rw [UInt64.toNat_shiftRight, hm, hsub]; simp [Nat.shiftRight_eq_div_pow]
          have hhiNat : hi.toNat ≤ ((mem.size.toUInt64 - base) >>> 3).toNat := hhi
          have hhi' : hi.toNat ≤ (mem.size - base.toNat) / 8 := by omega
          omega
        have srcOf : ∀ {k : LimbSrcKind} {base len : UInt64},
            srcOkU64 k mem.size.toUInt64 i lim base len = true →
            srcRangeSafe k i lim base len mem.size := by
          intro k base len hs
          cases k with
          | zero => trivial
          | uncond => exact rangeOf hs
          | cond => exact rangeOf hs
        exact ⟨srcOf hA, srcOf hB, rangeOf hO⟩
      · simp [checkLimbBounds, hsz] at hchk
    let (c', mem') :=
      match op, kA, kB with
      | .add, .cond, .cond =>
        carryLoopCore .add .cond .cond i lim c pA na pB nb pOut mem hsafe
      | .sub, .uncond, .cond =>
        carryLoopCore .sub .uncond .cond i lim c pA na pB nb pOut mem hsafe
      | .sub, .uncond, .uncond =>
        carryLoopCore .sub .uncond .uncond i lim c pA na pB nb pOut mem hsafe
      | .add, .uncond, .zero =>
        carryLoopCore .add .uncond .zero i lim c pA na pB nb pOut mem hsafe
      | .sub, .uncond, .zero =>
        carryLoopCore .sub .uncond .zero i lim c pA na pB nb pOut mem hsafe
      | op, kA, kB =>
        carryLoopCore op kA kB i lim c pA na pB nb pOut mem hsafe
    (lim, c', mem')
  else
    (i, c, mem)

private theorem runLimbKernelRawOk_eq {op : CarryOp} {kA kB : LimbSrcKind}
    {i lim c pA na pB nb pOut : UInt64} {mem : ByteArray}
    (hchk : checkLimbBounds kA kB i lim pA na pB nb pOut mem = true) :
    some (runLimbKernelRawOk op kA kB i lim c pA na pB nb pOut mem hchk) =
      runLimbKernelRaw op kA kB i lim c pA na pB nb pOut mem := by
  unfold runLimbKernelRawOk runLimbKernelRaw
  simp only [hchk, ↓reduceDIte]
  split <;> rfl

/-- Linear `runLimbKernelRot` kernel given pre-checked `checkLimbBoundsRot`. -/
@[inline] def runLimbKernelRotOk (op : CarryOp) (kA kB : LimbSrcKind)
    (i lim c pA na pB nb pOut : UInt64) (mem : ByteArray)
    (hchk : checkLimbBoundsRot kA kB i lim pA na pB nb pOut mem = true) :
    UInt64 × UInt64 × ByteArray :=
  have hsz : mem.size < USize.size := by
    by_cases h : mem.size < USize.size
    · exact h
    · simp [checkLimbBoundsRot, h] at hchk
  have hparts : srcAddr1OkU64 kA mem.size.toUInt64 i pA na = true ∧
      srcAddr1OkU64 kB mem.size.toUInt64 i pB nb = true ∧
      addr8OkU64 mem.size.toUInt64 (limbAddr pOut i) = true ∧
      checkLimbBounds kA kB (i + 1) lim pA na pB nb pOut mem = true := by
    simpa [checkLimbBoundsRot, hsz, Bool.and_eq_true, and_assoc] using hchk
  let av := readLimbFast1 kA i pA na mem hsz hparts.1
  let bv := readLimbFast1 kB i pB nb mem hsz hparts.2.1
  let (sum, c1) := stepCarry op av bv c
  let outAddr := limbAddr pOut i
  let hOut : outAddr.toUSize.toNat + 7 < mem.size := addr8OkU64_lt hsz hparts.2.2.1
  let mem1 := st8 mem outAddr.toUSize sum hOut hsz
  have hsz1 : mem1.size = mem.size := by
    unfold mem1 st8; exact ByteArray.size_usetUInt64LE mem outAddr.toUSize sum (by omega)
  have hchk1 : checkLimbBounds kA kB (i + 1) lim pA na pB nb pOut mem1 = true := by
    rw [checkLimbBounds_mem_size kA kB (i + 1) lim pA na pB nb pOut hsz1]; exact hparts.2.2.2
  runLimbKernelRawOk op kA kB (i + 1) lim c1 pA na pB nb pOut mem1 hchk1

private theorem runLimbKernelRotOk_eq {op : CarryOp} {kA kB : LimbSrcKind}
    {i lim c pA na pB nb pOut : UInt64} {mem : ByteArray}
    (hchk : checkLimbBoundsRot kA kB i lim pA na pB nb pOut mem = true) :
    some (runLimbKernelRotOk op kA kB i lim c pA na pB nb pOut mem hchk) =
      runLimbKernelRot op kA kB i lim c pA na pB nb pOut mem := by
  unfold runLimbKernelRotOk runLimbKernelRot
  simp only [hchk, ↓reduceDIte]
  exact runLimbKernelRawOk_eq _

/-- Borrowed closure-free `LimbSrc` reader for `execLimbKernelHiLin`. -/
@[inline] def limbReadSrcPtrHi (hi : @& ByteArray) (hhi : hi.size < USize.size)
    (src : @& LimbSrc) : Option (UInt64 × UInt64) :=
  match src with
  | .zero => some (0, 0)
  | .uncond ptr =>
    @dite _ (ptr.toNat * 8 + 7 < hi.size) (decLimbSlotOk hi ptr hhi)
      (fun h => some (Frame.get hi ptr h hhi, 0)) (fun _ => none)
  | .cond ptr len =>
    @dite _ (ptr.toNat * 8 + 7 < hi.size) (decLimbSlotOk hi ptr hhi)
      (fun hp =>
        @dite _ (len.toNat * 8 + 7 < hi.size) (decLimbSlotOk hi len hhi)
          (fun hl => some (Frame.get hi ptr hp hhi, Frame.get hi len hl hhi))
          (fun _ => none)) (fun _ => none)

/-- Execute a `LimbKernelDesc` directly on flat `ByteArray` `hi` and linear memory `mem`,
threading `hi` and `mem` linearly (`KernelLinOut Unit`, pure-`USize` slot checks, zero COW clone
and zero closure alloc). -/
@[noinline] def execLimbKernelHiLin (desc : @& LimbKernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Unit :=
  @dite _ (desc.sIdx.toNat * 8 + 7 < hi.size) (decLimbSlotOk hi desc.sIdx hhi) (fun hsIdx =>
    @dite _ (desc.sLim.toNat * 8 + 7 < hi.size) (decLimbSlotOk hi desc.sLim hhi) (fun hsLim =>
      @dite _ (desc.sCarry.toNat * 8 + 7 < hi.size) (decLimbSlotOk hi desc.sCarry hhi)
        (fun hsCarry =>
          @dite _ (desc.sOut.toNat * 8 + 7 < hi.size) (decLimbSlotOk hi desc.sOut hhi)
            (fun hsOut =>
              match limbReadSrcPtrHi hi hhi desc.srcA, limbReadSrcPtrHi hi hhi desc.srcB with
              | some (pA, na), some (pB, nb) =>
                let i0 := Frame.get hi desc.sIdx hsIdx hhi
                let lim := Frame.get hi desc.sLim hsLim hhi
                let c0 := Frame.get hi desc.sCarry hsCarry hhi
                let pOut := Frame.get hi desc.sOut hsOut hhi
                if desc.isRotated then
                  if hchk : checkLimbBoundsRot desc.srcA.kind desc.srcB.kind
                      i0 lim pA na pB nb pOut mem then
                    let (i', c', mem') := runLimbKernelRotOk desc.op desc.srcA.kind desc.srcB.kind
                      i0 lim c0 pA na pB nb pOut mem hchk
                    let hi1 := Frame.set hi desc.sIdx i' hsIdx hhi
                    have hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sIdx i' hsIdx hhi
                    have hsCarry1 : Frame.SlotOk hi1 desc.sCarry := by
                      unfold Frame.SlotOk; rw [hsz1]; exact hsCarry
                    let hi2 := Frame.set hi1 desc.sCarry c' hsCarry1 (hsz1 ▸ hhi)
                    .ok () hi2 mem'
                  else .fallback hi mem
                else
                  if hchk : checkLimbBounds desc.srcA.kind desc.srcB.kind
                      i0 lim pA na pB nb pOut mem then
                    let (i', c', mem') := runLimbKernelRawOk desc.op desc.srcA.kind desc.srcB.kind
                      i0 lim c0 pA na pB nb pOut mem hchk
                    if i0 < lim then
                      let hi1 := Frame.set hi desc.sIdx i' hsIdx hhi
                      have hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sIdx i' hsIdx hhi
                      have hsCarry1 : Frame.SlotOk hi1 desc.sCarry := by
                        unfold Frame.SlotOk; rw [hsz1]; exact hsCarry
                      let hi2 := Frame.set hi1 desc.sCarry c' hsCarry1 (hsz1 ▸ hhi)
                      .ok () hi2 mem'
                    else
                      .ok () hi mem'
                  else .fallback hi mem
              | _, _ => .fallback hi mem)
            (fun _ => .fallback hi mem))
        (fun _ => .fallback hi mem))
      (fun _ => .fallback hi mem))
    (fun _ => .fallback hi mem)

public theorem execLimbKernelHiLin_fallback_eq {desc : LimbKernelDesc}
    {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    (h : execLimbKernelHiLin desc hi mem hhi = .fallback hi' mem') :
    hi' = hi ∧ mem' = mem := by
  unfold execLimbKernelHiLin at h
  by_cases hsI : desc.sIdx.toNat * 8 + 7 < hi.size
  · simp only [dite_eq_left hsI] at h
    by_cases hsL : desc.sLim.toNat * 8 + 7 < hi.size
    · simp only [dite_eq_left hsL] at h
      by_cases hsC : desc.sCarry.toNat * 8 + 7 < hi.size
      · simp only [dite_eq_left hsC] at h
        by_cases hsO : desc.sOut.toNat * 8 + 7 < hi.size
        · simp only [dite_eq_left hsO] at h
          cases hA : limbReadSrcPtrHi hi hhi desc.srcA <;>
            cases hB : limbReadSrcPtrHi hi hhi desc.srcB <;>
            simp only [hA, hB] at h
          case some.some =>
            rename_i a b; rcases a with ⟨pA, na⟩; rcases b with ⟨pB, nb⟩
            simp only at h
            cases hrot : desc.isRotated <;> simp only [hrot, ↓reduceIte, Bool.false_eq_true] at h
            · split at h
              · by_cases hlt : Frame.get hi desc.sIdx hsI hhi < Frame.get hi desc.sLim hsL hhi <;>
                  simp only [hlt, ↓reduceIte] at h <;> cases h
              · cases h; exact ⟨rfl, rfl⟩
            · split at h
              · cases h
              · cases h; exact ⟨rfl, rfl⟩
          all_goals (cases h; exact ⟨rfl, rfl⟩)
        · simp only [dite_eq_right hsO] at h; cases h; exact ⟨rfl, rfl⟩
      · simp only [dite_eq_right hsC] at h; cases h; exact ⟨rfl, rfl⟩
    · simp only [dite_eq_right hsL] at h; cases h; exact ⟨rfl, rfl⟩
  · simp only [dite_eq_right hsI] at h; cases h; exact ⟨rfl, rfl⟩

private theorem execLimbKernelHiLin_body_ok {op : CarryOp} {kA kB : LimbSrcKind}
    {sIdx sLim sCarry sOut : Slot} {isRot : Bool}
    {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    (hsI : sIdx.toNat * 8 + 7 < hi.size) (hsL : sLim.toNat * 8 + 7 < hi.size)
    (hsC : sCarry.toNat * 8 + 7 < hi.size) (hsO : sOut.toNat * 8 + 7 < hi.size)
    (pA na pB nb : UInt64)
    (h : (let i0 := Frame.get hi sIdx hsI hhi
          let lim := Frame.get hi sLim hsL hhi
          let c0 := Frame.get hi sCarry hsC hhi
          let pOut := Frame.get hi sOut hsO hhi
          if isRot then
            if hchk : checkLimbBoundsRot kA kB i0 lim pA na pB nb pOut mem then
              let (i', c', mem1) :=
                runLimbKernelRotOk op kA kB i0 lim c0 pA na pB nb pOut mem hchk
              let hi1 := Frame.set hi sIdx i' hsI hhi
              have hsz1 : hi1.size = hi.size := Frame.set_size hi sIdx i' hsI hhi
              have hsCarry1 : Frame.SlotOk hi1 sCarry := by
                unfold Frame.SlotOk; rw [hsz1]; exact hsC
              let hi2 := Frame.set hi1 sCarry c' hsCarry1 (hsz1 ▸ hhi)
              KernelLinOut.ok () hi2 mem1
            else KernelLinOut.fallback hi mem
          else
            if hchk : checkLimbBounds kA kB i0 lim pA na pB nb pOut mem then
              let (i', c', mem1) :=
                runLimbKernelRawOk op kA kB i0 lim c0 pA na pB nb pOut mem hchk
              if i0 < lim then
                let hi1 := Frame.set hi sIdx i' hsI hhi
                have hsz1 : hi1.size = hi.size := Frame.set_size hi sIdx i' hsI hhi
                have hsCarry1 : Frame.SlotOk hi1 sCarry := by
                  unfold Frame.SlotOk; rw [hsz1]; exact hsC
                let hi2 := Frame.set hi1 sCarry c' hsCarry1 (hsz1 ▸ hhi)
                KernelLinOut.ok () hi2 mem1
              else KernelLinOut.ok () hi mem1
            else KernelLinOut.fallback hi mem) = KernelLinOut.ok () hi' mem') :
    (let i0 := Frame.get hi sIdx hsI hhi
     let lim := Frame.get hi sLim hsL hhi
     let c0 := Frame.get hi sCarry hsC hhi
     let pOut := Frame.get hi sOut hsO hhi
     if isRot then
       match runLimbKernelRot op kA kB i0 lim c0 pA na pB nb pOut mem with
       | none => none
       | some (i', c', mem1) =>
         let hi1 := Frame.set hi sIdx i' hsI hhi
         have hsz1 : hi1.size = hi.size := Frame.set_size hi sIdx i' hsI hhi
         have hsCarry1 : Frame.SlotOk hi1 sCarry := by
           unfold Frame.SlotOk; rw [hsz1]; exact hsC
         let hi2 := Frame.set hi1 sCarry c' hsCarry1 (hsz1 ▸ hhi)
         some (hi2, mem1)
     else
       match runLimbKernelRaw op kA kB i0 lim c0 pA na pB nb pOut mem with
       | none => none
       | some (i', c', mem1) =>
         if i0 < lim then
           let hi1 := Frame.set hi sIdx i' hsI hhi
           have hsz1 : hi1.size = hi.size := Frame.set_size hi sIdx i' hsI hhi
           have hsCarry1 : Frame.SlotOk hi1 sCarry := by
             unfold Frame.SlotOk; rw [hsz1]; exact hsC
           let hi2 := Frame.set hi1 sCarry c' hsCarry1 (hsz1 ▸ hhi)
           some (hi2, mem1)
         else some (hi, mem1)) = some (hi', mem') := by
  dsimp only at h ⊢
  cases isRot
  · rw [ite_eq_right Bool.false_ne_true] at h
    rw [ite_eq_right Bool.false_ne_true]
    split at h
    · rename_i hchk
      rw [← runLimbKernelRawOk_eq hchk]
      generalize runLimbKernelRawOk op kA kB _ _ _ pA na pB nb _ mem hchk = res at h ⊢
      rcases res with ⟨i', c', mem1⟩
      dsimp only at h ⊢
      split at h
      · split
        · cases h; rfl
        · contradiction
      · split
        · contradiction
        · cases h; rfl
    · cases h
  · rw [ite_eq_left rfl] at h
    rw [ite_eq_left rfl]
    split at h
    · rename_i hchk
      rw [← runLimbKernelRotOk_eq hchk]
      generalize runLimbKernelRotOk op kA kB _ _ _ pA na pB nb _ mem hchk = res at h ⊢
      rcases res with ⟨i', c', mem1⟩
      cases h; rfl
    · cases h

private theorem execLimbKernelHiLin_stepB_ok {op : CarryOp} {kA : LimbSrcKind} {srcB : LimbSrc}
    {sIdx sLim sCarry sOut : Slot} {isRot : Bool}
    {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    (hsI : sIdx.toNat * 8 + 7 < hi.size) (hsL : sLim.toNat * 8 + 7 < hi.size)
    (hsC : sCarry.toNat * 8 + 7 < hi.size) (hsO : sOut.toNat * 8 + 7 < hi.size)
    (pA na : UInt64)
    (h : (match (some (pA, na) : Option (UInt64 × UInt64)), limbReadSrcPtrHi hi hhi srcB with
          | some (pA1, na1), some (pB, nb) =>
            let i0 := Frame.get hi sIdx hsI hhi
            let lim := Frame.get hi sLim hsL hhi
            let c0 := Frame.get hi sCarry hsC hhi
            let pOut := Frame.get hi sOut hsO hhi
            if isRot then
              if hchk : checkLimbBoundsRot kA srcB.kind i0 lim pA1 na1 pB nb pOut mem then
                let (i', c', mem1) :=
                  runLimbKernelRotOk op kA srcB.kind i0 lim c0 pA1 na1 pB nb pOut mem hchk
                let hi1 := Frame.set hi sIdx i' hsI hhi
                have hsz1 : hi1.size = hi.size := Frame.set_size hi sIdx i' hsI hhi
                have hsCarry1 : Frame.SlotOk hi1 sCarry := by
                  unfold Frame.SlotOk; rw [hsz1]; exact hsC
                let hi2 := Frame.set hi1 sCarry c' hsCarry1 (hsz1 ▸ hhi)
                KernelLinOut.ok () hi2 mem1
              else KernelLinOut.fallback hi mem
            else
              if hchk : checkLimbBounds kA srcB.kind i0 lim pA1 na1 pB nb pOut mem then
                let (i', c', mem1) :=
                  runLimbKernelRawOk op kA srcB.kind i0 lim c0 pA1 na1 pB nb pOut mem hchk
                if i0 < lim then
                  let hi1 := Frame.set hi sIdx i' hsI hhi
                  have hsz1 : hi1.size = hi.size := Frame.set_size hi sIdx i' hsI hhi
                  have hsCarry1 : Frame.SlotOk hi1 sCarry := by
                    unfold Frame.SlotOk; rw [hsz1]; exact hsC
                  let hi2 := Frame.set hi1 sCarry c' hsCarry1 (hsz1 ▸ hhi)
                  KernelLinOut.ok () hi2 mem1
                else KernelLinOut.ok () hi mem1
              else KernelLinOut.fallback hi mem
          | _, _ => KernelLinOut.fallback hi mem) = KernelLinOut.ok () hi' mem') :
    (let runCore (pA1 na1 pB nb : UInt64) : Option (ByteArray × ByteArray) :=
       let i0 := Frame.get hi sIdx hsI hhi
       let lim := Frame.get hi sLim hsL hhi
       let c0 := Frame.get hi sCarry hsC hhi
       let pOut := Frame.get hi sOut hsO hhi
       if isRot then
         match runLimbKernelRot op kA srcB.kind i0 lim c0 pA1 na1 pB nb pOut mem with
         | none => none
         | some (i', c', mem1) =>
           let hi1 := Frame.set hi sIdx i' hsI hhi
           have hsz1 : hi1.size = hi.size := Frame.set_size hi sIdx i' hsI hhi
           have hsCarry1 : Frame.SlotOk hi1 sCarry := by
             unfold Frame.SlotOk; rw [hsz1]; exact hsC
           let hi2 := Frame.set hi1 sCarry c' hsCarry1 (hsz1 ▸ hhi)
           some (hi2, mem1)
       else
         match runLimbKernelRaw op kA srcB.kind i0 lim c0 pA1 na1 pB nb pOut mem with
         | none => none
         | some (i', c', mem1) =>
           if i0 < lim then
             let hi1 := Frame.set hi sIdx i' hsI hhi
             have hsz1 : hi1.size = hi.size := Frame.set_size hi sIdx i' hsI hhi
             have hsCarry1 : Frame.SlotOk hi1 sCarry := by
               unfold Frame.SlotOk; rw [hsz1]; exact hsC
             let hi2 := Frame.set hi1 sCarry c' hsCarry1 (hsz1 ▸ hhi)
             some (hi2, mem1)
           else some (hi, mem1)
     match srcB with
     | .zero => runCore pA na 0 0
     | .uncond ptrB =>
       @dite _ (ptrB.toNat * 8 + 7 < hi.size) (decLimbSlotOk hi ptrB hhi)
         (fun hpB => runCore pA na (Frame.get hi ptrB hpB hhi) 0) (fun _ => none)
     | .cond ptrB lenB =>
       @dite _ (ptrB.toNat * 8 + 7 < hi.size) (decLimbSlotOk hi ptrB hhi)
         (fun hpB =>
           @dite _ (lenB.toNat * 8 + 7 < hi.size) (decLimbSlotOk hi lenB hhi)
             (fun hlB => runCore pA na (Frame.get hi ptrB hpB hhi) (Frame.get hi lenB hlB hhi))
             (fun _ => none)) (fun _ => none)) = some (hi', mem') := by
  unfold limbReadSrcPtrHi at h
  dsimp only at h ⊢
  cases srcB with
  | zero =>
    dsimp only at h ⊢
    exact execLimbKernelHiLin_body_ok hsI hsL hsC hsO pA na 0 0 h
  | uncond pB =>
    dsimp only at h ⊢
    by_cases hpB : pB.toNat * 8 + 7 < hi.size
    · rw [dite_eq_left hpB] at h; rw [dite_eq_left hpB]
      dsimp only at h ⊢
      exact execLimbKernelHiLin_body_ok hsI hsL hsC hsO pA na (Frame.get hi pB hpB hhi) 0 h
    · rw [dite_eq_right hpB] at h; dsimp only at h; cases h
  | cond pB lB =>
    dsimp only at h ⊢
    by_cases hpB : pB.toNat * 8 + 7 < hi.size
    · rw [dite_eq_left hpB] at h; rw [dite_eq_left hpB]
      by_cases hlB : lB.toNat * 8 + 7 < hi.size
      · rw [dite_eq_left hlB] at h; rw [dite_eq_left hlB]
        dsimp only at h ⊢
        exact execLimbKernelHiLin_body_ok hsI hsL hsC hsO pA na
          (Frame.get hi pB hpB hhi) (Frame.get hi lB hlB hhi) h
      · rw [dite_eq_right hlB] at h; dsimp only at h; cases h
    · rw [dite_eq_right hpB] at h; dsimp only at h; cases h

public theorem execLimbKernelHiLin_ok_eq {desc : LimbKernelDesc}
    {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    (h : execLimbKernelHiLin desc hi mem hhi = .ok () hi' mem') :
    execLimbKernelHi desc hi mem hhi = some (hi', mem') := by
  rcases desc with ⟨op, srcA, srcB, sOut, sIdx, sLim, sCarry, hdrOff, bodyOff, exitOff, isRot⟩
  unfold execLimbKernelHiLin at h
  unfold execLimbKernelHi
  by_cases hsI : sIdx.toNat * 8 + 7 < hi.size
  · rw [dite_eq_left hsI] at h; rw [dite_eq_left hsI]
    by_cases hsL : sLim.toNat * 8 + 7 < hi.size
    · rw [dite_eq_left hsL] at h; rw [dite_eq_left hsL]
      by_cases hsC : sCarry.toNat * 8 + 7 < hi.size
      · rw [dite_eq_left hsC] at h; rw [dite_eq_left hsC]
        by_cases hsO : sOut.toNat * 8 + 7 < hi.size
        · rw [dite_eq_left hsO] at h; rw [dite_eq_left hsO]
          unfold limbReadSrcPtrHi at h
          cases srcA with
          | zero =>
            dsimp only at h ⊢
            exact execLimbKernelHiLin_stepB_ok hsI hsL hsC hsO 0 0 h
          | uncond pA =>
            dsimp only at h ⊢
            by_cases hpA : pA.toNat * 8 + 7 < hi.size
            · rw [dite_eq_left hpA] at h; rw [dite_eq_left hpA]
              exact execLimbKernelHiLin_stepB_ok hsI hsL hsC hsO (Frame.get hi pA hpA hhi) 0 h
            · rw [dite_eq_right hpA] at h; dsimp only at h; cases h
          | cond pA lA =>
            dsimp only at h ⊢
            by_cases hpA : pA.toNat * 8 + 7 < hi.size
            · rw [dite_eq_left hpA] at h; rw [dite_eq_left hpA]
              by_cases hlA : lA.toNat * 8 + 7 < hi.size
              · rw [dite_eq_left hlA] at h; rw [dite_eq_left hlA]
                exact execLimbKernelHiLin_stepB_ok hsI hsL hsC hsO
                  (Frame.get hi pA hpA hhi) (Frame.get hi lA hlA hhi) h
              · rw [dite_eq_right hlA] at h; dsimp only at h; cases h
            · rw [dite_eq_right hpA] at h; dsimp only at h; cases h
        · rw [dite_eq_right hsO] at h; cases h
      · rw [dite_eq_right hsC] at h; cases h
    · rw [dite_eq_right hsL] at h; cases h
  · rw [dite_eq_right hsI] at h; cases h

/-! ## 3. Symbolic Loop Recognizer & Decidable Validator -/

/-- Symbolic value tracked within a single loop body iteration. -/
inductive SymVal where
  | unk
  | init (s : Slot)
  | zero
  | byteOff (sIdx : Slot)
  | ptrOff (base sIdx : Slot)
  | limbOf (src : LimbSrc)
  | condBool (len sIdx : Slot)
  | carryLo
  | carryHi
  | nextIdx (sIdx : Slot)
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Symbolic state accumulated while walking a single loop iteration. -/
structure SymState where
  slots : Array SymVal
  written : Array Bool
  arithDone : Bool
  stored : Bool
  arithOp : Option CarryOp
  srcA? : Option LimbSrc
  srcB? : Option LimbSrc
  sOut? : Option Slot
  sCarry? : Option Slot
  loadsDone : Array LimbSrc
  deriving DecidableEq, Repr, BEq

/-- Initial symbolic state at loop body entry (`slots[s] = .init s`, optional `hCmp` dirty). -/
def initSymState (ns : Nat) (hCmp? : Option Slot) : SymState :=
  let slots := Array.ofFn (n := ns) fun s => SymVal.init (UInt16.ofNat s.val)
  let written0 := Array.replicate ns false
  let written := match hCmp? with
    | none => written0
    | some hc => if hc.toNat < ns then written0.set! hc.toNat true else written0
  let slots := match hCmp? with
    | none => slots
    | some hc => if hc.toNat < ns then slots.set! hc.toNat .unk else slots
  { slots := slots
    written := written
    arithDone := false
    stored := false
    arithOp := none
    srcA? := none
    srcB? := none
    sOut? := none
    sCarry? := none
    loadsDone := #[] }

/-- Write symbolic value `v` to slot `d` and record `d` as written. -/
def SymState.setSlot (st : SymState) (d : Slot) (v : SymVal) : Option SymState :=
  if d.toNat < st.slots.size && st.slots.size == st.written.size then
    some { st with
      slots := st.slots.set! d.toNat v
      written := st.written.set! d.toNat true }
  else
    none

/-- Interpret a limb source argument (`zero` or `limbOf src`) in `st`. -/
def symLimbArg? (st : SymState) (s : Slot) : Option LimbSrc :=
  match st.slots.getD s.toNat .unk with
  | .zero => some .zero
  | .limbOf src => some src
  | _ => none

/-- Step one straight-line instruction inside the loop body (or diamond arm), given
header index slot `sIdx` and current diamond condition length `condLen?`.
Returns `none` if the instruction is invalid or breaks kernel invariants. -/
def stepSymSimple (sIdx : Slot) (condLen? : Option Slot) (st : SymState) (ins : Instr) :
    Option SymState :=
  match ins with
  | .mov d a =>
    if a.toNat < st.slots.size then
      st.setSlot d (st.slots.getD a.toNat .unk)
    else none
  | .movI d imm =>
    if imm == 0 then st.setSlot d .zero
    else none
  | .shlI d a imm mask =>
    if imm == 3 && mask == 0xffffffffffffffff then
      if st.slots.getD a.toNat .unk == .init sIdx then st.setSlot d (.byteOff sIdx)
      else none
    else none
  | .mulI d a imm mask =>
    if imm == 8 && mask == 0xffffffffffffffff then
      if st.slots.getD a.toNat .unk == .init sIdx then st.setSlot d (.byteOff sIdx)
      else none
    else none
  | .addM d a b mask =>
    if mask == 0xffffffffffffffff then
      let va := st.slots.getD a.toNat .unk
      let vb := st.slots.getD b.toNat .unk
      match va, vb with
      | .init base, .byteOff si =>
        if si == sIdx then st.setSlot d (.ptrOff base sIdx) else none
      | .byteOff si, .init base =>
        if si == sIdx then st.setSlot d (.ptrOff base sIdx) else none
      | _, _ => none
    else none
  | .ld8 d addr mask =>
    if !st.stored && mask == 0xffffffffffffffff then
      match st.slots.getD addr.toNat .unk with
      | .ptrOff base si =>
        if si == sIdx then
          let src : LimbSrc := match condLen? with
            | none => .uncond base
            | some len => .cond base len
          let st' := { st with loadsDone := st.loadsDone.push src }
          st'.setSlot d (.limbOf src)
        else none
      | _ => none
    else none
  | .cmp op d a b mask =>
    if condLen?.isNone && op == 2 && mask == 0 then
      match st.slots.getD a.toNat .unk, st.slots.getD b.toNat .unk with
      | .init si, .init len =>
        if si == sIdx then st.setSlot d (.condBool len sIdx) else none
      | _, _ => none
    else none
  | .addc dLo dHi a b cin bits mask =>
    if !st.stored && !st.arithDone && dLo != dHi && bits == 64 && mask == 0xffffffffffffffff then
      match symLimbArg? st a, symLimbArg? st b, st.slots.getD cin.toNat .unk with
      | some sA, some sB, .init cSlot =>
        let st1 := { st with
          arithDone := true
          arithOp := some .add
          srcA? := some sA
          srcB? := some sB
          sCarry? := some cSlot }
        match st1.setSlot dLo .carryLo with
        | none => none
        | some st2 => st2.setSlot dHi .carryHi
      | _, _, _ => none
    else none
  | .subb dLo dHi a b cin mask =>
    if !st.stored && !st.arithDone && dLo != dHi && mask == 0xffffffffffffffff then
      match symLimbArg? st a, symLimbArg? st b, st.slots.getD cin.toNat .unk with
      | some sA, some sB, .init cSlot =>
        let st1 := { st with
          arithDone := true
          arithOp := some .sub
          srcA? := some sA
          srcB? := some sB
          sCarry? := some cSlot }
        match st1.setSlot dLo .carryLo with
        | none => none
        | some st2 => st2.setSlot dHi .carryHi
      | _, _, _ => none
    else none
  | .st8 src addr =>
    if !st.stored && st.arithDone then
      match st.slots.getD src.toNat .unk, st.slots.getD addr.toNat .unk with
      | .carryLo, .ptrOff sOut si =>
        if si == sIdx then some { st with stored := true, sOut? := some sOut } else none
      | _, _ => none
    else none
  | .addI d a imm mask =>
    if imm == 1 && mask == 0xffffffffffffffff then
      if st.slots.getD a.toNat .unk == .init sIdx then st.setSlot d (.nextIdx sIdx) else none
    else none
  | _ => none

/-- Join two symbolic slot values across a conditional diamond `(i < len ? vT : vF)`. -/
def joinSymVal (len : Slot) (vT vF : SymVal) : SymVal :=
  if vT == vF then vT
  else match vT, vF with
    | .limbOf (.cond ptr l), .zero =>
      if l == len then .limbOf (.cond ptr len) else .unk
    | .limbOf (.uncond ptr), .zero =>
      .limbOf (.cond ptr len)
    | _, _ => .unk

/-- Merge true/false arm symbolic states at diamond confluence.
Both arms must not mutate memory or execute `addc`/`subb`. -/
def mergeSymStates (len : Slot) (stT stF : SymState) : Option SymState :=
  if stT.stored || stF.stored || stT.arithDone || stF.arithDone ||
      stT.slots.size != stF.slots.size || stT.written.size != stF.written.size ||
      stT.arithOp != stF.arithOp || stT.srcA? != stF.srcA? ||
      stT.srcB? != stF.srcB? || stT.sOut? != stF.sOut? || stT.sCarry? != stF.sCarry? then
    none
  else
    let ns := stT.slots.size
    let slots := Array.ofFn (n := ns) fun k =>
      joinSymVal len (stT.slots.getD k.val .unk) (stF.slots.getD k.val .unk)
    let written := Array.ofFn (n := ns) fun k =>
      stT.written.getD k.val false || stF.written.getD k.val false
    some { stT with
      slots := slots
      written := written
      loadsDone := stT.loadsDone ++ stF.loadsDone }

/-- Scan the first arm of a diamond straight-line until `.jmp mergePc`, yielding
`(mergeOff, stArm1)`. Only valid inside `(cur .. slice.size)` without branches/stores. -/
def scanArmUntilJmp (fnEntry : Nat) (slice : Array Instr) (sIdx condLen : Slot)
    (armKind : Bool) : Nat → Nat → SymState → Option (Nat × SymState)
  | 0, _, _ => none
  | fuel + 1, cur, st =>
    match slice[cur]? with
    | none => none
    | some (.jmp mergePc) =>
      if fnEntry ≤ mergePc.toNat then
        let mOff := mergePc.toNat - fnEntry
        if mOff < slice.size && cur < mOff then some (mOff, st) else none
      else none
    | some ins =>
      match stepSymSimple sIdx (if armKind then some condLen else none) st ins with
      | none => none
      | some st' => scanArmUntilJmp fnEntry slice sIdx condLen armKind fuel (cur + 1) st'

/-- Scan the second arm of a diamond straight-line from `cur` to `mergeOff` (allowing either
explicit `.jmp mergePc` or direct fallthrough at `cur == mergeOff`). -/
def scanArmToMerge (fnEntry : Nat) (slice : Array Instr) (sIdx condLen : Slot)
    (armKind : Bool) (mergeOff : Nat) : Nat → Nat → SymState → Option SymState
  | 0, _, _ => none
  | fuel + 1, cur, st =>
    if cur == mergeOff then some st
    else if cur < mergeOff then
      match slice[cur]? with
      | none => none
      | some (.jmp mergePc) =>
        if fnEntry ≤ mergePc.toNat && mergePc.toNat - fnEntry == mergeOff then some st
        else none
      | some ins =>
        match stepSymSimple sIdx (if armKind then some condLen else none) st ins with
        | none => none
        | some st' => scanArmToMerge fnEntry slice sIdx condLen armKind mergeOff fuel (cur + 1) st'
    else
      none

/-- Inspect whether `ins` initiates a `i < len` diamond branch inside the body.
Returns `(lenSlot, firstIsTrue, secondStartOff)`. -/
def matchDiamondBranch? (fnEntry codeLen : Nat) (sIdx : Slot) (st : SymState) (ins : Instr) :
    Option (Slot × Bool × Nat) :=
  match ins with
  | .jult a b truePc =>
    if st.slots.getD a.toNat .unk == .init sIdx && fnEntry ≤ truePc.toNat then
      match st.slots.getD b.toNat .unk with
      | .init len =>
        let tOff := truePc.toNat - fnEntry
        if tOff < codeLen then some (len, false, tOff) else none
      | _ => none
    else none
  | .juge a b falsePc =>
    if st.slots.getD a.toNat .unk == .init sIdx && fnEntry ≤ falsePc.toNat then
      match st.slots.getD b.toNat .unk with
      | .init len =>
        let fOff := falsePc.toNat - fnEntry
        if fOff < codeLen then some (len, true, fOff) else none
      | _ => none
    else none
  | .jnz cSlot truePc =>
    match st.slots.getD cSlot.toNat .unk with
    | .condBool len si =>
      if si == sIdx && fnEntry ≤ truePc.toNat then
        let tOff := truePc.toNat - fnEntry
        if tOff < codeLen then some (len, false, tOff) else none
      else none
    | _ => none
  | _ => none

/-- Walk a full loop body starting at `cur = bodyOff` until either `.jmp stopOff`
(`stopAtExact = false`, unrotated) or `cur == stopOff` (`stopAtExact = true`, rotated),
handling straight-line segments and read-only conditional limb diamonds. -/
def evalLoopBody (fnEntry : Nat) (slice : Array Instr) (sIdx : Slot) (stopOff : Nat)
    (stopAtExact : Bool := false) : Nat → Nat → SymState → Option SymState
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
      match matchDiamondBranch? fnEntry slice.size sIdx st ins with
      | some (len, firstIsTrue, secondOff) =>
        let firstOff := cur + 1
        if !st.stored && !st.arithDone && firstOff < secondOff then
          match scanArmUntilJmp fnEntry slice sIdx len firstIsTrue slice.size firstOff st with
          | none => none
          | some (mergeOff, st1) =>
            match scanArmToMerge fnEntry slice sIdx len (!firstIsTrue)
                mergeOff slice.size secondOff st with
            | none => none
            | some st2 =>
              let stT := if firstIsTrue then st1 else st2
              let stF := if firstIsTrue then st2 else st1
              match mergeSymStates len stT stF with
              | none => none
              | some stM => evalLoopBody fnEntry slice sIdx stopOff stopAtExact fuel mergeOff stM
        else
          none
      | none =>
        match stepSymSimple sIdx none st ins with
        | none => none
        | some st' => evalLoopBody fnEntry slice sIdx stopOff stopAtExact fuel (cur + 1) st'

/-- Loop header signature decoded at `hdr`: `(sIdx, sLim, hCmp?, bodyOff, exitOff)`. -/
structure HeaderInfo where
  sIdx : Slot
  sLim : Slot
  hCmp? : Option Slot
  bodyOff : Nat
  exitOff : Nat
  deriving DecidableEq, Repr, BEq

/-- Recognize a loop header at offset `hdr` (`jult`, `cmp 2 + jnz`, or `juge`). -/
def matchHeader? (fnEntry : Nat) (slice : Array Instr) (hdr : Nat) : Option HeaderInfo :=
  match slice[hdr]? with
  | some (.jult sIdx sLim bodyPc) =>
    if fnEntry ≤ bodyPc.toNat then
      let bodyOff := bodyPc.toNat - fnEntry
      let exitOff := hdr + 1
      if sIdx != sLim && bodyOff < slice.size && exitOff < slice.size && bodyOff != hdr then
        some { sIdx := sIdx, sLim := sLim, hCmp? := none, bodyOff := bodyOff, exitOff := exitOff }
      else none
    else none
  | some (.juge sIdx sLim exitPc) =>
    if fnEntry ≤ exitPc.toNat then
      let exitOff := exitPc.toNat - fnEntry
      let bodyOff := hdr + 1
      if sIdx != sLim && bodyOff < slice.size && exitOff < slice.size && bodyOff != hdr then
        some { sIdx := sIdx, sLim := sLim, hCmp? := none, bodyOff := bodyOff, exitOff := exitOff }
      else none
    else none
  | some (.cmp 2 hCmp sIdx sLim 0) =>
    match slice[hdr + 1]? with
    | some (.jnz cSlot bodyPc) =>
      if cSlot == hCmp && hCmp != sIdx && hCmp != sLim && fnEntry ≤ bodyPc.toNat then
        let bodyOff := bodyPc.toNat - fnEntry
        let exitOff := hdr + 2
        if sIdx != sLim && bodyOff < slice.size && exitOff < slice.size && bodyOff != hdr then
          some { sIdx := sIdx, sLim := sLim, hCmp? := some hCmp
                 bodyOff := bodyOff, exitOff := exitOff }
        else none
      else none
    | _ => none
  | _ => none

/-- Verify a `LimbSrc`'s pointer/length slots are unwritten invariant slots (`< ns`). -/
def limbSrcInvariant (src : LimbSrc) (written : Array Bool) (ns : Nat) : Bool :=
  match src with
  | .zero => true
  | .uncond ptr => ptr.toNat < ns && !(written.getD ptr.toNat false)
  | .cond ptr len =>
    ptr.toNat < ns && len.toNat < ns &&
      !(written.getD ptr.toNat false) && !(written.getD len.toNat false)

/-- Check that every active `ld8` performed in the loop matches either `srcA` or `srcB`. -/
def loadsMatchSources (loads : Array LimbSrc) (srcA srcB : LimbSrc) : Bool :=
  allBelow loads.size fun k =>
    let l := loads.getD k .zero
    l == srcA || l == srcB

/-- Check that `st` and `hinfo` satisfy all slot-disjointness, invariance, liveness, and
instruction-range conditions for a sound `LimbKernelDesc`. -/
def validateLimbResult (fn : FnInfo) (liveIn : Array (Array Bool))
    (hdr : Nat) (hinfo : HeaderInfo) (st : SymState) : Option LimbKernelDesc :=
  let ns := fn.numSlots.toNat
  if ns == 0 || 65536 < ns || !st.arithDone || !st.stored then none
  else
    match st.arithOp, st.srcA?, st.srcB?, st.sOut?, st.sCarry? with
    | some op, some srcA, some srcB, some sOut, some sCarry =>
      let sIdx := hinfo.sIdx
      let sLim := hinfo.sLim
      let hdrLive := liveIn.getD hdr #[]
      let exitLive := liveIn.getD hinfo.exitOff #[]
      let hCmpOk := match hinfo.hCmp? with
        | none => true
        | some hc => hc != sIdx && hc != sCarry && hc != sLim && hc.toNat < ns
      if sIdx != sCarry && sOut.toNat < ns && sCarry.toNat < ns &&
          sIdx.toNat < ns && sLim.toNat < ns && hCmpOk &&
          hdrLive.size == ns && exitLive.size == ns && st.written.size == ns &&
          !(st.written.getD sLim.toNat false) && !(st.written.getD sOut.toNat false) &&
          limbSrcInvariant srcA st.written ns && limbSrcInvariant srcB st.written ns &&
          st.slots.getD sIdx.toNat .unk == .nextIdx sIdx &&
          st.slots.getD sCarry.toNat .unk == .carryHi &&
          loadsMatchSources st.loadsDone srcA srcB &&
          allBelow ns (fun v =>
            !(st.written.getD v false) || v == sIdx.toNat || v == sCarry.toNat ||
              (!(hdrLive.getD v false) && !(exitLive.getD v false))) then
        some { op := op, srcA := srcA, srcB := srcB, sOut := sOut,
               sIdx := sIdx, sLim := sLim, sCarry := sCarry,
               headerOff := hdr, bodyOff := hinfo.bodyOff, exitOff := hinfo.exitOff }
      else none
    | _, _, _, _, _ => none

/-- Rotated (bottom-tested / `do ... while`) loop latch descriptor. -/
structure RotLatchInfo where
  sIdx : Slot
  sLim : Slot
  nIdx : Slot
  hCmp? : Option Slot
  bodyOff : Nat
  latchOff : Nat
  backOff : Nat
  exitOff : Nat
  isIncJlt : Bool
  exitBridge : Bool
  deriving DecidableEq, Repr, BEq

/-- Walk up to `fuel` `mov` instructions followed by `.jmp tgtPc`, returning `(tgtOff, st')`. -/
def scanMovBridge (fnEntry : Nat) (slice : Array Instr) :
    Nat → Nat → SymState → Option (Nat × SymState)
  | 0, _, _ => none
  | fuel + 1, cur, st =>
    match slice[cur]? with
    | some (.jmp tgtPc) =>
      if fnEntry ≤ tgtPc.toNat then
        let tOff := tgtPc.toNat - fnEntry
        if tOff < slice.size then some (tOff, st) else none
      else none
    | some (.mov d a) =>
      if a.toNat < st.slots.size then
        match st.setSlot d (st.slots.getD a.toNat .unk) with
        | none => none
        | some st' => scanMovBridge fnEntry slice fuel (cur + 1) st'
      else none
    | _ => none

/-- Syntactic version of `scanMovBridge` returning only `tgtOff` for `matchRotLatch?`. -/
def scanMovBridgeTarget (fnEntry : Nat) (slice : Array Instr) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, cur =>
    match slice[cur]? with
    | some (.jmp tgtPc) =>
      if fnEntry ≤ tgtPc.toNat then
        let tOff := tgtPc.toNat - fnEntry
        if tOff < slice.size then some tOff else none
      else none
    | some (.mov _ _) => scanMovBridgeTarget fnEntry slice fuel (cur + 1)
    | _ => none

/-- Match a rotated loop latch at `latch` whose backedge targets `hdr` (`hdr ≤ latch`). -/
def matchRotLatch? (fnEntry : Nat) (slice : Array Instr) (hdr latch : Nat) :
    Option RotLatchInfo :=
  if hdr ≤ latch then
    match slice[latch]? with
    | some (.incjlt sIdx sLim bodyPc) =>
      if fnEntry ≤ bodyPc.toNat && bodyPc.toNat - fnEntry == hdr &&
          sIdx != sLim && latch + 1 < slice.size then
        some { sIdx := sIdx, sLim := sLim, nIdx := sIdx, hCmp? := none,
               bodyOff := hdr, latchOff := latch, backOff := hdr, exitOff := latch + 1,
               isIncJlt := true, exitBridge := false }
      else none
    | some (.cmp 2 hCmp nIdx sLim 0) =>
      if 0 < latch && latch + 2 < slice.size && hCmp != sLim then
        match slice[latch - 1]?, slice[latch + 1]? with
        | some (.addI nIdx0 sIdx 1 0xffffffffffffffff), some (.jnz jSlot backPc) =>
          if nIdx0 == nIdx && jSlot == hCmp && sIdx != sLim &&
              hCmp != sIdx && fnEntry ≤ backPc.toNat then
            let backOff := backPc.toNat - fnEntry
            if backOff < slice.size &&
                scanMovBridgeTarget fnEntry slice 6 backOff == some hdr then
              let (exitOff, exitBridge) :=
                match scanMovBridgeTarget fnEntry slice 6 (latch + 2) with
                | some eo => (eo, true)
                | none => (latch + 2, false)
              some { sIdx := sIdx, sLim := sLim, nIdx := nIdx, hCmp? := some hCmp,
                     bodyOff := hdr, latchOff := latch, backOff := backOff,
                     exitOff := exitOff, isIncJlt := false, exitBridge := exitBridge }
            else none
          else none
        | _, _ => none
      else none
    | _ => none
  else none

/-- Search offsets `[cur .. slice.size)` for the first matching rotated latch targeting `hdr`. -/
def findRotLatchAux (fnEntry : Nat) (slice : Array Instr) (hdr : Nat) :
    Nat → Nat → Option RotLatchInfo
  | 0, _ => none
  | fuel + 1, cur =>
    match matchRotLatch? fnEntry slice hdr cur with
    | some linfo => some linfo
    | none => findRotLatchAux fnEntry slice hdr fuel (cur + 1)

/-- Step the rotated latch symbolically, returning `(stBack, stExit)` after checking
index increment / comparison and bridge moves on both backedge and exit paths. -/
def stepRotLatchSym (fnEntry : Nat) (slice : Array Instr) (linfo : RotLatchInfo)
    (st : SymState) : Option (SymState × SymState) :=
  if linfo.isIncJlt then
    if st.slots.getD linfo.sIdx.toNat .unk == .init linfo.sIdx then
      match st.setSlot linfo.sIdx (.nextIdx linfo.sIdx) with
      | none => none
      | some stNext => some (stNext, stNext)
    else none
  else
    match linfo.hCmp? with
    | none => none
    | some hc =>
      if st.slots.getD linfo.nIdx.toNat .unk == .nextIdx linfo.sIdx then
        match st.setSlot hc .unk with
        | none => none
        | some stCmp =>
          match scanMovBridge fnEntry slice 6 linfo.backOff stCmp with
          | none => none
          | some (bTgt, stBack) =>
            if bTgt != linfo.bodyOff then none
            else if linfo.exitBridge then
              match scanMovBridge fnEntry slice 6 (linfo.latchOff + 2) stCmp with
              | none => none
              | some (eTgt, stExit) =>
                if eTgt == linfo.exitOff then some (stBack, stExit) else none
            else
              some (stBack, stCmp)
      else none

/-- Validate symbolic states `(stBack, stExit)` for a rotated loop starting at `hdr`. -/
def validateLimbResultRot (fn : FnInfo) (liveIn : Array (Array Bool)) (hdr : Nat)
    (linfo : RotLatchInfo) (stBack stExit : SymState) : Option LimbKernelDesc :=
  let ns := fn.numSlots.toNat
  if ns == 0 || 65536 < ns || !stBack.arithDone || !stBack.stored ||
      !stExit.arithDone || !stExit.stored then
    none
  else
    match stBack.arithOp, stBack.srcA?, stBack.srcB?, stBack.sOut?, stBack.sCarry? with
    | some op, some srcA, some srcB, some sOut, some sCarry =>
      let sIdx := linfo.sIdx
      let sLim := linfo.sLim
      let hdrLive := liveIn.getD hdr #[]
      let exitLive := liveIn.getD linfo.exitOff #[]
      let hCmpOk := match linfo.hCmp? with
        | none => true
        | some hc => hc != sIdx && hc != sCarry && hc != sLim && hc.toNat < ns
      if sIdx != sCarry && sIdx != sLim && sOut.toNat < ns && sCarry.toNat < ns &&
          sIdx.toNat < ns && sLim.toNat < ns && hCmpOk &&
          hdrLive.size == ns && exitLive.size == ns &&
          stBack.written.size == ns && stExit.written.size == ns &&
          !(stBack.written.getD sLim.toNat false) && !(stBack.written.getD sOut.toNat false) &&
          !(stExit.written.getD sLim.toNat false) && !(stExit.written.getD sOut.toNat false) &&
          limbSrcInvariant srcA stBack.written ns && limbSrcInvariant srcB stBack.written ns &&
          limbSrcInvariant srcA stExit.written ns && limbSrcInvariant srcB stExit.written ns &&
          stBack.slots.getD sIdx.toNat .unk == .nextIdx sIdx &&
          stBack.slots.getD sCarry.toNat .unk == .carryHi &&
          (stExit.slots.getD sIdx.toNat .unk == .nextIdx sIdx ||
            !(exitLive.getD sIdx.toNat false)) &&
          (stExit.slots.getD sCarry.toNat .unk == .carryHi ||
            !(exitLive.getD sCarry.toNat false)) &&
          loadsMatchSources stBack.loadsDone srcA srcB &&
          allBelow ns (fun v =>
            !(stBack.written.getD v false) || v == sIdx.toNat || v == sCarry.toNat ||
              (!(hdrLive.getD v false) && !(exitLive.getD v false))) &&
          allBelow ns (fun v =>
            !(stExit.written.getD v false) || v == sIdx.toNat || v == sCarry.toNat ||
              !(exitLive.getD v false)) then
        some { op := op, srcA := srcA, srcB := srcB, sOut := sOut,
               sIdx := sIdx, sLim := sLim, sCarry := sCarry,
               headerOff := hdr, bodyOff := linfo.bodyOff, exitOff := linfo.exitOff,
               isRotated := true }
      else none
    | _, _, _, _, _ => none

/-- Decidable recognizer & validator for a candidate loop header at offset `hdr` inside `fn`
(supports both top-tested unrotated loops and bottom-tested rotated loops). -/
def checkLimbKernelAt (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (hdr : Nat) : Option LimbKernelDesc :=
  let _ := fns
  let ns := fn.numSlots.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size then none
  else
    let unrot? :=
      match matchHeader? fn.entry.toNat slice hdr with
      | none => none
      | some hinfo =>
        let initSt := initSymState ns hinfo.hCmp?
        match evalLoopBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size
            hinfo.bodyOff initSt with
        | none => none
        | some st => validateLimbResult fn liveIn hdr hinfo st
    match unrot? with
    | some desc => some desc
    | none =>
      match findRotLatchAux fn.entry.toNat slice hdr (slice.size - hdr) hdr with
      | none => none
      | some linfo =>
        let initSt := initSymState ns none
        match evalLoopBody fn.entry.toNat slice linfo.sIdx linfo.latchOff true
            slice.size hdr initSt with
        | none => none
        | some stBody =>
          match stepRotLatchSym fn.entry.toNat slice linfo stBody with
          | none => none
          | some (stBack, stExit) => validateLimbResultRot fn liveIn hdr linfo stBack stExit

/-- Fast linear filter checking whether an instruction is a carry/borrow op (`addc`/`subb`).
Functions without any carry/borrow instruction cannot contain a valid `LimbKernelDesc`. -/
@[inline] def isCarryInstr : Instr → Bool
  | .addc .. | .subb .. => true
  | _ => false

/-- Discover and validate all counted carry-chain limb kernels in function `fn`.
Computes verified liveness hints via `Fuse.computeLiveHints` / `Fuse.checkFnLive`. -/
def recognizeFnLimbKernels (P : Prog) (fn : FnInfo) : Array LimbKernelDesc :=
  let slice := extractSlice P.code fn
  if !slice.any isCarryInstr then #[]
  else
    let liveIn := computeLiveHints P.fns fn slice
    if !checkFnLive P.fns fn slice liveIn then #[]
    else
      Id.run do
        let mut acc : Array LimbKernelDesc := #[]
        for hdr in [:slice.size] do
          match checkLimbKernelAt P.fns fn slice liveIn hdr with
          | none => pure ()
          | some desc => acc := acc.push desc
        return acc

/-- Discover and validate all counted carry-chain limb kernels across program `P`.
Each entry pairs `(fnIdx, desc)`. -/
def recognizeProgLimbKernels (P : Prog) : Array (Nat × LimbKernelDesc) :=
  Id.run do
    let mut acc : Array (Nat × LimbKernelDesc) := #[]
    for fnIdx in [:P.fns.size] do
      let fn := P.fns[fnIdx]!
      let ks := recognizeFnLimbKernels P fn
      for d in ks do
        acc := acc.push (fnIdx, d)
    return acc

/-- Optional CFG check: verify no instruction before `bodyOff` (other than `headerOff` /
`headerOff + 1`) targets an offset strictly inside `(bodyOff, slice.size)` reachable inside
the body. Useful when replacing a whole loop with a macro-op in `Pack64VM`. -/
def checkKernelNoInteriorTargets (fn : FnInfo) (slice : Array Instr)
    (desc : LimbKernelDesc) : Bool :=
  let bodyStart := desc.bodyOff
  allBelow slice.size fun k =>
    let ins := slice.getD k .trap
    match instrTgt? ins with
    | none => true
    | some tgt =>
      if fn.entry.toNat ≤ tgt.toNat then
        let off := tgt.toNat - fn.entry.toNat
        if k < bodyStart && k != desc.headerOff && k + 1 != desc.headerOff + 2 then
          off ≤ bodyStart
        else true
      else true

end

end LeanQbe.T.FastInterp
