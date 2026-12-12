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
# Generic Verified `Leb128Kernel` Varint Decoder & Recognizer (`LeanQbe.T.FastInterp.Leb128Kernel`)

Standalone M1-clean specification, pure-Lean `ByteArray` varint decoder (`scanLeb128U64`,
`scanLeb128I64`, `decodeZigZag64`) with a 1-byte fast path and bounded multi-byte continuation up
to 64-bit (`maxShift ≤ 70`), and structural IR pattern recognizer/validator for both:
- Unrotated (top-tested) LEB128 byte loops (`jeq`/`juge` bounds check at loop header)
- Rotated (do-while / `IrPrepass`) LEB128 byte loops (`ld1` at header, continuation block on
  `jtst b 0x80`)
- Optional standard SLEB128 sign-extension tail (`signExt = true`)

With `O(1)` runtime guards (bounds-safe per-byte memory checks and shift-wrap check), falling
through safely (`none`) to standard bytecode execution on any guard failure.
-/

namespace LeanQbe.T.FastInterp

set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false

public section

/-! ## 1. Kernel Descriptor & Outcome Types -/

/-- Outcome branch taken upon exiting a `Leb128Kernel` loop. -/
inductive Leb128Exit where
  /-- Varint decoded cleanly (terminating byte had continuation bit `0x80` clear). -/
  | done
  /-- Hit buffer end (`ptr == end` / `ptr ≥ end`) or shift-limit overflow (`sh + 7 ≥ maxShift`). -/
  | fail
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Pure result of scanning one LEB128 varint from `ByteArray`. -/
structure Leb128Result where
  exit : Leb128Exit
  ptr : UInt64
  acc : UInt64
  sh : UInt64
  lastByte : UInt8
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Verified LEB128 varint-loop descriptor for a function `fn`.
- Unrotated (`isRotated = false`): from `fnEntry + headerOff`, checks `ptrAtEnd` before each
  byte load; reads bytes accumulating `(b &&& 0x7f) <<< sh` into `sAcc` while `(b &&& 0x80) != 0`
  and `sh + 7 < maxShift`. Exits to `fnEntry + doneOff` (with optional SLEB128 sign-extension
  if `signExt = true`) or `fnEntry + failOff`.
- Rotated (`isRotated = true`): reads the first byte unconditionally at `fnEntry + headerOff`,
  and checks shift limit + `ptrAtEnd` in the continuation block at `fnEntry + contOff`. -/
structure Leb128KernelDesc where
  sPtr : Slot
  sEnd : Slot
  sAcc : Slot
  sSh : Slot
  sByte : Slot
  sLo : Slot
  sTmp : Slot
  maxShift : UInt64
  ptrCmpGe : Bool := false
  isRotated : Bool := false
  signExt : Bool := false
  zeroInit : Bool := false
  headerOff : Nat
  contOff : Nat
  doneOff : Nat
  failOff : Nat
  deriving DecidableEq, Repr, Inhabited

end

@[expose] public section
deriving instance BEq for Leb128KernelDesc
end

public section

/-- Target exit offset for a `Leb128KernelDesc` given an exit outcome. -/
@[expose, inline] def Leb128KernelDesc.exitOff (d : Leb128KernelDesc) : Leb128Exit → Nat
  | .done => d.doneOff
  | .fail => d.failOff

/-! ## 2. Pure-Lean LEB128 Decoder (`USize`-Indexed Hot Path + Multi-Byte Continuation) -/

/-- Buffer-end comparison matching `jeq sPtr sEnd fail` (`ptrCmpGe = false`) or
`juge sPtr sEnd fail` (`ptrCmpGe = true`). -/
@[expose, inline] def leb128AtEnd (ptrCmpGe : Bool) (ptr endPtr : UInt64) : Bool :=
  if ptrCmpGe then decide (endPtr ≤ ptr) else ptr == endPtr

/-- `UInt64` byte length of `mem`, compiled as unboxed `(uint64_t)lean_sarray_size(mem)`. -/
@[always_inline] def memU64Size (mem : @& ByteArray) : UInt64 :=
  mem.usize.toUInt64

private theorem memU64Size_toNat {mem : ByteArray} (hmem : mem.size < USize.size) :
    (memU64Size mem).toNat = mem.size := by
  have husz : mem.usize.toNat = mem.size := by
    rw [ByteArray.usize, USize.toNat_ofNat']
    exact Nat.mod_eq_of_lt hmem
  change mem.usize.toUInt64.toNat = mem.size
  rw [USize.toNat_toUInt64, husz]

private theorem ptr_uget_bound {mem : ByteArray} (hmem : mem.size < USize.size)
    {ptr : UInt64} (hlt : ptr < memU64Size mem) :
    ptr.toUSize.toNat < mem.size ∧ ptr.toUSize.toNat = ptr.toNat := by
  have hltNat : ptr.toNat < (memU64Size mem).toNat := hlt
  have hltMem : ptr.toNat < mem.size := by rw [← memU64Size_toNat hmem]; exact hltNat
  have husz : ptr.toUSize.toNat = ptr.toNat := by
    rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (Nat.lt_trans hltMem hmem)]
  exact ⟨by omega, husz⟩

private theorem uget_eq_getElem {mem : ByteArray} {u : USize} {h1 : u.toNat < mem.size}
    {i : Nat} (hi : u.toNat = i) (h2 : i < mem.size) :
    mem.uget u h1 = mem[i]'h2 := by
  subst hi
  rfl

/-- Pure-`USize` slot-in-bounds predicate `s.toUSize * 8 + 7 < hiSz` (zero boxed `Nat`). -/
@[always_inline] private def slotByteOkU (hiSz : USize) (s : Slot) : Bool :=
  s.toUSize * 8 + 7 < hiSz

private theorem slotByteOkU_iff {hi : ByteArray} (hhi : hi.size < USize.size) (s : Slot) :
    slotByteOkU hi.usize s = true ↔ s.toNat * 8 + 7 < hi.size := by
  have h16 : s.toNat < 2 ^ 16 := s.toNat_lt
  have hsLt : s.toNat < USize.size := Nat.lt_of_lt_of_le (by omega) USize.le_size
  have hmulLt : s.toNat * 8 < USize.size := Nat.lt_of_lt_of_le (by omega) USize.le_size
  have haddLt : s.toNat * 8 + 7 < USize.size := Nat.lt_of_lt_of_le (by omega) USize.le_size
  have h8lt : 8 < USize.size := Nat.lt_of_lt_of_le (by omega) USize.le_size
  have h7lt : 7 < USize.size := Nat.lt_of_lt_of_le (by omega) USize.le_size
  have hsu : s.toUSize.toNat = s.toNat := UInt16.toNat_toUSize s
  have h8 : (8 : USize).toNat = 8 := by rw [USize.toNat_ofNat, Nat.mod_eq_of_lt h8lt]
  have h7 : (7 : USize).toNat = 7 := by rw [USize.toNat_ofNat, Nat.mod_eq_of_lt h7lt]
  have hmul : (s.toUSize * 8).toNat = s.toNat * 8 := by
    rw [USize.toNat_mul, hsu, h8, Nat.mod_eq_of_lt hmulLt]
  have hadd : (s.toUSize * 8 + 7).toNat = s.toNat * 8 + 7 := by
    rw [USize.toNat_add, hmul, h7, Nat.mod_eq_of_lt haddLt]
  have hhiu : hi.usize.toNat = hi.size := by
    rw [ByteArray.usize, USize.toNat_ofNat']
    exact Nat.mod_eq_of_lt hhi
  unfold slotByteOkU
  simp only [decide_eq_true_eq, USize.lt_iff_toNat_lt, hadd, hhiu]

/-- Single continuation byte step for LEB128 decoding using `ByteArray.uget` (zero boxed `Nat`,
zero result allocation). Calls `onExit` on termination/overflow/EOF, `onNone ()` on out-of-bounds,
or `onCont ptr' acc' sh'` to continue. -/
@[always_inline] def withLeb128Step {α : Type}
    (mem : @& ByteArray) (memSz : UInt64) (hmemSz : memSz = memU64Size mem)
    (hmem : mem.size < USize.size) (endPtr maxShift : UInt64) (ptrCmpGe : Bool)
    (onNone : Unit → α) (onExit : Leb128Exit → UInt64 → UInt64 → UInt64 → UInt8 → α)
    (ptr acc sh : UInt64) (onCont : UInt64 → UInt64 → UInt64 → α) : α :=
  if leb128AtEnd ptrCmpGe ptr endPtr then
    onExit .fail ptr acc sh 0
  else if hlt : ptr < memSz then
    have hbd := ptr_uget_bound hmem (hmemSz ▸ hlt)
    let b := mem.uget ptr.toUSize hbd.1
    let ptr' := ptr + 1
    let acc' := acc ||| ((b.toUInt64 &&& 0x7f) <<< sh)
    if (b &&& 0x80) == 0 then
      onExit .done ptr' acc' sh b
    else
      let sh' := sh + 7
      if sh' < maxShift then
        onCont ptr' acc' sh'
      else
        onExit .fail ptr' acc' sh' b
  else
    onNone ()

/-- Three composed inline LEB128 continuation steps via `withLeb128Step`. -/
@[always_inline] private def withLeb128Step3 {α : Type}
    (mem : @& ByteArray) (memSz : UInt64) (hmemSz : memSz = memU64Size mem)
    (hmem : mem.size < USize.size) (endPtr maxShift : UInt64) (ptrCmpGe : Bool)
    (onNone : Unit → α) (onExit : Leb128Exit → UInt64 → UInt64 → UInt64 → UInt8 → α)
    (ptr acc sh : UInt64) (onCont : UInt64 → UInt64 → UInt64 → α) : α :=
  withLeb128Step mem memSz hmemSz hmem endPtr maxShift ptrCmpGe onNone onExit ptr acc sh
    fun p1 a1 s1 =>
      withLeb128Step mem memSz hmemSz hmem endPtr maxShift ptrCmpGe onNone onExit p1 a1 s1
        fun p2 a2 s2 =>
          withLeb128Step mem memSz hmemSz hmem endPtr maxShift ptrCmpGe onNone onExit p2 a2 s2
            onCont

/-- `USize`-indexed LEB128 continuation loop (zero boxed `Nat` arithmetic, zero
`lean_byte_array_fget`). -/
@[expose] def scanLeb128ContUSize (mem : @& ByteArray) (memSz : UInt64)
    (hmemSz : memSz = memU64Size mem) (hmem : mem.size < USize.size)
    (ptr endPtr acc sh maxShift : UInt64) (ptrCmpGe : Bool)
    (rem : USize) : Option Leb128Result :=
  if h0 : rem == 0 then none
  else
    withLeb128Step mem memSz hmemSz hmem endPtr maxShift ptrCmpGe
      (fun _ => none)
      (fun ex p a s b => some { exit := ex, ptr := p, acc := a, sh := s, lastByte := b })
      ptr acc sh
      (fun ptr' acc' sh' =>
        scanLeb128ContUSize mem memSz hmemSz hmem ptr' endPtr acc' sh' maxShift ptrCmpGe
          (rem - 1))
termination_by rem.toNat
decreasing_by
  have hne : rem ≠ 0 := by simpa using h0
  have hpos : 0 < rem.toNat := Nat.pos_of_ne_zero fun hz => hne (USize.toNat_inj.mp hz)
  have h1lt : 1 < USize.size := Nat.lt_of_lt_of_le (by omega) USize.le_size
  have h1 : (1 : USize).toNat = 1 := by rw [USize.toNat_ofNat, Nat.mod_eq_of_lt h1lt]
  have hle : (1 : USize) ≤ rem := by rw [USize.le_iff_toNat_le, h1]; exact hpos
  rw [USize.toNat_sub_of_le _ _ hle, h1]
  omega

/-- Cold mathematical fallback for `scanLeb128Cont` when `¬ (mem.size < USize.size ∧ rem <
USize.size)` (unreachable on 64-bit runtime buffers and bounded `rem = 10`). -/
@[expose, noinline] def scanLeb128ContLarge (mem : @& ByteArray)
    (ptr endPtr acc sh maxShift : UInt64) (ptrCmpGe : Bool) : Nat → Option Leb128Result
  | 0 => none
  | rem + 1 =>
    if leb128AtEnd ptrCmpGe ptr endPtr then
      some { exit := .fail, ptr := ptr, acc := acc, sh := sh, lastByte := 0 }
    else if h : ptr.toNat < mem.size then
      let b := mem[ptr.toNat]'h
      let ptr' := ptr + 1
      let acc' := acc ||| ((b.toUInt64 &&& 0x7f) <<< sh)
      if (b &&& 0x80) == 0 then
        some { exit := .done, ptr := ptr', acc := acc', sh := sh, lastByte := b }
      else
        let sh' := sh + 7
        if sh' < maxShift then
          scanLeb128ContLarge mem ptr' endPtr acc' sh' maxShift ptrCmpGe rem
        else
          some { exit := .fail, ptr := ptr', acc := acc', sh := sh', lastByte := b }
    else none

private theorem withLeb128Step_map {α β : Type} (f : α → β)
    (mem : ByteArray) (memSz : UInt64) (hmemSz : memSz = memU64Size mem)
    (hmem : mem.size < USize.size) (endPtr maxShift : UInt64) (ptrCmpGe : Bool)
    (onNone : Unit → α) (onExit : Leb128Exit → UInt64 → UInt64 → UInt64 → UInt8 → α)
    (ptr acc sh : UInt64) (onCont : UInt64 → UInt64 → UInt64 → α) :
    f (withLeb128Step mem memSz hmemSz hmem endPtr maxShift ptrCmpGe onNone onExit ptr acc sh
        onCont) =
      withLeb128Step mem memSz hmemSz hmem endPtr maxShift ptrCmpGe
        (fun _ => f (onNone ())) (fun ex p a s b => f (onExit ex p a s b)) ptr acc sh
        (fun p a s => f (onCont p a s)) := by
  unfold withLeb128Step
  split
  · rfl
  · split
    · dsimp only
      split <;> first | rfl | (split <;> rfl)
    · rfl

private theorem withLeb128Step3_map {α β : Type} (f : α → β)
    (mem : ByteArray) (memSz : UInt64) (hmemSz : memSz = memU64Size mem)
    (hmem : mem.size < USize.size) (endPtr maxShift : UInt64) (ptrCmpGe : Bool)
    (onNone : Unit → α) (onExit : Leb128Exit → UInt64 → UInt64 → UInt64 → UInt8 → α)
    (ptr acc sh : UInt64) (onCont : UInt64 → UInt64 → UInt64 → α) :
    f (withLeb128Step3 mem memSz hmemSz hmem endPtr maxShift ptrCmpGe onNone onExit ptr acc sh
        onCont) =
      withLeb128Step3 mem memSz hmemSz hmem endPtr maxShift ptrCmpGe
        (fun _ => f (onNone ())) (fun ex p a s b => f (onExit ex p a s b)) ptr acc sh
        (fun p a s => f (onCont p a s)) := by
  unfold withLeb128Step3
  rw [withLeb128Step_map f]
  congr 1; funext p1 a1 s1
  rw [withLeb128Step_map f]
  congr 1; funext p2 a2 s2
  exact withLeb128Step_map f _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem scanLeb128ContUSize_eq_large_aux (mem : ByteArray) (memSz : UInt64)
    (hmemSz : memSz = memU64Size mem) (hmem : mem.size < USize.size)
    (endPtr maxShift : UInt64) (ptrCmpGe : Bool) :
    ∀ (n : Nat) (rem : USize) (ptr acc sh : UInt64), rem.toNat = n →
      scanLeb128ContUSize mem memSz hmemSz hmem ptr endPtr acc sh maxShift ptrCmpGe rem =
        scanLeb128ContLarge mem ptr endPtr acc sh maxShift ptrCmpGe n
  | 0, rem, ptr, acc, sh, hrem => by
    have hrz : rem = 0 := USize.toNat_inj.mp hrem
    subst hrz
    unfold scanLeb128ContUSize scanLeb128ContLarge
    simp
  | n + 1, rem, ptr, acc, sh, hrem => by
    have hne : rem ≠ 0 := fun h => by subst h; simp at hrem
    have hpos : 0 < rem.toNat := by omega
    have h1lt : 1 < USize.size := Nat.lt_of_lt_of_le (by omega) USize.le_size
    have h1 : (1 : USize).toNat = 1 := by rw [USize.toNat_ofNat, Nat.mod_eq_of_lt h1lt]
    have hle : (1 : USize) ≤ rem := by rw [USize.le_iff_toNat_le, h1]; exact hpos
    have hsub : (rem - 1).toNat = n := by
      have : (rem - 1).toNat = rem.toNat - 1 := by
        rw [USize.toNat_sub_of_le _ _ hle, h1]
      omega
    unfold scanLeb128ContUSize
    simp only [beq_iff_eq, hne, ↓reduceDIte]
    unfold withLeb128Step scanLeb128ContLarge
    split
    · rfl
    · have hm : memSz.toNat = mem.size := by rw [hmemSz, memU64Size_toNat hmem]
      by_cases hltNat : ptr.toNat < mem.size
      · have hlt : ptr < memSz := by
          change ptr.toNat < memSz.toNat; rw [hm]; exact hltNat
        simp only [hlt, hltNat, ↓reduceDIte]
        have hbd := ptr_uget_bound hmem (hmemSz ▸ hlt)
        rw [uget_eq_getElem hbd.2 hltNat]
        split
        · rfl
        · split
          · exact scanLeb128ContUSize_eq_large_aux mem memSz hmemSz hmem endPtr maxShift ptrCmpGe
              n (rem - 1) _ _ _ hsub
          · rfl
      · have hnlt : ¬ ptr < memSz := fun h =>
          hltNat (by change ptr.toNat < memSz.toNat at h; rw [hm] at h; exact h)
        simp only [hnlt, hltNat, ↓reduceDIte]

private theorem scanLeb128ContUSize_eq_large (mem : ByteArray) (memSz : UInt64)
    (hmemSz : memSz = memU64Size mem) (hmem : mem.size < USize.size)
    (ptr endPtr acc sh maxShift : UInt64) (ptrCmpGe : Bool) (rem : USize) :
    scanLeb128ContUSize mem memSz hmemSz hmem ptr endPtr acc sh maxShift ptrCmpGe rem =
      scanLeb128ContLarge mem ptr endPtr acc sh maxShift ptrCmpGe rem.toNat :=
  scanLeb128ContUSize_eq_large_aux mem memSz hmemSz hmem endPtr maxShift ptrCmpGe
    rem.toNat rem ptr acc sh rfl

/-- Bounded multi-byte LEB128 continuation loop starting after the 1-byte fast path.
With `maxShift ≤ 70` and `sh < maxShift`, `rem = 10` is strictly sufficient for all 64-bit
varints (at most 10 continuation bytes). Returns `none` iff an in-loop byte read is out of
bounds (causing safe fallthrough to bytecode trap). -/
@[expose] def scanLeb128Cont (mem : @& ByteArray) (ptr endPtr acc sh maxShift : UInt64)
    (ptrCmpGe : Bool) (rem : Nat) : Option Leb128Result :=
  if h : mem.size < USize.size ∧ rem < USize.size then
    scanLeb128ContUSize mem (memU64Size mem) rfl h.1 ptr endPtr acc sh maxShift ptrCmpGe
      (USize.ofNat rem)
  else
    scanLeb128ContLarge mem ptr endPtr acc sh maxShift ptrCmpGe rem

private theorem scanLeb128Cont_eq_large (mem : ByteArray) (ptr endPtr acc sh maxShift : UInt64)
    (ptrCmpGe : Bool) (rem : Nat) :
    scanLeb128Cont mem ptr endPtr acc sh maxShift ptrCmpGe rem =
      scanLeb128ContLarge mem ptr endPtr acc sh maxShift ptrCmpGe rem := by
  unfold scanLeb128Cont
  split
  · rename_i h
    rw [scanLeb128ContUSize_eq_large, USize.toNat_ofNat', Nat.mod_eq_of_lt h.2]
  · rfl

private theorem withLeb128Step_some_eq_contSucc {mem : ByteArray} {memSz : UInt64}
    (hmemSz : memSz = memU64Size mem) (hmem : mem.size < USize.size)
    (ptr endPtr acc sh maxShift : UInt64) (ptrCmpGe : Bool) (rem : Nat)
    (cont : UInt64 → UInt64 → UInt64 → Option Leb128Result)
    (hcont : ∀ p a s, s < maxShift →
      cont p a s = scanLeb128ContLarge mem p endPtr a s maxShift ptrCmpGe rem) :
    withLeb128Step mem memSz hmemSz hmem endPtr maxShift ptrCmpGe
      (fun _ => none)
      (fun ex p a s b => some { exit := ex, ptr := p, acc := a, sh := s, lastByte := b })
      ptr acc sh cont =
      scanLeb128ContLarge mem ptr endPtr acc sh maxShift ptrCmpGe (rem + 1) := by
  unfold withLeb128Step scanLeb128ContLarge
  split
  · rfl
  · have hm : memSz.toNat = mem.size := by rw [hmemSz, memU64Size_toNat hmem]
    by_cases hltNat : ptr.toNat < mem.size
    · have hlt : ptr < memSz := by
        change ptr.toNat < memSz.toNat; rw [hm]; exact hltNat
      simp only [hlt, hltNat, ↓reduceDIte]
      have hbd := ptr_uget_bound hmem (hmemSz ▸ hlt)
      rw [uget_eq_getElem hbd.2 hltNat]
      split
      · rfl
      · split
        · rename_i hsh; exact hcont _ _ _ hsh
        · rfl
    · have hnlt : ¬ ptr < memSz := fun h =>
        hltNat (by change ptr.toNat < memSz.toNat at h; rw [hm] at h; exact h)
      simp only [hnlt, hltNat, ↓reduceDIte]

private theorem withLeb128Step3_some_eq_contAdd3 {mem : ByteArray} {memSz : UInt64}
    (hmemSz : memSz = memU64Size mem) (hmem : mem.size < USize.size)
    (ptr endPtr acc sh maxShift : UInt64) (ptrCmpGe : Bool) (rem : Nat)
    (cont : UInt64 → UInt64 → UInt64 → Option Leb128Result)
    (hcont : ∀ p a s, s < maxShift →
      cont p a s = scanLeb128ContLarge mem p endPtr a s maxShift ptrCmpGe rem) :
    withLeb128Step3 mem memSz hmemSz hmem endPtr maxShift ptrCmpGe
      (fun _ => none)
      (fun ex p a s b => some { exit := ex, ptr := p, acc := a, sh := s, lastByte := b })
      ptr acc sh cont =
      scanLeb128ContLarge mem ptr endPtr acc sh maxShift ptrCmpGe (rem + 3) := by
  unfold withLeb128Step3
  apply withLeb128Step_some_eq_contSucc hmemSz hmem ptr endPtr acc sh maxShift ptrCmpGe (rem + 2)
  intro p1 a1 s1 _
  apply withLeb128Step_some_eq_contSucc hmemSz hmem p1 endPtr a1 s1 maxShift ptrCmpGe (rem + 1)
  intro p2 a2 s2 _
  exact withLeb128Step_some_eq_contSucc hmemSz hmem p2 endPtr a2 s2 maxShift ptrCmpGe rem cont hcont

private theorem scanLeb128ContLarge_fuel_eq {mem : ByteArray} {ptr endPtr acc sh maxShift : UInt64}
    {ptrCmpGe : Bool} {rem1 rem2 : Nat}
    (hmax : maxShift ≤ 70) (hsh : sh < maxShift)
    (hf1 : maxShift.toNat ≤ sh.toNat + 7 * rem1)
    (hf2 : maxShift.toNat ≤ sh.toNat + 7 * rem2) :
    scanLeb128ContLarge mem ptr endPtr acc sh maxShift ptrCmpGe rem1 =
      scanLeb128ContLarge mem ptr endPtr acc sh maxShift ptrCmpGe rem2 := by
  have hmaxN : maxShift.toNat ≤ 70 := hmax
  induction rem1 generalizing rem2 ptr acc sh with
  | zero =>
    have hshN : sh.toNat < maxShift.toNat := hsh
    omega
  | succ r1 ih =>
    have hshN : sh.toNat < maxShift.toNat := hsh
    cases rem2 with
    | zero => omega
    | succ r2 =>
      unfold scanLeb128ContLarge
      split
      · rfl
      · split
        · dsimp only
          split
          · rfl
          · split
            · rename_i hlt
              have hadd : (sh + 7).toNat = sh.toNat + 7 := by
                rw [UInt64.toNat_add, show (7 : UInt64).toNat = 7 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              exact ih hlt (by rw [hadd]; omega) (by rw [hadd]; omega)
            · rfl
        · rfl

/-- Zero-alloc CPS core for `scanLeb128U64` on `mem.size < USize.size`:
unrolls all 9 possible 64-bit continuation steps via `withLeb128Step3` + `ByteArray.uget`,
eliminating both boxed `Nat` indexing and intermediate `Option Leb128Result` heap allocations. -/
@[always_inline] private def withScanLeb128U64USize {α : Type}
    (mem : @& ByteArray) (memSz : UInt64) (hmemSz : memSz = memU64Size mem)
    (hmem : mem.size < USize.size)
    (ptr endPtr acc sh maxShift : UInt64) (ptrCmpGe isRotated : Bool)
    (onNone : Unit → α) (onExit : Leb128Exit → UInt64 → UInt64 → UInt64 → UInt8 → α) : α :=
  if maxShift ≤ 70 && sh ≤ 0xfffffffffffffff8 then
    if !isRotated && leb128AtEnd ptrCmpGe ptr endPtr then
      onExit .fail ptr acc sh 0
    else if hlt0 : ptr < memSz then
      have hbd0 := ptr_uget_bound hmem (hmemSz ▸ hlt0)
      let b0 := mem.uget ptr.toUSize hbd0.1
      let ptr1 := ptr + 1
      let acc1 := acc ||| ((b0.toUInt64 &&& 0x7f) <<< sh)
      if (b0 &&& 0x80) == 0 then
        onExit .done ptr1 acc1 sh b0
      else
        let sh1 := sh + 7
        if sh1 < maxShift then
          withLeb128Step3 mem memSz hmemSz hmem endPtr maxShift ptrCmpGe onNone onExit ptr1 acc1
            sh1 fun p4 a4 s4 =>
            withLeb128Step3 mem memSz hmemSz hmem endPtr maxShift ptrCmpGe onNone onExit p4 a4 s4
              fun p7 a7 s7 =>
                withLeb128Step3 mem memSz hmemSz hmem endPtr maxShift ptrCmpGe onNone onExit p7 a7
                  s7 fun _ _ _ => onNone ()
        else
          onExit .fail ptr1 acc1 sh1 b0
    else onNone ()
  else onNone ()

private theorem withScanLeb128U64USize_map {α β : Type} (f : α → β)
    (mem : ByteArray) (memSz : UInt64) (hmemSz : memSz = memU64Size mem)
    (hmem : mem.size < USize.size)
    (ptr endPtr acc sh maxShift : UInt64) (ptrCmpGe isRotated : Bool)
    (onNone : Unit → α) (onExit : Leb128Exit → UInt64 → UInt64 → UInt64 → UInt8 → α) :
    f (withScanLeb128U64USize mem memSz hmemSz hmem ptr endPtr acc sh maxShift
        ptrCmpGe isRotated onNone onExit) =
      withScanLeb128U64USize mem memSz hmemSz hmem ptr endPtr acc sh maxShift
        ptrCmpGe isRotated (fun _ => f (onNone ())) (fun ex p a s b => f (onExit ex p a s b)) := by
  unfold withScanLeb128U64USize
  split
  · split
    · rfl
    · split
      · dsimp only
        split
        · rfl
        · split
          · rw [withLeb128Step3_map f]
            congr 1; funext p4 a4 s4
            rw [withLeb128Step3_map f]
            congr 1; funext p7 a7 s7
            exact withLeb128Step3_map f _ _ _ _ _ _ _ _ _ _ _ _ _
          · rfl
      · rfl
  · rfl

/-- Cold mathematical fallback for `scanLeb128U64` when `¬ (mem.size < USize.size)`. -/
@[noinline] private def scanLeb128U64Large (mem : @& ByteArray)
    (ptr endPtr acc sh maxShift : UInt64)
    (ptrCmpGe isRotated : Bool) : Option Leb128Result :=
  if maxShift ≤ 70 && sh ≤ 0xfffffffffffffff8 then
    if !isRotated && leb128AtEnd ptrCmpGe ptr endPtr then
      some { exit := .fail, ptr := ptr, acc := acc, sh := sh, lastByte := 0 }
    else if h0 : ptr.toNat < mem.size then
      let b0 := mem[ptr.toNat]'h0
      let ptr1 := ptr + 1
      let acc1 := acc ||| ((b0.toUInt64 &&& 0x7f) <<< sh)
      if (b0 &&& 0x80) == 0 then
        some { exit := .done, ptr := ptr1, acc := acc1, sh := sh, lastByte := b0 }
      else
        let sh1 := sh + 7
        if sh1 < maxShift then
          scanLeb128ContLarge mem ptr1 endPtr acc1 sh1 maxShift ptrCmpGe 10
        else
          some { exit := .fail, ptr := ptr1, acc := acc1, sh := sh1, lastByte := b0 }
    else none
  else none

private theorem withScanLeb128U64USize_some_eq_large (mem : ByteArray)
    (hmem : mem.size < USize.size)
    (ptr endPtr acc sh maxShift : UInt64) (ptrCmpGe isRotated : Bool) :
    withScanLeb128U64USize mem (memU64Size mem) rfl hmem ptr endPtr acc sh maxShift
      ptrCmpGe isRotated (fun _ => none)
      (fun ex p a s b => some { exit := ex, ptr := p, acc := a, sh := s, lastByte := b }) =
      scanLeb128U64Large mem ptr endPtr acc sh maxShift ptrCmpGe isRotated := by
  unfold withScanLeb128U64USize scanLeb128U64Large
  split
  · rename_i hcond
    have hmax : maxShift ≤ 70 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.1
    have hsh : sh ≤ 0xfffffffffffffff8 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.2
    split
    · rfl
    · have hm : (memU64Size mem).toNat = mem.size := memU64Size_toNat hmem
      by_cases hltNat : ptr.toNat < mem.size
      · have hlt : ptr < memU64Size mem := by
          change ptr.toNat < (memU64Size mem).toNat; rw [hm]; exact hltNat
        simp only [hlt, hltNat, ↓reduceDIte]
        have hbd := ptr_uget_bound hmem hlt
        rw [uget_eq_getElem hbd.2 hltNat]
        split
        · rfl
        · split
          · rename_i hsh1
            let acc1 := acc ||| (((mem[ptr.toNat]'hltNat).toUInt64 &&& 0x7f) <<< sh)
            have hstep9 :
                withLeb128Step3 mem (memU64Size mem) rfl hmem endPtr maxShift ptrCmpGe
                  (fun _ => none)
                  (fun ex p a s b =>
                    some { exit := ex, ptr := p, acc := a, sh := s, lastByte := b })
                  (ptr + 1) acc1 (sh + 7)
                  (fun p4 a4 s4 =>
                    withLeb128Step3 mem (memU64Size mem) rfl hmem endPtr maxShift ptrCmpGe
                      (fun _ => none)
                      (fun ex p a s b =>
                        some { exit := ex, ptr := p, acc := a, sh := s, lastByte := b })
                      p4 a4 s4
                      (fun p7 a7 s7 =>
                        withLeb128Step3 mem (memU64Size mem) rfl hmem endPtr maxShift ptrCmpGe
                          (fun _ => none)
                          (fun ex p a s b =>
                            some { exit := ex, ptr := p, acc := a, sh := s, lastByte := b })
                          p7 a7 s7 (fun _ _ _ => none))) =
                  scanLeb128ContLarge mem (ptr + 1) endPtr acc1 (sh + 7) maxShift ptrCmpGe 9 := by
              apply withLeb128Step3_some_eq_contAdd3 rfl hmem (ptr + 1) endPtr acc1 (sh + 7)
                maxShift ptrCmpGe 6
              intro p4 a4 s4 _
              apply withLeb128Step3_some_eq_contAdd3 rfl hmem p4 endPtr a4 s4 maxShift ptrCmpGe 3
              intro p7 a7 s7 _
              exact withLeb128Step3_some_eq_contAdd3 rfl hmem p7 endPtr a7 s7 maxShift ptrCmpGe 0
                (fun _ _ _ => none) (fun _ _ _ _ => rfl)
            rw [hstep9]
            have hshAdd : (sh + 7).toNat = sh.toNat + 7 := by
              have hshN : sh.toNat ≤ 0xfffffffffffffff8 := hsh
              rw [UInt64.toNat_add, show (7 : UInt64).toNat = 7 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hmaxN : maxShift.toNat ≤ 70 := hmax
            exact scanLeb128ContLarge_fuel_eq hmax hsh1
              (by rw [hshAdd]; omega) (by rw [hshAdd]; omega)
          · rfl
      · have hnlt : ¬ ptr < memU64Size mem := fun h =>
          hltNat (by change ptr.toNat < (memU64Size mem).toNat at h; rw [hm] at h; exact h)
        simp only [hnlt, hltNat, ↓reduceDIte]
  · rfl

/-- Generic pure-Lean unsigned LEB128 byte-loop decoder (`scanLeb128U64`).
Features a branch-light 1-byte fast path for single-byte varints (`b0 < 0x80`) and unrolled
`USize`-indexed continuation (`maxShift ≤ 70`).
Returns `none` iff any runtime guard (`maxShift ≤ 70`, `sh ≤ 2^64 - 8`, or byte in-bounds)
fails, allowing safe fallthrough to standard bytecode execution. -/
@[inline] def scanLeb128U64 (mem : @& ByteArray) (ptr endPtr acc sh maxShift : UInt64)
    (ptrCmpGe isRotated : Bool) : Option Leb128Result :=
  if hmem : mem.size < USize.size then
    withScanLeb128U64USize mem (memU64Size mem) rfl hmem ptr endPtr acc sh maxShift
      ptrCmpGe isRotated (fun _ => none)
      (fun ex p a s b => some { exit := ex, ptr := p, acc := a, sh := s, lastByte := b })
  else
    scanLeb128U64Large mem ptr endPtr acc sh maxShift ptrCmpGe isRotated

private theorem withScanLeb128U64USize_eq {α : Type}
    {mem : ByteArray} (hmem : mem.size < USize.size)
    (ptr endPtr acc sh maxShift : UInt64) (ptrCmpGe isRotated : Bool)
    (onNone : Unit → α) (onExit : Leb128Exit → UInt64 → UInt64 → UInt64 → UInt8 → α) :
    withScanLeb128U64USize mem (memU64Size mem) rfl hmem ptr endPtr acc sh maxShift
      ptrCmpGe isRotated onNone onExit =
      match scanLeb128U64 mem ptr endPtr acc sh maxShift ptrCmpGe isRotated with
      | none => onNone ()
      | some r => onExit r.exit r.ptr r.acc r.sh r.lastByte := by
  let k : Option Leb128Result → α := fun
    | none => onNone ()
    | some r => onExit r.exit r.ptr r.acc r.sh r.lastByte
  have hscan : scanLeb128U64 mem ptr endPtr acc sh maxShift ptrCmpGe isRotated =
      withScanLeb128U64USize mem (memU64Size mem) rfl hmem ptr endPtr acc sh maxShift
        ptrCmpGe isRotated (fun _ => none)
        (fun ex p a s b => some { exit := ex, ptr := p, acc := a, sh := s, lastByte := b }) := by
    unfold scanLeb128U64
    exact dite_eq_left_of_eq_true (eq_true hmem)
  have hkNone : (fun _ : Unit => k none) = onNone := by funext u; cases u; rfl
  have hkExit :
      (fun ex p a s b => k (some { exit := ex, ptr := p, acc := a, sh := s, lastByte := b })) =
        onExit := rfl
  calc
    withScanLeb128U64USize mem (memU64Size mem) rfl hmem ptr endPtr acc sh maxShift
        ptrCmpGe isRotated onNone onExit
      = withScanLeb128U64USize mem (memU64Size mem) rfl hmem ptr endPtr acc sh maxShift
          ptrCmpGe isRotated (fun _ => k none)
          (fun ex p a s b =>
            k (some { exit := ex, ptr := p, acc := a, sh := s, lastByte := b })) := by
        rw [hkNone, hkExit]
    _ = k (withScanLeb128U64USize mem (memU64Size mem) rfl hmem ptr endPtr acc sh maxShift
          ptrCmpGe isRotated (fun _ => none)
          (fun ex p a s b => some { exit := ex, ptr := p, acc := a, sh := s, lastByte := b })) :=
        (withScanLeb128U64USize_map k mem (memU64Size mem) rfl hmem ptr endPtr acc sh maxShift
          ptrCmpGe isRotated (fun _ => none)
          (fun ex p a s b => some { exit := ex, ptr := p, acc := a, sh := s, lastByte := b })).symm
    _ = k (scanLeb128U64 mem ptr endPtr acc sh maxShift ptrCmpGe isRotated) := by rw [← hscan]

/-- Conditional scalar SLEB128 sign extension via continuation `k`, sharing exact semantics with
`applySleb128SignExt` without allocating an intermediate `Leb128Result`. -/
@[expose, always_inline] def withSlebExt {α : Type} (signExt : Bool) (ex : Leb128Exit)
    (acc sh : UInt64) (lastByte : UInt8) (k : UInt64 → UInt64 → α) : α :=
  match signExt, ex with
  | true, .done =>
    if (lastByte &&& 0x40) == 0 then k acc sh
    else
      let sh1 := sh + 7
      if sh1 < 64 then k (acc ||| (0xffffffffffffffff <<< sh1)) sh1
      else k acc sh1
  | _, _ => k acc sh

/-- Apply standard SLEB128 sign extension after the terminating byte (`lastByte`) when
bit 6 (`0x40`) is set and `sh + 7 < 64`. -/
@[expose, inline] def applySleb128SignExt (r : Leb128Result) : Leb128Result :=
  withSlebExt true r.exit r.acc r.sh r.lastByte fun acc' sh' =>
    { r with acc := acc', sh := sh' }

private theorem withSlebExt_eq {α : Type} (signExt : Bool) (r : Leb128Result)
    (k : UInt64 → UInt64 → α) :
    withSlebExt signExt r.exit r.acc r.sh r.lastByte k =
      let r' := if signExt then applySleb128SignExt r else r
      k r'.acc r'.sh := by
  rcases r with ⟨ex, ptr, acc, sh, lastByte⟩
  cases signExt <;> cases ex
  · rfl
  · rfl
  · dsimp only [↓reduceIte, applySleb128SignExt, withSlebExt]
    split <;> first | rfl | (split <;> rfl)
  · rfl

/-- Generic pure-Lean signed LEB128 (SLEB128) decoder (`scanLeb128I64`). -/
@[expose, inline] def scanLeb128I64 (mem : @& ByteArray) (ptr endPtr acc sh maxShift : UInt64)
    (ptrCmpGe isRotated : Bool) : Option Leb128Result :=
  match scanLeb128U64 mem ptr endPtr acc sh maxShift ptrCmpGe isRotated with
  | none => none
  | some r => some (applySleb128SignExt r)

/-- Standard Protobuf / LRAT ZigZag 64-bit signed decoding: `(u >>> 1) ^^^ -(u &&& 1)`. -/
@[inline] def decodeZigZag64 (u : UInt64) : UInt64 :=
  (u >>> 1) ^^^ ((0 : UInt64) - (u &&& 1))

/-- Standard Protobuf / LRAT ZigZag 64-bit signed encoding: `(s <<< 1) ^^^ (s >>> 63 ? ~0 : 0)`. -/
@[inline] def encodeZigZag64 (s : UInt64) : UInt64 :=
  (s <<< 1) ^^^ ((0 : UInt64) - (s >>> 63))

/-! ## 3. Concrete Flat-`ByteArray` & Abstract-Frame Execution -/

/-- Execute a `Leb128KernelDesc` directly on a concrete flat `ByteArray` register frame `hi` and
read-only linear memory `mem` (zero `List` allocation, matching `execMemKernelHi`'s interface).
Uses pure-`USize` slot bounds checks and `ByteArray.uget` with direct CPS exit updates so hot
inlined callers (`Pack64VMStep`) incur zero `Nat` boxing and zero intermediate heap allocations.
Returns `none` iff any required slot is out of bounds or any `O(1)` runtime guard fails;
otherwise returns `some (exit, hi')` (memory is never modified). -/
@[always_inline] def execLeb128KernelHi (desc : Leb128KernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : Option (Leb128Exit × ByteArray) :=
  if hmem : mem.size < USize.size then
    if hPtrU : slotByteOkU hi.usize desc.sPtr then
      if hEndU : slotByteOkU hi.usize desc.sEnd then
        if hAccU : slotByteOkU hi.usize desc.sAcc then
          if hShU : slotByteOkU hi.usize desc.sSh then
            have hPtr : desc.sPtr.toNat * 8 + 7 < hi.size :=
              (slotByteOkU_iff hhi desc.sPtr).mp hPtrU
            have hEnd : desc.sEnd.toNat * 8 + 7 < hi.size :=
              (slotByteOkU_iff hhi desc.sEnd).mp hEndU
            have hAcc : desc.sAcc.toNat * 8 + 7 < hi.size :=
              (slotByteOkU_iff hhi desc.sAcc).mp hAccU
            have hSh : desc.sSh.toNat * 8 + 7 < hi.size := (slotByteOkU_iff hhi desc.sSh).mp hShU
            let ptr0 := Frame.get hi desc.sPtr hPtr hhi
            let endPtr := Frame.get hi desc.sEnd hEnd hhi
            let acc0 := if desc.zeroInit then 0 else Frame.get hi desc.sAcc hAcc hhi
            let sh0 := if desc.zeroInit then 0 else Frame.get hi desc.sSh hSh hhi
            withScanLeb128U64USize mem (memU64Size mem) rfl hmem ptr0 endPtr acc0 sh0
              desc.maxShift desc.ptrCmpGe desc.isRotated (fun _ => none)
              fun ex ptrF accF shF lastB =>
                withSlebExt desc.signExt ex accF shF lastB fun accExt shExt =>
                  let hi1 := Frame.set hi desc.sPtr ptrF hPtr hhi
                  have hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sPtr ptrF hPtr hhi
                  have hhi1 : hi1.size < USize.size := by rw [hsz1]; exact hhi
                  have hAcc1 : desc.sAcc.toNat * 8 + 7 < hi1.size := by rw [hsz1]; exact hAcc
                  let hi2 := Frame.set hi1 desc.sAcc accExt hAcc1 hhi1
                  have hsz2 : hi2.size = hi.size := by
                    rw [Frame.set_size hi1 desc.sAcc accExt hAcc1 hhi1, hsz1]
                  have hhi2 : hi2.size < USize.size := by rw [hsz2]; exact hhi
                  have hSh2 : desc.sSh.toNat * 8 + 7 < hi2.size := by rw [hsz2]; exact hSh
                  let hi3 := Frame.set hi2 desc.sSh shExt hSh2 hhi2
                  some (ex, hi3)
          else none
        else none
      else none
    else none
  else none

/-- Zero-allocation linear flat-`ByteArray` executor for `Leb128KernelDesc` (`KernelLinOut`).
Uses `slotByteOkU` + `withScanLeb128U64USize` + `withSlebExt` while threading `hi` and `mem`
linearly (`0 lean_inc_ref`, `0 hi/mem COW`, `0 Option/Prod boxing`). -/
@[noinline] def execLeb128KernelHiLin (desc : @& Leb128KernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Leb128Exit :=
  if hmem : mem.size < USize.size then
    if hPtrU : slotByteOkU hi.usize desc.sPtr then
      if hEndU : slotByteOkU hi.usize desc.sEnd then
        if hAccU : slotByteOkU hi.usize desc.sAcc then
          if hShU : slotByteOkU hi.usize desc.sSh then
            have hPtr : desc.sPtr.toNat * 8 + 7 < hi.size :=
              (slotByteOkU_iff hhi desc.sPtr).mp hPtrU
            have hEnd : desc.sEnd.toNat * 8 + 7 < hi.size :=
              (slotByteOkU_iff hhi desc.sEnd).mp hEndU
            have hAcc : desc.sAcc.toNat * 8 + 7 < hi.size :=
              (slotByteOkU_iff hhi desc.sAcc).mp hAccU
            have hSh : desc.sSh.toNat * 8 + 7 < hi.size := (slotByteOkU_iff hhi desc.sSh).mp hShU
            let ptr0 := Frame.get hi desc.sPtr hPtr hhi
            let endPtr := Frame.get hi desc.sEnd hEnd hhi
            let acc0 := if desc.zeroInit then 0 else Frame.get hi desc.sAcc hAcc hhi
            let sh0 := if desc.zeroInit then 0 else Frame.get hi desc.sSh hSh hhi
            withScanLeb128U64USize mem (memU64Size mem) rfl hmem ptr0 endPtr acc0 sh0
              desc.maxShift desc.ptrCmpGe desc.isRotated (fun _ => .fallback hi mem)
              fun ex ptrF accF shF lastB =>
                withSlebExt desc.signExt ex accF shF lastB fun accExt shExt =>
                  let hi1 := Frame.set hi desc.sPtr ptrF hPtr hhi
                  have hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sPtr ptrF hPtr hhi
                  have hhi1 : hi1.size < USize.size := by rw [hsz1]; exact hhi
                  have hAcc1 : desc.sAcc.toNat * 8 + 7 < hi1.size := by rw [hsz1]; exact hAcc
                  let hi2 := Frame.set hi1 desc.sAcc accExt hAcc1 hhi1
                  have hsz2 : hi2.size = hi.size := by
                    rw [Frame.set_size hi1 desc.sAcc accExt hAcc1 hhi1, hsz1]
                  have hhi2 : hi2.size < USize.size := by rw [hsz2]; exact hhi
                  have hSh2 : desc.sSh.toNat * 8 + 7 < hi2.size := by rw [hsz2]; exact hSh
                  let hi3 := Frame.set hi2 desc.sSh shExt hSh2 hhi2
                  .ok ex hi3 mem
          else .fallback hi mem
        else .fallback hi mem
      else .fallback hi mem
    else .fallback hi mem
  else .fallback hi mem

private theorem execLeb128KernelHiLin_match (desc : Leb128KernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) :
    execLeb128KernelHiLin desc hi mem hhi =
      match execLeb128KernelHi desc hi mem hhi with
      | none => .fallback hi mem
      | some (ex, hi') => .ok ex hi' mem := by
  unfold execLeb128KernelHiLin execLeb128KernelHi
  by_cases hmem : mem.size < USize.size
  · simp only [hmem, ↓reduceDIte]
    by_cases hPtrU : slotByteOkU hi.usize desc.sPtr = true
    · simp only [hPtrU, ↓reduceDIte]
      by_cases hEndU : slotByteOkU hi.usize desc.sEnd = true
      · simp only [hEndU, ↓reduceDIte]
        by_cases hAccU : slotByteOkU hi.usize desc.sAcc = true
        · simp only [hAccU, ↓reduceDIte]
          by_cases hShU : slotByteOkU hi.usize desc.sSh = true
          · simp only [hShU, ↓reduceDIte]
            rw [withScanLeb128U64USize_eq hmem, withScanLeb128U64USize_eq hmem]
            cases scanLeb128U64 mem _ _ _ _ desc.maxShift desc.ptrCmpGe desc.isRotated with
            | none => rfl
            | some r =>
              dsimp only
              rw [withSlebExt_eq, withSlebExt_eq]
          · simp only [hShU, Bool.false_eq_true, ↓reduceDIte]
        · simp only [hAccU, Bool.false_eq_true, ↓reduceDIte]
      · simp only [hEndU, Bool.false_eq_true, ↓reduceDIte]
    · simp only [hPtrU, Bool.false_eq_true, ↓reduceDIte]
  · simp only [hmem, ↓reduceDIte]

public theorem execLeb128KernelHiLin_fallback_eq {desc : Leb128KernelDesc}
    {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    (h : execLeb128KernelHiLin desc hi mem hhi = .fallback hi' mem') :
    hi' = hi ∧ mem' = mem := by
  rw [execLeb128KernelHiLin_match] at h
  cases hx : execLeb128KernelHi desc hi mem hhi <;> simp only [hx] at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

private theorem scanLeb128U64_eq_large {mem : ByteArray} (hmem : mem.size < USize.size)
    (ptr endPtr acc sh maxShift : UInt64) (ptrCmpGe isRotated : Bool) :
    scanLeb128U64 mem ptr endPtr acc sh maxShift ptrCmpGe isRotated =
      scanLeb128U64Large mem ptr endPtr acc sh maxShift ptrCmpGe isRotated := by
  unfold scanLeb128U64
  simp only [hmem, ↓reduceDIte]
  exact withScanLeb128U64USize_some_eq_large mem hmem ptr endPtr acc sh maxShift ptrCmpGe isRotated

/-- Dependent CPS eliminator over `KernelLinOut Leb128Exit` (proof-only helper). -/
@[expose] def leb128LinOutDispatch {α : Type} (desc : Leb128KernelDesc)
    (o : KernelLinOut Leb128Exit)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat (desc.exitOff ex) ∧ o = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) → o = .fallback hi' mem' → α) : α :=
  @KernelLinOut.casesOn Leb128Exit (fun x => o = x → α) o
    (fun ex hi' mem' h => kOk (USize.ofNat (desc.exitOff ex)) hi' mem' ⟨ex, rfl, h⟩)
    (fun hi' mem' h => kFail hi' mem' h) rfl

private theorem leb128LinOutDispatch_okEx {α : Type} {desc : Leb128KernelDesc}
    {o : KernelLinOut Leb128Exit}
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat (desc.exitOff ex) ∧ o = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) → o = .fallback hi' mem' → α)
    {exitOffU : USize} {hi' mem' : ByteArray}
    (h : ∃ ex, exitOffU = USize.ofNat (desc.exitOff ex) ∧ o = .ok ex hi' mem') :
    kOk exitOffU hi' mem' h = leb128LinOutDispatch desc o kOk kFail := by
  rcases h with ⟨ex, rfl, ho⟩; subst ho; rfl

private theorem leb128LinOutDispatch_fallback {α : Type} {desc : Leb128KernelDesc}
    {o : KernelLinOut Leb128Exit}
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat (desc.exitOff ex) ∧ o = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) → o = .fallback hi' mem' → α)
    {hi' mem' : ByteArray} (h : o = .fallback hi' mem') :
    kFail hi' mem' h = leb128LinOutDispatch desc o kOk kFail := by
  subst h; rfl

@[always_inline] private def mkLeb128Out (desc : @& Leb128KernelDesc) (hi : ByteArray)
    (hhi : hi.size < USize.size)
    (hPtr : desc.sPtr.toNat * 8 + 7 < hi.size)
    (hAcc : desc.sAcc.toNat * 8 + 7 < hi.size)
    (hSh : desc.sSh.toNat * 8 + 7 < hi.size)
    (ptrF a s : UInt64) : ByteArray :=
  let hi1 := Frame.set hi desc.sPtr ptrF hPtr hhi
  have hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sPtr ptrF hPtr hhi
  have hhi1 : hi1.size < USize.size := hsz1 ▸ hhi
  have hAcc1 : desc.sAcc.toNat * 8 + 7 < hi1.size := hsz1 ▸ hAcc
  let hi2 := Frame.set hi1 desc.sAcc a hAcc1 hhi1
  have hsz2 : hi2.size = hi.size := (Frame.set_size hi1 desc.sAcc a hAcc1 hhi1).trans hsz1
  Frame.set hi2 desc.sSh s (by unfold Frame.SlotOk; rw [hsz2]; exact hSh) (hsz2 ▸ hhi)

@[always_inline] private def finishLeb128CPS {α : Type} (desc : @& Leb128KernelDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (hPtr : desc.sPtr.toNat * 8 + 7 < hi.size)
    (hAcc : desc.sAcc.toNat * 8 + 7 < hi.size)
    (hSh : desc.sSh.toNat * 8 + 7 < hi.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat (desc.exitOff ex) ∧
        execLeb128KernelHiLin desc hi mem hhi = .ok ex hi' mem') → α)
    (ex : Leb128Exit) (ptrF accF shF : UInt64) (lastB : UInt8)
    (hStep : ∀ (a s : UInt64),
      let r0 : Leb128Result := ⟨ex, ptrF, accF, shF, lastB⟩
      (a = (if desc.signExt then applySleb128SignExt r0 else r0).acc ∧
       s = (if desc.signExt then applySleb128SignExt r0 else r0).sh) →
      execLeb128KernelHiLin desc hi mem hhi =
        .ok ex (mkLeb128Out desc hi hhi hPtr hAcc hSh ptrF a s) mem) : α :=
  match hse : desc.signExt, ex with
  | true, .done =>
    if hbit : (lastB &&& 0x40) == 0 then
      kOk (USize.ofNat (desc.exitOff .done)) (mkLeb128Out desc hi hhi hPtr hAcc hSh ptrF accF shF)
        mem ⟨.done, rfl, hStep accF shF (by
          rw [hse]; dsimp only [↓reduceIte, applySleb128SignExt, withSlebExt]
          rw [ite_eq_left hbit]; exact ⟨rfl, rfl⟩)⟩
    else
      let sh1 := shF + 7
      if h64 : sh1 < 64 then
        let acc1 := accF ||| (0xffffffffffffffff <<< sh1)
        kOk (USize.ofNat (desc.exitOff .done)) (mkLeb128Out desc hi hhi hPtr hAcc hSh ptrF acc1 sh1)
          mem ⟨.done, rfl, hStep acc1 sh1 (by
            rw [hse]; dsimp only [↓reduceIte, applySleb128SignExt, withSlebExt]
            rw [ite_eq_right hbit, ite_eq_left h64]; exact ⟨rfl, rfl⟩)⟩
      else
        kOk (USize.ofNat (desc.exitOff .done)) (mkLeb128Out desc hi hhi hPtr hAcc hSh ptrF accF sh1)
          mem ⟨.done, rfl, hStep accF sh1 (by
            rw [hse]; dsimp only [↓reduceIte, applySleb128SignExt, withSlebExt]
            rw [ite_eq_right hbit, ite_eq_right h64]; exact ⟨rfl, rfl⟩)⟩
  | false, ex' =>
    kOk (USize.ofNat (desc.exitOff ex')) (mkLeb128Out desc hi hhi hPtr hAcc hSh ptrF accF shF)
      mem ⟨ex', rfl, hStep accF shF (by rw [hse]; exact ⟨rfl, rfl⟩)⟩
  | true, .fail =>
    kOk (USize.ofNat (desc.exitOff .fail)) (mkLeb128Out desc hi hhi hPtr hAcc hSh ptrF accF shF)
      mem ⟨.fail, rfl, hStep accF shF (by
        rw [hse]; dsimp only [↓reduceIte, applySleb128SignExt, withSlebExt]; exact ⟨rfl, rfl⟩)⟩

private theorem finishLeb128CPS_eq {α : Type} (desc : Leb128KernelDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (hPtr : desc.sPtr.toNat * 8 + 7 < hi.size)
    (hAcc : desc.sAcc.toNat * 8 + 7 < hi.size)
    (hSh : desc.sSh.toNat * 8 + 7 < hi.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat (desc.exitOff ex) ∧
        execLeb128KernelHiLin desc hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) →
      execLeb128KernelHiLin desc hi mem hhi = .fallback hi' mem' → α)
    (ex : Leb128Exit) (ptrF accF shF : UInt64) (lastB : UInt8) (hStep) :
    finishLeb128CPS desc hi mem hhi hPtr hAcc hSh kOk ex ptrF accF shF lastB hStep =
      leb128LinOutDispatch desc (execLeb128KernelHiLin desc hi mem hhi) kOk kFail := by
  unfold finishLeb128CPS
  split
  · split
    · exact leb128LinOutDispatch_okEx kOk kFail _
    · dsimp only; split <;> exact leb128LinOutDispatch_okEx kOk kFail _
  · exact leb128LinOutDispatch_okEx kOk kFail _
  · exact leb128LinOutDispatch_okEx kOk kFail _

/-- Zero-allocation CPS flat-`ByteArray` executor for `Leb128KernelDesc`: 2-byte inline fast path
(0 calls, 0 heap allocs, 0 stack growth on 1-2 byte LEB128 = ~95% of LRAT) + non-CPS fallback to
`scanLeb128ContLarge` for 3..9-byte numbers (`@[inline]` so 6-arg `stepPackLimbStdK` always
sibling-tail-calls `runPackedLoop` with `0` stack growth). -/
@[inline] def execLeb128KernelHiCPS {α : Type}
    (desc : @& Leb128KernelDesc) (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat (desc.exitOff ex) ∧
        execLeb128KernelHiLin desc hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) →
      execLeb128KernelHiLin desc hi mem hhi = .fallback hi' mem' → α) : α :=
  if hmem : mem.size < USize.size then
    if hPtrU : slotByteOkU hi.usize desc.sPtr then
      if hEndU : slotByteOkU hi.usize desc.sEnd then
        if hAccU : slotByteOkU hi.usize desc.sAcc then
          if hShU : slotByteOkU hi.usize desc.sSh then
            have hPtr : desc.sPtr.toNat * 8 + 7 < hi.size :=
              (slotByteOkU_iff hhi desc.sPtr).mp hPtrU
            have hEnd : desc.sEnd.toNat * 8 + 7 < hi.size :=
              (slotByteOkU_iff hhi desc.sEnd).mp hEndU
            have hAcc : desc.sAcc.toNat * 8 + 7 < hi.size :=
              (slotByteOkU_iff hhi desc.sAcc).mp hAccU
            have hSh : desc.sSh.toNat * 8 + 7 < hi.size := (slotByteOkU_iff hhi desc.sSh).mp hShU
            let ptr0 := Frame.get hi desc.sPtr hPtr hhi
            let endPtr := Frame.get hi desc.sEnd hEnd hhi
            let acc0 := if desc.zeroInit then 0 else Frame.get hi desc.sAcc hAcc hhi
            let sh0 := if desc.zeroInit then 0 else Frame.get hi desc.sSh hSh hhi
            have hlinEq : execLeb128KernelHiLin desc hi mem hhi =
                match scanLeb128U64Large mem ptr0 endPtr acc0 sh0 desc.maxShift desc.ptrCmpGe
                    desc.isRotated with
                | none => .fallback hi mem
                | some r =>
                  let r' := if desc.signExt then applySleb128SignExt r else r
                  .ok r.exit (mkLeb128Out desc hi hhi hPtr hAcc hSh r.ptr r'.acc r'.sh) mem := by
              unfold execLeb128KernelHiLin
              simp only [hmem, hPtrU, hEndU, hAccU, hShU, ↓reduceDIte]
              rw [withScanLeb128U64USize_eq hmem, scanLeb128U64_eq_large hmem]
              cases scanLeb128U64Large mem ptr0 endPtr acc0 sh0 desc.maxShift desc.ptrCmpGe
                  desc.isRotated with
              | none => rfl
              | some r => dsimp only; rw [withSlebExt_eq]; rfl
            let finishOk (ex : Leb128Exit) (ptrF accF shF : UInt64) (lastB : UInt8)
                (hRes : scanLeb128U64Large mem ptr0 endPtr acc0 sh0 desc.maxShift desc.ptrCmpGe
                  desc.isRotated =
                  some { exit := ex, ptr := ptrF, acc := accF, sh := shF, lastByte := lastB }) :
                α :=
              finishLeb128CPS desc hi mem hhi hPtr hAcc hSh kOk ex ptrF accF shF lastB
                (fun a s ⟨ha, hs⟩ => by rw [hlinEq, hRes]; dsimp only at ha hs ⊢; rw [ha, hs])
            let memSz := memU64Size mem
            if hguard : desc.maxShift ≤ 70 && sh0 ≤ 0xfffffffffffffff8 then
              if hend0 : !desc.isRotated && leb128AtEnd desc.ptrCmpGe ptr0 endPtr then
                finishOk .fail ptr0 acc0 sh0 0 (by
                  unfold scanLeb128U64Large; simp only [hguard, hend0, ↓reduceIte])
              else if hlt0 : ptr0 < memSz then
                have hbd0 := ptr_uget_bound hmem hlt0
                have hptr0Lt : ptr0.toNat < mem.size := hbd0.2 ▸ hbd0.1
                let b0 := mem.uget ptr0.toUSize hbd0.1
                let ptr1 := ptr0 + 1
                let acc1 := acc0 ||| ((b0.toUInt64 &&& 0x7f) <<< sh0)
                have hb0Eq : mem[ptr0.toNat]'hptr0Lt = b0 :=
                  (uget_eq_getElem hbd0.2 hptr0Lt).symm
                if hdone0 : (b0 &&& 0x80) == 0 then
                  finishOk .done ptr1 acc1 sh0 b0 (by
                    unfold scanLeb128U64Large
                    simp only [hguard, hend0, Bool.false_eq_true, ↓reduceIte, hptr0Lt, ↓reduceDIte,
                      hb0Eq, hdone0]; rfl)
                else
                  let sh1 := sh0 + 7
                  if hsh1 : sh1 < desc.maxShift then
                    have hmax70 : desc.maxShift ≤ 70 := by
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard; exact hguard.1
                    have hshLe : sh0 ≤ 0xfffffffffffffff8 := by
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard; exact hguard.2
                    have hsh1Add : sh1.toNat = sh0.toNat + 7 := by
                      have hshN : sh0.toNat ≤ 0xfffffffffffffff8 := hshLe
                      rw [UInt64.toNat_add, show (7 : UInt64).toNat = 7 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    have hremEq10 : scanLeb128ContLarge mem ptr1 endPtr acc1 sh1 desc.maxShift
                        desc.ptrCmpGe 10 =
                        scanLeb128ContLarge mem ptr1 endPtr acc1 sh1 desc.maxShift desc.ptrCmpGe
                          9 :=
                      scanLeb128ContLarge_fuel_eq hmax70 hsh1
                        (by have : desc.maxShift.toNat ≤ 70 := hmax70; omega)
                        (by have : desc.maxShift.toNat ≤ 70 := hmax70; omega)
                    if hend1 : leb128AtEnd desc.ptrCmpGe ptr1 endPtr then
                      finishOk .fail ptr1 acc1 sh1 0 (by
                        unfold scanLeb128U64Large
                        simp only [hguard, hend0, Bool.false_eq_true, ↓reduceIte, hptr0Lt,
                          ↓reduceDIte, hb0Eq, hdone0, sh1, hsh1]
                        rw [hremEq10]; unfold scanLeb128ContLarge
                        simp only [hend1, ↓reduceIte]; rfl)
                    else if hlt1 : ptr1 < memSz then
                      have hbd1 := ptr_uget_bound hmem hlt1
                      have hptr1Lt : ptr1.toNat < mem.size := hbd1.2 ▸ hbd1.1
                      let b1 := mem.uget ptr1.toUSize hbd1.1
                      let ptr2 := ptr1 + 1
                      let acc2 := acc1 ||| ((b1.toUInt64 &&& 0x7f) <<< sh1)
                      have hb1Eq : mem[ptr1.toNat]'hptr1Lt = b1 :=
                        (uget_eq_getElem hbd1.2 hptr1Lt).symm
                      if hdone1 : (b1 &&& 0x80) == 0 then
                        finishOk .done ptr2 acc2 sh1 b1 (by
                          unfold scanLeb128U64Large
                          simp only [hguard, hend0, Bool.false_eq_true, ↓reduceIte, hptr0Lt,
                            ↓reduceDIte, hb0Eq, hdone0, sh1, hsh1]
                          rw [hremEq10]; conv => lhs; unfold scanLeb128ContLarge
                          simp only [hend1, Bool.false_eq_true, ↓reduceIte, hptr1Lt, ↓reduceDIte,
                            hb1Eq, hdone1]; rfl)
                      else
                        let sh2 := sh1 + 7
                        if hsh2 : sh2 < desc.maxShift then
                          match hres2 : scanLeb128ContLarge mem ptr2 endPtr acc2 sh2 desc.maxShift
                              desc.ptrCmpGe 8 with
                          | none =>
                            kFail hi mem (by
                              rw [hlinEq]; unfold scanLeb128U64Large
                              simp only [hguard, hend0, Bool.false_eq_true, ↓reduceIte, hptr0Lt,
                                ↓reduceDIte, hb0Eq, hdone0, sh1, hsh1]
                              rw [hremEq10]; conv => lhs; unfold scanLeb128ContLarge
                              simp only [hend1, Bool.false_eq_true, ↓reduceIte, hptr1Lt,
                                ↓reduceDIte, hb1Eq, hdone1, ptr2, acc2, sh2, hsh2, hres2])
                          | some r =>
                            finishOk r.exit r.ptr r.acc r.sh r.lastByte (by
                              unfold scanLeb128U64Large
                              simp only [hguard, hend0, Bool.false_eq_true, ↓reduceIte, hptr0Lt,
                                ↓reduceDIte, hb0Eq, hdone0, sh1, hsh1]
                              rw [hremEq10]; conv => lhs; unfold scanLeb128ContLarge
                              simp only [hend1, Bool.false_eq_true, ↓reduceIte, hptr1Lt,
                                ↓reduceDIte, hb1Eq, hdone1, ptr2, acc2, sh2, hsh2, hres2])
                        else
                          finishOk .fail ptr2 acc2 sh2 b1 (by
                            unfold scanLeb128U64Large
                            simp only [hguard, hend0, Bool.false_eq_true, ↓reduceIte, hptr0Lt,
                              ↓reduceDIte, hb0Eq, hdone0, sh1, hsh1]
                            rw [hremEq10]; conv => lhs; unfold scanLeb128ContLarge
                            simp only [hend1, Bool.false_eq_true, ↓reduceIte, hptr1Lt,
                              ↓reduceDIte, hb1Eq, hdone1, sh2, hsh2]; rfl)
                    else
                      kFail hi mem (by
                        rw [hlinEq]
                        have hnlt1 : ¬ ptr1.toNat < mem.size := fun h =>
                          hlt1 (by
                            change ptr1.toNat < memSz.toNat
                            rw [memU64Size_toNat hmem]; exact h)
                        unfold scanLeb128U64Large
                        simp only [hguard, hend0, Bool.false_eq_true, ↓reduceIte, hptr0Lt,
                          ↓reduceDIte, hb0Eq, hdone0, sh1, hsh1]
                        rw [hremEq10]; unfold scanLeb128ContLarge
                        simp only [hend1, Bool.false_eq_true, ↓reduceIte, hnlt1, ↓reduceDIte])
                  else
                    finishOk .fail ptr1 acc1 sh1 b0 (by
                      unfold scanLeb128U64Large
                      simp only [hguard, hend0, Bool.false_eq_true, ↓reduceIte, hptr0Lt,
                        ↓reduceDIte, hb0Eq, hdone0, sh1, hsh1]; rfl)
              else
                kFail hi mem (by
                  rw [hlinEq]
                  have hnlt : ¬ ptr0.toNat < mem.size := fun h =>
                    hlt0 (by change ptr0.toNat < memSz.toNat; rw [memU64Size_toNat hmem]; exact h)
                  unfold scanLeb128U64Large
                  simp only [hguard, hend0, Bool.false_eq_true, ↓reduceIte, hnlt, ↓reduceDIte])
            else
              kFail hi mem (by
                rw [hlinEq]; unfold scanLeb128U64Large
                simp only [hguard, Bool.false_eq_true, ↓reduceIte])
          else kFail hi mem (by
            unfold execLeb128KernelHiLin
            simp only [hmem, ↓reduceDIte, hPtrU, hEndU, hAccU, hShU, Bool.false_eq_true])
        else kFail hi mem (by
          unfold execLeb128KernelHiLin
          simp only [hmem, ↓reduceDIte, hPtrU, hEndU, hAccU, Bool.false_eq_true])
      else kFail hi mem (by
        unfold execLeb128KernelHiLin
        simp only [hmem, ↓reduceDIte, hPtrU, hEndU, Bool.false_eq_true])
    else kFail hi mem (by
      unfold execLeb128KernelHiLin
      simp only [hmem, ↓reduceDIte, hPtrU, Bool.false_eq_true])
  else kFail hi mem (by unfold execLeb128KernelHiLin; simp only [hmem, ↓reduceDIte])

public theorem execLeb128KernelHiCPS_eq {α : Type}
    (desc : Leb128KernelDesc) (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat (desc.exitOff ex) ∧
        execLeb128KernelHiLin desc hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) →
      execLeb128KernelHiLin desc hi mem hhi = .fallback hi' mem' → α) :
    execLeb128KernelHiCPS desc hi mem hhi kOk kFail =
      leb128LinOutDispatch desc (execLeb128KernelHiLin desc hi mem hhi) kOk kFail := by
  have hFl := fun {hi' mem'} h =>
    leb128LinOutDispatch_fallback kOk kFail (hi' := hi') (mem' := mem') h
  unfold execLeb128KernelHiCPS
  split
  · split
    · split
      · split
        · split
          · extract_lets
            split
            · split
              · exact finishLeb128CPS_eq desc hi mem hhi _ _ _ kOk kFail ..
              · split
                · extract_lets
                  split
                  · exact finishLeb128CPS_eq desc hi mem hhi _ _ _ kOk kFail ..
                  · split
                    · split
                      · exact finishLeb128CPS_eq desc hi mem hhi _ _ _ kOk kFail ..
                      · split
                        · extract_lets; split
                          · exact finishLeb128CPS_eq desc hi mem hhi _ _ _ kOk kFail ..
                          · split
                            · split
                              · exact hFl _
                              · exact finishLeb128CPS_eq desc hi mem hhi _ _ _ kOk kFail ..
                            · exact finishLeb128CPS_eq desc hi mem hhi _ _ _ kOk kFail ..
                        · exact hFl _
                    · exact finishLeb128CPS_eq desc hi mem hhi _ _ _ kOk kFail ..
                · exact hFl _
            · exact hFl _
          · exact hFl _
        · exact hFl _
      · exact hFl _
    · exact hFl _
  · exact hFl _

public theorem execLeb128KernelHiLin_ok {desc : Leb128KernelDesc}
    {hi mem hi' mem' : ByteArray} {ex : Leb128Exit} {hhi : hi.size < USize.size}
    (h : execLeb128KernelHiLin desc hi mem hhi = .ok ex hi' mem') :
    mem' = mem ∧ execLeb128KernelHi desc hi mem hhi = some (ex, hi') := by
  rw [execLeb128KernelHiLin_match] at h
  cases hx : execLeb128KernelHi desc hi mem hhi <;> simp only [hx] at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

end

@[expose] public section

/-- Execute a `Leb128KernelDesc` directly on an abstract frame `List UInt64` and `ByteArray`. -/
@[inline] def execLeb128KernelFrame (desc : Leb128KernelDesc) (f : List UInt64)
    (mem : ByteArray) : Option (Leb128Exit × List UInt64) :=
  if mem.size < USize.size then
    let ptr0 := AVM.frameGet f desc.sPtr
    let endPtr := AVM.frameGet f desc.sEnd
    let acc0 := if desc.zeroInit then 0 else AVM.frameGet f desc.sAcc
    let sh0 := if desc.zeroInit then 0 else AVM.frameGet f desc.sSh
    let res? :=
      if desc.signExt then
        scanLeb128I64 mem ptr0 endPtr acc0 sh0 desc.maxShift desc.ptrCmpGe desc.isRotated
      else
        scanLeb128U64 mem ptr0 endPtr acc0 sh0 desc.maxShift desc.ptrCmpGe desc.isRotated
    match res? with
    | none => none
    | some r =>
      let f1 := AVM.frameSet f desc.sPtr r.ptr
      let f2 := AVM.frameSet f1 desc.sAcc r.acc
      let f3 := AVM.frameSet f2 desc.sSh r.sh
      some (r.exit, f3)
  else none

end

/-! ## 4. Structural IR Pattern Recognizer & Decidable Validator -/

private inductive LebOp where
  | jeq (a b : Slot) (t : UInt32)
  | juge (a b : Slot) (t : UInt32)
  | ld1 (d a : Slot) (m : UInt64)
  | addI (d a : Slot) (k m : UInt64)
  | andI (d a : Slot) (imm : UInt64)
  | shlM (d a s : Slot) (n : UInt8) (m : UInt64)
  | or_ (d a b : Slot)
  | jtst (a : Slot) (imm : UInt64) (t : UInt32)
  | jntst (a : Slot) (imm : UInt64) (t : UInt32)
  | cmpI (c : UInt8) (d a : Slot) (imm : UInt64) (sh : UInt8)
  | jnz (c : Slot) (t : UInt32)
  | jeqI (a : Slot) (imm : UInt64) (t : UInt32)
  | movI (d : Slot) (imm : UInt64)
  | jmp (t : UInt32)

@[inline] private def classifyLebOp? : Option Instr → Option LebOp
  | some (.jeq a b t) => some (.jeq a b t)
  | some (.juge a b t) => some (.juge a b t)
  | some (.ld1 d a m) => some (.ld1 d a m)
  | some (.addI d a k m) => some (.addI d a k m)
  | some (.andI d a imm) => some (.andI d a imm)
  | some (.shlM d a s n m) => some (.shlM d a s n m)
  | some (.or d a b) => some (.or_ d a b)
  | some (.jtst a imm t) => some (.jtst a imm t)
  | some (.jntst a imm t) => some (.jntst a imm t)
  | some (.cmpI c d a imm sh) => some (.cmpI c d a imm sh)
  | some (.jnz c t) => some (.jnz c t)
  | some (.jeqI a imm t) => some (.jeqI a imm t)
  | some (.movI d imm) => some (.movI d imm)
  | some (.jmp t) => some (.jmp t)
  | _ => none

@[inline] private def lebPtrEnd (fnEntry sliceSize : Nat) (o : Option Instr) :
    Option (Slot × Slot × Bool × Nat) :=
  match classifyLebOp? o with
  | some (.jeq sPtr sEnd failPc) =>
    if fnEntry ≤ failPc.toNat && failPc.toNat - fnEntry < sliceSize then
      some (sPtr, sEnd, false, failPc.toNat - fnEntry)
    else none
  | some (.juge sPtr sEnd failPc) =>
    if fnEntry ≤ failPc.toNat && failPc.toNat - fnEntry < sliceSize then
      some (sPtr, sEnd, true, failPc.toNat - fnEntry)
    else none
  | _ => none

@[inline] private def lebLd1 (o : Option Instr) : Option (Slot × Slot) :=
  match classifyLebOp? o with
  | some (.ld1 d a m) => if m == 0xff then some (d, a) else none | _ => none
@[inline] private def lebAddI64 (imm0 : UInt64) (o : Option Instr) : Option (Slot × Slot) :=
  match classifyLebOp? o with
  | some (.addI d a k m) =>
    if k == imm0 && m == 0xffffffffffffffff then some (d, a) else none
  | _ => none
@[inline] private def lebAndI7f (o : Option Instr) : Option (Slot × Slot) :=
  match classifyLebOp? o with
  | some (.andI d a imm) => if imm == 0x7f then some (d, a) else none | _ => none
@[inline] private def lebShlM64 (o : Option Instr) : Option (Slot × Slot × Slot) :=
  match classifyLebOp? o with
  | some (.shlM d a s n m) =>
    if n == 64 && m == 0xffffffffffffffff then some (d, a, s) else none
  | _ => none
@[inline] private def lebOr (o : Option Instr) : Option (Slot × Slot × Slot) :=
  match classifyLebOp? o with | some (.or_ d a b) => some (d, a, b) | _ => none
@[inline] private def lebJtst80 (o : Option Instr) : Option (Slot × UInt32) :=
  match classifyLebOp? o with
  | some (.jtst a imm t) => if imm == 0x80 then some (a, t) else none | _ => none
@[inline] private def lebJntst (imm0 : UInt64) (o : Option Instr) : Option (Slot × UInt32) :=
  match classifyLebOp? o with
  | some (.jntst a imm t) => if imm == imm0 then some (a, t) else none | _ => none
@[inline] private def lebCmpI2_0 (o : Option Instr) : Option (Slot × Slot × UInt64) :=
  match classifyLebOp? o with
  | some (.cmpI c d a imm sh) =>
    if c == 2 && sh == 0 then some (d, a, imm) else none
  | _ => none
@[inline] private def lebJnz (o : Option Instr) : Option (Slot × UInt32) :=
  match classifyLebOp? o with | some (.jnz c t) => some (c, t) | _ => none
@[inline] private def lebJeqI0 (o : Option Instr) : Option (Slot × UInt32) :=
  match classifyLebOp? o with
  | some (.jeqI a imm t) => if imm == 0 then some (a, t) else none | _ => none
@[inline] private def lebMovI (imm0 : UInt64) (o : Option Instr) : Option Slot :=
  match classifyLebOp? o with
  | some (.movI d imm) => if imm == imm0 then some d else none | _ => none
@[inline] private def lebJmp (o : Option Instr) : Option UInt32 :=
  match classifyLebOp? o with | some (.jmp t) => some t | _ => none

private def matchLeb128Core? (slice : Array Instr) (off : Nat) :
    Option (Slot × Slot × Slot × Slot × Slot) :=
  match lebLd1 slice[off]? with
  | some (sByte, sPtr) =>
    match lebAddI64 1 slice[off + 1]? with
    | some (sPtr', sPtr'') =>
      match lebAndI7f slice[off + 2]? with
      | some (sLo, sByte') =>
        match lebShlM64 slice[off + 3]? with
        | some (sLo', sLo'', sSh) =>
          match lebOr slice[off + 4]? with
          | some (sAcc, sA, sB) =>
            if sPtr' == sPtr && sPtr'' == sPtr && sByte' == sByte &&
                sLo' == sLo && sLo'' == sLo &&
                ((sA == sAcc && sB == sLo) || (sA == sLo && sB == sAcc)) then
              some (sPtr, sAcc, sSh, sByte, sLo)
            else none
          | none => none
        | none => none
      | none => none
    | none => none
  | none => none

private def matchSleb128Tail? (fnEntry : Nat) (slice : Array Instr) (loopDoneOff : Nat)
    (sAcc sSh sByte sLo sTmp : Slot) : Option Nat :=
  let doneOff := loopDoneOff + 7
  if doneOff < slice.size then
    match lebJntst 0x40 slice[loopDoneOff]? with
    | some (sB0, donePc0) =>
      if sB0 == sByte && fnEntry ≤ donePc0.toNat && donePc0.toNat - fnEntry == doneOff then
        match lebAddI64 7 slice[loopDoneOff + 1]? with
        | some (sSh1, sSh2) =>
          if sSh1 == sSh && sSh2 == sSh then
            match lebCmpI2_0 slice[loopDoneOff + 2]? with
            | some (sT0, sSh3, imm64) =>
              if sT0 == sTmp && sSh3 == sSh && imm64 == 64 then
                match lebJeqI0 slice[loopDoneOff + 3]? with
                | some (sT1, donePc1) =>
                  if sT1 == sTmp && fnEntry ≤ donePc1.toNat &&
                      donePc1.toNat - fnEntry == doneOff then
                    match lebMovI 0xffffffffffffffff slice[loopDoneOff + 4]? with
                    | some sL0 =>
                      if sL0 == sLo then
                        match lebShlM64 slice[loopDoneOff + 5]? with
                        | some (sL1, sL2, sSh4) =>
                          if sL1 == sLo && sL2 == sLo && sSh4 == sSh then
                            match lebOr slice[loopDoneOff + 6]? with
                            | some (sA0, sX, sY) =>
                              if sA0 == sAcc &&
                                  ((sX == sAcc && sY == sLo) || (sX == sLo && sY == sAcc)) then
                                some doneOff
                              else none
                            | none => none
                          else none
                        | none => none
                      else none
                    | none => none
                  else none
                | none => none
              else none
            | none => none
          else none
        | none => none
      else none
    | none => none
  else none

public def validateLeb128Desc (ns : Nat) (liveIn : Array (Array Bool))
    (d : Leb128KernelDesc) : Option Leb128KernelDesc :=
  let coreDistinct :=
    d.sPtr != d.sEnd && d.sPtr != d.sAcc && d.sPtr != d.sSh &&
    d.sEnd != d.sAcc && d.sEnd != d.sSh && d.sAcc != d.sSh
  let scratchDistinct :=
    d.sByte != d.sPtr && d.sByte != d.sEnd && d.sByte != d.sAcc && d.sByte != d.sSh &&
    d.sLo != d.sPtr && d.sLo != d.sEnd && d.sLo != d.sAcc && d.sLo != d.sSh && d.sLo != d.sByte &&
    d.sTmp != d.sPtr && d.sTmp != d.sEnd && d.sTmp != d.sAcc && d.sTmp != d.sSh
  let inBounds :=
    d.sPtr.toNat < ns && d.sEnd.toNat < ns && d.sAcc.toNat < ns && d.sSh.toNat < ns &&
    d.sByte.toNat < ns && d.sLo.toNat < ns && d.sTmp.toNat < ns
  let doneLive := liveIn.getD d.doneOff #[]
  let failLive := liveIn.getD d.failOff #[]
  let scratchDeadAt (row : Array Bool) : Bool :=
    row.size == ns &&
    !(row.getD d.sByte.toNat false) &&
    !(row.getD d.sLo.toNat false) &&
    !(row.getD d.sTmp.toNat false)
  if coreDistinct && scratchDistinct && inBounds &&
      0 < d.maxShift && d.maxShift ≤ 70 &&
      scratchDeadAt doneLive && scratchDeadAt failLive then
    some d
  else none

private def matchLeb128UnrotAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (hdr : Nat) : Option Leb128KernelDesc :=
  let fnEntry := fn.entry.toNat
  let ns := fn.numSlots.toNat
  match lebPtrEnd fnEntry slice.size slice[hdr]? with
  | none => none
  | some (sPtr, sEnd, ptrCmpGe, failOff) =>
    match matchLeb128Core? slice (hdr + 1) with
    | none => none
    | some (sPtr', sAcc, sSh, sByte, sLo) =>
      if sPtr' != sPtr then none
      else
        match lebJntst 0x80 slice[hdr + 6]? with
        | some (sB', donePc) =>
          match lebAddI64 7 slice[hdr + 7]? with
          | some (sSh1, sSh2) =>
            match lebCmpI2_0 slice[hdr + 8]? with
            | some (sTmp, sSh3, maxShift) =>
              match lebJnz slice[hdr + 9]? with
              | some (sTmp', backPc) =>
                if sB' == sByte && sSh1 == sSh && sSh2 == sSh && sSh3 == sSh && sTmp' == sTmp &&
                    fnEntry ≤ donePc.toNat && fnEntry ≤ backPc.toNat &&
                    backPc.toNat - fnEntry == hdr then
                  let loopDoneOff := donePc.toNat - fnEntry
                  let overflowOk : Bool :=
                    if hdr + 10 == failOff then true
                    else match lebJmp slice[hdr + 10]? with
                      | some ovPc => fnEntry ≤ ovPc.toNat && ovPc.toNat - fnEntry == failOff
                      | none => false
                  if loopDoneOff < slice.size && overflowOk then
                    let (signExt, doneOff) :=
                      match matchSleb128Tail? fnEntry slice loopDoneOff sAcc sSh sByte sLo sTmp with
                      | some dOff =>
                        match validateLeb128Desc ns liveIn {
                          sPtr, sEnd, sAcc, sSh, sByte, sLo, sTmp, maxShift, ptrCmpGe,
                          isRotated := false, signExt := true,
                          headerOff := hdr, contOff := hdr + 7, doneOff := dOff, failOff := failOff
                        } with
                        | some _ => (true, dOff)
                        | none => (false, loopDoneOff)
                      | none => (false, loopDoneOff)
                    validateLeb128Desc ns liveIn {
                      sPtr, sEnd, sAcc, sSh, sByte, sLo, sTmp, maxShift, ptrCmpGe,
                      isRotated := false, signExt := signExt,
                      headerOff := hdr, contOff := hdr + 7, doneOff := doneOff, failOff := failOff
                    }
                  else none
                else none
              | none => none
            | none => none
          | none => none
        | none => none

private def matchLeb128RotAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (hdr : Nat) : Option Leb128KernelDesc :=
  let fnEntry := fn.entry.toNat
  let ns := fn.numSlots.toNat
  match matchLeb128Core? slice hdr with
  | none => none
  | some (sPtr, sAcc, sSh, sByte, sLo) =>
    match lebJtst80 slice[hdr + 5]? with
    | some (sB', contPc) =>
      if sB' == sByte && fnEntry ≤ contPc.toNat then
        let contOff := contPc.toNat - fnEntry
        let loopDoneOff := hdr + 6
        if contOff < slice.size && loopDoneOff < slice.size then
          match lebAddI64 7 slice[contOff]? with
          | some (sSh1, sSh2) =>
            match lebCmpI2_0 slice[contOff + 1]? with
            | some (sTmp, sSh3, maxShift) =>
              match lebJeqI0 slice[contOff + 2]? with
              | some (sTmp', failPc0) =>
                match lebPtrEnd fnEntry slice.size slice[contOff + 3]? with
                | some (sPtr', sEnd, ptrCmpGe, failOff) =>
                  match lebJmp slice[contOff + 4]? with
                  | some backPc =>
                    if sSh1 == sSh && sSh2 == sSh && sSh3 == sSh && sTmp' == sTmp &&
                        sPtr' == sPtr &&
                        fnEntry ≤ failPc0.toNat && failPc0.toNat - fnEntry == failOff &&
                        fnEntry ≤ backPc.toNat && backPc.toNat - fnEntry == hdr then
                      let (signExt, doneOff) :=
                        match matchSleb128Tail? fnEntry slice loopDoneOff sAcc sSh sByte sLo
                            sTmp with
                        | some dOff =>
                          match validateLeb128Desc ns liveIn {
                            sPtr, sEnd, sAcc, sSh, sByte, sLo, sTmp, maxShift, ptrCmpGe,
                            isRotated := true, signExt := true,
                            headerOff := hdr, contOff := contOff, doneOff := dOff,
                            failOff := failOff
                          } with
                          | some _ => (true, dOff)
                          | none => (false, loopDoneOff)
                        | none => (false, loopDoneOff)
                      validateLeb128Desc ns liveIn {
                        sPtr, sEnd, sAcc, sSh, sByte, sLo, sTmp, maxShift, ptrCmpGe,
                        isRotated := true, signExt := signExt,
                        headerOff := hdr, contOff := contOff, doneOff := doneOff, failOff := failOff
                      }
                    else none
                  | none => none
                | none => none
              | none => none
            | none => none
          | none => none
        else none
      else none
    | none => none

private def matchLeb128LoopAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (loopHdr : Nat) : Option Leb128KernelDesc :=
  match matchLeb128UnrotAt fn slice liveIn loopHdr with
  | some d => some d
  | none => matchLeb128RotAt fn slice liveIn loopHdr

public def leb128PrologueCfgOk (fnEntry : Nat) (slice : Array Instr) (hdr : Nat)
    (d0 : Leb128KernelDesc) : Bool :=
  let midPc := fnEntry + hdr + 1
  let loopPc := fnEntry + hdr + 2
  let backOff := if d0.isRotated then d0.contOff + 4 else hdr + 11
  allBelow slice.size fun k =>
    match instrTgt? (slice.getD k .trap) with
    | none => true
    | some t =>
      let tn := t.toNat
      tn != midPc && (tn != loopPc || k == backOff)

private def matchLeb128ZeroInitAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (hdr : Nat) : Option Leb128KernelDesc :=
  match lebMovI 0 slice[hdr]?, lebMovI 0 slice[hdr + 1]? with
  | some s1, some s2 =>
    match matchLeb128LoopAt fn slice liveIn (hdr + 2) with
    | none => none
    | some d0 =>
      if ((s1 == d0.sSh && s2 == d0.sAcc) || (s1 == d0.sAcc && s2 == d0.sSh)) &&
          leb128PrologueCfgOk fn.entry.toNat slice hdr d0 then
        some { d0 with zeroInit := true, headerOff := hdr }
      else none
  | _, _ => none

/-- Decidable recognizer & validator for a candidate LEB128 varint loop at offset `hdr` inside `fn`
(supports both unrotated top-tested loops and rotated do-while loops, absorbing a preceding
`[movI sh, 0; movI acc, 0]` zero-init prologue when present). -/
public def checkLeb128KernelAt (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (hdr : Nat) : Option Leb128KernelDesc :=
  let _ := fns
  let ns := fn.numSlots.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size then none
  else
    match matchLeb128ZeroInitAt fn slice liveIn hdr with
    | some d => some d
    | none =>
      if 2 ≤ hdr && (matchLeb128ZeroInitAt fn slice liveIn (hdr - 2)).isSome then none
      else matchLeb128LoopAt fn slice liveIn hdr

/-! ### 4b. Structural Unpack Contracts for `checkLeb128KernelAt` -/

public structure LebValProps (ns : Nat) (liveIn : Array (Array Bool))
    (d : Leb128KernelDesc) : Prop where
  (ptrEnd : d.sPtr ≠ d.sEnd) (ptrAcc : d.sPtr ≠ d.sAcc) (ptrSh : d.sPtr ≠ d.sSh)
  (endAcc : d.sEnd ≠ d.sAcc) (endSh : d.sEnd ≠ d.sSh) (accSh : d.sAcc ≠ d.sSh)
  (bytePtr : d.sByte ≠ d.sPtr) (byteEnd : d.sByte ≠ d.sEnd)
  (byteAcc : d.sByte ≠ d.sAcc) (byteSh : d.sByte ≠ d.sSh)
  (loPtr : d.sLo ≠ d.sPtr) (loEnd : d.sLo ≠ d.sEnd) (loAcc : d.sLo ≠ d.sAcc)
  (loSh : d.sLo ≠ d.sSh) (loByte : d.sLo ≠ d.sByte)
  (tmpPtr : d.sTmp ≠ d.sPtr) (tmpEnd : d.sTmp ≠ d.sEnd)
  (tmpAcc : d.sTmp ≠ d.sAcc) (tmpSh : d.sTmp ≠ d.sSh)
  (ptrLt : d.sPtr.toNat < ns) (endLt : d.sEnd.toNat < ns) (accLt : d.sAcc.toNat < ns)
  (shLt : d.sSh.toNat < ns) (byteLt : d.sByte.toNat < ns) (loLt : d.sLo.toNat < ns)
  (tmpLt : d.sTmp.toNat < ns) (maxPos : 0 < d.maxShift) (maxLe : d.maxShift ≤ 70)
  (doneSz : (liveIn.getD d.doneOff #[]).size = ns)
  (doneDeadB : (liveIn.getD d.doneOff #[]).getD d.sByte.toNat false = false)
  (doneDeadL : (liveIn.getD d.doneOff #[]).getD d.sLo.toNat false = false)
  (doneDeadT : (liveIn.getD d.doneOff #[]).getD d.sTmp.toNat false = false)
  (failSz : (liveIn.getD d.failOff #[]).size = ns)
  (failDeadB : (liveIn.getD d.failOff #[]).getD d.sByte.toNat false = false)
  (failDeadL : (liveIn.getD d.failOff #[]).getD d.sLo.toNat false = false)
  (failDeadT : (liveIn.getD d.failOff #[]).getD d.sTmp.toNat false = false)

@[expose] public def LebPtrEndSpec (fnEntry sliceSz off failOff : Nat) (slice : Array Instr)
    (sPtr sEnd : Slot) (ptrCmpGe : Bool) : Prop :=
  failOff < sliceSz ∧ ∃ failPc,
    slice[off]? = some (if ptrCmpGe then .juge sPtr sEnd failPc else .jeq sPtr sEnd failPc) ∧
    fnEntry ≤ failPc.toNat ∧ failPc.toNat - fnEntry = failOff

@[expose] public def LebCoreSpec (slice : Array Instr) (off : Nat)
    (sPtr sAcc sSh sByte sLo : Slot) : Prop :=
  slice[off]? = some (.ld1 sByte sPtr 0xff) ∧
  slice[off + 1]? = some (.addI sPtr sPtr 1 0xffffffffffffffff) ∧
  slice[off + 2]? = some (.andI sLo sByte 0x7f) ∧
  slice[off + 3]? = some (.shlM sLo sLo sSh 64 0xffffffffffffffff) ∧
  (slice[off + 4]? = some (.or sAcc sAcc sLo) ∨ slice[off + 4]? = some (.or sAcc sLo sAcc))

@[expose] public def LebSlebTailSpec (fnEntry : Nat) (slice : Array Instr)
    (loopDoneOff doneOff : Nat)
    (sAcc sSh sByte sLo sTmp : Slot) : Prop :=
  doneOff = loopDoneOff + 7 ∧ doneOff < slice.size ∧
  (∃ donePc0, slice[loopDoneOff]? = some (.jntst sByte 0x40 donePc0) ∧
    fnEntry ≤ donePc0.toNat ∧ donePc0.toNat - fnEntry = doneOff) ∧
  slice[loopDoneOff + 1]? = some (.addI sSh sSh 7 0xffffffffffffffff) ∧
  slice[loopDoneOff + 2]? = some (.cmpI 2 sTmp sSh 64 0) ∧
  (∃ donePc1, slice[loopDoneOff + 3]? = some (.jeqI sTmp 0 donePc1) ∧
    fnEntry ≤ donePc1.toNat ∧ donePc1.toNat - fnEntry = doneOff) ∧
  slice[loopDoneOff + 4]? = some (.movI sLo 0xffffffffffffffff) ∧
  slice[loopDoneOff + 5]? = some (.shlM sLo sLo sSh 64 0xffffffffffffffff) ∧
  (slice[loopDoneOff + 6]? = some (.or sAcc sAcc sLo) ∨
    slice[loopDoneOff + 6]? = some (.or sAcc sLo sAcc))

public structure LebUnrotSpec (fnEntry : Nat) (slice : Array Instr)
    (d : Leb128KernelDesc) (loopDoneOff : Nat) : Prop where
  endBr : LebPtrEndSpec fnEntry slice.size d.headerOff d.failOff slice d.sPtr d.sEnd d.ptrCmpGe
  core : LebCoreSpec slice (d.headerOff + 1) d.sPtr d.sAcc d.sSh d.sByte d.sLo
  jntst : ∃ donePc, slice[d.headerOff + 6]? = some (.jntst d.sByte 0x80 donePc) ∧
    fnEntry ≤ donePc.toNat ∧ donePc.toNat - fnEntry = loopDoneOff
  addSh : slice[d.headerOff + 7]? = some (.addI d.sSh d.sSh 7 0xffffffffffffffff)
  cmpSh : slice[d.headerOff + 8]? = some (.cmpI 2 d.sTmp d.sSh d.maxShift 0)
  jnzBack : ∃ backPc, slice[d.headerOff + 9]? = some (.jnz d.sTmp backPc) ∧
    fnEntry ≤ backPc.toNat ∧ backPc.toNat - fnEntry = d.headerOff
  ovFail : d.headerOff + 10 = d.failOff ∨
    ∃ ovPc, slice[d.headerOff + 10]? = some (.jmp ovPc) ∧
      fnEntry ≤ ovPc.toNat ∧ ovPc.toNat - fnEntry = d.failOff
  doneLt : loopDoneOff < slice.size
  failLt : d.failOff < slice.size
  hdrEndLt : d.headerOff + 9 < slice.size
  tailOk : (d.signExt = false ∧ d.doneOff = loopDoneOff) ∨
    (d.signExt = true ∧
      LebSlebTailSpec fnEntry slice loopDoneOff d.doneOff d.sAcc d.sSh d.sByte d.sLo d.sTmp)

public structure LebRotSpec (fnEntry : Nat) (slice : Array Instr)
    (d : Leb128KernelDesc) (loopDoneOff : Nat) : Prop where
  core : LebCoreSpec slice d.headerOff d.sPtr d.sAcc d.sSh d.sByte d.sLo
  jtst : ∃ contPc, slice[d.headerOff + 5]? = some (.jtst d.sByte 0x80 contPc) ∧
    fnEntry ≤ contPc.toNat ∧ contPc.toNat - fnEntry = d.contOff
  loopDoneEq : loopDoneOff = d.headerOff + 6
  loopDoneLt : loopDoneOff < slice.size
  addSh : slice[d.contOff]? = some (.addI d.sSh d.sSh 7 0xffffffffffffffff)
  cmpSh : slice[d.contOff + 1]? = some (.cmpI 2 d.sTmp d.sSh d.maxShift 0)
  jeqFail : ∃ failPc0, slice[d.contOff + 2]? = some (.jeqI d.sTmp 0 failPc0) ∧
    fnEntry ≤ failPc0.toNat ∧ failPc0.toNat - fnEntry = d.failOff
  endBr : LebPtrEndSpec fnEntry slice.size (d.contOff + 3) d.failOff slice d.sPtr d.sEnd d.ptrCmpGe
  jmpBack : ∃ backPc, slice[d.contOff + 4]? = some (.jmp backPc) ∧
    fnEntry ≤ backPc.toNat ∧ backPc.toNat - fnEntry = d.headerOff
  contEndLt : d.contOff + 4 < slice.size
  tailOk : (d.signExt = false ∧ d.doneOff = loopDoneOff) ∨
    (d.signExt = true ∧
      LebSlebTailSpec fnEntry slice loopDoneOff d.doneOff d.sAcc d.sSh d.sByte d.sLo d.sTmp)

section UnpackLemmas
private theorem l_ite_some {c : Bool} {α : Type} {x y : α}
    (h : (if c then some x else none) = some y) : c = true ∧ x = y := by
  cases c with | false => cases h | true => exact ⟨rfl, Option.some.inj h⟩
private theorem l_ite_bind {c : Bool} {α : Type} {t : Option α} {d : α}
    (h : (if c then t else none) = some d) : c = true ∧ t = some d := by
  cases c with | false => cases h | true => exact ⟨rfl, h⟩
private theorem l_ite_none {c : Bool} {α : Type} {t : Option α} {d : α}
    (h : (if c then none else t) = some d) : c = false ∧ t = some d := by
  cases c with | true => cases h | false => exact ⟨rfl, h⟩

private def LebOp.toInstr : LebOp → Instr
  | .jeq a b t => .jeq a b t
  | .juge a b t => .juge a b t
  | .ld1 d a m => .ld1 d a m
  | .addI d a k m => .addI d a k m
  | .andI d a imm => .andI d a imm
  | .shlM d a s n m => .shlM d a s n m
  | .or_ d a b => .or d a b
  | .jtst a imm t => .jtst a imm t
  | .jntst a imm t => .jntst a imm t
  | .cmpI c d a imm sh => .cmpI c d a imm sh
  | .jnz c t => .jnz c t
  | .jeqI a imm t => .jeqI a imm t
  | .movI d imm => .movI d imm
  | .jmp t => .jmp t

private theorem classifyLebOp?_eq {o : Option Instr} {op : LebOp}
    (h : classifyLebOp? o = some op) : o = some op.toInstr := by
  rcases o with _ | ins; · cases h
  cases ins <;> cases h <;> rfl

private theorem lebPtrEnd_eq {fnE sz off : Nat} {slice : Array Instr} {p e : Slot} {ge : Bool}
    {fOff : Nat} (h : lebPtrEnd fnE sz slice[off]? = some (p, e, ge, fOff)) :
    LebPtrEndSpec fnE sz off fOff slice p e ge := by
  unfold lebPtrEnd at h
  rcases ho : classifyLebOp? slice[off]? with _ | op <;> rw [ho] at h; · cases h
  cases op <;> try cases h
  case jeq sP sE failPc =>
    obtain ⟨hc, hq⟩ := l_ite_some h; obtain ⟨rfl, rfl, rfl, rfl⟩ := hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.2, failPc, classifyLebOp?_eq ho, hc.1, rfl⟩
  case juge sP sE failPc =>
    obtain ⟨hc, hq⟩ := l_ite_some h; obtain ⟨rfl, rfl, rfl, rfl⟩ := hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.2, failPc, classifyLebOp?_eq ho, hc.1, rfl⟩

private theorem lebLd1_eq {o : Option Instr} {d a} (h : lebLd1 o = some (d, a)) :
    o = some (.ld1 d a 0xff) := by
  unfold lebLd1 at h; rcases ho : classifyLebOp? o with _ | op <;> rw [ho] at h; · cases h
  cases op <;> try cases h
  obtain ⟨hc, ⟨⟩⟩ := l_ite_some h; rw [← beq_iff_eq.mp hc]; exact classifyLebOp?_eq ho

private theorem lebAddI64_eq {imm0 : UInt64} {o : Option Instr} {d a}
    (h : lebAddI64 imm0 o = some (d, a)) : o = some (.addI d a imm0 0xffffffffffffffff) := by
  unfold lebAddI64 at h; rcases ho : classifyLebOp? o with _ | op <;> rw [ho] at h; · cases h
  cases op <;> try cases h
  obtain ⟨hc, ⟨⟩⟩ := l_ite_some h; simp only [Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.1, ← hc.2]; exact classifyLebOp?_eq ho

private theorem lebAndI7f_eq {o : Option Instr} {d a} (h : lebAndI7f o = some (d, a)) :
    o = some (.andI d a 0x7f) := by
  unfold lebAndI7f at h; rcases ho : classifyLebOp? o with _ | op <;> rw [ho] at h; · cases h
  cases op <;> try cases h
  obtain ⟨hc, ⟨⟩⟩ := l_ite_some h; rw [← beq_iff_eq.mp hc]; exact classifyLebOp?_eq ho

private theorem lebShlM64_eq {o : Option Instr} {d a s} (h : lebShlM64 o = some (d, a, s)) :
    o = some (.shlM d a s 64 0xffffffffffffffff) := by
  unfold lebShlM64 at h; rcases ho : classifyLebOp? o with _ | op <;> rw [ho] at h; · cases h
  cases op <;> try cases h
  obtain ⟨hc, ⟨⟩⟩ := l_ite_some h; simp only [Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.1, ← hc.2]; exact classifyLebOp?_eq ho

private theorem lebOr_eq {o : Option Instr} {d a b} (h : lebOr o = some (d, a, b)) :
    o = some (.or d a b) := by
  unfold lebOr at h; rcases ho : classifyLebOp? o with _ | op <;> rw [ho] at h; · cases h
  cases op <;> cases h; exact classifyLebOp?_eq ho

private theorem lebJtst80_eq {o : Option Instr} {a t} (h : lebJtst80 o = some (a, t)) :
    o = some (.jtst a 0x80 t) := by
  unfold lebJtst80 at h; rcases ho : classifyLebOp? o with _ | op <;> rw [ho] at h; · cases h
  cases op <;> try cases h
  obtain ⟨hc, ⟨⟩⟩ := l_ite_some h; rw [← beq_iff_eq.mp hc]; exact classifyLebOp?_eq ho

private theorem lebJntst_eq {imm0 : UInt64} {o : Option Instr} {a t}
    (h : lebJntst imm0 o = some (a, t)) : o = some (.jntst a imm0 t) := by
  unfold lebJntst at h; rcases ho : classifyLebOp? o with _ | op <;> rw [ho] at h; · cases h
  cases op <;> try cases h
  obtain ⟨hc, ⟨⟩⟩ := l_ite_some h; rw [← beq_iff_eq.mp hc]; exact classifyLebOp?_eq ho

private theorem lebCmpI2_0_eq {o : Option Instr} {d a imm}
    (h : lebCmpI2_0 o = some (d, a, imm)) : o = some (.cmpI 2 d a imm 0) := by
  unfold lebCmpI2_0 at h; rcases ho : classifyLebOp? o with _ | op <;> rw [ho] at h; · cases h
  cases op <;> try cases h
  obtain ⟨hc, ⟨⟩⟩ := l_ite_some h; simp only [Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.1, ← hc.2]; exact classifyLebOp?_eq ho

private theorem lebJnz_eq {o : Option Instr} {c t} (h : lebJnz o = some (c, t)) :
    o = some (.jnz c t) := by
  unfold lebJnz at h; rcases ho : classifyLebOp? o with _ | op <;> rw [ho] at h; · cases h
  cases op <;> cases h; exact classifyLebOp?_eq ho

private theorem lebJeqI0_eq {o : Option Instr} {a t} (h : lebJeqI0 o = some (a, t)) :
    o = some (.jeqI a 0 t) := by
  unfold lebJeqI0 at h; rcases ho : classifyLebOp? o with _ | op <;> rw [ho] at h; · cases h
  cases op <;> try cases h
  obtain ⟨hc, ⟨⟩⟩ := l_ite_some h; rw [← beq_iff_eq.mp hc]; exact classifyLebOp?_eq ho

private theorem lebMovI_eq {imm0 : UInt64} {o : Option Instr} {d}
    (h : lebMovI imm0 o = some d) : o = some (.movI d imm0) := by
  unfold lebMovI at h; rcases ho : classifyLebOp? o with _ | op <;> rw [ho] at h; · cases h
  cases op <;> try cases h
  obtain ⟨hc, rfl⟩ := l_ite_some h; rw [← beq_iff_eq.mp hc]; exact classifyLebOp?_eq ho

private theorem lebJmp_eq {o : Option Instr} {t} (h : lebJmp o = some t) :
    o = some (.jmp t) := by
  unfold lebJmp at h; rcases ho : classifyLebOp? o with _ | op <;> rw [ho] at h; · cases h
  cases op <;> cases h; exact classifyLebOp?_eq ho

private theorem matchLeb128Core?_spec {slice : Array Instr} {off : Nat}
    {sPtr sAcc sSh sByte sLo : Slot}
    (h : matchLeb128Core? slice off = some (sPtr, sAcc, sSh, sByte, sLo)) :
    LebCoreSpec slice off sPtr sAcc sSh sByte sLo := by
  unfold matchLeb128Core? at h
  rcases h0 : lebLd1 slice[off]? with _ | ⟨sB, sP⟩ <;> rw [h0] at h; · cases h
  rcases h1 : lebAddI64 1 slice[off + 1]? with _ | ⟨sP1, sP2⟩ <;> rw [h1] at h; · cases h
  rcases h2 : lebAndI7f slice[off + 2]? with _ | ⟨sL, sB1⟩ <;> rw [h2] at h; · cases h
  rcases h3 : lebShlM64 slice[off + 3]? with _ | ⟨sL1, sL2, sS⟩ <;> rw [h3] at h; · cases h
  rcases h4 : lebOr slice[off + 4]? with _ | ⟨sA, sX, sY⟩ <;> rw [h4] at h; · cases h
  dsimp only at h; obtain ⟨hc, hq⟩ := l_ite_some h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hc
  · exact ⟨lebLd1_eq h0, lebAddI64_eq h1, lebAndI7f_eq h2, lebShlM64_eq h3, Or.inl (lebOr_eq h4)⟩
  · exact ⟨lebLd1_eq h0, lebAddI64_eq h1, lebAndI7f_eq h2, lebShlM64_eq h3, Or.inr (lebOr_eq h4)⟩

private theorem matchSleb128Tail?_spec {fnEntry : Nat} {slice : Array Instr}
    {loopDoneOff doneOff : Nat} {sAcc sSh sByte sLo sTmp : Slot}
    (h : matchSleb128Tail? fnEntry slice loopDoneOff sAcc sSh sByte sLo sTmp = some doneOff) :
    LebSlebTailSpec fnEntry slice loopDoneOff doneOff sAcc sSh sByte sLo sTmp := by
  unfold matchSleb128Tail? at h
  by_cases hlt : loopDoneOff + 7 < slice.size; rotate_left
  · rw [ite_eq_right hlt] at h; cases h
  rw [ite_eq_left hlt] at h
  rcases h0 : lebJntst 0x40 slice[loopDoneOff]? with _ | ⟨sB0, dPc0⟩ <;> rw [h0] at h; · cases h
  dsimp only at h; obtain ⟨c0, h⟩ := l_ite_bind h
  rcases h1 : lebAddI64 7 slice[loopDoneOff + 1]? with _ | ⟨sS1, sS2⟩ <;> rw [h1] at h; · cases h
  dsimp only at h; obtain ⟨c1, h⟩ := l_ite_bind h
  rcases h2 : lebCmpI2_0 slice[loopDoneOff + 2]? with _ | ⟨sT0, sS3, i64⟩ <;> rw [h2] at h
  · cases h
  dsimp only at h; obtain ⟨c2, h⟩ := l_ite_bind h
  rcases h3 : lebJeqI0 slice[loopDoneOff + 3]? with _ | ⟨sT1, dPc1⟩ <;> rw [h3] at h; · cases h
  dsimp only at h; obtain ⟨c3, h⟩ := l_ite_bind h
  rcases h4 : lebMovI 0xffffffffffffffff slice[loopDoneOff + 4]? with _ | sL0 <;> rw [h4] at h
  · cases h
  dsimp only at h; obtain ⟨c4, h⟩ := l_ite_bind h
  rcases h5 : lebShlM64 slice[loopDoneOff + 5]? with _ | ⟨sL1, sL2, sS4⟩ <;> rw [h5] at h; · cases h
  dsimp only at h; obtain ⟨c5, h⟩ := l_ite_bind h
  rcases h6 : lebOr slice[loopDoneOff + 6]? with _ | ⟨sA0, sX, sY⟩ <;> rw [h6] at h; · cases h
  dsimp only at h; obtain ⟨c6, rfl⟩ := l_ite_some h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    at c0 c1 c2 c3 c4 c5 c6
  obtain ⟨⟨rfl, hle0⟩, hsub0⟩ := c0; obtain ⟨rfl, rfl⟩ := c1; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := c2
  obtain ⟨⟨rfl, hle1⟩, hsub1⟩ := c3; subst c4; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := c5
  obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := c6
  · exact ⟨rfl, hlt, ⟨dPc0, lebJntst_eq h0, hle0, hsub0⟩, lebAddI64_eq h1, lebCmpI2_0_eq h2,
      ⟨dPc1, lebJeqI0_eq h3, hle1, hsub1⟩, lebMovI_eq h4, lebShlM64_eq h5, Or.inl (lebOr_eq h6)⟩
  · exact ⟨rfl, hlt, ⟨dPc0, lebJntst_eq h0, hle0, hsub0⟩, lebAddI64_eq h1, lebCmpI2_0_eq h2,
      ⟨dPc1, lebJeqI0_eq h3, hle1, hsub1⟩, lebMovI_eq h4, lebShlM64_eq h5, Or.inr (lebOr_eq h6)⟩

private theorem validateLeb128Desc_props {ns : Nat} {liveIn : Array (Array Bool)}
    {d d' : Leb128KernelDesc} (hv : validateLeb128Desc ns liveIn d = some d') :
    d' = d ∧ LebValProps ns liveIn d := by
  unfold validateLeb128Desc at hv; dsimp only at hv
  obtain ⟨hc, rfl⟩ := l_ite_some hv
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
  exact ⟨rfl, {
    ptrEnd := h1.1.1.1.1.1, ptrAcc := h1.1.1.1.1.2, ptrSh := h1.1.1.1.2,
    endAcc := h1.1.1.2, endSh := h1.1.2, accSh := h1.2,
    bytePtr := h2.1.1.1.1.1.1.1.1.1.1.1.1, byteEnd := h2.1.1.1.1.1.1.1.1.1.1.1.2,
    byteAcc := h2.1.1.1.1.1.1.1.1.1.1.2, byteSh := h2.1.1.1.1.1.1.1.1.1.2,
    loPtr := h2.1.1.1.1.1.1.1.1.2, loEnd := h2.1.1.1.1.1.1.1.2,
    loAcc := h2.1.1.1.1.1.1.2, loSh := h2.1.1.1.1.1.2, loByte := h2.1.1.1.1.2,
    tmpPtr := h2.1.1.1.2, tmpEnd := h2.1.1.2, tmpAcc := h2.1.2, tmpSh := h2.2,
    ptrLt := h3.1.1.1.1.1.1, endLt := h3.1.1.1.1.1.2, accLt := h3.1.1.1.1.2,
    shLt := h3.1.1.1.2, byteLt := h3.1.1.2, loLt := h3.1.2, tmpLt := h3.2,
    maxPos := h4, maxLe := h5,
    doneSz := h6.1.1.1, doneDeadB := h6.1.1.2, doneDeadL := h6.1.2, doneDeadT := h6.2,
    failSz := h7.1.1.1, failDeadB := h7.1.1.2, failDeadL := h7.1.2, failDeadT := h7.2
  }⟩

private theorem lebTailPair_spec {fnEntry ns loopDoneOff : Nat} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {sAcc sSh sByte sLo sTmp : Slot}
    (mkD : Nat → Leb128KernelDesc) :
    let p := match matchSleb128Tail? fnEntry slice loopDoneOff sAcc sSh sByte sLo sTmp with
      | some dOff =>
        match validateLeb128Desc ns liveIn (mkD dOff) with
        | some _ => (true, dOff)
        | none => (false, loopDoneOff)
      | none => (false, loopDoneOff)
    (p.1 = false ∧ p.2 = loopDoneOff) ∨
      (p.1 = true ∧ LebSlebTailSpec fnEntry slice loopDoneOff p.2 sAcc sSh sByte sLo sTmp) := by
  cases ht : matchSleb128Tail? fnEntry slice loopDoneOff sAcc sSh sByte sLo sTmp with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some dOff =>
    dsimp only
    cases validateLeb128Desc ns liveIn (mkD dOff) with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some _ => exact Or.inr ⟨rfl, matchSleb128Tail?_spec ht⟩

private theorem matchLeb128LoopAt_spec {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {d : Leb128KernelDesc}
    (hchk : matchLeb128LoopAt fn slice liveIn hdr = some d) :
    d.zeroInit = false ∧ d.headerOff = hdr ∧ LebValProps fn.numSlots.toNat liveIn d ∧
    ∃ loopDoneOff,
      (d.isRotated = false ∧ LebUnrotSpec fn.entry.toNat slice d loopDoneOff) ∨
      (d.isRotated = true ∧ LebRotSpec fn.entry.toNat slice d loopDoneOff) := by
  unfold matchLeb128LoopAt at hchk
  cases hu : matchLeb128UnrotAt fn slice liveIn hdr with
  | some d1 =>
    rw [hu] at hchk; cases hchk
    unfold matchLeb128UnrotAt at hu; dsimp only at hu
    rcases he : lebPtrEnd fn.entry.toNat slice.size slice[hdr]? with _ | ⟨sPtr, sEnd, ge, failOff⟩
      <;> rw [he] at hu; · cases hu
    rcases hc : matchLeb128Core? slice (hdr + 1) with _ | ⟨sPtr', sAcc, sSh, sByte, sLo⟩
      <;> rw [hc] at hu; · cases hu
    dsimp only at hu; obtain ⟨hpeq, hu⟩ := l_ite_none hu
    have hsP : sPtr' = sPtr := by simpa [bne] using hpeq
    subst hsP
    rcases h6 : lebJntst 0x80 slice[hdr + 6]? with _ | ⟨sB', donePc⟩ <;> rw [h6] at hu; · cases hu
    rcases h7 : lebAddI64 7 slice[hdr + 7]? with _ | ⟨sS1, sS2⟩ <;> rw [h7] at hu; · cases hu
    rcases h8 : lebCmpI2_0 slice[hdr + 8]? with _ | ⟨sTmp, sS3, maxS⟩ <;> rw [h8] at hu; · cases hu
    rcases h9 : lebJnz slice[hdr + 9]? with _ | ⟨sT', backPc⟩ <;> rw [h9] at hu; · cases hu
    dsimp only at hu; obtain ⟨c1, hu⟩ := l_ite_bind hu; obtain ⟨c2, hu⟩ := l_ite_bind hu
    obtain ⟨rfl, hvp⟩ := validateLeb128Desc_props hu
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at c1 c2
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hdle⟩, hble⟩, hbsub⟩ := c1
    have h9eq := lebJnz_eq h9
    have hhdr9 : hdr + 9 < slice.size :=
      Nat.lt_of_not_ge fun h => by simp [Array.getElem?_eq_none h] at h9eq
    have hovP : hdr + 10 = failOff ∨
        ∃ ovPc, slice[hdr + 10]? = some (.jmp ovPc) ∧
          fn.entry.toNat ≤ ovPc.toNat ∧ ovPc.toNat - fn.entry.toNat = failOff := by
      have hov := c2.2
      by_cases h10 : hdr + 10 = failOff
      · exact Or.inl h10
      · rw [ite_eq_right h10] at hov
        rcases hj : lebJmp slice[hdr + 10]? with _ | ovPc <;> rw [hj] at hov; · cases hov
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hov
        exact Or.inr ⟨ovPc, lebJmp_eq hj, hov.1, hov.2⟩
    have hpEnd := lebPtrEnd_eq he
    exact ⟨rfl, rfl, hvp, donePc.toNat - fn.entry.toNat, Or.inl ⟨rfl,
      hpEnd, matchLeb128Core?_spec hc, ⟨donePc, lebJntst_eq h6, hdle, rfl⟩,
      lebAddI64_eq h7, lebCmpI2_0_eq h8, ⟨backPc, h9eq, hble, hbsub⟩,
      hovP, c2.1, hpEnd.1, hhdr9, lebTailPair_spec _⟩⟩
  | none =>
    rw [hu] at hchk; unfold matchLeb128RotAt at hchk; dsimp only at hchk
    rcases hc : matchLeb128Core? slice hdr with _ | ⟨sPtr, sAcc, sSh, sByte, sLo⟩
      <;> rw [hc] at hchk; · cases hchk
    rcases h5 : lebJtst80 slice[hdr + 5]? with _ | ⟨sB', contPc⟩ <;> rw [h5] at hchk; · cases hchk
    dsimp only at hchk; obtain ⟨c1, hchk⟩ := l_ite_bind hchk; obtain ⟨c2, hchk⟩ := l_ite_bind hchk
    let cOff := contPc.toNat - fn.entry.toNat
    rcases k0 : lebAddI64 7 slice[cOff]? with _ | ⟨sS1, sS2⟩ <;> rw [k0] at hchk; · cases hchk
    rcases k1 : lebCmpI2_0 slice[cOff + 1]? with _ | ⟨sTmp, sS3, maxS⟩ <;> rw [k1] at hchk
    · cases hchk
    rcases k2 : lebJeqI0 slice[cOff + 2]? with _ | ⟨sT', failPc0⟩ <;> rw [k2] at hchk; · cases hchk
    rcases k3 : lebPtrEnd fn.entry.toNat slice.size slice[cOff + 3]? with
      _ | ⟨sPtr', sEnd, ge, failOff⟩ <;> rw [k3] at hchk; · cases hchk
    rcases k4 : lebJmp slice[cOff + 4]? with _ | backPc <;> rw [k4] at hchk; · cases hchk
    dsimp only at hchk; obtain ⟨c3, hchk⟩ := l_ite_bind hchk
    obtain ⟨rfl, hvp⟩ := validateLeb128Desc_props hchk
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at c1 c2 c3
    obtain ⟨rfl, hcle⟩ := c1
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hfle⟩, hfsub⟩, hble⟩, hbsub⟩ := c3
    have k4eq := lebJmp_eq k4
    have hcont4 : cOff + 4 < slice.size :=
      Nat.lt_of_not_ge fun h => by simp [Array.getElem?_eq_none h] at k4eq
    exact ⟨rfl, rfl, hvp, hdr + 6, Or.inr ⟨rfl,
      matchLeb128Core?_spec hc, ⟨contPc, lebJtst80_eq h5, hcle, rfl⟩, rfl, c2.2,
      lebAddI64_eq k0, lebCmpI2_0_eq k1, ⟨failPc0, lebJeqI0_eq k2, hfle, hfsub⟩,
      lebPtrEnd_eq k3, ⟨backPc, k4eq, hble, hbsub⟩, hcont4, lebTailPair_spec _⟩⟩

/-- Complete structural unpack theorem for `checkLeb128KernelAt` (`0` `Instr` splitters). -/
public theorem checkLeb128KernelAt_unpack {fns : Array FnInfo} {fn : FnInfo}
    {slice : Array Instr} {liveIn : Array (Array Bool)} {hdr : Nat} {desc : Leb128KernelDesc}
    (hchk : checkLeb128KernelAt fns fn slice liveIn hdr = some desc) :
    (∃ (s1 s2 : Slot) (d0 : Leb128KernelDesc) (loopDoneOff : Nat),
      desc = { d0 with zeroInit := true, headerOff := hdr } ∧
      d0.zeroInit = false ∧ d0.headerOff = hdr + 2 ∧
      slice[hdr]? = some (.movI s1 0) ∧ slice[hdr + 1]? = some (.movI s2 0) ∧
      ((s1 = d0.sSh ∧ s2 = d0.sAcc) ∨ (s1 = d0.sAcc ∧ s2 = d0.sSh)) ∧
      LebValProps fn.numSlots.toNat liveIn d0 ∧
      ((d0.isRotated = false ∧ LebUnrotSpec fn.entry.toNat slice d0 loopDoneOff) ∨
       (d0.isRotated = true ∧ LebRotSpec fn.entry.toNat slice d0 loopDoneOff))) ∨
    (∃ loopDoneOff,
      desc.zeroInit = false ∧ desc.headerOff = hdr ∧
      LebValProps fn.numSlots.toNat liveIn desc ∧
      ((desc.isRotated = false ∧ LebUnrotSpec fn.entry.toNat slice desc loopDoneOff) ∨
       (desc.isRotated = true ∧ LebRotSpec fn.entry.toNat slice desc loopDoneOff))) := by
  unfold checkLeb128KernelAt at hchk; dsimp only at hchk
  obtain ⟨_, hchk⟩ := l_ite_none hchk
  cases hz : matchLeb128ZeroInitAt fn slice liveIn hdr with
  | some dZ =>
    rw [hz] at hchk; cases hchk; left
    unfold matchLeb128ZeroInitAt at hz
    rcases m0 : lebMovI 0 slice[hdr]? with _ | s1 <;> rw [m0] at hz; · cases hz
    rcases m1 : lebMovI 0 slice[hdr + 1]? with _ | s2 <;> rw [m1] at hz; · cases hz
    dsimp only at hz
    rcases hl : matchLeb128LoopAt fn slice liveIn (hdr + 2) with _ | d0 <;> rw [hl] at hz
    · cases hz
    dsimp only at hz; obtain ⟨hc, rfl⟩ := l_ite_some hz
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
    obtain ⟨hzi, hhdr0, hvp0, ldOff, hcases0⟩ := matchLeb128LoopAt_spec hl
    exact ⟨s1, s2, d0, ldOff, rfl, hzi, hhdr0, lebMovI_eq m0, lebMovI_eq m1, hc.1, hvp0, hcases0⟩
  | none =>
    rw [hz] at hchk; dsimp only at hchk; obtain ⟨_, hchk⟩ := l_ite_none hchk
    obtain ⟨hzi, hhdr, hvp, ldOff, hcases⟩ := matchLeb128LoopAt_spec hchk
    exact Or.inr ⟨ldOff, hzi, hhdr, hvp, hcases⟩

end UnpackLemmas

/-- Fast linear filter checking whether an instruction is a 64-bit dynamic shift (`shlM`). -/
@[inline] public def isLeb128TriggerInstr : Instr → Bool
  | .shlM _ _ _ 64 0xffffffffffffffff => true
  | _ => false

/-- Discover and validate all generic LEB128 kernels in function `fn`. -/
private def recognizeFnLeb128Kernels (P : Prog) (fn : FnInfo) : Array Leb128KernelDesc :=
  let slice := extractSlice P.code fn
  if !slice.any isLeb128TriggerInstr then #[]
  else
    let liveIn := computeLiveHints P.fns fn slice
    if !checkFnLive P.fns fn slice liveIn then #[]
    else
      Id.run do
        let mut acc : Array Leb128KernelDesc := #[]
        for hdr in [:slice.size] do
          match checkLeb128KernelAt P.fns fn slice liveIn hdr with
          | none => pure ()
          | some desc => acc := acc.push desc
        return acc

/-- Discover and validate all generic LEB128 kernels across program `P`. -/
public def recognizeProgLeb128Kernels (P : Prog) : Array (Nat × Leb128KernelDesc) :=
  Id.run do
    let mut acc : Array (Nat × Leb128KernelDesc) := #[]
    for fnIdx in [:P.fns.size] do
      let fn := P.fns[fnIdx]!
      for d in recognizeFnLeb128Kernels P fn do
        acc := acc.push (fnIdx, d)
    return acc

@[expose] public section

/-! ## 5. Side-Table Liveness & Validation Helpers (Wave-2 `Pack64` Interface) -/

/-- Check that every frame slot read by `execLeb128KernelHi` is live in `row`. -/
def leb128DescSlotsLive (row : Array Bool) (d : Leb128KernelDesc) : Bool :=
  row.getD d.sPtr.toNat false &&
  row.getD d.sEnd.toNat false &&
  (d.zeroInit || (row.getD d.sAcc.toNat false && row.getD d.sSh.toNat false))

/-- Validate an array of `(fnIdx, Leb128KernelDesc)` side-table entries against `P`. -/
def checkLeb128SideTable (P : Prog) (entries : Array (Nat × Leb128KernelDesc)) : Bool :=
  allBelow entries.size fun i =>
    let (fnIdx, d) := entries.getD i (0, default)
    match P.fns[fnIdx]? with
    | none => false
    | some fn =>
      let slice := extractSlice P.code fn
      let liveIn := computeLiveHints P.fns fn slice
      checkFnLive P.fns fn slice liveIn &&
        checkLeb128KernelAt P.fns fn slice liveIn d.headerOff == some d &&
        leb128DescSlotsLive (liveIn.getD d.headerOff #[]) d

end

/-! ## 6. Pure Algebraic & Bit-Level Decoder Lemmas -/

/-- `UInt64` shift-left with `sh % 64` equals `<<< sh` (matches `shlM _ _ _ 64 0xffff..`). -/
public theorem u64_shl_mod64 (x sh : UInt64) : x <<< (sh % 64) = x <<< sh := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft, UInt64.toNat_mod]
  change (x.toNat <<< (sh.toNat % 64 % 64)) % 2 ^ 64 = (x.toNat <<< (sh.toNat % 64)) % 2 ^ 64
  rw [Nat.mod_mod]

/-- Masking a `UInt8.toUInt64` by `0xff` is identity (matches `ld1 _ _ 0xff`). -/
public theorem u8_toUInt64_and_ff (b : UInt8) : b.toUInt64 &&& 0xff = b.toUInt64 := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_and, UInt8.toNat_toUInt64]
  change b.toNat &&& (2 ^ 8 - 1) = b.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt b.toNat_lt]

/-- Bit-test `(b.toUInt64 &&& mask.toUInt64) == 0` agrees with `(b &&& mask) == 0`. -/
public theorem u8_and_eq_zero_iff_u64 (b mask : UInt8) :
    ((b.toUInt64 &&& mask.toUInt64) == 0) = ((b &&& mask) == 0) := by
  have h1 : (b.toUInt64 &&& mask.toUInt64).toNat = (b &&& mask).toNat := by
    rw [UInt64.toNat_and, UInt8.toNat_and, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64]
  by_cases hz : (b &&& mask).toNat = 0
  · have hA : b.toUInt64 &&& mask.toUInt64 = 0 := UInt64.toNat.inj (by rw [h1, hz]; rfl)
    have hB : b &&& mask = 0 := UInt8.toNat.inj hz
    simp [hA, hB]
  · have hA : b.toUInt64 &&& mask.toUInt64 ≠ 0 := fun h => hz (by rw [← h1, h]; rfl)
    have hB : b &&& mask ≠ 0 := fun h => hz (by rw [h]; rfl)
    simp [beq_false_of_ne hA, beq_false_of_ne hB]

/-- ZigZag round-trip identity: `decodeZigZag64 (encodeZigZag64 s) = s` for every `s : UInt64`. -/
public theorem decodeZigZag64_encode (s : UInt64) : decodeZigZag64 (encodeZigZag64 s) = s := by
  unfold decodeZigZag64 encodeZigZag64
  apply UInt64.toNat.inj
  have h1 : (s >>> 63).toNat = 0 ∨ (s >>> 63).toNat = 1 := by
    rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 by decide,
      Nat.shiftRight_eq_div_pow]
    have := s.toNat_lt; omega
  have hshl1 : (s <<< 1).toNat = (s.toNat * 2) % 2 ^ 64 := by
    rw [UInt64.toNat_shiftLeft, show (1 : UInt64).toNat % 64 = 1 by decide, Nat.shiftLeft_eq]
  rcases h1 with hz | ho
  · have hshr0 : s >>> 63 = 0 := UInt64.toNat.inj hz
    have hlt63 : s.toNat < 2 ^ 63 := by
      rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 by decide,
        Nat.shiftRight_eq_div_pow] at hz; omega
    have hmul : (s <<< 1).toNat = s.toNat * 2 := by rw [hshl1, Nat.mod_eq_of_lt (by omega)]
    have hand0 : (s <<< 1 &&& 1 : UInt64) = 0 := by
      apply UInt64.toNat.inj; rw [UInt64.toNat_and, hmul]
      change (s.toNat * 2) &&& (2 ^ 1 - 1) = 0
      rw [Nat.and_two_pow_sub_one_eq_mod]; omega
    simp only [hshr0, show (0 : UInt64) - 0 = 0 from rfl,
      show ∀ x : UInt64, x ^^^ 0 = x from fun x => UInt64.toNat.inj (by simp),
      hand0]
    rw [UInt64.toNat_shiftRight, hmul, show (1 : UInt64).toNat % 64 = 1 by decide,
      Nat.shiftRight_eq_div_pow]; omega
  · have hshr1 : s >>> 63 = 1 := UInt64.toNat.inj ho
    have hge63 : 2 ^ 63 ≤ s.toNat := by
      rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 by decide,
        Nat.shiftRight_eq_div_pow] at ho; omega
    have hsLt := s.toNat_lt
    have hmul : (s <<< 1).toNat = s.toNat * 2 - 2 ^ 64 := by
      rw [hshl1]
      have hsplit : s.toNat * 2 = (s.toNat * 2 - 2 ^ 64) + 2 ^ 64 := by omega
      rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hxorAll : ∀ x : UInt64, (x ^^^ 0xffffffffffffffff).toNat = 2 ^ 64 - 1 - x.toNat := by
      intro x
      apply Nat.eq_of_testBit_eq; intro i
      rw [UInt64.toNat_xor]
      by_cases hi : i < 64
      · rw [Nat.testBit_xor]
        have hall : (0xffffffffffffffff : UInt64).toNat.testBit i = true := by
          change (2 ^ 64 - 1).testBit i = true; rw [Nat.testBit_two_pow_sub_one]; simp [hi]
        rw [hall, Bool.xor_true]
        have hsub : (2 ^ 64 - 1 - x.toNat).testBit i = !(x.toNat.testBit i) := by
          have := Nat.testBit_two_pow_sub_succ (n := 64) (x := x.toNat) x.toNat_lt i
          simpa [hi] using this
        exact hsub.symm
      · have h1 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (x ^^^ 0xffffffffffffffff).toNat_lt
          (Nat.pow_le_pow_right (by omega) (by omega : 64 ≤ i)))
        have h2 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
          (by omega : 2 ^ 64 - 1 - x.toNat < 2 ^ 64)
          (Nat.pow_le_pow_right (by omega) (by omega : 64 ≤ i)))
        rw [← UInt64.toNat_xor, h1, h2]
    have hsub1 : (0 : UInt64) - 1 = 0xffffffffffffffff := by decide
    rw [hshr1, hsub1]
    have huNat : (s <<< 1 ^^^ 0xffffffffffffffff).toNat = 2 ^ 64 - 1 - (s.toNat * 2 - 2 ^ 64) := by
      rw [hxorAll, hmul]
    have hand1 : ((s <<< 1 ^^^ 0xffffffffffffffff) &&& 1 : UInt64) = 1 := by
      apply UInt64.toNat.inj; rw [UInt64.toNat_and, huNat]
      change (2 ^ 64 - 1 - (s.toNat * 2 - 2 ^ 64)) &&& (2 ^ 1 - 1) = 1
      rw [Nat.and_two_pow_sub_one_eq_mod]; omega
    rw [hand1, hsub1, hxorAll, UInt64.toNat_shiftRight, huNat,
      show (1 : UInt64).toNat % 64 = 1 by decide, Nat.shiftRight_eq_div_pow]
    omega

/-- Reference specification unfolding for `scanLeb128U64` (preserving pure `Nat`-indexed
1-step + `scanLeb128Cont ... 10` semantics). -/
public theorem scanLeb128U64_eq_spec (mem : ByteArray) (ptr endPtr acc sh maxShift : UInt64)
    (ptrCmpGe isRotated : Bool) :
    scanLeb128U64 mem ptr endPtr acc sh maxShift ptrCmpGe isRotated =
      if maxShift ≤ 70 && sh ≤ 0xfffffffffffffff8 then
        if !isRotated && leb128AtEnd ptrCmpGe ptr endPtr then
          some { exit := .fail, ptr := ptr, acc := acc, sh := sh, lastByte := 0 }
        else if h0 : ptr.toNat < mem.size then
          let b0 := mem[ptr.toNat]'h0
          let ptr1 := ptr + 1
          let acc1 := acc ||| ((b0.toUInt64 &&& 0x7f) <<< sh)
          if (b0 &&& 0x80) == 0 then
            some { exit := .done, ptr := ptr1, acc := acc1, sh := sh, lastByte := b0 }
          else
            let sh1 := sh + 7
            if sh1 < maxShift then
              scanLeb128Cont mem ptr1 endPtr acc1 sh1 maxShift ptrCmpGe 10
            else
              some { exit := .fail, ptr := ptr1, acc := acc1, sh := sh1, lastByte := b0 }
        else none
      else none := by
  have hlarge : scanLeb128U64 mem ptr endPtr acc sh maxShift ptrCmpGe isRotated =
      scanLeb128U64Large mem ptr endPtr acc sh maxShift ptrCmpGe isRotated := by
    unfold scanLeb128U64
    split
    · rename_i hmem; exact withScanLeb128U64USize_some_eq_large mem hmem _ _ _ _ _ _ _
    · rfl
  rw [hlarge]
  unfold scanLeb128U64Large
  simp only [scanLeb128Cont_eq_large]

/-- Reference specification unfolding for `execLeb128KernelHi`. -/
public theorem execLeb128KernelHi_eq_spec (desc : Leb128KernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) :
    execLeb128KernelHi desc hi mem hhi =
      if mem.size < USize.size then
        if hPtr : desc.sPtr.toNat * 8 + 7 < hi.size then
          if hEnd : desc.sEnd.toNat * 8 + 7 < hi.size then
            if hAcc : desc.sAcc.toNat * 8 + 7 < hi.size then
              if hSh : desc.sSh.toNat * 8 + 7 < hi.size then
                let ptr0 := Frame.get hi desc.sPtr hPtr hhi
                let endPtr := Frame.get hi desc.sEnd hEnd hhi
                let acc0 := if desc.zeroInit then 0 else Frame.get hi desc.sAcc hAcc hhi
                let sh0 := if desc.zeroInit then 0 else Frame.get hi desc.sSh hSh hhi
                let res? :=
                  if desc.signExt then
                    scanLeb128I64 mem ptr0 endPtr acc0 sh0 desc.maxShift desc.ptrCmpGe
                      desc.isRotated
                  else
                    scanLeb128U64 mem ptr0 endPtr acc0 sh0 desc.maxShift desc.ptrCmpGe
                      desc.isRotated
                match res? with
                | none => none
                | some r =>
                  let hi1 := Frame.set hi desc.sPtr r.ptr hPtr hhi
                  have hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sPtr r.ptr hPtr hhi
                  have hhi1 : hi1.size < USize.size := by rw [hsz1]; exact hhi
                  have hAcc1 : desc.sAcc.toNat * 8 + 7 < hi1.size := by rw [hsz1]; exact hAcc
                  let hi2 := Frame.set hi1 desc.sAcc r.acc hAcc1 hhi1
                  have hsz2 : hi2.size = hi.size := by
                    rw [Frame.set_size hi1 desc.sAcc r.acc hAcc1 hhi1, hsz1]
                  have hhi2 : hi2.size < USize.size := by rw [hsz2]; exact hhi
                  have hSh2 : desc.sSh.toNat * 8 + 7 < hi2.size := by rw [hsz2]; exact hSh
                  let hi3 := Frame.set hi2 desc.sSh r.sh hSh2 hhi2
                  some (r.exit, hi3)
              else none
            else none
          else none
        else none
      else none := by
  unfold execLeb128KernelHi
  by_cases hmem : mem.size < USize.size
  · simp only [hmem, ↓reduceDIte]
    by_cases hPtr : desc.sPtr.toNat * 8 + 7 < hi.size
    · have hPtrU : slotByteOkU hi.usize desc.sPtr = true := (slotByteOkU_iff hhi desc.sPtr).mpr hPtr
      simp only [hPtr, hPtrU, ↓reduceDIte]
      by_cases hEnd : desc.sEnd.toNat * 8 + 7 < hi.size
      · have hEndU : slotByteOkU hi.usize desc.sEnd = true :=
          (slotByteOkU_iff hhi desc.sEnd).mpr hEnd
        simp only [hEnd, hEndU, ↓reduceDIte]
        by_cases hAcc : desc.sAcc.toNat * 8 + 7 < hi.size
        · have hAccU : slotByteOkU hi.usize desc.sAcc = true :=
            (slotByteOkU_iff hhi desc.sAcc).mpr hAcc
          simp only [hAcc, hAccU, ↓reduceDIte]
          by_cases hSh : desc.sSh.toNat * 8 + 7 < hi.size
          · have hShU : slotByteOkU hi.usize desc.sSh = true :=
              (slotByteOkU_iff hhi desc.sSh).mpr hSh
            simp only [hSh, hShU, ↓reduceDIte]
            rw [withScanLeb128U64USize_eq hmem]
            unfold scanLeb128I64
            generalize scanLeb128U64 mem (Frame.get hi desc.sPtr hPtr hhi)
              (Frame.get hi desc.sEnd hEnd hhi)
              (if desc.zeroInit then 0 else Frame.get hi desc.sAcc hAcc hhi)
              (if desc.zeroInit then 0 else Frame.get hi desc.sSh hSh hhi)
              desc.maxShift desc.ptrCmpGe desc.isRotated = res?
            cases res? with
            | none => cases desc.signExt <;> rfl
            | some r =>
              cases hse : desc.signExt <;> dsimp only <;> rw [withSlebExt_eq]
              · simp
              · simp only [↓reduceIte]
                unfold applySleb128SignExt withSlebExt
                cases hex : r.exit <;> dsimp only <;>
                  first | rfl | (split <;> first | rfl | (split <;> rfl))
          · have hShU : ¬ (slotByteOkU hi.usize desc.sSh = true) :=
              fun h => hSh ((slotByteOkU_iff hhi desc.sSh).mp h)
            simp only [hSh, hShU, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
        · have hAccU : ¬ (slotByteOkU hi.usize desc.sAcc = true) :=
            fun h => hAcc ((slotByteOkU_iff hhi desc.sAcc).mp h)
          simp only [hAcc, hAccU, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
      · have hEndU : ¬ (slotByteOkU hi.usize desc.sEnd = true) :=
          fun h => hEnd ((slotByteOkU_iff hhi desc.sEnd).mp h)
        simp only [hEnd, hEndU, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
    · have hPtrU : ¬ (slotByteOkU hi.usize desc.sPtr = true) :=
        fun h => hPtr ((slotByteOkU_iff hhi desc.sPtr).mp h)
      simp only [hPtr, hPtrU, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
  · simp only [hmem, ↓reduceDIte, ↓reduceIte]

/-- 1-byte fast-path specification of `scanLeb128U64`: when `b0 < 0x80` (`(b0 &&& 0x80) == 0`),
`scanLeb128U64` terminates in `O(1)` without entering `scanLeb128Cont`. -/
public theorem scanLeb128U64_oneByte_fast {mem : ByteArray} {ptr endPtr acc sh maxShift : UInt64}
    {ptrCmpGe isRotated : Bool}
    (hmax : maxShift ≤ 70) (hsh : sh ≤ 0xfffffffffffffff8)
    (hnotEnd : isRotated = true ∨ leb128AtEnd ptrCmpGe ptr endPtr = false)
    (hptr : ptr.toNat < mem.size) (hb0 : ((mem[ptr.toNat]'hptr) &&& 0x80) = 0) :
    scanLeb128U64 mem ptr endPtr acc sh maxShift ptrCmpGe isRotated =
      some {
        exit := .done
        ptr := ptr + 1
        acc := acc ||| (((mem[ptr.toNat]'hptr).toUInt64 &&& 0x7f) <<< sh)
        sh := sh
        lastByte := mem[ptr.toNat]'hptr
      } := by
  have hcond : (maxShift ≤ 70 && sh ≤ 0xfffffffffffffff8) = true := by simp [hmax, hsh]
  have hne : (!isRotated && leb128AtEnd ptrCmpGe ptr endPtr) = false := by
    cases hnotEnd with
    | inl hr => simp [hr]
    | inr he => simp [he]
  rw [scanLeb128U64_eq_spec]
  simp only [hcond, hne, hptr, hb0, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true, beq_self_eq_true]

/-- Fuel sufficiency: whenever `sh < maxShift ≤ 70`, `scanLeb128Cont` depends only on `rem`
being large enough (`maxShift.toNat ≤ sh.toNat + 7 * rem`), so `rem = 10` never exhausts fuel. -/
public theorem scanLeb128Cont_fuel_eq {mem : ByteArray} {ptr endPtr acc sh maxShift : UInt64}
    {ptrCmpGe : Bool} {rem1 rem2 : Nat}
    (hmax : maxShift ≤ 70) (hsh : sh < maxShift)
    (hf1 : maxShift.toNat ≤ sh.toNat + 7 * rem1)
    (hf2 : maxShift.toNat ≤ sh.toNat + 7 * rem2) :
    scanLeb128Cont mem ptr endPtr acc sh maxShift ptrCmpGe rem1 =
      scanLeb128Cont mem ptr endPtr acc sh maxShift ptrCmpGe rem2 := by
  simp only [scanLeb128Cont_eq_large]
  exact scanLeb128ContLarge_fuel_eq hmax hsh hf1 hf2

/-- Single-step unfolding of `scanLeb128Cont` for `rem + 1`. -/
public theorem scanLeb128Cont_succ (mem : ByteArray) (ptr endPtr acc sh maxShift : UInt64)
    (ptrCmpGe : Bool) (rem : Nat) :
    scanLeb128Cont mem ptr endPtr acc sh maxShift ptrCmpGe (rem + 1) =
      if leb128AtEnd ptrCmpGe ptr endPtr then
        some { exit := .fail, ptr := ptr, acc := acc, sh := sh, lastByte := 0 }
      else if h : ptr.toNat < mem.size then
        let b := mem[ptr.toNat]'h
        let ptr' := ptr + 1
        let acc' := acc ||| ((b.toUInt64 &&& 0x7f) <<< sh)
        if (b &&& 0x80) == 0 then
          some { exit := .done, ptr := ptr', acc := acc', sh := sh, lastByte := b }
        else
          let sh' := sh + 7
          if sh' < maxShift then
            scanLeb128Cont mem ptr' endPtr acc' sh' maxShift ptrCmpGe rem
          else
            some { exit := .fail, ptr := ptr', acc := acc', sh := sh', lastByte := b }
      else none := by
  simp only [scanLeb128Cont_eq_large]
  rfl

end LeanQbe.T.FastInterp
