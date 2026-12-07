/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.ByteArrayLE
public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.Mem
public import LeanQbe.T.FastInterp.Frame
public import LeanQbe.T.FastInterp.VMTypes
public import LeanQbe.T.FastInterp.CallBank
public import LeanQbe.T.FastInterp.Fuse

/-!
# Guarded Pure-Lean `Nat` Fast Path for `bn_divmod` (`LeanQbe.T.FastInterp.NatDivKernel`)

Tier-1 FastInterp PR-E: pure-Lean (zero new `@[extern]`, zero `unsafe`, zero `partial`,
zero new `Instr` constructors) guarded `Nat.div`/`Nat.mod` fast path for `bn_divmod`:

* `decodeLimbsLE`: balanced divide-and-conquer shift-and-or little-endian limb decoder over
  existing `ByteArray.ugetUInt64LE`.
* `encodeLimbsLE` / `encodeLimbsLEAux`: hybrid little-endian limb encoder over existing
  `ByteArray.usetUInt64LE` with `v == 0` zero-tail short-circuit (`zeroLimbsLE`) and balanced
  divide-and-conquer splitting above `64` limbs.
* `natDivModRangesOk` / `natDivModGuard`: `O(1)` unboxed `UInt64` safety & profitability guard
  checking `na ≥ 4`, `nb ≥ 2`, `na, nb < 2^28`, all 4 byte ranges in bounds, all 6 interval pairs
  disjoint (outputs disjoint from inputs and from each other, plus inputs disjoint for
  `bnDivModSpec`), and top limb of `b` nonzero.
* `natDivModMemFast` / `natDivModMem`: guarded linear-memory `bn_divmod` fast path returning
  `none` on guard failure to fall through to the original bytecode.
* `natDivModStep` / `natDivModBankStep`: whole-function VM (`VM.State`) and `CallBank`
  (`BankCfg` / `BankOut`, pure-bytecode `Pack64VM` BigNum library opcode ready) step functions.
* `checkCodeSegAt` / `sliceHasNoCalls` / `checkBnDivModSlice` / `checkEntryArgsLive`: decidable
  structural validators for `Pack64` side-table attachment.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-! ## 1. Pure-Lean `USize` Offset Arithmetic Helper -/

/-- Exact `USize` offset arithmetic for limb index `k ≤ n` within `[off, off + n * 8) ⊆ [0, sz)`. -/
public theorem natDiv_usize_add_mul8_toNat {off : USize} {k n sz : Nat}
    (hk : k ≤ n) (h : off.toNat + n * 8 ≤ sz) (hsz : sz < USize.size) :
    (off + USize.ofNat (k * 8)).toNat = off.toNat + k * 8 := by
  have hsz' : sz < 2 ^ System.Platform.numBits := hsz
  have hk8 : k * 8 < 2 ^ System.Platform.numBits := by omega
  have hof : (USize.ofNat (k * 8)).toNat = k * 8 := by
    change (k * 8) % 2 ^ System.Platform.numBits = k * 8
    exact Nat.mod_eq_of_lt hk8
  rw [USize.toNat_add, hof, Nat.mod_eq_of_lt (by omega)]

public theorem natDiv_usize_add8_toNat {off : USize} {k sz : Nat}
    (h : off.toNat + (k + 1) * 8 ≤ sz) (hsz : sz < USize.size) :
    (off + 8).toNat = off.toNat + 8 := by
  have hsz' : sz < 2 ^ System.Platform.numBits := hsz
  have h8lt : 8 < 2 ^ System.Platform.numBits := by omega
  have h8 : (8 : USize).toNat = 8 := by
    change 8 % 2 ^ System.Platform.numBits = 8
    exact Nat.mod_eq_of_lt h8lt
  rw [USize.toNat_add, h8, Nat.mod_eq_of_lt (by omega)]

/-! ## 2. Balanced Shift-and-Or `decodeLimbsLE` & Hybrid `encodeLimbsLE` -/

/-- Pure-Lean balanced divide-and-conquer shift-and-or little-endian decoder of `n` `UInt64` limbs
starting at byte offset `off`, using existing `ByteArray.ugetUInt64LE`. -/
@[expose] public def decodeLimbsLE (mem : ByteArray) (off : USize) (n : Nat)
    (h : off.toNat + n * 8 ≤ mem.size) (hsz : mem.size < USize.size) : Nat :=
  if h0 : n = 0 then
    0
  else if h1 : n = 1 then
    (mem.ugetUInt64LE off (by omega)).toNat
  else
    let mid := n / 2
    let lo := decodeLimbsLE mem off mid (by omega) hsz
    let hiOff := off + USize.ofNat (mid * 8)
    have hhiOff : hiOff.toNat = off.toNat + mid * 8 :=
      natDiv_usize_add_mul8_toNat (by omega) h hsz
    let hi := decodeLimbsLE mem hiOff (n - mid) (by omega) hsz
    if hi == 0 then lo else lo ||| (hi <<< (mid * 64))
termination_by n

/-- Tail-recursive zero-limb writer for `n` `UInt64` limbs starting at `off`, returning a
size-preserving subtype (erased at runtime) over `ByteArray.usetUInt64LE`. -/
@[expose] public def zeroLimbsLEAux (mem : ByteArray) (off : USize) (n : Nat)
    (h : off.toNat + n * 8 ≤ mem.size) (hsz : mem.size < USize.size) :
    { out : ByteArray // out.size = mem.size } :=
  match n with
  | 0 => ⟨mem, rfl⟩
  | k + 1 =>
    let mem1 := mem.usetUInt64LE off 0 (by omega)
    have hsz1 : mem1.size = mem.size := ByteArray.size_usetUInt64LE mem off 0 (by omega)
    let off1 := off + 8
    have hoff1 : off1.toNat = off.toNat + 8 := natDiv_usize_add8_toNat h hsz
    let res := zeroLimbsLEAux mem1 off1 k (by omega) (by rw [hsz1]; exact hsz)
    ⟨res.1, res.2.trans hsz1⟩

/-- Tail-recursive zero-limb writer for `n` `UInt64` limbs starting at `off`. -/
@[expose, inline] public def zeroLimbsLE (mem : ByteArray) (off : USize) (n : Nat)
    (h : off.toNat + n * 8 ≤ mem.size) (hsz : mem.size < USize.size) : ByteArray :=
  (zeroLimbsLEAux mem off n h hsz).1

/-- Iterative little-endian limb writer using `UInt64.ofNat` + `>>> 64` with immediate `v == 0`
short-circuit to `zeroLimbsLEAux` (fast for `n ≤ 64`, zero heap ops on trailing zero limbs). -/
@[expose] public def encodeLimbsIterAux (mem : ByteArray) (off : USize) (n : Nat) (v : Nat)
    (h : off.toNat + n * 8 ≤ mem.size) (hsz : mem.size < USize.size) :
    { out : ByteArray // out.size = mem.size } :=
  match n with
  | 0 => ⟨mem, rfl⟩
  | k + 1 =>
    if v == 0 then
      zeroLimbsLEAux mem off (k + 1) h hsz
    else
      let mem1 := mem.usetUInt64LE off (UInt64.ofNat v) (by omega)
      have hsz1 : mem1.size = mem.size :=
        ByteArray.size_usetUInt64LE mem off (UInt64.ofNat v) (by omega)
      let off1 := off + 8
      have hoff1 : off1.toNat = off.toNat + 8 := natDiv_usize_add8_toNat h hsz
      let res := encodeLimbsIterAux mem1 off1 k (v >>> 64) (by omega) (by rw [hsz1]; exact hsz)
      ⟨res.1, res.2.trans hsz1⟩

/-- Pure-Lean little-endian encoder of `v % 2^(64 * n)` into `n` `UInt64` limbs starting at `off`,
returning a size-preserving subtype (erased at runtime, fixed-`sz` motive for fast kernel WF).
Uses `zeroLimbsLEAux` on `v == 0`, iterative `>>> 64` for `n ≤ 64`, and balanced divide-and-conquer
splitting for `n > 64`. -/
@[expose] public def encodeLimbsLEAux (sz : Nat) (hsz : sz < USize.size) (n : Nat)
    (mem : ByteArray) (hm : mem.size = sz) (off : USize) (v : Nat)
    (h : off.toNat + n * 8 ≤ sz) : { out : ByteArray // out.size = sz } :=
  if v == 0 then
    let res := zeroLimbsLEAux mem off n (by omega) (by omega)
    ⟨res.1, res.2.trans hm⟩
  else if h64 : n ≤ 64 then
    let res := encodeLimbsIterAux mem off n v (by omega) (by omega)
    ⟨res.1, res.2.trans hm⟩
  else
    let mid := n / 2
    let sh := mid * 64
    let hi := v >>> sh
    let lo := v - (hi <<< sh)
    let res1 := encodeLimbsLEAux sz hsz mid mem hm off lo (by omega)
    let hiOff := off + USize.ofNat (mid * 8)
    have hhiOff : hiOff.toNat = off.toNat + mid * 8 :=
      natDiv_usize_add_mul8_toNat (by omega) h hsz
    encodeLimbsLEAux sz hsz (n - mid) res1.1 res1.2 hiOff hi (by omega)
termination_by n

/-- Pure-Lean little-endian encoder of `v % 2^(64 * n)` into `n` `UInt64` limbs starting at `off`
over existing `ByteArray.usetUInt64LE`. -/
@[expose, inline] public def encodeLimbsLE (mem : ByteArray) (off : USize) (n : Nat) (v : Nat)
    (h : off.toNat + n * 8 ≤ mem.size) (hsz : mem.size < USize.size) : ByteArray :=
  (encodeLimbsLEAux mem.size hsz n mem rfl off v h).1

/-! ## 3. `O(1)` Safety & Profitability Guards -/

/-- Minimum dividend limb count (`na ≥ 4`) for `Nat` fast-path dispatch. -/
public abbrev natDivModMinNa : UInt64 := 4

/-- Minimum divisor limb count (`nb ≥ 2`) for `Nat` fast-path dispatch. -/
public abbrev natDivModMinNb : UInt64 := 2

/-- Strict limb-count upper bound (`< 2^28`, guaranteeing `8 * n < 2^31 < 2^32 ≤ USize.size`). -/
public abbrev natDivModMaxLimbs : UInt64 := 0x10000000

/-- `O(1)` overflow-free check that byte range `[p, p + bytes)` lies within `[0, sz)`. -/
@[expose, inline] public def rangeInBoundsU64 (sz p bytes : UInt64) : Bool :=
  p ≤ sz && bytes ≤ sz - p

/-- `O(1)` check that two in-bounds byte intervals `[l1, l1 + len1)` and `[l2, l2 + len2)`
are disjoint (`l1 + len1 ≤ l2 ∨ l2 + len2 ≤ l1`). -/
@[expose, inline] public def rangesDisjointU64 (l1 len1 l2 len2 : UInt64) : Bool :=
  l1 + len1 ≤ l2 || l2 + len2 ≤ l1

/-- `O(1)` bounds, profitability, and pairwise-disjointness check for `bn_divmod(a,na,b,nb,q,r)`
against linear memory size `sz = mem.size.toUInt64`:
* `4 ≤ na < 2^28` and `2 ≤ nb < 2^28`
* `[a, a + 8*na)`, `[b, b + 8*nb)`, `[q, q + 8*na)`, `[r, r + 8*nb)` all in `[0, sz)`
* Outputs `q`, `r` disjoint from inputs `a`, `b` and from each other, and `a` disjoint from `b`
  (satisfying `bnDivModSpec`'s `array64 a ⋆ array64 b ⋆ array64 q ⋆ array64 r`). -/
@[expose, inline] public def natDivModRangesOk (sz a na b nb q r : UInt64) : Bool :=
  let aBytes := na <<< 3
  let bBytes := nb <<< 3
  natDivModMinNa ≤ na && na < natDivModMaxLimbs &&
  natDivModMinNb ≤ nb && nb < natDivModMaxLimbs &&
  rangeInBoundsU64 sz a aBytes &&
  rangeInBoundsU64 sz b bBytes &&
  rangeInBoundsU64 sz q aBytes &&
  rangeInBoundsU64 sz r bBytes &&
  rangesDisjointU64 q aBytes a aBytes &&
  rangesDisjointU64 q aBytes b bBytes &&
  rangesDisjointU64 r bBytes a aBytes &&
  rangesDisjointU64 r bBytes b bBytes &&
  rangesDisjointU64 q aBytes r bBytes &&
  rangesDisjointU64 a aBytes b bBytes

private theorem u64_shl3_of_lt_2p28 {n : UInt64} (hn : n < natDivModMaxLimbs) :
    (n <<< 3).toNat = n.toNat * 8 := by
  have hlt : n.toNat < 0x10000000 := hn
  rw [UInt64.toNat_shiftLeft, show (3 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftLeft_eq,
    show (2 : Nat) ^ 3 = 8 from rfl]
  exact Nat.mod_eq_of_lt (by omega)

private theorem rangeInBoundsU64_nat {memSize : Nat} {p bytes : UInt64}
    (hsz : memSize < USize.size)
    (hok : rangeInBoundsU64 memSize.toUInt64 p bytes = true) :
    p.toUSize.toNat = p.toNat ∧ p.toNat + bytes.toNat ≤ memSize := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hszNat : memSize.toUInt64.toNat = memSize := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  unfold rangeInBoundsU64 at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have hpLe : p.toNat ≤ memSize := by
    have : p.toNat ≤ memSize.toUInt64.toNat := hok.1; omega
  have hdiff : (memSize.toUInt64 - p).toNat = memSize - p.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hok.1, hszNat]
  have hbLe : bytes.toNat ≤ memSize - p.toNat := by
    have : bytes.toNat ≤ (memSize.toUInt64 - p).toNat := hok.2; omega
  have hpUsz : p.toUSize.toNat = p.toNat := by
    have hsz' : memSize < 2 ^ System.Platform.numBits := hsz
    rw [UInt64.toNat_toUSize]
    exact Nat.mod_eq_of_lt
      (by simpa [USize.size] using (show p.toNat < 2 ^ System.Platform.numBits by omega))
  exact ⟨hpUsz, by omega⟩

public theorem natDivMod_a_lt {memSize : Nat} {a na b nb q r : UInt64}
    (hsz : memSize < USize.size) (h : natDivModRangesOk memSize.toUInt64 a na b nb q r = true) :
    a.toUSize.toNat + na.toNat * 8 ≤ memSize := by
  unfold natDivModRangesOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have ⟨haU, haB⟩ := rangeInBoundsU64_nat hsz h.1.1.1.1.1.1.1.1.1.2
  rw [haU, ← u64_shl3_of_lt_2p28 h.1.1.1.1.1.1.1.1.1.1.1.1.2]
  exact haB

public theorem natDivMod_b_lt {memSize : Nat} {a na b nb q r : UInt64}
    (hsz : memSize < USize.size) (h : natDivModRangesOk memSize.toUInt64 a na b nb q r = true) :
    b.toUSize.toNat + nb.toNat * 8 ≤ memSize := by
  unfold natDivModRangesOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have ⟨hbU, hbB⟩ := rangeInBoundsU64_nat hsz h.1.1.1.1.1.1.1.1.2
  rw [hbU, ← u64_shl3_of_lt_2p28 h.1.1.1.1.1.1.1.1.1.1.2]
  exact hbB

public theorem natDivMod_q_lt {memSize : Nat} {a na b nb q r : UInt64}
    (hsz : memSize < USize.size) (h : natDivModRangesOk memSize.toUInt64 a na b nb q r = true) :
    q.toUSize.toNat + na.toNat * 8 ≤ memSize := by
  unfold natDivModRangesOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have ⟨hqU, hqB⟩ := rangeInBoundsU64_nat hsz h.1.1.1.1.1.1.1.2
  rw [hqU, ← u64_shl3_of_lt_2p28 h.1.1.1.1.1.1.1.1.1.1.1.1.2]
  exact hqB

public theorem natDivMod_r_lt {memSize : Nat} {a na b nb q r : UInt64}
    (hsz : memSize < USize.size) (h : natDivModRangesOk memSize.toUInt64 a na b nb q r = true) :
    r.toUSize.toNat + nb.toNat * 8 ≤ memSize := by
  unfold natDivModRangesOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have ⟨hrU, hrB⟩ := rangeInBoundsU64_nat hsz h.1.1.1.1.1.1.2
  rw [hrU, ← u64_shl3_of_lt_2p28 h.1.1.1.1.1.1.1.1.1.1.2]
  exact hrB

public theorem natDivMod_topLimb_lt {memSize : Nat} {a na b nb q r : UInt64}
    (hsz : memSize < USize.size) (h : natDivModRangesOk memSize.toUInt64 a na b nb q r = true) :
    (b + ((nb - 1) <<< 3)).toUSize.toNat + 8 ≤ memSize := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  unfold natDivModRangesOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hnbGe : 2 ≤ nb.toNat := h.1.1.1.1.1.1.1.1.1.1.1.2
  have hnbLt : nb.toNat < 0x10000000 := h.1.1.1.1.1.1.1.1.1.1.2
  have ⟨hbU, hbB⟩ := rangeInBoundsU64_nat hsz h.1.1.1.1.1.1.1.1.2
  have hbShl : (nb <<< 3).toNat = nb.toNat * 8 :=
    u64_shl3_of_lt_2p28 h.1.1.1.1.1.1.1.1.1.1.2
  have h1Le : (1 : UInt64) ≤ nb := UInt64.le_iff_toNat_le.mpr (by change 1 ≤ nb.toNat; omega)
  have hsub : (nb - 1).toNat = nb.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ h1Le]; rfl
  have hsubLt : nb - 1 < natDivModMaxLimbs := by
    rw [UInt64.lt_iff_toNat_lt, hsub]; change nb.toNat - 1 < 0x10000000; omega
  have hshlSub : ((nb - 1) <<< 3).toNat = (nb.toNat - 1) * 8 := by
    rw [u64_shl3_of_lt_2p28 hsubLt, hsub]
  have hadd : (b + ((nb - 1) <<< 3)).toNat = b.toNat + (nb.toNat - 1) * 8 := by
    rw [UInt64.toNat_add, hshlSub, Nat.mod_eq_of_lt (by omega)]
  have huszTop : (b + ((nb - 1) <<< 3)).toUSize.toNat = b.toNat + (nb.toNat - 1) * 8 := by
    have hsz' : memSize < 2 ^ System.Platform.numBits := hsz
    rw [UInt64.toNat_toUSize, hadd]
    exact Nat.mod_eq_of_lt
      (by simpa [USize.size] using
        (show b.toNat + (nb.toNat - 1) * 8 < 2 ^ System.Platform.numBits by omega))
  omega

/-- Full `O(1)` runtime guard for `bn_divmod(a, na, b, nb, q, r)` including top-limb nonzero
check on `b[nb - 1]`. -/
@[expose, inline] public def natDivModGuardFast (mem : ByteArray) (hsz : mem.size < USize.size)
    (a na b nb q r : UInt64) : Bool :=
  if hcore : natDivModRangesOk mem.size.toUInt64 a na b nb q r = true then
    mem.ugetUInt64LE (b + ((nb - 1) <<< 3)).toUSize (natDivMod_topLimb_lt hsz hcore) != 0
  else
    false

/-- Standalone `O(1)` runtime guard (also checking `mem.size < USize.size`). -/
@[expose, inline] public def natDivModGuard (mem : ByteArray) (a na b nb q r : UInt64) : Bool :=
  if hsz : mem.size < USize.size then
    natDivModGuardFast mem hsz a na b nb q r
  else
    false

/-! ## 4. Guarded Pure-Lean `Nat` `bn_divmod` Memory Kernel & VM / `CallBank` Steps -/

/-- Guarded pure-Lean `Nat` division-remainder kernel on linear memory `mem` (erased `hsz`).
Returns `some mem'` with `q := a / b` and `r := a % b` on the fast path, or `none` to fall back
to the original bytecode. -/
@[expose] public def natDivModMemFast (mem : ByteArray) (hsz : mem.size < USize.size)
    (a na b nb q r : UInt64) : Option ByteArray :=
  if hcore : natDivModRangesOk mem.size.toUInt64 a na b nb q r = true then
    let topOff := (b + ((nb - 1) <<< 3)).toUSize
    if mem.ugetUInt64LE topOff (natDivMod_topLimb_lt hsz hcore) != 0 then
      let aVal := decodeLimbsLE mem a.toUSize na.toNat (natDivMod_a_lt hsz hcore) hsz
      let bVal := decodeLimbsLE mem b.toUSize nb.toNat (natDivMod_b_lt hsz hcore) hsz
      let qVal := aVal / bVal
      let rVal := aVal - qVal * bVal
      let res1 := encodeLimbsLEAux mem.size hsz na.toNat mem rfl q.toUSize qVal
        (natDivMod_q_lt hsz hcore)
      let res2 := encodeLimbsLEAux mem.size hsz nb.toNat res1.1 res1.2 r.toUSize rVal
        (natDivMod_r_lt hsz hcore)
      some res2.1
    else
      none
  else
    none

/-- Standalone guarded pure-Lean `Nat` division-remainder kernel on `mem : ByteArray`. -/
@[expose] public def natDivModMem (mem : ByteArray) (a na b nb q r : UInt64) : Option ByteArray :=
  if hsz : mem.size < USize.size then
    natDivModMemFast mem hsz a na b nb q r
  else
    none

public theorem natDiv_slot_lt6_ok {hi : ByteArray} (h48 : 48 ≤ hi.size) (i : UInt16)
    (hi6 : i.toNat < 6) : Frame.SlotOk hi i := by
  unfold Frame.SlotOk; omega

/-- Whole-function guarded `bn_divmod` fast step on concrete `VM.State`.
Reads `(a, na, b, nb, q, r)` from slots `0..5` of `s.hi`, checks `s.retCount == 0` and
`natDivModGuardFast`, updates linear memory via `Nat.div`/`Nat.mod`, and returns to caller
(or `.done [] mem'` on empty stack). Returns `none` to fall through to original bytecode. -/
@[expose] public def natDivModStep (s : VM.State)
    (hhi : s.hi.size < USize.size) (hmem : s.mem.size < USize.size) : Option VM.StepOut :=
  if h48 : 48 ≤ s.hi.size then
    if s.retCount == 0 then
      let a  := Frame.get s.hi 0 (natDiv_slot_lt6_ok h48 0 (by decide)) hhi
      let na := Frame.get s.hi 1 (natDiv_slot_lt6_ok h48 1 (by decide)) hhi
      let b  := Frame.get s.hi 2 (natDiv_slot_lt6_ok h48 2 (by decide)) hhi
      let nb := Frame.get s.hi 3 (natDiv_slot_lt6_ok h48 3 (by decide)) hhi
      let q  := Frame.get s.hi 4 (natDiv_slot_lt6_ok h48 4 (by decide)) hhi
      let r  := Frame.get s.hi 5 (natDiv_slot_lt6_ok h48 5 (by decide)) hhi
      match natDivModMemFast s.mem hmem a na b nb q r with
      | none => none
      | some mem' =>
        match s.stk with
        | [] => some (.done [] mem')
        | saved :: rest =>
          some (.next ⟨saved.pc, saved.hi, mem', rest, saved.retCount⟩)
    else
      none
  else
    none

/-- Whole-function guarded `bn_divmod` fast step over `CallBank` (`BankCfg` / `BankOut`), ready for
Wave-2 dispatch as a standard BigNum library opcode in pure-bytecode `Pack64VM`. Returns `none`
to fall through to the original bytecode. -/
@[expose] public def natDivModBankStep (hi mem : ByteArray) (bank : CallBank)
    (hhi : hi.size < USize.size) (hmem : mem.size < USize.size) (hbank : CallBankOk bank)
    (hstk : match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount) :
    Option BankOut :=
  if h48 : 48 ≤ hi.size then
    if hrc : bank.retCount = 0 then
      let a  := Frame.get hi 0 (natDiv_slot_lt6_ok h48 0 (by decide)) hhi
      let na := Frame.get hi 1 (natDiv_slot_lt6_ok h48 1 (by decide)) hhi
      let b  := Frame.get hi 2 (natDiv_slot_lt6_ok h48 2 (by decide)) hhi
      let nb := Frame.get hi 3 (natDiv_slot_lt6_ok h48 3 (by decide)) hhi
      let q  := Frame.get hi 4 (natDiv_slot_lt6_ok h48 4 (by decide)) hhi
      let r  := Frame.get hi 5 (natDiv_slot_lt6_ok h48 5 (by decide)) hhi
      match natDivModMemFast mem hmem a na b nb q r with
      | none => none
      | some mem' =>
        have hres : Frame.SliceOk hi 0 bank.retCount := by
          rw [hrc]
          exact ⟨by decide, fun i hi0 => by cases hi0⟩
        some (CallBank.execRet hi mem' bank 0 hhi hbank hres hstk)
    else
      none
  else
    none

/-! ## 5. Decidable Structural Validators (`Pack64` Side-Table Attachment) -/

/-- Decidable check that `code[base + idx .. base + seg.size)` equals `seg[idx ..)`. -/
@[expose] public def checkCodeSegAtAux (code : Array Instr) (base : Nat) (seg : Array Instr)
    (hle : base + seg.size ≤ code.size) (idx : Nat) : Bool :=
  if h : idx < seg.size then
    (code[base + idx]'(by omega) == seg[idx]'h) && checkCodeSegAtAux code base seg hle (idx + 1)
  else
    true
termination_by seg.size - idx

/-- Decidable check that `code[base .. base + seg.size)` equals `seg` verbatim. -/
@[expose] public def checkCodeSegAt (code : Array Instr) (base : Nat) (seg : Array Instr) : Bool :=
  if hle : base + seg.size ≤ code.size then
    checkCodeSegAtAux code base seg hle 0
  else
    false

/-- Decidable check that an instruction is not a `.call`. -/
@[expose, inline] public def instrNotCall : Instr → Bool
  | .call .. => false
  | _ => true

/-- Decidable check that a function bytecode slice contains zero `.call` instructions
(true for `bn_divmod` after `fiPrepass bignumFiPlan`, which inlines `bn_zero` and `bn_cmp_fixed`).
-/
@[expose] public def sliceHasNoCalls (seg : Array Instr) : Bool :=
  seg.all instrNotCall

/-- Decidable structural check that function `fnIdx` of `P` has signature `(6 args, 0 rets)` and
exact bytecode slice `expected` at `info.entry`. -/
@[expose] public def checkBnDivModSlice (P : Prog) (fnIdx : Nat) (expected : Array Instr) : Bool :=
  match P.fns[fnIdx]? with
  | none => false
  | some info =>
    info.arity == 6 &&
    info.retCount == 0 &&
    info.codeLen.toNat == expected.size &&
    checkCodeSegAt P.code info.entry.toNat expected

/-- Decidable check that no other function `j ≠ fnIdx` in `P.fns` has code range covering
`entryPc` (ensuring unique function identification at `entryPc` under `dirtyOk = true`). -/
@[expose] public def checkFnEntryUnique (P : Prog) (fnIdx : Nat) (entryPc : Nat) : Bool :=
  rangeAll 0 P.fns.size fun j =>
    if j == fnIdx then true
    else
      match P.fns[j]? with
      | none => true
      | some f =>
        !(decide (f.entry.toNat ≤ entryPc) && decide (entryPc < f.entry.toNat + f.codeLen.toNat))

/-- Decidable check that all `arity` entry argument slots `0 .. arity - 1` are live at function
`fnIdx`'s entry PC and `fnIdx` uniquely owns its entry PC (required when attaching a whole-function
BigNum library opcode under `dirtyOk = true`). -/
@[expose] public def checkEntryArgsLive (P : Prog) (fnIdx : Nat) (arity : Nat) : Bool :=
  match P.fns[fnIdx]? with
  | none => false
  | some fn =>
    let slice := extractSlice P.code fn
    let liveBits := computeLiveHintsBits P.fns fn slice
    let row0 := liveBits.getD 0 #[]
    checkFnEntryUnique P fnIdx fn.entry.toNat &&
    rangeAll 0 arity (fun u => liveBitGet row0 u)

end LeanQbe.T.FastInterp
