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
public import LeanQbe.T.FastInterp.FuseLive
public import LeanQbe.T.FastInterp.NatDivKernel

/-!
# Guarded Pure-Lean `Nat.gcd` Stdlib Kernel for `bn_nat_gcd` (`LeanQbe.T.FastInterp.NatGcdKernel`)

Pure-Lean (zero new `@[extern]`, zero `unsafe`, zero `partial`, zero new `Instr` constructors,
`M1`-clean with zero proof imports) guarded `Nat.gcd` fast path for `bn_nat_gcd(rt, a, b) -> res`:

* `natGcdLimbLen`: canonical limb count (`0` for `0`, `n.log2 / 64 + 1` for `n > 0`).
* `natGcdLimbs` / `natGcdWriteLimbsFast`: pure-Lean `Nat.gcd` on multi-limb `ByteArray` slices
  reusing `NatDivKernel`'s balanced `decodeLimbsLE` and hybrid `encodeLimbsLEAux`.
* `decodeNatArgFast` / `natGcdRtOk` / `natGcdGuardFast` / `natGcdGuard`: `O(1)` runtime safety
  and canonical-representation guards matching `bn_nat_gcd`'s `BigNumRtWf` / `natRep` /
  `natGcdOk` preconditions.
* `natGcdAllocMpzFast` / `natGcdMemFast` / `natGcdMem`: guarded linear-memory `bn_nat_gcd` fast
  path supporting both unboxed scalar (`g < 2^63`, zero heap allocation) and canonical boxed MPZ
  (`g ≥ 2^63`, deterministic bump-arena allocation matching `lcnf_alloc` + `lcnf_nat_alloc` +
  `bn_copy` byte-for-byte), returning `none` on any guard/freelist/OOM failure to fall through
  safely to the original bytecode.
* `natGcdKernelStep` / `natGcdBankStep`: whole-function VM (`VM.State`) and `CallBank`
  (`BankCfg` / `BankOut`, pure-bytecode `Pack64VM` ready) step functions.
* `checkBnNatGcdSlice` / `collectCallClosure` / `checkBnNatGcdClosure`: decidable structural
  validators for post-Lehmer `bn_nat_gcd` (including its 7-function closed call graph in
  `bignumFiOptMod`).
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-! ## 1. `LcnfC0BigNumRt` Layout Constants & Pure `USize` Offset Helpers -/

/-- Dynamic heap object tag for canonical MPZ `Nat` / `Int` objects (`lcnf_rt.h`). -/
public abbrev natGcdMpzTag : UInt64 := 250

/-- Maximum MPZ limb count supported by `LcnfC0Rt` (`0x01fffffd = 33554429`). -/
public abbrev natGcdMaxLimbs : UInt64 := 0x01fffffd

/-- Exclusive upper bound on scratch limb capacity (`< 2^28`, so `8 * cap < 2^31 < USize.size`). -/
public abbrev natGcdMaxScrCap : UInt64 := 0x10000000

/-- Byte size of `LcnfC0BigNumRt` (`33672` base slab + `scratch` + `scratch_cap`). -/
public abbrev natGcdRtSize : UInt64 := 33688

/-- Byte offset of `free_list[64]` in `LcnfC0BigNumRt`. -/
public abbrev natGcdFreeListOff : UInt64 := 33024

/-- Byte offset of `s.large_free` in `LcnfC0BigNumRt`. -/
public abbrev natGcdLargeFreeOff : UInt64 := 33536

/-- Byte offset of `s.cur` in `LcnfC0BigNumRt`. -/
public abbrev natGcdCurOff : UInt64 := 33552

/-- Byte offset of `s.end` in `LcnfC0BigNumRt`. -/
public abbrev natGcdEndOff : UInt64 := 33560

/-- Byte offset of `s.st.allocs` in `LcnfC0BigNumRt`. -/
public abbrev natGcdAllocsOff : UInt64 := 33608

/-- Byte offset of `s.st.live` in `LcnfC0BigNumRt`. -/
public abbrev natGcdLiveOff : UInt64 := 33624

/-- Byte offset of `s.st.peak_live` in `LcnfC0BigNumRt`. -/
public abbrev natGcdPeakLiveOff : UInt64 := 33632

/-- Byte offset of `s.st.bytes` in `LcnfC0BigNumRt`. -/
public abbrev natGcdBytesOff : UInt64 := 33664

/-- Byte offset of `scratch` in `LcnfC0BigNumRt`. -/
public abbrev natGcdScrOff : UInt64 := 33672

/-- Byte offset of `scratch_cap` in `LcnfC0BigNumRt`. -/
public abbrev natGcdScrCapOff : UInt64 := 33680

/-- 48-bit virtual-address-space bound matching `RtC0State.Bounded48`. -/
public abbrev natGcdBound48 : UInt64 := 0x1000000000000

public theorem natGcd_rangeInBounds_nat {memSize : Nat} {p bytes : UInt64}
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

public theorem natGcd_add_off_toUSize {memSize : Nat} {base off : UInt64} {len : Nat}
    (hsz : memSize < USize.size)
    (hfit : base.toNat + off.toNat + len ≤ memSize) :
    (base + off).toUSize.toNat = base.toNat + off.toNat ∧
    (base + off).toUSize.toNat + len ≤ memSize := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hsz' : memSize < 2 ^ System.Platform.numBits := hsz
  have hadd : (base + off).toNat = base.toNat + off.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hus : (base + off).toUSize.toNat = base.toNat + off.toNat := by
    rw [UInt64.toNat_toUSize, hadd]
    exact Nat.mod_eq_of_lt
      (by simpa [USize.size] using
        (show base.toNat + off.toNat < 2 ^ System.Platform.numBits by omega))
  exact ⟨hus, by omega⟩

public theorem natGcd_shl3_lt_2p28 {n : UInt64} (hn : n < natGcdMaxScrCap) :
    (n <<< 3).toNat = n.toNat * 8 := by
  have hlt : n.toNat < 0x10000000 := hn
  rw [UInt64.toNat_shiftLeft, show (3 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftLeft_eq,
    show (2 : Nat) ^ 3 = 8 from rfl]
  exact Nat.mod_eq_of_lt (by omega)

/-! ## 2. Pure-Lean Multi-Limb `Nat.gcd` Primitives (`natGcdLimbs`, `natGcdWriteLimbsFast`) -/

/-- Canonical little-endian 64-bit limb count of `n : Nat` (`0` for `0`, `n.log2 / 64 + 1` for
`n > 0`), matching `Runtime.Ref.limbLenNat` definitionally. -/
@[expose, inline] public def natGcdLimbLen (n : Nat) : Nat :=
  if n = 0 then 0 else n.log2 / 64 + 1

/-- Pure-Lean multi-limb `Nat.gcd` over two little-endian `UInt64` limb slices in `mem`. -/
@[expose, inline] public def natGcdLimbs (mem : ByteArray) (hsz : mem.size < USize.size)
    (a : USize) (na : Nat) (ha : a.toNat + na * 8 ≤ mem.size)
    (b : USize) (nb : Nat) (hb : b.toNat + nb * 8 ≤ mem.size) : Nat :=
  Nat.gcd (decodeLimbsLE mem a na ha hsz) (decodeLimbsLE mem b nb hb hsz)

/-- Guarded raw limb-slice `Nat.gcd` kernel writing the trimmed canonical limbs of `gcd(a, b)`
into `[out, out + 8 * tg)` and returning `(tg, mem')`, or `none` if bounds/capacity/disjointness
checks fail. -/
@[expose] public def natGcdWriteLimbsFast (mem : ByteArray) (hsz : mem.size < USize.size)
    (a na b nb out outCap : UInt64) : Option (UInt64 × ByteArray) :=
  if hna : na < natGcdMaxScrCap then
    if hnb : nb < natGcdMaxScrCap then
      if hoc : outCap < natGcdMaxScrCap then
        let aBytes := na <<< 3
        let bBytes := nb <<< 3
        let oBytes := outCap <<< 3
        if ha : rangeInBoundsU64 mem.size.toUInt64 a aBytes = true then
          if hb : rangeInBoundsU64 mem.size.toUInt64 b bBytes = true then
            if ho : rangeInBoundsU64 mem.size.toUInt64 out oBytes = true then
              if rangesDisjointU64 out oBytes a aBytes &&
                 rangesDisjointU64 out oBytes b bBytes then
                have haN := natGcd_rangeInBounds_nat hsz ha
                have hbN := natGcd_rangeInBounds_nat hsz hb
                have hoN := natGcd_rangeInBounds_nat hsz ho
                have haFit : a.toUSize.toNat + na.toNat * 8 ≤ mem.size := by
                  rw [haN.1, ← natGcd_shl3_lt_2p28 hna]; exact haN.2
                have hbFit : b.toUSize.toNat + nb.toNat * 8 ≤ mem.size := by
                  rw [hbN.1, ← natGcd_shl3_lt_2p28 hnb]; exact hbN.2
                have hoFit : out.toUSize.toNat + outCap.toNat * 8 ≤ mem.size := by
                  rw [hoN.1, ← natGcd_shl3_lt_2p28 hoc]; exact hoN.2
                let g := natGcdLimbs mem hsz a.toUSize na.toNat haFit b.toUSize nb.toNat hbFit
                let tg := natGcdLimbLen g
                if htg : tg ≤ outCap.toNat then
                  let res := encodeLimbsLEAux mem.size hsz tg mem rfl out.toUSize g (by omega)
                  some (UInt64.ofNat tg, res.1)
                else none
              else none
            else none
          else none
        else none
      else none
    else none
  else none

/-! ## 3. `O(1)` Runtime Operand Decoder, Guard & Deterministic Bump MPZ Allocator -/

public theorem natGcd_mpzTop_lt {memSize : Nat} {pLimbs n : UInt64}
    (hsz : memSize < USize.size)
    (hn1 : (1 : UInt64) ≤ n) (hnMax : n ≤ natGcdMaxLimbs)
    (hlim : rangeInBoundsU64 memSize.toUInt64 pLimbs (n <<< 3) = true) :
    (pLimbs + ((n - 1) <<< 3)).toUSize.toNat + 8 ≤ memSize := by
  have hnLt : n < natGcdMaxScrCap := UInt64.lt_iff_toNat_lt.mpr (by
    have hle : n.toNat ≤ natGcdMaxLimbs.toNat := hnMax
    have h1 : natGcdMaxLimbs.toNat = 0x01fffffd := rfl
    have h2 : natGcdMaxScrCap.toNat = 0x10000000 := rfl
    omega)
  have hlimN := natGcd_rangeInBounds_nat hsz hlim
  have hnShl : (n <<< 3).toNat = n.toNat * 8 := natGcd_shl3_lt_2p28 hnLt
  have hnGe1 : 1 ≤ n.toNat := hn1
  have hsub : (n - 1).toNat = n.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ hn1]; rfl
  have hsubLt : n - 1 < natGcdMaxScrCap := UInt64.lt_iff_toNat_lt.mpr (by
    have : n.toNat < natGcdMaxScrCap.toNat := hnLt
    omega)
  have hshlSub : ((n - 1) <<< 3).toNat = (n.toNat - 1) * 8 := by
    rw [natGcd_shl3_lt_2p28 hsubLt, hsub]
  exact (natGcd_add_off_toUSize hsz (by rw [hshlSub]; omega)).2

public theorem natGcd_mpzLimbs_lt {memSize : Nat} {pLimbs n : UInt64}
    (hsz : memSize < USize.size) (hnMax : n ≤ natGcdMaxLimbs)
    (hlim : rangeInBoundsU64 memSize.toUInt64 pLimbs (n <<< 3) = true) :
    pLimbs.toUSize.toNat + n.toNat * 8 ≤ memSize := by
  have hnLt : n < natGcdMaxScrCap := UInt64.lt_iff_toNat_lt.mpr (by
    have hle : n.toNat ≤ natGcdMaxLimbs.toNat := hnMax
    have h1 : natGcdMaxLimbs.toNat = 0x01fffffd := rfl
    have h2 : natGcdMaxScrCap.toNat = 0x10000000 := rfl
    omega)
  have hlimN := natGcd_rangeInBounds_nat hsz hlim
  rw [hlimN.1, ← natGcd_shl3_lt_2p28 hnLt]
  exact hlimN.2

/-- `O(1)` check that runtime `Nat` word `w` is either a valid unboxed scalar or a well-formed,
in-bounds canonical MPZ heap object; returns `some nLimbs` without decoding the limbs. -/
@[expose] public def decodeNatArgHeaderOk (mem : ByteArray) (hsz : mem.size < USize.size)
    (w : UInt64) : Option Nat :=
  if (w &&& 1) != 0 then
    let v := w >>> 1
    some (if v == 0 then 0 else 1)
  else if w != 0 && (w &&& 7) == 0 then
    if h16 : rangeInBoundsU64 mem.size.toUInt64 w 16 = true then
      have h16N := natGcd_rangeInBounds_nat hsz h16
      have hw0 : w.toUSize.toNat + 8 ≤ mem.size := by
        rw [h16N.1]; have := h16N.2; change w.toNat + 16 ≤ mem.size at this; omega
      have hw8 : (w + 8).toUSize.toNat + 8 ≤ mem.size :=
        (natGcd_add_off_toUSize hsz (by
          have := h16N.2; change w.toNat + 16 ≤ mem.size at this
          change w.toNat + 8 + 8 ≤ mem.size; omega)).2
      let hdr := mem.ugetUInt64LE w.toUSize hw0
      let metaW := mem.ugetUInt64LE (w + 8).toUSize hw8
      let tag := hdr >>> 56
      let other := (hdr >>> 48) &&& 0xff
      let cap := metaW &&& 0xffffffff
      let n := metaW >>> 32
      if hhdr : tag == natGcdMpzTag && other == 0 && (hdr &&& 0x80000000) == 0 &&
          n == cap && 1 ≤ n && n ≤ natGcdMaxLimbs then
        have hn1 : (1 : UInt64) ≤ n := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hhdr; exact hhdr.1.2
        have hnMax : n ≤ natGcdMaxLimbs := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hhdr; exact hhdr.2
        let pLimbs : UInt64 := w + 16
        if hlim : rangeInBoundsU64 mem.size.toUInt64 pLimbs (n <<< 3) = true then
          let topLimb := mem.ugetUInt64LE (pLimbs + ((n - 1) <<< 3)).toUSize
            (natGcd_mpzTop_lt hsz hn1 hnMax hlim)
          if topLimb != 0 && (n != 1 || 0x8000000000000000 ≤ topLimb) then
            some n.toNat
          else none
        else none
      else none
    else none
  else none

/-- Decode runtime `Nat` operand `w` (unboxed scalar or canonical boxed MPZ) from linear memory
`mem`, returning `some (val, nLimbs)` or `none` on any malformed/out-of-bounds representation. -/
@[expose] public def decodeNatArgFast (mem : ByteArray) (hsz : mem.size < USize.size)
    (w : UInt64) : Option (Nat × Nat) :=
  if (w &&& 1) != 0 then
    let v := w >>> 1
    some (v.toNat, if v == 0 then 0 else 1)
  else if w != 0 && (w &&& 7) == 0 then
    if h16 : rangeInBoundsU64 mem.size.toUInt64 w 16 = true then
      have h16N := natGcd_rangeInBounds_nat hsz h16
      have hw0 : w.toUSize.toNat + 8 ≤ mem.size := by
        rw [h16N.1]; have := h16N.2; change w.toNat + 16 ≤ mem.size at this; omega
      have hw8 : (w + 8).toUSize.toNat + 8 ≤ mem.size :=
        (natGcd_add_off_toUSize hsz (by
          have := h16N.2; change w.toNat + 16 ≤ mem.size at this
          change w.toNat + 8 + 8 ≤ mem.size; omega)).2
      let hdr := mem.ugetUInt64LE w.toUSize hw0
      let metaW := mem.ugetUInt64LE (w + 8).toUSize hw8
      let tag := hdr >>> 56
      let other := (hdr >>> 48) &&& 0xff
      let cap := metaW &&& 0xffffffff
      let n := metaW >>> 32
      if hhdr : tag == natGcdMpzTag && other == 0 && (hdr &&& 0x80000000) == 0 &&
          n == cap && 1 ≤ n && n ≤ natGcdMaxLimbs then
        have hn1 : (1 : UInt64) ≤ n := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hhdr; exact hhdr.1.2
        have hnMax : n ≤ natGcdMaxLimbs := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hhdr; exact hhdr.2
        let pLimbs : UInt64 := w + 16
        if hlim : rangeInBoundsU64 mem.size.toUInt64 pLimbs (n <<< 3) = true then
          let topLimb := mem.ugetUInt64LE (pLimbs + ((n - 1) <<< 3)).toUSize
            (natGcd_mpzTop_lt hsz hn1 hnMax hlim)
          if topLimb != 0 && (n != 1 || 0x8000000000000000 ≤ topLimb) then
            let val := decodeLimbsLE mem pLimbs.toUSize n.toNat
              (natGcd_mpzLimbs_lt hsz hnMax hlim) hsz
            some (val, n.toNat)
          else none
        else none
      else none
    else none
  else none

/-- `O(1)` runtime check of `LcnfC0BigNumRt` slab bounds and scratch capacity `need ≤ scrCap`,
matching `bn_require_scratch`'s exact non-panic precondition. -/
@[expose] public def natGcdRtOk (mem : ByteArray) (hsz : mem.size < USize.size)
    (rt : UInt64) (need : Nat) : Option (UInt64 × UInt64) :=
  if rt != 0 && (rt &&& 7) == 0 then
    if hrt : rangeInBoundsU64 mem.size.toUInt64 rt natGcdRtSize = true then
      have hrtN := natGcd_rangeInBounds_nat hsz hrt
      have hrtFit : rt.toNat + 33688 ≤ mem.size := hrtN.2
      have hscrFit : (rt + natGcdScrOff).toUSize.toNat + 8 ≤ mem.size :=
        (natGcd_add_off_toUSize hsz (by change rt.toNat + 33672 + 8 ≤ mem.size; omega)).2
      have hcapFit : (rt + natGcdScrCapOff).toUSize.toNat + 8 ≤ mem.size :=
        (natGcd_add_off_toUSize hsz (by change rt.toNat + 33680 + 8 ≤ mem.size; omega)).2
      let scr := mem.ugetUInt64LE (rt + natGcdScrOff).toUSize hscrFit
      let scrCap := mem.ugetUInt64LE (rt + natGcdScrCapOff).toUSize hcapFit
      if scr != 0 && (scr &&& 7) == 0 && need ≤ scrCap.toNat && scrCap < natGcdMaxScrCap then
        if rangeInBoundsU64 mem.size.toUInt64 scr (scrCap <<< 3) then
          some (scr, scrCap)
        else none
      else none
    else none
  else none

/-- `O(1)` runtime eligibility guard for `bn_nat_gcd(rt, a, b)` (does not compute `Nat.gcd`). -/
@[expose] public def natGcdGuardFast (mem : ByteArray) (hsz : mem.size < USize.size)
    (rt a b : UInt64) : Bool :=
  match decodeNatArgHeaderOk mem hsz a, decodeNatArgHeaderOk mem hsz b with
  | some na, some nb =>
    if na == 0 && nb == 0 then true
    else
      let need := if na == 0 then nb else if nb == 0 then na else 4 * max na nb
      (natGcdRtOk mem hsz rt need).isSome
  | _, _ => false

/-- Standalone `O(1)` runtime eligibility guard (also checking `mem.size < USize.size`). -/
@[expose, inline] public def natGcdGuard (mem : ByteArray) (rt a b : UInt64) : Bool :=
  if hsz : mem.size < USize.size then natGcdGuardFast mem hsz rt a b else false

/-- Deterministic bump-arena canonical MPZ allocator for `g ≥ 2^63` matching `lcnf_alloc` +
`lcnf_nat_alloc` + `bn_copy` byte-for-byte when the corresponding freelist is empty. Returns
`none` (falling through safely to bytecode) if the freelist is non-empty, the arena lacks
capacity, or any bounds/disjointness guard fails. -/
@[expose] public def natGcdAllocMpzFast (mem : ByteArray) (hsz : mem.size < USize.size)
    (rt : UInt64) (g : Nat) : Option (UInt64 × ByteArray) :=
  let tg := natGcdLimbLen g
  if htg1 : 1 ≤ tg then
    if htgMax : tg ≤ natGcdMaxLimbs.toNat then
      if hrt : rangeInBoundsU64 mem.size.toUInt64 rt natGcdRtSize = true then
        have hrtN := natGcd_rangeInBounds_nat hsz hrt
        have hrtFit : rt.toNat + 33688 ≤ mem.size := hrtN.2
        let tgU : UInt64 := UInt64.ofNat tg
        have htgU : tgU.toNat = tg := by
          rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by
            have : natGcdMaxLimbs.toNat = 0x01fffffd := rfl; omega)
        let szBytes : UInt64 := (16 : UInt64) + (tgU <<< 3)
        have htgShl : (tgU <<< 3).toNat = tg * 8 := by
          have hlt : tgU < natGcdMaxScrCap := UInt64.lt_iff_toNat_lt.mpr (by
            rw [htgU]; have : natGcdMaxLimbs.toNat = 0x01fffffd := rfl
            have : natGcdMaxScrCap.toNat = 0x10000000 := rfl; omega)
          rw [natGcd_shl3_lt_2p28 hlt, htgU]
        have hszB : szBytes.toNat = 16 + tg * 8 := by
          rw [UInt64.toNat_add, htgShl]
          have h16 : (16 : UInt64).toNat = 16 := rfl
          have hmx : natGcdMaxLimbs.toNat = 0x01fffffd := rfl
          rw [h16, Nat.mod_eq_of_lt (by omega)]
        let cls : UInt64 := szBytes >>> 3
        let flEmpty : Bool :=
          if hcl : cls < 64 then
            have hclN : cls.toNat < 64 := hcl
            have hflOff : (natGcdFreeListOff + (cls <<< 3)).toNat = 33024 + cls.toNat * 8 := by
              have hcs : (cls <<< 3).toNat = cls.toNat * 8 := by
                rw [UInt64.toNat_shiftLeft, show (3 : UInt64).toNat % 64 = 3 from rfl,
                  Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
              rw [UInt64.toNat_add, hcs, show natGcdFreeListOff.toNat = 33024 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hflFit : (rt + (natGcdFreeListOff + (cls <<< 3))).toUSize.toNat + 8 ≤ mem.size :=
              (natGcd_add_off_toUSize hsz (by rw [hflOff]; omega)).2
            mem.ugetUInt64LE (rt + (natGcdFreeListOff + (cls <<< 3))).toUSize hflFit == 0
          else
            have hlfFit : (rt + natGcdLargeFreeOff).toUSize.toNat + 8 ≤ mem.size :=
              (natGcd_add_off_toUSize hsz (by change rt.toNat + 33536 + 8 ≤ mem.size; omega)).2
            mem.ugetUInt64LE (rt + natGcdLargeFreeOff).toUSize hlfFit == 0
        if flEmpty then
          have hcurFit : (rt + natGcdCurOff).toUSize.toNat + 8 ≤ mem.size :=
            (natGcd_add_off_toUSize hsz (by change rt.toNat + 33552 + 8 ≤ mem.size; omega)).2
          have hendFit : (rt + natGcdEndOff).toUSize.toNat + 8 ≤ mem.size :=
            (natGcd_add_off_toUSize hsz (by change rt.toNat + 33560 + 8 ≤ mem.size; omega)).2
          let cur := mem.ugetUInt64LE (rt + natGcdCurOff).toUSize hcurFit
          let end_ := mem.ugetUInt64LE (rt + natGcdEndOff).toUSize hendFit
          if cur != 0 && (cur &&& 7) == 0 && cur ≤ end_ && szBytes ≤ end_ - cur &&
             end_ < natGcdBound48 && rangesDisjointU64 cur szBytes rt natGcdRtSize then
            if hcurRng : rangeInBoundsU64 mem.size.toUInt64 cur szBytes = true then
              have hcurN := natGcd_rangeInBounds_nat hsz hcurRng
              have hcurBytes : cur.toNat + (16 + tg * 8) ≤ mem.size := by
                rw [← hszB]; exact hcurN.2
              have hallocFit : (rt + natGcdAllocsOff).toUSize.toNat + 8 ≤ mem.size :=
                (natGcd_add_off_toUSize hsz (by change rt.toNat + 33608 + 8 ≤ mem.size; omega)).2
              have hliveFit : (rt + natGcdLiveOff).toUSize.toNat + 8 ≤ mem.size :=
                (natGcd_add_off_toUSize hsz (by change rt.toNat + 33624 + 8 ≤ mem.size; omega)).2
              have hpeakFit : (rt + natGcdPeakLiveOff).toUSize.toNat + 8 ≤ mem.size :=
                (natGcd_add_off_toUSize hsz (by change rt.toNat + 33632 + 8 ≤ mem.size; omega)).2
              have hbytesFit : (rt + natGcdBytesOff).toUSize.toNat + 8 ≤ mem.size :=
                (natGcd_add_off_toUSize hsz (by change rt.toNat + 33664 + 8 ≤ mem.size; omega)).2
              let allocs := mem.ugetUInt64LE (rt + natGcdAllocsOff).toUSize hallocFit
              let live := mem.ugetUInt64LE (rt + natGcdLiveOff).toUSize hliveFit
              let peak := mem.ugetUInt64LE (rt + natGcdPeakLiveOff).toUSize hpeakFit
              let bytes := mem.ugetUInt64LE (rt + natGcdBytesOff).toUSize hbytesFit
              let live1 := live + 1
              let peak1 := if peak < live1 then live1 else peak
              let cs : UInt64 := if szBytes < 65536 then szBytes else 0
              let hdrW : UInt64 := (1 : UInt64) ||| (cs <<< 32) ||| (natGcdMpzTag <<< 56)
              let metaW : UInt64 := tgU ||| (tgU <<< 32)
              -- Update `rt` bump pointer and allocator stats in place
              let m1 := mem.usetUInt64LE (rt + natGcdCurOff).toUSize (cur + szBytes) hcurFit
              have hm1 : m1.size = mem.size := ByteArray.size_usetUInt64LE ..
              let m2 := m1.usetUInt64LE (rt + natGcdAllocsOff).toUSize (allocs + 1)
                (by rw [hm1]; exact hallocFit)
              have hm2 : m2.size = mem.size := (ByteArray.size_usetUInt64LE ..).trans hm1
              let m3 := m2.usetUInt64LE (rt + natGcdBytesOff).toUSize (bytes + szBytes)
                (by rw [hm2]; exact hbytesFit)
              have hm3 : m3.size = mem.size := (ByteArray.size_usetUInt64LE ..).trans hm2
              let m4 := m3.usetUInt64LE (rt + natGcdLiveOff).toUSize live1
                (by rw [hm3]; exact hliveFit)
              have hm4 : m4.size = mem.size := (ByteArray.size_usetUInt64LE ..).trans hm3
              let m5 := m4.usetUInt64LE (rt + natGcdPeakLiveOff).toUSize peak1
                (by rw [hm4]; exact hpeakFit)
              have hm5 : m5.size = mem.size := (ByteArray.size_usetUInt64LE ..).trans hm4
              -- Initialize MPZ object header, meta word, and little-endian limbs at `cur`
              have hp0 : cur.toUSize.toNat + 8 ≤ m5.size := by
                rw [hm5, hcurN.1]; omega
              let m6 := m5.usetUInt64LE cur.toUSize hdrW hp0
              have hm6 : m6.size = mem.size := (ByteArray.size_usetUInt64LE ..).trans hm5
              have hp8 : (cur + 8).toUSize.toNat + 8 ≤ m6.size := by
                rw [hm6]
                exact (natGcd_add_off_toUSize hsz
                  (by change cur.toNat + 8 + 8 ≤ mem.size; omega)).2
              let m7 := m6.usetUInt64LE (cur + 8).toUSize metaW hp8
              have hm7 : m7.size = mem.size := (ByteArray.size_usetUInt64LE ..).trans hm6
              have hp16 : (cur + 16).toUSize.toNat + tg * 8 ≤ mem.size :=
                (natGcd_add_off_toUSize hsz (by change cur.toNat + 16 + tg * 8 ≤ mem.size; omega)).2
              let res := encodeLimbsLEAux mem.size hsz tg m7 hm7 (cur + 16).toUSize g hp16
              some (cur, res.1)
            else none
          else none
        else none
      else none
    else none
  else none

/-- Guarded pure-Lean `Nat.gcd` linear-memory kernel for `bn_nat_gcd(rt, a, b) -> res`.
Returns `some (res, mem')` on the fast path (scalar `< 2^63` or deterministic bump-allocated MPZ
`≥ 2^63`), or `none` to fall through safely to bytecode. -/
@[expose] public def natGcdMemFast (mem : ByteArray) (hsz : mem.size < USize.size)
    (rt a b : UInt64) : Option (UInt64 × ByteArray) :=
  match decodeNatArgFast mem hsz a, decodeNatArgFast mem hsz b with
  | some (aVal, na), some (bVal, nb) =>
    if na == 0 && nb == 0 then
      some (1, mem)
    else
      let need := if na == 0 then nb else if nb == 0 then na else 4 * max na nb
      match natGcdRtOk mem hsz rt need with
      | none => none
      | some _ =>
        let g := Nat.gcd aVal bVal
        if g < 2 ^ 63 then
          some ((UInt64.ofNat g <<< 1) ||| 1, mem)
        else
          natGcdAllocMpzFast mem hsz rt g
  | _, _ => none

/-- Standalone guarded pure-Lean `Nat.gcd` kernel on `mem : ByteArray`. -/
@[expose] public def natGcdMem (mem : ByteArray) (rt a b : UInt64) : Option (UInt64 × ByteArray) :=
  if hsz : mem.size < USize.size then natGcdMemFast mem hsz rt a b else none

/-! ## 4. Whole-Function `VM.State` and `CallBank` (`BankCfg` / `BankOut`) Step Functions -/

public theorem natGcd_slot_lt3_ok {hi : ByteArray} (h24 : 24 ≤ hi.size) (i : UInt16)
    (hi3 : i.toNat < 3) : Frame.SlotOk hi i := by
  unfold Frame.SlotOk; omega

public theorem natGcd_usize24_le_iff {hi : ByteArray} (hhi : hi.size < USize.size) :
    (24 : USize) ≤ hi.usize ↔ 24 ≤ hi.size := by
  have husz : 2 ^ 32 ≤ USize.size := USize.le_size
  have h24 : (24 : USize).toNat = 24 := by
    change (USize.ofNat 24).toNat = 24
    rw [USize.toNat_ofNat', ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]
  have hhiU : hi.usize.toNat = hi.size := by
    rw [ByteArray.usize, USize.toNat_ofNat', ← USize.size_eq_two_pow, Nat.mod_eq_of_lt hhi]
  rw [USize.le_iff_toNat_le, h24, hhiU]

/-- Whole-function guarded `bn_nat_gcd` fast step on concrete `VM.State`.
Reads `(rt, a, b)` from slots `0..2` of `s.hi`, checks `s.retCount == 1`, executes
`natGcdMemFast`, and returns `[res]` on empty stack or writes `res` into `saved.hi[saved.retBase]`
on caller return. Returns `none` to fall through to original bytecode. -/
@[expose] public def natGcdKernelStep (s : VM.State)
    (hhi : s.hi.size < USize.size) (hmem : s.mem.size < USize.size) : Option VM.StepOut :=
  if h24 : 24 ≤ s.hi.size then
    if s.retCount == 1 then
      let rt := Frame.get s.hi 0 (natGcd_slot_lt3_ok h24 0 (by decide)) hhi
      let a  := Frame.get s.hi 1 (natGcd_slot_lt3_ok h24 1 (by decide)) hhi
      let b  := Frame.get s.hi 2 (natGcd_slot_lt3_ok h24 2 (by decide)) hhi
      match natGcdMemFast s.mem hmem rt a b with
      | none => none
      | some (res, mem') =>
        match s.stk with
        | [] => some (.done [res] mem')
        | saved :: rest =>
          if hsOk : saved.retBase.toNat * 8 + 7 < saved.hi.size then
            if hsSz : saved.hi.size < USize.size then
              let callerHi := Frame.set saved.hi saved.retBase res hsOk hsSz
              some (.next ⟨saved.pc, callerHi, mem', rest, saved.retCount⟩)
            else none
          else none
    else none
  else none

/-- Whole-function guarded `bn_nat_gcd` fast step over `CallBank` (`BankCfg` / `BankOut`), ready
for wiring into pure-bytecode `Pack64VM`. Returns `none` to fall through to original bytecode. -/
@[expose] public def natGcdBankStep (hi mem : ByteArray) (bank : CallBank)
    (hhi : hi.size < USize.size) (hmem : mem.size < USize.size) (hbank : CallBankOk bank)
    (hstk : match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount) :
    Option BankOut :=
  if h24 : 24 ≤ hi.size then
    if hrc : bank.retCount = 1 then
      let rt := Frame.get hi 0 (natGcd_slot_lt3_ok h24 0 (by decide)) hhi
      let a  := Frame.get hi 1 (natGcd_slot_lt3_ok h24 1 (by decide)) hhi
      let b  := Frame.get hi 2 (natGcd_slot_lt3_ok h24 2 (by decide)) hhi
      match natGcdMemFast mem hmem rt a b with
      | none => none
      | some (res, mem') =>
        let hi1 := Frame.set hi 0 res (natGcd_slot_lt3_ok h24 0 (by decide)) hhi
        have hsz1 : hi1.size = hi.size := Frame.set_size hi 0 res _ hhi
        have hhi1 : hi1.size < USize.size := hsz1 ▸ hhi
        have hres : Frame.SliceOk hi1 0 bank.retCount := by
          rw [hrc]
          refine ⟨by decide, fun i hi1lt => ?_⟩
          have hi0 : i = 0 := by change i < 1 at hi1lt; omega
          subst hi0
          rw [hsz1]; change (0 + 0) * 8 + 7 < hi.size; omega
        some (CallBank.execRet hi1 mem' bank 0 hhi1 hbank hres hstk)
    else none
  else none

/-- Zero-allocation CPS `bn_nat_gcd` fast step over `CallBank` (`0` `BankOut` boxes, pure `USize`
frame-size check, direct `CallBank.execRetCPS` tail continuation). -/
@[expose, inline] public def natGcdBankStepCPS {α : Type} (hi mem : ByteArray) (bank : CallBank)
    (hhi : hi.size < USize.size) (hmem : mem.size < USize.size) (hbank : CallBankOk bank)
    (hstk : match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount)
    (kFail : Unit → α)
    (kDone : (rs : List UInt64) → (mem' : ByteArray) →
      natGcdBankStep hi mem bank hhi hmem hbank hstk = some (.done rs mem') → α)
    (kNext : (pc' : USize) → (hi' mem' : ByteArray) → (bank' : CallBank) →
      natGcdBankStep hi mem bank hhi hmem hbank hstk = some (.next pc' hi' mem' bank') → α) : α :=
  if h24U : (24 : USize) ≤ hi.usize then
    if hrc : bank.retCount = 1 then
      have h24 : 24 ≤ hi.size := (natGcd_usize24_le_iff hhi).mp h24U
      let rt := Frame.get hi 0 (natGcd_slot_lt3_ok h24 0 (by decide)) hhi
      let a  := Frame.get hi 1 (natGcd_slot_lt3_ok h24 1 (by decide)) hhi
      let b  := Frame.get hi 2 (natGcd_slot_lt3_ok h24 2 (by decide)) hhi
      match hm : natGcdMemFast mem hmem rt a b with
      | none => kFail ()
      | some (res, mem') =>
        let hi1 := Frame.set hi 0 res (natGcd_slot_lt3_ok h24 0 (by decide)) hhi
        have hsz1 : hi1.size = hi.size := Frame.set_size hi 0 res _ hhi
        have hhi1 : hi1.size < USize.size := hsz1 ▸ hhi
        have hres : Frame.SliceOk hi1 0 bank.retCount := by
          rw [hrc]
          refine ⟨by decide, fun i hi1lt => ?_⟩
          have hi0 : i = 0 := by change i < 1 at hi1lt; omega
          subst hi0
          rw [hsz1]; change (0 + 0) * 8 + 7 < hi.size; omega
        CallBank.execRetCPS hi1 mem' bank 0 hhi1 hbank hres hstk
          (fun rs mem'' hret =>
            kDone rs mem'' (by
              unfold natGcdBankStep
              simp only [h24, hrc, ↓reduceDIte]
              dsimp only [rt, a, b] at hm
              rw [hm]
              exact congrArg some hret))
          (fun pc' hi' mem'' bank' hret =>
            kNext pc' hi' mem'' bank' (by
              unfold natGcdBankStep
              simp only [h24, hrc, ↓reduceDIte]
              dsimp only [rt, a, b] at hm
              rw [hm]
              exact congrArg some hret))
    else kFail ()
  else kFail ()

/-- Dependent CPS eliminator over `Option BankOut` (proof-only helper for CPS specs). -/
@[expose] public def optBankOutDispatch {α : Type} (o : Option BankOut)
    (kFail : Unit → α)
    (kDone : (rs : List UInt64) → (mem' : ByteArray) → o = some (.done rs mem') → α)
    (kNext : (pc' : USize) → (hi' mem' : ByteArray) → (bank' : CallBank) →
      o = some (.next pc' hi' mem' bank') → α) : α :=
  @Option.casesOn BankOut (fun x => o = x → α) o (fun _ => kFail ())
    (fun b => @BankOut.casesOn (fun y => o = some y → α) b
      (fun rs mem' h => kDone rs mem' h)
      (fun pc' hi' mem' bank' h => kNext pc' hi' mem' bank' h)) rfl

public theorem optBankOutDispatch_none {α : Type} {o : Option BankOut}
    (kFail : Unit → α)
    (kDone : (rs : List UInt64) → (mem' : ByteArray) → o = some (.done rs mem') → α)
    (kNext : (pc' : USize) → (hi' mem' : ByteArray) → (bank' : CallBank) →
      o = some (.next pc' hi' mem' bank') → α)
    (h : o = none) :
    kFail () = optBankOutDispatch o kFail kDone kNext := by
  subst h; rfl

public theorem optBankOutDispatch_done {α : Type} {o : Option BankOut}
    (kFail : Unit → α)
    (kDone : (rs : List UInt64) → (mem' : ByteArray) → o = some (.done rs mem') → α)
    (kNext : (pc' : USize) → (hi' mem' : ByteArray) → (bank' : CallBank) →
      o = some (.next pc' hi' mem' bank') → α)
    {rs : List UInt64} {mem' : ByteArray} (h : o = some (.done rs mem')) :
    kDone rs mem' h = optBankOutDispatch o kFail kDone kNext := by
  subst h; rfl

public theorem optBankOutDispatch_next {α : Type} {o : Option BankOut}
    (kFail : Unit → α)
    (kDone : (rs : List UInt64) → (mem' : ByteArray) → o = some (.done rs mem') → α)
    (kNext : (pc' : USize) → (hi' mem' : ByteArray) → (bank' : CallBank) →
      o = some (.next pc' hi' mem' bank') → α)
    {pc' : USize} {hi' mem' : ByteArray} {bank' : CallBank}
    (h : o = some (.next pc' hi' mem' bank')) :
    kNext pc' hi' mem' bank' h = optBankOutDispatch o kFail kDone kNext := by
  subst h; rfl

public theorem bankOut_cases_opt {α : Type} {o : Option BankOut} {out : BankOut}
    (hEq : o = some out)
    (kFail : Unit → α)
    (kDone : (rs : List UInt64) → (mem' : ByteArray) → o = some (.done rs mem') → α)
    (kNext : (pc' : USize) → (hi' mem' : ByteArray) → (bank' : CallBank) →
      o = some (.next pc' hi' mem' bank') → α)
    (fD : (rs : List UInt64) → (mem' : ByteArray) → out = .done rs mem' → α)
    (fN : (pc' : USize) → (hi' mem' : ByteArray) → (bank' : CallBank) →
      out = .next pc' hi' mem' bank' → α)
    (hD : ∀ rs mem' h, fD rs mem' h = kDone rs mem' (hEq.trans (congrArg some h)))
    (hN : ∀ pc' hi' mem' bank' h,
      fN pc' hi' mem' bank' h = kNext pc' hi' mem' bank' (hEq.trans (congrArg some h))) :
    @BankOut.casesOn (fun x => out = x → α) out fD fN rfl =
      optBankOutDispatch o kFail kDone kNext := by
  subst hEq
  cases out with
  | done rs mem' => exact (hD rs mem' rfl).trans (optBankOutDispatch_done kFail kDone kNext rfl)
  | next pc' hi' mem' bank' =>
    exact (hN pc' hi' mem' bank' rfl).trans (optBankOutDispatch_next kFail kDone kNext rfl)

public theorem natGcdBankStepCPS_eq {α : Type} (hi mem : ByteArray) (bank : CallBank)
    (hhi : hi.size < USize.size) (hmem : mem.size < USize.size) (hbank : CallBankOk bank)
    (hstk : match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount)
    (kFail : Unit → α)
    (kDone : (rs : List UInt64) → (mem' : ByteArray) →
      natGcdBankStep hi mem bank hhi hmem hbank hstk = some (.done rs mem') → α)
    (kNext : (pc' : USize) → (hi' mem' : ByteArray) → (bank' : CallBank) →
      natGcdBankStep hi mem bank hhi hmem hbank hstk = some (.next pc' hi' mem' bank') → α) :
    natGcdBankStepCPS hi mem bank hhi hmem hbank hstk kFail kDone kNext =
      optBankOutDispatch (natGcdBankStep hi mem bank hhi hmem hbank hstk) kFail kDone kNext := by
  unfold natGcdBankStepCPS
  by_cases h24 : 24 ≤ hi.size
  · have h24U : (24 : USize) ≤ hi.usize := (natGcd_usize24_le_iff hhi).mpr h24
    simp only [h24U, ↓reduceDIte]
    by_cases hrc : bank.retCount = 1
    · simp only [hrc, ↓reduceDIte]
      split
      · next hm =>
        exact optBankOutDispatch_none kFail kDone kNext
          (by unfold natGcdBankStep; simp only [h24, hrc, ↓reduceDIte]; rw [hm])
      · next res mem' hm =>
        rw [CallBank.execRetCPS_eq]
        exact bankOut_cases_opt
          (by unfold natGcdBankStep; simp only [h24, hrc, ↓reduceDIte]; rw [hm])
          kFail kDone kNext _ _ (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    · simp only [hrc, ↓reduceDIte]
      exact optBankOutDispatch_none kFail kDone kNext
        (by unfold natGcdBankStep; simp only [h24, hrc, ↓reduceDIte])
  · have h24U : ¬ (24 : USize) ≤ hi.usize := fun h => h24 ((natGcd_usize24_le_iff hhi).mp h)
    simp only [h24U, ↓reduceDIte]
    exact optBankOutDispatch_none kFail kDone kNext
      (by unfold natGcdBankStep; simp only [h24, ↓reduceDIte])

/-! ## 5. Decidable Structural Recognizer & Call-Closure Validator (`checkBnNatGcdSlice`) -/

/-- Decidable structural check that function `fnIdx` of `P` has signature `(3 args, 1 ret)` and
exact bytecode slice `expected` at `info.entry`. -/
@[expose] public def checkBnNatGcdSlice (P : Prog) (fnIdx : Nat) (expected : Array Instr) : Bool :=
  match P.fns[fnIdx]? with
  | none => false
  | some info =>
    info.arity == 3 &&
    info.retCount == 1 &&
    info.codeLen.toNat == expected.size &&
    checkCodeSegAt P.code info.entry.toNat expected

/-- Decidable check that every `.call c _ _` in `seg` targets a function index inside `closure`. -/
@[expose] public def sliceCallsInSet (seg : Array Instr) (closure : Array Nat) : Bool :=
  seg.all fun ins =>
    match ins with
    | .call c _ _ => closure.contains c.toNat
    | _ => true

/-- Decidable check that function `j` has identical `FnInfo` and exact bytecode slice in `P` as
in reference program `P0`. -/
@[expose] public def checkFnSliceMatch (P0 P : Prog) (j : Nat) : Bool :=
  match P0.fns[j]?, P.fns[j]? with
  | some info0, some info =>
    info.entry == info0.entry &&
    info.codeLen == info0.codeLen &&
    info.numSlots == info0.numSlots &&
    info.arity == info0.arity &&
    info.retCount == info0.retCount &&
    checkCodeSegAt P.code info.entry.toNat (extractSlice P0.code info0)
  | _, _ => false

/-- Decidable call-closure validator: checks that `fnIdx ∈ closure`, `fnIdx` passes
`checkBnNatGcdSlice P fnIdx (extractSlice P0.code info0)`, and every function `j ∈ closure` has
identical `FnInfo` + bytecode slice in `P` and calls only targets within `closure`. -/
@[expose] public def checkBnNatGcdClosure (P0 P : Prog) (fnIdx : Nat)
    (closure : Array Nat) : Bool :=
  match P0.fns[fnIdx]? with
  | none => false
  | some info0 =>
    closure.contains fnIdx &&
    checkBnNatGcdSlice P fnIdx (extractSlice P0.code info0) &&
    closure.all fun j =>
      match P0.fns[j]? with
      | none => false
      | some infoJ =>
        checkFnSliceMatch P0 P j &&
        sliceCallsInSet (extractSlice P0.code infoJ) closure

/-- Fuel-bounded pure BFS collecting the transitive call closure of `root` in `P`
(100% total, zero `partial`). -/
@[expose] public def collectCallClosureAux (P : Prog) : Nat → List Nat → Array Nat → Array Nat
  | 0, _, seen => seen
  | _, [], seen => seen
  | fuel + 1, j :: rest, seen =>
    if seen.contains j then
      collectCallClosureAux P fuel rest seen
    else
      let seen1 := seen.push j
      let callees : List Nat :=
        match P.fns[j]? with
        | none => []
        | some info =>
          (extractSlice P.code info).toList.filterMap fun ins =>
            match ins with
            | .call c _ _ => if seen1.contains c.toNat then none else some c.toNat
            | _ => none
      collectCallClosureAux P fuel (rest ++ callees) seen1

/-- Collect the transitive call closure starting from `root` in `P`. -/
@[expose] public def collectCallClosure (P : Prog) (root : Nat) : Array Nat :=
  collectCallClosureAux P (P.fns.size * P.fns.size + 1) [root] #[]

end LeanQbe.T.FastInterp
