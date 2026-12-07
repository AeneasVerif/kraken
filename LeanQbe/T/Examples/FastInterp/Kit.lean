/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.ModuleLink
public import LeanQbe.T.Det.ClaimTypes

/-!
# FastInterp Base-0 Solver Adapter Kit (`LeanQbe.T.Examples.FastInterp.Kit`)

Pure definitions (`0` theorems, M1-clean, zero `*Lemmas*`/`Proof`/`ISA` imports) for running
verified QBE-IR solvers and checkers on FastInterp at canonical `base = 0`:
- `FiHdr` (`[u64 p0][u64 p1]`, `16` bytes little-endian) encode/decode and `mkFiInput1`.
- `fiAlign64` / `fiAlign64Bv` / `fiAlign64Nat` / `fiAlign64PadNat` 64-byte workspace alignment.
- Base-0 canonical buffer layout (`p1 = 0`, `p2 = len1`, `po = len1 + len2`, inner `inPtr = 16`,
  inner `workPtr = fiAlign64 po`).
- Tiered `outlen` sizing policy helpers (`FiOutlenPolicy`, solver defaults) and fast doubling
  `ByteArray` zero-fill (`fiZerosBA`).
- Generic single-entry wrapper module linking (`fiEntryWrapMod`, `linkEntry`, `fiEntryWrapEnv`,
  `linkEntryEnv`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open LeanQbe.T

/-! ## 1. `FiHdr` 16-Byte Header Convention & Input Packing -/

/-- Fixed byte width of the FastInterp base-0 primary-input header (`[u64 p0][u64 p1]`). -/
@[expose] public def fiHdrSize : Nat := 16

/-- 16-byte little-endian header prepended to `bs1` at address `0`:
for SAT/BV solvers `p0 = fuel`, `p1 = seed`; for checkers both fields are reserved (`0`). -/
public structure FiHdr where
  p0 : UInt64 := 0
  p1 : UInt64 := 0
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Encode a `UInt64` as `8` little-endian bytes. -/
@[expose] public def fiEncodeU64LE (v : UInt64) : List UInt8 :=
  let bv := v.toBitVec
  [ UInt8.ofBitVec (bv.setWidth 8),
    UInt8.ofBitVec ((bv >>> 8).setWidth 8),
    UInt8.ofBitVec ((bv >>> 16).setWidth 8),
    UInt8.ofBitVec ((bv >>> 24).setWidth 8),
    UInt8.ofBitVec ((bv >>> 32).setWidth 8),
    UInt8.ofBitVec ((bv >>> 40).setWidth 8),
    UInt8.ofBitVec ((bv >>> 48).setWidth 8),
    UInt8.ofBitVec ((bv >>> 56).setWidth 8) ]

/-- Decode `8` little-endian bytes at byte offset `off` into a `UInt64` (zero-padded if short). -/
@[expose] public def fiDecodeU64LE (bs : List UInt8) (off : Nat) : UInt64 :=
  UInt64.ofBitVec (readU64LE bs off)

/-- Decode `8` little-endian bytes at byte offset `off` from a `ByteArray` (zero-padded). -/
@[expose] public def fiReadU64LEBA (bs : ByteArray) (off : Nat) : UInt64 :=
  let b := fun k => if h : off + k < bs.size then (bs[off + k]'h).toUInt64 else 0
  b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24) |||
  (b 4 <<< 32) ||| (b 5 <<< 40) ||| (b 6 <<< 48) ||| (b 7 <<< 56)

/-- Encode a `FiHdr` as `16` little-endian bytes (`[u64 p0][u64 p1]`). -/
@[expose] public def FiHdr.encode (h : FiHdr) : List UInt8 :=
  fiEncodeU64LE h.p0 ++ fiEncodeU64LE h.p1

/-- Encode a `FiHdr` as a `16`-byte `ByteArray`. -/
@[expose] public def FiHdr.encodeBA (h : FiHdr) : ByteArray :=
  ByteArray.mk h.encode.toArray

/-- Decode the leading `16`-byte `FiHdr` from a byte list, returning `none` if `< 16` bytes. -/
@[expose] public def FiHdr.decode? (bs : List UInt8) : Option FiHdr :=
  if bs.length < fiHdrSize then none
  else some ⟨fiDecodeU64LE bs 0, fiDecodeU64LE bs 8⟩

/-- Decode the leading `16`-byte `FiHdr` from a `ByteArray`, returning `none` if `< 16` bytes. -/
@[expose] public def FiHdr.decodeBA? (bs : ByteArray) : Option FiHdr :=
  if bs.size < fiHdrSize then none
  else some ⟨fiReadU64LEBA bs 0, fiReadU64LEBA bs 8⟩

/-- Extract the primary payload bytes following the `16`-byte `FiHdr`. -/
@[expose] public def FiHdr.payload (bs : List UInt8) : List UInt8 :=
  bs.drop fiHdrSize

/-- Extract the primary payload `ByteArray` following the `16`-byte `FiHdr`. -/
@[expose] public def FiHdr.payloadBA (bs : ByteArray) : ByteArray :=
  bs.extract fiHdrSize bs.size

/-- Build FastInterp primary input `bs1 = hdr16 ++ bs` as a `ByteArray`. -/
@[expose] public def mkFiInput1 (p0 p1 : UInt64) (bs : ByteArray) : ByteArray :=
  (FiHdr.mk p0 p1).encodeBA ++ bs

/-- Build FastInterp primary input `bs1 = hdr16 ++ bs` as a `List UInt8`. -/
@[expose] public def mkFiInput1List (p0 p1 : UInt64) (bs : List UInt8) : List UInt8 :=
  (FiHdr.mk p0 p1).encode ++ bs

/-! ## 2. 64-Byte Alignment & Base-0 Canonical Layout Helpers -/

/-- Round `po` up to the next `64`-byte boundary (`(po + 63) &&& (~~~63)`). -/
@[expose] public def fiAlign64 (po : UInt64) : UInt64 :=
  (po + 63) &&& (~~~63)

/-- `BitVec 64` counterpart of `fiAlign64`, matching C0 `(po + 63ULL) & (~63ULL)`. -/
@[expose] public def fiAlign64Bv (po : BitVec 64) : BitVec 64 :=
  (po + 63#64) &&& ~~~63#64

/-- Mathematical `Nat` ceiling to a multiple of `64`. -/
@[expose] public def fiAlign64Nat (n : Nat) : Nat :=
  ((n + 63) / 64) * 64

/-- Padding bytes `[0, 63]` needed to advance `n` to `fiAlign64Nat n`. -/
@[expose] public def fiAlign64PadNat (n : Nat) : Nat :=
  fiAlign64Nat n - n

/-- Canonical FastInterp base-0 address of primary input `bs1`. -/
@[expose] public def fiPtr1 : BitVec 64 := 0#64

/-- Canonical FastInterp base-0 address of secondary input `bs2` (`p2 = len1`). -/
@[expose] public def fiPtr2 (len1 : Nat) : BitVec 64 :=
  BitVec.ofNat 64 len1

/-- Canonical FastInterp base-0 address of output/workspace buffer (`po = len1 + len2`). -/
@[expose] public def fiPtrOut (len1 len2 : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (len1 + len2)

/-- Inner primary-input address passed by a `FiHdr` wrapper (`inPtr = 16 ≠ 0`). -/
@[expose] public def fiInnerInPtr : BitVec 64 := 16#64

/-- Inner 64-byte-aligned workspace address passed by a `FiHdr` wrapper (`fiAlign64Bv po`). -/
@[expose] public def fiInnerWorkPtr (len1 len2 : Nat) : BitVec 64 :=
  fiAlign64Bv (fiPtrOut len1 len2)

/-- Natural-number address of the inner 64-byte-aligned workspace (`fiAlign64Nat (len1 + len2)`). -/
@[expose] public def fiInnerWorkPtrNat (len1 len2 : Nat) : Nat :=
  fiAlign64Nat (len1 + len2)

/-- Alignment gap bytes skipped at the start of `out` before the inner workspace. -/
@[expose] public def fiInnerWorkPad (len1 len2 : Nat) : Nat :=
  fiAlign64PadNat (len1 + len2)

/-- Effective inner workspace capacity after carving the alignment gap. -/
@[expose] public def fiInnerWorkCap (len1 len2 outlen : Nat) : Nat :=
  outlen - fiInnerWorkPad len1 len2

/-- Canonical 6-argument base-0 IR call tuple `(0, len1, len1, len2, len1+len2, outlen)`. -/
@[expose] public def fiCanonArgs (len1 len2 outlen : Nat) :
    Tup Val [i64, i64, i64, i64, i64, i64] :=
  (fiPtr1, BitVec.ofNat 64 len1, fiPtr2 len1, BitVec.ofNat 64 len2,
    fiPtrOut len1 len2, BitVec.ofNat 64 outlen, ())

/-- Canonical contiguous base-0 initial memory byte image `bs1 ++ bs2 ++ zeros(outlen)`. -/
@[expose] public def fiInitBytes (bs1 bs2 : List UInt8) (outlen : Nat) : List UInt8 :=
  bs1 ++ bs2 ++ List.replicate outlen 0

@[expose] public def fiZerosDoubleAux : Nat → Nat → ByteArray → ByteArray
  | 0, _, acc => acc
  | fuel + 1, target, acc =>
    if target ≤ acc.size then
      acc.extract 0 target
    else
      let need := target - acc.size
      let step := min acc.size need
      fiZerosDoubleAux fuel target (acc.copySlice 0 acc acc.size step false)

/-- Allocate a zero-filled `ByteArray` of size `n` via doubling `copySlice` (`O(n)` memcpy,
total / zero `partial`). -/
@[expose] public def fiZerosBA (n : Nat) : ByteArray :=
  if n == 0 then ByteArray.empty
  else
    let seed := (ByteArray.emptyWithCapacity n).push 0
    fiZerosDoubleAux 64 n seed

/-! ## 3. Tiered `outlen` Sizing Policy Helpers -/

/-- Clamp `x` into `[lo, hi]`. -/
@[expose] public def fiClamp (x lo hi : Nat) : Nat :=
  min hi (max lo x)

/-- Deterministic input-driven workspace sizing policy: `clamp(mul * inLen + add, min, max)`. -/
public structure FiOutlenPolicy where
  mul : Nat
  add : Nat
  minBytes : Nat
  maxBytes : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Compute tier-0 workspace size from primary input length `inLen`. -/
@[expose] public def FiOutlenPolicy.sizeFor (pol : FiOutlenPolicy) (inLen : Nat) : Nat :=
  fiClamp (pol.mul * inLen + pol.add) pol.minBytes pol.maxBytes

/-- Compute escalated workspace size at `tier` (`× factor^tier`, clamped to `maxBytes`). -/
@[expose] public def FiOutlenPolicy.sizeAtTier
    (pol : FiOutlenPolicy) (inLen tier : Nat) (factor : Nat := 8) : Nat :=
  min pol.maxBytes (pol.sizeFor inLen * factor ^ tier)

/-- Look up an explicit workspace-size tier list with a fallback ceiling. -/
@[expose] public def fiTierOutlen (tiers : List Nat) (tier fallback : Nat) : Nat :=
  tiers[tier]?.getD fallback

/-- Canonical 3-tier Kissat workspace ladder (`1 MiB`, `16 MiB`, `256 MiB`). -/
@[expose] public def fiKissatOutlenTiers : List Nat :=
  [1 * 1024 * 1024, 16 * 1024 * 1024, 256 * 1024 * 1024]

/-- Default input-scaled `outlen` policy for Kissat (`1 MiB .. 256 MiB`). -/
@[expose] public def fiKissatOutlenPolicy : FiOutlenPolicy :=
  { mul := 16, add := 64 * 1024, minBytes := 1 * 1024 * 1024, maxBytes := 256 * 1024 * 1024 }

/-- Default `outlen` policy for LratBytes (`512 B .. 16 MiB`). -/
@[expose] public def fiLratOutlenPolicy : FiOutlenPolicy :=
  { mul := 4, add := 512, minBytes := 512, maxBytes := 16 * 1024 * 1024 }

/-- Default `outlen` policy for Arisca (`16 KiB .. 64 MiB`). -/
@[expose] public def fiAriscaOutlenPolicy : FiOutlenPolicy :=
  { mul := 8, add := 16 * 1024, minBytes := 16 * 1024, maxBytes := 64 * 1024 * 1024 }

/-- Default `outlen` policy for Cec (`64 KiB .. 64 MiB`). -/
@[expose] public def fiCecOutlenPolicy : FiOutlenPolicy :=
  { mul := 16, add := 64 * 1024, minBytes := 64 * 1024, maxBytes := 64 * 1024 * 1024 }

/-- Default `outlen` policy for Bitblast (`256 KiB .. 256 MiB`). -/
@[expose] public def fiBitblastOutlenPolicy : FiOutlenPolicy :=
  { mul := 16, add := 256 * 1024, minBytes := 256 * 1024, maxBytes := 256 * 1024 * 1024 }

/-! ## 4. Generic Single-Entry Wrapper Module Linking (`linkEntry`) -/

/-- One-function wrapper module exposing `entry` and declaring a single extern callee `ext`. -/
@[expose] public def fiEntryWrapMod (entry : Fn) (ext : Extern) : Module :=
  { fns := [entry], externs := [ext], exits := [] }

/-- Link a single wrapper entry `entry` (calling extern `ext`) on top of module `M`, keeping
`M.fns` as a prefix and preserving `M.externs`. -/
@[expose] public def linkEntry (M : Module) (entry : Fn) (ext : Extern) : Module :=
  M.link (fiEntryWrapMod entry ext)

/-- Environment for a single-entry wrapper module `fiEntryWrapMod entry ext`, binding `entry` to
`entrySpec` and `ext` to `extSpec`. -/
@[expose] public def fiEntryWrapEnv (entry : Fn) (ext : Extern)
    (entrySpec : Spec entry.as entry.rs) (extSpec : Spec ext.as ext.rs) : Env :=
  fun f as bs xs m Q X =>
    (∃ (has : as = entry.as) (hrs : bs = entry.rs),
      f = entry.name ∧ entrySpec (has ▸ xs) m (fun r => Q (hrs ▸ r)) X) ∨
    (∃ (has : as = ext.as) (hrs : bs = ext.rs),
      f = ext.name ∧ extSpec (has ▸ xs) m (fun r => Q (hrs ▸ r)) X)

/-- Signature-disjoint environment for `linkEntry M entry ext`. -/
@[expose] public def linkEntryEnv (M : Module) (Γ : Env) (entry : Fn) (ext : Extern)
    (entrySpec : Spec entry.as entry.rs) : Env :=
  Env.linkUnion M Γ (fiEntryWrapMod entry ext)
    (fiEntryWrapEnv entry ext entrySpec (Γ ext.name ext.as ext.rs))

/-! ## 5. Parametric 5-Arg Fuel & 6-Arg Base-0 Wrapper Bodies (`fiWrap5Fuel*`, `fiWrap6*`) -/

/-- Canonical 5-argument fuel-reading extern declaration
`(inPtr, inLen, workPtr, workCap, fuel) → rc`. -/
@[expose] public def fiWrap5FuelExtern (callee : Sym) : Extern :=
  ⟨callee, [i64, i64, i64, i64, i64], [i64]⟩

/-- Canonical 5-argument fuel-reading base-0 PHOAS wrapper body matching C0 elaboration of
`if (len1 < 16) return 0; w = (po + 63) & (~63); if (w - po > n) return 0;
fuel = *(u64 *)p1; return callee(p1 + 16, len1 - 16, w, n - (w - po), fuel);`. -/
@[expose] public def fiWrap5FuelBody (callee : Sym) :
    Func [i64, i64, i64, i64, i64, i64] [i64] :=
  fun _ _ (p1, len1, _p2, _len2, po, n, ()) =>
    .let_ (Op.mk (.cmp .ult i64) (.var len1, .imm 16#64, ())) fun c0 =>
    .jnz (.var c0.1) (.ret (.imm 0#64, ())) <|
    .let_ (Op.mk (.add i64) (.var po, .imm 63#64, ())) fun s1 =>
    .let_ (Op.mk (.not i64) (.imm 63#64, ())) fun m1 =>
    .let_ (Op.mk (.and i64) (.var s1.1, .var m1.1, ())) fun w =>
    .let_ (Op.mk (.sub i64) (.var w.1, .var po, ())) fun d1 =>
    .let_ (Op.mk (.cmp .ugt i64) (.var d1.1, .var n, ())) fun c1 =>
    .jnz (.var c1.1) (.ret (.imm 0#64, ())) <|
    .load i64 (.var p1) fun fuel =>
    .let_ (Op.mk (.add i64) (.var p1, .imm 16#64, ())) fun a0 =>
    .let_ (Op.mk (.sub i64) (.var len1, .imm 16#64, ())) fun a1 =>
    .let_ (Op.mk (.sub i64) (.var w.1, .var po, ())) fun d2 =>
    .let_ (Op.mk (.sub i64) (.var n, .var d2.1, ())) fun a3 =>
    .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) callee
      (.var a0.1, .var a1.1, .var w.1, .var a3.1, .var fuel, ()) fun r =>
    .ret (.var r.1, ())

/-- Canonical 5-argument fuel-reading base-0 wrapper `Fn` (usable directly without C0
elaboration). -/
@[expose] public def fiWrap5FuelFn (entry callee : Sym) : Fn :=
  ⟨entry, [i64, i64, i64, i64, i64, i64], [i64], fiWrap5FuelBody callee⟩

/-- Canonical 6-argument 2-input + workspace extern declaration
`(p1, len1, p2, len2, workPtr, workCap) → rc`. -/
@[expose] public def fiWrap6Extern (callee : Sym) : Extern :=
  ⟨callee, [i64, i64, i64, i64, i64, i64], [i64]⟩

/-- Canonical 6-argument base-0 PHOAS wrapper body matching C0 elaboration of
`if (len1 < 16) return 0; w = (po + 63) & (~63); if (w - po > n) return 0;
return callee(p1 + 16, len1 - 16, p2, len2, w, n - (w - po));`. -/
@[expose] public def fiWrap6Body (callee : Sym) :
    Func [i64, i64, i64, i64, i64, i64] [i64] :=
  fun _ _ (p1, len1, p2, len2, po, n, ()) =>
    .let_ (Op.mk (.cmp .ult i64) (.var len1, .imm 16#64, ())) fun c0 =>
    .jnz (.var c0.1) (.ret (.imm 0#64, ())) <|
    .let_ (Op.mk (.add i64) (.var po, .imm 63#64, ())) fun s1 =>
    .let_ (Op.mk (.not i64) (.imm 63#64, ())) fun m1 =>
    .let_ (Op.mk (.and i64) (.var s1.1, .var m1.1, ())) fun w =>
    .let_ (Op.mk (.sub i64) (.var w.1, .var po, ())) fun d1 =>
    .let_ (Op.mk (.cmp .ugt i64) (.var d1.1, .var n, ())) fun c1 =>
    .jnz (.var c1.1) (.ret (.imm 0#64, ())) <|
    .let_ (Op.mk (.add i64) (.var p1, .imm 16#64, ())) fun a0 =>
    .let_ (Op.mk (.sub i64) (.var len1, .imm 16#64, ())) fun a1 =>
    .let_ (Op.mk (.sub i64) (.var w.1, .var po, ())) fun d2 =>
    .let_ (Op.mk (.sub i64) (.var n, .var d2.1, ())) fun a5 =>
    .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) callee
      (.var a0.1, .var a1.1, .var p2, .var len2, .var w.1, .var a5.1, ()) fun r =>
    .ret (.var r.1, ())

/-- Canonical 6-argument base-0 wrapper `Fn` (usable directly without C0 elaboration). -/
@[expose] public def fiWrap6Fn (entry callee : Sym) : Fn :=
  ⟨entry, [i64, i64, i64, i64, i64, i64], [i64], fiWrap6Body callee⟩

end LeanQbe.T.Examples.FastInterp
