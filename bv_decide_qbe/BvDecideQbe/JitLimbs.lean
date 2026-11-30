module

public import BvDecideQbe.JitRuntime
public import LeanQbe.T.Asm.JitImage
public import LeanQbe.T.Amd64.Asm.JitImage
public import LeanQbe.T.Amd64.Bignum

/-!
# Buffer ABI B: Pure `Nat` Fixed-Limb JIT Kernel Interface (`BvDecideQbe.JitLimbs`)

Safe pure-`Nat` fixed-limb invocation interface over `BvDecideQbe.JitRuntime.PinnedCode` and
`BvDecideQbe.JitRaw.callLimbsRaw`:
- Enforces `na, nb, nr <= 64` in Lean before invoking the header-free GMP-backed stub
  `void f(uint64_t *r, const uint64_t *a, const uint64_t *b)`.
- Canonicalizes returned `Nat`s (unboxed scalar when `< 2^63`, heap MPZ otherwise) with zero
  temporary GMP leaks.
- Wires LeanQbe's verified Curve25519 kernels (`mul4x4`, `addMod25519`, `subMod25519` from
  `LeanQbe.T.Amd64.Bignum`) through the pure-Lean verified assembler (`Amd64.Asm.ofAmd64`)
  into `PinnedCode`.
-/

set_option autoImplicit false

public section

namespace BvDecideQbe.JitLimbs

open LeanQbe.T.Asm
open BvDecideQbe.JitRaw
open BvDecideQbe.JitRuntime

/-! ## 1. Constants & Bounds -/

/-- Maximum supported input or output limb count (`64` x 64-bit limbs = 4096 bits). -/
def maxLimbs : Nat := 64

/-- Curve25519 field prime `2^255 - 19`. -/
def p25519 : Nat := 2 ^ 255 - 19

/-- Re-export of `JitRaw.isScalarNat` for verifying canonical scalar-vs-MPZ representation. -/
abbrev isScalarNat := JitRaw.isScalarNat

/-! ## 2. Safe Pure Fixed-Limb `callLimbs` & `PinnedLimbKernel` -/

/-- Invoke a pinned RX fixed-limb kernel at byte offset `off` inside `pc`, checking
`off < pc.len` and `na, nb, nr <= 64` in Lean before entering `JitRaw.callLimbsRaw`. -/
def callLimbs (pc : PinnedCode) (off : USize) (na nb nr : Nat) (a b : Nat) :
    Except String Nat :=
  if off.toNat >= pc.len.toNat then
    .error s!"jit_limbs: entry offset {off.toNat} >= code size {pc.len.toNat}"
  else if na > maxLimbs then
    .error s!"jit_limbs: na={na} exceeds maxLimbs={maxLimbs}"
  else if nb > maxLimbs then
    .error s!"jit_limbs: nb={nb} exceeds maxLimbs={maxLimbs}"
  else if nr > maxLimbs then
    .error s!"jit_limbs: nr={nr} exceeds maxLimbs={maxLimbs}"
  else
    .ok (callLimbsRaw (pc.base + off) na.toUSize nb.toUSize nr.toUSize a b)

/-- Pre-validated, permanently pinned fixed-limb JIT kernel with static `<= 64` limb bounds. -/
structure PinnedLimbKernel where
  private mk ::
  code : PinnedCode
  sym : String
  offset : USize
  na : Nat
  nb : Nat
  nr : Nat
  hNa : na ≤ maxLimbs
  hNb : nb ≤ maxLimbs
  hNr : nr ≤ maxLimbs

/-- Validate `na, nb, nr <= 64`, pin `img` into permanent RX memory, and resolve `sym`. -/
def PinnedLimbKernel.pin (img : JitImage) (sym : String) (na nb nr : Nat) :
    IO PinnedLimbKernel := do
  if hNa : na ≤ maxLimbs then
    if hNb : nb ≤ maxLimbs then
      if hNr : nr ≤ maxLimbs then
        let pc ← PinnedCode.pin img
        match pc.entryOffset sym with
        | .error e => throw (IO.userError e)
        | .ok off =>
          return {
            code := pc
            sym := sym
            offset := off
            na := na
            nb := nb
            nr := nr
            hNa := hNa
            hNb := hNb
            hNr := hNr
          }
      else
        throw (IO.userError s!"jit_limbs: nr={nr} exceeds maxLimbs={maxLimbs}")
    else
      throw (IO.userError s!"jit_limbs: nb={nb} exceeds maxLimbs={maxLimbs}")
  else
    throw (IO.userError s!"jit_limbs: na={na} exceeds maxLimbs={maxLimbs}")

/-- Total pure fixed-limb invocation on a permanently pinned kernel (`Nat -> Nat -> Nat`). -/
@[inline] def PinnedLimbKernel.call (k : PinnedLimbKernel) (a b : Nat) : Nat :=
  callLimbsRaw (k.code.base + k.offset) k.na.toUSize k.nb.toUSize k.nr.toUSize a b

/-! ## 3. Verified Curve25519 Kernel `JitImage`s & Pinned Bundle -/

/-- Verified SysV x86-64 `mul4x4` (`4 x 4 -> 8` limbs) assembled by `Amd64.Asm.ofAmd64`. -/
def mul4x4Amd64Image : Except String JitImage :=
  LeanQbe.T.Amd64.Asm.ofAmd64 ["mul4x4"] LeanQbe.T.Amd64.Bignum.mul4x4Compiled.code true

/-- Verified SysV x86-64 `addMod25519` (`4 x 4 -> 4` limbs) assembled by `Amd64.Asm.ofAmd64`. -/
def addMod25519Amd64Image : Except String JitImage :=
  LeanQbe.T.Amd64.Asm.ofAmd64 ["addMod25519"] LeanQbe.T.Amd64.Bignum.addMod25519Compiled.code true

/-- Verified SysV x86-64 `subMod25519` (`4 x 4 -> 4` limbs) assembled by `Amd64.Asm.ofAmd64`. -/
def subMod25519Amd64Image : Except String JitImage :=
  LeanQbe.T.Amd64.Asm.ofAmd64 ["subMod25519"] LeanQbe.T.Amd64.Bignum.subMod25519Compiled.code true

private def liftExceptIO {α : Type} (tag : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{tag}: {e}")

/-- Bundle of permanently pinned verified Curve25519 JIT kernels (`mul4x4`, `addMod25519`,
`subMod25519`) ready for pure `Nat` arithmetic calls. -/
structure Curve25519Jit where
  mul4x4Kernel : PinnedLimbKernel
  addMod25519Kernel : PinnedLimbKernel
  subMod25519Kernel : PinnedLimbKernel

/-- Assemble and pin all three verified Curve25519 kernels via `Amd64.Asm.ofAmd64`. -/
def Curve25519Jit.load : IO Curve25519Jit := do
  let imgMul ← liftExceptIO "Curve25519Jit.mul4x4" mul4x4Amd64Image
  let imgAdd ← liftExceptIO "Curve25519Jit.addMod25519" addMod25519Amd64Image
  let imgSub ← liftExceptIO "Curve25519Jit.subMod25519" subMod25519Amd64Image
  let kMul ← PinnedLimbKernel.pin imgMul "mul4x4" 4 4 8
  let kAdd ← PinnedLimbKernel.pin imgAdd "addMod25519" 4 4 4
  let kSub ← PinnedLimbKernel.pin imgSub "subMod25519" 4 4 4
  return { mul4x4Kernel := kMul, addMod25519Kernel := kAdd, subMod25519Kernel := kSub }

/-- Exact 4x4-limb multiplication (`a, b < 2^256 -> a * b < 2^512`) via verified `mul4x4`. -/
@[inline] def Curve25519Jit.mul4x4 (c : Curve25519Jit) (a b : Nat) : Nat :=
  c.mul4x4Kernel.call a b

/-- Unreduced-input modular addition via verified `addMod25519` (requires `a < p25519`,
`b < p25519`). -/
@[inline] def Curve25519Jit.addMod25519Raw (c : Curve25519Jit) (a b : Nat) : Nat :=
  c.addMod25519Kernel.call a b

/-- Total modular addition `(a + b) mod (2^255 - 19)` via verified `addMod25519`.
Inputs `< p25519` are passed directly without reduction. -/
@[inline] def Curve25519Jit.addMod25519 (c : Curve25519Jit) (a b : Nat) : Nat :=
  let a' := if a < p25519 then a else a % p25519
  let b' := if b < p25519 then b else b % p25519
  c.addMod25519Kernel.call a' b'

/-- Unreduced-input modular subtraction via verified `subMod25519` (requires `a < p25519`,
`b < p25519`). -/
@[inline] def Curve25519Jit.subMod25519Raw (c : Curve25519Jit) (a b : Nat) : Nat :=
  c.subMod25519Kernel.call a b

/-- Total modular subtraction `(a - b) mod (2^255 - 19)` via verified `subMod25519`.
Inputs `< p25519` are passed directly without reduction. -/
@[inline] def Curve25519Jit.subMod25519 (c : Curve25519Jit) (a b : Nat) : Nat :=
  let a' := if a < p25519 then a else a % p25519
  let b' := if b < p25519 then b else b % p25519
  c.subMod25519Kernel.call a' b'

/-- Pure-Lean mathematical reference for `(a + b) mod (2^255 - 19)`. -/
def addMod25519Ref (a b : Nat) : Nat :=
  (a + b) % p25519

/-- Pure-Lean mathematical reference for `(a - b) mod (2^255 - 19)`. -/
def subMod25519Ref (a b : Nat) : Nat :=
  let a' := a % p25519
  let b' := b % p25519
  if b' ≤ a' then a' - b' else a' + p25519 - b'

end BvDecideQbe.JitLimbs
