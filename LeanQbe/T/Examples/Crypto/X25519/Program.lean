module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BignumProg

/-!
# Constant-Time RFC 7748 X25519 PHOAS IR (`LeanQbe.T.Examples.Crypto.X25519.Program`)

Branch-free, secret-index-free, division-free PHOAS / `tqbe` IR implementation of RFC 7748 X25519
elliptic-curve Diffie-Hellman on 4×64-bit limbs over $\mathbb{F}_{2^{255}-19}$:
- Reuses verified `load4K`, `store4K`, `mulRow0K`, `mulRowAccK`, `add4K`, `sub4K`, `addImm4K`, and
  `select4K` from `LeanQbe.T.Examples.BignumProg` (`umulw`/`addc`/`subb`/`select`).
- Modularizes all field arithmetic into compact `≤ 5`-arg, `≤ 4`-ret functions (`fe_reduce5`,
  `fe_sqr`, `fe_sqr_n`, `fe_mul_pt`, `fe_mul_a24`, `fe_add_pt`, `fe_sub_pt`, `fe_cswap2`, `fe_inv`,
  `x25519_scalarmult`, `x25519_bytes`) so every function compiles cleanly and rapidly on both
  SysV x86-64 (`mulx`/`adcx`/`adox`/`cmovcc`) and AAPCS64 AArch64 (`MUL`/`UMULH`/`ADCS`/`CSEL`),
  as well as `FastInterp` and `PrintC`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Crypto.X25519

open LeanQbe.T
open LeanQbe.T.Examples.Bignum

/-! ## 1. Branchless 4-Limb Field & Bitwise-Mask Combinators -/

/-- Branchless conditional subtraction of `p25519 = [p0, p1, p2, p3]`:
returns `x` if `x < p25519`, else `x - p25519`. -/
def condSubPK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x0 x1 x2 x3 : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %d0:l, %w0:b = subb %x0, imm ⟨p0⟩, false
    %d1:l, %w1:b = subb %x1, imm ⟨p1⟩, %w0
    %d2:l, %w2:b = subb %x2, imm ⟨p2⟩, %w1
    %d3:l, %w3:b = subb %x3, imm ⟨p3⟩, %w2
    %r0:l, %r1:l, %r2:l, %r3:l <- select4K(%w3, %x0, %x1, %x2, %x3, %d0, %d1, %d2, %d3)
    ⟨k r0 r1 r2 r3⟩
  }

/-- Canonicalize any 256-bit 4-limb value (`< 2^256 < 3 * p25519`) into `[0, p25519)` via two
branchless conditional subtractions of `p25519`. -/
def canon256K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x0 x1 x2 x3 : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %y0:l, %y1:l, %y2:l, %y3:l <- condSubPK(%x0, %x1, %x2, %x3)
    %z0:l, %z1:l, %z2:l, %z3:l <- condSubPK(%y0, %y1, %y2, %y3)
    ⟨k z0 z1 z2 z3⟩
  }

/-- In-register 4×4 schoolbook multiply (`16` `umulw`s) producing 8 limbs `r0..r7`. -/
def mul4x4RegK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (a0 a1 a2 a3 b0 b1 b2 b3 : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → Expr V L rs) :
    Expr V L rs :=
  tqbe {
    %r0:l, %t1:l, %t2:l, %t3:l, %t4:l <- mulRow0K(%a0, %a1, %a2, %a3, %b0)
    %r1:l, %u2:l, %u3:l, %u4:l, %u5:l <- mulRowAccK(%a0, %a1, %a2, %a3, %b1, %t1, %t2, %t3, %t4)
    %r2:l, %v3:l, %v4:l, %v5:l, %v6:l <- mulRowAccK(%a0, %a1, %a2, %a3, %b2, %u2, %u3, %u4, %u5)
    %r3:l, %r4:l, %r5:l, %r6:l, %r7:l <- mulRowAccK(%a0, %a1, %a2, %a3, %b3, %v3, %v4, %v5, %v6)
    ⟨k r0 r1 r2 r3 r4 r5 r6 r7⟩
  }

/-- Dedicated symmetric 4×4 squaring (`10` `umulw`s + `21` `addc`s) producing 8 limbs `r0..r7`. -/
def sqr4x4RegK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (a0 a1 a2 a3 : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → Expr V L rs) :
    Expr V L rs :=
  tqbe {
    %o1:l, %h01:l = umulw %a1, %a0
    %l02:l, %h02:l = umulw %a2, %a0
    %t2:l, %c01:b = addc %h01, %l02, false
    %l03:l, %h03:l = umulw %a3, %a0
    %t3:l, %c02:b = addc %h02, %l03, %c01
    %t4:l, %_:b   = addc %h03, 0, %c02
    %l12:l, %h12:l = umulw %a2, %a1
    %u3:l, %cx0:b = addc %t3, %l12, false
    %l13:l, %h13:l = umulw %a3, %a1
    %v4:l, %ox0:b = addc %t4, %h12, false
    %u4:l, %cx1:b = addc %v4, %l13, %cx0
    %v5:l, %_:b   = addc %h13, 0, %ox0
    %u5:l, %_:b   = addc %v5, 0, %cx1
    %l23:l, %h23:l = umulw %a3, %a2
    %w5:l, %c23:b = addc %u5, %l23, false
    %w6:l, %_:b   = addc %h23, 0, %c23
    %d1:l, %dc1:b = addc %o1, %o1, false
    %d2:l, %dc2:b = addc %t2, %t2, %dc1
    %d3:l, %dc3:b = addc %u3, %u3, %dc2
    %d4:l, %dc4:b = addc %u4, %u4, %dc3
    %d5:l, %dc5:b = addc %w5, %w5, %dc4
    %d6:l, %dc6:b = addc %w6, %w6, %dc5
    %d7:l, %_:b   = addc 0, 0, %dc6
    %r0:l, %s0h:l = umulw %a0, %a0
    %s1l:l, %s1h:l = umulw %a1, %a1
    %s2l:l, %s2h:l = umulw %a2, %a2
    %s3l:l, %s3h:l = umulw %a3, %a3
    %r1:l, %ac1:b = addc %d1, %s0h, false
    %r2:l, %ac2:b = addc %d2, %s1l, %ac1
    %r3:l, %ac3:b = addc %d3, %s1h, %ac2
    %r4:l, %ac4:b = addc %d4, %s2l, %ac3
    %r5:l, %ac5:b = addc %d5, %s2h, %ac4
    %r6:l, %ac6:b = addc %d6, %s3l, %ac5
    %r7:l, %_:b   = addc %d7, %s3h, %ac6
    ⟨k r0 r1 r2 r3 r4 r5 r6 r7⟩
  }

/-- Reduce an 8-limb 512-bit product `[r0..r7]` modulo `p25519` into canonical `[0, p25519)` by
folding `r4..r7 * 38` and calling `$fe_reduce5`. -/
def callReduce512K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (r0 r1 r2 r3 r4 r5 r6 r7 : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %c38:l = copy 38
    %u0:l, %u1:l, %u2:l, %u3:l, %u4:l <-
      mulRowAccK(%r4, %r5, %r6, %r7, %c38, %r0, %r1, %r2, %r3)
    %z0:l, %z1:l, %z2:l, %z3:l = call $fe_reduce5(%u0, %u1, %u2, %u3, %u4)
    ⟨k z0 z1 z2 z3⟩
  }

/-- RFC 7748 §5 scalar clamping on 4 little-endian `u64` limbs. -/
def clampScalar4K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (s0 s1 s2 s3 : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %k0:l = and %s0, 0xfffffffffffffff8
    %t3:l = and %s3, 0x3fffffffffffffff
    %k3:l = or %t3, 0x4000000000000000
    ⟨k k0 s1 s2 k3⟩
  }

/-- RFC 7748 §5 `u`-coordinate decoding on 4 little-endian `u64` limbs: clear bit 255, reduce
modulo `p25519`. -/
def decodeU4K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (u0 u1 u2 u3 : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %u3m:l = and %u3, 0x7fffffffffffffff
    %x0:l, %x1:l, %x2:l, %x3:l <- condSubPK(%u0, %u1, %u2, %u3m)
    ⟨k x0 x1 x2 x3⟩
  }

/-- Branchless, secret-index-free extraction of bit `bitIdx` (`0 ≤ bitIdx < 256`) from 4 `u64`
limbs `[k0, k1, k2, k3]`. -/
def extractBit4K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (k0 k1 k2 k3 bitIdx : V i64)
    (k : V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %widx:l = lshr %bitIdx, 6
    %sh:l = and %bitIdx, 63
    %is0:b = ceql %widx, 0
    %is1:b = ceql %widx, 1
    %is2:b = ceql %widx, 2
    %w23:l = select %is2, %k2, %k3
    %w123:l = select %is1, %k1, %w23
    %kw:l = select %is0, %k0, %w123
    %shifted:l = lshr %kw, %sh
    %kt:l = and %shifted, 1
    ⟨k kt⟩
  }

/-- Helper calling a `(tmp, b0..b3) -> (r0..r3)` binary field op via caller's 32-byte slot `tmp`. -/
def callFeBinPtK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (tmp a0 a1 a2 a3 b0 b1 b2 b3 : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    use store4K(%tmp, %a0, %a1, %a2, %a3)
    ⟨.call (as := [i64, i64, i64, i64, i64]) (bs := [i64, i64, i64, i64]) callee
      (Arg.var tmp, Arg.var b0, Arg.var b1, Arg.var b2, Arg.var b3, ())
      fun (r0, r1, r2, r3, ()) => k r0 r1 r2 r3⟩
  }

def callFeMulK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (tmp a0 a1 a2 a3 b0 b1 b2 b3 : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  callFeBinPtK "fe_mul_pt" tmp a0 a1 a2 a3 b0 b1 b2 b3 k

def callFeAddK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (tmp a0 a1 a2 a3 b0 b1 b2 b3 : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  callFeBinPtK "fe_add_pt" tmp a0 a1 a2 a3 b0 b1 b2 b3 k

def callFeSubK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (tmp a0 a1 a2 a3 b0 b1 b2 b3 : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  callFeBinPtK "fe_sub_pt" tmp a0 a1 a2 a3 b0 b1 b2 b3 k

/-- Swap 4-limb field elements `(a0..a3)` and `(b0..b3)` via two `$fe_cswap2` calls. -/
def callCswap4K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (swapBit a0 a1 a2 a3 b0 b1 b2 b3 : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → Expr V L rs) :
    Expr V L rs :=
  tqbe {
    %na0:l, %na1:l, %nb0:l, %nb1:l = call $fe_cswap2(%swapBit, %a0, %a1, %b0, %b1)
    %na2:l, %na3:l, %nb2:l, %nb3:l = call $fe_cswap2(%swapBit, %a2, %a3, %b2, %b3)
    ⟨k na0 na1 na2 na3 nb0 nb1 nb2 nb3⟩
  }

/-! ## 2. Modular Field Functions & RFC 7748 `x25519_scalarmult` -/

/-- `fe_reduce5(u0..u4) -> (r0..r3)`: fold 5th limb `u4 < 2^32` via `2^256 ≡ 38 (mod p25519)` and
canonicalize to `< p25519`. -/
def feReduce5Prog : Func [i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
  tqbe(%u0:l, %u1:l, %u2:l, %u3:l, %u4:l) -> (l, l, l, l) {
    %z:l = copy 0
    %f0:l = mul %u4, 38
    %v0:l, %v1:l, %v2:l, %v3:l, %cv:b <- add4K(%u0, %u1, %u2, %u3, %f0, %z, %z, %z)
    %cf:l = select %cv, 38, 0
    %w0:l, %w1:l, %w2:l, %w3:l, %_:b <- add4K(%v0, %v1, %v2, %v3, %cf, %z, %z, %z)
    %r0:l, %r1:l, %r2:l, %r3:l <- canon256K(%w0, %w1, %w2, %w3)
    ret %r0, %r1, %r2, %r3
  }

/-- `fe_sqr(a0..a3) -> (r0..r3)`: dedicated 14-`umulw` register-only field squaring mod `p25519`. -/
def feSqrProg : Func [i64, i64, i64, i64] [i64, i64, i64, i64] :=
  tqbe(%a0:l, %a1:l, %a2:l, %a3:l) -> (l, l, l, l) {
    %p0:l, %p1:l, %p2:l, %p3:l, %p4:l, %p5:l, %p6:l, %p7:l <- sqr4x4RegK(%a0, %a1, %a2, %a3)
    %r0:l, %r1:l, %r2:l, %r3:l <- callReduce512K(%p0, %p1, %p2, %p3, %p4, %p5, %p6, %p7)
    ret %r0, %r1, %r2, %r3
  }

/-- `fe_sqr_n(a0..a3, n) -> (r0..r3)`: `n`-fold iterated squaring `a^(2^n) mod p25519` (`n ≥ 1`). -/
def feSqrNProg : Func [i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
  tqbe(%a0:l, %a1:l, %a2:l, %a3:l, %n:l) -> (l, l, l, l) {
    loop @lp(%x0:l = %a0, %x1:l = %a1, %x2:l = %a2, %x3:l = %a3, %cnt:l = %n)
        -> @done(%r0:l, %r1:l, %r2:l, %r3:l) {
      %y0:l, %y1:l, %y2:l, %y3:l = call $fe_sqr(%x0, %x1, %x2, %x3)
      %cnt1:l = sub %cnt, 1
      %more:b = cnel %cnt1, 0
      jnz %more, continue @lp(%y0, %y1, %y2, %y3, %cnt1), break @done(%y0, %y1, %y2, %y3)
    }
    ret %r0, %r1, %r2, %r3
  }

/-- `fe_mul_pt(pa, b0..b3) -> (r0..r3)`: 20-`umulw` field multiply `(load4(pa) * b) mod p25519`. -/
def feMulPtProg : Func [i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
  tqbe(%pa:l, %b0:l, %b1:l, %b2:l, %b3:l) -> (l, l, l, l) {
    %a0:l, %a1:l, %a2:l, %a3:l <- load4K(%pa)
    %p0:l, %p1:l, %p2:l, %p3:l, %p4:l, %p5:l, %p6:l, %p7:l <-
      mul4x4RegK(%a0, %a1, %a2, %a3, %b0, %b1, %b2, %b3)
    %r0:l, %r1:l, %r2:l, %r3:l <- callReduce512K(%p0, %p1, %p2, %p3, %p4, %p5, %p6, %p7)
    ret %r0, %r1, %r2, %r3
  }

/-- `fe_mul_a24(a0..a3) -> (r0..r3)`: 4-`umulw` multiply by `a24 = 121665` mod `p25519`. -/
def feMulA24Prog : Func [i64, i64, i64, i64] [i64, i64, i64, i64] :=
  tqbe(%a0:l, %a1:l, %a2:l, %a3:l) -> (l, l, l, l) {
    %ca24:l = copy 121665
    %u0:l, %u1:l, %u2:l, %u3:l, %u4:l <- mulRow0K(%a0, %a1, %a2, %a3, %ca24)
    %r0:l, %r1:l, %r2:l, %r3:l = call $fe_reduce5(%u0, %u1, %u2, %u3, %u4)
    ret %r0, %r1, %r2, %r3
  }

/-- `fe_add_pt(pa, b0..b3) -> (r0..r3)`: branchless `(load4(pa) + b) mod p25519`. -/
def feAddPtProg : Func [i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
  tqbe(%pa:l, %b0:l, %b1:l, %b2:l, %b3:l) -> (l, l, l, l) {
    %a0:l, %a1:l, %a2:l, %a3:l <- load4K(%pa)
    %s0:l, %s1:l, %s2:l, %s3:l, %_:b <- add4K(%a0, %a1, %a2, %a3, %b0, %b1, %b2, %b3)
    %r0:l, %r1:l, %r2:l, %r3:l <- condSubPK(%s0, %s1, %s2, %s3)
    ret %r0, %r1, %r2, %r3
  }

/-- `fe_sub_pt(pa, b0..b3) -> (r0..r3)`: branchless `(load4(pa) - b) mod p25519`. -/
def feSubPtProg : Func [i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
  tqbe(%pa:l, %b0:l, %b1:l, %b2:l, %b3:l) -> (l, l, l, l) {
    %a0:l, %a1:l, %a2:l, %a3:l <- load4K(%pa)
    %d0:l, %d1:l, %d2:l, %d3:l, %w3:b <- sub4K(%a0, %a1, %a2, %a3, %b0, %b1, %b2, %b3)
    %s0:l, %s1:l, %s2:l, %s3:l, %_:b <- addImm4K(%d0, %d1, %d2, %d3, ⟨p0⟩, ⟨p1⟩, ⟨p2⟩, ⟨p3⟩)
    %r0:l, %r1:l, %r2:l, %r3:l <- select4K(%w3, %s0, %s1, %s2, %s3, %d0, %d1, %d2, %d3)
    ret %r0, %r1, %r2, %r3
  }

/-- `fe_cswap2(swapBit, a0, a1, b0, b1) -> (na0, na1, nb0, nb1)`: RFC 7748 §5 constant-time
conditional swap of two limb pairs via bitwise mask `mask = 0 - swapBit`. -/
def feCswap2Prog : Func [i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
  tqbe(%swapBit:l, %a0:l, %a1:l, %b0:l, %b1:l) -> (l, l, l, l) {
    %mask:l = sub 0, %swapBit
    %x0:l = xor %a0, %b0
    %m0:l = and %x0, %mask
    %na0:l = xor %a0, %m0
    %nb0:l = xor %b0, %m0
    %x1:l = xor %a1, %b1
    %m1:l = and %x1, %mask
    %na1:l = xor %a1, %m1
    %nb1:l = xor %b1, %m1
    ret %na0, %na1, %nb0, %nb1
  }

/-- `fe_inv(tmp, z0..z3) -> (r0..r3)`: 254-squaring + 11-mul addition chain `z^(p25519 - 2) mod p`.
Matches `Spec.feInvChain` step-for-step. -/
def feInvProg : Func [i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
  tqbe(%tmp:l, %z0:l, %z1:l, %z2:l, %z3:l) -> (l, l, l, l) {
    %v1_0:l, %v1_1:l, %v1_2:l, %v1_3:l = call $fe_sqr(%z0, %z1, %z2, %z3)
    %v2_0:l, %v2_1:l, %v2_2:l, %v2_3:l = call $fe_sqr_n(%v1_0, %v1_1, %v1_2, %v1_3, 2:l)
    %v3_0:l, %v3_1:l, %v3_2:l, %v3_3:l <-
      callFeMulK(%tmp, %v2_0, %v2_1, %v2_2, %v2_3, %z0, %z1, %z2, %z3)
    %v4_0:l, %v4_1:l, %v4_2:l, %v4_3:l <-
      callFeMulK(%tmp, %v1_0, %v1_1, %v1_2, %v1_3, %v3_0, %v3_1, %v3_2, %v3_3)
    %v5_0:l, %v5_1:l, %v5_2:l, %v5_3:l = call $fe_sqr(%v4_0, %v4_1, %v4_2, %v4_3)
    %v6_0:l, %v6_1:l, %v6_2:l, %v6_3:l <-
      callFeMulK(%tmp, %v3_0, %v3_1, %v3_2, %v3_3, %v5_0, %v5_1, %v5_2, %v5_3)
    %v7_0:l, %v7_1:l, %v7_2:l, %v7_3:l = call $fe_sqr_n(%v6_0, %v6_1, %v6_2, %v6_3, 5:l)
    %v8_0:l, %v8_1:l, %v8_2:l, %v8_3:l <-
      callFeMulK(%tmp, %v7_0, %v7_1, %v7_2, %v7_3, %v6_0, %v6_1, %v6_2, %v6_3)
    %v9_0:l, %v9_1:l, %v9_2:l, %v9_3:l = call $fe_sqr_n(%v8_0, %v8_1, %v8_2, %v8_3, 10:l)
    %v10_0:l, %v10_1:l, %v10_2:l, %v10_3:l <-
      callFeMulK(%tmp, %v9_0, %v9_1, %v9_2, %v9_3, %v8_0, %v8_1, %v8_2, %v8_3)
    %v11_0:l, %v11_1:l, %v11_2:l, %v11_3:l = call $fe_sqr_n(%v10_0, %v10_1, %v10_2, %v10_3, 20:l)
    %v12_0:l, %v12_1:l, %v12_2:l, %v12_3:l <-
      callFeMulK(%tmp, %v11_0, %v11_1, %v11_2, %v11_3, %v10_0, %v10_1, %v10_2, %v10_3)
    %v13_0:l, %v13_1:l, %v13_2:l, %v13_3:l = call $fe_sqr_n(%v12_0, %v12_1, %v12_2, %v12_3, 10:l)
    %v14_0:l, %v14_1:l, %v14_2:l, %v14_3:l <-
      callFeMulK(%tmp, %v13_0, %v13_1, %v13_2, %v13_3, %v8_0, %v8_1, %v8_2, %v8_3)
    %v15_0:l, %v15_1:l, %v15_2:l, %v15_3:l = call $fe_sqr_n(%v14_0, %v14_1, %v14_2, %v14_3, 50:l)
    %v16_0:l, %v16_1:l, %v16_2:l, %v16_3:l <-
      callFeMulK(%tmp, %v15_0, %v15_1, %v15_2, %v15_3, %v14_0, %v14_1, %v14_2, %v14_3)
    %v17_0:l, %v17_1:l, %v17_2:l, %v17_3:l = call $fe_sqr_n(%v16_0, %v16_1, %v16_2, %v16_3, 100:l)
    %v18_0:l, %v18_1:l, %v18_2:l, %v18_3:l <-
      callFeMulK(%tmp, %v17_0, %v17_1, %v17_2, %v17_3, %v16_0, %v16_1, %v16_2, %v16_3)
    %v19_0:l, %v19_1:l, %v19_2:l, %v19_3:l = call $fe_sqr_n(%v18_0, %v18_1, %v18_2, %v18_3, 50:l)
    %v20_0:l, %v20_1:l, %v20_2:l, %v20_3:l <-
      callFeMulK(%tmp, %v19_0, %v19_1, %v19_2, %v19_3, %v14_0, %v14_1, %v14_2, %v14_3)
    %v21_0:l, %v21_1:l, %v21_2:l, %v21_3:l = call $fe_sqr_n(%v20_0, %v20_1, %v20_2, %v20_3, 5:l)
    %r0:l, %r1:l, %r2:l, %r3:l <-
      callFeMulK(%tmp, %v21_0, %v21_1, %v21_2, %v21_3, %v4_0, %v4_1, %v4_2, %v4_3)
    ret %r0, %r1, %r2, %r3
  }

/-- Single RFC 7748 §5 Montgomery ladder arithmetic step (after `callCswap4K`). -/
def ladderArithK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (tmp x1_0 x1_1 x1_2 x1_3 x2_0 x2_1 x2_2 x2_3 z2_0 z2_1 z2_2 z2_3
      x3_0 x3_1 x3_2 x3_3 z3_0 z3_1 z3_2 z3_3 : V i64)
    (k : V i64 → V i64 → V i64 → V i64 →
         V i64 → V i64 → V i64 → V i64 →
         V i64 → V i64 → V i64 → V i64 →
         V i64 → V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %a0:l, %a1:l, %a2:l, %a3:l <-
      callFeAddK(%tmp, %x2_0, %x2_1, %x2_2, %x2_3, %z2_0, %z2_1, %z2_2, %z2_3)
    %aa0:l, %aa1:l, %aa2:l, %aa3:l = call $fe_sqr(%a0, %a1, %a2, %a3)
    %b0:l, %b1:l, %b2:l, %b3:l <-
      callFeSubK(%tmp, %x2_0, %x2_1, %x2_2, %x2_3, %z2_0, %z2_1, %z2_2, %z2_3)
    %bb0:l, %bb1:l, %bb2:l, %bb3:l = call $fe_sqr(%b0, %b1, %b2, %b3)
    %e0:l, %e1:l, %e2:l, %e3:l <-
      callFeSubK(%tmp, %aa0, %aa1, %aa2, %aa3, %bb0, %bb1, %bb2, %bb3)
    %c0:l, %c1:l, %c2:l, %c3:l <-
      callFeAddK(%tmp, %x3_0, %x3_1, %x3_2, %x3_3, %z3_0, %z3_1, %z3_2, %z3_3)
    %d0:l, %d1:l, %d2:l, %d3:l <-
      callFeSubK(%tmp, %x3_0, %x3_1, %x3_2, %x3_3, %z3_0, %z3_1, %z3_2, %z3_3)
    %da0:l, %da1:l, %da2:l, %da3:l <-
      callFeMulK(%tmp, %d0, %d1, %d2, %d3, %a0, %a1, %a2, %a3)
    %cb0:l, %cb1:l, %cb2:l, %cb3:l <-
      callFeMulK(%tmp, %c0, %c1, %c2, %c3, %b0, %b1, %b2, %b3)
    %s0:l, %s1:l, %s2:l, %s3:l <-
      callFeAddK(%tmp, %da0, %da1, %da2, %da3, %cb0, %cb1, %cb2, %cb3)
    %nx3_0:l, %nx3_1:l, %nx3_2:l, %nx3_3:l = call $fe_sqr(%s0, %s1, %s2, %s3)
    %df0:l, %df1:l, %df2:l, %df3:l <-
      callFeSubK(%tmp, %da0, %da1, %da2, %da3, %cb0, %cb1, %cb2, %cb3)
    %sq0:l, %sq1:l, %sq2:l, %sq3:l = call $fe_sqr(%df0, %df1, %df2, %df3)
    %nz3_0:l, %nz3_1:l, %nz3_2:l, %nz3_3:l <-
      callFeMulK(%tmp, %x1_0, %x1_1, %x1_2, %x1_3, %sq0, %sq1, %sq2, %sq3)
    %nx2_0:l, %nx2_1:l, %nx2_2:l, %nx2_3:l <-
      callFeMulK(%tmp, %aa0, %aa1, %aa2, %aa3, %bb0, %bb1, %bb2, %bb3)
    %ae0:l, %ae1:l, %ae2:l, %ae3:l = call $fe_mul_a24(%e0, %e1, %e2, %e3)
    %aae0:l, %aae1:l, %aae2:l, %aae3:l <-
      callFeAddK(%tmp, %aa0, %aa1, %aa2, %aa3, %ae0, %ae1, %ae2, %ae3)
    %nz2_0:l, %nz2_1:l, %nz2_2:l, %nz2_3:l <-
      callFeMulK(%tmp, %e0, %e1, %e2, %e3, %aae0, %aae1, %aae2, %aae3)
    ⟨k nx2_0 nx2_1 nx2_2 nx2_3 nz2_0 nz2_1 nz2_2 nz2_3
       nx3_0 nx3_1 nx3_2 nx3_3 nz3_0 nz3_1 nz3_2 nz3_3⟩
  }

/-- `x25519_scalarmult(out, scalar, u)`: constant-time RFC 7748 X25519 scalar multiplication
writing canonical 32-byte little-endian output to `out`. -/
def x25519Scalarmult : Func [i64, i64, i64] [] :=
  tqbe(%out:l, %pscalar:l, %pu:l) -> () {
    %s0:l, %s1:l, %s2:l, %s3:l <- load4K(%pscalar)
    %u0:l, %u1:l, %u2:l, %u3:l <- load4K(%pu)
    %k0:l, %k1:l, %k2:l, %k3:l <- clampScalar4K(%s0, %s1, %s2, %s3)
    %x1_0:l, %x1_1:l, %x1_2:l, %x1_3:l <- decodeU4K(%u0, %u1, %u2, %u3)
    loop @lp(%x2_0:l = 1, %x2_1:l = 0, %x2_2:l = 0, %x2_3:l = 0,
             %z2_0:l = 0, %z2_1:l = 0, %z2_2:l = 0, %z2_3:l = 0,
             %x3_0:l = %x1_0, %x3_1:l = %x1_1, %x3_2:l = %x1_2, %x3_3:l = %x1_3,
             %z3_0:l = 1, %z3_1:l = 0, %z3_2:l = 0, %z3_3:l = 0,
             %swap:l = 0, %rem:l = 255)
        -> @done(%fx2_0:l, %fx2_1:l, %fx2_2:l, %fx2_3:l,
                 %fz2_0:l, %fz2_1:l, %fz2_2:l, %fz2_3:l,
                 %fx3_0:l, %fx3_1:l, %fx3_2:l, %fx3_3:l,
                 %fz3_0:l, %fz3_1:l, %fz3_2:l, %fz3_3:l,
                 %fswap:l) {
      %t:l = sub %rem, 1
      %kt:l <- extractBit4K(%k0, %k1, %k2, %k3, %t)
      %swap1:l = xor %swap, %kt
      %cx2_0:l, %cx2_1:l, %cx2_2:l, %cx2_3:l, %cx3_0:l, %cx3_1:l, %cx3_2:l, %cx3_3:l <-
        callCswap4K(%swap1, %x2_0, %x2_1, %x2_2, %x2_3, %x3_0, %x3_1, %x3_2, %x3_3)
      %cz2_0:l, %cz2_1:l, %cz2_2:l, %cz2_3:l, %cz3_0:l, %cz3_1:l, %cz3_2:l, %cz3_3:l <-
        callCswap4K(%swap1, %z2_0, %z2_1, %z2_2, %z2_3, %z3_0, %z3_1, %z3_2, %z3_3)
      %nx2_0:l, %nx2_1:l, %nx2_2:l, %nx2_3:l,
      %nz2_0:l, %nz2_1:l, %nz2_2:l, %nz2_3:l,
      %nx3_0:l, %nx3_1:l, %nx3_2:l, %nx3_3:l,
      %nz3_0:l, %nz3_1:l, %nz3_2:l, %nz3_3:l <-
        ladderArithK(%out, %x1_0, %x1_1, %x1_2, %x1_3,
          %cx2_0, %cx2_1, %cx2_2, %cx2_3, %cz2_0, %cz2_1, %cz2_2, %cz2_3,
          %cx3_0, %cx3_1, %cx3_2, %cx3_3, %cz3_0, %cz3_1, %cz3_2, %cz3_3)
      %more:b = cnel %t, 0
      jnz %more,
        continue @lp(%nx2_0, %nx2_1, %nx2_2, %nx2_3, %nz2_0, %nz2_1, %nz2_2, %nz2_3,
                     %nx3_0, %nx3_1, %nx3_2, %nx3_3, %nz3_0, %nz3_1, %nz3_2, %nz3_3,
                     %kt, %t),
        break @done(%nx2_0, %nx2_1, %nx2_2, %nx2_3, %nz2_0, %nz2_1, %nz2_2, %nz2_3,
                    %nx3_0, %nx3_1, %nx3_2, %nx3_3, %nz3_0, %nz3_1, %nz3_2, %nz3_3,
                    %kt)
    }
    %rx2_0:l, %rx2_1:l, %rx2_2:l, %rx2_3:l, %_:l, %_:l, %_:l, %_:l <-
      callCswap4K(%fswap, %fx2_0, %fx2_1, %fx2_2, %fx2_3, %fx3_0, %fx3_1, %fx3_2, %fx3_3)
    %rz2_0:l, %rz2_1:l, %rz2_2:l, %rz2_3:l, %_:l, %_:l, %_:l, %_:l <-
      callCswap4K(%fswap, %fz2_0, %fz2_1, %fz2_2, %fz2_3, %fz3_0, %fz3_1, %fz3_2, %fz3_3)
    %zi0:l, %zi1:l, %zi2:l, %zi3:l = call $fe_inv(%out, %rz2_0, %rz2_1, %rz2_2, %rz2_3)
    %o0:l, %o1:l, %o2:l, %o3:l <-
      callFeMulK(%out, %rx2_0, %rx2_1, %rx2_2, %rx2_3, %zi0, %zi1, %zi2, %zi3)
    use store4K(%out, %o0, %o1, %o2, %o3)
    ret
  }

/-- 6-argument byte-buffer wrapper `(pscalar, slen, pu, ulen, pout, olen) -> rc` verifying 32-byte
buffer sizes before invoking `x25519_scalarmult(pout, pscalar, pu)` (serves both `NativeProc` and
`FastInterp` `Spec6At` / `Verified6`). -/
def x25519BytesBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%pscalar:l, %slen:l, %pu:l, %ulen:l, %pout:l, %olen:l) -> l {
    %oks =b ceql %slen, 32
    jnz %oks, {
      %oku =b ceql %ulen, 32
      jnz %oku, {
        %oko =b ceql %olen, 32
        jnz %oko, {
          call $x25519_scalarmult(%pout, %pscalar, %pu)
          ret 1
        }, { ret 0 }
      }, { ret 0 }
    }, { ret 0 }
  }

/-! ## 3. Named `Fn`s and `Module` Packaging -/

def feReduce5Fn : Fn :=
  ⟨"fe_reduce5", [i64, i64, i64, i64, i64], [i64, i64, i64, i64], feReduce5Prog⟩

def feSqrFn : Fn :=
  ⟨"fe_sqr", [i64, i64, i64, i64], [i64, i64, i64, i64], feSqrProg⟩

def feSqrNFn : Fn :=
  ⟨"fe_sqr_n", [i64, i64, i64, i64, i64], [i64, i64, i64, i64], feSqrNProg⟩

def feMulPtFn : Fn :=
  ⟨"fe_mul_pt", [i64, i64, i64, i64, i64], [i64, i64, i64, i64], feMulPtProg⟩

def feMulA24Fn : Fn :=
  ⟨"fe_mul_a24", [i64, i64, i64, i64], [i64, i64, i64, i64], feMulA24Prog⟩

def feAddPtFn : Fn :=
  ⟨"fe_add_pt", [i64, i64, i64, i64, i64], [i64, i64, i64, i64], feAddPtProg⟩

def feSubPtFn : Fn :=
  ⟨"fe_sub_pt", [i64, i64, i64, i64, i64], [i64, i64, i64, i64], feSubPtProg⟩

def feCswap2Fn : Fn :=
  ⟨"fe_cswap2", [i64, i64, i64, i64, i64], [i64, i64, i64, i64], feCswap2Prog⟩

def feInvFn : Fn :=
  ⟨"fe_inv", [i64, i64, i64, i64, i64], [i64, i64, i64, i64], feInvProg⟩

def x25519ScalarmultFn : Fn :=
  ⟨"x25519_scalarmult", [i64, i64, i64], [], x25519Scalarmult⟩

def x25519BytesFn : Fn :=
  ⟨"x25519_bytes", [i64, i64, i64, i64, i64, i64], [i64], x25519BytesBody⟩

/-- Complete 11-function acyclic X25519 module in topological call order. -/
def x25519Mod : Module :=
  ⟨[feReduce5Fn, feSqrFn, feSqrNFn, feMulPtFn, feMulA24Fn,
    feAddPtFn, feSubPtFn, feCswap2Fn, feInvFn,
    x25519ScalarmultFn, x25519BytesFn], [], [], []⟩

end LeanQbe.T.Examples.Crypto.X25519
