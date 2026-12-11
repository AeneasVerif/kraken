/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BignumProg
public import LeanQbe.T.Examples.Crypto.X25519.Program

/-!
# Constant-Time RFC 8032 Edwards25519 PHOAS IR (`LeanQbe.T.Examples.Crypto.Ed25519.Program`)

Branch-free, secret-index-free, division-free (`fnIsDoitSafe = true`) PHOAS / `tqbe` IR
implementation of RFC 8032 Ed25519 point arithmetic and scalar reduction modulo $L$:
- **Reuses all 8 verified field functions from `X25519.Program`**:
  `fe_reduce5`, `fe_sqr`, `fe_sqr_n`, `fe_mul_pt`, `fe_add_pt`, `fe_sub_pt`, `fe_cswap2`,
  `fe_inv`.
- **Extended twisted-Edwards curve operations**:
  `fe_pow252m3`, `ed25519_point_add`, `ed25519_point_double`, `ed25519_encode_point`,
  `ed25519_point_decode`, `ed25519_scalarmult`, `ed25519_scalarmult_base_raw`,
  `ed25519_scalarmult_base`, `ed25519_derive_pubkey`.
- **Subgroup scalar `mod L` arithmetic**:
  `ed25519_scalar_reduce` (2-step Barrett reduction), `ed25519_scalar_muladd`.
- **Length-checked 6-argument C-ABI / `Spec6At` / `Verified6` byte-buffer wrappers** (`*_bytes`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Crypto.Ed25519

open LeanQbe.T
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.Crypto.X25519

/-! ## 1. 64-Bit Limb Constants (`ed2D`, `edD`, `edSqrtM1`, `B`, `edL`, `edMu504`, `edR384`) -/

def ed2D0 : BitVec 64 := 0xebd69b9426b2f159#64
def ed2D1 : BitVec 64 := 0x00e0149a8283b156#64
def ed2D2 : BitVec 64 := 0x198e80f2eef3d130#64
def ed2D3 : BitVec 64 := 0x2406d9dc56dffce7#64

def edD0 : BitVec 64 := 0x75eb4dca135978a3#64
def edD1 : BitVec 64 := 0x00700a4d4141d8ab#64
def edD2 : BitVec 64 := 0x8cc740797779e898#64
def edD3 : BitVec 64 := 0x52036cee2b6ffe73#64

def edSqrtM1_0 : BitVec 64 := 0xc4ee1b274a0ea0b0#64
def edSqrtM1_1 : BitVec 64 := 0x2f431806ad2fe478#64
def edSqrtM1_2 : BitVec 64 := 0x2b4d00993dfbd7a7#64
def edSqrtM1_3 : BitVec 64 := 0x2b8324804fc1df0b#64

def edBx0 : BitVec 64 := 0xc9562d608f25d51a#64
def edBx1 : BitVec 64 := 0x692cc7609525a7b2#64
def edBx2 : BitVec 64 := 0xc0a4e231fdd6dc5c#64
def edBx3 : BitVec 64 := 0x216936d3cd6e53fe#64

def edBy0 : BitVec 64 := 0x6666666666666658#64
def edBy1 : BitVec 64 := 0x6666666666666666#64
def edBy2 : BitVec 64 := 0x6666666666666666#64
def edBy3 : BitVec 64 := 0x6666666666666666#64

def edBt0 : BitVec 64 := 0x6dde8ab3a5b7dda3#64
def edBt1 : BitVec 64 := 0x20f09f80775152f5#64
def edBt2 : BitVec 64 := 0x66ea4e8e64abe37d#64
def edBt3 : BitVec 64 := 0x67875f0fd78b7665#64

def edL0 : BitVec 64 := 0x5812631a5cf5d3ed#64
def edL1 : BitVec 64 := 0x14def9dea2f79cd6#64
def edL2 : BitVec 64 := 0x0000000000000000#64
def edL3 : BitVec 64 := 0x1000000000000000#64

def edMu0 : BitVec 64 := 0xa7ed9ce5a30a2c13#64
def edMu1 : BitVec 64 := 0xeb2106215d086329#64
def edMu2 : BitVec 64 := 0xffffffffffffffff#64
def edMu3 : BitVec 64 := 0x0fffffffffffffff#64

def edR0 : BitVec 64 := 0x39822129a02a6271#64
def edR1 : BitVec 64 := 0xb64a7f435e4fdd95#64
def edR2 : BitVec 64 := 0x7ed9ce5a30a2c131#64
def edR3 : BitVec 64 := 0x02106215d086329a#64

/-! ## 2. Shared PHOAS Combinators (`const4K`, `load128K`, `store128K`, Curve, & Barrett) -/

/-- Load 4 immediate `i64` limbs into SSA variables. -/
def const4K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (c0 c1 c2 c3 : BitVec 64)
    (k : V i64 → V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %x0:l = copy imm ⟨c0⟩
    %x1:l = copy imm ⟨c1⟩
    %x2:l = copy imm ⟨c2⟩
    %x3:l = copy imm ⟨c3⟩
    ⟨k x0 x1 x2 x3⟩
  }

/-- Load a 128-byte extended point `(X, Y, Z, T)` (`16` little-endian `i64` limbs) from `p`. -/
def load128K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (p : V i64)
    (k : V i64 → V i64 → V i64 → V i64 →
         V i64 → V i64 → V i64 → V i64 →
         V i64 → V i64 → V i64 → V i64 →
         V i64 → V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %x0:l, %x1:l, %x2:l, %x3:l <- load4K(%p)
    %py:l = add %p, 32
    %y0:l, %y1:l, %y2:l, %y3:l <- load4K(%py)
    %pz:l = add %p, 64
    %z0:l, %z1:l, %z2:l, %z3:l <- load4K(%pz)
    %pt:l = add %p, 96
    %t0:l, %t1:l, %t2:l, %t3:l <- load4K(%pt)
    ⟨k x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 t0 t1 t2 t3⟩
  }

/-- Store a 128-byte extended point `(X, Y, Z, T)` (`16` little-endian `i64` limbs) into `p`. -/
def store128K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (p x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 t0 t1 t2 t3 : V i64)
    (k : Expr V L rs) : Expr V L rs :=
  tqbe {
    use store4K(%p, %x0, %x1, %x2, %x3)
    %py:l = add %p, 32
    use store4K(%py, %y0, %y1, %y2, %y3)
    %pz:l = add %p, 64
    use store4K(%pz, %z0, %z1, %z2, %z3)
    %pt:l = add %p, 96
    use store4K(%pt, %t0, %t1, %t2, %t3)
    ⟨k⟩
  }

/-- Branchless constant-time 4-limb equality test (`a = b`). -/
def feEq4K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (a0 a1 a2 a3 b0 b1 b2 b3 : V i64)
    (k : V .bool → Expr V L rs) : Expr V L rs :=
  tqbe {
    %x0:l = xor %a0, %b0
    %x1:l = xor %a1, %b1
    %x2:l = xor %a2, %b2
    %x3:l = xor %a3, %b3
    %o01:l = or %x0, %x1
    %o23:l = or %x2, %x3
    %all:l = or %o01, %o23
    %eq:b = ceql %all, 0
    ⟨k eq⟩
  }

/-- Shared RFC 8032 §5.1.4 complete extended addition using 32-byte `tmp` scratch. -/
def edPointAddK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (tmp x1_0 x1_1 x1_2 x1_3 y1_0 y1_1 y1_2 y1_3
      z1_0 z1_1 z1_2 z1_3 t1_0 t1_1 t1_2 t1_3
      x2_0 x2_1 x2_2 x2_3 y2_0 y2_1 y2_2 y2_3
      z2_0 z2_1 z2_2 z2_3 t2_0 t2_1 t2_2 t2_3 : V i64)
    (k : V i64 → V i64 → V i64 → V i64 →
         V i64 → V i64 → V i64 → V i64 →
         V i64 → V i64 → V i64 → V i64 →
         V i64 → V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %yx1_0:l, %yx1_1:l, %yx1_2:l, %yx1_3:l <-
      callFeSubK(%tmp, %y1_0, %y1_1, %y1_2, %y1_3, %x1_0, %x1_1, %x1_2, %x1_3)
    %yx2_0:l, %yx2_1:l, %yx2_2:l, %yx2_3:l <-
      callFeSubK(%tmp, %y2_0, %y2_1, %y2_2, %y2_3, %x2_0, %x2_1, %x2_2, %x2_3)
    %a0:l, %a1:l, %a2:l, %a3:l <-
      callFeMulK(%tmp, %yx1_0, %yx1_1, %yx1_2, %yx1_3, %yx2_0, %yx2_1, %yx2_2, %yx2_3)
    %px1_0:l, %px1_1:l, %px1_2:l, %px1_3:l <-
      callFeAddK(%tmp, %y1_0, %y1_1, %y1_2, %y1_3, %x1_0, %x1_1, %x1_2, %x1_3)
    %px2_0:l, %px2_1:l, %px2_2:l, %px2_3:l <-
      callFeAddK(%tmp, %y2_0, %y2_1, %y2_2, %y2_3, %x2_0, %x2_1, %x2_2, %x2_3)
    %b0:l, %b1:l, %b2:l, %b3:l <-
      callFeMulK(%tmp, %px1_0, %px1_1, %px1_2, %px1_3, %px2_0, %px2_1, %px2_2, %px2_3)
    %k2d0:l, %k2d1:l, %k2d2:l, %k2d3:l <- const4K(⟨ed2D0⟩, ⟨ed2D1⟩, ⟨ed2D2⟩, ⟨ed2D3⟩)
    %dt0:l, %dt1:l, %dt2:l, %dt3:l <-
      callFeMulK(%tmp, %k2d0, %k2d1, %k2d2, %k2d3, %t1_0, %t1_1, %t1_2, %t1_3)
    %c0:l, %c1:l, %c2:l, %c3:l <-
      callFeMulK(%tmp, %dt0, %dt1, %dt2, %dt3, %t2_0, %t2_1, %t2_2, %t2_3)
    %zz0:l, %zz1:l, %zz2:l, %zz3:l <-
      callFeMulK(%tmp, %z1_0, %z1_1, %z1_2, %z1_3, %z2_0, %z2_1, %z2_2, %z2_3)
    %d0:l, %d1:l, %d2:l, %d3:l <-
      callFeAddK(%tmp, %zz0, %zz1, %zz2, %zz3, %zz0, %zz1, %zz2, %zz3)
    %e0:l, %e1:l, %e2:l, %e3:l <-
      callFeSubK(%tmp, %b0, %b1, %b2, %b3, %a0, %a1, %a2, %a3)
    %f0:l, %f1:l, %f2:l, %f3:l <-
      callFeSubK(%tmp, %d0, %d1, %d2, %d3, %c0, %c1, %c2, %c3)
    %g0:l, %g1:l, %g2:l, %g3:l <-
      callFeAddK(%tmp, %d0, %d1, %d2, %d3, %c0, %c1, %c2, %c3)
    %h0:l, %h1:l, %h2:l, %h3:l <-
      callFeAddK(%tmp, %b0, %b1, %b2, %b3, %a0, %a1, %a2, %a3)
    %x3_0:l, %x3_1:l, %x3_2:l, %x3_3:l <-
      callFeMulK(%tmp, %e0, %e1, %e2, %e3, %f0, %f1, %f2, %f3)
    %y3_0:l, %y3_1:l, %y3_2:l, %y3_3:l <-
      callFeMulK(%tmp, %g0, %g1, %g2, %g3, %h0, %h1, %h2, %h3)
    %z3_0:l, %z3_1:l, %z3_2:l, %z3_3:l <-
      callFeMulK(%tmp, %f0, %f1, %f2, %f3, %g0, %g1, %g2, %g3)
    %t3_0:l, %t3_1:l, %t3_2:l, %t3_3:l <-
      callFeMulK(%tmp, %e0, %e1, %e2, %e3, %h0, %h1, %h2, %h3)
    ⟨k x3_0 x3_1 x3_2 x3_3 y3_0 y3_1 y3_2 y3_3 z3_0 z3_1 z3_2 z3_3 t3_0 t3_1 t3_2 t3_3⟩
  }

/-- Shared RFC 8032 §5.1.4 extended doubling (`dbl-2008-hwcd`) using `tmp` (`32` B). -/
def edPointDoubleK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (tmp x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 : V i64)
    (k : V i64 → V i64 → V i64 → V i64 →
         V i64 → V i64 → V i64 → V i64 →
         V i64 → V i64 → V i64 → V i64 →
         V i64 → V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %a0:l, %a1:l, %a2:l, %a3:l = call $fe_sqr(%x0, %x1, %x2, %x3)
    %b0:l, %b1:l, %b2:l, %b3:l = call $fe_sqr(%y0, %y1, %y2, %y3)
    %zz0:l, %zz1:l, %zz2:l, %zz3:l = call $fe_sqr(%z0, %z1, %z2, %z3)
    %c0:l, %c1:l, %c2:l, %c3:l <-
      callFeAddK(%tmp, %zz0, %zz1, %zz2, %zz3, %zz0, %zz1, %zz2, %zz3)
    %h0_0:l, %h0_1:l, %h0_2:l, %h0_3:l <-
      callFeAddK(%tmp, %a0, %a1, %a2, %a3, %b0, %b1, %b2, %b3)
    %xy0:l, %xy1:l, %xy2:l, %xy3:l <-
      callFeAddK(%tmp, %x0, %x1, %x2, %x3, %y0, %y1, %y2, %y3)
    %xys0:l, %xys1:l, %xys2:l, %xys3:l = call $fe_sqr(%xy0, %xy1, %xy2, %xy3)
    %e0:l, %e1:l, %e2:l, %e3:l <-
      callFeSubK(%tmp, %xys0, %xys1, %xys2, %xys3, %h0_0, %h0_1, %h0_2, %h0_3)
    %g0:l, %g1:l, %g2:l, %g3:l <-
      callFeSubK(%tmp, %b0, %b1, %b2, %b3, %a0, %a1, %a2, %a3)
    %f0:l, %f1:l, %f2:l, %f3:l <-
      callFeSubK(%tmp, %g0, %g1, %g2, %g3, %c0, %c1, %c2, %c3)
    %z:l = copy 0
    %h0:l, %h1:l, %h2:l, %h3:l <-
      callFeSubK(%tmp, %z, %z, %z, %z, %h0_0, %h0_1, %h0_2, %h0_3)
    %rx0:l, %rx1:l, %rx2:l, %rx3:l <-
      callFeMulK(%tmp, %e0, %e1, %e2, %e3, %f0, %f1, %f2, %f3)
    %ry0:l, %ry1:l, %ry2:l, %ry3:l <-
      callFeMulK(%tmp, %g0, %g1, %g2, %g3, %h0, %h1, %h2, %h3)
    %rz0:l, %rz1:l, %rz2:l, %rz3:l <-
      callFeMulK(%tmp, %f0, %f1, %f2, %f3, %g0, %g1, %g2, %g3)
    %rt0:l, %rt1:l, %rt2:l, %rt3:l <-
      callFeMulK(%tmp, %e0, %e1, %e2, %e3, %h0, %h1, %h2, %h3)
    ⟨k rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3 rt0 rt1 rt2 rt3⟩
  }

/-- Pack extended point `(X:Y:Z:T)` into 32 canonical compressed bytes stored at `out32`. -/
def edEncodePointK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (out32 px0 px1 px2 px3 py0 py1 py2 py3 pz0 pz1 pz2 pz3 : V i64)
    (k : Expr V L rs) : Expr V L rs :=
  tqbe {
    %zi0:l, %zi1:l, %zi2:l, %zi3:l = call $fe_inv(%out32, %pz0, %pz1, %pz2, %pz3)
    %x0:l, %x1:l, %x2:l, %x3:l <-
      callFeMulK(%out32, %px0, %px1, %px2, %px3, %zi0, %zi1, %zi2, %zi3)
    %y0:l, %y1:l, %y2:l, %y3:l <-
      callFeMulK(%out32, %py0, %py1, %py2, %py3, %zi0, %zi1, %zi2, %zi3)
    %lsb:l = and %x0, 1
    %sign:l = shl %lsb, 63
    %y3s:l = or %y3, %sign
    use store4K(%out32, %y0, %y1, %y2, %y3s)
    ⟨k⟩
  }

/-- Branchless conditional subtraction of subgroup order `edL`. -/
def condSubLK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x0 x1 x2 x3 : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %d0:l, %w0:b = subb %x0, imm ⟨edL0⟩, false
    %d1:l, %w1:b = subb %x1, imm ⟨edL1⟩, %w0
    %d2:l, %w2:b = subb %x2, imm ⟨edL2⟩, %w1
    %d3:l, %w3:b = subb %x3, imm ⟨edL3⟩, %w2
    %r0:l, %r1:l, %r2:l, %r3:l <- select4K(%w3, %x0, %x1, %x2, %x3, %d0, %d1, %d2, %d3)
    ⟨k r0 r1 r2 r3⟩
  }

/-- Shift a 4-limb quantity `[w3, w4, w5, w6]` right by `252` bits into 3 limbs `w[0..2]`
(`(w3 >> 60) | (w4 << 4)`, etc.), matching `r >> 252` for `r < 2^385`. -/
def shr252To3K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (w3 w4 w5 w6 : V i64) (k : V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %h3:l = lshr %w3, 60
    %l4:l = shl %w4, 4
    %r0:l = or %h3, %l4
    %h4:l = lshr %w4, 60
    %l5:l = shl %w5, 4
    %r1:l = or %h4, %l5
    %h5:l = lshr %w5, 60
    %l6:l = shl %w6, 4
    %r2:l = or %h5, %l6
    ⟨k r0 r1 r2⟩
  }

/-- Shared branchless 2-step Barrett reduction of 512-bit `[x0..x7]` modulo `edL` into 4 limbs. -/
def edScalarReduce8K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x0 x1 x2 x3 x4 x5 x6 x7 : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %cr0:l, %cr1:l, %cr2:l, %cr3:l <- const4K(⟨edR0⟩, ⟨edR1⟩, ⟨edR2⟩, ⟨edR3⟩)
    %p0:l, %p1:l, %p2:l, %p3:l, %p4:l <- mulRow0K(%cr0, %cr1, %cr2, %cr3, %x6)
    %q1:l, %q2:l, %q3:l, %q4:l, %q5:l <-
      mulRowAccK(%cr0, %cr1, %cr2, %cr3, %x7, %p1, %p2, %p3, %p4)
    %r1_0:l, %r1_1:l, %r1_2:l, %r1_3:l, %c3:b <-
      add4K(%x0, %x1, %x2, %x3, %p0, %q1, %q2, %q3)
    %r1_4:l, %c4:b = addc %x4, %q4, %c3
    %r1_5:l, %c5:b = addc %x5, %q5, %c4
    %r1_6:l = select %c5, 1, 0
    %a0:l, %a1:l, %a2:l <- shr252To3K(%r1_3, %r1_4, %r1_5, %r1_6)
    %m0:l, %m1:l, %m2:l, %m3:l <- const4K(⟨edMu0⟩, ⟨edMu1⟩, ⟨edMu2⟩, ⟨edMu3⟩)
    %u0:l, %u1:l, %u2:l, %u3:l, %u4:l <- mulRow0K(%m0, %m1, %m2, %m3, %a0)
    %v1:l, %v2:l, %v3:l, %v4:l, %v5:l <-
      mulRowAccK(%m0, %m1, %m2, %m3, %a1, %u1, %u2, %u3, %u4)
    %w2:l, %w3:l, %w4:l, %w5:l, %w6:l <-
      mulRowAccK(%m0, %m1, %m2, %m3, %a2, %v2, %v3, %v4, %v5)
    %k0:l, %k1:l, %k2:l <- shr252To3K(%w3, %w4, %w5, %w6)
    %l0:l, %l1:l, %l2:l, %l3:l <- const4K(⟨edL0⟩, ⟨edL1⟩, ⟨edL2⟩, ⟨edL3⟩)
    %ql0:l, %t1:l, %t2:l, %t3:l, %t4:l <- mulRow0K(%l0, %l1, %l2, %l3, %k0)
    %ql1:l, %s2:l, %s3:l, %s4:l, %s5:l <-
      mulRowAccK(%l0, %l1, %l2, %l3, %k1, %t1, %t2, %t3, %t4)
    %ql2:l, %ql3:l, %_:l, %_:l, %_:l <-
      mulRowAccK(%l0, %l1, %l2, %l3, %k2, %s2, %s3, %s4, %s5)
    %d0:l, %d1:l, %d2:l, %d3:l, %_:b <-
      sub4K(%r1_0, %r1_1, %r1_2, %r1_3, %ql0, %ql1, %ql2, %ql3)
    %y0:l, %y1:l, %y2:l, %y3:l <- condSubLK(%d0, %d1, %d2, %d3)
    %z0:l, %z1:l, %z2:l, %z3:l <- condSubLK(%y0, %y1, %y2, %y3)
    ⟨k z0 z1 z2 z3⟩
  }

/-! ## 3. Edwards25519 Curve, Codec, and Scalar Functions -/

/-- `fe_pow252m3(tmp, z0..z3) -> (r0..r3)`: RFC 8032 §5.1.3 chain `z^((p25519 - 5)/8) mod p`. -/
def fePow252m3Prog : Func [i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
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
    %v21_0:l, %v21_1:l, %v21_2:l, %v21_3:l = call $fe_sqr_n(%v20_0, %v20_1, %v20_2, %v20_3, 2:l)
    %r0:l, %r1:l, %r2:l, %r3:l <-
      callFeMulK(%tmp, %v21_0, %v21_1, %v21_2, %v21_3, %z0, %z1, %z2, %z3)
    ret %r0, %r1, %r2, %r3
  }

/-- `ed25519_point_add(out128, p1_128, p2_128)`: complete unified extended point addition
(`out := p1 + p2`), safe on arbitrary input/output aliasing. -/
def ed25519PointAddProg : Func [i64, i64, i64] [] :=
  tqbe(%out:l, %p1:l, %p2:l) -> () {
    %x1_0:l, %x1_1:l, %x1_2:l, %x1_3:l, %y1_0:l, %y1_1:l, %y1_2:l, %y1_3:l,
    %z1_0:l, %z1_1:l, %z1_2:l, %z1_3:l, %t1_0:l, %t1_1:l, %t1_2:l, %t1_3:l <- load128K(%p1)
    %x2_0:l, %x2_1:l, %x2_2:l, %x2_3:l, %y2_0:l, %y2_1:l, %y2_2:l, %y2_3:l,
    %z2_0:l, %z2_1:l, %z2_2:l, %z2_3:l, %t2_0:l, %t2_1:l, %t2_2:l, %t2_3:l <- load128K(%p2)
    %rx0:l, %rx1:l, %rx2:l, %rx3:l, %ry0:l, %ry1:l, %ry2:l, %ry3:l,
    %rz0:l, %rz1:l, %rz2:l, %rz3:l, %rt0:l, %rt1:l, %rt2:l, %rt3:l <-
      edPointAddK(%out,
        %x1_0, %x1_1, %x1_2, %x1_3, %y1_0, %y1_1, %y1_2, %y1_3,
        %z1_0, %z1_1, %z1_2, %z1_3, %t1_0, %t1_1, %t1_2, %t1_3,
        %x2_0, %x2_1, %x2_2, %x2_3, %y2_0, %y2_1, %y2_2, %y2_3,
        %z2_0, %z2_1, %z2_2, %z2_3, %t2_0, %t2_1, %t2_2, %t2_3)
    use store128K(%out,
      %rx0, %rx1, %rx2, %rx3, %ry0, %ry1, %ry2, %ry3,
      %rz0, %rz1, %rz2, %rz3, %rt0, %rt1, %rt2, %rt3)
    ret
  }

/-- `ed25519_point_double(out128, p128)`: extended point doubling (`out := [2] p`), safe alias. -/
def ed25519PointDoubleProg : Func [i64, i64] [] :=
  tqbe(%out:l, %p:l) -> () {
    %x0:l, %x1:l, %x2:l, %x3:l <- load4K(%p)
    %py:l = add %p, 32
    %y0:l, %y1:l, %y2:l, %y3:l <- load4K(%py)
    %pz:l = add %p, 64
    %z0:l, %z1:l, %z2:l, %z3:l <- load4K(%pz)
    %rx0:l, %rx1:l, %rx2:l, %rx3:l, %ry0:l, %ry1:l, %ry2:l, %ry3:l,
    %rz0:l, %rz1:l, %rz2:l, %rz3:l, %rt0:l, %rt1:l, %rt2:l, %rt3:l <-
      edPointDoubleK(%out, %x0, %x1, %x2, %x3, %y0, %y1, %y2, %y3, %z0, %z1, %z2, %z3)
    use store128K(%out,
      %rx0, %rx1, %rx2, %rx3, %ry0, %ry1, %ry2, %ry3,
      %rz0, %rz1, %rz2, %rz3, %rt0, %rt1, %rt2, %rt3)
    ret
  }

/-- `ed25519_encode_point(out32, p128)`: compress extended point into 32 bytes. -/
def ed25519EncodePointProg : Func [i64, i64] [] :=
  tqbe(%out32:l, %p128:l) -> () {
    %px0:l, %px1:l, %px2:l, %px3:l <- load4K(%p128)
    %pyPtr:l = add %p128, 32
    %py0:l, %py1:l, %py2:l, %py3:l <- load4K(%pyPtr)
    %pzPtr:l = add %p128, 64
    %pz0:l, %pz1:l, %pz2:l, %pz3:l <- load4K(%pzPtr)
    use edEncodePointK(%out32, %px0, %px1, %px2, %px3, %py0, %py1, %py2, %py3,
      %pz0, %pz1, %pz2, %pz3)
    ret
  }

/-- Branchless field-arithmetic core of RFC 8032 point decompression computing candidate root
`(x0_0..x0_3, eqP, eqN)` from reduced `y` (`ys0..ys3`), given scratch pointer `out` and
constants `one` (`1,0,0,0`) and `zero` (`0,0,0,0`). -/
def edDecodeXCoreK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (out ys0 ys1 ys2 ys3 one0 one1 one2 one3 zero0 zero1 zero2 zero3 : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → V .bool → V .bool → Expr V L rs) : Expr V L rs :=
  tqbe {
    %y2_0:l, %y2_1:l, %y2_2:l, %y2_3:l = call $fe_sqr(%ys0, %ys1, %ys2, %ys3)
    %u0:l, %u1:l, %u2:l, %u3:l <-
      callFeSubK(%out, %y2_0, %y2_1, %y2_2, %y2_3, %one0, %one1, %one2, %one3)
    %kd0:l, %kd1:l, %kd2:l, %kd3:l <- const4K(⟨edD0⟩, ⟨edD1⟩, ⟨edD2⟩, ⟨edD3⟩)
    %dy2_0:l, %dy2_1:l, %dy2_2:l, %dy2_3:l <-
      callFeMulK(%out, %kd0, %kd1, %kd2, %kd3, %y2_0, %y2_1, %y2_2, %y2_3)
    %v0:l, %v1:l, %v2:l, %v3:l <-
      callFeAddK(%out, %dy2_0, %dy2_1, %dy2_2, %dy2_3, %one0, %one1, %one2, %one3)
    %v2_0:l, %v2_1:l, %v2_2:l, %v2_3:l = call $fe_sqr(%v0, %v1, %v2, %v3)
    %v3_0:l, %v3_1:l, %v3_2:l, %v3_3:l <-
      callFeMulK(%out, %v2_0, %v2_1, %v2_2, %v2_3, %v0, %v1, %v2, %v3)
    %v4_0:l, %v4_1:l, %v4_2:l, %v4_3:l = call $fe_sqr(%v2_0, %v2_1, %v2_2, %v2_3)
    %v7_0:l, %v7_1:l, %v7_2:l, %v7_3:l <-
      callFeMulK(%out, %v3_0, %v3_1, %v3_2, %v3_3, %v4_0, %v4_1, %v4_2, %v4_3)
    %uv3_0:l, %uv3_1:l, %uv3_2:l, %uv3_3:l <-
      callFeMulK(%out, %u0, %u1, %u2, %u3, %v3_0, %v3_1, %v3_2, %v3_3)
    %uv7_0:l, %uv7_1:l, %uv7_2:l, %uv7_3:l <-
      callFeMulK(%out, %u0, %u1, %u2, %u3, %v7_0, %v7_1, %v7_2, %v7_3)
    %pw0:l, %pw1:l, %pw2:l, %pw3:l = call $fe_pow252m3(%out, %uv7_0, %uv7_1, %uv7_2, %uv7_3)
    %cand0:l, %cand1:l, %cand2:l, %cand3:l <-
      callFeMulK(%out, %uv3_0, %uv3_1, %uv3_2, %uv3_3, %pw0, %pw1, %pw2, %pw3)
    %c2_0:l, %c2_1:l, %c2_2:l, %c2_3:l = call $fe_sqr(%cand0, %cand1, %cand2, %cand3)
    %vrr0:l, %vrr1:l, %vrr2:l, %vrr3:l <-
      callFeMulK(%out, %v0, %v1, %v2, %v3, %c2_0, %c2_1, %c2_2, %c2_3)
    %nu0:l, %nu1:l, %nu2:l, %nu3:l <-
      callFeSubK(%out, %zero0, %zero1, %zero2, %zero3, %u0, %u1, %u2, %u3)
    %eqP:b <- feEq4K(%vrr0, %vrr1, %vrr2, %vrr3, %u0, %u1, %u2, %u3)
    %eqN:b <- feEq4K(%vrr0, %vrr1, %vrr2, %vrr3, %nu0, %nu1, %nu2, %nu3)
    %sm0:l, %sm1:l, %sm2:l, %sm3:l <-
      const4K(⟨edSqrtM1_0⟩, ⟨edSqrtM1_1⟩, ⟨edSqrtM1_2⟩, ⟨edSqrtM1_3⟩)
    %cm0:l, %cm1:l, %cm2:l, %cm3:l <-
      callFeMulK(%out, %cand0, %cand1, %cand2, %cand3, %sm0, %sm1, %sm2, %sm3)
    %x0_0:l, %x0_1:l, %x0_2:l, %x0_3:l <-
      select4K(%eqP, %cand0, %cand1, %cand2, %cand3, %cm0, %cm1, %cm2, %cm3)
    ⟨k x0_0 x0_1 x0_2 x0_3 eqP eqN⟩
  }

/-- Branchless acceptance flag computation for `ed25519_point_decode`. -/
def decodeOkK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (w3 eqP eqN x0Z : V .bool) (signBit : V i64)
    (k : V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %yOk:l = select %w3, 1, 0
    %okP:l = select %eqP, 1, 0
    %okN:l = select %eqN, 1, 0
    %rootOk:l = or %okP, %okN
    %x0ZL:l = select %x0Z, 1, 0
    %badZ:l = and %x0ZL, %signBit
    %zOk:l = xor %badZ, 1
    %ok12:l = and %yOk, %rootOk
    %okAll:l = and %ok12, %zOk
    ⟨k okAll⟩
  }

/-- `ed25519_point_decode(out128, in32) -> i64`: 100% branchless RFC 8032 §5.1.3 compressed point
decoding returning `1` if valid (writing decoded `(X, Y, 1, T)` to `out128`) or `0` (writing
neutral point `(0, 1, 1, 0)`). -/
def ed25519PointDecodeProg : Func [i64, i64] [i64] :=
  tqbe(%out:l, %pin:l) -> l {
    %r0:l, %r1:l, %r2:l, %r3:l <- load4K(%pin)
    %signBit:l = lshr %r3, 63
    %y3m:l = and %r3, 0x7fffffffffffffff
    %d0:l, %w0:b = subb %r0, imm ⟨p0⟩, false
    %d1:l, %w1:b = subb %r1, imm ⟨p1⟩, %w0
    %d2:l, %w2:b = subb %r2, imm ⟨p2⟩, %w1
    %d3:l, %w3:b = subb %y3m, imm ⟨p3⟩, %w2
    %ys0:l, %ys1:l, %ys2:l, %ys3:l <- select4K(%w3, %r0, %r1, %r2, %y3m, %d0, %d1, %d2, %d3)
    %one0:l, %one1:l, %one2:l, %one3:l <- const4K(⟨1#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩)
    %zero0:l, %zero1:l, %zero2:l, %zero3:l <- const4K(⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩)
    %x0_0:l, %x0_1:l, %x0_2:l, %x0_3:l, %eqP:b, %eqN:b <-
      edDecodeXCoreK(%out, %ys0, %ys1, %ys2, %ys3, %one0, %one1, %one2, %one3,
        %zero0, %zero1, %zero2, %zero3)
    %x0Z:b <- feEq4K(%x0_0, %x0_1, %x0_2, %x0_3, %zero0, %zero1, %zero2, %zero3)
    %nx0:l, %nx1:l, %nx2:l, %nx3:l <-
      callFeSubK(%out, %zero0, %zero1, %zero2, %zero3, %x0_0, %x0_1, %x0_2, %x0_3)
    %lsb0:l = and %x0_0, 1
    %parDiff:b = cnel %lsb0, %signBit
    %x0:l, %x1:l, %x2:l, %x3:l <-
      select4K(%parDiff, %nx0, %nx1, %nx2, %nx3, %x0_0, %x0_1, %x0_2, %x0_3)
    %t0:l, %t1:l, %t2:l, %t3:l <-
      callFeMulK(%out, %x0, %x1, %x2, %x3, %ys0, %ys1, %ys2, %ys3)
    %okAll:l <- decodeOkK(%w3, %eqP, %eqN, %x0Z, %signBit)
    %okB:b = cnel %okAll, 0
    %fx0:l, %fx1:l, %fx2:l, %fx3:l <-
      select4K(%okB, %x0, %x1, %x2, %x3, %zero0, %zero1, %zero2, %zero3)
    %fy0:l, %fy1:l, %fy2:l, %fy3:l <-
      select4K(%okB, %ys0, %ys1, %ys2, %ys3, %one0, %one1, %one2, %one3)
    %ft0:l, %ft1:l, %ft2:l, %ft3:l <-
      select4K(%okB, %t0, %t1, %t2, %t3, %zero0, %zero1, %zero2, %zero3)
    use store128K(%out,
      %fx0, %fx1, %fx2, %fx3, %fy0, %fy1, %fy2, %fy3,
      %one0, %one1, %one2, %one3, %ft0, %ft1, %ft2, %ft3)
    ret %okAll
  }

/-- `ed25519_scalarmult(out128, scalar32, pt128)`: constant-time 256-bit MSb-first double-and-add
writing `[scalar] pt` (`128` B extended point) to `out128` (`out128` disjoint from `pt128`). -/
def ed25519ScalarmultProg : Func [i64, i64, i64] [] :=
  tqbe(%out:l, %pscalar:l, %pt:l) -> () {
    %k0:l, %k1:l, %k2:l, %k3:l <- load4K(%pscalar)
    loop @lp(%qx0:l = 0, %qx1:l = 0, %qx2:l = 0, %qx3:l = 0,
             %qy0:l = 1, %qy1:l = 0, %qy2:l = 0, %qy3:l = 0,
             %qz0:l = 1, %qz1:l = 0, %qz2:l = 0, %qz3:l = 0,
             %qt0:l = 0, %qt1:l = 0, %qt2:l = 0, %qt3:l = 0,
             %rem:l = 256)
        -> @done(%fx0:l, %fx1:l, %fx2:l, %fx3:l,
                 %fy0:l, %fy1:l, %fy2:l, %fy3:l,
                 %fz0:l, %fz1:l, %fz2:l, %fz3:l,
                 %ft0:l, %ft1:l, %ft2:l, %ft3:l) {
      %r:l = sub %rem, 1
      use store128K(%out,
        %qx0, %qx1, %qx2, %qx3, %qy0, %qy1, %qy2, %qy3,
        %qz0, %qz1, %qz2, %qz3, %qt0, %qt1, %qt2, %qt3)
      call $ed25519_point_double(%out, %out)
      %q2x0:l, %q2x1:l, %q2x2:l, %q2x3:l, %q2y0:l, %q2y1:l, %q2y2:l, %q2y3:l,
      %q2z0:l, %q2z1:l, %q2z2:l, %q2z3:l, %q2t0:l, %q2t1:l, %q2t2:l, %q2t3:l <- load128K(%out)
      call $ed25519_point_add(%out, %out, %pt)
      %qpx0:l, %qpx1:l, %qpx2:l, %qpx3:l, %qpy0:l, %qpy1:l, %qpy2:l, %qpy3:l,
      %qpz0:l, %qpz1:l, %qpz2:l, %qpz3:l, %qpt0:l, %qpt1:l, %qpt2:l, %qpt3:l <- load128K(%out)
      %bit:l <- extractBit4K(%k0, %k1, %k2, %k3, %r)
      %takeAdd:b = cnel %bit, 0
      %nx0:l, %nx1:l, %nx2:l, %nx3:l <-
        select4K(%takeAdd, %qpx0, %qpx1, %qpx2, %qpx3, %q2x0, %q2x1, %q2x2, %q2x3)
      %ny0:l, %ny1:l, %ny2:l, %ny3:l <-
        select4K(%takeAdd, %qpy0, %qpy1, %qpy2, %qpy3, %q2y0, %q2y1, %q2y2, %q2y3)
      %nz0:l, %nz1:l, %nz2:l, %nz3:l <-
        select4K(%takeAdd, %qpz0, %qpz1, %qpz2, %qpz3, %q2z0, %q2z1, %q2z2, %q2z3)
      %nt0:l, %nt1:l, %nt2:l, %nt3:l <-
        select4K(%takeAdd, %qpt0, %qpt1, %qpt2, %qpt3, %q2t0, %q2t1, %q2t2, %q2t3)
      %more:b = cnel %r, 0
      jnz %more,
        continue @lp(%nx0, %nx1, %nx2, %nx3, %ny0, %ny1, %ny2, %ny3,
                     %nz0, %nz1, %nz2, %nz3, %nt0, %nt1, %nt2, %nt3, %r),
        break @done(%nx0, %nx1, %nx2, %nx3, %ny0, %ny1, %ny2, %ny3,
                    %nz0, %nz1, %nz2, %nz3, %nt0, %nt1, %nt2, %nt3)
    }
    use store128K(%out,
      %fx0, %fx1, %fx2, %fx3, %fy0, %fy1, %fy2, %fy3,
      %fz0, %fz1, %fz2, %fz3, %ft0, %ft1, %ft2, %ft3)
    ret
  }

/-- `ed25519_scalarmult_base_raw(out32, k0..k3)`: shared fixed-base scalar multiplication +
point compression `[k] B` using only 32 bytes at `out32`. -/
def ed25519ScalarmultBaseRawProg : Func [i64, i64, i64, i64, i64] [] :=
  tqbe(%out32:l, %k0:l, %k1:l, %k2:l, %k3:l) -> () {
    loop @lp(%qx0:l = 0, %qx1:l = 0, %qx2:l = 0, %qx3:l = 0,
             %qy0:l = 1, %qy1:l = 0, %qy2:l = 0, %qy3:l = 0,
             %qz0:l = 1, %qz1:l = 0, %qz2:l = 0, %qz3:l = 0,
             %qt0:l = 0, %qt1:l = 0, %qt2:l = 0, %qt3:l = 0,
             %rem:l = 256)
        -> @done(%fx0:l, %fx1:l, %fx2:l, %fx3:l,
                 %fy0:l, %fy1:l, %fy2:l, %fy3:l,
                 %fz0:l, %fz1:l, %fz2:l, %fz3:l,
                 %_:l, %_:l, %_:l, %_:l) {
      %r:l = sub %rem, 1
      %q2x0:l, %q2x1:l, %q2x2:l, %q2x3:l, %q2y0:l, %q2y1:l, %q2y2:l, %q2y3:l,
      %q2z0:l, %q2z1:l, %q2z2:l, %q2z3:l, %q2t0:l, %q2t1:l, %q2t2:l, %q2t3:l <-
        edPointDoubleK(%out32, %qx0, %qx1, %qx2, %qx3, %qy0, %qy1, %qy2, %qy3,
          %qz0, %qz1, %qz2, %qz3)
      %bx0:l, %bx1:l, %bx2:l, %bx3:l <- const4K(⟨edBx0⟩, ⟨edBx1⟩, ⟨edBx2⟩, ⟨edBx3⟩)
      %by0:l, %by1:l, %by2:l, %by3:l <- const4K(⟨edBy0⟩, ⟨edBy1⟩, ⟨edBy2⟩, ⟨edBy3⟩)
      %bz0:l, %bz1:l, %bz2:l, %bz3:l <- const4K(⟨1#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩)
      %bt0:l, %bt1:l, %bt2:l, %bt3:l <- const4K(⟨edBt0⟩, ⟨edBt1⟩, ⟨edBt2⟩, ⟨edBt3⟩)
      %qpx0:l, %qpx1:l, %qpx2:l, %qpx3:l, %qpy0:l, %qpy1:l, %qpy2:l, %qpy3:l,
      %qpz0:l, %qpz1:l, %qpz2:l, %qpz3:l, %qpt0:l, %qpt1:l, %qpt2:l, %qpt3:l <-
        edPointAddK(%out32,
          %q2x0, %q2x1, %q2x2, %q2x3, %q2y0, %q2y1, %q2y2, %q2y3,
          %q2z0, %q2z1, %q2z2, %q2z3, %q2t0, %q2t1, %q2t2, %q2t3,
          %bx0, %bx1, %bx2, %bx3, %by0, %by1, %by2, %by3,
          %bz0, %bz1, %bz2, %bz3, %bt0, %bt1, %bt2, %bt3)
      %bit:l <- extractBit4K(%k0, %k1, %k2, %k3, %r)
      %takeAdd:b = cnel %bit, 0
      %nx0:l, %nx1:l, %nx2:l, %nx3:l <-
        select4K(%takeAdd, %qpx0, %qpx1, %qpx2, %qpx3, %q2x0, %q2x1, %q2x2, %q2x3)
      %ny0:l, %ny1:l, %ny2:l, %ny3:l <-
        select4K(%takeAdd, %qpy0, %qpy1, %qpy2, %qpy3, %q2y0, %q2y1, %q2y2, %q2y3)
      %nz0:l, %nz1:l, %nz2:l, %nz3:l <-
        select4K(%takeAdd, %qpz0, %qpz1, %qpz2, %qpz3, %q2z0, %q2z1, %q2z2, %q2z3)
      %nt0:l, %nt1:l, %nt2:l, %nt3:l <-
        select4K(%takeAdd, %qpt0, %qpt1, %qpt2, %qpt3, %q2t0, %q2t1, %q2t2, %q2t3)
      %more:b = cnel %r, 0
      jnz %more,
        continue @lp(%nx0, %nx1, %nx2, %nx3, %ny0, %ny1, %ny2, %ny3,
                     %nz0, %nz1, %nz2, %nz3, %nt0, %nt1, %nt2, %nt3, %r),
        break @done(%nx0, %nx1, %nx2, %nx3, %ny0, %ny1, %ny2, %ny3,
                    %nz0, %nz1, %nz2, %nz3, %nt0, %nt1, %nt2, %nt3)
    }
    use edEncodePointK(%out32, %fx0, %fx1, %fx2, %fx3, %fy0, %fy1, %fy2, %fy3,
      %fz0, %fz1, %fz2, %fz3)
    ret
  }

/-- `ed25519_scalarmult_base(out32, scalar32)`: encoded `[scalar] B` (`32` bytes). -/
def ed25519ScalarmultBaseProg : Func [i64, i64] [] :=
  tqbe(%out32:l, %pscalar:l) -> () {
    %k0:l, %k1:l, %k2:l, %k3:l <- load4K(%pscalar)
    call $ed25519_scalarmult_base_raw(%out32, %k0, %k1, %k2, %k3)
    ret
  }

/-- `ed25519_derive_pubkey(out32, h32)`: RFC 8032 §5.1.5 pubkey derivation from clamped `h32`. -/
def ed25519DerivePubkeyProg : Func [i64, i64] [] :=
  tqbe(%out32:l, %ph:l) -> () {
    %s0:l, %s1:l, %s2:l, %s3:l <- load4K(%ph)
    %k0:l, %k1:l, %k2:l, %k3:l <- clampScalar4K(%s0, %s1, %s2, %s3)
    call $ed25519_scalarmult_base_raw(%out32, %k0, %k1, %k2, %k3)
    ret
  }

/-- `ed25519_scalar_reduce(out32, in64)`: branchless 64-byte scalar reduction `mod edL`. -/
def ed25519ScalarReduceProg : Func [i64, i64] [] :=
  tqbe(%out32:l, %pin64:l) -> () {
    %x0:l, %x1:l, %x2:l, %x3:l <- load4K(%pin64)
    %phi:l = add %pin64, 32
    %x4:l, %x5:l, %x6:l, %x7:l <- load4K(%phi)
    %r0:l, %r1:l, %r2:l, %r3:l <- edScalarReduce8K(%x0, %x1, %x2, %x3, %x4, %x5, %x6, %x7)
    use store4K(%out32, %r0, %r1, %r2, %r3)
    ret
  }

/-- `ed25519_scalar_muladd(out32, a32, b32, c32)`: branchless `(a * b + c) mod edL`. -/
def ed25519ScalarMuladdProg : Func [i64, i64, i64, i64] [] :=
  tqbe(%out32:l, %pa:l, %pb:l, %pc:l) -> () {
    %a0:l, %a1:l, %a2:l, %a3:l <- load4K(%pa)
    %b0:l, %b1:l, %b2:l, %b3:l <- load4K(%pb)
    %c0:l, %c1:l, %c2:l, %c3:l <- load4K(%pc)
    %p0:l, %p1:l, %p2:l, %p3:l, %p4:l, %p5:l, %p6:l, %p7:l <-
      mul4x4RegK(%a0, %a1, %a2, %a3, %b0, %b1, %b2, %b3)
    %s0:l, %s1:l, %s2:l, %s3:l, %cw3:b <- add4K(%p0, %p1, %p2, %p3, %c0, %c1, %c2, %c3)
    %s4:l, %cw4:b = addc %p4, 0, %cw3
    %s5:l, %cw5:b = addc %p5, 0, %cw4
    %s6:l, %cw6:b = addc %p6, 0, %cw5
    %s7:l, %_:b   = addc %p7, 0, %cw6
    %r0:l, %r1:l, %r2:l, %r3:l <- edScalarReduce8K(%s0, %s1, %s2, %s3, %s4, %s5, %s6, %s7)
    use store4K(%out32, %r0, %r1, %r2, %r3)
    ret
  }

/-! ## 4. 6-Argument Length-Checked Byte-Buffer Entry Points (`Spec6At` / `Verified6`) -/

/-- Helper building a uniform 6-arg length-checked wrapper `(p0, l0, p1, l1, pout, lout) -> rc`. -/
def wrap2BufCheckK (req0 reqOut : Nat) (callee : Sym) : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%p0:l, %l0:l, %_:l, %_:l, %pout:l, %lout:l) -> l {
    %ok0:b = ceql %l0, imm ⟨BitVec.ofNat 64 req0⟩
    jnz %ok0, {
      %oko:b = ceql %lout, imm ⟨BitVec.ofNat 64 reqOut⟩
      jnz %oko, {
        ⟨.call (as := [i64, i64]) (bs := []) callee (Arg.var pout, Arg.var p0, ()) fun () =>
          Expr.ret (Arg.imm 1#64, ())⟩
      }, { ret 0 }
    }, { ret 0 }
  }

/-- Helper building a uniform 6-arg length-checked wrapper with `2` input buffers. -/
def wrap3BufCheckK (req0 req1 reqOut : Nat) (callee : Sym) :
    Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%p0:l, %l0:l, %p1:l, %l1:l, %pout:l, %lout:l) -> l {
    %ok0:b = ceql %l0, imm ⟨BitVec.ofNat 64 req0⟩
    jnz %ok0, {
      %ok1:b = ceql %l1, imm ⟨BitVec.ofNat 64 req1⟩
      jnz %ok1, {
        %oko:b = ceql %lout, imm ⟨BitVec.ofNat 64 reqOut⟩
        jnz %oko, {
          ⟨.call (as := [i64, i64, i64]) (bs := []) callee
            (Arg.var pout, Arg.var p0, Arg.var p1, ()) fun () =>
            Expr.ret (Arg.imm 1#64, ())⟩
        }, { ret 0 }
      }, { ret 0 }
    }, { ret 0 }
  }

def ed25519ScalarmultBaseBytesProg : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  wrap2BufCheckK 32 32 "ed25519_scalarmult_base"

def ed25519DerivePubkeyBytesProg : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  wrap2BufCheckK 32 32 "ed25519_derive_pubkey"

def ed25519PointDoubleBytesProg : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  wrap2BufCheckK 128 128 "ed25519_point_double"

def ed25519EncodePointBytesProg : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  wrap2BufCheckK 128 32 "ed25519_encode_point"

def ed25519ScalarReduceBytesProg : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  wrap2BufCheckK 64 32 "ed25519_scalar_reduce"

def ed25519PointAddBytesProg : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  wrap3BufCheckK 128 128 128 "ed25519_point_add"

def ed25519ScalarmultBytesProg : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  wrap3BufCheckK 32 128 128 "ed25519_scalarmult"

def ed25519PointDecodeBytesProg : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%pin:l, %lin:l, %_:l, %_:l, %pout:l, %lout:l) -> l {
    %ok0:b = ceql %lin, 32
    jnz %ok0, {
      %oko:b = ceql %lout, 128
      jnz %oko, {
        %rc:l = call $ed25519_point_decode(%pout, %pin)
        ret %rc
      }, { ret 0 }
    }, { ret 0 }
  }

def ed25519ScalarMuladdBytesProg : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%pa:l, %la:l, %pbc:l, %lbc:l, %pout:l, %lout:l) -> l {
    %ok0:b = ceql %la, 32
    jnz %ok0, {
      %ok1:b = ceql %lbc, 64
      jnz %ok1, {
        %oko:b = ceql %lout, 32
        jnz %oko, {
          %pc:l = add %pbc, 32
          call $ed25519_scalar_muladd(%pout, %pa, %pbc, %pc)
          ret 1
        }, { ret 0 }
      }, { ret 0 }
    }, { ret 0 }
  }

/-! ## 5. Named `Fn`s and Topological `Module` Packaging -/

def fePow252m3Fn : Fn :=
  ⟨"fe_pow252m3", [i64, i64, i64, i64, i64], [i64, i64, i64, i64], fePow252m3Prog⟩

def ed25519PointAddFn : Fn :=
  ⟨"ed25519_point_add", [i64, i64, i64], [], ed25519PointAddProg⟩

def ed25519PointDoubleFn : Fn :=
  ⟨"ed25519_point_double", [i64, i64], [], ed25519PointDoubleProg⟩

def ed25519EncodePointFn : Fn :=
  ⟨"ed25519_encode_point", [i64, i64], [], ed25519EncodePointProg⟩

def ed25519PointDecodeFn : Fn :=
  ⟨"ed25519_point_decode", [i64, i64], [i64], ed25519PointDecodeProg⟩

def ed25519ScalarmultFn : Fn :=
  ⟨"ed25519_scalarmult", [i64, i64, i64], [], ed25519ScalarmultProg⟩

def ed25519ScalarmultBaseRawFn : Fn :=
  ⟨"ed25519_scalarmult_base_raw", [i64, i64, i64, i64, i64], [], ed25519ScalarmultBaseRawProg⟩

def ed25519ScalarmultBaseFn : Fn :=
  ⟨"ed25519_scalarmult_base", [i64, i64], [], ed25519ScalarmultBaseProg⟩

def ed25519DerivePubkeyFn : Fn :=
  ⟨"ed25519_derive_pubkey", [i64, i64], [], ed25519DerivePubkeyProg⟩

def ed25519ScalarReduceFn : Fn :=
  ⟨"ed25519_scalar_reduce", [i64, i64], [], ed25519ScalarReduceProg⟩

def ed25519ScalarMuladdFn : Fn :=
  ⟨"ed25519_scalar_muladd", [i64, i64, i64, i64], [], ed25519ScalarMuladdProg⟩

def ed25519ScalarmultBaseBytesFn : Fn :=
  ⟨"ed25519_scalarmult_base_bytes", [i64, i64, i64, i64, i64, i64], [i64],
    ed25519ScalarmultBaseBytesProg⟩

def ed25519DerivePubkeyBytesFn : Fn :=
  ⟨"ed25519_derive_pubkey_bytes", [i64, i64, i64, i64, i64, i64], [i64],
    ed25519DerivePubkeyBytesProg⟩

def ed25519PointDoubleBytesFn : Fn :=
  ⟨"ed25519_point_double_bytes", [i64, i64, i64, i64, i64, i64], [i64],
    ed25519PointDoubleBytesProg⟩

def ed25519EncodePointBytesFn : Fn :=
  ⟨"ed25519_encode_point_bytes", [i64, i64, i64, i64, i64, i64], [i64],
    ed25519EncodePointBytesProg⟩

def ed25519ScalarReduceBytesFn : Fn :=
  ⟨"ed25519_scalar_reduce_bytes", [i64, i64, i64, i64, i64, i64], [i64],
    ed25519ScalarReduceBytesProg⟩

def ed25519PointAddBytesFn : Fn :=
  ⟨"ed25519_point_add_bytes", [i64, i64, i64, i64, i64, i64], [i64],
    ed25519PointAddBytesProg⟩

def ed25519ScalarmultBytesFn : Fn :=
  ⟨"ed25519_scalarmult_bytes", [i64, i64, i64, i64, i64, i64], [i64],
    ed25519ScalarmultBytesProg⟩

def ed25519PointDecodeBytesFn : Fn :=
  ⟨"ed25519_point_decode_bytes", [i64, i64, i64, i64, i64, i64], [i64],
    ed25519PointDecodeBytesProg⟩

def ed25519ScalarMuladdBytesFn : Fn :=
  ⟨"ed25519_scalar_muladd_bytes", [i64, i64, i64, i64, i64, i64], [i64],
    ed25519ScalarMuladdBytesProg⟩

/-- Complete 27-function acyclic Ed25519 module built on reused `X25519` field primitives in strict
topological callee-first order (`0` external calls). -/
def ed25519Mod : Module :=
  ⟨[feReduce5Fn, feSqrFn, feSqrNFn, feMulPtFn, feAddPtFn, feSubPtFn, feInvFn,
    fePow252m3Fn, ed25519PointAddFn, ed25519PointDoubleFn, ed25519EncodePointFn,
    ed25519PointDecodeFn, ed25519ScalarmultFn, ed25519ScalarmultBaseRawFn,
    ed25519ScalarmultBaseFn, ed25519DerivePubkeyFn, ed25519ScalarReduceFn,
    ed25519ScalarMuladdFn,
    ed25519ScalarmultBaseBytesFn, ed25519DerivePubkeyBytesFn, ed25519PointDoubleBytesFn,
    ed25519EncodePointBytesFn, ed25519ScalarReduceBytesFn, ed25519PointAddBytesFn,
    ed25519ScalarmultBytesFn, ed25519PointDecodeBytesFn, ed25519ScalarMuladdBytesFn],
   [], [], []⟩

end LeanQbe.T.Examples.Crypto.Ed25519
