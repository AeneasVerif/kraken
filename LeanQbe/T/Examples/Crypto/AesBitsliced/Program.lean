/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Crypto.AesBitsliced.Spec

/-!
# 100% Constant-Time Table-Free 4-Block Bitsliced AES-128 / AES-256 & GHASH (`AesBitsliced.Program`)

Pure 64-bit scalar (`i64`) PHOAS QBE IR implementation (`0` lookup tables, `0` secret-dependent
branches, `0` secret-dependent memory addresses, `100%` DOIT-safe opcodes):

1. **SWAR 4-Block Orthogonalization (`interleaveInK`, `ortho8K`, `interleaveOutK`)**:
   transposes four 16-byte AES blocks (`64` B) into eight 64-bit bit-planes `q0..q7` placing bit
   `k` (`0..7`) of cell $S_B[r, c]$ at bit index $16r + 4c + B$.
2. **Boyar-Peralta 115-Gate S-Box (`bpSboxK` / `$aes_sbox_bs`)**:
   evaluates 64 parallel $\text{GF}(2^8)$ S-boxes simultaneously in 115 register-only `xor`/`and`/
   `not` operations.
3. **Bitsliced `ShiftRows` (`shiftRowsK`) & `MixColumns` (`mixColumnsK`)**:
   cyclic nibble shifts within 16-bit row lanes and 64-bit `rotr` by `16, 32, 48` bits across rows.
4. **Table-Free Key Expansion (`$aes_sub_word_ct`, `$aes128_expand_key`, `$aes256_expand_key`)**:
   expands 128-bit and 256-bit keys using the bitsliced S-box in registers and immediate `Rcon`
   constants (`0` memory lookup tables).
5. **Register-Resident 4-Block Encryption (`$aes128_encrypt_4blocks`, `$aes256_encrypt_4blocks`)**
   & **Branch-Free Constant-Time $\text{GF}(2^{128})$ GHASH (`$ghash_blocks`)**, plus `NativeProc`
   byte-arena entry points (`$aes128_bs4_entry`, `$aes256_bs4_entry`, `$ghash_entry`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Crypto.AesBitsliced

open LeanQbe.T

/-! ## 1. Pure 64-Bit Bitsliced Word Combinators -/

/-- Eight 64-bit bit-planes `q0..q7` (`q0` = LSB bit 0, `q7` = MSB bit 7) holding 64 parallel AES
bytes across 4 blocks at bit index $16r + 4c + B$. -/
structure BsWords where
  q0 : BitVec 64
  q1 : BitVec 64
  q2 : BitVec 64
  q3 : BitVec 64
  q4 : BitVec 64
  q5 : BitVec 64
  q6 : BitVec 64
  q7 : BitVec 64
  deriving DecidableEq, Repr, Inhabited

namespace BsWords

/-- Convert `BsWords` to an 8-element `List (BitVec 64)` for `array64` predicates. -/
def toList (q : BsWords) : List (BitVec 64) :=
  [q.q0, q.q1, q.q2, q.q3, q.q4, q.q5, q.q6, q.q7]

/-- Pointwise bitwise XOR (`AddRoundKey`) of two `BsWords` states. -/
def xor (a b : BsWords) : BsWords :=
  ⟨a.q0 ^^^ b.q0, a.q1 ^^^ b.q1, a.q2 ^^^ b.q2, a.q3 ^^^ b.q3,
   a.q4 ^^^ b.q4, a.q5 ^^^ b.q5, a.q6 ^^^ b.q6, a.q7 ^^^ b.q7⟩

/-- Access bit-plane `k : Fin 8`. -/
def plane (q : BsWords) : Fin 8 → BitVec 64
  | ⟨0, _⟩ => q.q0 | ⟨1, _⟩ => q.q1 | ⟨2, _⟩ => q.q2 | ⟨3, _⟩ => q.q3
  | ⟨4, _⟩ => q.q4 | ⟨5, _⟩ => q.q5 | ⟨6, _⟩ => q.q6 | ⟨7, _⟩ => q.q7
  | ⟨_ + 8, h⟩ => absurd h (by omega)

end BsWords

/-- Spread the low 4 bytes `[b0, b1, b2, b3]` of `x` into even byte lanes
`[b0, 0, b1, 0, b2, 0, b3, 0]`. -/
def spread32Word (x : BitVec 64) : BitVec 64 :=
  let x0 := x &&& 0x00000000ffffffff#64
  let x1 := (x0 ||| (x0 <<< 16)) &&& 0x0000ffff0000ffff#64
  (x1 ||| (x1 <<< 8)) &&& 0x00ff00ff00ff00ff#64

/-- Compact even byte lanes `[b0, _, b1, _, b2, _, b3, _]` into the low 32 bits
`[b0, b1, b2, b3]`. -/
def compact32Word (x : BitVec 64) : BitVec 64 :=
  let x0 := x &&& 0x00ff00ff00ff00ff#64
  let x1 := (x0 ||| (x0 >>> 8)) &&& 0x0000ffff0000ffff#64
  (x1 ||| (x1 >>> 16)) &&& 0x00000000ffffffff#64

/-- Interleave the 4 columns `(col0, col1, col2, col3)` of a 16-byte block `(lo, hi)` into
even-column word `[c0_r0, c2_r0, ..., c0_r3, c2_r3]` and odd-column word `[c1_r0, c3_r0, ...]`. -/
def interleaveInWords (lo hi : BitVec 64) : BitVec 64 × BitVec 64 :=
  let c0 := spread32Word lo
  let c1 := spread32Word (lo >>> 32)
  let c2 := spread32Word hi
  let c3 := spread32Word (hi >>> 32)
  (c0 ||| (c2 <<< 8), c1 ||| (c3 <<< 8))

/-- Inverse of `interleaveInWords`: recover `(lo, hi)` from `(ev, od)`. -/
def interleaveOutWords (ev od : BitVec 64) : BitVec 64 × BitVec 64 :=
  let c0 := compact32Word ev
  let c2 := compact32Word (ev >>> 8)
  let c1 := compact32Word od
  let c3 := compact32Word (od >>> 8)
  (c0 ||| (c1 <<< 32), c2 ||| (c3 <<< 32))

/-- Single SWAR butterfly transpose step swapping `(a bit i+d)` with `(b bit i)` under `mask`. -/
def orthoPair (d : Nat) (mask a b : BitVec 64) : BitVec 64 × BitVec 64 :=
  let t := ((a >>> d) ^^^ b) &&& mask
  let b' := b ^^^ t
  let a' := a ^^^ (t <<< d)
  (a', b')

/-- 3-stage $8 \times 8$ SWAR bit-matrix orthogonalization involution within each byte lane. -/
def ortho8Words (w : BsWords) : BsWords :=
  let m1 : BitVec 64 := 0x5555555555555555#64
  let m2 : BitVec 64 := 0x3333333333333333#64
  let m4 : BitVec 64 := 0x0f0f0f0f0f0f0f0f#64
  let (a0, a1) := orthoPair 1 m1 w.q0 w.q1
  let (a2, a3) := orthoPair 1 m1 w.q2 w.q3
  let (a4, a5) := orthoPair 1 m1 w.q4 w.q5
  let (a6, a7) := orthoPair 1 m1 w.q6 w.q7
  let (b0, b2) := orthoPair 2 m2 a0 a2
  let (b1, b3) := orthoPair 2 m2 a1 a3
  let (b4, b6) := orthoPair 2 m2 a4 a6
  let (b5, b7) := orthoPair 2 m2 a5 a7
  let (c0, c4) := orthoPair 4 m4 b0 b4
  let (c1, c5) := orthoPair 4 m4 b1 b5
  let (c2, c6) := orthoPair 4 m4 b2 b6
  let (c3, c7) := orthoPair 4 m4 b3 b7
  ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩

/-- Pack 4 parallel 16-byte blocks (given as 8 `u64` LE words) into bitsliced `BsWords`. -/
def pack4Words (b0Lo b0Hi b1Lo b1Hi b2Lo b2Hi b3Lo b3Hi : BitVec 64) : BsWords :=
  let (e0, o0) := interleaveInWords b0Lo b0Hi
  let (e1, o1) := interleaveInWords b1Lo b1Hi
  let (e2, o2) := interleaveInWords b2Lo b2Hi
  let (e3, o3) := interleaveInWords b3Lo b3Hi
  ortho8Words ⟨e0, e1, e2, e3, o0, o1, o2, o3⟩

/-- Unpack bitsliced `BsWords` back to 8 `u64` LE words representing 4 parallel 16-byte blocks. -/
def unpack4Words (q : BsWords) : List (BitVec 64) :=
  let w := ortho8Words q
  let (lo0, hi0) := interleaveOutWords w.q0 w.q4
  let (lo1, hi1) := interleaveOutWords w.q1 w.q5
  let (lo2, hi2) := interleaveOutWords w.q2 w.q6
  let (lo3, hi3) := interleaveOutWords w.q3 w.q7
  [lo0, hi0, lo1, hi1, lo2, hi2, lo3, hi3]

/-- Replicate a single 16-byte round key `(w01, w23)` across all 4 parallel bitslice block lanes. -/
def packRkWords (w01 w23 : BitVec 64) : BsWords :=
  let (ev, od) := interleaveInWords w01 w23
  ortho8Words ⟨ev, ev, ev, ev, od, od, od, od⟩

/-- Boyar-Peralta 115-gate bitsliced AES forward S-box over 64 parallel lanes (`BsWords`). -/
def bpSboxWords (q : BsWords) : BsWords :=
  let u7 := q.q0; let u6 := q.q1; let u5 := q.q2; let u4 := q.q3
  let u3 := q.q4; let u2 := q.q5; let u1 := q.q6; let u0 := q.q7
  let y14 := u3 ^^^ u5
  let y13 := u0 ^^^ u6
  let y9  := u0 ^^^ u3
  let y8  := u0 ^^^ u5
  let t0  := u1 ^^^ u2
  let y1  := t0 ^^^ u7
  let y4  := y1 ^^^ u3
  let y12 := y13 ^^^ y14
  let y2  := y1 ^^^ u0
  let y5  := y1 ^^^ u6
  let y3  := y5 ^^^ y8
  let t1  := u4 ^^^ y12
  let y15 := t1 ^^^ u5
  let y20 := t1 ^^^ u1
  let y6  := y15 ^^^ u7
  let y10 := y15 ^^^ t0
  let y11 := y20 ^^^ y9
  let y7  := u7 ^^^ y11
  let y17 := y10 ^^^ y11
  let y19 := y10 ^^^ y8
  let y16 := t0 ^^^ y11
  let y21 := y13 ^^^ y16
  let y18 := u0 ^^^ y16
  let t2  := y12 &&& y15
  let t3  := y3 &&& y6
  let t4  := t3 ^^^ t2
  let t5  := y4 &&& u7
  let t6  := t5 ^^^ t2
  let t7  := y13 &&& y16
  let t8  := y5 &&& y1
  let t9  := t8 ^^^ t7
  let t10 := y2 &&& y7
  let t11 := t10 ^^^ t7
  let t12 := y9 &&& y11
  let t13 := y14 &&& y17
  let t14 := t13 ^^^ t12
  let t15 := y8 &&& y10
  let t16 := t15 ^^^ t12
  let t17 := t4 ^^^ t14
  let t18 := t6 ^^^ t16
  let t19 := t9 ^^^ t14
  let t20 := t11 ^^^ t16
  let t21 := t17 ^^^ y20
  let t22 := t18 ^^^ y19
  let t23 := t19 ^^^ y21
  let t24 := t20 ^^^ y18
  let t25 := t21 ^^^ t22
  let t26 := t21 &&& t23
  let t27 := t24 ^^^ t26
  let t28 := t25 &&& t27
  let t29 := t28 ^^^ t22
  let t30 := t23 ^^^ t24
  let t31 := t22 ^^^ t26
  let t32 := t31 &&& t30
  let t33 := t32 ^^^ t24
  let t34 := t23 ^^^ t33
  let t35 := t27 ^^^ t33
  let t36 := t24 &&& t35
  let t37 := t36 ^^^ t34
  let t38 := t27 ^^^ t36
  let t39 := t29 &&& t38
  let t40 := t25 ^^^ t39
  let t41 := t40 ^^^ t37
  let t42 := t29 ^^^ t33
  let t43 := t29 ^^^ t40
  let t44 := t33 ^^^ t37
  let t45 := t42 ^^^ t41
  let z0  := t44 &&& y15
  let z1  := t37 &&& y6
  let z2  := t33 &&& u7
  let z3  := t43 &&& y16
  let z4  := t40 &&& y1
  let z5  := t29 &&& y7
  let z6  := t42 &&& y11
  let z7  := t45 &&& y17
  let z8  := t41 &&& y10
  let z9  := t44 &&& y12
  let z10 := t37 &&& y3
  let z11 := t33 &&& y4
  let z12 := t43 &&& y13
  let z13 := t40 &&& y5
  let z14 := t29 &&& y2
  let z15 := t42 &&& y9
  let z16 := t45 &&& y14
  let z17 := t41 &&& y8
  let t46 := z15 ^^^ z16
  let t47 := z10 ^^^ z11
  let t48 := z5 ^^^ z13
  let t49 := z9 ^^^ z10
  let t50 := z2 ^^^ z12
  let t51 := z2 ^^^ z5
  let t52 := z7 ^^^ z8
  let t53 := z0 ^^^ z3
  let t54 := z6 ^^^ z7
  let t55 := z16 ^^^ z17
  let t56 := z12 ^^^ t48
  let t57 := t50 ^^^ t53
  let t58 := z4 ^^^ t46
  let t59 := z3 ^^^ t54
  let t60 := t46 ^^^ t57
  let t61 := z14 ^^^ t57
  let t62 := t52 ^^^ t58
  let t63 := t49 ^^^ t58
  let t64 := z4 ^^^ t59
  let t65 := t61 ^^^ t62
  let t66 := z1 ^^^ t63
  let s0  := t59 ^^^ t63
  let s6  := ~~~(t56 ^^^ t62)
  let s7  := ~~~(t48 ^^^ t60)
  let t67 := t64 ^^^ t65
  let s3  := t53 ^^^ t66
  let s4  := t51 ^^^ t66
  let s5  := t47 ^^^ t65
  let s1  := ~~~(t64 ^^^ s3)
  let s2  := ~~~(t55 ^^^ t67)
  ⟨s7, s6, s5, s4, s3, s2, s1, s0⟩

/-- Bitsliced `ShiftRows` on a single 64-bit bit-plane word (4 × 16-bit row lanes). -/
def shiftRowsWord (x : BitVec 64) : BitVec 64 :=
  let r0 := x &&& 0x000000000000ffff#64
  let r1 := ((x &&& 0x00000000fff00000#64) >>> 4) ||| ((x &&& 0x00000000000f0000#64) <<< 12)
  let r2 := ((x &&& 0x0000ff0000000000#64) >>> 8) ||| ((x &&& 0x000000ff00000000#64) <<< 8)
  let r3 := ((x &&& 0xf000000000000000#64) >>> 12) ||| ((x &&& 0x0fff000000000000#64) <<< 4)
  r0 ||| r1 ||| r2 ||| r3

/-- Bitsliced `ShiftRows` across all 8 bit-planes. -/
def shiftRowsWords (q : BsWords) : BsWords :=
  ⟨shiftRowsWord q.q0, shiftRowsWord q.q1, shiftRowsWord q.q2, shiftRowsWord q.q3,
   shiftRowsWord q.q4, shiftRowsWord q.q5, shiftRowsWord q.q6, shiftRowsWord q.q7⟩

/-- Bitsliced `MixColumns` across all 4 blocks (16 columns = 64 bytes) via 16-bit 64-bit rotates. -/
def mixColumnsWords (q : BsWords) : BsWords :=
  let r10 := q.q0.rotateRight 16; let r20 := q.q0.rotateRight 32; let r30 := q.q0.rotateRight 48
  let r11 := q.q1.rotateRight 16; let r21 := q.q1.rotateRight 32; let r31 := q.q1.rotateRight 48
  let r12 := q.q2.rotateRight 16; let r22 := q.q2.rotateRight 32; let r32 := q.q2.rotateRight 48
  let r13 := q.q3.rotateRight 16; let r23 := q.q3.rotateRight 32; let r33 := q.q3.rotateRight 48
  let r14 := q.q4.rotateRight 16; let r24 := q.q4.rotateRight 32; let r34 := q.q4.rotateRight 48
  let r15 := q.q5.rotateRight 16; let r25 := q.q5.rotateRight 32; let r35 := q.q5.rotateRight 48
  let r16 := q.q6.rotateRight 16; let r26 := q.q6.rotateRight 32; let r36 := q.q6.rotateRight 48
  let r17 := q.q7.rotateRight 16; let r27 := q.q7.rotateRight 32; let r37 := q.q7.rotateRight 48
  let d0 := q.q0 ^^^ r10; let d1 := q.q1 ^^^ r11; let d2 := q.q2 ^^^ r12; let d3 := q.q3 ^^^ r13
  let d4 := q.q4 ^^^ r14; let d5 := q.q5 ^^^ r15; let d6 := q.q6 ^^^ r16; let d7 := q.q7 ^^^ r17
  let x0 := d7
  let x1 := d0 ^^^ d7
  let x2 := d1
  let x3 := d2 ^^^ d7
  let x4 := d3 ^^^ d7
  let x5 := d4
  let x6 := d5
  let x7 := d6
  ⟨x0 ^^^ r10 ^^^ r20 ^^^ r30,
   x1 ^^^ r11 ^^^ r21 ^^^ r31,
   x2 ^^^ r12 ^^^ r22 ^^^ r32,
   x3 ^^^ r13 ^^^ r23 ^^^ r33,
   x4 ^^^ r14 ^^^ r24 ^^^ r34,
   x5 ^^^ r15 ^^^ r25 ^^^ r35,
   x6 ^^^ r16 ^^^ r26 ^^^ r36,
   x7 ^^^ r17 ^^^ r27 ^^^ r37⟩

/-- Full non-final bitsliced round
(`bpSboxWords` -> `shiftRowsWords` -> `mixColumnsWords` -> XOR). -/
def aesBsFullRoundWords (q rk : BsWords) : BsWords :=
  (mixColumnsWords (shiftRowsWords (bpSboxWords q))).xor rk

/-- Final bitsliced round (`bpSboxWords` -> `shiftRowsWords` -> XOR). -/
def aesBsFinalRoundWords (q rk : BsWords) : BsWords :=
  (shiftRowsWords (bpSboxWords q)).xor rk

/-- Table-free constant-time `SubWord` on the low 32 bits of `w` via bitsliced `bpSboxWords`. -/
def subWordCtWord (w : BitVec 64) : BitVec 64 :=
  let (ev, od) := interleaveInWords (w &&& 0x00000000ffffffff#64) 0#64
  let q := ortho8Words ⟨ev, 0#64, 0#64, 0#64, od, 0#64, 0#64, 0#64⟩
  let s := ortho8Words (bpSboxWords q)
  let (lo, _) := interleaveOutWords s.q0 s.q4
  lo &&& 0x00000000ffffffff#64

/-- `RotWord` on the low 32 bits of a 64-bit word. -/
def rotWord64 (w : BitVec 64) : BitVec 64 :=
  let w0 := w &&& 0x00000000ffffffff#64
  ((w0 >>> 8) ||| (w0 <<< 24)) &&& 0x00000000ffffffff#64

/-- Pack two 32-bit key words `(w0, w1)` (stored in low 32 bits) into one LE `u64`. -/
def pack2U32Word (w0 w1 : BitVec 64) : BitVec 64 :=
  (w0 &&& 0x00000000ffffffff#64) ||| ((w1 &&& 0x00000000ffffffff#64) <<< 32)

/-- Branchless 64-bit word step of NIST SP 800-38D $\text{GF}(2^{128})$ multiplication. -/
def gf128StepWords (xh xl vh vl zh zl : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let xmsk := -(xh >>> 63)
  let zh1 := zh ^^^ (vh &&& xmsk)
  let zl1 := zl ^^^ (vl &&& xmsk)
  let xh1 := (xh <<< 1) ||| (xl >>> 63)
  let xl1 := xl <<< 1
  let rmsk := (-(vl &&& 1#64)) &&& 0xe100000000000000#64
  let vl1 := (vl >>> 1) ||| (vh <<< 63)
  let vh1 := (vh >>> 1) ^^^ rmsk
  (xh1, xl1, vh1, vl1, zh1, zl1)

/-! ## 2. Constant-Time PHOAS `K`-Combinators -/

/-- PHOAS combinator for `spread32Word`. -/
def spread32K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x : V i64) (k : V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %x0:l = and %x, 0x00000000ffffffff
    %s16:l = shl %x0, 16
    %o16:l = or %x0, %s16
    %x1:l = and %o16, 0x0000ffff0000ffff
    %s8:l = shl %x1, 8
    %o8:l = or %x1, %s8
    %res:l = and %o8, 0x00ff00ff00ff00ff
    ⟨k res⟩
  }

/-- PHOAS combinator for `compact32Word`. -/
def compact32K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x : V i64) (k : V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %x0:l = and %x, 0x00ff00ff00ff00ff
    %s8:l = lshr %x0, 8
    %o8:l = or %x0, %s8
    %x1:l = and %o8, 0x0000ffff0000ffff
    %s16:l = lshr %x1, 16
    %o16:l = or %x1, %s16
    %res:l = and %o16, 0x00000000ffffffff
    ⟨k res⟩
  }

/-- PHOAS combinator for `interleaveInWords`. -/
def interleaveInK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (lo hi : V i64) (k : V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %c0:l <- spread32K(%lo)
    %lo_hi:l = lshr %lo, 32
    %c1:l <- spread32K(%lo_hi)
    %c2:l <- spread32K(%hi)
    %hi_hi:l = lshr %hi, 32
    %c3:l <- spread32K(%hi_hi)
    %c2s:l = shl %c2, 8
    %ev:l = or %c0, %c2s
    %c3s:l = shl %c3, 8
    %od:l = or %c1, %c3s
    ⟨k ev od⟩
  }

/-- PHOAS combinator for `interleaveOutWords`. -/
def interleaveOutK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (ev od : V i64) (k : V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %c0:l <- compact32K(%ev)
    %ev8:l = lshr %ev, 8
    %c2:l <- compact32K(%ev8)
    %c1:l <- compact32K(%od)
    %od8:l = lshr %od, 8
    %c3:l <- compact32K(%od8)
    %c1s:l = shl %c1, 32
    %lo:l = or %c0, %c1s
    %c3s:l = shl %c3, 32
    %hi:l = or %c2, %c3s
    ⟨k lo hi⟩
  }

/-- PHOAS combinator for `orthoPair`. -/
def orthoPairK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (d : BitVec 64) (mask : BitVec 64) (a b : V i64)
    (k : V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %as_:l = lshr %a, imm ⟨d⟩
    %xr:l = xor %as_, %b
    %t:l = and %xr, imm ⟨mask⟩
    %b1:l = xor %b, %t
    %ts:l = shl %t, imm ⟨d⟩
    %a1:l = xor %a, %ts
    ⟨k a1 b1⟩
  }

/-- PHOAS combinator for 3-stage $8 \times 8$ SWAR `ortho8Words`. -/
def ortho8K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (w0 w1 w2 w3 w4 w5 w6 w7 : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → Expr V L rs) :
    Expr V L rs :=
  let m1 : BitVec 64 := 0x5555555555555555#64
  let m2 : BitVec 64 := 0x3333333333333333#64
  let m4 : BitVec 64 := 0x0f0f0f0f0f0f0f0f#64
  orthoPairK 1#64 m1 w0 w1 fun a0 a1 =>
  orthoPairK 1#64 m1 w2 w3 fun a2 a3 =>
  orthoPairK 1#64 m1 w4 w5 fun a4 a5 =>
  orthoPairK 1#64 m1 w6 w7 fun a6 a7 =>
  orthoPairK 2#64 m2 a0 a2 fun b0 b2 =>
  orthoPairK 2#64 m2 a1 a3 fun b1 b3 =>
  orthoPairK 2#64 m2 a4 a6 fun b4 b6 =>
  orthoPairK 2#64 m2 a5 a7 fun b5 b7 =>
  orthoPairK 4#64 m4 b0 b4 fun c0 c4 =>
  orthoPairK 4#64 m4 b1 b5 fun c1 c5 =>
  orthoPairK 4#64 m4 b2 b6 fun c2 c6 =>
  orthoPairK 4#64 m4 b3 b7 fun c3 c7 =>
  k c0 c1 c2 c3 c4 c5 c6 c7

/-- PHOAS combinator for the 115-gate Boyar-Peralta bitsliced AES S-box (`bpSboxWords`). -/
def bpSboxK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (q0 q1 q2 q3 q4 q5 q6 q7 : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → Expr V L rs) :
    Expr V L rs :=
  tqbe {
    -- u7 = q0 (LSB), ..., u0 = q7 (MSB)
    %y14:l = xor %q4, %q2
    %y13:l = xor %q7, %q1
    %y9:l  = xor %q7, %q4
    %y8:l  = xor %q7, %q2
    %t0:l  = xor %q6, %q5
    %y1:l  = xor %t0, %q0
    %y4:l  = xor %y1, %q4
    %y12:l = xor %y13, %y14
    %y2:l  = xor %y1, %q7
    %y5:l  = xor %y1, %q1
    %y3:l  = xor %y5, %y8
    %t1:l  = xor %q3, %y12
    %y15:l = xor %t1, %q2
    %y20:l = xor %t1, %q6
    %y6:l  = xor %y15, %q0
    %y10:l = xor %y15, %t0
    %y11:l = xor %y20, %y9
    %y7:l  = xor %q0, %y11
    %y17:l = xor %y10, %y11
    %y19:l = xor %y10, %y8
    %y16:l = xor %t0, %y11
    %y21:l = xor %y13, %y16
    %y18:l = xor %q7, %y16
    %t2:l  = and %y12, %y15
    %t3:l  = and %y3, %y6
    %t4:l  = xor %t3, %t2
    %t5:l  = and %y4, %q0
    %t6:l  = xor %t5, %t2
    %t7:l  = and %y13, %y16
    %t8:l  = and %y5, %y1
    %t9:l  = xor %t8, %t7
    %t10:l = and %y2, %y7
    %t11:l = xor %t10, %t7
    %t12:l = and %y9, %y11
    %t13:l = and %y14, %y17
    %t14:l = xor %t13, %t12
    %t15:l = and %y8, %y10
    %t16:l = xor %t15, %t12
    %t17:l = xor %t4, %t14
    %t18:l = xor %t6, %t16
    %t19:l = xor %t9, %t14
    %t20:l = xor %t11, %t16
    %t21:l = xor %t17, %y20
    %t22:l = xor %t18, %y19
    %t23:l = xor %t19, %y21
    %t24:l = xor %t20, %y18
    %t25:l = xor %t21, %t22
    %t26:l = and %t21, %t23
    %t27:l = xor %t24, %t26
    %t28:l = and %t25, %t27
    %t29:l = xor %t28, %t22
    %t30:l = xor %t23, %t24
    %t31:l = xor %t22, %t26
    %t32:l = and %t31, %t30
    %t33:l = xor %t32, %t24
    %t34:l = xor %t23, %t33
    %t35:l = xor %t27, %t33
    %t36:l = and %t24, %t35
    %t37:l = xor %t36, %t34
    %t38:l = xor %t27, %t36
    %t39:l = and %t29, %t38
    %t40:l = xor %t25, %t39
    %t41:l = xor %t40, %t37
    %t42:l = xor %t29, %t33
    %t43:l = xor %t29, %t40
    %t44:l = xor %t33, %t37
    %t45:l = xor %t42, %t41
    %z0:l  = and %t44, %y15
    %z1:l  = and %t37, %y6
    %z2:l  = and %t33, %q0
    %z3:l  = and %t43, %y16
    %z4:l  = and %t40, %y1
    %z5:l  = and %t29, %y7
    %z6:l  = and %t42, %y11
    %z7:l  = and %t45, %y17
    %z8:l  = and %t41, %y10
    %z9:l  = and %t44, %y12
    %z10:l = and %t37, %y3
    %z11:l = and %t33, %y4
    %z12:l = and %t43, %y13
    %z13:l = and %t40, %y5
    %z14:l = and %t29, %y2
    %z15:l = and %t42, %y9
    %z16:l = and %t45, %y14
    %z17:l = and %t41, %y8
    %t46:l = xor %z15, %z16
    %t47:l = xor %z10, %z11
    %t48:l = xor %z5, %z13
    %t49:l = xor %z9, %z10
    %t50:l = xor %z2, %z12
    %t51:l = xor %z2, %z5
    %t52:l = xor %z7, %z8
    %t53:l = xor %z0, %z3
    %t54:l = xor %z6, %z7
    %t55:l = xor %z16, %z17
    %t56:l = xor %z12, %t48
    %t57:l = xor %t50, %t53
    %t58:l = xor %z4, %t46
    %t59:l = xor %z3, %t54
    %t60:l = xor %t46, %t57
    %t61:l = xor %z14, %t57
    %t62:l = xor %t52, %t58
    %t63:l = xor %t49, %t58
    %t64:l = xor %z4, %t59
    %t65:l = xor %t61, %t62
    %t66:l = xor %z1, %t63
    %s0:l  = xor %t59, %t63
    %x6:l  = xor %t56, %t62
    %s6:l  = not %x6
    %x7:l  = xor %t48, %t60
    %s7:l  = not %x7
    %t67:l = xor %t64, %t65
    %s3:l  = xor %t53, %t66
    %s4:l  = xor %t51, %t66
    %s5:l  = xor %t47, %t65
    %x1:l  = xor %t64, %s3
    %s1:l  = not %x1
    %x2:l  = xor %t55, %t67
    %s2:l  = not %x2
    ⟨k s7 s6 s5 s4 s3 s2 s1 s0⟩
  }

/-- PHOAS combinator for `shiftRowsWord`. -/
def shiftRowsWordK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x : V i64) (k : V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %r0:l  = and %x, 0x000000000000ffff
    %m1a:l = and %x, 0x00000000fff00000
    %s1a:l = lshr %m1a, 4
    %m1b:l = and %x, 0x00000000000f0000
    %s1b:l = shl %m1b, 12
    %r1:l  = or %s1a, %s1b
    %m2a:l = and %x, 0x0000ff0000000000
    %s2a:l = lshr %m2a, 8
    %m2b:l = and %x, 0x000000ff00000000
    %s2b:l = shl %m2b, 8
    %r2:l  = or %s2a, %s2b
    %m3a:l = and %x, 0xf000000000000000
    %s3a:l = lshr %m3a, 12
    %m3b:l = and %x, 0x0fff000000000000
    %s3b:l = shl %m3b, 4
    %r3:l  = or %s3a, %s3b
    %o01:l = or %r0, %r1
    %o02:l = or %o01, %r2
    %res:l = or %o02, %r3
    ⟨k res⟩
  }

/-- PHOAS combinator for `shiftRowsWords`. -/
def shiftRowsK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (q0 q1 q2 q3 q4 q5 q6 q7 : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → Expr V L rs) :
    Expr V L rs :=
  shiftRowsWordK q0 fun r0 =>
  shiftRowsWordK q1 fun r1 =>
  shiftRowsWordK q2 fun r2 =>
  shiftRowsWordK q3 fun r3 =>
  shiftRowsWordK q4 fun r4 =>
  shiftRowsWordK q5 fun r5 =>
  shiftRowsWordK q6 fun r6 =>
  shiftRowsWordK q7 fun r7 =>
  k r0 r1 r2 r3 r4 r5 r6 r7

/-- PHOAS combinator for `mixColumnsWords`. -/
def mixColumnsK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (q0 q1 q2 q3 q4 q5 q6 q7 : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → Expr V L rs) :
    Expr V L rs :=
  tqbe {
    %r10:l = rotr %q0, 16
    %r20:l = rotr %q0, 32
    %r30:l = rotr %q0, 48
    %r11:l = rotr %q1, 16
    %r21:l = rotr %q1, 32
    %r31:l = rotr %q1, 48
    %r12:l = rotr %q2, 16
    %r22:l = rotr %q2, 32
    %r32:l = rotr %q2, 48
    %r13:l = rotr %q3, 16
    %r23:l = rotr %q3, 32
    %r33:l = rotr %q3, 48
    %r14:l = rotr %q4, 16
    %r24:l = rotr %q4, 32
    %r34:l = rotr %q4, 48
    %r15:l = rotr %q5, 16
    %r25:l = rotr %q5, 32
    %r35:l = rotr %q5, 48
    %r16:l = rotr %q6, 16
    %r26:l = rotr %q6, 32
    %r36:l = rotr %q6, 48
    %r17:l = rotr %q7, 16
    %r27:l = rotr %q7, 32
    %r37:l = rotr %q7, 48
    %d0:l  = xor %q0, %r10
    %d1:l  = xor %q1, %r11
    %d2:l  = xor %q2, %r12
    %d3:l  = xor %q3, %r13
    %d4:l  = xor %q4, %r14
    %d5:l  = xor %q5, %r15
    %d6:l  = xor %q6, %r16
    %d7:l  = xor %q7, %r17
    %x1:l  = xor %d0, %d7
    %x3:l  = xor %d2, %d7
    %x4:l  = xor %d3, %d7
    %a0:l  = xor %d7, %r10
    %b0:l  = xor %a0, %r20
    %m0:l  = xor %b0, %r30
    %a1:l  = xor %x1, %r11
    %b1:l  = xor %a1, %r21
    %m1:l  = xor %b1, %r31
    %a2:l  = xor %d1, %r12
    %b2:l  = xor %a2, %r22
    %m2:l  = xor %b2, %r32
    %a3:l  = xor %x3, %r13
    %b3:l  = xor %a3, %r23
    %m3:l  = xor %b3, %r33
    %a4:l  = xor %x4, %r14
    %b4:l  = xor %a4, %r24
    %m4:l  = xor %b4, %r34
    %a5:l  = xor %d4, %r15
    %b5:l  = xor %a5, %r25
    %m5:l  = xor %b5, %r35
    %a6:l  = xor %d5, %r16
    %b6:l  = xor %a6, %r26
    %m6:l  = xor %b6, %r36
    %a7:l  = xor %d6, %r17
    %b7:l  = xor %a7, %r27
    %m7:l  = xor %b7, %r37
    ⟨k m0 m1 m2 m3 m4 m5 m6 m7⟩
  }

/-- Load 8 consecutive `i64` words (`64` bytes) from `p`. -/
def load8K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (p : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → Expr V L rs) :
    Expr V L rs :=
  tqbe {
    %v0:l = load %p
    %p1:l = add %p, 8
    %v1:l = load %p1
    %p2:l = add %p, 16
    %v2:l = load %p2
    %p3:l = add %p, 24
    %v3:l = load %p3
    %p4:l = add %p, 32
    %v4:l = load %p4
    %p5:l = add %p, 40
    %v5:l = load %p5
    %p6:l = add %p, 48
    %v6:l = load %p6
    %p7:l = add %p, 56
    %v7:l = load %p7
    ⟨k v0 v1 v2 v3 v4 v5 v6 v7⟩
  }

/-- Store 8 consecutive `i64` words (`64` bytes) to `p`. -/
def store8K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (p v0 v1 v2 v3 v4 v5 v6 v7 : V i64) (k : Expr V L rs) : Expr V L rs :=
  tqbe {
    store %v0, %p
    %p1:l = add %p, 8
    store %v1, %p1
    %p2:l = add %p, 16
    store %v2, %p2
    %p3:l = add %p, 24
    store %v3, %p3
    %p4:l = add %p, 32
    store %v4, %p4
    %p5:l = add %p, 40
    store %v5, %p5
    %p6:l = add %p, 48
    store %v6, %p6
    %p7:l = add %p, 56
    store %v7, %p7
    ⟨k⟩
  }

/-- Load an 8-word bitsliced round key from `rk_p` and XOR into `(q0..q7)`. -/
def xorRkMemK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (q0 q1 q2 q3 q4 q5 q6 q7 rk_p : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → Expr V L rs) :
    Expr V L rs :=
  load8K rk_p fun k0 k1 k2 k3 k4 k5 k6 k7 =>
  tqbe {
    %o0:l = xor %q0, %k0
    %o1:l = xor %q1, %k1
    %o2:l = xor %q2, %k2
    %o3:l = xor %q3, %k3
    %o4:l = xor %q4, %k4
    %o5:l = xor %q5, %k5
    %o6:l = xor %q6, %k6
    %o7:l = xor %q7, %k7
    ⟨k o0 o1 o2 o3 o4 o5 o6 o7⟩
  }

/-- Branchless PHOAS step for `gf128StepWords` (`0` branches, `0` lookup tables). -/
def gf128StepK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (xh xl vh vl zh zl : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %xbit:l = lshr %xh, 63
    %xmsk:l = neg %xbit
    %vmh:l  = and %vh, %xmsk
    %vml:l  = and %vl, %xmsk
    %zh1:l  = xor %zh, %vmh
    %zl1:l  = xor %zl, %vml
    %xh_l:l = shl %xh, 1
    %xl_h:l = lshr %xl, 63
    %xh1:l  = or %xh_l, %xl_h
    %xl1:l  = shl %xl, 1
    %vbit:l = and %vl, 1
    %vmsk:l = neg %vbit
    %rmsk:l = and %vmsk, 0xe100000000000000
    %vl_r:l = lshr %vl, 1
    %vh_l:l = shl %vh, 63
    %vl1:l  = or %vl_r, %vh_l
    %vh_r:l = lshr %vh, 1
    %vh1:l  = xor %vh_r, %rmsk
    ⟨k xh1 xl1 vh1 vl1 zh1 zl1⟩
  }

/-- 8×-unrolled branchless `gf128StepK` block (`16` loop iterations per 128-bit GHASH multiply). -/
def gf128Step8K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (xh xl vh vl zh zl : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  gf128StepK xh xl vh vl zh zl fun xh1 xl1 vh1 vl1 zh1 zl1 =>
  gf128StepK xh1 xl1 vh1 vl1 zh1 zl1 fun xh2 xl2 vh2 vl2 zh2 zl2 =>
  gf128StepK xh2 xl2 vh2 vl2 zh2 zl2 fun xh3 xl3 vh3 vl3 zh3 zl3 =>
  gf128StepK xh3 xl3 vh3 vl3 zh3 zl3 fun xh4 xl4 vh4 vl4 zh4 zl4 =>
  gf128StepK xh4 xl4 vh4 vl4 zh4 zl4 fun xh5 xl5 vh5 vl5 zh5 zl5 =>
  gf128StepK xh5 xl5 vh5 vl5 zh5 zl5 fun xh6 xl6 vh6 vl6 zh6 zl6 =>
  gf128StepK xh6 xl6 vh6 vl6 zh6 zl6 fun xh7 xl7 vh7 vl7 zh7 zl7 =>
  gf128StepK xh7 xl7 vh7 vl7 zh7 zl7 k

/-! ## 3. Named QBE Functions & Complete `aesBitslicedMod` Module -/

/-- 1. Standalone verified 4-block 64-bit bitsliced Boyar-Peralta S-box (`q_ptr` in-place). -/
def aesSboxBsFn : Fn :=
  tqbe $aes_sbox_bs(%q_ptr:l) -> () {
    ⟨load8K q_ptr fun q0 q1 q2 q3 q4 q5 q6 q7 =>
      bpSboxK q0 q1 q2 q3 q4 q5 q6 q7 fun s0 s1 s2 s3 s4 s5 s6 s7 =>
      store8K q_ptr s0 s1 s2 s3 s4 s5 s6 s7 (.ret ())⟩
  }

/-- 2. Register-only, 100% table-free constant-time `SubWord` on the low 32 bits of `w`. -/
def aesSubWordCtFn : Fn :=
  tqbe $aes_sub_word_ct(%w:l) -> l {
    %w0:l = and %w, 0x00000000ffffffff
    %z:l = copy 0:l
    ⟨interleaveInK w0 z fun ev od =>
      ortho8K ev z z z od z z z fun q0 q1 q2 q3 q4 q5 q6 q7 =>
      bpSboxK q0 q1 q2 q3 q4 q5 q6 q7 fun s0 s1 s2 s3 s4 s5 s6 s7 =>
      ortho8K s0 s1 s2 s3 s4 s5 s6 s7 fun u0 _ _ _ u4 _ _ _ =>
      interleaveOutK u0 u4 fun lo _ =>
      tqbe {
        %res:l = and %lo, 0x00000000ffffffff
        ret %res
      }⟩
  }

/-- 3. Replicate a 16-byte round key `(w01, w23)` across 4 bitslice lanes and store at `rk_dst`. -/
def aesStoreRkBsFn : Fn :=
  tqbe $aes_store_rk_bs(%rk_dst:l, %w01:l, %w23:l) -> () {
    ⟨interleaveInK w01 w23 fun ev od =>
      ortho8K ev ev ev ev od od od od fun q0 q1 q2 q3 q4 q5 q6 q7 =>
      store8K rk_dst q0 q1 q2 q3 q4 q5 q6 q7 (.ret ())⟩
  }

/-- Helper combinator packing `(w0, w1, w2, w3)` (low 32 bits each) and calling
`$aes_store_rk_bs`. -/
def callStoreRk4K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (rk_base : V i64) (offBytes : BitVec 64) (w0 w1 w2 w3 : V i64)
    (k : Expr V L rs) : Expr V L rs :=
  tqbe {
    %m0:l  = and %w0, 0x00000000ffffffff
    %m1:l  = and %w1, 0x00000000ffffffff
    %m1s:l = shl %m1, 32
    %w01:l = or %m0, %m1s
    %m2:l  = and %w2, 0x00000000ffffffff
    %m3:l  = and %w3, 0x00000000ffffffff
    %m3s:l = shl %m3, 32
    %w23:l = or %m2, %m3s
    %dst:l = add %rk_base, imm ⟨offBytes⟩
    call $aes_store_rk_bs(%dst, %w01, %w23)
    ⟨k⟩
  }

/-- Helper combinator for one AES-128 key expansion step (`rcon : BitVec 64`) and
`$aes_store_rk_bs`. -/
def aes128KeyStepStoreK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (rk_base : V i64) (offBytes rcon : BitVec 64) (w0 w1 w2 w3 : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %w3m:l = and %w3, 0x00000000ffffffff
    %r8:l  = lshr %w3m, 8
    %l24:l = shl %w3m, 24
    %rot:l = or %r8, %l24
    %rtm:l = and %rot, 0x00000000ffffffff
    %sw:l  =l call $aes_sub_word_ct(%rtm)
    %t0:l  = xor %w0, %sw
    %u0r:l = xor %t0, imm ⟨rcon⟩
    %u0:l  = and %u0r, 0x00000000ffffffff
    %u1r:l = xor %w1, %u0
    %u1:l  = and %u1r, 0x00000000ffffffff
    %u2r:l = xor %w2, %u1
    %u2:l  = and %u2r, 0x00000000ffffffff
    %u3r:l = xor %w3, %u2
    %u3:l  = and %u3r, 0x00000000ffffffff
    ⟨callStoreRk4K rk_base offBytes u0 u1 u2 u3 (k u0 u1 u2 u3)⟩
  }

/-- 4. Table-free constant-time AES-128 key expansion (`16`-byte key -> `11` bitsliced round keys,
`704` bytes at `rk_buf`, `0` branches, `0` lookup tables). -/
def aes128ExpandKeyFn : Fn :=
  tqbe $aes128_expand_key(%rk_buf:l, %key_ptr:l) -> () {
    %kw0:l = load %key_ptr
    %kp1:l = add %key_ptr, 8
    %kw1:l = load %kp1
    %w0:l  = and %kw0, 0x00000000ffffffff
    %w1:l  = lshr %kw0, 32
    %w2:l  = and %kw1, 0x00000000ffffffff
    %w3:l  = lshr %kw1, 32
    call $aes_store_rk_bs(%rk_buf, %kw0, %kw1)
    ⟨aes128KeyStepStoreK rk_buf 64#64  0x01#64 w0 w1 w2 w3 fun w0 w1 w2 w3 =>
     aes128KeyStepStoreK rk_buf 128#64 0x02#64 w0 w1 w2 w3 fun w0 w1 w2 w3 =>
     aes128KeyStepStoreK rk_buf 192#64 0x04#64 w0 w1 w2 w3 fun w0 w1 w2 w3 =>
     aes128KeyStepStoreK rk_buf 256#64 0x08#64 w0 w1 w2 w3 fun w0 w1 w2 w3 =>
     aes128KeyStepStoreK rk_buf 320#64 0x10#64 w0 w1 w2 w3 fun w0 w1 w2 w3 =>
     aes128KeyStepStoreK rk_buf 384#64 0x20#64 w0 w1 w2 w3 fun w0 w1 w2 w3 =>
     aes128KeyStepStoreK rk_buf 448#64 0x40#64 w0 w1 w2 w3 fun w0 w1 w2 w3 =>
     aes128KeyStepStoreK rk_buf 512#64 0x80#64 w0 w1 w2 w3 fun w0 w1 w2 w3 =>
     aes128KeyStepStoreK rk_buf 576#64 0x1b#64 w0 w1 w2 w3 fun w0 w1 w2 w3 =>
     aes128KeyStepStoreK rk_buf 640#64 0x36#64 w0 w1 w2 w3 fun _ _ _ _ => .ret ()⟩
  }

/-- Helper combinator for AES-256 half-cycle A (`i mod 8 == 0`, `RotWord` + `SubWord` + `rcon`). -/
def aes256KeyStepAStoreK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (rk_base : V i64) (offBytes rcon : BitVec 64) (w0 w1 w2 w3 w7 : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %w7m:l = and %w7, 0x00000000ffffffff
    %r8:l  = lshr %w7m, 8
    %l24:l = shl %w7m, 24
    %rot:l = or %r8, %l24
    %rtm:l = and %rot, 0x00000000ffffffff
    %sw:l  =l call $aes_sub_word_ct(%rtm)
    %t0:l  = xor %w0, %sw
    %u0r:l = xor %t0, imm ⟨rcon⟩
    %u0:l  = and %u0r, 0x00000000ffffffff
    %u1r:l = xor %w1, %u0
    %u1:l  = and %u1r, 0x00000000ffffffff
    %u2r:l = xor %w2, %u1
    %u2:l  = and %u2r, 0x00000000ffffffff
    %u3r:l = xor %w3, %u2
    %u3:l  = and %u3r, 0x00000000ffffffff
    ⟨callStoreRk4K rk_base offBytes u0 u1 u2 u3 (k u0 u1 u2 u3)⟩
  }

/-- Helper combinator for AES-256 half-cycle B (`i mod 8 == 4`, extra `SubWord`). -/
def aes256KeyStepBStoreK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (rk_base : V i64) (offBytes : BitVec 64) (w4 w5 w6 w7 u3 : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %sw:l  =l call $aes_sub_word_ct(%u3)
    %u4r:l = xor %w4, %sw
    %u4:l  = and %u4r, 0x00000000ffffffff
    %u5r:l = xor %w5, %u4
    %u5:l  = and %u5r, 0x00000000ffffffff
    %u6r:l = xor %w6, %u5
    %u6:l  = and %u6r, 0x00000000ffffffff
    %u7r:l = xor %w7, %u6
    %u7:l  = and %u7r, 0x00000000ffffffff
    ⟨callStoreRk4K rk_base offBytes u4 u5 u6 u7 (k u4 u5 u6 u7)⟩
  }

/-- 5. Table-free constant-time AES-256 key expansion (`32`-byte key -> `15` bitsliced round keys,
`960` bytes at `rk_buf`, `0` branches, `0` lookup tables). -/
def aes256ExpandKeyFn : Fn :=
  tqbe $aes256_expand_key(%rk_buf:l, %key_ptr:l) -> () {
    %kw0:l = load %key_ptr
    %kp1:l = add %key_ptr, 8
    %kw1:l = load %kp1
    %kp2:l = add %key_ptr, 16
    %kw2:l = load %kp2
    %kp3:l = add %key_ptr, 24
    %kw3:l = load %kp3
    %w0:l  = and %kw0, 0x00000000ffffffff
    %w1:l  = lshr %kw0, 32
    %w2:l  = and %kw1, 0x00000000ffffffff
    %w3:l  = lshr %kw1, 32
    %w4:l  = and %kw2, 0x00000000ffffffff
    %w5:l  = lshr %kw2, 32
    %w6:l  = and %kw3, 0x00000000ffffffff
    %w7:l  = lshr %kw3, 32
    call $aes_store_rk_bs(%rk_buf, %kw0, %kw1)
    %rk1:l = add %rk_buf, 64
    call $aes_store_rk_bs(%rk1, %kw2, %kw3)
    ⟨aes256KeyStepAStoreK rk_buf 128#64 0x01#64 w0 w1 w2 w3 w7 fun w0 w1 w2 w3 =>
     aes256KeyStepBStoreK rk_buf 192#64 w4 w5 w6 w7 w3 fun w4 w5 w6 w7 =>
     aes256KeyStepAStoreK rk_buf 256#64 0x02#64 w0 w1 w2 w3 w7 fun w0 w1 w2 w3 =>
     aes256KeyStepBStoreK rk_buf 320#64 w4 w5 w6 w7 w3 fun w4 w5 w6 w7 =>
     aes256KeyStepAStoreK rk_buf 384#64 0x04#64 w0 w1 w2 w3 w7 fun w0 w1 w2 w3 =>
     aes256KeyStepBStoreK rk_buf 448#64 w4 w5 w6 w7 w3 fun w4 w5 w6 w7 =>
     aes256KeyStepAStoreK rk_buf 512#64 0x08#64 w0 w1 w2 w3 w7 fun w0 w1 w2 w3 =>
     aes256KeyStepBStoreK rk_buf 576#64 w4 w5 w6 w7 w3 fun w4 w5 w6 w7 =>
     aes256KeyStepAStoreK rk_buf 640#64 0x10#64 w0 w1 w2 w3 w7 fun w0 w1 w2 w3 =>
     aes256KeyStepBStoreK rk_buf 704#64 w4 w5 w6 w7 w3 fun w4 w5 w6 w7 =>
     aes256KeyStepAStoreK rk_buf 768#64 0x20#64 w0 w1 w2 w3 w7 fun w0 w1 w2 w3 =>
     aes256KeyStepBStoreK rk_buf 832#64 w4 w5 w6 w7 w3 fun _ _ _ w7 =>
     aes256KeyStepAStoreK rk_buf 896#64 0x40#64 w0 w1 w2 w3 w7 fun _ _ _ _ => .ret ()⟩
  }

/-- 6. Register-resident 4-block bitsliced AES engine executing initial `AddRoundKey`,
`mid_rounds` (`9` for AES-128, `13` for AES-256) full rounds, and `1` final round. -/
def aesEncrypt4BlocksRoundsFn : Fn :=
  tqbe $aes_encrypt_4blocks_rounds(%out_ptr:l, %rk_buf:l, %pt_ptr:l, %mid_rounds:l) -> () {
    ⟨load8K pt_ptr fun p0 p1 p2 p3 p4 p5 p6 p7 =>
      interleaveInK p0 p1 fun e0 o0 =>
      interleaveInK p2 p3 fun e1 o1 =>
      interleaveInK p4 p5 fun e2 o2 =>
      interleaveInK p6 p7 fun e3 o3 =>
      ortho8K e0 e1 e2 e3 o0 o1 o2 o3 fun q0 q1 q2 q3 q4 q5 q6 q7 =>
      xorRkMemK q0 q1 q2 q3 q4 q5 q6 q7 rk_buf fun i0 i1 i2 i3 i4 i5 i6 i7 =>
      tqbe {
        %rk1:l = add %rk_buf, 64
        loop @rnd(%r0:l = %i0, %r1:l = %i1, %r2:l = %i2, %r3:l = %i3,
                  %r4:l = %i4, %r5:l = %i5, %r6:l = %i6, %r7:l = %i7,
                  %rkp:l = %rk1, %rem:l = %mid_rounds)
            -> @done(%f0:l, %f1:l, %f2:l, %f3:l, %f4:l, %f5:l, %f6:l, %f7:l, %rk_fin:l) {
          %s0:l, %s1:l, %s2:l, %s3:l, %s4:l, %s5:l, %s6:l, %s7:l <-
            bpSboxK(%r0, %r1, %r2, %r3, %r4, %r5, %r6, %r7)
          %sr0:l, %sr1:l, %sr2:l, %sr3:l, %sr4:l, %sr5:l, %sr6:l, %sr7:l <-
            shiftRowsK(%s0, %s1, %s2, %s3, %s4, %s5, %s6, %s7)
          %mc0:l, %mc1:l, %mc2:l, %mc3:l, %mc4:l, %mc5:l, %mc6:l, %mc7:l <-
            mixColumnsK(%sr0, %sr1, %sr2, %sr3, %sr4, %sr5, %sr6, %sr7)
          %n0:l, %n1:l, %n2:l, %n3:l, %n4:l, %n5:l, %n6:l, %n7:l <-
            xorRkMemK(%mc0, %mc1, %mc2, %mc3, %mc4, %mc5, %mc6, %mc7, %rkp)
          %rkp1:l = add %rkp, 64
          %rem1:l = sub %rem, 1
          %more:b = cnel %rem1, 0
          jnz %more,
            continue @rnd(%n0, %n1, %n2, %n3, %n4, %n5, %n6, %n7, %rkp1, %rem1),
            break @done(%n0, %n1, %n2, %n3, %n4, %n5, %n6, %n7, %rkp1)
        }
        %fs0:l, %fs1:l, %fs2:l, %fs3:l, %fs4:l, %fs5:l, %fs6:l, %fs7:l <-
          bpSboxK(%f0, %f1, %f2, %f3, %f4, %f5, %f6, %f7)
        %fr0:l, %fr1:l, %fr2:l, %fr3:l, %fr4:l, %fr5:l, %fr6:l, %fr7:l <-
          shiftRowsK(%fs0, %fs1, %fs2, %fs3, %fs4, %fs5, %fs6, %fs7)
        %g0:l, %g1:l, %g2:l, %g3:l, %g4:l, %g5:l, %g6:l, %g7:l <-
          xorRkMemK(%fr0, %fr1, %fr2, %fr3, %fr4, %fr5, %fr6, %fr7, %rk_fin)
        %u0:l, %u1:l, %u2:l, %u3:l, %u4:l, %u5:l, %u6:l, %u7:l <-
          ortho8K(%g0, %g1, %g2, %g3, %g4, %g5, %g6, %g7)
        %c0_lo:l, %c0_hi:l <- interleaveOutK(%u0, %u4)
        %c1_lo:l, %c1_hi:l <- interleaveOutK(%u1, %u5)
        %c2_lo:l, %c2_hi:l <- interleaveOutK(%u2, %u6)
        %c3_lo:l, %c3_hi:l <- interleaveOutK(%u3, %u7)
        ⟨store8K out_ptr c0_lo c0_hi c1_lo c1_hi c2_lo c2_hi c3_lo c3_hi (.ret ())⟩
      }⟩
  }

/-- 7. 4-block parallel bitsliced AES-128 encryption ($N_r = 10$, `9` middle rounds + final). -/
def aes128Encrypt4BlocksFn : Fn :=
  tqbe $aes128_encrypt_4blocks(%out_ptr:l, %rk_buf:l, %pt_ptr:l) -> () {
    call $aes_encrypt_4blocks_rounds(%out_ptr, %rk_buf, %pt_ptr, 9:l)
    ret
  }

/-- 8. 4-block parallel bitsliced AES-256 encryption ($N_r = 14$, `13` middle rounds + final). -/
def aes256Encrypt4BlocksFn : Fn :=
  tqbe $aes256_encrypt_4blocks(%out_ptr:l, %rk_buf:l, %pt_ptr:l) -> () {
    call $aes_encrypt_4blocks_rounds(%out_ptr, %rk_buf, %pt_ptr, 13:l)
    ret
  }

/-- 9. Register-resident branch-free constant-time NIST SP 800-38D `GHASH_H` over `n_blocks`
16-byte blocks (`0` lookup tables, `0` secret branches). -/
def ghashBlocksFn : Fn :=
  tqbe $ghash_blocks(%out16:l, %h16:l, %data_ptr:l, %n_blocks:l) -> () {
    %h0_le:l = load %h16
    %h1_p:l  = add %h16, 8
    %h1_le:l = load %h1_p
    %hh:l    = bswap %h0_le
    %hl:l    = bswap %h1_le
    %out8:l  = add %out16, 8
    %is_z:b  = ceql %n_blocks, 0
    jnz %is_z, {
      store 0:l, %out16
      store 0:l, %out8
      ret
    }, {
      loop @blk(%yh:l = 0:l, %yl:l = 0:l, %dp:l = %data_ptr, %rem:l = %n_blocks)
          -> @all_done(%fh:l, %fl:l) {
        %d0_le:l = load %dp
        %dp8:l   = add %dp, 8
        %d1_le:l = load %dp8
        %dh:l    = bswap %d0_le
        %dl:l    = bswap %d1_le
        %xh0:l   = xor %yh, %dh
        %xl0:l   = xor %yl, %dl
        loop @bit(%xh:l = %xh0, %xl:l = %xl0, %vh:l = %hh, %vl:l = %hl,
                  %zh:l = 0:l, %zl:l = 0:l, %icnt:l = 16:l)
            -> @mul_done(%nh:l, %nl:l) {
          %xh1:l, %xl1:l, %vh1:l, %vl1:l, %zh1:l, %zl1:l <-
            gf128Step8K(%xh, %xl, %vh, %vl, %zh, %zl)
          %icnt1:l = sub %icnt, 1
          %imore:b = cnel %icnt1, 0
          jnz %imore,
            continue @bit(%xh1, %xl1, %vh1, %vl1, %zh1, %zl1, %icnt1),
            break @mul_done(%zh1, %zl1)
        }
        %dp_next:l = add %dp, 16
        %rem1:l    = sub %rem, 1
        %bmore:b   = cnel %rem1, 0
        jnz %bmore,
          continue @blk(%nh, %nl, %dp_next, %rem1),
          break @all_done(%nh, %nl)
      }
      %fh_le:l = bswap %fh
      %fl_le:l = bswap %fl
      store %fh_le, %out16
      store %fl_le, %out8
      ret
    }
  }

/-- 10. Byte-arena `NativeProc` entry point for 4-block bitsliced AES-128 (`768`-byte scratch:
`[0..64)` ciphertext output, `[64..768)` bitsliced round keys). -/
def aes128Bs4EntryFn : Fn :=
  tqbe $aes128_bs4_entry(%scr:l, %key_ptr:l, %key_len:l, %pt_ptr:l, %pt_len:l) -> l {
    %okk:b = ceql %key_len, 16
    jnz %okk, {
      %okp:b = ceql %pt_len, 64
      jnz %okp, {
        %rk_buf:l = add %scr, 64
        call $aes128_expand_key(%rk_buf, %key_ptr)
        call $aes128_encrypt_4blocks(%scr, %rk_buf, %pt_ptr)
        ret 1
      }, { ret 0 }
    }, { ret 0 }
  }

/-- 11. Byte-arena `NativeProc` entry point for 4-block bitsliced AES-256 (`1024`-byte scratch:
`[0..64)` ciphertext output, `[64..1024)` bitsliced round keys). -/
def aes256Bs4EntryFn : Fn :=
  tqbe $aes256_bs4_entry(%scr:l, %key_ptr:l, %key_len:l, %pt_ptr:l, %pt_len:l) -> l {
    %okk:b = ceql %key_len, 32
    jnz %okk, {
      %okp:b = ceql %pt_len, 64
      jnz %okp, {
        %rk_buf:l = add %scr, 64
        call $aes256_expand_key(%rk_buf, %key_ptr)
        call $aes256_encrypt_4blocks(%scr, %rk_buf, %pt_ptr)
        ret 1
      }, { ret 0 }
    }, { ret 0 }
  }

/-- 12. Byte-arena `NativeProc` entry point for multi-block SP 800-38D GHASH (`16`-byte scratch
output, `h_len == 16`, `data_len` a multiple of `16`). -/
def ghashEntryFn : Fn :=
  tqbe $ghash_entry(%out16:l, %h_ptr:l, %h_len:l, %data_ptr:l, %data_len:l) -> l {
    %okh:b = ceql %h_len, 16
    jnz %okh, {
      %rem16:l = and %data_len, 15
      %okd:b   = ceql %rem16, 0
      jnz %okd, {
        %nblk:l = lshr %data_len, 4
        call $ghash_blocks(%out16, %h_ptr, %data_ptr, %nblk)
        ret 1
      }, { ret 0 }
    }, { ret 0 }
  }

/-- Topologically ordered list of all 12 functions in the verified `AesBitsliced` QBE module. -/
def aesBitslicedFns : List Fn :=
  [aesSboxBsFn,
   aesSubWordCtFn,
   aesStoreRkBsFn,
   aes128ExpandKeyFn,
   aes256ExpandKeyFn,
   aesEncrypt4BlocksRoundsFn,
   aes128Encrypt4BlocksFn,
   aes256Encrypt4BlocksFn,
   ghashBlocksFn,
   aes128Bs4EntryFn,
   aes256Bs4EntryFn,
   ghashEntryFn]

/-- Closed, extern-free, exit-free verified QBE module for bitsliced AES-128/256 + GHASH. -/
def aesBitslicedMod : Module :=
  { fns := aesBitslicedFns, externs := [], exits := [] }

end LeanQbe.T.Examples.Crypto.AesBitsliced

end
