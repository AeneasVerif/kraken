/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Crypto.ChaChaPoly.Spec

/-!
# Verified Constant-Time RFC 8439 ChaCha20-Poly1305 IR (`Program.lean`)

Constant-time, branch-free (on all secret data) PHOAS `tqbe` IR module `chaChaPolyMod` (`16`
compact functions in strict callee-first topological order, every function `≤ 6` register
parameters, `≤ 50` IR instructions, and `100%` scalar `i64`/`i32`/`i8`/`.bool` for rapid host-free
`byteSem` certification on **both** x86-64 and AArch64):
1. `ct_eq16(pa, pb) -> l`: branchless 16-byte tag verification (`2 × load i64`, `xor`, `or`,
   `ceql 0`, `select 1 0` — `0` branches!).
2. `memzero_bytes(buf, len)`: wipes temporary keystream / one-time-key / accumulator workspace.
3. `ct_mask_bytes(buf, len, keep)`: branchless `select`-mask output buffer zeroizer on
   authentication failure (`0` branches on tag validity!).
4. `poly1305_blocks`, `poly1305_step_block`, `poly1305_horner_tail`, `poly1305_finish`,
   `poly1305_feed_padded`: 2×64+2 limb (`h0, h1, h2` with `h2 ≤ 4`) `umulw`/`addc` Poly1305 MAC
   building blocks over $\mathbb{Z}/(2^{130}-5)\mathbb{Z}$ (`mulx`/`adcx` on x86-64,
   `MUL+UMULH`/`ADCS` on AArch64) with in-register full-block inner loop!
5. `poly1305_aead_mac` & `poly1305_mac`: RFC 8439 §2.5 & §2.8 Poly1305 authenticators.
6. `chacha_qr_mem`, `chacha20_block`, `chacha20_xor_core`, & `chacha20_xor`: 20-round (`10`
   double-round) RFC 8439 ChaCha20 block + `8 × i64` word-accelerated keystream XOR.
7. `aead_chacha20_poly1305_seal` & `aead_chacha20_poly1305_open`: complete RFC 8439 §2.8 AEAD
   authenticated encryption and constant-time verified decryption.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Crypto.ChaChaPoly

open LeanQbe.T

/-! ## 1. Constant-Time Tag Compare, Memory Zeroize, & Branchless Masking -/

/-- `ct_eq16(pa, pb) -> l`: branch-free 16-byte equality test returning `1` iff `pa[0..16) ==
pb[0..16)` and `0` otherwise (`0` conditional branches). -/
def ctEq16Body : Func [i64, i64] [i64] :=
  tqbe(%pa:l, %pb:l) -> l {
    %a0:l = load %pa
    %pa1:l = add %pa, 8
    %a1:l = load %pa1
    %b0:l = load %pb
    %pb1:l = add %pb, 8
    %b1:l = load %pb1
    %d0:l = xor %a0, %b0
    %d1:l = xor %a1, %b1
    %diff:l = or %d0, %d1
    %eq:b = ceql %diff, 0
    %res:l = select %eq, 1, 0
    ret %res
  }

def ctEq16Fn : Fn := ⟨"ct_eq16", [i64, i64], [i64], ctEq16Body⟩

/-- `memzero_bytes(buf, len)`: overwrite `buf[0..len)` with zero bytes (`len` is public). -/
def memzeroBytesBody : Func [i64, i64] [] :=
  tqbe(%buf:l, %len:l) -> () {
    %empty:b = ceql %len, 0
    jnz %empty, { ret }, {
      loop @lp(%i:l = 0) -> @done() {
        %p:l = add %buf, %i
        store (0:i8), %p
        %i1:l = add %i, 1
        %more:b = cultl %i1, %len
        jnz %more, continue @lp(%i1), break @done()
      }
      ret
    }
  }

def memzeroBytesFn : Fn := ⟨"memzero_bytes", [i64, i64], [], memzeroBytesBody⟩

/-- `ct_mask_bytes(buf, len, keep)`: branchlessly keep `buf[0..len)` when `keep = true` or zeroize
every byte when `keep = false` via `select` (`0` branches on `keep`). -/
def ctMaskBytesBody : Func [i64, i64, .bool] [] :=
  tqbe(%buf:l, %len:l, %keep:b) -> () {
    %mask:i8 = select %keep, 255, 0
    %empty:b = ceql %len, 0
    jnz %empty, { ret }, {
      loop @lp(%i:l = 0) -> @done() {
        %p:l = add %buf, %i
        %v:i8 = load %p
        %vm:i8 = and %v, %mask
        store %vm, %p
        %i1:l = add %i, 1
        %more:b = cultl %i1, %len
        jnz %more, continue @lp(%i1), break @done()
      }
      ret
    }
  }

def ctMaskBytesFn : Fn := ⟨"ct_mask_bytes", [i64, i64, .bool], [], ctMaskBytesBody⟩

/-! ## 2. Poly1305 2×64+2 Limb `umulw`/`addc` Kernel Functions -/

/-- Load and clamp 128-bit Poly1305 key `r = r0 + 2^64 * r1` plus precomputed `s1 = 5 * (r1 / 4)`.
-/
def poly1305ClampK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (key16 : V i64) (k : V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %r0_raw:l = load %key16
    %k8:l = add %key16, 8
    %r1_raw:l = load %k8
    %r0:l = and %r0_raw, imm ⟨poly1305ClampMask0⟩
    %r1:l = and %r1_raw, imm ⟨poly1305ClampMask1⟩
    %r1_q:l = shr %r1, 2
    %s1:l = add %r1, %r1_q
    ⟨k r0 r1 s1⟩
  }

/-- Single Poly1305 modular multiply-accumulate step in 2×64+2 limb radix-$2^{64}$ representation:
given `h = h0 + 2^64 * h1 + 2^128 * h2` (`h2 ≤ 4`) and block `m = m0 + 2^64 * m1 + 2^128 * m2`
(`m2 ≤ 1`), computes `(nh0, nh1, nh2)` with `nh2 ≤ 4` and
`nh0 + 2^64 * nh1 + 2^128 * nh2 ≡ (h + m) * r (mod 2^130 - 5)` using `4 umulw + 2 mul + addc`. -/
def poly1305StepK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (r0 r1 s1 h0 h1 h2 m0 m1 m2 : V i64)
    (k : V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %a0:l, %c0:b = addc %h0, %m0, false
    %a1:l, %c1:b = addc %h1, %m1, %c0
    %a2:l, %_:b  = addc %h2, %m2, %c1

    %t0_lo:l, %t0_hi:l = umulw %a0, %r0
    %t1_lo:l, %t1_hi:l = umulw %a1, %s1
    %d0_lo:l, %cd0:b   = addc %t0_lo, %t1_lo, false
    %d0_hi:l, %_:b     = addc %t0_hi, %t1_hi, %cd0

    %u0_lo:l, %u0_hi:l = umulw %a0, %r1
    %u1_lo:l, %u1_hi:l = umulw %a1, %r0
    %a2_s1:l           = mul %a2, %s1
    %v_lo:l, %cv0:b    = addc %u0_lo, %u1_lo, false
    %v_hi:l, %_:b      = addc %u0_hi, %u1_hi, %cv0
    %w_lo:l, %cw0:b    = addc %v_lo, %a2_s1, false
    %w_hi:l, %_:b      = addc %v_hi, 0, %cw0
    %d1_lo:l, %cd1:b   = addc %w_lo, %d0_hi, false
    %d1_hi:l, %_:b     = addc %w_hi, 0, %cd1

    %a2_r0:l = mul %a2, %r0
    %d2:l    = add %a2_r0, %d1_hi

    %q:l     = shr %d2, 2
    %rem:l   = and %d2, 3
    %q4:l    = shl %q, 2
    %fold:l  = add %q, %q4

    %nh0:l, %cf0:b = addc %d0_lo, %fold, false
    %nh1:l, %cf1:b = addc %d1_lo, 0, %cf0
    %nh2:l, %_:b   = addc %rem, 0, %cf1
    ⟨k nh0 nh1 nh2⟩
  }

/-- `poly1305_blocks(st24, ptr, nblocks, key16)`: in-register hot inner loop processing `nblocks`
contiguous 16-byte blocks from `ptr` into 3-limb accumulator `st24[0..24)` (`0` calls in loop). -/
def poly1305BlocksBody : Func [i64, i64, i64, i64] [] :=
  tqbe(%st24:l, %ptr:l, %nblocks:l, %key16:l) -> () {
    %zero_blk:b = ceql %nblocks, 0
    jnz %zero_blk, { ret }, {
      %r0:l, %r1:l, %s1:l <- poly1305ClampK(%key16)
      %h0_0:l = load %st24
      %st8:l = add %st24, 8
      %h1_0:l = load %st8
      %st16:l = add %st24, 16
      %h2_0:l = load %st16
      loop @lp(%cp:l = %ptr, %rem:l = %nblocks, %h0:l = %h0_0, %h1:l = %h1_0, %h2:l = %h2_0)
          -> @done(%oh0:l, %oh1:l, %oh2:l) {
        %m0:l = load %cp
        %cp8:l = add %cp, 8
        %m1:l = load %cp8
        %one:l = copy 1
        %nh0:l, %nh1:l, %nh2:l <- poly1305StepK(%r0, %r1, %s1, %h0, %h1, %h2, %m0, %m1, %one)
        %np:l = add %cp, 16
        %nrem:l = sub %rem, 1
        %more:b = cnel %nrem, 0
        jnz %more, continue @lp(%np, %nrem, %nh0, %nh1, %nh2), break @done(%nh0, %nh1, %nh2)
      }
      store %oh0, %st24
      store %oh1, %st8
      store %oh2, %st16
      ret
    }
  }

def poly1305BlocksFn : Fn :=
  ⟨"poly1305_blocks", [i64, i64, i64, i64], [], poly1305BlocksBody⟩

/-- `poly1305_step_block(st24, key16, m0, m1, m2)`: single 3-limb Poly1305 update on `st24[0..24)`
for partial tail or AEAD length blocks (`0` loops, `0` branches). -/
def poly1305StepBlockBody : Func [i64, i64, i64, i64, i64] [] :=
  tqbe(%st24:l, %key16:l, %m0:l, %m1:l, %m2:l) -> () {
    %r0:l, %r1:l, %s1:l <- poly1305ClampK(%key16)
    %h0:l = load %st24
    %st8:l = add %st24, 8
    %h1:l = load %st8
    %st16:l = add %st24, 16
    %h2:l = load %st16
    %nh0:l, %nh1:l, %nh2:l <- poly1305StepK(%r0, %r1, %s1, %h0, %h1, %h2, %m0, %m1, %m2)
    store %nh0, %st24
    store %nh1, %st8
    store %nh2, %st16
    ret
  }

def poly1305StepBlockFn : Fn :=
  ⟨"poly1305_step_block", [i64, i64, i64, i64, i64], [], poly1305StepBlockBody⟩

/-- `poly1305_horner_tail(ptr, rem, init0, out16)`: backward Horner byte loader for `ptr[0..rem)`
(`1 ≤ rem < 16`), writing `(m0, m1)` to `out16[0..16)`. -/
def poly1305HornerTailBody : Func [i64, i64, i64, i64] [] :=
  tqbe(%ptr:l, %rem:l, %init0:l, %out16:l) -> () {
    loop @tlp(%idx:l = %rem, %acc0:l = %init0, %acc1:l = 0) -> @tdone(%m0:l, %m1:l) {
      %km1:l = sub %idx, 1
      %bp:l = add %ptr, %km1
      %b8:i8 = load %bp
      %b64:l = zext %b8
      %hi_sh:l = shl %acc1, 8
      %lo_top:l = shr %acc0, 56
      %nacc1:l = or %hi_sh, %lo_top
      %lo_sh:l = shl %acc0, 8
      %nacc0:l = or %lo_sh, %b64
      %more:b = cnel %km1, 0
      jnz %more, continue @tlp(%km1, %nacc0, %nacc1), break @tdone(%nacc0, %nacc1)
    }
    store %m0, %out16
    %out8:l = add %out16, 8
    store %m1, %out8
    ret
  }

def poly1305HornerTailFn : Fn :=
  ⟨"poly1305_horner_tail", [i64, i64, i64, i64], [], poly1305HornerTailBody⟩

/-- `poly1305_finish(tag16, st24, key32)`: branchless mod-$(2^{130}-5)$ reduction (`+ 5` carry +
`select`) and `+ s` mod-$2^{128}$ tag serialization (`0` branches). -/
def poly1305FinishBody : Func [i64, i64, i64] [] :=
  tqbe(%tag16:l, %st24:l, %key32:l) -> () {
    %h0:l = load %st24
    %st8:l = add %st24, 8
    %h1:l = load %st8
    %st16:l = add %st24, 16
    %h2:l = load %st16
    %g0:l, %gc0:b = addc %h0, 5, false
    %g1:l, %gc1:b = addc %h1, 0, %gc0
    %g2:l, %_:b   = addc %h2, 0, %gc1
    %ge_p:b       = culel 4, %g2
    %f0:l         = select %ge_p, %g0, %h0
    %f1:l         = select %ge_p, %g1, %h1
    %ps0:l        = add %key32, 16
    %ps1:l        = add %key32, 24
    %s0:l         = load %ps0
    %s1_pad:l     = load %ps1
    %t0:l, %tc0:b = addc %f0, %s0, false
    %t1:l, %_:b   = addc %f1, %s1_pad, %tc0
    store %t0, %tag16
    %tag_hi:l     = add %tag16, 8
    store %t1, %tag_hi
    ret
  }

def poly1305FinishFn : Fn :=
  ⟨"poly1305_finish", [i64, i64, i64], [], poly1305FinishBody⟩

/-- `poly1305_feed_padded(ws72, ptr, len)`: feeds `seg || pad16(seg)` (`seg = ptr[0..len)`) into
`ws72` (`otk32 = ws72[0..32)`, `st24 = ws72[32..56)`, `tail16 = ws72[56..72)`). -/
def poly1305FeedPaddedBody : Func [i64, i64, i64] [] :=
  tqbe(%ws72:l, %ptr:l, %len:l) -> () {
    %st24:l = add %ws72, 32
    %tail16:l = add %ws72, 56
    %nblk:l = shr %len, 4
    call $poly1305_blocks(%st24, %ptr, %nblk, %ws72)
    %rem:l = and %len, 15
    %has_rem:b = cnel %rem, 0
    jnz %has_rem, {
      %off:l = shl %nblk, 4
      %tp:l = add %ptr, %off
      call $poly1305_horner_tail(%tp, %rem, (0:l), %tail16)
      %m0:l = load %tail16
      %t8:l = add %tail16, 8
      %m1:l = load %t8
      call $poly1305_step_block(%st24, %ws72, %m0, %m1, (1:l))
      ret
    }, { ret }
  }

def poly1305FeedPaddedFn : Fn :=
  ⟨"poly1305_feed_padded", [i64, i64, i64], [], poly1305FeedPaddedBody⟩

/-- `poly1305_aead_mac(tag16, ws72, aad, aad_len, ct, ct_len)`: streaming RFC 8439 §2.8 AEAD
Poly1305 MAC using `ws72[0..32)` as `otk32` and `ws72[32..72)` as 40-byte scratch. -/
def poly1305AeadMacBody : Func [i64, i64, i64, i64, i64, i64] [] :=
  tqbe(%tag16:l, %ws72:l, %aad:l, %aad_len:l, %ct:l, %ct_len:l) -> () {
    %st24:l = add %ws72, 32
    call $memzero_bytes(%st24, (24:l))
    call $poly1305_feed_padded(%ws72, %aad, %aad_len)
    call $poly1305_feed_padded(%ws72, %ct, %ct_len)
    call $poly1305_step_block(%st24, %ws72, %aad_len, %ct_len, (1:l))
    call $poly1305_finish(%tag16, %st24, %ws72)
    ret
  }

def poly1305AeadMacFn : Fn :=
  ⟨"poly1305_aead_mac", [i64, i64, i64, i64, i64, i64], [], poly1305AeadMacBody⟩

/-! ## 3. ChaCha20 Block & Stream XOR (`chacha_qr_mem`, `chacha20_block`, `chacha20_xor_core`) -/

/-- RFC 8439 §2.1 scalar 32-bit ChaCha20 quarter round. -/
def chachaQrK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (a b c d : V i32)
    (k : V i32 → V i32 → V i32 → V i32 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %a1:w = add %a, %b
    %d1:w = xor %d, %a1
    %d2:w = rotl %d1, 16
    %c1:w = add %c, %d2
    %b1:w = xor %b, %c1
    %b2:w = rotl %b1, 12
    %a2:w = add %a1, %b2
    %d3:w = xor %d2, %a2
    %d4:w = rotl %d3, 8
    %c2:w = add %c1, %d4
    %b3:w = xor %b2, %c2
    %b4:w = rotl %b3, 7
    ⟨k a2 b4 c2 d4⟩
  }

/-- `chacha_qr_mem(buf64, oa, ob, oc, od)`: in-place RFC 8439 §2.1 ChaCha20 quarter round on the
four 32-bit state words at byte offsets `(oa, ob, oc, od)` inside `buf64[0..64)`. -/
def chachaQrMemBody : Func [i64, i64, i64, i64, i64] [] :=
  tqbe(%buf:l, %oa:l, %ob:l, %oc:l, %od:l) -> () {
    %pa:l = add %buf, %oa
    %pb:l = add %buf, %ob
    %pc:l = add %buf, %oc
    %pd:l = add %buf, %od
    %a0:w = load %pa
    %b0:w = load %pb
    %c0:w = load %pc
    %d0:w = load %pd
    %a2:w, %b4:w, %c2:w, %d4:w <- chachaQrK(%a0, %b0, %c0, %d0)
    store %a2, %pa
    store %b4, %pb
    store %c2, %pc
    store %d4, %pd
    ret
  }

def chachaQrMemFn : Fn :=
  ⟨"chacha_qr_mem", [i64, i64, i64, i64, i64], [], chachaQrMemBody⟩

/-- Helper adding `valW` into 32-bit word at `buf64 + off`. -/
def addWordAtK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (buf64 : V i64) (off : BitVec 64) (valW : V i32) (k : Expr V L rs) : Expr V L rs :=
  tqbe {
    %p:l = add %buf64, imm ⟨off⟩
    %cur:w = load %p
    %sum:w = add %cur, %valW
    store %sum, %p
    ⟨k⟩
  }

/-- Setup phase of `chacha20_block`: stores constants, 8 key words, `ctr`, and 3 nonce words. -/
def chacha20BlockSetupK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (out64 key32 : V i64) (ctr : V i32) (nonce12 : V i64) (k : Expr V L rs) : Expr V L rs :=
  tqbe {
    store (0x61707865:w), %out64
    %p1:l = add %out64, 4
    store (0x3320646e:w), %p1
    %p2:l = add %out64, 8
    store (0x79622d32:w), %p2
    %p3:l = add %out64, 12
    store (0x6b206574:w), %p3

    loop @klp(%ki:l = 0) -> @kdone() {
      %ks:l = add %key32, %ki
      %kd0:l = add %out64, 16
      %kd:l = add %kd0, %ki
      %kw:w = load %ks
      store %kw, %kd
      %ki1:l = add %ki, 4
      %kmore:b = cultl %ki1, 32
      jnz %kmore, continue @klp(%ki1), break @kdone()
    }

    %p12:l = add %out64, 48
    store %ctr, %p12
    %n0:w = load %nonce12
    %np1:l = add %nonce12, 4
    %n1:w = load %np1
    %np2:l = add %nonce12, 8
    %n2:w = load %np2
    %p13:l = add %out64, 52
    store %n0, %p13
    %p14:l = add %out64, 56
    store %n1, %p14
    %p15:l = add %out64, 60
    store %n2, %p15
    ⟨k⟩
  }

/-- 20-round (10 double-round) ChaCha20 core loop over `out64[0..64)`. -/
def chacha20BlockRoundsK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (out64 : V i64) (k : Expr V L rs) : Expr V L rs :=
  tqbe {
    loop @lp(%cnt:w = 10) -> @done() {
      call $chacha_qr_mem(%out64, (0:l),  (16:l), (32:l), (48:l))
      call $chacha_qr_mem(%out64, (4:l),  (20:l), (36:l), (52:l))
      call $chacha_qr_mem(%out64, (8:l),  (24:l), (40:l), (56:l))
      call $chacha_qr_mem(%out64, (12:l), (28:l), (44:l), (60:l))
      call $chacha_qr_mem(%out64, (0:l),  (20:l), (40:l), (60:l))
      call $chacha_qr_mem(%out64, (4:l),  (24:l), (44:l), (48:l))
      call $chacha_qr_mem(%out64, (8:l),  (28:l), (32:l), (52:l))
      call $chacha_qr_mem(%out64, (12:l), (16:l), (36:l), (56:l))
      %cnt1:w = sub %cnt, 1
      %more:b = cnew %cnt1, 0
      jnz %more, continue @lp(%cnt1), break @done()
    }
    ⟨k⟩
  }

/-- Feedforward phase of `chacha20_block`: adds initial state words back into `out64[0..64)`. -/
def chacha20BlockFeedforwardK {V : Ty → Type} {L : List Ty → Type}
    (out64 key32 : V i64) (ctr : V i32) (nonce12 : V i64) : Expr V L [] :=
  tqbe {
    %c0:w = copy 0x61707865
    %c1:w = copy 0x3320646e
    %c2:w = copy 0x79622d32
    %c3:w = copy 0x6b206574
    use addWordAtK(%out64, ⟨0#64⟩,  %c0)
    use addWordAtK(%out64, ⟨4#64⟩,  %c1)
    use addWordAtK(%out64, ⟨8#64⟩,  %c2)
    use addWordAtK(%out64, ⟨12#64⟩, %c3)

    loop @aklp(%ai:l = 0) -> @akdone() {
      %aks:l = add %key32, %ai
      %akd0:l = add %out64, 16
      %akd:l = add %akd0, %ai
      %akw:w = load %aks
      %curw:w = load %akd
      %sumw:w = add %curw, %akw
      store %sumw, %akd
      %ai1:l = add %ai, 4
      %amore:b = cultl %ai1, 32
      jnz %amore, continue @aklp(%ai1), break @akdone()
    }

    use addWordAtK(%out64, ⟨48#64⟩, %ctr)
    %fn0:w = load %nonce12
    %fnp1:l = add %nonce12, 4
    %fn1:w = load %fnp1
    %fnp2:l = add %nonce12, 8
    %fn2:w = load %fnp2
    use addWordAtK(%out64, ⟨52#64⟩, %fn0)
    use addWordAtK(%out64, ⟨56#64⟩, %fn1)
    use addWordAtK(%out64, ⟨60#64⟩, %fn2)
    ret
  }

/-- `chacha20_block(out64, key32, ctr, nonce12)`: RFC 8439 §2.3 64-byte keystream block. -/
def chacha20BlockBody : Func [i64, i64, i32, i64] [] :=
  tqbe(%out64:l, %key32:l, %ctr:w, %nonce12:l) -> () {
    use chacha20BlockSetupK(%out64, %key32, %ctr, %nonce12)
    use chacha20BlockRoundsK(%out64)
    ⟨chacha20BlockFeedforwardK out64 key32 ctr nonce12⟩
  }

def chacha20BlockFn : Fn := ⟨"chacha20_block", [i64, i64, i32, i64], [], chacha20BlockBody⟩

/-- Scalar `< 64`-byte tail XOR helper for `chacha20_xor_core`. -/
def chacha20XorTailK {V : Ty → Type} {L : List Ty → Type}
    (rop rip rlen : V i64) (rctr : V i32) (ks64 kn44 nonce12 : V i64) : Expr V L [] :=
  tqbe {
    %has_rem:b = cnel %rlen, 0
    jnz %has_rem, {
      call $chacha20_block(%ks64, %kn44, %rctr, %nonce12)
      loop @tlp(%i:l = 0) -> @tdone() {
        %pi:l = add %rip, %i
        %pk:l = add %ks64, %i
        %po:l = add %rop, %i
        %bi:i8 = load %pi
        %ki:i8 = load %pk
        %xi:i8 = xor %bi, %ki
        store %xi, %po
        %i1:l = add %i, 1
        %more_t:b = cultl %i1, %rlen
        jnz %more_t, continue @tlp(%i1), break @tdone()
      }
      ret
    }, { ret }
  }

/-- Single 64-byte block (`8 × i64`) XOR helper for `chacha20_xor_core`. -/
def chacha20XorBlock64K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (cop ks64 cip kn44 nonce12 : V i64) (cctr : V i32) (k : Expr V L rs) : Expr V L rs :=
  tqbe {
    call $chacha20_block(%ks64, %kn44, %cctr, %nonce12)
    loop @wlp(%j:l = 0) -> @wdone() {
      %wip:l = add %cip, %j
      %wkp:l = add %ks64, %j
      %wop:l = add %cop, %j
      %wv:l = load %wip
      %wk:l = load %wkp
      %wx:l = xor %wv, %wk
      store %wx, %wop
      %j1:l = add %j, 8
      %wmore:b = cultl %j1, 64
      jnz %wmore, continue @wlp(%j1), break @wdone()
    }
    ⟨k⟩
  }

/-- `chacha20_xor_core(out, ks64, inp, len, kn44, ctr0)`: RFC 8439 §2.4 stream XOR using
`kn44[0..32)` as `key32`, `kn44[32..44)` as `nonce12`, `8 × i64` word loop for full 64-byte
blocks, and byte loop for any `< 64`-byte tail. -/
def chacha20XorCoreBody : Func [i64, i64, i64, i64, i64, i32] [] :=
  tqbe(%out:l, %ks64:l, %inp:l, %len:l, %kn44:l, %ctr0:w) -> () {
    %nonce12:l = add %kn44, 32
    @tail(%rop:l, %rip:l, %rlen:l, %rctr:w) {
      ⟨chacha20XorTailK rop rip rlen rctr ks64 kn44 nonce12⟩
    }
    %has64:b = culel 64, %len
    jnz %has64, {
      loop @blp(%cop:l = %out, %cip:l = %inp, %clen:l = %len, %cctr:w = %ctr0)
          -> @bdone(%nop:l, %nip:l, %nlen:l, %nctr:w) {
        use chacha20XorBlock64K(%cop, %ks64, %cip, %kn44, %nonce12, %cctr)
        %cop1:l = add %cop, 64
        %cip1:l = add %cip, 64
        %clen1:l = sub %clen, 64
        %cctr1:w = add %cctr, 1
        %more_b:b = culel 64, %clen1
        jnz %more_b,
          continue @blp(%cop1, %cip1, %clen1, %cctr1),
          break @bdone(%cop1, %cip1, %clen1, %cctr1)
      }
      jmp @tail(%nop, %nip, %nlen, %nctr)
    }, @tail(%out, %inp, %len, %ctr0)
  }

def chacha20XorCoreFn : Fn :=
  ⟨"chacha20_xor_core", [i64, i64, i64, i64, i64, i32], [], chacha20XorCoreBody⟩

/-! ## 4. Exported Byte-Buffer C ABI Entry Points (`≤ 6` Register Args Each) -/

/-- `poly1305_mac(tag_ws56, key32, key_len, msg, msg_len) -> l`:
validates `key_len == 32`, uses `tag_ws56[0..16)` for output tag and `tag_ws56[16..56)` as
40-byte scratch (zeroed before and wiped after!), returns `1` (`0` if `key_len != 32`). -/
def poly1305MacBody : Func [i64, i64, i64, i64, i64] [i64] :=
  tqbe(%tag_ws:l, %key32:l, %key_len:l, %msg:l, %msg_len:l) -> l {
    %ok:b = ceql %key_len, 32
    jnz %ok, {
      %st24:l = add %tag_ws, 16
      %tail16:l = add %tag_ws, 40
      call $memzero_bytes(%st24, (24:l))
      %nblk:l = shr %msg_len, 4
      call $poly1305_blocks(%st24, %msg, %nblk, %key32)
      %rem:l = and %msg_len, 15
      %has_rem:b = cnel %rem, 0
      jnz %has_rem, {
        %off:l = shl %nblk, 4
        %tp:l = add %msg, %off
        call $poly1305_horner_tail(%tp, %rem, (1:l), %tail16)
        %m0:l = load %tail16
        %t8:l = add %tail16, 8
        %m1:l = load %t8
        call $poly1305_step_block(%st24, %key32, %m0, %m1, (0:l))
        call $poly1305_finish(%tag_ws, %st24, %key32)
        call $memzero_bytes(%st24, (40:l))
        ret 1
      }, {
        call $poly1305_finish(%tag_ws, %st24, %key32)
        call $memzero_bytes(%st24, (40:l))
        ret 1
      }
    }, { ret 0 }
  }

def poly1305MacFn : Fn :=
  ⟨"poly1305_mac", [i64, i64, i64, i64, i64], [i64], poly1305MacBody⟩

/-- `chacha20_xor(out, ks64, key_nonce_ctr48, knc_len, inp, len) -> l`:
validates `knc_len == 48` (`key32 || nonce12 || ctr_le32`), XORs ChaCha20 keystream into
`out[0..len)`, wipes `ks64[0..64)`, and returns `1`. -/
def chacha20XorBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%out:l, %ks64:l, %knc48:l, %knc_len:l, %inp:l, %len:l) -> l {
    %ok:b = ceql %knc_len, 48
    jnz %ok, {
      %p_ctr:l = add %knc48, 44
      %ctr0:w = load %p_ctr
      call $chacha20_xor_core(%out, %ks64, %inp, %len, %knc48, %ctr0)
      call $memzero_bytes(%ks64, (64:l))
      ret 1
    }, { ret 0 }
  }

def chacha20XorFn : Fn :=
  ⟨"chacha20_xor", [i64, i64, i64, i64, i64, i64], [i64], chacha20XorBody⟩

/-- `aead_chacha20_poly1305_seal(out_ws, key_nonce44, aad, aad_len, pt, pt_len) -> l`:
RFC 8439 §2.8 authenticated encryption (`out_ws` size = `pt_len + 88`):
- Rejects `pt_len > 274877906880` (`(2^32 - 1) * 64`, `ret 0`, public length guard against 32-bit
  block counter wraparound onto Poly1305 OTK block `0`).
- `out_ws[0 .. pt_len)` receives `ciphertext` (`counter = 1`)
- `out_ws[pt_len .. pt_len + 16)` receives 16-byte Poly1305 `tag`
- `out_ws[pt_len + 16 .. pt_len + 88)` is 72-byte keystream / OTK / Poly1305 workspace, wiped
  to zero before returning `1`. -/
def aeadSealBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%out_ws:l, %kn44:l, %aad:l, %aad_len:l, %pt:l, %pt_len:l) -> l {
    %too_long:b = cugtl %pt_len, 274877906880
    jnz %too_long, { ret 0 }, {
      %tag_p:l = add %out_ws, %pt_len
      %ws72:l = add %tag_p, 16
      %nonce12:l = add %kn44, 32
      call $chacha20_xor_core(%out_ws, %ws72, %pt, %pt_len, %kn44, (1:w))
      call $chacha20_block(%ws72, %kn44, (0:w), %nonce12)
      call $poly1305_aead_mac(%tag_p, %ws72, %aad, %aad_len, %out_ws, %pt_len)
      call $memzero_bytes(%ws72, (72:l))
      ret 1
    }
  }

def aeadSealFn : Fn :=
  ⟨"aead_chacha20_poly1305_seal", [i64, i64, i64, i64, i64, i64], [i64], aeadSealBody⟩

/-- `aead_chacha20_poly1305_open(out_ws, key_nonce44, aad, aad_len, ct_tag, ct_tag_len) -> l`:
RFC 8439 §2.8 constant-time authenticated decryption (`out_ws` size = `ct_len + 88`):
- Rejects `ct_tag_len < 16` or `ct_len = ct_tag_len - 16 > 274877906880` (`ret 0`, public length
  check preventing 32-bit block counter wraparound onto Poly1305 OTK block `0`).
- For `ct_len = ct_tag_len - 16`, uses `ws72 = out_ws + ct_len` (`72` B) and
  `calc_tag16 = out_ws + ct_len + 72` (`16` B).
- Computes `otk` (`counter = 0`) and expected Poly1305 tag into `calc_tag16`.
- Verifies tag via branchless `ct_eq16(ct_tag + ct_len, calc_tag16) -> ok`.
- Decrypts `ct_tag[0..ct_len)` into `out_ws[0..ct_len)` (`counter = 1`) and branchlessly masks
  `out_ws[0..ct_len)` via `ct_mask_bytes(out_ws, ct_len, ok == 1)` (`0` branches on tag!).
- Wipes the 88-byte workspace (`ws72` + `calc_tag16`) and returns `ok` (`1` valid, `0` reject). -/
def aeadOpenBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%out_ws:l, %kn44:l, %aad:l, %aad_len:l, %ct_tag:l, %ct_tag_len:l) -> l {
    %too_short:b = cultl %ct_tag_len, 16
    jnz %too_short, { ret 0 }, {
      %ct_len:l = sub %ct_tag_len, 16
      %too_long:b = cugtl %ct_len, 274877906880
      jnz %too_long, { ret 0 }, {
        %tag_in:l = add %ct_tag, %ct_len
        %ws72:l = add %out_ws, %ct_len
        %calc_tag:l = add %ws72, 72
        %nonce12:l = add %kn44, 32
        call $chacha20_block(%ws72, %kn44, (0:w), %nonce12)
        call $poly1305_aead_mac(%calc_tag, %ws72, %aad, %aad_len, %ct_tag, %ct_len)
        %ok:l = call $ct_eq16(%tag_in, %calc_tag)
        call $chacha20_xor_core(%out_ws, %ws72, %ct_tag, %ct_len, %kn44, (1:w))
        %keep:b = ceql %ok, 1
        call $ct_mask_bytes(%out_ws, %ct_len, %keep)
        call $memzero_bytes(%ws72, (88:l))
        ret %ok
      }
    }
  }

def aeadOpenFn : Fn :=
  ⟨"aead_chacha20_poly1305_open", [i64, i64, i64, i64, i64, i64], [i64], aeadOpenBody⟩

/-! ## 5. Complete Topological `Module` Bundle (`chaChaPolyMod`) -/

/-- Complete 16-function verified ChaCha20-Poly1305 QBE module in callee-first order. -/
def chaChaPolyFns : List Fn :=
  [ ctEq16Fn
  , memzeroBytesFn
  , ctMaskBytesFn
  , poly1305BlocksFn
  , poly1305StepBlockFn
  , poly1305HornerTailFn
  , poly1305FinishFn
  , poly1305FeedPaddedFn
  , poly1305AeadMacFn
  , chachaQrMemFn
  , chacha20BlockFn
  , chacha20XorCoreFn
  , poly1305MacFn
  , chacha20XorFn
  , aeadSealFn
  , aeadOpenFn ]

def chaChaPolyMod : Module := ⟨chaChaPolyFns, [], [], []⟩

end LeanQbe.T.Examples.Crypto.ChaChaPoly
