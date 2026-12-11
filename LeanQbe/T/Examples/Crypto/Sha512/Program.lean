/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Crypto.Sha512.Spec

/-!
# Verified Constant-Time FIPS 180-4 SHA-512 & RFC 2104 HMAC-SHA512 Program (`Sha512.Program`)

Branch-free, DOIT-safe (`0` division/remainder/float, `0` secret-dependent branches or memory
addresses) `tqbe` IR functions (all `≤ 6` register arguments, `0` externs, `0` exits):
* `sha512_init_k(kptr)`: writes the 80 FIPS 180-4 64-bit constants `K512` into `u64 kptr[80]`.
* `sha512_init_iv(st)`: initializes `u64 st[8]` with the FIPS 180-4 SHA-512 IV.
* `sha512_store_be(out, st)`: serializes `u64 st[8]` as 64 big-endian bytes into `out[0..63]` via
  `bswap i64`.
* `sha512_compress_w(st, blk, kptr, wptr)`: dual-loop 9-register SHA-512 compression using 64-bit
  `rotr`, `bswap`, and rolling `u64 wptr[16]` message schedule.
* `sha512_compress(st, blk, work)`: standalone compression (`work` ≥ 768 bytes).
* `sha512_compress_blocks(st, msg, nblocks, kptr, wptr)`: streams `nblocks` full 128-byte blocks.
* `sha512_finalize_tail(st, tail, tail_len, total_bytes, kptr, work256)`: FIPS 180-4 tail padding +
  1-or-2 final block compressions (`work256` ≥ 256 bytes).
* `sha512_hash_k(out, msg, msg_len, kptr, work320)`: full SHA-512 reusing pre-loaded `kptr`.
* `sha512_hash(out, msg, msg_len, work)`: standalone SHA-512 (`work` ≥ 960 bytes).
* `hmac_sha512(out, key, key_len, msg, msg_len, work)`: streaming RFC 2104 HMAC-SHA512
  (`work` ≥ 1152 bytes).
* `hkdf_extract_sha512(prk, salt, salt_len, ikm, ikm_len, work)`: RFC 5869 §2.2 HKDF-Extract.
* `sha512_fi_exec(p1, len1, p2, len2, po, n)`: canonical 6-arg `base = 0` `FastInterp` entrypoint.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Crypto.Sha512

open LeanQbe.T
open LeanQbe.T.Examples.Crypto.Sha512.Spec

/-! ## 1. Constant-Time O(1)-Kernel Constants & Layout Constants -/

/-- Direct pattern-matched FIPS 180-4 round constants `K512` (O(1) kernel reduction). -/
def k512Imm : Nat → BitVec 64
  | 0  => 0x428a2f98d728ae22#64 | 1  => 0x7137449123ef65cd#64
  | 2  => 0xb5c0fbcfec4d3b2f#64 | 3  => 0xe9b5dba58189dbbc#64
  | 4  => 0x3956c25bf348b538#64 | 5  => 0x59f111f1b605d019#64
  | 6  => 0x923f82a4af194f9b#64 | 7  => 0xab1c5ed5da6d8118#64
  | 8  => 0xd807aa98a3030242#64 | 9  => 0x12835b0145706fbe#64
  | 10 => 0x243185be4ee4b28c#64 | 11 => 0x550c7dc3d5ffb4e2#64
  | 12 => 0x72be5d74f27b896f#64 | 13 => 0x80deb1fe3b1696b1#64
  | 14 => 0x9bdc06a725c71235#64 | 15 => 0xc19bf174cf692694#64
  | 16 => 0xe49b69c19ef14ad2#64 | 17 => 0xefbe4786384f25e3#64
  | 18 => 0x0fc19dc68b8cd5b5#64 | 19 => 0x240ca1cc77ac9c65#64
  | 20 => 0x2de92c6f592b0275#64 | 21 => 0x4a7484aa6ea6e483#64
  | 22 => 0x5cb0a9dcbd41fbd4#64 | 23 => 0x76f988da831153b5#64
  | 24 => 0x983e5152ee66dfab#64 | 25 => 0xa831c66d2db43210#64
  | 26 => 0xb00327c898fb213f#64 | 27 => 0xbf597fc7beef0ee4#64
  | 28 => 0xc6e00bf33da88fc2#64 | 29 => 0xd5a79147930aa725#64
  | 30 => 0x06ca6351e003826f#64 | 31 => 0x142929670a0e6e70#64
  | 32 => 0x27b70a8546d22ffc#64 | 33 => 0x2e1b21385c26c926#64
  | 34 => 0x4d2c6dfc5ac42aed#64 | 35 => 0x53380d139d95b3df#64
  | 36 => 0x650a73548baf63de#64 | 37 => 0x766a0abb3c77b2a8#64
  | 38 => 0x81c2c92e47edaee6#64 | 39 => 0x92722c851482353b#64
  | 40 => 0xa2bfe8a14cf10364#64 | 41 => 0xa81a664bbc423001#64
  | 42 => 0xc24b8b70d0f89791#64 | 43 => 0xc76c51a30654be30#64
  | 44 => 0xd192e819d6ef5218#64 | 45 => 0xd69906245565a910#64
  | 46 => 0xf40e35855771202a#64 | 47 => 0x106aa07032bbd1b8#64
  | 48 => 0x19a4c116b8d2d0c8#64 | 49 => 0x1e376c085141ab53#64
  | 50 => 0x2748774cdf8eeb99#64 | 51 => 0x34b0bcb5e19b48a8#64
  | 52 => 0x391c0cb3c5c95a63#64 | 53 => 0x4ed8aa4ae3418acb#64
  | 54 => 0x5b9cca4f7763e373#64 | 55 => 0x682e6ff3d6b2b8a3#64
  | 56 => 0x748f82ee5defb2fc#64 | 57 => 0x78a5636f43172f60#64
  | 58 => 0x84c87814a1f0ab72#64 | 59 => 0x8cc702081a6439ec#64
  | 60 => 0x90befffa23631e28#64 | 61 => 0xa4506cebde82bde9#64
  | 62 => 0xbef9a3f7b2c67915#64 | 63 => 0xc67178f2e372532b#64
  | 64 => 0xca273eceea26619c#64 | 65 => 0xd186b8c721c0c207#64
  | 66 => 0xeada7dd6cde0eb1e#64 | 67 => 0xf57d4f7fee6ed178#64
  | 68 => 0x06f067aa72176fba#64 | 69 => 0x0a637dc5a2c898a6#64
  | 70 => 0x113f9804bef90dae#64 | 71 => 0x1b710b35131c471b#64
  | 72 => 0x28db77f523047d84#64 | 73 => 0x32caab7b40c72493#64
  | 74 => 0x3c9ebe0a15c9bebc#64 | 75 => 0x431d67c49c100d4c#64
  | 76 => 0x4cc5d4becb3e42b6#64 | 77 => 0x597f299cfc657e2a#64
  | 78 => 0x5fcb6fab3ad6faec#64 | 79 => 0x6c44198c4a475817#64
  | _  => 0#64

/-- `8` repeated `0x36` ipad bytes packed as a `BitVec 64`. -/
def ipadWord64 : BitVec 64 := 0x3636363636363636#64

/-- `8` repeated `0x5c` opad bytes packed as a `BitVec 64`. -/
def opadWord64 : BitVec 64 := 0x5c5c5c5c5c5c5c5c#64

/-- Workspace sizes required by exported procedures. -/
def compressWorkBytes : Nat := 768
def hashWorkBytes : Nat := 960
def hmacWorkBytes : Nat := 1152
def fiMinOutBytes : Nat := 1216
def maxMsgBytes : Nat := 2 ^ 56

/-! ## 2. PHOAS Code Fragments (`round`, `initK`, `zeroU64`, `xorPad`, `copyBytes`) -/

/-- Branch-free single SHA-512 round using 64-bit `rotr`, `Ch`, and `Maj`. -/
def sha512Round1K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (a b c d e f g h kt wt : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → Expr V L rs) :
    Expr V L rs :=
  tqbe {
    %e14:l = rotr %e, 14
    %e18:l = rotr %e, 18
    %e41:l = rotr %e, 41
    %s1a:l = xor %e14, %e18
    %s1:l  = xor %s1a, %e41
    %fg:l  = xor %f, %g
    %efg:l = and %e, %fg
    %ch:l  = xor %g, %efg
    %t1a:l = add %h, %s1
    %t1b:l = add %t1a, %ch
    %t1c:l = add %t1b, %kt
    %t1:l  = add %t1c, %wt
    %a28:l = rotr %a, 28
    %a34:l = rotr %a, 34
    %a39:l = rotr %a, 39
    %s0a:l = xor %a28, %a34
    %s0:l  = xor %s0a, %a39
    %ab:l  = and %a, %b
    %axb:l = xor %a, %b
    %cx:l  = and %c, %axb
    %maj:l = xor %ab, %cx
    %t2:l  = add %s0, %maj
    %nd:l  = add %d, %t1
    %na:l  = add %t1, %t2
    ⟨k na a b c nd e f g⟩
  }

/-- Structural emitter writing `n` `K512` constants into `kptr` starting at index `t`. -/
def initKRangeK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (kptr : V i64) : Nat → Nat → Expr V L rs → Expr V L rs
  | 0, _, k => k
  | n + 1, t, k =>
    let off := BitVec.ofNat 64 (8 * t)
    .let_ (op2 (.add i64) (.var kptr) (.imm off)) fun (p, ()) =>
      .store (t := i64) (.imm (k512Imm t)) (.var p) (initKRangeK kptr n (t + 1) k)

/-- Zero `count` `u64` words at `dst` (`8 * count` bytes) via a counted loop. -/
def zeroU64K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (dst : V i64) (count : BitVec 64) (k : Expr V L rs) : Expr V L rs :=
  tqbe {
    loop @zlp(%i:l = 0) {
      %c:b = cultl %i, imm ⟨count⟩
      jnz %c, {
        %off:l = shl %i, 3
        %p:l = add %dst, %off
        store 0:l, %p
        %ni:l = add %i, 1
        continue @zlp(%ni)
      }, { break }
    }
    ⟨k⟩
  }

/-- Copy `n` raw bytes from `src` to `dst` in deterministic length-only order. -/
def copyBytesK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (dst src n : V i64) (k : Expr V L rs) : Expr V L rs :=
  tqbe {
    loop @clp(%i:l = 0) {
      %c:b = cultl %i, %n
      jnz %c, {
        %sp:l = add %src, %i
        %b:i8 = load %sp
        %dp:l = add %dst, %i
        store %b, %dp
        %ni:l = add %i, 1
        continue @clp(%ni)
      }, { break }
    }
    ⟨k⟩
  }

/-- XOR `16` `u64` words (`128` bytes) from `src` with 64-bit `padWord` into `dst`. -/
def xorPadBlockK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (dst src : V i64) (padWord : BitVec 64) (k : Expr V L rs) : Expr V L rs :=
  tqbe {
    loop @xlp(%i:l = 0) {
      %c:b = cultl %i, 16
      jnz %c, {
        %off:l = shl %i, 3
        %sp:l = add %src, %off
        %v:l = load %sp
        %xv:l = xor %v, imm ⟨padWord⟩
        %dp:l = add %dst, %off
        store %xv, %dp
        %ni:l = add %i, 1
        continue @xlp(%ni)
      }, { break }
    }
    ⟨k⟩
  }

/-! ## 3. Core FIPS 180-4 & RFC 2104 Procedures -/

/-- `sha512_init_k(kptr)`: populate `u64 kptr[80]` with `K512[0..79]`. -/
def sha512InitKFn : Fn :=
  ⟨"sha512_init_k", [i64], [], fun _ _ (kptr, ()) =>
    initKRangeK kptr 80 0 (.ret ())⟩

/-- `sha512_init_iv(st)`: store FIPS 180-4 SHA-512 IV words into `u64 st[8]`. -/
def sha512InitIvFn : Fn :=
  tqbe $sha512_init_iv(%st:l) -> () {
    store l imm ⟨initState512.h0⟩, %st
    %p1:l = add %st, 8
    store l imm ⟨initState512.h1⟩, %p1
    %p2:l = add %st, 16
    store l imm ⟨initState512.h2⟩, %p2
    %p3:l = add %st, 24
    store l imm ⟨initState512.h3⟩, %p3
    %p4:l = add %st, 32
    store l imm ⟨initState512.h4⟩, %p4
    %p5:l = add %st, 40
    store l imm ⟨initState512.h5⟩, %p5
    %p6:l = add %st, 48
    store l imm ⟨initState512.h6⟩, %p6
    %p7:l = add %st, 56
    store l imm ⟨initState512.h7⟩, %p7
    ret
  }

/-- `sha512_store_be(out, st)`: write 8 big-endian words from `u64 st[8]` into `u8 out[64]`. -/
def sha512StoreBeFn : Fn :=
  tqbe $sha512_store_be(%out:l, %st:l) -> () {
    loop @slp(%i:l = 0) {
      %c:b = cultl %i, 8
      jnz %c, {
        %off:l = shl %i, 3
        %sp:l = add %st, %off
        %v:l = load %sp
        %bv:l = bswap %v
        %dp:l = add %out, %off
        store %bv, %dp
        %ni:l = add %i, 1
        continue @slp(%ni)
      }, { break }
    }
    ret
  }

/-- `sha512_compress_w(st, blk, kptr, wptr)`: compress one 128-byte block into `u64 st[8]`. -/
def sha512CompressWFn : Fn :=
  tqbe $sha512_compress_w(%st:l, %blk:l, %kptr:l, %wptr:l) -> () {
    %h0:l = load %st
    %p1:l = add %st, 8
    %h1:l = load %p1
    %p2:l = add %st, 16
    %h2:l = load %p2
    %p3:l = add %st, 24
    %h3:l = load %p3
    %p4:l = add %st, 32
    %h4:l = load %p4
    %p5:l = add %st, 40
    %h5:l = load %p5
    %p6:l = add %st, 48
    %h6:l = load %p6
    %p7:l = add %st, 56
    %h7:l = load %p7
    loop @lp1(%t:l = 0,
        %a:l = %h0, %b:l = %h1, %c:l = %h2, %d:l = %h3,
        %e:l = %h4, %f:l = %h5, %g:l = %h6, %h:l = %h7)
        -> @mid(%ma:l, %mb:l, %mc:l, %md:l, %me:l, %mf:l, %mg:l, %mh:l) {
      %off:l = shl %t, 3
      %bp:l = add %blk, %off
      %rw:l = load %bp
      %wt:l = bswap %rw
      %wp:l = add %wptr, %off
      store %wt, %wp
      %kp:l = add %kptr, %off
      %kt:l = load %kp
      %na:l, %nb:l, %nc:l, %nd:l, %ne:l, %nf:l, %ng:l, %nh:l <-
        sha512Round1K(%a, %b, %c, %d, %e, %f, %g, %h, %kt, %wt)
      %t1:l = add %t, 1
      %more:b = cultl %t1, 16
      jnz %more,
        continue @lp1(%t1, %na, %nb, %nc, %nd, %ne, %nf, %ng, %nh),
        break @mid(%na, %nb, %nc, %nd, %ne, %nf, %ng, %nh)
    }
    loop @lp2(%t:l = 16,
        %a:l = %ma, %b:l = %mb, %c:l = %mc, %d:l = %md,
        %e:l = %me, %f:l = %mf, %g:l = %mg, %h:l = %mh)
        -> @done(%oa:l, %ob:l, %oc:l, %od:l, %oe:l, %of_:l, %og:l, %oh:l) {
      %s0i:l = and %t, 15
      %o0:l = shl %s0i, 3
      %p0:l = add %wptr, %o0
      %w0:l = load %p0
      %t1i:l = add %t, 1
      %s1i:l = and %t1i, 15
      %o1_:l = shl %s1i, 3
      %p1_:l = add %wptr, %o1_
      %w1:l = load %p1_
      %t9i:l = add %t, 9
      %s9i:l = and %t9i, 15
      %o9:l = shl %s9i, 3
      %p9:l = add %wptr, %o9
      %w9:l = load %p9
      %t14i:l = add %t, 14
      %s14i:l = and %t14i, 15
      %o14:l = shl %s14i, 3
      %p14:l = add %wptr, %o14
      %w14:l = load %p14
      %x1:l = rotr %w1, 1
      %x8:l = rotr %w1, 8
      %x7:l = lshr %w1, 7
      %s0a:l = xor %x1, %x8
      %s0:l  = xor %s0a, %x7
      %y19:l = rotr %w14, 19
      %y61:l = rotr %w14, 61
      %y6:l  = lshr %w14, 6
      %s1a:l = xor %y19, %y61
      %s1:l  = xor %s1a, %y6
      %u0:l = add %w0, %s0
      %u1:l = add %u0, %w9
      %nw:l = add %u1, %s1
      store %nw, %p0
      %koff:l = shl %t, 3
      %kp:l = add %kptr, %koff
      %kt:l = load %kp
      %na:l, %nb:l, %nc:l, %nd:l, %ne:l, %nf:l, %ng:l, %nh:l <-
        sha512Round1K(%a, %b, %c, %d, %e, %f, %g, %h, %kt, %nw)
      %t1:l = add %t, 1
      %more:b = cultl %t1, 80
      jnz %more,
        continue @lp2(%t1, %na, %nb, %nc, %nd, %ne, %nf, %ng, %nh),
        break @done(%na, %nb, %nc, %nd, %ne, %nf, %ng, %nh)
    }
    %z0:l = add %h0, %oa
    store %z0, %st
    %q1:l = add %st, 8
    %z1:l = add %h1, %ob
    store %z1, %q1
    %q2:l = add %st, 16
    %z2:l = add %h2, %oc
    store %z2, %q2
    %q3:l = add %st, 24
    %z3:l = add %h3, %od
    store %z3, %q3
    %q4:l = add %st, 32
    %z4:l = add %h4, %oe
    store %z4, %q4
    %q5:l = add %st, 40
    %z5:l = add %h5, %of_
    store %z5, %q5
    %q6:l = add %st, 48
    %z6:l = add %h6, %og
    store %z6, %q6
    %q7:l = add %st, 56
    %z7:l = add %h7, %oh
    store %z7, %q7
    ret
  }

/-- `sha512_compress(st, blk, work)`: standalone compression (`work` ≥ 768 bytes). -/
def sha512CompressFn : Fn :=
  tqbe $sha512_compress(%st:l, %blk:l, %work:l) -> () {
    call $sha512_init_k(%work)
    %wptr:l = add %work, 640
    call $sha512_compress_w(%st, %blk, %work, %wptr)
    ret
  }

/-- `sha512_compress_blocks(st, msg, nblocks, kptr, wptr)`: compress `nblocks` 128-byte blocks. -/
def sha512CompressBlocksFn : Fn :=
  tqbe $sha512_compress_blocks(%st:l, %msg:l, %nblocks:l, %kptr:l, %wptr:l) -> () {
    loop @blp(%i:l = 0, %ptr:l = %msg) {
      %c:b = cultl %i, %nblocks
      jnz %c, {
        call $sha512_compress_w(%st, %ptr, %kptr, %wptr)
        %nptr:l = add %ptr, 128
        %ni:l = add %i, 1
        continue @blp(%ni, %nptr)
      }, { break }
    }
    ret
  }

/-- `sha512_finalize_tail(st, tail, tail_len, total_bytes, kptr, work256)`: FIPS 180-4 tail padding
(`tail_len < 128`, `work256[0..127]` = `wptr`, `work256[128..255]` = `padBlock`). -/
def sha512FinalizeTailFn : Fn :=
  tqbe $sha512_finalize_tail(%st:l, %tail:l, %tail_len:l, %total:l, %kptr:l, %work:l) -> () {
    %pad:l = add %work, 128
    use zeroU64K(%pad, ⟨16#64⟩)
    use copyBytesK(%pad, %tail, %tail_len)
    %p80:l = add %pad, %tail_len
    store i8 128, %p80
    %hi:l = lshr %total, 61
    %lo:l = shl %total, 3
    %hibe:l = bswap %hi
    %lobe:l = bswap %lo
    %p112:l = add %pad, 112
    %p120:l = add %pad, 120
    %one:b = cultl %tail_len, 112
    jnz %one, {
      store %hibe, %p112
      store %lobe, %p120
      call $sha512_compress_w(%st, %pad, %kptr, %work)
      ret
    }, {
      call $sha512_compress_w(%st, %pad, %kptr, %work)
      use zeroU64K(%pad, ⟨14#64⟩)
      store %hibe, %p112
      store %lobe, %p120
      call $sha512_compress_w(%st, %pad, %kptr, %work)
      ret
    }
  }

/-- `sha512_hash_k(out, msg, msg_len, kptr, work320)`: SHA-512 given initialized `kptr`
(`work320[0..63]` = `st`, `work320[64..319]` = `work256`). -/
def sha512HashKFn : Fn :=
  tqbe $sha512_hash_k(%out:l, %msg:l, %msg_len:l, %kptr:l, %work:l) -> l {
    %tooBig:b = cugel %msg_len, imm ⟨BitVec.ofNat 64 maxMsgBytes⟩
    jnz %tooBig, { ret 0 }, {
      call $sha512_init_iv(%work)
      %nblocks:l = lshr %msg_len, 7
      %rem:l = and %msg_len, 127
      %mask:l = not 127:l
      %full:l = and %msg_len, %mask
      %wptr:l = add %work, 64
      call $sha512_compress_blocks(%work, %msg, %nblocks, %kptr, %wptr)
      %tail:l = add %msg, %full
      call $sha512_finalize_tail(%work, %tail, %rem, %msg_len, %kptr, %wptr)
      call $sha512_store_be(%out, %work)
      ret 1
    }
  }

/-- `sha512_hash(out, msg, msg_len, work)`: standalone SHA-512 (`work` ≥ 960 bytes). -/
def sha512HashFn : Fn :=
  tqbe $sha512_hash(%out:l, %msg:l, %msg_len:l, %work:l) -> l {
    %tooBig:b = cugel %msg_len, imm ⟨BitVec.ofNat 64 maxMsgBytes⟩
    jnz %tooBig, { ret 0 }, {
      call $sha512_init_k(%work)
      %w320:l = add %work, 640
      %r:l = call $sha512_hash_k(%out, %msg, %msg_len, %work, %w320)
      ret %r
    }
  }

/-- `hmac_sha512(out, key, key_len, msg, msg_len, work)`: streaming RFC 2104 HMAC-SHA512
(`work` ≥ 1152 bytes: `[0..639]` `kptr`, `[640..703]` `st`, `[704..831]` `wptr`,
`[832..959]` `padBlock`, `[960..1087]` `keyBlock`, `[1088..1151]` `innerDigest`). -/
def hmacSha512Fn : Fn :=
  tqbe $hmac_sha512(%out:l, %key:l, %klen:l, %msg:l, %mlen:l, %work:l) -> l {
    %kBig:b = cugel %klen, imm ⟨BitVec.ofNat 64 maxMsgBytes⟩
    jnz %kBig, { ret 0 }, {
      %mBig:b = cugel %mlen, imm ⟨BitVec.ofNat 64 maxMsgBytes⟩
      jnz %mBig, { ret 0 }, {
        call $sha512_init_k(%work)
        %st:l = add %work, 640
        %w256:l = add %work, 704
        %pad:l = add %work, 832
        %kblk:l = add %work, 960
        %idig:l = add %work, 1088
        use zeroU64K(%kblk, ⟨16#64⟩)
        %longKey:b = cugtl %klen, 128
        @have_key {
          use xorPadBlockK(%pad, %kblk, ⟨ipadWord64⟩)
          call $sha512_init_iv(%st)
          call $sha512_compress_w(%st, %pad, %work, %w256)
          %nblocks:l = lshr %mlen, 7
          %rem:l = and %mlen, 127
          %mask:l = not 127:l
          %full:l = and %mlen, %mask
          call $sha512_compress_blocks(%st, %msg, %nblocks, %work, %w256)
          %tail:l = add %msg, %full
          %tot:l = add %mlen, 128
          call $sha512_finalize_tail(%st, %tail, %rem, %tot, %work, %w256)
          call $sha512_store_be(%idig, %st)
          use xorPadBlockK(%pad, %kblk, ⟨opadWord64⟩)
          call $sha512_init_iv(%st)
          call $sha512_compress_w(%st, %pad, %work, %w256)
          call $sha512_finalize_tail(%st, %idig, 64:l, 192:l, %work, %w256)
          call $sha512_store_be(%out, %st)
          ret 1
        }
        jnz %longKey, {
          %unused:l = call $sha512_hash_k(%kblk, %key, %klen, %work, %st)
          jmp @have_key
        }, {
          use copyBytesK(%kblk, %key, %klen)
          jmp @have_key
        }
      }
    }
  }

/-- `hkdf_extract_sha512(prk, salt, salt_len, ikm, ikm_len, work)`: RFC 5869 §2.2 HKDF-Extract. -/
def hkdfExtractSha512Fn : Fn :=
  tqbe $hkdf_extract_sha512(%prk:l, %salt:l, %slen:l, %ikm:l, %ilen:l, %work:l) -> l {
    %r:l = call $hmac_sha512(%prk, %salt, %slen, %ikm, %ilen, %work)
    ret %r
  }

/-- Canonical 6-arg `base = 0` `FastInterp` entrypoint dispatching SHA-512 (`mode=0`),
HMAC-SHA512 (`mode=1`), and HKDF-Extract (`mode=2`) via `FiHdr` (`mode = *(u64 *)p1`):
writes the 64-byte output digest to `po[0..63]` using `po[64..1215]` (`n ≥ 1216`) as scratch. -/
def sha512FiExecFn : Fn :=
  tqbe $sha512_fi_exec(%p1:l, %len1:l, %p2:l, %len2:l, %po:l, %n:l) -> l {
    %short1:b = cultl %len1, 16
    jnz %short1, { ret 0 }, {
      %shortOut:b = cultl %n, imm ⟨BitVec.ofNat 64 fiMinOutBytes⟩
      jnz %shortOut, { ret 0 }, {
        %mode:l = load %p1
        %in1:l = add %p1, 16
        %l1:l = sub %len1, 16
        %work:l = add %po, 64
        %isHash:b = ceql %mode, 0
        jnz %isHash, {
          %r0:l = call $sha512_hash(%po, %in1, %l1, %work)
          ret %r0
        }, {
          %isHmac:b = ceql %mode, 1
          jnz %isHmac, {
            %r1:l = call $hmac_sha512(%po, %in1, %l1, %p2, %len2, %work)
            ret %r1
          }, {
            %isHkdf:b = ceql %mode, 2
            jnz %isHkdf, {
              %r2:l = call $hkdf_extract_sha512(%po, %in1, %l1, %p2, %len2, %work)
              ret %r2
            }, { ret 0 }
          }
        }
      }
    }
  }

/-! ## 4. Module Bundle (`sha512Mod`) -/

def sha512Fns : List Fn :=
  [ sha512InitKFn
  , sha512InitIvFn
  , sha512StoreBeFn
  , sha512CompressWFn
  , sha512CompressFn
  , sha512CompressBlocksFn
  , sha512FinalizeTailFn
  , sha512HashKFn
  , sha512HashFn
  , hmacSha512Fn
  , hkdfExtractSha512Fn
  , sha512FiExecFn ]

def sha512Mod : Module :=
  ⟨sha512Fns, [], [], []⟩

end LeanQbe.T.Examples.Crypto.Sha512
