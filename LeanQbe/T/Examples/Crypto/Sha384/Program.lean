/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Crypto.Sha512.Program
public import LeanQbe.T.Examples.Crypto.Sha384.Spec

/-!
# Verified Constant-Time FIPS 180-4 SHA-384, HMAC-SHA384, & HKDF-SHA384 Program (`Sha384.Program`)

Branch-free, DOIT-safe (`0` division/remainder/float, `0` secret-dependent branches or memory
addresses) `tqbe` IR functions (all `≤ 6` register arguments, `0` externs, `0` exits), reusing
`Sha512`'s core compression, round-constant initialization, block-streaming, and tail-padding
procedures (`sha512_init_k`, `sha512_compress_w`, `sha512_compress_blocks`,
`sha512_finalize_tail`):
* `sha384_init_iv(st)`: initializes `u64 st[8]` with the FIPS 180-4 SHA-384 IV.
* `sha384_store_be(out, st)`: serializes `u64 st[6]` as 48 big-endian bytes into `out[0..47]` via
  `bswap i64`.
* `ct_eq48(pa, pb)`: constant-time 48-byte equality check returning `1` or `0`.
* `sha384_memzero(buf, len)`: deterministic byte-wise memory wipe.
* `sha384_copy_bytes(dst, src, len)`: deterministic length-only byte copy.
* `sha384_xor_pad128(dst, src, pad_word)`: XORs 16 `u64` words (`128` bytes) with `pad_word`.
* `sha384_ctx_update(ctx, total, data, len, kptr)`: streaming SHA-384 update over `ctx[320]`
  (`[0..63]` `st`, `[64..191]` `buf128`, `[192..319]` `wptr`).
* `sha384_ctx_final(out, ctx, total, kptr)`: streaming SHA-384 finalization writing 48 bytes.
* `sha384_hash_k(out, msg, msg_len, kptr, work320)`: one-shot SHA-384 reusing pre-loaded `kptr`.
* `sha384_hash(out, msg, msg_len, work960)`: standalone SHA-384 (`work` ≥ 960 bytes).
* `hmac_norm_key384(kblk, key, klen, kptr, work320)`: RFC 2104 128-byte key normalization.
* `hmac_outer_hash384(out, opad, idig, kptr, ctx)`: outer HMAC-SHA384 over `opad[128] || idig[48]`.
* `hmac_sha384(out, key, key_len, msg, msg_len, work1152)`: streaming RFC 2104 HMAC-SHA384.
* `hmac_sha384_verify(tag, key, key_len, msg, msg_len, work1200)`: constant-time tag verify.
* `hkdf_extract_sha384(prk, salt, salt_len, ikm, ikm_len, work1152)`: RFC 5869 §2.2 Extract.
* `hkdf_expand_sha384(out_ws, okm_len, prk, prk_len, info, info_len)`: RFC 5869 §2.3 Expand
  (`out_ws` = `okm[okm_len] || work[1360]`).
* `sha384_fi_exec(p1, len1, p2, len2, po, n)`: canonical 6-arg `base = 0` `FastInterp` entrypoint.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Crypto.Sha384

open LeanQbe.T
open LeanQbe.T.Examples.Crypto.Sha384.Spec

/-! ## 1. Workspace & Layout Constants -/

def sha384BlockBytes : Nat := 128
def sha384DigestBytes : Nat := 48
def sha384CtxBytes : Nat := 320
def sha384HashWorkBytes : Nat := 960
def hmacSha384WorkBytes : Nat := 1152
def hmacSha384VerifyWorkBytes : Nat := 1200
def hkdfExpandWorkBytes384 : Nat := 1360
def fiDigestMinOutBytes384 : Nat := 1200

/-! ## 2. SHA-384 IV, 48-Byte Output, Constant-Time Helpers, & Streaming Context -/

/-- `sha384_init_iv(st)`: store FIPS 180-4 SHA-384 IV words into `u64 st[8]`. -/
def sha384InitIvFn : Fn :=
  tqbe $sha384_init_iv(%st:l) -> () {
    store l imm ⟨initState384.h0⟩, %st
    %p1:l = add %st, 8
    store l imm ⟨initState384.h1⟩, %p1
    %p2:l = add %st, 16
    store l imm ⟨initState384.h2⟩, %p2
    %p3:l = add %st, 24
    store l imm ⟨initState384.h3⟩, %p3
    %p4:l = add %st, 32
    store l imm ⟨initState384.h4⟩, %p4
    %p5:l = add %st, 40
    store l imm ⟨initState384.h5⟩, %p5
    %p6:l = add %st, 48
    store l imm ⟨initState384.h6⟩, %p6
    %p7:l = add %st, 56
    store l imm ⟨initState384.h7⟩, %p7
    ret
  }

/-- `sha384_store_be(out, st)`: write 6 big-endian words (`48` bytes) from `u64 st[8]` into
`u8 out[48]`. -/
def sha384StoreBeFn : Fn :=
  tqbe $sha384_store_be(%out:l, %st:l) -> () {
    loop @slp(%i:l = 0) {
      %c:b = cultl %i, 6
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

/-- `ct_eq48(pa, pb)`: constant-time 48-byte equality check returning `1` if equal, `0` else. -/
def ctEq48Fn : Fn :=
  tqbe $ct_eq48(%pa:l, %pb:l) -> l {
    %a0:l = load %pa
    %pa1:l = add %pa, 8
    %a1:l = load %pa1
    %pa2:l = add %pa, 16
    %a2:l = load %pa2
    %pa3:l = add %pa, 24
    %a3:l = load %pa3
    %pa4:l = add %pa, 32
    %a4:l = load %pa4
    %pa5:l = add %pa, 40
    %a5:l = load %pa5
    %b0:l = load %pb
    %pb1:l = add %pb, 8
    %b1:l = load %pb1
    %pb2:l = add %pb, 16
    %b2:l = load %pb2
    %pb3:l = add %pb, 24
    %b3:l = load %pb3
    %pb4:l = add %pb, 32
    %b4:l = load %pb4
    %pb5:l = add %pb, 40
    %b5:l = load %pb5
    %d0:l = xor %a0, %b0
    %d1:l = xor %a1, %b1
    %d2:l = xor %a2, %b2
    %d3:l = xor %a3, %b3
    %d4:l = xor %a4, %b4
    %d5:l = xor %a5, %b5
    %o01:l = or %d0, %d1
    %o23:l = or %d2, %d3
    %o45:l = or %d4, %d5
    %o03:l = or %o01, %o23
    %diff:l = or %o03, %o45
    %eq:b = ceql %diff, 0
    %res:l = select %eq, 1, 0
    ret %res
  }

/-- `sha384_memzero(buf, len)`: zero `len` bytes at `buf` in deterministic length-only order. -/
def sha384MemzeroFn : Fn :=
  tqbe $sha384_memzero(%buf:l, %len:l) -> () {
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

/-- `sha384_copy_bytes(dst, src, len)`: copy `len` bytes from `src` to `dst`. -/
def sha384CopyBytesFn : Fn :=
  tqbe $sha384_copy_bytes(%dst:l, %src:l, %len:l) -> () {
    %empty:b = ceql %len, 0
    jnz %empty, { ret }, {
      loop @lp(%i:l = 0) -> @done() {
        %sp:l = add %src, %i
        %b8:i8 = load %sp
        %dp:l = add %dst, %i
        store %b8, %dp
        %i1:l = add %i, 1
        %more:b = cultl %i1, %len
        jnz %more, continue @lp(%i1), break @done()
      }
      ret
    }
  }

/-- `sha384_xor_pad128(dst, src, pad_word)`: XOR `16` `u64` words (`128` bytes) from `src` with
64-bit `pad_word` into `dst`. -/
def sha384XorPad128Fn : Fn :=
  tqbe $sha384_xor_pad128(%dst:l, %src:l, %pad_word:l) -> () {
    loop @xlp(%i:l = 0) {
      %c:b = cultl %i, 16
      jnz %c, {
        %off:l = shl %i, 3
        %sp:l = add %src, %off
        %v:l = load %sp
        %xv:l = xor %v, %pad_word
        %dp:l = add %dst, %off
        store %xv, %dp
        %ni:l = add %i, 1
        continue @xlp(%ni)
      }, { break }
    }
    ret
  }

/-- `sha384_ctx_update(ctx320, total, data, len, kptr)`: streaming SHA-384 update returning
`total + len` (`ctx320`: `[0..63]` `st`, `[64..191]` `buf128`, `[192..319]` `wptr`). -/
def sha384CtxUpdateFn : Fn :=
  tqbe $sha384_ctx_update(%ctx:l, %total:l, %data:l, %len:l, %kptr:l) -> l {
    %buf:l = add %ctx, 64
    %wptr:l = add %ctx, 192
    @aligned(%totA:l, %datA:l, %lenA:l) {
      %nblk:l = lshr %lenA, 7
      %rem:l = and %lenA, 127
      %off:l = shl %nblk, 7
      call $sha512_compress_blocks(%ctx, %datA, %nblk, %kptr, %wptr)
      %tail:l = add %datA, %off
      call $sha384_copy_bytes(%buf, %tail, %rem)
      %ntotA:l = add %totA, %lenA
      ret %ntotA
    }
    %blen:l = and %total, 127
    %is_al:b = ceql %blen, 0
    jnz %is_al, @aligned(%total, %data, %len), {
      %need:l = sub 128, %blen
      %can_fill:b = cugel %len, %need
      jnz %can_fill, {
        %bdst:l = add %buf, %blen
        call $sha384_copy_bytes(%bdst, %data, %need)
        call $sha512_compress_w(%ctx, %buf, %kptr, %wptr)
        %tot1:l = add %total, %need
        %dat1:l = add %data, %need
        %len1:l = sub %len, %need
        jmp @aligned(%tot1, %dat1, %len1)
      }, {
        %bdst2:l = add %buf, %blen
        call $sha384_copy_bytes(%bdst2, %data, %len)
        %ntot2:l = add %total, %len
        ret %ntot2
      }
    }
  }

/-- `sha384_ctx_final(out48, ctx320, total, kptr)`: finalize streaming SHA-384 context in-place
on `buf128` and write the 48-byte big-endian digest to `out48`. -/
def sha384CtxFinalFn : Fn :=
  tqbe $sha384_ctx_final(%out:l, %ctx:l, %total:l, %kptr:l) -> () {
    %buf:l = add %ctx, 64
    %wptr:l = add %ctx, 192
    %blen:l = and %total, 127
    %p80:l = add %buf, %blen
    store (128:i8), %p80
    %hi:l = lshr %total, 61
    %lo:l = shl %total, 3
    %hibe:l = bswap %hi
    %lobe:l = bswap %lo
    %p112:l = add %buf, 112
    %p120:l = add %buf, 120
    %zp:l = add %p80, 1
    %one_blk:b = cultl %blen, 112
    jnz %one_blk, {
      %zlen1:l = sub 111, %blen
      call $sha384_memzero(%zp, %zlen1)
      store %hibe, %p112
      store %lobe, %p120
      call $sha512_compress_w(%ctx, %buf, %kptr, %wptr)
      call $sha384_store_be(%out, %ctx)
      ret
    }, {
      %zlen2:l = sub 127, %blen
      call $sha384_memzero(%zp, %zlen2)
      call $sha512_compress_w(%ctx, %buf, %kptr, %wptr)
      call $sha384_memzero(%buf, (112:l))
      store %hibe, %p112
      store %lobe, %p120
      call $sha512_compress_w(%ctx, %buf, %kptr, %wptr)
      call $sha384_store_be(%out, %ctx)
      ret
    }
  }

/-! ## 3. One-Shot SHA-384, HMAC-SHA384, HKDF-SHA384, & `FastInterp` Entrypoint -/

/-- `sha384_hash_k(out48, msg, msg_len, kptr, work320)`: SHA-384 given initialized `kptr`
(`work320[0..63]` = `st`, `work320[64..319]` = `work256`). -/
def sha384HashKFn : Fn :=
  tqbe $sha384_hash_k(%out:l, %msg:l, %msg_len:l, %kptr:l, %work:l) -> l {
    %tooBig:b = cugel %msg_len, imm ⟨BitVec.ofNat 64 Sha512.maxMsgBytes⟩
    jnz %tooBig, { ret 0 }, {
      call $sha384_init_iv(%work)
      %nblocks:l = lshr %msg_len, 7
      %rem:l = and %msg_len, 127
      %mask:l = not 127:l
      %full:l = and %msg_len, %mask
      %wptr:l = add %work, 64
      call $sha512_compress_blocks(%work, %msg, %nblocks, %kptr, %wptr)
      %tail:l = add %msg, %full
      call $sha512_finalize_tail(%work, %tail, %rem, %msg_len, %kptr, %wptr)
      call $sha384_store_be(%out, %work)
      ret 1
    }
  }

/-- `sha384_hash(out48, msg, msg_len, work960)`: standalone SHA-384 (`work` ≥ 960 bytes). -/
def sha384HashFn : Fn :=
  tqbe $sha384_hash(%out:l, %msg:l, %msg_len:l, %work:l) -> l {
    %tooBig:b = cugel %msg_len, imm ⟨BitVec.ofNat 64 Sha512.maxMsgBytes⟩
    jnz %tooBig, { ret 0 }, {
      call $sha512_init_k(%work)
      %w320:l = add %work, 640
      %r:l = call $sha384_hash_k(%out, %msg, %msg_len, %work, %w320)
      call $sha384_memzero(%work, (960:l))
      ret %r
    }
  }

/-- `hmac_norm_key384(kblk128, key, klen, kptr, work320)`: RFC 2104 128-byte key normalization. -/
def hmacNormKey384Fn : Fn :=
  tqbe $hmac_norm_key384(%kblk:l, %key:l, %klen:l, %kptr:l, %work:l) -> () {
    call $sha384_memzero(%kblk, (128:l))
    %long_k:b = cugtl %klen, 128
    jnz %long_k, {
      %unused:l = call $sha384_hash_k(%kblk, %key, %klen, %kptr, %work)
      ret
    }, {
      call $sha384_copy_bytes(%kblk, %key, %klen)
      ret
    }
  }

/-- `hmac_outer_hash384(out48, opad128, idig48, kptr, ctx320)`: outer HMAC-SHA384 over
`opad128 || idig48`. -/
def hmacOuterHash384Fn : Fn :=
  tqbe $hmac_outer_hash384(%out:l, %opad:l, %idig:l, %kptr:l, %ctx:l) -> () {
    call $sha384_init_iv(%ctx)
    %u1:l = call $sha384_ctx_update(%ctx, (0:l), %opad, (128:l), %kptr)
    %u2:l = call $sha384_ctx_update(%ctx, %u1, %idig, (48:l), %kptr)
    call $sha384_ctx_final(%out, %ctx, %u2, %kptr)
    ret
  }

/-- `hmac_sha384(out48, key, key_len, msg, msg_len, work1152)`: streaming RFC 2104 HMAC-SHA384
(`work` ≥ 1152 bytes: `[0..639]` `kptr`, `[640..703]` `st`, `[704..831]` `wptr`,
`[832..959]` `padBlock`, `[960..1087]` `keyBlock`, `[1088..1151]` `innerDigest`). -/
def hmacSha384Fn : Fn :=
  tqbe $hmac_sha384(%out:l, %key:l, %klen:l, %msg:l, %mlen:l, %work:l) -> l {
    %kBig:b = cugel %klen, imm ⟨BitVec.ofNat 64 Sha512.maxMsgBytes⟩
    jnz %kBig, { ret 0 }, {
      %mBig:b = cugel %mlen, imm ⟨BitVec.ofNat 64 Sha512.maxMsgBytes⟩
      jnz %mBig, { ret 0 }, {
        call $sha512_init_k(%work)
        %st:l = add %work, 640
        %w256:l = add %work, 704
        %pad:l = add %work, 832
        %kblk:l = add %work, 960
        %idig:l = add %work, 1088
        %ipad_w:l = copy imm ⟨Sha512.ipadWord64⟩
        %opad_w:l = copy imm ⟨Sha512.opadWord64⟩
        call $hmac_norm_key384(%kblk, %key, %klen, %work, %st)
        call $sha384_xor_pad128(%pad, %kblk, %ipad_w)
        call $sha384_init_iv(%st)
        call $sha512_compress_w(%st, %pad, %work, %w256)
        %nblocks:l = lshr %mlen, 7
        %rem:l = and %mlen, 127
        %mask:l = not 127:l
        %full:l = and %mlen, %mask
        call $sha512_compress_blocks(%st, %msg, %nblocks, %work, %w256)
        %tail:l = add %msg, %full
        %tot:l = add %mlen, 128
        call $sha512_finalize_tail(%st, %tail, %rem, %tot, %work, %w256)
        call $sha384_store_be(%idig, %st)
        call $sha384_xor_pad128(%pad, %kblk, %opad_w)
        call $sha384_init_iv(%st)
        call $sha512_compress_w(%st, %pad, %work, %w256)
        call $sha512_finalize_tail(%st, %idig, 48:l, 176:l, %work, %w256)
        call $sha384_store_be(%out, %st)
        call $sha384_memzero(%work, (1152:l))
        ret 1
      }
    }
  }

/-- `hmac_sha384_verify(tag48, key, key_len, msg, msg_len, work1200)`: constant-time 48-byte
HMAC-SHA384 verification (`work[0..47]` = `calcTag`, `work[48..1199]` = `hmacWork`). -/
def hmacSha384VerifyFn : Fn :=
  tqbe $hmac_sha384_verify(%tag:l, %key:l, %klen:l, %msg:l, %mlen:l, %work:l) -> l {
    %sub_work:l = add %work, 48
    %ok:l = call $hmac_sha384(%work, %key, %klen, %msg, %mlen, %sub_work)
    %bad:b = ceql %ok, 0
    jnz %bad, { ret 0 }, {
      %eq:l = call $ct_eq48(%tag, %work)
      call $sha384_memzero(%work, (48:l))
      ret %eq
    }
  }

/-- `hkdf_extract_sha384(prk48, salt, salt_len, ikm, ikm_len, work1152)`: RFC 5869 §2.2
HKDF-Extract. -/
def hkdfExtractSha384Fn : Fn :=
  tqbe $hkdf_extract_sha384(%prk:l, %salt:l, %slen:l, %ikm:l, %ilen:l, %work:l) -> l {
    %r:l = call $hmac_sha384(%prk, %salt, %slen, %ikm, %ilen, %work)
    ret %r
  }

/-- `hkdf_expand_sha384(out_ws, okm_len, prk, prk_len, info, info_len)`: RFC 5869 §2.3
HKDF-Expand (`out_ws[0..okm_len-1]` = OKM, `out_ws[okm_len..okm_len+1359]` = `1360`-byte workspace:
`[0..639]` `kptr`, `[640..959]` `ctx`, `[960..1087]` `k0`, `[1088..1215]` `pad`,
`[1216..1263]` `tbuf`, `[1264..1311]` `inner`, `[1312..1359]` `ctr` + padding). -/
def hkdfExpandSha384Fn : Fn :=
  tqbe $hkdf_expand_sha384(%out_ws:l, %okm_len:l, %prk:l, %prk_len:l, %info:l, %info_len:l) -> l {
    %bad_okm:b = cugtl %okm_len, 12240
    jnz %bad_okm, { ret 0 }, {
      %short_prk:b = cultl %prk_len, 48
      jnz %short_prk, { ret 0 }, {
        %big_prk:b = cugel %prk_len, imm ⟨BitVec.ofNat 64 Sha512.maxMsgBytes⟩
        jnz %big_prk, { ret 0 }, {
          %big_info:b = cugel %info_len, imm ⟨BitVec.ofNat 64 Sha512.maxMsgBytes⟩
          jnz %big_info, { ret 0 }, {
            %ws:l = add %out_ws, %okm_len
            %zero_okm:b = ceql %okm_len, 0
            jnz %zero_okm, {
              call $sha384_memzero(%ws, (1360:l))
              ret 1
            }, {
              %ctx:l = add %ws, 640
              %kblk:l = add %ws, 960
              %pad:l = add %ws, 1088
              %tbuf:l = add %ws, 1216
              %idig:l = add %ws, 1264
              %cbuf:l = add %ws, 1312
              %ipad_w:l = copy imm ⟨Sha512.ipadWord64⟩
              %opad_w:l = copy imm ⟨Sha512.opadWord64⟩
              call $sha512_init_k(%ws)
              call $hmac_norm_key384(%kblk, %prk, %prk_len, %ws, %ctx)
              loop @elp(%idx:l = 0, %written:l = 0, %plen:l = 0) -> @edone() {
                %ctr:l = add %idx, 1
                %ctr8:i8 = trunc %ctr
                store %ctr8, %cbuf
                call $sha384_xor_pad128(%pad, %kblk, %ipad_w)
                call $sha384_init_iv(%ctx)
                %t1:l = call $sha384_ctx_update(%ctx, (0:l), %pad, (128:l), %ws)
                %t2:l = call $sha384_ctx_update(%ctx, %t1, %tbuf, %plen, %ws)
                %t3:l = call $sha384_ctx_update(%ctx, %t2, %info, %info_len, %ws)
                %t4:l = call $sha384_ctx_update(%ctx, %t3, %cbuf, (1:l), %ws)
                call $sha384_ctx_final(%idig, %ctx, %t4, %ws)
                call $sha384_xor_pad128(%pad, %kblk, %opad_w)
                call $hmac_outer_hash384(%tbuf, %pad, %idig, %ws, %ctx)
                %rem_out:l = sub %okm_len, %written
                %is_part:b = cultl %rem_out, 48
                %take_l:l = select %is_part, %rem_out, 48
                %odst:l = add %out_ws, %written
                call $sha384_copy_bytes(%odst, %tbuf, %take_l)
                %nidx:l = add %idx, 1
                %nwritten:l = add %written, %take_l
                %more:b = cultl %nwritten, %okm_len
                jnz %more, continue @elp(%nidx, %nwritten, (48:l)), break @edone()
              }
              call $sha384_memzero(%ws, (1360:l))
              ret 1
            }
          }
        }
      }
    }
  }

/-- Canonical 6-arg `base = 0` `FastInterp` entrypoint dispatching SHA-384 (`mode=0`),
HMAC-SHA384 (`mode=1`), HKDF-Extract (`mode=2`), and HKDF-Expand (`mode=3`) via `FiHdr`
(`mode = *(u64 *)p1`, `param = *(u64 *)(p1 + 8)`). -/
def sha384FiExecFn : Fn :=
  tqbe $sha384_fi_exec(%p1:l, %len1:l, %p2:l, %len2:l, %po:l, %n:l) -> l {
    %short1:b = cultl %len1, 16
    jnz %short1, { ret 0 }, {
      %mode:l = load %p1
      %p1_8:l = add %p1, 8
      %param:l = load %p1_8
      %in1:l = add %p1, 16
      %l1:l = sub %len1, 16
      %work48:l = add %po, 48
      %is_hash:b = ceql %mode, 0
      jnz %is_hash, {
        %sh0:b = cultl %n, 1008
        jnz %sh0, { ret 0 }, {
          %r0:l = call $sha384_hash(%po, %in1, %l1, %work48)
          ret %r0
        }
      }, {
        %is_hmac:b = ceql %mode, 1
        jnz %is_hmac, {
          %sh1:b = cultl %n, 1200
          jnz %sh1, { ret 0 }, {
            %r1:l = call $hmac_sha384(%po, %in1, %l1, %p2, %len2, %work48)
            ret %r1
          }
        }, {
          %is_ext:b = ceql %mode, 2
          jnz %is_ext, {
            %sh2:b = cultl %n, 1200
            jnz %sh2, { ret 0 }, {
              %r2:l = call $hkdf_extract_sha384(%po, %in1, %l1, %p2, %len2, %work48)
              ret %r2
            }
          }, {
            %is_exp:b = ceql %mode, 3
            jnz %is_exp, {
              %bad_p:b = cugtl %param, 12240
              jnz %bad_p, { ret 0 }, {
                %need_n:l = add %param, 1360
                %sh3:b = cultl %n, %need_n
                jnz %sh3, { ret 0 }, {
                  %r3:l = call $hkdf_expand_sha384(%po, %param, %in1, %l1, %p2, %len2)
                  ret %r3
                }
              }
            }, { ret 0 }
          }
        }
      }
    }
  }

/-! ## 4. Module Bundle (`sha384Mod`) -/

def sha384Fns : List Fn :=
  [ Sha512.sha512InitKFn
  , Sha512.sha512CompressWFn
  , Sha512.sha512CompressBlocksFn
  , Sha512.sha512FinalizeTailFn
  , sha384InitIvFn
  , sha384StoreBeFn
  , ctEq48Fn
  , sha384MemzeroFn
  , sha384CopyBytesFn
  , sha384XorPad128Fn
  , sha384CtxUpdateFn
  , sha384CtxFinalFn
  , sha384HashKFn
  , sha384HashFn
  , hmacNormKey384Fn
  , hmacOuterHash384Fn
  , hmacSha384Fn
  , hmacSha384VerifyFn
  , hkdfExtractSha384Fn
  , hkdfExpandSha384Fn
  , sha384FiExecFn ]

def sha384Mod : Module :=
  ⟨sha384Fns, [], [], []⟩

end LeanQbe.T.Examples.Crypto.Sha384
