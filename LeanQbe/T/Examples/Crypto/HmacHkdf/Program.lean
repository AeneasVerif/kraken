/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Crypto.HmacHkdf.Spec
public import LeanQbe.T.Examples.FastInterp.KitLemmas
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WfLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas
/-!
# Constant-Time SHA-256 / HMAC-SHA256 / HKDF-SHA256 IR, DOIT, & Core CT (`Program.lean`)
-/
set_option autoImplicit false
namespace LeanQbe.T.Examples.Crypto.HmacHkdf
open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt LeanQbe.T.Examples.FastInterp
/-! ## 2. PHOAS Code Combinators & Low-Level Constant-Time Helpers -/

@[expose] public def initKRangeK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (kptr : V i64) : Nat → Nat → Expr V L rs → Expr V L rs
  | 0, _, k => k
  | n + 1, t, k =>
    let off := BitVec.ofNat 64 (4 * t)
    .let_ (op2 (.add i64) (.var kptr) (.imm off)) fun (p, ()) =>
      .store (t := i32) (.imm (k256Imm t)) (.var p) (initKRangeK kptr n (t + 1) k)
@[expose] public def sha256InitKBody : Func [i64] [] :=
  fun _ _ (kptr, ()) => initKRangeK kptr 64 0 (.ret ())
@[expose] public def sha256InitKFn : Fn := ⟨"sha256_init_k", [i64], [], sha256InitKBody⟩
@[expose] public def sha256InitIvBody : Func [i64] [] :=
  tqbe(%st:l) -> () { store w imm ⟨H0.h0⟩, %st
    %p1:l = add %st, 4
    store w imm ⟨H0.h1⟩, %p1
    %p2:l = add %st, 8
    store w imm ⟨H0.h2⟩, %p2
    %p3:l = add %st, 12
    store w imm ⟨H0.h3⟩, %p3
    %p4:l = add %st, 16
    store w imm ⟨H0.h4⟩, %p4
    %p5:l = add %st, 20
    store w imm ⟨H0.h5⟩, %p5
    %p6:l = add %st, 24
    store w imm ⟨H0.h6⟩, %p6
    %p7:l = add %st, 28
    store w imm ⟨H0.h7⟩, %p7
    ret
  }
@[expose] public def sha256InitIvFn : Fn := ⟨"sha256_init_iv", [i64], [], sha256InitIvBody⟩
@[expose] public def storeBeRangeK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (out st : V i64) : Nat → Nat → Expr V L rs → Expr V L rs
  | 0, _, k => k
  | n + 1, t, k =>
    let off := BitVec.ofNat 64 (4 * t)
    tqbe { %sp:l = add %st, imm ⟨off⟩
      %v:w = load %sp
      %bv:w = bswap %v
      %dp:l = add %out, imm ⟨off⟩
      store %bv, %dp
      ⟨storeBeRangeK out st n (t + 1) k⟩
    }
@[expose] public def sha256StoreBeBody : Func [i64, i64] [] :=
  fun _ _ (out, st, ()) => storeBeRangeK out st 8 0 (.ret ())
@[expose] public def sha256StoreBeFn : Fn := ⟨"sha256_store_be", [i64, i64], [], sha256StoreBeBody⟩
@[expose] public def ctEq32Body : Func [i64, i64] [i64] :=
  tqbe(%pa:l, %pb:l) -> l { %a0:l = load %pa
    %pa1:l = add %pa, 8
    %a1:l = load %pa1
    %pa2:l = add %pa, 16
    %a2:l = load %pa2
    %pa3:l = add %pa, 24
    %a3:l = load %pa3
    %b0:l = load %pb
    %pb1:l = add %pb, 8
    %b1:l = load %pb1
    %pb2:l = add %pb, 16
    %b2:l = load %pb2
    %pb3:l = add %pb, 24
    %b3:l = load %pb3
    %d0:l = xor %a0, %b0
    %d1:l = xor %a1, %b1
    %d2:l = xor %a2, %b2
    %d3:l = xor %a3, %b3
    %o01:l = or %d0, %d1
    %o23:l = or %d2, %d3
    %diff:l = or %o01, %o23
    %eq:b = ceql %diff, 0
    %res:l = select %eq, 1, 0
    ret %res
  }
@[expose] public def ctEq32Fn : Fn := ⟨"ct_eq32", [i64, i64], [i64], ctEq32Body⟩
@[expose] public def hmacMemzeroBody : Func [i64, i64] [] :=
  tqbe(%buf:l, %len:l) -> () { %empty:b = ceql %len, 0
    jnz %empty, { ret }, { loop @lp(%i:l = 0) -> @done() {
        %p:l = add %buf, %i
        store (0:i8), %p
        %i1:l = add %i, 1
        %more:b = cultl %i1, %len
        jnz %more, continue @lp(%i1), break @done()
      }
      ret
    }
  }
@[expose] public def hmacMemzeroFn : Fn := ⟨"hmac_memzero", [i64, i64], [], hmacMemzeroBody⟩
@[expose] public def hmacCopyBytesBody : Func [i64, i64, i64] [] :=
  tqbe(%dst:l, %src:l, %len:l) -> () { %empty:b = ceql %len, 0
    jnz %empty, { ret }, { loop @lp(%i:l = 0) -> @done() {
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
@[expose] public def hmacCopyBytesFn : Fn :=
  ⟨"hmac_copy_bytes", [i64, i64, i64], [], hmacCopyBytesBody⟩
@[expose] public def xorPadRangeK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (dst src padWord : V i64) : Nat → Nat → Expr V L rs → Expr V L rs
  | 0, _, k => k
  | n + 1, t, k =>
    let off := BitVec.ofNat 64 (8 * t)
    tqbe { %sp:l = add %src, imm ⟨off⟩
      %v:l = load %sp
      %xv:l = xor %v, %padWord
      %dp:l = add %dst, imm ⟨off⟩
      store %xv, %dp
      ⟨xorPadRangeK dst src padWord n (t + 1) k⟩
    }
@[expose] public def hmacXorPad64Body : Func [i64, i64, i64] [] :=
  fun _ _ (dst, src, padWord, ()) => xorPadRangeK dst src padWord 8 0 (.ret ())
@[expose] public def hmacXorPad64Fn : Fn :=
  ⟨"hmac_xor_pad64", [i64, i64, i64], [], hmacXorPad64Body⟩
/-! ## 3. Constant-Time SHA-256 Compression & Streaming Context (`init`, `update`, `final`) -/

@[expose] public def sha256Round1K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (a b c d e f g h kt wt : V i32)
    (k : V i32 → V i32 → V i32 → V i32 → V i32 → V i32 → V i32 → V i32 → Expr V L rs) :
    Expr V L rs :=
  tqbe { %hk:w = add %h, %kt
    %hkw:w = add %hk, %wt
    %e6:w = rotr %e, 6
    %e11:w = rotr %e, 11
    %s1a:w = xor %e6, %e11
    %e25:w = rotr %e, 25
    %s1:w = xor %s1a, %e25
    %hkw_s1:w = add %hkw, %s1
    %fg:w = xor %f, %g
    %efg:w = and %e, %fg
    %ch:w = xor %g, %efg
    %t1:w = add %hkw_s1, %ch
    %d1:w = add %d, %t1
    %a2:w = rotr %a, 2
    %a13:w = rotr %a, 13
    %s0a:w = xor %a2, %a13
    %a22:w = rotr %a, 22
    %s0:w = xor %s0a, %a22
    %t1s0:w = add %t1, %s0
    %bc_or:w = or %b, %c
    %abc:w = and %a, %bc_or
    %bc_and:w = and %b, %c
    %maj:w = or %abc, %bc_and
    %a1:w = add %t1s0, %maj
    ⟨k a1 a b c d1 e f g⟩
  }
@[expose] public def sha256CompressWBody : Func [i64, i64, i64, i64] [] :=
  tqbe(%st:l, %blk:l, %kptr:l, %wptr:l) -> () { %h0:w = load %st
    %p1:l = add %st, 4
    %h1:w = load %p1
    %p2:l = add %st, 8
    %h2:w = load %p2
    %p3:l = add %st, 12
    %h3:w = load %p3
    %p4:l = add %st, 16
    %h4:w = load %p4
    %p5:l = add %st, 20
    %h5:w = load %p5
    %p6:l = add %st, 24
    %h6:w = load %p6
    %p7:l = add %st, 28
    %h7:w = load %p7
    loop @lp1(%t:l = 0, %a:w = %h0, %b:w = %h1, %c:w = %h2, %d:w = %h3,
        %e:w = %h4, %f:w = %h5, %g:w = %h6, %h:w = %h7)
        -> @mid(%ma:w, %mb:w, %mc:w, %md:w, %me:w, %mf:w, %mg:w, %mh:w) {
      %off:l = shl %t, 2
      %bp:l = add %blk, %off
      %rw:w = load %bp
      %wt:w = bswap %rw
      %wp:l = add %wptr, %off
      store %wt, %wp
      %kp:l = add %kptr, %off
      %kt:w = load %kp
      %na:w, %nb:w, %nc:w, %nd:w, %ne:w, %nf:w, %ng:w, %nh:w <-
        sha256Round1K(%a, %b, %c, %d, %e, %f, %g, %h, %kt, %wt)
      %t1:l = add %t, 1
      %more:b = cultl %t1, 16
      jnz %more, continue @lp1(%t1, %na, %nb, %nc, %nd, %ne, %nf, %ng, %nh),
        break @mid(%na, %nb, %nc, %nd, %ne, %nf, %ng, %nh)
    }
    loop @lp2(%t:l = 16, %a:w = %ma, %b:w = %mb, %c:w = %mc, %d:w = %md,
        %e:w = %me, %f:w = %mf, %g:w = %mg, %h:w = %mh)
        -> @done(%oa:w, %ob:w, %oc:w, %od:w, %oe:w, %of_:w, %og:w, %oh:w) {
      %i16:l = and %t, 15
      %o16:l = shl %i16, 2
      %p16:l = add %wptr, %o16
      %w16:w = load %p16
      %t7:l = add %t, 9
      %i7:l = and %t7, 15
      %o7:l = shl %i7, 2
      %p7w:l = add %wptr, %o7
      %w7:w = load %p7w
      %sum0:w = add %w16, %w7
      %t15:l = add %t, 1
      %i15:l = and %t15, 15
      %o15:l = shl %i15, 2
      %p15:l = add %wptr, %o15
      %w15:w = load %p15
      %r7:w = rotr %w15, 7
      %r18:w = rotr %w15, 18
      %s0a:w = xor %r7, %r18
      %sh3:w = lshr %w15, 3
      %s0w:w = xor %s0a, %sh3
      %sum1:w = add %sum0, %s0w
      %t2:l = add %t, 14
      %i2:l = and %t2, 15
      %o2:l = shl %i2, 2
      %p2w:l = add %wptr, %o2
      %w2:w = load %p2w
      %r17:w = rotr %w2, 17
      %r19:w = rotr %w2, 19
      %s1a:w = xor %r17, %r19
      %sh10:w = lshr %w2, 10
      %s1w:w = xor %s1a, %sh10
      %nw:w = add %sum1, %s1w
      store %nw, %p16
      %koff:l = shl %t, 2
      %kp:l = add %kptr, %koff
      %kt:w = load %kp
      %na:w, %nb:w, %nc:w, %nd:w, %ne:w, %nf:w, %ng:w, %nh:w <-
        sha256Round1K(%a, %b, %c, %d, %e, %f, %g, %h, %kt, %nw)
      %t1:l = add %t, 1
      %more:b = cultl %t1, 64
      jnz %more, continue @lp2(%t1, %na, %nb, %nc, %nd, %ne, %nf, %ng, %nh),
        break @done(%na, %nb, %nc, %nd, %ne, %nf, %ng, %nh)
    }
    %z0:w = add %oa, %h0
    store %z0, %st
    %z1:w = add %ob, %h1
    store %z1, %p1
    %z2:w = add %oc, %h2
    store %z2, %p2
    %z3:w = add %od, %h3
    store %z3, %p3
    %z4:w = add %oe, %h4
    store %z4, %p4
    %z5:w = add %of_, %h5
    store %z5, %p5
    %z6:w = add %og, %h6
    store %z6, %p6
    %z7:w = add %oh, %h7
    store %z7, %p7
    ret
  }
@[expose] public def sha256CompressWFn : Fn :=
  ⟨"sha256_compress_w", [i64, i64, i64, i64], [], sha256CompressWBody⟩
@[expose] public def sha256CompressBlocksBody : Func [i64, i64, i64, i64, i64] [] :=
  tqbe(%st:l, %data:l, %nblocks:l, %kptr:l, %wptr:l) -> () { %empty:b = ceql %nblocks, 0
    jnz %empty, { ret }, { loop @blp(%i:l = 0, %ptr:l = %data) -> @bdone() {
        call $sha256_compress_w(%st, %ptr, %kptr, %wptr)
        %nptr:l = add %ptr, 64
        %ni:l = add %i, 1
        %more:b = cultl %ni, %nblocks
        jnz %more, continue @blp(%ni, %nptr), break @bdone()
      }
      ret
    }
  }
@[expose] public def sha256CompressBlocksFn : Fn :=
  ⟨"sha256_compress_blocks", [i64, i64, i64, i64, i64], [], sha256CompressBlocksBody⟩
@[expose] public def sha256CtxUpdateBody : Func [i64, i64, i64, i64, i64] [i64] :=
  tqbe(%ctx:l, %total:l, %data:l, %len:l, %kptr:l) -> l { %buf:l = add %ctx, 32
    %wptr:l = add %ctx, 96
    @aligned(%totA:l, %datA:l, %lenA:l) { %nblk:l = lshr %lenA, 6
      %rem:l = and %lenA, 63
      %off:l = shl %nblk, 6
      call $sha256_compress_blocks(%ctx, %datA, %nblk, %kptr, %wptr)
      %tail:l = add %datA, %off
      call $hmac_copy_bytes(%buf, %tail, %rem)
      %ntotA:l = add %totA, %lenA
      ret %ntotA
    }
    %blen:l = and %total, 63
    %is_al:b = ceql %blen, 0
    jnz %is_al, @aligned(%total, %data, %len), { %need:l = sub 64, %blen
      %can_fill:b = cugel %len, %need
      jnz %can_fill, { %bdst:l = add %buf, %blen
        call $hmac_copy_bytes(%bdst, %data, %need)
        call $sha256_compress_w(%ctx, %buf, %kptr, %wptr)
        %tot1:l = add %total, %need
        %dat1:l = add %data, %need
        %len1:l = sub %len, %need
        jmp @aligned(%tot1, %dat1, %len1)
      }, { %bdst2:l = add %buf, %blen
        call $hmac_copy_bytes(%bdst2, %data, %len)
        %ntot2:l = add %total, %len
        ret %ntot2
      }
    }
  }
@[expose] public def sha256CtxUpdateFn : Fn :=
  ⟨"sha256_ctx_update", [i64, i64, i64, i64, i64], [i64], sha256CtxUpdateBody⟩
@[expose] public def sha256CtxFinalBody : Func [i64, i64, i64, i64] [] :=
  tqbe(%out:l, %ctx:l, %total:l, %kptr:l) -> () { %buf:l = add %ctx, 32
    %wptr:l = add %ctx, 96
    %blen:l = and %total, 63
    %p80:l = add %buf, %blen
    store (128:i8), %p80
    %bit_len:l = shl %total, 3
    %bit_be:l = bswap %bit_len
    %p56:l = add %buf, 56
    %zp:l = add %p80, 1
    %one_blk:b = cultl %blen, 56
    jnz %one_blk, { %zlen1:l = sub 55, %blen
      call $hmac_memzero(%zp, %zlen1)
      store %bit_be, %p56
      call $sha256_compress_w(%ctx, %buf, %kptr, %wptr)
      call $sha256_store_be(%out, %ctx)
      ret
    }, { %zlen2:l = sub 63, %blen
      call $hmac_memzero(%zp, %zlen2)
      call $sha256_compress_w(%ctx, %buf, %kptr, %wptr)
      call $hmac_memzero(%buf, (56:l))
      store %bit_be, %p56
      call $sha256_compress_w(%ctx, %buf, %kptr, %wptr)
      call $sha256_store_be(%out, %ctx)
      ret
    }
  }
@[expose] public def sha256CtxFinalFn : Fn :=
  ⟨"sha256_ctx_final", [i64, i64, i64, i64], [], sha256CtxFinalBody⟩
@[expose] public def sha256HashKBody : Func [i64, i64, i64, i64, i64] [] :=
  tqbe(%out:l, %msg:l, %mlen:l, %kptr:l, %ctx:l) -> () { call $sha256_init_iv(%ctx)
    %tot:l = call $sha256_ctx_update(%ctx, (0:l), %msg, %mlen, %kptr)
    call $sha256_ctx_final(%out, %ctx, %tot, %kptr)
    ret
  }
@[expose] public def sha256HashKFn : Fn :=
  ⟨"sha256_hash_k", [i64, i64, i64, i64, i64], [], sha256HashKBody⟩
@[expose] public def sha256HashBody : Func [i64, i64, i64, i64] [i64] :=
  tqbe(%out:l, %msg:l, %mlen:l, %work:l) -> l {
    %too_big:b = cugel %mlen, imm ⟨BitVec.ofNat 64 maxMsgBytes⟩
    jnz %too_big, { ret 0 }, { call $sha256_init_k(%work)
      %ctx:l = add %work, 256
      call $sha256_hash_k(%out, %msg, %mlen, %work, %ctx)
      call $hmac_memzero(%work, (416:l))
      ret 1
    }
  }
@[expose] public def sha256HashFn : Fn :=
  ⟨"sha256_hash", [i64, i64, i64, i64], [i64], sha256HashBody⟩
/-! ## 4. RFC 2104 HMAC-SHA256 & Constant-Time Tag Verification -/

@[expose] public def hmacNormKeyBody : Func [i64, i64, i64, i64, i64] [] :=
  tqbe(%kblk:l, %key:l, %klen:l, %kptr:l, %ctx:l) -> () { call $hmac_memzero(%kblk, (64:l))
    %long_k:b = cugtl %klen, 64
    jnz %long_k, { call $sha256_hash_k(%kblk, %key, %klen, %kptr, %ctx)
      ret
    }, { call $hmac_copy_bytes(%kblk, %key, %klen)
      ret
    }
  }
@[expose] public def hmacNormKeyFn : Fn :=
  ⟨"hmac_norm_key", [i64, i64, i64, i64, i64], [], hmacNormKeyBody⟩
@[expose] public def hmacOuterHashBody : Func [i64, i64, i64, i64, i64] [] :=
  tqbe(%out:l, %opad:l, %idig:l, %kptr:l, %ctx:l) -> () { call $sha256_init_iv(%ctx)
    %u1:l = call $sha256_ctx_update(%ctx, (0:l), %opad, (64:l), %kptr)
    %u2:l = call $sha256_ctx_update(%ctx, %u1, %idig, (32:l), %kptr)
    call $sha256_ctx_final(%out, %ctx, %u2, %kptr)
    ret
  }
@[expose] public def hmacOuterHashFn : Fn :=
  ⟨"hmac_outer_hash", [i64, i64, i64, i64, i64], [], hmacOuterHashBody⟩
@[expose] public def hmacSha256Body : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%out:l, %key:l, %klen:l, %msg:l, %mlen:l, %work:l) -> l {
    %k_big:b = cugel %klen, imm ⟨BitVec.ofNat 64 maxMsgBytes⟩
    jnz %k_big, { ret 0 }, { %m_big:b = cugel %mlen, imm ⟨BitVec.ofNat 64 maxMsgBytes⟩
      jnz %m_big, { ret 0 }, { call $sha256_init_k(%work)
        %ctx:l = add %work, 256
        %kblk:l = add %work, 416
        %pad:l = add %work, 480
        %idig:l = add %work, 544
        %ipad_w:l = copy imm ⟨ipadWord64⟩
        %opad_w:l = copy imm ⟨opadWord64⟩
        call $hmac_norm_key(%kblk, %key, %klen, %work, %ctx)
        call $hmac_xor_pad64(%pad, %kblk, %ipad_w)
        call $sha256_init_iv(%ctx)
        %t1:l = call $sha256_ctx_update(%ctx, (0:l), %pad, (64:l), %work)
        %t2:l = call $sha256_ctx_update(%ctx, %t1, %msg, %mlen, %work)
        call $sha256_ctx_final(%idig, %ctx, %t2, %work)
        call $hmac_xor_pad64(%pad, %kblk, %opad_w)
        call $hmac_outer_hash(%out, %pad, %idig, %work, %ctx)
        call $hmac_memzero(%work, (576:l))
        ret 1
      }
    }
  }
@[expose] public def hmacSha256Fn : Fn :=
  ⟨"hmac_sha256", [i64, i64, i64, i64, i64, i64], [i64], hmacSha256Body⟩
@[expose] public def hmacSha256VerifyBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%tag:l, %key:l, %klen:l, %msg:l, %mlen:l, %work:l) -> l { %sub_work:l = add %work, 32
    %ok:l = call $hmac_sha256(%work, %key, %klen, %msg, %mlen, %sub_work)
    %bad:b = ceql %ok, 0
    jnz %bad, { ret 0 }, { %eq:l = call $ct_eq32(%tag, %work)
      call $hmac_memzero(%work, (32:l))
      ret %eq
    }
  }
@[expose] public def hmacSha256VerifyFn : Fn :=
  ⟨"hmac_sha256_verify", [i64, i64, i64, i64, i64, i64], [i64], hmacSha256VerifyBody⟩
/-! ## 5. RFC 5869 HKDF-SHA256 (`Extract`, `Expand`, & `FastInterp` Entrypoint) -/

@[expose] public def hkdfExtractBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%prk:l, %salt:l, %slen:l, %ikm:l, %ilen:l, %work:l) -> l {
    %r:l = call $hmac_sha256(%prk, %salt, %slen, %ikm, %ilen, %work)
    ret %r
  }
@[expose] public def hkdfExtractFn : Fn :=
  ⟨"hkdf_extract_sha256", [i64, i64, i64, i64, i64, i64], [i64], hkdfExtractBody⟩
@[expose] public def hkdfExpandBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%out_ws:l, %okm_len:l, %prk:l, %prk_len:l, %info:l, %info_len:l) -> l {
    %bad_okm:b = cugtl %okm_len, 8160
    jnz %bad_okm, { ret 0 }, { %short_prk:b = cultl %prk_len, 32
      jnz %short_prk, { ret 0 }, { %big_prk:b = cugel %prk_len, imm ⟨BitVec.ofNat 64 maxMsgBytes⟩
        jnz %big_prk, { ret 0 }, {
          %big_info:b = cugel %info_len, imm ⟨BitVec.ofNat 64 maxMsgBytes⟩
          jnz %big_info, { ret 0 }, { %ws:l = add %out_ws, %okm_len
            %zero_okm:b = ceql %okm_len, 0
            jnz %zero_okm, { call $hmac_memzero(%ws, (680:l))
              ret 1
            }, { %ctx:l = add %ws, 256
              %kblk:l = add %ws, 416
              %ipad:l = add %ws, 480
              %opad:l = add %ws, 544
              %idig:l = add %ws, 608
              %tbuf:l = add %ws, 640
              %cbuf:l = add %ws, 672
              %ipad_w:l = copy imm ⟨ipadWord64⟩
              %opad_w:l = copy imm ⟨opadWord64⟩
              call $sha256_init_k(%ws)
              call $hmac_norm_key(%kblk, %prk, %prk_len, %ws, %ctx)
              call $hmac_xor_pad64(%ipad, %kblk, %ipad_w)
              call $hmac_xor_pad64(%opad, %kblk, %opad_w)
              %okm31:l = add %okm_len, 31
              %nblk:l = lshr %okm31, 5
              loop @elp(%idx:l = 0, %plen:l = 0) -> @edone() { %ctr:l = add %idx, 1
                %ctr8:i8 = trunc %ctr
                store %ctr8, %cbuf
                call $sha256_init_iv(%ctx)
                %t1:l = call $sha256_ctx_update(%ctx, (0:l), %ipad, (64:l), %ws)
                %t2:l = call $sha256_ctx_update(%ctx, %t1, %tbuf, %plen, %ws)
                %t3:l = call $sha256_ctx_update(%ctx, %t2, %info, %info_len, %ws)
                %t4:l = call $sha256_ctx_update(%ctx, %t3, %cbuf, (1:l), %ws)
                call $sha256_ctx_final(%idig, %ctx, %t4, %ws)
                call $hmac_outer_hash(%tbuf, %opad, %idig, %ws, %ctx)
                %written:l = shl %idx, 5
                %rem_out:l = sub %okm_len, %written
                %is_part:b = cultl %rem_out, 32
                %take_l:l = select %is_part, %rem_out, 32
                %odst:l = add %out_ws, %written
                call $hmac_copy_bytes(%odst, %tbuf, %take_l)
                %nidx:l = add %idx, 1
                %more:b = cultl %nidx, %nblk
                jnz %more, continue @elp(%nidx, (32:l)), break @edone()
              }
              call $hmac_memzero(%ws, (680:l))
              ret 1
            }
          }
        }
      }
    }
  }
@[expose] public def hkdfExpandFn : Fn :=
  ⟨"hkdf_expand_sha256", [i64, i64, i64, i64, i64, i64], [i64], hkdfExpandBody⟩
@[expose] public def hmacHkdfFiExecBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%p1:l, %len1:l, %p2:l, %len2:l, %po:l, %n:l) -> l { %short1:b = cultl %len1, 16
    jnz %short1, { ret 0 }, { %mode:l = load %p1
      %p1_8:l = add %p1, 8
      %param:l = load %p1_8
      %in1:l = add %p1, 16
      %l1:l = sub %len1, 16
      %work32:l = add %po, 32
      %is_hash:b = ceql %mode, 0
      jnz %is_hash, { %sh0:b = cultl %n, 608
        jnz %sh0, { ret 0 }, { %r0:l = call $sha256_hash(%po, %in1, %l1, %work32)
          ret %r0
        }
      }, { %is_hmac:b = ceql %mode, 1
        jnz %is_hmac, { %sh1:b = cultl %n, 608
          jnz %sh1, { ret 0 }, { %r1:l = call $hmac_sha256(%po, %in1, %l1, %p2, %len2, %work32)
            ret %r1
          }
        }, { %is_ext:b = ceql %mode, 2
          jnz %is_ext, { %sh2:b = cultl %n, 608
            jnz %sh2, { ret 0 }, {
              %r2:l = call $hkdf_extract_sha256(%po, %in1, %l1, %p2, %len2, %work32)
              ret %r2
            }
          }, { %is_exp:b = ceql %mode, 3
            jnz %is_exp, { %bad_p:b = cugtl %param, 8160
              jnz %bad_p, { ret 0 }, { %need_n:l = add %param, 680
                %sh3:b = cultl %n, %need_n
                jnz %sh3, { ret 0 }, {
                  %r3:l = call $hkdf_expand_sha256(%po, %param, %in1, %l1, %p2, %len2)
                  ret %r3
                }
              }
            }, { ret 0 }
          }
        }
      }
    }
  }
@[expose] public def hmacHkdfFiExecFn : Fn :=
  ⟨"hmac_hkdf_fi_exec", [i64, i64, i64, i64, i64, i64], [i64], hmacHkdfFiExecBody⟩
/-! ## 6. Complete Topological `Module` Bundle (`hmacHkdfMod`) -/
@[expose] public def hmacHkdfFns : List Fn :=
  [sha256InitKFn, sha256InitIvFn, sha256StoreBeFn, ctEq32Fn, hmacMemzeroFn,
   hmacCopyBytesFn, hmacXorPad64Fn, sha256CompressWFn, sha256CompressBlocksFn,
   sha256CtxUpdateFn, sha256CtxFinalFn, sha256HashKFn, sha256HashFn, hmacNormKeyFn,
   hmacOuterHashFn, hmacSha256Fn, hmacSha256VerifyFn, hkdfExtractFn, hkdfExpandFn,
   hmacHkdfFiExecFn]
@[expose] public def hmacHkdfMod : Module := ⟨hmacHkdfFns, [], []⟩
public theorem sha256InitK_wf : Fn.Wf sha256InitKFn := by t_wf_reify
public theorem sha256InitIv_wf : Fn.Wf sha256InitIvFn := by t_wf_reify
public theorem sha256StoreBe_wf : Fn.Wf sha256StoreBeFn := by t_wf_reify
public theorem ctEq32_wf : Fn.Wf ctEq32Fn := by t_wf_reify
public theorem hmacMemzero_wf : Fn.Wf hmacMemzeroFn := by t_wf_reify
public theorem hmacCopyBytes_wf : Fn.Wf hmacCopyBytesFn := by t_wf_reify
public theorem hmacXorPad64_wf : Fn.Wf hmacXorPad64Fn := by t_wf_reify
public theorem sha256CompressW_wf : Fn.Wf sha256CompressWFn := by t_wf_reify
public theorem sha256CompressBlocks_wf : Fn.Wf sha256CompressBlocksFn := by t_wf_reify
public theorem sha256CtxUpdate_wf : Fn.Wf sha256CtxUpdateFn := by t_wf_reify
public theorem sha256CtxFinal_wf : Fn.Wf sha256CtxFinalFn := by t_wf_reify
public theorem sha256HashK_wf : Fn.Wf sha256HashKFn := by t_wf_reify
public theorem sha256Hash_wf : Fn.Wf sha256HashFn := by t_wf_reify
public theorem hmacNormKey_wf : Fn.Wf hmacNormKeyFn := by t_wf_reify
public theorem hmacOuterHash_wf : Fn.Wf hmacOuterHashFn := by t_wf_reify
public theorem hmacSha256_wf : Fn.Wf hmacSha256Fn := by t_wf_reify
public theorem hmacSha256Verify_wf : Fn.Wf hmacSha256VerifyFn := by t_wf_reify
public theorem hkdfExtract_wf : Fn.Wf hkdfExtractFn := by t_wf_reify
public theorem hkdfExpand_wf : Fn.Wf hkdfExpandFn := by t_wf_reify
public theorem hmacHkdfFiExec_wf : Fn.Wf hmacHkdfFiExecFn := by t_wf_reify
public theorem hmacHkdfMod_acyclic : hmacHkdfMod.checkAcyclic = true := by t_kernel_rfl
public theorem hmacHkdfMod_fn_wf : ∀ fn ∈ hmacHkdfMod.fns, fn.Wf := fun _ h => by
  simp only [hmacHkdfMod, hmacHkdfFns, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sha256InitK_wf
  · exact sha256InitIv_wf
  · exact sha256StoreBe_wf
  · exact ctEq32_wf
  · exact hmacMemzero_wf
  · exact hmacCopyBytes_wf
  · exact hmacXorPad64_wf
  · exact sha256CompressW_wf
  · exact sha256CompressBlocks_wf
  · exact sha256CtxUpdate_wf
  · exact sha256CtxFinal_wf
  · exact sha256HashK_wf
  · exact sha256Hash_wf
  · exact hmacNormKey_wf
  · exact hmacOuterHash_wf
  · exact hmacSha256_wf
  · exact hmacSha256Verify_wf
  · exact hkdfExtract_wf
  · exact hkdfExpand_wf
  · exact hmacHkdfFiExec_wf
/-! ## 2. Static DOIT Safety & Full 20-Function `ObsSem.ct` Constant-Time Verification -/

/-- Generalized `ModuleOk` over an arbitrary observable semantics `S : ObsSem W` and `WpEnvG W`. -/
public structure ModuleOkG {W : Type} (S : ObsSem W) (Γ : WpEnvG W) (M : Module) : Prop where
  nodup : M.namesNodup
  fnsOk : ∀ pre fn post, M.fns = pre ++ fn :: post →
    fn.Wf ∧ fn.callsOk (pre.map Fn.sig ++ M.externs.map Extern.sig) M.exits ∧
      ∀ xs m w Q X, Γ.call fn.name fn.as fn.rs xs m w Q X → Func.wpGen S Γ fn.body xs m w Q X
public theorem moduleOkG_of_checkAcyclic {W : Type} {S : ObsSem W} {Γ : WpEnvG W} {M : Module}
    (hcheck : M.checkAcyclic = true) (hwf : ∀ fn ∈ M.fns, fn.Wf)
    (hwp : ∀ fn ∈ M.fns, ∀ xs m w Q X,
      Γ.call fn.name fn.as fn.rs xs m w Q X → Func.wpGen S Γ fn.body xs m w Q X) :
    ModuleOkG S Γ M := by
  simp only [Module.checkAcyclic, Bool.and_eq_true] at hcheck
  refine ⟨Module.namesNodup_of_checkNamesNodup hcheck.1, fun pre fn post hsplit => ?_⟩
  have hmem : fn ∈ M.fns := hsplit ▸ by simp
  refine ⟨hwf fn hmem, ?_, hwp fn hmem⟩
  simpa using Module.checkFnsCallsOk_ok M.exits (M.externs.map Extern.sig)
    [] M.fns pre fn post hcheck.2 hsplit
public theorem ctEq32_doitSafe : fnIsDoitSafe ctEq32Fn = true := by t_kernel_rfl
public theorem sha256CompressW_doitSafe : fnIsDoitSafe sha256CompressWFn = true := by t_kernel_rfl
public theorem sha256Hash_doitSafe : fnIsDoitSafe sha256HashFn = true := by t_kernel_rfl
public theorem hmacSha256_doitSafe : fnIsDoitSafe hmacSha256Fn = true := by t_kernel_rfl
public theorem hmacSha256Verify_doitSafe : fnIsDoitSafe hmacSha256VerifyFn = true := by t_kernel_rfl
public theorem hkdfExtract_doitSafe : fnIsDoitSafe hkdfExtractFn = true := by t_kernel_rfl
public theorem hkdfExpand_doitSafe : fnIsDoitSafe hkdfExpandFn = true := by t_kernel_rfl
/-- Static DOIT safety: every procedure in `hmacHkdfMod` uses exclusively data-oblivious opcodes. -/
public theorem hmacHkdf_all_doitSafe : hmacHkdfMod.fns.all fnIsDoitSafe = true := by t_kernel_rfl
private theorem region_slice (a : BitVec 64) {off slice len : Nat}
    (h1 : off + slice ≤ len) (h2 : len ≤ 2 ^ 64) :
    region a len = (region a off ⋆ region (a + BitVec.ofNat 64 off) slice ⋆
      region (a + BitVec.ofNat 64 (off + slice)) (len - off - slice)) := by
  have hs1 : region a (off + (len - off)) =
      region a off ⋆ region (a + BitVec.ofNat 64 off) (len - off) := region_split (by omega)
  have hs2 : region (a + BitVec.ofNat 64 off) (slice + (len - off - slice)) =
      region (a + BitVec.ofNat 64 off) slice ⋆
        region (a + BitVec.ofNat 64 (off + slice)) (len - off - slice) := by
    rw [region_split (by omega), bv_add_ofNat_add]
  rw [show off + (len - off) = len by omega] at hs1
  rw [show slice + (len - off - slice) = len - off by omega] at hs2; rw [hs1, hs2]; ac_rfl
private theorem load_region_bits {b : Nat} {base : BitVec 64} {len off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hb : (Ty.bits (8 * b)).bytes ≤ 2 ^ 64)
    (hoff : off + b ≤ len) (hlen : len ≤ 2 ^ 64) (hm : (region base len ⋆ R) m) :
    ∃ v : BitVec (8 * b), loadVal m (.bits (8 * b)) (base + BitVec.ofNat 64 off) = some v := by
  rw [region_slice base hoff hlen] at hm
  have hmC := sep_mono (fun _ hf => region_to_cell_bits (b := b) hf)
    (sep_ac hm : (region (base + BitVec.ofNat 64 off) b ⋆
      (region base off ⋆ region (base + BitVec.ofNat 64 (off + b)) (len - off - b) ⋆ R)) m)
  rw [sep_ex_l] at hmC; obtain ⟨v, hv⟩ := hmC; exact ⟨v, loadVal_cell (t := .bits (8 * b)) hb hv⟩
private theorem store_region_bits {b : Nat} {base : BitVec 64} {len off : Nat}
    (v : BitVec (8 * b)) {R : Mem 64 → Prop} {m : Mem 64} (hb : (Ty.bits (8 * b)).bytes ≤ 2 ^ 64)
    (hoff : off + b ≤ len) (hlen : len ≤ 2 ^ 64) (hm : (region base len ⋆ R) m) :
    storeOk m (.bits (8 * b)) (base + BitVec.ofNat 64 off) ∧
      (region base len ⋆ R) (storeMem m (.bits (8 * b)) (base + BitVec.ofNat 64 off) v) := by
  have hsp := region_slice base hoff hlen; have hmS := hm; rw [hsp] at hmS
  have hmC := sep_mono (fun _ hf => region_to_cell_bits (b := b) hf)
    (sep_ac hmS : (region (base + BitVec.ofNat 64 off) b ⋆
      (region base off ⋆ region (base + BitVec.ofNat 64 (off + b)) (len - off - b) ⋆ R)) m)
  rw [sep_ex_l] at hmC; obtain ⟨v0, hv0⟩ := hmC
  obtain ⟨hok, hm1⟩ := store_cell (t := .bits (8 * b)) v hb hv0
  have hmR : (region (base + BitVec.ofNat 64 off) b ⋆
      (region base off ⋆ region (base + BitVec.ofNat 64 (off + b)) (len - off - b) ⋆ R))
      (storeMem m (.bits (8 * b)) (base + BitVec.ofNat 64 off) v) :=
    sep_mono (fun _ hf => cell_to_region (b := b) hf) hm1
  have hmM : ((region base off ⋆ region (base + BitVec.ofNat 64 off) b ⋆
      region (base + BitVec.ofNat 64 (off + b)) (len - off - b)) ⋆ R)
      (storeMem m (.bits (8 * b)) (base + BitVec.ofNat 64 off) v) := sep_ac hmR
  rw [← hsp] at hmM; exact ⟨hok, hmM⟩
public theorem load_region_u8 {a : BitVec 64} {len off : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : off + 1 ≤ len) (hlen : len ≤ 2 ^ 64) (hm : (region a len ⋆ R) m) :
    ∃ v : BitVec 8, loadVal m i8 (a + BitVec.ofNat 64 off) = some v :=
  load_region_bits (b := 1) (by decide) hoff hlen hm
public theorem store_region_u8 {a : BitVec 64} {len off : Nat} (v : BitVec 8)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : off + 1 ≤ len) (hlen : len ≤ 2 ^ 64) (hm : (region a len ⋆ R) m) :
    storeOk m i8 (a + BitVec.ofNat 64 off) ∧
      (region a len ⋆ R) (storeMem m i8 (a + BitVec.ofNat 64 off) v) :=
  store_region_bits (b := 1) v (by decide) hoff hlen hm
public theorem load_region_u32 {a : BitVec 64} {len off : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : off + 4 ≤ len) (hlen : len ≤ 2 ^ 64) (hm : (region a len ⋆ R) m) :
    ∃ v : BitVec 32, loadVal m i32 (a + BitVec.ofNat 64 off) = some v :=
  load_region_bits (b := 4) (by decide) hoff hlen hm
public theorem store_region_u32 {a : BitVec 64} {len off : Nat} (v : BitVec 32)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : off + 4 ≤ len) (hlen : len ≤ 2 ^ 64) (hm : (region a len ⋆ R) m) :
    storeOk m i32 (a + BitVec.ofNat 64 off) ∧
      (region a len ⋆ R) (storeMem m i32 (a + BitVec.ofNat 64 off) v) :=
  store_region_bits (b := 4) v (by decide) hoff hlen hm
public theorem load_region_u64 {a : BitVec 64} {len off : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : off + 8 ≤ len) (hlen : len ≤ 2 ^ 64) (hm : (region a len ⋆ R) m) :
    ∃ v : BitVec 64, loadVal m i64 (a + BitVec.ofNat 64 off) = some v :=
  load_region_bits (b := 8) (by decide) hoff hlen hm
public theorem store_region_u64 {a : BitVec 64} {len off : Nat} (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : off + 8 ≤ len) (hlen : len ≤ 2 ^ 64) (hm : (region a len ⋆ R) m) :
    storeOk m i64 (a + BitVec.ofNat 64 off) ∧
      (region a len ⋆ R) (storeMem m i64 (a + BitVec.ofNat 64 off) v) :=
  store_region_bits (b := 8) v (by decide) hoff hlen hm
public theorem wpGen_ct_store_at {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {b : Nat} {base : BitVec 64}
    {len off : Nat} {v : Arg Val (.bits (8 * b))} {a : Arg Val i64}
    {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64} {tr : LeakTrace}
    (hb : (Ty.bits (8 * b)).bytes ≤ 2 ^ 64) (ha : a.val = base + BitVec.ofNat 64 off)
    (hoff : off + b ≤ len) (hlen : len ≤ 2 ^ 64) (hm : (region base len ⋆ R) m)
    (hk : ∀ m', (region base len ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ [.store (.bits (8 * b)) a.val])) :
    wpGen ObsSem.ct Γ Q X (.store v a k) m tr := by
  obtain ⟨hok, hm'⟩ := store_region_bits v.val hb hoff hlen hm
  exact ⟨ha ▸ hok, hk _ (ha ▸ hm')⟩
@[expose] public def iterLeak : Nat → Nat → (Nat → LeakTrace) → LeakTrace
  | _, 0, _ => [] | i, n + 1, f => f i ++ iterLeak (i + 1) n f
@[expose] public def doWhileLeak (start count : Nat) (body : Nat → LeakTrace) : LeakTrace :=
  iterLeak start count fun i => body i ++ [.branch (decide (i + 1 < start + count))]
private theorem iterLeak_append_one (i n : Nat) (f : Nat → LeakTrace) :
    iterLeak i n f ++ f (i + n) = iterLeak i (n + 1) f := by
  induction n generalizing i with
  | zero => simp [iterLeak]
  | succ k ih =>
    simpa [iterLeak, List.append_assoc, Nat.add_assoc, Nat.add_comm 1 k] using ih (i + 1)
private theorem doWhileLeak_step (tr0 : LeakTrace) (start k count : Nat) (body : Nat → LeakTrace)
    (hk : k + 1 < count) :
    (tr0 ++ iterLeak start k fun j => body j ++ [.branch (decide (j + 1 < start + count))]) ++
      body (start + k) ++ [.branch true] =
      tr0 ++ iterLeak start (k + 1) fun j =>
        body j ++ [.branch (decide (j + 1 < start + count))] := by
  have h := iterLeak_append_one start k
    (fun j => body j ++ [.branch (decide (j + 1 < start + count))])
  have ht : decide (start + k + 1 < start + count) = true := decide_eq_true (by omega)
  rw [List.append_assoc tr0, List.append_assoc tr0, ← h, ht]; simp [List.append_assoc]
private theorem doWhileLeak_last (tr0 : LeakTrace) (start k count : Nat) (body : Nat → LeakTrace)
    (hk : k + 1 = count) :
    (tr0 ++ iterLeak start k fun j => body j ++ [.branch (decide (j + 1 < start + count))]) ++
      body (start + k) ++ [.branch false] = tr0 ++ doWhileLeak start count body := by
  subst hk; have h := iterLeak_append_one start k
    (fun j => body j ++ [.branch (decide (j + 1 < start + (k + 1)))])
  have hf : decide (start + k + 1 < start + (k + 1)) = false := decide_eq_false (by omega)
  dsimp only [doWhileLeak]; rw [← h, hf]; simp [List.append_assoc]
public theorem wpGen_ct_ret {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {vs : Tup (Arg Val) rs} {m : Mem 64} {tr : LeakTrace} :
    wpGen ObsSem.ct Γ Q X (.ret vs) m tr = Q (vals vs) m tr := rfl
public theorem wpGen_ct_let {Γ : WpEnvG LeakTrace} {rs : List Ty} {t : Ty} {ts : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {op : Op Val (t :: ts)}
    {k : Tup Val (t :: ts) → Expr Val (ContG LeakTrace) rs} {m : Mem 64} {tr : LeakTrace} :
    wpGen ObsSem.ct Γ Q X (.let_ op k) m tr =
      op.wp (fun vs => OpCode.isDoitSafe op.code = true ∧ wpGen ObsSem.ct Γ Q X (k vs) m tr) := rfl
public theorem wpGen_ct_load {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {t : Ty} {a : Arg Val i64}
    {k : Val t → Expr Val (ContG LeakTrace) rs} {m : Mem 64} {tr : LeakTrace} :
    wpGen ObsSem.ct Γ Q X (.load t a k) m tr = (∃ v, loadVal m t a.val = some v ∧
        wpGen ObsSem.ct Γ Q X (k v) m (tr ++ [.load t a.val])) := rfl
public theorem wpGen_ct_store {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {t : Ty} {v : Arg Val t} {a : Arg Val i64}
    {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64} {tr : LeakTrace} :
    wpGen ObsSem.ct Γ Q X (.store v a k) m tr = (storeOk m t a.val ∧
        wpGen ObsSem.ct Γ Q X k (storeMem m t a.val v.val) (tr ++ [.store t a.val])) := rfl
public theorem wpGen_ct_jnz {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {c : Arg Val .bool} {t e : Expr Val (ContG LeakTrace) rs}
    {m : Mem 64} {tr : LeakTrace} :
    wpGen ObsSem.ct Γ Q X (.jnz c t e) m tr =
      ((c.val = true → wpGen ObsSem.ct Γ Q X t m (tr ++ [.branch c.val])) ∧
       (c.val = false → wpGen ObsSem.ct Γ Q X e m (tr ++ [.branch c.val]))) := rfl
public theorem wpGen_ct_jump {Γ : WpEnvG LeakTrace} {rs ts : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {J : ContG LeakTrace ts} {args : Tup (Arg Val) ts}
    {m : Mem 64} {tr : LeakTrace} :
    wpGen ObsSem.ct Γ Q X (.jump J args) m tr = J (vals args) m tr := rfl
local syntax "t_ct_unfold" : tactic
local macro_rules | `(tactic| t_ct_unfold) => `(tactic|
  simp only [wpGen_ct_ret, wpGen_ct_let, wpGen_ct_load, wpGen_ct_store, wpGen_ct_jnz,
    wpGen_ct_jump, Op.wp, op1, op2, op3, vals, Arg.val, Blocks.get_here, Blocks.get_there,
    OpCode.isDoitSafe, Ty.hasFloat, Ty.bswapOk, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_false, OpCode.wp_add, OpCode.wp_sub, OpCode.wp_and, OpCode.wp_or, OpCode.wp_xor,
    OpCode.wp_not, OpCode.wp_shl, OpCode.wp_lshr, OpCode.wp_rotr, OpCode.wp_bswap, OpCode.wp_cmp,
    OpCode.wp_copy, OpCode.wp_select, OpCode.wp_trunc, show (8 : Nat) ≤ 64 ↔ True by decide,
    show (!32 % 8 == 0) = false from rfl, show (!64 % 8 == 0) = false from rfl,
    BitVec.ofNat_eq_ofNat, lift1, lift2, lift3, liftCmp, cast_eq, eq_self, true_and, and_true])
public theorem wpGen_ct_call_has {Γ : WpEnvG LeakTrace} {rs as bs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {f : Sym} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val (ContG LeakTrace) rs} {m : Mem 64} {tr : LeakTrace}
    (P : PostG LeakTrace bs)
    (hp : Γ.call f as bs (vals args) m (tr ++ [.call f]) P (fun _ _ _ _ _ => False))
    (hk : ∀ r m' tr', P r m' tr' → wpGen ObsSem.ct Γ Q X (k r) m' tr') :
    wpGen ObsSem.ct Γ Q X (.call f args k) m tr :=
  ⟨P, fun _ _ _ _ _ => False, hp, hk, fun _ _ _ _ _ hf => False.elim hf⟩
public theorem wpGen_ct_join_group {Γ : WpEnvG LeakTrace} {rs ts : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {bodies : Tup (ContG LeakTrace) [ts] → Blocks Val (ContG LeakTrace) rs [ts]}
    {entry : Tup (ContG LeakTrace) [ts] → Expr Val (ContG LeakTrace) rs}
    (P : Tup Val ts → Mem 64 → LeakTrace → Prop)
    (hb : ∀ (J : ContG LeakTrace ts) xs m' tr', P xs m' tr' →
      wpGen ObsSem.ct Γ Q X ((bodies (J, ())).get .here xs) m' tr')
    (he : ∀ (J : ContG LeakTrace ts), (∀ xs m' tr', P xs m' tr' → J xs m' tr') →
      wpGen ObsSem.ct Γ Q X (entry (J, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.group bodies entry) m tr := by
  rintro ⟨J, ⟨⟩⟩ hcl; have hcl' := (closedG_iff ObsSem.ct Γ Q X (bodies (J, ())) (J, ())).mp hcl
  exact he J fun xs m' tr' hp => hcl' ts .here xs m' tr' (hb J xs m' tr' hp)
public theorem wpGen_ct_loop_group {Γ : WpEnvG LeakTrace} {rs ts : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {bodies : Tup (ContG LeakTrace) [ts] → Blocks Val (ContG LeakTrace) rs [ts]}
    {entry : Tup (ContG LeakTrace) [ts] → Expr Val (ContG LeakTrace) rs}
    (Inv : Nat → Tup Val ts → Mem 64 → LeakTrace → Prop)
    (hb : ∀ (J : ContG LeakTrace ts) n xs m' tr',
      (∀ n' ys m'' tr'', n' < n → Inv n' ys m'' tr'' → J ys m'' tr'') →
      Inv n xs m' tr' → wpGen ObsSem.ct Γ Q X ((bodies (J, ())).get .here xs) m' tr')
    (he : ∀ (J : ContG LeakTrace ts), (∀ n xs m' tr', Inv n xs m' tr' → J xs m' tr') →
      wpGen ObsSem.ct Γ Q X (entry (J, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.group bodies entry) m tr := by
  rintro ⟨J, ⟨⟩⟩ hcl; have hcl' := (closedG_iff ObsSem.ct Γ Q X (bodies (J, ())) (J, ())).mp hcl
  exact he J fun n => Nat.strongRecOn n fun k ih xs m' tr' hinv => hcl' ts .here xs m' tr'
    (hb J k xs m' tr' (fun n' ys m'' tr'' hlt h => ih n' hlt ys m'' tr'' h) hinv)
public theorem wpGen_ct_loop_break_group {Γ : WpEnvG LeakTrace} {rs brkTs lpTs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {outerBodies : Tup (ContG LeakTrace) [brkTs] → Blocks Val (ContG LeakTrace) rs [brkTs]}
    {innerBodies : Tup (ContG LeakTrace) [brkTs] → Tup (ContG LeakTrace) [lpTs] →
      Blocks Val (ContG LeakTrace) rs [lpTs]}
    {innerEntry : Tup (ContG LeakTrace) [brkTs] → Tup (ContG LeakTrace) [lpTs] →
      Expr Val (ContG LeakTrace) rs}
    (Pexit : Tup Val brkTs → Mem 64 → LeakTrace → Prop)
    (Inv : Nat → Tup Val lpTs → Mem 64 → LeakTrace → Prop)
    (hexit : ∀ B xs m' tr', Pexit xs m' tr' →
      wpGen ObsSem.ct Γ Q X ((outerBodies (B, ())).get .here xs) m' tr')
    (hloop : ∀ B L n xs m' tr', (∀ ys m'' tr'', Pexit ys m'' tr'' → B ys m'' tr'') →
      (∀ n' ys m'' tr'', n' < n → Inv n' ys m'' tr'' → L ys m'' tr'') →
      Inv n xs m' tr' → wpGen ObsSem.ct Γ Q X ((innerBodies (B, ()) (L, ())).get .here xs) m' tr')
    (hentry : ∀ B L, (∀ ys m'' tr'', Pexit ys m'' tr'' → B ys m'' tr'') →
      (∀ n ys m'' tr'', Inv n ys m'' tr'' → L ys m'' tr'') →
      wpGen ObsSem.ct Γ Q X (innerEntry (B, ()) (L, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.group (sig := [brkTs]) outerBodies
      fun oJs => .group (sig := [lpTs]) (innerBodies oJs) (innerEntry oJs)) m tr :=
  wpGen_ct_join_group Pexit hexit fun B hB =>
    wpGen_ct_loop_group Inv (fun L n xs m' tr' hL hinv => hloop B L n xs m' tr' hB hL hinv)
      fun L hL => hentry B L hB hL
@[expose] public def loads8_32 (st : BitVec 64) : LeakTrace :=
  ([st, st + 4, st + 8, st + 12, st + 16, st + 20, st + 24, st + 28] : List _).map (.load i32)
@[expose] public def stores8_32 (st : BitVec 64) : LeakTrace :=
  ([st, st + 4, st + 8, st + 12, st + 16, st + 20, st + 24, st + 28] : List _).map (.store i32)
@[expose] public def sha256InitKLeak (kptr : BitVec 64) : LeakTrace :=
  iterLeak 0 64 fun i => [.store i32 (kptr + BitVec.ofNat 64 (4 * i))]
@[expose] public def sha256InitIvLeak (st : BitVec 64) : LeakTrace := stores8_32 st
@[expose] public def sha256StoreBeLeak (out st : BitVec 64) : LeakTrace :=
  iterLeak 0 8 fun i =>
    [.load i32 (st + BitVec.ofNat 64 (4 * i)), .store i32 (out + BitVec.ofNat 64 (4 * i))]
@[expose] public def ctEq32Leak (pa pb : BitVec 64) : LeakTrace :=
  [.load i64 pa, .load i64 (pa + 8), .load i64 (pa + 16), .load i64 (pa + 24),
   .load i64 pb, .load i64 (pb + 8), .load i64 (pb + 16), .load i64 (pb + 24)]
@[expose] public def hmacMemzeroLeak (buf len : BitVec 64) : LeakTrace :=
  if len = 0#64 then [.branch true]
  else [.branch false] ++ doWhileLeak 0 len.toNat fun i => [.store i8 (buf + BitVec.ofNat 64 i)]
@[expose] public def hmacCopyBytesLeak (dst src len : BitVec 64) : LeakTrace :=
  if len = 0#64 then [.branch true]
  else [.branch false] ++ doWhileLeak 0 len.toNat fun i =>
    [.load i8 (src + BitVec.ofNat 64 i), .store i8 (dst + BitVec.ofNat 64 i)]
@[expose] public def hmacXorPad64Leak (dst src : BitVec 64) : LeakTrace :=
  iterLeak 0 8 fun i =>
    [.load i64 (src + BitVec.ofNat 64 (8 * i)), .store i64 (dst + BitVec.ofNat 64 (8 * i))]
@[expose] public def sha256CompressWLeak (st blk kptr wptr : BitVec 64) : LeakTrace :=
  loads8_32 st ++
  doWhileLeak 0 16 (fun i => [.load i32 (blk + BitVec.ofNat 64 (4 * i)),
    .store i32 (wptr + BitVec.ofNat 64 (4 * i)), .load i32 (kptr + BitVec.ofNat 64 (4 * i))]) ++
  doWhileLeak 16 48 (fun i => [.load i32 (wptr + BitVec.ofNat 64 (4 * (i % 16))),
    .load i32 (wptr + BitVec.ofNat 64 (4 * ((i + 9) % 16))),
    .load i32 (wptr + BitVec.ofNat 64 (4 * ((i + 1) % 16))),
    .load i32 (wptr + BitVec.ofNat 64 (4 * ((i + 14) % 16))),
    .store i32 (wptr + BitVec.ofNat 64 (4 * (i % 16))),
    .load i32 (kptr + BitVec.ofNat 64 (4 * i))]) ++ stores8_32 st
@[expose] public def sha256CompressBlocksLeak (st data nblocks kptr wptr : BitVec 64) : LeakTrace :=
  if nblocks = 0#64 then [.branch true]
  else [.branch false] ++ doWhileLeak 0 nblocks.toNat fun i =>
    [.call "sha256_compress_w"] ++
      sha256CompressWLeak st (data + BitVec.ofNat 64 (64 * i)) kptr wptr
@[expose] public def sha256CtxUpdateAlignedLeak (ctx datA lenA kptr : BitVec 64) : LeakTrace :=
  let nblk := lenA >>> (6 : Nat); let rem := lenA &&& 63#64; let off := nblk <<< (6 : Nat)
  [.call "sha256_compress_blocks"] ++ sha256CompressBlocksLeak ctx datA nblk kptr (ctx + 96) ++
  [.call "hmac_copy_bytes"] ++ hmacCopyBytesLeak (ctx + 32) (datA + off) rem
@[expose] public def sha256CtxUpdateLeak (ctx total data len kptr : BitVec 64) : LeakTrace :=
  let blen := total &&& 63#64
  if blen = 0#64 then [.branch true] ++ sha256CtxUpdateAlignedLeak ctx data len kptr
  else
    let need := 64#64 - blen
    if need.ule len then
      [.branch false, .branch true, .call "hmac_copy_bytes"] ++
      hmacCopyBytesLeak ((ctx + 32) + blen) data need ++
      [.call "sha256_compress_w"] ++ sha256CompressWLeak ctx (ctx + 32) kptr (ctx + 96) ++
      sha256CtxUpdateAlignedLeak ctx (data + need) (len - need) kptr
    else
      [.branch false, .branch false, .call "hmac_copy_bytes"] ++
      hmacCopyBytesLeak ((ctx + 32) + blen) data len
@[expose] public def sha256CtxFinalLeak (out ctx total kptr : BitVec 64) : LeakTrace :=
  let buf := ctx + 32; let wptr := ctx + 96; let blen := total &&& 63#64
  let p80 := buf + blen; let zp := p80 + 1
  if blen.ult 56#64 then
    [.store i8 p80, .branch true, .call "hmac_memzero"] ++ hmacMemzeroLeak zp (55#64 - blen) ++
    [.store i64 (buf + 56), .call "sha256_compress_w"] ++ sha256CompressWLeak ctx buf kptr wptr ++
    [.call "sha256_store_be"] ++ sha256StoreBeLeak out ctx
  else
    [.store i8 p80, .branch false, .call "hmac_memzero"] ++ hmacMemzeroLeak zp (63#64 - blen) ++
    [.call "sha256_compress_w"] ++ sha256CompressWLeak ctx buf kptr wptr ++
    [.call "hmac_memzero"] ++ hmacMemzeroLeak buf 56#64 ++
    [.store i64 (buf + 56), .call "sha256_compress_w"] ++ sha256CompressWLeak ctx buf kptr wptr ++
    [.call "sha256_store_be"] ++ sha256StoreBeLeak out ctx
@[expose] public def sha256HashKLeak (out msg mlen kptr ctx : BitVec 64) : LeakTrace :=
  [.call "sha256_init_iv"] ++ sha256InitIvLeak ctx ++
  [.call "sha256_ctx_update"] ++ sha256CtxUpdateLeak ctx 0#64 msg mlen kptr ++
  [.call "sha256_ctx_final"] ++ sha256CtxFinalLeak out ctx mlen kptr
@[expose] public def sha256HashLeak (out msg mlen work : BitVec 64) : LeakTrace :=
  if mlen.toNat < maxMsgBytes then
    [.branch false, .call "sha256_init_k"] ++ sha256InitKLeak work ++
    [.call "sha256_hash_k"] ++ sha256HashKLeak out msg mlen work (work + 256) ++
    [.call "hmac_memzero"] ++ hmacMemzeroLeak work 416#64
  else [.branch true]
@[expose] public def hmacNormKeyLeak (kblk key klen kptr ctx : BitVec 64) : LeakTrace :=
  [.call "hmac_memzero"] ++ hmacMemzeroLeak kblk 64#64 ++
  if (64#64).ult klen then
    [.branch true, .call "sha256_hash_k"] ++ sha256HashKLeak kblk key klen kptr ctx
  else [.branch false, .call "hmac_copy_bytes"] ++ hmacCopyBytesLeak kblk key klen
@[expose] public def hmacOuterHashLeak (out opad idig kptr ctx : BitVec 64) : LeakTrace :=
  [.call "sha256_init_iv"] ++ sha256InitIvLeak ctx ++
  [.call "sha256_ctx_update"] ++ sha256CtxUpdateLeak ctx 0#64 opad 64#64 kptr ++
  [.call "sha256_ctx_update"] ++ sha256CtxUpdateLeak ctx 64#64 idig 32#64 kptr ++
  [.call "sha256_ctx_final"] ++ sha256CtxFinalLeak out ctx 96#64 kptr
@[expose] public def hmacSha256Leak (out key klen msg mlen work : BitVec 64) : LeakTrace :=
  if klen.toNat < maxMsgBytes then
    if mlen.toNat < maxMsgBytes then
      let ctx := work + 256; let kblk := work + 416; let pad := work + 480; let idig := work + 544
      [.branch false, .branch false, .call "sha256_init_k"] ++ sha256InitKLeak work ++
      [.call "hmac_norm_key"] ++ hmacNormKeyLeak kblk key klen work ctx ++
      [.call "hmac_xor_pad64"] ++ hmacXorPad64Leak pad kblk ++
      [.call "sha256_init_iv"] ++ sha256InitIvLeak ctx ++
      [.call "sha256_ctx_update"] ++ sha256CtxUpdateLeak ctx 0#64 pad 64#64 work ++
      [.call "sha256_ctx_update"] ++ sha256CtxUpdateLeak ctx 64#64 msg mlen work ++
      [.call "sha256_ctx_final"] ++ sha256CtxFinalLeak idig ctx (64#64 + mlen) work ++
      [.call "hmac_xor_pad64"] ++ hmacXorPad64Leak pad kblk ++
      [.call "hmac_outer_hash"] ++ hmacOuterHashLeak out pad idig work ctx ++
      [.call "hmac_memzero"] ++ hmacMemzeroLeak work 576#64
    else [.branch false, .branch true]
  else [.branch true]
@[expose] public def hmacSha256VerifyLeak (tag key klen msg mlen work : BitVec 64) : LeakTrace :=
  [.call "hmac_sha256"] ++ hmacSha256Leak work key klen msg mlen (work + 32) ++
  if klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes then
    [.branch false, .call "ct_eq32"] ++ ctEq32Leak tag work ++
    [.call "hmac_memzero"] ++ hmacMemzeroLeak work 32#64
  else [.branch true]
@[expose] public def hkdfExtractLeak (prk salt slen ikm ilen work : BitVec 64) : LeakTrace :=
  [.call "hmac_sha256"] ++ hmacSha256Leak prk salt slen ikm ilen work
@[expose] public def hkdfExpandIterLeak
    (out_ws okm_len info info_len : BitVec 64) (i : Nat) : LeakTrace :=
  let ws := out_ws + okm_len; let ctx := ws + 256; let ipad := ws + 480; let opad := ws + 544
  let idig := ws + 608; let tbuf := ws + 640; let cbuf := ws + 672
  let plen : BitVec 64 := if i = 0 then 0#64 else 32#64
  let t2 := 64#64 + plen; let t3 := t2 + info_len; let t4 := t3 + 1#64
  let written := (BitVec.ofNat 64 i) <<< (5 : Nat); let rem_out := okm_len - written
  let take_l := if rem_out.ult 32#64 then rem_out else 32#64
  [.store i8 cbuf, .call "sha256_init_iv"] ++ sha256InitIvLeak ctx ++
  [.call "sha256_ctx_update"] ++ sha256CtxUpdateLeak ctx 0#64 ipad 64#64 ws ++
  [.call "sha256_ctx_update"] ++ sha256CtxUpdateLeak ctx 64#64 tbuf plen ws ++
  [.call "sha256_ctx_update"] ++ sha256CtxUpdateLeak ctx t2 info info_len ws ++
  [.call "sha256_ctx_update"] ++ sha256CtxUpdateLeak ctx t3 cbuf 1#64 ws ++
  [.call "sha256_ctx_final"] ++ sha256CtxFinalLeak idig ctx t4 ws ++
  [.call "hmac_outer_hash"] ++ hmacOuterHashLeak tbuf opad idig ws ctx ++
  [.call "hmac_copy_bytes"] ++ hmacCopyBytesLeak (out_ws + written) tbuf take_l
@[expose] public def hkdfExpandLeak
    (out_ws okm_len prk prk_len info info_len : BitVec 64) : LeakTrace :=
  if (8160#64).ult okm_len then [.branch true]
  else if prk_len.ult 32#64 then [.branch false, .branch true]
  else if (BitVec.ofNat 64 maxMsgBytes).ule prk_len then
    [.branch false, .branch false, .branch true]
  else if (BitVec.ofNat 64 maxMsgBytes).ule info_len then
    [.branch false, .branch false, .branch false, .branch true]
  else if okm_len = 0#64 then
    [.branch false, .branch false, .branch false, .branch false, .branch true,
     .call "hmac_memzero"] ++ hmacMemzeroLeak (out_ws + okm_len) 680#64
  else
    let ws := out_ws + okm_len; let nblk := ((okm_len + 31#64) >>> (5 : Nat)).toNat
    [.branch false, .branch false, .branch false, .branch false, .branch false,
     .call "sha256_init_k"] ++ sha256InitKLeak ws ++
    [.call "hmac_norm_key"] ++ hmacNormKeyLeak (ws + 416) prk prk_len ws (ws + 256) ++
    [.call "hmac_xor_pad64"] ++ hmacXorPad64Leak (ws + 480) (ws + 416) ++
    [.call "hmac_xor_pad64"] ++ hmacXorPad64Leak (ws + 544) (ws + 416) ++
    doWhileLeak 0 nblk (hkdfExpandIterLeak out_ws okm_len info info_len) ++
    [.call "hmac_memzero"] ++ hmacMemzeroLeak ws 680#64
@[expose] public def hmacHkdfFiExecLeak (mode param p1 len1 p2 len2 po : BitVec 64) : LeakTrace :=
  let in1 := p1 + 16; let l1 := len1 - 16; let w32 := po + 32
  [.branch false, .load i64 p1, .load i64 (p1 + 8)] ++
  if mode = 0#64 then
    [.branch true, .branch false, .call "sha256_hash"] ++ sha256HashLeak po in1 l1 w32
  else if mode = 1#64 then
    [.branch false, .branch true, .branch false, .call "hmac_sha256"] ++
    hmacSha256Leak po in1 l1 p2 len2 w32
  else if mode = 2#64 then
    [.branch false, .branch false, .branch true, .branch false, .call "hkdf_extract_sha256"] ++
    hkdfExtractLeak po in1 l1 p2 len2 w32
  else
    [.branch false, .branch false, .branch false, .branch true, .branch false, .branch false,
     .call "hkdf_expand_sha256"] ++ hkdfExpandLeak po param in1 l1 p2 len2
public abbrev ctSpec0 (P : Mem 64 → Prop) (l : LeakTrace) :
    PostG LeakTrace [] → Mem 64 → LeakTrace → Prop :=
  fun Q m tr => ∃ R, (P ⋆ R) m ∧ ∀ m', (P ⋆ R) m' → Q () m' (tr ++ l)
public abbrev ctSpecCond1 (cond : Prop) [Decidable cond] (P : Mem 64 → Prop) (l : LeakTrace) :
    PostG LeakTrace [i64] → Mem 64 → LeakTrace → Prop :=
  fun Q m tr => if cond then ∃ R, (P ⋆ R) m ∧ ∀ m', (P ⋆ R) m' → Q (1#64, ()) m' (tr ++ l)
  else Q (0#64, ()) m (tr ++ l)
@[expose] public def sha256InitKCtSpec : SpecG LeakTrace [i64] [] :=
  fun (kptr, ()) m tr Q _ => ctSpec0 (region kptr 256) (sha256InitKLeak kptr) Q m tr
@[expose] public def sha256InitIvCtSpec : SpecG LeakTrace [i64] [] :=
  fun (st, ()) m tr Q _ => ctSpec0 (region st 32) (sha256InitIvLeak st) Q m tr
@[expose] public def sha256StoreBeCtSpec : SpecG LeakTrace [i64, i64] [] :=
  fun (out, st, ()) m tr Q _ =>
    ctSpec0 (region out 32 ⋆ region st 32) (sha256StoreBeLeak out st) Q m tr
@[expose] public def ctEq32CtSpec : SpecG LeakTrace [i64, i64] [i64] :=
  fun (pa, pb, ()) m tr Q _ => ∃ R, (region pa 32 ⋆ region pb 32 ⋆ R) m ∧
    ∀ r m', (region pa 32 ⋆ region pb 32 ⋆ R) m' → Q (r, ()) m' (tr ++ ctEq32Leak pa pb)
@[expose] public def hmacMemzeroCtSpec : SpecG LeakTrace [i64, i64] [] :=
  fun (buf, len, ()) m tr Q _ => ∃ blen R, len.toNat ≤ blen ∧ blen ≤ 2 ^ 64 ∧
    (region buf blen ⋆ R) m ∧
    ∀ m', (region buf blen ⋆ R) m' → Q () m' (tr ++ hmacMemzeroLeak buf len)
@[expose] public def hmacCopyBytesCtSpec : SpecG LeakTrace [i64, i64, i64] [] :=
  fun (dst, src, len, ()) m tr Q _ =>
    ∃ dlen slen R, len.toNat ≤ dlen ∧ len.toNat ≤ slen ∧ dlen ≤ 2 ^ 64 ∧ slen ≤ 2 ^ 64 ∧
      (region dst dlen ⋆ region src slen ⋆ R) m ∧
      ∀ m', (region dst dlen ⋆ region src slen ⋆ R) m' →
        Q () m' (tr ++ hmacCopyBytesLeak dst src len)
@[expose] public def hmacXorPad64CtSpec : SpecG LeakTrace [i64, i64, i64] [] :=
  fun (dst, src, _pad, ()) m tr Q _ =>
    ctSpec0 (region dst 64 ⋆ region src 64) (hmacXorPad64Leak dst src) Q m tr
@[expose] public def sha256CompressWCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [] :=
  fun (st, blk, kptr, wptr, ()) m tr Q _ =>
    ctSpec0 (region st 32 ⋆ region blk 64 ⋆ region kptr 256 ⋆ region wptr 64)
      (sha256CompressWLeak st blk kptr wptr) Q m tr
@[expose] public def sha256CompressBlocksCtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64] [] :=
  fun (st, data, nblocks, kptr, wptr, ()) m tr Q _ =>
    ∃ dataLen R, 64 * nblocks.toNat ≤ dataLen ∧ dataLen ≤ 2 ^ 64 ∧
      (region st 32 ⋆ region data dataLen ⋆ region kptr 256 ⋆ region wptr 64 ⋆ R) m ∧
      ∀ m', (region st 32 ⋆ region data dataLen ⋆ region kptr 256 ⋆ region wptr 64 ⋆ R) m' →
        Q () m' (tr ++ sha256CompressBlocksLeak st data nblocks kptr wptr)
@[expose] public def sha256CtxUpdateCtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64] [i64] :=
  fun (ctx, total, data, len, kptr, ()) m tr Q _ =>
    ∃ R, (region ctx 160 ⋆ region data len.toNat ⋆ region kptr 256 ⋆ R) m ∧
      ∀ m', (region ctx 160 ⋆ region data len.toNat ⋆ region kptr 256 ⋆ R) m' →
        Q (total + len, ()) m' (tr ++ sha256CtxUpdateLeak ctx total data len kptr)
@[expose] public def sha256CtxFinalCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [] :=
  fun (out, ctx, total, kptr, ()) m tr Q _ =>
    ctSpec0 (region out 32 ⋆ region ctx 160 ⋆ region kptr 256)
      (sha256CtxFinalLeak out ctx total kptr) Q m tr
@[expose] public def sha256HashKCtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64] [] :=
  fun (out, msg, mlen, kptr, ctx, ()) m tr Q _ =>
    ctSpec0 (region out 32 ⋆ region msg mlen.toNat ⋆ region kptr 256 ⋆ region ctx 160)
      (sha256HashKLeak out msg mlen kptr ctx) Q m tr
@[expose] public def sha256HashCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [i64] :=
  fun (out, msg, mlen, work, ()) m tr Q _ => ctSpecCond1 (mlen.toNat < maxMsgBytes)
    (region out 32 ⋆ region msg mlen.toNat ⋆ region work sha256WorkBytes)
    (sha256HashLeak out msg mlen work) Q m tr
@[expose] public def hmacNormKeyCtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64] [] :=
  fun (kblk, key, klen, kptr, ctx, ()) m tr Q _ =>
    ctSpec0 (region kblk 64 ⋆ region key klen.toNat ⋆ region kptr 256 ⋆ region ctx 160)
      (hmacNormKeyLeak kblk key klen kptr ctx) Q m tr
@[expose] public def hmacOuterHashCtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64] [] :=
  fun (out, opad, idig, kptr, ctx, ()) m tr Q _ =>
    ctSpec0 (region out 32 ⋆ region opad 64 ⋆ region idig 32 ⋆ region kptr 256 ⋆ region ctx 160)
      (hmacOuterHashLeak out opad idig kptr ctx) Q m tr
@[expose] public def hmacSha256CtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out, key, klen, msg, mlen, work, ()) m tr Q _ =>
    ctSpecCond1 (klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes)
      (region out 32 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆ region work hmacWorkBytes)
      (hmacSha256Leak out key klen msg mlen work) Q m tr
@[expose] public def hmacSha256VerifyCtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (tag, key, klen, msg, mlen, work, ()) m tr Q _ =>
    if klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes then
      ∃ R, (region tag 32 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆
          region work hmacVerifyWorkBytes ⋆ R) m ∧
        ∀ r m', (region tag 32 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆
            region work hmacVerifyWorkBytes ⋆ R) m' →
          Q (r, ()) m' (tr ++ hmacSha256VerifyLeak tag key klen msg mlen work)
    else Q (0#64, ()) m (tr ++ hmacSha256VerifyLeak tag key klen msg mlen work)
@[expose] public def hkdfExtractCtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (prk, salt, slen, ikm, ilen, work, ()) m tr Q _ =>
    ctSpecCond1 (slen.toNat < maxMsgBytes ∧ ilen.toNat < maxMsgBytes)
      (region prk 32 ⋆ region salt slen.toNat ⋆ region ikm ilen.toNat ⋆ region work hmacWorkBytes)
      (hkdfExtractLeak prk salt slen ikm ilen work) Q m tr
@[expose] public def hkdfExpandCtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out_ws, okm_len, prk, prk_len, info, info_len, ()) m tr Q _ =>
    ctSpecCond1 (hkdfExpandValid okm_len prk_len info_len)
      (region out_ws (okm_len.toNat + hkdfExpandWorkBytes) ⋆
        region prk prk_len.toNat ⋆ region info info_len.toNat)
      (hkdfExpandLeak out_ws okm_len prk prk_len info info_len) Q m tr
@[expose] public def hmacHkdfFiExecCtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (p1, len1, p2, len2, po, n, ()) m tr Q _ =>
    ∃ (mode param : BitVec 64) (R : Mem 64 → Prop),
      let hdr : FiHdr := ⟨UInt64.ofBitVec mode, UInt64.ofBitVec param⟩
      16 ≤ len1.toNat ∧ fiModeValid mode param (len1.toNat - 16) len2.toNat n.toNat ∧
      (bytes p1 hdr.encode ⋆ region (p1 + 16#64) (len1.toNat - 16) ⋆
        region p2 len2.toNat ⋆ region po n.toNat ⋆ R) m ∧
      ∀ m', (bytes p1 hdr.encode ⋆ region (p1 + 16#64) (len1.toNat - 16) ⋆
          region p2 len2.toNat ⋆ region po n.toNat ⋆ R) m' →
        Q (1#64, ()) m' (tr ++ hmacHkdfFiExecLeak mode param p1 len1 p2 len2 po)
/-- Closed `ObsSem.ct` constant-time environment covering all 20 procedures of `hmacHkdfMod`. -/
@[expose] public def hmacHkdfCtEnv : WpEnvG LeakTrace where
  call f as bs := match f, as, bs with
    | "sha256_init_k", [.bits 64], [] => sha256InitKCtSpec
    | "sha256_init_iv", [.bits 64], [] => sha256InitIvCtSpec
    | "sha256_store_be", [.bits 64, .bits 64], [] => sha256StoreBeCtSpec
    | "ct_eq32", [.bits 64, .bits 64], [.bits 64] => ctEq32CtSpec
    | "hmac_memzero", [.bits 64, .bits 64], [] => hmacMemzeroCtSpec
    | "hmac_copy_bytes", [.bits 64, .bits 64, .bits 64], [] => hmacCopyBytesCtSpec
    | "hmac_xor_pad64", [.bits 64, .bits 64, .bits 64], [] => hmacXorPad64CtSpec
    | "sha256_compress_w", [.bits 64, .bits 64, .bits 64, .bits 64], [] => sha256CompressWCtSpec
    | "sha256_compress_blocks", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [] =>
        sha256CompressBlocksCtSpec
    | "sha256_ctx_update", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        sha256CtxUpdateCtSpec
    | "sha256_ctx_final", [.bits 64, .bits 64, .bits 64, .bits 64], [] => sha256CtxFinalCtSpec
    | "sha256_hash_k", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [] => sha256HashKCtSpec
    | "sha256_hash", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => sha256HashCtSpec
    | "hmac_norm_key", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [] => hmacNormKeyCtSpec
    | "hmac_outer_hash", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [] =>
        hmacOuterHashCtSpec
    | "hmac_sha256", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        hmacSha256CtSpec
    | "hmac_sha256_verify",
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        hmacSha256VerifyCtSpec
    | "hkdf_extract_sha256",
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        hkdfExtractCtSpec
    | "hkdf_expand_sha256",
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        hkdfExpandCtSpec
    | "hmac_hkdf_fi_exec",
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        hmacHkdfFiExecCtSpec
    | _, _, _ => fun _ _ _ _ _ => False
private theorem initKRangeK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {kptr : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val (ContG LeakTrace) rs} (count start : Nat) (hbound : start + count ≤ 64)
    {m : Mem 64} {tr : LeakTrace} (hm : (region kptr 256 ⋆ R) m)
    (hk : ∀ m', (region kptr 256 ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ iterLeak start count fun i =>
        [.store i32 (kptr + BitVec.ofNat 64 (4 * i))])) :
    wpGen ObsSem.ct Γ Q X (initKRangeK kptr count start k) m tr := by
  induction count generalizing start m tr with
  | zero => simpa [initKRangeK, iterLeak] using hk m hm
  | succ c ih =>
    dsimp only [initKRangeK]; t_ct_unfold
    have hst := store_region_u32 (k256Imm start) (a := kptr) (len := 256) (off := 4 * start)
      (by omega) (by decide) hm
    exact ⟨hst.1, ih (start + 1) (by omega) hst.2 fun m' hm' => by
      simpa only [iterLeak, ← List.append_assoc] using hk m' hm'⟩
public theorem sha256InitK_ct (Γ : WpEnvG LeakTrace) :
    ∀ xs m tr Q X, sha256InitKCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct Γ sha256InitKBody xs m tr Q X := by
  rintro ⟨kptr, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  exact initKRangeK_ct 64 0 (by decide) hm fun m' hm' => by t_ct_unfold; exact hQ m' hm'
private theorem store8_32_ct (a : BitVec 64) (v0 v1 v2 v3 v4 v5 v6 v7 : Word)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region a 32 ⋆ R) m) :
    let m1 := storeMem m i32 a v0; let m2 := storeMem m1 i32 (a + 4) v1
    let m3 := storeMem m2 i32 (a + 8) v2; let m4 := storeMem m3 i32 (a + 12) v3
    let m5 := storeMem m4 i32 (a + 16) v4; let m6 := storeMem m5 i32 (a + 20) v5
    let m7 := storeMem m6 i32 (a + 24) v6
    storeOk m i32 a ∧ storeOk m1 i32 (a + 4) ∧ storeOk m2 i32 (a + 8) ∧
    storeOk m3 i32 (a + 12) ∧ storeOk m4 i32 (a + 16) ∧ storeOk m5 i32 (a + 20) ∧
    storeOk m6 i32 (a + 24) ∧ storeOk m7 i32 (a + 28) ∧
    (region a 32 ⋆ R) (storeMem m7 i32 (a + 28) v7) := by
  have st v o {m' : Mem 64} (ho : o + 4 ≤ 32) (h : (region a 32 ⋆ R) m') :=
    store_region_u32 v (a := a) (len := 32) (off := o) ho (by decide) h
  have s0 := st v0 0 (by decide) hm
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at s0
  have s1 := st v1 4 (by decide) s0.2; have s2 := st v2 8 (by decide) s1.2
  have s3 := st v3 12 (by decide) s2.2; have s4 := st v4 16 (by decide) s3.2
  have s5 := st v5 20 (by decide) s4.2; have s6 := st v6 24 (by decide) s5.2
  have s7 := st v7 28 (by decide) s6.2
  exact ⟨s0.1, s1.1, s2.1, s3.1, s4.1, s5.1, s6.1, s7.1, s7.2⟩
public theorem sha256InitIv_ct (Γ : WpEnvG LeakTrace) :
    ∀ xs m tr Q X, sha256InitIvCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct Γ sha256InitIvBody xs m tr Q X := by
  rintro ⟨st, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wpGen, sha256InitIvBody]; t_ct_unfold
  have s := store8_32_ct st H0.h0 H0.h1 H0.h2 H0.h3 H0.h4 H0.h5 H0.h6 H0.h7 hm
  exact ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
    s.2.2.2.2.2.2.2.1, by
      simpa [sha256InitIvLeak, stores8_32, List.append_assoc, BitVec.ofNat_eq_ofNat]
        using hQ _ s.2.2.2.2.2.2.2.2⟩
private theorem storeBeRangeK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {out st : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val (ContG LeakTrace) rs} (count start : Nat) (hbound : start + count ≤ 8)
    {m : Mem 64} {tr : LeakTrace} (hm : (region out 32 ⋆ region st 32 ⋆ R) m)
    (hk : ∀ m', (region out 32 ⋆ region st 32 ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ iterLeak start count fun i =>
        [.load i32 (st + BitVec.ofNat 64 (4 * i)), .store i32 (out + BitVec.ofNat 64 (4 * i))])) :
    wpGen ObsSem.ct Γ Q X (storeBeRangeK out st count start k) m tr := by
  induction count generalizing start m tr with
  | zero => simpa [storeBeRangeK, iterLeak] using hk m hm
  | succ c ih =>
    dsimp only [storeBeRangeK]; t_ct_unfold
    obtain ⟨v, hv⟩ := load_region_u32 (a := st) (len := 32) (off := 4 * start) (by omega)
      (by decide) (sep_ac hm : (region st 32 ⋆ (region out 32 ⋆ R)) m)
    have hst := store_region_u32 (bswapBits v) (a := out) (len := 32) (off := 4 * start) (by omega)
      (by decide) (sep_ac hm : (region out 32 ⋆ (region st 32 ⋆ R)) m)
    exact ⟨v, hv, hst.1, ih (start + 1) (by omega) (sep_ac hst.2) fun m' hm' => by
      simpa only [iterLeak, List.cons_append, List.nil_append, List.append_assoc] using hk m' hm'⟩
public theorem sha256StoreBe_ct (Γ : WpEnvG LeakTrace) :
    ∀ xs m tr Q X, sha256StoreBeCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct Γ sha256StoreBeBody xs m tr Q X := by
  rintro ⟨out, st, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  exact storeBeRangeK_ct 8 0 (by decide) hm fun m' hm' => by t_ct_unfold; exact hQ m' hm'
public theorem ctEq32_ct (Γ : WpEnvG LeakTrace) :
    ∀ xs m tr Q X, ctEq32CtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct Γ ctEq32Body xs m tr Q X := by
  rintro ⟨pa, pb, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wpGen, ctEq32Body]; t_ct_unfold
  have hma : (region pa 32 ⋆ (region pb 32 ⋆ R)) m := sep_ac hm
  have hmb : (region pb 32 ⋆ (region pa 32 ⋆ R)) m := sep_ac hm
  have la0 := load_region_u64 (a := pa) (len := 32) (off := 0) (by decide) (by decide) hma
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at la0; obtain ⟨a0, ha0⟩ := la0
  obtain ⟨a1, ha1⟩ := load_region_u64 (a := pa) (len := 32) (off := 8) (by decide) (by decide) hma
  obtain ⟨a2, ha2⟩ := load_region_u64 (a := pa) (len := 32) (off := 16) (by decide) (by decide) hma
  obtain ⟨a3, ha3⟩ := load_region_u64 (a := pa) (len := 32) (off := 24) (by decide) (by decide) hma
  have lb0 := load_region_u64 (a := pb) (len := 32) (off := 0) (by decide) (by decide) hmb
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at lb0; obtain ⟨b0, hb0⟩ := lb0
  obtain ⟨b1, hb1⟩ := load_region_u64 (a := pb) (len := 32) (off := 8) (by decide) (by decide) hmb
  obtain ⟨b2, hb2⟩ := load_region_u64 (a := pb) (len := 32) (off := 16) (by decide) (by decide) hmb
  obtain ⟨b3, hb3⟩ := load_region_u64 (a := pb) (len := 32) (off := 24) (by decide) (by decide) hmb
  exact ⟨a0, ha0, a1, ha1, a2, ha2, a3, ha3, b0, hb0, b1, hb1, b2, hb2, b3, hb3, by
    simpa [ctEq32Leak, List.append_assoc, BitVec.ofNat_eq_ofNat] using hQ _ m hm⟩
public theorem bv64_add1_ult {i : Nat} (hi : i + 1 < 2 ^ 64) (c : BitVec 64) :
    CmpOp.ult.evalBits (BitVec.ofNat 64 i + 1#64) c = decide (i + 1 < c.toNat) := by
  simp only [CmpOp.evalBits, BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt hi]
public theorem hmacMemzero_ct (Γ : WpEnvG LeakTrace) :
    ∀ xs m tr Q X, hmacMemzeroCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct Γ hmacMemzeroBody xs m tr Q X := by
  rintro ⟨buf, len, ⟨⟩⟩ m tr Q X ⟨blen, R, hfit, hble, hm, hQ⟩
  dsimp only [Func.wpGen, hmacMemzeroBody]; t_ct_unfold; dsimp only [CmpOp.evalBits]
  by_cases h0 : len = 0#64
  · subst h0; rw [decide_eq_true rfl]
    exact ⟨fun _ => by simpa [hmacMemzeroLeak] using hQ m hm, fun h => Bool.noConfusion h⟩
  · rw [decide_eq_false h0]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    have hpos : 0 < len.toNat := by
      have : len.toNat ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq (by simpa using hz)); omega
    let body : Nat → LeakTrace := fun i => [.store i8 (buf + BitVec.ofNat 64 i)]
    let tr0 := tr ++ [.branch false]
    refine wpGen_ct_loop_break_group
      (fun () mEnd trEnd =>
        (region buf blen ⋆ R) mEnd ∧ trEnd = tr0 ++ doWhileLeak 0 len.toNat body)
      (fun n (iv, ()) mL trL => 1 ≤ n ∧ n ≤ len.toNat ∧ iv = BitVec.ofNat 64 (len.toNat - n) ∧
        (region buf blen ⋆ R) mL ∧
        trL = tr0 ++ iterLeak 0 (len.toNat - n) fun j =>
          body j ++ [.branch (decide (j + 1 < len.toNat))])
      (fun _ () mEnd trEnd ⟨hmE, htrE⟩ => by
        t_ct_unfold; rw [htrE]
        simpa [hmacMemzeroLeak, h0, tr0, List.append_assoc] using hQ mEnd hmE)
      ?_ (fun _ L _ hL => by
        t_ct_unfold
        exact hL len.toNat (0#64, ()) m tr0 ⟨hpos, Nat.le_refl _, by simp, hm, by simp [iterLeak]⟩)
    rintro B L n ⟨iv, ⟨⟩⟩ mL trL hB hL ⟨hn1, hnLe, rfl, hmL, htrL⟩
    t_ct_unfold; let i := len.toNat - n
    have hi1Lt64 : i + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) len.isLt
    have hst := store_region_u8 0#8 (a := buf) (len := blen) (off := i) (by omega) hble hmL
    rw [show len.toNat - n = i from rfl, bv64_add1_ult hi1Lt64 len, bv64_ofNat_add1 i hi1Lt64]
    refine ⟨hst.1, fun hlt => ?_, fun hge => ?_⟩
    · rw [hlt]; have hi1 : i + 1 < len.toNat := of_decide_eq_true hlt
      have hsub : len.toNat - (len.toNat - (i + 1)) = i + 1 := by omega
      refine hL (len.toNat - (i + 1)) _ _ _ (by omega)
        ⟨by omega, by omega, by rw [hsub], hst.2, ?_⟩
      rw [hsub, htrL]
      simpa [body, List.append_assoc] using doWhileLeak_step tr0 0 i len.toNat body hi1
    · rw [hge]; have heq : i + 1 = len.toNat := by have := of_decide_eq_false hge; omega
      refine hB () _ _ ⟨hst.2, ?_⟩
      rw [htrL]
      simpa [body, List.append_assoc] using doWhileLeak_last tr0 0 i len.toNat body heq
public theorem hmacCopyBytes_ct (Γ : WpEnvG LeakTrace) :
    ∀ xs m tr Q X, hmacCopyBytesCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct Γ hmacCopyBytesBody xs m tr Q X := by
  rintro ⟨dst, src, len, ⟨⟩⟩ m tr Q X ⟨dlen, slen, R, hdFit, hsFit, hdLe, hsLe, hm, hQ⟩
  dsimp only [Func.wpGen, hmacCopyBytesBody]; t_ct_unfold; dsimp only [CmpOp.evalBits]
  by_cases h0 : len = 0#64
  · subst h0; rw [decide_eq_true rfl]
    exact ⟨fun _ => by simpa [hmacCopyBytesLeak] using hQ m hm, fun h => Bool.noConfusion h⟩
  · rw [decide_eq_false h0]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    have hpos : 0 < len.toNat := by
      have : len.toNat ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq (by simpa using hz)); omega
    let body : Nat → LeakTrace := fun i =>
      [.load i8 (src + BitVec.ofNat 64 i), .store i8 (dst + BitVec.ofNat 64 i)]
    let tr0 := tr ++ [.branch false]
    refine wpGen_ct_loop_break_group
      (fun () mEnd trEnd => (region dst dlen ⋆ region src slen ⋆ R) mEnd ∧
        trEnd = tr0 ++ doWhileLeak 0 len.toNat body)
      (fun n (iv, ()) mL trL => 1 ≤ n ∧ n ≤ len.toNat ∧ iv = BitVec.ofNat 64 (len.toNat - n) ∧
        (region dst dlen ⋆ region src slen ⋆ R) mL ∧
        trL = tr0 ++ iterLeak 0 (len.toNat - n) fun j =>
          body j ++ [.branch (decide (j + 1 < len.toNat))])
      (fun _ () mEnd trEnd ⟨hmE, htrE⟩ => by
        t_ct_unfold; rw [htrE]
        simpa [hmacCopyBytesLeak, h0, tr0, List.append_assoc] using hQ mEnd hmE)
      ?_ (fun _ L _ hL => by
        t_ct_unfold
        exact hL len.toNat (0#64, ()) m tr0 ⟨hpos, Nat.le_refl _, by simp, hm, by simp [iterLeak]⟩)
    rintro B L n ⟨iv, ⟨⟩⟩ mL trL hB hL ⟨hn1, hnLe, rfl, hmL, htrL⟩
    t_ct_unfold; let i := len.toNat - n
    have hi1Lt64 : i + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) len.isLt
    obtain ⟨v, hv⟩ := load_region_u8 (a := src) (len := slen) (off := i) (by omega) hsLe
      (sep_ac hmL : (region src slen ⋆ (region dst dlen ⋆ R)) mL)
    have hst := store_region_u8 v (a := dst) (len := dlen) (off := i) (by omega) hdLe
      (sep_ac hmL : (region dst dlen ⋆ (region src slen ⋆ R)) mL)
    rw [show len.toNat - n = i from rfl, bv64_add1_ult hi1Lt64 len, bv64_ofNat_add1 i hi1Lt64]
    refine ⟨v, hv, hst.1, fun hlt => ?_, fun hge => ?_⟩
    · rw [hlt]; have hi1 : i + 1 < len.toNat := of_decide_eq_true hlt
      have hsub : len.toNat - (len.toNat - (i + 1)) = i + 1 := by omega
      refine hL (len.toNat - (i + 1)) _ _ _ (by omega)
        ⟨by omega, by omega, by rw [hsub], sep_ac hst.2, ?_⟩
      rw [hsub, htrL]
      simpa [body, List.append_assoc] using doWhileLeak_step tr0 0 i len.toNat body hi1
    · rw [hge]; have heq : i + 1 = len.toNat := by have := of_decide_eq_false hge; omega
      refine hB () _ _ ⟨sep_ac hst.2, ?_⟩
      rw [htrL]
      simpa [body, List.append_assoc] using doWhileLeak_last tr0 0 i len.toNat body heq
private theorem xorPadRangeK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {dst src pad : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val (ContG LeakTrace) rs} (count start : Nat) (hbound : start + count ≤ 8)
    {m : Mem 64} {tr : LeakTrace} (hm : (region dst 64 ⋆ region src 64 ⋆ R) m)
    (hk : ∀ m', (region dst 64 ⋆ region src 64 ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ iterLeak start count fun i =>
        [.load i64 (src + BitVec.ofNat 64 (8 * i)),
         .store i64 (dst + BitVec.ofNat 64 (8 * i))])) :
    wpGen ObsSem.ct Γ Q X (xorPadRangeK dst src pad count start k) m tr := by
  induction count generalizing start m tr with
  | zero => simpa [xorPadRangeK, iterLeak] using hk m hm
  | succ c ih =>
    dsimp only [xorPadRangeK]; t_ct_unfold
    obtain ⟨v, hv⟩ := load_region_u64 (a := src) (len := 64) (off := 8 * start) (by omega)
      (by decide) (sep_ac hm : (region src 64 ⋆ (region dst 64 ⋆ R)) m)
    have hst := store_region_u64 (v ^^^ pad) (a := dst) (len := 64) (off := 8 * start) (by omega)
      (by decide) (sep_ac hm : (region dst 64 ⋆ (region src 64 ⋆ R)) m)
    exact ⟨v, hv, hst.1, ih (start + 1) (by omega) (sep_ac hst.2) fun m' hm' => by
      simpa only [iterLeak, List.cons_append, List.nil_append, List.append_assoc] using hk m' hm'⟩
public theorem hmacXorPad64_ct (Γ : WpEnvG LeakTrace) :
    ∀ xs m tr Q X, hmacXorPad64CtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct Γ hmacXorPad64Body xs m tr Q X := by
  rintro ⟨dst, src, pad, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  exact xorPadRangeK_ct 8 0 (by decide) hm fun m' hm' => by t_ct_unfold; exact hQ m' hm'
private theorem sha256Round1K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} (a b c d e f g h kt wt : Word)
    (k : Word → Word → Word → Word → Word → Word → Word → Word → Expr Val (ContG LeakTrace) rs)
    {m : Mem 64} {tr : LeakTrace}
    (hk : ∀ a' b' c' d' e' f' g' h', wpGen ObsSem.ct Γ Q X (k a' b' c' d' e' f' g' h') m tr) :
    wpGen ObsSem.ct Γ Q X (sha256Round1K a b c d e f g h kt wt k) m tr := by
  dsimp only [sha256Round1K]; t_ct_unfold; exact hk _ _ _ _ _ _ _ _
public theorem sha256CompressW_ct (Γ : WpEnvG LeakTrace) :
    ∀ xs m tr Q X, sha256CompressWCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct Γ sha256CompressWBody xs m tr Q X := by
  rintro ⟨st, blk, kptr, wptr, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wpGen, sha256CompressWBody]; t_ct_unfold
  have hms : (region st 32 ⋆ (region blk 64 ⋆ region kptr 256 ⋆ region wptr 64 ⋆ R)) m := sep_ac hm
  have hl o (ho : o + 4 ≤ 32) := load_region_u32 (a := st) (len := 32) (off := o) ho (by decide) hms
  have l0 := hl 0 (by decide); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at l0
  obtain ⟨h0, hl0⟩ := l0; obtain ⟨h1, hl1⟩ := hl 4 (by decide)
  obtain ⟨h2, hl2⟩ := hl 8 (by decide); obtain ⟨h3, hl3⟩ := hl 12 (by decide)
  obtain ⟨h4, hl4⟩ := hl 16 (by decide); obtain ⟨h5, hl5⟩ := hl 20 (by decide)
  obtain ⟨h6, hl6⟩ := hl 24 (by decide); obtain ⟨h7, hl7⟩ := hl 28 (by decide)
  refine ⟨h0, hl0, h1, hl1, h2, hl2, h3, hl3, h4, hl4, h5, hl5, h6, hl6, h7, hl7, ?_⟩
  let InvM : Mem 64 → Prop :=
    region st 32 ⋆ region blk 64 ⋆ region kptr 256 ⋆ region wptr 64 ⋆ R
  let body1 : Nat → LeakTrace := fun i =>
    [.load i32 (blk + BitVec.ofNat 64 (4 * i)),
     .store i32 (wptr + BitVec.ofNat 64 (4 * i)),
     .load i32 (kptr + BitVec.ofNat 64 (4 * i))]
  let body2 : Nat → LeakTrace := fun i =>
    [.load i32 (wptr + BitVec.ofNat 64 (4 * (i % 16))),
     .load i32 (wptr + BitVec.ofNat 64 (4 * ((i + 9) % 16))),
     .load i32 (wptr + BitVec.ofNat 64 (4 * ((i + 1) % 16))),
     .load i32 (wptr + BitVec.ofNat 64 (4 * ((i + 14) % 16))),
     .store i32 (wptr + BitVec.ofNat 64 (4 * (i % 16))),
     .load i32 (kptr + BitVec.ofNat 64 (4 * i))]
  let tr0 := tr ++ loads8_32 st
  let tr1 := tr0 ++ doWhileLeak 0 16 body1
  refine wpGen_ct_loop_break_group (lpTs := [i64, i32, i32, i32, i32, i32, i32, i32, i32])
    (fun _ m1 tr1' => InvM m1 ∧ tr1' = tr1)
    (fun n p mL trL => 1 ≤ n ∧ n ≤ 16 ∧
      p.1 = BitVec.ofNat 64 (16 - n) ∧ InvM mL ∧
      trL = tr0 ++ iterLeak 0 (16 - n) fun i => body1 i ++ [.branch (decide (i + 1 < 16))])
    ?_ ?_ (fun _ L1 _ hL1 => by
      t_ct_unfold
      refine hL1 16 (0, _, _, _, _, _, _, _, _, ()) m _ ⟨by decide, Nat.le_refl _, rfl, hm, ?_⟩
      dsimp only [tr0, loads8_32, iterLeak]
      simp only [List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
      rfl)
  · rintro _ ⟨ma, mb, mc, md, me, mf, mg, mh, ⟨⟩⟩ m1 tr1' ⟨hm1, rfl⟩
    dsimp only [Blocks.get_here]
    refine wpGen_ct_loop_break_group (lpTs := [i64, i32, i32, i32, i32, i32, i32, i32, i32])
      (fun _ m2 tr2 => InvM m2 ∧ tr2 = tr1 ++ doWhileLeak 16 48 body2)
      (fun n p mL trL => 1 ≤ n ∧ n ≤ 48 ∧
        p.1 = BitVec.ofNat 64 (64 - n) ∧ InvM mL ∧
        trL = tr1 ++ iterLeak 16 (48 - n) fun i => body2 i ++ [.branch (decide (i + 1 < 64))])
      ?_ ?_ (fun _ L2 _ hL2 => by
        t_ct_unfold
        exact hL2 48 (16, _, _, _, _, _, _, _, _, ()) m1 tr1
          ⟨by decide, Nat.le_refl _, rfl, hm1, by simp [iterLeak]⟩)
    · rintro _ ⟨oa, ob, oc, od, oe, of_, og, oh, ⟨⟩⟩ m2 tr2 ⟨hm2, rfl⟩
      t_ct_unfold; dsimp only [InvM] at hm2
      have s := store8_32_ct st (oa + h0) (ob + h1) (oc + h2) (od + h3) (oe + h4) (of_ + h5)
        (og + h6) (oh + h7) (sep_ac hm2 :
          (region st 32 ⋆ (region blk 64 ⋆ region kptr 256 ⋆ region wptr 64 ⋆ R)) m2)
      exact ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
        s.2.2.2.2.2.2.2.1, by
          simpa [sha256CompressWLeak, tr1, tr0, stores8_32, List.append_assoc,
            BitVec.ofNat_eq_ofNat] using hQ _ (sep_ac s.2.2.2.2.2.2.2.2)⟩
    · rintro B2 L2 n ⟨t, a, b, c, d, e, f, g, h, ⟨⟩⟩ mL trL hB2 hL2 ⟨hn1, hn48, htEq, hmL, htrL⟩
      change t = BitVec.ofNat 64 (64 - n) at htEq; subst htEq
      t_ct_unfold; dsimp only [InvM] at hmL; let i := 64 - n
      have hm16 k : 4 * ((i + k) % 16) + 4 ≤ 64 := by
        have := Nat.mod_lt (i + k) (by decide : 0 < 16); omega
      have hmw : (region wptr 64 ⋆ (region st 32 ⋆ region blk 64 ⋆ region kptr 256 ⋆ R)) mL :=
        sep_ac hmL
      have hldW k := load_region_u32 (a := wptr) (len := 64) (off := 4 * ((i + k) % 16))
        (hm16 k) (by decide) hmw
      have hr0 : (BitVec.ofNat 64 i &&& 15#64) <<< ((2#64).toNat % 64) =
          BitVec.ofNat 64 (4 * (i % 16)) := by simpa using bv64_ring32_mod16 i 0 (by omega)
      rw [show 64 - n = i from rfl, hr0]
      obtain ⟨w16, hw16⟩ : ∃ v, loadVal mL i32 (wptr + BitVec.ofNat 64 (4 * (i % 16))) = some v :=
        by simpa only [Nat.add_zero] using hldW 0
      rw [bv64_ring32_mod16 i 9 (by omega)]; obtain ⟨w7, hw7⟩ := hldW 9
      rw [bv64_ring32_mod16 i 1 (by omega)]; obtain ⟨w15, hw15⟩ := hldW 1
      rw [bv64_ring32_mod16 i 14 (by omega)]; obtain ⟨w2, hw2⟩ := hldW 14
      refine ⟨w16, hw16, w7, hw7, w15, hw15, w2, hw2, ?_⟩
      let s0 := w15.rotateRight ((7#32).toNat % 32) ^^^
        w15.rotateRight ((18#32).toNat % 32) ^^^ (w15 >>> ((3#32).toNat % 32))
      let s1 := w2.rotateRight ((17#32).toNat % 32) ^^^
        w2.rotateRight ((19#32).toNat % 32) ^^^ (w2 >>> ((10#32).toNat % 32))
      let mSt := storeMem mL i32 (wptr + BitVec.ofNat 64 (4 * (i % 16))) (w16 + w7 + s0 + s1)
      obtain ⟨hokSt, hmSt⟩ := store_region_u32 (w16 + w7 + s0 + s1) (a := wptr) (len := 64)
        (off := 4 * (i % 16)) (by simpa using hm16 0) (by decide) hmw
      refine ⟨hokSt, ?_⟩
      rw [bv64_shl2_eq]
      obtain ⟨kt, hkt⟩ := load_region_u32 (a := kptr) (len := 256) (off := 4 * i) (by omega)
        (by decide) (sep_ac hmSt :
          (region kptr 256 ⋆ (region st 32 ⋆ region blk 64 ⋆ region wptr 64 ⋆ R)) mSt)
      refine ⟨kt, hkt, sha256Round1K_ct _ _ _ _ _ _ _ _ kt _ _ fun _ _ _ _ _ _ _ _ => ?_⟩
      t_ct_unfold
      rw [bv64_add1_ult (i := i) (by omega) 64#64, bv64_ofNat_add1 i (by omega),
        show (64#64).toNat = 64 from rfl]
      have hmNext : InvM mSt := by dsimp only [InvM]; exact sep_ac hmSt
      refine ⟨fun hlt => ?_, fun hge => ?_⟩
      · rw [hlt]; have hi1 : (48 - n) + 1 < 48 := by have := of_decide_eq_true hlt; omega
        have hsub : 48 - (64 - (i + 1)) = 48 - n + 1 := by omega
        refine hL2 (64 - (i + 1)) _ _ _ (by omega) ⟨by omega, by omega,
          by dsimp; rw [show 64 - (64 - (i + 1)) = i + 1 by omega], hmNext, ?_⟩
        rw [hsub, htrL]
        simpa [body2, List.append_assoc, show 16 + (48 - n) = i by omega] using
          doWhileLeak_step tr1 16 (48 - n) 48 body2 hi1
      · rw [hge]; have heq : (48 - n) + 1 = 48 := by have := of_decide_eq_false hge; omega
        refine hB2 _ _ _ ⟨hmNext, ?_⟩
        rw [htrL]
        simpa [body2, List.append_assoc, show 16 + (48 - n) = i by omega] using
          doWhileLeak_last tr1 16 (48 - n) 48 body2 heq
  · rintro B1 L1 n ⟨t, a, b, c, d, e, f, g, h, ⟨⟩⟩ mL trL hB1 hL1 ⟨hn1, hn16, htEq, hmL, htrL⟩
    change t = BitVec.ofNat 64 (16 - n) at htEq; subst htEq
    t_ct_unfold; dsimp only [InvM] at hmL; let i := 16 - n
    rw [show 16 - n = i from rfl, bv64_shl2_eq]
    obtain ⟨rw, hrw⟩ := load_region_u32 (a := blk) (len := 64) (off := 4 * i) (by omega) (by decide)
      (sep_ac hmL : (region blk 64 ⋆ (region st 32 ⋆ region kptr 256 ⋆ region wptr 64 ⋆ R)) mL)
    let mSt1 := storeMem mL i32 (wptr + BitVec.ofNat 64 (4 * i)) (bswapBits rw)
    have hst := store_region_u32 (bswapBits rw) (a := wptr) (len := 64) (off := 4 * i) (by omega)
      (by decide)
      (sep_ac hmL : (region wptr 64 ⋆ (region st 32 ⋆ region blk 64 ⋆ region kptr 256 ⋆ R)) mL)
    obtain ⟨kt, hkt⟩ := load_region_u32 (a := kptr) (len := 256) (off := 4 * i) (by omega)
      (by decide) (sep_ac hst.2 :
        (region kptr 256 ⋆ (region st 32 ⋆ region blk 64 ⋆ region wptr 64 ⋆ R)) mSt1)
    refine ⟨rw, hrw, hst.1, kt, hkt,
      sha256Round1K_ct _ _ _ _ _ _ _ _ kt _ _ fun _ _ _ _ _ _ _ _ => ?_⟩
    t_ct_unfold
    rw [bv64_add1_ult (i := i) (by omega) 16#64, bv64_ofNat_add1 i (by omega),
        show (16#64).toNat = 16 from rfl]
    have hmNext : InvM mSt1 := by dsimp only [InvM]; exact sep_ac hst.2
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · rw [hlt]; have hi1 : i + 1 < 16 := of_decide_eq_true hlt
      have hsub : 16 - (16 - (i + 1)) = i + 1 := by omega
      refine hL1 (16 - (i + 1)) _ _ _ (by omega)
        ⟨by omega, by omega, by dsimp; rw [hsub], hmNext, ?_⟩
      rw [hsub, htrL]
      simpa [body1, i, List.append_assoc] using doWhileLeak_step tr0 0 i 16 body1 hi1
    · rw [hge]; have heq : i + 1 = 16 := by have := of_decide_eq_false hge; omega
      refine hB1 _ _ _ ⟨hmNext, ?_⟩
      rw [htrL]
      simpa [body1, tr1, i, List.append_assoc] using doWhileLeak_last tr0 0 i 16 body1 heq
public theorem ctCall0 {rs as : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {f : Sym} {args : Tup (Arg Val) as} {k : Tup Val [] → Expr Val (ContG LeakTrace) rs}
    {P R : Mem 64 → Prop} {l : LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (hhas : ∀ Q0 X0, ctSpec0 P l Q0 m (tr ++ [.call f]) →
      hmacHkdfCtEnv.call f as [] (vals args) m (tr ++ [.call f]) Q0 X0)
    (hm : (P ⋆ R) m)
    (hk : ∀ m', (P ⋆ R) m' →
      wpGen ObsSem.ct hmacHkdfCtEnv Q X (k ()) m' ((tr ++ [.call f]) ++ l)) :
    wpGen ObsSem.ct hmacHkdfCtEnv Q X (.call (as := as) (bs := []) f args k) m tr :=
  wpGen_ct_call_has (fun _ m' tr' => (P ⋆ R) m' ∧ tr' = (tr ++ [.call f]) ++ l)
    (hhas _ _ ⟨R, hm, fun _ hm' => ⟨hm', rfl⟩⟩) fun () m' _ ⟨hm', htr'⟩ => htr' ▸ hk m' hm'
public theorem ctCallMemzero {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {buf len : Arg Val i64} {k : Tup Val [] → Expr Val (ContG LeakTrace) rs}
    {blen : Nat} {R : Mem 64 → Prop} {m : Mem 64} {tr : LeakTrace}
    (hfit : len.val.toNat ≤ blen) (hble : blen ≤ 2 ^ 64) (hm : (region buf.val blen ⋆ R) m)
    (hk : ∀ m', (region buf.val blen ⋆ R) m' → wpGen ObsSem.ct hmacHkdfCtEnv Q X (k ()) m'
      ((tr ++ [.call "hmac_memzero"]) ++ hmacMemzeroLeak buf.val len.val)) :
    wpGen ObsSem.ct hmacHkdfCtEnv Q X
      (.call (as := [i64, i64]) (bs := []) "hmac_memzero" (buf, len, ()) k) m tr :=
  wpGen_ct_call_has (fun _ m' tr' => (region buf.val blen ⋆ R) m' ∧
      tr' = (tr ++ [.call "hmac_memzero"]) ++ hmacMemzeroLeak buf.val len.val)
    ⟨blen, R, hfit, hble, hm, fun _ hm' => ⟨hm', rfl⟩⟩
    fun () m' _ ⟨hm', htr'⟩ => htr' ▸ hk m' hm'
public theorem ctCallCopy {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {dst src len : Arg Val i64} {k : Tup Val [] → Expr Val (ContG LeakTrace) rs}
    {dlen slen : Nat} {R : Mem 64 → Prop} {m : Mem 64} {tr : LeakTrace}
    (hd : len.val.toNat ≤ dlen) (hs : len.val.toNat ≤ slen)
    (hdLe : dlen ≤ 2 ^ 64) (hsLe : slen ≤ 2 ^ 64)
    (hm : (region dst.val dlen ⋆ region src.val slen ⋆ R) m)
    (hk : ∀ m', (region dst.val dlen ⋆ region src.val slen ⋆ R) m' →
      wpGen ObsSem.ct hmacHkdfCtEnv Q X (k ()) m'
        ((tr ++ [.call "hmac_copy_bytes"]) ++ hmacCopyBytesLeak dst.val src.val len.val)) :
    wpGen ObsSem.ct hmacHkdfCtEnv Q X
      (.call (as := [i64, i64, i64]) (bs := []) "hmac_copy_bytes" (dst, src, len, ()) k) m tr :=
  wpGen_ct_call_has (fun _ m' tr' => (region dst.val dlen ⋆ region src.val slen ⋆ R) m' ∧
      tr' = (tr ++ [.call "hmac_copy_bytes"]) ++ hmacCopyBytesLeak dst.val src.val len.val)
    ⟨dlen, slen, R, hd, hs, hdLe, hsLe, hm, fun _ hm' => ⟨hm', rfl⟩⟩
    fun () m' _ ⟨hm', htr'⟩ => htr' ▸ hk m' hm'
public theorem ctCallUpdate {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {ctx tot data len kptr : Arg Val i64} {k : Tup Val [i64] → Expr Val (ContG LeakTrace) rs}
    {dlen : Nat} {R : Mem 64 → Prop} {m : Mem 64} {tr : LeakTrace}
    (hd : len.val.toNat ≤ dlen) (hdLe : dlen ≤ 2 ^ 64)
    (hm : (region ctx.val 160 ⋆ region data.val dlen ⋆ region kptr.val 256 ⋆ R) m)
    (hk : ∀ m', (region ctx.val 160 ⋆ region data.val dlen ⋆ region kptr.val 256 ⋆ R) m' →
      wpGen ObsSem.ct hmacHkdfCtEnv Q X (k (tot.val + len.val, ())) m'
        ((tr ++ [.call "sha256_ctx_update"]) ++
          sha256CtxUpdateLeak ctx.val tot.val data.val len.val kptr.val)) :
    wpGen ObsSem.ct hmacHkdfCtEnv Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "sha256_ctx_update" (ctx, tot, data, len, kptr, ()) k) m tr := by
  have hsp : region data.val dlen = (region data.val len.val.toNat ⋆
      region (data.val + BitVec.ofNat 64 len.val.toNat) (dlen - len.val.toNat)) := by
    conv => lhs; rw [show dlen = len.val.toNat + (dlen - len.val.toNat) by omega]
    exact region_split (by omega)
  let R1 := region (data.val + BitVec.ofNat 64 len.val.toNat) (dlen - len.val.toNat) ⋆ R
  have hmS := hm; rw [hsp] at hmS
  refine wpGen_ct_call_has (fun r m' tr' => r = (tot.val + len.val, ()) ∧
      (region ctx.val 160 ⋆ region data.val len.val.toNat ⋆ region kptr.val 256 ⋆ R1) m' ∧
      tr' = (tr ++ [.call "sha256_ctx_update"]) ++
        sha256CtxUpdateLeak ctx.val tot.val data.val len.val kptr.val)
    ⟨R1, by dsimp only [R1]; exact sep_ac hmS, fun _ hm' => ⟨rfl, hm', rfl⟩⟩ ?_
  rintro _ m' _ ⟨rfl, hm', rfl⟩; dsimp only [R1] at hm'
  have hmM : (region ctx.val 160 ⋆ (region data.val len.val.toNat ⋆
      region (data.val + BitVec.ofNat 64 len.val.toNat) (dlen - len.val.toNat)) ⋆
      region kptr.val 256 ⋆ R) m' := sep_ac hm'
  rw [← hsp] at hmM; exact hk m' hmM
public theorem sha256CompressBlocks_ct :
    ∀ xs m tr Q X, sha256CompressBlocksCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct hmacHkdfCtEnv sha256CompressBlocksBody xs m tr Q X := by
  rintro ⟨st, data, nblocks, kptr, wptr, ⟨⟩⟩ m tr Q X ⟨dataLen, R, hfit, hdLe, hm, hQ⟩
  dsimp only [Func.wpGen, sha256CompressBlocksBody]; t_ct_unfold; dsimp only [CmpOp.evalBits]
  by_cases h0 : nblocks = 0#64
  · subst h0; rw [decide_eq_true rfl]
    exact ⟨fun _ => by simpa [sha256CompressBlocksLeak] using hQ m hm, fun h => Bool.noConfusion h⟩
  · rw [decide_eq_false h0]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    have hpos : 0 < nblocks.toNat := by
      have : nblocks.toNat ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq (by simpa using hz)); omega
    let InvM : Mem 64 → Prop :=
      region st 32 ⋆ region data dataLen ⋆ region kptr 256 ⋆ region wptr 64 ⋆ R
    let body : Nat → LeakTrace := fun i =>
      [.call "sha256_compress_w"] ++
        sha256CompressWLeak st (data + BitVec.ofNat 64 (64 * i)) kptr wptr
    let tr0 := tr ++ [.branch false]
    refine wpGen_ct_loop_break_group
      (fun () mEnd trEnd => InvM mEnd ∧ trEnd = tr0 ++ doWhileLeak 0 nblocks.toNat body)
      (fun n (iv, ptr, ()) mL trL => 1 ≤ n ∧ n ≤ nblocks.toNat ∧
        iv = BitVec.ofNat 64 (nblocks.toNat - n) ∧
        ptr = data + BitVec.ofNat 64 (64 * (nblocks.toNat - n)) ∧ InvM mL ∧
        trL = tr0 ++ iterLeak 0 (nblocks.toNat - n) fun j =>
          body j ++ [.branch (decide (j + 1 < nblocks.toNat))])
      (fun _ () mEnd trEnd ⟨hmE, htrE⟩ => by
        t_ct_unfold; dsimp only [InvM] at hmE; rw [htrE]
        have hEnd := hQ mEnd hmE
        dsimp only [sha256CompressBlocksLeak, tr0, body] at hEnd ⊢
        rw [ite_eq_right h0] at hEnd
        simpa only [List.cons_append, List.nil_append, List.append_assoc] using hEnd)
      ?_ (fun _ L _ hL => by
        t_ct_unfold
        exact hL nblocks.toNat (0#64, data, ()) m tr0
          ⟨hpos, Nat.le_refl _, by simp, by simp [Nat.sub_self], hm, by simp [iterLeak]⟩)
    rintro B L n ⟨iv, ptr, ⟨⟩⟩ mL trL hB hL ⟨hn1, hnLe, rfl, rfl, hmL, htrL⟩
    dsimp only [Blocks.get_here, InvM] at hmL ⊢; let i := nblocks.toNat - n
    have hi1Lt64 : i + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) nblocks.isLt
    have hsp := region_slice data (off := 64 * i) (slice := 64) (len := dataLen) (by omega) hdLe
    have hmS := hmL; rw [hsp] at hmS
    let Rf := region data (64 * i) ⋆ region (data + BitVec.ofNat 64 (64 * i + 64))
      (dataLen - 64 * i - 64) ⋆ R
    refine ctCall0 (P := region st 32 ⋆ region (data + BitVec.ofNat 64 (64 * i)) 64 ⋆
        region kptr 256 ⋆ region wptr 64) (R := Rf)
      (fun _ _ h => h)
      (by dsimp only [Rf]; exact sep_ac hmS) fun m1 hm1 => ?_
    t_ct_unfold; dsimp only [Rf] at hm1
    have hmM : (region st 32 ⋆ (region data (64 * i) ⋆ region (data + BitVec.ofNat 64 (64 * i)) 64 ⋆
        region (data + BitVec.ofNat 64 (64 * i + 64)) (dataLen - 64 * i - 64)) ⋆
        region kptr 256 ⋆ region wptr 64 ⋆ R) m1 := sep_ac hm1
    rw [← hsp] at hmM
    rw [show nblocks.toNat - n = i from rfl, bv64_add1_ult hi1Lt64 nblocks,
        bv64_ofNat_add1 i hi1Lt64]
    have hptrNext : data + BitVec.ofNat 64 (64 * i) + 64#64 =
        data + BitVec.ofNat 64 (64 * (i + 1)) := by
      rw [show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, bv_add_ofNat_add,
          show 64 * i + 64 = 64 * (i + 1) by omega]
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · rw [hlt]; have hi1 : i + 1 < nblocks.toNat := of_decide_eq_true hlt
      have hsub : nblocks.toNat - (nblocks.toNat - (i + 1)) = i + 1 := by omega
      refine hL (nblocks.toNat - (i + 1)) _ _ _ (by omega)
        ⟨by omega, by omega, by rw [hsub], by rw [hsub, hptrNext], hmM, ?_⟩
      rw [hsub, htrL]
      simpa [body, List.append_assoc] using doWhileLeak_step tr0 0 i nblocks.toNat body hi1
    · rw [hge]; have heq : i + 1 = nblocks.toNat := by have := of_decide_eq_false hge; omega
      refine hB () _ _ ⟨hmM, ?_⟩
      rw [htrL]
      simpa [body, List.append_assoc] using doWhileLeak_last tr0 0 i nblocks.toNat body heq
public theorem split_ctx160 (ctx : BitVec 64) :
    region ctx 160 = (region ctx 32 ⋆ region (ctx + 32#64) 64 ⋆ region (ctx + 96#64) 64) := by
  rw [show (160 : Nat) = 32 + (64 + 64) from rfl, region_split (by decide),
    region_split (by decide), bv_add_ofNat_add]
  simp only [Nat.reduceAdd]; ac_rfl
private theorem sha256CtxUpdate_aligned_ct {ctx totA datA lenA kptr : BitVec 64}
    {R1 : Mem 64 → Prop} {m : Mem 64} {tr : LeakTrace}
    {Q : PostG LeakTrace [i64]} {X : XPostG LeakTrace}
    (hm : (region ctx 160 ⋆ region datA lenA.toNat ⋆ region kptr 256 ⋆ R1) m)
    (hk : ∀ m', (region ctx 160 ⋆ region datA lenA.toNat ⋆ region kptr 256 ⋆ R1) m' →
      Q (totA + lenA, ()) m' (tr ++ sha256CtxUpdateAlignedLeak ctx datA lenA kptr)) :
    wpGen ObsSem.ct hmacHkdfCtEnv Q X
      (.let_ (op2 (.lshr i64) (.var lenA) (.imm 6)) fun (nblk, ()) =>
       .let_ (op2 (.and i64) (.var lenA) (.imm 63)) fun (rem, ()) =>
       .let_ (op2 (.shl i64) (.var nblk) (.imm 6)) fun (off, ()) =>
       .call (as := [i64, i64, i64, i64, i64]) (bs := []) "sha256_compress_blocks"
         (.var ctx, .var datA, .var nblk, .var kptr, .var (ctx + 96#64), ()) fun () =>
       .let_ (op2 (.add i64) (.var datA) (.var off)) fun (tail, ()) =>
       .call (as := [i64, i64, i64]) (bs := []) "hmac_copy_bytes"
         (.var (ctx + 32#64), .var tail, .var rem, ()) fun () =>
       .let_ (op2 (.add i64) (.var totA) (.var lenA)) fun (ntotA, ()) =>
       .ret (.var ntotA, ())) m tr := by
  t_ct_unfold
  obtain ⟨hq, hrem, hoff⟩ := bv64_mod64_split lenA
  have hlenFit : lenA.toNat ≤ 2 ^ 64 := Nat.le_of_lt lenA.isLt
  have hspCtx := split_ctx160 ctx; have hm0 := hm; rw [hspCtx] at hm0
  refine wpGen_ct_call_has (fun _ m1 tr1 =>
      (region ctx 32 ⋆ region datA lenA.toNat ⋆ region kptr 256 ⋆ region (ctx + 96#64) 64 ⋆
        (region (ctx + 32#64) 64 ⋆ R1)) m1 ∧
      tr1 = (tr ++ [.call "sha256_compress_blocks"]) ++
        sha256CompressBlocksLeak ctx datA (lenA >>> (6 : Nat)) kptr (ctx + 96#64))
    ⟨lenA.toNat, region (ctx + 32#64) 64 ⋆ R1,
      by change 64 * (lenA >>> (6 : Nat)).toNat ≤ _; rw [hq]; exact Nat.mul_div_le _ _,
      hlenFit, by dsimp only [Arg.val]; exact sep_ac hm0, fun _ hm1 => ⟨hm1, rfl⟩⟩ ?_
  rintro ⟨⟩ m1 _ ⟨hm1, rfl⟩; t_ct_unfold
  have hdiv : 64 * (lenA.toNat / 64) + lenA.toNat % 64 = lenA.toNat := Nat.div_add_mod _ _
  have hspDat : region datA lenA.toNat = (region datA (64 * (lenA.toNat / 64)) ⋆
      region (datA + BitVec.ofNat 64 (64 * (lenA.toNat / 64))) (lenA.toNat % 64)) := by
    conv => lhs; rw [← hdiv]
    exact region_split (by omega)
  have hm1S := hm1; rw [hspDat] at hm1S
  refine ctCallCopy (dlen := 64) (slen := lenA.toNat % 64)
    (R := region ctx 32 ⋆ region (ctx + 96#64) 64 ⋆ region datA (64 * (lenA.toNat / 64)) ⋆
      region kptr 256 ⋆ R1)
    (by dsimp only [Arg.val]; rw [hrem]; exact Nat.le_of_lt (Nat.mod_lt _ (by decide)))
    (by dsimp only [Arg.val]; rw [hrem]; exact Nat.le_refl _) (by decide) (by omega)
    (by dsimp only [Arg.val]; rw [show ((lenA >>> ((6#64).toNat % 64)) <<< ((6#64).toNat % 64)) =
          BitVec.ofNat 64 (64 * (lenA.toNat / 64)) from hoff]; exact sep_ac hm1S)
    fun m2 hm2 => ?_
  t_ct_unfold; dsimp only [Arg.val] at hm2
  rw [show ((lenA >>> ((6#64).toNat % 64)) <<< ((6#64).toNat % 64)) =
        BitVec.ofNat 64 (64 * (lenA.toNat / 64)) from hoff] at hm2
  have hm2M : ((region ctx 32 ⋆ region (ctx + 32#64) 64 ⋆ region (ctx + 96#64) 64) ⋆
      (region datA (64 * (lenA.toNat / 64)) ⋆
        region (datA + BitVec.ofNat 64 (64 * (lenA.toNat / 64))) (lenA.toNat % 64)) ⋆
      region kptr 256 ⋆ R1) m2 := sep_ac hm2
  rw [← hspCtx, ← hspDat] at hm2M
  simpa [sha256CtxUpdateAlignedLeak, List.append_assoc, BitVec.ofNat_eq_ofNat] using hk m2 hm2M
public theorem sha256CtxUpdate_ct :
    ∀ xs m tr Q X, sha256CtxUpdateCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct hmacHkdfCtEnv sha256CtxUpdateBody xs m tr Q X := by
  rintro ⟨(ctx : BitVec 64), (total : BitVec 64), (data : BitVec 64), (len : BitVec 64),
    (kptr : BitVec 64), ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wpGen, sha256CtxUpdateBody]; t_ct_unfold
  refine wpGen_ct_join_group (ts := [i64, i64, i64])
    (fun (totA, datA, lenA, ()) mA trA => ∃ R1, totA + lenA = total + len ∧
      (region ctx 160 ⋆ region datA lenA.toNat ⋆ region kptr 256 ⋆ R1) mA ∧
      (∀ m', (region ctx 160 ⋆ region datA lenA.toNat ⋆ region kptr 256 ⋆ R1) m' →
        (region ctx 160 ⋆ region data len.toNat ⋆ region kptr 256 ⋆ R) m') ∧
      trA ++ sha256CtxUpdateAlignedLeak ctx datA lenA kptr =
        tr ++ sha256CtxUpdateLeak ctx total data len kptr)
    (fun _ ⟨totA, datA, lenA, ⟨⟩⟩ mA trA ⟨R1, htotEq, hmA, hback, htrEq⟩ =>
      sha256CtxUpdate_aligned_ct hmA fun m' hm' => htotEq ▸ htrEq ▸ hQ m' (hback m' hm'))
    fun Jal hJal => ?_
  t_ct_unfold; dsimp only [CmpOp.evalBits]
  let blen := total &&& 63#64
  have hblenLt : blen.toNat < 64 := by
    rw [(bv64_mod64_split total).2.1]; exact Nat.mod_lt _ (by decide)
  have hblenBv : BitVec.ofNat 64 blen.toNat = blen := BitVec.eq_of_toNat_eq (by simp)
  change (decide (blen = 0#64) = true → _) ∧ (decide (blen = 0#64) = false → _)
  by_cases h0 : blen = 0#64
  · rw [decide_eq_true h0]; refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    exact hJal (total, data, len, ()) m (tr ++ [.branch true])
      ⟨R, rfl, hm, fun _ h => h, by simp [sha256CtxUpdateLeak, blen, h0, List.append_assoc]⟩
  · rw [decide_eq_false h0]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    let need := 64#64 - blen
    have hneedNat : need.toNat = 64 - blen.toNat := by
      simp only [need, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hneedBv : BitVec.ofNat 64 need.toNat = need := BitVec.eq_of_toNat_eq (by simp)
    have hspCtx := split_ctx160 ctx
    have hspBuf : region (ctx + 32#64) 64 =
        (region (ctx + 32#64) blen.toNat ⋆ region ((ctx + 32#64) + blen) need.toNat) := by
      have hs := region_split (a := ctx + 32#64) (n1 := blen.toNat) (n2 := need.toNat) (by omega)
      rwa [hblenBv, show blen.toNat + need.toNat = 64 by omega] at hs
    change (need.ule len = true → _) ∧ (need.ule len = false → _)
    by_cases hfill : need.ule len = true
    · rw [hfill]; refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
      have hneedLe : need.toNat ≤ len.toNat := by simpa [BitVec.ule] using hfill
      have hlenLt64 : len.toNat < 2 ^ 64 := len.isLt
      have hsubNat : (len - need).toNat = len.toNat - need.toNat := by
        simp only [BitVec.toNat_sub]; omega
      have hspDat : region data len.toNat =
          (region data need.toNat ⋆ region (data + need) (len - need).toNat) := by
        have hs := region_split (a := data) (n1 := need.toNat) (n2 := (len - need).toNat)
          (by omega)
        rwa [hneedBv, show need.toNat + (len - need).toNat = len.toNat by omega] at hs
      have hmS := hm; rw [hspCtx, hspBuf, hspDat] at hmS
      let Rf1 := region ctx 32 ⋆ region (ctx + 32#64) blen.toNat ⋆ region (ctx + 96#64) 64 ⋆
        region (data + need) (len - need).toNat ⋆ region kptr 256 ⋆ R
      refine ctCallCopy (dlen := need.toNat) (slen := need.toNat) (R := Rf1)
        (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega)
        (by dsimp only [Arg.val, Rf1, blen, need] at hmS ⊢; exact sep_ac hmS) fun m1 hm1 => ?_
      dsimp only [Arg.val, Rf1, blen, need] at hm1 hspBuf
      have hm1B : (region ctx 32 ⋆ (region (ctx + 32#64) (total &&& 63#64).toNat ⋆
          region ((ctx + 32#64) + (total &&& 63#64)) (64#64 - (total &&& 63#64)).toNat) ⋆
          region kptr 256 ⋆ region (ctx + 96#64) 64 ⋆
          (region data (64#64 - (total &&& 63#64)).toNat ⋆
            region (data + (64#64 - (total &&& 63#64)))
              (len - (64#64 - (total &&& 63#64))).toNat ⋆ R)) m1 := sep_ac hm1
      rw [← hspBuf] at hm1B
      let Rf2 := region data need.toNat ⋆ region (data + need) (len - need).toNat ⋆ R
      refine ctCall0 (P := region ctx 32 ⋆ region (ctx + 32#64) 64 ⋆
          region kptr 256 ⋆ region (ctx + 96#64) 64) (R := Rf2) (fun _ _ h => h)
        (by dsimp only [Rf2, blen, need] at hm1B ⊢; exact sep_ac hm1B) fun m2 hm2 => ?_
      t_ct_unfold; dsimp only [Rf2] at hm2
      have hm2C : ((region ctx 32 ⋆ region (ctx + 32#64) 64 ⋆ region (ctx + 96#64) 64) ⋆
          region (data + need) (len - need).toNat ⋆ region kptr 256 ⋆
          (region data need.toNat ⋆ R)) m2 := sep_ac hm2
      rw [← hspCtx] at hm2C
      have htotAdd : (total + need) + (len - need) = total + len := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_add total need, hsubNat, BitVec.toNat_add total len,
            Nat.mod_add_mod, show total.toNat + need.toNat + (len.toNat - need.toNat) =
              total.toNat + len.toNat by omega]
      refine hJal (total + need, data + need, len - need, ()) m2 _
        ⟨region data need.toNat ⋆ R, htotAdd, hm2C, fun m' hm' => ?_, ?_⟩
      · have hmM : (region ctx 160 ⋆ (region data need.toNat ⋆
            region (data + need) (len - need).toNat) ⋆ region kptr 256 ⋆ R) m' := sep_ac hm'
        rwa [← hspDat] at hmM
      · simp [sha256CtxUpdateLeak, blen, need, h0, hfill, List.append_assoc, BitVec.ofNat_eq_ofNat]
    · have hfillF : need.ule len = false := Bool.eq_false_iff.mpr hfill
      rw [hfillF]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
      have hlenLt : len.toNat < need.toNat := by
        have : ¬ need.toNat ≤ len.toNat := by simpa [BitVec.ule] using hfill
        omega
      have hmS := hm; rw [hspCtx, hspBuf] at hmS
      let Rf3 := region ctx 32 ⋆ region (ctx + 32#64) blen.toNat ⋆ region (ctx + 96#64) 64 ⋆
        region kptr 256 ⋆ R
      refine ctCallCopy (dlen := need.toNat) (slen := len.toNat) (R := Rf3)
        (Nat.le_of_lt hlenLt) (Nat.le_refl _) (by omega) (Nat.le_of_lt len.isLt)
        (by dsimp only [Arg.val, Rf3, blen, need] at hmS ⊢; exact sep_ac hmS) fun m1 hm1 => ?_
      t_ct_unfold; dsimp only [Arg.val, Rf3, blen, need] at hm1 hspBuf
      have hm1M : ((region ctx 32 ⋆ (region (ctx + 32#64) (total &&& 63#64).toNat ⋆
          region ((ctx + 32#64) + (total &&& 63#64)) (64#64 - (total &&& 63#64)).toNat) ⋆
          region (ctx + 96#64) 64) ⋆ region data len.toNat ⋆ region kptr 256 ⋆ R) m1 := sep_ac hm1
      rw [← hspBuf, ← hspCtx] at hm1M
      simpa [sha256CtxUpdateLeak, blen, need, h0, hfillF, List.append_assoc, BitVec.ofNat_eq_ofNat]
        using hQ m1 hm1M
public theorem sha256CtxFinal_ct :
    ∀ xs m tr Q X, sha256CtxFinalCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct hmacHkdfCtEnv sha256CtxFinalBody xs m tr Q X := by
  rintro ⟨(out : BitVec 64), (ctx : BitVec 64), (total : BitVec 64), (kptr : BitVec 64), ⟨⟩⟩
    m tr Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wpGen, sha256CtxFinalBody]
  have hblenLt : (total &&& 63#64).toNat < 64 := by
    rw [(bv64_mod64_split total).2.1]; exact Nat.mod_lt _ (by decide)
  have hblenBv : BitVec.ofNat 64 (total &&& 63#64).toNat = (total &&& 63#64) :=
    BitVec.eq_of_toNat_eq (by simp)
  have hspCtx := split_ctx160 ctx; have hm0 := hm; rw [hspCtx] at hm0
  t_ct_unfold
  have hst80 := store_region_u8 128#8 (a := ctx + 32#64) (len := 64)
    (off := (total &&& 63#64).toNat) (by omega) (by decide)
    (sep_ac hm0 : (region (ctx + 32#64) 64 ⋆ (region out 32 ⋆ region ctx 32 ⋆
      region (ctx + 96#64) 64 ⋆ region kptr 256 ⋆ R)) m)
  rw [hblenBv] at hst80
  refine ⟨hst80.1, ?_⟩
  have hspZp : region (ctx + 32#64) 64 =
      (region (ctx + 32#64) ((total &&& 63#64).toNat + 1) ⋆
        region (((ctx + 32#64) + (total &&& 63#64)) + 1#64)
          (63 - (total &&& 63#64).toNat)) := by
    have hs := region_split (a := ctx + 32#64)
      (n1 := (total &&& 63#64).toNat + 1) (n2 := 63 - (total &&& 63#64).toNat) (by omega)
    rw [show ((total &&& 63#64).toNat + 1) + (63 - (total &&& 63#64).toNat) = 64 by omega,
        show BitVec.ofNat 64 ((total &&& 63#64).toNat + 1) = (total &&& 63#64) + 1#64 by
          rw [← bv64_ofNat_add1 (total &&& 63#64).toNat (by omega), hblenBv],
        ← BitVec.add_assoc (ctx + 32#64) (total &&& 63#64) 1#64] at hs
    exact hs
  dsimp only [CmpOp.evalBits]
  change ((total &&& 63#64).ult 56#64 = true → _) ∧ ((total &&& 63#64).ult 56#64 = false → _)
  by_cases h56 : (total &&& 63#64).ult 56#64 = true
  · rw [h56]; refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    have hlt56 : (total &&& 63#64).toNat < 56 := by simpa [BitVec.ult] using h56
    have hm1 := hst80.2; rw [hspZp] at hm1
    have hz1Nat : (55#64 - (total &&& 63#64)).toNat = 55 - (total &&& 63#64).toNat := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    refine ctCallMemzero (blen := 63 - (total &&& 63#64).toNat)
      (R := region (ctx + 32#64) ((total &&& 63#64).toNat + 1) ⋆ region out 32 ⋆ region ctx 32 ⋆
        region (ctx + 96#64) 64 ⋆ region kptr 256 ⋆ R)
      (by dsimp only [Arg.val]; rw [hz1Nat]; omega) (by omega)
      (by dsimp only [Arg.val]; exact sep_ac hm1) fun m2 hm2 => ?_
    dsimp only [Arg.val] at hm2
    have hm2B : (region (ctx + 32#64) 64 ⋆ (region out 32 ⋆ region ctx 32 ⋆
        region (ctx + 96#64) 64 ⋆ region kptr 256 ⋆ R)) m2 := by
      rw [hspZp]; exact sep_ac hm2
    refine wpGen_ct_store_at (b := 8) (base := ctx + 32#64) (len := 64) (off := 56) (by decide)
      (by rfl) (by decide) (by decide) hm2B fun m2' hm2' => ?_
    refine ctCall0 (P := region ctx 32 ⋆ region (ctx + 32#64) 64 ⋆
        region kptr 256 ⋆ region (ctx + 96#64) 64)
      (R := region out 32 ⋆ R) (fun _ _ h => h) (sep_ac hm2') fun m3 hm3 => ?_
    refine ctCall0 (P := region out 32 ⋆ region ctx 32)
      (R := region (ctx + 32#64) 64 ⋆ region (ctx + 96#64) 64 ⋆ region kptr 256 ⋆ R)
      (fun _ _ h => h) (sep_ac hm3) fun m4 hm4 => ?_
    t_ct_unfold
    have hm4M : (region out 32 ⋆ (region ctx 32 ⋆ region (ctx + 32#64) 64 ⋆
        region (ctx + 96#64) 64) ⋆ region kptr 256 ⋆ R) m4 := sep_ac hm4
    rw [← hspCtx] at hm4M
    simpa [sha256CtxFinalLeak, h56, List.append_assoc, BitVec.ofNat_eq_ofNat] using hQ m4 hm4M
  · have h56F : (total &&& 63#64).ult 56#64 = false := Bool.eq_false_iff.mpr h56
    rw [h56F]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    have hge56 : 56 ≤ (total &&& 63#64).toNat := by
      have : ¬ (total &&& 63#64).toNat < 56 := by simpa [BitVec.ult] using h56
      omega
    have hm1 := hst80.2; rw [hspZp] at hm1
    have hz2Nat : (63#64 - (total &&& 63#64)).toNat = 63 - (total &&& 63#64).toNat := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    refine ctCallMemzero (blen := 63 - (total &&& 63#64).toNat)
      (R := region (ctx + 32#64) ((total &&& 63#64).toNat + 1) ⋆ region out 32 ⋆ region ctx 32 ⋆
        region (ctx + 96#64) 64 ⋆ region kptr 256 ⋆ R)
      (by dsimp only [Arg.val]; rw [hz2Nat]; omega) (by omega)
      (by dsimp only [Arg.val]; exact sep_ac hm1) fun m2 hm2 => ?_
    dsimp only [Arg.val] at hm2
    have hm2B : (region ctx 32 ⋆ region (ctx + 32#64) 64 ⋆ region kptr 256 ⋆
        region (ctx + 96#64) 64 ⋆ (region out 32 ⋆ R)) m2 := by rw [hspZp]; exact sep_ac hm2
    refine ctCall0 (P := region ctx 32 ⋆ region (ctx + 32#64) 64 ⋆
        region kptr 256 ⋆ region (ctx + 96#64) 64)
      (R := region out 32 ⋆ R) (fun _ _ h => h) hm2B fun m3 hm3 => ?_
    refine ctCallMemzero (blen := 64)
      (R := region out 32 ⋆ region ctx 32 ⋆ region (ctx + 96#64) 64 ⋆ region kptr 256 ⋆ R)
      (by decide) (by decide)
      (by dsimp only [Arg.val]; exact sep_ac hm3) fun m4 hm4 => ?_
    dsimp only [Arg.val] at hm4
    refine wpGen_ct_store_at (b := 8) (base := ctx + 32#64) (len := 64) (off := 56) (by decide)
      (by rfl) (by decide) (by decide) hm4 fun m4' hm4' => ?_
    refine ctCall0 (P := region ctx 32 ⋆ region (ctx + 32#64) 64 ⋆
        region kptr 256 ⋆ region (ctx + 96#64) 64)
      (R := region out 32 ⋆ R) (fun _ _ h => h) (sep_ac hm4') fun m5 hm5 => ?_
    refine ctCall0 (P := region out 32 ⋆ region ctx 32)
      (R := region (ctx + 32#64) 64 ⋆ region (ctx + 96#64) 64 ⋆ region kptr 256 ⋆ R)
      (fun _ _ h => h) (sep_ac hm5) fun m6 hm6 => ?_
    t_ct_unfold
    have hm6M : (region out 32 ⋆ (region ctx 32 ⋆ region (ctx + 32#64) 64 ⋆
        region (ctx + 96#64) 64) ⋆ region kptr 256 ⋆ R) m6 := sep_ac hm6
    rw [← hspCtx] at hm6M
    simpa [sha256CtxFinalLeak, h56F, List.append_assoc, BitVec.ofNat_eq_ofNat] using hQ m6 hm6M
public theorem hmacOuterHash_ct :
    ∀ xs m tr Q X, hmacOuterHashCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct hmacHkdfCtEnv hmacOuterHashBody xs m tr Q X := by
  rintro ⟨out, opad, idig, kptr, ctx, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wpGen, hmacOuterHashBody]
  have hspCtx : region ctx 160 = (region ctx 32 ⋆ region (ctx + 32#64) 128) :=
    region_split (a := ctx) (n1 := 32) (n2 := 128) (by decide)
  have hm0 := hm; rw [hspCtx] at hm0
  refine ctCall0 (P := region ctx 32)
    (R := region (ctx + 32#64) 128 ⋆ region out 32 ⋆ region opad 64 ⋆
      region idig 32 ⋆ region kptr 256 ⋆ R)
    (fun _ _ h => h) (sep_ac hm0) fun m1 hm1 => ?_
  have hm1C : (region ctx 160 ⋆ region opad 64 ⋆ region kptr 256 ⋆
      (region out 32 ⋆ region idig 32 ⋆ R)) m1 := by rw [hspCtx]; exact sep_ac hm1
  refine ctCallUpdate (dlen := 64) (R := region out 32 ⋆ region idig 32 ⋆ R) (by decide)
    (by decide) (by dsimp only [Arg.val]; exact hm1C) fun m2 hm2 => ?_
  dsimp only [Arg.val] at hm2 ⊢; rw [show (0 + 64 : BitVec 64) = 64 from rfl]
  refine ctCallUpdate (dlen := 32) (R := region out 32 ⋆ region opad 64 ⋆ R) (by decide)
    (by decide) (by dsimp only [Arg.val]; exact sep_ac hm2) fun m3 hm3 => ?_
  dsimp only [Arg.val] at hm3 ⊢; rw [show (64 + 32 : BitVec 64) = 96 from rfl]
  refine ctCall0 (P := region out 32 ⋆ region ctx 160 ⋆ region kptr 256)
    (R := region opad 64 ⋆ region idig 32 ⋆ R) (fun _ _ h => h) (sep_ac hm3) fun m4 hm4 => ?_
  t_ct_unfold
  simpa [hmacOuterHashLeak, List.append_assoc, BitVec.ofNat_eq_ofNat] using hQ m4 (sep_ac hm4)
public theorem split_work576_ct (w : BitVec 64) :
    region w hmacWorkBytes =
      (region w 256 ⋆ region (w + 256#64) 160 ⋆ region (w + 416#64) 64 ⋆
        region (w + 480#64) 64 ⋆ region (w + 544#64) 32) := by
  rw [show hmacWorkBytes = 256 + (160 + (64 + (64 + 32))) from rfl,
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), bv_add_ofNat_add, bv_add_ofNat_add, bv_add_ofNat_add]
  simp only [Nat.reduceAdd]
  funext m; exact propext ⟨fun h => sep_ac h, fun h => sep_ac h⟩
/-- SmoothCT `Func.IsCT` unary constant-time contract for `ct_eq32`. -/
public theorem ctEq32_isCT :
    Func.IsCT hmacHkdfCtEnv ctEq32Body
      (fun (pa, pb) (_ : Mem 64 × (Mem 64 → Prop)) => (pa, pb, ()))
      (fun _ (m, _) => m)
      (fun (pa, pb) (m, R) => (region pa 32 ⋆ region pb 32 ⋆ R) m)
      (fun (pa, pb) => ctEq32Leak pa pb) :=
  fun (pa, pb) (m, R) tr₀ hm =>
    ctEq32_ct hmacHkdfCtEnv (pa, pb, ()) m tr₀ _ _ ⟨R, hm, fun _ _ _ => rfl⟩
/-- Two-run noninterference for `ct_eq32`: secret tag differences never alter `LeakTrace`. -/
public theorem ctEq32_noninterference {pa pb : BitVec 64} {m₁ m₂ : Mem 64}
    {R₁ R₂ : Mem 64 → Prop}
    (h₁ : (region pa 32 ⋆ region pb 32 ⋆ R₁) m₁) (h₂ : (region pa 32 ⋆ region pb 32 ⋆ R₂) m₂) :
    ∃ tr, ctEq32Body.wpGen ObsSem.ct hmacHkdfCtEnv (pa, pb, ()) m₁ []
        (fun _ _ t => t = tr) (fun _ _ _ _ _ => False) ∧
      ctEq32Body.wpGen ObsSem.ct hmacHkdfCtEnv (pa, pb, ()) m₂ []
        (fun _ _ t => t = tr) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference ctEq32_isCT (pub := (pa, pb)) (sec₁ := (m₁, R₁)) (sec₂ := (m₂, R₂)) h₁ h₂
end LeanQbe.T.Examples.Crypto.HmacHkdf
