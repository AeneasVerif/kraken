/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.Rodata
public import LeanQbe.T.Examples.Crypto.Sha384.Program

/-!
# Live BoringSSL 208B `SHA512_CTX` + `.rodata` `K512` + BoringSSL `HKDF` (`Sha384.BoringCtx`)

Self-contained faithful BoringSSL SHA-384 / HMAC-SHA384 / HKDF-SHA384 IR module (`<= 6` register
arguments, `0` externs, `0` exits, DOIT-safe, `0` division/float):
1. **Exact live 208B `SHA512_CTX`** (`include/openssl/sha2.h:146-152`):
   - `[0..63]` `uint64_t h[8]`
   - `[64..65]` `uint16_t num`, `[66..67]` `uint16_t md_len`,
     `[68..71]` `uint32_t bytes_so_far_high` (packed LE into aligned `u64` at `+64`)
   - `[72..79]` `uint64_t bytes_so_far_low`
   - `[80..207]` `uint8_t p[128]`
2. **`.rodata` `K512[80]`** (`k512RodataDef384 : RodataDef`, 640B read-only table matching
   `Sha512.Spec.K512`).
3. **`bssl_sha384_init` / `bssl_sha384_update` / `bssl_sha384_final` / `bssl_sha384_oneshot`**:
   96-bit branch-free carry byte counter, `NULL+0` UB guard (`len == 0` early return),
   `Nh = (high << 3) | (low >> 61)`, `Nl = low << 3`, 48B digest output, and 208B `OPENSSL_cleanse`.
4. **Exact BoringSSL `bssl_hkdf_extract_sha384`**: `(out_ws, out_len, secret, slen, salt, salt_len)`
   — `secret` (IKM) BEFORE `salt` (`include/openssl/hkdf.h:45-51`), writes `*out_len = 48`, cleanses
   1152B workspace.
5. **Exact BoringSSL `bssl_hkdf_expand_sha384(out_ws, okm_len, prk, prk_len, info, info_len)`**:
   permits `prk_len < 48` (`crypto/fipsmodule/hkdf/hkdf.cc.inc:62-114`), cleanses 1360B workspace.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Sha384

open LeanQbe.T
open LeanQbe.T.Examples.Crypto.Sha512.Spec
open LeanQbe.T.Examples.Crypto.Sha384.Spec

/-! ## 1. Live BoringSSL `SHA512_CTX` Layout Constants & `.rodata` `K512[80]` -/

/-- Exact byte size of live BoringSSL `struct sha512_state_st` (`SHA512_CTX`): `208` bytes. -/
@[expose] public def bsslSha512CtxBytes : Nat := 208

/-- Workspace bytes for `bssl_sha384_oneshot`: `640` (`K512`) + `208` (`CTX`) + `128` (`W`). -/
@[expose] public def bsslSha384OneshotWorkBytes : Nat := 976

/-- Packed LE `u64` at `ctx + 64`: `num : u16 | (md_len : u16) << 16 | (high : u32) << 32`. -/
@[expose] public def packSha512CtxMeta (num mdLen high : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (num % 65536) |||
    (BitVec.ofNat 64 (mdLen % 65536) <<< 16) |||
    (BitVec.ofNat 64 (high % 2 ^ 32) <<< 32)

/-- Initial packed metadata word for `SHA384_Init` (`num = 0, md_len = 48, high = 0`). -/
@[expose] public def bsslSha512CtxMetaInit384 : BitVec 64 :=
  packSha512CtxMeta 0 48 0

/-- 80 `UInt64` SHA-512 round constants matching `Sha512.Spec.K512`. -/
@[expose] public def k512UInt64List384 : List UInt64 :=
  List.ofFn (fun i : Fin 80 => UInt64.ofBitVec (k512 i.1))

/-- 640-byte read-only `.rodata` definition for `K512[80]` (8-byte aligned). -/
@[expose] public def k512RodataDef384 : RodataDef :=
  RodataDef.ofU64s "bssl_sha384_K512" k512UInt64List384 8

/-! ## 2. Live 208B `SHA512_CTX` Procedures (`Init`, `Update`, `Final`, `Oneshot`) -/

/-- `bssl_sha384_init(ctx208) -> 1`: initialize live 208B `SHA512_CTX` for SHA-384. -/
@[expose] public def bsslSha384InitFn : Fn :=
  tqbe $bssl_sha384_init(%ctx:l) -> l {
    call $sha384_init_iv(%ctx)
    %p64:l = add %ctx, 64
    store l imm ⟨bsslSha512CtxMetaInit384⟩, %p64
    %p72:l = add %ctx, 72
    store l 0, %p72
    ret 1
  }

/-- `bssl_sha384_update(ctx208, data, len, kptr, wptr128) -> rc`: BoringSSL streaming SHA-384
update with fail-closed `num < 128` guard, `NULL+0` UB guard, and branch-free 96-bit byte counter
`(high, low)` with wraparound rejection. -/
@[expose] public def bsslSha384UpdateFn : Fn :=
  tqbe $bssl_sha384_update(%ctx:l, %data:l, %len:l, %kptr:l, %wptr:l) -> l {
    %p64:l = add %ctx, 64
    %mhdr:l = load %p64
    %num:l = and %mhdr, 65535
    %bad_num:b = cugel %num, 128
    jnz %bad_num, { ret 0 }, {
      %is_z:b = ceql %len, 0
      jnz %is_z, { ret 1 }, {
        %p72:l = add %ctx, 72
        %buf:l = add %ctx, 80
        %low:l = load %p72
        %md_hi:l = and %mhdr, imm ⟨0x00000000ffff0000#64⟩
        %high:l = lshr %mhdr, 32
        %nlow:l = add %low, %len
        %carry_b:b = cultl %nlow, %len
        %carry:l = select %carry_b, 1, 0
        %nhigh:l = add %high, %carry
        %ovf:b = cugel %nhigh, imm ⟨0x100000000#64⟩
        jnz %ovf, { ret 0 }, {
          %nhigh_sh:l = shl %nhigh, 32
          store %nlow, %p72
          @aligned(%datA:l, %lenA:l) {
            %nblk:l = lshr %lenA, 7
            %rem:l = and %lenA, 127
            %off:l = shl %nblk, 7
            call $sha512_compress_blocks(%ctx, %datA, %nblk, %kptr, %wptr)
            %tail:l = add %datA, %off
            call $sha384_copy_bytes(%buf, %tail, %rem)
            %m1:l = or %rem, %md_hi
            %m2:l = or %m1, %nhigh_sh
            store %m2, %p64
            ret 1
          }
          %is_al:b = ceql %num, 0
          jnz %is_al, @aligned(%data, %len), {
            %need:l = sub 128, %num
            %can_fill:b = cugel %len, %need
            jnz %can_fill, {
              %bdst:l = add %buf, %num
              call $sha384_copy_bytes(%bdst, %data, %need)
              call $sha512_compress_w(%ctx, %buf, %kptr, %wptr)
              %dat1:l = add %data, %need
              %len1:l = sub %len, %need
              jmp @aligned(%dat1, %len1)
            }, {
              %bdst2:l = add %buf, %num
              call $sha384_copy_bytes(%bdst2, %data, %len)
              %nnum:l = add %num, %len
              %m3:l = or %nnum, %md_hi
              %m4:l = or %m3, %nhigh_sh
              store %m4, %p64
              ret 1
            }
          }
        }
      }
    }
  }

/-- `bssl_sha384_final(out48, ctx208, kptr, wptr128) -> rc`: BoringSSL SHA-384 finalization with
96-bit `Nh = (high << 3) | (low >> 61)`, `Nl = low << 3`, 48B big-endian digest, and 208B
`OPENSSL_cleanse`. -/
@[expose] public def bsslSha384FinalFn : Fn :=
  tqbe $bssl_sha384_final(%out:l, %ctx:l, %kptr:l, %wptr:l) -> l {
    %p64:l = add %ctx, 64
    %p72:l = add %ctx, 72
    %buf:l = add %ctx, 80
    %mhdr:l = load %p64
    %low:l = load %p72
    %num:l = and %mhdr, 65535
    %md_s:l = lshr %mhdr, 16
    %md:l = and %md_s, 65535
    %high:l = lshr %mhdr, 32
    %ok_md:b = ceql %md, 48
    jnz %ok_md, {
      %ok_num:b = cultl %num, 128
      jnz %ok_num, {
        %p80:l = add %buf, %num
        store (128:i8), %p80
        %nh_hi:l = shl %high, 3
        %nh_lo:l = lshr %low, 61
        %nh:l = or %nh_hi, %nh_lo
        %nl:l = shl %low, 3
        %nhbe:l = bswap %nh
        %nlbe:l = bswap %nl
        %p112:l = add %buf, 112
        %p120:l = add %buf, 120
        %zp:l = add %p80, 1
        %one_blk:b = cultl %num, 112
        jnz %one_blk, {
          %zlen1:l = sub 111, %num
          call $sha384_memzero(%zp, %zlen1)
          store %nhbe, %p112
          store %nlbe, %p120
          call $sha512_compress_w(%ctx, %buf, %kptr, %wptr)
          call $sha384_store_be(%out, %ctx)
          call $sha384_memzero(%ctx, (208:l))
          ret 1
        }, {
          %zlen2:l = sub 127, %num
          call $sha384_memzero(%zp, %zlen2)
          call $sha512_compress_w(%ctx, %buf, %kptr, %wptr)
          call $sha384_memzero(%buf, (112:l))
          store %nhbe, %p112
          store %nlbe, %p120
          call $sha512_compress_w(%ctx, %buf, %kptr, %wptr)
          call $sha384_store_be(%out, %ctx)
          call $sha384_memzero(%ctx, (208:l))
          ret 1
        }
      }, { ret 0 }
    }, { ret 0 }
  }

/-- `bssl_sha384_oneshot(out48, msg, mlen, work976) -> rc`: one-shot SHA-384 via live 208B
`SHA512_CTX` (`Init` -> `Update` -> `Final` -> 976B `OPENSSL_cleanse`). -/
@[expose] public def bsslSha384OneshotFn : Fn :=
  tqbe $bssl_sha384_oneshot(%out:l, %msg:l, %mlen:l, %work:l) -> l {
    %tooBig:b = cugel %mlen, imm ⟨BitVec.ofNat 64 Sha512.maxMsgBytes⟩
    jnz %tooBig, { ret 0 }, {
      %ctx:l = add %work, 640
      %wptr:l = add %work, 848
      call $sha512_init_k(%work)
      %r0:l = call $bssl_sha384_init(%ctx)
      %r1:l = call $bssl_sha384_update(%ctx, %msg, %mlen, %work, %wptr)
      %r2:l = call $bssl_sha384_final(%out, %ctx, %work, %wptr)
      call $sha384_memzero(%work, (976:l))
      ret %r2
    }
  }

/-! ## 3. Exact BoringSSL `HKDF_extract` (`secret` before `salt`) & `HKDF_expand` -/

/-- `bssl_hkdf_extract_sha384(out_ws, out_len, secret, secret_len, salt, salt_len) -> rc`:
exact BoringSSL `HKDF_extract` parameter order (`secret` IKM BEFORE `salt`, matching
`include/openssl/hkdf.h:45-51`), writing `*out_len = 48` when `out_len != NULL` on success and
cleansing 1152B scratch. -/
@[expose] public def bsslHkdfExtractSha384Fn : Fn :=
  tqbe $bssl_hkdf_extract_sha384(
      %out_ws:l, %out_len:l, %secret:l, %slen:l, %salt:l, %salt_len:l) -> l {
    %wk:l = add %out_ws, 48
    %r:l = call $hmac_sha384(%out_ws, %salt, %salt_len, %secret, %slen, %wk)
    %ok:b = ceql %r, 1
    jnz %ok, {
      %has_len:b = cnel %out_len, 0
      jnz %has_len, {
        store l 48, %out_len
        ret 1
      }, {
        ret 1
      }
    }, {
      ret 0
    }
  }

/-- `bssl_hkdf_expand_sha384(out_ws, okm_len, prk, prk_len, info, info_len) -> rc`:
exact BoringSSL `HKDF_expand` permitting `prk_len < 48` (`0 ≤ prk_len < maxMsgBytes`). -/
@[expose] public def bsslHkdfExpandSha384Fn : Fn :=
  tqbe $bssl_hkdf_expand_sha384(
      %out_ws:l, %okm_len:l, %prk:l, %prk_len:l, %info:l, %info_len:l) -> l {
    %r:l = call $hkdf_expand_sha384(%out_ws, %okm_len, %prk, %prk_len, %info, %info_len)
    ret %r
  }

/-! ## 4. Module Bundle (`boringSha384Mod`) -/

/-- Callees-first function list for the faithful BoringSSL SHA-384 / HMAC / HKDF module
(24 functions: 18 reused verified kernels + 6 live BoringSSL `SHA512_CTX` / `HKDF` entrypoints). -/
@[expose] public def boringSha384Fns : List Fn :=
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
  , hmacNormKey384Fn
  , hmacOuterHash384Fn
  , hmacSha384Fn
  , hmacSha384VerifyFn
  , hkdfExpandSha384Fn
  , bsslSha384InitFn
  , bsslSha384UpdateFn
  , bsslSha384FinalFn
  , bsslSha384OneshotFn
  , bsslHkdfExtractSha384Fn
  , bsslHkdfExpandSha384Fn ]

/-- Faithful BoringSSL SHA-384 / HMAC-SHA384 / HKDF-SHA384 module with `.rodata` `K512[80]`. -/
@[expose] public def boringSha384Mod : Module :=
  ⟨boringSha384Fns, [], [], [k512RodataDef384]⟩

end LeanQbe.T.Examples.Crypto.Sha384
