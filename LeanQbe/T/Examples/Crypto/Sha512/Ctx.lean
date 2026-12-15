/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.Rodata
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.Bytes
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Examples.Crypto.Sha512.SpecExt
public import LeanQbe.T.Examples.Crypto.Sha512.Program
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Parser
import LeanQbe.T.Frontend.C0.Lower
import LeanQbe.T.Frontend.C0.RecordBytesElab
meta import Lean
meta import LeanQbe.T.Module
meta import LeanQbe.T.Rodata
meta import LeanQbe.T.Examples.Crypto.Sha512.Spec
meta import LeanQbe.T.Frontend.C0.Parser
meta import LeanQbe.T.Frontend.C0.Lower
meta import LeanQbe.T.Frontend.C0.RecordBytesElab

/-!
# Exact Live 208-Byte BoringSSL `SHA512_CTX` & `.rodata` `K512` (`Sha512.Ctx`)

Matches live BoringSSL `/third_party/openssl/boringssl/src/include/openssl/sha2.h:146-152`,
`crypto/fipsmodule/sha/sha512.cc.inc`, and `crypto/fipsmodule/hkdf/hkdf.cc.inc:44-60`:
1. Exact 208-byte LP64 `SHA512_CTX` elaborated via `elabC0DeclAndRecordBytes` (`sizeof == 208`,
   `h=0`, `num=64`, `md_len=66`, `bytes_so_far_high=68`, `bytes_so_far_low=72`, `p=80`).
2. 640-byte 8-byte-aligned `.rodata` table `k512RodataDef : RodataDef` for `K512[80]`, verified
   equal to `Sha512.Spec.K512`.
3. DOIT-safe streaming & HKDF procedures (`sha512CtxMod`):
   - `OPENSSL_cleanse(buf, len)`
   - `SHA512_Init(sha)` (`md_len = 64`), `SHA384_Init(sha)` (`md_len = 48`)
   - `SHA512_Update(c, data, len, kptr, wptr)` (96-bit byte counter + `len == 0` UB guard)
   - `SHA512_Final(out, sha, kptr, wptr)` & `SHA384_Final(out, sha, kptr, wptr)` (exact
     `Nh = (high << 3) | (low >> 61)`, `Nl = low << 3`, 208-byte `OPENSSL_cleanse`)
   - `HKDF_extract_sha512(out_key_ws, out_len, secret, secret_len, salt, salt_len)`
     (BoringSSL `(secret, salt)` argument order, writes `*out_len = 64`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Sha512.Ctx

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Crypto.Sha512
open LeanQbe.T.Examples.Crypto.Sha512.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Exact 208-Byte LP64 `SHA512_CTX` C0 Struct Layout -/

public section

run_cmd
  elabC0DeclAndRecordBytes (some `sha512CtxLayout)
    (some ["SHA512_CTX"])
    (forceExpose := true) (emitWf := true) "
typedef struct sha512_state_st {
  u64 h[8];
  u16 num;
  u16 md_len;
  u32 bytes_so_far_high;
  u64 bytes_so_far_low;
  u8 p[128];
} SHA512_CTX;

u64 sha512_ctx_sizeof(void) {
  return (u64)sizeof(SHA512_CTX);
}
"

end

/-- Exact BoringSSL LP64 `sizeof(SHA512_CTX) == 208`. -/
public theorem sha512Ctx_sizeof_eq : SHA512_CTX.sizeof = 208 := rfl

#guard SHA512_CTX.sizeof == 208

/-- Byte offsets of every `SHA512_CTX` field matching `include/openssl/sha2.h:146-152`. -/
@[expose] public def sha512CtxOffH : Nat := 0
@[expose] public def sha512CtxOffNum : Nat := 64
@[expose] public def sha512CtxOffMdLen : Nat := 66
@[expose] public def sha512CtxOffHigh : Nat := 68
@[expose] public def sha512CtxOffLow : Nat := 72
@[expose] public def sha512CtxOffP : Nat := 80
@[expose] public def sha512CtxBytes208 : Nat := 208

/-! ## 2. 640-Byte `.rodata` `K512[80]` Table (`k512RodataDef`) -/

/-- All 80 FIPS 180-4 SHA-512 round constants as `List UInt64`. -/
@[expose] public def k512RodataVals : List UInt64 :=
  K512.map UInt64.ofBitVec

/-- 640-byte 8-byte-aligned `.rodata` definition for `K512[80]`. -/
@[expose] public def k512RodataDef : RodataDef :=
  RodataDef.ofU64s "K512" k512RodataVals (align := 8)

public theorem k512RodataVals_length : k512RodataVals.length = 80 := by decide

public theorem k512RodataDef_alignOk : k512RodataDef.alignOk = true := by decide

private theorem foldl_push8_size (xs : List UInt64) (acc : ByteArray) :
    (xs.foldl (fun acc w =>
      let n := w.toNat
      acc.push (UInt8.ofNat (n &&& 0xFF))
        |>.push (UInt8.ofNat ((n >>> 8) &&& 0xFF))
        |>.push (UInt8.ofNat ((n >>> 16) &&& 0xFF))
        |>.push (UInt8.ofNat ((n >>> 24) &&& 0xFF))
        |>.push (UInt8.ofNat ((n >>> 32) &&& 0xFF))
        |>.push (UInt8.ofNat ((n >>> 40) &&& 0xFF))
        |>.push (UInt8.ofNat ((n >>> 48) &&& 0xFF))
        |>.push (UInt8.ofNat ((n >>> 56) &&& 0xFF))) acc).size =
      acc.size + 8 * xs.length := by
  induction xs generalizing acc with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons, List.length_cons]; rw [ih]; simp only [ByteArray.size_push]
    rw [Nat.mul_succ, Nat.add_comm (8 * ws.length) 8, ← Nat.add_assoc]

public theorem k512RodataDef_length : k512RodataDef.evalBytes.length = 640 := by
  have hsz := foldl_push8_size k512RodataVals ByteArray.empty
  rw [k512RodataVals_length] at hsz
  have h640 : ByteArray.empty.size + 8 * 80 = 640 := rfl
  rw [h640] at hsz
  simpa only [k512RodataDef, RodataDef.ofU64s, RodataDef.ofBytes, RodataDef.evalBytes,
    RodataItem.listEvalBytes, RodataItem.evalBytes, List.append_nil, Array.length_toList,
    ByteArray.size] using hsz

public theorem k512RodataVals_eq_K512 (i : Fin 80) :
    (k512RodataVals[i.1]'(by rw [k512RodataVals_length]; exact i.2)).toBitVec = k512 i.1 := by
  revert i; decide

#guard k512RodataDef.name == "K512"
#guard k512RodataDef.align == 8
#guard k512RodataDef.evalBytes.length == 640

/-! ## 3. Exact Live BoringSSL `SHA512_CTX` & `HKDF_extract_sha512` Procedures -/

/-- `OPENSSL_cleanse(buf, len)`: deterministic constant-time byte zeroization. -/
@[expose] public def opensslCleanseFn : Fn :=
  tqbe $OPENSSL_cleanse(%buf:l, %len:l) -> () {
    call $sha512_memzero(%buf, %len)
    ret
  }

/-- `SHA512_Init(SHA512_CTX *sha) -> i32`: init 208B `SHA512_CTX` for SHA-512 (`md_len=64`). -/
@[expose] public def sha512CtxInitFn : Fn :=
  tqbe $SHA512_Init(%sha:l) -> w {
    call $sha512_init_iv(%sha)
    %p_num:l = add %sha, 64
    store (0:i16), %p_num
    %p_md:l = add %sha, 66
    store (64:i16), %p_md
    %p_hi:l = add %sha, 68
    store (0:w), %p_hi
    %p_lo:l = add %sha, 72
    store (0:l), %p_lo
    ret (1:w)
  }

/-- `SHA384_Init(SHA512_CTX *sha) -> i32`: init 208B `SHA512_CTX` for SHA-384 (`md_len=48`). -/
@[expose] public def sha384CtxInitFn : Fn :=
  tqbe $SHA384_Init(%sha:l) -> w {
    store l imm ⟨initState384Ctx.h0⟩, %sha
    %p1:l = add %sha, 8
    store l imm ⟨initState384Ctx.h1⟩, %p1
    %p2:l = add %sha, 16
    store l imm ⟨initState384Ctx.h2⟩, %p2
    %p3:l = add %sha, 24
    store l imm ⟨initState384Ctx.h3⟩, %p3
    %p4:l = add %sha, 32
    store l imm ⟨initState384Ctx.h4⟩, %p4
    %p5:l = add %sha, 40
    store l imm ⟨initState384Ctx.h5⟩, %p5
    %p6:l = add %sha, 48
    store l imm ⟨initState384Ctx.h6⟩, %p6
    %p7:l = add %sha, 56
    store l imm ⟨initState384Ctx.h7⟩, %p7
    %p_num:l = add %sha, 64
    store (0:i16), %p_num
    %p_md:l = add %sha, 66
    store (48:i16), %p_md
    %p_hi:l = add %sha, 68
    store (0:w), %p_hi
    %p_lo:l = add %sha, 72
    store (0:l), %p_lo
    ret (1:w)
  }

/-- `SHA512_Update(SHA512_CTX *c, const u8 *data, size_t len, const u64 *kptr, u64 *wptr) -> i32`:
exact BoringSSL `BCM_sha512_update` (`sha512.cc.inc:127-169`):
- fail-closed `c->num < 128` validation (rejects corrupted contexts with `0`)
- `len == 0` guard (`NULL + 0` UB-free)
- exact 96-bit byte counter with fail-closed `>= 2^96` overflow guard
- partial-block buffering in `c->p[128]` (`+80`) + full-block streaming (`sha512_compress_blocks`).
-/
@[expose] public def sha512CtxUpdate208Fn : Fn :=
  tqbe $SHA512_Update(%c:l, %data:l, %len:l, %kptr:l, %wptr:l) -> w {
    %p_num:l = add %c, 64
    %num16:i16 = load %p_num
    %num64:l = zext %num16
    %bad_num:b = cugel %num64, 128
    jnz %bad_num, { ret (0:w) }, {
      %is_zero:b = ceql %len, 0
      jnz %is_zero, { ret (1:w) }, {
        %p_hi:l = add %c, 68
        %p_lo:l = add %c, 72
        %p_buf:l = add %c, 80
        %lo0:l = load %p_lo
        %lo1:l = add %lo0, %len
        %carry:b = cultl %lo1, %len
        %hi0:w = load %p_hi
        %hi64:l = zext %hi0
        %c64:l = select %carry, (1:l), (0:l)
        %nhi64:l = add %hi64, %c64
        %ovf:b = cugel %nhi64, 0x100000000
        jnz %ovf, { ret (0:w) }, {
          store %lo1, %p_lo
          %hi1:w = trunc %nhi64
          store %hi1, %p_hi
          @aligned(%datA:l, %lenA:l) {
            %nblk:l = lshr %lenA, 7
            %rem:l = and %lenA, 127
            %off:l = shl %nblk, 7
            call $sha512_compress_blocks(%c, %datA, %nblk, %kptr, %wptr)
            %tail:l = add %datA, %off
            call $sha512_copy_bytes(%p_buf, %tail, %rem)
            %rem16:i16 = trunc %rem
            store %rem16, %p_num
            ret (1:w)
          }
          %is_al:b = ceql %num64, 0
          jnz %is_al, @aligned(%data, %len), {
            %need:l = sub 128, %num64
            %can_fill:b = cugel %len, %need
            jnz %can_fill, {
              %bdst:l = add %p_buf, %num64
              call $sha512_copy_bytes(%bdst, %data, %need)
              store (0:i16), %p_num
              call $sha512_compress_w(%c, %p_buf, %kptr, %wptr)
              %dat1:l = add %data, %need
              %len1:l = sub %len, %need
              jmp @aligned(%dat1, %len1)
            }, {
              %bdst2:l = add %p_buf, %num64
              call $sha512_copy_bytes(%bdst2, %data, %len)
              %nnum:l = add %num64, %len
              %nnum16:i16 = trunc %nnum
              store %nnum16, %p_num
              ret (1:w)
            }
          }
        }
      }
    }
  }

/-- `sha512_ctx_store_be_n(out, st, nwords)`: write `nwords` (`6` for SHA-384, `8` for SHA-512)
big-endian 64-bit words from `st` into `out`. -/
@[expose] public def sha512CtxStoreBeNFn : Fn :=
  tqbe $sha512_ctx_store_be_n(%out:l, %st:l, %nwords:l) -> () {
    loop @slp(%i:l = 0) {
      %c:b = cultl %i, %nwords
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

/-- `SHA512_Final(u8 *out, SHA512_CTX *sha, const u64 *kptr, u64 *wptr) -> i32`:
exact BoringSSL `sha512_final_impl` (`sha512.cc.inc:182-211`) + 208-byte `OPENSSL_cleanse`:
- validates `sha->num < 128` and `sha->md_len ∈ {48, 64}` fail-closed (`ret 0`)
- computes exact `Nh = ((u64)bytes_so_far_high << 3) | (bytes_so_far_low >> 61)`,
  `Nl = bytes_so_far_low << 3`
- pads `sha->p[128]` (`+80`), compresses 1 or 2 blocks, writes `md_len` big-endian bytes (`64` or
  `48`), and cleanses all `208` bytes of `SHA512_CTX`. -/
@[expose] public def sha512CtxFinal208Fn : Fn :=
  tqbe $SHA512_Final(%out:l, %sha:l, %kptr:l, %wptr:l) -> w {
    %p_num:l = add %sha, 64
    %p_md:l = add %sha, 66
    %num16:i16 = load %p_num
    %n:l = zext %num16
    %bad_num:b = cugel %n, 128
    jnz %bad_num, { ret (0:w) }, {
      %md16:i16 = load %p_md
      %md64:l = zext %md16
      %is64:b = ceql %md64, 64
      %md_chk:l = select %is64, (48:l), %md64
      %ok_md:b = ceql %md_chk, 48
      jnz %ok_md, {
        %p_hi:l = add %sha, 68
        %p_lo:l = add %sha, 72
        %p_buf:l = add %sha, 80
        %out_words:l = lshr %md64, 3
        %hi32:w = load %p_hi
        %hi64:l = zext %hi32
        %lo64:l = load %p_lo
        %hi_shl:l = shl %hi64, 3
        %lo_shr:l = lshr %lo64, 61
        %nh:l = or %hi_shl, %lo_shr
        %nl:l = shl %lo64, 3
        %nh_be:l = bswap %nh
        %nl_be:l = bswap %nl
        %p80:l = add %p_buf, %n
        store (128:i8), %p80
        %zp:l = add %p80, 1
        %p112:l = add %p_buf, 112
        %p120:l = add %p_buf, 120
        %one_blk:b = cultl %n, 112
        jnz %one_blk, {
          %zlen1:l = sub 111, %n
          call $sha512_memzero(%zp, %zlen1)
          store %nh_be, %p112
          store %nl_be, %p120
          call $sha512_compress_w(%sha, %p_buf, %kptr, %wptr)
          call $sha512_ctx_store_be_n(%out, %sha, %out_words)
          call $OPENSSL_cleanse(%sha, (208:l))
          ret (1:w)
        }, {
          %zlen2:l = sub 127, %n
          call $sha512_memzero(%zp, %zlen2)
          call $sha512_compress_w(%sha, %p_buf, %kptr, %wptr)
          call $sha512_memzero(%p_buf, (112:l))
          store %nh_be, %p112
          store %nl_be, %p120
          call $sha512_compress_w(%sha, %p_buf, %kptr, %wptr)
          call $sha512_ctx_store_be_n(%out, %sha, %out_words)
          call $OPENSSL_cleanse(%sha, (208:l))
          ret (1:w)
        }
      }, { ret (0:w) }
    }
  }

/-- `SHA384_Final(u8 *out, SHA512_CTX *sha, const u64 *kptr, u64 *wptr) -> i32`:
validates `sha->num < 128` and `sha->md_len == 48` (matching `BCM_sha384_final`
`sha512.cc.inc:93-100`) and delegates to `SHA512_Final`. -/
@[expose] public def sha384CtxFinal208Fn : Fn :=
  tqbe $SHA384_Final(%out:l, %sha:l, %kptr:l, %wptr:l) -> w {
    %p_num:l = add %sha, 64
    %num16:i16 = load %p_num
    %n:l = zext %num16
    %bad_num:b = cugel %n, 128
    jnz %bad_num, { ret (0:w) }, {
      %p_md:l = add %sha, 66
      %md16:i16 = load %p_md
      %md64:l = zext %md16
      %is48:b = ceql %md64, 48
      jnz %is48, {
        %r:w = call $SHA512_Final(%out, %sha, %kptr, %wptr)
        ret %r
      }, { ret (0:w) }
    }
  }

/-- BoringSSL 6-argument `HKDF_extract_sha512(out_key_ws, out_len, secret, secret_len, salt,
salt_len) -> i32` (`crypto/fipsmodule/hkdf/hkdf.cc.inc:44-60`):
- `secret` BEFORE `salt` (BoringSSL parameter order!)
- `out_key_ws[0..63]` receives the 64-byte PRK; `out_key_ws[64..1215]` is 1152B workspace
- writes `*out_len = 64` when `out_len != NULL` on success and returns `1#32` (`0#32` on overflow).
-/
@[expose] public def hkdfExtractSha512CtxFn : Fn :=
  tqbe $HKDF_extract_sha512(%out_key:l, %out_len:l, %secret:l, %secret_len:l, %salt:l,
      %salt_len:l) -> w {
    %work:l = add %out_key, 64
    %ok:l = call $hmac_sha512(%out_key, %salt, %salt_len, %secret, %secret_len, %work)
    %bad:b = ceql %ok, 0
    jnz %bad, { ret (0:w) }, {
      %has_len:b = cnel %out_len, 0
      jnz %has_len, {
        store (64:l), %out_len
        ret (1:w)
      }, { ret (1:w) }
    }
  }

/-! ## 4. Closed 208B `SHA512_CTX` Module Bundle (`sha512CtxMod`) -/

@[expose] public def sha512CtxFns : List Fn :=
  [ sha512InitKFn
  , sha512InitIvFn
  , sha512StoreBeFn
  , sha512MemzeroFn
  , sha512CopyBytesFn
  , sha512CompressWFn
  , sha512CompressBlocksFn
  , sha512FinalizeTailFn
  , sha512HashKFn
  , hmacSha512Fn
  , opensslCleanseFn
  , sha512CtxInitFn
  , sha384CtxInitFn
  , sha512CtxUpdate208Fn
  , sha512CtxStoreBeNFn
  , sha512CtxFinal208Fn
  , sha384CtxFinal208Fn
  , hkdfExtractSha512CtxFn ]

/-- Closed 18-function module with 208B `SHA512_CTX` API + 640B `.rodata` `K512[80]`. -/
@[expose] public def sha512CtxMod : Module :=
  ⟨sha512CtxFns, [], [], [k512RodataDef]⟩

public theorem sha512CtxMod_rodataWf : sha512CtxMod.rodataWf := by
  intro d hd
  simp only [sha512CtxMod, List.mem_singleton] at hd
  subst hd; exact k512RodataDef_alignOk

public theorem sha512CtxMod_rodataPic : sha512CtxMod.checkRodataWf = true := by decide

end LeanQbe.T.Examples.Crypto.Sha512.Ctx
