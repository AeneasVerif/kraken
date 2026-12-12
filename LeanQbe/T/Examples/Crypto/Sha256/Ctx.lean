/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.HmacHkdf.Program
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Rodata
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.FlatLemmas

/-!
# Exact 112-Byte BoringSSL `SHA256_CTX` Streaming API, `.rodata` `K256`, & CT Specs (`Sha256.Ctx`)

Implements upstream BoringSSL's exact LP64 112-byte `SHA256_CTX` (`include/openssl/sha2.h:43-48`,
`crypto/fipsmodule/digest/md32_common.h`, `crypto/fipsmodule/sha/sha256.cc.inc`):
- `SHA256_CTX` struct via `c0_record_bytes!` (`sizeof == 112`, offsets `h=0`, `Nl=32`, `Nh=36`,
  `data=40`, `num=104`, `md_len=108`).
- `k256RodataDef : RodataDef`: 256-byte little-endian `.rodata` table verified against `KList`.
- Pure-`tqbe` streaming module `sha256CtxMod` (`11` functions, `0` `stackAlloc`, `0` `extern`,
  `0` `.rodata`, `0` ISA imports, statically DOIT-safe and acyclic):
  - `SHA256_Init(sha) -> 1`
  - `SHA256_Update(sha, data, len, kptr, wptr) -> 1 | 0` (exact 64-bit `(Nl, Nh)` carry arithmetic,
    multi-call `>= 2^61` B overflow rejection, `len == 0` safe without `NULL + 0` UB, zeroing
    `sha->data` on flush)
  - `SHA256_Final(out, sha, kptr, wptr) -> 1 | 0` (validates `num < 64` & `md_len == 32`,
    FIPS 180-4 padding with big-endian `(Nh, Nl)`, full 112-byte `OPENSSL_cleanse` wipe)
  - `SHA256_bssl(data, len, out, work) -> 1 | 0` (one-shot BoringSSL-order `SHA256`, cleansing
    all `432` workspace bytes).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Sha256

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto.CtKit
open LeanQbe.T.Examples.Crypto.HmacHkdf

/-! ## 1. Exact 112-Byte LP64 `SHA256_CTX` Record & `.rodata` `K256` Table -/

public section

c0_record_bytes! [SHA256_CTX] "
typedef struct sha256_state_st {
  u32 h[8];
  u32 Nl;
  u32 Nh;
  u8 data[64];
  u32 num;
  u32 md_len;
} SHA256_CTX;
"

end

/-- Exact LP64 `sizeof(SHA256_CTX) = 112` matching `include/openssl/sha2.h:43-48`. -/
public theorem sha256Ctx_sizeof_eq : SHA256_CTX.sizeof = 112 := rfl

public theorem sha256Ctx_toBytes_len (s : SHA256_CTX) : s.toBytes.length = 112 :=
  SHA256_CTX.toBytes_length s

/-- Byte size of `SHA256_CTX` (`112` bytes). -/
@[expose] public def sha256CtxBytes : Nat := 112

/-- Byte size of `SHA256_bssl` workspace: `256B` `K256` + `64B` `W` + `112B` `SHA256_CTX`. -/
@[expose] public def sha256BsslWorkBytes : Nat := 432

/-- Maximum cumulative byte count representable in 64-bit `(Nh, Nl)` bit counter (`2^61` B). -/
@[expose] public def maxSha256Bytes : Nat := 2 ^ 61

/-- Little-endian 256-byte image of FIPS 180-4 `K256[0..63]` for `.rodata` realization. -/
@[expose] public def k256RodataBytes : List UInt8 :=
  KList.flatMap wordToLEBytes

/-- Explicit `RodataDef` for `static const uint32_t K256[64]` (`256` bytes, 4-byte aligned). -/
@[expose] public def k256RodataDef : RodataDef :=
  { name := "K256", align := 4, items := [.bytes ⟨k256RodataBytes.toArray⟩], isGlobal := false }

public theorem k256RodataBytes_length : k256RodataBytes.length = 256 := by
  simp [k256RodataBytes, List.length_flatMap, wordToLEBytes, List.map_const', KList_length]

public theorem k256RodataBytes_words : leBytesToWords k256RodataBytes = KList := by decide

public theorem k256RodataDef_byteSize : k256RodataDef.byteSize = 256 := by
  simp [k256RodataDef, RodataDef.byteSize, RodataItem.listByteSize, RodataItem.byteSize,
    ByteArray.size, k256RodataBytes_length]

/-! ## 2. Pure-`tqbe` Streaming `SHA256_CTX` IR (`0` `stackAlloc`, `0` `extern`, DOIT-Safe) -/

/-- `SHA256_Init(sha) -> 1`: zeroes all `112` bytes of `SHA256_CTX`, initializes `h[0..7]` to
FIPS 180-4 `H0`, sets `md_len = 32`, and returns `1`. -/
@[expose] public def sha256CtxInitBody : Func [i64] [i64] :=
  tqbe(%sha:l) -> l {
    call $hmac_memzero(%sha, (112:l))
    call $sha256_init_iv(%sha)
    %p_nl:l = add %sha, 32
    %p_nh:l = add %sha, 36
    %p_num:l = add %sha, 104
    %p_md:l = add %sha, 108
    store (0:w), %p_nl
    store (0:w), %p_nh
    store (0:w), %p_num
    store (32:w), %p_md
    ret 1
  }

@[expose] public def sha256CtxInitFn : Fn :=
  ⟨"SHA256_Init", [i64], [i64], sha256CtxInitBody⟩

/-- `SHA256_Update(sha, data, len, kptr, wptr) -> 1 | 0`:
- Rejects `sha->num >= 64` or `len >= 2^61` or multi-call cumulative overflow
  `prev_bits + 8*len >= 2^64`.
- Returns `1` immediately when `len == 0` without dereferencing `data`.
- Updates `(Nl, Nh)` via branchless BoringSSL `md32_common.h:85-91` carry arithmetic.
- Buffers partial blocks in `sha->data[0..63]`, compresses full 64-byte blocks via
  `sha256_compress_w` / `sha256_compress_blocks`, and zeroes `sha->data` on flush. -/
@[expose] public def sha256CtxUpdateBsslBody : Func [i64, i64, i64, i64, i64] [i64] :=
  tqbe(%sha:l, %data:l, %len:l, %kptr:l, %wptr:l) -> l {
    %p_nl:l = add %sha, 32
    %p_nh:l = add %sha, 36
    %dbuf:l = add %sha, 40
    %p_num:l = add %sha, 104
    %num:w = load %p_num
    %bad_num:b = cugew %num, 64
    jnz %bad_num, { ret 0 }, {
      %big_len:b = cugel %len, imm ⟨BitVec.ofNat 64 maxSha256Bytes⟩
      jnz %big_len, { ret 0 }, {
        %nl:w = load %p_nl
        %nh:w = load %p_nh
        %nl64:l = zext %nl
        %nh64:l = zext %nh
        %nh_hi:l = shl %nh64, 32
        %prev_bits:l = or %nh_hi, %nl64
        %add_bits:l = shl %len, 3
        %max_prev:l = sub imm ⟨BitVec.allOnes 64⟩, %add_bits
        %ovf:b = cugtl %prev_bits, %max_prev
        jnz %ovf, { ret 0 }, {
          %is_zero:b = ceql %len, 0
          jnz %is_zero, { ret 1 }, {
            %len32:w = trunc %len
            %len_shl3:w = shl %len32, 3
            %l:w = add %nl, %len_shl3
            %carry:b = cultw %l, %nl
            %nh_c:w = select %carry, (1:w), (0:w)
            %nh1:w = add %nh, %nh_c
            %len_shr29:l = lshr %len, 29
            %len_hi32:w = trunc %len_shr29
            %nh2:w = add %nh1, %len_hi32
            store %l, %p_nl
            store %nh2, %p_nh
            @aligned(%datA:l, %lenA:l) {
              %nblk:l = lshr %lenA, 6
              %rem:l = and %lenA, 63
              %off:l = shl %nblk, 6
              call $sha256_compress_blocks(%sha, %datA, %nblk, %kptr, %wptr)
              %tail:l = add %datA, %off
              call $hmac_copy_bytes(%dbuf, %tail, %rem)
              %rem32:w = trunc %rem
              store %rem32, %p_num
              ret 1
            }
            %num64:l = zext %num
            %is_al:b = ceql %num64, 0
            jnz %is_al, @aligned(%data, %len), {
              %need:l = sub 64, %num64
              %can_fill:b = cugel %len, %need
              jnz %can_fill, {
                %bdst:l = add %dbuf, %num64
                call $hmac_copy_bytes(%bdst, %data, %need)
                call $sha256_compress_w(%sha, %dbuf, %kptr, %wptr)
                call $hmac_memzero(%dbuf, (64:l))
                %dat1:l = add %data, %need
                %len1:l = sub %len, %need
                jmp @aligned(%dat1, %len1)
              }, {
                %bdst2:l = add %dbuf, %num64
                call $hmac_copy_bytes(%bdst2, %data, %len)
                %nnum64:l = add %num64, %len
                %nnum32:w = trunc %nnum64
                store %nnum32, %p_num
                ret 1
              }
            }
          }
        }
      }
    }
  }

@[expose] public def sha256CtxUpdateBsslFn : Fn :=
  ⟨"SHA256_Update", [i64, i64, i64, i64, i64], [i64], sha256CtxUpdateBsslBody⟩

/-- `SHA256_Final(out, sha, kptr, wptr) -> 1 | 0`:
- Rejects `sha->num >= 64` or `sha->md_len != 32` (returning `0`).
- Appends `0x80`, zero-pads (1 or 2 blocks), stores big-endian `(Nh, Nl)` at `data[56..63]`,
  compresses, writes 32-byte big-endian digest to `out`, cleanses all `112` bytes of `SHA256_CTX`
  (`OPENSSL_cleanse`), and returns `1`. -/
@[expose] public def sha256CtxFinalBsslBody : Func [i64, i64, i64, i64] [i64] :=
  tqbe(%out:l, %sha:l, %kptr:l, %wptr:l) -> l {
    %p_num:l = add %sha, 104
    %p_md:l = add %sha, 108
    %num:w = load %p_num
    %bad_num:b = cugew %num, 64
    jnz %bad_num, { ret 0 }, {
      %md:w = load %p_md
      %bad_md:b = cnew %md, 32
      jnz %bad_md, { ret 0 }, {
        %p_nl:l = add %sha, 32
        %p_nh:l = add %sha, 36
        %dbuf:l = add %sha, 40
        %nl:w = load %p_nl
        %nh:w = load %p_nh
        %nh_be:w = bswap %nh
        %nl_be:w = bswap %nl
        %n:l = zext %num
        %p80:l = add %dbuf, %n
        store (128:i8), %p80
        %zp:l = add %p80, 1
        %p56:l = add %dbuf, 56
        %p60:l = add %dbuf, 60
        %one_blk:b = cultl %n, 56
        jnz %one_blk, {
          %zlen1:l = sub 55, %n
          call $hmac_memzero(%zp, %zlen1)
          store %nh_be, %p56
          store %nl_be, %p60
          call $sha256_compress_w(%sha, %dbuf, %kptr, %wptr)
          call $sha256_store_be(%out, %sha)
          call $hmac_memzero(%sha, (112:l))
          ret 1
        }, {
          %zlen2:l = sub 63, %n
          call $hmac_memzero(%zp, %zlen2)
          call $sha256_compress_w(%sha, %dbuf, %kptr, %wptr)
          call $hmac_memzero(%dbuf, (56:l))
          store %nh_be, %p56
          store %nl_be, %p60
          call $sha256_compress_w(%sha, %dbuf, %kptr, %wptr)
          call $sha256_store_be(%out, %sha)
          call $hmac_memzero(%sha, (112:l))
          ret 1
        }
      }
    }
  }

@[expose] public def sha256CtxFinalBsslFn : Fn :=
  ⟨"SHA256_Final", [i64, i64, i64, i64], [i64], sha256CtxFinalBsslBody⟩

/-- `SHA256_bssl(data, len, out, work) -> 1 | 0`:
BoringSSL-order one-shot SHA-256 (`data, len, out` + `432`-byte workspace) running
`SHA256_Init` → `SHA256_Update` → `SHA256_Final` and cleansing all `432` workspace bytes. -/
@[expose] public def sha256BsslBody : Func [i64, i64, i64, i64] [i64] :=
  tqbe(%data:l, %len:l, %out:l, %work:l) -> l {
    %big_len:b = cugel %len, imm ⟨BitVec.ofNat 64 maxSha256Bytes⟩
    jnz %big_len, { ret 0 }, {
      call $sha256_init_k(%work)
      %wptr:l = add %work, 256
      %ctx:l = add %work, 320
      %r1:l = call $SHA256_Init(%ctx)
      %r2:l = call $SHA256_Update(%ctx, %data, %len, %work, %wptr)
      %r3:l = call $SHA256_Final(%out, %ctx, %work, %wptr)
      call $hmac_memzero(%work, (432:l))
      ret 1
    }
  }

@[expose] public def sha256BsslFn : Fn :=
  ⟨"SHA256_bssl", [i64, i64, i64, i64], [i64], sha256BsslBody⟩

/-! ## 3. Complete 11-Function `sha256CtxMod`, WF, Acyclicity, & Static DOIT Safety -/

@[expose] public def sha256CtxFns : List Fn :=
  [sha256InitKFn, sha256InitIvFn, sha256StoreBeFn, hmacMemzeroFn, hmacCopyBytesFn,
   sha256CompressWFn, sha256CompressBlocksFn,
   sha256CtxInitFn, sha256CtxUpdateBsslFn, sha256CtxFinalBsslFn, sha256BsslFn]

@[expose] public def sha256CtxMod : Module := ⟨sha256CtxFns, [], [], []⟩

public theorem sha256CtxInit_wf : Fn.Wf sha256CtxInitFn := by t_wf_reify
public theorem sha256CtxUpdateBssl_wf : Fn.Wf sha256CtxUpdateBsslFn := by t_wf_reify
public theorem sha256CtxFinalBssl_wf : Fn.Wf sha256CtxFinalBsslFn := by t_wf_reify
public theorem sha256Bssl_wf : Fn.Wf sha256BsslFn := by t_wf_reify

public theorem sha256CtxMod_acyclic : sha256CtxMod.checkAcyclic = true := by t_kernel_rfl

public theorem sha256CtxMod_fn_wf : ∀ fn ∈ sha256CtxMod.fns, fn.Wf := fun _ h => by
  simp only [sha256CtxMod, sha256CtxFns, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sha256InitK_wf
  · exact sha256InitIv_wf
  · exact sha256StoreBe_wf
  · exact hmacMemzero_wf
  · exact hmacCopyBytes_wf
  · exact sha256CompressW_wf
  · exact sha256CompressBlocks_wf
  · exact sha256CtxInit_wf
  · exact sha256CtxUpdateBssl_wf
  · exact sha256CtxFinalBssl_wf
  · exact sha256Bssl_wf

/-- Static DOIT safety across all 11 procedures of `sha256CtxMod`. -/
public theorem sha256CtxMod_doitSafe : sha256CtxMod.fns.all fnIsDoitSafe = true := by t_kernel_rfl

/-! ## 4. `ObsSem.ct` Leakage Models, CT Specs, & `sha256CtxCtEnv` -/

@[expose] public def sha256CtxInitLeak (sha : BitVec 64) : LeakTrace :=
  [.call "hmac_memzero"] ++ hmacMemzeroLeak sha 112#64 ++
  [.call "sha256_init_iv"] ++ sha256InitIvLeak sha ++
  [.store i32 (sha + 32#64), .store i32 (sha + 36#64),
   .store i32 (sha + 104#64), .store i32 (sha + 108#64)]

@[expose] public def sha256CtxUpdateAlignedBsslLeak
    (sha datA lenA kptr wptr : BitVec 64) : LeakTrace :=
  let nblk := lenA >>> (6 : Nat); let rem := lenA &&& 63#64; let off := nblk <<< (6 : Nat)
  [.call "sha256_compress_blocks"] ++ sha256CompressBlocksLeak sha datA nblk kptr wptr ++
  [.call "hmac_copy_bytes"] ++ hmacCopyBytesLeak (sha + 40#64) (datA + off) rem ++
  [.store i32 (sha + 104#64)]

/-- Public leakage trace for `SHA256_Update`, parameterized solely by public pointers, lengths,
and public context metadata (`num`, `nl`, `nh`). -/
@[expose] public def sha256CtxUpdateBsslLeak
    (sha data len kptr wptr : BitVec 64) (num nl nh : BitVec 32) : LeakTrace :=
  [.load i32 (sha + 104#64)] ++
  if (64#32).ule num then [.branch true]
  else if (BitVec.ofNat 64 maxSha256Bytes).ule len then [.branch false, .branch true]
  else
    let prev_bits := (BitVec.zeroExtend 64 nh <<< (32 : Nat)) ||| BitVec.zeroExtend 64 nl
    let max_prev := BitVec.allOnes 64 - (len <<< (3 : Nat))
    [.branch false, .branch false, .load i32 (sha + 32#64), .load i32 (sha + 36#64)] ++
    if max_prev.ult prev_bits then [.branch true]
    else if len = 0#64 then [.branch false, .branch true]
    else
      let num64 := BitVec.zeroExtend 64 num
      let pfx : LeakTrace :=
        [.branch false, .branch false, .store i32 (sha + 32#64), .store i32 (sha + 36#64)]
      if num64 = 0#64 then
        pfx ++ [.branch true] ++ sha256CtxUpdateAlignedBsslLeak sha data len kptr wptr
      else
        let need := 64#64 - num64
        if need.ule len then
          pfx ++ [.branch false, .branch true, .call "hmac_copy_bytes"] ++
          hmacCopyBytesLeak ((sha + 40#64) + num64) data need ++
          [.call "sha256_compress_w"] ++ sha256CompressWLeak sha (sha + 40#64) kptr wptr ++
          [.call "hmac_memzero"] ++ hmacMemzeroLeak (sha + 40#64) 64#64 ++
          sha256CtxUpdateAlignedBsslLeak sha (data + need) (len - need) kptr wptr
        else
          pfx ++ [.branch false, .branch false, .call "hmac_copy_bytes"] ++
          hmacCopyBytesLeak ((sha + 40#64) + num64) data len ++
          [.store i32 (sha + 104#64)]

/-- Public leakage trace for `SHA256_Final`, parameterized solely by public pointers and public
context metadata (`num`, `md_len`). -/
@[expose] public def sha256CtxFinalBsslLeak
    (out sha kptr wptr : BitVec 64) (num md : BitVec 32) : LeakTrace :=
  [.load i32 (sha + 104#64)] ++
  if (64#32).ule num then [.branch true]
  else
    [.branch false, .load i32 (sha + 108#64)] ++
    if md ≠ 32#32 then [.branch true]
    else
      let dbuf := sha + 40#64; let n := BitVec.zeroExtend 64 num
      let p80 := dbuf + n; let zp := p80 + 1#64
      let pfx : LeakTrace :=
        [.branch false, .load i32 (sha + 32#64), .load i32 (sha + 36#64), .store i8 p80]
      if n.ult 56#64 then
        pfx ++ [.branch true, .call "hmac_memzero"] ++ hmacMemzeroLeak zp (55#64 - n) ++
        [.store i32 (dbuf + 56#64), .store i32 (dbuf + 60#64), .call "sha256_compress_w"] ++
        sha256CompressWLeak sha dbuf kptr wptr ++
        [.call "sha256_store_be"] ++ sha256StoreBeLeak out sha ++
        [.call "hmac_memzero"] ++ hmacMemzeroLeak sha 112#64
      else
        pfx ++ [.branch false, .call "hmac_memzero"] ++ hmacMemzeroLeak zp (63#64 - n) ++
        [.call "sha256_compress_w"] ++ sha256CompressWLeak sha dbuf kptr wptr ++
        [.call "hmac_memzero"] ++ hmacMemzeroLeak dbuf 56#64 ++
        [.store i32 (dbuf + 56#64), .store i32 (dbuf + 60#64), .call "sha256_compress_w"] ++
        sha256CompressWLeak sha dbuf kptr wptr ++
        [.call "sha256_store_be"] ++ sha256StoreBeLeak out sha ++
        [.call "hmac_memzero"] ++ hmacMemzeroLeak sha 112#64

@[expose] public def sha256BsslLeak (data len out work : BitVec 64) : LeakTrace :=
  if (BitVec.ofNat 64 maxSha256Bytes).ule len then [.branch true]
  else
    let wptr := work + 256#64; let ctx := work + 320#64
    let rem : BitVec 32 := BitVec.ofNat 32 (len.toNat % 64)
    [.branch false, .call "sha256_init_k"] ++ sha256InitKLeak work ++
    [.call "SHA256_Init"] ++ sha256CtxInitLeak ctx ++
    [.call "SHA256_Update"] ++ sha256CtxUpdateBsslLeak ctx data len work wptr 0#32 0#32 0#32 ++
    [.call "SHA256_Final"] ++ sha256CtxFinalBsslLeak out ctx work wptr rem 32#32 ++
    [.call "hmac_memzero"] ++ hmacMemzeroLeak work 432#64

/-- Public-metadata memory view of a `112`-byte `SHA256_CTX` for `ObsSem.ct` verification:
`h[0..7]` and `data[0..63]` are secret (`region`), while `Nl`, `Nh`, `num`, `md_len` are public. -/
@[expose] public def Sha256CtxCtMem (sha : BitVec 64) (nl nh num md : BitVec 32) : Mem 64 → Prop :=
  region sha 32 ⋆ cell (t := i32) (sha + 32#64) nl ⋆ cell (t := i32) (sha + 36#64) nh ⋆
  region (sha + 40#64) 64 ⋆ cell (t := i32) (sha + 104#64) num ⋆
  cell (t := i32) (sha + 108#64) md

@[expose] public def sha256CtxInitCtSpec : SpecG LeakTrace [i64] [i64] :=
  fun (sha, ()) m tr Q _ =>
    ∃ R, (region sha 112 ⋆ R) m ∧
      ∀ m', (Sha256CtxCtMem sha 0#32 0#32 0#32 32#32 ⋆ R) m' →
        Q (1#64, ()) m' (tr ++ sha256CtxInitLeak sha)

@[expose] public def sha256CtxUpdateBsslCtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64] [i64] :=
  fun (sha, data, len, kptr, wptr, ()) m tr Q _ =>
    ∃ (nl nh num md : BitVec 32) (R : Mem 64 → Prop),
      let prev_bits := (BitVec.zeroExtend 64 nh <<< (32 : Nat)) ||| BitVec.zeroExtend 64 nl
      let max_prev := BitVec.allOnes 64 - (len <<< (3 : Nat))
      let ok := num.toNat < 64 ∧ len.toNat < maxSha256Bytes ∧ ¬ max_prev.ult prev_bits
      (Sha256CtxCtMem sha nl nh num md ⋆
        (if ok ∧ len ≠ 0#64 then region data len.toNat ⋆ region kptr 256 ⋆ region wptr 64
         else emp) ⋆ R) m ∧
      if ok then
        let newNum : BitVec 32 := BitVec.ofNat 32 ((num.toNat + len.toNat) % 64)
        let newBits := prev_bits.toNat + 8 * len.toNat
        let newNl : BitVec 32 := BitVec.ofNat 32 (newBits % 2 ^ 32)
        let newNh : BitVec 32 := BitVec.ofNat 32 (newBits / 2 ^ 32)
        ∀ m', (Sha256CtxCtMem sha newNl newNh newNum md ⋆
          (if len ≠ 0#64 then region data len.toNat ⋆ region kptr 256 ⋆ region wptr 64
           else emp) ⋆ R) m' →
          Q (1#64, ()) m' (tr ++ sha256CtxUpdateBsslLeak sha data len kptr wptr num nl nh)
      else
        Q (0#64, ()) m (tr ++ sha256CtxUpdateBsslLeak sha data len kptr wptr num nl nh)

@[expose] public def sha256CtxFinalBsslCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [i64] :=
  fun (out, sha, kptr, wptr, ()) m tr Q _ =>
    ∃ (nl nh num md : BitVec 32) (R : Mem 64 → Prop),
      let ok := num.toNat < 64 ∧ md = 32#32
      (Sha256CtxCtMem sha nl nh num md ⋆
        (if ok then region out 32 ⋆ region kptr 256 ⋆ region wptr 64 else emp) ⋆ R) m ∧
      if ok then
        ∀ m', (region sha 112 ⋆ region out 32 ⋆ region kptr 256 ⋆ region wptr 64 ⋆ R) m' →
          Q (1#64, ()) m' (tr ++ sha256CtxFinalBsslLeak out sha kptr wptr num md)
      else
        Q (0#64, ()) m (tr ++ sha256CtxFinalBsslLeak out sha kptr wptr num md)

@[expose] public def sha256BsslCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [i64] :=
  fun (data, len, out, work, ()) m tr Q _ =>
    ctSpecCond1 (len.toNat < maxSha256Bytes)
      (region data len.toNat ⋆ region out 32 ⋆ region work sha256BsslWorkBytes)
      (sha256BsslLeak data len out work) Q m tr

/-- Closed `ObsSem.ct` environment extending `hmacHkdfCtEnv` with the 4 `SHA256_CTX` specs. -/
@[expose] public def sha256CtxCtEnv : WpEnvG LeakTrace where
  call f as bs := match f, as, bs with
    | "SHA256_Init", [.bits 64], [.bits 64] => sha256CtxInitCtSpec
    | "SHA256_Update", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        sha256CtxUpdateBsslCtSpec
    | "SHA256_Final", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        sha256CtxFinalBsslCtSpec
    | "SHA256_bssl", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        sha256BsslCtSpec
    | f', as', bs' => hmacHkdfCtEnv.call f' as' bs'

end LeanQbe.T.Examples.Crypto.Sha256
