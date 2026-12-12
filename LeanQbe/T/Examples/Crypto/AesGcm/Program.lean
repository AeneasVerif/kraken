/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Crypto.AesBitsliced.Program
public import LeanQbe.T.Examples.Crypto.AesGcm.Spec

/-!
# Verified Constant-Time AES-128-GCM & AES-256-GCM IR (`AesGcm.Program`)

100% DOIT-safe, table-free, branch-free-on-secrets PHOAS `tqbe` IR module `aesGcmMod` (`20`
functions in strict callee-first topological order, every function `≤ 6` register arguments):

1. **Reused `AesBitsliced` Kernels (`9` functions)**:
   `$aes_sbox_bs`, `$aes_sub_word_ct`, `$aes_store_rk_bs`, `$aes128_expand_key`,
   `$aes256_expand_key`, `$aes_encrypt_4blocks_rounds`, `$aes128_encrypt_4blocks`,
   `$aes256_encrypt_4blocks`, and `$ghash_blocks`.
2. **Constant-Time Utilities**:
   `gcmCtEq16Fn` (`$gcm_ct_eq16`), `gcmMemzeroFn` (`$gcm_memzero`), `gcmCtMaskBytesFn`
   (`$gcm_ct_mask_bytes`).
3. **GHASH Streaming & GCTR Core**:
   `gcmGhashStepFn` (`$gcm_ghash_step`), `gcmGhashFeedFn` (`$gcm_ghash_feed`),
   `gcmGctrCoreFn` (`$gcm_gctr_core`), `gcmTagCoreFn` (`$gcm_tag_core`).
4. **Top-Level 6-Argument AEAD Entry Points (`out_ws` wiped on exit)**:
   `aes128GcmSealFn` (`$aes128_gcm_seal`), `aes128GcmOpenFn` (`$aes128_gcm_open`),
   `aes256GcmSealFn` (`$aes256_gcm_seal`), `aes256GcmOpenFn` (`$aes256_gcm_open`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Crypto.AesGcm

open LeanQbe.T
open LeanQbe.T.Examples.Crypto.AesBitsliced

/-! ## 1. Workspace Size Constants -/

/-- Bitsliced round-key buffer size for AES-128 (`11 × 64 = 704` bytes). -/
def aes128GcmRkBytes : Nat := 704

/-- Bitsliced round-key buffer size for AES-256 (`15 × 64 = 960` bytes). -/
def aes256GcmRkBytes : Nat := 960

/-- Total scratch workspace bytes for `aes128_gcm_seal` (`704` rk + `144` j0_ws + `80` tag_ws). -/
def aes128GcmWorkBytes : Nat := 928

/-- Total scratch workspace bytes for `aes256_gcm_seal` (`960` rk + `144` j0_ws + `80` tag_ws). -/
def aes256GcmWorkBytes : Nat := 1184

/-- Total scratch workspace bytes for `aes128_gcm_open` (`16` calc_tag + `928` work). -/
def aes128GcmOpenWorkBytes : Nat := 944

/-- Total scratch workspace bytes for `aes256_gcm_open` (`16` calc_tag + `1184` work). -/
def aes256GcmOpenWorkBytes : Nat := 1200

/-! ## 2. Constant-Time Tag Compare, Memory Zeroize, & Branchless Masking -/

/-- `gcm_ct_eq16(pa, pb) -> l`: branch-free 16-byte equality test returning `1` iff
`pa[0..16) == pb[0..16)` and `0` otherwise (`0` conditional branches). -/
def gcmCtEq16Body : Func [i64, i64] [i64] :=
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

def gcmCtEq16Fn : Fn := ⟨"gcm_ct_eq16", [i64, i64], [i64], gcmCtEq16Body⟩

/-- `gcm_memzero(buf, len)`: overwrite `buf[0..len)` with zero bytes (`len` is public). -/
def gcmMemzeroBody : Func [i64, i64] [] :=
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

def gcmMemzeroFn : Fn := ⟨"gcm_memzero", [i64, i64], [], gcmMemzeroBody⟩

/-- `gcm_ct_mask_bytes(buf, len, keep)`: branchlessly keep `buf[0..len)` when `keep = true` or
zeroize every byte when `keep = false` via `select` (`0` branches on `keep`). -/
def gcmCtMaskBytesBody : Func [i64, i64, .bool] [] :=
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

def gcmCtMaskBytesFn : Fn := ⟨"gcm_ct_mask_bytes", [i64, i64, .bool], [], gcmCtMaskBytesBody⟩

/-! ## 3. GHASH Streaming, GCTR Core, & Tag Computation -/

/-- `gcm_ghash_step(acc16, h16, blk16, tmp16)`: XORs `acc16` and `blk16` into `tmp16`, then
calls `$ghash_blocks(acc16, h16, tmp16, 1:l)` to compute `gf128Mul (acc.xor blk) h`. -/
def gcmGhashStepBody : Func [i64, i64, i64, i64] [] :=
  tqbe(%acc16:l, %h16:l, %blk16:l, %tmp16:l) -> () {
    %a0:l = load %acc16
    %acc8:l = add %acc16, 8
    %a1:l = load %acc8
    %b0:l = load %blk16
    %blk8:l = add %blk16, 8
    %b1:l = load %blk8
    %x0:l = xor %a0, %b0
    %x1:l = xor %a1, %b1
    store %x0, %tmp16
    %tmp8:l = add %tmp16, 8
    store %x1, %tmp8
    call $ghash_blocks(%acc16, %h16, %tmp16, (1:l))
    ret
  }

def gcmGhashStepFn : Fn := ⟨"gcm_ghash_step", [i64, i64, i64, i64], [], gcmGhashStepBody⟩

/-- `gcm_ghash_feed(acc16, h16, data, data_len, tmp32)`: feeds `data[0..data_len)` padded with
zeros to a 16-byte boundary into `acc16` using `tmp32[0..16)` for tail padding and `tmp32[16..32)`
(or `tmp32[0..16)` on full blocks) as `gcm_ghash_step` scratch. -/
def gcmGhashFeedBody : Func [i64, i64, i64, i64, i64] [] :=
  tqbe(%acc16:l, %h16:l, %data:l, %data_len:l, %tmp32:l) -> () {
    %nblk:l = lshr %data_len, 4
    @tail() {
      %rem:l = and %data_len, 15
      %has_rem:b = cnel %rem, 0
      jnz %has_rem, {
        store (0:l), %tmp32
        %t8:l = add %tmp32, 8
        store (0:l), %t8
        %off:l = shl %nblk, 4
        %tp:l = add %data, %off
        loop @tlp(%i:l = 0) -> @tdone() {
          %sp:l = add %tp, %i
          %dp2:l = add %tmp32, %i
          %b:i8 = load %sp
          store %b, %dp2
          %i1:l = add %i, 1
          %tmore:b = cultl %i1, %rem
          jnz %tmore, continue @tlp(%i1), break @tdone()
        }
        %tmp_hi:l = add %tmp32, 16
        call $gcm_ghash_step(%acc16, %h16, %tmp32, %tmp_hi)
        ret
      }, { ret }
    }
    %has_blk:b = cnel %nblk, 0
    jnz %has_blk, {
      loop @blp(%dp:l = %data, %rem_blk:l = %nblk) -> @bdone() {
        call $gcm_ghash_step(%acc16, %h16, %dp, %tmp32)
        %dp1:l = add %dp, 16
        %rem1:l = sub %rem_blk, 1
        %more:b = cnel %rem1, 0
        jnz %more, continue @blp(%dp1, %rem1), break @bdone()
      }
      jmp @tail()
    }, @tail()
  }

def gcmGhashFeedFn : Fn := ⟨"gcm_ghash_feed", [i64, i64, i64, i64, i64], [], gcmGhashFeedBody⟩

/-- `gcm_gctr_core(out, inp, len, rk_buf, j0_ws144, mid_rounds)`: NIST SP 800-38D `GCTR` using
`j0_ws144[0..16)` = initial counter block (`iv12 || be32(ctr0)`), `j0_ws144[16..80)` = `in64`, and
`j0_ws144[80..144)` = `out64`, encrypting 16 bytes per iteration via `$aes_encrypt_4blocks_rounds`
and incrementing the big-endian 32-bit counter modulo `2^32`. -/
def gcmGctrCoreBody : Func [i64, i64, i64, i64, i64, i64] [] :=
  tqbe(%out:l, %inp:l, %len:l, %rk_buf:l, %j0_ws144:l, %mid_rounds:l) -> () {
    %empty:b = ceql %len, 0
    jnz %empty, { ret }, {
      %j8:l = add %j0_ws144, 8
      %j12:l = add %j0_ws144, 12
      %iv0_7:l = load %j0_ws144
      %iv8_11:w = load %j8
      %ctr_be0:w = load %j12
      %ctr0:w = bswap %ctr_be0
      %in64:l = add %j0_ws144, 16
      %out64:l = add %j0_ws144, 80
      store %iv0_7, %in64
      %in8:l = add %in64, 8
      store %iv8_11, %in8
      %in_ctr_p:l = add %in64, 12
      %in16:l = add %in64, 16
      %in24:l = add %in64, 24
      %in32:l = add %in64, 32
      %in40:l = add %in64, 40
      %in48:l = add %in64, 48
      %in56:l = add %in64, 56
      store (0:l), %in16
      store (0:l), %in24
      store (0:l), %in32
      store (0:l), %in40
      store (0:l), %in48
      store (0:l), %in56
      loop @blp(%op:l = %out, %ip:l = %inp, %rem:l = %len, %cctr:w = %ctr0) -> @bdone() {
        %ctr_be:w = bswap %cctr
        store %ctr_be, %in_ctr_p
        call $aes_encrypt_4blocks_rounds(%out64, %rk_buf, %in64, %mid_rounds)
        %lt16:b = cultl %rem, 16
        %chunk:l = select %lt16, %rem, 16
        loop @xlp(%i:l = 0) -> @xdone() {
          %pi:l = add %ip, %i
          %ki:l = add %out64, %i
          %po:l = add %op, %i
          %bi:i8 = load %pi
          %kbi:i8 = load %ki
          %xi:i8 = xor %bi, %kbi
          store %xi, %po
          %i1:l = add %i, 1
          %xmore:b = cultl %i1, %chunk
          jnz %xmore, continue @xlp(%i1), break @xdone()
        }
        %op1:l = add %op, %chunk
        %ip1:l = add %ip, %chunk
        %rem1:l = sub %rem, %chunk
        %cctr1:w = add %cctr, 1
        %more:b = cnel %rem1, 0
        jnz %more, continue @blp(%op1, %ip1, %rem1, %cctr1), break @bdone()
      }
      ret
    }
  }

def gcmGctrCoreFn : Fn :=
  ⟨"gcm_gctr_core", [i64, i64, i64, i64, i64, i64], [], gcmGctrCoreBody⟩

/-- `gcm_tag_core(tag_out16, ws80, aad, aad_len, ct, ct_len)`: computes
`GHASH_H(aad || pad || ct || pad || len64(aad) || len64(ct)) XOR S0` into `tag_out16[0..16)`.
`ws80` layout: `[0..16)` `H`, `[16..32)` `S0`, `[32..48)` `acc16`, `[48..80)` `tmp32`. -/
def gcmTagCoreBody : Func [i64, i64, i64, i64, i64, i64] [] :=
  tqbe(%tag_out16:l, %ws80:l, %aad:l, %aad_len:l, %ct:l, %ct_len:l) -> () {
    %s0_16:l = add %ws80, 16
    %acc16:l = add %ws80, 32
    %acc8:l = add %acc16, 8
    %tmp32:l = add %ws80, 48
    %tmp8:l = add %tmp32, 8
    %tmp_hi:l = add %tmp32, 16
    store (0:l), %acc16
    store (0:l), %acc8
    call $gcm_ghash_feed(%acc16, %ws80, %aad, %aad_len, %tmp32)
    call $gcm_ghash_feed(%acc16, %ws80, %ct, %ct_len, %tmp32)
    %aad_bits:l = shl %aad_len, 3
    %ct_bits:l = shl %ct_len, 3
    %aad_be:l = bswap %aad_bits
    %ct_be:l = bswap %ct_bits
    store %aad_be, %tmp32
    store %ct_be, %tmp8
    call $gcm_ghash_step(%acc16, %ws80, %tmp32, %tmp_hi)
    %y0:l = load %acc16
    %y1:l = load %acc8
    %s0:l = load %s0_16
    %s0_8:l = add %s0_16, 8
    %s1:l = load %s0_8
    %t0:l = xor %y0, %s0
    %t1:l = xor %y1, %s1
    store %t0, %tag_out16
    %tag8:l = add %tag_out16, 8
    store %t1, %tag8
    ret
  }

def gcmTagCoreFn : Fn :=
  ⟨"gcm_tag_core", [i64, i64, i64, i64, i64, i64], [], gcmTagCoreBody⟩

/-! ## 4. Shared Key/Nonce Setup Combinator & Top-Level 6-Arg AEAD Entry Points -/

/-- Dispatch AES-128 vs AES-256 bitsliced key expansion. -/
def callExpandKeyK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (is256 : Bool) (rk_buf key_ptr : V i64) (k : Expr V L rs) : Expr V L rs :=
  if is256 then
    tqbe {
      call $aes256_expand_key(%rk_buf, %key_ptr)
      ⟨k⟩
    }
  else
    tqbe {
      call $aes128_expand_key(%rk_buf, %key_ptr)
      ⟨k⟩
    }

/-- Compute `H = E_K(0^128)` and `S0 = E_K(IV12 || 0x00000001)` in a single
`$aes_encrypt_4blocks_rounds` call, store `(H, S0)` into `tag_ws[0..32)`, and initialize
`j0_ws[0..16)` to `IV12 || 0x00000002`. -/
def gcmInitWsK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (iv12 rk_buf j0_ws tag_ws : V i64) (midRounds : BitVec 64)
    (k : Expr V L rs) : Expr V L rs :=
  tqbe {
    %iv0_7:l = load %iv12
    %iv8_p:l = add %iv12, 8
    %iv8_11:w = load %iv8_p
    %in64:l = add %j0_ws, 16
    %out64:l = add %j0_ws, 80
    store (0:l), %in64
    %in8:l = add %in64, 8
    store (0:l), %in8
    %in16:l = add %in64, 16
    store %iv0_7, %in16
    %in24:l = add %in64, 24
    store %iv8_11, %in24
    %in28:l = add %in64, 28
    store (0x01000000:w), %in28
    %in32:l = add %in64, 32
    store (0:l), %in32
    %in40:l = add %in64, 40
    store (0:l), %in40
    %in48:l = add %in64, 48
    store (0:l), %in48
    %in56:l = add %in64, 56
    store (0:l), %in56
    %mr:l = copy imm ⟨midRounds⟩
    call $aes_encrypt_4blocks_rounds(%out64, %rk_buf, %in64, %mr)
    %h0:l = load %out64
    %o8:l = add %out64, 8
    %h1:l = load %o8
    %o16:l = add %out64, 16
    %s0:l = load %o16
    %o24:l = add %out64, 24
    %s1:l = load %o24
    store %h0, %tag_ws
    %tw8:l = add %tag_ws, 8
    store %h1, %tw8
    %tw16:l = add %tag_ws, 16
    store %s0, %tw16
    %tw24:l = add %tag_ws, 24
    store %s1, %tw24
    store %iv0_7, %j0_ws
    %j8:l = add %j0_ws, 8
    store %iv8_11, %j8
    %j12:l = add %j0_ws, 12
    store (0x02000000:w), %j12
    ⟨k⟩
  }

/-- Shared parameterized body for `aes128_gcm_seal` (`is256 = false`) and `aes256_gcm_seal`
(`is256 = true`). -/
def aesGcmSealBody (is256 : Bool) : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  let ivOff : BitVec 64 := if is256 then 32#64 else 16#64
  let rkBytes : BitVec 64 := BitVec.ofNat 64 (if is256 then aes256GcmRkBytes else aes128GcmRkBytes)
  let midRounds : BitVec 64 := if is256 then 13#64 else 9#64
  let workBytes : BitVec 64 :=
    BitVec.ofNat 64 (if is256 then aes256GcmWorkBytes else aes128GcmWorkBytes)
  tqbe(%out_ws:l, %key_iv:l, %aad:l, %aad_len:l, %pt:l, %pt_len:l) -> l {
    %aad_bad:b = cugtl %aad_len, imm ⟨BitVec.ofNat 64 gcmMaxAadBytes⟩
    jnz %aad_bad, { ret 0 }, {
      %pt_bad:b = cugtl %pt_len, imm ⟨BitVec.ofNat 64 gcmMaxPtBytes⟩
      jnz %pt_bad, { ret 0 }, {
        %tag_p:l = add %out_ws, %pt_len
        %ws:l = add %tag_p, 16
        %iv12:l = add %key_iv, imm ⟨ivOff⟩
        %j0_ws:l = add %ws, imm ⟨rkBytes⟩
        %tag_ws:l = add %j0_ws, 144
        use callExpandKeyK(⟨is256⟩, %ws, %key_iv)
        use gcmInitWsK(%iv12, %ws, %j0_ws, %tag_ws, ⟨midRounds⟩)
        %mr:l = copy imm ⟨midRounds⟩
        %wb:l = copy imm ⟨workBytes⟩
        call $gcm_gctr_core(%out_ws, %pt, %pt_len, %ws, %j0_ws, %mr)
        call $gcm_tag_core(%tag_p, %tag_ws, %aad, %aad_len, %out_ws, %pt_len)
        call $gcm_memzero(%ws, %wb)
        ret 1
      }
    }
  }

/-- Shared parameterized body for `aes128_gcm_open` (`is256 = false`) and `aes256_gcm_open`
(`is256 = true`). -/
def aesGcmOpenBody (is256 : Bool) : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  let ivOff : BitVec 64 := if is256 then 32#64 else 16#64
  let rkBytes : BitVec 64 := BitVec.ofNat 64 (if is256 then aes256GcmRkBytes else aes128GcmRkBytes)
  let midRounds : BitVec 64 := if is256 then 13#64 else 9#64
  let openWorkBytes : BitVec 64 :=
    BitVec.ofNat 64 (if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes)
  tqbe(%out_ws:l, %key_iv:l, %aad:l, %aad_len:l, %ct_tag:l, %ct_tag_len:l) -> l {
    %too_short:b = cultl %ct_tag_len, 16
    jnz %too_short, { ret 0 }, {
      %ct_len:l = sub %ct_tag_len, 16
      %aad_bad:b = cugtl %aad_len, imm ⟨BitVec.ofNat 64 gcmMaxAadBytes⟩
      jnz %aad_bad, { ret 0 }, {
        %ct_bad:b = cugtl %ct_len, imm ⟨BitVec.ofNat 64 gcmMaxPtBytes⟩
        jnz %ct_bad, { ret 0 }, {
          %tag_in:l = add %ct_tag, %ct_len
          %ws:l = add %out_ws, %ct_len
          %rk_buf:l = add %ws, 16
          %iv12:l = add %key_iv, imm ⟨ivOff⟩
          %j0_ws:l = add %rk_buf, imm ⟨rkBytes⟩
          %tag_ws:l = add %j0_ws, 144
          use callExpandKeyK(⟨is256⟩, %rk_buf, %key_iv)
          use gcmInitWsK(%iv12, %rk_buf, %j0_ws, %tag_ws, ⟨midRounds⟩)
          call $gcm_tag_core(%ws, %tag_ws, %aad, %aad_len, %ct_tag, %ct_len)
          %ok:l = call $gcm_ct_eq16(%tag_in, %ws)
          %mr:l = copy imm ⟨midRounds⟩
          %owb:l = copy imm ⟨openWorkBytes⟩
          call $gcm_gctr_core(%out_ws, %ct_tag, %ct_len, %rk_buf, %j0_ws, %mr)
          %keep:b = ceql %ok, 1
          call $gcm_ct_mask_bytes(%out_ws, %ct_len, %keep)
          call $gcm_memzero(%ws, %owb)
          ret %ok
        }
      }
    }
  }

/-- `aes128_gcm_seal(out_ws, key_iv28, aad, aad_len, pt, pt_len) -> l`:
writes `ct` to `out_ws[0..pt_len)`, `tag16` to `out_ws[pt_len..pt_len+16)`, uses `928`-byte
workspace at `out_ws[pt_len+16..pt_len+944)`, wipes workspace, and returns `1` (`0` on length
overflow). -/
def aes128GcmSealBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  aesGcmSealBody false

def aes128GcmSealFn : Fn :=
  ⟨"aes128_gcm_seal", [i64, i64, i64, i64, i64, i64], [i64], aes128GcmSealBody⟩

/-- `aes128_gcm_open(out_ws, key_iv28, aad, aad_len, ct_tag, ct_tag_len) -> l`:
constant-time authenticated decryption (`out_ws` size = `ct_len + 944`); wipes workspace and
branchlessly masks `out_ws[0..ct_len)` to zero on tag mismatch (`0` reject, `1` accept). -/
def aes128GcmOpenBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  aesGcmOpenBody false

def aes128GcmOpenFn : Fn :=
  ⟨"aes128_gcm_open", [i64, i64, i64, i64, i64, i64], [i64], aes128GcmOpenBody⟩

/-- `aes256_gcm_seal(out_ws, key_iv44, aad, aad_len, pt, pt_len) -> l`:
writes `ct` to `out_ws[0..pt_len)`, `tag16` to `out_ws[pt_len..pt_len+16)`, uses `1184`-byte
workspace at `out_ws[pt_len+16..pt_len+1200)`, wipes workspace, and returns `1` (`0` on length
overflow). -/
def aes256GcmSealBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  aesGcmSealBody true

def aes256GcmSealFn : Fn :=
  ⟨"aes256_gcm_seal", [i64, i64, i64, i64, i64, i64], [i64], aes256GcmSealBody⟩

/-- `aes256_gcm_open(out_ws, key_iv44, aad, aad_len, ct_tag, ct_tag_len) -> l`:
constant-time authenticated decryption (`out_ws` size = `ct_len + 1200`); wipes workspace and
branchlessly masks `out_ws[0..ct_len)` to zero on tag mismatch (`0` reject, `1` accept). -/
def aes256GcmOpenBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  aesGcmOpenBody true

def aes256GcmOpenFn : Fn :=
  ⟨"aes256_gcm_open", [i64, i64, i64, i64, i64, i64], [i64], aes256GcmOpenBody⟩

/-! ## 5. Complete Topological `Module` Bundle (`aesGcmMod`) -/

/-- Complete 20-function AES-128-GCM & AES-256-GCM QBE module in strict callee-first order,
reusing all `9` core bitsliced AES & GHASH functions from `AesBitsliced`. -/
def aesGcmFns : List Fn :=
  [ aesSboxBsFn
  , aesSubWordCtFn
  , aesStoreRkBsFn
  , aes128ExpandKeyFn
  , aes256ExpandKeyFn
  , aesEncrypt4BlocksRoundsFn
  , aes128Encrypt4BlocksFn
  , aes256Encrypt4BlocksFn
  , ghashBlocksFn
  , gcmCtEq16Fn
  , gcmMemzeroFn
  , gcmCtMaskBytesFn
  , gcmGhashStepFn
  , gcmGhashFeedFn
  , gcmGctrCoreFn
  , gcmTagCoreFn
  , aes128GcmSealFn
  , aes128GcmOpenFn
  , aes256GcmSealFn
  , aes256GcmOpenFn ]

/-- Closed, extern-free, exit-free QBE module for constant-time AES-128-GCM & AES-256-GCM. -/
def aesGcmMod : Module := ⟨aesGcmFns, [], [], []⟩

end LeanQbe.T.Examples.Crypto.AesGcm

end
