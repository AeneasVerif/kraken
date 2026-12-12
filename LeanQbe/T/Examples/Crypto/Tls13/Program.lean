/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.Crypto.HmacHkdf.Program
public import LeanQbe.T.Examples.Crypto.Sha384.Program
public import LeanQbe.T.Examples.Crypto.AesGcm.Program
public import LeanQbe.T.Examples.Crypto.ChaChaPoly.Program

/-!
# Verified Constant-Time BoringSSL TLS 1.3 (`RFC 8446`) QBE IR Modules (`Tls13.Program`)

Four self-contained, 100% DOIT-safe (`fnIsDoitSafe = true`), branch-free-on-secrets, callee-first
topological (`checkAcyclic = true`) QBE IR modules (every function `≤ 6` register arguments, `0`
`stackAlloc`, `0` externs, `0` exits) composing our verified `HmacHkdf`, `Sha384`, `AesGcm`, and
`ChaChaPoly` modules:

1. `tls13KeySched256Mod`: RFC 8446 §7.1 SHA-256 key schedule (`tls13_encode_hkdf_label`,
   `tls13_derive_secret_sha256`, `tls13_derive_key_iv_aes128`, `tls13_key_schedule_sha256`).
2. `tls13KeySched384Mod`: RFC 8446 §7.1 SHA-384 key schedule (`tls13_encode_hkdf_label`,
   `tls13_derive_secret_sha384`, `tls13_derive_key_iv_aes256`, `tls13_key_schedule_sha384`).
3. `tls13RecordAesMod`: RFC 8446 §5.2/§5.4 record layer over `AES-128-GCM`
   (`tls13_make_nonce`, `tls13_build_record_aad`, `tls13_unpad_inner_ct`,
   `tls13_record_seal_aes128`, `tls13_record_open_aes128`).
4. `tls13RecordChaChaMod`: RFC 8446 §5.2/§5.4 record layer over `ChaCha20-Poly1305`
   (`tls13_make_nonce`, `tls13_build_record_aad`, `tls13_unpad_inner_ct`,
   `tls13_record_seal_chacha20`, `tls13_record_open_chacha20`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Crypto.Tls13

open LeanQbe.T
open LeanQbe.T.Examples.Crypto

/-! ## 1. Workspace & Output Size Constants -/

/-- Workspace size for `tls13_derive_secret_sha256`: `32` digest + `680` HKDF + `520` label. -/
def tls13DeriveSecret256WorkBytes : Nat := 1232

/-- Workspace size for `tls13_derive_key_iv_aes128`: `28` key||iv + `680` HKDF + `52` scratch. -/
def tls13DeriveKeyIv256WorkBytes : Nat := 768

/-- Total `out_ws` size for `tls13_key_schedule_sha256` (`[0..512)` out, `[512..2048)` scratch). -/
def tls13KeySched256WorkBytes : Nat := 2048

/-- Workspace size for `tls13_derive_secret_sha384`: `48` digest + `1360` HKDF + `520` label. -/
def tls13DeriveSecret384WorkBytes : Nat := 1928

/-- Workspace size for `tls13_derive_key_iv_aes256`: `44` key||iv + `1360` HKDF + `44` scratch. -/
def tls13DeriveKeyIv384WorkBytes : Nat := 1448

/-- Total `out_ws` size for `tls13_key_schedule_sha384` (`[0..524)` out, `[528..3072)` scratch). -/
def tls13KeySched384WorkBytes : Nat := 3072

/-- Fixed scratch overhead (beyond `5 + enc_len + inner_len`) for `tls13_record_seal_aes128`. -/
def tls13RecordAesSealWorkBytes : Nat := 956

/-- Fixed scratch overhead (beyond `16 + inner_len`) for `tls13_record_open_aes128`. -/
def tls13RecordAesOpenWorkBytes : Nat := 980

/-- Fixed scratch overhead (beyond `5 + enc_len + inner_len`) for `tls13_record_seal_chacha20`. -/
def tls13RecordChaChaSealWorkBytes : Nat := 116

/-- Fixed scratch overhead (beyond `16 + inner_len`) for `tls13_record_open_chacha20`. -/
def tls13RecordChaChaOpenWorkBytes : Nat := 140

/-! ## 2. PHOAS Combinators & Shared `HkdfLabel` Encoder -/

/-- Store a compile-time list of constant bytes at `ptr + off`. -/
def storeBytesAtK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (ptr : V i64) (off : Nat) : List UInt8 → Expr V L rs → Expr V L rs
  | [], k => k
  | b :: rest, k =>
    let imm8 : BitVec 8 := b.toBitVec
    if off == 0 then
      tqbe {
        store i8 imm ⟨imm8⟩, %ptr
        ⟨storeBytesAtK ptr 1 rest k⟩
      }
    else
      let off64 : BitVec 64 := BitVec.ofNat 64 off
      tqbe {
        %p:l = add %ptr, imm ⟨off64⟩
        store i8 imm ⟨imm8⟩, %p
        ⟨storeBytesAtK ptr (off + 1) rest k⟩
      }

/-- Length-only inline byte copy loop from `src[0..len)` to `dst[0..len)`. -/
def copyBytesInlineK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (dst src len : V i64) (k : Expr V L rs) : Expr V L rs :=
  tqbe {
    @done() {
      ⟨k⟩
    }
    %has_data:b = cnel %len, 0
    jnz %has_data, {
      loop @clp(%i:l = 0) -> @cdone() {
        %sp:l = add %src, %i
        %b8:i8 = load %sp
        %dp:l = add %dst, %i
        store %b8, %dp
        %i1:l = add %i, 1
        %more:b = cultl %i1, %len
        jnz %more, continue @clp(%i1), break @cdone()
      }
      jmp @done()
    }, @done()
  }

/-- `tls13_encode_hkdf_label(out_buf, out_len_u16, label, label_len, ctx, ctx_len) -> total_len`:
encodes RFC 8446 §7.1 `HkdfLabel` (`be16(out_len) || u8(6 + label_len) || "tls13 " || label ||
u8(ctx_len) || ctx`), returning `0` if `out_len_u16 > 65535`, `label_len > 249`, or
`ctx_len > 255`. Uses inline byte-copy loops so it shares identically across SHA-256 and SHA-384
modules. -/
def tls13EncodeHkdfLabelFn : Fn :=
  tqbe $tls13_encode_hkdf_label(%out_buf:l, %out_len:l, %label:l, %label_len:l,
      %ctx:l, %ctx_len:l) -> l {
    %ok_out:b = culel %out_len, 65535
    check %ok_out else { ret 0 }
    %ok_lbl:b = culel %label_len, 249
    check %ok_lbl else { ret 0 }
    %ok_ctx:b = culel %ctx_len, 255
    check %ok_ctx else { ret 0 }
    %hi:l = lshr %out_len, 8
    %hi8:i8 = trunc %hi
    %lo8:i8 = trunc %out_len
    store %hi8, %out_buf
    %p1:l = add %out_buf, 1
    store %lo8, %p1
    %plen:l = add %label_len, 6
    %plen8:i8 = trunc %plen
    %p2:l = add %out_buf, 2
    store %plen8, %p2
    use storeBytesAtK(%out_buf, ⟨3⟩, ⟨CbsCbb.asciiBytes "tls13 "⟩)
    %lbl_dst:l = add %out_buf, 9
    use copyBytesInlineK(%lbl_dst, %label, %label_len)
    %ctx_off:l = add 9, %label_len
    %clen_p:l = add %out_buf, %ctx_off
    %clen8:i8 = trunc %ctx_len
    store %clen8, %clen_p
    %ctx_dst:l = add %clen_p, 1
    use copyBytesInlineK(%ctx_dst, %ctx, %ctx_len)
    %tot0:l = add %ctx_off, 1
    %tot:l = add %tot0, %ctx_len
    ret %tot
  }

/-! ## 3. Shared Key-Schedule Combinators & Entry Points (SHA-256 & SHA-384) -/

/-- Dispatch `$hkdf_expand_sha256` vs `$hkdf_expand_sha384`. -/
def callHkdfExpandK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (is384 : Bool) (out_ws okm_len prk prk_len info info_len : V i64)
    (k : V i64 → Expr V L rs) : Expr V L rs :=
  if is384 then
    tqbe {
      %r:l = call $hkdf_expand_sha384(%out_ws, %okm_len, %prk, %prk_len, %info, %info_len)
      ⟨k r⟩
    }
  else
    tqbe {
      %r:l = call $hkdf_expand_sha256(%out_ws, %okm_len, %prk, %prk_len, %info, %info_len)
      ⟨k r⟩
    }

/-- Dispatch `$hmac_memzero` vs `$sha384_memzero`. -/
def callHashMemzeroK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (is384 : Bool) (buf len : V i64) (k : Expr V L rs) : Expr V L rs :=
  if is384 then
    tqbe {
      call $sha384_memzero(%buf, %len)
      ⟨k⟩
    }
  else
    tqbe {
      call $hmac_memzero(%buf, %len)
      ⟨k⟩
    }

/-- Dispatch `$hmac_copy_bytes` vs `$sha384_copy_bytes`. -/
def callHashCopyK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (is384 : Bool) (dst src len : V i64) (k : Expr V L rs) : Expr V L rs :=
  if is384 then
    tqbe {
      call $sha384_copy_bytes(%dst, %src, %len)
      ⟨k⟩
    }
  else
    tqbe {
      call $hmac_copy_bytes(%dst, %src, %len)
      ⟨k⟩
    }

/-- Dispatch `$tls13_derive_secret_sha256` vs `$tls13_derive_secret_sha384`. -/
def callDeriveSecretK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (is384 : Bool) (out_ws secret label lbl_len thash thash_len : V i64)
    (k : V i64 → Expr V L rs) : Expr V L rs :=
  if is384 then
    tqbe {
      %r:l = call $tls13_derive_secret_sha384(%out_ws, %secret, %label, %lbl_len,
        %thash, %thash_len)
      ⟨k r⟩
    }
  else
    tqbe {
      %r:l = call $tls13_derive_secret_sha256(%out_ws, %secret, %label, %lbl_len,
        %thash, %thash_len)
      ⟨k r⟩
    }

/-- Dispatch `$hkdf_extract_sha256` vs `$hkdf_extract_sha384`. -/
def callHkdfExtractK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (is384 : Bool) (prk salt slen ikm ilen work : V i64)
    (k : V i64 → Expr V L rs) : Expr V L rs :=
  if is384 then
    tqbe {
      %r:l = call $hkdf_extract_sha384(%prk, %salt, %slen, %ikm, %ilen, %work)
      ⟨k r⟩
    }
  else
    tqbe {
      %r:l = call $hkdf_extract_sha256(%prk, %salt, %slen, %ikm, %ilen, %work)
      ⟨k r⟩
    }

/-- Dispatch `$tls13_derive_key_iv_aes128` vs `$tls13_derive_key_iv_aes256`. -/
def callDeriveKeyIvK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (is384 : Bool) (out_ws traffic : V i64) (k : V i64 → Expr V L rs) : Expr V L rs :=
  if is384 then
    tqbe {
      %r:l = call $tls13_derive_key_iv_aes256(%out_ws, %traffic)
      ⟨k r⟩
    }
  else
    tqbe {
      %r:l = call $tls13_derive_key_iv_aes128(%out_ws, %traffic)
      ⟨k r⟩
    }

/-- Shared parameterized body for `tls13_derive_secret_sha256` (`is384 = false`) and
`tls13_derive_secret_sha384` (`is384 = true`). -/
def tls13DeriveSecretBody (is384 : Bool) : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  let dlen : BitVec 64 := if is384 then 48#64 else 32#64
  let lblOff : BitVec 64 := if is384 then 1408#64 else 712#64
  tqbe(%out_ws:l, %secret:l, %label:l, %label_len:l, %thash:l, %thash_len:l) -> l {
    %dlen_v:l = copy imm ⟨dlen⟩
    %lbl_buf:l = add %out_ws, imm ⟨lblOff⟩
    %lbl_len:l = call $tls13_encode_hkdf_label(%lbl_buf, %dlen_v, %label, %label_len,
      %thash, %thash_len)
    %ok_lbl:b = cnel %lbl_len, 0
    check %ok_lbl else { ret 0 }
    %ok:l <- callHkdfExpandK(⟨is384⟩, %out_ws, %dlen_v, %secret, %dlen_v, %lbl_buf, %lbl_len)
    use callHashMemzeroK(⟨is384⟩, %lbl_buf, %lbl_len)
    ret %ok
  }

/-- Shared parameterized body for `tls13_derive_key_iv_aes128` (`is384 = false`) and
`tls13_derive_key_iv_aes256` (`is384 = true`). Writes `key` at `out_ws[0..keyLen)` and `iv12`
at `out_ws[keyLen..keyLen+12)`. -/
def tls13DeriveKeyIvBody (is384 : Bool) : Func [i64, i64] [i64] :=
  let keyLen : BitVec 64 := if is384 then 32#64 else 16#64
  let secretLen : BitVec 64 := if is384 then 48#64 else 32#64
  let lblOff : BitVec 64 := if is384 then 1408#64 else 720#64
  tqbe(%out_ws:l, %traffic:l) -> l {
    %klen_v:l = copy imm ⟨keyLen⟩
    %slen_v:l = copy imm ⟨secretLen⟩
    %iv_out:l = add %out_ws, imm ⟨keyLen⟩
    %lbl_buf:l = add %out_ws, imm ⟨lblOff⟩
    %str_buf:l = add %lbl_buf, 32
    %empty:l = copy 0
    %three:l = copy 3
    %two:l = copy 2
    %twelve:l = copy 12
    %forty:l = copy 40
    use storeBytesAtK(%str_buf, ⟨0⟩, ⟨labelKey⟩)
    %klbl_len:l = call $tls13_encode_hkdf_label(%lbl_buf, %klen_v, %str_buf, %three,
      %str_buf, %empty)
    %ok1:l <- callHkdfExpandK(⟨is384⟩, %out_ws, %klen_v, %traffic, %slen_v, %lbl_buf, %klbl_len)
    use storeBytesAtK(%str_buf, ⟨0⟩, ⟨labelIv⟩)
    %ilbl_len:l = call $tls13_encode_hkdf_label(%lbl_buf, %twelve, %str_buf, %two,
      %str_buf, %empty)
    %ok2:l <- callHkdfExpandK(⟨is384⟩, %iv_out, %twelve, %traffic, %slen_v, %lbl_buf, %ilbl_len)
    use callHashMemzeroK(⟨is384⟩, %lbl_buf, %forty)
    %ok:l = and %ok1, %ok2
    ret %ok
  }

/-- Derive a secret into `tmpWork[0..dlen)` and copy it to `outBase + outOff`, accumulating
status into `okAcc`. -/
def deriveSecretSlotK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (is384 : Bool) (outBase tmpWork lblStr secret thash okAcc : V i64)
    (outOff : Nat) (label : List UInt8) (thashLen : Nat)
    (k : V i64 → Expr V L rs) : Expr V L rs :=
  let dlen : BitVec 64 := if is384 then 48#64 else 32#64
  let off64 : BitVec 64 := BitVec.ofNat 64 outOff
  let lblLen64 : BitVec 64 := BitVec.ofNat 64 label.length
  let thashLen64 : BitVec 64 := BitVec.ofNat 64 thashLen
  tqbe {
    use storeBytesAtK(%lblStr, ⟨0⟩, ⟨label⟩)
    %llen:l = copy imm ⟨lblLen64⟩
    %tlen:l = copy imm ⟨thashLen64⟩
    %dlen_v:l = copy imm ⟨dlen⟩
    %r:l <- callDeriveSecretK(⟨is384⟩, %tmpWork, %secret, %lblStr, %llen, %thash, %tlen)
    %dst:l = add %outBase, imm ⟨off64⟩
    use callHashCopyK(⟨is384⟩, %dst, %tmpWork, %dlen_v)
    %nok:l = and %okAcc, %r
    ⟨k nok⟩
  }

/-- Run `HKDF-Extract` into `tmpWork[0..dlen)` and copy the PRK to `outBase + outOff`. -/
def extractSlotK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (is384 : Bool) (outBase tmpWork salt ikm okAcc : V i64)
    (outOff ikmLen : Nat) (k : V i64 → Expr V L rs) : Expr V L rs :=
  let dlen : BitVec 64 := if is384 then 48#64 else 32#64
  let off64 : BitVec 64 := BitVec.ofNat 64 outOff
  let ikmLen64 : BitVec 64 := BitVec.ofNat 64 ikmLen
  tqbe {
    %dlen_v:l = copy imm ⟨dlen⟩
    %ilen_v:l = copy imm ⟨ikmLen64⟩
    %ework:l = add %tmpWork, imm ⟨dlen⟩
    %r:l <- callHkdfExtractK(⟨is384⟩, %tmpWork, %salt, %dlen_v, %ikm, %ilen_v, %ework)
    %dst:l = add %outBase, imm ⟨off64⟩
    use callHashCopyK(⟨is384⟩, %dst, %tmpWork, %dlen_v)
    %nok:l = and %okAcc, %r
    ⟨k nok⟩
  }

/-- Derive `(key, iv)` from `outBase + trafficOff` into `tmpWork[0..keyIvBytes)` and copy to
`outBase + outOff`. -/
def deriveKeyIvSlotK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (is384 : Bool) (outBase tmpWork okAcc : V i64) (outOff trafficOff : Nat)
    (k : V i64 → Expr V L rs) : Expr V L rs :=
  let kvBytes : BitVec 64 := if is384 then 44#64 else 28#64
  let outOff64 : BitVec 64 := BitVec.ofNat 64 outOff
  let trOff64 : BitVec 64 := BitVec.ofNat 64 trafficOff
  tqbe {
    %kv_v:l = copy imm ⟨kvBytes⟩
    %tr_p:l = add %outBase, imm ⟨trOff64⟩
    %r:l <- callDeriveKeyIvK(⟨is384⟩, %tmpWork, %tr_p)
    %dst:l = add %outBase, imm ⟨outOff64⟩
    use callHashCopyK(⟨is384⟩, %dst, %tmpWork, %kv_v)
    %nok:l = and %okAcc, %r
    ⟨k nok⟩
  }

/-! ### Module 1: `tls13KeySched256Mod` (RFC 8446 §7.1 SHA-256 Key Schedule) -/

/-- `tls13_derive_secret_sha256(out_ws, secret32, label, label_len, thash, thash_len) -> rc`. -/
def tls13DeriveSecret256Fn : Fn :=
  ⟨"tls13_derive_secret_sha256", [i64, i64, i64, i64, i64, i64], [i64],
    tls13DeriveSecretBody false⟩

/-- `tls13_derive_key_iv_aes128(out_ws, traffic_secret32) -> rc`: writes `key16` at
`out_ws[0..16)` and `iv12` at `out_ws[16..28)`. -/
def tls13DeriveKeyIv256Fn : Fn :=
  ⟨"tls13_derive_key_iv_aes128", [i64, i64], [i64], tls13DeriveKeyIvBody false⟩

/-- `tls13_key_schedule_sha256(out_ws, ecdhe32, ch_sh32, ch_sf32) -> rc`: computes the full
RFC 8446 §7.1 `TLS_AES_128_GCM_SHA256` 1-RTT key schedule plus Client Finished `verify_data` into
`out_ws[0..496)`, zeroes `out_ws[496..512)`, and wipes scratch `out_ws[512..2048)`. -/
def tls13KeySched256EntryFn : Fn :=
  tqbe $tls13_key_schedule_sha256(%out_ws:l, %ecdhe32:l, %ch_sh32:l, %ch_sf32:l) -> l {
    %zero32:l = add %out_ws, 512
    %empty_h:l = add %out_ws, 544
    %lbl_str:l = add %out_ws, 576
    %tmp:l = add %out_ws, 640
    call $hmac_memzero(%zero32, (32:l))
    %ok0:l = call $sha256_hash(%empty_h, %zero32, (0:l), %tmp)
    %ok1:l <- extractSlotK(⟨false⟩, %out_ws, %tmp, %zero32, %zero32, %ok0, ⟨0⟩, ⟨32⟩)
    %ok2:l <- deriveSecretSlotK(⟨false⟩, %out_ws, %tmp, %lbl_str, %out_ws, %empty_h, %ok1,
      ⟨32⟩, ⟨labelDerived⟩, ⟨32⟩)
    %d_early:l = add %out_ws, 32
    %ok3:l <- extractSlotK(⟨false⟩, %out_ws, %tmp, %d_early, %ecdhe32, %ok2, ⟨64⟩, ⟨32⟩)
    %hs_sec:l = add %out_ws, 64
    %ok4:l <- deriveSecretSlotK(⟨false⟩, %out_ws, %tmp, %lbl_str, %hs_sec, %ch_sh32, %ok3,
      ⟨96⟩, ⟨labelClientHsTraffic⟩, ⟨32⟩)
    %ok5:l <- deriveSecretSlotK(⟨false⟩, %out_ws, %tmp, %lbl_str, %hs_sec, %ch_sh32, %ok4,
      ⟨128⟩, ⟨labelServerHsTraffic⟩, ⟨32⟩)
    %ok6:l <- deriveKeyIvSlotK(⟨false⟩, %out_ws, %tmp, %ok5, ⟨160⟩, ⟨96⟩)
    %ok7:l <- deriveKeyIvSlotK(⟨false⟩, %out_ws, %tmp, %ok6, ⟨188⟩, ⟨128⟩)
    %c_hs:l = add %out_ws, 96
    %s_hs:l = add %out_ws, 128
    %ok8:l <- deriveSecretSlotK(⟨false⟩, %out_ws, %tmp, %lbl_str, %c_hs, %zero32, %ok7,
      ⟨216⟩, ⟨labelFinished⟩, ⟨0⟩)
    %ok9:l <- deriveSecretSlotK(⟨false⟩, %out_ws, %tmp, %lbl_str, %s_hs, %zero32, %ok8,
      ⟨248⟩, ⟨labelFinished⟩, ⟨0⟩)
    %ok10:l <- deriveSecretSlotK(⟨false⟩, %out_ws, %tmp, %lbl_str, %hs_sec, %empty_h, %ok9,
      ⟨280⟩, ⟨labelDerived⟩, ⟨32⟩)
    %d_hs:l = add %out_ws, 280
    %ok11:l <- extractSlotK(⟨false⟩, %out_ws, %tmp, %d_hs, %zero32, %ok10, ⟨312⟩, ⟨32⟩)
    %m_sec:l = add %out_ws, 312
    %ok12:l <- deriveSecretSlotK(⟨false⟩, %out_ws, %tmp, %lbl_str, %m_sec, %ch_sf32, %ok11,
      ⟨344⟩, ⟨labelClientAppTraffic⟩, ⟨32⟩)
    %ok13:l <- deriveSecretSlotK(⟨false⟩, %out_ws, %tmp, %lbl_str, %m_sec, %ch_sf32, %ok12,
      ⟨376⟩, ⟨labelServerAppTraffic⟩, ⟨32⟩)
    %ok14:l <- deriveKeyIvSlotK(⟨false⟩, %out_ws, %tmp, %ok13, ⟨408⟩, ⟨344⟩)
    %ok15:l <- deriveKeyIvSlotK(⟨false⟩, %out_ws, %tmp, %ok14, ⟨436⟩, ⟨376⟩)
    %c_fink:l = add %out_ws, 216
    %hwork:l = add %tmp, 32
    %ok16:l = call $hmac_sha256(%tmp, %c_fink, (32:l), %ch_sf32, (32:l), %hwork)
    %c_vd:l = add %out_ws, 464
    call $hmac_copy_bytes(%c_vd, %tmp, (32:l))
    %pad_out:l = add %out_ws, 496
    call $hmac_memzero(%pad_out, (16:l))
    call $hmac_memzero(%zero32, (1536:l))
    %ok:l = and %ok15, %ok16
    ret %ok
  }

/-- Callee-first topological function list for `tls13KeySched256Mod`. -/
def tls13KeySched256Fns : List Fn :=
  HmacHkdf.hmacHkdfFns.filter (·.name != "hmac_hkdf_fi_exec") ++
  [ tls13EncodeHkdfLabelFn
  , tls13DeriveSecret256Fn
  , tls13DeriveKeyIv256Fn
  , tls13KeySched256EntryFn ]

/-- Closed QBE module for the RFC 8446 §7.1 SHA-256 TLS 1.3 key schedule. -/
def tls13KeySched256Mod : Module := ⟨tls13KeySched256Fns, [], [], []⟩

/-! ### Module 2: `tls13KeySched384Mod` (RFC 8446 §7.1 SHA-384 Key Schedule) -/

/-- `tls13_derive_secret_sha384(out_ws, secret48, label, label_len, thash, thash_len) -> rc`. -/
def tls13DeriveSecret384Fn : Fn :=
  ⟨"tls13_derive_secret_sha384", [i64, i64, i64, i64, i64, i64], [i64],
    tls13DeriveSecretBody true⟩

/-- `tls13_derive_key_iv_aes256(out_ws, traffic_secret48) -> rc`: writes `key32` at
`out_ws[0..32)` and `iv12` at `out_ws[32..44)`. -/
def tls13DeriveKeyIv384Fn : Fn :=
  ⟨"tls13_derive_key_iv_aes256", [i64, i64], [i64], tls13DeriveKeyIvBody true⟩

/-- `tls13_key_schedule_sha384(out_ws, ecdhe32, ch_sh48, ch_sf48) -> rc`: computes the full
RFC 8446 §7.1 `TLS_AES_256_GCM_SHA384` 1-RTT key schedule into `out_ws[0..520)`, zeroes
`out_ws[520..528)`, and wipes scratch `out_ws[528..3072)`. -/
def tls13KeySched384EntryFn : Fn :=
  tqbe $tls13_key_schedule_sha384(%out_ws:l, %ecdhe32:l, %ch_sh48:l, %ch_sf48:l) -> l {
    %zero48:l = add %out_ws, 528
    %empty_h:l = add %out_ws, 576
    %lbl_str:l = add %out_ws, 624
    %tmp:l = add %out_ws, 688
    call $sha384_memzero(%zero48, (48:l))
    %ok0:l = call $sha384_hash(%empty_h, %zero48, (0:l), %tmp)
    %ok1:l <- extractSlotK(⟨true⟩, %out_ws, %tmp, %zero48, %zero48, %ok0, ⟨0⟩, ⟨48⟩)
    %ok2:l <- deriveSecretSlotK(⟨true⟩, %out_ws, %tmp, %lbl_str, %out_ws, %empty_h, %ok1,
      ⟨48⟩, ⟨labelDerived⟩, ⟨48⟩)
    %d_early:l = add %out_ws, 48
    %ok3:l <- extractSlotK(⟨true⟩, %out_ws, %tmp, %d_early, %ecdhe32, %ok2, ⟨96⟩, ⟨32⟩)
    %hs_sec:l = add %out_ws, 96
    %ok4:l <- deriveSecretSlotK(⟨true⟩, %out_ws, %tmp, %lbl_str, %hs_sec, %ch_sh48, %ok3,
      ⟨144⟩, ⟨labelClientHsTraffic⟩, ⟨48⟩)
    %ok5:l <- deriveSecretSlotK(⟨true⟩, %out_ws, %tmp, %lbl_str, %hs_sec, %ch_sh48, %ok4,
      ⟨192⟩, ⟨labelServerHsTraffic⟩, ⟨48⟩)
    %ok6:l <- deriveSecretSlotK(⟨true⟩, %out_ws, %tmp, %lbl_str, %hs_sec, %empty_h, %ok5,
      ⟨240⟩, ⟨labelDerived⟩, ⟨48⟩)
    %d_hs:l = add %out_ws, 240
    %ok7:l <- extractSlotK(⟨true⟩, %out_ws, %tmp, %d_hs, %zero48, %ok6, ⟨288⟩, ⟨48⟩)
    %m_sec:l = add %out_ws, 288
    %ok8:l <- deriveSecretSlotK(⟨true⟩, %out_ws, %tmp, %lbl_str, %m_sec, %ch_sf48, %ok7,
      ⟨336⟩, ⟨labelClientAppTraffic⟩, ⟨48⟩)
    %ok9:l <- deriveSecretSlotK(⟨true⟩, %out_ws, %tmp, %lbl_str, %m_sec, %ch_sf48, %ok8,
      ⟨384⟩, ⟨labelServerAppTraffic⟩, ⟨48⟩)
    %ok10:l <- deriveKeyIvSlotK(⟨true⟩, %out_ws, %tmp, %ok9, ⟨432⟩, ⟨336⟩)
    %ok11:l <- deriveKeyIvSlotK(⟨true⟩, %out_ws, %tmp, %ok10, ⟨476⟩, ⟨384⟩)
    %pad_out:l = add %out_ws, 520
    call $sha384_memzero(%pad_out, (8:l))
    call $sha384_memzero(%zero48, (2544:l))
    ret %ok11
  }

/-- Callee-first topological function list for `tls13KeySched384Mod`. -/
def tls13KeySched384Fns : List Fn :=
  Sha384.sha384Fns.filter (·.name != "sha384_fi_exec") ++
  [ tls13EncodeHkdfLabelFn
  , tls13DeriveSecret384Fn
  , tls13DeriveKeyIv384Fn
  , tls13KeySched384EntryFn ]

/-- Closed QBE module for the RFC 8446 §7.1 SHA-384 TLS 1.3 key schedule. -/
def tls13KeySched384Mod : Module := ⟨tls13KeySched384Fns, [], [], []⟩

/-! ## 4. Shared Constant-Time Record-Layer Helpers (`RFC 8446 §5.2–§5.4`) -/

/-- `tls13_make_nonce(out12, iv12, seq_num)`: computes the RFC 8446 §5.3 per-record nonce
`iv12 XOR (0^4 || be64(seq_num))` into `out12[0..12)` (`0` branches). -/
def tls13MakeNonceFn : Fn :=
  tqbe $tls13_make_nonce(%out12:l, %iv12:l, %seq_num:l) -> () {
    %iv0:w = load %iv12
    store %iv0, %out12
    %iv4_p:l = add %iv12, 4
    %iv4:l = load %iv4_p
    %seq_be:l = bswap %seq_num
    %x:l = xor %iv4, %seq_be
    %out4_p:l = add %out12, 4
    store %x, %out4_p
    ret
  }

/-- `tls13_build_record_aad(out5, enc_len)`: writes the 5-byte `TLSCiphertext` header / AAD
`[0x17, 0x03, 0x03, (enc_len >> 8) & 0xff, enc_len & 0xff]`. -/
def tls13BuildRecordAadFn : Fn :=
  tqbe $tls13_build_record_aad(%out5:l, %enc_len:l) -> () {
    store (0x17:i8), %out5
    %p1:l = add %out5, 1
    store (0x03:i8), %p1
    %p2:l = add %out5, 2
    store (0x03:i8), %p2
    %hi:l = lshr %enc_len, 8
    %hi8:i8 = trunc %hi
    %lo8:i8 = trunc %enc_len
    %p3:l = add %out5, 3
    store %hi8, %p3
    %p4:l = add %out5, 4
    store %lo8, %p4
    ret
  }

/-- `tls13_unpad_inner_ct(buf, len, out_meta16) -> found`: constant-time reverse scan over
`buf[0..len)` without early exit or secret-dependent branching, matching `tls13UnpadScanCT`
bit-for-bit. Writes `content_len` (`u64`) to `out_meta16[0..8)`, `content_type` (`u8`) to
`out_meta16[8]`, zeroes `out_meta16[9..16)`, and returns `1` iff a non-zero byte was found. -/
def tls13UnpadInnerCtFn : Fn :=
  tqbe $tls13_unpad_inner_ct(%buf:l, %len:l, %out_meta16:l) -> l {
    %empty:b = ceql %len, 0
    jnz %empty, {
      store (0:l), %out_meta16
      %p8:l = add %out_meta16, 8
      store (0:l), %p8
      ret 0
    }, {
      loop @lp(%rem:l = %len, %found:l = 0, %pos:l = 0, %ct:i8 = 0)
          -> @done(%dfound:l, %dpos:l, %dct:i8) {
        %idx:l = sub %rem, 1
        %bp:l = add %buf, %idx
        %b:i8 = load %bp
        %is_nz:b = ne %b, 0
        %not_found:b = ceql %found, 0
        %take:b = and %is_nz, %not_found
        %npos:l = select %take, %idx, %pos
        %nct:i8 = select %take, %b, %ct
        %nfound:l = select %is_nz, 1, %found
        %more:b = cnel %idx, 0
        jnz %more, continue @lp(%idx, %nfound, %npos, %nct),
          break @done(%nfound, %npos, %nct)
      }
      store %dpos, %out_meta16
      %p8:l = add %out_meta16, 8
      store (0:l), %p8
      store %dct, %p8
      ret %dfound
    }
  }

/-! ## 5. Shared Record Seal/Open Combinators & Cipher-Suite Modules -/

/-- Copy `16` bytes (`isChaCha = false`) or `32` bytes (`isChaCha = true`) via `i64` ops. -/
def copyAeadKeyK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (isChaCha : Bool) (dst src : V i64) (k : Expr V L rs) : Expr V L rs :=
  let base : Expr V L rs := tqbe {
    %k0:l = load %src
    %s8:l = add %src, 8
    %k1:l = load %s8
    store %k0, %dst
    %d8:l = add %dst, 8
    store %k1, %d8
    ⟨k⟩
  }
  if isChaCha then
    tqbe {
      %s16:l = add %src, 16
      %s24:l = add %src, 24
      %k2:l = load %s16
      %k3:l = load %s24
      %d16:l = add %dst, 16
      %d24:l = add %dst, 24
      store %k2, %d16
      store %k3, %d24
      ⟨base⟩
    }
  else
    base

/-- Dispatch `$gcm_memzero` vs `$memzero_bytes`. -/
def callRecordMemzeroK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (isChaCha : Bool) (buf len : V i64) (k : Expr V L rs) : Expr V L rs :=
  if isChaCha then
    tqbe {
      call $memzero_bytes(%buf, %len)
      ⟨k⟩
    }
  else
    tqbe {
      call $gcm_memzero(%buf, %len)
      ⟨k⟩
    }

/-- Dispatch `$gcm_ct_mask_bytes` vs `$ct_mask_bytes`. -/
def callRecordCtMaskK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (isChaCha : Bool) (buf len : V i64) (keep : V .bool) (k : Expr V L rs) : Expr V L rs :=
  if isChaCha then
    tqbe {
      call $ct_mask_bytes(%buf, %len, %keep)
      ⟨k⟩
    }
  else
    tqbe {
      call $gcm_ct_mask_bytes(%buf, %len, %keep)
      ⟨k⟩
    }

/-- Dispatch `$aes128_gcm_seal` vs `$aead_chacha20_poly1305_seal`. -/
def callRecordAeadSealK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (isChaCha : Bool) (out_ws key_iv aad aad_len pt pt_len : V i64)
    (k : V i64 → Expr V L rs) : Expr V L rs :=
  if isChaCha then
    tqbe {
      %r:l = call $aead_chacha20_poly1305_seal(%out_ws, %key_iv, %aad, %aad_len, %pt, %pt_len)
      ⟨k r⟩
    }
  else
    tqbe {
      %r:l = call $aes128_gcm_seal(%out_ws, %key_iv, %aad, %aad_len, %pt, %pt_len)
      ⟨k r⟩
    }

/-- Dispatch `$aes128_gcm_open` vs `$aead_chacha20_poly1305_open`. -/
def callRecordAeadOpenK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (isChaCha : Bool) (out_ws key_iv aad aad_len ct_tag ct_tag_len : V i64)
    (k : V i64 → Expr V L rs) : Expr V L rs :=
  if isChaCha then
    tqbe {
      %r:l = call $aead_chacha20_poly1305_open(%out_ws, %key_iv, %aad, %aad_len,
        %ct_tag, %ct_tag_len)
      ⟨k r⟩
    }
  else
    tqbe {
      %r:l = call $aes128_gcm_open(%out_ws, %key_iv, %aad, %aad_len, %ct_tag, %ct_tag_len)
      ⟨k r⟩
    }

/-- Shared parameterized body for `tls13_record_seal_aes128` (`isChaCha = false`) and
`tls13_record_seal_chacha20` (`isChaCha = true`). -/
def tls13RecordSealBody (isChaCha : Bool) : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  let keyBytes : BitVec 64 := if isChaCha then 32#64 else 16#64
  let keyNonceBytes : BitVec 64 := if isChaCha then 44#64 else 28#64
  let aeadWorkBytes : BitVec 64 := if isChaCha then 72#64 else 928#64
  tqbe(%out_ws:l, %key_iv:l, %seq_num:l, %content:l, %content_len:l, %ctype_and_pad:l) -> l {
    %ctype:l = and %ctype_and_pad, 255
    %pad_zeros:l = lshr %ctype_and_pad, 8
    %nz_ct:b = cnel %ctype, 0
    check %nz_ct else { ret 0 }
    %ok_clen:b = culel %content_len, 65535
    check %ok_clen else { ret 0 }
    %ok_pad:b = culel %pad_zeros, 65535
    check %ok_pad else { ret 0 }
    %t1:l = add %content_len, 1
    %inner_len:l = add %t1, %pad_zeros
    %enc_len:l = add %inner_len, 16
    %ok_enc:b = culel %enc_len, 65535
    check %ok_enc else { ret 0 }
    call $tls13_build_record_aad(%out_ws, %enc_len)
    %out5:l = add %out_ws, 5
    %aux0:l = add %out5, %enc_len
    %aux:l = add %aux0, imm ⟨aeadWorkBytes⟩
    use copyAeadKeyK(⟨isChaCha⟩, %aux, %key_iv)
    %iv_in:l = add %key_iv, imm ⟨keyBytes⟩
    %nonce_out:l = add %aux, imm ⟨keyBytes⟩
    call $tls13_make_nonce(%nonce_out, %iv_in, %seq_num)
    %inner_pt:l = add %aux, imm ⟨keyNonceBytes⟩
    use copyBytesInlineK(%inner_pt, %content, %content_len)
    %ct_p:l = add %inner_pt, %content_len
    %ct8:i8 = trunc %ctype
    store %ct8, %ct_p
    %pad_p:l = add %ct_p, 1
    use callRecordMemzeroK(⟨isChaCha⟩, %pad_p, %pad_zeros)
    %five:l = copy 5
    %ok:l <- callRecordAeadSealK(⟨isChaCha⟩, %out5, %aux, %out_ws, %five, %inner_pt, %inner_len)
    %aux_len:l = add %inner_len, imm ⟨keyNonceBytes⟩
    use callRecordMemzeroK(⟨isChaCha⟩, %aux, %aux_len)
    ret %ok
  }

/-- Shared parameterized body for `tls13_record_open_aes128` (`isChaCha = false`) and
`tls13_record_open_chacha20` (`isChaCha = true`). -/
def tls13RecordOpenBody (isChaCha : Bool) : Func [i64, i64, i64, i64, i64] [i64] :=
  let keyBytes : BitVec 64 := if isChaCha then 32#64 else 16#64
  let aeadOpenWorkBytes : BitVec 64 := if isChaCha then 88#64 else 944#64
  let auxWipeBytes : BitVec 64 := if isChaCha then 52#64 else 36#64
  tqbe(%out_ws:l, %key_iv:l, %seq_num:l, %rec:l, %rec_len:l) -> l {
    %ok_min:b = cugel %rec_len, 21
    check %ok_min else { ret 0 }
    %ok_max:b = cultl %rec_len, 65541
    check %ok_max else { ret 0 }
    %enc_len:l = sub %rec_len, 5
    %inner_len:l = sub %enc_len, 16
    %out_pt:l = add %out_ws, 16
    %aux0:l = add %out_pt, %inner_len
    %aux:l = add %aux0, imm ⟨aeadOpenWorkBytes⟩
    call $tls13_build_record_aad(%aux, %enc_len)
    %r0:i8 = load %rec
    %a0:i8 = load %aux
    %d0:i8 = xor %r0, %a0
    %rp1:l = add %rec, 1
    %ap1:l = add %aux, 1
    %r1:i8 = load %rp1
    %a1:i8 = load %ap1
    %d1:i8 = xor %r1, %a1
    %rp2:l = add %rec, 2
    %ap2:l = add %aux, 2
    %r2:i8 = load %rp2
    %a2:i8 = load %ap2
    %d2:i8 = xor %r2, %a2
    %rp3:l = add %rec, 3
    %ap3:l = add %aux, 3
    %r3:i8 = load %rp3
    %a3:i8 = load %ap3
    %d3:i8 = xor %r3, %a3
    %rp4:l = add %rec, 4
    %ap4:l = add %aux, 4
    %r4:i8 = load %rp4
    %a4:i8 = load %ap4
    %d4:i8 = xor %r4, %a4
    %o01:i8 = or %d0, %d1
    %o23:i8 = or %d2, %d3
    %o03:i8 = or %o01, %o23
    %hdiff:i8 = or %o03, %d4
    %hdr_ok:b = eq %hdiff, 0
    %five:l = copy 5
    jnz %hdr_ok, {
      %aux_key:l = add %aux, 8
      use copyAeadKeyK(⟨isChaCha⟩, %aux_key, %key_iv)
      %iv_in:l = add %key_iv, imm ⟨keyBytes⟩
      %nonce_out:l = add %aux_key, imm ⟨keyBytes⟩
      call $tls13_make_nonce(%nonce_out, %iv_in, %seq_num)
      %ct_tag:l = add %rec, 5
      %aead_ok:l <- callRecordAeadOpenK(⟨isChaCha⟩, %out_pt, %aux_key, %rec, %five,
        %ct_tag, %enc_len)
      %unpad_ok:l = call $tls13_unpad_inner_ct(%out_pt, %inner_len, %out_ws)
      %ok:l = and %aead_ok, %unpad_ok
      %keep:b = ceql %ok, 1
      %tot_out:l = add 16, %inner_len
      use callRecordCtMaskK(⟨isChaCha⟩, %out_ws, %tot_out, %keep)
      %wipe_len:l = copy imm ⟨auxWipeBytes⟩
      use callRecordMemzeroK(⟨isChaCha⟩, %aux, %wipe_len)
      ret %ok
    }, {
      use callRecordMemzeroK(⟨isChaCha⟩, %aux, %five)
      ret 0
    }
  }

/-! ### Module 3: `tls13RecordAesMod` (`AES-128-GCM` Record Layer) -/

/-- `tls13_record_seal_aes128(out_ws, key_iv28, seq_num, content, content_len, ctype_and_pad)
-> rc`: seals a full `TLSCiphertext` record into `out_ws[0..5 + enc_len)`. -/
def tls13RecordSealAes128Fn : Fn :=
  ⟨"tls13_record_seal_aes128", [i64, i64, i64, i64, i64, i64], [i64],
    tls13RecordSealBody false⟩

/-- `tls13_record_open_aes128(out_ws, key_iv28, seq_num, rec, rec_len) -> rc`: opens and
constant-time unpads a `TLSCiphertext` record, writing `(content_len, content_type)` into
`out_ws[0..16)` and plaintext into `out_ws[16..16 + content_len)` (all zeroed on reject). -/
def tls13RecordOpenAes128Fn : Fn :=
  ⟨"tls13_record_open_aes128", [i64, i64, i64, i64, i64], [i64],
    tls13RecordOpenBody false⟩

/-- Callee-first topological function list for `tls13RecordAesMod`. -/
def tls13RecordAesFns : List Fn :=
  AesGcm.aesGcmFns ++
  [ tls13MakeNonceFn
  , tls13BuildRecordAadFn
  , tls13UnpadInnerCtFn
  , tls13RecordSealAes128Fn
  , tls13RecordOpenAes128Fn ]

/-- Closed QBE module for the RFC 8446 §5.2/§5.4 `AES-128-GCM` TLS 1.3 record layer. -/
def tls13RecordAesMod : Module := ⟨tls13RecordAesFns, [], [], []⟩

/-! ### Module 4: `tls13RecordChaChaMod` (`ChaCha20-Poly1305` Record Layer) -/

/-- `tls13_record_seal_chacha20(out_ws, key_iv44, seq_num, content, content_len, ctype_and_pad)
-> rc`: seals a full `TLSCiphertext` record into `out_ws[0..5 + enc_len)`. -/
def tls13RecordSealChaCha20Fn : Fn :=
  ⟨"tls13_record_seal_chacha20", [i64, i64, i64, i64, i64, i64], [i64],
    tls13RecordSealBody true⟩

/-- `tls13_record_open_chacha20(out_ws, key_iv44, seq_num, rec, rec_len) -> rc`: opens and
constant-time unpads a `TLSCiphertext` record, writing `(content_len, content_type)` into
`out_ws[0..16)` and plaintext into `out_ws[16..16 + content_len)` (all zeroed on reject). -/
def tls13RecordOpenChaCha20Fn : Fn :=
  ⟨"tls13_record_open_chacha20", [i64, i64, i64, i64, i64], [i64],
    tls13RecordOpenBody true⟩

/-- Callee-first topological function list for `tls13RecordChaChaMod`. -/
def tls13RecordChaChaFns : List Fn :=
  ChaChaPoly.chaChaPolyFns ++
  [ tls13MakeNonceFn
  , tls13BuildRecordAadFn
  , tls13UnpadInnerCtFn
  , tls13RecordSealChaCha20Fn
  , tls13RecordOpenChaCha20Fn ]

/-- Closed QBE module for the RFC 8446 §5.2/§5.4 `ChaCha20-Poly1305` TLS 1.3 record layer. -/
def tls13RecordChaChaMod : Module := ⟨tls13RecordChaChaFns, [], [], []⟩

end LeanQbe.T.Examples.Crypto.Tls13

end
