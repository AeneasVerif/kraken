/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Tls13.Program
meta import LeanQbe.T.Examples.Crypto.Tls13.Spec
meta import LeanQbe.T.Examples.Crypto.HmacHkdf.Spec
meta import LeanQbe.T.Examples.Crypto.Sha384.Spec
meta import LeanQbe.T.Examples.Crypto.AesGcm.Spec
meta import LeanQbe.T.Examples.Crypto.ChaChaPoly.Spec
meta import LeanQbe.T.Examples.Crypto.CbsCbb.Spec

/-!
# Verified Constant-Time TLS 1.3 `AES-256-GCM` Record Layer (`Tls13.Aes256Record`)

Completes full 3-suite TLS 1.3 cipher coverage alongside `tls13RecordAesMod` (`AES-128-GCM`)
and `tls13RecordChaChaMod` (`ChaCha20-Poly1305`) by providing the RFC 8446 §5.2/§5.4 record layer
over `AES-256-GCM` (`TLS_AES_256_GCM_SHA384`):

- `tls13RecordSealAes256Fn` (`"tls13_record_seal_aes256"`): seals `TLSCiphertext` using
  `key_iv44 = key32 || iv12`, `tls13_make_nonce`, `tls13_build_record_aad`, and `$aes256_gcm_seal`
  (`aes256GcmWorkBytes = 1184` B + `44` B aux + `inner_len` B inner plaintext scratch).
- `tls13RecordOpenAes256Fn` (`"tls13_record_open_aes256"`): verifies the 5-byte record header,
  decrypts via `$aes256_gcm_open` (`aes256GcmOpenWorkBytes = 1200` B + `64` B aux), runs
  branchless reverse-scan unpadding (`$tls13_unpad_inner_ct`), and branchlessly masks metadata and
  plaintext to zero via `$gcm_ct_mask_bytes` on authentication or unpadding failure.
- `tls13RecordAes256Mod`: closed, extern-free, exit-free, 100% DOIT-safe, callee-first topological
  QBE module reusing `AesGcm.aesGcmFns`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Tls13

@[expose] public section

open LeanQbe.T
open LeanQbe.T.Examples.Crypto

/-! ## 1. `AES-256-GCM` Record-Layer Workspace Constants -/

/-- Auxiliary `key32 || nonce12` scratch bytes for `tls13_record_seal_aes256`. -/
def tls13RecordSealAes256AuxBytes : Nat := 44

/-- Auxiliary scratch bytes (`[0..5)` AAD, `[8..52)` `key32 || nonce12`, `[52..64)` pad) for
`tls13_record_open_aes256`. -/
def tls13RecordOpenAes256AuxBytes : Nat := 64

/-- Fixed scratch overhead (beyond `5 + enc_len + inner_len`) for `tls13_record_seal_aes256`. -/
def tls13RecordAes256SealWorkBytes : Nat :=
  AesGcm.aes256GcmWorkBytes + tls13RecordSealAes256AuxBytes

/-- Fixed scratch overhead (beyond `16 + inner_len`) for `tls13_record_open_aes256`. -/
def tls13RecordAes256OpenWorkBytes : Nat :=
  AesGcm.aes256GcmOpenWorkBytes + tls13RecordOpenAes256AuxBytes

/-! ## 2. `tls13_record_seal_aes256` & `tls13_record_open_aes256` -/

/-- `tls13_record_seal_aes256(out_ws, key_iv44, seq_num, content, content_len, ctype_and_pad)
-> rc`: seals a full RFC 8446 `TLSCiphertext` record under `AES-256-GCM` into
`out_ws[0..5 + enc_len)` and wipes all temporary key/nonce/plaintext scratch. -/
def tls13RecordSealAes256Body : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  let workBytes64 : BitVec 64 := BitVec.ofNat 64 AesGcm.aes256GcmWorkBytes
  let auxBytes64 : BitVec 64 := BitVec.ofNat 64 tls13RecordSealAes256AuxBytes
  tqbe(%out_ws:l, %key_iv44:l, %seq_num:l, %content:l, %content_len:l, %ctype_and_pad:l) -> l {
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
    %aux:l = add %aux0, imm ⟨workBytes64⟩
    use copyAeadKeyK(⟨true⟩, %aux, %key_iv44)
    %iv_in:l = add %key_iv44, 32
    %nonce_out:l = add %aux, 32
    call $tls13_make_nonce(%nonce_out, %iv_in, %seq_num)
    %inner_pt:l = add %aux, imm ⟨auxBytes64⟩
    use copyBytesInlineK(%inner_pt, %content, %content_len)
    %ct_p:l = add %inner_pt, %content_len
    %ct8:i8 = trunc %ctype
    store %ct8, %ct_p
    %pad_p:l = add %ct_p, 1
    call $gcm_memzero(%pad_p, %pad_zeros)
    %ok:l = call $aes256_gcm_seal(%out5, %aux, %out_ws, (5:l), %inner_pt, %inner_len)
    %aux_len:l = add %inner_len, imm ⟨auxBytes64⟩
    call $gcm_memzero(%aux, %aux_len)
    ret %ok
  }

/-- Named `Fn` for `tls13_record_seal_aes256`. -/
def tls13RecordSealAes256Fn : Fn :=
  ⟨"tls13_record_seal_aes256", [i64, i64, i64, i64, i64, i64], [i64],
    tls13RecordSealAes256Body⟩

/-- `tls13_record_open_aes256(out_ws, key_iv44, seq_num, rec, rec_len) -> rc`: opens and
constant-time unpads an `AES-256-GCM` `TLSCiphertext` record, writing `(content_len, content_type)`
into `out_ws[0..16)` and plaintext into `out_ws[16..16 + content_len)` (all zeroed on reject). -/
def tls13RecordOpenAes256Body : Func [i64, i64, i64, i64, i64] [i64] :=
  let openWork64 : BitVec 64 := BitVec.ofNat 64 AesGcm.aes256GcmOpenWorkBytes
  tqbe(%out_ws:l, %key_iv44:l, %seq_num:l, %rec:l, %rec_len:l) -> l {
    %ok_min:b = cugel %rec_len, 21
    check %ok_min else { ret 0 }
    %ok_max:b = cultl %rec_len, 65541
    check %ok_max else { ret 0 }
    %enc_len:l = sub %rec_len, 5
    %inner_len:l = sub %enc_len, 16
    %out_pt:l = add %out_ws, 16
    %aux0:l = add %out_pt, %inner_len
    %aux:l = add %aux0, imm ⟨openWork64⟩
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
    jnz %hdr_ok, {
      %aux_key:l = add %aux, 8
      use copyAeadKeyK(⟨true⟩, %aux_key, %key_iv44)
      %iv_in:l = add %key_iv44, 32
      %nonce_out:l = add %aux_key, 32
      call $tls13_make_nonce(%nonce_out, %iv_in, %seq_num)
      %ct_tag:l = add %rec, 5
      %aead_ok:l = call $aes256_gcm_open(%out_pt, %aux_key, %rec, (5:l), %ct_tag, %enc_len)
      %unpad_ok:l = call $tls13_unpad_inner_ct(%out_pt, %inner_len, %out_ws)
      %ok:l = and %aead_ok, %unpad_ok
      %keep:b = ceql %ok, 1
      %tot_out:l = add 16, %inner_len
      call $gcm_ct_mask_bytes(%out_ws, %tot_out, %keep)
      call $gcm_memzero(%aux, (52:l))
      ret %ok
    }, {
      call $gcm_memzero(%aux, (5:l))
      ret 0
    }
  }

/-- Named `Fn` for `tls13_record_open_aes256`. -/
def tls13RecordOpenAes256Fn : Fn :=
  ⟨"tls13_record_open_aes256", [i64, i64, i64, i64, i64], [i64],
    tls13RecordOpenAes256Body⟩

/-! ## 3. Complete Topological `Module` Bundle (`tls13RecordAes256Mod`) -/

/-- Callee-first topological function list for `tls13RecordAes256Mod`. -/
def tls13RecordAes256Fns : List Fn :=
  AesGcm.aesGcmFns ++
  [ tls13MakeNonceFn
  , tls13BuildRecordAadFn
  , tls13UnpadInnerCtFn
  , tls13RecordSealAes256Fn
  , tls13RecordOpenAes256Fn ]

/-- Closed QBE module for the RFC 8446 §5.2/§5.4 `AES-256-GCM` TLS 1.3 record layer. -/
def tls13RecordAes256Mod : Module := ⟨tls13RecordAes256Fns, [], [], []⟩

/-! ## 4. `TLS_AES_256_GCM_SHA384` Record Vector (`seq = 2`, `padZeros = 2`) -/

/-- Expected `TLS_AES_256_GCM_SHA384` `TLSCiphertext` for `tls13Sha384ExpectedClientAppKeys`,
`seq = 2`, plaintext `"TLS 1.3 AES-256-GCM-SHA384"`, `ctype = 0x17`, `padZeros = 2`. -/
def tls13Aes256Rec2Expected : List UInt8 :=
  HmacHkdf.hexToBytes
    ("170303002d" ++
     "4a7402688fb74147387210e8b91b2ea17a8fe78fb723796c513c739a6489f551" ++
     "74cf01f5141242f272962fc115")

end

#guard tls13RecordNonce tls13Sha384ExpectedClientAppKeys.iv 2 ==
  HmacHkdf.hexToBytes "c189ff75f2ec362a04867c3e"
#guard tls13RecordSeal .aes256GcmSha384 tls13Sha384ExpectedClientAppKeys 2
  (CbsCbb.asciiBytes "TLS 1.3 AES-256-GCM-SHA384") 0x17 2 == tls13Aes256Rec2Expected
#guard tls13RecordOpen .aes256GcmSha384 tls13Sha384ExpectedClientAppKeys 2
  tls13Aes256Rec2Expected == some (CbsCbb.asciiBytes "TLS 1.3 AES-256-GCM-SHA384", 0x17)
#guard tls13RecordOpen .aes256GcmSha384 tls13Sha384ExpectedClientAppKeys 2
  (tamperRecordTag tls13Aes256Rec2Expected 15 0x01) == none

end LeanQbe.T.Examples.Crypto.Tls13
