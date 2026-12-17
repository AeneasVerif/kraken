/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.Logic.SpecTable
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.Rfc8446Record
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Src.Header

/-!
# M7-B Zero-Stack-Bloat TLS 1.3 Record Layer Specifications (`Spec.Ssl.TlsRecordM7b`)

Pure `[P-Spec]` functional specifications (`0` theorems, `0` `meta import`, `0` `Proof*` imports)
for the `2` zero-16KB-stack C++0 functions in `Src.Ssl.TlsRecordM7b`:

1. `bsslTlsSealRecordM7bSpec`:
   - Enforces null pointer guards (`actx`, `out_rec`, `out_len_cap`, `pt` when `pt_len > 0`),
     sequence wrap, zero content type, null `aead`, RFC 8446 inner-plaintext overflow (`-22`),
     explicit `*out_len_cap >= total_len` (`-80`), and `recBuffersAlias` (`-80`);
   - On valid inputs, deterministically returns `1#64` (zero spurious `-80` branch!) emitting
     exact `Spec.Rfc8446.TLSCiphertext.seal` (`Spec.tlsRecordSealBssl`) wire bytes via exact
     in-place AEAD staging in `out_rec + 5`.
2. `bsslTlsOpenRecordM7bSpec`:
   - Enforces header decode (`-50`), version (`-70`), record overflow (`-22`), null/wrap (`-80`),
     short ciphertext (`-20`), explicit `*out_len_cap >= inner_len` (`-80`), and partial-overlap
     rejection (`-80`) while supporting BOTH disjoint `out_pt` (Case 3, RAM or `.rodata` `rec`)
     AND exact in-place `out_pt == rec + 5` (Case 4);
   - Refines exact `bsslOpenOutcome` (`Spec.Rfc8446.TLSCiphertext.{open,openWire}`), scrubbing
     `out_pt[0..inner_len)` on every error and `out_pt[content.length..inner_len)` on success!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecordM7b

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Rfc8446
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Src

/-! ## 1. Stack-Free `bssl_tls_seal_record_m7b` Specification -/

/-- Deterministic specification of `bssl_tls_seal_record_m7b(actx, ctype_and_pad, pt, pt_len,
out_rec, out_len_cap)` (`ssl/tls_record.cc:411-444`, zero `inner_buf[16385]` stack array):
- Enforces null guards (`actx`, `out_rec`, `out_len_cap`, `pt` when `pt_len > 0`) first (`-80#64`),
  then loads `outCap = *out_len_cap`;
- Enforces `seq == 2^64 - 1 ∨ ctype == 0 ∨ aead == nullptr` (`-80#64`), inner plaintext overflow
  (`-22#64`), explicit capacity `totalLen ≤ outCap` (`-80#64`), and `recBuffersAlias` (`-80#64`);
- On valid `SslAeadCtxInv ro actx c keys seq` inputs: stages `TLSInnerPlaintext` directly in
  `out_rec + 5`, seals exact in-place (Case 4), deterministically returns `1#64` with exact
  `Spec.tlsRecordSealBssl` (= `TLSCiphertext.seal`) wire bytes, `actx.seq + 1#64`, and
  `*out_len_cap = totalLen`. -/
def bsslTlsSealRecordM7bSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (actxPtr, ctypeAndPad, ptPtr, ptLen, outRecPtr, outCapPtr, ()) m Q _ =>
    let ctype : BitVec 8 := BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64)
    let padZeros : BitVec 64 := ctypeAndPad >>> 8
    if actxPtr = 0#64 ∨ outRecPtr = 0#64 ∨ outCapPtr = 0#64 ∨
       (ptPtr = 0#64 ∧ ptLen ≠ 0#64) then
      Q (-80#64, ()) m
    else
      ∃ (actx : SSL_AEAD_CTX) (outCap : BitVec 64) (R0 : Mem 64 → Prop),
        (Eq (actx.At actxPtr) ⋆ cell64 outCapPtr outCap ⋆ R0) m ∧
        if actx.seq = 0xffffffffffffffff#64 ∨ ctype = 0#8 ∨ actx.ctx.aead = 0#64 then
          Q (-80#64, ()) m
        else if 16384 < ptLen.toNat ∨ 16384 - ptLen.toNat < padZeros.toNat then
          Q (-22#64, ()) m
        else
          let innerLen := ptLen.toNat + 1 + padZeros.toNat
          let totalLen := 5 + innerLen + 16
          if outCap.toNat < totalLen then
            Q (-80#64, ()) m
          else if recBuffersAlias ptPtr ptLen outRecPtr (BitVec.ofNat 64 totalLen) then
            Q (-80#64, ()) m
          else
            ∃ (c : Tls13Cipher) (keys : Tls13TrafficKeys) (ptBs : List UInt8)
              (R : Mem 64 → Prop),
              SslAeadCtxInv ro actx c keys (UInt64.ofBitVec actx.seq) ∧
              m.inter ro.mem = ∅ ∧ EvpAeadVtableRo ro actx.ctx.aead ∧
              ptBs.length = ptLen.toNat ∧
              (Eq (actx.At actxPtr) ⋆ region outRecPtr totalLen ⋆
                cell64 outCapPtr outCap ⋆ R) m ∧
              FrameBytesReadable ro m R ptPtr ptBs ∧
              match tlsRecordSealBssl c keys (UInt64.ofBitVec actx.seq) ptBs
                  (UInt8.ofBitVec ctype) padZeros.toNat with
              | .error _ => False
              | .ok sealedRec =>
                ∀ m',
                  (Eq ((actx.set_seq (actx.seq + 1#64)).At actxPtr) ⋆
                    Eq (sealedRec.At outRecPtr) ⋆
                    cell64 outCapPtr (BitVec.ofNat 64 totalLen) ⋆ R) m' →
                  Q (1#64, ()) m'

/-! ## 2. Stack-Free `bssl_tls_open_record_m7b` Specification (Disjoint & In-Place) -/

/-- Complete functional specification of `bssl_tls_open_record_m7b(actx, rec, rec_len, out_pt,
out_len_cap, out_type)` (`ssl/tls_record.cc:115-260`, zero `inner_buf[16688]` stack array):
- Enforces header framing (`-50`), version `0x0303` (`-70`), max encrypted length `16704` (`-22`),
  null pointers / null `aead` / sequence wrap (`-80`), `wire_len ≥ 16` (`-20`), explicit capacity
  `*out_len_cap ≥ inner_len` (`-80`), and partial-overlap rejection (`-80`);
- Supports BOTH:
  - **Disjoint mode (`out_pt ≠ rec + 5`):** decrypts directly into caller `region outPtPtr
    innerLen` (preserving `recBs` at `recPtr`), scrubbing `outPtPtr[0..innerLen)` to zeroes on
    any `.err alert` and scrubbing `outPtPtr[content.length..innerLen)` on `.ok content ctype`;
  - **Exact in-place mode (`out_pt = rec + 5`):** copies 5-byte `hdr` to stack, decrypts exact
    in-place over `rec + 5` (preserving 5-byte header at `rec` and 16-byte tag at `rec + 5 +
    innerLen`), scrubbing `outPtPtr[0..innerLen)` on any `.err alert` and scrubbing
    `outPtPtr[content.length..innerLen)` on `.ok content ctype`! -/
def bsslTlsOpenRecordM7bSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (actxPtr, recPtr, recLen, outPtPtr, outCapPtr, outTypePtr, ()) m Q _ =>
    if recLen.toNat < 5 ∨ recPtr = 0#64 then
      Q (-50#64, ()) m
    else
      ∃ (recBs : List UInt8),
        recBs.length = recLen.toNat ∧ BytesReadable ro m recPtr recBs ∧
        match recBs with
        | b0 :: b1 :: b2 :: b3 :: b4 :: rest =>
          let wireLen : Nat := b3.toNat * 256 + b4.toNat
          if 5 + wireLen ≠ recLen.toNat then Q (-50#64, ()) m
          else if b1 ≠ 0x03 ∨ b2 ≠ 0x03 then Q (-70#64, ()) m
          else if wireLen > bsslMaxEncryptedLen then Q (-22#64, ()) m
          else if actxPtr = 0#64 ∨ outPtPtr = 0#64 ∨
                  outCapPtr = 0#64 ∨ outTypePtr = 0#64 then
            Q (-80#64, ()) m
          else
            ∃ (actx : SSL_AEAD_CTX) (R_actx : Mem 64 → Prop),
              (Eq (actx.At actxPtr) ⋆ R_actx) m ∧
              if actx.ctx.aead = 0#64 ∨ actx.seq + 1#64 = 0#64 then Q (-80#64, ()) m
              else if wireLen < 16 then Q (-20#64, ()) m
              else
                let innerLen := wireLen - 16
                ∃ (outCap : BitVec 64) (R_cap : Mem 64 → Prop),
                  (Eq (actx.At actxPtr) ⋆ cell64 outCapPtr outCap ⋆ R_cap) m ∧
                  if outCap.toNat < innerLen then Q (-80#64, ()) m
                  else if outPtPtr ≠ recPtr + 5#64 ∧
                          recBuffersAlias recPtr recLen outPtPtr (BitVec.ofNat 64 innerLen) then
                    Q (-80#64, ()) m
                  else
                    ∃ (c : Tls13Cipher) (keys : Tls13TrafficKeys) (R : Mem 64 → Prop),
                      SslAeadCtxInv ro actx c keys (UInt64.ofBitVec actx.seq) ∧
                      m.inter ro.mem = ∅ ∧ EvpAeadVtableRo ro actx.ctx.aead ∧
                      -- Case A: disjoint output buffer (`outPtPtr ≠ recPtr + 5#64`)
                      ((outPtPtr ≠ recPtr + 5#64 ∧
                        (Eq (actx.At actxPtr) ⋆
                          Eq ((b0 :: b1 :: b2 :: b3 :: b4 :: rest).At recPtr) ⋆
                          region outPtPtr innerLen ⋆
                          cell64 outCapPtr outCap ⋆ region outTypePtr 1 ⋆ R) m ∧
                        match bsslOpenOutcome c keys (UInt64.ofBitVec actx.seq)
                            (b0 :: b1 :: b2 :: b3 :: b4 :: rest) with
                        | .err alert =>
                          ∀ m',
                            (Eq (actx.At actxPtr) ⋆
                              Eq ((b0 :: b1 :: b2 :: b3 :: b4 :: rest).At recPtr) ⋆
                              Eq ((List.replicate innerLen 0).At outPtPtr) ⋆
                              cell64 outCapPtr outCap ⋆ region outTypePtr 1 ⋆ R) m' →
                            Q (-BitVec.setWidth 64 (BitVec.ofNat 32 alert.toNat), ()) m'
                        | .ok content ctype =>
                          ∀ m',
                            (Eq ((actx.set_seq (actx.seq + 1#64)).At actxPtr) ⋆
                              Eq ((b0 :: b1 :: b2 :: b3 :: b4 :: rest).At recPtr) ⋆
                              Eq ((content ++ List.replicate (innerLen - content.length) 0).At
                                outPtPtr) ⋆
                              cell64 outCapPtr (BitVec.ofNat 64 content.length) ⋆
                              cell (t := i8) outTypePtr ctype.toBitVec ⋆ R) m' →
                            Q (1#64, ()) m') ∨
                      -- Case B: exact in-place decryption (`outPtPtr = recPtr + 5#64`)
                       (outPtPtr = recPtr + 5#64 ∧
                        (Eq (actx.At actxPtr) ⋆
                          Eq ((b0 :: b1 :: b2 :: b3 :: b4 :: rest).At recPtr) ⋆
                          cell64 outCapPtr outCap ⋆ region outTypePtr 1 ⋆ R) m ∧
                        match bsslOpenOutcome c keys (UInt64.ofBitVec actx.seq)
                            (b0 :: b1 :: b2 :: b3 :: b4 :: rest) with
                        | .err alert =>
                          ∀ m',
                            (Eq (actx.At actxPtr) ⋆
                              Eq (([b0, b1, b2, b3, b4] ++ List.replicate innerLen 0 ++
                                rest.drop innerLen).At recPtr) ⋆
                              cell64 outCapPtr outCap ⋆ region outTypePtr 1 ⋆ R) m' →
                            Q (-BitVec.setWidth 64 (BitVec.ofNat 32 alert.toNat), ()) m'
                        | .ok content ctype =>
                          ∀ m',
                            (Eq ((actx.set_seq (actx.seq + 1#64)).At actxPtr) ⋆
                              Eq (([b0, b1, b2, b3, b4] ++ content ++
                                List.replicate (innerLen - content.length) 0 ++
                                rest.drop innerLen).At recPtr) ⋆
                              cell64 outCapPtr (BitVec.ofNat 64 content.length) ⋆
                              cell (t := i8) outTypePtr ctype.toBitVec ⋆ R) m' →
                            Q (1#64, ()) m'))
        | _ => False

/-! ## 3. Canonical `SpecEntry` Table (`Src/Ssl/TlsRecordM7b.lean` 1-to-1) -/

/-- Canonical `SpecEntry` table matching both zero-stack record functions in
`Src.Ssl.TlsRecordM7b` 1-to-1. -/
def specs (ro : RoState) : List SpecEntry :=
  [ ⟨"bssl_tls_seal_record_m7b", [i64, i64, i64, i64, i64, i64], [i64],
      bsslTlsSealRecordM7bSpec ro, true⟩
  , ⟨"bssl_tls_open_record_m7b", [i64, i64, i64, i64, i64, i64], [i64],
      bsslTlsOpenRecordM7bSpec ro, true⟩ ]

end

end LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecordM7b
