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
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Src.Header
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b

/-!
# Canonical Specifications for BoringSSL Filter `BIO_f_ssl` (`Spec.Ssl.BioSsl`)

Pure `[P-Spec]` specification module (`0` theorems, `0` `meta import`, `0` `Proof*` imports) for all
`7` C++0 functions in `Src/Ssl/BioSsl.lean` (upstream `ssl/bio_ssl.cc`):
- `bioSslCreateSpec` (`bio_ssl_create`)
- `bioSslCallbackCtrlSpec` (`bio_ssl_callback_ctrl`)
- `bioSslDestroySpec` (`bio_ssl_destroy`)
- `bioSslBreadSpec` (`bio_ssl_bread`)
- `bioSslBwriteSpec` (`bio_ssl_bwrite`)
- `bioSslCtrlSpec` (`bio_ssl_ctrl`)
- `bsslBioFSslSpec` (`bssl_bio_f_ssl`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Ssl.BioSsl

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b

/-! ## 1. Pure Retry-Flag Mapping Helpers (`ssl/bio_ssl.cc:24-96`) -/

/-- Updated `(flags, retry_reason)` on a `BIO_f_ssl` after `SSL_read` + `SSL_get_error = err`. -/
def bioSslReadRetryUpdate (flags : BitVec 32) (rr : BitVec 32) (err : BitVec 32) :
    BitVec 32 × BitVec 32 :=
  if err = 2#32 then (flags ||| 0x09#32, rr)
  else if err = 3#32 then (flags ||| 0x0a#32, rr)
  else if err = 8#32 then (flags ||| 0x0c#32, 3#32)
  else if err = 7#32 then (flags ||| 0x0c#32, 2#32)
  else (flags, rr)

/-- Updated `(flags, retry_reason)` on a `BIO_f_ssl` after `SSL_write` + `SSL_get_error = err`. -/
def bioSslWriteRetryUpdate (flags : BitVec 32) (rr : BitVec 32) (err : BitVec 32) :
    BitVec 32 × BitVec 32 :=
  if err = 3#32 then (flags ||| 0x0a#32, rr)
  else if err = 2#32 then (flags ||| 0x09#32, rr)
  else if err = 7#32 then (flags ||| 0x0c#32, 2#32)
  else (flags, rr)

/-! ## 2. Canonical `BIO_f_ssl` Specifications (`7` functions) -/

/-- Specification of `bio_ssl_create(b)` (`ssl/bio_ssl.cc:154`): returns `1#32` without touching
memory. -/
def bioSslCreateSpec : Spec [i64] [i32] :=
  fun (_, ()) m Q _ => Q (1#32, ()) m

/-- Specification of `bio_ssl_callback_ctrl(b, cmd, fp)` (`ssl/bio_ssl.cc:171-184`): returns `0#64`
without touching memory. -/
def bioSslCallbackCtrlSpec : Spec [i64, i32, i64] [i64] :=
  fun (_, _, _, ()) m Q _ => Q (0#64, ()) m

/-- Specification of `bio_ssl_destroy(b)` (`ssl/bio_ssl.cc:156-169`):
returns `1#32` immediately on `b = 0#64` or `bio.ptr = 0#64`; otherwise calls `bssl_ssl_shutdown`
via `shutdownSpec`, clears `bio.ptr := 0#64`, and returns `1#32`. -/
def bioSslDestroySpec (shutdownSpec : Spec [i64] [i32]) : Spec [i64] [i32] :=
  fun (b, ()) m Q _ =>
    if b = 0#64 then
      Q (1#32, ()) m
    else
      ∃ (bio : BSSL_BIO) (R : Mem 64 → Prop),
        (Eq (bio.At b) ⋆ R) m ∧
        if bio.ptr = 0#64 then
          Q (1#32, ()) m
        else
          shutdownSpec (bio.ptr, ()) m
            (fun _ m1 =>
              ∃ (bio1 : BSSL_BIO) (R1 : Mem 64 → Prop),
                (Eq (bio1.At b) ⋆ R1) m1 ∧
                ∀ m2, (Eq (({ bio1 with ptr := 0#64 }).At b) ⋆ R1) m2 → Q (1#32, ()) m2)
            (fun _ _ _ _ => False)

/-- Specification of `bio_ssl_bread(b, out, outl)` (`ssl/bio_ssl.cc:24-62`):
returns `0#32` on `b = 0#64` or `bio.ptr = 0#64`; otherwise clears retry flags, delegates to
`readSpec` and `getErrSpec`, updates `bio.flags` and `bio.retry_reason` via
`bioSslReadRetryUpdate`, and returns `ret`. -/
def bioSslBreadSpec (readSpec : Spec [i64, i64, i32] [i32])
    (getErrSpec : Spec [i64, i32] [i32]) : Spec [i64, i64, i32] [i32] :=
  fun (b, outPtr, outl, ()) m Q _ =>
    if b = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (bio : BSSL_BIO) (R : Mem 64 → Prop),
        (Eq (bio.At b) ⋆ R) m ∧
        if bio.ptr = 0#64 then
          Q (0#32, ()) m
        else
          let bioClr := { bio with flags := bio.flags &&& ~~~0x0f#32 }
          ∀ m0, (Eq (bioClr.At b) ⋆ R) m0 →
            readSpec (bio.ptr, outPtr, outl, ()) m0
              (fun (ret, ()) m1 =>
                getErrSpec (bio.ptr, ret, ()) m1
                  (fun (err, ()) m2 =>
                    ∃ (bio2 : BSSL_BIO) (R2 : Mem 64 → Prop),
                      (Eq (bio2.At b) ⋆ R2) m2 ∧
                      let (fl', rr') := bioSslReadRetryUpdate bio2.flags bio2.retry_reason err
                      let bio' := { bio2 with flags := fl', retry_reason := rr' }
                      ∀ m3, (Eq (bio'.At b) ⋆ R2) m3 → Q (ret, ()) m3)
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False)

/-- Specification of `bio_ssl_bwrite(b, in, inl)` (`ssl/bio_ssl.cc:64-96`):
returns `0#32` on `b = 0#64` or `bio.ptr = 0#64`; otherwise clears retry flags, delegates to
`writeSpec` and `getErrSpec`, updates `bio.flags` and `bio.retry_reason` via
`bioSslWriteRetryUpdate`, and returns `ret`. -/
def bioSslBwriteSpec (writeSpec : Spec [i64, i64, i32] [i32])
    (getErrSpec : Spec [i64, i32] [i32]) : Spec [i64, i64, i32] [i32] :=
  fun (b, inPtr, inl, ()) m Q _ =>
    if b = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (bio : BSSL_BIO) (R : Mem 64 → Prop),
        (Eq (bio.At b) ⋆ R) m ∧
        if bio.ptr = 0#64 then
          Q (0#32, ()) m
        else
          let bioClr := { bio with flags := bio.flags &&& ~~~0x0f#32 }
          ∀ m0, (Eq (bioClr.At b) ⋆ R) m0 →
            writeSpec (bio.ptr, inPtr, inl, ()) m0
              (fun (ret, ()) m1 =>
                getErrSpec (bio.ptr, ret, ()) m1
                  (fun (err, ()) m2 =>
                    ∃ (bio2 : BSSL_BIO) (R2 : Mem 64 → Prop),
                      (Eq (bio2.At b) ⋆ R2) m2 ∧
                      let (fl', rr') := bioSslWriteRetryUpdate bio2.flags bio2.retry_reason err
                      let bio' := { bio2 with flags := fl', retry_reason := rr' }
                      ∀ m3, (Eq (bio'.At b) ⋆ R2) m3 → Q (ret, ()) m3)
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False)

/-- Specification of `bio_ssl_ctrl(b, cmd, num, ptr)` (`ssl/bio_ssl.cc:98-152`):
covers `b = 0#64`, `BIO_C_SET_SSL (109)`, `GET_CLOSE (8)`, `SET_CLOSE (9)`, `PENDING (10)`,
and unknown commands (`0#64`). -/
def bioSslCtrlCoreSpec (pendingSpec : Spec [i64] [i32]) : Spec [i64, i32, i64, i64] [i64] :=
  fun (b, cmd, num, ptr, ()) m Q _ =>
    if b = 0#64 then
      Q (0#64, ()) m
    else
      ∃ (bio : BSSL_BIO) (R : Mem 64 → Prop),
        (Eq (bio.At b) ⋆ R) m ∧
        if bio.ptr = 0#64 ∧ cmd ≠ 109#32 then
          Q (0#64, ()) m
        else if cmd = 109#32 then
          if bio.ptr ≠ 0#64 then
            Q (0#64, ()) m
          else
            let bio' := { bio with shutdown := BitVec.setWidth 32 num, ptr := ptr, init := 1#32 }
            ∀ m', (Eq (bio'.At b) ⋆ R) m' → Q (1#64, ()) m'
        else if cmd = 8#32 then
          Q (BitVec.signExtend 64 bio.shutdown, ()) m
        else if cmd = 9#32 then
          let bio' := { bio with shutdown := BitVec.setWidth 32 num }
          ∀ m', (Eq (bio'.At b) ⋆ R) m' → Q (1#64, ()) m'
        else if cmd = 10#32 then
          pendingSpec (bio.ptr, ()) m
            (fun (p, ()) m1 => Q (BitVec.signExtend 64 p, ()) m1)
            (fun _ _ _ _ => False)
        else if cmd ≠ 13#32 ∧ cmd ≠ 11#32 then
          Q (0#64, ()) m
        else
          False

/-- Specification of `bssl_bio_f_ssl()` (`ssl/bio_ssl.cc:192`): returns `.data.rel.ro` address
of `k_bio_ssl_method`. -/
def bsslBioFSslSpec (ro : RoState) : Spec [] [i64] :=
  roSymGetterSpec ro "k_bio_ssl_method__ro_bytes"

end

end LeanQbe.T.Examples.BoringSsl.Spec.Ssl.BioSsl
