/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.Logic.SpecTable
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.HandshakeClient
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server

/-!
# M7 Link Adapter Specifications (`Spec.Ssl.Tls13M7Adapters`)

Pure `[P-Spec]` functional specifications (`0` theorems, `0` `meta import`, `0` `Proof*` imports)
for all `8` link adapters in `Src.Ssl.Tls13M7Adapters`:
1. `bsslEcdsaP256VerifyRawSpec`: bridges `WebPki` to `Ecdsa.bsslEcdsaVerifyP256FixedSpec`.
2. `bsslTls13FailEmitCapSpec`: capacity-guarded `fail_emit` (`out_cap >= 64`) / `fail_closed`.
3. `bsslTls13CloseNotifyCapSpec`: capacity-guarded `close_notify` (`out_cap >= 64`).
4. `bsslTls13AppSendRecordCapSpec`: capacity-guarded `app_send_record` (`pt_len <= 16384`,
   `out_cap >= pt_len + 22`).
5. `bsslTls13SendKeyUpdateCapSpec`: capacity-guarded `send_key_update` (`out_cap >= 64`).
6. `bsslTls13AppRecvRecordCapSpec`: capacity-guarded `app_recv_record` (`rec_len >= 5`,
   `out_cap >= rec_len`).
7. `bsslTls13ClientRecvRecordCapSpec`: capacity-guarded `client_recv_record` (`out_cap >= 512`,
   else `dst = 0`).
8. `bsslTls13ServerStepCapSpec`: capacity-guarded `server_step` (`out_cap >= 16384`, else
   `dst = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13M7Adapters

@[expose] public section

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.HandshakeClient
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server

/-- Monotonicity closure of any `Spec` (logically equivalent to `S` for every monotone spec). -/
def SpecMono {as bs : List Ty} (S : Spec as bs) : Spec as bs :=
  fun a m Q X =>
    ∃ (Q0 : Post bs) (X0 : XPost),
      (∀ r m', Q0 r m' → Q r m') ∧
      (∀ f cs ys m', X0 f cs ys m' → X f cs ys m') ∧
      S a m Q0 X0

/-- Spec 1: `bssl_ecdsa_p256_verify_raw(pub_sec1_65, digest32, sig_rs64)` delegates directly to
`bssl_ecdsa_verify_p256_fixed`. -/
def bsslEcdsaP256VerifyRawSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  bsslEcdsaVerifyP256FixedSpec ro

/-- Spec 2: `bssl_tls13_fail_emit_cap(hs, alert, out, out_len, out_cap, allow_plain)`:
zeroes `*out_len` if non-null; if `out_len = 0 ∨ out = 0 ∨ out_cap < 64`, delegates to
`bssl_tls13_fail_closed` and returns `-alert`; otherwise delegates to `bssl_tls13_fail_emit`. -/
def bsslTls13FailEmitCapSpec (ro : RoState) :
    Spec [i64, i32, i64, i64, i64, i8] [i32] :=
  fun (hsPtr, alert, outPtr, outLenPtr, outCap, allowPlain, ()) m Q X =>
    withZeroOutLen outLenPtr m fun m1 =>
      if outLenPtr = 0#64 ∨ outPtr = 0#64 ∨ outCap.ult 64#64 then
        bsslTls13FailClosedSpec ro (hsPtr, alert, ()) m1 (fun () m' => Q (-alert, ()) m') X
      else
        bsslTls13FailEmitSpec ro (hsPtr, alert, outPtr, outLenPtr, allowPlain, ()) m1 Q X

/-- Spec 3: `bssl_tls13_close_notify_cap(hs, out_rec, out_len, out_cap)`:
zeroes `*out_len` if non-null; rejects null `out_len`/`out_rec` or `out_cap < 64` with `-80`;
otherwise delegates to `bssl_tls13_close_notify`. -/
def bsslTls13CloseNotifyCapSpec (ro : RoState) :
    Spec [i64, i64, i64, i64] [i32] :=
  fun (hsPtr, outRecPtr, outLenPtr, outCap, ()) m Q X =>
    withZeroOutLen outLenPtr m fun m1 =>
      if outLenPtr = 0#64 ∨ outRecPtr = 0#64 ∨ outCap.ult 64#64 then
        Q (-80#32, ()) m1
      else
        bsslTls13CloseNotifySpec ro (hsPtr, outRecPtr, outLenPtr, ()) m1 Q X

/-- Spec 4: `bssl_tls13_app_send_record_cap(hs, pt, pt_len, out_rec, out_rec_len, out_cap)`:
zeroes `*out_rec_len` if non-null; rejects null `hs`/`out_rec_len`/`out_rec`, `pt_len > 16384`,
or `out_cap < pt_len + 22` with `-80`; otherwise delegates to `bssl_tls13_app_send_record`. -/
def bsslTls13AppSendRecordCapSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, ptPtr, ptLen, outRecPtr, outLenPtr, outCap, ()) m Q X =>
    withZeroOutLen outLenPtr m fun m1 =>
      if hsPtr = 0#64 ∨ outLenPtr = 0#64 ∨ outRecPtr = 0#64 ∨
         (16384#64 : BitVec 64).ult ptLen ∨ outCap.ult (ptLen + 22#64) then
        Q (-80#32, ()) m1
      else
        bsslTls13AppSendRecordSpec ro (hsPtr, ptPtr, ptLen, outRecPtr, outLenPtr, ()) m1 Q X

/-- Spec 5: `bssl_tls13_send_key_update_cap(hs, req_upd, out_rec, out_rec_len, out_cap)`:
zeroes `*out_rec_len` if non-null; rejects null `hs`/`out_rec_len`/`out_rec` or `out_cap < 64`
with `-80`; otherwise delegates to `bssl_tls13_send_key_update`. -/
def bsslTls13SendKeyUpdateCapSpec (ro : RoState) :
    Spec [i64, i8, i64, i64, i64] [i32] :=
  fun (hsPtr, reqUpd, outRecPtr, outLenPtr, outCap, ()) m Q X =>
    withZeroOutLen outLenPtr m fun m1 =>
      if hsPtr = 0#64 ∨ outLenPtr = 0#64 ∨ outRecPtr = 0#64 ∨ outCap.ult 64#64 then
        Q (-80#32, ()) m1
      else
        bsslTls13SendKeyUpdateSpec ro (hsPtr, reqUpd, outRecPtr, outLenPtr, ()) m1 Q X

/-- Spec 6: `bssl_tls13_app_recv_record_cap(hs, rec, rec_len, out_pt, out_len, out_cap)`:
zeroes `*out_len` if non-null; rejects null `hs`/`out_len`/`out_pt`, `rec_len < 5`, or
`out_cap < rec_len` with `-80`; otherwise delegates to `bssl_tls13_app_recv_record`. -/
def bsslTls13AppRecvRecordCapSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, recPtr, recLen, outPtPtr, outLenPtr, outCap, ()) m Q X =>
    withZeroOutLen outLenPtr m fun m1 =>
      if hsPtr = 0#64 ∨ outLenPtr = 0#64 ∨ outPtPtr = 0#64 ∨
         recLen.ult 5#64 ∨ outCap.ult recLen then
        Q (-80#32, ()) m1
      else
        bsslTls13AppRecvRecordSpec ro (hsPtr, recPtr, recLen, outPtPtr, outLenPtr, ()) m1 Q X

/-- Spec 7: `bssl_tls13_client_recv_record_cap(hs, rec, rec_len, out_rec, out_rec_len, out_cap)`:
zeroes `*out_rec_len` if non-null; rejects null `hs`/`out_rec_len` with `-80`; clamps `out_rec`
to `0#64` when `out_cap < 512`, then delegates to `bssl_tls13_client_recv_record`. -/
def bsslTls13ClientRecvRecordCapSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, recPtr, recLen, outRecPtr, outLenPtr, outCap, ()) m Q X =>
    withZeroOutLen outLenPtr m fun m1 =>
      if hsPtr = 0#64 ∨ outLenPtr = 0#64 then
        Q (-80#32, ()) m1
      else
        let dst := if outRecPtr ≠ 0#64 ∧ ¬ outCap.ult 512#64 then outRecPtr else 0#64
        bsslTls13ClientRecvRecordSpec ro (hsPtr, recPtr, recLen, dst, outLenPtr, ()) m1 Q X

/-- Spec 8: `bssl_tls13_server_step_cap(ctx, in, in_len, out, out_len, out_cap)`:
zeroes `*out_len` if non-null; rejects null `ctx`/`out_len` with `-80`; clamps `out` to `0#64`
when `out_cap < 16384`, then delegates to `bssl_tls13_server_step`. -/
def bsslTls13ServerStepCapSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (ctxPtr, inPtr, inLen, outPtr, outLenPtr, outCap, ()) m Q X =>
    withZeroOutLen outLenPtr m fun m1 =>
      if ctxPtr = 0#64 ∨ outLenPtr = 0#64 then
        Q (-80#32, ()) m1
      else
        let dst := if outPtr ≠ 0#64 ∧ ¬ outCap.ult 16384#64 then outPtr else 0#64
        bsslTls13ServerStepSpec ro (ctxPtr, inPtr, inLen, dst, outLenPtr, ()) m1 Q X

/-- Complete `8`-entry specification table matching `Src.Ssl.Tls13M7Adapters.bssl_m7_adapters_fns`
1-to-1. -/
def specs (ro : RoState) : List SpecEntry :=
  [ ⟨"bssl_ecdsa_p256_verify_raw", [i64, i64, i64], [i32],
      bsslEcdsaP256VerifyRawSpec ro, true⟩
  , ⟨"bssl_tls13_fail_emit_cap", [i64, i32, i64, i64, i64, i8], [i32],
      bsslTls13FailEmitCapSpec ro, true⟩
  , ⟨"bssl_tls13_close_notify_cap", [i64, i64, i64, i64], [i32],
      bsslTls13CloseNotifyCapSpec ro, true⟩
  , ⟨"bssl_tls13_app_send_record_cap", [i64, i64, i64, i64, i64, i64], [i32],
      bsslTls13AppSendRecordCapSpec ro, true⟩
  , ⟨"bssl_tls13_send_key_update_cap", [i64, i8, i64, i64, i64], [i32],
      bsslTls13SendKeyUpdateCapSpec ro, true⟩
  , ⟨"bssl_tls13_app_recv_record_cap", [i64, i64, i64, i64, i64, i64], [i32],
      bsslTls13AppRecvRecordCapSpec ro, true⟩
  , ⟨"bssl_tls13_client_recv_record_cap", [i64, i64, i64, i64, i64, i64], [i32],
      bsslTls13ClientRecvRecordCapSpec ro, true⟩
  , ⟨"bssl_tls13_server_step_cap", [i64, i64, i64, i64, i64, i64], [i32],
      bsslTls13ServerStepCapSpec ro, true⟩ ]

end

end LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13M7Adapters
