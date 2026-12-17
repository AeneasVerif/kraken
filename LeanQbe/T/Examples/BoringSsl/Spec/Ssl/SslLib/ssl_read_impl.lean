/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Src.Header
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b

/-!
# Specification of `ssl_read_impl` (`Spec.Ssl.SslLib.ssl_read_impl`)

Pure `[P-Spec]` specification module (`0` theorems, `0` `meta import`, `0` `Proof*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib

@[expose] public section

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b

/-- Post-handshake/auto-handshake step obligation inside `ssl_read_impl`'s loop after
`bssl_ssl_in_init` / `bssl_ssl_do_handshake` completes. -/
def sslReadImplPostHs (ro : RoState)
    (flushSpec : Spec [i64] [i32])
    (readNextSpec : Spec [i64, i8, i64] [i32])
    (appRecvSpec : Spec [i64, i64, i64, i64, i64, i64] [i32])
    (consumeSpec : Spec [i64, i64] [])
    (sslPtr : BitVec 64) (Q : Post [i32]) (nextLoop : Mem 64 → Prop) (m2 : Mem 64) : Prop :=
  ∃ (ssl2 : BSSL_SSL) (R2 : Mem 64 → Prop),
    (Eq (ssl2.At sslPtr) ⋆ R2) m2 ∧
    if ssl2.read_shutdown = 1#8 then
      ∀ m3, (Eq (({ ssl2 with rwstate := 6#32 }).At sslPtr) ⋆ R2) m3 → Q (0#32, ()) m3
    else if ssl2.read_shutdown = 2#8 ∨ ssl2.srv.hs.dead ≠ 0#8 then
      let ec := if ssl2.err_code = 0#32 then 80#32 else ssl2.err_code
      ∀ m3, (Eq (({ ssl2 with err_code := ec }).At sslPtr) ⋆ R2) m3 → Q (-1#32, ()) m3
    else
      ∀ (rlenPtr : BitVec 64) (m3 : Mem 64),
        (cell64 rlenPtr 0#64 ⋆ Eq (ssl2.At sslPtr) ⋆ R2) m3 →
        readNextSpec (sslPtr, 0#8, rlenPtr, ()) m3
          (fun (rr, ()) m4 =>
            if rr.sle 0#32 then
              ∃ R4, (region rlenPtr 8 ⋆ R4) m4 ∧ ∀ m4', R4 m4' → Q (rr, ()) m4'
            else
              ∃ (rlen : BitVec 64) (ssl4 : BSSL_SSL) (R4 : Mem 64 → Prop),
                (cell64 rlenPtr rlen ⋆ Eq (ssl4.At sslPtr) ⋆ R4) m4 ∧
                ∀ (outLenPtr : BitVec 64) (m5 : Mem 64),
                  (cell64 outLenPtr 0#64 ⋆ cell64 rlenPtr rlen ⋆ Eq (ssl4.At sslPtr) ⋆ R4) m5 →
                  appRecvSpec
                    (sslPtr, ssl4.srv.hs.read_buf, rlen,
                     ssl4.app_buf, outLenPtr, ssl4.app_buf_cap, ()) m5
                    (fun (rc, ()) m6 =>
                      ∃ (rlen6 : BitVec 64) (R6 : Mem 64 → Prop),
                        (cell64 rlenPtr rlen6 ⋆ R6) m6 ∧
                        consumeSpec (sslPtr, rlen6, ()) m6
                          (fun () m7 =>
                            if rc = 0#32 then
                              ∃ (ssl7 : BSSL_SSL) (R7 : Mem 64 → Prop),
                                (region outLenPtr 8 ⋆ region rlenPtr 8 ⋆
                                  Eq (ssl7.At sslPtr) ⋆ R7) m7 ∧
                                let sslZ := { ssl7 with read_shutdown := 1#8, rwstate := 6#32 }
                                ∀ m8, (Eq (sslZ.At sslPtr) ⋆ R7) m8 → Q (0#32, ()) m8
                            else if rc.slt 0#32 then
                              ∃ (outLen : BitVec 64) (ssl7 : BSSL_SSL) (R7 : Mem 64 → Prop),
                                (cell64 outLenPtr outLen ⋆ region rlenPtr 8 ⋆
                                  Eq (ssl7.At sslPtr) ⋆ R7) m7 ∧
                                let finishErr : Mem 64 → Prop := fun mf =>
                                  ∃ (sslf : BSSL_SSL) (Rf : Mem 64 → Prop),
                                    (region outLenPtr 8 ⋆ region rlenPtr 8 ⋆
                                      Eq (sslf.At sslPtr) ⋆ Rf) mf ∧
                                    let sslE := { sslf with
                                      err_code := 0#32 - rc,
                                      read_shutdown := 2#8, write_shutdown := 2#8 }
                                    ∀ mEnd, (Eq (sslE.At sslPtr) ⋆ Rf) mEnd → Q (-1#32, ()) mEnd
                                if outLen ≠ 0#64 ∧ outLen.ule ssl7.write_buf_cap then
                                  bsslMemcpyU8Spec ro (ssl7.write_buf, ssl7.app_buf, outLen, ()) m7
                                    (fun () m8 =>
                                      ∃ (ssl8 : BSSL_SSL) (R8 : Mem 64 → Prop),
                                        (cell64 outLenPtr outLen ⋆ Eq (ssl8.At sslPtr) ⋆ R8) m8 ∧
                                        bsslMemzeroU8Spec (ssl8.app_buf, outLen, ()) m8
                                          (fun () m9 =>
                                            ∃ (ssl9 : BSSL_SSL) (R9 : Mem 64 → Prop),
                                              (cell64 outLenPtr outLen ⋆
                                                Eq (ssl9.At sslPtr) ⋆ R9) m9 ∧
                                              let sslW := { ssl9 with
                                                write_buf_off := 0#64, write_buf_len := outLen }
                                              ∀ m10, (cell64 outLenPtr outLen ⋆
                                                  Eq (sslW.At sslPtr) ⋆ R9) m10 →
                                                flushSpec (sslPtr, ()) m10
                                                  (fun (_, ()) mf => finishErr mf)
                                                  (fun _ _ _ _ => False))
                                          (fun _ _ _ _ => False))
                                    (fun _ _ _ _ => False)
                                else
                                  finishErr m7
                            else if rc = 2#32 then
                              ∃ (outLen : BitVec 64) (ssl7 : BSSL_SSL) (R7 : Mem 64 → Prop),
                                (cell64 outLenPtr outLen ⋆ region rlenPtr 8 ⋆
                                  Eq (ssl7.At sslPtr) ⋆ R7) m7 ∧
                                if outLen = 0#64 then
                                  ∀ m8, (Eq (ssl7.At sslPtr) ⋆ R7) m8 → nextLoop m8
                                else if ssl7.write_buf_cap.ult outLen then
                                  bsslMemzeroU8Spec (ssl7.app_buf, outLen, ()) m7
                                    (fun () m8 =>
                                      ∃ (ssl8 : BSSL_SSL) (R8 : Mem 64 → Prop),
                                        (region outLenPtr 8 ⋆ region rlenPtr 8 ⋆
                                          Eq (ssl8.At sslPtr) ⋆ R8) m8 ∧
                                        ∀ m9, (Eq (({ ssl8 with err_code := 80#32 }).At sslPtr) ⋆
                                            R8) m9 → Q (-1#32, ()) m9)
                                    (fun _ _ _ _ => False)
                                else
                                  bsslMemcpyU8Spec ro (ssl7.write_buf, ssl7.app_buf, outLen, ()) m7
                                    (fun () m8 =>
                                      ∃ (ssl8 : BSSL_SSL) (R8 : Mem 64 → Prop),
                                        (cell64 outLenPtr outLen ⋆ Eq (ssl8.At sslPtr) ⋆ R8) m8 ∧
                                        bsslMemzeroU8Spec (ssl8.app_buf, outLen, ()) m8
                                          (fun () m9 =>
                                            ∃ (ssl9 : BSSL_SSL) (R9 : Mem 64 → Prop),
                                              (cell64 outLenPtr outLen ⋆
                                                Eq (ssl9.At sslPtr) ⋆ R9) m9 ∧
                                              let sslW := { ssl9 with
                                                write_buf_off := 0#64, write_buf_len := outLen }
                                              ∀ m10, (cell64 outLenPtr outLen ⋆
                                                  Eq (sslW.At sslPtr) ⋆ R9) m10 →
                                                flushSpec (sslPtr, ()) m10
                                                  (fun (fl2, ()) m11 =>
                                                    ∃ R11, (region outLenPtr 8 ⋆
                                                      region rlenPtr 8 ⋆ R11) m11 ∧
                                                      ∀ m12, R11 m12 →
                                                        if fl2.sle 0#32 then Q (fl2, ()) m12
                                                        else nextLoop m12)
                                                  (fun _ _ _ _ => False))
                                          (fun _ _ _ _ => False))
                                    (fun _ _ _ _ => False)
                            else
                              ∃ (outLen : BitVec 64) (ssl7 : BSSL_SSL) (R7 : Mem 64 → Prop),
                                (cell64 outLenPtr outLen ⋆ region rlenPtr 8 ⋆
                                  Eq (ssl7.At sslPtr) ⋆ R7) m7 ∧
                                let sslN :=
                                  if outLen ≠ 0#64 then
                                    { ssl7 with app_buf_off := 0#64, app_buf_len := outLen }
                                  else ssl7
                                ∀ m8, (Eq (sslN.At sslPtr) ⋆ R7) m8 → nextLoop m8)
                          (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)

/-- Fuel-indexed loop invariant for `ssl_read_impl`'s `while (ssl->app_buf_off >= ssl->app_buf_len)`
loop (`ssl/ssl_lib.cc:ssl_read_impl`). -/
def sslReadImplLoopInv (ro : RoState)
    (flushSpec : Spec [i64] [i32])
    (doHsSpec : Spec [i64] [i32])
    (readNextSpec : Spec [i64, i8, i64] [i32])
    (appRecvSpec : Spec [i64, i64, i64, i64, i64, i64] [i32])
    (consumeSpec : Spec [i64, i64] [])
    (sslPtr : BitVec 64) (Q : Post [i32]) : Nat → Mem 64 → Prop
  | 0, m =>
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        ssl.app_buf_off.ult ssl.app_buf_len ∧ (Eq (ssl.At sslPtr) ⋆ R) m ∧ Q (1#32, ()) m
  | n + 1, m =>
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        (Eq (ssl.At sslPtr) ⋆ R) m ∧
        if ssl.app_buf_off.ult ssl.app_buf_len then
          Q (1#32, ()) m
        else
          let ssl0 := { ssl with app_buf_off := 0#64, app_buf_len := 0#64 }
          ∀ m0, (Eq (ssl0.At sslPtr) ⋆ R) m0 →
            flushSpec (sslPtr, ()) m0
              (fun (fl, ()) m1 =>
                if fl.sle 0#32 then
                  Q (fl, ()) m1
                else
                  ∃ (ssl1 : BSSL_SSL) (R1 : Mem 64 → Prop),
                    (Eq (ssl1.At sslPtr) ⋆ R1) m1 ∧
                    let postHs := sslReadImplPostHs ro flushSpec readNextSpec appRecvSpec
                      consumeSpec sslPtr Q
                      (sslReadImplLoopInv ro flushSpec doHsSpec readNextSpec appRecvSpec
                        consumeSpec sslPtr Q n)
                    if sslInInitVal ssl1 ≠ 0#32 then
                      doHsSpec (sslPtr, ()) m1
                        (fun (hrc, ()) m2 =>
                          if hrc.sle 0#32 then Q (hrc, ()) m2 else postHs m2)
                        (fun _ _ _ _ => False)
                    else
                      postHs m1)
              (fun _ _ _ _ => False)

/-- Direct compositional specification of `ssl_read_impl(ssl)` (`ssl/ssl_lib.cc:ssl_read_impl`):
clears `rwstate`, rejects unset mode / null or zero-cap `app_buf`, and loops until buffered
application plaintext is available in `ssl.app_buf` (handling write flush, auto-handshake,
`close_notify`, fatal alerts with alert bounce-flush, KeyUpdate replies, and empty records). -/
def sslReadImplDirectSpec (ro : RoState)
    (flushSpec : Spec [i64] [i32])
    (doHsSpec : Spec [i64] [i32])
    (readNextSpec : Spec [i64, i8, i64] [i32])
    (appRecvSpec : Spec [i64, i64, i64, i64, i64, i64] [i32])
    (consumeSpec : Spec [i64, i64] []) : Spec [i64] [i32] :=
  fun (sslPtr, ()) m Q _ =>
    sslPtr ≠ 0#64 ∧
    ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
      (Eq (ssl.At sslPtr) ⋆ R) m ∧
      let ssl0 := { ssl with rwstate := 0#32 }
      if ssl0.mode_set = 0#8 ∨ ssl0.app_buf = 0#64 ∨ ssl0.app_buf_cap = 0#64 then
        ∀ m0, (Eq (({ ssl0 with err_code := 80#32 }).At sslPtr) ⋆ R) m0 → Q (-1#32, ()) m0
      else
        ∀ m0, (Eq (ssl0.At sslPtr) ⋆ R) m0 →
          ∃ n, sslReadImplLoopInv ro flushSpec doHsSpec readNextSpec appRecvSpec consumeSpec
            sslPtr Q n m0

end

end LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
