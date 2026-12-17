/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Examples.BoringSsl.Src.Header
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b

/-!
# Specification of `bssl_ssl_do_handshake` (`Spec.Ssl.SslLib.bssl_ssl_do_handshake`)

Pure `[P-Spec]` specification module (`0` theorems, `0` `meta import`, `0` `Proof*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib

@[expose] public section

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b

/-- Fuel-indexed loop invariant for `bssl_ssl_do_handshake`'s client record-processing loop
(`ssl/ssl_lib.cc:SSL_do_handshake`). -/
def doHsClientLoopInv
    (flushSpec : Spec [i64] [i32])
    (readNextSpec : Spec [i64, i8, i64] [i32])
    (cliRecvSpec : Spec [i64, i64, i64, i64, i64, i64] [i32])
    (consumeSpec : Spec [i64, i64] [])
    (sslPtr : BitVec 64) (Q : Post [i32]) : Nat → Mem 64 → Prop
  | 0, m =>
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        ssl.srv.hs.state = 14#32 ∧ (Eq (ssl.At sslPtr) ⋆ R) m ∧
        let hsDone := { ssl.srv.hs with in_handshake := 0#8 }
        let sslDone := { ssl with srv := { ssl.srv with hs := hsDone } }
        ∀ m', (Eq (sslDone.At sslPtr) ⋆ R) m' → Q (1#32, ()) m'
  | n + 1, m =>
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        (Eq (ssl.At sslPtr) ⋆ R) m ∧
        if ssl.srv.hs.state = 14#32 then
          let hsDone := { ssl.srv.hs with in_handshake := 0#8 }
          let sslDone := { ssl with srv := { ssl.srv with hs := hsDone } }
          ∀ m', (Eq (sslDone.At sslPtr) ⋆ R) m' → Q (1#32, ()) m'
        else
          let ap : BitVec 8 :=
            if ssl.srv.hs.state = 0#32 ∨ ssl.srv.hs.state = 2#32 then 1#8 else 0#8
          ∀ (rlenPtr : BitVec 64) (m1 : Mem 64),
            (cell64 rlenPtr 0#64 ⋆ Eq (ssl.At sslPtr) ⋆ R) m1 →
            readNextSpec (sslPtr, ap, rlenPtr, ()) m1
              (fun (rr, ()) m2 =>
                if rr.sle 0#32 then
                  ∃ R2, (region rlenPtr 8 ⋆ R2) m2 ∧ ∀ m2', R2 m2' → Q (rr, ()) m2'
                else
                  ∃ (rlen : BitVec 64) (ssl2 : BSSL_SSL) (R2 : Mem 64 → Prop),
                    (cell64 rlenPtr rlen ⋆ Eq (ssl2.At sslPtr) ⋆ R2) m2 ∧
                    ∀ (outLenPtr : BitVec 64) (m3 : Mem 64),
                      (cell64 outLenPtr 0#64 ⋆ cell64 rlenPtr rlen ⋆
                        Eq (ssl2.At sslPtr) ⋆ R2) m3 →
                      cliRecvSpec
                        (sslPtr, ssl2.srv.hs.read_buf, rlen,
                         ssl2.write_buf, outLenPtr, ssl2.write_buf_cap, ()) m3
                        (fun (rc, ()) m4 =>
                          ∃ (rlen4 : BitVec 64) (R4 : Mem 64 → Prop),
                            (cell64 rlenPtr rlen4 ⋆ R4) m4 ∧
                            consumeSpec (sslPtr, rlen4, ()) m4
                              (fun () m5 =>
                                ∃ (outLen : BitVec 64) (ssl5 : BSSL_SSL) (R5 : Mem 64 → Prop),
                                  (cell64 outLenPtr outLen ⋆ region rlenPtr 8 ⋆
                                    Eq (ssl5.At sslPtr) ⋆ R5) m5 ∧
                                  let ssl5' :=
                                    if outLen ≠ 0#64 then
                                      { ssl5 with write_buf_off := 0#64, write_buf_len := outLen }
                                    else ssl5
                                  ∀ m6,
                                    (cell64 outLenPtr outLen ⋆ region rlenPtr 8 ⋆
                                      Eq (ssl5'.At sslPtr) ⋆ R5) m6 →
                                    if rc.slt 0#32 then
                                      flushSpec (sslPtr, ()) m6
                                        (fun (_, ()) m7 =>
                                          ∃ (ssl7 : BSSL_SSL) (R7 : Mem 64 → Prop),
                                            (region outLenPtr 8 ⋆ region rlenPtr 8 ⋆
                                              Eq (ssl7.At sslPtr) ⋆ R7) m7 ∧
                                            let sslE := { ssl7 with
                                              err_code := 0#32 - rc,
                                              read_shutdown := 2#8, write_shutdown := 2#8 }
                                            ∀ m8, (Eq (sslE.At sslPtr) ⋆ R7) m8 →
                                              Q (-1#32, ()) m8)
                                        (fun _ _ _ _ => False)
                                    else if outLen ≠ 0#64 then
                                      flushSpec (sslPtr, ()) m6
                                        (fun (fl2, ()) m7 =>
                                          ∃ R7, (region outLenPtr 8 ⋆ region rlenPtr 8 ⋆ R7) m7 ∧
                                            ∀ m8, R7 m8 →
                                              if fl2.sle 0#32 then Q (fl2, ()) m8
                                              else doHsClientLoopInv flushSpec readNextSpec
                                                cliRecvSpec consumeSpec sslPtr Q n m8)
                                        (fun _ _ _ _ => False)
                                    else
                                      ∀ m8, (Eq (ssl5'.At sslPtr) ⋆ R5) m8 →
                                        doHsClientLoopInv flushSpec readNextSpec
                                          cliRecvSpec consumeSpec sslPtr Q n m8)
                              (fun _ _ _ _ => False))
                        (fun _ _ _ _ => False))
              (fun _ _ _ _ => False)

/-- Fuel-indexed loop invariant for `bssl_ssl_do_handshake`'s server record-processing loop
(`ssl/ssl_lib.cc:SSL_do_handshake`). -/
def doHsServerLoopInv
    (flushSpec : Spec [i64] [i32])
    (readNextSpec : Spec [i64, i8, i64] [i32])
    (srvStepSpec : Spec [i64, i64, i64, i64, i64, i64] [i32])
    (consumeSpec : Spec [i64, i64] [])
    (sslPtr : BitVec 64) (Q : Post [i32]) : Nat → Mem 64 → Prop
  | 0, m =>
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        ssl.srv.srv_state = 5#32 ∧ (Eq (ssl.At sslPtr) ⋆ R) m ∧
        let hsDone := { ssl.srv.hs with in_handshake := 0#8 }
        let sslDone := { ssl with srv := { ssl.srv with hs := hsDone } }
        ∀ m', (Eq (sslDone.At sslPtr) ⋆ R) m' → Q (1#32, ()) m'
  | n + 1, m =>
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        (Eq (ssl.At sslPtr) ⋆ R) m ∧
        if ssl.srv.srv_state = 5#32 then
          let hsDone := { ssl.srv.hs with in_handshake := 0#8 }
          let sslDone := { ssl with srv := { ssl.srv with hs := hsDone } }
          ∀ m', (Eq (sslDone.At sslPtr) ⋆ R) m' → Q (1#32, ()) m'
        else
          let ap : BitVec 8 :=
            if ssl.srv.srv_state = 0#32 ∨ ssl.srv.srv_state = 1#32 then 1#8 else 0#8
          ∀ (rlenPtr : BitVec 64) (m1 : Mem 64),
            (cell64 rlenPtr 0#64 ⋆ Eq (ssl.At sslPtr) ⋆ R) m1 →
            readNextSpec (sslPtr, ap, rlenPtr, ()) m1
              (fun (rr, ()) m2 =>
                if rr.sle 0#32 then
                  ∃ R2, (region rlenPtr 8 ⋆ R2) m2 ∧ ∀ m2', R2 m2' → Q (rr, ()) m2'
                else
                  ∃ (rlen : BitVec 64) (ssl2 : BSSL_SSL) (R2 : Mem 64 → Prop),
                    (cell64 rlenPtr rlen ⋆ Eq (ssl2.At sslPtr) ⋆ R2) m2 ∧
                    ∀ (outLenPtr : BitVec 64) (m3 : Mem 64),
                      (cell64 outLenPtr 0#64 ⋆ cell64 rlenPtr rlen ⋆
                        Eq (ssl2.At sslPtr) ⋆ R2) m3 →
                      srvStepSpec
                        (sslPtr, ssl2.srv.hs.read_buf, rlen,
                         ssl2.write_buf, outLenPtr, ssl2.write_buf_cap, ()) m3
                        (fun (rc, ()) m4 =>
                          ∃ (rlen4 : BitVec 64) (R4 : Mem 64 → Prop),
                            (cell64 rlenPtr rlen4 ⋆ R4) m4 ∧
                            consumeSpec (sslPtr, rlen4, ()) m4
                              (fun () m5 =>
                                ∃ (outLen : BitVec 64) (ssl5 : BSSL_SSL) (R5 : Mem 64 → Prop),
                                  (cell64 outLenPtr outLen ⋆ region rlenPtr 8 ⋆
                                    Eq (ssl5.At sslPtr) ⋆ R5) m5 ∧
                                  let ssl5' :=
                                    if outLen ≠ 0#64 then
                                      { ssl5 with write_buf_off := 0#64, write_buf_len := outLen }
                                    else ssl5
                                  ∀ m6,
                                    (cell64 outLenPtr outLen ⋆ region rlenPtr 8 ⋆
                                      Eq (ssl5'.At sslPtr) ⋆ R5) m6 →
                                    if rc.slt 0#32 then
                                      flushSpec (sslPtr, ()) m6
                                        (fun (_, ()) m7 =>
                                          ∃ (ssl7 : BSSL_SSL) (R7 : Mem 64 → Prop),
                                            (region outLenPtr 8 ⋆ region rlenPtr 8 ⋆
                                              Eq (ssl7.At sslPtr) ⋆ R7) m7 ∧
                                            let sslE := { ssl7 with
                                              err_code := 0#32 - rc,
                                              read_shutdown := 2#8, write_shutdown := 2#8 }
                                            ∀ m8, (Eq (sslE.At sslPtr) ⋆ R7) m8 →
                                              Q (-1#32, ()) m8)
                                        (fun _ _ _ _ => False)
                                    else if outLen ≠ 0#64 then
                                      flushSpec (sslPtr, ()) m6
                                        (fun (fl2, ()) m7 =>
                                          ∃ R7, (region outLenPtr 8 ⋆ region rlenPtr 8 ⋆ R7) m7 ∧
                                            ∀ m8, R7 m8 →
                                              if fl2.sle 0#32 then Q (fl2, ()) m8
                                              else doHsServerLoopInv flushSpec readNextSpec
                                                srvStepSpec consumeSpec sslPtr Q n m8)
                                        (fun _ _ _ _ => False)
                                    else
                                      ∀ m8, (Eq (ssl5'.At sslPtr) ⋆ R5) m8 →
                                        doHsServerLoopInv flushSpec readNextSpec
                                          srvStepSpec consumeSpec sslPtr Q n m8)
                              (fun _ _ _ _ => False))
                        (fun _ _ _ _ => False))
              (fun _ _ _ _ => False)

/-- Client-mode post-flush obligation for `bssl_ssl_do_handshake`. -/
def doHsClientPostFlush
    (flushSpec : Spec [i64] [i32]) (randNzSpec : Spec [i64, i64, i64] [i32])
    (failClosedSpec : Spec [i64, i32] [])
    (buildChSpec : Spec [i64, i64, i64, i64, i64, i64] [i32])
    (readNextSpec : Spec [i64, i8, i64] [i32])
    (cliRecvSpec : Spec [i64, i64, i64, i64, i64, i64] [i32])
    (consumeSpec : Spec [i64, i64] [])
    (sslPtr : BitVec 64) (Q : Post [i32]) (ssl1 : BSSL_SSL) (R1 : Mem 64 → Prop)
    (m1 : Mem 64) : Prop :=
  if ssl1.srv.hs.state = 14#32 then
    let hsDone := { ssl1.srv.hs with in_handshake := 0#8 }
    let sslDone := { ssl1 with srv := { ssl1.srv with hs := hsDone } }
    ∀ m2, (Eq (sslDone.At sslPtr) ⋆ R1) m2 → Q (1#32, ()) m2
  else if ssl1.init_flight_queued = 0#8 then
    let cliRngFail : BitVec 64 → Mem 64 → Prop := fun sidPtr mf =>
      ∃ Rf, (region sidPtr 32 ⋆ Rf) mf ∧
        ∀ mZ, (Eq ((List.replicate 32 0).At sidPtr) ⋆ Rf) mZ →
          failClosedSpec (sslPtr, 80#32, ()) mZ
            (fun () mfc =>
              ∃ (sslF : BSSL_SSL) (Rfc : Mem 64 → Prop),
                (region sidPtr 32 ⋆ Eq (sslF.At sslPtr) ⋆ Rfc) mfc ∧
                ∀ mEnd, (Eq (({ sslF with err_code := 80#32 }).At sslPtr) ⋆ Rfc) mEnd →
                  Q (-1#32, ()) mEnd)
            (fun _ _ _ _ => False)
    ∀ (sidPtr : BitVec 64) (mS : Mem 64),
      (region sidPtr 32 ⋆ Eq (ssl1.At sslPtr) ⋆ R1) mS →
      randNzSpec (sslPtr, sslPtr + 2040#64, 32#64, ()) mS
        (fun (r1, ()) m2 =>
          if r1 = 0#32 then cliRngFail sidPtr m2
          else
            randNzSpec (sslPtr, sslPtr + 2104#64, 32#64, ()) m2
              (fun (r2, ()) m3 =>
                if r2 = 0#32 then cliRngFail sidPtr m3
                else
                  randNzSpec (sslPtr, sidPtr, 32#64, ()) m3
                    (fun (r3, ()) m4 =>
                      if r3 = 0#32 then cliRngFail sidPtr m4
                      else
                        ∃ (ssl4 : BSSL_SSL) (R4 : Mem 64 → Prop),
                          (Eq (ssl4.At sslPtr) ⋆ R4) m4 ∧
                          ∀ (chLenPtr : BitVec 64) (m5 : Mem 64),
                            (cell64 chLenPtr 0#64 ⋆ Eq (ssl4.At sslPtr) ⋆ R4) m5 →
                            buildChSpec (sslPtr, sidPtr, 32#64, ssl4.write_buf,
                              chLenPtr, ssl4.write_buf_cap, ()) m5
                              (fun (chOk, ()) m6 =>
                                ∃ R6, (region sidPtr 32 ⋆ R6) m6 ∧
                                  ∀ m7, (Eq ((List.replicate 32 0).At sidPtr) ⋆ R6) m7 →
                                    if chOk ≠ 1#32 then
                                      failClosedSpec (sslPtr, 80#32, ()) m7
                                        (fun () m8 =>
                                          ∃ (ssl8 : BSSL_SSL) (R8 : Mem 64 → Prop),
                                            (region chLenPtr 8 ⋆ region sidPtr 32 ⋆
                                              Eq (ssl8.At sslPtr) ⋆ R8) m8 ∧
                                            ∀ mEnd, (Eq (({ ssl8 with err_code := 80#32 }).At
                                              sslPtr) ⋆ R8) mEnd → Q (-1#32, ()) mEnd)
                                        (fun _ _ _ _ => False)
                                    else
                                      ∃ (chLen : BitVec 64) (ssl7 : BSSL_SSL)
                                        (R7 : Mem 64 → Prop),
                                        (cell64 chLenPtr chLen ⋆ Eq (ssl7.At sslPtr) ⋆ R7) m7 ∧
                                        let ssl8 := { ssl7 with
                                          write_buf_off := 0#64, write_buf_len := chLen,
                                          init_flight_queued := 1#8 }
                                        ∀ m8, (cell64 chLenPtr chLen ⋆ Eq (ssl8.At sslPtr) ⋆
                                            R7) m8 →
                                          flushSpec (sslPtr, ()) m8
                                            (fun (fl2, ()) m9 =>
                                              ∃ R9, (region chLenPtr 8 ⋆ region sidPtr 32 ⋆ R9)
                                                m9 ∧
                                                ∀ m10, R9 m10 →
                                                  if fl2.sle 0#32 then Q (fl2, ()) m10
                                                  else ∃ n, doHsClientLoopInv flushSpec
                                                    readNextSpec cliRecvSpec consumeSpec
                                                    sslPtr Q n m10)
                                            (fun _ _ _ _ => False))
                              (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)
  else
    ∃ n, doHsClientLoopInv flushSpec readNextSpec cliRecvSpec consumeSpec sslPtr Q n m1

/-- Server-mode post-flush obligation for `bssl_ssl_do_handshake`. -/
def doHsServerPostFlush
    (flushSpec : Spec [i64] [i32]) (randNzSpec : Spec [i64, i64, i64] [i32])
    (randSrvSpec : Spec [i64, i64] [i32]) (failClosedSpec : Spec [i64, i32] [])
    (readNextSpec : Spec [i64, i8, i64] [i32])
    (srvStepSpec : Spec [i64, i64, i64, i64, i64, i64] [i32])
    (consumeSpec : Spec [i64, i64] [])
    (sslPtr : BitVec 64) (Q : Post [i32]) (ssl1 : BSSL_SSL) (R1 : Mem 64 → Prop)
    (m1 : Mem 64) : Prop :=
  if ssl1.srv.srv_state = 5#32 then
    let hsDone := { ssl1.srv.hs with in_handshake := 0#8 }
    let sslDone := { ssl1 with srv := { ssl1.srv with hs := hsDone } }
    ∀ m2, (Eq (sslDone.At sslPtr) ⋆ R1) m2 → Q (1#32, ()) m2
  else if ssl1.init_flight_queued = 0#8 then
    let srvRngFail : Mem 64 → Prop := fun mf =>
      failClosedSpec (sslPtr, 80#32, ()) mf
        (fun () mfc =>
          ∃ (sslF : BSSL_SSL) (Rfc : Mem 64 → Prop),
            (Eq (sslF.At sslPtr) ⋆ Rfc) mfc ∧
            let sslE := { sslF with
              srv := { sslF.srv with srv_state := 255#32 }, err_code := 80#32 }
            ∀ mEnd, (Eq (sslE.At sslPtr) ⋆ Rfc) mEnd → Q (-1#32, ()) mEnd)
        (fun _ _ _ _ => False)
    randSrvSpec (sslPtr, sslPtr + 2072#64, ()) m1
      (fun (r1, ()) m2 =>
        if r1 = 0#32 then srvRngFail m2
        else
          randNzSpec (sslPtr, sslPtr + 2104#64, 32#64, ()) m2
            (fun (r2, ()) m3 =>
              if r2 = 0#32 then srvRngFail m3
              else
                ∃ (ssl3 : BSSL_SSL) (R3 : Mem 64 → Prop),
                  (Eq (ssl3.At sslPtr) ⋆ R3) m3 ∧
                  ∀ m4, (Eq (({ ssl3 with init_flight_queued := 1#8 }).At sslPtr) ⋆ R3) m4 →
                    ∃ n, doHsServerLoopInv flushSpec readNextSpec srvStepSpec consumeSpec
                      sslPtr Q n m4)
            (fun _ _ _ _ => False))
      (fun _ _ _ _ => False)
  else
    ∃ n, doHsServerLoopInv flushSpec readNextSpec srvStepSpec consumeSpec sslPtr Q n m1

/-- Direct compositional specification of `bssl_ssl_do_handshake(ssl)`
(`ssl/ssl_lib.cc:SSL_do_handshake`): handles null/unset-mode, dead/error, initial write flush,
client init flight (CSPRNG + ClientHello + `sid` scrub) & record loop, and server init flight
(server_random + ECDHE CSPRNG) & record loop. -/
def bsslSslDoHandshakeDirectSpec
    (flushSpec : Spec [i64] [i32])
    (randNzSpec : Spec [i64, i64, i64] [i32])
    (randSrvSpec : Spec [i64, i64] [i32])
    (failClosedSpec : Spec [i64, i32] [])
    (buildChSpec : Spec [i64, i64, i64, i64, i64, i64] [i32])
    (readNextSpec : Spec [i64, i8, i64] [i32])
    (cliRecvSpec : Spec [i64, i64, i64, i64, i64, i64] [i32])
    (srvStepSpec : Spec [i64, i64, i64, i64, i64, i64] [i32])
    (consumeSpec : Spec [i64, i64] []) : Spec [i64] [i32] :=
  fun (sslPtr, ()) m Q _ =>
    if sslPtr = 0#64 then
      Q (-1#32, ()) m
    else
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        (Eq (ssl.At sslPtr) ⋆ R) m ∧
        if ssl.mode_set = 0#8 then
          Q (-1#32, ()) m
        else
          let ssl0 := { ssl with rwstate := 0#32 }
          if ssl0.srv.hs.dead ≠ 0#8 ∨ ssl0.err_code ≠ 0#32 then
            let ec := if ssl0.err_code = 0#32 then 80#32 else ssl0.err_code
            ∀ m0, (Eq (({ ssl0 with err_code := ec }).At sslPtr) ⋆ R) m0 → Q (-1#32, ()) m0
          else
            ∀ m0, (Eq (ssl0.At sslPtr) ⋆ R) m0 →
              flushSpec (sslPtr, ()) m0
                (fun (fl, ()) m1 =>
                  if fl.sle 0#32 then
                    Q (fl, ()) m1
                  else
                    ∃ (ssl1 : BSSL_SSL) (R1 : Mem 64 → Prop),
                      (Eq (ssl1.At sslPtr) ⋆ R1) m1 ∧ ssl1.mode_set = ssl.mode_set ∧
                      if ssl.mode_set = 1#8 then
                        doHsClientPostFlush flushSpec randNzSpec failClosedSpec buildChSpec
                          readNextSpec cliRecvSpec consumeSpec sslPtr Q ssl1 R1 m1
                      else
                        doHsServerPostFlush flushSpec randNzSpec randSrvSpec failClosedSpec
                          readNextSpec srvStepSpec consumeSpec sslPtr Q ssl1 R1 m1)
                (fun _ _ _ _ => False)

end

end LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
