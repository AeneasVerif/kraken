/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Src.Header

/-!
# Specification of `bssl_tls13_app_feed_bytes`
(`Spec.Ssl.SslLib.bssl_tls13_app_feed_bytes`)

Pure `[P-Spec]` specification module (`0` theorems, `0` `meta import`, `0` `Proof*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib

@[expose] public section

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Src

/-- Fuel-indexed loop invariant for `bssl_tls13_app_feed_bytes`'s post-handshake record loop. -/
def appFeedLoopInv (ro : RoState)
    (failEmitSpec : Spec [i64, i32, i64, i64, i64, i8] [i32])
    (appRecvSpec : Spec [i64, i64, i64, i64, i64, i64] [i32])
    (consumeSpec : Spec [i64, i64] [])
    (hsPtr outBufPtr outLenPtr outCap : BitVec 64) (Q : Post [i32]) :
    Nat → Mem 64 → Prop
  | 0, m =>
      ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
        hs.read_buf_len.ult 5#64 ∧
        (Eq (hs.At hsPtr) ⋆ R) m ∧
        ∃ (curOut : BitVec 64) (Ro : Mem 64 → Prop),
          (cell64 outLenPtr curOut ⋆ Ro) m ∧
          ∀ m', (cell64 outLenPtr 0#64 ⋆ Ro) m' → Q (1#32, ()) m'
  | n + 1, m =>
      ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
        (Eq (hs.At hsPtr) ⋆ R) m ∧
        if hs.read_buf_len.ult 5#64 then
          ∃ (curOut : BitVec 64) (Ro : Mem 64 → Prop),
            (cell64 outLenPtr curOut ⋆ Ro) m ∧
            ∀ m', (cell64 outLenPtr 0#64 ⋆ Ro) m' → Q (1#32, ()) m'
        else
          ∃ (b0 b1 : UInt8),
            BytesReadable ro m (hs.read_buf + 3#64) [b0, b1] ∧
            let rbodyN := b0.toNat * 256 + b1.toNat
            let rbody : BitVec 64 := BitVec.ofNat 64 rbodyN
            if 16704 < rbodyN then
              failEmitSpec (hsPtr, 22#32, outBufPtr, outLenPtr, outCap, 0#8, ()) m
                Q (fun _ _ _ _ => False)
            else
              let rlen : BitVec 64 := 5#64 + rbody
              if hs.read_buf_len.ult rlen then
                ∃ (curOut : BitVec 64) (Ro : Mem 64 → Prop),
                  (cell64 outLenPtr curOut ⋆ Ro) m ∧
                  ∀ m', (cell64 outLenPtr 0#64 ⋆ Ro) m' → Q (1#32, ()) m'
              else
                ∀ (stepPtr : BitVec 64) (m1 : Mem 64),
                  (cell64 stepPtr 0#64 ⋆ Eq (hs.At hsPtr) ⋆ R) m1 →
                  appRecvSpec (hsPtr, hs.read_buf, rlen, outBufPtr, stepPtr, outCap, ()) m1
                    (fun (rc, ()) m2 =>
                      consumeSpec (hsPtr, rlen, ()) m2
                        (fun () m3 =>
                          ∃ (stepLen : BitVec 64) (R3 : Mem 64 → Prop),
                            (cell64 stepPtr stepLen ⋆ R3) m3 ∧
                            if rc.slt 0#32 then
                              ∃ (curOut : BitVec 64) (R4 : Mem 64 → Prop),
                                (cell64 stepPtr stepLen ⋆ cell64 outLenPtr curOut ⋆ R4) m3 ∧
                                ∀ m4, (cell64 outLenPtr stepLen ⋆ R4) m4 → Q (rc, ()) m4
                            else if rc = 0#32 then
                              ∃ (curOut : BitVec 64) (R4 : Mem 64 → Prop),
                                (cell64 stepPtr stepLen ⋆ cell64 outLenPtr curOut ⋆ R4) m3 ∧
                                ∀ m4, (cell64 outLenPtr 0#64 ⋆ R4) m4 → Q (0#32, ()) m4
                            else if rc = 2#32 then
                              if stepLen ≠ 0#64 then
                                ∃ (curOut : BitVec 64) (R4 : Mem 64 → Prop),
                                  (cell64 stepPtr stepLen ⋆ cell64 outLenPtr curOut ⋆ R4) m3 ∧
                                  ∀ m4, (cell64 outLenPtr stepLen ⋆ R4) m4 → Q (2#32, ()) m4
                              else
                                ∀ m4, R3 m4 →
                                  appFeedLoopInv ro failEmitSpec appRecvSpec consumeSpec
                                    hsPtr outBufPtr outLenPtr outCap Q n m4
                            else if stepLen ≠ 0#64 then
                              ∃ (curOut : BitVec 64) (R4 : Mem 64 → Prop),
                                (cell64 stepPtr stepLen ⋆ cell64 outLenPtr curOut ⋆ R4) m3 ∧
                                ∀ m4, (cell64 outLenPtr stepLen ⋆ R4) m4 → Q (1#32, ()) m4
                            else
                              ∀ m4, R3 m4 →
                                appFeedLoopInv ro failEmitSpec appRecvSpec consumeSpec
                                  hsPtr outBufPtr outLenPtr outCap Q n m4)
                        (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False)

/-- Direct compositional specification of `bssl_tls13_app_feed_bytes(hs, data, data_len, out_buf,
out_len, out_cap)`: buffers post-handshake wire bytes into `hs.read_buf`, drains records via
`bssl_tls13_app_recv_record_cap` (handling alerts, `close_notify`, KeyUpdate responses `rc = 2`,
empty records, and plaintext delivery), and handles overflow/abort paths. -/
def bsslTls13AppFeedBytesSpec (ro : RoState)
    (failEmitSpec : Spec [i64, i32, i64, i64, i64, i8] [i32])
    (appRecvSpec : Spec [i64, i64, i64, i64, i64, i64] [i32])
    (consumeSpec : Spec [i64, i64] []) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, dataPtr, dataLen, outBufPtr, outLenPtr, outCap, ()) m Q _ =>
    if outLenPtr = 0#64 then
      Q (-80#32, ()) m
    else
      ∃ (oldOut : BitVec 64) (R0 : Mem 64 → Prop),
        (cell64 outLenPtr oldOut ⋆ R0) m ∧
        ∀ m0, (cell64 outLenPtr 0#64 ⋆ R0) m0 →
          if hsPtr = 0#64 then
            Q (-80#32, ()) m0
          else
            ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
              (Eq (hs.At hsPtr) ⋆ R) m0 ∧
              if hs.dead ≠ 0#8 ∨ hs.state ≠ 14#32 ∨ hs.read_buf = 0#64 ∨
                 hs.read_buf_cap.ult 5#64 ∨ (dataLen ≠ 0#64 ∧ dataPtr = 0#64) then
                Q (-80#32, ()) m0
              else if (hs.read_buf_cap - hs.read_buf_len).ult dataLen then
                failEmitSpec (hsPtr, 22#32, outBufPtr, outLenPtr, outCap, 0#8, ()) m0
                  Q (fun _ _ _ _ => False)
              else if dataLen ≠ 0#64 then
                bsslMemcpyU8Spec ro (hs.read_buf + hs.read_buf_len, dataPtr, dataLen, ()) m0
                  (fun () m1 =>
                    ∃ (hs1 : SSL_HANDSHAKE) (R1 : Mem 64 → Prop),
                      (Eq (hs1.At hsPtr) ⋆ R1) m1 ∧
                      let hs2 := { hs1 with read_buf_len := hs1.read_buf_len + dataLen }
                      ∀ m2, (Eq (hs2.At hsPtr) ⋆ R1) m2 →
                        ∃ n, appFeedLoopInv ro failEmitSpec appRecvSpec consumeSpec
                          hsPtr outBufPtr outLenPtr outCap Q n m2)
                  (fun _ _ _ _ => False)
              else
                ∃ n, appFeedLoopInv ro failEmitSpec appRecvSpec consumeSpec
                  hsPtr outBufPtr outLenPtr outCap Q n m0

end

end LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
