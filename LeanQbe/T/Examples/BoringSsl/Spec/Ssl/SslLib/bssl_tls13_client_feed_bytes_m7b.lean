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
# Specification of `bssl_tls13_client_feed_bytes_m7b`
(`Spec.Ssl.SslLib.bssl_tls13_client_feed_bytes_m7b`)

Pure `[P-Spec]` specification module (`0` theorems, `0` `meta import`, `0` `Proof*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib

@[expose] public section

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Src

/-- Fuel-indexed loop invariant for `bssl_tls13_client_feed_bytes_m7b`'s record-draining loop. -/
def clientFeedLoopInv (ro : RoState)
    (failEmitSpec : Spec [i64, i32, i64, i64, i64, i8] [i32])
    (recvRecSpec : Spec [i64, i64, i64, i64, i64, i64] [i32])
    (consumeSpec : Spec [i64, i64] [])
    (hsPtr outRecPtr outRecLenPtr outCap : BitVec 64) (Q : Post [i32]) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, totalOut, m =>
      ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
        (hs.read_buf_len.ult 5#64 ∨ hs.state = 14#32) ∧
        (Eq (hs.At hsPtr) ⋆ R) m ∧
        ∃ (curOut : BitVec 64) (Ro : Mem 64 → Prop),
          (cell64 outRecLenPtr curOut ⋆ Ro) m ∧
          ∀ m', (cell64 outRecLenPtr totalOut ⋆ Ro) m' → Q (1#32, ()) m'
  | n + 1, totalOut, m =>
      ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
        (Eq (hs.At hsPtr) ⋆ R) m ∧
        if hs.read_buf_len.ult 5#64 ∨ hs.state = 14#32 then
          ∃ (curOut : BitVec 64) (Ro : Mem 64 → Prop),
            (cell64 outRecLenPtr curOut ⋆ Ro) m ∧
            ∀ m', (cell64 outRecLenPtr totalOut ⋆ Ro) m' → Q (1#32, ()) m'
        else
          ∃ (b0 b1 : UInt8),
            BytesReadable ro m (hs.read_buf + 3#64) [b0, b1] ∧
            let rbodyN := b0.toNat * 256 + b1.toNat
            let rbody : BitVec 64 := BitVec.ofNat 64 rbodyN
            let remCap : BitVec 64 :=
              if outRecPtr ≠ 0#64 ∧ totalOut.ule outCap then outCap - totalOut else 0#64
            let dst : BitVec 64 := if outRecPtr ≠ 0#64 then outRecPtr + totalOut else 0#64
            if 16704 < rbodyN then
              let ap : BitVec 8 := if hs.write_aead.ctx.aead = 0#64 then 1#8 else 0#8
              ∀ (stepPtr : BitVec 64) (m1 : Mem 64),
                (cell64 stepPtr 0#64 ⋆ Eq (hs.At hsPtr) ⋆ R) m1 →
                failEmitSpec (hsPtr, 22#32, dst, stepPtr, remCap, ap, ()) m1
                  (fun (arc, ()) m2 =>
                    ∃ (stepOut curOut : BitVec 64) (R2 : Mem 64 → Prop),
                      (cell64 stepPtr stepOut ⋆ cell64 outRecLenPtr curOut ⋆ R2) m2 ∧
                      let total' := if stepOut.ule remCap then totalOut + stepOut else totalOut
                      ∀ m3, (cell64 outRecLenPtr total' ⋆ R2) m3 → Q (arc, ()) m3)
                  (fun _ _ _ _ => False)
            else
              let rlen : BitVec 64 := 5#64 + rbody
              if hs.read_buf_len.ult rlen then
                ∃ (curOut : BitVec 64) (Ro : Mem 64 → Prop),
                  (cell64 outRecLenPtr curOut ⋆ Ro) m ∧
                  ∀ m', (cell64 outRecLenPtr totalOut ⋆ Ro) m' → Q (1#32, ()) m'
              else
                ∀ (stepPtr : BitVec 64) (m1 : Mem 64),
                  (cell64 stepPtr 0#64 ⋆ Eq (hs.At hsPtr) ⋆ R) m1 →
                  recvRecSpec (hsPtr, hs.read_buf, rlen, dst, stepPtr, remCap, ()) m1
                    (fun (rc, ()) m2 =>
                      consumeSpec (hsPtr, rlen, ()) m2
                        (fun () m3 =>
                          ∃ (stepOut : BitVec 64) (R3 : Mem 64 → Prop),
                            (cell64 stepPtr stepOut ⋆ R3) m3 ∧
                            let total' :=
                              if stepOut.ule remCap then totalOut + stepOut else totalOut
                            if rc.slt 0#32 then
                              ∃ (curOut : BitVec 64) (R4 : Mem 64 → Prop),
                                (cell64 stepPtr stepOut ⋆ cell64 outRecLenPtr curOut ⋆ R4) m3 ∧
                                ∀ m4, (cell64 outRecLenPtr total' ⋆ R4) m4 → Q (rc, ()) m4
                            else
                              ∀ m4, R3 m4 →
                                clientFeedLoopInv ro failEmitSpec recvRecSpec consumeSpec
                                  hsPtr outRecPtr outRecLenPtr outCap Q n total' m4)
                        (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False)

/-- Direct compositional specification of `bssl_tls13_client_feed_bytes_m7b(hs, data, data_len,
out_rec, out_rec_len, out_cap)`: buffers incoming wire bytes into `hs.read_buf`, drains complete
TLS records through `bssl_tls13_client_recv_record_cap` with explicit `out_cap` tracking, and
handles overflow/abort paths. -/
def bsslTls13ClientFeedBytesM7bSpec (ro : RoState)
    (failEmitSpec : Spec [i64, i32, i64, i64, i64, i8] [i32])
    (recvRecSpec : Spec [i64, i64, i64, i64, i64, i64] [i32])
    (consumeSpec : Spec [i64, i64] []) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, dataPtr, dataLen, outRecPtr, outRecLenPtr, outCap, ()) m Q _ =>
    if outRecLenPtr = 0#64 then
      Q (-80#32, ()) m
    else
      ∃ (oldOut : BitVec 64) (R0 : Mem 64 → Prop),
        (cell64 outRecLenPtr oldOut ⋆ R0) m ∧
        ∀ m0, (cell64 outRecLenPtr 0#64 ⋆ R0) m0 →
          if hsPtr = 0#64 then
            Q (-80#32, ()) m0
          else
            ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
              (Eq (hs.At hsPtr) ⋆ R) m0 ∧
              if hs.dead ≠ 0#8 ∨ hs.state = 255#32 ∨ hs.read_buf = 0#64 ∨
                 hs.read_buf_cap.ult 5#64 ∨ (dataLen ≠ 0#64 ∧ dataPtr = 0#64) then
                Q (-80#32, ()) m0
              else if (hs.read_buf_cap - hs.read_buf_len).ult dataLen then
                let ap : BitVec 8 := if hs.write_aead.ctx.aead = 0#64 then 1#8 else 0#8
                failEmitSpec (hsPtr, 22#32, outRecPtr, outRecLenPtr, outCap, ap, ()) m0
                  Q (fun _ _ _ _ => False)
              else if dataLen ≠ 0#64 then
                bsslMemcpyU8Spec ro (hs.read_buf + hs.read_buf_len, dataPtr, dataLen, ()) m0
                  (fun () m1 =>
                    ∃ (hs1 : SSL_HANDSHAKE) (R1 : Mem 64 → Prop),
                      (Eq (hs1.At hsPtr) ⋆ R1) m1 ∧
                      let hs2 := { hs1 with read_buf_len := hs1.read_buf_len + dataLen }
                      ∀ m2, (Eq (hs2.At hsPtr) ⋆ R1) m2 →
                        ∃ n, clientFeedLoopInv ro failEmitSpec recvRecSpec consumeSpec
                          hsPtr outRecPtr outRecLenPtr outCap Q n 0#64 m2)
                  (fun _ _ _ _ => False)
              else
                ∃ n, clientFeedLoopInv ro failEmitSpec recvRecSpec consumeSpec
                  hsPtr outRecPtr outRecLenPtr outCap Q n 0#64 m0

end

end LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
