/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Examples.BoringSsl.Src.Header
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b

/-!
# Specification of `ssl_flush_write_buf` (`Spec.Ssl.SslLib.ssl_flush_write_buf`)

Pure `[P-Spec]` specification module (`0` theorems, `0` `meta import`, `0` `Proof*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib

@[expose] public section

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b

/-- `Ψ` indirect-call dispatch invariant for `BIO_METHOD.bwrite` and `BIO_METHOD.bwrite_ex`
pointers stored in `.data.rel.ro` (`ro.mem`). -/
def BioWriteDispatch (ro : RoState) (Ψ : CodeSpecEnv)
    (bwriteSpec : Spec [i64, i64, i32] [i32])
    (bwriteExSpec : Spec [i64, i64, i64, i64] [i32]) : Prop :=
  ∀ (methPtr : BitVec 64) (bm : BIO_METHOD) (R_ro : Mem 64 → Prop),
    (Eq (bm.At methPtr) ⋆ R_ro) ro.mem →
    (bm.bwrite ≠ 0#64 →
      ∀ xs m Q X, bwriteSpec xs m Q X → Ψ bm.bwrite [i64, i64, i32] [i32] xs m Q X) ∧
    (bm.bwrite_ex ≠ 0#64 →
      ∀ xs m Q X, bwriteExSpec xs m Q X → Ψ bm.bwrite_ex [i64, i64, i64, i64] [i32] xs m Q X)

/-- Fuel-indexed loop invariant for `ssl_flush_write_buf`'s `wbio->method->bwrite`/`bwrite_ex`
drain loop (`ssl/ssl_buffer.cc:tls_write_buffer_flush`). -/
def sslFlushLoopInv (ro : RoState)
    (bwriteSpec : Spec [i64, i64, i32] [i32])
    (bwriteExSpec : Spec [i64, i64, i64, i64] [i32])
    (sslPtr : BitVec 64) (Q : Post [i32]) : Nat → Mem 64 → Prop
  | 0, m =>
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        ssl.write_buf_len.ule ssl.write_buf_off ∧
        (Eq (ssl.At sslPtr) ⋆ R) m ∧
        let sslDone := { ssl with write_buf_off := 0#64, write_buf_len := 0#64 }
        ∀ m', (Eq (sslDone.At sslPtr) ⋆ R) m' → Q (1#32, ()) m'
  | n + 1, m =>
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        (Eq (ssl.At sslPtr) ⋆ R) m ∧
        if ssl.write_buf_len.ule ssl.write_buf_off then
          let sslDone := { ssl with write_buf_off := 0#64, write_buf_len := 0#64 }
          ∀ m', (Eq (sslDone.At sslPtr) ⋆ R) m' → Q (1#32, ()) m'
        else
          ∃ (bio : BSSL_BIO) (bm : BIO_METHOD) (R1 R_ro : Mem 64 → Prop),
            m.inter ro.mem = ∅ ∧ (Eq (bm.At bio.method) ⋆ R_ro) ro.mem ∧
            (Eq (ssl.At sslPtr) ⋆ Eq (bio.At ssl.wbio) ⋆ R1) m ∧
            let rem := ssl.write_buf_len - ssl.write_buf_off
            let chunk : BitVec 32 :=
              if (2147483647#64 : BitVec 64).ult rem then 2147483647#32
              else BitVec.setWidth 32 rem
            let src := ssl.write_buf + ssl.write_buf_off
            let postW : BitVec 32 → Mem 64 → Prop := fun w m2 =>
              if w.sle 0#32 then
                ∃ (ssl2 : BSSL_SSL) (R2 : Mem 64 → Prop),
                  (Eq (ssl2.At sslPtr) ⋆ R2) m2 ∧
                  ∀ m3, (Eq (({ ssl2 with rwstate := 3#32 }).At sslPtr) ⋆ R2) m3 →
                    Q (-1#32, ()) m3
              else
                let wn0 := BitVec.signExtend 64 w
                let wn := if rem.ult wn0 then rem else wn0
                ∃ (ssl2 : BSSL_SSL) (bio2 : BSSL_BIO) (R2 : Mem 64 → Prop),
                  (Eq (ssl2.At sslPtr) ⋆ Eq (bio2.At ssl2.wbio) ⋆ R2) m2 ∧
                  let ssl3 := { ssl2 with write_buf_off := ssl2.write_buf_off + wn }
                  let bio3 := { bio2 with num_write := bio2.num_write + wn }
                  ∀ m3, (Eq (ssl3.At sslPtr) ⋆ Eq (bio3.At ssl2.wbio) ⋆ R2) m3 →
                    sslFlushLoopInv ro bwriteSpec bwriteExSpec sslPtr Q n m3
            if bm.bwrite ≠ 0#64 then
              bwriteSpec (ssl.wbio, src, chunk, ()) m
                (fun (w, ()) m2 => postW w m2) (fun _ _ _ _ => False)
            else
              bm.bwrite_ex ≠ 0#64 ∧
              ∀ (wrPtr : BitVec 64) (m1 : Mem 64),
                (cell64 wrPtr 0#64 ⋆ Eq (ssl.At sslPtr) ⋆ Eq (bio.At ssl.wbio) ⋆ R1) m1 →
                bwriteExSpec (ssl.wbio, src, BitVec.signExtend 64 chunk, wrPtr, ()) m1
                  (fun (ok, ()) m2 =>
                    ∃ (wr : BitVec 64) (R2 : Mem 64 → Prop),
                      (cell64 wrPtr wr ⋆ R2) m2 ∧
                      let w : BitVec 32 :=
                        if ok ≠ 0#32 ∧ (0#64 : BitVec 64).ult wr then BitVec.setWidth 32 wr
                        else -1#32
                      ∀ m2', R2 m2' → postW w m2')
                  (fun _ _ _ _ => False)

/-- Direct compositional specification of `ssl_flush_write_buf(ssl)`
(`ssl/ssl_buffer.cc:tls_write_buffer_flush`): drains `[write_buf_off, write_buf_len)` to `wbio` via
`bwrite` or `bwrite_ex`, handling empty buffer, missing `wbio`/method, `WANT_WRITE` pause, and full
reset on completion. -/
def sslFlushWriteBufSpec (ro : RoState)
    (bwriteSpec : Spec [i64, i64, i32] [i32])
    (bwriteExSpec : Spec [i64, i64, i64, i64] [i32]) : Spec [i64] [i32] :=
  fun (sslPtr, ()) m Q _ =>
    ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
      (Eq (ssl.At sslPtr) ⋆ R) m ∧
      if ssl.write_buf_len.ule ssl.write_buf_off then
        let sslDone := { ssl with write_buf_off := 0#64, write_buf_len := 0#64 }
        ∀ m', (Eq (sslDone.At sslPtr) ⋆ R) m' → Q (1#32, ()) m'
      else if ssl.wbio = 0#64 then
        ∀ m', (Eq (({ ssl with err_code := 80#32 }).At sslPtr) ⋆ R) m' → Q (-1#32, ()) m'
      else
        ∃ (bio : BSSL_BIO) (R1 : Mem 64 → Prop),
          (Eq (ssl.At sslPtr) ⋆ Eq (bio.At ssl.wbio) ⋆ R1) m ∧
          if bio.method = 0#64 then
            ∀ m', (Eq (({ ssl with err_code := 80#32 }).At sslPtr) ⋆
              Eq (bio.At ssl.wbio) ⋆ R1) m' → Q (-1#32, ()) m'
          else
            ∃ (bm : BIO_METHOD) (R_ro : Mem 64 → Prop),
              m.inter ro.mem = ∅ ∧ (Eq (bm.At bio.method) ⋆ R_ro) ro.mem ∧
              if bm.bwrite = 0#64 ∧ bm.bwrite_ex = 0#64 then
                ∀ m', (Eq (({ ssl with err_code := 80#32 }).At sslPtr) ⋆
                  Eq (bio.At ssl.wbio) ⋆ R1) m' → Q (-1#32, ()) m'
              else
                ∃ n, sslFlushLoopInv ro bwriteSpec bwriteExSpec sslPtr Q n m

end

end LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
