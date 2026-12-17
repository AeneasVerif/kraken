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
# Specification of `ssl_fill_read_buf` (`Spec.Ssl.SslLib.ssl_fill_read_buf`)

Pure `[P-Spec]` specification module (`0` theorems, `0` `meta import`, `0` `Proof*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib

@[expose] public section

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b

/-- `Ψ` indirect-call dispatch invariant for `BIO_METHOD.bread` pointers stored in `.data.rel.ro`
(`ro.mem`). -/
def BioReadDispatch (ro : RoState) (Ψ : CodeSpecEnv)
    (breadSpec : Spec [i64, i64, i32] [i32]) : Prop :=
  ∀ (methPtr : BitVec 64) (bm : BIO_METHOD) (R_ro : Mem 64 → Prop),
    (Eq (bm.At methPtr) ⋆ R_ro) ro.mem →
    bm.bread ≠ 0#64 →
    ∀ xs m Q X, breadSpec xs m Q X → Ψ bm.bread [i64, i64, i32] [i32] xs m Q X

/-- Fuel-indexed loop invariant for `ssl_fill_read_buf`'s `rbio->method->bread` fill loop
(`ssl/ssl_buffer.cc:tls_read_buffer_extend_to`). -/
def sslFillLoopInv (ro : RoState) (breadSpec : Spec [i64, i64, i32] [i32])
    (sslPtr target : BitVec 64) (Q : Post [i32]) : Nat → Mem 64 → Prop
  | 0, m =>
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        target.ule ssl.srv.hs.read_buf_len ∧
        (Eq (ssl.At sslPtr) ⋆ R) m ∧
        Q (1#32, ()) m
  | n + 1, m =>
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        (Eq (ssl.At sslPtr) ⋆ R) m ∧
        if target.ule ssl.srv.hs.read_buf_len then
          Q (1#32, ()) m
        else
          ∃ (bio : BSSL_BIO) (bm : BIO_METHOD) (R1 R_ro : Mem 64 → Prop),
            m.inter ro.mem = ∅ ∧ (Eq (bm.At bio.method) ⋆ R_ro) ro.mem ∧
            bm.bread ≠ 0#64 ∧
            (Eq (ssl.At sslPtr) ⋆ Eq (bio.At ssl.rbio) ⋆ R1) m ∧
            let need := target - ssl.srv.hs.read_buf_len
            let ask : BitVec 32 :=
              if (2147483647#64 : BitVec 64).ult need then 2147483647#32
              else BitVec.setWidth 32 need
            let dst := ssl.srv.hs.read_buf + ssl.srv.hs.read_buf_len
            breadSpec (ssl.rbio, dst, ask, ()) m
              (fun (r, ()) m2 =>
                if r = 0#32 then
                  Q (0#32, ()) m2
                else if r.slt 0#32 then
                  ∃ (ssl2 : BSSL_SSL) (R2 : Mem 64 → Prop),
                    (Eq (ssl2.At sslPtr) ⋆ R2) m2 ∧
                    ∀ m3, (Eq (({ ssl2 with rwstate := 2#32 }).At sslPtr) ⋆ R2) m3 →
                      Q (-1#32, ()) m3
                else
                  let rn0 := BitVec.signExtend 64 r
                  let rn := if need.ult rn0 then need else rn0
                  ∃ (ssl2 : BSSL_SSL) (bio2 : BSSL_BIO) (R2 : Mem 64 → Prop),
                    (Eq (ssl2.At sslPtr) ⋆ Eq (bio2.At ssl2.rbio) ⋆ R2) m2 ∧
                    let hs3 := { ssl2.srv.hs with
                      read_buf_len := ssl2.srv.hs.read_buf_len + rn }
                    let ssl3 := { ssl2 with srv := { ssl2.srv with hs := hs3 } }
                    let bio3 := { bio2 with num_read := bio2.num_read + rn }
                    ∀ m3, (Eq (ssl3.At sslPtr) ⋆ Eq (bio3.At ssl2.rbio) ⋆ R2) m3 →
                      sslFillLoopInv ro breadSpec sslPtr target Q n m3)
              (fun _ _ _ _ => False)

/-- Direct compositional specification of `ssl_fill_read_buf(ssl, target)`
(`ssl/ssl_buffer.cc:tls_read_buffer_extend_to`): extends `ssl->srv.hs.read_buf` to at least
`target` bytes via `rbio->method->bread`, handling capacity/null checks, already-satisfied fast
path, EOF (`0`), `WANT_READ` (`-1`), and partial reads. -/
def sslFillReadBufSpec (ro : RoState)
    (breadSpec : Spec [i64, i64, i32] [i32]) : Spec [i64, i64] [i32] :=
  fun (sslPtr, target, ()) m Q _ =>
    ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
      (Eq (ssl.At sslPtr) ⋆ R) m ∧
      if ssl.srv.hs.read_buf = 0#64 ∨ ssl.srv.hs.read_buf_cap.ult target then
        ∀ m', (Eq (({ ssl with err_code := 80#32 }).At sslPtr) ⋆ R) m' → Q (-1#32, ()) m'
      else if target.ule ssl.srv.hs.read_buf_len then
        Q (1#32, ()) m
      else if ssl.rbio = 0#64 then
        ∀ m', (Eq (({ ssl with err_code := 80#32 }).At sslPtr) ⋆ R) m' → Q (-1#32, ()) m'
      else
        ∃ (bio : BSSL_BIO) (R1 : Mem 64 → Prop),
          (Eq (ssl.At sslPtr) ⋆ Eq (bio.At ssl.rbio) ⋆ R1) m ∧
          if bio.method = 0#64 then
            ∀ m', (Eq (({ ssl with err_code := 80#32 }).At sslPtr) ⋆
              Eq (bio.At ssl.rbio) ⋆ R1) m' → Q (-1#32, ()) m'
          else
            ∃ (bm : BIO_METHOD) (R_ro : Mem 64 → Prop),
              m.inter ro.mem = ∅ ∧ (Eq (bm.At bio.method) ⋆ R_ro) ro.mem ∧
              if bm.bread = 0#64 then
                ∀ m', (Eq (({ ssl with err_code := 80#32 }).At sslPtr) ⋆
                  Eq (bio.At ssl.rbio) ⋆ R1) m' → Q (-1#32, ()) m'
              else
                ∃ n, sslFillLoopInv ro breadSpec sslPtr target Q n m

end

end LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
