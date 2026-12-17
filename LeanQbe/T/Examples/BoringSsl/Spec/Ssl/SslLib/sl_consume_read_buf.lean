/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Examples.BoringSsl.Src.Header

/-!
# Specification of `sl_consume_read_buf` (`Spec.Ssl.SslLib.sl_consume_read_buf`)

Pure `[P-Spec]` specification module (`0` theorems, `0` `meta import`, `0` `Proof*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib

@[expose] public section

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Src

/-- Direct memory-level specification of `sl_consume_read_buf(hs, n)`
(`ssl/ssl_buffer.cc:Consume`): left-shifts `rem = hs.read_buf_len - n` unread bytes in
`hs.read_buf` to offset `0` and updates `hs.read_buf_len := rem`. -/
def slConsumeReadBufSpec : Spec [i64, i64] [] :=
  fun (hsPtr, n, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (rbBs : List UInt8) (R : Mem 64 → Prop),
      n.toNat ≤ hs.read_buf_len.toNat ∧
      hs.read_buf_len.toNat ≤ rbBs.length ∧
      rbBs.length < 2 ^ 64 ∧
      (Eq (hs.At hsPtr) ⋆ Eq (rbBs.At hs.read_buf) ⋆ R) m ∧
      let rem := hs.read_buf_len.toNat - n.toNat
      let rbBs' := (rbBs.drop n.toNat).take rem ++ rbBs.drop rem
      let hs' := { hs with read_buf_len := hs.read_buf_len - n }
      ∀ m', (Eq (hs'.At hsPtr) ⋆ Eq (rbBs'.At hs.read_buf) ⋆ R) m' → Q () m'

end

end LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
