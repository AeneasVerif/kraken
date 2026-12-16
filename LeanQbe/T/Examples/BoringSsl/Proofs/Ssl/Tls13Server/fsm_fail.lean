/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `fsm_fail` (`Proofs.Ssl.Tls13Server.fsm_fail`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem ctx_split_hs' (ctxPtr : BitVec 64) (ctx : SSL_SERVER_CTX) :
    Eq (ctx.At ctxPtr) =
      (Eq (ctx.hs.At ctxPtr) ⋆ Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64))) := by
  change bytes ctxPtr ctx.toBytes = _
  rw [bytes_split_n ctxPtr ctx.toBytes 2752 (by simp [SSL_SERVER_CTX.toBytes_length])
    (by simp [SSL_SERVER_CTX.toBytes_length])]
  have hhs : ctx.toBytes.take 2752 = ctx.hs.toBytes := by
    simpa using SSL_SERVER_CTX.slice_hs ctx
  rw [hhs]; rfl

private theorem ctx_repack_hs' (ctxPtr : BitVec 64) (ctx : SSL_SERVER_CTX) (hs' : SSL_HANDSHAKE) :
    (Eq (hs'.At ctxPtr) ⋆ Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64))) =
      Eq ((ctx.set_hs hs').At ctxPtr) := by
  rw [ctx_split_hs' ctxPtr (ctx.set_hs hs')]
  have h1 : (ctx.set_hs hs').hs = hs' := rfl
  have h2 : (ctx.set_hs hs').toBytes.drop 2752 = ctx.toBytes.drop 2752 := by
    rw [← SSL_SERVER_CTX.set_hs_toBytes]
    simp [SSL_HANDSHAKE.toBytes_length]
  rw [h1, h2]

public theorem fsm_fail_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFC : Γ.Has "bssl_tls13_fail_closed" (bsslTls13FailClosedSpec ro)) :
    ∀ xs m Q X, fsmFailSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ fsm_fail_body xs m Q X := by
  rintro ⟨ctxPtr, alert, ⟨⟩⟩ m Q X ⟨ctx, trBuf, R, hCtxNN, hTrWf, hVtab, hm, hQ⟩
  dsimp only at hQ
  have hSplit := ctx_split_hs' ctxPtr ctx
  rw [hSplit] at hm
  dsimp only [Func.wpRoInd, fsm_fail_body]
  by_cases hbuf : ctx.hs.transcript.buffer ≠ 0#64 ∧ ctx.hs.transcript.buffer_len ≠ 0#64
  · rcases hTrWf with h0 | ⟨_, hle, hmax⟩
    · exact absurd h0 hbuf.1
    rw [TrBufMem, ite_eq_right hbuf.1] at hm
    have htrSp := bytes_split_n ctx.hs.transcript.buffer trBuf
      ctx.hs.transcript.buffer_len.toNat hle (by omega)
    change (Eq (ctx.hs.At ctxPtr) ⋆ Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆
      bytes ctx.hs.transcript.buffer trBuf ⋆ R) m at hm
    rw [htrSp] at hm
    have hreg : (Eq (ctx.hs.At ctxPtr) ⋆
        region ctx.hs.transcript.buffer ctx.hs.transcript.buffer_len.toNat ⋆
        (Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆
          bytes (ctx.hs.transcript.buffer + BitVec.ofNat 64 ctx.hs.transcript.buffer_len.toNat)
            (trBuf.drop ctx.hs.transcript.buffer_len.toNat) ⋆ R)) m := by
      have htkL : (trBuf.take ctx.hs.transcript.buffer_len.toNat).length =
          ctx.hs.transcript.buffer_len.toNat := List.length_take_of_le hle
      framecalc using hm
    sym =>
      fsteps_nogrp
      ftactic =>
        refine ⟨fun _ m1 =>
            (Eq ((hsFailClosed ctx.hs alert).At ctxPtr) ⋆
              Eq ((List.replicate ctx.hs.transcript.buffer_len.toNat 0).At
                ctx.hs.transcript.buffer) ⋆
              Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆
              bytes (ctx.hs.transcript.buffer + BitVec.ofNat 64 ctx.hs.transcript.buffer_len.toNat)
                (trBuf.drop ctx.hs.transcript.buffer_len.toNat) ⋆ R) m1,
          X, hFC _ m _ X ?_, fun ⟨⟩ m1 hm1 => ?_, fun _ _ _ _ h => h⟩
        · dsimp only [vals, Arg.val, bsslTls13FailClosedSpec]
          rw [ite_eq_right hCtxNN]
          refine ⟨ctx.hs, Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆
            bytes (ctx.hs.transcript.buffer + BitVec.ofNat 64 ctx.hs.transcript.buffer_len.toNat)
              (trBuf.drop ctx.hs.transcript.buffer_len.toNat) ⋆ R, hVtab.1, hVtab.2, ?_⟩
          rw [ite_eq_left hbuf]
          exact ⟨hreg, fun m' hm' => by fperm hm'⟩
        · dsimp only at hm1
          have hmCtx : (Eq ((ctx.set_hs (hsFailClosed ctx.hs alert)).At ctxPtr) ⋆
              TrBufMem ctx.hs.transcript
                (List.replicate ctx.hs.transcript.buffer_len.toNat 0 ++
                  trBuf.drop ctx.hs.transcript.buffer_len.toNat) ⋆ R) m1 := by
            rw [TrBufMem, ite_eq_right hbuf.1, ← ctx_repack_hs']
            have hrep : bytes ctx.hs.transcript.buffer
                (List.replicate ctx.hs.transcript.buffer_len.toNat 0 ++
                  trBuf.drop ctx.hs.transcript.buffer_len.toNat) =
                (bytes ctx.hs.transcript.buffer
                  (List.replicate ctx.hs.transcript.buffer_len.toNat 0) ⋆
                 bytes (ctx.hs.transcript.buffer +
                    BitVec.ofNat 64 ctx.hs.transcript.buffer_len.toNat)
                  (trBuf.drop ctx.hs.transcript.buffer_len.toNat)) := by
              rw [← bytes_append_eq _ _ _ (by simp [List.length_drop]; omega),
                List.length_replicate]
            change (_ ⋆ bytes ctx.hs.transcript.buffer _ ⋆ R) m1
            rw [hrep]; framecalc using hm1
          sym =>
            fsteps_nogrp
            tactic =>
              rw [ite_eq_left hbuf]
              dsimp only [srvCtxFailClosed]; framecalc
  · sym =>
      fsteps_nogrp
      ftactic =>
        refine ⟨fun _ m1 =>
            (Eq ((hsFailClosed ctx.hs alert).At ctxPtr) ⋆
              Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆
              TrBufMem ctx.hs.transcript trBuf ⋆ R) m1,
          X, hFC _ m _ X ?_, fun ⟨⟩ m1 hm1 => ?_, fun _ _ _ _ h => h⟩
        · dsimp only [vals, Arg.val, bsslTls13FailClosedSpec]
          rw [ite_eq_right hCtxNN]
          refine ⟨ctx.hs, Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆
            TrBufMem ctx.hs.transcript trBuf ⋆ R, hVtab.1, hVtab.2, ?_⟩
          rw [ite_eq_right hbuf]
          exact ⟨by fperm hm, fun m' hm' => by fperm hm'⟩
        · dsimp only at hm1
          have hmCtx : (Eq ((ctx.set_hs (hsFailClosed ctx.hs alert)).At ctxPtr) ⋆
              TrBufMem ctx.hs.transcript trBuf ⋆ R) m1 := by
            rw [← ctx_repack_hs']; framecalc using hm1
          sym =>
            fsteps_nogrp
            tactic =>
              rw [ite_eq_right hbuf]
              dsimp only [srvCtxFailClosed]; framecalc

#assert_std3 fsm_fail_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server
