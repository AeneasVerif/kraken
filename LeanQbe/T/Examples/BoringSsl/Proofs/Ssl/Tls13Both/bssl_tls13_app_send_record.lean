/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `bssl_tls13_app_send_record` (`Proofs.Ssl.Tls13Both`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-- Unified WP soundness proof of `bssl_tls13_app_send_record` against
`bsslTls13AppSendRecordSpec ro`. -/
public theorem bssl_tls13_app_send_record_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSeal : Γ.Has "bssl_tls_seal_record" (bsslTlsSealRecordSpec ro))
    (hCwFail : Γ.Has "cw_fail" (cwFailSpec ro)) :
    ∀ a m Q X, bsslTls13AppSendRecordSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_app_send_record_body a m Q X := by
  rintro ⟨hsPtr, ptPtr, ptLen, outRecPtr, outLenPtr, ⟨⟩⟩ m Q X ⟨hs, R0, hm0, hcont⟩
  obtain ⟨v0, hc0⟩ := region_to_cell64 (by fperm hm0 : (region outLenPtr 8 ⋆ _) m)
  clear hm0
  unfold Func.wpRoInd bssl_tls13_app_send_record_body
  by_cases hdead : hs.dead ≠ 0#8 ∨ hs.state ≠ 14#32
  · rcases hdead with hd | hst
    · have := (bv8_zext32_ne_zero _).mpr hd
      sym => fsteps_nogrp; tactic =>
        have h1 := hcont _ (by fperm ‹(cell64 outLenPtr 0#64 ⋆ (Eq (hs.toBytes.At hsPtr) ⋆ R0)) _›)
        rw [ite_eq_left (Or.inl hd)] at h1; exact h1
    · sym => fsteps_nogrp; all_goals tactic =>
        have h1 := hcont _ (by fperm ‹(cell64 outLenPtr 0#64 ⋆ (Eq (hs.toBytes.At hsPtr) ⋆ R0)) _›)
        rw [ite_eq_left (Or.inr hst)] at h1; exact h1
  · simp only [not_or, Classical.not_not] at hdead
    obtain ⟨hd0, hst14⟩ := hdead
    sym => fsteps_nogrp; ftactic =>
      rename_i m1 hm1 _
      have h1 := hcont m1 (by fperm hm1)
      rw [ite_eq_right (by simp [hd0, hst14])] at h1
      by_cases h80 : hsPtr + 904#64 = 0#64 ∨ outRecPtr = 0#64 ∨ outLenPtr = 0#64 ∨
          (ptPtr = 0#64 ∧ ptLen ≠ 0#64) ∨ hs.write_aead.seq = 0xffffffffffffffff#64 ∨
          hs.write_aead.ctx.aead = 0#64
      · rw [ite_eq_left h80] at h1
        by_cases hnull : hsPtr + 904#64 = 0#64 ∨ outRecPtr = 0#64 ∨ outLenPtr = 0#64 ∨
            (ptPtr = 0#64 ∧ ptLen ≠ 0#64)
        · refine wpRoInd_call_m hSeal ?_
          dsimp only [vals, Arg.val, bsslTlsSealRecordSpec]
          rw [show (904 : BitVec 64) = 904#64 from rfl, ite_eq_left hnull]
          sym => fsteps_nogrp; ftactic =>
            exact wpRoInd_call_post hCwFail h1 fun r m' hr => hr
        · refine wpRoInd_call_m hSeal ?_
          dsimp only [vals, Arg.val, bsslTlsSealRecordSpec]
          rw [show (904 : BitVec 64) = 904#64 from rfl, ite_eq_right hnull]
          have hbad2 : hs.write_aead.seq = 0xffffffffffffffff#64 ∨
              hs.write_aead.ctx.aead = 0#64 := by
            simp only [not_or] at hnull
            rcases h80 with h | h | h | h | h | h
            · exact absurd h hnull.1
            · exact absurd h hnull.2.1
            · exact absurd h hnull.2.2.1
            · exact absurd h hnull.2.2.2
            · exact Or.inl h
            · exact Or.inr h
          have hfWa := sep_slice_focus hsPtr hs.toBytes 2752 904 608
            (cell64 outLenPtr 0#64 ⋆ R0) _
            (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) (by fperm hm1)
          rw [SSL_HANDSHAKE.slice_write_aead] at hfWa
          refine ⟨hs.write_aead, _,
            by simpa [show (BitVec.ofNat 64 904 : BitVec 64) = 904#64 from rfl] using hfWa, ?_⟩
          rw [ite_eq_left (by rcases hbad2 with h | h <;> simp [h])]
          sym => fsteps_nogrp; ftactic =>
            exact wpRoInd_call_post hCwFail h1 fun r m' hr => hr
      · rw [ite_eq_right h80] at h1
        simp only [not_or] at h80
        obtain ⟨hwaNe, houtNe, holNe, hptGuard, hseqNe, haeadNe⟩ := h80
        by_cases hovf : 16384 < ptLen.toNat
        · rw [ite_eq_left hovf] at h1
          refine wpRoInd_call_m hSeal ?_
          dsimp only [vals, Arg.val, bsslTlsSealRecordSpec]
          rw [show (904 : BitVec 64) = 904#64 from rfl,
            ite_eq_right (by simp [hwaNe, houtNe, holNe, hptGuard])]
          have hfWa0 := sep_slice_focus hsPtr hs.toBytes 2752 904 608
            (cell64 outLenPtr 0#64 ⋆ R0) _
            (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) (by fperm hm1)
          rw [SSL_HANDSHAKE.slice_write_aead] at hfWa0
          refine ⟨hs.write_aead, _,
            by simpa [show (BitVec.ofNat 64 904 : BitVec 64) = 904#64 from rfl] using hfWa0, ?_⟩
          rw [ite_eq_right (by simp [hseqNe, haeadNe]), ite_eq_left (Or.inl hovf)]
          sym => fsteps_nogrp; ftactic =>
            exact wpRoInd_call_post hCwFail h1 fun r m' hr => hr
        · rw [ite_eq_right hovf] at h1
          have htotEq : 5 + (ptLen.toNat + 1 + 0) + 16 = ptLen.toNat + 22 := by omega
          by_cases halias : recBuffersAlias ptPtr ptLen outRecPtr
              (BitVec.ofNat 64 (ptLen.toNat + 22))
          · rw [ite_eq_left halias] at h1
            refine wpRoInd_call_m hSeal ?_
            dsimp only [vals, Arg.val, bsslTlsSealRecordSpec]
            rw [show (904 : BitVec 64) = 904#64 from rfl,
              show ((23 : BitVec 64) >>> 8).toNat = 0 from by decide,
              ite_eq_right (by simp [hwaNe, houtNe, holNe, hptGuard])]
            have hfWa0 := sep_slice_focus hsPtr hs.toBytes 2752 904 608
              (cell64 outLenPtr 0#64 ⋆ R0) _
              (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) (by fperm hm1)
            rw [SSL_HANDSHAKE.slice_write_aead] at hfWa0
            refine ⟨hs.write_aead, _,
              by simpa [show (BitVec.ofNat 64 904 : BitVec 64) = 904#64 from rfl] using hfWa0, ?_⟩
            rw [ite_eq_right (by simp [hseqNe, haeadNe]), ite_eq_right (by simp [hovf]),
              ite_eq_left (by simpa [htotEq] using halias)]
            sym => fsteps_nogrp; ftactic =>
              exact wpRoInd_call_post hCwFail h1 fun r m' hr => hr
          · rw [ite_eq_right halias] at h1
            rcases h1 with ⟨c, keys, ptBs, R, _, hinv, hdisj1, hvt, hptL, hm1', hfr, hseal⟩
            refine wpRoInd_call_m hSeal ?_
            dsimp only [vals, Arg.val, bsslTlsSealRecordSpec]
            rw [show (904 : BitVec 64) = 904#64 from rfl,
              show UInt8.ofBitVec (BitVec.setWidth 8 ((23 : BitVec 64) &&& 255#64)) = 23 from
                by decide,
              show ((23 : BitVec 64) >>> 8).toNat = 0 from by decide,
              ite_eq_right (by simp [hwaNe, houtNe, holNe, hptGuard])]
            have hfWa := sep_slice_focus hsPtr hs.toBytes 2752 904 608
              (region outRecPtr (ptLen.toNat + 22) ⋆ cell64 outLenPtr 0#64 ⋆ R) m1
              (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) (by fperm hm1')
            rw [SSL_HANDSHAKE.slice_write_aead] at hfWa
            refine ⟨hs.write_aead, _,
              by simpa [show (BitVec.ofNat 64 904 : BitVec 64) = 904#64 from rfl] using hfWa, ?_⟩
            rw [ite_eq_right (by simp [hseqNe, haeadNe]), ite_eq_right (by simp [hovf]),
              ite_eq_right (by simpa [htotEq] using halias)]
            have hfReg : (Eq (hs.write_aead.At (hsPtr + 904#64)) ⋆
                region outRecPtr (ptLen.toNat + 22) ⋆ region outLenPtr 8 ⋆
                (Eq ((hs.toBytes.drop (904 + 608)).At (hsPtr + 904#64 + 608#64)) ⋆
                  Eq ((hs.toBytes.take 904).At hsPtr) ⋆ R)) m1 := by
              have hc := cell64_to_region_sep (by fperm hfWa : (cell64 outLenPtr 0#64 ⋆ _) m1)
              simpa [show (BitVec.ofNat 64 904 : BitVec 64) = 904#64 from rfl] using
                (by fperm hc : (Eq (hs.write_aead.At (hsPtr + BitVec.ofNat 64 904)) ⋆
                  region outRecPtr (ptLen.toNat + 22) ⋆ region outLenPtr 8 ⋆ _) m1)
            have hfrLift : FrameBytesReadable ro m1
                (Eq ((hs.toBytes.drop (904 + 608)).At (hsPtr + 904#64 + 608#64)) ⋆
                  Eq ((hs.toBytes.take 904).At hsPtr) ⋆ R) ptPtr ptBs := by
              rcases hfr with hRam | hRo
              · left; intro mr hmr
                have hsp : (R ⋆ (Eq ((hs.toBytes.drop (904 + 608)).At (hsPtr + 904#64 + 608#64)) ⋆
                    Eq ((hs.toBytes.take 904).At hsPtr))) mr := by fperm hmr
                rcases sep_iff.mp hsp with ⟨mR, mRest, hu, hd, hR, _⟩
                obtain ⟨R', hR'⟩ := hRam mR hR
                exact ⟨R' ⋆ Eq mRest, by
                  have := sep_iff.mpr ⟨mR, mRest, hu, hd, hR', rfl⟩; fperm this⟩
              · exact Or.inr hRo
            refine ⟨c, keys, ptBs, _, hinv, hdisj1, hvt, hptL,
              by simpa [htotEq] using hfReg, hfrLift, ?_⟩
            cases hsRes : tlsRecordSealBssl c keys (UInt64.ofBitVec hs.write_aead.seq)
                ptBs 23 0 with
            | error e => rw [hsRes] at hseal; exact hseal
            | ok sealedRec =>
              rw [hsRes] at hseal
              intro m2 hm2
              rw [htotEq] at hm2
              have hrHs := sep_slice_repack hsPtr hs.toBytes
                (hs.write_aead.set_seq (hs.write_aead.seq + 1#64)).toBytes
                (hs.set_write_aead (hs.write_aead.set_seq (hs.write_aead.seq + 1#64))).toBytes
                2752 904 608
                (Eq (sealedRec.At outRecPtr) ⋆
                  cell64 outLenPtr (BitVec.ofNat 64 (ptLen.toNat + 22)) ⋆ R) m2
                (SSL_HANDSHAKE.toBytes_length hs) (SSL_AEAD_CTX.toBytes_length _) (by decide)
                (by decide) (SSL_HANDSHAKE.set_write_aead_toBytes _ _)
                (by simpa [show (BitVec.ofNat 64 904 : BitVec 64) = 904#64 from rfl] using
                  (by fperm hm2 : (Eq ((hs.write_aead.set_seq (hs.write_aead.seq + 1#64)).At
                    (hsPtr + 904#64)) ⋆ _) m2))
              clear hm1 hm1' hfWa hfReg hm2
              sym => fsteps_nogrp; tactic =>
                rename_i m' hm'
                fperm hm'

#assert_std3 bssl_tls13_app_send_record_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both
