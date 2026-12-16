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
# FrameCalc V2.9 WP Proof of `bssl_tls13_close_notify` (`Proofs.Ssl.Tls13Both`)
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

/-- Unified WP soundness proof of `bssl_tls13_close_notify` against
`bsslTls13CloseNotifySpec ro`. -/
public theorem bssl_tls13_close_notify_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSeal : Γ.Has "bssl_tls_seal_record" (bsslTlsSealRecordSpec ro))
    (hCwFail : Γ.Has "cw_fail" (cwFailSpec ro)) :
    ∀ a m Q X, bsslTls13CloseNotifySpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_close_notify_body a m Q X := by
  rintro ⟨hsPtr, outRecPtr, outLenPtr, ⟨⟩⟩ m Q X hpre
  dsimp only [bsslTls13CloseNotifySpec, withZeroOutLen] at hpre
  unfold Func.wpRoInd bssl_tls13_close_notify_body
  refine wpRoInd_join (ts := [])
    (fun () m1 =>
      if hsPtr = 0#64 then Q (-80#32, ()) m1
      else
        ∃ (hs : SSL_HANDSHAKE) (R0 : Mem 64 → Prop),
          (Eq (hs.At hsPtr) ⋆ R0) m1 ∧
          if hs.dead ≠ 0#8 ∨ outRecPtr = 0#64 ∨ outLenPtr = 0#64 ∨
             hs.write_aead.ctx.aead = 0#64 then
            Q (-80#32, ()) m1
          else if hs.write_aead.seq = 0xffffffffffffffff#64 then
            cwFailSpec ro (hsPtr, 80#32, ()) m1 Q X
          else
            ∃ (c : Tls13Cipher) (keys : Tls13TrafficKeys) (R : Mem 64 → Prop),
              HsPtrValid hsPtr ∧ tlsBothNullReserved ro m1 ∧
              SslAeadCtxInv ro hs.write_aead c keys (UInt64.ofBitVec hs.write_aead.seq) ∧
              m1.inter ro.mem = ∅ ∧ EvpAeadVtableRo ro hs.write_aead.ctx.aead ∧
              (Eq (hs.At hsPtr) ⋆ region outRecPtr 24 ⋆ cell64 outLenPtr 0#64 ⋆ R) m1 ∧
              match tlsRecordSealBssl c keys (UInt64.ofBitVec hs.write_aead.seq) [1, 0] 21 0 with
              | .error _ => False
              | .ok sealedCn =>
                let hs' :=
                  hs.set_write_aead (hs.write_aead.set_seq (hs.write_aead.seq + 1#64))
                ∀ m', (Eq (hs'.At hsPtr) ⋆ Eq (sealedCn.At outRecPtr) ⋆
                  cell64 outLenPtr 24#64 ⋆ R) m' → Q (1#32, ()) m')
    (fun J hJ => ?_) (fun () m1 hK => ?_)
  · by_cases hol0 : outLenPtr = 0#64
    · rw [ite_eq_left hol0] at hpre
      sym => fsteps_nogrp; tactic => exact hpre
    · rw [ite_eq_right hol0] at hpre
      rcases hpre with ⟨R_l, hreg, hK⟩
      obtain ⟨v0, hc0⟩ := region_to_cell64 hreg
      clear hreg
      sym => fsteps_nogrp; tactic => exact hK _ (by framecalc)
  · by_cases hhs0 : hsPtr = 0#64
    · rw [ite_eq_left hhs0] at hK; subst hhs0
      sym => fsteps_nogrp
    · rw [ite_eq_right hhs0] at hK
      rcases hK with ⟨hs, R0, hm1, hbody⟩
      by_cases hbad : hs.dead ≠ 0#8 ∨ outRecPtr = 0#64 ∨ outLenPtr = 0#64 ∨
          hs.write_aead.ctx.aead = 0#64
      · rw [ite_eq_left hbad] at hbody
        rcases hbad with hdead | rfl | rfl | haead0
        · have := (bv8_zext32_ne_zero _).mpr hdead; sym => fsteps_nogrp
        · sym => fsteps_nogrp
        · sym => fsteps_nogrp
        · sym => fsteps_nogrp
      · rw [ite_eq_right hbad] at hbody
        simp only [not_or, Classical.not_not] at hbad
        obtain ⟨hd0, houtNe, holNe, haeadNe⟩ := hbad
        by_cases hsat : hs.write_aead.seq = 0xffffffffffffffff#64
        · rw [ite_eq_left hsat] at hbody
          sym => fsteps_nogrp; ftactic =>
            rename_i cnPtr cnBs _ hcnL hcnRo _ hmAll _ _ _ _ _ pk1 hpk1 _ _ mS pk2 hpk2 _ hmS
            have hpk2Eq : pk2 = [1, 0] := by
              subst hpk2 hpk1
              simp only [Int.toBytes, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
                List.drop_zero, List.nil_append, List.cons_append]; decide
            rw [hpk2Eq] at hmS
            have hcnRo2 : (([1, 0] : List UInt8).At cnPtr).inter ro.mem = ∅ := by
              refine mem_inter_empty_iff.mpr fun k hk =>
                mem_inter_empty_iff.mp hcnRo k (by simpa [mem_At_iff, hcnL] using hk)
            by_cases hguard : hsPtr + 904#64 = 0#64 ∨ outRecPtr = 0#64 ∨ outLenPtr = 0#64 ∨
                (cnPtr = 0#64 ∧ (2#64 : BitVec 64) ≠ 0#64)
            · refine wpRoInd_call_m hSeal ?_
              dsimp only [vals, Arg.val, bsslTlsSealRecordSpec]
              rw [bv64_add_sext0, show (904 : BitVec 64) = 904#64 from rfl,
                show (2 : BitVec 64) = 2#64 from rfl, ite_eq_left hguard]
              sym => fsteps_nogrp; ftactic =>
                refine wpRoInd_call_post hCwFail (cwFailSpec_frame_stack hcnRo2 hmS hbody)
                  fun r m' hm' => ?_
                rcases hm' with ⟨mOut, hmOut, hQ'⟩
                have hmReg : (Eq mOut ⋆ region cnPtr 2) m' :=
                  sep_mono_r (fun _ h => ⟨[1, 0], rfl, h.symm⟩) hmOut
                sym => fsteps_nogrp; ftactic =>
                  refine ⟨mOut, hmReg, ?_⟩
                  sym => fsteps_nogrp
            · refine wpRoInd_call_m hSeal ?_
              dsimp only [vals, Arg.val, bsslTlsSealRecordSpec]
              rw [bv64_add_sext0, show (904 : BitVec 64) = 904#64 from rfl,
                show (2 : BitVec 64) = 2#64 from rfl, ite_eq_right hguard]
              have hfWa := sep_slice_focus hsPtr hs.toBytes 2752 904 608
                (R0 ⋆ Eq (([1, 0] : List UInt8).At cnPtr)) mS
                (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
                (by have := sep_eq_m_elim hm1 hmS; fperm this)
              rw [SSL_HANDSHAKE.slice_write_aead] at hfWa
              refine ⟨hs.write_aead, _,
                by simpa [show (BitVec.ofNat 64 904 : BitVec 64) = 904#64 from rfl] using hfWa, ?_⟩
              rw [ite_eq_left (Or.inl hsat)]
              sym => fsteps_nogrp; ftactic =>
                refine wpRoInd_call_post hCwFail (cwFailSpec_frame_stack hcnRo2 hmS hbody)
                  fun r m' hm' => ?_
                rcases hm' with ⟨mOut, hmOut, hQ'⟩
                have hmReg : (Eq mOut ⋆ region cnPtr 2) m' :=
                  sep_mono_r (fun _ h => ⟨[1, 0], rfl, h.symm⟩) hmOut
                sym => fsteps_nogrp; ftactic =>
                  refine ⟨mOut, hmReg, ?_⟩
                  sym => fsteps_nogrp
        · rw [ite_eq_right hsat] at hbody
          rcases hbody with ⟨c, keys, R, hv, hnr1, hinv, hdisj1, hvt, hm1', hseal⟩
          clear hm1
          sym => fsteps_nogrp; ftactic =>
            rename_i cnPtr cnBs _ hcnL hcnRo _ hmAll _ _ _ _ _ _ pk1 hpk1 _ _ _ mS pk2 hpk2 _
              hmS hdisjS
            have hpk2Eq : pk2 = [1, 0] := by
              subst hpk2 hpk1
              simp only [Int.toBytes, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
                List.drop_zero, List.nil_append, List.cons_append]; decide
            rw [hpk2Eq] at hmS
            have hcnNe0 : cnPtr ≠ 0#64 := stackalloc_ptr_ne_zero (by omega) hnr1 hcnRo hmAll
            have hmS' : (Eq (hs.At hsPtr) ⋆ region outRecPtr 24 ⋆ cell64 outLenPtr 0#64 ⋆
                Eq (([1, 0] : List UInt8).At cnPtr) ⋆ R) mS := by
              have := sep_eq_m_elim hm1' hmS; fperm this
            have hwaNe0 : hsPtr + 904#64 ≠ 0#64 := hsPtr_add_ne_zero hv (by decide)
            have haliasF : recBuffersAlias cnPtr 2#64 outRecPtr 24#64 = false :=
              recBuffersAlias_false_of_disjoint (aLen := 2#64) (bLen := 24#64) rfl (by fperm hmS')
            refine wpRoInd_call_m hSeal ?_
            dsimp only [vals, Arg.val, bsslTlsSealRecordSpec]
            rw [bv64_add_sext0, ite_eq_right (by simp [hwaNe0, houtNe, holNe, hcnNe0])]
            have hfWa := sep_slice_focus hsPtr hs.toBytes 2752 904 608
              (region outRecPtr 24 ⋆ cell64 outLenPtr 0#64 ⋆
                Eq (([1, 0] : List UInt8).At cnPtr) ⋆ R) mS
              (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) (by fperm hmS')
            rw [SSL_HANDSHAKE.slice_write_aead] at hfWa
            refine ⟨hs.write_aead, _,
              by simpa [show (BitVec.ofNat 64 904 : BitVec 64) = 904#64 from rfl] using hfWa, ?_⟩
            rw [ite_eq_right (by simp [hsat, haeadNe]), ite_eq_right (by decide),
              ite_eq_right (by simpa using haliasF)]
            have hfReg : (Eq (hs.write_aead.At (hsPtr + 904#64)) ⋆ region outRecPtr 24 ⋆
                region outLenPtr 8 ⋆
                (Eq ((hs.toBytes.drop (904 + 608)).At (hsPtr + 904#64 + 608#64)) ⋆
                  Eq ((hs.toBytes.take 904).At hsPtr) ⋆
                  Eq (([1, 0] : List UInt8).At cnPtr) ⋆ R)) mS := by
              have h1 := cell64_to_region_sep (by fperm hfWa : (cell64 outLenPtr 0#64 ⋆ _) mS)
              simpa [show (BitVec.ofNat 64 904 : BitVec 64) = 904#64 from rfl] using
                (by fperm h1 : (Eq (hs.write_aead.At (hsPtr + BitVec.ofNat 64 904)) ⋆
                  region outRecPtr 24 ⋆ region outLenPtr 8 ⋆ _) mS)
            refine ⟨c, keys, [1, 0], _, hinv, hdisjS, hvt, rfl, hfReg,
              Or.inl fun mr hmr =>
                ⟨Eq ((hs.toBytes.drop (904 + 608)).At (hsPtr + 904#64 + 608#64)) ⋆
                  Eq ((hs.toBytes.take 904).At hsPtr) ⋆ R, by fperm hmr⟩, ?_⟩
            rw [show UInt8.ofBitVec (BitVec.setWidth 8 ((21 : BitVec 64) &&& 255#64)) = 21 from
              by decide, show ((21 : BitVec 64) >>> 8).toNat = 0 from by decide,
              show (2 : BitVec 64).toNat = 2 from rfl]
            cases hsRes : tlsRecordSealBssl c keys (UInt64.ofBitVec hs.write_aead.seq)
                [1, 0] 21 0 with
            | error e => rw [hsRes] at hseal; exact hseal
            | ok sealedCn =>
              rw [hsRes] at hseal
              intro m2 hm2
              have hrHs := sep_slice_repack hsPtr hs.toBytes
                (hs.write_aead.set_seq (hs.write_aead.seq + 1#64)).toBytes
                (hs.set_write_aead (hs.write_aead.set_seq (hs.write_aead.seq + 1#64))).toBytes
                2752 904 608
                (Eq (sealedCn.At outRecPtr) ⋆ cell64 outLenPtr 24#64 ⋆
                  Eq (([1, 0] : List UInt8).At cnPtr) ⋆ R) m2
                (SSL_HANDSHAKE.toBytes_length hs) (SSL_AEAD_CTX.toBytes_length _) (by decide)
                (by decide) (SSL_HANDSHAKE.set_write_aead_toBytes _ _)
                (by simpa [show (BitVec.ofNat 64 904 : BitVec 64) = 904#64 from rfl] using
                  (by fperm hm2 : (Eq ((hs.write_aead.set_seq (hs.write_aead.seq + 1#64)).At
                    (hsPtr + (904 : BitVec 64))) ⋆ _) m2))
              obtain ⟨mOut, hmOut, hOut⟩ := stackalloc_reclaim
                (eq_At_to_region_sep (p := cnPtr) (n := 2) rfl (by fperm hrHs))
              sym => fsteps_nogrp; ftactic =>
                refine ⟨mOut, hmOut, ?_⟩
                sym => fsteps_nogrp; tactic => fperm hOut

#assert_std3 bssl_tls13_close_notify_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both
