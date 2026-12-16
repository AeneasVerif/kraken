/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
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
# FrameCalc V2.9 WP Proof of `bssl_tls13_send_key_update` (`Proofs.Ssl.Tls13Both`)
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
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem ku_msg_bytes_eq (reqUpd : BitVec 8) :
    let z := Int.toBytes 8 (0#64).toInt
    let b0 := Int.toBytes 1 (24#8).toInt ++ z.drop 1
    let b1 := b0.take 1 ++ Int.toBytes 1 (0#8).toInt ++ b0.drop 2
    let b2 := b1.take 2 ++ Int.toBytes 1 (0#8).toInt ++ b1.drop 3
    let b3 := b2.take 3 ++ Int.toBytes 1 (1#8).toInt ++ b2.drop 4
    let b4 := b3.take 4 ++ Int.toBytes 1 reqUpd.toInt ++ b3.drop 5
    b4 = [24, 0, 0, 1, UInt8.ofBitVec reqUpd, 0, 0, 0] := by
  dsimp only
  have h1 : Int.toBytes 1 reqUpd.toInt = [UInt8.ofBitVec reqUpd] := by
    rw [toBytes_1_bv8]; congr 1; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp
  rw [h1]; simp only [Int.toBytes, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
    List.drop_zero, List.nil_append, List.cons_append]
  have ha : UInt8.ofNat (Int.take 24 8).toNat = 24 := by decide
  have hb : UInt8.ofNat (Int.take 1 8).toNat = 1 := by decide
  simp [ha, hb]

private theorem ku_zero_pop {p : BitVec 64} {mBase mZ : Mem 64}
    (hm : (Eq mBase ⋆ Eq ((List.replicate 8 0).At p)) mZ) :
    (Eq mBase ⋆ region p 8) mZ :=
  sep_mono_r (fun _ h => ⟨List.replicate 8 0, rfl, h.symm⟩) hm

private theorem rotate_spec_change_X {ro : RoState} {a : Tup Val [i64, i32]} {m : Mem 64}
    {Q : Post [i32]} {X X' : XPost} (h : bsslTls13RotateTrafficKeySpec ro a m Q X) :
    bsslTls13RotateTrafficKeySpec ro a m Q X' := h

/-- Unified WP soundness proof of `bssl_tls13_send_key_update` against
`bsslTls13SendKeyUpdateSpec ro`. -/
public theorem bssl_tls13_send_key_update_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    (hSeal : Γ.Has "bssl_tls_seal_record" (bsslTlsSealRecordSpec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hCwFail : Γ.Has "cw_fail" (cwFailSpec ro))
    (hRot : Γ.Has "bssl_tls13_rotate_traffic_key" (bsslTls13RotateTrafficKeySpec ro)) :
    ∀ a m Q X, bsslTls13SendKeyUpdateSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_send_key_update_body a m Q X := by
  rintro ⟨hsPtr, reqUpd, outRecPtr, outLenPtr, ⟨⟩⟩ m Q X ⟨hs, R0, hm0, hcont⟩
  obtain ⟨v0, hc0⟩ := region_to_cell64 (by fperm hm0 : (region outLenPtr 8 ⋆ _) m)
  clear hm0
  unfold Func.wpRoInd bssl_tls13_send_key_update_body
  by_cases hdead : hs.dead ≠ 0#8 ∨ hs.state ≠ 14#32
  · rcases hdead with hd | hst
    · have := (bv8_zext32_ne_zero _).mpr hd
      sym => fsteps_nogrp; tactic =>
        have h1 := hcont _ (by fperm ‹(cell64 outLenPtr 0#64 ⋆ (Eq (hs.toBytes.At hsPtr) ⋆ R0)) _›)
        rw [ite_eq_left (Or.inl hd)] at h1; exact h1
    · sym => fsteps_nogrp; all_goals tactic =>
        have h1 := hcont _ (by fperm ‹(cell64 outLenPtr 0#64 ⋆ (Eq (hs.toBytes.At hsPtr) ⋆ R0)) _›)
        rw [ite_eq_left (Or.inr hst)] at h1; exact h1
  · simp only [not_or, Classical.not_not] at hdead; obtain ⟨hd0, hst14⟩ := hdead
    by_cases hreq : 1 < reqUpd.toNat
    · have hlt32 : 1#32 < BitVec.setWidth 32 reqUpd := by
        rw [BitVec.lt_def, bv_zext_toNat (by decide : 8 ≤ 32)]
        change 1 < reqUpd.toNat; exact hreq
      sym => fsteps_nogrp; ftactic =>
        have h1 := hcont _ (by fperm ‹(cell64 outLenPtr 0#64 ⋆ (Eq (hs.toBytes.At hsPtr) ⋆ R0)) _›)
        rw [ite_eq_right (by simp [hd0, hst14]), ite_eq_left hreq] at h1
        exact wpRoInd_call_post hEmit h1 fun r m' hr => hr
    · have hle32 : ¬ (1#32 < BitVec.setWidth 32 reqUpd) := by
        rw [BitVec.lt_def, bv_zext_toNat (by decide : 8 ≤ 32)]
        change ¬ (1 < reqUpd.toNat); exact hreq
      by_cases hpend : hs.key_update_pending ≠ 0#8
      · have := (bv8_zext32_ne_zero _).mpr hpend
        sym => fsteps_nogrp; tactic =>
          have h1 := hcont _
            (by fperm ‹(cell64 outLenPtr 0#64 ⋆ (Eq (hs.toBytes.At hsPtr) ⋆ R0)) _›)
          rw [ite_eq_right (by simp [hd0, hst14]), ite_eq_right hreq, ite_eq_left hpend] at h1
          exact h1
      · have hp0 : hs.key_update_pending = 0#8 := Classical.not_not.mp hpend
        by_cases h80 : outRecPtr = 0#64 ∨ outLenPtr = 0#64 ∨
            hs.write_aead.seq = 0xffffffffffffffff#64 ∨ hs.write_aead.ctx.aead = 0#64
        · sym => fsteps_nogrp; ftactic =>
            rename_i kuPtr kuBs _ hkuL hkuRo _ hmKuAll _ _
              _ _
              _ pk1 hpk1 _ _
              _ pk2 hpk2 _ _
              _ pk3 hpk3 _ _
              _ pk4 hpk4 _ _
              mS pkKu hpkKu _ hmS
            have hm1 := ‹(cell64 outLenPtr 0#64 ⋆ (Eq (hs.toBytes.At hsPtr) ⋆ R0)) _›
            have h1 := hcont _ (by fperm hm1)
            rw [ite_eq_right (by simp [hd0, hst14]), ite_eq_right hreq, ite_eq_right hpend,
              ite_eq_left h80] at h1
            have hpkEq : pkKu = [24, 0, 0, 1, UInt8.ofBitVec reqUpd, 0, 0, 0] := by
              subst hpkKu hpk4 hpk3 hpk2 hpk1; exact ku_msg_bytes_eq reqUpd
            have hpkLen : pkKu.length = 8 := by rw [hpkEq]; rfl
            have hkuRoZ : ((List.replicate 8 0).At kuPtr).inter ro.mem = ∅ :=
              mem_inter_empty_iff.mpr fun k hk =>
                mem_inter_empty_iff.mp hkuRo k (by simpa [mem_At_iff, hkuL] using hk)
            by_cases hnull : hsPtr + 904#64 = 0#64 ∨ outRecPtr = 0#64 ∨ outLenPtr = 0#64 ∨
                (kuPtr = 0#64 ∧ (5#64 : BitVec 64) ≠ 0#64)
            · refine wpRoInd_call_m hSeal ?_
              dsimp only [vals, Arg.val, bsslTlsSealRecordSpec]
              rw [bv64_add_sext0, show (904 : BitVec 64) = 904#64 from rfl,
                show (5 : BitVec 64) = 5#64 from rfl, ite_eq_left hnull]
              sym => fsteps_nogrp; ftactic =>
                refine wpRoInd_call_m hZero ?_
                dsimp only [vals, Arg.val, bsslMemzeroU8Spec]
                have hreg := eq_At_to_region_sep (p := kuPtr) (n := 8) hpkLen
                  (by dsimp only [bytes] at hmS; fperm hmS)
                refine ⟨_, by simpa using hreg, fun mZ hmZ => ?_⟩
                sym => fsteps_nogrp; ftactic =>
                  rw [bv64_add_sext0, show (8 : BitVec 64).toNat = 8 from rfl] at hmZ
                  refine wpRoInd_call_post hCwFail
                    (cwFailSpec_frame_stack hkuRoZ (by fperm hmZ) h1) fun r m' hm' => ?_
                  rcases hm' with ⟨mOut, hmOut, hQ'⟩
                  sym => fsteps_nogrp; ftactic =>
                    refine ⟨mOut, ku_zero_pop hmOut, ?_⟩
                    sym => fsteps_nogrp
            · refine wpRoInd_call_m hSeal ?_
              dsimp only [vals, Arg.val, bsslTlsSealRecordSpec]
              rw [bv64_add_sext0, show (904 : BitVec 64) = 904#64 from rfl,
                show (5 : BitVec 64) = 5#64 from rfl, ite_eq_right hnull]
              have hbad2 : hs.write_aead.seq = 0xffffffffffffffff#64 ∨
                  hs.write_aead.ctx.aead = 0#64 := by
                simp only [not_or] at hnull
                rcases h80 with h | h | h | h
                · exact absurd h hnull.2.1
                · exact absurd h hnull.2.2.1
                · exact Or.inl h
                · exact Or.inr h
              have hfWa := sep_slice_focus hsPtr hs.toBytes 2752 904 608
                (cell64 outLenPtr 0#64 ⋆ R0 ⋆ Eq (pkKu.At kuPtr)) mS
                (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
                (by have := sep_eq_m_elim hm1 hmS; fperm this)
              rw [SSL_HANDSHAKE.slice_write_aead] at hfWa
              refine ⟨hs.write_aead, _,
                by simpa [show (BitVec.ofNat 64 904 : BitVec 64) = 904#64 from rfl] using hfWa, ?_⟩
              rw [ite_eq_left (by rcases hbad2 with h | h <;> simp [h])]
              sym => fsteps_nogrp; ftactic =>
                refine wpRoInd_call_m hZero ?_
                dsimp only [vals, Arg.val, bsslMemzeroU8Spec]
                have hreg := eq_At_to_region_sep (p := kuPtr) (n := 8) hpkLen
                  (by dsimp only [bytes] at hmS; fperm hmS)
                refine ⟨_, by simpa using hreg, fun mZ hmZ => ?_⟩
                sym => fsteps_nogrp; ftactic =>
                  rw [bv64_add_sext0, show (8 : BitVec 64).toNat = 8 from rfl] at hmZ
                  refine wpRoInd_call_post hCwFail
                    (cwFailSpec_frame_stack hkuRoZ (by fperm hmZ) h1) fun r m' hm' => ?_
                  rcases hm' with ⟨mOut, hmOut, hQ'⟩
                  sym => fsteps_nogrp; ftactic =>
                    refine ⟨mOut, ku_zero_pop hmOut, ?_⟩
                    sym => fsteps_nogrp
        · simp only [not_or] at h80
          obtain ⟨houtNe, holNe, hseqNe, haeadNe⟩ := h80
          sym => fsteps_nogrp; ftactic =>
            rename_i kuPtr kuBs _ hkuL hkuRo _ hmKuAll _ _
              _ _
              _ pk1 hpk1 _ _
              _ pk2 hpk2 _ _
              _ pk3 hpk3 _ _
              _ pk4 hpk4 _ _
              mS pkKu hpkKu _ hmS
            have hm1 := ‹(cell64 outLenPtr 0#64 ⋆ (Eq (hs.toBytes.At hsPtr) ⋆ R0)) _›
            have h1 := hcont _ (by fperm hm1)
            rw [ite_eq_right (by simp [hd0, hst14]), ite_eq_right hreq, ite_eq_right hpend,
              ite_eq_right (by simp [houtNe, holNe, hseqNe, haeadNe])] at h1
            rcases h1 with ⟨c, keys, R, hv, hnr1, hinv, hdisj1, hvt, hm1', hseal⟩
            have hkuNe0 : kuPtr ≠ 0#64 := stackalloc_ptr_ne_zero (by omega) hnr1 hkuRo hmKuAll
            have hpkEq : pkKu = [24, 0, 0, 1, UInt8.ofBitVec reqUpd, 0, 0, 0] := by
              subst hpkKu hpk4 hpk3 hpk2 hpk1; exact ku_msg_bytes_eq reqUpd
            rw [hpkEq] at hmS
            have hkuRo8 : (([24, 0, 0, 1, UInt8.ofBitVec reqUpd, 0, 0, 0] : List UInt8).At
                kuPtr).inter ro.mem = ∅ :=
              mem_inter_empty_iff.mpr fun k hk =>
                mem_inter_empty_iff.mp hkuRo k (by simpa [mem_At_iff, hkuL] using hk)
            have hkuRoZ : ((List.replicate 8 0).At kuPtr).inter ro.mem = ∅ :=
              mem_inter_empty_iff.mpr fun k hk =>
                mem_inter_empty_iff.mp hkuRo k (by simpa [mem_At_iff, hkuL] using hk)
            have hdisjS : mS.inter ro.mem = ∅ := inter_ro_empty_of_sep_bytes hdisj1 hmS hkuRo8
            let kuMsg : List UInt8 := [24, 0, 0, 1, UInt8.ofBitVec reqUpd]
            have hsplitKu : Eq (([24, 0, 0, 1, UInt8.ofBitVec reqUpd, 0, 0, 0] : List UInt8).At
                kuPtr) = (Eq (kuMsg.At kuPtr) ⋆ Eq (([0, 0, 0] : List UInt8).At
                  (kuPtr + 5#64))) := by
              have h : ([24, 0, 0, 1, UInt8.ofBitVec reqUpd, 0, 0, 0] : List UInt8) =
                  kuMsg ++ [0, 0, 0] := rfl
              rw [h, Mem.At_append_sep _ _ kuPtr (by simp [kuMsg])]; rfl
            have hmS' : (Eq (hs.At hsPtr) ⋆ region outRecPtr 27 ⋆ cell64 outLenPtr 0#64 ⋆
                Eq (kuMsg.At kuPtr) ⋆ Eq (([0, 0, 0] : List UInt8).At (kuPtr + 5#64)) ⋆ R) mS := by
              have := sep_eq_m_elim hm1' hmS; rw [hsplitKu] at this; fperm this
            have hwaNe0 : hsPtr + 904#64 ≠ 0#64 := hsPtr_add_ne_zero hv (by decide)
            have haliasF : recBuffersAlias kuPtr 5#64 outRecPtr 27#64 = false :=
              recBuffersAlias_false_of_disjoint (aLen := 5#64) (bLen := 27#64) rfl (by fperm hmS')
            refine wpRoInd_call_m hSeal ?_
            dsimp only [vals, Arg.val, bsslTlsSealRecordSpec]
            rw [bv64_add_sext0, show (904 : BitVec 64) = 904#64 from rfl,
              show (5 : BitVec 64) = 5#64 from rfl,
              show UInt8.ofBitVec (BitVec.setWidth 8 ((22 : BitVec 64) &&& 255#64)) = 22 from
                by decide,
              show ((22 : BitVec 64) >>> 8).toNat = 0 from by decide,
              ite_eq_right (by simp [hwaNe0, houtNe, holNe, hkuNe0])]
            have hfWa := sep_slice_focus hsPtr hs.toBytes 2752 904 608
              (region outRecPtr 27 ⋆ cell64 outLenPtr 0#64 ⋆ Eq (kuMsg.At kuPtr) ⋆
                Eq (([0, 0, 0] : List UInt8).At (kuPtr + 5#64)) ⋆ R) mS
              (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) (by fperm hmS')
            rw [SSL_HANDSHAKE.slice_write_aead] at hfWa
            refine ⟨hs.write_aead, _,
              by simpa [show (BitVec.ofNat 64 904 : BitVec 64) = 904#64 from rfl] using hfWa, ?_⟩
            rw [ite_eq_right (by simp [hseqNe, haeadNe]), ite_eq_right (by decide),
              ite_eq_right (by simpa using haliasF)]
            have hfReg : (Eq (hs.write_aead.At (hsPtr + 904#64)) ⋆ region outRecPtr 27 ⋆
                region outLenPtr 8 ⋆
                (Eq ((hs.toBytes.drop (904 + 608)).At (hsPtr + 904#64 + 608#64)) ⋆
                  Eq ((hs.toBytes.take 904).At hsPtr) ⋆ Eq (kuMsg.At kuPtr) ⋆
                  Eq (([0, 0, 0] : List UInt8).At (kuPtr + 5#64)) ⋆ R)) mS := by
              have hc := cell64_to_region_sep (by fperm hfWa : (cell64 outLenPtr 0#64 ⋆ _) mS)
              simpa [show (BitVec.ofNat 64 904 : BitVec 64) = 904#64 from rfl] using
                (by fperm hc : (Eq (hs.write_aead.At (hsPtr + BitVec.ofNat 64 904)) ⋆
                  region outRecPtr 27 ⋆ region outLenPtr 8 ⋆ _) mS)
            refine ⟨c, keys, kuMsg, _, hinv, hdisjS, hvt, rfl, hfReg,
              Or.inl fun mr hmr =>
                ⟨Eq ((hs.toBytes.drop (904 + 608)).At (hsPtr + 904#64 + 608#64)) ⋆
                  Eq ((hs.toBytes.take 904).At hsPtr) ⋆
                  Eq (([0, 0, 0] : List UInt8).At (kuPtr + 5#64)) ⋆ R, by fperm hmr⟩, ?_⟩
            dsimp only at hseal
            cases hsRes : tlsRecordSealBssl c keys (UInt64.ofBitVec hs.write_aead.seq)
                kuMsg 22 0 with
            | error e => rw [hsRes] at hseal; exact hseal
            | ok sealedKu =>
              rw [hsRes] at hseal
              intro m2 hm2
              let hsW := hs.set_write_aead (hs.write_aead.set_seq (hs.write_aead.seq + 1#64))
              have hrHs := sep_slice_repack hsPtr hs.toBytes
                (hs.write_aead.set_seq (hs.write_aead.seq + 1#64)).toBytes hsW.toBytes
                2752 904 608
                (Eq (sealedKu.At outRecPtr) ⋆ cell64 outLenPtr 27#64 ⋆ Eq (kuMsg.At kuPtr) ⋆
                  Eq (([0, 0, 0] : List UInt8).At (kuPtr + 5#64)) ⋆ R) m2
                (SSL_HANDSHAKE.toBytes_length hs) (SSL_AEAD_CTX.toBytes_length _) (by decide)
                (by decide) (SSL_HANDSHAKE.set_write_aead_toBytes _ _)
                (by simpa [show (BitVec.ofNat 64 904 : BitVec 64) = 904#64 from rfl] using
                  (by fperm hm2 : (Eq ((hs.write_aead.set_seq (hs.write_aead.seq + 1#64)).At
                    (hsPtr + 904#64)) ⋆ _) m2))
              have hkuReg : (region kuPtr 8 ⋆
                  (Eq (hsW.At hsPtr) ⋆ Eq (sealedKu.At outRecPtr) ⋆
                    cell64 outLenPtr 27#64 ⋆ R)) m2 := by
                have h1 : (Eq (([24, 0, 0, 1, UInt8.ofBitVec reqUpd, 0, 0, 0] : List UInt8).At
                    kuPtr) ⋆ (Eq (hsW.At hsPtr) ⋆ Eq (sealedKu.At outRecPtr) ⋆
                      cell64 outLenPtr 27#64 ⋆ R)) m2 := by
                  rw [hsplitKu]; fperm hrHs
                exact eq_At_to_region_sep (n := 8) rfl h1
              clear hm1 hm1' hmKuAll hmS hmS' hfWa hfReg hm2 hrHs
              sym => fsteps_nogrp; ftactic =>
                refine wpRoInd_call_m hZero ?_
                dsimp only [vals, Arg.val, bsslMemzeroU8Spec]
                refine ⟨_, by simpa using hkuReg, fun mZ hmZ => ?_⟩
                sym => fsteps_nogrp; ftactic =>
                  rename_i mPre hmPre
                  rw [bv64_add_sext0, show (8 : BitVec 64).toNat = 8 from rfl] at hmPre
                  have hspPre : ((Eq ((hsW.set_key_update_count 0#32).At hsPtr) ⋆
                      Eq (sealedKu.At outRecPtr) ⋆ cell64 outLenPtr 27#64 ⋆ R) ⋆
                      Eq ((List.replicate 8 0).At kuPtr)) mPre := by fperm hmPre
                  rcases sep_iff.mp hspPre with ⟨m20, _, huP, hdP, hm20, rfl⟩
                  have hallP : (Eq m20 ⋆ Eq ((List.replicate 8 0).At kuPtr)) mPre :=
                    sep_iff.mpr ⟨m20, _, huP, hdP, rfl, rfl⟩
                  have hrotPre := bsslTls13RotateTrafficKeySpec_frame_stack hkuRoZ hallP
                    (hseal m20 (by fperm hm20))
                  refine wpRoInd_call_post hRot
                    (rotate_spec_change_X (X' := fun f cs xs => X f cs xs ⋆ region kuPtr 8) hrotPre)
                    fun r m3 hm3 => ?_
                  rcases r with ⟨rotOk, ⟨⟩⟩
                  rcases hm3 with ⟨m30, hall3, hsR, hm30, hrest⟩
                  have hm3' : (Eq (hsR.At hsPtr) ⋆ Eq (sealedKu.At outRecPtr) ⋆
                      cell64 outLenPtr 27#64 ⋆ R ⋆ Eq ((List.replicate 8 0).At kuPtr)) m3 := by
                    have := sep_eq_m_elim hm30 hall3; fperm this
                  clear hmZ hmPre hallP hm20 hall3 hm30
                  by_cases hrok : rotOk = 0#32
                  · subst hrok
                    sym => fsteps_nogrp; ftactic =>
                      rename_i m4 hm4
                      have hsp4 : ((Eq ((hsR.set_key_update_count hs.key_update_count).At hsPtr) ⋆
                          Eq (sealedKu.At outRecPtr) ⋆ cell64 outLenPtr 27#64 ⋆ R) ⋆
                          Eq ((List.replicate 8 0).At kuPtr)) m4 := by fperm hm4
                      rcases sep_iff.mp hsp4 with ⟨m40, _, hu4, hd4, hm40, rfl⟩
                      have hall4 : (Eq m40 ⋆ Eq ((List.replicate 8 0).At kuPtr)) m4 :=
                        sep_iff.mpr ⟨m40, _, hu4, hd4, rfl, rfl⟩
                      have hr4 := hrest m40 (by fperm hm40)
                      simp only [↓reduceIte] at hr4
                      refine wpRoInd_call_post hCwFail (cwFailSpec_frame_stack hkuRoZ hall4 hr4)
                        fun r m' hm' => ?_
                      rcases hm' with ⟨mOut, hmOut, hQ'⟩
                      sym => fsteps_nogrp; ftactic =>
                        refine ⟨mOut, ku_zero_pop hmOut, ?_⟩
                        sym => fsteps_nogrp
                  · sym => fsteps_nogrp; ftactic =>
                      rename_i m4 hm4 m5 hm5
                      have hsp4 : ((Eq ((hsR.set_key_update_count hs.key_update_count).At hsPtr) ⋆
                          Eq (sealedKu.At outRecPtr) ⋆ cell64 outLenPtr 27#64 ⋆ R) ⋆
                          Eq ((List.replicate 8 0).At kuPtr)) m4 := by fperm hm4
                      rcases sep_iff.mp hsp4 with ⟨m40, _, hu4, hd4, hm40, rfl⟩
                      have hr4 := hrest m40 (by fperm hm40)
                      rw [ite_eq_right hrok] at hr4
                      have hsp5 : ((Eq (((hsR.set_key_update_count
                          hs.key_update_count).set_key_update_pending 1#8).At hsPtr) ⋆
                          Eq (sealedKu.At outRecPtr) ⋆ cell64 outLenPtr 27#64 ⋆ R) ⋆
                          Eq ((List.replicate 8 0).At kuPtr)) m5 := by fperm hm5
                      rcases sep_iff.mp hsp5 with ⟨m50, _, hu5, hd5, hm50, rfl⟩
                      have hpop5 : (Eq m50 ⋆ region kuPtr 8) m5 :=
                        ku_zero_pop (sep_iff.mpr ⟨m50, _, hu5, hd5, rfl, rfl⟩)
                      refine ⟨m50, hpop5, ?_⟩
                      sym => fsteps_nogrp; tactic => fperm hm50

#assert_std3 bssl_tls13_send_key_update_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both
