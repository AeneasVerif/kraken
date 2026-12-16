/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Handshake
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Handshake
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Handshake.Basic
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
# FrameCalc V2.9 WP Proof of `bssl_ssl_handshake_init`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Handshake

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Handshake
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Handshake
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem hs_tr_init_call {Γ : Env}
    (hTrInit : Γ.Has "bssl_transcript_init" bsslTranscriptInitSpec)
    (hsPtr : BitVec 64) :
    ∀ (xs : Tup Val [i64, i64, i64]) m P E,
      (xs.1 = hsPtr + 48#64 ∧
        ∃ (s : SSL_HANDSHAKE) (R : Mem 64 → Prop),
          (Eq (s.At hsPtr) ⋆ R) m ∧
          ∀ m', (Eq ((s.set_transcript (transcriptInitVal xs.2.1 xs.2.2.1)).At hsPtr) ⋆ R) m' →
            P (1#32, ()) m') →
      Γ "bssl_transcript_init" [i64, i64, i64] [i32] xs m P E := by
  rintro ⟨_, bufPtr, cap, ⟨⟩⟩ m P E ⟨rfl, s, R, hm, hP⟩
  have hf := sep_slice_focus hsPtr s.toBytes 2752 48 248 R m
    (SSL_HANDSHAKE.toBytes_length s) (by decide) (by decide) hm
  have hreg := eq_At_to_region_sep (n := 248)
    (List.length_take_of_le (by simp [SSL_HANDSHAKE.toBytes_length])) hf
  refine hTrInit _ _ _ _ ⟨_, hreg, fun m' hm' => hP m' ?_⟩
  exact sep_slice_repack hsPtr s.toBytes (transcriptInitVal bufPtr cap).toBytes
    (s.set_transcript (transcriptInitVal bufPtr cap)).toBytes 2752 48 248 R m'
    (SSL_HANDSHAKE.toBytes_length s) (SSL_TRANSCRIPT.toBytes_length _) (by decide) (by decide)
    (SSL_HANDSHAKE.set_transcript_toBytes s _) hm'

/-- `bssl_ssl_handshake_init` rejects null `hs` or unsupported `cipher_id`, initializes all fields
of `SSL_HANDSHAKE` from uninitialized `region hsPtr 2752`, installs `.data.rel.ro` `method` and
`x509_method`, initializes `transcript`, and deterministically buffers optional `ch1`. -/
public theorem bssl_ssl_handshake_init_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCiph : Γ.Has "is_supported_tls13_cipher" isSupportedTls13CipherSpec)
    (hZeroAll : Γ.Has "bssl_hs_zero_all" bsslHsZeroAllSpec)
    (hMeth : Γ.Has "bssl_tls13_protocol_method" (bsslTls13ProtocolMethodSpec ro))
    (hX509 : Γ.Has "bssl_default_x509_method" (bsslDefaultX509MethodSpec ro))
    (hTrInit : Γ.Has "bssl_transcript_init" bsslTranscriptInitSpec)
    (hTrUpd : Γ.Has "bssl_transcript_update" (bsslTranscriptUpdateSpec ro)) :
    ∀ a m Q X, bsslSslHandshakeInitSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ssl_handshake_init_body a m Q X := by
  rintro ⟨hsPtr, cid, trBuf, trCap, ch1Ptr, ch1Len, ⟨⟩⟩ m Q X hpre
  dsimp only [bsslSslHandshakeInitSpec] at hpre
  unfold Func.wpRoInd bssl_ssl_handshake_init_body
  by_cases hhs0 : hsPtr = 0#64
  · rw [ite_eq_left hhs0] at hpre; subst hhs0; sym => fsteps
  · rw [ite_eq_right hhs0] at hpre
    cases hcCiph : cipherIdToCipher? cid with
    | none =>
      rw [hcCiph] at hpre; dsimp only at hpre
      have hbad : ¬ (cid = 0x1301#16 ∨ cid = 0x1302#16 ∨ cid = 0x1303#16) := by
        intro h; obtain ⟨c, hsome⟩ := (cipherIdToCipher?_iff cid).mpr h
        rw [hcCiph] at hsome; cases hsome
      have hCiph0 : ∀ m' P E, P (0#32, ()) m' →
          Γ "is_supported_tls13_cipher" [i16] [i32] (cid, ()) m' P E := fun m' P E hP =>
        hCiph (cid, ()) m' P E (by dsimp only [isSupportedTls13CipherSpec]; rwa [ite_eq_right hbad])
      sym =>
        fsteps; fcall! hCiph0; fsteps
    | some c =>
      rw [hcCiph] at hpre
      rcases hpre with ⟨mPtr, xPtr, hmAddr, hxAddr, hBranch⟩
      have hcidOk : cid = 0x1301#16 ∨ cid = 0x1302#16 ∨ cid = 0x1303#16 :=
        (cipherIdToCipher?_iff cid).mp ⟨c, hcCiph⟩
      have hcidEq : (cipherToId c).toBitVec = cid := by
        rcases cipherIdToCipher?_cases hcCiph with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      have hTrInitHs := hs_tr_init_call hTrInit hsPtr
      -- Helper finishing after `bssl_hs_zero_all` + field writes + `bssl_transcript_init`
      have hCore : ∀ (R_all : Mem 64 → Prop),
          (region hsPtr 2752 ⋆ R_all) m →
          (∀ (rdPad wrPad : BitVec 56) (m2 : Mem 64),
            let hsI := hsInitVal c mPtr xPtr trBuf trCap rdPad wrPad
            (Eq (hsI.At hsPtr) ⋆ R_all) m2 →
            if ch1Len = 0#64 ∨ ch1Ptr = 0#64 then Q (1#32, ()) m2
            else
              bsslTranscriptUpdateSpec ro (hsPtr + 48#64, ch1Ptr, ch1Len, ()) m2
                (fun (rc, ()) m3 =>
                  if rc = 0#32 then Q (0#32, ()) m3 else Q (1#32, ()) m3)
                X) →
          wpRoInd ro Γ Ψ Q X (bssl_ssl_handshake_init_body Val Cont
            (hsPtr, cid, trBuf, trCap, ch1Ptr, ch1Len, ())) m := by
        intro R_all hmR hPost
        dsimp only [bssl_ssl_handshake_init_body]
        have hCiph1 : ∀ m' P E, P (1#32, ()) m' →
            Γ "is_supported_tls13_cipher" [i16] [i32] (cid, ()) m' P E := fun m' P E hP =>
          hCiph (cid, ()) m' P E
            (by dsimp only [isSupportedTls13CipherSpec]; rwa [ite_eq_left hcidOk])
        sym =>
          fsteps; fcall! hCiph1; fsteps
          ftactic =>
            refine wpRoInd_call_m hZeroAll ?_
            dsimp only [vals, Arg.val, bsslHsZeroAllSpec]
            right; refine ⟨R_all, hmR, fun hs0 m1 hZero0 hm1 => ?_⟩
            dsimp only [HsZeroedAll] at hZero0
            have hMeth1 : ∀ m' P E, P (mPtr, ()) m' →
                Γ "bssl_tls13_protocol_method" [] [i64] () m' P E :=
              fun m' P E hP => hMeth () m' P E ⟨mPtr, hmAddr, hP⟩
            have hX5091 : ∀ m' P E, P (xPtr, ()) m' →
                Γ "bssl_default_x509_method" [] [i64] () m' P E :=
              fun m' P E hP => hX509 () m' P E ⟨xPtr, hxAddr, hP⟩
            rcases cipherIdToCipher?_cases hcCiph with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            all_goals (
              sym =>
                fsteps; fcall! hMeth1; fsteps; fcall! hX5091; fsteps; fcall! hTrInitHs
                ftactic =>
                  rename_i m2 hm2
                  have hp := hPost hs0.read_aead.ctx._pad0 hs0.write_aead.ctx._pad0 m2 (by
                    refine (congrArg (fun x : SSL_HANDSHAKE =>
                      (Eq (x.toBytes.At hsPtr) ⋆ R_all) m2) ?_).mp hm2
                    conv => lhs; rw [hZero0]
                    rfl)
                  refine FC.Head.wpRoInd_unroll_group fun J hJ => ?_
                  by_cases hskip : ch1Len = 0#64 ∨ ch1Ptr = 0#64
                  · rw [ite_eq_left hskip] at hp
                    rcases hskip with rfl | rfl
                    · sym => fsteps
                    · sym => fsteps
                  · rw [ite_eq_right hskip] at hp
                    simp only [not_or] at hskip
                    have hpos : 0#64 < ch1Len := by
                      rw [BitVec.lt_def]; change 0 < ch1Len.toNat
                      have : ch1Len.toNat ≠ 0 := fun h => hskip.1 (BitVec.eq_of_toNat_eq h); omega
                    sym =>
                      fsteps
                      ftactic =>
                        refine ⟨_, X, hTrUpd _ _ _ _ hp, ?_, fun _ _ _ _ hx => hx⟩
                        rintro ⟨rc, ⟨⟩⟩ m3 h3
                        dsimp only at h3
                        by_cases hrc0 : rc = 0#32
                        · rw [ite_eq_left hrc0] at h3; subst hrc0; sym => fsteps
                        · rw [ite_eq_right hrc0] at h3; sym => fsteps)
      by_cases hskip : ch1Len = 0#64 ∨ ch1Ptr = 0#64
      · rw [ite_eq_left hskip] at hBranch
        rcases hBranch with ⟨R, hmR, hQ⟩
        refine hCore R hmR fun rdPad wrPad m2 hm2 => ?_
        rw [ite_eq_left hskip]
        exact hQ rdPad wrPad m2 hm2
      · rw [ite_eq_right hskip] at hBranch
        by_cases hovf : trCap.toNat < ch1Len.toNat
        · rw [ite_eq_left hovf] at hBranch
          rcases hBranch with ⟨R, hmR, hQ⟩
          refine hCore R hmR fun rdPad wrPad m2 hm2 => ?_
          rw [ite_eq_right hskip]
          let hsI := hsInitVal c mPtr xPtr trBuf trCap rdPad wrPad
          have hf := sep_slice_focus hsPtr hsI.toBytes 2752 48 248 R m2
            (SSL_HANDSHAKE.toBytes_length hsI) (by decide) (by decide) hm2
          rw [SSL_HANDSHAKE.slice_transcript] at hf
          dsimp only [bsslTranscriptUpdateSpec]
          refine ⟨BufferedTranscript.init trCap.toNat, none, trBuf,
            Eq ((hsI.toBytes.drop (48 + 248)).At (hsPtr + 48#64 + 248#64)) ⋆
              (Eq ((hsI.toBytes.take 48).At hsPtr) ⋆ R), ?_⟩
          simp only [BufferedTranscript.init, Bool.false_eq_true, ↓reduceIte, List.length_nil,
            Nat.sub_zero, hovf]
          have hst : TranscriptStructMem ro (hsPtr + 48#64)
              (BufferedTranscript.init trCap.toNat) none trBuf
              (hsI.transcript.toBytes.At (hsPtr + 48#64)) := transcriptInitVal_structMem ro _ _ _
          refine ⟨sep_mono (fun _ hx => hx ▸ hst) hf, fun m3 hm3 => ?_⟩
          rcases sep_iff.mp hm3 with ⟨mTr, mRest, hu, hd, hTrM, hRest⟩
          obtain ⟨tr', rfl, hTrStruct⟩ :=
            transcriptStructMem_materialize_none (bt := { BufferedTranscript.init trCap.toNat with
              err := true }) rfl hTrM
          have h3 : (Eq (tr'.At (hsPtr + 48#64)) ⋆ _) m3 :=
            sep_iff.mpr ⟨tr'.At (hsPtr + 48#64), mRest, hu, hd, rfl, hRest⟩
          have hrep := sep_slice_repack hsPtr hsI.toBytes tr'.toBytes
            (hsI.set_transcript tr').toBytes 2752 48 248 R m3
            (SSL_HANDSHAKE.toBytes_length hsI) (SSL_TRANSCRIPT.toBytes_length tr')
            (by decide) (by decide) (SSL_HANDSHAKE.set_transcript_toBytes hsI tr') h3
          exact hQ rdPad wrPad tr' m3 hTrStruct hrep
        · rw [ite_eq_right hovf] at hBranch
          rcases hBranch with ⟨ch1Bs, R, hch1L, hmR, hfr, hQ⟩
          -- Carry `m.inter ro.mem = ∅` if `ch1Bs` is read from `.rodata`
          let R_all : Mem 64 → Prop :=
            fun mr => (region trBuf trCap.toNat ⋆ R) mr ∧
              (m.inter ro.mem = ∅ → mr.inter ro.mem = ∅)
          have hmR_all : (region hsPtr 2752 ⋆ R_all) m := by
            rcases sep_iff.mp (by fperm hmR :
                (region hsPtr 2752 ⋆ (region trBuf trCap.toNat ⋆ R)) m) with
              ⟨m1, m2, hu, hd, h1, h2⟩
            refine sep_iff.mpr ⟨m1, m2, hu, hd, h1, h2, fun hdisj =>
              mem_inter_empty_iff.mpr fun k hk =>
                mem_inter_empty_iff.mp hdisj k (hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inr hk))⟩
          have hHsRo : m.inter ro.mem = ∅ → ∀ m1, region hsPtr 2752 m1 → m1.inter ro.mem = ∅ :=
            fun hdisj => region_inter_ro_of_sep hdisj hmR_all
          refine hCore R_all hmR_all fun rdPad wrPad m2 hm2 => ?_
          rw [ite_eq_right hskip]
          let hsI := hsInitVal c mPtr xPtr trBuf trCap rdPad wrPad
          have hm2Disj : m.inter ro.mem = ∅ → m2.inter ro.mem = ∅ := fun hdisj => by
            rcases sep_iff.mp hm2 with ⟨mA, mB, hu, _, rfl, _, hBdisj⟩
            refine mem_inter_empty_iff.mpr fun k hk => ?_
            rw [← hu] at hk
            rcases ExtHashMap.mem_union_iff.mp hk with h1 | h2
            · exact mem_inter_empty_iff.mp (hHsRo hdisj (hsI.At hsPtr)
                ⟨hsI.toBytes, SSL_HANDSHAKE.toBytes_length hsI, rfl⟩) k h1
            · exact mem_inter_empty_iff.mp (hBdisj hdisj) k h2
          have hm2Plain : (Eq (hsI.At hsPtr) ⋆ region trBuf trCap.toNat ⋆ R) m2 := by
            have h := sep_mono_r (fun _ x => x.1) hm2; fperm h
          have hf := sep_slice_focus hsPtr hsI.toBytes 2752 48 248 (region trBuf trCap.toNat ⋆ R) m2
            (SSL_HANDSHAKE.toBytes_length hsI) (by decide) (by decide) (by fperm hm2Plain)
          rw [SSL_HANDSHAKE.slice_transcript] at hf
          dsimp only [bsslTranscriptUpdateSpec]
          refine ⟨BufferedTranscript.init trCap.toNat, none, trBuf,
            Eq ((hsI.toBytes.drop (48 + 248)).At (hsPtr + 48#64 + 248#64)) ⋆
              Eq ((hsI.toBytes.take 48).At hsPtr) ⋆ R, ?_⟩
          simp only [BufferedTranscript.init, Bool.false_eq_true, ↓reduceIte, List.length_nil,
            Nat.sub_zero, hovf]
          have hst : TranscriptStructMem ro (hsPtr + 48#64)
              (BufferedTranscript.init trCap.toNat) none trBuf
              (hsI.transcript.toBytes.At (hsPtr + 48#64)) := transcriptInitVal_structMem ro _ _ _
          have hbuf0 : TranscriptBufMem trBuf (BufferedTranscript.init trCap.toNat) =
              region trBuf trCap.toNat := by
            funext mb; simp only [TranscriptBufMem, BufferedTranscript.init, List.length_nil,
              Nat.sub_zero, BitVec.add_zero, list_At_nil_eq_empty, eq_empty_eq_emp, emp_sep]
          have hState : (TranscriptStateMem ro (hsPtr + 48#64)
              (BufferedTranscript.init trCap.toNat) none trBuf ⋆
              (Eq ((hsI.toBytes.drop (48 + 248)).At (hsPtr + 48#64 + 248#64)) ⋆
                Eq ((hsI.toBytes.take 48).At hsPtr) ⋆ R)) m2 := by
            dsimp only [TranscriptStateMem]; rw [hbuf0]
            have h1 := sep_mono (fun _ hx => hx ▸ hst) hf
            fperm h1
          refine ⟨ch1Bs, hch1L, hState, ?_, fun m3 hm3 => ?_⟩
          · intro mr hmr
            rcases sep_iff.mp hmr with ⟨m12, m3', hu1, hd1, _, hm3'⟩
            obtain ⟨R', hch⟩ := hfr m3' hm3'
            have hc : (Eq m12 ⋆ (Eq (ch1Bs.At ch1Ptr) ⋆ R')) mr :=
              sep_iff.mpr ⟨m12, m3', hu1, hd1, rfl, hch⟩
            exact ⟨Eq m12 ⋆ R', by fperm hc⟩
          · dsimp only [TranscriptStateMem, TranscriptBufMem] at hm3
            have hupd : BufferedTranscript.update
                  (BufferedTranscript.init trCap.toNat) ch1Bs =
                (true, { BufferedTranscript.init trCap.toNat with buffer := ch1Bs }) := by
              unfold BufferedTranscript.update BufferedTranscript.init
              simp [show ¬ ch1Bs.length > trCap.toNat by omega]
            have hupd2 : ((BufferedTranscript.init trCap.toNat).update ch1Bs).2 =
                { BufferedTranscript.init trCap.toNat with buffer := ch1Bs } := by
              rw [hupd]
            have hmdNone : (((BufferedTranscript.init trCap.toNat).update ch1Bs).2).md? = none := by
              rw [hupd2]; rfl
            have hchLenBv : BitVec.ofNat 64 ch1Bs.length = ch1Len := by rw [hch1L]; simp
            rcases sep_iff.mp (by fperm hm3 :
                (TranscriptStructMem ro (hsPtr + 48#64)
                  ((BufferedTranscript.init trCap.toNat).update ch1Bs).2 none trBuf ⋆ _) m3) with
              ⟨mTr, mRest, hu, hd, hTrM, hRest⟩
            obtain ⟨tr', rfl, hTrStruct⟩ :=
              transcriptStructMem_materialize_none hmdNone hTrM
            have h3 : (Eq (tr'.At (hsPtr + 48#64)) ⋆
                (Eq ((hsI.toBytes.drop (48 + 248)).At (hsPtr + 48#64 + 248#64)) ⋆
                  (Eq ((hsI.toBytes.take 48).At hsPtr) ⋆
                    (Eq (ch1Bs.At trBuf) ⋆
                      region (trBuf + ch1Len) (trCap.toNat - ch1Len.toNat) ⋆ R)))) m3 := by
              have hcomb : (Eq (tr'.At (hsPtr + 48#64)) ⋆ _) m3 :=
                sep_iff.mpr ⟨tr'.At (hsPtr + 48#64), mRest, hu, hd, rfl, hRest⟩
              have hupd' := hupd; dsimp only [BufferedTranscript.init] at hupd'
              rw [hupd'] at hcomb; dsimp only at hcomb; rw [hchLenBv, hch1L] at hcomb
              fperm hcomb
            have hrep := sep_slice_repack hsPtr hsI.toBytes tr'.toBytes
              (hsI.set_transcript tr').toBytes 2752 48 248
              (Eq (ch1Bs.At trBuf) ⋆ region (trBuf + ch1Len) (trCap.toNat - ch1Len.toNat) ⋆ R) m3
              (SSL_HANDSHAKE.toBytes_length hsI) (SSL_TRANSCRIPT.toBytes_length tr')
              (by decide) (by decide) (SSL_HANDSHAKE.set_transcript_toBytes hsI tr') h3
            simp only [show (1#32 = 0#32) = False by decide, ↓reduceIte]
            exact hQ rdPad wrPad tr' m3 hTrStruct (by fperm hrep)

#assert_std3 bssl_ssl_handshake_init_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Handshake
