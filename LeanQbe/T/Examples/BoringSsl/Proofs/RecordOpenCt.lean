/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Rodata
public import LeanQbe.T.WP
public import LeanQbe.T.WPGen
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.CT.SmoothCTAlloc
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.BoringSsl.Types
public import LeanQbe.T.Examples.BoringSsl.Spec
public import LeanQbe.T.Examples.BoringSsl.Record
public import LeanQbe.T.Examples.BoringSsl.FullMod
public import LeanQbe.T.Examples.BoringSsl.Proofs.Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.Record
public import LeanQbe.T.Examples.BoringSsl.Proofs.RecordOpen
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.WnfSyntax
meta import LeanQbe.T.Logic.TailrecLoopSyntax
meta import LeanQbe.T.Native.Std3Guard

/-!
# Headline `bssl_tls_open_record` WP, Constant-Time Proofs, & Witnesses (`Proofs.RecordOpenCt`)

Imports `Proofs.RecordOpen` and proves:
1. Full `bssl_tls_open_record_wp` across all upstream `ssl/tls_record.cc:115-260` alert & valid
   paths, plus `bssl_tls_open_record_refines_spec` (`Spec.tlsRecordOpenBssl`) and
   `bssl_tls_open_record_refines_wire` (`Spec.tlsRecordOpenBsslWire`).
2. Constant-time security (`bssl_tls_open_record_doit`, `wpGenRo_ct_bssl_unpad_rev_loop`,
   `bssl_unpad_rev_scan_is_ct`, `bssl_unpad_rev_scan_smooth_ct`,
   `bssl_unpad_rev_scan_noninterference`) proving deterministic `LeakTrace` independent of secret
   plaintext bytes and padding zero count.
3. Concrete non-vacuous `Func.wpRoInd` and CT witnesses (valid padded record, all-zero `-51`,
   post-AEAD bad-MAC `-20`, post-AEAD outer-type `-50`, and padding-count CT noninterference).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.RecordOpenCt

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Types LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.LibCrypto LeanQbe.T.Examples.BoringSsl.Record
open LeanQbe.T.Examples.BoringSsl.Proofs.Base LeanQbe.T.Examples.BoringSsl.Proofs.Record
open LeanQbe.T.Examples.BoringSsl.Proofs.RecordOpen
open scoped LeanQbe.T.FC

/-! ## 1. Full `bssl_tls_open_record_wp` & `BoringSsl.Spec` Refinement -/

public section

/-- Full `Func.wpRoInd` verification of `bssl_tls_open_record` across every upstream
`ssl/tls_record.cc:115-260` error alert and valid decryption path, invoking `.callInd aead->openv`,
zeroizing `nonce[12]` and `inner_buf`, running the branchless reverse-unpadding scan, and updating
`actx->seq := seq + 1`, `*out_len`, and `*out_type`. -/
public theorem bssl_tls_open_record_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (c : Tls13Cipher) (key : List UInt8) (aead : EVP_AEAD)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" bsslMemcpySpec)
    (hNonce : Γ.Has "rec_build_nonce" recBuildNonceSpec)
    (hOpenv : ∀ (st : C0Arr (BitVec 64) 70) xs mu Qu Xu,
      aeadOpenvSpec c key st xs mu Qu Xu →
      Ψ aead.openv [i64, i64, i64, i64, i64, i64] [i32] xs mu Qu Xu) :
    ∀ xs m Q X, bsslTlsOpenRecordSpec ro c key aead xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls_open_record_body xs m Q X := by
  rintro ⟨actxPtr, recPtr, recLen, outPtPtr, outLenPtr, outTypePtr, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wpRoInd, bssl_tls_open_record_body, bsslTlsOpenRecordSpec] at hspec ⊢
  refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl ?_ ?_)
  · intro hlt5
    have hlt5N : recLen.toNat < 5 := by
      dsimp only [vals, Arg.val, liftCmp, CmpOp.evalBits] at hlt5; simpa [BitVec.ult] using hlt5
    rw [ite_eq_left (Or.inl hlt5N)] at hspec; sym => fsteps_nogrp
  intro hge5
  have hge5N : 5 ≤ recLen.toNat := by
    dsimp only [vals, Arg.val, liftCmp, CmpOp.evalBits] at hge5
    simp only [BitVec.ult, decide_eq_false_iff_not] at hge5
    have : (5 : BitVec 64).toNat = 5 := rfl; omega
  refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl ?_ ?_)
  · intro hnull
    have hrec0 : recPtr = 0#64 := eq_of_cmp_eq_true hnull
    rw [ite_eq_left (Or.inr hrec0)] at hspec; sym => fsteps_nogrp
  intro hnonNull
  have hrecNe : recPtr ≠ 0#64 := ne_of_cmp_eq_false hnonNull
  rw [ite_eq_right (by intro h; rcases h with h | h; omega; exact hrecNe h)] at hspec
  rcases hspec with ⟨recBs, R_rec, hrecL, hmRec, hspec⟩
  obtain ⟨b0, b1, b2, b3, b4, rest, rfl⟩ := open_recBs_cons5 (recBs := recBs) (by omega)
  have hmaxRec : (b0 :: b1 :: b2 :: b3 :: b4 :: rest).length < 2 ^ 64 := hrecL ▸ recLen.isLt
  have hld3 : loadVal (roLoadMem ro.mem m) i8 (recPtr + BitVec.signExtend 64 (3 : BitVec 32)) =
      some b3.toBitVec := by
    rw [bv64_sext_3]
    simpa using load_byte_off_ro ro recPtr (b0 :: b1 :: b2 :: b3 :: b4 :: rest)
      (b0 :: b1 :: b2 :: b3 :: b4 :: rest).length 3 R_rec m rfl (by simp) hmaxRec hmRec
  have hld4 : loadVal (roLoadMem ro.mem m) i8 (recPtr + BitVec.signExtend 64 (4 : BitVec 32)) =
      some b4.toBitVec := by
    rw [bv64_sext_4]
    simpa using load_byte_off_ro ro recPtr (b0 :: b1 :: b2 :: b3 :: b4 :: rest)
      (b0 :: b1 :: b2 :: b3 :: b4 :: rest).length 4 R_rec m rfl (by simp) hmaxRec hmRec
  sym =>
    fstep; fstep; ftactic => refine FC.Head.head_wpRoInd_load rfl hld3 ?_
    fstep; fstep; fstep; fstep; fstep; ftactic => refine FC.Head.head_wpRoInd_load rfl hld4 ?_
    fstep; fstep; fstep; fstep
    ftactic =>
      rw [bv64_sext_8_mod64, bv64_u16be_eq]
      let wireLen : Nat := b3.toNat * 256 + b4.toNat
      have hwireLt : wireLen < 65536 := by
        have := b3.toBitVec.isLt; have := b4.toBitVec.isLt
        dsimp only [wireLen, UInt8.toNat] at *; omega
      have h5AddNat : ((5 : BitVec 64) + BitVec.ofNat 64 wireLen).toNat = 5 + wireLen := by
        wnf; omega
      dsimp only at hspec
      refine FC.Head.head_wpRoInd_jnz rfl ?_ ?_
      · intro hneLen
        have hneN : 5 + wireLen ≠ recLen.toNat := by
          intro h; apply absurd hneLen
          have heqBv : (5 : BitVec 64) + BitVec.ofNat 64 wireLen = recLen :=
            BitVec.eq_of_toNat_eq (by rw [h5AddNat]; exact h)
          rw [show (b3.toBitVec.toNat * 256 + b4.toBitVec.toNat) = wireLen from rfl, heqBv]; simp
        rw [ite_eq_left hneN] at hspec; sym => fsteps_nogrp
      intro heqLen
      have heqN : 5 + wireLen = recLen.toNat := by
        have heqBv : (5 : BitVec 64) + BitVec.ofNat 64 wireLen = recLen :=
          eq_of_cmp_ne_false heqLen
        rw [← h5AddNat, heqBv]
      have hnotNe : ¬ (5 + wireLen ≠ recLen.toNat) := Classical.not_not.mpr heqN
      rw [ite_eq_right hnotNe] at hspec
      have hld1 : loadVal (roLoadMem ro.mem m) i8
          (recPtr + BitVec.signExtend 64 (1 : BitVec 32)) = some b1.toBitVec := by
        rw [show BitVec.signExtend 64 (1 : BitVec 32) = 1#64 from bv64_signExtend_one]
        simpa using load_byte_off_ro ro recPtr (b0 :: b1 :: b2 :: b3 :: b4 :: rest)
          (b0 :: b1 :: b2 :: b3 :: b4 :: rest).length 1 R_rec m rfl (by simp) hmaxRec hmRec
      have hld2 : loadVal (roLoadMem ro.mem m) i8
          (recPtr + BitVec.signExtend 64 (2 : BitVec 32)) = some b2.toBitVec := by
        rw [bv64_sext_2]
        simpa using load_byte_off_ro ro recPtr (b0 :: b1 :: b2 :: b3 :: b4 :: rest)
          (b0 :: b1 :: b2 :: b3 :: b4 :: rest).length 2 R_rec m rfl (by simp) hmaxRec hmRec
      sym =>
        fstep; fstep; ftactic => refine FC.Head.head_wpRoInd_load rfl hld1 ?_
        fstep; fstep; fstep; fstep; fstep; ftactic => refine FC.Head.head_wpRoInd_load rfl hld2 ?_
        fstep; fstep; fstep; fstep; fstep; fstep
        ftactic =>
          rw [show (8 : BitVec 32).toNat % 32 = 8 from rfl, bv32_u16be_eq]
          refine FC.Head.head_wpRoInd_jnz rfl ?_ ?_
          · intro hbadVer
            have hbadV : b1 ≠ 0x03 ∨ b2 ≠ 0x03 := by
              by_cases h1 : b1 = 0x03
              · by_cases h2 : b2 = 0x03
                · exfalso; rw [(rec_ver_eq_771_iff b1 b2).mpr ⟨h1, h2⟩] at hbadVer
                  exact absurd hbadVer (by decide)
                · exact Or.inr h2
              · exact Or.inl h1
            rw [ite_eq_left hbadV] at hspec; sym => fsteps_nogrp
          intro hokVer
          obtain ⟨rfl, rfl⟩ := (rec_ver_eq_771_iff b1 b2).mp (eq_of_cmp_ne_false hokVer)
          rw [ite_eq_right (by intro h; rcases h with h | h <;> exact h rfl)] at hspec
          refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl ?_ ?_)
          · intro hovf
            have hovfN : wireLen > Spec.bsslMaxEncryptedLen := by
              dsimp only [vals, Arg.val, liftCmp, CmpOp.evalBits,
                Spec.bsslMaxEncryptedLen] at hovf ⊢
              simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hovf
              have hlt64 : b3.toBitVec.toNat * 256 + b4.toBitVec.toNat < 2 ^ 64 :=
                Nat.lt_trans hwireLt (by omega)
              rw [Nat.mod_eq_of_lt hlt64, show (16704 : BitVec 64).toNat = 16704 from rfl] at hovf
              dsimp only [wireLen, UInt8.toNat] at *; omega
            rw [ite_eq_left hovfN] at hspec; sym => fsteps_nogrp
          intro hnotOvf
          have hmaxW : wireLen ≤ 16704 := by
            dsimp only [vals, Arg.val, liftCmp, CmpOp.evalBits] at hnotOvf
            simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at hnotOvf
            have hlt64 : b3.toBitVec.toNat * 256 + b4.toBitVec.toNat < 2 ^ 64 :=
              Nat.lt_trans hwireLt (by omega)
            rw [Nat.mod_eq_of_lt hlt64, show (16704 : BitVec 64).toNat = 16704 from rfl] at hnotOvf
            dsimp only [wireLen, UInt8.toNat] at *; omega
          have hnotOvfP : ¬ (wireLen > Spec.bsslMaxEncryptedLen) := by
            dsimp only [Spec.bsslMaxEncryptedLen]; omega
          rw [ite_eq_right hnotOvfP] at hspec
          refine FC.Head.wpRoInd_join_group (ts := []) (fun () ml => m = ml ∧ Q (-80#64, ()) m)
            (by rintro _ ⟨⟩ ml ⟨rfl, hQ80⟩; sym => fsteps_nogrp) (fun J80 hJ80 => ?_)
          by_cases hPtrNull :
              actxPtr = 0#64 ∨ outPtPtr = 0#64 ∨ outLenPtr = 0#64 ∨ outTypePtr = 0#64
          · rw [ite_eq_left hPtrNull] at hspec
            refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl
              (fun _ => hJ80 () m ⟨rfl, hspec⟩) fun h1 => ?_)
            refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl
              (fun _ => hJ80 () m ⟨rfl, hspec⟩) fun h2 => ?_)
            refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl
              (fun _ => hJ80 () m ⟨rfl, hspec⟩) fun h3 => ?_)
            refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl
              (fun _ => hJ80 () m ⟨rfl, hspec⟩) fun h4 => ?_)
            exfalso; rcases hPtrNull with h | h | h | h
            · exact ne_of_cmp_eq_false h1 h
            · exact ne_of_cmp_eq_false h2 h
            · exact ne_of_cmp_eq_false h3 h
            · exact ne_of_cmp_eq_false h4 h
          rw [ite_eq_right hPtrNull] at hspec
          have haNe : actxPtr ≠ 0#64 := fun h => hPtrNull (Or.inl h)
          have hopNe : outPtPtr ≠ 0#64 := fun h => hPtrNull (Or.inr (Or.inl h))
          have holNe : outLenPtr ≠ 0#64 := fun h => hPtrNull (Or.inr (Or.inr (Or.inl h)))
          have hotNe : outTypePtr ≠ 0#64 := fun h => hPtrNull (Or.inr (Or.inr (Or.inr h)))
          rcases hspec with ⟨actx, R_actx, hmActx, hspec⟩
          by_cases hCtxBad : actx.ctx.aead = 0#64 ∨ actx.seq + 1#64 = 0#64
          · rw [ite_eq_left hCtxBad] at hspec
            sym =>
              fsteps_nogrp
              all_goals ftactic =>
                first | exact ⟨rfl, hspec⟩
                      | (exfalso; rcases hCtxBad with h | h <;> contradiction)
          rw [ite_eq_right hCtxBad] at hspec
          have haeadNe : actx.ctx.aead ≠ 0#64 := fun h => hCtxBad (Or.inl h)
          have hseqAddNe : actx.seq + 1#64 ≠ 0#64 := fun h => hCtxBad (Or.inr h)
          have hseqNe : actx.seq ≠ 0xffffffffffffffff#64 := fun h =>
            hseqAddNe ((bv64_add_one_eq_zero_iff actx.seq).mpr h)
          sym =>
            fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
            fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
            · fsteps_nogrp
              ftactic =>
                have hlt16 : wireLen < 16 := by dsimp only [wireLen, UInt8.toNat]; wnf at *; omega
                rw [ite_eq_left hlt16] at hspec; rw [neg_zext_20]; exact hspec
            · fstep
              ftactic =>
                have hge16 : 16 ≤ wireLen := by dsimp only [wireLen, UInt8.toNat]; wnf at *; omega
                have hnot16 : ¬ wireLen < 16 := by omega
                rw [ite_eq_right hnot16] at hspec
                rcases hspec with ⟨R_ro, outPtOld, oldLen, oldType, R, hmFull, hdisj, hro, hOutcome⟩
                have hrestL : rest.length = wireLen := by
                  simp only [List.length_cons] at hrecL; omega
                let recBs : List UInt8 := b0 :: 0x03 :: 0x03 :: b3 :: b4 :: rest
                let Rro : Mem 64 → Prop := withRoDisj' R ro.mem
                have hmFullR : (Eq (actx.At actxPtr) ⋆ bytes recPtr recBs ⋆
                    bytes outPtPtr outPtOld ⋆ cell64 outLenPtr oldLen ⋆
                    cell (t := i8) outTypePtr oldType ⋆ Rro) m := sep_carry_ro_disj' hdisj hmFull
                have hdBase := open_hdBase hdisj hmFull; clear hmRec hmActx hmFull
                refine FC.Head.head_wpRoInd_stackalloc hmFullR
                  ⟨by decide, ⟨16, rfl⟩, by decide⟩ ?_
                intro innerBuf segIn _ hInL hdIn m2 hm2 doneIn hdoneIn
                refine wpRoInd_zero_init_loop (by decide) hInL (by framecalc) ?_
                intro m3 hm3
                have hm3Clean : (bytes innerBuf (List.replicate 16688 0) ⋆
                    Eq (actx.At actxPtr) ⋆ bytes recPtr recBs ⋆ bytes outPtPtr outPtOld ⋆
                    cell64 outLenPtr oldLen ⋆ cell (t := i8) outTypePtr oldType ⋆ Rro) m3 := by
                  dsimp only [Rro] at hm3 ⊢; framecalc
                clear hm3 hm2 hmFullR
                refine FC.Head.head_wpRoInd_stackalloc hm3Clean
                  ⟨by decide, ⟨16, rfl⟩, by decide⟩ ?_
                intro noncePtr segN _ hNL hdN m6 hm6 doneN hdoneN
                let nonceBs := Tls13.tls13RecordNonce
                  (c0ArrToByteList actx.fixed_nonce) (UInt64.ofBitVec actx.seq)
                have hnonceL : nonceBs.length = 12 :=
                  Tls13.tls13RecordNonce_length _ _ (c0ArrToByteList_length' _)
                sym =>
                  fsteps_nogrp; fcall! hNonce
                  ftactic =>
                    have hm6' := repack_mem' (bytes noncePtr nonceBs ⋆
                        bytes innerBuf (List.replicate 16688 0) ⋆ Eq (actx.At actxPtr) ⋆
                        bytes recPtr recBs ⋆ bytes outPtPtr outPtOld ⋆ cell64 outLenPtr oldLen ⋆
                        cell (t := i8) outTypePtr oldType ⋆ Rro) hm fun hm => by
                      rw [show (BitVec.signExtend 64 (0 : BitVec 32)).toNat + 592 = 592 from rfl,
                        show (592 : Nat) + 12 = 604 from rfl, SSL_AEAD_CTX.slice_fixed_nonce,
                        SSL_AEAD_CTX.set_fixed_nonce_toBytes, c0ArrToBytes_u8_eq',
                        show actx.set_fixed_nonce actx.fixed_nonce = actx by cases actx; rfl] at hm
                      framecalc
                    clear hm
                    refine FC.Head.head_wpRoInd_stackalloc hm6' ⟨by decide, ⟨2, rfl⟩, by decide⟩ ?_
                    intro iovPtr segIov _ hIovL hdIov m7 hm7 doneIov hdoneIov
                    have hm7Rec : (Eq ((CRYPTO_IOVEC.fromBytes segIov).At iovPtr) ⋆
                        bytes noncePtr nonceBs ⋆ bytes innerBuf (List.replicate 16688 0) ⋆
                        Eq (actx.At actxPtr) ⋆ bytes recPtr recBs ⋆ bytes outPtPtr outPtOld ⋆
                        cell64 outLenPtr oldLen ⋆ cell (t := i8) outTypePtr oldType ⋆ Rro) m7 := by
                      dsimp only [CRYPTO_IOVEC.At]
                      rw [CRYPTO_IOVEC.toBytes_fromBytes segIov hIovL]; framecalc
                    clear hm7
                    sym =>
                      fstep; fstep; fstep; fstep; fstep; fstep; fstep
                      fstep; fstep; fstep; fstep; fstep; fstep; fstep
                      ftactic =>
                        let iovV : CRYPTO_IOVEC :=
                          ⟨innerBuf, recPtr + 5#64, BitVec.ofNat 64 wireLen⟩
                        refine FC.Head.head_wpRoInd_stackalloc
                          (H := Eq (iovV.At iovPtr) ⋆ bytes noncePtr nonceBs ⋆
                            bytes innerBuf (List.replicate 16688 0) ⋆ Eq (actx.At actxPtr) ⋆
                            bytes recPtr recBs ⋆ bytes outPtPtr outPtOld ⋆ cell64 outLenPtr oldLen ⋆
                            cell (t := i8) outTypePtr oldType ⋆ Rro)
                          ?_ ⟨by decide, ⟨2, rfl⟩, by decide⟩ ?_
                        · simp only [BitVec.add_zero] at *; framecalc
                        intro adPtr segAd _ hAdL hdAd m8 hm8 doneAd hdoneAd
                        let innerLen := wireLen - 16
                        have hm8Rec : (Eq ((CRYPTO_IVEC.fromBytes segAd).At adPtr) ⋆
                            Eq (iovV.At iovPtr) ⋆ bytes noncePtr nonceBs ⋆
                            bytes innerBuf (List.replicate innerLen 0) ⋆
                            bytes (innerBuf + BitVec.ofNat 64 innerLen)
                              (List.replicate (16688 - innerLen) 0) ⋆
                            Eq (actx.At actxPtr) ⋆ bytes recPtr [b0, 0x03, 0x03, b3, b4] ⋆
                            bytes (recPtr + 5#64) rest ⋆ bytes outPtPtr outPtOld ⋆
                            cell64 outLenPtr oldLen ⋆ cell (t := i8) outTypePtr oldType ⋆
                            Rro) m8 := by
                          have hIS := bytes_append_eq' innerBuf (List.replicate innerLen 0)
                            (List.replicate (16688 - innerLen) 0)
                            (by rw [List.length_replicate, List.length_replicate]; omega)
                          rw [List.length_replicate, ← replicate_add_eq',
                            show innerLen + (16688 - innerLen) = 16688 by omega] at hIS
                          have hRS := bytes_append_eq' recPtr [b0, 0x03, 0x03, b3, b4] rest
                            (by simp [hrestL]; omega)
                          dsimp only [CRYPTO_IVEC.At]
                          rw [CRYPTO_IVEC.toBytes_fromBytes segAd hAdL]
                          rw [← hIS, show recBs = [b0, 0x03, 0x03, b3, b4] ++ rest from rfl,
                            ← hRS] at hm8
                          framecalc
                        have hdM8 : m8.inter ro.mem = ∅ :=
                          open_hdM8 hIovL hNL hnonceL hInL hdAd hdIov hdN hdIn hdBase hm8
                        clear hm8 hm3Clean hm6 hm6' hm7Rec
                        have hOpenvCur := hOpenv actx.ctx.state
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine FC.Head.head_wpRoInd_callInd rfl
                              (vs := (actxPtr + 24#64, iovPtr, 1#64, noncePtr, adPtr, 1#64, ()))
                              (by simp [vals, Arg.val, bv64_signExtend_zero, BitVec.add_zero]) ?_
                            apply hOpenvCur
                            let adV : CRYPTO_IVEC := { «in» := recPtr, len := 5#64 }
                            let Ropen : Mem 64 → Prop :=
                              bytes actxPtr (actx.toBytes.take 24) ⋆
                              bytes (actxPtr + 584#64) (actx.toBytes.drop 584) ⋆
                              bytes (innerBuf + BitVec.ofNat 64 innerLen)
                                (List.replicate (16688 - innerLen) 0) ⋆
                              bytes outPtPtr outPtOld ⋆ cell64 outLenPtr oldLen ⋆
                              cell (t := i8) outTypePtr oldType ⋆ Rro
                            refine ⟨iovV, adV, c0ArrToBytes (c0ScalarToBytes 8 64) actx.ctx.state,
                              rest, List.replicate innerLen 0, nonceBs, [b0, 0x03, 0x03, b3, b4],
                              Ropen, rfl, rfl,
                              by rw [← SSL_AEAD_CTX.slice_ctx_state]
                                 simp [SSL_AEAD_CTX.toBytes_length],
                              rfl, by dsimp only [iovV]; rw [hrestL]; wnf; omega, by omega,
                              by rw [List.length_replicate, hrestL], hnonceL, rfl, ?_, ?_⟩
                            · dsimp only [iovV, adV, Ropen]; simp only [BitVec.add_zero] at *
                              rw [ssl_aead_ctx_split_state' actx actxPtr] at *; framecalc
                            intro rc outBs m9 houtBsL hOpenRes hm9
                            have hmPostOpen := open_post_openv_pack rfl rfl rfl rfl
                              (by simp [hrestL]; omega) hm9
                            dsimp only [iovV, adV] at hmPostOpen; clear hm9 hm8Rec
                            refine FC.Head.head_wpRoInd_let ?_
                            dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift1, i32, i64]
                            refine FC.Head.head_wpRoInd_let ?_
                            dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
                            refine FC.Head.head_wpRoInd_call (vs := (noncePtr, 12#64, ()))
                              (by simp [vals, Arg.val, bv64_signExtend_zero])
                              (hMemzero (noncePtr, 12#64, ()) m9 _ _
                                ⟨nonceBs, _, hnonceL, hmPostOpen, fun m10 hm10 => ?_⟩)
                            have hm10' : (bytes innerBuf outBs ⋆
                                bytes (innerBuf + BitVec.ofNat 64 innerLen)
                                  (List.replicate (16688 - innerLen) 0) ⋆
                                Eq (actx.At actxPtr) ⋆ bytes recPtr recBs ⋆
                                bytes outPtPtr outPtOld ⋆ cell64 outLenPtr oldLen ⋆
                                cell (t := i8) outTypePtr oldType ⋆ R ⋆ region noncePtr 12 ⋆
                                region iovPtr 24 ⋆ region adPtr 16) m10 := by
                              rw [show [b0, 0x03, 0x03, b3, b4] ++ rest = recBs from rfl] at hm10
                              framecalc using hm10
                            clear hm10 hmPostOpen
                            have hUnwind : ∀ (rv : BitVec 64) (P : Mem 64 → Prop)
                                (hQP : ∀ mf, P mf → Q (rv, ()) mf) (mOut : Mem 64),
                                (P ⋆ region innerBuf 16688 ⋆ region noncePtr 12 ⋆
                                  region iovPtr 24 ⋆ region adPtr 16) mOut →
                                doneAd (rv, ()) mOut := fun rv P hQP mOut hmOut => by
                              obtain ⟨mA, hmA, hPA⟩ := unwind_stack'
                                (P := P ⋆ region innerBuf 16688 ⋆ region noncePtr 12 ⋆
                                  region iovPtr 24) (by fperm hmOut)
                              obtain ⟨mI, hmI, hPI⟩ := unwind_stack' hPA
                              obtain ⟨mN, hmN, hPN⟩ := unwind_stack' hPI
                              obtain ⟨mIn, hmIn, hPIn⟩ := unwind_stack' hPN
                              exact hdoneAd _ _ ⟨mA, hmA, hdoneIov _ _ ⟨mI, hmI,
                                hdoneN _ _ ⟨mN, hmN, hdoneIn _ _ ⟨mIn, hmIn, hQP mIn hPIn⟩⟩⟩⟩
                            rw [show BitVec.ofNat 64 (b3.toBitVec.toNat * 256 +
                                b4.toBitVec.toNat) - (16 : BitVec 64) =
                                BitVec.ofNat 64 innerLen from
                              BitVec.eq_of_toNat_eq (by
                                dsimp only [innerLen, wireLen, UInt8.toNat]; wnf
                                have : (16 : BitVec 64).toNat = 16 := rfl; omega)]
                            refine bssl_tls_open_record_post_openv_wp hMemzero hMemcpy hrestL hge16
                              hmaxW hseqNe (by rw [houtBsL, hrestL]) hOpenRes hm10' ?_
                            dsimp only at hOutcome ⊢
                            cases hRes : bsslOpenOutcome c ⟨key, c0ArrToByteList actx.fixed_nonce⟩
                                (UInt64.ofBitVec actx.seq) recBs with
                            | err alert =>
                              rw [hRes] at hOutcome; dsimp only [openOutcomePost] at hOutcome ⊢
                              exact fun mO hmO => hUnwind _ _ hOutcome mO (by fperm hmO)
                            | ok content ctype =>
                              rw [hRes] at hOutcome; dsimp only [openOutcomePost] at hOutcome ⊢
                              exact ⟨hOutcome.1, hOutcome.2.1, fun mO hmO =>
                                hUnwind _ _ hOutcome.2.2 mO (by fperm hmO)⟩

section RefinesCorollaries

variable (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) (c : Tls13Cipher) (key : List UInt8)
  (aead : EVP_AEAD)
  {actxPtr recPtr outPtPtr outLenPtr outTypePtr : BitVec 64}
  {actx : SSL_AEAD_CTX} {b3 b4 : UInt8} {rest outPtOld : List UInt8}
  {oldLen : BitVec 64} {oldType : BitVec 8} {R R_ro : Mem 64 → Prop} {m : Mem 64}
  {Q : Post [i64]} {X : XPost}

private theorem bssl_tls_open_record_valid_hdr_wp {res : RecordOpenResult}
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" bsslMemcpySpec)
    (hNonce : Γ.Has "rec_build_nonce" recBuildNonceSpec)
    (hOpenv : ∀ (st : C0Arr (BitVec 64) 70) xs mu Qu Xu,
      aeadOpenvSpec c key st xs mu Qu Xu →
      Ψ aead.openv [i64, i64, i64, i64, i64, i64] [i32] xs mu Qu Xu)
    (hptrs : actxPtr ≠ 0#64 ∧ recPtr ≠ 0#64 ∧ outPtPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧
      outTypePtr ≠ 0#64 ∧ actx.ctx.aead ≠ 0#64 ∧ actx.seq ≠ 0xffffffffffffffff#64)
    (hrestL : rest.length = b3.toNat * 256 + b4.toNat)
    (h16 : 16 ≤ b3.toNat * 256 + b4.toNat) (hle : b3.toNat * 256 + b4.toNat ≤ 16704)
    (hm : (Eq (actx.At actxPtr) ⋆ bytes recPtr (0x17 :: 0x03 :: 0x03 :: b3 :: b4 :: rest) ⋆
      bytes outPtPtr outPtOld ⋆ cell64 outLenPtr oldLen ⋆
      cell (t := i8) outTypePtr oldType ⋆ R) m)
    (hdisj : m.inter ro.mem = ∅) (hro : (Eq (aead.At actx.ctx.aead) ⋆ R_ro) ro.mem)
    (hres : bsslOpenOutcome c ⟨key, c0ArrToByteList actx.fixed_nonce⟩ (UInt64.ofBitVec actx.seq)
      (0x17 :: 0x03 :: 0x03 :: b3 :: b4 :: rest) = res)
    (hQ : openOutcomePost actx actxPtr recPtr outPtPtr outLenPtr outTypePtr
      (0x17 :: 0x03 :: 0x03 :: b3 :: b4 :: rest) outPtOld oldLen oldType R Q res) :
    Func.wpRoInd ro Γ Ψ bssl_tls_open_record_body
      (actxPtr, recPtr, BitVec.ofNat 64 (5 + (b3.toNat * 256 + b4.toNat)),
        outPtPtr, outLenPtr, outTypePtr, ()) m Q X := by
  apply bssl_tls_open_record_wp ro Γ Ψ c key aead hMemzero hMemcpy hNonce hOpenv
  dsimp only [bsslTlsOpenRecordSpec]
  have hlenNat : (BitVec.ofNat 64 (5 + (b3.toNat * 256 + b4.toNat))).toNat =
      5 + (b3.toNat * 256 + b4.toNat) := by wnf; omega
  rcases hptrs with ⟨ha, hr, hop, hol, hot, haead, hseq⟩
  rw [ite_eq_right (by intro h; rcases h with h | h; omega; exact hr h)]
  refine ⟨0x17 :: 0x03 :: 0x03 :: b3 :: b4 :: rest, _, by simp [hrestL, hlenNat]; omega,
    by fperm hm, ?_⟩
  have hseq1 : actx.seq + 1#64 ≠ 0#64 := fun h => hseq ((bv64_add_one_eq_zero_iff actx.seq).mp h)
  dsimp only
  have hc1 : ¬ (5 + (b3.toNat * 256 + b4.toNat) ≠
      (BitVec.ofNat 64 (5 + (b3.toNat * 256 + b4.toNat))).toNat) := by omega
  have hc2 : ¬ ((3 : UInt8) ≠ 3 ∨ (3 : UInt8) ≠ 3) := by
    intro h; rcases h with h | h <;> exact h rfl
  have hc3 : ¬ (b3.toNat * 256 + b4.toNat > Spec.bsslMaxEncryptedLen) := by
    dsimp only [Spec.bsslMaxEncryptedLen]; omega
  have hc4 : ¬ (actxPtr = 0#64 ∨ outPtPtr = 0#64 ∨ outLenPtr = 0#64 ∨ outTypePtr = 0#64) := by
    intro h; rcases h with h | h | h | h <;> contradiction
  have hc5 : ¬ (actx.ctx.aead = 0#64 ∨ actx.seq + 1#64 = 0#64) := by
    intro h; rcases h with h | h <;> contradiction
  have hc6 : ¬ (b3.toNat * 256 + b4.toNat < 16) := by omega
  rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3, ite_eq_right hc4]
  refine ⟨actx, _, by fperm hm, ?_⟩
  rw [ite_eq_right hc5, ite_eq_right hc6]
  exact ⟨R_ro, outPtOld, oldLen, oldType, R, hm, hdisj, hro, by rwa [hres]⟩

/-- Refinement corollary connecting `bssl_tls_open_record_body` directly to `Spec.tlsRecordOpenBssl`
for outer-`0x17`, version-`0x0303` records with `17 ≤ wireLen ≤ 16640`. -/
public theorem bssl_tls_open_record_refines_spec
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" bsslMemcpySpec)
    (hNonce : Γ.Has "rec_build_nonce" recBuildNonceSpec)
    (hOpenv : ∀ (st : C0Arr (BitVec 64) 70) xs mu Qu Xu,
      aeadOpenvSpec c key st xs mu Qu Xu →
      Ψ aead.openv [i64, i64, i64, i64, i64, i64] [i32] xs mu Qu Xu)
    (hptrs : actxPtr ≠ 0#64 ∧ recPtr ≠ 0#64 ∧ outPtPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧
      outTypePtr ≠ 0#64 ∧ actx.ctx.aead ≠ 0#64 ∧ actx.seq ≠ 0xffffffffffffffff#64)
    (hrestL : rest.length = b3.toNat * 256 + b4.toNat)
    (h17 : 17 ≤ b3.toNat * 256 + b4.toNat) (hle : b3.toNat * 256 + b4.toNat ≤ 16640)
    (hm : (Eq (actx.At actxPtr) ⋆ bytes recPtr (0x17 :: 0x03 :: 0x03 :: b3 :: b4 :: rest) ⋆
      bytes outPtPtr outPtOld ⋆ cell64 outLenPtr oldLen ⋆
      cell (t := i8) outTypePtr oldType ⋆ R) m)
    (hdisj : m.inter ro.mem = ∅) (hro : (Eq (aead.At actx.ctx.aead) ⋆ R_ro) ro.mem)
    (hQ : openOutcomePost actx actxPtr recPtr outPtPtr outLenPtr outTypePtr
      (0x17 :: 0x03 :: 0x03 :: b3 :: b4 :: rest) outPtOld oldLen oldType R Q
      (Spec.tlsRecordOpenBssl c ⟨key, c0ArrToByteList actx.fixed_nonce⟩
        (UInt64.ofBitVec actx.seq) (0x17 :: 0x03 :: 0x03 :: b3 :: b4 :: rest))) :
    Func.wpRoInd ro Γ Ψ bssl_tls_open_record_body
      (actxPtr, recPtr, BitVec.ofNat 64 (5 + (b3.toNat * 256 + b4.toNat)),
        outPtPtr, outLenPtr, outTypePtr, ()) m Q X :=
  bssl_tls_open_record_valid_hdr_wp ro Γ Ψ c key aead hMemzero hMemcpy hNonce hOpenv
    hptrs hrestL (by omega) (by omega) hm hdisj hro
    (bsslOpenOutcome_eq_tlsRecordOpenBssl c _ _ b3 b4 rest hrestL h17 hle) hQ

/-- Refinement corollary connecting `bssl_tls_open_record_body` directly to
`Spec.tlsRecordOpenBsslWire` on outer-`0x17`, version-`0x0303` records (`16 ≤ wireLen ≤ 16401`). -/
public theorem bssl_tls_open_record_refines_wire
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" bsslMemcpySpec)
    (hNonce : Γ.Has "rec_build_nonce" recBuildNonceSpec)
    (hOpenv : ∀ (st : C0Arr (BitVec 64) 70) xs mu Qu Xu,
      aeadOpenvSpec c key st xs mu Qu Xu →
      Ψ aead.openv [i64, i64, i64, i64, i64, i64] [i32] xs mu Qu Xu)
    (hptrs : actxPtr ≠ 0#64 ∧ recPtr ≠ 0#64 ∧ outPtPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧
      outTypePtr ≠ 0#64 ∧ actx.ctx.aead ≠ 0#64 ∧ actx.seq ≠ 0xffffffffffffffff#64)
    (hrestL : rest.length = b3.toNat * 256 + b4.toNat)
    (h16 : 16 ≤ b3.toNat * 256 + b4.toNat) (hle : b3.toNat * 256 + b4.toNat ≤ 16401)
    (hm : (Eq (actx.At actxPtr) ⋆ bytes recPtr (0x17 :: 0x03 :: 0x03 :: b3 :: b4 :: rest) ⋆
      bytes outPtPtr outPtOld ⋆ cell64 outLenPtr oldLen ⋆
      cell (t := i8) outTypePtr oldType ⋆ R) m)
    (hdisj : m.inter ro.mem = ∅) (hro : (Eq (aead.At actx.ctx.aead) ⋆ R_ro) ro.mem)
    (hQ : openOutcomePost actx actxPtr recPtr outPtPtr outLenPtr outTypePtr
      (0x17 :: 0x03 :: 0x03 :: b3 :: b4 :: rest) outPtOld oldLen oldType R Q
      (Spec.tlsRecordOpenBsslWire c ⟨key, c0ArrToByteList actx.fixed_nonce⟩
        (UInt64.ofBitVec actx.seq) (0x17 :: 0x03 :: 0x03 :: b3 :: b4 :: rest))) :
    Func.wpRoInd ro Γ Ψ bssl_tls_open_record_body
      (actxPtr, recPtr, BitVec.ofNat 64 (5 + (b3.toNat * 256 + b4.toNat)),
        outPtPtr, outLenPtr, outTypePtr, ()) m Q X :=
  bssl_tls_open_record_valid_hdr_wp ro Γ Ψ c key aead hMemzero hMemcpy hNonce hOpenv
    hptrs hrestL h16 (by omega) hm hdisj hro
    (bsslOpenOutcome_eq_tlsRecordOpenBsslWire c _ _ b3 b4 rest hrestL h16 hle) hQ

end RefinesCorollaries

#assert_std3 bssl_tls_open_record_wp
#assert_std3 bssl_tls_open_record_refines_spec
#assert_std3 bssl_tls_open_record_refines_wire

end

/-! ## 2. Branchless Reverse-Unpadding Constant-Time Proofs (`ObsSem.ct` & `IsSmoothCTAlloc`) -/

private theorem load_byte_off_mem (p : BitVec 64) (bs : List UInt8) (len off : Nat)
    (R : Mem 64 → Prop) (m : Mem 64) (hlen : bs.length = len) (hfit : off < len)
    (hmax : len < 2 ^ 64) (hm : (Eq (bs.At p) ⋆ R) m) :
    loadVal m i8 (p + BitVec.ofNat 64 off) = some (bs[off]'(by omega)).toBitVec := by
  have hf := sep_slice_focus p bs len off 1 R m hlen (by omega) hmax hm
  have hbyte : (bs.drop off).take 1 = Int.toBytes 1 (bs[off]'(by omega)).toBitVec.toInt := by
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero, toBytes_1_bv8]
    simp
  rw [hbyte] at hf
  simpa [BitVec.ofInt_toInt] using loadVal_toBytes_bits (by decide : (Ty.bits 8).bytes ≤ 2 ^ 64) hf

public section

/-- `bssl_tls_open_record` lowers exclusively to hardware DOIT / `FEAT_DIT`-safe instructions. -/
public theorem bssl_tls_open_record_doit :
    tflatIsDoitSafe (reifyFunc bssl_tls_open_record_body) = true := by t_kernel_rfl

/-- Deterministic `SemExt.LeakTrace` of the reverse-unpadding scan in `bssl_tls_open_record`:
depends ONLY on public `(innerBuf, innerLen)`, independent of secret plaintext and padding count. -/
@[expose] public def bsslUnpadRevLoopLeak (innerBuf : BitVec 64) (innerLen : Nat) :
    SemExt.LeakTrace :=
  (List.range innerLen).flatMap (fun rev =>
    [.branch true, .load i8 (innerBuf + BitVec.ofNat 64 (innerLen - 1 - rev))]) ++ [.branch false]

/-- Deterministic `CT.LeakTrace` of `bsslUnpadRevScanFunc` for `Func.IsSmoothCTAlloc`. -/
@[expose] public def bsslUnpadRevLoopLeakAlloc (innerBuf : BitVec 64) (innerLen : Nat) :
    CT.LeakTrace :=
  (List.range innerLen).flatMap (fun rev =>
    [.branch true, .load i8 (innerBuf + BitVec.ofNat 64 (innerLen - 1 - rev))]) ++
  [.branch false, .retFn]

/-- Closed `Func` packaging the exact reverse-unpadding scan AST embedded in
`bssl_tls_open_record_body`. -/
@[expose] public def bsslUnpadRevScanFunc : Func [i64, i64] [i64, i64, i8] :=
  fun _ _ (innerBuf, innerLen, ()) =>
    bsslUnpadRevLoopExpr innerBuf innerLen fun f fi ft => .ret (.var f, .var fi, .var ft, ())

/-- Direct `wpGenRo ro ObsSem.ct` proof for the exact reverse-unpadding loop embedded in
`bssl_tls_open_record_body`: deterministic `LeakTrace` independent of plaintext and padding. -/
public theorem wpGenRo_ct_bssl_unpad_rev_loop {ro : RoState} {Γ : WpEnvG SemExt.LeakTrace}
    {Ψ : CodeSpecEnvG SemExt.LeakTrace} {rs : List Ty} {Q : PostG SemExt.LeakTrace rs}
    {X : XPostG SemExt.LeakTrace} {innerBuf innerLen : BitVec 64} {inner : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {tr₀ : SemExt.LeakTrace}
    {k : Val i64 → Val i64 → Val i8 → Expr Val (ContG SemExt.LeakTrace) rs}
    (hlen : inner.length = innerLen.toNat) (hm : (bytes innerBuf inner ⋆ R) m)
    (hk :
      let (f, fi, ft) := encodeUnpadState (Tls13.tls13UnpadRevLoop inner inner.length (false, 0, 0))
      ((f = 0#64 ∧ Spec.tls13UnpadScanBssl inner = none) ∨
       (f = 1#64 ∧ fi.toNat < inner.length ∧
        Spec.tls13UnpadScanBssl inner = some (inner.take fi.toNat, UInt8.ofBitVec ft))) →
      wpGenRo ro ObsSem.ct Γ Ψ Q X (k f fi ft) m
        (tr₀ ++ bsslUnpadRevLoopLeak innerBuf innerLen.toNat)) :
    wpGenRo ro ObsSem.ct Γ Ψ Q X (bsslUnpadRevLoopExpr innerBuf innerLen k) m tr₀ := by
  have hinLt : inner.length < 2 ^ 64 := hlen ▸ innerLen.isLt
  dsimp only [bsslUnpadRevLoopExpr]; refine ⟨rfl, rfl, ?_⟩
  let stepEv : Nat → SemExt.LeakTrace := fun r =>
    [.branch true, .load i8 (innerBuf + BitVec.ofNat 64 (inner.length - 1 - r))]
  refine Proofs.Base.wpGenRo_loop1 (S := ObsSem.ct) (ts := [i64, i64, i8, i64])
    (bsslUnpadRevLoopBody innerBuf innerLen k)
    (fun J => .jump J (.imm 0, .imm 0, .var (BitVec.setWidth 8 0#32),
      .var (BitVec.signExtend 64 0#32), ())) (fun ml tr => m = ml ∧ tr₀ = tr)
    (fun n xs ml tr => m = ml ∧ xs.2.2.2.1.toNat ≤ inner.length ∧
      n = inner.length - xs.2.2.2.1.toNat ∧
      (xs.1, xs.2.1, xs.2.2.1) = encodeUnpadState (unpadStAt inner xs.2.2.2.1.toNat) ∧
      tr = tr₀ ++ (List.range xs.2.2.2.1.toNat).flatMap stepEv) ?_ ?_ ⟨rfl, rfl⟩
  · rintro J n ⟨f, fi, ft, rev, ⟨⟩⟩ ml tr ih ⟨rfl, hrevLe, hn, hstEq, rfl⟩
    dsimp only at hrevLe hn hstEq
    dsimp only [bsslUnpadRevLoopBody, wpGenRo, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
      liftCmp, CmpOp.evalBits, i8, i32, i64, ObsSem.ct]
    refine ⟨rfl, fun hltB => ?_, fun hgeB => ?_⟩
    · have hrevLt : rev.toNat < innerLen.toNat := by simpa [BitVec.ult] using hltB
      obtain ⟨hidx, hrev1, hstep⟩ := unpad_rev_step hlen hrevLt hstEq
      have hidxLt : inner.length - 1 - rev.toNat < inner.length := by omega
      have hld : loadVal (roLoadMem ro.mem m) i8 (innerBuf + (innerLen - 1#64 - rev)) =
          some (inner.getD (inner.length - 1 - rev.toNat) 0).toBitVec := by
        rw [show innerLen - 1#64 - rev = BitVec.ofNat 64 (inner.length - 1 - rev.toNat) from hidx]
        have h := load_byte_off_ro ro innerBuf inner inner.length (inner.length - 1 - rev.toNat)
          R m rfl hidxLt hinLt hm
        rwa [list_getD_eq_getElem' inner _ 0 hidxLt]
      refine ⟨rfl, rfl, rfl, (inner.getD (inner.length - 1 - rev.toNat) 0).toBitVec, hld,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, ?_⟩
      rw [sext64_63_mod64]
      refine ih (inner.length - (rev.toNat + 1)) _ m _ (by omega)
        ⟨rfl, by dsimp only; rw [hrev1]; omega, by dsimp only; rw [hrev1], hstep, ?_⟩
      dsimp only; rw [hrev1, List.range_succ, List.flatMap_append, List.flatMap_singleton, hidx,
        show BitVec.ult rev innerLen = true from hltB]
      simp only [stepEv, i8, List.append_assoc, List.cons_append, List.nil_append]
    · have hge : innerLen.toNat ≤ rev.toNat := by
        simp only [BitVec.ult, decide_eq_false_iff_not] at hgeB; omega
      have hrevEq : rev.toNat = inner.length := by omega
      have hfin : unpadStAt inner inner.length =
          Tls13.tls13UnpadRevLoop inner inner.length (false, 0, 0) := by
        simpa [Nat.sub_self, Tls13.tls13UnpadRevLoop] using
          unpadStAt_shift inner inner.length (Nat.le_refl _)
      rw [hrevEq, hfin] at hstEq
      rcases Prod.mk.inj hstEq with ⟨rfl, hrest⟩; rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
      rw [show BitVec.ult rev innerLen = false from hgeB, hrevEq,
        show tr₀ ++ (List.range inner.length).flatMap stepEv ++ [.branch false] =
          tr₀ ++ bsslUnpadRevLoopLeak innerBuf innerLen.toNat by
            rw [← hlen]; simp only [bsslUnpadRevLoopLeak, stepEv, List.append_assoc]]
      exact hk (unpad_final_disj inner hinLt)
  · rintro J hJ _ _ ⟨rfl, rfl⟩
    refine hJ inner.length (0#64, 0#64, BitVec.setWidth 8 0#32, BitVec.signExtend 64 0#32, ()) m tr₀
      ⟨rfl, by rw [bv64_signExtend_zero]; exact Nat.zero_le _, by rw [bv64_signExtend_zero]; simp,
       by rw [bv64_signExtend_zero]; rfl, by rw [bv64_signExtend_zero]; simp⟩

/-- `ObsSem.ct` (`Func.IsCT`) proof for `bsslUnpadRevScanFunc`: deterministic leakage depends ONLY
on public `(innerBuf, innerLen)` regardless of secret plaintext bytes or padding zero count. -/
public theorem bssl_unpad_rev_scan_is_ct (Γ : WpEnvG SemExt.LeakTrace) :
    Func.IsCT Γ bsslUnpadRevScanFunc
      (fun (pub : BitVec 64 × BitVec 64) (_ : List UInt8 × Mem 64) => (pub.1, pub.2, ()))
      (fun _ sec => sec.2)
      (fun pub sec => sec.1.length = pub.2.toNat ∧ (bytes pub.1 sec.1 ⋆ fun _ => True) sec.2)
      (fun pub => bsslUnpadRevLoopLeak pub.1 pub.2.toNat) := by
  rintro ⟨innerBuf, innerLen⟩ ⟨inner, m⟩ tr₀ ⟨hlen, hm⟩; dsimp only at hlen hm
  have hinLt : inner.length < 2 ^ 64 := hlen ▸ innerLen.isLt
  dsimp only [Func.wpGen, bsslUnpadRevScanFunc, bsslUnpadRevLoopExpr]; refine ⟨rfl, rfl, ?_⟩
  let stepEv : Nat → SemExt.LeakTrace := fun r =>
    [.branch true, .load i8 (innerBuf + BitVec.ofNat 64 (inner.length - 1 - r))]
  intro ⟨J, ⟨⟩⟩ ⟨hJ, _⟩
  have hrec : ∀ n xs ml tr,
      (m = ml ∧ xs.2.2.2.1.toNat ≤ inner.length ∧ n = inner.length - xs.2.2.2.1.toNat ∧
        (xs.1, xs.2.1, xs.2.2.1) = encodeUnpadState (unpadStAt inner xs.2.2.2.1.toNat) ∧
        tr = tr₀ ++ (List.range xs.2.2.2.1.toNat).flatMap stepEv) → J xs ml tr := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      rintro ⟨f, fi, ft, rev, ⟨⟩⟩ ml tr ⟨rfl, hrevLe, hn, hstEq, rfl⟩
      dsimp only at hrevLe hn hstEq; apply hJ
      dsimp only [bsslUnpadRevLoopBody, wpGen, Op.wp, OpCode.wp, vals, Arg.val, lift1,
        lift2, liftCmp, CmpOp.evalBits, i8, i32, i64, ObsSem.ct]
      refine ⟨rfl, fun hltB => ?_, fun hgeB => ?_⟩
      · have hrevLt : rev.toNat < innerLen.toNat := by simpa [BitVec.ult] using hltB
        obtain ⟨hidx, hrev1, hstep⟩ := unpad_rev_step hlen hrevLt hstEq
        have hidxLt : inner.length - 1 - rev.toNat < inner.length := by omega
        have hld : loadVal m i8 (innerBuf + (innerLen - 1#64 - rev)) =
            some (inner.getD (inner.length - 1 - rev.toNat) 0).toBitVec := by
          rw [show innerLen - 1#64 - rev = BitVec.ofNat 64 (inner.length - 1 - rev.toNat) from hidx]
          have h := load_byte_off_mem innerBuf inner inner.length (inner.length - 1 - rev.toNat)
            (fun _ => True) m rfl hidxLt hinLt hm
          rwa [list_getD_eq_getElem' inner _ 0 hidxLt]
        refine ⟨rfl, rfl, rfl, (inner.getD (inner.length - 1 - rev.toNat) 0).toBitVec, hld,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, ?_⟩
        rw [sext64_63_mod64]
        refine ih (inner.length - (rev.toNat + 1)) (by omega) _ m _
          ⟨rfl, by dsimp only; rw [hrev1]; omega, by dsimp only; rw [hrev1], hstep, ?_⟩
        dsimp only; rw [hrev1, List.range_succ, List.flatMap_append, List.flatMap_singleton, hidx,
          show BitVec.ult rev innerLen = true from hltB]
        simp only [stepEv, i8, List.append_assoc, List.cons_append, List.nil_append]
      · have hge : innerLen.toNat ≤ rev.toNat := by
          simp only [BitVec.ult, decide_eq_false_iff_not] at hgeB; omega
        rw [show BitVec.ult rev innerLen = false from hgeB, show rev.toNat = inner.length by omega,
          ← hlen]; simp only [bsslUnpadRevLoopLeak, stepEv, List.append_assoc]
  exact hrec inner.length (0#64, 0#64, BitVec.setWidth 8 0#32, BitVec.signExtend 64 0#32, ()) m tr₀
    ⟨rfl, by rw [bv64_signExtend_zero]; exact Nat.zero_le _, by rw [bv64_signExtend_zero]; simp,
     by rw [bv64_signExtend_zero]; rfl, by rw [bv64_signExtend_zero]; simp⟩

/-- `Func.IsSmoothCTAlloc .portable` proof for `bsslUnpadRevScanFunc`: proves exact functional
correctness (`Spec.tls13UnpadScanBssl`) AND deterministic `CT.LeakTrace` (`0` allocations),
strictly independent of secret plaintext bytes and padding zero count. -/
public theorem bssl_unpad_rev_scan_smooth_ct (Γ : WpEnvG CT.AllocWorld) :
    Func.IsSmoothCTAlloc .portable Γ bsslUnpadRevScanFunc
      (fun (pub : BitVec 64 × BitVec 64) (_ : List UInt8 × Mem 64) => (pub.1, pub.2, ()))
      (fun _ sec => sec.2)
      (fun pub sec => sec.1.length = pub.2.toNat ∧ (bytes pub.1 sec.1 ⋆ fun _ => True) sec.2)
      (fun _ sec rets m' =>
        m' = sec.2 ∧
        let (f, fi, ft) :=
          encodeUnpadState (Tls13.tls13UnpadRevLoop sec.1 sec.1.length (false, 0, 0))
        rets = (f, fi, ft, ()))
      (fun _ => 0)
      (fun pub _ => bsslUnpadRevLoopLeakAlloc pub.1 pub.2.toNat) := by
  rintro ⟨innerBuf, innerLen⟩ ⟨inner, m⟩ tr₀ bs₀ ⟨hlen, hm⟩; dsimp only at hlen hm
  have hinLt : inner.length < 2 ^ 64 := hlen ▸ innerLen.isLt
  dsimp only [Func.wpCtAlloc, Func.wpGen, bsslUnpadRevScanFunc, bsslUnpadRevLoopExpr]
  change wpGen (ObsSem.ctAlloc .portable) Γ _ _
    (loop1 (bsslUnpadRevLoopBody innerBuf innerLen fun f fi ft =>
      .ret (rs := [i64, i64, i8]) (Arg.var f, Arg.var fi, Arg.var ft, ()))
      (fun J => .jump J (.imm 0, .imm 0, .var (BitVec.setWidth 8 0#32),
        .var (BitVec.signExtend 64 0#32), ()))) m (((tr₀ ++ []) ++ []), bs₀)
  rw [List.append_nil, List.append_nil]
  let stepEv : Nat → CT.LeakTrace := fun r =>
    [.branch true, .load i8 (innerBuf + BitVec.ofNat 64 (inner.length - 1 - r))]
  intro ⟨J, ⟨⟩⟩ ⟨hJ, _⟩
  have hrec : ∀ n xs ml w,
      (m = ml ∧ xs.2.2.2.1.toNat ≤ inner.length ∧ n = inner.length - xs.2.2.2.1.toNat ∧
        (xs.1, xs.2.1, xs.2.2.1) = encodeUnpadState (unpadStAt inner xs.2.2.2.1.toNat) ∧
        w = (tr₀ ++ (List.range xs.2.2.2.1.toNat).flatMap stepEv, bs₀)) → J xs ml w := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      rintro ⟨f, fi, ft, rev, ⟨⟩⟩ ml _ ⟨rfl, hrevLe, hn, hstEq, rfl⟩
      dsimp only at hrevLe hn hstEq; apply hJ
      dsimp only [bsslUnpadRevLoopBody, wpGen, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
        liftCmp, CmpOp.evalBits, i8, i32, i64, ObsSem.ctAlloc, ObsSem.prod,
        ObsSem.ctDefault, ObsSem.stackAllocBases, OpCode.leakEvents]
      refine ⟨fun hltB => ?_, fun hgeB => ?_⟩
      · have hrevLt : rev.toNat < innerLen.toNat := by simpa [BitVec.ult] using hltB
        obtain ⟨hidx, hrev1, hstep⟩ := unpad_rev_step hlen hrevLt hstEq
        have hidxLt : inner.length - 1 - rev.toNat < inner.length := by omega
        have hld : loadVal m i8 (innerBuf + (innerLen - 1#64 - rev)) =
            some (inner.getD (inner.length - 1 - rev.toNat) 0).toBitVec := by
          rw [show innerLen - 1#64 - rev = BitVec.ofNat 64 (inner.length - 1 - rev.toNat) from hidx]
          have h := load_byte_off_mem innerBuf inner inner.length (inner.length - 1 - rev.toNat)
            (fun _ => True) m rfl hidxLt hinLt hm
          rwa [list_getD_eq_getElem' inner _ 0 hidxLt]
        refine ⟨(inner.getD (inner.length - 1 - rev.toNat) 0).toBitVec, hld, ?_⟩
        rw [sext64_63_mod64]
        refine ih (inner.length - (rev.toNat + 1)) (by omega) _ m _
          ⟨rfl, by dsimp only; rw [hrev1]; omega, by dsimp only; rw [hrev1], hstep, ?_⟩
        dsimp only; rw [hrev1, List.range_succ, List.flatMap_append, List.flatMap_singleton, hidx,
          show BitVec.ult rev innerLen = true from hltB]
        simp only [stepEv, i8, List.append_assoc, List.append_nil, List.cons_append,
          List.nil_append]
      · have hge : innerLen.toNat ≤ rev.toNat := by
          simp only [BitVec.ult, decide_eq_false_iff_not] at hgeB; omega
        have hrevEq : rev.toNat = inner.length := by omega
        have hfin : unpadStAt inner inner.length =
            Tls13.tls13UnpadRevLoop inner inner.length (false, 0, 0) := by
          simpa [Nat.sub_self, Tls13.tls13UnpadRevLoop] using
            unpadStAt_shift inner inner.length (Nat.le_refl _)
        rw [hrevEq, hfin] at hstEq
        rcases Prod.mk.inj hstEq with ⟨rfl, hrest⟩; rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
        refine ⟨⟨rfl, rfl⟩, [], by simp, rfl, ?_⟩
        rw [show BitVec.ult rev innerLen = false from hgeB, hrevEq, ← hlen]
        simp only [bsslUnpadRevLoopLeakAlloc, stepEv, List.append_assoc, List.append_nil,
          List.cons_append, List.nil_append]
  exact hrec inner.length (0#64, 0#64, BitVec.setWidth 8 0#32, BitVec.signExtend 64 0#32, ()) m _
    ⟨rfl, by rw [bv64_signExtend_zero]; exact Nat.zero_le _, by rw [bv64_signExtend_zero]; simp,
     by rw [bv64_signExtend_zero]; rfl, by rw [bv64_signExtend_zero]; simp⟩

/-- Two-run constant-time noninterference for the branchless reverse-unpadding scan across any two
secret inner plaintexts `inner₁, inner₂` of the same public length (with arbitrary plaintext bytes
and distinct padding zero counts). -/
public theorem bssl_unpad_rev_scan_noninterference (Γ_ct : WpEnvG SemExt.LeakTrace)
    (Γ_alloc : WpEnvG CT.AllocWorld) (innerBuf innerLen : BitVec 64)
    (inner₁ inner₂ : List UInt8) (m₁ m₂ : Mem 64)
    (hl₁ : inner₁.length = innerLen.toNat) (hl₂ : inner₂.length = innerLen.toNat)
    (hm₁ : (bytes innerBuf inner₁ ⋆ fun _ => True) m₁)
    (hm₂ : (bytes innerBuf inner₂ ⋆ fun _ => True) m₂) :
    (∃ L : SemExt.LeakTrace,
      bsslUnpadRevScanFunc.wpGen ObsSem.ct Γ_ct (innerBuf, innerLen, ()) m₁ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      bsslUnpadRevScanFunc.wpGen ObsSem.ct Γ_ct (innerBuf, innerLen, ()) m₂ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False)) ∧
    (∃ (k : Nat) (L : List (BitVec 64) → CT.LeakTrace), k = 0 ∧
      bsslUnpadRevScanFunc.wpCtAlloc .portable Γ_alloc (innerBuf, innerLen, ()) m₁ ([], [])
        (fun rets m' w' =>
          (m' = m₁ ∧ rets = (let (f, fi, ft) :=
              encodeUnpadState (Tls13.tls13UnpadRevLoop inner₁ inner₁.length (false, 0, 0))
            (f, fi, ft, ()))) ∧
          ∃ Δbs, w'.2 = [] ++ Δbs ∧ Δbs.length = k ∧ w'.1 = [] ++ L Δbs)
        (fun _ _ _ _ _ => False) ∧
      bsslUnpadRevScanFunc.wpCtAlloc .portable Γ_alloc (innerBuf, innerLen, ()) m₂ ([], [])
        (fun rets m' w' =>
          (m' = m₂ ∧ rets = (let (f, fi, ft) :=
              encodeUnpadState (Tls13.tls13UnpadRevLoop inner₂ inner₂.length (false, 0, 0))
            (f, fi, ft, ()))) ∧
          ∃ Δbs, w'.2 = [] ++ Δbs ∧ Δbs.length = k ∧ w'.1 = [] ++ L Δbs)
        (fun _ _ _ _ _ => False)) :=
  ⟨Func.ct_noninterference (bssl_unpad_rev_scan_is_ct Γ_ct)
     (pub := (innerBuf, innerLen)) (sec₁ := (inner₁, m₁)) (sec₂ := (inner₂, m₂))
     ⟨hl₁, hm₁⟩ ⟨hl₂, hm₂⟩,
   ⟨0, fun _ => bsslUnpadRevLoopLeakAlloc innerBuf innerLen.toNat, rfl,
    bssl_unpad_rev_scan_smooth_ct Γ_alloc (innerBuf, innerLen) (inner₁, m₁) [] [] ⟨hl₁, hm₁⟩,
    bssl_unpad_rev_scan_smooth_ct Γ_alloc (innerBuf, innerLen) (inner₂, m₂) [] [] ⟨hl₂, hm₂⟩⟩⟩

#assert_std3 bssl_tls_open_record_doit
#assert_std3 wpGenRo_ct_bssl_unpad_rev_loop
#assert_std3 bssl_unpad_rev_scan_is_ct
#assert_std3 bssl_unpad_rev_scan_smooth_ct
#assert_std3 bssl_unpad_rev_scan_noninterference

end

/-! ## 3. Concrete Non-Vacuous Witnesses (Valid Padded, `-51`, `-20`, `-50`, & CT) -/

public section

/-- Concrete witness `EVP_AEAD` vtable for non-vacuous `bssl_tls_open_record` tests. -/
@[expose] public def openWitnessAead : EVP_AEAD :=
  { key_len := 16#8, nonce_len := 12#8, overhead := 16#8, max_tag_len := 16#8,
    init := 0#64, init_with_direction := 0#64, cleanup := 0#64,
    openv := 0x90000#64, sealv := 0x90008#64, openv_detached := 0#64,
    get_iv := 0#64, tag_len := 0#64 }

/-- Concrete witness `.rodata` state mapping `openWitnessAead` at `0x10000`. -/
@[expose] public noncomputable def openWitnessRo : RoState :=
  { addr := fun _ => none, codeAddr := fun _ => none, mem := openWitnessAead.At 0x10000#64 }

/-- Concrete witness callee environment (`bssl_memzero_u8`, `bssl_memcpy_u8`, `rec_build_nonce`). -/
@[expose] public def openWitnessEnv : Env := fun f as bs =>
  if h1 : f = "bssl_memzero_u8" ∧ as = [i64, i64] ∧ bs = [] then
    h1.2.1 ▸ h1.2.2 ▸ bsslMemzeroSpec
  else if h2 : f = "bssl_memcpy_u8" ∧ as = [i64, i64, i64] ∧ bs = [] then
    h2.2.1 ▸ h2.2.2 ▸ bsslMemcpySpec
  else if h3 : f = "rec_build_nonce" ∧ as = [i64, i64, i64] ∧ bs = [] then
    h3.2.1 ▸ h3.2.2 ▸ recBuildNonceSpec
  else fun _ _ _ _ => False

/-- Concrete witness indirect-call environment mapping `0x90000` to `aeadOpenvSpec`. -/
@[expose] public def openWitnessPsi (c : Tls13Cipher) (key : List UInt8) : CodeSpecEnv :=
  fun fp as bs xs m Q X =>
    if h : fp = 0x90000#64 ∧ as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i32] then
      ∃ st : C0Arr (BitVec 64) 70,
        aeadOpenvSpec c key st (h.2.1 ▸ xs) m (fun r m' => Q (h.2.2 ▸ r) m') X
    else False

/-- Concrete witness `SSL_AEAD_CTX` at `seq = 0`, `aead = 0x10000`, `fixed_nonce = iv12`. -/
@[expose] public def openWitnessActx (iv12 : List UInt8) (hiv : iv12.length = 12) : SSL_AEAD_CTX :=
  { cipher_id := 0x1301#16, version := 0x0304#16, secret_len := 16#8,
    fixed_nonce_len := 12#8, variable_nonce_len := 8#8, xor_fixed_nonce := 1#8, seq := 0#64,
    ctx := { aead := 0x10000#64, state := zeroArrU64 70, tag_len := 16#8, _pad0 := 0#56 },
    fixed_nonce := c0ArrOfBytes iv12 hiv, _pad0 := 0#32 }

end

private theorem c0ArrToByteList_ofBytes' {n : Nat} (bs : List UInt8) (hl : bs.length = n) :
    c0ArrToByteList (c0ArrOfBytes bs hl) = bs := by
  dsimp only [c0ArrToByteList, c0ArrOfBytes]
  induction bs generalizing n with
  | nil => rfl
  | cons b tl ih =>
    cases n with
    | zero => exact absurd hl (Nat.succ_ne_zero _)
    | succ k =>
      simp only [List.map_cons]
      have hb : UInt8.ofBitVec b.toBitVec = b := by cases b; rfl
      rw [hb]; exact congrArg (b :: ·) (ih (n := k) (by simp at hl; omega))

private theorem mem_At_disjoint_of_lt {a b : BitVec 64} {xs ys : List UInt8}
    (hab : a.toNat + xs.length ≤ b.toNat) (hb : b.toNat + ys.length < 2 ^ 64) :
    (xs.At a).inter (ys.At b) = ∅ := by
  rw [eq_empty_iff_forall_not_mem]; intro k hk
  rw [inter_eq, mem_inter_iff, mem_At_iff, mem_At_iff] at hk
  rcases hk with ⟨⟨i, hi, rfl⟩, ⟨j, hj, hEq⟩⟩
  have hNat := congrArg BitVec.toNat hEq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a.toNat + i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b.toNat + j < 2 ^ 64)] at hNat
  omega

private theorem mem_inter_union_l {a b c : Mem 64}
    (hac : a.inter c = ∅) (hbc : b.inter c = ∅) : (a.union b).inter c = ∅ := by
  rw [eq_empty_iff_forall_not_mem] at hac hbc ⊢; intro k hk
  rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff] at hk
  rcases hk.1 with ha | hb
  · exact hac k (by rw [inter_eq, mem_inter_iff]; exact ⟨ha, hk.2⟩)
  · exact hbc k (by rw [inter_eq, mem_inter_iff]; exact ⟨hb, hk.2⟩)

private theorem open_witness_mem_exists (actx : SSL_AEAD_CTX) (recBs outPtOld : List UInt8)
    (hrec : recBs.length ≤ 4096) (hout : outPtOld.length ≤ 4096) :
    ∃ m0 : Mem 64,
      (Eq (actx.At 0x20000#64) ⋆ bytes 0x30000#64 recBs ⋆ bytes 0x40000#64 outPtOld ⋆
        cell64 0x50000#64 0#64 ⋆ cell (t := i8) 0x60000#64 0#8 ⋆ emp) m0 ∧
      m0.inter openWitnessRo.mem = ∅ := by
  have hA := SSL_AEAD_CTX.toBytes_length actx; have hE := EVP_AEAD.toBytes_length openWitnessAead
  let mA := actx.toBytes.At 0x20000#64; let mR := recBs.At 0x30000#64
  let mO := outPtOld.At 0x40000#64
  let mL := (Int.toBytes 8 (0#64 : BitVec 64).toInt).At 0x50000#64
  let mT := (Int.toBytes 1 (0#8 : BitVec 8).toInt).At 0x60000#64
  have hLlen : (Int.toBytes 8 (0#64 : BitVec 64).toInt).length = 8 := Int.toBytes_length _ _
  have hTlen : (Int.toBytes 1 (0#8 : BitVec 8).toInt).length = 1 := Int.toBytes_length _ _
  have hd_LT : mL.inter mT = ∅ :=
    mem_At_disjoint_of_lt (by rw [hLlen]; decide) (by rw [hTlen]; decide)
  have hd_OL : mO.inter mL = ∅ := mem_At_disjoint_of_lt (by simp; omega) (by rw [hLlen]; decide)
  have hd_OT : mO.inter mT = ∅ := mem_At_disjoint_of_lt (by simp; omega) (by rw [hTlen]; decide)
  have hd_RO : mR.inter mO = ∅ := mem_At_disjoint_of_lt (by simp; omega) (by simp; omega)
  have hd_RL : mR.inter mL = ∅ := mem_At_disjoint_of_lt (by simp; omega) (by rw [hLlen]; decide)
  have hd_RT : mR.inter mT = ∅ := mem_At_disjoint_of_lt (by simp; omega) (by rw [hTlen]; decide)
  have hd_AR : mA.inter mR = ∅ := mem_At_disjoint_of_lt (by rw [hA]; decide) (by simp; omega)
  have hd_AO : mA.inter mO = ∅ := mem_At_disjoint_of_lt (by rw [hA]; decide) (by simp; omega)
  have hd_AL : mA.inter mL = ∅ := mem_At_disjoint_of_lt (by rw [hA]; decide) (by rw [hLlen]; decide)
  have hd_AT : mA.inter mT = ∅ := mem_At_disjoint_of_lt (by rw [hA]; decide) (by rw [hTlen]; decide)
  have hd_RoA : mA.inter openWitnessRo.mem = ∅ :=
    disjoint_symm (mem_At_disjoint_of_lt (by rw [hE]; decide) (by rw [hA]; decide))
  have hd_RoR : mR.inter openWitnessRo.mem = ∅ :=
    disjoint_symm (mem_At_disjoint_of_lt (by rw [hE]; decide) (by simp; omega))
  have hd_RoO : mO.inter openWitnessRo.mem = ∅ :=
    disjoint_symm (mem_At_disjoint_of_lt (by rw [hE]; decide) (by simp; omega))
  have hd_RoL : mL.inter openWitnessRo.mem = ∅ :=
    disjoint_symm (mem_At_disjoint_of_lt (by rw [hE]; decide) (by rw [hLlen]; decide))
  have hd_RoT : mT.inter openWitnessRo.mem = ∅ :=
    disjoint_symm (mem_At_disjoint_of_lt (by rw [hE]; decide) (by rw [hTlen]; decide))
  have hAR : (Eq (actx.At 0x20000#64) ⋆ bytes 0x30000#64 recBs) (mA.union mR) :=
    sep_iff.mpr ⟨mA, mR, rfl, hd_AR, rfl, rfl⟩
  have hARO : (Eq (actx.At 0x20000#64) ⋆ bytes 0x30000#64 recBs ⋆ bytes 0x40000#64 outPtOld)
      ((mA.union mR).union mO) :=
    sep_iff.mpr ⟨mA.union mR, mO, rfl, mem_inter_union_l hd_AO hd_RO, hAR, rfl⟩
  have hAROL : (Eq (actx.At 0x20000#64) ⋆ bytes 0x30000#64 recBs ⋆ bytes 0x40000#64 outPtOld ⋆
      cell64 0x50000#64 0#64) (((mA.union mR).union mO).union mL) :=
    sep_iff.mpr ⟨(mA.union mR).union mO, mL, rfl,
      mem_inter_union_l (mem_inter_union_l hd_AL hd_RL) hd_OL, hARO, by rw [cell64_eq_bytes]; rfl⟩
  have hAROLT : (Eq (actx.At 0x20000#64) ⋆ bytes 0x30000#64 recBs ⋆ bytes 0x40000#64 outPtOld ⋆
      cell64 0x50000#64 0#64 ⋆ cell (t := i8) 0x60000#64 0#8 ⋆ emp)
      ((((mA.union mR).union mO).union mL).union mT) := by
    rw [sep_emp]
    exact sep_iff.mpr ⟨((mA.union mR).union mO).union mL, mT, rfl,
      mem_inter_union_l (mem_inter_union_l (mem_inter_union_l hd_AT hd_RT) hd_OT) hd_LT,
      hAROL, by rw [cell_i8_eq_bytes]; rfl⟩
  exact ⟨((((mA.union mR).union mO).union mL).union mT), hAROLT,
    mem_inter_union_l (mem_inter_union_l (mem_inter_union_l (mem_inter_union_l hd_RoA hd_RoR)
      hd_RoO) hd_RoL) hd_RoT⟩

private theorem open_witness_env_ok :
    openWitnessEnv.Has "bssl_memzero_u8" bsslMemzeroSpec ∧
    openWitnessEnv.Has "bssl_memcpy_u8" bsslMemcpySpec ∧
    openWitnessEnv.Has "rec_build_nonce" recBuildNonceSpec :=
  ⟨fun _ _ _ _ h => by simp [openWitnessEnv]; exact h,
   fun _ _ _ _ h => by simp [openWitnessEnv]; exact h,
   fun _ _ _ _ h => by simp [openWitnessEnv]; exact h⟩

private theorem open_witness_psi_ok (c : Tls13Cipher) (key : List UInt8) :
    ∀ (st : C0Arr (BitVec 64) 70) xs mu Qu Xu, aeadOpenvSpec c key st xs mu Qu Xu →
      openWitnessPsi c key openWitnessAead.openv [i64, i64, i64, i64, i64, i64] [i32] xs mu Qu Xu :=
  fun st _ _ _ _ h => by
    simp only [openWitnessPsi, openWitnessAead, ↓reduceDIte, and_self]; exact ⟨st, h⟩

private theorem open_witness_run_spec (key iv : List UInt8) (hiv : iv.length = 12)
    (b3 b4 : UInt8) (rest : List UInt8) (hrestL : rest.length = b3.toNat * 256 + b4.toNat)
    (h17 : 17 ≤ b3.toNat * 256 + b4.toNat) (hle : b3.toNat * 256 + b4.toNat ≤ 4000)
    (Q : Post [i64])
    (hQ : openOutcomePost (openWitnessActx iv hiv) 0x20000#64 0x30000#64 0x40000#64 0x50000#64
      0x60000#64 (0x17 :: 0x03 :: 0x03 :: b3 :: b4 :: rest) [0, 0] 0#64 0#8 emp Q
      (Spec.tlsRecordOpenBssl .aes128GcmSha256 ⟨key, iv⟩ 0
        (0x17 :: 0x03 :: 0x03 :: b3 :: b4 :: rest))) :
    ∃ m0 : Mem 64,
      Func.wpRoInd openWitnessRo openWitnessEnv (openWitnessPsi .aes128GcmSha256 key)
        bssl_tls_open_record_body
        (0x20000#64, 0x30000#64, BitVec.ofNat 64 (5 + (b3.toNat * 256 + b4.toNat)),
          0x40000#64, 0x50000#64, 0x60000#64, ()) m0 Q (fun _ _ _ _ => False) := by
  let actx := openWitnessActx iv hiv
  obtain ⟨m0, hm0, hdisj⟩ := open_witness_mem_exists actx
    (0x17 :: 0x03 :: 0x03 :: b3 :: b4 :: rest) [0, 0] (by simp [hrestL]; omega) (by decide)
  refine ⟨m0, ?_⟩
  have hro : (Eq (openWitnessAead.At actx.ctx.aead) ⋆ emp) openWitnessRo.mem := by
    dsimp only [openWitnessRo, actx, openWitnessActx]; rw [sep_emp]
  have hkeys : (⟨key, c0ArrToByteList actx.fixed_nonce⟩ : Tls13TrafficKeys) = ⟨key, iv⟩ := by
    dsimp only [actx, openWitnessActx]; rw [c0ArrToByteList_ofBytes']
  refine bssl_tls_open_record_refines_spec openWitnessRo openWitnessEnv
    (openWitnessPsi .aes128GcmSha256 key) .aes128GcmSha256 key openWitnessAead
    open_witness_env_ok.1 open_witness_env_ok.2.1 open_witness_env_ok.2.2
    (open_witness_psi_ok .aes128GcmSha256 key) (b3 := b3) (b4 := b4) (rest := rest)
    (by dsimp only [actx, openWitnessActx]; decide) hrestL h17 (by omega) hm0 hdisj hro ?_
  rwa [hkeys]

public section

/-- Concrete non-vacuous witness #1: valid padded AES-128-GCM TLS 1.3 record (`[0x41, 0x42]`,
`ctype = 0x17`, `3` trailing zero padding bytes) opens via `Func.wpRoInd`, returning `1`, copying
`[0x41, 0x42]` to `out_pt`, writing `*out_len = 2`, `*out_type = 0x17`, and `actx->seq := 1`. -/
public theorem bssl_tls_open_record_valid_padded_nonvacuous :
    let key := List.replicate 16 (0x11 : UInt8)
    let iv := List.replicate 12 (0x22 : UInt8)
    let keys : Tls13TrafficKeys := ⟨key, iv⟩
    let recBs := Tls13.tls13RecordSeal .aes128GcmSha256 keys 0 [0x41, 0x42] 0x17 3
    let actx := openWitnessActx iv List.length_replicate
    Spec.tlsRecordOpenBssl .aes128GcmSha256 keys 0 recBs = .ok [0x41, 0x42] 0x17 ∧
    Spec.tlsRecordOpenBsslWire .aes128GcmSha256 keys 0 recBs = .ok [0x41, 0x42] 0x17 ∧
    ∃ m0 : Mem 64,
      Func.wpRoInd openWitnessRo openWitnessEnv (openWitnessPsi .aes128GcmSha256 key)
        bssl_tls_open_record_body
        (0x20000#64, 0x30000#64, 27#64, 0x40000#64, 0x50000#64, 0x60000#64, ()) m0
        (fun r m' => r = (1#64, ()) ∧
          (Eq ((actx.set_seq 1#64).At 0x20000#64) ⋆ bytes 0x30000#64 recBs ⋆
            bytes 0x40000#64 [0x41, 0x42] ⋆ cell64 0x50000#64 2#64 ⋆
            cell (t := i8) 0x60000#64 0x17#8 ⋆ emp) m')
        (fun _ _ _ _ => False) := by
  intro key iv keys recBs actx
  have hspec : Spec.tlsRecordOpenBssl .aes128GcmSha256 keys 0 recBs = .ok [0x41, 0x42] 0x17 :=
    Spec.tlsRecordOpenBssl_seal_roundtrip .aes128GcmSha256 keys 0 (by decide) [0x41, 0x42] 0x17 3
      (by decide) (by decide) (fun h => by rcases h with h | h <;> cases h)
      (by simp [Spec.tls13MaxInnerPlainLen]) recBs rfl
  let ctTag := Tls13.tls13AeadSeal .aes128GcmSha256 key (Tls13.tls13RecordNonce iv 0)
    (Tls13.tls13RecordAad 22) (Tls13.tls13PackInnerPlaintext [0x41, 0x42] 0x17 3)
  have hctL : ctTag.length = 22 := by
    dsimp only [ctTag]; rw [Tls13.tls13AeadSeal_length, Tls13.tls13PackInnerPlaintext_length]; rfl
  have hrecEq : recBs = 0x17 :: 0x03 :: 0x03 :: 0x00 :: 0x16 :: ctTag := rfl
  have hwire : Spec.tlsRecordOpenBsslWire .aes128GcmSha256 keys 0 recBs =
      .ok [0x41, 0x42] 0x17 := by
    rw [hrecEq, ← bsslOpenOutcome_eq_tlsRecordOpenBsslWire .aes128GcmSha256 keys 0 0x00 0x16 ctTag
      (by simpa using hctL) (by decide) (by decide),
      bsslOpenOutcome_eq_tlsRecordOpenBssl .aes128GcmSha256 keys 0 0x00 0x16 ctTag
        (by simpa using hctL) (by decide) (by decide)]
    exact hspec
  refine ⟨hspec, hwire, open_witness_run_spec key iv List.length_replicate 0x00 0x16 ctTag
    (by simpa using hctL) (by decide) (by decide) _ ?_⟩
  rw [← hrecEq, hspec]; dsimp only [openOutcomePost]
  exact ⟨by decide, by decide, fun m' hm' => ⟨rfl, by
    simpa [List.drop, actx,
      show (openWitnessActx iv List.length_replicate).seq + 1#64 = 1#64 from rfl] using hm'⟩⟩

/-- Concrete non-vacuous witness #2: authenticated AES-128-GCM all-zero inner plaintext
`[0, 0, 0, 0]` returns `DECRYPT_ERROR = -51` via `Func.wpRoInd` with caller memory preserved. -/
public theorem bssl_tls_open_record_all_zero_decrypt_error_nonvacuous :
    let key := List.replicate 16 (0x11 : UInt8)
    let iv := List.replicate 12 (0x22 : UInt8)
    let keys : Tls13TrafficKeys := ⟨key, iv⟩
    let recBs := Tls13.tls13RecordSeal .aes128GcmSha256 keys 0 [] 0x00 3
    let actx := openWitnessActx iv List.length_replicate
    Spec.tlsRecordOpenBssl .aes128GcmSha256 keys 0 recBs = .err Spec.sslAdDecryptError ∧
    ∃ m0 : Mem 64,
      Func.wpRoInd openWitnessRo openWitnessEnv (openWitnessPsi .aes128GcmSha256 key)
        bssl_tls_open_record_body
        (0x20000#64, 0x30000#64, 25#64, 0x40000#64, 0x50000#64, 0x60000#64, ()) m0
        (fun r m' => r = (-51#64, ()) ∧
          (Eq (actx.At 0x20000#64) ⋆ bytes 0x30000#64 recBs ⋆ bytes 0x40000#64 [0, 0] ⋆
            cell64 0x50000#64 0#64 ⋆ cell (t := i8) 0x60000#64 0#8 ⋆ emp) m')
        (fun _ _ _ _ => False) := by
  intro key iv keys recBs actx
  have hspec : Spec.tlsRecordOpenBssl .aes128GcmSha256 keys 0 recBs = .err Spec.sslAdDecryptError :=
    Spec.tlsRecordOpenBssl_all_zero_decrypt_error .aes128GcmSha256 keys 0 (by decide) 3
      (by simp [Spec.tls13MaxInnerPlainLen])
  let ctTag := Tls13.tls13AeadSeal .aes128GcmSha256 key (Tls13.tls13RecordNonce iv 0)
    (Tls13.tls13RecordAad 20) (Tls13.tls13PackInnerPlaintext [] 0x00 3)
  have hctL : ctTag.length = 20 := by
    dsimp only [ctTag]; rw [Tls13.tls13AeadSeal_length, Tls13.tls13PackInnerPlaintext_length]; rfl
  have hrecEq : recBs = 0x17 :: 0x03 :: 0x03 :: 0x00 :: 0x14 :: ctTag := rfl
  refine ⟨hspec, open_witness_run_spec key iv List.length_replicate 0x00 0x14 ctTag
    (by simpa using hctL) (by decide) (by decide) _ ?_⟩
  rw [← hrecEq, hspec]; dsimp only [openOutcomePost]; exact fun m' hm' => ⟨by decide, hm'⟩

/-- Concrete non-vacuous witness #3: forged AES-128-GCM tag (flipped tag byte) fails
`.callInd aead->openv`, wipes `nonce[12]` and `inner_buf[16688]`, and returns `-20`. -/
public theorem bssl_tls_open_record_bad_mac_nonvacuous :
    let key := List.replicate 16 (0x11 : UInt8)
    let iv := List.replicate 12 (0x22 : UInt8)
    let keys : Tls13TrafficKeys := ⟨key, iv⟩
    let aad : List UInt8 := [0x17, 0x03, 0x03, 0x00, 0x11]
    let nonce := Tls13.tls13RecordNonce iv 0
    let ct := (AesGcm.aes128GcmSeal key nonce aad [0x41]).1
    let expTag := (AesGcm.aes128GcmSeal key nonce aad [0x41]).2
    let badTag := (expTag.getD 0 0 ^^^ 1) :: expTag.drop 1
    let recBs := aad ++ (ct ++ badTag)
    let actx := openWitnessActx iv List.length_replicate
    Spec.tlsRecordOpenBssl .aes128GcmSha256 keys 0 recBs = .err Spec.sslAdBadRecordMac ∧
    ∃ m0 : Mem 64,
      Func.wpRoInd openWitnessRo openWitnessEnv (openWitnessPsi .aes128GcmSha256 key)
        bssl_tls_open_record_body
        (0x20000#64, 0x30000#64, 22#64, 0x40000#64, 0x50000#64, 0x60000#64, ()) m0
        (fun r m' => r = (-20#64, ()) ∧
          (Eq (actx.At 0x20000#64) ⋆ bytes 0x30000#64 recBs ⋆ bytes 0x40000#64 [0, 0] ⋆
            cell64 0x50000#64 0#64 ⋆ cell (t := i8) 0x60000#64 0#8 ⋆ emp) m')
        (fun _ _ _ _ => False) := by
  intro key iv keys aad nonce ct expTag badTag recBs actx
  have hCtL : ct.length = 1 := (AesGcm.aes128GcmSeal_lengths key nonce aad [0x41]).1
  have hExpL : expTag.length = 16 := (AesGcm.aes128GcmSeal_lengths key nonce aad [0x41]).2
  have hRestL : (ct ++ badTag).length = 17 := by simp [badTag, hCtL, hExpL]
  have hNeTag : (badTag == expTag) = false := by
    apply beq_false_of_ne; intro hEq
    cases hE : expTag with
    | nil => simp [hE] at hExpL
    | cons t0 tl =>
      have hhd : t0 ^^^ 1 = t0 := by
        have h1 : badTag.head? = expTag.head? := congrArg List.head? hEq
        simp only [badTag, hE, List.getD, List.getElem?_cons_zero, Option.getD_some,
          List.head?_cons, Option.some.injEq] at h1; exact h1
      have hneq : ∀ b : BitVec 8, b ^^^ 1#8 ≠ b := by decide
      exact hneq t0.toBitVec (congrArg UInt8.toBitVec hhd)
  have hAeadNone : Tls13.tls13AeadOpen .aes128GcmSha256 key nonce aad (ct ++ badTag) = none := by
    dsimp only [Tls13.tls13AeadOpen]
    rw [hRestL, ite_eq_right (by decide : ¬ (17 < 16)), show 17 - 16 = 1 from rfl,
      show (ct ++ badTag).take 1 = ct by rw [← hCtL, List.take_left],
      show (ct ++ badTag).drop 1 = badTag by rw [← hCtL, List.drop_left]]
    dsimp only [AesGcm.aes128GcmOpen]; dsimp only [expTag, ct, AesGcm.aes128GcmSeal] at hNeTag ⊢
    exact ite_eq_right (by rw [hNeTag]; decide)
  have hspec : Spec.tlsRecordOpenBssl .aes128GcmSha256 keys 0 recBs =
      .err Spec.sslAdBadRecordMac := by
    dsimp only [Spec.tlsRecordOpenBssl, recBs, aad, List.cons_append, List.nil_append]
    rw [show (0 : UInt8).toNat * 256 + (17 : UInt8).toNat = 17 from rfl, hRestL]
    simp only [Spec.ssl3RtApplicationData, Spec.tls13MaxWireCipherLen, bne_self_eq_false,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      show ¬ (17 > 16640) by decide, show ¬ (17 < 17) by decide,
      show ((0 : UInt64) == UInt64.ofNat (2 ^ 64 - 1)) = false by decide]
    dsimp only [keys]; dsimp only [nonce, aad] at hAeadNone; rw [hAeadNone]
  have hrecEq : recBs = 0x17 :: 0x03 :: 0x03 :: 0x00 :: 0x11 :: (ct ++ badTag) := rfl
  refine ⟨hspec, open_witness_run_spec key iv List.length_replicate 0x00 0x11 (ct ++ badTag)
    (by simpa using hRestL) (by decide) (by decide) _ ?_⟩
  rw [← hrecEq, hspec]; dsimp only [openOutcomePost]; exact fun m' hm' => ⟨by decide, hm'⟩

/-- Concrete non-vacuous witness #4: post-AEAD outer record type `rec[0] = 0x16 ≠ 0x17`
authenticates AES-128-GCM, wipes `inner_buf`, and returns `DECODE_ERROR = -50`. -/
public theorem bssl_tls_open_record_outer_type_decode_error_nonvacuous :
    let key := List.replicate 16 (0x11 : UInt8)
    let iv := List.replicate 12 (0x22 : UInt8)
    let keys : Tls13TrafficKeys := ⟨key, iv⟩
    let aad : List UInt8 := [0x16, 0x03, 0x03, 0x00, 0x12]
    let ctTag := Tls13.tls13AeadSeal .aes128GcmSha256 key (Tls13.tls13RecordNonce iv 0)
      aad [0x41, 0x17]
    let recBs := aad ++ ctTag
    let actx := openWitnessActx iv List.length_replicate
    bsslOpenOutcome .aes128GcmSha256 keys 0 recBs = .err Spec.sslAdDecodeError ∧
    ∃ m0 : Mem 64,
      Func.wpRoInd openWitnessRo openWitnessEnv (openWitnessPsi .aes128GcmSha256 key)
        bssl_tls_open_record_body
        (0x20000#64, 0x30000#64, 23#64, 0x40000#64, 0x50000#64, 0x60000#64, ()) m0
        (fun r m' => r = (-50#64, ()) ∧
          (Eq (actx.At 0x20000#64) ⋆ bytes 0x30000#64 recBs ⋆ bytes 0x40000#64 [0, 0] ⋆
            cell64 0x50000#64 0#64 ⋆ cell (t := i8) 0x60000#64 0#8 ⋆ emp) m')
        (fun _ _ _ _ => False) := by
  intro key iv keys aad ctTag recBs actx
  have hctL : ctTag.length = 18 := by dsimp only [ctTag]; rw [Tls13.tls13AeadSeal_length]; rfl
  have hopen : Tls13.tls13AeadOpen .aes128GcmSha256 key (Tls13.tls13RecordNonce iv 0) aad ctTag =
      some [0x41, 0x17] :=
    Tls13.tls13AeadOpen_seal_roundtrip .aes128GcmSha256 key _ aad [0x41, 0x17]
      (by simp [ChaChaPoly.aeadMaxPtLen])
  have houtErr : bsslOpenOutcome .aes128GcmSha256 keys 0 recBs = .err Spec.sslAdDecodeError := by
    dsimp only [bsslOpenOutcome, recBs, aad, List.cons_append, List.nil_append]
    rw [show (0 : UInt8).toNat * 256 + (18 : UInt8).toNat = 18 from rfl, hctL]
    simp only [Spec.bsslMaxEncryptedLen, Spec.tls13MaxInnerPlainLen, Spec.ssl3RtApplicationData,
      bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      show ¬ (18 > 16704) by decide, show ¬ (18 < 16) by decide,
      show ((0 : UInt64) == 0xffffffffffffffff) = false by decide]
    dsimp only [keys]; dsimp only [aad] at hopen; rw [hopen]; rfl
  obtain ⟨m0, hm0, hdisj⟩ := open_witness_mem_exists actx recBs [0, 0]
    (by simp [recBs, aad, hctL]) (by decide)
  refine ⟨houtErr, m0, ?_⟩
  have hro : (Eq (openWitnessAead.At actx.ctx.aead) ⋆ emp) openWitnessRo.mem := by
    dsimp only [openWitnessRo, actx, openWitnessActx]; rw [sep_emp]
  have hkeys : (⟨key, c0ArrToByteList actx.fixed_nonce⟩ : Tls13TrafficKeys) = keys := by
    dsimp only [actx, openWitnessActx, keys]; rw [c0ArrToByteList_ofBytes']
  apply bssl_tls_open_record_wp openWitnessRo openWitnessEnv (openWitnessPsi .aes128GcmSha256 key)
    .aes128GcmSha256 key openWitnessAead open_witness_env_ok.1 open_witness_env_ok.2.1
    open_witness_env_ok.2.2 (open_witness_psi_ok .aes128GcmSha256 key)
  dsimp only [bsslTlsOpenRecordSpec]; rw [ite_eq_right (by decide)]
  have hrecEq : recBs = 0x16 :: 0x03 :: 0x03 :: 0x00 :: 0x12 :: ctTag := rfl
  refine ⟨recBs, _, by rw [hrecEq]; simp [hctL], by fperm hm0, ?_⟩
  rw [hrecEq]; dsimp only
  rw [ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by simp [Spec.bsslMaxEncryptedLen]), ite_eq_right (by decide)]
  refine ⟨actx, _, by fperm hm0, ?_⟩
  rw [ite_eq_right (by dsimp only [actx, openWitnessActx]; decide), ite_eq_right (by decide)]
  refine ⟨emp, [0, 0], 0#64, 0#8, emp, by rw [← hrecEq]; exact hm0, hdisj, hro, ?_⟩
  rw [hkeys, show UInt64.ofBitVec actx.seq = 0 from rfl, ← hrecEq, houtErr]
  dsimp only [openOutcomePost]; exact fun m' hm' => ⟨by decide, hm'⟩

/-- Concrete non-vacuous CT witness #5: 6-byte inner plaintexts with DIFFERENT padding zero counts
(`4` zeros vs `1` zero vs `6` zeros) produce the EXACT SAME `SemExt.LeakTrace` and `CT.LeakTrace`
under `bsslUnpadRevScanFunc`. -/
public theorem bssl_unpad_rev_scan_ct_nonvacuous :
    let Γ_ct : WpEnvG SemExt.LeakTrace := ⟨fun _ _ _ _ _ _ _ _ => False⟩
    let Γ_al : WpEnvG CT.AllocWorld := ⟨fun _ _ _ _ _ _ _ _ => False⟩
    let p4 : List UInt8 := [0x41, 0x17, 0, 0, 0, 0]
    let p1 : List UInt8 := [0xde, 0xad, 0xbe, 0xef, 0x17, 0]
    let pz : List UInt8 := [0, 0, 0, 0, 0, 0]
    (∃ L : SemExt.LeakTrace,
      bsslUnpadRevScanFunc.wpGen ObsSem.ct Γ_ct (0x40000#64, 6#64, ()) (p4.At 0x40000#64) []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      bsslUnpadRevScanFunc.wpGen ObsSem.ct Γ_ct (0x40000#64, 6#64, ()) (p1.At 0x40000#64) []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      bsslUnpadRevScanFunc.wpGen ObsSem.ct Γ_ct (0x40000#64, 6#64, ()) (pz.At 0x40000#64) []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False)) ∧
    (∃ L : CT.LeakTrace,
      bsslUnpadRevScanFunc.wpCtAlloc .portable Γ_al (0x40000#64, 6#64, ()) (p4.At 0x40000#64)
        ([], []) (fun r m' w => (m' = p4.At 0x40000#64 ∧ r = (1#64, 1#64, 0x17#8, ())) ∧
          ∃ Δ, w.2 = [] ++ Δ ∧ Δ.length = 0 ∧ w.1 = [] ++ L) (fun _ _ _ _ _ => False) ∧
      bsslUnpadRevScanFunc.wpCtAlloc .portable Γ_al (0x40000#64, 6#64, ()) (p1.At 0x40000#64)
        ([], []) (fun r m' w => (m' = p1.At 0x40000#64 ∧ r = (1#64, 4#64, 0x17#8, ())) ∧
          ∃ Δ, w.2 = [] ++ Δ ∧ Δ.length = 0 ∧ w.1 = [] ++ L) (fun _ _ _ _ _ => False) ∧
      bsslUnpadRevScanFunc.wpCtAlloc .portable Γ_al (0x40000#64, 6#64, ()) (pz.At 0x40000#64)
        ([], []) (fun r m' w => (m' = pz.At 0x40000#64 ∧ r = (0#64, 0#64, 0#8, ())) ∧
          ∃ Δ, w.2 = [] ++ Δ ∧ Δ.length = 0 ∧ w.1 = [] ++ L) (fun _ _ _ _ _ => False)) := by
  intro Γ_ct Γ_al p4 p1 pz
  have mkM : ∀ bs : List UInt8, (bytes 0x40000#64 bs ⋆ fun _ => True) (bs.At 0x40000#64) :=
    fun bs => sep_mono_r (fun _ _ => trivial) (by rw [sep_emp]; rfl)
  have hct_4 := bssl_unpad_rev_scan_is_ct Γ_ct (0x40000#64, 6#64) (p4, p4.At 0x40000#64) []
    ⟨rfl, mkM p4⟩
  have hct_1 := bssl_unpad_rev_scan_is_ct Γ_ct (0x40000#64, 6#64) (p1, p1.At 0x40000#64) []
    ⟨rfl, mkM p1⟩
  have hct_z := bssl_unpad_rev_scan_is_ct Γ_ct (0x40000#64, 6#64) (pz, pz.At 0x40000#64) []
    ⟨rfl, mkM pz⟩
  exact ⟨⟨bsslUnpadRevLoopLeak 0x40000#64 6,
      by simpa using hct_4, by simpa using hct_1, by simpa using hct_z⟩,
    ⟨bsslUnpadRevLoopLeakAlloc 0x40000#64 6,
      bssl_unpad_rev_scan_smooth_ct Γ_al (0x40000#64, 6#64) (p4, p4.At 0x40000#64) [] []
        ⟨rfl, mkM p4⟩,
      bssl_unpad_rev_scan_smooth_ct Γ_al (0x40000#64, 6#64) (p1, p1.At 0x40000#64) [] []
        ⟨rfl, mkM p1⟩,
      bssl_unpad_rev_scan_smooth_ct Γ_al (0x40000#64, 6#64) (pz, pz.At 0x40000#64) [] []
        ⟨rfl, mkM pz⟩⟩⟩

#assert_std3 bssl_tls_open_record_valid_padded_nonvacuous
#assert_std3 bssl_tls_open_record_all_zero_decrypt_error_nonvacuous
#assert_std3 bssl_tls_open_record_bad_mac_nonvacuous
#assert_std3 bssl_tls_open_record_outer_type_decode_error_nonvacuous
#assert_std3 bssl_unpad_rev_scan_ct_nonvacuous

end

end LeanQbe.T.Examples.BoringSsl.Proofs.RecordOpenCt
