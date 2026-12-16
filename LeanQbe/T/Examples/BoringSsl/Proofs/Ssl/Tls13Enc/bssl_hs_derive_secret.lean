/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `bssl_hs_derive_secret` (`Proofs.Ssl.Tls13Enc.bssl_hs_derive_secret`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem loadVal_i32_ro_exists {ro : RoState} {mdPtr : BitVec 64} {mdV : EVP_MD}
    {R_ro : Mem 64 → Prop} (hro : (Eq (mdV.At mdPtr) ⋆ R_ro) ro.mem) (m : Mem 64) :
    ∃ v : BitVec 32, loadVal (roLoadMem ro.mem m) i32 (mdPtr + 4#64) = some v := by
  have hget : ∀ i : Nat, i < 4 →
      ∃ b : UInt8, (roLoadMem ro.mem m).get? (mdPtr + 4#64 + BitVec.ofNat 64 i) = some b := by
    intro i hi
    obtain ⟨_, _, hu, _, rfl, _⟩ := sep_iff.mp hro
    have h1 : mdPtr + 4#64 + BitVec.ofNat 64 i ∈ mdV.At mdPtr := by
      rw [mem_At_iff]; refine ⟨4 + i, by rw [EVP_MD.toBytes_length]; omega, ?_⟩
      rw [BitVec.add_assoc, bv64_add_ofNat (by omega)]
    have hmem : mdPtr + 4#64 + BitVec.ofNat 64 i ∈ roLoadMem ro.mem m :=
      ExtHashMap.mem_union_iff.mpr (Or.inl (hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inl h1)))
    rw [ExtHashMap.get?_eq_getElem?, ← Option.isSome_iff_exists]
    exact ExtHashMap.mem_iff_isSome_getElem?.mp hmem
  obtain ⟨b0, hb0⟩ := hget 0 (by decide)
  obtain ⟨b1, hb1⟩ := hget 1 (by decide)
  obtain ⟨b2, hb2⟩ := hget 2 (by decide)
  obtain ⟨b3, hb3⟩ := hget 3 (by decide)
  refine ⟨BitVec.ofInt 32 (Int.ofBytes [b0, b1, b2, b3]), ?_⟩
  simp only [loadVal, mem_loadInt_def, mem_loadBytes_def, Ty.bytes, Ty.size,
    show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil,
    hb0, hb1, hb2, hb3, ofBits]
  rfl

private theorem wpRoInd_ivec3_derive (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem)
    (hExpand : Γ.Has "bssl_tls13_hkdf_expand_label" (bsslTls13HkdfExpandLabelSpec ro))
    {h : Tls13Hash} {outPtr mdPtr secPtr lblPtr lblLen hshPtr : BitVec 64}
    {mdV : EVP_MD} {R_ro : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hmdNz : mdPtr ≠ 0#64) (hmdSz : mdV.md_size = BitVec.ofNat 32 h.digestLen)
    (hmdRo : (Eq (mdV.At mdPtr) ⋆ R_ro) ro.mem)
    (hpost :
      if outPtr = 0#64 ∨ secPtr = 0#64 ∨ hshPtr = 0#64 ∨ 249 < lblLen.toNat ∨
         (lblLen ≠ 0#64 ∧ lblPtr = 0#64) then
        Q (0#32, ()) m
      else
        ∃ (secBs lblBs hshBs : List UInt8) (R : Mem 64 → Prop),
          m.inter ro.mem = ∅ ∧
          secBs.length = h.digestLen ∧ lblBs.length = lblLen.toNat ∧
          hshBs.length = h.digestLen ∧
          (region outPtr h.digestLen ⋆ R) m ∧
          BytesReadable ro m secPtr secBs ∧ BytesReadable ro m lblPtr lblBs ∧
          BytesReadable ro m hshPtr hshBs ∧
          ∀ m', (Eq ((Tls13.deriveSecret h secBs lblBs hshBs).At outPtr) ⋆ R) m' →
            Q (1#32, ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.stackalloc 16 8 (ts := [i32]) (fun p1 d1 =>
        .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var p1)
          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p1, Arg.imm 8#64, ()) } fun a10 =>
            .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var a10.fst)
              (.store (t := i64) (Arg.var secPtr) (Arg.var p1)
                (.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var p1, Arg.imm 8#64, ()) } fun a1 =>
                  .store (t := i64) (Arg.var (BitVec.ofNat 64 h.digestLen)) (Arg.var a1.fst)
                    (.stackalloc 16 8 (ts := [i32]) (fun p2 d2 =>
                      .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var p2)
                        (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var p2, Arg.imm 8#64, ()) } fun a20 =>
                          .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var a20.fst)
                            (.store (t := i64) (Arg.var lblPtr) (Arg.var p2)
                              (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                       args := (Arg.var p2, Arg.imm 8#64, ()) } fun a2 =>
                                .store (t := i64) (Arg.var lblLen) (Arg.var a2.fst)
                                  (.stackalloc 16 8 (ts := [i32]) (fun p3 d3 =>
                                    .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var p3)
                                      (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                               args := (Arg.var p3, Arg.imm 8#64, ()) } fun a30 =>
                                        .store (t := i64) (Arg.imm (0#64 : Val i64))
                                          (Arg.var a30.fst)
                                          (.store (t := i64) (Arg.var hshPtr) (Arg.var p3)
                                            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                                     args := (Arg.var p3, Arg.imm 8#64, ()) }
                                              fun a3 =>
                                              .store (t := i64)
                                                (Arg.var (BitVec.ofNat 64 h.digestLen))
                                                (Arg.var a3.fst)
                                                (.call "bssl_tls13_hkdf_expand_label"
                                                  (as := [i64, i64, i64, i64, i64, i64])
                                                  (bs := [i32])
                                                  (Arg.var outPtr,
                                                   Arg.var (BitVec.ofNat 64 h.digestLen),
                                                   Arg.var mdPtr, Arg.var p1, Arg.var p2,
                                                   Arg.var p3, ())
                                                  (fun r => .jump d3 (Arg.var r.fst, ())))))))
                                    (fun r => .jump d2 (Arg.var r.fst, ())))))))
                      (fun r => .jump d1 (Arg.var r.fst, ())))))))
        (fun r => .ret (Arg.var r.fst, ()))) m := by
  refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, by decide, by decide⟩
    fun p1 bs1 _ hbs1 hro1 m1 hm1 d1 hd1 =>
      wpRoInd_store_ivec hbs1 hm1 hro1 fun m1' hm1' hro1' => ?_
  refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, by decide, by decide⟩
    fun p2 bs2 _ hbs2 hro2 m2 hm2 d2 hd2 =>
      wpRoInd_store_ivec hbs2 hm2 hro2 fun m2' hm2' hro2' => ?_
  refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, by decide, by decide⟩
    fun p3 bs3 _ hbs3 hro3 m3 hm3 d3 hd3 =>
      wpRoInd_store_ivec hbs3 hm3 hro3 fun m3' hm3' hro3' => ?_
  have hp1Nz : p1 ≠ 0#64 := stackalloc_ne_null_of_nullRo hNullRo (by omega) hro1
  have hp2Nz : p2 ≠ 0#64 := stackalloc_ne_null_of_nullRo hNullRo (by omega) hro2
  have hp3Nz : p3 ≠ 0#64 := stackalloc_ne_null_of_nullRo hNullRo (by omega) hro3
  let sV : CRYPTO_IVEC := { «in» := secPtr, len := BitVec.ofNat 64 h.digestLen }
  let lV : CRYPTO_IVEC := { «in» := lblPtr, len := lblLen }
  let hV : CRYPTO_IVEC := { «in» := hshPtr, len := BitVec.ofNat 64 h.digestLen }
  have hm_all3 : (Eq (sV.At p1) ⋆ Eq (lV.At p2) ⋆ Eq (hV.At p3) ⋆ Eq m) m3' := by
    have h21 : ((Eq m ⋆ Eq (sV.At p1)) ⋆ Eq (lV.At p2)) m2' :=
      sep_mono (fun _ heq => heq ▸ hm1') hm2'
    have h32 : (((Eq m ⋆ Eq (sV.At p1)) ⋆ Eq (lV.At p2)) ⋆ Eq (hV.At p3)) m3' :=
      sep_mono (fun _ heq => heq ▸ h21) hm3'
    fperm h32
  have pop3 : ∀ (r : BitVec 32) (m_out : Mem 64) (P_fin : Mem 64 → Prop),
      (Eq (sV.At p1) ⋆ Eq (lV.At p2) ⋆ Eq (hV.At p3) ⋆ P_fin) m_out →
      (∀ mf, P_fin mf → Q (r, ()) mf) → d3 (r, ()) m_out := fun r m_out P_fin hm_out hQf => by
    have hr1 := bytes_At_to_region (CRYPTO_IVEC.toBytes_length sV)
      (by fperm hm_out : (Eq (sV.At p1) ⋆ (Eq (lV.At p2) ⋆ Eq (hV.At p3) ⋆ P_fin)) m_out)
    have hr2 := bytes_At_to_region (CRYPTO_IVEC.toBytes_length lV)
      (by fperm hr1 : (Eq (lV.At p2) ⋆ _) m_out)
    have hr3 := bytes_At_to_region (CRYPTO_IVEC.toBytes_length hV)
      (by fperm hr2 : (Eq (hV.At p3) ⋆ _) m_out)
    obtain ⟨mf3, hmf3, hR3⟩ := pop_stack_1
      (by fperm hr3 : (region p3 16 ⋆ (region p2 16 ⋆ (region p1 16 ⋆ P_fin))) m_out)
    obtain ⟨mf2, hmf2, hR2⟩ := pop_stack_1 hR3; obtain ⟨mf1, hmf1, hR1⟩ := pop_stack_1 hR2
    exact hd3 (r, ()) m_out ⟨mf3, hmf3, by
      dsimp only [wpRoInd, vals, Arg.val]
      exact hd2 (r, ()) mf3 ⟨mf2, hmf2, by
        dsimp only [wpRoInd, vals, Arg.val]; exact hd1 (r, ()) mf2 ⟨mf1, hmf1, hQf mf1 hR1⟩⟩⟩
  have hdlNz : BitVec.ofNat 64 h.digestLen ≠ 0#64 := by cases h <;> decide
  have hdlTo : (BitVec.ofNat 64 h.digestLen).toNat = h.digestLen := by cases h <;> decide
  refine FC.Head.head_wpRoInd_call rfl (hExpand _ _ _ _ ?_)
  dsimp only [bsslTls13HkdfExpandLabelSpec, vals, Arg.val]
  by_cases hbad : outPtr = 0#64 ∨ secPtr = 0#64 ∨ hshPtr = 0#64 ∨ 249 < lblLen.toNat ∨
      (lblLen ≠ 0#64 ∧ lblPtr = 0#64)
  · rw [ite_eq_left hbad] at hpost
    by_cases hout0 : outPtr = 0#64
    · rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr ⟨hout0, hdlNz⟩))))]
      exact pop3 0#32 m3' (Eq m) hm_all3 (fun _ heq => heq ▸ hpost)
    · rw [ite_eq_right (by intro h0; rcases h0 with h1 | h2 | h3 | h4 | ⟨h5, _⟩ <;>
        first | exact hmdNz h1 | exact hp1Nz h2 | exact hp2Nz h3 | exact hp3Nz h4 | exact hout0 h5)]
      obtain ⟨mdSize, hldMd⟩ := loadVal_i32_ro_exists hmdRo m3'
      refine ⟨mdSize, hldMd, ?_⟩
      by_cases hmdBad : mdSize ≠ 32#32 ∧ mdSize ≠ 48#32
      · rw [ite_eq_left hmdBad]
        exact pop3 0#32 m3' (Eq m) hm_all3 (fun _ heq => heq ▸ hpost)
      · rw [ite_eq_right hmdBad]
        refine ⟨sV, lV, hV, Eq m, hm_all3, ?_⟩
        have hbad2 : 255 * (if mdSize = 32#32 then Tls13Hash.sha256 else .sha384).digestLen <
            (BitVec.ofNat 64 h.digestLen).toNat ∨ 249 < lV.len.toNat ∨ 255 < hV.len.toNat ∨
            (lV.len ≠ 0#64 ∧ lV.in = 0#64) ∨ (hV.len ≠ 0#64 ∧ hV.in = 0#64) ∨
            (sV.len ≠ 0#64 ∧ sV.in = 0#64) := by
          rcases hbad with h1 | h2 | h3 | h4 | h5
          · exact absurd h1 hout0
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hdlNz, h2⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hdlNz, h3⟩))))
          · exact Or.inr (Or.inl h4)
          · exact Or.inr (Or.inr (Or.inr (Or.inl h5)))
        rw [ite_eq_left hbad2]
        exact pop3 0#32 m3' (Eq m) hm_all3 (fun _ heq => heq ▸ hpost)
  · rw [ite_eq_right hbad] at hpost
    rcases hpost with ⟨secBs, lblBs, hshBs, R, hdisj, hsecL, hlblL, hhshL, hmR,
      hrSec, hrLbl, hrHsh, hQ⟩
    have houtNz : outPtr ≠ 0#64 := fun h => hbad (Or.inl h)
    have hsecNz : secPtr ≠ 0#64 := fun h => hbad (Or.inr (Or.inl h))
    have hhshNz : hshPtr ≠ 0#64 := fun h => hbad (Or.inr (Or.inr (Or.inl h)))
    have hlblLe : ¬ (249 < lblLen.toNat) := fun h => hbad (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hlblPtr : ¬ (lblLen ≠ 0#64 ∧ lblPtr = 0#64) :=
      fun h => hbad (Or.inr (Or.inr (Or.inr (Or.inr h))))
    have hdisj1 : m1'.inter ro.mem = ∅ := inter_ro_empty_of_sep hdisj hm1' hro1'
    have hdisj2 : m2'.inter ro.mem = ∅ := inter_ro_empty_of_sep hdisj1 hm2' hro2'
    have hdisj3 : m3'.inter ro.mem = ∅ := inter_ro_empty_of_sep hdisj2 hm3' hro3'
    have hldMd : loadVal (roLoadMem ro.mem m3') i32 (mdPtr + 4#64) =
        some (BitVec.ofNat 32 h.digestLen) := by
      have h1 := loadVal_bits_ro_off ro mdPtr mdV.toBytes 56 4 32 mdV.md_size R_ro m3' hdisj3
        (EVP_MD.toBytes_length mdV) (by decide) (by decide) (EVP_MD.slice_md_size mdV) hmdRo
      rwa [bv64_ofInt_eq_ofNat (by decide), hmdSz] at h1
    rw [ite_eq_right (by intro h0; rcases h0 with h1 | h2 | h3 | h4 | ⟨h5, _⟩ <;>
      first | exact hmdNz h1 | exact hp1Nz h2 | exact hp2Nz h3 | exact hp3Nz h4 | exact houtNz h5)]
    refine ⟨BitVec.ofNat 32 h.digestLen, hldMd, ?_⟩
    rw [ite_eq_right (by cases h <;> decide)]
    have hEqH : (if BitVec.ofNat 32 h.digestLen = 32#32 then Tls13Hash.sha256 else .sha384) = h :=
      by cases h <;> decide
    refine ⟨sV, lV, hV, Eq m, hm_all3, ?_⟩
    rw [hEqH]
    rw [ite_eq_right (by
      intro hb; rcases hb with h1 | h2 | h3 | h4 | ⟨_, h5⟩ | ⟨_, h6⟩
      · rw [hdlTo] at h1; cases h <;> simp [Tls13Hash.digestLen] at h1
      · exact hlblLe h2
      · change 255 < (BitVec.ofNat 64 h.digestLen).toNat at h3
        rw [hdlTo] at h3; cases h <;> simp [Tls13Hash.digestLen] at h3
      · exact hlblPtr h4
      · exact hhshNz h5
      · exact hsecNz h6)]
    rw [ite_eq_right hdlNz]
    have hm_call : (Eq (sV.At p1) ⋆ Eq (lV.At p2) ⋆ Eq (hV.At p3) ⋆
        region outPtr (BitVec.ofNat 64 h.digestLen).toNat ⋆ R) m3' := by
      rw [hdlTo]
      have := sep_mono (fun _ heq => heq ▸ hmR)
        (by fperm hm_all3 : (Eq m ⋆ (Eq (sV.At p1) ⋆ Eq (lV.At p2) ⋆ Eq (hV.At p3))) m3')
      fperm this
    have hrS3 := bytesReadable_sep_extend
      (bytesReadable_sep_extend (bytesReadable_sep_extend hrSec hm1' hro1') hm2' hro2') hm3' hro3'
    have hrL3 := bytesReadable_sep_extend
      (bytesReadable_sep_extend (bytesReadable_sep_extend hrLbl hm1' hro1') hm2' hro2') hm3' hro3'
    have hrH3 := bytesReadable_sep_extend
      (bytesReadable_sep_extend (bytesReadable_sep_extend hrHsh hm1' hro1') hm2' hro2') hm3' hro3'
    refine ⟨secBs, lblBs, hshBs, R, by rw [hsecL, hdlTo], hlblL, by rw [hhshL, hdlTo],
      by rw [hsecL]; cases h <;> decide, hm_call,
      by rw [ite_eq_left (by rw [hsecL]; cases h <;> decide)]; exact hrS3, hrL3, hrH3,
      fun m' hm' => ?_⟩
    rw [hdlTo] at hm'
    exact pop3 1#32 m' (Eq ((Tls13.deriveSecret h secBs lblBs hshBs).At outPtr) ⋆ R)
      (by fperm hm') hQ

/-- WP soundness proof for `bssl_hs_derive_secret` against `bsslHsDeriveSecretSpec ro`. -/
public theorem bssl_hs_derive_secret_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem)
    (hEvpMd : EvpMdRo ro)
    (hValid : Γ.Has "ks_valid_cipher" ksValidCipherSpec)
    (hSha256 : Γ.Has "bssl_evp_sha256" (bsslEvpSha256Spec ro))
    (hSha384 : Γ.Has "bssl_evp_sha384" (bsslEvpSha384Spec ro))
    (hExpand : Γ.Has "bssl_tls13_hkdf_expand_label" (bsslTls13HkdfExpandLabelSpec ro)) :
    ∀ a m Q X, bsslHsDeriveSecretSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_hs_derive_secret_body a m Q X := by
  rintro ⟨cid, outPtr, secPtr, lblPtr, lblLen, hshPtr, ⟨⟩⟩ m Q X hspec
  dsimp only [bsslHsDeriveSecretSpec] at hspec; unfold Func.wpRoInd bssl_hs_derive_secret_body
  cases hcid : cipherIdToCipher? cid with
  | none =>
    rw [hcid] at hspec; dsimp only at hspec
    have hbad : ¬ (cid = 0x1301#16 ∨ cid = 0x1302#16 ∨ cid = 0x1303#16) := fun hor => by
      obtain ⟨c, hc⟩ := (cipherIdToCipher?_eq_some_iff cid).mpr hor; rw [hcid] at hc; cases hc
    sym =>
      fsteps; ftactic =>
        refine FC.Head.head_wpRoInd_call rfl (hValid _ _ _ _ ?_)
        dsimp only [ksValidCipherSpec, vals, Arg.val]; simp only [hbad, ↓reduceIte]
      fsteps
  | some c =>
    rw [hcid] at hspec; dsimp only at hspec
    have hgood := (cipherIdToCipher?_eq_some_iff cid).mp ⟨c, hcid⟩
    have hlen48 : (cid = 0x1302#16) ↔ c.hash = .sha384 := by
      rcases cipherIdToCipher?_cases hcid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    sym =>
      fsteps; ftactic =>
        refine FC.Head.head_wpRoInd_call rfl (hValid _ _ _ _ ?_)
        dsimp only [ksValidCipherSpec, vals, Arg.val]; simp only [hgood, ↓reduceIte]
      ftactic =>
        cases hhash : c.hash with
        | sha256 =>
          obtain ⟨mdPtr, mdV, R_ro, hmdAddr, hmdNz, hmdSz, hmdRo⟩ := hEvpMd.1
          have hne384 : cid ≠ 0x1302#16 := fun h => by
            have := hlen48.mp h; rw [hhash] at this; cases this
          have hne384_32 : cid.setWidth 32 ≠ 4866#32 := fun h => hne384 (by
            have := congrArg (BitVec.setWidth 16) h; simpa using this)
          sym =>
            fsteps; ftactic =>
              refine FC.Head.head_wpRoInd_call rfl (hSha256 _ _ _ _ ⟨mdPtr, hmdAddr, ?_⟩)
              dsimp only [wpRoInd, vals, Arg.val]; apply hJ
              refine FC.Head.wpRoInd_unroll_group fun _ hJ_h => ?_
              dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val,
                lift1, lift2, liftCmp, CmpOp.evalBits]
              refine ⟨fun hc => absurd (beq_iff_eq.mp hc) hne384_32, fun _ => hJ_h _ _ ?_⟩
              exact wpRoInd_ivec3_derive ro Γ Ψ hNullRo hExpand (h := .sha256) hmdNz hmdSz hmdRo
                (by simpa [hhash] using hspec)
        | sha384 =>
          obtain ⟨mdPtr, mdV, R_ro, hmdAddr, hmdNz, hmdSz, hmdRo⟩ := hEvpMd.2
          have heq384 : cid = 0x1302#16 := hlen48.mpr hhash; subst heq384
          sym =>
            fsteps; ftactic =>
              refine FC.Head.head_wpRoInd_call rfl (hSha384 _ _ _ _ ⟨mdPtr, hmdAddr, ?_⟩)
              dsimp only [wpRoInd, vals, Arg.val]; apply hJ
              refine FC.Head.wpRoInd_unroll_group fun _ hJ_h => ?_
              dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val,
                lift1, lift2, liftCmp, CmpOp.evalBits]
              refine ⟨fun _ => hJ_h _ _ ?_, fun hc => by simp at hc⟩
              exact wpRoInd_ivec3_derive ro Γ Ψ hNullRo hExpand (h := .sha384) hmdNz hmdSz hmdRo
                (by simpa [hhash] using hspec)

#assert_std3 bssl_hs_derive_secret_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
