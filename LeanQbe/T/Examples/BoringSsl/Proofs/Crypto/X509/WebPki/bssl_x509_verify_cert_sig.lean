/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.Helpers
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
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof for `bssl_x509_verify_cert_sig`

Proves `bssl_x509_verify_cert_sig_wp` against `bsslX509VerifyCertSigSpec ro oracle`:
dispatches mixed Ed25519 (`bssl_ed25519_verify`) and ECDSA-P256 (`bssl_ecdsa_p256_sig_parse_der`
+ streaming SHA-256 + `bssl_ecdsa_p256_verify_raw` + stack scrubbing) matching
`Ref.WebPki.verifyCertSigWebPki`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.WebPki
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

private def zeroI64Tail {rs : List Ty} (p : BitVec 64) (off : Nat) (k : Expr Val Cont rs) :
    Nat → Expr Val Cont rs
  | 0 => k
  | n + 1 =>
    .let_ { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var p, Arg.imm (BitVec.ofNat 64 off), ()) } fun q =>
    .store (t := i64) (Arg.imm 0#64) (Arg.var q.fst) (zeroI64Tail p (off + 8) k n)

private theorem wpRoInd_zero_i64_at {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p : BitVec 64} {off len : Nat} {H : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs} (hle : off + 8 ≤ len) (hfit : len ≤ 2 ^ 64)
    (hm : (region p len ⋆ H) m)
    (hk : ∀ m', (region p len ⋆ H) m' → (m.inter ro.mem = ∅ → m'.inter ro.mem = ∅) →
      (webPkiNullReserved ro m → webPkiNullReserved ro m') → wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X (.store (t := i64) (Arg.imm 0#64)
      (Arg.var (p + BitVec.ofNat 64 off)) k) m := by
  have hm1 : (region p off ⋆ region (p + BitVec.ofNat 64 off) 8 ⋆
      region (p + BitVec.ofNat 64 (off + 8)) (len - (off + 8)) ⋆ H) m := by
    have h1 := region_split_eq (a := p) (n := len) (n1 := off) (n2 := len - off) (by omega) hfit
    have h2 := region_split_eq (a := p + BitVec.ofNat 64 off) (n := len - off)
      (n1 := 8) (n2 := len - (off + 8)) (by omega) (by omega)
    rw [ptr_add_ofNat_assoc] at h2; rw [h1, h2] at hm; fperm hm
  obtain ⟨v, hv⟩ := region_to_cell64 (by fperm hm1 :
    (region (p + BitVec.ofNat 64 off) 8 ⋆ (region p off ⋆
      region (p + BitVec.ofNat 64 (off + 8)) (len - (off + 8)) ⋆ H)) m)
  obtain ⟨hs, hm2⟩ := store_cell64 0#64 hv
  refine ⟨hs, hk _ ?_ (fun hd => storeMem_inter_eq_empty_of_disjoint hd hs)
    (fun hn => nullReserved_of_store hn)⟩
  have hm3 := sep_mono (fun _ h => cell_to_region (b := 8) (cell64_eq_cell _ _ ▸ h)) hm2
  have h1 := region_split_eq (a := p) (n := len) (n1 := off) (n2 := len - off) (by omega) hfit
  have h2 := region_split_eq (a := p + BitVec.ofNat 64 off) (n := len - off)
    (n1 := 8) (n2 := len - (off + 8)) (by omega) (by omega)
  rw [ptr_add_ofNat_assoc] at h2; dsimp only [Arg.val]; rw [h1, h2]; fperm hm3

private theorem wpRoInd_zero_i64_tail {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p : BitVec 64} {len : Nat} {H : Mem 64 → Prop} {k : Expr Val Cont rs}
    (n : Nat) (off : Nat) (m : Mem 64) (hle : off + 8 * n ≤ len) (hfit : len ≤ 2 ^ 64)
    (hm : (region p len ⋆ H) m)
    (hk : ∀ m', (region p len ⋆ H) m' → (m.inter ro.mem = ∅ → m'.inter ro.mem = ∅) →
      (webPkiNullReserved ro m → webPkiNullReserved ro m') → wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X (zeroI64Tail p off k n) m := by
  induction n generalizing off m with
  | zero => exact hk m hm id id
  | succ n ih =>
    dsimp only [zeroI64Tail]
    refine wpRoInd_zero_i64_at (off := off) (by omega) hfit hm fun m1 hm1 hd1 hn1 => ?_
    exact ih (off + 8) m1 (by omega) hm1 fun m2 hm2 hd2 hn2 =>
      hk m2 hm2 (fun hd => hd2 (hd1 hd)) (fun hn => hn2 (hn1 hn))

private theorem wpRoInd_sa_buf_zero {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts : List Ty} {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64}
    (nTail : Nat) {body : Val i64 → Cont ts → Expr Val Cont rs}
    {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m) (hfit : 8 * (nTail + 1) < 2 ^ 31)
    (hbody : ∀ (p : BitVec 64) (m1 : Mem 64), (region p (8 * (nTail + 1)) ⋆ H) m1 →
      (m.inter ro.mem = ∅ → m1.inter ro.mem = ∅) →
      (webPkiNullReserved ro m → webPkiNullReserved ro m1 ∧ p ≠ 0#64) →
      ∀ (done : Cont ts),
        (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p (8 * (nTail + 1))) m_out →
          (∀ m', H' m' → wpRoInd ro Γ Ψ Q X (k res) m') → done res m_out) →
        wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p (8 * (nTail + 1))) m_out ∧ Q r m')
          (fun g cs xs m_out => (X g cs xs ⋆ region p (8 * (nTail + 1))) m_out) (body p done) m1) :
    wpRoInd ro Γ Ψ Q X (.stackalloc (8 * (nTail + 1)) 1 (fun p done =>
      .store (t := i64) (Arg.imm 0#64) (Arg.var p) (zeroI64Tail p 8 (body p done) nTail)) k) m := by
  refine wpRoInd_sa_region hm ⟨by decide, ⟨16, rfl⟩, by omega⟩
    fun p m0 hm0 hDisj0 _ hNull0 _ done hdone => ?_
  have hfit64 : 8 * (nTail + 1) ≤ 2 ^ 64 := by omega
  have h0eq : p = p + BitVec.ofNat 64 0 := by simp
  rw [h0eq]
  refine wpRoInd_zero_i64_at (off := 0) (by omega) hfit64 hm0 fun m1 hm1 hd1 hn1 => ?_
  rw [← h0eq]
  refine wpRoInd_zero_i64_tail nTail 8 m1 (by omega) hfit64 hm1 fun m2 hm2 hd2 hn2 => ?_
  exact hbody p m2 hm2 (fun hd => hd2 (hd1 (hDisj0 hd)))
    (fun hn => let ⟨hn0, hp⟩ := hNull0 hn; ⟨hn2 (hn1 hn0), hp (by omega)⟩) done hdone

private theorem load_bytes_slice_i8_ro {ro : RoState} {p : BitVec 64} {bs : List UInt8}
    {off : Nat} {v : BitVec 8} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : off + 1 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hslice : (bs.drop off).take 1 = Int.toBytes 1 v.toInt)
    (hm : (Eq (bs.At p) ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i8 (p + BitVec.ofNat 64 off) = some v := by
  obtain ⟨R', hm'⟩ := ram_slice ⟨R, hm⟩ hle hfit
  rw [hslice] at hm'
  have hc : (cell8 (p + BitVec.ofNat 64 off) v ⋆ R') m := by
    dsimp only [cell8]; rw [cell_i8_eq_bytes]; exact hm'
  exact load_cell8_ro hc

private theorem load_bytes_slice_i64_ro {ro : RoState} {p : BitVec 64} {bs : List UInt8}
    {off : Nat} {v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : off + 8 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hslice : (bs.drop off).take 8 = Int.toBytes 8 v.toInt)
    (hm : (Eq (bs.At p) ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i64 (p + BitVec.ofNat 64 off) = some v := by
  obtain ⟨R', hm'⟩ := ram_slice ⟨R, hm⟩ hle hfit
  rw [hslice] at hm'
  exact load_cell64_ro hm'

private theorem sha256Digest_length (msg : List UInt8) : (Sha256.sha256Digest msg).length = 32 := by
  simp [Sha256.sha256Digest, Sha256.State.toBEBytes, Sha256.State.toWords, Sha256.wordToBEBytes]

private theorem parseDerP256Scalar32_length {bs s32 : List UInt8}
    (h : parseDerP256Scalar32 bs = some s32) : s32.length = 32 := by
  unfold parseDerP256Scalar32 at h
  by_cases h1 : (!derIntegerValid24 bs true) = true
  · simp only [h1, ↓reduceIte] at h; cases h
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
  generalize hB : (if decide (bs.length > 1) && bs.getD 0 0 == 0x00 then bs.drop 1 else bs) =
    body at h
  by_cases h2 : (body.isEmpty || decide (body.length > 32)) = true
  · simp only [h2, ↓reduceIte] at h; cases h
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h3 : (decide (1 ≤ fromBytesBE body) && decide (fromBytesBE body < p256Order)) = true
  · simp only [h3, ↓reduceIte, Option.some.injEq] at h; subst h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h2
    simp; omega
  · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem parseEcdsaDerSigP256_length {bs rs64 : List UInt8}
    (h : parseEcdsaDerSigP256 bs = some rs64) : rs64.length = 64 := by
  unfold parseEcdsaDerSigP256 at h
  by_cases h0 : (decide (bs.length < 8) || decide (bs.length > 72)) = true
  · simp only [h0, ↓reduceIte] at h; cases h
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
  cases h1 : derGetTlv24 bs 0x30 with
  | none => simp only [h1] at h; cases h
  | some p1 =>
    rcases p1 with ⟨seq, r1⟩; cases r1 with
    | cons _ _ => simp only [h1] at h; cases h
    | nil =>
      simp only [h1] at h
      cases h2 : derGetTlv24 seq 0x02 with
      | none => simp only [h2] at h; cases h
      | some p2 =>
        rcases p2 with ⟨rBs, seq1⟩; simp only [h2] at h
        cases h3 : derGetTlv24 seq1 0x02 with
        | none => simp only [h3] at h; cases h
        | some p3 =>
          rcases p3 with ⟨sBs, r3⟩; cases r3 with
          | cons _ _ => simp only [h3] at h; cases h
          | nil =>
            simp only [h3] at h
            cases hr : parseDerP256Scalar32 rBs with
            | none => simp only [hr] at h; cases h
            | some r32 =>
              simp only [hr] at h
              cases hs : parseDerP256Scalar32 sBs with
              | none => simp only [hs] at h; cases h
              | some s32 =>
                simp only [hs, Option.some.injEq] at h; subst h
                rw [List.length_append, parseDerP256Scalar32_length hr,
                  parseDerP256Scalar32_length hs]

private theorem parseEcdsaDerSigP256_of_bad_len {bs : List UInt8}
    (hbad : bs.length < 8 ∨ 72 < bs.length) : parseEcdsaDerSigP256 bs = none := by
  unfold parseEcdsaDerSigP256
  have h : (decide (bs.length < 8) || decide (bs.length > 72)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt]; exact hbad
  simp [h]

/-- ECDSA-P256 branch of `bssl_x509_verify_cert_sig`. -/
private theorem wpRoInd_verify_ecdsa_p256 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {oracle : SigOracle} {rawEcdsa : List UInt8 → List UInt8 → List UInt8 → Bool}
    {Q : Post [i32]} {X : XPost} {certPtr parsedPtr issPubPtr : BitVec 64}
    {rec : BSSL_X509_PARSED} {p : ParsedX509Cert} {certDer issPub : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hSigParse : Γ.Has "bssl_ecdsa_p256_sig_parse_der" (bsslEcdsaP256SigParseDerSpec ro))
    (hShaInit : Γ.Has "bssl_md_sha256_init" bsslMdSha256InitSpec)
    (hShaUpd : Γ.Has "bssl_md_sha256_update" (bsslMdSha256UpdateSpec ro))
    (hShaFin : Γ.Has "bssl_md_sha256_final" bsslMdSha256FinalSpec)
    (hEcdsaRaw : Γ.Has "bssl_ecdsa_p256_verify_raw" (ecdsaP256VerifyRawOracleSpec rawEcdsa))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hOracleEcdsa : ∀ pub tbs rs,
      oracle.verifyEcdsaP256 pub tbs rs = rawEcdsa pub (Sha256.sha256Digest tbs) rs)
    (hc0 : certPtr ≠ 0#64) (hi0 : issPubPtr ≠ 0#64)
    (hNull0 : webPkiNullReserved ro m)
    (hM : ParsedCertMatches certPtr certDer rec p)
    (hSigAlg : p.sigAlg = .ecdsaP256)
    (hCNW : certPtr.toNat + certDer.length < 2 ^ 64)
    (hTbsBits : p.tbsDer.length * 8 < 2 ^ 64)
    (hIss65 : issPub.length = 65)
    (hmRec : (Eq (rec.At parsedPtr) ⋆ R) m)
    (hCertRam : ∃ Rc, (Eq (certDer.At certPtr) ⋆ Rc) m)
    (hPubRam : ∃ Rp, (Eq (issPub.At issPubPtr) ⋆ Rp) m)
    (hQ : ∀ res : BitVec 32,
      (res = 1#32 ↔ verifyCertSigWebPki oracle p .ecdsaP256 issPub = true) →
      (res = 0#32 ∨ res = 1#32) → Q (res, ()) m) :
    wpRoInd ro Γ Ψ Q X
      (.stackalloc 64 1 (ts := [i32]) (fun pRs dRs =>
        .store (t := i64) (Arg.imm 0#64) (Arg.var pRs)
          (zeroI64Tail pRs 8
            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var parsedPtr, Arg.imm 16#64, ()) } fun a1 =>
             .load i64 (Arg.var a1.fst) fun soff =>
             .let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var certPtr, Arg.var soff, ()) } fun sp =>
             .let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var parsedPtr, Arg.imm 24#64, ()) } fun a2 =>
             .load i64 (Arg.var a2.fst) fun slen =>
             .let_ { sig := [i32], code := OpCode.sext 32 64,
                     args := (Arg.imm 0#32, ()) } fun z0 =>
             .let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var pRs, Arg.var z0.fst, ()) } fun rsp =>
             .call (as := [i64, i64, i64]) (bs := [i32]) "bssl_ecdsa_p256_sig_parse_der"
               (Arg.var sp.fst, Arg.var slen, Arg.var rsp.fst, ()) fun r1 =>
             .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                     args := (Arg.var r1.fst, Arg.imm 0#32, ()) } fun ok1 =>
             .jnz (Arg.var ok1.fst)
               (.stackalloc 112 1 (ts := [i32]) (fun pCtx dCtx =>
                 .store (t := i64) (Arg.imm 0#64) (Arg.var pCtx)
                   (zeroI64Tail pCtx 8
                     (.stackalloc 32 1 (ts := [i32]) (fun pDig dDig =>
                       .store (t := i64) (Arg.imm 0#64) (Arg.var pDig)
                         (zeroI64Tail pDig 8
                           (.let_ { sig := [i32], code := OpCode.sext 32 64,
                                    args := (Arg.imm 0#32, ()) } fun z1 =>
                            .let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var pCtx, Arg.var z1.fst, ()) } fun c1 =>
                            .call (as := [i64]) (bs := []) "bssl_md_sha256_init"
                              (Arg.var c1.fst, ()) fun _ =>
                            .let_ { sig := [i32], code := OpCode.sext 32 64,
                                    args := (Arg.imm 0#32, ()) } fun z2 =>
                            .let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var pCtx, Arg.var z2.fst, ()) } fun c2 =>
                            .load i64 (Arg.var parsedPtr) fun toff =>
                            .let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var certPtr, Arg.var toff, ()) } fun tp =>
                            .let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var parsedPtr, Arg.imm 8#64, ()) } fun a3 =>
                            .load i64 (Arg.var a3.fst) fun tlen =>
                            .call (as := [i64, i64, i64]) (bs := []) "bssl_md_sha256_update"
                              (Arg.var c2.fst, Arg.var tp.fst, Arg.var tlen, ()) fun _ =>
                            .let_ { sig := [i32], code := OpCode.sext 32 64,
                                    args := (Arg.imm 0#32, ()) } fun z3 =>
                            .let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var pDig, Arg.var z3.fst, ()) } fun dg1 =>
                            .let_ { sig := [i32], code := OpCode.sext 32 64,
                                    args := (Arg.imm 0#32, ()) } fun z4 =>
                            .let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var pCtx, Arg.var z4.fst, ()) } fun c3 =>
                            .call (as := [i64, i64]) (bs := []) "bssl_md_sha256_final"
                              (Arg.var dg1.fst, Arg.var c3.fst, ()) fun _ =>
                            .let_ { sig := [i32], code := OpCode.sext 32 64,
                                    args := (Arg.imm 0#32, ()) } fun z5 =>
                            .let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var pDig, Arg.var z5.fst, ()) } fun dg2 =>
                            .let_ { sig := [i32], code := OpCode.sext 32 64,
                                    args := (Arg.imm 0#32, ()) } fun z6 =>
                            .let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var pRs, Arg.var z6.fst, ()) } fun rs2 =>
                            .call (as := [i64, i64, i64]) (bs := [i32]) "bssl_ecdsa_p256_verify_raw"
                              (Arg.var issPubPtr, Arg.var dg2.fst, Arg.var rs2.fst, ()) fun rv =>
                            .let_ { sig := [i32], code := OpCode.sext 32 64,
                                    args := (Arg.imm 0#32, ()) } fun z7 =>
                            .let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var pRs, Arg.var z7.fst, ()) } fun rs3 =>
                            .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
                              (Arg.var rs3.fst, Arg.imm 64#64, ()) fun _ =>
                            .let_ { sig := [i32], code := OpCode.sext 32 64,
                                    args := (Arg.imm 0#32, ()) } fun z8 =>
                            .let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var pDig, Arg.var z8.fst, ()) } fun dg3 =>
                            .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
                              (Arg.var dg3.fst, Arg.imm 32#64, ()) fun _ =>
                            .jump dDig (Arg.var rv.fst, ())) 3))
                       fun r => .jump dCtx (Arg.var r.fst, ())) 13))
                 fun r => .jump dRs (Arg.var r.fst, ()))
               (.jump dRs (Arg.imm 0#32, ()))) 7))
        fun r => .ret (Arg.var r.fst, ())) m := by
  have hTbsB : rec.tbs_off.toNat + rec.tbs_len.toNat ≤ certDer.length := hM.1
  have hTbsEq : (certDer.drop rec.tbs_off.toNat).take rec.tbs_len.toNat = p.tbsDer := hM.2.1
  have hSigB : rec.sig_off.toNat + rec.sig_len.toNat ≤ certDer.length := hM.2.2.1
  have hSigEq : (certDer.drop rec.sig_off.toNat).take rec.sig_len.toNat = p.sigRaw := hM.2.2.2.1
  have hTbsLen : p.tbsDer.length = rec.tbs_len.toNat := by
    rw [← hTbsEq, List.length_take, List.length_drop]; omega
  have hSigLen : p.sigRaw.length = rec.sig_len.toNat := by
    rw [← hSigEq, List.length_take, List.length_drop]; omega
  have hSigOffBv : BitVec.ofNat 64 rec.sig_off.toNat = rec.sig_off :=
    BitVec.eq_of_toNat_eq (by simp)
  have hTbsOffBv : BitVec.ofNat 64 rec.tbs_off.toNat = rec.tbs_off :=
    BitVec.eq_of_toNat_eq (by simp)
  have hSigPtrNe : certPtr + rec.sig_off ≠ 0#64 :=
    hSigOffBv ▸ ptr_add_ne_zero hc0 hCNW (by omega)
  have hSigPtrNW : (certPtr + rec.sig_off).toNat + p.sigRaw.length < 2 ^ 64 :=
    hSigOffBv ▸ ptr_add_no_wrap hCNW (by omega)
  have hSigSlice : ∃ R', (Eq (p.sigRaw.At (certPtr + rec.sig_off)) ⋆ R') m := by
    have h := ram_slice hCertRam hSigB (by omega)
    rwa [hSigOffBv, hSigEq] at h
  have hTbsSlice : ∃ R', (Eq (p.tbsDer.At (certPtr + rec.tbs_off)) ⋆ R') m := by
    have h := ram_slice hCertRam hTbsB (by omega)
    rwa [hTbsOffBv, hTbsEq] at h
  refine wpRoInd_sa_buf_zero (H := Eq m) 7 rfl (by decide) fun pRs m1 hm1 _ hNull1 dRs hdRs => ?_
  obtain ⟨hNull1', hpRsNe⟩ := hNull1 hNull0
  have hLdSoff : loadVal (roLoadMem ro.mem m1) i64 (parsedPtr + 16#64) = some rec.sig_off :=
    load_bytes_slice_i64_ro (off := 16) (by rw [rec.toBytes_length]; decide)
      (by rw [rec.toBytes_length]; decide) rec.slice_sig_off
      (by have h := sep_subst_eq_l (by fperm hm1) hmRec; fperm h)
  have hLdSlen : loadVal (roLoadMem ro.mem m1) i64 (parsedPtr + 24#64) = some rec.sig_len :=
    load_bytes_slice_i64_ro (off := 24) (by rw [rec.toBytes_length]; decide)
      (by rw [rec.toBytes_length]; decide) rec.slice_sig_len
      (by have h := sep_subst_eq_l (by fperm hm1) hmRec; fperm h)
  refine ⟨rec.sig_off, hLdSoff, rec.sig_len, hLdSlen, ?_⟩
  have hz64 : BitVec.signExtend 64 0#32 = 0#64 := Base.bv64_signExtend_zero
  have hRet0 : verifyCertSigWebPki oracle p .ecdsaP256 issPub = false →
      ∀ mF, (region pRs 64 ⋆ Eq m) mF → dRs (0#32, ()) mF := fun hF mF hmF =>
    hdRs (0#32, ()) mF (Eq m) (by fperm hmF) fun _ heq =>
      heq ▸ hQ 0#32 (by simp [hF]) (Or.inl rfl)
  change wpRoInd ro Γ Ψ _ _ (.call (as := [i64, i64, i64]) (bs := [i32])
    "bssl_ecdsa_p256_sig_parse_der"
    (Arg.var (certPtr + rec.sig_off), Arg.var rec.sig_len,
     Arg.var (pRs + BitVec.signExtend 64 0#32), ()) _) m1
  rw [hz64, BitVec.add_zero]
  by_cases hBadLen : rec.sig_len.ult 8#64 = true ∨ (72#64).ult rec.sig_len = true
  · have hLenBad : p.sigRaw.length < 8 ∨ 72 < p.sigRaw.length := by
      rcases hBadLen with h | h
      · left; simp only [BitVec.ult, show (8#64 : BitVec 64).toNat = 8 from rfl,
          decide_eq_true_eq] at h; omega
      · right; simp only [BitVec.ult, show (72#64 : BitVec 64).toNat = 72 from rfl,
          decide_eq_true_eq] at h; omega
    have hVrfF : verifyCertSigWebPki oracle p .ecdsaP256 issPub = false := by
      unfold verifyCertSigWebPki; rw [hSigAlg, parseEcdsaDerSigP256_of_bad_len hLenBad]; rfl
    refine wpRoInd_call_has hSigParse (fun r m' => r.1 = 0#32 ∧ m' = m1) ?_ ?_
    · dsimp only [bsslEcdsaP256SigParseDerSpec, vals, Arg.val]
      rw [ite_eq_left (hBadLen.elim (fun h => Or.inr (Or.inr (Or.inl h)))
        (fun h => Or.inr (Or.inr (Or.inr h))))]
      exact ⟨rfl, rfl⟩
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr; subst m'
      exact wpRoInd_jnz_ne0_0 (hRet0 hVrfF m1 hm1)
  have hBad1 : rec.sig_len.ult 8#64 ≠ true := fun h => hBadLen (Or.inl h)
  have hBad2 : (72#64).ult rec.sig_len ≠ true := fun h => hBadLen (Or.inr h)
  cases hDerSig : parseEcdsaDerSigP256 p.sigRaw with
  | none =>
    have hVrfF : verifyCertSigWebPki oracle p .ecdsaP256 issPub = false := by
      unfold verifyCertSigWebPki; rw [hSigAlg, hDerSig]; rfl
    refine wpRoInd_call_has hSigParse (fun r m' => r.1 = 0#32 ∧ (region pRs 64 ⋆ Eq m) m') ?_ ?_
    · dsimp only [bsslEcdsaP256SigParseDerSpec, vals, Arg.val]
      rw [ite_eq_right (by intro h; rcases h with h | h | h | h
                           · exact hSigPtrNe h
                           · exact hpRsNe h
                           · exact hBad1 h
                           · exact hBad2 h)]
      refine ⟨hNull1', p.sigRaw, Eq m, hSigLen, hSigPtrNW, hm1,
        Or.inl (fun mr hmr => hmr ▸ hSigSlice), ?_⟩
      rw [hDerSig]; exact fun _ hm' => ⟨rfl, hm'⟩
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr
      exact wpRoInd_jnz_ne0_0 (hRet0 hVrfF m' hm')
  | some rs64 =>
    have hrsLen : rs64.length = 64 := parseEcdsaDerSigP256_length hDerSig
    refine wpRoInd_call_has hSigParse (fun r m2 => r.1 = 1#32 ∧ (Eq (rs64.At pRs) ⋆ Eq m) m2) ?_ ?_
    · dsimp only [bsslEcdsaP256SigParseDerSpec, vals, Arg.val]
      rw [ite_eq_right (by intro h; rcases h with h | h | h | h
                           · exact hSigPtrNe h
                           · exact hpRsNe h
                           · exact hBad1 h
                           · exact hBad2 h)]
      refine ⟨hNull1', p.sigRaw, Eq m, hSigLen, hSigPtrNW, hm1,
        Or.inl (fun mr hmr => hmr ▸ hSigSlice), ?_⟩
      rw [hDerSig]; exact fun _ hm2 => ⟨rfl, hm2⟩
    · rintro ⟨rc, ⟨⟩⟩ m2 ⟨hr, hm2⟩; subst hr
      refine wpRoInd_jnz_ne0_1 ?_
      have hdom12 : ∀ a, a ∈ m1 ↔ a ∈ m2 :=
        sep_eq_same_dom (fun _ _ => bytes_region_same_dom hrsLen) hm1 hm2
      have hNull2 := nullReserved_of_same_dom hdom12 hNull1'
      refine wpRoInd_sa_buf_zero (H := Eq m2) 13 rfl (by decide)
        fun pCtx m3 hm3 _ hNull3 dCtx hdCtx => ?_
      obtain ⟨hNull3', hpCtxNe⟩ := hNull3 hNull2
      refine wpRoInd_sa_buf_zero (H := Eq m3) 3 rfl (by decide)
        fun pDig m4 hm4 _ hNull4 dDig hdDig => ?_
      obtain ⟨_, hpDigNe⟩ := hNull4 hNull3'
      have hm4S : (region pCtx 112 ⋆ region pDig 32 ⋆ Eq (rs64.At pRs) ⋆ Eq m) m4 := by
        have h1 := sep_subst_eq_l (by fperm hm3) hm2
        have h2 := sep_subst_eq_l (by fperm hm4) h1; fperm h2
      change wpRoInd ro Γ Ψ _ _ (.call (as := [i64]) (bs := []) "bssl_md_sha256_init"
        (Arg.var (pCtx + BitVec.signExtend 64 0#32), ()) _) m4
      rw [hz64, BitVec.add_zero]
      refine wpRoInd_call_has hShaInit (fun () m5 =>
          (BsslSha256CtxMem [] pCtx ⋆ region pDig 32 ⋆ Eq (rs64.At pRs) ⋆ Eq m) m5)
        (by dsimp only [bsslMdSha256InitSpec, vals, Arg.val, bsslSha256CtxBytes]
            exact ⟨region pDig 32 ⋆ Eq (rs64.At pRs) ⋆ Eq m, by fperm hm4S, fun _ h => by fperm h⟩)
        fun () m5 hm5 => ?_
      have hLdToff : loadVal (roLoadMem ro.mem m5) i64 parsedPtr = some rec.tbs_off := by
        have h := load_bytes_slice_i64_ro (ro := ro) (bs := rec.toBytes) (off := 0)
          (by rw [rec.toBytes_length]; decide) (by rw [rec.toBytes_length]; decide)
          (by simpa using rec.slice_tbs_off)
          (by have h := sep_subst_eq_l (by fperm hm5) hmRec; fperm h)
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
      have hLdTlen : loadVal (roLoadMem ro.mem m5) i64 (parsedPtr + 8#64) = some rec.tbs_len :=
        load_bytes_slice_i64_ro (off := 8) (by rw [rec.toBytes_length]; decide)
          (by rw [rec.toBytes_length]; decide) rec.slice_tbs_len
          (by have h := sep_subst_eq_l (by fperm hm5) hmRec; fperm h)
      refine ⟨rec.tbs_off, hLdToff, rec.tbs_len, hLdTlen, ?_⟩
      change wpRoInd ro Γ Ψ _ _ (.call (as := [i64, i64, i64]) (bs := []) "bssl_md_sha256_update"
        (Arg.var (pCtx + BitVec.signExtend 64 0#32), Arg.var (certPtr + rec.tbs_off),
         Arg.var rec.tbs_len, ()) _) m5
      rw [hz64, BitVec.add_zero]
      refine wpRoInd_call_has hShaUpd (fun () m6 =>
          (BsslSha256CtxMem p.tbsDer pCtx ⋆ region pDig 32 ⋆ Eq (rs64.At pRs) ⋆ Eq m) m6) ?_
        fun () m6 hm6 => ?_
      · dsimp only [bsslMdSha256UpdateSpec, vals, Arg.val]
        by_cases ht0 : rec.tbs_len = 0#64
        · rw [ite_eq_left ht0]
          have hnil : p.tbsDer = [] := List.eq_nil_of_length_eq_zero (by rw [hTbsLen, ht0]; rfl)
          rw [hnil]; exact hm5
        · rw [ite_eq_right ht0]
          refine ⟨[], p.tbsDer, region pDig 32 ⋆ Eq (rs64.At pRs) ⋆ Eq m, hTbsLen,
            by simpa using hTbsBits, by fperm hm5, ?_, fun _ h => by
              simp only [List.nil_append] at h; fperm h⟩
          intro mr hmr
          obtain ⟨R', hR'⟩ := hTbsSlice
          have h := sep_subst_eq_l (by fperm hmr : (Eq m ⋆ _) mr) hR'
          exact ⟨_, by fperm h⟩
      · change wpRoInd ro Γ Ψ _ _ (.call (as := [i64, i64]) (bs := []) "bssl_md_sha256_final"
          (Arg.var (pDig + BitVec.signExtend 64 0#32),
           Arg.var (pCtx + BitVec.signExtend 64 0#32), ()) _) m6
        rw [hz64, BitVec.add_zero, BitVec.add_zero]
        refine wpRoInd_call_has hShaFin (fun () m7 =>
            (Eq ((Sha256.sha256Digest p.tbsDer).At pDig) ⋆
              Eq ((List.replicate 112 (0 : UInt8)).At pCtx) ⋆ Eq (rs64.At pRs) ⋆ Eq m) m7)
          (by dsimp only [bsslMdSha256FinalSpec, vals, Arg.val, bsslSha256CtxBytes]
              exact ⟨p.tbsDer, Eq (rs64.At pRs) ⋆ Eq m, hTbsBits, by fperm hm6,
                fun _ h => by fperm h⟩)
          fun () m7 hm7 => ?_
        change wpRoInd ro Γ Ψ _ _ (.call (as := [i64, i64, i64]) (bs := [i32])
          "bssl_ecdsa_p256_verify_raw"
          (Arg.var issPubPtr, Arg.var (pDig + BitVec.signExtend 64 0#32),
           Arg.var (pRs + BitVec.signExtend 64 0#32), ()) _) m7
        rw [hz64, BitVec.add_zero, BitVec.add_zero]
        let okRaw := rawEcdsa issPub (Sha256.sha256Digest p.tbsDer) rs64
        refine wpRoInd_call_has hEcdsaRaw (fun r m8 =>
            r.1 = (if okRaw then 1#32 else 0#32) ∧ m8 = m7) ?_ ?_
        · dsimp only [ecdsaP256VerifyRawOracleSpec, vals, Arg.val]
          rw [ite_eq_right (by intro h; rcases h with h | h | h
                               · exact hi0 h
                               · exact hpDigNe h
                               · exact hpRsNe h)]
          obtain ⟨Rp, hRp⟩ := hPubRam
          have hPubM7 : MemBytesReadable m7 issPubPtr issPub :=
            ⟨_, by have h := sep_subst_eq_l (by fperm hm7 : (Eq m ⋆ _) m7) hRp; fperm h⟩
          exact ⟨issPub, Sha256.sha256Digest p.tbsDer, rs64, hIss65,
            sha256Digest_length p.tbsDer, hrsLen, hPubM7,
            ⟨_, by fperm hm7⟩, ⟨_, by fperm hm7⟩, rfl, rfl⟩
        · rintro ⟨rv, ⟨⟩⟩ m8 ⟨hrv, hm8⟩; subst hrv; subst m8
          change wpRoInd ro Γ Ψ _ _ (.call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
            (Arg.var (pRs + BitVec.signExtend 64 0#32), Arg.imm 64#64, ()) _) m7
          rw [hz64, BitVec.add_zero]
          have hm7Rs : (region pRs 64 ⋆ (Eq ((Sha256.sha256Digest p.tbsDer).At pDig) ⋆
              Eq ((List.replicate 112 (0 : UInt8)).At pCtx) ⋆ Eq m)) m7 :=
            bytes_to_region_sep hrsLen (by fperm hm7)
          refine wpRoInd_call_memzero hZero hm7Rs fun m9 hm9 _ => ?_
          change wpRoInd ro Γ Ψ _ _ (.call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
            (Arg.var (pDig + BitVec.signExtend 64 0#32), Arg.imm 32#64, ()) _) m9
          rw [hz64, BitVec.add_zero]
          have hm9Dig : (region pDig 32 ⋆ (Eq ((List.replicate 64 (0 : UInt8)).At pRs) ⋆
              Eq ((List.replicate 112 (0 : UInt8)).At pCtx) ⋆ Eq m)) m9 :=
            bytes_to_region_sep (sha256Digest_length p.tbsDer) (by fperm hm9)
          refine wpRoInd_call_memzero hZero hm9Dig fun m10 hm10 _ => ?_
          have hm10Reg : (region pDig 32 ⋆ region pCtx 112 ⋆ region pRs 64 ⋆ Eq m) m10 := by
            have hm10' : (Eq ((List.replicate 32 (0 : UInt8)).At pDig) ⋆
                Eq ((List.replicate 64 (0 : UInt8)).At pRs) ⋆
                Eq ((List.replicate 112 (0 : UInt8)).At pCtx) ⋆ Eq m) m10 := by
              change (Eq ((List.replicate 32 (0 : UInt8)).At pDig) ⋆ _) m10 at hm10; fperm hm10
            have r1 := bytes_to_region_sep (p := pDig) (n := 32)
              (List.length_replicate (n := 32) (a := (0 : UInt8))) (by fperm hm10')
            have r2 := bytes_to_region_sep (p := pCtx) (n := 112)
              (List.length_replicate (n := 112) (a := (0 : UInt8))) (by fperm r1)
            have r3 := bytes_to_region_sep (p := pRs) (n := 64)
              (List.length_replicate (n := 64) (a := (0 : UInt8))) (by fperm r2)
            fperm r3
          refine hdDig _ m10 (region pCtx 112 ⋆ region pRs 64 ⋆ Eq m) (by fperm hm10Reg)
            fun _ u1 => hdCtx _ _ (region pRs 64 ⋆ Eq m) (by fperm u1)
            fun _ u2 => hdRs _ _ (Eq m) (by fperm u2) fun _ heq => ?_
          subst heq
          have hVrfEq : verifyCertSigWebPki oracle p .ecdsaP256 issPub = okRaw := by
            unfold verifyCertSigWebPki; rw [hSigAlg, hDerSig]
            exact hOracleEcdsa issPub p.tbsDer rs64
          refine hQ _ ?_ (by cases okRaw <;> simp)
          rw [hVrfEq]; cases okRaw <;> simp

/-- Canonical FrameCalc V2.9 WP proof for `bssl_x509_verify_cert_sig`. -/
public theorem bssl_x509_verify_cert_sig_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (oracle : SigOracle) (rawEcdsa : List UInt8 → List UInt8 → List UInt8 → Bool)
    (hEd : Γ.Has "bssl_ed25519_verify" (ed25519VerifyOracleSpec oracle.verifyEd25519))
    (hSigParse : Γ.Has "bssl_ecdsa_p256_sig_parse_der" (bsslEcdsaP256SigParseDerSpec ro))
    (hShaInit : Γ.Has "bssl_md_sha256_init" bsslMdSha256InitSpec)
    (hShaUpd : Γ.Has "bssl_md_sha256_update" (bsslMdSha256UpdateSpec ro))
    (hShaFin : Γ.Has "bssl_md_sha256_final" bsslMdSha256FinalSpec)
    (hEcdsaRaw : Γ.Has "bssl_ecdsa_p256_verify_raw" (ecdsaP256VerifyRawOracleSpec rawEcdsa))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hOracleEcdsa : ∀ pub tbs rs,
      oracle.verifyEcdsaP256 pub tbs rs = rawEcdsa pub (Sha256.sha256Digest tbs) rs) :
    ∀ a m Q X, bsslX509VerifyCertSigSpec ro oracle a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_x509_verify_cert_sig_body a m Q X := by
  rintro ⟨certPtr, parsedPtr, issKt, issPubPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_x509_verify_cert_sig_body
  dsimp only [bsslX509VerifyCertSigSpec] at hspec
  by_cases hc0 : certPtr = 0#64
  · subst hc0; rw [ite_eq_left (Or.inl rfl)] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hc0 ?_
  by_cases hp0 : parsedPtr = 0#64
  · subst hp0; rw [ite_eq_left (Or.inr (Or.inl rfl))] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hp0 ?_
  by_cases hi0 : issPubPtr = 0#64
  · subst hi0; rw [ite_eq_left (Or.inr (Or.inr rfl))] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hi0 ?_
  rw [ite_eq_right (by intro h; rcases h with h | h | h
                       · exact hc0 h
                       · exact hp0 h
                       · exact hi0 h)] at hspec
  obtain ⟨hNull0, rec, p, certDer, issPub, R, hM, hCNW, hTbsBits, hIss32, hIss65,
    hmRec, hCertRam, hPubRam, hQ⟩ := hspec
  have hLdSa : loadVal (roLoadMem ro.mem m) i8 (parsedPtr + 93#64) = some rec.sig_alg :=
    load_bytes_slice_i8_ro (off := 93) (by rw [rec.toBytes_length]; decide)
      (by rw [rec.toBytes_length]; decide) rec.slice_sig_alg hmRec
  refine ⟨rec.sig_alg, hLdSa, ?_⟩
  have hRecSa : rec.sig_alg = keyTypeCode p.sigAlg := hM.2.2.2.2.2.1
  by_cases hSaNe : rec.sig_alg ≠ issKt
  · have hNe32 : (BitVec.setWidth 32 rec.sig_alg != BitVec.setWidth 32 issKt) = true := by
      rw [bne_iff_ne]; intro heq; apply hSaNe
      have h1 := congrArg BitVec.toNat heq
      rw [Base.bv_zext_toNat (by decide), Base.bv_zext_toNat (by decide)] at h1
      exact BitVec.eq_of_toNat_eq h1
    refine ⟨fun _ => hQ 0#32 ?_ (Or.inl rfl), fun hf => absurd (hNe32.symm.trans hf) (by decide)⟩
    constructor
    · intro h01; exact absurd h01 (by decide)
    · intro hok
      by_cases h1 : issKt = 1#8
      · rw [ite_eq_left h1] at hok; subst h1
        cases hpa : p.sigAlg
        · exact absurd (hRecSa.trans (by rw [hpa]; rfl)) hSaNe
        · simp [verifyCertSigWebPki, hpa] at hok
      · rw [ite_eq_right h1] at hok
        by_cases h2 : issKt = 2#8
        · rw [ite_eq_left h2] at hok; subst h2
          cases hpa : p.sigAlg
          · simp [verifyCertSigWebPki, hpa] at hok
          · exact absurd (hRecSa.trans (by rw [hpa]; rfl)) hSaNe
        · rw [ite_eq_right h2] at hok; exact hok.elim
  have hSaEq : rec.sig_alg = issKt := Classical.not_not.mp hSaNe
  have hNe32F : (BitVec.setWidth 32 rec.sig_alg != BitVec.setWidth 32 issKt) = false := by
    rw [hSaEq]; exact bne_self_eq_false _
  refine ⟨fun ht => absurd (hNe32F.symm.trans ht) (by decide), fun _ => ?_⟩
  by_cases h1 : issKt = 1#8
  · subst h1
    have hEq1 : (BitVec.setWidth 32 (1#8 : BitVec 8) ==
        BitVec.setWidth 32 (BitVec.setWidth 8 1#32)) = true := by decide
    refine ⟨fun _ => ?_, fun hf => absurd (hEq1.symm.trans hf) (by decide)⟩
    have hpEd : p.sigAlg = .ed25519 := by
      cases hpa : p.sigAlg
      · rfl
      · rw [hpa] at hRecSa; rw [hRecSa] at hSaEq; exact absurd hSaEq (by decide)
    have hSig64 : p.sigRaw.length = 64 := hM.2.2.2.2.1 hpEd
    have hTbsB : rec.tbs_off.toNat + rec.tbs_len.toNat ≤ certDer.length := hM.1
    have hTbsEq : (certDer.drop rec.tbs_off.toNat).take rec.tbs_len.toNat = p.tbsDer := hM.2.1
    have hSigB : rec.sig_off.toNat + rec.sig_len.toNat ≤ certDer.length := hM.2.2.1
    have hSigEq : (certDer.drop rec.sig_off.toNat).take rec.sig_len.toNat = p.sigRaw := hM.2.2.2.1
    have hTbsLen : p.tbsDer.length = rec.tbs_len.toNat := by
      rw [← hTbsEq, List.length_take, List.length_drop]; omega
    have hSigLen : p.sigRaw.length = rec.sig_len.toNat := by
      rw [← hSigEq, List.length_take, List.length_drop]; omega
    have hRecSig64 : rec.sig_len = 64#64 := BitVec.eq_of_toNat_eq (by rw [← hSigLen, hSig64]; rfl)
    have hLdSL : loadVal (roLoadMem ro.mem m) i64 (parsedPtr + 24#64) = some rec.sig_len :=
      load_bytes_slice_i64_ro (off := 24) (by rw [rec.toBytes_length]; decide)
        (by rw [rec.toBytes_length]; decide) rec.slice_sig_len hmRec
    refine ⟨rec.sig_len, hLdSL, ?_⟩
    have hNe64F : (rec.sig_len != 64#64) = false := by rw [hRecSig64]; decide
    refine ⟨fun ht => absurd (hNe64F.symm.trans ht) (by decide), fun _ => ?_⟩
    have hLdTO : loadVal (roLoadMem ro.mem m) i64 parsedPtr = some rec.tbs_off := by
      have h := load_bytes_slice_i64_ro (ro := ro) (bs := rec.toBytes) (off := 0)
        (by rw [rec.toBytes_length]; decide) (by rw [rec.toBytes_length]; decide)
        (by simpa using rec.slice_tbs_off) hmRec
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    have hLdTL : loadVal (roLoadMem ro.mem m) i64 (parsedPtr + 8#64) = some rec.tbs_len :=
      load_bytes_slice_i64_ro (off := 8) (by rw [rec.toBytes_length]; decide)
        (by rw [rec.toBytes_length]; decide) rec.slice_tbs_len hmRec
    have hLdSO : loadVal (roLoadMem ro.mem m) i64 (parsedPtr + 16#64) = some rec.sig_off :=
      load_bytes_slice_i64_ro (off := 16) (by rw [rec.toBytes_length]; decide)
        (by rw [rec.toBytes_length]; decide) rec.slice_sig_off hmRec
    refine ⟨rec.tbs_off, hLdTO, rec.tbs_len, hLdTL, rec.sig_off, hLdSO, ?_⟩
    have hSigOffBv : BitVec.ofNat 64 rec.sig_off.toNat = rec.sig_off :=
      BitVec.eq_of_toNat_eq (by simp)
    have hTbsOffBv : BitVec.ofNat 64 rec.tbs_off.toNat = rec.tbs_off :=
      BitVec.eq_of_toNat_eq (by simp)
    have hSigPtrNe : certPtr + rec.sig_off ≠ 0#64 :=
      hSigOffBv ▸ ptr_add_ne_zero hc0 hCNW (by omega)
    have hTbsPtrNe : certPtr + rec.tbs_off ≠ 0#64 :=
      hTbsOffBv ▸ ptr_add_ne_zero hc0 hCNW (by omega)
    have hSigSlice : MemBytesReadable m (certPtr + rec.sig_off) p.sigRaw := by
      have h := ram_slice hCertRam hSigB (by omega); rwa [hSigOffBv, hSigEq] at h
    have hTbsSlice : MemBytesReadable m (certPtr + rec.tbs_off) p.tbsDer := by
      have h := ram_slice hCertRam hTbsB (by omega); rwa [hTbsOffBv, hTbsEq] at h
    let okEd := oracle.verifyEd25519 issPub p.tbsDer p.sigRaw
    refine wpRoInd_call_has hEd (fun r m' => r.1 = (if okEd then 1#32 else 0#32) ∧ m' = m) ?_ ?_
    · dsimp only [ed25519VerifyOracleSpec, vals, Arg.val]
      rw [ite_eq_right (by intro h; rcases h with h | h | ⟨_, h⟩
                           · exact hi0 h
                           · exact hSigPtrNe h
                           · exact hTbsPtrNe h)]
      exact ⟨issPub, p.tbsDer, p.sigRaw, hIss32 rfl, hSig64, hTbsLen,
        hPubRam, hSigSlice, fun _ => hTbsSlice, rfl, rfl⟩
    · rintro ⟨rv, ⟨⟩⟩ m' ⟨hrv, hm'⟩; subst hrv; subst m'
      refine hQ _ ?_ (by cases okEd <;> simp)
      have hVrfEq : verifyCertSigWebPki oracle p .ed25519 issPub = okEd := by
        unfold verifyCertSigWebPki; rw [hpEd]; rfl
      rw [ite_eq_left rfl, hVrfEq]; simp [hIss32 rfl]
  · have hEq1F : (BitVec.setWidth 32 issKt ==
        BitVec.setWidth 32 (BitVec.setWidth 8 1#32)) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; apply h1
      have h' := congrArg BitVec.toNat heq
      rw [Base.bv_zext_toNat (by decide), Base.bv_zext_toNat (by decide)] at h'
      exact BitVec.eq_of_toNat_eq h'
    refine ⟨fun ht => absurd (hEq1F.symm.trans ht) (by decide), fun _ => ?_⟩
    by_cases h2 : issKt = 2#8
    · subst h2
      have hEq2 : (BitVec.setWidth 32 (2#8 : BitVec 8) ==
          BitVec.setWidth 32 (BitVec.setWidth 8 2#32)) = true := by decide
      refine ⟨fun _ => ?_, fun hf => absurd (hEq2.symm.trans hf) (by decide)⟩
      have hpEc : p.sigAlg = .ecdsaP256 := by
        cases hpa : p.sigAlg
        · rw [hpa] at hRecSa; rw [hRecSa] at hSaEq; exact absurd hSaEq (by decide)
        · rfl
      exact wpRoInd_verify_ecdsa_p256 hSigParse hShaInit hShaUpd hShaFin hEcdsaRaw hZero
        hOracleEcdsa hc0 hi0 hNull0 hM hpEc hCNW hTbsBits (hIss65 rfl) hmRec hCertRam hPubRam
        fun res hiff h01 =>
          hQ res (by rw [ite_eq_right h1, ite_eq_left rfl]; simp [hIss65 rfl, hiff]) h01
    · have hEq2F : (BitVec.setWidth 32 issKt ==
          BitVec.setWidth 32 (BitVec.setWidth 8 2#32)) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; apply h2
        have h' := congrArg BitVec.toNat heq
        rw [Base.bv_zext_toNat (by decide), Base.bv_zext_toNat (by decide)] at h'
        exact BitVec.eq_of_toNat_eq h'
      refine ⟨fun ht => absurd (hEq2F.symm.trans ht) (by decide), fun _ => ?_⟩
      exact hQ 0#32 (by rw [ite_eq_right h1, ite_eq_right h2]; simp) (Or.inl rfl)

#assert_std3 bssl_x509_verify_cert_sig_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
