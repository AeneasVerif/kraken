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
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Examples.BoringSsl.Spec
public import LeanQbe.T.Examples.BoringSsl.Types
public import LeanQbe.T.Examples.BoringSsl.Asymmetric
public import LeanQbe.T.Examples.BoringSsl.FullMod
public import LeanQbe.T.Examples.BoringSsl.Proofs.Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.Asymmetric
public import LeanQbe.T.Examples.BoringSsl.Proofs.AsymmetricDer
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# BoringSSL X.509 v3 Extraction, Trusted-CA Verification, & Witnesses (`Proofs.AsymmetricX509`)

FrameCalc V2.9 weakest-precondition (`Func.wpRoInd`) and non-vacuous verification for the
X.509 v3 certificate functions in `LeanQbe.T.Examples.BoringSsl.Asymmetric`, composing
`Proofs.Asymmetric` and `Proofs.AsymmetricDer` (`<= std3`, `0` ISA imports):
1. Certificate extraction (`bssl_x509_extract_ed25519_cert`), trusted-CA verification with
   signature-failure `out_pub32` zeroization (`bssl_x509_verify_ed25519_der`,
   `bssl_x509_verify_ed25519_ca_depth_der`, `bssl_x509_verify_ed25519_ca_der`), and
   issuer/subject DN matching (`bssl_x509_subject_matches_issuer`).
2. Concrete non-vacuous witnesses (`bssl_der_get_tlv_nonvacuous`,
   `asym_is_ed25519_alg_seq_nonvacuous`, `bssl_x509_verify_ed25519_der_sig_fail_nonvacuous`)
   and `#assert_std3` guards.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.AsymmetricX509

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Types
open LeanQbe.T.Examples.BoringSsl.Asymmetric
open LeanQbe.T.Examples.BoringSsl.Proofs.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Asymmetric
open LeanQbe.T.Examples.BoringSsl.Proofs.AsymmetricDer
open scoped LeanQbe.T.FC

public section

/-! ## 3. Certificate Extraction, Trusted-CA Verification, & Issuer/Subject Matching -/

/-- 24-byte `size_t meta[3]` heap predicate (`tbs_off` `+0`, `tbs_len` `+8`, `sig_off` `+16`). -/
@[expose] public def meta3Mem (p m0 m1 m2 : BitVec 64) : Mem 64 → Prop :=
  cell64 p m0 ⋆ cell64 (p + 8#64) m1 ⋆ cell64 (p + 16#64) m2

/-- Bounds invariant for an extracted X.509 Ed25519 certificate slice. -/
@[expose] public def ExtractedCertBounds (certLen : Nat) (ext : Spec.ExtractedEd25519Cert) : Prop :=
  ext.tbsOff + ext.tbsLen ≤ certLen ∧ ext.sigOff + 64 ≤ certLen ∧ ext.pub32.length = 32

/-- Pure `Spec.extractEd25519Cert` always satisfies `ExtractedCertBounds`. -/
public theorem extractEd25519Cert_bounds {certDer : List UInt8} {req : Bool}
    {ext : Spec.ExtractedEd25519Cert} (h : Spec.extractEd25519Cert certDer req = some ext) :
    ExtractedCertBounds certDer.length ext := by
  have hPub := Spec.extractEd25519Cert_pub_length h
  unfold Spec.extractEd25519Cert at h; dsimp only at h
  cases h1 : Spec.derGetTlv certDer 0x30 with
  | none => simp [h1] at h
  | some p1 =>
    rcases p1 with ⟨cSeq, cRem⟩; cases cRem with
    | cons _ _ => simp [h1] at h
    | nil =>
      simp only [h1] at h
      by_cases hGt : cSeq.length > certDer.length
      · simp [hGt] at h
      · simp only [hGt, ↓reduceIte] at h
        cases h2 : Spec.derGetTlv cSeq 0x30 with
        | none => simp [h2] at h
        | some p2 =>
          rcases p2 with ⟨tbs0, cSeq1⟩; simp only [h2] at h
          by_cases hLe : certDer.length - cSeq1.length ≤ certDer.length - cSeq.length
          · simp [hLe] at h
          · simp only [hLe, ↓reduceIte] at h
            cases h3 : Spec.derGetTlv cSeq1 0x30 with
            | none => simp [h3] at h
            | some p3 =>
              rcases p3 with ⟨sAlg, cSeq2⟩; simp only [h3] at h
              by_cases hAlg : (!Spec.isEd25519AlgSeq sAlg) = true
              · simp [hAlg] at h
              · simp only [hAlg, Bool.false_eq_true, ↓reduceIte] at h
                cases h4 : Spec.derGetTlv cSeq2 0x03 with
                | none => simp [h4] at h
                | some p4 =>
                  rcases p4 with ⟨sBits, sRem⟩; cases sRem with
                  | cons _ _ => simp [h4] at h
                  | nil =>
                    simp only [h4] at h
                    by_cases hSig : (sBits.length != 65 || sBits[0]? != some 0 ||
                        certDer.length < 64) = true
                    · simp [hSig] at h
                    · simp only [hSig, Bool.false_eq_true, ↓reduceIte] at h
                      simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or] at hSig
                      repeat (first | (split at h <;> try cases h))
                      dsimp only [ExtractedCertBounds]; refine ⟨by omega, by omega, hPub⟩

/-- Compositional spec for `asym_extract_ed25519_cert_impl(cert_der, cert_len, out_meta3,
out_pub32, cert_mode, depth_below)`. -/
@[expose] public def asymExtractEd25519CertImplSpec
    (extractFn : List UInt8 → BitVec 32 → BitVec 64 → Option Spec.ExtractedEd25519Cert) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  fun (certPtr, certLen, metaPtr, outPubPtr, certMode, depthBelow, ()) m Q _ =>
    ∃ (certDer : List UInt8) (R : Mem 64 → Prop),
      ((certPtr ≠ 0#64 ∧ metaPtr ≠ 0#64 ∧ outPubPtr ≠ 0#64) →
        certDer.length = certLen.toNat ∧
        (region metaPtr 24 ⋆ region outPubPtr 32 ⋆ R) m ∧
        (∀ mr, R mr → memHasBytes certPtr certDer mr)) ∧
      ((certPtr = 0#64 ∨ metaPtr = 0#64 ∨ outPubPtr = 0#64) → Q (0#32, ()) m) ∧
      (certPtr ≠ 0#64 → metaPtr ≠ 0#64 → outPubPtr ≠ 0#64 →
        match extractFn certDer certMode depthBelow with
        | none => ∀ m', (region metaPtr 24 ⋆ region outPubPtr 32 ⋆ R) m' → Q (0#32, ()) m'
        | some ext =>
          ExtractedCertBounds certDer.length ext →
          ∀ m', (meta3Mem metaPtr (BitVec.ofNat 64 ext.tbsOff) (BitVec.ofNat 64 ext.tbsLen)
                  (BitVec.ofNat 64 ext.sigOff) ⋆
                 bytes outPubPtr ext.pub32 ⋆ R) m' → Q (1#32, ()) m')

private theorem region_to_meta3Mem {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 24 ⋆ R) m) : ∃ m0 m1 m2 : BitVec 64, (meta3Mem p m0 m1 m2 ⋆ R) m := by
  rw [show (24 : Nat) = 16 + 8 from rfl, region_split (a := p) (by decide)] at hm
  obtain ⟨m0, m1, h1⟩ := region_to_cbsMem
    (by fperm hm : (region p 16 ⋆ (region (p + 16#64) 8 ⋆ R)) m)
  obtain ⟨m2, h2⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 8) h)
    (by fperm h1 : (region (p + 16#64) 8 ⋆ (cbsMem p m0 m1 ⋆ R)) m))
  have h2' : (cell64 (p + 16#64) m2 ⋆ (cbsMem p m0 m1 ⋆ R)) m := by
    simpa only [← cell64_eq_cell] using h2
  exact ⟨m0, m1, m2, by unfold meta3Mem cbsMem at *; fperm h2'⟩

private theorem meta3Mem_to_region {p m0 m1 m2 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (meta3Mem p m0 m1 m2 ⋆ R) m) : (region p 24 ⋆ R) m := by
  unfold meta3Mem at hm
  rw [show (24 : Nat) = 16 + 8 from rfl, region_split (a := p) (by decide)]
  have h1 := cbsMem_to_region (p := p) (d := m0) (l := m1)
    (by unfold cbsMem; fperm hm : (cbsMem p m0 m1 ⋆ (cell64 (p + 16#64) m2 ⋆ R)) m)
  have h2 := sep_mono (fun _ h => cell_to_region (b := 8) h)
    (by fperm h1 : (cell64 (p + 16#64) m2 ⋆ (region p 16 ⋆ R)) m)
  fperm h2

private theorem memHasBytes_of_R {p : BitVec 64} {bs : List UInt8} {A R : Mem 64 → Prop}
    {m : Mem 64} (hm : (A ⋆ R) m) (hR : ∀ mr, R mr → memHasBytes p bs mr) :
    memHasBytes p bs m := by
  have hm' : (R ⋆ A) m := by fperm hm
  obtain ⟨mr, ml, hu, hd, hmr, _⟩ := sep_iff.mp hm'
  exact memHasBytes_lift (sep_iff.mpr ⟨mr, ml, hu, hd, rfl, rfl⟩) (hR mr hmr)

private theorem ptr_add_ne_zero {base : BitVec 64} {len off : Nat}
    (hNe : base ≠ 0#64) (hNoWrap : base.toNat + len < 2 ^ 64) (hOff : off < len) :
    base + BitVec.ofNat 64 off ≠ 0#64 := by
  intro hz
  have hPos : 0 < base.toNat := Nat.pos_of_ne_zero fun h0 => hNe (BitVec.eq_of_toNat_eq h0)
  have h1 := congrArg BitVec.toNat hz
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)] at h1
  have h0 : (0#64 : BitVec 64).toNat = 0 := rfl; omega

private theorem bv_m0_8 : BitVec.signExtend 64 (0 : BitVec 32) * 8 = 0#64 := by decide
private theorem bv_m1_8 : BitVec.signExtend 64 (1 : BitVec 32) * 8 = 8#64 := by decide
private theorem bv_m2_8 : BitVec.signExtend 64 (2 : BitVec 32) * 8 = 16#64 := by decide

private theorem wp_store_zero64_off {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {mp off old : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hm : (cell64 (mp + off) old ⋆ R) m)
    (hk : ∀ m', (cell64 (mp + off) 0#64 ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var mp, Arg.imm off, ()) }
      fun q => .store (t := i64) (Arg.imm 0#64) (Arg.var q.fst) k) m := by
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
  obtain ⟨hs, hm'⟩ := store_cell64 0#64 hm; exact ⟨hs, hk _ hm'⟩

private theorem wp_store_zero64_idx {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {mp off : BitVec 64} {idx : BitVec 32} {old : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs} (hoff : BitVec.signExtend 64 idx * 8 = off)
    (hm : (cell64 (mp + off) old ⋆ R) m)
    (hk : ∀ m', (cell64 (mp + off) 0#64 ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm idx, ()) } fun a =>
      .let_ { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var a.fst, Arg.imm 8, ()) } fun b =>
      .let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var mp, Arg.var b.fst, ()) } fun c =>
      .store (t := i64) (Arg.imm 0#64) (Arg.var c.fst) k) m := by
  dsimp only [wp, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
  rw [hoff]; obtain ⟨hs, hm'⟩ := store_cell64 0#64 hm; exact ⟨hs, hk _ hm'⟩

private theorem wp_sa_meta3 {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {H : Mem 64 → Prop} {m : Mem 64}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m)
    (hbody : ∀ (p : BitVec 64) (m1 : Mem 64), (region p 24 ⋆ H) m1 →
      (∀ {m0 : Mem 64} {R0 : Mem 64 → Prop}, (0#64 : BitVec 64) ∈ m0 →
        (region p 24 ⋆ Eq m0 ⋆ R0) m1 → p ≠ 0#64) →
      ∀ (done : Cont ts),
        (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p 24) m_out →
          (∀ m', H' m' → wp Γ Q X (k res) m') → done res m_out) →
        wp Γ (fun r m_out => ∃ m', (Eq m' ⋆ region p 24) m_out ∧ Q r m')
          (fun g cs xs m_out => (X g cs xs ⋆ region p 24) m_out) (body p done) m1) :
    wp Γ Q X (.stackalloc 24 8 (fun mp done =>
      .store (t := i64) (Arg.imm 0#64) (Arg.var mp)
      (.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var mp, Arg.imm 8#64, ()) }
        fun q1 => .store (t := i64) (Arg.imm 0#64) (Arg.var q1.fst)
        (.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var mp, Arg.imm 16#64, ()) }
          fun q2 => .store (t := i64) (Arg.imm 0#64) (Arg.var q2.fst)
          (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun a0 =>
           .let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var a0.fst, Arg.imm 8, ()) } fun b0 =>
           .let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var mp, Arg.var b0.fst, ()) } fun c0 =>
           .store (t := i64) (Arg.imm 0#64) (Arg.var c0.fst)
           (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1#32, ()) } fun a1 =>
            .let_ { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var a1.fst, Arg.imm 8, ()) } fun b1 =>
            .let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var mp, Arg.var b1.fst, ()) } fun c1 =>
            .store (t := i64) (Arg.imm 0#64) (Arg.var c1.fst)
            (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 2#32, ()) } fun a2 =>
             .let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var a2.fst, Arg.imm 8, ()) } fun b2 =>
             .let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var mp, Arg.var b2.fst, ()) } fun c2 =>
             .store (t := i64) (Arg.imm 0#64) (Arg.var c2.fst) (body mp done))))))) k) m := by
  refine wp_sa_region hm ⟨by decide, ⟨2, rfl⟩, by decide⟩ fun mp m0 hm0 done hdone => ?_
  obtain ⟨v0, v1, v2, hmM⟩ := region_to_meta3Mem hm0
  unfold meta3Mem at hmM
  obtain ⟨s1, h1⟩ := store_cell64 0#64
    (by fperm hmM : (cell64 mp v0 ⋆ (cell64 (mp + 8#64) v1 ⋆ cell64 (mp + 16#64) v2 ⋆ H)) m0)
  refine ⟨s1, ?_⟩; dsimp only [Arg.val]
  refine wp_store_zero64_off (by fperm h1) fun _ h2 => ?_
  refine wp_store_zero64_off (by fperm h2) fun _ h3 => ?_
  refine wp_store_zero64_idx bv_m0_8 (by rw [BitVec.add_zero]; fperm h3) fun _ h4 => ?_
  rw [BitVec.add_zero] at h4
  refine wp_store_zero64_idx bv_m1_8 (by fperm h4) fun _ h5 => ?_
  refine wp_store_zero64_idx bv_m2_8 (by fperm h5) fun _ h6 => ?_
  have hReg := meta3Mem_to_region (m0 := 0#64) (m1 := 0#64) (m2 := 0#64)
    (by unfold meta3Mem; fperm h6)
  exact hbody mp _ hReg (fun h0 hsep => region_ne_null_of_mem0 h0 hsep (by decide)) done hdone

/-- `bssl_x509_extract_ed25519_cert` rejects null output pointers (`out_tbs_off`, `out_tbs_len`,
`out_sig_off`) or parse failures with `0#32`, and delegates to `asym_extract_ed25519_cert_impl`
with `cert_mode = 2`, unpacking `meta[0..2]` into `out_tbs_off`, `out_tbs_len`, `out_sig_off`
and writing the 32B subject public key into `out_pub32` (`Func.wpRoInd`). -/
public theorem bssl_x509_extract_ed25519_cert_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (extractFn : List UInt8 → BitVec 32 → BitVec 64 → Option Spec.ExtractedEd25519Cert)
    (hImpl : Γ.Has "asym_extract_ed25519_cert_impl" (asymExtractEd25519CertImplSpec extractFn))
    (certPtr certLen tbsOffPtr tbsLenPtr outPubPtr sigOffPtr : BitVec 64)
    (oldOff oldLen oldSig : BitVec 64) (certDer : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h0 : (0#64 : BitVec 64) ∈ m)
    (hMem : (tbsOffPtr ≠ 0#64 ∧ tbsLenPtr ≠ 0#64 ∧ sigOffPtr ≠ 0#64 ∧
      certPtr ≠ 0#64 ∧ outPubPtr ≠ 0#64) →
      certDer.length = certLen.toNat ∧
      (cell64 tbsOffPtr oldOff ⋆ cell64 tbsLenPtr oldLen ⋆ cell64 sigOffPtr oldSig ⋆
        region outPubPtr 32 ⋆ R) m ∧
      (∀ mr, R mr → memHasBytes certPtr certDer mr))
    (Q : Post [i32]) (X : XPost)
    (hQNull : (tbsOffPtr = 0#64 ∨ tbsLenPtr = 0#64 ∨ sigOffPtr = 0#64 ∨
      certPtr = 0#64 ∨ outPubPtr = 0#64) → Q (0#32, ()) m)
    (hQFail : (tbsOffPtr ≠ 0#64 ∧ tbsLenPtr ≠ 0#64 ∧ sigOffPtr ≠ 0#64 ∧
      certPtr ≠ 0#64 ∧ outPubPtr ≠ 0#64) →
      extractFn certDer 2#32 0#64 = none →
      ∀ m', (cell64 tbsOffPtr oldOff ⋆ cell64 tbsLenPtr oldLen ⋆ cell64 sigOffPtr oldSig ⋆
        region outPubPtr 32 ⋆ R) m' → Q (0#32, ()) m')
    (hQOk : (tbsOffPtr ≠ 0#64 ∧ tbsLenPtr ≠ 0#64 ∧ sigOffPtr ≠ 0#64 ∧
      certPtr ≠ 0#64 ∧ outPubPtr ≠ 0#64) →
      ∀ ext, extractFn certDer 2#32 0#64 = some ext →
      ∀ m', (cell64 tbsOffPtr (BitVec.ofNat 64 ext.tbsOff) ⋆
        cell64 tbsLenPtr (BitVec.ofNat 64 ext.tbsLen) ⋆
        cell64 sigOffPtr (BitVec.ofNat 64 ext.sigOff) ⋆
        bytes outPubPtr ext.pub32 ⋆ R) m' → Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_x509_extract_ed25519_cert_body
      (certPtr, certLen, tbsOffPtr, tbsLenPtr, outPubPtr, sigOffPtr, ()) m Q X := by
  refine wp_to_wpRoInd ?_; dsimp only [Func.wp, bssl_x509_extract_ed25519_cert_body]
  by_cases hOff0 : tbsOffPtr = 0#64
  · subst hOff0; exact wp_jnz_eq0_zero (hQNull (Or.inl rfl))
  refine wp_jnz_eq0_ne hOff0 ?_
  by_cases hLen0 : tbsLenPtr = 0#64
  · subst hLen0; exact wp_jnz_eq0_zero (hQNull (Or.inr (Or.inl rfl)))
  refine wp_jnz_eq0_ne hLen0 ?_
  by_cases hSig0 : sigOffPtr = 0#64
  · subst hSig0; exact wp_jnz_eq0_zero (hQNull (Or.inr (Or.inr (Or.inl rfl))))
  refine wp_jnz_eq0_ne hSig0 ?_
  have hm0 : Eq m m := rfl
  refine wp_sa_meta3 hm0 fun mp m1 hm1 hMpNz dMp hdMp => ?_
  have hMpNe : mp ≠ 0#64 := hMpNz h0 (by rw [sep_emp]; exact hm1)
  have hAddr0 : mp + BitVec.signExtend 64 (0 : BitVec 32) * 8 = mp := by
    rw [bv_m0_8, BitVec.add_zero]
  by_cases hIn : certPtr ≠ 0#64 ∧ outPubPtr ≠ 0#64
  · obtain ⟨hCertNe, hPubNe⟩ := hIn
    have hAll : tbsOffPtr ≠ 0#64 ∧ tbsLenPtr ≠ 0#64 ∧ sigOffPtr ≠ 0#64 ∧
        certPtr ≠ 0#64 ∧ outPubPtr ≠ 0#64 := ⟨hOff0, hLen0, hSig0, hCertNe, hPubNe⟩
    obtain ⟨hCertLen, hmSplit, hRBytes⟩ := hMem hAll
    let RCall : Mem 64 → Prop :=
      cell64 tbsOffPtr oldOff ⋆ cell64 tbsLenPtr oldLen ⋆ cell64 sigOffPtr oldSig ⋆ R
    have hm1' : (region mp 24 ⋆ region outPubPtr 32 ⋆ RCall) m1 := by
      have hs := sep_subst_eq_l (by fperm hm1 : (Eq m ⋆ region mp 24) m1) hmSplit
      dsimp only [RCall]; fperm hs
    let PostI : Post [i32] := fun r m' =>
      match extractFn certDer 2#32 0#64 with
      | none => r.1 = 0#32 ∧ (region mp 24 ⋆ region outPubPtr 32 ⋆ RCall) m'
      | some ext =>
        r.1 = 1#32 ∧
        (meta3Mem mp (BitVec.ofNat 64 ext.tbsOff) (BitVec.ofNat 64 ext.tbsLen)
          (BitVec.ofNat 64 ext.sigOff) ⋆ bytes outPubPtr ext.pub32 ⋆ RCall) m'
    refine wp_call_has hImpl PostI ?_ ?_
    · dsimp only [asymExtractEd25519CertImplSpec, vals, Arg.val, lift1, lift2, i32, i64]
      rw [hAddr0]
      refine ⟨certDer, RCall, ?_, ?_, ?_⟩
      · intro _; refine ⟨hCertLen, hm1', fun mr hmr =>
          memHasBytes_of_R (by dsimp only [RCall] at hmr; fperm hmr :
            ((cell64 tbsOffPtr oldOff ⋆ cell64 tbsLenPtr oldLen ⋆ cell64 sigOffPtr oldSig) ⋆ R) mr)
            hRBytes⟩
      · intro hN; rcases hN with h | h | h
        · exact absurd h hCertNe
        · exact absurd h hMpNe
        · exact absurd h hPubNe
      · intro _ _ _
        cases hExt : extractFn certDer 2#32 0#64 with
        | none => intro m' hm'; dsimp only [PostI]; rw [hExt]; exact ⟨rfl, hm'⟩
        | some ext =>
          intro _ m' hm'; dsimp only [PostI]; rw [hExt]; exact ⟨rfl, hm'⟩
    · rintro ⟨rc, ⟨⟩⟩ m' hPost
      dsimp only [PostI] at hPost
      cases hExt : extractFn certDer 2#32 0#64 with
      | none =>
        rw [hExt] at hPost; obtain ⟨rfl, hm'⟩ := hPost
        dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i32]
        refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
        exact hdMp (0#32, ()) m' (cell64 tbsOffPtr oldOff ⋆ cell64 tbsLenPtr oldLen ⋆
          cell64 sigOffPtr oldSig ⋆ region outPubPtr 32 ⋆ R)
          (by dsimp only [RCall] at hm'; fperm hm') (hQFail hAll hExt)
      | some ext =>
        rw [hExt] at hPost; obtain ⟨rfl, hm'⟩ := hPost
        dsimp only [wp, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
          CmpOp.evalBits, i32, i64]
        refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
        have hLd0 : loadVal m' i64 (mp + BitVec.signExtend 64 (0 : BitVec 32) * 8) =
            some (BitVec.ofNat 64 ext.tbsOff) := by
          rw [bv_m0_8, BitVec.add_zero]
          exact load_cell64_of_sep (by unfold meta3Mem at hm'; fperm hm')
        refine ⟨BitVec.ofNat 64 ext.tbsOff, hLd0, ?_⟩
        obtain ⟨hs1, hm1s⟩ := store_cell64 (BitVec.ofNat 64 ext.tbsOff)
          (by dsimp only [RCall] at hm'; fperm hm' :
            (cell64 tbsOffPtr oldOff ⋆ (cell64 tbsLenPtr oldLen ⋆ cell64 sigOffPtr oldSig ⋆
              meta3Mem mp (BitVec.ofNat 64 ext.tbsOff) (BitVec.ofNat 64 ext.tbsLen)
                (BitVec.ofNat 64 ext.sigOff) ⋆ bytes outPubPtr ext.pub32 ⋆ R)) m')
        refine ⟨hs1, ?_⟩
        let m1s := storeMem m' i64 tbsOffPtr (BitVec.ofNat 64 ext.tbsOff)
        have hLd1 : loadVal m1s i64 (mp + BitVec.signExtend 64 (1 : BitVec 32) * 8) =
            some (BitVec.ofNat 64 ext.tbsLen) := by
          rw [bv_m1_8]
          exact load_cell64_of_sep (by unfold meta3Mem at hm1s; fperm hm1s)
        refine ⟨BitVec.ofNat 64 ext.tbsLen, hLd1, ?_⟩
        obtain ⟨hs2, hm2s⟩ := store_cell64 (BitVec.ofNat 64 ext.tbsLen)
          (by fperm hm1s :
            (cell64 tbsLenPtr oldLen ⋆ (cell64 tbsOffPtr (BitVec.ofNat 64 ext.tbsOff) ⋆
              cell64 sigOffPtr oldSig ⋆
              meta3Mem mp (BitVec.ofNat 64 ext.tbsOff) (BitVec.ofNat 64 ext.tbsLen)
                (BitVec.ofNat 64 ext.sigOff) ⋆ bytes outPubPtr ext.pub32 ⋆ R)) m1s)
        refine ⟨hs2, ?_⟩
        let m2s := storeMem m1s i64 tbsLenPtr (BitVec.ofNat 64 ext.tbsLen)
        have hLd2 : loadVal m2s i64 (mp + BitVec.signExtend 64 (2 : BitVec 32) * 8) =
            some (BitVec.ofNat 64 ext.sigOff) := by
          rw [bv_m2_8]
          exact load_cell64_of_sep (by unfold meta3Mem at hm2s; fperm hm2s)
        refine ⟨BitVec.ofNat 64 ext.sigOff, hLd2, ?_⟩
        obtain ⟨hs3, hm3s⟩ := store_cell64 (BitVec.ofNat 64 ext.sigOff)
          (by fperm hm2s :
            (cell64 sigOffPtr oldSig ⋆ (cell64 tbsOffPtr (BitVec.ofNat 64 ext.tbsOff) ⋆
              cell64 tbsLenPtr (BitVec.ofNat 64 ext.tbsLen) ⋆
              meta3Mem mp (BitVec.ofNat 64 ext.tbsOff) (BitVec.ofNat 64 ext.tbsLen)
                (BitVec.ofNat 64 ext.sigOff) ⋆ bytes outPubPtr ext.pub32 ⋆ R)) m2s)
        refine ⟨hs3, ?_⟩
        have hmReg := meta3Mem_to_region (by fperm hm3s)
        exact hdMp (1#32, ()) _ (cell64 tbsOffPtr (BitVec.ofNat 64 ext.tbsOff) ⋆
          cell64 tbsLenPtr (BitVec.ofNat 64 ext.tbsLen) ⋆
          cell64 sigOffPtr (BitVec.ofNat 64 ext.sigOff) ⋆
          bytes outPubPtr ext.pub32 ⋆ R) (by fperm hmReg) (hQOk hAll ext hExt)
  · -- Null `certPtr` or `outPubPtr`: `asym_extract_ed25519_cert_impl` returns `0#32` untouched
    refine wp_call_has hImpl (fun r m' => r.1 = 0#32 ∧ m' = m1) ?_ ?_
    · dsimp only [asymExtractEd25519CertImplSpec, vals, Arg.val, lift1, lift2, i32, i64]
      rw [hAddr0]
      have hNullIn : certPtr = 0#64 ∨ mp = 0#64 ∨ outPubPtr = 0#64 := by
        by_cases hc : certPtr = 0#64
        · exact Or.inl hc
        · exact Or.inr (Or.inr (Classical.not_not.mp fun ho => hIn ⟨hc, ho⟩))
      refine ⟨certDer, emp, fun h => absurd ⟨h.1, h.2.2⟩ hIn, fun _ => ⟨rfl, rfl⟩,
        fun hc _ ho => absurd ⟨hc, ho⟩ hIn⟩
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr; subst m'
      refine wp_jnz_ne0_0 ?_
      refine hdMp (0#32, ()) m1 (Eq m) (by fperm hm1) fun _ heq => ?_
      subst heq
      by_cases hc : certPtr = 0#64
      · exact hQNull (Or.inr (Or.inr (Or.inr (Or.inl hc))))
      · exact hQNull (Or.inr (Or.inr (Or.inr (Or.inr
          (Classical.not_not.mp fun ho => hIn ⟨hc, ho⟩)))))

/-- Shared core proof for `bssl_x509_verify_ed25519_der` (`mode = 0, depth = 0`) and
`bssl_x509_verify_ed25519_ca_depth_der` (`mode = 1, depth = depthBelow`): proves fail-closed
null-CA / parse failure -> `0#32`, valid signature -> `1#32` with extracted subject pubkey in
`out_pub32`, and invalid signature -> `0#32` with `out_pub32` zeroized via `bssl_memzero_u8`. -/
private theorem wp_x509_verify_core {Γ : Env}
    (extractFn : List UInt8 → BitVec 32 → BitVec 64 → Option Spec.ExtractedEd25519Cert)
    (hImpl : Γ.Has "asym_extract_ed25519_cert_impl" (asymExtractEd25519CertImplSpec extractFn))
    (hVer : Γ.Has "bssl_ed25519_verify" ed25519VerifySpec)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (certPtr certLen caPtr outPubPtr : BitVec 64) (modeArg : Arg Val i32) (depthArg : Arg Val i64)
    (certDer caPkBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (h0 : (0#64 : BitVec 64) ∈ m)
    (hMem : (caPtr ≠ 0#64 ∧ outPubPtr ≠ 0#64 ∧ certPtr ≠ 0#64) →
      certDer.length = certLen.toNat ∧ certPtr.toNat + certDer.length < 2 ^ 64 ∧
      caPkBs.length = 32 ∧ (region outPubPtr 32 ⋆ R) m ∧
      (∀ mr, R mr → memHasBytes certPtr certDer mr ∧ memHasBytes caPtr caPkBs mr))
    (Q : Post [i32]) (X : XPost)
    (hQNull : (caPtr = 0#64 ∨ outPubPtr = 0#64 ∨ certPtr = 0#64) → Q (0#32, ()) m)
    (hQParseFail : (caPtr ≠ 0#64 ∧ outPubPtr ≠ 0#64 ∧ certPtr ≠ 0#64) →
      extractFn certDer modeArg.val depthArg.val = none →
      ∀ m', (region outPubPtr 32 ⋆ R) m' → Q (0#32, ()) m')
    (hQVerOk : (caPtr ≠ 0#64 ∧ outPubPtr ≠ 0#64 ∧ certPtr ≠ 0#64) →
      ∀ ext, extractFn certDer modeArg.val depthArg.val = some ext →
        ed25519VerifyCheck caPkBs ((certDer.drop ext.tbsOff).take ext.tbsLen)
          ((certDer.drop ext.sigOff).take 64) = true →
        ∀ m', (bytes outPubPtr ext.pub32 ⋆ R) m' → Q (1#32, ()) m')
    (hQVerFail : (caPtr ≠ 0#64 ∧ outPubPtr ≠ 0#64 ∧ certPtr ≠ 0#64) →
      ∀ ext, extractFn certDer modeArg.val depthArg.val = some ext →
        ed25519VerifyCheck caPkBs ((certDer.drop ext.tbsOff).take ext.tbsLen)
          ((certDer.drop ext.sigOff).take 64) = false →
        ∀ m', (bytes outPubPtr (List.replicate 32 0) ⋆ R) m' → Q (0#32, ()) m') :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
               args := (Arg.var caPtr, Arg.imm 0#64, ()) } fun p1 =>
       .jnz (Arg.var p1.fst) (.ret (Arg.imm 0#32, ()))
       (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var outPubPtr, Arg.imm 0#64, ()) } fun p2 =>
        .jnz (Arg.var p2.fst) (.ret (Arg.imm 0#32, ()))
        (.stackalloc 24 8 (ts := [i32]) (fun mp done =>
          .store (t := i64) (Arg.imm 0#64) (Arg.var mp)
          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var mp, Arg.imm 8#64, ()) }
            fun q1 => .store (t := i64) (Arg.imm 0#64) (Arg.var q1.fst)
            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var mp, Arg.imm 16#64, ()) }
              fun q2 => .store (t := i64) (Arg.imm 0#64) (Arg.var q2.fst)
              (.let_ { sig := [i32], code := OpCode.sext 32 64,
                       args := (Arg.imm 0, ()) } fun a0 =>
               .let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var a0.fst, Arg.imm 8, ()) } fun b0 =>
               .let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var mp, Arg.var b0.fst, ()) } fun c0 =>
               .store (t := i64) (Arg.imm 0#64) (Arg.var c0.fst)
               (.let_ { sig := [i32], code := OpCode.sext 32 64,
                        args := (Arg.imm 1, ()) } fun a1 =>
                .let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var a1.fst, Arg.imm 8, ()) } fun b1 =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var mp, Arg.var b1.fst, ()) } fun c1 =>
                .store (t := i64) (Arg.imm 0#64) (Arg.var c1.fst)
                (.let_ { sig := [i32], code := OpCode.sext 32 64,
                         args := (Arg.imm 2, ()) } fun a2 =>
                 .let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var a2.fst, Arg.imm 8, ()) } fun b2 =>
                 .let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var mp, Arg.var b2.fst, ()) } fun c2 =>
                 .store (t := i64) (Arg.imm 0#64) (Arg.var c2.fst)
                 (.let_ { sig := [i32], code := OpCode.sext 32 64,
                          args := (Arg.imm 0, ()) } fun d0 =>
                  .let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var d0.fst, Arg.imm 8, ()) } fun d1 =>
                  .let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var mp, Arg.var d1.fst, ()) } fun d2 =>
                  .call (as := [i64, i64, i64, i64, i32, i64]) (bs := [i32])
                    "asym_extract_ed25519_cert_impl"
                    (Arg.var certPtr, Arg.var certLen, Arg.var d2.fst, Arg.var outPubPtr,
                     modeArg, depthArg, ()) fun rImpl =>
                  .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                          args := (Arg.var rImpl.fst, Arg.imm 0#32, ()) } fun cImpl =>
                  .jnz (Arg.var cImpl.fst)
                    (.let_ { sig := [i32], code := OpCode.sext 32 64,
                             args := (Arg.imm 0, ()) } fun e0 =>
                     .let_ { sig := [i64, i64], code := OpCode.mul i64,
                             args := (Arg.var e0.fst, Arg.imm 8, ()) } fun e1 =>
                     .let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var mp, Arg.var e1.fst, ()) } fun e2 =>
                     .load i64 (Arg.var e2.fst) fun vOff =>
                     .let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var certPtr, Arg.var vOff, ()) } fun tbsPtr =>
                     .let_ { sig := [i32], code := OpCode.sext 32 64,
                             args := (Arg.imm 1, ()) } fun f0 =>
                     .let_ { sig := [i64, i64], code := OpCode.mul i64,
                             args := (Arg.var f0.fst, Arg.imm 8, ()) } fun f1 =>
                     .let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var mp, Arg.var f1.fst, ()) } fun f2 =>
                     .load i64 (Arg.var f2.fst) fun vLen =>
                     .let_ { sig := [i32], code := OpCode.sext 32 64,
                             args := (Arg.imm 2, ()) } fun g0 =>
                     .let_ { sig := [i64, i64], code := OpCode.mul i64,
                             args := (Arg.var g0.fst, Arg.imm 8, ()) } fun g1 =>
                     .let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var mp, Arg.var g1.fst, ()) } fun g2 =>
                     .load i64 (Arg.var g2.fst) fun vSig =>
                     .let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var certPtr, Arg.var vSig, ()) } fun sigPtr =>
                     .call (as := [i64, i64, i64, i64]) (bs := [i32]) "bssl_ed25519_verify"
                       (Arg.var caPtr, Arg.var tbsPtr.fst, Arg.var vLen, Arg.var sigPtr.fst, ())
                       fun rVer =>
                     .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                             args := (Arg.var rVer.fst, Arg.imm 0#32, ()) } fun cVer =>
                     .jnz (Arg.var cVer.fst)
                       (.jump done (Arg.imm 1#32, ()))
                       (.call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
                          (Arg.var outPubPtr, Arg.imm 32#64, ()) fun _ =>
                        .jump done (Arg.imm 0#32, ())))
                    (.jump done (Arg.imm 0#32, ())))))))))
          fun r => .ret (Arg.var r.fst, ())))) m := by
  by_cases hCa0 : caPtr = 0#64
  · subst hCa0; exact wp_jnz_eq0_zero (hQNull (Or.inl rfl))
  refine wp_jnz_eq0_ne hCa0 ?_
  by_cases hPub0 : outPubPtr = 0#64
  · subst hPub0; exact wp_jnz_eq0_zero (hQNull (Or.inr (Or.inl rfl)))
  refine wp_jnz_eq0_ne hPub0 ?_
  have hm0 : Eq m m := rfl
  refine wp_sa_meta3 hm0 fun mp m1 hm1 hMpNz dMp hdMp => ?_
  have hMpNe : mp ≠ 0#64 := hMpNz h0 (by rw [sep_emp]; exact hm1)
  have hAddr0 : mp + BitVec.signExtend 64 (0 : BitVec 32) * 8 = mp := by
    rw [bv_m0_8, BitVec.add_zero]
  by_cases hCert0 : certPtr = 0#64
  · subst hCert0
    refine wp_call_has hImpl (fun r m' => r.1 = 0#32 ∧ m' = m1) ?_ ?_
    · dsimp only [asymExtractEd25519CertImplSpec, vals, Arg.val, lift1, lift2, i32, i64]
      rw [hAddr0]
      exact ⟨certDer, emp, fun h => absurd rfl h.1, fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr; subst m'
      refine wp_jnz_ne0_0 ?_
      exact hdMp (0#32, ()) m1 (Eq m) (by fperm hm1) fun _ heq => heq ▸ hQNull (Or.inr (Or.inr rfl))
  have hAll : caPtr ≠ 0#64 ∧ outPubPtr ≠ 0#64 ∧ certPtr ≠ 0#64 := ⟨hCa0, hPub0, hCert0⟩
  obtain ⟨hCertLen, hNoWrap, hCaLen, hmOut, hRBytes⟩ := hMem hAll
  have hm1' : (region mp 24 ⋆ region outPubPtr 32 ⋆ R) m1 := by
    have hs := sep_subst_eq_l (by fperm hm1 : (Eq m ⋆ region mp 24) m1) hmOut; fperm hs
  let PostI : Post [i32] := fun r m' =>
    match extractFn certDer modeArg.val depthArg.val with
    | none => r.1 = 0#32 ∧ (region mp 24 ⋆ region outPubPtr 32 ⋆ R) m'
    | some ext =>
      r.1 = 1#32 ∧ ExtractedCertBounds certDer.length ext ∧
      (meta3Mem mp (BitVec.ofNat 64 ext.tbsOff) (BitVec.ofNat 64 ext.tbsLen)
        (BitVec.ofNat 64 ext.sigOff) ⋆ bytes outPubPtr ext.pub32 ⋆ R) m'
  refine wp_call_has hImpl PostI ?_ ?_
  · dsimp only [asymExtractEd25519CertImplSpec, vals, Arg.val, lift1, lift2, i32, i64]
    rw [hAddr0]
    refine ⟨certDer, R, fun _ => ⟨hCertLen, hm1', fun mr hmr => (hRBytes mr hmr).1⟩,
      fun hN => by rcases hN with h | h | h
                   · exact absurd h hCert0
                   · exact absurd h hMpNe
                   · exact absurd h hPub0,
      fun _ _ _ => ?_⟩
    change match extractFn certDer modeArg.val depthArg.val with
      | none => _ | some _ => _
    cases hExt : extractFn certDer modeArg.val depthArg.val with
    | none => intro m' hm'; dsimp only [PostI]; rw [hExt]; exact ⟨rfl, hm'⟩
    | some ext => intro hB m' hm'; dsimp only [PostI]; rw [hExt]; exact ⟨rfl, hB, hm'⟩
  · rintro ⟨rc, ⟨⟩⟩ m' hPost
    dsimp only [PostI] at hPost
    cases hExt : extractFn certDer modeArg.val depthArg.val with
    | none =>
      rw [hExt] at hPost; obtain ⟨rfl, hm'⟩ := hPost
      dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i32]
      exact ⟨fun ht => absurd ht (by decide), fun _ =>
        hdMp (0#32, ()) m' (region outPubPtr 32 ⋆ R) (by fperm hm') (hQParseFail hAll hExt)⟩
    | some ext =>
      rw [hExt] at hPost; obtain ⟨rfl, ⟨hTbsB, hSigB, hPubL⟩, hm'⟩ := hPost
      refine wp_jnz_ne0_1 ?_
      have hLd0 : loadVal m' i64 (mp + BitVec.signExtend 64 (0 : BitVec 32) * 8) =
          some (BitVec.ofNat 64 ext.tbsOff) := by
        rw [bv_m0_8, BitVec.add_zero]
        exact load_cell64_of_sep (by unfold meta3Mem at hm'; fperm hm')
      have hLd1 : loadVal m' i64 (mp + BitVec.signExtend 64 (1 : BitVec 32) * 8) =
          some (BitVec.ofNat 64 ext.tbsLen) := by
        rw [bv_m1_8]; exact load_cell64_of_sep (by unfold meta3Mem at hm'; fperm hm')
      have hLd2 : loadVal m' i64 (mp + BitVec.signExtend 64 (2 : BitVec 32) * 8) =
          some (BitVec.ofNat 64 ext.sigOff) := by
        rw [bv_m2_8]; exact load_cell64_of_sep (by unfold meta3Mem at hm'; fperm hm')
      refine ⟨BitVec.ofNat 64 ext.tbsOff, hLd0, BitVec.ofNat 64 ext.tbsLen, hLd1,
        BitVec.ofNat 64 ext.sigOff, hLd2, ?_⟩
      let tbsBs := (certDer.drop ext.tbsOff).take ext.tbsLen
      let sigBs := (certDer.drop ext.sigOff).take 64
      have hTbsL : tbsBs.length = ext.tbsLen := by
        dsimp only [tbsBs]; rw [List.length_take, List.length_drop]; omega
      have hSigL : sigBs.length = 64 := by
        dsimp only [sigBs]; rw [List.length_take, List.length_drop]; omega
      have hCertFit : certDer.length ≤ 2 ^ 64 := by omega
      have hCertM : memHasBytes certPtr certDer m' :=
        memHasBytes_of_R (by fperm hm' : ((meta3Mem mp _ _ _ ⋆ bytes outPubPtr ext.pub32) ⋆ R) m')
          fun mr hmr => (hRBytes mr hmr).1
      have hCaM : memHasBytes caPtr caPkBs m' :=
        memHasBytes_of_R (by fperm hm' : ((meta3Mem mp _ _ _ ⋆ bytes outPubPtr ext.pub32) ⋆ R) m')
          fun mr hmr => (hRBytes mr hmr).2
      have hTbsM : memHasBytes (certPtr + BitVec.ofNat 64 ext.tbsOff) tbsBs m' :=
        memHasBytes_slice hCertM hTbsB hCertFit
      have hSigM : memHasBytes (certPtr + BitVec.ofNat 64 ext.sigOff) sigBs m' :=
        memHasBytes_slice hCertM hSigB hCertFit
      have hSigPtrNe : certPtr + BitVec.ofNat 64 ext.sigOff ≠ 0#64 :=
        ptr_add_ne_zero hCert0 hNoWrap (by omega)
      have hTbsPtrOk : BitVec.ofNat 64 ext.tbsLen = 0#64 ∨
          certPtr + BitVec.ofNat 64 ext.tbsOff ≠ 0#64 := by
        by_cases h0L : ext.tbsLen = 0
        · exact Or.inl (by simp [h0L])
        · exact Or.inr (ptr_add_ne_zero hCert0 hNoWrap (by omega))
      have hVerGuard : caPtr ≠ 0#64 ∧ certPtr + BitVec.ofNat 64 ext.sigOff ≠ 0#64 ∧
          (BitVec.ofNat 64 ext.tbsLen = 0#64 ∨ certPtr + BitVec.ofNat 64 ext.tbsOff ≠ 0#64) :=
        ⟨hCa0, hSigPtrNe, hTbsPtrOk⟩
      let verOk := ed25519VerifyCheck caPkBs tbsBs sigBs
      refine wp_call_has hVer (fun r mv => mv = m' ∧
          r.1 = if verOk = true then 1#32 else 0#32) ?_ ?_
      · dsimp only [Proofs.Asymmetric.ed25519VerifySpec, vals, Arg.val]
        refine ⟨caPkBs, tbsBs, sigBs, fun _ => ⟨hCaLen, hSigL, ?_, hCaM, hSigM, fun _ => hTbsM⟩,
          rfl, ?_⟩
        · rw [hTbsL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        · by_cases hv : verOk = true
          · rw [ite_eq_left ⟨hCa0, hSigPtrNe, hTbsPtrOk, hv⟩, ite_eq_left hv]
          · rw [ite_eq_right (fun h => hv h.2.2.2), ite_eq_right hv]
      · rintro ⟨rv, ⟨⟩⟩ mv ⟨hmv, hrv⟩; subst mv; subst hrv
        have hmReg := meta3Mem_to_region (by fperm hm')
        cases hv : verOk with
        | true =>
          simp only [↓reduceIte]
          refine wp_jnz_ne0_1 ?_
          exact hdMp (1#32, ()) m' (bytes outPubPtr ext.pub32 ⋆ R) (by fperm hmReg)
            (hQVerOk hAll ext hExt hv)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine wp_jnz_ne0_0 ?_
          have hmPubReg := bytes_to_region_sep hPubL (by fperm hmReg :
            (bytes outPubPtr ext.pub32 ⋆ (region mp 24 ⋆ R)) m')
          refine wp_call_has hZero (fun () mZ =>
              (bytes outPubPtr (List.replicate 32 0) ⋆ (region mp 24 ⋆ R)) mZ)
            (by dsimp only [bsslMemzeroSpec, vals, Arg.val]
                exact ⟨region mp 24 ⋆ R, by decide, hmPubReg, fun _ h => h⟩)
            fun () mZ hmZ => hdMp (0#32, ()) mZ (bytes outPubPtr (List.replicate 32 0) ⋆ R)
              (by fperm hmZ) (hQVerFail hAll ext hExt hv)

/-- `bssl_x509_verify_ed25519_der` fails closed (`0#32`) on null `trusted_ca_pk32` / `out_pub32`
or `cert_der` or parse failure; on parse success verifies the Ed25519 signature under
`trusted_ca_pk32`, returning `1#32` with extracted subject pubkey in `out_pub32` if valid, or
zeroing `out_pub32` (`replicate 32 0`) via `bssl_memzero_u8` and returning `0#32` if invalid
(`Func.wpRoInd`). -/
public theorem bssl_x509_verify_ed25519_der_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (extractFn : List UInt8 → BitVec 32 → BitVec 64 → Option Spec.ExtractedEd25519Cert)
    (hImpl : Γ.Has "asym_extract_ed25519_cert_impl" (asymExtractEd25519CertImplSpec extractFn))
    (hVer : Γ.Has "bssl_ed25519_verify" ed25519VerifySpec)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (certPtr certLen caPtr outPubPtr : BitVec 64)
    (certDer caPkBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (h0 : (0#64 : BitVec 64) ∈ m)
    (hMem : (caPtr ≠ 0#64 ∧ outPubPtr ≠ 0#64 ∧ certPtr ≠ 0#64) →
      certDer.length = certLen.toNat ∧ certPtr.toNat + certDer.length < 2 ^ 64 ∧
      caPkBs.length = 32 ∧ (region outPubPtr 32 ⋆ R) m ∧
      (∀ mr, R mr → memHasBytes certPtr certDer mr ∧ memHasBytes caPtr caPkBs mr))
    (Q : Post [i32]) (X : XPost)
    (hQNull : (caPtr = 0#64 ∨ outPubPtr = 0#64 ∨ certPtr = 0#64) → Q (0#32, ()) m)
    (hQParseFail : (caPtr ≠ 0#64 ∧ outPubPtr ≠ 0#64 ∧ certPtr ≠ 0#64) →
      extractFn certDer 0#32 0#64 = none → ∀ m', (region outPubPtr 32 ⋆ R) m' → Q (0#32, ()) m')
    (hQVerOk : (caPtr ≠ 0#64 ∧ outPubPtr ≠ 0#64 ∧ certPtr ≠ 0#64) →
      ∀ ext, extractFn certDer 0#32 0#64 = some ext →
        ed25519VerifyCheck caPkBs ((certDer.drop ext.tbsOff).take ext.tbsLen)
          ((certDer.drop ext.sigOff).take 64) = true →
        ∀ m', (bytes outPubPtr ext.pub32 ⋆ R) m' → Q (1#32, ()) m')
    (hQVerFail : (caPtr ≠ 0#64 ∧ outPubPtr ≠ 0#64 ∧ certPtr ≠ 0#64) →
      ∀ ext, extractFn certDer 0#32 0#64 = some ext →
        ed25519VerifyCheck caPkBs ((certDer.drop ext.tbsOff).take ext.tbsLen)
          ((certDer.drop ext.sigOff).take 64) = false →
        ∀ m', (bytes outPubPtr (List.replicate 32 0) ⋆ R) m' → Q (0#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_x509_verify_ed25519_der_body
      (certPtr, certLen, caPtr, outPubPtr, ()) m Q X :=
  wp_to_wpRoInd (wp_x509_verify_core extractFn hImpl hVer hZero certPtr certLen caPtr outPubPtr
    (Arg.imm 0#32) (Arg.imm 0#64) certDer caPkBs R m h0 hMem Q X hQNull hQParseFail hQVerOk
    hQVerFail)

/-- `bssl_x509_verify_ed25519_ca_depth_der` enforces CA mode (`cert_mode = 1`, `depth_below`),
fails closed (`0#32`) on null pointers or parse failure, returns `1#32` with extracted CA pubkey on
valid Ed25519 signature, or zeroizes `out_pub32` (`replicate 32 0`) and returns `0#32` on invalid
signature (`Func.wpRoInd`). -/
public theorem bssl_x509_verify_ed25519_ca_depth_der_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (extractFn : List UInt8 → BitVec 32 → BitVec 64 → Option Spec.ExtractedEd25519Cert)
    (hImpl : Γ.Has "asym_extract_ed25519_cert_impl" (asymExtractEd25519CertImplSpec extractFn))
    (hVer : Γ.Has "bssl_ed25519_verify" ed25519VerifySpec)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (certPtr certLen caPtr outPubPtr depthBelow : BitVec 64)
    (certDer caPkBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (h0 : (0#64 : BitVec 64) ∈ m)
    (hMem : (caPtr ≠ 0#64 ∧ outPubPtr ≠ 0#64 ∧ certPtr ≠ 0#64) →
      certDer.length = certLen.toNat ∧ certPtr.toNat + certDer.length < 2 ^ 64 ∧
      caPkBs.length = 32 ∧ (region outPubPtr 32 ⋆ R) m ∧
      (∀ mr, R mr → memHasBytes certPtr certDer mr ∧ memHasBytes caPtr caPkBs mr))
    (Q : Post [i32]) (X : XPost)
    (hQNull : (caPtr = 0#64 ∨ outPubPtr = 0#64 ∨ certPtr = 0#64) → Q (0#32, ()) m)
    (hQParseFail : (caPtr ≠ 0#64 ∧ outPubPtr ≠ 0#64 ∧ certPtr ≠ 0#64) →
      extractFn certDer 1#32 depthBelow = none →
      ∀ m', (region outPubPtr 32 ⋆ R) m' → Q (0#32, ()) m')
    (hQVerOk : (caPtr ≠ 0#64 ∧ outPubPtr ≠ 0#64 ∧ certPtr ≠ 0#64) →
      ∀ ext, extractFn certDer 1#32 depthBelow = some ext →
        ed25519VerifyCheck caPkBs ((certDer.drop ext.tbsOff).take ext.tbsLen)
          ((certDer.drop ext.sigOff).take 64) = true →
        ∀ m', (bytes outPubPtr ext.pub32 ⋆ R) m' → Q (1#32, ()) m')
    (hQVerFail : (caPtr ≠ 0#64 ∧ outPubPtr ≠ 0#64 ∧ certPtr ≠ 0#64) →
      ∀ ext, extractFn certDer 1#32 depthBelow = some ext →
        ed25519VerifyCheck caPkBs ((certDer.drop ext.tbsOff).take ext.tbsLen)
          ((certDer.drop ext.sigOff).take 64) = false →
        ∀ m', (bytes outPubPtr (List.replicate 32 0) ⋆ R) m' → Q (0#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_x509_verify_ed25519_ca_depth_der_body
      (certPtr, certLen, caPtr, outPubPtr, depthBelow, ()) m Q X :=
  wp_to_wpRoInd (wp_x509_verify_core extractFn hImpl hVer hZero certPtr certLen caPtr outPubPtr
    (Arg.imm 1#32) (Arg.var depthBelow) certDer caPkBs R m h0 hMem Q X hQNull hQParseFail hQVerOk
    hQVerFail)

/-- Compositional spec for `bssl_x509_verify_ed25519_ca_depth_der`. -/
@[expose] public def bsslX509VerifyCaDepthDerSpec
    (extractFn : List UInt8 → BitVec 32 → BitVec 64 → Option Spec.ExtractedEd25519Cert) :
    Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (certPtr, certLen, caPtr, outPubPtr, depthBelow, ()) m Q _ =>
    ∃ (certDer caPkBs : List UInt8) (R : Mem 64 → Prop),
      (0#64 : BitVec 64) ∈ m ∧
      ((caPtr ≠ 0#64 ∧ outPubPtr ≠ 0#64 ∧ certPtr ≠ 0#64) →
        certDer.length = certLen.toNat ∧ certPtr.toNat + certDer.length < 2 ^ 64 ∧
        caPkBs.length = 32 ∧ (region outPubPtr 32 ⋆ R) m ∧
        (∀ mr, R mr → memHasBytes certPtr certDer mr ∧ memHasBytes caPtr caPkBs mr)) ∧
      ((caPtr = 0#64 ∨ outPubPtr = 0#64 ∨ certPtr = 0#64) → Q (0#32, ()) m) ∧
      ((caPtr ≠ 0#64 ∧ outPubPtr ≠ 0#64 ∧ certPtr ≠ 0#64) →
        extractFn certDer 1#32 depthBelow = none →
        ∀ m', (region outPubPtr 32 ⋆ R) m' → Q (0#32, ()) m') ∧
      ((caPtr ≠ 0#64 ∧ outPubPtr ≠ 0#64 ∧ certPtr ≠ 0#64) →
        ∀ ext, extractFn certDer 1#32 depthBelow = some ext →
          ed25519VerifyCheck caPkBs ((certDer.drop ext.tbsOff).take ext.tbsLen)
            ((certDer.drop ext.sigOff).take 64) = true →
          ∀ m', (bytes outPubPtr ext.pub32 ⋆ R) m' → Q (1#32, ()) m') ∧
      ((caPtr ≠ 0#64 ∧ outPubPtr ≠ 0#64 ∧ certPtr ≠ 0#64) →
        ∀ ext, extractFn certDer 1#32 depthBelow = some ext →
          ed25519VerifyCheck caPkBs ((certDer.drop ext.tbsOff).take ext.tbsLen)
            ((certDer.drop ext.sigOff).take 64) = false →
          ∀ m', (bytes outPubPtr (List.replicate 32 0) ⋆ R) m' → Q (0#32, ()) m')

/-- `bssl_x509_verify_ed25519_ca_der` delegates directly to
`bssl_x509_verify_ed25519_ca_depth_der(..., 0ULL)`, preserving null-CA fail-closedness,
Ed25519 verification, and signature-failure `out_pub32` zeroization (`Func.wpRoInd`). -/
public theorem bssl_x509_verify_ed25519_ca_der_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (extractFn : List UInt8 → BitVec 32 → BitVec 64 → Option Spec.ExtractedEd25519Cert)
    (hDepth : Γ.Has "bssl_x509_verify_ed25519_ca_depth_der"
      (bsslX509VerifyCaDepthDerSpec extractFn))
    (certPtr certLen caPtr outPubPtr : BitVec 64)
    (certDer caPkBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (h0 : (0#64 : BitVec 64) ∈ m)
    (hMem : (caPtr ≠ 0#64 ∧ outPubPtr ≠ 0#64 ∧ certPtr ≠ 0#64) →
      certDer.length = certLen.toNat ∧ certPtr.toNat + certDer.length < 2 ^ 64 ∧
      caPkBs.length = 32 ∧ (region outPubPtr 32 ⋆ R) m ∧
      (∀ mr, R mr → memHasBytes certPtr certDer mr ∧ memHasBytes caPtr caPkBs mr))
    (Q : Post [i32]) (X : XPost)
    (hQNull : (caPtr = 0#64 ∨ outPubPtr = 0#64 ∨ certPtr = 0#64) → Q (0#32, ()) m)
    (hQParseFail : (caPtr ≠ 0#64 ∧ outPubPtr ≠ 0#64 ∧ certPtr ≠ 0#64) →
      extractFn certDer 1#32 0#64 = none → ∀ m', (region outPubPtr 32 ⋆ R) m' → Q (0#32, ()) m')
    (hQVerOk : (caPtr ≠ 0#64 ∧ outPubPtr ≠ 0#64 ∧ certPtr ≠ 0#64) →
      ∀ ext, extractFn certDer 1#32 0#64 = some ext →
        ed25519VerifyCheck caPkBs ((certDer.drop ext.tbsOff).take ext.tbsLen)
          ((certDer.drop ext.sigOff).take 64) = true →
        ∀ m', (bytes outPubPtr ext.pub32 ⋆ R) m' → Q (1#32, ()) m')
    (hQVerFail : (caPtr ≠ 0#64 ∧ outPubPtr ≠ 0#64 ∧ certPtr ≠ 0#64) →
      ∀ ext, extractFn certDer 1#32 0#64 = some ext →
        ed25519VerifyCheck caPkBs ((certDer.drop ext.tbsOff).take ext.tbsLen)
          ((certDer.drop ext.sigOff).take 64) = false →
        ∀ m', (bytes outPubPtr (List.replicate 32 0) ⋆ R) m' → Q (0#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_x509_verify_ed25519_ca_der_body
      (certPtr, certLen, caPtr, outPubPtr, ()) m Q X := by
  refine wp_to_wpRoInd ?_; dsimp only [Func.wp, bssl_x509_verify_ed25519_ca_der_body]
  exact wp_call_has hDepth Q
    ⟨certDer, caPkBs, R, h0, hMem, hQNull, hQParseFail, hQVerOk, hQVerFail⟩
    fun r m' h => h

/-- Extracted X.509 TBSCertificate issuer and subject DER slices. -/
structure ExtractedTbsNames where
  issuerOff : Nat
  issuerLen : Nat
  subjectOff : Nat
  subjectLen : Nat
  deriving DecidableEq, Repr

/-- Slice bounds invariant for `ExtractedTbsNames`. -/
@[expose] public def ExtractedTbsNamesBounds (certLen : Nat) (ns : ExtractedTbsNames) : Prop :=
  ns.issuerOff + ns.issuerLen ≤ certLen ∧ ns.subjectOff + ns.subjectLen ≤ certLen

/-- Compositional spec for `asym_extract_tbs_names(cert_der, cert_len, out_issuer, out_subject)`. -/
@[expose] public def asymExtractTbsNamesSpec (namesFn : List UInt8 → Option ExtractedTbsNames) :
    Spec [i64, i64, i64, i64] [i32] :=
  fun (certPtr, certLen, outIssPtr, outSubjPtr, ()) m Q _ =>
    ∃ (certDer : List UInt8) (R : Mem 64 → Prop),
      ((certPtr ≠ 0#64 ∧ outIssPtr ≠ 0#64 ∧ outSubjPtr ≠ 0#64) →
        certDer.length = certLen.toNat ∧
        (region outIssPtr 16 ⋆ region outSubjPtr 16 ⋆ R) m ∧
        (∀ mr, R mr → memHasBytes certPtr certDer mr)) ∧
      ((certPtr = 0#64 ∨ outIssPtr = 0#64 ∨ outSubjPtr = 0#64) → Q (0#32, ()) m) ∧
      (certPtr ≠ 0#64 → outIssPtr ≠ 0#64 → outSubjPtr ≠ 0#64 →
        match namesFn certDer with
        | none => ∀ m', (region outIssPtr 16 ⋆ region outSubjPtr 16 ⋆ R) m' → Q (0#32, ()) m'
        | some ns =>
          ExtractedTbsNamesBounds certDer.length ns →
          ∀ m', (cbsMem outIssPtr (certPtr + BitVec.ofNat 64 ns.issuerOff)
                  (BitVec.ofNat 64 ns.issuerLen) ⋆
                 cbsMem outSubjPtr (certPtr + BitVec.ofNat 64 ns.subjectOff)
                  (BitVec.ofNat 64 ns.subjectLen) ⋆ R) m' → Q (1#32, ()) m')

/-- Pure predicate: leaf `tbs.issuer` and issuer `tbs.subject` both parse, are non-empty, have
equal length, and match byte-for-byte. -/
@[expose] public def x509SubjectMatchesIssuerPred (namesFn : List UInt8 → Option ExtractedTbsNames)
    (leafPtr issPtr : BitVec 64) (leafDer issDer : List UInt8) : Prop :=
  leafPtr ≠ 0#64 ∧ issPtr ≠ 0#64 ∧
  ∃ ln in_, namesFn leafDer = some ln ∧ namesFn issDer = some in_ ∧
    0 < ln.issuerLen ∧ ln.issuerLen = in_.subjectLen ∧
    (leafDer.drop ln.issuerOff).take ln.issuerLen =
      (issDer.drop in_.subjectOff).take in_.subjectLen

/-- `bssl_x509_subject_matches_issuer(leaf_der, leaf_len, issuer_der, issuer_len)` extracts leaf
`tbs.issuer` and issuer `tbs.subject`, returning `1#32` iff both are non-empty, equal length, and
`bssl_ct_memeq` returns `1#64`, leaving heap `m` untouched (`Func.wpRoInd`). -/
public theorem bssl_x509_subject_matches_issuer_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (namesFn : List UInt8 → Option ExtractedTbsNames)
    (hNames : Γ.Has "asym_extract_tbs_names" (asymExtractTbsNamesSpec namesFn))
    (hEq : Γ.Has "bssl_ct_memeq" bsslCtMemeqSpec)
    (leafPtr leafLen issPtr issLen : BitVec 64) (leafDer issDer : List UInt8) (m : Mem 64)
    (h0 : (0#64 : BitVec 64) ∈ m)
    (hLeaf : leafPtr ≠ 0#64 → leafDer.length = leafLen.toNat ∧ memHasBytes leafPtr leafDer m)
    (hIss : issPtr ≠ 0#64 → issDer.length = issLen.toNat ∧ memHasBytes issPtr issDer m)
    (Q : Post [i32]) (X : XPost)
    (hQ : ∀ rc : BitVec 32, (rc = 1#32 ↔ x509SubjectMatchesIssuerPred namesFn leafPtr issPtr
      leafDer issDer) → (rc = 0#32 ∨ rc = 1#32) → Q (rc, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_x509_subject_matches_issuer_body
      (leafPtr, leafLen, issPtr, issLen, ()) m Q X := by
  refine wp_to_wpRoInd ?_; dsimp only [Func.wp, bssl_x509_subject_matches_issuer_body]
  have hm0 : Eq m m := rfl
  refine wp_sa_cbs_init hm0 fun pLI _ hm1 hLINz dLI hdLI => ?_
  have hLINe : pLI ≠ 0#64 := hLINz h0 (by rw [sep_emp]; exact hm1)
  refine wp_sa_cbs_init hm1 fun pLS _ hm2 hLSNz dLS hdLS => ?_
  have hLSNe : pLS ≠ 0#64 := hLSNz h0 (by fperm hm2)
  refine wp_sa_cbs_init hm2 fun pII _ hm3 hIINz dII hdII => ?_
  have hIINe : pII ≠ 0#64 := hIINz h0 (by fperm hm3)
  refine wp_sa_cbs_init hm3 fun pIS m4 hm4 hISNz dIS hdIS => ?_
  have hISNe : pIS ≠ 0#64 := hISNz h0 (by fperm hm4)
  have hUnw : ∀ (rc : BitVec 32) (m_out : Mem 64),
      (Eq m ⋆ region pLI 16 ⋆ region pLS 16 ⋆ region pII 16 ⋆ region pIS 16) m_out →
      Q (rc, ()) m → dIS (rc, ()) m_out := fun rc m_out hmO hQrc =>
    hdIS (rc, ()) m_out (Eq m ⋆ region pLI 16 ⋆ region pLS 16 ⋆ region pII 16) (by fperm hmO)
      fun _ u1 => hdII (rc, ()) _ (Eq m ⋆ region pLI 16 ⋆ region pLS 16) (by fperm u1)
      fun _ u2 => hdLS (rc, ()) _ (Eq m ⋆ region pLI 16) (by fperm u2)
      fun _ u3 => hdLI (rc, ()) _ (Eq m) (by fperm u3) fun _ heq => heq ▸ hQrc
  have hm4R : (region pLI 16 ⋆ region pLS 16 ⋆ region pII 16 ⋆ region pIS 16 ⋆ Eq m) m4 := by
    have r1 := cbsMem_to_region (p := pLI) (by fperm hm4)
    have r2 := cbsMem_to_region (p := pLS) (by fperm r1)
    have r3 := cbsMem_to_region (p := pII) (by fperm r2)
    have r4 := cbsMem_to_region (p := pIS) (by fperm r3)
    fperm r4
  have hFail0 : ∀ (m_out : Mem 64),
      (Eq m ⋆ region pLI 16 ⋆ region pLS 16 ⋆ region pII 16 ⋆ region pIS 16) m_out →
      ¬ x509SubjectMatchesIssuerPred namesFn leafPtr issPtr leafDer issDer →
      dIS (0#32, ()) m_out := fun m_out hmO hNot =>
    hUnw 0#32 m_out hmO (hQ 0#32
      ⟨fun h => absurd h (by decide), fun h => absurd h hNot⟩ (Or.inl rfl))
  by_cases hL0 : leafPtr = 0#64
  · subst hL0
    refine wp_call_has hNames (fun r m' => r.1 = 0#32 ∧ m' = m4)
      (by dsimp only [asymExtractTbsNamesSpec, vals, Arg.val]
          exact ⟨leafDer, emp, fun h => absurd rfl h.1, fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩)
      fun ⟨r, ⟨⟩⟩ m' ⟨hr, hm'⟩ => by
        subst hr; subst m'
        dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i32]
        exact ⟨fun ht => absurd ht (by decide), fun _ =>
          hFail0 m4 (by fperm hm4R) fun h => h.1 rfl⟩
  obtain ⟨hLLen, hLMem⟩ := hLeaf hL0
  let RLeaf : Mem 64 → Prop := region pII 16 ⋆ region pIS 16 ⋆ Eq m
  let PostL : Post [i32] := fun r m' =>
    match namesFn leafDer with
    | none => r.1 = 0#32 ∧ (region pLI 16 ⋆ region pLS 16 ⋆ RLeaf) m'
    | some ln => r.1 = 1#32 ∧ ExtractedTbsNamesBounds leafDer.length ln ∧
      (cbsMem pLI (leafPtr + BitVec.ofNat 64 ln.issuerOff) (BitVec.ofNat 64 ln.issuerLen) ⋆
       cbsMem pLS (leafPtr + BitVec.ofNat 64 ln.subjectOff) (BitVec.ofNat 64 ln.subjectLen) ⋆
       RLeaf) m'
  refine wp_call_has hNames PostL ?_ ?_
  · dsimp only [asymExtractTbsNamesSpec, vals, Arg.val]
    refine ⟨leafDer, RLeaf, fun _ => ⟨hLLen, by dsimp only [RLeaf]; fperm hm4R,
        fun mr hmr => memHasBytes_lift
          (by dsimp only [RLeaf] at hmr; fperm hmr : (Eq m ⋆ (region pII 16 ⋆ region pIS 16)) mr)
          hLMem⟩,
      fun hN => by rcases hN with h | h | h
                   · exact absurd h hL0
                   · exact absurd h hLINe
                   · exact absurd h hLSNe,
      fun _ _ _ => ?_⟩
    cases hLN : namesFn leafDer with
    | none => intro m' hm'; dsimp only [PostL]; rw [hLN]; exact ⟨rfl, hm'⟩
    | some ln => intro hB m' hm'; dsimp only [PostL]; rw [hLN]; exact ⟨rfl, hB, hm'⟩
  · rintro ⟨rl, ⟨⟩⟩ mL hPostL; dsimp only [PostL] at hPostL
    cases hLN : namesFn leafDer with
    | none =>
      rw [hLN] at hPostL; obtain ⟨rfl, hmL⟩ := hPostL
      refine wp_jnz_ne0_0 ?_
      exact hFail0 mL (by dsimp only [RLeaf] at hmL; fperm hmL) fun ⟨_, _, _, _, hEq, _⟩ => by
        rw [hLN] at hEq; cases hEq
    | some ln =>
      rw [hLN] at hPostL; obtain ⟨rfl, hLB, hmL⟩ := hPostL
      refine wp_jnz_ne0_1 ?_
      have hmLToReg : ∀ {m' : Mem 64} {A : Mem 64 → Prop},
          (cbsMem pLI (leafPtr + BitVec.ofNat 64 ln.issuerOff) (BitVec.ofNat 64 ln.issuerLen) ⋆
           cbsMem pLS (leafPtr + BitVec.ofNat 64 ln.subjectOff) (BitVec.ofNat 64 ln.subjectLen) ⋆
           A) m' → (region pLI 16 ⋆ region pLS 16 ⋆ A) m' := fun hm' => by
        have r1 := cbsMem_to_region (p := pLI) (by fperm hm')
        have r2 := cbsMem_to_region (p := pLS) (by fperm r1)
        fperm r2
      by_cases hI0 : issPtr = 0#64
      · subst hI0
        refine wp_call_has hNames (fun r m' => r.1 = 0#32 ∧ m' = mL)
          (by dsimp only [asymExtractTbsNamesSpec, vals, Arg.val]
              exact ⟨issDer, emp, fun h => absurd rfl h.1, fun _ => ⟨rfl, rfl⟩,
                fun h => absurd rfl h⟩)
          fun ⟨r, ⟨⟩⟩ m' ⟨hr, hm'⟩ => by
            subst hr; subst m'
            refine wp_jnz_ne0_0 ?_
            have hmLR := hmLToReg hmL
            exact hFail0 mL (by dsimp only [RLeaf] at hmLR; fperm hmLR) fun h => h.2.1 rfl
      obtain ⟨hILen, hIMem⟩ := hIss hI0
      let RIss : Mem 64 → Prop :=
        cbsMem pLI (leafPtr + BitVec.ofNat 64 ln.issuerOff) (BitVec.ofNat 64 ln.issuerLen) ⋆
        cbsMem pLS (leafPtr + BitVec.ofNat 64 ln.subjectOff) (BitVec.ofNat 64 ln.subjectLen) ⋆ Eq m
      let PostI : Post [i32] := fun r m' =>
        match namesFn issDer with
        | none => r.1 = 0#32 ∧ (region pII 16 ⋆ region pIS 16 ⋆ RIss) m'
        | some in_ => r.1 = 1#32 ∧ ExtractedTbsNamesBounds issDer.length in_ ∧
          (cbsMem pII (issPtr + BitVec.ofNat 64 in_.issuerOff) (BitVec.ofNat 64 in_.issuerLen) ⋆
           cbsMem pIS (issPtr + BitVec.ofNat 64 in_.subjectOff) (BitVec.ofNat 64 in_.subjectLen) ⋆
           RIss) m'
      refine wp_call_has hNames PostI ?_ ?_
      · dsimp only [asymExtractTbsNamesSpec, vals, Arg.val]
        refine ⟨issDer, RIss, fun _ => ⟨hILen, by dsimp only [RLeaf, RIss] at hmL ⊢; fperm hmL,
            fun mr hmr => memHasBytes_lift
              (by dsimp only [RIss] at hmr; fperm hmr :
                (Eq m ⋆ (cbsMem pLI (leafPtr + BitVec.ofNat 64 ln.issuerOff)
                    (BitVec.ofNat 64 ln.issuerLen) ⋆
                  cbsMem pLS (leafPtr + BitVec.ofNat 64 ln.subjectOff)
                    (BitVec.ofNat 64 ln.subjectLen))) mr)
              hIMem⟩,
          fun hN => by rcases hN with h | h | h
                       · exact absurd h hI0
                       · exact absurd h hIINe
                       · exact absurd h hISNe,
          fun _ _ _ => ?_⟩
        cases hIN : namesFn issDer with
        | none => intro m' hm'; dsimp only [PostI]; rw [hIN]; exact ⟨rfl, hm'⟩
        | some in_ => intro hB m' hm'; dsimp only [PostI]; rw [hIN]; exact ⟨rfl, hB, hm'⟩
      · rintro ⟨ri, ⟨⟩⟩ mI hPostI; dsimp only [PostI] at hPostI
        cases hIN : namesFn issDer with
        | none =>
          rw [hIN] at hPostI; obtain ⟨rfl, hmI⟩ := hPostI
          refine wp_jnz_ne0_0 ?_
          have hmIR := hmLToReg (by dsimp only [RIss] at hmI; fperm hmI)
          exact hFail0 mI (by fperm hmIR) fun ⟨_, _, _, _, _, hEq, _⟩ => by
            rw [hIN] at hEq; cases hEq
        | some in_ =>
          rw [hIN] at hPostI; obtain ⟨rfl, hIB, hmI⟩ := hPostI
          refine wp_jnz_ne0_1 ?_
          have hmIReg :
              (Eq m ⋆ region pLI 16 ⋆ region pLS 16 ⋆ region pII 16 ⋆ region pIS 16) mI := by
            have r1 := cbsMem_to_region (p := pII) (by fperm hmI)
            have r2 := cbsMem_to_region (p := pIS) (by fperm r1)
            have r3 := hmLToReg (by dsimp only [RIss] at r2; fperm r2)
            fperm r3
          have hLILt : ln.issuerLen < 2 ^ 64 := by have := leafLen.isLt; have := hLB.1; omega
          have hISLt : in_.subjectLen < 2 ^ 64 := by have := issLen.isLt; have := hIB.2; omega
          have hLdLILen : loadVal mI i64 (pLI + 8#64) = some (BitVec.ofNat 64 ln.issuerLen) :=
            load_cell64_of_sep (by dsimp only [RIss] at hmI; unfold cbsMem at hmI; fperm hmI)
          have hLdISLen : loadVal mI i64 (pIS + 8#64) = some (BitVec.ofNat 64 in_.subjectLen) :=
            load_cell64_of_sep (by unfold cbsMem at hmI; fperm hmI)
          refine ⟨BitVec.ofNat 64 ln.issuerLen, hLdLILen, ?_⟩
          by_cases hZeroL : ln.issuerLen = 0
          · have hEq0 : (BitVec.ofNat 64 ln.issuerLen == 0#64) = true := by simp [hZeroL]
            exact ⟨fun _ => hFail0 mI hmIReg fun ⟨_, _, ln', _, h1, _, hPos, _⟩ => by
                rw [hLN] at h1; cases h1; omega,
              fun hf => absurd (hEq0.symm.trans hf) (by decide)⟩
          have hNe0 : (BitVec.ofNat 64 ln.issuerLen == 0#64) = false := by
            rw [beq_eq_false_iff_ne]; intro heq
            have h1 := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLILt] at h1; exact hZeroL h1
          refine ⟨fun ht => absurd (hNe0.symm.trans ht) (by decide), fun _ => ?_⟩
          refine ⟨BitVec.ofNat 64 ln.issuerLen, hLdLILen, BitVec.ofNat 64 in_.subjectLen, hLdISLen,
            ?_⟩
          by_cases hLenEq : ln.issuerLen = in_.subjectLen
          · have hBvEq :
                (BitVec.ofNat 64 ln.issuerLen != BitVec.ofNat 64 in_.subjectLen) = false := by
              rw [hLenEq]; simp
            refine ⟨fun ht => absurd (hBvEq.symm.trans ht) (by decide), fun _ => ?_⟩
            let xs := (leafDer.drop ln.issuerOff).take ln.issuerLen
            let ys := (issDer.drop in_.subjectOff).take in_.subjectLen
            refine wp_join_group (fun r mj => mj = mI ∧ r.1 = if xs = ys then 1#32 else 0#32)
              (fun _ ⟨rc, ⟨⟩⟩ mj ⟨hmj, hrc⟩ => by
                subst mj; subst hrc
                by_cases hxy : xs = ys
                · rw [ite_eq_left hxy]
                  exact hUnw 1#32 mI hmIReg (hQ 1#32
                    ⟨fun _ => ⟨hL0, hI0, ln, in_, hLN, hIN, by omega, hLenEq, hxy⟩, fun _ => rfl⟩
                    (Or.inr rfl))
                · rw [ite_eq_right hxy]
                  exact hFail0 mI hmIReg fun ⟨_, _, ln', in', h1, h2, _, _, heq⟩ => by
                    rw [hLN] at h1; rw [hIN] at h2; cases h1; cases h2; exact hxy heq)
              fun J hJ => ?_
            have hLdLIData : loadVal mI i64 pLI = some (leafPtr + BitVec.ofNat 64 ln.issuerOff) :=
              load_cell64_of_sep (by dsimp only [RIss] at hmI; unfold cbsMem at hmI; fperm hmI)
            have hLdISData : loadVal mI i64 pIS = some (issPtr + BitVec.ofNat 64 in_.subjectOff) :=
              load_cell64_of_sep (by unfold cbsMem at hmI; fperm hmI)
            refine ⟨leafPtr + BitVec.ofNat 64 ln.issuerOff, hLdLIData,
              issPtr + BitVec.ofNat 64 in_.subjectOff, hLdISData,
              BitVec.ofNat 64 ln.issuerLen, hLdLILen, ?_⟩
            have hXsM : memHasBytes (leafPtr + BitVec.ofNat 64 ln.issuerOff) xs mI :=
              memHasBytes_slice (memHasBytes_lift (by fperm hmIReg) hLMem) hLB.1
                (hLLen ▸ Nat.le_of_lt leafLen.isLt)
            have hYsM : memHasBytes (issPtr + BitVec.ofNat 64 in_.subjectOff) ys mI :=
              memHasBytes_slice (memHasBytes_lift (by fperm hmIReg) hIMem) hIB.2
                (hILen ▸ Nat.le_of_lt issLen.isLt)
            have hXsL : xs.length = (BitVec.ofNat 64 ln.issuerLen).toNat := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLILt]; dsimp only [xs]
              rw [List.length_take, List.length_drop]; have := hLB.1; omega
            have hYsL : ys.length = (BitVec.ofNat 64 ln.issuerLen).toNat := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLILt]; dsimp only [ys]
              rw [List.length_take, List.length_drop]; have := hIB.2; omega
            refine wp_call_has hEq (fun r me => me = mI ∧ r.1 = if xs = ys then 1#64 else 0#64)
              (by dsimp only [bsslCtMemeqSpec, vals, Arg.val]
                  exact ⟨xs, ys, hXsL, hYsL, (BitVec.ofNat 64 ln.issuerLen).isLt, hXsM, hYsM,
                    rfl, rfl⟩)
              fun ⟨req, ⟨⟩⟩ me ⟨hme, hreq⟩ => by
                subst me; subst hreq
                dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
                  CmpOp.evalBits, i64]
                by_cases hxy : xs = ys
                · rw [ite_eq_left hxy]
                  exact ⟨fun _ => hJ (1#32, ()) mI ⟨rfl, by rw [ite_eq_left hxy]⟩,
                    fun hf => absurd hf (by decide)⟩
                · rw [ite_eq_right hxy]
                  exact ⟨fun ht => absurd ht (by decide),
                    fun _ => hJ (0#32, ()) mI ⟨rfl, by rw [ite_eq_right hxy]⟩⟩
          · have hBvNe :
                (BitVec.ofNat 64 ln.issuerLen != BitVec.ofNat 64 in_.subjectLen) = true := by
              rw [bne_iff_ne]; intro heq
              have h1 := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLILt,
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt hISLt] at h1
              exact hLenEq h1
            exact ⟨fun _ => hFail0 mI hmIReg fun ⟨_, _, ln', in', h1, h2, _, hEqL, _⟩ => by
                rw [hLN] at h1; rw [hIN] at h2; cases h1; cases h2; exact hLenEq hEqL,
              fun hf => absurd (hBvNe.symm.trans hf) (by decide)⟩

/-! ## 4. Concrete Non-Vacuous Witnesses & `#assert_std3` Audits -/

private theorem mem_disjoint_range {a b : BitVec 64} {xs ys : List UInt8}
    (ha : a.toNat + xs.length ≤ b.toNat) (hb : b.toNat + ys.length < 2 ^ 64) :
    (xs.At a).inter (ys.At b) = ∅ := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]
  intro k hk
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, mem_At_iff, mem_At_iff] at hk
  obtain ⟨⟨i, hi, rfl⟩, ⟨j, hj, heq⟩⟩ := hk
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  omega

private theorem mem_disjoint_symm {a b : Mem 64} (h : a.inter b = ∅) : b.inter a = ∅ := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
  have : k ∈ a.inter b := by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hk.2, hk.1⟩
  rw [h] at this; simp at this

private theorem sep_at_of_disj {p q : BitVec 64} {xs ys : List UInt8}
    (hd : (xs.At p).inter (ys.At q) = ∅) :
    (bytes p xs ⋆ bytes q ys) ((xs.At p).union (ys.At q)) :=
  sep_iff.mpr ⟨xs.At p, ys.At q, rfl, hd, rfl, rfl⟩

private theorem cbsMem_of_at (p d l : BitVec 64) :
    cbsMem p d l ((Int.toBytes 8 d.toInt ++ Int.toBytes 8 l.toInt).At p) := by
  have hd : (Int.toBytes 8 d.toInt).length = 8 := Int.toBytes_length 8 d.toInt
  have hl : (Int.toBytes 8 l.toInt).length = 8 := Int.toBytes_length 8 l.toInt
  have hsp := Mem.At_append_sep (Int.toBytes 8 d.toInt) (Int.toBytes 8 l.toInt) p (by omega)
  rw [hd] at hsp; unfold cbsMem cell64; rw [← hsp]

/-- Concrete non-vacuous witness: `bssl_der_get_tlv` parses canonical Ed25519 OID TLV
`06 03 2b 65 70` (with trailing `0xaa`) returning `1#32` and updating `cbs`/`out`, and rejects
non-minimal `0x81 0x05` length encoding with `0#32` leaving memory untouched. -/
public theorem bssl_der_get_tlv_nonvacuous :
    let Γ : Env := fun _ _ _ _ _ _ _ => False
    let Ψ : CodeSpecEnv := fun _ _ _ _ _ _ _ => False
    let validBs : List UInt8 := [0x06, 0x03, 0x2b, 0x65, 0x70, 0xaa]
    let badBs : List UInt8 := [0x04, 0x81, 0x05, 0x01, 0x02, 0x03, 0x04, 0x05]
    (∃ m0, (cbsMem 0x1000#64 0x3000#64 6#64 ⋆ cbsMem 0x2000#64 0#64 0#64 ⋆
        bytes 0x3000#64 validBs) m0 ∧
      Func.wpRoInd RoState.empty Γ Ψ bssl_der_get_tlv_body (0x1000#64, (0x06 : UInt8).toBitVec,
        0x2000#64, ()) m0
        (fun r m' => r.1 = 1#32 ∧ (cbsMem 0x1000#64 0x3005#64 1#64 ⋆
          cbsMem 0x2000#64 0x3002#64 3#64 ⋆ bytes 0x3000#64 validBs) m')
        (fun _ _ _ _ => False)) ∧
    (∃ m1, (cbsMem 0x1000#64 0x3000#64 8#64 ⋆ cbsMem 0x2000#64 0#64 0#64 ⋆
        bytes 0x3000#64 badBs) m1 ∧
      Func.wpRoInd RoState.empty Γ Ψ bssl_der_get_tlv_body (0x1000#64, (0x04 : UInt8).toBitVec,
        0x2000#64, ()) m1 (fun r m' => r.1 = 0#32 ∧ m' = m1) (fun _ _ _ _ => False)) := by
  intro Γ Ψ validBs badBs
  constructor
  · let c0 := Int.toBytes 8 (0x3000#64 : BitVec 64).toInt ++ Int.toBytes 8 (6#64 : BitVec 64).toInt
    let o0 := Int.toBytes 8 (0#64 : BitVec 64).toInt ++ Int.toBytes 8 (0#64 : BitVec 64).toInt
    have hcL : c0.length = 16 := by simp [c0, Int.toBytes_length]
    have hoL : o0.length = 16 := by simp [o0, Int.toBytes_length]
    let m0 := ((c0.At 0x1000#64).union (o0.At 0x2000#64)).union (validBs.At 0x3000#64)
    have hd12 : (c0.At 0x1000#64).inter (o0.At 0x2000#64) = ∅ :=
      mem_disjoint_range (by simp [hcL]) (by simp [hoL])
    have hd13 : (c0.At 0x1000#64).inter (validBs.At 0x3000#64) = ∅ :=
      mem_disjoint_range (by simp [hcL]) (by simp [validBs])
    have hd23 : (o0.At 0x2000#64).inter (validBs.At 0x3000#64) = ∅ :=
      mem_disjoint_range (by simp [hoL]) (by simp [validBs])
    have hd12_3 : ((c0.At 0x1000#64).union (o0.At 0x2000#64)).inter (validBs.At 0x3000#64) = ∅ := by
      rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
        ExtHashMap.mem_union_iff] at hk
      rcases hk.1 with h1 | h2
      · have : k ∈ (c0.At 0x1000#64).inter (validBs.At 0x3000#64) := by
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h1, hk.2⟩
        rw [hd13] at this; simp at this
      · have : k ∈ (o0.At 0x2000#64).inter (validBs.At 0x3000#64) := by
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h2, hk.2⟩
        rw [hd23] at this; simp at this
    have hm0 : (cbsMem 0x1000#64 0x3000#64 6#64 ⋆ cbsMem 0x2000#64 0#64 0#64 ⋆
        bytes 0x3000#64 validBs) m0 :=
      sep_iff.mpr ⟨_, _, rfl, hd12_3, sep_iff.mpr ⟨_, _, rfl, hd12, cbsMem_of_at _ _ _,
        cbsMem_of_at _ _ _⟩, rfl⟩
    refine ⟨m0, hm0, bssl_der_get_tlv_wp RoState.empty Γ Ψ 0x1000#64 0x06 0x2000#64
      0x3000#64 6#64 0#64 0#64 validBs (bytes 0x3000#64 validBs) m0
      (fun _ => ⟨hm0, fun _ => ⟨rfl, ⟨cbsMem 0x1000#64 0x3000#64 6#64 ⋆
        cbsMem 0x2000#64 0#64 0#64, by fperm hm0⟩⟩⟩) _ _
      (fun h => by exfalso; rcases h with h | h | h | h <;> (revert h; decide))
      fun _ _ _ val rem hSome m' hm' => ?_⟩
    have hEq : Spec.derGetTlv validBs 0x06 = some ([0x2b, 0x65, 0x70], [0xaa]) := by decide
    rw [hEq] at hSome; cases hSome
    exact ⟨rfl, hm'⟩
  · let c1 := Int.toBytes 8 (0x3000#64 : BitVec 64).toInt ++ Int.toBytes 8 (8#64 : BitVec 64).toInt
    let o1 := Int.toBytes 8 (0#64 : BitVec 64).toInt ++ Int.toBytes 8 (0#64 : BitVec 64).toInt
    have hcL : c1.length = 16 := by simp [c1, Int.toBytes_length]
    have hoL : o1.length = 16 := by simp [o1, Int.toBytes_length]
    let m1 := ((c1.At 0x1000#64).union (o1.At 0x2000#64)).union (badBs.At 0x3000#64)
    have hd12 : (c1.At 0x1000#64).inter (o1.At 0x2000#64) = ∅ :=
      mem_disjoint_range (by simp [hcL]) (by simp [hoL])
    have hd13 : (c1.At 0x1000#64).inter (badBs.At 0x3000#64) = ∅ :=
      mem_disjoint_range (by simp [hcL]) (by simp [badBs])
    have hd23 : (o1.At 0x2000#64).inter (badBs.At 0x3000#64) = ∅ :=
      mem_disjoint_range (by simp [hoL]) (by simp [badBs])
    have hd12_3 : ((c1.At 0x1000#64).union (o1.At 0x2000#64)).inter (badBs.At 0x3000#64) = ∅ := by
      rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
        ExtHashMap.mem_union_iff] at hk
      rcases hk.1 with h1 | h2
      · have : k ∈ (c1.At 0x1000#64).inter (badBs.At 0x3000#64) := by
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h1, hk.2⟩
        rw [hd13] at this; simp at this
      · have : k ∈ (o1.At 0x2000#64).inter (badBs.At 0x3000#64) := by
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h2, hk.2⟩
        rw [hd23] at this; simp at this
    have hm1 : (cbsMem 0x1000#64 0x3000#64 8#64 ⋆ cbsMem 0x2000#64 0#64 0#64 ⋆
        bytes 0x3000#64 badBs) m1 :=
      sep_iff.mpr ⟨_, _, rfl, hd12_3, sep_iff.mpr ⟨_, _, rfl, hd12, cbsMem_of_at _ _ _,
        cbsMem_of_at _ _ _⟩, rfl⟩
    refine ⟨m1, hm1, bssl_der_get_tlv_wp RoState.empty Γ Ψ 0x1000#64 0x04 0x2000#64
      0x3000#64 8#64 0#64 0#64 badBs (bytes 0x3000#64 badBs) m1
      (fun _ => ⟨hm1, fun _ => ⟨rfl, ⟨cbsMem 0x1000#64 0x3000#64 8#64 ⋆
        cbsMem 0x2000#64 0#64 0#64, by fperm hm1⟩⟩⟩) _ _ (fun _ => ⟨rfl, rfl⟩)
      fun _ _ _ val rem hSome => ?_⟩
    have hNone : Spec.derGetTlv badBs 0x04 = none :=
      Spec.derGetTlv_rejects_noncanonical_81 0x04 0x05 [0x01, 0x02, 0x03, 0x04, 0x05] (by decide)
    rw [hNone] at hSome; cases hSome

/-- Concrete non-vacuous witness: `asym_is_ed25519_alg_seq` accepts exact Ed25519 OID DER
`06 03 2b 65 70` with `1#32` and rejects `06 03 2b 65 71` (Ed448) with `0#32`. -/
public theorem asym_is_ed25519_alg_seq_nonvacuous :
    let Γ : Env := fun f as bs =>
      match f, as, bs with
      | "bssl_der_get_tlv", [Ty.bits 64, Ty.bits 8, Ty.bits 64], [Ty.bits 32] => bsslDerGetTlvSpec
      | _, _, _ => fun _ _ _ _ => False
    let Ψ : CodeSpecEnv := fun _ _ _ _ _ _ _ => False
    let goodAlg : List UInt8 := [0x06, 0x03, 0x2b, 0x65, 0x70]
    let badAlg : List UInt8 := [0x06, 0x03, 0x2b, 0x65, 0x71]
    let mGood := ([0].At 0#64).union (goodAlg.At 0x1000#64)
    let mBad := ([0].At 0#64).union (badAlg.At 0x1000#64)
    Func.wpRoInd RoState.empty Γ Ψ asym_is_ed25519_alg_seq_body (0x1000#64, 5#64, ()) mGood
      (fun r m' => r.1 = 1#32 ∧ m' = mGood) (fun _ _ _ _ => False) ∧
    Func.wpRoInd RoState.empty Γ Ψ asym_is_ed25519_alg_seq_body (0x1000#64, 5#64, ()) mBad
      (fun r m' => r.1 = 0#32 ∧ m' = mBad) (fun _ _ _ _ => False) := by
  intro Γ Ψ goodAlg badAlg mGood mBad
  have hDer : Γ.Has "bssl_der_get_tlv" bsslDerGetTlvSpec := fun _ _ _ _ h => h
  have h0In : ∀ (bs : List UInt8), (0#64 : BitVec 64) ∈ ([0].At 0#64).union (bs.At 0x1000#64) := by
    intro bs; rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; left
    rw [mem_At_iff]; exact ⟨0, by decide, by simp⟩
  have hGoodSep : (bytes 0#64 [0] ⋆ bytes 0x1000#64 goodAlg) mGood :=
    sep_at_of_disj (mem_disjoint_range (by simp) (by simp [goodAlg]))
  have hBadSep : (bytes 0#64 [0] ⋆ bytes 0x1000#64 badAlg) mBad :=
    sep_at_of_disj (mem_disjoint_range (by simp) (by simp [badAlg]))
  constructor
  · exact asym_is_ed25519_alg_seq_wp RoState.empty Γ Ψ hDer 0x1000#64 5#64 goodAlg mGood
      (h0In goodAlg) (fun _ => ⟨rfl, ⟨bytes 0#64 [0], by fperm hGoodSep⟩⟩) _ _
      (by have : Spec.isEd25519AlgSeq goodAlg = true := by decide
          simp [this])
  · exact asym_is_ed25519_alg_seq_wp RoState.empty Γ Ψ hDer 0x1000#64 5#64 badAlg mBad
      (h0In badAlg) (fun _ => ⟨rfl, ⟨bytes 0#64 [0], by fperm hBadSep⟩⟩) _ _
      (by have : Spec.isEd25519AlgSeq badAlg = false := by decide
          simp [this])

/-- Concrete non-vacuous witness: when `bssl_x509_verify_ed25519_der` parses a certificate whose
Ed25519 signature is invalid (non-canonical `S = Ed25519.edL`), it returns `0#32` AND zeroes
`out_pub32` to `List.replicate 32 0` via `bssl_memzero_u8` (never leaving the extracted pubkey). -/
public theorem bssl_x509_verify_ed25519_der_sig_fail_nonvacuous :
    let tbsBs : List UInt8 := List.replicate 64 0x42
    let badSig : List UInt8 := List.replicate 32 0x11 ++ natToLEBytes 32 edL
    let certDer : List UInt8 := tbsBs ++ badSig
    let caPk : List UInt8 := List.replicate 32 0x22
    let extractedPub : List UInt8 := List.replicate 32 0xaa
    let ext0 : Spec.ExtractedEd25519Cert :=
      { tbsOff := 0, tbsLen := 64, sigOff := 64, pub32 := extractedPub }
    let extractFn : List UInt8 → BitVec 32 → BitVec 64 → Option Spec.ExtractedEd25519Cert :=
      fun _ _ _ => some ext0
    let Γ : Env := fun f as bs =>
      match f, as, bs with
      | "asym_extract_ed25519_cert_impl",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 32, Ty.bits 64], [Ty.bits 32] =>
          asymExtractEd25519CertImplSpec extractFn
      | "bssl_ed25519_verify",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 32] =>
          Proofs.Asymmetric.ed25519VerifySpec
      | "bssl_memzero_u8", [Ty.bits 64, Ty.bits 64], [] => bsslMemzeroSpec
      | _, _, _ => fun _ _ _ _ => False
    let Ψ : CodeSpecEnv := fun _ _ _ _ _ _ _ => False
    let R : Mem 64 → Prop := bytes 0#64 [0] ⋆ bytes 0x2000#64 certDer ⋆ bytes 0x3000#64 caPk
    ∃ m0, (bytes 0x4000#64 (List.replicate 32 0x55) ⋆ R) m0 ∧
      Func.wpRoInd RoState.empty Γ Ψ bssl_x509_verify_ed25519_der_body
        (0x2000#64, 128#64, 0x3000#64, 0x4000#64, ()) m0
        (fun r m' => r.1 = 0#32 ∧ (bytes 0x4000#64 (List.replicate 32 0) ⋆ R) m')
        (fun _ _ _ _ => False) := by
  intro tbsBs badSig certDer caPk extractedPub ext0 extractFn Γ Ψ R
  have hSigL : badSig.length = 64 := by simp [badSig, natToLEBytes_length]
  have hDerL : certDer.length = 128 := by simp [certDer, tbsBs, hSigL]
  have hCaL : caPk.length = 32 := by simp [caPk]
  let dirty : List UInt8 := List.replicate 32 0x55
  let m01 := ([0].At 0#64).union (certDer.At 0x2000#64)
  let m012 := m01.union (caPk.At 0x3000#64)
  let m0 := (dirty.At 0x4000#64).union m012
  have hd01 : ([0].At 0#64).inter (certDer.At 0x2000#64) = ∅ :=
    mem_disjoint_range (by simp) (by simp [hDerL])
  have hd02 : ([0].At 0#64).inter (caPk.At 0x3000#64) = ∅ :=
    mem_disjoint_range (by simp) (by simp [hCaL])
  have hd12 : (certDer.At 0x2000#64).inter (caPk.At 0x3000#64) = ∅ :=
    mem_disjoint_range (by simp [hDerL]) (by simp [hCaL])
  have hd01_2 : m01.inter (caPk.At 0x3000#64) = ∅ := by
    rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
    have hk1 := hk.1; dsimp only [m01] at hk1
    rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk1
    rcases hk1 with h1 | h2
    · have : k ∈ ([0].At 0#64).inter (caPk.At 0x3000#64) := by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h1, hk.2⟩
      rw [hd02] at this; simp at this
    · have : k ∈ (certDer.At 0x2000#64).inter (caPk.At 0x3000#64) := by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h2, hk.2⟩
      rw [hd12] at this; simp at this
  have hd30 : (dirty.At 0x4000#64).inter ([0].At 0#64) = ∅ :=
    mem_disjoint_symm (mem_disjoint_range (by simp) (by simp [dirty]))
  have hd31 : (dirty.At 0x4000#64).inter (certDer.At 0x2000#64) = ∅ :=
    mem_disjoint_symm (mem_disjoint_range (by simp [hDerL]) (by simp [dirty]))
  have hd32 : (dirty.At 0x4000#64).inter (caPk.At 0x3000#64) = ∅ :=
    mem_disjoint_symm (mem_disjoint_range (by simp [hCaL]) (by simp [dirty]))
  have hd3_012 : (dirty.At 0x4000#64).inter m012 = ∅ := by
    rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
    have h2 : k ∈ ([0].At 0#64) ∨ k ∈ (certDer.At 0x2000#64) ∨ k ∈ (caPk.At 0x3000#64) := by
      have hm := hk.2; dsimp only [m012, m01] at hm
      rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff, ExtHashMap.union_eq,
        ExtHashMap.mem_union_iff] at hm
      rcases hm with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    rcases h2 with h | h | h
    · have : k ∈ (dirty.At 0x4000#64).inter ([0].At 0#64) := by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hk.1, h⟩
      rw [hd30] at this; simp at this
    · have : k ∈ (dirty.At 0x4000#64).inter (certDer.At 0x2000#64) := by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hk.1, h⟩
      rw [hd31] at this; simp at this
    · have : k ∈ (dirty.At 0x4000#64).inter (caPk.At 0x3000#64) := by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hk.1, h⟩
      rw [hd32] at this; simp at this
  have hR0 : R m012 := sep_iff.mpr ⟨m01, caPk.At 0x3000#64, rfl, hd01_2,
    sep_at_of_disj hd01, rfl⟩
  have hm0 : (bytes 0x4000#64 dirty ⋆ R) m0 := sep_iff.mpr ⟨_, _, rfl, hd3_012, rfl, hR0⟩
  have h0m : (0#64 : BitVec 64) ∈ m0 := by
    dsimp only [m0, m012, m01]
    rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; right
    rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; left
    rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; left
    rw [mem_At_iff]; exact ⟨0, by decide, by simp⟩
  have hImpl : Γ.Has "asym_extract_ed25519_cert_impl" (asymExtractEd25519CertImplSpec extractFn) :=
    fun _ _ _ _ h => h
  have hVer : Γ.Has "bssl_ed25519_verify" Proofs.Asymmetric.ed25519VerifySpec :=
    fun _ _ _ _ h => h
  have hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec := fun _ _ _ _ h => h
  have hSigSlice : (certDer.drop 64).take 64 = badSig := by
    dsimp only [certDer]; rw [List.drop_left' (by simp [tbsBs]), List.take_of_length_le (by omega)]
  have hBadVer : ed25519VerifyCheck caPk ((certDer.drop 0).take 64)
      ((certDer.drop 64).take 64) = false := by
    rw [hSigSlice]
    refine ed25519VerifyCheck_rejects_noncanonical caPk _ badSig ?_
    have hDrop32 : badSig.drop 32 = natToLEBytes 32 edL := by
      dsimp only [badSig]; rw [List.drop_left' (by simp)]
    rw [hDrop32]; decide
  refine ⟨m0, hm0, bssl_x509_verify_ed25519_der_wp RoState.empty Γ Ψ extractFn hImpl hVer hZero
    0x2000#64 128#64 0x3000#64 0x4000#64 certDer caPk R m0 h0m
    (fun _ => ⟨hDerL, by simp [hDerL], hCaL, bytes_to_region_sep (by simp [dirty]) hm0,
      fun mr hmr => ⟨⟨bytes 0#64 [0] ⋆ bytes 0x3000#64 caPk, by dsimp only [R] at hmr; fperm hmr⟩,
        ⟨bytes 0#64 [0] ⋆ bytes 0x2000#64 certDer, by dsimp only [R] at hmr; fperm hmr⟩⟩⟩)
    _ _ (fun h => by exfalso; rcases h with h | h | h <;> (revert h; decide))
    (fun _ h => by simp [extractFn] at h)
    (fun _ ext hExt hOk => by
      simp only [extractFn, Option.some.injEq] at hExt; subst hExt
      dsimp only [ext0] at hOk; rw [hBadVer] at hOk; cases hOk)
    fun _ ext hExt _ m' hm' => ⟨rfl, hm'⟩⟩

#assert_std3 extractEd25519Cert_bounds
#assert_std3 bssl_x509_extract_ed25519_cert_wp
#assert_std3 bssl_x509_verify_ed25519_der_wp
#assert_std3 bssl_x509_verify_ed25519_ca_depth_der_wp
#assert_std3 bssl_x509_verify_ed25519_ca_der_wp
#assert_std3 bssl_x509_subject_matches_issuer_wp
#assert_std3 bssl_der_get_tlv_nonvacuous
#assert_std3 asym_is_ed25519_alg_seq_nonvacuous
#assert_std3 bssl_x509_verify_ed25519_der_sig_fail_nonvacuous

end

end LeanQbe.T.Examples.BoringSsl.Proofs.AsymmetricX509
