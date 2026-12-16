/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Ed25519.Spec
public import LeanQbe.T.Examples.Crypto.Sha512.Spec
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Der
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.X509
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Crypto.Ed25519.Spec

/-!
# Pure Soundness Proofs for `Ref.Der` & `Spec.Ref.X509` (`Proofs.Ref.X509`)

Extracted zero-axiom (`<= std3`, `0` sorry, `0` `public section`) canonical DER TLV rejection &
round-trip proofs, 4-limb Ed25519 canonical scalar equivalence, and X.509 Ed25519 certificate &
chain public-key length invariants.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Ref

/-! ## 1. Strict Canonical DER TLV & Extraction Proofs -/

public theorem derGetTlv_rejects_indefinite (tag : UInt8) (rest : List UInt8) :
    derGetTlv (tag :: 0x80 :: rest) tag = none := by
  simp [derGetTlv]

public theorem derGetTlv_rejects_noncanonical_81 (tag lenByte : UInt8) (rest : List UInt8)
    (h : lenByte.toNat < 0x80) :
    derGetTlv (tag :: 0x81 :: lenByte :: rest) tag = none := by
  simp [derGetTlv, h]

public theorem derGetTlv_rejects_noncanonical_82 (tag lo : UInt8) (rest : List UInt8) :
    derGetTlv (tag :: 0x82 :: 0x00 :: lo :: rest) tag = none := by
  have hlo : lo.toNat < 256 := lo.toBitVec.isLt
  simp [derGetTlv, hlo]

public theorem derGetTlv_encode_roundtrip (tag : UInt8) (val rest enc : List UInt8)
    (henc : derEncodeTlv tag val = some enc) :
    derGetTlv (enc ++ rest) tag = some (val, rest) := by
  unfold derEncodeTlv at henc
  by_cases h1 : val.length < 0x80
  · simp only [h1, ↓reduceIte, Option.some.injEq] at henc
    subst henc
    simp only [List.cons_append, derGetTlv, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : val.length < 256), h1,
      List.length_append, show ¬ (val.length + rest.length < val.length) by omega,
      List.take_left, List.drop_left]
  · by_cases h2 : val.length < 256
    · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at henc
      subst henc
      simp only [List.cons_append, derGetTlv, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        show ¬ ((0x81 : UInt8).toNat < 0x80) by decide, beq_self_eq_true,
        UInt8.toNat_ofNat', Nat.mod_eq_of_lt h2,
        show decide (val.length < 0x80) = false from decide_eq_false h1,
        List.length_append, show decide (val.length + rest.length < val.length) = false by
          exact decide_eq_false (by omega),
        Bool.or_self, List.take_left, List.drop_left]
    · by_cases h3 : val.length < 65536
      · simp only [h1, h2, h3, ↓reduceIte, Option.some.injEq] at henc
        subst henc
        have hlen : (UInt8.ofNat ((val.length / 256) % 256)).toNat * 256 +
            (UInt8.ofNat (val.length % 256)).toNat = val.length := by
          simp only [UInt8.toNat_ofNat', Nat.mod_mod]; omega
        simp only [encodeU16BE, List.cons_append, List.nil_append, derGetTlv, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte, show ¬ ((0x82 : UInt8).toNat < 0x80) by decide,
          show ((0x82 : UInt8) == 0x81) = false by decide, beq_self_eq_true, hlen,
          show decide (val.length < 256) = false from decide_eq_false h2,
          List.length_append, show decide (val.length + rest.length < val.length) = false by
            exact decide_eq_false (by omega),
          Bool.or_self, List.take_left, List.drop_left]
      · simp [h1, h2, h3] at henc

public theorem extractSpkiEd25519Pub32_length {tbs6 : List UInt8} {isV3 req : Bool}
    {pk : List UInt8} (h : extractSpkiEd25519Pub32 tbs6 isV3 req = some pk) :
    pk.length = 32 := by
  unfold extractSpkiEd25519Pub32 at h
  cases h1 : derGetTlv tbs6 0x30 with
  | none => simp [h1] at h
  | some p1 =>
    simp only [h1] at h
    cases h2 : derGetTlv p1.1 0x30 with
    | none => simp [h2] at h
    | some p2 =>
      simp only [h2] at h
      by_cases ha : (!isEd25519AlgSeq p2.1) = true
      · simp [ha] at h
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
        cases h3 : derGetTlv p2.2 0x03 with
        | none => simp [h3] at h
        | some p3 =>
          rcases p3 with ⟨pkBits, rest⟩
          cases rest with
          | cons _ _ => simp [h3] at h
          | nil =>
            simp only [h3] at h
            by_cases hpk : (pkBits.length != 33 || pkBits[0]? != some 0) = true
            · simp [hpk] at h
            · simp only [hpk, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hv : (!checkV3Extensions p1.2 isV3 req) = true
              · simp [hv] at h
              · simp only [hv, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
                subst h
                simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hpk
                simp [hpk.1]

public theorem extractEd25519Cert_pub_length {certDer : List UInt8} {req : Bool}
    {ext : ExtractedEd25519Cert} (h : extractEd25519Cert certDer req = some ext) :
    ext.pub32.length = 32 := by
  unfold extractEd25519Cert at h
  dsimp only at h
  repeat (first | (split at h <;> try cases h))
  rename_i hspki
  exact extractSpkiEd25519Pub32_length hspki

#assert_std3 derGetTlv_rejects_indefinite
#assert_std3 derGetTlv_rejects_noncanonical_81
#assert_std3 derGetTlv_rejects_noncanonical_82
#assert_std3 derGetTlv_encode_roundtrip
#assert_std3 extractSpkiEd25519Pub32_length
#assert_std3 extractEd25519Cert_pub_length

end LeanQbe.T.Examples.BoringSsl.Ref

namespace LeanQbe.T.Examples.BoringSsl.Spec

open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Ref

export LeanQbe.T.Examples.BoringSsl.Ref (
  derGetTlv_rejects_indefinite
  derGetTlv_rejects_noncanonical_81
  derGetTlv_rejects_noncanonical_82
  derGetTlv_encode_roundtrip
  extractSpkiEd25519Pub32_length
  extractEd25519Cert_pub_length
)

/-! ## 2. Ed25519 Canonical Scalar & X.509 Chain Verification Proofs -/

public theorem ed25519ScalarIsCanonicalLimbs_iff_lt_edL (s0 s1 s2 s3 : UInt64) :
    ed25519ScalarIsCanonicalLimbs s0 s1 s2 s3 = true ↔
      s0.toNat + s1.toNat * 2 ^ 64 + s2.toNat * 2 ^ 128 + s3.toNat * 2 ^ 192 < Ed25519.edL := by
  have hs0 : s0.toNat < 2 ^ 64 := s0.toBitVec.isLt
  have hs1 : s1.toNat < 2 ^ 64 := s1.toBitVec.isLt
  have hs2 : s2.toNat < 2 ^ 64 := s2.toBitVec.isLt
  have hs3 : s3.toNat < 2 ^ 64 := s3.toBitVec.isLt
  have hedL : Ed25519.edL =
      0x5812631a5cf5d3ed + 0x14def9dea2f79cd6 * 2 ^ 64 + 0 * 2 ^ 128 +
        0x1000000000000000 * 2 ^ 192 := by decide
  rw [hedL]
  dsimp only [ed25519ScalarIsCanonicalLimbs]
  have hlt_iff : ∀ a b : UInt64, (a < b) ↔ a.toNat < b.toNat := fun _ _ => Iff.rfl
  by_cases h3 : s3 = 0x1000000000000000
  · subst h3
    by_cases h2 : s2 = 0
    · subst h2
      by_cases h1 : s1 = 0x14def9dea2f79cd6
      · subst h1
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, hlt_iff]
        have : (0x5812631a5cf5d3ed : UInt64).toNat = 0x5812631a5cf5d3ed := rfl
        have : (0x14def9dea2f79cd6 : UInt64).toNat = 0x14def9dea2f79cd6 := rfl
        have : (0x1000000000000000 : UInt64).toNat = 0x1000000000000000 := rfl
        have : (0 : UInt64).toNat = 0 := rfl
        omega
      · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          show (s1 != 0x14def9dea2f79cd6) = true from bne_iff_ne.mpr h1,
          decide_eq_true_eq, hlt_iff]
        have h1ne : s1.toNat ≠ 0x14def9dea2f79cd6 := fun h => h1 (UInt64.eq_of_toBitVec_eq
          (BitVec.eq_of_toNat_eq h))
        have : (0x14def9dea2f79cd6 : UInt64).toNat = 0x14def9dea2f79cd6 := rfl
        have : (0x1000000000000000 : UInt64).toNat = 0x1000000000000000 := rfl
        have : (0 : UInt64).toNat = 0 := rfl
        omega
    · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        show (s2 != 0) = true from bne_iff_ne.mpr h2, decide_eq_true_eq, hlt_iff]
      have h2ne : s2.toNat ≠ 0 := fun h => h2 (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
      have : (0 : UInt64).toNat = 0 := rfl
      have : (0x1000000000000000 : UInt64).toNat = 0x1000000000000000 := rfl
      omega
  · simp only [show (s3 != 0x1000000000000000) = true from bne_iff_ne.mpr h3, ↓reduceIte,
      decide_eq_true_eq, hlt_iff]
    have h3ne : s3.toNat ≠ 0x1000000000000000 := fun h => h3 (UInt64.eq_of_toBitVec_eq
      (BitVec.eq_of_toNat_eq h))
    have : (0x1000000000000000 : UInt64).toNat = 0x1000000000000000 := rfl
    omega

public theorem ed25519VerifySpec_requires_canonical (pub32 msg sig64 : List UInt8)
    (hok : ed25519VerifySpec pub32 msg sig64 = true) :
    pub32.length = 32 ∧ sig64.length = 64 ∧
      ed25519ScalarIsCanonical (sig64.drop 32) = true := by
  unfold ed25519VerifySpec at hok
  split at hok
  · cases hok
  · rename_i hlen
    simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hlen
    dsimp only at hok
    split at hok
    · cases hok
    · rename_i hcan
      exact ⟨hlen.1, hlen.2, by cases h : ed25519ScalarIsCanonical (sig64.drop 32) <;>
        simp [h] at hcan ⊢⟩

public theorem verifyEd25519CertDer_pub_length {certDer ca : List UInt8} {req : Bool}
    {pk : List UInt8} (h : verifyEd25519CertDer certDer ca req = some pk) :
    pk.length = 32 := by
  unfold verifyEd25519CertDer at h
  cases he : extractEd25519Cert certDer req with
  | none => simp [he] at h
  | some ext =>
    simp only [he] at h
    split at h
    · cases h; exact extractEd25519Cert_pub_length he
    · cases h

public theorem verifyEd25519CertChain_empty_none (root : List UInt8) :
    verifyEd25519CertChain [] root = none := rfl

public theorem verifyEd25519CertChain_too_long_none (entries : List (List UInt8))
    (root : List UInt8) (h : entries.length > 16) :
    verifyEd25519CertChain entries root = none := by
  simp [verifyEd25519CertChain, h]

private theorem verifyChainRev_pub_length :
    ∀ (xs : List (List UInt8)) (curPk pk : List UInt8),
      verifyChainRev xs curPk = some pk → pk.length = 32
  | [], _, _, h => by cases h
  | [leaf], curPk, pk, h => verifyEd25519CertDer_pub_length h
  | ca :: c2 :: rest, curPk, pk, h => by
    dsimp only [verifyChainRev] at h
    cases hc : verifyEd25519CertDer ca curPk true with
    | none => simp [hc] at h
    | some nextPk =>
      simp only [hc] at h
      exact verifyChainRev_pub_length (c2 :: rest) nextPk pk h

public theorem verifyEd25519CertChain_pub_length {entries : List (List UInt8)}
    {root pk : List UInt8} (h : verifyEd25519CertChain entries root = some pk) :
    pk.length = 32 := by
  unfold verifyEd25519CertChain at h
  split at h
  · cases h
  · exact verifyChainRev_pub_length entries.reverse root pk h

#assert_std3 ed25519ScalarIsCanonicalLimbs_iff_lt_edL
#assert_std3 ed25519VerifySpec_requires_canonical
#assert_std3 verifyEd25519CertDer_pub_length
#assert_std3 verifyEd25519CertChain_empty_none
#assert_std3 verifyEd25519CertChain_too_long_none
#assert_std3 verifyEd25519CertChain_pub_length

end LeanQbe.T.Examples.BoringSsl.Spec
