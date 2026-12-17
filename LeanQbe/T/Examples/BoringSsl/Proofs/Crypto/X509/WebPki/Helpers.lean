/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
public import LeanQbe.T.Examples.Crypto.Sha256.Spec
public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.BoringSslProofs
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.DerHelpers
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
# Shared WebPKI FrameCalc V2.9 Proof Combinators (`Proofs.Crypto.X509.WebPki.Helpers`)

Provides reusable `<= std3` (`framecalc.check true`, zero `public section`) infrastructure for the
WebPKI compositional WP proofs:
- `WebPkiRo`: `.rodata` bundle for all 12 static constant byte tables in `Src.Crypto.X509.WebPki`.
- `derGetTlv24_some_slice`, `wpRoInd_call_der24_get_tlv`, `wpRoInd_call_der24_u32_jnz`.
- Compositional call wrappers for `bssl_memzero_u8`, `bssl_ct_memeq`, `asym_oid_eq_bytes`,
  `wpki_oid_eq3`, `asym_is_valid_bitstring`, `asym_is_valid_der_integer`, and
  `asym_parse_der_uint64_sat`.
- Oracle-parameterized external crypto specs (`p256Be32SwapRoSpec`, `ed25519VerifyOracleSpec`,
  `ecdsaP256VerifyRawOracleSpec`) and domain/region preservation lemmas.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.WebPki
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

/-! ## 1. `.rodata` Bundle (`WebPkiRo`) & Oracle-Parameterized Crypto Callee Specs -/

/-- Exact 32-byte big-endian encoding of NIST P-256 prime `p` (`k_p256_prime_be`). -/
@[expose] public def kP256PrimeBe : List UInt8 :=
  [ 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x01,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff ]

public theorem fromBytesBE_kP256PrimeBe : fromBytesBE kP256PrimeBe = p256Prime := by decide

/-- `.rodata` symbol presence with non-null address and exact bytes `bs`. -/
@[expose] public def WebPkiRoHasBytes (ro : RoState) (nm : Sym) (bs : List UInt8) : Prop :=
  ∃ p R_ro, ro.addr nm = some p ∧ p ≠ 0#64 ∧ (Eq (bs.At p) ⋆ R_ro) ro.mem

/-- `.rodata` bundle for all 12 static constant arrays in `Src.Crypto.X509.WebPki`. -/
public structure WebPkiRo (ro : RoState) : Prop where
  oid_ed25519 : WebPkiRoHasBytes ro "k_oid_ed25519" oidEd25519
  oid_ec_pubkey : WebPkiRoHasBytes ro "k_oid_ec_pubkey" oidEcPublicKey
  oid_p256 : WebPkiRoHasBytes ro "k_oid_p256" oidSecp256r1
  oid_ecdsa_sha256 : WebPkiRoHasBytes ro "k_oid_ecdsa_sha256" oidEcdsaWithSha256
  oid_eku_server : WebPkiRoHasBytes ro "k_oid_eku_server" oidEkuServerAuth
  oid_eku_client : WebPkiRoHasBytes ro "k_oid_eku_client" oidEkuClientAuth
  oid_eku_codesign : WebPkiRoHasBytes ro "k_oid_eku_codesign" oidEkuCodeSigning
  oid_eku_timestamp : WebPkiRoHasBytes ro "k_oid_eku_timestamp" oidEkuTimeStamping
  oid_eku_ocsp : WebPkiRoHasBytes ro "k_oid_eku_ocsp" oidEkuOcspSigning
  oid_eku_any : WebPkiRoHasBytes ro "k_oid_eku_any" oidEkuAny
  p256_prime_be : WebPkiRoHasBytes ro "k_p256_prime_be" kP256PrimeBe
  mar_mdays : WebPkiRoHasBytes ro "k_mar_mdays" (marchMonthTable.map UInt8.ofNat)

public theorem webPkiRoHasBytes_readable {ro : RoState} {nm : Sym} {bs : List UInt8} {m : Mem 64}
    (h : WebPkiRoHasBytes ro nm bs) (hdisj : m.inter ro.mem = ∅) :
    ∃ p, ro.addr nm = some p ∧ p ≠ 0#64 ∧ BytesReadable ro m p bs := by
  obtain ⟨p, R_ro, ha, hnz, hro⟩ := h
  exact ⟨p, ha, hnz, Or.inr ⟨hdisj, R_ro, hro⟩⟩

/-- `ro`-aware specification of `p256_be32_swap(dst, src)` supporting RAM or `.rodata` `src`. -/
@[expose] public def p256Be32SwapRoSpec (ro : RoState) : Spec [i64, i64] [] :=
  fun (dst, src, ()) m Q _ =>
    ∃ (srcBs : List UInt8) (R : Mem 64 → Prop),
      srcBs.length = 32 ∧ (region dst 32 ⋆ R) m ∧
      WebPkiFrameBytesReadable ro m R src srcBs ∧
      ∀ m', (Eq (srcBs.reverse.At dst) ⋆ R) m' → Q () m'

/-- Oracle-parameterized specification of `bssl_ed25519_verify(pub32, msg, msg_len, sig64)`
(matches `bsslEd25519VerifySpec ro` when `verifyFn = ed25519VerifySpec`). -/
@[expose] public def ed25519VerifyOracleSpec
    (verifyFn : List UInt8 → List UInt8 → List UInt8 → Bool) :
    Spec [i64, i64, i64, i64] [i32] :=
  fun (pubPtr, msgPtr, msgLen, sigPtr, ()) m Q _ =>
    if pubPtr = 0#64 ∨ sigPtr = 0#64 ∨ (msgLen ≠ 0#64 ∧ msgPtr = 0#64) then
      Q (0#32, ()) m
    else
      ∃ (pubBs msgBs sigBs : List UInt8),
        pubBs.length = 32 ∧ sigBs.length = 64 ∧ msgBs.length = msgLen.toNat ∧
        MemBytesReadable m pubPtr pubBs ∧
        MemBytesReadable m sigPtr sigBs ∧
        (msgLen ≠ 0#64 → MemBytesReadable m msgPtr msgBs) ∧
        Q (if verifyFn pubBs msgBs sigBs then 1#32 else 0#32, ()) m

/-- Oracle-parameterized specification of `bssl_ecdsa_p256_verify_raw(pub65, digest32, rs64)`. -/
@[expose] public def ecdsaP256VerifyRawOracleSpec
    (verifyRawFn : List UInt8 → List UInt8 → List UInt8 → Bool) :
    Spec [i64, i64, i64] [i32] :=
  fun (pubPtr, digPtr, sigPtr, ()) m Q _ =>
    if pubPtr = 0#64 ∨ digPtr = 0#64 ∨ sigPtr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (pubBs digBs sigBs : List UInt8),
        pubBs.length = 65 ∧ digBs.length = 32 ∧ sigBs.length = 64 ∧
        MemBytesReadable m pubPtr pubBs ∧
        MemBytesReadable m digPtr digBs ∧
        MemBytesReadable m sigPtr sigBs ∧
        Q (if verifyRawFn pubBs digBs sigBs then 1#32 else 0#32, ()) m

/-! ## 2. Domain, Region, & Cell Utilities -/

public theorem mem_inter_ro_of_sub {ro : RoState} {mBig mSmall : Mem 64}
    (hsub : ∀ k, k ∈ mSmall → k ∈ mBig) (hBig : mBig.inter ro.mem = ∅) :
    mSmall.inter ro.mem = ∅ :=
  mem_inter_empty_iff.mpr fun k hk hr => mem_inter_empty_iff.mp hBig k (hsub k hk) hr

public theorem sep_eq_sub_dom {A B : Mem 64 → Prop} {m1 m2 : Mem 64}
    (hA : ∀ a1 a2, A a1 → A a2 → ∀ k, k ∈ a1 ↔ k ∈ a2)
    (h1 : A m1) (h2 : (A ⋆ B) m2) : ∀ k, k ∈ m1 → k ∈ m2 := by
  obtain ⟨ma, mb, hu, _, ha, _⟩ := sep_iff.mp h2
  intro k hk; rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
  exact Or.inl ((hA m1 ma h1 ha k).mp hk)

public theorem cell8_region_same_dom {v : BitVec 8} {p : BitVec 64} {m1 m2 : Mem 64}
    (h1 : region p 1 m1) (h2 : cell8 p v m2) : ∀ k, k ∈ m1 ↔ k ∈ m2 :=
  region_same_dom h1 (cell_to_region (b := 1) h2)

public theorem cell16_region_same_dom {v : BitVec 16} {p : BitVec 64} {m1 m2 : Mem 64}
    (h1 : region p 2 m1) (h2 : cell16 p v m2) : ∀ k, k ∈ m1 ↔ k ∈ m2 :=
  region_same_dom h1 (cell_to_region (b := 2) h2)

public theorem cell32_region_same_dom {v : BitVec 32} {p : BitVec 64} {m1 m2 : Mem 64}
    (h1 : region p 4 m1) (h2 : cell32 p v m2) : ∀ k, k ∈ m1 ↔ k ∈ m2 :=
  region_same_dom h1 (cell_to_region (b := 4) h2)

public theorem region_to_cell32 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 4 ⋆ R) m) : ∃ v : BitVec 32, (cell32 p v ⋆ R) m := by
  obtain ⟨v, hv⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 4) h) hm)
  exact ⟨v, hv⟩

public theorem load_cell8_ro {ro : RoState} {p : BitVec 64} {v : BitVec 8}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (cell8 p v ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i8 p = some v :=
  loadVal_roLoadMem_of_mem (loadVal_cell (t := i8) (by decide) hm)

public theorem load_cell16_ro {ro : RoState} {p : BitVec 64} {v : BitVec 16}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (cell16 p v ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i16 p = some v :=
  loadVal_roLoadMem_of_mem (loadVal_cell (t := i16) (by decide) hm)

public theorem load_cell32_ro {ro : RoState} {p : BitVec 64} {v : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (cell32 p v ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i32 p = some v :=
  loadVal_roLoadMem_of_mem (loadVal_cell (t := i32) (by decide) hm)

public theorem fbr_of_br_eq {ro : RoState} {m mCur : Mem 64} {p : BitVec 64} {bs : List UInt8}
    (hbr : BytesReadable ro m p bs) (hDisj : m.inter ro.mem = ∅ → mCur.inter ro.mem = ∅) :
    WebPkiFrameBytesReadable ro mCur (Eq m) p bs := by
  rcases hbr with ⟨R', hm'⟩ | ⟨hdisj, R_ro, hro⟩
  · exact Or.inl fun mr hmr => hmr ▸ ⟨R', hm'⟩
  · exact Or.inr ⟨hDisj hdisj, R_ro, hro⟩

/-! ## 3. `derGetTlv24` Structural Lemma & Call Wrappers -/

public theorem derGetTlv24_some_slice {bs val rem : List UInt8} {tag : UInt8}
    (h : derGetTlv24 bs tag = some (val, rem)) :
    let hdr := bs.length - (val.length + rem.length)
    (hdr = 2 ∨ hdr = 3 ∨ hdr = 4 ∨ hdr = 5) ∧
    hdr + val.length + rem.length = bs.length ∧
    val = (bs.drop hdr).take val.length ∧
    rem = bs.drop (hdr + val.length) := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
  · simp [derGetTlv24] at h
  · simp [derGetTlv24] at h
  · unfold derGetTlv24 at h
    by_cases ht : (b0 != tag) = true
    · simp [ht] at h
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h80 : b1.toNat < 0x80
      · simp only [h80, ↓reduceIte] at h
        split at h
        · cases h
        · rename_i hge; simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hl1 : (rest.take b1.toNat).length = b1.toNat := List.length_take_of_le (by omega)
          have hl2 : (rest.drop b1.toNat).length = rest.length - b1.toNat := List.length_drop
          have hhdr : (b0 :: b1 :: rest).length -
              ((rest.take b1.toNat).length + (rest.drop b1.toNat).length) = 2 := by
            simp only [List.length_cons, hl1, hl2]; omega
          refine ⟨Or.inl hhdr, by simp only [List.length_cons, hl1, hl2]; omega, ?_, ?_⟩
          · rw [hhdr, hl1]; rfl
          · rw [hhdr, hl1, Nat.add_comm]; simp
      · simp only [h80, ↓reduceIte] at h
        by_cases h81 : (b1 == 0x81) = true
        · simp only [h81, ↓reduceIte] at h
          rcases rest with _ | ⟨l1, body⟩
          · simp at h
          · dsimp only at h
            by_cases hbad : (decide (l1.toNat < 0x80) || decide (body.length < l1.toNat)) = true
            · simp [hbad] at h
            · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                Prod.mk.injEq] at h
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
              rcases h with ⟨rfl, rfl⟩
              have hl1 : (body.take l1.toNat).length = l1.toNat := List.length_take_of_le (by omega)
              have hl2 : (body.drop l1.toNat).length = body.length - l1.toNat := List.length_drop
              have hhdr : (b0 :: b1 :: l1 :: body).length -
                  ((body.take l1.toNat).length + (body.drop l1.toNat).length) = 3 := by
                simp only [List.length_cons, hl1, hl2]; omega
              refine ⟨Or.inr (Or.inl hhdr), by simp only [List.length_cons, hl1, hl2]; omega,
                ?_, ?_⟩
              · rw [hhdr, hl1]; rfl
              · rw [hhdr, hl1, Nat.add_comm]; simp
        · simp only [h81, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h82 : (b1 == 0x82) = true
          · simp only [h82, ↓reduceIte] at h
            rcases rest with _ | ⟨hi, _ | ⟨lo, body⟩⟩
            · simp at h
            · simp at h
            · dsimp only at h
              let n := hi.toNat * 256 + lo.toNat
              by_cases hbad : (decide (n < 256) || decide (body.length < n)) = true
              · simp [n, hbad] at h
              · simp only [n, hbad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                  Prod.mk.injEq] at h
                simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
                rcases h with ⟨rfl, rfl⟩
                have hl1 : (body.take (hi.toNat * 256 + lo.toNat)).length =
                    hi.toNat * 256 + lo.toNat := List.length_take_of_le (by omega)
                have hl2 : (body.drop (hi.toNat * 256 + lo.toNat)).length =
                    body.length - (hi.toNat * 256 + lo.toNat) := List.length_drop
                have hhdr : (b0 :: b1 :: hi :: lo :: body).length -
                    ((body.take (hi.toNat * 256 + lo.toNat)).length +
                     (body.drop (hi.toNat * 256 + lo.toNat)).length) = 4 := by
                  simp only [List.length_cons, hl1, hl2]; omega
                refine ⟨Or.inr (Or.inr (Or.inl hhdr)),
                  by simp only [List.length_cons, hl1, hl2]; omega, ?_, ?_⟩
                · rw [hhdr, hl1]; rfl
                · rw [hhdr, hl1]
                  exact List.drop_drop (l := b0 :: b1 :: hi :: lo :: body)
                    (i := hi.toNat * 256 + lo.toNat) (j := 4)
          · simp only [h82, Bool.false_eq_true, ↓reduceIte] at h
            by_cases h83 : (b1 == 0x83) = true
            · simp only [h83, ↓reduceIte] at h
              rcases rest with _ | ⟨x2, _ | ⟨x1, _ | ⟨x0, body⟩⟩⟩
              · simp at h
              · simp at h
              · simp at h
              · dsimp only at h
                let n := x2.toNat * 65536 + x1.toNat * 256 + x0.toNat
                by_cases hbad : (decide (n < 65536) || decide (body.length < n)) = true
                · simp [n, hbad] at h
                · simp only [n, hbad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                    Prod.mk.injEq] at h
                  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
                  rcases h with ⟨rfl, rfl⟩
                  have hl1 : (body.take (x2.toNat * 65536 + x1.toNat * 256 + x0.toNat)).length =
                      x2.toNat * 65536 + x1.toNat * 256 + x0.toNat :=
                    List.length_take_of_le (by omega)
                  have hl2 : (body.drop (x2.toNat * 65536 + x1.toNat * 256 + x0.toNat)).length =
                      body.length - (x2.toNat * 65536 + x1.toNat * 256 + x0.toNat) :=
                    List.length_drop
                  have hhdr : (b0 :: b1 :: x2 :: x1 :: x0 :: body).length -
                      ((body.take (x2.toNat * 65536 + x1.toNat * 256 + x0.toNat)).length +
                       (body.drop (x2.toNat * 65536 + x1.toNat * 256 + x0.toNat)).length) = 5 := by
                    simp only [List.length_cons, hl1, hl2]; omega
                  refine ⟨Or.inr (Or.inr (Or.inr hhdr)),
                    by simp only [List.length_cons, hl1, hl2]; omega, ?_, ?_⟩
                  · rw [hhdr, hl1]; rfl
                  · rw [hhdr, hl1]
                    exact List.drop_drop (l := b0 :: b1 :: x2 :: x1 :: x0 :: body)
                      (i := x2.toNat * 65536 + x1.toNat * 256 + x0.toNat) (j := 5)
            · simp [h83] at h

/-- Master SLRO call wrapper for upgraded 24-bit `bssl_der_get_tlv(cbsPtr, tagArg, outPtr)`. -/
public theorem wpRoInd_call_der24_get_tlv {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cbsPtr outPtr : BitVec 64} {tagArg : Arg Val i8}
    {cbs : CBS} {bs : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hcNe : cbsPtr ≠ 0#64) (hoNe : outPtr ≠ 0#64) (hdNe : cbs.data ≠ 0#64)
    (hbsLen : bs.length = cbs.len.toNat)
    (hm : (Eq (cbs.At cbsPtr) ⋆ region outPtr 16 ⋆ R) m)
    (hfb : WebPkiFrameBytesReadable ro m R cbs.data bs)
    (hkNone : derGetTlv24 bs (UInt8.ofBitVec tagArg.val) = none →
      wpRoInd ro Γ Ψ Q X (k (0#32, ())) m)
    (hkSome : ∀ (val rem : List UInt8) (m' : Mem 64),
      derGetTlv24 bs (UInt8.ofBitVec tagArg.val) = some (val, rem) →
      (bs.length - (val.length + rem.length) = 2 ∨
       bs.length - (val.length + rem.length) = 3 ∨
       bs.length - (val.length + rem.length) = 4 ∨
       bs.length - (val.length + rem.length) = 5) →
      bs.length - (val.length + rem.length) + val.length + rem.length = bs.length →
      val = (bs.drop (bs.length - (val.length + rem.length))).take val.length →
      rem = bs.drop (bs.length - (val.length + rem.length) + val.length) →
      (Eq (({ data := cbs.data + BitVec.ofNat 64 (bs.length - (val.length + rem.length)) +
                BitVec.ofNat 64 val.length,
              len := BitVec.ofNat 64 rem.length } : CBS).At cbsPtr) ⋆
       Eq (({ data := cbs.data + BitVec.ofNat 64 (bs.length - (val.length + rem.length)),
              len := BitVec.ofNat 64 val.length } : CBS).At outPtr) ⋆ R) m' →
      (∀ a, a ∈ m ↔ a ∈ m') →
      WebPkiFrameBytesReadable ro m' R
        (cbs.data + BitVec.ofNat 64 (bs.length - (val.length + rem.length)) +
          BitVec.ofNat 64 val.length) rem →
      WebPkiFrameBytesReadable ro m' R
        (cbs.data + BitVec.ofNat 64 (bs.length - (val.length + rem.length))) val →
      wpRoInd ro Γ Ψ Q X (k (1#32, ())) m') :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
      (Arg.var cbsPtr, tagArg, Arg.var outPtr, ()) k) m := by
  obtain ⟨mR, hmSplit, hR⟩ := sep_exists_split (by fperm hm :
    (R ⋆ (Eq (cbs.At cbsPtr) ⋆ region outPtr 16)) m)
  have hmEq : (Eq (cbs.At cbsPtr) ⋆ region outPtr 16 ⋆ Eq mR) m := by fperm hmSplit
  have hbsM : BytesReadable ro m cbs.data bs :=
    bytesReadable_of_frame (by fperm hm : ((Eq (cbs.At cbsPtr) ⋆ region outPtr 16) ⋆ R) m) hfb
  have hfit : bs.length ≤ 2 ^ 64 := hbsLen ▸ Nat.le_of_lt cbs.len.isLt
  let tag := UInt8.ofBitVec tagArg.val
  let PostD : Post [i32] := fun r m' =>
    match derGetTlv24 bs tag with
    | none => r.1 = 0#32 ∧ m' = m
    | some (val, rem) =>
      let hdr := bs.length - (val.length + rem.length)
      let cbs' : CBS :=
        { data := cbs.data + BitVec.ofNat 64 hdr + BitVec.ofNat 64 val.length
          len := BitVec.ofNat 64 rem.length }
      let out' : CBS :=
        { data := cbs.data + BitVec.ofNat 64 hdr
          len := BitVec.ofNat 64 val.length }
      r.1 = 1#32 ∧ (Eq (cbs'.At cbsPtr) ⋆ Eq (out'.At outPtr) ⋆ Eq mR) m'
  refine wpRoInd_call_has hDer PostD ?_ ?_
  · dsimp only [bsslDerGetTlv24Spec, vals]
    rw [ite_eq_right (by intro h; rcases h with h | h; exact hcNe h; exact hoNe h)]
    refine ⟨cbs, region outPtr 16 ⋆ R, by fperm hm, ?_⟩
    rw [ite_eq_right hdNe]
    refine ⟨bs, hbsLen, hbsM, ?_⟩
    cases hD : derGetTlv24 bs tag with
    | none => dsimp only [PostD]; rw [hD]; exact ⟨rfl, rfl⟩
    | some p =>
      rcases p with ⟨val, rem⟩
      refine ⟨Eq mR, hmEq, fun m' hm' => ?_⟩
      dsimp only [PostD]; rw [hD]; exact ⟨rfl, hm'⟩
  · rintro ⟨rc, ⟨⟩⟩ m' hPost
    dsimp only [PostD] at hPost
    cases hD : derGetTlv24 bs tag with
    | none =>
      rw [hD] at hPost; obtain ⟨rfl, rfl⟩ := hPost
      exact hkNone hD
    | some p =>
      rcases p with ⟨val, rem⟩; rw [hD] at hPost; obtain ⟨rfl, hm'Eq⟩ := hPost
      obtain ⟨hhdr, hsum, hval, hrem⟩ := derGetTlv24_some_slice hD
      let hdr := bs.length - (val.length + rem.length)
      have hdom : ∀ k, k ∈ m ↔ k ∈ m' :=
        sep_eq_same_dom (same_dom_sep_2 (fun _ _ => cbs_At_same_dom)
          (fun _ _ => cbs_region_same_dom)) hmEq hm'Eq
      have hm'R : (Eq (({ data := cbs.data + BitVec.ofNat 64 hdr + BitVec.ofNat 64 val.length,
                           len := BitVec.ofNat 64 rem.length } : CBS).At cbsPtr) ⋆
                   Eq (({ data := cbs.data + BitVec.ofNat 64 hdr,
                           len := BitVec.ofNat 64 val.length } : CBS).At outPtr) ⋆ R) m' := by
        have h := sep_subst_eq_l (by fperm hm'Eq) hR; fperm h
      have hfb' : WebPkiFrameBytesReadable ro m' R cbs.data bs :=
        frameBytesReadable_ro_inter hfb (mem_inter_ro_of_same_dom hdom)
      have hfbVal : WebPkiFrameBytesReadable ro m' R (cbs.data + BitVec.ofNat 64 hdr) val := by
        have hs := frameBytesReadable_slice hfb' (off := hdr) (len := val.length) (by omega) hfit
        exact hval.symm ▸ hs
      have hfbRem : WebPkiFrameBytesReadable ro m' R
          (cbs.data + BitVec.ofNat 64 hdr + BitVec.ofNat 64 val.length) rem := by
        have hOff : BitVec.ofNat 64 (hdr + val.length) =
            BitVec.ofNat 64 hdr + BitVec.ofNat 64 val.length := by
          rw [BitVec.ofNat_add]
        have hs := frameBytesReadable_slice hfb' (off := hdr + val.length) (len := rem.length)
          (by omega) hfit
        rw [hOff, List.take_of_length_le (by simp [List.length_drop]; omega),
          ← BitVec.add_assoc] at hs
        exact hrem.symm ▸ hs
      exact hkSome val rem m' hD hhdr hsum hval hrem hm'R hdom hfbRem hfbVal

/-- Specialized `wpRoInd_call_der24_get_tlv` with immediate `trunc 32 8` + `rc != 0` branch. -/
public theorem wpRoInd_call_der24_u32_jnz {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cbsPtr outPtr : BitVec 64} {tag32 : BitVec 32}
    {cbs : CBS} {bs : List UInt8} {R : Mem 64 → Prop}
    {t e : Expr Val Cont rs}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hcNe : cbsPtr ≠ 0#64) (hoNe : outPtr ≠ 0#64) (hdNe : cbs.data ≠ 0#64)
    (hbsLen : bs.length = cbs.len.toNat)
    (hm : (Eq (cbs.At cbsPtr) ⋆ region outPtr 16 ⋆ R) m)
    (hfb : WebPkiFrameBytesReadable ro m R cbs.data bs)
    (hkNone : derGetTlv24 bs (UInt8.ofBitVec (tag32.setWidth 8)) = none → wpRoInd ro Γ Ψ Q X e m)
    (hkSome : ∀ (val rem : List UInt8) (m' : Mem 64),
      derGetTlv24 bs (UInt8.ofBitVec (tag32.setWidth 8)) = some (val, rem) →
      (bs.length - (val.length + rem.length) = 2 ∨
       bs.length - (val.length + rem.length) = 3 ∨
       bs.length - (val.length + rem.length) = 4 ∨
       bs.length - (val.length + rem.length) = 5) →
      bs.length - (val.length + rem.length) + val.length + rem.length = bs.length →
      val = (bs.drop (bs.length - (val.length + rem.length))).take val.length →
      rem = bs.drop (bs.length - (val.length + rem.length) + val.length) →
      (Eq (({ data := cbs.data + BitVec.ofNat 64 (bs.length - (val.length + rem.length)) +
                BitVec.ofNat 64 val.length,
              len := BitVec.ofNat 64 rem.length } : CBS).At cbsPtr) ⋆
       Eq (({ data := cbs.data + BitVec.ofNat 64 (bs.length - (val.length + rem.length)),
              len := BitVec.ofNat 64 val.length } : CBS).At outPtr) ⋆ R) m' →
      (∀ a, a ∈ m ↔ a ∈ m') →
      WebPkiFrameBytesReadable ro m' R
        (cbs.data + BitVec.ofNat 64 (bs.length - (val.length + rem.length)) +
          BitVec.ofNat 64 val.length) rem →
      WebPkiFrameBytesReadable ro m' R
        (cbs.data + BitVec.ofNat 64 (bs.length - (val.length + rem.length))) val →
      wpRoInd ro Γ Ψ Q X t m') :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm tag32, ()) } fun tg =>
       .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
         (Arg.var cbsPtr, Arg.var tg.fst, Arg.var outPtr, ()) fun r =>
       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
               args := (Arg.var r.fst, Arg.imm 0#32, ()) } fun c =>
       .jnz (Arg.var c.fst) t e) m := by
  change wpRoInd ro Γ Ψ Q X (.call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
    (Arg.var cbsPtr, Arg.var (tag32.setWidth 8), Arg.var outPtr, ()) fun r =>
    .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
            args := (Arg.var r.fst, Arg.imm 0#32, ()) } fun c =>
    .jnz (Arg.var c.fst) t e) m
  refine wpRoInd_call_der24_get_tlv hDer hcNe hoNe hdNe hbsLen hm hfb ?_ ?_
  · intro hN; exact wpRoInd_jnz_ne0_0 (hkNone hN)
  · intro val rem m' hS hh hs hv hr hm' hdom hfR hfV
    exact wpRoInd_jnz_ne0_1 (hkSome val rem m' hS hh hs hv hr hm' hdom hfR hfV)

/-! ## 4. Compositional Callee Wrappers (`memzero`, `ct_memeq`, `oid_eq*`, `bitstring24`) -/

public theorem wpRoInd_call_memzero {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {dst : BitVec 64} {nArg : Arg Val i64}
    {R : Mem 64 → Prop} {k : Tup Val [] → Expr Val Cont rs}
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hm : (region dst nArg.val.toNat ⋆ R) m)
    (hk : ∀ m', (Eq ((List.replicate nArg.val.toNat (0 : UInt8)).At dst) ⋆ R) m' →
      (∀ a, a ∈ m ↔ a ∈ m') → wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
      (Arg.var dst, nArg, ()) k) m := by
  obtain ⟨mR, hmSplit, hR⟩ := sep_exists_split (by fperm hm : (R ⋆ region dst nArg.val.toNat) m)
  have hmEq : (region dst nArg.val.toNat ⋆ Eq mR) m := by fperm hmSplit
  refine wpRoInd_call_has hZero
    (fun () m' => (Eq ((List.replicate nArg.val.toNat (0 : UInt8)).At dst) ⋆ Eq mR) m')
    ⟨Eq mR, hmEq, fun _ h => h⟩ fun () m' hm'Eq => ?_
  have hdom : ∀ a, a ∈ m ↔ a ∈ m' :=
    sep_eq_same_dom (fun _ _ => bytes_region_same_dom List.length_replicate) hmEq hm'Eq
  exact hk m' (by have h := sep_subst_eq_l (by fperm hm'Eq) hR; fperm h) hdom

public theorem wpRoInd_call_ct_memeq {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {aPtr bPtr : BitVec 64} {nArg : Arg Val i64}
    {xs ys : List UInt8} {k : Tup Val [i64] → Expr Val Cont rs}
    (hEq : Γ.Has "bssl_ct_memeq" (bsslCtMemeqSpec ro))
    (hxs : xs.length = nArg.val.toNat) (hys : ys.length = nArg.val.toNat)
    (ha : BytesReadable ro m aPtr xs) (hb : BytesReadable ro m bPtr ys)
    (hk : wpRoInd ro Γ Ψ Q X (k (if xs = ys then 1#64 else 0#64, ())) m) :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "bssl_ct_memeq"
      (Arg.var aPtr, Arg.var bPtr, nArg, ()) k) m := by
  refine wpRoInd_call_has hEq
    (fun r m' => r.1 = (if xs = ys then 1#64 else 0#64) ∧ m' = m)
    ⟨xs, ys, hxs, hys, ha, hb, rfl, rfl⟩
    fun ⟨r, ⟨⟩⟩ m' ⟨hr, hm'⟩ => by subst hr; subst m'; exact hk

public theorem wpRoInd_call_oid_eq_bytes {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {oidPtr wantPtr : BitVec 64} {wantLen : BitVec 64}
    {cbs : CBS} {oidBs wantBs : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hOid : Γ.Has "asym_oid_eq_bytes" (asymOidEqBytesSpec ro))
    (hpNe : oidPtr ≠ 0#64)
    (hoidL : oidBs.length = cbs.len.toNat) (hwantL : wantBs.length = wantLen.toNat)
    (hm : (Eq (cbs.At oidPtr) ⋆ R) m)
    (hoidM : BytesReadable ro m cbs.data oidBs) (hwantM : BytesReadable ro m wantPtr wantBs)
    (hk : wpRoInd ro Γ Ψ Q X (k (if oidBs = wantBs then 1#32 else 0#32, ())) m) :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64, i64]) (bs := [i32]) "asym_oid_eq_bytes"
      (Arg.var oidPtr, Arg.var wantPtr, Arg.imm wantLen, ()) k) m := by
  refine wpRoInd_call_has hOid
    (fun r m' => r.1 = (if oidBs = wantBs then 1#32 else 0#32) ∧ m' = m) ?_
    fun ⟨r, ⟨⟩⟩ m' ⟨hr, hm'⟩ => by subst hr; subst m'; exact hk
  dsimp only [asymOidEqBytesSpec, vals, Arg.val]
  rw [ite_eq_right hpNe]; refine ⟨cbs, R, hm, ?_⟩
  by_cases hlen : cbs.len ≠ wantLen
  · rw [ite_eq_left hlen]
    have hne : oidBs ≠ wantBs := fun heq => hlen (BitVec.eq_of_toNat_eq (by
      rw [← hoidL, ← hwantL, heq]))
    rw [ite_eq_right hne]; exact ⟨rfl, rfl⟩
  · have hlenEq : cbs.len = wantLen := Classical.not_not.mp hlen
    rw [ite_eq_right hlen]
    exact ⟨oidBs, wantBs, hlenEq ▸ hoidL, hwantL, hoidM, hwantM, rfl, rfl⟩

public theorem wpRoInd_call_oid_eq3_ptr {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {oidPtr : BitVec 64} {b0 b1 b2 : BitVec 8}
    {cbs : CBS} {oidBs : List UInt8} {R : Mem 64 → Prop} {k : Tup Val [i32] → Expr Val Cont rs}
    (hOid : Γ.Has "wpki_oid_eq3" (asymOidEq3PtrSpec ro))
    (hpNe : oidPtr ≠ 0#64) (hlen : oidBs.length = cbs.len.toNat)
    (hm : (Eq (cbs.At oidPtr) ⋆ R) m) (hbr : BytesReadable ro m cbs.data oidBs)
    (hk : wpRoInd ro Γ Ψ Q X
      (k (if oidBs = [UInt8.ofBitVec b0, UInt8.ofBitVec b1, UInt8.ofBitVec b2]
          then 1#32 else 0#32, ())) m) :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i8, i8, i8]) (bs := [i32]) "wpki_oid_eq3"
      (Arg.var oidPtr, Arg.var b0, Arg.var b1, Arg.var b2, ()) k) m := by
  refine wpRoInd_call_has hOid
    (fun r m' => r.1 = (if oidBs = [UInt8.ofBitVec b0, UInt8.ofBitVec b1, UInt8.ofBitVec b2]
      then 1#32 else 0#32) ∧ m' = m) ?_
    fun ⟨r, ⟨⟩⟩ m' ⟨hr, hm'⟩ => by subst hr; subst m'; exact hk
  dsimp only [asymOidEq3PtrSpec, vals, Arg.val]
  rw [ite_eq_right hpNe]; refine ⟨cbs, R, hm, ?_⟩
  by_cases hl3 : cbs.len ≠ 3#64
  · rw [ite_eq_left hl3]
    have hne : oidBs ≠ [UInt8.ofBitVec b0, UInt8.ofBitVec b1, UInt8.ofBitVec b2] := by
      intro heq; apply hl3; apply BitVec.eq_of_toNat_eq; rw [← hlen, heq]; rfl
    rw [ite_eq_right hne]; exact ⟨rfl, rfl⟩
  · have hl3Eq : cbs.len = 3#64 := Classical.not_not.mp hl3
    rw [ite_eq_right hl3]
    exact ⟨oidBs, by rw [hlen, hl3Eq]; rfl, hbr, rfl, rfl⟩

public theorem wpRoInd_call_is_valid_bitstring24 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {bsPtr : BitVec 64}
    {cbs : CBS} {bs : List UInt8} {R : Mem 64 → Prop} {k : Tup Val [i32] → Expr Val Cont rs}
    (hBs : Γ.Has "asym_is_valid_bitstring" (asymIsValidBitstringSpec ro))
    (hpNe : bsPtr ≠ 0#64) (hbsLen : bs.length = cbs.len.toNat)
    (hm : (Eq (cbs.At bsPtr) ⋆ R) m) (hbr : BytesReadable ro m cbs.data bs)
    (hk : wpRoInd ro Γ Ψ Q X (k (if derBitstringValid24 bs then 1#32 else 0#32, ())) m) :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64]) (bs := [i32]) "asym_is_valid_bitstring"
      (Arg.var bsPtr, ()) k) m := by
  refine wpRoInd_call_has hBs
    (fun r m' => r.1 = (if derBitstringValid24 bs then 1#32 else 0#32) ∧ m' = m) ?_
    fun ⟨r, ⟨⟩⟩ m' ⟨hr, hm'⟩ => by subst hr; subst m'; exact hk
  dsimp only [asymIsValidBitstringSpec, vals, Arg.val]
  rw [ite_eq_right hpNe]; refine ⟨cbs, R, hm, ?_⟩
  by_cases hl0 : cbs.len = 0#64
  · rw [ite_eq_left hl0]
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by rw [hbsLen, hl0]; rfl)
    subst hnil; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hl0]; exact ⟨bs, hbsLen, hbr, rfl, rfl⟩

public theorem wpRoInd_call_is_valid_der_integer24 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {inPtr : BitVec 64} {req : BitVec 32}
    {cbs : CBS} {bs : List UInt8} {R : Mem 64 → Prop} {k : Tup Val [i32] → Expr Val Cont rs}
    (hInt : Γ.Has "asym_is_valid_der_integer" (asymIsValidDerIntegerSpec ro))
    (hpNe : inPtr ≠ 0#64) (hbsLen : bs.length = cbs.len.toNat)
    (hm : (Eq (cbs.At inPtr) ⋆ R) m) (hbr : BytesReadable ro m cbs.data bs)
    (hk : wpRoInd ro Γ Ψ Q X
      (k (if derIntegerValid24 bs (decide (req ≠ 0#32)) then 1#32 else 0#32, ())) m) :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i32]) (bs := [i32]) "asym_is_valid_der_integer"
      (Arg.var inPtr, Arg.imm req, ()) k) m := by
  refine wpRoInd_call_has hInt
    (fun r m' => r.1 = (if derIntegerValid24 bs (decide (req ≠ 0#32)) then 1#32 else 0#32) ∧
      m' = m) ?_ fun ⟨r, ⟨⟩⟩ m' ⟨hr, hm'⟩ => by subst hr; subst m'; exact hk
  dsimp only [asymIsValidDerIntegerSpec, vals, Arg.val]
  rw [ite_eq_right hpNe]; refine ⟨cbs, R, hm, ?_⟩
  by_cases hl0 : cbs.len = 0#64
  · rw [ite_eq_left hl0]
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by rw [hbsLen, hl0]; rfl)
    subst hnil; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hl0]; exact ⟨bs, hbsLen, hbr, rfl, rfl⟩

public theorem wpRoInd_call_parse_uint64_sat24 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {inPtr outPtr : BitVec 64}
    {cbs : CBS} {bs : List UInt8} {R0 R : Mem 64 → Prop} {k : Tup Val [i32] → Expr Val Cont rs}
    (hParse : Γ.Has "asym_parse_der_uint64_sat" (asymParseDerUint64SatSpec ro))
    (hiNe : inPtr ≠ 0#64) (hoNe : outPtr ≠ 0#64) (hbsLen : bs.length = cbs.len.toNat)
    (hmCbs : (Eq (cbs.At inPtr) ⋆ R0) m) (hmOut : (region outPtr 8 ⋆ R) m)
    (hbr : BytesReadable ro m cbs.data bs)
    (hkNone : parseDerUint64Sat24 bs = none → wpRoInd ro Γ Ψ Q X (k (0#32, ())) m)
    (hkSome : ∀ v m', parseDerUint64Sat24 bs = some v →
      (cell64 outPtr (BitVec.ofNat 64 v) ⋆ R) m' → (∀ a, a ∈ m ↔ a ∈ m') →
      wpRoInd ro Γ Ψ Q X (k (1#32, ())) m') :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64]) (bs := [i32]) "asym_parse_der_uint64_sat"
      (Arg.var inPtr, Arg.var outPtr, ()) k) m := by
  obtain ⟨mR, hmSplit, hR⟩ := sep_exists_split (by fperm hmOut : (R ⋆ region outPtr 8) m)
  have hmEq : (region outPtr 8 ⋆ Eq mR) m := by fperm hmSplit
  let PostP : Post [i32] := fun r m' =>
    match parseDerUint64Sat24 bs with
    | none => r.1 = 0#32 ∧ m' = m
    | some v => r.1 = 1#32 ∧ (cell64 outPtr (BitVec.ofNat 64 v) ⋆ Eq mR) m'
  refine wpRoInd_call_has hParse PostP ?_ ?_
  · dsimp only [asymParseDerUint64SatSpec, vals, Arg.val]
    rw [ite_eq_right (by intro h; rcases h with h | h; exact hoNe h; exact hiNe h)]
    refine ⟨cbs, R0, hmCbs, ?_⟩
    by_cases hl0 : cbs.len = 0#64
    · rw [ite_eq_left hl0]
      have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by rw [hbsLen, hl0]; rfl)
      subst hnil; dsimp only [PostP]; simp [parseDerUint64Sat24, derIntegerValid24]
    · rw [ite_eq_right hl0]; refine ⟨bs, hbsLen, hbr, ?_⟩
      cases hP : parseDerUint64Sat24 bs with
      | none => dsimp only [PostP]; rw [hP]; exact ⟨rfl, rfl⟩
      | some v =>
        refine ⟨Eq mR, hmEq, fun m' hm' => ?_⟩
        dsimp only [PostP]; rw [hP]; exact ⟨rfl, hm'⟩
  · rintro ⟨rc, ⟨⟩⟩ m' hPost
    dsimp only [PostP] at hPost
    cases hP : parseDerUint64Sat24 bs with
    | none => rw [hP] at hPost; obtain ⟨rfl, rfl⟩ := hPost; exact hkNone hP
    | some v =>
      rw [hP] at hPost; obtain ⟨rfl, hm'Eq⟩ := hPost
      have hdom : ∀ a, a ∈ m ↔ a ∈ m' :=
        sep_eq_same_dom (fun _ _ => cell64_region_same_dom) hmEq hm'Eq
      exact hkSome v m' hP (by have h := sep_subst_eq_l (by fperm hm'Eq) hR; fperm h) hdom

#assert_std3 fromBytesBE_kP256PrimeBe
#assert_std3 webPkiRoHasBytes_readable
#assert_std3 mem_inter_ro_of_sub
#assert_std3 sep_eq_sub_dom
#assert_std3 cell8_region_same_dom
#assert_std3 cell16_region_same_dom
#assert_std3 cell32_region_same_dom
#assert_std3 region_to_cell32
#assert_std3 load_cell8_ro
#assert_std3 load_cell16_ro
#assert_std3 load_cell32_ro
#assert_std3 fbr_of_br_eq
#assert_std3 derGetTlv24_some_slice
#assert_std3 wpRoInd_call_der24_get_tlv
#assert_std3 wpRoInd_call_der24_u32_jnz
#assert_std3 wpRoInd_call_memzero
#assert_std3 wpRoInd_call_ct_memeq
#assert_std3 wpRoInd_call_oid_eq_bytes
#assert_std3 wpRoInd_call_oid_eq3_ptr
#assert_std3 wpRoInd_call_is_valid_bitstring24
#assert_std3 wpRoInd_call_is_valid_der_integer24
#assert_std3 wpRoInd_call_parse_uint64_sat24

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
