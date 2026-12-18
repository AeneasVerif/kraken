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
# FrameCalc V2.9 WP Proof for `bssl_x509_trust_anchor_from_der`

Proves `bssl_x509_trust_anchor_from_der_wp` against `bsslX509TrustAnchorFromDerSpec ro`:
parses a DER root CA via `bssl_x509_parse_cert`, requires non-empty `subject`, zeroes and
populates `BSSL_X509_TRUST_ANCHOR` (`104` B) matching `Ref.WebPki.trustAnchorFromDer`.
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

private theorem wpRoInd_sa_parsed_zero {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts : List Ty} {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m)
    (hbody : ∀ (p : BitVec 64) (m1 : Mem 64), (region p 200 ⋆ H) m1 →
      (m.inter ro.mem = ∅ → m1.inter ro.mem = ∅) →
      (webPkiNullReserved ro m → webPkiNullReserved ro m1 ∧
        ∀ off, off < 200 → p + BitVec.ofNat 64 off ≠ 0#64) →
      ∀ (done : Cont ts),
        (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p 200) m_out →
          (∀ m', H' m' → wpRoInd ro Γ Ψ Q X (k res) m') → done res m_out) →
        wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p 200) m_out ∧ Q r m')
          (fun g cs xs m_out => (X g cs xs ⋆ region p 200) m_out) (body p done) m1) :
    wpRoInd ro Γ Ψ Q X (.stackalloc 200 8 (fun p done =>
      .store (t := i64) (Arg.imm 0#64) (Arg.var p) (zeroI64Tail p 8 (body p done) 24)) k) m := by
  refine ⟨⟨by decide, ⟨2, rfl⟩, by decide⟩, fun p bs _ hlen hro_bs m_all hmall done hdone => ?_⟩
  have hA_ro : ∀ ma, bytes p bs ma → ma.inter ro.mem = ∅ := fun ma hma => by
    unfold bytes at hma; subst hma; exact hro_bs
  have hDisj0 : m.inter ro.mem = ∅ → m_all.inter ro.mem = ∅ := fun hdm => by
    obtain ⟨m1, m2, hu, _, rfl, h2⟩ := sep_iff.mp hmall
    rw [← hu]; exact mem_union_inter_empty hdm (hA_ro m2 h2)
  have hOffNe : webPkiNullReserved ro m → ∀ off, off < 200 → p + BitVec.ofNat 64 off ≠ 0#64 := by
    intro hn off hoff hz
    have hmem : (0#64 : BitVec 64) ∈ bs.At p := by
      rw [mem_At_iff]; exact ⟨off, hlen ▸ hoff, hz.symm⟩
    rcases hn with hm0 | hro0
    · obtain ⟨m1, m2, _, hd, rfl, h2⟩ := sep_iff.mp hmall
      exact mem_inter_empty_iff.mp hd 0#64 hm0 (h2 ▸ hmem)
    · exact mem_inter_empty_iff.mp hro_bs 0#64 hmem hro0
  have hm0 : (region p 200 ⋆ H) m_all :=
    bytes_to_region_sep hlen (by have h := sep_subst_eq_l hmall hm; unfold bytes at h; fperm h)
  have h0eq : p = p + BitVec.ofNat 64 0 := by simp
  rw [h0eq]
  refine wpRoInd_zero_i64_at (off := 0) (by decide) (by decide) hm0 fun m1 hm1 hd1 hn1 => ?_
  rw [← h0eq]
  refine wpRoInd_zero_i64_tail 24 8 m1 (by decide) (by decide) hm1 fun m2 hm2 hd2 hn2 => ?_
  exact hbody p m2 hm2 (fun hd => hd2 (hd1 (hDisj0 hd)))
    (fun hn => ⟨hn2 (hn1 (nullReserved_of_sep_eq hn hmall)), hOffNe hn⟩) done
    fun res m_out H' hsep hk =>
      hdone res m_out (let ⟨m', h1, h2⟩ := sep_exists_split hsep; ⟨m', h1, hk m' h2⟩)

private theorem parsed_At_is_region (rec : BSSL_X509_PARSED) (p : BitVec 64) {m : Mem 64}
    (h : Eq (rec.At p) m) : region p 200 m :=
  ⟨rec.toBytes, rec.toBytes_length, h.symm⟩

private theorem parsed_At_to_region {rec : BSSL_X509_PARSED} {p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (rec.At p) ⋆ R) m) : (region p 200 ⋆ R) m :=
  sep_mono (fun _ h => parsed_At_is_region rec p h) hm

private theorem parsed_region_same_dom {rec : BSSL_X509_PARSED} {p : BitVec 64} {m1 m2 : Mem 64}
    (h1 : region p 200 m1) (h2 : Eq (rec.At p) m2) : ∀ k, k ∈ m1 ↔ k ∈ m2 :=
  region_same_dom h1 (parsed_At_is_region rec p h2)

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

private theorem store_bytes_i8_at {p : BitVec 64} {bs : List UInt8} {off : Nat} (v : BitVec 8)
    {R : Mem 64 → Prop} {m : Mem 64} (hle : off + 1 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (Eq (bs.At p) ⋆ R) m) :
    storeOk m i8 (p + BitVec.ofNat 64 off) ∧
      (Eq ((bs.take off ++ Int.toBytes 1 v.toInt ++ bs.drop (off + 1)).At p) ⋆ R)
        (storeMem m i8 (p + BitVec.ofNat 64 off) v) := by
  rw [← byteArr_eq_At p bs hfit, byteArr_slice p bs hle] at hm
  have hmR : (region (p + BitVec.ofNat 64 off) 1 ⋆
      (byteArr p (bs.take off) ⋆
        byteArr (p + BitVec.ofNat 64 (off + 1)) (bs.drop (off + 1)) ⋆ R)) m := by
    have hlen : ((bs.drop off).take 1).length = 1 := by
      rw [List.length_take, List.length_drop]; omega
    have h1 := sep_mono (fun _ h => byteArr_to_region_len hlen (by decide) h) (by fperm hm)
    fperm h1
  obtain ⟨old, hold⟩ := region_to_cell8 hmR
  obtain ⟨hs, hm'⟩ := store_cell (t := i8) v (by decide) hold
  refine ⟨hs, ?_⟩
  have h1 : cell (t := i8) (p + BitVec.ofNat 64 off) v = byteArr (p + BitVec.ofNat 64 off)
      (Int.toBytes 1 v.toInt) := by
    rw [cell_i8_eq_bytes, byteArr_eq_bytes _ _ (by rw [Int.toBytes_length]; decide)]
  rw [h1] at hm'
  have hlen' : (Int.toBytes 1 v.toInt).length = 1 := Int.toBytes_length 1 _
  have hrep := byteArr_replace (a := p) (bs := bs) (mid := Int.toBytes 1 v.toInt) hlen' hle
  have hfit' : (bs.take off ++ Int.toBytes 1 v.toInt ++ bs.drop (off + 1)).length ≤ 2 ^ 64 := by
    simp [hlen', List.length_take, List.length_drop]; omega
  rw [← byteArr_eq_At _ _ hfit', ← hrep]; fperm hm'

private theorem store_bytes_i64_at {p : BitVec 64} {bs : List UInt8} {off : Nat} (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hle : off + 8 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (Eq (bs.At p) ⋆ R) m) :
    storeOk m i64 (p + BitVec.ofNat 64 off) ∧
      (Eq ((bs.take off ++ Int.toBytes 8 v.toInt ++ bs.drop (off + 8)).At p) ⋆ R)
        (storeMem m i64 (p + BitVec.ofNat 64 off) v) := by
  rw [← byteArr_eq_At p bs hfit, byteArr_slice p bs hle] at hm
  have hmR : (region (p + BitVec.ofNat 64 off) 8 ⋆
      (byteArr p (bs.take off) ⋆
        byteArr (p + BitVec.ofNat 64 (off + 8)) (bs.drop (off + 8)) ⋆ R)) m := by
    have hlen : ((bs.drop off).take 8).length = 8 := by
      rw [List.length_take, List.length_drop]; omega
    have h1 := sep_mono (fun _ h => byteArr_to_region_len hlen (by decide) h) (by fperm hm)
    fperm h1
  obtain ⟨old, hold⟩ := region_to_cell64 hmR
  obtain ⟨hs, hm'⟩ := store_cell64 v hold
  refine ⟨hs, ?_⟩
  have h1 : cell64 (p + BitVec.ofNat 64 off) v = byteArr (p + BitVec.ofNat 64 off)
      (Int.toBytes 8 v.toInt) := by
    rw [byteArr_eq_bytes _ _ (by rw [Int.toBytes_length]; decide)]; rfl
  rw [h1] at hm'
  have hlen' : (Int.toBytes 8 v.toInt).length = 8 := Int.toBytes_length 8 _
  have hrep := byteArr_replace (a := p) (bs := bs) (mid := Int.toBytes 8 v.toInt) hlen' hle
  have hfit' : (bs.take off ++ Int.toBytes 8 v.toInt ++ bs.drop (off + 8)).length ≤ 2 ^ 64 := by
    simp [hlen', List.length_take, List.length_drop]; omega
  rw [← byteArr_eq_At _ _ hfit', ← hrep]; fperm hm'

private theorem c0ScalarToBytes_u8 (b : BitVec 8) :
    c0ScalarToBytes 1 8 b = [UInt8.ofBitVec b] := by
  have hall : ∀ k : Fin 256,
      Int.toBytes 1 (BitVec.ofNat 8 k.1).toInt = [UInt8.ofBitVec (BitVec.ofNat 8 k.1)] := by
    decide +kernel
  have h := hall ⟨b.toNat, b.isLt⟩
  have hbe : BitVec.ofNat 8 b.toNat = b := BitVec.eq_of_toNat_eq (by simp)
  dsimp only [c0ScalarToBytes]; rwa [hbe] at h

private theorem c0ArrToBytes_u8_eq_map {n : Nat} (arr : C0Arr (BitVec 8) n) :
    c0ArrToBytes (c0ScalarToBytes 1 8) arr = arr.toList.map UInt8.ofBitVec := by
  dsimp only [c0ArrToBytes]
  induction arr.toList with
  | nil => rfl
  | cons b bs ih => simp only [List.flatMap_cons, List.map_cons, c0ScalarToBytes_u8, ih]; rfl

private def keyTypePubLen : KeyType → Nat
  | .ed25519 => 32
  | .ecdsaP256 => 65

private theorem parseSpkiMixed_pubkey_len {spki : List UInt8} {kt : KeyType} {pk : List UInt8}
    (h : parseSpkiMixed spki = some (kt, pk)) : pk.length = keyTypePubLen kt := by
  unfold parseSpkiMixed at h
  cases h1 : derGetTlv24 spki 0x30 with
  | none => simp [h1] at h
  | some p1 =>
    rcases p1 with ⟨alg, spki1⟩; simp only [h1] at h
    cases h2 : derGetTlv24 spki1 0x03 with
    | none => simp [h2] at h
    | some p2 =>
      rcases p2 with ⟨pkBits, r2⟩; simp only [h2] at h
      cases r2 with
      | cons _ _ => simp at h
      | nil =>
        cases h3 : derGetTlv24 alg 0x06 with
        | none => simp [h3] at h
        | some p3 =>
          rcases p3 with ⟨algOid, algRest⟩; simp only [h3] at h
          by_cases he : (algOid == oidEd25519) = true
          · simp only [he, ↓reduceIte] at h
            by_cases hok : (algRest.isEmpty && pkBits.length == 33 &&
                pkBits.getD 0 1 == 0) = true
            · simp only [hok, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              simp only [Bool.and_eq_true, beq_iff_eq] at hok
              simp [hok.1.2, keyTypePubLen]
            · simp only [hok, Bool.false_eq_true, ↓reduceIte] at h; cases h
          · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hc : (algOid == oidEcPublicKey) = true
            · simp only [hc, ↓reduceIte] at h
              cases h4 : derGetTlv24 algRest 0x06 with
              | none => simp [h4] at h
              | some p4 =>
                rcases p4 with ⟨curveOid, r4⟩; simp only [h4] at h
                cases r4 with
                | cons _ _ => simp at h
                | nil =>
                  by_cases hok : (curveOid == oidSecp256r1 && pkBits.length == 66 &&
                      pkBits.getD 0 1 == 0) = true
                  · simp only [hok, ↓reduceIte] at h
                    by_cases hpt : isValidP256Sec1Point (pkBits.drop 1) = true
                    · simp only [hpt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      simp only [Bool.and_eq_true, beq_iff_eq] at hok
                      simp [hok.1.2, keyTypePubLen]
                    · simp only [hpt, Bool.false_eq_true, ↓reduceIte] at h; cases h
                  · simp only [hok, Bool.false_eq_true, ↓reduceIte] at h; cases h
            · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem parseX509CertWebPki_tbs_pubkey_len
    {der outerAlg : List UInt8} {tbsOff tbsEnd : Nat} {sigAlg : KeyType} {sigRaw : List UInt8}
    {ver : Nat} {tbs1 : List UInt8} {p : ParsedX509Cert}
    (h : (match derGetTlv24 tbs1 0x02 with
      | none => none
      | some (serial, tbs2) =>
        if !derIntegerValid24 serial false then none
        else match derGetTlv24 tbs2 0x30 with
        | none => none
        | some (innerAlg, tbs3) =>
          if innerAlg != outerAlg then none
          else match derGetTlv24 tbs3 0x30 with
          | none => none
          | some (issuer, tbs4) =>
            if issuer.isEmpty || (parseDerNameRdns issuer).isNone then none
            else match derGetTlv24 tbs4 0x30 with
            | none => none
            | some (validity, tbs5) =>
              match parseDerTime14WebPki validity with
              | none => none
              | some (nb14, val1) =>
                match parseDerTime14WebPki val1 with
                | some (na14, []) =>
                  if !time14Le nb14 na14 then none
                  else match derGetTlv24 tbs5 0x30 with
                  | none => none
                  | some (subject, tbs6) =>
                    if (parseDerNameRdns subject).isNone then none
                    else match derGetTlv24 tbs6 0x30 with
                    | none => none
                    | some (spki, tbs7) =>
                      match parseSpkiMixed spki, parseV3TailWebPki tbs7 ver with
                      | some (ktype, pk), some exts =>
                        some ({ tbsDer := (der.drop tbsOff).take (tbsEnd - tbsOff)
                                sigAlg, sigRaw, version := ver, issuer
                                notBefore := nb14, notAfter := na14
                                subject, spkiKeyType := ktype, pubkey := pk, exts } :
                          ParsedX509Cert)
                      | _, _ => none
                | _ => none) = some p) :
    p.pubkey.length = keyTypePubLen p.spkiKeyType := by
  cases h7 : derGetTlv24 tbs1 0x02 with
  | none => simp only [h7] at h; cases h
  | some p7 =>
    rcases p7 with ⟨ser, tbs2⟩; simp only [h7] at h
    by_cases h7b : (!derIntegerValid24 ser false) = true
    · simp only [h7b, ↓reduceIte] at h; cases h
    simp only [h7b, Bool.false_eq_true, ↓reduceIte] at h
    cases h8 : derGetTlv24 tbs2 0x30 with
    | none => simp only [h8] at h; cases h
    | some p8 =>
      rcases p8 with ⟨ia, tbs3⟩; simp only [h8] at h
      by_cases h8b : (ia != outerAlg) = true
      · simp only [h8b, ↓reduceIte] at h; cases h
      simp only [h8b, Bool.false_eq_true, ↓reduceIte] at h
      cases h9 : derGetTlv24 tbs3 0x30 with
      | none => simp only [h9] at h; cases h
      | some p9 =>
        rcases p9 with ⟨iss, tbs4⟩; simp only [h9] at h
        by_cases h9b : (iss.isEmpty || (parseDerNameRdns iss).isNone) = true
        · simp only [h9b, ↓reduceIte] at h; cases h
        simp only [h9b, Bool.false_eq_true, ↓reduceIte] at h
        cases h10 : derGetTlv24 tbs4 0x30 with
        | none => simp only [h10] at h; cases h
        | some p10 =>
          rcases p10 with ⟨val, tbs5⟩; simp only [h10] at h
          cases h11 : parseDerTime14WebPki val with
          | none => simp only [h11] at h; cases h
          | some p11 =>
            rcases p11 with ⟨nb, val1⟩; simp only [h11] at h
            cases h12 : parseDerTime14WebPki val1 with
            | none => simp only [h12] at h; cases h
            | some p12 =>
              rcases p12 with ⟨na, r12⟩; cases r12 with
              | cons _ _ => simp only [h12] at h; cases h
              | nil =>
                simp only [h12] at h
                by_cases h12b : (!time14Le nb na) = true
                · simp only [h12b, ↓reduceIte] at h; cases h
                simp only [h12b, Bool.false_eq_true, ↓reduceIte] at h
                cases h13 : derGetTlv24 tbs5 0x30 with
                | none => simp only [h13] at h; cases h
                | some p13 =>
                  rcases p13 with ⟨subj, tbs6⟩; simp only [h13] at h
                  by_cases h13b : (parseDerNameRdns subj).isNone = true
                  · simp only [h13b, ↓reduceIte] at h; cases h
                  simp only [h13b, Bool.false_eq_true, ↓reduceIte] at h
                  cases h14 : derGetTlv24 tbs6 0x30 with
                  | none => simp only [h14] at h; cases h
                  | some p14 =>
                    rcases p14 with ⟨spki, tbs7⟩; simp only [h14] at h
                    cases h15 : parseSpkiMixed spki with
                    | none => simp only [h15] at h; cases h
                    | some p15 =>
                      rcases p15 with ⟨kt, pk⟩; simp only [h15] at h
                      cases h16 : parseV3TailWebPki tbs7 ver with
                      | none => simp only [h16] at h; cases h
                      | some exts =>
                        simp only [h16, Option.some.injEq] at h; subst h
                        exact parseSpkiMixed_pubkey_len h15

private theorem parseX509CertWebPki_ver_pubkey_len
    {der outerAlg : List UInt8} {tbsOff tbsEnd : Nat} {sigAlg : KeyType} {sigRaw : List UInt8}
    {tbs0 : List UInt8} {p : ParsedX509Cert}
    (h : (match (match tbs0 with
      | 0xa0 :: _ =>
        match derGetTlv24 tbs0 0xa0 with
        | some (verWrap, tbsRest) =>
          match derGetTlv24 verWrap 0x02 with
          | some ([v], []) => if decide (v.toNat > 2) then none else some (v.toNat, tbsRest)
          | _ => none
        | _ => none
      | _ => some (0, tbs0)) with
      | none => none
      | some (ver, tbs1) =>
        match derGetTlv24 tbs1 0x02 with
        | none => none
        | some (serial, tbs2) =>
          if !derIntegerValid24 serial false then none
          else match derGetTlv24 tbs2 0x30 with
          | none => none
          | some (innerAlg, tbs3) =>
            if innerAlg != outerAlg then none
            else match derGetTlv24 tbs3 0x30 with
            | none => none
            | some (issuer, tbs4) =>
              if issuer.isEmpty || (parseDerNameRdns issuer).isNone then none
              else match derGetTlv24 tbs4 0x30 with
              | none => none
              | some (validity, tbs5) =>
                match parseDerTime14WebPki validity with
                | none => none
                | some (nb14, val1) =>
                  match parseDerTime14WebPki val1 with
                  | some (na14, []) =>
                    if !time14Le nb14 na14 then none
                    else match derGetTlv24 tbs5 0x30 with
                    | none => none
                    | some (subject, tbs6) =>
                      if (parseDerNameRdns subject).isNone then none
                      else match derGetTlv24 tbs6 0x30 with
                      | none => none
                      | some (spki, tbs7) =>
                        match parseSpkiMixed spki, parseV3TailWebPki tbs7 ver with
                        | some (ktype, pk), some exts =>
                          some ({ tbsDer := (der.drop tbsOff).take (tbsEnd - tbsOff)
                                  sigAlg, sigRaw, version := ver, issuer
                                  notBefore := nb14, notAfter := na14
                                  subject, spkiKeyType := ktype, pubkey := pk, exts } :
                            ParsedX509Cert)
                        | _, _ => none
                  | _ => none) = some p) :
    p.pubkey.length = keyTypePubLen p.spkiKeyType := by
  cases tbs0 with
  | nil => simp [derGetTlv24] at h
  | cons b rest =>
    by_cases hb : b = 0xa0
    · subst hb
      cases hA : derGetTlv24 (0xa0 :: rest) 0xa0 with
      | none => simp only [hA] at h; cases h
      | some pA =>
        rcases pA with ⟨vw, tr⟩; simp only [hA] at h
        cases hV : derGetTlv24 vw 0x02 with
        | none => simp only [hV] at h; cases h
        | some pV =>
          rcases pV with ⟨vi, vr⟩; cases vr with
          | cons _ _ => simp only [hV] at h; cases h
          | nil =>
            rcases vi with _ | ⟨v, _ | ⟨_, _⟩⟩
            · simp only [hV] at h; cases h
            · simp only [hV] at h
              by_cases hgt : decide (v.toNat > 2) = true
              · simp only [hgt, ↓reduceIte] at h; cases h
              · simp only [hgt, Bool.false_eq_true, ↓reduceIte] at h
                exact parseX509CertWebPki_tbs_pubkey_len h
            · simp only [hV] at h; cases h
    · have hOther : (match b :: rest with
        | 0xa0 :: _ =>
          match derGetTlv24 (b :: rest) 0xa0 with
          | some (verWrap, tbsRest) =>
            match derGetTlv24 verWrap 0x02 with
            | some ([v], []) => if decide (v.toNat > 2) then none else some (v.toNat, tbsRest)
            | _ => none
          | _ => none
        | _ => some (0, b :: rest)) = some (0, b :: rest) := by
        split
        · rename_i heq; exact absurd (List.cons.inj heq).1 hb
        · rfl
      rw [hOther] at h; exact parseX509CertWebPki_tbs_pubkey_len h

private theorem parseX509CertWebPki_pubkey_len {der : List UInt8} {p : ParsedX509Cert}
    (h : parseX509CertWebPki der = some p) : p.pubkey.length = keyTypePubLen p.spkiKeyType := by
  unfold parseX509CertWebPki at h
  by_cases h0 : decide (der.length < 16) = true; · simp only [h0, ↓reduceIte] at h; cases h
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
  cases h1 : derGetTlv24 der 0x30 with
  | none => simp only [h1] at h; cases h
  | some p1 =>
    rcases p1 with ⟨cs, r1⟩; cases r1 with
    | cons _ _ => simp only [h1] at h; cases h
    | nil =>
      simp only [h1] at h
      cases h2 : derGetTlv24 cs 0x30 with
      | none => simp only [h2] at h; cases h
      | some p2 =>
        rcases p2 with ⟨tbs0, cs1⟩; simp only [h2] at h
        by_cases h2b : decide (der.length - cs1.length ≤ der.length - cs.length) = true
        · simp only [h2b, ↓reduceIte] at h; cases h
        simp only [h2b, Bool.false_eq_true, ↓reduceIte] at h
        cases h3 : derGetTlv24 cs1 0x30 with
        | none => simp only [h3] at h; cases h
        | some p3 =>
          rcases p3 with ⟨outerAlg, cs2⟩; simp only [h3] at h
          cases h4 : parseSigAlgSeq outerAlg with
          | none => simp only [h4] at h; cases h
          | some sigAlg =>
            simp only [h4] at h
            cases h5 : derGetTlv24 cs2 0x03 with
            | none => simp only [h5] at h; cases h
            | some p5 =>
              rcases p5 with ⟨sb, r5⟩; cases r5 with
              | cons _ _ => simp only [h5] at h; cases h
              | nil =>
                simp only [h5] at h
                by_cases h5b : (!derBitstringValid24 sb || sb.getD 0 1 != 0) = true
                · simp only [h5b, ↓reduceIte] at h; cases h
                simp only [h5b, Bool.false_eq_true, ↓reduceIte] at h
                cases sigAlg with
                | ed25519 =>
                  dsimp only at h
                  by_cases h6 : (!((sb.drop 1).length == 64)) = true
                  · simp only [h6, ↓reduceIte] at h; cases h
                  simp only [h6, Bool.false_eq_true, ↓reduceIte] at h
                  exact parseX509CertWebPki_ver_pubkey_len h
                | ecdsaP256 =>
                  dsimp only at h
                  by_cases h6 : (!(decide (8 ≤ (sb.drop 1).length) &&
                      decide ((sb.drop 1).length ≤ 72))) = true
                  · simp only [h6, ↓reduceIte] at h; cases h
                  simp only [h6, Bool.false_eq_true, ↓reduceIte] at h
                  exact parseX509CertWebPki_ver_pubkey_len h

private theorem parseX509CertWebPki_of_lt16 {bs : List UInt8} (hlt : bs.length < 16) :
    parseX509CertWebPki bs = none := by
  unfold parseX509CertWebPki; simp [hlt]

/-- Populate `BSSL_X509_TRUST_ANCHOR` after `bssl_memzero_u8(out, 104)` and return `1`. -/
private theorem wpRoInd_ta_populate {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {rootPtr outPtr pPtr : BitVec 64}
    {rootDer : List UInt8} {rec : BSSL_X509_PARSED} {p : ParsedX509Cert}
    {R : Mem 64 → Prop} {m : Mem 64} {dP : Cont [i32]}
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hM : ParsedCertMatches rootPtr rootDer rec p)
    (hPkLen : p.pubkey.length = keyTypePubLen p.spkiKeyType)
    (hm : (Eq ((List.replicate 104 (0 : UInt8)).At outPtr) ⋆ Eq (rec.At pPtr) ⋆ R) m)
    (hDone : ∀ (out' : BSSL_X509_TRUST_ANCHOR) (m' : Mem 64),
      TrustAnchorMatches rootPtr rootDer out'
        { keyType := p.spkiKeyType, pubkey := p.pubkey,
          subject? := some p.subject, pathlen? := p.exts.pathlen? } →
      (Eq (out'.At outPtr) ⋆ Eq (rec.At pPtr) ⋆ R) m' → dP (1#32, ()) m') :
    wpRoInd ro Γ Ψ
      (fun r m_out => ∃ m', (Eq m' ⋆ region pPtr 200) m_out ∧ Q r m')
      (fun g cs xs m_out => (X g cs xs ⋆ region pPtr 200) m_out)
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var pPtr, Arg.imm 94#64, ()) } fun a0 =>
       .load i8 (Arg.var a0.fst) fun kt =>
       .store (t := i8) (Arg.var kt) (Arg.var outPtr)
       (.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var outPtr, Arg.imm 1#64, ()) } fun a1 =>
        .let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 1#32, ()) } fun v1 =>
        .store (t := i8) (Arg.var v1.fst) (Arg.var a1.fst)
        (.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var pPtr, Arg.imm 97#64, ()) } fun a2 =>
         .load i8 (Arg.var a2.fst) fun hpl =>
         .let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var outPtr, Arg.imm 2#64, ()) } fun a3 =>
         .store (t := i8) (Arg.var hpl) (Arg.var a3.fst)
         (.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var pPtr, Arg.imm 80#64, ()) } fun a4 =>
          .load i64 (Arg.var a4.fst) fun pl =>
          .let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 8#64, ()) } fun a5 =>
          .store (t := i64) (Arg.var pl) (Arg.var a5.fst)
          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var pPtr, Arg.imm 48#64, ()) } fun a6 =>
           .load i64 (Arg.var a6.fst) fun sd =>
           .let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var outPtr, Arg.imm 16#64, ()) } fun a7 =>
           .store (t := i64) (Arg.var sd) (Arg.var a7.fst)
           (.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var pPtr, Arg.imm 56#64, ()) } fun a8 =>
            .load i64 (Arg.var a8.fst) fun sl =>
            .let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var outPtr, Arg.imm 24#64, ()) } fun a9 =>
            .store (t := i64) (Arg.var sl) (Arg.var a9.fst)
            (.group (sig := [[i64]]) (fun _ => Blocks.cons (fun kl =>
              .let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var outPtr, Arg.imm 32#64, ()) } fun d0 =>
              .let_ { sig := [i32], code := OpCode.sext 32 64,
                      args := (Arg.imm 0#32, ()) } fun z0 =>
              .let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var d0.fst, Arg.var z0.fst, ()) } fun dst =>
              .let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var pPtr, Arg.imm 132#64, ()) } fun s0 =>
              .let_ { sig := [i32], code := OpCode.sext 32 64,
                      args := (Arg.imm 0#32, ()) } fun z1 =>
              .let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var s0.fst, Arg.var z1.fst, ()) } fun src =>
              .call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
                (Arg.var dst.fst, Arg.var src.fst, Arg.var kl.fst, ()) fun _ =>
              .jump dP (Arg.imm 1#32, ())) Blocks.nil) (fun Js =>
             .let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var pPtr, Arg.imm 94#64, ()) } fun b0 =>
             .load i8 (Arg.var b0.fst) fun kt2 =>
             .let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 2#32, ()) } fun c2 =>
             .let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var kt2, ()) } fun w1 =>
             .let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var c2.fst, ()) } fun w2 =>
             .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                     args := (Arg.var w1.fst, Arg.var w2.fst, ()) } fun eq2 =>
             .jnz (Arg.var eq2.fst) (.jump Js.fst (Arg.imm 65#64, ()))
               (.jump Js.fst (Arg.imm 32#64, ())))))))))) m := by
  let ta0 : BSSL_X509_TRUST_ANCHOR := BSSL_X509_TRUST_ANCHOR.fromBytes (List.replicate 104 0)
  have hta0 : ta0.toBytes = List.replicate 104 0 :=
    BSSL_X509_TRUST_ANCHOR.toBytes_fromBytes _ (by simp)
  have hm0 : (Eq (ta0.At outPtr) ⋆ Eq (rec.At pPtr) ⋆ R) m := by
    dsimp only [BSSL_X509_TRUST_ANCHOR.At]; rw [hta0]; exact hm
  -- 1. out->key_type = p.spki_key_type
  have hLdKt : loadVal (roLoadMem ro.mem m) i8 (pPtr + 94#64) = some rec.spki_key_type :=
    load_bytes_slice_i8_ro (off := 94) (by rw [rec.toBytes_length]; decide)
      (by rw [rec.toBytes_length]; decide) rec.slice_spki_key_type (by fperm hm0)
  refine ⟨rec.spki_key_type, hLdKt, ?_⟩
  obtain ⟨hs1, hm1⟩ := store_bytes_i8_at (p := outPtr) (bs := ta0.toBytes) (off := 0)
    rec.spki_key_type (by rw [ta0.toBytes_length]; decide) (by rw [ta0.toBytes_length]; decide)
    (by fperm hm0 : (Eq (ta0.toBytes.At outPtr) ⋆ (Eq (rec.At pPtr) ⋆ R)) m)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hs1 hm1
  simp only [List.take_zero, List.nil_append, ta0.set_key_type_toBytes] at hm1
  let ta1 := ta0.set_key_type rec.spki_key_type
  refine ⟨hs1, ?_⟩
  -- 2. out->has_subject = 1
  obtain ⟨hs2, hm2⟩ := store_bytes_i8_at (p := outPtr) (bs := ta1.toBytes) (off := 1) 1#8
    (by rw [ta1.toBytes_length]; decide) (by rw [ta1.toBytes_length]; decide) hm1
  rw [ta1.set_has_subject_toBytes] at hm2
  let ta2 := ta1.set_has_subject 1#8
  refine ⟨hs2, ?_⟩
  -- 3. out->has_pathlen = p.has_pathlen
  have hLdHpl : loadVal (roLoadMem ro.mem _) i8 (pPtr + 97#64) = some rec.has_pathlen :=
    load_bytes_slice_i8_ro (off := 97) (by rw [rec.toBytes_length]; decide)
      (by rw [rec.toBytes_length]; decide) rec.slice_has_pathlen (by fperm hm2)
  refine ⟨rec.has_pathlen, hLdHpl, ?_⟩
  obtain ⟨hs3, hm3⟩ := store_bytes_i8_at (p := outPtr) (bs := ta2.toBytes) (off := 2)
    rec.has_pathlen (by rw [ta2.toBytes_length]; decide) (by rw [ta2.toBytes_length]; decide) hm2
  rw [ta2.set_has_pathlen_toBytes] at hm3
  let ta3 := ta2.set_has_pathlen rec.has_pathlen
  refine ⟨hs3, ?_⟩
  -- 4. out->pathlen = p.pathlen
  have hLdPl : loadVal (roLoadMem ro.mem _) i64 (pPtr + 80#64) = some rec.pathlen :=
    load_bytes_slice_i64_ro (off := 80) (by rw [rec.toBytes_length]; decide)
      (by rw [rec.toBytes_length]; decide) rec.slice_pathlen (by fperm hm3)
  refine ⟨rec.pathlen, hLdPl, ?_⟩
  obtain ⟨hs4, hm4⟩ := store_bytes_i64_at (p := outPtr) (bs := ta3.toBytes) (off := 8)
    rec.pathlen (by rw [ta3.toBytes_length]; decide) (by rw [ta3.toBytes_length]; decide) hm3
  rw [ta3.set_pathlen_toBytes] at hm4
  let ta4 := ta3.set_pathlen rec.pathlen
  refine ⟨hs4, ?_⟩
  -- 5. out->subject_der = p.subject.data
  have hLdSd : loadVal (roLoadMem ro.mem _) i64 (pPtr + 48#64) = some rec.subject.data :=
    load_bytes_slice_i64_ro (off := 48) (by rw [rec.toBytes_length]; decide)
      (by rw [rec.toBytes_length]; decide) rec.slice_subject_data (by fperm hm4)
  refine ⟨rec.subject.data, hLdSd, ?_⟩
  obtain ⟨hs5, hm5⟩ := store_bytes_i64_at (p := outPtr) (bs := ta4.toBytes) (off := 16)
    rec.subject.data (by rw [ta4.toBytes_length]; decide) (by rw [ta4.toBytes_length]; decide) hm4
  rw [ta4.set_subject_der_toBytes] at hm5
  let ta5 := ta4.set_subject_der rec.subject.data
  refine ⟨hs5, ?_⟩
  -- 6. out->subject_len = p.subject.len
  have hLdSl : loadVal (roLoadMem ro.mem _) i64 (pPtr + 56#64) = some rec.subject.len :=
    load_bytes_slice_i64_ro (off := 56) (by rw [rec.toBytes_length]; decide)
      (by rw [rec.toBytes_length]; decide) rec.slice_subject_len (by fperm hm5)
  refine ⟨rec.subject.len, hLdSl, ?_⟩
  obtain ⟨hs6, hm6⟩ := store_bytes_i64_at (p := outPtr) (bs := ta5.toBytes) (off := 24)
    rec.subject.len (by rw [ta5.toBytes_length]; decide) (by rw [ta5.toBytes_length]; decide) hm5
  rw [ta5.set_subject_len_toBytes] at hm6
  let ta6 := ta5.set_subject_len rec.subject.len
  refine ⟨hs6, ?_⟩
  let m6 := storeMem (storeMem (storeMem (storeMem (storeMem
    (storeMem m i8 outPtr rec.spki_key_type)
    i8 (outPtr + 1#64) 1#8) i8 (outPtr + 2#64) rec.has_pathlen) i64 (outPtr + 8#64) rec.pathlen)
    i64 (outPtr + 16#64) rec.subject.data) i64 (outPtr + 24#64) rec.subject.len
  have hm6' : (Eq (ta6.At outPtr) ⋆ Eq (rec.At pPtr) ⋆ R) m6 := by fperm hm6
  change wpRoInd ro Γ Ψ _ _ _ m6
  -- 7. klen = (p.spki_key_type == 2) ? 65 : 32; memcpy(out->pubkey, p.pubkey, klen)
  let klen : Nat := keyTypePubLen p.spkiKeyType
  refine wpRoInd_join_group (fun (kl, ()) mJ => kl = BitVec.ofNat 64 klen ∧
      (Eq (ta6.At outPtr) ⋆ Eq (rec.At pPtr) ⋆ R) mJ) ?_ ?_
  · rintro _ ⟨kl, ⟨⟩⟩ mJ ⟨rfl, hmJ⟩
    have hklLe : klen ≤ 65 := by dsimp only [klen]; cases p.spkiKeyType <;> decide
    have hpkBs : (rec.toBytes.drop 132).take klen = p.pubkey := by
      have h1 : (rec.toBytes.drop 132).take 65 = rec.pubkey.toList.map UInt8.ofBitVec := by
        rw [rec.slice_pubkey, c0ArrToBytes_u8_eq_map]
      have h2 : ((rec.toBytes.drop 132).take 65).take klen = (rec.toBytes.drop 132).take klen := by
        rw [List.take_take, Nat.min_eq_left hklLe]
      rw [← h2, h1]; dsimp only [klen]; rw [← hPkLen]
      exact hM.2.2.2.2.2.2.2.2.2.2.1
    have hSrcRam : ∀ mr, (Eq (rec.At pPtr) ⋆ R) mr →
        ∃ R', (Eq (p.pubkey.At (pPtr + 132#64)) ⋆ R') mr := fun mr hmr => by
      have h := ram_slice (p := pPtr) (bs := rec.toBytes) ⟨R, hmr⟩ (off := 132) (len := klen)
        (by rw [rec.toBytes_length]; omega) (by rw [rec.toBytes_length]; decide)
      rwa [hpkBs] at h
    -- Split ta6.toBytes at [32 .. 32+klen)
    have hta6Len : ta6.toBytes.length = 104 := ta6.toBytes_length
    have hmJ' : (region (outPtr + 32#64) klen ⋆
        (byteArr outPtr (ta6.toBytes.take 32) ⋆
          byteArr (outPtr + BitVec.ofNat 64 (32 + klen)) (ta6.toBytes.drop (32 + klen)) ⋆
          Eq (rec.At pPtr) ⋆ R)) mJ := by
      have h0 : (byteArr outPtr ta6.toBytes ⋆ (Eq (rec.At pPtr) ⋆ R)) mJ := by
        rw [byteArr_eq_At _ _ (by omega)]; fperm hmJ
      rw [byteArr_slice outPtr ta6.toBytes (off := 32) (len := klen) (by omega)] at h0
      have hml : ((ta6.toBytes.drop 32).take klen).length = klen := by
        rw [List.length_take, List.length_drop]; omega
      have h1 := sep_mono (fun _ h => byteArr_to_region_len hml (by omega) h) (by fperm h0)
      fperm h1
    have hfbSrc : WebPkiFrameBytesReadable ro mJ
        (byteArr outPtr (ta6.toBytes.take 32) ⋆
          byteArr (outPtr + BitVec.ofNat 64 (32 + klen)) (ta6.toBytes.drop (32 + klen)) ⋆
          Eq (rec.At pPtr) ⋆ R) (pPtr + 132#64) p.pubkey :=
      frameBytesReadable_weaken_R (Or.inl hSrcRam) fun _ hmr =>
        ⟨byteArr outPtr (ta6.toBytes.take 32) ⋆
          byteArr (outPtr + BitVec.ofNat 64 (32 + klen)) (ta6.toBytes.drop (32 + klen)),
          by fperm hmr⟩
    have hz64 : BitVec.signExtend 64 0#32 = 0#64 := Base.bv64_signExtend_zero
    change wpRoInd ro Γ Ψ _ _ (.call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
      (Arg.var (outPtr + 32#64 + BitVec.signExtend 64 0#32),
       Arg.var (pPtr + 132#64 + BitVec.signExtend 64 0#32),
       Arg.imm (BitVec.ofNat 64 klen), ()) fun _ => .jump dP (Arg.imm 1#32, ())) mJ
    rw [hz64, BitVec.add_zero, BitVec.add_zero]
    refine wpRoInd_call_memcpy_frame hCpy hPkLen (by omega) hmJ' hfbSrc fun m7 hm7 _ => ?_
    let tailPk : List UInt8 := (ta6.toBytes.drop (32 + klen)).take (65 - klen)
    let pk65 : List UInt8 := p.pubkey ++ tailPk
    have hpk65L : pk65.length = 65 := by
      simp [pk65, tailPk, hPkLen, List.length_take, List.length_drop, hta6Len]; omega
    let pkArr : C0Arr (BitVec 8) 65 := ⟨pk65.map UInt8.toBitVec, by simp [hpk65L]⟩
    let ta7 := ta6.set_pubkey pkArr
    have hOfTo : ∀ xs : List UInt8, (xs.map UInt8.toBitVec).map UInt8.ofBitVec = xs := fun xs => by
      rw [List.map_map]; exact List.map_id'' (fun _ => rfl) xs
    have hta7Eq : ta6.toBytes.take 32 ++ p.pubkey ++ ta6.toBytes.drop (32 + klen) =
        ta7.toBytes := by
      have hArrB : c0ArrToBytes (c0ScalarToBytes 1 8) pkArr = pk65 := by
        rw [c0ArrToBytes_u8_eq_map]; exact hOfTo pk65
      have hSplit : ta6.toBytes.drop (32 + klen) = tailPk ++ ta6.toBytes.drop 97 := by
        have h := (List.take_append_drop (65 - klen) (ta6.toBytes.drop (32 + klen))).symm
        rw [List.drop_drop, show 32 + klen + (65 - klen) = 97 by omega] at h; exact h
      dsimp only [ta7]; rw [← ta6.set_pubkey_toBytes, hArrB, hSplit]
      simp [pk65, List.append_assoc]
    have hm7' : (Eq (ta7.At outPtr) ⋆ Eq (rec.At pPtr) ⋆ R) m7 := by
      have h1 : (byteArr (outPtr + 32#64) p.pubkey ⋆
          (byteArr outPtr (ta6.toBytes.take 32) ⋆
            byteArr (outPtr + BitVec.ofNat 64 (32 + klen)) (ta6.toBytes.drop (32 + klen)) ⋆
            Eq (rec.At pPtr) ⋆ R)) m7 := by
        rw [byteArr_eq_At _ _ (by omega)]; exact hm7
      have hrep := byteArr_replace (a := outPtr) (bs := ta6.toBytes) (mid := p.pubkey)
        (off := 32) (len := klen) hPkLen (by omega)
      have h2 : (byteArr outPtr (ta6.toBytes.take 32 ++ p.pubkey ++
          ta6.toBytes.drop (32 + klen)) ⋆ (Eq (rec.At pPtr) ⋆ R)) m7 := by
        rw [← hrep]; fperm h1
      rw [hta7Eq, byteArr_eq_At _ _ (by rw [ta7.toBytes_length]; decide)] at h2
      fperm h2
    refine hDone ta7 m7 ?_ hm7'
    have hRecKt : rec.spki_key_type = keyTypeCode p.spkiKeyType := hM.2.2.2.2.2.2.1
    have hRecHpl : rec.has_pathlen = if p.exts.pathlen?.isSome then 1#8 else 0#8 :=
      hM.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hRecPl := hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨_, subjOff, _, _, _, _, hSubB, hSubD, hSubL, hSubEq⟩ :=
      hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨hRecKt, rfl, hRecHpl, hRecPl, ?_, subjOff, hSubB, hSubD, hSubL, hSubEq⟩
    change (pkArr.toList.map UInt8.ofBitVec).take p.pubkey.length = p.pubkey
    rw [show pkArr.toList.map UInt8.ofBitVec = pk65 from hOfTo pk65]
    exact List.take_left
  · intro Js hJs
    have hLdKt2 : loadVal (roLoadMem ro.mem m6) i8 (pPtr + 94#64) = some rec.spki_key_type :=
      load_bytes_slice_i8_ro (off := 94) (by rw [rec.toBytes_length]; decide)
        (by rw [rec.toBytes_length]; decide) rec.slice_spki_key_type (by fperm hm6')
    refine ⟨rec.spki_key_type, hLdKt2, ?_⟩
    have hRecKt : rec.spki_key_type = keyTypeCode p.spkiKeyType := hM.2.2.2.2.2.2.1
    cases hKt : p.spkiKeyType with
    | ed25519 =>
      have hF : (BitVec.setWidth 32 rec.spki_key_type ==
          BitVec.setWidth 32 (BitVec.setWidth 8 2#32)) = false := by
        rw [hRecKt, hKt]; decide
      exact ⟨fun ht => absurd (hF.symm.trans ht) (by decide),
        fun _ => hJs (32#64, ()) m6 ⟨by simp [klen, hKt, keyTypePubLen], hm6'⟩⟩
    | ecdsaP256 =>
      have hT : (BitVec.setWidth 32 rec.spki_key_type ==
          BitVec.setWidth 32 (BitVec.setWidth 8 2#32)) = true := by
        rw [hRecKt, hKt]; decide
      exact ⟨fun _ => hJs (65#64, ()) m6 ⟨by simp [klen, hKt, keyTypePubLen], hm6'⟩,
        fun hf => absurd (hT.symm.trans hf) (by decide)⟩

/-- Canonical FrameCalc V2.9 WP proof for `bssl_x509_trust_anchor_from_der`. -/
public theorem bssl_x509_trust_anchor_from_der_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hParse : Γ.Has "bssl_x509_parse_cert" (bsslX509ParseCertSpec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) :
    ∀ a m Q X, bsslX509TrustAnchorFromDerSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_x509_trust_anchor_from_der_body a m Q X := by
  rintro ⟨rootPtr, rootLen, outPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_x509_trust_anchor_from_der_body
  dsimp only [bsslX509TrustAnchorFromDerSpec] at hspec
  by_cases hR0 : rootPtr = 0#64
  · subst hR0; rw [ite_eq_left (Or.inl rfl)] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hR0 ?_
  by_cases hO0 : outPtr = 0#64
  · subst hO0; rw [ite_eq_left (Or.inr rfl)] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hO0 ?_
  rw [ite_eq_right (by intro h; rcases h with h | h; exact hR0 h; exact hO0 h)] at hspec
  obtain ⟨hNull0, hDisj0, rootDer, R, hRLen, hRNW, hmOut, hRfb, hMatch⟩ := hspec
  refine wpRoInd_sa_parsed_zero (H := Eq m) rfl fun pPtr m1 hm1 hDisj1 hNull1 dP hdP => ?_
  obtain ⟨hNull1', hPOffNe⟩ := hNull1 hNull0
  have hpNe : pPtr ≠ 0#64 := by simpa using hPOffNe 0 (by decide)
  have hUnw0 : ∀ m_out, (region pPtr 200 ⋆ Eq m) m_out → Q (0#32, ()) m → dP (0#32, ()) m_out :=
    fun m_out hmO hQ0 => hdP (0#32, ()) m_out (Eq m) (by fperm hmO) fun _ heq => heq ▸ hQ0
  by_cases hR16 : rootLen.ult 16#64 = true
  · have hLt16 : rootDer.length < 16 := by
      simp only [BitVec.ult, show (16#64 : BitVec 64).toNat = 16 from rfl,
        decide_eq_true_eq] at hR16; omega
    have hNone : trustAnchorFromDer rootDer = none := by
      unfold trustAnchorFromDer; rw [parseX509CertWebPki_of_lt16 hLt16]
    rw [hNone] at hMatch
    refine wpRoInd_call_has hParse (fun r m' => r.1 = 0#32 ∧ m' = m1) ?_ ?_
    · dsimp only [bsslX509ParseCertSpec, vals, Arg.val]
      rw [ite_eq_left (Or.inr (Or.inr hR16))]; exact ⟨rfl, rfl⟩
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr; subst m'
      exact wpRoInd_jnz_ne0_0 (hUnw0 m1 hm1 hMatch)
  have hRfb1 : WebPkiFrameBytesReadable ro m1 (Eq m) rootPtr rootDer :=
    fbr_of_br_eq (bytesReadable_of_frame hmOut hRfb) hDisj1
  cases hP : parseX509CertWebPki rootDer with
  | none =>
    have hNone : trustAnchorFromDer rootDer = none := by unfold trustAnchorFromDer; rw [hP]
    rw [hNone] at hMatch
    refine wpRoInd_call_has hParse (fun r m' => r.1 = 0#32 ∧ (region pPtr 200 ⋆ Eq m) m') ?_ ?_
    · dsimp only [bsslX509ParseCertSpec, vals, Arg.val]
      rw [ite_eq_right (by intro h; rcases h with h | h | h
                           · exact hR0 h
                           · exact hpNe h
                           · exact hR16 h)]
      refine ⟨hNull1', hDisj1 hDisj0, hPOffNe, rootDer, Eq m, hRLen, hRNW, hm1, hRfb1, ?_⟩
      rw [hP]; exact fun _ hm' => ⟨rfl, hm'⟩
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr
      exact wpRoInd_jnz_ne0_0 (hUnw0 m' hm' hMatch)
  | some p =>
    refine wpRoInd_call_has hParse (fun r m2 => r.1 = 1#32 ∧ ∃ rec : BSSL_X509_PARSED,
        ParsedCertMatches rootPtr rootDer rec p ∧ (Eq (rec.At pPtr) ⋆ Eq m) m2) ?_ ?_
    · dsimp only [bsslX509ParseCertSpec, vals, Arg.val]
      rw [ite_eq_right (by intro h; rcases h with h | h | h
                           · exact hR0 h
                           · exact hpNe h
                           · exact hR16 h)]
      refine ⟨hNull1', hDisj1 hDisj0, hPOffNe, rootDer, Eq m, hRLen, hRNW, hm1, hRfb1, ?_⟩
      rw [hP]; exact fun _ ⟨rec, hM, hm2⟩ => ⟨rfl, rec, hM, hm2⟩
    · rintro ⟨rc, ⟨⟩⟩ m2 ⟨hr, rec, hM, hm2⟩; subst hr
      refine wpRoInd_jnz_ne0_1 ?_
      have hLdSubL : loadVal (roLoadMem ro.mem m2) i64 (pPtr + 56#64) = some rec.subject.len :=
        load_bytes_slice_i64_ro (off := 56) (by rw [rec.toBytes_length]; decide)
          (by rw [rec.toBytes_length]; decide) rec.slice_subject_len hm2
      obtain ⟨_, subjOff, _, _, _, _, hSubB, _, hSubL, _⟩ :=
        hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hSubLt : p.subject.length < 2 ^ 64 := by have := rootLen.isLt; omega
      refine ⟨rec.subject.len, hLdSubL, ?_⟩
      by_cases hSub0 : p.subject.isEmpty = true
      · have hLen0 : p.subject.length = 0 := List.isEmpty_iff_length_eq_zero.mp hSub0
        have hEq0 : (rec.subject.len == 0#64) = true := by simp [hSubL, hLen0]
        have hNone : trustAnchorFromDer rootDer = none := by
          unfold trustAnchorFromDer; rw [hP]; simp [hSub0]
        rw [hNone] at hMatch
        exact ⟨fun _ => hUnw0 m2 (parsed_At_to_region hm2) hMatch,
          fun hf => absurd (hEq0.symm.trans hf) (by decide)⟩
      have hSubPos : p.subject.length ≠ 0 := fun h0 =>
        hSub0 (List.isEmpty_iff_length_eq_zero.mpr h0)
      have hNe0 : (rec.subject.len == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
        simp [hSubL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSubLt] at this
        exact hSubPos (by simp [this])
      refine ⟨fun ht => absurd (hNe0.symm.trans ht) (by decide), fun _ => ?_⟩
      have hTaSome : trustAnchorFromDer rootDer = some
          { keyType := p.spkiKeyType, pubkey := p.pubkey,
            subject? := some p.subject, pathlen? := p.exts.pathlen? } := by
        unfold trustAnchorFromDer; rw [hP]; simp [Bool.eq_false_iff.mpr hSub0]
      rw [hTaSome] at hMatch
      have hm2Out : (region outPtr 104 ⋆ (Eq (rec.At pPtr) ⋆ R)) m2 := by
        have h := sep_subst_eq_l (by fperm hm2) hmOut; fperm h
      refine wpRoInd_call_memzero hZero hm2Out fun m3 hm3 _ => ?_
      exact wpRoInd_ta_populate hCpy hM (parseX509CertWebPki_pubkey_len hP) (by fperm hm3)
        fun out' m' hTaM hm' =>
          hdP (1#32, ()) m' (Eq (out'.At outPtr) ⋆ R)
            (by have r := parsed_At_to_region (p := pPtr) (by fperm hm'); fperm r)
            fun mOut hmOut' => hMatch mOut ⟨out', hTaM, hmOut'⟩

#assert_std3 bssl_x509_trust_anchor_from_der_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
