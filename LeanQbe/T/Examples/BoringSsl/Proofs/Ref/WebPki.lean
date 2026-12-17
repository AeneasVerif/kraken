/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Der
public import LeanQbe.T.Examples.BoringSsl.Ref.WebPki
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.WebPkiTime
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Pure Soundness & RFC 5280 / 6125 / 4291 Proofs (`Proofs.Ref.WebPki`)

Zero-axiom (`<= std3`, `#assert_std3`, `0` sorry, `0` `public section`) mathematical proofs for
`BoringSsl.Ref.WebPki`:
1. Extended canonical ASN.1 DER TLV (`0x83`) rejection & encode/decode roundtrip.
2. RFC 5280 §7.1 canonicalized DN equivalence (`namesMatchCanon` refl/symm/trans), streaming
   cursor equivalence (`canonStream bs = normalizeDirBytesAux bs false false`), and multi-ATV RDN
   bijection soundness (`rdnListBijects_iff_perm`).
3. RFC 6125 DNS wildcard matching soundness (rejects `*.com`, partial wildcards, multi-label
   matches, embedded NUL, `*` in host; case-insensitivity).
4. Strict IPv4 & RFC 4291 IPv6 parser soundness (no leading zeros, exact 4 B / 16 B output).
5. Division-free POSIX-to-Gregorian UTC conversion (`udivremBits`, `utcTime14FromPosix`):
   validity, exact roundtrip (`posixFromTime14`), monotonicity over
   `[-62167219200, 253402300799]`, and epoch/leap-year KATs.
6. Critical extension safety (`M7A-X509-1`): rejects all critical OIDs outside `{BC, KU, SAN, EKU}`,
   never accepts critical SAN/EKU without valid parsed content, and rejects all duplicate OIDs.
7. Shortest-prefix multi-root chain verification, RFC 5280 §6.1.4(l)-(m) `max_path_length`
   self-issued invariant, and concrete mixed Ed25519 / ECDSA-P256 chain KATs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Ref.WebPki

open LeanQbe.T.Examples.BoringSsl.Ref

/-! ## 1. Extended Canonical DER TLV (`derGetTlv24`) -/

public theorem derGetTlv24_rejects_indefinite (tag : UInt8) (rest : List UInt8) :
    derGetTlv24 (tag :: 0x80 :: rest) tag = none := by
  simp [derGetTlv24]

public theorem derGetTlv24_rejects_noncanonical_81 (tag lenByte : UInt8) (rest : List UInt8)
    (h : lenByte.toNat < 0x80) :
    derGetTlv24 (tag :: 0x81 :: lenByte :: rest) tag = none := by
  simp [derGetTlv24, h]

public theorem derGetTlv24_rejects_noncanonical_82 (tag lo : UInt8) (rest : List UInt8) :
    derGetTlv24 (tag :: 0x82 :: 0x00 :: lo :: rest) tag = none := by
  have hlo : lo.toNat < 256 := lo.toBitVec.isLt
  simp [derGetTlv24, hlo]

public theorem derGetTlv24_rejects_noncanonical_83 (tag b1 b0 : UInt8) (rest : List UInt8) :
    derGetTlv24 (tag :: 0x83 :: 0x00 :: b1 :: b0 :: rest) tag = none := by
  have hb1 : b1.toNat < 256 := b1.toBitVec.isLt
  have hb0 : b0.toNat < 256 := b0.toBitVec.isLt
  have hlt : b1.toNat * 256 + b0.toNat < 65536 := by omega
  simp [derGetTlv24, hlt]

public theorem derGetTlv24_encode_roundtrip (tag : UInt8) (val rest enc : List UInt8)
    (henc : derEncodeTlv24 tag val = some enc) :
    derGetTlv24 (enc ++ rest) tag = some (val, rest) := by
  unfold derEncodeTlv24 at henc
  by_cases h1 : val.length < 0x80
  · simp only [h1, ↓reduceIte, Option.some.injEq] at henc; subst henc
    simp only [List.cons_append, derGetTlv24, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : val.length < 256), h1, List.length_append,
      show ¬ (val.length + rest.length < val.length) by omega, List.take_left, List.drop_left]
  · by_cases h2 : val.length < 256
    · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at henc; subst henc
      simp only [List.cons_append, derGetTlv24, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        show ¬ ((0x81 : UInt8).toNat < 0x80) by decide, beq_self_eq_true, UInt8.toNat_ofNat',
        Nat.mod_eq_of_lt h2, show decide (val.length < 0x80) = false from decide_eq_false h1,
        List.length_append, show decide (val.length + rest.length < val.length) = false by
          exact decide_eq_false (by omega),
        Bool.or_self, List.take_left, List.drop_left]
    · by_cases h3 : val.length < 65536
      · simp only [h1, h2, h3, ↓reduceIte, Option.some.injEq] at henc; subst henc
        have hlen : (UInt8.ofNat ((val.length / 256) % 256)).toNat * 256 +
            (UInt8.ofNat (val.length % 256)).toNat = val.length := by
          simp only [UInt8.toNat_ofNat', Nat.mod_mod]; omega
        simp only [encodeU16BE, List.cons_append, List.nil_append, derGetTlv24, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte, show ¬ ((0x82 : UInt8).toNat < 0x80) by decide,
          show ((0x82 : UInt8) == 0x81) = false by decide, beq_self_eq_true, hlen,
          show decide (val.length < 256) = false from decide_eq_false h2, List.length_append,
          show decide (val.length + rest.length < val.length) = false by
            exact decide_eq_false (by omega),
          Bool.or_self, List.take_left, List.drop_left]
      · by_cases h4 : val.length < 16777216
        · simp only [h1, h2, h3, h4, ↓reduceIte, Option.some.injEq] at henc; subst henc
          have hlen : (UInt8.ofNat ((val.length / 65536) % 256)).toNat * 65536 +
              (UInt8.ofNat ((val.length / 256) % 256)).toNat * 256 +
              (UInt8.ofNat (val.length % 256)).toNat = val.length := by
            simp only [UInt8.toNat_ofNat', Nat.mod_mod]; omega
          simp only [encodeU24BE, List.cons_append, List.nil_append, derGetTlv24, bne_self_eq_false,
            Bool.false_eq_true, ↓reduceIte, show ¬ ((0x83 : UInt8).toNat < 0x80) by decide,
            show ((0x83 : UInt8) == 0x81) = false by decide,
            show ((0x83 : UInt8) == 0x82) = false by decide, beq_self_eq_true, hlen,
            show decide (val.length < 65536) = false from decide_eq_false h3, List.length_append,
            show decide (val.length + rest.length < val.length) = false by
              exact decide_eq_false (by omega),
            Bool.or_self, List.take_left, List.drop_left]
        · simp [h1, h2, h3, h4] at henc

/-! ## 2. RFC 5280 §7.1 Canonicalized DN Equivalence & Streaming Cursor Soundness -/

/-- Canonical equivalence key of a single `NameAtv` (`none` iff normalizable tag has bad charset).
-/
@[expose] public def NameAtv.canonKey (a : NameAtv) :
    Option (List UInt8 × Sum (List UInt8) (UInt8 × List UInt8)) :=
  if isNormalizableDirTag a.vtag then
    (normalizeDirString a.val a.vtag).map fun norm => (a.oid, Sum.inl norm)
  else
    some (a.oid, Sum.inr (a.vtag, a.val))

private theorem atvMatchesCanon_iff_canonKey (a b : NameAtv) :
    atvMatchesCanon a b = true ↔ ∃ k, a.canonKey = some k ∧ b.canonKey = some k := by
  unfold atvMatchesCanon NameAtv.canonKey
  by_cases hoid : a.oid = b.oid
  · simp only [hoid, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases ha : isNormalizableDirTag a.vtag <;> cases hb : isNormalizableDirTag b.vtag
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨hv, hval⟩
        exact ⟨(b.oid, Sum.inr (b.vtag, b.val)), by simp [hv, hval], rfl⟩
      · rintro ⟨k, h1, h2⟩
        have h12 := h1.trans h2.symm
        simp only [Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq] at h12
        exact h12.2
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨hv, _⟩; rw [hv] at ha; exact absurd (ha.symm.trans hb) (by decide)
      · rintro ⟨k, h1, h2⟩; cases h1
        cases hn : normalizeDirString b.val b.vtag <;> simp [hn] at h2
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨hv, _⟩; rw [hv] at ha; exact absurd (ha.symm.trans hb) (by decide)
      · rintro ⟨k, h1, h2⟩; cases h2
        cases hn : normalizeDirString a.val a.vtag <;> simp [hn] at h1
    · simp only [Bool.and_self, ↓reduceIte]
      cases hna : normalizeDirString a.val a.vtag <;>
      cases hnb : normalizeDirString b.val b.vtag
      · simp
      · simp
      · simp
      · rename_i na nb
        simp only [beq_iff_eq, Option.map_some]
        constructor
        · intro h; subst h; exact ⟨(b.oid, Sum.inl na), rfl, rfl⟩
        · rintro ⟨k, h1, h2⟩
          have h12 := h1.trans h2.symm
          simp only [Option.some.injEq, Prod.mk.injEq, Sum.inl.injEq] at h12
          exact h12.2
  · simp only [show (a.oid != b.oid) = true from bne_iff_ne.mpr hoid, ↓reduceIte,
      Bool.false_eq_true, false_iff]
    rintro ⟨k, h1, h2⟩
    cases ha : isNormalizableDirTag a.vtag <;> cases hb : isNormalizableDirTag b.vtag <;>
      simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at h1 h2
    · have h12 := h1.trans h2.symm
      simp only [Option.some.injEq, Prod.mk.injEq] at h12; exact hoid h12.1
    · cases hnb : normalizeDirString b.val b.vtag with
      | none => simp [hnb] at h2
      | some nb =>
        simp only [hnb, Option.map_some] at h2
        have h12 := h1.trans h2.symm
        simp only [Option.some.injEq, Prod.mk.injEq] at h12; exact hoid h12.1
    · cases hna : normalizeDirString a.val a.vtag with
      | none => simp [hna] at h1
      | some na =>
        simp only [hna, Option.map_some] at h1
        have h12 := h1.trans h2.symm
        simp only [Option.some.injEq, Prod.mk.injEq] at h12; exact hoid h12.1
    · cases hna : normalizeDirString a.val a.vtag with
      | none => simp [hna] at h1
      | some na =>
        cases hnb : normalizeDirString b.val b.vtag with
        | none => simp [hnb] at h2
        | some nb =>
          simp only [hna, hnb, Option.map_some] at h1 h2
          have h12 := h1.trans h2.symm
          simp only [Option.some.injEq, Prod.mk.injEq] at h12; exact hoid h12.1

public theorem atvMatchesCanon_symm {a b : NameAtv} (h : atvMatchesCanon a b = true) :
    atvMatchesCanon b a = true := by
  rw [atvMatchesCanon_iff_canonKey] at h ⊢
  rcases h with ⟨k, ha, hb⟩; exact ⟨k, hb, ha⟩

public theorem atvMatchesCanon_trans {a b c : NameAtv}
    (hab : atvMatchesCanon a b = true) (hbc : atvMatchesCanon b c = true) :
    atvMatchesCanon a c = true := by
  rw [atvMatchesCanon_iff_canonKey] at hab hbc ⊢
  rcases hab with ⟨k1, ha, hb1⟩; rcases hbc with ⟨k2, hb2, hc⟩
  rw [hb1] at hb2; cases hb2; exact ⟨k1, ha, hc⟩

private theorem eraseFirstMatchingAtv_spec {a : NameAtv} {bs bs' : List NameAtv}
    (h : eraseFirstMatchingAtv a bs = some bs') :
    ∃ k, a.canonKey = some k ∧
      List.Perm (bs.map NameAtv.canonKey) (some k :: bs'.map NameAtv.canonKey) := by
  induction bs generalizing bs' with
  | nil => simp [eraseFirstMatchingAtv] at h
  | cons b rest ih =>
    unfold eraseFirstMatchingAtv at h
    by_cases hm : atvMatchesCanon a b = true
    · simp only [hm, ↓reduceIte, Option.some.injEq] at h; subst h
      obtain ⟨k, ha, hb⟩ := (atvMatchesCanon_iff_canonKey a b).mp hm
      exact ⟨k, ha, by simp [hb]⟩
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      cases he : eraseFirstMatchingAtv a rest with
      | none => simp [he] at h
      | some rest' =>
        simp only [he, Option.map_some, Option.some.injEq] at h; subst h
        obtain ⟨k, ha, hperm⟩ := ih he
        refine ⟨k, ha, ?_⟩
        simp only [List.map_cons]
        exact (List.Perm.cons b.canonKey hperm).trans (List.Perm.swap _ _ _)

private theorem eraseFirstMatchingAtv_of_mem {a : NameAtv} {k : _}
    (ha : a.canonKey = some k) {bs : List NameAtv} (hmem : some k ∈ bs.map NameAtv.canonKey) :
    ∃ bs', eraseFirstMatchingAtv a bs = some bs' ∧
      List.Perm (bs.map NameAtv.canonKey) (some k :: bs'.map NameAtv.canonKey) := by
  induction bs with
  | nil => simp at hmem
  | cons b rest ih =>
    simp only [List.map_cons, List.mem_cons] at hmem
    by_cases hm : atvMatchesCanon a b = true
    · obtain ⟨k', ha', hb'⟩ := (atvMatchesCanon_iff_canonKey a b).mp hm
      rw [ha] at ha'; cases ha'
      refine ⟨rest, by simp [eraseFirstMatchingAtv, hm], ?_⟩
      simp [hb']
    · have hne : b.canonKey ≠ some k := by
        intro hbk; exact hm ((atvMatchesCanon_iff_canonKey a b).mpr ⟨k, ha, hbk⟩)
      have hmem' : some k ∈ rest.map NameAtv.canonKey := by
        rcases hmem with h1 | h2
        · exact absurd h1.symm hne
        · exact h2
      obtain ⟨rest', he, hperm⟩ := ih hmem'
      refine ⟨b :: rest', by simp [eraseFirstMatchingAtv, hm, he], ?_⟩
      simp only [List.map_cons]
      exact (List.Perm.cons b.canonKey hperm).trans (List.Perm.swap _ _ _)

/-- Multi-ATV RDN bijection soundness: `rdnListBijects ra rb = true` holds iff every ATV in `ra`
has a valid canonical key and `ra.map canonKey` is a permutation (exact-multiplicity bijection) of
`rb.map canonKey` (preventing duplicate ATVs in `ra` from double-matching one ATV in `rb`). -/
public theorem rdnListBijects_iff_perm (ra rb : List NameAtv) :
    rdnListBijects ra rb = true ↔
      (∀ a ∈ ra, a.canonKey.isSome) ∧
        List.Perm (ra.map NameAtv.canonKey) (rb.map NameAtv.canonKey) := by
  induction ra generalizing rb with
  | nil =>
    cases rb with
    | nil => simp [rdnListBijects]
    | cons _ _ =>
      simp only [rdnListBijects, Bool.false_eq_true, List.not_mem_nil, false_implies,
        implies_true, List.map_nil, List.map_cons, true_and, false_iff]
      intro hp; exact absurd hp.length_eq (by simp)
  | cons a as ih =>
    constructor
    · intro h
      unfold rdnListBijects at h
      cases he : eraseFirstMatchingAtv a rb with
      | none => simp [he] at h
      | some rb' =>
        simp only [he] at h
        obtain ⟨k, ha, hpermB⟩ := eraseFirstMatchingAtv_spec he
        obtain ⟨hval, hpermTl⟩ := (ih rb').mp h
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxt
          · simp [ha]
          · exact hval x hxt
        · simp only [List.map_cons, ha]
          exact (List.Perm.cons (some k) hpermTl).trans hpermB.symm
    · rintro ⟨hval, hperm⟩
      have haSome : a.canonKey.isSome = true := hval a (List.mem_cons_self ..)
      cases ha : a.canonKey with
      | none => simp [ha] at haSome
      | some k =>
        have hmem : some k ∈ rb.map NameAtv.canonKey :=
          hperm.subset (by simp [ha])
        obtain ⟨rb', he, hpermB⟩ := eraseFirstMatchingAtv_of_mem ha hmem
        have hpermCons : List.Perm (some k :: as.map NameAtv.canonKey)
            (some k :: rb'.map NameAtv.canonKey) := by
          have h1 : List.Perm (a.canonKey :: as.map NameAtv.canonKey)
              (some k :: rb'.map NameAtv.canonKey) := hperm.trans hpermB
          rwa [ha] at h1
        have hpermTl := hpermCons.cons_inv
        unfold rdnListBijects
        rw [he]
        exact (ih rb').mpr ⟨fun x hx => hval x (List.mem_cons_of_mem a hx), hpermTl⟩

public theorem rdnListBijects_length {ra rb : List NameAtv} (h : rdnListBijects ra rb = true) :
    ra.length = rb.length := by
  have hp := ((rdnListBijects_iff_perm ra rb).mp h).2.length_eq
  simpa using hp

public theorem rdnListBijects_symm {ra rb : List NameAtv} (h : rdnListBijects ra rb = true) :
    rdnListBijects rb ra = true := by
  obtain ⟨hval, hperm⟩ := (rdnListBijects_iff_perm ra rb).mp h
  refine (rdnListBijects_iff_perm rb ra).mpr ⟨?_, hperm.symm⟩
  intro b hb
  have hmem : b.canonKey ∈ ra.map NameAtv.canonKey :=
    hperm.symm.subset (List.mem_map_of_mem hb)
  rcases List.mem_map.mp hmem with ⟨a, ha, heq⟩
  rw [← heq]; exact hval a ha

public theorem rdnListBijects_trans {ra rb rc : List NameAtv}
    (hab : rdnListBijects ra rb = true) (hbc : rdnListBijects rb rc = true) :
    rdnListBijects ra rc = true := by
  obtain ⟨hva, hp1⟩ := (rdnListBijects_iff_perm ra rb).mp hab
  obtain ⟨_, hp2⟩ := (rdnListBijects_iff_perm rb rc).mp hbc
  exact (rdnListBijects_iff_perm ra rc).mpr ⟨hva, hp1.trans hp2⟩

private theorem rdnSeqMatchesCanon_symm :
    ∀ {ra rb : List (List NameAtv)}, rdnSeqMatchesCanon ra rb = true →
      rdnSeqMatchesCanon rb ra = true
  | [], [], _ => rfl
  | r1 :: rs1, r2 :: rs2, h => by
    simp only [rdnSeqMatchesCanon, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
    rcases h with ⟨⟨⟨hl, h64⟩, hbij⟩, htl⟩
    exact ⟨⟨⟨hl.symm, hl ▸ h64⟩, rdnListBijects_symm hbij⟩, rdnSeqMatchesCanon_symm htl⟩
  | [], _ :: _, h => by simp [rdnSeqMatchesCanon] at h
  | _ :: _, [], h => by simp [rdnSeqMatchesCanon] at h

private theorem rdnSeqMatchesCanon_trans :
    ∀ {ra rb rc : List (List NameAtv)},
      rdnSeqMatchesCanon ra rb = true → rdnSeqMatchesCanon rb rc = true →
      rdnSeqMatchesCanon ra rc = true
  | [], [], [], _, _ => rfl
  | r1 :: rs1, r2 :: rs2, r3 :: rs3, h12, h23 => by
    simp only [rdnSeqMatchesCanon, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h12 h23 ⊢
    rcases h12 with ⟨⟨⟨hl1, h64⟩, hbij1⟩, htl1⟩
    rcases h23 with ⟨⟨⟨hl2, _⟩, hbij2⟩, htl2⟩
    exact ⟨⟨⟨hl1.trans hl2, h64⟩, rdnListBijects_trans hbij1 hbij2⟩,
      rdnSeqMatchesCanon_trans htl1 htl2⟩
  | [], [], _ :: _, _, h23 => by simp [rdnSeqMatchesCanon] at h23
  | [], _ :: _, _, h12, _ => by simp [rdnSeqMatchesCanon] at h12
  | _ :: _, [], _, h12, _ => by simp [rdnSeqMatchesCanon] at h12
  | _ :: _, _ :: _, [], _, h23 => by simp [rdnSeqMatchesCanon] at h23

/-- RFC 5280 §7.1 `namesMatchCanon` reflexivity on any well-formed DER Name whose RDNs have
`≤ 64` ATVs and valid DirectoryString charsets. -/
public theorem namesMatchCanon_refl (seq : List UInt8) (rdns : List (List NameAtv))
    (hp : parseDerNameRdns seq = some rdns)
    (h64 : ∀ r ∈ rdns, r.length ≤ 64 ∧ ∀ a ∈ r, isNormalizableDirTag a.vtag = true →
      checkDirCharset a.val a.vtag = true) :
    namesMatchCanon seq seq = true := by
  unfold namesMatchCanon; rw [hp]; clear hp
  induction rdns with
  | nil => rfl
  | cons r rs ih =>
    simp only [rdnSeqMatchesCanon, beq_self_eq_true, Bool.true_and, Bool.and_eq_true,
      decide_eq_true_eq]
    have hr := h64 r (List.mem_cons_self ..)
    refine ⟨⟨hr.1, (rdnListBijects_iff_perm r r).mpr ⟨?_, List.Perm.refl _⟩⟩,
      ih (fun r' hr' => h64 r' (List.mem_cons_of_mem r hr'))⟩
    intro a ha
    unfold NameAtv.canonKey
    cases ht : isNormalizableDirTag a.vtag
    · simp
    · simp [normalizeDirString, hr.2 a ha ht]

/-- RFC 5280 §7.1 `namesMatchCanon` symmetry. -/
public theorem namesMatchCanon_symm {a b : List UInt8} (h : namesMatchCanon a b = true) :
    namesMatchCanon b a = true := by
  unfold namesMatchCanon at h ⊢
  cases ha : parseDerNameRdns a <;> cases hb : parseDerNameRdns b <;> simp [ha, hb] at h ⊢
  exact rdnSeqMatchesCanon_symm h

/-- RFC 5280 §7.1 `namesMatchCanon` transitivity. -/
public theorem namesMatchCanon_trans {a b c : List UInt8}
    (hab : namesMatchCanon a b = true) (hbc : namesMatchCanon b c = true) :
    namesMatchCanon a c = true := by
  unfold namesMatchCanon at hab hbc ⊢
  cases ha : parseDerNameRdns a <;> cases hb : parseDerNameRdns b <;>
    cases hc : parseDerNameRdns c <;> simp [ha, hb, hc] at hab hbc ⊢
  exact rdnSeqMatchesCanon_trans hab hbc

/-! ### Streaming Cursor Equivalence (`canonStream bs = normalizeDirBytesAux bs false false`) -/

private theorem lt_length_of_getElem?_some {α : Type _} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : i < xs.length :=
  Nat.lt_of_not_ge fun hge => by rw [List.getElem?_eq_none hge] at h; cases h

private theorem skipSpacesFrom_bounds (bs : List UInt8) :
    ∀ fuel pos, pos ≤ bs.length → bs.length - pos ≤ fuel →
      pos ≤ skipSpacesFrom fuel bs pos ∧ skipSpacesFrom fuel bs pos ≤ bs.length ∧
      (∀ k, pos ≤ k → k < skipSpacesFrom fuel bs pos → bs[k]? = some 0x20) ∧
      bs[skipSpacesFrom fuel bs pos]? ≠ some 0x20
  | 0, pos, hle, hfuel => by
    have heq : pos = bs.length := by omega
    subst heq
    simp only [skipSpacesFrom]
    refine ⟨Nat.le_refl _, Nat.le_refl _, fun k h1 h2 => by omega, ?_⟩
    simp
  | fuel + 1, pos, hle, hfuel => by
    dsimp only [skipSpacesFrom]
    split
    · rename_i hget
      have hlt : pos < bs.length := lt_length_of_getElem?_some hget
      obtain ⟨h1, h2, hall, hne⟩ := skipSpacesFrom_bounds bs fuel (pos + 1) (by omega) (by omega)
      refine ⟨by omega, h2, ?_, hne⟩
      intro k hk1 hk2
      by_cases hkp : k = pos
      · subst hkp; exact hget
      · exact hall k (by omega) hk2
    · rename_i hne
      refine ⟨Nat.le_refl _, hle, fun k h1 h2 => by omega, fun h => hne h⟩

private theorem normalizeDirBytesAux_skip_spaces_false (bs : List UInt8) (p q : Nat)
    (h1 : p ≤ q) (h2 : q ≤ bs.length)
    (hall : ∀ k, p ≤ k → k < q → bs[k]? = some 0x20) :
    normalizeDirBytesAux (bs.drop p) false false =
      normalizeDirBytesAux (bs.drop q) false false := by
  have hdiff : ∀ d p, p + d ≤ bs.length → (∀ k, p ≤ k → k < p + d → bs[k]? = some 0x20) →
      normalizeDirBytesAux (bs.drop p) false false =
        normalizeDirBytesAux (bs.drop (p + d)) false false := by
    intro d
    induction d with
    | zero => intro p _ _; simp
    | succ d ih =>
      intro p hle hall'
      have hpLt : p < bs.length := by omega
      have hbp : bs[p]? = some 0x20 := hall' p (Nat.le_refl _) (by omega)
      have hdrop : bs.drop p = 0x20 :: bs.drop (p + 1) := by
        have hg : bs[p] = 0x20 := by
          have := List.getElem?_eq_getElem hpLt; rw [hbp] at this; exact Option.some.inj this.symm
        rw [List.drop_eq_getElem_cons hpLt, hg]
      rw [hdrop, normalizeDirBytesAux]
      simp only [beq_self_eq_true, ↓reduceIte, Bool.not_false]
      have hstep := ih (p + 1) (by omega) (fun k hk1 hk2 => hall' k (by omega) (by omega))
      rw [show p + 1 + d = p + (d + 1) by omega] at hstep
      exact hstep
  have h := hdiff (q - p) p (by omega) (fun k hk1 hk2 => hall k hk1 (by omega))
  rwa [show p + (q - p) = q by omega] at h

private theorem normalizeDirBytesAux_skip_spaces_true (bs : List UInt8) (p q : Nat)
    (pending : Bool) (h1 : p < q) (h2 : q ≤ bs.length)
    (hall : ∀ k, p ≤ k → k < q → bs[k]? = some 0x20) :
    normalizeDirBytesAux (bs.drop p) true pending =
      normalizeDirBytesAux (bs.drop q) true true := by
  have hdiff : ∀ d p pending, p + (d + 1) ≤ bs.length →
      (∀ k, p ≤ k → k < p + (d + 1) → bs[k]? = some 0x20) →
      normalizeDirBytesAux (bs.drop p) true pending =
        normalizeDirBytesAux (bs.drop (p + (d + 1))) true true := by
    intro d
    induction d with
    | zero =>
      intro p pending hle hall'
      have hpLt : p < bs.length := by omega
      have hbp : bs[p]? = some 0x20 := hall' p (Nat.le_refl _) (by omega)
      have hdrop : bs.drop p = 0x20 :: bs.drop (p + 1) := by
        have hg : bs[p] = 0x20 := by
          have := List.getElem?_eq_getElem hpLt; rw [hbp] at this; exact Option.some.inj this.symm
        rw [List.drop_eq_getElem_cons hpLt, hg]
      rw [hdrop, normalizeDirBytesAux]; simp
    | succ d ih =>
      intro p pending hle hall'
      have hpLt : p < bs.length := by omega
      have hbp : bs[p]? = some 0x20 := hall' p (Nat.le_refl _) (by omega)
      have hdrop : bs.drop p = 0x20 :: bs.drop (p + 1) := by
        have hg : bs[p] = 0x20 := by
          have := List.getElem?_eq_getElem hpLt; rw [hbp] at this; exact Option.some.inj this.symm
        rw [List.drop_eq_getElem_cons hpLt, hg]
      rw [hdrop, normalizeDirBytesAux]
      simp only [beq_self_eq_true, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      have hstep := ih (p + 1) true (by omega) (fun k hk1 hk2 => hall' k (by omega) (by omega))
      rw [show p + 1 + (d + 1) = p + (d + 1 + 1) by omega] at hstep
      exact hstep
  have h := hdiff (q - p - 1) p pending (by omega) (fun k hk1 hk2 => hall k hk1 (by omega))
  rwa [show p + (q - p - 1 + 1) = q by omega] at h

private theorem canonStreamAux_eq_normalizeDirBytesAux (bs : List UInt8) :
    ∀ fuel pos started, pos ≤ bs.length → bs.length - pos < fuel →
      canonStreamAux fuel bs pos started = normalizeDirBytesAux (bs.drop pos) started false
  | 0, pos, _, _, hfuel => by omega
  | fuel + 1, pos, started, hle, hfuel => by
    unfold canonStreamAux nextCanonByte
    cases started with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      have hbd := skipSpacesFrom_bounds bs (bs.length - pos) pos hle (Nat.le_refl _)
      generalize hp0def : skipSpacesFrom (bs.length - pos) bs pos = p0 at hbd ⊢
      obtain ⟨hpos0, hp0le, hall0, hne0⟩ := hbd
      rw [normalizeDirBytesAux_skip_spaces_false bs pos p0 hpos0 hp0le hall0]
      cases hget : bs[p0]? with
      | none =>
        have hp0eq : p0 = bs.length := by
          have := List.getElem?_eq_none_iff.mp hget; omega
        rw [hp0eq, List.drop_length]; rfl
      | some c =>
        have hcne : c ≠ 0x20 := by intro h; subst h; exact hne0 hget
        have hcbeq : (c == 0x20) = false := beq_eq_false_iff_ne.mpr hcne
        simp only [hcbeq, Bool.false_eq_true, ↓reduceIte]
        have hp0lt : p0 < bs.length := lt_length_of_getElem?_some hget
        have hdrop : bs.drop p0 = c :: bs.drop (p0 + 1) := by
          have hg : bs[p0] = c := by
            have := List.getElem?_eq_getElem hp0lt
            rw [hget] at this; exact Option.some.inj this.symm
          rw [List.drop_eq_getElem_cons hp0lt, hg]
        rw [hdrop, normalizeDirBytesAux]
        simp only [hcbeq, Bool.false_eq_true, ↓reduceIte]
        congr 1
        exact canonStreamAux_eq_normalizeDirBytesAux bs fuel (p0 + 1) true (by omega) (by omega)
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hget : bs[pos]? with
      | none =>
        have hpeq : pos = bs.length := by
          have := List.getElem?_eq_none_iff.mp hget; omega
        rw [hpeq, List.drop_length]; rfl
      | some c =>
        have hplt : pos < bs.length := lt_length_of_getElem?_some hget
        have hdrop : bs.drop pos = c :: bs.drop (pos + 1) := by
          have hg : bs[pos] = c := by
            have := List.getElem?_eq_getElem hplt
            rw [hget] at this; exact Option.some.inj this.symm
          rw [List.drop_eq_getElem_cons hplt, hg]
        by_cases hsp : c = 0x20
        · subst hsp
          simp only [beq_self_eq_true, ↓reduceIte]
          have hbd := skipSpacesFrom_bounds bs (bs.length - pos) pos hle (Nat.le_refl _)
          generalize hp1def : skipSpacesFrom (bs.length - pos) bs pos = p1 at hbd ⊢
          obtain ⟨hpos1, hp1le, hall1, hne1⟩ := hbd
          have hlt1 : pos < p1 := Nat.lt_of_le_of_ne hpos1 (fun heq => hne1 (heq ▸ hget))
          rw [normalizeDirBytesAux_skip_spaces_true bs pos p1 false hlt1 hp1le hall1]
          by_cases hge : p1 ≥ bs.length
          · simp only [hge, decide_true, ↓reduceIte]
            have hp1eq : p1 = bs.length := by omega
            rw [hp1eq, List.drop_length]; rfl
          · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hp1lt : p1 < bs.length := by omega
            have hdrop1 : bs.drop p1 = bs[p1] :: bs.drop (p1 + 1) :=
              List.drop_eq_getElem_cons hp1lt
            have hc1ne : bs[p1] ≠ 0x20 := by
              intro h; apply hne1; rw [List.getElem?_eq_getElem hp1lt, h]
            have hc1beq : (bs[p1] == 0x20) = false := beq_eq_false_iff_ne.mpr hc1ne
            rw [canonStreamAux_eq_normalizeDirBytesAux bs fuel p1 true hp1le (by omega)]
            rw [hdrop1, normalizeDirBytesAux, normalizeDirBytesAux]
            simp [hc1beq]
        · have hcbeq : (c == 0x20) = false := beq_eq_false_iff_ne.mpr hsp
          simp only [hcbeq, Bool.false_eq_true, ↓reduceIte]
          rw [hdrop, normalizeDirBytesAux]
          simp only [hcbeq, Bool.false_eq_true, ↓reduceIte]
          congr 1
          exact canonStreamAux_eq_normalizeDirBytesAux bs fuel (pos + 1) true (by omega) (by omega)

/-- Exact equivalence between the zero-heap streaming cursor (`nextCanonByte` / `canonStream`) and
the full RFC 5280 §7.1 normalized byte list (`normalizeDirBytesAux bs false false`). -/
public theorem canonStream_eq_normalizeDirBytes (bs : List UInt8) :
    canonStream bs = normalizeDirBytesAux bs false false := by
  simpa [canonStream] using
    canonStreamAux_eq_normalizeDirBytesAux bs (bs.length + 1) 0 false (Nat.zero_le _) (by omega)

/-! ## 3. RFC 6125 DNS Wildcard Matching Soundness -/

public theorem matchDnsRfc6125_rejects_nul_host (pat host : List UInt8) (h : (0 : UInt8) ∈ host) :
    matchDnsRfc6125 pat host = false := by
  unfold matchDnsRfc6125
  split
  · rfl
  · have hfalse : host.all (fun c => c != 0 && decide (c.toNat ≤ 0x7f) && c != 0x2a) = false := by
      rw [List.all_eq_false]; exact ⟨0, h, by decide⟩
    simp [hfalse]

public theorem matchDnsRfc6125_rejects_nul_pat (pat host : List UInt8) (h : (0 : UInt8) ∈ pat) :
    matchDnsRfc6125 pat host = false := by
  unfold matchDnsRfc6125
  split
  · rfl
  · split
    · rfl
    · have hfalse : pat.all (fun c => c != 0 && decide (c.toNat ≤ 0x7f)) = false := by
        rw [List.all_eq_false]; exact ⟨0, h, by decide⟩
      simp [hfalse]

public theorem matchDnsRfc6125_rejects_star_in_host (pat host : List UInt8)
    (h : (0x2a : UInt8) ∈ host) :
    matchDnsRfc6125 pat host = false := by
  unfold matchDnsRfc6125
  split
  · rfl
  · have hfalse : host.all (fun c => c != 0 && decide (c.toNat ≤ 0x7f) && c != 0x2a) = false := by
      rw [List.all_eq_false]; exact ⟨0x2a, h, by decide⟩
    simp [hfalse]

private theorem checkWildcardSuffixAux_no_star :
    ∀ (xs : List UInt8) dots lbl prev,
      checkWildcardSuffixAux xs dots lbl prev = true → (0x2a : UInt8) ∉ xs
  | [], _, _, _, _ => by simp
  | c :: rest, dots, lbl, prev, h => by
    unfold checkWildcardSuffixAux at h
    by_cases hst : c = 0x2a
    · subst hst; simp at h
    · simp only [show (c == 0x2a) = false from beq_eq_false_iff_ne.mpr hst, Bool.false_eq_true,
        ↓reduceIte] at h
      intro hmem
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact hst rfl
      · split at h
        · split at h
          · cases h
          · exact checkWildcardSuffixAux_no_star rest _ _ _ h hrest
        · split at h
          · split at h
            · cases h
            · exact checkWildcardSuffixAux_no_star rest _ _ _ h hrest
          · split at h
            · split at h
              · cases h
              · exact checkWildcardSuffixAux_no_star rest _ _ _ h hrest
            · cases h

private theorem checkWildcardSuffixAux_dot_bound :
    ∀ (xs : List UInt8) dots lbl prev,
      checkWildcardSuffixAux xs dots lbl prev = true →
      dots + xs.count 0x2e ≥ 2
  | [], dots, lbl, prev, h => by
    simp only [checkWildcardSuffixAux, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa using h.2
  | c :: rest, dots, lbl, prev, h => by
    unfold checkWildcardSuffixAux at h
    split at h
    · cases h
    · split at h
      · rename_i hdot
        have hce : c = 0x2e := beq_iff_eq.mp hdot
        subst hce
        split at h
        · cases h
        · have ih := checkWildcardSuffixAux_dot_bound rest (dots + 1) 0 0x2e h
          simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]; omega
      · rename_i hndot
        have hne : c ≠ 0x2e := fun h => by subst h; exact hndot rfl
        have hcnt : (c :: rest).count 0x2e = rest.count 0x2e := by
          rw [List.count_cons, show (c == 0x2e) = false from beq_eq_false_iff_ne.mpr hne]; simp
        rw [hcnt]
        split at h
        · split at h
          · cases h
          · exact checkWildcardSuffixAux_dot_bound rest dots (lbl + 1) c h
        · split at h
          · split at h
            · cases h
            · exact checkWildcardSuffixAux_dot_bound rest dots (lbl + 1) c h
          · cases h

/-- Partial wildcards (`f*.example.com`, `*f.example.com`, `a.*.example.com`, `*.*.example.com`)
are universally rejected: any wildcard pattern accepted by `matchDnsRfc6125` MUST start with `*.`
followed by a star-free suffix containing at least one `.`. -/
public theorem matchDnsRfc6125_wildcard_shape {pat host : List UInt8}
    (hstar : (0x2a : UInt8) ∈ pat) (hok : matchDnsRfc6125 pat host = true) :
    ∃ rest, pat = 0x2a :: 0x2e :: rest ∧ (0x2a : UInt8) ∉ rest ∧ (0x2e : UInt8) ∈ rest := by
  unfold matchDnsRfc6125 at hok
  split at hok; · cases hok
  rename_i hlenOk
  split at hok; · cases hok
  rename_i hhostOk
  split at hok; · cases hok
  rename_i hpatOk
  have hcont : pat.contains 0x2a = true := List.contains_iff_mem.mpr hstar
  simp only [hcont, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  split at hok
  · rename_i rest
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
    split at hok
    · cases hok
    · rename_i hok1
      have hwf : checkWildcardSuffixAux rest 1 0 0x2e = true := by
        cases hc : checkWildcardSuffixAux rest 1 0 0x2e <;> simp_all
      have hnoStar := checkWildcardSuffixAux_no_star rest 1 0 0x2e hwf
      have hdots := checkWildcardSuffixAux_dot_bound rest 1 0 0x2e hwf
      have hdotMem : (0x2e : UInt8) ∈ rest := by
        have hpos : 0 < rest.count 0x2e := by omega
        exact List.count_pos_iff.mp hpos
      exact ⟨rest, rfl, hnoStar, hdotMem⟩
  · cases hok

/-- RFC 6125 rejects single-label wildcard suffixes like `*.com` (any `*.tld` without a `.`). -/
public theorem matchDnsRfc6125_rejects_single_label_wildcard (tld host : List UInt8)
    (hnoDot : (0x2e : UInt8) ∉ tld) :
    matchDnsRfc6125 (0x2a :: 0x2e :: tld) host = false := by
  cases hm : matchDnsRfc6125 (0x2a :: 0x2e :: tld) host with
  | false => rfl
  | true =>
    obtain ⟨rest, heq, _, hdot⟩ := matchDnsRfc6125_wildcard_shape (by simp) hm
    cases heq; exact absurd hdot hnoDot

private theorem splitFirstDotAux_spec (host acc : List UInt8) (lbl sfx : List UInt8)
    (hacc : (0x2e : UInt8) ∉ acc) (h : splitFirstDotAux host acc = some (lbl, sfx)) :
    (0x2e : UInt8) ∉ lbl ∧ acc.reverse ++ host = lbl ++ sfx := by
  induction host generalizing acc with
  | nil => simp [splitFirstDotAux] at h
  | cons c rest ih =>
    unfold splitFirstDotAux at h
    by_cases hc : c = 0x2e
    · subst hc
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨by simpa using hacc, rfl⟩
    · simp only [show (c == 0x2e) = false from beq_eq_false_iff_ne.mpr hc, Bool.false_eq_true,
        ↓reduceIte] at h
      have hacc' : (0x2e : UInt8) ∉ c :: acc := by
        intro hm; rcases List.mem_cons.mp hm with rfl | ht
        · exact hc rfl
        · exact hacc ht
      obtain ⟨hnd, happ⟩ := ih (c :: acc) hacc' h
      refine ⟨hnd, ?_⟩
      simpa [List.reverse_cons, List.append_assoc] using happ

private theorem asciiLower_toNat (c : UInt8) :
    (asciiLower c).toNat = if 0x41 ≤ c.toNat ∧ c.toNat ≤ 0x5a then c.toNat + 0x20 else c.toNat := by
  unfold asciiLower
  by_cases h : 0x41 ≤ c.toNat ∧ c.toNat ≤ 0x5a
  · simp only [h.1, h.2, decide_true, Bool.and_self, ↓reduceIte, and_self]
    have hlt : c.toNat + 0x20 < 256 := by omega
    show (c + 0x20).toNat = c.toNat + 0x20
    rw [UInt8.toNat_add, show (0x20 : UInt8).toNat = 0x20 from rfl, Nat.mod_eq_of_lt hlt]
  · have hf : (decide (0x41 ≤ c.toNat) && decide (c.toNat ≤ 0x5a)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp [hf, h]

private theorem asciiLower_idemp (c : UInt8) : asciiLower (asciiLower c) = asciiLower c := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  simp only [UInt8.toNat_toBitVec, asciiLower_toNat]
  split
  · split <;> omega
  · rfl

private theorem uint8_beq_toNat (a b : UInt8) : (a == b) = decide (a.toNat = b.toNat) := by
  cases h : a == b
  · symm; rw [decide_eq_false_iff_not]
    intro heq
    have : a = b := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
      simp only [UInt8.toNat_toBitVec]; exact heq))
    subst this; simp at h
  · have := beq_iff_eq.mp h; subst this; simp

private theorem asciiLower_props (c : UInt8) :
    (asciiLower c == 0) = (c == 0) ∧
    decide ((asciiLower c).toNat ≤ 0x7f) = decide (c.toNat ≤ 0x7f) ∧
    (asciiLower c == 0x2a) = (c == 0x2a) ∧
    (asciiLower c == 0x2e) = (c == 0x2e) ∧
    (asciiLower c == 0x2d) = (c == 0x2d) ∧
    isAsciiAlnum (asciiLower c) = isAsciiAlnum c := by
  have h := asciiLower_toNat c
  have hlt := c.toNat_lt
  simp only [uint8_beq_toNat, isAsciiAlnum, h]
  have h0 : (0 : UInt8).toNat = 0 := rfl
  have h2a : (0x2a : UInt8).toNat = 0x2a := rfl
  have h2e : (0x2e : UInt8).toNat = 0x2e := rfl
  have h2d : (0x2d : UInt8).toNat = 0x2d := rfl
  rw [h0, h2a, h2e, h2d]
  by_cases hup : 0x41 ≤ c.toNat ∧ c.toNat ≤ 0x5a
  · simp only [hup, and_self, ↓reduceIte]
    refine ⟨by simp only [show ¬ (c.toNat + 0x20 = 0) by omega, show ¬ (c.toNat = 0) by omega,
        decide_false],
      by simp only [show c.toNat + 0x20 ≤ 0x7f by omega, show c.toNat ≤ 0x7f by omega, decide_true],
      by simp only [show ¬ (c.toNat + 0x20 = 0x2a) by omega, show ¬ (c.toNat = 0x2a) by omega,
        decide_false],
      by simp only [show ¬ (c.toNat + 0x20 = 0x2e) by omega, show ¬ (c.toNat = 0x2e) by omega,
        decide_false],
      by simp only [show ¬ (c.toNat + 0x20 = 0x2d) by omega, show ¬ (c.toNat = 0x2d) by omega,
        decide_false], ?_⟩
    have hl1 : 0x61 ≤ c.toNat + 0x20 ∧ c.toNat + 0x20 ≤ 0x7a := by omega
    simp [hl1.1, hl1.2]
  · simp [hup]

private theorem asciiEqNoCase_count_dot :
    ∀ (a b : List UInt8), asciiEqNoCase a b = true → a.count 0x2e = b.count 0x2e
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [asciiEqNoCase, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨_, _⟩, _⟩, hlow⟩, htl⟩
    have hdot : (a == 0x2e) = (b == 0x2e) := by
      have ha := (asciiLower_props a).2.2.2.1
      have hb := (asciiLower_props b).2.2.2.1
      rw [← ha, ← hb, hlow]
    have hih := asciiEqNoCase_count_dot as bs htl
    simp only [List.count_cons, hdot, hih]
  | [], _ :: _, h => by simp [asciiEqNoCase] at h
  | _ :: _, [], h => by simp [asciiEqNoCase] at h

/-- Wildcard matches ALWAYS preserve exact dot count (`*.example.com` rejects BOTH bare
`example.com` and multi-label `a.b.example.com`). -/
public theorem matchDnsRfc6125_wildcard_exact_dots {rest host : List UInt8}
    (hok : matchDnsRfc6125 (0x2a :: 0x2e :: rest) host = true) :
    host.count 0x2e = (0x2a :: 0x2e :: rest).count 0x2e := by
  unfold matchDnsRfc6125 at hok
  split at hok; · cases hok
  split at hok; · cases hok
  split at hok; · cases hok
  have hcont : (0x2a :: 0x2e :: rest).contains 0x2a = true := by simp
  simp only [hcont, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  split at hok; · cases hok
  cases hsp : splitFirstDotAux host [] with
  | none => simp [hsp] at hok
  | some p =>
    rcases p with ⟨lbl, sfx⟩
    simp only [hsp, Bool.and_eq_true] at hok
    obtain ⟨hnoDot, happ⟩ := splitFirstDotAux_spec host [] lbl sfx (by simp) hsp
    simp only [List.reverse_nil, List.nil_append] at happ
    have hcnt0 : lbl.count 0x2e = 0 := List.count_eq_zero.mpr hnoDot
    have heqSfx := asciiEqNoCase_count_dot (0x2e :: rest) sfx hok.2
    rw [happ, List.count_append, hcnt0, Nat.zero_add, ← heqSfx]
    simp

private theorem asciiEqNoCase_map_lower_left :
    ∀ a b, asciiEqNoCase (a.map asciiLower) b = asciiEqNoCase a b
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    have hp := asciiLower_props a
    simp only [List.map_cons, asciiEqNoCase, asciiLower_idemp, bne, hp.1, hp.2.1,
      asciiEqNoCase_map_lower_left as bs]

private theorem asciiEqNoCase_map_lower_right :
    ∀ a b, asciiEqNoCase a (b.map asciiLower) = asciiEqNoCase a b
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    have hp := asciiLower_props b
    simp only [List.map_cons, asciiEqNoCase, asciiLower_idemp, bne, hp.1, hp.2.1,
      asciiEqNoCase_map_lower_right as bs]

private theorem checkWildcardSuffixAux_map_lower :
    ∀ xs dots lbl prev,
      checkWildcardSuffixAux (xs.map asciiLower) dots lbl (asciiLower prev) =
        checkWildcardSuffixAux xs dots lbl prev
  | [], dots, lbl, prev => by
    have hp := asciiLower_props prev
    simp [checkWildcardSuffixAux, bne, hp.2.2.2.2.1]
  | c :: rest, dots, lbl, prev => by
    have hpc := asciiLower_props c
    have hpp := asciiLower_props prev
    simp only [List.map_cons, checkWildcardSuffixAux, hpc.2.2.1, hpc.2.2.2.1, hpc.2.2.2.2.1,
      hpc.2.2.2.2.2, hpp.2.2.2.2.1]
    split
    · rfl
    · split
      · split
        · rfl
        · exact checkWildcardSuffixAux_map_lower rest (dots + 1) 0 c
      · split
        · split
          · rfl
          · exact checkWildcardSuffixAux_map_lower rest dots (lbl + 1) c
        · split
          · split
            · rfl
            · exact checkWildcardSuffixAux_map_lower rest dots (lbl + 1) c
          · rfl

private theorem splitFirstDotAux_map_lower :
    ∀ host acc,
      splitFirstDotAux (host.map asciiLower) (acc.map asciiLower) =
        (splitFirstDotAux host acc).map (fun p => (p.1.map asciiLower, p.2.map asciiLower))
  | [], _ => rfl
  | c :: rest, acc => by
    have hp := asciiLower_props c
    simp only [List.map_cons, splitFirstDotAux, hp.2.2.2.1]
    by_cases hdot : (c == 0x2e) = true
    · have hc : c = 0x2e := beq_iff_eq.mp hdot
      subst hc
      simp [List.map_reverse, asciiLower]
    · simp only [hdot, Bool.false_eq_true, ↓reduceIte]
      exact splitFirstDotAux_map_lower rest (c :: acc)

/-- RFC 6125 case-insensitivity in target `host` (for both exact and wildcard patterns). -/
public theorem matchDnsRfc6125_host_case_insensitive (pat host : List UInt8) :
    matchDnsRfc6125 pat (host.map asciiLower) = matchDnsRfc6125 pat host := by
  unfold matchDnsRfc6125
  have hallHost : (host.map asciiLower).all
      (fun c => c != 0 && decide (c.toNat ≤ 0x7f) && c != 0x2a) =
      host.all (fun c => c != 0 && decide (c.toNat ≤ 0x7f) && c != 0x2a) := by
    rw [List.all_map]; congr 1; funext c
    have hp := asciiLower_props c; simp [Function.comp, bne, hp.1, hp.2.1, hp.2.2.1]
  simp only [List.isEmpty_map, List.length_map, hallHost]
  split; · rfl
  split; · rfl
  split; · rfl
  split
  · exact asciiEqNoCase_map_lower_right pat host
  · split
    · rename_i rest
      split; · rfl
      have hsp := splitFirstDotAux_map_lower host []
      simp only [List.map_nil] at hsp
      rw [hsp]
      cases splitFirstDotAux host [] with
      | none => rfl
      | some p =>
        rcases p with ⟨lbl, sfx⟩
        simp only [Option.map_some, List.length_map, asciiEqNoCase_map_lower_right]
        have hallLbl : (lbl.map asciiLower).all (fun c => isAsciiAlnum c || c == 0x2d) =
            lbl.all (fun c => isAsciiAlnum c || c == 0x2d) := by
          rw [List.all_map]; congr 1; funext c
          have hp := asciiLower_props c; simp [Function.comp, hp.2.2.2.2.1, hp.2.2.2.2.2]
        have hget0 : ((lbl.map asciiLower).getD 0 0 != 0x2d) = (lbl.getD 0 0 != 0x2d) := by
          cases lbl with
          | nil => rfl
          | cons c _ =>
            have hp := asciiLower_props c; simp [bne, hp.2.2.2.2.1]
        have hlast : ((lbl.map asciiLower).getLast? != some 0x2d) =
            (lbl.getLast? != some 0x2d) := by
          rw [List.getLast?_map]
          cases lbl.getLast? with
          | none => rfl
          | some c =>
            have hp := asciiLower_props c
            simp [bne, hp.2.2.2.2.1]
        rw [hallLbl, hget0, hlast]
    · rfl

/-- RFC 6125 case-insensitivity in certificate SAN pattern `pat`. -/
public theorem matchDnsRfc6125_pat_case_insensitive (pat host : List UInt8) :
    matchDnsRfc6125 (pat.map asciiLower) host = matchDnsRfc6125 pat host := by
  unfold matchDnsRfc6125
  have hallPat : (pat.map asciiLower).all (fun c => c != 0 && decide (c.toNat ≤ 0x7f)) =
      pat.all (fun c => c != 0 && decide (c.toNat ≤ 0x7f)) := by
    rw [List.all_map]; congr 1; funext c
    have hp := asciiLower_props c; simp [Function.comp, bne, hp.1, hp.2.1]
  have hcont : (pat.map asciiLower).contains 0x2a = pat.contains 0x2a := by
    clear hallPat
    induction pat with
    | nil => rfl
    | cons c cs ih =>
      have hp : (0x2a == asciiLower c) = (0x2a == c) := by
        have h := (asciiLower_props c).2.2.1
        rw [uint8_beq_toNat, uint8_beq_toNat] at h ⊢
        simp only [eq_comm (a := (0x2a : UInt8).toNat), h]
      simp only [List.map_cons, List.contains_cons, hp, ih]
  simp only [List.isEmpty_map, List.length_map, hallPat, hcont]
  split; · rfl
  rename_i hlenOk
  split; · rfl
  rename_i hhostOk
  split; · rfl
  rename_i hpatOk
  split
  · exact asciiEqNoCase_map_lower_left pat host
  · rename_i hhasStar
    split
    · rename_i rest' hmap
      have hpatEq : ∃ rest, pat = 0x2a :: 0x2e :: rest ∧ rest' = rest.map asciiLower := by
        cases pat with
        | nil => simp at hmap
        | cons a t1 =>
          cases t1 with
          | nil => simp at hmap
          | cons b rest =>
            simp only [List.map_cons, List.cons.injEq] at hmap
            have ha : a = 0x2a := beq_iff_eq.mp (by
              have := (asciiLower_props a).2.2.1; rw [hmap.1] at this; exact this.symm)
            have hb : b = 0x2e := beq_iff_eq.mp (by
              have := (asciiLower_props b).2.2.2.1; rw [hmap.2.1] at this; exact this.symm)
            exact ⟨rest, by rw [ha, hb], hmap.2.2.symm⟩
      rcases hpatEq with ⟨rest, rfl, rfl⟩
      have hlowDot : asciiLower 0x2e = 0x2e := rfl
      have hchk := checkWildcardSuffixAux_map_lower rest 1 0 0x2e
      rw [hlowDot] at hchk
      simp only [List.length_cons, hchk]
      split; · rfl
      cases splitFirstDotAux host [] with
      | none => rfl
      | some p =>
        rcases p with ⟨lbl, sfx⟩
        dsimp only
        have heq : asciiEqNoCase (0x2e :: rest.map asciiLower) sfx =
            asciiEqNoCase (0x2e :: rest) sfx := by
          have := asciiEqNoCase_map_lower_left (0x2e :: rest) sfx
          simpa [List.map_cons, hlowDot] using this
        rw [heq]
    · rename_i hnotMap
      split
      · rename_i rest
        exact absurd (by simp [asciiLower]) (hnotMap (rest.map asciiLower))
      · rfl

/-! ## 4. Strict IPv4 & RFC 4291 IPv6 Parser Soundness -/

public theorem parseIpv4Octet_rejects_leading_zero (bs : List UInt8)
    (hlen : bs.length > 1) (h0 : bs.getD 0 0 = 0x30) :
    parseIpv4Octet bs = none := by
  unfold parseIpv4Octet
  split
  · rfl
  · simp only [hlen, decide_true, h0, beq_self_eq_true, Bool.and_self, ↓reduceIte]

public theorem parseIpv4Asc_length {bs out : List UInt8} (h : parseIpv4Asc bs = some out) :
    out.length = 4 := by
  unfold parseIpv4Asc at h
  split at h; · cases h
  cases hsp : splitByteAux 0x2e bs [] with
  | nil => simp [hsp] at h
  | cons p0 r0 =>
    cases r0 with
    | nil => simp [hsp] at h
    | cons p1 r1 =>
      cases r1 with
      | nil => simp [hsp] at h
      | cons p2 r2 =>
        cases r2 with
        | nil => simp [hsp] at h
        | cons p3 r3 =>
          cases r3 with
          | cons _ _ => simp [hsp] at h
          | nil =>
            simp only [hsp] at h
            cases h0 : parseIpv4Octet p0 <;> cases h1 : parseIpv4Octet p1 <;>
              cases h2 : parseIpv4Octet p2 <;> cases h3 : parseIpv4Octet p3 <;>
              simp [h0, h1, h2, h3] at h
            subst h; rfl

public theorem parseIpv4Asc_rejects_leading_zero_octet {bs out : List UInt8}
    (h : parseIpv4Asc bs = some out) :
    ∀ p ∈ splitByteAux 0x2e bs [], p.length > 1 → p.getD 0 0 ≠ 0x30 := by
  unfold parseIpv4Asc at h
  split at h; · cases h
  cases hsp : splitByteAux 0x2e bs [] with
  | nil => simp [hsp] at h
  | cons p0 r0 =>
    cases r0 with
    | nil => simp [hsp] at h
    | cons p1 r1 =>
      cases r1 with
      | nil => simp [hsp] at h
      | cons p2 r2 =>
        cases r2 with
        | nil => simp [hsp] at h
        | cons p3 r3 =>
          cases r3 with
          | cons _ _ => simp [hsp] at h
          | nil =>
            simp only [hsp] at h
            cases h0 : parseIpv4Octet p0 <;> cases h1 : parseIpv4Octet p1 <;>
              cases h2 : parseIpv4Octet p2 <;> cases h3 : parseIpv4Octet p3 <;>
              simp [h0, h1, h2, h3] at h
            intro p hp hlen hz
            have hnone := parseIpv4Octet_rejects_leading_zero p hlen hz
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl <;> simp_all

public theorem parseIpv6Asc_length {bs out : List UInt8} (h : parseIpv6Asc bs = some out) :
    out.length = 16 := by
  unfold parseIpv6Asc at h
  split at h; · cases h
  cases hdc : splitDoubleColonAux bs.length bs [] with
  | none => simp [hdc] at h
  | some m =>
    cases m with
    | none =>
      simp only [hdc] at h
      split at h; · cases h
      cases hs : parseIpv6Side (splitByteAux 0x3a bs []) true with
      | none => simp [hs] at h
      | some o =>
        simp only [hs] at h
        split at h
        · rename_i hl; cases h; exact beq_iff_eq.mp hl
        · cases h
    | some lr =>
      rcases lr with ⟨lhs, rhs⟩
      simp only [hdc] at h
      split at h; · cases h
      split at h
      · rename_i lb rb _ _
        split at h
        · rename_i hlt16
          have hlt' : lb.length + rb.length < 16 := of_decide_eq_true hlt16
          cases h; simp only [List.length_append, List.length_replicate]; omega
        · cases h
      · cases h

public theorem parseIpv6Asc_rejects_triple_colon (rest : List UInt8) :
    parseIpv6Asc (0x3a :: 0x3a :: 0x3a :: rest) = none := by
  unfold parseIpv6Asc
  split
  · rfl
  · simp [splitDoubleColonAux]

public theorem ip_parser_kats :
    parseIpv4Asc (strBytes "127.0.0.1") = some [127, 0, 0, 1] ∧
    parseIpv4Asc (strBytes "0.0.0.0") = some [0, 0, 0, 0] ∧
    parseIpv4Asc (strBytes "255.255.255.255") = some [255, 255, 255, 255] ∧
    parseIpv4Asc (strBytes "01.2.3.4") = none ∧
    parseIpv4Asc (strBytes "1.02.3.4") = none ∧
    parseIpv4Asc (strBytes "256.0.0.1") = none ∧
    parseIpv6Asc (strBytes "::") = some (List.replicate 16 0) ∧
    parseIpv6Asc (strBytes "::1") = some (List.replicate 15 0 ++ [1]) ∧
    parseIpv6Asc (strBytes "2001:db8::1") =
      some [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] ∧
    parseIpv6Asc (strBytes "::ffff:192.0.2.1") =
      some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff, 192, 0, 2, 1] ∧
    parseIpv6Asc (strBytes "1::2::3") = none ∧
    parseIpv6Asc (strBytes "1:2:3:4:5:6::7:8") = none := by
  decide

/-! ## 6. Critical Extension Safety Theorem (`M7A-X509-1`) -/

/-- Pure structural decoder of an X.509 v3 `Extensions` body into `(oid, isCritical, extVal)`
triples (independent of extension semantics, for stating universal safety invariants). -/
@[expose] public def decodeV3ExtTriples :
    Nat → List UInt8 → Option (List (List UInt8 × Bool × List UInt8))
  | 0, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bs =>
    if bs.isEmpty then some []
    else match derGetTlv24 bs 0x30 with
    | none => none
    | some (ext0, restExts) =>
      match derGetTlv24 ext0 0x06 with
      | none => none
      | some (oid, ext1) =>
        if oid.isEmpty then none
        else
          let critStep : Option (Bool × List UInt8) :=
            match ext1 with
            | 0x01 :: _ =>
              match derGetTlv24 ext1 0x01 with
              | some ([0xff], r) => some (true, r)
              | some ([0x00], r) => some (false, r)
              | _ => none
            | _ => some (false, ext1)
          match critStep with
          | none => none
          | some (crit, ext2) =>
            match derGetTlv24 ext2 0x04 with
            | some (val, []) =>
              (decodeV3ExtTriples fuel restExts).map fun tl => (oid, crit, val) :: tl
            | _ => none

/-- Supported critical extension OID set (`BasicConstraints`, `KeyUsage`, `SAN`, `EKU`). -/
private def supportedCritOids : List (List UInt8) :=
  [oidExtBasicConstraints, oidExtKeyUsage, oidExtSubjectAltName, oidExtExtendedKeyUsage]

/-- Universal `M7A-X509-1` safety theorem for `parseV3ExtListWebPki`:
Whenever `parseV3ExtListWebPki fuel bs seen st = some st'`, `bs` decodes to a list of extension
entries `entries` such that:
1. No OID in `entries` appears in `seen`, and all OIDs in `entries` are pairwise distinct (`Nodup`);
2. Every critical extension has `oid ∈ {BasicConstraints, KeyUsage, SAN, EKU}`;
3. Any SAN entry has `parseSanExt val = some _` and forces `st'.san?.isSome = true` (and
   `st'.sanCritical = crit`);
4. Any EKU entry has `parseEkuExt val = some _` and forces `st'.eku?.isSome = true`. -/
private theorem parseV3ExtListWebPki_safety_aux :
    ∀ fuel bs seen st st',
      parseV3ExtListWebPki fuel bs seen st = some st' →
      (oidExtSubjectAltName ∈ seen → st.san?.isSome = true) →
      (oidExtExtendedKeyUsage ∈ seen → st.eku?.isSome = true) →
      ∃ entries, decodeV3ExtTriples fuel bs = some entries ∧
        (entries.map Prod.fst).Nodup ∧
        (∀ e ∈ entries, e.1 ∉ seen) ∧
        (∀ e ∈ entries, e.2.1 = true → e.1 ∈ supportedCritOids) ∧
        (∀ e ∈ entries, e.1 = oidExtSubjectAltName →
          (parseSanExt e.2.2).isSome = true ∧ st'.san?.isSome = true ∧ st'.sanCritical = e.2.1) ∧
        (∀ e ∈ entries, e.1 = oidExtExtendedKeyUsage →
          (parseEkuExt e.2.2).isSome = true ∧ st'.eku?.isSome = true) ∧
        (oidExtSubjectAltName ∈ seen → st'.san? = st.san? ∧ st'.sanCritical = st.sanCritical) ∧
        (oidExtExtendedKeyUsage ∈ seen → st'.eku? = st.eku?)
  | 0, [], _, st, st', h, _, _ => by
    cases h
    exact ⟨[], rfl, List.nodup_nil, by simp, by simp, by simp, by simp, fun _ => ⟨rfl, rfl⟩,
      fun _ => rfl⟩
  | 0, _ :: _, _, _, _, h, _, _ => by cases h
  | fuel + 1, bs, seen, st, st', h, hSanSeen, hEkuSeen => by
    unfold parseV3ExtListWebPki at h
    unfold decodeV3ExtTriples
    split at h
    · rename_i hemp
      cases h
      exact ⟨[], by simp [hemp], List.nodup_nil, by simp, by simp, by simp, by simp,
        fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    · rename_i hne
      rw [ite_eq_right hne]
      cases h1 : derGetTlv24 bs 0x30 with
      | none => simp [h1] at h
      | some p1 =>
        rcases p1 with ⟨ext0, restExts⟩
        simp only [h1] at h ⊢
        cases h2 : derGetTlv24 ext0 0x06 with
        | none => simp [h2] at h
        | some p2 =>
          rcases p2 with ⟨oid, ext1⟩
          simp only [h2] at h ⊢
          by_cases hbadOid : (oid.isEmpty || seen.contains oid) = true
          · rw [ite_eq_left hbadOid] at h; cases h
          · rw [ite_eq_right hbadOid] at h
            simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hbadOid
            have hoidNe : oid.isEmpty = false := hbadOid.1
            have hnotSeen : oid ∉ seen := by
              intro hm; exact absurd (List.contains_iff_mem.mpr hm) (by rw [hbadOid.2]; decide)
            simp only [hoidNe, Bool.false_eq_true, ↓reduceIte]
            have hstepCore : ∀ (crit : Bool) (ext2 : List UInt8),
                (match derGetTlv24 ext2 0x04 with
                 | some (val, []) =>
                   let seen' := oid :: seen
                   if oid == oidExtBasicConstraints then
                     match derGetTlv24 val 0x30 with
                     | some (bc0, []) =>
                       let caStep : Option (Bool × List UInt8) :=
                         match bc0 with
                         | 0x01 :: _ =>
                           match derGetTlv24 bc0 0x01 with
                           | some ([0xff], r) => some (true, r)
                           | some ([0x00], r) => some (false, r)
                           | _ => none
                         | _ => some (false, bc0)
                       match caStep with
                       | none => none
                       | some (ca, bc1) =>
                         if bc1.isEmpty then
                           parseV3ExtListWebPki fuel restExts seen'
                             { st with seenBc := true, bcCa := ca }
                         else if !ca then none
                         else match derGetTlv24 bc1 0x02 with
                         | some (plBs, []) =>
                           match parseDerUint64Sat24 plBs with
                           | some pl =>
                             parseV3ExtListWebPki fuel restExts seen'
                               { st with seenBc := true, bcCa := true, pathlen? := some pl }
                           | none => none
                         | _ => none
                     | _ => none
                   else if oid == oidExtKeyUsage then
                     match derGetTlv24 val 0x03 with
                     | some (kuBits, []) =>
                       if !derBitstringValid24 kuBits || decide (kuBits.length < 2) ||
                          !(kuBits.drop 1).any (· != 0) then none
                       else parseV3ExtListWebPki fuel restExts seen'
                         { st with kuByte1? := some (kuBits.getD 1 0) }
                     | _ => none
                   else if oid == oidExtSubjectAltName then
                     match parseSanExt val with
                     | some sans =>
                       parseV3ExtListWebPki fuel restExts seen'
                         { st with san? := some sans, sanCritical := crit }
                     | none => none
                   else if oid == oidExtExtendedKeyUsage then
                     match parseEkuExt val with
                     | some eku =>
                       parseV3ExtListWebPki fuel restExts seen' { st with eku? := some eku }
                     | none => none
                   else
                     if crit then none
                     else parseV3ExtListWebPki fuel restExts seen' st
                 | _ => none) = some st' →
                ∃ entries,
                  (match derGetTlv24 ext2 0x04 with
                   | some (val, []) =>
                     (decodeV3ExtTriples fuel restExts).map fun tl => (oid, crit, val) :: tl
                   | _ => none) = some entries ∧
                  (entries.map Prod.fst).Nodup ∧
                  (∀ e ∈ entries, e.1 ∉ seen) ∧
                  (∀ e ∈ entries, e.2.1 = true → e.1 ∈ supportedCritOids) ∧
                  (∀ e ∈ entries, e.1 = oidExtSubjectAltName →
                    (parseSanExt e.2.2).isSome = true ∧ st'.san?.isSome = true ∧
                    st'.sanCritical = e.2.1) ∧
                  (∀ e ∈ entries, e.1 = oidExtExtendedKeyUsage →
                    (parseEkuExt e.2.2).isSome = true ∧ st'.eku?.isSome = true) ∧
                  (oidExtSubjectAltName ∈ seen →
                    st'.san? = st.san? ∧ st'.sanCritical = st.sanCritical) ∧
                  (oidExtExtendedKeyUsage ∈ seen → st'.eku? = st.eku?) := by
              clear h
              intro crit ext2 h
              cases h3 : derGetTlv24 ext2 0x04 with
              | none => simp [h3] at h
              | some p3 =>
                rcases p3 with ⟨val, r3⟩
                cases r3 with
                | cons _ _ => simp [h3] at h
                | nil =>
                  simp only [h3] at h ⊢
                  -- Dispatch by OID and apply inductive hypothesis.
                  have hfinish : ∀ (st1 : ParsedV3Exts),
                      parseV3ExtListWebPki fuel restExts (oid :: seen) st1 = some st' →
                      (crit = true → oid ∈ supportedCritOids) →
                      (oid = oidExtSubjectAltName →
                        (parseSanExt val).isSome = true ∧ st1.san?.isSome = true ∧
                        st1.sanCritical = crit) →
                      (oid = oidExtExtendedKeyUsage →
                        (parseEkuExt val).isSome = true ∧ st1.eku?.isSome = true) →
                      (oid ≠ oidExtSubjectAltName →
                        st1.san? = st.san? ∧ st1.sanCritical = st.sanCritical) →
                      (oid ≠ oidExtExtendedKeyUsage → st1.eku? = st.eku?) →
                      ∃ entries,
                        (decodeV3ExtTriples fuel restExts).map (fun tl => (oid, crit, val) :: tl) =
                          some entries ∧
                        (entries.map Prod.fst).Nodup ∧
                        (∀ e ∈ entries, e.1 ∉ seen) ∧
                        (∀ e ∈ entries, e.2.1 = true → e.1 ∈ supportedCritOids) ∧
                        (∀ e ∈ entries, e.1 = oidExtSubjectAltName →
                          (parseSanExt e.2.2).isSome = true ∧ st'.san?.isSome = true ∧
                          st'.sanCritical = e.2.1) ∧
                        (∀ e ∈ entries, e.1 = oidExtExtendedKeyUsage →
                          (parseEkuExt e.2.2).isSome = true ∧ st'.eku?.isSome = true) ∧
                        (oidExtSubjectAltName ∈ seen →
                          st'.san? = st.san? ∧ st'.sanCritical = st.sanCritical) ∧
                        (oidExtExtendedKeyUsage ∈ seen → st'.eku? = st.eku?) := by
                    intro st1 hrec hcritOk hSan1 hEku1 hSanPres hEkuPres
                    have hSanSeen1 :
                        oidExtSubjectAltName ∈ oid :: seen → st1.san?.isSome = true := by
                      intro hm
                      rcases List.mem_cons.mp hm with heq | htl
                      · exact (hSan1 heq.symm).2.1
                      · have hneS : oid ≠ oidExtSubjectAltName := fun h' => hnotSeen (h' ▸ htl)
                        rw [(hSanPres hneS).1]; exact hSanSeen htl
                    have hEkuSeen1 :
                        oidExtExtendedKeyUsage ∈ oid :: seen → st1.eku?.isSome = true := by
                      intro hm
                      rcases List.mem_cons.mp hm with heq | htl
                      · exact (hEku1 heq.symm).2
                      · have hneE : oid ≠ oidExtExtendedKeyUsage := fun h' => hnotSeen (h' ▸ htl)
                        rw [hEkuPres hneE]; exact hEkuSeen htl
                    obtain ⟨tl, hdec, hnodup, hnotIn, hcrits, hsans, hekus, hsp, hep⟩ :=
                      parseV3ExtListWebPki_safety_aux fuel restExts (oid :: seen) st1 st' hrec
                        hSanSeen1 hEkuSeen1
                    refine ⟨(oid, crit, val) :: tl, by rw [hdec]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · simp only [List.map_cons, List.nodup_cons]
                      refine ⟨?_, hnodup⟩
                      intro hmem
                      rcases List.mem_map.mp hmem with ⟨e, he, heq⟩
                      exact hnotIn e he (by rw [heq]; exact List.mem_cons_self ..)
                    · intro e he
                      rcases List.mem_cons.mp he with rfl | htl
                      · exact hnotSeen
                      · intro hm; exact hnotIn e htl (List.mem_cons_of_mem oid hm)
                    · intro e he hcr
                      rcases List.mem_cons.mp he with rfl | htl
                      · exact hcritOk hcr
                      · exact hcrits e htl hcr
                    · intro e he hso
                      rcases List.mem_cons.mp he with rfl | htl
                      · dsimp only at hso
                        have h1 := hSan1 hso
                        have hpres := hsp (by rw [hso]; exact List.mem_cons_self ..)
                        rw [hpres.1, hpres.2]; exact h1
                      · exact hsans e htl hso
                    · intro e he heo
                      rcases List.mem_cons.mp he with rfl | htl
                      · dsimp only at heo
                        have h1 := hEku1 heo
                        have hpres := hep (by rw [heo]; exact List.mem_cons_self ..)
                        rw [hpres]; exact h1
                      · exact hekus e htl heo
                    · intro hms
                      have hneS : oid ≠ oidExtSubjectAltName := fun h' => hnotSeen (h' ▸ hms)
                      have h1 := hsp (List.mem_cons_of_mem oid hms)
                      have h2 := hSanPres hneS
                      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
                    · intro hme
                      have hneE : oid ≠ oidExtExtendedKeyUsage := fun h' => hnotSeen (h' ▸ hme)
                      exact (hep (List.mem_cons_of_mem oid hme)).trans (hEkuPres hneE)
                  by_cases hbc : (oid == oidExtBasicConstraints) = true
                  · simp only [hbc, ↓reduceIte] at h
                    have hoidEq : oid = oidExtBasicConstraints := beq_iff_eq.mp hbc
                    cases h4 : derGetTlv24 val 0x30 with
                    | none => simp [h4] at h
                    | some p4 =>
                      rcases p4 with ⟨bc0, r4⟩
                      cases r4 with
                      | cons _ _ => simp [h4] at h
                      | nil =>
                        simp only [h4] at h
                        split at h; · cases h
                        rename_i ca bc1 _
                        split at h
                        · exact hfinish _ h (fun _ => by simp [supportedCritOids, hoidEq])
                            (fun hs => by simp [hoidEq, oidExtBasicConstraints,
                              oidExtSubjectAltName] at hs)
                            (fun he => by simp [hoidEq, oidExtBasicConstraints,
                              oidExtExtendedKeyUsage] at he)
                            (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl)
                        · split at h; · cases h
                          cases h5 : derGetTlv24 bc1 0x02 with
                          | none => simp [h5] at h
                          | some p5 =>
                            rcases p5 with ⟨plBs, r5⟩
                            cases r5 with
                            | cons _ _ => simp [h5] at h
                            | nil =>
                              simp only [h5] at h
                              cases h6 : parseDerUint64Sat24 plBs with
                              | none => simp [h6] at h
                              | some pl =>
                                simp only [h6] at h
                                exact hfinish _ h (fun _ => by simp [supportedCritOids, hoidEq])
                                  (fun hs => by simp [hoidEq, oidExtBasicConstraints,
                                    oidExtSubjectAltName] at hs)
                                  (fun he => by simp [hoidEq, oidExtBasicConstraints,
                                    oidExtExtendedKeyUsage] at he)
                                  (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl)
                  · simp only [hbc, Bool.false_eq_true, ↓reduceIte] at h
                    by_cases hku : (oid == oidExtKeyUsage) = true
                    · simp only [hku, ↓reduceIte] at h
                      have hoidEq : oid = oidExtKeyUsage := beq_iff_eq.mp hku
                      cases h4 : derGetTlv24 val 0x03 with
                      | none => simp [h4] at h
                      | some p4 =>
                        rcases p4 with ⟨kuBits, r4⟩
                        cases r4 with
                        | cons _ _ => simp [h4] at h
                        | nil =>
                          simp only [h4] at h
                          split at h; · cases h
                          exact hfinish _ h (fun _ => by simp [supportedCritOids, hoidEq])
                            (fun hs => by simp [hoidEq, oidExtKeyUsage,
                              oidExtSubjectAltName] at hs)
                            (fun he => by simp [hoidEq, oidExtKeyUsage,
                              oidExtExtendedKeyUsage] at he)
                            (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl)
                    · simp only [hku, Bool.false_eq_true, ↓reduceIte] at h
                      by_cases hsan : (oid == oidExtSubjectAltName) = true
                      · simp only [hsan, ↓reduceIte] at h
                        have hoidEq : oid = oidExtSubjectAltName := beq_iff_eq.mp hsan
                        cases h4 : parseSanExt val with
                        | none => simp [h4] at h
                        | some sans =>
                          simp only [h4] at h
                          exact hfinish _ h (fun _ => by simp [supportedCritOids, hoidEq])
                            (fun _ => ⟨by simp [h4], by simp, rfl⟩)
                            (fun he => by simp [hoidEq, oidExtSubjectAltName,
                              oidExtExtendedKeyUsage] at he)
                            (fun hne => absurd hoidEq hne) (fun _ => rfl)
                      · simp only [hsan, Bool.false_eq_true, ↓reduceIte] at h
                        by_cases heku : (oid == oidExtExtendedKeyUsage) = true
                        · simp only [heku, ↓reduceIte] at h
                          have hoidEq : oid = oidExtExtendedKeyUsage := beq_iff_eq.mp heku
                          cases h4 : parseEkuExt val with
                          | none => simp [h4] at h
                          | some eku =>
                            simp only [h4] at h
                            exact hfinish _ h (fun _ => by simp [supportedCritOids, hoidEq])
                              (fun hs => by simp [hoidEq, oidExtExtendedKeyUsage,
                                oidExtSubjectAltName] at hs)
                              (fun _ => ⟨by simp [h4], by simp⟩)
                              (fun _ => ⟨rfl, rfl⟩) (fun hne => absurd hoidEq hne)
                        · simp only [heku, Bool.false_eq_true, ↓reduceIte] at h
                          by_cases hcr : crit = true
                          · simp [hcr] at h
                          · simp only [hcr] at h
                            have hneS : oid ≠ oidExtSubjectAltName := beq_eq_false_iff_ne.mp
                              (by cases hc : oid == oidExtSubjectAltName <;> simp_all)
                            have hneE : oid ≠ oidExtExtendedKeyUsage := beq_eq_false_iff_ne.mp
                              (by cases hc : oid == oidExtExtendedKeyUsage <;> simp_all)
                            exact hfinish _ h (fun hc => absurd hc hcr)
                              (fun hs => absurd hs hneS) (fun he => absurd he hneE)
                              (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl)
            cases ext1 with
            | nil => exact hstepCore false [] h
            | cons b rest =>
              by_cases hb : b = 0x01
              · subst hb
                cases htlv : derGetTlv24 (0x01 :: rest) 0x01 with
                | none => simp [htlv] at h
                | some pr =>
                  rcases pr with ⟨bs1, r⟩
                  cases bs1 with
                  | nil => simp [htlv] at h
                  | cons x xs =>
                    cases xs with
                    | cons _ _ => simp [htlv] at h
                    | nil =>
                      by_cases hx1 : x = 0xff
                      · subst hx1; simp only [htlv] at h ⊢; exact hstepCore true r h
                      · by_cases hx0 : x = 0x00
                        · subst hx0; simp only [htlv] at h ⊢; exact hstepCore false r h
                        · simp only [htlv] at h
                          split at h <;> simp_all
              · split at h
                · cases h
                · rename_i ca1 bc1 hce1
                  split at hce1
                  · simp_all
                  · cases hce1
                    split
                    · rename_i hce2
                      split at hce2
                      · simp_all
                      · cases hce2
                    · rename_i ca2 bc2 hce2
                      split at hce2
                      · simp_all
                      · cases hce2; exact hstepCore false (b :: rest) h

/-- **M7A-X509-1 Critical Extension Safety Theorem**:
`parseV3ExtListWebPki` NEVER accepts any critical OID outside `{BC, KU, SAN, EKU}`, NEVER accepts
a critical (or non-critical) SAN/EKU without validly parsing its payload into `st'`, and REJECTS
every duplicate extension OID across the entire `Extensions` sequence. -/
public theorem parseV3Extensions_critical_and_nodup_safety (extsSeq : List UInt8)
    (st' : ParsedV3Exts)
    (hok : parseV3ExtListWebPki extsSeq.length extsSeq [] {} = some st') :
    ∃ entries, decodeV3ExtTriples extsSeq.length extsSeq = some entries ∧
      (entries.map Prod.fst).Nodup ∧
      (∀ oid crit val, (oid, crit, val) ∈ entries → crit = true →
        oid = oidExtBasicConstraints ∨ oid = oidExtKeyUsage ∨
        oid = oidExtSubjectAltName ∨ oid = oidExtExtendedKeyUsage) ∧
      (∀ crit val, (oidExtSubjectAltName, crit, val) ∈ entries →
        (parseSanExt val).isSome = true ∧ st'.san?.isSome = true ∧ st'.sanCritical = crit) ∧
      (∀ crit val, (oidExtExtendedKeyUsage, crit, val) ∈ entries →
        (parseEkuExt val).isSome = true ∧ st'.eku?.isSome = true) := by
  obtain ⟨entries, hdec, hnd, _, hcrit, hsan, heku, _, _⟩ :=
    parseV3ExtListWebPki_safety_aux extsSeq.length extsSeq [] {} st' hok (by simp) (by simp)
  refine ⟨entries, hdec, hnd, ?_, ?_, ?_⟩
  · intro oid crit val hmem hcr
    have h := hcrit (oid, crit, val) hmem hcr
    simpa [supportedCritOids] using h
  · intro crit val hmem; exact hsan (oidExtSubjectAltName, crit, val) hmem rfl
  · intro crit val hmem; exact heku (oidExtExtendedKeyUsage, crit, val) hmem rfl

/-! ## 7. Shortest-Prefix Multi-Root Chain, `max_path_length` Self-Issued Invariant, & Mixed KATs -/

/-- Shortest-prefix trust-anchor search stops as soon as `pfx` reaches a trust anchor, completely
ignoring any trailing entries (in-band roots or unsupported cross-signed tails). -/
public theorem findShortestTrustedPrefixAux_ignores_tail (oracle : SigOracle)
    (anchors : List TrustAnchor) (pfx tail : List (List UInt8)) (acc : List ParsedX509Cert)
    (res : List ParsedX509Cert × TrustAnchor)
    (h : findShortestTrustedPrefixAux oracle anchors pfx acc = .ok res) :
    findShortestTrustedPrefixAux oracle anchors (pfx ++ tail) acc = .ok res := by
  induction pfx generalizing acc with
  | nil => simp [findShortestTrustedPrefixAux] at h
  | cons der rest ih =>
    simp only [List.cons_append, findShortestTrustedPrefixAux] at h ⊢
    cases hp : parseX509CertWebPki der with
    | none => simp [hp] at h
    | some p =>
      simp only [hp] at h ⊢
      cases ha : findIssuerAnchor oracle anchors p with
      | some a => simpa [ha] using h
      | none => simp only [ha] at h ⊢; exact ih (p :: acc) h

/-- Chain verification with an in-band root or cross-signed tail produces the exact same result as
verifying the shortest anchored prefix alone (within the 16-entry TLS cap). -/
public theorem verifyWebPkiCertChain_ignores_inband_tail (oracle : SigOracle) (cfg : VerifyConfig)
    (pfx tail : List (List UInt8)) (res : List ParsedX509Cert × TrustAnchor)
    (hne : pfx ≠ []) (hlen : (pfx ++ tail).length ≤ 16) (hanc : cfg.anchors ≠ [])
    (hpref : findShortestTrustedPrefixAux oracle cfg.anchors pfx [] = .ok res) :
    verifyWebPkiCertChain oracle cfg (pfx ++ tail) = verifyWebPkiCertChain oracle cfg pfx := by
  have h1 : pfx.isEmpty = false := by cases pfx with | nil => exact absurd rfl hne | cons _ _ => rfl
  have h2 : (pfx ++ tail).isEmpty = false := by
    cases pfx with | nil => exact absurd rfl hne | cons _ _ => rfl
  have h3 : cfg.anchors.isEmpty = false := by
    cases h : cfg.anchors with
    | nil => exact absurd h hanc
    | cons _ _ => rfl
  have hpLen : pfx.length ≤ 16 := by simp at hlen; omega
  unfold verifyWebPkiCertChain
  simp only [h1, h2, h3, show ¬ (pfx.length > 16) by omega,
    show ¬ ((pfx ++ tail).length > 16) by omega, decide_false, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, hpref, findShortestTrustedPrefixAux_ignores_tail oracle cfg.anchors pfx tail [] res
      hpref]

/-- RFC 5280 §6.1.4(l): a non-self-issued intermediate CA MUST fail when `maxPathLen = 0`. -/
public theorem walkPathTopDown_non_self_issued_zero_rejects (oracle : SigOracle)
    (cfg : VerifyConfig) (c : ParsedX509Cert) (cNext : ParsedX509Cert)
    (rest : List ParsedX509Cert) (wkType : KeyType) (wkPk : List UInt8)
    (wkIssuer? : Option (List UInt8)) (isTop : Bool)
    (hnotSelf : namesMatchCanon c.subject c.issuer = false) :
    ∃ ad, walkPathTopDown oracle cfg (c :: cNext :: rest) wkType wkPk wkIssuer? 0 isTop =
      .error ad := by
  have hmain : ∀ (dnOk : Bool),
      ∃ ad,
        (if !dnOk then Except.error (if isTop then sslAdUnknownCa else sslAdBadCertificate)
         else if !verifyCertSigWebPki oracle c wkType wkPk then
           Except.error (if isTop then sslAdUnknownCa else sslAdDecryptError)
         else match checkCertTimeAlert cfg c with
         | some ad => Except.error ad
         | none =>
           if !checkEkuPurpose c.exts.eku? false cfg.flags then
             Except.error sslAdUnsupportedCertificate
           else
             let kuOk := match c.exts.kuByte1? with
               | none => true
               | some b1 => (b1 &&& 0x04) != 0
             if !c.exts.bcCa || c.subject.isEmpty || !kuOk then Except.error sslAdUnknownCa
             else
               let selfIssued := namesMatchCanon c.subject c.issuer
               if !selfIssued && (0 : Nat) == 0 then Except.error sslAdUnknownCa
               else
                 let mpl1 := if selfIssued then 0 else 0 - 1
                 let mpl2 := match c.exts.pathlen? with | none => mpl1 | some pl => min mpl1 pl
                 walkPathTopDown oracle cfg (cNext :: rest) c.spkiKeyType c.pubkey (some c.subject)
                   mpl2 false) = Except.error ad := by
    intro dnOk
    cases dnOk
    · exact ⟨_, rfl⟩
    · dsimp only
      cases verifyCertSigWebPki oracle c wkType wkPk
      · exact ⟨_, rfl⟩
      · cases checkCertTimeAlert cfg c with
        | some ad => exact ⟨ad, rfl⟩
        | none =>
          cases checkEkuPurpose c.exts.eku? false cfg.flags
          · exact ⟨_, rfl⟩
          · cases c.exts.bcCa
            · exact ⟨_, rfl⟩
            · cases c.subject.isEmpty
              · cases c.exts.kuByte1? with
                | none => simp [hnotSelf]
                | some b1 =>
                  cases hku : ((b1 &&& 0x04) != 0) <;> simp [hku, hnotSelf]
              · exact ⟨_, rfl⟩
  cases wkIssuer? with
  | none => exact hmain true
  | some iss => exact hmain (namesMatchCanon c.issuer iss)

/-- RFC 5280 §6.1.4(l)-(m) self-issued intermediate invariant: when a valid CA intermediate is
self-issued (`namesMatchCanon c.subject c.issuer = true`) and carries no `pathLenConstraint`,
`walkPathTopDown` does NOT decrement `maxPathLen` (preserving even `maxPathLen = 0`!). -/
public theorem walkPathTopDown_self_issued_preserves_mpl (oracle : SigOracle) (cfg : VerifyConfig)
    (c cNext : ParsedX509Cert) (rest : List ParsedX509Cert) (wkType : KeyType) (wkPk : List UInt8)
    (wkIssuer? : Option (List UInt8)) (mpl : Nat) (isTop : Bool)
    (hdn : (match wkIssuer? with | none => true | some iss => namesMatchCanon c.issuer iss) = true)
    (hsig : verifyCertSigWebPki oracle c wkType wkPk = true)
    (htime : checkCertTimeAlert cfg c = none)
    (heku : checkEkuPurpose c.exts.eku? false cfg.flags = true)
    (hca : c.exts.bcCa = true) (hsubj : c.subject.isEmpty = false)
    (hku : (match c.exts.kuByte1? with | none => true | some b1 => (b1 &&& 0x04) != 0) = true)
    (hself : namesMatchCanon c.subject c.issuer = true)
    (hnoPl : c.exts.pathlen? = none) :
    walkPathTopDown oracle cfg (c :: cNext :: rest) wkType wkPk wkIssuer? mpl isTop =
      walkPathTopDown oracle cfg (cNext :: rest) c.spkiKeyType c.pubkey (some c.subject) mpl
        false := by
  cases wkIssuer? with
  | none =>
    cases hkub : c.exts.kuByte1? with
    | none =>
      conv => lhs; unfold walkPathTopDown
      simp only [hsig, htime, hca, hsubj, hkub, hself, hnoPl, heku, List.isEmpty_cons,
        Bool.not_true, Bool.not_false, Bool.false_or, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte]
    | some b1 =>
      rw [hkub] at hku
      conv => lhs; unfold walkPathTopDown
      simp only [hsig, htime, hca, hsubj, hkub, hku, hself, hnoPl, heku, List.isEmpty_cons,
        Bool.not_true, Bool.not_false, Bool.false_or, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte]
  | some iss =>
    cases hkub : c.exts.kuByte1? with
    | none =>
      conv => lhs; unfold walkPathTopDown
      simp only [hdn, hsig, htime, hca, hsubj, hkub, hself, hnoPl, heku, List.isEmpty_cons,
        Bool.not_true, Bool.not_false, Bool.false_or, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte]
    | some b1 =>
      rw [hkub] at hku
      conv => lhs; unfold walkPathTopDown
      simp only [hdn, hsig, htime, hca, hsubj, hkub, hku, hself, hnoPl, heku, List.isEmpty_cons,
        Bool.not_true, Bool.not_false, Bool.false_or, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte]

/-! ### Concrete Mixed Ed25519 / ECDSA-P256 Chain KATs -/

@[expose] public def derTlv (tag : UInt8) (val : List UInt8) : List UInt8 :=
  (derEncodeTlv24 tag val).getD []

/-- NIST P-256 generator `G = 0x04 || Gx || Gy` (verified on-curve by `isValidP256Sec1Point`). -/
@[expose] public def katP256PubG : List UInt8 :=
  [ 0x04,
    0x6b, 0x17, 0xd1, 0xf2, 0xe1, 0x2c, 0x42, 0x47,
    0xf8, 0xbc, 0xe6, 0xe5, 0x63, 0xa4, 0x40, 0xf2,
    0x77, 0x03, 0x7d, 0x81, 0x2d, 0xeb, 0x33, 0xa0,
    0xf4, 0xa1, 0x39, 0x45, 0xd8, 0x98, 0xc2, 0x96,
    0x4f, 0xe3, 0x42, 0xe2, 0xfe, 0x1a, 0x7f, 0x9b,
    0x8e, 0xe7, 0xeb, 0x4a, 0x7c, 0x0f, 0x9e, 0x16,
    0x2b, 0xce, 0x33, 0x57, 0x6b, 0x31, 0x5e, 0xce,
    0xcb, 0xb6, 0x40, 0x68, 0x37, 0xbf, 0x51, 0xf5 ]

@[expose] public def katEd25519PubA : List UInt8 := List.replicate 32 0x11
@[expose] public def katEd25519PubB : List UInt8 := List.replicate 32 0x22

@[expose] public def katEcdsaDerSig (tagByte : UInt8) : List UInt8 :=
  derTlv 0x30 (derTlv 0x02 [0x01, tagByte] ++ derTlv 0x02 [0x02, tagByte])

@[expose] public def katCnName (vtag : UInt8) (cn : String) : List UInt8 :=
  derTlv 0x30 (derTlv 0x31 (derTlv 0x30 (derTlv 0x06 [0x55, 0x04, 0x03] ++
    derTlv vtag (strBytes cn))))

@[expose] public def katSigAlgTlv (kt : KeyType) : List UInt8 :=
  match kt with
  | .ed25519 => derTlv 0x30 (derTlv 0x06 oidEd25519)
  | .ecdsaP256 => derTlv 0x30 (derTlv 0x06 oidEcdsaWithSha256)

@[expose] public def katSpkiTlv (kt : KeyType) (pk : List UInt8) : List UInt8 :=
  match kt with
  | .ed25519 =>
    derTlv 0x30 (derTlv 0x30 (derTlv 0x06 oidEd25519) ++ derTlv 0x03 (0x00 :: pk))
  | .ecdsaP256 =>
    derTlv 0x30
      (derTlv 0x30 (derTlv 0x06 oidEcPublicKey ++ derTlv 0x06 oidSecp256r1) ++
       derTlv 0x03 (0x00 :: pk))

@[expose] public def katExtTlv (oid : List UInt8) (crit : Bool) (val : List UInt8) : List UInt8 :=
  derTlv 0x30 (derTlv 0x06 oid ++ (if crit then derTlv 0x01 [0xff] else []) ++ derTlv 0x04 val)

@[expose] public def katMkCert (sigAlg spkiKt : KeyType) (spkiPk : List UInt8)
    (issTlv subjTlv : List UInt8) (nbStr naStr : String)
    (exts : List (List UInt8)) (sigTag : UInt8) : List UInt8 :=
  let algTlv := katSigAlgTlv sigAlg
  let verTlv := derTlv 0xa0 (derTlv 0x02 [0x02])
  let serTlv := derTlv 0x02 [0x01]
  let valTlv := derTlv 0x30 (derTlv 0x18 (strBytes nbStr) ++ derTlv 0x18 (strBytes naStr))
  let extsTlv :=
    if exts.isEmpty then [] else derTlv 0xa3 (derTlv 0x30 (exts.foldr (· ++ ·) []))
  let tbsTlv := derTlv 0x30
    (verTlv ++ serTlv ++ algTlv ++ issTlv ++ valTlv ++ subjTlv ++ katSpkiTlv spkiKt spkiPk ++
     extsTlv)
  let sigRaw := match sigAlg with
    | .ed25519 => sigTag :: List.replicate 63 0xaa
    | .ecdsaP256 => katEcdsaDerSig sigTag
  derTlv 0x30 (tbsTlv ++ algTlv ++ derTlv 0x03 (0x00 :: sigRaw))

@[expose] public def katOracle : SigOracle :=
  { verifyEd25519 := fun pk _ sig =>
      pk == katEd25519PubA && sig.getD 0 0 == 0x51 ||
      pk == katEd25519PubB && sig.getD 0 0 == 0x52
    verifyEcdsaP256 := fun pk _ rs64 =>
      pk == katP256PubG && (rs64.getD 31 0 == 0x61 || rs64.getD 31 0 == 0x62) }

@[expose] public def katExtCaPl0 : List UInt8 :=
  katExtTlv oidExtBasicConstraints true (derTlv 0x30 (derTlv 0x01 [0xff] ++ derTlv 0x02 [0x00]))

@[expose] public def katExtCaNoPl : List UInt8 :=
  katExtTlv oidExtBasicConstraints true (derTlv 0x30 (derTlv 0x01 [0xff]))

@[expose] public def katExtKuCa : List UInt8 :=
  katExtTlv oidExtKeyUsage true (derTlv 0x03 [0x00, 0x04])

@[expose] public def katExtKuLeaf : List UInt8 :=
  katExtTlv oidExtKeyUsage true (derTlv 0x03 [0x00, 0x80])

@[expose] public def katExtSan : List UInt8 :=
  katExtTlv oidExtSubjectAltName true (derTlv 0x30 (derTlv 0x82 (strBytes "*.example.com")))

@[expose] public def katExtEkuServer : List UInt8 :=
  katExtTlv oidExtExtendedKeyUsage true (derTlv 0x30 (derTlv 0x06 oidEkuServerAuth))

@[expose] public def katRootSubjDer : List UInt8 :=
  derTlv 0x31 (derTlv 0x30 (derTlv 0x06 [0x55, 0x04, 0x03] ++
    derTlv 0x13 (strBytes "  Root   CA ")))

private instance {ε α : Type _} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .error e1, .error e2 =>
    if h : e1 = e2 then isTrue (h ▸ rfl) else isFalse (by intro h'; cases h'; exact h rfl)
  | .ok a1, .ok a2 =>
    if h : a1 = a2 then isTrue (h ▸ rfl) else isFalse (by intro h'; cases h'; exact h rfl)
  | .error _, .ok _ => isFalse (by intro h; cases h)
  | .ok _, .error _ => isFalse (by intro h; cases h)

/-- Concrete mixed Ed25519 / ECDSA-P256 WebPKI chain KATs verifying:
1. Mixed P-256 Root -> Ed25519 Inter (`pathLen=0`, canonical DN space/case mismatch!) -> P-256 Leaf
   with wildcard SAN (`*.example.com`), critical SAN/EKU, and wall-clock `2026-12-16`;
2. Mixed Ed25519 Root -> P-256 Inter -> Ed25519 Leaf with garbage in-band tail ignored via
   shortest-prefix anchoring;
3. Self-issued intermediate succeeds under `pathLen = 0` while non-self-issued fails (`UNKNOWN_CA`);
4. Expired wall-clock (`CERTIFICATE_EXPIRED`), multi-label wildcard mismatch (`BAD_CERTIFICATE`),
   and unknown critical extension (`DECODE_ERROR`). -/
public theorem mixed_ed25519_ecdsa_p256_chain_kats :
    let rootAnchorP256 : TrustAnchor :=
      { keyType := .ecdsaP256, pubkey := katP256PubG, subject? := some katRootSubjDer }
    let rootAnchorEdPl0 : TrustAnchor :=
      { keyType := .ed25519, pubkey := katEd25519PubA, subject? := some katRootSubjDer
        pathlen? := some 0 }
    let cfg : VerifyConfig :=
      { anchors := [rootAnchorP256, rootAnchorEdPl0]
        now14? := some (strBytes "20261216000000")
        sni? := some (strBytes "api.EXAMPLE.com")
        flags := { strictEku := true } }
    let interEd := katMkCert .ecdsaP256 .ed25519 katEd25519PubB
      (katCnName 0x0c "root ca") (katCnName 0x13 "Inter CA")
      "20260101000000Z" "20270101000000Z" [katExtCaPl0, katExtKuCa, katExtEkuServer] 0x61
    let leafP256 := katMkCert .ed25519 .ecdsaP256 katP256PubG
      (katCnName 0x0c "  inter   ca ") (katCnName 0x0c "leaf")
      "20260101000000Z" "20270101000000Z" [katExtKuLeaf, katExtSan, katExtEkuServer] 0x52
    let interSelfP256 := katMkCert .ed25519 .ecdsaP256 katP256PubG
      (katCnName 0x0c "root ca") (katCnName 0x13 "ROOT CA")
      "20260101000000Z" "20270101000000Z" [katExtCaNoPl, katExtKuCa] 0x51
    let interNonSelfP256 := katMkCert .ed25519 .ecdsaP256 katP256PubG
      (katCnName 0x0c "root ca") (katCnName 0x13 "Other CA")
      "20260101000000Z" "20270101000000Z" [katExtCaNoPl, katExtKuCa] 0x51
    let leafEdFromSelf := katMkCert .ecdsaP256 .ed25519 katEd25519PubB
      (katCnName 0x0c "root ca") (katCnName 0x0c "leaf2")
      "20260101000000Z" "20270101000000Z" [katExtKuLeaf, katExtSan, katExtEkuServer] 0x62
    let leafEdFromOther := katMkCert .ecdsaP256 .ed25519 katEd25519PubB
      (katCnName 0x0c "other ca") (katCnName 0x0c "leaf2")
      "20260101000000Z" "20270101000000Z" [katExtKuLeaf, katExtSan, katExtEkuServer] 0x62
    let badCritLeaf := katMkCert .ed25519 .ecdsaP256 katP256PubG
      (katCnName 0x0c "inter ca") (katCnName 0x0c "leaf")
      "20260101000000Z" "20270101000000Z"
      [katExtKuLeaf, katExtSan, katExtEkuServer, katExtTlv [0x55, 0x1d, 0x7f] true [0x05, 0x00]]
      0x52
    isValidP256Sec1Point katP256PubG = true ∧
    verifyWebPkiCertChain katOracle cfg [leafP256, interEd] =
      .ok { keyType := .ecdsaP256, pubkey := katP256PubG } ∧
    verifyWebPkiCertChain katOracle cfg [leafEdFromSelf, interSelfP256, [0xff, 0x00]] =
      .ok { keyType := .ed25519, pubkey := katEd25519PubB } ∧
    verifyWebPkiCertChain katOracle cfg [leafEdFromOther, interNonSelfP256] =
      .error sslAdUnknownCa ∧
    verifyWebPkiCertChain katOracle { cfg with now14? := some (strBytes "20280101000000") }
      [leafP256, interEd] = .error sslAdCertificateExpired ∧
    verifyWebPkiCertChain katOracle { cfg with sni? := some (strBytes "a.b.example.com") }
      [leafP256, interEd] = .error sslAdBadCertificate ∧
    verifyWebPkiCertChain katOracle cfg [badCritLeaf, interEd] = .error sslAdDecodeError := by
  dsimp only
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

#assert_std3 derGetTlv24_rejects_indefinite
#assert_std3 derGetTlv24_rejects_noncanonical_81
#assert_std3 derGetTlv24_rejects_noncanonical_82
#assert_std3 derGetTlv24_rejects_noncanonical_83
#assert_std3 derGetTlv24_encode_roundtrip
#assert_std3 atvMatchesCanon_symm
#assert_std3 atvMatchesCanon_trans
#assert_std3 rdnListBijects_iff_perm
#assert_std3 rdnListBijects_length
#assert_std3 rdnListBijects_symm
#assert_std3 rdnListBijects_trans
#assert_std3 namesMatchCanon_refl
#assert_std3 namesMatchCanon_symm
#assert_std3 namesMatchCanon_trans
#assert_std3 canonStream_eq_normalizeDirBytes
#assert_std3 matchDnsRfc6125_rejects_nul_host
#assert_std3 matchDnsRfc6125_rejects_nul_pat
#assert_std3 matchDnsRfc6125_rejects_star_in_host
#assert_std3 matchDnsRfc6125_wildcard_shape
#assert_std3 matchDnsRfc6125_rejects_single_label_wildcard
#assert_std3 matchDnsRfc6125_wildcard_exact_dots
#assert_std3 matchDnsRfc6125_host_case_insensitive
#assert_std3 matchDnsRfc6125_pat_case_insensitive
#assert_std3 parseIpv4Octet_rejects_leading_zero
#assert_std3 parseIpv4Asc_length
#assert_std3 parseIpv4Asc_rejects_leading_zero_octet
#assert_std3 parseIpv6Asc_length
#assert_std3 parseIpv6Asc_rejects_triple_colon
#assert_std3 ip_parser_kats
#assert_std3 udivremBits_eq_div_mod
#assert_std3 utcTime14FromPosix_valid
#assert_std3 utcTime14FromPosix_roundtrip
#assert_std3 utcTime14FromPosix_mono
#assert_std3 utcTime14FromPosix_kats
#assert_std3 parseV3Extensions_critical_and_nodup_safety
#assert_std3 findShortestTrustedPrefixAux_ignores_tail
#assert_std3 verifyWebPkiCertChain_ignores_inband_tail
#assert_std3 walkPathTopDown_non_self_issued_zero_rejects
#assert_std3 walkPathTopDown_self_issued_preserves_mpl
#assert_std3 mixed_ed25519_ecdsa_p256_chain_kats

end LeanQbe.T.Examples.BoringSsl.Ref.WebPki
