/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.Helpers
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.V3ExtHelpers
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
# FrameCalc V2.9 WP Proof for `asym_parse_v3_extensions`

Proves `asym_parse_v3_extensions_wp` against `asymParseV3ExtensionsSpec ro`:
parses optional v2/v3 unique IDs (`0x81`, `0x82`), unwraps `[3] EXPLICIT SEQUENCE` (`0xa3`/`0x30`),
rejects duplicate OIDs across arbitrary-length extension lists (`asym_der_exts_has_dup_oid`),
validates BasicConstraints, KeyUsage, SubjectAltName, ExtendedKeyUsage, and rejects unknown
critical extensions (`Ref.WebPki.parseV3TailWebPki`, `M7A-X509-1`).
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
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

/-! ## 1. `BSSL_X509_PARSED` Slice Focus/Repack & Semantic Relation Helpers -/

private theorem parsed_At_is_region (rec : BSSL_X509_PARSED) (p : BitVec 64) {m : Mem 64}
    (h : Eq (rec.At p) m) : region p 200 m :=
  ⟨rec.toBytes, rec.toBytes_length, h.symm⟩

private theorem parsed_At_to_region {rec : BSSL_X509_PARSED} {p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (rec.At p) ⋆ R) m) : (region p 200 ⋆ R) m :=
  sep_mono (fun _ h => parsed_At_is_region rec p h) hm

private theorem cbs2_to_reg {c1 c2 : CBS} {p1 p2 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (c1.At p1) ⋆ Eq (c2.At p2) ⋆ R) m) : (region p1 16 ⋆ region p2 16 ⋆ R) m := by
  have r1 := cbs_At_to_region (p := p1) (by fperm hm)
  have r2 := cbs_At_to_region (p := p2) (by fperm r1); fperm r2

private theorem cbs_parsed_to_reg {c : CBS} {out : BSSL_X509_PARSED} {p1 p2 : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (c.At p1) ⋆ Eq (out.At p2) ⋆ R) m) :
    (region p1 16 ⋆ region p2 200 ⋆ R) m := by
  have r1 := cbs_At_to_region (p := p1) (by fperm hm)
  have r2 := parsed_At_to_region (p := p2) (by fperm r1); fperm r2

private theorem der24_exact_bad {bs : List UInt8} {tag : UInt8} {α} {f : List UInt8 → Option α}
    (hBad : match derGetTlv24 bs tag with | some (_, []) => False | _ => True) :
    (match derGetTlv24 bs tag with | some (v, []) => f v | _ => none) = none := by
  cases h : derGetTlv24 bs tag with
  | none => rfl
  | some p => cases p with | mk _ r => cases r with
    | cons _ _ => rfl | nil => exact False.elim (by rw [h] at hBad; exact hBad)

private theorem load_parsed_i8_ro {ro : RoState} {out : BSSL_X509_PARSED} {p : BitVec 64}
    {off : Nat} {v : BitVec 8} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : off + 1 ≤ 200) (hslice : (out.toBytes.drop off).take 1 = Int.toBytes 1 v.toInt)
    (hm : (Eq (out.At p) ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i8 (p + BitVec.ofNat 64 off) = some v := by
  obtain ⟨R', hm'⟩ := ram_slice (bs := out.toBytes) ⟨R, hm⟩ (by rw [out.toBytes_length]; omega)
    (by rw [out.toBytes_length]; decide)
  rw [hslice] at hm'
  have hc : (cell8 (p + BitVec.ofNat 64 off) v ⋆ R') m := by
    dsimp only [cell8]; rw [cell_i8_eq_bytes]; exact hm'
  exact load_cell8_ro hc

private theorem store_parsed_i8 {out out' : BSSL_X509_PARSED} {p : BitVec 64}
    {off : Nat} (v : BitVec 8) {R : Mem 64 → Prop} {m : Mem 64} (hle : off + 1 ≤ 200)
    (hset : out.toBytes.take off ++ Int.toBytes 1 v.toInt ++ out.toBytes.drop (off + 1) =
      out'.toBytes) (hm : (Eq (out.At p) ⋆ R) m) :
    storeOk m i8 (p + BitVec.ofNat 64 off) ∧
      (Eq (out'.At p) ⋆ R) (storeMem m i8 (p + BitVec.ofNat 64 off) v) ∧
      (∀ a, a ∈ m ↔ a ∈ storeMem m i8 (p + BitVec.ofNat 64 off) v) := by
  obtain ⟨mR, hmSplit, hR⟩ := sep_exists_split (by fperm hm : (R ⋆ Eq (out.At p)) m)
  have hmEq : (Eq (out.At p) ⋆ Eq mR) m := by fperm hmSplit
  have hle' : off + 1 ≤ out.toBytes.length := by rw [out.toBytes_length]; omega
  dsimp only [BSSL_X509_PARSED.At] at hmEq
  rw [← byteArr_eq_At p out.toBytes (by rw [out.toBytes_length]; decide),
    byteArr_slice p out.toBytes hle'] at hmEq
  have hmR : (region (p + BitVec.ofNat 64 off) 1 ⋆
      (byteArr p (out.toBytes.take off) ⋆
        byteArr (p + BitVec.ofNat 64 (off + 1)) (out.toBytes.drop (off + 1)) ⋆ Eq mR)) m := by
    have hlen : ((out.toBytes.drop off).take 1).length = 1 := by
      rw [List.length_take, List.length_drop]; omega
    have h1 := sep_mono (fun _ h => byteArr_to_region_len hlen (by decide) h) (by fperm hmEq)
    fperm h1
  obtain ⟨_, hold⟩ := region_to_cell8 hmR
  obtain ⟨hs, hm'⟩ := store_cell (t := i8) v (by decide) hold
  rw [show cell (t := i8) (p + BitVec.ofNat 64 off) v =
      byteArr (p + BitVec.ofNat 64 off) (Int.toBytes 1 v.toInt) by
    rw [cell_i8_eq_bytes, byteArr_eq_bytes _ _ (by rw [Int.toBytes_length]; decide)]] at hm'
  have hm'Eq : (Eq (out'.At p) ⋆ Eq mR) (storeMem m i8 (p + BitVec.ofNat 64 off) v) := by
    dsimp only [BSSL_X509_PARSED.At]
    rw [← byteArr_eq_At p out'.toBytes (by rw [out'.toBytes_length]; decide), ← hset,
      ← byteArr_replace (a := p) (bs := out.toBytes) (mid := Int.toBytes 1 v.toInt)
        (Int.toBytes_length 1 _) hle']
    fperm hm'
  exact ⟨hs, by have h := sep_subst_eq_l (by fperm hm'Eq) hR; fperm h,
    sep_eq_same_dom (fun _ _ h1 h2 =>
      region_same_dom (parsed_At_is_region out p h1) (parsed_At_is_region out' p h2))
      (by fperm hmSplit) hm'Eq⟩

private abbrev parsedRest (out : BSSL_X509_PARSED) (p : BitVec 64) (off len : Nat) :
    Mem 64 → Prop :=
  byteArr p (out.toBytes.take off) ⋆
    byteArr (p + BitVec.ofNat 64 (off + len)) (out.toBytes.drop (off + len))

private theorem parsed_focus_region {out : BSSL_X509_PARSED} {p : BitVec 64}
    {off len : Nat} {R : Mem 64 → Prop} {m : Mem 64} (hle : off + len ≤ 200)
    (hm : (Eq (out.At p) ⋆ R) m) :
    (region (p + BitVec.ofNat 64 off) len ⋆ parsedRest out p off len ⋆ R) m := by
  have hle' : off + len ≤ out.toBytes.length := by rw [out.toBytes_length]; omega
  dsimp only [BSSL_X509_PARSED.At] at hm
  rw [← byteArr_eq_At p out.toBytes (by rw [out.toBytes_length]; decide),
    byteArr_slice p out.toBytes hle'] at hm
  have hml : ((out.toBytes.drop off).take len).length = len := by
    rw [List.length_take, List.length_drop]; omega
  have h1 := sep_mono (fun _ h => byteArr_to_region_len hml (by omega) h) (by fperm hm)
  unfold parsedRest; fperm h1

private theorem parsed_repack_region {out : BSSL_X509_PARSED} {p : BitVec 64}
    {off len : Nat} {R : Mem 64 → Prop} {m : Mem 64} (hle : off + len ≤ 200)
    (hm : (region (p + BitVec.ofNat 64 off) len ⋆ parsedRest out p off len ⋆ R) m) :
    (region p 200 ⋆ R) m := by
  unfold parsedRest at hm
  have h1 := sep_mono (fun _ h => byteArr_to_region_len (n := off)
    (by rw [List.length_take, out.toBytes_length]; omega) (by omega) h)
    (by fperm hm : (byteArr p (out.toBytes.take off) ⋆ _) m)
  have h2 := sep_mono (fun _ h => byteArr_to_region_len (n := 200 - (off + len))
    (by rw [List.length_drop, out.toBytes_length]) (by omega) h)
    (by fperm h1 : (byteArr (p + BitVec.ofNat 64 (off + len)) _ ⋆ _) m)
  have hs1 := region_split_eq (a := p) (n := 200) (n1 := off) (n2 := 200 - off)
    (by omega) (by decide)
  have hs2 := region_split_eq (a := p + BitVec.ofNat 64 off) (n := 200 - off) (n1 := len)
    (n2 := 200 - (off + len)) (by omega) (by omega)
  rw [ptr_add_ofNat_assoc] at hs2; rw [hs1, hs2]; fperm h2

private theorem parsed_repack_bytes {out out' : BSSL_X509_PARSED} {p : BitVec 64}
    {off len : Nat} {mid : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : off + len ≤ 200) (hml : mid.length = len)
    (hset : out.toBytes.take off ++ mid ++ out.toBytes.drop (off + len) = out'.toBytes)
    (hm : (Eq (mid.At (p + BitVec.ofNat 64 off)) ⋆ parsedRest out p off len ⋆ R) m) :
    (Eq (out'.At p) ⋆ R) m := by
  unfold parsedRest at hm
  have h1 : (byteArr (p + BitVec.ofNat 64 off) mid ⋆ (byteArr p (out.toBytes.take off) ⋆
      byteArr (p + BitVec.ofNat 64 (off + len)) (out.toBytes.drop (off + len)) ⋆ R)) m := by
    rw [byteArr_eq_At _ _ (by omega)]; fperm hm
  have h2 : (byteArr p (out.toBytes.take off ++ mid ++ out.toBytes.drop (off + len)) ⋆ R) m := by
    rw [← byteArr_replace (a := p) (bs := out.toBytes) (mid := mid) hml
      (by rw [out.toBytes_length]; omega)]; fperm h1
  rwa [hset, byteArr_eq_At _ _ (by rw [out'.toBytes_length]; decide)] at h2

private structure ParsedOutMatchesExts (out0 out : BSSL_X509_PARSED)
    (st : ParsedV3Exts) : Prop where
  tbs_off : out.tbs_off = out0.tbs_off
  tbs_len : out.tbs_len = out0.tbs_len
  sig_off : out.sig_off = out0.sig_off
  sig_len : out.sig_len = out0.sig_len
  issuer : out.issuer = out0.issuer
  subject : out.subject = out0.subject
  version : out.version = out0.version
  sig_alg : out.sig_alg = out0.sig_alg
  spki_key_type : out.spki_key_type = out0.spki_key_type
  not_before : out.not_before = out0.not_before
  not_after : out.not_after = out0.not_after
  pubkey : out.pubkey = out0.pubkey
  seen_bc : out.seen_bc = (if st.seenBc then 1#8 else 0#8)
  bc_ca : out.bc_ca = (if st.bcCa then 1#8 else 0#8)
  has_pathlen : out.has_pathlen = (if st.pathlen?.isSome then 1#8 else 0#8)
  pathlen : match st.pathlen? with | none => True | some pl => out.pathlen = BitVec.ofNat 64 pl
  seen_ku : out.seen_ku = (if st.kuByte1?.isSome then 1#8 else 0#8)
  ku_byte1 : match st.kuByte1? with | none => True | some b1 => out.ku_byte1 = b1.toBitVec
  seen_san : out.seen_san = (if st.san?.isSome then 1#8 else 0#8)
  san_critical : out.san_critical = (if st.sanCritical then 1#8 else 0#8)
  seen_eku : out.seen_eku = (if st.eku?.isSome then 1#8 else 0#8)
  eku_mask : match st.eku? with | none => True | some ef => out.eku_mask = ekuFlagsToMask ef

/-! ## 2. Pure DER24, `DerExtsPfx`, `parseV3ExtListWebPki`, & KU-OR Lemmas -/

private theorem derLenSlice_append {lo n : Nat} {body b val rem : List UInt8}
    (h : (if decide (n < lo) || decide (body.length < n) then none
          else some (body.take n, body.drop n)) = some (val, rem)) :
    (if decide (n < lo) || decide ((body ++ b).length < n) then none
     else some ((body ++ b).take n, (body ++ b).drop n)) = some (val, rem ++ b) := by
  by_cases hbad : (decide (n < lo) || decide (body.length < n)) = true
  · simp [hbad] at h
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad; rcases h with ⟨rfl, rfl⟩
    have hle : n ≤ body.length := by omega
    simp only [show (decide (n < lo) || decide ((body ++ b).length < n)) = false by simp; omega,
      Bool.false_eq_true, ↓reduceIte,
      List.take_append_of_le_length hle, List.drop_append_of_le_length hle]

private theorem derLenSlice_take {lo n : Nat} {body val rem : List UInt8}
    (h : (if decide (n < lo) || decide (body.length < n) then none
          else some (body.take n, body.drop n)) = some (val, rem)) :
    val = body.take n ∧ rem = body.drop n ∧ ¬(n < lo) ∧ n ≤ body.length := by
  by_cases hbad : (decide (n < lo) || decide (body.length < n)) = true
  · simp [hbad] at h
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
    exact ⟨h.1.symm, h.2.symm, hbad.1, by omega⟩

private theorem derGetTlv24_append {a b val rem : List UInt8} {tag : UInt8}
    (h : derGetTlv24 a tag = some (val, rem)) :
    derGetTlv24 (a ++ b) tag = some (val, rem ++ b) := by
  rcases a with _ | ⟨b0, _ | ⟨b1, rest⟩⟩ <;> try (simp [derGetTlv24] at h; done)
  simp only [List.cons_append]; unfold derGetTlv24 at h ⊢
  by_cases ht : (b0 != tag) = true; · simp [ht] at h
  simp only [ht, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases h80 : b1.toNat < 0x80
  · simp only [h80, ↓reduceIte] at h ⊢
    by_cases hlt : rest.length < b1.toNat; · simp [hlt] at h
    · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      have hle : b1.toNat ≤ rest.length := by omega
      simp only [show ¬((rest ++ b).length < b1.toNat) by simp; omega, ↓reduceIte,
        List.take_append_of_le_length hle, List.drop_append_of_le_length hle]
  simp only [h80, ↓reduceIte] at h ⊢
  by_cases h81 : (b1 == 0x81) = true
  · simp only [h81, ↓reduceIte] at h ⊢
    rcases rest with _ | ⟨l1, body⟩; · simp at h
    · exact derLenSlice_append h
  simp only [h81, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases h82 : (b1 == 0x82) = true
  · simp only [h82, ↓reduceIte] at h ⊢
    rcases rest with _ | ⟨hi, _ | ⟨lo, body⟩⟩ <;> try (simp at h; done)
    exact derLenSlice_append h
  simp only [h82, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases h83 : (b1 == 0x83) = true
  · simp only [h83, ↓reduceIte] at h ⊢
    rcases rest with _ | ⟨x2, _ | ⟨x1, _ | ⟨x0, body⟩⟩⟩ <;> try (simp at h; done)
    exact derLenSlice_append h
  · simp [h83] at h

private theorem derGetTlv24_take_exact {bs val rem : List UInt8} {tag : UInt8}
    (h : derGetTlv24 bs tag = some (val, rem)) :
    derGetTlv24 (bs.take (bs.length - rem.length)) tag = some (val, []) := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩ <;> try (simp [derGetTlv24] at h; done)
  unfold derGetTlv24 at h
  by_cases ht : (b0 != tag) = true; · simp [ht] at h
  simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h80 : b1.toNat < 0x80
  · simp only [h80, ↓reduceIte] at h
    by_cases hlt : rest.length < b1.toNat; · simp [hlt] at h
    · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      rw [show (b0 :: b1 :: rest).length - (rest.drop b1.toNat).length = b1.toNat + 2 by
        simp [List.length_drop]; omega]
      simp only [List.take_succ_cons]; unfold derGetTlv24
      simp [ht, h80, List.length_take_of_le (by omega : b1.toNat ≤ rest.length),
        List.take_of_length_le, List.drop_eq_nil_of_le]
  simp only [h80, ↓reduceIte] at h
  by_cases h81 : (b1 == 0x81) = true
  · simp only [h81, ↓reduceIte] at h
    rcases rest with _ | ⟨l1, body⟩; · simp at h
    · obtain ⟨rfl, rfl, hlo, hle⟩ := derLenSlice_take h
      rw [show (b0 :: b1 :: l1 :: body).length - (body.drop l1.toNat).length = l1.toNat + 3 by
        simp [List.length_drop]; omega]
      simp only [List.take_succ_cons]; unfold derGetTlv24
      simp [ht, h80, h81, hlo, List.length_take_of_le hle,
        List.take_of_length_le, List.drop_eq_nil_of_le]
  simp only [h81, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h82 : (b1 == 0x82) = true
  · simp only [h82, ↓reduceIte] at h
    rcases rest with _ | ⟨hi, _ | ⟨lo, body⟩⟩ <;> try (simp at h; done)
    obtain ⟨rfl, rfl, hlo, hle⟩ := derLenSlice_take h; let n := hi.toNat * 256 + lo.toNat
    rw [show (b0 :: b1 :: hi :: lo :: body).length - (body.drop n).length = n + 4 by
      simp [List.length_drop]; omega]
    simp only [List.take_succ_cons]; unfold derGetTlv24
    simp [ht, h80, h81, h82, n, hlo, List.length_take_of_le hle,
      List.take_of_length_le, List.drop_eq_nil_of_le]
  simp only [h82, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h83 : (b1 == 0x83) = true
  · simp only [h83, ↓reduceIte] at h
    rcases rest with _ | ⟨x2, _ | ⟨x1, _ | ⟨x0, body⟩⟩⟩ <;> try (simp at h; done)
    obtain ⟨rfl, rfl, hlo, hle⟩ := derLenSlice_take h
    let n := x2.toNat * 65536 + x1.toNat * 256 + x0.toNat
    rw [show (b0 :: b1 :: x2 :: x1 :: x0 :: body).length - (body.drop n).length = n + 5 by
      simp [List.length_drop]; omega]
    simp only [List.take_succ_cons]; unfold derGetTlv24
    simp [ht, h80, h81, h82, h83, n, hlo, List.length_take_of_le hle,
      List.take_of_length_le, List.drop_eq_nil_of_le]
  · simp [h83] at h

private theorem derExtsPrefixHasDupOidAux_fuel :
    ∀ f1 f2 bs curOid, bs.length ≤ f1 → bs.length ≤ f2 →
      derExtsPrefixHasDupOidAux f1 bs curOid = derExtsPrefixHasDupOidAux f2 bs curOid
  | 0, 0, _, _, _, _ | 0, _ + 1, [], _, _, _ | _ + 1, 0, [], _, _, _ => rfl
  | 0, _, _ :: _, _, h1, _ => by simp at h1
  | _, 0, _ :: _, _, _, h2 => by simp at h2
  | f1 + 1, f2 + 1, bs, curOid, h1, h2 => by
    unfold derExtsPrefixHasDupOidAux
    by_cases hemp : bs.isEmpty = true; · simp [hemp]
    simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    cases hD : derGetTlv24 bs 0x30 with
    | none => rfl
    | some p =>
      rcases p with ⟨pext, rest⟩; dsimp only
      have hlt : rest.length < bs.length := by
        have ⟨hh, hs, _, _⟩ := derGetTlv24_some_slice hD; omega
      cases derGetTlv24 pext 0x06 with
      | none => rfl
      | some q =>
        rcases q with ⟨poid, _⟩; dsimp only
        by_cases heq : (poid == curOid) = true; · simp [heq]
        simp only [heq, Bool.false_eq_true, ↓reduceIte]
        exact derExtsPrefixHasDupOidAux_fuel f1 f2 rest curOid (by omega) (by omega)

private inductive DerExtsPfx : List UInt8 → List (List UInt8) → Prop
  | nil : DerExtsPfx [] []
  | snoc {pfx one ext0 oid ext1 : List UInt8} {oids : List (List UInt8)} :
      DerExtsPfx pfx oids → derGetTlv24 one 0x30 = some (ext0, []) →
      derGetTlv24 ext0 0x06 = some (oid, ext1) → DerExtsPfx (pfx ++ one) (oid :: oids)

private theorem derExtsPrefixHasDupOid_append_of_pfx {pfx : List UInt8} {oids : List (List UInt8)}
    (h : DerExtsPfx pfx oids) :
    ∀ rest curOid,
      derExtsPrefixHasDupOidAux (pfx.length + rest.length) (pfx ++ rest) curOid =
        (oids.contains curOid || derExtsPrefixHasDupOidAux rest.length rest curOid) := by
  induction h with
  | nil => intro rest curOid; simp
  | @snoc pfx one ext0 oid ext1 oids hPfx h30 h06 ih =>
    intro rest curOid
    have hOnePos : 0 < one.length := by have ⟨hh, hs, _, _⟩ := derGetTlv24_some_slice h30; omega
    have hLen : (pfx ++ one).length + rest.length = pfx.length + (one ++ rest).length := by
      simp; omega
    rw [hLen, List.append_assoc, ih (one ++ rest) curOid]
    have hOneStep : derExtsPrefixHasDupOidAux (one ++ rest).length (one ++ rest) curOid =
        ((oid == curOid) || derExtsPrefixHasDupOidAux rest.length rest curOid) := by
      have hne : (one ++ rest).isEmpty = false := by
        cases one with | nil => simp at hOnePos | cons _ _ => rfl
      rw [show (one ++ rest).length = ((one ++ rest).length - 1) + 1 by simp; omega]
      conv => lhs; unfold derExtsPrefixHasDupOidAux
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have h30' := derGetTlv24_append (b := rest) h30; simp only [List.nil_append] at h30'
      rw [h30']; dsimp only; rw [h06]; dsimp only
      by_cases heq : (oid == curOid) = true; · simp [heq]
      simp only [heq, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      exact derExtsPrefixHasDupOidAux_fuel _ _ rest curOid (by simp; omega) (Nat.le_refl _)
    rw [hOneStep]
    have hCont : (oid :: oids).contains curOid = ((oid == curOid) || oids.contains curOid) := by
      by_cases he : oid = curOid; · subst he; simp
      · simp [he, Ne.symm he]
    rw [hCont]; cases oid == curOid <;> cases oids.contains curOid <;> rfl

private theorem derExtsPrefixHasDupOid_of_pfx {pfx : List UInt8} {oids : List (List UInt8)}
    (h : DerExtsPfx pfx oids) (curOid : List UInt8) :
    derExtsPrefixHasDupOid pfx curOid = oids.contains curOid := by
  unfold derExtsPrefixHasDupOid
  simpa [derExtsPrefixHasDupOidAux] using derExtsPrefixHasDupOid_append_of_pfx h [] curOid

private theorem bv8_or_zext32_trunc8 (a b : UInt8) :
    (BitVec.setWidth 32 a.toBitVec ||| BitVec.setWidth 32 b.toBitVec).setWidth 8 =
      (a ||| b).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_or,
    Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
    Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
    UInt8.toNat_toBitVec, UInt8.toNat_toBitVec, UInt8.toNat_toBitVec, UInt8.toNat_or]
  exact Nat.mod_eq_of_lt (by have := (a ||| b).toNat_lt; rwa [UInt8.toNat_or] at this)

private theorem u8_or_eq_zero_iff (a b : UInt8) : (a ||| b) = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have ⟨ha, hb'⟩ := BitVec.or_eq_zero_iff.mp (congrArg UInt8.toBitVec h)
    exact ⟨UInt8.eq_of_toBitVec_eq ha, UInt8.eq_of_toBitVec_eq hb'⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem foldl_or_ne_zero_iff :
    ∀ (xs : List UInt8) (acc : UInt8),
      (xs.foldl (· ||| ·) acc != 0) = ((acc != 0) || xs.any (· != 0))
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.any_cons, foldl_or_ne_zero_iff xs (acc ||| x)]
    by_cases ha : acc = 0
    · subst ha; simp [show ((0 : UInt8) ||| x) = x by apply UInt8.eq_of_toBitVec_eq; simp]
    · have hne : (acc ||| x) ≠ 0 := fun h0 => ha (u8_or_eq_zero_iff acc x |>.mp h0).1
      rw [bne_iff_ne.mpr ha, bne_iff_ne.mpr hne]; rfl

private abbrev v3OptBool24Step (bs : List UInt8) : Option (Bool × List UInt8) :=
  match bs with
  | 0x01 :: _ =>
    match derGetTlv24 bs 0x01 with
    | some ([0xff], r) => some (true, r) | some ([0x00], r) => some (false, r) | _ => none
  | _ => some (false, bs)

private abbrev v3BcPl24Step (st : ParsedV3Exts) (ca : Bool) (bc1 : List UInt8) :
    Option ParsedV3Exts :=
  if bc1.isEmpty then some { st with seenBc := true, bcCa := ca }
  else if !ca then none
  else match derGetTlv24 bc1 0x02 with
  | some (plBs, []) =>
    match parseDerUint64Sat24 plBs with
    | some pl => some { st with seenBc := true, bcCa := true, pathlen? := some pl }
    | none => none
  | _ => none

private abbrev v3Bc24Step (st : ParsedV3Exts) (val : List UInt8) : Option ParsedV3Exts :=
  match derGetTlv24 val 0x30 with
  | some (bc0, []) =>
    match v3OptBool24Step bc0 with
    | none => none | some (ca, bc1) => v3BcPl24Step st ca bc1
  | _ => none

private abbrev v3Ku24Step (st : ParsedV3Exts) (val : List UInt8) : Option ParsedV3Exts :=
  match derGetTlv24 val 0x03 with
  | some (kuBits, []) =>
    if !derBitstringValid24 kuBits || decide (kuBits.length < 2) ||
       !(kuBits.drop 1).any (· != 0) then none
    else some { st with kuByte1? := some (kuBits.getD 1 0) }
  | _ => none

private abbrev v3Ext24Apply (st : ParsedV3Exts) (oid val : List UInt8) (crit : Bool) :
    Option ParsedV3Exts :=
  if oid == oidExtBasicConstraints then v3Bc24Step st val
  else if oid == oidExtKeyUsage then v3Ku24Step st val
  else if oid == oidExtSubjectAltName then
    match parseSanExt val with
    | some sans => some { st with san? := some sans, sanCritical := crit } | none => none
  else if oid == oidExtExtendedKeyUsage then
    match parseEkuExt val with | some eku => some { st with eku? := some eku } | none => none
  else if crit then none else some st

private abbrev v3Ext24IterStep (seen : List (List UInt8)) (st : ParsedV3Exts) (bs : List UInt8) :
    Option (List UInt8 × ParsedV3Exts × List UInt8) :=
  match derGetTlv24 bs 0x30 with
  | none => none
  | some (ext0, restExts) =>
    match derGetTlv24 ext0 0x06 with
    | none => none
    | some (oid, ext1) =>
      if oid.isEmpty || seen.contains oid then none
      else match v3OptBool24Step ext1 with
      | none => none
      | some (crit, ext2) =>
        match derGetTlv24 ext2 0x04 with
        | some (val, []) =>
          match v3Ext24Apply st oid val crit with
          | none => none | some st' => some (oid, st', restExts)
        | _ => none

private theorem parseV3ExtListWebPki_fuel_indep :
    ∀ f1 f2 bs seen st, bs.length ≤ f1 → bs.length ≤ f2 →
      parseV3ExtListWebPki f1 bs seen st = parseV3ExtListWebPki f2 bs seen st
  | 0, 0, _, _, _, _, _ | 0, _ + 1, [], _, _, _, _ | _ + 1, 0, [], _, _, _, _ => rfl
  | 0, _, _ :: _, _, _, h1, _ => by simp at h1
  | _, 0, _ :: _, _, _, _, h2 => by simp at h2
  | f1 + 1, f2 + 1, bs, seen, st, h1, h2 => by
    unfold parseV3ExtListWebPki; by_cases hemp : bs.isEmpty = true; · simp [hemp]
    simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    cases h30 : derGetTlv24 bs 0x30 with | none => rfl | some p =>
      rcases p with ⟨ext0, rest⟩; dsimp only
      have hlt : rest.length < bs.length := by
        have ⟨hh, hs, _, _⟩ := derGetTlv24_some_slice h30; omega
      have hRec : ∀ seen' st',
          parseV3ExtListWebPki f1 rest seen' st' = parseV3ExtListWebPki f2 rest seen' st' :=
        fun s' t' => parseV3ExtListWebPki_fuel_indep f1 f2 rest s' t' (by omega) (by omega)
      cases derGetTlv24 ext0 0x06 with | none => rfl | some q =>
        rcases q with ⟨oid, ext1⟩; dsimp only; split; · rfl
        · split; · rfl
          · rename_i crit ext2 _
            cases derGetTlv24 ext2 0x04 with | none => rfl | some r =>
              rcases r with ⟨val, _ | _⟩ <;> try rfl
              dsimp only; split
              · cases derGetTlv24 val 0x30 with | none => rfl | some pBc =>
                  rcases pBc with ⟨bc0, _ | _⟩ <;> try rfl
                  dsimp only; split; · rfl
                  · rename_i ca bc1 _; split; · exact hRec _ _
                    · split; · rfl
                      · cases derGetTlv24 bc1 0x02 with | none => rfl | some pPl =>
                          rcases pPl with ⟨plBs, _ | _⟩ <;> try rfl
                          dsimp only; cases parseDerUint64Sat24 plBs with
                          | none => rfl | some _ => exact hRec _ _
              · split
                · cases derGetTlv24 val 0x03 with | none => rfl | some pKu =>
                    rcases pKu with ⟨kuBits, _ | _⟩ <;> try rfl
                    dsimp only; split; · rfl
                    · exact hRec _ _
                · split
                  · cases parseSanExt val with | none => rfl | some _ => exact hRec _ _
                  · split
                    · cases parseEkuExt val with | none => rfl | some _ => exact hRec _ _
                    · split; · rfl
                      · exact hRec _ _

private theorem parseV3ExtListWebPki_cons_eq (e0 : UInt8) (eRest : List UInt8)
    (seen : List (List UInt8)) (st : ParsedV3Exts) :
    parseV3ExtListWebPki (e0 :: eRest).length (e0 :: eRest) seen st =
      match v3Ext24IterStep seen st (e0 :: eRest) with
      | none => none
      | some (oid, st', rest) => parseV3ExtListWebPki rest.length rest (oid :: seen) st' := by
  conv => lhs; change parseV3ExtListWebPki (eRest.length + 1) (e0 :: eRest) seen st
          unfold parseV3ExtListWebPki
  unfold v3Ext24IterStep; simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  cases h30 : derGetTlv24 (e0 :: eRest) 0x30 with | none => rfl | some p =>
    rcases p with ⟨ext0, restExts⟩; dsimp only
    have hRestLt : restExts.length < (e0 :: eRest).length := by
      have ⟨hh, hs, _, _⟩ := derGetTlv24_some_slice h30; omega
    have hFuel : ∀ seen' st',
        parseV3ExtListWebPki eRest.length restExts seen' st' =
          parseV3ExtListWebPki restExts.length restExts seen' st' := fun seen' st' =>
      parseV3ExtListWebPki_fuel_indep eRest.length restExts.length restExts seen' st'
        (by simp at hRestLt; omega) (Nat.le_refl _)
    cases derGetTlv24 ext0 0x06 with | none => rfl | some q =>
      rcases q with ⟨oid, ext1⟩; dsimp only
      by_cases hbad : (oid.isEmpty || seen.contains oid) = true; · simp only [hbad, ↓reduceIte]
      simp only [hbad, Bool.false_eq_true, ↓reduceIte]; split
      · rename_i hN; rw [show v3OptBool24Step ext1 = none from hN]
      · rename_i crit ext2 hS
        rw [show v3OptBool24Step ext1 = some (crit, ext2) from hS]; dsimp only
        cases derGetTlv24 ext2 0x04 with | none => rfl | some pv =>
          rcases pv with ⟨val, _ | _⟩ <;> try rfl
          dsimp only [v3Ext24Apply, v3Bc24Step, v3BcPl24Step, v3Ku24Step]
          by_cases hbc : (oid == oidExtBasicConstraints) = true
          · simp only [hbc, ↓reduceIte]
            cases derGetTlv24 val 0x30 with | none => rfl | some pBc =>
              rcases pBc with ⟨bc0, _ | _⟩ <;> try rfl
              dsimp only; split
              · rename_i hN; rw [show v3OptBool24Step bc0 = none from hN]
              · rename_i ca bc1 hS
                rw [show v3OptBool24Step bc0 = some (ca, bc1) from hS]; dsimp only
                by_cases hb1 : bc1.isEmpty = true; · simp only [hb1, ↓reduceIte]; exact hFuel _ _
                simp only [hb1, Bool.false_eq_true, ↓reduceIte]; cases ca; · rfl
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  cases derGetTlv24 bc1 0x02 with | none => rfl | some pPl =>
                    rcases pPl with ⟨plBs, _ | _⟩ <;> try rfl
                    dsimp only; cases parseDerUint64Sat24 plBs with
                    | none => rfl | some pl => exact hFuel _ _
          simp only [hbc, Bool.false_eq_true, ↓reduceIte]
          by_cases hku : (oid == oidExtKeyUsage) = true
          · simp only [hku, ↓reduceIte]
            cases derGetTlv24 val 0x03 with | none => rfl | some pKu =>
              rcases pKu with ⟨kuBits, _ | _⟩ <;> try rfl
              dsimp only; split; · rfl
              · exact hFuel _ _
          simp only [hku, Bool.false_eq_true, ↓reduceIte]
          by_cases hsan : (oid == oidExtSubjectAltName) = true
          · simp only [hsan, ↓reduceIte]
            cases parseSanExt val with | none => rfl | some _ => exact hFuel _ _
          simp only [hsan, Bool.false_eq_true, ↓reduceIte]
          by_cases heku : (oid == oidExtExtendedKeyUsage) = true
          · simp only [heku, ↓reduceIte]
            cases parseEkuExt val with | none => rfl | some _ => exact hFuel _ _
          simp only [heku, Bool.false_eq_true, ↓reduceIte]; cases crit; · exact hFuel _ _
          · rfl

private theorem v3Ext24Apply_preserves_bcCa {st st' : ParsedV3Exts} {oid val : List UInt8}
    {crit : Bool} (hne : oid ≠ oidExtBasicConstraints)
    (h : v3Ext24Apply st oid val crit = some st') : st'.bcCa = st.bcCa := by
  unfold v3Ext24Apply at h; rw [beq_eq_false_iff_ne.mpr hne] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · unfold v3Ku24Step at h; split at h <;> try cases h
    split at h <;> cases h; rfl
  · split at h
    · split at h <;> cases h; rfl
    · split at h
      · split at h <;> cases h; rfl
      · split at h <;> cases h; rfl

private abbrev v3Uid24Step (ver : Nat) (tag : UInt8) (bs : List UInt8) : Option (List UInt8) :=
  match bs with
  | b0 :: _ =>
    if b0 == tag then
      if decide (ver < 1) then none
      else match derGetTlv24 bs tag with
      | some (uid, rest) => if derBitstringValid24 uid then some rest else none
      | none => none
    else some bs
  | [] => some []

private abbrev v3TailAfterUids (ver : Nat) (t2 : List UInt8) : Option ParsedV3Exts :=
  if t2.isEmpty then some {} else if ver != 2 then none
  else match derGetTlv24 t2 0xa3 with
  | some (ew, []) => match derGetTlv24 ew 0x30 with
    | some (es, []) => if es.isEmpty then none else parseV3ExtListWebPki es.length es [] {}
    | _ => none
  | _ => none

private theorem parseV3TailWebPki_eq (bs : List UInt8) (ver : Nat) :
    parseV3TailWebPki bs ver =
      match v3Uid24Step ver 0x81 bs with
      | none => none
      | some t1 => match v3Uid24Step ver 0x82 t1 with
        | none => none | some t2 => v3TailAfterUids ver t2 := by
  have h1 : (match bs with
      | 0x81 :: _ => if decide (ver < 1) then none else match derGetTlv24 bs 0x81 with
        | some (u, r) => if derBitstringValid24 u then some r else none | none => none
      | _ => some bs) = v3Uid24Step ver 0x81 bs := by
    cases bs with
    | nil => rfl
    | cons b0 _ =>
      by_cases h : b0 = 0x81; · subst h; rfl
      · dsimp only [v3Uid24Step]; rw [beq_eq_false_iff_ne.mpr h]
        simp only [Bool.false_eq_true, ↓reduceIte]; split
        · rename_i heq; exact absurd (List.cons.inj heq).1 h
        · rfl
  have h2 : ∀ t1, (match t1 with
      | 0x82 :: _ => if decide (ver < 1) then none else match derGetTlv24 t1 0x82 with
        | some (u, r) => if derBitstringValid24 u then some r else none | none => none
      | _ => some t1) = v3Uid24Step ver 0x82 t1 := fun t1 => by
    cases t1 with
    | nil => rfl
    | cons b0 _ =>
      by_cases h : b0 = 0x82; · subst h; rfl
      · dsimp only [v3Uid24Step]; rw [beq_eq_false_iff_ne.mpr h]
        simp only [Bool.false_eq_true, ↓reduceIte]; split
        · rename_i heq; exact absurd (List.cons.inj heq).1 h
        · rfl
  have h1' : parseV3TailWebPki bs ver =
      match (match bs with
        | 0x81 :: _ => if decide (ver < 1) then none else match derGetTlv24 bs 0x81 with
          | some (u, r) => if derBitstringValid24 u then some r else none | none => none
        | _ => some bs) with
      | none => none
      | some t1 => match (match t1 with
        | 0x82 :: _ => if decide (ver < 1) then none else match derGetTlv24 t1 0x82 with
          | some (u, r) => if derBitstringValid24 u then some r else none | none => none
        | _ => some t1) with | none => none | some t2 => v3TailAfterUids ver t2 := rfl
  rw [h1', h1]; cases v3Uid24Step ver 0x81 bs with
  | none => rfl | some t1 => dsimp only; rw [h2 t1]

/-! ## 3. Compact IL Builders & Master Callee Wrappers -/

private abbrev eAdd64 {rs} (a b : Arg Val i64) (k : Tup Val [i64] → Expr Val Cont rs) :=
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (a, b, ()) } k
private abbrev eCmp64 {rs} (op : CmpOp) (a b : Arg Val i64)
    (k : Tup Val [Ty.bool] → Expr Val Cont rs) :=
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp op i64 Ty.bool rfl, args := (a, b, ()) } k
private abbrev eCmp32 {rs} (op : CmpOp) (a b : Arg Val i32)
    (k : Tup Val [Ty.bool] → Expr Val Cont rs) :=
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp op i32 Ty.bool rfl, args := (a, b, ()) } k
private abbrev eTrunc8 {rs} (a : Arg Val i32) (k : Tup Val [i8] → Expr Val Cont rs) :=
  Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (a, ()) } k
private abbrev eZext32 {rs} (a : Arg Val i8) (k : Tup Val [i32] → Expr Val Cont rs) :=
  Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (a, ()) } k
private abbrev eSext64 {rs} (a : Arg Val i32) (k : Tup Val [i64] → Expr Val Cont rs) :=
  Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (a, ()) } k
private abbrev eCbsZero {rs} (p : BitVec 64) (body : Expr Val Cont rs) :=
  Expr.store (t := i64) (Arg.imm 0#64) (Arg.var p)
    (eAdd64 (Arg.var p) (Arg.imm 8#64) fun q =>
      Expr.store (t := i64) (Arg.imm 0#64) (Arg.var q.fst) body)
private abbrev eDerJnz {rs} (pIn : BitVec 64) (tag32 : BitVec 32) (pOut : BitVec 64)
    (t e : Expr Val Cont rs) :=
  eTrunc8 (Arg.imm tag32) fun tg =>
  Expr.call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
    (Arg.var pIn, Arg.var tg.fst, Arg.var pOut, ()) fun r =>
  eCmp32 .ne (Arg.var r.fst) (Arg.imm 0#32) fun ok => Expr.jnz (Arg.var ok.fst) t e
private abbrev eOidJnz {rs} (pOid : BitVec 64) (b0 b1 b2 : BitVec 32) (t e : Expr Val Cont rs) :=
  eTrunc8 (Arg.imm b0) fun c0 => eTrunc8 (Arg.imm b1) fun c1 => eTrunc8 (Arg.imm b2) fun c2 =>
  Expr.call (as := [i64, i8, i8, i8]) (bs := [i32]) "asym_oid_eq3"
    (Arg.var pOid, Arg.var c0.fst, Arg.var c1.fst, Arg.var c2.fst, ()) fun rc =>
  eCmp32 .ne (Arg.var rc.fst) (Arg.imm 0#32) fun nz => Expr.jnz (Arg.var nz.fst) t e
private abbrev eLoadOff64 {rs} (p off : BitVec 64) (k : Val i64 → Expr Val Cont rs) :=
  eAdd64 (Arg.var p) (Arg.imm off) fun q => Expr.load i64 (Arg.var q.fst) k
private abbrev eDerExact {rs} (pIn : BitVec 64) (tag32 : BitVec 32) (pOut : BitVec 64)
    (t e : Expr Val Cont rs) :=
  eDerJnz pIn tag32 pOut (eLoadOff64 pIn 8#64 fun tl =>
    eCmp64 .ne (Arg.var tl) (Arg.imm 0#64) fun ne0 => .jnz (Arg.var ne0.fst) e t) e
private abbrev eLoadByte0 {rs} (pCbs : BitVec 64) (k : Val i8 → Expr Val Cont rs) :=
  Expr.load i64 (Arg.var pCbs) fun d => eSext64 (Arg.imm 0#32) fun z0 =>
  eAdd64 (Arg.var d) (Arg.var z0.fst) fun a0 => Expr.load i8 (Arg.var a0.fst) k
private abbrev eStoreOff8Imm {rs} (p off : BitVec 64) (v32 : BitVec 32) (k : Expr Val Cont rs) :=
  eAdd64 (Arg.var p) (Arg.imm off) fun a => eTrunc8 (Arg.imm v32) fun v =>
  Expr.store (t := i8) (Arg.var v.fst) (Arg.var a.fst) k
private abbrev eJnzOk {rs} (r : Tup Val [i32, i32]) (t : Expr Val Cont rs)
    (e : Val i32 → Expr Val Cont rs) :=
  eCmp32 .eq (Arg.var r.fst) (Arg.imm 0#32) fun ok => .jnz (Arg.var ok.fst) t (e r.snd.fst)
private abbrev eFail1000 {rs} (d : Cont [i32, i32]) : Expr Val Cont rs :=
  .jump d (Arg.imm 1000#32, Arg.imm 0#32, ())
private abbrev eOk00 {rs} (d : Cont [i32, i32]) : Expr Val Cont rs :=
  .jump d (Arg.imm 0#32, Arg.imm 0#32, ())
private abbrev eJnzNe0 {rs} (r : Tup Val [i32]) (t e : Expr Val Cont rs) :=
  eCmp32 .ne (Arg.var r.fst) (Arg.imm 0#32) fun ok => .jnz (Arg.var ok.fst) t e
private abbrev eJnzOk1000 {rs} (r : Tup Val [i32, i32]) (d : Cont [i32, i32]) : Expr Val Cont rs :=
  eJnzOk r (eOk00 d) (fun v => .jump d (Arg.imm 1000#32, Arg.var v, ()))

private theorem wpRoInd_jnz_eq0_0 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {t e : Expr Val Cont rs}
    (h : wpRoInd ro Γ Ψ Q X t m) :
    wpRoInd ro Γ Ψ Q X
      (eCmp32 .eq (Arg.var 0#32) (Arg.imm 0#32) fun ok => .jnz (Arg.var ok.fst) t e) m :=
  ⟨fun _ => h, fun hf => absurd (show (0#32 == 0#32) = false from hf) (by decide)⟩

private theorem wpRoInd_jnz_eq0_1000 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {t e : Expr Val Cont rs}
    (h : wpRoInd ro Γ Ψ Q X e m) :
    wpRoInd ro Γ Ψ Q X
      (eCmp32 .eq (Arg.var 1000#32) (Arg.imm 0#32) fun ok => .jnz (Arg.var ok.fst) t e) m :=
  ⟨fun ht => absurd (show (1000#32 == 0#32) = true from ht) (by decide), fun _ => h⟩

private theorem wpRoInd_jnz_ugt0_nil {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {len : BitVec 64} {t e : Expr Val Cont rs}
    (h0 : (0 : Nat) = len.toNat) (he : wpRoInd ro Γ Ψ Q X e m) :
    wpRoInd ro Γ Ψ Q X
      (eCmp64 .ugt (Arg.var len) (Arg.imm 0#64) fun g => .jnz (Arg.var g.fst) t e) m := by
  have hl0 : len = 0#64 := BitVec.eq_of_toNat_eq h0.symm
  have hgt : (0#64 : BitVec 64).ult len = false := by rw [hl0]; rfl
  exact ⟨fun ht => absurd (hgt.symm.trans ht) (by decide), fun _ => he⟩

private theorem wpRoInd_jnz_ugt0_cons {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {len : BitVec 64} {x : UInt8} {xs : List UInt8}
    {t e : Expr Val Cont rs}
    (hL : (x :: xs).length = len.toNat) (ht : wpRoInd ro Γ Ψ Q X t m) :
    wpRoInd ro Γ Ψ Q X
      (eCmp64 .ugt (Arg.var len) (Arg.imm 0#64) fun g => .jnz (Arg.var g.fst) t e) m := by
  have hgt : (0#64 : BitVec 64).ult len = true := by
    simp only [BitVec.ult, show (0#64 : BitVec 64).toNat = 0 from rfl, decide_eq_true_eq]
    rw [← hL]; simp
  exact ⟨fun _ => ht, fun hf => absurd (hgt.symm.trans hf) (by decide)⟩

private theorem wpRoInd_jnz_eq0_64_nil {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {len : BitVec 64} {t e : Expr Val Cont rs}
    (h0 : (0 : Nat) = len.toNat) (ht : wpRoInd ro Γ Ψ Q X t m) :
    wpRoInd ro Γ Ψ Q X
      (eCmp64 .eq (Arg.var len) (Arg.imm 0#64) fun g => .jnz (Arg.var g.fst) t e) m := by
  have hl0 : len = 0#64 := BitVec.eq_of_toNat_eq h0.symm
  exact ⟨fun _ => ht, fun hf => absurd (by rw [hl0] at hf; exact hf : (0#64 == 0#64) = false)
    (by decide)⟩

private theorem wpRoInd_jnz_eq0_64_cons {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {len : BitVec 64} {x : UInt8} {xs : List UInt8}
    {t e : Expr Val Cont rs}
    (hL : (x :: xs).length = len.toNat) (he : wpRoInd ro Γ Ψ Q X e m) :
    wpRoInd ro Γ Ψ Q X
      (eCmp64 .eq (Arg.var len) (Arg.imm 0#64) fun g => .jnz (Arg.var g.fst) t e) m := by
  have hNe0 : (len == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro heq; have := congrArg BitVec.toNat heq; rw [← hL] at this
    simp at this
  exact ⟨fun ht => absurd (hNe0.symm.trans ht) (by decide), fun _ => he⟩

private theorem wpRoInd_load_cbs_b0 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {pCbs : BitVec 64} {cbs : CBS} {b0 : UInt8}
    {bsRest : List UInt8} {R F : Mem 64 → Prop} {k : Val i8 → Expr Val Cont rs}
    (hlen : (b0 :: bsRest).length = cbs.len.toNat) (hm : (Eq (cbs.At pCbs) ⋆ R ⋆ F) m)
    (hfb : WebPkiFrameBytesReadable ro m F cbs.data (b0 :: bsRest))
    (hk : wpRoInd ro Γ Ψ Q X (k b0.toBitVec) m) :
    wpRoInd ro Γ Ψ Q X (eLoadByte0 pCbs k) m := by
  have hBr := bytesReadable_of_frame (by fperm hm : (_ ⋆ F) m) hfb
  have hLd0 := load_byte_of_bytesReadable hBr (i := 0) (by simp) (hlen ▸ cbs.len.isLt)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hLd0
  exact ⟨cbs.data, load_cbs_data_ro (p := pCbs) (by fperm hm), b0.toBitVec, by
    dsimp only [Arg.val, lift2, i64]; rw [Base.bv64_signExtend_zero, BitVec.add_zero]
    exact hLd0, hk⟩

private abbrev eOptBool24 {rs ts tsJ} (pCbs : BitVec 64) (eAbsent : Expr Val Cont rs)
    (eFailB : Cont ts → Expr Val Cont rs) (jbBody : Cont ts → Tup Val tsJ → Expr Val Cont rs)
    (eFF e00 : Cont tsJ → Expr Val Cont rs) (kCont : Tup Val ts → Expr Val Cont rs) :=
  eLoadOff64 pCbs 8#64 fun cl => eCmp64 .ugt (Arg.var cl) (Arg.imm 0#64) fun gt0 =>
  Expr.jnz (Arg.var gt0.fst)
    (eLoadByte0 pCbs fun b0 => eZext32 (Arg.var b0) fun w0 =>
     eCmp32 .eq (Arg.var w0.fst) (Arg.imm 1#32) fun eq1 =>
     Expr.jnz (Arg.var eq1.fst)
       (Expr.stackalloc 16 8 (ts := ts) (fun pB dB =>
         eCbsZero pB
           (eDerJnz pCbs 1#32 pB
             (eLoadOff64 pB 8#64 fun bl => eCmp64 .ne (Arg.var bl) (Arg.imm 1#64) fun n1 =>
              Expr.jnz (Arg.var n1.fst) (eFailB dB)
                (Expr.group (sig := [tsJ]) (fun _ => Blocks.cons (jbBody dB) Blocks.nil) fun Jb =>
                 eLoadByte0 pB fun bb1 => eZext32 (Arg.var bb1) fun bw1 =>
                 eCmp32 .eq (Arg.var bw1.fst) (Arg.imm 255#32) fun eff =>
                 Expr.jnz (Arg.var eff.fst) (eFF Jb.fst)
                   (eLoadByte0 pB fun bb2 => eZext32 (Arg.var bb2) fun bw2 =>
                    eCmp32 .ne (Arg.var bw2.fst) (Arg.imm 0#32) fun nz =>
                    Expr.jnz (Arg.var nz.fst) (eFailB dB) (e00 Jb.fst))))
             (eFailB dB))) kCont)
       eAbsent)
    eAbsent

private abbrev eBc24 {rs} (pVal outPtr : BitVec 64) (JDone : Cont [])
    (dVal : Cont [i32, i32]) : Expr Val Cont rs :=
  eStoreOff8Imm outPtr 95#64 1#32
    (.stackalloc 16 8 (ts := [i32, i32]) (fun pBc dBc => eCbsZero pBc
      (eDerExact pVal 48#32 pBc
        (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
          .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => eOk00 dBc) Blocks.nil) fun JPl =>
          eLoadOff64 pBc 8#64 fun bl => eCmp64 .ugt (Arg.var bl) (Arg.imm 0#64) fun bgt =>
          .jnz (Arg.var bgt.fst)
            (.stackalloc 16 8 (ts := [i32, i32]) (fun pPl dPl => eCbsZero pPl
              (eAdd64 (Arg.var outPtr) (Arg.imm 96#64) fun pca =>
               .load i8 (Arg.var pca.fst) fun bca => eZext32 (Arg.var bca) fun wca =>
               eCmp32 .eq (Arg.var wca.fst) (Arg.imm 0#32) fun ca0 =>
               .jnz (Arg.var ca0.fst) (eFail1000 dPl)
                 (eDerExact pBc 2#32 pPl
                   (eAdd64 (Arg.var outPtr) (Arg.imm 80#64) fun ppl =>
                    .call (as := [i64, i64]) (bs := [i32]) "asym_parse_der_uint64_sat"
                      (Arg.var pPl, Arg.var ppl.fst, ()) fun rs =>
                    eJnzNe0 rs (eStoreOff8Imm outPtr 97#64 1#32 (eOk00 dPl)) (eFail1000 dPl))
                   (eFail1000 dPl)))) fun r =>
             eJnzOk r (.jump JPl.fst ()) (fun v => .jump dBc (Arg.imm 1000#32, Arg.var v, ())))
            (.jump JPl.fst ())) Blocks.nil) fun JCa =>
         eOptBool24 (ts := [i32, i32]) (tsJ := []) pBc (.jump JCa.fst ()) eFail1000
           (fun dCa _ => eOk00 dCa) (fun Jc => eStoreOff8Imm outPtr 96#64 1#32 (.jump Jc ()))
           (fun Jc => .jump Jc ())
           (fun r => eJnzOk r (.jump JCa.fst ())
             (fun v => .jump dBc (Arg.imm 1000#32, Arg.var v, ()))))
        (eFail1000 dBc))) fun r =>
     eJnzOk r (.jump JDone ()) (fun v => .jump dVal (Arg.imm 1000#32, Arg.var v, ())))

private abbrev eKu24 {rs} (pVal outPtr : BitVec 64) (JDone : Cont [])
    (dVal : Cont [i32, i32]) : Expr Val Cont rs :=
  eStoreOff8Imm outPtr 98#64 1#32
    (.stackalloc 16 8 (ts := [i32, i32]) (fun pKu dKu => eCbsZero pKu
      (eDerExact pVal 3#32 pKu
        (.call (as := [i64]) (bs := [i32]) "asym_is_valid_bitstring" (Arg.var pKu, ()) fun r1 =>
         eJnzNe0 r1
           (eLoadOff64 pKu 8#64 fun kl => eCmp64 .ult (Arg.var kl) (Arg.imm 2#64) fun lt2 =>
            .jnz (Arg.var lt2.fst) (eFail1000 dKu)
              (eTrunc8 (Arg.imm 0#32) fun nz0 =>
               .group (sig := [[i8, i64]]) (fun Js => Blocks.cons (fun pS =>
                 eLoadOff64 pKu 8#64 fun kl2 =>
                 eCmp64 .ult (Arg.var pS.snd.fst) (Arg.var kl2) fun ltk =>
                 .jnz (Arg.var ltk.fst)
                   (.load i64 (Arg.var pKu) fun kd =>
                    eAdd64 (Arg.var kd) (Arg.var pS.snd.fst) fun ka =>
                    .load i8 (Arg.var ka.fst) fun kb =>
                    eZext32 (Arg.var pS.fst) fun wa => eZext32 (Arg.var kb) fun wb =>
                    .let_ { sig := [i32, i32], code := OpCode.or i32,
                            args := (Arg.var wa.fst, Arg.var wb.fst, ()) } fun wor =>
                    eTrunc8 (Arg.var wor.fst) fun nz1 =>
                    eAdd64 (Arg.var pS.snd.fst) (Arg.imm 1#64) fun i1 =>
                    .jump Js.fst (Arg.var nz1.fst, Arg.var i1.fst, ()))
                   (eZext32 (Arg.var pS.fst) fun wnz =>
                    eCmp32 .eq (Arg.var wnz.fst) (Arg.imm 0#32) fun nzEq =>
                    .jnz (Arg.var nzEq.fst) (eFail1000 dKu)
                      (.load i64 (Arg.var pKu) fun kd1 => eSext64 (Arg.imm 1#32) fun o1 =>
                       eAdd64 (Arg.var kd1) (Arg.var o1.fst) fun ka1 =>
                       .load i8 (Arg.var ka1.fst) fun kb1 =>
                       eAdd64 (Arg.var outPtr) (Arg.imm 99#64) fun okb =>
                       .store (t := i8) (Arg.var kb1) (Arg.var okb.fst) (eOk00 dKu)))) Blocks.nil)
                 fun Js => .jump Js.fst (Arg.var nz0.fst, Arg.imm 1#64, ())))
           (eFail1000 dKu))
        (eFail1000 dKu))) fun r =>
     eJnzOk r (.jump JDone ()) (fun v => .jump dVal (Arg.imm 1000#32, Arg.var v, ())))

private abbrev eSanEkuOther24 {rs} (pOid pVal outPtr : BitVec 64) (crit : Val i8)
    (JDone : Cont []) (dVal : Cont [i32, i32]) : Expr Val Cont rs :=
  .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .jump JDone ()) Blocks.nil) fun J2 =>
  eOidJnz pOid 85#32 29#32 17#32
    (eAdd64 (Arg.var outPtr) (Arg.imm 64#64) fun psan =>
     .call (as := [i64, i64]) (bs := [i32]) "asym_validate_san_ext"
       (Arg.var pVal, Arg.var psan.fst, ()) fun rs =>
     eJnzNe0 rs
       (eStoreOff8Imm outPtr 100#64 1#32 (eAdd64 (Arg.var outPtr) (Arg.imm 101#64) fun psc =>
         .store (t := i8) (Arg.var crit) (Arg.var psc.fst) (.jump J2.fst ())))
       (eFail1000 dVal))
    (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .jump J2.fst ()) Blocks.nil) fun J3 =>
     eOidJnz pOid 85#32 29#32 37#32
       (eAdd64 (Arg.var outPtr) (Arg.imm 88#64) fun peku =>
        .call (as := [i64, i64]) (bs := [i32]) "asym_parse_eku_ext"
          (Arg.var pVal, Arg.var peku.fst, ()) fun re =>
        eJnzNe0 re (eStoreOff8Imm outPtr 102#64 1#32 (.jump J3.fst ())) (eFail1000 dVal))
       (eZext32 (Arg.var crit) fun wc => eJnzNe0 wc (eFail1000 dVal) (.jump J3.fst ())))

private theorem wpRoInd_der24_step {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {pIn pOut : BitVec 64} {tag32 : BitVec 32}
    {tag : UInt8} {cIn : CBS} {bs : List UInt8} {Rest F : Mem 64 → Prop} {t e : Expr Val Cont rs}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hTg : UInt8.ofBitVec (tag32.setWidth 8) = tag := by decide)
    (hiNe : pIn ≠ 0#64) (hoNe : pOut ≠ 0#64) (hdNe : cIn.data ≠ 0#64)
    (hbsLen : bs.length = cIn.len.toNat) (hNW : cIn.data.toNat + bs.length < 2 ^ 64)
    (hm : (Eq (cIn.At pIn) ⋆ region pOut 16 ⋆ Rest ⋆ F) m)
    (hfb : WebPkiFrameBytesReadable ro m F cIn.data bs)
    (hkNone : derGetTlv24 bs tag = none → wpRoInd ro Γ Ψ Q X e m)
    (hkSome : ∀ (val rem : List UInt8) (cIn' cOut : CBS) (m' : Mem 64),
      derGetTlv24 bs tag = some (val, rem) → rem.length < bs.length →
      val.length = cOut.len.toNat → rem.length = cIn'.len.toNat →
      cOut.data ≠ 0#64 → cOut.data.toNat + val.length < 2 ^ 64 →
      cIn'.data ≠ 0#64 → cIn'.data.toNat + rem.length < 2 ^ 64 →
      (Eq (cIn'.At pIn) ⋆ Eq (cOut.At pOut) ⋆ Rest ⋆ F) m' → (∀ a, a ∈ m ↔ a ∈ m') →
      WebPkiFrameBytesReadable ro m' F cIn'.data rem →
      WebPkiFrameBytesReadable ro m' F cOut.data val → wpRoInd ro Γ Ψ Q X t m') :
    wpRoInd ro Γ Ψ Q X (eDerJnz pIn tag32 pOut t e) m := by
  refine wpRoInd_call_der24_u32_jnz hDer hiNe hoNe hdNe hbsLen (by fperm hm)
    (frameBytesReadable_weaken_R hfb fun _ hmr => ⟨Rest, by fperm hmr⟩)
    (fun h => hkNone (hTg ▸ h)) ?_
  intro val rem m' hD hhdr hsum _ _ hm' hdom _ _
  let hdr := bs.length - (val.length + rem.length)
  let cIn' : CBS :=
    { data := cIn.data + BitVec.ofNat 64 hdr + BitVec.ofNat 64 val.length
      len := BitVec.ofNat 64 rem.length }
  let cOut : CBS := { data := cIn.data + BitVec.ofNat 64 hdr, len := BitVec.ofNat 64 val.length }
  have hIn'D : cIn'.data = cIn.data + BitVec.ofNat 64 (hdr + val.length) := by
    simp only [cIn', BitVec.ofNat_add, BitVec.add_assoc]
  have hfbM := frameBytesReadable_ro_inter hfb (mem_inter_ro_of_same_dom hdom)
  have hfbVal : WebPkiFrameBytesReadable ro m' F cOut.data val :=
    (derGetTlv24_some_slice hD).2.2.1.symm ▸ frameBytesReadable_slice hfbM (off := hdr)
      (len := val.length) (by omega) (hbsLen ▸ Nat.le_of_lt cIn.len.isLt)
  have hfbRem : WebPkiFrameBytesReadable ro m' F cIn'.data rem := by
    have h := frameBytesReadable_slice hfbM (off := hdr + val.length) (len := rem.length)
      (by omega) (hbsLen ▸ Nat.le_of_lt cIn.len.isLt)
    rw [← hIn'D, List.take_of_length_le (by simp [List.length_drop, hdr]; omega)] at h
    exact (derGetTlv24_some_slice hD).2.2.2.symm ▸ h
  exact hkSome val rem cIn' cOut m' (hTg ▸ hD) (by omega)
    (by simp [cOut, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := cIn.len.isLt; omega : val.length < 2 ^ 64)])
    (by simp [cIn', BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := cIn.len.isLt; omega : rem.length < 2 ^ 64)])
    (ptr_add_ne_zero hdNe hNW (by omega)) (ptr_add_no_wrap hNW (by omega))
    (hIn'D ▸ ptr_add_ne_zero hdNe hNW (by omega))
    (by rw [hIn'D]; exact ptr_add_no_wrap hNW (by omega)) (by fperm hm') hdom hfbRem hfbVal

private theorem wpRoInd_der24_exact {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {pIn pOut : BitVec 64} {tag32 : BitVec 32}
    {tag : UInt8} {cIn : CBS} {bs : List UInt8} {Rest F : Mem 64 → Prop} {t e : Expr Val Cont rs}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hTg : UInt8.ofBitVec (tag32.setWidth 8) = tag := by decide)
    (hiNe : pIn ≠ 0#64) (hoNe : pOut ≠ 0#64) (hdNe : cIn.data ≠ 0#64)
    (hbsLen : bs.length = cIn.len.toNat) (hNW : cIn.data.toNat + bs.length < 2 ^ 64)
    (hm : (Eq (cIn.At pIn) ⋆ region pOut 16 ⋆ Rest ⋆ F) m)
    (hfb : WebPkiFrameBytesReadable ro m F cIn.data bs)
    (hkFail : ∀ m', (region pIn 16 ⋆ region pOut 16 ⋆ Rest ⋆ F) m' → (∀ a, a ∈ m ↔ a ∈ m') →
      (match derGetTlv24 bs tag with | some (_, []) => False | _ => True) →
      wpRoInd ro Γ Ψ Q X e m')
    (hkOk : ∀ (val : List UInt8) (cOut : CBS) (m' : Mem 64),
      derGetTlv24 bs tag = some (val, []) → val.length = cOut.len.toNat →
      cOut.data ≠ 0#64 → cOut.data.toNat + val.length < 2 ^ 64 →
      (Eq (cOut.At pOut) ⋆ region pIn 16 ⋆ Rest ⋆ F) m' → (∀ a, a ∈ m ↔ a ∈ m') →
      WebPkiFrameBytesReadable ro m' F cOut.data val → wpRoInd ro Γ Ψ Q X t m') :
    wpRoInd ro Γ Ψ Q X (eDerExact pIn tag32 pOut t e) m := by
  refine wpRoInd_der24_step hDer hTg hiNe hoNe hdNe hbsLen hNW hm hfb ?_ ?_
  · intro hNone
    exact hkFail m (by have r := cbs_At_to_region (p := pIn) (by fperm hm); fperm r)
      (fun _ => Iff.rfl) (by rw [hNone]; trivial)
  · intro val rem cIn' cOut m' hD _ hValL hRemL hOutNe hOutNW _ _ hm' hdom _ hfbVal
    refine ⟨cIn'.len, load_cbs_len_ro (p := pIn) (by fperm hm'), ?_⟩
    cases rem with
    | cons _ _ =>
      have hNe0 : (cIn'.len != 0#64) = true := by
        rw [bne_iff_ne]; intro heq; have := congrArg BitVec.toNat heq; rw [← hRemL] at this
        simp at this
      exact ⟨fun _ => hkFail m' (by have r1 := cbs_At_to_region (p := pIn) (by fperm hm')
                                    have r2 := cbs_At_to_region (p := pOut) (by fperm r1); fperm r2)
          hdom (by rw [hD]; trivial), fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
    | nil =>
      have hEq0 : (cIn'.len != 0#64) = false := by
        rw [bne_eq_false_iff_eq]; exact BitVec.eq_of_toNat_eq (by rw [← hRemL]; rfl)
      exact ⟨fun ht => absurd (hEq0.symm.trans ht) (by decide), fun _ =>
        hkOk val cOut m' hD hValL hOutNe hOutNW
          (by have r := cbs_At_to_region (p := pIn) (by fperm hm'); fperm r) hdom hfbVal⟩

private theorem wpRoInd_call_oid_eq3_jnz {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {oidPtr : BitVec 64} {b0 b1 b2 : BitVec 32}
    {cbs : CBS} {oidBs : List UInt8} {R : Mem 64 → Prop} {t e : Expr Val Cont rs}
    (hOid : Γ.Has "asym_oid_eq3" (asymOidEq3PtrSpec ro))
    (hpNe : oidPtr ≠ 0#64) (hlen : oidBs.length = cbs.len.toNat)
    (hm : (Eq (cbs.At oidPtr) ⋆ R) m) (hbr : BytesReadable ro m cbs.data oidBs)
    (ht : oidBs = [UInt8.ofBitVec (b0.setWidth 8), UInt8.ofBitVec (b1.setWidth 8),
      UInt8.ofBitVec (b2.setWidth 8)] → wpRoInd ro Γ Ψ Q X t m)
    (he : oidBs ≠ [UInt8.ofBitVec (b0.setWidth 8), UInt8.ofBitVec (b1.setWidth 8),
      UInt8.ofBitVec (b2.setWidth 8)] → wpRoInd ro Γ Ψ Q X e m) :
    wpRoInd ro Γ Ψ Q X (eOidJnz oidPtr b0 b1 b2 t e) m := by
  change wpRoInd ro Γ Ψ Q X (.call (as := [i64, i8, i8, i8]) (bs := [i32]) "asym_oid_eq3"
    (Arg.var oidPtr, Arg.var (b0.setWidth 8), Arg.var (b1.setWidth 8),
      Arg.var (b2.setWidth 8), ()) fun rc =>
    eCmp32 .ne (Arg.var rc.fst) (Arg.imm 0#32) fun nz => .jnz (Arg.var nz.fst) t e) m
  refine wpRoInd_call_oid_eq3_ptr hOid hpNe hlen hm hbr ?_
  by_cases hEq : oidBs = [UInt8.ofBitVec (b0.setWidth 8), UInt8.ofBitVec (b1.setWidth 8),
      UInt8.ofBitVec (b2.setWidth 8)]
  · rw [ite_eq_left hEq]; exact wpRoInd_jnz_ne0_1 (ht hEq)
  · rw [ite_eq_right hEq]; exact wpRoInd_jnz_ne0_0 (he hEq)

private theorem wpRoInd_call_has_dup_oid {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {startPtr prefixLen curOidPtr : BitVec 64}
    {curCbs : CBS} {pfxBs curOidBs : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hDup : Γ.Has "asym_der_exts_has_dup_oid" (asymDerExtsHasDupOidSpec ro))
    (hNull : webPkiNullReserved ro m) (hm : (Eq (curCbs.At curOidPtr) ⋆ R) m)
    (hpfxLen : pfxBs.length = prefixLen.toNat) (hcurLen : curOidBs.length = curCbs.len.toNat)
    (hStartNe : pfxBs ≠ [] → startPtr ≠ 0#64) (hStartNW : startPtr.toNat + pfxBs.length < 2 ^ 64)
    (hBrPfx : BytesReadable ro m startPtr pfxBs) (hBrCur : BytesReadable ro m curCbs.data curOidBs)
    (hk : wpRoInd ro Γ Ψ Q X
      (k (if derExtsPrefixHasDupOid pfxBs curOidBs then 1#32 else 0#32, ())) m) :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64, i64]) (bs := [i32]) "asym_der_exts_has_dup_oid"
      (Arg.var startPtr, Arg.var prefixLen, Arg.var curOidPtr, ()) k) m := by
  refine wpRoInd_call_has hDup
    (fun r m' => r.1 = (if derExtsPrefixHasDupOid pfxBs curOidBs then 1#32 else 0#32) ∧ m' = m)
    ⟨hNull, curCbs, R, pfxBs, curOidBs, hm, hpfxLen, hcurLen, hStartNe, hStartNW,
      hBrPfx, hBrCur, rfl, rfl⟩
    fun ⟨r, ⟨⟩⟩ m' ⟨hr, hm'⟩ => by subst hr; subst m'; exact hk

private theorem wpRoInd_call_validate_san_ext {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {valPtr outSanPtr : BitVec 64}
    {valCbs : CBS} {bs : List UInt8} {R : Mem 64 → Prop} {k : Tup Val [i32] → Expr Val Cont rs}
    (hSan : Γ.Has "asym_validate_san_ext" (asymValidateSanExtSpec ro))
    (hvNe : valPtr ≠ 0#64) (hoNe : outSanPtr ≠ 0#64) (hNull : webPkiNullReserved ro m)
    (hbsLen : bs.length = valCbs.len.toNat) (hdNe : bs ≠ [] → valCbs.data ≠ 0#64)
    (hNW : valCbs.data.toNat + bs.length < 2 ^ 64)
    (hm : (Eq (valCbs.At valPtr) ⋆ region outSanPtr 16 ⋆ R) m)
    (hfb : WebPkiFrameBytesReadable ro m R valCbs.data bs)
    (hkNone : ∀ m', parseSanExt bs = none → (Eq (valCbs.At valPtr) ⋆ region outSanPtr 16 ⋆ R) m' →
      (∀ a, a ∈ m ↔ a ∈ m') → wpRoInd ro Γ Ψ Q X (k (0#32, ())) m')
    (hkSome : ∀ sans (sanCbs : CBS) m', parseSanExt bs = some sans →
      (Eq (valCbs.At valPtr) ⋆ Eq (sanCbs.At outSanPtr) ⋆ R) m' → (∀ a, a ∈ m ↔ a ∈ m') →
      wpRoInd ro Γ Ψ Q X (k (1#32, ())) m') :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64]) (bs := [i32]) "asym_validate_san_ext"
      (Arg.var valPtr, Arg.var outSanPtr, ()) k) m := by
  obtain ⟨mR, hmSplit, hR⟩ := sep_exists_split (by fperm hm :
    (R ⋆ (Eq (valCbs.At valPtr) ⋆ region outSanPtr 16)) m)
  have hmEq : (Eq (valCbs.At valPtr) ⋆ region outSanPtr 16 ⋆ Eq mR) m := by fperm hmSplit
  have hfbEq : WebPkiFrameBytesReadable ro m (Eq mR) valCbs.data bs :=
    hfb.elim (fun h => Or.inl fun _ hmr => hmr ▸ h mR hR) Or.inr
  let PostS : Post [i32] := fun r m' => match parseSanExt bs with
    | none => r.1 = 0#32 ∧ (Eq (valCbs.At valPtr) ⋆ region outSanPtr 16 ⋆ Eq mR) m'
    | some _ => r.1 = 1#32 ∧ ∃ sanCbs : CBS,
        (Eq (valCbs.At valPtr) ⋆ Eq (sanCbs.At outSanPtr) ⋆ Eq mR) m'
  refine wpRoInd_call_has hSan PostS ?_ ?_
  · dsimp only [asymValidateSanExtSpec, vals, Arg.val]
    rw [ite_eq_right (by intro h; rcases h with h | h; exact hvNe h; exact hoNe h)]
    refine ⟨hNull, valCbs, bs, Eq mR, hbsLen, hdNe, hNW, hmEq, hfbEq, ?_⟩
    cases hP : parseSanExt bs with
    | none => intro m' hm'; dsimp only [PostS]; rw [hP]; exact ⟨rfl, hm'⟩
    | some sans =>
      have h30 : ∃ seq, derGetTlv24 bs 0x30 = some (seq, []) := by
        unfold parseSanExt at hP; cases hD : derGetTlv24 bs 0x30 with
        | none => simp [hD] at hP
        | some p => cases p with
          | mk seq r => cases r with | nil => exact ⟨seq, rfl⟩ | cons _ _ => simp [hD] at hP
      obtain ⟨seq, hD⟩ := h30; rw [hD]
      intro m' hm'; dsimp only [PostS]; rw [hP]; exact ⟨rfl, _, hm'⟩
  · rintro ⟨rc, ⟨⟩⟩ m' hPost; dsimp only [PostS] at hPost
    cases hP : parseSanExt bs with
    | none =>
      rw [hP] at hPost; obtain ⟨rfl, hm'Eq⟩ := hPost
      exact hkNone m' hP (by have h := sep_subst_eq_l (by fperm hm'Eq) hR; fperm h)
        (sep_eq_same_dom (same_dom_sep_2 (fun _ _ => cbs_At_same_dom)
          (fun _ _ => region_same_dom)) hmEq hm'Eq)
    | some sans =>
      rw [hP] at hPost; obtain ⟨rfl, sanCbs, hm'Eq⟩ := hPost
      exact hkSome sans sanCbs m' hP (by have h := sep_subst_eq_l (by fperm hm'Eq) hR; fperm h)
        (sep_eq_same_dom (same_dom_sep_2 (fun _ _ => cbs_At_same_dom)
          (fun _ _ => cbs_region_same_dom)) hmEq hm'Eq)

private theorem wpRoInd_call_parse_eku_ext {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {valPtr outMaskPtr : BitVec 64}
    {valCbs : CBS} {bs : List UInt8} {R : Mem 64 → Prop} {k : Tup Val [i32] → Expr Val Cont rs}
    (hEku : Γ.Has "asym_parse_eku_ext" (asymParseEkuExtSpec ro))
    (hvNe : valPtr ≠ 0#64) (hoNe : outMaskPtr ≠ 0#64)
    (hNull : webPkiNullReserved ro m) (hDisj : m.inter ro.mem = ∅)
    (hbsLen : bs.length = valCbs.len.toNat) (hdNe : bs ≠ [] → valCbs.data ≠ 0#64)
    (hNW : valCbs.data.toNat + bs.length < 2 ^ 64)
    (hm : (Eq (valCbs.At valPtr) ⋆ region outMaskPtr 4 ⋆ R) m)
    (hfb : WebPkiFrameBytesReadable ro m R valCbs.data bs)
    (hkNone : parseEkuExt bs = none → wpRoInd ro Γ Ψ Q X (k (0#32, ())) m)
    (hkSome : ∀ ef m', parseEkuExt bs = some ef →
      (Eq (valCbs.At valPtr) ⋆ cell32 outMaskPtr (ekuFlagsToMask ef) ⋆ R) m' →
      (∀ a, a ∈ m ↔ a ∈ m') → wpRoInd ro Γ Ψ Q X (k (1#32, ())) m') :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64]) (bs := [i32]) "asym_parse_eku_ext"
      (Arg.var valPtr, Arg.var outMaskPtr, ()) k) m := by
  obtain ⟨mR, hmSplit, hR⟩ := sep_exists_split (by fperm hm :
    (R ⋆ (Eq (valCbs.At valPtr) ⋆ region outMaskPtr 4)) m)
  have hmEq : (Eq (valCbs.At valPtr) ⋆ region outMaskPtr 4 ⋆ Eq mR) m := by fperm hmSplit
  have hfbEq : WebPkiFrameBytesReadable ro m (Eq mR) valCbs.data bs :=
    hfb.elim (fun h => Or.inl fun _ hmr => hmr ▸ h mR hR) Or.inr
  let PostE : Post [i32] := fun r m' => match parseEkuExt bs with
    | none => r.1 = 0#32 ∧ m' = m
    | some ef => r.1 = 1#32 ∧
        (Eq (valCbs.At valPtr) ⋆ cell32 outMaskPtr (ekuFlagsToMask ef) ⋆ Eq mR) m'
  refine wpRoInd_call_has hEku PostE ?_ ?_
  · dsimp only [asymParseEkuExtSpec, vals, Arg.val]
    rw [ite_eq_right (by intro h; rcases h with h | h; exact hvNe h; exact hoNe h)]
    refine ⟨hNull, hDisj, valCbs, bs, Eq mR, hbsLen, hdNe, hNW, hmEq, hfbEq, ?_⟩
    cases hP : parseEkuExt bs with
    | none => dsimp only [PostE]; rw [hP]; exact ⟨rfl, rfl⟩
    | some ef => intro m' hm'; dsimp only [PostE]; rw [hP]; exact ⟨rfl, hm'⟩
  · rintro ⟨rc, ⟨⟩⟩ m' hPost; dsimp only [PostE] at hPost
    cases hP : parseEkuExt bs with
    | none => rw [hP] at hPost; obtain ⟨rfl, rfl⟩ := hPost; exact hkNone hP
    | some ef =>
      rw [hP] at hPost; obtain ⟨rfl, hm'Eq⟩ := hPost
      exact hkSome ef m' hP (by have h := sep_subst_eq_l (by fperm hm'Eq) hR; fperm h)
        (sep_eq_same_dom (same_dom_sep_2 (fun _ _ => cbs_At_same_dom)
          (fun _ _ => cell32_region_same_dom)) hmEq hm'Eq)

/-! ## 4. Optional Unique ID, Optional BOOLEAN, & `[3]` Unwrap Stages -/

private theorem wpRoInd_v3_opt_uid24 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {pTbs outPtr : BitVec 64} {out0 : BSSL_X509_PARSED}
    {tag32 : BitVec 32} {tag : UInt8} {tbs : CBS} {bs : List UInt8}
    {Rest F : Mem 64 → Prop} {m : Mem 64} {J : Cont []} {dFail : Cont [i32]}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hBs : Γ.Has "asym_is_valid_bitstring" (asymIsValidBitstringSpec ro))
    (hTg : UInt8.ofBitVec (tag32.setWidth 8) = tag := by decide)
    (hpNe : pTbs ≠ 0#64) (htgFit : tag32.toNat < 256) (hbsLen : bs.length = tbs.len.toNat)
    (hNull : webPkiNullReserved ro m) (hDisj : m.inter ro.mem = ∅)
    (hm : (Eq (tbs.At pTbs) ⋆ Eq (out0.At outPtr) ⋆ Rest ⋆ F) m)
    (hNonEmpty : bs ≠ [] → tbs.data ≠ 0#64 ∧ tbs.data.toNat + bs.length < 2 ^ 64 ∧
      WebPkiFrameBytesReadable ro m F tbs.data bs)
    (hFail : ∀ m', (region pTbs 16 ⋆ Eq (out0.At outPtr) ⋆ Rest ⋆ F) m' →
      v3Uid24Step out0.version.toNat tag bs = none → dFail (0#32, ()) m')
    (hOk : ∀ (tbs' : CBS) (bs' : List UInt8) (m' : Mem 64),
      bs'.length = tbs'.len.toNat → (Eq (tbs'.At pTbs) ⋆ Eq (out0.At outPtr) ⋆ Rest ⋆ F) m' →
      webPkiNullReserved ro m' → m'.inter ro.mem = ∅ →
      (bs' ≠ [] → tbs'.data ≠ 0#64 ∧ tbs'.data.toNat + bs'.length < 2 ^ 64 ∧
        WebPkiFrameBytesReadable ro m' F tbs'.data bs') →
      v3Uid24Step out0.version.toNat tag bs = some bs' → J () m') :
    wpRoInd ro Γ Ψ Q X
      (eLoadOff64 pTbs 8#64 fun tl => eCmp64 .ugt (Arg.var tl) (Arg.imm 0#64) fun gt0 =>
       .jnz (Arg.var gt0.fst)
         (eLoadByte0 pTbs fun b0 => eZext32 (Arg.var b0) fun w0 =>
          eCmp32 .eq (Arg.var w0.fst) (Arg.imm tag32) fun eqT =>
          .jnz (Arg.var eqT.fst)
            (.stackalloc 16 8 (ts := [i32, i32]) (fun pUid dUid =>
              eCbsZero pUid
                (eAdd64 (Arg.var outPtr) (Arg.imm 92#64) fun vp =>
                 .load i8 (Arg.var vp.fst) fun ver => eZext32 (Arg.var ver) fun vw =>
                 eCmp32 .ult (Arg.var vw.fst) (Arg.imm 1#32) fun vlt =>
                 .jnz (Arg.var vlt.fst) (eFail1000 dUid)
                   (eDerJnz pTbs tag32 pUid
                     (.call (as := [i64]) (bs := [i32]) "asym_is_valid_bitstring"
                       (Arg.var pUid, ()) fun r2 =>
                      eJnzNe0 r2 (eOk00 dUid) (eFail1000 dUid))
                     (eFail1000 dUid)))) fun r =>
             eJnzOk r (.jump J ()) (fun v => .jump dFail (Arg.var v, ())))
            (.jump J ()))
         (.jump J ())) m := by
  refine ⟨tbs.len, load_cbs_len_ro (p := pTbs) (by fperm hm), ?_⟩
  cases bs with
  | nil =>
    exact wpRoInd_jnz_ugt0_nil hbsLen
      (hOk tbs [] m hbsLen hm hNull hDisj (fun h => absurd rfl h) rfl)
  | cons b0 bsRest =>
    obtain ⟨hdNe, hNoWrap, hfb⟩ := hNonEmpty (List.cons_ne_nil _ _)
    refine wpRoInd_jnz_ugt0_cons hbsLen
      (wpRoInd_load_cbs_b0 hbsLen (by fperm hm : (Eq (tbs.At pTbs) ⋆ _ ⋆ F) m) hfb ?_)
    by_cases hTag : b0 = tag
    · subst hTag
      have hEq32 : (BitVec.setWidth 32 b0.toBitVec == tag32) = true := by
        rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
        rw [Base.bv_zext_toNat (m := 8) (n := 32) (by decide), UInt8.toNat_toBitVec, ← hTg]
        simp [UInt8.toNat_ofBitVec, BitVec.toNat_setWidth, Nat.mod_eq_of_lt htgFit]
      refine ⟨fun _ => ?_, fun hf => absurd (hEq32.symm.trans hf) (by decide)⟩
      refine wpRoInd_sa_cbs_zero (H := Eq m) rfl fun pUid m1 hm1 hDisj1 hNull1 dUid hdUid => ?_
      obtain ⟨_, hpUidNe⟩ := hNull1 hNull
      have hm1S : (Eq (tbs.At pTbs) ⋆ region pUid 16 ⋆ (Eq (out0.At outPtr) ⋆ Rest) ⋆ F) m1 := by
        have h := sep_subst_eq_l (by fperm hm1) hm; fperm h
      have hRetFail : ∀ mF,
          (region pUid 16 ⋆ region pTbs 16 ⋆ Eq (out0.At outPtr) ⋆ Rest ⋆ F) mF →
          v3Uid24Step out0.version.toNat b0 (b0 :: bsRest) = none →
          dUid (1000#32, 0#32, ()) mF := fun mF hmF hWhy =>
        hdUid (1000#32, 0#32, ()) mF (region pTbs 16 ⋆ Eq (out0.At outPtr) ⋆ Rest ⋆ F)
          (by fperm hmF) fun m' hm' => wpRoInd_jnz_eq0_1000 (hFail m' hm' hWhy)
      refine ⟨out0.version, load_parsed_i8_ro (off := 92) (by decide) out0.slice_version
        (by fperm hm1S), ?_⟩
      by_cases hv : out0.version.toNat < 1
      · have hUlt : (BitVec.setWidth 32 out0.version).ult 1#32 = true := by
          simp only [BitVec.ult, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
            show (1#32 : BitVec 32).toNat = 1 from rfl, decide_eq_true_eq]; exact hv
        exact ⟨fun _ => hRetFail m1
            (by have r := cbs_At_to_region (p := pTbs) (by fperm hm1S); fperm r)
            (by unfold v3Uid24Step; simp [hv]),
          fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
      have hUltF : (BitVec.setWidth 32 out0.version).ult 1#32 = false := by
        simp only [BitVec.ult, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
          show (1#32 : BitVec 32).toNat = 1 from rfl, decide_eq_false_iff_not]; exact hv
      refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
      refine wpRoInd_der24_step hDer hTg hpNe hpUidNe hdNe hbsLen hNoWrap hm1S
        (frameBytesReadable_ro_inter hfb hDisj1) ?_ ?_
      · intro hNone
        exact hRetFail m1 (by have r := cbs_At_to_region (p := pTbs) (by fperm hm1S); fperm r)
          (by unfold v3Uid24Step; simp [show ¬(out0.version.toNat < 1) by omega, hNone])
      · intro uid rem tbs' cUid m2 hD _ hUidL hRemL _ _ hD'Ne hD'NW hm2 hdom2 hfbRem hfbUid
        refine wpRoInd_call_is_valid_bitstring24 hBs hpUidNe hUidL (by fperm hm2)
          (bytesReadable_of_frame (by fperm hm2 : (_ ⋆ F) m2) hfbUid) ?_
        cases hVal : derBitstringValid24 uid
        · exact wpRoInd_jnz_ne0_0 (hRetFail m2
            (by have h := cbs2_to_reg (p1 := pUid) (p2 := pTbs) (by fperm hm2); fperm h)
            (by unfold v3Uid24Step; simp [show ¬(out0.version.toNat < 1) by omega, hD, hVal]))
        · refine wpRoInd_jnz_ne0_1 ?_
          have hm2Pop := pop_region_same_dom hm1
            (by have r := cbs_At_to_region (p := pUid) (by fperm hm2); fperm r :
              ((Eq (tbs'.At pTbs) ⋆ Eq (out0.At outPtr) ⋆ Rest ⋆ F) ⋆ region pUid 16) m2) hdom2
          exact hdUid (0#32, 0#32, ()) m2 _ hm2Pop fun m' ⟨hm', hdom'⟩ =>
            wpRoInd_jnz_eq0_0 (hOk tbs' rem m' hRemL hm' (nullReserved_of_same_dom hdom' hNull)
              (mem_inter_ro_of_same_dom hdom' hDisj)
              (fun _ => ⟨hD'Ne, hD'NW,
                frameBytesReadable_ro_inter hfbRem (fun _ => mem_inter_ro_of_same_dom hdom' hDisj)⟩)
              (by unfold v3Uid24Step; simp [show ¬(out0.version.toNat < 1) by omega, hD, hVal]))
    · have hNe32 : (BitVec.setWidth 32 b0.toBitVec == tag32) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; apply hTag; have := congrArg BitVec.toNat heq
        rw [Base.bv_zext_toNat (m := 8) (n := 32) (by decide), UInt8.toNat_toBitVec] at this
        rw [← hTg]; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt htgFit, this]
      exact ⟨fun ht => absurd (hNe32.symm.trans ht) (by decide), fun _ =>
        hOk tbs (b0 :: bsRest) m hbsLen hm hNull hDisj hNonEmpty
          (by dsimp only [v3Uid24Step]; rw [beq_eq_false_iff_ne.mpr hTag]; rfl)⟩

private theorem wpRoInd_v3_opt_bool24_gen {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts tsJ : List Ty} {Q : Post rs} {X : XPost} {pCbs : BitVec 64} {cbs : CBS}
    {bs : List UInt8} {Rest F : Mem 64 → Prop} {m : Mem 64}
    {eAbsent : Expr Val Cont rs} {eFailB : Cont ts → Expr Val Cont rs}
    {jbBody : Cont ts → Tup Val tsJ → Expr Val Cont rs}
    {eFF e00 : Cont tsJ → Expr Val Cont rs} {kCont : Tup Val ts → Expr Val Cont rs}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hpNe : pCbs ≠ 0#64) (hNull : webPkiNullReserved ro m)
    (hdNe : cbs.data ≠ 0#64) (hNoWrap : cbs.data.toNat + bs.length < 2 ^ 64)
    (hbsLen : bs.length = cbs.len.toNat)
    (hm : (Eq (cbs.At pCbs) ⋆ Rest ⋆ F) m) (hfb : WebPkiFrameBytesReadable ro m F cbs.data bs)
    (hAbsent : v3OptBool24Step bs = some (false, bs) → wpRoInd ro Γ Ψ Q X eAbsent m)
    (hPresent : ∀ (pB : BitVec 64) (m1 : Mem 64) (dB : Cont ts),
      (region pB 16 ⋆ Eq m) m1 →
      (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region pB 16) m_out →
        (∀ m', H' m' → wpRoInd ro Γ Ψ Q X (kCont res) m') → dB res m_out) →
      (∀ mF, (region pB 16 ⋆ region pCbs 16 ⋆ Rest ⋆ F) mF → (∀ a, a ∈ m1 ↔ a ∈ mF) →
        v3OptBool24Step bs = none →
        wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region pB 16) m_out ∧ Q r m')
          (fun g cs xs m_out => (X g cs xs ⋆ region pB 16) m_out) (eFailB dB) mF) ∧
      (∀ (flag : Bool) (cbs' : CBS) (bs' : List UInt8) (m2 : Mem 64),
        bs'.length = cbs'.len.toNat → cbs'.data ≠ 0#64 → cbs'.data.toNat + bs'.length < 2 ^ 64 →
        (Eq (cbs'.At pCbs) ⋆ region pB 16 ⋆ Rest ⋆ F) m2 → (∀ a, a ∈ m1 ↔ a ∈ m2) →
        WebPkiFrameBytesReadable ro m2 F cbs'.data bs' →
        v3OptBool24Step bs = some (flag, bs') →
        wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region pB 16) m_out ∧ Q r m')
          (fun g cs xs m_out => (X g cs xs ⋆ region pB 16) m_out)
          (.group (sig := [tsJ]) (fun _ => Blocks.cons (jbBody dB) Blocks.nil)
            fun Jb => if flag then eFF Jb.fst else e00 Jb.fst) m2)) :
    wpRoInd ro Γ Ψ Q X (eOptBool24 pCbs eAbsent eFailB jbBody eFF e00 kCont) m := by
  refine ⟨cbs.len, load_cbs_len_ro (p := pCbs) (by fperm hm), ?_⟩
  cases bs with
  | nil => exact wpRoInd_jnz_ugt0_nil hbsLen (hAbsent rfl)
  | cons b0 bsRest =>
    refine wpRoInd_jnz_ugt0_cons hbsLen (wpRoInd_load_cbs_b0 hbsLen hm hfb ?_)
    by_cases h01 : b0 = 0x01
    · subst h01; refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
      refine wpRoInd_sa_cbs_zero (H := Eq m) rfl fun pB m1 hm1 hDisj1 hNull1 dB hdB => ?_
      obtain ⟨_, hpBNe⟩ := hNull1 hNull; obtain ⟨hFailB, hOkB⟩ := hPresent pB m1 dB hm1 hdB
      have hm1S : (Eq (cbs.At pCbs) ⋆ region pB 16 ⋆ Rest ⋆ F) m1 := by
        have h := sep_subst_eq_l (by fperm hm1) hm; fperm h
      refine wpRoInd_der24_step hDer (tag := 0x01) (by decide) hpNe hpBNe hdNe hbsLen hNoWrap hm1S
        (frameBytesReadable_ro_inter hfb hDisj1) ?_ ?_
      · intro hNone
        exact hFailB m1 (by have r := cbs_At_to_region (p := pCbs) (by fperm hm1S); fperm r)
          (fun _ => Iff.rfl) (by simp [v3OptBool24Step, hNone])
      · intro bVal rem cbs' cB m2 hD _ hBL hRemL _ _ hD'Ne hD'NW hm2 hdom2 hfbRem hfbB
        have hm2Reg : (region pB 16 ⋆ region pCbs 16 ⋆ Rest ⋆ F) m2 := by
          have h := cbs2_to_reg (p1 := pB) (p2 := pCbs) (by fperm hm2); fperm h
        refine ⟨cB.len, load_cbs_len_ro (p := pB) (by fperm hm2), ?_⟩
        by_cases hbl1 : bVal.length ≠ 1
        · have hNe1 : (cB.len != 1#64) = true := by
            rw [bne_iff_ne]; intro heq; have := congrArg BitVec.toNat heq; rw [← hBL] at this
            exact hbl1 this
          have hNone : v3OptBool24Step (0x01 :: bsRest) = none := by
            unfold v3OptBool24Step; rw [hD]; rcases bVal with _ | ⟨x, _ | ⟨_, _⟩⟩ <;> simp at hbl1 ⊢
          exact ⟨fun _ => hFailB m2 hm2Reg hdom2 hNone,
            fun hf => absurd (hNe1.symm.trans hf) (by decide)⟩
        have hblEq : bVal.length = 1 := Classical.not_not.mp hbl1
        rcases bVal with _ | ⟨bv, _ | ⟨_, _⟩⟩; · simp at hblEq
        · have hEq1 : (cB.len != 1#64) = false := by
            rw [bne_eq_false_iff_eq]; exact BitVec.eq_of_toNat_eq (by rw [← hBL]; rfl)
          refine ⟨fun ht => absurd (hEq1.symm.trans ht) (by decide), fun _ => ?_⟩
          have hm2B : (Eq (cbs'.At pCbs) ⋆ region pB 16 ⋆ Rest ⋆ F) m2 := by
            have r := cbs_At_to_region (p := pB) (by fperm hm2); fperm r
          have hm2P : (Eq (cB.At pB) ⋆ (Eq (cbs'.At pCbs) ⋆ Rest) ⋆ F) m2 := by fperm hm2
          rintro ⟨Jb, ⟨⟩⟩ hJb
          refine wpRoInd_load_cbs_b0 hBL hm2P hfbB ?_
          by_cases hff : bv = 0xff
          · subst hff
            exact ⟨fun _ => hOkB true cbs' rem m2 hRemL hD'Ne hD'NW hm2B hdom2 hfbRem
                (by simp [v3OptBool24Step, hD]) (Jb, ()) hJb, fun hf => absurd hf (by decide)⟩
          have hNeFF : (BitVec.setWidth 32 bv.toBitVec == 255#32) = false := by
            rw [beq_eq_false_iff_ne]; intro heq; exact hff ((bv8_zext32_eq_iff bv 0xff).mp heq)
          refine ⟨fun ht => absurd (hNeFF.symm.trans ht) (by decide),
            fun _ => wpRoInd_load_cbs_b0 hBL hm2P hfbB ?_⟩
          by_cases h00 : bv = 0x00
          · subst h00
            exact ⟨fun ht => absurd ht (by decide), fun _ => hOkB false cbs' rem m2 hRemL hD'Ne
                hD'NW hm2B hdom2 hfbRem (by simp [v3OptBool24Step, hD]) (Jb, ()) hJb⟩
          have hNe00 : (BitVec.setWidth 32 bv.toBitVec != 0#32) = true := by
            rw [bne_iff_ne]; intro heq; exact h00 ((bv8_zext32_eq_iff bv 0x00).mp heq)
          exact ⟨fun _ => hFailB m2 hm2Reg hdom2
              (by unfold v3OptBool24Step; rw [hD]; simp [hff, h00]),
            fun hf => absurd (hNe00.symm.trans hf) (by decide)⟩
        · simp at hblEq
    · have hNe01 : (BitVec.setWidth 32 b0.toBitVec == 1#32) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; exact h01 ((bv8_zext32_eq_iff b0 0x01).mp heq)
      refine ⟨fun ht => absurd (hNe01.symm.trans ht) (by decide), fun _ => hAbsent ?_⟩
      unfold v3OptBool24Step; split
      · rename_i heq; exact absurd (List.cons.inj heq).1 h01
      · rfl

private theorem wpRoInd_v3_exts_unwrap24 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {pTbs pEw pEs : BitVec 64}
    {tbs2 : CBS} {t2 : List UInt8} {Rest F : Mem 64 → Prop} {m : Mem 64}
    {eFail next : Expr Val Cont rs}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hpTbsNe : pTbs ≠ 0#64) (hpEwNe : pEw ≠ 0#64) (hpEsNe : pEs ≠ 0#64)
    (hd2Ne : tbs2.data ≠ 0#64) (ht2Len : t2.length = tbs2.len.toNat)
    (h2NW : tbs2.data.toNat + t2.length < 2 ^ 64)
    (hm : (Eq (tbs2.At pTbs) ⋆ region pEw 16 ⋆ region pEs 16 ⋆ Rest ⋆ F) m)
    (hfb : WebPkiFrameBytesReadable ro m F tbs2.data t2)
    (hFail : ∀ m', (region pTbs 16 ⋆ region pEw 16 ⋆ region pEs 16 ⋆ Rest ⋆ F) m' →
      (match derGetTlv24 t2 0xa3 with
       | some (ew, []) =>
         match derGetTlv24 ew 0x30 with | some (_ :: _, []) => False | _ => True
       | _ => True) → wpRoInd ro Γ Ψ Q X eFail m')
    (hNext : ∀ (ewBs esBs : List UInt8) (cEs0 : CBS) (m8 : Mem 64),
      derGetTlv24 t2 0xa3 = some (ewBs, []) → derGetTlv24 ewBs 0x30 = some (esBs, []) →
      esBs ≠ [] → esBs.length = cEs0.len.toNat →
      cEs0.data ≠ 0#64 → cEs0.data.toNat + esBs.length < 2 ^ 64 →
      (Eq (cEs0.At pEs) ⋆ region pEw 16 ⋆ region pTbs 16 ⋆ Rest ⋆ F) m8 →
      (∀ a, a ∈ m ↔ a ∈ m8) → WebPkiFrameBytesReadable ro m8 F cEs0.data esBs →
      wpRoInd ro Γ Ψ Q X next m8) :
    wpRoInd ro Γ Ψ Q X
      (eDerExact pTbs 163#32 pEw
        (eDerExact pEw 48#32 pEs
          (eLoadOff64 pEs 8#64 fun sl3 => eCmp64 .eq (Arg.var sl3) (Arg.imm 0#64) fun eq3 =>
           .jnz (Arg.var eq3.fst) eFail next) eFail)
        eFail) m := by
  refine wpRoInd_der24_exact hDer (tag := 0xa3) (by decide) hpTbsNe hpEwNe hd2Ne ht2Len h2NW
    (by fperm hm : (Eq (tbs2.At pTbs) ⋆ region pEw 16 ⋆ (region pEs 16 ⋆ Rest) ⋆ F) m) hfb ?_ ?_
  · intro m' hm' _ hBad
    refine hFail m' (by fperm hm') ?_
    cases hA : derGetTlv24 t2 0xa3 with
    | none => trivial
    | some p => rcases p with ⟨ew, r⟩; cases r with
      | cons _ _ => trivial | nil => exact False.elim (by rw [hA] at hBad; exact hBad)
  · intro ewBs cEw m7 hDa3 hEwLen hEwNe hEwNW hm7 hdom7 hfbEw
    refine wpRoInd_der24_exact hDer (tag := 0x30) (by decide) hpEwNe hpEsNe hEwNe hEwLen hEwNW
      (by fperm hm7 : (Eq (cEw.At pEw) ⋆ region pEs 16 ⋆ (region pTbs 16 ⋆ Rest) ⋆ F) m7)
      hfbEw ?_ ?_
    · intro m' hm' _ hBad
      refine hFail m' (by fperm hm') ?_
      rw [hDa3]; dsimp only; cases h30 : derGetTlv24 ewBs 0x30 with
      | none => trivial
      | some p =>
        rcases p with ⟨es, _ | _⟩
        · exact False.elim (by rw [h30] at hBad; exact hBad)
        · cases es <;> trivial
    · intro esBs cEs0 m8 hD30 hEsLen hEsNe hEsNW hm8 hdom8 hfbEs
      refine ⟨cEs0.len, load_cbs_len_ro (p := pEs) (by fperm hm8), ?_⟩
      cases esBs with
      | nil =>
        exact wpRoInd_jnz_eq0_64_nil hEsLen
          (hFail m8 (by have r := cbs_At_to_region (p := pEs) (by fperm hm8); fperm r)
            (by rw [hDa3]; dsimp only; rw [hD30]; trivial))
      | cons e0 eRest =>
        exact wpRoInd_jnz_eq0_64_cons hEsLen
          (hNext ewBs (e0 :: eRest) cEs0 m8 hDa3 hD30 (List.cons_ne_nil _ _) hEsLen
            hEsNe hEsNW (by fperm hm8) (fun a => (hdom7 a).trans (hdom8 a)) hfbEs)
/-! ## 5. Extension Loop-Body Stage Theorems -/

private theorem wpRoInd_v3_ext_prefix24 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {pEs pExt pOid extsStart pfxLen : BitVec 64}
    {cEs : CBS} {pfxBs curBs : List UInt8} {seen : List (List UInt8)}
    {Rest F : Mem 64 → Prop} {m : Mem 64} {eFail next : Expr Val Cont rs}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hDup : Γ.Has "asym_der_exts_has_dup_oid" (asymDerExtsHasDupOidSpec ro))
    (hpEsNe : pEs ≠ 0#64) (hpExtNe : pExt ≠ 0#64) (hpOidNe : pOid ≠ 0#64)
    (hNull : webPkiNullReserved ro m)
    (hEsNe : cEs.data ≠ 0#64) (hcurLen : curBs.length = cEs.len.toNat)
    (hEsNW : cEs.data.toNat + curBs.length < 2 ^ 64)
    (hPfxLen : pfxBs.length = pfxLen.toNat) (hPfxNe : pfxBs ≠ [] → extsStart ≠ 0#64)
    (hPfxNW : extsStart.toNat + pfxBs.length < 2 ^ 64) (hPfxInv : DerExtsPfx pfxBs seen)
    (hm : (Eq (cEs.At pEs) ⋆ region pExt 16 ⋆ region pOid 16 ⋆ Rest ⋆ F) m)
    (hfb : WebPkiFrameBytesReadable ro m F cEs.data curBs)
    (hfbPfx : WebPkiFrameBytesReadable ro m F extsStart pfxBs)
    (hFail : ∀ m', (region pOid 16 ⋆ region pExt 16 ⋆ region pEs 16 ⋆ Rest ⋆ F) m' →
      (match derGetTlv24 curBs 0x30 with
       | none => True
       | some (ext0, _) =>
         match derGetTlv24 ext0 0x06 with
         | some (o0 :: oRest, _) => seen.contains (o0 :: oRest) = true
         | _ => True) → wpRoInd ro Γ Ψ Q X eFail m')
    (hNext : ∀ (ext0 restExts ext1 : List UInt8) (o0 : UInt8) (oRest : List UInt8)
      (cEs' cExt1 cOid : CBS) (mE : Mem 64),
      derGetTlv24 curBs 0x30 = some (ext0, restExts) →
      derGetTlv24 ext0 0x06 = some (o0 :: oRest, ext1) →
      seen.contains (o0 :: oRest) = false → restExts.length < curBs.length →
      restExts.length = cEs'.len.toNat → ext1.length = cExt1.len.toNat →
      (o0 :: oRest).length = cOid.len.toNat →
      cEs'.data ≠ 0#64 → cEs'.data.toNat + restExts.length < 2 ^ 64 →
      cExt1.data ≠ 0#64 → cExt1.data.toNat + ext1.length < 2 ^ 64 →
      (Eq (cExt1.At pExt) ⋆ Eq (cOid.At pOid) ⋆ Eq (cEs'.At pEs) ⋆ Rest ⋆ F) mE →
      (∀ a, a ∈ m ↔ a ∈ mE) →
      WebPkiFrameBytesReadable ro mE F cEs'.data restExts →
      WebPkiFrameBytesReadable ro mE F cOid.data (o0 :: oRest) →
      WebPkiFrameBytesReadable ro mE F cExt1.data ext1 →
      wpRoInd ro Γ Ψ Q X next mE) :
    wpRoInd ro Γ Ψ Q X
      (eDerJnz pEs 48#32 pExt
        (eDerJnz pExt 6#32 pOid
          (eLoadOff64 pOid 8#64 fun ol => eCmp64 .eq (Arg.var ol) (Arg.imm 0#64) fun oeq0 =>
           .jnz (Arg.var oeq0.fst) eFail
             (.call (as := [i64, i64, i64]) (bs := [i32]) "asym_der_exts_has_dup_oid"
               (Arg.var extsStart, Arg.var pfxLen, Arg.var pOid, ()) fun r3 =>
              eCmp32 .ne (Arg.var r3.fst) (Arg.imm 0#32) fun dup =>
              .jnz (Arg.var dup.fst) eFail next))
          eFail)
        eFail) m := by
  refine wpRoInd_der24_step hDer (tag := 0x30) (by decide) hpEsNe hpExtNe hEsNe hcurLen hEsNW
    (by fperm hm : (Eq (cEs.At pEs) ⋆ region pExt 16 ⋆ (region pOid 16 ⋆ Rest) ⋆ F) m) hfb ?_ ?_
  · intro hNone
    exact hFail m (by have r := cbs_At_to_region (p := pEs) (by fperm hm); fperm r)
      (by simp [hNone])
  · intro ext0 restExts cEs' cExt0 mD hDExt hRestLt hExtL hRestL hExtNe hExtNW hEs'Ne hEs'NW
      hmD hdomD hfbRestM hfbExt0M
    refine wpRoInd_der24_step hDer (tag := 0x06) (by decide) hpExtNe hpOidNe hExtNe hExtL hExtNW
      (by fperm hmD : (Eq (cExt0.At pExt) ⋆ region pOid 16 ⋆ (Eq (cEs'.At pEs) ⋆ Rest) ⋆ F) mD)
      hfbExt0M ?_ ?_
    · intro hNone
      exact hFail mD (by have h := cbs2_to_reg (p1 := pExt) (p2 := pEs) (by fperm hmD); fperm h)
        (by simp [hDExt, hNone])
    · intro oidBs ext1 cExt1 cOid mE hDOid _ hOidL hExt1L _ _ hExt1Ne hExt1NW
        hmE hdomE hfbExt1M hfbOidM
      refine ⟨cOid.len, load_cbs_len_ro (p := pOid) (by fperm hmE), ?_⟩
      cases oidBs with
      | nil =>
        refine wpRoInd_jnz_eq0_64_nil hOidL (hFail mE ?_ (by simp [hDExt, hDOid]))
        have r1 := cbs2_to_reg (p1 := pOid) (p2 := pExt) (by fperm hmE)
        have r2 := cbs_At_to_region (p := pEs) (by fperm r1); fperm r2
      | cons o0 oRest =>
        refine wpRoInd_jnz_eq0_64_cons hOidL ?_
        have hdomDE : ∀ a, a ∈ m ↔ a ∈ mE := fun a => (hdomD a).trans (hdomE a)
        refine wpRoInd_call_has_dup_oid hDup (nullReserved_of_same_dom hdomDE hNull)
          (by fperm hmE) hPfxLen hOidL hPfxNe hPfxNW
          (bytesReadable_of_frame (by fperm hmE : (_ ⋆ F) mE)
            (frameBytesReadable_ro_inter hfbPfx (mem_inter_ro_of_same_dom hdomDE)))
          (bytesReadable_of_frame (by fperm hmE : (_ ⋆ F) mE) hfbOidM) ?_
        rw [derExtsPrefixHasDupOid_of_pfx hPfxInv (o0 :: oRest)]
        cases hCont : seen.contains (o0 :: oRest)
        · exact wpRoInd_jnz_ne0_0 (hNext ext0 restExts ext1 o0 oRest cEs' cExt1 cOid mE hDExt hDOid
            hCont hRestLt hRestL hExt1L hOidL hEs'Ne hEs'NW hExt1Ne hExt1NW (by fperm hmE) hdomDE
            (frameBytesReadable_ro_inter hfbRestM (mem_inter_ro_of_same_dom hdomE)) hfbOidM
            hfbExt1M)
        · refine wpRoInd_jnz_ne0_1
            (hFail mE ?_ (by rw [hDExt]; dsimp only; rw [hDOid]; exact hCont))
          have r1 := cbs2_to_reg (p1 := pOid) (p2 := pExt) (by fperm hmE)
          have r2 := cbs_At_to_region (p := pEs) (by fperm r1); fperm r2

/-- BasicConstraints (`2.5.29.19`) extension branch. -/
private theorem wpRoInd_v3_ext_bc24 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {pVal outPtr : BitVec 64} {out0 out : BSSL_X509_PARSED}
    {cVal : CBS} {valBs : List UInt8} {st : ParsedV3Exts} {Rest F : Mem 64 → Prop} {m : Mem 64}
    {JDone : Cont []} {dVal : Cont [i32, i32]}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hSat : Γ.Has "asym_parse_der_uint64_sat" (asymParseDerUint64SatSpec ro))
    (hpValNe : pVal ≠ 0#64) (hOutPlNe : outPtr + 80#64 ≠ 0#64) (hNull : webPkiNullReserved ro m)
    (hValNe : cVal.data ≠ 0#64) (hValLen : valBs.length = cVal.len.toNat)
    (hValNW : cVal.data.toNat + valBs.length < 2 ^ 64)
    (hMatch : ParsedOutMatchesExts out0 out st) (hCa0 : st.bcCa = false)
    (hm : (Eq (cVal.At pVal) ⋆ Eq (out.At outPtr) ⋆ Rest ⋆ F) m)
    (hfb : WebPkiFrameBytesReadable ro m F cVal.data valBs)
    (hFail : ∀ m', (region pVal 16 ⋆ region outPtr 200 ⋆ Rest ⋆ F) m' →
      v3Bc24Step st valBs = none → dVal (1000#32, 0#32, ()) m')
    (hOk : ∀ (st' : ParsedV3Exts) (out' : BSSL_X509_PARSED) (m' : Mem 64),
      v3Bc24Step st valBs = some st' → ParsedOutMatchesExts out0 out' st' →
      (region pVal 16 ⋆ Eq (out'.At outPtr) ⋆ Rest ⋆ F) m' → (∀ a, a ∈ m ↔ a ∈ m') →
      JDone () m') :
    wpRoInd ro Γ Ψ Q X (eBc24 pVal outPtr JDone dVal) m := by
  let out1 := out.set_seen_bc 1#8
  obtain ⟨hs1, hm1, hdom1⟩ := store_parsed_i8 (out := out) (out' := out1) (off := 95) 1#8
    (by decide) (out.set_seen_bc_toBytes 1#8) (by fperm hm)
  refine ⟨hs1, ?_⟩
  let m1 := storeMem m i8 (outPtr + 95#64) 1#8
  have hm1' : (Eq (cVal.At pVal) ⋆ Eq (out1.At outPtr) ⋆ Rest ⋆ F) m1 := by fperm hm1
  have hNull1 := nullReserved_of_same_dom hdom1 hNull
  have hfb1 := frameBytesReadable_ro_inter hfb (mem_inter_ro_of_same_dom hdom1)
  change wpRoInd ro Γ Ψ Q X _ m1
  refine wpRoInd_sa_cbs_zero (H := Eq m1) rfl fun pBc m2 hm2 hDisj2 hNull2 dBc hdBc => ?_
  obtain ⟨hNull2', hpBcNe⟩ := hNull2 hNull1
  have hm2S : (Eq (cVal.At pVal) ⋆ region pBc 16 ⋆ (Eq (out1.At outPtr) ⋆ Rest) ⋆ F) m2 := by
    have h := sep_subst_eq_l (by fperm hm2) hm1'; fperm h
  have hRetFail : ∀ mF, (region pBc 16 ⋆ region pVal 16 ⋆ region outPtr 200 ⋆ Rest ⋆ F) mF →
      v3Bc24Step st valBs = none → dBc (1000#32, 0#32, ()) mF := fun mF hmF hN =>
    hdBc (1000#32, 0#32, ()) mF (region pVal 16 ⋆ region outPtr 200 ⋆ Rest ⋆ F) (by fperm hmF)
      fun m' hm' => wpRoInd_jnz_eq0_1000 (hFail m' hm' hN)
  refine wpRoInd_der24_exact hDer (tag := 0x30) (by decide) hpValNe hpBcNe hValNe hValLen hValNW
    hm2S (frameBytesReadable_ro_inter hfb1 hDisj2) ?_ ?_
  · intro mF hmF _ hBad
    exact hRetFail mF (by have r := parsed_At_to_region (p := outPtr) (by fperm hmF); fperm r)
      (der24_exact_bad hBad)
  · intro bc0 cBc0 m3 hD30 hBc0Len hBc0Ne hBc0NW hm3 hdom3 hfbBc0
    have hOut1Ca : out1.bc_ca = 0#8 := by have h := hMatch.bc_ca; rw [hCa0] at h; exact h
    have hOut1Match : ∀ (ca : Bool), ParsedOutMatchesExts out0
        (if ca then out1.set_bc_ca 1#8 else out1) { st with seenBc := true, bcCa := ca } := by
      intro ca; cases ca
      · exact { hMatch with seen_bc := rfl, bc_ca := hOut1Ca }
      · exact { hMatch with seen_bc := rfl, bc_ca := rfl }
    refine wpRoInd_join_group (fun () m4 =>
        ∃ (ca : Bool) (cBc1 : CBS) (bc1 : List UInt8) (out2 : BSSL_X509_PARSED),
          bc1.length = cBc1.len.toNat ∧ cBc1.data ≠ 0#64 ∧
          cBc1.data.toNat + bc1.length < 2 ^ 64 ∧
          out2 = (if ca then out1.set_bc_ca 1#8 else out1) ∧
          (Eq (cBc1.At pBc) ⋆ Eq (out2.At outPtr) ⋆ region pVal 16 ⋆ Rest ⋆ F) m4 ∧
          (∀ a, a ∈ m2 ↔ a ∈ m4) ∧ WebPkiFrameBytesReadable ro m4 F cBc1.data bc1 ∧
          v3OptBool24Step bc0 = some (ca, bc1)) ?_ ?_
    · rintro _ ⟨⟩ m4 ⟨ca, cBc1, bc1, out2, hBc1Len, hBc1Ne, hBc1NW, hOut2Eq, hm4, hdom4,
        hfbBc1, hOptCa⟩
      refine wpRoInd_join_group (fun () m5 =>
          ∃ (st' : ParsedV3Exts) (out' : BSSL_X509_PARSED),
            v3BcPl24Step st ca bc1 = some st' ∧ ParsedOutMatchesExts out0 out' st' ∧
            (region pBc 16 ⋆ region pVal 16 ⋆ Eq (out'.At outPtr) ⋆ Rest ⋆ F) m5 ∧
            (∀ a, a ∈ m2 ↔ a ∈ m5)) ?_ ?_
      · rintro _ ⟨⟩ m5 ⟨st', out', hPlStep, hM', hm5, hdom5⟩
        have hm5Pop := pop_region_same_dom hm2
          (by fperm hm5 : ((region pVal 16 ⋆ Eq (out'.At outPtr) ⋆ Rest ⋆ F) ⋆
            region pBc 16) m5) hdom5
        exact hdBc (0#32, 0#32, ()) m5 _ hm5Pop fun m' ⟨hm', hdom'⟩ =>
          wpRoInd_jnz_eq0_0 (hOk st' out' m' (by simp [v3Bc24Step, hD30, hOptCa, hPlStep])
            hM' hm' (fun a => (hdom1 a).trans (hdom' a)))
      · intro JPl hJPl
        refine ⟨cBc1.len, load_cbs_len_ro (p := pBc) (by fperm hm4), ?_⟩
        cases bc1 with
        | nil =>
          refine wpRoInd_jnz_ugt0_nil hBc1Len
            (hJPl () m4 ⟨{ st with seenBc := true, bcCa := ca }, out2, rfl,
              hOut2Eq ▸ hOut1Match ca, ?_, hdom4⟩)
          have r := cbs_At_to_region (p := pBc) (by fperm hm4); fperm r
        | cons b1 b1Rest =>
          refine wpRoInd_jnz_ugt0_cons hBc1Len ?_
          refine wpRoInd_sa_cbs_zero (H := Eq m4) rfl fun pPl m5 hm5 hDisj5 hNull5 dPl hdPl => ?_
          obtain ⟨_, hpPlNe⟩ := hNull5 (nullReserved_of_same_dom hdom4 hNull2')
          have hm5S : (Eq (cBc1.At pBc) ⋆ region pPl 16 ⋆
              (Eq (out2.At outPtr) ⋆ region pVal 16 ⋆ Rest) ⋆ F) m5 := by
            have h := sep_subst_eq_l (by fperm hm5) hm4; fperm h
          have hRetPlFail : ∀ mF,
              (region pPl 16 ⋆ region pBc 16 ⋆ region pVal 16 ⋆ region outPtr 200 ⋆ Rest ⋆ F) mF →
              v3BcPl24Step st ca (b1 :: b1Rest) = none →
              dPl (1000#32, 0#32, ()) mF := fun mF hmF hN =>
            hdPl (1000#32, 0#32, ()) mF
              (region pBc 16 ⋆ region pVal 16 ⋆ region outPtr 200 ⋆ Rest ⋆ F) (by fperm hmF)
              fun m' hm' => wpRoInd_jnz_eq0_1000
                (hRetFail m' hm' (by simp [v3Bc24Step, hD30, hOptCa, hN]))
          refine ⟨out2.bc_ca, load_parsed_i8_ro (off := 96) (by decide) out2.slice_bc_ca
            (by fperm hm5S), ?_⟩
          cases ca with
          | false =>
            have hEq0T : (BitVec.setWidth 32 out2.bc_ca == 0#32) = true := by
              rw [hOut2Eq, ite_eq_right Bool.false_ne_true, hOut1Ca]; rfl
            exact ⟨fun _ => hRetPlFail m5
                (by have h := cbs_parsed_to_reg (p1 := pBc) (p2 := outPtr) (by fperm hm5S); fperm h)
                (by simp [v3BcPl24Step]), fun hf => absurd (hEq0T.symm.trans hf) (by decide)⟩
          | true =>
            have hEq0F : (BitVec.setWidth 32 out2.bc_ca == 0#32) = false := by
              rw [show out2.bc_ca = 1#8 by rw [hOut2Eq]; rfl]; decide
            refine ⟨fun ht => absurd (hEq0F.symm.trans ht) (by decide), fun _ => ?_⟩
            refine wpRoInd_der24_exact hDer (tag := 0x02) (by decide) hpBcNe hpPlNe hBc1Ne hBc1Len
              hBc1NW hm5S (frameBytesReadable_ro_inter hfbBc1 hDisj5) ?_ ?_
            · intro mF hmF _ hBad
              refine hRetPlFail mF
                (by have r := parsed_At_to_region (p := outPtr) (by fperm hmF); fperm r) ?_
              unfold v3BcPl24Step
              simp only [List.isEmpty_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact der24_exact_bad hBad
            · intro plBs cPl m6 hD02 hPlLen _ _ hm6 hdom6 hfbPl
              have hm6Foc := parsed_focus_region (out := out2) (p := outPtr) (off := 80) (len := 8)
                (by decide) (by fperm hm6 : (Eq (out2.At outPtr) ⋆
                  (Eq (cPl.At pPl) ⋆ region pBc 16 ⋆ region pVal 16 ⋆ Rest ⋆ F)) m6)
              change wpRoInd ro Γ Ψ _ _ (.call (as := [i64, i64]) (bs := [i32])
                "asym_parse_der_uint64_sat" (Arg.var pPl, Arg.var (outPtr + 80#64), ()) _) m6
              refine wpRoInd_call_parse_uint64_sat24 hSat hpPlNe hOutPlNe hPlLen
                (by fperm hm6) (by fperm hm6Foc : (region (outPtr + 80#64) 8 ⋆
                  (parsedRest out2 outPtr 80 8 ⋆ Eq (cPl.At pPl) ⋆ region pBc 16 ⋆
                    region pVal 16 ⋆ Rest ⋆ F)) m6)
                (bytesReadable_of_frame (by fperm hm6 : (_ ⋆ F) m6) hfbPl) ?_ ?_
              · intro hNone
                refine wpRoInd_jnz_ne0_0 (hRetPlFail m6 ?_ (by simp [v3BcPl24Step, hD02, hNone]))
                have h := cbs_parsed_to_reg (p1 := pPl) (p2 := outPtr) (by fperm hm6); fperm h
              · intro plVal m7 hSatOk hm7 hdom7
                refine wpRoInd_jnz_ne0_1 ?_
                let out3 := out2.set_pathlen (BitVec.ofNat 64 plVal)
                have hm7Out : (Eq (out3.At outPtr) ⋆ (Eq (cPl.At pPl) ⋆ region pBc 16 ⋆
                    region pVal 16 ⋆ Rest ⋆ F)) m7 := by
                  dsimp only [cell64] at hm7
                  exact parsed_repack_bytes (out := out2) (out' := out3) (p := outPtr)
                    (off := 80) (len := 8) (by decide) (Int.toBytes_length 8 _)
                    (out2.set_pathlen_toBytes (BitVec.ofNat 64 plVal)) (by fperm hm7)
                let out4 := out3.set_has_pathlen 1#8
                obtain ⟨hs4, hm8, hdom8⟩ := store_parsed_i8 (out := out3) (out' := out4)
                  (off := 97) 1#8 (by decide) (out3.set_has_pathlen_toBytes 1#8) hm7Out
                refine ⟨hs4, ?_⟩
                have hm8Pop := pop_region_same_dom hm5
                  (by have r1 := cbs_At_to_region (p := pPl) (by fperm hm8); fperm r1 :
                    ((region pBc 16 ⋆ region pVal 16 ⋆ Eq (out4.At outPtr) ⋆ Rest ⋆ F) ⋆
                      region pPl 16) _)
                  (fun a => (hdom6 a).trans ((hdom7 a).trans (hdom8 a)))
                have hM2 := hOut1Match true; rw [← hOut2Eq] at hM2
                let stPl : ParsedV3Exts :=
                  { st with seenBc := true, bcCa := true, pathlen? := some plVal }
                exact hdPl (0#32, 0#32, ()) _ _ hm8Pop fun m' ⟨hm', hdom'⟩ =>
                  wpRoInd_jnz_eq0_0 (hJPl () m' ⟨stPl, out4,
                    by simp [stPl, v3BcPl24Step, hD02, hSatOk],
                    { hM2 with has_pathlen := rfl, pathlen := rfl },
                    hm', fun a => (hdom4 a).trans (hdom' a)⟩)
    · intro JCa hJCa
      refine wpRoInd_v3_opt_bool24_gen hDer hpBcNe (nullReserved_of_same_dom hdom3 hNull2')
        hBc0Ne hBc0NW hBc0Len
        (by fperm hm3 : (Eq (cBc0.At pBc) ⋆ (Eq (out1.At outPtr) ⋆ region pVal 16 ⋆ Rest) ⋆ F) m3)
        hfbBc0 ?_ ?_
      · intro hAbs
        exact hJCa () m3 ⟨false, cBc0, bc0, out1, hBc0Len, hBc0Ne, hBc0NW, rfl,
          by fperm hm3, hdom3, hfbBc0, hAbs⟩
      · intro pCa mA dCa hmA hdCa
        refine ⟨fun mF hmF _ hNone =>
            hdCa (1000#32, 0#32, ()) mF
              (region pBc 16 ⋆ region outPtr 200 ⋆ region pVal 16 ⋆ Rest ⋆ F)
              (by have r := parsed_At_to_region (p := outPtr) (by fperm hmF); fperm r)
              fun m' hm' => wpRoInd_jnz_eq0_1000
                (hRetFail m' (by fperm hm') (by simp [v3Bc24Step, hD30, hNone])),
          fun flag cBc1 bc1 mB hBc1Len hBc1Ne hBc1NW hmB hdomB hfbB hOpt => ?_⟩
        refine wpRoInd_join_group (fun () mC =>
            let out2 := if flag then out1.set_bc_ca 1#8 else out1
            (∀ a, a ∈ mA ↔ a ∈ mC) ∧
            (Eq (cBc1.At pBc) ⋆ Eq (out2.At outPtr) ⋆ region pCa 16 ⋆
              region pVal 16 ⋆ Rest ⋆ F) mC) ?_ ?_
        · rintro _ ⟨⟩ mC ⟨hdomC, hmC⟩
          let out2 := if flag then out1.set_bc_ca 1#8 else out1
          have hmPop := pop_region_same_dom hmA
            (by fperm hmC : ((Eq (cBc1.At pBc) ⋆ Eq (out2.At outPtr) ⋆ region pVal 16 ⋆
              Rest ⋆ F) ⋆ region pCa 16) mC) hdomC
          exact hdCa (0#32, 0#32, ()) mC _ hmPop fun m' ⟨hm', hdom'⟩ =>
            wpRoInd_jnz_eq0_0 (hJCa () m' ⟨flag, cBc1, bc1, out2, hBc1Len, hBc1Ne, hBc1NW, rfl,
              hm', fun a => (hdom3 a).trans (hdom' a),
              frameBytesReadable_ro_inter hfbB (mem_inter_ro_of_sub fun a ha =>
                (hdomB a).mp (mem_of_sep_eq_l (by fperm hmA : (Eq m3 ⋆ region pCa 16) mA)
                  ((hdom' a).mpr ha))), hOpt⟩)
        · intro Jc hJc
          cases flag with
          | false => exact hJc () mB ⟨hdomB, by fperm hmB⟩
          | true =>
            obtain ⟨hsC, hmC, hdomC⟩ := store_parsed_i8 (out := out1) (out' := out1.set_bc_ca 1#8)
              (off := 96) 1#8 (by decide) (out1.set_bc_ca_toBytes 1#8) (by fperm hmB)
            refine ⟨hsC, hJc () _ ⟨fun a => (hdomB a).trans (hdomC a), ?_⟩⟩
            change (Eq (cBc1.At pBc) ⋆ Eq ((out1.set_bc_ca 1#8).At outPtr) ⋆ region pCa 16 ⋆
              region pVal 16 ⋆ Rest ⋆ F) (storeMem mB i8 (outPtr + 96#64) 1#8)
            fperm hmC

/-- KeyUsage (`2.5.29.15`) extension branch. -/
private theorem wpRoInd_v3_ext_ku24 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {pVal outPtr : BitVec 64} {out0 out : BSSL_X509_PARSED}
    {cVal : CBS} {valBs : List UInt8} {st : ParsedV3Exts} {Rest F : Mem 64 → Prop} {m : Mem 64}
    {JDone : Cont []} {dVal : Cont [i32, i32]}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hBs : Γ.Has "asym_is_valid_bitstring" (asymIsValidBitstringSpec ro))
    (hpValNe : pVal ≠ 0#64) (hNull : webPkiNullReserved ro m)
    (hValNe : cVal.data ≠ 0#64) (hValLen : valBs.length = cVal.len.toNat)
    (hValNW : cVal.data.toNat + valBs.length < 2 ^ 64) (hMatch : ParsedOutMatchesExts out0 out st)
    (hm : (Eq (cVal.At pVal) ⋆ Eq (out.At outPtr) ⋆ Rest ⋆ F) m)
    (hfb : WebPkiFrameBytesReadable ro m F cVal.data valBs)
    (hFail : ∀ m', (region pVal 16 ⋆ region outPtr 200 ⋆ Rest ⋆ F) m' →
      v3Ku24Step st valBs = none → dVal (1000#32, 0#32, ()) m')
    (hOk : ∀ (st' : ParsedV3Exts) (out' : BSSL_X509_PARSED) (m' : Mem 64),
      v3Ku24Step st valBs = some st' → ParsedOutMatchesExts out0 out' st' →
      (region pVal 16 ⋆ Eq (out'.At outPtr) ⋆ Rest ⋆ F) m' → (∀ a, a ∈ m ↔ a ∈ m') →
      JDone () m') :
    wpRoInd ro Γ Ψ Q X (eKu24 pVal outPtr JDone dVal) m := by
  let out1 := out.set_seen_ku 1#8
  obtain ⟨hs1, hm1, hdom1⟩ := store_parsed_i8 (out := out) (out' := out1) (off := 98) 1#8
    (by decide) (out.set_seen_ku_toBytes 1#8) (by fperm hm)
  refine ⟨hs1, ?_⟩
  let m1 := storeMem m i8 (outPtr + 98#64) 1#8
  have hm1' : (Eq (cVal.At pVal) ⋆ Eq (out1.At outPtr) ⋆ Rest ⋆ F) m1 := by fperm hm1
  have hNull1 := nullReserved_of_same_dom hdom1 hNull
  have hfb1 := frameBytesReadable_ro_inter hfb (mem_inter_ro_of_same_dom hdom1)
  change wpRoInd ro Γ Ψ Q X _ m1
  refine wpRoInd_sa_cbs_zero (H := Eq m1) rfl fun pKu m2 hm2 hDisj2 hNull2 dKu hdKu => ?_
  obtain ⟨_, hpKuNe⟩ := hNull2 hNull1
  have hm2S : (Eq (cVal.At pVal) ⋆ region pKu 16 ⋆ (Eq (out1.At outPtr) ⋆ Rest) ⋆ F) m2 := by
    have h := sep_subst_eq_l (by fperm hm2) hm1'; fperm h
  have hRetFail : ∀ mF, (region pKu 16 ⋆ region pVal 16 ⋆ region outPtr 200 ⋆ Rest ⋆ F) mF →
      v3Ku24Step st valBs = none → dKu (1000#32, 0#32, ()) mF := fun mF hmF hN =>
    hdKu (1000#32, 0#32, ()) mF (region pVal 16 ⋆ region outPtr 200 ⋆ Rest ⋆ F) (by fperm hmF)
      fun m' hm' => wpRoInd_jnz_eq0_1000 (hFail m' hm' hN)
  refine wpRoInd_der24_exact hDer (tag := 0x03) (by decide) hpValNe hpKuNe hValNe hValLen hValNW
    hm2S (frameBytesReadable_ro_inter hfb1 hDisj2) ?_ ?_
  · intro mF hmF _ hBad
    exact hRetFail mF (by have r := parsed_At_to_region (p := outPtr) (by fperm hmF); fperm r)
      (der24_exact_bad hBad)
  · intro kuBs cKu m3 hD03 hKuLen _ _ hm3 hdom3 hfbKu
    have hKuFit : kuBs.length < 2 ^ 64 := hKuLen ▸ cKu.len.isLt
    have hm3Reg : (region pKu 16 ⋆ region pVal 16 ⋆ region outPtr 200 ⋆ Rest ⋆ F) m3 := by
      have h := cbs_parsed_to_reg (p1 := pKu) (p2 := outPtr) (by fperm hm3); fperm h
    have hBrKu := bytesReadable_of_frame (by fperm hm3 : (_ ⋆ F) m3) hfbKu
    refine wpRoInd_call_is_valid_bitstring24 hBs hpKuNe hKuLen (by fperm hm3) hBrKu ?_
    cases hBsOk : derBitstringValid24 kuBs
    · exact wpRoInd_jnz_ne0_0 (hRetFail m3 hm3Reg (by simp [v3Ku24Step, hD03, hBsOk]))
    · refine wpRoInd_jnz_ne0_1 ?_
      refine ⟨cKu.len, load_cbs_len_ro (p := pKu) (by fperm hm3), ?_⟩
      by_cases hLt2 : kuBs.length < 2
      · have hLtT : cKu.len.ult 2#64 = true := by
          simp only [BitVec.ult, show (2#64 : BitVec 64).toNat = 2 from rfl, decide_eq_true_eq]
          omega
        exact ⟨fun _ => hRetFail m3 hm3Reg (by simp [v3Ku24Step, hD03, hBsOk, hLt2]),
          fun hf => absurd (hLtT.symm.trans hf) (by decide)⟩
      have hLtF : cKu.len.ult 2#64 = false := by
        simp only [BitVec.ult, show (2#64 : BitVec 64).toNat = 2 from rfl,
          decide_eq_false_iff_not]; omega
      refine ⟨fun ht => absurd (hLtF.symm.trans ht) (by decide), fun _ => ?_⟩
      refine wpRoInd_loop_pure (α := UInt8 × Nat)
        (proj := fun s => (s.1.toBitVec, BitVec.ofNat 64 s.2, ()))
        (μ := fun s => kuBs.length - s.2)
        (Inv := fun s => 1 ≤ s.2 ∧ s.2 ≤ kuBs.length ∧
          ((kuBs.drop s.2).foldl (· ||| ·) s.1 != 0) = (kuBs.drop 1).any (· != 0))
        (hentry := fun J hJ => hJ (0, 1) ⟨Nat.le_refl _, by dsimp only; omega,
          by dsimp only; rw [foldl_or_ne_zero_iff]; rfl⟩)
        (hbody := fun J ⟨acc, i⟩ hInvAll ih => ?_)
      rcases hInvAll with ⟨hi1, hiLe, hInv⟩; dsimp only at hi1 hiLe hInv; simp only [Blocks.get]
      refine ⟨cKu.len, load_cbs_len_ro (p := pKu) (by fperm hm3), ?_⟩
      by_cases hlt : i < kuBs.length
      · have hUlt : (BitVec.ofNat 64 i).ult cKu.len = true := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            decide_eq_true_eq]; omega
        refine ⟨fun _ => ?_, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
        let b := kuBs[i]'hlt; have hLd := load_byte_of_bytesReadable hBrKu (i := i) hlt hKuFit
        refine ⟨cKu.data, load_cbs_data_ro (p := pKu) (by fperm hm3), b.toBitVec, hLd, ?_⟩
        dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i32, i64]
        rw [bv8_or_zext32_trunc8 acc b, bv64_add_one_eq i (by omega)]
        rw [List.drop_eq_getElem_cons hlt, List.foldl_cons] at hInv
        exact ih (acc ||| b, i + 1) (by dsimp only; omega)
          ⟨by dsimp only; omega, by dsimp only; omega, hInv⟩
      · have hUltF : (BitVec.ofNat 64 i).ult cKu.len = false := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            decide_eq_false_iff_not]; omega
        refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
        rw [List.drop_eq_nil_of_le (by omega), List.foldl_nil] at hInv
        by_cases hAcc0 : acc = 0
        · have hEq0T : (BitVec.setWidth 32 acc.toBitVec == 0#32) = true := by rw [hAcc0]; rfl
          have hAnyF : (kuBs.drop 1).any (· != 0) = false := by rw [← hInv, hAcc0]; rfl
          exact ⟨fun _ => hRetFail m3 hm3Reg
              (by unfold v3Ku24Step; rw [hD03]; dsimp only; rw [hBsOk, hAnyF]; simp),
            fun hf => absurd (hEq0T.symm.trans hf) (by decide)⟩
        have hEq0F : (BitVec.setWidth 32 acc.toBitVec == 0#32) = false := by
          rw [beq_eq_false_iff_ne]; intro heq; exact hAcc0 ((bv8_zext32_eq_iff acc 0).mp heq)
        refine ⟨fun ht => absurd (hEq0F.symm.trans ht) (by decide), fun _ => ?_⟩
        have hAnyT : (kuBs.drop 1).any (· != 0) = true := by rw [← hInv]; exact bne_iff_ne.mpr hAcc0
        have hLd1 : loadVal (roLoadMem ro.mem m3) i8 (cKu.data + BitVec.signExtend 64 1#32) =
            some (kuBs[1]'(by omega)).toBitVec := by
          rw [show BitVec.signExtend 64 1#32 = BitVec.ofNat 64 1 by decide]
          exact load_byte_of_bytesReadable hBrKu (i := 1) (by omega) hKuFit
        refine ⟨cKu.data, load_cbs_data_ro (p := pKu) (by fperm hm3),
          (kuBs[1]'(by omega)).toBitVec, hLd1, ?_⟩
        let b1 := kuBs[1]'(by omega); let out2 := out1.set_ku_byte1 b1.toBitVec
        obtain ⟨hs2, hm4, hdom4⟩ := store_parsed_i8 (out := out1) (out' := out2) (off := 99)
          b1.toBitVec (by decide) (out1.set_ku_byte1_toBytes b1.toBitVec) (by fperm hm3)
        refine ⟨hs2, ?_⟩
        have hm4Pop := pop_region_same_dom hm2
          (by have r1 := cbs_At_to_region (p := pKu) (by fperm hm4); fperm r1 :
            ((region pVal 16 ⋆ Eq (out2.At outPtr) ⋆ Rest ⋆ F) ⋆ region pKu 16) _)
          (fun a => (hdom3 a).trans (hdom4 a))
        have hGet1 : kuBs.getD 1 0 = b1 := by
          rcases kuBs with _ | ⟨_, _ | ⟨x, _⟩⟩ <;> simp at hLt2 ⊢; rfl
        have hStepS : v3Ku24Step st valBs = some { st with kuByte1? := some b1 } := by
          unfold v3Ku24Step; rw [hD03]; dsimp only
          rw [hBsOk, show decide (kuBs.length < 2) = false by simp; omega, hAnyT, hGet1]; rfl
        exact hdKu (0#32, 0#32, ()) _ _ hm4Pop fun m' ⟨hm', hdom'⟩ =>
          wpRoInd_jnz_eq0_0 (hOk { st with kuByte1? := some b1 } out2 m' hStepS
            { hMatch with seen_ku := rfl, ku_byte1 := rfl } hm'
            (fun a => (hdom1 a).trans (hdom' a)))

/-- SAN (`2.5.29.17`), EKU (`2.5.29.37`), and unknown-extension critical-flag branches. -/
private theorem wpRoInd_v3_ext_san_eku_other24 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {pOid pVal outPtr : BitVec 64}
    {out0 out : BSSL_X509_PARSED} {cOid cVal : CBS} {oidBs valBs : List UInt8}
    {crit : Bool} {st : ParsedV3Exts} {Rest F : Mem 64 → Prop} {m : Mem 64}
    {JDone : Cont []} {dVal : Cont [i32, i32]}
    (hOid : Γ.Has "asym_oid_eq3" (asymOidEq3PtrSpec ro))
    (hSan : Γ.Has "asym_validate_san_ext" (asymValidateSanExtSpec ro))
    (hEku : Γ.Has "asym_parse_eku_ext" (asymParseEkuExtSpec ro))
    (hpOidNe : pOid ≠ 0#64) (hpValNe : pVal ≠ 0#64)
    (hOutSanNe : outPtr + 64#64 ≠ 0#64) (hOutEkuNe : outPtr + 88#64 ≠ 0#64)
    (hNull : webPkiNullReserved ro m) (hDisj : m.inter ro.mem = ∅)
    (hOidLen : oidBs.length = cOid.len.toNat) (hValLen : valBs.length = cVal.len.toNat)
    (hValNe : cVal.data ≠ 0#64) (hValNW : cVal.data.toNat + valBs.length < 2 ^ 64)
    (hNotBc : oidBs ≠ oidExtBasicConstraints) (hNotKu : oidBs ≠ oidExtKeyUsage)
    (hMatch : ParsedOutMatchesExts out0 out st)
    (hm : (Eq (cOid.At pOid) ⋆ Eq (cVal.At pVal) ⋆ Eq (out.At outPtr) ⋆ Rest ⋆ F) m)
    (hfbOid : WebPkiFrameBytesReadable ro m F cOid.data oidBs)
    (hfbVal : WebPkiFrameBytesReadable ro m F cVal.data valBs)
    (hFail : ∀ m', (region pOid 16 ⋆ region pVal 16 ⋆ region outPtr 200 ⋆ Rest ⋆ F) m' →
      v3Ext24Apply st oidBs valBs crit = none → dVal (1000#32, 0#32, ()) m')
    (hOk : ∀ (st' : ParsedV3Exts) (out' : BSSL_X509_PARSED) (m' : Mem 64),
      v3Ext24Apply st oidBs valBs crit = some st' → ParsedOutMatchesExts out0 out' st' →
      (region pOid 16 ⋆ region pVal 16 ⋆ Eq (out'.At outPtr) ⋆ Rest ⋆ F) m' →
      (∀ a, a ∈ m ↔ a ∈ m') → JDone () m') :
    wpRoInd ro Γ Ψ Q X (eSanEkuOther24 pOid pVal outPtr (boolU8 crit) JDone dVal) m := by
  have hApply : v3Ext24Apply st oidBs valBs crit =
      if oidBs == oidExtSubjectAltName then
        match parseSanExt valBs with
        | some sans => some { st with san? := some sans, sanCritical := crit } | none => none
      else if oidBs == oidExtExtendedKeyUsage then
        match parseEkuExt valBs with | some eku => some { st with eku? := some eku } | none => none
      else if crit then none else some st := by
    unfold v3Ext24Apply
    simp only [beq_eq_false_iff_ne.mpr hNotBc, beq_eq_false_iff_ne.mpr hNotKu,
      Bool.false_eq_true, ↓reduceIte]
  have hBrOid := bytesReadable_of_frame (by fperm hm : (_ ⋆ F) m) hfbOid
  refine wpRoInd_join_group (fun () m' =>
      ∃ (st' : ParsedV3Exts) (out' : BSSL_X509_PARSED),
        v3Ext24Apply st oidBs valBs crit = some st' ∧ ParsedOutMatchesExts out0 out' st' ∧
        (region pOid 16 ⋆ region pVal 16 ⋆ Eq (out'.At outPtr) ⋆ Rest ⋆ F) m' ∧
        (∀ a, a ∈ m ↔ a ∈ m')) ?_ ?_
  · rintro _ ⟨⟩ m' ⟨st', out', hSt', hM', hm', hdom'⟩; exact hOk st' out' m' hSt' hM' hm' hdom'
  · intro J2 hJ2
    refine wpRoInd_call_oid_eq3_jnz hOid hpOidNe hOidLen (by fperm hm) hBrOid ?_ ?_
    · intro hIsSan
      have hSanEq : oidBs = oidExtSubjectAltName := hIsSan
      have hmFoc := parsed_focus_region (out := out) (p := outPtr) (off := 64) (len := 16)
        (by decide) (by fperm hm : (Eq (out.At outPtr) ⋆
          (Eq (cOid.At pOid) ⋆ Eq (cVal.At pVal) ⋆ Rest ⋆ F)) m)
      have hfbSan : WebPkiFrameBytesReadable ro m
          (parsedRest out outPtr 64 16 ⋆ Eq (cOid.At pOid) ⋆ Rest ⋆ F) cVal.data valBs :=
        frameBytesReadable_weaken_R hfbVal fun _ hmr =>
          ⟨parsedRest out outPtr 64 16 ⋆ Eq (cOid.At pOid) ⋆ Rest, by fperm hmr⟩
      change wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64]) (bs := [i32]) "asym_validate_san_ext"
        (Arg.var pVal, Arg.var (outPtr + 64#64), ()) _) m
      refine wpRoInd_call_validate_san_ext hSan hpValNe hOutSanNe hNull hValLen (fun _ => hValNe)
        hValNW (by fperm hmFoc) hfbSan ?_ ?_
      · intro m1 hNone hm1 _
        refine wpRoInd_jnz_ne0_0 (hFail m1 ?_ (by rw [hApply, hSanEq]; simp [hNone]))
        have h1 := parsed_repack_region (out := out) (p := outPtr) (off := 64) (len := 16)
          (by decide) (by fperm hm1 : (region (outPtr + 64#64) 16 ⋆ parsedRest out outPtr 64 16 ⋆
            (Eq (cVal.At pVal) ⋆ Eq (cOid.At pOid) ⋆ Rest ⋆ F)) m1)
        have r := cbs2_to_reg (p1 := pVal) (p2 := pOid) (by fperm h1); fperm r
      · intro sans sanCbs m1 hSome hm1 hdom1
        refine wpRoInd_jnz_ne0_1 ?_
        let out1 := out.set_san_seq sanCbs
        have hm1Out : (Eq (out1.At outPtr) ⋆ (Eq (cVal.At pVal) ⋆ Eq (cOid.At pOid) ⋆
            Rest ⋆ F)) m1 :=
          parsed_repack_bytes (out := out) (out' := out1) (p := outPtr) (off := 64) (len := 16)
            (by decide) (by simp [CBS.toBytes, Int.toBytes_length]) (out.set_san_seq_toBytes sanCbs)
            (by fperm hm1 : (Eq (sanCbs.toBytes.At (outPtr + 64#64)) ⋆
              parsedRest out outPtr 64 16 ⋆ (Eq (cVal.At pVal) ⋆ Eq (cOid.At pOid) ⋆
                Rest ⋆ F)) m1)
        let out2 := out1.set_seen_san 1#8
        obtain ⟨hs2, hm2, hdom2⟩ := store_parsed_i8 (out := out1) (out' := out2) (off := 100) 1#8
          (by decide) (out1.set_seen_san_toBytes 1#8) hm1Out
        refine ⟨hs2, ?_⟩
        let out3 := out2.set_san_critical (boolU8 crit)
        obtain ⟨hs3, hm3, hdom3⟩ := store_parsed_i8 (out := out2) (out' := out3) (off := 101)
          (boolU8 crit) (by decide) (out2.set_san_critical_toBytes (boolU8 crit)) hm2
        refine ⟨hs3, hJ2 () _ ⟨{ st with san? := some sans, sanCritical := crit }, out3,
          by rw [hApply, hSanEq]; simp [hSome],
          { hMatch with seen_san := rfl, san_critical := rfl }, ?_,
          fun a => (hdom1 a).trans ((hdom2 a).trans (hdom3 a))⟩⟩
        have r := cbs2_to_reg (p1 := pVal) (p2 := pOid) (by fperm hm3)
        change (region pOid 16 ⋆ region pVal 16 ⋆ Eq (out3.At outPtr) ⋆ Rest ⋆ F)
          (storeMem (storeMem m1 i8 (outPtr + 100#64) 1#8) i8 (outPtr + 101#64) (boolU8 crit))
        fperm r
    · intro hNotSan
      have hNotSan' : oidBs ≠ oidExtSubjectAltName := hNotSan
      refine wpRoInd_join_group (fun () m' =>
          ∃ (st' : ParsedV3Exts) (out' : BSSL_X509_PARSED),
            v3Ext24Apply st oidBs valBs crit = some st' ∧ ParsedOutMatchesExts out0 out' st' ∧
            (region pOid 16 ⋆ region pVal 16 ⋆ Eq (out'.At outPtr) ⋆ Rest ⋆ F) m' ∧
            (∀ a, a ∈ m ↔ a ∈ m')) ?_ ?_
      · rintro _ ⟨⟩ m' hP; exact hJ2 () m' hP
      · intro J3 hJ3
        refine wpRoInd_call_oid_eq3_jnz hOid hpOidNe hOidLen (by fperm hm) hBrOid ?_ ?_
        · intro hIsEku
          have hEkuEq : oidBs = oidExtExtendedKeyUsage := hIsEku
          have hmFoc := parsed_focus_region (out := out) (p := outPtr) (off := 88) (len := 4)
            (by decide) (by fperm hm : (Eq (out.At outPtr) ⋆
              (Eq (cOid.At pOid) ⋆ Eq (cVal.At pVal) ⋆ Rest ⋆ F)) m)
          have hfbEku : WebPkiFrameBytesReadable ro m
              (parsedRest out outPtr 88 4 ⋆ Eq (cOid.At pOid) ⋆ Rest ⋆ F) cVal.data valBs :=
            frameBytesReadable_weaken_R hfbVal fun _ hmr =>
              ⟨parsedRest out outPtr 88 4 ⋆ Eq (cOid.At pOid) ⋆ Rest, by fperm hmr⟩
          change wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64]) (bs := [i32]) "asym_parse_eku_ext"
            (Arg.var pVal, Arg.var (outPtr + 88#64), ()) _) m
          refine wpRoInd_call_parse_eku_ext hEku hpValNe hOutEkuNe hNull hDisj hValLen
            (fun _ => hValNe) hValNW (by fperm hmFoc) hfbEku ?_ ?_
          · intro hNone
            refine wpRoInd_jnz_ne0_0 (hFail m ?_ (by
              rw [hApply, beq_eq_false_iff_ne.mpr hNotSan', hEkuEq]; simp [hNone]))
            have r1 := cbs2_to_reg (p1 := pVal) (p2 := pOid) (by fperm hm)
            have r2 := parsed_At_to_region (p := outPtr) (by fperm r1); fperm r2
          · intro ef m1 hSome hm1 hdom1
            refine wpRoInd_jnz_ne0_1 ?_
            let out1 := out.set_eku_mask (ekuFlagsToMask ef)
            have hm1B : (Eq ((Int.toBytes 4 (ekuFlagsToMask ef).toInt).At (outPtr + 88#64)) ⋆
                parsedRest out outPtr 88 4 ⋆
                (Eq (cVal.At pVal) ⋆ Eq (cOid.At pOid) ⋆ Rest ⋆ F)) m1 := by
              rw [show cell32 (outPtr + 88#64) (ekuFlagsToMask ef) =
                  Eq ((Int.toBytes 4 (ekuFlagsToMask ef).toInt).At (outPtr + 88#64)) by
                dsimp only [cell32]; rw [cell_i32_eq_bytes]; rfl] at hm1; fperm hm1
            have hm1Out : (Eq (out1.At outPtr) ⋆ (Eq (cVal.At pVal) ⋆ Eq (cOid.At pOid) ⋆
                Rest ⋆ F)) m1 :=
              parsed_repack_bytes (out := out) (out' := out1) (p := outPtr) (off := 88) (len := 4)
                (by decide) (Int.toBytes_length 4 _) (out.set_eku_mask_toBytes (ekuFlagsToMask ef))
                hm1B
            let out2 := out1.set_seen_eku 1#8
            obtain ⟨hs2, hm2, hdom2⟩ := store_parsed_i8 (out := out1) (out' := out2) (off := 102)
              1#8 (by decide) (out1.set_seen_eku_toBytes 1#8) hm1Out
            refine ⟨hs2, hJ3 () _ ⟨{ st with eku? := some ef }, out2,
              by rw [hApply, beq_eq_false_iff_ne.mpr hNotSan', hEkuEq]; simp [hSome],
              { hMatch with seen_eku := rfl, eku_mask := rfl }, ?_,
              fun a => (hdom1 a).trans (hdom2 a)⟩⟩
            have r := cbs2_to_reg (p1 := pVal) (p2 := pOid) (by fperm hm2)
            change (region pOid 16 ⋆ region pVal 16 ⋆ Eq (out2.At outPtr) ⋆ Rest ⋆ F)
              (storeMem m1 i8 (outPtr + 102#64) 1#8)
            fperm r
        · intro hNotEku
          have hNotEku' : oidBs ≠ oidExtExtendedKeyUsage := hNotEku
          have hApp : v3Ext24Apply st oidBs valBs crit = if crit then none else some st := by
            rw [hApply, beq_eq_false_iff_ne.mpr hNotSan', beq_eq_false_iff_ne.mpr hNotEku']; rfl
          cases crit
          · exact ⟨fun ht => absurd ht (by decide), fun _ => hJ3 () m ⟨st, out, hApp, hMatch,
              by have r := cbs2_to_reg (p1 := pVal) (p2 := pOid) (by fperm hm); fperm r,
              fun _ => Iff.rfl⟩⟩
          · refine ⟨fun _ => hFail m ?_ hApp, fun hf => absurd hf (by decide)⟩
            have r1 := cbs2_to_reg (p1 := pVal) (p2 := pOid) (by fperm hm)
            have r2 := parsed_At_to_region (p := outPtr) (by fperm r1); fperm r2

/-! ## 6. Extension Loop Driver & Main Entry Proof (`asym_parse_v3_extensions_wp`) -/

private abbrev v3ExtDispatchExpr (pOid pVal outPtr : BitVec 64) (crit : Val i8)
    (dVal : Cont [i32, i32]) : Expr Val Cont [i32] :=
  .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => eOk00 dVal) Blocks.nil) fun JDone =>
  eOidJnz pOid 85#32 29#32 19#32 (eBc24 pVal outPtr JDone.fst dVal)
    (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .jump JDone.fst ()) Blocks.nil) fun J1 =>
     eOidJnz pOid 85#32 29#32 15#32 (eKu24 pVal outPtr J1.fst dVal)
       (eSanEkuOther24 pOid pVal outPtr crit J1.fst dVal))

private theorem wpRoInd_v3_ext_dispatch24 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {pOid pVal outPtr : BitVec 64}
    {out0 out : BSSL_X509_PARSED} {cOid cVal : CBS} {oidBs valBs : List UInt8}
    {crit : Bool} {st : ParsedV3Exts} {Rest F : Mem 64 → Prop} {m : Mem 64}
    {dVal : Cont [i32, i32]}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hBs : Γ.Has "asym_is_valid_bitstring" (asymIsValidBitstringSpec ro))
    (hOid : Γ.Has "asym_oid_eq3" (asymOidEq3PtrSpec ro))
    (hSat : Γ.Has "asym_parse_der_uint64_sat" (asymParseDerUint64SatSpec ro))
    (hSan : Γ.Has "asym_validate_san_ext" (asymValidateSanExtSpec ro))
    (hEku : Γ.Has "asym_parse_eku_ext" (asymParseEkuExtSpec ro))
    (hpOidNe : pOid ≠ 0#64) (hpValNe : pVal ≠ 0#64)
    (hOutOffNe : ∀ off, off < 200 → outPtr + BitVec.ofNat 64 off ≠ 0#64)
    (hNull : webPkiNullReserved ro m) (hDisj : m.inter ro.mem = ∅)
    (hOidLen : oidBs.length = cOid.len.toNat) (hValLen : valBs.length = cVal.len.toNat)
    (hValNe : cVal.data ≠ 0#64) (hValNW : cVal.data.toNat + valBs.length < 2 ^ 64)
    (hMatch : ParsedOutMatchesExts out0 out st)
    (hBcFresh : oidBs = oidExtBasicConstraints → st.bcCa = false)
    (hm : (Eq (cOid.At pOid) ⋆ Eq (cVal.At pVal) ⋆ Eq (out.At outPtr) ⋆ Rest ⋆ F) m)
    (hfbOid : WebPkiFrameBytesReadable ro m F cOid.data oidBs)
    (hfbVal : WebPkiFrameBytesReadable ro m F cVal.data valBs)
    (hFail : ∀ m', (region pOid 16 ⋆ region pVal 16 ⋆ region outPtr 200 ⋆ Rest ⋆ F) m' →
      v3Ext24Apply st oidBs valBs crit = none → dVal (1000#32, 0#32, ()) m')
    (hOk : ∀ (st' : ParsedV3Exts) (out' : BSSL_X509_PARSED) (m' : Mem 64),
      v3Ext24Apply st oidBs valBs crit = some st' → ParsedOutMatchesExts out0 out' st' →
      (region pOid 16 ⋆ region pVal 16 ⋆ Eq (out'.At outPtr) ⋆ Rest ⋆ F) m' →
      (∀ a, a ∈ m ↔ a ∈ m') → dVal (0#32, 0#32, ()) m') :
    wpRoInd ro Γ Ψ Q X (v3ExtDispatchExpr pOid pVal outPtr (boolU8 crit) dVal) m := by
  have hBrOid := bytesReadable_of_frame (by fperm hm : (_ ⋆ F) m) hfbOid
  refine wpRoInd_join_group (fun () m' =>
      ∃ (st' : ParsedV3Exts) (out' : BSSL_X509_PARSED),
        v3Ext24Apply st oidBs valBs crit = some st' ∧ ParsedOutMatchesExts out0 out' st' ∧
        (region pOid 16 ⋆ region pVal 16 ⋆ Eq (out'.At outPtr) ⋆ Rest ⋆ F) m' ∧
        (∀ a, a ∈ m ↔ a ∈ m')) ?_ ?_
  · rintro _ ⟨⟩ m' ⟨st', out', hSt', hM', hm', hdom'⟩; exact hOk st' out' m' hSt' hM' hm' hdom'
  · intro JDone hJDone
    refine wpRoInd_call_oid_eq3_jnz hOid hpOidNe hOidLen (by fperm hm) hBrOid ?_ ?_
    · intro hIsBc
      have hBcEq : oidBs = oidExtBasicConstraints := hIsBc
      refine wpRoInd_v3_ext_bc24 hDer hSat hpValNe (hOutOffNe 80 (by decide)) hNull
        hValNe hValLen hValNW hMatch (hBcFresh hBcEq)
        (by fperm hm : (Eq (cVal.At pVal) ⋆ Eq (out.At outPtr) ⋆ (Eq (cOid.At pOid) ⋆ Rest) ⋆ F) m)
        hfbVal ?_ ?_
      · intro m' hm' hN
        refine hFail m' (by have r := cbs_At_to_region (p := pOid) (by fperm hm'); fperm r) ?_
        unfold v3Ext24Apply; rw [hBcEq]; simpa using hN
      · intro st' out' m' hS hM' hm' hdom'
        refine hJDone () m' ⟨st', out', ?_, hM',
          by have r := cbs_At_to_region (p := pOid) (by fperm hm'); fperm r, hdom'⟩
        unfold v3Ext24Apply; rw [hBcEq]; simpa using hS
    · intro hNotBc
      have hNotBc' : oidBs ≠ oidExtBasicConstraints := hNotBc
      refine wpRoInd_join_group (fun () m' =>
          ∃ (st' : ParsedV3Exts) (out' : BSSL_X509_PARSED),
            v3Ext24Apply st oidBs valBs crit = some st' ∧ ParsedOutMatchesExts out0 out' st' ∧
            (region pOid 16 ⋆ region pVal 16 ⋆ Eq (out'.At outPtr) ⋆ Rest ⋆ F) m' ∧
            (∀ a, a ∈ m ↔ a ∈ m')) ?_ ?_
      · rintro _ ⟨⟩ m' hP; exact hJDone () m' hP
      · intro J1 hJ1
        refine wpRoInd_call_oid_eq3_jnz hOid hpOidNe hOidLen (by fperm hm) hBrOid ?_ ?_
        · intro hIsKu
          have hKuEq : oidBs = oidExtKeyUsage := hIsKu
          refine wpRoInd_v3_ext_ku24 hDer hBs hpValNe hNull hValNe hValLen hValNW hMatch
            (by fperm hm :
              (Eq (cVal.At pVal) ⋆ Eq (out.At outPtr) ⋆ (Eq (cOid.At pOid) ⋆ Rest) ⋆ F) m)
            hfbVal ?_ ?_
          · intro m' hm' hN
            refine hFail m' (by have r := cbs_At_to_region (p := pOid) (by fperm hm'); fperm r) ?_
            unfold v3Ext24Apply; rw [beq_eq_false_iff_ne.mpr hNotBc', hKuEq]; simpa using hN
          · intro st' out' m' hS hM' hm' hdom'
            refine hJ1 () m' ⟨st', out', ?_, hM',
              by have r := cbs_At_to_region (p := pOid) (by fperm hm'); fperm r, hdom'⟩
            unfold v3Ext24Apply; rw [beq_eq_false_iff_ne.mpr hNotBc', hKuEq]; simpa using hS
        · intro hNotKu
          exact wpRoInd_v3_ext_san_eku_other24 hOid hSan hEku hpOidNe hpValNe
            (hOutOffNe 64 (by decide)) (hOutOffNe 88 (by decide)) hNull hDisj
            hOidLen hValLen hValNe hValNW hNotBc' hNotKu hMatch hm hfbOid hfbVal hFail
            fun st' out' m' hS hM' hm' hdom' => hJ1 () m' ⟨st', out', hS, hM', hm', hdom'⟩

/-- Main `while (exts_seq.len > 0ULL)` loop driver over DER `Extensions`. -/
private theorem wpRoInd_v3_ext_loop24 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {pEs outPtr : BitVec 64}
    {out0 : BSSL_X509_PARSED} {cEs0 : CBS} {esBs : List UInt8}
    {Rest F : Mem 64 → Prop} {m0 : Mem 64} {dEs : Cont [i32]}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hBs : Γ.Has "asym_is_valid_bitstring" (asymIsValidBitstringSpec ro))
    (hDup : Γ.Has "asym_der_exts_has_dup_oid" (asymDerExtsHasDupOidSpec ro))
    (hOid : Γ.Has "asym_oid_eq3" (asymOidEq3PtrSpec ro))
    (hSat : Γ.Has "asym_parse_der_uint64_sat" (asymParseDerUint64SatSpec ro))
    (hSan : Γ.Has "asym_validate_san_ext" (asymValidateSanExtSpec ro))
    (hEku : Γ.Has "asym_parse_eku_ext" (asymParseEkuExtSpec ro))
    (hpEsNe : pEs ≠ 0#64) (hOutOffNe : ∀ off, off < 200 → outPtr + BitVec.ofNat 64 off ≠ 0#64)
    (hNull0 : webPkiNullReserved ro m0) (hDisj0 : m0.inter ro.mem = ∅)
    (hEsLen : esBs.length = cEs0.len.toNat) (hEsNe : cEs0.data ≠ 0#64)
    (hEsNW : cEs0.data.toNat + esBs.length < 2 ^ 64) (hMatch0 : ParsedOutMatchesExts out0 out0 {})
    (hm0 : (Eq (cEs0.At pEs) ⋆ Eq (out0.At outPtr) ⋆ Rest ⋆ F) m0)
    (hfb0 : WebPkiFrameBytesReadable ro m0 F cEs0.data esBs)
    (hFail : ∀ m', (region pEs 16 ⋆ region outPtr 200 ⋆ Rest ⋆ F) m' →
      parseV3ExtListWebPki esBs.length esBs [] {} = none → dEs (0#32, ()) m')
    (hOk : ∀ (exts : ParsedV3Exts) (out' : BSSL_X509_PARSED) (m' : Mem 64),
      parseV3ExtListWebPki esBs.length esBs [] {} = some exts →
      ParsedOutMatchesExts out0 out' exts →
      (region pEs 16 ⋆ Eq (out'.At outPtr) ⋆ Rest ⋆ F) m' → dEs (1#32, ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[]]) (fun Js => Blocks.cons (fun _ =>
        eLoadOff64 pEs 8#64 fun l2 => eCmp64 .ugt (Arg.var l2) (Arg.imm 0#64) fun gt0 =>
        .jnz (Arg.var gt0.fst)
          (eLoadOff64 pEs 8#64 fun l3 =>
           .let_ { sig := [i64, i64], code := OpCode.sub i64,
                   args := (Arg.var cEs0.len, Arg.var l3, ()) } fun pfxL =>
           .stackalloc 16 8 (ts := [i32, i32]) (fun pExt dExt => eCbsZero pExt
             (.stackalloc 16 8 (ts := [i32, i32]) (fun pOid dOid => eCbsZero pOid
               (.stackalloc 16 8 (ts := [i32, i32]) (fun pVal dVal => eCbsZero pVal
                 (eDerJnz pEs 48#32 pExt
                   (eDerJnz pExt 6#32 pOid
                     (eLoadOff64 pOid 8#64 fun ol =>
                      eCmp64 .eq (Arg.var ol) (Arg.imm 0#64) fun o0 =>
                      .jnz (Arg.var o0.fst) (eFail1000 dVal)
                        (.call (as := [i64, i64, i64]) (bs := [i32]) "asym_der_exts_has_dup_oid"
                          (Arg.var cEs0.data, Arg.var pfxL.fst, Arg.var pOid, ()) fun rd =>
                         eJnzNe0 rd (eFail1000 dVal)
                           (eTrunc8 (Arg.imm 0#32) fun c0 =>
                            .group (sig := [[i8]]) (fun _ => Blocks.cons (fun pCrit =>
                              eDerExact pExt 4#32 pVal
                                (v3ExtDispatchExpr pOid pVal outPtr pCrit.fst dVal)
                                (eFail1000 dVal)) Blocks.nil) fun JCrit =>
                            eOptBool24 (ts := [i32, i8, i32]) (tsJ := [i8]) pExt
                              (.jump JCrit.fst (Arg.var c0.fst, ()))
                              (fun dB => .jump dB (Arg.imm 1000#32, Arg.var c0.fst,
                                Arg.imm 0#32, ()))
                              (fun dB rf => .jump dB (Arg.imm 0#32, Arg.var rf.fst,
                                Arg.imm 0#32, ()))
                              (fun Jb => eTrunc8 (Arg.imm 1#32) fun t1 =>
                                .jump Jb (Arg.var t1.fst, ()))
                              (fun Jb => .jump Jb (Arg.var c0.fst, ()))
                              (fun r => eCmp32 .eq (Arg.var r.fst) (Arg.imm 0#32) fun ok =>
                                .jnz (Arg.var ok.fst) (.jump JCrit.fst (Arg.var r.snd.fst, ()))
                                  (.jump dVal (Arg.imm 1000#32, Arg.var r.snd.snd.fst, ()))))))
                     (eFail1000 dVal))
                   (eFail1000 dVal))) fun r => eJnzOk1000 r dOid)) fun r => eJnzOk1000 r dExt))
              fun r => eJnzOk r (.jump Js.fst ()) (fun v => .jump dEs (Arg.var v, ())))
          (.jump dEs (Arg.imm 1#32, ()))) Blocks.nil)
       fun Js => .jump Js.fst ()) m0 := by
  refine wpRoInd_loop_group (fun remL () mL =>
      ∃ (cEs : CBS) (pfxBs curBs : List UInt8) (seen : List (List UInt8))
        (st : ParsedV3Exts) (out : BSSL_X509_PARSED),
        remL = curBs.length ∧ curBs.length = cEs.len.toNat ∧
        esBs = pfxBs ++ curBs ∧ DerExtsPfx pfxBs seen ∧
        (curBs ≠ [] → cEs.data ≠ 0#64) ∧ cEs.data.toNat + curBs.length < 2 ^ 64 ∧
        ParsedOutMatchesExts out0 out st ∧
        (seen.contains oidExtBasicConstraints = false → st.bcCa = false) ∧
        webPkiNullReserved ro mL ∧ mL.inter ro.mem = ∅ ∧
        (Eq (cEs.At pEs) ⋆ Eq (out.At outPtr) ⋆ Rest ⋆ F) mL ∧
        WebPkiFrameBytesReadable ro mL F cEs.data curBs ∧
        WebPkiFrameBytesReadable ro mL F cEs0.data esBs ∧
        parseV3ExtListWebPki curBs.length curBs seen st =
          parseV3ExtListWebPki esBs.length esBs [] {}) ?_ fun J hJ =>
    hJ esBs.length () m0 ⟨cEs0, [], esBs, [], {}, out0, rfl, hEsLen, rfl, .nil,
      fun _ => hEsNe, hEsNW, hMatch0, fun _ => rfl, hNull0, hDisj0, hm0, hfb0, hfb0, rfl⟩
  intro J n ⟨⟩ mL ih ⟨cEs, pfxBs, curBs, seen, st, out, hRem, hcurL, hSplit, hPfx,
    hDataNe, hNW, hMatch, hBcFresh, hNullL, hDisjL, hmL, hfbL, hfbEsL, hInv⟩
  subst hRem; dsimp only [Blocks.get]
  refine ⟨cEs.len, load_cbs_len_ro (p := pEs) (by fperm hmL), ?_⟩
  cases curBs with
  | nil =>
    refine wpRoInd_jnz_ugt0_nil hcurL (hOk st out mL (by rw [← hInv]; rfl) hMatch ?_)
    have r := cbs_At_to_region (p := pEs) (by fperm hmL); fperm r
  | cons e0 eRest =>
    refine wpRoInd_jnz_ugt0_cons hcurL ⟨cEs.len, load_cbs_len_ro (p := pEs) (by fperm hmL), ?_⟩
    have hSumL : esBs.length = pfxBs.length + (e0 :: eRest).length := by
      rw [hSplit, List.length_append]
    have hPfxLen : pfxBs.length = (cEs0.len - cEs.len).toNat := by
      rw [BitVec.toNat_sub]; have := cEs0.len.isLt; have := cEs.len.isLt; omega
    have hPfxNW : cEs0.data.toNat + pfxBs.length < 2 ^ 64 := by omega
    have hfbPfxL : WebPkiFrameBytesReadable ro mL F cEs0.data pfxBs := by
      have h := frameBytesReadable_slice hfbEsL (off := 0) (len := pfxBs.length)
        (by omega) (hEsLen ▸ Nat.le_of_lt cEs0.len.isLt)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, List.drop_zero,
        hSplit, List.take_left] at h; exact h
    refine wpRoInd_sa_cbs_zero (H := Eq mL) rfl fun pExt mA hmA hDisjA hNullA dExt hdExt => ?_
    obtain ⟨hNullA', hpExtNe⟩ := hNullA hNullL
    refine wpRoInd_sa_cbs_zero (H := Eq mA) rfl fun pOid mB hmB hDisjB hNullB dOid hdOid => ?_
    obtain ⟨hNullB', hpOidNe⟩ := hNullB hNullA'
    refine wpRoInd_sa_cbs_zero (H := Eq mB) rfl fun pVal mC hmC hDisjC hNullC dVal hdVal => ?_
    obtain ⟨hNullC', hpValNe⟩ := hNullC hNullB'
    have hDisjC' : mC.inter ro.mem = ∅ := hDisjC (hDisjB (hDisjA hDisjL))
    have hmCS : (Eq (cEs.At pEs) ⋆ region pExt 16 ⋆ region pOid 16 ⋆
        (region pVal 16 ⋆ Eq (out.At outPtr) ⋆ Rest) ⋆ F) mC := by
      have h1 := sep_subst_eq_l (by fperm hmA) hmL
      have h2 := sep_subst_eq_l (by fperm hmB) h1
      have h3 := sep_subst_eq_l (by fperm hmC) h2; fperm h3
    have hDisjAC : mL.inter ro.mem = ∅ → mC.inter ro.mem = ∅ := fun _ => hDisjC'
    have hfbC := frameBytesReadable_ro_inter hfbL hDisjAC
    have hfbPfxC := frameBytesReadable_ro_inter hfbPfxL hDisjAC
    have hfbEsC := frameBytesReadable_ro_inter hfbEsL hDisjAC
    have hRetFail : ∀ mF,
        (region pVal 16 ⋆ region pOid 16 ⋆ region pExt 16 ⋆ region pEs 16 ⋆
          region outPtr 200 ⋆ Rest ⋆ F) mF →
        v3Ext24IterStep seen st (e0 :: eRest) = none →
        dVal (1000#32, 0#32, ()) mF := fun mF hmF hStepN =>
      hdVal (1000#32, 0#32, ()) mF
        (region pOid 16 ⋆ region pExt 16 ⋆ region pEs 16 ⋆ region outPtr 200 ⋆ Rest ⋆ F)
        (by fperm hmF) fun m1' hm1' => wpRoInd_jnz_eq0_1000 <|
        hdOid (1000#32, 0#32, ()) m1'
          (region pExt 16 ⋆ region pEs 16 ⋆ region outPtr 200 ⋆ Rest ⋆ F) (by fperm hm1')
          fun m2' hm2' => wpRoInd_jnz_eq0_1000 <|
          hdExt (1000#32, 0#32, ()) m2'
            (region pEs 16 ⋆ region outPtr 200 ⋆ Rest ⋆ F) (by fperm hm2') fun m3' hm3' =>
            wpRoInd_jnz_eq0_1000
              (hFail m3' hm3' (by rw [← hInv, parseV3ExtListWebPki_cons_eq, hStepN]))
    refine wpRoInd_v3_ext_prefix24 hDer hDup hpEsNe hpExtNe hpOidNe hNullC'
      (hDataNe (List.cons_ne_nil _ _)) hcurL hNW hPfxLen (fun _ => hEsNe) hPfxNW hPfx
      hmCS hfbC hfbPfxC ?_ ?_
    · intro mF hmF hBad
      refine hRetFail mF (by have r := parsed_At_to_region (p := outPtr) (by fperm hmF); fperm r) ?_
      unfold v3Ext24IterStep; cases h30 : derGetTlv24 (e0 :: eRest) 0x30 with
      | none => rfl
      | some p =>
        rcases p with ⟨ext0, _⟩; rw [h30] at hBad; dsimp only at hBad ⊢
        cases h06 : derGetTlv24 ext0 0x06 with
        | none => rfl
        | some q =>
          rcases q with ⟨oid, _⟩; rw [h06] at hBad
          cases oid with
          | nil => rfl
          | cons o0 oR =>
            dsimp only at hBad; simp only [List.isEmpty_cons, hBad, Bool.or_true, ↓reduceIte]
    · intro ext0 restExts ext1 o0 oRest cEs' cExt1 cOid mE hDExt hDOid hNotDup hRestLt
        hRestL hExt1L hOidL hEs'Ne hEs'NW hExt1Ne hExt1NW hmE hdomE hfbRestE hfbOidE hfbExt1E
      let oid := o0 :: oRest
      have hStepUnf : ∀ (crit : Bool) (ext2 : List UInt8),
          v3OptBool24Step ext1 = some (crit, ext2) →
          v3Ext24IterStep seen st (e0 :: eRest) =
            match derGetTlv24 ext2 0x04 with
            | some (val, []) =>
              match v3Ext24Apply st oid val crit with
              | none => none | some st' => some (oid, st', restExts)
            | _ => none := fun crit ext2 hOpt => by
        unfold v3Ext24IterStep; rw [hDExt]; dsimp only; rw [hDOid]; dsimp only
        simp only [List.isEmpty_cons, hNotDup, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hOpt]
        cases derGetTlv24 ext2 0x04 with
        | none => rfl | some p => rcases p with ⟨_, _ | _⟩ <;> rfl
      have hNextIter : ∀ (val : List UInt8) (crit : Bool) (st' : ParsedV3Exts)
          (out' : BSSL_X509_PARSED) (mF : Mem 64),
          v3Ext24Apply st oid val crit = some st' →
          v3Ext24IterStep seen st (e0 :: eRest) = some (oid, st', restExts) →
          ParsedOutMatchesExts out0 out' st' →
          (region pVal 16 ⋆ region pOid 16 ⋆ region pExt 16 ⋆ Eq (cEs'.At pEs) ⋆
            Eq (out'.At outPtr) ⋆ Rest ⋆ F) mF →
          (∀ a, a ∈ mC ↔ a ∈ mF) → dVal (0#32, 0#32, ()) mF :=
        fun val crit st' out' mF hAppS hStepS hM' hmF hdomF => by
          have hmPop1 := pop_region_same_dom hmC (by fperm hmF :
            ((region pOid 16 ⋆ region pExt 16 ⋆ Eq (cEs'.At pEs) ⋆ Eq (out'.At outPtr) ⋆
              Rest ⋆ F) ⋆ region pVal 16) mF) hdomF
          refine hdVal (0#32, 0#32, ()) mF _ hmPop1 fun m1' ⟨hm1', hdom1'⟩ => wpRoInd_jnz_eq0_0 ?_
          have hmPop2 := pop_region_same_dom hmB (by fperm hm1' :
            ((region pExt 16 ⋆ Eq (cEs'.At pEs) ⋆ Eq (out'.At outPtr) ⋆ Rest ⋆ F) ⋆
              region pOid 16) m1') hdom1'
          refine hdOid (0#32, 0#32, ()) m1' _ hmPop2 fun m2' ⟨hm2', hdom2'⟩ => wpRoInd_jnz_eq0_0 ?_
          have hmPop3 := pop_region_same_dom hmA (by fperm hm2' :
            ((Eq (cEs'.At pEs) ⋆ Eq (out'.At outPtr) ⋆ Rest ⋆ F) ⋆ region pExt 16) m2') hdom2'
          refine hdExt (0#32, 0#32, ()) m2' _ hmPop3 fun m3' ⟨hm3', hdom3'⟩ => wpRoInd_jnz_eq0_0 ?_
          let one := (e0 :: eRest).take ((e0 :: eRest).length - restExts.length)
          have hOneSplit : e0 :: eRest = one ++ restExts := by
            have ⟨hh, hs, _, hr⟩ := derGetTlv24_some_slice hDExt
            have hDrop :
                (e0 :: eRest).drop ((e0 :: eRest).length - restExts.length) = restExts := by
              rw [show (e0 :: eRest).length - restExts.length =
                ((e0 :: eRest).length - (ext0.length + restExts.length)) + ext0.length by omega]
              exact hr.symm
            conv =>
              lhs
              rw [← List.take_append_drop ((e0 :: eRest).length - restExts.length) (e0 :: eRest)]
            rw [hDrop]
          have hPfx' : DerExtsPfx (pfxBs ++ one) (oid :: seen) :=
            .snoc hPfx (derGetTlv24_take_exact hDExt) hDOid
          have hDisj3' : m3'.inter ro.mem = ∅ := mem_inter_ro_of_same_dom hdom3' hDisjL
          have hBcFresh' :
              (oid :: seen).contains oidExtBasicConstraints = false → st'.bcCa = false := by
            intro hNotIn
            have hNeBc : oid ≠ oidExtBasicConstraints := fun heq => by
              rw [heq] at hNotIn; simp at hNotIn
            have hNotInOld : seen.contains oidExtBasicConstraints = false := by
              cases hS : seen.contains oidExtBasicConstraints; · rfl
              · exfalso; rw [show (oid :: seen).contains oidExtBasicConstraints = true by
                  simp [List.contains_eq_mem] at hS ⊢; exact Or.inr hS] at hNotIn; cases hNotIn
            exact (v3Ext24Apply_preserves_bcCa hNeBc hAppS).trans (hBcFresh hNotInOld)
          exact ih restExts.length () m3' hRestLt ⟨cEs', pfxBs ++ one, restExts, oid :: seen,
            st', out', rfl, hRestL, by rw [hSplit, hOneSplit, List.append_assoc], hPfx',
            fun _ => hEs'Ne, hEs'NW, hM', hBcFresh', nullReserved_of_same_dom hdom3' hNullL,
            hDisj3', hm3', frameBytesReadable_ro_inter hfbRestE (fun _ => hDisj3'),
            frameBytesReadable_ro_inter hfbEsC (fun _ => hDisj3'),
            by rw [← hInv, parseV3ExtListWebPki_cons_eq, hStepS]⟩
      refine wpRoInd_join_group (fun (critV, ()) mF =>
          ∃ (crit : Bool) (cExt2 : CBS) (ext2 : List UInt8),
            critV = boolU8 crit ∧ ext2.length = cExt2.len.toNat ∧
            cExt2.data ≠ 0#64 ∧ cExt2.data.toNat + ext2.length < 2 ^ 64 ∧
            (Eq (cExt2.At pExt) ⋆ Eq (cOid.At pOid) ⋆ Eq (cEs'.At pEs) ⋆
              region pVal 16 ⋆ Eq (out.At outPtr) ⋆ Rest ⋆ F) mF ∧
            (∀ a, a ∈ mC ↔ a ∈ mF) ∧ WebPkiFrameBytesReadable ro mF F cExt2.data ext2 ∧
            v3OptBool24Step ext1 = some (crit, ext2)) ?_ ?_
      · rintro _ ⟨critV, ⟨⟩⟩ mF ⟨crit, cExt2, ext2, rfl, hExt2L, hExt2Ne, hExt2NW, hmF,
          hdomF, hfbExt2, hOpt⟩
        refine wpRoInd_der24_exact hDer (tag := 0x04) (by decide) hpExtNe hpValNe hExt2Ne hExt2L
          hExt2NW (by fperm hmF : (Eq (cExt2.At pExt) ⋆ region pVal 16 ⋆
            (Eq (cOid.At pOid) ⋆ Eq (cEs'.At pEs) ⋆ Eq (out.At outPtr) ⋆ Rest) ⋆ F) mF)
          hfbExt2 ?_ ?_
        · intro mG hmG _ hBad
          refine hRetFail mG (by have r1 := cbs2_to_reg (p1 := pOid) (p2 := pEs) (by fperm hmG)
                                 have r2 := parsed_At_to_region (p := outPtr) (by fperm r1)
                                 fperm r2) ?_
          rw [hStepUnf crit ext2 hOpt]; exact der24_exact_bad hBad
        · intro valBs cVal mG hD04 hValL hValNe hValNW hmG hdomG hfbVal
          have hdomCG : ∀ a, a ∈ mC ↔ a ∈ mG := fun a => (hdomF a).trans (hdomG a)
          refine wpRoInd_v3_ext_dispatch24 hDer hBs hOid hSat hSan hEku hpOidNe hpValNe hOutOffNe
            (nullReserved_of_same_dom hdomCG hNullC') (mem_inter_ro_of_same_dom hdomCG hDisjC')
            hOidL hValL hValNe hValNW hMatch (fun heq => hBcFresh (heq ▸ hNotDup))
            (by fperm hmG : (Eq (cOid.At pOid) ⋆ Eq (cVal.At pVal) ⋆ Eq (out.At outPtr) ⋆
              (region pExt 16 ⋆ Eq (cEs'.At pEs) ⋆ Rest) ⋆ F) mG)
            (frameBytesReadable_ro_inter hfbOidE (fun _ => mem_inter_ro_of_same_dom hdomCG hDisjC'))
            hfbVal ?_ ?_
          · intro mH hmH hAppN
            refine hRetFail mH (by have r := cbs_At_to_region (p := pEs) (by fperm hmH); fperm r) ?_
            rw [hStepUnf crit ext2 hOpt, hD04]; dsimp only; rw [hAppN]
          · intro st' out' mH hAppS hM' hmH hdomH
            exact hNextIter valBs crit st' out' mH hAppS
              (by rw [hStepUnf crit ext2 hOpt, hD04]; dsimp only; rw [hAppS])
              hM' (by fperm hmH) (fun a => (hdomCG a).trans (hdomH a))
      · intro JCrit hJCrit
        refine wpRoInd_v3_opt_bool24_gen hDer hpExtNe (nullReserved_of_same_dom hdomE hNullC')
          hExt1Ne hExt1NW hExt1L
          (by fperm hmE : (Eq (cExt1.At pExt) ⋆ (Eq (cOid.At pOid) ⋆ Eq (cEs'.At pEs) ⋆
            region pVal 16 ⋆ Eq (out.At outPtr) ⋆ Rest) ⋆ F) mE) hfbExt1E ?_ ?_
        · intro hAbs
          exact hJCrit (0#8, ()) mE ⟨false, cExt1, ext1, rfl, hExt1L, hExt1Ne, hExt1NW,
            by fperm hmE, hdomE, hfbExt1E, hAbs⟩
        · intro pB m1 dB hm1 hdB
          refine ⟨fun mF hmF _ hNone =>
              hdB (1000#32, 0#8, 0#32, ()) mF
                (region pExt 16 ⋆ region pOid 16 ⋆ region pEs 16 ⋆ region pVal 16 ⋆
                  region outPtr 200 ⋆ Rest ⋆ F)
                (by have r1 := cbs2_to_reg (p1 := pOid) (p2 := pEs) (by fperm hmF)
                    have r2 := parsed_At_to_region (p := outPtr) (by fperm r1); fperm r2)
                fun m' hm' => wpRoInd_jnz_eq0_1000 (hRetFail m' (by fperm hm') (by
                  unfold v3Ext24IterStep; rw [hDExt]; dsimp only; rw [hDOid]; dsimp only
                  simp only [List.isEmpty_cons, hNotDup, Bool.or_self, Bool.false_eq_true,
                    ↓reduceIte, hNone])),
            fun flag cExt2 ext2 m2 hExt2L hExt2Ne hExt2NW hm2 hdom2 hfb2 hOpt => ?_⟩
          refine wpRoInd_join_group (fun (rf, ()) mj => m2 = mj ∧ rf = boolU8 flag) ?_ ?_
          · rintro _ ⟨rf, ⟨⟩⟩ _ ⟨rfl, rfl⟩
            have hmPop := pop_region_same_dom hm1 (by fperm hm2 :
              ((Eq (cExt2.At pExt) ⋆ Eq (cOid.At pOid) ⋆ Eq (cEs'.At pEs) ⋆
                region pVal 16 ⋆ Eq (out.At outPtr) ⋆ Rest ⋆ F) ⋆ region pB 16) m2) hdom2
            exact hdB (0#32, boolU8 flag, 0#32, ()) m2 _ hmPop fun m' ⟨hm', hdom'⟩ =>
              wpRoInd_jnz_eq0_0 (hJCrit (boolU8 flag, ()) m' ⟨flag, cExt2, ext2, rfl, hExt2L,
                hExt2Ne, hExt2NW, hm', fun a => (hdomE a).trans (hdom' a),
                frameBytesReadable_ro_inter hfb2 (fun _ =>
                  mem_inter_ro_of_same_dom (fun a => (hdomE a).trans (hdom' a)) hDisjC'), hOpt⟩)
          · intro Jb hJb; cases flag <;> exact hJb _ m2 ⟨rfl, rfl⟩

/-- Canonical FrameCalc V2.9 WP proof for `asym_parse_v3_extensions`. -/
public theorem asym_parse_v3_extensions_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hBs : Γ.Has "asym_is_valid_bitstring" (asymIsValidBitstringSpec ro))
    (hDup : Γ.Has "asym_der_exts_has_dup_oid" (asymDerExtsHasDupOidSpec ro))
    (hOid : Γ.Has "asym_oid_eq3" (asymOidEq3PtrSpec ro))
    (hSat : Γ.Has "asym_parse_der_uint64_sat" (asymParseDerUint64SatSpec ro))
    (hSan : Γ.Has "asym_validate_san_ext" (asymValidateSanExtSpec ro))
    (hEku : Γ.Has "asym_parse_eku_ext" (asymParseEkuExtSpec ro)) :
    ∀ a m Q X, asymParseV3ExtensionsSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ asym_parse_v3_extensions_body a m Q X := by
  rintro ⟨tbsPtr, outPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd asym_parse_v3_extensions_body
  dsimp only [asymParseV3ExtensionsSpec] at hspec
  by_cases ht0 : tbsPtr = 0#64
  · subst ht0; rw [ite_eq_left (Or.inl rfl)] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne ht0 ?_
  by_cases ho0 : outPtr = 0#64
  · subst ho0; rw [ite_eq_left (Or.inr rfl)] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne ho0 ?_
  rw [ite_eq_right (by intro h; rcases h with h | h; exact ht0 h; exact ho0 h)] at hspec
  obtain ⟨hNull0, hDisj0, hOutNe, tbsCbs, out0, bs, R, hbsLen, hDataNe, hNW, hSb, hBc, hHp, hSk,
    hSs, hSc, hSe, hm0, hfb0, hMatchSpec⟩ := hspec
  have hMatch0 : ParsedOutMatchesExts out0 out0 {} :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hSb, hBc, hHp, trivial, hSk, trivial, hSs, hSc, hSe, trivial⟩
  refine wpRoInd_sa_cbs_copy (srcPtr := tbsPtr) (cbs := tbsCbs) (R := Eq (out0.At outPtr) ⋆ R)
    (by fperm hm0) fun pTbs m1 hm1 hDisj1 hNull1 dTbs hdTbs => ?_
  obtain ⟨hNull1', hpTbsNe⟩ := hNull1 hNull0
  have hDisj1' : m1.inter ro.mem = ∅ := hDisj1 hDisj0
  have hm1S : (Eq (tbsCbs.At pTbs) ⋆ Eq (out0.At outPtr) ⋆ Eq (tbsCbs.At tbsPtr) ⋆ R) m1 := by
    have h := sep_subst_eq_l (by fperm hm1) hm0; fperm h
  have hfb1 := frameBytesReadable_ro_inter hfb0 hDisj1
  have hUnwFail : ∀ mF, (region pTbs 16 ⋆ region outPtr 200 ⋆ Eq (tbsCbs.At tbsPtr) ⋆ R) mF →
      parseV3TailWebPki bs out0.version.toNat = none → dTbs (0#32, ()) mF := fun mF hmF hNone =>
    hdTbs (0#32, ()) mF (Eq (tbsCbs.At tbsPtr) ⋆ region outPtr 200 ⋆ R) (by fperm hmF)
      fun m' hm' => by rw [hNone] at hMatchSpec; exact hMatchSpec m' hm'
  have hUnwOk : ∀ (exts : ParsedV3Exts) (out' : BSSL_X509_PARSED) (mF : Mem 64),
      parseV3TailWebPki bs out0.version.toNat = some exts →
      ParsedOutMatchesExts out0 out' exts →
      (region pTbs 16 ⋆ Eq (out'.At outPtr) ⋆ Eq (tbsCbs.At tbsPtr) ⋆ R) mF →
      dTbs (1#32, ()) mF := fun exts out' mF hSome hM' hmF =>
    hdTbs (1#32, ()) mF (Eq (tbsCbs.At tbsPtr) ⋆ Eq (out'.At outPtr) ⋆ R) (by fperm hmF)
      fun m' hm' => by
        rw [hSome] at hMatchSpec
        rcases hM' with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
          h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩
        exact hMatchSpec m' ⟨out', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
          h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, hm'⟩
  have hTailUnf := parseV3TailWebPki_eq bs out0.version.toNat
  refine wpRoInd_join_group (fun () m2 =>
      ∃ (tbs1 : CBS) (t1 : List UInt8),
        t1.length = tbs1.len.toNat ∧
        (Eq (tbs1.At pTbs) ⋆ Eq (out0.At outPtr) ⋆ Eq (tbsCbs.At tbsPtr) ⋆ R) m2 ∧
        webPkiNullReserved ro m2 ∧ m2.inter ro.mem = ∅ ∧
        (t1 ≠ [] → tbs1.data ≠ 0#64 ∧ tbs1.data.toNat + t1.length < 2 ^ 64 ∧
          WebPkiFrameBytesReadable ro m2 R tbs1.data t1) ∧
        v3Uid24Step out0.version.toNat 0x81 bs = some t1) ?_ ?_
  · rintro _ ⟨⟩ m2 ⟨tbs1, t1, ht1L, hm2, hNull2, hDisj2, hT1NE, hS1⟩
    refine wpRoInd_join_group (fun () m3 =>
        ∃ (tbs2 : CBS) (t2 : List UInt8),
          t2.length = tbs2.len.toNat ∧
          (Eq (tbs2.At pTbs) ⋆ Eq (out0.At outPtr) ⋆ Eq (tbsCbs.At tbsPtr) ⋆ R) m3 ∧
          webPkiNullReserved ro m3 ∧ m3.inter ro.mem = ∅ ∧
          (t2 ≠ [] → tbs2.data ≠ 0#64 ∧ tbs2.data.toNat + t2.length < 2 ^ 64 ∧
            WebPkiFrameBytesReadable ro m3 R tbs2.data t2) ∧
          v3Uid24Step out0.version.toNat 0x82 t1 = some t2) ?_ ?_
    · rintro _ ⟨⟩ m3 ⟨tbs2, t2, ht2L, hm3, hNull3, hDisj3, hT2NE, hS2⟩
      refine ⟨tbs2.len, load_cbs_len_ro (p := pTbs) (by fperm hm3), ?_⟩
      cases t2 with
      | nil =>
        refine wpRoInd_jnz_eq0_64_nil ht2L (hUnwOk {} out0 m3
          (by rw [hTailUnf, hS1]; dsimp only; rw [hS2]; rfl) hMatch0 ?_)
        have r := cbs_At_to_region (p := pTbs) (by fperm hm3); fperm r
      | cons t0 tRest =>
        refine wpRoInd_jnz_eq0_64_cons ht2L ⟨out0.version,
          load_parsed_i8_ro (off := 92) (by decide) out0.slice_version (by fperm hm3), ?_⟩
        by_cases hv2 : out0.version.toNat ≠ 2
        · have hNe2 : (BitVec.setWidth 32 out0.version != 2#32) = true := by
            rw [bne_iff_ne]; intro heq; apply hv2
            have := congrArg BitVec.toNat heq
            rwa [Base.bv_zext_toNat (m := 8) (n := 32) (by decide)] at this
          refine ⟨fun _ => hUnwFail m3 ?_ (by
              rw [hTailUnf, hS1]; dsimp only; rw [hS2]; dsimp only [v3TailAfterUids]; simp [hv2]),
            fun hf => absurd (hNe2.symm.trans hf) (by decide)⟩
          have r1 := cbs_At_to_region (p := pTbs) (by fperm hm3)
          have r2 := parsed_At_to_region (p := outPtr) (by fperm r1); fperm r2
        have hv2Eq : out0.version.toNat = 2 := Classical.not_not.mp hv2
        have hEq2 : (BitVec.setWidth 32 out0.version != 2#32) = false := by
          rw [bne_eq_false_iff_eq]; apply BitVec.eq_of_toNat_eq
          rw [Base.bv_zext_toNat (m := 8) (n := 32) (by decide), hv2Eq]; rfl
        refine ⟨fun ht => absurd (hEq2.symm.trans ht) (by decide), fun _ => ?_⟩
        obtain ⟨hd2Ne, h2NW, hfb2⟩ := hT2NE (List.cons_ne_nil _ _)
        refine wpRoInd_sa_cbs_zero (H := Eq m3) rfl fun pEw m4 hm4 hDisj4 hNull4 dEw hdEw => ?_
        obtain ⟨hNull4', hpEwNe⟩ := hNull4 hNull3
        refine wpRoInd_sa_cbs_zero (H := Eq m4) rfl fun pEs m5 hm5 hDisj5 hNull5 dEs hdEs => ?_
        obtain ⟨hNull5', hpEsNe⟩ := hNull5 hNull4'
        have hDisj5' : m5.inter ro.mem = ∅ := hDisj5 (hDisj4 hDisj3)
        have hm5S : (Eq (tbs2.At pTbs) ⋆ region pEw 16 ⋆ region pEs 16 ⋆
            (Eq (out0.At outPtr) ⋆ Eq (tbsCbs.At tbsPtr)) ⋆ R) m5 := by
          have h1 := sep_subst_eq_l (by fperm hm4) hm3
          have h2 := sep_subst_eq_l (by fperm hm5) h1; fperm h2
        have hUnwEs : ∀ (rc : BitVec 32) (P : Mem 64 → Prop) mF,
            (region pEs 16 ⋆ region pEw 16 ⋆ P) mF → (∀ m', P m' → dTbs (rc, ()) m') →
            dEs (rc, ()) mF := fun rc P mF hmF hk =>
          hdEs (rc, ()) mF (region pEw 16 ⋆ P) (by fperm hmF) fun m1' hm1' =>
            hdEw (rc, ()) m1' P (by fperm hm1') hk
        refine wpRoInd_v3_exts_unwrap24 hDer hpTbsNe hpEwNe hpEsNe hd2Ne ht2L h2NW hm5S
          (frameBytesReadable_ro_inter hfb2 (fun _ => hDisj5')) ?_ ?_
        · intro mF hmF hBad
          refine hUnwEs 0#32 (region pTbs 16 ⋆ region outPtr 200 ⋆ Eq (tbsCbs.At tbsPtr) ⋆ R) mF
            (by have r := parsed_At_to_region (p := outPtr) (by fperm hmF); fperm r)
            fun m' hm' => hUnwFail m' hm' ?_
          rw [hTailUnf, hS1]; dsimp only; rw [hS2]; dsimp only [v3TailAfterUids]
          simp only [List.isEmpty_cons, hv2Eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          cases hA : derGetTlv24 (t0 :: tRest) 0xa3 with
          | none => rfl
          | some p => cases p with
            | mk ew r => cases r with
              | cons _ _ => rfl
              | nil =>
                rw [hA] at hBad; dsimp only at hBad ⊢; cases h3 : derGetTlv24 ew 0x30 with
                | none => rfl
                | some q => cases q with
                  | mk es r3 => cases r3 with
                    | cons _ _ => rfl
                    | nil =>
                      rw [h3] at hBad
                      cases es with | nil => rfl | cons _ _ => exact False.elim hBad
        · intro ewBs esBs cEs0 m8 hDa3 hD30 hEsNE hEsLen hEsNe hEsNW hm8 hdom8 hfbEs
          have hEsNE' : esBs.isEmpty = false := by
            cases esBs with | nil => exact absurd rfl hEsNE | cons _ _ => rfl
          have hTailEs : parseV3TailWebPki bs out0.version.toNat =
              parseV3ExtListWebPki esBs.length esBs [] {} := by
            rw [hTailUnf, hS1]; dsimp only; rw [hS2]; dsimp only [v3TailAfterUids]
            simp only [List.isEmpty_cons, hv2Eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
              hDa3, hD30, hEsNE']
          refine ⟨cEs0.data, load_cbs_data_ro (p := pEs) (by fperm hm8),
            cEs0.len, load_cbs_len_ro (p := pEs) (by fperm hm8), ?_⟩
          refine wpRoInd_v3_ext_loop24 hDer hBs hDup hOid hSat hSan hEku hpEsNe hOutNe
            (nullReserved_of_same_dom hdom8 hNull5') (mem_inter_ro_of_same_dom hdom8 hDisj5')
            hEsLen hEsNe hEsNW hMatch0
            (by fperm hm8 : (Eq (cEs0.At pEs) ⋆ Eq (out0.At outPtr) ⋆
              (region pEw 16 ⋆ region pTbs 16 ⋆ Eq (tbsCbs.At tbsPtr)) ⋆ R) m8) hfbEs ?_ ?_
          · intro mF hmF hNone
            refine hUnwEs 0#32 (region pTbs 16 ⋆ region outPtr 200 ⋆ Eq (tbsCbs.At tbsPtr) ⋆ R) mF
              (by fperm hmF) fun m' hm' => hUnwFail m' hm' (hTailEs.trans hNone)
          · intro exts out' mF hSome hM' hmF
            refine hUnwEs 1#32 (region pTbs 16 ⋆ Eq (out'.At outPtr) ⋆ Eq (tbsCbs.At tbsPtr) ⋆ R) mF
              (by fperm hmF) fun m' hm' => hUnwOk exts out' m' (hTailEs.trans hSome) hM' hm'
    · intro J2 hJ2
      refine wpRoInd_v3_opt_uid24 hDer hBs (tag := 0x82) (by decide) hpTbsNe (by decide) ht1L
        hNull2 hDisj2 hm2 hT1NE ?_ ?_
      · intro mF hmF hWhy
        exact hUnwFail mF (by have r := parsed_At_to_region (p := outPtr) (by fperm hmF); fperm r)
          (by rw [hTailUnf, hS1]; dsimp only; rw [hWhy])
      · intro tbs2 t2 m3 ht2L hm3 hNull3 hDisj3 hT2NE hStep
        exact hJ2 () m3 ⟨tbs2, t2, ht2L, hm3, hNull3, hDisj3, hT2NE, hStep⟩
  · intro J1 hJ1
    refine wpRoInd_v3_opt_uid24 hDer hBs (tag := 0x81) (by decide) hpTbsNe (by decide) hbsLen
      hNull1' hDisj1' hm1S (fun hne => ⟨hDataNe hne, hNW, hfb1⟩) ?_ ?_
    · intro mF hmF hWhy
      exact hUnwFail mF (by have r := parsed_At_to_region (p := outPtr) (by fperm hmF); fperm r)
        (by rw [hTailUnf, hWhy])
    · intro tbs1 t1 m2 ht1L hm2 hNull2 hDisj2 hT1NE hStep
      exact hJ1 () m2 ⟨tbs1, t1, ht1L, hm2, hNull2, hDisj2, hT1NE, hStep⟩

#assert_std3 asym_parse_v3_extensions_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
