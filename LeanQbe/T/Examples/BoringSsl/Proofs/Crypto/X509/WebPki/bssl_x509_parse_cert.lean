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
# FrameCalc V2.9 WP Proof for `bssl_x509_parse_cert`

Proves `bssl_x509_parse_cert_wp` against `bsslX509ParseCertSpec ro`:
full stack-only X.509 v3 DER certificate parser supporting mixed Ed25519 + ECDSA-P256 SPKI and
signatures, canonical DER `0x83`, validity windows, names, and v3 extensions matching
`Ref.WebPki.parseX509CertWebPki`.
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
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

/-! ## 1. Pure Helpers, `BSSL_X509_PARSED` Record Carve/Repack, & `der24_sub` Combinator -/

private def ParsedExtsZero (rec : BSSL_X509_PARSED) : Prop :=
  rec.seen_bc = 0#8 ∧ rec.bc_ca = 0#8 ∧ rec.has_pathlen = 0#8 ∧
  rec.seen_ku = 0#8 ∧ rec.seen_san = 0#8 ∧ rec.san_critical = 0#8 ∧ rec.seen_eku = 0#8

private def c0ArrZero (n : Nat) : C0Arr (BitVec 8) n :=
  ⟨List.replicate n 0#8, List.length_replicate⟩

private def parsedZero : BSSL_X509_PARSED :=
  { tbs_off := 0#64, tbs_len := 0#64, sig_off := 0#64, sig_len := 0#64,
    issuer := { data := 0#64, len := 0#64 }, subject := { data := 0#64, len := 0#64 },
    san_seq := { data := 0#64, len := 0#64 }, pathlen := 0#64, eku_mask := 0#32,
    version := 0#8, sig_alg := 0#8, spki_key_type := 0#8, seen_bc := 0#8, bc_ca := 0#8,
    has_pathlen := 0#8, seen_ku := 0#8, ku_byte1 := 0#8, seen_san := 0#8,
    san_critical := 0#8, seen_eku := 0#8, _pad0 := 0#8,
    not_before := c0ArrZero 14, not_after := c0ArrZero 14,
    pubkey := c0ArrZero 65, _pad1 := c0ArrZero 3 }

private theorem parsedZero_toBytes : parsedZero.toBytes = List.replicate 200 0 := by decide +kernel

private abbrev ParsedExtsUpdated (out0 out' : BSSL_X509_PARSED) (exts : ParsedV3Exts) : Prop :=
  out'.tbs_off = out0.tbs_off ∧ out'.tbs_len = out0.tbs_len ∧
  out'.sig_off = out0.sig_off ∧ out'.sig_len = out0.sig_len ∧
  out'.issuer = out0.issuer ∧ out'.subject = out0.subject ∧
  out'.version = out0.version ∧ out'.sig_alg = out0.sig_alg ∧
  out'.spki_key_type = out0.spki_key_type ∧
  out'.not_before = out0.not_before ∧ out'.not_after = out0.not_after ∧
  out'.pubkey = out0.pubkey ∧
  out'.seen_bc = (if exts.seenBc then 1#8 else 0#8) ∧
  out'.bc_ca = (if exts.bcCa then 1#8 else 0#8) ∧
  out'.has_pathlen = (if exts.pathlen?.isSome then 1#8 else 0#8) ∧
  (match exts.pathlen? with | none => True | some pl => out'.pathlen = BitVec.ofNat 64 pl) ∧
  out'.seen_ku = (if exts.kuByte1?.isSome then 1#8 else 0#8) ∧
  (match exts.kuByte1? with | none => True | some b1 => out'.ku_byte1 = b1.toBitVec) ∧
  out'.seen_san = (if exts.san?.isSome then 1#8 else 0#8) ∧
  out'.san_critical = (if exts.sanCritical then 1#8 else 0#8) ∧
  out'.seen_eku = (if exts.eku?.isSome then 1#8 else 0#8) ∧
  (match exts.eku? with | none => True | some ef => out'.eku_mask = ekuFlagsToMask ef)

private abbrev eAdd64 {rs : List Ty} (a b : Arg Val i64)
    (k : Tup Val [i64] → Expr Val Cont rs) : Expr Val Cont rs :=
  .let_ { sig := [i64, i64], code := OpCode.add i64, args := (a, b, ()) } k

private abbrev eSub64 {rs : List Ty} (a b : Arg Val i64)
    (k : Tup Val [i64] → Expr Val Cont rs) : Expr Val Cont rs :=
  .let_ { sig := [i64, i64], code := OpCode.sub i64, args := (a, b, ()) } k

private abbrev eCmp32 {rs : List Ty} (op : CmpOp) (a b : Arg Val i32)
    (k : Tup Val [Ty.bool] → Expr Val Cont rs) : Expr Val Cont rs :=
  .let_ { sig := [i32, i32], code := OpCode.cmp op i32 Ty.bool rfl, args := (a, b, ()) } k

private abbrev eCmp64 {rs : List Ty} (op : CmpOp) (a b : Arg Val i64)
    (k : Tup Val [Ty.bool] → Expr Val Cont rs) : Expr Val Cont rs :=
  .let_ { sig := [i64, i64], code := OpCode.cmp op i64 Ty.bool rfl, args := (a, b, ()) } k

private abbrev eTrunc8 {rs : List Ty} (n : BitVec 32)
    (k : Tup Val [i8] → Expr Val Cont rs) : Expr Val Cont rs :=
  .let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm n, ()) } k

private abbrev eZext32 {rs : List Ty} (a : Arg Val i8)
    (k : Tup Val [i32] → Expr Val Cont rs) : Expr Val Cont rs :=
  .let_ { sig := [i8], code := OpCode.zext 8 32, args := (a, ()) } k

private abbrev eSext64 {rs : List Ty} (n : BitVec 32)
    (k : Tup Val [i64] → Expr Val Cont rs) : Expr Val Cont rs :=
  .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm n, ()) } k

private abbrev eZeroCbs {rs : List Ty} (p : BitVec 64) (k : Expr Val Cont rs) : Expr Val Cont rs :=
  .store (t := i64) (Arg.imm 0#64) (Arg.var p)
    (eAdd64 (Arg.var p) (Arg.imm 8#64) fun u => .store (t := i64) (Arg.imm 0#64) (Arg.var u.fst) k)

private abbrev eLoadOff {rs : List Ty} (p off : BitVec 64)
    (k : BitVec 64 → Expr Val Cont rs) : Expr Val Cont rs :=
  eAdd64 (Arg.var p) (Arg.imm off) fun lp => .load i64 (Arg.var lp.fst) k

private abbrev eIdx0 {rs : List Ty} (p off : BitVec 64)
    (k : Tup Val [i64] → Expr Val Cont rs) : Expr Val Cont rs :=
  eAdd64 (Arg.var p) (Arg.imm off) fun p0 =>
  eSext64 0#32 fun z => eAdd64 (Arg.var p0.fst) (Arg.var z.fst) k

private abbrev eDerJnz {rs : List Ty} (cbsPtr : BitVec 64) (tag : BitVec 32) (outPtr : BitVec 64)
    (t e : Expr Val Cont rs) : Expr Val Cont rs :=
  eTrunc8 tag fun tg =>
  .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
    (Arg.var cbsPtr, Arg.var tg.fst, Arg.var outPtr, ()) fun r =>
  eCmp32 .ne (Arg.var r.fst) (Arg.imm 0#32) fun ok => .jnz (Arg.var ok.fst) t e

private abbrev mkCbs (base : BitVec 64) (off len : Nat) : CBS :=
  { data := base + BitVec.ofNat 64 off, len := BitVec.ofNat 64 len }

private theorem mkCbs_len {base : BitVec 64} {off : Nat} {bs : List UInt8}
    (hlt : bs.length < 2 ^ 64) : bs.length = (mkCbs base off bs.length).len.toNat := by
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem bv64_sub_ofNat {a b : BitVec 64} {na nb : Nat} (ha : na = a.toNat)
    (hb : nb = b.toNat) (hle : nb ≤ na) : a - b = BitVec.ofNat 64 (na - nb) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, ← ha, ← hb]; exact hle),
    ← ha, ← hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := a.isLt; omega)]

private theorem bv64_ult_ofNat {n m : Nat} (hn : n < 2 ^ 64) (hm : m < 2 ^ 64) :
    (BitVec.ofNat 64 n).ult (BitVec.ofNat 64 m) = decide (n < m) := by
  simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm]

private theorem bv64_bne0_cons {b : UInt8} {r : List UInt8} (hlt : (b :: r).length < 2 ^ 64) :
    (BitVec.ofNat 64 (b :: r).length != 0#64) = true := by
  rw [bne_iff_ne]; intro h; have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; simp at this

private theorem drop_of_drop {xs ys zs : List UInt8} {a b c : Nat} (hy : ys = xs.drop a)
    (hz : zs = ys.drop b) (h : c = a + b) : zs = xs.drop c := by rw [h, hz, hy, List.drop_drop]

private theorem slice_of_suffix {xs ys zs : List UInt8} {a b c d : Nat} (hy : ys = xs.drop a)
    (hz : zs = (ys.drop b).take c) (h : d = a + b) : zs = (xs.drop d).take c := by
  rw [h, hz, hy, List.drop_drop]

private theorem slice_of_take {xs ys zs : List UInt8} {a l b c d : Nat}
    (hy : ys = (xs.drop a).take l) (hz : zs = (ys.drop b).take c) (h : d = a + b)
    (hle : b + c ≤ l) : (xs.drop d).take c = zs := by
  rw [hz, hy, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega), ← h]

private theorem bv64_ofNat_toNat {v : BitVec 64} {n : Nat} (heq : v = BitVec.ofNat 64 n)
    (hlt : n < 2 ^ 64) : v.toNat = n := by
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem parsed_At_to_region {rec : BSSL_X509_PARSED} {p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (rec.At p) ⋆ R) m) : (region p 200 ⋆ R) m :=
  sep_mono (fun _ h => ⟨rec.toBytes, rec.toBytes_length, h.symm⟩) hm

private theorem reg_1cbs_p {c1 : CBS} {p1 outPtr : BitVec 64} {out : BSSL_X509_PARSED}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (c1.At p1) ⋆ Eq (out.At outPtr) ⋆ R) m) :
    (region p1 16 ⋆ region outPtr 200 ⋆ R) m := by
  have r1 := cbs_At_to_region (p := p1) (by fperm hm)
  have r2 := parsed_At_to_region (p := outPtr) (by fperm r1); fperm r2

private theorem reg_2cbs_p {c1 c2 : CBS} {p1 p2 outPtr : BitVec 64} {out : BSSL_X509_PARSED}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (c1.At p1) ⋆ Eq (c2.At p2) ⋆ Eq (out.At outPtr) ⋆ R) m) :
    (region p1 16 ⋆ region p2 16 ⋆ region outPtr 200 ⋆ R) m := by
  have r1 := cbs_At_to_region (p := p1) (by fperm hm)
  have r2 := reg_1cbs_p (p1 := p2) (outPtr := outPtr) (by fperm r1); fperm r2

private theorem reg_3cbs_p {c1 c2 c3 : CBS} {p1 p2 p3 outPtr : BitVec 64} {out : BSSL_X509_PARSED}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (c1.At p1) ⋆ Eq (c2.At p2) ⋆ Eq (c3.At p3) ⋆ Eq (out.At outPtr) ⋆ R) m) :
    (region p1 16 ⋆ region p2 16 ⋆ region p3 16 ⋆ region outPtr 200 ⋆ R) m := by
  have r1 := cbs_At_to_region (p := p1) (by fperm hm)
  have r2 := reg_2cbs_p (p1 := p2) (p2 := p3) (outPtr := outPtr) (by fperm r1); fperm r2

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

private theorem u8_map_of_to (xs : List UInt8) :
    (xs.map UInt8.toBitVec).map UInt8.ofBitVec = xs := by
  rw [List.map_map]; exact List.map_id'' (fun _ => rfl) xs

private theorem pop_region_same_dom {p : BitVec 64} {n : Nat} {H : Mem 64 → Prop}
    {m0 m1 m2 : Mem 64} (hPush : (region p n ⋆ Eq m0) m1)
    (hPop : (H ⋆ region p n) m2) (hdom : ∀ a, a ∈ m1 ↔ a ∈ m2) :
    ((fun m' => H m' ∧ ∀ a, a ∈ m0 ↔ a ∈ m') ⋆ region p n) m2 := by
  obtain ⟨r1, m0', hu1, hd1, hr1, rfl⟩ := sep_iff.mp hPush
  obtain ⟨mH, r2, hu2, hd2, hH, hr2⟩ := sep_iff.mp hPop
  refine sep_iff.mpr ⟨mH, r2, hu2, hd2, ⟨hH, fun a => ?_⟩, hr2⟩
  have hrDom := region_same_dom hr1 hr2 a
  have h1a : a ∈ m1 ↔ a ∈ r1 ∨ a ∈ m0 := by
    rw [← hu1, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
  have h2a : a ∈ m2 ↔ a ∈ mH ∨ a ∈ r2 := by
    rw [← hu2, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
  have hnd1 := mem_inter_empty_iff.mp hd1 a; have hnd2 := mem_inter_empty_iff.mp hd2 a
  constructor
  · intro ha
    have hnr2 : a ∉ r2 := fun hr => hnd1 (hrDom.mpr hr) ha
    exact (h2a.mp ((hdom a).mp (h1a.mpr (Or.inr ha)))).elim id (fun h => absurd h hnr2)
  · intro ha
    have hnr1 : a ∉ r1 := fun hr => hnd2 ha (hrDom.mp hr)
    exact (h1a.mp ((hdom a).mpr (h2a.mpr (Or.inl ha)))).elim (fun h => absurd h hnr1) id

private theorem parsed_carve_region {rec : BSSL_X509_PARSED} {p : BitVec 64} {off len : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hle : off + len ≤ 200) (hm : (Eq (rec.At p) ⋆ R) m) :
    (region (p + BitVec.ofNat 64 off) len ⋆ (byteArr p (rec.toBytes.take off) ⋆
      byteArr (p + BitVec.ofNat 64 (off + len)) (rec.toBytes.drop (off + len)) ⋆ R)) m := by
  have h200 := rec.toBytes_length
  rw [show rec.At p = rec.toBytes.At p from rfl, ← byteArr_eq_At p rec.toBytes (by omega),
    byteArr_slice p rec.toBytes (off := off) (len := len) (by omega)] at hm
  have hml : ((rec.toBytes.drop off).take len).length = len := by
    rw [List.length_take, List.length_drop]; omega
  have h1 := sep_mono (fun _ h => byteArr_to_region_len hml (by omega) h) (by fperm hm); fperm h1

private theorem parsed_repack_bytes {rec : BSSL_X509_PARSED} {p : BitVec 64} {off len : Nat}
    {mid : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} (hle : off + len ≤ 200)
    (hml : mid.length = len)
    (hm : (Eq (mid.At (p + BitVec.ofNat 64 off)) ⋆ (byteArr p (rec.toBytes.take off) ⋆
      byteArr (p + BitVec.ofNat 64 (off + len)) (rec.toBytes.drop (off + len)) ⋆ R)) m) :
    (Eq ((rec.toBytes.take off ++ mid ++ rec.toBytes.drop (off + len)).At p) ⋆ R) m := by
  have h200 := rec.toBytes_length
  rw [← byteArr_eq_At (p + BitVec.ofNat 64 off) mid (by omega)] at hm
  have hrep := byteArr_replace (a := p) (bs := rec.toBytes) (mid := mid) (off := off) (len := len)
    hml (by omega)
  rw [← byteArr_eq_At _ _ (by simp [hml, List.length_take, List.length_drop, h200]; omega),
    ← hrep]; fperm hm

private theorem parsed_store_i8 {rec : BSSL_X509_PARSED} {p : BitVec 64} {off : Nat} (v : BitVec 8)
    {R : Mem 64 → Prop} {m : Mem 64} (hle : off + 1 ≤ 200) (hm : (Eq (rec.At p) ⋆ R) m) :
    storeOk m i8 (p + BitVec.ofNat 64 off) ∧
      (Eq ((rec.toBytes.take off ++ Int.toBytes 1 v.toInt ++ rec.toBytes.drop (off + 1)).At p) ⋆ R)
        (storeMem m i8 (p + BitVec.ofNat 64 off) v) := by
  obtain ⟨_, hold⟩ := region_to_cell8 (parsed_carve_region (off := off) (len := 1) hle hm)
  obtain ⟨hs, hm'⟩ := store_cell (t := i8) v (by decide) hold
  refine ⟨hs, parsed_repack_bytes hle (Int.toBytes_length 1 _) ?_⟩
  rw [cell_i8_eq_bytes] at hm'; exact hm'

private theorem parsed_store_i64 {rec : BSSL_X509_PARSED} {p : BitVec 64} {off : Nat}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (hle : off + 8 ≤ 200)
    (hm : (Eq (rec.At p) ⋆ R) m) :
    storeOk m i64 (p + BitVec.ofNat 64 off) ∧
      (Eq ((rec.toBytes.take off ++ Int.toBytes 8 v.toInt ++ rec.toBytes.drop (off + 8)).At p) ⋆ R)
        (storeMem m i64 (p + BitVec.ofNat 64 off) v) := by
  obtain ⟨_, hold⟩ := region_to_cell64 (parsed_carve_region (off := off) (len := 8) hle hm)
  obtain ⟨hs, hm'⟩ := store_cell64 v hold
  exact ⟨hs, parsed_repack_bytes hle (Int.toBytes_length 8 _) hm'⟩

private theorem parsed_repack_region {rec : BSSL_X509_PARSED} {p : BitVec 64} {off len : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hle : off + len ≤ 200)
    (hm : (region (p + BitVec.ofNat 64 off) len ⋆ (byteArr p (rec.toBytes.take off) ⋆
      byteArr (p + BitVec.ofNat 64 (off + len)) (rec.toBytes.drop (off + len)) ⋆ R)) m) :
    (region p 200 ⋆ R) m := by
  have h200 := rec.toBytes_length
  have h1 : (region p off ⋆ region (p + BitVec.ofNat 64 off) len ⋆
      region (p + BitVec.ofNat 64 (off + len)) (200 - (off + len)) ⋆ R) m := by
    have r1 := sep_mono (fun _ h => byteArr_to_region_len
      (by rw [List.length_take]; omega : (rec.toBytes.take off).length = off) (by omega) h)
      (by fperm hm)
    have r2 := sep_mono (fun _ h => byteArr_to_region_len
      (by rw [List.length_drop]; omega :
        (rec.toBytes.drop (off + len)).length = 200 - (off + len)) (by omega) h) (by fperm r1)
    fperm r2
  have s1 := region_split_eq (a := p) (n := 200) (n1 := off) (n2 := 200 - off) (by omega)
    (by decide)
  have s2 := region_split_eq (a := p + BitVec.ofNat 64 off) (n := 200 - off)
    (n1 := len) (n2 := 200 - (off + len)) (by omega) (by omega)
  rw [ptr_add_ofNat_assoc] at s2; rw [s1, s2]; fperm h1

private theorem parsed_carve_spki_out {rec : BSSL_X509_PARSED} {p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (rec.At p) ⋆ R) m) :
    (region (p + 94#64) 1 ⋆ region (p + 132#64) 65 ⋆ (byteArr p (rec.toBytes.take 94) ⋆
      byteArr (p + 95#64) ((rec.toBytes.drop 95).take 37) ⋆
      byteArr (p + 197#64) (rec.toBytes.drop 197) ⋆ R)) m := by
  have h200 := rec.toBytes_length
  have h1 := parsed_carve_region (off := 94) (len := 1) (by decide) hm
  have hs := byteArr_slice (p + 95#64) (rec.toBytes.drop 95) (off := 37) (len := 65)
    (by rw [List.length_drop, h200]; decide)
  rw [ptr_add_ofNat_assoc, ptr_add_ofNat_assoc, List.drop_drop, List.drop_drop,
    show 95 + 37 = 132 from rfl, show 95 + (37 + 65) = 197 from rfl] at hs
  rw [hs] at h1
  have hml : ((rec.toBytes.drop 132).take 65).length = 65 := by
    rw [List.length_take, List.length_drop, h200]; decide
  have h2 := sep_mono (fun _ h => byteArr_to_region_len hml (by decide) h) (by fperm h1); fperm h2

private theorem parsed_repack_spki_out {rec : BSSL_X509_PARSED} {p : BitVec 64}
    (kt : BitVec 8) (pk65 : List UInt8) (hpk65 : pk65.length = 65)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell8 (p + 94#64) kt ⋆ Eq (pk65.At (p + 132#64)) ⋆ (byteArr p (rec.toBytes.take 94) ⋆
      byteArr (p + 95#64) ((rec.toBytes.drop 95).take 37) ⋆
      byteArr (p + 197#64) (rec.toBytes.drop 197) ⋆ R)) m) :
    (Eq (((rec.set_spki_key_type kt).set_pubkey
      ⟨pk65.map UInt8.toBitVec, by simp [hpk65]⟩).At p) ⋆ R) m := by
  have h200 := rec.toBytes_length
  let pkArr : C0Arr (BitVec 8) 65 := ⟨pk65.map UInt8.toBitVec, by simp [hpk65]⟩
  let rec1 := rec.set_spki_key_type kt
  have hKtB : cell8 (p + 94#64) kt = byteArr (p + 94#64) (Int.toBytes 1 kt.toInt) := by
    dsimp only [cell8]
    rw [cell_i8_eq_bytes, byteArr_eq_bytes _ _ (by rw [Int.toBytes_length]; decide)]
  rw [hKtB, (byteArr_eq_At (p + 132#64) pk65 (by omega)).symm] at hm
  have j1 := byteArr_join (a := p) (p := p + 94#64) (xs := rec.toBytes.take 94)
    (ys := Int.toBytes 1 kt.toInt) (by rw [List.length_take, h200]; rfl)
  have j2 := byteArr_join (a := p) (p := p + 95#64)
    (xs := rec.toBytes.take 94 ++ Int.toBytes 1 kt.toInt)
    (ys := (rec.toBytes.drop 95).take 37) (by simp [List.length_take, Int.toBytes_length, h200])
  have hl : (rec.toBytes.take 94 ++ Int.toBytes 1 kt.toInt).length = 95 := by
    simp [List.length_take, Int.toBytes_length, h200]
  have h1 : (byteArr p (rec1.toBytes.take 132) ⋆ byteArr (p + 132#64) pk65 ⋆
      byteArr (p + 197#64) (rec1.toBytes.drop 197) ⋆ R) m := by
    have ht : rec.toBytes.take 94 ++ Int.toBytes 1 kt.toInt ++ (rec.toBytes.drop 95).take 37 =
        rec1.toBytes.take 132 := by
      dsimp only [rec1]; rw [← rec.set_spki_key_type_toBytes, List.take_append,
        List.take_of_length_le (l := rec.toBytes.take 94 ++ Int.toBytes 1 kt.toInt) (by omega), hl]
    have hd : rec.toBytes.drop 197 = rec1.toBytes.drop 197 := by
      dsimp only [rec1]; rw [← rec.set_spki_key_type_toBytes, List.drop_append, hl,
        List.drop_of_length_le (l := rec.toBytes.take 94 ++ Int.toBytes 1 kt.toInt) (by omega),
        List.nil_append, List.drop_drop]
    rw [← ht, ← hd, ← j2, ← j1]; fperm hm
  have hrep := byteArr_replace (a := p) (bs := rec1.toBytes) (mid := pk65) (off := 132) (len := 65)
    hpk65 (by rw [rec1.toBytes_length]; decide)
  have h2 : (byteArr p (rec1.toBytes.take 132 ++ pk65 ++ rec1.toBytes.drop 197) ⋆ R) m := by
    rw [← hrep]; fperm h1
  rw [show rec1.toBytes.take 132 ++ pk65 ++ rec1.toBytes.drop 197 =
    (rec1.set_pubkey pkArr).toBytes by
      rw [← rec1.set_pubkey_toBytes, c0ArrToBytes_u8_eq_map, u8_map_of_to],
    byteArr_eq_At _ _ (by rw [(rec1.set_pubkey pkArr).toBytes_length]; decide)] at h2
  exact h2

/-- Universal slice-preserving `bssl_der_get_tlv` wrapper for cursors into `certDer`. -/
private theorem wpRoInd_call_der24_sub_jnz {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cbsPtr outPtr basePtr : BitVec 64} {tag32 : BitVec 32}
    {endOff certLen : Nat} {curBs : List UInt8} {Rest R : Mem 64 → Prop} {t e : Expr Val Cont rs}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hcNe : cbsPtr ≠ 0#64) (hoNe : outPtr ≠ 0#64) (hbNe : basePtr ≠ 0#64)
    (hNull : webPkiNullReserved ro m) (hDisj : m.inter ro.mem = ∅)
    (hBaseNW : basePtr.toNat + certLen < 2 ^ 64)
    (hEndLe : endOff ≤ certLen) (hCurLe : curBs.length ≤ endOff)
    (hm : (Eq ((mkCbs basePtr (endOff - curBs.length) curBs.length).At cbsPtr) ⋆
           region outPtr 16 ⋆ Rest ⋆ R) m)
    (hfb : WebPkiFrameBytesReadable ro m R
      (basePtr + BitVec.ofNat 64 (endOff - curBs.length)) curBs)
    (hkNone : derGetTlv24 curBs (UInt8.ofBitVec (tag32.setWidth 8)) = none →
      wpRoInd ro Γ Ψ Q X e m)
    (hkSome : ∀ (valBs remBs : List UInt8) (m' : Mem 64),
      derGetTlv24 curBs (UInt8.ofBitVec (tag32.setWidth 8)) = some (valBs, remBs) →
      (curBs.length - (valBs.length + remBs.length)) + valBs.length + remBs.length = curBs.length →
      2 ≤ curBs.length - (valBs.length + remBs.length) →
      endOff - curBs.length ≤ endOff - remBs.length - valBs.length →
      valBs = (curBs.drop ((endOff - remBs.length - valBs.length) -
        (endOff - curBs.length))).take valBs.length →
      remBs = curBs.drop (curBs.length - remBs.length) →
      (Eq ((mkCbs basePtr (endOff - remBs.length) remBs.length).At cbsPtr) ⋆
       Eq ((mkCbs basePtr (endOff - remBs.length - valBs.length) valBs.length).At outPtr) ⋆
       Rest ⋆ R) m' →
      (∀ a, a ∈ m ↔ a ∈ m') → webPkiNullReserved ro m' → m'.inter ro.mem = ∅ →
      WebPkiFrameBytesReadable ro m' R
        (basePtr + BitVec.ofNat 64 (endOff - remBs.length)) remBs →
      WebPkiFrameBytesReadable ro m' R
        (basePtr + BitVec.ofNat 64 (endOff - remBs.length - valBs.length)) valBs →
      wpRoInd ro Γ Ψ Q X t m') :
    wpRoInd ro Γ Ψ Q X (eDerJnz cbsPtr tag32 outPtr t e) m := by
  let cCur := mkCbs basePtr (endOff - curBs.length) curBs.length
  have hCurFit : curBs.length < 2 ^ 64 := by omega
  have hCurLen : curBs.length = cCur.len.toNat := mkCbs_len hCurFit
  have hCurNe := ptr_add_ne_zero hbNe hBaseNW (off := endOff - curBs.length) (by omega)
  refine wpRoInd_call_der24_u32_jnz hDer hcNe hoNe hCurNe hCurLen (by fperm hm)
    (frameBytesReadable_weaken_R hfb fun _ hmr => ⟨Rest, by fperm hmr⟩) hkNone ?_
  intro valBs remBs m' hD hhdr hsum hvalV hremV hm' hdom _ _
  let hdr := curBs.length - (valBs.length + remBs.length)
  let valOff := endOff - remBs.length - valBs.length
  have hHdrGe2 : 2 ≤ hdr := by rcases hhdr with h | h | h | h <;> omega
  have hPtrVal : cCur.data + BitVec.ofNat 64 hdr = basePtr + BitVec.ofNat 64 valOff := by
    dsimp only [cCur, hdr, valOff]; rw [ptr_add_ofNat_assoc]; congr 2; omega
  have hPtrRem : cCur.data + BitVec.ofNat 64 hdr + BitVec.ofNat 64 valBs.length =
      basePtr + BitVec.ofNat 64 (endOff - remBs.length) := by
    rw [hPtrVal, ptr_add_ofNat_assoc]; congr 2; omega
  have hm'' : (Eq ((mkCbs basePtr (endOff - remBs.length) remBs.length).At cbsPtr) ⋆
               Eq ((mkCbs basePtr valOff valBs.length).At outPtr) ⋆ Rest ⋆ R) m' := by
    rw [hPtrRem, hPtrVal] at hm'; fperm hm'
  have hfb' := frameBytesReadable_ro_inter hfb (mem_inter_ro_of_same_dom hdom)
  have hfbVal : WebPkiFrameBytesReadable ro m' R (basePtr + BitVec.ofNat 64 valOff) valBs := by
    have hs := frameBytesReadable_slice hfb' (off := hdr) (len := valBs.length) (by omega)
      (Nat.le_of_lt hCurFit)
    rw [hPtrVal] at hs; exact hvalV.symm ▸ hs
  have hfbRem : WebPkiFrameBytesReadable ro m' R
      (basePtr + BitVec.ofNat 64 (endOff - remBs.length)) remBs := by
    have hs := frameBytesReadable_slice hfb' (off := hdr + valBs.length) (len := remBs.length)
      (by omega) (Nat.le_of_lt hCurFit)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, hPtrRem,
      List.take_of_length_le (by simp [List.length_drop, hdr]; omega)] at hs
    exact hremV.symm ▸ hs
  exact hkSome valBs remBs m' hD hsum hHdrGe2 (by omega)
    (by rw [show valOff - (endOff - curBs.length) = hdr by dsimp only [valOff, hdr]; omega]
        exact hvalV)
    (by rw [show curBs.length - remBs.length = hdr + valBs.length by dsimp only [hdr]; omega]
        exact hremV)
    hm'' hdom (nullReserved_of_same_dom hdom hNull) (mem_inter_ro_of_same_dom hdom hDisj)
    hfbRem hfbVal

private theorem wpRoInd_let_sub64 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {a b : BitVec 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wpRoInd ro Γ Ψ Q X (k (a - b, ())) m) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var a, Arg.var b, ()) } k)
      m := h

private theorem wpRoInd_let_trunc32_8 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {a : BitVec 32}
    {k : Tup Val [i8] → Expr Val Cont rs}
    (h : wpRoInd ro Γ Ψ Q X (k (a.setWidth 8, ())) m) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm a, ()) } k) m := h

private theorem parseDerTime14WebPki_props {bs t14 rem : List UInt8}
    (h : parseDerTime14WebPki bs = some (t14, rem)) :
    t14.length = 14 ∧ rem.length ≤ bs.length ∧ rem = bs.drop (bs.length - rem.length) := by
  unfold parseDerTime14WebPki at h; dsimp only at h; split at h
  · rename_i t' r' hRaw; by_cases hv : isValidTime14 t' = true
    · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      split at hRaw
      · rename_i tail; cases hD : derGetTlv24 (23 :: tail) 23 with
        | none => simp [hD] at hRaw
        | some p1 =>
          rcases p1 with ⟨t, r⟩; simp [hD] at hRaw; have hs := derGetTlv24_some_slice hD
          rcases hRaw with ⟨⟨htL, _⟩, rfl, rfl⟩
          have hE : (23 :: tail).length - r.length =
              (23 :: tail).length - (t.length + r.length) + t.length := by have := hs.2.1; omega
          exact ⟨by split <;> simp [htL], by have := hs.2.1; omega, hE ▸ hs.2.2.2⟩
      · rename_i tail; cases hD : derGetTlv24 (24 :: tail) 24 with
        | none => simp [hD] at hRaw
        | some p1 =>
          rcases p1 with ⟨t, r⟩; simp [hD] at hRaw; have hs := derGetTlv24_some_slice hD
          rcases hRaw with ⟨⟨htL, _⟩, rfl, rfl⟩
          have hE : (24 :: tail).length - r.length =
              (24 :: tail).length - (t.length + r.length) + t.length := by have := hs.2.1; omega
          exact ⟨by simp [htL], by have := hs.2.1; omega, hE ▸ hs.2.2.2⟩
      · cases hRaw
    · simp [hv] at h
  · cases h

private theorem parseSpkiMixed_pubkey_le65 {spki : List UInt8} {kt : KeyType} {pk : List UInt8}
    (h : parseSpkiMixed spki = some (kt, pk)) : pk.length ≤ 65 := by
  unfold parseSpkiMixed at h
  rcases h1 : derGetTlv24 spki 0x30 with _ | ⟨alg, spki1⟩; · simp only [h1] at h; cases h
  simp only [h1] at h
  rcases h2 : derGetTlv24 spki1 0x03 with _ | ⟨pkBits, _ | _⟩ <;> try (simp only [h2] at h; cases h)
  simp only [h2] at h
  rcases h3 : derGetTlv24 alg 0x06 with _ | ⟨algOid, algRest⟩; · simp only [h3] at h; cases h
  simp only [h3] at h; split at h
  · split at h
    · rename_i hok; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hok; simp [hok.1.2]
    · cases h
  · split at h
    · rcases h4 : derGetTlv24 algRest 0x06 with _ | ⟨curveOid, _ | _⟩ <;>
        try (simp only [h4] at h; cases h)
      simp only [h4] at h; split at h
      · rename_i hok; split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hok; simp [hok.1.2]
        · cases h
      · cases h
    · cases h

private abbrev pcVerStep (tbs0 : List UInt8) : Option (Nat × List UInt8) :=
  match tbs0 with
  | 0xa0 :: _ => match derGetTlv24 tbs0 0xa0 with
    | some (verWrap, tbsRest) => match derGetTlv24 verWrap 0x02 with
      | some ([v], []) => if decide (v.toNat > 2) then none else some (v.toNat, tbsRest)
      | _ => none
    | _ => none
  | _ => some (0, tbs0)

private abbrev pcSpkiExtStep (tbs6 : List UInt8) (ver : Nat) :
    Option (KeyType × List UInt8 × ParsedV3Exts) :=
  match derGetTlv24 tbs6 0x30 with
  | none => none
  | some (spki, tbs7) => match parseSpkiMixed spki, parseV3TailWebPki tbs7 ver with
    | some (kt, pk), some exts => some (kt, pk, exts)
    | _, _ => none

private abbrev pcValSubjStep (tbs4 : List UInt8) (ver : Nat) :
    Option (List UInt8 × List UInt8 × List UInt8 × KeyType × List UInt8 × ParsedV3Exts) :=
  match derGetTlv24 tbs4 0x30 with
  | none => none
  | some (validity, tbs5) => match parseDerTime14WebPki validity with
    | none => none
    | some (nb14, val1) => match parseDerTime14WebPki val1 with
      | some (na14, []) => if !time14Le nb14 na14 then none else
        match derGetTlv24 tbs5 0x30 with
        | none => none
        | some (subject, tbs6) => if (parseDerNameRdns subject).isNone then none else
          (pcSpkiExtStep tbs6 ver).map fun (kt, pk, exts) => (nb14, na14, subject, kt, pk, exts)
      | _ => none

private abbrev pcSerialIssStep (tbs1 outerAlg : List UInt8) (ver : Nat) :
    Option (List UInt8 × List UInt8 × List UInt8 × List UInt8 ×
      KeyType × List UInt8 × ParsedV3Exts) :=
  match derGetTlv24 tbs1 0x02 with
  | none => none
  | some (serial, tbs2) => if !derIntegerValid24 serial false then none else
    match derGetTlv24 tbs2 0x30 with
    | none => none
    | some (innerAlg, tbs3) => if innerAlg != outerAlg then none else
      match derGetTlv24 tbs3 0x30 with
      | none => none
      | some (issuer, tbs4) => if issuer.isEmpty || (parseDerNameRdns issuer).isNone then none else
        (pcValSubjStep tbs4 ver).map fun (nb14, na14, subject, kt, pk, exts) =>
          (issuer, nb14, na14, subject, kt, pk, exts)

private abbrev pcTbsStep (tbs0 outerAlg : List UInt8) :
    Option (Nat × List UInt8 × List UInt8 × List UInt8 × List UInt8 ×
      KeyType × List UInt8 × ParsedV3Exts) :=
  match pcVerStep tbs0 with
  | none => none
  | some (ver, tbs1) =>
    (pcSerialIssStep tbs1 outerAlg ver).map fun (iss, nb, na, subj, kt, pk, exts) =>
      (ver, iss, nb, na, subj, kt, pk, exts)

private def sigLenOkWebPki (sigAlg : KeyType) (n : Nat) : Bool :=
  match sigAlg with | .ed25519 => n == 64 | .ecdsaP256 => decide (8 ≤ n) && decide (n ≤ 72)

private theorem parseX509CertWebPki_after_sig
    {certDer cs tbs0 cs1 outerAlg cs2 sigBits : List UInt8}
    {sigAlg : KeyType} (hGe16 : 16 ≤ certDer.length)
    (hD1 : derGetTlv24 certDer 0x30 = some (cs, []))
    (hD2 : derGetTlv24 cs 0x30 = some (tbs0, cs1))
    (hEndGt : certDer.length - cs.length < certDer.length - cs1.length)
    (hD3 : derGetTlv24 cs1 0x30 = some (outerAlg, cs2))
    (hSa : parseSigAlgSeq outerAlg = some sigAlg)
    (hD4 : derGetTlv24 cs2 0x03 = some (sigBits, []))
    (hBsOk : derBitstringValid24 sigBits = true) (hSb0 : sigBits.getD 0 1 = 0)
    (hSlo : sigLenOkWebPki sigAlg (sigBits.drop 1).length = true) :
    parseX509CertWebPki certDer =
      (pcTbsStep tbs0 outerAlg).map fun (ver, iss, nb, na, subj, kt, pk, exts) =>
        { tbsDer := (certDer.drop (certDer.length - cs.length)).take
            ((certDer.length - cs1.length) - (certDer.length - cs.length))
          sigAlg, sigRaw := sigBits.drop 1, version := ver, issuer := iss
          notBefore := nb, notAfter := na, subject := subj, spkiKeyType := kt, pubkey := pk,
          exts } := by
  unfold parseX509CertWebPki pcTbsStep pcSerialIssStep pcValSubjStep pcSpkiExtStep
  have h1 : ¬(certDer.length < 16) := by omega
  have h2 : ¬(certDer.length - cs1.length ≤ certDer.length - cs.length) := by omega
  simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte, hD1, hD2, hD3, hSa, hD4,
    hBsOk, hSb0, Bool.not_true, bne_self_eq_false, Bool.or_self]
  have hTail : ∀ (sa : KeyType) (ver : Nat) (tbs1 : List UInt8),
      (match derGetTlv24 tbs1 0x02 with
       | none => none
       | some (serial, tbs2) => if !derIntegerValid24 serial false then none else
         match derGetTlv24 tbs2 0x30 with
         | none => none
         | some (innerAlg, tbs3) => if innerAlg != outerAlg then none else
           match derGetTlv24 tbs3 0x30 with
           | none => none
           | some (issuer, tbs4) => if issuer.isEmpty || (parseDerNameRdns issuer).isNone then none
             else match derGetTlv24 tbs4 0x30 with
             | none => none
             | some (validity, tbs5) => match parseDerTime14WebPki validity with
               | none => none
               | some (nb14, val1) => match parseDerTime14WebPki val1 with
                 | some (na14, []) => if !time14Le nb14 na14 then none else
                   match derGetTlv24 tbs5 0x30 with
                   | none => none
                   | some (subject, tbs6) => if (parseDerNameRdns subject).isNone then none else
                     match derGetTlv24 tbs6 0x30 with
                     | none => none
                     | some (spki, tbs7) =>
                       match parseSpkiMixed spki, parseV3TailWebPki tbs7 ver with
                       | some (ktype, pk), some exts =>
                         some ({ tbsDer := (certDer.drop (certDer.length - cs.length)).take
                                  ((certDer.length - cs1.length) - (certDer.length - cs.length))
                                 sigAlg := sa, sigRaw := sigBits.drop 1, version := ver, issuer
                                 notBefore := nb14, notAfter := na14, subject, spkiKeyType := ktype
                                 pubkey := pk, exts } : ParsedX509Cert)
                       | _, _ => none
                 | _ => none) =
      (Option.map (fun (iss, nb, na, subj, kt, pk, exts) =>
        (ver, iss, nb, na, subj, kt, pk, exts)) (pcSerialIssStep tbs1 outerAlg ver)).map
        fun (ver, iss, nb, na, subj, kt, pk, exts) =>
          ({ tbsDer := (certDer.drop (certDer.length - cs.length)).take
               ((certDer.length - cs1.length) - (certDer.length - cs.length))
             sigAlg := sa, sigRaw := sigBits.drop 1, version := ver, issuer := iss
             notBefore := nb, notAfter := na, subject := subj, spkiKeyType := kt, pubkey := pk,
             exts } : ParsedX509Cert) := by
    intro sa ver tbs1; unfold pcSerialIssStep pcValSubjStep pcSpkiExtStep
    rcases derGetTlv24 tbs1 0x02 with _ | ⟨ser, tbs2⟩; · rfl
    dsimp only; cases derIntegerValid24 ser false <;>
      try (simp only [Bool.not_false, ↓reduceIte]; rfl)
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases derGetTlv24 tbs2 0x30 with _ | ⟨ia, tbs3⟩; · rfl
    dsimp only; cases (ia != outerAlg) <;> try (simp only [↓reduceIte]; rfl)
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases derGetTlv24 tbs3 0x30 with _ | ⟨iss, tbs4⟩; · rfl
    dsimp only; cases (iss.isEmpty || (parseDerNameRdns iss).isNone) <;>
      try (simp only [↓reduceIte]; rfl)
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases derGetTlv24 tbs4 0x30 with _ | ⟨val, tbs5⟩; · rfl
    dsimp only; rcases parseDerTime14WebPki val with _ | ⟨nb, val1⟩; · rfl
    dsimp only; rcases parseDerTime14WebPki val1 with _ | ⟨na, _ | _⟩; · rfl
    · dsimp only; cases time14Le nb na <;> try (simp only [Bool.not_false, ↓reduceIte]; rfl)
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rcases derGetTlv24 tbs5 0x30 with _ | ⟨subj, tbs6⟩; · rfl
      dsimp only; cases (parseDerNameRdns subj).isNone <;> try (simp only [↓reduceIte]; rfl)
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases derGetTlv24 tbs6 0x30 with _ | ⟨spki, tbs7⟩; · rfl
      dsimp only; rcases parseSpkiMixed spki with _ | ⟨kt, pk⟩; · rfl
      cases parseV3TailWebPki tbs7 ver <;> rfl
    · rfl
  cases sigAlg <;>
    (dsimp only [sigLenOkWebPki] at hSlo;
     simp only [hSlo, Bool.not_true, Bool.false_eq_true, ↓reduceIte];
     rcases tbs0 with _ | ⟨b0, rest⟩
     · exact hTail _ 0 []
     · by_cases hb : b0 = 0xa0
       · subst hb; dsimp only [pcVerStep]
         cases derGetTlv24 (0xa0 :: rest) 0xa0 with | none => rfl | some p1 =>
           rcases p1 with ⟨vw, tr⟩; dsimp only
           cases derGetTlv24 vw 0x02 with | none => rfl | some p2 =>
             rcases p2 with ⟨_ | ⟨v, _ | _⟩, _ | _⟩ <;> try rfl
             dsimp only; by_cases hv : v.toNat > 2
             · simp [hv]
             · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte]
               exact hTail _ v.toNat tr
       · have hPc : pcVerStep (b0 :: rest) = some (0, b0 :: rest) := by
           unfold pcVerStep; split
           · rename_i h; exact absurd (List.cons.inj h).1 hb
           · rfl
         rw [hPc]; dsimp only; split
         · rename_i h; split at h
           · rename_i h'; exact absurd (List.cons.inj h').1 hb
           · cases h
         · rename_i ver tbs1 h; split at h
           · rename_i h'; exact absurd (List.cons.inj h').1 hb
           · simp only [Option.some.injEq, Prod.mk.injEq] at h
             rcases h with ⟨rfl, rfl⟩; exact hTail _ 0 (b0 :: rest))

/-! ## 2. Stage 6: SPKI + V3 Extensions -/

private theorem wpRoInd_parse_cert_spki_exts {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {pTbs outPtr certPtr : BitVec 64} {tbsEnd certLen : Nat} {tbs6 : List UInt8}
    {out0 : BSSL_X509_PARSED} {Rest R : Mem 64 → Prop} {m : Mem 64} {dDone : Cont [i32]}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hSpki : Γ.Has "asym_parse_spki_mixed" (asymParseSpkiMixedSpec ro))
    (hExt : Γ.Has "asym_parse_v3_extensions" (asymParseV3ExtensionsSpec ro))
    (hpTbsNe : pTbs ≠ 0#64) (hc0 : certPtr ≠ 0#64)
    (hOutOffNe : ∀ off, off < 200 → outPtr + BitVec.ofNat 64 off ≠ 0#64)
    (hNull : webPkiNullReserved ro m) (hDisj : m.inter ro.mem = ∅)
    (hCertNW : certPtr.toNat + certLen < 2 ^ 64)
    (hEndLe : tbsEnd ≤ certLen) (hTbsLe : tbs6.length ≤ tbsEnd) (hEz : ParsedExtsZero out0)
    (hm : (Eq ((mkCbs certPtr (tbsEnd - tbs6.length) tbs6.length).At pTbs) ⋆
           Eq (out0.At outPtr) ⋆ Rest ⋆ R) m)
    (hfb : WebPkiFrameBytesReadable ro m R
      (certPtr + BitVec.ofNat 64 (tbsEnd - tbs6.length)) tbs6)
    (hFail : ∀ m', (region pTbs 16 ⋆ region outPtr 200 ⋆ Rest ⋆ R) m' →
      pcSpkiExtStep tbs6 out0.version.toNat = none → dDone (0#32, ()) m')
    (hOk : ∀ (kt : KeyType) (pk : List UInt8) (exts : ParsedV3Exts)
      (out' : BSSL_X509_PARSED) (m' : Mem 64),
      pcSpkiExtStep tbs6 out0.version.toNat = some (kt, pk, exts) →
      (∃ pkArr : C0Arr (BitVec 8) 65,
        (pkArr.toList.map UInt8.ofBitVec).take pk.length = pk ∧
        ParsedExtsUpdated ((out0.set_spki_key_type (keyTypeCode kt)).set_pubkey pkArr) out' exts) →
      (region pTbs 16 ⋆ Eq (out'.At outPtr) ⋆ Rest ⋆ R) m' → dDone (1#32, ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.stackalloc 16 8 (ts := [i32]) (fun pSpki dSpki =>
        eZeroCbs pSpki
          (eDerJnz pTbs 48#32 pSpki
            (eAdd64 (Arg.var outPtr) (Arg.imm 94#64) fun ktP =>
             eIdx0 outPtr 132#64 fun pkP =>
             .call (as := [i64, i64, i64]) (bs := [i32]) "asym_parse_spki_mixed"
               (Arg.var pSpki, Arg.var ktP.fst, Arg.var pkP.fst, ()) fun r2 =>
             eCmp32 .ne (Arg.var r2.fst) (Arg.imm 0#32) fun ok2 =>
             .jnz (Arg.var ok2.fst)
               (.call (as := [i64, i64]) (bs := [i32]) "asym_parse_v3_extensions"
                  (Arg.var pTbs, Arg.var outPtr, ()) fun r3 =>
                eCmp32 .ne (Arg.var r3.fst) (Arg.imm 0#32) fun ok3 =>
                .jnz (Arg.var ok3.fst) (.jump dSpki (Arg.imm 1#32, ()))
                  (.jump dSpki (Arg.imm 0#32, ())))
               (.jump dSpki (Arg.imm 0#32, ())))
            (.jump dSpki (Arg.imm 0#32, ()))))
        fun r => .jump dDone (Arg.var r.fst, ())) m := by
  refine wpRoInd_sa_cbs_zero (H := Eq m) rfl fun pSpki m1 hm1 hDisj1 hNull1 dSpki hdSpki => ?_
  obtain ⟨hNull1', hpSpkiNe⟩ := hNull1 hNull
  have hm1S := sep_subst_eq_l (by fperm hm1) hm
  have hFail1 : ∀ mF, (region pSpki 16 ⋆ region pTbs 16 ⋆ region outPtr 200 ⋆ Rest ⋆ R) mF →
      pcSpkiExtStep tbs6 out0.version.toNat = none → dSpki (0#32, ()) mF := fun mF hmF hN =>
    hdSpki (0#32, ()) mF (region pTbs 16 ⋆ region outPtr 200 ⋆ Rest ⋆ R) (by fperm hmF)
      fun m' hm' => hFail m' hm' hN
  refine wpRoInd_call_der24_sub_jnz hDer hpTbsNe hpSpkiNe hc0 hNull1' (hDisj1 hDisj) hCertNW
    hEndLe hTbsLe (Rest := Eq (out0.At outPtr) ⋆ Rest) (by fperm hm1S)
    (frameBytesReadable_ro_inter hfb hDisj1) ?_ ?_
  · intro hN; have h30 : derGetTlv24 tbs6 0x30 = none := hN
    exact hFail1 m1
      (by have r := reg_1cbs_p (p1 := pTbs) (outPtr := outPtr) (by fperm hm1S); fperm r)
      (by simp [pcSpkiExtStep, h30])
  · intro spkiBs tbs7 m2 hD1 hsum1 _ _ _ _ hm2 _ hNull2 hDisj2 hfbTbs7 hfbSpki
    let spkiOff := tbsEnd - tbs7.length - spkiBs.length
    let cTbs7 := mkCbs certPtr (tbsEnd - tbs7.length) tbs7.length
    let cSpki := mkCbs certPtr spkiOff spkiBs.length
    have hD1' : derGetTlv24 tbs6 0x30 = some (spkiBs, tbs7) := hD1
    have hSpkiNe := ptr_add_ne_zero hc0 hCertNW (off := spkiOff) (by omega)
    have hSpkiNW := ptr_add_no_wrap hCertNW (off := spkiOff) (sub := spkiBs.length) (by omega)
    have hSpkiLen : spkiBs.length = cSpki.len.toNat := mkCbs_len (by omega)
    have hz64 : BitVec.signExtend 64 0#32 = 0#64 := Base.bv64_signExtend_zero
    change wpRoInd ro Γ Ψ _ _ (.call (as := [i64, i64, i64]) (bs := [i32]) "asym_parse_spki_mixed"
      (Arg.var pSpki, Arg.var (outPtr + 94#64),
       Arg.var (outPtr + 132#64 + BitVec.signExtend 64 0#32), ()) _) m2
    rw [hz64, BitVec.add_zero]
    let OutPad : Mem 64 → Prop :=
      byteArr outPtr (out0.toBytes.take 94) ⋆
      byteArr (outPtr + 95#64) ((out0.toBytes.drop 95).take 37) ⋆
      byteArr (outPtr + 197#64) (out0.toBytes.drop 197)
    have hm2Carve : (Eq (cSpki.At pSpki) ⋆ region (outPtr + 94#64) 1 ⋆
        region (outPtr + 132#64) 65 ⋆ (Eq (cTbs7.At pTbs) ⋆ OutPad ⋆ Rest ⋆ R)) m2 := by
      have hc := parsed_carve_spki_out (p := outPtr) (by fperm hm2 :
        (Eq (out0.At outPtr) ⋆ (Eq (cTbs7.At pTbs) ⋆ Eq (cSpki.At pSpki) ⋆ Rest ⋆ R)) m2)
      dsimp only [OutPad]; fperm hc
    have hSpkiCond : ¬(pSpki = 0#64 ∨ outPtr + 94#64 = 0#64 ∨ outPtr + 132#64 = 0#64) := by
      intro h; rcases h with h | h | h
      · exact hpSpkiNe h
      · exact hOutOffNe 94 (by decide) h
      · exact hOutOffNe 132 (by decide) h
    cases hSp : parseSpkiMixed spkiBs with
    | none =>
      refine wpRoInd_call_has hSpki (fun r m' => r.1 = 0#32 ∧ m' = m2) ?_ ?_
      · dsimp only [asymParseSpkiMixedSpec, vals, Arg.val]; rw [ite_eq_right hSpkiCond]
        refine ⟨hNull2, hDisj2, cSpki, Eq (cTbs7.At pTbs) ⋆ OutPad ⋆ Rest ⋆ R, hm2Carve, ?_⟩
        rw [ite_eq_right hSpkiNe]
        refine ⟨spkiBs, hSpkiLen, hSpkiNW, frameBytesReadable_weaken_R hfbSpki fun _ hmr =>
          ⟨Eq (cTbs7.At pTbs) ⋆ OutPad ⋆ Rest, by fperm hmr⟩, ?_⟩
        rw [hSp]; exact ⟨rfl, rfl⟩
      · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr; subst m'
        refine wpRoInd_jnz_ne0_0 (hFail1 m2 (by
            have r := reg_2cbs_p (p1 := pSpki) (p2 := pTbs) (outPtr := outPtr) (by fperm hm2)
            fperm r) (by simp [pcSpkiExtStep, hD1', hSp]))
    | some ktPk =>
      rcases ktPk with ⟨kt, pk⟩
      have hPkLe65 : pk.length ≤ 65 := parseSpkiMixed_pubkey_le65 hSp
      let pk65 : List UInt8 := pk ++ List.replicate (65 - pk.length) 0
      have hPk65L : pk65.length = 65 := by simp [pk65]; omega
      let pkArr : C0Arr (BitVec 8) 65 := ⟨pk65.map UInt8.toBitVec, by simp [hPk65L]⟩
      let out2 : BSSL_X509_PARSED := (out0.set_spki_key_type (keyTypeCode kt)).set_pubkey pkArr
      obtain ⟨mR2, hm2Split, hR2⟩ := sep_exists_split (by fperm hm2Carve :
        ((Eq (cTbs7.At pTbs) ⋆ OutPad ⋆ Rest ⋆ R) ⋆
          (Eq (cSpki.At pSpki) ⋆ region (outPtr + 94#64) 1 ⋆ region (outPtr + 132#64) 65)) m2)
      have hm2Eq : (Eq (cSpki.At pSpki) ⋆ region (outPtr + 94#64) 1 ⋆
          region (outPtr + 132#64) 65 ⋆ Eq mR2) m2 := by fperm hm2Split
      refine wpRoInd_call_has hSpki (fun r m3 => r.1 = 1#32 ∧
          (Eq (cSpki.At pSpki) ⋆ cell8 (outPtr + 94#64) (keyTypeCode kt) ⋆
            Eq (pk65.At (outPtr + 132#64)) ⋆ Eq mR2) m3) ?_ ?_
      · dsimp only [asymParseSpkiMixedSpec, vals, Arg.val]; rw [ite_eq_right hSpkiCond]
        refine ⟨hNull2, hDisj2, cSpki, Eq mR2, hm2Eq, ?_⟩
        rw [ite_eq_right hSpkiNe]
        refine ⟨spkiBs, hSpkiLen, hSpkiNW, frameBytesReadable_weaken_R hfbSpki fun mr hmr => by
          subst hmr; exact ⟨Eq (cTbs7.At pTbs) ⋆ OutPad ⋆ Rest, by fperm hR2⟩, ?_⟩
        rw [hSp]; exact fun _ hm3 => ⟨rfl, hm3⟩
      · rintro ⟨rc, ⟨⟩⟩ m3 ⟨hr, hm3Eq⟩; subst hr
        refine wpRoInd_jnz_ne0_1 ?_
        have hdom23 : ∀ a, a ∈ m2 ↔ a ∈ m3 :=
          sep_eq_same_dom (same_dom_sep_2 (fun _ _ => cbs_At_same_dom)
            (same_dom_sep_2 (fun _ _ => cell8_region_same_dom)
              (fun _ _ => bytes_region_same_dom hPk65L)))
            (by fperm hm2Eq) (by fperm hm3Eq)
        have hNull3 := nullReserved_of_same_dom hdom23 hNull2
        have hDisj3 : m3.inter ro.mem = ∅ := mem_inter_ro_of_same_dom hdom23 hDisj2
        have hm3Out : (Eq (cTbs7.At pTbs) ⋆ Eq (out2.At outPtr) ⋆
            Eq (cSpki.At pSpki) ⋆ Rest ⋆ R) m3 := by
          have h1 := sep_subst_eq_l (by fperm hm3Eq) hR2
          have h2 := parsed_repack_spki_out (rec := out0) (p := outPtr) (keyTypeCode kt) pk65
            hPk65L (by dsimp only [OutPad] at h1; fperm h1)
          fperm h2
        have hfbTbs73 := frameBytesReadable_ro_inter hfbTbs7 (mem_inter_ro_of_same_dom hdom23)
        have hTbs7Len : tbs7.length = cTbs7.len.toNat := mkCbs_len (by omega)
        have hTbs7Ne : tbs7 ≠ [] → cTbs7.data ≠ 0#64 := fun _ =>
          ptr_add_ne_zero hc0 hCertNW (off := tbsEnd - tbs7.length) (by omega)
        have hTbs7NW := ptr_add_no_wrap hCertNW (off := tbsEnd - tbs7.length) (sub := tbs7.length)
          (by omega)
        have hOut0Ne : outPtr ≠ 0#64 := by simpa using hOutOffNe 0 (by decide)
        have hExtCond : ¬(pTbs = 0#64 ∨ outPtr = 0#64) :=
          fun h => h.elim hpTbsNe hOut0Ne
        have hVerEq : out2.version = out0.version := rfl
        have hExtPre : ∀ Q' X',
            (match parseV3TailWebPki tbs7 out2.version.toNat with
             | none => ∀ m4, (Eq (cTbs7.At pTbs) ⋆ region outPtr 200 ⋆
                 (Eq (cSpki.At pSpki) ⋆ Rest ⋆ R)) m4 → Q' (0#32, ()) m4
             | some exts => ∀ m4, (∃ out', ParsedExtsUpdated out2 out' exts ∧
                 (Eq (cTbs7.At pTbs) ⋆ Eq (out'.At outPtr) ⋆
                   (Eq (cSpki.At pSpki) ⋆ Rest ⋆ R)) m4) → Q' (1#32, ()) m4) →
            asymParseV3ExtensionsSpec ro (pTbs, outPtr, ()) m3 Q' X' := by
          intro Q' X' hPost; dsimp only [asymParseV3ExtensionsSpec]; rw [ite_eq_right hExtCond]
          exact ⟨hNull3, hDisj3, hOutOffNe, cTbs7, out2, tbs7, Eq (cSpki.At pSpki) ⋆ Rest ⋆ R,
            hTbs7Len, hTbs7Ne, hTbs7NW, hEz.1, hEz.2.1, hEz.2.2.1, hEz.2.2.2.1,
            hEz.2.2.2.2.1, hEz.2.2.2.2.2.1, hEz.2.2.2.2.2.2, by fperm hm3Out,
            frameBytesReadable_weaken_R hfbTbs73 fun _ hmr =>
              ⟨Eq (cSpki.At pSpki) ⋆ Rest, by fperm hmr⟩, by
            cases h : parseV3TailWebPki tbs7 out2.version.toNat
            · rw [h] at hPost; exact hPost
            · rw [h] at hPost
              rintro m4 ⟨out', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
                h16, h17, h18, h19, h20, h21, h22, hm4⟩
              exact hPost m4 ⟨out', ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
                h15, h16, h17, h18, h19, h20, h21, h22⟩, hm4⟩⟩
        cases hV3 : parseV3TailWebPki tbs7 out0.version.toNat with
        | none =>
          refine wpRoInd_call_has hExt (fun r m4 => r.1 = 0#32 ∧
              (Eq (cTbs7.At pTbs) ⋆ region outPtr 200 ⋆ Eq (cSpki.At pSpki) ⋆ Rest ⋆ R) m4)
            (hExtPre _ _ (by rw [hVerEq, hV3]; exact fun _ hm4 => ⟨rfl, by fperm hm4⟩))
            fun ⟨rc, ⟨⟩⟩ m4 ⟨hr, hm4⟩ => by
              subst hr
              refine wpRoInd_jnz_ne0_0 (hFail1 m4 ?_ (by simp [pcSpkiExtStep, hD1', hSp, hV3]))
              have r1 := cbs_At_to_region (p := pTbs) (by fperm hm4)
              have r2 := cbs_At_to_region (p := pSpki) (by fperm r1); fperm r2
        | some exts =>
          refine wpRoInd_call_has hExt (fun r m4 => r.1 = 1#32 ∧ ∃ out' : BSSL_X509_PARSED,
              ParsedExtsUpdated out2 out' exts ∧
              (Eq (cTbs7.At pTbs) ⋆ Eq (out'.At outPtr) ⋆ Eq (cSpki.At pSpki) ⋆ Rest ⋆ R) m4)
            (hExtPre _ _ (by
              rw [hVerEq, hV3]; rintro m4 ⟨out', hF, hm4⟩
              exact ⟨rfl, out', hF, by fperm hm4⟩))
            fun ⟨rc, ⟨⟩⟩ m4 ⟨hr, out', hFlds, hm4⟩ => by
              subst hr; refine wpRoInd_jnz_ne0_1 ?_
              have hm4U :
                  ((region pTbs 16 ⋆ Eq (out'.At outPtr) ⋆ Rest ⋆ R) ⋆ region pSpki 16) m4 := by
                have r1 := cbs_At_to_region (p := pTbs) (by fperm hm4)
                have r2 := cbs_At_to_region (p := pSpki) (by fperm r1); fperm r2
              refine hdSpki (1#32, ()) m4 _ hm4U fun m' hm' => ?_
              refine hOk kt pk exts out' m' (by simp [pcSpkiExtStep, hD1', hSp, hV3])
                ⟨pkArr, ?_, hFlds⟩ hm'
              rw [show pkArr.toList.map UInt8.ofBitVec = pk65 from u8_map_of_to pk65]
              exact List.take_left

/-! ## 3. Stage 5: Validity + Subject -/

private theorem wpRoInd_call_check_der_name_jnz {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {namePtr : BitVec 64}
    {cbs : CBS} {bs : List UInt8} {R : Mem 64 → Prop} {t e : Expr Val Cont rs}
    (hName : Γ.Has "asym_check_der_name" (asymCheckDerNameSpec ro))
    (hpNe : namePtr ≠ 0#64) (hNull : webPkiNullReserved ro m)
    (hbsLen : bs.length = cbs.len.toNat)
    (hNe : bs ≠ [] → cbs.data ≠ 0#64) (hNW : cbs.data.toNat + bs.length < 2 ^ 64)
    (hm : (Eq (cbs.At namePtr) ⋆ R) m) (hbr : BytesReadable ro m cbs.data bs)
    (hkOk : (parseDerNameRdns bs).isSome = true → wpRoInd ro Γ Ψ Q X t m)
    (hkBad : (parseDerNameRdns bs).isSome = false → wpRoInd ro Γ Ψ Q X e m) :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64]) (bs := [i32]) "asym_check_der_name" (Arg.var namePtr, ()) fun r =>
       eCmp32 .ne (Arg.var r.fst) (Arg.imm 0#32) fun ok => .jnz (Arg.var ok.fst) t e) m := by
  refine wpRoInd_call_has hName (fun r mv => mv = m ∧
      r.1 = if (parseDerNameRdns bs).isSome then 1#32 else 0#32) ?_
    fun ⟨rc, ⟨⟩⟩ mv ⟨hmv, hrc⟩ => by
      subst mv; subst hrc
      cases hOk : (parseDerNameRdns bs).isSome
      · exact wpRoInd_jnz_ne0_0 (hkBad hOk)
      · exact wpRoInd_jnz_ne0_1 (hkOk hOk)
  dsimp only [asymCheckDerNameSpec, vals, Arg.val]; rw [ite_eq_right hpNe]; refine ⟨cbs, R, hm, ?_⟩
  by_cases hl0 : cbs.len = 0#64
  · rw [ite_eq_left hl0]
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by rw [hbsLen, hl0]; rfl)
    subst hnil; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hl0, ite_eq_right (hNe fun h0 => hl0 (BitVec.eq_of_toNat_eq
      (by rw [← hbsLen, h0]; rfl)))]
    exact ⟨hNull, bs, hbsLen, hNW, hbr, rfl, rfl⟩

private theorem wpRoInd_call_check_der_time_out {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {valPtr outPtr : BitVec 64} {off : Nat} {valCbs : CBS} {valBs : List UInt8}
    {out : BSSL_X509_PARSED} {Rest R : Mem 64 → Prop} {t e : Expr Val Cont rs}
    (hTime : Γ.Has "asym_check_der_time" (asymCheckDerTimeSpec ro))
    (hvNe : valPtr ≠ 0#64) (hoNe : outPtr + BitVec.ofNat 64 off ≠ 0#64)
    (hle : off + 14 ≤ 200) (hNull : webPkiNullReserved ro m)
    (hvLen : valBs.length = valCbs.len.toNat) (hvDataNe : valBs ≠ [] → valCbs.data ≠ 0#64)
    (hm : (Eq (valCbs.At valPtr) ⋆ Eq (out.At outPtr) ⋆ Rest ⋆ R) m)
    (hfb : WebPkiFrameBytesReadable ro m R valCbs.data valBs)
    (hkNone : ∀ m', parseDerTime14WebPki valBs = none →
      (region valPtr 16 ⋆ region outPtr 200 ⋆ Rest ⋆ R) m' → wpRoInd ro Γ Ψ Q X e m')
    (hkSome : ∀ (t14 rem : List UInt8) (m' : Mem 64),
      parseDerTime14WebPki valBs = some (t14, rem) → t14.length = 14 →
      rem.length ≤ valBs.length → rem = valBs.drop (valBs.length - rem.length) →
      (Eq (({ data := valCbs.data + BitVec.ofNat 64 (valBs.length - rem.length),
              len := BitVec.ofNat 64 rem.length } : CBS).At valPtr) ⋆
       Eq ((out.toBytes.take off ++ t14 ++ out.toBytes.drop (off + 14)).At outPtr) ⋆
       Rest ⋆ R) m' →
      (∀ a, a ∈ m ↔ a ∈ m') → wpRoInd ro Γ Ψ Q X t m') :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i64]) (bs := [i32]) "asym_check_der_time"
        (Arg.var valPtr, Arg.var (outPtr + BitVec.ofNat 64 off), ()) fun r =>
       eCmp32 .ne (Arg.var r.fst) (Arg.imm 0#32) fun ok => .jnz (Arg.var ok.fst) t e) m := by
  let OutPad : Mem 64 → Prop :=
    byteArr outPtr (out.toBytes.take off) ⋆
    byteArr (outPtr + BitVec.ofNat 64 (off + 14)) (out.toBytes.drop (off + 14))
  have hmCarve : (Eq (valCbs.At valPtr) ⋆ region (outPtr + BitVec.ofNat 64 off) 14 ⋆
      (OutPad ⋆ Rest ⋆ R)) m := by
    have hc := parsed_carve_region (off := off) (len := 14) hle (by fperm hm :
      (Eq (out.At outPtr) ⋆ (Eq (valCbs.At valPtr) ⋆ Rest ⋆ R)) m)
    dsimp only [OutPad]; fperm hc
  obtain ⟨mR, hmSplit, hR⟩ := sep_exists_split (by fperm hmCarve :
    ((OutPad ⋆ Rest ⋆ R) ⋆ (Eq (valCbs.At valPtr) ⋆ region (outPtr + BitVec.ofNat 64 off) 14)) m)
  have hmEq : (Eq (valCbs.At valPtr) ⋆ region (outPtr + BitVec.ofNat 64 off) 14 ⋆ Eq mR) m := by
    fperm hmSplit
  have hCond : ¬(valPtr = 0#64 ∨ outPtr + BitVec.ofNat 64 off = 0#64) := by
    intro h; rcases h with h | h; exact hvNe h; exact hoNe h
  by_cases hl0 : valCbs.len = 0#64
  · have hnil : valBs = [] := List.eq_nil_of_length_eq_zero (by rw [hvLen, hl0]; rfl)
    refine wpRoInd_call_has hTime (fun r mv => r.1 = 0#32 ∧ mv = m) ?_ ?_
    · dsimp only [asymCheckDerTimeSpec, vals, Arg.val]; rw [ite_eq_right hCond]
      refine ⟨valCbs, Eq (out.At outPtr) ⋆ Rest ⋆ R, by fperm hm, ?_⟩
      rw [ite_eq_left hl0]; exact ⟨rfl, rfl⟩
    · rintro ⟨rc, ⟨⟩⟩ mv ⟨hr, hmv⟩; subst hr; subst mv
      refine wpRoInd_jnz_ne0_0 (hkNone m (by rw [hnil]; rfl) ?_)
      have r1 := cbs_At_to_region (p := valPtr) (by fperm hm)
      have r2 := parsed_At_to_region (p := outPtr) (by fperm r1); fperm r2
  have hneBs : valBs ≠ [] := fun h0 => hl0 (BitVec.eq_of_toNat_eq (by rw [← hvLen, h0]; rfl))
  have hTimePre : ∀ Q' X',
      (match parseDerTime14WebPki valBs with
       | none => ∀ m', (region valPtr 16 ⋆ region (outPtr + BitVec.ofNat 64 off) 14 ⋆ Eq mR) m' →
           Q' (0#32, ()) m'
       | some (t14, rem) => ∀ m',
           (Eq ((mkCbs valCbs.data (valBs.length - rem.length) rem.length).At valPtr) ⋆
            Eq (t14.At (outPtr + BitVec.ofNat 64 off)) ⋆ Eq mR) m' → Q' (1#32, ()) m') →
      asymCheckDerTimeSpec ro (valPtr, outPtr + BitVec.ofNat 64 off, ()) m Q' X' := by
    intro Q' X' hPost; dsimp only [asymCheckDerTimeSpec]; rw [ite_eq_right hCond]
    refine ⟨valCbs, Eq (out.At outPtr) ⋆ Rest ⋆ R, by fperm hm, ?_⟩; rw [ite_eq_right hl0]
    exact ⟨hNull, hvDataNe hneBs, valBs, Eq mR, hvLen, hmEq,
      frameBytesReadable_weaken_R hfb fun mr hmr => by
        subst hmr; exact ⟨OutPad ⋆ Rest, by fperm hR⟩, hPost⟩
  cases hT : parseDerTime14WebPki valBs with
  | none =>
    refine wpRoInd_call_has hTime (fun r m' => r.1 = 0#32 ∧
        (region valPtr 16 ⋆ region (outPtr + BitVec.ofNat 64 off) 14 ⋆ Eq mR) m')
      (hTimePre _ _ (by rw [hT]; exact fun _ hm' => ⟨rfl, hm'⟩))
      fun ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'Eq⟩ => by
        subst hr; have h1 := sep_subst_eq_l (by fperm hm'Eq) hR
        have h2 := parsed_repack_region (rec := out) (p := outPtr) (off := off) (len := 14) hle
          (by dsimp only [OutPad] at h1; fperm h1)
        exact wpRoInd_jnz_ne0_0 (hkNone m' hT (by fperm h2))
  | some p =>
    rcases p with ⟨t14, rem⟩; obtain ⟨ht14L, hRemLe, hRemDrop⟩ := parseDerTime14WebPki_props hT
    let val' := mkCbs valCbs.data (valBs.length - rem.length) rem.length
    refine wpRoInd_call_has hTime (fun r m' => r.1 = 1#32 ∧
        (Eq (val'.At valPtr) ⋆ Eq (t14.At (outPtr + BitVec.ofNat 64 off)) ⋆ Eq mR) m')
      (hTimePre _ _ (by rw [hT]; exact fun _ hm' => ⟨rfl, hm'⟩))
      fun ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'Eq⟩ => by
        subst hr
        have hdom : ∀ a, a ∈ m ↔ a ∈ m' :=
          sep_eq_same_dom (same_dom_sep_2 (fun _ _ => cbs_At_same_dom)
            (fun _ _ => bytes_region_same_dom ht14L)) hmEq hm'Eq
        have h1 := sep_subst_eq_l (by fperm hm'Eq) hR
        have h2 := parsed_repack_bytes (rec := out) (p := outPtr) (off := off) (len := 14)
          hle ht14L (by dsimp only [OutPad] at h1; fperm h1)
        exact wpRoInd_jnz_ne0_1 (hkSome t14 rem m' hT ht14L hRemLe hRemDrop (by fperm h2) hdom)

private theorem wpRoInd_parse_cert_val_subj {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {pTbs outPtr certPtr : BitVec 64} {tbsEnd certLen : Nat} {tbs4 : List UInt8}
    {out0 : BSSL_X509_PARSED} {Rest R : Mem 64 → Prop} {m : Mem 64} {dDone : Cont [i32]}
    {next : Cont [i32] → Expr Val Cont rs}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hName : Γ.Has "asym_check_der_name" (asymCheckDerNameSpec ro))
    (hTime : Γ.Has "asym_check_der_time" (asymCheckDerTimeSpec ro))
    (hLe : Γ.Has "asym_time14_le" (asymTime14LeSpec ro))
    (hpTbsNe : pTbs ≠ 0#64) (hc0 : certPtr ≠ 0#64)
    (hOutOffNe : ∀ off, off < 200 → outPtr + BitVec.ofNat 64 off ≠ 0#64)
    (hNull : webPkiNullReserved ro m) (hDisj : m.inter ro.mem = ∅)
    (hCertNW : certPtr.toNat + certLen < 2 ^ 64)
    (hEndLe : tbsEnd ≤ certLen) (hTbsLe : tbs4.length ≤ tbsEnd)
    (hm : (Eq ((mkCbs certPtr (tbsEnd - tbs4.length) tbs4.length).At pTbs) ⋆
           Eq (out0.At outPtr) ⋆ Rest ⋆ R) m)
    (hfb : WebPkiFrameBytesReadable ro m R
      (certPtr + BitVec.ofNat 64 (tbsEnd - tbs4.length)) tbs4)
    (hFail : ∀ m', (region pTbs 16 ⋆ region outPtr 200 ⋆ Rest ⋆ R) m' →
      pcValSubjStep tbs4 out0.version.toNat = none → dDone (0#32, ()) m')
    (hNext : ∀ {Q' : Post rs} {X' : XPost} {Extra : Mem 64 → Prop} {dVal : Cont [i32]}
      (nb14 na14 subjBs tbs6 : List UInt8) (subjOff : Nat)
      (hnbL : nb14.length = 14) (hnaL : na14.length = 14) (m' : Mem 64),
      (∀ mF, (region pTbs 16 ⋆ region outPtr 200 ⋆ (Extra ⋆ Rest) ⋆ R) mF →
        pcSpkiExtStep tbs6 out0.version.toNat = none → dVal (0#32, ()) mF) →
      (∀ (out' : BSSL_X509_PARSED) (mF : Mem 64),
        (region pTbs 16 ⋆ Eq (out'.At outPtr) ⋆ (Extra ⋆ Rest) ⋆ R) mF →
        (∀ mOut, (region pTbs 16 ⋆ Eq (out'.At outPtr) ⋆ Rest ⋆ R) mOut →
          dDone (1#32, ()) mOut) → dVal (1#32, ()) mF) →
      subjOff + subjBs.length ≤ tbsEnd → tbsEnd - tbs4.length ≤ subjOff →
      tbs6.length ≤ tbs4.length →
      subjBs = (tbs4.drop (subjOff - (tbsEnd - tbs4.length))).take subjBs.length →
      pcValSubjStep tbs4 out0.version.toNat =
        (pcSpkiExtStep tbs6 out0.version.toNat).map (fun (kt, pk, exts) =>
          (nb14, na14, subjBs, kt, pk, exts)) →
      webPkiNullReserved ro m' → m'.inter ro.mem = ∅ →
      let outSubj := ((out0.set_not_before ⟨nb14.map UInt8.toBitVec, by simp [hnbL]⟩).set_not_after
        ⟨na14.map UInt8.toBitVec, by simp [hnaL]⟩).set_subject
        { data := certPtr + BitVec.ofNat 64 subjOff, len := BitVec.ofNat 64 subjBs.length }
      (Eq ((mkCbs certPtr (tbsEnd - tbs6.length) tbs6.length).At pTbs) ⋆
       Eq (outSubj.At outPtr) ⋆ (Extra ⋆ Rest) ⋆ R) m' →
      WebPkiFrameBytesReadable ro m' R
        (certPtr + BitVec.ofNat 64 (tbsEnd - tbs6.length)) tbs6 →
      wpRoInd ro Γ Ψ Q' X' (next dVal) m') :
    wpRoInd ro Γ Ψ Q X
      (.stackalloc 16 8 (ts := [i32]) (fun pVal dVal =>
        eZeroCbs pVal
          (eDerJnz pTbs 48#32 pVal
            (eIdx0 outPtr 104#64 fun nbP =>
             .call (as := [i64, i64]) (bs := [i32]) "asym_check_der_time"
               (Arg.var pVal, Arg.var nbP.fst, ()) fun r2 =>
             eCmp32 .ne (Arg.var r2.fst) (Arg.imm 0#32) fun ok2 =>
             .jnz (Arg.var ok2.fst)
               (eIdx0 outPtr 118#64 fun naP =>
                .call (as := [i64, i64]) (bs := [i32]) "asym_check_der_time"
                  (Arg.var pVal, Arg.var naP.fst, ()) fun r3 =>
                eCmp32 .ne (Arg.var r3.fst) (Arg.imm 0#32) fun ok3 =>
                .jnz (Arg.var ok3.fst)
                  (eLoadOff pVal 8#64 fun vl =>
                   eCmp64 .ne (Arg.var vl) (Arg.imm 0#64) fun vn0 =>
                   .jnz (Arg.var vn0.fst) (.jump dVal (Arg.imm 0#32, ()))
                     (eIdx0 outPtr 104#64 fun nbP2 =>
                      eIdx0 outPtr 118#64 fun naP2 =>
                      .call (as := [i64, i64]) (bs := [i32]) "asym_time14_le"
                        (Arg.var nbP2.fst, Arg.var naP2.fst, ()) fun r4 =>
                      eCmp32 .ne (Arg.var r4.fst) (Arg.imm 0#32) fun ok4 =>
                      .jnz (Arg.var ok4.fst)
                        (eTrunc8 48#32 fun tg2 =>
                         eAdd64 (Arg.var outPtr) (Arg.imm 48#64) fun subP =>
                         .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
                           (Arg.var pTbs, Arg.var tg2.fst, Arg.var subP.fst, ()) fun r5 =>
                         eCmp32 .ne (Arg.var r5.fst) (Arg.imm 0#32) fun ok5 =>
                         .jnz (Arg.var ok5.fst)
                           (eAdd64 (Arg.var outPtr) (Arg.imm 48#64) fun subP2 =>
                            .call (as := [i64]) (bs := [i32]) "asym_check_der_name"
                              (Arg.var subP2.fst, ()) fun r6 =>
                            eCmp32 .ne (Arg.var r6.fst) (Arg.imm 0#32) fun ok6 =>
                            .jnz (Arg.var ok6.fst) (next dVal) (.jump dVal (Arg.imm 0#32, ())))
                           (.jump dVal (Arg.imm 0#32, ())))
                        (.jump dVal (Arg.imm 0#32, ()))))
                  (.jump dVal (Arg.imm 0#32, ())))
               (.jump dVal (Arg.imm 0#32, ())))
            (.jump dVal (Arg.imm 0#32, ()))))
        fun r => .jump dDone (Arg.var r.fst, ())) m := by
  refine wpRoInd_sa_cbs_zero (H := Eq m) rfl fun pVal m1 hm1 hDisj1 hNull1 dVal hdVal => ?_
  obtain ⟨hNull1', hpValNe⟩ := hNull1 hNull
  have hm1S := sep_subst_eq_l (by fperm hm1) hm
  have hFail1 : ∀ mF, (region pVal 16 ⋆ region pTbs 16 ⋆ region outPtr 200 ⋆ Rest ⋆ R) mF →
      pcValSubjStep tbs4 out0.version.toNat = none → dVal (0#32, ()) mF := fun mF hmF hN =>
    hdVal (0#32, ()) mF (region pTbs 16 ⋆ region outPtr 200 ⋆ Rest ⋆ R) (by fperm hmF)
      fun m' hm' => hFail m' hm' hN
  refine wpRoInd_call_der24_sub_jnz hDer hpTbsNe hpValNe hc0 hNull1' (hDisj1 hDisj) hCertNW
    hEndLe hTbsLe (Rest := Eq (out0.At outPtr) ⋆ Rest) (by fperm hm1S)
    (frameBytesReadable_ro_inter hfb hDisj1) ?_ ?_
  · intro hN; have h30 : derGetTlv24 tbs4 0x30 = none := hN
    exact hFail1 m1
      (by have r := reg_1cbs_p (p1 := pTbs) (outPtr := outPtr) (by fperm hm1S); fperm r)
      (by simp [pcValSubjStep, h30])
  · intro valBs tbs5 m2 hD1 hsum1 _ _ _ htbs5D hm2 _ hNull2 hDisj2 hfbTbs5 hfbVal
    let valOff := tbsEnd - tbs5.length - valBs.length
    let cTbs5 := mkCbs certPtr (tbsEnd - tbs5.length) tbs5.length
    let cVal := mkCbs certPtr valOff valBs.length
    have hD1' : derGetTlv24 tbs4 0x30 = some (valBs, tbs5) := hD1
    have hValLen : valBs.length = cVal.len.toNat := mkCbs_len (by omega)
    have hValNe : valBs ≠ [] → cVal.data ≠ 0#64 := fun _ =>
      ptr_add_ne_zero hc0 hCertNW (off := valOff) (by omega)
    have hz64 : BitVec.signExtend 64 0#32 = 0#64 := Base.bv64_signExtend_zero
    change wpRoInd ro Γ Ψ _ _ (.call (as := [i64, i64]) (bs := [i32]) "asym_check_der_time"
      (Arg.var pVal, Arg.var (outPtr + 104#64 + BitVec.signExtend 64 0#32), ()) _) m2
    rw [hz64, BitVec.add_zero]
    refine wpRoInd_call_check_der_time_out (off := 104) hTime hpValNe (hOutOffNe 104 (by decide))
      (by decide) hNull2 hValLen hValNe (by fperm hm2) hfbVal ?_ ?_
    · intro m' hTN hm'
      exact hFail1 m' (by have r := cbs_At_to_region (p := pTbs) (by fperm hm'); fperm r)
        (by simp [pcValSubjStep, hD1', hTN])
    · intro nb14 val1 m3 hT1 hnbL hval1Le hval1Drop hm3 hdom23
      let nbArr : C0Arr (BitVec 8) 14 := ⟨nb14.map UInt8.toBitVec, by simp [hnbL]⟩
      let outNb : BSSL_X509_PARSED := out0.set_not_before nbArr
      have hOutNbEq : out0.toBytes.take 104 ++ nb14 ++ out0.toBytes.drop 118 = outNb.toBytes := by
        rw [← out0.set_not_before_toBytes, c0ArrToBytes_u8_eq_map, u8_map_of_to]
      rw [hOutNbEq] at hm3
      have hNull3 := nullReserved_of_same_dom hdom23 hNull2
      have hDisj3 : m3.inter ro.mem = ∅ := mem_inter_ro_of_same_dom hdom23 hDisj2
      let cVal1 := mkCbs cVal.data (valBs.length - val1.length) val1.length
      have hVal1Len : val1.length = cVal1.len.toNat := mkCbs_len (by omega)
      have hVal1Ne : val1 ≠ [] → cVal1.data ≠ 0#64 := fun _ => by
        dsimp only [cVal1, cVal]; rw [ptr_add_ofNat_assoc]
        exact ptr_add_ne_zero hc0 hCertNW (by omega)
      have hfbVal1 : WebPkiFrameBytesReadable ro m3 R cVal1.data val1 := by
        have hs := frameBytesReadable_slice
          (frameBytesReadable_ro_inter hfbVal (mem_inter_ro_of_same_dom hdom23))
          (off := valBs.length - val1.length) (len := val1.length) (by omega) (by omega)
        rwa [List.take_of_length_le (by rw [List.length_drop]; omega), ← hval1Drop] at hs
      change wpRoInd ro Γ Ψ _ _ (.call (as := [i64, i64]) (bs := [i32]) "asym_check_der_time"
        (Arg.var pVal, Arg.var (outPtr + 118#64 + BitVec.signExtend 64 0#32), ()) _) m3
      rw [hz64, BitVec.add_zero]
      refine wpRoInd_call_check_der_time_out (off := 118) hTime hpValNe (hOutOffNe 118 (by decide))
        (by decide) hNull3 hVal1Len hVal1Ne (by fperm hm3) hfbVal1 ?_ ?_
      · intro m' hTN hm'
        exact hFail1 m' (by have r := cbs_At_to_region (p := pTbs) (by fperm hm'); fperm r)
          (by simp [pcValSubjStep, hD1', hT1, hTN])
      · intro na14 val2 m4 hT2 hnaL hval2Le _ hm4 hdom34
        let naArr : C0Arr (BitVec 8) 14 := ⟨na14.map UInt8.toBitVec, by simp [hnaL]⟩
        let outNa : BSSL_X509_PARSED := outNb.set_not_after naArr
        have hOutNaEq : outNb.toBytes.take 118 ++ na14 ++ outNb.toBytes.drop 132 =
            outNa.toBytes := by
          rw [← outNb.set_not_after_toBytes, c0ArrToBytes_u8_eq_map, u8_map_of_to]
        rw [hOutNaEq] at hm4
        have hNull4 := nullReserved_of_same_dom hdom34 hNull3
        have hDisj4 : m4.inter ro.mem = ∅ := mem_inter_ro_of_same_dom hdom34 hDisj3
        let cVal2 := mkCbs cVal1.data (val1.length - val2.length) val2.length
        have hm4Reg : (region pVal 16 ⋆ region pTbs 16 ⋆ region outPtr 200 ⋆ Rest ⋆ R) m4 := by
          have r := reg_2cbs_p (p1 := pVal) (p2 := pTbs) (outPtr := outPtr) (by fperm hm4); fperm r
        refine ⟨cVal2.len, load_cbs_len_ro (p := pVal) (by fperm hm4), ?_⟩
        cases val2 with
        | cons bR rR =>
          have hNe0 : (cVal2.len != 0#64) = true := bv64_bne0_cons (by omega)
          exact ⟨fun _ => hFail1 m4 hm4Reg (by simp [pcValSubjStep, hD1', hT1, hT2]),
            fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
        | nil =>
          have hEq0 : (cVal2.len != 0#64) = false := by simp [cVal2]
          refine ⟨fun ht => absurd (hEq0.symm.trans ht) (by decide), fun _ => ?_⟩
          change wpRoInd ro Γ Ψ _ _ (.call (as := [i64, i64]) (bs := [i32]) "asym_time14_le"
            (Arg.var (outPtr + 104#64 + BitVec.signExtend 64 0#32),
             Arg.var (outPtr + 118#64 + BitVec.signExtend 64 0#32), ()) _) m4
          rw [hz64, BitVec.add_zero, BitVec.add_zero]
          have hNbBr : BytesReadable ro m4 (outPtr + 104#64) nb14 := Or.inl (by
            have hs := ram_slice (p := outPtr) (bs := outNa.toBytes) ⟨_, by fperm hm4⟩
              (off := 104) (len := 14) (by rw [outNa.toBytes_length]; decide)
              (by rw [outNa.toBytes_length]; decide)
            rwa [outNa.slice_not_before, c0ArrToBytes_u8_eq_map,
              show outNa.not_before.toList.map UInt8.ofBitVec = nb14 from u8_map_of_to nb14] at hs)
          have hNaBr : BytesReadable ro m4 (outPtr + 118#64) na14 := Or.inl (by
            have hs := ram_slice (p := outPtr) (bs := outNa.toBytes) ⟨_, by fperm hm4⟩
              (off := 118) (len := 14) (by rw [outNa.toBytes_length]; decide)
              (by rw [outNa.toBytes_length]; decide)
            rwa [outNa.slice_not_after, c0ArrToBytes_u8_eq_map,
              show outNa.not_after.toList.map UInt8.ofBitVec = na14 from u8_map_of_to na14] at hs)
          refine wpRoInd_call_has hLe (fun r mv => mv = m4 ∧
              r.1 = if time14Le nb14 na14 then 1#32 else 0#32)
            ⟨nb14, na14, hnbL, hnaL, hNbBr, hNaBr, rfl, rfl⟩
            fun ⟨rc, ⟨⟩⟩ mv ⟨hmv, hrc⟩ => by
              subst mv; subst hrc
              cases hLeB : time14Le nb14 na14 with
              | false =>
                exact wpRoInd_jnz_ne0_0 (hFail1 m4 hm4Reg
                  (by simp [pcValSubjStep, hD1', hT1, hT2, hLeB]))
              | true =>
                refine wpRoInd_jnz_ne0_1 ?_
                let SubPad : Mem 64 → Prop :=
                  byteArr outPtr (outNa.toBytes.take 48) ⋆
                  byteArr (outPtr + 64#64) (outNa.toBytes.drop 64)
                have hm4Carve : (Eq (cTbs5.At pTbs) ⋆ region (outPtr + 48#64) 16 ⋆
                    (SubPad ⋆ Eq (cVal2.At pVal) ⋆ Rest) ⋆ R) m4 := by
                  have hc := parsed_carve_region (off := 48) (len := 16) (by decide)
                    (by fperm hm4 : (Eq (outNa.At outPtr) ⋆
                      (Eq (cTbs5.At pTbs) ⋆ Eq (cVal2.At pVal) ⋆ Rest ⋆ R)) m4)
                  dsimp only [SubPad]; fperm hc
                have hfbTbs54 := frameBytesReadable_ro_inter hfbTbs5
                  (fun h => mem_inter_ro_of_same_dom hdom34 (mem_inter_ro_of_same_dom hdom23 h))
                refine wpRoInd_call_der24_sub_jnz hDer hpTbsNe (hOutOffNe 48 (by decide)) hc0
                  hNull4 hDisj4 hCertNW hEndLe (by omega) hm4Carve hfbTbs54 ?_ ?_
                · intro hN; have h30 : derGetTlv24 tbs5 0x30 = none := hN
                  exact hFail1 m4 hm4Reg (by simp [pcValSubjStep, hD1', hT1, hT2, hLeB, h30])
                · intro subjBs tbs6 m5 hD2 hsum2 _ hSubGe hsubjS _ hm5 _ hNull5 hDisj5
                    hfbTbs6 hfbSubj
                  let subjOff := tbsEnd - tbs6.length - subjBs.length
                  let cTbs6 := mkCbs certPtr (tbsEnd - tbs6.length) tbs6.length
                  let cSubj := mkCbs certPtr subjOff subjBs.length
                  let outSubj : BSSL_X509_PARSED := outNa.set_subject cSubj
                  have hm5' : (Eq (cTbs6.At pTbs) ⋆ Eq (outSubj.At outPtr) ⋆
                      (region pVal 16 ⋆ Rest) ⋆ R) m5 := by
                    have hRep := parsed_repack_bytes (rec := outNa) (p := outPtr) (off := 48)
                      (len := 16) (mid := cSubj.toBytes) (by decide)
                      (by simp [CBS.toBytes, Int.toBytes_length])
                      (by dsimp only [SubPad] at hm5; fperm hm5)
                    rw [outNa.set_subject_toBytes] at hRep
                    have r1 := cbs_At_to_region (p := pVal) (by fperm hRep); fperm r1
                  have hD2' : derGetTlv24 tbs5 0x30 = some (subjBs, tbs6) := hD2
                  obtain ⟨Rs, hRs⟩ : ∃ Rs, (Eq (cSubj.At (outPtr + 48#64)) ⋆ Rs) m5 := by
                    have hs := ram_slice (p := outPtr) (bs := outSubj.toBytes) ⟨_, by fperm hm5'⟩
                      (off := 48) (len := 16) (by rw [outSubj.toBytes_length]; decide)
                      (by rw [outSubj.toBytes_length]; decide)
                    rw [outSubj.slice_subject] at hs; exact hs
                  have hSubjLen : subjBs.length = cSubj.len.toNat := mkCbs_len (by omega)
                  refine wpRoInd_call_check_der_name_jnz hName (hOutOffNe 48 (by decide)) hNull5
                    hSubjLen (fun _ => ptr_add_ne_zero hc0 hCertNW (by omega))
                    (ptr_add_no_wrap hCertNW (off := subjOff) (sub := subjBs.length) (by omega))
                    hRs (bytesReadable_of_frame (by fperm hm5' : (_ ⋆ R) m5) hfbSubj) ?_ ?_
                  · intro hNameOk
                    have hNameNotNone : (parseDerNameRdns subjBs).isNone = false := by
                      cases h : parseDerNameRdns subjBs <;> simp [h] at hNameOk ⊢
                    have hStepEq : pcValSubjStep tbs4 out0.version.toNat =
                        (pcSpkiExtStep tbs6 out0.version.toNat).map (fun (kt, pk, exts) =>
                          (nb14, na14, subjBs, kt, pk, exts)) := by
                      unfold pcValSubjStep
                      simp only [hD1', hT1, hT2, hLeB, Bool.not_true, Bool.false_eq_true,
                        ↓reduceIte, hD2', hNameNotNone]
                    have hSubjDrop := slice_of_suffix htbs5D hsubjS
                      (d := subjOff - (tbsEnd - tbs4.length)) (by dsimp only [subjOff]; omega)
                    exact hNext (Extra := region pVal 16) (dVal := dVal) nb14 na14 subjBs tbs6
                      subjOff hnbL hnaL m5
                      (fun mF hmF hSpN => hFail1 mF (by fperm hmF) (by rw [hStepEq, hSpN]; rfl))
                      (fun out' mF hmF hOkD => hdVal (1#32, ()) mF
                        (region pTbs 16 ⋆ Eq (out'.At outPtr) ⋆ Rest ⋆ R) (by fperm hmF) hOkD)
                      (by omega) (by omega) (by omega) hSubjDrop hStepEq
                      hNull5 hDisj5 hm5' hfbTbs6
                  · intro hNameBad
                    have hNameIsNone : (parseDerNameRdns subjBs).isNone = true := by
                      cases h : parseDerNameRdns subjBs <;> simp [h] at hNameBad ⊢
                    exact hFail1 m5 (by
                      have r := reg_1cbs_p (p1 := pTbs) (outPtr := outPtr) (by fperm hm5'); fperm r)
                      (by simp [pcValSubjStep, hD1', hT1, hT2, hLeB, hD2', hNameIsNone])

/-! ## 4. Stage 4: `out->version` + Serial (`0x02`) + Inner Alg + Issuer (`0x30`) -/

private theorem wpRoInd_parse_cert_serial_alg_iss {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {pTbs pOa outPtr certPtr : BitVec 64} {ver : Nat} {verBv : BitVec 8}
    {tbsEnd certLen : Nat} {tbs1 outerAlgBs : List UInt8} {cOa : CBS}
    {out0 : BSSL_X509_PARSED} {Rest R : Mem 64 → Prop} {m : Mem 64} {dDone : Cont [i32]}
    {next : Cont [i32] → Expr Val Cont rs}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hInt : Γ.Has "asym_is_valid_der_integer" (asymIsValidDerIntegerSpec ro))
    (hEq : Γ.Has "bssl_ct_memeq" (bsslCtMemeqSpec ro))
    (hName : Γ.Has "asym_check_der_name" (asymCheckDerNameSpec ro))
    (hpTbsNe : pTbs ≠ 0#64) (hc0 : certPtr ≠ 0#64)
    (hOutOffNe : ∀ off, off < 200 → outPtr + BitVec.ofNat 64 off ≠ 0#64)
    (hNull : webPkiNullReserved ro m) (hDisj : m.inter ro.mem = ∅)
    (hCertNW : certPtr.toNat + certLen < 2 ^ 64)
    (hEndLe : tbsEnd ≤ certLen) (hTbsLe : tbs1.length ≤ tbsEnd)
    (hOaLen : outerAlgBs.length = cOa.len.toNat)
    (hm : (Eq ((mkCbs certPtr (tbsEnd - tbs1.length) tbs1.length).At pTbs) ⋆
           Eq (cOa.At pOa) ⋆ Eq (out0.At outPtr) ⋆ Rest ⋆ R) m)
    (hfb : WebPkiFrameBytesReadable ro m R
      (certPtr + BitVec.ofNat 64 (tbsEnd - tbs1.length)) tbs1)
    (hfbOa : WebPkiFrameBytesReadable ro m R cOa.data outerAlgBs)
    (hFail : ∀ m', (region pTbs 16 ⋆ region pOa 16 ⋆ region outPtr 200 ⋆ Rest ⋆ R) m' →
      pcSerialIssStep tbs1 outerAlgBs ver = none → dDone (0#32, ()) m')
    (hNext : ∀ {Q' : Post rs} {X' : XPost} {Extra : Mem 64 → Prop} {dIa : Cont [i32]}
      (issBs tbs4 : List UInt8) (issOff : Nat) (m' : Mem 64),
      (∀ mF, (region pTbs 16 ⋆ region outPtr 200 ⋆ (Extra ⋆ Rest) ⋆ R) mF →
        pcValSubjStep tbs4 ver = none → dIa (0#32, ()) mF) →
      (∀ (out' : BSSL_X509_PARSED) (mF : Mem 64),
        (region pTbs 16 ⋆ Eq (out'.At outPtr) ⋆ (Extra ⋆ Rest) ⋆ R) mF →
        (∀ mOut, (region pTbs 16 ⋆ region pOa 16 ⋆ Eq (out'.At outPtr) ⋆ Rest ⋆ R) mOut →
          dDone (1#32, ()) mOut) → dIa (1#32, ()) mF) →
      issOff + issBs.length ≤ tbsEnd → tbsEnd - tbs1.length ≤ issOff →
      tbs4.length ≤ tbs1.length →
      issBs = (tbs1.drop (issOff - (tbsEnd - tbs1.length))).take issBs.length →
      tbs4 = tbs1.drop (tbs1.length - tbs4.length) →
      pcSerialIssStep tbs1 outerAlgBs ver =
        (pcValSubjStep tbs4 ver).map (fun (nb, na, subj, kt, pk, exts) =>
          (issBs, nb, na, subj, kt, pk, exts)) →
      webPkiNullReserved ro m' → m'.inter ro.mem = ∅ →
      let outIss := (out0.set_version verBv).set_issuer
        { data := certPtr + BitVec.ofNat 64 issOff, len := BitVec.ofNat 64 issBs.length }
      (Eq ((mkCbs certPtr (tbsEnd - tbs4.length) tbs4.length).At pTbs) ⋆
       Eq (outIss.At outPtr) ⋆ (Extra ⋆ Rest) ⋆ R) m' →
      WebPkiFrameBytesReadable ro m' R
        (certPtr + BitVec.ofNat 64 (tbsEnd - tbs4.length)) tbs4 →
      wpRoInd ro Γ Ψ Q' X' (next dIa) m') :
    wpRoInd ro Γ Ψ Q X
      (eAdd64 (Arg.var outPtr) (Arg.imm 92#64) fun vp =>
       .store (t := i8) (Arg.var verBv) (Arg.var vp.fst)
       (.stackalloc 16 8 (ts := [i32]) (fun pSer dSer =>
         eZeroCbs pSer
           (eDerJnz pTbs 2#32 pSer
             (.call (as := [i64, i32]) (bs := [i32]) "asym_is_valid_der_integer"
                (Arg.var pSer, Arg.imm 0#32, ()) fun r2 =>
              eCmp32 .ne (Arg.var r2.fst) (Arg.imm 0#32) fun ok2 =>
              .jnz (Arg.var ok2.fst)
                (.stackalloc 16 8 (ts := [i32]) (fun pIa dIa =>
                  eZeroCbs pIa
                    (eDerJnz pTbs 48#32 pIa
                      (eLoadOff pIa 8#64 fun ial => eLoadOff pOa 8#64 fun oal =>
                       eCmp64 .ne (Arg.var ial) (Arg.var oal) fun nel =>
                       .jnz (Arg.var nel.fst) (.jump dIa (Arg.imm 0#32, ()))
                         (.load i64 (Arg.var pIa) fun iad => .load i64 (Arg.var pOa) fun oad =>
                          eLoadOff pOa 8#64 fun oal2 =>
                          .call (as := [i64, i64, i64]) (bs := [i64]) "bssl_ct_memeq"
                            (Arg.var iad, Arg.var oad, Arg.var oal2, ()) fun r4 =>
                          eCmp64 .ne (Arg.var r4.fst) (Arg.imm 1#64) fun neq =>
                          .jnz (Arg.var neq.fst) (.jump dIa (Arg.imm 0#32, ()))
                            (eTrunc8 48#32 fun tg3 =>
                             eAdd64 (Arg.var outPtr) (Arg.imm 32#64) fun issP =>
                             .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
                               (Arg.var pTbs, Arg.var tg3.fst, Arg.var issP.fst, ()) fun r5 =>
                             eCmp32 .ne (Arg.var r5.fst) (Arg.imm 0#32) fun ok5 =>
                             .jnz (Arg.var ok5.fst)
                               (eAdd64 (Arg.var outPtr) (Arg.imm 32#64) fun issP2 =>
                                .call (as := [i64]) (bs := [i32]) "asym_check_der_name"
                                  (Arg.var issP2.fst, ()) fun r6 =>
                                eCmp32 .ne (Arg.var r6.fst) (Arg.imm 0#32) fun ok6 =>
                                .jnz (Arg.var ok6.fst)
                                  (eLoadOff outPtr 40#64 fun il =>
                                   eCmp64 .eq (Arg.var il) (Arg.imm 0#64) fun iz =>
                                   .jnz (Arg.var iz.fst) (.jump dIa (Arg.imm 0#32, ())) (next dIa))
                                  (.jump dIa (Arg.imm 0#32, ())))
                               (.jump dIa (Arg.imm 0#32, ())))))
                      (.jump dIa (Arg.imm 0#32, ()))))
                 fun r => .jump dSer (Arg.var r.fst, ()))
                (.jump dSer (Arg.imm 0#32, ())))
             (.jump dSer (Arg.imm 0#32, ()))))
        fun r => .jump dDone (Arg.var r.fst, ()))) m := by
  let cTbs1 := mkCbs certPtr (tbsEnd - tbs1.length) tbs1.length
  let outV : BSSL_X509_PARSED := out0.set_version verBv
  obtain ⟨hsV, hmV⟩ := parsed_store_i8 (off := 92) verBv (by decide)
    (by fperm hm : (Eq (out0.At outPtr) ⋆ (Eq (cTbs1.At pTbs) ⋆ Eq (cOa.At pOa) ⋆ Rest ⋆ R)) m)
  rw [out0.set_version_toBytes] at hmV; refine ⟨hsV, ?_⟩
  let mV := storeMem m i8 (outPtr + 92#64) verBv
  change wpRoInd ro Γ Ψ Q X _ mV
  have hNullV : webPkiNullReserved ro mV := nullReserved_of_store hNull
  have hDisjV : mV.inter ro.mem = ∅ := storeMem_inter_eq_empty_of_disjoint hDisj hsV
  have hfbV : WebPkiFrameBytesReadable ro mV R
      (certPtr + BitVec.ofNat 64 (tbsEnd - tbs1.length)) tbs1 :=
    frameBytesReadable_ro_inter hfb (fun h => storeMem_inter_eq_empty_of_disjoint h hsV)
  have hfbOaV : WebPkiFrameBytesReadable ro mV R cOa.data outerAlgBs :=
    frameBytesReadable_ro_inter hfbOa (fun h => storeMem_inter_eq_empty_of_disjoint h hsV)
  refine wpRoInd_sa_cbs_zero (H := Eq mV) rfl fun pSer m1 hm1 hDisj1 hNull1 dSer hdSer => ?_
  obtain ⟨hNull1', hpSerNe⟩ := hNull1 hNullV
  have hm1S := sep_subst_eq_l (by fperm hm1) hmV
  have hFailSer : ∀ mF, (region pSer 16 ⋆ region pTbs 16 ⋆ region pOa 16 ⋆ region outPtr 200 ⋆
      Rest ⋆ R) mF → pcSerialIssStep tbs1 outerAlgBs ver = none → dSer (0#32, ()) mF :=
    fun mF hmF hN => hdSer (0#32, ()) mF (region pTbs 16 ⋆ region pOa 16 ⋆ region outPtr 200 ⋆
      Rest ⋆ R) (by fperm hmF) fun m' hm' => hFail m' hm' hN
  refine wpRoInd_call_der24_sub_jnz hDer hpTbsNe hpSerNe hc0 hNull1' (hDisj1 hDisjV) hCertNW
    hEndLe hTbsLe (Rest := Eq (cOa.At pOa) ⋆ Eq (outV.At outPtr) ⋆ Rest) (by fperm hm1S)
    (frameBytesReadable_ro_inter hfbV hDisj1) ?_ ?_
  · intro hN; have h02 : derGetTlv24 tbs1 0x02 = none := hN
    exact hFailSer m1 (by
        have r := reg_2cbs_p (p1 := pTbs) (p2 := pOa) (outPtr := outPtr) (by fperm hm1S); fperm r)
      (by simp [pcSerialIssStep, h02])
  · intro serBs tbs2 m2 hD1 hsum1 _ _ _ htbs2D hm2 hdom2 hNull2 hDisj2 hfbTbs2 hfbSer
    let cSer := mkCbs certPtr (tbsEnd - tbs2.length - serBs.length) serBs.length
    have hD1' : derGetTlv24 tbs1 0x02 = some (serBs, tbs2) := hD1
    have hSerLen : serBs.length = cSer.len.toNat := mkCbs_len (by omega)
    have hfbOa2 := frameBytesReadable_ro_inter hfbOaV
      (fun h => mem_inter_ro_of_same_dom hdom2 (hDisj1 h))
    refine wpRoInd_call_is_valid_der_integer24 hInt hpSerNe hSerLen (by fperm hm2)
      (bytesReadable_of_frame (by fperm hm2 : (_ ⋆ R) m2) hfbSer) ?_
    cases hIntOk : derIntegerValid24 serBs false with
    | false =>
      have hEqF : derIntegerValid24 serBs (decide (0#32 ≠ 0#32)) = false := hIntOk; rw [hEqF]
      exact wpRoInd_jnz_ne0_0 (hFailSer m2 (by
        have r := reg_3cbs_p (p1 := pSer) (p2 := pTbs) (p3 := pOa) (outPtr := outPtr)
          (by fperm hm2); fperm r) (by simp [pcSerialIssStep, hD1', hIntOk]))
    | true =>
      have hEqT : derIntegerValid24 serBs (decide (0#32 ≠ 0#32)) = true := hIntOk; rw [hEqT]
      refine wpRoInd_jnz_ne0_1 ?_
      refine wpRoInd_sa_cbs_zero (H := Eq m2) rfl fun pIa m3 hm3 hDisj3 hNull3 dIa hdIa => ?_
      obtain ⟨hNull3', hpIaNe⟩ := hNull3 hNull2
      have hm3S := sep_subst_eq_l (by fperm hm3) hm2
      have hFailIa : ∀ mF, (region pIa 16 ⋆ region pSer 16 ⋆ region pTbs 16 ⋆ region pOa 16 ⋆
          region outPtr 200 ⋆ Rest ⋆ R) mF →
          pcSerialIssStep tbs1 outerAlgBs ver = none → dIa (0#32, ()) mF := fun mF hmF hN =>
        hdIa (0#32, ()) mF (region pSer 16 ⋆ region pTbs 16 ⋆ region pOa 16 ⋆ region outPtr 200 ⋆
          Rest ⋆ R) (by fperm hmF) fun m' hm' => hFailSer m' hm' hN
      refine wpRoInd_call_der24_sub_jnz hDer hpTbsNe hpIaNe hc0 hNull3' (hDisj3 hDisj2) hCertNW
        hEndLe (by omega) (Rest := Eq (cSer.At pSer) ⋆ Eq (cOa.At pOa) ⋆ Eq (outV.At outPtr) ⋆
          Rest) (by fperm hm3S) (frameBytesReadable_ro_inter hfbTbs2 hDisj3) ?_ ?_
      · intro hN; have h30 : derGetTlv24 tbs2 0x30 = none := hN
        exact hFailIa m3 (by
          have r := reg_3cbs_p (p1 := pSer) (p2 := pTbs) (p3 := pOa) (outPtr := outPtr)
            (by fperm hm3S); fperm r) (by simp [pcSerialIssStep, hD1', hIntOk, h30])
      · intro iaBs tbs3 m4 hD2 hsum2 _ _ _ htbs3D hm4 hdom34 hNull4 hDisj4 hfbTbs3 hfbIa
        let cTbs3 := mkCbs certPtr (tbsEnd - tbs3.length) tbs3.length
        let cIa := mkCbs certPtr (tbsEnd - tbs3.length - iaBs.length) iaBs.length
        have hm4Reg : (region pIa 16 ⋆ region pSer 16 ⋆ region pTbs 16 ⋆ region pOa 16 ⋆
            region outPtr 200 ⋆ Rest ⋆ R) m4 := by
          have r1 := cbs_At_to_region (p := pIa) (by fperm hm4)
          have r2 := reg_3cbs_p (p1 := pSer) (p2 := pTbs) (p3 := pOa) (outPtr := outPtr)
            (by fperm r1); fperm r2
        have hD2' : derGetTlv24 tbs2 0x30 = some (iaBs, tbs3) := hD2
        have hIaLen : iaBs.length = cIa.len.toNat := mkCbs_len (by omega)
        refine ⟨cIa.len, load_cbs_len_ro (p := pIa) (by fperm hm4),
          cOa.len, load_cbs_len_ro (p := pOa) (by fperm hm4), ?_⟩
        by_cases hLenNe : iaBs.length ≠ outerAlgBs.length
        · have hNeBv : (cIa.len != cOa.len) = true := by
            rw [bne_iff_ne]; intro heq; apply hLenNe; rw [hIaLen, hOaLen, heq]
          have hBsNe : (iaBs != outerAlgBs) = true :=
            bne_iff_ne.mpr fun heq => hLenNe (congrArg List.length heq)
          exact ⟨fun _ => hFailIa m4 hm4Reg (by simp [pcSerialIssStep, hD1', hIntOk, hD2', hBsNe]),
            fun hf => absurd (hNeBv.symm.trans hf) (by decide)⟩
        have hLenEq : iaBs.length = outerAlgBs.length := Classical.not_not.mp hLenNe
        have hNeBvF : (cIa.len != cOa.len) = false := by
          rw [bne_eq_false_iff_eq]; exact BitVec.eq_of_toNat_eq (by rw [← hIaLen, ← hOaLen, hLenEq])
        refine ⟨fun ht => absurd (hNeBvF.symm.trans ht) (by decide), fun _ => ?_⟩
        refine ⟨cIa.data, load_cbs_data_ro (p := pIa) (by fperm hm4),
          cOa.data, load_cbs_data_ro (p := pOa) (by fperm hm4),
          cOa.len, load_cbs_len_ro (p := pOa) (by fperm hm4), ?_⟩
        have hfbOa4 := frameBytesReadable_ro_inter hfbOa2
          (fun h => mem_inter_ro_of_same_dom hdom34 (hDisj3 h))
        refine wpRoInd_call_ct_memeq hEq (hLenEq.trans hOaLen) hOaLen
          (bytesReadable_of_frame (by fperm hm4 : (_ ⋆ R) m4) hfbIa)
          (bytesReadable_of_frame (by fperm hm4 : (_ ⋆ R) m4) hfbOa4) ?_
        by_cases hAlgEq : iaBs = outerAlgBs
        · rw [ite_eq_left hAlgEq]; refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
          let IssPad : Mem 64 → Prop :=
            byteArr outPtr (outV.toBytes.take 32) ⋆
            byteArr (outPtr + 48#64) (outV.toBytes.drop 48)
          have hm4Carve : (Eq (cTbs3.At pTbs) ⋆ region (outPtr + 32#64) 16 ⋆
              (IssPad ⋆ Eq (cIa.At pIa) ⋆ Eq (cSer.At pSer) ⋆ Eq (cOa.At pOa) ⋆ Rest) ⋆ R) m4 := by
            have hc := parsed_carve_region (off := 32) (len := 16) (by decide) (by fperm hm4 :
              (Eq (outV.At outPtr) ⋆ (Eq (cTbs3.At pTbs) ⋆ Eq (cIa.At pIa) ⋆ Eq (cSer.At pSer) ⋆
                Eq (cOa.At pOa) ⋆ Rest ⋆ R)) m4)
            dsimp only [IssPad]; fperm hc
          refine wpRoInd_call_der24_sub_jnz hDer hpTbsNe (hOutOffNe 32 (by decide)) hc0
            hNull4 hDisj4 hCertNW hEndLe (by omega) hm4Carve hfbTbs3 ?_ ?_
          · intro hN; have h30 : derGetTlv24 tbs3 0x30 = none := hN
            exact hFailIa m4 hm4Reg (by simp [pcSerialIssStep, hD1', hIntOk, hD2', hAlgEq, h30])
          · intro issBs tbs4 m5 hD3 hsum3 _ hIssGe hissS htbs4D hm5 _ hNull5 hDisj5
              hfbTbs4 hfbIss
            let issOff := tbsEnd - tbs4.length - issBs.length
            let cTbs4 := mkCbs certPtr (tbsEnd - tbs4.length) tbs4.length
            let cIss := mkCbs certPtr issOff issBs.length
            let outIss : BSSL_X509_PARSED := outV.set_issuer cIss
            let Extra : Mem 64 → Prop := region pIa 16 ⋆ region pSer 16 ⋆ region pOa 16
            have hm5' : (Eq (cTbs4.At pTbs) ⋆ Eq (outIss.At outPtr) ⋆ (Extra ⋆ Rest) ⋆ R) m5 := by
              have hRep := parsed_repack_bytes (rec := outV) (p := outPtr) (off := 32) (len := 16)
                (mid := cIss.toBytes) (by decide) (by simp [CBS.toBytes, Int.toBytes_length])
                (by dsimp only [IssPad] at hm5; fperm hm5)
              rw [outV.set_issuer_toBytes] at hRep
              have r1 := cbs_At_to_region (p := pIa) (by fperm hRep)
              have r2 := cbs_At_to_region (p := pSer) (by fperm r1)
              have r3 := cbs_At_to_region (p := pOa) (by fperm r2)
              dsimp only [Extra]; fperm r3
            have hm5Reg : (region pIa 16 ⋆ region pSer 16 ⋆ region pTbs 16 ⋆ region pOa 16 ⋆
                region outPtr 200 ⋆ Rest ⋆ R) m5 := by
              have r := reg_1cbs_p (p1 := pTbs) (outPtr := outPtr) (by fperm hm5')
              dsimp only [Extra] at r; fperm r
            have hD3' : derGetTlv24 tbs3 0x30 = some (issBs, tbs4) := hD3
            obtain ⟨Ri, hRi⟩ : ∃ Ri, (Eq (cIss.At (outPtr + 32#64)) ⋆ Ri) m5 := by
              have hs := ram_slice (p := outPtr) (bs := outIss.toBytes) ⟨_, by fperm hm5'⟩
                (off := 32) (len := 16) (by rw [outIss.toBytes_length]; decide)
                (by rw [outIss.toBytes_length]; decide)
              rw [outIss.slice_issuer] at hs; exact hs
            have hIssLen : issBs.length = cIss.len.toNat := mkCbs_len (by omega)
            refine wpRoInd_call_check_der_name_jnz hName (hOutOffNe 32 (by decide)) hNull5
              hIssLen (fun _ => ptr_add_ne_zero hc0 hCertNW (by omega))
              (ptr_add_no_wrap hCertNW (off := issOff) (sub := issBs.length) (by omega))
              hRi (bytesReadable_of_frame (by fperm hm5' : (_ ⋆ R) m5) hfbIss) ?_ ?_
            · intro hNameOk
              have hLdIssL :
                  loadVal (roLoadMem ro.mem m5) i64 (outPtr + 40#64) = some cIss.len := by
                have h := load_cbs_len_ro (ro := ro) hRi
                rwa [BitVec.add_assoc, show (32#64 : BitVec 64) + 8#64 = 40#64 by decide] at h
              refine ⟨cIss.len, hLdIssL, ?_⟩
              by_cases hIss0 : issBs.isEmpty = true
              · have hLen0 : issBs.length = 0 := List.isEmpty_iff_length_eq_zero.mp hIss0
                have hEq0 : (cIss.len == 0#64) = true := by simp [cIss, hLen0]
                exact ⟨fun _ => hFailIa m5 hm5Reg (by
                    simp [pcSerialIssStep, hD1', hIntOk, hD2', hAlgEq, hD3', hIss0]),
                  fun hf => absurd (hEq0.symm.trans hf) (by decide)⟩
              have hIssPos : issBs.length ≠ 0 := fun h0 =>
                hIss0 (List.isEmpty_iff_length_eq_zero.mpr h0)
              have hEq0F : (cIss.len == 0#64) = false := by
                rw [beq_eq_false_iff_ne]; intro heq; apply hIssPos
                have := congrArg BitVec.toNat heq; rw [← hIssLen] at this; exact this
              refine ⟨fun ht => absurd (hEq0F.symm.trans ht) (by decide), fun _ => ?_⟩
              have hNameNotNone : (parseDerNameRdns issBs).isNone = false := by
                cases h : parseDerNameRdns issBs <;> simp [h] at hNameOk ⊢
              have hIssF : issBs.isEmpty = false := Bool.eq_false_iff.mpr hIss0
              have hStepEq : pcSerialIssStep tbs1 outerAlgBs ver =
                  (pcValSubjStep tbs4 ver).map (fun (nb, na, subj, kt, pk, exts) =>
                    (issBs, nb, na, subj, kt, pk, exts)) := by
                unfold pcSerialIssStep
                simp only [hD1', hIntOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  hD2', hAlgEq, bne_self_eq_false, hD3', hIssF, hNameNotNone, Bool.or_self]
              have htbs3From1 :=
                drop_of_drop htbs2D htbs3D (c := tbs1.length - tbs3.length) (by omega)
              have hIssDrop := slice_of_suffix htbs3From1 hissS
                (d := issOff - (tbsEnd - tbs1.length)) (by dsimp only [issOff]; omega)
              have hTbs4Drop := drop_of_drop htbs3From1 htbs4D (c := tbs1.length - tbs4.length)
                (by omega)
              exact hNext (Extra := Extra) (dIa := dIa) issBs tbs4 issOff m5
                (fun mF hmF hValN => hFailIa mF (by dsimp only [Extra] at hmF; fperm hmF)
                  (by rw [hStepEq, hValN]; rfl))
                (fun out' mF hmF hOkDone =>
                  hdIa (1#32, ()) mF (region pSer 16 ⋆ region pTbs 16 ⋆ region pOa 16 ⋆
                    Eq (out'.At outPtr) ⋆ Rest ⋆ R) (by dsimp only [Extra] at hmF; fperm hmF)
                    fun m1' hm1' => hdSer (1#32, ()) m1'
                      (region pTbs 16 ⋆ region pOa 16 ⋆ Eq (out'.At outPtr) ⋆ Rest ⋆ R)
                      (by fperm hm1') hOkDone)
                (by omega) (by omega) (by omega) hIssDrop hTbs4Drop hStepEq
                hNull5 hDisj5 hm5' hfbTbs4
            · intro hNameBad
              have hNameIsNone : (parseDerNameRdns issBs).isNone = true := by
                cases h : parseDerNameRdns issBs <;> simp [h] at hNameBad ⊢
              exact hFailIa m5 hm5Reg
                (by simp [pcSerialIssStep, hD1', hIntOk, hD2', hAlgEq, hD3', hNameIsNone])
        · rw [ite_eq_right hAlgEq]
          have hBsNe : (iaBs != outerAlgBs) = true := bne_iff_ne.mpr hAlgEq
          exact ⟨fun _ => hFailIa m4 hm4Reg (by simp [pcSerialIssStep, hD1', hIntOk, hD2', hBsNe]),
            fun hf => absurd hf (by decide)⟩

/-! ## 5. Stage 3: Optional `[0] EXPLICIT INTEGER` Version (`0xa0`) -/

private theorem wpRoInd_parse_cert_version {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {pTbs certPtr : BitVec 64} {tbsEnd certLen : Nat}
    {tbs0 : List UInt8} {Rest R : Mem 64 → Prop} {m : Mem 64} {J : Cont [i8]} {dFail : Cont [i32]}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hpTbsNe : pTbs ≠ 0#64) (hc0 : certPtr ≠ 0#64)
    (hNull : webPkiNullReserved ro m) (hDisj : m.inter ro.mem = ∅)
    (hCertNW : certPtr.toNat + certLen < 2 ^ 64)
    (hEndLe : tbsEnd ≤ certLen) (hTbsLe : tbs0.length ≤ tbsEnd)
    (hm : (Eq ((mkCbs certPtr (tbsEnd - tbs0.length) tbs0.length).At pTbs) ⋆ Rest ⋆ R) m)
    (hfb : WebPkiFrameBytesReadable ro m R
      (certPtr + BitVec.ofNat 64 (tbsEnd - tbs0.length)) tbs0)
    (hFail : ∀ m', (region pTbs 16 ⋆ Rest ⋆ R) m' → (∀ a, a ∈ m ↔ a ∈ m') →
      pcVerStep tbs0 = none → dFail (0#32, ()) m')
    (hOk : ∀ (ver : Nat) (tbs1 : List UInt8) (m' : Mem 64),
      ver ≤ 2 → tbs1.length ≤ tbs0.length →
      tbs1 = tbs0.drop (tbs0.length - tbs1.length) →
      (Eq ((mkCbs certPtr (tbsEnd - tbs1.length) tbs1.length).At pTbs) ⋆ Rest ⋆ R) m' →
      (∀ a, a ∈ m ↔ a ∈ m') →
      WebPkiFrameBytesReadable ro m' R
        (certPtr + BitVec.ofNat 64 (tbsEnd - tbs1.length)) tbs1 →
      pcVerStep tbs0 = some (ver, tbs1) → J (BitVec.ofNat 8 ver, ()) m') :
    wpRoInd ro Γ Ψ Q X
      (eLoadOff pTbs 8#64 fun tl =>
       eCmp64 .ugt (Arg.var tl) (Arg.imm 0#64) fun gt0 =>
       .jnz (Arg.var gt0.fst)
         (.load i64 (Arg.var pTbs) fun td => eSext64 0#32 fun z0 =>
          eAdd64 (Arg.var td) (Arg.var z0.fst) fun a0 => .load i8 (Arg.var a0.fst) fun b0 =>
          eZext32 (Arg.var b0) fun w0 =>
          eCmp32 .eq (Arg.var w0.fst) (Arg.imm 160#32) fun eqA0 =>
          .jnz (Arg.var eqA0.fst)
            (.stackalloc 16 8 (ts := [i32, i8, i32]) (fun pVw dVw =>
              eZeroCbs pVw
                (.stackalloc 16 8 (ts := [i32, i8, i32]) (fun pVi dVi =>
                  eZeroCbs pVi
                    (eDerJnz pTbs 160#32 pVw
                      (eDerJnz pVw 2#32 pVi
                        (eLoadOff pVw 8#64 fun vl =>
                         eCmp64 .ne (Arg.var vl) (Arg.imm 0#64) fun vn0 =>
                         .jnz (Arg.var vn0.fst)
                           (.jump dVi (Arg.imm 1000#32, Arg.var 0#8, Arg.imm 0#32, ()))
                           (eLoadOff pVi 8#64 fun il =>
                            eCmp64 .ne (Arg.var il) (Arg.imm 1#64) fun in1 =>
                            .jnz (Arg.var in1.fst)
                              (.jump dVi (Arg.imm 1000#32, Arg.var 0#8, Arg.imm 0#32, ()))
                              (.load i64 (Arg.var pVi) fun vid => eSext64 0#32 fun s0 =>
                               eAdd64 (Arg.var vid) (Arg.var s0.fst) fun va0 =>
                               .load i8 (Arg.var va0.fst) fun vb => eZext32 (Arg.var vb) fun vw =>
                               eCmp32 .ugt (Arg.var vw.fst) (Arg.imm 2#32) fun gt2 =>
                               .jnz (Arg.var gt2.fst)
                                 (.jump dVi (Arg.imm 1000#32, Arg.var 0#8, Arg.imm 0#32, ()))
                                 (.load i64 (Arg.var pVi) fun vid2 => eSext64 0#32 fun s1 =>
                                  eAdd64 (Arg.var vid2) (Arg.var s1.fst) fun va1 =>
                                  .load i8 (Arg.var va1.fst) fun vb2 =>
                                  .jump dVi (Arg.imm 0#32, Arg.var vb2, Arg.imm 0#32, ())))))
                        (.jump dVi (Arg.imm 1000#32, Arg.var 0#8, Arg.imm 0#32, ())))
                      (.jump dVi (Arg.imm 1000#32, Arg.var 0#8, Arg.imm 0#32, ())))) fun r =>
                 eCmp32 .eq (Arg.var r.fst) (Arg.imm 0#32) fun ok =>
                 .jnz (Arg.var ok.fst)
                   (.jump dVw (Arg.imm 0#32, Arg.var r.snd.fst, Arg.imm 0#32, ()))
                   (.jump dVw (Arg.imm 1000#32, Arg.var 0#8, Arg.var r.snd.snd.fst, ())))) fun r =>
              eCmp32 .eq (Arg.var r.fst) (Arg.imm 0#32) fun ok =>
              .jnz (Arg.var ok.fst) (.jump J (Arg.var r.snd.fst, ()))
                (.jump dFail (Arg.var r.snd.snd.fst, ())))
            (.jump J (Arg.var 0#8, ())))
         (.jump J (Arg.var 0#8, ()))) m := by
  let cTbs0 := mkCbs certPtr (tbsEnd - tbs0.length) tbs0.length
  have hTbsFit : tbs0.length < 2 ^ 64 := by omega
  have hTbsLen : tbs0.length = cTbs0.len.toNat := mkCbs_len hTbsFit
  refine ⟨cTbs0.len, load_cbs_len_ro (p := pTbs) (by fperm hm), ?_⟩
  cases tbs0 with
  | nil =>
    exact ⟨fun ht => absurd (show (0#64 : BitVec 64).ult 0#64 = true from ht) (by decide),
      fun _ => hOk 0 [] m (by decide) (Nat.le_refl _) rfl hm (fun _ => Iff.rfl) hfb rfl⟩
  | cons b0 bsRest =>
    have hgt : (0#64 : BitVec 64).ult cTbs0.len = true := by
      simp only [BitVec.ult, ← hTbsLen, show (0#64 : BitVec 64).toNat = 0 from rfl,
        decide_eq_true_eq]; simp
    refine ⟨fun _ => ?_, fun hf => absurd (hgt.symm.trans hf) (by decide)⟩
    have hLd0 := load_byte_of_bytesReadable
      (bytesReadable_of_frame (by fperm hm : (_ ⋆ R) m) hfb) (i := 0) (by simp) hTbsFit
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hLd0
    refine ⟨cTbs0.data, load_cbs_data_ro (p := pTbs) (by fperm hm), b0.toBitVec, by
      dsimp only [Arg.val, lift2, i64]; rw [Base.bv64_signExtend_zero, BitVec.add_zero]; exact hLd0,
      ?_⟩
    by_cases hA0 : b0 = 0xa0
    · subst hA0; refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
      refine wpRoInd_sa_cbs_zero (H := Eq m) rfl fun pVw m1 hm1 hDisj1 hNull1 dVw hdVw => ?_
      obtain ⟨hNull1', hpVwNe⟩ := hNull1 hNull
      refine wpRoInd_sa_cbs_zero (H := Eq m1) rfl fun pVi m2 hm2 hDisj2 hNull2 dVi hdVi => ?_
      obtain ⟨hNull2', hpViNe⟩ := hNull2 hNull1'
      have hm2S : (region pVi 16 ⋆ region pVw 16 ⋆ Eq (cTbs0.At pTbs) ⋆ Rest ⋆ R) m2 := by
        have h1 := sep_subst_eq_l (by fperm hm1) hm
        have h2 := sep_subst_eq_l (by fperm hm2) h1; fperm h2
      have hFailVi : ∀ mF, (region pVi 16 ⋆ region pVw 16 ⋆ region pTbs 16 ⋆ Rest ⋆ R) mF →
          (∀ a, a ∈ m2 ↔ a ∈ mF) → pcVerStep (0xa0 :: bsRest) = none →
          dVi (1000#32, 0#8, 0#32, ()) mF := fun mF hmF hdomF hN => by
        have hp1 := pop_region_same_dom hm2
          (by fperm hmF : ((region pVw 16 ⋆ region pTbs 16 ⋆ Rest ⋆ R) ⋆ region pVi 16) mF) hdomF
        refine hdVi (1000#32, 0#8, 0#32, ()) mF _ hp1 fun m1' ⟨hm1', hdom1'⟩ =>
          ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
        have hp2 := pop_region_same_dom hm1
          (by fperm hm1' : ((region pTbs 16 ⋆ Rest ⋆ R) ⋆ region pVw 16) m1') hdom1'
        exact hdVw (1000#32, 0#8, 0#32, ()) m1' _ hp2 fun m' ⟨hm', hdom'⟩ =>
          ⟨fun ht => absurd ht (by decide), fun _ => hFail m' hm' hdom' hN⟩
      refine wpRoInd_call_der24_sub_jnz hDer hpTbsNe hpVwNe hc0 hNull2' (hDisj2 (hDisj1 hDisj))
        hCertNW hEndLe hTbsLe (Rest := region pVi 16 ⋆ Rest) (by fperm hm2S)
        (frameBytesReadable_ro_inter hfb fun h => hDisj2 (hDisj1 h)) ?_ ?_
      · intro hN
        have hA : derGetTlv24 (0xa0 :: bsRest) 0xa0 = none := hN
        exact hFailVi m2 (by have r := cbs_At_to_region (p := pTbs) (by fperm hm2S); fperm r)
          (fun _ => Iff.rfl) (by simp [pcVerStep, hA])
      · intro vwBs tbs1 m3 hDa0 hsumA _ _ _ htbs1D hm3 hdom3 hNull3 hDisj3 hfbTbs1 hfbVw
        let vwEnd := tbsEnd - tbs1.length
        let cTbs1 := mkCbs certPtr vwEnd tbs1.length
        have hDa0' : derGetTlv24 (0xa0 :: bsRest) 0xa0 = some (vwBs, tbs1) := hDa0
        refine wpRoInd_call_der24_sub_jnz hDer hpVwNe hpViNe hc0 hNull3 hDisj3 hCertNW
          (endOff := vwEnd) (by omega) (by omega) (Rest := Eq (cTbs1.At pTbs) ⋆ Rest)
          (by fperm hm3) hfbVw ?_ ?_
        · intro hN; have h02 : derGetTlv24 vwBs 0x02 = none := hN
          exact hFailVi m3 (by have r1 := cbs_At_to_region (p := pVw) (by fperm hm3)
                               have r2 := cbs_At_to_region (p := pTbs) (by fperm r1); fperm r2)
            hdom3 (by simp [pcVerStep, hDa0', h02])
        · intro viBs vwRem m4 hD02 _ _ _ _ _ hm4 hdom4 _ _ _ hfbVi
          let cVw' := mkCbs certPtr (vwEnd - vwRem.length) vwRem.length
          let cVi := mkCbs certPtr (vwEnd - vwRem.length - viBs.length) viBs.length
          have hdom24 : ∀ a, a ∈ m2 ↔ a ∈ m4 := fun a => (hdom3 a).trans (hdom4 a)
          have hm4Reg : (region pVi 16 ⋆ region pVw 16 ⋆ region pTbs 16 ⋆ Rest ⋆ R) m4 := by
            have r1 := cbs_At_to_region (p := pVi) (by fperm hm4)
            have r2 := cbs_At_to_region (p := pVw) (by fperm r1)
            have r3 := cbs_At_to_region (p := pTbs) (by fperm r2); fperm r3
          refine ⟨cVw'.len, load_cbs_len_ro (p := pVw) (by fperm hm4), ?_⟩
          cases vwRem with
          | cons bR rR =>
            have hNe0 : (cVw'.len != 0#64) = true := bv64_bne0_cons (by omega)
            have h02 : derGetTlv24 vwBs 0x02 = some (viBs, bR :: rR) := hD02
            exact ⟨fun _ => hFailVi m4 hm4Reg hdom24 (by simp [pcVerStep, hDa0', h02]),
              fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
          | nil =>
            have hEq0 : (cVw'.len != 0#64) = false := by simp [cVw']
            refine ⟨fun ht => absurd (hEq0.symm.trans ht) (by decide), fun _ => ?_⟩
            refine ⟨cVi.len, load_cbs_len_ro (p := pVi) (by fperm hm4), ?_⟩
            by_cases hvi1 : viBs.length ≠ 1
            · have hNe1 : (cVi.len != 1#64) = true := by
                rw [bne_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
                simp [cVi, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : viBs.length < 2 ^ 64)] at this; exact hvi1 this
              have hN : pcVerStep (0xa0 :: bsRest) = none := by
                have h02 : derGetTlv24 vwBs 0x02 = some (viBs, []) := hD02
                unfold pcVerStep; rw [hDa0']; dsimp only; rw [h02]
                rcases viBs with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp at hvi1 ⊢
              exact ⟨fun _ => hFailVi m4 hm4Reg hdom24 hN,
                fun hf => absurd (hNe1.symm.trans hf) (by decide)⟩
            have hviEq : viBs.length = 1 := Classical.not_not.mp hvi1
            rcases viBs with _ | ⟨vv, _ | ⟨_, _⟩⟩
            · simp at hviEq
            · have hEq1 : (cVi.len != 1#64) = false := by simp [cVi]
              refine ⟨fun ht => absurd (hEq1.symm.trans ht) (by decide), fun _ => ?_⟩
              have hLdV := load_byte_of_bytesReadable
                (bytesReadable_of_frame (by fperm hm4 : (_ ⋆ R) m4) hfbVi) (i := 0) (by simp)
                (by simp)
              rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hLdV
              have hLdV0 : loadVal (roLoadMem ro.mem m4) i8
                  (cVi.data + BitVec.signExtend 64 0#32) = some vv.toBitVec := by
                rw [Base.bv64_signExtend_zero, BitVec.add_zero]; exact hLdV
              refine ⟨cVi.data, load_cbs_data_ro (p := pVi) (by fperm hm4), vv.toBitVec, hLdV0, ?_⟩
              have hD02' : derGetTlv24 vwBs 0x02 = some ([vv], []) := hD02
              have hUgtEq : (2#32 : BitVec 32).ult (BitVec.setWidth 32 vv.toBitVec) =
                  decide (vv.toNat > 2) := by
                simp only [BitVec.ult, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
                  UInt8.toNat_toBitVec, show (2#32 : BitVec 32).toNat = 2 from rfl]
              by_cases hgt2 : vv.toNat > 2
              · have hT : (2#32 : BitVec 32).ult (BitVec.setWidth 32 vv.toBitVec) = true := by
                  rw [hUgtEq]; simp [hgt2]
                exact ⟨fun _ => hFailVi m4 hm4Reg hdom24 (by simp [pcVerStep, hDa0', hD02', hgt2]),
                  fun hf => absurd (hT.symm.trans hf) (by decide)⟩
              have hF : (2#32 : BitVec 32).ult (BitVec.setWidth 32 vv.toBitVec) = false := by
                rw [hUgtEq]; simp [hgt2]
              refine ⟨fun ht => absurd (hF.symm.trans ht) (by decide), fun _ => ?_⟩
              refine ⟨cVi.data, load_cbs_data_ro (p := pVi) (by fperm hm4), vv.toBitVec, hLdV0, ?_⟩
              have hp1 := pop_region_same_dom hm2 (by
                have r1 := cbs_At_to_region (p := pVi) (by fperm hm4)
                have r2 := cbs_At_to_region (p := pVw) (by fperm r1)
                fperm r2 : ((region pVw 16 ⋆ Eq (cTbs1.At pTbs) ⋆ Rest ⋆ R) ⋆ region pVi 16) m4)
                hdom24
              refine hdVi (0#32, vv.toBitVec, 0#32, ()) m4 _ hp1 fun m1' ⟨hm1', hdom1'⟩ =>
                ⟨fun _ => ?_, fun hf => absurd (show (0#32 == 0#32) = false from hf) (by decide)⟩
              have hp2 := pop_region_same_dom hm1
                (by fperm hm1' : ((Eq (cTbs1.At pTbs) ⋆ Rest ⋆ R) ⋆ region pVw 16) m1') hdom1'
              refine hdVw (0#32, vv.toBitVec, 0#32, ()) m1' _ hp2 fun m' ⟨hm', hdom'⟩ =>
                ⟨fun _ => ?_, fun hf => absurd (show (0#32 == 0#32) = false from hf) (by decide)⟩
              have hDisj' : m3.inter ro.mem = ∅ → m'.inter ro.mem = ∅ := fun _ =>
                mem_inter_ro_of_same_dom hdom' hDisj
              have hBvEq : BitVec.ofNat 8 vv.toNat = vv.toBitVec := BitVec.eq_of_toNat_eq (by simp)
              rw [← hBvEq]
              exact hOk vv.toNat tbs1 m' (by omega) (by omega) htbs1D hm' hdom'
                (frameBytesReadable_ro_inter hfbTbs1 hDisj')
                (by simp [pcVerStep, hDa0', hD02', hgt2])
            · simp at hviEq
    · have hNeA0 : (BitVec.setWidth 32 b0.toBitVec == 160#32) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; exact hA0 ((bv8_zext32_eq_iff b0 0xa0).mp heq)
      refine ⟨fun ht => absurd (hNeA0.symm.trans ht) (by decide), fun _ => ?_⟩
      refine hOk 0 (b0 :: bsRest) m (by decide) (Nat.le_refl _) (by simp) hm (fun _ => Iff.rfl)
        hfb ?_
      unfold pcVerStep; split
      · rename_i heq; exact absurd (List.cons.inj heq).1 hA0
      · rfl

/-! ## 6. Stage 2: Signature BIT STRING (`0x03`, `sig_off`, `sig_len`) -/

private theorem wpRoInd_parse_cert_sigbits {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {pCs pSb outPtr certPtr certLen tbsEndVal : BitVec 64} {sigAlg : KeyType} {saBv : BitVec 8}
    {tbsEnd : Nat} {certDer cs2 : List UInt8} {out0 : BSSL_X509_PARSED}
    {Rest R : Mem 64 → Prop} {m : Mem 64} {dDone : Cont [i32]}
    {next : Expr Val Cont rs}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hBs : Γ.Has "asym_is_valid_bitstring" (asymIsValidBitstringSpec ro))
    (hpCsNe : pCs ≠ 0#64) (hpSbNe : pSb ≠ 0#64) (hc0 : certPtr ≠ 0#64)
    (hNull : webPkiNullReserved ro m) (hDisj : m.inter ro.mem = ∅)
    (hCertLen : certDer.length = certLen.toNat)
    (hCertNW : certPtr.toNat + certDer.length < 2 ^ 64)
    (hEndLe : tbsEnd ≤ certDer.length) (hCs2Le : cs2.length ≤ certDer.length - tbsEnd)
    (hTbsEndBv : tbsEndVal = BitVec.ofNat 64 tbsEnd) (hSaBv : saBv = keyTypeCode sigAlg)
    (hCs2Drop : cs2 = certDer.drop (certDer.length - cs2.length))
    (hm : (Eq ((mkCbs certPtr (certDer.length - cs2.length) cs2.length).At pCs) ⋆
           region pSb 16 ⋆ Eq (out0.At outPtr) ⋆ Rest ⋆ R) m)
    (hfbCs2 : WebPkiFrameBytesReadable ro m R
      (certPtr + BitVec.ofNat 64 (certDer.length - cs2.length)) cs2)
    (hFail : ∀ m', (region pCs 16 ⋆ region pSb 16 ⋆ region outPtr 200 ⋆ Rest ⋆ R) m' →
      (match derGetTlv24 cs2 0x03 with
       | some (sb, []) =>
         !derBitstringValid24 sb || sb.getD 0 1 != 0 || !sigLenOkWebPki sigAlg (sb.drop 1).length
       | _ => true) = true → dDone (0#32, ()) m')
    (hNext : ∀ (sigBits : List UInt8) (m' : Mem 64),
      derGetTlv24 cs2 0x03 = some (sigBits, []) →
      derBitstringValid24 sigBits = true → sigBits.getD 0 1 = 0 →
      sigLenOkWebPki sigAlg (sigBits.drop 1).length = true →
      certDer.length - (sigBits.drop 1).length + (sigBits.drop 1).length ≤ certDer.length →
      (certDer.drop (certDer.length - (sigBits.drop 1).length)).take (sigBits.drop 1).length =
        sigBits.drop 1 →
      webPkiNullReserved ro m' → m'.inter ro.mem = ∅ →
      (m.inter ro.mem = ∅ → m'.inter ro.mem = ∅) →
      (region pCs 16 ⋆ region pSb 16 ⋆
        Eq (((out0.set_sig_off
          (BitVec.ofNat 64 (certDer.length - (sigBits.drop 1).length))).set_sig_len
          (BitVec.ofNat 64 (sigBits.drop 1).length)).At outPtr) ⋆ Rest ⋆ R) m' →
      wpRoInd ro Γ Ψ Q X next m') :
    wpRoInd ro Γ Ψ Q X
      (eDerJnz pCs 3#32 pSb
         (eLoadOff pCs 8#64 fun cl =>
          eCmp64 .ne (Arg.var cl) (Arg.imm 0#64) fun cn0 =>
          .jnz (Arg.var cn0.fst) (.jump dDone (Arg.imm 0#32, ()))
            (.call (as := [i64]) (bs := [i32]) "asym_is_valid_bitstring" (Arg.var pSb, ()) fun r2 =>
             eCmp32 .ne (Arg.var r2.fst) (Arg.imm 0#32) fun ok2 =>
             .jnz (Arg.var ok2.fst)
               (.load i64 (Arg.var pSb) fun sbd => eSext64 0#32 fun z0 =>
                eAdd64 (Arg.var sbd) (Arg.var z0.fst) fun pa0 =>
                .load i8 (Arg.var pa0.fst) fun sb0 => eZext32 (Arg.var sb0) fun w0 =>
                eCmp32 .ne (Arg.var w0.fst) (Arg.imm 0#32) fun sn0 =>
                .jnz (Arg.var sn0.fst) (.jump dDone (Arg.imm 0#32, ()))
                  (eLoadOff pSb 8#64 fun sl =>
                   eSub64 (Arg.var sl) (Arg.imm 1#64) fun srl =>
                   .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                     eSub64 (Arg.var certLen) (Arg.var srl.fst) fun soff =>
                     eCmp64 .ult (Arg.var soff.fst) (Arg.var tbsEndVal) fun ltEnd =>
                     .jnz (Arg.var ltEnd.fst) (.jump dDone (Arg.imm 0#32, ()))
                       (.load i64 (Arg.var pSb) fun sbd2 => eSext64 1#32 fun s1 =>
                        eAdd64 (Arg.var sbd2) (Arg.var s1.fst) fun lhs =>
                        eAdd64 (Arg.var certPtr) (Arg.var soff.fst) fun rhs =>
                        eCmp64 .ne (Arg.var lhs.fst) (Arg.var rhs.fst) fun pne =>
                        .jnz (Arg.var pne.fst) (.jump dDone (Arg.imm 0#32, ()))
                          (eAdd64 (Arg.var outPtr) (Arg.imm 16#64) fun op1 =>
                           .store (t := i64) (Arg.var soff.fst) (Arg.var op1.fst)
                           (eAdd64 (Arg.var outPtr) (Arg.imm 24#64) fun op2 =>
                            .store (t := i64) (Arg.var srl.fst) (Arg.var op2.fst) next))))
                     Blocks.nil) (fun Js =>
                    eTrunc8 1#32 fun c1 => eZext32 (Arg.var saBv) fun sw1 =>
                    eZext32 (Arg.var c1.fst) fun sw2 =>
                    eCmp32 .eq (Arg.var sw1.fst) (Arg.var sw2.fst) fun eq1 =>
                    .jnz (Arg.var eq1.fst)
                      (eCmp64 .ne (Arg.var srl.fst) (Arg.imm 64#64) fun n64 =>
                       .jnz (Arg.var n64.fst) (.jump dDone (Arg.imm 0#32, ())) (.jump Js.fst ()))
                      (eCmp64 .ult (Arg.var srl.fst) (Arg.imm 8#64) fun lt8 =>
                       .jnz (Arg.var lt8.fst) (.jump dDone (Arg.imm 0#32, ()))
                         (eCmp64 .ugt (Arg.var srl.fst) (Arg.imm 72#64) fun gt72 =>
                          .jnz (Arg.var gt72.fst) (.jump dDone (Arg.imm 0#32, ()))
                            (.jump Js.fst ()))))))
               (.jump dDone (Arg.imm 0#32, ()))))
         (.jump dDone (Arg.imm 0#32, ()))) m := by
  refine wpRoInd_call_der24_sub_jnz hDer hpCsNe hpSbNe hc0 hNull hDisj hCertNW
    (endOff := certDer.length) (Nat.le_refl _) (by omega)
    (Rest := Eq (out0.At outPtr) ⋆ Rest) (by fperm hm) hfbCs2 ?_ ?_
  · intro hN; have h03 : derGetTlv24 cs2 0x03 = none := hN
    exact hFail m (by have r := reg_1cbs_p (p1 := pCs) (outPtr := outPtr) (by fperm hm); fperm r)
      (by simp [h03])
  · intro sbBs cs3 m1 hD4 hsum4 hHdrGe2 _ hsbS _ hm1 hdom1 hNull1 hDisj1 _ hfbSb
    let cCs3 := mkCbs certPtr (certDer.length - cs3.length) cs3.length
    let sbOff := certDer.length - cs3.length - sbBs.length
    let cSb := mkCbs certPtr sbOff sbBs.length
    have hm1Reg : (region pCs 16 ⋆ region pSb 16 ⋆ region outPtr 200 ⋆ Rest ⋆ R) m1 := by
      have r := reg_2cbs_p (p1 := pCs) (p2 := pSb) (outPtr := outPtr) (by fperm hm1); fperm r
    refine ⟨cCs3.len, load_cbs_len_ro (p := pCs) (by fperm hm1), ?_⟩
    cases cs3 with
    | cons bR rR =>
      have hNe0 : (cCs3.len != 0#64) = true := bv64_bne0_cons (by have := certLen.isLt; omega)
      have h03 : derGetTlv24 cs2 0x03 = some (sbBs, bR :: rR) := hD4
      exact ⟨fun _ => hFail m1 hm1Reg (by simp [h03]),
        fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
    | nil =>
      have hEq0 : (cCs3.len != 0#64) = false := by simp [cCs3]
      refine ⟨fun ht => absurd (hEq0.symm.trans ht) (by decide), fun _ => ?_⟩
      have hD4' : derGetTlv24 cs2 0x03 = some (sbBs, []) := hD4
      have hSbFit : sbBs.length < 2 ^ 64 := by have := certLen.isLt; omega
      have hSbLen : sbBs.length = cSb.len.toNat := mkCbs_len hSbFit
      have hSbBr : BytesReadable ro m1 cSb.data sbBs :=
        bytesReadable_of_frame (by fperm hm1 : (_ ⋆ R) m1) hfbSb
      refine wpRoInd_call_is_valid_bitstring24 hBs hpSbNe hSbLen (by fperm hm1) hSbBr ?_
      cases hBsOk : derBitstringValid24 sbBs with
      | false =>
        exact wpRoInd_jnz_ne0_0 (hFail m1 hm1Reg (by simp [hD4', hBsOk]))
      | true =>
        refine wpRoInd_jnz_ne0_1 ?_
        have hSbPos : 0 < sbBs.length := by cases sbBs <;> simp [derBitstringValid24] at hBsOk ⊢
        have hLd0 := load_byte_of_bytesReadable hSbBr (i := 0) hSbPos hSbFit
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hLd0
        refine ⟨cSb.data, load_cbs_data_ro (p := pSb) (by fperm hm1),
          (sbBs[0]'hSbPos).toBitVec, by
            dsimp only [Arg.val, lift2, i64]; rw [Base.bv64_signExtend_zero, BitVec.add_zero]
            exact hLd0, ?_⟩
        have hGet0 : sbBs.getD 0 1 = sbBs[0]'hSbPos := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hSbPos]
        by_cases hsb0 : sbBs[0]'hSbPos ≠ 0
        · have hNe0 : (BitVec.setWidth 32 (sbBs[0]'hSbPos).toBitVec != 0#32) = true := by
            rw [bne_iff_ne]; intro heq; exact hsb0 ((bv8_zext32_eq_iff _ 0).mp heq)
          have hNeB : (sbBs.getD 0 1 != 0) = true := by rw [hGet0]; exact bne_iff_ne.mpr hsb0
          exact ⟨fun _ => hFail m1 hm1Reg (by
              simp only [hD4', hBsOk, hNeB, Bool.not_true, Bool.false_or, Bool.true_or]),
            fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
        have hsb0Eq : sbBs[0]'hSbPos = 0 := Classical.not_not.mp hsb0
        have hEqSb0 : (BitVec.setWidth 32 (sbBs[0]'hSbPos).toBitVec != 0#32) = false := by
          rw [hsb0Eq]; rfl
        refine ⟨fun ht => absurd (hEqSb0.symm.trans ht) (by decide), fun _ => ?_⟩
        refine ⟨cSb.len, load_cbs_len_ro (p := pSb) (by fperm hm1), ?_⟩
        let sigRaw := sbBs.drop 1
        let sigOff := certDer.length - sigRaw.length
        have hRawLen : sigRaw.length = sbBs.length - 1 := List.length_drop
        have hSrlBv : cSb.len - 1#64 = BitVec.ofNat 64 sigRaw.length := by
          rw [hRawLen]; exact bv64_sub_ofNat hSbLen rfl (by omega)
        refine wpRoInd_join_group
          (fun () mJ => m1 = mJ ∧ sigLenOkWebPki sigAlg sigRaw.length = true) ?_ ?_
        · rintro _ ⟨⟩ mJ ⟨rfl, hSloT⟩
          have hRawLe : sigRaw.length ≤ certDer.length := by omega
          have hSoffBv : certLen - (cSb.len - 1#64) = BitVec.ofNat 64 sigOff := by
            rw [hSrlBv]
            exact bv64_sub_ofNat hCertLen (by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
              (by omega : sigRaw.length < 2 ^ 64)]) hRawLe
          have hSigGeEnd : tbsEnd ≤ sigOff := by
            have : (cs2.length - (sbBs.length + 0)) + sbBs.length + 0 = cs2.length := by
              simpa using hsum4
            omega
          have hLtEndF : (certLen - (cSb.len - 1#64)).ult tbsEndVal = false := by
            rw [hSoffBv, hTbsEndBv, bv64_ult_ofNat (by have := certLen.isLt; omega)
              (by have := certLen.isLt; omega)]; simp [show ¬(sigOff < tbsEnd) by omega]
          refine ⟨fun ht => absurd (hLtEndF.symm.trans ht) (by decide), fun _ => ?_⟩
          refine ⟨cSb.data, load_cbs_data_ro (p := pSb) (by fperm hm1), ?_⟩
          have hPtrEq : cSb.data + BitVec.signExtend 64 1#32 =
              certPtr + (certLen - (cSb.len - 1#64)) := by
            rw [Base.bv64_signExtend_one, hSoffBv,
              show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl]
            dsimp only [cSb, sbOff]; rw [ptr_add_ofNat_assoc]; congr 2
            simp only [List.length_nil, Nat.sub_zero]; omega
          have hPtrNeF : (cSb.data + BitVec.signExtend 64 1#32 !=
              certPtr + (certLen - (cSb.len - 1#64))) = false := by
            rw [hPtrEq]; exact bne_self_eq_false _
          refine ⟨fun ht => absurd (hPtrNeF.symm.trans ht) (by decide), fun _ => ?_⟩
          let out1 := out0.set_sig_off (BitVec.ofNat 64 sigOff)
          let out2 := out1.set_sig_len (BitVec.ofNat 64 sigRaw.length)
          obtain ⟨hs1, hm2⟩ := parsed_store_i64 (off := 16) (BitVec.ofNat 64 sigOff) (by decide)
            (by fperm hm1 : (Eq (out0.At outPtr) ⋆ (Eq (cCs3.At pCs) ⋆ Eq (cSb.At pSb) ⋆
              Rest ⋆ R)) m1)
          rw [out0.set_sig_off_toBytes] at hm2
          obtain ⟨hs2, hm3⟩ := parsed_store_i64 (off := 24) (BitVec.ofNat 64 sigRaw.length)
            (by decide) hm2
          rw [out1.set_sig_len_toBytes] at hm3
          have hs1' : storeOk m1 i64 (outPtr + 16#64) := hs1
          refine ⟨hs1', ?_⟩
          let m2 := storeMem m1 i64 (outPtr + 16#64) (BitVec.ofNat 64 sigOff)
          change wpRoInd ro Γ Ψ Q X _ (storeMem m1 i64 (outPtr + 16#64)
            (certLen - (cSb.len - 1#64)))
          rw [hSoffBv]
          refine ⟨hs2, ?_⟩
          change wpRoInd ro Γ Ψ Q X next (storeMem m2 i64 (outPtr + 24#64) (cSb.len - 1#64))
          rw [hSrlBv]
          have hSigSliceEq : (certDer.drop sigOff).take sigRaw.length = sigRaw := by
            have h1 := slice_of_suffix hCs2Drop hsbS (d := certDer.length - sbBs.length)
              (by simp only [List.length_nil, Nat.sub_zero]; omega)
            exact slice_of_take h1 (b := 1) (c := sigRaw.length)
              (by rw [List.take_of_length_le (by rw [List.length_drop]; omega)])
              (by omega) (by omega)
          have hm3R : (region pCs 16 ⋆ region pSb 16 ⋆ Eq (out2.At outPtr) ⋆ Rest ⋆ R)
              (storeMem m2 i64 (outPtr + 24#64) (BitVec.ofNat 64 sigRaw.length)) := by
            have r1 := cbs_At_to_region (p := pCs) (by fperm hm3)
            have r2 := cbs_At_to_region (p := pSb) (by fperm r1); fperm r2
          exact hNext sbBs _ hD4' hBsOk (hGet0.trans hsb0Eq) hSloT
            (by change certDer.length - sigRaw.length + sigRaw.length ≤ certDer.length; omega)
            hSigSliceEq
            (nullReserved_of_store (nullReserved_of_store hNull1))
            (storeMem_inter_eq_empty_of_disjoint
              (storeMem_inter_eq_empty_of_disjoint hDisj1 hs1') hs2)
            (fun h => storeMem_inter_eq_empty_of_disjoint
              (storeMem_inter_eq_empty_of_disjoint (mem_inter_ro_of_same_dom hdom1 h) hs1') hs2)
            hm3R
        · intro Js hJs
          cases hSa : sigAlg with
          | ed25519 =>
            have hEq1 : (BitVec.setWidth 32 saBv ==
                BitVec.setWidth 32 (BitVec.setWidth 8 1#32)) = true := by rw [hSaBv, hSa]; decide
            refine ⟨fun _ => ?_, fun hf => absurd (hEq1.symm.trans hf) (by decide)⟩
            by_cases h64 : sigRaw.length = 64
            · have hNe64F : (cSb.len - 1#64 != 64#64) = false := by rw [hSrlBv, h64]; decide
              exact ⟨fun ht => absurd (hNe64F.symm.trans ht) (by decide),
                fun _ => hJs () m1 ⟨rfl, by rw [hSa]; simp [sigLenOkWebPki, h64]⟩⟩
            · have hNe64T : (cSb.len - 1#64 != 64#64) = true := by
                rw [hSrlBv, bne_iff_ne]; intro heq; apply h64
                have := congrArg BitVec.toNat heq
                have hlt : sigRaw.length < 2 ^ 64 := by omega
                simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
                exact this
              have hSloF : sigLenOkWebPki .ed25519 (sbBs.drop 1).length = false := by
                simp only [sigLenOkWebPki, beq_eq_false_iff_ne]; exact h64
              exact ⟨fun _ => hFail m1 hm1Reg (by
                  simp only [hD4', hSa, hSloF, Bool.not_false, Bool.or_true]),
                fun hf => absurd (hNe64T.symm.trans hf) (by decide)⟩
          | ecdsaP256 =>
            have hEq1F : (BitVec.setWidth 32 saBv ==
                BitVec.setWidth 32 (BitVec.setWidth 8 1#32)) = false := by rw [hSaBv, hSa]; decide
            refine ⟨fun ht => absurd (hEq1F.symm.trans ht) (by decide), fun _ => ?_⟩
            have hUlt8Eq : (cSb.len - 1#64).ult 8#64 = decide (sigRaw.length < 8) := by
              rw [hSrlBv, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
                bv64_ult_ofNat (by omega) (by decide)]
            by_cases hLt8 : sigRaw.length < 8
            · have hSloF : sigLenOkWebPki .ecdsaP256 (sbBs.drop 1).length = false := by
                simp only [sigLenOkWebPki, Bool.and_eq_false_iff, decide_eq_false_iff_not]
                exact Or.inl (by change ¬(8 ≤ sigRaw.length); omega)
              exact ⟨fun _ => hFail m1 hm1Reg (by
                  simp only [hD4', hSa, hSloF, Bool.not_false, Bool.or_true]),
                fun hf => absurd ((hUlt8Eq.trans (decide_eq_true hLt8)).symm.trans hf) (by decide)⟩
            refine ⟨fun ht => absurd ((hUlt8Eq.trans (decide_eq_false hLt8)).symm.trans ht)
                (by decide), fun _ => ?_⟩
            have hUgt72Eq :
                (72#64 : BitVec 64).ult (cSb.len - 1#64) = decide (72 < sigRaw.length) := by
              rw [hSrlBv, show (72#64 : BitVec 64) = BitVec.ofNat 64 72 from rfl,
                bv64_ult_ofNat (by decide) (by omega)]
            by_cases hGt72 : 72 < sigRaw.length
            · have hSloF : sigLenOkWebPki .ecdsaP256 (sbBs.drop 1).length = false := by
                simp only [sigLenOkWebPki, Bool.and_eq_false_iff, decide_eq_false_iff_not]
                exact Or.inr (by change ¬(sigRaw.length ≤ 72); omega)
              exact ⟨fun _ => hFail m1 hm1Reg (by
                  simp only [hD4', hSa, hSloF, Bool.not_false, Bool.or_true]),
                fun hf => absurd ((hUgt72Eq.trans (decide_eq_true hGt72)).symm.trans hf)
                  (by decide)⟩
            exact ⟨fun ht => absurd ((hUgt72Eq.trans (decide_eq_false hGt72)).symm.trans ht)
                (by decide), fun _ => hJs () m1 ⟨rfl, by rw [hSa]; simp [sigLenOkWebPki]; omega⟩⟩

/-! ## 7. Stage 1: Outer `cert_seq`, `tbs`, & `outer_alg` (`bssl_x509_parse_cert_wp`) -/

private theorem wpRoInd_parse_cert_outer {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {pRoot pCs pTbs pOa outPtr certPtr certLen : BitVec 64}
    {certDer : List UInt8} {out0 : BSSL_X509_PARSED}
    {Rest R : Mem 64 → Prop} {m : Mem 64} {dDone : Cont [i32]}
    {next : Tup Val [i64] → Tup Val [i8] → Expr Val Cont rs}
    (hInit : Γ.Has "bssl_cbs_init" bsslCbsInitSpec)
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hSigAlg : Γ.Has "asym_parse_sig_alg_seq" (asymParseSigAlgSeqSpec ro))
    (hpRootNe : pRoot ≠ 0#64) (hpCsNe : pCs ≠ 0#64) (hpTbsNe : pTbs ≠ 0#64)
    (hpOaNe : pOa ≠ 0#64) (hc0 : certPtr ≠ 0#64)
    (hNull : webPkiNullReserved ro m) (hDisj : m.inter ro.mem = ∅)
    (hCertLen : certDer.length = certLen.toNat) (hGe16 : 16 ≤ certDer.length)
    (hCertNW : certPtr.toNat + certDer.length < 2 ^ 64)
    (hm : (region pRoot 16 ⋆ region pCs 16 ⋆ region pTbs 16 ⋆ region pOa 16 ⋆
      Eq (out0.At outPtr) ⋆ Rest ⋆ R) m)
    (hfb : WebPkiFrameBytesReadable ro m R certPtr certDer)
    (hFail : ∀ m', (region pRoot 16 ⋆ region pCs 16 ⋆ region pTbs 16 ⋆ region pOa 16 ⋆
      region outPtr 200 ⋆ Rest ⋆ R) m' → parseX509CertWebPki certDer = none → dDone (0#32, ()) m')
    (hNext : ∀ (cs tbs0 cs1 outerAlg cs2 : List UInt8) (sigAlg : KeyType) (m' : Mem 64),
      derGetTlv24 certDer 0x30 = some (cs, []) →
      derGetTlv24 cs 0x30 = some (tbs0, cs1) →
      certDer.length - cs.length < certDer.length - cs1.length →
      derGetTlv24 cs1 0x30 = some (outerAlg, cs2) →
      parseSigAlgSeq outerAlg = some sigAlg →
      let tbsOff := certDer.length - cs.length
      let tbsEnd := certDer.length - cs1.length
      let out1 := ((out0.set_tbs_off (BitVec.ofNat 64 tbsOff)).set_tbs_len
        (BitVec.ofNat 64 (tbsEnd - tbsOff))).set_sig_alg (keyTypeCode sigAlg)
      tbsEnd ≤ certDer.length → tbs0.length ≤ tbsEnd →
      cs2.length ≤ certDer.length - tbsEnd →
      tbs0 = (certDer.drop (tbsEnd - tbs0.length)).take tbs0.length →
      cs2 = certDer.drop (certDer.length - cs2.length) →
      webPkiNullReserved ro m' → m'.inter ro.mem = ∅ →
      (region pRoot 16 ⋆
       Eq ((mkCbs certPtr (certDer.length - cs2.length) cs2.length).At pCs) ⋆
       Eq ((mkCbs certPtr (tbsEnd - tbs0.length) tbs0.length).At pTbs) ⋆
       Eq ((mkCbs certPtr (certDer.length - cs2.length - outerAlg.length) outerAlg.length).At pOa) ⋆
       Eq (out1.At outPtr) ⋆ Rest ⋆ R) m' →
      WebPkiFrameBytesReadable ro m' R
        (certPtr + BitVec.ofNat 64 (certDer.length - cs2.length)) cs2 →
      WebPkiFrameBytesReadable ro m' R
        (certPtr + BitVec.ofNat 64 (tbsEnd - tbs0.length)) tbs0 →
      WebPkiFrameBytesReadable ro m' R
        (certPtr + BitVec.ofNat 64 (certDer.length - cs2.length - outerAlg.length)) outerAlg →
      wpRoInd ro Γ Ψ Q X (next (BitVec.ofNat 64 tbsEnd, ())
        (keyTypeCode sigAlg, ())) m') :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i64, i64]) (bs := []) "bssl_cbs_init"
         (Arg.var pRoot, Arg.var certPtr, Arg.var certLen, ()) fun _ =>
       eDerJnz pRoot 48#32 pCs
         (eLoadOff pRoot 8#64 fun rl =>
          eCmp64 .ne (Arg.var rl) (Arg.imm 0#64) fun rn0 =>
          .jnz (Arg.var rn0.fst) (.jump dDone (Arg.imm 0#32, ()))
            (eLoadOff pCs 8#64 fun cl =>
             eCmp64 .ugt (Arg.var cl) (Arg.var certLen) fun cgt =>
             .jnz (Arg.var cgt.fst) (.jump dDone (Arg.imm 0#32, ()))
               (eLoadOff pCs 8#64 fun cl2 =>
                eSub64 (Arg.var certLen) (Arg.var cl2) fun toff =>
                eDerJnz pCs 48#32 pTbs
                  (eLoadOff pCs 8#64 fun cl3 =>
                   eSub64 (Arg.var certLen) (Arg.var cl3) fun tend =>
                   eCmp64 .ule (Arg.var tend.fst) (Arg.var toff.fst) fun le0 =>
                   .jnz (Arg.var le0.fst) (.jump dDone (Arg.imm 0#32, ()))
                     (.store (t := i64) (Arg.var toff.fst) (Arg.var outPtr)
                      (eSub64 (Arg.var tend.fst) (Arg.var toff.fst) fun tlen =>
                       eAdd64 (Arg.var outPtr) (Arg.imm 8#64) fun op1 =>
                       .store (t := i64) (Arg.var tlen.fst) (Arg.var op1.fst)
                       (eDerJnz pCs 48#32 pOa
                          (.call (as := [i64]) (bs := [i8]) "asym_parse_sig_alg_seq"
                             (Arg.var pOa, ()) fun sa =>
                           eTrunc8 0#32 fun z0 => eZext32 (Arg.var sa.fst) fun w1 =>
                           eZext32 (Arg.var z0.fst) fun w2 =>
                           eCmp32 .eq (Arg.var w1.fst) (Arg.var w2.fst) fun eq0 =>
                           .jnz (Arg.var eq0.fst) (.jump dDone (Arg.imm 0#32, ()))
                             (eAdd64 (Arg.var outPtr) (Arg.imm 93#64) fun op2 =>
                              .store (t := i8) (Arg.var sa.fst) (Arg.var op2.fst) (next tend sa)))
                          (.jump dDone (Arg.imm 0#32, ()))))))
                  (.jump dDone (Arg.imm 0#32, ())))))
         (.jump dDone (Arg.imm 0#32, ()))) m := by
  have hGe16F : decide (certDer.length < 16) = false := by simp; omega
  refine wpRoInd_call_cbs_init hInit (by fperm hm) fun m1 hm1 hdom1 => ?_
  have hNull1 := nullReserved_of_same_dom hdom1 hNull
  have hDisj1 : m1.inter ro.mem = ∅ := mem_inter_ro_of_same_dom hdom1 hDisj
  have hfb1 := frameBytesReadable_ro_inter hfb (mem_inter_ro_of_same_dom hdom1)
  have hm1C : (Eq ((mkCbs certPtr (certDer.length - certDer.length) certDer.length).At pRoot) ⋆
      region pCs 16 ⋆ (region pTbs 16 ⋆ region pOa 16 ⋆ Eq (out0.At outPtr) ⋆ Rest) ⋆ R) m1 := by
    have hL : BitVec.ofNat 64 certDer.length = certLen := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hCertLen ▸ certLen.isLt), hCertLen])
    dsimp only [mkCbs]
    rw [Nat.sub_self, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hL]; fperm hm1
  have hfb1' : WebPkiFrameBytesReadable ro m1 R
      (certPtr + BitVec.ofNat 64 (certDer.length - certDer.length)) certDer := by
    rw [Nat.sub_self, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hfb1
  refine wpRoInd_call_der24_sub_jnz hDer hpRootNe hpCsNe hc0 hNull1 hDisj1 hCertNW
    (endOff := certDer.length) (Nat.le_refl _) (Nat.le_refl _) hm1C hfb1' ?_ ?_
  · intro hN; have h30 : derGetTlv24 certDer 0x30 = none := hN
    exact hFail m1
      (by have r := reg_1cbs_p (p1 := pRoot) (outPtr := outPtr) (by fperm hm1); fperm r)
      (by unfold parseX509CertWebPki; simp [hGe16F, h30])
  · intro cs rRem m2 hD1 hsum1 hHdr1 _ hcsS _ hm2 _ hNull2 hDisj2 _ hfbCs
    let cRoot' := mkCbs certPtr (certDer.length - rRem.length) rRem.length
    let cCs := mkCbs certPtr (certDer.length - rRem.length - cs.length) cs.length
    refine ⟨cRoot'.len, load_cbs_len_ro (p := pRoot) (by fperm hm2), ?_⟩
    cases rRem with
    | cons bR rR =>
      have hNe0 : (cRoot'.len != 0#64) = true := bv64_bne0_cons (by have := certLen.isLt; omega)
      have h30 : derGetTlv24 certDer 0x30 = some (cs, bR :: rR) := hD1
      exact ⟨fun _ => hFail m2 (by
          have r := reg_2cbs_p (p1 := pRoot) (p2 := pCs) (outPtr := outPtr) (by fperm hm2); fperm r)
          (by unfold parseX509CertWebPki; simp [hGe16F, h30]),
        fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
    | nil =>
      have hEq0 : (cRoot'.len != 0#64) = false := by simp [cRoot']
      refine ⟨fun ht => absurd (hEq0.symm.trans ht) (by decide), fun _ => ?_⟩
      have hD1' : derGetTlv24 certDer 0x30 = some (cs, []) := hD1
      have hCsLe : cs.length ≤ certDer.length := by
        have := hsum1; simp only [List.length_nil, Nat.add_zero] at this; omega
      have hCsLen : cs.length = cCs.len.toNat := mkCbs_len (by have := certLen.isLt; omega)
      refine ⟨cCs.len, load_cbs_len_ro (p := pCs) (by fperm hm2), ?_⟩
      have hNotGt : certLen.ult cCs.len = false := by
        simp only [BitVec.ult, ← hCsLen, ← hCertLen, decide_eq_false_iff_not]; omega
      refine ⟨fun ht => absurd (hNotGt.symm.trans ht) (by decide), fun _ => ?_⟩
      refine ⟨cCs.len, load_cbs_len_ro (p := pCs) (by fperm hm2), ?_⟩
      let tbsOff := certDer.length - cs.length
      have hTbsOffBv : certLen - cCs.len = BitVec.ofNat 64 tbsOff :=
        bv64_sub_ofNat hCertLen hCsLen hCsLe
      have hm2Cs : (Eq ((mkCbs certPtr (certDer.length - cs.length) cs.length).At pCs) ⋆
          region pTbs 16 ⋆ (region pRoot 16 ⋆ region pOa 16 ⋆ Eq (out0.At outPtr) ⋆ Rest) ⋆ R)
          m2 := by
        have r1 := cbs_At_to_region (p := pRoot) (by fperm hm2)
        simp only [List.length_nil, Nat.sub_zero] at r1; fperm r1
      have hfbCs' : WebPkiFrameBytesReadable ro m2 R
          (certPtr + BitVec.ofNat 64 (certDer.length - cs.length)) cs := by
        simpa only [List.length_nil, Nat.sub_zero] using hfbCs
      refine wpRoInd_let_sub64 ?_
      refine wpRoInd_call_der24_sub_jnz hDer hpCsNe hpTbsNe hc0 hNull2 hDisj2 hCertNW
        (endOff := certDer.length) (Nat.le_refl _) hCsLe hm2Cs hfbCs' ?_ ?_
      · intro hN; have h30 : derGetTlv24 cs 0x30 = none := hN
        exact hFail m2 (by
            have r := reg_1cbs_p (p1 := pCs) (outPtr := outPtr) (by fperm hm2Cs); fperm r)
          (by unfold parseX509CertWebPki; simp [hGe16F, hD1', h30])
      · intro tbs0 cs1 m3 hD2 hsum2 hHdr2 _ htbs0S hcs1D hm3 _ hNull3 hDisj3 hfbCs1 hfbTbs0
        let tbsEnd := certDer.length - cs1.length
        let cCs1 := mkCbs certPtr tbsEnd cs1.length
        let cTbs0 := mkCbs certPtr (tbsEnd - tbs0.length) tbs0.length
        have hD2' : derGetTlv24 cs 0x30 = some (tbs0, cs1) := hD2
        have hEndGt : tbsOff < tbsEnd := by dsimp only [tbsOff, tbsEnd]; omega
        refine ⟨cCs1.len, load_cbs_len_ro (p := pCs) (by fperm hm3), ?_⟩
        have hCs1Len : cs1.length = cCs1.len.toNat := mkCbs_len (by have := certLen.isLt; omega)
        have hTbsEndBv : certLen - cCs1.len = BitVec.ofNat 64 tbsEnd :=
          bv64_sub_ofNat hCertLen hCs1Len (by omega)
        have hLeF : (certLen - cCs1.len).ule (certLen - cCs.len) = false := by
          rw [hTbsEndBv, hTbsOffBv]
          simp only [BitVec.ule, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by have := certLen.isLt; omega : tbsEnd < 2 ^ 64),
            Nat.mod_eq_of_lt (by have := certLen.isLt; omega : tbsOff < 2 ^ 64),
            decide_eq_false_iff_not]; omega
        refine ⟨fun ht => absurd (hLeF.symm.trans ht) (by decide), fun _ => ?_⟩
        have hTbsLenBv : (certLen - cCs1.len) - BitVec.ofNat 64 tbsOff =
            BitVec.ofNat 64 (tbsEnd - tbsOff) := by
          rw [hTbsEndBv]
          exact bv64_sub_ofNat (by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
              (by have := certLen.isLt; omega : tbsEnd < 2 ^ 64)])
            (by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
              (by have := certLen.isLt; omega : tbsOff < 2 ^ 64)]) (by omega)
        let outA := out0.set_tbs_off (BitVec.ofNat 64 tbsOff)
        let outB := outA.set_tbs_len (BitVec.ofNat 64 (tbsEnd - tbsOff))
        obtain ⟨hsA, hmA⟩ := parsed_store_i64 (off := 0) (BitVec.ofNat 64 tbsOff) (by decide)
          (by fperm hm3 : (Eq (out0.At outPtr) ⋆ (Eq (cCs1.At pCs) ⋆ Eq (cTbs0.At pTbs) ⋆
            region pRoot 16 ⋆ region pOa 16 ⋆ Rest ⋆ R)) m3)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hsA hmA
        simp only [List.take_zero, List.nil_append, out0.set_tbs_off_toBytes] at hmA
        obtain ⟨hsB, hmB⟩ := parsed_store_i64 (off := 8) (BitVec.ofNat 64 (tbsEnd - tbsOff))
          (by decide) hmA
        rw [outA.set_tbs_len_toBytes] at hmB
        refine ⟨hsA, ?_⟩
        change wpRoInd ro Γ Ψ Q X _ (storeMem m3 i64 outPtr (certLen - cCs.len))
        rw [hTbsOffBv]
        refine ⟨hsB, ?_⟩
        let m4 := storeMem (storeMem m3 i64 outPtr (BitVec.ofNat 64 tbsOff)) i64 (outPtr + 8#64)
          (BitVec.ofNat 64 (tbsEnd - tbsOff))
        change wpRoInd ro Γ Ψ Q X _ (storeMem (storeMem m3 i64 outPtr (BitVec.ofNat 64 tbsOff))
          i64 (outPtr + 8#64) ((certLen - cCs1.len) - BitVec.ofNat 64 tbsOff))
        rw [hTbsLenBv]
        have hDisj34 : m3.inter ro.mem = ∅ → m4.inter ro.mem = ∅ := fun h =>
          storeMem_inter_eq_empty_of_disjoint (storeMem_inter_eq_empty_of_disjoint h hsA) hsB
        have hNull4 : webPkiNullReserved ro m4 :=
          nullReserved_of_store (nullReserved_of_store hNull3)
        have hfbCs14 : WebPkiFrameBytesReadable ro m4 R cCs1.data cs1 :=
          frameBytesReadable_ro_inter hfbCs1 hDisj34
        have hfbTbs04 : WebPkiFrameBytesReadable ro m4 R cTbs0.data tbs0 :=
          frameBytesReadable_ro_inter hfbTbs0 hDisj34
        refine wpRoInd_call_der24_sub_jnz hDer hpCsNe hpOaNe hc0 hNull4 (hDisj34 hDisj3) hCertNW
          (endOff := certDer.length) (Nat.le_refl _) (by omega)
          (Rest := Eq (cTbs0.At pTbs) ⋆ region pRoot 16 ⋆ Eq (outB.At outPtr) ⋆ Rest)
          (by fperm hmB) hfbCs14 ?_ ?_
        · intro hN; have h30 : derGetTlv24 cs1 0x30 = none := hN
          exact hFail m4 (by
              have r := reg_2cbs_p (p1 := pCs) (p2 := pTbs) (outPtr := outPtr) (by fperm hmB)
              fperm r) (by unfold parseX509CertWebPki; simp [hGe16F, hD1', hD2', h30])
        · intro oaBs cs2 m5 hD3 hsum3 _ _ _ hcs2D hm5 hdom45 hNull5 hDisj5 hfbCs2 hfbOa
          let cCs2 := mkCbs certPtr (certDer.length - cs2.length) cs2.length
          let oaOff := certDer.length - cs2.length - oaBs.length
          let cOa := mkCbs certPtr oaOff oaBs.length
          have hD3' : derGetTlv24 cs1 0x30 = some (oaBs, cs2) := hD3
          have hOaNe := ptr_add_ne_zero hc0 hCertNW (off := oaOff) (by omega)
          have hOaLen : oaBs.length = cOa.len.toNat := mkCbs_len (by have := certLen.isLt; omega)
          have hOaBr : BytesReadable ro m5 cOa.data oaBs :=
            bytesReadable_of_frame (by fperm hm5 : (_ ⋆ R) m5) hfbOa
          refine wpRoInd_call_has hSigAlg (fun r mv => mv = m5 ∧
              r.1 = keyTypeOptCode (parseSigAlgSeq oaBs)) ?_ ?_
          · dsimp only [asymParseSigAlgSeqSpec, vals, Arg.val]; rw [ite_eq_right hpOaNe]
            refine ⟨hNull5, hDisj5, cOa, Eq (cCs2.At pCs) ⋆ Eq (cTbs0.At pTbs) ⋆
              region pRoot 16 ⋆ Eq (outB.At outPtr) ⋆ Rest ⋆ R, by fperm hm5, ?_⟩
            rw [ite_eq_right hOaNe]; exact ⟨oaBs, hOaLen, hOaBr, rfl, rfl⟩
          · rintro ⟨sa, ⟨⟩⟩ mv ⟨hmv, hsa⟩; subst mv; subst hsa
            cases hSa : parseSigAlgSeq oaBs with
            | none =>
              have hEq0 : (BitVec.setWidth 32 (keyTypeOptCode none) ==
                  BitVec.setWidth 32 (BitVec.setWidth 8 0#32)) = true := by decide
              exact ⟨fun _ => hFail m5 (by
                  have r := reg_3cbs_p (p1 := pCs) (p2 := pTbs) (p3 := pOa) (outPtr := outPtr)
                    (by fperm hm5); fperm r)
                  (by unfold parseX509CertWebPki; simp [hGe16F, hD1', hD2', hD3', hSa]),
                fun hf => absurd (hEq0.symm.trans hf) (by decide)⟩
            | some sigAlg =>
              have hEq0F : (BitVec.setWidth 32 (keyTypeOptCode (some sigAlg)) ==
                  BitVec.setWidth 32 (BitVec.setWidth 8 0#32)) = false := by
                cases sigAlg <;> decide
              refine ⟨fun ht => absurd (hEq0F.symm.trans ht) (by decide), fun _ => ?_⟩
              let outC := outB.set_sig_alg (keyTypeCode sigAlg)
              obtain ⟨hsC, hmC⟩ := parsed_store_i8 (off := 93) (keyTypeCode sigAlg) (by decide)
                (by fperm hm5 : (Eq (outB.At outPtr) ⋆ (Eq (cCs2.At pCs) ⋆ Eq (cTbs0.At pTbs) ⋆
                  Eq (cOa.At pOa) ⋆ region pRoot 16 ⋆ Rest ⋆ R)) m5)
              rw [outB.set_sig_alg_toBytes] at hmC
              refine ⟨hsC, ?_⟩
              have hCsEq : cs = certDer.drop (certDer.length - cs.length) := by
                have h1 := hcsS; simp only [List.length_nil, Nat.sub_self, Nat.sub_zero] at h1
                rwa [List.take_of_length_le (l := certDer.drop (certDer.length - cs.length))
                  (by rw [List.length_drop]; omega)] at h1
              have hTbs0Slice := slice_of_suffix hCsEq htbs0S (d := tbsEnd - tbs0.length)
                (by dsimp only [tbsEnd]; omega)
              have hCs1D := drop_of_drop hCsEq hcs1D (c := certDer.length - cs1.length) (by omega)
              have hCs2Drop := drop_of_drop hCs1D hcs2D (c := certDer.length - cs2.length)
                (by omega)
              let m6 := storeMem m5 i8 (outPtr + 93#64) (keyTypeCode sigAlg)
              have hDisj56 : m5.inter ro.mem = ∅ → m6.inter ro.mem = ∅ := fun h =>
                storeMem_inter_eq_empty_of_disjoint h hsC
              change wpRoInd ro Γ Ψ Q X (next (certLen - cCs1.len, ())
                (keyTypeCode sigAlg, ())) m6
              rw [hTbsEndBv]
              exact hNext cs tbs0 cs1 oaBs cs2 sigAlg m6 hD1' hD2' hEndGt hD3' hSa
                (by omega) (by omega) (by omega) hTbs0Slice hCs2Drop
                (nullReserved_of_store hNull5) (hDisj56 hDisj5) (by fperm hmC)
                (frameBytesReadable_ro_inter hfbCs2 hDisj56)
                (frameBytesReadable_ro_inter hfbTbs04
                  (fun h => hDisj56 (mem_inter_ro_of_same_dom hdom45 h)))
                (frameBytesReadable_ro_inter hfbOa hDisj56)

/-- Canonical FrameCalc V2.9 WP proof for `bssl_x509_parse_cert`. -/
public theorem bssl_x509_parse_cert_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hInit : Γ.Has "bssl_cbs_init" bsslCbsInitSpec)
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hSigAlg : Γ.Has "asym_parse_sig_alg_seq" (asymParseSigAlgSeqSpec ro))
    (hBs : Γ.Has "asym_is_valid_bitstring" (asymIsValidBitstringSpec ro))
    (hInt : Γ.Has "asym_is_valid_der_integer" (asymIsValidDerIntegerSpec ro))
    (hEq : Γ.Has "bssl_ct_memeq" (bsslCtMemeqSpec ro))
    (hName : Γ.Has "asym_check_der_name" (asymCheckDerNameSpec ro))
    (hTime : Γ.Has "asym_check_der_time" (asymCheckDerTimeSpec ro))
    (hLe : Γ.Has "asym_time14_le" (asymTime14LeSpec ro))
    (hSpki : Γ.Has "asym_parse_spki_mixed" (asymParseSpkiMixedSpec ro))
    (hExt : Γ.Has "asym_parse_v3_extensions" (asymParseV3ExtensionsSpec ro)) :
    ∀ a m Q X, bsslX509ParseCertSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_x509_parse_cert_body a m Q X := by
  rintro ⟨certPtr, certLen, outPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_x509_parse_cert_body; dsimp only []
  dsimp only [bsslX509ParseCertSpec] at hspec
  by_cases hc0 : certPtr = 0#64
  · subst hc0; rw [ite_eq_left (Or.inl rfl)] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hc0 ?_
  by_cases ho0 : outPtr = 0#64
  · subst ho0; rw [ite_eq_left (Or.inr (Or.inl rfl))] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne ho0 ?_
  by_cases hl16 : certLen.ult 16#64 = true
  · rw [ite_eq_left (Or.inr (Or.inr hl16))] at hspec
    exact ⟨fun _ => hspec, fun hf => absurd (hl16.symm.trans hf) (by decide)⟩
  have hl16F : certLen.ult 16#64 = false := Bool.eq_false_iff.mpr hl16
  refine ⟨fun ht => absurd (hl16F.symm.trans ht) (by decide), fun _ => ?_⟩
  rw [ite_eq_right (by intro h; rcases h with h | h | h
                       · exact hc0 h
                       · exact ho0 h
                       · exact hl16 h)] at hspec
  obtain ⟨hNull0, hDisj0, hOutOffNe, certDer, R, hCertLen, hCertNW, hmOut, hfb0, hMatch⟩ := hspec
  have hGe16 : 16 ≤ certDer.length := by
    simp only [BitVec.ult, ← hCertLen, show (16#64 : BitVec 64).toNat = 16 from rfl,
      decide_eq_false_iff_not] at hl16F; omega
  refine wpRoInd_call_memzero hZero hmOut fun m0 hm0 hdom0 => ?_
  have hNull0' := nullReserved_of_same_dom hdom0 hNull0
  have hDisj0' : m0.inter ro.mem = ∅ := mem_inter_ro_of_same_dom hdom0 hDisj0
  have hfb0' := frameBytesReadable_ro_inter hfb0 (mem_inter_ro_of_same_dom hdom0)
  have hm0P : (Eq (parsedZero.At outPtr) ⋆ R) m0 := by
    dsimp only [BSSL_X509_PARSED.At]; rw [parsedZero_toBytes]; exact hm0
  refine wpRoInd_sa_cbs_zero (H := Eq m0) rfl fun pRoot m1 hm1 hDisj1 hNull1 dRoot hdRoot => ?_
  obtain ⟨hNull1', hpRootNe⟩ := hNull1 hNull0'
  refine wpRoInd_sa_cbs_zero (H := Eq m1) rfl fun pCs m2 hm2 hDisj2 hNull2 dCs hdCs => ?_
  obtain ⟨hNull2', hpCsNe⟩ := hNull2 hNull1'
  refine wpRoInd_sa_cbs_zero (H := Eq m2) rfl fun pTbs m3 hm3 hDisj3 hNull3 dTbs hdTbs => ?_
  obtain ⟨hNull3', hpTbsNe⟩ := hNull3 hNull2'
  refine wpRoInd_sa_cbs_zero (H := Eq m3) rfl fun pOa m4 hm4 hDisj4 hNull4 dOa hdOa => ?_
  obtain ⟨hNull4', hpOaNe⟩ := hNull4 hNull3'
  refine wpRoInd_sa_cbs_zero (H := Eq m4) rfl fun pSb m5 hm5 hDisj5 hNull5 dSb hdSb => ?_
  obtain ⟨hNull5', hpSbNe⟩ := hNull5 hNull4'
  have h5s : (region pRoot 16 ⋆ region pCs 16 ⋆ region pTbs 16 ⋆ region pOa 16 ⋆
      Eq (parsedZero.At outPtr) ⋆ region pSb 16 ⋆ R) m5 := by
    have h1 := sep_subst_eq_l (by fperm hm1) hm0P; have h2 := sep_subst_eq_l (by fperm hm2) h1
    have h3 := sep_subst_eq_l (by fperm hm3) h2; have h4 := sep_subst_eq_l (by fperm hm4) h3
    have h5 := sep_subst_eq_l (by fperm hm5) h4; fperm h5
  have hDisj5All : m0.inter ro.mem = ∅ → m5.inter ro.mem = ∅ := fun h =>
    hDisj5 (hDisj4 (hDisj3 (hDisj2 (hDisj1 h))))
  have hUnw5 : ∀ (rc : BitVec 32) (H' : Mem 64 → Prop) (mF : Mem 64),
      (region pRoot 16 ⋆ region pCs 16 ⋆ region pTbs 16 ⋆ region pOa 16 ⋆ region pSb 16 ⋆ H') mF →
      (∀ m', H' m' → Q (rc, ()) m') → dSb (rc, ()) mF := fun rc H' mF hmF hq =>
    hdSb (rc, ()) mF (region pRoot 16 ⋆ region pCs 16 ⋆ region pTbs 16 ⋆ region pOa 16 ⋆ H')
      (by fperm hmF) fun _ u1 =>
    hdOa (rc, ()) _ (region pRoot 16 ⋆ region pCs 16 ⋆ region pTbs 16 ⋆ H')
      (by fperm u1) fun _ u2 =>
    hdTbs (rc, ()) _ (region pRoot 16 ⋆ region pCs 16 ⋆ H') (by fperm u2) fun _ u3 =>
    hdCs (rc, ()) _ (region pRoot 16 ⋆ H') (by fperm u3) fun _ u4 =>
    hdRoot (rc, ()) _ H' (by fperm u4) hq
  have hFailAll : ∀ mF, (region pRoot 16 ⋆ region pCs 16 ⋆ region pTbs 16 ⋆ region pOa 16 ⋆
      region pSb 16 ⋆ region outPtr 200 ⋆ R) mF →
      parseX509CertWebPki certDer = none → dSb (0#32, ()) mF := fun mF hmF hN => by
    rw [hN] at hMatch; exact hUnw5 0#32 (region outPtr 200 ⋆ R) mF (by fperm hmF) hMatch
  -- Stage 1: outer cert_seq, tbs, outer_alg
  refine wpRoInd_parse_cert_outer hInit hDer hSigAlg hpRootNe hpCsNe hpTbsNe hpOaNe hc0
    hNull5' (hDisj5All hDisj0') hCertLen hGe16 hCertNW h5s
    (frameBytesReadable_ro_inter hfb0' hDisj5All)
    (fun mF hmF hN => hFailAll mF (by fperm hmF) hN)
    fun cs tbs0 cs1 oaBs cs2 sigAlg m6 hD1 hD2 hEndGt hD3 hSa hEndLe hTbs0Le hCs2Le
      hTbs0S hCs2D hNull6 hDisj6 hm6 hfbCs2 hfbTbs0 hfbOa => ?_
  let tbsOff := certDer.length - cs.length
  let tbsEnd := certDer.length - cs1.length
  let out1 := ((parsedZero.set_tbs_off (BitVec.ofNat 64 tbsOff)).set_tbs_len
    (BitVec.ofNat 64 (tbsEnd - tbsOff))).set_sig_alg (keyTypeCode sigAlg)
  -- Stage 2: sig_bits
  refine wpRoInd_parse_cert_sigbits hDer hBs hpCsNe hpSbNe hc0 hNull6 hDisj6 hCertLen hCertNW
    hEndLe hCs2Le rfl rfl hCs2D
    (Rest := region pRoot 16 ⋆
      Eq ((mkCbs certPtr (tbsEnd - tbs0.length) tbs0.length).At pTbs) ⋆
      Eq ((mkCbs certPtr (certDer.length - cs2.length - oaBs.length) oaBs.length).At pOa))
    (by fperm hm6) hfbCs2 ?_ ?_
  · intro mF hmF hBad
    refine hFailAll mF (by have r1 := cbs_At_to_region (p := pTbs) (by fperm hmF)
                           have r2 := cbs_At_to_region (p := pOa) (by fperm r1); fperm r2) ?_
    unfold parseX509CertWebPki
    have h1 : ¬(certDer.length < 16) := by omega
    have h2 : ¬(certDer.length - cs1.length ≤ certDer.length - cs.length) := by omega
    simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte, hD1, hD2, hD3, hSa]
    cases h4 : derGetTlv24 cs2 0x03 with
    | none => rfl
    | some p4 =>
      rcases p4 with ⟨sb, r4⟩; cases r4 with
      | cons _ _ => rfl
      | nil =>
        rw [h4] at hBad; dsimp only at hBad ⊢
        by_cases hb : (!derBitstringValid24 sb || sb.getD 0 1 != 0) = true
        · simp only [hb, ↓reduceIte]
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at hBad ⊢
          cases sigAlg <;> simp only [sigLenOkWebPki] at hBad <;> simp only [hBad, ↓reduceIte]
  · intro sigBits m7 hD4 hBsOk hSb0 hSlo hSigB hSigS hNull7 hDisj7 hdom67 hm7
    have hParseEq := parseX509CertWebPki_after_sig hGe16 hD1 hD2 hEndGt hD3 hSa hD4 hBsOk hSb0 hSlo
    let sigRaw := sigBits.drop 1
    let sigOff := certDer.length - sigRaw.length
    let out2 := (out1.set_sig_off (BitVec.ofNat 64 sigOff)).set_sig_len
      (BitVec.ofNat 64 sigRaw.length)
    let cOa := mkCbs certPtr (certDer.length - cs2.length - oaBs.length) oaBs.length
    have hOaLen : oaBs.length = cOa.len.toNat := by
      have h1 := (derGetTlv24_some_slice hD1).2.1; have h2 := (derGetTlv24_some_slice hD2).2.1
      have h3 := (derGetTlv24_some_slice hD3).2.1
      exact mkCbs_len (by have := certLen.isLt; omega)
    have hfbTbs07 := frameBytesReadable_ro_inter hfbTbs0 hdom67
    have hfbOa7 := frameBytesReadable_ro_inter hfbOa hdom67
    let RestTbs : Mem 64 → Prop := region pRoot 16 ⋆ region pCs 16 ⋆ region pSb 16
    -- Stage 3 (version) joining into Stage 4 (serial, inner_alg, issuer) -> Stage 5 -> Stage 6
    refine wpRoInd_let_trunc32_8 ?_
    refine wpRoInd_join_group (fun (vBv, ()) mV =>
        ∃ (ver : Nat) (tbs1 : List UInt8),
          ver ≤ 2 ∧ vBv = BitVec.ofNat 8 ver ∧ tbs1.length ≤ tbs0.length ∧
          tbs1 = tbs0.drop (tbs0.length - tbs1.length) ∧ pcVerStep tbs0 = some (ver, tbs1) ∧
          webPkiNullReserved ro mV ∧ mV.inter ro.mem = ∅ ∧
          (Eq ((mkCbs certPtr (tbsEnd - tbs1.length) tbs1.length).At pTbs) ⋆
           Eq (cOa.At pOa) ⋆ Eq (out2.At outPtr) ⋆ RestTbs ⋆ R) mV ∧
          WebPkiFrameBytesReadable ro mV R
            (certPtr + BitVec.ofNat 64 (tbsEnd - tbs1.length)) tbs1 ∧
          WebPkiFrameBytesReadable ro mV R cOa.data oaBs) ?_ ?_
    · rintro _ ⟨vBv, ⟨⟩⟩ mV ⟨ver, tbs1, hVerLe, hVerBv, hTbs1Le, hTbs1D, hVerS,
        hNullV, hDisjV, hmV, hfbTbs1, hfbOaV⟩
      -- Stage 4: version store, serial, inner_alg, issuer
      refine wpRoInd_parse_cert_serial_alg_iss hDer hInt hEq hName hpTbsNe hc0 hOutOffNe
        hNullV hDisjV hCertNW hEndLe (by omega) hOaLen hmV hfbTbs1 hfbOaV
        (fun mF hmF hSerN => hFailAll mF (by dsimp only [RestTbs] at hmF; fperm hmF)
          (by rw [hParseEq]; unfold pcTbsStep; rw [hVerS]; dsimp only; rw [hSerN]; rfl))
        fun {Q' X' Extra dIa} issBs tbs4 issOff mI hFailI hOkI hIssB hIssGe hTbs4Le hIssS
          hTbs4D hSerEq hNullI hDisjI hmI hfbTbs4 => ?_
      let outIss := (out2.set_version vBv).set_issuer
        { data := certPtr + BitVec.ofNat 64 issOff, len := BitVec.ofNat 64 issBs.length }
      have hVerIss : outIss.version.toNat = ver := by
        change vBv.toNat = ver; rw [hVerBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      -- Stage 5: validity + subject
      refine wpRoInd_parse_cert_val_subj hDer hName hTime hLe hpTbsNe hc0 hOutOffNe
        hNullI hDisjI hCertNW hEndLe (by omega) hmI hfbTbs4
        (fun mF hmF hValN => hFailI mF hmF (by rwa [← hVerIss]))
        fun {Q'' X'' Extra2 dVal} nb14 na14 subjBs tbs6 subjOff hnbL hnaL mS hFailS hOkS
          hSubjB hSubjGe hTbs6Le hSubjS hValEq hNullS hDisjS hmS hfbTbs6 => ?_
      let outSubj := ((outIss.set_not_before
        ⟨nb14.map UInt8.toBitVec, by simp [hnbL]⟩).set_not_after
        ⟨na14.map UInt8.toBitVec, by simp [hnaL]⟩).set_subject
        { data := certPtr + BitVec.ofNat 64 subjOff, len := BitVec.ofNat 64 subjBs.length }
      have hVerSubj : outSubj.version.toNat = ver := hVerIss
      -- Stage 6: spki + v3 extensions
      refine wpRoInd_parse_cert_spki_exts hDer hSpki hExt hpTbsNe hc0 hOutOffNe
        hNullS hDisjS hCertNW hEndLe (by omega)
        (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : ParsedExtsZero outSubj) hmS hfbTbs6
        (fun mF hmF hSpN => hFailS mF hmF hSpN)
        fun kt pk exts out' mF hSpS hFlds hmF => ?_
      refine hOkS out' mF hmF fun m1' hm1' => hOkI out' m1' hm1' fun mOut hmOut' => ?_
      have hValEq' : pcValSubjStep tbs4 ver = (pcSpkiExtStep tbs6 ver).map
          (fun (kt, pk, exts) => (nb14, na14, subjBs, kt, pk, exts)) := by
        change pcValSubjStep tbs4 outIss.version.toNat = _ at hValEq; rwa [hVerIss] at hValEq
      have hSpS' : pcSpkiExtStep tbs6 ver = some (kt, pk, exts) := by rwa [hVerSubj] at hSpS
      have hParseSome : parseX509CertWebPki certDer = some
          { tbsDer := (certDer.drop tbsOff).take (tbsEnd - tbsOff)
            sigAlg, sigRaw, version := ver, issuer := issBs
            notBefore := nb14, notAfter := na14, subject := subjBs
            spkiKeyType := kt, pubkey := pk, exts } := by
        rw [hParseEq]; unfold pcTbsStep; rw [hVerS]; dsimp only
        rw [hSerEq, hValEq', hSpS']; rfl
      rw [hParseSome] at hMatch
      refine hUnw5 1#32 (Eq (out'.At outPtr) ⋆ R) mOut
        (by dsimp only [RestTbs] at hmOut'; fperm hmOut') fun mFinal hmFinal =>
        hMatch mFinal ⟨out', ?_, hmFinal⟩
      rcases hFlds with ⟨pkArr, hPkTake, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
        h14, h15, h16, h17, h18, h19, h20, h21, h22⟩
      have hIssSlice : (certDer.drop issOff).take issBs.length = issBs :=
        slice_of_take hTbs0S (slice_of_suffix hTbs1D hIssS (d := tbs0.length - tbs1.length +
          (issOff - (tbsEnd - tbs1.length))) rfl) (by omega) (by omega)
      have hSubjSlice : (certDer.drop subjOff).take subjBs.length = subjBs :=
        slice_of_take hTbs0S (slice_of_suffix (drop_of_drop hTbs1D hTbs4D
          (c := tbs0.length - tbs4.length) (by omega)) hSubjS (d := tbs0.length - tbs4.length +
          (subjOff - (tbsEnd - tbs4.length))) rfl) (by omega) (by omega)
      have hSigRawLe : sigRaw.length ≤ certDer.length := by
        have h4s := (derGetTlv24_some_slice hD4).2.1
        have hR : sigRaw.length = sigBits.length - 1 := List.length_drop; omega
      have hTbsOffNat := bv64_ofNat_toNat h1 (by have := certLen.isLt; omega)
      have hTbsLenNat := bv64_ofNat_toNat h2 (by have := certLen.isLt; omega)
      have hSigOffNat := bv64_ofNat_toNat h3 (by have := certLen.isLt; omega)
      have hSigLenNat := bv64_ofNat_toNat h4 (by have := certLen.isLt; omega)
      refine ⟨by dsimp only [tbsOff, tbsEnd] at hTbsOffNat hTbsLenNat ⊢; omega,
        by rw [hTbsOffNat, hTbsLenNat],
        by dsimp only [sigOff] at hSigOffNat ⊢; omega,
        by rw [hSigOffNat, hSigLenNat]; exact hSigS,
        fun hEd => by dsimp only at hEd; rw [hEd] at hSlo; exact beq_iff_eq.mp hSlo,
        h8, h9, h7.trans hVerBv,
        by rw [h10]; exact u8_map_of_to nb14, by rw [h11]; exact u8_map_of_to na14,
        by rw [h12]; exact hPkTake, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22,
        issOff, subjOff, by change issOff + issBs.length ≤ certDer.length; omega,
        by rw [h5]; rfl, by rw [h5]; rfl, hIssSlice,
        by change subjOff + subjBs.length ≤ certDer.length; omega,
        by rw [h6]; rfl, by rw [h6]; rfl, hSubjSlice⟩
    · intro Jv hJv
      exact wpRoInd_parse_cert_version hDer hpTbsNe hc0 hNull7 hDisj7 hCertNW hEndLe hTbs0Le
        (Rest := Eq (cOa.At pOa) ⋆ Eq (out2.At outPtr) ⋆ RestTbs) (by fperm hm7) hfbTbs07
        (fun mF hmF _ hVerN => hFailAll mF (by
            have r := reg_1cbs_p (p1 := pOa) (outPtr := outPtr) (by fperm hmF)
            dsimp only [RestTbs] at r; fperm r)
          (by rw [hParseEq]; unfold pcTbsStep; rw [hVerN]; rfl))
        fun ver tbs1 mV hVerLe hTbs1Le hTbs1D hmV hdomV hfbTbs1 hVerS =>
          hJv (BitVec.ofNat 8 ver, ()) mV ⟨ver, tbs1, hVerLe, rfl, hTbs1Le, hTbs1D, hVerS,
            nullReserved_of_same_dom hdomV hNull7, mem_inter_ro_of_same_dom hdomV hDisj7,
            by fperm hmV, hfbTbs1,
            frameBytesReadable_ro_inter hfbOa7 (mem_inter_ro_of_same_dom hdomV)⟩

#assert_std3 bssl_x509_parse_cert_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
