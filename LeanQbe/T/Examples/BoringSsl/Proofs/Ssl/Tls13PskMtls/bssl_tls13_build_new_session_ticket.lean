/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
public import LeanQbe.T.Examples.BoringSsl.Ref.PskMtls
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.Helpers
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
# FrameCalc V2.9 WP Proof of `bssl_tls13_build_new_session_ticket`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
open LeanQbe.T.Examples.BoringSsl.Ref.PskMtls
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
open scoped LeanQbe.T.FC

private theorem buildNstWire_eq (sess : BSSL_SSL_SESSION) (maxEd : BitVec 32)
    (hn : sess.nonce_len.toNat ≤ 16) (ht : sess.ticket_len.toNat ≤ 256) :
    let nlen := sess.nonce_len.toNat
    let tlen := sess.ticket_len.toNat
    let extsLen := if maxEd = 0#32 then 0 else 8
    let bodyLen := 13 + nlen + tlen + extsLen
    let nonce := (c0ArrToByteList sess.nonce).take nlen
    let ticket := (c0ArrToByteList sess.ticket).take tlen
    buildNstWire sess maxEd =
      [4] ++ encodeU24BE bodyLen ++
      encodeU32BE (UInt32.ofBitVec sess.ticket_lifetime) ++
      encodeU32BE (UInt32.ofBitVec sess.ticket_age_add) ++
      [UInt8.ofNat nlen] ++ nonce ++
      encodeU16BE tlen ++ ticket ++
      encodeU16BE extsLen ++
      (if maxEd = 0#32 then []
       else encodeU16BE 0x002a ++ encodeU16BE 4 ++ encodeU32BE (UInt32.ofBitVec maxEd)) := by
  have hnl : ((c0ArrToByteList sess.nonce).take sess.nonce_len.toNat).length =
      sess.nonce_len.toNat :=
    List.length_take_of_le (by rw [c0ArrToByteList_length]; exact hn)
  have htl : ((c0ArrToByteList sess.ticket).take sess.ticket_len.toNat).length =
      sess.ticket_len.toNat :=
    List.length_take_of_le (by rw [c0ArrToByteList_length]; exact ht)
  by_cases hz : maxEd = 0#32
  · simp only [buildNstWire, hz, ↓reduceIte, RfcNewSessionTicket.encodeMessage,
      RfcNewSessionTicket.toHandshakeMessage, RfcNewSessionTicket.encodeBody,
      HandshakeMessage.encode, HandshakeType.toUInt8, tls3MtNewSessionTicket,
      encodeExtensions, List.flatMap_nil, vecU8, vecU16, encodeU32BE, encodeU16BE,
      hnl, htl, List.length_append, List.length_cons, List.length_nil, List.append_nil,
      List.append_assoc]
    have hsum : 0 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + (0 + 1 +
        (sess.nonce_len.toNat + (0 + 1 + 1 + (sess.ticket_len.toNat + (0 + 1 + 1)))))) =
        13 + sess.nonce_len.toNat + sess.ticket_len.toNat + 0 := by omega
    rw [hsum]
  · simp only [buildNstWire, hz, ↓reduceIte, RfcNewSessionTicket.encodeMessage,
      RfcNewSessionTicket.toHandshakeMessage, RfcNewSessionTicket.encodeBody,
      HandshakeMessage.encode, HandshakeType.toUInt8, tls3MtNewSessionTicket,
      encodeExtensions, List.flatMap_cons, List.flatMap_nil, Extension.encode,
      extTypeEarlyData, vecU8, vecU16, encodeU32BE, encodeU16BE,
      hnl, htl, List.length_append, List.length_cons, List.length_nil, List.append_nil,
      List.append_assoc]
    have hsum : 0 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + (0 + 1 +
        (sess.nonce_len.toNat + (0 + 1 + 1 + (sess.ticket_len.toNat +
          (0 + 1 + 1 + (0 + 1 + 1 + (0 + 1 + 1 + (0 + 1 + 1 + 1 + 1))))))))) =
        13 + sess.nonce_len.toNat + sess.ticket_len.toNat + 8 := by omega
    have h8 : 0 + 1 + 1 + (0 + 1 + 1 + (0 + 1 + 1 + 1 + 1)) = 8 := by omega
    have h4 : 0 + 1 + 1 + 1 + 1 = 4 := by omega
    have h2a : (42 : UInt16).toNat = 0x002a := rfl
    rw [hsum, h8, h4, h2a]

private theorem buildNstWire_length (sess : BSSL_SSL_SESSION) (maxEd : BitVec 32)
    (hn : sess.nonce_len.toNat ≤ 16) (ht : sess.ticket_len.toNat ≤ 256) :
    (buildNstWire sess maxEd).length =
      17 + sess.nonce_len.toNat + sess.ticket_len.toNat + (if maxEd = 0#32 then 0 else 8) := by
  rw [buildNstWire_eq sess maxEd hn ht]
  have hnl : ((c0ArrToByteList sess.nonce).take sess.nonce_len.toNat).length =
      sess.nonce_len.toNat :=
    List.length_take_of_le (by rw [c0ArrToByteList_length]; exact hn)
  have htl : ((c0ArrToByteList sess.ticket).take sess.ticket_len.toNat).length =
      sess.ticket_len.toNat :=
    List.length_take_of_le (by rw [c0ArrToByteList_length]; exact ht)
  by_cases hz : maxEd = 0#32 <;>
    simp only [hz, ↓reduceIte, List.length_append, List.length_cons, List.length_nil,
      encodeU24BE, encodeU32BE, encodeU16BE, hnl, htl] <;> omega

private theorem sess_slice_memReadable {sess : BSSL_SSL_SESSION} {sessPtr : BitVec 64}
    {off cap len : Nat} {valBs : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    (hfit : off + cap ≤ 336) (hle : len ≤ cap)
    (hsl : (sess.toBytes.drop off).take cap = valBs)
    (hm : (Eq (sess.At sessPtr) ⋆ F) m) :
    ∃ R', (Eq ((valBs.take len).At (sessPtr + BitVec.ofNat 64 off)) ⋆ R') m := by
  have hlen : sess.toBytes.length = 336 := BSSL_SSL_SESSION.toBytes_length sess
  have hf := bytes_slice_focus (p := sessPtr) (bs := sess.toBytes) (len := 336)
    (off := off) (n := len) hlen (by omega) (by decide) hm
  have ht : (sess.toBytes.drop off).take len = valBs.take len := by
    rw [← hsl, List.take_take, Nat.min_eq_left hle]
  rw [ht] at hf
  exact ⟨_, hf⟩

private theorem sess_slice_from_sep {sess : BSSL_SSL_SESSION} {sessPtr : BitVec 64}
    {off cap len : Nat} {valBs : List UInt8} {A : Mem 64 → Prop} {m : Mem 64}
    (hfit : off + cap ≤ 336) (hle : len ≤ cap)
    (hsl : (sess.toBytes.drop off).take cap = valBs)
    (hm : (Eq (sess.At sessPtr) ⋆ A) m) :
    ∃ R', (Eq ((valBs.take len).At (sessPtr + BitVec.ofNat 64 off)) ⋆ R') m :=
  sess_slice_memReadable hfit hle hsl hm

private theorem split_nst_region {p : BitVec 64} {nlen tlen elen : Nat}
    (hn : nlen ≤ 16) (ht : tlen ≤ 256) (he : elen ≤ 8) :
    region p (17 + nlen + tlen + elen) =
      (region p 1 ⋆ region (p + 1#64) 3 ⋆ region (p + 4#64) 4 ⋆ region (p + 8#64) 4 ⋆
       region (p + 12#64) 1 ⋆ region (p + 13#64) nlen ⋆
       region (p + BitVec.ofNat 64 (13 + nlen)) 2 ⋆
       region (p + BitVec.ofNat 64 (15 + nlen)) tlen ⋆
       region (p + BitVec.ofNat 64 (15 + nlen + tlen)) 2 ⋆
       region (p + BitVec.ofNat 64 (17 + nlen + tlen)) elen) := by
  have s1 := RegionBytes.region_split_eq (a := p) (n1 := 1)
    (n2 := 16 + nlen + tlen + elen) (n := 17 + nlen + tlen + elen) (by omega) (by omega)
  have s2 := RegionBytes.region_split_eq (a := p + 1#64) (n1 := 3)
    (n2 := 13 + nlen + tlen + elen) (n := 16 + nlen + tlen + elen) (by omega) (by omega)
  have s3 := RegionBytes.region_split_eq (a := p + 4#64) (n1 := 4)
    (n2 := 9 + nlen + tlen + elen) (n := 13 + nlen + tlen + elen) (by omega) (by omega)
  have s4 := RegionBytes.region_split_eq (a := p + 8#64) (n1 := 4)
    (n2 := 5 + nlen + tlen + elen) (n := 9 + nlen + tlen + elen) (by omega) (by omega)
  have s5 := RegionBytes.region_split_eq (a := p + 12#64) (n1 := 1)
    (n2 := 4 + nlen + tlen + elen) (n := 5 + nlen + tlen + elen) (by omega) (by omega)
  have s6 := RegionBytes.region_split_eq (a := p + 13#64) (n1 := nlen)
    (n2 := 4 + tlen + elen) (n := 4 + nlen + tlen + elen) (by omega) (by omega)
  have s7 := RegionBytes.region_split_eq (a := p + BitVec.ofNat 64 (13 + nlen)) (n1 := 2)
    (n2 := 2 + tlen + elen) (n := 4 + tlen + elen) (by omega) (by omega)
  have s8 := RegionBytes.region_split_eq (a := p + BitVec.ofNat 64 (15 + nlen)) (n1 := tlen)
    (n2 := 2 + elen) (n := 2 + tlen + elen) (by omega) (by omega)
  have s9 := RegionBytes.region_split_eq (a := p + BitVec.ofNat 64 (15 + nlen + tlen)) (n1 := 2)
    (n2 := elen) (n := 2 + elen) (by omega) (by omega)
  have ha13 : p + 13#64 + BitVec.ofNat 64 nlen = p + BitVec.ofNat 64 (13 + nlen) := by
    rw [BitVec.add_assoc]; congr 1; exact bv64_add_ofNat (a := 13) (b := nlen) (by omega)
  have ha15 : p + BitVec.ofNat 64 (13 + nlen) + 2#64 = p + BitVec.ofNat 64 (15 + nlen) := by
    rw [BitVec.add_assoc, show 15 + nlen = (13 + nlen) + 2 by omega]; congr 1
    exact bv64_add_ofNat (a := 13 + nlen) (b := 2) (by omega)
  have ha15t : p + BitVec.ofNat 64 (15 + nlen) + BitVec.ofNat 64 tlen =
      p + BitVec.ofNat 64 (15 + nlen + tlen) := by
    rw [BitVec.add_assoc]; congr 1; exact bv64_add_ofNat (a := 15 + nlen) (b := tlen) (by omega)
  have ha17t : p + BitVec.ofNat 64 (15 + nlen + tlen) + 2#64 =
      p + BitVec.ofNat 64 (17 + nlen + tlen) := by
    rw [BitVec.add_assoc, show 17 + nlen + tlen = (15 + nlen + tlen) + 2 by omega]; congr 1
    exact bv64_add_ofNat (a := 15 + nlen + tlen) (b := 2) (by omega)
  rw [s1, s2, BitVec.add_assoc, show (1#64 : BitVec 64) + 3#64 = 4#64 from rfl,
    s3, BitVec.add_assoc, show (4#64 : BitVec 64) + 4#64 = 8#64 from rfl,
    s4, BitVec.add_assoc, show (8#64 : BitVec 64) + 4#64 = 12#64 from rfl,
    s5, BitVec.add_assoc, show (12#64 : BitVec 64) + 1#64 = 13#64 from rfl,
    s6, ha13, s7, ha15, s8, ha15t, s9, ha17t]
  funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem split_ext8_region {q : BitVec 64} :
    region q 8 = (region q 2 ⋆ region (q + 2#64) 2 ⋆ region (q + 4#64) 4) := by
  have s1 := RegionBytes.region_split_eq (a := q) (n1 := 2) (n2 := 6) (n := 8)
    (by decide) (by decide)
  have s2 := RegionBytes.region_split_eq (a := q + 2#64) (n1 := 2) (n2 := 4) (n := 6)
    (by decide) (by decide)
  rw [s1, s2, BitVec.add_assoc, show (2#64 : BitVec 64) + 2#64 = 4#64 from rfl]
  funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem merge_nst_wire {p : BitVec 64} {sess : BSSL_SSL_SESSION} {maxEd : BitVec 32}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hn : sess.nonce_len.toNat ≤ 16) (ht : sess.ticket_len.toNat ≤ 256)
    (hm :
      let nlen := sess.nonce_len.toNat
      let tlen := sess.ticket_len.toNat
      let extsLen := if maxEd = 0#32 then 0 else 8
      let bodyLen := 13 + nlen + tlen + extsLen
      let nonce := (c0ArrToByteList sess.nonce).take nlen
      let ticket := (c0ArrToByteList sess.ticket).take tlen
      let extTail := if maxEd = 0#32 then []
        else encodeU16BE 0x002a ++ encodeU16BE 4 ++ encodeU32BE (UInt32.ofBitVec maxEd)
      (cell (t := i8) p 4#8 ⋆
       Eq ((encodeU24BE bodyLen).At (p + 1#64)) ⋆
       Eq ((encodeU32BE (UInt32.ofBitVec sess.ticket_lifetime)).At (p + 4#64)) ⋆
       Eq ((encodeU32BE (UInt32.ofBitVec sess.ticket_age_add)).At (p + 8#64)) ⋆
       cell (t := i8) (p + 12#64) sess.nonce_len ⋆
       Eq (nonce.At (p + 13#64)) ⋆
       Eq ((encodeU16BE tlen).At (p + BitVec.ofNat 64 (13 + nlen))) ⋆
       Eq (ticket.At (p + BitVec.ofNat 64 (15 + nlen))) ⋆
       Eq ((encodeU16BE extsLen).At (p + BitVec.ofNat 64 (15 + nlen + tlen))) ⋆
       Eq (extTail.At (p + BitVec.ofNat 64 (17 + nlen + tlen))) ⋆ F) m) :
    (Eq ((buildNstWire sess maxEd).At p) ⋆ F) m := by
  dsimp only at hm
  rw [buildNstWire_eq sess maxEd hn ht]
  let nlen := sess.nonce_len.toNat
  let tlen := sess.ticket_len.toNat
  let extsLen := if maxEd = 0#32 then 0 else 8
  let bodyLen := 13 + nlen + tlen + extsLen
  let nonce := (c0ArrToByteList sess.nonce).take nlen
  let ticket := (c0ArrToByteList sess.ticket).take tlen
  let extTail := if maxEd = 0#32 then []
    else encodeU16BE 0x002a ++ encodeU16BE 4 ++ encodeU32BE (UInt32.ofBitVec maxEd)
  have hnl : nonce.length = nlen :=
    List.length_take_of_le (by rw [c0ArrToByteList_length]; exact hn)
  have htl : ticket.length = tlen :=
    List.length_take_of_le (by rw [c0ArrToByteList_length]; exact ht)
  have hel : extTail.length ≤ 8 := by
    dsimp only [extTail]; by_cases hz : maxEd = 0#32 <;> simp [hz, encodeU16BE, encodeU32BE]
  have hAt : Eq (([4] ++ encodeU24BE bodyLen ++
      encodeU32BE (UInt32.ofBitVec sess.ticket_lifetime) ++
      encodeU32BE (UInt32.ofBitVec sess.ticket_age_add) ++
      [UInt8.ofNat nlen] ++ nonce ++
      encodeU16BE tlen ++ ticket ++
      encodeU16BE extsLen ++ extTail).At p) =
      (cell (t := i8) p 4#8 ⋆
       Eq ((encodeU24BE bodyLen).At (p + 1#64)) ⋆
       Eq ((encodeU32BE (UInt32.ofBitVec sess.ticket_lifetime)).At (p + 4#64)) ⋆
       Eq ((encodeU32BE (UInt32.ofBitVec sess.ticket_age_add)).At (p + 8#64)) ⋆
       cell (t := i8) (p + 12#64) sess.nonce_len ⋆
       Eq (nonce.At (p + 13#64)) ⋆
       Eq ((encodeU16BE tlen).At (p + BitVec.ofNat 64 (13 + nlen))) ⋆
       Eq (ticket.At (p + BitVec.ofNat 64 (15 + nlen))) ⋆
       Eq ((encodeU16BE extsLen).At (p + BitVec.ofNat 64 (15 + nlen + tlen))) ⋆
       Eq (extTail.At (p + BitVec.ofNat 64 (17 + nlen + tlen)))) := by
    have ha : [4] ++ encodeU24BE bodyLen ++
        encodeU32BE (UInt32.ofBitVec sess.ticket_lifetime) ++
        encodeU32BE (UInt32.ofBitVec sess.ticket_age_add) ++
        [UInt8.ofNat nlen] ++ nonce ++ encodeU16BE tlen ++ ticket ++
        encodeU16BE extsLen ++ extTail =
        [4] ++ (encodeU24BE bodyLen ++ (encodeU32BE (UInt32.ofBitVec sess.ticket_lifetime) ++
          (encodeU32BE (UInt32.ofBitVec sess.ticket_age_add) ++ ([UInt8.ofNat nlen] ++
            (nonce ++ (encodeU16BE tlen ++ (ticket ++ (encodeU16BE extsLen ++ extTail)))))))) := by
      simp [List.append_assoc]
    have ha13 : p + 13#64 + BitVec.ofNat 64 nlen = p + BitVec.ofNat 64 (13 + nlen) := by
      rw [BitVec.add_assoc]; congr 1; exact bv64_add_ofNat (a := 13) (b := nlen) (by omega)
    have ha15 : p + BitVec.ofNat 64 (13 + nlen) + 2#64 = p + BitVec.ofNat 64 (15 + nlen) := by
      rw [BitVec.add_assoc, show 15 + nlen = (13 + nlen) + 2 by omega]; congr 1
      exact bv64_add_ofNat (a := 13 + nlen) (b := 2) (by omega)
    have ha15t : p + BitVec.ofNat 64 (15 + nlen) + BitVec.ofNat 64 tlen =
        p + BitVec.ofNat 64 (15 + nlen + tlen) := by
      rw [BitVec.add_assoc]; congr 1; exact bv64_add_ofNat (a := 15 + nlen) (b := tlen) (by omega)
    have ha17t : p + BitVec.ofNat 64 (15 + nlen + tlen) + 2#64 =
        p + BitVec.ofNat 64 (17 + nlen + tlen) := by
      rw [BitVec.add_assoc, show 17 + nlen + tlen = (15 + nlen + tlen) + 2 by omega]; congr 1
      exact bv64_add_ofNat (a := 15 + nlen + tlen) (b := 2) (by omega)
    have hnByte : (UInt8.ofNat nlen).toBitVec = sess.nonce_len := by
      apply BitVec.eq_of_toNat_eq
      simp [nlen]
    have hl24 : ∀ k, (encodeU24BE k).length = 3 := fun _ => rfl
    have hl32 : ∀ v, (encodeU32BE v).length = 4 := fun _ => rfl
    have hl16 : ∀ k, (encodeU16BE k).length = 2 := fun _ => rfl
    rw [ha,
      Mem.At_append_sep _ _ p (by simp [hl24, hl32, hl16, hnl, htl]; omega),
      show BitVec.ofNat 64 [(4 : UInt8)].length = 1#64 from rfl,
      Mem.At_append_sep _ _ (p + 1#64) (by simp [hl24, hl32, hl16, hnl, htl]; omega),
      hl24, BitVec.add_assoc, show (1#64 : BitVec 64) + 3#64 = 4#64 from rfl,
      Mem.At_append_sep _ _ (p + 4#64) (by simp [hl32, hl16, hnl, htl]; omega),
      hl32, BitVec.add_assoc, show (4#64 : BitVec 64) + 4#64 = 8#64 from rfl,
      Mem.At_append_sep _ _ (p + 8#64) (by simp [hl32, hl16, hnl, htl]; omega),
      hl32, BitVec.add_assoc, show (8#64 : BitVec 64) + 4#64 = 12#64 from rfl,
      Mem.At_append_sep _ _ (p + 12#64) (by simp [hl16, hnl, htl]; omega),
      show BitVec.ofNat 64 [UInt8.ofNat nlen].length = 1#64 from rfl,
      BitVec.add_assoc, show (12#64 : BitVec 64) + 1#64 = 13#64 from rfl,
      Mem.At_append_sep _ _ (p + 13#64) (by simp [hl16, hnl, htl]; omega),
      hnl, ha13,
      Mem.At_append_sep _ _ (p + BitVec.ofNat 64 (13 + nlen)) (by simp [hl16, htl]; omega),
      hl16, ha15,
      Mem.At_append_sep _ _ (p + BitVec.ofNat 64 (15 + nlen)) (by simp [hl16, htl]; omega),
      htl, ha15t,
      Mem.At_append_sep _ _ (p + BitVec.ofNat 64 (15 + nlen + tlen)) (by simp [hl16]; omega),
      hl16, ha17t,
      ← cell8_eq_At_singleton p 4, ← hnByte, ← cell8_eq_At_singleton (p + 12#64) (UInt8.ofNat nlen)]
    funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [hAt]; fperm hm

private theorem merge_ext8_tail {q : BitVec 64} {maxEd : BitVec 32} {F : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (Eq ((encodeU16BE 0x002a).At q) ⋆ Eq ((encodeU16BE 4).At (q + 2#64)) ⋆
      Eq ((encodeU32BE (UInt32.ofBitVec maxEd)).At (q + 4#64)) ⋆ F) m) :
    (Eq ((encodeU16BE 0x002a ++ encodeU16BE 4 ++
      encodeU32BE (UInt32.ofBitVec maxEd)).At q) ⋆ F) m := by
  have hAt : Eq ((encodeU16BE 0x002a ++ encodeU16BE 4 ++
      encodeU32BE (UInt32.ofBitVec maxEd)).At q) =
      (Eq ((encodeU16BE 0x002a).At q) ⋆ Eq ((encodeU16BE 4).At (q + 2#64)) ⋆
        Eq ((encodeU32BE (UInt32.ofBitVec maxEd)).At (q + 4#64))) := by
    rw [List.append_assoc,
      Mem.At_append_sep _ _ q (by simp [encodeU16BE, encodeU32BE]),
      show BitVec.ofNat 64 (encodeU16BE 0x002a).length = 2#64 from rfl,
      Mem.At_append_sep _ _ (q + 2#64) (by simp [encodeU16BE, encodeU32BE]),
      show BitVec.ofNat 64 (encodeU16BE 4).length = 2#64 from rfl,
      BitVec.add_assoc, show (2#64 : BitVec 64) + 2#64 = 4#64 from rfl]
    funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [hAt]; fperm hm

set_option maxHeartbeats 500000 in
/-- WP soundness proof for `bssl_tls13_build_new_session_ticket`. -/
public theorem bssl_tls13_build_new_session_ticket_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hW16 : Γ.Has "pm_write_u16" pmWriteU16Spec)
    (hW24 : Γ.Has "pm_write_u24" pmWriteU24Spec)
    (hW32 : Γ.Has "pm_write_u32" pmWriteU32Spec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) :
    ∀ a m Q X, bsslTls13BuildNewSessionTicketSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_build_new_session_ticket_body a m Q X := by
  rintro ⟨sessPtr, maxEd, outPtr, outLenPtr, outCap, ⟨⟩⟩ m Q X hPre
  dsimp only [bsslTls13BuildNewSessionTicketSpec, withZeroOutLen] at hPre
  unfold Func.wpRoInd bssl_tls13_build_new_session_ticket_body
  by_cases hol : outLenPtr = 0#64
  · rw [ite_eq_left hol] at hPre; subst hol
    rw [ite_eq_left (Or.inr (Or.inr rfl))] at hPre
    by_cases hs : sessPtr = 0#64 <;> (try subst hs) <;>
    by_cases ho : outPtr = 0#64 <;> (try subst ho) <;> sym => fsteps
  · rw [ite_eq_right hol] at hPre
    rcases hPre with ⟨R_l, hm_l, hK⟩
    obtain ⟨oldL, hmCell⟩ := region_to_cell_bits (w := 64) rfl rfl hm_l
    clear hm_l
    sym =>
      fstep; fstep; fstep; fstep; fstep; ftactic =>
        rename_i m0_st hm0_st
        apply hJ
        have hPost := hK m0_st hm0_st
        by_cases hnull : sessPtr = 0#64 ∨ outPtr = 0#64 ∨ outLenPtr = 0#64
        · rw [ite_eq_left hnull] at hPost
          rcases hnull with rfl | rfl | hnull
          · sym => fsteps
          · by_cases hs : sessPtr = 0#64 <;> (try subst hs) <;> sym => fsteps
          · exact absurd hnull hol
        · rw [ite_eq_right hnull] at hPost
          rcases not_or.mp hnull with ⟨hsessNz, hr1⟩
          rcases not_or.mp hr1 with ⟨houtNz, _⟩
          rcases hPost with ⟨sess, R0, hm0, hBody⟩
          have hldN : loadVal (roLoadMem ro.mem m0_st) i8 (sessPtr + 5#64) =
              some sess.nonce_len := by
            have h := loadVal_bits_mem_off ro sessPtr sess.toBytes 336 5 8 sess.nonce_len
              (cell64 outLenPtr 0#64 ⋆ R0) m0_st (BSSL_SSL_SESSION.toBytes_length sess)
              (by decide) (by decide) (BSSL_SSL_SESSION.slice_nonce_len sess) (by fperm hm0)
            simpa using h
          have hldT : loadVal (roLoadMem ro.mem m0_st) i16 (sessPtr + 2#64) =
              some sess.ticket_len := by
            have h := loadVal_bits_mem_off ro sessPtr sess.toBytes 336 2 16 sess.ticket_len
              (cell64 outLenPtr 0#64 ⋆ R0) m0_st (BSSL_SSL_SESSION.toBytes_length sess)
              (by decide) (by decide) (BSSL_SSL_SESSION.slice_ticket_len sess) (by fperm hm0)
            simpa using h
          have hldLife : loadVal (roLoadMem ro.mem m0_st) i32 (sessPtr + 8#64) =
              some sess.ticket_lifetime := by
            have h := loadVal_bits_mem_off ro sessPtr sess.toBytes 336 8 32 sess.ticket_lifetime
              (cell64 outLenPtr 0#64 ⋆ R0) m0_st (BSSL_SSL_SESSION.toBytes_length sess)
              (by decide) (by decide) (BSSL_SSL_SESSION.slice_ticket_lifetime sess) (by fperm hm0)
            simpa using h
          have hldAge : loadVal (roLoadMem ro.mem m0_st) i32 (sessPtr + 12#64) =
              some sess.ticket_age_add := by
            have h := loadVal_bits_mem_off ro sessPtr sess.toBytes 336 12 32 sess.ticket_age_add
              (cell64 outLenPtr 0#64 ⋆ R0) m0_st (BSSL_SSL_SESSION.toBytes_length sess)
              (by decide) (by decide) (BSSL_SSL_SESSION.slice_ticket_age_add sess) (by fperm hm0)
            simpa using h
          have hnZ : (BitVec.setWidth 64 sess.nonce_len).toNat = sess.nonce_len.toNat :=
            bv_zext_toNat (by decide : 8 ≤ 64) _
          have htZ : (BitVec.setWidth 64 sess.ticket_len).toNat = sess.ticket_len.toNat :=
            bv_zext_toNat (by decide : 16 ≤ 64) _
          by_cases hbadLen : 16 < sess.nonce_len.toNat ∨ sess.ticket_len.toNat = 0 ∨
              256 < sess.ticket_len.toNat
          · rw [ite_eq_left (by rcases hbadLen with h | h | h
                                · exact Or.inl h
                                · exact Or.inr (Or.inl h)
                                · exact Or.inr (Or.inr (Or.inl h)))] at hBody
            sym =>
              fsteps_nogrp
              all_goals tactic =>
                first
                | exact hBody
                | exact absurd ‹_› hsessNz
                | exact absurd ‹_› houtNz
                | exact absurd ‹_› hol
                | (exfalso; rcases hbadLen with h | h | h <;>
                    simp only [hnZ, htZ, BitVec.toNat_ofNat] at * <;> omega)
          · rcases not_or.mp hbadLen with ⟨hnLe, hr2⟩
            rcases not_or.mp hr2 with ⟨htPos, htLe⟩
            have hnLe' : sess.nonce_len.toNat ≤ 16 := by omega
            have htLe' : sess.ticket_len.toNat ≤ 256 := by omega
            have hwireL := buildNstWire_length sess maxEd hnLe' htLe'
            let extsLenNat : Nat := if maxEd = 0#32 then 0 else 8
            let bodyLenNat : Nat := 13 + sess.nonce_len.toNat + sess.ticket_len.toNat + extsLenNat
            let totalNat : Nat := 17 + sess.nonce_len.toNat + sess.ticket_len.toNat + extsLenNat
            -- Step past null & length guards up to the `exts_len` ternary join
            sym =>
              fstep; fstep; fstep; fstep; fstep; fstep
              fstep; fstep; fstep; fstep; fstep; fstep
              fstep; fstep; fstep; fstep; fstep; fstep
              all_goals (try (tactic =>
                first
                | exact absurd ‹_› hsessNz
                | exact absurd ‹_› houtNz
                | exact absurd ‹_› hol
                | (exfalso; simp only [hnZ, htZ] at *; omega)))
              ftactic =>
                refine FC.Head.wpRoInd_join_group
                  (fun (xs : Tup Val [i64]) m_in =>
                    xs.fst = BitVec.ofNat 64 extsLenNat ∧ m_in = m0_st) ?_ ?_
                · rintro _ ⟨extsLenBv, ⟨⟩⟩ m_in ⟨rfl, rfl⟩
                  have helTo : (BitVec.ofNat 64 extsLenNat).toNat = extsLenNat := by
                    dsimp only [extsLenNat]; by_cases hz : maxEd = 0#32 <;> simp [hz]
                  by_cases hcap : outCap.toNat < (buildNstWire sess maxEd).length
                  · rw [ite_eq_left (Or.inr (Or.inr (Or.inr hcap)))] at hBody
                    sym =>
                      fsteps_nogrp
                      all_goals tactic =>
                        first
                        | exact hBody
                        | (exfalso; rw [hwireL] at hcap
                           have h1 : (1 : BitVec 64).toNat = 1 := rfl
                           have h2 : (2 : BitVec 64).toNat = 2 := rfl
                           have h4 : (4 : BitVec 64).toNat = 4 := rfl
                           have h8 : (8 : BitVec 64).toNat = 8 := rfl
                           have h16 : (16 : BitVec 64).toNat = 16 := rfl
                           have h256 : (256 : BitVec 64).toNat = 256 := rfl
                           dsimp only [extsLenNat] at *
                           simp only [hnZ, htZ, helTo, h1, h2, h4, h8, h16, h256] at *
                           by_cases hz : maxEd = 0#32 <;> simp only [hz, ↓reduceIte] at * <;> omega)
                  · rw [ite_eq_right (by intro h; rcases h with h | h | h | h
                                         · exact hnLe h
                                         · exact htPos h
                                         · exact htLe h
                                         · exact hcap h)] at hBody
                    rcases hBody with ⟨R, hmR, _, hQ⟩
                    rw [hwireL] at hmR
                    have helLe8 : extsLenNat ≤ 8 := by
                      dsimp only [extsLenNat]; by_cases hz : maxEd = 0#32 <;> simp [hz]
                    rw [split_nst_region hnLe' htLe' helLe8] at hmR
                    obtain ⟨b0, hm0c⟩ := region_to_cell_bits (w := 8) rfl rfl
                      (by fperm hmR : (region outPtr 1 ⋆ _) m0_st)
                    obtain ⟨b12, hm12c⟩ := region_to_cell_bits (w := 8) rfl rfl
                      (by fperm hm0c : (region (outPtr + 12#64) 1 ⋆ _) m0_st)
                    clear hmR hm0c
                    sym =>
                      fsteps_nogrp
                      all_goals (try (tactic =>
                        (exfalso; rw [hwireL] at hcap
                         dsimp only [extsLenNat] at *
                         simp only [hnZ, htZ, helTo] at *; omega)))
                      ftactic =>
                        -- 1. pm_write_u24(out_msg + 1, body_len)
                        refine FC.Head.head_wpRoInd_call rfl (hW24 _ _ _ _ ?_)
                        dsimp only [pmWriteU24Spec, vals, Arg.val]
                        refine ⟨_, by framecalc, fun m1 hm1 => ?_⟩
                        -- 2. pm_write_u32(out_msg + 4, lifetime)
                        sym => fsteps_nogrp; ftactic =>
                          refine FC.Head.head_wpRoInd_call rfl (hW32 _ _ _ _ ?_)
                          dsimp only [pmWriteU32Spec, vals, Arg.val]
                          refine ⟨_, by fperm hm1, fun m2 hm2 => ?_⟩
                          -- 3. pm_write_u32(out_msg + 8, age_add)
                          sym => fsteps_nogrp; ftactic =>
                            refine FC.Head.head_wpRoInd_call rfl (hW32 _ _ _ _ ?_)
                            dsimp only [pmWriteU32Spec, vals, Arg.val]
                            refine ⟨_, by fperm hm2, fun m3 hm3 => ?_⟩
                            -- Step out_msg[12] = nlen + p = 13 -> join `if (nlen > 0) memcpy`
                            sym => fstep; fstep; fstep; fstep; ftactic =>
                              rename_i hm4
                              let nlen := sess.nonce_len.toNat
                              let tlen := sess.ticket_len.toNat
                              let nonce := (c0ArrToByteList sess.nonce).take nlen
                              let ticket := (c0ArrToByteList sess.ticket).take tlen
                              refine FC.Head.wpRoInd_join_group
                                (fun (xs : Tup Val [i64]) m_in =>
                                  xs.fst = BitVec.ofNat 64 (13 + nlen) ∧
                                  (Eq (sess.At sessPtr) ⋆ cell (t := i8) outPtr 4#8 ⋆
                                   Eq ((encodeU24BE bodyLenNat).At (outPtr + 1#64)) ⋆
                                   Eq ((encodeU32BE (UInt32.ofBitVec sess.ticket_lifetime)).At
                                     (outPtr + 4#64)) ⋆
                                   Eq ((encodeU32BE (UInt32.ofBitVec sess.ticket_age_add)).At
                                     (outPtr + 8#64)) ⋆
                                   cell (t := i8) (outPtr + 12#64) sess.nonce_len ⋆
                                   Eq (nonce.At (outPtr + 13#64)) ⋆
                                   region (outPtr + BitVec.ofNat 64 (13 + nlen)) 2 ⋆
                                   region (outPtr + BitVec.ofNat 64 (15 + nlen)) tlen ⋆
                                   region (outPtr + BitVec.ofNat 64 (15 + nlen + tlen)) 2 ⋆
                                   region (outPtr + BitVec.ofNat 64 (17 + nlen + tlen))
                                     extsLenNat ⋆
                                   cell64 outLenPtr 0#64 ⋆ R) m_in) ?_ ?_
                              · rintro _ ⟨pBv, ⟨⟩⟩ m_in ⟨rfl, hm_in⟩
                                -- 4. pm_write_u16(out + p, tlen)
                                sym => fsteps_nogrp; ftactic =>
                                  refine FC.Head.head_wpRoInd_call rfl (hW16 _ _ _ _ ?_)
                                  dsimp only [pmWriteU16Spec, vals, Arg.val]
                                  refine ⟨_, by fperm hm_in, fun m5 hm5 => ?_⟩
                                  -- 5. bssl_memcpy_u8(out + 15 + nlen, &sess->ticket[0], tlen)
                                  have ha15 : outPtr + (BitVec.ofNat 64 (13 + nlen) +
                                      (2 : BitVec 64)) = outPtr + BitVec.ofNat 64 (15 + nlen) := by
                                    congr 1; rw [show 15 + nlen = (13 + nlen) + 2 by omega]
                                    exact bv64_add_ofNat (a := 13 + nlen) (b := 2) (by omega)
                                  sym => fsteps_nogrp; ftactic =>
                                    refine FC.Head.head_wpRoInd_call rfl (hMemcpy _ _ _ _ ?_)
                                    dsimp only [bsslMemcpyU8Spec, vals, Arg.val]
                                    right; right; rw [add_sext0, ha15]
                                    let R_tkt : Mem 64 → Prop :=
                                      cell (t := i8) outPtr 4#8 ⋆
                                      Eq ((encodeU24BE bodyLenNat).At (outPtr + 1#64)) ⋆
                                      Eq ((encodeU32BE (UInt32.ofBitVec sess.ticket_lifetime)).At
                                        (outPtr + 4#64)) ⋆
                                      Eq ((encodeU32BE (UInt32.ofBitVec sess.ticket_age_add)).At
                                        (outPtr + 8#64)) ⋆
                                      cell (t := i8) (outPtr + 12#64) sess.nonce_len ⋆
                                      Eq (nonce.At (outPtr + 13#64)) ⋆
                                      Eq ((pmWriteU16Bytes (BitVec.setWidth 16
                                        (BitVec.setWidth 64 sess.ticket_len))).At
                                        (outPtr + BitVec.ofNat 64 (13 + nlen))) ⋆
                                      region (outPtr + BitVec.ofNat 64 (15 + nlen + tlen)) 2 ⋆
                                      region (outPtr + BitVec.ofNat 64 (17 + nlen + tlen))
                                        extsLenNat ⋆
                                      cell64 outLenPtr 0#64 ⋆ R
                                    refine ⟨ticket, Eq (sess.At sessPtr) ⋆ R_tkt,
                                      by rw [htZ, List.length_take_of_le
                                           (by rw [c0ArrToByteList_length]; exact htLe')],
                                      by rw [htZ]; dsimp only [R_tkt]; fperm hm5,
                                      Or.inl fun mr hmr =>
                                        sess_slice_from_sep (off := 80) (cap := 256)
                                          (len := tlen) (by decide) htLe'
                                          (BSSL_SSL_SESSION.slice_ticket sess) hmr,
                                      fun m6 hm6 => ?_⟩
                                    dsimp only [R_tkt] at hm6
                                    -- 6. pm_write_u16(out + 15 + nlen + tlen, exts_len)
                                    have ha15t : outPtr + (BitVec.ofNat 64 (13 + nlen) +
                                        (2 : BitVec 64) + BitVec.setWidth 64 sess.ticket_len) =
                                        outPtr + BitVec.ofNat 64 (15 + nlen + tlen) := by
                                      congr 1; apply BitVec.eq_of_toNat_eq
                                      rw [BitVec.toNat_add, BitVec.toNat_add, htZ,
                                        BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                                        show (2 : BitVec 64).toNat = 2 from rfl,
                                        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                                        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                                      omega
                                    sym => fsteps_nogrp; ftactic =>
                                      refine FC.Head.head_wpRoInd_call rfl (hW16 _ _ _ _ ?_)
                                      dsimp only [pmWriteU16Spec, vals, Arg.val]
                                      rw [ha15t]
                                      refine ⟨_, by fperm hm6, fun m7 hm7 => ?_⟩
                                      -- 7. Optional early_data ext + *out_len = total + return 1
                                      have ha17t : outPtr + (BitVec.ofNat 64 (13 + nlen) +
                                          (2 : BitVec 64) + BitVec.setWidth 64 sess.ticket_len +
                                          (2 : BitVec 64)) =
                                          outPtr + BitVec.ofNat 64 (17 + nlen + tlen) := by
                                        congr 1; apply BitVec.eq_of_toNat_eq
                                        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
                                          htZ, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                                          show (2 : BitVec 64).toNat = 2 from rfl,
                                          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                                          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                                          Nat.mod_eq_of_lt (by omega)]
                                        omega
                                      have htotEq : 4#64 + (9#64 +
                                          BitVec.setWidth 64 sess.nonce_len +
                                          2#64 + BitVec.setWidth 64 sess.ticket_len +
                                          2#64 + BitVec.ofNat 64 extsLenNat) =
                                          BitVec.ofNat 64 (buildNstWire sess maxEd).length := by
                                        rw [hwireL]
                                        apply BitVec.eq_of_toNat_eq
                                        simp only [BitVec.toNat_add, hnZ, htZ, helTo,
                                          BitVec.toNat_ofNat,
                                          show (4#64 : BitVec 64).toNat = 4 from rfl,
                                          show (9#64 : BitVec 64).toNat = 9 from rfl,
                                          show (2#64 : BitVec 64).toNat = 2 from rfl]
                                        dsimp only [extsLenNat]
                                        by_cases hz : maxEd = 0#32 <;>
                                          simp only [hz, ↓reduceIte] <;> omega
                                      have ht16Eq : pmWriteU16Bytes
                                        (BitVec.setWidth 16 (BitVec.setWidth 64 sess.ticket_len)) =
                                          encodeU16BE tlen := by
                                        dsimp only [pmWriteU16Bytes]
                                        rw [BitVec.setWidth_setWidth_of_le sess.ticket_len
                                              (by decide : 16 ≤ 64), BitVec.setWidth_eq]
                                      have he16Eq : pmWriteU16Bytes
                                          (BitVec.setWidth 16 (BitVec.ofNat 64 extsLenNat)) =
                                          encodeU16BE extsLenNat := by
                                        dsimp only [pmWriteU16Bytes, extsLenNat]
                                        by_cases hz : maxEd = 0#32 <;> simp [hz]
                                      rw [ht16Eq, he16Eq] at hm7
                                      by_cases hz : maxEd = 0#32
                                      · subst hz
                                        have hemp : region (outPtr + BitVec.ofNat 64
                                            (17 + nlen + tlen)) 0 = Eq (([] : List UInt8).At
                                            (outPtr + BitVec.ofNat 64 (17 + nlen + tlen))) := by
                                          rw [region_zero_eq_emp, eq_nil_At_eq_emp]
                                        sym => fsteps; tactic =>
                                          rename_i hm_end
                                          rw [htotEq] at hm_end
                                          dsimp only [extsLenNat] at hm_end
                                          simp only [↓reduceIte] at hm_end
                                          rw [hemp] at hm_end
                                          have hmg := merge_nst_wire (p := outPtr) (sess := sess)
                                            (maxEd := 0#32)
                                            (F := Eq (sess.At sessPtr) ⋆ cell64 outLenPtr
                                              (BitVec.ofNat 64 (buildNstWire sess 0#32).length) ⋆ R)
                                            hnLe' htLe' (by
                                              dsimp only; simp only [↓reduceIte]; fperm hm_end)
                                          fperm hmg
                                      · have hex8 : extsLenNat = 8 := by
                                          dsimp only [extsLenNat]; rw [ite_eq_right hz]
                                        rw [hex8, split_ext8_region] at hm7
                                        sym =>
                                          fsteps_nogrp; ftactic =>
                                            refine FC.Head.head_wpRoInd_call rfl (hW16 _ _ _ _ ?_)
                                            dsimp only [pmWriteU16Spec, vals, Arg.val]; rw [ha17t]
                                            refine ⟨_, by fperm hm7, fun m8 hm8 => ?_⟩
                                            sym => fsteps_nogrp; ftactic =>
                                              refine FC.Head.head_wpRoInd_call rfl (hW16 _ _ _ _ ?_)
                                              dsimp only [pmWriteU16Spec, vals, Arg.val]
                                              have hq2 : outPtr + (BitVec.ofNat 64 (13 + nlen) +
                                                  (2 : BitVec 64) +
                                                  BitVec.setWidth 64 sess.ticket_len +
                                                  (2 : BitVec 64)) + (2 : BitVec 64) =
                                                  outPtr + BitVec.ofNat 64 (17 + nlen + tlen) +
                                                    2#64 := by rw [ha17t]; rfl
                                              rw [hq2]
                                              refine ⟨_, by fperm hm8, fun m9 hm9 => ?_⟩
                                              sym => fsteps_nogrp; ftactic =>
                                                refine FC.Head.head_wpRoInd_call rfl
                                                  (hW32 _ _ _ _ ?_)
                                                dsimp only [pmWriteU32Spec, vals, Arg.val]
                                                have hq4 : outPtr + (BitVec.ofNat 64 (13 + nlen) +
                                                    (2 : BitVec 64) +
                                                    BitVec.setWidth 64 sess.ticket_len +
                                                    (2 : BitVec 64)) + (4 : BitVec 64) =
                                                    outPtr + BitVec.ofNat 64 (17 + nlen + tlen) +
                                                      4#64 := by rw [ha17t]; rfl
                                                rw [hq4]
                                                refine ⟨_, by fperm hm9, fun m10 hm10 => ?_⟩
                                                sym => fsteps; tactic =>
                                                  rename_i hm_end
                                                  rw [htotEq] at hm_end
                                                  have htail := merge_ext8_tail
                                                    (q := outPtr + BitVec.ofNat 64
                                                      (17 + nlen + tlen))
                                                    (maxEd := maxEd)
                                                    (F := Eq (sess.At sessPtr) ⋆
                                                      cell (t := i8) outPtr 4#8 ⋆
                                                      Eq ((encodeU24BE bodyLenNat).At
                                                        (outPtr + 1#64)) ⋆
                                                      Eq ((encodeU32BE (UInt32.ofBitVec
                                                        sess.ticket_lifetime)).At
                                                        (outPtr + 4#64)) ⋆
                                                      Eq ((encodeU32BE (UInt32.ofBitVec
                                                        sess.ticket_age_add)).At
                                                        (outPtr + 8#64)) ⋆
                                                      cell (t := i8) (outPtr + 12#64)
                                                        sess.nonce_len ⋆
                                                      Eq (nonce.At (outPtr + 13#64)) ⋆
                                                      Eq ((encodeU16BE tlen).At
                                                        (outPtr + BitVec.ofNat 64 (13 + nlen))) ⋆
                                                      Eq (ticket.At
                                                        (outPtr + BitVec.ofNat 64 (15 + nlen))) ⋆
                                                      Eq ((encodeU16BE 8).At
                                                        (outPtr + BitVec.ofNat 64
                                                          (15 + nlen + tlen))) ⋆
                                                      cell64 outLenPtr (BitVec.ofNat 64
                                                        (buildNstWire sess maxEd).length) ⋆ R)
                                                    (by fperm hm_end)
                                                  have hmg := merge_nst_wire (p := outPtr)
                                                    (sess := sess) (maxEd := maxEd)
                                                    (F := Eq (sess.At sessPtr) ⋆ cell64 outLenPtr
                                                      (BitVec.ofNat 64
                                                        (buildNstWire sess maxEd).length) ⋆ R)
                                                    hnLe' htLe'
                                                    (by dsimp only [bodyLenNat, extsLenNat]
                                                          at htail ⊢
                                                        simp only [hz, ↓reduceIte] at htail ⊢
                                                        fperm htail)
                                                  fperm hmg
                              · -- Entry of `if (nlen > 0)` join group
                                intro Jn hJn
                                have hbodyEq : pmWriteU24Bytes ((8 : BitVec 64) + (1 : BitVec 64) +
                                    BitVec.setWidth 64 sess.nonce_len + (2 : BitVec 64) +
                                    BitVec.setWidth 64 sess.ticket_len + (2 : BitVec 64) +
                                    BitVec.ofNat 64 extsLenNat) = encodeU24BE bodyLenNat := by
                                  dsimp only [pmWriteU24Bytes, bodyLenNat]
                                  congr 1
                                  simp only [BitVec.toNat_add, hnZ, htZ, helTo,
                                    show (8 : BitVec 64).toNat = 8 from rfl,
                                    show (1 : BitVec 64).toNat = 1 from rfl,
                                    show (2 : BitVec 64).toNat = 2 from rfl]
                                  repeat rw [Nat.mod_eq_of_lt (by omega)]
                                  omega
                                have htrN : BitVec.setWidth 8 (BitVec.setWidth 64 sess.nonce_len) =
                                    sess.nonce_len := by
                                  rw [BitVec.setWidth_setWidth_of_le sess.nonce_len
                                        (by decide : 8 ≤ 64), BitVec.setWidth_eq]
                                rw [hbodyEq, htrN] at hm4
                                by_cases hn0 : sess.nonce_len.toNat = 0
                                · have hnBv0 : BitVec.setWidth 64 sess.nonce_len = 0#64 :=
                                    BitVec.eq_of_toNat_eq (by rw [hnZ, hn0]; rfl)
                                  have hreg0 : region (outPtr + 13#64) nlen =
                                      Eq (nonce.At (outPtr + 13#64)) := by
                                    have hnil : nonce = [] := by
                                      dsimp only [nonce, nlen]; rw [hn0]; rfl
                                    rw [hnil, show nlen = 0 from hn0, region_zero_eq_emp,
                                      eq_nil_At_eq_emp]
                                  sym => fsteps_nogrp; tactic =>
                                    rw [hreg0] at hm4
                                    exact ⟨by dsimp only [nlen]; rw [hn0]; rfl,
                                      by fperm [bytes] hm4⟩
                                · have hnPos : 0 < sess.nonce_len.toNat := by omega
                                  have hult : BitVec.ult 0#64 (BitVec.setWidth 64 sess.nonce_len) =
                                      true := by
                                    rw [BitVec.ult, hnZ]; exact decide_eq_true hnPos
                                  sym =>
                                    fsteps_nogrp; ftactic =>
                                      refine FC.Head.head_wpRoInd_call rfl (hMemcpy _ _ _ _ ?_)
                                      dsimp only [bsslMemcpyU8Spec, vals, Arg.val]
                                      right; right; rw [add_sext0]
                                      have h121 : (12 : BitVec 64) + (1 : BitVec 64) = 13#64 := rfl
                                      rw [h121]
                                      let R_nc : Mem 64 → Prop :=
                                        cell (t := i8) outPtr 4#8 ⋆
                                        Eq ((encodeU24BE bodyLenNat).At (outPtr + 1#64)) ⋆
                                        Eq ((encodeU32BE (UInt32.ofBitVec sess.ticket_lifetime)).At
                                          (outPtr + 4#64)) ⋆
                                        Eq ((encodeU32BE (UInt32.ofBitVec sess.ticket_age_add)).At
                                          (outPtr + 8#64)) ⋆
                                        cell (t := i8) (outPtr + 12#64) sess.nonce_len ⋆
                                        region (outPtr + BitVec.ofNat 64 (13 + nlen)) 2 ⋆
                                        region (outPtr + BitVec.ofNat 64 (15 + nlen)) tlen ⋆
                                        region (outPtr + BitVec.ofNat 64 (15 + nlen + tlen)) 2 ⋆
                                        region (outPtr + BitVec.ofNat 64 (17 + nlen + tlen))
                                          extsLenNat ⋆
                                        cell64 outLenPtr 0#64 ⋆ R
                                      refine ⟨nonce, Eq (sess.At sessPtr) ⋆ R_nc,
                                        by rw [hnZ, List.length_take_of_le
                                             (by rw [c0ArrToByteList_length]; exact hnLe')],
                                        by rw [hnZ]; dsimp only [R_nc]; fperm [bytes] hm4,
                                        Or.inl fun mr hmr =>
                                          sess_slice_from_sep (off := 64) (cap := 16)
                                            (len := nlen) (by decide) hnLe'
                                            (BSSL_SSL_SESSION.slice_nonce sess) hmr,
                                        fun m4b hm4b => ?_⟩
                                      dsimp only [R_nc] at hm4b
                                      sym => fsteps; tactic =>
                                        refine ⟨?_, by fperm hm4b⟩
                                        apply BitVec.eq_of_toNat_eq
                                        simp only [BitVec.toNat_add, hnZ, BitVec.toNat_ofNat, nlen]
                · -- Entry of `exts_len` ternary join
                  intro Je hJe
                  by_cases hz : maxEd = 0#32
                  · subst hz; sym => fsteps; tactic => exact ⟨rfl, rfl⟩
                  · sym => fsteps; tactic =>
                      exact ⟨by dsimp only [extsLenNat]; rw [ite_eq_right hz]; rfl, rfl⟩

#assert_std3 bssl_tls13_build_new_session_ticket_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls
