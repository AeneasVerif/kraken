/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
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
# FrameCalc V2.9 WP Proof of `bssl_tls13_build_client_cert`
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
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both
open scoped LeanQbe.T.FC

private theorem buildClientCertWire_none_eq :
    buildClientCertWire none = [11, 0, 0, 4, 0, 0, 0, 0] := by
  decide

private theorem buildClientCertWire_some_eq (der : List UInt8) :
    buildClientCertWire (some der) =
      [11] ++ encodeU24BE (9 + der.length) ++ [0] ++ encodeU24BE (5 + der.length) ++
        encodeU24BE der.length ++ der ++ [0, 0] := by
  simp only [buildClientCertWire, RfcCertificate.single, RfcCertificate.encodeMessage,
    RfcCertificate.toHandshakeMessage, RfcCertificate.encodeBody, HandshakeMessage.encode,
    HandshakeType.toUInt8, tls3MtCertificate, RfcCertificateEntry.encode,
    vecU8, vecU16, vecU24, encodeU16BE, encodeU24BE,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
    List.length_cons, List.length_nil, List.append_assoc]
  have h1 : 0 + 1 + (0 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + (der.length + (0 + 1 + 1)))) =
      9 + der.length := by omega
  have h2 : 0 + 1 + 1 + 1 + (der.length + (0 + 1 + 1)) = 5 + der.length := by omega
  rw [h1, h2]
  rfl

private theorem buildClientCertWire_some_length (der : List UInt8) :
    (buildClientCertWire (some der)).length = 13 + der.length := by
  rw [buildClientCertWire_some_eq]
  simp only [List.length_append, List.length_cons, List.length_nil, encodeU24BE]
  omega

private theorem region8_to_cells {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 8 ⋆ F) m) :
    ∃ v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 8,
      (cell (t := i8) p v0 ⋆ cell (t := i8) (p + 1#64) v1 ⋆
       cell (t := i8) (p + 2#64) v2 ⋆ cell (t := i8) (p + 3#64) v3 ⋆
       cell (t := i8) (p + 4#64) v4 ⋆ cell (t := i8) (p + 5#64) v5 ⋆
       cell (t := i8) (p + 6#64) v6 ⋆ cell (t := i8) (p + 7#64) v7 ⋆ F) m := by
  have hsp : region p 8 =
      (region p 1 ⋆ region (p + 1#64) 1 ⋆ region (p + 2#64) 1 ⋆ region (p + 3#64) 1 ⋆
       region (p + 4#64) 1 ⋆ region (p + 5#64) 1 ⋆ region (p + 6#64) 1 ⋆
       region (p + 7#64) 1) := by
    have s1 := RegionBytes.region_split_eq (a := p) (n1 := 1) (n2 := 7) (n := 8)
      (by decide) (by decide)
    have s2 := RegionBytes.region_split_eq (a := p + 1#64) (n1 := 1) (n2 := 6) (n := 7)
      (by decide) (by decide)
    have s3 := RegionBytes.region_split_eq (a := p + 2#64) (n1 := 1) (n2 := 5) (n := 6)
      (by decide) (by decide)
    have s4 := RegionBytes.region_split_eq (a := p + 3#64) (n1 := 1) (n2 := 4) (n := 5)
      (by decide) (by decide)
    have s5 := RegionBytes.region_split_eq (a := p + 4#64) (n1 := 1) (n2 := 3) (n := 4)
      (by decide) (by decide)
    have s6 := RegionBytes.region_split_eq (a := p + 5#64) (n1 := 1) (n2 := 2) (n := 3)
      (by decide) (by decide)
    have s7 := RegionBytes.region_split_eq (a := p + 6#64) (n1 := 1) (n2 := 1) (n := 2)
      (by decide) (by decide)
    rw [s1, s2, BitVec.add_assoc, show (1#64 : BitVec 64) + 1#64 = 2#64 from rfl,
      s3, BitVec.add_assoc, show (2#64 : BitVec 64) + 1#64 = 3#64 from rfl,
      s4, BitVec.add_assoc, show (3#64 : BitVec 64) + 1#64 = 4#64 from rfl,
      s5, BitVec.add_assoc, show (4#64 : BitVec 64) + 1#64 = 5#64 from rfl,
      s6, BitVec.add_assoc, show (5#64 : BitVec 64) + 1#64 = 6#64 from rfl,
      s7, BitVec.add_assoc, show (6#64 : BitVec 64) + 1#64 = 7#64 from rfl]
    funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [hsp] at hm
  obtain ⟨v0, h0⟩ := region_to_cell_bits (w := 8) rfl rfl (by fperm hm : (region p 1 ⋆ _) m)
  obtain ⟨v1, h1⟩ := region_to_cell_bits (w := 8) rfl rfl
    (by fperm h0 : (region (p + 1#64) 1 ⋆ _) m)
  obtain ⟨v2, h2⟩ := region_to_cell_bits (w := 8) rfl rfl
    (by fperm h1 : (region (p + 2#64) 1 ⋆ _) m)
  obtain ⟨v3, h3⟩ := region_to_cell_bits (w := 8) rfl rfl
    (by fperm h2 : (region (p + 3#64) 1 ⋆ _) m)
  obtain ⟨v4, h4⟩ := region_to_cell_bits (w := 8) rfl rfl
    (by fperm h3 : (region (p + 4#64) 1 ⋆ _) m)
  obtain ⟨v5, h5⟩ := region_to_cell_bits (w := 8) rfl rfl
    (by fperm h4 : (region (p + 5#64) 1 ⋆ _) m)
  obtain ⟨v6, h6⟩ := region_to_cell_bits (w := 8) rfl rfl
    (by fperm h5 : (region (p + 6#64) 1 ⋆ _) m)
  obtain ⟨v7, h7⟩ := region_to_cell_bits (w := 8) rfl rfl
    (by fperm h6 : (region (p + 7#64) 1 ⋆ _) m)
  exact ⟨v0, v1, v2, v3, v4, v5, v6, v7, by fperm h7⟩

private theorem merge_empty_cert_cells {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell (t := i8) p 11#8 ⋆ cell (t := i8) (p + 1#64) 0#8 ⋆
      cell (t := i8) (p + 2#64) 0#8 ⋆ cell (t := i8) (p + 3#64) 4#8 ⋆
      cell (t := i8) (p + 4#64) 0#8 ⋆ cell (t := i8) (p + 5#64) 0#8 ⋆
      cell (t := i8) (p + 6#64) 0#8 ⋆ cell (t := i8) (p + 7#64) 0#8 ⋆ F) m) :
    (Eq ((buildClientCertWire none).At p) ⋆ F) m := by
  rw [buildClientCertWire_none_eq]
  have hAt : Eq (([11, 0, 0, 4, 0, 0, 0, 0] : List UInt8).At p) =
      (cell (t := i8) p 11#8 ⋆ cell (t := i8) (p + 1#64) 0#8 ⋆
       cell (t := i8) (p + 2#64) 0#8 ⋆ cell (t := i8) (p + 3#64) 4#8 ⋆
       cell (t := i8) (p + 4#64) 0#8 ⋆ cell (t := i8) (p + 5#64) 0#8 ⋆
       cell (t := i8) (p + 6#64) 0#8 ⋆ cell (t := i8) (p + 7#64) 0#8) := by
    have hsp : ([11, 0, 0, 4, 0, 0, 0, 0] : List UInt8) =
        [11] ++ ([0] ++ ([0] ++ ([4] ++ ([0] ++ ([0] ++ ([0] ++ [0])))))) := rfl
    rw [hsp,
      Mem.At_append_sep _ _ p (by decide),
      show BitVec.ofNat 64 [(11 : UInt8)].length = 1#64 from rfl,
      Mem.At_append_sep _ _ (p + 1#64) (by decide),
      show BitVec.ofNat 64 [(0 : UInt8)].length = 1#64 from rfl,
      BitVec.add_assoc, show (1#64 : BitVec 64) + 1#64 = 2#64 from rfl,
      Mem.At_append_sep _ _ (p + 2#64) (by decide),
      show BitVec.ofNat 64 [(0 : UInt8)].length = 1#64 from rfl,
      BitVec.add_assoc, show (2#64 : BitVec 64) + 1#64 = 3#64 from rfl,
      Mem.At_append_sep _ _ (p + 3#64) (by decide),
      show BitVec.ofNat 64 [(4 : UInt8)].length = 1#64 from rfl,
      BitVec.add_assoc, show (3#64 : BitVec 64) + 1#64 = 4#64 from rfl,
      Mem.At_append_sep _ _ (p + 4#64) (by decide),
      show BitVec.ofNat 64 [(0 : UInt8)].length = 1#64 from rfl,
      BitVec.add_assoc, show (4#64 : BitVec 64) + 1#64 = 5#64 from rfl,
      Mem.At_append_sep _ _ (p + 5#64) (by decide),
      show BitVec.ofNat 64 [(0 : UInt8)].length = 1#64 from rfl,
      BitVec.add_assoc, show (5#64 : BitVec 64) + 1#64 = 6#64 from rfl,
      Mem.At_append_sep _ _ (p + 6#64) (by decide),
      show BitVec.ofNat 64 [(0 : UInt8)].length = 1#64 from rfl,
      BitVec.add_assoc, show (6#64 : BitVec 64) + 1#64 = 7#64 from rfl,
      ← cell8_eq_At_singleton p 11, ← cell8_eq_At_singleton (p + 1#64) 0,
      ← cell8_eq_At_singleton (p + 2#64) 0, ← cell8_eq_At_singleton (p + 3#64) 4,
      ← cell8_eq_At_singleton (p + 4#64) 0, ← cell8_eq_At_singleton (p + 5#64) 0,
      ← cell8_eq_At_singleton (p + 6#64) 0, ← cell8_eq_At_singleton (p + 7#64) 0]
    funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [hAt]; fperm hm

private theorem split_single_cert_region {p : BitVec 64} {n : Nat} (hn : n ≤ 16777200) :
    region p (13 + n) =
      (region p 1 ⋆ region (p + 1#64) 3 ⋆ region (p + 4#64) 1 ⋆
       region (p + 5#64) 3 ⋆ region (p + 8#64) 3 ⋆
       region (p + 11#64) n ⋆
       region (p + BitVec.ofNat 64 (11 + n)) 1 ⋆
       region (p + BitVec.ofNat 64 (12 + n)) 1) := by
  have s1 := RegionBytes.region_split_eq (a := p) (n1 := 1) (n2 := 12 + n) (n := 13 + n)
    (by omega) (by omega)
  have s2 := RegionBytes.region_split_eq (a := p + 1#64) (n1 := 3) (n2 := 9 + n) (n := 12 + n)
    (by omega) (by omega)
  have s3 := RegionBytes.region_split_eq (a := p + 4#64) (n1 := 1) (n2 := 8 + n) (n := 9 + n)
    (by omega) (by omega)
  have s4 := RegionBytes.region_split_eq (a := p + 5#64) (n1 := 3) (n2 := 5 + n) (n := 8 + n)
    (by omega) (by omega)
  have s5 := RegionBytes.region_split_eq (a := p + 8#64) (n1 := 3) (n2 := 2 + n) (n := 5 + n)
    (by omega) (by omega)
  have s6 := RegionBytes.region_split_eq (a := p + 11#64) (n1 := n) (n2 := 2) (n := 2 + n)
    (by omega) (by omega)
  have s7 := RegionBytes.region_split_eq (a := p + BitVec.ofNat 64 (11 + n)) (n1 := 1) (n2 := 1)
    (n := 2) (by decide) (by decide)
  have ha11 : p + 11#64 + BitVec.ofNat 64 n = p + BitVec.ofNat 64 (11 + n) := by
    rw [BitVec.add_assoc]; congr 1
    exact bv64_add_ofNat (a := 11) (b := n) (by omega)
  have ha12 : p + BitVec.ofNat 64 (11 + n) + 1#64 = p + BitVec.ofNat 64 (12 + n) := by
    rw [BitVec.add_assoc, show 12 + n = (11 + n) + 1 by omega]; congr 1
    exact bv64_add_ofNat (a := 11 + n) (b := 1) (by omega)
  rw [s1, s2, BitVec.add_assoc, show (1#64 : BitVec 64) + 3#64 = 4#64 from rfl,
    s3, BitVec.add_assoc, show (4#64 : BitVec 64) + 1#64 = 5#64 from rfl,
    s4, BitVec.add_assoc, show (5#64 : BitVec 64) + 3#64 = 8#64 from rfl,
    s5, BitVec.add_assoc, show (8#64 : BitVec 64) + 3#64 = 11#64 from rfl,
    s6, ha11, s7, ha12]
  funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem merge_single_cert_wire {p : BitVec 64} {der : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64} (hn : der.length ≤ 16777200)
    (hm : (cell (t := i8) p 11#8 ⋆
      Eq ((encodeU24BE (9 + der.length)).At (p + 1#64)) ⋆
      cell (t := i8) (p + 4#64) 0#8 ⋆
      Eq ((encodeU24BE (5 + der.length)).At (p + 5#64)) ⋆
      Eq ((encodeU24BE der.length).At (p + 8#64)) ⋆
      Eq (der.At (p + 11#64)) ⋆
      cell (t := i8) (p + BitVec.ofNat 64 (11 + der.length)) 0#8 ⋆
      cell (t := i8) (p + BitVec.ofNat 64 (12 + der.length)) 0#8 ⋆ F) m) :
    (Eq ((buildClientCertWire (some der)).At p) ⋆ F) m := by
  rw [buildClientCertWire_some_eq]
  have hAt : Eq (([11] ++ encodeU24BE (9 + der.length) ++ [0] ++
      encodeU24BE (5 + der.length) ++ encodeU24BE der.length ++ der ++ [0, 0]).At p) =
      (cell (t := i8) p 11#8 ⋆
       Eq ((encodeU24BE (9 + der.length)).At (p + 1#64)) ⋆
       cell (t := i8) (p + 4#64) 0#8 ⋆
       Eq ((encodeU24BE (5 + der.length)).At (p + 5#64)) ⋆
       Eq ((encodeU24BE der.length).At (p + 8#64)) ⋆
       Eq (der.At (p + 11#64)) ⋆
       cell (t := i8) (p + BitVec.ofNat 64 (11 + der.length)) 0#8 ⋆
       cell (t := i8) (p + BitVec.ofNat 64 (12 + der.length)) 0#8) := by
    have ha : [11] ++ encodeU24BE (9 + der.length) ++ [0] ++
        encodeU24BE (5 + der.length) ++ encodeU24BE der.length ++ der ++ [0, 0] =
        [11] ++ (encodeU24BE (9 + der.length) ++ ([0] ++ (encodeU24BE (5 + der.length) ++
          (encodeU24BE der.length ++ (der ++ ([0] ++ [0])))))) := by
      simp [List.append_assoc]
    have hl24 : ∀ k, (encodeU24BE k).length = 3 := fun _ => rfl
    have ha11 : p + 11#64 + BitVec.ofNat 64 der.length = p + BitVec.ofNat 64 (11 + der.length) := by
      rw [BitVec.add_assoc]; congr 1
      exact bv64_add_ofNat (a := 11) (b := der.length) (by omega)
    have ha12 : p + BitVec.ofNat 64 (11 + der.length) + 1#64 =
        p + BitVec.ofNat 64 (12 + der.length) := by
      rw [BitVec.add_assoc, show 12 + der.length = (11 + der.length) + 1 by omega]; congr 1
      exact bv64_add_ofNat (a := 11 + der.length) (b := 1) (by omega)
    rw [ha,
      Mem.At_append_sep _ _ p (by simp [hl24]; omega),
      show BitVec.ofNat 64 [(11 : UInt8)].length = 1#64 from rfl,
      Mem.At_append_sep _ _ (p + 1#64) (by simp [hl24]; omega),
      hl24, BitVec.add_assoc, show (1#64 : BitVec 64) + 3#64 = 4#64 from rfl,
      Mem.At_append_sep _ _ (p + 4#64) (by simp [hl24]; omega),
      show BitVec.ofNat 64 [(0 : UInt8)].length = 1#64 from rfl,
      BitVec.add_assoc, show (4#64 : BitVec 64) + 1#64 = 5#64 from rfl,
      Mem.At_append_sep _ _ (p + 5#64) (by simp [hl24]; omega),
      hl24, BitVec.add_assoc, show (5#64 : BitVec 64) + 3#64 = 8#64 from rfl,
      Mem.At_append_sep _ _ (p + 8#64) (by simp [hl24]; omega),
      hl24, BitVec.add_assoc, show (8#64 : BitVec 64) + 3#64 = 11#64 from rfl,
      Mem.At_append_sep _ _ (p + 11#64) (by simp; omega),
      ha11,
      Mem.At_append_sep _ _ (p + BitVec.ofNat 64 (11 + der.length)) (by decide),
      show BitVec.ofNat 64 [(0 : UInt8)].length = 1#64 from rfl,
      ha12,
      ← cell8_eq_At_singleton p 11, ← cell8_eq_At_singleton (p + 4#64) 0,
      ← cell8_eq_At_singleton (p + BitVec.ofNat 64 (11 + der.length)) 0,
      ← cell8_eq_At_singleton (p + BitVec.ofNat 64 (12 + der.length)) 0]
    funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [hAt]; fperm hm

set_option maxHeartbeats 500000 in
/-- WP soundness proof for `bssl_tls13_build_client_cert`. -/
public theorem bssl_tls13_build_client_cert_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hW24 : Γ.Has "pm_write_u24" pmWriteU24Spec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) :
    ∀ a m Q X, bsslTls13BuildClientCertSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_build_client_cert_body a m Q X := by
  rintro ⟨credPtr, outPtr, outLenPtr, outCap, ⟨⟩⟩ m Q X hPre
  dsimp only [bsslTls13BuildClientCertSpec, withZeroOutLen] at hPre
  unfold Func.wpRoInd bssl_tls13_build_client_cert_body
  by_cases hol : outLenPtr = 0#64
  · rw [ite_eq_left hol] at hPre; subst hol
    rw [ite_eq_left (Or.inr rfl)] at hPre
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
        by_cases ho : outPtr = 0#64
        · rw [ite_eq_left (Or.inl ho)] at hPost; subst ho; sym => fsteps
        · rw [ite_eq_right (by intro h; rcases h with h1 | h1; exact ho h1; exact hol h1)] at hPost
          sym =>
            fstep; fstep; fstep; fstep
            ftactic =>
              -- Step into the empty-cert join group
              let EmptyPost (m_cur : Mem 64) : Prop :=
                if outCap.toNat < 8 then Q (0#32, ()) m_cur
                else ∃ R_e : Mem 64 → Prop,
                  (region outPtr 8 ⋆ cell64 outLenPtr 0#64 ⋆ R_e) m_cur ∧
                  ∀ m', (Eq ((buildClientCertWire none).At outPtr) ⋆
                    cell64 outLenPtr 8#64 ⋆ R_e) m' → Q (1#32, ()) m'
              refine FC.Head.wpRoInd_join_group
                (fun (_ : Tup Val []) m_in => EmptyPost m_in) ?_ ?_
              · rintro _ ⟨⟩ m_in hEP
                dsimp only [EmptyPost] at hEP
                by_cases hlt8 : outCap.toNat < 8
                · rw [ite_eq_left hlt8] at hEP
                  have hltBv : BitVec.ult outCap 8#64 = true := by
                    rw [BitVec.ult, show (8#64 : BitVec 64).toNat = 8 from rfl]
                    exact decide_eq_true hlt8
                  sym => fsteps
                · rw [ite_eq_right hlt8] at hEP
                  have hgeBv : BitVec.ult outCap 8#64 = false := by
                    rw [BitVec.ult, show (8#64 : BitVec 64).toNat = 8 from rfl]
                    exact decide_eq_false hlt8
                  rcases hEP with ⟨R_e, hm_e, hQe⟩
                  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, hm_c⟩ :=
                    region8_to_cells (by fperm hm_e : (region outPtr 8 ⋆ _) m_in)
                  clear hm_e
                  sym =>
                    fsteps; tactic =>
                      rename_i hm_fin
                      have hmg := merge_empty_cert_cells (p := outPtr)
                        (F := cell64 outLenPtr 8#64 ⋆ R_e) (by fperm hm_fin)
                      fperm hmg
              · intro J_e hJ_e
                by_cases hcred0 : credPtr = 0#64
                · rw [ite_eq_left hcred0] at hPost; subst hcred0
                  sym => fsteps; tactic => exact hPost
                · rw [ite_eq_right hcred0] at hPost
                  rcases hPost with ⟨cred, R0, hm0, hBody⟩
                  have hldDer : loadVal (roLoadMem ro.mem m0_st) i64 credPtr =
                      some cred.cert_der := by
                    have h := loadVal_bits_mem_off ro credPtr cred.toBytes 80 0 64 cred.cert_der
                      (cell64 outLenPtr 0#64 ⋆ R0) m0_st (BSSL_CLIENT_CRED.toBytes_length cred)
                      (by decide) (by decide) (BSSL_CLIENT_CRED.slice_cert_der cred) (by fperm hm0)
                    simpa using h
                  have hldLen : loadVal (roLoadMem ro.mem m0_st) i64 (credPtr + 8#64) =
                      some cred.cert_der_len := by
                    have h := loadVal_bits_mem_off ro credPtr cred.toBytes 80 8 64 cred.cert_der_len
                      (cell64 outLenPtr 0#64 ⋆ R0) m0_st (BSSL_CLIENT_CRED.toBytes_length cred)
                      (by decide) (by decide) (BSSL_CLIENT_CRED.slice_cert_der_len cred)
                      (by fperm hm0)
                    simpa using h
                  by_cases hempty : cred.cert_der = 0#64 ∨ cred.cert_der_len = 0#64
                  · rw [ite_eq_left hempty] at hBody
                    have hEP : EmptyPost m0_st := by
                      dsimp only [EmptyPost]
                      by_cases hlt8 : outCap.toNat < 8
                      · rw [ite_eq_left hlt8] at hBody ⊢; exact hBody
                      · rw [ite_eq_right hlt8] at hBody ⊢
                        rcases hBody with ⟨R, hmR, hQR⟩
                        exact ⟨Eq (cred.At credPtr) ⋆ R, by fperm hmR,
                          fun m' hm' => hQR m' (by fperm hm')⟩
                    rcases hempty with hd0 | hl0
                    · sym =>
                        fsteps_nogrp
                        all_goals tactic =>
                          first | exact hEP | (exfalso; rw [hd0] at *; contradiction)
                    · by_cases hd0 : cred.cert_der = 0#64
                      · sym =>
                          fsteps_nogrp
                          all_goals tactic =>
                            first | exact hEP | (exfalso; rw [hd0] at *; contradiction)
                      · sym =>
                          fsteps_nogrp
                          all_goals tactic =>
                            first
                            | exact hEP
                            | (exfalso; first | exact hd0 ‹_› | (rw [hl0] at *; contradiction))
                  · rw [ite_eq_right hempty] at hBody
                    rcases not_or.mp hempty with ⟨hderNz, hlenNz⟩
                    by_cases hbadSz : 16777200 < cred.cert_der_len.toNat ∨
                        outCap.toNat < 13 + cred.cert_der_len.toNat
                    · rw [ite_eq_left hbadSz] at hBody
                      rcases hbadSz with hgt | hcap
                      · have hgtBv : BitVec.ult 16777200#64 cred.cert_der_len = true := by
                          rw [BitVec.ult, show (16777200#64 : BitVec 64).toNat = 16777200 from rfl]
                          exact decide_eq_true hgt
                        sym =>
                          fsteps_nogrp
                          all_goals tactic =>
                            first
                            | exact hBody
                            | exact absurd ‹_› hderNz
                            | exact absurd ‹_› hlenNz
                            | (exfalso; exact absurd ‹_› (by simp [hgtBv]))
                      · by_cases hgt : 16777200 < cred.cert_der_len.toNat
                        · have hgtBv : BitVec.ult 16777200#64 cred.cert_der_len = true := by
                            rw [BitVec.ult,
                              show (16777200#64 : BitVec 64).toNat = 16777200 from rfl]
                            exact decide_eq_true hgt
                          sym =>
                            fsteps_nogrp
                            all_goals tactic =>
                              first
                              | exact hBody
                              | exact absurd ‹_› hderNz
                              | exact absurd ‹_› hlenNz
                              | (exfalso; exact absurd ‹_› (by simp [hgtBv]))
                        · have hleBv : BitVec.ult 16777200#64 cred.cert_der_len = false := by
                            rw [BitVec.ult,
                              show (16777200#64 : BitVec 64).toNat = 16777200 from rfl]
                            exact decide_eq_false hgt
                          have htotTo : (4#64 + (1#64 + 3#64 + (3#64 + cred.cert_der_len +
                              2#64))).toNat = 13 + cred.cert_der_len.toNat := by
                            bv_omega
                          have hcapBv : BitVec.ult outCap
                              (4#64 + (1#64 + 3#64 + (3#64 + cred.cert_der_len + 2#64))) =
                              true := by
                            rw [BitVec.ult, htotTo]; exact decide_eq_true hcap
                          sym =>
                            fsteps_nogrp
                            all_goals tactic =>
                              first
                              | exact hBody
                              | exact absurd ‹_› hderNz
                              | exact absurd ‹_› hlenNz
                              | omega
                    · rw [ite_eq_right hbadSz] at hBody
                      rcases not_or.mp hbadSz with ⟨hleMax, hcapOk⟩
                      rcases hBody with ⟨derBs, R, hderL, hm0R, hfrDer, hQ⟩
                      have hderLe : derBs.length ≤ 16777200 := by rw [hderL]; omega
                      have hleBv : BitVec.ult 16777200#64 cred.cert_der_len = false := by
                        rw [BitVec.ult, show (16777200#64 : BitVec 64).toNat = 16777200 from rfl]
                        exact decide_eq_false hleMax
                      have hentTo : (3#64 + cred.cert_der_len + 2#64).toNat =
                          5 + derBs.length := by
                        rw [hderL]; bv_omega
                      have hbodyTo : (1#64 + 3#64 + (3#64 + cred.cert_der_len + 2#64)).toNat =
                          9 + derBs.length := by
                        rw [hderL]; bv_omega
                      have htotTo : (4#64 + (1#64 + 3#64 +
                          (3#64 + cred.cert_der_len + 2#64))).toNat = 13 + derBs.length := by
                        rw [hderL]; bv_omega
                      have htotEq : 4#64 + (4#64 + (3#64 + cred.cert_der_len + 2#64)) =
                          BitVec.ofNat 64 (buildClientCertWire (some derBs)).length := by
                        rw [buildClientCertWire_some_length]
                        apply BitVec.eq_of_toNat_eq
                        have h44 : (4#64 + (4#64 + (3#64 + cred.cert_der_len + 2#64))).toNat =
                            13 + derBs.length := by
                          simpa [show (1#64 : BitVec 64) + 3#64 = 4#64 from rfl] using htotTo
                        rw [h44, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                      have hcapBv : BitVec.ult outCap
                          (4#64 + (1#64 + 3#64 + (3#64 + cred.cert_der_len + 2#64))) = false := by
                        rw [BitVec.ult, htotTo, hderL]; exact decide_eq_false hcapOk
                      obtain ⟨m_rest0, hm_eq0, hrest0⟩ := sep_eq_rem_intro
                        (by fperm hm0R : (region outPtr (13 + derBs.length) ⋆
                          (Eq (cred.At credPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R)) _)
                      have hm_sp0 : (region outPtr 1 ⋆ region (outPtr + 1#64) 3 ⋆
                          region (outPtr + 4#64) 1 ⋆ region (outPtr + 5#64) 3 ⋆
                          region (outPtr + 8#64) 3 ⋆ region (outPtr + 11#64) derBs.length ⋆
                          region (outPtr + BitVec.ofNat 64 (11 + derBs.length)) 1 ⋆
                          region (outPtr + BitVec.ofNat 64 (12 + derBs.length)) 1 ⋆
                          Eq m_rest0) m0_st := by
                        rw [split_single_cert_region hderLe] at hm_eq0; fperm hm_eq0
                      obtain ⟨b0, hmc0⟩ := region_to_cell_bits (w := 8) rfl rfl
                        (by fperm hm_sp0 : (region outPtr 1 ⋆ _) _)
                      obtain ⟨b4, hmc4⟩ := region_to_cell_bits (w := 8) rfl rfl
                        (by fperm hmc0 : (region (outPtr + 4#64) 1 ⋆ _) _)
                      obtain ⟨b11, hmc11⟩ := region_to_cell_bits (w := 8) rfl rfl
                        (by fperm hmc4 :
                          (region (outPtr + BitVec.ofNat 64 (11 + derBs.length)) 1 ⋆ _) _)
                      obtain ⟨b12, hmc12⟩ := region_to_cell_bits (w := 8) rfl rfl
                        (by fperm hmc11 :
                          (region (outPtr + BitVec.ofNat 64 (12 + derBs.length)) 1 ⋆ _) _)
                      clear hm_sp0 hmc0 hmc4 hmc11
                      have h11Eq : outPtr + (11#64 + cred.cert_der_len) =
                          outPtr + BitVec.ofNat 64 (11 + derBs.length) := by
                        congr 1; apply BitVec.eq_of_toNat_eq
                        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ← hderL]
                      have h12Eq : outPtr + (12#64 + cred.cert_der_len) =
                          outPtr + BitVec.ofNat 64 (12 + derBs.length) := by
                        congr 1; apply BitVec.eq_of_toNat_eq
                        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ← hderL]
                      -- Step cred != 0, load cred->cert_der, load cred->cert_der_len × 2
                      sym =>
                        fsteps_nogrp
                        all_goals (try (tactic => exact absurd ‹_› hcred0))
                        ftactic =>
                          refine FC.Head.head_wpRoInd_load rfl hldDer ?_
                          sym =>
                            fsteps_nogrp
                            all_goals (try (tactic => exact absurd ‹_› hderNz))
                            ftactic =>
                              refine FC.Head.head_wpRoInd_load rfl hldLen ?_
                              sym =>
                                fsteps_nogrp
                                all_goals (try (tactic => exact absurd ‹_› hlenNz))
                                ftactic =>
                                  refine FC.Head.head_wpRoInd_load rfl hldLen ?_
                                  sym =>
                                    fsteps_nogrp
                                    all_goals (try (tactic => omega))
                                    ftactic =>
                                      rename_i hm_b0
                                      refine FC.Head.head_wpRoInd_call rfl (hW24 _ _ _ _ ?_)
                                      dsimp only [pmWriteU24Spec, vals, Arg.val]
                                      refine ⟨_, by fperm hm_b0, fun m1 hm1 => ?_⟩
                                      sym =>
                                        fsteps_nogrp; ftactic =>
                                          rename_i hm1_b4
                                          refine FC.Head.head_wpRoInd_call rfl (hW24 _ _ _ _ ?_)
                                          dsimp only [pmWriteU24Spec, vals, Arg.val]
                                          refine ⟨_, by fperm hm1_b4, fun m2 hm2 => ?_⟩
                                          sym =>
                                            fsteps_nogrp; ftactic =>
                                              refine FC.Head.head_wpRoInd_call rfl (hW24 _ _ _ _ ?_)
                                              dsimp only [pmWriteU24Spec, vals, Arg.val]
                                              refine ⟨_, by fperm hm2, fun m3 hm3 => ?_⟩
                                              have hldDer3 : loadVal (roLoadMem ro.mem m3) i64
                                                  credPtr = some cred.cert_der := by
                                                have hm3_c := sep_eq_rem_elim
                                                  (by fperm hm3 : (_ ⋆ Eq m_rest0) m3) hrest0
                                                have h := loadVal_bits_mem_off ro credPtr
                                                  cred.toBytes 80 0 64 cred.cert_der _ m3
                                                  (BSSL_CLIENT_CRED.toBytes_length cred)
                                                  (by decide) (by decide)
                                                  (BSSL_CLIENT_CRED.slice_cert_der cred)
                                                  (by fperm hm3_c)
                                                simpa using h
                                              sym =>
                                                fsteps_nogrp; ftactic =>
                                                  refine FC.Head.head_wpRoInd_load rfl hldDer3 ?_
                                                  refine FC.Head.head_wpRoInd_call rfl
                                                    (hMemcpy _ _ _ _ ?_)
                                                  dsimp only [bsslMemcpyU8Spec, vals, Arg.val]
                                                  right; right
                                                  let F_cp : Mem 64 → Prop :=
                                                    Eq ((pmWriteU24Bytes cred.cert_der_len).At
                                                      (outPtr + 8#64)) ⋆
                                                    Eq ((pmWriteU24Bytes
                                                      (3#64 + cred.cert_der_len + 2#64)).At
                                                      (outPtr + 5#64)) ⋆
                                                    Eq ((pmWriteU24Bytes
                                                      (1#64 + 3#64 +
                                                        (3#64 + cred.cert_der_len + 2#64))).At
                                                      (outPtr + 1#64)) ⋆
                                                    cell (t := i8) outPtr 11#8 ⋆
                                                    cell (t := i8) (outPtr + 4#64) 0#8 ⋆
                                                    cell (t := i8)
                                                      (outPtr + BitVec.ofNat 64
                                                        (11 + derBs.length)) b11 ⋆
                                                    cell (t := i8)
                                                      (outPtr + BitVec.ofNat 64
                                                        (12 + derBs.length)) b12 ⋆
                                                    Eq m_rest0
                                                  have hcpSrc :
                                                      (∀ mr, F_cp mr →
                                                        ∃ R', (Eq (derBs.At cred.cert_der) ⋆ R')
                                                          mr) ∨
                                                      (m3.inter ro.mem = ∅ ∧
                                                        ∃ R_ro, (Eq (derBs.At cred.cert_der) ⋆ R_ro)
                                                          ro.mem) := by
                                                    rcases hfrDer with hram | ⟨hdi, R_ro, hroM⟩
                                                    · left; intro mr hmr
                                                      have h1 : (Eq m_rest0 ⋆ (fun _ => True)) mr :=
                                                        sep_mono_r (fun _ _ => trivial)
                                                          (by dsimp only [F_cp] at hmr
                                                              fperm hmr :
                                                            (Eq m_rest0 ⋆
                                                              (Eq ((pmWriteU24Bytes
                                                                cred.cert_der_len).At
                                                                (outPtr + 8#64)) ⋆
                                                              Eq ((pmWriteU24Bytes (3#64 +
                                                                cred.cert_der_len + 2#64)).At
                                                                (outPtr + 5#64)) ⋆
                                                              Eq ((pmWriteU24Bytes (1#64 + 3#64 +
                                                                (3#64 + cred.cert_der_len +
                                                                  2#64))).At (outPtr + 1#64)) ⋆
                                                              cell (t := i8) outPtr 11#8 ⋆
                                                              cell (t := i8) (outPtr + 4#64) 0#8 ⋆
                                                              cell (t := i8) (outPtr + BitVec.ofNat
                                                                64 (11 + derBs.length)) b11 ⋆
                                                              cell (t := i8) (outPtr + BitVec.ofNat
                                                                64 (12 + derBs.length)) b12)) mr)
                                                      rcases sep_iff.mp h1 with ⟨_, mo, hu, hd,
                                                        rfl, _⟩
                                                      have h2 : (R ⋆ (Eq (cred.At credPtr) ⋆
                                                          cell64 outLenPtr 0#64)) m_rest0 := by
                                                        fperm hrest0
                                                      rcases sep_iff.mp h2 with ⟨mR, mC, huR, hdR,
                                                        hRm, _⟩
                                                      obtain ⟨R', hR'⟩ := hram mR hRm
                                                      have h3 : ((Eq (derBs.At cred.cert_der) ⋆
                                                          R') ⋆ Eq mC) m_rest0 :=
                                                        sep_iff.mpr ⟨mR, mC, huR, hdR, hR', rfl⟩
                                                      have h4 : (((Eq (derBs.At cred.cert_der) ⋆
                                                          R') ⋆ Eq mC) ⋆ Eq mo) mr :=
                                                        sep_iff.mpr ⟨m_rest0, mo, hu, hd, h3, rfl⟩
                                                      exact ⟨R' ⋆ Eq mC ⋆ Eq mo, by fperm h4⟩
                                                    · right; refine ⟨?_, R_ro, hroM⟩
                                                      have hro_out :=
                                                        region_inter_ro_of_mem_disj hdi hm_eq0
                                                      rcases sep_iff.mp hm_eq0 with ⟨_, _, hu0, _,
                                                        _, rfl⟩
                                                      have hro_rest : m_rest0.inter ro.mem = ∅ :=
                                                        Tls13Enc.mem_inter_empty_iff.mpr fun k hk =>
                                                          Tls13Enc.mem_inter_empty_iff.mp hdi k
                                                            (hu0 ▸ mem_union_iff.mpr (Or.inr hk))
                                                      have hm3_reg :
                                                          (region outPtr (13 + derBs.length) ⋆
                                                            Eq m_rest0) m3 := by
                                                        rw [split_single_cert_region hderLe]
                                                        have c0 := cell8_to_region_sep
                                                          (by fperm hm3 :
                                                            (cell (t := i8) outPtr 11#8 ⋆ _) m3)
                                                        have c1 := bytes_At_to_region (n := 3) rfl
                                                          (by fperm c0 :
                                                            (Eq ((pmWriteU24Bytes (1#64 + 3#64 +
                                                              (3#64 + cred.cert_der_len +
                                                                2#64))).At
                                                              (outPtr + 1#64)) ⋆ _) m3)
                                                        have c4 := cell8_to_region_sep
                                                          (by fperm c1 :
                                                            (cell (t := i8) (outPtr + 4#64) 0#8 ⋆
                                                              _) m3)
                                                        have c5 := bytes_At_to_region (n := 3) rfl
                                                          (by fperm c4 :
                                                            (Eq ((pmWriteU24Bytes (3#64 +
                                                              cred.cert_der_len + 2#64)).At
                                                              (outPtr + 5#64)) ⋆ _) m3)
                                                        have c8 := bytes_At_to_region (n := 3) rfl
                                                          (by fperm c5 :
                                                            (Eq ((pmWriteU24Bytes
                                                              cred.cert_der_len).At
                                                              (outPtr + 8#64)) ⋆ _) m3)
                                                        have c11 := cell8_to_region_sep
                                                          (by fperm c8 :
                                                            (cell (t := i8) (outPtr + BitVec.ofNat
                                                              64 (11 + derBs.length)) b11 ⋆ _) m3)
                                                        have c12 := cell8_to_region_sep
                                                          (by fperm c11 :
                                                            (cell (t := i8) (outPtr + BitVec.ofNat
                                                              64 (12 + derBs.length)) b12 ⋆ _) m3)
                                                        fperm c12
                                                      exact inter_ro_empty_of_sep hro_rest
                                                        (by fperm hm3_reg) hro_out
                                                  refine ⟨derBs, F_cp, hderL,
                                                    by rw [← hderL]; dsimp only [F_cp]; fperm hm3,
                                                    hcpSrc, fun m4 hm4 => ?_⟩
                                                  dsimp only [F_cp] at hm4
                                                  have hm4_full := sep_eq_rem_elim
                                                    (by fperm hm4 : (_ ⋆ Eq m_rest0) m4) hrest0
                                                  rw [← h11Eq, ← h12Eq] at hm4_full
                                                  sym =>
                                                    fsteps; tactic =>
                                                      rename_i m5 hm5
                                                      rw [htotEq] at hm5
                                                      try rw [h11Eq] at hm5
                                                      try rw [h12Eq] at hm5
                                                      dsimp only [pmWriteU24Bytes] at hm5
                                                      rw [hbodyTo, hentTo, ← hderL] at hm5
                                                      have hmg := merge_single_cert_wire
                                                        (p := outPtr) (der := derBs)
                                                        (F := Eq (cred.At credPtr) ⋆
                                                          cell64 outLenPtr (BitVec.ofNat 64
                                                        (buildClientCertWire (some derBs)).length) ⋆
                                                          R) hderLe (by fperm hm5)
                                                      fperm hmg

#assert_std3 bssl_tls13_build_client_cert_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls
