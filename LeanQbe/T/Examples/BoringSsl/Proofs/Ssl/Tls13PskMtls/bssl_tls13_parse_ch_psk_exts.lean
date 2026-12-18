/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
public import LeanQbe.T.Examples.BoringSsl.Ref.PskMtls
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.PskMtls
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.Helpers
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.pm_has_prior_ext
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.bssl_tls13_parse_new_session_ticket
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
# FrameCalc V2.9 WP Proof of `bssl_tls13_parse_ch_psk_exts`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk false
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
open LeanQbe.T.Examples.BoringSsl.Ref.PskMtls
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both
open scoped LeanQbe.T.FC

/-! ## 1. Pure Extension-List & `BSSL_PSK_CH_INFO` Helpers -/

private theorem decodeExtAux_fuel_irrel_ch :
    ∀ n bs f1 f2, bs.length = n → n ≤ f1 → n ≤ f2 →
      decodeExtensionsAux bs f1 = decodeExtensionsAux bs f2 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro bs f1 f2 hn hf1 hf2
    cases bs with
    | nil => cases f1 <;> cases f2 <;> rfl
    | cons b0 r0 =>
      rcases f1 with _ | f1'; · simp at hn; omega
      rcases f2 with _ | f2'; · simp at hn; omega
      cases r0 with
      | nil => rfl
      | cons b1 r1 => cases r1 with
        | nil => rfl
        | cons l0 r2 => cases r2 with
          | nil => rfl
          | cons l1 r3 =>
            dsimp only [decodeExtensionsAux]
            split
            · rw [ih (r3.drop (l0.toNat * 256 + l1.toNat)).length (by simp at hn ⊢; omega) _
                f1' f2' rfl (by simp at hn ⊢; omega) (by simp at hn ⊢; omega)]
            · rfl

private theorem decodeExtensions_split_prefix (prev : List Extension) (rest : List UInt8)
    (hbound : ∀ e ∈ prev, e.extension_data.length < 65536) :
    decodeExtensions (encodeExtensions prev ++ rest) =
      (decodeExtensions rest).map (prev ++ ·) := by
  induction prev with
  | nil =>
    simp only [encodeExtensions, List.flatMap_nil, List.nil_append]
    cases decodeExtensions rest <;> rfl
  | cons e tl ih =>
    have heL : e.extension_data.length < 65536 := hbound e (by simp)
    have htlB : ∀ e' ∈ tl, e'.extension_data.length < 65536 := fun e' hm => hbound e' (by simp [hm])
    have henc : encodeExtensions (e :: tl) ++ rest =
        encodeU16BE e.extension_type.toNat ++ encodeU16BE e.extension_data.length ++
        e.extension_data ++ (encodeExtensions tl ++ rest) := by
      simp [encodeExtensions, Extension.encode, vecU16, List.append_assoc]
    have hdu16 : ∀ n, n < 65536 →
        (UInt8.ofNat ((n / 256) % 256)).toNat * 256 + (UInt8.ofNat (n % 256)).toNat = n := by
      intro n hn; simp only [UInt8.toNat_ofNat', Nat.mod_mod]; omega
    have hu16Eq : UInt16.ofNat e.extension_type.toNat = e.extension_type := by
      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change e.extension_type.toNat % 65536 = e.extension_type.toNat
      exact Nat.mod_eq_of_lt (UInt16.toNat_lt e.extension_type)
    rw [henc]
    conv => lhs; unfold decodeExtensions
    dsimp only [encodeU16BE]
    simp only [List.cons_append, List.nil_append]
    rw [show (UInt8.ofNat (e.extension_type.toNat / 256 % 256) ::
        UInt8.ofNat (e.extension_type.toNat % 256) ::
        UInt8.ofNat (e.extension_data.length / 256 % 256) ::
        UInt8.ofNat (e.extension_data.length % 256) ::
        (e.extension_data ++ (encodeExtensions tl ++ rest))).length =
        ((e.extension_data ++ (encodeExtensions tl ++ rest)).length + 3) + 1 from rfl]
    unfold decodeExtensionsAux; dsimp only
    rw [hdu16 e.extension_type.toNat (UInt16.toNat_lt e.extension_type), hu16Eq,
      hdu16 e.extension_data.length heL]
    have hle : e.extension_data.length ≤
        (e.extension_data ++ (encodeExtensions tl ++ rest)).length := by
      rw [List.length_append]; omega
    have hfl : (encodeExtensions tl ++ rest).length ≤
        (e.extension_data ++ (encodeExtensions tl ++ rest)).length + 3 := by
      simp only [List.length_append]; omega
    rw [ite_eq_left hle, List.take_left, List.drop_left,
      decodeExtAux_fuel_irrel_ch (encodeExtensions tl ++ rest).length _ _
        (encodeExtensions tl ++ rest).length rfl hfl (Nat.le_refl _)]
    change (match decodeExtensions (encodeExtensions tl ++ rest) with
      | some tail => some (e :: tail) | none => none) = _
    rw [ih htlB]
    cases decodeExtensions rest <;> rfl

private theorem extTypesNodup_append_false {l1 l2 : List Extension} (h : extTypesNodup l1 = false) :
    extTypesNodup (l1 ++ l2) = false := by
  induction l1 with
  | nil => simp [extTypesNodup] at h
  | cons a r ih =>
    simp only [List.cons_append, extTypesNodup, List.any_append] at h ⊢
    cases ha : r.any (fun e' => e'.extension_type == a.extension_type) <;> simp [ha] at h ⊢
    intro _; exact ih h

private theorem extTypesNodup_snoc_ch (prev : List Extension) (e : Extension) :
    extTypesNodup (prev ++ [e]) =
      (extTypesNodup prev && !(prev.any fun e' => e'.extension_type == e.extension_type)) := by
  induction prev with
  | nil => simp [extTypesNodup]
  | cons a r ih =>
    simp only [List.cons_append, extTypesNodup, List.any_append, List.any_cons, List.any_nil,
      Bool.or_false, ih]
    have hcomm :
        (e.extension_type == a.extension_type) = (a.extension_type == e.extension_type) := by
      by_cases h : e.extension_type = a.extension_type
      · rw [h]
      · simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]
    rw [hcomm]
    cases r.any (fun e' => e'.extension_type == a.extension_type) <;>
    cases (a.extension_type == e.extension_type) <;>
    cases extTypesNodup r <;>
    cases r.any (fun e' => e'.extension_type == e.extension_type) <;> decide

private theorem preSharedKeyIsLast_of_no_psk (prev : List Extension)
    (h : ∀ e ∈ prev, e.extension_type ≠ extTypePreSharedKey) :
    preSharedKeyIsLast prev = true := by
  induction prev with
  | nil => rfl
  | cons a r ih =>
    cases r with
    | nil => rfl
    | cons b r' =>
      dsimp only [preSharedKeyIsLast]
      have ha : (a.extension_type != extTypePreSharedKey) = true := by
        simp [h a (by simp)]
      rw [ha, Bool.true_and]
      exact ih (fun e hm => h e (by simp [hm]))

private theorem preSharedKeyIsLast_snoc_of_no_psk (prev : List Extension) (last : Extension)
    (h : ∀ e ∈ prev, e.extension_type ≠ extTypePreSharedKey) :
    preSharedKeyIsLast (prev ++ [last]) = true := by
  induction prev with
  | nil => rfl
  | cons a r ih =>
    cases hr : r ++ [last] with
    | nil => have := congrArg List.length hr; simp at this
    | cons b r' =>
      rw [List.cons_append, hr]; dsimp only [preSharedKeyIsLast]
      have ha : (a.extension_type != extTypePreSharedKey) = true := by simp [h a (by simp)]
      rw [ha, Bool.true_and, ← hr]
      exact ih (fun e hm => h e (by simp [hm]))

private theorem zeroPskChInfo_At_eq (p : BitVec 64) :
    Eq (zeroPskChInfo.At p) =
      (cell (t := i64) p 0#64 ⋆ cell (t := i64) (p + 8#64) 0#64 ⋆
       cell (t := i64) (p + 16#64) 0#64 ⋆ cell (t := i64) (p + 24#64) 0#64 ⋆
       cell (t := i64) (p + 32#64) 0#64 ⋆ cell (t := i64) (p + 40#64) 0#64 ⋆
       cell (t := i64) (p + 48#64) 0#64 ⋆ cell (t := i32) (p + 56#64) 0#32 ⋆
       cell (t := i16) (p + 60#64) 0#16 ⋆ cell (t := i8) (p + 62#64) 0#8 ⋆
       cell (t := i8) (p + 63#64) 0#8) := by
  have hz : zeroPskChInfo.toBytes =
      Int.toBytes 8 0 ++ Int.toBytes 8 0 ++ Int.toBytes 8 0 ++ Int.toBytes 8 0 ++
      Int.toBytes 8 0 ++ Int.toBytes 8 0 ++ Int.toBytes 8 0 ++ Int.toBytes 4 0 ++
      Int.toBytes 2 0 ++ Int.toBytes 1 0 ++ Int.toBytes 1 0 := by t_kernel_rfl
  have hc : ∀ (w n : Nat) (q : BitVec 64), (Ty.bits w).bytes = n → 8 * n = w →
      Eq ((Int.toBytes n 0).At q) = cell (t := .bits w) q (BitVec.ofNat w 0) := by
    intro w n q hn hw; subst hw; funext mx
    dsimp only [cell, bytes, Ty.bytes, Ty.size, toBits] at *
    have hnb : (8 * n + 7) / 8 = n := hn
    rw [hnb, BitVec.setWidth_eq]; simp
  change Eq (zeroPskChInfo.toBytes.At p) = _
  rw [hz]; simp only [List.append_assoc]
  rw [Mem.At_append_sep _ _ p (by decide), show (Int.toBytes 8 0).length = 8 from rfl,
    Mem.At_append_sep _ _ (p + 8#64) (by decide), show (Int.toBytes 8 0).length = 8 from rfl,
    BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl,
    Mem.At_append_sep _ _ (p + 16#64) (by decide), show (Int.toBytes 8 0).length = 8 from rfl,
    BitVec.add_assoc, show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl,
    Mem.At_append_sep _ _ (p + 24#64) (by decide), show (Int.toBytes 8 0).length = 8 from rfl,
    BitVec.add_assoc, show (24#64 : BitVec 64) + 8#64 = 32#64 from rfl,
    Mem.At_append_sep _ _ (p + 32#64) (by decide), show (Int.toBytes 8 0).length = 8 from rfl,
    BitVec.add_assoc, show (32#64 : BitVec 64) + 8#64 = 40#64 from rfl,
    Mem.At_append_sep _ _ (p + 40#64) (by decide), show (Int.toBytes 8 0).length = 8 from rfl,
    BitVec.add_assoc, show (40#64 : BitVec 64) + 8#64 = 48#64 from rfl,
    Mem.At_append_sep _ _ (p + 48#64) (by decide), show (Int.toBytes 8 0).length = 8 from rfl,
    BitVec.add_assoc, show (48#64 : BitVec 64) + 8#64 = 56#64 from rfl,
    Mem.At_append_sep _ _ (p + 56#64) (by decide), show (Int.toBytes 4 0).length = 4 from rfl,
    BitVec.add_assoc, show (56#64 : BitVec 64) + 4#64 = 60#64 from rfl,
    Mem.At_append_sep _ _ (p + 60#64) (by decide), show (Int.toBytes 2 0).length = 2 from rfl,
    BitVec.add_assoc, show (60#64 : BitVec 64) + 2#64 = 62#64 from rfl,
    Mem.At_append_sep _ _ (p + 62#64) (by decide), show (Int.toBytes 1 0).length = 1 from rfl,
    BitVec.add_assoc, show (62#64 : BitVec 64) + 1#64 = 63#64 from rfl,
    hc 64 8 _ rfl rfl, hc 64 8 _ rfl rfl, hc 64 8 _ rfl rfl, hc 64 8 _ rfl rfl,
    hc 64 8 _ rfl rfl, hc 64 8 _ rfl rfl, hc 64 8 _ rfl rfl, hc 32 4 _ rfl rfl,
    hc 16 2 _ rfl rfl, hc 8 1 _ rfl rfl, hc 8 1 _ rfl rfl]
  funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem region64_to_info_cells {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 64 ⋆ F) m) :
    ∃ (v0 v1 v2 v3 v4 v5 v6 : BitVec 64) (v7 : BitVec 32) (v8 : BitVec 16) (v9 v10 : BitVec 8),
      (cell (t := i64) p v0 ⋆ cell (t := i64) (p + 8#64) v1 ⋆
       cell (t := i64) (p + 16#64) v2 ⋆ cell (t := i64) (p + 24#64) v3 ⋆
       cell (t := i64) (p + 32#64) v4 ⋆ cell (t := i64) (p + 40#64) v5 ⋆
       cell (t := i64) (p + 48#64) v6 ⋆ cell (t := i32) (p + 56#64) v7 ⋆
       cell (t := i16) (p + 60#64) v8 ⋆ cell (t := i8) (p + 62#64) v9 ⋆
       cell (t := i8) (p + 63#64) v10 ⋆ F) m := by
  have hsp : region p 64 =
      (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆ region (p + 24#64) 8 ⋆
       region (p + 32#64) 8 ⋆ region (p + 40#64) 8 ⋆ region (p + 48#64) 8 ⋆
       region (p + 56#64) 4 ⋆ region (p + 60#64) 2 ⋆ region (p + 62#64) 1 ⋆
       region (p + 63#64) 1) := by
    have hsp1 : region p 64 = (region p 8 ⋆ region (p + 8#64) 56) :=
      RegionBytes.region_split_eq (by decide) (by decide)
    have hsp2 : region (p + 8#64) 56 = (region (p + 8#64) 8 ⋆ region (p + 16#64) 48) := by
      have h := RegionBytes.region_split_eq (a := p + 8#64) (n := 56) (n1 := 8) (n2 := 48)
        (by decide) (by decide)
      rwa [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl] at h
    have hsp3 : region (p + 16#64) 48 = (region (p + 16#64) 8 ⋆ region (p + 24#64) 40) := by
      have h := RegionBytes.region_split_eq (a := p + 16#64) (n := 48) (n1 := 8) (n2 := 40)
        (by decide) (by decide)
      rwa [BitVec.add_assoc, show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl] at h
    have hsp4 : region (p + 24#64) 40 = (region (p + 24#64) 8 ⋆ region (p + 32#64) 32) := by
      have h := RegionBytes.region_split_eq (a := p + 24#64) (n := 40) (n1 := 8) (n2 := 32)
        (by decide) (by decide)
      rwa [BitVec.add_assoc, show (24#64 : BitVec 64) + 8#64 = 32#64 from rfl] at h
    have hsp5 : region (p + 32#64) 32 = (region (p + 32#64) 8 ⋆ region (p + 40#64) 24) := by
      have h := RegionBytes.region_split_eq (a := p + 32#64) (n := 32) (n1 := 8) (n2 := 24)
        (by decide) (by decide)
      rwa [BitVec.add_assoc, show (32#64 : BitVec 64) + 8#64 = 40#64 from rfl] at h
    have hsp6 : region (p + 40#64) 24 = (region (p + 40#64) 8 ⋆ region (p + 48#64) 16) := by
      have h := RegionBytes.region_split_eq (a := p + 40#64) (n := 24) (n1 := 8) (n2 := 16)
        (by decide) (by decide)
      rwa [BitVec.add_assoc, show (40#64 : BitVec 64) + 8#64 = 48#64 from rfl] at h
    have hsp7 : region (p + 48#64) 16 = (region (p + 48#64) 8 ⋆ region (p + 56#64) 8) := by
      have h := RegionBytes.region_split_eq (a := p + 48#64) (n := 16) (n1 := 8) (n2 := 8)
        (by decide) (by decide)
      rwa [BitVec.add_assoc, show (48#64 : BitVec 64) + 8#64 = 56#64 from rfl] at h
    have hsp8 : region (p + 56#64) 8 = (region (p + 56#64) 4 ⋆ region (p + 60#64) 4) := by
      have h := RegionBytes.region_split_eq (a := p + 56#64) (n := 8) (n1 := 4) (n2 := 4)
        (by decide) (by decide)
      rwa [BitVec.add_assoc, show (56#64 : BitVec 64) + 4#64 = 60#64 from rfl] at h
    have hsp9 : region (p + 60#64) 4 = (region (p + 60#64) 2 ⋆ region (p + 62#64) 2) := by
      have h := RegionBytes.region_split_eq (a := p + 60#64) (n := 4) (n1 := 2) (n2 := 2)
        (by decide) (by decide)
      rwa [BitVec.add_assoc, show (60#64 : BitVec 64) + 2#64 = 62#64 from rfl] at h
    have hsp10 : region (p + 62#64) 2 = (region (p + 62#64) 1 ⋆ region (p + 63#64) 1) := by
      have h := RegionBytes.region_split_eq (a := p + 62#64) (n := 2) (n1 := 1) (n2 := 1)
        (by decide) (by decide)
      rwa [BitVec.add_assoc, show (62#64 : BitVec 64) + 1#64 = 63#64 from rfl] at h
    rw [hsp1, hsp2, hsp3, hsp4, hsp5, hsp6, hsp7, hsp8, hsp9, hsp10]
    funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [hsp] at hm
  obtain ⟨v0, h0⟩ := region_to_cell_bits (w := 64) rfl rfl (by fperm hm : (region p 8 ⋆ _) m)
  obtain ⟨v1, h1⟩ := region_to_cell_bits (w := 64) rfl rfl
    (by fperm h0 : (region (p + 8#64) 8 ⋆ _) m)
  obtain ⟨v2, h2⟩ := region_to_cell_bits (w := 64) rfl rfl
    (by fperm h1 : (region (p + 16#64) 8 ⋆ _) m)
  obtain ⟨v3, h3⟩ := region_to_cell_bits (w := 64) rfl rfl
    (by fperm h2 : (region (p + 24#64) 8 ⋆ _) m)
  obtain ⟨v4, h4⟩ := region_to_cell_bits (w := 64) rfl rfl
    (by fperm h3 : (region (p + 32#64) 8 ⋆ _) m)
  obtain ⟨v5, h5⟩ := region_to_cell_bits (w := 64) rfl rfl
    (by fperm h4 : (region (p + 40#64) 8 ⋆ _) m)
  obtain ⟨v6, h6⟩ := region_to_cell_bits (w := 64) rfl rfl
    (by fperm h5 : (region (p + 48#64) 8 ⋆ _) m)
  obtain ⟨v7, h7⟩ := region_to_cell_bits (w := 32) rfl rfl
    (by fperm h6 : (region (p + 56#64) 4 ⋆ _) m)
  obtain ⟨v8, h8⟩ := region_to_cell_bits (w := 16) rfl rfl
    (by fperm h7 : (region (p + 60#64) 2 ⋆ _) m)
  obtain ⟨v9, h9⟩ := region_to_cell_bits (w := 8) rfl rfl
    (by fperm h8 : (region (p + 62#64) 1 ⋆ _) m)
  obtain ⟨v10, h10⟩ := region_to_cell_bits (w := 8) rfl rfl
    (by fperm h9 : (region (p + 63#64) 1 ⋆ _) m)
  exact ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, by fperm h10⟩

private theorem ch_br_from_info {ro : RoState} {infoPtr extsPtr : BitVec 64}
    {infoL : BSSL_PSK_CH_INFO} {bs : List UInt8} {R : Mem 64 → Prop} {m mL m_rem : Mem 64}
    (hm_eq : (region infoPtr 64 ⋆ Eq m_rem) m) (hRm : R m_rem)
    (hmL : (Eq (infoL.At infoPtr) ⋆ Eq m_rem) mL)
    (hfr : FrameBytesReadable ro m R extsPtr bs) :
    BytesReadable ro mL extsPtr bs := by
  rcases hfr with hram | ⟨hdi, R_ro, hroM⟩
  · left; obtain ⟨R', hR'⟩ := hram m_rem hRm
    have h1 := sep_mono_r (fun _ heq => heq ▸ hR') hmL
    exact ⟨Eq (infoL.At infoPtr) ⋆ R', by fperm h1⟩
  · right; refine ⟨?_, R_ro, hroM⟩
    have hro_i := region_inter_ro_of_mem_disj hdi hm_eq
    rcases sep_iff.mp hm_eq with ⟨_, _, hu0, _, _, rfl⟩
    have hro_rem : m_rem.inter ro.mem = ∅ :=
      Tls13Enc.mem_inter_empty_iff.mpr fun k hk =>
        Tls13Enc.mem_inter_empty_iff.mp hdi k (hu0 ▸ mem_union_iff.mpr (Or.inr hk))
    exact inter_ro_empty_of_sep hro_rem
      (by have := bytes_At_to_region (BSSL_PSK_CH_INFO.toBytes_length infoL) hmL; fperm this) hro_i

private theorem ch_fr_from_info {ro : RoState} {infoPtr extsPtr : BitVec 64}
    {infoL : BSSL_PSK_CH_INFO} {bs : List UInt8} {R : Mem 64 → Prop} {m mL m_rem : Mem 64}
    (hm_eq : (region infoPtr 64 ⋆ Eq m_rem) m) (hRm : R m_rem)
    (hmL : (Eq (infoL.At infoPtr) ⋆ Eq m_rem) mL)
    (hfr : FrameBytesReadable ro m R extsPtr bs) :
    FrameBytesReadable ro mL (Eq m_rem) extsPtr bs := by
  rcases hfr with hram | ⟨hdi, R_ro, hroM⟩
  · left; intro mr hmr; subst hmr; exact hram m_rem hRm
  · right; refine ⟨?_, R_ro, hroM⟩
    have hro_i := region_inter_ro_of_mem_disj hdi hm_eq
    rcases sep_iff.mp hm_eq with ⟨_, _, hu0, _, _, rfl⟩
    have hro_rem : m_rem.inter ro.mem = ∅ :=
      Tls13Enc.mem_inter_empty_iff.mpr fun k hk =>
        Tls13Enc.mem_inter_empty_iff.mp hdi k (hu0 ▸ mem_union_iff.mpr (Or.inr hk))
    exact inter_ro_empty_of_sep hro_rem
      (by have := bytes_At_to_region (BSSL_PSK_CH_INFO.toBytes_length infoL) hmL; fperm this) hro_i

/-- Loop invariant predicate for `bssl_tls13_parse_ch_psk_exts`. -/
private def ChPskLoopInv (infoPtr : BitVec 64) (bs : List UInt8) (m_rem : Mem 64)
    (posBv : BitVec 64) (mL : Mem 64) : Prop :=
  ∃ (infoL : BSSL_PSK_CH_INFO) (prevExts : List Extension)
    (modes? : Option PskKeyExchangeModes) (psk? : Option PreSharedKeyClientHello),
    posBv.toNat ≤ bs.length ∧
    bs.take posBv.toNat = encodeExtensions prevExts ∧
    (∀ e ∈ prevExts, e.extension_data.length < 65536) ∧
    extTypesNodup prevExts = true ∧
    (posBv.toNat < bs.length → ∀ e ∈ prevExts, e.extension_type ≠ extTypePreSharedKey) ∧
    (posBv.toNat = bs.length → preSharedKeyIsLast prevExts = true) ∧
    (prevExts.find? (·.extension_type == extTypePskKeyExchangeModes)).isSome = modes?.isSome ∧
    (∀ me, prevExts.find? (·.extension_type == extTypePskKeyExchangeModes) = some me →
      PskKeyExchangeModes.decode me.extension_data = modes?) ∧
    (prevExts.find? (·.extension_type == extTypePreSharedKey)).isSome = psk?.isSome ∧
    (∀ pe, prevExts.find? (·.extension_type == extTypePreSharedKey) = some pe →
      PreSharedKeyClientHello.decode pe.extension_data = psk?) ∧
    ((infoL.flags &&& 1#8) ≠ 0#8 ↔ psk?.isSome = true) ∧
    ((infoL.flags &&& 2#8) ≠ 0#8 ↔ modes?.isSome = true) ∧
    ((infoL.flags &&& 4#8) ≠ 0#8 ↔ (modes?.map (·.acceptsPskDheKe)).getD false = true) ∧
    (Eq (infoL.At infoPtr) ⋆ Eq m_rem) mL

private theorem ch_psk_flags_or2 (f : BitVec 8) :
    ((f ||| 2#8) &&& 1#8) = (f &&& 1#8) ∧
    ((f ||| 2#8) &&& 2#8) ≠ 0#8 ∧
    ((f ||| 2#8) &&& 4#8) = (f &&& 4#8) := by
  revert f; decide

private theorem ch_psk_flags_or4 (f : BitVec 8) :
    ((f ||| 4#8) &&& 1#8) = (f &&& 1#8) ∧
    ((f ||| 4#8) &&& 2#8) = (f &&& 2#8) ∧
    ((f ||| 4#8) &&& 4#8) ≠ 0#8 := by
  revert f; decide

private theorem ch_psk_flags_or1 (f : BitVec 8) :
    ((f ||| 1#8) &&& 1#8) ≠ 0#8 ∧
    ((f ||| 1#8) &&& 2#8) = (f &&& 2#8) ∧
    ((f ||| 1#8) &&& 4#8) = (f &&& 4#8) := by
  revert f; decide

private theorem bv8_or_prom1 (f : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 32 f ||| 1#32) = f ||| 1#8 := by revert f; decide

private theorem bv8_or_prom2 (f : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 32 f ||| 2#32) = f ||| 2#8 := by revert f; decide

private theorem bv8_or_prom4 (f : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 32 f ||| 4#32) = f ||| 4#8 := by revert f; decide

private theorem bv8_and_prom1 (f : BitVec 8) :
    (BitVec.setWidth 32 f &&& 1#32) = 0#32 ↔ (f &&& 1#8) = 0#8 := by revert f; decide

private theorem bv8_and_prom2 (f : BitVec 8) :
    (BitVec.setWidth 32 f &&& 2#32) = 0#32 ↔ (f &&& 2#8) = 0#8 := by revert f; decide

private theorem ch_psk_body_decode_lt4_none {bs : List UInt8} (hlt : bs.length < 4) :
    PreSharedKeyClientHello.decode bs = none := by
  unfold PreSharedKeyClientHello.decode
  cases bs with
  | nil => rfl
  | cons a r1 => cases r1 with
    | nil => rfl
    | cons b r2 =>
      dsimp only
      have hc : (((a.toNat * 256 + b.toNat) == 0) ||
          decide ((a.toNat * 256 + b.toNat) + 2 > r2.length)) = true := by
        simp at hlt; simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
      rw [hc]; rfl

private theorem ch_psk_find_append_none {xs ys : List Extension} {p : Extension → Bool}
    (h : xs.any p = false) : (xs ++ ys).find? p = ys.find? p := by
  induction xs with
  | nil => rfl
  | cons a r ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    simp only [List.cons_append, List.find?_cons, h.1]
    exact ih h.2

private theorem ch_psk_find_append_some {xs ys : List Extension} {p : Extension → Bool}
    {e : Extension} (h : xs.find? p = some e) : (xs ++ ys).find? p = some e := by
  induction xs with
  | nil => simp at h
  | cons a r ih =>
    simp only [List.cons_append, List.find?_cons] at h ⊢
    cases hpa : p a
    · simp only [hpa] at h ⊢; exact ih h
    · simp only [hpa] at h ⊢; exact h

private theorem ch_psk_find_snoc_ne {xs : List Extension} {e : Extension} {p : Extension → Bool}
    (hp : p e = false) : (xs ++ [e]).find? p = xs.find? p := by
  induction xs with
  | nil => simp [List.find?, hp]
  | cons a r ih =>
    simp only [List.cons_append, List.find?_cons]
    cases p a <;> simp [ih]

private theorem ch_psk_preSharedKeyIsLast_false_of_mid (prev : List Extension) (e : Extension)
    (rt : List Extension) (he : e.extension_type = extTypePreSharedKey) (hrt : rt ≠ []) :
    preSharedKeyIsLast (prev ++ e :: rt) = false := by
  induction prev with
  | nil =>
    cases rt with
    | nil => exact absurd rfl hrt
    | cons a rt' => simp [preSharedKeyIsLast, he]
  | cons a r ih =>
    cases hr : r ++ e :: rt with
    | nil => have := congrArg List.length hr; simp at this
    | cons b r' =>
      rw [List.cons_append, hr]; dsimp only [preSharedKeyIsLast]
      rw [← hr, ih, Bool.and_false]

private theorem ch_psk_validate_err_modes_none (prev : List Extension) (e : Extension)
    (rt : List Extension) (he : e.extension_type = extTypePskKeyExchangeModes)
    (hnone : PskKeyExchangeModes.decode e.extension_data = none)
    (hnoPrev : (prev.any fun x => x.extension_type == extTypePskKeyExchangeModes) = false) :
    ∃ al, validateClientHelloPskExts (prev ++ e :: rt) = .err al := by
  unfold validateClientHelloPskExts
  by_cases h1 : (!extTypesNodup (prev ++ e :: rt)) = true
  · exact ⟨.illegal_parameter, by rw [ite_eq_left h1]⟩
  rw [ite_eq_right h1]
  by_cases h2 : (!preSharedKeyIsLast (prev ++ e :: rt)) = true
  · exact ⟨.illegal_parameter, by rw [ite_eq_left h2]⟩
  rw [ite_eq_right h2]
  have hfm : (prev ++ e :: rt).find? (·.extension_type == extTypePskKeyExchangeModes) = some e := by
    rw [ch_psk_find_append_none hnoPrev]; simp [List.find?, he]
  rw [hfm]; dsimp only
  cases (prev ++ e :: rt).find? (·.extension_type == extTypePreSharedKey) <;>
    simp [hnone]

private theorem ch_psk_validate_err_psk_none (prev : List Extension) (e : Extension)
    (he : e.extension_type = extTypePreSharedKey)
    (hnone : PreSharedKeyClientHello.decode e.extension_data = none)
    (hnoPrev : (prev.any fun x => x.extension_type == extTypePreSharedKey) = false) :
    ∃ al, validateClientHelloPskExts (prev ++ [e]) = .err al := by
  unfold validateClientHelloPskExts
  by_cases h1 : (!extTypesNodup (prev ++ [e])) = true
  · exact ⟨.illegal_parameter, by rw [ite_eq_left h1]⟩
  rw [ite_eq_right h1]
  by_cases h2 : (!preSharedKeyIsLast (prev ++ [e])) = true
  · exact ⟨.illegal_parameter, by rw [ite_eq_left h2]⟩
  rw [ite_eq_right h2]
  have hfp : (prev ++ [e]).find? (·.extension_type == extTypePreSharedKey) = some e := by
    rw [ch_psk_find_append_none hnoPrev]; simp [List.find?, he]
  rw [hfp]; dsimp only
  cases (prev ++ [e]).find? (·.extension_type == extTypePskKeyExchangeModes) with
  | none => exact ⟨.missing_extension, rfl⟩
  | some me =>
    dsimp only; rw [hnone]
    cases PskKeyExchangeModes.decode me.extension_data <;> exact ⟨.decode_error, rfl⟩

private theorem ch_psk_modes_decode_none {bs : List UInt8} {pos el : Nat}
    (hfit : pos + 4 + el ≤ bs.length)
    (hbad : el < 2 ∨ (bs.getD (pos + 4) 0).toNat = 0 ∨
      1 + (bs.getD (pos + 4) 0).toNat ≠ el) :
    PskKeyExchangeModes.decode ((bs.drop (pos + 4)).take el) = none := by
  cases el with
  | zero => rfl
  | succ el' =>
    have hlt : pos + 4 < bs.length := by omega
    rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons]
    dsimp only [PskKeyExchangeModes.decode]
    have hg : bs[pos + 4] = bs.getD (pos + 4) 0 := by
      simp [List.getD, List.getElem?_eq_getElem hlt]
    rw [hg, List.length_take_of_le (by rw [List.length_drop]; omega)]
    have hcond : (decide ((bs.getD (pos + 4) 0).toNat > 0) &&
        (el' == (bs.getD (pos + 4) 0).toNat)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
      rcases hbad with h1 | h1 | h1
      · by_cases hz : (bs.getD (pos + 4) 0).toNat = 0
        · left; omega
        · right; omega
      · left; omega
      · right; omega
    change (if (decide ((bs.getD (pos + 4) 0).toNat > 0) &&
        (el' == (bs.getD (pos + 4) 0).toNat)) = true then _ else none) = none
    rw [hcond]; rfl

private theorem ch_psk_modes_decode_some {bs : List UInt8} {pos el : Nat}
    (hfit : pos + 4 + el ≤ bs.length) (hge2 : 2 ≤ el)
    (_hmlNz : (bs.getD (pos + 4) 0).toNat ≠ 0)
    (hmlEq : 1 + (bs.getD (pos + 4) 0).toNat = el) :
    PskKeyExchangeModes.decode ((bs.drop (pos + 4)).take el) =
      some { ke_modes := (bs.drop (pos + 5)).take (bs.getD (pos + 4) 0).toNat } := by
  have hlt : pos + 4 < bs.length := by omega
  have helS : el = (bs.getD (pos + 4) 0).toNat + 1 := by omega
  rw [helS, List.drop_eq_getElem_cons hlt, List.take_succ_cons]
  dsimp only [PskKeyExchangeModes.decode]
  have hg : bs[pos + 4] = bs.getD (pos + 4) 0 := by
    simp [List.getD, List.getElem?_eq_getElem hlt]
  rw [hg, List.length_take_of_le (by rw [List.length_drop]; omega)]
  have hcond : (decide ((bs.getD (pos + 4) 0).toNat > 0) &&
      ((bs.getD (pos + 4) 0).toNat == (bs.getD (pos + 4) 0).toNat)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_self_eq_true, and_true]; omega
  change (if (decide ((bs.getD (pos + 4) 0).toNat > 0) &&
      ((bs.getD (pos + 4) 0).toNat == (bs.getD (pos + 4) 0).toNat)) = true then _ else none) = _
  rw [hcond]; rfl

private theorem ch_psk_acceptsDhe_eq_any (ms : List UInt8) :
    PskKeyExchangeModes.acceptsPskDheKe { ke_modes := ms } = ms.any (· == 1) := by
  dsimp only [PskKeyExchangeModes.acceptsPskDheKe, pskModeDheKe]
  induction ms with
  | nil => rfl
  | cons a r ih =>
    simp only [List.contains_cons, List.any_cons, ih]
    by_cases h : a = 1
    · subst h; simp
    · simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]

private theorem ch_psk_take_succ_any (bs : List UInt8) (off k : Nat)
    (hk : off + k < bs.length) :
    ((bs.drop off).take (k + 1)).any (· == 1) =
      (((bs.drop off).take k).any (· == 1) || (bs.getD (off + k) 0 == 1)) := by
  have hlt : k < (bs.drop off).length := by rw [List.length_drop]; omega
  rw [List.take_succ_eq_append_getElem hlt, List.any_append, List.any_cons, List.any_nil,
    Bool.or_false]
  congr 2
  simp [List.getD, List.getElem?_eq_getElem hk, List.getElem_drop]

private theorem ch_psk_decode_nonempty_of_drop_ne_nil {bs : List UInt8} {off : Nat}
    {rt : List Extension} (hlt : off < bs.length)
    (hdec : decodeExtensions (bs.drop off) = some rt) : rt ≠ [] := by
  intro hnil; subst hnil
  have hne : bs.drop off ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
  unfold decodeExtensions at hdec
  cases hd : bs.drop off with
  | nil => exact hne hd
  | cons a r0 =>
    rw [hd] at hdec
    cases r0 with
    | nil => simp [decodeExtensionsAux] at hdec
    | cons b r1 => cases r1 with
      | nil => simp [decodeExtensionsAux] at hdec
      | cons c r2 => cases r2 with
        | nil => simp [decodeExtensionsAux] at hdec
        | cons d r3 =>
          rw [show (a :: b :: c :: d :: r3).length = (r3.length + 3) + 1 from rfl] at hdec
          unfold decodeExtensionsAux at hdec; dsimp only at hdec
          split at hdec
          · cases hrec : decodeExtensionsAux (r3.drop (c.toNat * 256 + d.toNat)) (r3.length + 3) <;>
              rw [hrec] at hdec <;> cases hdec
          · cases hdec

private theorem ch_psk_dec_tail_step {bs : List UInt8} {prevExts : List Extension}
    {pos el : Nat} {etBv : BitVec 16} (hfit : pos + 4 + el ≤ bs.length)
    (hetNat : etBv.toNat = cwReadU16Nat bs pos) (helEq : el = cwReadU16Nat bs (pos + 2))
    (hdecSplit : ∀ exts, decodeExtensions bs = some exts →
      ∃ tail, decodeExtensions (bs.drop pos) = some tail ∧ exts = prevExts ++ tail) :
    let curExt : Extension :=
      { extension_type := UInt16.ofBitVec etBv
        extension_data := (bs.drop (pos + 4)).take el }
    ∀ exts, decodeExtensions bs = some exts →
      ∃ restTail, decodeExtensions (bs.drop (pos + 4 + el)) = some restTail ∧
        exts = prevExts ++ curExt :: restTail := by
  intro curExt exts hdec
  obtain ⟨tail, hdt, rfl⟩ := hdecSplit exts hdec
  have hdropCons : bs.drop pos =
      bs.getD pos 0 :: bs.getD (pos + 1) 0 :: bs.getD (pos + 2) 0 :: bs.getD (pos + 3) 0 ::
      bs.drop (pos + 4) := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
      List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
    simp [List.getD, List.getElem?_eq_getElem (by omega : pos < bs.length),
      List.getElem?_eq_getElem (by omega : pos + 1 < bs.length),
      List.getElem?_eq_getElem (by omega : pos + 2 < bs.length),
      List.getElem?_eq_getElem (by omega : pos + 3 < bs.length)]
  have hcurType : curExt.extension_type.toNat = cwReadU16Nat bs pos := hetNat
  have hcurEq : UInt16.ofNat ((bs.getD pos 0).toNat * 256 + (bs.getD (pos + 1) 0).toNat) =
      curExt.extension_type := by
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change ((bs.getD pos 0).toNat * 256 + (bs.getD (pos + 1) 0).toNat) % 65536 =
      curExt.extension_type.toNat
    have hlt65 : (bs.getD pos 0).toNat * 256 + (bs.getD (pos + 1) 0).toNat < 65536 := by
      change cwReadU16Nat bs pos < 65536; rw [← hetNat]; exact etBv.isLt
    rw [hcurType, Nat.mod_eq_of_lt hlt65]; rfl
  have helNat : (bs.getD (pos + 2) 0).toNat * 256 + (bs.getD (pos + 3) 0).toNat = el := by
    rw [helEq]; rfl
  unfold decodeExtensions at hdt
  rw [hdropCons] at hdt
  rw [show (bs.getD pos 0 :: bs.getD (pos + 1) 0 :: bs.getD (pos + 2) 0 ::
      bs.getD (pos + 3) 0 :: bs.drop (pos + 4)).length =
      ((bs.drop (pos + 4)).length + 3) + 1 from rfl] at hdt
  unfold decodeExtensionsAux at hdt; dsimp only at hdt
  rw [helNat, ite_eq_left (by rw [List.length_drop]; omega), List.drop_drop,
    decodeExtAux_fuel_irrel_ch (bs.drop (pos + 4 + el)).length _ _
      (bs.drop (pos + 4 + el)).length rfl
      (by rw [List.length_drop, List.length_drop]; omega) (Nat.le_refl _), hcurEq] at hdt
  cases hrd : decodeExtensions (bs.drop (pos + 4 + el)) with
  | none =>
    change (match decodeExtensions (bs.drop (pos + 4 + el)) with
      | some t => some (curExt :: t) | none => none) = some tail at hdt
    rw [hrd] at hdt; cases hdt
  | some rt =>
    change (match decodeExtensions (bs.drop (pos + 4 + el)) with
      | some t => some (curExt :: t) | none => none) = some tail at hdt
    rw [hrd] at hdt; simp only [Option.some.injEq] at hdt
    exact ⟨rt, rfl, by rw [hdt]⟩

private theorem ch_psk_prev_snoc {bs : List UInt8} {prevExts : List Extension}
    {pos : Nat} {etBv : BitVec 16}
    (hfit : pos + 4 + cwReadU16Nat bs (pos + 2) ≤ bs.length)
    (hprev : bs.take pos = encodeExtensions prevExts)
    (hetNat : etBv.toNat = cwReadU16Nat bs pos) :
    let el := cwReadU16Nat bs (pos + 2)
    let curExt : Extension :=
      { extension_type := UInt16.ofBitVec etBv
        extension_data := (bs.drop (pos + 4)).take el }
    bs.take (pos + 4 + el) = encodeExtensions (prevExts ++ [curExt]) := by
  intro el curExt
  have hdropCons : bs.drop pos =
      bs.getD pos 0 :: bs.getD (pos + 1) 0 :: bs.getD (pos + 2) 0 :: bs.getD (pos + 3) 0 ::
      bs.drop (pos + 4) := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
      List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
    simp [List.getD, List.getElem?_eq_getElem (by omega : pos < bs.length),
      List.getElem?_eq_getElem (by omega : pos + 1 < bs.length),
      List.getElem?_eq_getElem (by omega : pos + 2 < bs.length),
      List.getElem?_eq_getElem (by omega : pos + 3 < bs.length)]
  have hsp : bs.take (pos + 4 + el) = bs.take pos ++ (bs.drop pos).take (4 + el) := by
    rw [← List.take_append_drop pos (bs.take (pos + 4 + el)), List.take_take,
      Nat.min_eq_left (by omega), List.drop_take, show pos + 4 + el - pos = 4 + el by omega]
  rw [hsp, hprev]
  simp only [encodeExtensions, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Extension.encode, vecU16]
  congr 1
  rw [hdropCons, Nat.add_comm 4 el]; simp only [List.take_succ_cons]
  have he16 : ∀ x y : UInt8, encodeU16BE (x.toNat * 256 + y.toNat) = [x, y] := by
    intro x y
    have hx := x.toBitVec.isLt; have hy := y.toBitVec.isLt
    dsimp only [encodeU16BE]; congr 1
    · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change ((x.toNat * 256 + y.toNat) / 256 % 256) % 256 = x.toNat
      dsimp only [UInt8.toNat] at hx hy ⊢; omega
    · congr 1; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change ((x.toNat * 256 + y.toNat) % 256) % 256 = y.toNat
      dsimp only [UInt8.toNat] at hx hy ⊢; omega
  have hcurDataL : curExt.extension_data.length = el :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have hcurType : curExt.extension_type.toNat = cwReadU16Nat bs pos := hetNat
  rw [hcurType, hcurDataL]
  dsimp only [el, cwReadU16Nat, curExt]
  rw [he16, he16]; rfl

private theorem ch_psk_inv_snoc_other {infoPtr posNext : BitVec 64} {bs : List UInt8}
    {m_rem mL : Mem 64} {infoL : BSSL_PSK_CH_INFO} {prevExts : List Extension}
    {curExt : Extension} {modes? : Option PskKeyExchangeModes}
    {psk? : Option PreSharedKeyClientHello}
    (hposLe : posNext.toNat ≤ bs.length)
    (hprev' : bs.take posNext.toNat = encodeExtensions (prevExts ++ [curExt]))
    (hbound' : ∀ e ∈ prevExts ++ [curExt], e.extension_data.length < 65536)
    (hnodup' : extTypesNodup (prevExts ++ [curExt]) = true)
    (hnoPsk : ∀ e ∈ prevExts, e.extension_type ≠ extTypePreSharedKey)
    (hneM : curExt.extension_type ≠ extTypePskKeyExchangeModes)
    (hneP : curExt.extension_type ≠ extTypePreSharedKey)
    (hmodesSome : (prevExts.find? (·.extension_type == extTypePskKeyExchangeModes)).isSome =
      modes?.isSome)
    (hmodesDec : ∀ me, prevExts.find? (·.extension_type == extTypePskKeyExchangeModes) = some me →
      PskKeyExchangeModes.decode me.extension_data = modes?)
    (hpskSome : (prevExts.find? (·.extension_type == extTypePreSharedKey)).isSome = psk?.isSome)
    (hpskDec : ∀ pe, prevExts.find? (·.extension_type == extTypePreSharedKey) = some pe →
      PreSharedKeyClientHello.decode pe.extension_data = psk?)
    (hfl1 : (infoL.flags &&& 1#8) ≠ 0#8 ↔ psk?.isSome = true)
    (hfl2 : (infoL.flags &&& 2#8) ≠ 0#8 ↔ modes?.isSome = true)
    (hfl4 : (infoL.flags &&& 4#8) ≠ 0#8 ↔ (modes?.map (·.acceptsPskDheKe)).getD false = true)
    (hmL : (Eq (infoL.At infoPtr) ⋆ Eq m_rem) mL) :
    ChPskLoopInv infoPtr bs m_rem posNext mL := by
  have hfm : (prevExts ++ [curExt]).find? (·.extension_type == extTypePskKeyExchangeModes) =
      prevExts.find? (·.extension_type == extTypePskKeyExchangeModes) :=
    ch_psk_find_snoc_ne (by simp [hneM])
  have hfp : (prevExts ++ [curExt]).find? (·.extension_type == extTypePreSharedKey) =
      prevExts.find? (·.extension_type == extTypePreSharedKey) :=
    ch_psk_find_snoc_ne (by simp [hneP])
  have hnoPsk' : ∀ e ∈ prevExts ++ [curExt], e.extension_type ≠ extTypePreSharedKey := by
    intro e hm; rcases List.mem_append.mp hm with h1 | h2
    · exact hnoPsk e h1
    · rw [List.mem_singleton.mp h2]; exact hneP
  refine ⟨infoL, prevExts ++ [curExt], modes?, psk?, hposLe, hprev', hbound', hnodup',
    fun _ => hnoPsk', fun _ => preSharedKeyIsLast_of_no_psk _ hnoPsk',
    by rw [hfm]; exact hmodesSome, fun me h => hmodesDec me (by rwa [hfm] at h),
    by rw [hfp]; exact hpskSome, fun pe h => hpskDec pe (by rwa [hfp] at h),
    hfl1, hfl2, hfl4, hmL⟩

private theorem ch_psk_inv_snoc_modes {infoPtr posNext : BitVec 64} {bs : List UInt8}
    {m_rem mK : Mem 64} {infoK : BSSL_PSK_CH_INFO} {prevExts : List Extension}
    {curExt : Extension} {modes : PskKeyExchangeModes} {psk? : Option PreSharedKeyClientHello}
    (hposLe : posNext.toNat ≤ bs.length)
    (hprev' : bs.take posNext.toNat = encodeExtensions (prevExts ++ [curExt]))
    (hbound' : ∀ e ∈ prevExts ++ [curExt], e.extension_data.length < 65536)
    (hnodup' : extTypesNodup (prevExts ++ [curExt]) = true)
    (hnoPsk : ∀ e ∈ prevExts, e.extension_type ≠ extTypePreSharedKey)
    (heqM : curExt.extension_type = extTypePskKeyExchangeModes)
    (hdupF : (prevExts.any fun e => e.extension_type == curExt.extension_type) = false)
    (hdecM : PskKeyExchangeModes.decode curExt.extension_data = some modes)
    (hpskSome : (prevExts.find? (·.extension_type == extTypePreSharedKey)).isSome = psk?.isSome)
    (hpskDec : ∀ pe, prevExts.find? (·.extension_type == extTypePreSharedKey) = some pe →
      PreSharedKeyClientHello.decode pe.extension_data = psk?)
    (hfl1 : (infoK.flags &&& 1#8) ≠ 0#8 ↔ psk?.isSome = true)
    (hfl2 : (infoK.flags &&& 2#8) ≠ 0#8)
    (hfl4 : (infoK.flags &&& 4#8) ≠ 0#8 ↔ modes.acceptsPskDheKe = true)
    (hmK : (Eq (infoK.At infoPtr) ⋆ Eq m_rem) mK) :
    ChPskLoopInv infoPtr bs m_rem posNext mK := by
  have hneP : curExt.extension_type ≠ extTypePreSharedKey := by rw [heqM]; decide
  have hfm : (prevExts ++ [curExt]).find? (·.extension_type == extTypePskKeyExchangeModes) =
      some curExt := by
    rw [ch_psk_find_append_none (by simpa [heqM] using hdupF)]; simp [List.find?, heqM]
  have hfp : (prevExts ++ [curExt]).find? (·.extension_type == extTypePreSharedKey) =
      prevExts.find? (·.extension_type == extTypePreSharedKey) :=
    ch_psk_find_snoc_ne (by simp [hneP])
  have hnoPsk' : ∀ e ∈ prevExts ++ [curExt], e.extension_type ≠ extTypePreSharedKey := by
    intro e hm; rcases List.mem_append.mp hm with h1 | h2
    · exact hnoPsk e h1
    · rw [List.mem_singleton.mp h2]; exact hneP
  refine ⟨infoK, prevExts ++ [curExt], some modes, psk?, hposLe, hprev', hbound', hnodup',
    fun _ => hnoPsk', fun _ => preSharedKeyIsLast_of_no_psk _ hnoPsk',
    by rw [hfm]; rfl, fun me h => by rw [hfm] at h; cases h; exact hdecM,
    by rw [hfp]; exact hpskSome, fun pe h => hpskDec pe (by rwa [hfp] at h),
    hfl1, by simp [hfl2], by simpa using hfl4, hmK⟩

private theorem ch_psk_inv_snoc_psk {infoPtr posNext : BitVec 64} {bs : List UInt8}
    {m_rem mP : Mem 64} {infoP : BSSL_PSK_CH_INFO} {prevExts : List Extension}
    {curExt : Extension} {modes? : Option PskKeyExchangeModes} {psk : PreSharedKeyClientHello}
    (hposEq : posNext.toNat = bs.length)
    (hprev' : bs.take posNext.toNat = encodeExtensions (prevExts ++ [curExt]))
    (hbound' : ∀ e ∈ prevExts ++ [curExt], e.extension_data.length < 65536)
    (hnodup' : extTypesNodup (prevExts ++ [curExt]) = true)
    (hnoPsk : ∀ e ∈ prevExts, e.extension_type ≠ extTypePreSharedKey)
    (heqP : curExt.extension_type = extTypePreSharedKey)
    (hdupF : (prevExts.any fun e => e.extension_type == curExt.extension_type) = false)
    (hdecP : PreSharedKeyClientHello.decode curExt.extension_data = some psk)
    (hmodesSome : (prevExts.find? (·.extension_type == extTypePskKeyExchangeModes)).isSome =
      modes?.isSome)
    (hmodesDec : ∀ me, prevExts.find? (·.extension_type == extTypePskKeyExchangeModes) = some me →
      PskKeyExchangeModes.decode me.extension_data = modes?)
    (hfl1 : (infoP.flags &&& 1#8) ≠ 0#8)
    (hfl2 : (infoP.flags &&& 2#8) ≠ 0#8 ↔ modes?.isSome = true)
    (hfl4 : (infoP.flags &&& 4#8) ≠ 0#8 ↔ (modes?.map (·.acceptsPskDheKe)).getD false = true)
    (hmP : (Eq (infoP.At infoPtr) ⋆ Eq m_rem) mP) :
    ChPskLoopInv infoPtr bs m_rem posNext mP := by
  have hneM : curExt.extension_type ≠ extTypePskKeyExchangeModes := by rw [heqP]; decide
  have hfm : (prevExts ++ [curExt]).find? (·.extension_type == extTypePskKeyExchangeModes) =
      prevExts.find? (·.extension_type == extTypePskKeyExchangeModes) :=
    ch_psk_find_snoc_ne (by simp [hneM])
  have hfp : (prevExts ++ [curExt]).find? (·.extension_type == extTypePreSharedKey) =
      some curExt := by
    rw [ch_psk_find_append_none (by simpa [heqP] using hdupF)]; simp [List.find?, heqP]
  refine ⟨infoP, prevExts ++ [curExt], modes?, some psk, by omega, hprev', hbound', hnodup',
    fun hlt => by omega, fun _ => preSharedKeyIsLast_snoc_of_no_psk prevExts curExt hnoPsk,
    by rw [hfm]; exact hmodesSome, fun me h => hmodesDec me (by rwa [hfm] at h),
    by rw [hfp]; rfl, fun pe h => by rw [hfp] at h; cases h; exact hdecP,
    by simp [hfl1], hfl2, hfl4, hmP⟩

private theorem ch_psk_exit_val_ok {prevExts : List Extension}
    {modes? : Option PskKeyExchangeModes} {psk? : Option PreSharedKeyClientHello}
    {infoL : BSSL_PSK_CH_INFO}
    (hnodup : extTypesNodup prevExts = true) (hlast : preSharedKeyIsLast prevExts = true)
    (hmodesSome : (prevExts.find? (·.extension_type == extTypePskKeyExchangeModes)).isSome =
      modes?.isSome)
    (hmodesDec : ∀ me, prevExts.find? (·.extension_type == extTypePskKeyExchangeModes) = some me →
      PskKeyExchangeModes.decode me.extension_data = modes?)
    (hpskSome : (prevExts.find? (·.extension_type == extTypePreSharedKey)).isSome = psk?.isSome)
    (hpskDec : ∀ pe, prevExts.find? (·.extension_type == extTypePreSharedKey) = some pe →
      PreSharedKeyClientHello.decode pe.extension_data = psk?)
    (hfl1 : (infoL.flags &&& 1#8) ≠ 0#8 ↔ psk?.isSome = true)
    (hfl2 : (infoL.flags &&& 2#8) ≠ 0#8 ↔ modes?.isSome = true)
    (hmiss : ¬((infoL.flags &&& 1#8) ≠ 0#8 ∧ (infoL.flags &&& 2#8) = 0#8)) :
    validateClientHelloPskExts prevExts = .ok modes? psk? := by
  unfold validateClientHelloPskExts; rw [hnodup, hlast]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hfm : prevExts.find? (·.extension_type == extTypePskKeyExchangeModes) with
  | none =>
    have hmN : modes? = none := by
      cases modes? with
      | none => rfl
      | some _ => rw [hfm] at hmodesSome; simp at hmodesSome
    cases hfp : prevExts.find? (·.extension_type == extTypePreSharedKey) with
    | none =>
      have hpN : psk? = none := by
        cases psk? with
        | none => rfl
        | some _ => rw [hfp] at hpskSome; simp at hpskSome
      rw [hmN, hpN]
    | some pe =>
      exfalso
      have hpS : psk?.isSome = true := by rw [hfp] at hpskSome; exact hpskSome.symm
      have hf1 : (infoL.flags &&& 1#8) ≠ 0#8 := hfl1.mpr hpS
      have hf2 : (infoL.flags &&& 2#8) = 0#8 := Classical.byContradiction fun h => by
        have := hfl2.mp h; rw [hmN] at this; simp at this
      exact hmiss ⟨hf1, hf2⟩
  | some me =>
    have hmd := hmodesDec me hfm
    cases hms : modes? with
    | none => rw [hfm, hms] at hmodesSome; simp at hmodesSome
    | some md =>
      rw [hms] at hmd
      cases hfp : prevExts.find? (·.extension_type == extTypePreSharedKey) with
      | none =>
        have hpN : psk? = none := by
          cases psk? with
          | none => rfl
          | some _ => rw [hfp] at hpskSome; simp at hpskSome
        dsimp only; rw [hmd, hpN]
      | some pe =>
        have hpd := hpskDec pe hfp
        cases hps : psk? with
        | none => rw [hfp, hps] at hpskSome; simp at hpskSome
        | some pk => rw [hps] at hpd; dsimp only; rw [hmd, hpd]

set_option maxHeartbeats 600000 in
private theorem parse_ch_psk_ext_dispatch_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hBody : Γ.Has "pm_parse_ch_psk_body" (pmParseChPskBodySpec ro))
    {extsPtr extsLen infoPtr posBv dataOffBv posNext elBv : BitVec 64} {etBv : BitVec 16}
    {bs : List UInt8} {infoL : BSSL_PSK_CH_INFO} {prevExts : List Extension}
    {modes? : Option PskKeyExchangeModes} {psk? : Option PreSharedKeyClientHello}
    {m_rem mL : Mem 64} {Q : Post [i32]} {X : XPost} {Jc : Cont []}
    (hinfoNz : infoPtr ≠ 0#64) (hptrOk : ¬(extsLen ≠ 0#64 ∧ extsPtr = 0#64))
    (hbsL : bs.length = extsLen.toNat) (hmax : bs.length < 2 ^ 64)
    (hptrNoWrap : extsLen ≠ 0#64 → extsPtr.toNat + extsLen.toNat < 2 ^ 64)
    (hdataOff : dataOffBv = posBv + 4#64) (hposNext : posNext = dataOffBv + elBv)
    (hposNextTo : posNext.toNat = posBv.toNat + 4 + elBv.toNat)
    (hfit : posBv.toNat + 4 + elBv.toNat ≤ bs.length) (helLt : elBv.toNat < 65536)
    (_hnodup : extTypesNodup prevExts = true)
    (hnoPskCur : ∀ e ∈ prevExts, e.extension_type ≠ extTypePreSharedKey)
    (hmodesSome : (prevExts.find? (·.extension_type == extTypePskKeyExchangeModes)).isSome =
      modes?.isSome)
    (hmodesDec : ∀ me, prevExts.find? (·.extension_type == extTypePskKeyExchangeModes) = some me →
      PskKeyExchangeModes.decode me.extension_data = modes?)
    (hpskSome : (prevExts.find? (·.extension_type == extTypePreSharedKey)).isSome = psk?.isSome)
    (hpskDec : ∀ pe, prevExts.find? (·.extension_type == extTypePreSharedKey) = some pe →
      PreSharedKeyClientHello.decode pe.extension_data = psk?)
    (hfl1 : (infoL.flags &&& 1#8) ≠ 0#8 ↔ psk?.isSome = true)
    (hfl2 : (infoL.flags &&& 2#8) ≠ 0#8 ↔ modes?.isSome = true)
    (hfl4 : (infoL.flags &&& 4#8) ≠ 0#8 ↔ (modes?.map (·.acceptsPskDheKe)).getD false = true)
    (hmL : (Eq (infoL.At infoPtr) ⋆ Eq m_rem) mL)
    (hbrOfInfo : ∀ (info' : BSSL_PSK_CH_INFO) (m' : Mem 64),
      (Eq (info'.At infoPtr) ⋆ Eq m_rem) m' → BytesReadable ro m' extsPtr bs)
    (hfrOfInfo : ∀ (info' : BSSL_PSK_CH_INFO) (m' : Mem 64),
      (Eq (info'.At infoPtr) ⋆ Eq m_rem) m' → FrameBytesReadable ro m' (Eq m_rem) extsPtr bs)
    (hfail47_50 : ∀ (al : BitVec 32) (info' : BSSL_PSK_CH_INFO) (m' : Mem 64),
      (al = 47#32 ∨ al = 50#32) →
      (∀ exts, decodeExtensions bs = some exts →
        ∃ al0, validateClientHelloPskExts exts = .err al0) →
      (Eq (info'.At infoPtr) ⋆ Eq m_rem) m' → Q (-al, ()) m')
    (hdupF : (prevExts.any fun e => e.extension_type == UInt16.ofBitVec etBv) = false)
    (hprev' : bs.take (posBv.toNat + 4 + elBv.toNat) =
      encodeExtensions (prevExts ++
        [Extension.mk (UInt16.ofBitVec etBv) ((bs.drop (posBv.toNat + 4)).take elBv.toNat)]))
    (hbound' : ∀ e ∈ prevExts ++
        [Extension.mk (UInt16.ofBitVec etBv) ((bs.drop (posBv.toNat + 4)).take elBv.toNat)],
      e.extension_data.length < 65536)
    (hnodup' : extTypesNodup (prevExts ++
        [Extension.mk (UInt16.ofBitVec etBv) ((bs.drop (posBv.toNat + 4)).take elBv.toNat)]) = true)
    (hdecTailStep : ∀ exts, decodeExtensions bs = some exts →
      ∃ restTail, decodeExtensions (bs.drop (posBv.toNat + 4 + elBv.toNat)) = some restTail ∧
        exts = prevExts ++
          Extension.mk (UInt16.ofBitVec etBv) ((bs.drop (posBv.toNat + 4)).take elBv.toNat) ::
            restTail)
    (hJc : ∀ m_in, ChPskLoopInv infoPtr bs m_rem posNext m_in → Jc () m_in) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i32], code := OpCode.trunc 32 16, args := (Arg.imm 45#32, ()) } fun p_33 =>
       .let_ { sig := [i16], code := OpCode.zext 16 32, args := (Arg.var etBv, ()) } fun p_34 =>
       .let_ { sig := [i16], code := OpCode.zext 16 32, args := (Arg.var p_33.1, ()) } fun p_35 =>
       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
               args := (Arg.var p_34.1, Arg.var p_35.1, ()) } fun p_36 =>
       .jnz (Arg.var p_36.1)
         (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                  args := (Arg.var elBv, Arg.imm 2#64, ()) } fun p_37 =>
          .jnz (Arg.var p_37.1)
            (.let_ { sig := [i32], code := OpCode.neg i32, args := (Arg.imm 50#32, ()) } fun p =>
             .ret (Arg.var p.1, ()))
            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var extsPtr, Arg.var dataOffBv, ()) } fun p_38 =>
             .load i8 (Arg.var p_38.1) fun ld =>
             .let_ { sig := [i8], code := OpCode.zext 8 64, args := (Arg.var ld, ()) } fun p_39 =>
             .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
               .let_ { sig := [i32], code := OpCode.neg i32, args := (Arg.imm 50#32, ()) } fun p =>
               .ret (Arg.var p.1, ())) Blocks.nil) fun Js_1 =>
             .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                     args := (Arg.var p_39.1, Arg.imm 0#64, ()) } fun p_40 =>
             .jnz (Arg.var p_40.1) (.jump Js_1.1 ())
               (.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.imm 1#64, Arg.var p_39.1, ()) } fun p_41 =>
                .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                        args := (Arg.var p_41.1, Arg.var elBv, ()) } fun p_42 =>
                .jnz (Arg.var p_42.1) (.jump Js_1.1 ())
                  (.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var infoPtr, Arg.imm 62#64, ()) } fun p_43 =>
                   .load i8 (Arg.var p_43.1) fun ld =>
      .let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 2#32, ()) } fun p_44 =>
      .let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld, ()) } fun p_45 =>
      .let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p_44.1, ()) } fun p_46 =>
                   .let_ { sig := [i32, i32], code := OpCode.or i32,
                           args := (Arg.var p_45.1, Arg.var p_46.1, ()) } fun p_47 =>
                   .let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var infoPtr, Arg.imm 62#64, ()) } fun p_48 =>
      .let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.var p_47.1, ()) } fun p_49 =>
                   .store (t := i8) (Arg.var p_49.1) (Arg.var p_48.1)
                   (.group (sig := [[i64]]) (fun Js_2 => Blocks.cons (fun p_50 =>
                     .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                             args := (Arg.var p_50.1, Arg.var p_39.1, ()) } fun p_51 =>
                     .jnz (Arg.var p_51.1)
                       (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                          .let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var p_50.1, Arg.imm 1#64, ()) } fun p =>
                          .jump Js_2.1 (Arg.var p.1, ())) Blocks.nil) fun Js_k =>
                        .let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var dataOffBv, Arg.imm 1#64, ()) } fun p_52 =>
                        .let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var p_52.1, Arg.var p_50.1, ()) } fun p_53 =>
                        .let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var extsPtr, Arg.var p_53.1, ()) } fun p_54 =>
                        .load i8 (Arg.var p_54.1) fun ld =>
      .let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 1#32, ()) } fun p_55 =>
      .let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld, ()) } fun p_56 =>
      .let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p_55.1, ()) } fun p_57 =>
                        .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                                args := (Arg.var p_56.1, Arg.var p_57.1, ()) } fun p_58 =>
                        .jnz (Arg.var p_58.1)
                          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var infoPtr, Arg.imm 62#64, ()) } fun p_59 =>
                           .load i8 (Arg.var p_59.1) fun ld =>
      .let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 4#32, ()) } fun p_60 =>
      .let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld, ()) } fun p_61 =>
      .let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p_60.1, ()) } fun p_62 =>
                           .let_ { sig := [i32, i32], code := OpCode.or i32,
                                   args := (Arg.var p_61.1, Arg.var p_62.1, ()) } fun p_63 =>
                           .let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var infoPtr, Arg.imm 62#64, ()) } fun p =>
      .let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.var p_63.1, ()) } fun p_64 =>
                           .store (t := i8) (Arg.var p_64.1) (Arg.var p.1)
                           (.jump Js_k.1 ()))
                          (.jump Js_k.1 ()))
                       (.jump Jc ())) Blocks.nil)
                     (fun Js => .jump Js.1 (Arg.imm 0#64, ())))))))
         (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .jump Jc ()) Blocks.nil) fun Js_p =>
      .let_ { sig := [i32], code := OpCode.trunc 32 16, args := (Arg.imm 41#32, ()) } fun p_37 =>
          .let_ { sig := [i16], code := OpCode.zext 16 32, args := (Arg.var etBv, ()) } fun p_38 =>
      .let_ { sig := [i16], code := OpCode.zext 16 32, args := (Arg.var p_37.1, ()) } fun p_39 =>
          .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                  args := (Arg.var p_38.1, Arg.var p_39.1, ()) } fun p_40 =>
          .jnz (Arg.var p_40.1)
            (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                     args := (Arg.var posNext, Arg.var extsLen, ()) } fun p_41 =>
             .jnz (Arg.var p_41.1)
               (.let_ { sig := [i32], code := OpCode.neg i32, args := (Arg.imm 47#32, ()) } fun p =>
                .ret (Arg.var p.1, ()))
               (.store (t := i64) (Arg.var posBv) (Arg.var infoPtr)
                (.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.imm 4#64, Arg.var elBv, ()) } fun p_42 =>
                 .let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var infoPtr, Arg.imm 8#64, ()) } fun p_43 =>
                 .store (t := i64) (Arg.var p_42.1) (Arg.var p_43.1)
                 (.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var infoPtr, Arg.imm 62#64, ()) } fun p_44 =>
                  .load i8 (Arg.var p_44.1) fun ld =>
      .let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 1#32, ()) } fun p_45 =>
      .let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld, ()) } fun p_46 =>
      .let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p_45.1, ()) } fun p_47 =>
                  .let_ { sig := [i32, i32], code := OpCode.or i32,
                          args := (Arg.var p_46.1, Arg.var p_47.1, ()) } fun p_48 =>
                  .let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var infoPtr, Arg.imm 62#64, ()) } fun p_49 =>
      .let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.var p_48.1, ()) } fun p_50 =>
                  .store (t := i8) (Arg.var p_50.1) (Arg.var p_49.1)
                  (.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var extsPtr, Arg.var dataOffBv, ()) } fun p_51 =>
                   .call "pm_parse_ch_psk_body" (as := [i64, i64, i64, i64]) (bs := [i32])
                     (Arg.var p_51.1, Arg.var elBv, Arg.var dataOffBv, Arg.var infoPtr, ()) fun p =>
                   .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                           args := (Arg.var p.1, Arg.imm 1#32, ()) } fun p_52 =>
                   .jnz (Arg.var p_52.1) (.ret (Arg.var p.1, ())) (.jump Js_p.1 ()))))))
            (.jump Js_p.1 ()))) mL := by
  subst hdataOff hposNext
  let el := elBv.toNat
  let curExt : Extension :=
    { extension_type := UInt16.ofBitVec etBv
      extension_data := (bs.drop (posBv.toNat + 4)).take el }
  have hcurDataL : curExt.extension_data.length = el :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have hbrL := hbrOfInfo infoL mL hmL
  by_cases h2d : etBv = 0x002d#16
  · subst h2d
    have hcurM : curExt.extension_type = extTypePskKeyExchangeModes := rfl
    have hnoPrevM : (prevExts.any fun e =>
        e.extension_type == extTypePskKeyExchangeModes) = false := hdupF
    have hmodesN : modes? = none := by
      have hfn : prevExts.find? (·.extension_type == extTypePskKeyExchangeModes) = none :=
        List.find?_eq_none.mpr fun e hm he => by
          have := (List.any_eq_true (p := fun e =>
            e.extension_type == extTypePskKeyExchangeModes)).mpr ⟨e, hm, he⟩
          rw [hnoPrevM] at this; cases this
      cases hm0 : modes? with
      | none => rfl
      | some _ => rw [hfn, hm0] at hmodesSome; simp at hmodesSome
    have hfl4Z : (infoL.flags &&& 4#8) = 0#8 :=
      Classical.byContradiction fun hnz => by
        have := hfl4.mp hnz; rw [hmodesN] at this; simp at this
    by_cases hel2 : el < 2
    · have herr : ∀ exts, decodeExtensions bs = some exts →
          ∃ al0, validateClientHelloPskExts exts = .err al0 := by
        intro exts hdec; obtain ⟨rt, _, rfl⟩ := hdecTailStep exts hdec
        exact ch_psk_validate_err_modes_none prevExts curExt rt hcurM
          (ch_psk_modes_decode_none (by omega) (Or.inl hel2)) hnoPrevM
      sym => fsteps_nogrp; all_goals tactic =>
        first
        | exact hfail47_50 50#32 infoL mL (Or.inr rfl) herr hmL
        | (exfalso; simp only [show (2#64 : BitVec 64).toNat = 2 from rfl] at *; omega)
    · have hldMl : loadVal (roLoadMem ro.mem mL) i8 (extsPtr + (posBv + 4#64)) =
          some (bs.getD (posBv.toNat + 4) 0).toBitVec := by
        have ha : extsPtr + (posBv + 4#64) = extsPtr + BitVec.ofNat 64 (posBv.toNat + 4) := by
          congr 1
        rw [ha]; exact load_byte_getD_of_bytesReadable hbrL (by omega) hmax
      let mlen := (bs.getD (posBv.toNat + 4) 0).toNat
      have hmlZ : (BitVec.setWidth 64 (bs.getD (posBv.toNat + 4) 0).toBitVec).toNat = mlen := by
        rw [bv_zext_toNat (by decide : 8 ≤ 64)]; rfl
      sym =>
        fsteps_nogrp
        all_goals (try (tactic =>
          (exfalso; simp only [show (2#64 : BitVec 64).toNat = 2 from rfl] at *; omega)))
        ftactic =>
          refine FC.Head.head_wpRoInd_load rfl hldMl ?_
          by_cases hmlBad : mlen = 0 ∨ 1 + mlen ≠ el
          · have herr : ∀ exts, decodeExtensions bs = some exts →
                ∃ al0, validateClientHelloPskExts exts = .err al0 := by
              intro exts hdec; obtain ⟨rt, _, rfl⟩ := hdecTailStep exts hdec
              exact ch_psk_validate_err_modes_none prevExts curExt rt hcurM
                (ch_psk_modes_decode_none (by omega) (Or.inr hmlBad)) hnoPrevM
            sym => fsteps_nogrp; all_goals tactic =>
              first
              | exact hfail47_50 50#32 infoL mL (Or.inr rfl) herr hmL
              | (exfalso; rcases hmlBad with h1 | h1 <;>
                  simp only [hmlZ, BitVec.toNat_add,
                    show (1#64 : BitVec 64).toNat = 1 from rfl] at * <;> omega)
          · rcases not_or.mp hmlBad with ⟨hmlNz, hmlEq'⟩
            have hmlEq : 1 + mlen = el := Classical.not_not.mp hmlEq'
            let ms := (bs.drop (posBv.toNat + 5)).take mlen
            have hdecM : PskKeyExchangeModes.decode curExt.extension_data =
                some { ke_modes := ms } :=
              ch_psk_modes_decode_some (by omega) (by omega) hmlNz hmlEq
            sym =>
              fsteps_nogrp
              all_goals (try (tactic =>
                first
                | (exfalso; apply hmlNz; rw [← hmlZ, ‹_›]; rfl)
                | (exfalso; simp only [hmlZ] at *; omega)))
              ftactic =>
                rename_i mM hmM
                rw [bv8_or_prom2] at hmM
                let infoM := infoL.set_flags (infoL.flags ||| 2#8)
                have hmM' : (Eq (infoM.At infoPtr) ⋆ Eq m_rem) mM := by
                  dsimp only [infoM]; fperm hmM
                let InvK : Tup Val [i64] → Mem 64 → Prop := fun (kBv, ()) mK =>
                  ∃ infoK : BSSL_PSK_CH_INFO,
                    kBv.toNat ≤ mlen ∧
                    ((infoK.flags &&& 1#8) ≠ 0#8 ↔ psk?.isSome = true) ∧
                    (infoK.flags &&& 2#8) ≠ 0#8 ∧
                    ((infoK.flags &&& 4#8) ≠ 0#8 ↔
                      ((bs.drop (posBv.toNat + 5)).take kBv.toNat).any (· == 1) = true) ∧
                    (Eq (infoK.At infoPtr) ⋆ Eq m_rem) mK
                refine wpRoInd_loop_inv InvK (fun (kBv, ()) _ => mlen - kBv.toNat)
                  (fun Jk hJk => ?_) (fun Jk (kBv, ()) mK hInvK hIHK => ?_)
                · sym => fsteps_nogrp; tactic =>
                    obtain ⟨ho1, ho2, ho4⟩ := ch_psk_flags_or2 infoL.flags
                    refine ⟨infoM, Nat.zero_le _,
                      by dsimp only [infoM, BSSL_PSK_CH_INFO.set_flags]; rw [ho1]; exact hfl1,
                      by dsimp only [infoM, BSSL_PSK_CH_INFO.set_flags]; exact ho2,
                      by dsimp only [infoM, BSSL_PSK_CH_INFO.set_flags]; rw [ho4, hfl4Z]; simp,
                      hmM'⟩
                · rcases hInvK with ⟨infoK, hkLe, hf1K, hf2K, hf4K, hmK⟩
                  dsimp only [Blocks.get_here]
                  by_cases hklt : kBv.toNat < mlen
                  · have hbrK := hbrOfInfo infoK mK hmK
                    have hldK : loadVal (roLoadMem ro.mem mK) i8
                        (extsPtr + (posBv + 4#64 + 1#64 + kBv)) =
                        some (bs.getD (posBv.toNat + 5 + kBv.toNat) 0).toBitVec := by
                      have ha : extsPtr + (posBv + 4#64 + 1#64 + kBv) =
                          extsPtr + BitVec.ofNat 64 (posBv.toNat + 5 + kBv.toNat) := by
                        congr 1; apply BitVec.eq_of_toNat_eq
                        simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                          show (4#64 : BitVec 64).toNat = 4 from rfl,
                          show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
                      rw [ha]; exact load_byte_getD_of_bytesReadable hbrK (by omega) hmax
                    have hkInc : (kBv + 1#64).toNat = kBv.toNat + 1 := by
                      simp only [BitVec.toNat_add,
                        show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
                    have hanyS := ch_psk_take_succ_any bs (posBv.toNat + 5) kBv.toNat (by omega)
                    by_cases hdhe : bs.getD (posBv.toNat + 5 + kBv.toNat) 0 = 1
                    · have hdheBv : (bs.getD (posBv.toNat + 5 + kBv.toNat) 0).toBitVec = 1#8 := by
                        rw [hdhe]; rfl
                      have hKstep : ∀ mK1,
                          (Eq ((infoK.set_flags (infoK.flags ||| 4#8)).At infoPtr) ⋆
                            Eq m_rem) mK1 → Jk (kBv + 1#64, ()) mK1 := fun mK1 hmK1' => by
                        obtain ⟨h1, h2, h4⟩ := ch_psk_flags_or4 infoK.flags
                        exact hIHK (kBv + 1#64, ()) mK1 (by dsimp only; rw [hkInc]; omega)
                          ⟨infoK.set_flags (infoK.flags ||| 4#8), (by omega),
                            (by dsimp only [BSSL_PSK_CH_INFO.set_flags]; rw [h1]; exact hf1K),
                            (by dsimp only [BSSL_PSK_CH_INFO.set_flags]; rw [h2]; exact hf2K),
                            (by dsimp only [BSSL_PSK_CH_INFO.set_flags]
                                rw [hkInc, hanyS, hdhe]; simp [h4]), hmK1'⟩
                      clear hIHK
                      sym =>
                        fsteps_nogrp
                        all_goals (try (tactic => omega))
                        ftactic =>
                          refine FC.Head.head_wpRoInd_load rfl hldK ?_
                          sym =>
                            fsteps_nogrp
                            all_goals (try (tactic => (exfalso; rw [hdheBv] at *; bv_omega)))
                            ftactic =>
                              rename_i mK1 hmK1; rw [bv8_or_prom4] at hmK1; fperm hmK1
                    · have hdheBv : (bs.getD (posBv.toNat + 5 + kBv.toNat) 0).toBitVec ≠ 1#8 :=
                        fun h => hdhe (UInt8.eq_of_toBitVec_eq h)
                      have hKstep : Jk (kBv + 1#64, ()) mK :=
                        hIHK (kBv + 1#64, ()) mK (by dsimp only; rw [hkInc]; omega)
                          ⟨infoK, (by omega), hf1K, hf2K,
                            (by rw [hkInc, hanyS, beq_eq_false_iff_ne.mpr hdhe, Bool.or_false]
                                exact hf4K), hmK⟩
                      clear hIHK
                      sym =>
                        fsteps_nogrp
                        all_goals (try (tactic => omega))
                        ftactic =>
                          refine FC.Head.head_wpRoInd_load rfl hldK ?_
                          sym =>
                            fsteps_nogrp
                            all_goals tactic =>
                              first
                              | exact hKstep
                              | (exfalso; apply hdheBv; bv_omega)
                  · have hkEnd : kBv.toNat = mlen := by omega
                    sym => fsteps_nogrp; all_goals tactic =>
                      first
                      | exact ch_psk_inv_snoc_modes (by omega)
                          (by rw [hposNextTo]; exact hprev') hbound' hnodup' hnoPskCur hcurM hdupF
                          hdecM hpskSome hpskDec hf1K hf2K
                          (by rw [ch_psk_acceptsDhe_eq_any]; simpa [ms, hkEnd] using hf4K) hmK
                      | omega
  · by_cases h29 : etBv = 0x0029#16
    · subst h29
      have hcurP : curExt.extension_type = extTypePreSharedKey := rfl
      have hnoPrevP : (prevExts.any fun e => e.extension_type == extTypePreSharedKey) = false :=
        hdupF
      by_cases hnotLast : (posBv + 4#64 + elBv).toNat ≠ bs.length
      · have herr : ∀ exts, decodeExtensions bs = some exts →
            ∃ al0, validateClientHelloPskExts exts = .err al0 := by
          intro exts hdec; obtain ⟨rt, hrtD, rfl⟩ := hdecTailStep exts hdec
          have hrtNe : rt ≠ [] := ch_psk_decode_nonempty_of_drop_ne_nil (by omega) hrtD
          have hlastF := ch_psk_preSharedKeyIsLast_false_of_mid prevExts curExt rt hcurP hrtNe
          unfold validateClientHelloPskExts
          by_cases h1 : (!extTypesNodup (prevExts ++ curExt :: rt)) = true
          · exact ⟨.illegal_parameter, by rw [ite_eq_left h1]⟩
          · exact ⟨.illegal_parameter, by rw [ite_eq_right h1, hlastF]; rfl⟩
        sym => fsteps_nogrp; all_goals tactic =>
          first
          | exact hfail47_50 47#32 infoL mL (Or.inl rfl) herr hmL
          | (exfalso; apply hnotLast; have h1 := congrArg BitVec.toNat ‹_›; omega)
      · have hlastEq : (posBv + 4#64 + elBv).toNat = bs.length := Classical.not_not.mp hnotLast
        have hbodyPtrNz : extsPtr + (posBv + 4#64) ≠ 0#64 := by
          have helNz : extsLen ≠ 0#64 := fun hz => by rw [hz, BitVec.toNat_zero] at hbsL; omega
          have hpnw := hptrNoWrap helNz
          have hposE : 0 < extsPtr.toNat :=
            Nat.pos_of_ne_zero fun hz => hptrOk ⟨helNz, BitVec.eq_of_toNat_eq (by simpa using hz)⟩
          intro h0; have h1 := congrArg BitVec.toNat h0
          simp only [BitVec.toNat_add, BitVec.toNat_zero,
            show (4#64 : BitVec 64).toNat = 4 from rfl] at h1
          rw [Nat.mod_eq_of_lt (by omega : posBv.toNat + 4 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : extsPtr.toNat + (posBv.toNat + 4) < 2 ^ 64)] at h1
          omega
        sym =>
          fsteps_nogrp
          all_goals (try (tactic =>
            (exfalso; apply hc; apply BitVec.eq_of_toNat_eq; omega)))
          ftactic =>
            rename_i mP hmP
            rw [bv8_or_prom1] at hmP
            let infoP := ((infoL.set_psk_ext_off posBv).set_psk_ext_len (4#64 + elBv)).set_flags
              (infoL.flags ||| 1#8)
            have hmP' : (Eq (infoP.At infoPtr) ⋆ Eq m_rem) mP := by
              dsimp only [infoP]; fperm hmP
            have hfrSub : FrameBytesReadable ro mP (Eq m_rem) (extsPtr + (posBv + 4#64))
                curExt.extension_data := by
              have ha : extsPtr + (posBv + 4#64) = extsPtr + BitVec.ofNat 64 (posBv.toNat + 4) := by
                congr 1
              rw [ha]; exact frameBytesReadable_subslice (hfrOfInfo infoP mP hmP') (by omega) hmax
            refine FC.Head.head_wpRoInd_call rfl (hBody _ _ _ _ ?_)
            dsimp only [pmParseChPskBodySpec, vals, Arg.val]
            by_cases hel4 : el < 4
            · rw [ite_eq_left (Or.inr (Or.inr hel4))]
              have hdecP : PreSharedKeyClientHello.decode curExt.extension_data = none :=
                ch_psk_body_decode_lt4_none (by omega)
              have herr : ∀ exts, decodeExtensions bs = some exts →
                  ∃ al0, validateClientHelloPskExts exts = .err al0 := by
                intro exts hdec; obtain ⟨rt, hrtD, rfl⟩ := hdecTailStep exts hdec
                have hdn : bs.drop (posBv.toNat + 4 + el) = [] :=
                  List.drop_eq_nil_iff.mpr (by omega)
                rw [hdn] at hrtD; cases hrtD
                exact ch_psk_validate_err_psk_none prevExts curExt hcurP hdecP hnoPrevP
              sym => fsteps_nogrp; tactic => exact hfail47_50 50#32 infoP mP (Or.inr rfl) herr hmP'
            · rw [ite_eq_right (by
                intro h; rcases h with h1 | h1 | h1
                · exact hbodyPtrNz h1
                · exact hinfoNz h1
                · exact hel4 h1)]
              refine ⟨curExt.extension_data, infoP, Eq m_rem, hcurDataL, hfrSub, hmP', ?_⟩
              cases hdecP : PreSharedKeyClientHello.decode curExt.extension_data with
              | none =>
                intro al info' m' hal hm'
                have herr : ∀ exts, decodeExtensions bs = some exts →
                    ∃ al0, validateClientHelloPskExts exts = .err al0 := by
                  intro exts hdec; obtain ⟨rt, hrtD, rfl⟩ := hdecTailStep exts hdec
                  have hdn : bs.drop (posBv.toNat + 4 + el) = [] :=
                    List.drop_eq_nil_iff.mpr (by omega)
                  rw [hdn] at hrtD; cases hrtD
                  exact ch_psk_validate_err_psk_none prevExts curExt hcurP hdecP hnoPrevP
                sym => fsteps_nogrp; all_goals tactic =>
                  first
                  | exact hfail47_50 al info' m' hal herr hm'
                  | (exfalso; rcases hal with rfl | rfl <;> bv_omega)
              | some psk =>
                intro info' m' _ _ hflEq hm'
                obtain ⟨ho1, ho2, ho4⟩ := ch_psk_flags_or1 infoL.flags
                sym => fsteps_nogrp; tactic =>
                  exact ch_psk_inv_snoc_psk hlastEq (by rw [hposNextTo]; exact hprev')
                    hbound' hnodup' hnoPskCur hcurP hdupF hdecP hmodesSome hmodesDec
                    (by rw [hflEq]; dsimp only [infoP, BSSL_PSK_CH_INFO.set_flags]; exact ho1)
                    (by rw [hflEq]; dsimp only [infoP, BSSL_PSK_CH_INFO.set_flags]
                        rw [ho2]; exact hfl2)
                    (by rw [hflEq]; dsimp only [infoP, BSSL_PSK_CH_INFO.set_flags]
                        rw [ho4]; exact hfl4) hm'
    · have hneM : curExt.extension_type ≠ extTypePskKeyExchangeModes := fun h =>
        h2d (congrArg UInt16.toBitVec h)
      have hneP : curExt.extension_type ≠ extTypePreSharedKey := fun h =>
        h29 (congrArg UInt16.toBitVec h)
      sym => fsteps_nogrp; all_goals tactic =>
        first
        | exact ch_psk_inv_snoc_other (by omega) (by rw [hposNextTo]; exact hprev')
            hbound' hnodup' hnoPskCur hneM hneP hmodesSome hmodesDec hpskSome hpskDec
            hfl1 hfl2 hfl4 hmL
        | (exfalso; apply h2d; bv_omega)
        | (exfalso; apply h29; bv_omega)

-- preflight: allow-maxhb: RFC 8446 ClientHello PSK last-ext & binder-list loop WP proof
set_option maxHeartbeats 1000000 in
/-- WP soundness proof for `bssl_tls13_parse_ch_psk_exts`. -/
public theorem bssl_tls13_parse_ch_psk_exts_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : Γ.Has "pm_read_u16" (pmReadU16Spec ro))
    (hPrior : Γ.Has "pm_has_prior_ext" (pmHasPriorExtSpec ro))
    (hBody : Γ.Has "pm_parse_ch_psk_body" (pmParseChPskBodySpec ro)) :
    ∀ a m Q X, bsslTls13ParseChPskExtsSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_parse_ch_psk_exts_body a m Q X := by
  rintro ⟨extsPtr, extsLen, infoPtr, ⟨⟩⟩ m Q X hPre
  dsimp only [bsslTls13ParseChPskExtsSpec] at hPre
  unfold Func.wpRoInd bssl_tls13_parse_ch_psk_exts_body
  by_cases hbad0 : infoPtr = 0#64 ∨ (extsLen ≠ 0#64 ∧ extsPtr = 0#64)
  · rw [ite_eq_left hbad0] at hPre
    rcases hbad0 with rfl | ⟨hlenNz, rfl⟩
    · sym => fsteps
    · have hpos : 0 < extsLen.toNat :=
        Nat.pos_of_ne_zero fun h => hlenNz (BitVec.eq_of_toNat_eq (by simpa using h))
      have hult : BitVec.ult 0#64 extsLen = true := by rw [BitVec.ult]; exact decide_eq_true hpos
      by_cases h1 : infoPtr = 0#64 <;> (try subst h1) <;> sym => fsteps
  · rw [ite_eq_right hbad0] at hPre
    rcases not_or.mp hbad0 with ⟨hinfoNz, hptrOk⟩
    rcases hPre with ⟨bs, R, hbsL, hnoWrap, hptrNoWrap, hfrBs, hmInfo, hMatch⟩
    have hmax : bs.length < 2 ^ 64 := hbsL ▸ extsLen.isLt
    obtain ⟨m_rem, hm_eq0, hRm⟩ := sep_eq_rem_intro hmInfo
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, hmCells⟩ := region64_to_info_cells hm_eq0
    have hbrOfInfo : ∀ (infoL : BSSL_PSK_CH_INFO) (mL : Mem 64),
        (Eq (infoL.At infoPtr) ⋆ Eq m_rem) mL → BytesReadable ro mL extsPtr bs :=
      fun _ _ hmL => ch_br_from_info hm_eq0 hRm hmL hfrBs
    have hfrOfInfo : ∀ (infoL : BSSL_PSK_CH_INFO) (mL : Mem 64),
        (Eq (infoL.At infoPtr) ⋆ Eq m_rem) mL → FrameBytesReadable ro mL (Eq m_rem) extsPtr bs :=
      fun _ _ hmL => ch_fr_from_info hm_eq0 hRm hmL hfrBs
    clear hmInfo hm_eq0 hfrBs
    have hfail47_50 : ∀ (al : BitVec 32) (info' : BSSL_PSK_CH_INFO) (m' : Mem 64),
        (al = 47#32 ∨ al = 50#32) →
        (∀ exts, decodeExtensions bs = some exts →
          ∃ al0, validateClientHelloPskExts exts = .err al0) →
        (Eq (info'.At infoPtr) ⋆ Eq m_rem) m' →
        Q (-al, ()) m' := by
      intro al info' m' hal herr hm'
      cases hdec : decodeExtensions bs with
      | none =>
        rw [hdec] at hMatch; dsimp only at hMatch
        exact hMatch al info' m' hal (sep_eq_rem_elim hm' hRm)
      | some exts =>
        rw [hdec] at hMatch; dsimp only at hMatch
        obtain ⟨al0, hal0⟩ := herr exts hdec
        rw [hal0] at hMatch; dsimp only at hMatch
        exact hMatch al info' m' (by rcases hal with rfl | rfl <;> simp)
          (sep_eq_rem_elim hm' hRm)
    -- Handle `extsLen = 0` separately so `extsLen ≠ 0` has a single live branch into the loop
    by_cases hlen0 : extsLen = 0#64
    · subst hlen0
      have hbsNil : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hbsL)
      subst hbsNil
      have hdecNil : decodeExtensions [] = some [] := rfl
      have hvalNil : validateClientHelloPskExts [] = .ok none none := rfl
      rw [hdecNil] at hMatch; dsimp only at hMatch
      rw [hvalNil] at hMatch; dsimp only at hMatch
      sym =>
        fsteps_nogrp
        all_goals (try (tactic =>
          first
          | exact absurd ‹_› hinfoNz
          | (exfalso; simp only [show (0 : BitVec 64).toNat = 0 from rfl] at *; omega)))
        ftactic =>
          rename_i mInit hmInit
          have hmInitZ : (Eq (zeroPskChInfo.At infoPtr) ⋆ Eq m_rem) mInit := by
            rw [zeroPskChInfo_At_eq]; fperm hmInit
          clear hmInit
          refine wpRoInd_loop_inv (fun (posBv, ()) mL => posBv = 0#64 ∧ mL = mInit)
            (fun _ _ => 0)
            (fun J hJ => by sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩)
            (fun J (posBv, ()) mL ⟨rfl, rfl⟩ _ => ?_)
          dsimp only [Blocks.get_here]
          sym =>
            fsteps_nogrp
            all_goals (try (tactic =>
              (exfalso; simp only [show (0 : BitVec 64).toNat = 0 from rfl] at *; omega)))
            ftactic =>
              exact hMatch zeroPskChInfo mL
                (by simp [zeroPskChInfo]) (by simp [zeroPskChInfo]) (by simp [zeroPskChInfo])
                (sep_eq_rem_elim hmInitZ hRm)
    have hlenPos : 0 < extsLen.toNat :=
      Nat.pos_of_ne_zero fun h => hlen0 (BitVec.eq_of_toNat_eq (by simpa using h))
    have hextsNz : extsPtr ≠ 0#64 := fun h => hptrOk ⟨hlen0, h⟩
    -- Step null check + zero all 11 fields of `out_info` up to the outer loop
    sym =>
      fsteps_nogrp
      all_goals (try (tactic =>
        first
        | exact absurd ‹_› hinfoNz
        | exact absurd ‹_› hextsNz
        | (exfalso; simp only [show (0 : BitVec 64).toNat = 0 from rfl] at *; omega)))
      ftactic =>
        rename_i mInit hmInit
        have hmInitZ : (Eq (zeroPskChInfo.At infoPtr) ⋆ Eq m_rem) mInit := by
          rw [zeroPskChInfo_At_eq]; fperm hmInit
        refine wpRoInd_loop_inv (fun (posBv, ()) mL => ChPskLoopInv infoPtr bs m_rem posBv mL)
          (fun (posBv, ()) _ => bs.length - posBv.toNat)
          (fun J hJ => ?_) (fun J (posBv, ()) mL hInv hIH => ?_)
        · sym => fsteps_nogrp; tactic =>
            refine ⟨zeroPskChInfo, [], none, none,
              by rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega,
              by rw [show (0 : BitVec 64).toNat = 0 from rfl]; rfl,
              by simp, rfl, fun _ _ hm => by simp at hm, fun _ => rfl, rfl,
              fun _ h => by simp at h, rfl, fun _ h => by simp at h,
              by decide, by decide, by decide, hmInitZ⟩
        · rcases hInv with ⟨infoL, prevExts, modes?, psk?, hposLe, hprev, hbound, hnodup,
            hnoPsk, hlastDone, hmodesSome, hmodesDec, hpskSome, hpskDec, hfl1, hfl2, hfl4, hmL⟩
          dsimp only [Blocks.get_here]
          have hbrL := hbrOfInfo infoL mL hmL
          by_cases hplt : posBv.toNat < bs.length
          · have hnoPskCur := hnoPsk hplt
            have hdecSplit : ∀ exts, decodeExtensions bs = some exts →
                ∃ tail, decodeExtensions (bs.drop posBv.toNat) = some tail ∧
                  exts = prevExts ++ tail := by
              intro exts hdec
              have hsp : bs = encodeExtensions prevExts ++ bs.drop posBv.toNat := by
                rw [← hprev, List.take_append_drop]
              rw [hsp, decodeExtensions_split_prefix prevExts _ hbound] at hdec
              cases hdt : decodeExtensions (bs.drop posBv.toNat) with
              | none => rw [hdt] at hdec; simp at hdec
              | some tail =>
                rw [hdt] at hdec; simp only [Option.map_some, Option.some.injEq] at hdec
                exact ⟨tail, rfl, hdec.symm⟩
            by_cases h4 : posBv.toNat + 4 > bs.length
            · have herr : ∀ exts, decodeExtensions bs = some exts →
                  ∃ al0, validateClientHelloPskExts exts = .err al0 := by
                intro exts hdec; obtain ⟨tail, hdt, _⟩ := hdecSplit exts hdec
                exfalso
                have hdl : (bs.drop posBv.toNat).length < 4 := by rw [List.length_drop]; omega
                have hposD : 0 < (bs.drop posBv.toNat).length := by rw [List.length_drop]; omega
                unfold decodeExtensions at hdt
                cases hc : bs.drop posBv.toNat with
                | nil => rw [hc] at hposD; simp at hposD
                | cons a r0 =>
                  rw [hc] at hdl hdt
                  cases r0 with
                  | nil => simp [decodeExtensionsAux] at hdt
                  | cons b r1 => cases r1 with
                    | nil => simp [decodeExtensionsAux] at hdt
                    | cons c r2 => cases r2 with
                      | nil => simp [decodeExtensionsAux] at hdt
                      | cons d r3 => simp at hdl; omega
              sym => fsteps_nogrp; all_goals tactic =>
                first
                | exact hfail47_50 50#32 infoL mL (Or.inr rfl) herr hmL
                | (exfalso; simp only [BitVec.toNat_add,
                    show (4 : BitVec 64).toNat = 4 from rfl] at *; omega)
            · have hpBvEq : posBv = BitVec.ofNat 64 posBv.toNat := by
                apply BitVec.eq_of_toNat_eq; simp
              sym =>
                fsteps_nogrp
                all_goals (try (tactic =>
                  (exfalso; simp only [show (4 : BitVec 64).toNat = 4 from rfl] at *; omega)))
                ftactic =>
                  refine call_pm_read_u16 hU16 hbrL (off := posBv.toNat) (by omega) hmax
                    (by dsimp only [Arg.val]; rw [← hpBvEq]) ?_
                  have hp2Bv : extsPtr + posBv + (2 : BitVec 64) =
                      extsPtr + BitVec.ofNat 64 (posBv.toNat + 2) := by
                    rw [BitVec.add_assoc]; congr 1
                  sym => fsteps_nogrp; ftactic =>
                    refine call_pm_read_u16 hU16 hbrL (off := posBv.toNat + 2) (by omega) hmax
                      (by dsimp only [Arg.val]; exact hp2Bv) ?_
                    let etBv := pmReadU16Bv (bs.getD posBv.toNat 0) (bs.getD (posBv.toNat + 1) 0)
                    have hetNat : etBv.toNat = cwReadU16Nat bs posBv.toNat := pmReadU16Bv_toNat _ _
                    obtain ⟨helZ, helLt⟩ := bv64_zext16_pmU16_lt bs (posBv.toNat + 2)
                    let el := cwReadU16Nat bs (posBv.toNat + 2)
                    have hdropCons : bs.drop posBv.toNat =
                        bs.getD posBv.toNat 0 :: bs.getD (posBv.toNat + 1) 0 ::
                        bs.getD (posBv.toNat + 2) 0 :: bs.getD (posBv.toNat + 3) 0 ::
                        bs.drop (posBv.toNat + 4) := by
                      rw [List.drop_eq_getElem_cons (by omega),
                        List.drop_eq_getElem_cons (by omega),
                        List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
                      simp [List.getD,
                        List.getElem?_eq_getElem (by omega : posBv.toNat < bs.length),
                        List.getElem?_eq_getElem (by omega : posBv.toNat + 1 < bs.length),
                        List.getElem?_eq_getElem (by omega : posBv.toNat + 2 < bs.length),
                        List.getElem?_eq_getElem (by omega : posBv.toNat + 3 < bs.length)]
                    by_cases hoob : posBv.toNat + 4 + el > bs.length
                    · have herr : ∀ exts, decodeExtensions bs = some exts →
                          ∃ al0, validateClientHelloPskExts exts = .err al0 := by
                        intro exts hdec; obtain ⟨tail, hdt, _⟩ := hdecSplit exts hdec
                        exfalso; unfold decodeExtensions at hdt
                        rw [hdropCons] at hdt
                        rw [show (bs.getD posBv.toNat 0 :: bs.getD (posBv.toNat + 1) 0 ::
                            bs.getD (posBv.toNat + 2) 0 :: bs.getD (posBv.toNat + 3) 0 ::
                            bs.drop (posBv.toNat + 4)).length =
                            ((bs.drop (posBv.toNat + 4)).length + 3) + 1 from rfl] at hdt
                        unfold decodeExtensionsAux at hdt; dsimp only at hdt
                        have hnotle : ¬((bs.getD (posBv.toNat + 2) 0).toNat * 256 +
                            (bs.getD (posBv.toNat + 3) 0).toNat ≤
                              (bs.drop (posBv.toNat + 4)).length) := by
                          rw [List.length_drop]; dsimp only [el, cwReadU16Nat] at hoob
                          rw [show posBv.toNat + 2 + 1 = posBv.toNat + 3 by omega] at hoob; omega
                        rw [ite_eq_right hnotle] at hdt; cases hdt
                      sym => fsteps_nogrp; all_goals tactic =>
                        first
                        | exact hfail47_50 50#32 infoL mL (Or.inr rfl) herr hmL
                        | (exfalso; simp only [helZ, BitVec.toNat_add,
                            show (4 : BitVec 64).toNat = 4 from rfl] at *; omega)
                    · let curExt : Extension :=
                        { extension_type := UInt16.ofBitVec etBv
                          extension_data := (bs.drop (posBv.toNat + 4)).take el }
                      have hcurType : curExt.extension_type.toNat = cwReadU16Nat bs posBv.toNat :=
                        hetNat
                      have hcurDataL : curExt.extension_data.length = el :=
                        List.length_take_of_le (by rw [List.length_drop]; omega)
                      have hdecTailStep := ch_psk_dec_tail_step (pos := posBv.toNat) (el := el)
                        (by omega) hetNat rfl hdecSplit
                      sym =>
                        fsteps_nogrp
                        all_goals (try (tactic =>
                          (exfalso; simp only [helZ,
                            show (4 : BitVec 64).toNat = 4 from rfl] at *; omega)))
                        ftactic =>
                          refine FC.Head.head_wpRoInd_call rfl (hPrior _ _ _ _ ?_)
                          dsimp only [pmHasPriorExtSpec, vals, Arg.val]
                          refine ⟨bs.take posBv.toNat, List.length_take_of_le hposLe, by omega,
                            bytesReadable_take posBv.toNat (by omega) hbrL, ?_⟩
                          rw [hasPriorExtPure_take, hetNat,
                            hasPriorExtPure_of_prevExts bs prevExts posBv.toNat _
                              hprev hposLe hbound]
                          have hanyEq : (prevExts.any fun e => e.extension_type.toNat ==
                              cwReadU16Nat bs posBv.toNat) =
                              (prevExts.any fun e =>
                                e.extension_type == curExt.extension_type) := by
                            congr 1; funext e
                            by_cases h : e.extension_type = curExt.extension_type
                            · simp [h, hcurType]
                            · have hne : e.extension_type.toNat ≠ cwReadU16Nat bs posBv.toNat :=
                                fun ht => h (by
                                  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                                  change e.extension_type.toNat = curExt.extension_type.toNat
                                  rw [hcurType]; exact ht)
                              simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hne]
                          rw [hanyEq]
                          by_cases hdup : (prevExts.any fun e => e.extension_type ==
                              curExt.extension_type) = true
                          · rw [hdup]; simp only [↓reduceIte]
                            have herr : ∀ exts, decodeExtensions bs = some exts →
                                ∃ al0, validateClientHelloPskExts exts = .err al0 := by
                              intro exts hdec
                              obtain ⟨rt, _, rfl⟩ := hdecTailStep exts hdec
                              have hndF : extTypesNodup (prevExts ++ curExt :: rt) = false := by
                                have h1 : extTypesNodup (prevExts ++ [curExt]) = false := by
                                  rw [extTypesNodup_snoc_ch, hnodup, hdup]; rfl
                                simpa [List.append_assoc] using
                                  extTypesNodup_append_false (l2 := rt) h1
                              exact ⟨.illegal_parameter,
                                by unfold validateClientHelloPskExts; rw [hndF]; rfl⟩
                            sym => fsteps_nogrp; all_goals tactic =>
                              first | exact hfail47_50 47#32 infoL mL (Or.inl rfl) herr hmL | omega
                          · have hdupF := Bool.eq_false_iff.mpr hdup
                            rw [hdupF]; simp only [Bool.false_eq_true, ↓reduceIte]
                            have hnodup' : extTypesNodup (prevExts ++ [curExt]) = true := by
                              rw [extTypesNodup_snoc_ch, hnodup, hdupF]; rfl
                            have hprev' : bs.take (posBv.toNat + 4 + el) =
                                encodeExtensions (prevExts ++ [curExt]) :=
                              ch_psk_prev_snoc (by omega) hprev hetNat
                            have hbound' : ∀ e ∈ prevExts ++ [curExt],
                                e.extension_data.length < 65536 := by
                              intro e hm; rcases List.mem_append.mp hm with h1 | h2
                              · exact hbound e h1
                              · rw [List.mem_singleton.mp h2, hcurDataL]; exact helLt
                            let posNext := posBv + (4 : BitVec 64) +
                              BitVec.setWidth 64 (pmReadU16Bv (bs.getD (posBv.toNat + 2) 0)
                                (bs.getD (posBv.toNat + 2 + 1) 0))
                            have hposNextTo : posNext.toNat = posBv.toNat + 4 + el := by
                              dsimp only [posNext]
                              simp only [BitVec.toNat_add, helZ,
                                show (4 : BitVec 64).toNat = 4 from rfl]; omega
                            sym =>
                              fstep; fstep; fstep; fstep
                              ftactic =>
                                refine FC.Head.wpRoInd_join_group
                                  (fun (_ : Tup Val []) m_in =>
                                    ChPskLoopInv infoPtr bs m_rem posNext m_in) ?_ ?_
                                · rintro _ ⟨⟩ m_in hInvNext
                                  have hJstep := hIH (posNext, ()) m_in
                                    (by dsimp only; rw [hposNextTo]; omega) hInvNext
                                  clear hIH
                                  sym => fsteps_nogrp
                                · intro Jc hJc
                                  exact parse_ch_psk_ext_dispatch_wp hBody
                                    (posBv := posBv)
                                    (elBv := BitVec.setWidth 64 (pmReadU16Bv
                                      (bs.getD (posBv.toNat + 2) 0)
                                      (bs.getD (posBv.toNat + 2 + 1) 0)))
                                    (etBv := etBv)
                                    hinfoNz hptrOk hbsL hmax hptrNoWrap rfl rfl
                                    (by rw [helZ]; exact hposNextTo)
                                    (by rw [helZ]; omega) (by rw [helZ]; exact helLt)
                                    hnodup hnoPskCur hmodesSome hmodesDec hpskSome hpskDec
                                    hfl1 hfl2 hfl4 hmL hbrOfInfo hfrOfInfo hfail47_50
                                    hdupF (by rw [helZ]; exact hprev')
                                    (by rw [helZ]; exact hbound') (by rw [helZ]; exact hnodup')
                                    (by rw [helZ]; exact hdecTailStep)
                                    (fun m_in hInvNext => hJc () m_in hInvNext)
          · -- Loop exit (`posBv.toNat = bs.length`)
            have hposEq : posBv.toNat = bs.length := by omega
            have hbsEnc : bs = encodeExtensions prevExts := by
              rw [← hprev, hposEq, List.take_length]
            have hdecEq : decodeExtensions bs = some prevExts := by
              rw [hbsEnc]
              exact Proofs.Ref.PskMtls.decodeExtensions_encodeExtensions prevExts hbound
            have hlast : preSharedKeyIsLast prevExts = true := hlastDone hposEq
            rw [hdecEq] at hMatch; dsimp only at hMatch
            by_cases hmiss : (infoL.flags &&& 1#8) ≠ 0#8 ∧ (infoL.flags &&& 2#8) = 0#8
            · rcases hmiss with ⟨hf1Nz, hf2Z⟩
              unfold validateClientHelloPskExts at hMatch
              rw [hnodup, hlast] at hMatch
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hMatch
              have hpskS : psk?.isSome = true := hfl1.mp hf1Nz
              have hmodN : modes?.isSome = false := by
                cases hm : modes?.isSome with
                | false => rfl
                | true => exact absurd hf2Z (hfl2.mpr hm)
              have hfmN :
                  prevExts.find? (·.extension_type == extTypePskKeyExchangeModes) = none := by
                cases h : prevExts.find? (·.extension_type == extTypePskKeyExchangeModes) with
                | none => rfl
                | some _ => rw [h] at hmodesSome; simp [hmodN] at hmodesSome
              have hfpS :
                  ∃ pe, prevExts.find? (·.extension_type == extTypePreSharedKey) = some pe := by
                cases h : prevExts.find? (·.extension_type == extTypePreSharedKey) with
                | none => rw [h] at hpskSome; simp [hpskS] at hpskSome
                | some pe => exact ⟨pe, rfl⟩
              rcases hfpS with ⟨pe, hpe⟩
              rw [hfmN, hpe] at hMatch; dsimp only at hMatch
              sym => fsteps_nogrp; all_goals tactic =>
                first
                | exact hMatch 109#32 infoL mL (Or.inr (Or.inr ⟨rfl, rfl⟩))
                    (sep_eq_rem_elim hmL hRm)
                | (exfalso
                   simp only [show BitVec.setWidth 32 (BitVec.setWidth 8 (1 : BitVec 32)) = 1#32
                     from rfl, show BitVec.setWidth 32 (BitVec.setWidth 8 (2 : BitVec 32)) = 2#32
                     from rfl] at *
                   first
                   | omega
                   | (exact hf1Nz ((bv8_and_prom1 infoL.flags).mp (Classical.not_not.mp ‹_›)))
                   | (exact absurd ((bv8_and_prom2 infoL.flags).mpr hf2Z) ‹_›))
            · have hvalOk := ch_psk_exit_val_ok hnodup hlast hmodesSome hmodesDec hpskSome
                hpskDec hfl1 hfl2 hmiss
              rw [hvalOk] at hMatch; dsimp only at hMatch
              sym => fsteps_nogrp; all_goals tactic =>
                first
                | exact hMatch infoL mL hfl1 hfl2 hfl4 (sep_eq_rem_elim hmL hRm)
                | omega
                | (exfalso
                   simp only [show BitVec.setWidth 32 (BitVec.setWidth 8 (1 : BitVec 32)) = 1#32
                     from rfl, show BitVec.setWidth 32 (BitVec.setWidth 8 (2 : BitVec 32)) = 2#32
                     from rfl] at *
                   apply hmiss; constructor
                   · intro hz; exact absurd ((bv8_and_prom1 infoL.flags).mpr hz) ‹_›
                   · exact (bv8_and_prom2 infoL.flags).mp ‹_›)

#assert_std3 bssl_tls13_parse_ch_psk_exts_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls
