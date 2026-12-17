/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Der
public import LeanQbe.T.Examples.BoringSsl.Ref.WebPki
public import LeanQbe.T.Examples.BoringSsl.Src.Header
public import LeanQbe.T.Examples.BoringSsl.Src.WebPkiHeader
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.Doit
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
# Shared FrameCalc V2.9 Infrastructure for `Proofs.Crypto.X509.WebPki`

Verifies 1-to-1 signature lockstep (`specs_sigs`) across all `46` WebPKI C++0 functions and
provides shared FrameCalc V2.9 byte/bitvec/cell helpers (`<= std3`, zero `public section`,
`framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.WebPki
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

/-- 1-to-1 signature lockstep across all `46` functions in `Spec.Crypto.X509.WebPki.specs`
and `Src.Crypto.X509.WebPki.bssl_webpki_fns`. -/
public theorem specs_sigs (ro : RoState) (oracle : SigOracle) :
    (specs ro oracle).map SpecEntry.sig = bssl_webpki_fns.map Fn.sig := rfl

public theorem bv8_zext32_slt_iff (a b : UInt8) :
    (BitVec.setWidth 32 a.toBitVec).slt (BitVec.setWidth 32 b.toBitVec) = decide (a < b) := by
  have haLt : 2 * (BitVec.setWidth 32 a.toBitVec).toNat < 2 ^ 32 := by
    rw [Base.bv_zext_toNat (m := 8) (n := 32) (by decide), UInt8.toNat_toBitVec]
    have := a.toNat_lt; omega
  have hbLt : 2 * (BitVec.setWidth 32 b.toBitVec).toNat < 2 ^ 32 := by
    rw [Base.bv_zext_toNat (m := 8) (n := 32) (by decide), UInt8.toNat_toBitVec]
    have := b.toNat_lt; omega
  have ha : (BitVec.setWidth 32 a.toBitVec).toInt = (a.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt haLt, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
      UInt8.toNat_toBitVec]
  have hb : (BitVec.setWidth 32 b.toBitVec).toInt = (b.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt hbLt, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
      UInt8.toNat_toBitVec]
  simp only [BitVec.slt, ha, hb, UInt8.lt_iff_toNat_lt, Int.ofNat_lt]

public theorem bv8_zext32_ult_iff (a b : UInt8) :
    (BitVec.setWidth 32 a.toBitVec).ult (BitVec.setWidth 32 b.toBitVec) = decide (a < b) := by
  simp only [BitVec.ult, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
    UInt8.toNat_toBitVec, UInt8.lt_iff_toNat_lt]

public theorem bv8_zext32_ule_iff (a b : UInt8) :
    (BitVec.setWidth 32 a.toBitVec).ule (BitVec.setWidth 32 b.toBitVec) = decide (a ≤ b) := by
  simp only [BitVec.ule, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
    UInt8.toNat_toBitVec, UInt8.le_iff_toNat_le]

public theorem bv64_add_one_eq (i : Nat) (hi : i + 1 < 2 ^ 64) :
    BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt hi]

public theorem bv64_ofNat_ult (i n : Nat) (hn : n < 2 ^ 64) (hi : i ≤ n) :
    (BitVec.ofNat 64 i).ult (BitVec.ofNat 64 n) = decide (i < n) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt hn]

public theorem webPkiFrameBytesReadable_to_bytesReadable {ro : RoState} {m : Mem 64}
    {P R : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8}
    (hSep : (P ⋆ R) m) (hFr : WebPkiFrameBytesReadable ro m R p bs) :
    BytesReadable ro m p bs := by
  rcases hFr with hRam | ⟨hDisj, R_ro, hRo⟩
  · left
    obtain ⟨ml, mr, hu, hd, _, hmr⟩ := sep_iff.mp hSep
    obtain ⟨R', hmr'⟩ := hRam mr hmr
    exact ⟨Eq ml ⋆ R', by
      have h1 : (Eq ml ⋆ (Eq (bs.At p) ⋆ R')) m := sep_iff.mpr ⟨ml, mr, hu, hd, rfl, hmr'⟩
      fperm h1⟩
  · exact Or.inr ⟨hDisj, R_ro, hRo⟩

public theorem region_to_cell8 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 1 ⋆ R) m) : ∃ v : BitVec 8, (cell8 p v ⋆ R) m := by
  obtain ⟨v, hv⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 1) h) hm)
  exact ⟨v, hv⟩

public theorem region_to_cell16 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 2 ⋆ R) m) : ∃ v : BitVec 16, (cell16 p v ⋆ R) m := by
  obtain ⟨v, hv⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 2) h) hm)
  exact ⟨v, hv⟩

public theorem cell8_eq_byte_At (p : BitVec 64) (b : UInt8) :
    cell8 p b.toBitVec = Eq (([b] : List UInt8).At p) := by
  unfold cell8 cell; dsimp only [toBits, i8, Ty.bytes, Ty.size]
  rw [BitVec.setWidth_eq]
  have h1 : Int.toBytes 1 b.toBitVec.toInt = [b] := by
    have hall : ∀ k : Fin 256, Int.toBytes 1 (UInt8.ofNat k.1).toBitVec.toInt = [UInt8.ofNat k.1] :=
      by decide +kernel
    have h := hall ⟨b.toNat, b.toNat_lt⟩
    have hbn : UInt8.ofNat b.toNat = b :=
      UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simp))
    rwa [hbn] at h
  rw [h1]

#assert_std3 specs_sigs
#assert_std3 bv8_zext32_slt_iff
#assert_std3 bv8_zext32_ult_iff
#assert_std3 bv8_zext32_ule_iff
#assert_std3 bv64_add_one_eq
#assert_std3 bv64_ofNat_ult
#assert_std3 webPkiFrameBytesReadable_to_bytesReadable
#assert_std3 region_to_cell8
#assert_std3 region_to_cell16
#assert_std3 cell8_eq_byte_At

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
