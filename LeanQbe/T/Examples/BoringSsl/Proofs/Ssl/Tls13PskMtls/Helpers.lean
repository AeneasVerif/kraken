/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.HmacHkdf.Proofs
public import LeanQbe.T.Examples.Crypto.Sha384.ProofsWp
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.Basic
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
# Shared Wave-2 Proof Helpers (`Proofs.Ssl.Tls13PskMtls.Helpers`)

Zero-`public section` (`set_option framecalc.check true`, `<= std3`) helpers shared across the
remaining 15 FrameCalc V2.9 leaf proofs in `Proofs/Ssl/Tls13PskMtls/`:
1. `pm_read_u{16,24,32}` call combinators and big-endian `BitVec` numeric lemmas.
2. `FrameBytesReadable` / `TrFrameBytesReadable` / `BytesReadable` transfer & subslice helpers.
3. `ro`-aware `BytesReadable` callee contracts for `hmac_sha256` / `hmac_sha384` and `.data.rel.ro`
   `SSL_X509_METHOD.verify_peer_cert` dispatch bundle (`PmX509VerifyPeerCertOk`).
4. Translation invariance of `HashCtxMem` for `SSL_TRANSCRIPT` stack cloning.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.PskMtls
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both
open scoped LeanQbe.T.FC

/-! ## 1. `pm_read_u{16,24,32}` Call Combinators & Big-Endian Lemmas -/

public theorem pmReadU16Bv_toNat (b0 b1 : UInt8) :
    (pmReadU16Bv b0 b1).toNat = b0.toNat * 256 + b1.toNat :=
  cwReadU16Bv_toNat b0 b1

public theorem pmReadU24Bv_toNat (b0 b1 b2 : UInt8) :
    (pmReadU24Bv b0 b1 b2).toNat = b0.toNat * 65536 + b1.toNat * 256 + b2.toNat :=
  cwReadU24Bv_toNat b0 b1 b2

private theorem bv8_getLsbD_ge8_pm (b : BitVec 8) (i : Nat) (hi : 8 ≤ i) :
    b.getLsbD i = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by omega) hi))

public theorem pmReadU32Bv_toNat (b0 b1 b2 b3 : UInt8) :
    (pmReadU32Bv b0 b1 b2 b3).toNat =
      b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat := by
  dsimp only [pmReadU32Bv]
  have h0 := b0.toBitVec.isLt; have h1 := b1.toBitVec.isLt
  have h2 := b2.toBitVec.isLt; have h3 := b3.toBitVec.isLt
  have hz : ∀ x : UInt8, (BitVec.setWidth 32 x.toBitVec).toNat = x.toNat := fun x => by
    rw [bv_zext_toNat (by decide : 8 ≤ 32)]; rfl
  have hs0 : (BitVec.setWidth 32 b0.toBitVec <<< 24).toNat = b0.toNat * 16777216 := by
    rw [BitVec.toNat_shiftLeft, hz, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by dsimp only [UInt8.toNat] at h0 ⊢; omega)
  have hs1 : (BitVec.setWidth 32 b1.toBitVec <<< 16).toNat = b1.toNat * 65536 := by
    rw [BitVec.toNat_shiftLeft, hz, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by dsimp only [UInt8.toNat] at h1 ⊢; omega)
  have hs2 : (BitVec.setWidth 32 b2.toBitVec <<< 8).toNat = b2.toNat * 256 := by
    rw [BitVec.toNat_shiftLeft, hz, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by dsimp only [UInt8.toNat] at h2 ⊢; omega)
  have hd01 : (BitVec.setWidth 32 b0.toBitVec <<< 24) &&&
      (BitVec.setWidth 32 b1.toBitVec <<< 16) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_zero]
    by_cases h24 : i < 24
    · simp [show ¬ (24 ≤ i) by omega]
    · simp [bv8_getLsbD_ge8_pm b1.toBitVec (i - 16) (by omega)]
  have hd012 : ((BitVec.setWidth 32 b0.toBitVec <<< 24) |||
      (BitVec.setWidth 32 b1.toBitVec <<< 16)) &&&
      (BitVec.setWidth 32 b2.toBitVec <<< 8) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
    by_cases h16 : i < 16
    · simp [show ¬ (24 ≤ i) by omega, show ¬ (16 ≤ i) by omega]
    · simp [bv8_getLsbD_ge8_pm b2.toBitVec (i - 8) (by omega)]
  have hd0123 : (((BitVec.setWidth 32 b0.toBitVec <<< 24) |||
      (BitVec.setWidth 32 b1.toBitVec <<< 16)) |||
      (BitVec.setWidth 32 b2.toBitVec <<< 8)) &&& BitVec.setWidth 32 b3.toBitVec = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
    by_cases h8 : i < 8
    · simp [show ¬ (24 ≤ i) by omega, show ¬ (16 ≤ i) by omega, show ¬ (8 ≤ i) by omega]
    · simp [bv8_getLsbD_ge8_pm b3.toBitVec i (by omega)]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hd0123,
    ← BitVec.add_eq_or_of_and_eq_zero _ _ hd012,
    ← BitVec.add_eq_or_of_and_eq_zero _ _ hd01,
    BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, hs0, hs1, hs2, hz,
    Nat.mod_eq_of_lt (by dsimp only [UInt8.toNat] at h0 h1 ⊢; omega),
    Nat.mod_eq_of_lt (by dsimp only [UInt8.toNat] at h0 h1 h2 ⊢; omega),
    Nat.mod_eq_of_lt (by dsimp only [UInt8.toNat] at h0 h1 h2 h3 ⊢; omega)]

public theorem bv64_zext16_pmU16_lt (bs : List UInt8) (off : Nat) :
    (BitVec.setWidth 64 (pmReadU16Bv (bs.getD off 0) (bs.getD (off + 1) 0))).toNat =
      cwReadU16Nat bs off ∧ cwReadU16Nat bs off < 2 ^ 16 := by
  have h1 : (BitVec.setWidth 64 (pmReadU16Bv (bs.getD off 0) (bs.getD (off + 1) 0))).toNat =
      cwReadU16Nat bs off := by
    rw [bv_zext_toNat (by decide : 16 ≤ 64), pmReadU16Bv_toNat]; rfl
  have h2 : cwReadU16Nat bs off < 2 ^ 16 := by
    dsimp only [cwReadU16Nat]
    have ha := (bs.getD off 0).toBitVec.isLt; have hb := (bs.getD (off + 1) 0).toBitVec.isLt
    dsimp only [UInt8.toNat] at ha hb ⊢; omega
  exact ⟨h1, h2⟩

public theorem bv64_zext32_pmU24_lt (bs : List UInt8) (off : Nat) :
    (BitVec.setWidth 64
      (pmReadU24Bv (bs.getD off 0) (bs.getD (off + 1) 0) (bs.getD (off + 2) 0))).toNat =
      cwReadU24Nat bs off ∧ cwReadU24Nat bs off < 2 ^ 24 := by
  have h1 : (BitVec.setWidth 64
      (pmReadU24Bv (bs.getD off 0) (bs.getD (off + 1) 0) (bs.getD (off + 2) 0))).toNat =
      cwReadU24Nat bs off := by
    rw [bv_zext_toNat (by decide : 32 ≤ 64), pmReadU24Bv_toNat]; rfl
  have h2 : cwReadU24Nat bs off < 2 ^ 24 := by
    dsimp only [cwReadU24Nat]
    have ha := (bs.getD off 0).toBitVec.isLt; have hb := (bs.getD (off + 1) 0).toBitVec.isLt
    have hc := (bs.getD (off + 2) 0).toBitVec.isLt
    dsimp only [UInt8.toNat] at ha hb hc ⊢; omega
  exact ⟨h1, h2⟩

public theorem call_pm_read_u16 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {base : BitVec 64} {bs : List UInt8} {off : Nat} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i16] → Expr Val Cont rs}
    (hU16 : Γ.Has "pm_read_u16" (pmReadU16Spec ro))
    (hbr : BytesReadable ro m base bs) (hfit : off + 2 ≤ bs.length)
    (hmax : bs.length < 2 ^ 64) (ha : a.val = base + BitVec.ofNat 64 off)
    (hk : wpRoInd ro Γ Ψ Q X
      (k (pmReadU16Bv (bs.getD off 0) (bs.getD (off + 1) 0), ())) m) :
    wpRoInd ro Γ Ψ Q X (.call "pm_read_u16" (as := [i64]) (bs := [i16]) (a, ()) k) m := by
  have hsub := bytesReadable_subslice hbr hfit hmax
  have hsl : (bs.drop off).take 2 = [bs.getD off 0, bs.getD (off + 1) 0] := by
    have h0 : off < bs.length := by omega
    have h1 : off + 1 < bs.length := by omega
    simp only [List.getD, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
      Option.getD_some]
    rw [List.drop_eq_getElem_cons h0, List.take_succ_cons,
      List.drop_eq_getElem_cons h1, List.take_succ_cons, List.take_zero]
  rw [hsl] at hsub
  refine wpRoInd_call_m hU16 ?_
  dsimp only [vals, pmReadU16Spec]; rw [ha]
  exact ⟨bs.getD off 0, bs.getD (off + 1) 0, hsub, hk⟩

public theorem call_pm_read_u24 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {base : BitVec 64} {bs : List UInt8} {off : Nat} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hU24 : Γ.Has "pm_read_u24" (pmReadU24Spec ro))
    (hbr : BytesReadable ro m base bs) (hfit : off + 3 ≤ bs.length)
    (hmax : bs.length < 2 ^ 64) (ha : a.val = base + BitVec.ofNat 64 off)
    (hk : wpRoInd ro Γ Ψ Q X
      (k (pmReadU24Bv (bs.getD off 0) (bs.getD (off + 1) 0) (bs.getD (off + 2) 0), ())) m) :
    wpRoInd ro Γ Ψ Q X (.call "pm_read_u24" (as := [i64]) (bs := [i32]) (a, ()) k) m := by
  have hsub := bytesReadable_subslice hbr hfit hmax
  have hsl : (bs.drop off).take 3 =
      [bs.getD off 0, bs.getD (off + 1) 0, bs.getD (off + 2) 0] := by
    have h0 : off < bs.length := by omega
    have h1 : off + 1 < bs.length := by omega
    have h2 : off + 2 < bs.length := by omega
    simp only [List.getD, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2, Option.getD_some]
    rw [List.drop_eq_getElem_cons h0, List.take_succ_cons,
      List.drop_eq_getElem_cons h1, List.take_succ_cons,
      List.drop_eq_getElem_cons h2, List.take_succ_cons, List.take_zero]
  rw [hsl] at hsub
  refine wpRoInd_call_m hU24 ?_
  dsimp only [vals, pmReadU24Spec]; rw [ha]
  exact ⟨bs.getD off 0, bs.getD (off + 1) 0, bs.getD (off + 2) 0, hsub, hk⟩

public theorem call_pm_read_u32 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {base : BitVec 64} {bs : List UInt8} {off : Nat} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hU32 : Γ.Has "pm_read_u32" (pmReadU32Spec ro))
    (hbr : BytesReadable ro m base bs) (hfit : off + 4 ≤ bs.length)
    (hmax : bs.length < 2 ^ 64) (ha : a.val = base + BitVec.ofNat 64 off)
    (hk : wpRoInd ro Γ Ψ Q X
      (k (pmReadU32Bv (bs.getD off 0) (bs.getD (off + 1) 0)
        (bs.getD (off + 2) 0) (bs.getD (off + 3) 0), ())) m) :
    wpRoInd ro Γ Ψ Q X (.call "pm_read_u32" (as := [i64]) (bs := [i32]) (a, ()) k) m := by
  have hsub := bytesReadable_subslice hbr hfit hmax
  have hsl : (bs.drop off).take 4 =
      [bs.getD off 0, bs.getD (off + 1) 0, bs.getD (off + 2) 0, bs.getD (off + 3) 0] := by
    have h0 : off < bs.length := by omega
    have h1 : off + 1 < bs.length := by omega
    have h2 : off + 2 < bs.length := by omega
    have h3 : off + 3 < bs.length := by omega
    simp only [List.getD, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h3, Option.getD_some]
    rw [List.drop_eq_getElem_cons h0, List.take_succ_cons,
      List.drop_eq_getElem_cons h1, List.take_succ_cons,
      List.drop_eq_getElem_cons h2, List.take_succ_cons,
      List.drop_eq_getElem_cons h3, List.take_succ_cons, List.take_zero]
  rw [hsl] at hsub
  refine wpRoInd_call_m hU32 ?_
  dsimp only [vals, pmReadU32Spec]; rw [ha]
  exact ⟨bs.getD off 0, bs.getD (off + 1) 0, bs.getD (off + 2) 0, bs.getD (off + 3) 0, hsub, hk⟩

public theorem load_byte_getD_of_bytesReadable {ro : RoState} {m : Mem 64} {p : BitVec 64}
    {bs : List UInt8} {off : Nat} (hbr : BytesReadable ro m p bs)
    (hlt : off < bs.length) (hmax : bs.length < 2 ^ 64) :
    loadVal (roLoadMem ro.mem m) i8 (p + BitVec.ofNat 64 off) =
      some (bs.getD off 0).toBitVec := by
  have h := load_byte_of_bytesReadable hbr hlt hmax
  simpa [List.getD, List.getElem?_eq_getElem hlt] using h

/-! ## 2. `FrameBytesReadable`, `TrFrameBytesReadable`, & Byte-Slice Helpers -/

public theorem frameBytesReadable_subslice {ro : RoState} {m : Mem 64} {R : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8} {off len : Nat}
    (hf : FrameBytesReadable ro m R p bs) (hfit : off + len ≤ bs.length)
    (hmax : bs.length < 2 ^ 64) :
    FrameBytesReadable ro m R (p + BitVec.ofNat 64 off) ((bs.drop off).take len) := by
  rcases hf with hram | ⟨hd, R_ro, hro⟩
  · left; intro mr hmr
    obtain ⟨R', hR'⟩ := hram mr hmr
    have hfoc := bytes_slice_focus (p := p) (bs := bs) (len := bs.length) (off := off)
      (n := len) rfl hfit hmax hR'
    exact ⟨_, hfoc⟩
  · right; refine ⟨hd, ?_⟩
    have hfoc := bytes_slice_focus (p := p) (bs := bs) (len := bs.length) (off := off)
      (n := len) rfl hfit hmax hro
    exact ⟨_, hfoc⟩

public theorem frameBytesReadable_rebind {ro : RoState} {m m' : Mem 64} {R : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8}
    (hf : FrameBytesReadable ro m R p bs)
    (hdisj : m.inter ro.mem = ∅ → m'.inter ro.mem = ∅) :
    FrameBytesReadable ro m' R p bs := by
  rcases hf with hram | ⟨hd, R_ro, hro⟩
  · exact Or.inl hram
  · exact Or.inr ⟨hdisj hd, R_ro, hro⟩

public theorem frameBytesReadable_add_l {ro : RoState} {m : Mem 64} {A R : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8}
    (hf : FrameBytesReadable ro m R p bs) :
    FrameBytesReadable ro m (A ⋆ R) p bs := by
  rcases hf with hram | hro
  · left; intro mr hmr
    rcases sep_iff.mp hmr with ⟨m1, m2, hu, hd, _, h2⟩
    obtain ⟨R', hR'⟩ := hram m2 h2
    exact ⟨Eq m1 ⋆ R', by
      have h1 : (Eq m1 ⋆ (Eq (bs.At p) ⋆ R')) mr := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR'⟩
      fperm h1⟩
  · exact Or.inr hro

public theorem frameBytesReadable_of_sep_eq {ro : RoState} {m : Mem 64} {R : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8} (h : ∀ mr, R mr → ∃ R', (Eq (bs.At p) ⋆ R') mr) :
    FrameBytesReadable ro m R p bs :=
  Or.inl h

public theorem trFrameBytesReadable_add_l {ro : RoState} {m m' : Mem 64} {A R : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8}
    (hf : TrFrameBytesReadable ro m R p bs) :
    TrFrameBytesReadable ro m' (A ⋆ R) p bs := by
  intro mr hmr
  rcases sep_iff.mp hmr with ⟨m1, m2, hu, hd, _, h2⟩
  obtain ⟨R', hR'⟩ := hf m2 h2
  exact ⟨Eq m1 ⋆ R', by
    have h1 : (Eq m1 ⋆ (Eq (bs.At p) ⋆ R')) mr := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR'⟩
    fperm h1⟩

public theorem trFrameBytesReadable_to_frame {ro : RoState} {m m' : Mem 64} {R : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8}
    (hf : TrFrameBytesReadable ro m R p bs) :
    FrameBytesReadable ro m' R p bs :=
  Or.inl hf

public theorem cell8_eq_At_singleton (p : BitVec 64) (b : UInt8) :
    cell (t := i8) p b.toBitVec = Eq ([b].At p) := by
  funext mx
  dsimp only [cell, bytes, Ty.bytes, Ty.size, toBits]
  have hb : Int.toBytes 1 (BitVec.setWidth 8 b.toBitVec).toInt = [b] := by
    rw [BitVec.setWidth_eq, toBytes1_bv8]
    congr 1; exact UInt8.eq_of_toBitVec_eq (by simp)
  rw [hb]

public theorem region_split_many_add {a : BitVec 64} {n1 n2 : Nat} (h : n1 + n2 ≤ 2 ^ 64) :
    region a (n1 + n2) = (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) :=
  region_split h

public theorem wpRoInd_callInd_pm {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {fn : Arg Val i64} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost} {Q' : Post bs}
    (hpre : Ψ fn.val as bs (vals args) m Q' X)
    (hcont : ∀ r m', Q' r m' → wpRoInd ro Γ Ψ Q X (k r) m') :
    wpRoInd ro Γ Ψ Q X (.callInd fn args k) m :=
  ⟨Q', X, hpre, hcont, fun _ _ _ _ hx => hx⟩

/-! ## 3. `ro`-Aware HMAC & `.data.rel.ro` X.509 Callee Contracts -/

/-- `ro`-aware `BytesReadable` callee spec for `hmac_sha256` (exact analog of
`bsslHkdfExtract256RoSpec` in `Proofs.Ssl.Tls13Enc.Basic`). -/
@[expose] public def pmHmacSha256RoSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out, key, klen, msg, mlen, work, ()) m Q _ =>
    if klen.toNat < HmacHkdf.maxMsgBytes ∧ mlen.toNat < HmacHkdf.maxMsgBytes then
      ∃ (kbs mbs : List UInt8) (R : Mem 64 → Prop),
        klen.toNat = kbs.length ∧ mlen.toNat = mbs.length ∧
        (region out 32 ⋆ region work HmacHkdf.hmacWorkBytes ⋆ R) m ∧
        BytesReadable ro m key kbs ∧ BytesReadable ro m msg mbs ∧
        ∀ m', (Eq ((HmacHkdf.hmacSha256 kbs mbs).At out) ⋆
          Eq ((List.replicate HmacHkdf.hmacWorkBytes 0).At work) ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m

/-- `ro`-aware `BytesReadable` callee spec for `hmac_sha384` (exact analog of
`bsslHkdfExtract384RoSpec` in `Proofs.Ssl.Tls13Enc.Basic`). -/
@[expose] public def pmHmacSha384RoSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out, key, klen, msg, mlen, work, ()) m Q _ =>
    if klen.toNat < Sha512.maxMsgBytes ∧ mlen.toNat < Sha512.maxMsgBytes then
      ∃ (kbs mbs : List UInt8) (R : Mem 64 → Prop),
        kbs.length = klen.toNat ∧ mbs.length = mlen.toNat ∧
        (region out 48 ⋆ region work Sha384.hmacSha384WorkBytes ⋆ R) m ∧
        BytesReadable ro m key kbs ∧ BytesReadable ro m msg mbs ∧
        ∀ m', (Eq ((Sha384.Spec.hmacSha384 kbs mbs).At out) ⋆
          Eq ((List.replicate Sha384.hmacSha384WorkBytes 0).At work) ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m

/-- `.data.rel.ro` `SSL_X509_METHOD.verify_peer_cert` indirect-call dispatch bundle (defeq to
`Proofs.Ssl.Tls13Client.X509VerifyPeerCertOk`). -/
@[expose] public def PmX509VerifyPeerCertOk (ro : RoState) (Ψ : CodeSpecEnv) : Prop :=
  ∀ (x509Ptr : BitVec 64) (xm : SSL_X509_METHOD) (R_ro : Mem 64 → Prop),
    x509Ptr ≠ 0#64 → (Eq (xm.At x509Ptr) ⋆ R_ro) ro.mem →
    ∀ a m Q X, bsslX509VerifyPeerCertSpec ro a m Q X →
      Ψ xm.verify_peer_cert [i64, i64, i64] [i32] a m Q X

public theorem pm_load_x509Method_verify_peer_cert {ro : RoState} {x509Ptr : BitVec 64}
    {xm : SSL_X509_METHOD} {R_ro : Mem 64 → Prop} {m : Mem 64}
    (hdisj : m.inter ro.mem = ∅) (hro : (Eq (xm.At x509Ptr) ⋆ R_ro) ro.mem) :
    loadVal (roLoadMem ro.mem m) i64 (x509Ptr + 32#64) = some xm.verify_peer_cert :=
  roMethodField_load ro x509Ptr xm.verify_peer_cert xm.toBytes 40 32 R_ro m hdisj
    (SSL_X509_METHOD.toBytes_length xm) (by decide) (by decide)
    (SSL_X509_METHOD.slice_verify_peer_cert xm) hro

/-! ## 4. `#assert_std3` Axiom Audits -/

#assert_std3 pmReadU16Bv_toNat
#assert_std3 pmReadU24Bv_toNat
#assert_std3 pmReadU32Bv_toNat
#assert_std3 bv64_zext16_pmU16_lt
#assert_std3 bv64_zext32_pmU24_lt
#assert_std3 call_pm_read_u16
#assert_std3 call_pm_read_u24
#assert_std3 call_pm_read_u32
#assert_std3 load_byte_getD_of_bytesReadable
#assert_std3 frameBytesReadable_subslice
#assert_std3 frameBytesReadable_rebind
#assert_std3 frameBytesReadable_add_l
#assert_std3 frameBytesReadable_of_sep_eq
#assert_std3 trFrameBytesReadable_add_l
#assert_std3 trFrameBytesReadable_to_frame
#assert_std3 cell8_eq_At_singleton
#assert_std3 region_split_many_add
#assert_std3 wpRoInd_callInd_pm
#assert_std3 pm_load_x509Method_verify_peer_cert

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls
