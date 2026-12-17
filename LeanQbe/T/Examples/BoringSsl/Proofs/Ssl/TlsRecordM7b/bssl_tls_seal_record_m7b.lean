/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.Rfc8446Record
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecordM7b
public import LeanQbe.T.Examples.BoringSsl.Src.Header
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.TlsRecordM7b
public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.Rfc8446
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecord.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecordM7b.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.WnfSyntax
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.WnfSyntax
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof for Zero-Stack `bssl_tls_seal_record_m7b`
(`Proofs.Ssl.TlsRecordM7b.bssl_tls_seal_record_m7b`)

Proves `bssl_tls_seal_record_m7b` against `bsslTlsSealRecordM7bSpec ro` (reusing Case-4 exact
in-place `EAes` / `EChaCha20Poly1305` `sealv` contracts, with zero `inner_buf[16385]` stack array,
explicit `*out_len_cap`, and exact `Spec.Rfc8446.TLSCiphertext.seal` refinement).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecordM7b

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Rfc8446
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecordM7b
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.TlsRecordM7b
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecord
open scoped LeanQbe.T.FC

private theorem m7b_seal_max_inner_m1 : (2 ^ 64 - BitVec.toNat (1 : BitVec 64) +
    BitVec.toNat (16385 : BitVec 64)) % 2 ^ 64 = 16384 := by decide

private theorem m7b_seal_max_inner_m1_sub (ptLen : BitVec 64) (hle : ptLen.toNat ≤ 16384) :
    (2 ^ 64 - ptLen.toNat + (2 ^ 64 - BitVec.toNat (1 : BitVec 64) +
      BitVec.toNat (16385 : BitVec 64))) % 2 ^ 64 = 16384 - ptLen.toNat := by
  have : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  have : BitVec.toNat (16385 : BitVec 64) = 16385 := rfl
  omega

private theorem m7b_seal_zext8_32_eq_zero (x : BitVec 8) :
    (BitVec.setWidth 32 x = 0#32) ↔ (x = 0#8) := by revert x; decide

private theorem m7b_seal_sext3_toNat : (BitVec.signExtend 64 (3 : BitVec 32)).toNat = 3 := rfl

private theorem m7b_seal_hdr5_stores_eq (b0 b1 b2 b3 b4 : UInt8) :
    let s1 := Int.toBytes 4 (0#32).toInt ++ List.drop 4 [b0, b1, b2, b3, b4]
    let s2 := List.take 4 s1 ++ Int.toBytes 1 (0#8).toInt ++ List.drop (4 + 1) s1
    let s3 := Int.toBytes 1 (23#8).toInt ++ List.drop 1 s2
    let s4 := List.take 1 s3 ++ Int.toBytes 1 (3#8).toInt ++ List.drop (1 + 1) s3
    let s5 := List.take 2 s4 ++ Int.toBytes 1 (3#8).toInt ++ List.drop (2 + 1) s4
    List.take 3 s5 = [23, 3, 3] ∧ List.drop (3 + 2) s5 = [] := ⟨rfl, rfl⟩

private theorem m7b_seal_list_len5_eq {α : Type} {xs : List α} (h : xs.length = 5) :
    ∃ a b c d e, xs = [a, b, c, d, e] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | _⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨a, b, c, d, e, rfl⟩

private theorem m7b_seal_ult_zero_false {x : BitVec 64} (h : BitVec.ult (0 : BitVec 64) x = false) :
    x.toNat = 0 := by
  simp only [BitVec.ult, decide_eq_false_iff_not] at h
  have : (0 : BitVec 64).toNat = 0 := rfl; omega

private theorem m7b_seal_encodeU16BE_eq (n : Nat) : encodeU16BE n = CbsCbb.encodeU16BE n := by
  simp [encodeU16BE, CbsCbb.encodeU16BE]

private theorem m7b_seal_hSealOk (c : Tls13Cipher) (keys : Tls13TrafficKeys) (actx : SSL_AEAD_CTX)
    (ptBs : List UInt8) (ctypeAndPad ptLen : BitVec 64)
    (hseqNe : actx.seq ≠ 0xffffffffffffffff#64)
    (hctNe : BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64) ≠ 0#8)
    (hptL : ptBs.length = ptLen.toNat) (hptLe : ptLen.toNat ≤ 16384)
    (hpadLe : (ctypeAndPad >>> 8).toNat ≤ 16384 - ptLen.toNat) :
    tlsRecordSealBssl c keys (UInt64.ofBitVec actx.seq) ptBs
      (UInt8.ofBitVec (BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64))) (ctypeAndPad >>> 8).toNat =
      .ok (Tls13.tls13RecordSeal c keys (UInt64.ofBitVec actx.seq) ptBs
        (UInt8.ofBitVec (BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64)))
        (ctypeAndPad >>> 8).toNat) := by
  dsimp only [tlsRecordSealBssl]
  have hseqB : (UInt64.ofBitVec actx.seq == UInt64.ofNat (2 ^ 64 - 1)) = false :=
    beq_false_of_ne (fun h => hseqNe (congrArg UInt64.toBitVec h))
  have hctB : (UInt8.ofBitVec (BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64)) == 0) = false :=
    beq_false_of_ne (fun h => hctNe (congrArg UInt8.toBitVec h))
  have hlenB : ¬ (ptBs.length + 1 + (ctypeAndPad >>> 8).toNat > tls13MaxInnerPlainLen) := by
    dsimp only [tls13MaxInnerPlainLen]; omega
  rw [ite_eq_right (by rw [hseqB]; decide), ite_eq_right (by rw [hctB]; decide),
    ite_eq_right hlenB]

private theorem m7b_seal_unpack_out {actx : SSL_AEAD_CTX}
    {actxPtr outRecPtr outCapPtr : BitVec 64} {outCap : BitVec 64} {totalLen : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hmReg : (Eq (actx.At actxPtr) ⋆ region outRecPtr totalLen ⋆ cell64 outCapPtr outCap ⋆ R) m) :
    ∃ (outOld : List UInt8), outOld.length = totalLen ∧
      (Eq (actx.At actxPtr) ⋆ bytes outRecPtr outOld ⋆ cell64 outCapPtr outCap ⋆ R) m := by
  rcases sep_iff.mp (by fperm hmReg : (region outRecPtr totalLen ⋆ _) m) with
    ⟨_, m2, hu, hd, ⟨bs, hl, rfl⟩, h2⟩
  exact ⟨bs, hl, by have h := sep_iff.mpr ⟨bs.At outRecPtr, m2, hu, hd, rfl, h2⟩
                    dsimp only [bytes]; fperm h⟩

private theorem m7b_seal_hdBase {actx : SSL_AEAD_CTX} {actxPtr outRecPtr outCapPtr : BitVec 64}
    {outOld : List UInt8} {outCap : BitVec 64} {R : Mem 64 → Prop} {m roMem : Mem 64}
    (hdisj : m.inter roMem = ∅)
    (hm : (Eq (actx.At actxPtr) ⋆ bytes outRecPtr outOld ⋆ cell64 outCapPtr outCap ⋆ R) m) :
    (actx.toBytes.At actxPtr).inter roMem = ∅ ∧
    (outOld.At outRecPtr).inter roMem = ∅ ∧
    ((Int.toBytes 8 outCap.toInt).At outCapPtr).inter roMem = ∅ := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨_, _, _, _, hmp, _, hdp, _⟩ := inter_ro_sep_elim hdisj
      (by framecalc : (Eq (actx.At actxPtr) ⋆ (bytes outRecPtr outOld ⋆
        cell64 outCapPtr outCap ⋆ R)) m)
    dsimp only [SSL_AEAD_CTX.At] at hmp; exact hmp ▸ hdp
  · obtain ⟨_, _, _, _, hmp, _, hdp, _⟩ := inter_ro_sep_elim hdisj
      (by framecalc : (bytes outRecPtr outOld ⋆ (Eq (actx.At actxPtr) ⋆
        cell64 outCapPtr outCap ⋆ R)) m)
    exact hmp ▸ hdp
  · obtain ⟨_, _, _, _, hmp, _, hdp, _⟩ := inter_ro_sep_elim hdisj
      (by framecalc : (cell64 outCapPtr outCap ⋆ (Eq (actx.At actxPtr) ⋆
        bytes outRecPtr outOld ⋆ R)) m)
    rw [cell64_eq_bytes] at hmp; exact hmp ▸ hdp

private theorem m7b_seal_pt_readable_lift {ro : RoState} {m m1b : Mem 64} {P R : Mem 64 → Prop}
    {ptPtr : BitVec 64} {ptBs : List UInt8} (hdM1b : m1b.inter ro.mem = ∅)
    (hRdPt : FrameBytesReadable ro m R ptPtr ptBs) :
    (∀ mr, (P ⋆ withRoDisj R ro.mem) mr → ∃ R', (Eq (ptBs.At ptPtr) ⋆ R') mr) ∨
    (m1b.inter ro.mem = ∅ ∧ ∃ R_ro, (Eq (ptBs.At ptPtr) ⋆ R_ro) ro.mem) := by
  rcases hRdPt with hR | ⟨_, hRo⟩
  · left; intro mr hmr
    rcases sep_iff.mp (by fperm hmr : (withRoDisj R ro.mem ⋆ P) mr) with ⟨a, b, hu, hd, ha, hb⟩
    obtain ⟨R', hpt⟩ := hR a ha.1
    have hcomb : ((Eq (ptBs.At ptPtr) ⋆ R') ⋆ P) mr := sep_iff.mpr ⟨a, b, hu, hd, hpt, hb⟩
    exact ⟨_, by fperm hcomb⟩
  · exact Or.inr ⟨hdM1b, hRo⟩

private theorem m7b_seal_hdr_copy_pack {ro : RoState} {actx : SSL_AEAD_CTX}
    {actxPtr outRecPtr outCapPtr hdrPtr : BitVec 64}
    {outOld aadBs : List UInt8} {outCap : BitVec 64} {Rro : Mem 64 → Prop} {m : Mem 64}
    (_haadL : aadBs.length = 5) (h5le : 5 ≤ outOld.length) (houtLt : outOld.length < 2 ^ 64)
    (hmHdr : (Eq (actx.At actxPtr) ⋆ bytes outRecPtr outOld ⋆
      cell64 outCapPtr outCap ⋆ Rro ⋆ bytes hdrPtr aadBs) m) :
    let R_hcp := bytes (outRecPtr + 5#64) (outOld.drop 5) ⋆ Eq (actx.At actxPtr) ⋆
      cell64 outCapPtr outCap ⋆ Rro ⋆ bytes hdrPtr aadBs
    (region outRecPtr 5 ⋆ R_hcp) m ∧
    FrameBytesReadable ro m R_hcp hdrPtr aadBs ∧
    ∀ m1b, (Eq (aadBs.At outRecPtr) ⋆ R_hcp) m1b →
      (Eq (actx.At actxPtr) ⋆ bytes outRecPtr aadBs ⋆
        bytes (outRecPtr + 5#64) (outOld.drop 5) ⋆
        cell64 outCapPtr outCap ⋆ bytes hdrPtr aadBs ⋆ Rro) m1b := by
  intro R_hcp
  have hOutSp := bytes_append_eq outRecPtr (outOld.take 5) (outOld.drop 5) (by simp; omega)
  rw [List.length_take_of_le h5le, List.take_append_drop] at hOutSp
  refine ⟨?_, ?_, ?_⟩
  · rw [← hOutSp] at hmHdr
    have h1 : (bytes outRecPtr (outOld.take 5) ⋆ R_hcp) m := by dsimp only [R_hcp]; fperm hmHdr
    exact sep_mono (fun _ (hx : _ = _) => ⟨outOld.take 5, List.length_take_of_le h5le, hx.symm⟩) h1
  · exact Or.inl fun mr hmr => ⟨bytes (outRecPtr + 5#64) (outOld.drop 5) ⋆
      Eq (actx.At actxPtr) ⋆ cell64 outCapPtr outCap ⋆ Rro, by
        dsimp only [R_hcp, bytes] at hmr ⊢; fperm hmr⟩
  · intro m1b hm1b
    dsimp only [R_hcp, bytes] at hm1b ⊢; fperm hm1b

private theorem m7b_seal_body_split_pt {bodyPtr : BitVec 64} {bodyOld ptBs : List UInt8}
    {ptLen padZeros : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hptL : ptBs.length = ptLen.toNat)
    (hbodyL : bodyOld.length = ptLen.toNat + 1 + padZeros.toNat + 16)
    (h16385 : ptLen.toNat + 1 + padZeros.toNat ≤ 16385)
    (hm : (bytes bodyPtr bodyOld ⋆ F) m) :
    let Rcp := bytes (bodyPtr + BitVec.ofNat 64 ptLen.toNat) (bodyOld.drop ptLen.toNat) ⋆ F
    (region bodyPtr ptLen.toNat ⋆ Rcp) m ∧
    ∀ m', (Eq (ptBs.At bodyPtr) ⋆ Rcp) m' →
      (bytes bodyPtr (ptBs ++ bodyOld.drop ptLen.toNat) ⋆ F) m' := by
  intro Rcp
  have hsp0 := bytes_append_eq bodyPtr (bodyOld.take ptLen.toNat) (bodyOld.drop ptLen.toNat)
    (by simp [hbodyL]; omega)
  have htkL : (bodyOld.take ptLen.toNat).length = ptLen.toNat :=
    List.length_take_of_le (by omega)
  rw [htkL, List.take_append_drop] at hsp0
  have hsp1 := bytes_append_eq bodyPtr ptBs (bodyOld.drop ptLen.toNat)
    (by simp [hptL, hbodyL]; omega)
  rw [hptL] at hsp1
  refine ⟨?_, fun m' hm' => ?_⟩
  · rw [← hsp0] at hm
    have h1 : (bytes bodyPtr (bodyOld.take ptLen.toNat) ⋆ Rcp) m := by dsimp only [Rcp]; fperm hm
    exact sep_mono (fun _ (hx : _ = _) => ⟨bodyOld.take ptLen.toNat, htkL, hx.symm⟩) h1
  · rw [← hsp1]; dsimp only [Rcp, bytes] at hm' ⊢; fperm hm'

private theorem m7b_seal_body_ct_eq {ptBs tailOld : List UInt8} {ptLen : BitVec 64}
    {ctype : BitVec 8} (hptL : ptBs.length = ptLen.toNat) (_htailPos : 1 ≤ tailOld.length) :
    (ptBs ++ tailOld).take ptLen.toNat ++ [UInt8.ofBitVec ctype] ++
      (ptBs ++ tailOld).drop (ptLen.toNat + 1) =
    ptBs ++ [UInt8.ofBitVec ctype] ++ tailOld.drop 1 := by
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.drop_append, hptL, List.drop_of_length_le (by omega), List.nil_append,
    show ptLen.toNat + 1 - ptLen.toNat = 1 by omega]

private theorem m7b_seal_body_pad_pack {bodyPtr : BitVec 64} {ptBs tail1 : List UInt8}
    {ptLen padZeros : BitVec 64} {ctype : BitVec 8} {F : Mem 64 → Prop} {m : Mem 64}
    (hptL : ptBs.length = ptLen.toNat)
    (htail1L : tail1.length = padZeros.toNat + 16)
    (h16385 : ptLen.toNat + 1 + padZeros.toNat ≤ 16385)
    (hm : (bytes bodyPtr (ptBs ++ [UInt8.ofBitVec ctype] ++ tail1) ⋆ F) m) :
    let innerLen := ptLen.toNat + 1 + padZeros.toNat
    let innerPacked := Tls13.tls13PackInnerPlaintext ptBs (UInt8.ofBitVec ctype) padZeros.toNat
    let Rpad := bytes bodyPtr (ptBs ++ [UInt8.ofBitVec ctype]) ⋆
      bytes (bodyPtr + BitVec.ofNat 64 innerLen) (tail1.drop padZeros.toNat) ⋆ F
    (region (bodyPtr + BitVec.ofNat 64 (ptLen.toNat + 1)) padZeros.toNat ⋆ Rpad) m ∧
    ∀ m', (Eq ((List.replicate padZeros.toNat 0).At
        (bodyPtr + BitVec.ofNat 64 (ptLen.toNat + 1))) ⋆ Rpad) m' →
      (bytes bodyPtr innerPacked ⋆ region (bodyPtr + BitVec.ofNat 64 innerLen) 16 ⋆ F) m' := by
  intro innerLen innerPacked Rpad
  have hsp1 := bytes_append_eq bodyPtr (ptBs ++ [UInt8.ofBitVec ctype]) tail1
    (by simp [hptL, htail1L]; omega)
  rw [show (ptBs ++ [UInt8.ofBitVec ctype]).length = ptLen.toNat + 1 by simp [hptL]] at hsp1
  have hsp2 := bytes_append_eq (bodyPtr + BitVec.ofNat 64 (ptLen.toNat + 1))
    (tail1.take padZeros.toNat) (tail1.drop padZeros.toNat) (by simp [htail1L]; omega)
  have htkL : (tail1.take padZeros.toNat).length = padZeros.toNat :=
    List.length_take_of_le (by omega)
  have haddInner : bodyPtr + BitVec.ofNat 64 (ptLen.toNat + 1) +
      BitVec.ofNat 64 padZeros.toNat = bodyPtr + BitVec.ofNat 64 innerLen := by
    dsimp only [innerLen]; apply BitVec.eq_of_toNat_eq; wnf; omega
  rw [htkL, haddInner, List.take_append_drop] at hsp2
  refine ⟨?_, fun m' hm' => ?_⟩
  · rw [← hsp1, ← hsp2] at hm
    have h1 : (bytes (bodyPtr + BitVec.ofNat 64 (ptLen.toNat + 1))
        (tail1.take padZeros.toNat) ⋆ Rpad) m := by dsimp only [Rpad]; fperm hm
    exact sep_mono (fun _ (hx : _ = _) => ⟨tail1.take padZeros.toNat, htkL, hx.symm⟩) h1
  · have hpackSp := bytes_append_eq bodyPtr (ptBs ++ [UInt8.ofBitVec ctype])
      (List.replicate padZeros.toNat 0) (by simp [hptL]; omega)
    rw [show (ptBs ++ [UInt8.ofBitVec ctype]).length = ptLen.toNat + 1 by simp [hptL]] at hpackSp
    have hpackEq : ptBs ++ [UInt8.ofBitVec ctype] ++ List.replicate padZeros.toNat 0 =
        innerPacked := rfl
    rw [hpackEq] at hpackSp
    have h1 : (bytes (bodyPtr + BitVec.ofNat 64 innerLen) (tail1.drop padZeros.toNat) ⋆
        (bytes bodyPtr innerPacked ⋆ F)) m' := by
      rw [← hpackSp]; dsimp only [Rpad, bytes] at hm' ⊢; fperm hm'
    have h2 : (region (bodyPtr + BitVec.ofNat 64 innerLen) 16 ⋆
        (bytes bodyPtr innerPacked ⋆ F)) m' :=
      sep_mono (fun _ (hx : _ = _) =>
        ⟨tail1.drop padZeros.toNat, by simp [htail1L], hx.symm⟩) h1
    fperm h2

private theorem m7b_seal_hdM1b {roMem m1b : Mem 64} {actx : SSL_AEAD_CTX}
    {actxPtr outRecPtr outCapPtr hdrPtr : BitVec 64}
    {outOld aadBs : List UInt8} {outCap : BitVec 64} {R : Mem 64 → Prop}
    (haadL : aadBs.length = 5) (h5le : 5 ≤ outOld.length) (houtLt : outOld.length < 2 ^ 64)
    (hdHdr : (aadBs.At hdrPtr).inter roMem = ∅)
    (hdBase : (actx.toBytes.At actxPtr).inter roMem = ∅ ∧
      (outOld.At outRecPtr).inter roMem = ∅ ∧
      ((Int.toBytes 8 outCap.toInt).At outCapPtr).inter roMem = ∅)
    (hm1b : (Eq (actx.At actxPtr) ⋆ bytes outRecPtr aadBs ⋆
      bytes (outRecPtr + 5#64) (outOld.drop 5) ⋆
      cell64 outCapPtr outCap ⋆ bytes hdrPtr aadBs ⋆ withRoDisj R roMem) m1b) :
    m1b.inter roMem = ∅ := by
  have hcomb := bytes_append_eq outRecPtr aadBs (outOld.drop 5) (by simp [haadL]; omega)
  rw [haadL] at hcomb
  have hmR : (Eq (actx.At actxPtr) ⋆ (bytes outRecPtr (aadBs ++ outOld.drop 5) ⋆
      (cell64 outCapPtr outCap ⋆ (bytes hdrPtr aadBs ⋆ withRoDisj R roMem)))) m1b := by
    rw [← hcomb]; fperm hm1b
  exact inter_ro_sep_of hmR
    (fun _ h => by dsimp only [SSL_AEAD_CTX.At] at h; exact h ▸ hdBase.1)
    fun _ h => inter_ro_sep_of h
      (fun _ h => h ▸ inter_ro_bytes_same_len (by simp [haadL]; omega) hdBase.2.1)
      fun _ h => inter_ro_sep_of h
        (fun _ h => by rw [cell64_eq_bytes] at h; exact h ▸ hdBase.2.2)
        fun _ h => inter_ro_sep_of h (fun _ h => h ▸ hdHdr) (fun _ h => h.2)

private theorem m7b_seal_hdM8 {roMem m8 : Mem 64} {actx : SSL_AEAD_CTX} {iovV : CRYPTO_IOVEC}
    {adPtr iovPtr noncePtr actxPtr outRecPtr outCapPtr hdrPtr : BitVec 64}
    {segAd segIov segN nonceBs innerPacked outOld aadBs : List UInt8}
    {outCap : BitVec 64} {innerLen : Nat} {R : Mem 64 → Prop}
    (hIovL : segIov.length = 24) (hNL : segN.length = 12) (hnonceL : nonceBs.length = 12)
    (haadL : aadBs.length = 5) (hpackL : innerPacked.length = innerLen)
    (houtL : outOld.length = 5 + (innerLen + 16)) (h16385 : innerLen ≤ 16385)
    (hdAd : (segAd.At adPtr).inter roMem = ∅) (hdIov : (segIov.At iovPtr).inter roMem = ∅)
    (hdN : (segN.At noncePtr).inter roMem = ∅) (hdHdr : (aadBs.At hdrPtr).inter roMem = ∅)
    (hdBase : (actx.toBytes.At actxPtr).inter roMem = ∅ ∧
      (outOld.At outRecPtr).inter roMem = ∅ ∧
      ((Int.toBytes 8 outCap.toInt).At outCapPtr).inter roMem = ∅)
    (hm8 : (Eq (iovV.At iovPtr) ⋆ bytes noncePtr nonceBs ⋆
      bytes (outRecPtr + 5#64) innerPacked ⋆
      region (outRecPtr + 5#64 + BitVec.ofNat 64 innerLen) 16 ⋆
      Eq (actx.At actxPtr) ⋆ bytes outRecPtr aadBs ⋆ cell64 outCapPtr outCap ⋆
      bytes hdrPtr aadBs ⋆ withRoDisj R roMem ⋆ bytes adPtr segAd) m8) :
    m8.inter roMem = ∅ := by
  obtain ⟨tagBs, htagL, hm8T⟩ : ∃ tagBs : List UInt8, tagBs.length = 16 ∧
      (bytes (outRecPtr + 5#64 + BitVec.ofNat 64 innerLen) tagBs ⋆
        (bytes adPtr segAd ⋆ Eq (iovV.At iovPtr) ⋆ bytes noncePtr nonceBs ⋆
          bytes (outRecPtr + 5#64) innerPacked ⋆ Eq (actx.At actxPtr) ⋆
          bytes outRecPtr aadBs ⋆ cell64 outCapPtr outCap ⋆ bytes hdrPtr aadBs ⋆
          withRoDisj R roMem)) m8 := by
    rcases sep_iff.mp (by fperm hm8 :
        (region (outRecPtr + 5#64 + BitVec.ofNat 64 innerLen) 16 ⋆ _) m8)
      with ⟨_, m2, hu, hd, ⟨bs, hl, rfl⟩, h2⟩
    exact ⟨bs, hl, sep_iff.mpr ⟨bs.At _, m2, hu, hd, rfl, by fperm h2⟩⟩
  have hBodyC := bytes_append_eq (outRecPtr + 5#64) innerPacked tagBs
    (by rw [hpackL, htagL]; omega)
  rw [hpackL] at hBodyC
  have hFullOut := bytes_append_eq outRecPtr aadBs (innerPacked ++ tagBs)
    (by simp [haadL, hpackL, htagL]; omega)
  rw [haadL] at hFullOut
  have hm8R : (bytes adPtr segAd ⋆ (Eq (iovV.At iovPtr) ⋆ (bytes noncePtr nonceBs ⋆
      (Eq (actx.At actxPtr) ⋆ (bytes outRecPtr (aadBs ++ (innerPacked ++ tagBs)) ⋆
       (cell64 outCapPtr outCap ⋆ (bytes hdrPtr aadBs ⋆ withRoDisj R roMem))))))) m8 := by
    rw [← hFullOut, ← hBodyC]; fperm hm8T
  exact inter_ro_sep_of hm8R (fun _ h => h ▸ hdAd) fun _ h => inter_ro_sep_of h
    (fun _ h => by dsimp only [CRYPTO_IOVEC.At] at h; exact h ▸
      inter_ro_bytes_same_len (by rw [hIovL, CRYPTO_IOVEC.toBytes_length]) hdIov)
    fun _ h => inter_ro_sep_of h
      (fun _ h => h ▸ inter_ro_bytes_same_len (by rw [hNL, hnonceL]) hdN)
      fun _ h => inter_ro_sep_of h
        (fun _ h => by dsimp only [SSL_AEAD_CTX.At] at h; exact h ▸ hdBase.1)
        fun _ h => inter_ro_sep_of h
          (fun _ h => h ▸ inter_ro_bytes_same_len
            (by simp [houtL, haadL, hpackL, htagL]) hdBase.2.1)
          fun _ h => inter_ro_sep_of h
            (fun _ h => by rw [cell64_eq_bytes] at h; exact h ▸ hdBase.2.2)
            fun _ h => inter_ro_sep_of h (fun _ h => h ▸ hdHdr) (fun _ h => h.2)

private theorem m7b_seal_post_aead_pack {roMem m9 : Mem 64} {actx : SSL_AEAD_CTX}
    {iovV : CRYPTO_IOVEC} {adV : CRYPTO_IVEC}
    {actxPtr iovPtr adPtr outRecPtr noncePtr hdrPtr outCapPtr : BitVec 64}
    {ctTag nonceBs aadBs : List UInt8} {outCap : BitVec 64} {innerLen : Nat}
    {R : Mem 64 → Prop}
    (haadL : aadBs.length = 5) (hctTagL : ctTag.length = innerLen + 16)
    (hnonceL : nonceBs.length = 12) (h16385 : innerLen ≤ 16385)
    (hm9 : (Eq (ctTag.At (outRecPtr + 5#64)) ⋆ Eq (aadBs.At hdrPtr) ⋆
      (Eq (iovV.At iovPtr) ⋆ Eq (adV.At adPtr) ⋆ bytes noncePtr nonceBs ⋆
        Eq (actx.At actxPtr) ⋆ bytes outRecPtr aadBs ⋆ cell64 outCapPtr outCap ⋆
        withRoDisj R roMem)) m9) :
    (region noncePtr 12 ⋆ (Eq (actx.At actxPtr) ⋆ Eq ((aadBs ++ ctTag).At outRecPtr) ⋆
      cell64 outCapPtr outCap ⋆ region hdrPtr 5 ⋆ region iovPtr 24 ⋆ region adPtr 16 ⋆ R)) m9 := by
  have hOutEq := bytes_append_eq outRecPtr aadBs ctTag (by rw [haadL, hctTagL]; omega)
  rw [haadL] at hOutEq
  have h1 : ((region noncePtr 12 ⋆ Eq (actx.At actxPtr) ⋆ Eq ((aadBs ++ ctTag).At outRecPtr) ⋆
      cell64 outCapPtr outCap ⋆ region hdrPtr 5 ⋆ region iovPtr 24 ⋆ region adPtr 16) ⋆
      withRoDisj R roMem) m9 := by
    have h2 : (bytes outRecPtr (aadBs ++ ctTag) ⋆ Eq (aadBs.At hdrPtr) ⋆ Eq (iovV.At iovPtr) ⋆
        Eq (adV.At adPtr) ⋆ bytes noncePtr nonceBs ⋆ Eq (actx.At actxPtr) ⋆
        cell64 outCapPtr outCap ⋆ withRoDisj R roMem) m9 := by
      rw [← hOutEq]; dsimp only [bytes] at hm9 ⊢; fperm hm9
    framecalc using h2
  exact sep_drop_ro_perm h1 fun h => by fperm h

private theorem m7b_seal_pad_zero_pack {bodyPtr : BitVec 64} {ptBs tail1 : List UInt8}
    {ptLen : BitVec 64} {ctype : BitVec 8} {F : Mem 64 → Prop} {m : Mem 64}
    (hptL : ptBs.length = ptLen.toNat) (htail1L : tail1.length = 16)
    (hptLe : ptLen.toNat ≤ 16384)
    (hm : (bytes bodyPtr (ptBs ++ [UInt8.ofBitVec ctype] ++ tail1) ⋆ F) m) :
    (bytes bodyPtr (Tls13.tls13PackInnerPlaintext ptBs (UInt8.ofBitVec ctype) 0) ⋆
      region (bodyPtr + BitVec.ofNat 64 (ptLen.toNat + 1)) 16 ⋆ F) m := by
  have hsp := bytes_append_eq bodyPtr (ptBs ++ [UInt8.ofBitVec ctype]) tail1
    (by simp [hptL, htail1L]; omega)
  rw [show (ptBs ++ [UInt8.ofBitVec ctype]).length = ptLen.toNat + 1 by simp [hptL]] at hsp
  have hinnerEq : ptBs ++ [UInt8.ofBitVec ctype] =
      Tls13.tls13PackInnerPlaintext ptBs (UInt8.ofBitVec ctype) 0 := by
    simp [Tls13.tls13PackInnerPlaintext]
  rw [hinnerEq] at hsp
  have h1 : (bytes (bodyPtr + BitVec.ofNat 64 (ptLen.toNat + 1)) tail1 ⋆
      (bytes bodyPtr (Tls13.tls13PackInnerPlaintext ptBs (UInt8.ofBitVec ctype) 0) ⋆ F)) m := by
    rw [hinnerEq] at hm; rw [← hsp] at hm; fperm hm
  have h2 : (region (bodyPtr + BitVec.ofNat 64 (ptLen.toNat + 1)) 16 ⋆
      (bytes bodyPtr (Tls13.tls13PackInnerPlaintext ptBs (UInt8.ofBitVec ctype) 0) ⋆ F)) m :=
    sep_mono (fun _ (hx : _ = _) => ⟨tail1, htail1L, hx.symm⟩) h1
  fperm h2

private theorem m7b_seal_err_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {actxPtr ctypeAndPad ptPtr ptLen outRecPtr outCapPtr : BitVec 64}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (herr :
      let ctype : BitVec 8 := BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64)
      let padZeros : BitVec 64 := ctypeAndPad >>> 8
      ((actxPtr = 0#64 ∨ outRecPtr = 0#64 ∨ outCapPtr = 0#64 ∨ (ptPtr = 0#64 ∧ ptLen ≠ 0#64)) ∧
        Q (-80#64, ()) m) ∨
      (¬(actxPtr = 0#64 ∨ outRecPtr = 0#64 ∨ outCapPtr = 0#64 ∨ (ptPtr = 0#64 ∧ ptLen ≠ 0#64)) ∧
        ∃ (actx : SSL_AEAD_CTX) (outCap : BitVec 64) (R0 : Mem 64 → Prop),
          (Eq (actx.At actxPtr) ⋆ cell64 outCapPtr outCap ⋆ R0) m ∧
          (((actx.seq = 0xffffffffffffffff#64 ∨ ctype = 0#8 ∨ actx.ctx.aead = 0#64) ∧
            Q (-80#64, ()) m) ∨
           (¬(actx.seq = 0xffffffffffffffff#64 ∨ ctype = 0#8 ∨ actx.ctx.aead = 0#64) ∧
            (16384 < ptLen.toNat ∨ 16384 - ptLen.toNat < padZeros.toNat) ∧
            Q (-22#64, ()) m)))) :
    Func.wpRoInd ro Γ Ψ bssl_tls_seal_record_m7b_body
      (actxPtr, ctypeAndPad, ptPtr, ptLen, outRecPtr, outCapPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls_seal_record_m7b_body]
  let ctype : BitVec 8 := BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64)
  rcases herr with ⟨h0, hQ⟩ | ⟨h0, actx, outCap, R0, hm0, h1⟩
  · sym =>
      fsteps_nogrp
      all_goals ftactic =>
        first
        | (rw [neg_zext_80]; exact hQ)
        | (exfalso; rcases h0 with h | h | h | ⟨h1, h2⟩
           · exact ‹¬actxPtr = 0#64› h
           · exact ‹¬outRecPtr = 0#64› h
           · exact ‹¬outCapPtr = 0#64› h
           · have hpos : 0 < ptLen.toNat := by
               have : ptLen.toNat ≠ 0 := fun hz => h2 (BitVec.eq_of_toNat_eq hz); omega
             wnf at *; omega)
  · have hactxNe : actxPtr ≠ 0#64 := fun h => h0 (Or.inl h)
    have horNe : outRecPtr ≠ 0#64 := fun h => h0 (Or.inr (Or.inl h))
    have hocNe : outCapPtr ≠ 0#64 := fun h => h0 (Or.inr (Or.inr (Or.inl h)))
    have hptOk : ¬ (ptPtr = 0#64 ∧ 0 < ptLen.toNat) := fun ⟨hp, hpos⟩ =>
      h0 (Or.inr (Or.inr (Or.inr ⟨hp, fun hz => by rw [hz] at hpos; exact Nat.lt_irrefl 0 hpos⟩)))
    rcases h1 with ⟨hseqOr, hQ⟩ | ⟨hseqOk, hovf, hQ⟩
    · sym =>
        fsteps_nogrp
        all_goals ftactic =>
          first
          | (rw [neg_zext_80]; exact hQ)
          | (exfalso; wnf at *; omega)
          | (exfalso; rcases hseqOr with h | h | h
             · exact ‹¬actx.seq = 0xffffffffffffffff#64› h
             · exact ‹¬BitVec.setWidth 32 ctype = 0#32› ((m7b_seal_zext8_32_eq_zero ctype).mpr h)
             · exact ‹¬actx.ctx.aead = 0#64› h)
    · have hseqNe : actx.seq ≠ 0xffffffffffffffff#64 := fun h => hseqOk (Or.inl h)
      have hct32Ne : BitVec.setWidth 32 (BitVec.setWidth 8 (ctypeAndPad &&& 255#64)) ≠ 0#32 :=
        fun h => hseqOk (Or.inr (Or.inl ((m7b_seal_zext8_32_eq_zero ctype).mp h)))
      have haeadNe : actx.ctx.aead ≠ 0#64 := fun h => hseqOk (Or.inr (Or.inr h))
      sym =>
        fsteps_nogrp
        all_goals ftactic =>
          first
          | (rw [neg_zext_22]; exact hQ)
          | (exfalso
             have h3' : 16384 < ptLen.toNat ∨
                 16384 - ptLen.toNat < (ctypeAndPad >>> 8).toNat := hovf
             simp only [bv64_sext_8_mod64, m7b_seal_max_inner_m1] at *
             have hle16 : ptLen.toNat ≤ 16384 := by omega
             simp only [m7b_seal_max_inner_m1_sub ptLen hle16] at *
             rcases h3' with h | h <;> omega)
          | (exfalso; wnf at hc; omega)

private theorem m7b_seal_err_cap_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {actxPtr ctypeAndPad ptPtr ptLen outRecPtr outCapPtr : BitVec 64}
    {actx : SSL_AEAD_CTX} {outCap : BitVec 64} {R0 : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hm0 : (Eq (actx.At actxPtr) ⋆ cell64 outCapPtr outCap ⋆ R0) m)
    (hactxNe : actxPtr ≠ 0#64) (horNe : outRecPtr ≠ 0#64) (hocNe : outCapPtr ≠ 0#64)
    (hptOk : ¬ (ptPtr = 0#64 ∧ ptLen ≠ 0#64))
    (hseqNe : actx.seq ≠ 0xffffffffffffffff#64)
    (hctNe : BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64) ≠ 0#8)
    (haeadNe : actx.ctx.aead ≠ 0#64)
    (hptLe : ptLen.toNat ≤ 16384) (hpadLe : (ctypeAndPad >>> 8).toNat ≤ 16384 - ptLen.toNat)
    (hltCap : outCap.toNat < 5 + (ptLen.toNat + 1 + (ctypeAndPad >>> 8).toNat) + 16)
    (hQ : Q (-80#64, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_tls_seal_record_m7b_body
      (actxPtr, ctypeAndPad, ptPtr, ptLen, outRecPtr, outCapPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls_seal_record_m7b_body]
  let ctype : BitVec 8 := BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64)
  have hct32Ne : BitVec.setWidth 32 (BitVec.setWidth 8 (ctypeAndPad &&& 255#64)) ≠ 0#32 :=
    fun h => hctNe ((m7b_seal_zext8_32_eq_zero ctype).mp h)
  have hNotOvf1 : ¬ ((2 ^ 64 - BitVec.toNat (1 : BitVec 64) +
      BitVec.toNat (16385 : BitVec 64)) % 2 ^ 64 < ptLen.toNat) := by
    rw [m7b_seal_max_inner_m1]; omega
  have hNotOvf2 : ¬ ((2 ^ 64 - ptLen.toNat + (2 ^ 64 - BitVec.toNat (1 : BitVec 64) +
      BitVec.toNat (16385 : BitVec 64))) % 2 ^ 64 <
      (ctypeAndPad >>> ((BitVec.signExtend 64 (8 : BitVec 32)).toNat % 64)).toNat) := by
    rw [m7b_seal_max_inner_m1_sub ptLen hptLe, bv64_sext_8_mod64]; omega
  have hLtCapBv : outCap.toNat < (5#64 + (ptLen + 1#64 +
      (ctypeAndPad >>> ((BitVec.signExtend 64 (8 : BitVec 32)).toNat % 64)) + 16#64)).toNat := by
    rw [bv64_sext_8_mod64]
    have htotN : (5#64 + (ptLen + 1#64 + (ctypeAndPad >>> 8) + 16#64)).toNat =
        5 + (ptLen.toNat + 1 + (ctypeAndPad >>> 8).toNat) + 16 := by wnf; omega
    rw [htotN]; omega
  sym =>
    fstep; fstep; fstep; fstep
    ftactic =>
      refine FC.Head.wpRoInd_join_group (ts := []) (fun () _ => False)
        (by rintro _ ⟨⟩ _ hf; exact False.elim hf) (fun J0 _ => ?_)
      sym =>
        fstep; fstep; fstep; fstep; fstep; fstep
        ftactic =>
          refine FC.Head.wpRoInd_join_group (ts := []) (fun () ml => m = ml) ?_
            (fun J0b hJ0b => by
              sym => fsteps_nogrp; all_goals ftactic =>
                first | exact rfl | (exfalso; exact hptOk ⟨by assumption, fun hz => by
                  rw [hz] at hc; exact absurd hc (by decide)⟩))
          rintro _ ⟨⟩ ml rfl
          sym => fsteps_nogrp

private theorem m7b_seal_pre_aead_pack {ro : RoState} {actx : SSL_AEAD_CTX}
    {iovV : CRYPTO_IOVEC} {adV : CRYPTO_IVEC} {c : Tls13Cipher} {keys : Tls13TrafficKeys}
    {seq : UInt64} {adPtr iovPtr noncePtr actxPtr outRecPtr outCapPtr hdrPtr : BitVec 64}
    {ptLen padZeros : BitVec 64} {nonceBs innerPacked aadBs : List UInt8}
    {outCap : BitVec 64} {Rro : Mem 64 → Prop} {m : Mem 64}
    (hInv : SslAeadCtxInv ro actx c keys seq)
    (h16385 : ptLen.toNat + 1 + padZeros.toNat ≤ 16385)
    (hm8' : (Eq (adV.At adPtr) ⋆ Eq (iovV.At iovPtr) ⋆ bytes noncePtr nonceBs ⋆
      bytes (outRecPtr + 5#64) innerPacked ⋆
      region (outRecPtr + 5#64 + BitVec.ofNat 64 (ptLen.toNat + 1 + padZeros.toNat)) 16 ⋆
      Eq (actx.At actxPtr) ⋆ bytes outRecPtr aadBs ⋆ cell64 outCapPtr outCap ⋆
      bytes hdrPtr aadBs ⋆ Rro) m) :
    let Rseal := Eq (iovV.At iovPtr) ⋆ Eq (adV.At adPtr) ⋆ bytes noncePtr nonceBs ⋆
      Eq (actx.At actxPtr) ⋆ bytes outRecPtr aadBs ⋆ cell64 outCapPtr outCap ⋆ Rro
    (Eq (innerPacked.At (outRecPtr + 5#64)) ⋆
      region (outRecPtr + 5#64 + (ptLen + 1#64 + padZeros)) 16 ⋆
      Eq (aadBs.At hdrPtr) ⋆ Rseal) m ∧
    FramePred Rseal (IovecMem iovPtr iovV.out iovV.in iovV.len) ∧
    FramePred Rseal (IvecMem adPtr adV.in adV.len) ∧
    AeadFrameBytesReadable ro m Rseal (actxPtr + 24#64) keys.key ∧
    AeadFrameBytesReadable ro m Rseal noncePtr nonceBs := by
  intro Rseal
  have hInBvEq : ptLen + 1#64 + padZeros =
      BitVec.ofNat 64 (ptLen.toNat + 1 + padZeros.toNat) :=
    BitVec.eq_of_toNat_eq (by wnf; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hInBvEq]; dsimp only [Rseal, bytes] at hm8' ⊢; framecalc
  · exact fun mr hmr => ⟨Eq (adV.At adPtr) ⋆ bytes noncePtr nonceBs ⋆ Eq (actx.At actxPtr) ⋆
      bytes outRecPtr aadBs ⋆ cell64 outCapPtr outCap ⋆ Rro,
      by rw [← m7b_iovec_mem (iov := iovV)]; dsimp only [Rseal] at hmr; fperm hmr⟩
  · exact fun mr hmr => ⟨Eq (iovV.At iovPtr) ⋆ bytes noncePtr nonceBs ⋆ Eq (actx.At actxPtr) ⋆
      bytes outRecPtr aadBs ⋆ cell64 outCapPtr outCap ⋆ Rro,
      by rw [← m7b_ivec_mem (ad := adV)]; dsimp only [Rseal] at hmr; fperm hmr⟩
  · exact Or.inl fun mr hmr => m7b_actx_key_readable hInv
      (F := Eq (iovV.At iovPtr) ⋆ Eq (adV.At adPtr) ⋆ bytes noncePtr nonceBs ⋆
        bytes outRecPtr aadBs ⋆ cell64 outCapPtr outCap ⋆ Rro)
      (by dsimp only [Rseal] at hmr; fperm hmr)
  · exact Or.inl fun mr hmr => ⟨Eq (iovV.At iovPtr) ⋆ Eq (adV.At adPtr) ⋆ Eq (actx.At actxPtr) ⋆
      bytes outRecPtr aadBs ⋆ cell64 outCapPtr outCap ⋆ Rro,
      by dsimp only [Rseal, bytes] at hmr ⊢; fperm hmr⟩

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
private theorem m7b_seal_valid_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hAlias : Γ.Has "rec_buffers_alias" recBuffersAliasSpec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hStoreU16 : Γ.Has "bssl_store_u16_be" bsslStoreU16BeSpec)
    (hNonce : Γ.Has "rec_build_nonce" (recBuildNonceSpec ro))
    (hAead : EvpAeadDispatch ro Ψ)
    {actxPtr ctypeAndPad ptPtr ptLen outRecPtr outCapPtr : BitVec 64}
    {actx : SSL_AEAD_CTX} {outCap : BitVec 64} {R0 : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hm0 : (Eq (actx.At actxPtr) ⋆ cell64 outCapPtr outCap ⋆ R0) m)
    (hactxNe : actxPtr ≠ 0#64) (horNe : outRecPtr ≠ 0#64) (hocNe : outCapPtr ≠ 0#64)
    (hptOk : ¬ (ptPtr = 0#64 ∧ ptLen ≠ 0#64))
    (hseqNe : actx.seq ≠ 0xffffffffffffffff#64)
    (hctNe : BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64) ≠ 0#8)
    (haeadNe : actx.ctx.aead ≠ 0#64)
    (hptLe : ptLen.toNat ≤ 16384) (hpadLe : (ctypeAndPad >>> 8).toNat ≤ 16384 - ptLen.toNat)
    (hcapGe : 5 + (ptLen.toNat + 1 + (ctypeAndPad >>> 8).toNat) + 16 ≤ outCap.toNat)
    (hpost :
      let ctype : BitVec 8 := BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64)
      let padZeros : BitVec 64 := ctypeAndPad >>> 8
      let totalLen := 5 + (ptLen.toNat + 1 + padZeros.toNat) + 16
      if recBuffersAlias ptPtr ptLen outRecPtr (BitVec.ofNat 64 totalLen) then Q (-80#64, ()) m
      else
        ∃ (c : Tls13Cipher) (keys : Tls13TrafficKeys) (ptBs : List UInt8) (R : Mem 64 → Prop),
          SslAeadCtxInv ro actx c keys (UInt64.ofBitVec actx.seq) ∧
          m.inter ro.mem = ∅ ∧ EvpAeadVtableRo ro actx.ctx.aead ∧
          ptBs.length = ptLen.toNat ∧
          (Eq (actx.At actxPtr) ⋆ region outRecPtr totalLen ⋆ cell64 outCapPtr outCap ⋆ R) m ∧
          FrameBytesReadable ro m R ptPtr ptBs ∧
          match tlsRecordSealBssl c keys (UInt64.ofBitVec actx.seq) ptBs
              (UInt8.ofBitVec ctype) padZeros.toNat with
          | .error _ => False
          | .ok sealedRec =>
            ∀ m',
              (Eq ((actx.set_seq (actx.seq + 1#64)).At actxPtr) ⋆ Eq (sealedRec.At outRecPtr) ⋆
                cell64 outCapPtr (BitVec.ofNat 64 totalLen) ⋆ R) m' →
              Q (1#64, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls_seal_record_m7b_body
      (actxPtr, ctypeAndPad, ptPtr, ptLen, outRecPtr, outCapPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls_seal_record_m7b_body]
  let ctype : BitVec 8 := BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64)
  let padZeros : BitVec 64 := ctypeAndPad >>> 8
  have hct32Ne : BitVec.setWidth 32 (BitVec.setWidth 8 (ctypeAndPad &&& 255#64)) ≠ 0#32 :=
    fun h => hctNe ((m7b_seal_zext8_32_eq_zero ctype).mp h)
  let innerLen := ptLen.toNat + 1 + padZeros.toNat
  let cipherLen := innerLen + 16; let totalLen := 5 + cipherLen
  have h16385 : innerLen ≤ 16385 := by dsimp only [innerLen, padZeros]; omega
  have hCipherBv : ptLen + 1#64 + padZeros + 16#64 = BitVec.ofNat 64 cipherLen :=
    BitVec.eq_of_toNat_eq (by wnf; omega)
  have hTotalBv : 5#64 + (ptLen + 1#64 + padZeros + 16#64) = BitVec.ofNat 64 totalLen :=
    BitVec.eq_of_toNat_eq (by wnf; omega)
  have htotA : 5 + (ptLen.toNat + 1 + (ctypeAndPad >>> 8).toNat) + 16 = totalLen := by
    dsimp only [totalLen, cipherLen, innerLen, padZeros]; omega
  have hNotOvf1 : ¬ ((2 ^ 64 - BitVec.toNat (1 : BitVec 64) +
      BitVec.toNat (16385 : BitVec 64)) % 2 ^ 64 < ptLen.toNat) := by
    rw [m7b_seal_max_inner_m1]; omega
  have hNotOvf2 : ¬ ((2 ^ 64 - ptLen.toNat + (2 ^ 64 - BitVec.toNat (1 : BitVec 64) +
      BitVec.toNat (16385 : BitVec 64))) % 2 ^ 64 <
      (ctypeAndPad >>> ((BitVec.signExtend 64 (8 : BitVec 32)).toNat % 64)).toNat) := by
    rw [m7b_seal_max_inner_m1_sub ptLen hptLe, bv64_sext_8_mod64]; exact Nat.not_lt.mpr hpadLe
  have hNotCap : ¬ (outCap.toNat < (5#64 + (ptLen + 1#64 +
      (ctypeAndPad >>> ((BitVec.signExtend 64 (8 : BitVec 32)).toNat % 64)) + 16#64)).toNat) := by
    rw [bv64_sext_8_mod64]
    have htotN : (5#64 + (ptLen + 1#64 + (ctypeAndPad >>> 8) + 16#64)).toNat =
        5 + (ptLen.toNat + 1 + (ctypeAndPad >>> 8).toNat) + 16 := by wnf; omega
    rw [htotN]; omega
  sym =>
    fstep; fstep; fstep; fstep
    ftactic =>
      refine FC.Head.wpRoInd_join_group (ts := []) (fun () _ => False)
        (by rintro _ ⟨⟩ _ hf; exact False.elim hf) (fun J0 _ => ?_)
      sym =>
        fstep; fstep; fstep; fstep; fstep; fstep
        ftactic =>
          refine FC.Head.wpRoInd_join_group (ts := []) (fun () ml => m = ml) ?_
            (fun J0b hJ0b => by
              sym => fsteps_nogrp; all_goals ftactic =>
                first | exact rfl | (exfalso; exact hptOk ⟨by assumption, fun hz => by
                  rw [hz] at hc; exact absurd hc (by decide)⟩))
          rintro _ ⟨⟩ ml rfl
          sym =>
            fsteps_nogrp; fcall! hAlias; fstep; fstep
            · fsteps_nogrp; ftactic =>
                have hAlT : recBuffersAlias ptPtr ptLen outRecPtr
                    (BitVec.ofNat 64 (5 + (ptLen.toNat + 1 + (ctypeAndPad >>> 8).toNat) + 16)) =
                    true := by
                  rw [htotA, ← hTotalBv]; simp only [bv64_sext_8_mod64] at hc
                  cases ha : recBuffersAlias ptPtr ptLen outRecPtr
                      (5#64 + (ptLen + 1#64 + padZeros + 16#64)) <;>
                    first | rfl | (dsimp only [padZeros] at ha; simp [ha] at hc)
                dsimp only at hpost; rw [ite_eq_left hAlT] at hpost
                rw [neg_zext_80]; exact hpost
            · ftactic =>
                have hAlF : recBuffersAlias ptPtr ptLen outRecPtr
                    (BitVec.ofNat 64 (5 + (ptLen.toNat + 1 + (ctypeAndPad >>> 8).toNat) + 16)) =
                    false := by
                  rw [htotA, ← hTotalBv]; simp only [bv64_sext_8_mod64] at hc
                  cases ha : recBuffersAlias ptPtr ptLen outRecPtr
                      (5#64 + (ptLen + 1#64 + padZeros + 16#64)) <;>
                    first | rfl | (dsimp only [padZeros] at ha; simp [ha] at hc)
                dsimp only at hpost; rw [ite_eq_right (by rw [hAlF]; decide)] at hpost
                rcases hpost with ⟨c, keys, ptBs, R, hInv, hdisj, _, hptL, hmReg, hRdPt,
                  hSealSpec⟩
                rw [m7b_seal_hSealOk c keys actx ptBs ctypeAndPad ptLen hseqNe hctNe hptL
                  hptLe hpadLe] at hSealSpec
                obtain ⟨pAead, aeadV, R_ro, hpAddr, _, hroV, hSealvInplace⟩ :=
                  evpAeadDispatch_lookup_inplace_sealv hAead c
                have hroAead : (Eq (aeadV.At actx.ctx.aead) ⋆ R_ro) ro.mem :=
                  Option.some.inj (hInv.2.2.1.symm.trans hpAddr) ▸ hroV
                have hFixedEq : c0ArrToByteList actx.fixed_nonce = keys.iv :=
                  hInv.2.2.2.2.2.2.2.2.2.2.2.2.2
                obtain ⟨outOld, houtL, hmFull⟩ := m7b_seal_unpack_out hmReg
                let Rro : Mem 64 → Prop := withRoDisj R ro.mem
                have hmFullR := sep_carry_ro_disj_w hdisj hmFull
                have hdBase := m7b_seal_hdBase hdisj hmFull; clear hm0 hmReg hmFull
                refine FC.Head.head_wpRoInd_stackalloc hmFullR
                  ⟨by decide, ⟨16, rfl⟩, by decide⟩ ?_
                intro hdrPtr segHdr _ hHdrL hdHdr m1 hm1 doneHdr hdoneHdr
                obtain ⟨b0, b1, b2, b3, b4, rfl⟩ := m7b_seal_list_len5_eq hHdrL
                let aadBs := Tls13.tls13RecordAad cipherLen
                have haadL : aadBs.length = 5 := Tls13.tls13RecordAad_length cipherLen
                have hCl16 : (BitVec.setWidth 16 (ptLen + (1 : BitVec 64) +
                    (ctypeAndPad >>> 8) + (16 : BitVec 64))).toNat = cipherLen := by
                  change (BitVec.setWidth 16 (ptLen + 1#64 + padZeros + 16#64)).toNat = cipherLen
                  rw [hCipherBv]; wnf; omega
                have h5le : 5 ≤ outOld.length := by omega
                sym =>
                  fsteps_nogrp; fcall! hStoreU16
                  ftactic =>
                    have ⟨hhdr3, hdrop5⟩ := m7b_seal_hdr5_stores_eq b0 b1 b2 b3 b4
                    have hEnc : encodeU16BE (BitVec.setWidth 16
                        (ptLen + (1 : BitVec 64) + ctypeAndPad >>>
                          ((BitVec.signExtend 64 (8 : BitVec 32)).toNat % 64) +
                          (16 : BitVec 64))).toNat = CbsCbb.encodeU16BE cipherLen := by
                      rw [bv64_sext_8_mod64, hCl16, ← m7b_seal_encodeU16BE_eq]
                    fold_pk at hm; fold_pk at hm; fold_pk at hm; fold_pk at hm; fold_pk at hm
                    rw [m7b_seal_sext3_toNat, hEnc, hhdr3, hdrop5, bytes_nil_eq_emp] at hm
                    have hcomb := bytes_append_eq hdrPtr [23, 3, 3]
                      (CbsCbb.encodeU16BE cipherLen) (by simp [CbsCbb.encodeU16BE])
                    have hmHdr := repack_mem (Eq (actx.At actxPtr) ⋆ bytes outRecPtr outOld ⋆
                        cell64 outCapPtr outCap ⋆ Rro ⋆ bytes hdrPtr aadBs) hm
                      fun hm => by
                        dsimp only [aadBs, Tls13.tls13RecordAad, Rro]; rw [← hcomb]; framecalc
                    clear hm hhdr3 hdrop5 hEnc hcomb
                  fsteps_nogrp; ftactic =>
                    have ⟨hmHdrReg, hRdHdr, hPostHdr⟩ := m7b_seal_hdr_copy_pack (ro := ro)
                      haadL h5le (by omega) hmHdr
                    refine aead_wpRoInd_call_m hMemcpy (Or.inr (Or.inr ⟨aadBs, _, haadL,
                      (by dsimp only [Arg.val]; rw [show (5 : BitVec 64).toNat = 5 from rfl]
                          exact hmHdrReg),
                      (by dsimp only [Arg.val]
                          rw [show hdrPtr + BitVec.signExtend 64 (0 : BitVec 32) = hdrPtr
                            from by simp]
                          exact hRdHdr),
                      fun m1b hm1b => ?_⟩))
                    have hmPostHdr := hPostHdr m1b hm1b
                    have hdM1b := m7b_seal_hdM1b haadL h5le (by omega)
                      (inter_ro_bytes_same_len (by simp [haadL]) hdHdr) hdBase hmPostHdr
                    clear hm1b hmHdr hmHdrReg hRdHdr hPostHdr hmFullR hm1
                    let bodyPtr : BitVec 64 := outRecPtr + BitVec.signExtend 64 (5 : BitVec 32)
                    have hBodyEq : bodyPtr = outRecPtr + 5#64 := by
                      dsimp only [bodyPtr]; rw [bv64_sext_5]
                    rw [← hBodyEq] at hmPostHdr
                    let bodyOld : List UInt8 := outOld.drop 5
                    have hbodyL : bodyOld.length = ptLen.toNat + 1 + padZeros.toNat + 16 := by
                      dsimp only [bodyOld]; rw [List.length_drop, houtL]; dsimp only [totalLen,
                        cipherLen, innerLen, padZeros]; omega
                    let innerPacked := Tls13.tls13PackInnerPlaintext ptBs
                      (UInt8.ofBitVec ctype) padZeros.toNat
                    have hpackL : innerPacked.length = innerLen := by
                      dsimp only [innerPacked, innerLen]
                      rw [Tls13.tls13PackInnerPlaintext_length, hptL]
                    refine FC.Head.head_wpRoInd_let_of (fun _ h => h) ?_
                    refine FC.Head.head_wpRoInd_let_of (fun _ h => h) ?_
                    dsimp only [vals, Arg.val, lift1, lift2, i32, i64]
                    refine FC.Head.wpRoInd_join_group (ts := []) (fun () m4 =>
                        (bytes bodyPtr (ptBs ++ bodyOld.drop ptLen.toNat) ⋆
                          Eq (actx.At actxPtr) ⋆ bytes outRecPtr aadBs ⋆
                          cell64 outCapPtr outCap ⋆ bytes hdrPtr aadBs ⋆ Rro) m4) ?_ ?_
                    · rintro _ ⟨⟩ m4 hm4
                      have htailPos : 1 ≤ (bodyOld.drop ptLen.toNat).length := by
                        rw [List.length_drop, hbodyL]; omega
                      have hstCt := bytes_store_u8 (p := bodyPtr) (addr := bodyPtr + ptLen)
                        (k := ptLen.toNat) ctype
                        (by rw [List.length_append, hptL]; omega)
                        (by rw [List.length_append, hptL, List.length_drop, hbodyL]; omega)
                        (by simp [BitVec.ofNat_toNat])
                        (by fperm hm4 :
                          (bytes bodyPtr (ptBs ++ bodyOld.drop ptLen.toNat) ⋆
                           (Eq (actx.At actxPtr) ⋆ bytes outRecPtr aadBs ⋆
                            cell64 outCapPtr outCap ⋆ bytes hdrPtr aadBs ⋆ Rro)) m4)
                      have hm4' : (bytes bodyPtr (ptBs ++ [UInt8.ofBitVec ctype] ++
                          (bodyOld.drop ptLen.toNat).drop 1) ⋆ Eq (actx.At actxPtr) ⋆
                          bytes outRecPtr aadBs ⋆ cell64 outCapPtr outCap ⋆
                          bytes hdrPtr aadBs ⋆ Rro)
                          (storeMem m4 i8 (bodyPtr + ptLen) ctype) := by
                        have h2 := hstCt.2
                        rw [m7b_seal_body_ct_eq hptL htailPos] at h2; fperm h2
                      refine FC.Head.head_wpRoInd_let_of (fun _ h => h) ?_
                      dsimp only [vals, Arg.val, lift2, i64]
                      refine FC.Head.head_wpRoInd_store_of _ _ _ _ _ _ _ _ _ _ hstCt.1 ?_
                      clear hm4 hstCt
                      refine FC.Head.wpRoInd_join_group (ts := []) (fun () m5 =>
                          (bytes bodyPtr innerPacked ⋆
                            region (bodyPtr + BitVec.ofNat 64 innerLen) 16 ⋆
                            Eq (actx.At actxPtr) ⋆ bytes outRecPtr aadBs ⋆
                            cell64 outCapPtr outCap ⋆ bytes hdrPtr aadBs ⋆ Rro) m5) ?_ ?_
                      · rintro _ ⟨⟩ m5 hm5
                        refine FC.Head.head_wpRoInd_stackalloc hm5
                          ⟨by decide, ⟨16, rfl⟩, by decide⟩ ?_
                        intro noncePtr segN _ hNL hdN m6 hm6 doneN hdoneN
                        let nonceBs := Tls13.tls13RecordNonce keys.iv (UInt64.ofBitVec actx.seq)
                        have hnonceL : nonceBs.length = 12 :=
                          Tls13.tls13RecordNonce_length _ _ hInv.2.1
                        sym =>
                          fsteps_nogrp; ftactic =>
                            let R_n : Mem 64 → Prop :=
                              bytes bodyPtr innerPacked ⋆
                              region (bodyPtr + BitVec.ofNat 64 innerLen) 16 ⋆
                              Eq (actx.At actxPtr) ⋆ bytes outRecPtr aadBs ⋆
                              cell64 outCapPtr outCap ⋆ bytes hdrPtr aadBs ⋆ Rro
                            have hRdFixed : ∀ m0, FrameBytesReadable ro m0 R_n (actxPtr + 592#64)
                                keys.iv := fun _ =>
                              Or.inl fun mr hmr => m7b_fixed_nonce_readable hFixedEq
                                (F := bytes bodyPtr innerPacked ⋆
                                  region (bodyPtr + BitVec.ofNat 64 innerLen) 16 ⋆
                                  bytes outRecPtr aadBs ⋆ cell64 outCapPtr outCap ⋆
                                  bytes hdrPtr aadBs ⋆ Rro)
                                (by dsimp only [R_n] at hmr; fperm hmr)
                            refine aead_wpRoInd_call_m hNonce ⟨keys.iv, R_n, hInv.2.1,
                              Or.inr ⟨by dsimp only [Arg.val, R_n]
                                         rw [show noncePtr + BitVec.signExtend 64 (0 : BitVec 32)
                                           = noncePtr from by simp]
                                         framecalc,
                                      by dsimp only [Arg.val]
                                         rw [show actxPtr + 592 +
                                           BitVec.signExtend 64 (0 : BitVec 32) =
                                           actxPtr + 592#64 from by simp]
                                         exact hRdFixed _⟩,
                              fun m6' hm6' => ?_⟩
                            dsimp only [Arg.val, R_n] at hm6'
                            rw [show noncePtr + BitVec.signExtend 64 (0 : BitVec 32) = noncePtr
                              from by simp] at hm6'
                            have hm6Clean : (bytes noncePtr nonceBs ⋆
                                bytes bodyPtr innerPacked ⋆
                                region (bodyPtr + BitVec.ofNat 64 innerLen) 16 ⋆
                                Eq (actx.At actxPtr) ⋆ bytes outRecPtr aadBs ⋆
                                cell64 outCapPtr outCap ⋆ bytes hdrPtr aadBs ⋆ Rro) m6' := by
                              dsimp only [bytes] at hm6' ⊢; fperm hm6'
                            clear hm6 hm6'
                            refine FC.Head.head_wpRoInd_stackalloc hm6Clean
                              ⟨by decide, ⟨2, rfl⟩, by decide⟩ ?_
                            intro iovPtr segIov _ hIovL hdIov m7 hm7 doneIov hdoneIov
                            have hm7Rec : (Eq ((CRYPTO_IOVEC.fromBytes segIov).At iovPtr) ⋆
                                bytes noncePtr nonceBs ⋆ bytes bodyPtr innerPacked ⋆
                                region (bodyPtr + BitVec.ofNat 64 innerLen) 16 ⋆
                                Eq (actx.At actxPtr) ⋆ bytes outRecPtr aadBs ⋆
                                cell64 outCapPtr outCap ⋆ bytes hdrPtr aadBs ⋆ Rro) m7 := by
                              dsimp only [CRYPTO_IOVEC.At]
                              rw [CRYPTO_IOVEC.toBytes_fromBytes segIov hIovL]; framecalc
                            clear hm7
                            sym =>
                              fstep; fstep; fstep; fstep; fstep
                              fstep; fstep; fstep; fstep; fstep
                              ftactic =>
                                let iovV : CRYPTO_IOVEC :=
                                  ⟨bodyPtr, bodyPtr, ptLen + 1#64 + padZeros⟩
                                refine FC.Head.head_wpRoInd_stackalloc
                                  (H := Eq (iovV.At iovPtr) ⋆ bytes noncePtr nonceBs ⋆
                                    bytes bodyPtr innerPacked ⋆
                                    region (bodyPtr + BitVec.ofNat 64 innerLen) 16 ⋆
                                    Eq (actx.At actxPtr) ⋆ bytes outRecPtr aadBs ⋆
                                    cell64 outCapPtr outCap ⋆ bytes hdrPtr aadBs ⋆ Rro)
                                  ?_ ⟨by decide, ⟨2, rfl⟩, by decide⟩ ?_
                                · simp only [bv64_sext_8_mod64] at *; framecalc
                                intro adPtr segAd _ hAdL hdAd m8 hm8 doneAd hdoneAd
                                have hm8Rec : (Eq ((CRYPTO_IVEC.fromBytes segAd).At adPtr) ⋆
                                    Eq (iovV.At iovPtr) ⋆ bytes noncePtr nonceBs ⋆
                                    bytes bodyPtr innerPacked ⋆
                                    region (bodyPtr + BitVec.ofNat 64 innerLen) 16 ⋆
                                    Eq (actx.At actxPtr) ⋆ bytes outRecPtr aadBs ⋆
                                    cell64 outCapPtr outCap ⋆ bytes hdrPtr aadBs ⋆ Rro) m8 := by
                                  dsimp only [CRYPTO_IVEC.At]
                                  rw [CRYPTO_IVEC.toBytes_fromBytes segAd hAdL]; framecalc
                                have hdM8 := m7b_seal_hdM8 hIovL hNL hnonceL haadL hpackL
                                  (by rw [houtL, htotA]) h16385 hdAd hdIov hdN
                                  (inter_ro_bytes_same_len (by simp [haadL]) hdHdr) hdBase
                                  (by rw [hBodyEq] at hm8; exact hm8)
                                clear hm8 hmPostHdr hm4' hm5 hm6Clean hm7Rec
                                sym =>
                                  fsteps_nogrp; ftactic =>
                                    rename_i m8' hm8' _
                                    let adV : CRYPTO_IVEC := { «in» := hdrPtr, len := 5#64 }
                                    have hinBvLen : (ptLen + 1#64 + padZeros).toNat = innerLen :=
                                      by dsimp only [innerLen, padZeros]; wnf; omega
                                    have hm8Ad : (Eq (adV.At adPtr) ⋆ Eq (iovV.At iovPtr) ⋆
                                        bytes noncePtr nonceBs ⋆
                                        bytes (outRecPtr + 5#64) innerPacked ⋆
                                        region (outRecPtr + 5#64 + BitVec.ofNat 64 (ptLen.toNat +
                                          1 + padZeros.toNat)) 16 ⋆
                                        Eq (actx.At actxPtr) ⋆ bytes outRecPtr aadBs ⋆
                                        cell64 outCapPtr outCap ⋆
                                        bytes hdrPtr aadBs ⋆ Rro) m8' := by
                                      rw [hBodyEq] at hm8'
                                      dsimp only [adV, innerLen] at hm8' ⊢
                                      simp only [BitVec.add_zero] at hm8' ⊢; framecalc
                                    have ⟨hm8Seal, hIovRd, hAdRd, hKeyRd, hNRd⟩ :=
                                      m7b_seal_pre_aead_pack hInv h16385 hm8Ad
                                    refine FC.Head.head_wpRoInd_callInd rfl
                                      (vs := (actxPtr + 24#64, iovPtr, 1#64, noncePtr, adPtr,
                                        1#64, ()))
                                      (by simp [vals, Arg.val, BitVec.add_zero]) ?_
                                    refine hSealvInplace (actxPtr + 24#64) iovPtr noncePtr adPtr
                                      (outRecPtr + 5#64) (ptLen + 1#64 + padZeros) hdrPtr 5#64
                                      keys.key nonceBs aadBs innerPacked _ _ _ _
                                      hInv.1 hnonceL haadL (by rw [hpackL, hinBvLen])
                                      (by rw [haadL]; decide) (by rw [hpackL]; omega)
                                      hm8Seal (by dsimp only [iovV] at hIovRd
                                                  rw [hBodyEq] at hIovRd; exact hIovRd)
                                      hAdRd hKeyRd hNRd fun m9 hm9 => ?_
                                    let ctTag := Tls13.tls13AeadSeal c keys.key nonceBs aadBs
                                      innerPacked
                                    have hctTagL : ctTag.length = innerLen + 16 := by
                                      dsimp only [ctTag]; rw [Tls13.tls13AeadSeal_length, hpackL]
                                    have hm9Post := m7b_seal_post_aead_pack haadL hctTagL
                                      hnonceL h16385 hm9
                                    clear hm9 hm8Seal hm8Ad hm8Rec
                                    refine FC.Head.head_wpRoInd_let_of (fun _ h => h) ?_
                                    refine FC.Head.head_wpRoInd_let_of (fun _ h => h) ?_
                                    dsimp only [vals, Arg.val, lift1, lift2, i32, i64]
                                    refine FC.Head.head_wpRoInd_call
                                      (vs := (noncePtr, 12#64, ()))
                                      (by simp [vals, Arg.val, BitVec.add_zero])
                                      (hMemzero (noncePtr, 12#64, ()) _ _ _
                                        ⟨_, by rw [show (12#64 : BitVec 64).toNat = 12 from rfl]
                                               exact hm9Post,
                                         fun m10 hm10 => ?_⟩)
                                    rw [show (12#64 : BitVec 64).toNat = 12 from rfl] at hm10
                                    have hm10' : (Eq (actx.At actxPtr) ⋆
                                        Eq ((aadBs ++ ctTag).At outRecPtr) ⋆
                                        cell64 outCapPtr outCap ⋆ R ⋆ region hdrPtr 5 ⋆
                                        region noncePtr 12 ⋆ region iovPtr 24 ⋆
                                        region adPtr 16) m10 := by framecalc using hm10
                                    clear hm10 hm9Post
                                    sym =>
                                      fsteps_nogrp; ftactic =>
                                        have hOutOk : aadBs ++ ctTag =
                                            Tls13.tls13RecordSeal c keys
                                              (UInt64.ofBitVec actx.seq) ptBs
                                              (UInt8.ofBitVec ctype) padZeros.toNat := by
                                          dsimp only [Tls13.tls13RecordSeal, ctTag, nonceBs]
                                          exact congrArg (fun a => a ++
                                            Tls13.tls13AeadSeal c keys.key
                                              (Tls13.tls13RecordNonce keys.iv
                                                (UInt64.ofBitVec actx.seq))
                                              a innerPacked)
                                            (by dsimp only [aadBs, cipherLen]; rw [hpackL])
                                        refine m7b_unwind4_apply (P :=
                                          Eq ((actx.set_seq (actx.seq + 1#64)).At actxPtr) ⋆
                                          Eq ((aadBs ++ ctTag).At outRecPtr) ⋆
                                          cell64 outCapPtr (BitVec.ofNat 64 totalLen) ⋆ R)
                                          (fun mA mI mN mH hmA hmI hmN hmH hPH =>
                                            ⟨mA, hmA, hdoneIov (1#64, ()) _ ⟨mI, hmI,
                                              hdoneN (1#64, ()) _ ⟨mN, hmN,
                                                hdoneHdr (1#64, ()) _ ⟨mH, hmH,
                                                  hSealSpec mH (hOutOk ▸ hPH)⟩⟩⟩⟩) ?_
                                        rw [← hTotalBv]
                                        change ((Eq ((actx.set_seq (actx.seq + 1#64)).At
                                            actxPtr) ⋆ Eq ((aadBs ++ ctTag).At outRecPtr) ⋆
                                          cell64 outCapPtr
                                            (5 + (ptLen + 1 + ctypeAndPad >>> 8 + 16)) ⋆ R) ⋆
                                          region hdrPtr 5 ⋆ region noncePtr 12 ⋆
                                          region iovPtr 24 ⋆ region adPtr 16) _
                                        rw [← bv64_sext_8_mod64]; framecalc
                      · intro Jp hJp
                        have htail1L : ((bodyOld.drop ptLen.toNat).drop 1).length =
                            padZeros.toNat + 16 := by simp only [List.length_drop, hbodyL]; omega
                        refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl
                          (fun _ => ?_) (fun hc => ?_))
                        · refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_let ?_)
                          refine FC.Head.head_wpRoInd_call (hint := .auto)
                            (vs := (bodyPtr + BitVec.ofNat 64 (ptLen.toNat + 1), padZeros, ()))
                            (by
                              simp only [vals, Arg.val, lift2, bv64_sext_8_mod64]
                              dsimp only [bodyPtr, padZeros]
                              refine Prod.ext (BitVec.eq_of_toNat_eq ?_) rfl
                              dsimp only; have h1 : (1 : BitVec 64).toNat = 1 := rfl; wnf; omega)
                            (hMemzero (bodyPtr + BitVec.ofNat 64 (ptLen.toNat + 1),
                              padZeros, ()) _ _ _ ?_)
                          have ⟨hJpIn, hJpOut⟩ := m7b_seal_body_pad_pack hptL htail1L h16385
                            (by fperm hm4' :
                              (bytes bodyPtr (ptBs ++ [UInt8.ofBitVec ctype] ++
                                (bodyOld.drop ptLen.toNat).drop 1) ⋆
                               (Eq (actx.At actxPtr) ⋆ bytes outRecPtr aadBs ⋆
                                cell64 outCapPtr outCap ⋆ bytes hdrPtr aadBs ⋆ Rro))
                                (storeMem m4 i8 (bodyPtr + ptLen) ctype))
                          exact ⟨_, hJpIn, fun m' hm' => hJp () m' (by
                            have h := hJpOut m' hm'; fperm h)⟩
                        · dsimp only [vals, Arg.val, liftCmp, CmpOp.evalBits] at hc
                          simp only [bv64_sext_8_mod64] at hc
                          have hpad0 : padZeros.toNat = 0 := m7b_seal_ult_zero_false hc
                          have h1 := m7b_seal_pad_zero_pack hptL
                            (by rw [htail1L, hpad0, Nat.zero_add]) hptLe
                            (by fperm hm4' :
                              (bytes bodyPtr (ptBs ++ [UInt8.ofBitVec ctype] ++
                                (bodyOld.drop ptLen.toNat).drop 1) ⋆
                               (Eq (actx.At actxPtr) ⋆ bytes outRecPtr aadBs ⋆
                                cell64 outCapPtr outCap ⋆ bytes hdrPtr aadBs ⋆ Rro))
                                (storeMem m4 i8 (bodyPtr + ptLen) ctype))
                          apply hJp
                          rw [show innerLen = ptLen.toNat + 1 by dsimp only [innerLen]; omega]
                          rw [show innerPacked = Tls13.tls13PackInnerPlaintext ptBs
                            (UInt8.ofBitVec ctype) 0 by dsimp only [innerPacked]; rw [hpad0]]
                          dsimp only [Arg.val]; fperm h1
                    · intro Jc hJc
                      refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl
                        (fun _ => ?_) (fun hc => ?_))
                      · refine FC.Head.head_wpRoInd_call (hint := .auto)
                          (vs := (bodyPtr, ptPtr, ptLen, ())) rfl
                          (hMemcpy (bodyPtr, ptPtr, ptLen, ()) _ _ _ ?_)
                        have ⟨hJcIn, hJcOut⟩ := m7b_seal_body_split_pt hptL hbodyL h16385
                          (by fperm hmPostHdr :
                            (bytes bodyPtr bodyOld ⋆
                             (Eq (actx.At actxPtr) ⋆ bytes outRecPtr aadBs ⋆
                              cell64 outCapPtr outCap ⋆ bytes hdrPtr aadBs ⋆ Rro)) m1b)
                        let Pcp := bytes (bodyPtr + BitVec.ofNat 64 ptLen.toNat)
                            (bodyOld.drop ptLen.toNat) ⋆
                          Eq (actx.At actxPtr) ⋆ bytes outRecPtr aadBs ⋆
                          cell64 outCapPtr outCap ⋆ bytes hdrPtr aadBs
                        exact Or.inr (Or.inr ⟨ptBs, Pcp ⋆ Rro, hptL,
                          by dsimp only [Pcp]; fperm hJcIn,
                          m7b_seal_pt_readable_lift hdM1b hRdPt,
                          fun m' hm' => hJc () m' (by
                            have h := hJcOut m' (by dsimp only [Pcp] at hm'; fperm hm')
                            fperm h)⟩)
                      · dsimp only [vals, Arg.val, liftCmp, CmpOp.evalBits] at hc
                        have hpt0 : ptLen.toNat = 0 := m7b_seal_ult_zero_false hc
                        have hptNil : ptBs = [] := List.eq_nil_of_length_eq_zero (by omega)
                        apply hJc
                        rw [hptNil, hpt0, List.drop_zero, List.nil_append]
                        fperm hmPostHdr

/-- **Complete FrameCalc V2.9 WP Proof for Zero-Stack `bssl_tls_seal_record_m7b`:**
Deterministic `1#64` on valid `SslAeadCtxInv` inputs (zero spurious `-80`), staging in-place in
`out_rec + 5` (reusing proved Case 4 of `EAes`/`EChaCha20Poly1305` `sealv`), explicit `*out_len_cap`
check, and exact RFC 8446 `TLSCiphertext.seal` wire output (`57` B stackalloc). -/
public theorem bssl_tls_seal_record_m7b_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hAlias : Γ.Has "rec_buffers_alias" recBuffersAliasSpec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hStoreU16 : Γ.Has "bssl_store_u16_be" bsslStoreU16BeSpec)
    (hNonce : Γ.Has "rec_build_nonce" (recBuildNonceSpec ro))
    (hAead : EvpAeadDispatch ro Ψ) :
    ∀ xs m Q X, bsslTlsSealRecordM7bSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls_seal_record_m7b_body xs m Q X := by
  rintro ⟨actxPtr, ctypeAndPad, ptPtr, ptLen, outRecPtr, outCapPtr, ⟨⟩⟩ m Q X hspec
  dsimp only [bsslTlsSealRecordM7bSpec] at hspec
  let ctype : BitVec 8 := BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64)
  let padZeros : BitVec 64 := ctypeAndPad >>> 8
  by_cases h0 : actxPtr = 0#64 ∨ outRecPtr = 0#64 ∨ outCapPtr = 0#64 ∨
      (ptPtr = 0#64 ∧ ptLen ≠ 0#64)
  · rw [ite_eq_left h0] at hspec
    exact m7b_seal_err_wp ro Γ Ψ (Or.inl ⟨h0, hspec⟩)
  · rw [ite_eq_right h0] at hspec
    rcases hspec with ⟨actx, outCap, R0, hm0, hspec⟩
    by_cases h1 : actx.seq = 0xffffffffffffffff#64 ∨ ctype = 0#8 ∨ actx.ctx.aead = 0#64
    · rw [ite_eq_left h1] at hspec
      exact m7b_seal_err_wp ro Γ Ψ (Or.inr ⟨h0, actx, outCap, R0, hm0, Or.inl ⟨h1, hspec⟩⟩)
    · rw [ite_eq_right h1] at hspec
      by_cases h2 : 16384 < ptLen.toNat ∨ 16384 - ptLen.toNat < padZeros.toNat
      · rw [ite_eq_left h2] at hspec
        exact m7b_seal_err_wp ro Γ Ψ
          (Or.inr ⟨h0, actx, outCap, R0, hm0, Or.inr ⟨h1, h2, hspec⟩⟩)
      · rw [ite_eq_right h2] at hspec
        by_cases h3 : outCap.toNat < 5 + (ptLen.toNat + 1 + padZeros.toNat) + 16
        · rw [ite_eq_left h3] at hspec
          exact m7b_seal_err_cap_wp ro Γ Ψ hm0
            (fun h => h0 (Or.inl h)) (fun h => h0 (Or.inr (Or.inl h)))
            (fun h => h0 (Or.inr (Or.inr (Or.inl h))))
            (fun h => h0 (Or.inr (Or.inr (Or.inr h))))
            (fun h => h1 (Or.inl h)) (fun h => h1 (Or.inr (Or.inl h)))
            (fun h => h1 (Or.inr (Or.inr h)))
            (by omega) (by dsimp only [padZeros] at h2; omega) h3 hspec
        · rw [ite_eq_right h3] at hspec
          exact m7b_seal_valid_wp ro Γ Ψ hAlias hMemcpy hMemzero hStoreU16 hNonce hAead hm0
            (fun h => h0 (Or.inl h)) (fun h => h0 (Or.inr (Or.inl h)))
            (fun h => h0 (Or.inr (Or.inr (Or.inl h))))
            (fun h => h0 (Or.inr (Or.inr (Or.inr h))))
            (fun h => h1 (Or.inl h)) (fun h => h1 (Or.inr (Or.inl h)))
            (fun h => h1 (Or.inr (Or.inr h)))
            (by omega) (by dsimp only [padZeros] at h2; omega)
            (by dsimp only [padZeros] at h3; omega) hspec

/-- RFC 8446 `TLSCiphertext.seal` refinement corollary + non-vacuous concrete witnesses for
`bssl_tls_seal_record_m7b` (null guard, insufficient `out_cap`, and valid AES-128-GCM seal). -/
public theorem bssl_tls_seal_record_m7b_rfc8446_and_witness :
    (∀ cipher keys seq inner,
      TLSCiphertext.seal cipher keys seq inner =
        Spec.tlsRecordSealBssl cipher keys seq inner.content inner.type.toUInt8 inner.zeros) ∧
    (∀ ro Γ Ψ,
      Func.wpRoInd ro Γ Ψ bssl_tls_seal_record_m7b_body
        (0#64, 0x17#64, 0#64, 0#64, 0x2000#64, 0x3000#64, ()) ∅
        (fun r m' => r = (-80#64, ()) ∧ m' = ∅) (fun _ _ _ _ => False)) ∧
    (∀ ro Γ Ψ,
      let actx : SSL_AEAD_CTX := (zeroSslAeadCtx 0#56).set_ctx
        { (zeroSslAeadCtx 0#56).ctx with aead := 0x4000#64 }
      let m0 := (actx.At 0x1000#64).union ((Int.toBytes 8 (10#64 : BitVec 64).toInt).At 0x3000#64)
      (actx.At 0x1000#64).inter ((Int.toBytes 8 (10#64 : BitVec 64).toInt).At 0x3000#64) = ∅ →
      Func.wpRoInd ro Γ Ψ bssl_tls_seal_record_m7b_body
        (0x1000#64, 0x17#64, 0#64, 0#64, 0x2000#64, 0x3000#64, ()) m0
        (fun r m' => r = (-80#64, ()) ∧ m' = m0) (fun _ _ _ _ => False)) := by
  refine ⟨TLSCiphertext.seal_eq_tlsRecordSealBssl, ?_, ?_⟩
  · intro ro Γ Ψ
    exact m7b_seal_err_wp ro Γ Ψ (Or.inl ⟨Or.inl rfl, ⟨rfl, rfl⟩⟩)
  · intro ro Γ Ψ actx m0 hdisj
    have hm0 : (Eq (actx.At 0x1000#64) ⋆ cell64 0x3000#64 10#64 ⋆ emp) m0 := by
      rw [sep_emp]
      exact sep_iff.mpr ⟨_, _, rfl, hdisj, rfl, rfl⟩
    exact m7b_seal_err_cap_wp ro Γ Ψ hm0 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨rfl, rfl⟩

#assert_std3 bssl_tls_seal_record_m7b_wp
#assert_std3 bssl_tls_seal_record_m7b_rfc8446_and_witness

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecordM7b
