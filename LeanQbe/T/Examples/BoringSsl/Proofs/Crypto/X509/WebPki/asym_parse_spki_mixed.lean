/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.Helpers
import LeanQbe.T.Logic.FrameCalc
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
# FrameCalc V2.9 WP Proof for `asym_parse_spki_mixed`

Proves `asym_parse_spki_mixed_wp` against `asymParseSpkiMixedSpec ro` (`parseSpkiMixed`,
mixed Ed25519 / ECDSA-P256 `SubjectPublicKeyInfo` parser with SEC1 curve membership check).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Ref.WebPki
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

private theorem slice_take_drop {α : Type} {bs : List α} {o1 l1 o2 l2 : Nat}
    (hfit : o2 + l2 ≤ l1) :
    (((bs.drop o1).take l1).drop o2).take l2 = (bs.drop (o1 + o2)).take l2 := by
  rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]

private theorem spki_ed25519_stage {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q' : Post [i32]} {X' : XPost} {dOid : Cont [i32]}
    {spkiPtr outKtPtr outPubPtr pAlg pPk : BitVec 64}
    {cbs cAlg cPk : CBS} {R S : Mem 64 → Prop} {m mCur : Mem 64}
    {algRest pkBits : List UInt8}
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hm0 : (Eq (cbs.At spkiPtr) ⋆ region outKtPtr 1 ⋆ region outPubPtr 65 ⋆ R) m)
    (hmCur : (Eq (cAlg.At pAlg) ⋆ Eq (cPk.At pPk) ⋆ S ⋆ Eq m) mCur)
    (hAlgLen : algRest.length = cAlg.len.toNat)
    (hPkLen : pkBits.length = cPk.len.toNat)
    (hPkFit : pkBits.length < 2 ^ 64)
    (hfbPkR : WebPkiFrameBytesReadable ro mCur R cPk.data pkBits)
    (hUnwFail : ∀ m_out, (Eq (cAlg.At pAlg) ⋆ Eq (cPk.At pPk) ⋆ S ⋆ Eq m) m_out →
      (if algRest.isEmpty && pkBits.length == 33 && pkBits.getD 0 1 == 0 then
        some (KeyType.ed25519, pkBits.drop 1) else none) = none →
      dOid (0#32, ()) m_out)
    (hUnwOk : ∀ (pk : List UInt8) (m_out : Mem 64),
      pk.length = 32 →
      (if algRest.isEmpty && pkBits.length == 33 && pkBits.getD 0 1 == 0 then
        some (KeyType.ed25519, pkBits.drop 1) else none) = some (.ed25519, pk) →
      (Eq (cAlg.At pAlg) ⋆ Eq (cPk.At pPk) ⋆ S ⋆
        (Eq (cbs.At spkiPtr) ⋆ cell8 outKtPtr 1#8 ⋆
          Eq ((pk ++ List.replicate 33 0).At outPubPtr) ⋆ R)) m_out →
      dOid (1#32, ()) m_out) :
    wpRoInd ro Γ Ψ Q' X'
      (.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAlg, Arg.imm 8, ()) }
        fun p1 => .load i64 (Arg.var p1.fst) fun ld =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                args := (Arg.var ld, Arg.imm 0, ()) } fun p2 =>
        .jnz (Arg.var p2.fst) (.jump dOid (Arg.imm 0, ()))
          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var pPk, Arg.imm 8, ()) } fun p3 =>
           .load i64 (Arg.var p3.fst) fun ld =>
           .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                   args := (Arg.var ld, Arg.imm 33, ()) } fun p4 =>
           .jnz (Arg.var p4.fst) (.jump dOid (Arg.imm 0, ()))
             (.load i64 (Arg.var pPk) fun ld =>
              .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p5 =>
              .let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var ld, Arg.var p5.fst, ()) } fun p6 =>
              .load i8 (Arg.var p6.fst) fun ld =>
              .let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld, ()) } fun p7 =>
              .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                      args := (Arg.var p7.fst, Arg.imm 0, ()) } fun p8 =>
              .jnz (Arg.var p8.fst) (.jump dOid (Arg.imm 0, ()))
                (.call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
                  (Arg.var outPubPtr, Arg.imm 65, ()) fun _ =>
                 .load i64 (Arg.var pPk) fun ld =>
                 .let_ { sig := [i32], code := OpCode.sext 32 64,
                         args := (Arg.imm 1, ()) } fun p9 =>
                 .let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var ld, Arg.var p9.fst, ()) } fun p10 =>
                 .call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
                   (Arg.var outPubPtr, Arg.var p10.fst, Arg.imm 32, ()) fun _ =>
                 .let_ { sig := [i32], code := OpCode.trunc 32 8,
                         args := (Arg.imm 1, ()) } fun p11 =>
                 .store (t := i8) (Arg.var p11.fst) (Arg.var outKtPtr)
                   (.jump dOid (Arg.imm 1, ())))))) mCur := by
  refine ⟨cAlg.len, load_cbs_len_ro (p := pAlg) (by fperm hmCur), ?_⟩
  by_cases hAlgNz : cAlg.len ≠ 0#64
  · have hNe0 : (cAlg.len != 0#64) = true := bne_iff_ne.mpr hAlgNz
    have hNE : algRest.isEmpty = false := by
      cases h : algRest with
      | nil => exact absurd (BitVec.eq_of_toNat_eq (by rw [← hAlgLen, h]; rfl)) hAlgNz
      | cons _ _ => rfl
    exact ⟨fun _ => hUnwFail mCur hmCur (by simp [hNE]),
      fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
  have hAlgZ : cAlg.len = 0#64 := Classical.not_not.mp hAlgNz
  have hAlgE : algRest = [] := List.eq_nil_of_length_eq_zero (by rw [hAlgLen, hAlgZ]; rfl)
  refine ⟨fun ht => absurd (by rw [hAlgZ] at ht; exact ht) (by decide), fun _ => ?_⟩
  refine ⟨cPk.len, load_cbs_len_ro (p := pPk) (by fperm hmCur), ?_⟩
  by_cases hPk33 : cPk.len ≠ 33#64
  · have hNe33 : (cPk.len != 33#64) = true := bne_iff_ne.mpr hPk33
    have hLne : pkBits.length ≠ 33 := fun heq =>
      hPk33 (BitVec.eq_of_toNat_eq (by rw [← hPkLen, heq]; rfl))
    exact ⟨fun _ => hUnwFail mCur hmCur (by simp [hLne]),
      fun hf => absurd (hNe33.symm.trans hf) (by decide)⟩
  have hPkEq33 : cPk.len = 33#64 := Classical.not_not.mp hPk33
  have hPkLen33 : pkBits.length = 33 := by rw [hPkLen, hPkEq33]; rfl
  refine ⟨fun ht => absurd (by rw [hPkEq33] at ht; exact ht) (by decide), fun _ => ?_⟩
  refine ⟨cPk.data, load_cbs_data_ro (p := pPk) (by fperm hmCur), ?_⟩
  have hCurExp : (Eq (cAlg.At pAlg) ⋆ Eq (cPk.At pPk) ⋆ S ⋆
      (Eq (cbs.At spkiPtr) ⋆ region outKtPtr 1 ⋆ region outPubPtr 65 ⋆ R)) mCur := by
    have h1 := sep_subst_eq_l (by fperm hmCur) hm0; fperm h1
  have hPkBr : BytesReadable ro mCur cPk.data pkBits :=
    webPkiFrameBytesReadable_to_bytesReadable (by fperm hCurExp) hfbPkR
  rcases pkBits with _ | ⟨b0, pk32⟩
  · simp at hPkLen33
  have hpk32Len : pk32.length = 32 := by simp at hPkLen33; omega
  have hLd0 : loadVal (roLoadMem ro.mem mCur) i8
      (cPk.data + BitVec.signExtend 64 (0 : BitVec 32)) = some b0.toBitVec := by
    rw [show (0 : BitVec 32) = 0#32 from rfl, Base.bv64_signExtend_zero, BitVec.add_zero]
    have h := load_byte_of_bytesReadable hPkBr (i := 0) (by simp) hPkFit
    simpa [show BitVec.ofNat 64 0 = 0#64 from rfl] using h
  refine ⟨b0.toBitVec, hLd0, ?_⟩
  by_cases hb0 : b0 ≠ 0x00
  · have hNe0 : (BitVec.setWidth 32 b0.toBitVec != 0#32) = true := by
      rw [bne_iff_ne]; intro heq; exact hb0 ((bv8_zext32_eq_iff b0 0x00).mp heq)
    exact ⟨fun _ => hUnwFail mCur hmCur (by simp [hb0]),
      fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
  have hb0Eq : b0 = 0x00 := Classical.not_not.mp hb0; subst hb0Eq
  refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
  refine wpRoInd_call_memzero hZero (by fperm hCurExp : (region outPubPtr 65 ⋆ _) mCur)
    fun m1 hm1 hdom1 => ?_
  have hLdD1 : loadVal (roLoadMem ro.mem m1) i64 pPk = some cPk.data :=
    load_cbs_data_ro (p := pPk) (by fperm hm1)
  refine ⟨cPk.data, hLdD1, ?_⟩
  have hRepSplit : List.replicate 65 (0 : UInt8) =
      List.replicate 32 (0 : UInt8) ++ List.replicate 33 (0 : UInt8) := by decide
  have hm1S : (region outPubPtr 32 ⋆
      (Eq ((List.replicate 33 (0 : UInt8)).At (outPubPtr + 32#64)) ⋆
       Eq (cAlg.At pAlg) ⋆ Eq (cPk.At pPk) ⋆ S ⋆ Eq (cbs.At spkiPtr) ⋆ region outKtPtr 1 ⋆ R))
      m1 := by
    dsimp only [Arg.val] at hm1
    rw [show (65 : BitVec 64).toNat = 65 from rfl, hRepSplit,
      Mem.At_append_sep _ _ outPubPtr (by decide)] at hm1
    rw [List.length_replicate] at hm1
    have h1 := bytes_to_region_sep (bs := List.replicate 32 (0 : UInt8)) List.length_replicate
      (by fperm hm1)
    fperm h1
  have hfbPk32R : WebPkiFrameBytesReadable ro m1 R (cPk.data + 1#64) pk32 := by
    have h1 := frameBytesReadable_slice
      (frameBytesReadable_ro_inter hfbPkR (mem_inter_ro_of_same_dom hdom1))
      (off := 1) (len := 32) (by omega) (by omega)
    have hEq : (((0x00 :: pk32).drop 1).take 32) = pk32 :=
      List.take_of_length_le (by simp [hpk32Len])
    exact hEq ▸ h1
  have hfbPk32W : WebPkiFrameBytesReadable ro m1
      (Eq ((List.replicate 33 (0 : UInt8)).At (outPubPtr + 32#64)) ⋆
       Eq (cAlg.At pAlg) ⋆ Eq (cPk.At pPk) ⋆ S ⋆ Eq (cbs.At spkiPtr) ⋆ region outKtPtr 1 ⋆ R)
      (cPk.data + 1#64) pk32 :=
    frameBytesReadable_weaken_R hfbPk32R fun mr hmr =>
      ⟨Eq ((List.replicate 33 (0 : UInt8)).At (outPubPtr + 32#64)) ⋆
       Eq (cAlg.At pAlg) ⋆ Eq (cPk.At pPk) ⋆ S ⋆ Eq (cbs.At spkiPtr) ⋆ region outKtPtr 1,
       by fperm hmr⟩
  change wpRoInd ro Γ Ψ Q' X' (.call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
    (Arg.var outPubPtr, Arg.var (cPk.data + BitVec.signExtend 64 (1 : BitVec 32)),
      Arg.imm 32#64, ()) _) m1
  rw [show (1 : BitVec 32) = 1#32 from rfl, Base.bv64_signExtend_one]
  refine wpRoInd_call_memcpy_frame hCpy hpk32Len (by decide) hm1S hfbPk32W fun m2 hm2 _ => ?_
  obtain ⟨oldKt, hm2Kt⟩ := region_to_cell8 (by fperm hm2 : (region outKtPtr 1 ⋆ _) m2)
  obtain ⟨hsKt, hm3⟩ := store_cell (t := i8) (BitVec.setWidth 8 (1 : BitVec 32)) (by decide) hm2Kt
  refine ⟨hsKt, ?_⟩
  have hApp := Mem.At_append_sep pk32 (List.replicate 33 (0 : UInt8)) outPubPtr
    (by simp [hpk32Len])
  rw [hpk32Len] at hApp
  have hm3Fin : (Eq (cAlg.At pAlg) ⋆ Eq (cPk.At pPk) ⋆ S ⋆
      (Eq (cbs.At spkiPtr) ⋆ cell8 outKtPtr 1#8 ⋆
        Eq ((pk32 ++ List.replicate 33 0).At outPubPtr) ⋆ R))
      (storeMem m2 i8 outKtPtr (BitVec.setWidth 8 (1 : BitVec 32))) := by
    rw [hApp]; change (cell8 outKtPtr 1#8 ⋆ _) _ at hm3; fperm hm3
  exact hUnwOk pk32 _ hpk32Len (by simp [hAlgE, hpk32Len]) hm3Fin

private theorem spki_p256_stage {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q' : Post [i32]} {X' : XPost} {dOid : Cont [i32]}
    {spkiPtr outKtPtr outPubPtr pAlg pPk : BitVec 64}
    {cbs cAlg cPk : CBS} {R S : Mem 64 → Prop} {m mCur : Mem 64}
    {algRest pkBits : List UInt8}
    (hRo : WebPkiRo ro)
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hOid : Γ.Has "asym_oid_eq_bytes" (asymOidEqBytesSpec ro))
    (hPt : Γ.Has "asym_check_p256_sec1_point" (asymCheckP256Sec1PointSpec ro))
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hNull : webPkiNullReserved ro mCur) (hDisj : mCur.inter ro.mem = ∅)
    (hpAlgNe : pAlg ≠ 0#64) (hcAlgDataNe : cAlg.data ≠ 0#64)
    (hcPkDataNe : cPk.data ≠ 0#64) (hcPkNoWrap : cPk.data.toNat + pkBits.length < 2 ^ 64)
    (hm0 : (Eq (cbs.At spkiPtr) ⋆ region outKtPtr 1 ⋆ region outPubPtr 65 ⋆ R) m)
    (hmCur : (Eq (cAlg.At pAlg) ⋆ Eq (cPk.At pPk) ⋆ S ⋆ Eq m) mCur)
    (hAlgLen : algRest.length = cAlg.len.toNat)
    (hPkLen : pkBits.length = cPk.len.toNat)
    (hfbAlgR : WebPkiFrameBytesReadable ro mCur R cAlg.data algRest)
    (hfbPkR : WebPkiFrameBytesReadable ro mCur R cPk.data pkBits)
    (hUnwFail : ∀ (cA : CBS) (m_out : Mem 64),
      (Eq (cA.At pAlg) ⋆ Eq (cPk.At pPk) ⋆ S ⋆ Eq m) m_out →
      (match derGetTlv24 algRest 0x06 with
       | some (curveOid, []) =>
         if curveOid == oidSecp256r1 && pkBits.length == 66 && pkBits.getD 0 1 == 0 then
           let pt := pkBits.drop 1
           if isValidP256Sec1Point pt then some (KeyType.ecdsaP256, pt) else none
         else none
       | _ => none) = none →
      dOid (0#32, ()) m_out)
    (hUnwOk : ∀ (cA : CBS) (pt : List UInt8) (m_out : Mem 64),
      pt.length = 65 →
      (match derGetTlv24 algRest 0x06 with
       | some (curveOid, []) =>
         if curveOid == oidSecp256r1 && pkBits.length == 66 && pkBits.getD 0 1 == 0 then
           let pt := pkBits.drop 1
           if isValidP256Sec1Point pt then some (KeyType.ecdsaP256, pt) else none
         else none
       | _ => none) = some (.ecdsaP256, pt) →
      (Eq (cA.At pAlg) ⋆ Eq (cPk.At pPk) ⋆ S ⋆
        (Eq (cbs.At spkiPtr) ⋆ cell8 outKtPtr 2#8 ⋆ Eq (pt.At outPubPtr) ⋆ R)) m_out →
      dOid (1#32, ()) m_out) :
    wpRoInd ro Γ Ψ Q' X'
      (.stackalloc (ts := [i32]) 16 8 (fun pCurve done =>
        .store (t := i64) (Arg.imm 0) (Arg.var pCurve)
        (.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var pCurve, Arg.imm 8, ()) } fun q =>
         .store (t := i64) (Arg.imm 0) (Arg.var q.fst)
         (.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 6, ()) } fun p0 =>
          .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
            (Arg.var pAlg, Arg.var p0.fst, Arg.var pCurve, ()) fun p1 =>
          .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                  args := (Arg.var p1.fst, Arg.imm 0, ()) } fun p2 =>
          .jnz (Arg.var p2.fst)
            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var pAlg, Arg.imm 8, ()) } fun p3 =>
             .load i64 (Arg.var p3.fst) fun ld =>
             .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                     args := (Arg.var ld, Arg.imm 0, ()) } fun p4 =>
             .jnz (Arg.var p4.fst) (.jump done (Arg.imm 0, ()))
               (.roAddr "k_oid_p256" fun roP256 =>
                .let_ { sig := [i32], code := OpCode.sext 32 64,
                        args := (Arg.imm 0, ()) } fun p5 =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var roP256, Arg.var p5.fst, ()) } fun p6 =>
                .call (as := [i64, i64, i64]) (bs := [i32]) "asym_oid_eq_bytes"
                  (Arg.var pCurve, Arg.var p6.fst, Arg.imm 8, ()) fun p7 =>
                .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                        args := (Arg.var p7.fst, Arg.imm 0, ()) } fun p8 =>
                .jnz (Arg.var p8.fst)
                  (.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var pPk, Arg.imm 8, ()) } fun p9 =>
                   .load i64 (Arg.var p9.fst) fun ld =>
                   .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                           args := (Arg.var ld, Arg.imm 66, ()) } fun p10 =>
                   .jnz (Arg.var p10.fst) (.jump done (Arg.imm 0, ()))
                     (.load i64 (Arg.var pPk) fun ld =>
                      .let_ { sig := [i32], code := OpCode.sext 32 64,
                              args := (Arg.imm 0, ()) } fun p11 =>
                      .let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var ld, Arg.var p11.fst, ()) } fun p12 =>
                      .load i8 (Arg.var p12.fst) fun ld =>
                      .let_ { sig := [i8], code := OpCode.zext 8 32,
                              args := (Arg.var ld, ()) } fun p13 =>
                      .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                              args := (Arg.var p13.fst, Arg.imm 0, ()) } fun p14 =>
                      .jnz (Arg.var p14.fst) (.jump done (Arg.imm 0, ()))
                        (.load i64 (Arg.var pPk) fun ld =>
                         .let_ { sig := [i32], code := OpCode.sext 32 64,
                                 args := (Arg.imm 1, ()) } fun p15 =>
                         .let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var ld, Arg.var p15.fst, ()) } fun p16 =>
                         .call (as := [i64]) (bs := [i32]) "asym_check_p256_sec1_point"
                           (Arg.var p16.fst, ()) fun p17 =>
                         .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                 args := (Arg.var p17.fst, Arg.imm 0, ()) } fun p18 =>
                         .jnz (Arg.var p18.fst)
                           (.load i64 (Arg.var pPk) fun ld =>
                            .let_ { sig := [i32], code := OpCode.sext 32 64,
                                    args := (Arg.imm 1, ()) } fun p19 =>
                            .let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var ld, Arg.var p19.fst, ()) } fun p20 =>
                            .call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
                              (Arg.var outPubPtr, Arg.var p20.fst, Arg.imm 65, ()) fun _ =>
                            .let_ { sig := [i32], code := OpCode.trunc 32 8,
                                    args := (Arg.imm 2, ()) } fun p21 =>
                            .store (t := i8) (Arg.var p21.fst) (Arg.var outKtPtr)
                              (.jump done (Arg.imm 1, ())))
                           (.jump done (Arg.imm 0, ())))))
                  (.jump done (Arg.imm 0, ()))))
            (.jump done (Arg.imm 0, ())))))
        fun r => .jump dOid (Arg.var r.fst, ())) mCur := by
  refine wpRoInd_sa_cbs_zero hmCur fun pCurve m1 hm1 hDisj1 hNull1 dCurve hdCurve => ?_
  obtain ⟨hNull1', hpCurveNe⟩ := hNull1 hNull
  have hDisj1' : m1.inter ro.mem = ∅ := hDisj1 hDisj
  have hTag6 : UInt8.ofBitVec ((6 : BitVec 32).setWidth 8) = 0x06 := rfl
  have hfbAlg1 : WebPkiFrameBytesReadable ro m1 (Eq (cPk.At pPk) ⋆ S ⋆ Eq m) cAlg.data algRest := by
    have h1 := frameBytesReadable_ro_inter hfbAlgR hDisj1
    exact frameBytesReadable_weaken_R h1 fun mr hmr => by
      have h2 := sep_subst_eq_l (by fperm hmr) hm0
      exact ⟨Eq (cPk.At pPk) ⋆ S ⋆ Eq (cbs.At spkiPtr) ⋆ region outKtPtr 1 ⋆ region outPubPtr 65,
        by fperm h2⟩
  refine wpRoInd_call_der24_u32_jnz (R := Eq (cPk.At pPk) ⋆ S ⋆ Eq m)
    hDer hpAlgNe hpCurveNe hcAlgDataNe hAlgLen (by fperm hm1) hfbAlg1 ?_ ?_
  · intro hNone; rw [hTag6] at hNone
    exact hdCurve (0#32, ()) m1 (Eq (cAlg.At pAlg) ⋆ Eq (cPk.At pPk) ⋆ S ⋆ Eq m) (by fperm hm1)
      fun m' hm' => hUnwFail cAlg m' hm' (by simp [hNone])
  · intro curveOid remA m2 hSome _ hSum _ _ hm2 hdom2 _ hfbCurve2
    rw [hTag6] at hSome
    have hNull2 : webPkiNullReserved ro m2 := nullReserved_of_same_dom hdom2 hNull1'
    have hDisj2 : m2.inter ro.mem = ∅ := mem_inter_ro_of_same_dom hdom2 hDisj1'
    let hdr := algRest.length - (curveOid.length + remA.length)
    let cA2 : CBS := ⟨cAlg.data + BitVec.ofNat 64 hdr + BitVec.ofNat 64 curveOid.length,
      BitVec.ofNat 64 remA.length⟩
    refine ⟨BitVec.ofNat 64 remA.length, load_cbs_len_ro (p := pAlg) (by fperm hm2), ?_⟩
    have hRemLt : remA.length < 2 ^ 64 := by have := cAlg.len.isLt; omega
    have hCurLt : curveOid.length < 2 ^ 64 := by have := cAlg.len.isLt; omega
    cases remA with
    | cons r0 rs =>
      have hNe0 : (BitVec.ofNat 64 (r0 :: rs).length != 0#64) = true := by
        rw [bne_iff_ne]; intro heq
        have h0 := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemLt] at h0; simp at h0
      refine ⟨fun _ => ?_, fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
      have rC := cbs_At_to_region (p := pCurve) (by fperm hm2)
      exact hdCurve (0#32, ()) m2 (Eq (cA2.At pAlg) ⋆ Eq (cPk.At pPk) ⋆ S ⋆ Eq m) (by fperm rC)
        fun m' hm' => hUnwFail cA2 m' hm' (by simp [hSome])
    | nil =>
      refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
      obtain ⟨pP256, hP256Addr, _, hP256Br⟩ := webPkiRoHasBytes_readable hRo.oid_p256 hDisj2
      refine ⟨pP256, hP256Addr, ?_⟩
      change wpRoInd ro Γ Ψ _ _ (.call (as := [i64, i64, i64]) (bs := [i32]) "asym_oid_eq_bytes"
        (Arg.var pCurve, Arg.var (pP256 + BitVec.signExtend 64 (0 : BitVec 32)),
          Arg.imm 8#64, ()) _) m2
      rw [show (0 : BitVec 32) = 0#32 from rfl, Base.bv64_signExtend_zero, BitVec.add_zero]
      have hCurBr : BytesReadable ro m2 (cAlg.data + BitVec.ofNat 64 hdr) curveOid :=
        webPkiFrameBytesReadable_to_bytesReadable (by fperm hm2) hfbCurve2
      have hCurLen : curveOid.length = (BitVec.ofNat 64 curveOid.length).toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hCurLt]
      refine wpRoInd_call_oid_eq_bytes hOid hpCurveNe hCurLen rfl (by fperm hm2) hCurBr hP256Br ?_
      by_cases hIsP256 : curveOid = oidSecp256r1
      · rw [ite_eq_left hIsP256]; refine wpRoInd_jnz_ne0_1 ?_
        refine ⟨cPk.len, load_cbs_len_ro (p := pPk) (by fperm hm2), ?_⟩
        by_cases hPk66 : cPk.len ≠ 66#64
        · have hNe66 : (cPk.len != 66#64) = true := bne_iff_ne.mpr hPk66
          have hLne : pkBits.length ≠ 66 := fun heq =>
            hPk66 (BitVec.eq_of_toNat_eq (by rw [← hPkLen, heq]; rfl))
          refine ⟨fun _ => ?_, fun hf => absurd (hNe66.symm.trans hf) (by decide)⟩
          have rC := cbs_At_to_region (p := pCurve) (by fperm hm2)
          exact hdCurve (0#32, ()) m2 (Eq (cA2.At pAlg) ⋆ Eq (cPk.At pPk) ⋆ S ⋆ Eq m)
            (by fperm rC) fun m' hm' => hUnwFail cA2 m' hm' (by simp [hSome, hLne])
        have hPkEq66 : cPk.len = 66#64 := Classical.not_not.mp hPk66
        have hPkLen66 : pkBits.length = 66 := by rw [hPkLen, hPkEq66]; rfl
        refine ⟨fun ht => absurd (by rw [hPkEq66] at ht; exact ht) (by decide), fun _ => ?_⟩
        refine ⟨cPk.data, load_cbs_data_ro (p := pPk) (by fperm hm2), ?_⟩
        have hm2Exp : (Eq (cA2.At pAlg) ⋆ Eq (cPk.At pPk) ⋆ S ⋆ region pCurve 16 ⋆
            (Eq (cbs.At spkiPtr) ⋆ region outKtPtr 1 ⋆ region outPubPtr 65 ⋆ R)) m2 := by
          have rC := cbs_At_to_region (p := pCurve) (by fperm hm2)
          have h1 := sep_subst_eq_l (by fperm rC) hm0; fperm h1
        have hfbPk2R : WebPkiFrameBytesReadable ro m2 R cPk.data pkBits :=
          frameBytesReadable_ro_inter hfbPkR fun hd =>
            mem_inter_ro_of_same_dom hdom2 (hDisj1 hd)
        have hPkBr2 : BytesReadable ro m2 cPk.data pkBits :=
          webPkiFrameBytesReadable_to_bytesReadable (by fperm hm2Exp) hfbPk2R
        rcases pkBits with _ | ⟨b0, pt65⟩
        · simp at hPkLen66
        have hptLen : pt65.length = 65 := by simp at hPkLen66; omega
        have hLd0 : loadVal (roLoadMem ro.mem m2) i8
            (cPk.data + BitVec.signExtend 64 (0 : BitVec 32)) = some b0.toBitVec := by
          rw [show (0 : BitVec 32) = 0#32 from rfl, Base.bv64_signExtend_zero, BitVec.add_zero]
          have h := load_byte_of_bytesReadable hPkBr2 (i := 0) (by simp) (by omega)
          simpa [show BitVec.ofNat 64 0 = 0#64 from rfl] using h
        refine ⟨b0.toBitVec, hLd0, ?_⟩
        by_cases hb0 : b0 ≠ 0x00
        · have hNe0 : (BitVec.setWidth 32 b0.toBitVec != 0#32) = true := by
            rw [bne_iff_ne]; intro heq; exact hb0 ((bv8_zext32_eq_iff b0 0x00).mp heq)
          refine ⟨fun _ => ?_, fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
          have rC := cbs_At_to_region (p := pCurve) (by fperm hm2)
          exact hdCurve (0#32, ()) m2 (Eq (cA2.At pAlg) ⋆ Eq (cPk.At pPk) ⋆ S ⋆ Eq m)
            (by fperm rC) fun m' hm' => hUnwFail cA2 m' hm' (by simp [hSome, hb0])
        have hb0Eq : b0 = 0x00 := Classical.not_not.mp hb0; subst hb0Eq
        refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
        refine ⟨cPk.data, load_cbs_data_ro (p := pPk) (by fperm hm2), ?_⟩
        have hPtPtrNe : cPk.data + 1#64 ≠ 0#64 := ptr_add_ne_zero hcPkDataNe hcPkNoWrap (by omega)
        have hfbPt2R : WebPkiFrameBytesReadable ro m2 R (cPk.data + 1#64) pt65 := by
          have h1 := frameBytesReadable_slice hfbPk2R (off := 1) (len := 65) (by omega) (by omega)
          have hEq : (((0x00 :: pt65).drop 1).take 65) = pt65 :=
            List.take_of_length_le (by simp [hptLen])
          exact hEq ▸ h1
        have hPtBr2 : BytesReadable ro m2 (cPk.data + 1#64) pt65 :=
          webPkiFrameBytesReadable_to_bytesReadable (by fperm hm2Exp) hfbPt2R
        change wpRoInd ro Γ Ψ _ _ (.call (as := [i64]) (bs := [i32]) "asym_check_p256_sec1_point"
          (Arg.var (cPk.data + BitVec.signExtend 64 (1 : BitVec 32)), ()) _) m2
        rw [show (1 : BitVec 32) = 1#32 from rfl, Base.bv64_signExtend_one]
        refine wpRoInd_call_has hPt
          (fun r m' => r.1 = (if isValidP256Sec1Point pt65 then 1#32 else 0#32) ∧ m' = m2) ?_ ?_
        · dsimp only [asymCheckP256Sec1PointSpec, vals, Arg.val]
          rw [ite_eq_right hPtPtrNe]
          exact ⟨hNull2, hDisj2, pt65, hptLen, hPtBr2, rfl, rfl⟩
        · rintro ⟨rcPt, ⟨⟩⟩ m' ⟨hrPt, hm'⟩; subst hrPt; subst m'
          cases hValid : isValidP256Sec1Point pt65 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]; refine wpRoInd_jnz_ne0_0 ?_
            have rC := cbs_At_to_region (p := pCurve) (by fperm hm2)
            exact hdCurve (0#32, ()) m2 (Eq (cA2.At pAlg) ⋆ Eq (cPk.At pPk) ⋆ S ⋆ Eq m)
              (by fperm rC) fun m' hm' =>
                hUnwFail cA2 m' hm' (by simp [hSome, hIsP256, hptLen, hValid])
          | true =>
            simp only [↓reduceIte]; refine wpRoInd_jnz_ne0_1 ?_
            refine ⟨cPk.data, load_cbs_data_ro (p := pPk) (by fperm hm2), ?_⟩
            have hfbPt2W : WebPkiFrameBytesReadable ro m2
                (Eq (cA2.At pAlg) ⋆ Eq (cPk.At pPk) ⋆ S ⋆ region pCurve 16 ⋆
                  Eq (cbs.At spkiPtr) ⋆ region outKtPtr 1 ⋆ R) (cPk.data + 1#64) pt65 :=
              frameBytesReadable_weaken_R hfbPt2R fun mr hmr =>
                ⟨Eq (cA2.At pAlg) ⋆ Eq (cPk.At pPk) ⋆ S ⋆ region pCurve 16 ⋆
                  Eq (cbs.At spkiPtr) ⋆ region outKtPtr 1, by fperm hmr⟩
            change wpRoInd ro Γ Ψ _ _ (.call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
              (Arg.var outPubPtr, Arg.var (cPk.data + BitVec.signExtend 64 (1 : BitVec 32)),
                Arg.imm 65#64, ()) _) m2
            rw [show (1 : BitVec 32) = 1#32 from rfl, Base.bv64_signExtend_one]
            refine wpRoInd_call_memcpy_frame hCpy hptLen (by decide) (by fperm hm2Exp) hfbPt2W
              fun m3 hm3 _ => ?_
            obtain ⟨oldKt, hm3Kt⟩ := region_to_cell8 (by fperm hm3 : (region outKtPtr 1 ⋆ _) m3)
            obtain ⟨hsKt, hm4⟩ := store_cell (t := i8)
              (BitVec.setWidth 8 (2 : BitVec 32)) (by decide) hm3Kt
            refine ⟨hsKt, ?_⟩
            change (cell8 outKtPtr 2#8 ⋆ _) _ at hm4
            exact hdCurve (1#32, ()) _
              (Eq (cA2.At pAlg) ⋆ Eq (cPk.At pPk) ⋆ S ⋆
                (Eq (cbs.At spkiPtr) ⋆ cell8 outKtPtr 2#8 ⋆ Eq (pt65.At outPubPtr) ⋆ R))
              (by dsimp only [Arg.val]; fperm hm4) fun m' hm' =>
                hUnwOk cA2 pt65 m' hptLen (by simp [hSome, hIsP256, hptLen, hValid]) hm'
      · rw [ite_eq_right hIsP256]; refine wpRoInd_jnz_ne0_0 ?_
        have rC := cbs_At_to_region (p := pCurve) (by fperm hm2)
        exact hdCurve (0#32, ()) m2 (Eq (cA2.At pAlg) ⋆ Eq (cPk.At pPk) ⋆ S ⋆ Eq m)
          (by fperm rC) fun m' hm' => hUnwFail cA2 m' hm' (by simp [hSome, hIsP256])

/-- Canonical FrameCalc V2.9 WP proof for `asym_parse_spki_mixed`. -/
public theorem asym_parse_spki_mixed_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hRo : WebPkiRo ro)
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hOid : Γ.Has "asym_oid_eq_bytes" (asymOidEqBytesSpec ro))
    (hPt : Γ.Has "asym_check_p256_sec1_point" (asymCheckP256Sec1PointSpec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) :
    ∀ a m Q X, asymParseSpkiMixedSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ asym_parse_spki_mixed_body a m Q X := by
  rintro ⟨spkiPtr, outKtPtr, outPubPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd asym_parse_spki_mixed_body
  dsimp only [asymParseSpkiMixedSpec] at hspec
  by_cases hs0 : spkiPtr = 0#64
  · subst hs0; rw [ite_eq_left (Or.inl rfl)] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hs0 ?_
  by_cases hk0 : outKtPtr = 0#64
  · subst hk0; rw [ite_eq_left (Or.inr (Or.inl rfl))] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hk0 ?_
  by_cases hp0 : outPubPtr = 0#64
  · subst hp0; rw [ite_eq_left (Or.inr (Or.inr rfl))] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hp0 ?_
  rw [ite_eq_right (by intro h; rcases h with h | h | h
                       · exact hs0 h
                       · exact hk0 h
                       · exact hp0 h)] at hspec
  obtain ⟨hNull, hDisj, cbs, R, hm0, hBody⟩ := hspec
  refine wpRoInd_sa_cbs_copy (by fperm hm0 : (Eq (cbs.At spkiPtr) ⋆ _) m)
    fun pSpki m1 hm1 hDisj1 hNull1 dSpki hdSpki => ?_
  obtain ⟨hNull1', hpSpkiNe⟩ := hNull1 hNull
  refine wpRoInd_sa_cbs_zero hm1 fun pAlg m2 hm2 hDisj2 hNull2 dAlg hdAlg => ?_
  obtain ⟨hNull2', hpAlgNe⟩ := hNull2 hNull1'
  refine wpRoInd_sa_cbs_zero hm2 fun pPk m3 hm3 hDisj3 hNull3 dPk hdPk => ?_
  obtain ⟨hNull3', hpPkNe⟩ := hNull3 hNull2'
  have hDisj3All : m.inter ro.mem = ∅ → m3.inter ro.mem = ∅ :=
    fun hd => hDisj3 (hDisj2 (hDisj1 hd))
  have hDisj3' : m3.inter ro.mem = ∅ := hDisj3All hDisj
  have hUnw3 : ∀ (rc : BitVec 32) (P : Mem 64 → Prop) (m_out : Mem 64),
      (P ⋆ region pSpki 16 ⋆ region pAlg 16 ⋆ region pPk 16) m_out →
      (∀ m', P m' → Q (rc, ()) m') → dPk (rc, ()) m_out := fun rc P m_out hmOut hQP =>
    hdPk (rc, ()) m_out (P ⋆ region pSpki 16 ⋆ region pAlg 16) (by fperm hmOut) fun _ h1 =>
      hdAlg (rc, ()) _ (P ⋆ region pSpki 16) (by fperm h1) fun _ h2 =>
        hdSpki (rc, ()) _ P h2 hQP
  by_cases hd0 : cbs.data = 0#64
  · rw [ite_eq_left hd0] at hBody
    refine wpRoInd_call_has hDer (fun r m' => r.1 = 0#32 ∧ m' = m3) ?_ ?_
    · dsimp only [bsslDerGetTlv24Spec, vals, Arg.val, lift1, i32, i8]
      rw [ite_eq_right (by intro h; rcases h with h | h; exact hpSpkiNe h; exact hpAlgNe h)]
      refine ⟨cbs, region pPk 16 ⋆ region pAlg 16 ⋆ Eq m, by fperm hm3, ?_⟩
      rw [ite_eq_left hd0]; exact ⟨rfl, rfl⟩
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr; subst m'
      refine wpRoInd_jnz_ne0_0 ?_
      have rSp := cbs_At_to_region (p := pSpki) (by fperm hm3)
      exact hUnw3 0#32 (Eq m) m3 (by fperm rSp) fun _ heq => heq ▸ hBody
  rw [ite_eq_right hd0] at hBody
  obtain ⟨bs, hbsLen, hNoWrap, hfb0, hMatch⟩ := hBody
  have hTag30 : UInt8.ofBitVec ((48 : BitVec 32).setWidth 8) = 0x30 := rfl
  have hTag03 : UInt8.ofBitVec ((3 : BitVec 32).setWidth 8) = 0x03 := rfl
  have hTag06 : UInt8.ofBitVec ((6 : BitVec 32).setWidth 8) = 0x06 := rfl
  have hfb3R : WebPkiFrameBytesReadable ro m3 R cbs.data bs :=
    frameBytesReadable_ro_inter hfb0 hDisj3All
  have hfb3W : WebPkiFrameBytesReadable ro m3 (region pPk 16 ⋆ Eq m) cbs.data bs :=
    frameBytesReadable_weaken_R hfb3R fun mr hmr => by
      have h1 := sep_subst_eq_l (by fperm hmr) hm0
      exact ⟨region pPk 16 ⋆ Eq (cbs.At spkiPtr) ⋆ region outKtPtr 1 ⋆ region outPubPtr 65,
        by fperm h1⟩
  refine wpRoInd_call_der24_u32_jnz (R := region pPk 16 ⋆ Eq m)
    hDer hpSpkiNe hpAlgNe hd0 hbsLen (by fperm hm3) hfb3W ?_ ?_
  · intro hNone0; rw [hTag30] at hNone0
    have hP : parseSpkiMixed bs = none := by unfold parseSpkiMixed; simp [hNone0]
    rw [hP] at hMatch
    have rSp := cbs_At_to_region (p := pSpki) (by fperm hm3)
    exact hUnw3 0#32 (Eq m) m3 (by fperm rSp) fun _ heq => heq ▸ hMatch
  · intro algBs spki1 m4 hSome0 _ hSum0 _ _ hm4 hdom4 hfbSpki1_4 _
    rw [hTag30] at hSome0
    have hNull4 : webPkiNullReserved ro m4 := nullReserved_of_same_dom hdom4 hNull3'
    have hDisj4 : m4.inter ro.mem = ∅ := mem_inter_ro_of_same_dom hdom4 hDisj3'
    let hdr0 := bs.length - (algBs.length + spki1.length)
    let algPtr := cbs.data + BitVec.ofNat 64 hdr0
    let spki1Ptr := algPtr + BitVec.ofNat 64 algBs.length
    have hSpki1PtrNe : spki1Ptr ≠ 0#64 := by
      have hEq : spki1Ptr = cbs.data + BitVec.ofNat 64 (hdr0 + algBs.length) := by
        simp only [spki1Ptr, algPtr, BitVec.ofNat_add, BitVec.add_assoc]
      rw [hEq]; exact ptr_add_ne_zero hd0 hNoWrap (by omega)
    have hSpki1Len : spki1.length = (BitVec.ofNat 64 spki1.length).toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := cbs.len.isLt; omega)]
    have hAlgSl : algBs = (bs.drop hdr0).take algBs.length := (derGetTlv24_some_slice hSome0).2.2.1
    have hSpki1Sl : spki1 = (bs.drop (hdr0 + algBs.length)).take spki1.length := by
      have h1 := (derGetTlv24_some_slice hSome0).2.2.2
      rw [List.take_of_length_le (by simp; omega)]; exact h1
    have hfb4R : WebPkiFrameBytesReadable ro m4 R cbs.data bs :=
      frameBytesReadable_ro_inter hfb3R (mem_inter_ro_of_same_dom hdom4)
    have hfbSpki1_4R : WebPkiFrameBytesReadable ro m4 R spki1Ptr spki1 := by
      have h1 := frameBytesReadable_slice hfb4R
        (off := hdr0 + algBs.length) (len := spki1.length) (by omega) (by omega)
      have hOff : cbs.data + BitVec.ofNat 64 (hdr0 + algBs.length) = spki1Ptr := by
        simp only [spki1Ptr, algPtr, BitVec.ofNat_add, BitVec.add_assoc]
      rw [hOff, ← hSpki1Sl] at h1; exact h1
    let cAlg0 : CBS := ⟨algPtr, BitVec.ofNat 64 algBs.length⟩
    have hfbSpki1_4W : WebPkiFrameBytesReadable ro m4 (Eq (cAlg0.At pAlg) ⋆ Eq m) spki1Ptr spki1 :=
      frameBytesReadable_weaken_R hfbSpki1_4R fun mr hmr => by
        have h1 := sep_subst_eq_l (by fperm hmr) hm0
        exact ⟨Eq (cAlg0.At pAlg) ⋆ Eq (cbs.At spkiPtr) ⋆ region outKtPtr 1 ⋆ region outPubPtr 65,
          by fperm h1⟩
    refine wpRoInd_call_der24_u32_jnz (R := Eq (cAlg0.At pAlg) ⋆ Eq m)
      hDer hpSpkiNe hpPkNe hSpki1PtrNe hSpki1Len (by fperm hm4) hfbSpki1_4W ?_ ?_
    · intro hNone1; rw [hTag03] at hNone1
      have hP : parseSpkiMixed bs = none := by unfold parseSpkiMixed; simp [hSome0, hNone1]
      rw [hP] at hMatch
      have rSp := cbs_At_to_region (p := pSpki) (by fperm hm4)
      have rAl := cbs_At_to_region (p := pAlg) (by fperm rSp)
      exact hUnw3 0#32 (Eq m) m4 (by fperm rAl) fun _ heq => heq ▸ hMatch
    · intro pkBits rem1 m5 hSome1 _ hSum1 _ _ hm5 hdom5 _ _
      rw [hTag03] at hSome1
      have hNull5 : webPkiNullReserved ro m5 := nullReserved_of_same_dom hdom5 hNull4
      have hDisj5 : m5.inter ro.mem = ∅ := mem_inter_ro_of_same_dom hdom5 hDisj4
      refine ⟨BitVec.ofNat 64 rem1.length, load_cbs_len_ro (p := pSpki) (by fperm hm5), ?_⟩
      have hRem1Lt : rem1.length < 2 ^ 64 := by have := cbs.len.isLt; omega
      cases rem1 with
      | cons r1 rs1 =>
        have hNe0 : (BitVec.ofNat 64 (r1 :: rs1).length != 0#64) = true := by
          rw [bne_iff_ne]; intro heq
          have h0 := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRem1Lt] at h0; simp at h0
        have hP : parseSpkiMixed bs = none := by unfold parseSpkiMixed; simp [hSome0, hSome1]
        rw [hP] at hMatch
        refine ⟨fun _ => ?_, fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
        have rSp := cbs_At_to_region (p := pSpki) (by fperm hm5)
        have rAl := cbs_At_to_region (p := pAlg) (by fperm rSp)
        have rPk := cbs_At_to_region (p := pPk) (by fperm rAl)
        exact hUnw3 0#32 (Eq m) m5 (by fperm rPk) fun _ heq => heq ▸ hMatch
      | nil =>
        refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
        refine wpRoInd_sa_cbs_zero hm5 fun pOid m6 hm6 hDisj6 hNull6 dOid hdOid => ?_
        obtain ⟨hNull6', hpOidNe⟩ := hNull6 hNull5
        have hDisj6' : m6.inter ro.mem = ∅ := hDisj6 hDisj5
        let hdr1 := spki1.length - (pkBits.length + ([] : List UInt8).length)
        let pkPtr := spki1Ptr + BitVec.ofNat 64 hdr1
        let cSpki5 : CBS := ⟨spki1Ptr + BitVec.ofNat 64 hdr1 + BitVec.ofNat 64 pkBits.length,
          BitVec.ofNat 64 ([] : List UInt8).length⟩
        let cPk5 : CBS := ⟨pkPtr, BitVec.ofNat 64 pkBits.length⟩
        have hAlgPtrNe : algPtr ≠ 0#64 := ptr_add_ne_zero hd0 hNoWrap (by omega)
        have hAlgLen : algBs.length = (BitVec.ofNat 64 algBs.length).toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := cbs.len.isLt; omega)]
        have hfb6R : WebPkiFrameBytesReadable ro m6 R cbs.data bs :=
          frameBytesReadable_ro_inter hfb4R fun hd => hDisj6 (mem_inter_ro_of_same_dom hdom5 hd)
        have hfbAlg6R : WebPkiFrameBytesReadable ro m6 R algPtr algBs := by
          have h1 := frameBytesReadable_slice hfb6R (off := hdr0) (len := algBs.length)
            (by omega) (by omega)
          exact hAlgSl.symm ▸ h1
        have hfbAlg6W : WebPkiFrameBytesReadable ro m6
            (Eq (cSpki5.At pSpki) ⋆ Eq (cPk5.At pPk) ⋆ Eq m) algPtr algBs :=
          frameBytesReadable_weaken_R hfbAlg6R fun mr hmr => by
            have h1 := sep_subst_eq_l (by fperm hmr) hm0
            exact ⟨Eq (cSpki5.At pSpki) ⋆ Eq (cPk5.At pPk) ⋆ Eq (cbs.At spkiPtr) ⋆
              region outKtPtr 1 ⋆ region outPubPtr 65, by fperm h1⟩
        refine wpRoInd_call_der24_u32_jnz (R := Eq (cSpki5.At pSpki) ⋆ Eq (cPk5.At pPk) ⋆ Eq m)
          hDer hpAlgNe hpOidNe hAlgPtrNe hAlgLen (by fperm hm6) hfbAlg6W ?_ ?_
        · intro hNone2; rw [hTag06] at hNone2
          have hP : parseSpkiMixed bs = none := by
            unfold parseSpkiMixed; simp [hSome0, hSome1, hNone2]
          rw [hP] at hMatch
          exact hdOid (0#32, ()) m6
            (Eq (cSpki5.At pSpki) ⋆ Eq (cAlg0.At pAlg) ⋆ Eq (cPk5.At pPk) ⋆ Eq m) (by fperm hm6)
            fun m' hm' => by
              have rSp := cbs_At_to_region (p := pSpki) (by fperm hm')
              have rAl := cbs_At_to_region (p := pAlg) (by fperm rSp)
              have rPk := cbs_At_to_region (p := pPk) (by fperm rAl)
              exact hUnw3 0#32 (Eq m) m' (by fperm rPk) fun _ heq => heq ▸ hMatch
        · intro algOid algRest m7 hSome2 _ hSum2 _ _ hm7 hdom7 _ hfbOid7
          rw [hTag06] at hSome2
          have hNull7 : webPkiNullReserved ro m7 := nullReserved_of_same_dom hdom7 hNull6'
          have hDisj7 : m7.inter ro.mem = ∅ := mem_inter_ro_of_same_dom hdom7 hDisj6'
          let hdr2 := algBs.length - (algOid.length + algRest.length)
          let cAlg7 : CBS := ⟨algPtr + BitVec.ofNat 64 hdr2 + BitVec.ofNat 64 algOid.length,
            BitVec.ofNat 64 algRest.length⟩
          let cOid7 : CBS := ⟨algPtr + BitVec.ofNat 64 hdr2, BitVec.ofNat 64 algOid.length⟩
          have hOidLen : algOid.length = (BitVec.ofNat 64 algOid.length).toNat := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := cbs.len.isLt; omega)]
          have hOidBr : BytesReadable ro m7 (algPtr + BitVec.ofNat 64 hdr2) algOid :=
            webPkiFrameBytesReadable_to_bytesReadable (by fperm hm7) hfbOid7
          have hfb7R : WebPkiFrameBytesReadable ro m7 R cbs.data bs :=
            frameBytesReadable_ro_inter hfb6R (mem_inter_ro_of_same_dom hdom7)
          have hPkSl : pkBits = (bs.drop (hdr0 + algBs.length + hdr1)).take pkBits.length := by
            calc pkBits = (spki1.drop hdr1).take pkBits.length :=
                  (derGetTlv24_some_slice hSome1).2.2.1
              _ = (((bs.drop (hdr0 + algBs.length)).take spki1.length).drop hdr1).take
                    pkBits.length := by rw [← hSpki1Sl]
              _ = (bs.drop (hdr0 + algBs.length + hdr1)).take pkBits.length :=
                slice_take_drop (by omega)
          have hfbPk7R : WebPkiFrameBytesReadable ro m7 R pkPtr pkBits := by
            have h1 := frameBytesReadable_slice hfb7R
              (off := hdr0 + algBs.length + hdr1) (len := pkBits.length) (by omega) (by omega)
            have hOff : cbs.data + BitVec.ofNat 64 (hdr0 + algBs.length + hdr1) = pkPtr := by
              simp only [pkPtr, spki1Ptr, algPtr, BitVec.ofNat_add, BitVec.add_assoc]
            rw [hOff, ← hPkSl] at h1; exact h1
          have hAlgRestSl : algRest = (bs.drop (hdr0 + hdr2 + algOid.length)).take algRest.length :=
            by
              calc algRest = algBs.drop (hdr2 + algOid.length) :=
                    (derGetTlv24_some_slice hSome2).2.2.2
                _ = ((bs.drop hdr0).take algBs.length).drop (hdr2 + algOid.length) := by
                  rw [← hAlgSl]
                _ = (bs.drop (hdr0 + (hdr2 + algOid.length))).take
                      (algBs.length - (hdr2 + algOid.length)) := by
                  rw [List.drop_take, List.drop_drop]
                _ = (bs.drop (hdr0 + hdr2 + algOid.length)).take algRest.length := by
                  rw [show hdr0 + (hdr2 + algOid.length) = hdr0 + hdr2 + algOid.length by omega,
                    show algBs.length - (hdr2 + algOid.length) = algRest.length by omega]
          have hfbAlgRest7R : WebPkiFrameBytesReadable ro m7 R cAlg7.data algRest := by
            have h1 := frameBytesReadable_slice hfb7R
              (off := hdr0 + hdr2 + algOid.length) (len := algRest.length) (by omega) (by omega)
            have hOff : cbs.data + BitVec.ofNat 64 (hdr0 + hdr2 + algOid.length) = cAlg7.data := by
              simp only [cAlg7, algPtr, BitVec.ofNat_add, BitVec.add_assoc]
            rw [hOff, ← hAlgRestSl] at h1; exact h1
          have hAdd0 : ∀ x : BitVec 64, x + BitVec.signExtend 64 (0 : BitVec 32) = x := fun x => by
            rw [show (0 : BitVec 32) = 0#32 from rfl, Base.bv64_signExtend_zero, BitVec.add_zero]
          obtain ⟨pEd, hEdAddr, _, hEdBr⟩ := webPkiRoHasBytes_readable hRo.oid_ed25519 hDisj7
          refine ⟨pEd, hEdAddr, ?_⟩
          change wpRoInd ro Γ Ψ _ _ (.call (as := [i64, i64, i64]) (bs := [i32]) "asym_oid_eq_bytes"
            (Arg.var pOid, Arg.var (pEd + BitVec.signExtend 64 (0 : BitVec 32)),
              Arg.imm 3#64, ()) _) m7
          rw [hAdd0 pEd]
          refine wpRoInd_call_oid_eq_bytes hOid hpOidNe hOidLen rfl (by fperm hm7) hOidBr hEdBr ?_
          have hAlgRestLen : algRest.length = cAlg7.len.toNat := by
            dsimp only [cAlg7]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
              have := cbs.len.isLt; omega)]
          have hPkLen7 : pkBits.length = cPk5.len.toNat := by
            dsimp only [cPk5]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
              have := cbs.len.isLt; omega)]
          by_cases hIsEd : algOid = oidEd25519
          · rw [ite_eq_left hIsEd]; refine wpRoInd_jnz_ne0_1 ?_
            refine spki_ed25519_stage (S := Eq (cSpki5.At pSpki) ⋆ Eq (cOid7.At pOid))
              hZero hCpy hm0 (by fperm hm7) hAlgRestLen hPkLen7
              (by have := cbs.len.isLt; omega) hfbPk7R ?_ ?_
            · intro m_out hmOut hBranchNone
              have hP : parseSpkiMixed bs = none := by
                simp only [parseSpkiMixed, hSome0, hSome1, hSome2, hIsEd, beq_self_eq_true,
                  ↓reduceIte]
                exact hBranchNone
              rw [hP] at hMatch
              have rO := cbs_At_to_region (p := pOid) (by fperm hmOut)
              exact hdOid (0#32, ()) m_out
                (Eq (cAlg7.At pAlg) ⋆ Eq (cPk5.At pPk) ⋆ Eq (cSpki5.At pSpki) ⋆ Eq m)
                (by fperm rO) fun m' hm' => by
                  have rSp := cbs_At_to_region (p := pSpki) (by fperm hm')
                  have rAl := cbs_At_to_region (p := pAlg) (by fperm rSp)
                  have rPk := cbs_At_to_region (p := pPk) (by fperm rAl)
                  exact hUnw3 0#32 (Eq m) m' (by fperm rPk) fun _ heq => heq ▸ hMatch
            · intro pk m_out hpkLen hBranchOk hmOut
              have hP : parseSpkiMixed bs = some (.ed25519, pk) := by
                simp only [parseSpkiMixed, hSome0, hSome1, hSome2, hIsEd, beq_self_eq_true,
                  ↓reduceIte]
                exact hBranchOk
              rw [hP] at hMatch; dsimp only [keyTypeCode] at hMatch; rw [hpkLen] at hMatch
              have rO := cbs_At_to_region (p := pOid) (by fperm hmOut)
              exact hdOid (1#32, ()) m_out
                (Eq (cAlg7.At pAlg) ⋆ Eq (cPk5.At pPk) ⋆ Eq (cSpki5.At pSpki) ⋆
                  (Eq (cbs.At spkiPtr) ⋆ cell8 outKtPtr 1#8 ⋆
                    Eq ((pk ++ List.replicate 33 0).At outPubPtr) ⋆ R))
                (by fperm rO) fun m' hm' => by
                  have rSp := cbs_At_to_region (p := pSpki) (by fperm hm')
                  have rAl := cbs_At_to_region (p := pAlg) (by fperm rSp)
                  have rPk := cbs_At_to_region (p := pPk) (by fperm rAl)
                  exact hUnw3 1#32 (Eq (cbs.At spkiPtr) ⋆ cell8 outKtPtr 1#8 ⋆
                    Eq ((pk ++ List.replicate 33 0).At outPubPtr) ⋆ R) m' (by fperm rPk) hMatch
          · rw [ite_eq_right hIsEd]; refine wpRoInd_jnz_ne0_0 ?_
            obtain ⟨pEc, hEcAddr, _, hEcBr⟩ := webPkiRoHasBytes_readable hRo.oid_ec_pubkey hDisj7
            refine ⟨pEc, hEcAddr, ?_⟩
            change wpRoInd ro Γ Ψ _ _
              (.call (as := [i64, i64, i64]) (bs := [i32]) "asym_oid_eq_bytes"
                (Arg.var pOid, Arg.var (pEc + BitVec.signExtend 64 (0 : BitVec 32)),
                  Arg.imm 7#64, ()) _) m7
            rw [hAdd0 pEc]
            refine wpRoInd_call_oid_eq_bytes hOid hpOidNe hOidLen rfl (by fperm hm7) hOidBr hEcBr
              ?_
            by_cases hIsEc : algOid = oidEcPublicKey
            · rw [ite_eq_left hIsEc]; refine wpRoInd_jnz_ne0_1 ?_
              have hcAlg7Ne : cAlg7.data ≠ 0#64 := by
                have hEq : cAlg7.data = cbs.data + BitVec.ofNat 64 (hdr0 + hdr2 + algOid.length) :=
                  by simp only [cAlg7, algPtr, BitVec.ofNat_add, BitVec.add_assoc]
                rw [hEq]; exact ptr_add_ne_zero hd0 hNoWrap (by omega)
              have hcPk5Ne : cPk5.data ≠ 0#64 := by
                have hEq : cPk5.data = cbs.data + BitVec.ofNat 64 (hdr0 + algBs.length + hdr1) :=
                  by simp only [cPk5, pkPtr, spki1Ptr, algPtr, BitVec.ofNat_add, BitVec.add_assoc]
                rw [hEq]; exact ptr_add_ne_zero hd0 hNoWrap (by omega)
              have hcPk5NW : cPk5.data.toNat + pkBits.length < 2 ^ 64 := by
                have hEq : cPk5.data = cbs.data + BitVec.ofNat 64 (hdr0 + algBs.length + hdr1) :=
                  by simp only [cPk5, pkPtr, spki1Ptr, algPtr, BitVec.ofNat_add, BitVec.add_assoc]
                rw [hEq]; exact ptr_add_no_wrap hNoWrap (by omega)
              refine spki_p256_stage (S := Eq (cSpki5.At pSpki) ⋆ Eq (cOid7.At pOid))
                hRo hDer hOid hPt hCpy hNull7 hDisj7 hpAlgNe hcAlg7Ne hcPk5Ne hcPk5NW
                hm0 (by fperm hm7) hAlgRestLen hPkLen7 hfbAlgRest7R hfbPk7R ?_ ?_
              · intro cA m_out hmOut hBranchNone
                have hP : parseSpkiMixed bs = none := by
                  simp only [parseSpkiMixed, hSome0, hSome1, hSome2, hIsEc,
                    show (oidEcPublicKey == oidEd25519) = false by decide,
                    Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                  exact hBranchNone
                rw [hP] at hMatch
                have rO := cbs_At_to_region (p := pOid) (by fperm hmOut)
                exact hdOid (0#32, ()) m_out
                  (Eq (cA.At pAlg) ⋆ Eq (cPk5.At pPk) ⋆ Eq (cSpki5.At pSpki) ⋆ Eq m)
                  (by fperm rO) fun m' hm' => by
                    have rSp := cbs_At_to_region (p := pSpki) (by fperm hm')
                    have rAl := cbs_At_to_region (p := pAlg) (by fperm rSp)
                    have rPk := cbs_At_to_region (p := pPk) (by fperm rAl)
                    exact hUnw3 0#32 (Eq m) m' (by fperm rPk) fun _ heq => heq ▸ hMatch
              · intro cA pt m_out hptLen hBranchOk hmOut
                have hP : parseSpkiMixed bs = some (.ecdsaP256, pt) := by
                  simp only [parseSpkiMixed, hSome0, hSome1, hSome2, hIsEc,
                    show (oidEcPublicKey == oidEd25519) = false by decide,
                    Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                  exact hBranchOk
                rw [hP] at hMatch; dsimp only [keyTypeCode] at hMatch; rw [hptLen] at hMatch
                simp only [Nat.sub_self, List.replicate_zero, List.append_nil] at hMatch
                have rO := cbs_At_to_region (p := pOid) (by fperm hmOut)
                exact hdOid (1#32, ()) m_out
                  (Eq (cA.At pAlg) ⋆ Eq (cPk5.At pPk) ⋆ Eq (cSpki5.At pSpki) ⋆
                    (Eq (cbs.At spkiPtr) ⋆ cell8 outKtPtr 2#8 ⋆ Eq (pt.At outPubPtr) ⋆ R))
                  (by fperm rO) fun m' hm' => by
                    have rSp := cbs_At_to_region (p := pSpki) (by fperm hm')
                    have rAl := cbs_At_to_region (p := pAlg) (by fperm rSp)
                    have rPk := cbs_At_to_region (p := pPk) (by fperm rAl)
                    exact hUnw3 1#32 (Eq (cbs.At spkiPtr) ⋆ cell8 outKtPtr 2#8 ⋆
                      Eq (pt.At outPubPtr) ⋆ R) m' (by fperm rPk) hMatch
            · rw [ite_eq_right hIsEc]; refine wpRoInd_jnz_ne0_0 ?_
              have hP : parseSpkiMixed bs = none := by
                simp only [parseSpkiMixed, hSome0, hSome1, hSome2,
                  beq_eq_false_iff_ne.mpr hIsEd, beq_eq_false_iff_ne.mpr hIsEc,
                  Bool.false_eq_true, ↓reduceIte]
              rw [hP] at hMatch
              have rO := cbs_At_to_region (p := pOid) (by fperm hm7)
              exact hdOid (0#32, ()) m7
                (Eq (cAlg7.At pAlg) ⋆ Eq (cPk5.At pPk) ⋆ Eq (cSpki5.At pSpki) ⋆ Eq m)
                (by fperm rO) fun m' hm' => by
                  have rSp := cbs_At_to_region (p := pSpki) (by fperm hm')
                  have rAl := cbs_At_to_region (p := pAlg) (by fperm rSp)
                  have rPk := cbs_At_to_region (p := pPk) (by fperm rAl)
                  exact hUnw3 0#32 (Eq m) m' (by fperm rPk) fun _ heq => heq ▸ hMatch

#assert_std3 asym_parse_spki_mixed_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
