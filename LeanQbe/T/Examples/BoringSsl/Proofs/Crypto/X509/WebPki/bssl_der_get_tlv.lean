/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof for `bssl_der_get_tlv` (Upgraded `0x83` 24-Bit DER, `M7B-CAP-3`)

Proves `bssl_der_get_tlv_wp` against `bsslDerGetTlv24Spec ro` (`BytesReadable` RAM/`.rodata`,
uninitialized `region outPtr 16`, exact `Ref.WebPki.derGetTlv24` with canonical `0x83` lengths
`65536..16777215`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.WebPki
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

private theorem bv_se4 : BitVec.signExtend 64 (4 : BitVec 32) = 4#64 := by decide

private theorem bv_u24be_or_shl64 (b2 b1 b0 : UInt8) :
    ((BitVec.setWidth 64 b2.toBitVec <<< 16) ||| (BitVec.setWidth 64 b1.toBitVec <<< 8)) |||
      BitVec.setWidth 64 b0.toBitVec =
      BitVec.ofNat 64 (b2.toNat * 65536 + b1.toNat * 256 + b0.toNat) := by
  have hb2 := b2.toNat_lt; have hb1 := b1.toNat_lt; have hb0 := b0.toNat_lt
  have h1 : BitVec.setWidth 64 b1.toBitVec <<< 8 ||| BitVec.setWidth 64 b0.toBitVec =
      BitVec.ofNat 64 (b1.toNat * 256 + b0.toNat) := bv_u16be_or_shl64 b1 b0
  rw [BitVec.or_assoc, h1]
  apply BitVec.eq_of_toNat_eq
  have hsh2 : (BitVec.setWidth 64 b2.toBitVec <<< 16).toNat = b2.toNat * 65536 := by
    simp only [BitVec.toNat_shiftLeft, Base.bv_zext_toNat (m := 8) (n := 64) (by decide),
      UInt8.toNat_toBitVec, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : b2.toNat * 2 ^ 16 < 2 ^ 64)]
  have hlo : (BitVec.ofNat 64 (b1.toNat * 256 + b0.toNat)).toNat = b1.toNat * 256 + b0.toNat := by
    simp [Nat.mod_eq_of_lt (by omega : b1.toNat * 256 + b0.toNat < 2 ^ 64)]
  have hlor : (b2.toNat * 65536) ||| (b1.toNat * 256 + b0.toNat) =
      b2.toNat * 65536 + (b1.toNat * 256 + b0.toNat) := by
    rw [show b2.toNat * 65536 = b2.toNat <<< 16 by rw [Nat.shiftLeft_eq],
      ← Nat.shiftLeft_add_eq_or_of_lt (by omega : b1.toNat * 256 + b0.toNat < 2 ^ 16)]
  simp only [BitVec.toNat_or, hsh2, hlo, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : b2.toNat * 65536 + b1.toNat * 256 + b0.toNat < 2 ^ 64), hlor]
  omega

/-- Canonical FrameCalc V2.9 WP proof for `bssl_der_get_tlv` (`0x83` 24-bit `derGetTlv24`). -/
public theorem bssl_der_get_tlv_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslDerGetTlv24Spec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_der_get_tlv_body a m Q X := by
  rintro ⟨cbsPtr, expTagBv, outPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_der_get_tlv_body
  dsimp only [bsslDerGetTlv24Spec] at hspec
  let expTag : UInt8 := UInt8.ofBitVec expTagBv
  have hExpBv : expTag.toBitVec = expTagBv := rfl
  by_cases hc0 : cbsPtr = 0#64
  · subst hc0; rw [ite_eq_left (Or.inl rfl)] at hspec
    exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hc0 ?_
  by_cases ho0 : outPtr = 0#64
  · subst ho0; rw [ite_eq_left (Or.inr rfl)] at hspec
    exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne ho0 ?_
  rw [ite_eq_right (by intro h; rcases h with h | h; exact hc0 h; exact ho0 h)] at hspec
  obtain ⟨cbs, R0, hmCbs0, hBody⟩ := hspec
  have hLdData : loadVal (roLoadMem ro.mem m) i64 cbsPtr = some cbs.data :=
    load_cbs_data_ro hmCbs0
  have hLdLen : loadVal (roLoadMem ro.mem m) i64 (cbsPtr + 8#64) = some cbs.len :=
    load_cbs_len_ro hmCbs0
  refine ⟨cbs.data, hLdData, ?_⟩
  by_cases hd0 : cbs.data = 0#64
  · rw [ite_eq_left hd0] at hBody; rw [hd0]; exact wpRoInd_jnz_eq0_zero hBody
  refine wpRoInd_jnz_eq0_ne hd0 ?_
  rw [ite_eq_right hd0] at hBody
  obtain ⟨bs, hbsLen, hbsMem, hMatch⟩ := hBody
  have hbsFit : bs.length < 2 ^ 64 := hbsLen ▸ cbs.len.isLt
  have hLdByte : ∀ (i : Nat) (hi : i < bs.length),
      loadVal (roLoadMem ro.mem m) i8 (cbs.data + BitVec.ofNat 64 i) = some (bs[i]'hi).toBitVec :=
    fun i hi => load_byte_of_bytesReadable hbsMem hi hbsFit
  refine ⟨cbs.len, hLdLen, ?_⟩
  by_cases hlt2 : bs.length < 2
  · have hNone : derGetTlv24 bs expTag = none := by
      rcases bs with _ | ⟨_, _ | ⟨_, _⟩⟩
      · rfl
      · rfl
      · simp at hlt2; omega
    rw [hNone] at hMatch
    have hBvLt : cbs.len.ult 2#64 = true := by
      simp only [BitVec.ult, show (2#64 : BitVec 64).toNat = 2 from rfl, decide_eq_true_eq]; omega
    exact ⟨fun _ => hMatch, fun hf => absurd (hBvLt.symm.trans hf) (by decide)⟩
  rcases bs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
  · simp at hlt2
  · simp at hlt2
  have hBvGe2 : cbs.len.ult 2#64 = false := by
    simp only [BitVec.ult, show (2#64 : BitVec 64).toNat = 2 from rfl, decide_eq_false_iff_not]
    simp only [List.length_cons] at hbsLen; omega
  refine ⟨fun ht => absurd (hBvGe2.symm.trans ht) (by decide), fun _ => ?_⟩
  refine ⟨cbs.data, hLdData, ?_⟩
  have hb0 := hLdByte 0 (by simp)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hb0
  refine ⟨b0.toBitVec, by
    dsimp only [Arg.val, lift2, i64]
    rw [show (0 : BitVec 32) = 0#32 from rfl, Base.bv64_signExtend_zero, BitVec.add_zero]
    exact hb0, ?_⟩
  by_cases htag : b0 ≠ expTag
  · have hNone : derGetTlv24 (b0 :: b1 :: rest) expTag = none := by simp [derGetTlv24, htag]
    rw [hNone] at hMatch
    have hNe : (BitVec.setWidth 32 b0.toBitVec != BitVec.setWidth 32 expTagBv) = true := by
      rw [bne_iff_ne, ← hExpBv]; intro heq; exact htag ((bv8_zext32_eq_iff b0 expTag).mp heq)
    exact ⟨fun _ => hMatch, fun hf => absurd (hNe.symm.trans hf) (by decide)⟩
  have htagEq : b0 = expTag := Classical.not_not.mp htag
  have hb0Bv : b0.toBitVec = expTagBv := by rw [htagEq, hExpBv]
  have hEqT : (BitVec.setWidth 32 b0.toBitVec != BitVec.setWidth 32 expTagBv) = false := by
    rw [hb0Bv]; simp
  refine ⟨fun ht => absurd (hEqT.symm.trans ht) (by decide), fun _ => ?_⟩
  refine ⟨cbs.data, hLdData, ?_⟩
  have hb1 := hLdByte 1 (by simp)
  refine ⟨b1.toBitVec, by
    dsimp only [Arg.val, lift2, i64]
    rw [show (1 : BitVec 32) = 1#32 from rfl, Base.bv64_signExtend_one]; exact hb1, ?_⟩
  let PJoin : Tup Val [i64, i64] → Mem 64 → Prop := fun (hdr, vlen, ()) mj =>
    mj = m ∧ hdr.toNat ≤ (b0 :: b1 :: rest).length ∧
    ((cbs.len.toNat - hdr.toNat < vlen.toNat ∧ derGetTlv24 (b0 :: b1 :: rest) expTag = none) ∨
     (vlen.toNat ≤ cbs.len.toNat - hdr.toNat ∧
      derGetTlv24 (b0 :: b1 :: rest) expTag =
        some (((b0 :: b1 :: rest).drop hdr.toNat).take vlen.toNat,
              (b0 :: b1 :: rest).drop (hdr.toNat + vlen.toNat))))
  refine wpRoInd_join_group PJoin ?_ ?_
  · rintro _ ⟨hdr, vlen, ⟨⟩⟩ mj ⟨hmj, hHdrLe, hCases⟩; subst mj
    dsimp only [Blocks.get, wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
      CmpOp.evalBits, i64]
    refine ⟨cbs.len, hLdLen, ?_⟩
    have hSubNat : (cbs.len - hdr).toNat = cbs.len.toNat - hdr.toNat := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    rcases hCases with ⟨hTrunc, hNone⟩ | ⟨hFitV, hSome⟩
    · rw [hNone] at hMatch
      have hUlt : (cbs.len - hdr).ult vlen = true := by
        simp only [BitVec.ult, hSubNat, decide_eq_true_eq]; exact hTrunc
      exact ⟨fun _ => hMatch, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
    · rw [hSome] at hMatch; obtain ⟨R, hmBoth, hQOk⟩ := hMatch
      obtain ⟨out0, hmOut0⟩ := region_to_cbs_At (by fperm hmBoth :
        (region outPtr 16 ⋆ (Eq (cbs.At cbsPtr) ⋆ R)) m)
      rw [cbs_At_eq_sep, cbs_At_eq_sep] at hmOut0
      have hUlt : (cbs.len - hdr).ult vlen = false := by
        simp only [BitVec.ult, hSubNat, decide_eq_false_iff_not]; omega
      refine ⟨fun ht => absurd (hUlt.symm.trans ht) (by decide), fun _ => ?_⟩
      refine ⟨cbs.data, hLdData, ?_⟩
      obtain ⟨hs1, hm1⟩ := store_cell64 (cbs.data + hdr) (by fperm hmOut0 :
        (cell64 outPtr out0.data ⋆ (cell64 (outPtr + 8#64) out0.len ⋆
          cell64 cbsPtr cbs.data ⋆ cell64 (cbsPtr + 8#64) cbs.len ⋆ R)) m)
      refine ⟨hs1, ?_⟩
      obtain ⟨hs2, hm2⟩ := store_cell64 vlen (by fperm hm1 :
        (cell64 (outPtr + 8#64) out0.len ⋆ (cell64 outPtr (cbs.data + hdr) ⋆
          cell64 cbsPtr cbs.data ⋆ cell64 (cbsPtr + 8#64) cbs.len ⋆ R)) _)
      refine ⟨hs2, ?_⟩
      have hLdData2 : loadVal (roLoadMem ro.mem _) i64 cbsPtr = some cbs.data :=
        load_cell64_ro (by fperm hm2)
      refine ⟨cbs.data, hLdData2, ?_⟩
      obtain ⟨hs3, hm3⟩ := store_cell64 (cbs.data + hdr + vlen) (by fperm hm2 :
        (cell64 cbsPtr cbs.data ⋆ (cell64 (cbsPtr + 8#64) cbs.len ⋆
          cell64 outPtr (cbs.data + hdr) ⋆ cell64 (outPtr + 8#64) vlen ⋆ R)) _)
      refine ⟨hs3, ?_⟩
      have hLdLen3 : loadVal (roLoadMem ro.mem _) i64 (cbsPtr + 8#64) = some cbs.len :=
        load_cell64_ro (by fperm hm3)
      refine ⟨cbs.len, hLdLen3, ?_⟩
      obtain ⟨hs4, hm4⟩ := store_cell64 (cbs.len - (hdr + vlen)) (by fperm hm3 :
        (cell64 (cbsPtr + 8#64) cbs.len ⋆ (cell64 cbsPtr (cbs.data + hdr + vlen) ⋆
          cell64 outPtr (cbs.data + hdr) ⋆ cell64 (outPtr + 8#64) vlen ⋆ R)) _)
      refine ⟨hs4, ?_⟩
      let val := ((b0 :: b1 :: rest).drop hdr.toNat).take vlen.toNat
      let rem := (b0 :: b1 :: rest).drop (hdr.toNat + vlen.toNat)
      have hValL : val.length = vlen.toNat := by
        dsimp only [val]; rw [List.length_take, List.length_drop]; omega
      have hRemL : rem.length = cbs.len.toNat - (hdr.toNat + vlen.toNat) := by
        dsimp only [rem]; rw [List.length_drop]; omega
      have hHdrEq : BitVec.ofNat 64 ((b0 :: b1 :: rest).length - (val.length + rem.length)) =
          hdr := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have hVlenEq : BitVec.ofNat 64 val.length = vlen := by rw [hValL]; simp
      have hRemEq : BitVec.ofNat 64 rem.length = cbs.len - (hdr + vlen) := by
        apply BitVec.eq_of_toNat_eq
        have hAddNat : (hdr + vlen).toNat = hdr.toNat + vlen.toNat := by
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by have := cbs.len.isLt; omega)]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := cbs.len.isLt; omega),
          BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hAddNat]; omega), hAddNat, hRemL]
      refine hQOk _ ?_
      dsimp only [Arg.val, lift2, i64]
      rw [cbs_At_eq_sep, cbs_At_eq_sep]
      change (cell64 cbsPtr (cbs.data + BitVec.ofNat 64 _ + BitVec.ofNat 64 val.length) ⋆
        cell64 (cbsPtr + 8#64) (BitVec.ofNat 64 rem.length) ⋆
        (cell64 outPtr (cbs.data + BitVec.ofNat 64 _) ⋆
         cell64 (outPtr + 8#64) (BitVec.ofNat 64 val.length)) ⋆ R) _
      rw [hHdrEq, hVlenEq, hRemEq]; fperm hm4
  · intro J hJ
    by_cases hShort : b1.toNat < 0x80
    · have hUlt : (BitVec.setWidth 32 b1.toBitVec).ult 128#32 = true := by
        simp only [BitVec.ult, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
          show (128#32 : BitVec 32).toNat = 128 from rfl, decide_eq_true_eq]; exact hShort
      refine ⟨fun _ => hJ (2#64, BitVec.setWidth 64 b1.toBitVec, ()) m ⟨rfl, by simp, ?_⟩,
        fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
      rw [bv8_zext64_toNat]
      have h2 : (2#64 : BitVec 64).toNat = 2 := rfl
      rw [h2, show 2 + b1.toNat = b1.toNat + 2 from Nat.add_comm 2 _]
      by_cases hTr : rest.length < b1.toNat
      · left; refine ⟨by simp only [List.length_cons] at hbsLen; omega,
          by simp [derGetTlv24, htagEq, hShort, hTr]⟩
      · right; refine ⟨by simp only [List.length_cons] at hbsLen; omega,
          by simp [derGetTlv24, htagEq, hShort, hTr]⟩
    · have hUlt : (BitVec.setWidth 32 b1.toBitVec).ult 128#32 = false := by
        simp only [BitVec.ult, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
          show (128#32 : BitVec 32).toNat = 128 from rfl, decide_eq_false_iff_not]; exact hShort
      refine ⟨fun ht => absurd (hUlt.symm.trans ht) (by decide), fun _ => ?_⟩
      refine wpRoInd_join_group PJoin (fun _ xs mj hP => hJ xs mj hP) fun J1 hJ1 => ?_
      dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
        CmpOp.evalBits, i8, i32, i64]
      by_cases h81 : b1 = 0x81
      · subst h81
        refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
        refine ⟨cbs.len, hLdLen, ?_⟩
        rcases rest with _ | ⟨l1, body⟩
        · have hLt3 : cbs.len.ult 3#64 = true := by
            simp only [List.length_cons, List.length_nil] at hbsLen
            simp only [BitVec.ult, show (3#64 : BitVec 64).toNat = 3 from rfl, decide_eq_true_eq]
            omega
          have hNone : derGetTlv24 [b0, 0x81] expTag = none := by simp [derGetTlv24, htagEq]
          rw [hNone] at hMatch
          exact ⟨fun _ => hMatch, fun hf => absurd (hLt3.symm.trans hf) (by decide)⟩
        · have hGe3 : cbs.len.ult 3#64 = false := by
            simp only [List.length_cons] at hbsLen
            simp only [BitVec.ult, show (3#64 : BitVec 64).toNat = 3 from rfl,
              decide_eq_false_iff_not]; omega
          refine ⟨fun ht => absurd (hGe3.symm.trans ht) (by decide), fun _ => ?_⟩
          refine ⟨cbs.data, hLdData, ?_⟩; rw [Base.bv64_signExtend_two]
          refine ⟨l1.toBitVec, hLdByte 2 (by simp), ?_⟩
          by_cases hNonMin : l1.toNat < 0x80
          · have hLt80 : (BitVec.setWidth 32 l1.toBitVec).ult 128#32 = true := by
              simp only [BitVec.ult, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
                show (128#32 : BitVec 32).toNat = 128 from rfl, decide_eq_true_eq]; exact hNonMin
            have hNone : derGetTlv24 (b0 :: 0x81 :: l1 :: body) expTag = none := by
              simp [derGetTlv24, htagEq, hNonMin]
            rw [hNone] at hMatch
            exact ⟨fun _ => hMatch, fun hf => absurd (hLt80.symm.trans hf) (by decide)⟩
          · have hGe80 : (BitVec.setWidth 32 l1.toBitVec).ult 128#32 = false := by
              simp only [BitVec.ult, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
                show (128#32 : BitVec 32).toNat = 128 from rfl, decide_eq_false_iff_not]
              exact hNonMin
            refine ⟨fun ht => absurd (hGe80.symm.trans ht) (by decide), fun _ => ?_⟩
            refine ⟨cbs.data, hLdData, l1.toBitVec, hLdByte 2 (by simp), ?_⟩
            refine hJ1 (3#64, BitVec.setWidth 64 l1.toBitVec, ()) m ⟨rfl, by simp, ?_⟩
            rw [bv8_zext64_toNat]
            have h3 : (3#64 : BitVec 64).toNat = 3 := rfl
            rw [h3, show 3 + l1.toNat = l1.toNat + 3 from Nat.add_comm 3 _]
            by_cases hTr : body.length < l1.toNat
            · left; refine ⟨by simp only [List.length_cons] at hbsLen; omega,
                by simp [derGetTlv24, htagEq, hNonMin, hTr]⟩
            · right; refine ⟨by simp only [List.length_cons] at hbsLen; omega,
                by simp [derGetTlv24, htagEq, hNonMin, hTr]⟩
      · have hNe81 : (BitVec.setWidth 32 b1.toBitVec == 129#32) = false := by
          rw [beq_eq_false_iff_ne]; intro heq; exact h81 ((bv8_zext32_eq_iff b1 0x81).mp heq)
        refine ⟨fun ht => absurd (hNe81.symm.trans ht) (by decide), fun _ => ?_⟩
        rintro ⟨J2, ⟨⟩⟩ hJ2Raw
        have hJ2 : ∀ xs mj, PJoin xs mj → J2 xs mj := fun xs mj hP => hJ2Raw.1 xs mj (hJ1 xs mj hP)
        by_cases h82 : b1 = 0x82
        · subst h82
          refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
          refine ⟨cbs.len, hLdLen, ?_⟩
          rcases rest with _ | ⟨hi, _ | ⟨lo, body⟩⟩
          · have hLt4 : cbs.len.ult 4#64 = true := by
              simp only [List.length_cons, List.length_nil] at hbsLen
              simp only [BitVec.ult, show (4#64 : BitVec 64).toNat = 4 from rfl, decide_eq_true_eq]
              omega
            have hNone : derGetTlv24 [b0, 0x82] expTag = none := by simp [derGetTlv24, htagEq]
            rw [hNone] at hMatch
            exact ⟨fun _ => hMatch, fun hf => absurd (hLt4.symm.trans hf) (by decide)⟩
          · have hLt4 : cbs.len.ult 4#64 = true := by
              simp only [List.length_cons, List.length_nil] at hbsLen
              simp only [BitVec.ult, show (4#64 : BitVec 64).toNat = 4 from rfl, decide_eq_true_eq]
              omega
            have hNone : derGetTlv24 [b0, 0x82, hi] expTag = none := by simp [derGetTlv24, htagEq]
            rw [hNone] at hMatch
            exact ⟨fun _ => hMatch, fun hf => absurd (hLt4.symm.trans hf) (by decide)⟩
          · have hGe4 : cbs.len.ult 4#64 = false := by
              simp only [List.length_cons] at hbsLen
              simp only [BitVec.ult, show (4#64 : BitVec 64).toNat = 4 from rfl,
                decide_eq_false_iff_not]; omega
            refine ⟨fun ht => absurd (hGe4.symm.trans ht) (by decide), fun _ => ?_⟩
            refine ⟨cbs.data, hLdData, ?_⟩; rw [Base.bv64_signExtend_two]
            refine ⟨hi.toBitVec, hLdByte 2 (by simp), ?_⟩
            refine ⟨cbs.data, hLdData, ?_⟩; rw [bv_se3]
            refine ⟨lo.toBitVec, hLdByte 3 (by simp), ?_⟩
            have hShift8 : (BitVec.signExtend 64 (8 : BitVec 32)).toNat % 64 = 8 := by decide
            rw [show (BitVec.setWidth 64 hi.toBitVec <<<
                  ((BitVec.signExtend 64 (8 : BitVec 32)).toNat % 64) |||
                BitVec.setWidth 64 lo.toBitVec) =
                BitVec.ofNat 64 (hi.toNat * 256 + lo.toNat) by
              rw [hShift8]; exact bv_u16be_or_shl64 hi lo]
            let n := hi.toNat * 256 + lo.toNat
            have hnLt : n < 2 ^ 64 := by
              have := hi.toNat_lt; have := lo.toNat_lt; dsimp only [n]; omega
            by_cases hNonMin : n < 256
            · have hLt256 : (BitVec.ofNat 64 n).ult 256#64 = true := by
                simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt,
                  show (256#64 : BitVec 64).toNat = 256 from rfl, decide_eq_true_eq]; exact hNonMin
              have hNone : derGetTlv24 (b0 :: 0x82 :: hi :: lo :: body) expTag = none := by
                simp [derGetTlv24, htagEq, n, hNonMin]
              rw [hNone] at hMatch
              exact ⟨fun _ => hMatch, fun hf => absurd (hLt256.symm.trans hf) (by decide)⟩
            · have hGe256 : (BitVec.ofNat 64 n).ult 256#64 = false := by
                simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt,
                  show (256#64 : BitVec 64).toNat = 256 from rfl, decide_eq_false_iff_not]
                exact hNonMin
              refine ⟨fun ht => absurd (hGe256.symm.trans ht) (by decide), fun _ => ?_⟩
              refine hJ2 (4#64, BitVec.ofNat 64 n, ()) m ⟨rfl, by simp, ?_⟩
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt,
                show (4 : Nat) % 2 ^ 64 = 4 from rfl]
              rw [Nat.add_comm 4 n]
              by_cases hTr : body.length < n
              · left; refine ⟨by simp only [List.length_cons] at hbsLen; omega,
                  by simp [derGetTlv24, htagEq, n, hNonMin, hTr]⟩
              · right; refine ⟨by simp only [List.length_cons] at hbsLen; omega,
                  by simp [derGetTlv24, htagEq, n, hNonMin, hTr]⟩
        · have hNe82 : (BitVec.setWidth 32 b1.toBitVec == 130#32) = false := by
            rw [beq_eq_false_iff_ne]; intro heq; exact h82 ((bv8_zext32_eq_iff b1 0x82).mp heq)
          refine ⟨fun ht => absurd (hNe82.symm.trans ht) (by decide), fun _ => ?_⟩
          by_cases h83 : b1 = 0x83
          · subst h83
            refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
            refine ⟨cbs.len, hLdLen, ?_⟩
            rcases rest with _ | ⟨x2, _ | ⟨x1, _ | ⟨x0, body⟩⟩⟩
            · have hLt5 : cbs.len.ult 5#64 = true := by
                simp only [List.length_cons, List.length_nil] at hbsLen
                simp only [BitVec.ult, show (5#64 : BitVec 64).toNat = 5 from rfl,
                  decide_eq_true_eq]; omega
              have hNone : derGetTlv24 [b0, 0x83] expTag = none := by simp [derGetTlv24, htagEq]
              rw [hNone] at hMatch
              exact ⟨fun _ => hMatch, fun hf => absurd (hLt5.symm.trans hf) (by decide)⟩
            · have hLt5 : cbs.len.ult 5#64 = true := by
                simp only [List.length_cons, List.length_nil] at hbsLen
                simp only [BitVec.ult, show (5#64 : BitVec 64).toNat = 5 from rfl,
                  decide_eq_true_eq]; omega
              have hNone : derGetTlv24 [b0, 0x83, x2] expTag = none := by
                simp [derGetTlv24, htagEq]
              rw [hNone] at hMatch
              exact ⟨fun _ => hMatch, fun hf => absurd (hLt5.symm.trans hf) (by decide)⟩
            · have hLt5 : cbs.len.ult 5#64 = true := by
                simp only [List.length_cons, List.length_nil] at hbsLen
                simp only [BitVec.ult, show (5#64 : BitVec 64).toNat = 5 from rfl,
                  decide_eq_true_eq]; omega
              have hNone : derGetTlv24 [b0, 0x83, x2, x1] expTag = none := by
                simp [derGetTlv24, htagEq]
              rw [hNone] at hMatch
              exact ⟨fun _ => hMatch, fun hf => absurd (hLt5.symm.trans hf) (by decide)⟩
            · have hGe5 : cbs.len.ult 5#64 = false := by
                simp only [List.length_cons] at hbsLen
                simp only [BitVec.ult, show (5#64 : BitVec 64).toNat = 5 from rfl,
                  decide_eq_false_iff_not]; omega
              refine ⟨fun ht => absurd (hGe5.symm.trans ht) (by decide), fun _ => ?_⟩
              refine ⟨cbs.data, hLdData, ?_⟩; rw [Base.bv64_signExtend_two]
              refine ⟨x2.toBitVec, hLdByte 2 (by simp), ?_⟩
              refine ⟨cbs.data, hLdData, ?_⟩; rw [bv_se3]
              refine ⟨x1.toBitVec, hLdByte 3 (by simp), ?_⟩
              refine ⟨cbs.data, hLdData, ?_⟩; rw [bv_se4]
              refine ⟨x0.toBitVec, hLdByte 4 (by simp), ?_⟩
              have hShift16 : (BitVec.signExtend 64 (16 : BitVec 32)).toNat % 64 = 16 := by decide
              have hShift8 : (BitVec.signExtend 64 (8 : BitVec 32)).toNat % 64 = 8 := by decide
              rw [hShift16, hShift8, bv_u24be_or_shl64 x2 x1 x0]
              let n := x2.toNat * 65536 + x1.toNat * 256 + x0.toNat
              have hnLt : n < 2 ^ 64 := by
                have := x2.toNat_lt; have := x1.toNat_lt; have := x0.toNat_lt; dsimp only [n]; omega
              by_cases hNonMin : n < 65536
              · have hLt65k : (BitVec.ofNat 64 n).ult 65536#64 = true := by
                  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt,
                    show (65536#64 : BitVec 64).toNat = 65536 from rfl, decide_eq_true_eq]
                  exact hNonMin
                have hNone : derGetTlv24 (b0 :: 0x83 :: x2 :: x1 :: x0 :: body) expTag = none := by
                  simp [derGetTlv24, htagEq, n, hNonMin]
                rw [hNone] at hMatch
                exact ⟨fun _ => hMatch, fun hf => absurd (hLt65k.symm.trans hf) (by decide)⟩
              · have hGe65k : (BitVec.ofNat 64 n).ult 65536#64 = false := by
                  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt,
                    show (65536#64 : BitVec 64).toNat = 65536 from rfl, decide_eq_false_iff_not]
                  exact hNonMin
                refine ⟨fun ht => absurd (hGe65k.symm.trans ht) (by decide), fun _ => ?_⟩
                refine hJ2 (5#64, BitVec.ofNat 64 n, ()) m ⟨rfl, by simp, ?_⟩
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt,
                  show (5 : Nat) % 2 ^ 64 = 5 from rfl]
                rw [Nat.add_comm 5 n]
                by_cases hTr : body.length < n
                · left; refine ⟨by simp only [List.length_cons] at hbsLen; omega,
                    by simp [derGetTlv24, htagEq, n, hNonMin, hTr]⟩
                · right; refine ⟨by simp only [List.length_cons] at hbsLen; omega,
                    by simp [derGetTlv24, htagEq, n, hNonMin, hTr]⟩
          · have hNe83 : (BitVec.setWidth 32 b1.toBitVec == 131#32) = false := by
              rw [beq_eq_false_iff_ne]; intro heq; exact h83 ((bv8_zext32_eq_iff b1 0x83).mp heq)
            have hNone : derGetTlv24 (b0 :: b1 :: rest) expTag = none := by
              simp [derGetTlv24, htagEq, hShort, h81, h82, h83]
            rw [hNone] at hMatch
            exact ⟨fun ht => absurd (hNe83.symm.trans ht) (by decide), fun _ => hMatch⟩

#assert_std3 bssl_der_get_tlv_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
