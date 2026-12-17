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
# FrameCalc V2.9 WP Proof for `asym_parse_hex_u16`

Proves `asym_parse_hex_u16_wp` against `asymParseHexU16Spec ro` (RFC 4291 1–4 hex-digit IPv6
group parser, `BytesReadable` RAM/`.rodata`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.WebPki
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

private theorem foldlM_hex_lt : ∀ (bs : List UInt8) (acc res : Nat),
    bs.foldlM (fun a c => (hexDigitVal? c).map (fun d => a * 16 + d)) acc = some res →
    res < (acc + 1) * 16 ^ bs.length
  | [], acc, res, h => by simp only [List.foldlM_nil] at h; cases h; simp
  | c :: rest, acc, res, h => by
    simp only [List.foldlM_cons] at h
    cases hd : hexDigitVal? c with
    | none => simp [hd] at h
    | some d =>
      simp only [hd, Option.map_some] at h
      have hdLt : d < 16 := by
        unfold hexDigitVal? at hd
        split at hd
        · cases hd; simp only [Bool.and_eq_true, decide_eq_true_eq] at *; omega
        · split at hd
          · cases hd; simp only [Bool.and_eq_true, decide_eq_true_eq] at *; omega
          · split at hd
            · cases hd; simp only [Bool.and_eq_true, decide_eq_true_eq] at *; omega
            · cases hd
      have hih := foldlM_hex_lt rest (acc * 16 + d) res h
      have hmul : (acc * 16 + d + 1) * 16 ^ rest.length ≤ (acc + 1) * (16 ^ rest.length * 16) := by
        have h1 : acc * 16 + d + 1 ≤ (acc + 1) * 16 := by omega
        have h2 := Nat.mul_le_mul_right (16 ^ rest.length) h1
        simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h2
      simp only [List.length_cons, Nat.pow_succ]; omega

private theorem bv16_shl4_or (v d : Nat) (hv : v < 2 ^ 12) (hd : d < 16) :
    BitVec.setWidth 16
      ((BitVec.setWidth 32 (BitVec.ofNat 16 v) <<< ((4 : BitVec 32).toNat % 32)) |||
        BitVec.setWidth 32 (BitVec.ofNat 16 d)) =
      BitVec.ofNat 16 (v * 16 + d) := by
  apply BitVec.eq_of_toNat_eq
  have hv16 : v < 2 ^ 16 := by omega
  have hd16 : d < 2 ^ 16 := by omega
  have hsum : v * 16 + d < 2 ^ 16 := by omega
  have hsh : (BitVec.setWidth 32 (BitVec.ofNat 16 v) <<< ((4 : BitVec 32).toNat % 32)).toNat =
      v * 16 := by
    simp only [BitVec.toNat_shiftLeft, Base.bv_zext_toNat (m := 16) (n := 32) (by decide),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv16, show (4 : BitVec 32).toNat % 32 = 4 from rfl,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : v * 2 ^ 4 < 2 ^ 32)]
  have hdz : (BitVec.setWidth 32 (BitVec.ofNat 16 d)).toNat = d := by
    simp [Base.bv_zext_toNat (m := 16) (n := 32) (by decide), Nat.mod_eq_of_lt hd16]
  have hlor : (v * 16) ||| d = v * 16 + d := by
    rw [show v * 16 = v <<< 4 by rw [Nat.shiftLeft_eq],
      ← Nat.shiftLeft_add_eq_or_of_lt (by omega : d < 2 ^ 4)]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_or, hsh, hdz, hlor,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]

private theorem decodeU16BE_encodeU16BE (v : Nat) (hv : v < 65536) :
    (decodeU16BE (encodeU16BE v)).getD 0 = v := by
  simp only [encodeU16BE, decodeU16BE, Option.getD_some, UInt8.toNat_ofNat', Nat.mod_mod]
  omega

/-- Canonical FrameCalc V2.9 WP proof for `asym_parse_hex_u16`. -/
public theorem asym_parse_hex_u16_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, asymParseHexU16Spec ro a m Q X →
      Func.wpRoInd ro Γ Ψ asym_parse_hex_u16_body a m Q X := by
  rintro ⟨sPtr, len, outPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd asym_parse_hex_u16_body
  dsimp only [asymParseHexU16Spec] at hspec
  by_cases hl0 : len = 0#64
  · subst hl0; rw [ite_eq_left (Or.inl rfl)] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hl0 ?_
  by_cases hl4 : (4#64).ult len = true
  · rw [ite_eq_left (Or.inr hl4)] at hspec
    exact ⟨fun _ => hspec, fun hf => absurd (hl4.symm.trans hf) (by decide)⟩
  have hl4F : (4#64).ult len = false := by cases h : (4#64).ult len <;> simp_all
  refine ⟨fun ht => absurd (hl4F.symm.trans ht) (by decide), fun _ => ?_⟩
  rw [ite_eq_right (by intro h; rcases h with h | h; exact hl0 h; exact absurd h (by simp [hl4F]))]
    at hspec
  obtain ⟨bs, R, hbsLen, hmReg, hFr, hMatch⟩ := hspec
  have hbsMem : BytesReadable ro m sPtr bs := webPkiFrameBytesReadable_to_bytesReadable hmReg hFr
  have hLenPos : 0 < bs.length := by
    have : len.toNat ≠ 0 := fun h => hl0 (BitVec.eq_of_toNat_eq h); omega
  have hLenLe4 : bs.length ≤ 4 := by
    simp only [BitVec.ult, show (4#64 : BitVec 64).toNat = 4 from rfl,
      decide_eq_false_iff_not] at hl4F; omega
  have hLdByte : ∀ (i : Nat) (hi : i < bs.length),
      loadVal (roLoadMem ro.mem m) i8 (sPtr + BitVec.ofNat 64 i) = some (bs[i]'hi).toBitVec :=
    fun i hi => load_byte_of_bytesReadable hbsMem hi (by omega)
  let stepFn : Nat → UInt8 → Option Nat := fun a c => (hexDigitVal? c).map (fun d => a * 16 + d)
  refine wpRoInd_loop_pure (α := Nat × Nat)
    (proj := fun st => (BitVec.ofNat 16 st.1, BitVec.ofNat 64 st.2, ()))
    (μ := fun st => bs.length - st.2)
    (Inv := fun st => st.2 ≤ bs.length ∧ st.1 < 16 ^ st.2 ∧
      ((bs.drop st.2).foldlM stepFn st.1).map encodeU16BE = parseHexU16 bs)
    (hentry := fun J hJ => by
      dsimp only [wpRoInd, op1, Op.wp, OpCode.wp, vals, Arg.val, lift1, i16, i32, i64]
      have hParse0 : (bs.foldlM stepFn 0).map encodeU16BE = parseHexU16 bs := by
        unfold parseHexU16
        have hne : bs.isEmpty = false := by cases bs with | nil => simp at hLenPos | cons _ _ => rfl
        simp only [hne, show ¬ (bs.length > 4) by omega, decide_false, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte, stepFn]
      have h0 := hJ (0, 0) ⟨Nat.zero_le _, by decide, hParse0⟩
      simpa using h0)
    (hbody := fun J ⟨v, i⟩ ⟨hi, hvLt, hInv⟩ ih => by
      simp only [Blocks.get]
      dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
        liftCmp, CmpOp.evalBits, i8, i16, i32, i64]
      dsimp only at hi hvLt hInv
      by_cases hlt : i < bs.length
      · have hUlt : (BitVec.ofNat 64 i).ult len = true := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            decide_eq_true_eq]; omega
        refine ⟨fun _ => ?_, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
        let ci := bs[i]'hlt
        refine ⟨ci.toBitVec, hLdByte i hlt, ?_⟩
        have hDrop : bs.drop i = ci :: bs.drop (i + 1) := List.drop_eq_getElem_cons hlt
        rw [hDrop, List.foldlM_cons] at hInv
        have hv12 : v < 2 ^ 12 := by
          have hp : 16 ^ i ≤ 16 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
          have h16 : 16 ^ 3 = 2 ^ 12 := by decide
          omega
        rintro ⟨J1, ⟨⟩⟩ hJ1
        have hStep : ∀ d : Nat, d < 16 → hexDigitVal? ci = some d →
            J1 (BitVec.ofNat 16 d, ()) m := by
          intro d hdLt hdig
          apply hJ1.1 (BitVec.ofNat 16 d, ()) m
          dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
            i16, i32, i64]
          rw [bv16_shl4_or v d hv12 hdLt, show (1 : BitVec 64) = 1#64 from rfl,
            bv64_add_one_eq i (by omega)]
          simp only [stepFn, hdig, Option.map_some] at hInv
          have hv' : v * 16 + d < 16 ^ (i + 1) := by
            rw [Nat.pow_succ]; omega
          exact ih (v * 16 + d, i + 1) (by dsimp only; omega) ⟨by omega, hv', hInv⟩
        have hFail : hexDigitVal? ci = none → Q (0#32, ()) m := by
          intro hnone
          simp only [stepFn, hnone, Option.map_none] at hInv
          rw [← hInv] at hMatch; exact hMatch
        rintro ⟨J2, ⟨⟩⟩ hJ2
        have huge : ∀ (k : Nat) (hk : k < 2 ^ 32),
            (BitVec.ofNat 32 k).ule (BitVec.setWidth 32 ci.toBitVec) = decide (k ≤ ci.toNat) :=
          fun k hk => by
            simp only [BitVec.ule, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, UInt8.toNat_toBitVec]
        have hule : ∀ (k : Nat) (hk : k < 2 ^ 32),
            (BitVec.setWidth 32 ci.toBitVec).ule (BitVec.ofNat 32 k) = decide (ci.toNat ≤ k) :=
          fun k hk => by
            simp only [BitVec.ule, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, UInt8.toNat_toBitVec]
        have hNotDig : ¬ (0x30 ≤ ci.toNat ∧ ci.toNat ≤ 0x39) → J2 () m := by
          intro hnDig
          apply hJ2.1 () m
          dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
            CmpOp.evalBits, i8, i16, i32]
          rintro ⟨J3, ⟨⟩⟩ hJ3
          have hJ3Go : ∀ d : BitVec 16, J1 (d, ()) m → J3 (d, ()) m :=
            fun d hd => hJ3.1 (d, ()) m hd
          rintro ⟨J4, ⟨⟩⟩ hJ4
          have hNotUp : ¬ (0x41 ≤ ci.toNat ∧ ci.toNat ≤ 0x46) → J4 () m := by
            intro hnUp
            apply hJ4.1 () m
            dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
              CmpOp.evalBits, i8, i16, i32]
            rw [show (97 : BitVec 32) = BitVec.ofNat 32 0x61 from rfl, huge 0x61 (by decide)]
            by_cases hl1 : 0x61 ≤ ci.toNat
            · refine ⟨fun _ => ?_,
                fun hf => absurd ((decide_eq_true hl1).symm.trans hf) (by decide)⟩
              rw [show (102 : BitVec 32) = BitVec.ofNat 32 0x66 from rfl, hule 0x66 (by decide)]
              by_cases hl2 : ci.toNat ≤ 0x66
              · refine ⟨fun _ => ?_,
                  fun hf => absurd ((decide_eq_true hl2).symm.trans hf) (by decide)⟩
                have hbv : BitVec.setWidth 16 (BitVec.setWidth 32 ci.toBitVec - 97#32 + 10) =
                    BitVec.ofNat 16 (ci.toNat - 0x61 + 10) := by
                  apply BitVec.eq_of_toNat_eq
                  have hsub : (BitVec.setWidth 32 ci.toBitVec - 97#32).toNat = ci.toNat - 97 := by
                    rw [BitVec.toNat_sub_of_le (by
                      rw [BitVec.le_def, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
                        UInt8.toNat_toBitVec]; exact hl1),
                      Base.bv_zext_toNat (m := 8) (n := 32) (by decide), UInt8.toNat_toBitVec]
                    rfl
                  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, hsub,
                    show (10 : BitVec 32).toNat = 10 from rfl, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : ci.toNat - 97 + 10 < 2 ^ 32),
                    Nat.mod_eq_of_lt (by omega : ci.toNat - 97 + 10 < 2 ^ 16)]
                rw [hbv]
                have hd : hexDigitVal? ci = some (ci.toNat - 0x61 + 10) := by
                  unfold hexDigitVal?
                  have h1 : (decide (0x30 ≤ ci.toNat) && decide (ci.toNat ≤ 0x39)) = false := by
                    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
                  have h2 : (decide (0x41 ≤ ci.toNat) && decide (ci.toNat ≤ 0x46)) = false := by
                    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
                  simp [h1, h2, hl1, hl2]
                exact hJ3Go _ (hStep _ (by omega) hd)
              · refine ⟨fun ht => absurd ((decide_eq_false hl2).symm.trans ht) (by decide),
                  fun _ => ?_⟩
                apply hFail; unfold hexDigitVal?
                have h1 : (decide (0x30 ≤ ci.toNat) && decide (ci.toNat ≤ 0x39)) = false := by
                  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
                have h2 : (decide (0x41 ≤ ci.toNat) && decide (ci.toNat ≤ 0x46)) = false := by
                  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
                have h3 : (decide (0x61 ≤ ci.toNat) && decide (ci.toNat ≤ 0x66)) = false := by
                  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
                simp [h1, h2, h3]
            · refine ⟨fun ht => absurd ((decide_eq_false hl1).symm.trans ht) (by decide),
                fun _ => ?_⟩
              apply hFail; unfold hexDigitVal?
              have h1 : (decide (0x30 ≤ ci.toNat) && decide (ci.toNat ≤ 0x39)) = false := by
                simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
              have h2 : (decide (0x41 ≤ ci.toNat) && decide (ci.toNat ≤ 0x46)) = false := by
                simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
              have h3 : (decide (0x61 ≤ ci.toNat) && decide (ci.toNat ≤ 0x66)) = false := by
                simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
              simp [h1, h2, h3]
          rw [show (65 : BitVec 32) = BitVec.ofNat 32 0x41 from rfl, huge 0x41 (by decide)]
          by_cases hu1 : 0x41 ≤ ci.toNat
          · refine ⟨fun _ => ?_, fun hf => absurd ((decide_eq_true hu1).symm.trans hf) (by decide)⟩
            rw [show (70 : BitVec 32) = BitVec.ofNat 32 0x46 from rfl, hule 0x46 (by decide)]
            by_cases hu2 : ci.toNat ≤ 0x46
            · refine ⟨fun _ => ?_,
                fun hf => absurd ((decide_eq_true hu2).symm.trans hf) (by decide)⟩
              have hbv : BitVec.setWidth 16 (BitVec.setWidth 32 ci.toBitVec - 65#32 + 10) =
                  BitVec.ofNat 16 (ci.toNat - 0x41 + 10) := by
                apply BitVec.eq_of_toNat_eq
                have hsub : (BitVec.setWidth 32 ci.toBitVec - 65#32).toNat = ci.toNat - 65 := by
                  rw [BitVec.toNat_sub_of_le (by
                    rw [BitVec.le_def, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
                      UInt8.toNat_toBitVec]; exact hu1),
                    Base.bv_zext_toNat (m := 8) (n := 32) (by decide), UInt8.toNat_toBitVec]
                  rfl
                simp only [BitVec.toNat_setWidth, BitVec.toNat_add, hsub,
                  show (10 : BitVec 32).toNat = 10 from rfl, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : ci.toNat - 65 + 10 < 2 ^ 32),
                  Nat.mod_eq_of_lt (by omega : ci.toNat - 65 + 10 < 2 ^ 16)]
              rw [hbv]
              have hd : hexDigitVal? ci = some (ci.toNat - 0x41 + 10) := by
                unfold hexDigitVal?
                have h1 : (decide (0x30 ≤ ci.toNat) && decide (ci.toNat ≤ 0x39)) = false := by
                  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
                simp [h1, hu1, hu2]
              exact hJ3Go _ (hStep _ (by omega) hd)
            · exact ⟨fun ht => absurd ((decide_eq_false hu2).symm.trans ht) (by decide),
                fun _ => hNotUp (by omega)⟩
          · exact ⟨fun ht => absurd ((decide_eq_false hu1).symm.trans ht) (by decide),
              fun _ => hNotUp (by omega)⟩
        rw [show (48 : BitVec 32) = BitVec.ofNat 32 0x30 from rfl, huge 0x30 (by decide)]
        by_cases hd1 : 0x30 ≤ ci.toNat
        · refine ⟨fun _ => ?_, fun hf => absurd ((decide_eq_true hd1).symm.trans hf) (by decide)⟩
          rw [show (57 : BitVec 32) = BitVec.ofNat 32 0x39 from rfl, hule 0x39 (by decide)]
          by_cases hd2 : ci.toNat ≤ 0x39
          · refine ⟨fun _ => ?_, fun hf => absurd ((decide_eq_true hd2).symm.trans hf) (by decide)⟩
            have hbv : BitVec.setWidth 16 (BitVec.setWidth 32 ci.toBitVec - 48#32) =
                BitVec.ofNat 16 (ci.toNat - 0x30) := by
              apply BitVec.eq_of_toNat_eq
              have hsub : (BitVec.setWidth 32 ci.toBitVec - 48#32).toNat = ci.toNat - 48 := by
                rw [BitVec.toNat_sub_of_le (by
                  rw [BitVec.le_def, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
                    UInt8.toNat_toBitVec]; exact hd1),
                  Base.bv_zext_toNat (m := 8) (n := 32) (by decide), UInt8.toNat_toBitVec]
                rfl
              simp only [BitVec.toNat_setWidth, hsub, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : ci.toNat - 48 < 2 ^ 16)]
            rw [hbv]
            have hd : hexDigitVal? ci = some (ci.toNat - 0x30) := by
              simp [hexDigitVal?, hd1, hd2]
            exact hStep _ (by omega) hd
          · exact ⟨fun ht => absurd ((decide_eq_false hd2).symm.trans ht) (by decide),
              fun _ => hNotDig (by omega)⟩
        · exact ⟨fun ht => absurd ((decide_eq_false hd1).symm.trans ht) (by decide),
            fun _ => hNotDig (by omega)⟩
      · have hieq : i = bs.length := by omega
        subst hieq
        have hUltF : (BitVec.ofNat 64 bs.length).ult len = false := by
          simp only [BitVec.ult, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64), decide_eq_false_iff_not]; omega
        refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
        rw [List.drop_length, List.foldlM_nil] at hInv
        change some (encodeU16BE v) = parseHexU16 bs at hInv
        rw [← hInv] at hMatch
        dsimp only at hMatch
        obtain ⟨v0, hm0⟩ := region_to_cell16 hmReg
        obtain ⟨hs, hm'⟩ := store_cell (t := i16) (BitVec.ofNat 16 v) (by decide) hm0
        refine ⟨hs, ?_⟩
        have hv64k : v < 65536 := by
          have hp : 16 ^ bs.length ≤ 16 ^ 4 := Nat.pow_le_pow_right (by decide) hLenLe4
          have h16 : 16 ^ 4 = 65536 := by decide
          omega
        rw [decodeU16BE_encodeU16BE v hv64k] at hMatch
        exact hMatch _ hm')

#assert_std3 asym_parse_hex_u16_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
