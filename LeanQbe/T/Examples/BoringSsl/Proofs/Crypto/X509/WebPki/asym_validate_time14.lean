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
# FrameCalc V2.9 WP Proof for `asym_validate_time14`

Proves `asym_validate_time14_wp` against `asymValidateTime14Spec ro`:
validates 14-byte ASCII `YYYYMMDDHHMMSS` Gregorian UTC timestamps (including the division-free
`(y_lo & 3)` / `(y_hi & 3)` Gregorian leap-year check) matching `Ref.WebPki.isValidTime14`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

private theorem dec2_bv32_eq {t14 : List UInt8} (h14 : t14.length = 14)
    (hall : t14.all isAsciiDigit = true) (off : Nat) (hoff : off + 1 < 14) :
    (BitVec.setWidth 32 (t14[off]'(by omega)).toBitVec - 48#32) * 10#32 +
      (BitVec.setWidth 32 (t14[off + 1]'(by omega)).toBitVec - 48#32) =
      BitVec.ofNat 32 (dec2At t14 off) := by
  have hd : ∀ (k : Nat) (hk : k < 14),
      0x30 ≤ (t14[k]'(by omega)).toNat ∧ (t14[k]'(by omega)).toNat ≤ 0x39 := by
    intro k hk
    have hmem := List.all_eq_true.mp hall (t14[k]'(by omega)) (List.getElem_mem _)
    simp only [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq] at hmem
    exact hmem
  have h0 := hd off (by omega)
  have h1 := hd (off + 1) (by omega)
  have hsub : ∀ (b : UInt8), 0x30 ≤ b.toNat → b.toNat ≤ 0x39 →
      (BitVec.setWidth 32 b.toBitVec - 48#32).toNat = b.toNat - 0x30 := by
    intro b hlo _
    rw [BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, Base.bv_zext_toNat (m := 8) (n := 32) (by decide), UInt8.toNat_toBitVec]
      exact hlo)]
    rw [Base.bv_zext_toNat (m := 8) (n := 32) (by decide), UInt8.toNat_toBitVec]
    rfl
  have hg0 : t14.getD off 0 = t14[off]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hg1 : t14.getD (off + 1) 0 = t14[off + 1]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, hsub _ h0.1 h0.2, hsub _ h1.1 h1.2,
    show (10#32 : BitVec 32).toNat = 10 from rfl, BitVec.toNat_ofNat, dec2At, hg0, hg1]
  have hm1 : ((t14[off]'(by omega)).toNat - 48) * 10 < 2 ^ 32 := by omega
  have hm2 : ((t14[off]'(by omega)).toNat - 48) * 10 +
      ((t14[off + 1]'(by omega)).toNat - 48) < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2]

private theorem dec2_lt_100 {t14 : List UInt8} (h14 : t14.length = 14)
    (hall : t14.all isAsciiDigit = true) (off : Nat) (hoff : off + 1 < 14) :
    dec2At t14 off < 100 := by
  have hd : ∀ (k : Nat) (hk : k < 14),
      0x30 ≤ (t14[k]'(by omega)).toNat ∧ (t14[k]'(by omega)).toNat ≤ 0x39 := by
    intro k hk
    have hmem := List.all_eq_true.mp hall (t14[k]'(by omega)) (List.getElem_mem _)
    simp only [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq] at hmem
    exact hmem
  have h0 := hd off (by omega); have h1 := hd (off + 1) (by omega)
  have hg0 : t14.getD off 0 = t14[off]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hg1 : t14.getD (off + 1) 0 = t14[off + 1]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  simp only [dec2At, hg0, hg1]; omega

private theorem bv32_and3_eq_mod4 (n : Nat) (hn : n < 100) :
    decide ((BitVec.ofNat 32 n &&& 3#32) = 0#32) = decide (n % 4 = 0) := by
  have hto : (BitVec.ofNat 32 n &&& 3#32).toNat = n % 4 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32),
      show (3#32 : BitVec 32).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [decide_eq_decide]
  constructor
  · intro h; rw [← hto, h]; rfl
  · intro h; apply BitVec.eq_of_toNat_eq; rw [hto, h]; rfl

private theorem leap_bit_iff (yHi yLo : Nat) (_hHi : yHi < 100) (hLo : yLo < 100) :
    (if yLo ≠ 0 then decide (yLo % 4 = 0) else decide (yHi % 4 = 0)) =
      isLeapYear (yHi * 100 + yLo) := by
  unfold isLeapYear
  by_cases h0 : yLo = 0
  · subst h0
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_zero]
    have h100 : (yHi * 100) % 100 = 0 := by omega
    simp only [h100, bne_self_eq_false, Bool.and_false, Bool.false_or]
    by_cases h4 : yHi % 4 = 0
    · have h400 : (yHi * 100) % 400 = 0 := by omega
      simp [h4, h400]
    · have h400 : (yHi * 100) % 400 ≠ 0 := by omega
      simp [h4, h400]
  · simp only [ne_eq, h0, not_false_eq_true, ↓reduceIte]
    have h100 : ((yHi * 100 + yLo) % 100 != 0) = true := bne_iff_ne.mpr (by omega)
    have h400 : ((yHi * 100 + yLo) % 400 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    have h4 : (yHi * 100 + yLo) % 4 = yLo % 4 := by omega
    simp only [h4, h100, h400, Bool.and_true, Bool.or_false]
    by_cases hd : yLo % 4 = 0 <;> simp [hd]

/-- Canonical FrameCalc V2.9 WP proof for `asym_validate_time14`. -/
public theorem asym_validate_time14_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, asymValidateTime14Spec ro a m Q X →
      Func.wpRoInd ro Γ Ψ asym_validate_time14_body a m Q X := by
  rintro ⟨tPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd asym_validate_time14_body
  dsimp only [asymValidateTime14Spec] at hspec
  dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
    CmpOp.evalBits, i8, i32, i64]
  by_cases hNull : tPtr = 0#64
  · subst hNull
    simp only [↓reduceIte] at hspec
    exact ⟨fun _ => hspec, fun hf => absurd hf (by decide)⟩
  · simp only [hNull, ↓reduceIte] at hspec
    obtain ⟨t14, h14, hMem, hQ⟩ := hspec
    have hNe : decide (tPtr = 0#64) = false := decide_eq_false hNull
    refine ⟨fun ht => absurd (hNe.symm.trans ht) (by decide), fun _ => ?_⟩
    have hLd : ∀ (i : Nat) (hi : i < 14),
        loadVal (roLoadMem ro.mem m) i8 (tPtr + BitVec.ofNat 64 i) =
          some (t14[i]'(by omega)).toBitVec :=
      fun i hi => load_byte_of_bytesReadable hMem (by omega) (by omega)
    have hLdSext : ∀ (i : Nat) (hi : i < 14),
        loadVal (roLoadMem ro.mem m) i8 (tPtr + BitVec.signExtend 64 (BitVec.ofNat 32 i)) =
          some (t14[i]'(by omega)).toBitVec := by
      intro i hi
      have hse : BitVec.signExtend 64 (BitVec.ofNat 32 i) = BitVec.ofNat 64 i := by
        apply BitVec.eq_of_toNat_eq
        have hlt31 : 2 * (BitVec.ofNat 32 i).toNat < 2 ^ 32 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        rw [BitVec.signExtend_eq_setWidth_of_msb_false (by
          rw [BitVec.msb_eq_decide, decide_eq_false_iff_not]; omega),
          Base.bv_zext_toNat (m := 32) (n := 64) (by decide),
          BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hse]; exact hLd i hi
    rintro ⟨JLoop, ⟨⟩⟩ hJLoop
    have hLoop : ∀ (fuel i : Nat) (hiLe : i ≤ 14), 14 - i ≤ fuel →
        (∀ k (hk : k < i), isAsciiDigit (t14[k]'(by omega)) = true) →
        JLoop (BitVec.ofNat 64 i, ()) m := by
      intro fuel
      induction fuel with
      | zero =>
        intro i hiLe hfl hPrev
        have hieq : i = 14 := by omega
        subst hieq
        apply hJLoop.1 (BitVec.ofNat 64 14, ()) m
        dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
          CmpOp.evalBits, i8, i32, i64]
        have hUltF : (BitVec.ofNat 64 14).ult 14#64 = false := by decide
        refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
        have hall : t14.all isAsciiDigit = true := by
          rw [List.all_eq_true]; intro x hx
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
          exact hPrev k (by omega)
        refine ⟨(t14[0]'(by omega)).toBitVec, hLdSext 0 (by decide),
          (t14[1]'(by omega)).toBitVec, hLdSext 1 (by decide),
          (t14[2]'(by omega)).toBitVec, hLdSext 2 (by decide),
          (t14[3]'(by omega)).toBitVec, hLdSext 3 (by decide),
          (t14[4]'(by omega)).toBitVec, hLdSext 4 (by decide),
          (t14[5]'(by omega)).toBitVec, hLdSext 5 (by decide),
          (t14[6]'(by omega)).toBitVec, hLdSext 6 (by decide),
          (t14[7]'(by omega)).toBitVec, hLdSext 7 (by decide),
          (t14[8]'(by omega)).toBitVec, hLdSext 8 (by decide),
          (t14[9]'(by omega)).toBitVec, hLdSext 9 (by decide),
          (t14[10]'(by omega)).toBitVec, hLdSext 10 (by decide),
          (t14[11]'(by omega)).toBitVec, hLdSext 11 (by decide),
          (t14[12]'(by omega)).toBitVec, hLdSext 12 (by decide),
          (t14[13]'(by omega)).toBitVec, hLdSext 13 (by decide), ?_⟩
        have hyHiEq := dec2_bv32_eq h14 hall 0 (by decide)
        have hyLoEq := dec2_bv32_eq h14 hall 2 (by decide)
        have hmonEq := dec2_bv32_eq h14 hall 4 (by decide)
        have hdayEq := dec2_bv32_eq h14 hall 6 (by decide)
        have hhrEq := dec2_bv32_eq h14 hall 8 (by decide)
        have hminEq := dec2_bv32_eq h14 hall 10 (by decide)
        have hsecEq := dec2_bv32_eq h14 hall 12 (by decide)
        rw [show (48 : BitVec 32) = 48#32 from rfl, show (10 : BitVec 32) = 10#32 from rfl,
          hyHiEq, hyLoEq, hmonEq, hdayEq, hhrEq, hminEq, hsecEq]
        let yHi := dec2At t14 0
        let yLo := dec2At t14 2
        let mon := dec2At t14 4
        let day := dec2At t14 6
        let hr := dec2At t14 8
        let mn := dec2At t14 10
        let sc := dec2At t14 12
        have hyHiLt : yHi < 100 := dec2_lt_100 h14 hall 0 (by decide)
        have hyLoLt : yLo < 100 := dec2_lt_100 h14 hall 2 (by decide)
        have hmonLt : mon < 100 := dec2_lt_100 h14 hall 4 (by decide)
        have hdayLt : day < 100 := dec2_lt_100 h14 hall 6 (by decide)
        have hhrLt : hr < 100 := dec2_lt_100 h14 hall 8 (by decide)
        have hminLt : mn < 100 := dec2_lt_100 h14 hall 10 (by decide)
        have hsecLt : sc < 100 := dec2_lt_100 h14 hall 12 (by decide)
        have hValidEq : isValidTime14 t14 =
            (decide (1 ≤ mon) && decide (mon ≤ 12) && decide (1 ≤ day) &&
              decide (day ≤ daysInMonth (yHi * 100 + yLo) mon) &&
              decide (hr ≤ 23) && decide (mn ≤ 59) && decide (sc ≤ 59)) := by
          unfold isValidTime14; simp only [h14, bne_self_eq_false, hall, Bool.not_true,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          rfl
        rw [hValidEq] at hQ
        have hult : ∀ (a b : Nat), a < 100 → b < 100 →
            (BitVec.ofNat 32 a).ult (BitVec.ofNat 32 b) = decide (a < b) := fun a b ha hb => by
          simp only [BitVec.ult, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : a < 2 ^ 32), Nat.mod_eq_of_lt (by omega : b < 2 ^ 32)]
        have hule : ∀ (a b : Nat), a < 100 → b < 100 →
            (BitVec.ofNat 32 a).ule (BitVec.ofNat 32 b) = decide (a ≤ b) := fun a b ha hb => by
          simp only [BitVec.ule, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : a < 2 ^ 32), Nat.mod_eq_of_lt (by omega : b < 2 ^ 32)]
        have heq32 : ∀ (a b : Nat), a < 100 → b < 100 →
            decide (BitVec.ofNat 32 a = BitVec.ofNat 32 b) = decide (a = b) := fun a b ha hb => by
          rw [decide_eq_decide]
          constructor
          · intro h; have ht := congrArg BitVec.toNat h
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 32),
              Nat.mod_eq_of_lt (by omega : b < 2 ^ 32)] at ht; exact ht
          · intro h; subst h; rfl
        -- Check 6 range bounds: `mon < 1 || mon > 12 || day < 1 || hr > 23 || mn > 59 || sc > 59`
        have hBadRange : ¬ (1 ≤ mon ∧ mon ≤ 12 ∧ 1 ≤ day ∧ hr ≤ 23 ∧ mn ≤ 59 ∧ sc ≤ 59) →
            Q (0#32, ()) m := by
          intro hbad
          have hf : (decide (1 ≤ mon) && decide (mon ≤ 12) && decide (1 ≤ day) &&
              decide (day ≤ daysInMonth (yHi * 100 + yLo) mon) &&
              decide (hr ≤ 23) && decide (mn ≤ 59) && decide (sc ≤ 59)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
          simpa [hf] using hQ
        rw [show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, hult mon 1 hmonLt (by decide)]
        by_cases hb1 : mon < 1
        · exact ⟨fun _ => hBadRange (by omega),
            fun hf => absurd ((decide_eq_true hb1).symm.trans hf) (by decide)⟩
        · refine ⟨fun ht => absurd ((decide_eq_false hb1).symm.trans ht) (by decide), fun _ => ?_⟩
          rw [show (12 : BitVec 32) = BitVec.ofNat 32 12 from rfl, hult 12 mon (by decide) hmonLt]
          by_cases hb2 : 12 < mon
          · exact ⟨fun _ => hBadRange (by omega),
              fun hf => absurd ((decide_eq_true hb2).symm.trans hf) (by decide)⟩
          · refine ⟨fun ht => absurd ((decide_eq_false hb2).symm.trans ht) (by decide),
              fun _ => ?_⟩
            rw [hult day 1 hdayLt (by decide)]
            by_cases hb3 : day < 1
            · exact ⟨fun _ => hBadRange (by omega),
                fun hf => absurd ((decide_eq_true hb3).symm.trans hf) (by decide)⟩
            · refine ⟨fun ht => absurd ((decide_eq_false hb3).symm.trans ht) (by decide),
                fun _ => ?_⟩
              rw [show (23 : BitVec 32) = BitVec.ofNat 32 23 from rfl,
                hult 23 hr (by decide) hhrLt]
              by_cases hb4 : 23 < hr
              · exact ⟨fun _ => hBadRange (by omega),
                  fun hf => absurd ((decide_eq_true hb4).symm.trans hf) (by decide)⟩
              · refine ⟨fun ht => absurd ((decide_eq_false hb4).symm.trans ht) (by decide),
                  fun _ => ?_⟩
                rw [show (59 : BitVec 32) = BitVec.ofNat 32 59 from rfl,
                  hult 59 mn (by decide) hminLt]
                by_cases hb5 : 59 < mn
                · exact ⟨fun _ => hBadRange (by omega),
                    fun hf => absurd ((decide_eq_true hb5).symm.trans hf) (by decide)⟩
                · refine ⟨fun ht => absurd ((decide_eq_false hb5).symm.trans ht) (by decide),
                    fun _ => ?_⟩
                  rw [hult 59 sc (by decide) hsecLt]
                  by_cases hb6 : 59 < sc
                  · exact ⟨fun _ => hBadRange (by omega),
                      fun hf => absurd ((decide_eq_true hb6).symm.trans hf) (by decide)⟩
                  · refine ⟨fun ht => absurd ((decide_eq_false hb6).symm.trans ht) (by decide),
                      fun _ => ?_⟩
                    rintro ⟨JMax, ⟨⟩⟩ hJMax
                    have hMaxGo : JMax (BitVec.ofNat 32 (daysInMonth (yHi * 100 + yLo) mon), ())
                        m := by
                      apply hJMax.1 (BitVec.ofNat 32 (daysInMonth (yHi * 100 + yLo) mon), ()) m
                      dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
                        CmpOp.evalBits, i32]
                      have hmdLt : daysInMonth (yHi * 100 + yLo) mon < 100 := by
                        unfold daysInMonth
                        split
                        · omega
                        · split
                          · split <;> omega
                          · omega
                      rw [hule day (daysInMonth (yHi * 100 + yLo) mon) hdayLt hmdLt]
                      rintro ⟨JRet, ⟨⟩⟩ hJRet
                      by_cases hdl : day ≤ daysInMonth (yHi * 100 + yLo) mon
                      · have hT : (decide (1 ≤ mon) && decide (mon ≤ 12) && decide (1 ≤ day) &&
                            decide (day ≤ daysInMonth (yHi * 100 + yLo) mon) &&
                            decide (hr ≤ 23) && decide (mn ≤ 59) && decide (sc ≤ 59)) = true := by
                          simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
                        exact ⟨fun _ => hJRet.1 (1#32, ()) m
                            (by dsimp only [wpRoInd, vals, Arg.val]; simpa [hT] using hQ),
                          fun hf => absurd ((decide_eq_true hdl).symm.trans hf) (by decide)⟩
                      · have hF : (decide (1 ≤ mon) && decide (mon ≤ 12) && decide (1 ≤ day) &&
                            decide (day ≤ daysInMonth (yHi * 100 + yLo) mon) &&
                            decide (hr ≤ 23) && decide (mn ≤ 59) && decide (sc ≤ 59)) = false := by
                          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
                        exact ⟨fun ht => absurd ((decide_eq_false hdl).symm.trans ht) (by decide),
                          fun _ => hJRet.1 (0#32, ()) m
                            (by dsimp only [wpRoInd, vals, Arg.val]; simpa [hF] using hQ)⟩
                    have h30 : (mon = 4 ∨ mon = 6 ∨ mon = 9 ∨ mon = 11) →
                        daysInMonth (yHi * 100 + yLo) mon = 30 := by
                      intro h; unfold daysInMonth; rcases h with h | h | h | h <;> simp [h]
                    rw [show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl,
                      heq32 mon 4 hmonLt (by decide)]
                    by_cases hm4 : mon = 4
                    · exact ⟨fun _ => by rw [h30 (Or.inl hm4)] at hMaxGo; exact hMaxGo,
                        fun hf => absurd ((decide_eq_true hm4).symm.trans hf) (by decide)⟩
                    · refine ⟨fun ht => absurd ((decide_eq_false hm4).symm.trans ht) (by decide),
                        fun _ => ?_⟩
                      rw [show (6 : BitVec 32) = BitVec.ofNat 32 6 from rfl,
                        heq32 mon 6 hmonLt (by decide)]
                      by_cases hm6 : mon = 6
                      · exact ⟨fun _ => by
                            rw [h30 (Or.inr (Or.inl hm6))] at hMaxGo; exact hMaxGo,
                          fun hf => absurd ((decide_eq_true hm6).symm.trans hf) (by decide)⟩
                      · refine ⟨fun ht => absurd ((decide_eq_false hm6).symm.trans ht) (by decide),
                          fun _ => ?_⟩
                        rw [show (9 : BitVec 32) = BitVec.ofNat 32 9 from rfl,
                          heq32 mon 9 hmonLt (by decide)]
                        by_cases hm9 : mon = 9
                        · exact ⟨fun _ => by
                              rw [h30 (Or.inr (Or.inr (Or.inl hm9)))] at hMaxGo; exact hMaxGo,
                            fun hf => absurd ((decide_eq_true hm9).symm.trans hf) (by decide)⟩
                        · refine ⟨fun ht =>
                              absurd ((decide_eq_false hm9).symm.trans ht) (by decide),
                            fun _ => ?_⟩
                          rw [show (11 : BitVec 32) = BitVec.ofNat 32 11 from rfl,
                            heq32 mon 11 hmonLt (by decide)]
                          by_cases hm11 : mon = 11
                          · exact ⟨fun _ => by
                                rw [h30 (Or.inr (Or.inr (Or.inr hm11)))] at hMaxGo; exact hMaxGo,
                              fun hf => absurd ((decide_eq_true hm11).symm.trans hf) (by decide)⟩
                          · refine ⟨fun ht =>
                                absurd ((decide_eq_false hm11).symm.trans ht) (by decide),
                              fun _ => ?_⟩
                            rintro ⟨JNot30, ⟨⟩⟩ hJNot30
                            have hN30 : JNot30 (BitVec.ofNat 32
                                (daysInMonth (yHi * 100 + yLo) mon), ()) m :=
                              hJNot30.1 _ m hMaxGo
                            rw [show (2 : BitVec 32) = BitVec.ofNat 32 2 from rfl,
                              heq32 mon 2 hmonLt (by decide)]
                            by_cases hm2 : mon = 2
                            · refine ⟨fun _ => ?_, fun hf =>
                                absurd ((decide_eq_true hm2).symm.trans hf) (by decide)⟩
                              rintro ⟨JLeap, ⟨⟩⟩ hJLeap
                              have hLeapGo : ∀ (l : Bool), l = isLeapYear (yHi * 100 + yLo) →
                                  JLeap (if l then 1#32 else 0#32, ()) m := by
                                intro l hl
                                apply hJLeap.1 (if l then 1#32 else 0#32, ()) m
                                dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val,
                                  lift2, liftCmp, CmpOp.evalBits, i32]
                                rintro ⟨JLOut, ⟨⟩⟩ hJLOut
                                have hdim : daysInMonth (yHi * 100 + yLo) mon =
                                    if l then 29 else 28 := by
                                  unfold daysInMonth; simp [hm2, hl]
                                cases l
                                · exact ⟨fun ht => absurd ht (by decide), fun _ =>
                                    hJLOut.1 (28#32, ()) m (by rw [hdim] at hN30; exact hN30)⟩
                                · exact ⟨fun _ =>
                                    hJLOut.1 (29#32, ()) m (by rw [hdim] at hN30; exact hN30),
                                    fun hf => absurd hf (by decide)⟩
                              rw [show (0 : BitVec 32) = BitVec.ofNat 32 0 from rfl,
                                show (3 : BitVec 32) = 3#32 from rfl]
                              by_cases hyLo0 : yLo = 0
                              · have hNeF : decide (BitVec.ofNat 32 yLo ≠
                                    BitVec.ofNat 32 0) = false := by simp [hyLo0]
                                refine ⟨fun ht => absurd (hNeF.symm.trans ht) (by decide),
                                  fun _ => ?_⟩
                                rintro ⟨JL2, ⟨⟩⟩ hJL2
                                rw [bv32_and3_eq_mod4 yHi hyHiLt]
                                have hlEq : decide (yHi % 4 = 0) =
                                    isLeapYear (yHi * 100 + yLo) := by
                                  simpa [hyLo0] using leap_bit_iff yHi yLo hyHiLt hyLoLt
                                by_cases hd4 : yHi % 4 = 0
                                · exact ⟨fun _ => hJL2.1 (1#32, ()) m
                                      (hLeapGo true (by simp [← hlEq, hd4])),
                                    fun hf => absurd ((decide_eq_true hd4).symm.trans hf)
                                      (by decide)⟩
                                · exact ⟨fun ht => absurd ((decide_eq_false hd4).symm.trans ht)
                                      (by decide),
                                    fun _ => hJL2.1 (0#32, ()) m
                                      (hLeapGo false (by simp [← hlEq, hd4]))⟩
                              · have hNeT : decide (BitVec.ofNat 32 yLo ≠
                                    BitVec.ofNat 32 0) = true := by
                                  rw [decide_eq_true_eq]; intro h
                                  have := congrArg BitVec.toNat h
                                  simp only [BitVec.toNat_ofNat,
                                    Nat.mod_eq_of_lt (by omega : yLo < 2 ^ 32)] at this
                                  exact hyLo0 this
                                refine ⟨fun _ => ?_, fun hf =>
                                  absurd (hNeT.symm.trans hf) (by decide)⟩
                                rintro ⟨JL1, ⟨⟩⟩ hJL1
                                rw [bv32_and3_eq_mod4 yLo hyLoLt]
                                have hlEq : decide (yLo % 4 = 0) =
                                    isLeapYear (yHi * 100 + yLo) := by
                                  simpa [hyLo0] using leap_bit_iff yHi yLo hyHiLt hyLoLt
                                by_cases hd4 : yLo % 4 = 0
                                · exact ⟨fun _ => hJL1.1 (1#32, ()) m
                                      (hLeapGo true (by simp [← hlEq, hd4])),
                                    fun hf => absurd ((decide_eq_true hd4).symm.trans hf)
                                      (by decide)⟩
                                · exact ⟨fun ht => absurd ((decide_eq_false hd4).symm.trans ht)
                                      (by decide),
                                    fun _ => hJL1.1 (0#32, ()) m
                                      (hLeapGo false (by simp [← hlEq, hd4]))⟩
                            · have hdim : daysInMonth (yHi * 100 + yLo) mon = 31 := by
                                unfold daysInMonth
                                have hf1 : (mon == 4 || mon == 6 || mon == 9 ||
                                    mon == 11) = false := by
                                  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
                                  exact ⟨⟨⟨hm4, hm6⟩, hm9⟩, hm11⟩
                                simp [hf1, hm2]
                              exact ⟨fun ht => absurd ((decide_eq_false hm2).symm.trans ht)
                                  (by decide),
                                fun _ => by rw [hdim] at hN30; exact hN30⟩
      | succ f ih =>
        intro i hiLe hfl hPrev
        by_cases hiLt : i < 14
        · apply hJLoop.1 (BitVec.ofNat 64 i, ()) m
          dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
            CmpOp.evalBits, i8, i32, i64]
          rw [show (14 : BitVec 64) = BitVec.ofNat 64 14 from rfl,
            bv64_ofNat_ult i 14 (by decide) hiLe]
          refine ⟨fun _ => ?_, fun hf => absurd ((decide_eq_true hiLt).symm.trans hf) (by decide)⟩
          let ci := t14[i]'(by omega)
          refine ⟨ci.toBitVec, hLd i hiLt, ?_⟩
          have hBadDig : ¬ (0x30 ≤ ci.toNat ∧ ci.toNat ≤ 0x39) → Q (0#32, ()) m := by
            intro hbad
            have hAllF : t14.all isAsciiDigit = false := by
              rw [List.all_eq_false]
              refine ⟨ci, List.getElem_mem _, ?_⟩
              simp only [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq, not_and]
              intro h1 h2; exact hbad ⟨h1, h2⟩
            have hInvF : isValidTime14 t14 = false := by
              unfold isValidTime14; simp [h14, hAllF]
            simpa [hInvF] using hQ
          have hlt30 : (BitVec.setWidth 32 ci.toBitVec).ult (48 : BitVec 32) =
              decide (ci.toNat < 0x30) := by
            simp only [BitVec.ult, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
              UInt8.toNat_toBitVec, show (48 : BitVec 32).toNat = 0x30 from rfl]
          have hgt39 : (57 : BitVec 32).ult (BitVec.setWidth 32 ci.toBitVec) =
              decide (0x39 < ci.toNat) := by
            simp only [BitVec.ult, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
              UInt8.toNat_toBitVec, show (57 : BitVec 32).toNat = 0x39 from rfl]
          rw [hlt30]
          by_cases hlo : ci.toNat < 0x30
          · exact ⟨fun _ => hBadDig (by omega),
              fun hf => absurd ((decide_eq_true hlo).symm.trans hf) (by decide)⟩
          · refine ⟨fun ht => absurd ((decide_eq_false hlo).symm.trans ht) (by decide),
              fun _ => ?_⟩
            refine ⟨ci.toBitVec, hLd i hiLt, ?_⟩
            rw [hgt39]
            by_cases hhi : 0x39 < ci.toNat
            · exact ⟨fun _ => hBadDig (by omega),
                fun hf => absurd ((decide_eq_true hhi).symm.trans hf) (by decide)⟩
            · refine ⟨fun ht => absurd ((decide_eq_false hhi).symm.trans ht) (by decide),
                fun _ => ?_⟩
              rw [show (1 : BitVec 64) = 1#64 from rfl, bv64_add_one_eq i (by omega)]
              refine ih (i + 1) (by omega) (by omega) fun k hk => ?_
              by_cases hki : k < i
              · exact hPrev k hki
              · have hkeq : k = i := by omega
                subst hkeq; dsimp only [ci] at hlo hhi
                simp only [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨by omega, by omega⟩
        · exact ih i hiLe (by omega) hPrev
    simpa using hLoop 14 0 (Nat.zero_le _) (Nat.le_refl _)
      (fun _ hk => absurd hk (Nat.not_lt_zero _))

#assert_std3 asym_validate_time14_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
