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
# FrameCalc V2.9 WP Proof for `asym_check_dir_charset`

Proves `asym_check_dir_charset_wp` against `asymCheckDirCharsetSpec ro` (RFC 5280 §7.1
`PrintableString` / `IA5String` / `UTF8String` charset validator).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref.WebPki
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

/-- Canonical FrameCalc V2.9 WP proof for `asym_check_dir_charset`. -/
public theorem asym_check_dir_charset_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, asymCheckDirCharsetSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ asym_check_dir_charset_body a m Q X := by
  rintro ⟨sPtr, tagBv, ⟨⟩⟩ m Q X ⟨cbs, R, hmCbs, bs, hbsLen, hbsMem, hQ⟩
  unfold Func.wpRoInd asym_check_dir_charset_body
  let tag : UInt8 := UInt8.ofBitVec tagBv
  have hLdData : loadVal (roLoadMem ro.mem m) i64 sPtr = some cbs.data := load_cbs_data_ro hmCbs
  have hLdLen : loadVal (roLoadMem ro.mem m) i64 (sPtr + 8#64) = some cbs.len :=
    load_cbs_len_ro hmCbs
  have hLenFit : bs.length < 2 ^ 64 := hbsLen ▸ cbs.len.isLt
  have hLdByte : ∀ (i : Nat) (hi : i < bs.length),
      loadVal (roLoadMem ro.mem m) i8 (cbs.data + BitVec.ofNat 64 i) = some (bs[i]'hi).toBitVec :=
    fun i hi => load_byte_of_bytesReadable hbsMem hi hLenFit
  dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
    CmpOp.evalBits, i8, i32, i64]
  by_cases h13 : tag = 0x13
  · have hbv : tagBv = 0x13#8 := congrArg UInt8.toBitVec h13
    subst hbv
    have hchk : checkDirCharset bs tag = bs.all isPrintableChar := by simp [checkDirCharset, h13]
    rw [hchk] at hQ
    refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
    rintro ⟨J, ⟨⟩⟩ hJ
    have hLoop : ∀ rem i, i ≤ bs.length → rem = bs.length - i →
        (bs.drop i).all isPrintableChar = bs.all isPrintableChar →
        J (BitVec.ofNat 64 i, ()) m := by
      intro rem
      induction rem using Nat.strongRecOn with
      | ind rem ih =>
        intro i hi hrem hInv
        apply hJ.1 (BitVec.ofNat 64 i, ()) m
        dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
          CmpOp.evalBits, i8, i32, i64]
        refine ⟨cbs.len, hLdLen, ?_⟩
        by_cases hlt : i < bs.length
        · have hUlt : (BitVec.ofNat 64 i).ult cbs.len = true := by
            simp only [BitVec.ult, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), decide_eq_true_eq]; omega
          refine ⟨fun _ => ?_, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
          let ci := bs[i]'hlt
          refine ⟨cbs.data, hLdData, ci.toBitVec, hLdByte i hlt, ?_⟩
          have hDrop : bs.drop i = ci :: bs.drop (i + 1) := List.drop_eq_getElem_cons hlt
          rw [hDrop, List.all_cons] at hInv
          rintro ⟨JOk, ⟨⟩⟩ hJOk
          have hOkGo : ∀ b : Bool, b = isPrintableChar ci → JOk (b, ()) m := by
            intro b hb
            apply hJOk.1 (b, ()) m
            dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
              CmpOp.evalBits, i32, i64]
            cases b
            · have hF : bs.all isPrintableChar = false := by rw [← hInv, ← hb]; simp
              exact ⟨fun _ => by simpa [hF] using hQ, fun hf => absurd hf (by decide)⟩
            · refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
              have hInv' : (bs.drop (i + 1)).all isPrintableChar = bs.all isPrintableChar := by
                rw [← hInv, ← hb]; simp
              rw [show (1 : BitVec 64) = 1#64 from rfl, bv64_add_one_eq i (by omega)]
              exact ih (bs.length - (i + 1)) (by omega) (i + 1) (by omega) rfl hInv'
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
          have heqC : ∀ (k : UInt8),
              decide (BitVec.setWidth 32 ci.toBitVec = BitVec.setWidth 32 k.toBitVec) =
                (ci == k) := fun k => by
            cases h : (ci == k)
            · rw [decide_eq_false_iff_not]; intro heq
              exact beq_eq_false_iff_ne.mp h ((bv8_zext32_eq_iff ci k).mp heq)
            · rw [beq_iff_eq.mp h]; simp
          rw [show (32 : BitVec 32) = BitVec.setWidth 32 (0x20 : UInt8).toBitVec from rfl,
            heqC 0x20]
          by_cases h20 : ci = 0x20
          · simp only [h20, beq_self_eq_true]
            exact ⟨fun _ => hOkGo true (by simp [isPrintableChar, h20]),
              fun hf => absurd hf (by decide)⟩
          · have h20F : (ci == 0x20) = false := beq_eq_false_iff_ne.mpr h20
            rw [h20F]; refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
            rintro ⟨J1, ⟨⟩⟩ hJ1
            have hNotUp : ¬ (0x41 ≤ ci.toNat ∧ ci.toNat ≤ 0x5a) → J1 () m := by
              intro hnUp
              apply hJ1.1 () m
              dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
                CmpOp.evalBits, i8, i32]
              rintro ⟨J2, ⟨⟩⟩ hJ2
              have hNotLo : ¬ (0x61 ≤ ci.toNat ∧ ci.toNat ≤ 0x7a) → J2 () m := by
                intro hnLo
                apply hJ2.1 () m
                dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
                  liftCmp, CmpOp.evalBits, i8, i32]
                rintro ⟨J3, ⟨⟩⟩ hJ3
                have hNotRng : ¬ (0x27 ≤ ci.toNat ∧ ci.toNat ≤ 0x3a) → J3 () m := by
                  intro hnRng
                  apply hJ3.1 () m
                  dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
                    liftCmp, CmpOp.evalBits, i8, i32]
                  rw [show (61 : BitVec 32) = BitVec.setWidth 32 (0x3d : UInt8).toBitVec from rfl,
                    heqC 0x3d]
                  by_cases h3d : ci = 0x3d
                  · simp only [h3d, beq_self_eq_true]
                    exact ⟨fun _ => hOkGo true (by simp [isPrintableChar, h3d]),
                      fun hf => absurd hf (by decide)⟩
                  · rw [beq_eq_false_iff_ne.mpr h3d]
                    refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
                    rw [show (63 : BitVec 32) = BitVec.setWidth 32 (0x3f : UInt8).toBitVec from rfl,
                      heqC 0x3f]
                    by_cases h3f : ci = 0x3f
                    · simp only [h3f, beq_self_eq_true]
                      exact ⟨fun _ => hOkGo true (by simp [isPrintableChar, h3f]),
                        fun hf => absurd hf (by decide)⟩
                    · rw [beq_eq_false_iff_ne.mpr h3f]
                      have hNotPr : isPrintableChar ci = false := by
                        unfold isPrintableChar
                        simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff,
                          beq_eq_false_iff_ne, decide_eq_false_iff_not]
                        exact ⟨⟨⟨⟨⟨h20, by omega⟩, by omega⟩, by omega⟩, h3d⟩, h3f⟩
                      exact ⟨fun ht => absurd ht (by decide), fun _ => hOkGo false hNotPr.symm⟩
                rw [show (39 : BitVec 32) = BitVec.ofNat 32 0x27 from rfl, huge 0x27 (by decide)]
                by_cases hr1 : 0x27 ≤ ci.toNat
                · refine ⟨fun _ => ?_,
                    fun hf => absurd ((decide_eq_true hr1).symm.trans hf) (by decide)⟩
                  rw [show (58 : BitVec 32) = BitVec.ofNat 32 0x3a from rfl, hule 0x3a (by decide)]
                  by_cases hr2 : ci.toNat ≤ 0x3a
                  · exact ⟨fun _ => hOkGo true (by simp [isPrintableChar, hr1, hr2]),
                      fun hf => absurd ((decide_eq_true hr2).symm.trans hf) (by decide)⟩
                  · exact ⟨fun ht => absurd ((decide_eq_false hr2).symm.trans ht) (by decide),
                      fun _ => hNotRng (by omega)⟩
                · exact ⟨fun ht => absurd ((decide_eq_false hr1).symm.trans ht) (by decide),
                    fun _ => hNotRng (by omega)⟩
              rw [show (97 : BitVec 32) = BitVec.ofNat 32 0x61 from rfl, huge 0x61 (by decide)]
              by_cases hl1 : 0x61 ≤ ci.toNat
              · refine ⟨fun _ => ?_,
                  fun hf => absurd ((decide_eq_true hl1).symm.trans hf) (by decide)⟩
                rw [show (122 : BitVec 32) = BitVec.ofNat 32 0x7a from rfl, hule 0x7a (by decide)]
                by_cases hl2 : ci.toNat ≤ 0x7a
                · exact ⟨fun _ => hOkGo true (by simp [isPrintableChar, hl1, hl2]),
                    fun hf => absurd ((decide_eq_true hl2).symm.trans hf) (by decide)⟩
                · exact ⟨fun ht => absurd ((decide_eq_false hl2).symm.trans ht) (by decide),
                    fun _ => hNotLo (by omega)⟩
              · exact ⟨fun ht => absurd ((decide_eq_false hl1).symm.trans ht) (by decide),
                  fun _ => hNotLo (by omega)⟩
            rw [show (65 : BitVec 32) = BitVec.ofNat 32 0x41 from rfl, huge 0x41 (by decide)]
            by_cases hu1 : 0x41 ≤ ci.toNat
            · refine ⟨fun _ => ?_,
                fun hf => absurd ((decide_eq_true hu1).symm.trans hf) (by decide)⟩
              rw [show (90 : BitVec 32) = BitVec.ofNat 32 0x5a from rfl, hule 0x5a (by decide)]
              by_cases hu2 : ci.toNat ≤ 0x5a
              · exact ⟨fun _ => hOkGo true (by simp [isPrintableChar, hu1, hu2]),
                  fun hf => absurd ((decide_eq_true hu2).symm.trans hf) (by decide)⟩
              · exact ⟨fun ht => absurd ((decide_eq_false hu2).symm.trans ht) (by decide),
                  fun _ => hNotUp (by omega)⟩
            · exact ⟨fun ht => absurd ((decide_eq_false hu1).symm.trans ht) (by decide),
                fun _ => hNotUp (by omega)⟩
        · have hieq : i = bs.length := by omega
          subst hieq
          have hUltF : (BitVec.ofNat 64 bs.length).ult cbs.len = false := by
            simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenFit,
              decide_eq_false_iff_not]; omega
          refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
          rw [List.drop_length, List.all_nil] at hInv
          simpa [← hInv] using hQ
    exact hLoop bs.length 0 (Nat.zero_le _) (Nat.sub_zero _).symm rfl
  · have hne13 : decide (BitVec.setWidth 32 tagBv = 19) = false := by
      rw [decide_eq_false_iff_not]; intro h; exact h13 ((bv8_zext32_eq_iff tag 0x13).mp h)
    refine ⟨fun ht => absurd (hne13.symm.trans ht) (by decide), fun _ => ?_⟩
    by_cases h16 : tag = 0x16
    · have hbv : tagBv = 0x16#8 := congrArg UInt8.toBitVec h16
      subst hbv
      have hchk : checkDirCharset bs tag = bs.all (fun b => decide (b.toNat ≤ 0x7f)) := by
        simp [checkDirCharset, h16]
      rw [hchk] at hQ
      refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
      rintro ⟨J, ⟨⟩⟩ hJ
      have hLoop : ∀ rem i, i ≤ bs.length → rem = bs.length - i →
          (bs.drop i).all (fun b => decide (b.toNat ≤ 0x7f)) =
            bs.all (fun b => decide (b.toNat ≤ 0x7f)) →
          J (BitVec.ofNat 64 i, ()) m := by
        intro rem
        induction rem using Nat.strongRecOn with
        | ind rem ih =>
          intro i hi hrem hInv
          apply hJ.1 (BitVec.ofNat 64 i, ()) m
          dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
            CmpOp.evalBits, i8, i32, i64]
          refine ⟨cbs.len, hLdLen, ?_⟩
          by_cases hlt : i < bs.length
          · have hUlt : (BitVec.ofNat 64 i).ult cbs.len = true := by
              simp only [BitVec.ult, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), decide_eq_true_eq]; omega
            refine ⟨fun _ => ?_, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
            let ci := bs[i]'hlt
            refine ⟨cbs.data, hLdData, ci.toBitVec, hLdByte i hlt, ?_⟩
            have hDrop : bs.drop i = ci :: bs.drop (i + 1) := List.drop_eq_getElem_cons hlt
            rw [hDrop, List.all_cons] at hInv
            by_cases hgt : 127 < ci.toNat
            · have hGtT : (127 : BitVec 32).ult (BitVec.setWidth 32 ci.toBitVec) = true := by
                simp only [BitVec.ult, show (127 : BitVec 32).toNat = 127 from rfl,
                  Base.bv_zext_toNat (m := 8) (n := 32) (by decide), UInt8.toNat_toBitVec,
                  decide_eq_true_eq]; exact hgt
              have hF : bs.all (fun b => decide (b.toNat ≤ 0x7f)) = false := by
                rw [← hInv]; simp [show ¬ (ci.toNat ≤ 0x7f) by omega]
              exact ⟨fun _ => by simpa [hF] using hQ,
                fun hf => absurd (hGtT.symm.trans hf) (by decide)⟩
            · have hGtF : (127 : BitVec 32).ult (BitVec.setWidth 32 ci.toBitVec) = false := by
                simp only [BitVec.ult, show (127 : BitVec 32).toNat = 127 from rfl,
                  Base.bv_zext_toNat (m := 8) (n := 32) (by decide), UInt8.toNat_toBitVec,
                  decide_eq_false_iff_not]; exact hgt
              refine ⟨fun ht => absurd (hGtF.symm.trans ht) (by decide), fun _ => ?_⟩
              have hInv' : (bs.drop (i + 1)).all (fun b => decide (b.toNat ≤ 0x7f)) =
                  bs.all (fun b => decide (b.toNat ≤ 0x7f)) := by
                rw [← hInv]; simp [show ci.toNat ≤ 0x7f by omega]
              rw [show (1 : BitVec 64) = 1#64 from rfl, bv64_add_one_eq i (by omega)]
              exact ih (bs.length - (i + 1)) (by omega) (i + 1) (by omega) rfl hInv'
          · have hieq : i = bs.length := by omega
            subst hieq
            have hUltF : (BitVec.ofNat 64 bs.length).ult cbs.len = false := by
              simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenFit,
                decide_eq_false_iff_not]; omega
            refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
            rw [List.drop_length, List.all_nil] at hInv
            simpa [← hInv] using hQ
      exact hLoop bs.length 0 (Nat.zero_le _) (Nat.sub_zero _).symm rfl
    · have hne16 : decide (BitVec.setWidth 32 tagBv = 22) = false := by
        rw [decide_eq_false_iff_not]; intro h; exact h16 ((bv8_zext32_eq_iff tag 0x16).mp h)
      refine ⟨fun ht => absurd (hne16.symm.trans ht) (by decide), fun _ => ?_⟩
      rintro ⟨J0c, ⟨⟩⟩ hJ0c
      by_cases h0c : tag = 0x0c
      · have hbv : tagBv = 0x0c#8 := congrArg UInt8.toBitVec h0c
        subst hbv
        have hchk : checkDirCharset bs (UInt8.ofBitVec 0x0c#8) = true := rfl
        exact ⟨fun _ => hJ0c.1 (1#32, ()) m
            (by dsimp only [wpRoInd, vals, Arg.val]; rw [hchk] at hQ; exact hQ),
          fun hf => absurd hf (by decide)⟩
      · have hne0c : decide (BitVec.setWidth 32 tagBv = 12) = false := by
          rw [decide_eq_false_iff_not]; intro h; exact h0c ((bv8_zext32_eq_iff tag 0x0c).mp h)
        have hchk : checkDirCharset bs (UInt8.ofBitVec tagBv) = false := by
          change checkDirCharset bs tag = false; simp [checkDirCharset, h13, h16, h0c]
        exact ⟨fun ht => absurd (hne0c.symm.trans ht) (by decide),
          fun _ => hJ0c.1 (0#32, ()) m
            (by dsimp only [wpRoInd, vals, Arg.val]; rw [hchk] at hQ; exact hQ)⟩

#assert_std3 asym_check_dir_charset_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
