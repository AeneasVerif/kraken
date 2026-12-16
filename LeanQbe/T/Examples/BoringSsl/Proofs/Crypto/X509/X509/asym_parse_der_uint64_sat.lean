/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.Basic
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
# FrameCalc WP Proof for `asym_parse_der_uint64_sat`

Proves `asym_parse_der_uint64_sat_wp` against `asymParseDerUint64SatSpec ro` (saturating big-endian
DER unsigned 64-bit integer parser).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open scoped LeanQbe.T.FC

private theorem foldl_be_lt : ∀ (bs : List UInt8) (acc : Nat),
    bs.foldl (fun a b => a * 256 + b.toNat) acc < (acc + 1) * 256 ^ bs.length
  | [], acc => by simp
  | b :: rest, acc => by
    simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
    have hlt := foldl_be_lt rest (acc * 256 + b.toNat)
    have hb : b.toNat < 256 := b.toBitVec.isLt
    have hmul : (acc * 256 + b.toNat + 1) * 256 ^ rest.length ≤
        (acc + 1) * (256 ^ rest.length * 256) := by
      have h1 : acc * 256 + b.toNat + 1 ≤ (acc + 1) * 256 := by omega
      have h2 := Nat.mul_le_mul_right (256 ^ rest.length) h1
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h2
    omega

private theorem bv64_shl8_or_u8 (acc : Nat) (b : UInt8) (hacc : acc < 2 ^ 56) :
    ((BitVec.ofNat 64 acc <<< ((BitVec.signExtend 64 (8 : BitVec 32)).toNat % 64)) |||
      BitVec.setWidth 64 b.toBitVec) = BitVec.ofNat 64 (acc * 256 + b.toNat) := by
  have hsh : (BitVec.signExtend 64 (8 : BitVec 32)).toNat % 64 = 8 := by decide
  rw [hsh]
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have h56lt64 : 2 ^ 56 < 2 ^ 64 := by decide
  have hacc64 : acc < 2 ^ 64 := Nat.lt_trans hacc h56lt64
  have hpow64 : 2 ^ 56 * 2 ^ 8 = 2 ^ 64 := by decide
  have hprod : acc * 2 ^ 8 < 2 ^ 64 :=
    hpow64 ▸ Nat.mul_lt_mul_of_pos_right hacc (by decide : 0 < 2 ^ 8)
  have hsum : acc * 256 + b.toNat < 2 ^ 64 := by
    have h1 : (acc + 1) * 256 ≤ 2 ^ 56 * 256 := Nat.mul_le_mul_right 256 hacc
    rw [Nat.add_mul, Nat.one_mul] at h1
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _) (hpow64 ▸ h1)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, bv8_zext64_toNat,
    Nat.mod_eq_of_lt hacc64, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hprod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hsum, show acc * 2 ^ 8 = acc <<< 8 from (Nat.shiftLeft_eq acc 8).symm,
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega : b.toNat < 2 ^ 8), Nat.shiftLeft_eq]

/-- Canonical FrameCalc V2.9 WP proof for `asym_parse_der_uint64_sat`. -/
public theorem asym_parse_der_uint64_sat_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hInt : Γ.Has "asym_is_valid_der_integer" (asymIsValidDerIntegerSpec ro)) :
    ∀ a m Q X, asymParseDerUint64SatSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ asym_parse_der_uint64_sat_body a m Q X := by
  rintro ⟨inPtr, outPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd asym_parse_der_uint64_sat_body
  dsimp only [asymParseDerUint64SatSpec] at hspec
  by_cases ho0 : outPtr = 0#64
  · subst ho0; rw [ite_eq_left (Or.inl rfl)] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne ho0 ?_
  by_cases hi0 : inPtr = 0#64
  · subst hi0; rw [ite_eq_left (Or.inr rfl)] at hspec
    refine wpRoInd_call_has hInt (fun r m' => r.1 = 0#32 ∧ m' = m) ?_ ?_
    · dsimp only [asymIsValidDerIntegerSpec, vals, Arg.val]; rw [ite_eq_left rfl]; exact ⟨rfl, rfl⟩
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr; subst m'; exact wpRoInd_jnz_ne0_0 hspec
  rw [ite_eq_right (by intro h; rcases h with h | h; exact ho0 h; exact hi0 h)] at hspec
  obtain ⟨cbs, R0, hmCbs, hBody⟩ := hspec
  have hLdData : loadVal (roLoadMem ro.mem m) i64 inPtr = some cbs.data := load_cbs_data_ro hmCbs
  have hLdLen : loadVal (roLoadMem ro.mem m) i64 (inPtr + 8#64) = some cbs.len :=
    load_cbs_len_ro hmCbs
  by_cases hl0 : cbs.len = 0#64
  · rw [ite_eq_left hl0] at hBody
    refine wpRoInd_call_has hInt (fun r m' => r.1 = 0#32 ∧ m' = m) ?_ ?_
    · dsimp only [asymIsValidDerIntegerSpec, vals, Arg.val]
      rw [ite_eq_right hi0]; refine ⟨cbs, R0, hmCbs, ?_⟩
      rw [ite_eq_left hl0]; exact ⟨rfl, rfl⟩
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst hr; subst m'; exact wpRoInd_jnz_ne0_0 hBody
  rw [ite_eq_right hl0] at hBody
  obtain ⟨bs, hbsLen, hbsM, hMatch⟩ := hBody
  have hbsFit : bs.length < 2 ^ 64 := hbsLen ▸ cbs.len.isLt
  have hOneNe : (1#32 : BitVec 32) ≠ 0#32 := by decide
  refine wpRoInd_call_has hInt
    (fun r m' => r.1 = (if derIntegerValid bs true then 1#32 else 0#32) ∧ m' = m) ?_ ?_
  · dsimp only [asymIsValidDerIntegerSpec, vals, Arg.val]
    rw [ite_eq_right hi0]; refine ⟨cbs, R0, hmCbs, ?_⟩
    rw [ite_eq_right hl0]; exact ⟨bs, hbsLen, hbsM, by simp [hOneNe]⟩
  · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst m'; subst hr
    cases hVal : derIntegerValid bs true with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hNone : parseDerUint64Sat bs = none := by simp [parseDerUint64Sat, hVal]
      rw [hNone] at hMatch; exact wpRoInd_jnz_ne0_0 hMatch
    | true =>
      simp only [↓reduceIte]; refine wpRoInd_jnz_ne0_1 ?_
      have hPos : 0 < bs.length := by
        have : cbs.len.toNat ≠ 0 := fun hz => hl0 (BitVec.eq_of_toNat_eq hz); omega
      have hLdByte : ∀ (i : Nat) (hi : i < bs.length),
          loadVal (roLoadMem ro.mem m) i8 (cbs.data + BitVec.ofNat 64 i) =
            some (bs[i]'hi).toBitVec :=
        fun i hi => load_byte_of_bytesReadable hbsM hi hbsFit
      let offN : Nat := if decide (bs.length > 1) && bs.getD 0 0 == 0x00 then 1 else 0
      have hoffLe : offN ≤ bs.length := by dsimp only [offN]; split <;> omega
      have hbodyEq : (if decide (bs.length > 1) && bs.getD 0 0 == 0x00 then bs.drop 1 else bs) =
          bs.drop offN := by
        dsimp only [offN]; split <;> simp
      refine wpRoInd_join_group (fun r mj => mj = m ∧ r.1 = BitVec.ofNat 64 offN) ?_ ?_
      · rintro _ ⟨offBv, ⟨⟩⟩ mj ⟨hmj, hoffEq⟩; subst mj; subst hoffEq
        dsimp only [Blocks.get, wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
          liftCmp, CmpOp.evalBits, i8, i32, i64]
        refine ⟨cbs.len, hLdLen, ?_⟩
        have hOffLt : offN < 2 ^ 64 := by omega
        have hRemEq : (cbs.len - BitVec.ofNat 64 offN).toNat = bs.length - offN := by
          have hle : BitVec.ofNat 64 offN ≤ cbs.len := by
            rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOffLt]; omega
          rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOffLt, hbsLen]
        have hDropLen : (bs.drop offN).length = bs.length - offN := List.length_drop
        by_cases hGt8 : bs.length - offN > 8
        · have hParse : parseDerUint64Sat bs = some (2 ^ 64 - 1) := by
            unfold parseDerUint64Sat; rw [hVal]; dsimp only; rw [hbodyEq]
            simp [hDropLen, hGt8]
          rw [hParse] at hMatch; obtain ⟨R, hmOut, hQOk⟩ := hMatch
          obtain ⟨oldV, hmCell⟩ := region_to_cell64 hmOut
          have hUgt : (8#64 : BitVec 64).ult (cbs.len - BitVec.ofNat 64 offN) = true := by
            simp only [BitVec.ult, show (8#64 : BitVec 64).toNat = 8 from rfl, hRemEq,
              decide_eq_true_eq]; exact hGt8
          refine ⟨fun _ => ?_, fun hf => absurd (hUgt.symm.trans hf) (by decide)⟩
          obtain ⟨hs, hm'⟩ := store_cell64 (0xffffffffffffffff#64) hmCell
          have hSat : BitVec.ofNat 64 (2 ^ 64 - 1) = 0xffffffffffffffff#64 := by decide
          exact ⟨hs, hQOk _ (hSat.symm ▸ hm')⟩
        · have hLe8 : bs.length - offN ≤ 8 := by omega
          let body := bs.drop offN
          have hBodyLen : body.length = bs.length - offN := hDropLen
          have hParse : parseDerUint64Sat bs =
              some (body.foldl (fun acc b => acc * 256 + b.toNat) 0) := by
            unfold parseDerUint64Sat; rw [hVal]; dsimp only; rw [hbodyEq]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hDropLen,
              show ¬ (bs.length - offN > 8) by omega, decide_false, body]
          rw [hParse] at hMatch; obtain ⟨R, hmOut, hQOk⟩ := hMatch
          obtain ⟨oldV, hmCell⟩ := region_to_cell64 hmOut
          have hUgt : (8#64 : BitVec 64).ult (cbs.len - BitVec.ofNat 64 offN) = false := by
            simp only [BitVec.ult, show (8#64 : BitVec 64).toNat = 8 from rfl, hRemEq,
              decide_eq_false_iff_not]; omega
          refine ⟨fun ht => absurd (hUgt.symm.trans ht) (by decide), fun _ => ?_⟩
          refine wpRoInd_loop_pure (α := Nat)
            (proj := fun k => (BitVec.ofNat 64 ((body.take k).foldl (fun a b => a * 256 + b.toNat)
              0), BitVec.ofNat 64 (offN + k), ()))
            (μ := fun k => body.length - k) (Inv := fun k => k ≤ body.length)
            (hentry := fun J hJ => by
              dsimp only [wpRoInd, vals, Arg.val]
              simpa [Nat.add_zero] using hJ 0 (Nat.zero_le _))
            (hbody := fun J k hk ih => by
              dsimp only [Blocks.get, wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val,
                lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64]
              refine ⟨cbs.len, hLdLen, ?_⟩
              have hKlt : offN + k ≤ bs.length := by omega
              by_cases hlt : k < body.length
              · have hUlt : (BitVec.ofNat 64 (offN + k)).ult cbs.len = true := by
                  simp only [BitVec.ult, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : offN + k < 2 ^ 64), decide_eq_true_eq]; omega
                refine ⟨fun _ => ?_, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
                refine ⟨cbs.data, hLdData, ?_⟩
                have hIdx : offN + k < bs.length := by omega
                refine ⟨(bs[offN + k]'hIdx).toBitVec, hLdByte (offN + k) hIdx, ?_⟩
                dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val,
                  lift1, lift2, i8, i32, i64]
                have hAccLt : (body.take k).foldl (fun a b => a * 256 + b.toNat) 0 < 2 ^ 56 := by
                  have h1 := foldl_be_lt (body.take k) 0
                  have htl : (body.take k).length = k := List.length_take_of_le hk
                  have hp : 256 ^ k ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
                  have hp2 : 256 ^ 7 = 2 ^ 56 := by decide
                  rw [htl, Nat.zero_add, Nat.one_mul] at h1; omega
                have hStep : (body.take (k + 1)).foldl (fun a b => a * 256 + b.toNat) 0 =
                    (body.take k).foldl (fun a b => a * 256 + b.toNat) 0 * 256 +
                      (bs[offN + k]'hIdx).toNat := by
                  rw [List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons,
                    List.foldl_nil]
                  simp [body]
                have hAdd1 : BitVec.ofNat 64 (offN + k) + BitVec.signExtend 64 (1 : BitVec 32) =
                    BitVec.ofNat 64 (offN + (k + 1)) := by
                  rw [show (1 : BitVec 32) = 1#32 from rfl, Base.bv64_signExtend_one]
                  apply BitVec.eq_of_toNat_eq
                  simp [BitVec.toNat_add, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : offN + k < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : offN + (k + 1) < 2 ^ 64)]
                  omega
                rw [bv64_shl8_or_u8 _ _ hAccLt, ← hStep, hAdd1]
                exact ih (k + 1) (by omega) (by omega)
              · have hkEq : k = body.length := by omega
                subst hkEq
                have hUlt : (BitVec.ofNat 64 (offN + body.length)).ult cbs.len = false := by
                  simp only [BitVec.ult, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : offN + body.length < 2 ^ 64),
                    decide_eq_false_iff_not]; omega
                refine ⟨fun ht => absurd (hUlt.symm.trans ht) (by decide), fun _ => ?_⟩
                rw [List.take_length]
                obtain ⟨hs, hm'⟩ := store_cell64
                  (BitVec.ofNat 64 (body.foldl (fun a b => a * 256 + b.toNat) 0)) hmCell
                exact ⟨hs, hQOk _ hm'⟩)
      · intro J hJ
        dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
          CmpOp.evalBits, i8, i32, i64]
        refine ⟨cbs.len, hLdLen, ?_⟩
        by_cases hGt1 : bs.length > 1
        · have hUgt1 : (1#64 : BitVec 64).ult cbs.len = true := by
            simp only [BitVec.ult, show (1#64 : BitVec 64).toNat = 1 from rfl, decide_eq_true_eq]
            omega
          refine ⟨fun _ => ?_, fun hf => absurd (hUgt1.symm.trans hf) (by decide)⟩
          refine ⟨cbs.data, hLdData, ?_⟩
          have hb0 := hLdByte 0 hPos
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hb0
          refine ⟨(bs[0]'hPos).toBitVec, by
            rw [show (0 : BitVec 32) = 0#32 from rfl, Base.bv64_signExtend_zero, BitVec.add_zero]
            exact hb0, ?_⟩
          have hGet0 : bs.getD 0 0 = bs[0]'hPos := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hPos]
          by_cases hz0 : bs[0]'hPos = 0x00
          · have hEq0 : (BitVec.setWidth 32 (bs[0]'hPos).toBitVec == 0#32) = true := by
              rw [hz0]; rfl
            exact ⟨fun _ => hJ (1#64, ()) m
                ⟨rfl, by dsimp only [offN]; rw [hGet0, hz0]; simp [hGt1]⟩,
              fun hf => absurd (hEq0.symm.trans hf) (by decide)⟩
          · have hNe0 : (BitVec.setWidth 32 (bs[0]'hPos).toBitVec == 0#32) = false := by
              rw [beq_eq_false_iff_ne]; intro heq
              exact hz0 ((bv8_zext32_eq_iff (bs[0]'hPos) 0x00).mp heq)
            exact ⟨fun ht => absurd (hNe0.symm.trans ht) (by decide),
              fun _ => hJ (0#64, ()) m ⟨rfl, by dsimp only [offN]; rw [hGet0]; simp [hGt1, hz0]⟩⟩
        · have hUgt1 : (1#64 : BitVec 64).ult cbs.len = false := by
            simp only [BitVec.ult, show (1#64 : BitVec 64).toNat = 1 from rfl,
              decide_eq_false_iff_not]; omega
          exact ⟨fun ht => absurd (hUgt1.symm.trans ht) (by decide),
            fun _ => hJ (0#64, ()) m ⟨rfl, by simp [offN, hGt1]⟩⟩

#assert_std3 asym_parse_der_uint64_sat_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
