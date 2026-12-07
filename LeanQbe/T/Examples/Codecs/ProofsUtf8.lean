module

public import LeanQbe.T.Examples.Codecs.Spec
public import LeanQbe.T.Examples.Codecs.Program
public import LeanQbe.T.WP
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Verified RFC 3629 UTF-8 DFA & SWAR ASCII Validator (`utf8_validate_bytes`)

FrameCalc WP correctness proof (`≤ std3`) linking `utf8_validate_bytes_body` (SWAR 16-byte /
8-byte ASCII fast path + branch-light Hoehrmann DFA tail) to `validUtf8 (bs.take len.toNat)`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option framecalc.check true

namespace LeanQbe.T.Examples.Codecs

open LeanQbe.T
open scoped LeanQbe.T.FC

@[expose] public section

/-- Functional specification of `utf8_validate_bytes`: returns `1#64` iff `bs.take len.toNat`
    is valid RFC 3629 UTF-8 (`validUtf8`), else `0#64`, without mutating memory. -/
def utf8ValidateBytesSpec : Spec [i64, i64] [i64] :=
  fun (bufPtr, len, ()) mem Q _X =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      len.toNat ≤ bs.length ∧
      bs.length ≤ 2 ^ 64 ∧
      (bytes bufPtr bs ⋆ R) mem ∧
      Q (if validUtf8 (bs.take len.toNat) then 1#64 else 0#64, ()) mem

end

public section

private def swar80 : Nat → Nat
  | 0 => 0
  | n + 1 => 128 + 256 * swar80 n

private theorem nat_testBit_eq_div2_mod (n k : Nat) :
    n.testBit k = decide (n / 2 ^ k % 2 = 1) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  exact Bool.eq_iff_iff.mpr (by simp)

private theorem nat_testBit_add_mul256_lt8 (b t : Nat) {k : Nat} (hk : k < 8) :
    (b + 256 * t).testBit k = b.testBit k := by
  rw [nat_testBit_eq_div2_mod, nat_testBit_eq_div2_mod]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact congrArg (fun x => decide (x = 1)) (by omega)

private theorem nat_testBit_add_mul256_ge8 (b t : Nat) (hb : b < 256) (k : Nat) :
    (b + 256 * t).testBit (k + 8) = t.testBit k := by
  rw [nat_testBit_eq_div2_mod, nat_testBit_eq_div2_mod, Nat.add_comm k 8, Nat.pow_add,
    ← Nat.div_div_eq_div_mul, show (b + 256 * t) / 2 ^ 8 = t by omega]

private theorem u8_lt_128_of_testBit7_false {b : Nat} (hb : b < 256)
    (h7 : b.testBit 7 = false) : b < 0x80 := by
  rw [nat_testBit_eq_div2_mod] at h7
  simp only [decide_eq_false_iff_not] at h7
  omega

private theorem int_ofBytes_nonneg_lt (bs : List UInt8) :
    0 ≤ Int.ofBytes bs ∧ Int.ofBytes bs < (2 : Int) ^ (8 * bs.length) := by
  induction bs with
  | nil => simp [Int.ofBytes]
  | cons b tl ih =>
    have hb := UInt8.toNat_lt b
    simp only [Int.ofBytes, List.foldr_cons, List.length_cons] at ih ⊢
    rw [Nat.mul_add, Nat.mul_one, Int.pow_add]
    have h256 : (2 : Int) ^ 8 = 256 := by decide
    rw [h256]
    omega

private theorem ofBytes_and_swar80_lt80 :
    ∀ (bs : List UInt8), bs.length ≤ 8 →
      (Int.ofBytes bs).toNat &&& swar80 bs.length = 0 →
      ∀ b ∈ bs, b.toNat < 0x80 := by
  intro bs
  induction bs with
  | nil => simp
  | cons b tl ih =>
    intro hlen hand x hx
    have hnonneg : 0 ≤ Int.ofBytes tl := (int_ofBytes_nonneg_lt tl).1
    have hcons : Int.ofBytes (b :: tl) = Int.ofBytes tl * 256 + (b.toNat : Int) := rfl
    have htoNat : (Int.ofBytes (b :: tl)).toNat = b.toNat + 256 * (Int.ofBytes tl).toNat := by
      rw [hcons]; omega
    have hmask : swar80 (b :: tl).length = 128 + 256 * swar80 tl.length := rfl
    rw [htoNat, hmask] at hand
    have hb256 : b.toNat < 256 := UInt8.toNat_lt b
    have h7 : b.toNat.testBit 7 = false := by
      have ht := congrArg (fun z => z.testBit 7) hand
      rw [Nat.testBit_and, nat_testBit_add_mul256_lt8 _ _ (by omega),
        nat_testBit_add_mul256_lt8 128 (swar80 tl.length) (by omega)] at ht
      have h128 : (128 : Nat).testBit 7 = true := by decide
      rw [h128, Bool.and_true] at ht
      simpa using ht
    have htlAnd : (Int.ofBytes tl).toNat &&& swar80 tl.length = 0 := by
      apply Nat.eq_of_testBit_eq
      intro k
      have ht := congrArg (fun z => z.testBit (k + 8)) hand
      rw [Nat.testBit_and,
        nat_testBit_add_mul256_ge8 b.toNat (Int.ofBytes tl).toNat hb256 k,
        nat_testBit_add_mul256_ge8 128 (swar80 tl.length) (by decide) k] at ht
      simpa [Nat.testBit_zero] using ht
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact u8_lt_128_of_testBit7_false hb256 h7
    · exact ih (by simp at hlen; omega) htlAnd x hmem

private theorem bv64_or_and_eq_zero {w0 w1 m : BitVec 64}
    (h : ((w0 ||| w1) &&& m) = 0#64) :
    (w0 &&& m) = 0#64 ∧ (w1 &&& m) = 0#64 := by
  constructor <;> apply BitVec.eq_of_toNat_eq <;> apply Nat.eq_of_testBit_eq <;> intro i
  · have ht := congrArg (fun x => x.toNat.testBit i) h
    simp only [BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_zero,
      Nat.testBit_and, Nat.testBit_or] at ht ⊢
    revert ht
    cases w0.toNat.testBit i <;> cases w1.toNat.testBit i <;>
      cases m.toNat.testBit i <;> simp
  · have ht := congrArg (fun x => x.toNat.testBit i) h
    simp only [BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_zero,
      Nat.testBit_and, Nat.testBit_or] at ht ⊢
    revert ht
    cases w0.toNat.testBit i <;> cases w1.toNat.testBit i <;>
      cases m.toNat.testBit i <;> simp

private theorem ofBytes_take8_and_swar_lt80 {bs : List UInt8} {off : Nat}
    (hoff : off + 8 ≤ bs.length)
    (hand : (BitVec.ofInt 64 (Int.ofBytes ((bs.drop off).take 8)) &&&
      0x8080808080808080#64) = 0#64) :
    ∀ b ∈ (bs.drop off).take 8, b.toNat < 0x80 := by
  have hlen : ((bs.drop off).take 8).length = 8 := by
    rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
  have hlhs := int_ofBytes_nonneg_lt ((bs.drop off).take 8)
  have hnonneg : 0 ≤ Int.ofBytes ((bs.drop off).take 8) := hlhs.1
  have hbound : Int.ofBytes ((bs.drop off).take 8) < (2 : Int) ^ 64 := by
    rw [hlen] at hlhs
    exact hlhs.2
  have hbv : (BitVec.ofInt 64 (Int.ofBytes ((bs.drop off).take 8))).toNat =
      (Int.ofBytes ((bs.drop off).take 8)).toNat := by
    rw [BitVec.toNat_ofInt]
    omega
  have htn : (Int.ofBytes ((bs.drop off).take 8)).toNat &&& swar80 8 = 0 := by
    have ht := congrArg BitVec.toNat hand
    rw [BitVec.toNat_and, hbv, show (0x8080808080808080#64 : BitVec 64).toNat = swar80 8 from rfl]
      at ht
    exact ht
  exact ofBytes_and_swar80_lt80 _ (by rw [hlen]; omega) (by rw [hlen]; exact htn)

private theorem utf8DfaRun_ascii_extend8 {bs : List UInt8} {len i : Nat}
    (hlen : len ≤ bs.length) (hi : i + 8 ≤ len)
    (hrun0 : utf8DfaRun 0 ((bs.take len).take i) = 0)
    (hand : (BitVec.ofInt 64 (Int.ofBytes ((bs.drop i).take 8)) &&&
      0x8080808080808080#64) = 0#64) :
    utf8DfaRun 0 ((bs.take len).take (i + 8)) = 0 := by
  have hall := ofBytes_take8_and_swar_lt80 (by omega) hand
  have htake : (bs.take len).take (i + 8) =
      (bs.take len).take i ++ (bs.drop i).take 8 := by
    rw [List.take_take, Nat.min_eq_left (by omega), List.take_take,
      Nat.min_eq_left (by omega), List.take_add]
  rw [htake, utf8DfaRun_append, hrun0]
  exact utf8DfaRun_ascii _ hall

private theorem utf8DfaRun_ascii_extend16 {bs : List UInt8} {len i : Nat}
    (hlen : len ≤ bs.length) (hi : i + 16 ≤ len)
    (hrun0 : utf8DfaRun 0 ((bs.take len).take i) = 0)
    (hand : ((BitVec.ofInt 64 (Int.ofBytes ((bs.drop i).take 8)) |||
      BitVec.ofInt 64 (Int.ofBytes ((bs.drop (i + 8)).take 8))) &&&
      0x8080808080808080#64) = 0#64) :
    utf8DfaRun 0 ((bs.take len).take (i + 16)) = 0 := by
  obtain ⟨h0, h1⟩ := bv64_or_and_eq_zero hand
  have hr8 := utf8DfaRun_ascii_extend8 hlen (by omega) hrun0 h0
  exact utf8DfaRun_ascii_extend8 hlen (by omega) hr8 h1

private theorem take_take_add1 {bs : List UInt8} {len i : Nat}
    (hi : i < len) (hlen : len ≤ bs.length) :
    (bs.take len).take (i + 1) = (bs.take len).take i ++ [bs[i]'(by omega)] := by
  rw [List.take_take, Nat.min_eq_left (by omega), List.take_take, Nat.min_eq_left (by omega),
    List.take_add_one, List.getElem?_eq_getElem (by omega)]
  rfl

private theorem utf8_step_false_of_state1 {bs : List UInt8} {len i : Nat}
    (hi : i < len) (hlen : len ≤ bs.length) {st : Nat}
    (hinv : st = utf8DfaRun 0 ((bs.take len).take i))
    (h1 : utf8DfaStep st (utf8ByteClass (bs[i]'(by omega))) = 1) :
    validUtf8 (bs.take len) = false := by
  rw [← validUtf8Dfa_eq_validUtf8]
  have htake : bs.take len = (bs.take len).take (i + 1) ++ (bs.take len).drop (i + 1) :=
    (List.take_append_drop (i + 1) (bs.take len)).symm
  have hnext : utf8DfaRun 0 ((bs.take len).take (i + 1)) = 1 := by
    rw [take_take_add1 hi hlen, utf8DfaRun_append, ← hinv]
    simp [utf8DfaRun, h1]
  dsimp only [validUtf8Dfa]
  rw [htake, utf8DfaRun_append, hnext, utf8DfaRun_state1]
  decide

private theorem utf8_step_run_next {bs : List UInt8} {len i : Nat}
    (hi : i < len) (hlen : len ≤ bs.length) {st : Nat}
    (hinv : st = utf8DfaRun 0 ((bs.take len).take i)) :
    utf8DfaStep st (utf8ByteClass (bs[i]'(by omega))) =
      utf8DfaRun 0 ((bs.take len).take (i + 1)) := by
  rw [take_take_add1 hi hlen, utf8DfaRun_append, ← hinv]
  rfl

private theorem ule_bv_ne0_toNat {a b : BitVec 64}
    (h : BitVec.ofNat 64 (a.ule b).toNat ≠ 0#64) : a.toNat ≤ b.toNat := by
  cases hule : a.ule b with
  | false => simp [hule] at h
  | true => simpa [BitVec.ule, BitVec.le_def] using hule

private abbrev c0Utf8ByteClsExpr (ld64 : BitVec 64) : BitVec 64 :=
  (((13133678630146146304 : BitVec 64) >>>
      ((ld64 >>> (4 : BitVec 64) <<< (2 : BitVec 64)).toNat % 64) &&& (15 : BitVec 64)) +
    BitVec.ofNat 64 (ld64 >>> (1 : BitVec 64) == (96 : BitVec 64)).toNat * (7 : BitVec 64) -
    BitVec.ofNat 64 (ld64 == (224 : BitVec 64)).toNat +
    BitVec.ofNat 64 (ld64 == (237 : BitVec 64)).toNat -
    BitVec.ofNat 64 (ld64 == (240 : BitVec 64)).toNat * (3 : BitVec 64) -
    BitVec.ofNat 64 ((ld64 - (241 : BitVec 64)).ult (3 : BitVec 64)).toNat * (2 : BitVec 64) -
    BitVec.ofNat 64 (ld64 == (244 : BitVec 64)).toNat)

private abbrev c0Utf8StepExpr (st cls : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (st == (0 : BitVec 64)).toNat *
      ((26896482046224 : BitVec 64) >>> ((cls <<< (2 : BitVec 64)).toNat % 64) &&&
        (15 : BitVec 64)) +
    ((1 : BitVec 64) - BitVec.ofNat 64 (st == (0 : BitVec 64)).toNat) *
      ((1 : BitVec 64) ^^^
        BitVec.ofNat 64
          (((33148864 : BitVec 64) >>> ((st * (3 : BitVec 64)).toNat % 64) &&&
            ((1 : BitVec 64) <<< ((cls &&& (3 : BitVec 64)).toNat % 64)) >>> (1 : BitVec 64) *
              BitVec.ofNat 64 ((cls - (1 : BitVec 64)).ult (3 : BitVec 64)).toNat) !=
            (0 : BitVec 64)).toNat *
          ((13742776336 : BitVec 64) >>> ((st <<< (2 : BitVec 64)).toNat % 64) &&&
            (3 : BitVec 64) ^^^ (1 : BitVec 64)))

private theorem c0Utf8ByteClsExpr_fin (hi lo : Fin 16) :
    c0Utf8ByteClsExpr (BitVec.ofNat 64 (16 * hi.val + lo.val)) =
      BitVec.ofNat 64 (utf8ByteClass (UInt8.ofNat (16 * hi.val + lo.val))) := by
  decide +revert

private theorem c0Utf8StepExpr_fin (s : Fin 9) (c : Fin 12) :
    c0Utf8StepExpr (BitVec.ofNat 64 s.val) (BitVec.ofNat 64 c.val) =
      BitVec.ofNat 64 (utf8DfaStep s.val c.val) := by
  decide +revert

private theorem c0Utf8Step_eq_spec {bs : List UInt8} {off : Nat} {st : BitVec 64} {ld : BitVec 8}
    (hstLt : st.toNat < 9) (hoff : off < bs.length)
    (hld : ld = BitVec.ofInt 8 (Int.ofBytes ((bs.drop off).take 1))) :
    c0Utf8StepExpr st (c0Utf8ByteClsExpr (BitVec.setWidth 64 ld)) =
      BitVec.ofNat 64 (utf8DfaStep st.toNat (utf8ByteClass (bs[off]'hoff))) := by
  have hbo : (bs[off]'hoff).toNat < 256 := UInt8.toNat_lt _
  have hb8 : ld.toNat = (bs[off]'hoff).toNat := by
    rw [hld]
    simpa using congrArg BitVec.toNat (FC.ofInt_ofBytes_take1 bs off hoff)
  have hld64 : BitVec.setWidth 64 ld = BitVec.ofNat 64 (bs[off]'hoff).toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, hb8, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hbo (by decide))]
  let hi : Fin 16 := ⟨(bs[off]'hoff).toNat / 16, by omega⟩
  let lo : Fin 16 := ⟨(bs[off]'hoff).toNat % 16, by omega⟩
  have hnat : 16 * hi.val + lo.val = (bs[off]'hoff).toNat := by dsimp [hi, lo]; omega
  have hbu : UInt8.ofNat (16 * hi.val + lo.val) = bs[off]'hoff := by
    apply UInt8.toNat_inj.mp
    simp [hnat]
  have hcls : c0Utf8ByteClsExpr (BitVec.setWidth 64 ld) =
      BitVec.ofNat 64 (utf8ByteClass (bs[off]'hoff)) := by
    rw [hld64, ← hnat, ← hbu]
    exact c0Utf8ByteClsExpr_fin hi lo
  have hstEq : st = BitVec.ofNat 64 st.toNat := BitVec.eq_of_toNat_eq (by simp)
  rw [hcls]
  exact (congrArg (fun s => c0Utf8StepExpr s (BitVec.ofNat 64 (utf8ByteClass (bs[off]'hoff))))
    hstEq).trans
      (c0Utf8StepExpr_fin ⟨st.toNat, hstLt⟩ ⟨utf8ByteClass (bs[off]'hoff), utf8ByteClass_lt _⟩)

private theorem utf8_end_valid_decide {bs : List UInt8} {len i st : BitVec 64}
    (hiEq : i.toNat = len.toNat)
    (hRunEq : st.toNat = utf8DfaRun 0 ((bs.take len.toNat).take i.toNat)) :
    validUtf8 (bs.take len.toNat) = decide (st.toNat = 0) := by
  have hrunFull : st.toNat = utf8DfaRun 0 (bs.take len.toNat) := by
    rw [hRunEq, hiEq, List.take_take, Nat.min_self]
  rw [← validUtf8Dfa_eq_validUtf8]
  dsimp only [validUtf8Dfa]
  rw [← hrunFull]
  exact Bool.eq_iff_iff.mpr (by simp)

theorem utf8ValidateBytes_wp (Γ : Env) :
    ∀ xs m Q X, utf8ValidateBytesSpec xs m Q X →
      Func.wp Γ utf8_validate_bytes_body xs m Q X := by
  rintro ⟨bufPtr, len, ⟨⟩⟩ mem Q X ⟨bs, R, hlenLe, hbsFit, hm, hQ⟩
  unfold Func.wp utf8_validate_bytes_body
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_loop_inv (ts := [i64, i64])
        (fun (st, i, ()) ml =>
          ml = mem ∧
          st.toNat < 9 ∧
          st.toNat ≠ 1 ∧
          i.toNat ≤ len.toNat ∧
          st.toNat = utf8DfaRun 0 ((bs.take len.toNat).take i.toNat))
        (fun (st, i, ()) _ => len.toNat - i.toNat)
        (fun J hJ => ?_)
        (fun J (st, i, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic =>
            refine ⟨rfl, by decide, by decide, Nat.zero_le _, ?_⟩
            simp [utf8DfaRun]
      · rcases hi with ⟨hmEq, hstLt, hstNe1, hiLe, hRunEq⟩
        subst ml
        sym =>
          fsteps_nogrp
          · tactic =>
              have hiLt : i.toNat < len.toNat := by assumption
              refine wp_join_group (ts := [i64])
                (fun (i2, ()) m2 =>
                  m2 = mem ∧
                  i.toNat ≤ i2.toNat ∧
                  i2.toNat ≤ len.toNat ∧
                  st.toNat = utf8DfaRun 0 ((bs.take len.toNat).take i2.toNat) ∧
                  (i.toNat < i2.toNat ∨ i2.toNat < len.toNat))
                (fun _Js (i2, ()) m2 ⟨hm2, hi2Ge, hi2Le, hRun2, hProg⟩ => by
                  subst m2
                  simp only [Blocks.get]
                  refine wp_join_group (ts := [i64, i64])
                    (fun (st', i', ()) m' =>
                      m' = mem ∧
                      st'.toNat < 9 ∧
                      st'.toNat ≠ 1 ∧
                      i'.toNat ≤ len.toNat ∧
                      st'.toNat = utf8DfaRun 0 ((bs.take len.toNat).take i'.toNat) ∧
                      i.toNat < i'.toNat)
                    (fun _JsT (st', i', ()) m' ⟨hm', hsL, hsN, hiL', hR', hLt'⟩ => by
                      subst m'
                      simp only [Blocks.get, wp, vals]
                      exact ih (st', i', ()) mem (by dsimp only; omega) ⟨rfl, hsL, hsN, hiL', hR'⟩)
                    (fun JsT hJsT => by
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            have hi2Lt : i2.toNat < len.toNat := by assumption
                            have hi2Idx : i2.toNat < bs.length := by omega
                            have hstep :=
                              c0Utf8Step_eq_spec (bs := bs) (off := i2.toNat) (st := st)
                                hstLt hi2Idx rfl
                            have h1 : utf8DfaStep st.toNat
                                (utf8ByteClass (bs[i2.toNat]'hi2Idx)) = 1 := by
                              have hc' : c0Utf8StepExpr st
                                  (c0Utf8ByteClsExpr (BitVec.setWidth 64
                                    (BitVec.ofInt 8 (Int.ofBytes
                                      ((bs.drop i2.toNat).take 1))))) = (1 : BitVec 64) := hc
                              rw [hstep] at hc'
                              have hlt : utf8DfaStep st.toNat
                                  (utf8ByteClass (bs[i2.toNat]'hi2Idx)) < 2 ^ 64 :=
                                Nat.lt_trans (utf8DfaStep_lt hstLt (utf8ByteClass_lt _)) (by decide)
                              have ht := congrArg BitVec.toNat hc'
                              simpa [Nat.mod_eq_of_lt hlt] using ht
                            have hfalse := utf8_step_false_of_state1 hi2Lt hlenLe hRun2 h1
                            rw [hfalse] at hQ
                            exact hQ
                        · tactic =>
                            have hi2Lt : i2.toNat < len.toNat := by assumption
                            have hi2Idx : i2.toNat < bs.length := by omega
                            have hi21 : (i2 + (1 : BitVec 64)).toNat = i2.toNat + 1 := by
                              rw [BitVec.toNat_add,
                                show ((1 : BitVec 64)).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by omega)]
                            have hstep :=
                              c0Utf8Step_eq_spec (bs := bs) (off := i2.toNat) (st := st)
                                hstLt hi2Idx rfl
                            have hstLt' := utf8DfaStep_lt hstLt
                              (utf8ByteClass_lt (bs[i2.toNat]'hi2Idx))
                            have hstMod : utf8DfaStep st.toNat
                                (utf8ByteClass (bs[i2.toNat]'hi2Idx)) < 2 ^ 64 :=
                              Nat.lt_trans hstLt' (by decide)
                            have hstepNat : (c0Utf8StepExpr st
                                (c0Utf8ByteClsExpr (BitVec.setWidth 64
                                  (BitVec.ofInt 8 (Int.ofBytes
                                    ((bs.drop i2.toNat).take 1)))))).toNat =
                                utf8DfaStep st.toNat
                                  (utf8ByteClass (bs[i2.toNat]'hi2Idx)) := by
                              rw [hstep, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstMod]
                            have hnot1 :
                                utf8DfaStep st.toNat
                                  (utf8ByteClass (bs[i2.toNat]'hi2Idx)) ≠ 1 := by
                              intro h1
                              apply hc
                              exact (show c0Utf8StepExpr st (c0Utf8ByteClsExpr (BitVec.setWidth 64
                                  (BitVec.ofInt 8 (Int.ofBytes
                                    ((bs.drop i2.toNat).take 1))))) = (1 : BitVec 64) by
                                rw [hstep, h1]; rfl)
                            have hrunN := utf8_step_run_next hi2Lt hlenLe hRun2
                            refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
                            · change (c0Utf8StepExpr st (c0Utf8ByteClsExpr _)).toNat < 9
                              rw [hstepNat]; exact hstLt'
                            · intro h1
                              have h1' : (c0Utf8StepExpr st (c0Utf8ByteClsExpr
                                  (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
                                    ((bs.drop i2.toNat).take 1)))))).toNat = 1 := h1
                              rw [hstepNat] at h1'
                              exact hnot1 h1'
                            · change (i2 + (1 : BitVec 64)).toNat ≤ len.toNat
                              rw [hi21]; omega
                            · change (c0Utf8StepExpr st (c0Utf8ByteClsExpr _)).toNat = _
                              rw [hstepNat, hi21, hrunN]
                            · change i.toNat < (i2 + (1 : BitVec 64)).toNat
                              rw [hi21]; omega
                        · tactic =>
                            exact ⟨rfl, hstLt, hstNe1, hi2Le, hRun2, by omega⟩))
                    (fun Js0 hJs0 => by
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            have hst0 : st = 0#64 := by assumption
                            rw [hst0] at hRunEq
                            refine wp_loop_inv (ts := [i64, i64])
                              (fun (i1, go16, ()) ml1 =>
                                ml1 = mem ∧
                                i.toNat ≤ i1.toNat ∧
                                i1.toNat ≤ len.toNat ∧
                                (go16 ≠ 0#64 → i1.toNat + 16 ≤ len.toNat) ∧
                                utf8DfaRun 0 ((bs.take len.toNat).take i1.toNat) = 0)
                              (fun (i1, go16, ()) _ =>
                                len.toNat - i1.toNat + (if go16 = 0#64 then 0 else 1))
                              (fun J16 hJ16 => ?_)
                              (fun J16 (i1, go16, ()) ml1 hi16 ih16 => ?_)
                            · sym =>
                                fsteps
                                tactic =>
                                  refine ⟨rfl, Nat.le_refl _, hiLe, ?_, hRunEq.symm⟩
                                  intro hne
                                  have hle := ule_bv_ne0_toNat hne
                                  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hiLe),
                                    show (16 : BitVec 64).toNat = 16 from rfl] at hle
                                  omega
                            · rcases hi16 with ⟨hm1Eq, hi1Ge, hi1Le, hgo16, hRun16⟩
                              subst ml1
                              sym =>
                                fsteps_nogrp
                                · tactic =>
                                    have hgoNe : go16 ≠ 0#64 := hc
                                    have h16B := hgo16 hgoNe
                                    have hl0 : i1.toNat + 8 ≤ bs.length := by omega
                                    have hl1 : (i1 + 8#64).toNat + 8 ≤ bs.length := by
                                      rw [BitVec.toNat_add,
                                        show (8#64 : BitVec 64).toNat = 8 from rfl,
                                        Nat.mod_eq_of_lt (by omega)]
                                      omega
                                    clear hc
                                    sym =>
                                      fsteps
                                      · tactic =>
                                          have hi16Nat :
                                              (i1 + (16 : BitVec 64)).toNat = i1.toNat + 16 := by
                                            rw [BitVec.toNat_add,
                                              show ((16 : BitVec 64)).toNat = 16 from rfl,
                                              Nat.mod_eq_of_lt (by omega)]
                                          rw [ite_eq_right hgoNe]
                                          change len.toNat - (i1 + (16 : BitVec 64)).toNat + _ < _
                                          rw [hi16Nat]
                                          split <;> omega
                                      · tactic =>
                                          have hi16Nat :
                                              (i1 + (16 : BitVec 64)).toNat = i1.toNat + 16 := by
                                            rw [BitVec.toNat_add,
                                              show ((16 : BitVec 64)).toNat = 16 from rfl,
                                              Nat.mod_eq_of_lt (by omega)]
                                          have hand0 :
                                              ((BitVec.ofInt 64 (Int.ofBytes
                                                  ((bs.drop i1.toNat).take 8)) |||
                                                BitVec.ofInt 64 (Int.ofBytes
                                                  ((bs.drop (i1.toNat + 8)).take 8))) &&&
                                                0x8080808080808080#64) = 0#64 := by
                                            have hhc :
                                                ((BitVec.ofInt 64 (Int.ofBytes
                                                    ((bs.drop i1.toNat).take 8)) |||
                                                  BitVec.ofInt 64 (Int.ofBytes
                                                    ((bs.drop (i1.toNat + 8)).take 8))) &&&
                                                  (0x8080808080808080 : BitVec 64)) =
                                                  (0 : BitVec 64) := hc
                                            simpa only [
                                              show (0x8080808080808080 : BitVec 64) =
                                                0x8080808080808080#64 from rfl,
                                              show (0 : BitVec 64) = 0#64 from rfl] using hhc
                                          have hRNext :=
                                            utf8DfaRun_ascii_extend16 hlenLe h16B hRun16 hand0
                                          change _ ∧ i.toNat ≤ (i1 + (16 : BitVec 64)).toNat ∧
                                            (i1 + (16 : BitVec 64)).toNat ≤ len.toNat ∧
                                            (BitVec.ofNat 64 (((16 : BitVec 64)).ule
                                              (len - (i1 + (16 : BitVec 64)))).toNat ≠ 0#64 →
                                              (i1 + (16 : BitVec 64)).toNat + 16 ≤ len.toNat) ∧
                                            utf8DfaRun 0 ((bs.take len.toNat).take
                                              (i1 + (16 : BitVec 64)).toNat) = 0
                                          refine ⟨rfl, by rw [hi16Nat]; omega,
                                            by rw [hi16Nat]; omega, ?_,
                                            by rw [hi16Nat]; exact hRNext⟩
                                          intro hne
                                          have hle := ule_bv_ne0_toNat hne
                                          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                                              (by rw [hi16Nat]; omega)),
                                            show ((16 : BitVec 64)).toNat = 16 from rfl,
                                            hi16Nat] at hle
                                          omega
                                      · tactic =>
                                          rw [ite_eq_right hgoNe,
                                            show (0 : BitVec 64) = 0#64 from rfl]
                                          simp
                                      · tactic =>
                                          refine ⟨rfl, hi1Ge, hi1Le,
                                            fun h => False.elim (h rfl), hRun16⟩
                                · tactic =>
                                    refine wp_loop_inv (ts := [i64, i64])
                                      (fun (i2, go8, ()) ml2 =>
                                        ml2 = mem ∧
                                        i.toNat ≤ i2.toNat ∧
                                        i2.toNat ≤ len.toNat ∧
                                        (go8 ≠ 0#64 → i2.toNat + 8 ≤ len.toNat) ∧
                                        utf8DfaRun 0 ((bs.take len.toNat).take i2.toNat) = 0)
                                      (fun (i2, go8, ()) _ =>
                                        len.toNat - i2.toNat + (if go8 = 0#64 then 0 else 1))
                                      (fun J8 hJ8 => ?_)
                                      (fun J8 (i2, go8, ()) ml2 hi8 ih8 => ?_)
                                    · sym =>
                                        fsteps
                                        tactic =>
                                          refine ⟨rfl, hi1Ge, hi1Le, ?_, hRun16⟩
                                          intro hne
                                          have hle := ule_bv_ne0_toNat hne
                                          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hi1Le),
                                            show (8 : BitVec 64).toNat = 8 from rfl] at hle
                                          omega
                                    · rcases hi8 with ⟨hm2Eq, hi2Ge, hi2Le, hgo8, hRun8⟩
                                      subst ml2
                                      sym =>
                                        fsteps_nogrp
                                        · tactic =>
                                            have hgo8Ne : go8 ≠ 0#64 := hc
                                            have h8B := hgo8 hgo8Ne
                                            have hl0 : i2.toNat + 8 ≤ bs.length := by omega
                                            clear hc
                                            sym =>
                                              fsteps
                                              · tactic =>
                                                  have hi8Nat :
                                                      (i2 + (8 : BitVec 64)).toNat =
                                                        i2.toNat + 8 := by
                                                    rw [BitVec.toNat_add,
                                                      show ((8 : BitVec 64)).toNat = 8 from rfl,
                                                      Nat.mod_eq_of_lt (by omega)]
                                                  rw [ite_eq_right hgo8Ne]
                                                  change len.toNat -
                                                    (i2 + (8 : BitVec 64)).toNat + _ < _
                                                  rw [hi8Nat]
                                                  split <;> omega
                                              · tactic =>
                                                  have hi8Nat :
                                                      (i2 + (8 : BitVec 64)).toNat =
                                                        i2.toNat + 8 := by
                                                    rw [BitVec.toNat_add,
                                                      show ((8 : BitVec 64)).toNat = 8 from rfl,
                                                      Nat.mod_eq_of_lt (by omega)]
                                                  have hand0 :
                                                      (BitVec.ofInt 64 (Int.ofBytes
                                                          ((bs.drop i2.toNat).take 8)) &&&
                                                        0x8080808080808080#64) = 0#64 := by
                                                    have hhc :
                                                        (BitVec.ofInt 64 (Int.ofBytes
                                                            ((bs.drop i2.toNat).take 8)) &&&
                                                          (0x8080808080808080 : BitVec 64)) =
                                                          (0 : BitVec 64) := hc
                                                    simpa only [
                                                      show (0x8080808080808080 : BitVec 64) =
                                                        0x8080808080808080#64 from rfl,
                                                      show (0 : BitVec 64) = 0#64 from rfl]
                                                        using hhc
                                                  have hRNext :=
                                                    utf8DfaRun_ascii_extend8 hlenLe h8B hRun8 hand0
                                                  change _ ∧
                                                    i.toNat ≤ (i2 + (8 : BitVec 64)).toNat ∧
                                                    (i2 + (8 : BitVec 64)).toNat ≤ len.toNat ∧
                                                    (BitVec.ofNat 64 (((8 : BitVec 64)).ule
                                                      (len - (i2 + (8 : BitVec 64)))).toNat ≠
                                                        0#64 →
                                                      (i2 + (8 : BitVec 64)).toNat + 8 ≤
                                                        len.toNat) ∧
                                                    utf8DfaRun 0 ((bs.take len.toNat).take
                                                      (i2 + (8 : BitVec 64)).toNat) = 0
                                                  refine ⟨rfl, by rw [hi8Nat]; omega,
                                                    by rw [hi8Nat]; omega, ?_,
                                                    by rw [hi8Nat]; exact hRNext⟩
                                                  intro hne
                                                  have hle := ule_bv_ne0_toNat hne
                                                  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                                                      (by rw [hi8Nat]; omega)),
                                                    show ((8 : BitVec 64)).toNat = 8 from rfl,
                                                    hi8Nat] at hle
                                                  omega
                                              · tactic =>
                                                  rw [ite_eq_right hgo8Ne,
                                                    show (0 : BitVec 64) = 0#64 from rfl]
                                                  simp
                                              · tactic =>
                                                  refine ⟨rfl, hi2Ge, hi2Le,
                                                    fun h => False.elim (h rfl), hRun8⟩
                                        · tactic =>
                                            exact ⟨rfl, hi2Ge, hi2Le,
                                              by rw [hst0, show (0#64 : BitVec 64).toNat = 0
                                                from rfl, hRun8],
                                              (if h : i.toNat < i2.toNat then Or.inl h
                                               else Or.inr (by omega))⟩
                        · tactic =>
                            exact ⟨rfl, Nat.le_refl _, hiLe, hRunEq, Or.inr hiLt⟩)
          · tactic =>
              have hv := utf8_end_valid_decide (by omega) hRunEq
              have hst0 : st = 0#64 := hc
              have hv1 : validUtf8 (bs.take len.toNat) = true := by rw [hv, hst0]; decide
              simpa [hv1, show (1 : BitVec 64) = 1#64 from rfl] using hQ
          · tactic =>
              have hv := utf8_end_valid_decide (by omega) hRunEq
              have hstNe0 : st.toNat ≠ 0 := by
                intro h0; apply hc; apply BitVec.eq_of_toNat_eq; simp [h0]
              have hv0 : validUtf8 (bs.take len.toNat) = false := by
                rw [hv]; exact decide_eq_false hstNe0
              simpa [hv0, show (0 : BitVec 64) = 0#64 from rfl] using hQ

end

end LeanQbe.T.Examples.Codecs
