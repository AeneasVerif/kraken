/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.Wire.FormatLemmas
public import LeanQbe.T.Examples.Cpc.Wire.Codec
public import Init.Data.Rat.Basic
import Init.Data.Rat.Lemmas

/-!
# `CPC1` Binary Wire Decoders, Serializers, and Exact Round-Trip (`Cpc.Wire.Decode`)

Total, linear-time (`O(|bytes|)`), `O(1)`-stack binary decoders and canonical serializers for
`CPC1` (`PROB`, `in0 = PROB ‖ ROM`, and `CERT`) buffers per Ruling 2 of
`final_cpc_phased_plan_fable.md`.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false

namespace LeanQbe.T.Examples.Cpc.Wire

/-! ## 1. Record-Level & Chunk-Level Round-Trip Lemmas (`<= std3`) -/

public section

private theorem nat_le_ble {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h
private theorem nat_lt_ble {a b : Nat} (h : Nat.ble (a + 1) b = true) : a < b :=
  Nat.le_of_ble_eq_true h
private theorem add_succ_comm (a b : Nat) : a + (b + 1) = (a + 1) + b :=
  (Nat.add_succ a b).trans (Nat.succ_add a b).symm
private theorem one_lt_pow64 : 1 < 2 ^ 64 := Nat.one_lt_pow (Nat.succ_ne_zero 63) Nat.one_lt_two
private theorem pos_pow64 : 0 < 2 ^ 64 := Nat.lt_trans Nat.zero_lt_one one_lt_pow64

private theorem bv_getLsbD_ge {w : Nat} (x : BitVec w) {j : Nat} (h : w ≤ j) :
    x.getLsbD j = false := by
  rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right Nat.zero_lt_two h))]
  rfl

private theorem u8_u32_bit_ge8 (b : UInt8) {j : Nat} (h : 8 ≤ j) :
    b.toUInt32.toBitVec.getLsbD j = false := by
  rw [UInt8.toBitVec_toUInt32, BitVec.getLsbD_setWidth, bv_getLsbD_ge b.toBitVec h, Bool.and_false]

private theorem u8_shl_bit_lt (b : UInt8) (k : UInt32) (s : Nat) {j : Nat}
    (hs : (k.toBitVec % 32).toNat = s) (h : j < s) :
    (b.toUInt32 <<< k).toBitVec.getLsbD j = false := by
  rw [UInt32.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft, hs,
      decide_eq_true h, Bool.not_true, Bool.and_false, Bool.false_and]

private theorem u8_shl_bit_ge (b : UInt8) (k : UInt32) (s : Nat) {j : Nat}
    (hs : (k.toBitVec % 32).toNat = s) (h : s + 8 ≤ j) :
    (b.toUInt32 <<< k).toBitVec.getLsbD j = false := by
  rw [UInt32.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft, hs,
      u8_u32_bit_ge8 b (Nat.le_sub_of_add_le' h), Bool.and_false]

private theorem u8_shl_bit_hit (b : UInt8) (k : UInt32) (s : Nat) {i : Nat}
    (hs : (k.toBitVec % 32).toNat = s) (hi : i < 8) (hlt : s + i < 32) :
    (b.toUInt32 <<< k).toBitVec.getLsbD (s + i) = b.toBitVec.getLsbD i := by
  rw [UInt32.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft, hs,
      decide_eq_true hlt, decide_eq_false (Nat.not_lt_of_le (Nat.le_add_right s i)),
      Bool.not_false, Bool.and_true, Bool.true_and, Nat.add_sub_cancel_left,
      UInt8.toBitVec_toUInt32, BitVec.getLsbD_setWidth,
      decide_eq_true (Nat.lt_trans hi (nat_lt_ble rfl)), Bool.true_and]

private theorem u32_pack_bit (b0 b1 b2 b3 : UInt8) (j : Nat) :
    (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) |||
      (b3.toUInt32 <<< 24)).toBitVec.getLsbD j =
    (b0.toUInt32.toBitVec.getLsbD j || (b1.toUInt32 <<< 8).toBitVec.getLsbD j ||
      (b2.toUInt32 <<< 16).toBitVec.getLsbD j || (b3.toUInt32 <<< 24).toBitVec.getLsbD j) := by
  rw [UInt32.toBitVec_or, UInt32.toBitVec_or, UInt32.toBitVec_or,
      BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or]

private theorem u32_shr_u8_bit (w k : UInt32) (s : Nat) (hs : (k.toBitVec % 32).toNat = s)
    {i : Nat} (hi : i < 8) :
    (w >>> k).toUInt8.toBitVec.getLsbD i = w.toBitVec.getLsbD (s + i) := by
  rw [UInt32.toBitVec_toUInt8, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
      UInt32.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, hs]

private theorem u32_bytes_eq (b0 b1 b2 b3 : UInt8) :
    u32ToBytesLE (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) |||
      (b3.toUInt32 <<< 24)) = [b0, b1, b2, b3] := by
  have h0 : (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) |||
      (b3.toUInt32 <<< 24)).toUInt8 = b0 := by
    refine UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
    rw [UInt32.toBitVec_toUInt8, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
        u32_pack_bit, UInt8.toBitVec_toUInt32, BitVec.getLsbD_setWidth,
        decide_eq_true (Nat.lt_trans hi (nat_lt_ble rfl)), Bool.true_and,
        u8_shl_bit_lt b1 8 8 rfl hi, u8_shl_bit_lt b2 16 16 rfl (Nat.lt_trans hi (nat_lt_ble rfl)),
        u8_shl_bit_lt b3 24 24 rfl (Nat.lt_trans hi (nat_lt_ble rfl)),
        Bool.or_false, Bool.or_false, Bool.or_false]
  have h1 : ((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) |||
      (b3.toUInt32 <<< 24)) >>> 8).toUInt8 = b1 := by
    refine UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
    have hlt16 : 8 + i < 16 := Nat.add_lt_add_left hi 8
    rw [u32_shr_u8_bit _ 8 8 rfl hi, u32_pack_bit, u8_u32_bit_ge8 b0 (Nat.le_add_right 8 i),
        u8_shl_bit_hit b1 8 8 rfl hi (Nat.lt_trans hlt16 (nat_lt_ble rfl)),
        u8_shl_bit_lt b2 16 16 rfl hlt16,
        u8_shl_bit_lt b3 24 24 rfl (Nat.lt_trans hlt16 (nat_lt_ble rfl)),
        Bool.false_or, Bool.or_false, Bool.or_false]
  have h2 : ((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) |||
      (b3.toUInt32 <<< 24)) >>> 16).toUInt8 = b2 := by
    refine UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
    have hlt24 : 16 + i < 24 := Nat.add_lt_add_left hi 16
    rw [u32_shr_u8_bit _ 16 16 rfl hi, u32_pack_bit,
        u8_u32_bit_ge8 b0 (Nat.le_trans (nat_le_ble rfl) (Nat.le_add_right 16 i)),
        u8_shl_bit_ge b1 8 8 rfl (Nat.le_add_right 16 i),
        u8_shl_bit_hit b2 16 16 rfl hi (Nat.lt_trans hlt24 (nat_lt_ble rfl)),
        u8_shl_bit_lt b3 24 24 rfl hlt24, Bool.false_or, Bool.false_or, Bool.or_false]
  have h3 : ((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) |||
      (b3.toUInt32 <<< 24)) >>> 24).toUInt8 = b3 := by
    refine UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
    rw [u32_shr_u8_bit _ 24 24 rfl hi, u32_pack_bit,
        u8_u32_bit_ge8 b0 (Nat.le_trans (nat_le_ble rfl) (Nat.le_add_right 24 i)),
        u8_shl_bit_ge b1 8 8 rfl (Nat.le_trans (nat_le_ble rfl) (Nat.le_add_right 24 i)),
        u8_shl_bit_ge b2 16 16 rfl (Nat.le_add_right 24 i),
        u8_shl_bit_hit b3 24 24 rfl hi (Nat.add_lt_add_left hi 24),
        Bool.false_or, Bool.false_or, Bool.false_or]
  dsimp only [u32ToBytesLE]; rw [h0, h1, h2, h3]

theorem toBytesLE_of_u32OfBytesLE? {bs : List UInt8} {x : UInt32}
    (h : u32OfBytesLE? bs = some x) : u32ToBytesLE x = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rest⟩⟩⟩⟩⟩
  all_goals first | (cases h; exact u32_bytes_eq b0 b1 b2 b3) | cases h

private theorem u64_lo_u32 (lo hi : UInt32) :
    (lo.toUInt64 ||| (hi.toUInt64 <<< 32)).toUInt32 = lo := by
  refine UInt32.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hlt => ?_)
  rw [UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth, decide_eq_true hlt, Bool.true_and,
      UInt64.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth,
      decide_eq_true (Nat.lt_trans hlt (nat_lt_ble rfl)), Bool.true_and,
      UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft,
      show (UInt64.toBitVec 32 % 64).toNat = 32 from rfl,
      decide_eq_true hlt, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]

private theorem u64_hi_u32 (lo hi : UInt32) :
    ((lo.toUInt64 ||| (hi.toUInt64 <<< 32)) >>> 32).toUInt32 = hi := by
  refine UInt32.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hlt => ?_)
  rw [UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth, decide_eq_true hlt, Bool.true_and,
      UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight,
      show (UInt64.toBitVec 32 % 64).toNat = 32 from rfl,
      UInt64.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth,
      bv_getLsbD_ge lo.toBitVec (Nat.le_add_right 32 i), Bool.and_false, Bool.false_or,
      UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft,
      show (UInt64.toBitVec 32 % 64).toNat = 32 from rfl,
      decide_eq_true (Nat.add_lt_add_left hlt 32),
      decide_eq_false (Nat.not_lt_of_le (Nat.le_add_right 32 i)),
      Bool.not_false, Bool.and_true, Bool.true_and, Nat.add_sub_cancel_left,
      UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth,
      decide_eq_true (Nat.lt_trans hlt (nat_lt_ble rfl)), Bool.true_and]

theorem toBytesLE_of_u64OfBytesLE? {bs : List UInt8} {x : UInt64}
    (h : u64OfBytesLE? bs = some x) : u64ToBytesLE x = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first
    | (cases h; dsimp only [u64ToBytesLE]; rw [u64_lo_u32, u64_hi_u32, u32_bytes_eq, u32_bytes_eq]
       rfl)
    | cases h

theorem toBytesLE_of_rawRecordOfBytesLE? {bs : List UInt8} {r : RawRecord}
    (h : RawRecord.ofBytesLE? bs = some r) : r.toBytesLE = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first
    | (cases h; dsimp only [RawRecord.toBytesLE]
       rw [u32_bytes_eq, u32_bytes_eq, u32_bytes_eq, u32_bytes_eq]; rfl)
    | cases h

private theorem dite_eq_tag {α β : Type} {w c : α} [Decidable (w = c)] {x : β} {f : β → α}
    {t : w = c → Option β} {e : ¬w = c → Option β} (h : dite (w = c) t e = some x)
    (ht : ∀ hw : w = c, t hw = some x → f x = c)
    (hf : ∀ hne : ¬w = c, e hne = some x → f x = w) : f x = w := by
  by_cases hw : w = c
  · rw [dite_eq_left hw] at h; exact (ht hw h).trans hw.symm
  · rw [dite_eq_right hw] at h; exact hf hw h

theorem toUInt32_of_sortKindOfUInt32? {w : UInt32} {k : SortKind}
    (h : SortKind.ofUInt32? w = some k) : k.toUInt32 = w := by
  unfold SortKind.ofUInt32? SortKind.ofUInt32?.match_1 at h
  repeat
    refine dite_eq_tag h (fun hw hk => by
      subst hw; exact congrArg SortKind.toUInt32 (Option.some.inj hk).symm) fun _ h => ?_
  cases h

theorem toUInt8_of_symKindOfUInt8? {w : UInt8} {k : SymKind}
    (h : SymKind.ofUInt8? w = some k) : k.toUInt8 = w := by
  unfold SymKind.ofUInt8? SymKind.ofUInt8?.match_1 at h
  repeat
    refine dite_eq_tag h (fun hw hk => by
      subst hw; exact congrArg SymKind.toUInt8 (Option.some.inj hk).symm) fun _ h => ?_
  cases h

theorem toUInt16_of_arityCodeOfUInt16? {w : UInt16} {a : ArityCode}
    (h : ArityCode.ofUInt16? w = some a) : a.toUInt16 = w := by
  unfold ArityCode.ofUInt16? ArityCode.ofUInt16?.match_1 at h
  repeat
    refine dite_eq_tag h (fun hw ha => by
      subst hw; exact congrArg ArityCode.toUInt16 (Option.some.inj ha).symm) fun _ h => ?_
  cases h

private theorem recombine_u8_u24 (w : UInt32) :
    w.toUInt8.toUInt32 ||| ((w >>> 8) <<< 8) = w := by
  refine UInt32.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
  rw [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt32, UInt32.toBitVec_toUInt8,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
      UInt32.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft,
      UInt32.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight,
      show (UInt32.toBitVec 8 % 32).toNat = 8 from rfl, decide_eq_true hi,
      Bool.true_and, Bool.true_and]
  rcases Nat.lt_or_ge i 8 with hlt | hge
  · rw [decide_eq_true hlt, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
  · rw [decide_eq_false (Nat.not_lt_of_le hge), Bool.false_and, Bool.false_or,
        Bool.not_false, Bool.true_and, Nat.add_sub_cancel' hge]

private theorem recombine_u16_u16 (w : UInt32) :
    w.toUInt16.toUInt32 ||| ((w >>> 16).toUInt16.toUInt32 <<< 16) = w := by
  refine UInt32.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
  rw [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt16.toBitVec_toUInt32, UInt32.toBitVec_toUInt16,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
      UInt32.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft,
      UInt16.toBitVec_toUInt32, UInt32.toBitVec_toUInt16, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_setWidth, UInt32.toBitVec_shiftRight, BitVec.ushiftRight_eq',
      BitVec.getLsbD_ushiftRight, show (UInt32.toBitVec 16 % 32).toNat = 16 from rfl,
      decide_eq_true hi, Bool.true_and, Bool.true_and]
  rcases Nat.lt_or_ge i 16 with hlt | hge
  · rw [decide_eq_true hlt, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
  · have hsub : i - 16 < 16 := Nat.sub_lt_left_of_lt_add hge hi
    rw [decide_eq_false (Nat.not_lt_of_le hge), Bool.false_and, Bool.false_or,
        Bool.not_false, Bool.true_and, decide_eq_true (Nat.lt_trans hsub (nat_lt_ble rfl)),
        Bool.true_and, decide_eq_true hsub, Bool.true_and, Nat.add_sub_cancel' hge]

private theorem shr8_arityValid (w : UInt32) : SymRec.arityValid (w >>> 8) = true := by
  rw [SymRec.arityValid, decide_eq_true_eq]
  change (w >>> 8).toNat < 16777216
  rw [UInt32.toNat_shiftRight, show (8 : UInt32).toNat % 32 = 8 from rfl, Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_of_lt_mul w.toBitVec.isLt

private theorem opt_bind_elim {α β : Type} {o : Option α} {f : α → Option β} {y : β}
    (h : (o >>= f) = some y) {Q : Prop} (hk : ∀ x, o = some x → f x = some y → Q) : Q := by
  cases o with | none => cases h | some x => exact hk x rfl h

private theorem opt_cases_elim {α β : Type} {o : Option α} {f : α → Option β} {y : β}
    (h : Option.casesOn o none f = some y) {Q : Prop}
    (hk : ∀ x, o = some x → f x = some y → Q) : Q := by
  cases o with | none => cases h | some x => exact hk x rfl h

theorem toBytesLE_of_sortRecOfBytesLE? {bs : List UInt8} {r : SortRec}
    (h : SortRec.ofBytesLE? bs = some r) : r.toBytesLE = bs := by
  refine opt_bind_elim h fun raw hraw h => opt_bind_elim h fun k hk h => ?_
  cases h; cases raw; dsimp only [SortRec.toBytesLE, SortRec.toRaw]
  rw [toUInt32_of_sortKindOfUInt32? hk, toBytesLE_of_rawRecordOfBytesLE? hraw]

theorem toBytesLE_of_symRecOfBytesLE? {bs : List UInt8} {r : SymRec}
    (h : SymRec.ofBytesLE? bs = some r) :
    r.toBytesLE = bs ∧ SymRec.arityValid r.arity = true := by
  refine opt_bind_elim h fun raw hraw h => opt_bind_elim h fun k hk h => ?_
  cases h; cases raw; refine ⟨?_, shr8_arityValid _⟩
  dsimp only [SymRec.toBytesLE, SymRec.toRaw]
  rw [toUInt8_of_symKindOfUInt8? hk, recombine_u8_u24, toBytesLE_of_rawRecordOfBytesLE? hraw]

theorem toBytesLE_of_nodeRecOfBytesLE? {bs : List UInt8} {r : NodeRec}
    (h : NodeRec.ofBytesLE? bs = some r) : r.toBytesLE = bs := by
  refine opt_bind_elim h fun raw hraw h => opt_bind_elim h fun ar har h => ?_
  cases h; cases raw; dsimp only [NodeRec.toBytesLE, NodeRec.toRaw]
  rw [toUInt16_of_arityCodeOfUInt16? har, recombine_u16_u16,
      toBytesLE_of_rawRecordOfBytesLE? hraw]

theorem stepHeader_toRaw_ofRaw (raw : RawRecord) : (StepHeader.ofRaw raw).toRaw = raw := by
  cases raw; dsimp only [StepHeader.ofRaw, StepHeader.toRaw]; rw [recombine_u16_u16]

private theorem array_len16_mk {α : Type} (ws : Array α) (h : ws.size = 16) :
    #[ws[0]'(h ▸ nat_lt_ble rfl), ws[1]'(h ▸ nat_lt_ble rfl), ws[2]'(h ▸ nat_lt_ble rfl),
      ws[3]'(h ▸ nat_lt_ble rfl), ws[4]'(h ▸ nat_lt_ble rfl), ws[5]'(h ▸ nat_lt_ble rfl),
      ws[6]'(h ▸ nat_lt_ble rfl), ws[7]'(h ▸ nat_lt_ble rfl), ws[8]'(h ▸ nat_lt_ble rfl),
      ws[9]'(h ▸ nat_lt_ble rfl), ws[10]'(h ▸ nat_lt_ble rfl), ws[11]'(h ▸ nat_lt_ble rfl),
      ws[12]'(h ▸ nat_lt_ble rfl), ws[13]'(h ▸ nat_lt_ble rfl), ws[14]'(h ▸ nat_lt_ble rfl),
      ws[15]'(h ▸ nat_lt_ble rfl)] = ws := by
  change (List.ofFn fun i : Fin 16 => ws[i.1]'(Nat.lt_of_lt_of_eq i.2 h.symm)).toArray = ws
  refine Array.ext (by rw [List.size_toArray, List.length_ofFn, h]) fun i hi _ => ?_
  rw [List.getElem_toArray, List.getElem_ofFn]

theorem toWords_of_probHeaderOfWords? {ws : Array UInt32} {h : ProbHeader}
    (hd : ProbHeader.ofWords? ws = some h) : h.toWords = ws := by
  dsimp only [ProbHeader.ofWords?] at hd
  by_cases hsz : ws.size = 16
  · rw [dite_eq_left hsz] at hd; cases hd; exact array_len16_mk ws hsz
  · rw [dite_eq_right hsz] at hd; cases hd

theorem toWords_of_certHeaderOfWords? {ws : Array UInt32} {h : CertHeader}
    (hd : CertHeader.ofWords? ws = some h) : h.toWords = ws := by
  dsimp only [CertHeader.ofWords?] at hd
  by_cases hsz : ws.size = 16
  · rw [dite_eq_left hsz] at hd; cases hd; exact array_len16_mk ws hsz
  · rw [dite_eq_right hsz] at hd; cases hd

/-! ### Combinator Round-Trip Lemmas -/

theorem consumeZeroBytes_replicate (p : Nat) (rest : List UInt8) :
    consumeZeroBytes p (List.replicate p 0 ++ rest) = some rest := by
  induction p with | zero => rfl | succ _ ih => exact ih

theorem eq_replicate_of_consumeZeroBytes {p : Nat} {bs rest : List UInt8}
    (h : consumeZeroBytes p bs = some rest) : List.replicate p 0 ++ rest = bs := by
  induction p generalizing bs with
  | zero => cases h; rfl
  | succ p ih =>
    cases bs with
    | nil => cases h
    | cons b bs' =>
      dsimp only [consumeZeroBytes] at h
      by_cases hb : (b == 0) = true
      · rw [ite_eq_left hb] at h; rw [eq_of_beq hb, List.replicate_succ, List.cons_append, ih h]
      · rw [ite_eq_right hb] at h; cases h

private theorem rev_cons_app {α : Type} (x : α) (acc xs : List α) :
    (x :: acc).reverse ++ xs = acc.reverse ++ (x :: xs) := by
  rw [List.reverse_cons, List.append_assoc]; rfl

private theorem splitAtExactLoop_append {α : Type} (pre suf acc : List α) :
    splitAtExactLoop pre.length (pre ++ suf) acc = some (acc.reverse ++ pre, suf) := by
  induction pre generalizing acc with
  | nil => exact congrArg (fun l => some (l, suf)) (List.append_nil _).symm
  | cons x xs ih =>
    dsimp only [List.length_cons, List.cons_append, splitAtExactLoop]
    rw [ih (x :: acc), rev_cons_app]

theorem splitAtExact_append {α : Type} {k : Nat} {pre suf : List α} (hlen : pre.length = k) :
    splitAtExact k (pre ++ suf) = some (pre, suf) := by
  subst hlen; exact splitAtExactLoop_append pre suf []

private theorem of_splitAtExactLoop {α : Type} {k : Nat} {bs acc out suf : List α}
    (h : splitAtExactLoop k bs acc = some (out, suf)) :
    out.length = acc.length + k ∧ out ++ suf = acc.reverse ++ bs := by
  induction k generalizing bs acc with
  | zero => cases h; exact ⟨List.length_reverse.trans (Nat.add_zero _).symm, rfl⟩
  | succ k ih =>
    cases bs with
    | nil => cases h
    | cons b bs' =>
      rcases ih h with ⟨hlen, heq⟩
      exact ⟨hlen.trans (add_succ_comm _ _).symm, heq.trans (rev_cons_app b acc bs')⟩

theorem of_splitAtExact {α : Type} {k : Nat} {bs pre suf : List α}
    (h : splitAtExact k bs = some (pre, suf)) : pre.length = k ∧ pre ++ suf = bs := by
  rcases of_splitAtExactLoop h with ⟨hlen, heq⟩
  exact ⟨hlen.trans (Nat.zero_add k), heq⟩

private theorem reverse_reverseAux {α : Type} (xs acc : List α) :
    (xs.reverseAux acc).reverse = acc.reverse ++ xs := by
  rw [List.reverseAux_eq, List.reverse_append, List.reverse_reverse]

private theorem encodeChunksLoop_eq {α : Type} (enc : α → List UInt8)
    (xs : List α) (acc : List UInt8) :
    encodeChunksLoop enc xs acc = acc.reverse ++ encodeChunksSpec enc xs := by
  induction xs generalizing acc with
  | nil => exact (List.append_nil _).symm
  | cons x xs ih =>
    dsimp only [encodeChunksLoop, encodeChunksSpec]; rw [ih, reverse_reverseAux, List.append_assoc]

theorem encodeChunks_eq_spec {α : Type} (enc : α → List UInt8) (xs : List α) :
    encodeChunks enc xs = encodeChunksSpec enc xs :=
  encodeChunksLoop_eq enc xs []

private theorem decodeChunksLoop_encodeChunksSpec {α : Type}
    (k : Nat) (enc : α → List UInt8) (dec : List UInt8 → Option α)
    (xs : List α) (rest : List UInt8) (acc : List α)
    (hchunk : ∀ x ∈ xs, (enc x).length = k ∧ dec (enc x) = some x) :
    decodeChunksLoop k dec xs.length (encodeChunksSpec enc xs ++ rest) acc =
      some (acc.reverse ++ xs, rest) := by
  induction xs generalizing acc with
  | nil => exact congrArg (fun l => some (l, rest)) (List.append_nil _).symm
  | cons x xs ih =>
    rcases hchunk x (List.mem_cons_self ..) with ⟨hlen, hdec⟩
    dsimp only [List.length_cons, encodeChunksSpec, decodeChunksLoop]
    rw [List.append_assoc, splitAtExact_append hlen]; dsimp only; rw [hdec]; dsimp only
    rw [ih (x :: acc) (fun y hy => hchunk y (List.mem_cons_of_mem _ hy)), rev_cons_app]

theorem decodeChunks_encodeChunks {α : Type}
    (k : Nat) (enc : α → List UInt8) (dec : List UInt8 → Option α)
    (xs : List α) (rest : List UInt8)
    (hchunk : ∀ x ∈ xs, (enc x).length = k ∧ dec (enc x) = some x) :
    decodeChunks k dec xs.length (encodeChunks enc xs ++ rest) = some (xs, rest) := by
  dsimp only [decodeChunks]; rw [encodeChunks_eq_spec]
  exact decodeChunksLoop_encodeChunksSpec k enc dec xs rest [] hchunk

private theorem hall_cons {α : Type} {P : α → Prop} {x : α} {acc : List α}
    (hx : P x) (hacc : ∀ y ∈ acc, P y) : ∀ y ∈ x :: acc, P y :=
  fun _ hy => (List.mem_cons.mp hy).elim (· ▸ hx) (hacc _)

private theorem encodeChunksSpec_append {α : Type} (enc : α → List UInt8) (a b : List α) :
    encodeChunksSpec enc (a ++ b) = encodeChunksSpec enc a ++ encodeChunksSpec enc b := by
  induction a with
  | nil => rfl
  | cons x a ih => dsimp only [List.cons_append, encodeChunksSpec]; rw [ih, List.append_assoc]

private theorem of_decodeChunksLoop {α : Type}
    (k : Nat) (enc : α → List UInt8) (dec : List UInt8 → Option α) (P : α → Prop)
    (hinv : ∀ chunk x, dec chunk = some x → enc x = chunk ∧ P x)
    {n : Nat} {bs rest : List UInt8} {acc xs : List α}
    (hallAcc : ∀ x ∈ acc, P x)
    (hd : decodeChunksLoop k dec n bs acc = some (xs, rest)) :
    xs.length = acc.length + n ∧ (∀ x ∈ xs, P x) ∧
    encodeChunksSpec enc acc.reverse ++ bs = encodeChunksSpec enc xs ++ rest := by
  induction n generalizing bs acc with
  | zero =>
    cases hd
    exact ⟨List.length_reverse.trans (Nat.add_zero _).symm,
      fun x hx => hallAcc x (List.mem_reverse.mp hx), rfl⟩
  | succ n ih =>
    dsimp only [decodeChunksLoop] at hd
    refine opt_cases_elim hd fun cr hsp hd => opt_cases_elim hd fun x hdec hd => ?_
    rcases of_splitAtExact hsp with ⟨_, hcat⟩
    rcases hinv cr.1 x hdec with ⟨henc, hpx⟩
    rcases ih (hall_cons hpx hallAcc) hd with ⟨hlen, hallXs, hbytes⟩
    refine ⟨hlen.trans (add_succ_comm _ _).symm, hallXs, ?_⟩
    have hrev : encodeChunksSpec enc (x :: acc).reverse =
        encodeChunksSpec enc acc.reverse ++ enc x := by
      rw [List.reverse_cons, encodeChunksSpec_append]
      exact congrArg (encodeChunksSpec enc acc.reverse ++ ·) (List.append_nil _)
    rw [← hcat, ← henc, ← List.append_assoc, ← hrev, hbytes]

theorem of_decodeChunks {α : Type}
    (k : Nat) (enc : α → List UInt8) (dec : List UInt8 → Option α) (P : α → Prop)
    (hinv : ∀ chunk x, dec chunk = some x → enc x = chunk ∧ P x)
    {n : Nat} {bs rest : List UInt8} {xs : List α}
    (hd : decodeChunks k dec n bs = some (xs, rest)) :
    xs.length = n ∧ (∀ x ∈ xs, P x) ∧ encodeChunks enc xs ++ rest = bs := by
  rcases of_decodeChunksLoop k enc dec P hinv (acc := []) (fun _ h => nomatch h) hd with
    ⟨hlen, hall, hbytes⟩
  rw [encodeChunks_eq_spec]
  exact ⟨hlen.trans (Nat.zero_add n), hall, hbytes.symm⟩

theorem decodeAlignedChunks_encodeAlignedChunks {α : Type}
    (k : Nat) (enc : α → List UInt8) (dec : List UInt8 → Option α)
    (xs : List α) (rest : List UInt8)
    (hchunk : ∀ x ∈ xs, (enc x).length = k ∧ dec (enc x) = some x) :
    decodeAlignedChunks k dec xs.length (encodeAlignedChunks k enc xs ++ rest) =
      some (xs, rest) := by
  unfold decodeAlignedChunks encodeAlignedChunks zeroPadBytes
  rw [List.append_assoc, decodeChunks_encodeChunks k enc dec xs _ hchunk]; dsimp only
  rw [consumeZeroBytes_replicate]

theorem of_decodeAlignedChunks {α : Type}
    (k : Nat) (enc : α → List UInt8) (dec : List UInt8 → Option α) (P : α → Prop)
    (hinv : ∀ chunk x, dec chunk = some x → enc x = chunk ∧ P x)
    {n : Nat} {bs rest : List UInt8} {xs : List α}
    (hd : decodeAlignedChunks k dec n bs = some (xs, rest)) :
    xs.length = n ∧ (∀ x ∈ xs, P x) ∧ encodeAlignedChunks k enc xs ++ rest = bs := by
  unfold decodeAlignedChunks at hd
  refine opt_cases_elim hd fun p1 hdc hd => opt_cases_elim hd fun rest2 hcz hd => ?_
  cases hd
  rcases of_decodeChunks k enc dec P hinv hdc with ⟨hlen, hall, hbytes⟩
  have hpadEq := eq_replicate_of_consumeZeroBytes hcz
  refine ⟨hlen, hall, ?_⟩
  unfold encodeAlignedChunks zeroPadBytes
  rw [hlen, List.append_assoc, hpadEq, hbytes]

/-! ### Step-Stream Round-Trip Lemmas -/

private theorem encodeStepsLoop_eq (ss : List StepRec) (acc : List UInt32) :
    encodeStepsLoop ss acc = acc.reverse ++ encodeStepsSpec ss := by
  induction ss generalizing acc with
  | nil => exact (List.append_nil _).symm
  | cons s ss ih =>
    dsimp only [encodeStepsLoop, encodeStepsSpec]; rw [ih, reverse_reverseAux, List.append_assoc]

theorem encodeSteps_eq_spec (ss : List StepRec) : encodeSteps ss = encodeStepsSpec ss :=
  encodeStepsLoop_eq ss []

private theorem band_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true :=
  Bool.and_eq_true_iff.mp h

private theorem band_mk {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

private theorem arr_len_beq {α : Type} {a : Array α} {n : Nat} (h : (a.size == n) = true) :
    a.toList.length = n :=
  Array.length_toList.trans (beq_iff_eq.mp h)

private theorem decodeStepsLoop_encodeStepsSpec (ss : List StepRec) (acc : List StepRec)
    (hvalid : ∀ s ∈ ss, s.frameValidB = true) :
    decodeStepsLoop ss.length (encodeStepsSpec ss) acc = some (acc.reverse ++ ss) := by
  induction ss generalizing acc with
  | nil => exact congrArg some (List.append_nil _).symm
  | cons s ss ih =>
    rcases band_true (hvalid s (List.mem_cons_self ..)) with ⟨h12, harg⟩
    rcases band_true h12 with ⟨hopc, hprem⟩
    rcases s with ⟨hdr, prems, args⟩
    dsimp only [List.length_cons, encodeStepsSpec, StepRec.toWords, StepHeader.toWordsList,
      List.cons_append, List.nil_append, List.append_assoc, decodeStepsLoop]
    rw [StepHeader.ofRaw_toRaw,
        ite_eq_right (fun h => absurd (beq_iff_eq.mp h) (bne_iff_ne.mp hopc)),
        List.append_assoc, splitAtExact_append (arr_len_beq hprem)]
    dsimp only; rw [splitAtExact_append (arr_len_beq harg)]; dsimp only
    rw [Array.toArray_toList, Array.toArray_toList,
        ih (⟨hdr, prems, args⟩ :: acc) (fun t ht => hvalid t (List.mem_cons_of_mem _ ht)),
        rev_cons_app]

theorem decodeSteps_encodeSteps (ss : List StepRec)
    (hvalid : ∀ s ∈ ss, s.frameValidB = true) :
    decodeSteps ss.length (encodeSteps ss) = some ss := by
  dsimp only [decodeSteps]; rw [encodeSteps_eq_spec]
  exact decodeStepsLoop_encodeStepsSpec ss [] hvalid

private theorem encodeStepsSpec_append (a b : List StepRec) :
    encodeStepsSpec (a ++ b) = encodeStepsSpec a ++ encodeStepsSpec b := by
  induction a with
  | nil => rfl
  | cons s a ih => dsimp only [List.cons_append, encodeStepsSpec]; rw [ih, List.append_assoc]

private theorem of_decodeStepsLoop {n : Nat} {ws : List UInt32} {acc ss : List StepRec}
    (hallAcc : ∀ s ∈ acc, s.frameValidB = true)
    (hd : decodeStepsLoop n ws acc = some ss) :
    ss.length = acc.length + n ∧ (∀ s ∈ ss, s.frameValidB = true) ∧
    encodeStepsSpec acc.reverse ++ ws = encodeStepsSpec ss := by
  induction n generalizing ws acc with
  | zero =>
    cases ws with
    | nil =>
      cases hd
      exact ⟨List.length_reverse.trans (Nat.add_zero _).symm,
        fun s hs => hallAcc s (List.mem_reverse.mp hs), List.append_nil _⟩
    | cons _ _ => cases hd
  | succ n ih =>
    rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, rest⟩⟩⟩⟩
    · cases hd
    · cases hd
    · cases hd
    · cases hd
    · dsimp only [decodeStepsLoop] at hd
      let hdr := StepHeader.ofRaw ⟨w0, w1, w2, w3⟩
      by_cases hopc : (hdr.opc == 0) = true
      · rw [ite_eq_left hopc] at hd; cases hd
      · rw [ite_eq_right hopc] at hd
        refine opt_cases_elim hd fun p1 hsp1 hd => opt_cases_elim hd fun p2 hsp2 hd => ?_
        rcases p1 with ⟨premList, rest1⟩; rcases p2 with ⟨argList, rest2⟩
        rcases of_splitAtExact hsp1 with ⟨hplen, hpcat⟩
        rcases of_splitAtExact hsp2 with ⟨halen, hacat⟩
        let step : StepRec := ⟨hdr, premList.toArray, argList.toArray⟩
        have hstepValid : step.frameValidB = true :=
          band_mk (band_mk (bne_iff_ne.mpr fun h => hopc (beq_iff_eq.mpr h))
            (beq_iff_eq.mpr (List.size_toArray.trans hplen)))
            (beq_iff_eq.mpr (List.size_toArray.trans halen))
        rcases ih (hall_cons hstepValid hallAcc) hd with ⟨hlen, hallSs, hwords⟩
        refine ⟨hlen.trans (add_succ_comm _ _).symm, hallSs, ?_⟩
        have htoWords : step.toWords = [w0, w1, w2, w3] ++ premList ++ argList := by
          dsimp only [step, StepRec.toWords, StepHeader.toWordsList]
          rw [stepHeader_toRaw_ofRaw ⟨w0, w1, w2, w3⟩]
        have hwsEq : w0 :: w1 :: w2 :: w3 :: rest = step.toWords ++ rest2 := by
          rw [htoWords, List.append_assoc, List.append_assoc, hacat, hpcat]; rfl
        have hrev : encodeStepsSpec (step :: acc).reverse =
            encodeStepsSpec acc.reverse ++ step.toWords := by
          rw [List.reverse_cons, encodeStepsSpec_append]
          exact congrArg (encodeStepsSpec acc.reverse ++ ·) (List.append_nil _)
        rw [hwsEq, ← List.append_assoc, ← hrev, hwords]

theorem of_decodeSteps {n : Nat} {ws : List UInt32} {ss : List StepRec}
    (hd : decodeSteps n ws = some ss) :
    ss.length = n ∧ (∀ s ∈ ss, s.frameValidB = true) ∧ encodeSteps ss = ws := by
  rcases of_decodeStepsLoop (acc := []) (fun _ h => nomatch h) hd with ⟨hlen, hall, hwords⟩
  rw [encodeSteps_eq_spec]
  exact ⟨hlen.trans (Nat.zero_add n), hall, hwords.symm⟩

/-! ## 5. Main `Prob`, `in0`, and `Cert` Two-Way Round-Trip Theorems (`<= std3`) -/

private theorem u32Chunk (x : UInt32) :
    (u32ToBytesLE x).length = 4 ∧ u32OfBytesLE? (u32ToBytesLE x) = some x :=
  ⟨rfl, u32OfBytesLE?_toBytesLE x⟩
private theorem u64Chunk (x : UInt64) :
    (u64ToBytesLE x).length = 8 ∧ u64OfBytesLE? (u64ToBytesLE x) = some x :=
  ⟨rfl, u64OfBytesLE?_toBytesLE x⟩
private theorem sortChunk (r : SortRec) :
    r.toBytesLE.length = recordBytes ∧ SortRec.ofBytesLE? r.toBytesLE = some r :=
  ⟨rfl, SortRec.ofBytesLE?_toBytesLE r⟩
private theorem nodeChunk (r : NodeRec) :
    r.toBytesLE.length = recordBytes ∧ NodeRec.ofBytesLE? r.toBytesLE = some r :=
  ⟨rfl, NodeRec.ofBytesLE?_toBytesLE r⟩

private theorem app9_reassoc {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 r : List α) :
    (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7 ++ a8) ++ r =
    a0 ++ (a1 ++ (a2 ++ (a3 ++ (a4 ++ (a5 ++ (a6 ++ (a7 ++ (a8 ++ r)))))))) := by
  simp only [List.append_assoc]

private theorem app8_reassoc {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : List α) :
    a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7 =
    a0 ++ (a1 ++ (a2 ++ (a3 ++ (a4 ++ (a5 ++ (a6 ++ a7)))))) := by
  simp only [List.append_assoc]

private theorem cat2 {α : Type} {a b c d : List α} (h1 : a ++ c = d) (h2 : b = c) :
    a ++ b = d := h2 ▸ h1

private theorem bind_dec_chunks {α β : Type} {k n : Nat} {enc : α → List UInt8}
    {dec : List UInt8 → Option α} {xs : List α} {rest : List UInt8}
    {f : List α × List UInt8 → Option β} (hlen : xs.length = n)
    (hchunk : ∀ x ∈ xs, (enc x).length = k ∧ dec (enc x) = some x) :
    (decodeChunks k dec n (encodeChunks enc xs ++ rest) >>= f) = f (xs, rest) := by
  rw [← hlen, decodeChunks_encodeChunks k enc dec xs rest hchunk]; rfl

private theorem bind_dec_aligned {α β : Type} {k n : Nat} {enc : α → List UInt8}
    {dec : List UInt8 → Option α} {xs : List α} {rest : List UInt8}
    {f : List α × List UInt8 → Option β} (hlen : xs.length = n)
    (hchunk : ∀ x ∈ xs, (enc x).length = k ∧ dec (enc x) = some x) :
    (decodeAlignedChunks k dec n (encodeAlignedChunks k enc xs ++ rest) >>= f) = f (xs, rest) := by
  rw [← hlen, decodeAlignedChunks_encodeAlignedChunks k enc dec xs rest hchunk]; rfl

private theorem if_or_neg_eq {α : Type} {a b : Bool} {t : Option α}
    (ha : a = true) (hb : b = true) : (if (!a || !b) = true then none else t) = t := by
  rw [ha, hb]; rfl

theorem decodeProbPrefix_toBytes {p : Prob} (hwf : p.WellFramed) (rest : List UInt8) :
    decodeProbPrefix (p.toBytes ++ rest) = some (p, rest) := by
  rcases band_true hwf with ⟨h9, hsymAr⟩; rcases band_true h9 with ⟨h8, hbytes⟩
  rcases band_true h8 with ⟨h7, hdt⟩; rcases band_true h7 with ⟨h6, hlemmas⟩
  rcases band_true h6 with ⟨h5, hasserts⟩; rcases band_true h5 with ⟨h4, hlits⟩
  rcases band_true h4 with ⟨h3, hpool⟩; rcases band_true h3 with ⟨h2, hnodes⟩
  rcases band_true h2 with ⟨h1, hsyms⟩; rcases band_true h1 with ⟨hhdr, hsorts⟩
  have hSymC : ∀ r ∈ p.syms.toList,
      r.toBytesLE.length = recordBytes ∧ SymRec.ofBytesLE? r.toBytesLE = some r :=
    fun r hr => ⟨rfl, SymRec.ofBytesLE?_toBytesLE r (List.all_eq_true.mp hsymAr r hr)⟩
  unfold decodeProbPrefix Prob.toBytes
  rw [app9_reassoc]
  refine Eq.trans (bind_dec_chunks (Array.length_toList.trans (ProbHeader.toWords_size p.header))
    fun x _ => u32Chunk x) ?_
  dsimp only; rw [Array.toArray_toList, ProbHeader.ofWords?_toWords]; dsimp only [bind, Option.bind]
  refine Eq.trans (if_or_neg_eq hhdr hbytes) ?_
  refine Eq.trans (bind_dec_aligned (arr_len_beq hsorts) fun r _ => sortChunk r) ?_
  refine Eq.trans (bind_dec_aligned (arr_len_beq hsyms) hSymC) ?_
  refine Eq.trans (bind_dec_aligned (arr_len_beq hnodes) fun r _ => nodeChunk r) ?_
  refine Eq.trans (bind_dec_aligned (arr_len_beq hpool) fun x _ => u32Chunk x) ?_
  refine Eq.trans (bind_dec_aligned (arr_len_beq hlits) fun x _ => u64Chunk x) ?_
  refine Eq.trans (bind_dec_aligned (arr_len_beq hasserts) fun x _ => u32Chunk x) ?_
  refine Eq.trans (bind_dec_aligned (arr_len_beq hlemmas) fun x _ => u32Chunk x) ?_
  exact bind_dec_aligned (arr_len_beq hdt) fun x _ => u32Chunk x

private theorem u32Inv (chunk : List UInt8) (x : UInt32) (h : u32OfBytesLE? chunk = some x) :
    u32ToBytesLE x = chunk ∧ True := ⟨toBytesLE_of_u32OfBytesLE? h, trivial⟩
private theorem u64Inv (chunk : List UInt8) (x : UInt64) (h : u64OfBytesLE? chunk = some x) :
    u64ToBytesLE x = chunk ∧ True := ⟨toBytesLE_of_u64OfBytesLE? h, trivial⟩
private theorem sortInv (chunk : List UInt8) (r : SortRec) (h : SortRec.ofBytesLE? chunk = some r) :
    r.toBytesLE = chunk ∧ True := ⟨toBytesLE_of_sortRecOfBytesLE? h, trivial⟩
private theorem symInv (chunk : List UInt8) (r : SymRec) (h : SymRec.ofBytesLE? chunk = some r) :
    r.toBytesLE = chunk ∧ SymRec.arityValid r.arity = true := toBytesLE_of_symRecOfBytesLE? h
private theorem nodeInv (chunk : List UInt8) (r : NodeRec) (h : NodeRec.ofBytesLE? chunk = some r) :
    r.toBytesLE = chunk ∧ True := ⟨toBytesLE_of_nodeRecOfBytesLE? h, trivial⟩

private theorem step_aligned {α β : Type}
    (k : Nat) (enc : α → List UInt8) (dec : List UInt8 → Option α) (P : α → Prop)
    (hinv : ∀ chunk x, dec chunk = some x → enc x = chunk ∧ P x)
    {n : Nat} {bs : List UInt8} {f : List α × List UInt8 → Option β} {y : β}
    (h : (decodeAlignedChunks k dec n bs >>= f) = some y) {Q : Prop}
    (hk : ∀ xs rest, xs.length = n → (∀ x ∈ xs, P x) →
      encodeAlignedChunks k enc xs ++ rest = bs → f (xs, rest) = some y → Q) : Q := by
  cases hd : decodeAlignedChunks k dec n bs with
  | none => rw [hd] at h; cases h
  | some p =>
    rcases p with ⟨xs, rest⟩; rw [hd] at h
    rcases of_decodeAlignedChunks k enc dec P hinv hd with ⟨h1, h2, h3⟩
    exact hk xs rest h1 h2 h3 h

private theorem of_if_or_neg_none {α : Type} {a b : Bool} {t : Option α} {y : α}
    (h : (if (!a || !b) = true then none else t) = some y) {Q : Prop}
    (hk : a = true → b = true → t = some y → Q) : Q := by
  cases a <;> cases b <;> first | exact hk rfl rfl h | cases h

private theorem beq_size_toArray {α : Type} {xs : List α} {n : Nat} (h : xs.length = n) :
    (xs.toArray.size == n) = true :=
  beq_iff_eq.mpr (List.size_toArray.trans h)

theorem of_decodeProbPrefix {bs rest : List UInt8} {p : Prob}
    (hd : decodeProbPrefix bs = some (p, rest)) : p.WellFramed ∧ p.toBytes ++ rest = bs := by
  unfold decodeProbPrefix at hd
  refine opt_bind_elim hd fun p0 h0 hd => ?_
  rcases p0 with ⟨hdrWs, bs1⟩
  refine opt_bind_elim hd fun hdr hhdr hd => ?_
  refine of_if_or_neg_none hd fun hhdrV hbytes hd => ?_
  refine step_aligned recordBytes SortRec.toBytesLE _ _ sortInv hd fun sL bs2 hl1 _ hb1 hd => ?_
  refine step_aligned recordBytes SymRec.toBytesLE _ _ symInv hd fun yL bs3 hl2 hsymAr hb2 hd => ?_
  refine step_aligned recordBytes NodeRec.toBytesLE _ _ nodeInv hd fun nL bs4 hl3 _ hb3 hd => ?_
  refine step_aligned 4 u32ToBytesLE _ _ u32Inv hd fun pL bs5 hl4 _ hb4 hd => ?_
  refine step_aligned 8 u64ToBytesLE _ _ u64Inv hd fun lL bs6 hl5 _ hb5 hd => ?_
  refine step_aligned 4 u32ToBytesLE _ _ u32Inv hd fun aL bs7 hl6 _ hb6 hd => ?_
  refine step_aligned 4 u32ToBytesLE _ _ u32Inv hd fun mL bs8 hl7 _ hb7 hd => ?_
  refine step_aligned 4 u32ToBytesLE _ _ u32Inv hd fun dL bs9 hl8 _ hb8 hd => ?_
  cases hd
  rcases of_decodeChunks 4 u32ToBytesLE u32OfBytesLE? (fun _ => True) u32Inv h0 with ⟨_, _, hb0⟩
  have hhdrW : hdr.toWords.toList = hdrWs :=
    congrArg Array.toList (toWords_of_probHeaderOfWords? hhdr)
  refine ⟨?_, ?_⟩
  · unfold Prob.WellFramed Prob.wellFramedB
    exact band_mk (band_mk (band_mk (band_mk (band_mk (band_mk (band_mk (band_mk (band_mk
      (band_mk hhdrV (beq_size_toArray hl1)) (beq_size_toArray hl2))
      (beq_size_toArray hl3)) (beq_size_toArray hl4)) (beq_size_toArray hl5))
      (beq_size_toArray hl6)) (beq_size_toArray hl7)) (beq_size_toArray hl8))
      hbytes) (List.all_eq_true.mpr hsymAr)
  · unfold Prob.toBytes
    exact (app9_reassoc ..).trans <| cat2 (hhdrW ▸ hb0) <| cat2 hb1 <| cat2 hb2 <|
      cat2 hb3 <| cat2 hb4 <| cat2 hb5 <| cat2 hb6 <| cat2 hb7 hb8

/-- Round-trip theorem (`Prob → bytes → Prob`): every well-framed `Prob` decodes to itself. -/
theorem decodeProb_toBytes {p : Prob} (hwf : p.WellFramed) : decodeProb p.toBytes = some p := by
  have h := decodeProbPrefix_toBytes hwf []
  rw [List.append_nil] at h; dsimp only [decodeProb]; rw [h]

/-- Canonical injectivity (`bytes → Prob → bytes`): any accepted `PROB` bytes re-encode
byte-for-byte identically and produce a well-framed `Prob`. -/
theorem toBytes_of_decodeProb {bs : List UInt8} {p : Prob}
    (hd : decodeProb bs = some p) : p.toBytes = bs ∧ p.WellFramed := by
  dsimp only [decodeProb] at hd
  refine opt_cases_elim hd fun pt hdp hd => ?_
  rcases pt with ⟨p', tail⟩
  cases tail with
  | cons _ _ => cases hd
  | nil =>
    cases hd
    rcases of_decodeProbPrefix hdp with ⟨hwf, hbytes⟩
    rw [List.append_nil] at hbytes; exact ⟨hbytes, hwf⟩

/-- Complete characterization of `decodeProb`. -/
theorem decodeProb_eq_some_iff {bs : List UInt8} {p : Prob} :
    decodeProb bs = some p ↔ p.WellFramed ∧ p.toBytes = bs :=
  ⟨fun hd => let ⟨hb, hwf⟩ := toBytes_of_decodeProb hd; ⟨hwf, hb⟩,
   fun ⟨hwf, h⟩ => h ▸ decodeProb_toBytes hwf⟩

/-- Round-trip theorem for Ruling 2 `in0 = PROB ‖ ROM` splitting. -/
theorem splitIn0_append {p : Prob} {rom : List UInt8}
    (hwf : p.WellFramed) (hrom : rom.length = p.header.romBytes.toNat) :
    splitIn0 (p.toBytes ++ rom) = some (p, rom) := by
  unfold splitIn0; rw [decodeProbPrefix_toBytes hwf rom]; dsimp only [bind, Option.bind]
  rw [ite_eq_left (beq_iff_eq.mpr hrom)]

/-- Canonical inverse for `splitIn0`: `in0` decomposes uniquely into `p.toBytes ++ rom`. -/
theorem eq_append_of_splitIn0 {in0 : List UInt8} {p : Prob} {rom : List UInt8}
    (hd : splitIn0 in0 = some (p, rom)) :
    p.WellFramed ∧ rom.length = p.header.romBytes.toNat ∧ p.toBytes ++ rom = in0 := by
  unfold splitIn0 at hd
  refine opt_bind_elim hd fun pr hdp hd => ?_
  rcases pr with ⟨p', rom'⟩; dsimp only at hd
  by_cases hlen : (rom'.length == p'.header.romBytes.toNat) = true
  · rw [ite_eq_left hlen] at hd; cases hd
    rcases of_decodeProbPrefix hdp with ⟨hwf, hbytes⟩
    exact ⟨hwf, beq_iff_eq.mp hlen, hbytes⟩
  · rw [ite_eq_right hlen] at hd; cases hd

/-- Round-trip theorem (`Cert → bytes → Cert`): every well-framed `Cert` decodes to itself. -/
theorem decodeCert_toBytes {c : Cert} (hwf : c.WellFramed) : decodeCert c.toBytes = some c := by
  rcases band_true hwf with ⟨h10, hstepsV⟩; rcases band_true h10 with ⟨h9, hsymAr⟩
  rcases band_true h9 with ⟨h8, haux⟩; rcases band_true h8 with ⟨h7, hstepWs⟩
  rcases band_true h7 with ⟨h6, hstepsN⟩; rcases band_true h6 with ⟨h5, hlits⟩
  rcases band_true h5 with ⟨h4, hpool⟩; rcases band_true h4 with ⟨h3, hnodes⟩
  rcases band_true h3 with ⟨h2, hsyms⟩; rcases band_true h2 with ⟨h1, hsorts⟩
  rcases band_true h1 with ⟨hhdr, hscr⟩
  have hSymC : ∀ r ∈ c.symsX.toList,
      r.toBytesLE.length = recordBytes ∧ SymRec.ofBytesLE? r.toBytesLE = some r :=
    fun r hr => ⟨rfl, SymRec.ofBytesLE?_toBytesLE r (List.all_eq_true.mp hsymAr r hr)⟩
  unfold decodeCert Cert.toBytes; dsimp only; rw [app8_reassoc]
  refine Eq.trans (bind_dec_chunks (Array.length_toList.trans (CertHeader.toWords_size c.header))
    fun x _ => u32Chunk x) ?_
  dsimp only; rw [Array.toArray_toList, CertHeader.ofWords?_toWords]; dsimp only [bind, Option.bind]
  refine Eq.trans (if_or_neg_eq hhdr hscr) ?_
  refine Eq.trans (bind_dec_aligned (arr_len_beq hsorts) fun r _ => sortChunk r) ?_
  refine Eq.trans (bind_dec_aligned (arr_len_beq hsyms) hSymC) ?_
  refine Eq.trans (bind_dec_aligned (arr_len_beq hnodes) fun r _ => nodeChunk r) ?_
  refine Eq.trans (bind_dec_aligned (arr_len_beq hpool) fun x _ => u32Chunk x) ?_
  refine Eq.trans (bind_dec_aligned (arr_len_beq hlits) fun x _ => u64Chunk x) ?_
  refine Eq.trans (bind_dec_aligned (beq_iff_eq.mp hstepWs) fun x _ => u32Chunk x) ?_
  dsimp only
  rw [← arr_len_beq hstepsN, decodeSteps_encodeSteps c.steps.toList (List.all_eq_true.mp hstepsV)]
  dsimp only [bind, Option.bind]
  have hauxEq : c.aux.length = c.header.auxBytes.toNat := beq_iff_eq.mp haux
  rw [splitAtExact_append hauxEq]; dsimp only [bind, Option.bind, zeroPadBytes]
  rw [← hauxEq, ← List.append_nil (List.replicate (pad8Count c.aux.length) 0),
      consumeZeroBytes_replicate]

/-- Canonical injectivity (`bytes → Cert → bytes`): any accepted `CERT` bytes re-encode
byte-for-byte identically and produce a well-framed `Cert`. -/
theorem toBytes_of_decodeCert {bs : List UInt8} {c : Cert}
    (hd : decodeCert bs = some c) : c.toBytes = bs ∧ c.WellFramed := by
  unfold decodeCert at hd
  refine opt_bind_elim hd fun p0 h0 hd => ?_
  rcases p0 with ⟨hdrWs, bs1⟩
  refine opt_bind_elim hd fun hdr hhdr hd => ?_
  refine of_if_or_neg_none hd fun hhdrV hscr hd => ?_
  refine step_aligned recordBytes SortRec.toBytesLE _ _ sortInv hd fun sL bs2 hl1 _ hb1 hd => ?_
  refine step_aligned recordBytes SymRec.toBytesLE _ _ symInv hd fun yL bs3 hl2 hsymAr hb2 hd => ?_
  refine step_aligned recordBytes NodeRec.toBytesLE _ _ nodeInv hd fun nL bs4 hl3 _ hb3 hd => ?_
  refine step_aligned 4 u32ToBytesLE _ _ u32Inv hd fun pL bs5 hl4 _ hb4 hd => ?_
  refine step_aligned 8 u64ToBytesLE _ _ u64Inv hd fun lL bs6 hl5 _ hb5 hd => ?_
  refine step_aligned 4 u32ToBytesLE _ _ u32Inv hd fun stepWs bs7 hl6 _ hb6 hd => ?_
  refine opt_bind_elim hd fun stepsL hst hd => ?_
  refine opt_bind_elim hd fun pAux haux hd => ?_
  rcases pAux with ⟨auxBytes, bs8⟩
  refine opt_bind_elim hd fun bs9 hpad hd => ?_
  cases bs9 with
  | cons _ _ => cases hd
  | nil =>
    cases hd
    rcases of_decodeChunks 4 u32ToBytesLE u32OfBytesLE? (fun _ => True) u32Inv h0 with ⟨_, _, hb0⟩
    rcases of_decodeSteps hst with ⟨hstepsLen, hstepsV, hstepsEq⟩
    rcases of_splitAtExact haux with ⟨hauxLen, hauxCat⟩
    have hpadEq := eq_replicate_of_consumeZeroBytes hpad
    rw [List.append_nil] at hpadEq
    have hhdrW : hdr.toWords.toList = hdrWs :=
      congrArg Array.toList (toWords_of_certHeaderOfWords? hhdr)
    refine ⟨?_, ?_⟩
    · unfold Cert.toBytes zeroPadBytes; dsimp only
      rw [hstepsEq, hauxLen]
      exact (app8_reassoc ..).trans <| cat2 (hhdrW ▸ hb0) <| cat2 hb1 <| cat2 hb2 <|
        cat2 hb3 <| cat2 hb4 <| cat2 hb5 <| cat2 hb6 (cat2 hauxCat hpadEq)
    · unfold Cert.WellFramed Cert.wellFramedB; dsimp only; rw [hstepsEq]
      exact band_mk (band_mk (band_mk (band_mk (band_mk (band_mk (band_mk (band_mk (band_mk
        (band_mk (band_mk hhdrV hscr) (beq_size_toArray hl1)) (beq_size_toArray hl2))
        (beq_size_toArray hl3)) (beq_size_toArray hl4)) (beq_size_toArray hl5))
        (beq_size_toArray hstepsLen)) (beq_iff_eq.mpr hl6)) (beq_iff_eq.mpr hauxLen))
        (List.all_eq_true.mpr hsymAr)) (List.all_eq_true.mpr hstepsV)

/-- Complete characterization of `decodeCert`. -/
theorem decodeCert_eq_some_iff {bs : List UInt8} {c : Cert} :
    decodeCert bs = some c ↔ c.WellFramed ∧ c.toBytes = bs :=
  ⟨fun hd => let ⟨hb, hwf⟩ := toBytes_of_decodeCert hd; ⟨hwf, hb⟩,
   fun ⟨hwf, h⟩ => h ▸ decodeCert_toBytes hwf⟩

end

/-! ## 6. Monotonic Array Prefix & Slice Helpers for `CPC1` Arena Builders -/

@[expose] public section

/-- `a` is an array prefix of `b`. -/
def ArrayPrefix {α : Type} (a b : Array α) : Prop :=
  a.size ≤ b.size ∧ ∀ i (h : i < a.size), b[i]? = some a[i]

end

public section

/-- Check whether `pool[off ..< off + want.length]` equals `want` (`O(|want|)`). -/
def poolSliceEqB (pool : Array UInt32) (off : Nat) : List UInt32 → Bool
  | [] => true
  | w :: ws => if h : off < pool.size then pool[off] == w && poolSliceEqB pool (off + 1) ws
               else false

/-- Check whether `lits[off ..< off + want.length]` equals `want` (`O(|want|)`). -/
def litSliceEqB (lits : Array UInt64) (off : Nat) : List UInt64 → Bool
  | [] => true
  | l :: ls => if h : off < lits.size then lits[off] == l && litSliceEqB lits (off + 1) ls
               else false

theorem arrayPrefix_refl {α : Type} (a : Array α) : ArrayPrefix a a :=
  ⟨Nat.le_refl _, fun _ h => Array.getElem?_eq_getElem h⟩

theorem arrayPrefix_trans {α : Type} {a b c : Array α}
    (hab : ArrayPrefix a b) (hbc : ArrayPrefix b c) : ArrayPrefix a c := by
  refine ⟨Nat.le_trans hab.1 hbc.1, fun i hi => ?_⟩
  have hbi : i < b.size := Nat.lt_of_lt_of_le hi hab.1
  rw [hbc.2 i hbi, Option.some.inj ((Array.getElem?_eq_getElem hbi).symm.trans (hab.2 i hi))]

theorem arrayPrefix_push {α : Type} (a : Array α) (x : α) : ArrayPrefix a (a.push x) := by
  refine ⟨Array.size_push x ▸ Nat.le_succ a.size, fun i hi => ?_⟩
  have hi' : i < (a.push x).size := Array.size_push x ▸ Nat.lt_succ_of_lt hi
  rw [Array.getElem?_eq_getElem hi', Array.getElem_push_lt hi]

theorem arrayPrefix_foldl_push {α : Type} (a : Array α) (xs : List α) :
    ArrayPrefix a (xs.foldl Array.push a) ∧
    (xs.foldl Array.push a).size = a.size + xs.length ∧
    ∀ j < xs.length, (xs.foldl Array.push a)[a.size + j]? = xs[j]? := by
  induction xs generalizing a with
  | nil => exact ⟨arrayPrefix_refl a, (Nat.add_zero _).symm, fun _ hj => nomatch hj⟩
  | cons x xs ih =>
    rcases ih (a.push x) with ⟨hpfx, hsz, hget⟩; dsimp only [List.foldl_cons]
    refine ⟨arrayPrefix_trans (arrayPrefix_push a x) hpfx,
      hsz.trans ((congrArg (· + xs.length) (Array.size_push x)).trans
        (add_succ_comm a.size xs.length).symm), fun j hj => ?_⟩
    cases j with
    | zero =>
      rw [Nat.add_zero, List.getElem?_cons_zero,
          hpfx.2 a.size (Array.size_push x ▸ Nat.lt_succ_self a.size), Array.getElem_push_eq]
    | succ j' =>
      have hidx : (a.push x).size + j' = a.size + (j' + 1) :=
        (congrArg (· + j') (Array.size_push x)).trans (add_succ_comm a.size j').symm
      rw [← hidx, hget j' (Nat.lt_of_succ_lt_succ hj), List.getElem?_cons_succ]

theorem arrayPrefix_toList_append {α : Type} {a b : Array α} (hp : ArrayPrefix a b) :
    ∃ tail : List α, b.toList = a.toList ++ tail := by
  refine ⟨b.toList.drop a.size, ?_⟩
  have htake : b.toList.take a.size = a.toList := by
    apply List.ext_getElem
    · rw [List.length_take, Array.length_toList, Array.length_toList, Nat.min_eq_left hp.1]
    · intro i _ h2
      rw [List.getElem_take, Array.getElem_toList, Array.getElem_toList]
      have hia : i < a.size := Array.length_toList ▸ h2
      exact Option.some.inj
        ((Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hia hp.1)).symm.trans (hp.2 i hia))
  exact (List.take_append_drop a.size b.toList).symm.trans (congrArg (· ++ _) htake)

theorem litSliceEqB_getElem {lits : Array UInt64} {off : Nat} {ls : List UInt64}
    (h : litSliceEqB lits off ls = true) : ∀ j < ls.length, lits[off + j]? = ls[j]? := by
  induction ls generalizing off with
  | nil => exact fun _ hj => nomatch hj
  | cons l ls ih =>
    dsimp only [litSliceEqB] at h
    by_cases hoff : off < lits.size
    · rw [dite_eq_left hoff] at h; rcases band_true h with ⟨hl, htl⟩; intro j hj
      cases j with
      | zero =>
        rw [Nat.add_zero, List.getElem?_cons_zero, Array.getElem?_eq_getElem hoff, beq_iff_eq.mp hl]
      | succ j' =>
        rw [add_succ_comm, List.getElem?_cons_succ]; exact ih htl j' (Nat.lt_of_succ_lt_succ hj)
    · rw [dite_eq_right hoff] at h; cases h

theorem poolSliceEqB_getElem {pool : Array UInt32} {off : Nat} {ws : List UInt32}
    (h : poolSliceEqB pool off ws = true) : ∀ j < ws.length, pool[off + j]? = ws[j]? := by
  induction ws generalizing off with
  | nil => exact fun _ hj => nomatch hj
  | cons w ws ih =>
    dsimp only [poolSliceEqB] at h
    by_cases hoff : off < pool.size
    · rw [dite_eq_left hoff] at h; rcases band_true h with ⟨hw, htl⟩; intro j hj
      cases j with
      | zero =>
        rw [Nat.add_zero, List.getElem?_cons_zero, Array.getElem?_eq_getElem hoff, beq_iff_eq.mp hw]
      | succ j' =>
        rw [add_succ_comm, List.getElem?_cons_succ]; exact ih htl j' (Nat.lt_of_succ_lt_succ hj)
    · rw [dite_eq_right hoff] at h; cases h

/-! ## 5. Literal-Limb & Pool-Slice Round-Trip Lemmas -/

theorem symKind_beq_eq_true {a b : SymKind} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem nodeOp_beq_refl (op : NodeOp) : (op == op) = true := beq_self_eq_true op.ctorIdx

private theorem byteArray_toList_loop (arr : Array UInt8) (rem i : Nat) (acc : List UInt8)
    (hrem : rem = arr.size - i) (hi : i ≤ arr.size) :
    ByteArray.toList.loop (ByteArray.mk arr) i acc = acc.reverse ++ (arr.toList.drop i) := by
  induction rem generalizing i acc with
  | zero =>
    have heq : i = arr.size := Nat.le_antisymm hi (Nat.sub_eq_zero_iff_le.mp hrem.symm)
    subst heq; have hsz : (ByteArray.mk arr).size = arr.size := rfl
    have hle : arr.toList.length ≤ arr.size := Nat.le_of_eq Array.length_toList
    rw [ByteArray.toList.loop, hsz, ite_eq_right (Nat.lt_irrefl _),
        List.drop_eq_nil_of_le hle, List.append_nil]
  | succ rem ih =>
    have hltA : i < arr.size := Nat.lt_of_sub_eq_succ hrem.symm
    have hrem' : rem = arr.size - (i + 1) := by rw [Nat.sub_add_eq, ← hrem]; rfl
    have hsz : (ByteArray.mk arr).size = arr.size := rfl
    rw [ByteArray.toList.loop, hsz, ite_eq_left hltA,
        ih (i + 1) ((ByteArray.mk arr).get! i :: acc) hrem' hltA]
    have hbyte : (ByteArray.mk arr).get! i = arr.toList[i]'(Array.length_toList.symm ▸ hltA) :=
      getElem!_pos (c := arr) (i := i) hltA
    have hdrop : arr.toList.drop i =
        (arr.toList[i]'(Array.length_toList.symm ▸ hltA)) :: arr.toList.drop (i + 1) :=
      List.drop_eq_getElem_cons (Array.length_toList.symm ▸ hltA)
    rw [hbyte, hdrop, rev_cons_app]

theorem prob_toByteArray_toList (p : Prob) : p.toByteArray.toList = p.toBytes := by
  unfold Prob.toByteArray ByteArray.toList
  rw [byteArray_toList_loop p.toBytes.toArray p.toBytes.toArray.size 0 [] (Nat.sub_zero _).symm
        (Nat.zero_le _)]
  exact List.toList_toArray

theorem splitBoundedInitLast?_snoc {bound : Nat}
    (xs : List { c : Nat // c < bound }) (last : { c : Nat // c < bound }) :
    splitBoundedInitLast? (xs ++ [last]) = some (xs, last) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      change (match splitBoundedInitLast? ((y :: ys) ++ [last]) with
        | some (init, l) => some (x :: init, l) | none => none) = some (x :: y :: ys, last)
      rw [ih]

theorem limbsToNat_natToLimbsLE (n : Nat) : limbsToNat (natToLimbsLE n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [natToLimbsLE]
    by_cases h0 : n = 0
    · rw [dite_eq_left h0]; exact h0.symm
    · rw [dite_eq_right h0]; dsimp only [limbsToNat]
      have htoNat : (UInt64.ofNat (n % 2 ^ 64)).toNat = n % 2 ^ 64 :=
        Nat.mod_eq_of_lt (Nat.mod_lt n pos_pow64)
      rw [ih (n / (2 ^ 64)) (Nat.div_lt_self (Nat.pos_of_ne_zero h0) one_lt_pow64),
          htoNat, Nat.mul_comm]
      exact Nat.mod_add_div n (2 ^ 64)

theorem natToLimbsLE_eq_nil_iff (n : Nat) : natToLimbsLE n = [] ↔ n = 0 := by
  rw [natToLimbsLE]
  by_cases h0 : n = 0
  · rw [dite_eq_left h0]; exact ⟨fun _ => h0, fun _ => rfl⟩
  · rw [dite_eq_right h0]; exact ⟨fun h => (List.cons_ne_nil _ _ h).elim, fun h => absurd h h0⟩

theorem nonZeroTopLimbB_natToLimbsLE (n : Nat) : nonZeroTopLimbB (natToLimbsLE n) = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [natToLimbsLE]
    by_cases h0 : n = 0
    · rw [dite_eq_left h0]; rfl
    · rw [dite_eq_right h0]
      by_cases hq : n / (2 ^ 64) = 0
      · rw [(natToLimbsLE_eq_nil_iff _).mpr hq]; dsimp only [nonZeroTopLimbB]; rw [bne_iff_ne]
        have hlt : n < 2 ^ 64 := Nat.lt_of_div_eq_zero pos_pow64 hq
        rw [Nat.mod_eq_of_lt hlt]; intro heq
        have htn : n % 2 ^ 64 = 0 := congrArg UInt64.toNat heq
        rw [Nat.mod_eq_of_lt hlt] at htn; exact h0 htn
      · cases htail : natToLimbsLE (n / (2 ^ 64)) with
        | nil => exact absurd ((natToLimbsLE_eq_nil_iff _).mp htail) hq
        | cons _ _ =>
          have hih := ih (n / (2 ^ 64)) (Nat.div_lt_self (Nat.pos_of_ne_zero h0) one_lt_pow64)
          rw [htail] at hih; exact hih

theorem fixedLimbsLE_length (k cur : Nat) : (fixedLimbsLE k cur).length = k := by
  induction k generalizing cur with
  | zero => rfl
  | succ _ ih => dsimp only [fixedLimbsLE, List.length_cons]; rw [ih]

theorem limbsToNat_fixedLimbsLE (k cur : Nat) :
    limbsToNat (fixedLimbsLE k cur) = cur % (2 ^ (64 * k)) := by
  induction k generalizing cur with
  | zero => dsimp only [fixedLimbsLE, limbsToNat]; rw [Nat.mul_zero, Nat.pow_zero, Nat.mod_one]
  | succ k ih =>
    dsimp only [fixedLimbsLE, limbsToNat]; rw [ih]
    let b := 2 ^ 64; let m := 2 ^ (64 * k)
    have hmodLt : cur % b < b := Nat.mod_lt cur pos_pow64
    have htoNat : (UInt64.ofNat (cur % (2 ^ 64))).toNat = cur % b := Nat.mod_eq_of_lt hmodLt
    have hpow : 2 ^ (64 * (k + 1)) = b * m := by
      dsimp only [b, m]; rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [htoNat, hpow]
    change cur % b + (cur / b % m) * b = cur % (b * m)
    have hremLt : cur % b + (cur / b % m) * b < b * m := by
      have h1 : (cur / b % m) * b + b ≤ b * m := by
        rw [← Nat.succ_mul, Nat.mul_comm b m]
        exact Nat.mul_le_mul_right b (Nat.mod_lt _ (Nat.two_pow_pos _))
      exact Nat.lt_of_lt_of_le (Nat.add_comm _ _ ▸ Nat.add_lt_add_left hmodLt _) h1
    have hdecomp : cur = (b * m) * (cur / b / m) + (cur % b + (cur / b % m) * b) := by
      have h1 : cur = b * (cur / b) + cur % b := (Nat.div_add_mod cur b).symm
      rw [(Nat.div_add_mod (cur / b) m).symm, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc,
          Nat.mul_comm b (cur / b % m), Nat.add_comm ((cur / b % m) * b)] at h1
      exact h1
    conv => rhs; rw [hdecomp]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hremLt]

theorem limbsToNat_bvNatToLimbsLE {width val : Nat} (hv : val < 2 ^ width) :
    limbsToNat (bvNatToLimbsLE width val) = val := by
  unfold bvNatToLimbsLE; rw [limbsToNat_fixedLimbsLE]
  have hmodLe : (width + 63) % 64 ≤ 63 := Nat.le_of_lt_succ (Nat.mod_lt _ (nat_lt_ble rfl))
  have hwle : width ≤ 64 * ((width + 63) / 64) :=
    Nat.le_of_add_le_add_right (b := 63) <| by
      have h := Nat.add_le_add_left hmodLe (64 * ((width + 63) / 64))
      rw [Nat.div_add_mod (width + 63) 64] at h; exact h
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right Nat.zero_lt_two hwle))

private theorem fixedLimbsLE_getLast? (q cur : Nat) :
    (fixedLimbsLE (q + 1) cur).getLast? =
      some (UInt64.ofNat ((cur / (2 ^ (64 * q))) % (2 ^ 64))) := by
  induction q generalizing cur with
  | zero =>
    dsimp only [fixedLimbsLE, List.getLast?_singleton]
    rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  | succ q ih =>
    have hne : fixedLimbsLE (q + 1) (cur / (2 ^ 64)) ≠ [] := fun h => by
      have hlen := (fixedLimbsLE_length (q + 1) _).symm.trans (congrArg List.length h)
      cases hlen
    calc (fixedLimbsLE (q + 1 + 1) cur).getLast?
        = (fixedLimbsLE (q + 1) (cur / (2 ^ 64))).getLast? := by
          dsimp only [fixedLimbsLE]
          cases htl : fixedLimbsLE (q + 1) (cur / (2 ^ 64)) with
          | nil => exact (hne htl).elim | cons _ _ => rfl
      _ = some (UInt64.ofNat (((cur / (2 ^ 64)) / (2 ^ (64 * q))) % (2 ^ 64))) := ih _
      _ = some (UInt64.ofNat ((cur / (2 ^ (64 * (q + 1)))) % (2 ^ 64))) := by
          rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_comm 64 (64 * q), ← Nat.mul_succ]

theorem bvLitCanonicalB_bvNatToLimbsLE {width val : Nat}
    (_hw : 1 ≤ width) (hv : val < 2 ^ width) :
    bvLitCanonicalB width (bvNatToLimbsLE width val) = true := by
  unfold bvLitCanonicalB bvNatToLimbsLE; dsimp only
  rw [fixedLimbsLE_length, beq_self_eq_true, Bool.true_and]
  by_cases hrem0 : (width % 64 == 0) = true
  · rw [hrem0]; rfl
  · rw [Bool.eq_false_iff.mpr hrem0, Bool.false_or]
    have hremNe : width % 64 ≠ 0 := fun h => hrem0 (beq_iff_eq.mpr h)
    let q := width / 64; let r := width % 64
    have hrPos : 1 ≤ r := Nat.pos_of_ne_zero hremNe
    have hrLt : r < 64 := Nat.mod_lt width (nat_lt_ble rfl)
    have hwSplit : width = 64 * q + r := (Nat.div_add_mod width 64).symm
    have hwant : (width + 63) / 64 = q + 1 := by
      have h1 : width + 63 = 64 * (q + 1) + (r - 1) := by
        rw [hwSplit, Nat.add_assoc, Nat.mul_succ, Nat.add_assoc]
        exact congrArg (64 * q + ·) (by
          rw [Nat.add_comm 64 (r - 1)]; change r + 63 = (r - 1) + (1 + 63)
          rw [← Nat.add_assoc, Nat.sub_add_cancel hrPos])
      rw [h1, Nat.mul_add_div (nat_lt_ble rfl),
          Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le r 1) hrLt), Nat.add_zero]
    rw [hwant, fixedLimbsLE_getLast? q val]; dsimp only; rw [beq_iff_eq]; apply UInt64.toNat_inj.mp
    have htopLt : val / (2 ^ (64 * q)) < 2 ^ r :=
      Nat.div_lt_of_lt_mul ((Nat.pow_add 2 (64 * q) r).symm ▸ hwSplit ▸ hv)
    have hmod : (val / (2 ^ (64 * q))) % (2 ^ 64) = val / (2 ^ (64 * q)) :=
      Nat.mod_eq_of_lt (Nat.lt_trans htopLt (Nat.pow_lt_pow_right Nat.one_lt_two hrLt))
    have hrU64 : r.toUInt64.toNat % 64 = r := by
      have hrlt : r < 2 ^ 64 :=
        Nat.lt_trans hrLt (Nat.pow_lt_pow_right Nat.one_lt_two (nat_lt_ble (a := 6) (b := 64) rfl))
      change (r % (2 ^ 64)) % 64 = r; rw [Nat.mod_eq_of_lt hrlt, Nat.mod_eq_of_lt hrLt]
    rw [UInt64.toNat_shiftRight, hrU64, Nat.shiftRight_eq_div_pow]
    have hofNat : (UInt64.ofNat ((val / (2 ^ (64 * q))) % (2 ^ 64))).toNat =
        val / (2 ^ (64 * q)) := by
      change ((val / (2 ^ (64 * q))) % (2 ^ 64)) % (2 ^ 64) = _; rw [hmod, hmod]
    rw [hofNat]; exact Nat.div_eq_of_lt htopLt

private theorem u64_one_bit_succ (j : Nat) : (1 : UInt64).toBitVec.getLsbD (j + 1) = false := by
  change Nat.testBit (1 % 2 ^ 64) (j + 1) = false
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt one_lt_pow64,
      Nat.div_eq_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero j) Nat.one_lt_two)]; rfl

private theorem rat_hdr_pack_lo (sign : UInt64) (pLen : Nat) (hsign : sign = 0 ∨ sign = 1) :
    (sign ||| (UInt64.ofNat pLen <<< 1)) &&& 1 = sign := by
  refine UInt64.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
  rw [UInt64.toBitVec_and, BitVec.getLsbD_and, UInt64.toBitVec_or, BitVec.getLsbD_or,
      UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft,
      show (UInt64.toBitVec 1 % 64).toNat = 1 from rfl]
  cases i with
  | zero =>
    rw [decide_eq_true Nat.zero_lt_one, Bool.not_true, Bool.and_false, Bool.false_and,
        Bool.or_false]; exact Bool.and_true _
  | succ j =>
    rw [u64_one_bit_succ j, Bool.and_false]
    rcases hsign with rfl | rfl
    · exact BitVec.getLsbD_zero.symm
    · exact (u64_one_bit_succ j).symm

private theorem rat_hdr_pack_hi (sign : UInt64) (pLen : Nat)
    (hsign : sign = 0 ∨ sign = 1) (hlen : pLen < 1 <<< 62) :
    ((sign ||| (UInt64.ofNat pLen <<< 1)) >>> 1).toNat = pLen := by
  have hlen62 : pLen < 2 ^ 62 := hlen
  have hlen63 : pLen < 2 ^ 63 :=
    Nat.lt_trans hlen62 (Nat.pow_lt_pow_right Nat.one_lt_two (nat_lt_ble rfl))
  have hlen64 : pLen < 2 ^ 64 :=
    Nat.lt_trans hlen63 (Nat.pow_lt_pow_right Nat.one_lt_two (nat_lt_ble rfl))
  have heq : ((sign ||| (UInt64.ofNat pLen <<< 1)) >>> 1) = UInt64.ofNat pLen := by
    refine UInt64.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
    rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight,
        UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq',
        BitVec.getLsbD_shiftLeft, show (UInt64.toBitVec 1 % 64).toNat = 1 from rfl]
    have hsignBit : sign.toBitVec.getLsbD (1 + i) = false := by
      rw [Nat.add_comm 1 i]; rcases hsign with rfl | rfl
      · exact BitVec.getLsbD_zero
      · exact u64_one_bit_succ i
    rw [hsignBit, Bool.false_or, decide_eq_false (Nat.not_lt_of_le (Nat.le_add_right 1 i)),
        Bool.not_false, Bool.and_true, Nat.add_sub_cancel_left]
    rcases Nat.lt_or_ge i 63 with hlt | hge
    · rw [decide_eq_true (Nat.add_lt_add_left hlt 1), Bool.true_and]
    · rw [decide_eq_false (Nat.not_lt_of_le (Nat.add_le_add_left hge 1)), Bool.false_and]
      change false = Nat.testBit (pLen % 2 ^ 64) i
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hlen64,
          Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlen63 (Nat.pow_le_pow_right Nat.zero_lt_two hge))]
      rfl
  rw [heq]; exact Nat.mod_eq_of_lt hlen64

private theorem int_sign_rebuild (z : Int) :
    (if ((if z < 0 then (1 : UInt64) else 0) == 1) = true then -(Int.ofNat z.natAbs)
     else Int.ofNat z.natAbs) = z := by
  cases z with
  | ofNat m =>
    have h : ¬ Int.ofNat m < 0 := Int.not_lt.mpr (Int.natCast_nonneg m)
    rw [ite_eq_right h]; rfl
  | negSucc m => rw [ite_eq_left (Int.negSucc_lt_zero m)]; rfl

theorem limbsToRat?_ratToLimbsLE? {q : Rat} {limbs : List UInt64}
    (henc : ratToLimbsLE? q = some limbs) : limbsToRat? limbs = some q := by
  unfold ratToLimbsLE? at henc
  by_cases hnum0 : (q.num == 0) = true
  · rw [ite_eq_left hnum0] at henc; cases henc
    have hq0 : q = 0 := Rat.num_eq_zero.mp (beq_iff_eq.mp hnum0)
    subst hq0; rfl
  · rw [ite_eq_right hnum0] at henc
    have hnumNe : q.num ≠ 0 := fun h => hnum0 (beq_iff_eq.mpr h)
    let sign : UInt64 := if q.num < 0 then 1 else 0
    let pLimbs := natToLimbsLE q.num.natAbs
    let qLimbs := natToLimbsLE q.den
    change (if pLimbs.length < (1 <<< 62) then
        some ((sign ||| (UInt64.ofNat pLimbs.length <<< 1)) :: (pLimbs ++ qLimbs))
      else none) = some limbs at henc
    by_cases hlen : pLimbs.length < (1 <<< 62)
    · rw [ite_eq_left hlen] at henc; cases henc
      have hsignCases : sign = 0 ∨ sign = 1 := by
        dsimp only [sign]; by_cases hlt : q.num < 0
        · rw [ite_eq_left hlt]; exact Or.inr rfl
        · rw [ite_eq_right hlt]; exact Or.inl rfl
      have hpNe : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnumNe
      have hqNe : q.den ≠ 0 := q.den_nz
      have hpLimbsNe : pLimbs ≠ [] := fun h => hpNe ((natToLimbsLE_eq_nil_iff _).mp h)
      have hqLimbsNe : qLimbs ≠ [] := fun h => hqNe ((natToLimbsLE_eq_nil_iff _).mp h)
      have hpLenNe : pLimbs.length ≠ 0 := Nat.ne_of_gt (List.length_pos_iff.mpr hpLimbsNe)
      dsimp only [limbsToRat?]
      rw [rat_hdr_pack_lo sign pLimbs.length hsignCases,
          rat_hdr_pack_hi sign pLimbs.length hsignCases hlen,
          beq_eq_false_iff_ne.mpr hpLenNe, decide_eq_false (Nat.not_le.mpr hlen),
          bne_self_eq_false, Bool.false_or, Bool.false_or, ite_eq_right Bool.false_ne_true,
          splitAtExact_append rfl]
      dsimp only
      rw [List.isEmpty_eq_false_iff.mpr hqLimbsNe,
          nonZeroTopLimbB_natToLimbsLE q.num.natAbs, nonZeroTopLimbB_natToLimbsLE q.den,
          Bool.not_true, Bool.false_or, Bool.false_or, ite_eq_right Bool.false_ne_true,
          limbsToNat_natToLimbsLE, limbsToNat_natToLimbsLE,
          beq_eq_false_iff_ne.mpr hpNe, beq_eq_false_iff_ne.mpr hqNe,
          q.reduced, bne_self_eq_false, Bool.false_or, Bool.false_or,
          ite_eq_right Bool.false_ne_true, int_sign_rebuild q.num]
      exact congrArg some (Rat.mkRat_self q)
    · rw [ite_eq_right hlen] at henc; cases henc

theorem extractLitLimbs?_of_getElem {lits : Array UInt64} {off : Nat} {ls : List UInt64}
    (hmatch : ∀ j < ls.length, lits[off + j]? = ls[j]?) :
    extractLitLimbs? lits off ls.length = some ls := by
  induction ls generalizing off with
  | nil => rfl
  | cons l ls ih =>
    have h0 : lits[off]? = some l := Nat.add_zero off ▸ hmatch 0 (Nat.zero_lt_succ _)
    have hoffLt : off < lits.size := by
      rcases Nat.lt_or_ge off lits.size with hlt | hge
      · exact hlt
      · rw [Array.getElem?_eq_none hge] at h0; cases h0
    have hlEq : lits[off] = l := Option.some.inj ((Array.getElem?_eq_getElem hoffLt).symm.trans h0)
    have htail : ∀ j < ls.length, lits[(off + 1) + j]? = ls[j]? := fun j hj =>
      add_succ_comm off j ▸ hmatch (j + 1) (Nat.succ_lt_succ hj)
    dsimp only [List.length_cons, extractLitLimbs?]
    rw [dite_eq_left hoffLt, ih htail, hlEq]

theorem extractBoundedPoolChildren?_of_getElem {pool : Array UInt32} {bound off : Nat}
    {cs : List TermId}
    (hmatch : ∀ j < cs.length, pool[off + j]? = cs[j]?)
    (hbound : ∀ c ∈ cs, c.toNat < bound) :
    ∃ bcs : List { c : Nat // c < bound },
      extractBoundedPoolChildren? pool bound off cs.length = some bcs ∧
      bcs.map Subtype.val = cs.map UInt32.toNat := by
  induction cs generalizing off with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons c cs ih =>
    have h0 : pool[off]? = some c := Nat.add_zero off ▸ hmatch 0 (Nat.zero_lt_succ _)
    have hoffLt : off < pool.size := by
      rcases Nat.lt_or_ge off pool.size with hlt | hge
      · exact hlt
      · rw [Array.getElem?_eq_none hge] at h0; cases h0
    have hcEq : pool[off] = c := Option.some.inj ((Array.getElem?_eq_getElem hoffLt).symm.trans h0)
    have hcLt : c.toNat < bound := hbound c (List.mem_cons_self ..)
    have htailMatch : ∀ j < cs.length, pool[(off + 1) + j]? = cs[j]? := fun j hj =>
      add_succ_comm off j ▸ hmatch (j + 1) (Nat.succ_lt_succ hj)
    rcases ih htailMatch (fun d hd => hbound d (List.mem_cons_of_mem _ hd)) with
      ⟨bRest, hbRest, hmapRest⟩
    refine ⟨⟨c.toNat, hcLt⟩ :: bRest, ?_, congrArg (List.cons c.toNat) hmapRest⟩
    dsimp only [List.length_cons, extractBoundedPoolChildren?]
    rw [dite_eq_left hoffLt, hcEq, dite_eq_left hcLt, hbRest]

end

end LeanQbe.T.Examples.Cpc.Wire
