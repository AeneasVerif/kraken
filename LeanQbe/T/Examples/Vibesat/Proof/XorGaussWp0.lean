/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Proof.XorGaussSpec
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena1
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts4
import LeanQbe.T.Examples.Kissat.Proof.Spec.MemBridges
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
import LeanQbe.T.Examples.Kissat.Proof.Spec.WitnessInv1
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import Kraken.Mem
import Kraken.Separation
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# Canonical WP Proofs for `Vibesat.Src.XorGaussWasm.Part1` (`XorGaussWp0`)

Parametric `(Γ : Env)` `Func.wp` soundness proofs for functions `1..13` of `XorGaussWasm`:
1. `vg_rd32`, `vg_wr32`, `vg_rd16`, `vg_wr16`, `vg_rd8`, `vg_wr8`, `vg_popcnt32`,
   `vg_expected_mask`, `vg_clear_marks`.
2. `vibesat_export_vin1` (read-only `VIN1` export into `wasm_mem`).
3. `vg_check_base_recs`, `vg_check_clause_evs`, `vg_check_bin_evs` (strictly read-only host
   solver state; zero net `h->mrk` mutations).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp0

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.C0Step LeanQbe.T.C0HeadStep LeanQbe.T.ProofUtil
open LeanQbe.T.ProofKit
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Spec.FullBvaFwdTactics
open scoped LeanQbe.T.Examples.Kissat.Proof.Spec.FullArenaTactics
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussSpec
open Kraken.Bedrock2.Test

/-! ## 1. Unaligned `u8` Memory Rules & `rdU16At` / `rdU32At` Byte Bridges -/

private theorem bytes_split3_gen {base : BitVec 64} {bs : List UInt8} {off len : Nat}
    (hoff : off + len ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    bytes base bs =
      (Eq (((bs.drop off).take len).At (base + BitVec.ofNat 64 off)) ⋆
        (Eq ((bs.take off).At base) ⋆
          Eq ((bs.drop (off + len)).At (base + BitVec.ofNat 64 (off + len))))) := by
  have hsplit : bs = bs.take off ++ ((bs.drop off).take len ++ bs.drop (off + len)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hl1 : (bs.take off).length = off := List.length_take_of_le (by omega)
  have hl2 : ((bs.drop off).take len).length = len :=
    List.length_take_of_le (by simp only [List.length_drop]; omega)
  have hl3 : (bs.drop (off + len)).length = bs.length - (off + len) := List.length_drop
  change Eq (bs.At base) = _
  conv => lhs; rw [hsplit]
  rw [eq_append_At base (bs.take off) _ (by simp only [List.length_append, hl1, hl2, hl3]; omega),
    hl1, eq_append_At (base + BitVec.ofNat 64 off) _ _ (by simp only [hl2, hl3]; omega),
    hl2, BitVec.add_assoc, ← BitVec.ofNat_add]
  ac_rfl

private theorem bytes_replace3_gen {base : BitVec 64} {bs ys : List UInt8} {off len : Nat}
    (hoff : off + len ≤ bs.length) (hy : ys.length = len) (hlen : bs.length ≤ 2 ^ 64) :
    bytes base (bs.take off ++ ys ++ bs.drop (off + len)) =
      (Eq (ys.At (base + BitVec.ofNat 64 off)) ⋆
        (Eq ((bs.take off).At base) ⋆
          Eq ((bs.drop (off + len)).At (base + BitVec.ofNat 64 (off + len))))) := by
  have hl1 : (bs.take off).length = off := List.length_take_of_le (by omega)
  have hl3 : (bs.drop (off + len)).length = bs.length - (off + len) := List.length_drop
  change Eq ((bs.take off ++ ys ++ bs.drop (off + len)).At base) = _
  rw [List.append_assoc,
    eq_append_At base (bs.take off) _ (by simp only [List.length_append, hl1, hy, hl3]; omega),
    hl1, eq_append_At (base + BitVec.ofNat 64 off) _ _ (by simp only [hy, hl3]; omega),
    hy, BitVec.add_assoc, ← BitVec.ofNat_add]
  ac_rfl

private theorem ofBytes_one_uint8 (b : UInt8) :
    BitVec.ofInt 8 (Int.ofBytes [b]) = BitVec.ofNat 8 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  have h : Int.ofBytes [b] = (b.toNat : Int) := by simp [Int.ofBytes]
  rw [h]; simp

@[c0_load] private theorem loadVal_bytes_u8_bv {base off : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : off.toNat + 1 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    loadVal m i8 (base + off) = some (BitVec.ofNat 8 (bs[off.toNat]'(by omega)).toNat) := by
  have h1 : (bs.drop off.toNat).take 1 = [bs[off.toNat]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
  have hm' : (Eq ([bs[off.toNat]'(by omega)].At (base + BitVec.ofNat 64 off.toNat)) ⋆
      ((Eq ((bs.take off.toNat).At base) ⋆
        Eq ((bs.drop (off.toNat + 1)).At (base + BitVec.ofNat 64 (off.toNat + 1)))) ⋆ R)) m := by
    rw [bytes_split3_gen (len := 1) hoff hlen, h1] at hm
    exact sep_cast hm (by ac_rfl)
  have hld := Mem.loadInt_sep _ (base + BitVec.ofNat 64 off.toNat) 1 _ m hm'
    (by simp) (by decide)
  rw [BitVec.ofNat_toNat] at hld
  change m.loadInt (base + off) i8.bytes = some (Int.ofBytes [bs[off.toNat]'(by omega)]) at hld
  simp only [loadVal, hld, Option.bind_some, i8, ofBits, ofBytes_one_uint8]

private theorem toBytes_one_bv8 (v : BitVec 8) :
    Int.toBytes 1 (v.toNat : Int) = [UInt8.ofBitVec v] := by
  simp only [Int.toBytes, Int.take]
  congr 1
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  have hv : v.toNat < 256 := v.isLt
  have hm : ((v.toNat : Int) % (2 : Int) ^ 8).toNat = v.toNat := by omega
  simpa [UInt8.toBitVec_ofNat, BitVec.toNat_ofNat] using hm

private theorem toBytes_one_uint8 (b : UInt8) :
    Int.toBytes 1 (b.toNat : Int) = [b] := by
  have hb : [b] = [UInt8.ofBitVec b.toBitVec] := rfl
  rw [hb, ← toBytes_one_bv8 b.toBitVec]
  simp

@[c0_store] private theorem store_bytes_u8_bv {base off : BitVec 64} {bs : List UInt8}
    (v : BitVec 8) {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : off.toNat + 1 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    storeOk m i8 (base + off) ∧
      (bytes base (bs.take off.toNat ++ [UInt8.ofBitVec v] ++ bs.drop (off.toNat + 1)) ⋆ R)
        (storeMem m i8 (base + off) v) := by
  have h1 : (bs.drop off.toNat).take 1 = [bs[off.toNat]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
  have hm' : (Eq ((Int.toBytes 1 ((bs[off.toNat]'(by omega)).toNat : Int)).At
        (base + BitVec.ofNat 64 off.toNat)) ⋆
      ((Eq ((bs.take off.toNat).At base) ⋆
        Eq ((bs.drop (off.toNat + 1)).At (base + BitVec.ofNat 64 (off.toNat + 1)))) ⋆ R)) m := by
    rw [bytes_split3_gen (len := 1) hoff hlen, h1] at hm
    rw [toBytes_one_uint8]
    exact sep_cast hm (by ac_rfl)
  obtain ⟨hok, hst⟩ := store_toBytes_bits (n := 8) v rfl (by decide) hm'
  have hto : Int.toBytes (Ty.bits 8).bytes (v.toNat : Int) = [UInt8.ofBitVec v] :=
    toBytes_one_bv8 v
  rw [hto] at hst
  have hrep : (Eq ([UInt8.ofBitVec v].At (base + BitVec.ofNat 64 off.toNat)) ⋆
      ((Eq ((bs.take off.toNat).At base) ⋆
        Eq ((bs.drop (off.toNat + 1)).At (base + BitVec.ofNat 64 (off.toNat + 1)))) ⋆ R)) =
      (bytes base (bs.take off.toNat ++ [UInt8.ofBitVec v] ++ bs.drop (off.toNat + 1)) ⋆ R) := by
    rw [bytes_replace3_gen (len := 1) hoff (by simp) hlen]
    ac_rfl
  refine ⟨by simpa [BitVec.ofNat_toNat] using hok, ?_⟩
  rw [← hrep]
  simpa [BitVec.ofNat_toNat] using hst

private theorem nat_testBit_add_shl_eq {a b s i : Nat} (ha : a < 2 ^ s) :
    (a + b * 2 ^ s).testBit i = (a ||| (b <<< s)).testBit i := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases his : i < s
  · have hns : ¬ s ≤ i := Nat.not_le_of_lt his
    simp only [hns, decide_false, Bool.false_and, Bool.or_false]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt his
    have hpow : 2 ^ s = 2 ^ i * 2 ^ (k + 1) := by rw [show s = i + (k + 1) by omega, Nat.pow_add]
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hmul : b * 2 ^ s = (b * 2 ^ k * 2) * 2 ^ i := by rw [hpow, hpow2]; ac_rfl
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [hmul, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
      Nat.and_comm 1 _, Nat.and_two_pow_sub_one_eq_mod _ 1,
      Nat.and_comm 1 _, Nat.and_two_pow_sub_one_eq_mod _ 1,
      Nat.pow_one, Nat.add_mul_mod_self_right]
  · have hsi : s ≤ i := Nat.le_of_not_lt his
    have ha0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hsi))
    simp only [hsi, decide_true, Bool.true_and, ha0, Bool.false_or]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hsi
    have hpow : 2 ^ i = 2 ^ s * 2 ^ d := by rw [hd, Nat.pow_add]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [hpow, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt ha, Nat.zero_add, hd, Nat.add_sub_cancel_left]

private theorem nat_add_mul_pow_eq_or_shl {a b s : Nat} (ha : a < 2 ^ s) :
    a + b * 2 ^ s = a ||| (b <<< s) :=
  Nat.eq_of_testBit_eq fun _ => nat_testBit_add_shl_eq ha

private theorem bv_ofNat_or_eq (w x y : Nat) :
    BitVec.ofNat w (x ||| y) = BitVec.ofNat w x ||| BitVec.ofNat w y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

private theorem bv_ofNat_shl_eq (w x s : Nat) :
    BitVec.ofNat w (x <<< s) = BitVec.ofNat w x <<< s := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ofNat, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
    Nat.testBit_shiftLeft]
  by_cases hs : s ≤ i
  · have h1 : ¬ i < s := by omega
    have h2 : i - s < w := by omega
    simp [hs, h1, h2]
  · simp [hs, show i < s by omega]

private theorem u16_or_shl_eq (b0 b1 : Nat) (h0 : b0 < 256) (h1 : b1 < 256) :
    (BitVec.ofNat 16 b0 ||| (BitVec.ofNat 16 b1 <<< 8)).setWidth 32 =
      BitVec.ofNat 32 (b0 + 256 * b1) := by
  have heq : b0 + 256 * b1 = b0 ||| (b1 <<< 8) := by
    rw [Nat.mul_comm 256 _, show (256 : Nat) = 2 ^ 8 from rfl]
    exact nat_add_mul_pow_eq_or_shl h0
  rw [heq, bv_ofNat_or_eq, bv_ofNat_shl_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  by_cases hi16 : i < 16
  · by_cases hi8 : i < 8
    · simp [hi16, hi8]
    · simp [hi16, show ¬ i < 8 by omega, show i - 8 < 16 by omega, show i - 8 < 32 by omega]
  · have h0x : b0.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h0
        (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 8 ≤ i)))
    have h1x : b1.testBit (i - 8) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1
        (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 8 ≤ i - 8)))
    simp [hi16, show ¬ i < 8 by omega, h0x, h1x]

private theorem u32_or_shl_eq (b0 b1 b2 b3 : Nat) (h0 : b0 < 256) (h1 : b1 < 256)
    (h2 : b2 < 256) (_h3 : b3 < 256) :
    (BitVec.ofNat 32 b0 ||| (BitVec.ofNat 32 b1 <<< 8) |||
      (BitVec.ofNat 32 b2 <<< 16) ||| (BitVec.ofNat 32 b3 <<< 24)) =
      BitVec.ofNat 32 (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) := by
  have he1 : b0 + b1 * 2 ^ 8 = b0 ||| (b1 <<< 8) := nat_add_mul_pow_eq_or_shl h0
  have he2 : (b0 + b1 * 2 ^ 8) + b2 * 2 ^ 16 = (b0 + b1 * 2 ^ 8) ||| (b2 <<< 16) :=
    nat_add_mul_pow_eq_or_shl (by omega)
  have he3 : (b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16) + b3 * 2 ^ 24 =
      (b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16) ||| (b3 <<< 24) :=
    nat_add_mul_pow_eq_or_shl (by omega)
  rw [show b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 =
      ((b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16) + b3 * 2 ^ 24) by omega, he3, he2, he1]
  simp only [bv_ofNat_or_eq, bv_ofNat_shl_eq]

private theorem rdU16At_eq_or {wmem : List UInt8} {off : Nat} (hoff : off + 2 ≤ wmem.length) :
    (BitVec.ofNat 16 (wmem[off]'(by omega)).toNat |||
      (BitVec.ofNat 16 (wmem[off + 1]'(by omega)).toNat <<< 8)).setWidth 32 =
    rdU16At wmem off := by
  unfold rdU16At rdU8
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
    Option.getD_some, Option.getD_some]
  exact u16_or_shl_eq _ _ (wmem[off]'(by omega)).toNat_lt (wmem[off + 1]'(by omega)).toNat_lt

private theorem rdU32At_eq_or {wmem : List UInt8} {off : Nat} (hoff : off + 4 ≤ wmem.length) :
    (BitVec.ofNat 32 (wmem[off]'(by omega)).toNat |||
      (BitVec.ofNat 32 (wmem[off + 1]'(by omega)).toNat <<< 8) |||
      (BitVec.ofNat 32 (wmem[off + 2]'(by omega)).toNat <<< 16) |||
      (BitVec.ofNat 32 (wmem[off + 3]'(by omega)).toNat <<< 24)) = rdU32At wmem off := by
  unfold rdU32At rdU8
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
    List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
    Option.getD_some, Option.getD_some, Option.getD_some, Option.getD_some]
  exact u32_or_shl_eq _ _ _ _ (wmem[off]'(by omega)).toNat_lt
    (wmem[off + 1]'(by omega)).toNat_lt (wmem[off + 2]'(by omega)).toNat_lt
    (wmem[off + 3]'(by omega)).toNat_lt

private theorem list_splice_length {bs ys : List UInt8} {off : Nat}
    (hoff : off + ys.length ≤ bs.length) :
    (bs.take off ++ ys ++ bs.drop (off + ys.length)).length = bs.length := by
  simp only [List.length_append, List.length_take_of_le (by omega : off ≤ bs.length),
    List.length_drop]
  omega

private theorem list_splice_getElem? {bs ys : List UInt8} {off j : Nat}
    (hoff : off + ys.length ≤ bs.length) (hj : j < ys.length) :
    (bs.take off ++ ys ++ bs.drop (off + ys.length))[off + j]? = ys[j]? := by
  have hl : (bs.take off).length = off := List.length_take_of_le (by omega)
  rw [List.append_assoc, List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

private theorem list_splice_getElem?_outside {bs ys : List UInt8} {off i : Nat}
    (hoff : off + ys.length ≤ bs.length) (_hi : i < bs.length)
    (hout : i < off ∨ off + ys.length ≤ i) :
    (bs.take off ++ ys ++ bs.drop (off + ys.length))[i]? = bs[i]? := by
  have hl : (bs.take off).length = off := List.length_take_of_le (by omega)
  rcases hout with hlt | hge
  · rw [List.getElem?_append_left (by simp only [List.length_append, hl]; omega),
      List.getElem?_append_left (by omega), List.getElem?_take_of_lt hlt]
  · rw [List.append_assoc, List.getElem?_append_right (by omega), hl,
      List.getElem?_append_right (by omega), List.getElem?_drop]
    congr 1; omega

/-! ## 2. Byte-Accessor, Pure Helper & `vg_clear_marks` Proofs (`Functions 1..9`) -/

public section

theorem vg_rd32_wp (Γ : Env) :
    ∀ a m Q X, vgRd32Spec a m Q X → Func.wp Γ Part1.vg_rd32.body a m Q X := by
  rintro ⟨memBase, off, ⟨⟩⟩ m Q X ⟨wmem, R, hoff, hlen, hm, hQ⟩
  unfold wasmMemBytes at hm
  unfold Func.wp Part1.vg_rd32 Part1.vg_rd32_body
  dsimp only
  c0_hsteps
  rw [rdU32At_eq_or hoff]
  exact hQ

theorem vg_wr32_wp (Γ : Env) :
    ∀ a m Q X, vgWr32Spec a m Q X → Func.wp Γ Part1.vg_wr32.body a m Q X := by
  rintro ⟨memBase, off, v, ⟨⟩⟩ m Q X ⟨wmem, R, hoff, hlen, hm, hQ⟩
  unfold wasmMemBytes at hm
  unfold Func.wp Part1.vg_wr32 Part1.vg_wr32_body
  dsimp only
  c0_hsteps
  let ys := [UInt8.ofBitVec (v.setWidth 8), UInt8.ofBitVec ((v >>> 8).setWidth 8),
    UInt8.ofBitVec ((v >>> 16).setWidth 8), UInt8.ofBitVec ((v >>> 24).setWidth 8)]
  let wmem' := wmem.take off.toNat ++ ys ++ wmem.drop (off.toNat + 4)
  have hlen' : wmem'.length = wmem.length := list_splice_length (by omega)
  refine hQ wmem' _ hlen' ?_ ?_ ‹_›
  · unfold rdU32At rdU8
    dsimp only [wmem']
    have h0 : (wmem.take off.toNat ++ ys ++ wmem.drop (off.toNat + ys.length))[off.toNat]? =
        ys[0]? := by
      simpa using list_splice_getElem? (bs := wmem) (ys := ys) (off := off.toNat) (j := 0)
        (by simp [ys]; omega) (by simp [ys])
    have h1 : (wmem.take off.toNat ++ ys ++ wmem.drop (off.toNat + ys.length))[off.toNat + 1]? =
        ys[1]? :=
      list_splice_getElem? (bs := wmem) (ys := ys) (off := off.toNat) (j := 1)
        (by simp [ys]; omega) (by simp [ys])
    have h2 : (wmem.take off.toNat ++ ys ++ wmem.drop (off.toNat + ys.length))[off.toNat + 2]? =
        ys[2]? :=
      list_splice_getElem? (bs := wmem) (ys := ys) (off := off.toNat) (j := 2)
        (by simp [ys]; omega) (by simp [ys])
    have h3 : (wmem.take off.toNat ++ ys ++ wmem.drop (off.toNat + ys.length))[off.toNat + 3]? =
        ys[3]? :=
      list_splice_getElem? (bs := wmem) (ys := ys) (off := off.toNat) (j := 3)
        (by simp [ys]; omega) (by simp [ys])
    have hysL : ys.length = 4 := rfl
    rw [hysL] at h0 h1 h2 h3
    rw [h0, h1, h2, h3]
    simp only [ys, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      UInt8.toNat_ofBitVec, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  · intro i hi hout
    exact list_splice_getElem?_outside (ys := ys) (by omega) hi (by simp [ys]; exact hout)

theorem vg_rd16_wp (Γ : Env) :
    ∀ a m Q X, vgRd16Spec a m Q X → Func.wp Γ Part1.vg_rd16.body a m Q X := by
  rintro ⟨memBase, off, ⟨⟩⟩ m Q X ⟨wmem, R, hoff, hlen, hm, hQ⟩
  unfold wasmMemBytes at hm
  unfold Func.wp Part1.vg_rd16 Part1.vg_rd16_body
  dsimp only
  c0_hsteps
  rw [rdU16At_eq_or hoff]
  exact hQ

theorem vg_wr16_wp (Γ : Env) :
    ∀ a m Q X, vgWr16Spec a m Q X → Func.wp Γ Part1.vg_wr16.body a m Q X := by
  rintro ⟨memBase, off, v, ⟨⟩⟩ m Q X ⟨wmem, R, hoff, hlen, hm, hQ⟩
  unfold wasmMemBytes at hm
  unfold Func.wp Part1.vg_wr16 Part1.vg_wr16_body
  dsimp only
  c0_hsteps
  let ys := [UInt8.ofBitVec ((v.truncate 16).setWidth 8),
    UInt8.ofBitVec (((v.truncate 16) >>> 8).setWidth 8)]
  let wmem' := wmem.take off.toNat ++ ys ++ wmem.drop (off.toNat + 2)
  have hlen' : wmem'.length = wmem.length := list_splice_length (by omega)
  refine hQ wmem' _ hlen' ?_ ?_ ‹_›
  · unfold rdU16At rdU8
    dsimp only [wmem']
    have h0 : (wmem.take off.toNat ++ ys ++ wmem.drop (off.toNat + ys.length))[off.toNat]? =
        ys[0]? := by
      simpa using list_splice_getElem? (bs := wmem) (ys := ys) (off := off.toNat) (j := 0)
        (by simp [ys]; omega) (by simp [ys])
    have h1 : (wmem.take off.toNat ++ ys ++ wmem.drop (off.toNat + ys.length))[off.toNat + 1]? =
        ys[1]? :=
      list_splice_getElem? (bs := wmem) (ys := ys) (off := off.toNat) (j := 1)
        (by simp [ys]; omega) (by simp [ys])
    have hysL : ys.length = 2 := rfl
    rw [hysL] at h0 h1
    rw [h0, h1]
    simp only [ys, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      UInt8.toNat_ofBitVec, BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_and,
      show (0xFFFF#32 : BitVec 32).toNat = 2 ^ 16 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  · intro i hi hout
    exact list_splice_getElem?_outside (ys := ys) (by omega) hi (by simp [ys]; exact hout)

theorem vg_rd8_wp (Γ : Env) :
    ∀ a m Q X, vgRd8Spec a m Q X → Func.wp Γ Part1.vg_rd8.body a m Q X := by
  rintro ⟨memBase, off, ⟨⟩⟩ m Q X ⟨wmem, R, hoff, hlen, hm, hQ⟩
  unfold wasmMemBytes at hm
  unfold Func.wp Part1.vg_rd8 Part1.vg_rd8_body
  dsimp only
  c0_hsteps
  have h1 : ((BitVec.ofNat 8 (wmem[off.toNat]'(by omega)).toNat).setWidth 32) =
      BitVec.ofNat 32 (rdU8 wmem off.toNat).toNat := by
    apply BitVec.eq_of_toNat_eq
    unfold rdU8
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    simp [BitVec.toNat_setWidth]
  rw [h1]
  exact hQ

theorem vg_wr8_wp (Γ : Env) :
    ∀ a m Q X, vgWr8Spec a m Q X → Func.wp Γ Part1.vg_wr8.body a m Q X := by
  rintro ⟨memBase, off, v, ⟨⟩⟩ m Q X ⟨wmem, R, hoff, hlen, hm, hQ⟩
  unfold wasmMemBytes at hm
  unfold Func.wp Part1.vg_wr8 Part1.vg_wr8_body
  dsimp only
  c0_hsteps
  let ys := [UInt8.ofBitVec (v.truncate 8)]
  let wmem' := wmem.take off.toNat ++ ys ++ wmem.drop (off.toNat + 1)
  have hlen' : wmem'.length = wmem.length := list_splice_length (by omega)
  refine hQ wmem' _ hlen' ?_ ?_ ‹_›
  · unfold rdU8
    dsimp only [wmem']
    have h0 : (wmem.take off.toNat ++ ys ++ wmem.drop (off.toNat + ys.length))[off.toNat]? =
        ys[0]? := by
      simpa using list_splice_getElem? (bs := wmem) (ys := ys) (off := off.toNat) (j := 0)
        (by simp [ys]; omega) (by simp [ys])
    have hysL : ys.length = 1 := rfl
    rw [hysL] at h0
    rw [h0]; rfl
  · intro i hi hne
    exact list_splice_getElem?_outside (ys := ys) (by omega) hi (by simp [ys]; omega)

theorem vg_popcnt32_wp (Γ : Env) :
    ∀ a m Q X, vgPopcnt32Spec a m Q X → Func.wp Γ Part1.vg_popcnt32.body a m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X hQ
  unfold Func.wp Part1.vg_popcnt32 Part1.vg_popcnt32_body
  c0_hsteps
  exact hQ

theorem vg_expected_mask_wp (Γ : Env) :
    ∀ a m Q X, vgExpectedMaskSpec a m Q X → Func.wp Γ Part1.vg_expected_mask.body a m Q X := by
  rintro ⟨k, rhs, ⟨⟩⟩ m Q X hQ
  unfold vgExpectedMaskSpec at hQ
  dsimp only at hQ
  unfold Func.wp Part1.vg_expected_mask Part1.vg_expected_mask_body
  dsimp only
  c0_hsteps
  · simpa [vgExpectedMask, show k = 2#32 by c0_bound, show rhs ≠ 0#32 by c0_bound] using hQ
  · simpa [vgExpectedMask, show k = 2#32 by c0_bound, show rhs = 0#32 by c0_bound] using hQ
  · simpa [vgExpectedMask, show k = 3#32 by c0_bound, show rhs ≠ 0#32 by c0_bound] using hQ
  · simpa [vgExpectedMask, show k = 3#32 by c0_bound, show rhs = 0#32 by c0_bound] using hQ
  · simpa [vgExpectedMask, show k = 4#32 by c0_bound, show rhs ≠ 0#32 by c0_bound] using hQ
  · simpa [vgExpectedMask, show k = 4#32 by c0_bound, show rhs = 0#32 by c0_bound] using hQ
  · simpa [vgExpectedMask, show k = 5#32 by c0_bound, show rhs ≠ 0#32 by c0_bound] using hQ
  · simpa [vgExpectedMask, show k = 5#32 by c0_bound, show rhs = 0#32 by c0_bound] using hQ
  · have hne2 : k ≠ 2#32 := by c0_bound
    have hne3 : k ≠ 3#32 := by c0_bound
    have hne4 : k ≠ 4#32 := by c0_bound
    have hne5 : k ≠ 5#32 := by c0_bound
    simpa [vgExpectedMask, hne2, hne3, hne4, hne5] using hQ

theorem vg_clear_marks_wp (Γ : Env) :
    ∀ a m Q X, vgClearMarksSpec a m Q X → Func.wp Γ Part1.vg_clear_marks.body a m Q X := by
  rintro ⟨mrkPtr, tqPtr, cnt, ⟨⟩⟩ m Q X ⟨mrk, tq, R, _hcnt, _htq, _hmrk, hlt, hm, hQ⟩
  unfold Func.wp Part1.vg_clear_marks Part1.vg_clear_marks_body
  dsimp only
  refine wp_while_state1
    (α := { p : Nat × List (BitVec 8) //
      p.1 ≤ cnt.toNat ∧ p.2.length = mrk.length ∧
      (∀ j < p.1, p.2[(tq[j]?.getD 0#32).toNat]? = some 0#8) ∧
      (∀ v < mrk.length, (∀ j < p.1, (tq[j]?.getD 0#32).toNat ≠ v) → p.2[v]? = mrk[v]?) })
    (fun st => BitVec.ofNat 64 st.1.1)
    (fun st => cnt.toNat - st.1.1)
    (fun st m' => (array (t := i8) mrkPtr st.1.2 ⋆ array (t := i32) tqPtr tq ⋆ R) m')
    ?_ ?_
  · intro J hJ
    c0_hsteps
    exact hJ ⟨(0, mrk), ⟨Nat.zero_le _, rfl, (fun _ h => by cases h), (fun _ _ _ => rfl)⟩⟩ m hm
  · rintro J ⟨⟨i, mrkCur⟩, hi, hlen, hclr, hpres⟩ m' hm' ih
    dsimp only at hi hlen hclr hpres hm'
    have hi64 : i < 2 ^ 64 := Nat.lt_of_le_of_lt hi cnt.isLt
    c0_hsteps
    · have hi_lt : i < cnt.toNat := by c0_bound
      have htq_i : i < tq.length := by omega
      have hbv_i : (BitVec.ofNat 64 i).toNat = i := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]
      have hv_lt : tq[i].toNat < mrkCur.length := by
        have h0 := hlt i hi_lt
        rw [List.getElem?_eq_getElem htq_i, Option.getD_some] at h0
        omega
      have hmul1 : mrkPtr + (tq[i]'htq_i).setWidth 64 =
          mrkPtr + BitVec.ofNat 64 (i8.bytes * tq[i].toNat) := by
        rw [show i8.bytes = 1 from rfl, Nat.one_mul]
        congr 1; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans tq[i].isLt (by decide : 2 ^ 32 < 2 ^ 64))]
      have hm_at : storeOk m' i8 (mrkPtr + (tq[i]'htq_i).setWidth 64) ∧
          (array (t := i8) mrkPtr (mrkCur.set tq[i].toNat 0#8) ⋆ array (t := i32) tqPtr tq ⋆ R)
            (storeMem m' i8 (mrkPtr + (tq[i]'htq_i).setWidth 64) (BitVec.truncate 8 0#32)) := by
        obtain ⟨hok, hst⟩ := store_array (t := i8) (a := mrkPtr) (i := tq[i].toNat)
          (xs := mrkCur) (R := array (t := i32) tqPtr tq ⋆ R) 0#8 (by decide) hv_lt
          (sep_cast hm' (by ac_rfl))
        rw [← hmul1] at hok hst
        exact ⟨hok, sep_cast hst (by ac_rfl)⟩
      refine ⟨by simpa [hbv_i] using hm_at.1, ?_⟩
      c0_hsteps
      have hnext := ih ⟨(i + 1, mrkCur.set tq[i].toNat 0#8), ⟨by omega, by simpa using hlen,
        (fun j hj => by
          by_cases hji : j = i
          · subst hji; simp [List.getElem?_eq_getElem htq_i, hv_lt]
          · have hj' : j < i := by omega
            by_cases hveq : (tq[j]?.getD 0#32).toNat = tq[i].toNat
            · rw [hveq]; simp [hv_lt]
            · rw [List.getElem?_set_ne (Ne.symm hveq)]; exact hclr j hj'),
        (fun v hv hne => by
          have hne' := hne i (by simp)
          rw [List.getElem?_eq_getElem htq_i, Option.getD_some] at hne'
          rw [List.getElem?_set_ne hne']
          exact hpres v hv fun j hj => hne j (by simp; omega))⟩⟩ _ (by dsimp only; omega)
        (by simpa [hbv_i] using hm_at.2)
      simpa [BitVec.ofNat_add] using hnext
    · have hi_eq : i = cnt.toNat := by
        have hge : cnt.toNat ≤ i := by c0_bound
        omega
      subst hi_eq
      exact hQ mrkCur m' hlen hclr hpres hm'

/-! ## 3. Spec Extractors & Read-Only Verification WPs (`Functions 10..13`) -/

private theorem sat_subset {Γ : Env} {xs ys : List SpecEntry}
    (h : Γ.Sat ys) (hsub : ∀ e ∈ xs, e ∈ ys) : Γ.Sat xs :=
  fun e he => h e (hsub e he)

theorem has_vg_rd32 {Γ : Env} (h : Γ.Sat xorGaussSpecs) : Γ.Has "vg_rd32" vgRd32Spec :=
  h ⟨"vg_rd32", [i64, i64], [i32], vgRd32Spec, true⟩ (by simp [xorGaussSpecs])

theorem has_vg_wr32 {Γ : Env} (h : Γ.Sat xorGaussSpecs) : Γ.Has "vg_wr32" vgWr32Spec :=
  h ⟨"vg_wr32", [i64, i64, i32], [], vgWr32Spec, true⟩ (by simp [xorGaussSpecs])

theorem has_vg_rd16 {Γ : Env} (h : Γ.Sat xorGaussSpecs) : Γ.Has "vg_rd16" vgRd16Spec :=
  h ⟨"vg_rd16", [i64, i64], [i32], vgRd16Spec, true⟩ (by simp [xorGaussSpecs])

theorem has_vg_wr16 {Γ : Env} (h : Γ.Sat xorGaussSpecs) : Γ.Has "vg_wr16" vgWr16Spec :=
  h ⟨"vg_wr16", [i64, i64, i32], [], vgWr16Spec, true⟩ (by simp [xorGaussSpecs])

theorem has_vg_rd8 {Γ : Env} (h : Γ.Sat xorGaussSpecs) : Γ.Has "vg_rd8" vgRd8Spec :=
  h ⟨"vg_rd8", [i64, i64], [i32], vgRd8Spec, true⟩ (by simp [xorGaussSpecs])

theorem has_vg_wr8 {Γ : Env} (h : Γ.Sat xorGaussSpecs) : Γ.Has "vg_wr8" vgWr8Spec :=
  h ⟨"vg_wr8", [i64, i64, i32], [], vgWr8Spec, true⟩ (by simp [xorGaussSpecs])

theorem has_vg_popcnt32 {Γ : Env} (h : Γ.Sat xorGaussSpecs) : Γ.Has "vg_popcnt32" vgPopcnt32Spec :=
  h ⟨"vg_popcnt32", [i32], [i32], vgPopcnt32Spec, true⟩ (by simp [xorGaussSpecs])

theorem has_vg_expected_mask {Γ : Env} (h : Γ.Sat xorGaussSpecs) :
    Γ.Has "vg_expected_mask" vgExpectedMaskSpec :=
  h ⟨"vg_expected_mask", [i32, i32], [i32], vgExpectedMaskSpec, true⟩ (by simp [xorGaussSpecs])

theorem has_vg_clear_marks {Γ : Env} (h : Γ.Sat xorGaussSpecs) :
    Γ.Has "vg_clear_marks" vgClearMarksSpec :=
  h ⟨"vg_clear_marks", [i64, i64, i64], [], vgClearMarksSpec, true⟩ (by simp [xorGaussSpecs])

theorem has_vibesat_wasm_xorgauss {Γ : Env} (h : Γ.Sat xorGaussDeps) :
    Γ.Has "vibesat_wasm_xorgauss" vibesatWasmExternSpec :=
  h ⟨"vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32],
      vibesatWasmExternSpec, true⟩
    (by simp [xorGaussDeps])

theorem deps_sat_arena {Γ : Env} (h : Γ.Sat xorGaussDeps) :
    Γ.Sat LeanQbe.T.Examples.Kissat.Proof.Arena.Spec.specs :=
  sat_subset h fun e he => by simp [xorGaussDeps, he]

theorem deps_sat_clause {Γ : Env} (h : Γ.Sat xorGaussDeps) :
    Γ.Sat LeanQbe.T.Examples.Kissat.Proof.Clause.Spec.specs :=
  sat_subset h fun e he => by simp [xorGaussDeps, he]

theorem deps_sat_propSearch {Γ : Env} (h : Γ.Sat xorGaussDeps) :
    Γ.Sat LeanQbe.T.Examples.Kissat.Proof.PropSearch.Spec.specs :=
  sat_subset h fun e he => by simp [xorGaussDeps, he]

theorem deps_sat_watch {Γ : Env} (h : Γ.Sat xorGaussDeps) :
    Γ.Sat LeanQbe.T.Examples.Kissat.Proof.Watch.Spec.specs :=
  sat_subset h fun e he => by simp [xorGaussDeps, he]

private theorem fullArenaSkipShrk_bounds (ar : List (BitVec 32)) (alen : Nat) :
    ∀ k p : Nat, p ≤ alen →
      p ≤ fullArenaSkipShrk ar alen p k ∧ fullArenaSkipShrk ar alen p k ≤ alen := by
  intro k
  induction k with
  | zero => intro p hp; simp [fullArenaSkipShrk, hp]
  | succ k ih =>
    intro p hp
    simp only [fullArenaSkipShrk]
    split
    · split
      · have ⟨h1, h2⟩ := ih (p + 1) (by omega)
        exact ⟨by omega, h2⟩
      · exact ⟨by omega, by omega⟩
    · exact ⟨hp, Nat.le_refl _⟩

private theorem fullArenaNextOff_bounds {ar : List (BitVec 32)} {alen cref : Nat}
    (hlt : cref < alen) :
    cref < fullArenaNextOff ar alen cref ∧ fullArenaNextOff ar alen cref ≤ alen := by
  unfold fullArenaNextOff
  dsimp only
  split
  · exact ⟨hlt, Nat.le_refl _⟩
  · split
    · exact ⟨hlt, Nat.le_refl _⟩
    · split
      · have hb := fullArenaSkipShrk_bounds ar alen
          (alen - (cref + 3 + (ar[cref + 2]?.getD 0#32).toNat))
          (cref + 3 + (ar[cref + 2]?.getD 0#32).toNat) (by omega)
        exact ⟨by omega, hb.2⟩
      · exact ⟨by omega, by omega⟩

private theorem bv64_mask_bounds (x msk : BitVec 64)
    (hfit : x.toNat + msk.toNat < 2 ^ 64) :
    (x &&& ~~~msk).toNat ≤ x.toNat ∧ x.toNat ≤ (x &&& ~~~msk).toNat + msk.toNat := by
  have hle1 : (x &&& ~~~msk).toNat ≤ x.toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_left
  have hle2 : (x &&& msk).toNat ≤ msk.toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_right
  have h1 : x = (x &&& ~~~msk) ||| (x &&& msk) := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [hk]; cases x[k] <;> cases msk[k] <;> simp
  have h2 : (x &&& ~~~msk) &&& (x &&& msk) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [hk]; cases x[k] <;> cases msk[k] <;> simp
  have h3 := BitVec.add_eq_or_of_and_eq_zero (x &&& ~~~msk) (x &&& msk) h2
  have h4 : x.toNat = (x &&& ~~~msk).toNat + (x &&& msk).toNat := by
    have := congrArg BitVec.toNat (h1.trans h3.symm)
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)] at this
    exact this
  exact ⟨hle1, by omega⟩

private def WasmBufState (c : FullCfg) (ext : List (BitVec 64)) (s : FullState)
    (memBase memCap : BitVec 64) (R : Mem 64 → Prop) (m' : Mem 64) : Prop :=
  ∃ wmem : List UInt8, wmem.length = memCap.toNat ∧
    (FullM6HdrMem c ext s ⋆ bytes memBase wmem ⋆ R) m'

private theorem wasmBuf_of_region {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {memBase memCap : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FullM6HdrMem c ext s ⋆ region memBase memCap.toNat ⋆ R) m) :
    WasmBufState c ext s memBase memCap R m := by
  have hm_sub : ∀ f, region memBase memCap.toNat f →
      ∃ bs : List UInt8, bs.length = memCap.toNat ∧ bytes memBase bs f :=
    fun _ ⟨bs, h1, h2⟩ => ⟨bs, h1, h2.symm⟩
  have hm1 : ((fun f => ∃ bs : List UInt8, bs.length = memCap.toNat ∧ bytes memBase bs f) ⋆
      (FullM6HdrMem c ext s ⋆ R)) m := sep_cast (sep_mono_mid hm_sub hm) (by ac_rfl)
  rw [sep_ex_l] at hm1
  obtain ⟨wmem, hm2⟩ := hm1
  rw [sep_pure_l] at hm2
  obtain ⟨hwlen, hm3⟩ := hm2
  exact ⟨wmem, hwlen, sep_cast hm3 (by ac_rfl)⟩

private theorem wasmBuf_to_region {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {memBase memCap : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : WasmBufState c ext s memBase memCap R m) :
    (FullM6HdrMem c ext s ⋆ region memBase memCap.toNat ⋆ R) m := by
  obtain ⟨wmem, hlen, hmb⟩ := hm
  exact sep_mono_mid (fun _ h => ⟨wmem, hlen, h.symm⟩) hmb

private theorem wasmBuf_vg_wr32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {memBase memCap off : BitVec 64} {v : BitVec 32}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hWr32 : Γ.Has "vg_wr32" vgWr32Spec)
    (hoff : off.toNat + 4 ≤ memCap.toNat)
    (hm : WasmBufState c ext s memBase memCap R m')
    {k : Tup Val [] → Expr Val Cont rs}
    (hk : ∀ m'', WasmBufState c ext s memBase memCap R m'' → wp Γ Q X (k ()) m'') :
    wp Γ Q X (.call (as := [i64, i64, i32]) "vg_wr32"
      (Arg.var memBase, Arg.var off, Arg.var v, ()) k) m' := by
  obtain ⟨wmem, hwlen, hm'⟩ := hm
  c0_call hWr32
  refine ⟨wmem, FullM6HdrMem c ext s ⋆ R, by omega, by rw [hwlen]; exact memCap.isLt,
    sep_cast hm' (by ac_rfl), fun wmem' m'' hlen' _ _ hm'' => ?_⟩
  exact hk m'' ⟨wmem', hlen'.trans hwlen, sep_cast hm'' (by ac_rfl)⟩

private theorem wasmBuf_vg_wr16 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {memBase memCap off : BitVec 64} {v : BitVec 32}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hWr16 : Γ.Has "vg_wr16" vgWr16Spec)
    (hoff : off.toNat + 2 ≤ memCap.toNat)
    (hm : WasmBufState c ext s memBase memCap R m')
    {k : Tup Val [] → Expr Val Cont rs}
    (hk : ∀ m'', WasmBufState c ext s memBase memCap R m'' → wp Γ Q X (k ()) m'') :
    wp Γ Q X (.call (as := [i64, i64, i32]) "vg_wr16"
      (Arg.var memBase, Arg.var off, Arg.var v, ()) k) m' := by
  obtain ⟨wmem, hwlen, hm'⟩ := hm
  c0_call hWr16
  refine ⟨wmem, FullM6HdrMem c ext s ⋆ R, by omega, by rw [hwlen]; exact memCap.isLt,
    sep_cast hm' (by ac_rfl), fun wmem' m'' hlen' _ _ hm'' => ?_⟩
  exact hk m'' ⟨wmem', hlen'.trans hwlen, sep_cast hm'' (by ac_rfl)⟩

private theorem wasmBuf_full_arena_next {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {memBase memCap : BitVec 64} {cref : BitVec 32}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hNext : Γ.Has "kissat_arena_next" fullArenaNextSpec)
    (hlen : s.LengthsOk c)
    (hm : WasmBufState c ext s memBase memCap R m')
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X
      (k (BitVec.ofNat 32 (fullArenaNextOff s.core.arena s.core.arena_len cref.toNat), ())) m') :
    wp Γ Q X (.call (as := [i64, i32]) "kissat_arena_next"
      (Arg.var c.hdr, Arg.var cref, ()) k) m' := by
  obtain ⟨wmem, _, hm'⟩ := hm
  c0_call hNext
  refine ⟨c, s, m6ExtMem (m6ExtAddr c.hdr) ext ⋆ bytes memBase wmem ⋆ R, rfl, hlen, ?_, hk⟩
  unfold FullM6HdrMem at hm'
  exact sep_cast hm' (by ac_rfl)

private theorem sep_swap_emp (A B C D : Mem 64 → Prop) {m : Mem 64}
    (h : (B ⋆ (A ⋆ (C ⋆ (D ⋆ emp)))) m) : (A ⋆ B ⋆ (C ⋆ D)) m := by
  rw [sep_emp] at h
  exact sep_cast h (by rw [← sep_assoc, sep_comm B A, sep_assoc])

private theorem wasmFull_to_hdr {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {memBase memCap : BitVec 64} {wmem : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hwlen : wmem.length = memCap.toNat)
    (hm : (FullMem c s ⋆ bytes memBase wmem ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ R)) m) :
    (FullM6HdrMem c ext s ⋆ region memBase memCap.toNat ⋆ R) m := by
  refine wasmBuf_to_region ⟨wmem, hwlen, ?_⟩
  unfold FullM6HdrMem
  exact sep_cast hm (by ac_rfl)

private theorem wasmFull_vg_wr32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {memBase memCap off : BitVec 64} {v : BitVec 32}
    {wmem : List UInt8} {R : Mem 64 → Prop} {m' : Mem 64}
    (hWr32 : Γ.Has "vg_wr32" vgWr32Spec)
    (hwlen : wmem.length = memCap.toNat) (hoff : off.toNat + 4 ≤ memCap.toNat)
    (hm : (FullMem c s ⋆ bytes memBase wmem ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ R)) m')
    {k : Tup Val [] → Expr Val Cont rs}
    (hk : ∀ wmem' m'', wmem'.length = memCap.toNat →
      (FullMem c s ⋆ bytes memBase wmem' ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ R)) m'' →
      wp Γ Q X (k ()) m'') :
    wp Γ Q X (.call (as := [i64, i64, i32]) "vg_wr32"
      (Arg.var memBase, Arg.var off, Arg.var v, ()) k) m' := by
  c0_call hWr32
  refine ⟨wmem, FullMem c s ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ R),
    by omega, by rw [hwlen]; exact memCap.isLt, sep_cast hm (by ac_rfl),
    fun wmem' m'' hlen' _ _ hm'' => ?_⟩
  exact hk wmem' m'' (hlen'.trans hwlen) (sep_cast hm'' (by ac_rfl))

private theorem wasmFull_vg_wr16 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {memBase memCap off : BitVec 64} {v : BitVec 32}
    {wmem : List UInt8} {R : Mem 64 → Prop} {m' : Mem 64}
    (hWr16 : Γ.Has "vg_wr16" vgWr16Spec)
    (hwlen : wmem.length = memCap.toNat) (hoff : off.toNat + 2 ≤ memCap.toNat)
    (hm : (FullMem c s ⋆ bytes memBase wmem ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ R)) m')
    {k : Tup Val [] → Expr Val Cont rs}
    (hk : ∀ wmem' m'', wmem'.length = memCap.toNat →
      (FullMem c s ⋆ bytes memBase wmem' ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ R)) m'' →
      wp Γ Q X (k ()) m'') :
    wp Γ Q X (.call (as := [i64, i64, i32]) "vg_wr16"
      (Arg.var memBase, Arg.var off, Arg.var v, ()) k) m' := by
  c0_call hWr16
  refine ⟨wmem, FullMem c s ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ R),
    by omega, by rw [hwlen]; exact memCap.isLt, sep_cast hm (by ac_rfl),
    fun wmem' m'' hlen' _ _ hm'' => ?_⟩
  exact hk wmem' m'' (hlen'.trans hwlen) (sep_cast hm'' (by ac_rfl))

private theorem wasmFull_full_arena_next {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {memBase : BitVec 64} {wmem : List UInt8} {cref : BitVec 32}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hNext : Γ.Has "kissat_arena_next" fullArenaNextSpec)
    (hlen : s.LengthsOk c)
    (hm : (FullMem c s ⋆ bytes memBase wmem ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ R)) m')
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X
      (k (BitVec.ofNat 32 (fullArenaNextOff s.core.arena s.core.arena_len cref.toNat), ())) m') :
    wp Γ Q X (.call (as := [i64, i32]) "kissat_arena_next"
      (Arg.var c.hdr, Arg.var cref, ()) k) m' := by
  c0_call hNext
  exact ⟨c, s, m6ExtMem (m6ExtAddr c.hdr) ext ⋆ bytes memBase wmem ⋆ R, rfl, hlen,
    sep_cast hm (by ac_rfl), hk⟩

private theorem vin1_bv64_add_eq {a b : Nat} (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt h]

private theorem vin1_bv64_add3_toNat {a b : Nat} (h : a + 3 + b < 2 ^ 64) :
    (BitVec.ofNat 64 a + 3 + BitVec.ofNat 64 b).toNat = a + 3 + b := by
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (3 : BitVec 64).toNat = 3 from rfl,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a + 3 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt h]

private theorem vin1_align4_bounds (n : Nat) (hn : 2 * n + 6 < 2 ^ 64) :
    2 * n ≤ (BitVec.ofNat 64 n * 2 + 3 &&& ~~~3).toNat ∧
    (BitVec.ofNat 64 n * 2 + 3 &&& ~~~3).toNat ≤ 2 * n + 3 := by
  have hs : (BitVec.ofNat 64 n * 2 + 3).toNat = 2 * n + 3 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
      show (2 : BitVec 64).toNat = 2 from rfl,
      show (3 : BitVec 64).toNat = 3 from rfl]
    omega
  have hb := bv64_mask_bounds (BitVec.ofNat 64 n * 2 + 3) 3 (by
    rw [hs, show (3 : BitVec 64).toNat = 3 from rfl]; omega)
  rw [hs, show (3 : BitVec 64).toNat = 3 from rfl] at hb
  omega

private theorem vin1_v19_bounds (v12 memBytes : BitVec 64)
    (hle : v12.toNat + 21 ≤ memBytes.toNat) (hlt : memBytes.toNat + 7 < 2 ^ 64) :
    v12.toNat ≤ (v12 + (memBytes - v12) / 3 &&& ~~~7).toNat ∧
    (v12 + (memBytes - v12) / 3 &&& ~~~7).toNat ≤ memBytes.toNat := by
  have hp : (v12 + (memBytes - v12) / 3).toNat =
      v12.toNat + (memBytes.toNat - v12.toNat) / 3 := by
    rw [BitVec.toNat_add, BitVec.toNat_udiv,
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)),
      show (3 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hb := bv64_mask_bounds (v12 + (memBytes - v12) / 3) 7 (by
    rw [hp, show (7 : BitVec 64).toNat = 7 from rfl]; omega)
  rw [hp, show (7 : BitVec 64).toNat = 7 from rfl] at hb
  omega

private theorem vin1_clause_room_ok {outOff v19 sz : Nat}
    (ho_lt : outOff + (2 + sz) * 4 < 2 ^ 64)
    (hsz_lt : 2 + sz < 2 ^ 64)
    (hle : ¬v19 < (outOff + (2 + sz) % 2 ^ 64 * 4) % 2 ^ 64) :
    outOff + (2 + sz) * 4 ≤ v19 := by
  rw [Nat.mod_eq_of_lt hsz_lt, Nat.mod_eq_of_lt ho_lt] at hle
  omega

private theorem vin1_v559_bounds (out_w : Nat) (hlo : 16416 ≤ out_w)
    (hhi : out_w + 30 < 2 ^ 64) :
    16384 ≤ (BitVec.ofNat 64 out_w + 15 &&& ~~~15).toNat ∧
    (BitVec.ofNat 64 out_w + 15 &&& ~~~15).toNat ≤ out_w + 15 := by
  have hp : (BitVec.ofNat 64 out_w + 15).toNat = out_w + 15 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (15 : BitVec 64).toNat = 15 from rfl,
      Nat.mod_eq_of_lt (by omega : out_w < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hb := bv64_mask_bounds (BitVec.ofNat 64 out_w + 15) 15 (by
    rw [hp, show (15 : BitVec 64).toNat = 15 from rfl]; omega)
  rw [hp, show (15 : BitVec 64).toNat = 15 from rfl] at hb
  omega

private theorem vin1_finish_shr_eq (memBytes v559 : BitVec 64)
    (hle : v559.toNat ≤ memBytes.toNat) (k : Nat) (hk : k = 2) :
    ((memBytes - v559) >>> k).toNat = (memBytes.toNat - v559.toNat) / 4 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle), hk,
    Nat.shiftRight_eq_div_pow]

private theorem vin1_finish_ret_ok {memBytes v559 v667 : BitVec 64}
    (hlo : 16384 ≤ v559.toNat) (hge : 64 ≤ v667.toNat)
    (hsum : v559.toNat + v667.toNat ≤ memBytes.toNat) (hlt32 : memBytes.toNat < 2 ^ 32) :
    16384 ≤ (BitVec.setWidth 32 v559).toNat ∧ 64 ≤ (BitVec.setWidth 32 v667).toNat ∧
    (BitVec.setWidth 32 v559).toNat + (BitVec.setWidth 32 v667).toNat ≤ memBytes.toNat := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : v559.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : v667.toNat < 2 ^ 32)]
  exact ⟨hlo, hge, hsum⟩

private theorem vin1_watch_l2_idx {l wlen : Nat} (hl : l < wlen) (hw : 2 * wlen < 2 ^ 64) :
    (BitVec.ofNat 64 l * 2).toNat = 2 * l ∧
    (BitVec.ofNat 64 l * 2 + 1).toNat = 2 * l + 1 := by
  have h1 : (BitVec.ofNat 64 l * 2).toNat = 2 * l := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (2 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have h2 : (BitVec.ofNat 64 l * 2 + 1).toNat = 2 * l + 1 := by
    rw [BitVec.toNat_add, h1, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  exact ⟨h1, h2⟩

private theorem vin1_wr8_next_len {wmem : List UInt8} {off cap : Nat} {v : UInt8}
    (hl : wmem.length = cap) (ho : off < wmem.length) :
    (List.take off wmem ++ [v] ++ List.drop (off + 1) wmem).length = cap := by
  rw [List.length_append, List.length_append, List.length_take,
    List.length_drop, List.length_singleton]
  omega

private theorem vin1_j7_wr_off {outOff sz k v19 cap : Nat}
    (ho : outOff + (2 + sz) * 4 ≤ v19) (hv : v19 ≤ cap) (hk : k < sz)
    (hcap : cap < 2 ^ 64) :
    (BitVec.ofNat 64 outOff + (8 + BitVec.ofNat 64 k * 4)).toNat + 4 ≤ cap := by
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
    show (4 : BitVec 64).toNat = 4 from rfl]
  omega

private theorem vin1_j7_out_eq (outOff : Nat) (a : BitVec 32) :
    BitVec.ofNat 64 outOff + (2 + BitVec.setWidth 64 a) * 4 =
    BitVec.ofNat 64 (outOff + (2 + a.toNat) * 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (2 : BitVec 64).toNat = 2 from rfl, show (4 : BitVec 64).toNat = 4 from rfl]
  have := a.isLt; omega

private theorem vin1_l2_wr0_bound {out5 v19 cap : Nat}
    (hrm : out5 + 8 ≤ v19) (hv : v19 ≤ cap) (hcap : cap < 2 ^ 64) :
    (BitVec.ofNat 64 out5).toNat + 4 ≤ cap := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem vin1_l2_wr4_bound {out5 v19 cap : Nat}
    (hrm : out5 + 8 ≤ v19) (hv : v19 ≤ cap) (hcap : cap < 2 ^ 64) :
    (BitVec.ofNat 64 out5 + 4).toNat + 4 ≤ cap := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (4 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem vin1_lit32_vals_lt {lit : BitVec 32} {cv mv vlen : Nat}
    (hvals : vlen = 2 * mv) (hcm : cv ≤ mv) (hcv : 2 * cv < 2 ^ 64)
    (hlt : ¬ cv % 2 ^ 64 * BitVec.toNat (2 : BitVec 64) % 2 ^ 64 ≤ lit.toNat) :
    (BitVec.setWidth 64 lit).toNat < vlen := by
  rw [show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega : cv < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : cv * 2 < 2 ^ 64)] at hlt
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := lit.isLt; omega), hvals]
  omega

private theorem vin1_hdr_write_le {off sz memBytes cap : Nat}
    (h0 : off + sz ≤ 16416) (hMin : 524288 ≤ memBytes) (hLe : memBytes ≤ cap) :
    off + sz ≤ cap := by omega

private theorem vin1_next_off_cast (ar : List (BitVec 32)) (alen cref : Nat)
    (h1 : cref + 3 ≤ alen) (h2 : alen < 2 ^ 32) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 cref)).toNat = cref ∧
    cref < fullArenaNextOff ar alen cref ∧
    fullArenaNextOff ar alen cref ≤ alen ∧
    BitVec.setWidth 64 (BitVec.ofNat 32 (fullArenaNextOff ar alen cref)) =
      BitVec.ofNat 64 (fullArenaNextOff ar alen cref) := by
  have hcr_u64 : cref < 2 ^ 64 := by omega
  have hcast : (BitVec.setWidth 32 (BitVec.ofNat 64 cref)).toNat = cref := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hB := fullArenaNextOff_bounds (ar := ar) (alen := alen)
    (cref := (BitVec.setWidth 32 (BitVec.ofNat 64 cref)).toNat) (by rw [hcast]; omega)
  rw [hcast] at hB
  have hNext_lt : fullArenaNextOff ar alen cref < 2 ^ 32 := Nat.lt_of_le_of_lt hB.2 h2
  refine ⟨hcast, hB.1, hB.2, BitVec.eq_of_toNat_eq ?_⟩
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hNext_lt, Nat.mod_eq_of_lt (Nat.lt_trans hNext_lt (by decide))]

private theorem vin1_l2_watch_ok {c : FullCfg} {F0} {s : FullState}
    (hW_ex : ∃ F_cur, FullWitnessInv c F0 F_cur s.core) (hLen : s.LengthsOk c)
    {l : Nat} (hl_lt : l < 2 * s.core.cur_vars)
    (h2l : l * 2 < s.core.wvec.length) (h2l1 : l * 2 + 1 < s.core.wvec.length) :
    (s.core.wvec[l * 2]'h2l).toNat + (s.core.wvec[l * 2 + 1]'h2l1).toNat ≤ s.core.wlen ∧
    s.core.wlen ≤ s.core.wstk.length := by
  have hwvec_len := hLen.core_ok.wvec_len
  obtain ⟨F_cur, hW⟩ := hW_ex
  have hb := hW.watches.bounds l hl_lt
  unfold fullWatchOffCore fullWatchSizeCore at hb
  have h2l' : 2 * l < s.core.wvec.length := by rw [hwvec_len]; omega
  have h2l1' : 2 * l + 1 < s.core.wvec.length := by rw [hwvec_len]; omega
  have hg0 : (s.core.wvec[2 * l]?.getD 0#32).toNat = (s.core.wvec[l * 2]'h2l).toNat := by
    rw [List.getElem?_eq_getElem h2l', Option.getD_some]; simp only [Nat.mul_comm 2 l]
  have hg1 : (s.core.wvec[2 * l + 1]?.getD 0#32).toNat =
      (s.core.wvec[l * 2 + 1]'h2l1).toNat := by
    rw [List.getElem?_eq_getElem h2l1', Option.getD_some]; simp only [Nat.mul_comm 2 l]
  refine ⟨by omega, ?_⟩
  rw [hLen.core_ok.wstk_len_arr]; exact hLen.core_ok.wlen_le

private theorem vin1_finish_sub_div (memBytes v559 : BitVec 64)
    (h : v559.toNat ≤ memBytes.toNat) :
    (2 ^ 64 - v559.toNat + memBytes.toNat) % 2 ^ 64 / 4 =
      (memBytes.toNat - v559.toNat) / 4 ∧
    (memBytes - v559) >>> (2 : Nat) =
      BitVec.ofNat 64 ((memBytes.toNat - v559.toNat) / 4) := by
  have hmod : (2 ^ 64 - v559.toNat + memBytes.toNat) % 2 ^ 64 =
      memBytes.toNat - v559.toNat := by omega
  refine ⟨by rw [hmod], BitVec.eq_of_toNat_eq ?_⟩
  rw [vin1_finish_shr_eq memBytes v559 h 2 rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

private theorem vin1_l3_hdr_arith (cref alen x : Nat) (hcr3 : cref + 3 ≤ alen)
    (hal : alen < 2 ^ 32) (hx_lt : x < 2 ^ 32)
    (hle : (cref + 3 + x) % 2 ^ 64 ≤ alen % 2 ^ 64) (hx_hi : x ≤ 16) :
    (BitVec.ofNat 64 cref + 2).toNat = cref + 2 ∧ cref + 3 + x ≤ alen ∧ 2 + x < 2 ^ 64 := by
  refine ⟨?_, ?_, by omega⟩
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (2 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hle; exact hle

private theorem vin1_l3_j_ok (ar_len : Nat) {alen cref sz j : Nat}
    (hcr_sz : cref + 3 + sz ≤ alen) (hal_arr : alen ≤ ar_len)
    (hal_32 : alen < 2 ^ 32) (hj : j ≤ sz) (hlt : j % 2 ^ 64 < sz) :
    j < sz ∧ cref + 3 + j < ar_len ∧
      (BitVec.ofNat 64 cref + 3 + BitVec.ofNat 64 j).toNat = cref + 3 + j := by
  have hj_lt : j < sz := by rwa [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at hlt
  exact ⟨hj_lt, by omega, vin1_bv64_add3_toNat (by omega)⟩

private theorem vin1_l3_wr2_bounds {outOff sz v19 memCap : Nat}
    (hRoom : outOff + (2 + sz) * 4 ≤ v19) (hsz : 3 ≤ sz) (hv19 : v19 ≤ memCap)
    (hCap : memCap < 2 ^ 64) :
    (BitVec.ofNat 64 outOff).toNat + 4 ≤ memCap ∧
      (BitVec.ofNat 64 outOff + 4).toNat + 4 ≤ memCap ∧ outOff < 2 ^ 64 := by
  have ho_u64 : outOff < 2 ^ 64 := by omega
  have h1 : (BitVec.ofNat 64 outOff).toNat = outOff := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho_u64]
  have h2 : (BitVec.ofNat 64 outOff + 4).toNat = outOff + 4 := by
    rw [BitVec.toNat_add, h1, show (4 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]; exact ⟨by omega, by omega, ho_u64⟩

private theorem vin1_l2_k5_ok {w0 wsz wlen wstk_len k5 : Nat}
    (hw0_lt : w0 < 2 ^ 32) (hwsz_lt : wsz < 2 ^ 32)
    (hw_bnd : w0 + wsz ≤ wlen) (hwstk_le : wlen ≤ wstk_len) (hk5_le : k5 ≤ w0 + wsz + 1)
    (hc_k5 : k5 % 2 ^ 64 < (w0 + wsz) % 2 ^ 64) :
    k5 < w0 + wsz ∧ (BitVec.ofNat 64 k5).toNat = k5 ∧
      (BitVec.ofNat 64 k5).toNat < wstk_len := by
  have hk5_lt : k5 < w0 + wsz := by
    rwa [Nat.mod_eq_of_lt (by omega : k5 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : w0 + wsz < 2 ^ 64)] at hc_k5
  have hbv : (BitVec.ofNat 64 k5).toNat = k5 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hk5_lt, hbv, by rw [hbv]; omega⟩

private theorem vin1_finish_v667_ok {n memBytes v559 : Nat}
    (hn2 : n ≤ 4194304) (hv559_rem : v559 + 4096 < memBytes) (hmem : memBytes < 2 ^ 32)
    (h64 : ¬ (BitVec.ofNat 64 n &&& ~~~15).toNat < (64 : BitVec 64).toNat)
    (hsum : ¬ memBytes < (v559 + (BitVec.ofNat 64 n &&& ~~~15).toNat) % 2 ^ 64) :
    64 ≤ (BitVec.ofNat 64 n &&& ~~~15).toNat ∧
      v559 + (BitVec.ofNat 64 n &&& ~~~15).toNat ≤ memBytes := by
  have hb := bv64_mask_bounds (BitVec.ofNat 64 n) 15 (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
      show (15 : BitVec 64).toNat = 15 from rfl]; omega)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    show (15 : BitVec 64).toNat = 15 from rfl] at hb
  have hge : 64 ≤ (BitVec.ofNat 64 n &&& ~~~15).toNat := by
    rw [show (64 : BitVec 64).toNat = 64 from rfl] at h64; exact Nat.not_lt.mp h64
  rw [Nat.mod_eq_of_lt (by omega : v559 + (BitVec.ofNat 64 n &&& ~~~15).toNat < 2 ^ 64)] at hsum
  exact ⟨hge, by omega⟩

private theorem vin1_finish_rem_lt {v559 memBytes : Nat} (hv559_u64 : v559 + 4096 < 2 ^ 64)
    (hc : ¬ memBytes ≤ (v559 + (4096 : BitVec 64).toNat) % 2 ^ 64) : v559 + 4096 < memBytes := by
  rw [show (4096 : BitVec 64).toNat = 4096 from rfl, Nat.mod_eq_of_lt hv559_u64] at hc; omega

private theorem vin1_finish_jm_hi {memBytes v559 : Nat}
    (hsub_div : (2 ^ 64 - v559 + memBytes) % 2 ^ 64 / 4 = (memBytes - v559) / 4)
    (hc : (4194304 : BitVec 64).toNat < (2 ^ 64 - v559 + memBytes) % 2 ^ 64 / 4) :
    4194304 ≤ (memBytes - v559) / 4 ∧ 4194304 ≤ 4194304 := by
  rw [hsub_div, show (4194304 : BitVec 64).toNat = 4194304 from rfl] at hc
  exact ⟨by omega, Nat.le_refl _⟩

private theorem vin1_finish_jm_lo {memBytes v559 : Nat}
    (hsub_div : (2 ^ 64 - v559 + memBytes) % 2 ^ 64 / 4 = (memBytes - v559) / 4)
    (hc : ¬ (4194304 : BitVec 64).toNat < (2 ^ 64 - v559 + memBytes) % 2 ^ 64 / 4) :
    (memBytes - v559) / 4 ≤ (memBytes - v559) / 4 ∧ (memBytes - v559) / 4 ≤ 4194304 := by
  rw [hsub_div, show (4194304 : BitVec 64).toNat = 4194304 from rfl] at hc
  exact ⟨Nat.le_refl _, by omega⟩

theorem vibesat_export_vin1_wp (Γ : Env) (hDeps : Γ.Sat xorGaussDeps)
    (hSat : Γ.Sat xorGaussSpecs) :
    ∀ a m Q X, vibesatExportVin1Spec a m Q X →
      Func.wp Γ Part1.vibesat_export_vin1.body a m Q X := by
  intro ⟨h, memBase, memBytes, ⟨⟩⟩ m Q X hPre
  obtain ⟨c, F0, ext, s, memCap, R, rfl, hInv, hMin, hLe, hLt32, hm, hk⟩ := hPre
  have bv1 : ∀ {n : Nat}, n + 1 < 2 ^ 64 → BitVec.ofNat 64 n + 1 = BitVec.ofNat 64 (n + 1) :=
    vin1_bv64_add_eq
  have bv2 : ∀ {n : Nat}, n + 2 < 2 ^ 64 → BitVec.ofNat 64 n + 2 = BitVec.ofNat 64 (n + 2) :=
    vin1_bv64_add_eq
  have bv8 : ∀ {n : Nat}, n + 8 < 2 ^ 64 → BitVec.ofNat 64 n + 8 = BitVec.ofNat 64 (n + 8) :=
    vin1_bv64_add_eq
  have hCap32 : memCap.toNat < 2 ^ 64 := memCap.isLt
  have hLen : s.LengthsOk c := hInv.2.2.1.lengths; have hcv_max := hLen.core_ok.cur_vars_le
  have hcv_lt : s.core.cur_vars < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hcv_max (by have := c.hmaxv; unfold dimacsBound at this; omega)
  have harena_lt32 : s.core.arena_len < 2 ^ 32 := Nat.lt_of_le_of_lt hLen.core_ok.arena_len_le
    (by have := c.harena; unfold dimacsBound at this; omega)
  have hNext : Γ.Has "kissat_arena_next" fullArenaNextSpec :=
    Kissat.Proof.Arena.Spec.has_kissat_arena_next (deps_sat_arena hDeps)
  have hWr32 := has_vg_wr32 hSat; have hWr16 := has_vg_wr16 hSat
  unfold Func.wp Part1.vibesat_export_vin1; simp only
  unfold Part1.vibesat_export_vin1_body
  let MemInv (w : List UInt8) (m' : Mem 64) : Prop := w.length = memCap.toNat ∧
    (FullMem c s ⋆ bytes memBase w ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ R)) m'
  have hm' : (FullMem c s ⋆
      (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ region memBase memCap.toNat ⋆ R)) m :=
    by unfold FullM6HdrMem at hm; exact sep_cast hm (by ac_rfl)
  c0_hfast
  · exact hk _ _ _ _ (by simp) hm
  · exact hk _ _ _ _ (by simp) hm
  · exact hk _ _ _ _ (by simp) hm
  · obtain ⟨wmem0, hwlen0, hm0⟩ := wasmBuf_of_region hm
    have hm0' : MemInv wmem0 m :=
      ⟨hwlen0, by unfold FullM6HdrMem at hm0; exact sep_cast hm0 (by ac_rfl)⟩
    clear hm hm' hm0
    have hcv_bound : s.core.cur_vars ≤ 2000000 :=
      by have : ¬ (BitVec.toNat 2000000#64 < s.core.cur_vars % 2 ^ 64) := by assumption
         rw [Nat.mod_eq_of_lt hcv_lt] at this; dsimp at this; omega
    have hv11_b := vin1_align4_bounds s.core.cur_vars (by omega)
    have hv12_lt : 16416 + (BitVec.ofNat 64 s.core.cur_vars * 2 + 3 &&& ~~~3).toNat + 8192 <
        memBytes.toNat :=
      by have h_hc : ¬ memBytes.toNat ≤ (BitVec.toNat 16384#64 + BitVec.toNat 32#64 +
            (BitVec.ofNat 64 s.core.cur_vars * 2 + 3 &&& ~~~3).toNat +
            BitVec.toNat 8192#64) % 2 ^ 64 := hc
         rw [show (16384#64).toNat = 16384 from rfl, show (32#64).toNat = 32 from rfl,
           show (8192#64).toNat = 8192 from rfl, Nat.mod_eq_of_lt (by omega)] at h_hc; omega
    clear hc
    refine wp_while_state (fun st : List UInt8 × Nat => (BitVec.ofNat 64 st.2, PUnit.unit))
      (fun st => 2 * s.core.cur_vars - st.2)
      (fun st m' => MemInv st.1 m' ∧ st.2 ≤ 2 * s.core.cur_vars) ?_ ?_
    · intro J hJ; c0_hfast; exact hJ (wmem0, 0) m ⟨hm0', Nat.zero_le _⟩
    · rintro J ⟨wmem, i⟩ m' ⟨⟨hwlen, hms⟩, hi⟩ hRec; clear hm0'
      dsimp only at hwlen hi hms; c0_hfast
      · have hlt0 := hc; clear hc
        rw [show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt hcv_lt, Nat.mod_eq_of_lt (by omega : s.core.cur_vars * 2 < 2 ^ 64),
          Nat.mul_comm] at hlt0
        have hi_vals : i < s.core.vals.length := by rw [hLen.core_ok.vals_len]; omega
        c0_hfast; rw [BitVec.add_assoc]
        have hi_mem : ((16384#64 + 32#64) + BitVec.ofNat 64 i).toNat < wmem.length :=
          by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; dsimp; omega
        have hi_mem' : (16384 + 32 + BitVec.ofNat 64 (wmem, i).snd).toNat < wmem.length := hi_mem
        c0_hfast; try rw [bv1 (by omega : i + 1 < 2 ^ 64)]
        exact hRec (_, i + 1) m (show _ from Nat.sub_lt_sub_left hlt0 (Nat.lt_succ_self i))
          ⟨⟨vin1_wr8_next_len hwlen hi_mem, sep_swap_emp (FullMem c s) _
            (m6ExtMem (m6ExtAddr c.hdr) ext) R hm⟩, Nat.succ_le_of_lt hlt0⟩
      · have hge0 := hc; clear hc
        rw [show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt hcv_lt, Nat.mod_eq_of_lt (by omega : s.core.cur_vars * 2 < 2 ^ 64),
          Nat.mul_comm] at hge0
        have hi_eq : i = 2 * s.core.cur_vars := Nat.le_antisymm hi (Nat.not_lt.mp hge0); clear hge0
        refine wp_while_state (fun st : List UInt8 × Nat => (BitVec.ofNat 64 st.2, PUnit.unit))
          (fun st => (BitVec.ofNat 64 s.core.cur_vars * 2 + 3 &&& ~~~3).toNat - st.2)
          (fun st m' => MemInv st.1 m' ∧
            st.2 ≤ (BitVec.ofNat 64 s.core.cur_vars * 2 + 3 &&& ~~~3).toNat) ?_ ?_
        · intro J1 hJ1; c0_hfast; exact hJ1 (wmem, i) m' ⟨⟨hwlen, hms⟩, by omega⟩
        · rintro J1 ⟨wmem1, j⟩ m1 ⟨⟨hwlen1, hms1⟩, hj⟩ hRec1
          dsimp only at hwlen1 hj hms1; c0_hfast
          · have hlt1 := hc; clear hc
            rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at hlt1; rw [BitVec.add_assoc]
            have hj_mem : ((16384#64 + 32#64) + BitVec.ofNat 64 j).toNat < wmem1.length :=
              by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; dsimp; omega
            have hj_mem' :
                (16384 + 32 + BitVec.ofNat 64 (wmem1, j).snd).toNat < wmem1.length := hj_mem
            c0_hfast; try rw [bv1 (by omega : j + 1 < 2 ^ 64)]
            exact hRec1 (_, j + 1) m (show _ from Nat.sub_lt_sub_left hlt1 (Nat.lt_succ_self j))
              ⟨⟨vin1_wr8_next_len hwlen1 hj_mem, sep_swap_emp (FullMem c s) _
                (m6ExtMem (m6ExtAddr c.hdr) ext) R hm⟩, Nat.succ_le_of_lt hlt1⟩
          · clear hc hi_eq hRec hRec1; c0_hfast
            have hL2_box := And.intro True.intro hJ; clear hJ J1
            let v12 : BitVec 64 := 16384 + 32 + (BitVec.ofNat 64 s.core.cur_vars * 2 + 3 &&& ~~~3)
            let v19 : BitVec 64 := v12 + (memBytes - v12) / 3 &&& ~~~7
            have hv12_eq : v12.toNat =
                16416 + (BitVec.ofNat 64 s.core.cur_vars * 2 + 3 &&& ~~~3).toNat :=
              by show ((16384#64 + 32#64) +
                   (BitVec.ofNat 64 s.core.cur_vars * 2 + 3 &&& ~~~3)).toNat = _
                 rw [BitVec.toNat_add, show (16384#64 + 32#64).toNat = 16416 from rfl]; omega
            have hv19_b := vin1_v19_bounds v12 memBytes (by omega) (by omega)
            have hv19_lo : v12.toNat ≤ v19.toNat := hv19_b.1
            have hv19_hi : v19.toNat ≤ memBytes.toNat := hv19_b.2; clear hv19_b
            let BoxInv (w : List UInt8) (o nb : Nat) (m' : Mem 64) : Prop :=
              MemInv w m' ∧ v12.toNat ≤ o ∧ o ≤ v19.toNat ∧ nb ≤ o
            refine wp_while_state (ts := [i64, i64, i64])
              (fun st : List UInt8 × Nat × Nat × Nat => (BitVec.ofNat 64 st.2.1,
                BitVec.ofNat 64 st.2.2.1, BitVec.ofNat 64 st.2.2.2, PUnit.unit))
              (fun st => s.core.arena_len - st.2.2.2)
              (fun st m' => BoxInv st.1 st.2.1 st.2.2.1 m' ∧ st.2.2.2 ≤ s.core.arena_len) ?_ ?_
            · intro J3 hJ3; c0_hfast
              have hv12_ofNat : BitVec.ofNat 64 v12.toNat = v12 := BitVec.eq_of_toNat_eq
                (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt v12.isLt)
              change J3 (v12, 0, 0, PUnit.unit) m1; rw [← hv12_ofNat]
              exact hJ3 (wmem1, v12.toNat, 0, 0) m1
                ⟨⟨⟨hwlen1, hms1⟩, Nat.le_refl _, hv19_lo, Nat.zero_le _⟩, Nat.zero_le _⟩
            · rintro J3 ⟨wmem3, outOff, nBase, cref⟩ m3
                ⟨⟨⟨hwlen3, hms3⟩, ho_lo, ho_hi, hnb_le⟩, hcr_le⟩ hRec3
              clear hms1; dsimp only at hwlen3 ho_lo ho_hi hnb_le hcr_le hms3; c0_hfast
              · have hle_cr := hc; clear hc; rw [show (3 : BitVec 64).toNat = 3 from rfl] at hle_cr
                have hcr3 : cref + 3 ≤ s.core.arena_len := by omega
                have hcr0_ar : cref < s.core.arena.length :=
                  by rw [hLen.core_ok.arena_len_arr]; have := hLen.core_ok.arena_len_le; omega
                have hcr2_ar : cref + 2 < s.core.arena.length :=
                  by rw [hLen.core_ok.arena_len_arr]; have := hLen.core_ok.arena_len_le; omega
                c0_hfast; refine wasmFull_full_arena_next hNext hLen hms3 ?_
                obtain ⟨hcr_cast, hNext_lo, hNext_hi, hNextEq⟩ :=
                  vin1_next_off_cast s.core.arena s.core.arena_len cref hcr3 harena_lt32
                have hNext_lt : fullArenaNextOff s.core.arena s.core.arena_len cref < 2 ^ 32 :=
                  Nat.lt_of_le_of_lt hNext_hi harena_lt32
                c0_hstep_np
                refine wp_join_state (ts := [i64, i64]) (fun st : List UInt8 × Nat × Nat =>
                    (BitVec.ofNat 64 st.2.1, BitVec.ofNat 64 st.2.2, PUnit.unit))
                  (fun st m' => BoxInv st.1 st.2.1 st.2.2 m') ?_ ?_
                · rintro J4 ⟨wmem4, outOff4, nBase4⟩ m4
                    ⟨⟨hwlen4, hms4⟩, ho4_lo, ho4_hi, hnb4_le⟩
                  dsimp only at hwlen4 ho4_lo ho4_hi hnb4_le hms4; dsimp only; c0_hfast_nobound
                  · exfalso; have hle_n := hc; clear hc
                    rw [Nat.mod_eq_of_lt (by omega : cref < 2 ^ 64), Nat.mod_eq_of_lt
                      (by omega : cref < 2 ^ 32), Nat.mod_eq_of_lt hNext_lt] at hle_n; omega
                  · rw [hcr_cast, hNextEq]
                    have hlt := Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hNext_lo hNext_hi) hNext_lo
                    exact hRec3 (wmem4, outOff4, nBase4, fullArenaNextOff s.core.arena
                        s.core.arena_len cref) m4 (show _ from hlt)
                      ⟨⟨⟨hwlen4, hms4⟩, ho4_lo, ho4_hi, hnb4_le⟩, hNext_hi⟩
                · intro J4 hJ4
                  have hJ4s : J4 (BitVec.ofNat 64 outOff, BitVec.ofNat 64 nBase, PUnit.unit) m3 :=
                    hJ4 (wmem3, outOff, nBase) m3 ⟨⟨hwlen3, hms3⟩, ho_lo, ho_hi, hnb_le⟩
                  c0_hfast
                  · rename_i hsz_hdr hsz_lo_raw hsz_hi_raw; have hsz_le_raw := hc; clear hc
                    have hcr2_eq : (cref + BitVec.toNat (2 : BitVec 64)) % 2 ^ 64 = cref + 2 :=
                      by rw [show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
                    have hsz_lo : 3 ≤ (s.core.arena[cref + 2]).toNat :=
                      by rw [show (3 : BitVec 32).toNat = 3 from rfl] at hsz_lo_raw
                         simpa only [hcr2_eq] using hsz_lo_raw
                    have hsz_hi : (s.core.arena[cref + 2]).toNat ≤ 16 :=
                      by rw [show (16 : BitVec 32).toNat = 16 from rfl] at hsz_hi_raw
                         simpa only [hcr2_eq] using hsz_hi_raw
                    simp only [show (3 : BitVec 64).toNat = 3 from rfl, hcr2_eq] at hsz_le_raw
                    let sz := (s.core.arena[cref + 2]'hcr2_ar).toNat
                    have hal_arr : s.core.arena_len ≤ s.core.arena.length :=
                      by rw [hLen.core_ok.arena_len_arr]; exact hLen.core_ok.arena_len_le
                    obtain ⟨hsz64_eq, hcr_sz, hsz_u64⟩ := vin1_l3_hdr_arith cref s.core.arena_len sz
                      hcr3 harena_lt32 (s.core.arena[cref + 2]'hcr2_ar).isLt hsz_le_raw hsz_hi
                    have hJ5_box := And.intro True.intro hJ; clear hJ
                    have hJ5t : ∀ a b : BitVec 64, J (true, a, b, PUnit.unit) m3 := fun a b => by
                      apply hJ5_box.2; dsimp only; c0_hstep_np; c0_hstep_np
                      · c0_hfast_nobound; exact hJ4s
                      · exfalso; contradiction
                    refine wp_while_state_pure (ts := [i64, i64]) (fun p : Nat × Nat =>
                        (BitVec.ofNat 64 p.1, BitVec.ofNat 64 p.2, PUnit.unit))
                      (fun p => sz - p.2) (fun p => p.1 ≤ p.2 ∧ p.2 ≤ sz) ?_ ?_
                    · intro J6 hJ6; c0_hfast_nobound
                      exact hJ6 (0, 0) ⟨Nat.le_refl _, Nat.zero_le _⟩
                    · rintro J6 ⟨nun, j6⟩ ⟨hnun_le, hj6⟩ hRec6
                      dsimp only at hnun_le hj6; c0_hfast_nobound
                      · obtain ⟨hj6_lt, hj6_ar_nat, hcr3_j6_bv⟩ := vin1_l3_j_ok _
                          hcr_sz hal_arr harena_lt32 hj6 (by simpa only [hcr2_eq] using hc)
                        clear hc
                        have hj6_ar_bv : (BitVec.ofNat 64 cref + 3 + BitVec.ofNat 64 j6).toNat <
                            s.core.arena.length := hcr3_j6_bv.symm ▸ hj6_ar_nat
                        dsimp only; c0_hstep_np; c0_hfast_nobound
                        · exact hJ5t _ _
                        · have hlv : (BitVec.setWidth 64 s.core.arena[(BitVec.ofNat 64 cref + 3 +
                              BitVec.ofNat 64 j6).toNat]).toNat < s.core.vals.length := by
                            have h_hc := hc; clear hc
                            have hmod3 : (cref + BitVec.toNat (3 : BitVec 64) + j6) % 2 ^ 64 =
                                cref + 3 + j6 :=
                              by rw [show (3 : BitVec 64).toNat = 3 from rfl,
                                   Nat.mod_eq_of_lt (by omega)]
                            simp only [hcr3_j6_bv]; exact vin1_lit32_vals_lt hLen.core_ok.vals_len
                              hcv_max (by omega : 2 * s.core.cur_vars < 2 ^ 64)
                              (by simpa only [hmod3] using h_hc)
                          have hlt_j6 := Nat.sub_lt_sub_left hj6_lt (Nat.lt_succ_self j6)
                          c0_hstep_np; c0_hfast_nobound
                          · exact hJ5t _ _
                          · rw [bv1 (by omega : nun + 1 < 2 ^ 64), bv1 (by omega : j6 + 1 < 2 ^ 64)]
                            exact hRec6 (nun + 1, j6 + 1) (show _ from hlt_j6)
                              ⟨Nat.succ_le_succ hnun_le, Nat.succ_le_of_lt hj6_lt⟩
                          · rw [bv1 (by omega : j6 + 1 < 2 ^ 64)]
                            exact hRec6 (nun, j6 + 1) (show _ from hlt_j6)
                              ⟨Nat.le_trans hnun_le (Nat.le_succ j6), Nat.succ_le_of_lt hj6_lt⟩
                      · clear hc hJ5t; apply hJ5_box.2; dsimp only; c0_hfast_nobound
                        · exact hk _ _ _ _ (by simp) (wasmFull_to_hdr hwlen3 hms3)
                        · have hRoom : outOff + (2 + sz) * 4 ≤ v19.toNat := by
                            have hle' := hc; clear hc; simp only [hcr2_eq] at hle'
                            exact vin1_clause_room_ok (by omega : outOff + (2 + sz) * 4 < 2 ^ 64)
                              hsz_u64 hle'
                          obtain ⟨hwr0_b, hwr4_b, ho_u64⟩ := vin1_l3_wr2_bounds hRoom hsz_lo
                            (Nat.le_trans hv19_hi hLe) hCap32
                          refine wasmFull_vg_wr32 hWr32 hwlen3 hwr0_b hms3
                            fun _ _ hlen_a hms_a => ?_; c0_hfast_nobound
                          refine wasmFull_vg_wr32 hWr32 hlen_a hwr4_b hms_a
                            fun wmem_b m_b hlen_b hms_b => ?_; c0_hfast_nobound
                          refine wp_while_state (ts := [i64]) (fun st : List UInt8 × Nat =>
                              (BitVec.ofNat 64 st.2, PUnit.unit)) (fun st => sz - st.2)
                            (fun st m' => MemInv st.1 m' ∧ st.2 ≤ sz) ?_ ?_
                          · intro J7 hJ7; c0_hfast_nobound
                            exact hJ7 (wmem_b, 0) m_b ⟨⟨hlen_b, hms_b⟩, Nat.zero_le _⟩
                          · rintro J7 ⟨wmem7, k⟩ m7 ⟨⟨hlen7, hms7⟩, hk_le⟩ hRec7
                            dsimp only at hlen7 hk_le hms7; c0_hfast_nobound
                            · obtain ⟨hk_lt, hk_ar_nat, hcr3_k_bv⟩ := vin1_l3_j_ok _
                                hcr_sz hal_arr harena_lt32 hk_le (by simpa only [hcr2_eq] using hc)
                              clear hc
                              have hk_ar_bv : (BitVec.ofNat 64 cref + 3 + BitVec.ofNat 64 k).toNat <
                                  s.core.arena.length := hcr3_k_bv.symm ▸ hk_ar_nat
                              dsimp only; c0_hstep_np; c0_hfast_nobound; rw [BitVec.add_assoc]
                              refine wasmFull_vg_wr32 hWr32 hlen7 (vin1_j7_wr_off hRoom
                                (Nat.le_trans hv19_hi hLe) hk_lt hCap32) hms7
                                fun w7' m7' h7' hm7' => ?_
                              c0_hfast_nobound; rw [bv1 (by omega : k + 1 < 2 ^ 64)]
                              exact hRec7 (w7', k + 1) m7' (show _ from Nat.sub_lt_sub_left hk_lt
                                (Nat.lt_succ_self k)) ⟨⟨h7', hm7'⟩, Nat.succ_le_of_lt hk_lt⟩
                            · clear hc; simp only [hsz64_eq]
                              rw [vin1_j7_out_eq outOff (s.core.arena[cref + 2]'hcr2_ar),
                                bv1 (by omega : nBase + 1 < 2 ^ 64)]
                              exact hJ4 (wmem7, outOff + (2 + sz) * 4, nBase + 1) m7 ⟨⟨hlen7, hms7⟩,
                                show _ from Nat.le_trans ho_lo (Nat.le_add_right _ _),
                                show _ from hRoom, show _ from Nat.succ_le_of_lt (Nat.lt_of_le_of_lt
                                  hnb_le (Nat.lt_add_of_pos_right (by omega : 0 < (2 + sz) * 4)))⟩
                        · exact hJ4s
                        · exact hJ4s
                  · exact hJ4s
                  · exact hJ4s
                  · exact hJ4s
                  · exact hJ4s
              · apply hL2_box.2; dsimp only; clear hRec3 J3; c0_hfast_nogrp
                refine wp_while_state (ts := [i64, i64, i64])
                  (fun st : List UInt8 × Nat × Nat × Nat => (BitVec.ofNat 64 st.2.1,
                    BitVec.ofNat 64 st.2.2.1, BitVec.ofNat 64 st.2.2.2, PUnit.unit))
                  (fun st => 2 * s.core.cur_vars - st.2.2.2)
                  (fun st m' => BoxInv st.1 st.2.1 st.2.2.1 m' ∧ st.2.2.2 ≤ 2 * s.core.cur_vars)
                  ?_ ?_
                · intro Jw hJw; c0_hfast_nobound; exact hJw (wmem3, outOff, 0, 0) m3
                    ⟨⟨⟨hwlen3, hms3⟩, ho_lo, ho_hi, Nat.zero_le _⟩, Nat.zero_le _⟩
                · rintro Jw ⟨wmem_w, out_w, nBev, l⟩ m_w
                    ⟨⟨⟨hwlen_w, hms_w⟩, how_lo, how_hi, hnbv_le⟩, hl_le⟩ hRecW
                  dsimp only at hwlen_w how_lo how_hi hnbv_le hl_le hms_w; c0_hfast_nogrp
                  · have hl_lt : l < 2 * s.core.cur_vars := by
                      have := hc; clear hc; simp only [show (2 : BitVec 64).toNat = 2 from rfl,
                        Nat.mod_eq_of_lt (by omega : l < 2 ^ 64), Nat.mod_eq_of_lt hcv_lt,
                        Nat.mod_eq_of_lt (by omega : s.core.cur_vars * 2 < 2 ^ 64)] at this; omega
                    have hl_vals : l < s.core.vals.length := by rw [hLen.core_ok.vals_len]; omega
                    refine wp_join_state (ts := [i64, i64]) (fun st : List UInt8 × Nat × Nat =>
                        (BitVec.ofNat 64 st.2.1, BitVec.ofNat 64 st.2.2, PUnit.unit))
                      (fun st m' => BoxInv st.1 st.2.1 st.2.2 m') ?_ ?_
                    · rintro Jw4 ⟨wmem_4, out_4, nBev_4⟩ m_4
                        ⟨⟨hwlen_4, hms_4⟩, ho4_lo, ho4_hi, hnb4_le⟩
                      dsimp only at hwlen_4 ho4_lo ho4_hi hnb4_le hms_4; c0_hfast_nobound
                      rw [bv1 (by omega : l + 1 < 2 ^ 64)]
                      exact hRecW (wmem_4, out_4, nBev_4, l + 1) m_4
                        (show _ from Nat.sub_lt_sub_left hl_lt (Nat.lt_succ_self l))
                        ⟨⟨⟨hwlen_4, hms_4⟩, ho4_lo, ho4_hi, hnb4_le⟩, Nat.succ_le_of_lt hl_lt⟩
                    · intro Jw4 hJw4; c0_hfast_nobound
                      · clear hc; have hwvec_len := hLen.core_ok.wvec_len
                        have hl2_eq := vin1_watch_l2_idx (wlen := 2 * s.core.cur_vars)
                          hl_lt (by omega)
                        have hl2_0 : (BitVec.ofNat 64 l * 2).toNat < s.core.wvec.length :=
                          by rw [hl2_eq.1, hwvec_len]; omega
                        have hl2_1 : (BitVec.ofNat 64 l * 2 + 1).toNat < s.core.wvec.length :=
                          by rw [hl2_eq.2, hwvec_len]; omega
                        c0_hstep_np; c0_hstep_np; c0_hfast_nobound
                        have h2l_c : l * 2 < s.core.wvec.length := by rw [hwvec_len]; omega
                        have h2l1_c : l * 2 + 1 < s.core.wvec.length := by rw [hwvec_len]; omega
                        let w0 := (s.core.wvec[l * 2]'h2l_c).toNat
                        let wsz := (s.core.wvec[l * 2 + 1]'h2l1_c).toNat
                        have hw0_lt : w0 < 2 ^ 32 := (s.core.wvec[l * 2]'h2l_c).isLt
                        have hwsz_lt : wsz < 2 ^ 32 := (s.core.wvec[l * 2 + 1]'h2l1_c).isLt
                        obtain ⟨hw_bnd, hwstk_le⟩ :=
                          vin1_l2_watch_ok hInv.2.2.1.2 hLen hl_lt h2l_c h2l1_c
                        refine wp_while_state (ts := [i64, i64, i64])
                          (fun st : List UInt8 × Nat × Nat × Nat => (BitVec.ofNat 64 st.2.1,
                            BitVec.ofNat 64 st.2.2.1, BitVec.ofNat 64 st.2.2.2, PUnit.unit))
                          (fun st => (w0 + wsz + 1) - st.2.2.2)
                          (fun st m' => BoxInv st.1 st.2.1 st.2.2.1 m' ∧ st.2.2.2 ≤ w0 + wsz + 1)
                          ?_ ?_
                        · intro J5 hJ5; c0_hfast_nobound
                          have hw0_bv : BitVec.ofNat 64 w0 =
                              BitVec.setWidth 64 s.core.wvec[(BitVec.ofNat 64 l * 2).toNat] := by
                            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat,
                              BitVec.toNat_setWidth, hl2_eq.1, Nat.mul_comm 2 l]; rfl
                          change J5 (BitVec.ofNat 64 out_w, BitVec.ofNat 64 nBev, BitVec.setWidth 64
                            s.core.wvec[(BitVec.ofNat 64 l * 2).toNat], PUnit.unit) m_w
                          rw [← hw0_bv]; exact hJ5 (wmem_w, out_w, nBev, w0) m_w
                            ⟨⟨⟨hwlen_w, hms_w⟩, how_lo, how_hi, hnbv_le⟩,
                              Nat.le_trans (Nat.le_add_right _ wsz) (Nat.le_succ _)⟩
                        · rintro J5 ⟨wmem5, out5, nBev5, k5⟩ m5
                            ⟨⟨⟨hwlen5, hms5⟩, ho5_lo, ho5_hi, hnb5_le⟩, hk5_le⟩ hRec5
                          dsimp only at hwlen5 ho5_lo ho5_hi hnb5_le hk5_le hms5; c0_hfast_nogrp
                          · have hc_k5 : k5 % 2 ^ 64 < (w0 + wsz) % 2 ^ 64 := by
                              simpa only [show (2 : BitVec 64).toNat = 2 from rfl,
                                show (1 : BitVec 64).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by omega : l < 2 ^ 64),
                                Nat.mod_eq_of_lt (by omega : l * 2 < 2 ^ 64),
                                Nat.mod_eq_of_lt (by omega : l * 2 + 1 < 2 ^ 64)] using hc
                            obtain ⟨hk5_lt, hk5_bv, hk5_wstk_bv⟩ :=
                              vin1_l2_k5_ok hw0_lt hwsz_lt hw_bnd hwstk_le hk5_le hc_k5
                            clear hc hc_k5; c0_hfast_nogrp
                            refine wp_join_state (ts := [i64, i64, i64])
                              (fun st : List UInt8 × Nat × Nat × Nat => (BitVec.ofNat 64 st.2.1,
                                BitVec.ofNat 64 st.2.2.1, BitVec.ofNat 64 st.2.2.2, PUnit.unit))
                              (fun st m' => BoxInv st.1 st.2.1 st.2.2.1 m' ∧
                                k5 < st.2.2.2 ∧ st.2.2.2 ≤ w0 + wsz + 1) ?_ ?_
                            · rintro J6 ⟨wmem6, out6, nBev6, k6⟩ m6
                                ⟨⟨⟨hwlen6, hms6⟩, ho6_lo, ho6_hi, hnb6_le⟩, hk6_gt, hk6_le⟩
                              dsimp only at hwlen6 ho6_lo ho6_hi hnb6_le hk6_gt hk6_le hms6
                              have hlt_k6 := Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hk6_gt hk6_le)
                                hk6_gt
                              c0_hfast_nobound; exact hRec5 (wmem6, out6, nBev6, k6) m6
                                (show _ from hlt_k6) ⟨⟨⟨hwlen6, hms6⟩, ho6_lo, ho6_hi, hnb6_le⟩,
                                  hk6_le⟩
                            · intro J6 hJ6; c0_hfast_nogrp
                              · clear hc; refine wp_join_state (ts := [i64, i64])
                                  (fun st : List UInt8 × Nat × Nat => (BitVec.ofNat 64 st.2.1,
                                    BitVec.ofNat 64 st.2.2, PUnit.unit))
                                  (fun st m' => BoxInv st.1 st.2.1 st.2.2 m') ?_ ?_
                                · rintro J7 ⟨wmem7, out7, nBev7⟩ m7
                                    ⟨⟨hwlen7, hms7⟩, ho7_lo, ho7_hi, hnb7_le⟩
                                  dsimp only at hwlen7 ho7_lo ho7_hi hnb7_le hms7; c0_hfast_nobound
                                  rw [bv1 (by omega : k5 + 1 < 2 ^ 64)]
                                  exact hJ6 (wmem7, out7, nBev7, k5 + 1) m7
                                    ⟨⟨⟨hwlen7, hms7⟩, ho7_lo, ho7_hi, hnb7_le⟩,
                                      Nat.lt_succ_self k5, Nat.le_succ_of_le hk5_lt⟩
                                · intro J7 hJ7
                                  have hJ7s : J7 (BitVec.ofNat 64 out5,
                                      BitVec.ofNat 64 nBev5, PUnit.unit) m5 := hJ7 (wmem5, out5,
                                    nBev5) m5 ⟨⟨hwlen5, hms5⟩, ho5_lo, ho5_hi, hnb5_le⟩
                                  c0_hfast_nobound
                                  · have hlv2 : (BitVec.setWidth 64 (s.core.wstk[(BitVec.ofNat 64
                                        k5).toNat] &&& 2147483647)).toNat < s.core.vals.length :=
                                      by have h := hc; clear hc
                                         simp only [Nat.mod_eq_of_lt (by omega : k5 < 2 ^ 64)] at h
                                         simp only [hk5_bv]; exact vin1_lit32_vals_lt
                                           hLen.core_ok.vals_len hcv_max (by omega : 2 *
                                           s.core.cur_vars < 2 ^ 64) (Nat.not_le.mpr h)
                                    c0_hstep_np; c0_hfast_nobound
                                    · exact hk _ _ _ _ (by simp) (wasmFull_to_hdr hwlen5 hms5)
                                    · have hRoom8 : out5 + 8 ≤ v19.toNat :=
                                        by have h_hc := hc; clear hc
                                           have ho8 := Nat.lt_of_le_of_lt (Nat.add_le_add_right
                                             ho5_hi 8) (by omega : v19.toNat + 8 < 2 ^ 64)
                                           rw [show (8 : BitVec 64).toNat = 8 from rfl,
                                             Nat.mod_eq_of_lt ho8] at h_hc; exact Nat.not_lt.mp h_hc
                                      refine wasmFull_vg_wr32 hWr32 hwlen5 (vin1_l2_wr0_bound hRoom8
                                        (Nat.le_trans hv19_hi hLe) hCap32) hms5
                                        fun _ _ hlen_b1 hms_b1 => ?_; c0_hfast_nobound
                                      refine wasmFull_vg_wr32 hWr32 hlen_b1
                                        (vin1_l2_wr4_bound hRoom8 (Nat.le_trans hv19_hi hLe) hCap32)
                                        hms_b1 fun wmem_b2 m_b2 hlen_b2 hms_b2 => ?_
                                      c0_hfast_nobound; try dsimp only
                                      rw [bv1 (by omega : nBev5 + 1 < 2 ^ 64),
                                        bv8 (by omega : out5 + 8 < 2 ^ 64)]
                                      exact hJ7 (wmem_b2, out5 + 8, nBev5 + 1) m_b2 ⟨⟨hlen_b2,
                                        hms_b2⟩, Nat.le_trans ho5_lo (Nat.le_add_right _ 8), hRoom8,
                                        Nat.add_le_add hnb5_le (by decide)⟩
                                    · exact hJ7s
                                  · exact hJ7s
                                  · exact hJ7s
                              · clear hc; c0_hfast_nobound
                                rw [bv2 (by omega : k5 + 2 < 2 ^ 64)]
                                exact hJ6 (wmem5, out5, nBev5, k5 + 2) m5
                                  ⟨⟨⟨hwlen5, hms5⟩, ho5_lo, ho5_hi, hnb5_le⟩,
                                    Nat.lt_add_of_pos_right (by decide),
                                    Nat.succ_le_of_lt (Nat.succ_lt_succ hk5_lt)⟩
                          · clear hc; exact hJw4 (wmem5, out5, nBev5) m5
                              ⟨⟨hwlen5, hms5⟩, ho5_lo, ho5_hi, hnb5_le⟩
                      · exact hJw4 (wmem_w, out_w, nBev) m_w
                          ⟨⟨hwlen_w, hms_w⟩, how_lo, how_hi, hnbv_le⟩
                  · clear hc hRecW
                    refine wp_join_state_pure (ts := []) (fun _ : Unit => ())
                      (fun _ : Unit => True) ?_ ?_
                    · intro _ _ _; c0_hfast_nobound
                      have hwle := fun {o sz} (h : o + sz ≤ 16416) => vin1_hdr_write_le h hMin hLe
                      refine wasmFull_vg_wr32 hWr32 hwlen_w (hwle (by decide))
                        hms_w fun _ _ h1 hm1 => ?_; c0_hfast_nobound
                      refine wasmFull_vg_wr16 hWr16 h1 (hwle (by decide))
                        hm1 fun _ _ h2 hm2 => ?_; c0_hfast_nobound
                      refine wasmFull_vg_wr16 hWr16 h2 (hwle (by decide))
                        hm2 fun _ _ h3 hm3 => ?_; c0_hfast_nobound
                      refine wasmFull_vg_wr32 hWr32 h3 (hwle (by decide))
                        hm3 fun _ _ h4 hm4 => ?_; c0_hfast_nobound
                      refine wasmFull_vg_wr32 hWr32 h4 (hwle (by decide))
                        hm4 fun _ _ h5 hm5 => ?_; c0_hfast_nobound
                      refine wasmFull_vg_wr32 hWr32 h5 (hwle (by decide))
                        hm5 fun _ _ h6 hm6 => ?_; c0_hfast_nobound
                      refine wasmFull_vg_wr32 hWr32 h6 (hwle (by decide))
                        hm6 fun _ _ h7 hm7 => ?_; c0_hfast_nobound
                      refine wasmFull_vg_wr32 hWr32 h7 (hwle (by decide))
                        hm7 fun _ _ h8 hm8 => ?_; c0_hfast_nobound
                      refine wasmFull_vg_wr32 hWr32 h8 (hwle (by decide)) hm8 fun _ _ h9 hm9 => ?_
                      clear hwlen_w hms_w h1 hm1 h2 hm2 h3 hm3 h4 hm4 h5 hm5 h6 hm6 h7 hm7 h8 hm8
                        hL2_box
                      have hv559_b := vin1_v559_bounds out_w
                        (Nat.le_trans (by rw [hv12_eq]; exact Nat.le_add_right 16416 _) how_lo)
                        (Nat.lt_of_le_of_lt (Nat.add_le_add_right how_hi 30)
                          (by omega : v19.toNat + 30 < 2 ^ 64))
                      let v559 : BitVec 64 := BitVec.ofNat 64 out_w + 15 &&& ~~~15
                      have hv559_lo : 16384 ≤ v559.toNat := hv559_b.1
                      have hv559_hi : v559.toNat ≤ out_w + 15 := hv559_b.2
                      c0_hfast_nogrp
                      · exact hk _ _ _ _ (by simp) (wasmFull_to_hdr h9 hm9)
                      · have hv559_rem := vin1_finish_rem_lt (by omega : v559.toNat + 4096 < 2 ^ 64)
                          hc
                        refine wp_join_state_pure (ts := [i64]) (fun n : Nat =>
                            (BitVec.ofNat 64 n, PUnit.unit)) (fun n =>
                            n ≤ (memBytes.toNat - v559.toNat) / 4 ∧ n ≤ 4194304) ?_ ?_
                        · rintro Jm n ⟨_, hn_le2⟩; c0_hfast_nobound
                          · exact hk _ _ _ _ (by simp) (wasmFull_to_hdr h9 hm9)
                          · exact hk _ _ _ _ (by simp) (wasmFull_to_hdr h9 hm9)
                          · rename_i h64; try dsimp only at hc h64
                            obtain ⟨hv667_ge, hSum_le⟩ :=
                              vin1_finish_v667_ok hn_le2 hv559_rem hLt32 h64 hc
                            refine hk _ _ _ _ (fun _ => ?_) (wasmFull_to_hdr h9 hm9)
                            try dsimp only; exact vin1_finish_ret_ok hv559_lo hv667_ge hSum_le hLt32
                        · intro Jm hJm
                          obtain ⟨hsub_div, hshr_eq⟩ := vin1_finish_sub_div memBytes v559 (by omega)
                          c0_hfast_nobound
                          · exact hJm 4194304 (vin1_finish_jm_hi hsub_div hc)
                          · dsimp only; rw [hshr_eq]; exact hJm _ (vin1_finish_jm_lo hsub_div hc)
                    · intro Jf hJf; c0_hfast_nobound
                      · exact hk _ _ _ _ (by simp) (wasmFull_to_hdr hwlen_w hms_w)
                      · exact hJf () trivial
                      · exact hJf () trivial

end

end LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp0
