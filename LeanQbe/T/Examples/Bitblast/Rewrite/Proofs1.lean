/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Rewrite.Program
public import LeanQbe.T.Examples.Bitblast.Rewrite.Spec
public import LeanQbe.T.Examples.Bitblast.PropSls.Spec
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.Bvp1
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Logic.C0Step

/-!
# `Bitblast.Rewrite.Proofs1`: WP Proofs for Leaf Arithmetic, Bitwise, & KnownBits Helpers

Proves `Func.wp` (`set_option framecalc.check true`, `<= std3`, `0` `sorry`) for the `14` leaf
helpers of `Rewrite.Program`: `rw_rd32`, `rw_wr32`, `rw_mask64`, `rw_mod_inv64`, `rw_is_pow2`,
`rw_ctz64`, `rw_rotl64`, `rw_rotr64`, `rw_ashr64`, `rw_rev64`, `rw_clz64`, `rw_cpop64`,
`rw_kb_add_k0`, and `rw_kb_add_k1`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Rewrite

open Std Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.PropSls
open LeanQbe.T.Examples.Bitblast.Rewrite.Program

public section

/-! ## 1. Leaf Function Contracts -/

/-- `rw_rd32(ptr, idx)` reads `u32At bs idx.toNat`. -/
@[expose] def rwRd32Spec : Spec [i64, i64] [i32] :=
  fun ⟨ptr, idx, ⟨⟩⟩ mem Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      (bytes ptr bs ⋆ R) mem ∧
      4 * idx.toNat + 4 ≤ bs.length ∧
      bs.length < 2 ^ 60 ∧
      Q (BitVec.ofNat 32 (u32At bs idx.toNat), ()) mem

/-- `rw_wr32(ptr, idx, v)` writes little-endian `v` at `4 * idx..4 * idx + 3`. -/
@[expose] def rwWr32Spec : Spec [i64, i64, i32] [] :=
  fun ⟨ptr, idx, v, ⟨⟩⟩ mem Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      (bytes ptr bs ⋆ R) mem ∧
      4 * idx.toNat + 4 ≤ bs.length ∧
      bs.length < 2 ^ 60 ∧
      ∀ (bs' : List UInt8) (mem' : Mem 64),
        bs'.length = bs.length →
        u32At bs' idx.toNat = v.toNat →
        (∀ j, j ≠ idx.toNat → u32At bs' j = u32At bs j) →
        (bytes ptr bs' ⋆ R) mem' →
        Q () mem'

@[expose] def rwMask64Spec : Spec [i32] [i64] :=
  fun ⟨w, ⟨⟩⟩ mem Q _ => Q (mask64 w.toNat, ()) mem

@[expose] def rwModInv64Spec : Spec [i64] [i64] :=
  fun ⟨a, ⟨⟩⟩ mem Q _ => Q (modInv64 a, ()) mem

@[expose] def rwIsPow2Spec : Spec [i64] [Ty.bool] :=
  fun ⟨x, ⟨⟩⟩ mem Q _ => Q (isPow2_64 x, ()) mem

@[expose] def rwCtz64Spec : Spec [i64] [i32] :=
  fun ⟨x, ⟨⟩⟩ mem Q _ => Q (BitVec.ofNat 32 (ctz64 x), ()) mem

@[expose] def rwRotl64Spec : Spec [i64, i32, i32] [i64] :=
  fun ⟨x, w, n, ⟨⟩⟩ mem Q _ => w.toNat ≤ 64 ∧ Q (evRotl64 x w.toNat n.toNat, ()) mem

@[expose] def rwRotr64Spec : Spec [i64, i32, i32] [i64] :=
  fun ⟨x, w, n, ⟨⟩⟩ mem Q _ => w.toNat ≤ 64 ∧ Q (evRotr64 x w.toNat n.toNat, ()) mem

@[expose] def rwAshr64Spec : Spec [i64, i32, i64] [i64] :=
  fun ⟨x, w, s, ⟨⟩⟩ mem Q _ => w.toNat ≤ 64 ∧ Q (evAshr64 x w.toNat s.toNat, ()) mem

@[expose] def rwRev64Spec : Spec [i64, i32] [i64] :=
  fun ⟨x, w, ⟨⟩⟩ mem Q _ => w.toNat ≤ 64 ∧ Q (evRev64 x w.toNat, ()) mem

@[expose] def rwClz64Spec : Spec [i64, i32] [i64] :=
  fun ⟨x, w, ⟨⟩⟩ mem Q _ => w.toNat ≤ 64 ∧ Q (evClz64 x w.toNat, ()) mem

@[expose] def rwCpop64Spec : Spec [i64, i32] [i64] :=
  fun ⟨x, w, ⟨⟩⟩ mem Q _ => w.toNat ≤ 64 ∧ Q (evCpop64 x w.toNat, ()) mem

@[expose] def rwKbAddK0Spec : Spec [i32, i64, i64, i64, i64] [i64] :=
  fun ⟨w, k0a, k1a, k0b, k1b, ⟨⟩⟩ mem Q _ =>
    Q (kbAddK0 w.toNat k0a k1a k0b k1b, ()) mem

@[expose] def rwKbAddK1Spec : Spec [i32, i64, i64, i64, i64] [i64] :=
  fun ⟨w, k0a, k1a, k0b, k1b, ⟨⟩⟩ mem Q _ =>
    Q (kbAddK1 w.toNat k0a k1a k0b k1b, ()) mem

end

/-! ## 2. Pure Bridge Helpers -/

private theorem nat_or_shl (x y k : Nat) (hx : x < 2 ^ k) :
    x ||| (y <<< k) = x + y * 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < k
  · have hge : ¬ (k ≤ i) := by omega
    simp only [hge, decide_false, Bool.false_and, Bool.or_false]
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hmul : y * 2 ^ k = y * 2 ^ (k - i) * 2 ^ i := by rw [hpow]; ac_rfl
    have hx1 : (x + y * 2 ^ k) / 2 ^ i = x / 2 ^ i + y * 2 ^ (k - i) := by
      rw [hmul]; exact Nat.add_mul_div_right x (y * 2 ^ (k - i)) (Nat.two_pow_pos i)
    have hk_sub : k - i = (k - i - 1) + 1 := by omega
    have hdiv2 : (x / 2 ^ i + y * 2 ^ (k - i)) % 2 = (x / 2 ^ i) % 2 := by
      rw [hk_sub, Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod,
      hx1, hdiv2]
  · have hge : k ≤ i := by omega
    have hx_div : x / 2 ^ i = 0 :=
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hge))
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
    have htot_div : (x + y * 2 ^ k) / 2 ^ i = y / 2 ^ (i - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right x y (Nat.two_pow_pos k), Nat.div_eq_of_lt hx, Nat.zero_add]
    simp only [hge, decide_true, Bool.true_and, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.and_comm 1, Nat.and_one_is_mod, hx_div, Nat.zero_mod, bne_self_eq_false, Bool.false_or,
      htot_div]

private theorem ofInt8_ofBytes_take1 (bs : List UInt8) (k : Nat) (hk : k < bs.length) :
    BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop k bs))) =
      BitVec.ofNat 8 (bs[k]'hk).toNat := by
  rw [List.drop_eq_getElem_cons hk]
  simp only [List.take_succ_cons, List.take_zero]
  apply BitVec.eq_of_toNat_eq
  simp [Int.ofBytes]

private theorem u32OfBytesLE_pack (b0 b1 b2 b3 : UInt8) :
    (BitVec.ofNat 8 b0.toNat).setWidth 32 |||
      ((BitVec.ofNat 8 b1.toNat).setWidth 32 <<< (8 : Nat)) |||
      ((BitVec.ofNat 8 b2.toNat).setWidth 32 <<< (16 : Nat)) |||
      ((BitVec.ofNat 8 b3.toNat).setWidth 32 <<< (24 : Nat)) =
      BitVec.ofNat 32 (u32OfBytesLE b0 b1 b2 b3) := by
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt
  have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
  have hsh8 : ((BitVec.ofNat 8 b1.toNat).setWidth 32 <<< (8 : Nat)).toNat = b1.toNat <<< 8 := by
    rw [BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : b1.toNat * 2 ^ 8 < 2 ^ 32)]
  have hsh16 : ((BitVec.ofNat 8 b2.toNat).setWidth 32 <<< (16 : Nat)).toNat = b2.toNat <<< 16 := by
    rw [BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : b2.toNat * 2 ^ 16 < 2 ^ 32)]
  have hsh24 : ((BitVec.ofNat 8 b3.toNat).setWidth 32 <<< (24 : Nat)).toNat = b3.toNat <<< 24 := by
    rw [BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : b3.toNat * 2 ^ 24 < 2 ^ 32)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_or, hsh8, hsh16, hsh24]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 8),
    Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 32)]
  rw [nat_or_shl b0.toNat b1.toNat 8 (by omega),
    nat_or_shl _ b2.toNat 16 (by omega),
    nat_or_shl _ b3.toNat 24 (by omega)]
  unfold u32OfBytesLE
  have hlt32 : b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) < 2 ^ 32 := by
    omega
  rw [Nat.mod_eq_of_lt hlt32]; omega

private theorem toBytes_bv8_u32 (v : BitVec 32) (s : Nat) :
    Int.toBytes 1 (BitVec.setWidth 8 ((v >>> s) &&& 255#32)).toInt =
      [UInt8.ofNat ((v.toNat >>> s) % 256)] := by
  simp only [Int.toBytes]; congr 1
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
  have hlo : (BitVec.setWidth 8 ((v >>> s) &&& 255#32)).toNat = (v.toNat >>> s) % 256 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight]
    have h255 : (255#32).toNat = 255 := rfl
    rw [h255, Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _)]
  have hmod : (BitVec.setWidth 8 ((v >>> s) &&& 255#32)).toInt % 256 =
      (((v.toNat >>> s) % 256 : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, hlo]; split <;> omega
  change ((BitVec.setWidth 8 ((v >>> s) &&& 255#32)).toInt % 256).toNat % 256 =
    (v.toNat >>> s) % 256 % 256
  rw [hmod]; omega

private theorem u32OfBytesLE_split32 (v : BitVec 32) :
    u32OfBytesLE
      (UInt8.ofNat (v.toNat % 256))
      (UInt8.ofNat ((v.toNat >>> 8) % 256))
      (UInt8.ofNat ((v.toNat >>> 16) % 256))
      (UInt8.ofNat ((v.toNat >>> 24) % 256)) = v.toNat := by
  unfold u32OfBytesLE
  have hv := v.isLt
  simp only [UInt8.toNat_ofNat', Nat.mod_mod, Nat.shiftRight_eq_div_pow]
  omega

private theorem list_take_cons_drop (xs : List UInt8) (k : Nat) (b : UInt8) (hk : k < xs.length) :
    List.take k xs ++ [b] ++ List.drop (k + 1) xs = xs.set k b := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro j hj1 hj2
    by_cases hjk : j = k
    · subst hjk
      rw [List.getElem_append_left (by simp [List.length_take]; omega),
        List.getElem_append_right (by simp [List.length_take]; omega)]
      simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk), List.getElem_set_self]
    · by_cases hlt : j < k
      · rw [List.getElem_append_left (by simp [List.length_take]; omega),
          List.getElem_append_left (by simp [List.length_take]; omega),
          List.getElem_take, List.getElem_set_ne (by omega)]
      · rw [List.getElem_append_right (by simp [List.length_take]; omega),
          List.getElem_drop, List.getElem_set_ne (by omega)]
        simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]
        congr 1; omega

private theorem ctz64Aux_add : ∀ f (y : BitVec 64) k, ctz64Aux f y k = k + ctz64Aux f y 0
  | 0, _, _ => by simp [ctz64Aux]
  | f + 1, y, k => by
    unfold ctz64Aux; split
    · omega
    · rw [ctz64Aux_add f (y >>> 1) (k + 1), ctz64Aux_add f (y >>> 1) 1]; omega

private theorem ctz64_loop_inv (x0 : BitVec 64) :
    ∀ (x : BitVec 64) (c : Nat),
      x ≠ 0#64 → c < 64 → x.toNat < 2 ^ (64 - c) →
      c + ctz64Aux (64 - c) x 0 = ctz64 x0 →
      (x &&& 1#64 = 0#64 →
        (x >>> (1 : Nat)) ≠ 0#64 ∧ c + 1 < 64 ∧ (x >>> (1 : Nat)).toNat < 2 ^ (64 - (c + 1)) ∧
        (c + 1) + ctz64Aux (64 - (c + 1)) (x >>> (1 : Nat)) 0 = ctz64 x0) ∧
      (x &&& 1#64 ≠ 0#64 → c = ctz64 x0) := by
  intro x c hx hc hlt heq
  constructor
  · intro heven
    have hx_lsb : x.toNat % 2 = 0 := by
      have := congrArg BitVec.toNat heven
      simpa [BitVec.toNat_and, Nat.and_one_is_mod] using this
    have hx_pos : 0 < x.toNat := by
      apply Nat.pos_of_ne_zero; intro hz; exact hx (BitVec.eq_of_toNat_eq hz)
    have hshr_toNat : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have hshr_ne0 : x >>> (1 : Nat) ≠ 0#64 := by
      intro hz; have := congrArg BitVec.toNat hz; rw [hshr_toNat] at this; simp at this; omega
    have hc1 : c + 1 < 64 := by
      by_cases h63 : c = 63
      · subst h63; simp at hlt; omega
      · omega
    have hshr_lt : (x >>> (1 : Nat)).toNat < 2 ^ (64 - (c + 1)) := by
      rw [hshr_toNat]
      have hpow : 2 ^ (64 - c) = 2 ^ (64 - (c + 1)) * 2 := by
        have : 64 - c = (64 - (c + 1)) + 1 := by omega
        rw [this, Nat.pow_succ]
      omega
    refine ⟨hshr_ne0, hc1, hshr_lt, ?_⟩
    have hstep : ctz64Aux (64 - c) x 0 = 1 + ctz64Aux (64 - (c + 1)) (x >>> (1 : Nat)) 0 := by
      have hsub : 64 - c = (64 - (c + 1)) + 1 := by omega
      rw [hsub]; conv => lhs; unfold ctz64Aux
      simp only [heven, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ctz64Aux_add (64 - (c + 1)) (x >>> (1 : Nat)) 1
    rw [hstep] at heq; omega
  · intro hodd
    have hsub : 64 - c = (63 - c) + 1 := by omega
    rw [hsub] at heq; unfold ctz64Aux at heq
    have hne : ((x &&& 1#64) != 0#64) = true := bne_iff_ne.mpr hodd
    simp only [hne, ↓reduceIte, Nat.add_zero] at heq
    exact heq

private theorem evCpop64Aux_add (v : BitVec 64) :
    ∀ k c d, evCpop64Aux v k (c + d) = evCpop64Aux v k c + d
  | 0, _, _ => rfl
  | k + 1, c, d => by
    unfold evCpop64Aux
    have : c + d + (if (v >>> k &&& 1#64) != 0#64 then 1 else 0) =
        (c + (if (v >>> k &&& 1#64) != 0#64 then 1 else 0)) + d := by omega
    rw [this]; exact evCpop64Aux_add v k _ d

/-! ## 3. WP Proofs for All `14` Leaf Functions -/

public theorem rw_rd32_wp (Γ : Env) :
    ∀ xs m Q X, rwRd32Spec xs m Q X → Func.wp Γ rw_rd32_body xs m Q X := by
  rintro ⟨ptr, idx, ⟨⟩⟩ mem Q X ⟨bs, R, hm, hbnd, hlen, hQ⟩
  unfold Func.wp rw_rd32_body
  have hsh : (idx <<< (2 : Nat)).toNat = 4 * idx.toNat := by
    rw [BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i ld0 ld1 ld2 ld3
      have hk0 : (idx <<< (2 : Nat)).toNat < bs.length := by omega
      have hk1 : (idx <<< (2 : Nat)).toNat + 1 < bs.length := by omega
      have hk2 : (idx <<< (2 : Nat)).toNat + 2 < bs.length := by omega
      have hk3 : (idx <<< (2 : Nat)).toNat + 3 < bs.length := by omega
      have hb0 : ld0 = BitVec.ofNat 8 (bs[(idx <<< (2 : Nat)).toNat]'hk0).toNat :=
        ofInt8_ofBytes_take1 bs _ hk0
      have hb1 : ld1 = BitVec.ofNat 8 (bs[(idx <<< (2 : Nat)).toNat + 1]'hk1).toNat :=
        ofInt8_ofBytes_take1 bs _ hk1
      have hb2 : ld2 = BitVec.ofNat 8 (bs[(idx <<< (2 : Nat)).toNat + 2]'hk2).toNat :=
        ofInt8_ofBytes_take1 bs _ hk2
      have hb3 : ld3 = BitVec.ofNat 8 (bs[(idx <<< (2 : Nat)).toNat + 3]'hk3).toNat :=
        ofInt8_ofBytes_take1 bs _ hk3
      rw [hb0, hb1, hb2, hb3]
      have hpack := u32OfBytesLE_pack (bs[(idx <<< (2 : Nat)).toNat]'hk0)
        (bs[(idx <<< (2 : Nat)).toNat + 1]'hk1) (bs[(idx <<< (2 : Nat)).toNat + 2]'hk2)
        (bs[(idx <<< (2 : Nat)).toNat + 3]'hk3)
      have hgetD : u32At bs idx.toNat =
          u32OfBytesLE (bs[(idx <<< (2 : Nat)).toNat]'hk0)
            (bs[(idx <<< (2 : Nat)).toNat + 1]'hk1)
            (bs[(idx <<< (2 : Nat)).toNat + 2]'hk2)
            (bs[(idx <<< (2 : Nat)).toNat + 3]'hk3) := by
        unfold u32At
        simp [List.getD_eq_getElem?_getD, hsh,
          show 4 * idx.toNat < bs.length by omega,
          show 4 * idx.toNat + 1 < bs.length by omega,
          show 4 * idx.toNat + 2 < bs.length by omega,
          show 4 * idx.toNat + 3 < bs.length by omega]
      rw [hgetD] at hQ
      change Q ((BitVec.ofNat 8 _).setWidth 32 |||
        ((BitVec.ofNat 8 _).setWidth 32 <<< (8 : Nat)) |||
        ((BitVec.ofNat 8 _).setWidth 32 <<< (16 : Nat)) |||
        ((BitVec.ofNat 8 _).setWidth 32 <<< (24 : Nat)), ()) mem
      rw [hpack]; exact hQ

public theorem rw_wr32_wp (Γ : Env) :
    ∀ xs m Q X, rwWr32Spec xs m Q X → Func.wp Γ rw_wr32_body xs m Q X := by
  rintro ⟨ptr, idx, v, ⟨⟩⟩ mem Q X ⟨bs, R, hm, hbnd, hlen, hQ⟩
  unfold Func.wp rw_wr32_body
  have hsh : (idx <<< (2 : Nat)).toNat = 4 * idx.toNat := by
    rw [BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 pk1 pk1h _ _ m2 pk2 pk2h _ _ m3 pk3 pk3h _ _ m4 pk4 pk4h _ hm4
      let b0 := UInt8.ofNat (v.toNat % 256)
      let b1 := UInt8.ofNat ((v.toNat >>> 8) % 256)
      let b2 := UInt8.ofNat ((v.toNat >>> 16) % 256)
      let b3 := UInt8.ofNat ((v.toNat >>> 24) % 256)
      have ht0 : Int.toBytes 1 (BitVec.setWidth 8 (v &&& 255#32)).toInt = [b0] := by
        simpa [b0, BitVec.ushiftRight_zero] using toBytes_bv8_u32 v 0
      have ht1 : Int.toBytes 1 (BitVec.setWidth 8 ((v >>> (8 : Nat)) &&& 255#32)).toInt = [b1] :=
        toBytes_bv8_u32 v 8
      have ht2 : Int.toBytes 1 (BitVec.setWidth 8 ((v >>> (16 : Nat)) &&& 255#32)).toInt = [b2] :=
        toBytes_bv8_u32 v 16
      have ht3 : Int.toBytes 1 (BitVec.setWidth 8 ((v >>> (24 : Nat)) &&& 255#32)).toInt = [b3] :=
        toBytes_bv8_u32 v 24
      let bs1 := bs.set (4 * idx.toNat) b0
      let bs2 := bs1.set (4 * idx.toNat + 1) b1
      let bs3 := bs2.set (4 * idx.toNat + 2) b2
      let bs4 := bs3.set (4 * idx.toNat + 3) b3
      have hlen4 : bs4.length = bs.length := by simp [bs4, bs3, bs2, bs1]
      have hget4 : ∀ k, bs4.getD k 0 =
          if k = 4 * idx.toNat + 3 then b3
          else if k = 4 * idx.toNat + 2 then b2
          else if k = 4 * idx.toNat + 1 then b1
          else if k = 4 * idx.toNat then b0
          else bs.getD k 0 := by
        intro k
        simp only [bs4, bs3, bs2, bs1, List.getD_eq_getElem?_getD]
        by_cases h3 : k = 4 * idx.toNat + 3
        · subst h3
          rw [List.getElem?_set_self (by simp; omega)]; simp
        · rw [List.getElem?_set_ne (by omega)]
          by_cases h2 : k = 4 * idx.toNat + 2
          · subst h2
            rw [List.getElem?_set_self (by simp; omega)]; simp
          · rw [List.getElem?_set_ne (by omega)]
            by_cases h1 : k = 4 * idx.toNat + 1
            · subst h1
              rw [List.getElem?_set_self (by simp; omega)]; simp
            · rw [List.getElem?_set_ne (by omega)]
              by_cases h0 : k = 4 * idx.toNat
              · subst h0
                rw [List.getElem?_set_self (by omega)]; simp
              · rw [List.getElem?_set_ne (by omega)]; simp [h3, h2, h1, h0]
      have hpk1 : pk1 = bs1 := by
        rw [pk1h, hsh, ht0]; exact list_take_cons_drop bs (4 * idx.toNat) b0 (by omega)
      have hpk2 : pk2 = bs2 := by
        rw [pk2h, hpk1, hsh, ht1]
        exact list_take_cons_drop bs1 (4 * idx.toNat + 1) b1 (by simp [bs1]; omega)
      have hpk3 : pk3 = bs3 := by
        rw [pk3h, hpk2, hsh, ht2]
        exact list_take_cons_drop bs2 (4 * idx.toNat + 2) b2 (by simp [bs2, bs1]; omega)
      have hpk4 : pk4 = bs4 := by
        rw [pk4h, hpk3, hsh, ht3]
        exact list_take_cons_drop bs3 (4 * idx.toNat + 3) b3 (by simp [bs3, bs2, bs1]; omega)
      have hm4' : (bytes ptr bs4 ⋆ R) m4 := by rwa [← hpk4]
      refine hQ bs4 m4 hlen4 ?_ ?_ hm4'
      · unfold u32At
        simp only [hget4, show 4 * idx.toNat ≠ 4 * idx.toNat + 3 by omega,
          show 4 * idx.toNat ≠ 4 * idx.toNat + 2 by omega,
          show 4 * idx.toNat ≠ 4 * idx.toNat + 1 by omega,
          show 4 * idx.toNat + 1 ≠ 4 * idx.toNat + 3 by omega,
          show 4 * idx.toNat + 1 ≠ 4 * idx.toNat + 2 by omega,
          show 4 * idx.toNat + 2 ≠ 4 * idx.toNat + 3 by omega, ↓reduceIte]
        exact u32OfBytesLE_split32 v
      · intro j hj; unfold u32At
        have hgd : ∀ d, d < 4 → bs4.getD (4 * j + d) 0 = bs.getD (4 * j + d) 0 := by
          intro d hd
          rw [hget4]
          simp only [show 4 * j + d ≠ 4 * idx.toNat + 3 by omega,
            show 4 * j + d ≠ 4 * idx.toNat + 2 by omega,
            show 4 * j + d ≠ 4 * idx.toNat + 1 by omega,
            show 4 * j + d ≠ 4 * idx.toNat by omega, ↓reduceIte]
        have h0 := hgd 0 (by omega); simp only [Nat.add_zero] at h0
        rw [h0, hgd 1 (by omega), hgd 2 (by omega), hgd 3 (by omega)]

public theorem rw_mask64_wp (Γ : Env) :
    ∀ xs m Q X, rwMask64Spec xs m Q X → Func.wp Γ rw_mask64_body xs m Q X := by
  rintro ⟨w, ⟨⟩⟩ mem Q X hQ
  dsimp only [rwMask64Spec] at hQ
  unfold Func.wp rw_mask64_body
  sym =>
    fsteps
    · tactic =>
        have hw0 : w.toNat = 0 := by bv_omega
        simpa [mask64, hw0] using hQ
    · tactic =>
        have hw64 : 64 ≤ w.toNat := by bv_omega
        have hne : w.toNat ≠ 0 := by omega
        simpa [mask64, hne, hw64] using hQ
    · tactic =>
        have hne : w.toNat ≠ 0 := by bv_omega
        have hlt : ¬ (64 ≤ w.toNat) := by bv_omega
        have hmod : w.toNat % 64 = w.toNat := Nat.mod_eq_of_lt (by omega)
        simpa [mask64, hne, hlt, hmod] using hQ

public theorem rw_mod_inv64_wp (Γ : Env) :
    ∀ xs m Q X, rwModInv64Spec xs m Q X → Func.wp Γ rw_mod_inv64_body xs m Q X := by
  rintro ⟨a, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp rw_mod_inv64_body
  sym =>
    fsteps
    tactic => exact hQ

public theorem rw_is_pow2_wp (Γ : Env) :
    ∀ xs m Q X, rwIsPow2Spec xs m Q X → Func.wp Γ rw_is_pow2_body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ mem Q X hQ
  dsimp only [rwIsPow2Spec] at hQ
  unfold Func.wp rw_is_pow2_body
  sym =>
    fsteps
    · tactic =>
        have h : isPow2_64 x = true := by
          unfold isPow2_64
          have hne : (x != 0#64) = true := by simp [bne_iff_ne]; bv_omega
          have hand : ((x &&& (x - 1#64)) == 0#64) = true := by simp [beq_iff_eq]; bv_omega
          simp [hne, hand]
        rw [h] at hQ; exact hQ
    · tactic =>
        have h : isPow2_64 x = false := by
          unfold isPow2_64; simp; bv_omega
        rw [h] at hQ; exact hQ
    · tactic =>
        have h : isPow2_64 x = false := by
          unfold isPow2_64; simp; bv_omega
        rw [h] at hQ; exact hQ

public theorem rw_ctz64_wp (Γ : Env) :
    ∀ xs m Q X, rwCtz64Spec xs m Q X → Func.wp Γ rw_ctz64_body xs m Q X := by
  rintro ⟨x0, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp rw_ctz64_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hx0 : x0 = 0#64 := by assumption
        subst hx0; exact hQ
    · ftactic =>
        have hx0 : x0 ≠ 0#64 := by assumption
        refine wp_loop_inv (ts := [i64, i32])
          (fun (x, c, ()) ml => mem = ml ∧ x ≠ 0#64 ∧ c.toNat < 64 ∧
            x.toNat < 2 ^ (64 - c.toNat) ∧
            c.toNat + ctz64Aux (64 - c.toNat) x 0 = ctz64 x0)
          (fun (_, c, ()) _ => 64 - c.toNat)
          (fun J hJ => ?_) (fun J (x, c, ()) ml hi ih => ?_)
        · sym =>
            fsteps
            tactic =>
              refine ⟨rfl, hx0, by decide, x0.isLt, ?_⟩
              unfold ctz64; simp [hx0]
        · rcases hi with ⟨rfl, hxne, hclt, hxlt, hinv⟩
          have hstep := ctz64_loop_inv x0 x c.toNat hxne hclt hxlt hinv
          sym =>
            fsteps
            · tactic =>
                have hc1 : (c + 1).toNat = c.toNat + 1 := by bv_omega
                rw [hc1]; omega
            · tactic =>
                rename_i hc
                have heven : x &&& 1#64 = 0#64 := hc
                have hc1 : (c + 1).toNat = c.toNat + 1 := by bv_omega
                obtain ⟨h1, h2, h3, h4⟩ := hstep.1 heven
                exact ⟨rfl, h1, by rw [hc1]; exact h2, by rw [hc1]; exact h3,
                  by rw [hc1]; exact h4⟩
            · tactic =>
                rename_i hc
                have hodd : x &&& 1#64 ≠ 0#64 := hc
                have hceq := hstep.2 hodd
                have hbv : c = BitVec.ofNat 32 (ctz64 x0) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_ofNat, ← hceq, Nat.mod_eq_of_lt (by omega)]
                rwa [hbv]

public theorem rw_rotl64_wp (Γ : Env) (hMask : Γ.Has "rw_mask64" rwMask64Spec) :
    ∀ xs m Q X, rwRotl64Spec xs m Q X → Func.wp Γ rw_rotl64_body xs m Q X := by
  rintro ⟨x, w, n, ⟨⟩⟩ mem Q X ⟨hw64, hQ⟩
  unfold Func.wp rw_rotl64_body
  sym =>
    fsteps
    · tactic =>
        have hw0 : w.toNat = 0 := by bv_omega
        simpa [evRotl64, hw0] using hQ
    · tactic =>
        have hwne : w.toNat ≠ 0 := by bv_omega
        refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
        dsimp only [rwMask64Spec]
        sym =>
          fsteps
          · tactic =>
              have hmod : (n % w).toNat = n.toNat % w.toNat := BitVec.toNat_umod
              have hr0 : n.toNat % w.toNat = 0 := by
                have h : n % w = 0#32 := by assumption
                have := congrArg BitVec.toNat h; rw [hmod] at this; exact this
              simpa [evRotl64, hwne, hr0] using hQ
          · tactic =>
              have hmod : (n % w).toNat = n.toNat % w.toNat := BitVec.toNat_umod
              have hrne : n.toNat % w.toNat ≠ 0 := by
                intro hz; apply ‹n % w ≠ 0#32›
                apply BitVec.eq_of_toNat_eq; rw [hmod]; exact hz
              have hlt : n.toNat % w.toNat < w.toNat := Nat.mod_lt _ (by omega)
              have hmod64a : (BitVec.setWidth 64 (n % w)).toNat % 64 = n.toNat % w.toNat := by
                rw [BitVec.toNat_setWidth, hmod, Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega)]
              have hmod64b : (BitVec.setWidth 64 (w - n % w)).toNat % 64 =
                  w.toNat - n.toNat % w.toNat := by
                have hsub : (w - n % w).toNat = w.toNat - n.toNat % w.toNat := by
                  rw [BitVec.toNat_sub, hmod]; omega
                rw [BitVec.toNat_setWidth, hsub, Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega)]
              rw [hmod64a, hmod64b]
              simpa [evRotl64, hwne, hrne] using hQ

public theorem rw_rotr64_wp (Γ : Env) (hMask : Γ.Has "rw_mask64" rwMask64Spec) :
    ∀ xs m Q X, rwRotr64Spec xs m Q X → Func.wp Γ rw_rotr64_body xs m Q X := by
  rintro ⟨x, w, n, ⟨⟩⟩ mem Q X ⟨hw64, hQ⟩
  unfold Func.wp rw_rotr64_body
  sym =>
    fsteps
    · tactic =>
        have hw0 : w.toNat = 0 := by bv_omega
        simpa [evRotr64, hw0] using hQ
    · tactic =>
        have hwne : w.toNat ≠ 0 := by bv_omega
        refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
        dsimp only [rwMask64Spec]
        sym =>
          fsteps
          · tactic =>
              have hmod : (n % w).toNat = n.toNat % w.toNat := BitVec.toNat_umod
              have hr0 : n.toNat % w.toNat = 0 := by
                have h : n % w = 0#32 := by assumption
                have := congrArg BitVec.toNat h; rw [hmod] at this; exact this
              simpa [evRotr64, hwne, hr0] using hQ
          · tactic =>
              have hmod : (n % w).toNat = n.toNat % w.toNat := BitVec.toNat_umod
              have hrne : n.toNat % w.toNat ≠ 0 := by
                intro hz; apply ‹n % w ≠ 0#32›
                apply BitVec.eq_of_toNat_eq; rw [hmod]; exact hz
              have hlt : n.toNat % w.toNat < w.toNat := Nat.mod_lt _ (by omega)
              have hmod64a : (BitVec.setWidth 64 (n % w)).toNat % 64 = n.toNat % w.toNat := by
                rw [BitVec.toNat_setWidth, hmod, Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega)]
              have hmod64b : (BitVec.setWidth 64 (w - n % w)).toNat % 64 =
                  w.toNat - n.toNat % w.toNat := by
                have hsub : (w - n % w).toNat = w.toNat - n.toNat % w.toNat := by
                  rw [BitVec.toNat_sub, hmod]; omega
                rw [BitVec.toNat_setWidth, hsub, Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega)]
              rw [hmod64a, hmod64b]
              simpa [evRotr64, hwne, hrne] using hQ

public theorem rw_ashr64_wp (Γ : Env) (hMask : Γ.Has "rw_mask64" rwMask64Spec) :
    ∀ xs m Q X, rwAshr64Spec xs m Q X → Func.wp Γ rw_ashr64_body xs m Q X := by
  rintro ⟨x, w, s, ⟨⟩⟩ mem Q X ⟨hw64, hQ⟩
  unfold Func.wp rw_ashr64_body
  sym =>
    fsteps
    · tactic =>
        have hw0 : w.toNat = 0 := by bv_omega
        simpa [evAshr64, hw0] using hQ
    · tactic =>
        have hwne : w.toNat ≠ 0 := by bv_omega
        refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
        dsimp only [rwMask64Spec]
        have hwm1 : (2 ^ 32 - BitVec.toNat (1 : BitVec 32) + w.toNat) % 2 ^ 32 % 2 ^ 64 % 64 =
            w.toNat - 1 := by
          have : (1 : BitVec 32).toNat = 1 := rfl; omega
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hge : w.toNat ≤ s.toNat := by bv_omega
              sym =>
                fsteps
                · tactic =>
                    rename_i hc
                    rw [hwm1] at hc
                    have hc' : (x &&& mask64 w.toNat) >>> (w.toNat - 1) &&& 1#64 ≠ 0#64 := hc
                    simpa [evAshr64, hwne, hge, hc'] using hQ
                · tactic =>
                    rename_i hc
                    rw [hwm1] at hc
                    have hc' : (x &&& mask64 w.toNat) >>> (w.toNat - 1) &&& 1#64 = 0#64 := hc
                    simpa [evAshr64, hwne, hge, hc'] using hQ
          · ftactic =>
              have hlt : ¬ (w.toNat ≤ s.toNat) := by bv_omega
              have hs64 : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt (by omega)
              refine wp_join_state (ts := [i64]) (fun res' : BitVec 64 => (res', ()))
                (fun res' mJ => mJ = mem ∧ res' = evAshr64 x w.toNat s.toNat) ?_ ?_
              · intro _J res' mJ ⟨hmem, hres⟩
                subst hmem; subst hres
                sym => fsteps
              · intro J hJ
                sym =>
                  fsteps
                  · tactic =>
                      rename_i hc1 hc2
                      rw [hwm1] at hc2
                      have hc2' : (x &&& mask64 w.toNat) >>> (w.toNat - 1) &&& 1#64 ≠ 0#64 := hc2
                      have hspos : 0 < s.toNat := by bv_omega
                      have hsub64 : (BitVec.setWidth 64 w - s).toNat % 64 =
                          w.toNat - s.toNat := by bv_omega
                      rw [hs64, hsub64]
                      refine ⟨rfl, ?_⟩
                      simp [evAshr64, hwne, hlt, hspos, hc2']
                  · tactic =>
                      have hsz : s.toNat = 0 := by bv_omega
                      rw [hs64]
                      refine ⟨rfl, ?_⟩
                      simp [evAshr64, hwne, hsz]
                  · tactic =>
                      have hc1' : (x &&& mask64 w.toNat) >>> (w.toNat - 1) &&& 1#64 = 0#64 := by
                        rw [← hwm1]; assumption
                      rw [hs64]
                      refine ⟨rfl, ?_⟩
                      simp [evAshr64, hwne, hlt, hc1']

public theorem rw_rev64_wp (Γ : Env) (hMask : Γ.Has "rw_mask64" rwMask64Spec) :
    ∀ xs m Q X, rwRev64Spec xs m Q X → Func.wp Γ rw_rev64_body xs m Q X := by
  rintro ⟨x, w, ⟨⟩⟩ mem Q X ⟨hw64, hQ⟩
  unfold Func.wp rw_rev64_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
      dsimp only [rwMask64Spec]
      let v := x &&& mask64 w.toNat
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_loop_inv (ts := [i64, i32])
            (fun (r, i, ()) ml =>
              ml = mem ∧ i.toNat ≤ w.toNat ∧
              evRev64Aux v w.toNat (w.toNat - i.toNat) r = evRev64 x w.toNat)
            (fun (_, i, ()) _ => w.toNat - i.toNat)
            (fun J hJ => ?_) (fun J (r, i, ()) ml hi ih => ?_)
          · sym =>
              fsteps
              tactic => exact ⟨rfl, Nat.zero_le _, by simp [evRev64, v]⟩
          · rcases hi with ⟨rfl, hle, heq⟩
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hilt : i.toNat < w.toNat := by bv_omega
                  have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                  refine wp_join_state (ts := [i64]) (fun r' : BitVec 64 => (r', ()))
                    (fun r' mJ => mJ = ml ∧
                      evRev64Aux v w.toNat (w.toNat - (i.toNat + 1)) r' = evRev64 x w.toNat) ?_ ?_
                  · intro _J r' mJ ⟨rfl, hreq⟩
                    sym =>
                      fsteps
                      · tactic => rw [hi1]; omega
                      · tactic => exact ⟨rfl, by rw [hi1]; omega, by rw [hi1]; exact hreq⟩
                  · intro J hJ
                    have hi64 : i.toNat % 2 ^ 64 % 64 = i.toNat := by omega
                    sym =>
                      fsteps
                      · tactic =>
                          rename_i hc
                          rw [hi64] at hc
                          have hc' : (x &&& mask64 w.toNat) >>> i.toNat &&& 1#64 ≠ 0#64 := hc
                          have hrem : w.toNat - i.toNat = (w.toNat - (i.toNat + 1)) + 1 := by omega
                          have hsub1 : w.toNat - ((w.toNat - (i.toNat + 1)) + 1) = i.toNat := by
                            omega
                          have h1sub : (BitVec.setWidth 64 (w - 1 - i)).toNat % 64 =
                              w.toNat - 1 - i.toNat := by bv_omega
                          rw [h1sub]
                          refine ⟨rfl, ?_⟩
                          rw [hrem] at heq
                          conv at heq => lhs; unfold evRev64Aux
                          dsimp only at heq
                          rw [hsub1] at heq
                          simpa [v, hc'] using heq
                      · tactic =>
                          rename_i hc
                          rw [hi64] at hc
                          have hc' : (x &&& mask64 w.toNat) >>> i.toNat &&& 1#64 = 0#64 := hc
                          have hrem : w.toNat - i.toNat = (w.toNat - (i.toNat + 1)) + 1 := by omega
                          have hsub1 : w.toNat - ((w.toNat - (i.toNat + 1)) + 1) = i.toNat := by
                            omega
                          refine ⟨rfl, ?_⟩
                          rw [hrem] at heq
                          conv at heq => lhs; unfold evRev64Aux
                          dsimp only at heq
                          rw [hsub1] at heq
                          simpa [v, hc'] using heq
              · ftactic =>
                  have hdone : i.toNat = w.toNat := by bv_omega
                  rw [hdone, Nat.sub_self] at heq
                  simp only [evRev64Aux] at heq
                  rwa [heq]

public theorem rw_clz64_wp (Γ : Env) (hMask : Γ.Has "rw_mask64" rwMask64Spec) :
    ∀ xs m Q X, rwClz64Spec xs m Q X → Func.wp Γ rw_clz64_body xs m Q X := by
  rintro ⟨x, w, ⟨⟩⟩ mem Q X ⟨hw64, hQ⟩
  unfold Func.wp rw_clz64_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hw0 : w.toNat = 0 := by bv_omega
        simpa [evClz64, hw0] using hQ
    · ftactic =>
        have hwne : w.toNat ≠ 0 := by bv_omega
        refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
        dsimp only [rwMask64Spec]
        let v := x &&& mask64 w.toNat
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_loop_inv (ts := [i64, i32])
              (fun (c, bit, ()) ml =>
                ml = mem ∧ bit.toNat ≤ w.toNat ∧ c.toNat + bit.toNat = w.toNat ∧
                evClz64Aux v bit.toNat c.toNat = evClz64Aux v w.toNat 0)
              (fun (_, bit, ()) _ => bit.toNat)
              (fun J hJ => ?_) (fun J (c, bit, ()) ml hi ih => ?_)
            · sym =>
                fsteps
                tactic => exact ⟨rfl, Nat.le_refl _, by simp, rfl⟩
            · rcases hi with ⟨rfl, hle, hsum, heq⟩
              sym =>
                fsteps
                · tactic =>
                    rename_i hc
                    have hpos : 0 < bit.toNat := by bv_omega
                    have hbm64 : (2 ^ 32 - BitVec.toNat (1 : BitVec 32) + bit.toNat) % 2 ^ 32 %
                        2 ^ 64 % 64 = bit.toNat - 1 := by
                      have : (1 : BitVec 32).toNat = 1 := rfl; omega
                    rw [hbm64] at hc
                    have hc' : (x &&& mask64 w.toNat) >>> (bit.toNat - 1) &&& 1#64 ≠ 0#64 := hc
                    have hbit : bit.toNat = (bit.toNat - 1) + 1 := by omega
                    have heq1 : evClz64Aux v ((bit.toNat - 1) + 1) c.toNat =
                        evClz64Aux v w.toNat 0 := by rwa [← hbit]
                    conv at heq1 => lhs; unfold evClz64Aux
                    simp only [v, bne_iff_ne, ne_eq, hc', not_false_eq_true, ↓reduceIte] at heq1
                    have hc_eq : BitVec.ofNat 64 (evClz64Aux v w.toNat 0) = c := by
                      rw [← heq1]; exact BitVec.eq_of_toNat_eq (by simp)
                    simpa [evClz64, hwne, v, hc_eq] using hQ
                · tactic => bv_omega
                · tactic =>
                    rename_i hc
                    have hpos : 0 < bit.toNat := by bv_omega
                    have hbm1 : (bit - 1).toNat = bit.toNat - 1 := by bv_omega
                    have hbm64 : (2 ^ 32 - BitVec.toNat (1 : BitVec 32) + bit.toNat) % 2 ^ 32 %
                        2 ^ 64 % 64 = bit.toNat - 1 := by
                      have : (1 : BitVec 32).toNat = 1 := rfl; omega
                    rw [hbm64] at hc
                    have hc' : (x &&& mask64 w.toNat) >>> (bit.toNat - 1) &&& 1#64 = 0#64 := hc
                    have hc1 : (c + 1).toNat = c.toNat + 1 := by bv_omega
                    have hbit : bit.toNat = (bit.toNat - 1) + 1 := by omega
                    have heq1 : evClz64Aux v ((bit.toNat - 1) + 1) c.toNat =
                        evClz64Aux v w.toNat 0 := by rwa [← hbit]
                    conv at heq1 => lhs; unfold evClz64Aux
                    simp only [v, bne_iff_ne, ne_eq, hc', not_true_eq_false, ↓reduceIte] at heq1
                    refine ⟨rfl, by rw [hbm1]; omega, by rw [hbm1, hc1]; omega, ?_⟩
                    rw [hbm1, hc1]; exact heq1
                · tactic =>
                    have hb0 : bit.toNat = 0 := by bv_omega
                    have heq1 : evClz64Aux v 0 c.toNat = evClz64Aux v w.toNat 0 := by
                      simpa [hb0] using heq
                    conv at heq1 => lhs; unfold evClz64Aux
                    have hc_eq : BitVec.ofNat 64 (evClz64Aux v w.toNat 0) = c := by
                      rw [← heq1]; exact BitVec.eq_of_toNat_eq (by simp)
                    simpa [evClz64, hwne, v, hc_eq] using hQ

public theorem rw_cpop64_wp (Γ : Env) (hMask : Γ.Has "rw_mask64" rwMask64Spec) :
    ∀ xs m Q X, rwCpop64Spec xs m Q X → Func.wp Γ rw_cpop64_body xs m Q X := by
  rintro ⟨x, w, ⟨⟩⟩ mem Q X ⟨hw64, hQ⟩
  unfold Func.wp rw_cpop64_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
      dsimp only [rwMask64Spec]
      let v := x &&& mask64 w.toNat
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_loop_inv (ts := [i64, i32])
            (fun (c, i, ()) ml =>
              ml = mem ∧ i.toNat ≤ w.toNat ∧ c.toNat ≤ i.toNat ∧
              c.toNat = evCpop64Aux v i.toNat 0)
            (fun (_, i, ()) _ => w.toNat - i.toNat)
            (fun J hJ => ?_) (fun J (c, i, ()) ml hi ih => ?_)
          · sym =>
              fsteps
              tactic => exact ⟨rfl, Nat.zero_le _, Nat.le_refl _, rfl⟩
          · rcases hi with ⟨rfl, hle, hcle, hceq⟩
            sym =>
              fsteps
              · tactic => bv_omega
              · tactic =>
                  have hilt : i.toNat < w.toNat := by bv_omega
                  have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                  have hi64 : (BitVec.setWidth 64 i).toNat % 64 = i.toNat := by bv_omega
                  have hbit : (v >>> i.toNat &&& 1#64).toNat =
                      if (v >>> i.toNat &&& 1#64) != 0#64 then 1 else 0 := by
                    have hle1 : (v >>> i.toNat &&& 1#64).toNat ≤ 1 := by
                      rw [BitVec.toNat_and]; exact Nat.and_le_right
                    cases hne : ((v >>> i.toNat &&& 1#64) != 0#64)
                    · simp only [bne_eq_false_iff_eq] at hne; simp [hne]
                    · simp only [bne_iff_ne] at hne
                      have hne0 : (v >>> i.toNat &&& 1#64).toNat ≠ 0 :=
                        fun h => hne (BitVec.eq_of_toNat_eq h)
                      simp only [↓reduceIte]; omega
                  have hc1' : (c + ((x &&& mask64 w.toNat) >>>
                      ((BitVec.setWidth 64 i).toNat % 64) &&& 1)).toNat =
                      c.toNat + (if (v >>> i.toNat &&& 1#64) != 0#64 then 1 else 0) := by
                    rw [hi64]; change (c + (v >>> i.toNat &&& 1#64)).toNat = _
                    rw [BitVec.toNat_add, hbit]; split <;> exact Nat.mod_eq_of_lt (by omega)
                  have hcle' : (c + ((x &&& mask64 w.toNat) >>>
                      ((BitVec.setWidth 64 i).toNat % 64) &&& 1)).toNat ≤ (i + 1).toNat := by
                    rw [hc1', hi1]; split <;> omega
                  refine ⟨rfl, by rw [hi1]; omega, hcle', ?_⟩
                  rw [hc1', hi1, evCpop64Aux, Nat.zero_add]
                  have hadd := evCpop64Aux_add v i.toNat 0
                    (if (v >>> i.toNat &&& 1#64) != 0#64 then 1 else 0)
                  rw [Nat.zero_add] at hadd
                  rw [hadd, hceq]
              · tactic =>
                  have hdone : i.toNat = w.toNat := by bv_omega
                  rw [hdone] at hceq
                  have hc_eq : BitVec.ofNat 64 (evCpop64Aux v w.toNat 0) = c := by
                    rw [← hceq]; exact BitVec.eq_of_toNat_eq (by simp)
                  simpa [evCpop64, v, hc_eq] using hQ

public theorem rw_kb_add_k0_wp (Γ : Env) (hMask : Γ.Has "rw_mask64" rwMask64Spec) :
    ∀ xs m Q X, rwKbAddK0Spec xs m Q X → Func.wp Γ rw_kb_add_k0_body xs m Q X := by
  rintro ⟨w, k0a, k1a, k0b, k1b, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp rw_kb_add_k0_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
      dsimp only [rwMask64Spec]
      sym =>
        fsteps
        tactic => exact hQ

public theorem rw_kb_add_k1_wp (Γ : Env) (hMask : Γ.Has "rw_mask64" rwMask64Spec) :
    ∀ xs m Q X, rwKbAddK1Spec xs m Q X → Func.wp Γ rw_kb_add_k1_body xs m Q X := by
  rintro ⟨w, k0a, k1a, k0b, k1b, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp rw_kb_add_k1_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
      dsimp only [rwMask64Spec]
      sym =>
        fsteps
        tactic => exact hQ

public section

/-! ## 4. Output DAG State, Invariant, & Heap Layout -/

/-- `RW_ERR` sentinel (`0xFFFFFFFF#32`). -/
@[expose] def rwErr : BitVec 32 := BitVec.ofNat 32 0xFFFFFFFF

/-- Read a 32-bit word as `Nat` from a `List (BitVec 32)`. -/
@[expose] def ndW (nd : List (BitVec 32)) (k : Nat) : Nat :=
  (nd.getD k 0#32).toNat

/-- Immutable configuration for a `bvp1_rewrite_bytes` run. -/
structure RwCfg where
  stPtr    : BitVec 64
  inPtr    : BitVec 64
  inBs     : List UInt8
  outCwPtr : BitVec 64
  outNdPtr : BitVec 64
  ok0Ptr   : BitVec 64
  ok1Ptr   : BitVec 64
  htPtr    : BitVec 64
  mpPtr    : BitVec 64
  cwCap    : Nat
  ndCap    : Nat
  vars     : BinTree VarEntry

/-- Well-formedness of immutable rewriter configuration. -/
structure RwCfgWf (cfg : RwCfg) : Prop where
  inValid  : ValidBVP1 cfg.inBs
  inLenLt  : cfg.inBs.length < 2 ^ 40
  cwCapLt  : cfg.cwCap < 0x0FFFFFFF
  ndCapLt  : cfg.ndCap < 0x0FFFFFFF
  varsGet  : ∀ k < u32At cfg.inBs 2,
    cfg.vars.get? k = some ⟨u32At cfg.inBs (8 + 2 * k), u32At cfg.inBs (8 + 2 * k + 1)⟩

/-- Mutable output DAG state (concrete arrays + ghost `BinTree` tables). -/
structure RwState where
  nc    : Nat
  nn    : Nat
  outCw : List (BitVec 32)
  outNd : List (BitVec 32)
  ok0   : List (BitVec 64)
  ok1   : List (BitVec 64)
  ht    : List (BitVec 32)
  cwMap : BinTree Nat
  ndMap : BinTree ProgNode

/-- Structural validity of candidate node `(op, w, a, b, c)` relative to `(inBs, nc, bound, nd)`. -/
@[expose] def NodeArgsOk (inBs : List UInt8) (nc bound : Nat) (nd : List (BitVec 32))
    (op w a b c : Nat) : Prop :=
  op < 32 ∧
  (op = opVar → a < u32At inBs 2 ∧ u32At inBs (8 + 2 * a + 1) = w) ∧
  (op = opConst → (w + 31) / 32 > 0 → a ≤ nc ∧ (w + 31) / 32 ≤ nc - a) ∧
  (op = opExtract → b < bound ∧ ndW nd (5 * b) < opEq) ∧
  (opAnd ≤ op ∧ op ≤ opUmod →
    a < bound ∧ b < bound ∧ ndW nd (5 * a) < opEq ∧ ndW nd (5 * b) < opEq ∧
    ndW nd (5 * a + 1) = w ∧ ndW nd (5 * b + 1) = w) ∧
  (opNot ≤ op ∧ op ≤ opCpop →
    a < bound ∧ ndW nd (5 * a) < opEq ∧ ndW nd (5 * a + 1) = w) ∧
  (op = opAppend →
    a < bound ∧ b < bound ∧ ndW nd (5 * a) < opEq ∧ ndW nd (5 * b) < opEq ∧
    ndW nd (5 * a + 1) + ndW nd (5 * b + 1) = w) ∧
  (op = opReplicate →
    a < bound ∧ ndW nd (5 * a) < opEq ∧ ndW nd (5 * a + 1) * b = w) ∧
  (opShl ≤ op ∧ op ≤ opAshr →
    a < bound ∧ b < bound ∧ ndW nd (5 * a) < opEq ∧ ndW nd (5 * b) < opEq ∧
    ndW nd (5 * a + 1) = w) ∧
  (opEq ≤ op → w = 1) ∧
  (opEq ≤ op ∧ op ≤ opUlt →
    a < bound ∧ b < bound ∧ ndW nd (5 * a) < opEq ∧ ndW nd (5 * b) < opEq ∧
    ndW nd (5 * a + 1) = ndW nd (5 * b + 1)) ∧
  (op = opGetLsbD → a < bound ∧ ndW nd (5 * a) < opEq) ∧
  (op = opBConst → a < 2) ∧
  (op = opBNot → a < bound ∧ opEq ≤ ndW nd (5 * a)) ∧
  (opGateAnd ≤ op ∧ op ≤ opGateOr →
    a < bound ∧ b < bound ∧ opEq ≤ ndW nd (5 * a) ∧ opEq ≤ ndW nd (5 * b)) ∧
  (op = opIte →
    a < bound ∧ b < bound ∧ c < bound ∧
    opEq ≤ ndW nd (5 * a) ∧ opEq ≤ ndW nd (5 * b) ∧ opEq ≤ ndW nd (5 * c))

/-- Full output DAG structural + semantic + KnownBits invariant. -/
structure OutDagInv (cfg : RwCfg) (s : RwState) : Prop where
  ncLe      : s.nc ≤ cfg.cwCap
  nnLe      : s.nn ≤ cfg.ndCap
  outCwLen  : s.outCw.length = cfg.cwCap
  outNdLen  : s.outNd.length = 5 * cfg.ndCap
  ok0Len    : s.ok0.length = cfg.ndCap
  ok1Len    : s.ok1.length = cfg.ndCap
  htLen     : s.ht.length = 4096
  cwGet     : ∀ j < s.nc, s.cwMap.get? j = some (s.outCw.getD j 0#32).toNat
  nodeWf    : ∀ i < s.nn,
    NodeArgsOk cfg.inBs s.nc i s.outNd
      (ndW s.outNd (5 * i)) (ndW s.outNd (5 * i + 1)) (ndW s.outNd (5 * i + 2))
      (ndW s.outNd (5 * i + 3)) (ndW s.outNd (5 * i + 4))
  nodeDec   : ∀ i < s.nn,
    ∃ nd : ProgNode,
      s.ndMap.get? i = some nd ∧
      decodeNode cfg.vars s.cwMap s.ndMap
        (ndW s.outNd (5 * i)) (ndW s.outNd (5 * i + 1)) (ndW s.outNd (5 * i + 2))
        (ndW s.outNd (5 * i + 3)) (ndW s.outNd (5 * i + 4)) = some nd ∧
      (ndW s.outNd (5 * i) < opEq →
        ∃ e, nd = .bv (ndW s.outNd (5 * i + 1)) e ∧
          ∀ env, KnownBitsSound (ndW s.outNd (5 * i + 1))
            (s.ok0.getD i 0#64) (s.ok1.getD i 0#64) (e.eval env)) ∧
      (opEq ≤ ndW s.outNd (5 * i) → ∃ e, nd = .bool e)

/-- Monotonic DAG extension (`s'` preserves all previously emitted cwords and nodes). -/
structure OutDagExt (s s' : RwState) : Prop where
  ncLe   : s.nc ≤ s'.nc
  nnLe   : s.nn ≤ s'.nn
  cwEq   : ∀ j < s.nc,
    s'.outCw.getD j 0#32 = s.outCw.getD j 0#32 ∧ s'.cwMap.get? j = s.cwMap.get? j
  ndEq   : ∀ i < s.nn,
    (∀ d < 5, s'.outNd.getD (5 * i + d) 0#32 = s.outNd.getD (5 * i + d) 0#32) ∧
    s'.ndMap.get? i = s.ndMap.get? i

theorem OutDagExt.refl (s : RwState) : OutDagExt s s :=
  ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨fun _ _ => rfl, rfl⟩⟩

theorem OutDagExt.trans {s1 s2 s3 : RwState}
    (h12 : OutDagExt s1 s2) (h23 : OutDagExt s2 s3) : OutDagExt s1 s3 :=
  ⟨Nat.le_trans h12.ncLe h23.ncLe, Nat.le_trans h12.nnLe h23.nnLe,
    fun j hj =>
      let ⟨a1, a2⟩ := h12.cwEq j hj
      let ⟨b1, b2⟩ := h23.cwEq j (Nat.lt_of_lt_of_le hj h12.ncLe)
      ⟨b1.trans a1, b2.trans a2⟩,
    fun i hi =>
      let ⟨a1, a2⟩ := h12.ndEq i hi
      let ⟨b1, b2⟩ := h23.ndEq i (Nat.lt_of_lt_of_le hi h12.nnLe)
      ⟨fun d hd => (b1 d hd).trans (a1 d hd), b2.trans a2⟩⟩

/-- The `16` 64-bit state header words stored at `cfg.stPtr`. -/
@[expose] def rwStWords (cfg : RwCfg) (s : RwState) : List (BitVec 64) :=
  [ cfg.inPtr
  , BitVec.ofNat 64 (u32At cfg.inBs 2)
  , BitVec.ofNat 64 (u32At cfg.inBs 3)
  , BitVec.ofNat 64 (u32At cfg.inBs 4)
  , BitVec.ofNat 64 (u32At cfg.inBs 5)
  , cfg.outCwPtr
  , cfg.outNdPtr
  , cfg.ok0Ptr
  , cfg.ok1Ptr
  , cfg.htPtr
  , cfg.mpPtr
  , BitVec.ofNat 64 s.nc
  , BitVec.ofNat 64 cfg.cwCap
  , BitVec.ofNat 64 s.nn
  , BitVec.ofNat 64 cfg.ndCap
  , BitVec.ofNat 64 4095 ]

/-- Separation-logic footprint of the mutable output DAG workspace (excludes `inBs` and `mp`). -/
@[expose] def RwMem (cfg : RwCfg) (s : RwState) : Mem 64 → Prop :=
  array (t := i64) cfg.stPtr (rwStWords cfg s) ⋆
  array (t := i32) cfg.outCwPtr s.outCw ⋆
  array (t := i32) cfg.outNdPtr s.outNd ⋆
  array (t := i64) cfg.ok0Ptr s.ok0 ⋆
  array (t := i64) cfg.ok1Ptr s.ok1 ⋆
  array (t := i32) cfg.htPtr s.ht

/-! ## 5. Definitional `decodeNode` Equations, `NodeArgsOk`, & Sort Accessors -/

theorem decodeNode_0 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 0 w a b c =
      (match v.get? a with
      | some ve =>
        match Nat.beq ve.width w with
        | true => some (.bv w (.var ve.bvIdx))
        | false => none
      | none => none) := rfl

theorem decodeNode_1 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 1 w a b c =
      (match readConstNatAux cw a ((w + 31) / 32) 0 with
      | some val => some (.bv w (.const (BitVec.ofNat w val)))
      | none => none) := rfl

theorem decodeNode_2 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 2 w a b c =
      (match nm.get? b with | some (.bv _ e) => some (.bv w (.extract a w e)) | _ => none) := rfl

theorem decodeNode_3 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 3 w a b c = mkBvBin nm w a b .and := rfl
theorem decodeNode_4 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 4 w a b c = mkBvBin nm w a b .or := rfl
theorem decodeNode_5 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 5 w a b c = mkBvBin nm w a b .xor := rfl
theorem decodeNode_6 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 6 w a b c = mkBvBin nm w a b .add := rfl
theorem decodeNode_7 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 7 w a b c = mkBvBin nm w a b .mul := rfl
theorem decodeNode_8 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 8 w a b c = mkBvBin nm w a b .udiv := rfl
theorem decodeNode_9 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 9 w a b c = mkBvBin nm w a b .umod := rfl
theorem decodeNode_10 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 10 w a b c = mkBvUn nm w a .not := rfl
theorem decodeNode_11 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 11 w a b c = mkBvUn nm w a (.rotateLeft b) := rfl
theorem decodeNode_12 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 12 w a b c = mkBvUn nm w a (.rotateRight b) := rfl
theorem decodeNode_13 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 13 w a b c = mkBvUn nm w a (.arithShiftRightConst b) := rfl
theorem decodeNode_14 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 14 w a b c = mkBvUn nm w a .reverse := rfl
theorem decodeNode_15 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 15 w a b c = mkBvUn nm w a .clz := rfl
theorem decodeNode_16 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 16 w a b c = mkBvUn nm w a .cpop := rfl

theorem decodeNode_17 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 17 w a b c =
      (match nm.get? a, nm.get? b with
      | some (.bv _ lhs), some (.bv _ rhs) =>
        if h : w = _ + _ then some (.bv w (.append lhs rhs h)) else none
      | _, _ => none) := rfl

theorem decodeNode_18 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 18 w a b c =
      (match nm.get? a with
      | some (.bv ew e) => if h : w = ew * b then some (.bv w (.replicate b e h)) else none
      | _ => none) := rfl

theorem decodeNode_19 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 19 w a b c =
      (match nm.get? a, nm.get? b with
      | some (.bv lw lhs), some (.bv _ rhs) =>
        if h : lw = w then some (.bv w (.shiftLeft (h ▸ lhs) rhs)) else none
      | _, _ => none) := rfl

theorem decodeNode_20 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 20 w a b c =
      (match nm.get? a, nm.get? b with
      | some (.bv lw lhs), some (.bv _ rhs) =>
        if h : lw = w then some (.bv w (.shiftRight (h ▸ lhs) rhs)) else none
      | _, _ => none) := rfl

theorem decodeNode_21 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 21 w a b c =
      (match nm.get? a, nm.get? b with
      | some (.bv lw lhs), some (.bv _ rhs) =>
        if h : lw = w then some (.bv w (.arithShiftRight (h ▸ lhs) rhs)) else none
      | _, _ => none) := rfl

theorem decodeNode_22 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 22 w a b c = mkPredBin nm w a b .eq := rfl
theorem decodeNode_23 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 23 w a b c = mkPredBin nm w a b .ult := rfl

theorem decodeNode_24 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 24 w a b c =
      (match Nat.beq w 1 with
      | true =>
        match nm.get? a with
        | some (.bv _ e) => some (.bool (.literal (.getLsbD e b)))
        | _ => none
      | false => none) := rfl

theorem decodeNode_25 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 25 w a b c =
      (match Nat.beq w 1 && Nat.blt a 2 with
      | true => some (.bool (.const (Nat.beq a 1)))
      | false => none) := rfl

theorem decodeNode_26 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 26 w a b c =
      (match Nat.beq w 1 with
      | true => match nm.get? a with | some (.bool x) => some (.bool (.not x)) | _ => none
      | false => none) := rfl

theorem decodeNode_27 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 27 w a b c = mkGateNode nm w a b .and := rfl
theorem decodeNode_28 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 28 w a b c = mkGateNode nm w a b .xor := rfl
theorem decodeNode_29 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 29 w a b c = mkGateNode nm w a b .beq := rfl
theorem decodeNode_30 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 30 w a b c = mkGateNode nm w a b .or := rfl

theorem decodeNode_31 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 31 w a b c =
      (match Nat.beq w 1 with
      | true =>
        match nm.get? a, nm.get? b, nm.get? c with
        | some (.bool d), some (.bool l), some (.bool r) => some (.bool (.ite d l r))
        | _, _, _ => none
      | false => none) := rfl

theorem nodeArgsOk_var {inBs : List UInt8} {nc bnd w a : Nat} {nd : List (BitVec 32)}
    (ha : a < u32At inBs 2) (hw : u32At inBs (8 + 2 * a + 1) = w) :
    NodeArgsOk inBs nc bnd nd opVar w a 0 0 := by
  unfold NodeArgsOk opVar opConst opExtract opAnd opUmod opNot opCpop opAppend opReplicate
    opShl opAshr opEq opUlt opGetLsbD opBConst opBNot opGateAnd opGateOr opIte
  exact ⟨by omega, fun _ => ⟨ha, hw⟩, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega⟩

theorem nodeArgsOk_const {inBs : List UInt8} {nc bnd w a : Nat} {nd : List (BitVec 32)}
    (h : (w + 31) / 32 > 0 → a ≤ nc ∧ (w + 31) / 32 ≤ nc - a) :
    NodeArgsOk inBs nc bnd nd opConst w a 0 0 := by
  unfold NodeArgsOk opVar opConst opExtract opAnd opUmod opNot opCpop opAppend opReplicate
    opShl opAshr opEq opUlt opGetLsbD opBConst opBNot opGateAnd opGateOr opIte
  exact ⟨by omega, fun h => by omega, fun _ => h, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega⟩

theorem nodeArgsOk_extract {inBs : List UInt8} {nc bnd w a b : Nat} {nd : List (BitVec 32)}
    (hb : b < bnd) (ht : ndW nd (5 * b) < opEq) :
    NodeArgsOk inBs nc bnd nd opExtract w a b 0 := by
  unfold NodeArgsOk opVar opConst opExtract opAnd opUmod opNot opCpop opAppend opReplicate
    opShl opAshr opEq opUlt opGetLsbD opBConst opBNot opGateAnd opGateOr opIte
  exact ⟨by omega, fun h => by omega, fun h => by omega, fun _ => ⟨hb, ht⟩, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega⟩

theorem nodeArgsOk_bvBin {inBs : List UInt8} {nc bnd op w a b : Nat} {nd : List (BitVec 32)}
    (hlo : opAnd ≤ op) (hhi : op ≤ opUmod)
    (ha : a < bnd) (hb : b < bnd) (hta : ndW nd (5 * a) < opEq) (htb : ndW nd (5 * b) < opEq)
    (hwa : ndW nd (5 * a + 1) = w) (hwb : ndW nd (5 * b + 1) = w) :
    NodeArgsOk inBs nc bnd nd op w a b 0 := by
  unfold opAnd at hlo; unfold opUmod at hhi
  unfold NodeArgsOk opVar opConst opExtract opAnd opUmod opNot opCpop opAppend opReplicate
    opShl opAshr opEq opUlt opGetLsbD opBConst opBNot opGateAnd opGateOr opIte
  exact ⟨by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun _ => ⟨ha, hb, hta, htb, hwa, hwb⟩, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega⟩

theorem nodeArgsOk_bvUn {inBs : List UInt8} {nc bnd op w a b : Nat} {nd : List (BitVec 32)}
    (hlo : opNot ≤ op) (hhi : op ≤ opCpop)
    (ha : a < bnd) (hta : ndW nd (5 * a) < opEq) (hwa : ndW nd (5 * a + 1) = w) :
    NodeArgsOk inBs nc bnd nd op w a b 0 := by
  unfold opNot at hlo; unfold opCpop at hhi
  unfold NodeArgsOk opVar opConst opExtract opAnd opUmod opNot opCpop opAppend opReplicate
    opShl opAshr opEq opUlt opGetLsbD opBConst opBNot opGateAnd opGateOr opIte
  exact ⟨by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun _ => ⟨ha, hta, hwa⟩, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega⟩

theorem nodeArgsOk_append {inBs : List UInt8} {nc bnd w a b : Nat} {nd : List (BitVec 32)}
    (ha : a < bnd) (hb : b < bnd) (hta : ndW nd (5 * a) < opEq) (htb : ndW nd (5 * b) < opEq)
    (hsum : ndW nd (5 * a + 1) + ndW nd (5 * b + 1) = w) :
    NodeArgsOk inBs nc bnd nd opAppend w a b 0 := by
  unfold NodeArgsOk opVar opConst opExtract opAnd opUmod opNot opCpop opAppend opReplicate
    opShl opAshr opEq opUlt opGetLsbD opBConst opBNot opGateAnd opGateOr opIte
  exact ⟨by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun _ => ⟨ha, hb, hta, htb, hsum⟩, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega⟩

theorem nodeArgsOk_replicate {inBs : List UInt8} {nc bnd w a b : Nat} {nd : List (BitVec 32)}
    (ha : a < bnd) (hta : ndW nd (5 * a) < opEq) (hmul : ndW nd (5 * a + 1) * b = w) :
    NodeArgsOk inBs nc bnd nd opReplicate w a b 0 := by
  unfold NodeArgsOk opVar opConst opExtract opAnd opUmod opNot opCpop opAppend opReplicate
    opShl opAshr opEq opUlt opGetLsbD opBConst opBNot opGateAnd opGateOr opIte
  exact ⟨by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun _ => ⟨ha, hta, hmul⟩, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega⟩

theorem nodeArgsOk_shift {inBs : List UInt8} {nc bnd op w a b : Nat} {nd : List (BitVec 32)}
    (hlo : opShl ≤ op) (hhi : op ≤ opAshr)
    (ha : a < bnd) (hb : b < bnd) (hta : ndW nd (5 * a) < opEq) (htb : ndW nd (5 * b) < opEq)
    (hwa : ndW nd (5 * a + 1) = w) :
    NodeArgsOk inBs nc bnd nd op w a b 0 := by
  unfold opShl at hlo; unfold opAshr at hhi
  unfold NodeArgsOk opVar opConst opExtract opAnd opUmod opNot opCpop opAppend opReplicate
    opShl opAshr opEq opUlt opGetLsbD opBConst opBNot opGateAnd opGateOr opIte
  exact ⟨by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun _ => ⟨ha, hb, hta, htb, hwa⟩,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega⟩

theorem nodeArgsOk_predBin {inBs : List UInt8} {nc bnd op a b : Nat} {nd : List (BitVec 32)}
    (hlo : opEq ≤ op) (hhi : op ≤ opUlt)
    (ha : a < bnd) (hb : b < bnd) (hta : ndW nd (5 * a) < opEq) (htb : ndW nd (5 * b) < opEq)
    (hw : ndW nd (5 * a + 1) = ndW nd (5 * b + 1)) :
    NodeArgsOk inBs nc bnd nd op 1 a b 0 := by
  unfold opEq at hlo; unfold opUlt at hhi
  unfold NodeArgsOk opVar opConst opExtract opAnd opUmod opNot opCpop opAppend opReplicate
    opShl opAshr opEq opUlt opGetLsbD opBConst opBNot opGateAnd opGateOr opIte
  exact ⟨by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl,
    fun _ => ⟨ha, hb, hta, htb, hw⟩, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega⟩

theorem nodeArgsOk_getLsbD {inBs : List UInt8} {nc bnd a b : Nat} {nd : List (BitVec 32)}
    (ha : a < bnd) (hta : ndW nd (5 * a) < opEq) :
    NodeArgsOk inBs nc bnd nd opGetLsbD 1 a b 0 := by
  unfold NodeArgsOk opVar opConst opExtract opAnd opUmod opNot opCpop opAppend opReplicate
    opShl opAshr opEq opUlt opGetLsbD opBConst opBNot opGateAnd opGateOr opIte
  exact ⟨by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl,
    fun h => by omega, fun _ => ⟨ha, hta⟩, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega⟩

theorem nodeArgsOk_bconst {inBs : List UInt8} {nc bnd a : Nat} {nd : List (BitVec 32)}
    (ha : a < 2) :
    NodeArgsOk inBs nc bnd nd opBConst 1 a 0 0 := by
  unfold NodeArgsOk opVar opConst opExtract opAnd opUmod opNot opCpop opAppend opReplicate
    opShl opAshr opEq opUlt opGetLsbD opBConst opBNot opGateAnd opGateOr opIte
  exact ⟨by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl,
    fun h => by omega, fun h => by omega, fun _ => ha, fun h => by omega, fun h => by omega,
    fun h => by omega⟩

theorem nodeArgsOk_bnot {inBs : List UInt8} {nc bnd a : Nat} {nd : List (BitVec 32)}
    (ha : a < bnd) (hta : opEq ≤ ndW nd (5 * a)) :
    NodeArgsOk inBs nc bnd nd opBNot 1 a 0 0 := by
  unfold NodeArgsOk opVar opConst opExtract opAnd opUmod opNot opCpop opAppend opReplicate
    opShl opAshr opEq opUlt opGetLsbD opBConst opBNot opGateAnd opGateOr opIte
  exact ⟨by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl,
    fun h => by omega, fun h => by omega, fun h => by omega, fun _ => ⟨ha, hta⟩,
    fun h => by omega, fun h => by omega⟩

theorem nodeArgsOk_gate {inBs : List UInt8} {nc bnd op a b : Nat} {nd : List (BitVec 32)}
    (hlo : opGateAnd ≤ op) (hhi : op ≤ opGateOr)
    (ha : a < bnd) (hb : b < bnd) (hta : opEq ≤ ndW nd (5 * a)) (htb : opEq ≤ ndW nd (5 * b)) :
    NodeArgsOk inBs nc bnd nd op 1 a b 0 := by
  unfold opGateAnd at hlo; unfold opGateOr at hhi
  unfold NodeArgsOk opVar opConst opExtract opAnd opUmod opNot opCpop opAppend opReplicate
    opShl opAshr opEq opUlt opGetLsbD opBConst opBNot opGateAnd opGateOr opIte
  exact ⟨by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun _ => ⟨ha, hb, hta, htb⟩, fun h => by omega⟩

theorem nodeArgsOk_ite {inBs : List UInt8} {nc bnd a b c : Nat} {nd : List (BitVec 32)}
    (ha : a < bnd) (hb : b < bnd) (hc : c < bnd)
    (hta : opEq ≤ ndW nd (5 * a)) (htb : opEq ≤ ndW nd (5 * b)) (htc : opEq ≤ ndW nd (5 * c)) :
    NodeArgsOk inBs nc bnd nd opIte 1 a b c := by
  unfold NodeArgsOk opVar opConst opExtract opAnd opUmod opNot opCpop opAppend opReplicate
    opShl opAshr opEq opUlt opGetLsbD opBConst opBNot opGateAnd opGateOr opIte
  exact ⟨by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun _ => ⟨ha, hb, hc, hta, htb, htc⟩⟩

theorem outDag_bv_info {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {i w : Nat} {e : BVExpr w} (hi : i < s.nn) (hget : s.ndMap.get? i = some (.bv w e)) :
    ndW s.outNd (5 * i) < opEq ∧ ndW s.outNd (5 * i + 1) = w ∧
    ∀ env, KnownBitsSound w (s.ok0.getD i 0#64) (s.ok1.getD i 0#64) (e.eval env) := by
  obtain ⟨nd, hnd, _, hbv, hbl⟩ := hInv.nodeDec i hi
  rw [hget] at hnd; cases hnd
  by_cases hlt : ndW s.outNd (5 * i) < opEq
  · obtain ⟨e', he', hkb⟩ := hbv hlt
    cases he'
    exact ⟨hlt, rfl, hkb⟩
  · obtain ⟨eb, heb⟩ := hbl (by omega)
    cases heb

theorem outDag_bool_info {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {i : Nat} {e : BVLogicalExpr} (hi : i < s.nn) (hget : s.ndMap.get? i = some (.bool e)) :
    opEq ≤ ndW s.outNd (5 * i) ∧ ndW s.outNd (5 * i + 1) = 1 := by
  obtain ⟨nd, hnd, _, hbv, _⟩ := hInv.nodeDec i hi
  rw [hget] at hnd; cases hnd
  have hge : opEq ≤ ndW s.outNd (5 * i) := by
    by_cases hlt : ndW s.outNd (5 * i) < opEq
    · obtain ⟨_, he, _⟩ := hbv hlt; cases he
    · omega
  exact ⟨hge, (hInv.nodeWf i hi).2.2.2.2.2.2.2.2.2.1 hge⟩

theorem readConstNatAux_congr {cw1 cw2 : BinTree Nat} {a1 a2 : Nat} :
    ∀ nw acc, (∀ k < nw, cw1.get? (a1 + k) = cw2.get? (a2 + k)) →
      readConstNatAux cw1 a1 nw acc = readConstNatAux cw2 a2 nw acc
  | 0, _, _ => rfl
  | nw + 1, acc, h => by
    unfold readConstNatAux
    rw [h nw (Nat.lt_succ_self nw)]
    cases cw2.get? (a2 + nw) with
    | none => rfl
    | some _ => exact readConstNatAux_congr nw _ (fun k hk => h k (Nat.lt_succ_of_lt hk))

theorem bv32_u32At_nat (bs : List UInt8) (idx : Nat) :
    (BitVec.ofNat 32 (u32At bs idx)).toNat = u32At bs idx := by
  have hlt : u32At bs idx < 2 ^ 32 := by simpa [u32Bound] using u32At_lt bs idx
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-! ## 6. Shared Pure BitVec, Shift, Replicate, & KnownBits Helpers -/

theorem bv_cast_getLsbD {a b : Nat} (h : a = b) (v : BitVec b) (j : Nat) :
    (h ▸ v).getLsbD j = v.getLsbD j := by
  subst h; rfl

theorem bv_eval_append_getLsbD {lw rw_ w : Nat} (h : w = lw + rw_)
    (el : BVExpr lw) (er : BVExpr rw_) (env : BVExpr.Assignment) (j : Nat) :
    ((BVExpr.append el er h).eval env).getLsbD j =
      if j < rw_ then (er.eval env).getLsbD j else (el.eval env).getLsbD (j - rw_) := by
  subst h; simp [BVExpr.eval, BitVec.getLsbD_append]

theorem kb_low_zeros {w k : Nat} {v : BitVec w}
    (hz : ∀ j < k, v.getLsbD j = false) :
    KnownBitsSound w (mask64 k) 0#64 v := by
  intro hw j hj
  have hj64 : j < 64 := by omega
  simp only [mask64_getLsbD, hj64, and_true, decide_eq_true_eq, BitVec.getLsbD_zero]
  exact ⟨fun hjk => hz j hjk, fun h => by cases h⟩

theorem kb_high_zeros {w k : Nat} {v : BitVec w}
    (hz : ∀ j, k ≤ j → j < w → v.getLsbD j = false) :
    KnownBitsSound w (~~~(mask64 k) &&& mask64 w) 0#64 v := by
  intro hw j hj
  have hj64 : j < 64 := by omega
  refine ⟨fun h => ?_, fun h => by simp at h⟩
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, mask64_getLsbD, hj, hj64, and_self,
    decide_true, Bool.and_true, Bool.true_and] at h
  by_cases hjk : j < k
  · simp [hjk] at h
  · exact hz j (by omega) hj

theorem bv_rotl_mod_zero {w n : Nat} (x : BitVec w) (h : w = 0 ∨ n % w = 0) :
    x.rotateLeft n = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases h with rfl | hmod
  · omega
  · rw [BitVec.getLsbD_rotateLeft]; simp [hi, hmod]

theorem bv_rotr_mod_zero {w n : Nat} (x : BitVec w) (h : w = 0 ∨ n % w = 0) :
    x.rotateRight n = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases h with rfl | hmod
  · omega
  · rw [BitVec.getLsbD_rotateRight]; simp [hi, hmod]

theorem bv_zero_shiftLeft {w nw : Nat} (s : BitVec nw) : (0#w) <<< s = 0#w := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  change ((0#w) <<< s.toNat).getLsbD i = _
  rw [BitVec.getLsbD_shiftLeft]; simp

theorem bv_zero_shiftRight {w nw : Nat} (s : BitVec nw) : (0#w) >>> s = 0#w := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  change ((0#w) >>> s.toNat).getLsbD i = _
  rw [BitVec.getLsbD_ushiftRight]; simp

theorem bv_zero_sshiftRight' {w nw : Nat} (s : BitVec nw) :
    (0#w).sshiftRight' s = 0#w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change ((0#w).sshiftRight s.toNat).getLsbD i = (0#w).getLsbD i
  rw [BitVec.getLsbD_sshiftRight]; simp [show ¬ (w ≤ i) by omega]

theorem bv_allOnes_sshiftRight' {w nw : Nat} (s : BitVec nw) :
    (BitVec.allOnes w).sshiftRight' s = BitVec.allOnes w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change ((BitVec.allOnes w).sshiftRight s.toNat).getLsbD i = (BitVec.allOnes w).getLsbD i
  rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_allOnes, BitVec.msb_eq_getLsbD_last]
  have hnotge : ¬ (w ≤ i) := by omega
  have hlast : w - 1 < w := by omega
  simp only [hnotge, decide_false, Bool.not_false, Bool.true_and, hi, decide_true,
    BitVec.getLsbD_allOnes, hlast]
  split <;> simp [*]

theorem bv_shiftLeft_zero {w nw : Nat} (x : BitVec w) (s : BitVec nw)
    (hs : s.toNat = 0) : x <<< s = x := by
  apply BitVec.eq_of_toNat_eq; simp [hs]

theorem bv_shiftRight_zero {w nw : Nat} (x : BitVec w) (s : BitVec nw)
    (hs : s.toNat = 0) : x >>> s = x := by
  apply BitVec.eq_of_toNat_eq; simp [hs]

theorem bv_sshiftRight'_zero {w nw : Nat} (x : BitVec w) (s : BitVec nw)
    (hs : s.toNat = 0) : x.sshiftRight' s = x := by
  change x.sshiftRight s.toNat = x; rw [hs]; exact rw_ashrc_zero x

theorem bv_shiftLeft_ge {w nw : Nat} (x : BitVec w) (s : BitVec nw)
    (hs : w ≤ s.toNat) : x <<< s = 0#w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change (x <<< s.toNat).getLsbD i = _
  rw [BitVec.getLsbD_shiftLeft]; simp [show i < s.toNat by omega]

theorem bv_shiftRight_ge {w nw : Nat} (x : BitVec w) (s : BitVec nw)
    (hs : w ≤ s.toNat) : x >>> s = 0#w := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  change (x >>> s.toNat).getLsbD i = (0#w).getLsbD i
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_of_ge x (s.toNat + i) (by omega),
    BitVec.getLsbD_zero]

theorem bv_shiftLeft_const_lt {w nw : Nat} (hw : w ≤ 64) (va : BitVec 64)
    (s : BitVec nw) (s64 : BitVec 64) (hs : s.toNat = s64.toNat) (_hlt : s64.toNat < w) :
    BitVec.ofNat w (va &&& mask64 w).toNat <<< s =
      BitVec.ofNat w (((va &&& mask64 w) <<< s64.toNat) &&& mask64 w).toNat := by
  rw [ofNat_and_mask64 hw, ofNat_and_mask64 hw]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi64 : i < 64 := by omega
  change (BitVec.ofNat w va.toNat <<< s.toNat).getLsbD i =
    (BitVec.ofNat w ((va &&& mask64 w) <<< s64.toNat).toNat).getLsbD i
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
    BitVec.testBit_toNat, BitVec.testBit_toNat, BitVec.getLsbD_shiftLeft]
  simp only [hi, hi64, decide_true, Bool.true_and, hs]
  by_cases his : i < s64.toNat
  · simp [his]
  · have hsubw : i - s64.toNat < w := by omega
    have hsub64 : i - s64.toNat < 64 := by omega
    simp [his, mask64_getLsbD, hsubw, hsub64]

theorem bv_shiftRight_const_lt {w nw : Nat} (hw : w ≤ 64) (va : BitVec 64)
    (s : BitVec nw) (s64 : BitVec 64) (hs : s.toNat = s64.toNat) (_hlt : s64.toNat < w) :
    BitVec.ofNat w (va &&& mask64 w).toNat >>> s =
      BitVec.ofNat w (((va &&& mask64 w) >>> s64.toNat) &&& mask64 w).toNat := by
  rw [ofNat_and_mask64 hw, ofNat_and_mask64 hw]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change (BitVec.ofNat w va.toNat >>> s.toNat).getLsbD i =
    (BitVec.ofNat w ((va &&& mask64 w) >>> s64.toNat).toNat).getLsbD i
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
    BitVec.testBit_toNat, BitVec.testBit_toNat, BitVec.getLsbD_ushiftRight]
  simp only [hi, decide_true, Bool.true_and, hs, BitVec.getLsbD_and, mask64_getLsbD]
  by_cases hsum : s64.toNat + i < w
  · have hsum64 : s64.toNat + i < 64 := by omega
    simp [hsum, hsum64]
  · simp [hsum]

theorem bv_cast_map_eq {m : BinTree ProgNode} {i w1 w2 : Nat} {e : BVExpr w1}
    (hw : w1 = w2) (hg : m.get? i = some (.bv w1 e)) :
    ∃ e' : BVExpr w2, m.get? i = some (.bv w2 e') ∧
      ∀ env, e'.eval env = BitVec.cast hw (e.eval env) := by
  subst hw; exact ⟨e, hg, fun _ => rfl⟩

theorem ofNat64_of_ev_eq {w : Nat} (hw : w ≤ 64) (x : BitVec w) :
    BitVec.ofNat w (BitVec.ofNat 64 x.toNat).toNat = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (bv_toNat_lt_64 hw x), Nat.mod_eq_of_lt x.isLt]

theorem ofNat64_val_and_mask64 {w : Nat} (hw : w ≤ 64) (va : BitVec 64) :
    BitVec.ofNat 64 (BitVec.ofNat w (va &&& mask64 w).toNat).toNat = va &&& mask64 w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, toNat_and_mask64 hw, Nat.mod_mod]
  have hlt : va.toNat % 2 ^ w < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w)) (Nat.pow_le_pow_right (by decide) hw)
  exact Nat.mod_eq_of_lt hlt

theorem bv_replicate_zero {w : Nat} (e : BVExpr w) (h : 0 = w * 0) :
    (BVExpr.replicate 0 e h).eval = fun _ => 0#0 := by
  funext _; apply BitVec.eq_of_getLsbD_eq; intro _ hi; omega

theorem bv_replicate_one {w : Nat} (e : BVExpr w) (h : w = w * 1) :
    ∀ env, (BVExpr.replicate 1 e h).eval env = e.eval env := by
  intro env; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BVExpr.eval]
  have hrep : ∀ {n m : Nat} (h' : m * 1 = n) (x : BitVec m) (j : Nat),
      (h' ▸ BitVec.replicate 1 x).getLsbD j = (BitVec.replicate 1 x).getLsbD j := by
    intro _ _ h' _ _; subst h'; rfl
  rw [hrep, BitVec.getLsbD_replicate]
  simp [hi, Nat.mod_eq_of_lt hi]

/-! ## 7. Pure DCE Reachability, Remap, & Serialization Soundness -/

@[expose] def ReachClosed (s : RwState) (reach : List (BitVec 64)) (lo : Nat) : Prop :=
  ∀ j, lo ≤ j → j < s.nn → reach.getD j 0#64 ≠ 0#64 →
    let op := ndW s.outNd (5 * j)
    let a := ndW s.outNd (5 * j + 2)
    let b := ndW s.outNd (5 * j + 3)
    let c := ndW s.outNd (5 * j + 4)
    (op = opExtract → reach.getD b 0#64 ≠ 0#64) ∧
    (((opAnd ≤ op ∧ op ≤ opUmod) ∨ op = opAppend ∨ (opShl ≤ op ∧ op ≤ opUlt) ∨
        (opGateAnd ≤ op ∧ op ≤ opGateOr)) →
      reach.getD a 0#64 ≠ 0#64 ∧ reach.getD b 0#64 ≠ 0#64) ∧
    (((opNot ≤ op ∧ op ≤ opCpop) ∨ op = opReplicate ∨ op = opGetLsbD ∨ op = opBNot) →
      reach.getD a 0#64 ≠ 0#64) ∧
    (op = opIte →
      reach.getD a 0#64 ≠ 0#64 ∧ reach.getD b 0#64 ≠ 0#64 ∧ reach.getD c 0#64 ≠ 0#64)

structure RemapInv (reach remap : List (BitVec 64)) (k live : Nat) : Prop where
  liveLe : live ≤ k
  ltLive : ∀ j < k, reach.getD j 0#64 ≠ 0#64 → (remap.getD j 0#64).toNat < live
  strictMono : ∀ j1 j2, j1 < j2 → j2 < k →
    reach.getD j1 0#64 ≠ 0#64 → reach.getD j2 0#64 ≠ 0#64 →
    (remap.getD j1 0#64).toNat < (remap.getD j2 0#64).toNat
  surj : ∀ t < live, ∃ j < k, reach.getD j 0#64 ≠ 0#64 ∧ (remap.getD j 0#64).toNat = t

@[expose] def remapArg (remap : List (BitVec 64)) (op a b c : Nat) : Nat × Nat × Nat :=
  if op = opExtract then (a, (remap.getD b 0#64).toNat, c)
  else if (opAnd ≤ op ∧ op ≤ opUmod) ∨ op = opAppend ∨ (opShl ≤ op ∧ op ≤ opUlt) ∨
      (opGateAnd ≤ op ∧ op ≤ opGateOr) then
    ((remap.getD a 0#64).toNat, (remap.getD b 0#64).toNat, c)
  else if (opNot ≤ op ∧ op ≤ opCpop) ∨ op = opReplicate ∨ op = opGetLsbD ∨ op = opBNot then
    ((remap.getD a 0#64).toNat, b, c)
  else if op = opIte then
    ((remap.getD a 0#64).toNat, (remap.getD b 0#64).toNat, (remap.getD c 0#64).toNat)
  else (a, b, c)

theorem remapArg_zero (r : List (BitVec 64)) (op a b c : Nat)
    (h : op = 0 ∨ op = 1 ∨ op = 25) : remapArg r op a b c = (a, b, c) := by
  unfold remapArg opExtract opAnd opUmod opAppend opShl opUlt opGateAnd opGateOr
    opNot opCpop opReplicate opGetLsbD opBNot opIte
  rcases h with rfl | rfl | rfl <;> simp

theorem remapArg_extract (r : List (BitVec 64)) (a b c : Nat) :
    remapArg r 2 a b c = (a, (r.getD b 0#64).toNat, c) := by
  unfold remapArg opExtract; simp

theorem remapArg_bin (r : List (BitVec 64)) (op a b c : Nat)
    (h : (3 ≤ op ∧ op ≤ 9) ∨ op = 17 ∨ (19 ≤ op ∧ op ≤ 23) ∨ (27 ≤ op ∧ op ≤ 30)) :
    remapArg r op a b c = ((r.getD a 0#64).toNat, (r.getD b 0#64).toNat, c) := by
  unfold remapArg opExtract opAnd opUmod opAppend opShl opUlt opGateAnd opGateOr
  have hne : op ≠ 2 := by omega
  simp [hne, h]

theorem remapArg_un (r : List (BitVec 64)) (op a b c : Nat)
    (h : (10 ≤ op ∧ op ≤ 16) ∨ op = 18 ∨ op = 24 ∨ op = 26) :
    remapArg r op a b c = ((r.getD a 0#64).toNat, b, c) := by
  unfold remapArg opExtract opAnd opUmod opAppend opShl opUlt opGateAnd opGateOr
    opNot opCpop opReplicate opGetLsbD opBNot
  have h1 : op ≠ 2 := by omega
  have h2 : ¬ ((3 ≤ op ∧ op ≤ 9) ∨ op = 17 ∨ (19 ≤ op ∧ op ≤ 23) ∨ (27 ≤ op ∧ op ≤ 30)) := by omega
  simp [h1, h2, h]

theorem remapArg_ite (r : List (BitVec 64)) (a b c : Nat) :
    remapArg r 31 a b c =
      ((r.getD a 0#64).toNat, (r.getD b 0#64).toNat, (r.getD c 0#64).toNat) := by
  unfold remapArg opExtract opAnd opUmod opAppend opShl opUlt opGateAnd opGateOr
    opNot opCpop opReplicate opGetLsbD opBNot opIte
  simp

theorem u32At_take {bs : List UInt8} {n k : Nat} (hk : 4 * k + 4 ≤ n) :
    u32At (bs.take n) k = u32At bs k := by
  unfold u32At u32OfBytesLE
  have hget : ∀ d < 4, (bs.take n).getD (4 * k + d) 0 = bs.getD (4 * k + d) 0 := by
    intro d hd
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take,
      show 4 * k + d < n by omega, ↓reduceIte]
  have h0 := hget 0 (by omega); simp only [Nat.add_zero] at h0
  rw [h0, hget 1 (by omega), hget 2 (by omega), hget 3 (by omega)]

theorem countAtoms_congr {bs1 bs2 : List UInt8} :
    ∀ nv, (∀ k < 2 * nv, u32At bs1 (8 + k) = u32At bs2 (8 + k)) →
      countAtoms bs1 nv = countAtoms bs2 nv
  | 0, _ => rfl
  | nv + 1, h => by
    unfold countAtoms
    rw [countAtoms_congr nv (fun k hk => h k (by omega)),
      show 8 + 2 * nv + 1 = 8 + (2 * nv + 1) by omega, h (2 * nv + 1) (by omega)]

theorem dce_validBVP1 {cfg : RwCfg} {s : RwState} {eRoot : BVLogicalExpr}
    {reach remap : List (BitVec 64)} {outRoot live : Nat} {outBs : List UInt8}
    (hCfg : RwCfgWf cfg) (hInv : OutDagInv cfg s)
    (hRootLt : outRoot < s.nn) (hRootGet : s.ndMap.get? outRoot = some (.bool eRoot))
    (hRootReach : reach.getD outRoot 0#64 ≠ 0#64)
    (hClosed : ReachClosed s reach 0)
    (hRemap : RemapInv reach remap s.nn live)
    (hLen : outBs.length = 4 * (8 + 2 * u32At cfg.inBs 2 + s.nc + 5 * live))
    (hHdr0 : u32At outBs 0 = bvMagic) (hHdr1 : u32At outBs 1 = bvVersion)
    (hHdr2 : u32At outBs 2 = u32At cfg.inBs 2) (hHdr3 : u32At outBs 3 = live)
    (hHdr4 : u32At outBs 4 = s.nc) (hHdr5 : u32At outBs 5 = (remap.getD outRoot 0#64).toNat)
    (hVars : ∀ k < 2 * u32At cfg.inBs 2, u32At outBs (8 + k) = u32At cfg.inBs (8 + k))
    (hNodes : ∀ i < s.nn, reach.getD i 0#64 ≠ 0#64 →
      let db := nodesOff (u32At cfg.inBs 2) s.nc + 5 * (remap.getD i 0#64).toNat
      let op := ndW s.outNd (5 * i)
      let w := ndW s.outNd (5 * i + 1)
      let ra := remapArg remap op (ndW s.outNd (5 * i + 2))
        (ndW s.outNd (5 * i + 3)) (ndW s.outNd (5 * i + 4))
      u32At outBs db = op ∧ u32At outBs (db + 1) = w ∧
      u32At outBs (db + 2) = ra.1 ∧ u32At outBs (db + 3) = ra.2.1 ∧ u32At outBs (db + 4) = ra.2.2) :
    ValidBVP1 outBs := by
  have hRootRemapLt : (remap.getD outRoot 0#64).toNat < live :=
    hRemap.ltLive outRoot hRootLt hRootReach
  have hLivePos : 0 < live := by omega
  have hAtoms : countAtoms outBs (u32At outBs 2) ≠ 0 := by
    rw [hHdr2, countAtoms_congr _ hVars]; exact hCfg.inValid.atoms_ok
  have hRootBool :
      opEq ≤ u32At outBs (nodesOff (u32At outBs 2) (u32At outBs 4) + 5 * u32At outBs 5) := by
    rw [hHdr2, hHdr4, hHdr5, (hNodes outRoot hRootLt hRootReach).1]
    exact (outDag_bool_info hInv hRootLt hRootGet).1
  refine ⟨by omega, by omega, hHdr0, hHdr1, by rw [hHdr3]; exact hLivePos,
    by rw [hHdr3, hHdr5]; exact hRootRemapLt, by rw [hHdr2, hHdr3, hHdr4]; omega,
    hAtoms, ?_, hRootBool⟩
  intro t ht
  rw [hHdr3] at ht
  obtain ⟨i, hi, hri, hti⟩ := hRemap.surj t ht
  have hWf := hInv.nodeWf i hi
  have hCl := hClosed i (Nat.zero_le _) hi hri
  have hNi := hNodes i hi hri
  rw [hti] at hNi
  obtain ⟨hop_e, hw_e, ha_e, hb_e, hc_e⟩ := hNi
  rw [hHdr2, hHdr4]
  unfold validNodeAt; dsimp only
  rw [hop_e, hw_e, ha_e, hb_e, hc_e]
  have hop_lt := hWf.1
  have hChildEq : ∀ c < i, reach.getD c 0#64 ≠ 0#64 →
      (remap.getD c 0#64).toNat < t ∧
      u32At outBs (nodesOff (u32At cfg.inBs 2) s.nc + 5 * (remap.getD c 0#64).toNat) =
        ndW s.outNd (5 * c) ∧
      u32At outBs (nodesOff (u32At cfg.inBs 2) s.nc + 5 * (remap.getD c 0#64).toNat + 1) =
        ndW s.outNd (5 * c + 1) := by
    intro c hc hrc
    have hlt := hRemap.strictMono c i hc hi hrc hri
    rw [hti] at hlt
    have hNc := hNodes c (Nat.lt_trans hc hi) hrc
    exact ⟨hlt, hNc.1, hNc.2.1⟩
  have hnotge : ¬ (ndW s.outNd (5 * i) ≥ 32) := by omega
  simp only [hnotge, ↓reduceIte]
  have hopCases : ndW s.outNd (5 * i) = 0 ∨ ndW s.outNd (5 * i) = 1 ∨
      ndW s.outNd (5 * i) = 2 ∨ (3 ≤ ndW s.outNd (5 * i) ∧ ndW s.outNd (5 * i) ≤ 9) ∨
      (10 ≤ ndW s.outNd (5 * i) ∧ ndW s.outNd (5 * i) ≤ 16) ∨
      ndW s.outNd (5 * i) = 17 ∨ ndW s.outNd (5 * i) = 18 ∨
      (19 ≤ ndW s.outNd (5 * i) ∧ ndW s.outNd (5 * i) ≤ 21) ∨
      (22 ≤ ndW s.outNd (5 * i) ∧ ndW s.outNd (5 * i) ≤ 23) ∨
      ndW s.outNd (5 * i) = 24 ∨ ndW s.outNd (5 * i) = 25 ∨
      ndW s.outNd (5 * i) = 26 ∨
      (27 ≤ ndW s.outNd (5 * i) ∧ ndW s.outNd (5 * i) ≤ 30) ∨
      ndW s.outNd (5 * i) = 31 := by omega
  rcases hopCases with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have ⟨h1, h2⟩ := hWf.2.1 h
    have hv := hVars (2 * ndW s.outNd (5 * i + 2) + 1) (by omega)
    rw [h, remapArg_zero _ 0 _ _ _ (.inl rfl)]
    unfold opVar; simp only [beq_self_eq_true, ↓reduceIte]
    have hnotg : ¬ (ndW s.outNd (5 * i + 2) ≥ u32At cfg.inBs 2) := by omega
    simp only [hnotg, ↓reduceIte, beq_iff_eq]
    rw [show 8 + 2 * ndW s.outNd (5 * i + 2) + 1 = 8 + (2 * ndW s.outNd (5 * i + 2) + 1) by omega,
      hv, show 8 + (2 * ndW s.outNd (5 * i + 2) + 1) = 8 + 2 * ndW s.outNd (5 * i + 2) + 1 by omega]
    exact h2
  · have hc := hWf.2.2.1 h
    rw [h, remapArg_zero _ 1 _ _ _ (.inr (.inl rfl))]
    simp only [opVar, opConst, show (1 == 0) = false from rfl, Bool.false_eq_true, beq_self_eq_true,
      ↓reduceIte]
    by_cases hpos : (ndW s.outNd (5 * i + 1) + 31) / 32 > 0
    · simp only [hpos, ↓reduceIte, decide_eq_true_eq]; exact hc hpos
    · simp only [hpos, ↓reduceIte]
  · have ⟨hb_lt, htb⟩ := hWf.2.2.2.1 h
    have hrb := hCl.1 h
    obtain ⟨hlt, hopb, _⟩ := hChildEq _ hb_lt hrb
    rw [h, remapArg_extract]
    simp only [opVar, opConst, opExtract, opEq] at htb ⊢
    have hlt' : ¬ ((remap.getD (ndW s.outNd (5 * i + 3)) 0#64).toNat ≥ t) := by omega
    grind
  · have ⟨ha_lt, hb_lt, hta, htb, hwa, hwb⟩ := hWf.2.2.2.2.1 h
    have ⟨hra, hrb⟩ := hCl.2.1 (.inl h)
    obtain ⟨hlta, hopa, hwa'⟩ := hChildEq _ ha_lt hra
    obtain ⟨hltb, hopb, hwb'⟩ := hChildEq _ hb_lt hrb
    rw [remapArg_bin _ _ _ _ _ (.inl h)]
    simp only [opVar, opConst, opExtract, opUmod, opEq] at hta htb ⊢
    have h0 : ¬ (ndW s.outNd (5 * i) == 0) = true := by simp; omega
    have h1 : ¬ (ndW s.outNd (5 * i) == 1) = true := by simp; omega
    have h2 : ¬ (ndW s.outNd (5 * i) == 2) = true := by simp; omega
    simp only [h0, h1, h2, h.2, ↓reduceIte,
      show ¬ ((remap.getD (ndW s.outNd (5 * i + 2)) 0#64).toNat ≥ t) by omega,
      show ¬ ((remap.getD (ndW s.outNd (5 * i + 3)) 0#64).toNat ≥ t) by omega,
      decide_false, Bool.or_self, Bool.false_eq_true, hopa, hopb, hwa', hwb', hta, htb, hwa, hwb,
      and_self, decide_true]
  · have ⟨ha_lt, hta, hwa⟩ := hWf.2.2.2.2.2.1 h
    have hra := hCl.2.2.1 (.inl h)
    obtain ⟨hlta, hopa, hwa'⟩ := hChildEq _ ha_lt hra
    rw [remapArg_un _ _ _ _ _ (.inl h)]
    simp only [opVar, opConst, opExtract, opUmod, opCpop, opEq] at hta ⊢
    have h0 : ¬ (ndW s.outNd (5 * i) == 0) = true := by simp; omega
    have h1 : ¬ (ndW s.outNd (5 * i) == 1) = true := by simp; omega
    have h2 : ¬ (ndW s.outNd (5 * i) == 2) = true := by simp; omega
    have hn1 : ¬ (ndW s.outNd (5 * i) ≤ 9) := by omega
    simp only [h0, h1, h2, hn1, h.2, ↓reduceIte,
      show ¬ ((remap.getD (ndW s.outNd (5 * i + 2)) 0#64).toNat ≥ t) by omega,
      hopa, hwa', hta, hwa, and_self, decide_true]; try grind
  · have ⟨ha_lt, hb_lt, hta, htb, hsum⟩ := hWf.2.2.2.2.2.2.1 h
    have ⟨hra, hrb⟩ := hCl.2.1 (.inr (.inl h))
    obtain ⟨hlta, hopa, hwa'⟩ := hChildEq _ ha_lt hra
    obtain ⟨hltb, hopb, hwb'⟩ := hChildEq _ hb_lt hrb
    rw [h, remapArg_bin _ 17 _ _ _ (.inr (.inl rfl))]
    simp only [opVar, opConst, opExtract, opUmod, opCpop, opAppend, opEq] at hta htb ⊢
    have ha' : ¬ ((remap.getD (ndW s.outNd (5 * i + 2)) 0#64).toNat ≥ t) := by omega
    have hb' : ¬ ((remap.getD (ndW s.outNd (5 * i + 3)) 0#64).toNat ≥ t) := by omega
    grind
  · have ⟨ha_lt, hta, hmul⟩ := hWf.2.2.2.2.2.2.2.1 h
    have hra := hCl.2.2.1 (.inr (.inl h))
    obtain ⟨hlta, hopa, hwa'⟩ := hChildEq _ ha_lt hra
    rw [h, remapArg_un _ 18 _ _ _ (.inr (.inl rfl))]
    simp only [opVar, opConst, opExtract, opUmod, opCpop, opAppend, opReplicate, opEq] at hta ⊢
    have ha' : ¬ ((remap.getD (ndW s.outNd (5 * i + 2)) 0#64).toNat ≥ t) := by omega
    grind
  · have ⟨ha_lt, hb_lt, hta, htb, hwa⟩ := hWf.2.2.2.2.2.2.2.2.1 h
    have ⟨hra, hrb⟩ := hCl.2.1 (.inr (.inr (.inl (by unfold opShl opUlt at *; omega))))
    obtain ⟨hlta, hopa, hwa'⟩ := hChildEq _ ha_lt hra
    obtain ⟨hltb, hopb, _⟩ := hChildEq _ hb_lt hrb
    rw [remapArg_bin _ _ _ _ _ (.inr (.inr (.inl (by omega))))]
    simp only [opVar, opConst, opExtract, opUmod, opCpop, opAppend, opReplicate,
      opAshr, opEq] at hta htb ⊢
    have h0 : ¬ (ndW s.outNd (5 * i) == 0) = true := by simp; omega
    have h1 : ¬ (ndW s.outNd (5 * i) == 1) = true := by simp; omega
    have h2 : ¬ (ndW s.outNd (5 * i) == 2) = true := by simp; omega
    have h17 : ¬ (ndW s.outNd (5 * i) == 17) = true := by simp; omega
    have h18 : ¬ (ndW s.outNd (5 * i) == 18) = true := by simp; omega
    simp only [h0, h1, h2, h17, h18,
      show ¬ (ndW s.outNd (5 * i) ≤ 9) by omega, show ¬ (ndW s.outNd (5 * i) ≤ 16) by omega,
      h.2, ↓reduceIte,
      show ¬ ((remap.getD (ndW s.outNd (5 * i + 2)) 0#64).toNat ≥ t) by omega,
      show ¬ ((remap.getD (ndW s.outNd (5 * i + 3)) 0#64).toNat ≥ t) by omega,
      decide_false, Bool.or_self, Bool.false_eq_true, hopa, hopb, hwa', hta, htb, hwa,
      and_self, decide_true]
  · have hw1 := hWf.2.2.2.2.2.2.2.2.2.1 (by unfold opEq; omega)
    have ⟨ha_lt, hb_lt, hta, htb, hweq⟩ := hWf.2.2.2.2.2.2.2.2.2.2.1 h
    have ⟨hra, hrb⟩ := hCl.2.1 (.inr (.inr (.inl (by unfold opShl opUlt at *; omega))))
    obtain ⟨hlta, hopa, hwa'⟩ := hChildEq _ ha_lt hra
    obtain ⟨hltb, hopb, hwb'⟩ := hChildEq _ hb_lt hrb
    rw [remapArg_bin _ _ _ _ _ (.inr (.inr (.inl (by omega))))]
    simp only [opVar, opConst, opExtract, opUmod, opCpop, opAppend, opReplicate,
      opAshr, opUlt, opEq] at hta htb ⊢
    have h0 : ¬ (ndW s.outNd (5 * i) == 0) = true := by simp; omega
    have h1 : ¬ (ndW s.outNd (5 * i) == 1) = true := by simp; omega
    have h2 : ¬ (ndW s.outNd (5 * i) == 2) = true := by simp; omega
    have h17 : ¬ (ndW s.outNd (5 * i) == 17) = true := by simp; omega
    have h18 : ¬ (ndW s.outNd (5 * i) == 18) = true := by simp; omega
    simp only [h0, h1, h2, h17, h18, hw1,
      show ¬ (ndW s.outNd (5 * i) ≤ 9) by omega, show ¬ (ndW s.outNd (5 * i) ≤ 16) by omega,
      show ¬ (ndW s.outNd (5 * i) ≤ 21) by omega, ne_eq, not_true_eq_false, h.2, ↓reduceIte,
      show ¬ ((remap.getD (ndW s.outNd (5 * i + 2)) 0#64).toNat ≥ t) by omega,
      show ¬ ((remap.getD (ndW s.outNd (5 * i + 3)) 0#64).toNat ≥ t) by omega,
      decide_false, Bool.or_self, Bool.false_eq_true, hopa, hopb, hwa', hwb', hta, htb, hweq,
      and_self, decide_true]
  · have hw1 := hWf.2.2.2.2.2.2.2.2.2.1 (by unfold opEq; omega)
    have ⟨ha_lt, hta⟩ := hWf.2.2.2.2.2.2.2.2.2.2.2.1 h
    have hra := hCl.2.2.1 (.inr (.inr (.inl h)))
    obtain ⟨hlta, hopa, _⟩ := hChildEq _ ha_lt hra
    rw [h, remapArg_un _ 24 _ _ _ (.inr (.inr (.inl rfl)))]
    simp only [opVar, opConst, opExtract, opUmod, opCpop, opAppend, opReplicate,
      opAshr, opUlt, opGetLsbD, opEq] at hta ⊢
    have ha' : ¬ ((remap.getD (ndW s.outNd (5 * i + 2)) 0#64).toNat ≥ t) := by omega
    grind
  · have hw1 := hWf.2.2.2.2.2.2.2.2.2.1 (by unfold opEq; omega)
    have ha2 := hWf.2.2.2.2.2.2.2.2.2.2.2.2.1 h
    rw [h, remapArg_zero _ 25 _ _ _ (.inr (.inr rfl))]
    simp only [opVar, opConst, opExtract, opUmod, opCpop, opAppend, opReplicate,
      opAshr, opUlt, opGetLsbD, opBConst]
    grind
  · have hw1 := hWf.2.2.2.2.2.2.2.2.2.1 (by unfold opEq; omega)
    have ⟨ha_lt, hta⟩ := hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h
    have hra := hCl.2.2.1 (.inr (.inr (.inr h)))
    obtain ⟨hlta, hopa, _⟩ := hChildEq _ ha_lt hra
    rw [h, remapArg_un _ 26 _ _ _ (.inr (.inr (.inr rfl)))]
    simp only [opVar, opConst, opExtract, opUmod, opCpop, opAppend, opReplicate,
      opAshr, opUlt, opGetLsbD, opBConst, opBNot, opEq] at hta ⊢
    have ha' : ¬ ((remap.getD (ndW s.outNd (5 * i + 2)) 0#64).toNat ≥ t) := by omega
    grind
  · have hw1 := hWf.2.2.2.2.2.2.2.2.2.1 (by unfold opEq; omega)
    have ⟨ha_lt, hb_lt, hta, htb⟩ := hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h
    have ⟨hra, hrb⟩ := hCl.2.1 (.inr (.inr (.inr h)))
    obtain ⟨hlta, hopa, _⟩ := hChildEq _ ha_lt hra
    obtain ⟨hltb, hopb, _⟩ := hChildEq _ hb_lt hrb
    rw [remapArg_bin _ _ _ _ _ (.inr (.inr (.inr h)))]
    simp only [opVar, opConst, opExtract, opUmod, opCpop, opAppend, opReplicate,
      opAshr, opUlt, opGetLsbD, opBConst, opBNot, opGateOr, opEq] at hta htb ⊢
    have h0 : ¬ (ndW s.outNd (5 * i) == 0) = true := by simp; omega
    have h1 : ¬ (ndW s.outNd (5 * i) == 1) = true := by simp; omega
    have h2 : ¬ (ndW s.outNd (5 * i) == 2) = true := by simp; omega
    have h17 : ¬ (ndW s.outNd (5 * i) == 17) = true := by simp; omega
    have h18 : ¬ (ndW s.outNd (5 * i) == 18) = true := by simp; omega
    have h24 : ¬ (ndW s.outNd (5 * i) == 24) = true := by simp; omega
    have h25 : ¬ (ndW s.outNd (5 * i) == 25) = true := by simp; omega
    have h26 : ¬ (ndW s.outNd (5 * i) == 26) = true := by simp; omega
    simp only [h0, h1, h2, h17, h18, h24, h25, h26, hw1,
      show ¬ (ndW s.outNd (5 * i) ≤ 9) by omega, show ¬ (ndW s.outNd (5 * i) ≤ 16) by omega,
      show ¬ (ndW s.outNd (5 * i) ≤ 21) by omega, show ¬ (ndW s.outNd (5 * i) ≤ 23) by omega,
      ne_eq, not_true_eq_false, h.2, ↓reduceIte,
      show ¬ ((remap.getD (ndW s.outNd (5 * i + 2)) 0#64).toNat ≥ t) by omega,
      show ¬ ((remap.getD (ndW s.outNd (5 * i + 3)) 0#64).toNat ≥ t) by omega,
      decide_false, Bool.or_self, Bool.false_eq_true, hopa, hopb, hta, htb, and_self, decide_true]
  · have hw1 := hWf.2.2.2.2.2.2.2.2.2.1 (by unfold opEq; omega)
    have ⟨ha_lt, hb_lt, hc_lt, hta, htb, htc⟩ := hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h
    have ⟨hra, hrb, hrc⟩ := hCl.2.2.2 h
    obtain ⟨hlta, hopa, _⟩ := hChildEq _ ha_lt hra
    obtain ⟨hltb, hopb, _⟩ := hChildEq _ hb_lt hrb
    obtain ⟨hltc, hopc, _⟩ := hChildEq _ hc_lt hrc
    rw [h, remapArg_ite]
    simp only [opVar, opConst, opExtract, opUmod, opCpop, opAppend, opReplicate,
      opAshr, opUlt, opGetLsbD, opBConst, opBNot, opGateOr, opEq] at hta htb htc ⊢
    have ha' : ¬ ((remap.getD (ndW s.outNd (5 * i + 2)) 0#64).toNat ≥ t) := by omega
    have hb' : ¬ ((remap.getD (ndW s.outNd (5 * i + 3)) 0#64).toNat ≥ t) := by omega
    have hc' : ¬ ((remap.getD (ndW s.outNd (5 * i + 4)) 0#64).toNat ≥ t) := by omega
    grind

/-- Strong induction showing every reachable DAG node decodes identically after DCE remapping. -/
theorem dce_parse_equiv {cfg : RwCfg} {s : RwState}
    {reach remap : List (BitVec 64)} {live : Nat} {outBs : List UInt8}
    {outVars : BinTree VarEntry} {outCw : BinTree Nat} {outNodes : BinTree ProgNode}
    {outProg : BVLogicalExpr}
    (hCfg : RwCfgWf cfg) (hInv : OutDagInv cfg s)
    (hClosed : ReachClosed s reach 0)
    (hRemap : RemapInv reach remap s.nn live)
    (hParsed : ParsedBVP1 outBs outVars outCw outNodes outProg)
    (hHdr2 : u32At outBs 2 = u32At cfg.inBs 2) (hHdr3 : u32At outBs 3 = live)
    (hHdr4 : u32At outBs 4 = s.nc)
    (hVars : ∀ k < 2 * u32At cfg.inBs 2, u32At outBs (8 + k) = u32At cfg.inBs (8 + k))
    (hCws : ∀ k < s.nc,
      u32At outBs (cwordsOff (u32At cfg.inBs 2) + k) = (s.outCw.getD k 0#32).toNat)
    (hNodes : ∀ i < s.nn, reach.getD i 0#64 ≠ 0#64 →
      let db := nodesOff (u32At cfg.inBs 2) s.nc + 5 * (remap.getD i 0#64).toNat
      let op := ndW s.outNd (5 * i)
      let w := ndW s.outNd (5 * i + 1)
      let ra := remapArg remap op (ndW s.outNd (5 * i + 2))
        (ndW s.outNd (5 * i + 3)) (ndW s.outNd (5 * i + 4))
      u32At outBs db = op ∧ u32At outBs (db + 1) = w ∧
      u32At outBs (db + 2) = ra.1 ∧ u32At outBs (db + 3) = ra.2.1 ∧ u32At outBs (db + 4) = ra.2.2) :
    ∀ i < s.nn, reach.getD i 0#64 ≠ 0#64 →
      outNodes.get? (remap.getD i 0#64).toNat = s.ndMap.get? i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi hri
    have ht_lt : (remap.getD i 0#64).toNat < u32At outBs 3 := by
      rw [hHdr3]; exact hRemap.ltLive i hi hri
    obtain ⟨ndOut, hndOut, hdecOut, _, _⟩ := hParsed.nodes_step _ ht_lt
    obtain ⟨ndS, hndS, hdecS, _, _⟩ := hInv.nodeDec i hi
    have hWf := hInv.nodeWf i hi
    have hCl := hClosed i (Nat.zero_le _) hi hri
    have ⟨hop_e, hw_e, ha_e, hb_e, hc_e⟩ := hNodes i hi hri
    rw [hHdr2, hHdr4, hop_e, hw_e, ha_e, hb_e, hc_e] at hdecOut
    rw [hndOut, hndS]
    suffices hEq : some ndOut = some ndS by exact hEq
    rw [← hdecOut, ← hdecS]
    have hop_lt := hWf.1
    have hC : ∀ c < i, reach.getD c 0#64 ≠ 0#64 →
        outNodes.get? (remap.getD c 0#64).toNat = s.ndMap.get? c := fun c hc hrc =>
      ih c hc (Nat.lt_trans hc hi) hrc
    have h32 : ndW s.outNd (5 * i) = 0 ∨ ndW s.outNd (5 * i) = 1 ∨ ndW s.outNd (5 * i) = 2 ∨
        ndW s.outNd (5 * i) = 3 ∨ ndW s.outNd (5 * i) = 4 ∨ ndW s.outNd (5 * i) = 5 ∨
        ndW s.outNd (5 * i) = 6 ∨ ndW s.outNd (5 * i) = 7 ∨ ndW s.outNd (5 * i) = 8 ∨
        ndW s.outNd (5 * i) = 9 ∨ ndW s.outNd (5 * i) = 10 ∨ ndW s.outNd (5 * i) = 11 ∨
        ndW s.outNd (5 * i) = 12 ∨ ndW s.outNd (5 * i) = 13 ∨ ndW s.outNd (5 * i) = 14 ∨
        ndW s.outNd (5 * i) = 15 ∨ ndW s.outNd (5 * i) = 16 ∨ ndW s.outNd (5 * i) = 17 ∨
        ndW s.outNd (5 * i) = 18 ∨ ndW s.outNd (5 * i) = 19 ∨ ndW s.outNd (5 * i) = 20 ∨
        ndW s.outNd (5 * i) = 21 ∨ ndW s.outNd (5 * i) = 22 ∨ ndW s.outNd (5 * i) = 23 ∨
        ndW s.outNd (5 * i) = 24 ∨ ndW s.outNd (5 * i) = 25 ∨ ndW s.outNd (5 * i) = 26 ∨
        ndW s.outNd (5 * i) = 27 ∨ ndW s.outNd (5 * i) = 28 ∨ ndW s.outNd (5 * i) = 29 ∨
        ndW s.outNd (5 * i) = 30 ∨ ndW s.outNd (5 * i) = 31 := by omega
    rcases h32 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · have ⟨ha_lt, _⟩ := hWf.2.1 h
      rw [h, remapArg_zero _ 0 _ _ _ (.inl rfl), decodeNode_0, decodeNode_0]
      have hv1 := hParsed.vars_get (ndW s.outNd (5 * i + 2)) (by rw [hHdr2]; exact ha_lt)
      have hv2 := hCfg.varsGet (ndW s.outNd (5 * i + 2)) ha_lt
      have he1 := hVars (2 * ndW s.outNd (5 * i + 2)) (by omega)
      have he2 := hVars (2 * ndW s.outNd (5 * i + 2) + 1) (by omega)
      rw [show 8 + 2 * ndW s.outNd (5 * i + 2) + 1 =
        8 + (2 * ndW s.outNd (5 * i + 2) + 1) by omega] at hv1
      rw [he1, he2] at hv1
      rw [show 8 + (2 * ndW s.outNd (5 * i + 2) + 1) =
        8 + 2 * ndW s.outNd (5 * i + 2) + 1 by omega] at hv1
      rw [hv1, hv2]
    · have hcw := hWf.2.2.1 h
      rw [h, remapArg_zero _ 1 _ _ _ (.inr (.inl rfl)), decodeNode_1, decodeNode_1]
      have hcg : readConstNatAux outCw (ndW s.outNd (5 * i + 2))
            ((ndW s.outNd (5 * i + 1) + 31) / 32) 0 =
          readConstNatAux s.cwMap (ndW s.outNd (5 * i + 2))
            ((ndW s.outNd (5 * i + 1) + 31) / 32) 0 := by
        apply readConstNatAux_congr; intro k hk
        have ⟨h1, h2⟩ := hcw (by omega)
        rw [hParsed.cwords_get (ndW s.outNd (5 * i + 2) + k) (by rw [hHdr4]; omega),
          hHdr2, hCws _ (by omega), hInv.cwGet _ (by omega)]
      rw [hcg]
    · have ⟨hb_lt, _⟩ := hWf.2.2.2.1 h
      rw [h, remapArg_extract, decodeNode_2, decodeNode_2, hC _ hb_lt (hCl.1 h)]
    · have ⟨ha, hb, _, _, _, _⟩ := hWf.2.2.2.2.1 (by rw [h]; decide)
      have ⟨ra, rb⟩ := hCl.2.1 (.inl (by rw [h]; decide))
      rw [h, remapArg_bin _ 3 _ _ _ (.inl (by decide)), decodeNode_3, decodeNode_3]
      unfold mkBvBin; rw [hC _ ha ra, hC _ hb rb]
    · have ⟨ha, hb, _, _, _, _⟩ := hWf.2.2.2.2.1 (by rw [h]; decide)
      have ⟨ra, rb⟩ := hCl.2.1 (.inl (by rw [h]; decide))
      rw [h, remapArg_bin _ 4 _ _ _ (.inl (by decide)), decodeNode_4, decodeNode_4]
      unfold mkBvBin; rw [hC _ ha ra, hC _ hb rb]
    · have ⟨ha, hb, _, _, _, _⟩ := hWf.2.2.2.2.1 (by rw [h]; decide)
      have ⟨ra, rb⟩ := hCl.2.1 (.inl (by rw [h]; decide))
      rw [h, remapArg_bin _ 5 _ _ _ (.inl (by decide)), decodeNode_5, decodeNode_5]
      unfold mkBvBin; rw [hC _ ha ra, hC _ hb rb]
    · have ⟨ha, hb, _, _, _, _⟩ := hWf.2.2.2.2.1 (by rw [h]; decide)
      have ⟨ra, rb⟩ := hCl.2.1 (.inl (by rw [h]; decide))
      rw [h, remapArg_bin _ 6 _ _ _ (.inl (by decide)), decodeNode_6, decodeNode_6]
      unfold mkBvBin; rw [hC _ ha ra, hC _ hb rb]
    · have ⟨ha, hb, _, _, _, _⟩ := hWf.2.2.2.2.1 (by rw [h]; decide)
      have ⟨ra, rb⟩ := hCl.2.1 (.inl (by rw [h]; decide))
      rw [h, remapArg_bin _ 7 _ _ _ (.inl (by decide)), decodeNode_7, decodeNode_7]
      unfold mkBvBin; rw [hC _ ha ra, hC _ hb rb]
    · have ⟨ha, hb, _, _, _, _⟩ := hWf.2.2.2.2.1 (by rw [h]; decide)
      have ⟨ra, rb⟩ := hCl.2.1 (.inl (by rw [h]; decide))
      rw [h, remapArg_bin _ 8 _ _ _ (.inl (by decide)), decodeNode_8, decodeNode_8]
      unfold mkBvBin; rw [hC _ ha ra, hC _ hb rb]
    · have ⟨ha, hb, _, _, _, _⟩ := hWf.2.2.2.2.1 (by rw [h]; decide)
      have ⟨ra, rb⟩ := hCl.2.1 (.inl (by rw [h]; decide))
      rw [h, remapArg_bin _ 9 _ _ _ (.inl (by decide)), decodeNode_9, decodeNode_9]
      unfold mkBvBin; rw [hC _ ha ra, hC _ hb rb]
    · have ⟨ha_lt, _, _⟩ := hWf.2.2.2.2.2.1 (by rw [h]; decide)
      rw [h, remapArg_un _ 10 _ _ _ (.inl (by decide)), decodeNode_10, decodeNode_10]
      unfold mkBvUn; rw [hC _ ha_lt (hCl.2.2.1 (.inl (by rw [h]; decide)))]
    · have ⟨ha_lt, _, _⟩ := hWf.2.2.2.2.2.1 (by rw [h]; decide)
      rw [h, remapArg_un _ 11 _ _ _ (.inl (by decide)), decodeNode_11, decodeNode_11]
      unfold mkBvUn; rw [hC _ ha_lt (hCl.2.2.1 (.inl (by rw [h]; decide)))]
    · have ⟨ha_lt, _, _⟩ := hWf.2.2.2.2.2.1 (by rw [h]; decide)
      rw [h, remapArg_un _ 12 _ _ _ (.inl (by decide)), decodeNode_12, decodeNode_12]
      unfold mkBvUn; rw [hC _ ha_lt (hCl.2.2.1 (.inl (by rw [h]; decide)))]
    · have ⟨ha_lt, _, _⟩ := hWf.2.2.2.2.2.1 (by rw [h]; decide)
      rw [h, remapArg_un _ 13 _ _ _ (.inl (by decide)), decodeNode_13, decodeNode_13]
      unfold mkBvUn; rw [hC _ ha_lt (hCl.2.2.1 (.inl (by rw [h]; decide)))]
    · have ⟨ha_lt, _, _⟩ := hWf.2.2.2.2.2.1 (by rw [h]; decide)
      rw [h, remapArg_un _ 14 _ _ _ (.inl (by decide)), decodeNode_14, decodeNode_14]
      unfold mkBvUn; rw [hC _ ha_lt (hCl.2.2.1 (.inl (by rw [h]; decide)))]
    · have ⟨ha_lt, _, _⟩ := hWf.2.2.2.2.2.1 (by rw [h]; decide)
      rw [h, remapArg_un _ 15 _ _ _ (.inl (by decide)), decodeNode_15, decodeNode_15]
      unfold mkBvUn; rw [hC _ ha_lt (hCl.2.2.1 (.inl (by rw [h]; decide)))]
    · have ⟨ha_lt, _, _⟩ := hWf.2.2.2.2.2.1 (by rw [h]; decide)
      rw [h, remapArg_un _ 16 _ _ _ (.inl (by decide)), decodeNode_16, decodeNode_16]
      unfold mkBvUn; rw [hC _ ha_lt (hCl.2.2.1 (.inl (by rw [h]; decide)))]
    · have ⟨ha_lt, hb_lt, _, _, _⟩ := hWf.2.2.2.2.2.2.1 h
      have ⟨hra, hrb⟩ := hCl.2.1 (.inr (.inl h))
      rw [h, remapArg_bin _ 17 _ _ _ (.inr (.inl rfl)), decodeNode_17, decodeNode_17,
        hC _ ha_lt hra, hC _ hb_lt hrb]
    · have ⟨ha_lt, _, _⟩ := hWf.2.2.2.2.2.2.2.1 h
      have hra := hCl.2.2.1 (.inr (.inl h))
      rw [h, remapArg_un _ 18 _ _ _ (.inr (.inl rfl)), decodeNode_18, decodeNode_18, hC _ ha_lt hra]
    · have ⟨ha_lt, hb_lt, _, _, _⟩ := hWf.2.2.2.2.2.2.2.2.1 (by rw [h]; decide)
      have ⟨hra, hrb⟩ := hCl.2.1 (.inr (.inr (.inl (by rw [h]; decide))))
      rw [h, remapArg_bin _ 19 _ _ _ (.inr (.inr (.inl (by decide)))), decodeNode_19, decodeNode_19,
        hC _ ha_lt hra, hC _ hb_lt hrb]
    · have ⟨ha_lt, hb_lt, _, _, _⟩ := hWf.2.2.2.2.2.2.2.2.1 (by rw [h]; decide)
      have ⟨hra, hrb⟩ := hCl.2.1 (.inr (.inr (.inl (by rw [h]; decide))))
      rw [h, remapArg_bin _ 20 _ _ _ (.inr (.inr (.inl (by decide)))), decodeNode_20, decodeNode_20,
        hC _ ha_lt hra, hC _ hb_lt hrb]
    · have ⟨ha_lt, hb_lt, _, _, _⟩ := hWf.2.2.2.2.2.2.2.2.1 (by rw [h]; decide)
      have ⟨hra, hrb⟩ := hCl.2.1 (.inr (.inr (.inl (by rw [h]; decide))))
      rw [h, remapArg_bin _ 21 _ _ _ (.inr (.inr (.inl (by decide)))), decodeNode_21, decodeNode_21,
        hC _ ha_lt hra, hC _ hb_lt hrb]
    · have ⟨ha_lt, hb_lt, _, _, _⟩ := hWf.2.2.2.2.2.2.2.2.2.2.1 (by rw [h]; decide)
      have ⟨hra, hrb⟩ := hCl.2.1 (.inr (.inr (.inl (by rw [h]; decide))))
      rw [h, remapArg_bin _ 22 _ _ _ (.inr (.inr (.inl (by decide)))), decodeNode_22, decodeNode_22]
      unfold mkPredBin; rw [hC _ ha_lt hra, hC _ hb_lt hrb]
    · have ⟨ha_lt, hb_lt, _, _, _⟩ := hWf.2.2.2.2.2.2.2.2.2.2.1 (by rw [h]; decide)
      have ⟨hra, hrb⟩ := hCl.2.1 (.inr (.inr (.inl (by rw [h]; decide))))
      rw [h, remapArg_bin _ 23 _ _ _ (.inr (.inr (.inl (by decide)))), decodeNode_23, decodeNode_23]
      unfold mkPredBin; rw [hC _ ha_lt hra, hC _ hb_lt hrb]
    · have ⟨ha_lt, _⟩ := hWf.2.2.2.2.2.2.2.2.2.2.2.1 h
      have hra := hCl.2.2.1 (.inr (.inr (.inl h)))
      rw [h, remapArg_un _ 24 _ _ _ (.inr (.inr (.inl rfl))), decodeNode_24, decodeNode_24,
        hC _ ha_lt hra]
    · rw [h, remapArg_zero _ 25 _ _ _ (.inr (.inr rfl)), decodeNode_25, decodeNode_25]
    · have ⟨ha_lt, _⟩ := hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h
      have hra := hCl.2.2.1 (.inr (.inr (.inr h)))
      rw [h, remapArg_un _ 26 _ _ _ (.inr (.inr (.inr rfl))), decodeNode_26, decodeNode_26,
        hC _ ha_lt hra]
    · have ⟨ha, hb, _, _⟩ := hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [h]; decide)
      have ⟨ra, rb⟩ := hCl.2.1 (.inr (.inr (.inr (by rw [h]; decide))))
      rw [h, remapArg_bin _ 27 _ _ _ (.inr (.inr (.inr (by decide)))), decodeNode_27, decodeNode_27]
      unfold mkGateNode; rw [hC _ ha ra, hC _ hb rb]
    · have ⟨ha, hb, _, _⟩ := hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [h]; decide)
      have ⟨ra, rb⟩ := hCl.2.1 (.inr (.inr (.inr (by rw [h]; decide))))
      rw [h, remapArg_bin _ 28 _ _ _ (.inr (.inr (.inr (by decide)))), decodeNode_28, decodeNode_28]
      unfold mkGateNode; rw [hC _ ha ra, hC _ hb rb]
    · have ⟨ha, hb, _, _⟩ := hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [h]; decide)
      have ⟨ra, rb⟩ := hCl.2.1 (.inr (.inr (.inr (by rw [h]; decide))))
      rw [h, remapArg_bin _ 29 _ _ _ (.inr (.inr (.inr (by decide)))), decodeNode_29, decodeNode_29]
      unfold mkGateNode; rw [hC _ ha ra, hC _ hb rb]
    · have ⟨ha, hb, _, _⟩ := hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [h]; decide)
      have ⟨ra, rb⟩ := hCl.2.1 (.inr (.inr (.inr (by rw [h]; decide))))
      rw [h, remapArg_bin _ 30 _ _ _ (.inr (.inr (.inr (by decide)))), decodeNode_30, decodeNode_30]
      unfold mkGateNode; rw [hC _ ha ra, hC _ hb rb]
    · have ⟨ha_lt, hb_lt, hc_lt, _, _, _⟩ := hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h
      have ⟨hra, hrb, hrc⟩ := hCl.2.2.2 h
      rw [h, remapArg_ite, decodeNode_31, decodeNode_31,
        hC _ ha_lt hra, hC _ hb_lt hrb, hC _ hc_lt hrc]

theorem reachClosed_mono {s : RwState} {reach reach' : List (BitVec 64)} {lo : Nat}
    (hCl : ReachClosed s reach lo)
    (hMono : ∀ k, reach.getD k 0#64 ≠ 0#64 → reach'.getD k 0#64 ≠ 0#64)
    (hAgree : ∀ k, lo ≤ k → k < s.nn → reach'.getD k 0#64 = reach.getD k 0#64) :
    ReachClosed s reach' lo := fun j hlo hj hr' => by
  rw [hAgree j hlo hj] at hr'
  have ⟨h1, h2, h3, h4⟩ := hCl j hlo hj hr'
  exact ⟨fun h => hMono _ (h1 h),
    fun h => ⟨hMono _ (h2 h).1, hMono _ (h2 h).2⟩,
    fun h => hMono _ (h3 h),
    fun h => ⟨hMono _ (h4 h).1, hMono _ (h4 h).2.1, hMono _ (h4 h).2.2⟩⟩

end

end LeanQbe.T.Examples.Bitblast.Rewrite
