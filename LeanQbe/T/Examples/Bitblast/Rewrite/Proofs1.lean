/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Rewrite.Program
public import LeanQbe.T.Examples.Bitblast.Rewrite.Spec
public import LeanQbe.T.Examples.Bitblast.PropSls.Spec
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.Bvp1
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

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
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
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

end LeanQbe.T.Examples.Bitblast.Rewrite
