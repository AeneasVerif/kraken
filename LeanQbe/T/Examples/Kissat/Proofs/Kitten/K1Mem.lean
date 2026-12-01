/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Base
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared `KittenLayout` / `KittenSub` / `kittenMem` & Serialization Helpers (`Proofs.Kitten.K1Mem`)

Pure `FullMem`-free slab serialization, `wlink` interleaving, `i8`↔`i32` array bridge,
scratch splitting/joining, and pointer arithmetic helpers (`0` `Proof.*` imports,
`0` `public section`, `set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-! ## 1. `KittenLayout` / `KittenSub` Bounds & `kittenSubOf` -/

public theorem kittenMaxVars_bounds {cap : Nat} (hge : kittenMinScr ≤ cap) :
    512 ≤ kittenMaxVars cap ∧ kittenMaxVars cap ≤ 8192 ∧
    1280 + 2 * kittenMaxVars cap + 32 + 38 * kittenMaxVars cap + 2560 ≤ cap ∧
    2560 ≤ cap - (1280 + 2 * kittenMaxVars cap + 32 + 38 * kittenMaxVars cap) := by
  have h1 : ¬ cap < kittenMinScr := Nat.not_lt.mpr hge
  unfold kittenMaxVars kittenMaxVCap; simp only [h1, ↓reduceIte]; split
  · unfold kittenMinScr at hge; refine ⟨by decide, by decide, ?_, ?_⟩ <;> omega
  · unfold kittenMinScr at hge
    have hdiv : ((cap - 1312) / 45) / 64 * 64 ≤ (cap - 1312) / 45 :=
      Nat.div_mul_le_self ((cap - 1312) / 45) 64
    have h45 : (cap - 1312) / 45 * 45 ≤ cap - 1312 := Nat.div_mul_le_self (cap - 1312) 45
    omega

public theorem kittenMaxVars_even {cap : Nat} (hge : kittenMinScr ≤ cap) :
    kittenMaxVars cap % 2 = 0 := by
  have h1 : ¬ cap < kittenMinScr := Nat.not_lt.mpr hge
  unfold kittenMaxVars kittenMaxVCap; simp only [h1, ↓reduceIte]; split
  · decide
  · omega

public theorem kittenLayoutOfCap_valid {cap : Nat} (hge : kittenMinScr ≤ cap)
    (hlt : cap < dimacsBound) : (kittenLayoutOfCap cap).Valid := by
  have hb := kittenMaxVars_bounds hge
  have hev := kittenMaxVars_even hge
  unfold dimacsBound at hlt
  refine ⟨hb.1, hb.2.1, hb.2.2.2, ?_, hev, ?_⟩
  · unfold kittenLayoutOfCap dimacsBound; dsimp only; omega
  · unfold kittenLayoutOfCap dimacsBound; dsimp only; omega

public theorem kittenLayoutOfCap_scrLen {cap : Nat} (hge : kittenMinScr ≤ cap) :
    (kittenLayoutOfCap cap).scrLen = cap := by
  unfold KittenLayout.scrLen KittenLayout.k6Base KittenLayout.k6Fixed kittenLayoutOfCap
  have hb := (kittenMaxVars_bounds hge).2.2.1; dsimp only; omega

public theorem kittenLayout_scr_lt {L : KittenLayout} (h : L.Valid) :
    L.scrLen < dimacsBound := by
  unfold KittenLayout.scrLen KittenLayout.k6Base KittenLayout.k6Fixed
  have := h.2.2.2.2.2; omega

public theorem kittenSub_effV_bounds {E : KittenSub} (h : E.Valid) :
    256 ≤ E.effV ∧ E.effV ≤ 8192 ∧ E.effV % 2 = 0 :=
  ⟨h.2.1, Nat.le_trans h.2.2.1 h.1.2.1, h.2.2.2⟩

public theorem kittenSub_maxCl_bounds {E : KittenSub} (h : E.Valid) :
    2048 ≤ E.maxCl ∧ E.maxCl ≤ 32768 := by
  rcases h with ⟨⟨h1, h2, _, _, _, _⟩, he1, he2, _⟩
  unfold KittenSub.maxCl; omega

public theorem kittenSub_effFixed_lt_k6Fixed {E : KittenSub} (h : E.Valid) :
    E.effFixed < E.cap.k6Fixed := by
  rcases h with ⟨⟨h1, h2, _, _, _, _⟩, he1, he2, _⟩
  unfold KittenSub.effFixed KittenSub.maxCl KittenLayout.k6Fixed; omega

public theorem kittenSub_slabLen_eq {E : KittenSub} (h : E.Valid) :
    E.effFixed + E.acap = E.cap.slabLen := by
  have hlt := kittenSub_effFixed_lt_k6Fixed h
  unfold KittenSub.acap KittenLayout.slabLen; omega

public theorem kittenSub_acap_bounds {E : KittenSub} (h : E.Valid) :
    2560 ≤ E.acap ∧ E.acap < dimacsBound := by
  have hlt := kittenSub_effFixed_lt_k6Fixed h
  have ha := h.1.2.2.1; have hs := h.1.2.2.2.2
  unfold KittenSub.acap KittenLayout.slabLen KittenLayout.k6Fixed dimacsBound at *
  omega

public theorem kittenSub_oArena_eq_effFixed (E : KittenSub) : E.oArena = E.effFixed := by
  unfold KittenSub.oArena KittenSub.oClSz KittenSub.oClOff KittenSub.oWLink KittenSub.effFixed
  omega

public theorem kittenSubOf_cap (L : KittenLayout) (mv : Nat) : (kittenSubOf L mv).cap = L := by
  unfold kittenSubOf; split <;> rfl

public theorem kittenSubOf_effV {L : KittenLayout} {mv : Nat}
    (h : 256 ≤ mv ∧ mv ≤ L.maxV ∧ mv % 2 = 0) : (kittenSubOf L mv).effV = mv := by
  unfold kittenSubOf; rw [ite_eq_left h]

public theorem kittenSubOf_eq {E : KittenSub} (h : E.Valid) :
    kittenSubOf E.cap E.effV = E := by
  cases E; simp only [kittenSubOf, ite_eq_left h.2]

public theorem kittenSubOf_valid {L : KittenLayout} (hL : L.Valid) (mv : Nat) :
    (kittenSubOf L mv).Valid := by
  unfold kittenSubOf; split
  · next h => exact ⟨hL, h⟩
  · have h512 := hL.1
    exact ⟨hL, by dsimp; omega, Nat.le_refl _, hL.2.2.2.2.1⟩

public theorem kittenSub_mv32_toNat {E : KittenSub} (h : E.Valid) :
    E.mv32.toNat = E.effV := by
  have he := kittenSub_effV_bounds h
  unfold KittenSub.mv32; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

public theorem kittenSub_mc32_toNat {E : KittenSub} (h : E.Valid) :
    E.mc32.toNat = E.maxCl := by
  have hc := kittenSub_maxCl_bounds h
  unfold KittenSub.mc32; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

public theorem kittenLayout_mv32_toNat {L : KittenLayout} (h : L.Valid) :
    L.mv32.toNat = L.maxV := by
  have hm := h.2.1
  unfold KittenLayout.mv32; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-! ## 2. Pointer & `BitVec` Helpers -/

public theorem k1_ptr_add (p : BitVec 64) (a b : Nat) :
    (p + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1
  exact BitVec.eq_of_toNat_eq (by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    exact (Nat.add_mod_mod _ _ _).symm ▸ Nat.mod_add_mod _ _ _)

public theorem k1_ptr_add4 (p : BitVec 64) (k1 k2 : Nat) :
    (p + BitVec.ofNat 64 (4 * k1)) + BitVec.ofNat 64 (4 * k2) =
      p + BitVec.ofNat 64 (4 * (k1 + k2)) := by
  rw [k1_ptr_add, show 4 * k1 + 4 * k2 = 4 * (k1 + k2) by omega]

public theorem k1_bv32_lshr_1 (l : BitVec 32) : (l >>> (1 : Nat)).toNat = l.toNat / 2 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem k1_bv32_xor_1 (l : BitVec 32) : (l ^^^ 1#32).toNat = litNeg l.toNat := by
  simp only [BitVec.toNat_xor, show (1#32 : BitVec 32).toNat = 1 from rfl, litNeg]

public theorem k1_bv32_div2_lt {nv : Nat} {l : BitVec 32} (hl : l.toNat < 2 * nv) :
    (l >>> (1 : Nat)).toNat = l.toNat / 2 ∧ (l >>> (1 : Nat)).toNat < nv := by
  have hd := k1_bv32_lshr_1 l
  exact ⟨hd, by omega⟩

public theorem k1_bv32_xor1_lt {nv : Nat} {l : BitVec 32} (hl : l.toNat < 2 * nv) :
    (l ^^^ 1#32).toNat = litNeg l.toNat ∧ (l ^^^ 1#32).toNat < 2 * nv := by
  have hx := k1_bv32_xor_1 l
  have hlt : litNeg l.toNat < 2 * nv := by
    have h := litNeg_eq l.toNat; split at h <;> omega
  exact ⟨hx, by rw [hx]; exact hlt⟩

public theorem k1_nat_xor1_cases (x : Nat) :
    (x % 2 = 0 ∧ x ^^^ 1 = x + 1) ∨ (x % 2 = 1 ∧ x ^^^ 1 = x - 1) := by
  have h := litNeg_eq x
  change x ^^^ 1 = if x % 2 = 0 then x + 1 else x - 1 at h
  by_cases h0 : x % 2 = 0
  · left; exact ⟨h0, by simp [h, h0]⟩
  · right; exact ⟨by omega, by simp [h, h0]⟩

public theorem k1_nat_xor1_xor1 (x : Nat) : (x ^^^ 1) ^^^ 1 = x :=
  litNeg_litNeg x

public theorem k1_u8_of_sw32 {b : BitVec 8} {n : Nat} (hn : n < 256)
    (h : BitVec.setWidth 32 b = BitVec.ofNat 32 n) : b = BitVec.ofNat 8 n := by
  have h1 := congrArg BitVec.toNat h
  have hlt := b.isLt
  exact BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; exact h1)

public theorem k1_u8_ne_of_sw32 {b : BitVec 8} {n : Nat} (hn : n < 256)
    (h : BitVec.setWidth 32 b ≠ BitVec.ofNat 32 n) : b ≠ BitVec.ofNat 8 n :=
  fun heq => h (by rw [heq]; apply BitVec.eq_of_toNat_eq; simp; omega)

public theorem k1_bv32_cid_w0 {nc : Nat} {cid : BitVec 32} (hc : cid.toNat < nc)
    (_hnc : nc ≤ 32768) : (cid <<< 1).toNat = 2 * cid.toNat ∧ (cid <<< 1).toNat < 2 * nc := by
  have h1 : (cid <<< 1).toNat = 2 * cid.toNat := by bv_omega
  exact ⟨h1, by omega⟩

public theorem k1_bv32_cid_w1 {nc : Nat} {cid : BitVec 32} (hc : cid.toNat < nc)
    (_hnc : nc ≤ 32768) :
    ((cid <<< 1) ||| 1#32).toNat = 2 * cid.toNat + 1 ∧ ((cid <<< 1) ||| 1#32).toNat < 2 * nc := by
  have h0 : (cid <<< 1).toNat = 2 * cid.toNat := by bv_omega
  have h1 : ((cid <<< 1) ||| 1#32).toNat = 2 * cid.toNat + 1 := by
    rw [BitVec.toNat_or, show (1#32 : BitVec 32).toNat = 1 from rfl, h0]
    apply Nat.eq_of_testBit_eq; intro i
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ j =>
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      simp [show (2 * cid.toNat + 1) / 2 = cid.toNat by omega]
  exact ⟨h1, by omega⟩

/-! ## 3. `u8`↔`u32` Packing & `wlink` Interleaving Lemmas -/

@[expose] public def kittenPackWord (b0 b1 b2 b3 : BitVec 8) : BitVec 32 :=
  BitVec.ofNat 32 (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat)

@[expose] public def kittenPackU8x4 : List (BitVec 8) → List (BitVec 32)
  | b0 :: b1 :: b2 :: b3 :: rest => kittenPackWord b0 b1 b2 b3 :: kittenPackU8x4 rest
  | _ => []

public theorem kittenPackWord_toNat (b0 b1 b2 b3 : BitVec 8) :
    (kittenPackWord b0 b1 b2 b3).toNat =
      b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat := by
  have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt; have h3 := b3.isLt
  unfold kittenPackWord; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

public theorem kittenPackWord_unpack (w : BitVec 32) :
    kittenPackWord (w.setWidth 8) ((w >>> 8).setWidth 8) ((w >>> 16).setWidth 8)
      ((w >>> 24).setWidth 8) = w := by
  apply BitVec.eq_of_toNat_eq; rw [kittenPackWord_toNat]
  have hw := w.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

public theorem kittenUnpackWord_pack (b0 b1 b2 b3 : BitVec 8) :
    kittenUnpackWord (kittenPackWord b0 b1 b2 b3) = [b0, b1, b2, b3] := by
  have hp := kittenPackWord_toNat b0 b1 b2 b3
  have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt; have h3 := b3.isLt
  unfold kittenUnpackWord
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_toNat_eq
     simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hp]
     omega)

public theorem kittenPackU8x4_length : ∀ (bs : List (BitVec 8)),
    (kittenPackU8x4 bs).length = bs.length / 4
  | [] => rfl
  | [_] => by simp [kittenPackU8x4]
  | [_, _] => by simp [kittenPackU8x4]
  | [_, _, _] => by simp [kittenPackU8x4]
  | _ :: _ :: _ :: _ :: rest => by
    simp only [kittenPackU8x4, List.length_cons, kittenPackU8x4_length rest]; omega

public theorem kittenUnpackU8x4_length : ∀ (ws : List (BitVec 32)),
    (kittenUnpackU8x4 ws).length = 4 * ws.length
  | [] => rfl
  | w :: ws => by
    simp only [kittenUnpackU8x4, kittenUnpackWord, List.length_append, List.length_cons,
      List.length_nil, kittenUnpackU8x4_length ws]; omega

public theorem kittenPackU8x4_unpack : ∀ (ws : List (BitVec 32)),
    kittenPackU8x4 (kittenUnpackU8x4 ws) = ws
  | [] => rfl
  | w :: ws => by
    simp only [kittenUnpackU8x4, kittenUnpackWord, List.cons_append, List.nil_append,
      kittenPackU8x4, kittenPackWord_unpack, kittenPackU8x4_unpack ws]

public theorem kittenUnpackU8x4_pack : ∀ (bs : List (BitVec 8)),
    bs.length % 4 = 0 → kittenUnpackU8x4 (kittenPackU8x4 bs) = bs
  | [], _ => rfl
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | [_, _, _], h => by simp at h
  | b0 :: b1 :: b2 :: b3 :: rest, h => by
    simp only [kittenPackU8x4, kittenUnpackU8x4, kittenUnpackWord_pack, List.cons_append,
      List.nil_append]
    rw [kittenUnpackU8x4_pack rest (by simp at h; omega)]

public theorem kittenInterleave_length : ∀ {as bs : List (BitVec 32)},
    as.length = bs.length → (kittenInterleave as bs).length = 2 * as.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by
    simp only [kittenInterleave, List.length_cons] at h ⊢
    rw [kittenInterleave_length (by omega)]; omega

public theorem kittenDeinterleaveEven_length : ∀ (xs : List (BitVec 32)),
    (kittenDeinterleaveEven xs).length = xs.length / 2
  | [] => rfl
  | [_] => by simp [kittenDeinterleaveEven]
  | _ :: _ :: rest => by
    simp only [kittenDeinterleaveEven, List.length_cons, kittenDeinterleaveEven_length rest]; omega

public theorem kittenDeinterleaveOdd_length : ∀ (xs : List (BitVec 32)),
    (kittenDeinterleaveOdd xs).length = xs.length / 2
  | [] => rfl
  | [_] => by simp [kittenDeinterleaveOdd]
  | _ :: _ :: rest => by
    simp only [kittenDeinterleaveOdd, List.length_cons, kittenDeinterleaveOdd_length rest]; omega

public theorem kittenDeinterleaveEven_interleave : ∀ {as bs : List (BitVec 32)},
    as.length = bs.length → kittenDeinterleaveEven (kittenInterleave as bs) = as
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by
    simp only [kittenInterleave, kittenDeinterleaveEven]
    rw [kittenDeinterleaveEven_interleave (by simp at h; omega)]

public theorem kittenDeinterleaveOdd_interleave : ∀ {as bs : List (BitVec 32)},
    as.length = bs.length → kittenDeinterleaveOdd (kittenInterleave as bs) = bs
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by
    simp only [kittenInterleave, kittenDeinterleaveOdd]
    rw [kittenDeinterleaveOdd_interleave (by simp at h; omega)]

public theorem kittenInterleave_deinterleave : ∀ (xs : List (BitVec 32)),
    xs.length % 2 = 0 →
      kittenInterleave (kittenDeinterleaveEven xs) (kittenDeinterleaveOdd xs) = xs
  | [], _ => rfl
  | [_], h => by simp at h
  | a :: b :: rest, h => by
    simp only [kittenDeinterleaveEven, kittenDeinterleaveOdd, kittenInterleave]
    rw [kittenInterleave_deinterleave rest (by simp at h; omega)]

public theorem kittenInterleave_getElem_even : ∀ {as bs : List (BitVec 32)} {i : Nat}
    (hl : as.length = bs.length) (hi : i < as.length),
    (kittenInterleave as bs)[2 * i]'(by rw [kittenInterleave_length hl]; omega) = as[i]'hi
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: as, _ :: bs, i + 1, hl, hi => by
    simp only [kittenInterleave, show 2 * (i + 1) = (2 * i + 1) + 1 by omega,
      List.getElem_cons_succ]
    exact kittenInterleave_getElem_even (by simp at hl; omega) (by simp at hi; omega)

public theorem kittenInterleave_getElem_odd : ∀ {as bs : List (BitVec 32)} {i : Nat}
    (hl : as.length = bs.length) (hi : i < as.length),
    (kittenInterleave as bs)[2 * i + 1]'(by rw [kittenInterleave_length hl]; omega) =
      bs[i]'(by omega)
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: as, _ :: bs, i + 1, hl, hi => by
    simp only [kittenInterleave, show 2 * (i + 1) + 1 = (2 * i + 1 + 1) + 1 by omega,
      List.getElem_cons_succ]
    exact kittenInterleave_getElem_odd (by simp at hl; omega) (by simp at hi; omega)

public theorem kittenInterleave_set_even : ∀ {as bs : List (BitVec 32)} {i : Nat} (v : BitVec 32),
    as.length = bs.length → i < as.length →
    (kittenInterleave as bs).set (2 * i) v = kittenInterleave (as.set i v) bs
  | _ :: _, _ :: _, 0, _, _, _ => rfl
  | _ :: as, _ :: bs, i + 1, v, hl, hi => by
    simp only [kittenInterleave, show 2 * (i + 1) = (2 * i + 1) + 1 by omega, List.set_cons_succ]
    rw [kittenInterleave_set_even v (by simp at hl; omega) (by simp at hi; omega)]

public theorem kittenInterleave_set_odd : ∀ {as bs : List (BitVec 32)} {i : Nat} (v : BitVec 32),
    as.length = bs.length → i < as.length →
    (kittenInterleave as bs).set (2 * i + 1) v = kittenInterleave as (bs.set i v)
  | _ :: _, _ :: _, 0, _, _, _ => rfl
  | _ :: as, _ :: bs, i + 1, v, hl, hi => by
    simp only [kittenInterleave, show 2 * (i + 1) + 1 = (2 * i + 1 + 1) + 1 by omega,
      List.set_cons_succ]
    rw [kittenInterleave_set_odd v (by simp at hl; omega) (by simp at hi; omega)]

/-! ## 4. `kittenHdrWords`, `toSlab`, `array_i8` Bridge, & Scratch Split/Join -/

@[scoped grind =] public theorem kittenHdrWords_length_eq (ks : KittenState) :
    (kittenHdrWords ks).length = 25 + ks.hdrTail.length := by
  simp [kittenHdrWords]; omega

public theorem kittenHdrWords_length {ks : KittenState}
    (h : ks.hdrTail.length = 7) : (kittenHdrWords ks).length = 32 := by
  simp [kittenHdrWords, h]

@[expose] public def kittenToSlab (ks : KittenState) : List (BitVec 32) :=
  kittenHdrWords ks ++ (ks.lvlArr ++ (ks.rsn ++ (ks.qprev ++ (ks.qnext ++ (ks.qstampArr ++
  (ks.trl ++ (ks.flags ++ (ks.ana ++ (ks.kl ++ (ks.assump ++ (kittenPackU8x4 ks.vals ++
  (ks.whead ++ (kittenInterleave ks.wnext ks.wblit ++
  (ks.clOff ++ (ks.clSz ++ ks.arena)))))))))))))))

private theorem k1_toSlab_len_arith (v mc a : Nat) (hv : v % 2 = 0) :
    32 + (v + (v + (v + (v + (v + (v + (v + (v + (v + (v + (2 * v / 4 + (2 * v +
      (2 * (2 * mc) + (mc + (mc + a))))))))))))))) =
    (32 + 12 * v + v / 2 + 6 * mc) + a := by omega

public theorem kittenToSlab_length {E : KittenSub} {ks : KittenState} (hE : E.Valid)
    (h : ks.ShapesOk E) : (kittenToSlab ks).length = E.cap.slabLen := by
  have hh := kittenHdrWords_length h.hdrTail_len
  have hev := hE.2.2.2
  have hwl : (kittenInterleave ks.wnext ks.wblit).length = 2 * (2 * E.maxCl) := by
    rw [kittenInterleave_length (h.wnext_len.trans h.wblit_len.symm), h.wnext_len]
  rcases h with ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _, _, h15, h16, h17⟩
  dsimp only [kittenToSlab]
  simp only [List.length_append, kittenPackU8x4_length, hh, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, hwl, h15, h16, h17]
  rw [k1_toSlab_len_arith E.effV E.maxCl E.acap hev]
  exact kittenSub_slabLen_eq hE

public theorem kittenShapesOk_ofSlabAt_eq {E : KittenSub} {xs : List (BitVec 32)}
    (hE : E.Valid) (h : xs.length = E.cap.slabLen) :
    (KittenState.ofSlabAt E xs).ShapesOk E := by
  have hev := hE.2.2.2
  have hsl := kittenSub_slabLen_eq hE
  rw [← hsl] at h
  unfold KittenSub.effFixed at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [KittenState.ofSlabAt, kittenUnpackU8x4_length,
    kittenDeinterleaveEven_length, kittenDeinterleaveOdd_length, List.length_take, List.length_drop,
    KittenSub.oLvl, KittenSub.oRsn, KittenSub.oQPrev, KittenSub.oQNext, KittenSub.oQStamp,
    KittenSub.oTrl, KittenSub.oFlags, KittenSub.oAna, KittenSub.oKl, KittenSub.oAssump,
    KittenSub.oVals, KittenSub.oWHead, KittenSub.oWLink, KittenSub.oClOff, KittenSub.oClSz,
    KittenSub.oArena]
  all_goals omega

private theorem k1_slice_append_eq {α : Type _} (xs : List α) {a b c : Nat}
    (h : c = a + b) : (xs.drop a).take b ++ xs.drop c = xs.drop a := by
  subst h; rw [← @List.drop_drop _ b a xs, List.take_append_drop]

private theorem k1_drop_exact {α : Type _} (p s : List α) {k : Nat} (hk : p.length = k) :
    (p ++ s).drop k = s := by
  rw [List.drop_append_of_le_length (by omega), ← hk, List.drop_length, List.nil_append]

private theorem k1_drop_step {α : Type _} {xs p rest : List α} {k0 : Nat} (k1 : Nat) {n : Nat}
    (hd : xs.drop k0 = p ++ rest) (hp : p.length = n) (hsum : k1 = k0 + n) :
    xs.drop k1 = rest := by
  rw [hsum, ← List.drop_drop, hd]; exact k1_drop_exact p rest hp

private theorem k1_take_prefix {α : Type _} {xs p rest : List α} {k n : Nat}
    (hd : xs.drop k = p ++ rest) (hp : p.length = n) :
    (xs.drop k).take n = p := by
  rw [hd, List.take_append_of_le_length (by omega), ← hp, List.take_length]

public theorem kittenToSlab_ofSlabAt {E : KittenSub} {xs : List (BitVec 32)}
    (hE : E.Valid) (h : E.effFixed ≤ xs.length) :
    kittenToSlab (KittenState.ofSlabAt E xs) = xs := by
  have hev := hE.2.2.2
  have hxs : 32 ≤ xs.length := by unfold KittenSub.effFixed at h; omega
  have hht : (KittenState.ofSlabAt E xs).hdrTail.length = 7 := by
    simp only [KittenState.ofSlabAt, List.length_take, List.length_drop]; omega
  have hkh : (kittenHdrWords (KittenState.ofSlabAt E xs)).length = 32 :=
    kittenHdrWords_length hht
  have h0 : kittenHdrWords (KittenState.ofSlabAt E xs) = xs.take 32 := by
    apply List.ext_getElem
    · rw [hkh, List.length_take_of_le hxs]
    · intro i hi1 _hi2
      have hi32 : i < 32 := by rw [hkh] at hi1; exact hi1
      simp only [kittenHdrWords, KittenState.ofSlabAt]
      by_cases h25 : i < 25
      · have hix : i < xs.length := by omega
        rw [List.getElem_take]
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
          i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨
          i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [List.getElem?_eq_getElem hix]
      · rw [List.getElem_take, List.getElem_append_right (by simp; omega)]
        simp [List.getElem_take, List.getElem_drop, show 25 + (i - 25) = i by omega]
  have hwl_len : ((xs.drop E.oWLink).take (4 * E.maxCl)).length = 4 * E.maxCl := by
    rw [List.length_take, List.length_drop]
    unfold KittenSub.oWLink KittenSub.effFixed at *; omega
  have hwl_rt : kittenInterleave (kittenDeinterleaveEven ((xs.drop E.oWLink).take (4 * E.maxCl)))
      (kittenDeinterleaveOdd ((xs.drop E.oWLink).take (4 * E.maxCl))) =
      (xs.drop E.oWLink).take (4 * E.maxCl) :=
    kittenInterleave_deinterleave _ (by rw [hwl_len]; omega)
  have t15 := k1_slice_append_eq xs (a := E.oClSz) (b := E.maxCl) (c := E.oArena)
    (by unfold KittenSub.oArena KittenSub.oClSz; omega)
  have t14 := k1_slice_append_eq xs (a := E.oClOff) (b := E.maxCl) (c := E.oClSz)
    (by unfold KittenSub.oClSz KittenSub.oClOff; omega)
  have t13 := k1_slice_append_eq xs (a := E.oWLink) (b := 4 * E.maxCl) (c := E.oClOff)
    (by unfold KittenSub.oClOff KittenSub.oWLink; omega)
  have t12 := k1_slice_append_eq xs (a := E.oWHead) (b := 2 * E.effV) (c := E.oWLink)
    (by unfold KittenSub.oWLink KittenSub.oWHead; omega)
  have t11 := k1_slice_append_eq xs (a := E.oVals) (b := E.effV / 2) (c := E.oWHead)
    (by unfold KittenSub.oWHead KittenSub.oVals; omega)
  have t10 := k1_slice_append_eq xs (a := E.oAssump) (b := E.effV) (c := E.oVals)
    (by unfold KittenSub.oVals KittenSub.oAssump; omega)
  have t9 := k1_slice_append_eq xs (a := E.oKl) (b := E.effV) (c := E.oAssump)
    (by unfold KittenSub.oAssump KittenSub.oKl; omega)
  have t8 := k1_slice_append_eq xs (a := E.oAna) (b := E.effV) (c := E.oKl)
    (by unfold KittenSub.oKl KittenSub.oAna; omega)
  have t7 := k1_slice_append_eq xs (a := E.oFlags) (b := E.effV) (c := E.oAna)
    (by unfold KittenSub.oAna KittenSub.oFlags; omega)
  have t6 := k1_slice_append_eq xs (a := E.oTrl) (b := E.effV) (c := E.oFlags)
    (by unfold KittenSub.oFlags KittenSub.oTrl; omega)
  have t5 := k1_slice_append_eq xs (a := E.oQStamp) (b := E.effV) (c := E.oTrl)
    (by unfold KittenSub.oTrl KittenSub.oQStamp; omega)
  have t4 := k1_slice_append_eq xs (a := E.oQNext) (b := E.effV) (c := E.oQStamp)
    (by unfold KittenSub.oQStamp KittenSub.oQNext; omega)
  have t3 := k1_slice_append_eq xs (a := E.oQPrev) (b := E.effV) (c := E.oQNext)
    (by unfold KittenSub.oQNext KittenSub.oQPrev; omega)
  have t2 := k1_slice_append_eq xs (a := E.oRsn) (b := E.effV) (c := E.oQPrev)
    (by unfold KittenSub.oQPrev KittenSub.oRsn; omega)
  have t1 := k1_slice_append_eq xs (a := E.oLvl) (b := E.effV) (c := E.oRsn)
    (by unfold KittenSub.oRsn KittenSub.oLvl; omega)
  unfold kittenToSlab
  conv =>
    lhs; rhs
    simp only [KittenState.ofSlabAt, kittenPackU8x4_unpack]
  rw [h0, hwl_rt, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1]
  unfold KittenSub.oLvl
  exact List.take_append_drop 32 xs

public theorem kittenOfSlabAt_toSlab {E : KittenSub} {ks : KittenState} (hE : E.Valid)
    (h : ks.ShapesOk E) : KittenState.ofSlabAt E (kittenToSlab ks) = ks := by
  have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length h.hdrTail_len
  have hev := hE.2.2.2
  have hvp : (kittenPackU8x4 ks.vals).length = E.effV / 2 := by
    rw [kittenPackU8x4_length, h.vals_len]; omega
  have hwl_eq : ks.wnext.length = ks.wblit.length := h.wnext_len.trans h.wblit_len.symm
  have hwl : (kittenInterleave ks.wnext ks.wblit).length = 4 * E.maxCl := by
    rw [kittenInterleave_length hwl_eq, h.wnext_len]; omega
  rcases h with ⟨hht, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _, _, h15, h16, _⟩
  let xs := kittenToSlab ks
  have hd0 : xs.drop 0 = kittenHdrWords ks ++ (ks.lvlArr ++ (ks.rsn ++ (ks.qprev ++ (ks.qnext ++
    (ks.qstampArr ++ (ks.trl ++ (ks.flags ++ (ks.ana ++ (ks.kl ++ (ks.assump ++
    (kittenPackU8x4 ks.vals ++ (ks.whead ++ (kittenInterleave ks.wnext ks.wblit ++
    (ks.clOff ++ (ks.clSz ++ ks.arena))))))))))))))) := rfl
  have hd1 := k1_drop_step E.oLvl hd0 hkh rfl
  have hd2 := k1_drop_step E.oRsn hd1 h1 (by unfold KittenSub.oRsn KittenSub.oLvl; omega)
  have hd3 := k1_drop_step E.oQPrev hd2 h2 (by unfold KittenSub.oQPrev KittenSub.oRsn; omega)
  have hd4 := k1_drop_step E.oQNext hd3 h3 (by unfold KittenSub.oQNext KittenSub.oQPrev; omega)
  have hd5 := k1_drop_step E.oQStamp hd4 h4 (by unfold KittenSub.oQStamp KittenSub.oQNext; omega)
  have hd6 := k1_drop_step E.oTrl hd5 h5 (by unfold KittenSub.oTrl KittenSub.oQStamp; omega)
  have hd7 := k1_drop_step E.oFlags hd6 h6 (by unfold KittenSub.oFlags KittenSub.oTrl; omega)
  have hd8 := k1_drop_step E.oAna hd7 h7 (by unfold KittenSub.oAna KittenSub.oFlags; omega)
  have hd9 := k1_drop_step E.oKl hd8 h8 (by unfold KittenSub.oKl KittenSub.oAna; omega)
  have hd10 := k1_drop_step E.oAssump hd9 h9 (by unfold KittenSub.oAssump KittenSub.oKl; omega)
  have hd11 := k1_drop_step E.oVals hd10 h10 (by unfold KittenSub.oVals KittenSub.oAssump; omega)
  have hd12 := k1_drop_step E.oWHead hd11 hvp (by unfold KittenSub.oWHead KittenSub.oVals; omega)
  have hd13 := k1_drop_step E.oWLink hd12 h12 (by unfold KittenSub.oWLink KittenSub.oWHead; omega)
  have hd14 := k1_drop_step E.oClOff hd13 hwl (by unfold KittenSub.oClOff KittenSub.oWLink; omega)
  have hd15 := k1_drop_step E.oClSz hd14 h15 (by unfold KittenSub.oClSz KittenSub.oClOff; omega)
  have hd16 := k1_drop_step E.oArena hd15 h16 (by unfold KittenSub.oArena KittenSub.oClSz; omega)
  have hpfx : (xs.drop 0).take 32 = kittenHdrWords ks := k1_take_prefix hd0 hkh
  have hht' : (xs.drop 25).take 7 = ks.hdrTail := by
    have htk : xs.take 32 = kittenHdrWords ks := by simpa using hpfx
    rw [List.take_drop, show 25 + 7 = 32 from rfl, htk, kittenHdrWords,
      List.drop_append_of_le_length (by simp)]
    simp
  have hvals' : kittenUnpackU8x4 ((xs.drop E.oVals).take (E.effV / 2)) = ks.vals := by
    rw [k1_take_prefix hd11 hvp, kittenUnpackU8x4_pack _ (by omega)]
  have hwnext' : kittenDeinterleaveEven ((xs.drop E.oWLink).take (4 * E.maxCl)) = ks.wnext := by
    rw [k1_take_prefix hd13 hwl, kittenDeinterleaveEven_interleave hwl_eq]
  have hwblit' : kittenDeinterleaveOdd ((xs.drop E.oWLink).take (4 * E.maxCl)) = ks.wblit := by
    rw [k1_take_prefix hd13 hwl, kittenDeinterleaveOdd_interleave hwl_eq]
  cases ks; unfold KittenState.ofSlabAt; congr 1
  all_goals first
    | exact hht'
    | exact k1_take_prefix hd1 h1
    | exact k1_take_prefix hd2 h2
    | exact k1_take_prefix hd3 h3
    | exact k1_take_prefix hd4 h4
    | exact k1_take_prefix hd5 h5
    | exact k1_take_prefix hd6 h6
    | exact k1_take_prefix hd7 h7
    | exact k1_take_prefix hd8 h8
    | exact k1_take_prefix hd9 h9
    | exact k1_take_prefix hd10 h10
    | exact hvals'
    | exact k1_take_prefix hd12 h12
    | exact hwnext'
    | exact hwblit'
    | exact k1_take_prefix hd14 h15
    | exact k1_take_prefix hd15 h16
    | exact hd16
    | (dsimp only [xs, kittenToSlab, kittenHdrWords]
       simp only [List.append_assoc, List.cons_append, List.nil_append]
       simp)

public theorem kittenSubOfSlab_toSlab {E : KittenSub} {ks : KittenState} (hE : E.Valid)
    (hmv : ks.max_v = E.mv32) : kittenSubOfSlab E.cap (kittenToSlab ks) = E := by
  have h21 : (kittenToSlab ks)[21]?.getD 0#32 = ks.max_v := by
    unfold kittenToSlab kittenHdrWords
    simp only [List.cons_append, List.nil_append]; rfl
  unfold kittenSubOfSlab; rw [h21, hmv, kittenSub_mv32_toNat hE]
  exact kittenSubOf_eq hE

public theorem kittenOfSlab_toSlab {E : KittenSub} {ks : KittenState} (hE : E.Valid)
    (h : ks.ShapesOk E) (hmv : ks.max_v = E.mv32) :
    KittenState.ofSlab E.cap (kittenToSlab ks) = ks := by
  unfold KittenState.ofSlab; rw [kittenSubOfSlab_toSlab hE hmv]
  exact kittenOfSlabAt_toSlab hE h

private theorem k1_int_toBytes_mod_eq {b : Nat} {x y : Int}
    (h : x % (2 : Int) ^ (8 * b) = y % (2 : Int) ^ (8 * b)) :
    Int.toBytes b x = Int.toBytes b y := by
  rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := y)]; congr 1

private theorem k1_int_toBytes_bv_toInt_eq {n b : Nat} (hn : n = 8 * b) (v : BitVec n) :
    Int.toBytes b v.toInt = Int.toBytes b (v.toNat : Int) := by
  apply k1_int_toBytes_mod_eq
  rw [BitVec.toInt_eq_msb_cond]
  have hlt : (v.toNat : Int) < (2 : Int) ^ (8 * b) := by
    rw [← hn]; exact_mod_cast v.isLt
  cases v.msb
  · rfl
  · simp only [↓reduceIte, hn]
    rw [show ((2 ^ (8 * b) : Nat) : Int) = (2 : Int) ^ (8 * b) by push_cast; rfl,
      Int.sub_emod_right]

private theorem k1_uint8_ofNat_toNat_bv8 (b : BitVec 8) :
    (UInt8.ofNat b.toNat).toNat = b.toNat := by
  have hb := b.isLt
  simp only [UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hb

private theorem k1_int_toBytes_1_bv8 (b : BitVec 8) :
    Int.toBytes 1 b.toInt = [UInt8.ofNat b.toNat] := by
  rw [k1_int_toBytes_bv_toInt_eq (n := 8) (b := 1) rfl b]
  have hnil : Int.ofBytes [] = 0 := by decide
  have hof : Int.ofBytes [UInt8.ofNat b.toNat] = (b.toNat : Int) := by
    rw [Int.ofBytes_cons, hnil, k1_uint8_ofNat_toNat_bv8]; omega
  rw [← hof]; exact Int.toBytes_ofBytes_all [UInt8.ofNat b.toNat]

private theorem k1_bytesOf_packWord (b0 b1 b2 b3 : BitVec 8) :
    Int.toBytes 4 (kittenPackWord b0 b1 b2 b3).toInt = bytesOf (t := i8) [b0, b1, b2, b3] := by
  rw [k1_int_toBytes_bv_toInt_eq (n := 32) (b := 4) rfl (kittenPackWord b0 b1 b2 b3),
    kittenPackWord_toNat]
  have hnil : Int.ofBytes [] = 0 := by decide
  have hb : ∀ x : BitVec 8,
      Int.toBytes (i8 : Ty).bytes ((toBits i8 x).setWidth (8 * (i8 : Ty).bytes)).toInt =
        [UInt8.ofNat x.toNat] := fun x => by
    change Int.toBytes 1 (BitVec.setWidth 8 x).toInt = [UInt8.ofNat x.toNat]
    rw [BitVec.setWidth_eq]; exact k1_int_toBytes_1_bv8 x
  let bs : List UInt8 :=
    [UInt8.ofNat b0.toNat, UInt8.ofNat b1.toNat, UInt8.ofNat b2.toNat, UInt8.ofNat b3.toNat]
  have hrhs : bytesOf (t := i8) [b0, b1, b2, b3] = bs := by
    unfold bytesOf; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hb]; rfl
  have hof : Int.ofBytes bs =
      ((b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat : Nat) : Int) := by
    simp only [bs, Int.ofBytes_cons, hnil, k1_uint8_ofNat_toNat_bv8]; omega
  rw [hrhs, ← hof]; exact Int.toBytes_ofBytes_all bs

private theorem k1_bytesOf_packU8x4 : ∀ (bs : List (BitVec 8)), bs.length % 4 = 0 →
    bytesOf (t := i32) (kittenPackU8x4 bs) = bytesOf (t := i8) bs
  | [], _ => rfl
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | [_, _, _], h => by simp at h
  | b0 :: b1 :: b2 :: b3 :: rest, h => by
    have hrest := k1_bytesOf_packU8x4 rest (by simp at h; omega)
    have hw : Int.toBytes 4 ((toBits i32 (kittenPackWord b0 b1 b2 b3)).setWidth 32).toInt =
        bytesOf (t := i8) [b0, b1, b2, b3] := by
      simpa [toBits] using k1_bytesOf_packWord b0 b1 b2 b3
    change Int.toBytes 4 ((toBits i32 (kittenPackWord b0 b1 b2 b3)).setWidth 32).toInt ++
        bytesOf (t := i32) (kittenPackU8x4 rest) =
      bytesOf (t := i8) [b0, b1, b2, b3] ++ bytesOf (t := i8) rest
    rw [hw, hrest]

public theorem k1_array_i32_packU8x4_eq_array_i8 (a : BitVec 64) (bs : List (BitVec 8))
    (h4 : bs.length % 4 = 0) (hb : bs.length ≤ 2 ^ 64) :
    array (t := i32) a (kittenPackU8x4 bs) = array (t := i8) a bs := by
  have hlen32 : (i32 : Ty).bytes * (kittenPackU8x4 bs).length ≤ 2 ^ 64 := by
    rw [kittenPackU8x4_length, show (i32 : Ty).bytes = 4 from rfl]; omega
  have hlen8 : (i8 : Ty).bytes * bs.length ≤ 2 ^ 64 := by
    rw [show (i8 : Ty).bytes = 1 from rfl]; omega
  have hbytes := k1_bytesOf_packU8x4 bs h4
  funext m; apply propext; constructor
  · intro hm
    have heq := array_eq_bytesOf (t := i32) a (kittenPackU8x4 bs) hlen32 hm
    rw [heq, hbytes]; exact array_bytes (t := i8) a bs hlen8
  · intro hm
    have heq := array_eq_bytesOf (t := i8) a bs hlen8 hm
    rw [heq, ← hbytes]; exact array_bytes (t := i32) a (kittenPackU8x4 bs) hlen32

private theorem k1_arr32_append (a : BitVec 64) (xs ys : List (BitVec 32)) (k0 : Nat)
    (hk0 : k0 = xs.length) :
    array (t := i32) a (xs ++ ys) =
      (array (t := i32) a xs ⋆ array (t := i32) (a + BitVec.ofNat 64 (4 * k0)) ys) := by
  rw [array_append, show (i32 : Ty).bytes = 4 from rfl, hk0]

public theorem array_toSlab_eq_kittenMem {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    (hE : E.Valid) (hsh : ks.ShapesOk E) :
    array (t := i32) kPtr (kittenToSlab ks) = kittenMem E kPtr ks := by
  have hkh := kittenHdrWords_length hsh.hdrTail_len
  have hev := kittenSub_effV_bounds hE
  have hvp : (kittenPackU8x4 ks.vals).length = E.effV / 2 := by
    rw [kittenPackU8x4_length, hsh.vals_len]; omega
  have hwl : (kittenInterleave ks.wnext ks.wblit).length = 4 * E.maxCl := by
    rw [kittenInterleave_length (hsh.wnext_len.trans hsh.wblit_len.symm), hsh.wnext_len]; omega
  have hv8 : array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) (kittenPackU8x4 ks.vals) =
      array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals :=
    k1_array_i32_packU8x4_eq_array_i8 _ ks.vals (by rw [hsh.vals_len]; omega)
      (by rw [hsh.vals_len]; omega)
  rcases hsh with ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, h12, _, _, h15, h16, _⟩
  unfold kittenToSlab kittenMem
  rw [k1_arr32_append _ _ _ E.oLvl hkh.symm]
  rw [k1_arr32_append _ _ _ E.effV h1.symm, k1_ptr_add4, show E.oLvl + E.effV = E.oRsn from rfl]
  rw [k1_arr32_append _ _ _ E.effV h2.symm, k1_ptr_add4,
    show E.oRsn + E.effV = E.oQPrev by unfold KittenSub.oRsn KittenSub.oQPrev; omega]
  rw [k1_arr32_append _ _ _ E.effV h3.symm, k1_ptr_add4,
    show E.oQPrev + E.effV = E.oQNext by unfold KittenSub.oQPrev KittenSub.oQNext; omega]
  rw [k1_arr32_append _ _ _ E.effV h4.symm, k1_ptr_add4,
    show E.oQNext + E.effV = E.oQStamp by unfold KittenSub.oQNext KittenSub.oQStamp; omega]
  rw [k1_arr32_append _ _ _ E.effV h5.symm, k1_ptr_add4,
    show E.oQStamp + E.effV = E.oTrl by unfold KittenSub.oQStamp KittenSub.oTrl; omega]
  rw [k1_arr32_append _ _ _ E.effV h6.symm, k1_ptr_add4,
    show E.oTrl + E.effV = E.oFlags by unfold KittenSub.oTrl KittenSub.oFlags; omega]
  rw [k1_arr32_append _ _ _ E.effV h7.symm, k1_ptr_add4,
    show E.oFlags + E.effV = E.oAna by unfold KittenSub.oFlags KittenSub.oAna; omega]
  rw [k1_arr32_append _ _ _ E.effV h8.symm, k1_ptr_add4,
    show E.oAna + E.effV = E.oKl by unfold KittenSub.oAna KittenSub.oKl; omega]
  rw [k1_arr32_append _ _ _ E.effV h9.symm, k1_ptr_add4,
    show E.oKl + E.effV = E.oAssump by unfold KittenSub.oKl KittenSub.oAssump; omega]
  rw [k1_arr32_append _ _ _ E.effV h10.symm, k1_ptr_add4,
    show E.oAssump + E.effV = E.oVals by unfold KittenSub.oAssump KittenSub.oVals; omega]
  rw [k1_arr32_append _ _ _ (E.effV / 2) hvp.symm, k1_ptr_add4,
    show E.oVals + E.effV / 2 = E.oWHead by unfold KittenSub.oVals KittenSub.oWHead; omega, hv8]
  rw [k1_arr32_append _ _ _ (2 * E.effV) h12.symm, k1_ptr_add4,
    show E.oWHead + 2 * E.effV = E.oWLink by unfold KittenSub.oWHead KittenSub.oWLink; omega]
  rw [k1_arr32_append _ _ _ (4 * E.maxCl) hwl.symm, k1_ptr_add4,
    show E.oWLink + 4 * E.maxCl = E.oClOff from rfl]
  rw [k1_arr32_append _ _ _ E.maxCl h15.symm, k1_ptr_add4,
    show E.oClOff + E.maxCl = E.oClSz from rfl]
  rw [k1_arr32_append _ _ _ E.maxCl h16.symm, k1_ptr_add4,
    show E.oClSz + E.maxCl = E.oArena from rfl]
  simp only [sep_assoc]

public theorem array_scratch_eq_kitten {L : KittenLayout} {p : BitVec 64}
    {scr : List (BitVec 32)} (hL : L.Valid) (hlen : scr.length = L.scrLen) :
    let E := kittenSubOfSlab L (scr.drop L.k6Base)
    array (t := i32) p scr =
      (array (t := i32) p (scr.take L.k6Base) ⋆
        kittenMem E (L.kPtr p) (KittenState.ofSlab L (scr.drop L.k6Base))) := by
  intro E
  have hE : E.Valid := kittenSubOf_valid hL _
  have hcap : E.cap = L := kittenSubOf_cap L _
  have hkb : L.k6Base ≤ scr.length := by rw [hlen]; unfold KittenLayout.scrLen; omega
  have hdrop : (scr.drop L.k6Base).length = E.cap.slabLen := by
    rw [List.length_drop, hlen, hcap]; unfold KittenLayout.scrLen KittenLayout.slabLen; omega
  have hsh : (KittenState.ofSlabAt E (scr.drop L.k6Base)).ShapesOk E :=
    kittenShapesOk_ofSlabAt_eq hE hdrop
  have htk_len : (scr.take L.k6Base).length = L.k6Base := List.length_take_of_le hkb
  have hge : E.effFixed ≤ (scr.drop L.k6Base).length := by
    rw [hdrop, ← kittenSub_slabLen_eq hE]; omega
  conv => lhs; rw [← List.take_append_drop L.k6Base scr]
  rw [k1_arr32_append p (scr.take L.k6Base) (scr.drop L.k6Base) L.k6Base htk_len.symm]
  change (array (t := i32) p (scr.take L.k6Base) ⋆
    array (t := i32) (L.kPtr p) (scr.drop L.k6Base)) = _
  rw [← kittenToSlab_ofSlabAt hE hge, array_toSlab_eq_kittenMem hE hsh,
    kittenToSlab_ofSlabAt hE hge]
  rfl

public theorem kitten_append_eq_array_scratch {E : KittenSub} {p : BitVec 64}
    {scrHead : List (BitVec 32)} {ks : KittenState} (hE : E.Valid)
    (htk : scrHead.length = E.cap.k6Base) (hsh : ks.ShapesOk E) :
    (array (t := i32) p scrHead ⋆ kittenMem E (E.cap.kPtr p) ks) =
      array (t := i32) p (scrHead ++ kittenToSlab ks) := by
  rw [k1_arr32_append p scrHead (kittenToSlab ks) E.cap.k6Base htk.symm]
  rw [array_toSlab_eq_kittenMem hE hsh]
  rfl

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
