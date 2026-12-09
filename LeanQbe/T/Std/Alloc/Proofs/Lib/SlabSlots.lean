/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Alloc.Spec.Base
public import LeanQbe.T.Std.Alloc.Spec.Slab
public import LeanQbe.T.Std.Alloc.Proofs.Lib.Bitmap256
public import LeanQbe.T.Std.Alloc.Proofs.Lib.PageDll
public import LeanQbe.T.Std.Alloc.Proofs.Lib.Dyadic
import Kraken.Separation
import LeanQbe.T.Logic.MemLemmas

/-!
# Slab Bitmap, `slabSlots`, `liveAt`, & `AllocWf` Preservation Library (`Proofs/Lib/SlabSlots.lean`)

Core reusable proof library for Phase 1b (`Slab` & public `C0Alloc` API):
1. Size-class arithmetic & reciprocal completeness (`slabStride_*`, `slabCount_*`, `slabRecip_*`,
   `slabSizeToClass_*`)
2. `C0Arr (BitVec 64) 4` ↔ `Bitmap256` ↔ `bmTo256` bridge + popcount boundary lemmas
3. Spatial `slabSlots` lemmas (`take`, `put`, `full_eq_region`) & `dataPagesMem` slab focus/update
4. `liveAt` bounds & slab/large update lemmas
5. Black-box preservation of `AllocWf` (`SlabFreeBitWf` + `LargeDyadicWf`) across Phase 1a
   `c0_heap_init`, `c0_buddy_alloc`, and `c0_buddy_free`, plus `AllocHeapInv.destroy`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Alloc.Proofs.Lib

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab

/-- Convert `C0PageMeta.bm` (`C0Arr (BitVec 64) 4`) into `Bitmap256` (`Vector (BitVec 64) 4`). -/
@[expose] public def c0ArrToBm (a : C0Arr (BitVec 64) 4) : Bitmap256 :=
  Bitmap256.ofWords (a.get 0) (a.get 1) (a.get 2) (a.get 3)

/-- Construct a `C0Arr (BitVec 64) 4` from four explicit 64-bit words. -/
@[expose] public def mkBm4 (w0 w1 w2 w3 : BitVec 64) : C0Arr (BitVec 64) 4 :=
  ⟨[w0, w1, w2, w3], rfl⟩

/-! ## 1. Size-Class Table & Reciprocal Arithmetic -/

private theorem table_of_fin23 (f : Nat → Nat) (d : Nat) (P : Nat → Prop)
    (hge : ∀ k, f (k + 23) = d) (hfin : ∀ c : Fin 23, P (f c.val)) (hd : P d) (sc : Nat) :
    P (f sc) := by
  by_cases h : sc < 23
  · exact hfin ⟨sc, h⟩
  · rw [show sc = (sc - 23) + 23 by omega, hge]; exact hd

public theorem slabStride_ge_16 {sc : Nat} (h : sc < numClasses) : 16 ≤ slabStride sc := by
  have hall : ∀ c : Fin 23, 16 ≤ slabStride c.val := by decide
  exact hall ⟨sc, h⟩

public theorem slabStride_le_2048 (sc : Nat) : slabStride sc ≤ 2048 :=
  table_of_fin23 slabStride 16 (· ≤ 2048) (fun _ => rfl) (by decide) (by decide) sc

public theorem slabStride_pos (sc : Nat) : 0 < slabStride sc :=
  table_of_fin23 slabStride 16 (0 < ·) (fun _ => rfl) (by decide) (by decide) sc

public theorem slabStride_align16 (sc : Nat) : slabStride sc % 16 = 0 :=
  table_of_fin23 slabStride 16 (· % 16 = 0) (fun _ => rfl) (by decide) rfl sc

public theorem slabStride_inj {a b : Nat} (ha : a < numClasses) (hb : b < numClasses)
    (heq : slabStride a = slabStride b) : a = b := by
  have hall : ∀ x y : Fin 23, slabStride x.val = slabStride y.val → x = y := by decide
  exact congrArg Fin.val (hall ⟨a, ha⟩ ⟨b, hb⟩ heq)

public theorem slabCount_ge_2 {sc : Nat} (h : sc < numClasses) : 2 ≤ slabCount sc := by
  have hall : ∀ c : Fin 23, 2 ≤ slabCount c.val := by decide
  exact hall ⟨sc, h⟩

public theorem slabCount_le_256 (sc : Nat) : slabCount sc ≤ 256 :=
  table_of_fin23 slabCount 0 (· ≤ 256) (fun _ => rfl) (by decide) (by decide) sc

public theorem slabCount_mul_stride_le_4096 {sc : Nat} (h : sc < numClasses) :
    slabCount sc * slabStride sc ≤ pageSize := by
  have hall : ∀ c : Fin 23, slabCount c.val * slabStride c.val ≤ 4096 := by decide
  exact hall ⟨sc, h⟩

public theorem slabRecip_le_65536 (sc : Nat) : slabRecip sc ≤ 65536 :=
  table_of_fin23 slabRecip 0 (· ≤ 65536) (fun _ => rfl) (by decide) (by decide) sc

public theorem slabRecip_slot_iff {sc : Nat} (hsc : sc < numClasses) {po : Nat}
    (_hpo : po < pageSize) :
    (po % 16 = 0 ∧
      ((po >>> 4) * slabRecip sc) >>> 16 < slabCount sc ∧
      (((po >>> 4) * slabRecip sc) >>> 16) * slabStride sc = po) ↔
    (po % slabStride sc = 0 ∧ po / slabStride sc < slabCount sc) := by
  have hpos := slabStride_pos sc
  have hal := slabStride_align16 sc
  constructor
  · rintro ⟨_, hlt, heq⟩
    have hdiv : po / slabStride sc = ((po >>> 4) * slabRecip sc) >>> 16 := by
      have := Nat.mul_div_cancel (((po >>> 4) * slabRecip sc) >>> 16) hpos
      rwa [heq] at this
    have hmod : po % slabStride sc = 0 := by
      have := Nat.mul_mod_left (((po >>> 4) * slabRecip sc) >>> 16) (slabStride sc)
      rwa [heq] at this
    exact ⟨hmod, hdiv ▸ hlt⟩
  · rintro ⟨hmod, hlt⟩
    let s := po / slabStride sc
    have hpo_eq : po = s * slabStride sc := by
      have hd := Nat.div_add_mod' po (slabStride sc)
      rw [hmod, Nat.add_zero] at hd; exact hd.symm
    have hmod16 : po % 16 = 0 := by
      rw [hpo_eq, Nat.mul_mod, hal, Nat.mul_zero, Nat.zero_mod]
    have hshr4 : po >>> 4 = s * (slabStride sc / 16) := by
      rw [hpo_eq, Nat.shiftRight_eq_div_pow]
      have h16 : slabStride sc = 16 * (slabStride sc / 16) := by
        have hd := Nat.div_add_mod (slabStride sc) 16
        rw [hal, Nat.add_zero] at hd; exact hd.symm
      have hm : s * slabStride sc = 16 * (s * (slabStride sc / 16)) := by
        calc s * slabStride sc = s * (16 * (slabStride sc / 16)) := by rw [← h16]
          _ = (s * 16) * (slabStride sc / 16) := (Nat.mul_assoc _ _ _).symm
          _ = (16 * s) * (slabStride sc / 16) := by rw [Nat.mul_comm s 16]
          _ = 16 * (s * (slabStride sc / 16)) := Nat.mul_assoc _ _ _
      rw [hm]; exact Nat.mul_div_cancel_left _ (by decide)
    have hrec : ((po >>> 4) * slabRecip sc) >>> 16 = s := by
      rw [hshr4]; exact slabRecip_exact ⟨sc, hsc⟩ s hlt
    exact ⟨hmod16, hrec ▸ hlt, hrec ▸ hpo_eq.symm⟩

public theorem slabSizeToClass_lt (sz : Nat) : slabSizeToClass sz < numClasses := by
  unfold slabSizeToClass numClasses
  split
  · decide
  · split
    · rw [Nat.shiftRight_eq_div_pow]; omega
    · repeat (split <;> try omega)

public theorem slabSizeToClass_covers {sz : Nat} (hle : sz ≤ 2048) :
    sz ≤ slabStride (slabSizeToClass sz) := by
  have hbr : ∀ {mid a b : Nat},
      (sz ≤ mid → sz ≤ slabStride a) → (¬ sz ≤ mid → sz ≤ slabStride b) →
      sz ≤ slabStride (if sz ≤ mid then a else b) := by
    intro mid a b ht he
    by_cases h : sz ≤ mid
    · rw [ite_eq_left h]; exact ht h
    · rw [ite_eq_right h]; exact he h
  unfold slabSizeToClass
  by_cases h16 : sz ≤ 16
  · rw [ite_eq_left h16]; exact h16
  · rw [ite_eq_right h16]
    by_cases h128 : sz ≤ 128
    · rw [ite_eq_left h128]
      have hlt : (sz - 1) >>> 4 < 8 := by rw [Nat.shiftRight_eq_div_pow]; omega
      have hsmall : ∀ k : Fin 8, slabStride k.val = 16 * (k.val + 1) := by decide
      have heq := hsmall ⟨(sz - 1) >>> 4, hlt⟩
      dsimp only at heq
      rw [heq, Nat.shiftRight_eq_div_pow]; omega
    · rw [ite_eq_right h128]
      repeat any_goals (apply hbr <;> intro _)
      all_goals assumption

/-! ## 2. `C0Arr (BitVec 64) 4` ↔ `Bitmap256` ↔ `bmTo256` & Popcount Lemmas -/

public theorem c0ArrToBm_getElem (a : C0Arr (BitVec 64) 4) :
    (c0ArrToBm a)[0] = a.get 0 ∧ (c0ArrToBm a)[1] = a.get 1 ∧
    (c0ArrToBm a)[2] = a.get 2 ∧ (c0ArrToBm a)[3] = a.get 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

public theorem mkBm4_get (w0 w1 w2 w3 : BitVec 64) :
    (mkBm4 w0 w1 w2 w3).get 0 = w0 ∧ (mkBm4 w0 w1 w2 w3).get 1 = w1 ∧
    (mkBm4 w0 w1 w2 w3).get 2 = w2 ∧ (mkBm4 w0 w1 w2 w3).get 3 = w3 :=
  ⟨rfl, rfl, rfl, rfl⟩

public theorem c0Arr4_set_all (a : C0Arr (BitVec 64) 4) (w0 w1 w2 w3 : BitVec 64) :
    (((a.set 0 w0).set 1 w1).set 2 w2).set 3 w3 = mkBm4 w0 w1 w2 w3 := by
  apply C0Arr.ext
  rcases a with ⟨l, hl⟩
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hl
  rfl

public theorem bmTo256_eq_toBitVec256 (a : C0Arr (BitVec 64) 4) :
    bmTo256 a = toBitVec256 (c0ArrToBm a) := by
  unfold bmTo256 toBitVec256 c0ArrToBm Bitmap256.ofWords
  simp only [BitVec.zeroExtend_eq_setWidth, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_cons_zero, List.getElem_cons_succ]

public theorem bmTo256_getLsbD (a : C0Arr (BitVec 64) 4) (idx : Nat) :
    (bmTo256 a).getLsbD idx = bmIsSet (c0ArrToBm a) idx := by
  rw [bmTo256_eq_toBitVec256, toBitVec256_getLsbD]

public theorem bmTo256_eq_zero_iff (a : C0Arr (BitVec 64) 4) :
    bmTo256 a = 0#256 ↔ c0ArrToBm a = bmZero := by
  rw [bmTo256_eq_toBitVec256]
  constructor
  · intro hz
    apply bm_ext; intro i hi
    rw [bmIsSet_bmZero, ← toBitVec256_getLsbD, hz]; simp
  · intro hz
    rw [hz]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [toBitVec256_getLsbD, bmIsSet_bmZero]; simp

public theorem bmTo256_ne_zero_iff_words (a : C0Arr (BitVec 64) 4) :
    bmTo256 a ≠ 0#256 ↔
      (a.get 0 ≠ 0#64 ∨ a.get 1 ≠ 0#64 ∨ a.get 2 ≠ 0#64 ∨ a.get 3 ≠ 0#64) := by
  rw [ne_eq, bmTo256_eq_zero_iff]
  constructor
  · intro hne; exact Classical.byContradiction fun hnot => hne (Vector.ext fun i hi => by
      match i, hi with
      | 0, _ => exact Classical.byContradiction fun h => hnot (Or.inl h)
      | 1, _ => exact Classical.byContradiction fun h => hnot (Or.inr (Or.inl h))
      | 2, _ => exact Classical.byContradiction fun h => hnot (Or.inr (Or.inr (Or.inl h)))
      | 3, _ => exact Classical.byContradiction fun h => hnot (Or.inr (Or.inr (Or.inr h))))
  · intro hor hz; rcases hor with h | h | h | h
    · exact h (congrArg (fun v : Bitmap256 => v[0]) hz)
    · exact h (congrArg (fun v : Bitmap256 => v[1]) hz)
    · exact h (congrArg (fun v : Bitmap256 => v[2]) hz)
    · exact h (congrArg (fun v : Bitmap256 => v[3]) hz)

public theorem slabInitWordVal_eq_lowMask64 (cnt base : Nat) :
    slabInitWordVal cnt base = lowMask64 (cnt - base) := by
  unfold slabInitWordVal lowMask64
  by_cases hle : cnt ≤ base
  · simp [hle, show cnt - base = 0 by omega]
  · simp only [hle, ↓reduceIte]

public theorem c0ArrToBm_init_fresh {cnt : Nat} (_hcnt : 2 ≤ cnt) :
    c0ArrToBm (mkBm4 (slabInitWordVal cnt 0 &&& ~~~1#64) (slabInitWordVal cnt 64)
      (slabInitWordVal cnt 128) (slabInitWordVal cnt 192)) =
    bmClear (bmInitLow cnt) 0 := by
  apply bm_ext; intro i hi
  rw [show c0ArrToBm (mkBm4 (slabInitWordVal cnt 0 &&& ~~~1#64) (slabInitWordVal cnt 64)
        (slabInitWordVal cnt 128) (slabInitWordVal cnt 192)) =
      Bitmap256.ofWords (lowMask64 cnt &&& ~~~(1#64 <<< 0)) (lowMask64 (cnt - 64))
        (lowMask64 (cnt - 128)) (lowMask64 (cnt - 192)) by
    unfold c0ArrToBm mkBm4; simp only [C0Arr.get, List.getD_cons_zero, List.getD_cons_succ,
      slabInitWordVal_eq_lowMask64, Nat.sub_zero]; rfl]
  by_cases hi0 : i = 0
  · subst hi0; rw [bmIsSet_bmClear_self]; unfold bmIsSet Bitmap256.ofWords; simp
  · rw [bmIsSet_bmClear_ne _ (Ne.symm hi0), bmIsSet_bmInitLow]
    unfold bmIsSet Bitmap256.ofWords; simp only [hi, ↓reduceDIte]
    rcases (show i / 64 = 0 ∨ i / 64 = 1 ∨ i / 64 = 2 ∨ i / 64 = 3 by omega) with h0 | h1 | h2 | h3
    · simp only [h0, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
        BitVec.getLsbD_and, BitVec.getLsbD_not, lowMask64_getLsbD, show i % 64 = i by omega]
      by_cases hic : i < cnt <;>
        simp [show i < min cnt 64 ↔ i < cnt by omega, show i < min cnt 256 ↔ i < cnt by omega,
          hic, hi0, show i < 64 by omega]
    all_goals
      simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
        List.getElem_cons_succ, lowMask64_getLsbD, *]
      by_cases hic : i < cnt <;>
        simp [show i < min cnt 256 ↔ i < cnt by omega, hic] <;> omega

public theorem bmBitMaskVal_hit_iff (w0 w1 w2 w3 : BitVec 64) {slot : Nat} (hs : slot < 256) :
    ((w0 &&& bmBitMaskVal slot 0) ||| (w1 &&& bmBitMaskVal slot 1) |||
     (w2 &&& bmBitMaskVal slot 2) ||| (w3 &&& bmBitMaskVal slot 3) ≠ 0#64) ↔
    bmIsSet (Bitmap256.ofWords w0 w1 w2 w3) slot = true := by
  have hb : slot % 64 < 64 := by omega
  have hsingle : ∀ (w : BitVec 64), (w &&& (1#64 <<< (slot % 64)) ≠ 0#64) ↔
      w.getLsbD (slot % 64) = true := fun w =>
    ⟨fun hne => Classical.byContradiction fun hf => hne (BitVec.eq_of_getLsbD_eq fun j hj => by
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_shiftLeft]
      by_cases hjeq : j = slot % 64
      · subst hjeq; cases h : w.getLsbD (slot % 64) <;> simp_all
      · by_cases hlt : j < slot % 64 <;>
          simp [hj, hlt, BitVec.getLsbD_one,
            show ¬(j < slot % 64) → j - slot % 64 ≠ 0 by omega]),
     fun ht hz => by
       have hbit := congrArg (fun x : BitVec 64 => x.getLsbD (slot % 64)) hz
       simp [hb] at hbit; rw [BitVec.getLsbD_eq_getElem hb] at ht
       exact absurd (ht.symm.trans hbit) (by decide)⟩
  unfold bmBitMaskVal bmIsSet Bitmap256.ofWords; simp only [hs, ↓reduceDIte]
  rcases (show slot / 64 = 0 ∨ slot / 64 = 1 ∨ slot / 64 = 2 ∨ slot / 64 = 3 by omega) with
    hw | hw | hw | hw <;>
    simp [hw, hsingle]

public theorem c0ArrToBm_clear_mask (w0 w1 w2 w3 : BitVec 64) {slot : Nat} (hs : slot < 256) :
    c0ArrToBm (mkBm4 (w0 &&& ~~~bmBitMaskVal slot 0) (w1 &&& ~~~bmBitMaskVal slot 1)
      (w2 &&& ~~~bmBitMaskVal slot 2) (w3 &&& ~~~bmBitMaskVal slot 3)) =
    bmClear (Bitmap256.ofWords w0 w1 w2 w3) slot := by
  have hnot0 : ∀ w : BitVec 64, w &&& 0xFFFFFFFFFFFFFFFF#64 = w := fun _ => BitVec.and_allOnes
  apply Vector.ext; intro i hi
  unfold c0ArrToBm mkBm4 bmClear bmBitMaskVal Bitmap256.ofWords
  simp only [hs, ↓reduceDIte, C0Arr.get, List.getD_cons_zero, List.getD_cons_succ]
  have hw : slot / 64 = 0 ∨ slot / 64 = 1 ∨ slot / 64 = 2 ∨ slot / 64 = 3 := by omega
  rcases hw with hw | hw | hw | hw <;>
    (match i, hi with
     | 0, _ | 1, _ | 2, _ | 3, _ => simp [hw, hnot0])

public theorem c0ArrToBm_set_mask (w0 w1 w2 w3 : BitVec 64) {slot : Nat} (hs : slot < 256) :
    c0ArrToBm (mkBm4 (w0 ||| bmBitMaskVal slot 0) (w1 ||| bmBitMaskVal slot 1)
      (w2 ||| bmBitMaskVal slot 2) (w3 ||| bmBitMaskVal slot 3)) =
    bmSet (Bitmap256.ofWords w0 w1 w2 w3) slot := by
  apply Vector.ext; intro i hi
  unfold c0ArrToBm mkBm4 bmSet bmBitMaskVal Bitmap256.ofWords
  simp only [hs, ↓reduceDIte, C0Arr.get, List.getD_cons_zero, List.getD_cons_succ]
  have hw : slot / 64 = 0 ∨ slot / 64 = 1 ∨ slot / 64 = 2 ∨ slot / 64 = 3 := by omega
  rcases hw with hw | hw | hw | hw <;>
    (match i, hi with
     | 0, _ | 1, _ | 2, _ | 3, _ => simp [hw])

private theorem bitCount_split_upper {m : Nat} (w : BitVec m) {k n : Nat} (hkn : k ≤ n)
    (hup : ∀ i, k ≤ i → i < n → w.getLsbD i = false) :
    bitCount w n = bitCount w k := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    rw [hk0]
  | succ n ih =>
    by_cases hkeq : k = n + 1
    · subst hkeq; rfl
    · simp only [bitCount, hup n (by omega) (Nat.lt_succ_self n), Bool.toNat_false, Nat.add_zero]
      exact ih (by omega) (fun i h1 h2 => hup i h1 (Nat.lt_succ_of_lt h2))

private theorem bitCount_eq_self_iff {m : Nat} (w : BitVec m) (n : Nat) :
    bitCount w n = n ↔ ∀ i, i < n → w.getLsbD i = true := by
  induction n with
  | zero => simp [bitCount]
  | succ n ih =>
    simp only [bitCount]
    have hle := bitCount_le w n
    constructor
    · intro heq i hi
      have h1 : bitCount w n = n := by
        cases hb : w.getLsbD n
        · rw [hb] at heq; simp only [Bool.toNat_false, Nat.add_zero] at heq; omega
        · rw [hb] at heq; simp only [Bool.toNat_true] at heq; omega
      have h2 : (w.getLsbD n).toNat = 1 := by omega
      by_cases hin : i < n
      · exact ih.mp h1 i hin
      · have hieq : i = n := by omega
        subst hieq
        cases hb : w.getLsbD i
        · rw [hb] at h2; cases h2
        · rfl
    · intro hall
      rw [ih.mpr (fun i hi => hall i (Nat.lt_succ_of_lt hi)), hall n (Nat.lt_succ_self n)]; rfl

private theorem bitCount_lt_exists_false {m : Nat} (w : BitVec m) {n : Nat}
    (hlt : bitCount w n < n) : ∃ i, i < n ∧ w.getLsbD i = false := by
  exact Classical.byContradiction fun hno => by
    have hall : ∀ i, i < n → w.getLsbD i = true := fun i hi => by
      cases hb : w.getLsbD i
      · exact False.elim (hno ⟨i, hi, hb⟩)
      · rfl
    have heq := (bitCount_eq_self_iff w n).mpr hall
    omega

/-- Upper-zero popcount dichotomy: if all bits `≥ cnt` are `0` (`cnt ≤ 256`), then
`bmPopcount bm ≤ cnt`, `bmPopcount bm < cnt → ∃ s < cnt, bit s = false`, and
`bmPopcount bm = cnt → bm = bmInitLow cnt`. -/
public theorem bmPopcount_upper_zero {bm : Bitmap256} {cnt : Nat} (hcnt : cnt ≤ 256)
    (hup : ∀ s, cnt ≤ s → s < 256 → bmIsSet bm s = false) :
    bmPopcount bm ≤ cnt ∧
    (bmPopcount bm < cnt → ∃ s, s < cnt ∧ bmIsSet bm s = false) ∧
    (bmPopcount bm = cnt → bm = bmInitLow cnt) := by
  have hw_cnt : ∀ w : Nat, (hw : w < 4) →
      popcnt64 (bm.get ⟨w, hw⟩) = bitCount (bm.get ⟨w, hw⟩) (min (cnt - 64 * w) 64) := by
    intro w hw
    rw [popcnt64_eq_bitCount]
    apply bitCount_split_upper (bm.get ⟨w, hw⟩) (Nat.min_le_right _ _)
    intro b hb1 hb2
    have hidx : 64 * w + b < 256 := by omega
    have hge : cnt ≤ 64 * w + b := by omega
    have h0 := hup (64 * w + b) hge hidx
    unfold bmIsSet at h0
    simp only [hidx, ↓reduceDIte] at h0
    have hd : (64 * w + b) / 64 = w := by omega
    have hm : (64 * w + b) % 64 = b := by omega
    simp only [hd, hm] at h0
    exact h0
  have hsum_min :
      min cnt 64 + min (cnt - 64) 64 + min (cnt - 128) 64 + min (cnt - 192) 64 = cnt := by omega
  let w0 := bm.get ⟨0, by decide⟩
  let w1 := bm.get ⟨1, by decide⟩
  let w2 := bm.get ⟨2, by decide⟩
  let w3 := bm.get ⟨3, by decide⟩
  have hp0 : popcnt64 w0 = bitCount w0 (min cnt 64) := by
    simpa [w0] using hw_cnt 0 (by decide)
  have hp1 : popcnt64 w1 = bitCount w1 (min (cnt - 64) 64) := hw_cnt 1 (by decide)
  have hp2 : popcnt64 w2 = bitCount w2 (min (cnt - 128) 64) := hw_cnt 2 (by decide)
  have hp3 : popcnt64 w3 = bitCount w3 (min (cnt - 192) 64) := hw_cnt 3 (by decide)
  have hl0 := bitCount_le w0 (min cnt 64)
  have hl1 := bitCount_le w1 (min (cnt - 64) 64)
  have hl2 := bitCount_le w2 (min (cnt - 128) 64)
  have hl3 := bitCount_le w3 (min (cnt - 192) 64)
  have hpop_eq : bmPopcount bm =
      bitCount w0 (min cnt 64) + bitCount w1 (min (cnt - 64) 64) +
      bitCount w2 (min (cnt - 128) 64) + bitCount w3 (min (cnt - 192) 64) := by
    unfold bmPopcount
    change popcnt64 w0 + popcnt64 w1 + popcnt64 w2 + popcnt64 w3 = _
    rw [hp0, hp1, hp2, hp3]
  have hle : bmPopcount bm ≤ cnt := by
    rw [hpop_eq]; omega
  refine ⟨hle, ?_, ?_⟩
  · intro hlt
    rw [hpop_eq] at hlt
    have hcase :
        bitCount w0 (min cnt 64) < min cnt 64 ∨
        bitCount w1 (min (cnt - 64) 64) < min (cnt - 64) 64 ∨
        bitCount w2 (min (cnt - 128) 64) < min (cnt - 128) 64 ∨
        bitCount w3 (min (cnt - 192) 64) < min (cnt - 192) 64 := by omega
    have hword : ∀ (k : Nat) (hk : k < 4),
        bitCount (bm.get ⟨k, hk⟩) (min (cnt - 64 * k) 64) < min (cnt - 64 * k) 64 →
        ∃ s, s < cnt ∧ bmIsSet bm s = false := fun k hk hlt' => by
      obtain ⟨b, hb, hf⟩ := bitCount_lt_exists_false (bm.get ⟨k, hk⟩) hlt'
      refine ⟨64 * k + b, by omega, ?_⟩
      unfold bmIsSet
      have hd : (64 * k + b) / 64 = k := by omega
      have hm : (64 * k + b) % 64 = b := by omega
      simp only [show 64 * k + b < 256 by omega, ↓reduceDIte, hd, hm]
      exact hf
    rcases hcase with h0 | h1 | h2 | h3
    · exact hword 0 (by decide) h0
    · exact hword 1 (by decide) h1
    · exact hword 2 (by decide) h2
    · exact hword 3 (by decide) h3
  · intro heq
    rw [hpop_eq] at heq
    have ha0 := (bitCount_eq_self_iff w0 (min cnt 64)).mp (by omega)
    have ha1 := (bitCount_eq_self_iff w1 (min (cnt - 64) 64)).mp (by omega)
    have ha2 := (bitCount_eq_self_iff w2 (min (cnt - 128) 64)).mp (by omega)
    have ha3 := (bitCount_eq_self_iff w3 (min (cnt - 192) 64)).mp (by omega)
    apply bm_ext; intro idx hi
    rw [bmIsSet_bmInitLow, Nat.min_eq_left hcnt]
    by_cases hlt : idx < cnt
    · rw [decide_eq_true hlt]
      unfold bmIsSet; simp only [hi, ↓reduceDIte]
      have hw : idx / 64 = 0 ∨ idx / 64 = 1 ∨ idx / 64 = 2 ∨ idx / 64 = 3 := by omega
      rcases hw with h0 | h1 | h2 | h3
      · simp only [h0]; exact ha0 (idx % 64) (by omega)
      · simp only [h1]; exact ha1 (idx % 64) (by omega)
      · simp only [h2]; exact ha2 (idx % 64) (by omega)
      · simp only [h3]; exact ha3 (idx % 64) (by omega)
    · rw [decide_eq_false hlt]; exact hup idx (by omega) hi

/-! ## 3. Spatial `slabSlots` & `dataPagesMem` Slab Lemmas -/

public theorem slabSlots_congr (base : BitVec 64) (stride : Nat) {bm₁ bm₂ : BitVec 256} :
    ∀ k, (∀ i, i < k → bm₁.getLsbD i = bm₂.getLsbD i) →
      slabSlots base stride bm₁ k = slabSlots base stride bm₂ k
  | 0, _ => rfl
  | k + 1, h => by
    unfold slabSlots
    rw [slabSlots_congr base stride k (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h k (Nat.lt_succ_self k)]

private theorem bv256_one_shl_getLsbD {i j : Nat} (hi : i < 256) (hj : j < 256) :
    (1#256 <<< i).getLsbD j = decide (j = i) := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hji : j = i
  · subst hji; simp [hi]
  · by_cases hlt : j < i
    · simp [hj, hlt, hji]
    · have hsub : j - i ≠ 0 := by omega
      simp [hj, show ¬(j < i) by omega, hji, BitVec.getLsbD_one, hsub]

/-- Take free slot `i < k` out of `slabSlots`: splits off `region (base + i * stride) stride`. -/
public theorem slabSlots_take {base : BitVec 64} {stride : Nat} {bm : BitVec 256} :
    ∀ {k i : Nat}, i < k → k ≤ 256 → bm.getLsbD i = true →
      slabSlots base stride bm k =
        (region (base + BitVec.ofNat 64 (i * stride)) stride ⋆
         slabSlots base stride (bm &&& ~~~(1#256 <<< i)) k)
  | 0, _, hi, _, _ => nomatch hi
  | k + 1, i, hi, hk, hfree => by
    unfold slabSlots
    by_cases heq : i = k
    · subst heq
      have hself : (bm &&& ~~~(1#256 <<< i)).getLsbD i = false := by
        rw [BitVec.getLsbD_and, BitVec.getLsbD_not, bv256_one_shl_getLsbD (by omega) (by omega)]
        simp [show i < 256 by omega]
      have hrest : slabSlots base stride (bm &&& ~~~(1#256 <<< i)) i =
          slabSlots base stride bm i :=
        slabSlots_congr base stride i (fun j hj => by
          rw [BitVec.getLsbD_and, BitVec.getLsbD_not, bv256_one_shl_getLsbD (by omega) (by omega)]
          simp [show j < 256 by omega, show j ≠ i by omega])
      rw [hfree, hself, hrest, ite_eq_left rfl, ite_eq_right (by decide), sep_emp, sep_comm]
    · have hik : i < k := by omega
      have hkn : (bm &&& ~~~(1#256 <<< i)).getLsbD k = bm.getLsbD k := by
        rw [BitVec.getLsbD_and, BitVec.getLsbD_not, bv256_one_shl_getLsbD (by omega) (by omega)]
        simp [show k < 256 by omega, show k ≠ i by omega]
      rw [slabSlots_take hik (by omega) hfree, hkn]; ac_rfl

/-- Return live slot `i < k` into `slabSlots`: absorbs `region (base + i * stride) stride`. -/
public theorem slabSlots_put {base : BitVec 64} {stride : Nat} {bm : BitVec 256} :
    ∀ {k i : Nat}, i < k → k ≤ 256 → bm.getLsbD i = false →
      (region (base + BitVec.ofNat 64 (i * stride)) stride ⋆ slabSlots base stride bm k) =
        slabSlots base stride (bm ||| (1#256 <<< i)) k
  | 0, _, hi, _, _ => nomatch hi
  | k + 1, i, hi, hk, hlive => by
    unfold slabSlots
    by_cases heq : i = k
    · subst heq
      have hself : (bm ||| (1#256 <<< i)).getLsbD i = true := by
        rw [BitVec.getLsbD_or, bv256_one_shl_getLsbD (by omega) (by omega)]; simp
      have hrest : slabSlots base stride (bm ||| (1#256 <<< i)) i =
          slabSlots base stride bm i :=
        slabSlots_congr base stride i (fun j hj => by
          rw [BitVec.getLsbD_or, bv256_one_shl_getLsbD (by omega) (by omega)]
          simp [show j ≠ i by omega])
      rw [hlive, hself, hrest, ite_eq_left rfl, ite_eq_right (by decide), sep_emp, sep_comm]
    · have hik : i < k := by omega
      have hkn : (bm ||| (1#256 <<< i)).getLsbD k = bm.getLsbD k := by
        rw [BitVec.getLsbD_or, bv256_one_shl_getLsbD (by omega) (by omega)]
        simp [show k ≠ i by omega]
      rw [hkn, ← slabSlots_put hik (by omega) hlive]; ac_rfl

/-- All-free `slabSlots` collapses to one contiguous `region base (k * stride)`. -/
public theorem slabSlots_all_true_eq_region (base : BitVec 64) (stride : Nat) {bm : BitVec 256} :
    ∀ k, k * stride ≤ 4096 → (∀ i, i < k → bm.getLsbD i = true) →
      slabSlots base stride bm k = region base (k * stride)
  | 0, _, _ => by rw [Nat.zero_mul, region_zero]; rfl
  | k + 1, hfit, hall => by
    unfold slabSlots
    have hkfit : k * stride ≤ 4096 := by
      have : (k + 1) * stride = k * stride + stride := Nat.succ_mul k stride
      omega
    rw [slabSlots_all_true_eq_region base stride k hkfit
        (fun i hi => hall i (Nat.lt_succ_of_lt hi)),
      hall k (Nat.lt_succ_self k), ite_eq_left rfl]
    exact region_merge_eq (Nat.succ_mul k stride).symm (by omega)

public theorem pageMem_of_slab (dataBase : BitVec 64) (i : Nat) {pm : C0PageMeta}
    (h : pm.state = pageSlab) :
    pageMem dataBase i pm =
      (slabSlots (dataBase + BitVec.ofNat 64 (i * pageSize)) (slabStride pm.sc_or_ord.toNat)
        (bmTo256 pm.bm) (slabCount pm.sc_or_ord.toNat) ⋆
       region (dataBase + BitVec.ofNat 64 (i * pageSize) +
         BitVec.ofNat 64 (slabCount pm.sc_or_ord.toNat * slabStride pm.sc_or_ord.toNat))
         (pageSize - slabCount pm.sc_or_ord.toNat * slabStride pm.sc_or_ord.toNat)) := by
  unfold pageMem
  have hnf : pm.state ≠ pageFree := by rw [h]; decide
  rw [ite_eq_right hnf, ite_eq_left h]

public theorem pageMem_slab_full_eq_region (dataBase : BitVec 64) (i : Nat) {pm : C0PageMeta}
    (hsl : pm.state = pageSlab) (hsc : pm.sc_or_ord.toNat < numClasses)
    (hfull : c0ArrToBm pm.bm = bmInitLow (slabCount pm.sc_or_ord.toNat)) :
    pageMem dataBase i pm = region (dataBase + BitVec.ofNat 64 (i * pageSize)) pageSize := by
  rw [pageMem_of_slab dataBase i hsl]
  have hfit := slabCount_mul_stride_le_4096 hsc
  have hcnt_le := slabCount_le_256 pm.sc_or_ord.toNat
  rw [slabSlots_all_true_eq_region _ _ _ hfit (fun s hs => by
    rw [bmTo256_getLsbD, hfull, bmIsSet_bmInitLow, Nat.min_eq_left hcnt_le, decide_eq_true hs])]
  exact region_merge_eq (by unfold pageSize at hfit ⊢; omega) (by unfold pageSize; decide)

/-- Splitting a fresh `4 KiB` page into slot `0` + freshly-initialized slab page memory. -/
public theorem pageMem_slab_fresh_split (dataBase : BitVec 64) (i : Nat) {pm : C0PageMeta}
    (hsl : pm.state = pageSlab) (hsc : pm.sc_or_ord.toNat < numClasses)
    (hbm : c0ArrToBm pm.bm = bmClear (bmInitLow (slabCount pm.sc_or_ord.toNat)) 0) :
    region (dataBase + BitVec.ofNat 64 (i * pageSize)) pageSize =
      (region (dataBase + BitVec.ofNat 64 (i * pageSize)) (slabStride pm.sc_or_ord.toNat) ⋆
       pageMem dataBase i pm) := by
  have hfit := slabCount_mul_stride_le_4096 hsc
  have hcnt2 := slabCount_ge_2 hsc
  have hcnt_le := slabCount_le_256 pm.sc_or_ord.toNat
  let base := dataBase + BitVec.ofNat 64 (i * pageSize)
  let sc := pm.sc_or_ord.toNat
  have hfull_eq : region base pageSize =
      (slabSlots base (slabStride sc) (toBitVec256 (bmInitLow (slabCount sc))) (slabCount sc) ⋆
       region (base + BitVec.ofNat 64 (slabCount sc * slabStride sc))
         (pageSize - slabCount sc * slabStride sc)) := by
    rw [slabSlots_all_true_eq_region base (slabStride sc) (slabCount sc)
      (by unfold pageSize at hfit; exact hfit) (fun s hs => by
        rw [toBitVec256_getLsbD, bmIsSet_bmInitLow, Nat.min_eq_left hcnt_le, decide_eq_true hs])]
    exact (region_merge_eq (by dsimp only [sc]; unfold pageSize at hfit ⊢; omega)
      (by unfold pageSize; decide)).symm
  have htake := slabSlots_take (base := base) (stride := slabStride sc)
    (bm := toBitVec256 (bmInitLow (slabCount sc))) (k := slabCount sc) (i := 0)
    (by dsimp only [sc]; omega) hcnt_le (by
      rw [toBitVec256_getLsbD, bmIsSet_bmInitLow, Nat.min_eq_left hcnt_le,
        decide_eq_true (by omega)])
  rw [Nat.zero_mul, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
    ← toBitVec256_bmClear (bmInitLow (slabCount sc)) (by decide)] at htake
  rw [pageMem_of_slab dataBase i hsl, bmTo256_eq_toBitVec256, hbm]
  change region base pageSize = _
  rw [hfull_eq, htake, sep_assoc]

public theorem dataPagesMem_set_slab_take (dataBase : BitVec 64) (pages : List C0PageMeta)
    {idx slot : Nat} (hidx : idx < pages.length) (pmNew : C0PageMeta)
    (hold : (pages.getD idx default).state = pageSlab)
    (hnew : pmNew.state = pageSlab)
    (hsc_eq : pmNew.sc_or_ord = (pages.getD idx default).sc_or_ord)
    (hslot : slot < slabCount (pages.getD idx default).sc_or_ord.toNat)
    (hfree : (bmTo256 (pages.getD idx default).bm).getLsbD slot = true)
    (hbm : c0ArrToBm pmNew.bm = bmClear (c0ArrToBm (pages.getD idx default).bm) slot) :
    dataPagesMem dataBase pages pages.length =
      (region (dataBase + BitVec.ofNat 64 (idx * pageSize) +
          BitVec.ofNat 64 (slot * slabStride (pages.getD idx default).sc_or_ord.toNat))
          (slabStride (pages.getD idx default).sc_or_ord.toNat) ⋆
       dataPagesMem dataBase (pages.set idx pmNew) pages.length) := by
  have hcnt_le := slabCount_le_256 (pages.getD idx default).sc_or_ord.toNat
  rw [dataPagesMem_focus dataBase pages hidx,
    dataPagesMem_focus dataBase (pages.set idx pmNew) hidx,
    getD_set_self_pm pages hidx pmNew,
    dataPagesExcl_congr dataBase pages (pages.set idx pmNew) idx pages.length
      (fun j _ hne => by rw [getD_set_ne_pm pages hne pmNew]),
    pageMem_of_slab dataBase idx hold, pageMem_of_slab dataBase idx hnew, hsc_eq]
  rw [slabSlots_take hslot hcnt_le hfree, bmTo256_eq_toBitVec256 pmNew.bm, hbm,
    toBitVec256_bmClear _ (by omega), ← bmTo256_eq_toBitVec256]
  ac_rfl

public theorem dataPagesMem_set_slab_put (dataBase : BitVec 64) (pages : List C0PageMeta)
    {idx slot : Nat} (hidx : idx < pages.length) (pmNew : C0PageMeta)
    (hold : (pages.getD idx default).state = pageSlab)
    (hnew : pmNew.state = pageSlab)
    (hsc_eq : pmNew.sc_or_ord = (pages.getD idx default).sc_or_ord)
    (hslot : slot < slabCount (pages.getD idx default).sc_or_ord.toNat)
    (hlive : (bmTo256 (pages.getD idx default).bm).getLsbD slot = false)
    (hbm : c0ArrToBm pmNew.bm = bmSet (c0ArrToBm (pages.getD idx default).bm) slot) :
    (region (dataBase + BitVec.ofNat 64 (idx * pageSize) +
        BitVec.ofNat 64 (slot * slabStride (pages.getD idx default).sc_or_ord.toNat))
        (slabStride (pages.getD idx default).sc_or_ord.toNat) ⋆
     dataPagesMem dataBase pages pages.length) =
      dataPagesMem dataBase (pages.set idx pmNew) pages.length := by
  have hcnt_le := slabCount_le_256 (pages.getD idx default).sc_or_ord.toNat
  rw [dataPagesMem_focus dataBase pages hidx,
    dataPagesMem_focus dataBase (pages.set idx pmNew) hidx,
    getD_set_self_pm pages hidx pmNew,
    dataPagesExcl_congr dataBase pages (pages.set idx pmNew) idx pages.length
      (fun j _ hne => by rw [getD_set_ne_pm pages hne pmNew]),
    pageMem_of_slab dataBase idx hold, pageMem_of_slab dataBase idx hnew, hsc_eq,
    bmTo256_eq_toBitVec256 pmNew.bm, hbm, toBitVec256_bmSet _ (by omega),
    ← bmTo256_eq_toBitVec256, ← slabSlots_put hslot hcnt_le hlive]
  ac_rfl

public theorem dataPagesMem_set_slab_reclaim (dataBase : BitVec 64) (pages : List C0PageMeta)
    {idx slot : Nat} (hidx : idx < pages.length) (pmInt : C0PageMeta)
    (hold : (pages.getD idx default).state = pageSlab)
    (hsc : (pages.getD idx default).sc_or_ord.toNat < numClasses)
    (hint : pmInt.state = pageInterior)
    (hslot : slot < slabCount (pages.getD idx default).sc_or_ord.toNat)
    (hlive : (bmTo256 (pages.getD idx default).bm).getLsbD slot = false)
    (hfull : bmSet (c0ArrToBm (pages.getD idx default).bm) slot =
      bmInitLow (slabCount (pages.getD idx default).sc_or_ord.toNat)) :
    (region (dataBase + BitVec.ofNat 64 (idx * pageSize) +
        BitVec.ofNat 64 (slot * slabStride (pages.getD idx default).sc_or_ord.toNat))
        (slabStride (pages.getD idx default).sc_or_ord.toNat) ⋆
     dataPagesMem dataBase pages pages.length) =
      (region (dataBase + BitVec.ofNat 64 (idx * pageSize)) pageSize ⋆
       dataPagesMem dataBase (pages.set idx pmInt) pages.length) := by
  have hcnt_le := slabCount_le_256 (pages.getD idx default).sc_or_ord.toNat
  have hfit := slabCount_mul_stride_le_4096 hsc
  rw [dataPagesMem_focus dataBase pages hidx,
    dataPagesMem_focus dataBase (pages.set idx pmInt) hidx,
    getD_set_self_pm pages hidx pmInt,
    dataPagesExcl_congr dataBase pages (pages.set idx pmInt) idx pages.length
      (fun j _ hne => by rw [getD_set_ne_pm pages hne pmInt]),
    pageMem_of_slab dataBase idx hold, pageMem_of_interior dataBase idx hint, emp_sep]
  have hput := slabSlots_put (base := dataBase + BitVec.ofNat 64 (idx * pageSize))
    (stride := slabStride (pages.getD idx default).sc_or_ord.toNat)
    (bm := bmTo256 (pages.getD idx default).bm) hslot hcnt_le hlive
  rw [bmTo256_eq_toBitVec256, ← toBitVec256_bmSet _ (by omega), hfull] at hput
  have hfull_reg :
      (slabSlots (dataBase + BitVec.ofNat 64 (idx * pageSize))
          (slabStride (pages.getD idx default).sc_or_ord.toNat)
          (toBitVec256 (bmInitLow (slabCount (pages.getD idx default).sc_or_ord.toNat)))
          (slabCount (pages.getD idx default).sc_or_ord.toNat) ⋆
       region (dataBase + BitVec.ofNat 64 (idx * pageSize) +
         BitVec.ofNat 64 (slabCount (pages.getD idx default).sc_or_ord.toNat *
           slabStride (pages.getD idx default).sc_or_ord.toNat))
         (pageSize - slabCount (pages.getD idx default).sc_or_ord.toNat *
           slabStride (pages.getD idx default).sc_or_ord.toNat)) =
      region (dataBase + BitVec.ofNat 64 (idx * pageSize)) pageSize := by
    rw [slabSlots_all_true_eq_region _ _ _ hfit (fun s hs => by
      rw [toBitVec256_getLsbD, bmIsSet_bmInitLow, Nat.min_eq_left hcnt_le, decide_eq_true hs])]
    exact region_merge_eq (by unfold pageSize at hfit ⊢; omega) (by unfold pageSize; decide)
  rw [← hfull_reg, ← hput]
  ac_rfl

/-! ## 4. `SameGeom`, `LayoutWf`, `PagesBlockWf`, & `freePagesCount` Bounds -/

public theorem sameGeom_of_sameLayout {st st' : HeapState} (h : st'.SameLayout st) :
    SameGeom st st' :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.1.symm,
   h.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.2.2.2.2.2.symm⟩

public theorem layoutWf_of_sameGeom {st st' : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hw : st.LayoutWf h poolBase poolCap) (hs : SameGeom st st')
    (hpages : st'.pages.length = st.pages.length)
    (hbh : st'.buddyHeads.length = numOrders)
    (hsh : st'.slabHeads.length = numClasses) :
    st'.LayoutWf h poolBase poolCap := by
  rcases hw with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _, _⟩
  rcases hs with ⟨s1, s2, s3, s4, s5, s6, s7, s8, _⟩
  have hnp : st'.numPages = st.numPages := by unfold HeapState.numPages; rw [s8]
  have hha : st'.hdrAddr = st.hdrAddr := by
    unfold HeapState.hdrAddr HeapState.prefixPad; rw [s1]
  exact ⟨s1.trans h1, s2.trans h2, h3, h4, h5.trans hha.symm, s3.trans h6, s4.trans h7,
    hnp.trans h8, hnp ▸ h9, hnp ▸ h10, s5.trans h11, hnp ▸ s6.trans h12, hnp ▸ s7.trans h13,
    hpages.trans (h14.trans hnp.symm), hbh, hsh⟩

/-- Replacing a single-page `pageLarge` (span `1`) or existing `pageSlab` descriptor with a valid
`pageSlab` descriptor preserves `PagesBlockWf`, `AllPagesCovered`, `NoFreeBuddies`, and
`freePagesCount`. -/
public theorem pagesBlockWf_set_slab_from_unit {pages : List C0PageMeta} (hbw : PagesBlockWf pages)
    {idx : Nat} (hidx : idx < pages.length) (pm : C0PageMeta)
    (hunit : (pages.getD idx default).state = pageSlab ∨
      ((pages.getD idx default).state = pageLarge ∧ (pages.getD idx default).run_pages.toNat = 1))
    (hsl : pm.state = pageSlab) (hswf : SlabPageWf pm) :
    PagesBlockWf (pages.set idx pm) ∧
    (AllPagesCovered pages → AllPagesCovered (pages.set idx pm)) ∧
    (NoFreeBuddies pages → NoFreeBuddies (pages.set idx pm)) ∧
    freePagesCount (pages.set idx pm) = freePagesCount pages := by
  have hold_ne_int : (pages.getD idx default).state ≠ pageInterior := by
    rcases hunit with h | ⟨h, _⟩ <;> (rw [h]; decide)
  have hold_ne_free : (pages.getD idx default).state ≠ pageFree := by
    rcases hunit with h | ⟨h, _⟩ <;> (rw [h]; decide)
  have hold_span : blockSpan (pages.getD idx default) = 1 := by
    unfold blockSpan
    rcases hunit with hs | ⟨hl, hr⟩
    · rw [ite_eq_right hold_ne_free, ite_eq_right (by rw [hs]; decide), ite_eq_left hs]
    · rw [ite_eq_right hold_ne_free, ite_eq_left hl, hr]
  have hnew_span : blockSpan pm = 1 := by
    unfold blockSpan
    rw [ite_eq_right (by rw [hsl]; decide), ite_eq_right (by rw [hsl]; decide), ite_eq_left hsl]
  have hbw' : PagesBlockWf (pages.set idx pm) := by
    intro i hi
    rw [List.length_set] at hi
    by_cases heq : i = idx
    · subst heq
      rw [getD_set_self_pm pages hidx pm]
      refine ⟨by rw [hsl]; unfold pageSlab; decide,
        (fun h => by rw [hsl] at h; nomatch h),
        (fun h => by rw [hsl] at h; nomatch h),
        (fun _ => hswf)⟩
    · rw [getD_set_ne_pm pages heq pm]
      have hbwi := hbw i hi
      refine ⟨hbwi.1, ?_, ?_, hbwi.2.2.2⟩
      · intro hfr
        have h := hbwi.2.1 hfr
        refine ⟨h.1, h.2.1, by rw [List.length_set]; exact h.2.2.1, fun j h1 h2 => ?_⟩
        have hne : j ≠ idx := fun hji => hold_ne_int (hji ▸ h.2.2.2 j h1 h2)
        rw [getD_set_ne_pm pages hne pm]; exact h.2.2.2 j h1 h2
      · intro hlg
        have h := hbwi.2.2.1 hlg
        refine ⟨h.1, by rw [List.length_set]; exact h.2.1, fun j h1 h2 => ?_⟩
        have hne : j ≠ idx := fun hji => hold_ne_int (hji ▸ h.2.2 j h1 h2)
        rw [getD_set_ne_pm pages hne pm]; exact h.2.2 j h1 h2
  have hcov' : AllPagesCovered pages → AllPagesCovered (pages.set idx pm) := by
    intro hcov j hj
    rw [List.length_set] at hj
    obtain ⟨i, hile, hilt, hine, hispan⟩ := (hcov j hj).elim False.elim id
    right
    by_cases heq : i = idx
    · subst heq
      refine ⟨i, hile, by rw [List.length_set]; exact hilt, ?_, ?_⟩
      · rw [getD_set_self_pm pages hidx pm, hsl]; decide
      · rw [getD_set_self_pm pages hidx pm, hnew_span]; rw [hold_span] at hispan; exact hispan
    · refine ⟨i, hile, by rw [List.length_set]; exact hilt, ?_, ?_⟩
      · rw [getD_set_ne_pm pages heq pm]; exact hine
      · rw [getD_set_ne_pm pages heq pm]; exact hispan
  have hnob' : NoFreeBuddies pages → NoFreeBuddies (pages.set idx pm) := by
    intro hnob
    dsimp only [NoFreeBuddies]
    intro i hi hfr ho hb hboth
    rcases hboth with ⟨hbf, hbo⟩
    rw [List.length_set] at hi hb
    have hine : i ≠ idx := fun heq => by
      subst heq; rw [getD_set_self_pm pages hidx pm, hsl] at hfr; nomatch hfr
    rw [getD_set_ne_pm pages hine pm] at hfr ho hb hbf hbo
    have hbne : (i ^^^ (1 <<< (pages.getD i default).sc_or_ord.toNat)) ≠ idx := fun heq => by
      rw [heq, getD_set_self_pm pages hidx pm, hsl] at hbf; nomatch hbf
    rw [getD_set_ne_pm pages hbne pm] at hbf hbo
    exact hnob i hi hfr ho hb ⟨hbf, hbo⟩
  have hfp' : freePagesCount (pages.set idx pm) = freePagesCount pages := by
    have h := freePagesCount_set pages hidx pm
    have hnf2 : pm.state ≠ pageFree := by rw [hsl]; decide
    simp only [ite_eq_right hold_ne_free, ite_eq_right hnf2, Nat.add_zero] at h
    exact h
  exact ⟨hbw', hcov', hnob', hfp'⟩

/-- Clearing a `pageSlab` descriptor to `pageInterior` yields `RangeUnclaimed _ pidx 1` and
preserves `PagesBlockWf`. -/
public theorem pagesBlockWf_clear_slab {pages : List C0PageMeta} (hbw : PagesBlockWf pages)
    {pidx : Nat} (hp : pidx < pages.length) (pmInt : C0PageMeta)
    (hsl : (pages.getD pidx default).state = pageSlab) (hint : pmInt.state = pageInterior) :
    PagesBlockWf (pages.set pidx pmInt) ∧
    RangeUnclaimed (pages.set pidx pmInt) pidx 1 := by
  have hbw' := (PagesBlockWf.clear_block hbw hp pmInt hint).1
  have hne_int : (pages.getD pidx default).state ≠ pageInterior := by rw [hsl]; decide
  refine ⟨hbw', ⟨by simp; omega, fun q hq1 hq2 => ?_, fun i hi_lt hne' => ?_⟩⟩
  · have hqp : q = pidx := by omega
    subst hqp; rw [getD_set_self_pm pages hp pmInt]; exact hint
  · rw [getD_set_ne_pm pages (by omega) pmInt] at hne' ⊢
    exact Classical.byContradiction fun hgt => by
      have hbw_i := hbw i (by omega)
      unfold blockSpan at hgt
      by_cases hf : (pages.getD i default).state = pageFree
      · rw [ite_eq_left hf] at hgt; exact hne_int ((hbw_i.2.1 hf).2.2.2 pidx hi_lt (by omega))
      · by_cases hl : (pages.getD i default).state = pageLarge
        · rw [ite_eq_right hf, ite_eq_left hl] at hgt
          exact hne_int ((hbw_i.2.2.1 hl).2.2 pidx hi_lt (by omega))
        · by_cases hs : (pages.getD i default).state = pageSlab
          · rw [ite_eq_right hf, ite_eq_right hl, ite_eq_left hs] at hgt; omega
          · rw [ite_eq_right hf, ite_eq_right hl, ite_eq_right hs] at hgt; omega

/-- Unified right-to-left sum bound: `freePagesCount pages + blockSpan (pages[pidx]) ≤ pages.length`
for any `pageLarge` or `pageSlab` descriptor `pidx`. -/
public theorem free_plus_nonfree_le_length {pages : List C0PageMeta} (hbw : PagesBlockWf pages)
    {pidx : Nat} (hp : pidx < pages.length)
    (hkind : (pages.getD pidx default).state = pageLarge ∨
      (pages.getD pidx default).state = pageSlab) :
    freePagesCount pages + blockSpan (pages.getD pidx default) ≤ pages.length := by
  let w : C0PageMeta → Nat := fun pm => blockSpan pm
  have hw_int : ∀ pm : C0PageMeta, pm.state = pageInterior → w pm = 0 := fun pm hi => by
    dsimp only [w]; unfold blockSpan
    rw [ite_eq_right (by rw [hi]; decide), ite_eq_right (by rw [hi]; decide),
      ite_eq_right (by rw [hi]; decide)]
  have hdrop_skip : ∀ (i k : Nat), i < k → k ≤ pages.length →
      (∀ j, i < j → j < k → (pages.getD j default).state = pageInterior) →
      ∀ hi : i < pages.length,
      ((pages.drop i).map w).sum = w (pages.getD i default) + ((pages.drop k).map w).sum := by
    intro i k hik hkle hint hi
    have hstep : ∀ d, i + 1 + d ≤ k →
        ((pages.drop (i + 1)).map w).sum = ((pages.drop (i + 1 + d)).map w).sum := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hlt_j : i + 1 + d < pages.length := by omega
        have hdrop_eq := List.drop_eq_getElem_cons hlt_j
        have h_int : (pages[i + 1 + d]'hlt_j).state = pageInterior := by
          rw [← getD_eq_getElem_pm pages hlt_j]; exact hint (i + 1 + d) (by omega) (by omega)
        rw [ih (by omega), hdrop_eq, List.map_cons, List.sum_cons, hw_int _ h_int, Nat.zero_add]
        have : i + 1 + (d + 1) = i + 1 + d + 1 := by omega
        rw [this]
    have hd_eq := hstep (k - (i + 1)) (by omega)
    have hidx : i + 1 + (k - (i + 1)) = k := by omega
    rw [hidx] at hd_eq
    rw [List.drop_eq_getElem_cons hi, List.map_cons, List.sum_cons,
      ← getD_eq_getElem_pm pages hi, hd_eq]
  have hbound_drop : ∀ d, d ≤ pages.length →
      ((pages.drop (pages.length - d)).map w).sum ≤ d := by
    intro d
    refine Nat.strongRecOn d ?_
    intro d ih hdle
    cases d with
    | zero => simp
    | succ d' =>
      let i := pages.length - (d' + 1)
      have hi : i < pages.length := by omega
      have hbw_i := hbw i hi
      by_cases hfr : (pages.getD i default).state = pageFree
      · have hfb := hbw_i.2.1 hfr
        have hsp_pos : 0 < 1 <<< (pages.getD i default).sc_or_ord.toNat := by
          rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos _
        let sp := 1 <<< (pages.getD i default).sc_or_ord.toNat
        have hskip := hdrop_skip i (i + sp) (by omega) hfb.2.2.1 hfb.2.2.2 hi
        have hwi : w (pages.getD i default) = sp := by
          dsimp only [w]; unfold blockSpan; rw [ite_eq_left hfr]
        have hrec := ih (pages.length - (i + sp)) (by omega) (by omega)
        have hidx : pages.length - (pages.length - (i + sp)) = i + sp := by omega
        rw [hidx] at hrec
        change ((pages.drop i).map w).sum ≤ d' + 1
        rw [hskip, hwi]; omega
      · by_cases hlg_i : (pages.getD i default).state = pageLarge
        · have hlb := hbw_i.2.2.1 hlg_i
          let sp := (pages.getD i default).run_pages.toNat
          have hskip := hdrop_skip i (i + sp) (by omega) hlb.2.1 hlb.2.2 hi
          have hwi : w (pages.getD i default) = sp := by
            dsimp only [w]; unfold blockSpan; rw [ite_eq_right hfr, ite_eq_left hlg_i]
          have hrec := ih (pages.length - (i + sp)) (by omega) (by omega)
          have hidx : pages.length - (pages.length - (i + sp)) = i + sp := by omega
          rw [hidx] at hrec
          change ((pages.drop i).map w).sum ≤ d' + 1
          rw [hskip, hwi]; omega
        · have hwi : w (pages.getD i default) ≤ 1 := by
            dsimp only [w]; unfold blockSpan
            rw [ite_eq_right hfr, ite_eq_right hlg_i]; split <;> omega
          have hrec := ih d' (by omega) (by omega)
          have hidx : pages.length - d' = i + 1 := by omega
          rw [hidx] at hrec
          change ((pages.drop i).map w).sum ≤ d' + 1
          rw [List.drop_eq_getElem_cons hi, List.map_cons, List.sum_cons,
            ← getD_eq_getElem_pm pages hi]
          omega
  have htot := hbound_drop pages.length (Nat.le_refl _)
  rw [Nat.sub_self, List.drop_zero] at htot
  have hle_sum : ∀ (xs : List C0PageMeta),
      (xs.map fun pm => if pm.state = pageFree then 1 <<< pm.sc_or_ord.toNat else 0).sum ≤
        (xs.map w).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hx : (if x.state = pageFree then 1 <<< x.sc_or_ord.toNat else 0) ≤ w x := by
        dsimp only [w]; unfold blockSpan; split <;> omega
      omega
  have hsplit : pages = pages.take pidx ++ [pages[pidx]'hp] ++ pages.drop (pidx + 1) := by
    have h1 := List.take_append_drop pidx pages
    rw [List.drop_eq_getElem_cons hp] at h1
    rw [List.append_assoc]; exact h1.symm
  have hnf_p : (pages[pidx]'hp).state ≠ pageFree := by
    rw [← getD_eq_getElem_pm pages hp]
    rcases hkind with h | h <;> (rw [h]; decide)
  have hfc_eq : freePagesCount pages =
      ((pages.take pidx).map fun pm =>
        if pm.state = pageFree then 1 <<< pm.sc_or_ord.toNat else 0).sum +
      ((pages.drop (pidx + 1)).map fun pm =>
        if pm.state = pageFree then 1 <<< pm.sc_or_ord.toNat else 0).sum := by
    unfold freePagesCount
    conv => lhs; rw [hsplit]
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ite_eq_right hnf_p, Nat.add_zero]
  have htot_eq : (pages.map w).sum =
      ((pages.take pidx).map w).sum + blockSpan (pages.getD pidx default) +
      ((pages.drop (pidx + 1)).map w).sum := by
    conv => lhs; rw [hsplit]
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ← getD_eq_getElem_pm pages hp]
    rfl
  have h1 := hle_sum (pages.take pidx)
  have h2 := hle_sum (pages.drop (pidx + 1))
  omega

/-! ## 5. `liveAt` Bounds, Slab Slot Updates, & Black-Box `AllocWf` Preservation -/

/-- Exact address arithmetic for any slot `s < slabCount sc` inside page `pidx < st.numPages`. -/
public theorem layoutWf_slabSlot_toNat {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hw : st.LayoutWf h poolBase poolCap) {pidx sc slot : Nat}
    (hp : pidx < st.numPages) (hsc : sc < numClasses) (hs : slot < slabCount sc) :
    let p := st.pageAddr pidx + BitVec.ofNat 64 (slot * slabStride sc)
    slot * slabStride sc + slabStride sc ≤ pageSize ∧
    p.toNat = st.dataBase.toNat + pidx * pageSize + slot * slabStride sc ∧
    st.dataBase.toNat ≤ p.toNat ∧
    p.toNat < st.dataEnd.toNat ∧
    p ≠ 0#64 ∧
    p.toNat % 16 = 0 ∧
    p.toNat + slabStride sc < 2 ^ 64 ∧
    (p.toNat - st.dataBase.toNat) >>> pageShift = pidx ∧
    (p.toNat - st.dataBase.toNat) &&& pageMask = slot * slabStride sc := by
  dsimp only
  have hfit := slabCount_mul_stride_le_4096 hsc
  have hpos := slabStride_pos sc
  have hal := slabStride_align16 sc
  have hslot_le : slot * slabStride sc + slabStride sc ≤ pageSize := by
    have h1 : (slot + 1) * slabStride sc ≤ slabCount sc * slabStride sc :=
      Nat.mul_le_mul_right _ hs
    rw [Nat.succ_mul] at h1; omega
  have hpa := layoutWf_pageAddr_toNat hw (Nat.le_of_lt hp)
  have hde := layoutWf_dataEnd_toNat hw
  have hdb336 := layoutWf_dataBase_ge_336 hw
  have hdb_al := layoutWf_dataBase_align16 hw
  have htot := layoutWf_total_le_cap hw
  have hhdr := layoutWf_hdrAddr_toNat hw
  have hdb := layoutWf_dataBase_toNat hw
  have hcap := hw.2.2.1
  have hde_lt : st.dataEnd.toNat < 2 ^ 64 := by
    unfold heapBytes metaBytes pageSize pageStride at *; omega
  have hp_lt_end : pidx * pageSize + pageSize ≤ pageSize * st.numPages := by
    have h1 : (pidx + 1) * pageSize ≤ st.numPages * pageSize := Nat.mul_le_mul_right pageSize hp
    rw [Nat.succ_mul, Nat.mul_comm st.numPages pageSize] at h1; exact h1
  have hp_toNat : (st.pageAddr pidx + BitVec.ofNat 64 (slot * slabStride sc)).toNat =
      st.dataBase.toNat + pidx * pageSize + slot * slabStride sc := by
    rw [BitVec.toNat_add, hpa, BitVec.toNat_ofNat]
    unfold pageSize at *; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hoff : (st.pageAddr pidx + BitVec.ofNat 64 (slot * slabStride sc)).toNat -
      st.dataBase.toNat = pidx * pageSize + slot * slabStride sc := by omega
  have hidx_eq : ((st.pageAddr pidx + BitVec.ofNat 64 (slot * slabStride sc)).toNat -
      st.dataBase.toNat) >>> pageShift = pidx := by
    rw [hoff, Nat.shiftRight_eq_div_pow]; unfold pageShift pageSize at *; omega
  have hpo_eq : ((st.pageAddr pidx + BitVec.ofNat 64 (slot * slabStride sc)).toNat -
      st.dataBase.toNat) &&& pageMask = slot * slabStride sc := by
    rw [hoff]; unfold pageMask pageSize at *
    have : (4095 : Nat) = 2 ^ 12 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hslot_al : (slot * slabStride sc) % 16 = 0 := by
    rw [Nat.mul_mod, hal, Nat.mul_zero, Nat.zero_mod]
  refine ⟨hslot_le, hp_toNat, by omega, by rw [hp_toNat, hde]; unfold pageSize at *; omega,
    fun hz => by have := congrArg BitVec.toNat hz; rw [hp_toNat] at this; simp at this; omega,
    by rw [hp_toNat]; unfold pageSize; omega,
    by rw [hp_toNat]; unfold pageSize at *; omega,
    hidx_eq, hpo_eq⟩

/-- Every live pointer `st.liveAt p = some cap` under `st.Wf` satisfies 16-byte alignment,
non-nullness, `16 ≤ cap`, `cap % 16 = 0`, and `p.toNat + cap < 2^64`. -/
public theorem liveAt_some_bounds {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hwf : st.Wf h poolBase poolCap) {p : BitVec 64} {cap : Nat}
    (hlive : st.liveAt p = some cap) :
    p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ 16 ≤ cap ∧ cap % 16 = 0 ∧ p.toNat + cap < 2 ^ 64 := by
  have hlay := hwf.1
  have hbw := hwf.2.1.1
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdb336 := layoutWf_dataBase_ge_336 hlay
  have hdb_al := layoutWf_dataBase_align16 hlay
  have hde := layoutWf_dataEnd_toNat hlay
  have hde_lt : st.dataEnd.toNat < 2 ^ 64 := by
    have htot := layoutWf_total_le_cap hlay
    have hhdr := layoutWf_hdrAddr_toNat hlay
    have hdb := layoutWf_dataBase_toNat hlay
    have hcap := hlay.2.2.1
    unfold heapBytes metaBytes pageSize pageStride at *; omega
  unfold HeapState.liveAt at hlive
  split at hlive
  · rename_i hrange
    dsimp only at hlive
    have hpnz : p ≠ 0#64 := fun hz => by rw [hz] at hrange; simp at hrange; omega
    let off := p.toNat - st.dataBase.toNat
    let pidx := off >>> pageShift
    let po := off &&& pageMask
    have hpidx_lt : pidx < st.pages.length := by
      have h1 : off < pageSize * st.numPages := by omega
      dsimp only [pidx]; rw [Nat.shiftRight_eq_div_pow]; unfold pageShift pageSize at *; omega
    have hpo_eq : po = off % 4096 := by
      dsimp only [po]; unfold pageMask
      have : (4095 : Nat) = 2 ^ 12 - 1 := rfl
      rw [this, Nat.and_two_pow_sub_one_eq_mod]
    have hpidx_eq : pidx = off / 4096 := by
      dsimp only [pidx]; rw [Nat.shiftRight_eq_div_pow]; rfl
    have hp_nat : p.toNat = st.dataBase.toNat + pidx * 4096 + po := by omega
    rw [List.getElem?_eq_getElem hpidx_lt, ← getD_eq_getElem_pm st.pages hpidx_lt] at hlive
    dsimp only at hlive
    by_cases hlg : (st.pages.getD pidx default).state = pageLarge ∧ po = 0
    · rw [ite_eq_left hlg] at hlive
      have hcap_eq := (Option.some.inj hlive).symm
      have hlb := (hbw pidx hpidx_lt).2.2.1 hlg.1
      rw [hlg.2, Nat.add_zero] at hp_nat
      rw [hcap_eq]
      have hmul_le : (pidx + (st.pages.getD pidx default).run_pages.toNat) * pageSize ≤
          pageSize * st.numPages := by
        rw [Nat.mul_comm pageSize st.numPages]
        exact Nat.mul_le_mul_right pageSize (by omega)
      rw [Nat.add_mul] at hmul_le
      have hcomm : pageSize * st.numPages = st.numPages * pageSize := Nat.mul_comm _ _
      have hrp1 := hlb.1
      unfold pageSize at *
      exact ⟨hpnz, by omega, by omega, by omega, by omega⟩
    · rw [ite_eq_right hlg] at hlive
      by_cases hsl : (st.pages.getD pidx default).state = pageSlab
      · rw [ite_eq_left hsl] at hlive
        split at hlive
        · rename_i hcond
          have hcap_eq := (Option.some.inj hlive).symm
          have hsc := ((hbw pidx hpidx_lt).2.2.2 hsl).1
          have hge16 := slabStride_ge_16 hsc
          have hal := slabStride_align16 (st.pages.getD pidx default).sc_or_ord.toNat
          have hfit := slabCount_mul_stride_le_4096 hsc
          have hpo_mul : po = po / slabStride (st.pages.getD pidx default).sc_or_ord.toNat *
              slabStride (st.pages.getD pidx default).sc_or_ord.toNat := by
            have hd := Nat.div_add_mod' po (slabStride (st.pages.getD pidx default).sc_or_ord.toNat)
            rw [hcond.1, Nat.add_zero] at hd; exact hd.symm
          have hslot_le : po + slabStride (st.pages.getD pidx default).sc_or_ord.toNat ≤ 4096 := by
            have h1 := Nat.mul_le_mul_right
              (slabStride (st.pages.getD pidx default).sc_or_ord.toNat) hcond.2.1
            rw [Nat.succ_mul, ← hpo_mul] at h1
            unfold pageSize at hfit; omega
          have hpo_al : po % 16 = 0 := by
            rw [hpo_mul, Nat.mul_mod, hal, Nat.mul_zero, Nat.zero_mod]
          have hmul_le : pidx * 4096 + 4096 ≤ pageSize * st.numPages := by
            have h1 : (pidx + 1) * 4096 ≤ st.numPages * 4096 :=
              Nat.mul_le_mul_right 4096 (by omega)
            rw [Nat.succ_mul, Nat.mul_comm st.numPages 4096] at h1
            unfold pageSize; exact h1
          refine ⟨hpnz, by omega, hcap_eq ▸ hge16, hcap_eq ▸ hal, ?_⟩
          rw [hcap_eq]; unfold pageSize at hde; omega
        · nomatch hlive
      · rw [ite_eq_right hsl] at hlive; nomatch hlive
  · nomatch hlive

/-- Exact `liveAt` evaluation at a valid slab slot address. -/
public theorem liveAt_at_slabSlot {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hw : st.LayoutWf h poolBase poolCap) {pidx sc slot : Nat}
    (hp : pidx < st.numPages) (hsc : sc < numClasses) (hs : slot < slabCount sc)
    (hsl : (st.pages.getD pidx default).state = pageSlab)
    (hpm_sc : (st.pages.getD pidx default).sc_or_ord.toNat = sc) :
    st.liveAt (st.pageAddr pidx + BitVec.ofNat 64 (slot * slabStride sc)) =
      if (st.pages.getD pidx default).isSlotFree slot then none else some (slabStride sc) := by
  have hplen : st.pages.length = st.numPages := hw.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ⟨_, _, hlo, hhi, _, _, _, hidx_eq, hpo_eq⟩ := layoutWf_slabSlot_toNat hw hp hsc hs
  have hpos := slabStride_pos sc
  unfold HeapState.liveAt
  rw [ite_eq_left ⟨hlo, hhi⟩]; dsimp only
  rw [hidx_eq, hpo_eq, List.getElem?_eq_getElem (by omega : pidx < st.pages.length),
    ← getD_eq_getElem_pm st.pages (by omega)]
  dsimp only
  have hnl : (st.pages.getD pidx default).state ≠ pageLarge := by rw [hsl]; decide
  rw [ite_eq_right (fun h => hnl h.1), ite_eq_left hsl, hpm_sc]
  have hmod : (slot * slabStride sc) % slabStride sc = 0 := Nat.mul_mod_left slot _
  have hdiv : (slot * slabStride sc) / slabStride sc = slot := Nat.mul_div_cancel slot hpos
  rw [hmod, hdiv]
  cases hf : (st.pages.getD pidx default).isSlotFree slot <;> simp [hs]

private theorem liveAt_ne_slot_of_addr_ne {st : HeapState} {h poolBase : BitVec 64}
    {poolCap idx sc slot : Nat} {p : BitVec 64}
    (hw : st.LayoutWf h poolBase poolCap) (hidx : idx < st.numPages) (hsc : sc < numClasses)
    (hs : slot < slabCount sc)
    (hrange : st.dataBase.toNat ≤ p.toNat ∧ p.toNat < st.dataEnd.toNat)
    (hpeq : p ≠ st.pageAddr idx + BitVec.ofNat 64 (slot * slabStride sc))
    (heq : (p.toNat - st.dataBase.toNat) >>> pageShift = idx)
    (hmod0 : ((p.toNat - st.dataBase.toNat) &&& pageMask) % slabStride sc = 0) :
    ((p.toNat - st.dataBase.toNat) &&& pageMask) / slabStride sc ≠ slot := fun hs_eq =>
  hpeq (BitVec.eq_of_toNat_eq (by
    have ⟨_, hp0_nat, _⟩ := layoutWf_slabSlot_toNat hw hidx hsc hs
    have hdiv : (p.toNat - st.dataBase.toNat) / 4096 = idx := by
      rwa [Nat.shiftRight_eq_div_pow] at heq
    have hmod :
        (p.toNat - st.dataBase.toNat) % 4096 = (p.toNat - st.dataBase.toNat) &&& pageMask := by
      unfold pageMask; rw [show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have hpo_mul : (p.toNat - st.dataBase.toNat) &&& pageMask = slot * slabStride sc := by
      have := Nat.div_add_mod' ((p.toNat - st.dataBase.toNat) &&& pageMask) (slabStride sc)
      rw [hs_eq, hmod0] at this; omega
    rw [hp0_nat]; unfold pageSize; omega))

private theorem liveAt_single_page_eq {st st' : HeapState} {h poolBase : BitVec 64}
    {poolCap idx : Nat}
    (hw : st.LayoutWf h poolBase poolCap) (hdb : st'.dataBase = st.dataBase)
    (hde : st'.dataEnd = st.dataEnd) (hlen : st'.pages.length = st.pages.length)
    (hother : ∀ j, j < st.pages.length → j ≠ idx →
      (st'.pages.getD j default).state = (st.pages.getD j default).state ∧
      (st'.pages.getD j default).sc_or_ord = (st.pages.getD j default).sc_or_ord ∧
      (st'.pages.getD j default).run_pages = (st.pages.getD j default).run_pages ∧
      (st'.pages.getD j default).bm = (st.pages.getD j default).bm)
    {p : BitVec 64}
    (hpage : st.dataBase.toNat ≤ p.toNat ∧ p.toNat < st.dataEnd.toNat →
      (p.toNat - st.dataBase.toNat) >>> pageShift = idx →
      let po := (p.toNat - st.dataBase.toNat) &&& pageMask
      let pm' := st'.pages.getD idx default
      let pm := st.pages.getD idx default
      (if pm'.state = pageLarge ∧ po = 0 then some (pm'.run_pages.toNat * pageSize)
       else if pm'.state = pageSlab then
         if po % slabStride pm'.sc_or_ord.toNat = 0 ∧
            po / slabStride pm'.sc_or_ord.toNat < slabCount pm'.sc_or_ord.toNat ∧
            !pm'.isSlotFree (po / slabStride pm'.sc_or_ord.toNat) then
           some (slabStride pm'.sc_or_ord.toNat)
         else none
       else none) =
      (if pm.state = pageLarge ∧ po = 0 then some (pm.run_pages.toNat * pageSize)
       else if pm.state = pageSlab then
         if po % slabStride pm.sc_or_ord.toNat = 0 ∧
            po / slabStride pm.sc_or_ord.toNat < slabCount pm.sc_or_ord.toNat ∧
            !pm.isSlotFree (po / slabStride pm.sc_or_ord.toNat) then
           some (slabStride pm.sc_or_ord.toNat)
         else none
       else none)) :
    st'.liveAt p = st.liveAt p := by
  have hplen := layoutWf_pages_len hw; have hde_nat := layoutWf_dataEnd_toNat hw
  unfold HeapState.liveAt; rw [hdb, hde]; split
  · rename_i hrange; dsimp only
    have hp_lt : (p.toNat - st.dataBase.toNat) >>> pageShift < st.pages.length := by
      rw [Nat.shiftRight_eq_div_pow]; unfold pageShift pageSize at *; omega
    have hp_lt' : (p.toNat - st.dataBase.toNat) >>> pageShift < st'.pages.length := by omega
    rw [List.getElem?_eq_getElem hp_lt', List.getElem?_eq_getElem hp_lt]; dsimp only
    by_cases heq : (p.toNat - st.dataBase.toNat) >>> pageShift = idx
    · rw [← getD_eq_getElem_pm st'.pages hp_lt', ← getD_eq_getElem_pm st.pages hp_lt, heq]
      exact hpage hrange heq
    · have ⟨m1, m2, m3, m4⟩ := hother _ hp_lt heq
      rw [getD_eq_getElem_pm st'.pages hp_lt', getD_eq_getElem_pm st.pages hp_lt] at m1 m2 m3 m4
      simp only [m1, m2, m3, C0PageMeta.isSlotFree, m4]; rfl
  · rfl

/-- Exact `liveAt` update when clearing bit `slot` (allocating) on an active slab page `idx`. -/
public theorem liveAt_slab_alloc_slot {st st' : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hw : st.LayoutWf h poolBase poolCap) (hdb : st'.dataBase = st.dataBase)
    (hde : st'.dataEnd = st.dataEnd) (hlen : st'.pages.length = st.pages.length)
    {idx sc slot : Nat} (hidx : idx < st.numPages)
    (hsc : sc < numClasses) (hs : slot < slabCount sc)
    (hother : ∀ j, j < st.pages.length → j ≠ idx →
      (st'.pages.getD j default).state = (st.pages.getD j default).state ∧
      (st'.pages.getD j default).sc_or_ord = (st.pages.getD j default).sc_or_ord ∧
      (st'.pages.getD j default).run_pages = (st.pages.getD j default).run_pages ∧
      (st'.pages.getD j default).bm = (st.pages.getD j default).bm)
    (hold_sl : (st.pages.getD idx default).state = pageSlab)
    (hold_sc : (st.pages.getD idx default).sc_or_ord.toNat = sc)
    (hnew_sl : (st'.pages.getD idx default).state = pageSlab)
    (hnew_sc : (st'.pages.getD idx default).sc_or_ord.toNat = sc)
    (hbm : c0ArrToBm (st'.pages.getD idx default).bm =
      bmClear (c0ArrToBm (st.pages.getD idx default).bm) slot) :
    st'.liveAt =
      st.liveAt.insert (st.pageAddr idx + BitVec.ofNat 64 (slot * slabStride sc))
        (slabStride sc) := by
  have hplen := layoutWf_pages_len hw; have hpos := slabStride_pos sc
  have ⟨_, _, hlo0, hhi0, _, _, _, hidx0, hpo0⟩ := layoutWf_slabSlot_toNat hw hidx hsc hs
  funext p; unfold AllocMap.insert
  by_cases hpeq : p = st.pageAddr idx + BitVec.ofNat 64 (slot * slabStride sc)
  · subst hpeq; rw [ite_eq_left rfl]; unfold HeapState.liveAt
    rw [hdb, hde, ite_eq_left ⟨hlo0, hhi0⟩]; dsimp only
    rw [hidx0, hpo0, List.getElem?_eq_getElem (by omega : idx < st'.pages.length),
      ← getD_eq_getElem_pm st'.pages (by omega)]; dsimp only
    have hf : (st'.pages.getD idx default).isSlotFree slot = false := by
      unfold C0PageMeta.isSlotFree; rw [bmTo256_getLsbD, hbm, bmIsSet_bmClear_self]
    simp only [hnew_sl, show pageSlab ≠ pageLarge by decide, false_and, ↓reduceIte, hnew_sc,
      Nat.mul_mod_left, Nat.mul_div_cancel slot hpos, hs, hf, Bool.not_false, and_self]
  · rw [ite_eq_right hpeq]
    refine liveAt_single_page_eq hw hdb hde hlen hother fun hrange heq => ?_
    dsimp only; simp only [hnew_sl, hold_sl, show pageSlab ≠ pageLarge by decide, false_and,
      ↓reduceIte, hnew_sc, hold_sc]
    by_cases hcond : ((p.toNat - st.dataBase.toNat) &&& pageMask) % slabStride sc = 0 ∧
        ((p.toNat - st.dataBase.toNat) &&& pageMask) / slabStride sc < slabCount sc
    · have hs_ne := liveAt_ne_slot_of_addr_ne hw hidx hsc hs hrange hpeq heq hcond.1
      have hsf : (st'.pages.getD idx default).isSlotFree
          (((p.toNat - st.dataBase.toNat) &&& pageMask) / slabStride sc) =
          (st.pages.getD idx default).isSlotFree
          (((p.toNat - st.dataBase.toNat) &&& pageMask) / slabStride sc) := by
        unfold C0PageMeta.isSlotFree
        rw [bmTo256_getLsbD, bmTo256_getLsbD, hbm, bmIsSet_bmClear_ne _ (Ne.symm hs_ne)]
      simp only [hcond.1, hcond.2, hsf]
    · rw [ite_eq_right (fun h => hcond ⟨h.1, h.2.1⟩), ite_eq_right (fun h => hcond ⟨h.1, h.2.1⟩)]

/-- Exact `liveAt` update when setting bit `slot` (freeing) on a remaining slab page `idx`. -/
public theorem liveAt_slab_free_slot {st st' : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hw : st.LayoutWf h poolBase poolCap) (hdb : st'.dataBase = st.dataBase)
    (hde : st'.dataEnd = st.dataEnd) (hlen : st'.pages.length = st.pages.length)
    {idx sc slot : Nat} (hidx : idx < st.numPages)
    (hsc : sc < numClasses) (hs : slot < slabCount sc)
    (hother : ∀ j, j < st.pages.length → j ≠ idx →
      (st'.pages.getD j default).state = (st.pages.getD j default).state ∧
      (st'.pages.getD j default).sc_or_ord = (st.pages.getD j default).sc_or_ord ∧
      (st'.pages.getD j default).run_pages = (st.pages.getD j default).run_pages ∧
      (st'.pages.getD j default).bm = (st.pages.getD j default).bm)
    (hold_sl : (st.pages.getD idx default).state = pageSlab)
    (hold_sc : (st.pages.getD idx default).sc_or_ord.toNat = sc)
    (hnew_sl : (st'.pages.getD idx default).state = pageSlab)
    (hnew_sc : (st'.pages.getD idx default).sc_or_ord.toNat = sc)
    (hbm : c0ArrToBm (st'.pages.getD idx default).bm =
      bmSet (c0ArrToBm (st.pages.getD idx default).bm) slot) :
    st'.liveAt =
      st.liveAt.erase (st.pageAddr idx + BitVec.ofNat 64 (slot * slabStride sc)) := by
  have hplen := layoutWf_pages_len hw
  have hpos := slabStride_pos sc; have hcnt_le := slabCount_le_256 sc
  have ⟨_, _, hlo0, hhi0, _, _, _, hidx0, hpo0⟩ := layoutWf_slabSlot_toNat hw hidx hsc hs
  funext p; unfold AllocMap.erase
  by_cases hpeq : p = st.pageAddr idx + BitVec.ofNat 64 (slot * slabStride sc)
  · subst hpeq; rw [ite_eq_left rfl]; unfold HeapState.liveAt
    rw [hdb, hde, ite_eq_left ⟨hlo0, hhi0⟩]; dsimp only
    rw [hidx0, hpo0, List.getElem?_eq_getElem (by omega : idx < st'.pages.length),
      ← getD_eq_getElem_pm st'.pages (by omega)]; dsimp only
    have ht : (st'.pages.getD idx default).isSlotFree slot = true := by
      unfold C0PageMeta.isSlotFree; rw [bmTo256_getLsbD, hbm, bmIsSet_bmSet_self _ (by omega)]
    simp only [hnew_sl, show pageSlab ≠ pageLarge by decide, false_and, ↓reduceIte, hnew_sc,
      Nat.mul_mod_left, Nat.mul_div_cancel slot hpos, ht,
      Bool.not_true, Bool.false_eq_true, and_false]
  · rw [ite_eq_right hpeq]
    refine liveAt_single_page_eq hw hdb hde hlen hother fun hrange heq => ?_
    dsimp only; simp only [hnew_sl, hold_sl, show pageSlab ≠ pageLarge by decide, false_and,
      ↓reduceIte, hnew_sc, hold_sc]
    by_cases hcond : ((p.toNat - st.dataBase.toNat) &&& pageMask) % slabStride sc = 0 ∧
        ((p.toNat - st.dataBase.toNat) &&& pageMask) / slabStride sc < slabCount sc
    · have hs_ne := liveAt_ne_slot_of_addr_ne hw hidx hsc hs hrange hpeq heq hcond.1
      have hsf : (st'.pages.getD idx default).isSlotFree
          (((p.toNat - st.dataBase.toNat) &&& pageMask) / slabStride sc) =
          (st.pages.getD idx default).isSlotFree
          (((p.toNat - st.dataBase.toNat) &&& pageMask) / slabStride sc) := by
        unfold C0PageMeta.isSlotFree
        rw [bmTo256_getLsbD, bmTo256_getLsbD, hbm, bmIsSet_bmSet_ne _ (Ne.symm hs_ne)]
      simp only [hcond.1, hcond.2, hsf]
    · rw [ite_eq_right (fun h => hcond ⟨h.1, h.2.1⟩), ite_eq_right (fun h => hcond ⟨h.1, h.2.1⟩)]

/-- Converting a newly allocated 1-page `pageLarge` block (`pidx`) into a fresh `pageSlab` with
slot `0` live replaces `pageAddr pidx ↦ 4096` with `pageAddr pidx ↦ slabStride sc` in `liveAt`. -/
public theorem liveAt_slab_fresh_from_large {st st' : HeapState} {h poolBase : BitVec 64}
    {poolCap : Nat}
    (hw : st.LayoutWf h poolBase poolCap) (hdb : st'.dataBase = st.dataBase)
    (hde : st'.dataEnd = st.dataEnd) (hlen : st'.pages.length = st.pages.length)
    {idx sc : Nat} (hidx : idx < st.numPages) (hsc : sc < numClasses)
    (hother : ∀ j, j < st.pages.length → j ≠ idx →
      (st'.pages.getD j default).state = (st.pages.getD j default).state ∧
      (st'.pages.getD j default).sc_or_ord = (st.pages.getD j default).sc_or_ord ∧
      (st'.pages.getD j default).run_pages = (st.pages.getD j default).run_pages ∧
      (st'.pages.getD j default).bm = (st.pages.getD j default).bm)
    (hold_lg : (st.pages.getD idx default).state = pageLarge)
    (hnew_sl : (st'.pages.getD idx default).state = pageSlab)
    (hnew_sc : (st'.pages.getD idx default).sc_or_ord.toNat = sc)
    (hbm : c0ArrToBm (st'.pages.getD idx default).bm = bmClear (bmInitLow (slabCount sc)) 0) :
    st'.liveAt = (st.liveAt.erase (st.pageAddr idx)).insert (st.pageAddr idx) (slabStride sc) := by
  have hplen := layoutWf_pages_len hw
  have hcnt2 := slabCount_ge_2 hsc; have hcnt_le := slabCount_le_256 sc
  have h0 : st.pageAddr idx = st.pageAddr idx + BitVec.ofNat 64 (0 * slabStride sc) := by
    rw [Nat.zero_mul, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  funext p; unfold AllocMap.insert AllocMap.erase
  by_cases hpeq : p = st.pageAddr idx
  · subst hpeq; rw [ite_eq_left rfl]
    have ⟨_, _, hlo, hhi, _, _, _, hidx_eq, hpo_eq⟩ :=
      layoutWf_slabSlot_toNat hw hidx hsc (by omega : 0 < slabCount sc)
    rw [← h0] at hlo hhi hidx_eq hpo_eq
    unfold HeapState.liveAt; rw [hdb, hde, ite_eq_left ⟨hlo, hhi⟩]; dsimp only
    rw [hidx_eq, hpo_eq, List.getElem?_eq_getElem (by omega : idx < st'.pages.length),
      ← getD_eq_getElem_pm st'.pages (by omega)]; dsimp only
    have hf : (st'.pages.getD idx default).isSlotFree 0 = false := by
      unfold C0PageMeta.isSlotFree; rw [bmTo256_getLsbD, hbm, bmIsSet_bmClear_self]
    simp only [hnew_sl, show pageSlab ≠ pageLarge by decide, false_and, ↓reduceIte, hnew_sc,
      Nat.zero_mul, Nat.zero_mod, Nat.zero_div, show 0 < slabCount sc by omega, hf,
      Bool.not_false, and_self]
  · rw [ite_eq_right hpeq, ite_eq_right hpeq]
    refine liveAt_single_page_eq hw hdb hde hlen hother fun hrange heq => ?_
    dsimp only
    have hpo_ne : (p.toNat - st.dataBase.toNat) &&& pageMask ≠ 0 := fun h0z => by
      have hs0 := liveAt_ne_slot_of_addr_ne hw hidx hsc (by omega : 0 < slabCount sc) hrange
        (by rwa [← h0]) heq (by rw [h0z]; simp)
      rw [h0z, Nat.zero_div] at hs0; exact hs0 rfl
    simp only [hnew_sl, hold_lg, show pageSlab ≠ pageLarge by decide,
      show pageLarge ≠ pageSlab by decide, hpo_ne, and_false, ↓reduceIte, hnew_sc]
    split
    · rename_i hcond; exfalso
      have hs_ne0 := liveAt_ne_slot_of_addr_ne hw hidx hsc (by omega : 0 < slabCount sc) hrange
        (by rwa [← h0]) heq hcond.1
      have ht : (st'.pages.getD idx default).isSlotFree
          (((p.toNat - st.dataBase.toNat) &&& pageMask) / slabStride sc) = true := by
        unfold C0PageMeta.isSlotFree
        rw [bmTo256_getLsbD, hbm, bmIsSet_bmClear_ne _ (Ne.symm hs_ne0),
          bmIsSet_bmInitLow, Nat.min_eq_left hcnt_le, decide_eq_true hcond.2.1]
      rw [ht] at hcond; exact absurd hcond.2.2 (by decide)
    · rfl

/-- Clearing the last live slot of a slab page to `pageInterior` erases that slot from `liveAt`. -/
public theorem liveAt_slab_reclaim_to_interior {st st' : HeapState} {h poolBase : BitVec 64}
    {poolCap : Nat} (hw : st.LayoutWf h poolBase poolCap) (hdb : st'.dataBase = st.dataBase)
    (hde : st'.dataEnd = st.dataEnd) (hlen : st'.pages.length = st.pages.length)
    {idx sc slot : Nat} (hidx : idx < st.numPages)
    (hsc : sc < numClasses) (hs : slot < slabCount sc)
    (hother : ∀ j, j < st.pages.length → j ≠ idx →
      (st'.pages.getD j default).state = (st.pages.getD j default).state ∧
      (st'.pages.getD j default).sc_or_ord = (st.pages.getD j default).sc_or_ord ∧
      (st'.pages.getD j default).run_pages = (st.pages.getD j default).run_pages ∧
      (st'.pages.getD j default).bm = (st.pages.getD j default).bm)
    (hold_sl : (st.pages.getD idx default).state = pageSlab)
    (hold_sc : (st.pages.getD idx default).sc_or_ord.toNat = sc)
    (hfull : bmSet (c0ArrToBm (st.pages.getD idx default).bm) slot = bmInitLow (slabCount sc))
    (hnew_int : (st'.pages.getD idx default).state = pageInterior) :
    st'.liveAt = st.liveAt.erase (st.pageAddr idx + BitVec.ofNat 64 (slot * slabStride sc)) := by
  have hplen := layoutWf_pages_len hw; have hcnt_le := slabCount_le_256 sc
  have ⟨_, _, hlo0, hhi0, _, _, _, hidx0, _⟩ := layoutWf_slabSlot_toNat hw hidx hsc hs
  funext p; unfold AllocMap.erase
  by_cases hpeq : p = st.pageAddr idx + BitVec.ofNat 64 (slot * slabStride sc)
  · subst hpeq; rw [ite_eq_left rfl]; unfold HeapState.liveAt
    rw [hdb, hde, ite_eq_left ⟨hlo0, hhi0⟩]; dsimp only
    rw [hidx0, List.getElem?_eq_getElem (by omega : idx < st'.pages.length),
      ← getD_eq_getElem_pm st'.pages (by omega)]; dsimp only
    simp only [hnew_int, show pageInterior ≠ pageLarge by decide,
      show pageInterior ≠ pageSlab by decide, false_and, ↓reduceIte]
  · rw [ite_eq_right hpeq]
    refine liveAt_single_page_eq hw hdb hde hlen hother fun hrange heq => ?_
    dsimp only
    simp only [hnew_int, hold_sl, show pageInterior ≠ pageLarge by decide,
      show pageInterior ≠ pageSlab by decide, show pageSlab ≠ pageLarge by decide,
      false_and, ↓reduceIte, hold_sc]
    symm; split
    · rename_i hcond; exfalso
      have hs_ne := liveAt_ne_slot_of_addr_ne hw hidx hsc hs hrange hpeq heq hcond.1
      have ht : (st.pages.getD idx default).isSlotFree
          (((p.toNat - st.dataBase.toNat) &&& pageMask) / slabStride sc) = true := by
        unfold C0PageMeta.isSlotFree
        rw [bmTo256_getLsbD, ← bmIsSet_bmSet_ne _ (Ne.symm hs_ne), hfull,
          bmIsSet_bmInitLow, Nat.min_eq_left hcnt_le, decide_eq_true hcond.2.1]
      rw [ht] at hcond; exact absurd hcond.2.2 (by decide)
    · rfl

/-- When `st.liveAt = AllocMap.empty`, `st.Wf` automatically upgrades to `AllocWf`. -/
public theorem allocWf_of_empty {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hwf : st.Wf h poolBase poolCap) (hempty : st.liveAt = AllocMap.empty) :
    AllocWf st h poolBase poolCap := by
  have hnl := all_nonlive_of_liveAt_empty hwf hempty
  refine ⟨hwf, ?_, ?_⟩
  · intro i hi hsl; exact absurd hsl (hnl i hi).2
  · intro i hi hlg; exact absurd hlg (hnl i hi).1

/-- Pure-Lean teardown for `AllocHeapInv`: collapses empty heap back to raw `region`. -/
public theorem AllocHeapInv.destroy {h poolBase : BitVec 64} {poolCap : Nat} {m : Mem 64}
    (hm : AllocHeapInv h poolBase poolCap AllocMap.empty m) :
    region poolBase poolCap m :=
  HeapInv.destroy hm.toHeapInv

/-- Helper: extracting `pageLarge` descriptor info from `st.liveAt (st.pageAddr i) = some cap`
when `pageSize ≤ cap`. -/
private theorem pageLarge_of_liveAt_ge_4096 {st : HeapState} {h poolBase : BitVec 64}
    {poolCap i cap : Nat} (hwf : st.Wf h poolBase poolCap) (hi : i < st.numPages)
    (hge : pageSize ≤ cap) (hlive : st.liveAt (st.pageAddr i) = some cap) :
    (st.pages.getD i default).state = pageLarge ∧
    (st.pages.getD i default).run_pages.toNat * pageSize = cap := by
  have hlay := hwf.1
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpa := layoutWf_pageAddr_toNat hlay (Nat.le_of_lt hi)
  have hde := layoutWf_dataEnd_toNat hlay
  unfold HeapState.liveAt at hlive
  rw [ite_eq_left (by rw [hpa, hde]; unfold pageSize; omega)] at hlive
  dsimp only at hlive
  have hoff : (st.pageAddr i).toNat - st.dataBase.toNat = i * 4096 := by
    rw [hpa]; unfold pageSize; omega
  have hidx_eq : ((st.pageAddr i).toNat - st.dataBase.toNat) >>> pageShift = i := by
    rw [hoff, Nat.shiftRight_eq_div_pow]; unfold pageShift; omega
  have hpo_eq : ((st.pageAddr i).toNat - st.dataBase.toNat) &&& pageMask = 0 := by
    rw [hoff]; unfold pageMask
    have : (4095 : Nat) = 2 ^ 12 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]; omega
  rw [hidx_eq, hpo_eq, List.getElem?_eq_getElem (by omega : i < st.pages.length),
    ← getD_eq_getElem_pm st.pages (by omega)] at hlive
  dsimp only at hlive
  by_cases hlg : (st.pages.getD i default).state = pageLarge
  · rw [ite_eq_left ⟨hlg, rfl⟩] at hlive
    exact ⟨hlg, Option.some.inj hlive⟩
  · rw [ite_eq_right (fun h => hlg h.1)] at hlive
    by_cases hsl : (st.pages.getD i default).state = pageSlab
    · rw [ite_eq_left hsl] at hlive
      split at hlive
      · have heq := Option.some.inj hlive
        have hle := slabStride_le_2048 (st.pages.getD i default).sc_or_ord.toNat
        unfold pageSize at hge; omega
      · nomatch hlive
    · rw [ite_eq_right hsl] at hlive; nomatch hlive

/-- Helper: extracting `pageSlab` descriptor info from `st.liveAt` returning `some (<= 2048)`. -/
public theorem pageSlab_of_liveAt_le_2048 {st : HeapState} {h poolBase : BitVec 64}
    {poolCap i sc s : Nat} (hwf : st.Wf h poolBase poolCap) (hi : i < st.numPages)
    (hsc : sc < numClasses) (hs : s < slabCount sc)
    (hlive : st.liveAt (st.pageAddr i + BitVec.ofNat 64 (s * slabStride sc)) =
      some (slabStride sc)) :
    (st.pages.getD i default).state = pageSlab ∧
    (st.pages.getD i default).sc_or_ord.toNat = sc := by
  have hlay := hwf.1
  have hbw := hwf.2.1.1
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ⟨_, _, hlo, hhi, _, _, _, hidx_eq, hpo_eq⟩ := layoutWf_slabSlot_toNat hlay hi hsc hs
  unfold HeapState.liveAt at hlive
  rw [ite_eq_left ⟨hlo, hhi⟩] at hlive; dsimp only at hlive
  rw [hidx_eq, hpo_eq, List.getElem?_eq_getElem (by omega : i < st.pages.length),
    ← getD_eq_getElem_pm st.pages (by omega)] at hlive
  dsimp only at hlive
  by_cases hlg : (st.pages.getD i default).state = pageLarge ∧ s * slabStride sc = 0
  · rw [ite_eq_left hlg] at hlive
    have heq := Option.some.inj hlive
    have hrp := ((hbw i (by omega)).2.2.1 hlg.1).1
    have hle := slabStride_le_2048 sc
    unfold pageSize at heq; omega
  · rw [ite_eq_right hlg] at hlive
    by_cases hsl : (st.pages.getD i default).state = pageSlab
    · rw [ite_eq_left hsl] at hlive
      split at hlive
      · have heq := Option.some.inj hlive
        have hsc' := ((hbw i (by omega)).2.2.2 hsl).1
        exact ⟨hsl, slabStride_inj hsc' hsc heq⟩
      · nomatch hlive
    · rw [ite_eq_right hsl] at hlive; nomatch hlive

/-- Black-box preservation of `SlabFreeBitWf` when `st'.SameLayout st` and `st'.liveAt` agrees
with `st.liveAt` on every address outside `st.pageAddr pidx` (where `st'.pages[pidx]` is not
`pageSlab`). -/
public theorem slabFreeBitWf_of_buddy_op {st st' : HeapState} {h poolBase : BitVec 64}
    {poolCap pidx : Nat}
    (hwf : st.Wf h poolBase poolCap) (hwf' : st'.Wf h poolBase poolCap)
    (hsfb : SlabFreeBitWf st.pages) (hsame : st'.SameLayout st)
    (hpidx : pidx < st.numPages)
    (hnot_slab : (st'.pages.getD pidx default).state ≠ pageSlab)
    (hagree : ∀ p : BitVec 64, p ≠ st.pageAddr pidx → st'.liveAt p = st.liveAt p) :
    SlabFreeBitWf st'.pages := by
  have hlay := hwf.1
  have hlay' := hwf'.1
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hplen' : st'.pages.length = st'.numPages := hlay'.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnp_eq : st'.numPages = st.numPages := by
    unfold HeapState.numPages; rw [(sameLayout_symm hsame).2.2.2.2.2.2.2.2.2.2.1]
  have hdb_eq : st'.dataBase = st.dataBase := (sameLayout_symm hsame).2.2.2.2.2.1
  have hpa_eq : ∀ j, st'.pageAddr j = st.pageAddr j := fun j => by
    unfold HeapState.pageAddr; rw [hdb_eq]
  have hsl_eq : st'.slabLists = st.slabLists := (sameLayout_symm hsame).2.2.2.2.2.2.2.2.2.2.2.2.1
  intro i hi hsl'
  have hi_ne : i ≠ pidx := fun heq => hnot_slab (heq ▸ hsl')
  have hswf' := (hwf'.2.1.1 i hi).2.2.2 hsl'
  rcases hswf' with ⟨hsc', _, ⟨s0, hs0_lt, hs0_f⟩, hup'⟩
  let sc := (st'.pages.getD i default).sc_or_ord.toNat
  have hpos := slabStride_pos sc
  have hi_np' : i < st'.numPages := by rw [← hplen']; exact hi
  have hi_np : i < st.numPages := by rw [← hnp_eq]; exact hi_np'
  have hi_len : i < st.pages.length := by rw [hplen]; exact hi_np
  have hp_ne : ∀ s, s < slabCount sc →
      st'.pageAddr i + BitVec.ofNat 64 (s * slabStride sc) ≠ st.pageAddr pidx := by
    intro s hs heq
    have h1 := congrArg BitVec.toNat heq
    have ⟨hfit_s, hto_s, _, _, _, _, _, _, _⟩ :=
      layoutWf_slabSlot_toNat hlay' (pidx := i) hi_np' hsc' hs
    rw [hto_s, hdb_eq, layoutWf_pageAddr_toNat hlay (Nat.le_of_lt hpidx)] at h1
    have hlt_pg : s * slabStride sc < 4096 := by
      dsimp only [sc] at hpos ⊢; unfold pageSize at hfit_s; omega
    dsimp only [sc] at hlt_pg; unfold pageSize at h1; omega
  -- Witness `st.pages[i]` is also `pageSlab` of exact same class `sc`.
  have hl0' : st'.liveAt (st'.pageAddr i + BitVec.ofNat 64 (s0 * slabStride sc)) =
      some (slabStride sc) := by
    rw [liveAt_at_slabSlot hlay' hi_np' hsc' hs0_lt hsl' rfl]
    unfold C0PageMeta.isSlotFree; rw [hs0_f]; rfl
  have hl0 : st.liveAt (st.pageAddr i + BitVec.ofNat 64 (s0 * slabStride sc)) =
      some (slabStride sc) := by
    rw [← hpa_eq i, ← hagree _ (hp_ne s0 hs0_lt)]; exact hl0'
  have ⟨hsl, hsc_eq⟩ := pageSlab_of_liveAt_le_2048 hwf hi_np hsc' hs0_lt hl0
  have hup := ((hwf.2.1.1 i hi_len).2.2.2 hsl).2.2.2
  rw [hsc_eq] at hup
  -- Prove `bmTo256 (st'.pages[i].bm) = bmTo256 (st.pages[i].bm)` bit-for-bit!
  have hbm_eq : bmTo256 (st'.pages.getD i default).bm = bmTo256 (st.pages.getD i default).bm := by
    apply BitVec.eq_of_getLsbD_eq; intro s hs256
    by_cases hslt : s < slabCount sc
    · have hl_eq := hagree _ (hp_ne s hslt)
      rw [liveAt_at_slabSlot hlay' hi_np' hsc' hslt hsl' rfl, hpa_eq i,
        liveAt_at_slabSlot hlay hi_np hsc' hslt hsl hsc_eq] at hl_eq
      unfold C0PageMeta.isSlotFree at hl_eq
      cases h1 : (bmTo256 (st'.pages.getD i default).bm).getLsbD s <;>
        cases h2 : (bmTo256 (st.pages.getD i default).bm).getLsbD s <;> simp_all
    · have hge_sc : slabCount (st'.pages.getD i default).sc_or_ord.toNat ≤ s := by
        dsimp only [sc] at hslt; omega
      rw [hup' s hge_sc hs256, hup s hge_sc hs256]
  have hmem' := (hwf'.2.1.2.2.2.1 ⟨sc, hsc'⟩).2.2.2 i
  have hmem := (hwf.2.1.2.2.2.1 ⟨sc, hsc'⟩).2.2.2 i
  have hfc_iff : 0 < (st'.pages.getD i default).free_cnt.toNat ↔
      0 < (st.pages.getD i default).free_cnt.toNat := by
    constructor
    · intro hpos'
      have hm' : i ∈ st'.slabLists ⟨sc, hsc'⟩ := hmem'.mpr ⟨hi, hsl', rfl, hpos'⟩
      rw [hsl_eq] at hm'
      exact (hmem.mp hm').2.2.2
    · intro hpos0
      have hm0 : i ∈ st.slabLists ⟨sc, hsc'⟩ := hmem.mpr ⟨hi_len, hsl, hsc_eq, hpos0⟩
      rw [← hsl_eq] at hm0
      exact (hmem'.mp hm0).2.2.2
  rw [hfc_iff, hbm_eq]
  exact hsfb i hi_len hsl

public theorem liveAt_pageAddr_of_large {st : HeapState} {h poolBase : BitVec 64}
    {poolCap i : Nat} (hw : st.LayoutWf h poolBase poolCap) (hi : i < st.pages.length)
    (hlg : (st.pages.getD i default).state = pageLarge) :
    st.liveAt (st.pageAddr i) = some ((st.pages.getD i default).run_pages.toNat * pageSize) := by
  have hplen := layoutWf_pages_len hw
  have hpa := layoutWf_pageAddr_toNat hw (by omega : i ≤ st.numPages)
  have hde := layoutWf_dataEnd_toNat hw
  unfold HeapState.liveAt; rw [ite_eq_left (by rw [hpa, hde]; unfold pageSize; omega)]; dsimp only
  have hoff : (st.pageAddr i).toNat - st.dataBase.toNat = i * 4096 := by
    rw [hpa]; unfold pageSize; omega
  have hidx_eq : ((st.pageAddr i).toNat - st.dataBase.toNat) >>> pageShift = i := by
    rw [hoff, Nat.shiftRight_eq_div_pow]; unfold pageShift; omega
  have hpo_eq : ((st.pageAddr i).toNat - st.dataBase.toNat) &&& pageMask = 0 := by
    rw [hoff]; unfold pageMask
    rw [show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  rw [hidx_eq, hpo_eq, List.getElem?_eq_getElem hi, ← getD_eq_getElem_pm st.pages hi]; dsimp only
  rw [ite_eq_left ⟨hlg, rfl⟩]

private theorem largeDyadic_at_ne {st st' : HeapState} {h poolBase : BitVec 64}
    {poolCap pidx i : Nat} (hwf : st.Wf h poolBase poolCap) (hwf' : st'.Wf h poolBase poolCap)
    (hldy : LargeDyadicWf st.pages) (hsame : st'.SameLayout st) (hp : pidx < st.numPages)
    (hagree : ∀ p, p ≠ st.pageAddr pidx → st'.liveAt p = st.liveAt p)
    (hi : i < st'.pages.length) (hne : i ≠ pidx)
    (hlg' : (st'.pages.getD i default).state = pageLarge) :
    ∃ ord < numOrders, (st'.pages.getD i default).run_pages.toNat = 1 <<< ord ∧
      i % (1 <<< ord) = 0 := by
  have hplen := layoutWf_pages_len hwf.1; have hplen' := layoutWf_pages_len hwf'.1
  have hnp_eq : st'.numPages = st.numPages := by
    unfold HeapState.numPages; rw [(sameLayout_symm hsame).2.2.2.2.2.2.2.2.2.2.1]
  have hdb_eq : st'.dataBase = st.dataBase := (sameLayout_symm hsame).2.2.2.2.2.1
  have hpa_eq : st'.pageAddr i = st.pageAddr i := by unfold HeapState.pageAddr; rw [hdb_eq]
  have hpa_ne : st.pageAddr i ≠ st.pageAddr pidx := fun heq => by
    have h1 := congrArg BitVec.toNat heq
    rw [layoutWf_pageAddr_toNat hwf.1 (by omega : i ≤ st.numPages),
      layoutWf_pageAddr_toNat hwf.1 (Nat.le_of_lt hp)] at h1; unfold pageSize at h1; omega
  have hlb' := (hwf'.2.1.1 i hi).2.2.1 hlg'
  have hlive_i :
      st.liveAt (st.pageAddr i) = some ((st'.pages.getD i default).run_pages.toNat * pageSize) := by
    rw [← hagree _ hpa_ne, ← hpa_eq]; exact liveAt_pageAddr_of_large hwf'.1 hi hlg'
  have ⟨hlg0, hrp0⟩ := pageLarge_of_liveAt_ge_4096 hwf (by omega)
    (by have := hlb'.1; unfold pageSize; omega) hlive_i
  obtain ⟨ord0, ho0, hr0, ha0⟩ := hldy i (by omega) hlg0
  exact ⟨ord0, ho0, (show (st'.pages.getD i default).run_pages.toNat =
    (st.pages.getD i default).run_pages.toNat by unfold pageSize at hrp0; omega).trans hr0, ha0⟩

/-- Black-box preservation of `AllocWf` across a successful `c0_buddy_alloc` step. -/
public theorem allocWf_of_buddy_alloc {st st' : HeapState} {h poolBase : BitVec 64}
    {poolCap pidx ord : Nat}
    (hawf : AllocWf st h poolBase poolCap) (hwf' : st'.Wf h poolBase poolCap)
    (hsame : st'.SameLayout st) (hord : ord < numOrders)
    (hp : pidx < st.numPages) (halign : pidx % (1 <<< ord) = 0)
    (hlg_p : (st'.pages.getD pidx default).state = pageLarge)
    (hrp_p : (st'.pages.getD pidx default).run_pages = BitVec.ofNat 32 (1 <<< ord))
    (hlive' : st'.liveAt = st.liveAt.insert (st.pageAddr pidx) ((1 <<< ord) * pageSize)) :
    AllocWf st' h poolBase poolCap := by
  have hagree : ∀ p, p ≠ st.pageAddr pidx → st'.liveAt p = st.liveAt p := fun p hne => by
    rw [hlive', AllocMap.insert_ne _ hne]
  refine ⟨hwf',
    slabFreeBitWf_of_buddy_op hawf.1 hwf' hawf.2.1 hsame hp (by rw [hlg_p]; decide) hagree,
    fun i hi hlg' => ?_⟩
  by_cases hieq : i = pidx
  · subst hieq
    refine ⟨ord, hord, ?_, halign⟩
    rw [hrp_p, ofNat32_toNat_of_lt (by
      rw [shiftLeft_one_eq_pow]
      exact Nat.pow_lt_pow_right (by decide) (by unfold numOrders at hord; omega))]
  · exact largeDyadic_at_ne hawf.1 hwf' hawf.2.2 hsame hp hagree hi hieq hlg'

/-- Black-box preservation of `AllocWf` across a `c0_buddy_free` step (when `st.pages[pidx]` was
`pageLarge` or `pageInterior`). -/
public theorem allocWf_of_buddy_free {st st' : HeapState} {h poolBase : BitVec 64}
    {poolCap pidx : Nat}
    (hawf : AllocWf st h poolBase poolCap) (hwf' : st'.Wf h poolBase poolCap)
    (hsame : st'.SameLayout st) (hp : pidx < st.numPages)
    (hnot_slab_old : (st.pages.getD pidx default).state ≠ pageSlab)
    (hlive' : st'.liveAt = st.liveAt.erase (st.pageAddr pidx)) :
    AllocWf st' h poolBase poolCap := by
  have hplen' := layoutWf_pages_len hwf'.1
  have hnp_eq : st'.numPages = st.numPages := by
    unfold HeapState.numPages; rw [(sameLayout_symm hsame).2.2.2.2.2.2.2.2.2.2.1]
  have hdb_eq : st'.dataBase = st.dataBase := (sameLayout_symm hsame).2.2.2.2.2.1
  have hpa_eq : ∀ j, st'.pageAddr j = st.pageAddr j := fun j => by
    unfold HeapState.pageAddr; rw [hdb_eq]
  have hagree : ∀ p, p ≠ st.pageAddr pidx → st'.liveAt p = st.liveAt p := fun p hne => by
    rw [hlive', AllocMap.erase_ne _ hne]
  have hnot_slab' : (st'.pages.getD pidx default).state ≠ pageSlab := fun hsl' => by
    rcases (hwf'.2.1.1 pidx (by omega)).2.2.2 hsl' with ⟨hsc', _, ⟨s0, hs0_lt, hs0_f⟩, _⟩
    let sc := (st'.pages.getD pidx default).sc_or_ord.toNat
    have hp_np' : pidx < st'.numPages := by rw [hnp_eq]; exact hp
    have hl0' : st'.liveAt (st'.pageAddr pidx + BitVec.ofNat 64 (s0 * slabStride sc)) =
        some (slabStride sc) := by
      rw [liveAt_at_slabSlot hwf'.1 hp_np' hsc' hs0_lt hsl' rfl]
      unfold C0PageMeta.isSlotFree; rw [hs0_f]; rfl
    by_cases hs0 : s0 = 0
    · subst hs0
      rw [Nat.zero_mul, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hpa_eq pidx,
        hlive', AllocMap.erase_self] at hl0'; nomatch hl0'
    · have hne : st'.pageAddr pidx + BitVec.ofNat 64 (s0 * slabStride sc) ≠ st.pageAddr pidx :=
        fun heq => by
        have h1 := congrArg BitVec.toNat heq
        have ⟨_, hto_s, _⟩ := layoutWf_slabSlot_toNat hwf'.1 (pidx := pidx) hp_np' hsc' hs0_lt
        rw [hto_s, hdb_eq, layoutWf_pageAddr_toNat hawf.1.1 (Nat.le_of_lt hp)] at h1
        have : 0 < s0 * slabStride sc := Nat.mul_pos (by omega) (slabStride_pos sc)
        dsimp only [sc] at this; omega
      have ⟨hsl0, _⟩ := pageSlab_of_liveAt_le_2048 hawf.1 hp hsc' hs0_lt (by
        rw [← hpa_eq pidx, ← hagree _ hne]; exact hl0')
      exact hnot_slab_old hsl0
  refine ⟨hwf', slabFreeBitWf_of_buddy_op hawf.1 hwf' hawf.2.1 hsame hp hnot_slab' hagree,
    fun i hi hlg' => ?_⟩
  have hieq : i ≠ pidx := fun heq => by
    subst heq; have hl := liveAt_pageAddr_of_large hwf'.1 hi hlg'
    rw [hpa_eq i, hlive', AllocMap.erase_self] at hl; nomatch hl
  exact largeDyadic_at_ne hawf.1 hwf' hawf.2.2 hsame hp hagree hi hieq hlg'

/-- Updating `live_allocs`/`live_bytes` on `C0HeapHdr` preserves `AllocWf` and `liveAt`. -/
public theorem allocWf_update_telemetry {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hawf : AllocWf st h poolBase poolCap) (la lb : BitVec 64) :
    let hdr' := C0HeapHdr.set_live_bytes (C0HeapHdr.set_live_allocs st.hdr la) lb
    let st' : HeapState := { st with hdr := hdr' }
    AllocWf st' h poolBase poolCap ∧ st'.liveAt = st.liveAt := by
  dsimp only
  let hdr' := C0HeapHdr.set_live_bytes (C0HeapHdr.set_live_allocs st.hdr la) lb
  let st' : HeapState := { st with hdr := hdr' }
  have hgeom : SameGeom st st' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hbh := layoutWf_buddyHeads_len hawf.1.1; have hsh := layoutWf_slabHeads_len hawf.1.1
  have hlay' : st'.LayoutWf h poolBase poolCap :=
    layoutWf_of_sameGeom hawf.1.1 hgeom rfl hbh hsh
  exact ⟨⟨⟨hlay', hawf.1.2.1, hawf.1.2.2.1, hawf.1.2.2.2.1, hawf.1.2.2.2.2⟩,
    hawf.2.1, hawf.2.2⟩, rfl⟩

/-- Pure post-state lemma for updating `free_cnt` on a slab page that stays partially free. -/
public theorem slab_set_fc_preserve {h poolBase : BitVec 64} {poolCap pidx scNat : Nat}
    {st2 : HeapState} {pm0 pm2 : C0PageMeta} {bmNew : C0Arr (BitVec 64) 4} {newFc : BitVec 16}
    (hlay2 : st2.LayoutWf h poolBase poolCap) (hbm2 : st2.BuddyMetaWf)
    (hcov2 : AllPagesCovered st2.pages) (hnob2 : NoFreeBuddies st2.pages)
    (hfp2 : st2.hdr.free_pages.toNat = freePagesCount st2.pages)
    (hsfb2_o : ∀ j, j < st2.pages.length → j ≠ pidx → (st2.pages.getD j default).state = pageSlab →
      (0 < (st2.pages.getD j default).free_cnt.toNat ↔
        bmTo256 (st2.pages.getD j default).bm ≠ 0#256))
    (hldy2 : LargeDyadicWf st2.pages) (hp_lt2 : pidx < st2.pages.length)
    (hgd2 : st2.pages.getD pidx default = pm2) (hpm2_eq : pm2 = { pm0 with bm := bmNew })
    (hsl : pm0.state = pageSlab) (hsc_pm : pm0.sc_or_ord.toNat = scNat)
    (hfc_pos : 0 < pm0.free_cnt.toNat) (hfc_toNat : newFc.toNat = bmPopcount (c0ArrToBm bmNew))
    (hpop_pos : 0 < bmPopcount (c0ArrToBm bmNew))
    (hpop_lt : bmPopcount (c0ArrToBm bmNew) < slabCount scNat) (hbm_ne0 : bmTo256 bmNew ≠ 0#256) :
    let pm3 : C0PageMeta := { pm2 with free_cnt := newFc }
    let pages3 := st2.pages.set pidx pm3
    let st3 : HeapState := { st2 with pages := pages3 }
    AllocWf st3 h poolBase poolCap ∧ st3.liveAt = st2.liveAt ∧
    dataPagesMem st2.dataBase pages3 st2.pages.length =
      dataPagesMem st2.dataBase st2.pages st2.pages.length := by
  dsimp only
  let pm3 : C0PageMeta := { pm2 with free_cnt := newFc }
  let pages3 := st2.pages.set pidx pm3
  let st3 : HeapState := { st2 with pages := pages3 }
  have hsl2 : pm2.state = pageSlab := by rw [hpm2_eq]; exact hsl
  have hsc2 : pm2.sc_or_ord.toNat = scNat := by rw [hpm2_eq]; exact hsc_pm
  have hfc2 : 0 < pm2.free_cnt.toNat := by rw [hpm2_eq]; exact hfc_pos
  have hswf3 : SlabPageWf pm3 := by
    have h0 := (hbm2.1 pidx hp_lt2).2.2.2 (by rw [hgd2]; exact hsl2); rw [hgd2] at h0
    exact ⟨h0.1, by dsimp only [pm3]; rw [hsc2, hfc_toNat]; exact hpop_lt, h0.2.2.1, h0.2.2.2⟩
  have ⟨hbw3, hcov3_i, hnob3_i, hfp3⟩ := pagesBlockWf_set_slab_from_unit hbm2.1 hp_lt2 pm3
    (Or.inl (by rw [hgd2]; exact hsl2)) (by dsimp only [pm3]; exact hsl2) hswf3
  have hbh := layoutWf_buddyHeads_len hlay2; have hsh := layoutWf_slabHeads_len hlay2
  have hlay3 : st3.LayoutWf h poolBase poolCap :=
    layoutWf_of_sameGeom hlay2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ List.length_set hbh hsh
  have hbm3 : st3.BuddyMetaWf := by
    refine ⟨hbw3, ?_, hbm2.2.2.1, ?_, hbm2.2.2.2.2⟩
    · intro k
      refine ⟨PageDll.set_nonlink (hbm2.2.1 k).1 (by rw [hgd2]) (by rw [hgd2]),
        (hbm2.2.1 k).2.1, (hbm2.2.1 k).2.2.1, fun i => ?_⟩
      simp only [st3, pages3, List.length_set]
      by_cases hi : i = pidx
      · subst hi; rw [getD_set_self_pm st2.pages hp_lt2 pm3]
        have h1 := (hbm2.2.1 k).2.2.2 i; rw [hgd2] at h1; exact h1
      · rw [getD_set_ne_pm st2.pages hi pm3]; exact (hbm2.2.1 k).2.2.2 i
    · intro c
      refine ⟨PageDll.set_nonlink (hbm2.2.2.2.1 c).1 (by rw [hgd2]) (by rw [hgd2]),
        (hbm2.2.2.2.1 c).2.1, (hbm2.2.2.2.1 c).2.2.1, fun i => ?_⟩
      simp only [st3, pages3, List.length_set]
      by_cases hi : i = pidx
      · subst hi; rw [getD_set_self_pm st2.pages hp_lt2 pm3]
        have h1 := (hbm2.2.2.2.1 c).2.2.2 i; rw [hgd2] at h1
        have hpos_iff : 0 < pm3.free_cnt.toNat ↔ 0 < pm2.free_cnt.toNat := by
          dsimp only [pm3]; rw [hfc_toNat]; exact ⟨fun _ => hfc2, fun _ => hpop_pos⟩
        simpa [pm3, hpos_iff] using h1
      · rw [getD_set_ne_pm st2.pages hi pm3]; exact (hbm2.2.2.2.1 c).2.2.2 i
  have hsfb3 : SlabFreeBitWf pages3 := fun j hj hslj => by
    rw [List.length_set] at hj
    by_cases hjp : j = pidx
    · subst hjp; rw [getD_set_self_pm st2.pages hp_lt2 pm3]
      dsimp only [pm3]; rw [hfc_toNat, hpm2_eq]; exact ⟨fun _ => hbm_ne0, fun _ => hpop_pos⟩
    · rw [getD_set_ne_pm st2.pages hjp pm3] at hslj ⊢; exact hsfb2_o j hj hjp hslj
  have hldy3 : LargeDyadicWf pages3 := fun j hj hlgj => by
    rw [List.length_set] at hj
    have hjp : j ≠ pidx := fun heq => by
      subst heq; rw [getD_set_self_pm st2.pages hp_lt2 pm3] at hlgj
      dsimp only [pm3] at hlgj; rw [hsl2] at hlgj; nomatch hlgj
    rw [getD_set_ne_pm st2.pages hjp pm3] at hlgj ⊢; exact hldy2 j hj hlgj
  have hlive3 : st3.liveAt = st2.liveAt :=
    liveAt_congr rfl rfl List.length_set fun j _ => by
      by_cases hjp : j = pidx
      · subst hjp; rw [getD_set_self_pm st2.pages hp_lt2 pm3, hgd2]; exact ⟨rfl, rfl, rfl, rfl⟩
      · rw [getD_set_ne_pm st2.pages hjp pm3]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hdata3 : dataPagesMem st2.dataBase pages3 st2.pages.length =
      dataPagesMem st2.dataBase st2.pages st2.pages.length :=
    dataPagesMem_set_same_pageMem st2.dataBase st2.pages pm3
      (by rw [hgd2]; unfold pageMem; rfl) _
  exact ⟨⟨⟨hlay3, hbm3, hcov3_i hcov2, hnob3_i hnob2, by rw [hfp3]; exact hfp2⟩, hsfb3, hldy3⟩,
    hlive3, hdata3⟩

/-- Post-state helper after `c0_slab_push` / `c0_slab_unlink` preserving `AllocWf`. -/
public theorem allocWf_post_slab_dll {h poolBase : BitVec 64} {poolCap : Nat}
    {st2 st3 : HeapState} {pidx : Nat} {bmPidx : C0Arr (BitVec 64) 4}
    (hlay3 : st3.LayoutWf h poolBase poolCap) (hbm3 : st3.BuddyMetaWf)
    (hfp3_hdr : st3.hdr.free_pages = st2.hdr.free_pages)
    (hlen3 : st3.pages.length = st2.pages.length)
    (hmeta3 : ∀ j, j < st2.pages.length → j ≠ pidx →
      (st3.pages.getD j default).state = (st2.pages.getD j default).state ∧
      (st3.pages.getD j default).sc_or_ord = (st2.pages.getD j default).sc_or_ord ∧
      (st3.pages.getD j default).run_pages = (st2.pages.getD j default).run_pages ∧
      (st3.pages.getD j default).free_cnt = (st2.pages.getD j default).free_cnt ∧
      (st3.pages.getD j default).bm = (st2.pages.getD j default).bm)
    (hp3_sl : (st3.pages.getD pidx default).state = pageSlab)
    (hp3_bm : (st3.pages.getD pidx default).bm = bmPidx)
    (hp3_iff : 0 < (st3.pages.getD pidx default).free_cnt.toNat ↔ bmTo256 bmPidx ≠ 0#256)
    (hfp3_cnt : freePagesCount st3.pages = freePagesCount st2.pages)
    (hcov3 : AllPagesCovered st2.pages → AllPagesCovered st3.pages)
    (hnob3 : NoFreeBuddies st2.pages → NoFreeBuddies st3.pages)
    (hcov2 : AllPagesCovered st2.pages) (hnob2 : NoFreeBuddies st2.pages)
    (hfp2 : st2.hdr.free_pages.toNat = freePagesCount st2.pages)
    (hsfb2_o : ∀ j, j < st2.pages.length → j ≠ pidx →
      (st2.pages.getD j default).state = pageSlab →
      (0 < (st2.pages.getD j default).free_cnt.toNat ↔
        bmTo256 (st2.pages.getD j default).bm ≠ 0#256))
    (hldy2 : LargeDyadicWf st2.pages) : AllocWf st3 h poolBase poolCap := by
  refine ⟨⟨hlay3, hbm3, hcov3 hcov2, hnob3 hnob2, by rw [hfp3_hdr, hfp3_cnt]; exact hfp2⟩,
    fun j hj hslj => ?_, fun j hj hlgj => ?_⟩
  · rw [hlen3] at hj
    by_cases hjp : j = pidx
    · subst hjp; rw [hp3_bm]; exact hp3_iff
    · have ⟨m1, _, _, m4, m5⟩ := hmeta3 j hj hjp
      rw [m1] at hslj; rw [m4, m5]; exact hsfb2_o j hj hjp hslj
  · rw [hlen3] at hj
    have hjp : j ≠ pidx := fun heq => by subst heq; rw [hp3_sl] at hlgj; nomatch hlgj
    have ⟨m1, _, m3, _, _⟩ := hmeta3 j hj hjp
    rw [m1] at hlgj; rw [m3]; exact hldy2 j hj hlgj

end LeanQbe.T.Std.Alloc.Proofs.Lib
