/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Ops
public import Kraken.Mem
public import LeanQbe.T.Logic.Bytes
public import Kraken.Separation
import LeanQbe.T.Logic.MemLemmas

/-!
# Verified 8-Way Word-Tree Memory Slab (`Arisca.Proofs.FullNvMem`)

GMP-fast `Nat` arithmetic/bitwise helpers, depth-`4` 8-way 64-bit word tree (`WTree`, `32,768` B),
pure contiguous memory slab (`SlabMem`), pointwise Kraken `Mem 64` relation (`SlabMem.Rel`), and
separation-logic framing lemmas (`slabMem_rel_setBytes2`, `slabMem_sep_of_ro`, `mem_At_disjoint`).

Strictly arch-free (`0` `public section`, `0` `Arisca.Proof.*` imports, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Proofs.FullNvMem

open Std Std.ExtHashMap
open LeanQbe.T Kraken

/-! ## 1. GMP-Fast `Nat` Arithmetic & Bitwise Helpers -/

/-- Fast lookup for `2 ^ k` (`k ≤ 64`) avoiding kernel `Nat.pow` overhead. -/
@[expose] public def pow2Fast : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128
  | 8 => 256 | 9 => 512 | 10 => 1024 | 11 => 2048 | 12 => 4096 | 13 => 8192
  | 14 => 16384 | 15 => 32768 | 16 => 65536 | 17 => 131072 | 18 => 262144
  | 19 => 524288 | 20 => 1048576 | 21 => 2097152 | 22 => 4194304 | 23 => 8388608
  | 24 => 16777216 | 25 => 33554432 | 26 => 67108864 | 27 => 134217728
  | 28 => 268435456 | 29 => 536870912 | 30 => 1073741824 | 31 => 2147483648
  | 32 => 4294967296 | 33 => 8589934592 | 34 => 17179869184 | 35 => 34359738368
  | 36 => 68719476736 | 37 => 137438953472 | 38 => 274877906944 | 39 => 549755813888
  | 40 => 1099511627776 | 41 => 2199023255552 | 42 => 4398046511104 | 43 => 8796093022208
  | 44 => 17592186044416 | 45 => 35184372088832 | 46 => 70368744177664 | 47 => 140737488355328
  | 48 => 281474976710656 | 49 => 562949953421312 | 50 => 1125899906842624 | 51 => 2251799813685248
  | 52 => 4503599627370496 | 53 => 9007199254740992 | 54 => 18014398509481984
  | 55 => 36028797018963968 | 56 => 72057594037927936 | 57 => 144115188075855872
  | 58 => 288230376151711744 | 59 => 576460752303423488 | 60 => 1152921504606846976
  | 61 => 2305843009213693952 | 62 => 4611686018427387904 | 63 => 9223372036854775808
  | 64 => 18446744073709551616
  | k => 2 ^ k

public theorem pow2Fast_eq (k : Nat) : pow2Fast k = 2 ^ k := by
  by_cases h : k ≤ 64
  · revert k h; decide
  · unfold pow2Fast; split <;> first | omega | rfl

/-- Byte-lane multiplier `256 ^ k` for `k < 8`. -/
@[expose] public def pow256 : Nat → Nat
  | 0 => 1 | 1 => 256 | 2 => 65536 | 3 => 16777216
  | 4 => 4294967296 | 5 => 1099511627776 | 6 => 281474976710656
  | _ => 72057594037927936

@[expose] public def and4 (a b : Nat) : Nat :=
  (if Nat.beq (a % 2) 1 && Nat.beq (b % 2) 1 then 1 else 0) +
  (if Nat.beq ((a / 2) % 2) 1 && Nat.beq ((b / 2) % 2) 1 then 2 else 0) +
  (if Nat.beq ((a / 4) % 2) 1 && Nat.beq ((b / 4) % 2) 1 then 4 else 0) +
  (if Nat.beq ((a / 8) % 2) 1 && Nat.beq ((b / 8) % 2) 1 then 8 else 0)

@[expose] public def or4 (a b : Nat) : Nat :=
  (if Nat.beq (a % 2) 1 || Nat.beq (b % 2) 1 then 1 else 0) +
  (if Nat.beq ((a / 2) % 2) 1 || Nat.beq ((b / 2) % 2) 1 then 2 else 0) +
  (if Nat.beq ((a / 4) % 2) 1 || Nat.beq ((b / 4) % 2) 1 then 4 else 0) +
  (if Nat.beq ((a / 8) % 2) 1 || Nat.beq ((b / 8) % 2) 1 then 8 else 0)

@[expose] public def xor4 (a b : Nat) : Nat :=
  (if Nat.beq (a % 2) (b % 2) then 0 else 1) +
  (if Nat.beq ((a / 2) % 2) ((b / 2) % 2) then 0 else 2) +
  (if Nat.beq ((a / 4) % 2) ((b / 4) % 2) then 0 else 4) +
  (if Nat.beq ((a / 8) % 2) ((b / 8) % 2) then 0 else 8)

@[expose] public def andFuel : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b =>
    if Nat.beq a 0 || Nat.beq b 0 then 0
    else and4 (a % 16) (b % 16) + 16 * andFuel n (a / 16) (b / 16)

@[expose] public def orFuel : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b =>
    if Nat.beq a 0 then b
    else if Nat.beq b 0 then a
    else or4 (a % 16) (b % 16) + 16 * orFuel n (a / 16) (b / 16)

@[expose] public def xorFuel : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b =>
    if Nat.beq a 0 then b
    else if Nat.beq b 0 then a
    else xor4 (a % 16) (b % 16) + 16 * xorFuel n (a / 16) (b / 16)

@[expose] public def natBitAnd (a b : Nat) : Nat :=
  if Nat.beq b 0 || Nat.beq a 0 then 0
  else if Nat.beq b 1 then a % 2
  else if Nat.beq b 3 then a % 4
  else if Nat.beq b 7 then a % 8
  else if Nat.beq b 15 then a % 16
  else if Nat.beq b 63 then a % 64
  else if Nat.beq b 255 then a % 256
  else if Nat.beq b 4294967295 then a % 4294967296
  else if Nat.beq b 18446744073709551615 then a % 18446744073709551616
  else andFuel 16 a b

public theorem natBeq_zero_false {x : Nat} (h : x ≠ 0) : Nat.beq x 0 = false := by
  cases x with | zero => exact absurd rfl h | succ _ => rfl

public theorem natBle_false {x y : Nat} (h : ¬ x ≤ y) : Nat.ble x y = false := by
  cases hb : Nat.ble x y with
  | false => rfl
  | true => exact absurd (Nat.ble_eq.mp hb) h

private theorem and4_eq_fin : ∀ a b : Fin 16, and4 a.1 b.1 = (a.1 &&& b.1) := by decide
private theorem or4_eq_fin : ∀ a b : Fin 16, or4 a.1 b.1 = (a.1 ||| b.1) := by decide
private theorem xor4_eq_fin : ∀ a b : Fin 16, xor4 a.1 b.1 = (a.1 ^^^ b.1) := by decide

private theorem and4_eq (a b : Nat) (ha : a < 16) (hb : b < 16) :
    and4 a b = (a &&& b) := and4_eq_fin ⟨a, ha⟩ ⟨b, hb⟩

private theorem or4_eq (a b : Nat) (ha : a < 16) (hb : b < 16) :
    or4 a b = (a ||| b) := or4_eq_fin ⟨a, ha⟩ ⟨b, hb⟩

private theorem xor4_eq (a b : Nat) (ha : a < 16) (hb : b < 16) :
    xor4 a b = (a ^^^ b) := xor4_eq_fin ⟨a, ha⟩ ⟨b, hb⟩

private theorem or_lt_16_fin : ∀ a b : Fin 16, (a.1 ||| b.1) < 16 := by decide
private theorem xor_lt_16_fin : ∀ a b : Fin 16, (a.1 ^^^ b.1) < 16 := by decide

private theorem testBit_add_mul16 (lo hi i : Nat) (hlo : lo < 16) :
    (lo + 16 * hi).testBit i = if i < 4 then lo.testBit i else hi.testBit (i - 4) := by
  by_cases hlt : i < 4
  · simp only [hlt, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · simp only [show (2 : Nat) ^ 0 = 1 from rfl]; congr 1; exact propext (by omega)
    · simp only [show (2 : Nat) ^ 1 = 2 from rfl]; congr 1; exact propext (by omega)
    · simp only [show (2 : Nat) ^ 2 = 4 from rfl]; congr 1; exact propext (by omega)
    · simp only [show (2 : Nat) ^ 3 = 8 from rfl]; congr 1; exact propext (by omega)
  · simp only [hlt, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have h16 : lo + 16 * hi = 2 ^ 4 * hi + lo := by omega
    have hp : 2 ^ i = 2 ^ 4 * 2 ^ (i - 4) := by rw [← Nat.pow_add]; congr 1; omega
    rw [h16, hp, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (by decide : 0 < 2 ^ 4),
      Nat.div_eq_of_lt hlo, Nat.add_zero]

private theorem testBit_div16 (a i : Nat) : (a / 16).testBit i = a.testBit (i + 4) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    show (16 : Nat) = 2 ^ 4 from rfl, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_comm 4 i]

private theorem testBit_mod16 (a i : Nat) (hi : i < 4) : (a % 16).testBit i = a.testBit i := by
  rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow]; simp [hi]

public theorem andFuel_eq : ∀ k a b, a < 16 ^ k → b < 16 ^ k →
    andFuel k a b = (a &&& b)
  | 0, a, b, ha, hb => by
    simp only [Nat.pow_zero] at ha hb
    have : a = 0 := by omega
    have : b = 0 := by omega
    subst_vars; rfl
  | k + 1, a, b, ha, hb => by
    unfold andFuel
    by_cases h0 : a = 0 ∨ b = 0
    · rcases h0 with rfl | rfl <;> simp
    · have ha0 : a ≠ 0 := fun h => h0 (Or.inl h)
      have hb0 : b ≠ 0 := fun h => h0 (Or.inr h)
      rw [natBeq_zero_false ha0, natBeq_zero_false hb0]
      simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hpow : 16 ^ (k + 1) = 16 * 16 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have ha' : a / 16 < 16 ^ k := by omega
      have hb' : b / 16 < 16 ^ k := by omega
      rw [andFuel_eq k (a / 16) (b / 16) ha' hb',
        and4_eq (a % 16) (b % 16) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
      apply Nat.eq_of_testBit_eq; intro i
      have hlo : (a % 16 &&& b % 16) < 16 := by
        have := Nat.and_le_left (n := a % 16) (m := b % 16)
        have := Nat.mod_lt a (by decide : 0 < 16); omega
      rw [testBit_add_mul16 _ _ _ hlo, Nat.testBit_and]
      by_cases hi : i < 4
      · simp only [hi, ↓reduceIte, Nat.testBit_and, testBit_mod16 _ _ hi]
      · simp only [hi, ↓reduceIte, Nat.testBit_and, testBit_div16,
          show i - 4 + 4 = i by omega]

public theorem orFuel_eq : ∀ k a b, a < 16 ^ k → b < 16 ^ k →
    orFuel k a b = (a ||| b)
  | 0, a, b, ha, hb => by
    simp only [Nat.pow_zero] at ha hb
    have : a = 0 := by omega
    have : b = 0 := by omega
    subst_vars; rfl
  | k + 1, a, b, ha, hb => by
    unfold orFuel
    by_cases ha0 : a = 0
    · subst ha0; simp
    · by_cases hb0 : b = 0
      · subst hb0; rw [natBeq_zero_false ha0]; simp
      · rw [natBeq_zero_false ha0, natBeq_zero_false hb0]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hpow : 16 ^ (k + 1) = 16 * 16 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [orFuel_eq k (a / 16) (b / 16) (by omega) (by omega),
          or4_eq (a % 16) (b % 16) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
        apply Nat.eq_of_testBit_eq; intro i
        have hlo : (a % 16 ||| b % 16) < 16 :=
          or_lt_16_fin ⟨a % 16, Nat.mod_lt _ (by decide)⟩ ⟨b % 16, Nat.mod_lt _ (by decide)⟩
        rw [testBit_add_mul16 _ _ _ hlo, Nat.testBit_or]
        by_cases hi : i < 4
        · simp only [hi, ↓reduceIte, Nat.testBit_or, testBit_mod16 _ _ hi]
        · simp only [hi, ↓reduceIte, Nat.testBit_or, testBit_div16,
            show i - 4 + 4 = i by omega]

public theorem xorFuel_eq : ∀ k a b, a < 16 ^ k → b < 16 ^ k →
    xorFuel k a b = (a ^^^ b)
  | 0, a, b, ha, hb => by
    simp only [Nat.pow_zero] at ha hb
    have : a = 0 := by omega
    have : b = 0 := by omega
    subst_vars; rfl
  | k + 1, a, b, ha, hb => by
    unfold xorFuel
    by_cases ha0 : a = 0
    · subst ha0; simp
    · by_cases hb0 : b = 0
      · subst hb0; rw [natBeq_zero_false ha0]; simp
      · rw [natBeq_zero_false ha0, natBeq_zero_false hb0]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hpow : 16 ^ (k + 1) = 16 * 16 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [xorFuel_eq k (a / 16) (b / 16) (by omega) (by omega),
          xor4_eq (a % 16) (b % 16) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
        apply Nat.eq_of_testBit_eq; intro i
        have hlo : (a % 16 ^^^ b % 16) < 16 :=
          xor_lt_16_fin ⟨a % 16, Nat.mod_lt _ (by decide)⟩ ⟨b % 16, Nat.mod_lt _ (by decide)⟩
        rw [testBit_add_mul16 _ _ _ hlo, Nat.testBit_xor]
        by_cases hi : i < 4
        · simp only [hi, ↓reduceIte, Nat.testBit_xor, testBit_mod16 _ _ hi]
        · simp only [hi, ↓reduceIte, Nat.testBit_xor, testBit_div16,
            show i - 4 + 4 = i by omega]

private theorem mod_eq_land_mask (a k : Nat) : a % 2 ^ k = (a &&& (2 ^ k - 1)) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  cases decide (i < k) <;> simp

public theorem natBitAnd_eq (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    natBitAnd a b = (a &&& b) := by
  unfold natBitAnd
  split
  · rename_i h; simp only [Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with rfl | rfl <;> simp
  · split
    · rename_i h; rw [Nat.beq_eq.mp h]; exact mod_eq_land_mask a 1
    · split
      · rename_i h; rw [Nat.beq_eq.mp h]; exact mod_eq_land_mask a 2
      · split
        · rename_i h; rw [Nat.beq_eq.mp h]; exact mod_eq_land_mask a 3
        · split
          · rename_i h; rw [Nat.beq_eq.mp h]; exact mod_eq_land_mask a 4
          · split
            · rename_i h; rw [Nat.beq_eq.mp h]; exact mod_eq_land_mask a 6
            · split
              · rename_i h; rw [Nat.beq_eq.mp h]; exact mod_eq_land_mask a 8
              · split
                · rename_i h; rw [Nat.beq_eq.mp h]; exact mod_eq_land_mask a 32
                · split
                  · rename_i h; rw [Nat.beq_eq.mp h]; exact mod_eq_land_mask a 64
                  · exact andFuel_eq 16 a b (by omega) (by omega)

/-! ## 2. 8-Way 64-Bit Word Tree (`WTree`, Depth `4` = `32,768` B) & `SlabMem` -/

/-- 8-way tree of 64-bit little-endian words (`Nat < 2^64`). Depth `4` holds `8^4 = 4096` words
(`32,768` bytes). -/
public inductive WTree where
  | leaf (w : Nat)
  | node (c0 c1 c2 c3 c4 c5 c6 c7 : WTree)

@[expose] public def WTree.zero : Nat → WTree
  | 0 => .leaf 0
  | d + 1 => let t := WTree.zero d; .node t t t t t t t t

@[expose] public def WTree.get : Nat → WTree → Nat → Nat
  | 0, .leaf w, _ => w
  | d + 1, .node c0 c1 c2 c3 c4 c5 c6 c7, idx =>
    match idx % 8 with
    | 0 => WTree.get d c0 (idx / 8)
    | 1 => WTree.get d c1 (idx / 8)
    | 2 => WTree.get d c2 (idx / 8)
    | 3 => WTree.get d c3 (idx / 8)
    | 4 => WTree.get d c4 (idx / 8)
    | 5 => WTree.get d c5 (idx / 8)
    | 6 => WTree.get d c6 (idx / 8)
    | _ => WTree.get d c7 (idx / 8)
  | _, _, _ => 0

@[expose] public def WTree.set : Nat → WTree → Nat → Nat → WTree
  | 0, .leaf _, _, v => .leaf v
  | d + 1, .node c0 c1 c2 c3 c4 c5 c6 c7, idx, v =>
    match idx % 8 with
    | 0 => .node (WTree.set d c0 (idx / 8) v) c1 c2 c3 c4 c5 c6 c7
    | 1 => .node c0 (WTree.set d c1 (idx / 8) v) c2 c3 c4 c5 c6 c7
    | 2 => .node c0 c1 (WTree.set d c2 (idx / 8) v) c3 c4 c5 c6 c7
    | 3 => .node c0 c1 c2 (WTree.set d c3 (idx / 8) v) c4 c5 c6 c7
    | 4 => .node c0 c1 c2 c3 (WTree.set d c4 (idx / 8) v) c5 c6 c7
    | 5 => .node c0 c1 c2 c3 c4 (WTree.set d c5 (idx / 8) v) c6 c7
    | 6 => .node c0 c1 c2 c3 c4 c5 (WTree.set d c6 (idx / 8) v) c7
    | _ => .node c0 c1 c2 c3 c4 c5 c6 (WTree.set d c7 (idx / 8) v)
  | _, t, _, _ => t

@[expose] public def WTree.beq : WTree → WTree → Bool
  | .leaf a, .leaf b => Nat.beq a b
  | .node a0 a1 a2 a3 a4 a5 a6 a7, .node b0 b1 b2 b3 b4 b5 b6 b7 =>
    WTree.beq a0 b0 && WTree.beq a1 b1 && WTree.beq a2 b2 && WTree.beq a3 b3 &&
    WTree.beq a4 b4 && WTree.beq a5 b5 && WTree.beq a6 b6 && WTree.beq a7 b7
  | _, _ => false

@[expose] public def WTree.getByteN (t : WTree) (off : Nat) : Nat :=
  (WTree.get 4 t (off / 8) / pow256 (off % 8)) % 256

@[expose] public def WTree.setByteN (t : WTree) (off : Nat) (b : Nat) : WTree :=
  let wIdx := off / 8
  let mul := pow256 (off % 8)
  let old := WTree.get 4 t wIdx
  let oldByte := (old / mul) % 256
  WTree.set 4 t wIdx (old - oldByte * mul + (b % 256) * mul)

@[expose] public def WTree.setBytes (t : WTree) (off : Nat) : List UInt8 → WTree
  | [] => t
  | b :: bs => WTree.setBytes (WTree.setByteN t off b.toNat) (off + 1) bs

@[expose] public def WTree.setWords (t : WTree) : List (Nat × Nat) → WTree
  | [] => t
  | (i, w) :: ws => WTree.setWords (WTree.set 4 t i w) ws

@[expose] public def WTree.getBytes (t : WTree) (off : Nat) : Nat → List UInt8
  | 0 => []
  | n + 1 => UInt8.ofNat (WTree.getByteN t off) :: WTree.getBytes t (off + 1) n

public inductive WTree.Wf : Nat → WTree → Prop where
  | leaf {w : Nat} : w < 2 ^ 64 → WTree.Wf 0 (.leaf w)
  | node {d c0 c1 c2 c3 c4 c5 c6 c7} :
      WTree.Wf d c0 → WTree.Wf d c1 → WTree.Wf d c2 → WTree.Wf d c3 →
      WTree.Wf d c4 → WTree.Wf d c5 → WTree.Wf d c6 → WTree.Wf d c7 →
      WTree.Wf (d + 1) (.node c0 c1 c2 c3 c4 c5 c6 c7)

public theorem WTree.zero_wf : ∀ d, WTree.Wf d (WTree.zero d)
  | 0 => .leaf (by decide)
  | d + 1 =>
    let h := WTree.zero_wf d
    .node h h h h h h h h

public theorem WTree.get_zero : ∀ d idx, WTree.get d (WTree.zero d) idx = 0
  | 0, _ => rfl
  | d + 1, idx => by
    dsimp only [WTree.zero, WTree.get]
    split <;> exact WTree.get_zero d (idx / 8)

public theorem WTree.get_lt {d t} (hwf : WTree.Wf d t) (idx : Nat) :
    WTree.get d t idx < 2 ^ 64 := by
  induction hwf generalizing idx with
  | leaf hw => exact hw
  | node _ _ _ _ _ _ _ _ ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    dsimp only [WTree.get]
    split
    · exact ih0 _
    · exact ih1 _
    · exact ih2 _
    · exact ih3 _
    · exact ih4 _
    · exact ih5 _
    · exact ih6 _
    · exact ih7 _

public theorem WTree.set_wf {d t} (hwf : WTree.Wf d t) (idx : Nat) {v : Nat} (hv : v < 2 ^ 64) :
    WTree.Wf d (WTree.set d t idx v) := by
  induction hwf generalizing idx with
  | leaf _ => exact .leaf hv
  | node h0 h1 h2 h3 h4 h5 h6 h7 ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    dsimp only [WTree.set]
    split
    · exact .node (ih0 _) h1 h2 h3 h4 h5 h6 h7
    · exact .node h0 (ih1 _) h2 h3 h4 h5 h6 h7
    · exact .node h0 h1 (ih2 _) h3 h4 h5 h6 h7
    · exact .node h0 h1 h2 (ih3 _) h4 h5 h6 h7
    · exact .node h0 h1 h2 h3 (ih4 _) h5 h6 h7
    · exact .node h0 h1 h2 h3 h4 (ih5 _) h6 h7
    · exact .node h0 h1 h2 h3 h4 h5 (ih6 _) h7
    · exact .node h0 h1 h2 h3 h4 h5 h6 (ih7 _)

public theorem WTree.get_set_self {d t} (hwf : WTree.Wf d t) (idx v : Nat) :
    WTree.get d (WTree.set d t idx v) idx = v := by
  induction hwf generalizing idx with
  | leaf _ => rfl
  | node _ _ _ _ _ _ _ _ ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    rcases (by omega : idx % 8 = 0 ∨ idx % 8 = 1 ∨ idx % 8 = 2 ∨ idx % 8 = 3 ∨
        idx % 8 = 4 ∨ idx % 8 = 5 ∨ idx % 8 = 6 ∨ idx % 8 = 7) with
      h | h | h | h | h | h | h | h <;>
      simp only [WTree.set, WTree.get, h]
    · exact ih0 _
    · exact ih1 _
    · exact ih2 _
    · exact ih3 _
    · exact ih4 _
    · exact ih5 _
    · exact ih6 _
    · exact ih7 _

public theorem WTree.get_set_ne {d t} (hwf : WTree.Wf d t) {i j : Nat}
    (hi : i < 8 ^ d) (hj : j < 8 ^ d) (hne : i ≠ j) (v : Nat) :
    WTree.get d (WTree.set d t i v) j = WTree.get d t j := by
  induction hwf generalizing i j with
  | leaf _ => omega
  | @node d' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    have hp : 8 ^ (d' + 1) = 8 * 8 ^ d' := by rw [Nat.pow_succ, Nat.mul_comm]
    rcases (by omega : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨
        i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7) with
      hi8 | hi8 | hi8 | hi8 | hi8 | hi8 | hi8 | hi8 <;>
    rcases (by omega : j % 8 = 0 ∨ j % 8 = 1 ∨ j % 8 = 2 ∨ j % 8 = 3 ∨
        j % 8 = 4 ∨ j % 8 = 5 ∨ j % 8 = 6 ∨ j % 8 = 7) with
      hj8 | hj8 | hj8 | hj8 | hj8 | hj8 | hj8 | hj8 <;>
      simp only [WTree.set, WTree.get, hi8, hj8]
    · exact ih0 (by omega) (by omega) (by omega)
    · exact ih1 (by omega) (by omega) (by omega)
    · exact ih2 (by omega) (by omega) (by omega)
    · exact ih3 (by omega) (by omega) (by omega)
    · exact ih4 (by omega) (by omega) (by omega)
    · exact ih5 (by omega) (by omega) (by omega)
    · exact ih6 (by omega) (by omega) (by omega)
    · exact ih7 (by omega) (by omega) (by omega)

public theorem WTree.eq_of_beq : ∀ {t1 t2 : WTree}, WTree.beq t1 t2 = true → t1 = t2
  | .leaf a, .leaf b, h => by simp [WTree.beq] at h; rw [h]
  | .node .., .node .., h => by
    simp only [WTree.beq, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    rw [WTree.eq_of_beq h0, WTree.eq_of_beq h1, WTree.eq_of_beq h2, WTree.eq_of_beq h3,
        WTree.eq_of_beq h4, WTree.eq_of_beq h5, WTree.eq_of_beq h6, WTree.eq_of_beq h7]
  | .leaf _, .node .., h | .node .., .leaf _, h => by simp [WTree.beq] at h

private theorem byte_lane_lt (old b k : Nat) (hold : old < 2 ^ 64) (hk : k < 8) :
    old - (old / pow256 k) % 256 * pow256 k + (b % 256) * pow256 k < 2 ^ 64 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [pow256]; omega)

private theorem byte_lane_get_self (old b k : Nat) (hold : old < 2 ^ 64) (hk : k < 8) :
    ((old - (old / pow256 k) % 256 * pow256 k + (b % 256) * pow256 k) / pow256 k) % 256 =
      b % 256 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [pow256]; omega)

private theorem byte_lane_get_ne (old b k1 k2 : Nat) (hold : old < 2 ^ 64)
    (hk1 : k1 < 8) (hk2 : k2 < 8) (hne : k1 ≠ k2) :
    ((old - (old / pow256 k1) % 256 * pow256 k1 + (b % 256) * pow256 k1) / pow256 k2) % 256 =
      (old / pow256 k2) % 256 := by
  rcases (by omega : k1 = 0 ∨ k1 = 1 ∨ k1 = 2 ∨ k1 = 3 ∨ k1 = 4 ∨ k1 = 5 ∨ k1 = 6 ∨ k1 = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : k2 = 0 ∨ k2 = 1 ∨ k2 = 2 ∨ k2 = 3 ∨ k2 = 4 ∨ k2 = 5 ∨ k2 = 6 ∨ k2 = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | (simp only [pow256]; omega)

public theorem WTree.setByteN_wf {t : WTree} (hwf : WTree.Wf 4 t) (off b : Nat) :
    WTree.Wf 4 (WTree.setByteN t off b) :=
  WTree.set_wf hwf (off / 8)
    (byte_lane_lt _ b (off % 8) (WTree.get_lt hwf _) (Nat.mod_lt _ (by decide)))

public theorem WTree.setBytes_wf {t : WTree} (hwf : WTree.Wf 4 t) (off : Nat) (bs : List UInt8) :
    WTree.Wf 4 (WTree.setBytes t off bs) := by
  induction bs generalizing t off with
  | nil => exact hwf
  | cons b bs ih => exact ih (WTree.setByteN_wf hwf off b.toNat) (off + 1)

public theorem WTree.getByteN_setByteN_self {t : WTree} (hwf : WTree.Wf 4 t) (off b : Nat) :
    WTree.getByteN (WTree.setByteN t off b) off = b % 256 := by
  dsimp only [WTree.getByteN, WTree.setByteN]
  rw [WTree.get_set_self hwf]
  exact byte_lane_get_self _ b (off % 8) (WTree.get_lt hwf _) (Nat.mod_lt _ (by decide))

public theorem WTree.getByteN_setByteN_ne {t : WTree} (hwf : WTree.Wf 4 t)
    {off off' : Nat} (h1 : off < 32768) (h2 : off' < 32768) (hne : off ≠ off') (b : Nat) :
    WTree.getByteN (WTree.setByteN t off b) off' = WTree.getByteN t off' := by
  dsimp only [WTree.getByteN, WTree.setByteN]
  by_cases hw : off / 8 = off' / 8
  · rw [hw, WTree.get_set_self hwf]
    exact byte_lane_get_ne _ b (off % 8) (off' % 8) (WTree.get_lt hwf _)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by omega)
  · rw [WTree.get_set_ne hwf (by omega) (by omega) hw]

public theorem WTree.getByteN_setBytes_out {t : WTree} (hwf : WTree.Wf 4 t) {off idx : Nat}
    {bs : List UInt8} (hbd : off + bs.length ≤ 32768) (hidx : idx < 32768)
    (hout : idx < off ∨ off + bs.length ≤ idx) :
    WTree.getByteN (WTree.setBytes t off bs) idx = WTree.getByteN t idx := by
  induction bs generalizing t off with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at hbd hout
    dsimp only [WTree.setBytes]
    rw [ih (WTree.setByteN_wf hwf off b.toNat) (by omega) (by omega)]
    exact WTree.getByteN_setByteN_ne hwf (by omega) hidx (by omega) b.toNat

public theorem WTree.getByteN_setBytes_in {t : WTree} (hwf : WTree.Wf 4 t) {off k : Nat}
    {bs : List UInt8} (hbd : off + bs.length ≤ 32768) (hk : k < bs.length) :
    WTree.getByteN (WTree.setBytes t off bs) (off + k) = bs[k].toNat := by
  induction bs generalizing t off k with
  | nil => simp at hk
  | cons b bs ih =>
    simp only [List.length_cons] at hbd hk
    dsimp only [WTree.setBytes]
    cases k with
    | zero =>
      simp only [Nat.add_zero]
      rw [WTree.getByteN_setBytes_out (WTree.setByteN_wf hwf off b.toNat) (by omega) (by omega)
          (by omega),
        WTree.getByteN_setByteN_self hwf off b.toNat,
        Nat.mod_eq_of_lt b.toNat_lt]
      rfl
    | succ k' =>
      rw [show off + (k' + 1) = (off + 1) + k' by omega]
      exact ih (WTree.setByteN_wf hwf off b.toNat) (by omega) (by omega)

public theorem WTree.getBytes_eq_map (t : WTree) :
    ∀ (n off : Nat),
      WTree.getBytes t off n =
        (List.range n).map (fun i => UInt8.ofNat (WTree.getByteN t (off + i)))
  | 0, _ => rfl
  | n + 1, off => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    dsimp only [WTree.getBytes, Function.comp_def]
    rw [Nat.add_zero, WTree.getBytes_eq_map t n (off + 1)]
    congr 1
    apply List.map_congr_left
    intro i _; rw [Nat.add_assoc, Nat.add_comm 1 i]

/-- Pure contiguous memory slab (`≤ 32,768` bytes) backed by `WTree`. -/
public structure SlabMem where
  base : Nat
  len : Nat
  tree : WTree

@[expose] public def SlabMem.setWords (s : SlabMem) (ws : List (Nat × Nat)) : SlabMem :=
  { s with tree := WTree.setWords s.tree ws }

@[expose] public def SlabMem.beq (a b : SlabMem) : Bool :=
  Nat.beq a.base b.base && Nat.beq a.len b.len && WTree.beq a.tree b.tree

public theorem SlabMem.eq_of_beq {a b : SlabMem} (h : a.beq b = true) : a = b := by
  cases a; cases b
  simp only [SlabMem.beq, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨⟨rfl, rfl⟩, ht⟩
  rw [WTree.eq_of_beq ht]

@[expose] public def sub64N (a b : Nat) : Nat :=
  if Nat.ble b a then a - b else (a + 18446744073709551616) - b

public theorem sub64N_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    sub64N a b = (BitVec.ofNat 64 a - BitVec.ofNat 64 b).toNat := by
  dsimp only [sub64N]
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases h : b ≤ a
  · simp only [Nat.ble_eq.mpr h, ↓reduceIte]; omega
  · have hf : Nat.ble b a = false := natBle_false h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]; omega

@[expose] public def SlabMem.loadN (s : SlabMem) (t : Ty) (a : Nat) : Option Nat :=
  let off := sub64N a s.base
  match t with
  | .bool =>
    if Nat.ble (off + 1) s.len then
      let b := WTree.getByteN s.tree off
      if Nat.ble b 1 then some b else none
    else none
  | .bits 8 =>
    if Nat.ble (off + 1) s.len then some (WTree.getByteN s.tree off) else none
  | .bits 32 =>
    if Nat.ble (off + 4) s.len then
      let rem := off % 8
      if Nat.beq rem 0 then some (WTree.get 4 s.tree (off / 8) % 4294967296)
      else if Nat.beq rem 4 then some (WTree.get 4 s.tree (off / 8) / 4294967296)
      else some (WTree.getByteN s.tree off + WTree.getByteN s.tree (off + 1) * 256 +
        WTree.getByteN s.tree (off + 2) * 65536 + WTree.getByteN s.tree (off + 3) * 16777216)
    else none
  | .bits 64 =>
    if Nat.ble (off + 8) s.len then
      if Nat.beq (off % 8) 0 then some (WTree.get 4 s.tree (off / 8))
      else some (WTree.getByteN s.tree off + WTree.getByteN s.tree (off + 1) * 256 +
        WTree.getByteN s.tree (off + 2) * 65536 + WTree.getByteN s.tree (off + 3) * 16777216 +
        WTree.getByteN s.tree (off + 4) * 4294967296 +
        WTree.getByteN s.tree (off + 5) * 1099511627776 +
        WTree.getByteN s.tree (off + 6) * 281474976710656 +
        WTree.getByteN s.tree (off + 7) * 72057594037927936)
    else none
  | _ => none

@[expose] public def SlabMem.storeN (s : SlabMem) (t : Ty) (a v : Nat) : Option SlabMem :=
  let off := sub64N a s.base
  match t with
  | .bool =>
    if Nat.ble (off + 1) s.len then some { s with tree := WTree.setByteN s.tree off v } else none
  | .bits 8 =>
    if Nat.ble (off + 1) s.len then some { s with tree := WTree.setByteN s.tree off v } else none
  | .bits 32 =>
    if Nat.ble (off + 4) s.len then
      let rem := off % 8
      if Nat.beq rem 0 then
        let wIdx := off / 8
        let hi := WTree.get 4 s.tree wIdx / 4294967296
        some { s with tree := WTree.set 4 s.tree wIdx (hi * 4294967296 + v % 4294967296) }
      else if Nat.beq rem 4 then
        let wIdx := off / 8
        let lo := WTree.get 4 s.tree wIdx % 4294967296
        some { s with tree := WTree.set 4 s.tree wIdx (lo + (v % 4294967296) * 4294967296) }
      else
        let t1 := WTree.setByteN s.tree off v
        let t2 := WTree.setByteN t1 (off + 1) (v / 256)
        let t3 := WTree.setByteN t2 (off + 2) (v / 65536)
        some { s with tree := WTree.setByteN t3 (off + 3) (v / 16777216) }
    else none
  | .bits 64 =>
    if Nat.ble (off + 8) s.len then
      if Nat.beq (off % 8) 0 then
        some { s with tree := WTree.set 4 s.tree (off / 8) (v % 18446744073709551616) }
      else
        let t1 := WTree.setByteN s.tree off v
        let t2 := WTree.setByteN t1 (off + 1) (v / 256)
        let t3 := WTree.setByteN t2 (off + 2) (v / 65536)
        let t4 := WTree.setByteN t3 (off + 3) (v / 16777216)
        let t5 := WTree.setByteN t4 (off + 4) (v / 4294967296)
        let t6 := WTree.setByteN t5 (off + 5) (v / 1099511627776)
        let t7 := WTree.setByteN t6 (off + 6) (v / 281474976710656)
        some { s with tree := WTree.setByteN t7 (off + 7) (v / 72057594037927936) }
    else none
  | _ => none

/-- Exact pointwise correspondence between `SlabMem` and Kraken `Mem 64`. -/
@[expose] public def SlabMem.Rel (s : SlabMem) (m : Mem 64) : Prop :=
  s.base < 2 ^ 64 ∧ s.len ≤ 32768 ∧ WTree.Wf 4 s.tree ∧
    ∀ p : BitVec 64,
      m[p]? =
        if (p - BitVec.ofNat 64 s.base).toNat < s.len then
          some (UInt8.ofNat (WTree.getByteN s.tree (p - BitVec.ofNat 64 s.base).toNat))
        else none

@[expose] public def natOfVal : {t : Ty} → Val t → Option Nat
  | .bool, b => some (if b then 1 else 0)
  | .bits _, v => some v.toNat
  | _, _ => none

private theorem mapM_id_map_some {α β : Type _} (xs : List α) (f : α → β) :
    (xs.map (fun x => some (f x))).mapM id = some (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.mapM_cons, id_eq, ih]; rfl

private theorem bv64_add_sub_comm (a b c : BitVec 64) : a + b - c = (a - c) + b := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add]
  have := a.isLt; have := b.isLt; have := c.isLt; omega

private theorem bv64_sub_add_sub (p a base : BitVec 64) : p - base = (a - base) + (p - a) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add]
  have := p.isLt; have := a.isLt; have := base.isLt; omega

private theorem bv64_sub_eq_sub_sub (p a base : BitVec 64) : p - a = (p - base) - (a - base) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub]
  have := p.isLt; have := a.isLt; have := base.isLt; omega

private theorem sub_add_ofNat_toNat {a base : BitVec 64} {i : Nat}
    (h : (a - base).toNat + i < 2 ^ 64) :
    (a + BitVec.ofNat 64 i - base).toNat = (a - base).toNat + i := by
  rw [bv64_add_sub_comm, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem SlabMem.loadBytes_eq {s : SlabMem} {m : Mem 64} (hrel : s.Rel m)
    {a : BitVec 64} {n : Nat} (hfit : (a - BitVec.ofNat 64 s.base).toNat + n ≤ s.len) :
    m.loadBytes a n = some (WTree.getBytes s.tree (a - BitVec.ofNat 64 s.base).toNat n) := by
  rcases hrel with ⟨_, hlen, _, hget⟩
  rw [mem_loadBytes_def]
  have hmap : (List.range n).map (fun i => m.get? (a + BitVec.ofNat 64 i)) =
      (List.range n).map (fun i =>
        some (UInt8.ofNat (WTree.getByteN s.tree ((a - BitVec.ofNat 64 s.base).toNat + i)))) := by
    apply List.map_congr_left; intro i hi
    have hi' : i < n := List.mem_range.mp hi
    have hsub := sub_add_ofNat_toNat (a := a) (base := BitVec.ofNat 64 s.base) (i := i) (by omega)
    rw [Std.ExtHashMap.get?_eq_getElem?, hget, hsub]
    have hlt : (a - BitVec.ofNat 64 s.base).toNat + i < s.len := by omega
    simp only [hlt, ↓reduceIte]
  rw [hmap, mapM_id_map_some, WTree.getBytes_eq_map]

private theorem u8_ofNat_mod (n : Nat) : UInt8.ofNat (n % 256) = UInt8.ofNat n := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  simp [UInt8.ofNat, BitVec.toNat_ofNat]

private theorem u8_ofNat_getByteN (t : WTree) (off : Nat) :
    (UInt8.ofNat (WTree.getByteN t off)).toNat = WTree.getByteN t off := by
  simp only [UInt8.ofNat, UInt8.toNat, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

private theorem int_ofBytes_1 (b0 : UInt8) : Int.ofBytes [b0] = (b0.toNat : Int) := by
  simp only [Int.ofBytes_cons, show Int.ofBytes [] = 0 from rfl]; omega

private theorem int_ofBytes_4 (b0 b1 b2 b3 : UInt8) :
    Int.ofBytes [b0, b1, b2, b3] =
      ((b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 : Nat) : Int) := by
  simp only [Int.ofBytes_cons, show Int.ofBytes [] = 0 from rfl]; omega

private theorem int_ofBytes_8 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    Int.ofBytes [b0, b1, b2, b3, b4, b5, b6, b7] =
      ((b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 +
        b4.toNat * 4294967296 + b5.toNat * 1099511627776 + b6.toNat * 281474976710656 +
        b7.toNat * 72057594037927936 : Nat) : Int) := by
  simp only [Int.ofBytes_cons, show Int.ofBytes [] = 0 from rfl]; omega

private theorem word_lo32_bytes (t : WTree) (off : Nat) (hrem : off % 8 = 0) :
    WTree.getByteN t off + WTree.getByteN t (off + 1) * 256 +
      WTree.getByteN t (off + 2) * 65536 + WTree.getByteN t (off + 3) * 16777216 =
      WTree.get 4 t (off / 8) % 4294967296 := by
  have hd1 : (off + 1) / 8 = off / 8 := by omega
  have hd2 : (off + 2) / 8 = off / 8 := by omega
  have hd3 : (off + 3) / 8 = off / 8 := by omega
  have hm1 : (off + 1) % 8 = 1 := by omega
  have hm2 : (off + 2) % 8 = 2 := by omega
  have hm3 : (off + 3) % 8 = 3 := by omega
  simp only [WTree.getByteN, hrem, hd1, hd2, hd3, hm1, hm2, hm3, pow256]
  omega

private theorem word_hi32_bytes (t : WTree) (hwf : WTree.Wf 4 t) (off : Nat) (hrem : off % 8 = 4) :
    WTree.getByteN t off + WTree.getByteN t (off + 1) * 256 +
      WTree.getByteN t (off + 2) * 65536 + WTree.getByteN t (off + 3) * 16777216 =
      WTree.get 4 t (off / 8) / 4294967296 := by
  have hlt := WTree.get_lt hwf (off / 8)
  have hd1 : (off + 1) / 8 = off / 8 := by omega
  have hd2 : (off + 2) / 8 = off / 8 := by omega
  have hd3 : (off + 3) / 8 = off / 8 := by omega
  have hm1 : (off + 1) % 8 = 5 := by omega
  have hm2 : (off + 2) % 8 = 6 := by omega
  have hm3 : (off + 3) % 8 = 7 := by omega
  simp only [WTree.getByteN, hrem, hd1, hd2, hd3, hm1, hm2, hm3, pow256]
  omega

private theorem word_64_bytes (t : WTree) (hwf : WTree.Wf 4 t) (off : Nat) (hrem : off % 8 = 0) :
    WTree.getByteN t off + WTree.getByteN t (off + 1) * 256 +
      WTree.getByteN t (off + 2) * 65536 + WTree.getByteN t (off + 3) * 16777216 +
      WTree.getByteN t (off + 4) * 4294967296 + WTree.getByteN t (off + 5) * 1099511627776 +
      WTree.getByteN t (off + 6) * 281474976710656 +
      WTree.getByteN t (off + 7) * 72057594037927936 = WTree.get 4 t (off / 8) := by
  have hlt := WTree.get_lt hwf (off / 8)
  have hd1 : (off + 1) / 8 = off / 8 := by omega
  have hd2 : (off + 2) / 8 = off / 8 := by omega
  have hd3 : (off + 3) / 8 = off / 8 := by omega
  have hd4 : (off + 4) / 8 = off / 8 := by omega
  have hd5 : (off + 5) / 8 = off / 8 := by omega
  have hd6 : (off + 6) / 8 = off / 8 := by omega
  have hd7 : (off + 7) / 8 = off / 8 := by omega
  have hm1 : (off + 1) % 8 = 1 := by omega
  have hm2 : (off + 2) % 8 = 2 := by omega
  have hm3 : (off + 3) % 8 = 3 := by omega
  have hm4 : (off + 4) % 8 = 4 := by omega
  have hm5 : (off + 5) % 8 = 5 := by omega
  have hm6 : (off + 6) % 8 = 6 := by omega
  have hm7 : (off + 7) % 8 = 7 := by omega
  simp only [WTree.getByteN, hrem, hd1, hd2, hd3, hd4, hd5, hd6, hd7,
    hm1, hm2, hm3, hm4, hm5, hm6, hm7, pow256]
  omega

public theorem SlabMem.loadN_sound {s : SlabMem} {m : Mem 64} (hrel : s.Rel m)
    {t : Ty} {a v : Nat} (ha : a < 2 ^ 64) (hl : s.loadN t a = some v) :
    ∃ val : Val t, natOfVal val = some v ∧
      LeanQbe.T.loadVal m t (BitVec.ofNat 64 a) = some val := by
  have hbase := hrel.1; have hwf := hrel.2.2.1
  have hoff : sub64N a s.base = (BitVec.ofNat 64 a - BitVec.ofNat 64 s.base).toNat :=
    sub64N_eq ha hbase
  dsimp only [SlabMem.loadN] at hl; rw [hoff] at hl
  generalize hoff' : (BitVec.ofNat 64 a - BitVec.ofNat 64 s.base).toNat = off at hl
  have hlbGen : ∀ n, off + n ≤ s.len → m.loadBytes (BitVec.ofNat 64 a) n =
      some (WTree.getBytes s.tree off n) := fun n h => by
    rw [← hoff']; exact SlabMem.loadBytes_eq hrel (hoff' ▸ h)
  cases t with
  | bool =>
    dsimp only at hl
    split at hl
    · rename_i hfit
      have hfit' : off + 1 ≤ s.len := Nat.ble_eq.mp hfit
      split at hl
      · rename_i hb1
        cases hl
        have hb1' : WTree.getByteN s.tree off ≤ 1 := Nat.ble_eq.mp hb1
        have hlb := hlbGen 1 hfit'
        dsimp only [LeanQbe.T.loadVal]
        rw [mem_loadInt_def, show Ty.bool.bytes = 1 from rfl, hlb]
        dsimp only [Option.map, Option.bind, WTree.getBytes]
        rw [int_ofBytes_1, u8_ofNat_getByteN]
        rcases (by omega : WTree.getByteN s.tree off = 0 ∨ WTree.getByteN s.tree off = 1) with
          h0 | h1
        · exact ⟨false, by simp [natOfVal, h0], by simp [h0]⟩
        · exact ⟨true, by simp [natOfVal, h1], by simp [h1]⟩
      · cases hl
    · cases hl
  | bits n =>
    by_cases h8 : n = 8
    · subst h8
      simp only at hl
      split at hl
      · rename_i hfit
        cases hl
        have hlb := hlbGen 1 (Nat.ble_eq.mp hfit)
        refine ⟨BitVec.ofNat 8 (WTree.getByteN s.tree off), ?_, ?_⟩
        · have hlt8 : WTree.getByteN s.tree off < 256 := Nat.mod_lt _ (by decide)
          simp [natOfVal, Nat.mod_eq_of_lt hlt8]
        · dsimp only [LeanQbe.T.loadVal]
          rw [mem_loadInt_def, show (Ty.bits 8).bytes = 1 from rfl, hlb]
          dsimp only [Option.map, Option.bind, WTree.getBytes, ofBits]
          rw [int_ofBytes_1, u8_ofNat_getByteN]
          rfl
      · cases hl
    · by_cases h32 : n = 32
      · subst h32
        simp only at hl
        split at hl
        · rename_i hfit
          have hlb := hlbGen 4 (Nat.ble_eq.mp hfit)
          have h4 : Int.ofBytes (WTree.getBytes s.tree off 4) =
              ((WTree.getByteN s.tree off + WTree.getByteN s.tree (off + 1) * 256 +
                WTree.getByteN s.tree (off + 2) * 65536 +
                WTree.getByteN s.tree (off + 3) * 16777216 : Nat) : Int) := by
            dsimp only [WTree.getBytes]
            rw [int_ofBytes_4, u8_ofNat_getByteN, u8_ofNat_getByteN, u8_ofNat_getByteN,
              u8_ofNat_getByteN]
          have hlt4 : WTree.getByteN s.tree off + WTree.getByteN s.tree (off + 1) * 256 +
              WTree.getByteN s.tree (off + 2) * 65536 +
              WTree.getByteN s.tree (off + 3) * 16777216 < 2 ^ 32 := by
            have := Nat.mod_lt (WTree.get 4 s.tree (off / 8) / pow256 (off % 8))
              (by decide : 0 < 256)
            have := Nat.mod_lt (WTree.get 4 s.tree ((off + 1) / 8) / pow256 ((off + 1) % 8))
              (by decide : 0 < 256)
            have := Nat.mod_lt (WTree.get 4 s.tree ((off + 2) / 8) / pow256 ((off + 2) % 8))
              (by decide : 0 < 256)
            have := Nat.mod_lt (WTree.get 4 s.tree ((off + 3) / 8) / pow256 ((off + 3) % 8))
              (by decide : 0 < 256)
            dsimp only [WTree.getByteN]; omega
          have heqv : v = WTree.getByteN s.tree off + WTree.getByteN s.tree (off + 1) * 256 +
              WTree.getByteN s.tree (off + 2) * 65536 +
              WTree.getByteN s.tree (off + 3) * 16777216 := by
            split at hl
            · rename_i h0; cases hl; exact (word_lo32_bytes s.tree off (Nat.beq_eq.mp h0)).symm
            · split at hl
              · rename_i h4'; cases hl
                exact (word_hi32_bytes s.tree hwf off (Nat.beq_eq.mp h4')).symm
              · cases hl; rfl
          refine ⟨BitVec.ofNat 32 v, ?_, ?_⟩
          · simp [natOfVal, Nat.mod_eq_of_lt (heqv ▸ hlt4)]
          · dsimp only [LeanQbe.T.loadVal]
            rw [mem_loadInt_def, show (Ty.bits 32).bytes = 4 from rfl, hlb]
            dsimp only [Option.map, Option.bind, ofBits]
            rw [h4, ← heqv]; rfl
        · cases hl
      · by_cases h64 : n = 64
        · subst h64
          simp only at hl
          split at hl
          · rename_i hfit
            have hlb := hlbGen 8 (Nat.ble_eq.mp hfit)
            have h8' : Int.ofBytes (WTree.getBytes s.tree off 8) =
                ((WTree.getByteN s.tree off + WTree.getByteN s.tree (off + 1) * 256 +
                  WTree.getByteN s.tree (off + 2) * 65536 +
                  WTree.getByteN s.tree (off + 3) * 16777216 +
                  WTree.getByteN s.tree (off + 4) * 4294967296 +
                  WTree.getByteN s.tree (off + 5) * 1099511627776 +
                  WTree.getByteN s.tree (off + 6) * 281474976710656 +
                  WTree.getByteN s.tree (off + 7) * 72057594037927936 : Nat) : Int) := by
              dsimp only [WTree.getBytes]
              simp only [int_ofBytes_8, u8_ofNat_getByteN]
            have hlt8 : WTree.getByteN s.tree off + WTree.getByteN s.tree (off + 1) * 256 +
                WTree.getByteN s.tree (off + 2) * 65536 +
                WTree.getByteN s.tree (off + 3) * 16777216 +
                WTree.getByteN s.tree (off + 4) * 4294967296 +
                WTree.getByteN s.tree (off + 5) * 1099511627776 +
                WTree.getByteN s.tree (off + 6) * 281474976710656 +
                WTree.getByteN s.tree (off + 7) * 72057594037927936 < 2 ^ 64 := by
              have hb : ∀ k, WTree.getByteN s.tree k < 256 := fun k => Nat.mod_lt _ (by decide)
              have := hb off; have := hb (off + 1); have := hb (off + 2); have := hb (off + 3)
              have := hb (off + 4); have := hb (off + 5); have := hb (off + 6); have := hb (off + 7)
              omega
            have heqv : v = WTree.getByteN s.tree off + WTree.getByteN s.tree (off + 1) * 256 +
                WTree.getByteN s.tree (off + 2) * 65536 +
                WTree.getByteN s.tree (off + 3) * 16777216 +
                WTree.getByteN s.tree (off + 4) * 4294967296 +
                WTree.getByteN s.tree (off + 5) * 1099511627776 +
                WTree.getByteN s.tree (off + 6) * 281474976710656 +
                WTree.getByteN s.tree (off + 7) * 72057594037927936 := by
              split at hl
              · rename_i h0; cases hl; exact (word_64_bytes s.tree hwf off (Nat.beq_eq.mp h0)).symm
              · cases hl; rfl
            refine ⟨BitVec.ofNat 64 v, ?_, ?_⟩
            · simp [natOfVal, Nat.mod_eq_of_lt (heqv ▸ hlt8)]
            · dsimp only [LeanQbe.T.loadVal]
              rw [mem_loadInt_def, show (Ty.bits 64).bytes = 8 from rfl, hlb]
              dsimp only [Option.map, Option.bind, ofBits]
              rw [h8', ← heqv]; rfl
          · cases hl
        · split at hl <;> simp_all
  | float _ | pair _ _ => cases hl

private theorem int_toBytes_nat (k n : Nat) :
    Int.toBytes k (n : Int) = (List.range k).map (fun i => UInt8.ofNat (n / 256 ^ i)) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    dsimp only [Int.toBytes, Int.take, Function.comp_def]
    have hhd : ((n : Int) % (2 ^ 8 : Int)).toNat.toUInt8 = UInt8.ofNat (n / 256 ^ 0) := by
      rw [Nat.pow_zero, Nat.div_one, show ((n : Int) % (2 ^ 8 : Int)).toNat = n % 256 by omega]
      exact u8_ofNat_mod n
    rw [hhd, show ((n : Int) / 256) = ((n / 256 : Nat) : Int) by omega, ih (n / 256)]
    congr 1
    apply List.map_congr_left
    intro i _
    rw [Nat.pow_succ', Nat.div_div_eq_div_mul]

private theorem toBytes_bv_eq_nat {n b : Nat} (hnb : n = 8 * b) (val : BitVec n) :
    Int.toBytes b ((val.setWidth (8 * b)).toInt) =
      (List.range b).map (fun i => UInt8.ofNat (val.toNat / 256 ^ i)) := by
  subst hnb
  have hlt := val.isLt
  have h1 : Int.toBytes b val.toInt = Int.toBytes b (val.toNat : Int) := by
    rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := (val.toNat : Int))]
    congr 1
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [Int.take]
    split
    · rfl
    · rw [Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl, Int.sub_emod_right]
  simpa only [BitVec.setWidth_eq, h1] using int_toBytes_nat b val.toNat

private theorem toBytes_val_eq_nat {t : Ty} (val : Val t) {v : Nat} (hv : natOfVal val = some v)
    (ht : t = .bool ∨ t = .bits 8 ∨ t = .bits 32 ∨ t = .bits 64) :
    Int.toBytes t.bytes ((toBits t val).setWidth (8 * t.bytes)).toInt =
      (List.range t.bytes).map (fun i => UInt8.ofNat (v / 256 ^ i)) := by
  rcases ht with rfl | rfl | rfl | rfl
  · cases val <;> simp [natOfVal] at hv <;> subst hv <;> decide
  · simp only [natOfVal, Option.some.injEq] at hv; subst hv
    exact toBytes_bv_eq_nat (n := 8) (b := 1) rfl val
  · simp only [natOfVal, Option.some.injEq] at hv; subst hv
    exact toBytes_bv_eq_nat (n := 32) (b := 4) rfl val
  · simp only [natOfVal, Option.some.injEq] at hv; subst hv
    exact toBytes_bv_eq_nat (n := 64) (b := 8) rfl val

private theorem storeN_tree_bytes {s s' : SlabMem} {t : Ty} {a v : Nat}
    (hwf : WTree.Wf 4 s.tree) (hlen : s.len ≤ 32768) (hs : s.storeN t a v = some s') :
    s'.base = s.base ∧ s'.len = s.len ∧ WTree.Wf 4 s'.tree ∧
    sub64N a s.base + t.bytes ≤ s.len ∧
    (t = .bool ∨ t = .bits 8 ∨ t = .bits 32 ∨ t = .bits 64) ∧
    (∀ idx < s.len,
      WTree.getByteN s'.tree idx =
        if sub64N a s.base ≤ idx ∧ idx < sub64N a s.base + t.bytes then
          (v / 256 ^ (idx - sub64N a s.base)) % 256
        else WTree.getByteN s.tree idx) := by
  dsimp only [SlabMem.storeN] at hs
  generalize hoff : sub64N a s.base = off at hs ⊢
  cases t with
  | bool =>
    dsimp only at hs
    split at hs
    · rename_i hfit; cases hs
      have hfit' : off + 1 ≤ s.len := Nat.ble_eq.mp hfit
      refine ⟨rfl, rfl, WTree.setByteN_wf hwf off v, hfit', Or.inl rfl, fun idx hidx => ?_⟩
      by_cases heq : idx = off
      · subst heq; simp [WTree.getByteN_setByteN_self hwf]
      · have hcond : ¬ (off ≤ idx ∧ idx < off + 1) := by omega
        simp only [show Ty.bool.bytes = 1 from rfl, hcond, ↓reduceIte]
        exact WTree.getByteN_setByteN_ne hwf (by omega) (by omega) (Ne.symm heq) v
    · cases hs
  | bits n =>
    by_cases h8 : n = 8
    · subst h8
      simp only at hs
      split at hs
      · rename_i hfit; cases hs
        have hfit' : off + 1 ≤ s.len := Nat.ble_eq.mp hfit
        refine ⟨rfl, rfl, WTree.setByteN_wf hwf off v, hfit',
          Or.inr (Or.inl rfl), fun idx hidx => ?_⟩
        by_cases heq : idx = off
        · subst heq; simp [WTree.getByteN_setByteN_self hwf]
        · have hcond : ¬ (off ≤ idx ∧ idx < off + 1) := by omega
          simp only [show (Ty.bits 8).bytes = 1 from rfl, hcond, ↓reduceIte]
          exact WTree.getByteN_setByteN_ne hwf (by omega) (by omega) (Ne.symm heq) v
      · cases hs
    · by_cases h32 : n = 32
      · subst h32
        simp only at hs
        split at hs
        · rename_i hfit
          have hfit' : off + 4 ≤ s.len := Nat.ble_eq.mp hfit
          split at hs
          · rename_i h0; cases hs
            have hrem : off % 8 = 0 := Nat.beq_eq.mp h0
            have hold := WTree.get_lt hwf (off / 8)
            have hnw : WTree.get 4 s.tree (off / 8) / 4294967296 * 4294967296 + v % 4294967296 <
                2 ^ 64 := by omega
            refine ⟨rfl, rfl, WTree.set_wf hwf _ hnw, hfit', Or.inr (Or.inr (Or.inl rfl)),
              fun idx hidx => ?_⟩
            dsimp only [WTree.getByteN]
            rw [show (Ty.bits 32).bytes = 4 from rfl]
            by_cases hw : idx / 8 = off / 8
            · rw [hw, WTree.get_set_self hwf]
              rcases (by omega : idx % 8 = 0 ∨ idx % 8 = 1 ∨ idx % 8 = 2 ∨ idx % 8 = 3 ∨
                  idx % 8 = 4 ∨ idx % 8 = 5 ∨ idx % 8 = 6 ∨ idx % 8 = 7) with
                hm | hm | hm | hm | hm | hm | hm | hm
              · have : off ≤ idx ∧ idx < off + 4 := by omega
                have hd : idx - off = 0 := by omega
                rw [ite_eq_left this]; simp only [hm, hd, pow256]; omega
              · have : off ≤ idx ∧ idx < off + 4 := by omega
                have hd : idx - off = 1 := by omega
                rw [ite_eq_left this]; simp only [hm, hd, pow256]; omega
              · have : off ≤ idx ∧ idx < off + 4 := by omega
                have hd : idx - off = 2 := by omega
                rw [ite_eq_left this]; simp only [hm, hd, pow256]; omega
              · have : off ≤ idx ∧ idx < off + 4 := by omega
                have hd : idx - off = 3 := by omega
                rw [ite_eq_left this]; simp only [hm, hd, pow256]; omega
              · have : ¬ (off ≤ idx ∧ idx < off + 4) := by omega
                simp only [this, ↓reduceIte, hm, pow256]; omega
              · have : ¬ (off ≤ idx ∧ idx < off + 4) := by omega
                simp only [this, ↓reduceIte, hm, pow256]; omega
              · have : ¬ (off ≤ idx ∧ idx < off + 4) := by omega
                simp only [this, ↓reduceIte, hm, pow256]; omega
              · have : ¬ (off ≤ idx ∧ idx < off + 4) := by omega
                simp only [this, ↓reduceIte, hm, pow256]; omega
            · have hcond : ¬ (off ≤ idx ∧ idx < off + 4) := by omega
              simp only [hcond, ↓reduceIte]
              rw [WTree.get_set_ne hwf (by omega) (by omega) (Ne.symm hw)]
          · split at hs
            · rename_i h4; cases hs
              have hrem : off % 8 = 4 := Nat.beq_eq.mp h4
              have hold := WTree.get_lt hwf (off / 8)
              have hnw : WTree.get 4 s.tree (off / 8) % 4294967296 + v % 4294967296 * 4294967296 <
                  2 ^ 64 := by omega
              refine ⟨rfl, rfl, WTree.set_wf hwf _ hnw, hfit', Or.inr (Or.inr (Or.inl rfl)),
                fun idx hidx => ?_⟩
              dsimp only [WTree.getByteN]
              rw [show (Ty.bits 32).bytes = 4 from rfl]
              by_cases hw : idx / 8 = off / 8
              · rw [hw, WTree.get_set_self hwf]
                rcases (by omega : idx % 8 = 0 ∨ idx % 8 = 1 ∨ idx % 8 = 2 ∨ idx % 8 = 3 ∨
                    idx % 8 = 4 ∨ idx % 8 = 5 ∨ idx % 8 = 6 ∨ idx % 8 = 7) with
                  hm | hm | hm | hm | hm | hm | hm | hm
                · have : ¬ (off ≤ idx ∧ idx < off + 4) := by omega
                  simp only [this, ↓reduceIte, hm, pow256]; omega
                · have : ¬ (off ≤ idx ∧ idx < off + 4) := by omega
                  simp only [this, ↓reduceIte, hm, pow256]; omega
                · have : ¬ (off ≤ idx ∧ idx < off + 4) := by omega
                  simp only [this, ↓reduceIte, hm, pow256]; omega
                · have : ¬ (off ≤ idx ∧ idx < off + 4) := by omega
                  simp only [this, ↓reduceIte, hm, pow256]; omega
                · have : off ≤ idx ∧ idx < off + 4 := by omega
                  have hd : idx - off = 0 := by omega
                  rw [ite_eq_left this]; simp only [hm, hd, pow256]; omega
                · have : off ≤ idx ∧ idx < off + 4 := by omega
                  have hd : idx - off = 1 := by omega
                  rw [ite_eq_left this]; simp only [hm, hd, pow256]; omega
                · have : off ≤ idx ∧ idx < off + 4 := by omega
                  have hd : idx - off = 2 := by omega
                  rw [ite_eq_left this]; simp only [hm, hd, pow256]; omega
                · have : off ≤ idx ∧ idx < off + 4 := by omega
                  have hd : idx - off = 3 := by omega
                  rw [ite_eq_left this]; simp only [hm, hd, pow256]; omega
              · have hcond : ¬ (off ≤ idx ∧ idx < off + 4) := by omega
                simp only [hcond, ↓reduceIte]
                rw [WTree.get_set_ne hwf (by omega) (by omega) (Ne.symm hw)]
            · cases hs
              have hw1 := WTree.setByteN_wf hwf off v
              have hw2 := WTree.setByteN_wf hw1 (off + 1) (v / 256)
              have hw3 := WTree.setByteN_wf hw2 (off + 2) (v / 65536)
              have hw4 := WTree.setByteN_wf hw3 (off + 3) (v / 16777216)
              refine ⟨rfl, rfl, hw4, hfit', Or.inr (Or.inr (Or.inl rfl)), fun idx hidx => ?_⟩
              rw [show (Ty.bits 32).bytes = 4 from rfl]
              by_cases hin : off ≤ idx ∧ idx < off + 4
              · rw [ite_eq_left hin]
                rcases (by omega : idx = off ∨ idx = off + 1 ∨ idx = off + 2 ∨ idx = off + 3) with
                  rfl | rfl | rfl | rfl
                · rw [WTree.getByteN_setByteN_ne hw3 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_ne hw2 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_ne hw1 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_self hwf]; simp
                · rw [WTree.getByteN_setByteN_ne hw3 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_ne hw2 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_self hw1]; simp
                · rw [WTree.getByteN_setByteN_ne hw3 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_self hw2]; simp
                · rw [WTree.getByteN_setByteN_self hw3]; simp
              · simp only [hin, ↓reduceIte]
                rw [WTree.getByteN_setByteN_ne hw3 (by omega) (by omega) (by omega),
                  WTree.getByteN_setByteN_ne hw2 (by omega) (by omega) (by omega),
                  WTree.getByteN_setByteN_ne hw1 (by omega) (by omega) (by omega),
                  WTree.getByteN_setByteN_ne hwf (by omega) (by omega) (by omega)]
        · cases hs
      · by_cases h64 : n = 64
        · subst h64
          simp only at hs
          split at hs
          · rename_i hfit
            have hfit' : off + 8 ≤ s.len := Nat.ble_eq.mp hfit
            split at hs
            · rename_i h0; cases hs
              have hrem : off % 8 = 0 := Nat.beq_eq.mp h0
              have hnw : v % 18446744073709551616 < 2 ^ 64 := Nat.mod_lt _ (by decide)
              refine ⟨rfl, rfl, WTree.set_wf hwf _ hnw, hfit', Or.inr (Or.inr (Or.inr rfl)),
                fun idx hidx => ?_⟩
              dsimp only [WTree.getByteN]
              rw [show (Ty.bits 64).bytes = 8 from rfl]
              by_cases hw : idx / 8 = off / 8
              · rw [hw, WTree.get_set_self hwf]
                have hin : off ≤ idx ∧ idx < off + 8 := by omega
                rw [ite_eq_left hin]
                rcases (by omega : idx % 8 = 0 ∨ idx % 8 = 1 ∨ idx % 8 = 2 ∨ idx % 8 = 3 ∨
                    idx % 8 = 4 ∨ idx % 8 = 5 ∨ idx % 8 = 6 ∨ idx % 8 = 7) with
                  hm | hm | hm | hm | hm | hm | hm | hm <;>
                  (have hd : idx - off = idx % 8 := by omega
                   rw [hd, hm]; simp only [pow256]; omega)
              · have hcond : ¬ (off ≤ idx ∧ idx < off + 8) := by omega
                simp only [hcond, ↓reduceIte]
                rw [WTree.get_set_ne hwf (by omega) (by omega) (Ne.symm hw)]
            · cases hs
              have hw1 := WTree.setByteN_wf hwf off v
              have hw2 := WTree.setByteN_wf hw1 (off + 1) (v / 256)
              have hw3 := WTree.setByteN_wf hw2 (off + 2) (v / 65536)
              have hw4 := WTree.setByteN_wf hw3 (off + 3) (v / 16777216)
              have hw5 := WTree.setByteN_wf hw4 (off + 4) (v / 4294967296)
              have hw6 := WTree.setByteN_wf hw5 (off + 5) (v / 1099511627776)
              have hw7 := WTree.setByteN_wf hw6 (off + 6) (v / 281474976710656)
              have hw8 := WTree.setByteN_wf hw7 (off + 7) (v / 72057594037927936)
              refine ⟨rfl, rfl, hw8, hfit', Or.inr (Or.inr (Or.inr rfl)), fun idx hidx => ?_⟩
              rw [show (Ty.bits 64).bytes = 8 from rfl]
              by_cases hin : off ≤ idx ∧ idx < off + 8
              · rw [ite_eq_left hin]
                rcases (by omega : idx = off ∨ idx = off + 1 ∨ idx = off + 2 ∨ idx = off + 3 ∨
                    idx = off + 4 ∨ idx = off + 5 ∨ idx = off + 6 ∨ idx = off + 7) with
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · rw [WTree.getByteN_setByteN_ne hw7 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_ne hw6 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_ne hw5 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_ne hw4 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_ne hw3 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_ne hw2 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_ne hw1 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_self hwf]; simp
                · rw [WTree.getByteN_setByteN_ne hw7 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_ne hw6 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_ne hw5 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_ne hw4 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_ne hw3 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_ne hw2 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_self hw1]; simp
                · rw [WTree.getByteN_setByteN_ne hw7 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_ne hw6 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_ne hw5 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_ne hw4 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_ne hw3 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_self hw2]; simp
                · rw [WTree.getByteN_setByteN_ne hw7 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_ne hw6 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_ne hw5 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_ne hw4 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_self hw3]; simp
                · rw [WTree.getByteN_setByteN_ne hw7 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_ne hw6 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_ne hw5 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_self hw4]; simp
                · rw [WTree.getByteN_setByteN_ne hw7 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_ne hw6 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_self hw5]; simp
                · rw [WTree.getByteN_setByteN_ne hw7 (by omega) (by omega) (by omega),
                    WTree.getByteN_setByteN_self hw6]; simp
                · rw [WTree.getByteN_setByteN_self hw7]; simp
              · simp only [hin, ↓reduceIte]
                rw [WTree.getByteN_setByteN_ne hw7 (by omega) (by omega) (by omega),
                  WTree.getByteN_setByteN_ne hw6 (by omega) (by omega) (by omega),
                  WTree.getByteN_setByteN_ne hw5 (by omega) (by omega) (by omega),
                  WTree.getByteN_setByteN_ne hw4 (by omega) (by omega) (by omega),
                  WTree.getByteN_setByteN_ne hw3 (by omega) (by omega) (by omega),
                  WTree.getByteN_setByteN_ne hw2 (by omega) (by omega) (by omega),
                  WTree.getByteN_setByteN_ne hw1 (by omega) (by omega) (by omega),
                  WTree.getByteN_setByteN_ne hwf (by omega) (by omega) (by omega)]
          · cases hs
        · split at hs <;> simp_all
  | float _ | pair _ _ => cases hs

public theorem SlabMem.storeN_sound {s s' : SlabMem} {m : Mem 64} (hrel : s.Rel m)
    {t : Ty} {a v : Nat} {val : Val t} (ha : a < 2 ^ 64)
    (hval : natOfVal val = some v) (hs : s.storeN t a v = some s') :
    (∃ i, m.loadInt (BitVec.ofNat 64 a) t.bytes = some i) ∧
      s'.Rel (LeanQbe.T.storeMem m t (BitVec.ofNat 64 a) val) := by
  rcases hrel with ⟨hbase, hlen, hwf, hget⟩
  obtain ⟨hb', hl', hwf', hfit, ht, hbytes⟩ := storeN_tree_bytes hwf hlen hs
  have hoff : sub64N a s.base = (BitVec.ofNat 64 a - BitVec.ofNat 64 s.base).toNat :=
    sub64N_eq ha hbase
  rw [hoff] at hfit hbytes
  have hlb := SlabMem.loadBytes_eq ⟨hbase, hlen, hwf, hget⟩ hfit
  refine ⟨⟨Int.ofBytes _, by rw [mem_loadInt_def, hlb]; rfl⟩,
    hb' ▸ hbase, hl' ▸ hlen, hwf', fun p => ?_⟩
  rw [hb', hl']
  let bs := Int.toBytes t.bytes ((toBits t val).setWidth (8 * t.bytes)).toInt
  have hbsEq : bs = (List.range t.bytes).map (fun i => UInt8.ofNat (v / 256 ^ i)) :=
    toBytes_val_eq_nat val hval ht
  have hbsLen : bs.length = t.bytes := Int.toBytes_length _ _
  dsimp only [LeanQbe.T.storeMem]
  rw [mem_storeInt_def, mem_storeBytes_def, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.getElem?_union, get?_At bs (BitVec.ofNat 64 a) p (by omega)]
  by_cases hpa : (p - BitVec.ofNat 64 a).toNat < bs.length
  · rw [List.getElem?_eq_getElem hpa, Option.some_or]
    have hps : (p - BitVec.ofNat 64 s.base).toNat =
        (BitVec.ofNat 64 a - BitVec.ofNat 64 s.base).toNat + (p - BitVec.ofNat 64 a).toNat := by
      rw [bv64_sub_add_sub p (BitVec.ofNat 64 a) (BitVec.ofNat 64 s.base),
        BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hlt : (p - BitVec.ofNat 64 s.base).toNat < s.len := by omega
    simp only [hlt, ↓reduceIte]
    rw [hbytes _ hlt]
    have hin : (BitVec.ofNat 64 a - BitVec.ofNat 64 s.base).toNat ≤
        (p - BitVec.ofNat 64 s.base).toNat ∧
        (p - BitVec.ofNat 64 s.base).toNat <
        (BitVec.ofNat 64 a - BitVec.ofNat 64 s.base).toNat + t.bytes := by omega
    simp only [hin, show (p - BitVec.ofNat 64 s.base).toNat -
        (BitVec.ofNat 64 a - BitVec.ofNat 64 s.base).toNat = (p - BitVec.ofNat 64 a).toNat by
      omega]
    congr 1
    simp only [hbsEq, List.getElem_map, List.getElem_range]
    exact (u8_ofNat_mod _).symm
  · rw [List.getElem?_eq_none (by omega), Option.none_or, hget p]
    by_cases hlt : (p - BitVec.ofNat 64 s.base).toNat < s.len
    · simp only [hlt, ↓reduceIte]
      rw [hbytes _ hlt]
      have hout : ¬ ((BitVec.ofNat 64 a - BitVec.ofNat 64 s.base).toNat ≤
          (p - BitVec.ofNat 64 s.base).toNat ∧
          (p - BitVec.ofNat 64 s.base).toNat <
          (BitVec.ofNat 64 a - BitVec.ofNat 64 s.base).toNat + t.bytes) := by
        intro ⟨hge, hlt'⟩
        have hle : BitVec.ofNat 64 a - BitVec.ofNat 64 s.base ≤ p - BitVec.ofNat 64 s.base :=
          BitVec.le_def.mpr hge
        have hto : (p - BitVec.ofNat 64 a).toNat =
            (p - BitVec.ofNat 64 s.base).toNat -
            (BitVec.ofNat 64 a - BitVec.ofNat 64 s.base).toNat := by
          rw [bv64_sub_eq_sub_sub p (BitVec.ofNat 64 a) (BitVec.ofNat 64 s.base),
            BitVec.toNat_sub_of_le hle]
        omega
      simp only [hout, ↓reduceIte]
    · simp only [hlt, ↓reduceIte]


/-! ## 3. Concrete Slab Initialization & Separation-Logic Framing Lemmas -/

private theorem WTree.setBytes_append (t : WTree) (off : Nat) (a b : List UInt8) :
    WTree.setBytes (WTree.setBytes t off a) (off + a.length) b = WTree.setBytes t off (a ++ b) := by
  induction a generalizing t off with
  | nil => simp [WTree.setBytes]
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, WTree.setBytes]
    rw [show off + (xs.length + 1) = (off + 1) + xs.length by omega]
    exact ih (WTree.setByteN t off x.toNat) (off + 1)

private theorem WTree.getBytes_append (t : WTree) (off n m : Nat) :
    WTree.getBytes t off (n + m) = WTree.getBytes t off n ++ WTree.getBytes t (off + n) m := by
  induction n generalizing off with
  | zero => simp [WTree.getBytes]
  | succ n ih =>
    rw [Nat.succ_add]
    dsimp only [WTree.getBytes]
    rw [List.cons_append, ih (off + 1), show off + 1 + n = off + (n + 1) by omega]

private theorem WTree.getBytes_length (t : WTree) (off n : Nat) :
    (WTree.getBytes t off n).length = n := by
  rw [WTree.getBytes_eq_map, List.length_map, List.length_range]

/-- Initial `SlabMem` built via two `WTree.setBytes` calls matches `(aig ++ art ++ zeros).At`. -/
public theorem slabMem_rel_setBytes2 (base : Nat) (aig art : List UInt8) (workLen : Nat)
    (hbase : base < 2 ^ 64) (hlen : aig.length + art.length + workLen ≤ 32768) :
    ({ base := base, len := aig.length + art.length + workLen
     , tree := WTree.setBytes (WTree.setBytes (WTree.zero 4) 0 aig) aig.length art } : SlabMem).Rel
      ((aig ++ art ++ List.replicate workLen (0 : UInt8)).At (BitVec.ofNat 64 base)) := by
  have htree : WTree.setBytes (WTree.setBytes (WTree.zero 4) 0 aig) aig.length art =
      WTree.setBytes (WTree.zero 4) 0 (aig ++ art) := by
    simpa only [Nat.zero_add] using WTree.setBytes_append (WTree.zero 4) 0 aig art
  rw [htree]
  refine ⟨hbase, hlen, WTree.setBytes_wf (WTree.zero_wf 4) 0 (aig ++ art), fun p => ?_⟩
  let payload := aig ++ art ++ List.replicate workLen (0 : UInt8)
  have hplen : payload.length = aig.length + art.length + workLen := by
    simp [payload]; omega
  change (payload.At (BitVec.ofNat 64 base))[p]? = _
  rw [get?_At payload (BitVec.ofNat 64 base) p (by omega)]
  let idx := (p - BitVec.ofNat 64 base).toNat
  change payload[idx]? = if idx < aig.length + art.length + workLen then
      some (UInt8.ofNat (WTree.getByteN (WTree.setBytes (WTree.zero 4) 0 (aig ++ art)) idx))
    else none
  by_cases hlt : idx < aig.length + art.length + workLen
  · simp only [hlt, ↓reduceIte, List.getElem?_eq_getElem (by omega : idx < payload.length)]
    congr 1
    by_cases hro : idx < (aig ++ art).length
    · have h1 := WTree.getByteN_setBytes_in (WTree.zero_wf 4) (off := 0) (k := idx)
        (bs := aig ++ art) (by simp; omega) hro
      simp only [Nat.zero_add] at h1
      rw [h1]
      have h2 : payload[idx]'(by omega) = (aig ++ art)[idx]'hro :=
        List.getElem_append_left (by omega)
      rw [h2]
      exact UInt8.ofNat_toNat.symm
    · have h1 := WTree.getByteN_setBytes_out (WTree.zero_wf 4) (off := 0) (idx := idx)
        (bs := aig ++ art) (by simp; omega) (by omega) (Or.inr (by simp at hro ⊢; omega))
      rw [h1]
      have hzero : WTree.getByteN (WTree.zero 4) idx = 0 := by
        simp [WTree.getByteN, WTree.get_zero]
      rw [hzero]
      have h2 : payload[idx]'(by omega) =
          (List.replicate workLen (0 : UInt8))[idx - (aig ++ art).length]'(by
            simp at hro ⊢; omega) :=
        List.getElem_append_right (by omega)
      rw [h2, List.getElem_replicate]
      rfl
  · simp only [hlt, ↓reduceIte]
    exact List.getElem?_eq_none (by omega : payload.length ≤ idx)

/-- Lift `s.Rel m'` + preserved read-only `(aig ++ art)` prefix back to Kraken `⋆`-framing. -/
public theorem slabMem_sep_of_ro {s : SlabMem} {m' : Mem 64} (hrel : s.Rel m')
    (aig art : List UInt8) (workLen : Nat)
    (hlen : aig.length + art.length + workLen = s.len)
    (hro : WTree.getBytes s.tree 0 (aig.length + art.length) = aig ++ art)
    (aigPtr artPtr workPtr : BitVec 64)
    (haigPtr : aigPtr = BitVec.ofNat 64 s.base)
    (hartPtr : artPtr = aigPtr + BitVec.ofNat 64 aig.length)
    (hworkPtr : workPtr = artPtr + BitVec.ofNat 64 art.length) :
    (bytes aigPtr aig ⋆ bytes artPtr art ⋆ region workPtr workLen) m' := by
  rcases hrel with ⟨hbase, hmax, _, hget⟩
  subst haigPtr hartPtr hworkPtr
  let full := WTree.getBytes s.tree 0 s.len
  have hfullLen : full.length = s.len := WTree.getBytes_length s.tree 0 s.len
  have hmEq : m' = full.At (BitVec.ofNat 64 s.base) := by
    apply Std.ExtHashMap.ext_getElem?; intro p
    rw [hget p, get?_At full (BitVec.ofNat 64 s.base) p (by omega)]
    let idx := (p - BitVec.ofNat 64 s.base).toNat
    change (if idx < s.len then some (UInt8.ofNat (WTree.getByteN s.tree idx)) else none) =
      full[idx]?
    by_cases hlt : idx < s.len
    · simp only [hlt, ↓reduceIte, List.getElem?_eq_getElem (by omega : idx < full.length)]
      congr 1
      simp only [full, WTree.getBytes_eq_map, List.getElem_map, List.getElem_range, Nat.zero_add]
    · simp only [hlt, ↓reduceIte]
      exact (List.getElem?_eq_none (by omega : full.length ≤ idx)).symm
  let workBs := WTree.getBytes s.tree (aig.length + art.length) workLen
  have hworkLen : workBs.length = workLen := WTree.getBytes_length _ _ _
  have hfullSplit : full = aig ++ (art ++ workBs) := by
    dsimp only [full]
    rw [← hlen, WTree.getBytes_append, Nat.zero_add, hro, List.append_assoc]
  have hlen1 : aig.length + (art ++ workBs).length ≤ 2 ^ 64 := by
    rw [List.length_append, hworkLen]; omega
  have hlen2 : art.length + workBs.length ≤ 2 ^ 64 := by
    rw [hworkLen]; omega
  have hsep1 := Mem.At_append_sep aig (art ++ workBs) (BitVec.ofNat 64 s.base) hlen1
  have hsep2 := Mem.At_append_sep art workBs
    (BitVec.ofNat 64 s.base + BitVec.ofNat 64 aig.length) hlen2
  have hself : Eq ((aig ++ (art ++ workBs)).At (BitVec.ofNat 64 s.base)) m' := by
    rw [hmEq, hfullSplit]
  rw [hsep1, hsep2] at hself
  have h0 : (Eq (workBs.At (BitVec.ofNat 64 s.base + BitVec.ofNat 64 aig.length +
        BitVec.ofNat 64 art.length)) ⋆
      (Eq (aig.At (BitVec.ofNat 64 s.base)) ⋆
        Eq (art.At (BitVec.ofNat 64 s.base + BitVec.ofNat 64 aig.length)))) m' :=
    sep_cast hself (by ac_rfl)
  have h1 := sep_mono (P := Eq (workBs.At (BitVec.ofNat 64 s.base + BitVec.ofNat 64 aig.length +
      BitVec.ofNat 64 art.length)))
    (P' := region (BitVec.ofNat 64 s.base + BitVec.ofNat 64 aig.length +
      BitVec.ofNat 64 art.length) workLen)
    (fun _ h => ⟨workBs, hworkLen, h.symm⟩) h0
  exact sep_cast h1 (by ac_rfl)

/-- Non-overlapping byte slices placed at `a1` and `a2` (`a1 + |bs1| ≤ a2`, no wrap) have empty
intersection in `Mem 64`. -/
public theorem mem_At_inter_empty (bs1 bs2 : List UInt8) (a1 a2 : BitVec 64)
    (h1 : a1.toNat + bs1.length ≤ a2.toNat) (h2 : a2.toNat + bs2.length < 2 ^ 64) :
    (bs1.At a1).inter (bs2.At a2) = ∅ := by
  rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]
  intro p hp
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hp
  have h1' : (bs1.At a1)[p]?.isSome = true := Std.ExtHashMap.mem_iff_isSome_getElem?.mp hp.1
  have h2' : (bs2.At a2)[p]?.isSome = true := Std.ExtHashMap.mem_iff_isSome_getElem?.mp hp.2
  rw [get?_At bs1 a1 p (by omega)] at h1'
  rw [get?_At bs2 a2 p (by omega)] at h2'
  have hlt1 : (p - a1).toNat < bs1.length :=
    match Nat.lt_or_ge (p - a1).toNat bs1.length with
    | Or.inl h => h
    | Or.inr h => by rw [List.getElem?_eq_none h] at h1'; cases h1'
  have hlt2 : (p - a2).toNat < bs2.length :=
    match Nat.lt_or_ge (p - a2).toNat bs2.length with
    | Or.inl h => h
    | Or.inr h => by rw [List.getElem?_eq_none h] at h2'; cases h2'
  simp only [BitVec.toNat_sub] at hlt1 hlt2
  have := p.isLt; have := a1.isLt; have := a2.isLt
  omega

end LeanQbe.T.Examples.Arisca.Proofs.FullNvMem
