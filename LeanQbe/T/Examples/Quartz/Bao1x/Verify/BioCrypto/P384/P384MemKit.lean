/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384SymSound

/-!
# Separation-Logic Memory, Stack, `.rodata` & ABI Kit for BaoWeb P-384 (`P384MemKit`)

Reusable memory-framing and ABI lemmas shared by all 29 RV32IMAC machine-code lifting proofs:
1. **Callee-saved ABI framing** (`p384IsCalleeSaved`, `P384AbiPreserved`).
2. **Region split/merge & extensionality** (`byteRegion_split`, `wordRegion_split`,
   `byteRegion_congr`, `wordRegion_congr`).
3. **Word ↔ Byte view equivalence** (`wordRegion_eq_byteRegion`, `byteRegion_eq_wordRegion`,
   round-trip `bytesToWords_wordsToBytes` and `wordsToBytes_bytesToWords`).
4. **Domain separation predicates** (`fe12Sep`, `affSep`, `jacSep`, `stackSep`).
5. **Exact `.rodata` factorization** (`p384RodataSep_split_all`) splitting `P384RodataSep` into
   all 14 named 48-byte P-384 constants plus the unreachable panic-string slice.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

@[expose] public section

/-! ## 1. Callee-Saved Register ABI Framing -/

/-- RV32I calling-convention callee-saved registers (`sp`, `gp`, `tp`, `s0`–`s11`). -/
def p384IsCalleeSaved : Reg → Bool
  | .sp | .gp | .tp | .s0 | .s1 | .s2 | .s3 | .s4 | .s5
  | .s6 | .s7 | .s8 | .s9 | .s10 | .s11 => true
  | _ => false

/-- All callee-saved registers are preserved between `rf0` and `rf1`. -/
def P384AbiPreserved (rf0 rf1 : RegFile 32) : Prop :=
  ∀ r : Reg, p384IsCalleeSaved r = true → rf1.get r = rf0.get r

theorem P384AbiPreserved.refl (rf : RegFile 32) : P384AbiPreserved rf rf :=
  fun _ _ => rfl

theorem P384AbiPreserved.trans {rf0 rf1 rf2 : RegFile 32}
    (h1 : P384AbiPreserved rf0 rf1) (h2 : P384AbiPreserved rf1 rf2) :
    P384AbiPreserved rf0 rf2 :=
  fun r hr => (h2 r hr).trans (h1 r hr)

/-- Helper to discharge `P384AbiPreserved` from `p384RegsAgree`. -/
theorem p384AbiPreserved_of_agree {m : P384Mem} {cr : CryptoRegsV2} {rf0 rf1 : RegFile 32}
    (hA : p384RegsAgree m cr rf1)
    (hCs : ∀ r : Reg, p384IsCalleeSaved r = true → (cr.get r).eval = rf0.get r) :
    P384AbiPreserved rf0 rf1 :=
  fun r hr => (hA r).1.trans (hCs r hr)

/-! ## 2. Region Split, Merge, & Extensionality -/

private theorem flatMap_len4_mk (n : Nat) (f : Nat → List UInt8)
    (hf : ∀ i, (f i).length = 4) : ((List.range n).flatMap f).length = 4 * n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, hf]
    omega

theorem byteRegion_congr {base : BitVec 32} {n : Nat} {bs1 bs2 : Nat → UInt8}
    (h : ∀ i < n, bs1 i = bs2 i) :
    (P384Region.byte base n bs1).asSep = (P384Region.byte base n bs2).asSep := by
  unfold P384Region.asSep P384Region.toBytes P384Region.base
  dsimp only
  congr 2
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.mp hi)

private theorem list_flatMap_congr {α β : Type} (xs : List α) (f g : α → List β)
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h x (by simp),
      ih (fun y hy => h y (by simp [hy]))]

theorem wordRegion_congr {base : BitVec 32} {n : Nat} {ws1 ws2 : Nat → BitVec 32}
    (h : ∀ i < n, ws1 i = ws2 i) :
    (P384Region.word base n ws1).asSep = (P384Region.word base n ws2).asSep := by
  have hFm : (List.range n).flatMap (fun i => Int.toBytes 4 (ws1 i).toInt) =
      (List.range n).flatMap (fun i => Int.toBytes 4 (ws2 i).toInt) :=
    list_flatMap_congr (List.range n) _ _ fun i hi => by
      rw [h i (List.mem_range.mp hi)]
  exact congrArg (fun bs => Eq (bs.At base)) hFm

theorem byteRegion_split (base : BitVec 32) (n k : Nat) (bs : Nat → UInt8)
    (hk : k ≤ n) (hWrap : base.toNat + n ≤ 2 ^ 32) :
    (P384Region.byte base n bs).asSep =
      (P384Region.byte base k bs).asSep ⋆
      (P384Region.byte (base + BitVec.ofNat 32 k) (n - k) (fun i => bs (k + i))).asSep := by
  unfold P384Region.asSep P384Region.toBytes P384Region.base
  dsimp only
  have hRange : List.range n = List.range k ++ (List.range (n - k)).map (fun x => k + x) := by
    rw [← List.range_add, show k + (n - k) = n by omega]
  rw [hRange, List.map_append]
  have hLen1 : ((List.range k).map bs).length = k := by simp
  have hLen2 : (((List.range (n - k)).map (fun x => k + x)).map bs).length = n - k := by simp
  rw [Mem.At_append_sep _ _ base (by rw [hLen1, hLen2]; omega), hLen1, List.map_map]
  rfl

theorem wordRegion_split (base : BitVec 32) (n k : Nat) (ws : Nat → BitVec 32)
    (hk : k ≤ n) (hWrap : base.toNat + 4 * n ≤ 2 ^ 32) :
    (P384Region.word base n ws).asSep =
      (P384Region.word base k ws).asSep ⋆
      (P384Region.word (base + BitVec.ofNat 32 (4 * k)) (n - k) (fun i => ws (k + i))).asSep := by
  unfold P384Region.asSep P384Region.toBytes P384Region.base
  dsimp only
  have hRange : List.range n = List.range k ++ (List.range (n - k)).map (fun x => k + x) := by
    rw [← List.range_add, show k + (n - k) = n by omega]
  rw [hRange, List.flatMap_append]
  have hLen1 : ((List.range k).flatMap (fun i => Int.toBytes 4 (ws i).toInt)).length = 4 * k :=
    flatMap_len4_mk k _ (fun _ => Int.toBytes_length 4 _)
  have hMap : ((List.range (n - k)).map (fun x => k + x)).flatMap
      (fun i => Int.toBytes 4 (ws i).toInt) =
      (List.range (n - k)).flatMap (fun i => Int.toBytes 4 (ws (k + i)).toInt) := by
    rw [List.flatMap_map]
  rw [hMap]
  have hLen2 : ((List.range (n - k)).flatMap
      (fun i => Int.toBytes 4 (ws (k + i)).toInt)).length = 4 * (n - k) :=
    flatMap_len4_mk (n - k) _ (fun _ => Int.toBytes_length 4 _)
  rw [Mem.At_append_sep _ _ base (by rw [hLen1, hLen2]; omega), hLen1]

/-! ## 3. Word ↔ Byte View Equivalence -/

/-- Little-endian byte projection of a 32-bit word array. -/
noncomputable def wordsToBytes (ws : Nat → BitVec 32) (i : Nat) : UInt8 :=
  UInt8.ofNat (((ws (i / 4)).toNat >>> (8 * (i % 4))) % 256)

/-- Little-endian 32-bit word packing of a byte array. -/
noncomputable def bytesToWords (bs : Nat → UInt8) (i : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (
    (bs (4 * i)).toNat |||
    ((bs (4 * i + 1)).toNat <<< 8) |||
    ((bs (4 * i + 2)).toNat <<< 16) |||
    ((bs (4 * i + 3)).toNat <<< 24))

private theorem bv32_eq_bytes_pack (w : BitVec 32) :
    BitVec.ofNat 32 (
      (UInt8.ofNat (w.toNat % 256)).toNat |||
      ((UInt8.ofNat ((w.toNat >>> 8) % 256)).toNat <<< 8) |||
      ((UInt8.ofNat ((w.toNat >>> 16) % 256)).toNat <<< 16) |||
      ((UInt8.ofNat ((w.toNat >>> 24) % 256)).toNat <<< 24)) = w := by
  have hw : w.toNat < 2 ^ 32 := w.isLt
  have hMod : ∀ k : Nat, (UInt8.ofNat (k % 256)).toNat = k % 256 := fun k => by
    change (k % 256) % 256 = k % 256
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  rw [hMod, hMod, hMod, hMod]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit_or,
    Nat.testBit_shiftLeft]
  have h8 : (256 : Nat) = 2 ^ 8 := by decide
  rw [h8]
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h0 : i < 8
  · have h1 : ¬ (8 ≤ i) := by omega
    have h2 : ¬ (16 ≤ i) := by omega
    have h3 : ¬ (24 ≤ i) := by omega
    simp [h0, h1, h2, h3, BitVec.getLsbD]
  · by_cases h1 : i < 16
    · have hge8 : 8 ≤ i := by omega
      have h2 : ¬ (16 ≤ i) := by omega
      have h3 : ¬ (24 ≤ i) := by omega
      simp [h0, hge8, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega, h2, h3,
        BitVec.getLsbD]
    · by_cases h2 : i < 24
      · have hge8 : 8 ≤ i := by omega
        have hge16 : 16 ≤ i := by omega
        have h3 : ¬ (24 ≤ i) := by omega
        simp [h0, hge8, show ¬ (i - 8 < 8) by omega, hge16, show i - 16 < 8 by omega,
          show 16 + (i - 16) = i by omega, h3, BitVec.getLsbD]
      · have hge8 : 8 ≤ i := by omega
        have hge16 : 16 ≤ i := by omega
        have hge24 : 24 ≤ i := by omega
        simp [h0, hge8, show ¬ (i - 8 < 8) by omega, hge16, show ¬ (i - 16 < 8) by omega,
          hge24, show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega, BitVec.getLsbD]

theorem bytesToWords_wordsToBytes (ws : Nat → BitVec 32) (i : Nat) :
    bytesToWords (wordsToBytes ws) i = ws i := by
  unfold bytesToWords wordsToBytes
  rw [show (4 * i) / 4 = i by omega, show (4 * i) % 4 = 0 by omega,
      show (4 * i + 1) / 4 = i by omega, show (4 * i + 1) % 4 = 1 by omega,
      show (4 * i + 2) / 4 = i by omega, show (4 * i + 2) % 4 = 2 by omega,
      show (4 * i + 3) / 4 = i by omega, show (4 * i + 3) % 4 = 3 by omega]
  simpa using bv32_eq_bytes_pack (ws i)

private theorem nat_or_shl_eq_add (lo hi s : Nat) (hLo : lo < 2 ^ s) :
    lo ||| (hi <<< s) = lo + hi * 2 ^ s := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.add_comm, Nat.mul_comm,
    Nat.testBit_two_pow_mul_add _ hLo]
  by_cases hk : k < s
  · have hge : ¬ (s ≤ k) := by omega
    simp [hk, hge]
  · have hge : s ≤ k := by omega
    have hlt : lo.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hLo (Nat.pow_le_pow_right (by decide) hge))
    simp [hk, hge, hlt]

theorem wordsToBytes_bytesToWords (bs : Nat → UInt8) (i : Nat) :
    wordsToBytes (bytesToWords bs) i = bs i := by
  unfold wordsToBytes bytesToWords
  let q := i / 4
  let r := i % 4
  have h0 : (bs (4 * q)).toNat < 256 := (bs (4 * q)).toBitVec.isLt
  have h1 : (bs (4 * q + 1)).toNat < 256 := (bs (4 * q + 1)).toBitVec.isLt
  have h2 : (bs (4 * q + 2)).toNat < 256 := (bs (4 * q + 2)).toBitVec.isLt
  have h3 : (bs (4 * q + 3)).toNat < 256 := (bs (4 * q + 3)).toBitVec.isLt
  have hOr : (bs (4 * q)).toNat ||| ((bs (4 * q + 1)).toNat <<< 8) |||
      ((bs (4 * q + 2)).toNat <<< 16) ||| ((bs (4 * q + 3)).toNat <<< 24) =
      (bs (4 * q)).toNat + (bs (4 * q + 1)).toNat * 256 +
      (bs (4 * q + 2)).toNat * 65536 + (bs (4 * q + 3)).toNat * 16777216 := by
    rw [nat_or_shl_eq_add _ _ 8 h0,
        nat_or_shl_eq_add _ _ 16 (by omega),
        nat_or_shl_eq_add _ _ 24 (by omega)]
  change UInt8.ofNat (((BitVec.ofNat 32 ((bs (4 * q)).toNat ||| ((bs (4 * q + 1)).toNat <<< 8) |||
    ((bs (4 * q + 2)).toNat <<< 16) |||
    ((bs (4 * q + 3)).toNat <<< 24))).toNat >>> (8 * r)) % 256) =
    bs i
  rw [hOr]
  have hSumLt : (bs (4 * q)).toNat + (bs (4 * q + 1)).toNat * 256 +
      (bs (4 * q + 2)).toNat * 65536 + (bs (4 * q + 3)).toNat * 16777216 < 2 ^ 32 := by omega
  have hBvNat : (BitVec.ofNat 32 ((bs (4 * q)).toNat + (bs (4 * q + 1)).toNat * 256 +
      (bs (4 * q + 2)).toNat * 65536 + (bs (4 * q + 3)).toNat * 16777216)).toNat =
      (bs (4 * q)).toNat + (bs (4 * q + 1)).toNat * 256 +
      (bs (4 * q + 2)).toNat * 65536 + (bs (4 * q + 3)).toNat * 16777216 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSumLt]
  rw [hBvNat, Nat.shiftRight_eq_div_pow]
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr with hr | hr | hr | hr
  · have hi : 4 * q = i := by omega
    rw [hr, show 8 * 0 = 0 by decide, Nat.pow_zero, Nat.div_one,
      show ((bs (4 * q)).toNat + (bs (4 * q + 1)).toNat * 256 +
        (bs (4 * q + 2)).toNat * 65536 + (bs (4 * q + 3)).toNat * 16777216) % 256 =
        (bs (4 * q)).toNat by omega, UInt8.ofNat_toNat, hi]
  · have hi : 4 * q + 1 = i := by omega
    rw [hr, show 2 ^ (8 * 1) = 256 by decide,
      show (((bs (4 * q)).toNat + (bs (4 * q + 1)).toNat * 256 +
        (bs (4 * q + 2)).toNat * 65536 + (bs (4 * q + 3)).toNat * 16777216) / 256) % 256 =
        (bs (4 * q + 1)).toNat by omega, UInt8.ofNat_toNat, hi]
  · have hi : 4 * q + 2 = i := by omega
    rw [hr, show 2 ^ (8 * 2) = 65536 by decide,
      show (((bs (4 * q)).toNat + (bs (4 * q + 1)).toNat * 256 +
        (bs (4 * q + 2)).toNat * 65536 + (bs (4 * q + 3)).toNat * 16777216) / 65536) % 256 =
        (bs (4 * q + 2)).toNat by omega, UInt8.ofNat_toNat, hi]
  · have hi : 4 * q + 3 = i := by omega
    rw [hr, show 2 ^ (8 * 3) = 16777216 by decide,
      show (((bs (4 * q)).toNat + (bs (4 * q + 1)).toNat * 256 +
        (bs (4 * q + 2)).toNat * 65536 + (bs (4 * q + 3)).toNat * 16777216) / 16777216) % 256 =
        (bs (4 * q + 3)).toNat by omega, UInt8.ofNat_toNat, hi]

theorem wordRegion_eq_byteRegion (base : BitVec 32) (n : Nat) (ws : Nat → BitVec 32) :
    (P384Region.word base n ws).asSep =
      (P384Region.byte base (4 * n) (wordsToBytes ws)).asSep := by
  unfold P384Region.asSep P384Region.toBytes P384Region.base
  dsimp only
  congr 2
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, show 4 * (k + 1) = 4 * k + 4 by omega, List.range_add, List.map_append]
    congr 1
    have hPack := bytesToWords_wordsToBytes ws k
    unfold bytesToWords at hPack
    rw [← hPack, toBytes_4_u32_of_bytes]
    rfl

theorem byteRegion_eq_wordRegion (base : BitVec 32) (n : Nat) (bs : Nat → UInt8) :
    (P384Region.byte base (4 * n) bs).asSep =
      (P384Region.word base n (bytesToWords bs)).asSep := by
  rw [wordRegion_eq_byteRegion]
  exact byteRegion_congr (fun i _ => (wordsToBytes_bytesToWords bs i).symm)

/-! ## 4. Domain Separation Predicates (`fe12Sep`, `affSep`, `jacSep`, `stackSep`) -/

/-- Totalized 32-bit word view of a 12-limb `Fe12`. -/
noncomputable def fe12Words (x : Fe12) : Nat → BitVec 32 :=
  fun i => if h : i < 12 then x ⟨i, h⟩ else 0#32

/-- 48-byte aligned separation predicate for a 12-limb P-384 element at `base`. -/
noncomputable def fe12Sep (base : BitVec 32) (x : Fe12) : Mem 32 → Prop :=
  (P384Region.word base 12 (fe12Words x)).asSep

/-- 96-byte aligned separation predicate for an affine point `(x, y)` at `base`. -/
noncomputable def affSep (base : BitVec 32) (x y : Fe12) : Mem 32 → Prop :=
  fe12Sep base x ⋆ fe12Sep (base + 48#32) y

/-- 144-byte aligned separation predicate for a Jacobian point `(x, y, z)` at `base`. -/
noncomputable def jacSep (base : BitVec 32) (x y z : Fe12) : Mem 32 → Prop :=
  fe12Sep base x ⋆ (fe12Sep (base + 48#32) y ⋆ fe12Sep (base + 96#32) z)

/-- Contiguous `4 * nWords`-byte stack buffer strictly below `sp`: `[sp - 4*nWords, sp)`. -/
noncomputable def stackSep (sp : BitVec 32) (nWords : Nat) (ws : Nat → BitVec 32) :
    Mem 32 → Prop :=
  (P384Region.word (sp - BitVec.ofNat 32 (4 * nWords)) nWords ws).asSep

theorem fe12Sep_eq_bytes (base : BitVec 32) (x : Fe12) :
    fe12Sep base x = (P384Region.byte base 48 (wordsToBytes (fe12Words x))).asSep :=
  wordRegion_eq_byteRegion base 12 (fe12Words x)

theorem fe12Words_inj {x y : Fe12}
    (h : ∀ i < 48, wordsToBytes (fe12Words x) i = wordsToBytes (fe12Words y) i) :
    x = y := by
  funext ⟨k, hk⟩
  have h1 := bytesToWords_wordsToBytes (fe12Words x) k
  have h2 := bytesToWords_wordsToBytes (fe12Words y) k
  have hEq : bytesToWords (wordsToBytes (fe12Words x)) k =
      bytesToWords (wordsToBytes (fe12Words y)) k := by
    unfold bytesToWords
    rw [h (4 * k) (by omega), h (4 * k + 1) (by omega),
        h (4 * k + 2) (by omega), h (4 * k + 3) (by omega)]
  rw [h1, h2] at hEq
  simpa [fe12Words, hk] using hEq

/-! ## 5. `P384Mem.Matches` Convenience Builders (Rodata-Free) -/

private theorem empty_asSep : P384Region.empty.asSep = Std.ExtHashMap.emp := rfl

theorem p384Mem1_matches {r0 : P384Region} {frame : Mem 32 → Prop} {dmem : Mem 32}
    (hv0 : r0.Valid) (hSep : dmem =⋆ r0.asSep ⋆ frame) :
    ({ P384Mem.empty with r0 := r0 }).Matches frame dmem := by
  refine ⟨hv0, trivial, trivial, trivial, trivial, trivial, ?_⟩
  simp only [P384Mem.asSep, P384Mem.roSep, P384Mem.empty, empty_asSep, Bool.false_eq_true,
    ↓reduceIte, Std.ExtHashMap.sep_emp]
  exact hSep

theorem p384Mem1_unmatch {r0 : P384Region} {frame : Mem 32 → Prop} {dmem : Mem 32}
    (hM : ({ P384Mem.empty with r0 := r0 }).Matches frame dmem) :
    dmem =⋆ r0.asSep ⋆ frame := by
  have hSep := hM.2.2.2.2.2.2
  simp only [P384Mem.asSep, P384Mem.roSep, P384Mem.empty, empty_asSep, Bool.false_eq_true,
    ↓reduceIte, Std.ExtHashMap.sep_emp] at hSep
  exact hSep

theorem p384Mem2_matches {r0 r1 : P384Region} {frame : Mem 32 → Prop} {dmem : Mem 32}
    (hv0 : r0.Valid) (hv1 : r1.Valid)
    (hSep : dmem =⋆ r0.asSep ⋆ (r1.asSep ⋆ frame)) :
    ({ P384Mem.empty with r0 := r0, r1 := r1 }).Matches frame dmem := by
  refine ⟨hv0, hv1, trivial, trivial, trivial, trivial, ?_⟩
  simp only [P384Mem.asSep, P384Mem.roSep, P384Mem.empty, empty_asSep, Bool.false_eq_true,
    ↓reduceIte, Std.ExtHashMap.sep_emp, Std.ExtHashMap.sep_assoc]
  exact hSep

theorem p384Mem2_unmatch {r0 r1 : P384Region} {frame : Mem 32 → Prop} {dmem : Mem 32}
    (hM : ({ P384Mem.empty with r0 := r0, r1 := r1 }).Matches frame dmem) :
    dmem =⋆ r0.asSep ⋆ (r1.asSep ⋆ frame) := by
  have hSep := hM.2.2.2.2.2.2
  simp only [P384Mem.asSep, P384Mem.roSep, P384Mem.empty, empty_asSep, Bool.false_eq_true,
    ↓reduceIte, Std.ExtHashMap.sep_emp, Std.ExtHashMap.sep_assoc] at hSep
  exact hSep

theorem p384Mem3_matches {r0 r1 r2 : P384Region} {frame : Mem 32 → Prop} {dmem : Mem 32}
    (hv0 : r0.Valid) (hv1 : r1.Valid) (hv2 : r2.Valid)
    (hSep : dmem =⋆ r0.asSep ⋆ (r1.asSep ⋆ (r2.asSep ⋆ frame))) :
    ({ P384Mem.empty with r0 := r0, r1 := r1, r2 := r2 }).Matches frame dmem := by
  refine ⟨hv0, hv1, hv2, trivial, trivial, trivial, ?_⟩
  simp only [P384Mem.asSep, P384Mem.roSep, P384Mem.empty, empty_asSep, Bool.false_eq_true,
    ↓reduceIte, Std.ExtHashMap.sep_emp, Std.ExtHashMap.sep_assoc]
  exact hSep

theorem p384Mem3_unmatch {r0 r1 r2 : P384Region} {frame : Mem 32 → Prop} {dmem : Mem 32}
    (hM : ({ P384Mem.empty with r0 := r0, r1 := r1, r2 := r2 }).Matches frame dmem) :
    dmem =⋆ r0.asSep ⋆ (r1.asSep ⋆ (r2.asSep ⋆ frame)) := by
  have hSep := hM.2.2.2.2.2.2
  simp only [P384Mem.asSep, P384Mem.roSep, P384Mem.empty, empty_asSep, Bool.false_eq_true,
    ↓reduceIte, Std.ExtHashMap.sep_emp, Std.ExtHashMap.sep_assoc] at hSep
  exact hSep

theorem p384Mem4_matches {r0 r1 r2 r3 : P384Region} {frame : Mem 32 → Prop} {dmem : Mem 32}
    (hv0 : r0.Valid) (hv1 : r1.Valid) (hv2 : r2.Valid) (hv3 : r3.Valid)
    (hSep : dmem =⋆ r0.asSep ⋆ (r1.asSep ⋆ (r2.asSep ⋆ (r3.asSep ⋆ frame)))) :
    ({ P384Mem.empty with r0 := r0, r1 := r1, r2 := r2, r3 := r3 }).Matches frame dmem := by
  refine ⟨hv0, hv1, hv2, hv3, trivial, trivial, ?_⟩
  simp only [P384Mem.asSep, P384Mem.roSep, P384Mem.empty, empty_asSep, Bool.false_eq_true,
    ↓reduceIte, Std.ExtHashMap.sep_emp, Std.ExtHashMap.sep_assoc]
  exact hSep

theorem p384Mem4_unmatch {r0 r1 r2 r3 : P384Region} {frame : Mem 32 → Prop} {dmem : Mem 32}
    (hM : ({ P384Mem.empty with r0 := r0, r1 := r1, r2 := r2, r3 := r3 }).Matches frame dmem) :
    dmem =⋆ r0.asSep ⋆ (r1.asSep ⋆ (r2.asSep ⋆ (r3.asSep ⋆ frame))) := by
  have hSep := hM.2.2.2.2.2.2
  simp only [P384Mem.asSep, P384Mem.roSep, P384Mem.empty, empty_asSep, Bool.false_eq_true,
    ↓reduceIte, Std.ExtHashMap.sep_emp, Std.ExtHashMap.sep_assoc] at hSep
  exact hSep

/-! ## 6. Exact `.rodata` Factorization into Named P-384 Constants -/

/-- Unreachable panic-location metadata slice in `.rodata` (`0x6009_10d8..0x6009_1124`, 19
words). -/
noncomputable def roPanicSep : Mem 32 → Prop :=
  (P384Region.word (P384_RODATA_BASE + 48#32) 19 (fun i => p384RodataWord (12 + i))).asSep

private theorem rodata_slice_eq_fe12 (wOff : Nat) (addr : BitVec 32) (fe : Fe12)
    (hAddr : P384_RODATA_BASE + BitVec.ofNat 32 (4 * wOff) = addr)
    (hOff : addr.toNat - P384_BASE.toNat = p384TextSize + 4 * wOff)
    (hFe : p384RodataFe12 addr = fe) :
    (P384Region.word (P384_RODATA_BASE + BitVec.ofNat 32 (4 * wOff)) 12
      (fun i => p384RodataWord (wOff + i))).asSep = fe12Sep addr fe := by
  rw [hAddr]
  unfold fe12Sep
  apply wordRegion_congr
  intro i hi
  unfold p384RodataWord fe12Words
  simp only [hi, ↓reduceDIte]
  have hW := congrFun hFe ⟨i, hi⟩
  unfold p384RodataFe12 at hW
  dsimp only at hW
  rw [hOff] at hW
  simpa [show p384TextSize + 4 * wOff + 4 * i = p384TextSize + 4 * (wOff + i) by omega] using hW

/-- Exact factorization of the `748`-byte `.rodata` section into all 14 named 48-byte P-384
constants plus `roPanicSep`. Enables passing `.rodata` constants directly to any `fe12Sep`-typed
callee with zero overlap! -/
theorem p384RodataSep_split_all :
    P384RodataSep =
      fe12Sep RO_N N_FE ⋆
      (roPanicSep ⋆
      (fe12Sep RO_ZERO ZERO_FE ⋆
      (fe12Sep RO_P P_FE ⋆
      (fe12Sep RO_R2_MOD_P R2_MOD_P_FE ⋆
      (fe12Sep RO_P_PLUS_1_DIV_4 P_PLUS_1_DIV_4_FE ⋆
      (fe12Sep RO_R_MOD_P R_MOD_P_FE ⋆
      (fe12Sep RO_ONE ONE_FE ⋆
      (fe12Sep RO_R2_MOD_N R2_MOD_N_FE ⋆
      (fe12Sep RO_GX_MONT GX_MONT_FE ⋆
      (fe12Sep RO_GY_MONT GY_MONT_FE ⋆
      (fe12Sep RO_P_MINUS_2 P_MINUS_2_FE ⋆
      (fe12Sep RO_N_MINUS_2 N_MINUS_2_FE ⋆
      (fe12Sep RO_R_MOD_N R_MOD_N_FE ⋆
      fe12Sep RO_B_MONT B_MONT_FE))))))))))))) := by
  unfold P384RodataSep
  have hStep : ∀ (off len k : Nat) (hLen : k ≤ len)
      (hW : (P384_RODATA_BASE + BitVec.ofNat 32 (4 * off)).toNat + 4 * len ≤ 2 ^ 32),
      (P384Region.word (P384_RODATA_BASE + BitVec.ofNat 32 (4 * off)) len
        (fun i => p384RodataWord (off + i))).asSep =
        (P384Region.word (P384_RODATA_BASE + BitVec.ofNat 32 (4 * off)) k
          (fun i => p384RodataWord (off + i))).asSep ⋆
        (P384Region.word (P384_RODATA_BASE + BitVec.ofNat 32 (4 * (off + k))) (len - k)
          (fun i => p384RodataWord ((off + k) + i))).asSep := by
    intro off len k hLen hW
    rw [wordRegion_split _ len k _ hLen hW]
    have hA : (P384_RODATA_BASE + BitVec.ofNat 32 (4 * off)) + BitVec.ofNat 32 (4 * k) =
        P384_RODATA_BASE + BitVec.ofNat 32 (4 * (off + k)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have h1 : 4 * off + 4 * k = 4 * (off + k) := by omega
      rw [← Nat.add_mod, h1]
    rw [hA]
    congr 1
    exact wordRegion_congr (fun i _ => by rw [Nat.add_assoc])
  have h0 : P384_RODATA_BASE = P384_RODATA_BASE + BitVec.ofNat 32 (4 * 0) := by decide
  have h187 : p384RodataSize / 4 = 187 := rfl
  rw [h187, wordRegion_congr (ws2 := fun i => p384RodataWord (0 + i))
    (fun i _ => congrArg p384RodataWord (Nat.zero_add i).symm)]
  rw [h0]
  rw [hStep 0 187 12 (by decide) (by decide)]
  rw [hStep 12 175 19 (by decide) (by decide)]
  rw [hStep 31 156 12 (by decide) (by decide)]
  rw [hStep 43 144 12 (by decide) (by decide)]
  rw [hStep 55 132 12 (by decide) (by decide)]
  rw [hStep 67 120 12 (by decide) (by decide)]
  rw [hStep 79 108 12 (by decide) (by decide)]
  rw [hStep 91 96 12 (by decide) (by decide)]
  rw [hStep 103 84 12 (by decide) (by decide)]
  rw [hStep 115 72 12 (by decide) (by decide)]
  rw [hStep 127 60 12 (by decide) (by decide)]
  rw [hStep 139 48 12 (by decide) (by decide)]
  rw [hStep 151 36 12 (by decide) (by decide)]
  rw [hStep 163 24 12 (by decide) (by decide)]
  have hEqs := p384_rodata_constants_exact
  rcases hEqs with ⟨hN, hZ, hP, hR2P, hPP1, hRP, hOne, hR2N, hGx, hGy, hPM2, hNM2, hRN, hB⟩
  rw [rodata_slice_eq_fe12 0 RO_N N_FE (by decide) (by decide) hN,
      rodata_slice_eq_fe12 31 RO_ZERO ZERO_FE (by decide) (by decide) hZ,
      rodata_slice_eq_fe12 43 RO_P P_FE (by decide) (by decide) hP,
      rodata_slice_eq_fe12 55 RO_R2_MOD_P R2_MOD_P_FE (by decide) (by decide) hR2P,
      rodata_slice_eq_fe12 67 RO_P_PLUS_1_DIV_4 P_PLUS_1_DIV_4_FE (by decide) (by decide) hPP1,
      rodata_slice_eq_fe12 79 RO_R_MOD_P R_MOD_P_FE (by decide) (by decide) hRP,
      rodata_slice_eq_fe12 91 RO_ONE ONE_FE (by decide) (by decide) hOne,
      rodata_slice_eq_fe12 103 RO_R2_MOD_N R2_MOD_N_FE (by decide) (by decide) hR2N,
      rodata_slice_eq_fe12 115 RO_GX_MONT GX_MONT_FE (by decide) (by decide) hGx,
      rodata_slice_eq_fe12 127 RO_GY_MONT GY_MONT_FE (by decide) (by decide) hGy,
      rodata_slice_eq_fe12 139 RO_P_MINUS_2 P_MINUS_2_FE (by decide) (by decide) hPM2,
      rodata_slice_eq_fe12 151 RO_N_MINUS_2 N_MINUS_2_FE (by decide) (by decide) hNM2,
      rodata_slice_eq_fe12 163 RO_R_MOD_N R_MOD_N_FE (by decide) (by decide) hRN,
      rodata_slice_eq_fe12 175 RO_B_MONT B_MONT_FE (by decide) (by decide) hB]
  unfold roPanicSep
  have h12 : BitVec.ofNat 32 (4 * 12) = 48#32 := by decide
  rw [h12]

/-! ## 7. Register, Stepper, Branch, & BitVec Arithmetic Helpers -/

theorem p384Get_ofRegFile (rf : RegFile 32) (r : Reg) :
    (CryptoRegsV2.ofRegFile rf).get r = .val (rf.get r) := by
  cases r <;> rfl

theorem p384RegsAgree_eq_set {m : P384Mem} {cr : CryptoRegsV2} {rf : RegFile 32}
    (hA : p384RegsAgree m cr rf) (r : Reg) (v : RVal) (hV : p384RValValid m v)
    (hEq : rf.get r = v.eval) :
    p384RegsAgree m (cr.set r v) rf := by
  intro r'
  rw [CryptoRegsV2.get_set]
  split
  · rename_i heq
    rcases heq with ⟨rfl, _⟩
    exact ⟨hEq, hV⟩
  · exact hA r'

theorem p384SymStep_at (pc : BitVec 32) (sz : Nat) (op : Operation)
    (regs : CryptoRegsV2) (mem : P384Mem)
    (hSafe : p384PcSafe pc := by decide)
    (hDec : p384FetchDecode pc = some (sz, ⟨op⟩) := by decide) :
    p384SymStep ⟨pc, regs, mem⟩ = p384SymOp sz op ⟨pc, regs, mem⟩ := by
  unfold p384SymStep
  simp only [hSafe, ↓reduceIte, hDec]

theorem p384SymStep_sound {cs0 cs1 : P384SymState} {frame : Mem 32 → Prop} {st0 : MachineState 32}
    (hM : cs0.Matches frame st0) (hSt : p384SymStep cs0 = some cs1) :
    ∃ st1, P384SafeSteps 1 st0 st1 ∧ cs1.Matches frame st1 :=
  p384SymRun_sound 1 hM (by simp [p384SymRun, hSt])

theorem p384Step_beq_at {st : MachineState 32} (pc : BitVec 32) (sz : Nat) (rs1 rs2 : Reg)
    (imm : Int64) (hPc : st.pc = p384Pc64 pc)
    (hSafe : p384PcSafe pc := by decide)
    (hDec : p384FetchDecode pc = some (sz, ⟨.BEQ rs1 rs2 (.int64 imm)⟩) := by decide)
    (hTgtAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0 := by decide) :
    let nextPc := if st.data.regs.get rs1 == st.data.regs.get rs2
      then pc + imm.toBitVec.setWidth 32 else pc + BitVec.ofNat 32 sz
    P384SafeSteps 1 st ⟨st.data, p384Pc64 nextPc⟩ :=
  p384Step_beq hPc hSafe hDec hTgtAl

theorem p384Step_bne_at {st : MachineState 32} (pc : BitVec 32) (sz : Nat) (rs1 rs2 : Reg)
    (imm : Int64) (hPc : st.pc = p384Pc64 pc)
    (hSafe : p384PcSafe pc := by decide)
    (hDec : p384FetchDecode pc = some (sz, ⟨.BNE rs1 rs2 (.int64 imm)⟩) := by decide)
    (hTgtAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0 := by decide) :
    let nextPc := if st.data.regs.get rs1 != st.data.regs.get rs2
      then pc + imm.toBitVec.setWidth 32 else pc + BitVec.ofNat 32 sz
    P384SafeSteps 1 st ⟨st.data, p384Pc64 nextPc⟩ :=
  p384Step_bne hPc hSafe hDec hTgtAl

theorem p384Step_bltu_at {st : MachineState 32} (pc : BitVec 32) (sz : Nat) (rs1 rs2 : Reg)
    (imm : Int64) (hPc : st.pc = p384Pc64 pc)
    (hSafe : p384PcSafe pc := by decide)
    (hDec : p384FetchDecode pc = some (sz, ⟨.BLTU rs1 rs2 (.int64 imm)⟩) := by decide)
    (hTgtAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0 := by decide) :
    let nextPc := if (st.data.regs.get rs1).ult (st.data.regs.get rs2)
      then pc + imm.toBitVec.setWidth 32 else pc + BitVec.ofNat 32 sz
    P384SafeSteps 1 st ⟨st.data, p384Pc64 nextPc⟩ :=
  p384Step_bltu hPc hSafe hDec hTgtAl

theorem p384Step_bgeu_at {st : MachineState 32} (pc : BitVec 32) (sz : Nat) (rs1 rs2 : Reg)
    (imm : Int64) (hPc : st.pc = p384Pc64 pc)
    (hSafe : p384PcSafe pc := by decide)
    (hDec : p384FetchDecode pc = some (sz, ⟨.BGEU rs1 rs2 (.int64 imm)⟩) := by decide)
    (hTgtAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0 := by decide) :
    let nextPc := if !(st.data.regs.get rs1).ult (st.data.regs.get rs2)
      then pc + imm.toBitVec.setWidth 32 else pc + BitVec.ofNat 32 sz
    P384SafeSteps 1 st ⟨st.data, p384Pc64 nextPc⟩ :=
  p384Step_bgeu hPc hSafe hDec hTgtAl

theorem p384Step_blt_at {st : MachineState 32} (pc : BitVec 32) (sz : Nat) (rs1 rs2 : Reg)
    (imm : Int64) (hPc : st.pc = p384Pc64 pc)
    (hSafe : p384PcSafe pc := by decide)
    (hDec : p384FetchDecode pc = some (sz, ⟨.BLT rs1 rs2 (.int64 imm)⟩) := by decide)
    (hTgtAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0 := by decide) :
    let nextPc := if (st.data.regs.get rs1).slt (st.data.regs.get rs2)
      then pc + imm.toBitVec.setWidth 32 else pc + BitVec.ofNat 32 sz
    P384SafeSteps 1 st ⟨st.data, p384Pc64 nextPc⟩ :=
  p384Step_blt hPc hSafe hDec hTgtAl

theorem p384Step_ret_at {st : MachineState 32} {ra : BitVec 32} (pc : BitVec 32) (sz : Nat)
    (hPc : st.pc = p384Pc64 pc) (hRa : st.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSafe : p384PcSafe pc := by decide)
    (hDec : p384FetchDecode pc = some (sz, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide) :
    P384SafeSteps 1 st ⟨st.data, p384Pc64 ra⟩ :=
  p384Step_ret hPc hSafe hDec hRa hRaAl

theorem bv32_ofNat_add_one {i : Nat} :
    BitVec.ofNat 32 i + 1#32 = BitVec.ofNat 32 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change (i % 2 ^ 32 + 1) % 2 ^ 32 = (i + 1) % 2 ^ 32
  rw [Nat.mod_add_mod]

theorem bv32_ofNat_sub_one {k : Nat} (hk : k + 1 < 2 ^ 32) :
    BitVec.ofNat 32 (k + 1) + (-1#32 : BitVec 32) = BitVec.ofNat 32 k := by
  apply BitVec.eq_of_toNat_eq
  have hm1 : (-1#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
  have hk0 : k < 2 ^ 32 := by omega
  have h1 : (BitVec.ofNat 32 (k + 1)).toNat = k + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  have h2 : (BitVec.ofNat 32 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk0]
  rw [BitVec.toNat_add, h1, hm1, h2]
  omega

theorem bv32_ofNat_add_four {i : Nat} :
    BitVec.ofNat 32 (4 * i) + 4#32 = BitVec.ofNat 32 (4 * (i + 1)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change (4 * i % 2 ^ 32 + 4) % 2 ^ 32 = (4 * (i + 1)) % 2 ^ 32
  rw [Nat.mod_add_mod, show 4 * i + 4 = 4 * (i + 1) by omega]

theorem bv32_ofNat_sub_four {k : Nat} (hk : 4 * (k + 1) < 2 ^ 32) :
    BitVec.ofNat 32 (4 * (k + 1)) + (-4#32 : BitVec 32) = BitVec.ofNat 32 (4 * k) := by
  apply BitVec.eq_of_toNat_eq
  have hm4 : (-4#32 : BitVec 32).toNat = 2 ^ 32 - 4 := by decide
  have hk0 : 4 * k < 2 ^ 32 := by omega
  have h1 : (BitVec.ofNat 32 (4 * (k + 1))).toNat = 4 * (k + 1) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  have h2 : (BitVec.ofNat 32 (4 * k)).toNat = 4 * k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk0]
  rw [BitVec.toNat_add, h1, hm4, h2]
  omega

theorem bv32_ofNat_eq_zero_iff {k : Nat} (hk : k < 2 ^ 32) :
    (BitVec.ofNat 32 k == 0#32) = (k == 0) := by
  by_cases h0 : k = 0
  · subst h0; decide
  · have hne : BitVec.ofNat 32 k ≠ 0#32 := by
      intro he
      have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at this
      exact h0 this
    rw [beq_false_of_ne hne, beq_false_of_ne h0]

theorem bv32_ofNat_ne_zero_iff {k : Nat} (hk : k < 2 ^ 32) :
    (BitVec.ofNat 32 k != 0#32) = (k != 0) := by
  simp only [bne, bv32_ofNat_eq_zero_iff hk]

theorem bv32_neg_ofNat_add_one (k : Nat) (hk : k + 1 < 2 ^ 32) :
    (-BitVec.ofNat 32 (k + 1)) + 1#32 = -BitVec.ofNat 32 k := by
  apply BitVec.eq_of_toNat_eq
  have hk0 : k < 2 ^ 32 := by omega
  have h1 : (BitVec.ofNat 32 (k + 1)).toNat = k + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  have h2 : (BitVec.ofNat 32 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk0]
  rw [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_neg, h1, h2]
  have hOne : (1#32 : BitVec 32).toNat = 1 := rfl
  rw [hOne]
  omega

theorem bv32_neg_ofNat_ne_zero (k : Nat) (hk : k + 1 < 2 ^ 32) :
    (-BitVec.ofNat 32 (k + 1) == 0#32) = false := by
  have hne : -BitVec.ofNat 32 (k + 1) ≠ 0#32 := by
    intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at this
    change (2 ^ 32 - (k + 1)) % 2 ^ 32 = 0 at this
    omega
  exact beq_false_of_ne hne

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
