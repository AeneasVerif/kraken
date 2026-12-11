/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Header

/-!
# Shared Pure-GMP Radix-Tree & ROM-Scanning Kit for `bao1x-boot0.img`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0RomGmp`)

Strictly `<= std3`, zero-`sorry`, zero-`native_decide`, zero-`bv_decide` pure-GMP (`+`, `*`,
`/`, `%`) lookup and single-pass ROM-scanning automation shared across all `Boot0` proof modules:

1. **Parametric `RadixTree4 (α : Type)`:** unifies `ChunkTree4` and `WordTree4` with pure-GMP
   `getFast` (`/` & `%`) and bitwise-equivalence theorem `getFast_eq`.
2. **Line-Width-Safe Chunk Packing (`mkChunk1024`):** packs four 256-bit (`64`-hex-char) words
   into a 1024-bit (`128`-byte) little-endian chunk without `> 100`-char source lines.
3. **Pure-GMP `boot0ChunkTree` Readers:** `getChunkFast` + `getChunkFast_eq`,
   `chunkReadU16Fast` / `chunkReadU32Fast` + `boot0U16At_toNat_eq` / `boot0U32At_toNat_eq`,
   `boot0ReadBytes`, `boot0ReadU32s`, `bytesToNatLE`, `boot0ReadNatLE_byte`, and
   `bv32_extract_toNat` / `bv32_extract_beq_nat` / `bv32_getLsbD_eq_nat`.
4. **Universal Single-Pass Even-Slot Scanner (`scanBoot0EvenSlots` + `scanBoot0EvenSlots_sound`):**
   proves `∀ off, lo ≤ off → off < hi → off % 2 = 0 → P off (boot0U32At off).toNat = true`
   for any decidable word predicate `P` in a single pure-GMP pass over `boot0ChunkTree`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

@[expose] public section

/-! ## 1. Parametric 4-Way Radix Tree (`RadixTree4`) & `mkChunk1024` -/

/-- Parametric 4-way radix tree for O(depth) kernel lookup without pattern-match blowup. -/
inductive RadixTree4 (α : Type) where
  | empty
  | leaf (val : α)
  | node4 (c0 c1 c2 c3 : RadixTree4 α)
  deriving Repr, DecidableEq

/-- Pure-GMP (`/` & `%`) lookup in a `RadixTree4 α` of depth `d` with default `zero`. -/
def RadixTree4.getFast {α : Type} (zero : α) : Nat → RadixTree4 α → Nat → α
  | _, .empty, _ => zero
  | _, .leaf v, _ => v
  | 0, .node4 c0 _ _ _, _ => RadixTree4.getFast zero 0 c0 0
  | d + 1, .node4 c0 c1 c2 c3, idx =>
    let q := (idx / 4 ^ d) % 4
    if q == 0 then RadixTree4.getFast zero d c0 idx
    else if q == 1 then RadixTree4.getFast zero d c1 idx
    else if q == 2 then RadixTree4.getFast zero d c2 idx
    else RadixTree4.getFast zero d c3 idx

/-- Bitwise (`>>>` & `&&&`) lookup in a `RadixTree4 α` (matching `ChunkTree4.get`). -/
def RadixTree4.getBit {α : Type} (zero : α) : Nat → RadixTree4 α → Nat → α
  | _, .empty, _ => zero
  | _, .leaf v, _ => v
  | 0, .node4 c0 _ _ _, _ => RadixTree4.getBit zero 0 c0 0
  | d + 1, .node4 c0 c1 c2 c3, idx =>
    let q := (idx >>> (2 * d)) &&& 3
    if q == 0 then RadixTree4.getBit zero d c0 idx
    else if q == 1 then RadixTree4.getBit zero d c1 idx
    else if q == 2 then RadixTree4.getBit zero d c2 idx
    else RadixTree4.getBit zero d c3 idx

private theorem radix_quad_eq (d idx : Nat) :
    (idx / 4 ^ d) % 4 = (idx >>> (2 * d)) &&& 3 := by
  rw [Nat.shiftRight_eq_div_pow, show (3 : Nat) = 2 ^ 2 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod, show 2 ^ (2 * d) = 4 ^ d by rw [Nat.pow_mul]]

/-- Pure-GMP `RadixTree4.getFast` agrees identically with bitwise `RadixTree4.getBit`. -/
theorem RadixTree4.getFast_eq {α : Type} (zero : α) :
    ∀ (d : Nat) (t : RadixTree4 α) (idx : Nat), t.getFast zero d idx = t.getBit zero d idx
  | _, .empty, _ => rfl
  | _, .leaf _, _ => rfl
  | 0, .node4 c0 _ _ _, _ => RadixTree4.getFast_eq zero 0 c0 0
  | d + 1, .node4 c0 c1 c2 c3, idx => by
    unfold RadixTree4.getFast RadixTree4.getBit; dsimp only; rw [radix_quad_eq d idx]
    split
    · exact RadixTree4.getFast_eq zero d c0 idx
    · split
      · exact RadixTree4.getFast_eq zero d c1 idx
      · split <;> exact RadixTree4.getFast_eq zero d _ idx

/-- Embed `ChunkTree4` into `RadixTree4 Nat`. -/
def ChunkTree4.toRadixTree4 : ChunkTree4 → RadixTree4 Nat
  | .zero => .empty
  | .leaf v => .leaf v
  | .node4 c0 c1 c2 c3 =>
    .node4 c0.toRadixTree4 c1.toRadixTree4 c2.toRadixTree4 c3.toRadixTree4

/-- Precomputed `2 ^ 240` (fits within `<= 100` source columns). -/
abbrev pow2_240 : Nat := 0x1000000000000000000000000000000000000000000000000000000000000

/-- Precomputed `2 ^ 256` (fits within `<= 100` source columns). -/
abbrev pow2_256 : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000

/-- Precomputed `2 ^ 512 = 2 ^ 256 * 2 ^ 256`. -/
def pow2_512 : Nat := pow2_256 * pow2_256

/-- Precomputed `2 ^ 1008 = 2 ^ 512 * (2 ^ 256 * 2 ^ 240)`. -/
def pow2_1008 : Nat := pow2_512 * (pow2_256 * pow2_240)

theorem pow2_240_eq : pow2_240 = 2 ^ 240 := by decide

theorem pow2_256_eq : pow2_256 = 2 ^ 256 := by decide

set_option exponentiation.threshold 2048 in
theorem pow2_1008_eq : pow2_1008 = 2 ^ 1008 := by
  unfold pow2_1008 pow2_512
  rw [pow2_256_eq, pow2_240_eq, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]

/-- Pack four 256-bit (`64`-hex-char) words `(w3, w2, w1, w0)` (MSB `w3` .. LSB `w0`) into a
1024-bit (`128`-byte) little-endian chunk for `<= 100`-char ROM & bitmap tables. -/
def mkChunk1024 (w3 w2 w1 w0 : Nat) : Nat :=
  w0 + pow2_256 * (w1 + pow2_256 * (w2 + pow2_256 * w3))

/-! ## 2. Pure-GMP `boot0ChunkTree` & Halfword/Word Readers -/

/-- Native GMP-arithmetic (`/` & `%`) chunk lookup over `ChunkTree4`. -/
def getChunkFast : Nat → ChunkTree4 → Nat → Nat
  | _, .zero, _ => 0
  | _, .leaf v, _ => v
  | 0, .node4 c0 _ _ _, _ => getChunkFast 0 c0 0
  | d + 1, .node4 c0 c1 c2 c3, idx =>
    let q := (idx / 4 ^ d) % 4
    if q == 0 then getChunkFast d c0 idx
    else if q == 1 then getChunkFast d c1 idx
    else if q == 2 then getChunkFast d c2 idx
    else getChunkFast d c3 idx

/-- Pure-GMP `getChunkFast` agrees identically with `ChunkTree4.get`. -/
theorem getChunkFast_eq :
    ∀ (d : Nat) (t : ChunkTree4) (idx : Nat), getChunkFast d t idx = ChunkTree4.get d t idx
  | _, .zero, _ => rfl
  | _, .leaf _, _ => rfl
  | 0, .node4 c0 _ _ _, _ => getChunkFast_eq 0 c0 0
  | d + 1, .node4 c0 c1 c2 c3, idx => by
    unfold getChunkFast ChunkTree4.get; dsimp only; rw [radix_quad_eq d idx]
    split
    · exact getChunkFast_eq d c0 idx
    · split
      · exact getChunkFast_eq d c1 idx
      · split <;> exact getChunkFast_eq d _ idx

theorem ChunkTree4.toRadixTree4_getFast :
    ∀ (d : Nat) (t : ChunkTree4) (idx : Nat),
      t.toRadixTree4.getFast 0 d idx = ChunkTree4.get d t idx
  | _, .zero, _ => rfl
  | _, .leaf _, _ => rfl
  | 0, .node4 c0 _ _ _, _ => ChunkTree4.toRadixTree4_getFast 0 c0 0
  | d + 1, .node4 c0 c1 c2 c3, idx => by
    unfold ChunkTree4.toRadixTree4 RadixTree4.getFast ChunkTree4.get
    dsimp only; rw [radix_quad_eq d idx]
    split
    · exact ChunkTree4.toRadixTree4_getFast d c0 idx
    · split
      · exact ChunkTree4.toRadixTree4_getFast d c1 idx
      · split <;> exact ChunkTree4.toRadixTree4_getFast d _ idx

/-- Pure-GMP lookup of 128-byte chunk `cIdx` in `boot0ChunkTree`. -/
def boot0ChunkAt (cIdx : Nat) : Nat :=
  getChunkFast 5 boot0ChunkTree cIdx

theorem boot0ChunkAt_eq (cIdx : Nat) : boot0ChunkAt cIdx = boot0ChunkTree.get 5 cIdx :=
  getChunkFast_eq 5 boot0ChunkTree cIdx

/-- Pure-GMP 16-bit halfword read from 128-byte `chunk` at intra-chunk byte offset `inC ≤ 126`. -/
def chunkReadU16Fast (chunk inC : Nat) : Nat :=
  (chunk / 2 ^ (inC * 8)) % 65536

/-- Pure-GMP 32-bit word read from consecutive 128-byte chunks `(chunk, nextChunk)` at even
intra-chunk offset `inC ≤ 126`. -/
def chunkReadU32Fast (chunk nextChunk inC : Nat) : Nat :=
  if inC ≤ 124 then (chunk / 2 ^ (inC * 8)) % 4294967296
  else ((chunk / pow2_1008) % 65536) + (nextChunk % 65536) * 65536

theorem boot0ByteAt_toNat_lt (k : Nat) (hk : k < bao1xBoot0Size) :
    (boot0ByteAt k).toNat = (boot0ChunkAt (k / 128) / 2 ^ ((k % 128) * 8)) % 256 := by
  unfold boot0ByteAt
  simp only [hk, ↓reduceIte]
  have hsh : k >>> 7 = k / 128 := by simp [Nat.shiftRight_eq_div_pow]
  have hmod : k &&& 127 = k % 128 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod k 7
  have hsh3 : (k % 128) <<< 3 = (k % 128) * 8 := by simp [Nat.shiftLeft_eq]
  have hlt : (boot0ChunkTree.get 5 (k >>> 7) >>> ((k &&& 127) <<< 3)) &&& 0xFF < 256 := by
    rw [show (0xFF : Nat) = 2 ^ 8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  change ((boot0ChunkTree.get 5 (k >>> 7) >>> ((k &&& 127) <<< 3)) &&& 0xFF) % 256 = _
  rw [Nat.mod_eq_of_lt hlt, hsh, hmod, hsh3, ← boot0ChunkAt_eq,
    Nat.shiftRight_eq_div_pow, show (0xFF : Nat) = 2 ^ 8 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem or_mul_two_pow_eq_add (a b k : Nat) (ha : a < 2 ^ k) :
    (b <<< k) ||| a = a + b * 2 ^ k := by
  rw [Nat.or_comm]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.add_comm a, Nat.mul_comm b,
    Nat.testBit_two_pow_mul_add b ha]
  by_cases hi : i < k
  · simp [hi, show ¬ k ≤ i by omega]
  · have ha0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi, show k ≤ i by omega, ha0]

private theorem u8_pair_add_eq (c s : Nat) :
    (c / 2 ^ (s * 8)) % 256 + ((c / 2 ^ ((s + 1) * 8)) % 256) * 256 =
      (c / 2 ^ (s * 8)) % 65536 := by
  have hpow : 2 ^ ((s + 1) * 8) = 2 ^ (s * 8) * 256 := by
    rw [show (s + 1) * 8 = s * 8 + 8 by omega, Nat.pow_add]
  rw [hpow, ← Nat.div_div_eq_div_mul]
  let q := c / 2 ^ (s * 8)
  omega

private theorem u16_pair_add_eq (c s : Nat) :
    (c / 2 ^ (s * 8)) % 65536 + ((c / 2 ^ ((s + 2) * 8)) % 65536) * 65536 =
      (c / 2 ^ (s * 8)) % 4294967296 := by
  have hpow : 2 ^ ((s + 2) * 8) = 2 ^ (s * 8) * 65536 := by
    rw [show (s + 2) * 8 = s * 8 + 16 by omega, Nat.pow_add]
  rw [hpow, ← Nat.div_div_eq_div_mul]
  let q := c / 2 ^ (s * 8)
  omega

/-- Pure-GMP halfword equivalence: `(boot0U16At off).toNat = chunkReadU16Fast ...`. -/
theorem boot0U16At_toNat_eq (off : Nat) (hEven : off % 2 = 0)
    (hBound : off + 2 ≤ bao1xBoot0Size) :
    (boot0U16At off).toNat = chunkReadU16Fast (boot0ChunkAt (off / 128)) (off % 128) := by
  have hDiv : (off + 1) / 128 = off / 128 := by omega
  have hMod : (off + 1) % 128 = off % 128 + 1 := by omega
  unfold boot0U16At chunkReadU16Fast
  rw [BitVec.toNat_append, UInt8.toNat_toBitVec, UInt8.toNat_toBitVec,
    or_mul_two_pow_eq_add _ _ 8 (boot0ByteAt off).toNat_lt,
    boot0ByteAt_toNat_lt off (by omega), boot0ByteAt_toNat_lt (off + 1) (by omega),
    hDiv, hMod]
  exact u8_pair_add_eq _ _

/-- Pure-GMP word equivalence: `(boot0U32At off).toNat = chunkReadU32Fast ...`. -/
theorem boot0U32At_toNat_eq (off : Nat) (hEven : off % 2 = 0)
    (hBound : off + 4 ≤ bao1xBoot0Size) :
    (boot0U32At off).toNat =
      chunkReadU32Fast (boot0ChunkAt (off / 128)) (boot0ChunkAt (off / 128 + 1)) (off % 128) := by
  have hLo := boot0U16At_toNat_eq off hEven (by omega)
  have hHi := boot0U16At_toNat_eq (off + 2) (by omega) (by omega)
  have hApp : (boot0U32At off).toNat =
      (boot0U16At off).toNat + (boot0U16At (off + 2)).toNat * 65536 := by
    unfold boot0U32At boot0U16At
    simp only [BitVec.toNat_append, UInt8.toNat_toBitVec]
    have h0 := (boot0ByteAt off).toNat_lt; have h1 := (boot0ByteAt (off + 1)).toNat_lt
    have h2 := (boot0ByteAt (off + 2)).toNat_lt
    have hb01 := or_mul_two_pow_eq_add (boot0ByteAt off).toNat (boot0ByteAt (off + 1)).toNat 8 h0
    have hb23 :=
      or_mul_two_pow_eq_add (boot0ByteAt (off + 2)).toNat (boot0ByteAt (off + 3)).toNat 8 h2
    have hlo24 := or_mul_two_pow_eq_add
      ((boot0ByteAt (off + 1)).toNat <<< 8 ||| (boot0ByteAt off).toNat)
      (boot0ByteAt (off + 2)).toNat 16 (by rw [hb01]; omega)
    rw [or_mul_two_pow_eq_add _ _ 24 (by rw [hlo24, hb01]; omega), hlo24, hb01, hb23]; omega
  rw [hApp, hLo, hHi]
  unfold chunkReadU32Fast chunkReadU16Fast
  by_cases h124 : off % 128 ≤ 124
  · simp only [h124, ↓reduceIte]
    have hDiv2 : (off + 2) / 128 = off / 128 := by omega
    have hMod2 : (off + 2) % 128 = off % 128 + 2 := by omega
    rw [hDiv2, hMod2]
    exact u16_pair_add_eq _ _
  · simp only [h124, ↓reduceIte]
    have h126 : off % 128 = 126 := by omega
    have hDiv2 : (off + 2) / 128 = off / 128 + 1 := by omega
    have hMod2 : (off + 2) % 128 = 0 := by omega
    rw [hDiv2, hMod2, h126, pow2_1008_eq]
    simp only [Nat.zero_mul, Nat.pow_zero, Nat.div_one, show 126 * 8 = 1008 by decide]

/-! ## 3. ROM Byte/Word Slice Readers & BitVec-to-Nat Extraction Lemmas -/

/-- Read `n` consecutive bytes from `bao1x-boot0.img` starting at byte offset `off`. -/
def boot0ReadBytes (off n : Nat) : List UInt8 :=
  (List.range n).map (fun i => boot0ByteAt (off + i))

/-- Read `n` consecutive little-endian 32-bit words from `bao1x-boot0.img` starting at `off`. -/
def boot0ReadU32s (off n : Nat) : List (BitVec 32) :=
  (List.range n).map (fun i => boot0U32At (off + 4 * i))

/-- Pack a list of bytes in little-endian order into a `Nat`. -/
def bytesToNatLE : List UInt8 → Nat
  | []      => 0
  | b :: bs => b.toNat + (bytesToNatLE bs <<< 8)

/-- Extract byte `i` from `boot0ReadNatLE off n` (for `i < n`). -/
theorem boot0ReadNatLE_byte (off : Nat) :
    ∀ (n i : Nat), i < n →
      ((boot0ReadNatLE off n >>> (8 * i)) % 256) = (boot0ByteAt (off + i)).toNat
  | 0, _, hi => by omega
  | _ + 1, 0, _ => by
    unfold boot0ReadNatLE
    simp only [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero]
    have hlt : (boot0ByteAt off).toNat < 256 := (boot0ByteAt off).toNat_lt
    rw [Nat.shiftLeft_eq]
    omega
  | n + 1, i + 1, hi => by
    unfold boot0ReadNatLE
    have hlt : (boot0ByteAt off).toNat < 256 := (boot0ByteAt off).toNat_lt
    have hdiv : ((boot0ByteAt off).toNat + (boot0ReadNatLE (off + 1) n <<< 8)) >>> (8 * (i + 1)) =
        (boot0ReadNatLE (off + 1) n) >>> (8 * i) := by
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ (8 * (i + 1)) = 256 * 2 ^ (8 * i) := by
        rw [show 8 * (i + 1) = 8 + 8 * i by omega, Nat.pow_add]
      rw [hpow, ← Nat.div_div_eq_div_mul]
      have hstep : ((boot0ByteAt off).toNat + boot0ReadNatLE (off + 1) n * 256) / 256 =
          boot0ReadNatLE (off + 1) n := by omega
      exact congrArg (· / 2 ^ (8 * i)) hstep
    rw [hdiv, boot0ReadNatLE_byte (off + 1) n i (by omega), Nat.add_assoc, Nat.add_comm 1 i]

theorem bv32_extract_toNat (w : BitVec 32) (start len : Nat) :
    (w.extractLsb' start len).toNat = (w.toNat / 2 ^ start) % 2 ^ len := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem bv32_extract_beq_nat (w : BitVec 32) (start len k : Nat) (hk : k < 2 ^ len) :
    (w.extractLsb' start len == BitVec.ofNat len k) =
      (((w.toNat / 2 ^ start) % 2 ^ len) == k) := by
  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; constructor
  · intro h; have hn := congrArg BitVec.toNat h
    rwa [bv32_extract_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at hn
  · intro hn; apply BitVec.eq_of_toNat_eq
    rwa [bv32_extract_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

theorem bv32_getLsbD_eq_nat (w : BitVec 32) (i : Nat) :
    w.getLsbD i = (((w.toNat / 2 ^ i) % 2) == 1) := by
  rw [BitVec.getLsbD, Nat.testBit, Nat.and_comm, show (1 : Nat) = 2 ^ 1 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  cases h : (w.toNat / 2 ^ i) % 2 with
  | zero => rfl
  | succ k =>
    have hlt : (w.toNat / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hk0 : k = 0 := by omega
    subst hk0; rfl

/-! ## 4. Universal Single-Pass Pure-GMP Scanner (`scanBoot0EvenSlots`) -/

/-- Scan `k` consecutive even intra-chunk offsets `inC, inC + 2, ...` inside chunk `cIdx`,
shifting `rem` down by `65536` (`2^16`) per step in pure GMP arithmetic. -/
def scanChunkEvenSlots (P : Nat → Nat → Bool) (lo hi cIdx : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k + 1, inC, rem =>
    let off := cIdx * 128 + inC
    (if lo ≤ off ∧ off < hi then P off (rem % 4294967296) else true) &&
      scanChunkEvenSlots P lo hi cIdx k (inC + 2) (rem / 65536)

/-- Scan all `64` even offsets (`0, 2, ..., 126`) inside 128-byte chunk `cIdx`. -/
def scanChunkFull (P : Nat → Nat → Bool) (lo hi cIdx : Nat) : Bool :=
  let cur := boot0ChunkAt cIdx
  scanChunkEvenSlots P lo hi cIdx 63 0 cur &&
    let off := cIdx * 128 + 126
    if lo ≤ off ∧ off < hi then
      let nxt := boot0ChunkAt (cIdx + 1)
      P off (((cur / pow2_1008) % 65536) + (nxt % 65536) * 65536)
    else true

/-- Balanced binary-tree scan over chunk range `[cIdx, cIdx + 2^d)`, pruning subtrees outside
`[lo, hi)`. -/
def scanChunkRange (P : Nat → Nat → Bool) (lo hi : Nat) : Nat → Nat → Bool
  | 0, cIdx =>
    if (cIdx + 1) * 128 ≤ lo ∨ hi ≤ cIdx * 128 then true else scanChunkFull P lo hi cIdx
  | d + 1, cIdx =>
    if (cIdx + 2 ^ (d + 1)) * 128 ≤ lo ∨ hi ≤ cIdx * 128 then true
    else scanChunkRange P lo hi d cIdx && scanChunkRange P lo hi d (cIdx + 2 ^ d)

/-- Universal single-pass pure-GMP scanner over all even offsets `off ∈ [lo, hi)` of
`bao1x-boot0.img` (`2^10 = 1024` chunks covers all `131,072 > 93,296` bytes). -/
def scanBoot0EvenSlots (P : Nat → Nat → Bool) (lo hi : Nat) : Bool :=
  scanChunkRange P lo hi 10 0

private theorem scanChunkEvenSlots_sound (P : Nat → Nat → Bool) (lo hi cIdx cur : Nat) :
    ∀ (k inC : Nat),
      scanChunkEvenSlots P lo hi cIdx k inC (cur / 2 ^ (inC * 8)) = true →
      ∀ j < k,
        let off := cIdx * 128 + (inC + 2 * j)
        lo ≤ off → off < hi →
          P off ((cur / 2 ^ ((inC + 2 * j) * 8)) % 4294967296) = true
  | 0, _, _, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, inC, h, j, hj, hLo, hHi => by
    unfold scanChunkEvenSlots at h
    simp only [Bool.and_eq_true] at h
    cases j with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero] at hLo hHi ⊢
      have h1 := h.1
      simp only [hLo, hHi, and_self, ↓reduceIte] at h1
      exact h1
    | succ j' =>
      have h2 := h.2
      have hDiv : (cur / 2 ^ (inC * 8)) / 65536 = cur / 2 ^ ((inC + 2) * 8) := by
        rw [Nat.div_div_eq_div_mul, show (65536 : Nat) = 2 ^ 16 by rfl, ← Nat.pow_add,
          show inC * 8 + 16 = (inC + 2) * 8 by omega]
      rw [hDiv] at h2
      have hRec := scanChunkEvenSlots_sound P lo hi cIdx cur k (inC + 2) h2 j' (by omega)
      have hIdx : inC + 2 + 2 * j' = inC + 2 * (j' + 1) := by omega
      rw [hIdx] at hRec
      exact hRec hLo hHi

private theorem scanChunkFull_sound (P : Nat → Nat → Bool) (lo hi cIdx : Nat)
    (h : scanChunkFull P lo hi cIdx = true)
    (inC : Nat) (hEven : inC % 2 = 0) (hLt : inC < 128)
    (hLo : lo ≤ cIdx * 128 + inC) (hHi : cIdx * 128 + inC < hi) :
    P (cIdx * 128 + inC)
      (chunkReadU32Fast (boot0ChunkAt cIdx) (boot0ChunkAt (cIdx + 1)) inC) = true := by
  unfold scanChunkFull at h
  simp only [Bool.and_eq_true] at h
  unfold chunkReadU32Fast
  by_cases h124 : inC ≤ 124
  · simp only [h124, ↓reduceIte]
    have hScan := scanChunkEvenSlots_sound P lo hi cIdx (boot0ChunkAt cIdx) 63 0
      (by simpa using h.1) (inC / 2) (by omega)
    have hEq : 0 + 2 * (inC / 2) = inC := by omega
    rw [hEq] at hScan; exact hScan hLo hHi
  · simp only [h124, ↓reduceIte]
    have h126 : inC = 126 := by omega
    subst h126
    have h2 := h.2
    simp only [hLo, hHi, and_self, ↓reduceIte] at h2
    exact h2

private theorem scanChunkRange_sound (P : Nat → Nat → Bool) (lo hi : Nat) :
    ∀ (d cIdx : Nat),
      scanChunkRange P lo hi d cIdx = true →
      ∀ c, cIdx ≤ c → c < cIdx + 2 ^ d →
        lo < (c + 1) * 128 → c * 128 < hi →
        scanChunkFull P lo hi c = true
  | 0, cIdx, h, c, hGe, hLt, hLo, hHi => by
    have hc : c = cIdx := by omega
    subst hc
    unfold scanChunkRange at h
    have hNotOut : ¬((c + 1) * 128 ≤ lo ∨ hi ≤ c * 128) := by omega
    simp only [hNotOut, ↓reduceIte] at h
    exact h
  | d + 1, cIdx, h, c, hGe, hLt, hLo, hHi => by
    unfold scanChunkRange at h
    have hPow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    have hNotOut : ¬((cIdx + 2 ^ (d + 1)) * 128 ≤ lo ∨ hi ≤ cIdx * 128) := by omega
    simp only [hNotOut, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hLeft : c < cIdx + 2 ^ d
    · exact scanChunkRange_sound P lo hi d cIdx h.1 c hGe hLeft hLo hHi
    · exact scanChunkRange_sound P lo hi d (cIdx + 2 ^ d) h.2 c (by omega) (by omega) hLo hHi

/-- **Universal Single-Pass ROM Scanner Soundness (`scanBoot0EvenSlots_sound`):**
If `scanBoot0EvenSlots P lo hi = true` and `hi + 3 ≤ bao1xBoot0Size`, then EVERY even offset
`off ∈ [lo, hi)` satisfies `P off (boot0U32At off).toNat = true`! -/
theorem scanBoot0EvenSlots_sound (P : Nat → Nat → Bool) (lo hi : Nat)
    (hHi : hi + 3 ≤ bao1xBoot0Size)
    (hScan : scanBoot0EvenSlots P lo hi = true) :
    ∀ off, lo ≤ off → off < hi → off % 2 = 0 →
      P off (boot0U32At off).toNat = true := by
  intro off hLo hLt hEven
  have hBound : off + 4 ≤ bao1xBoot0Size := by omega
  have hC : off / 128 < 2 ^ 10 := by
    have hSz : bao1xBoot0Size = 93296 := rfl
    omega
  have hFull := scanChunkRange_sound P lo hi 10 0 hScan (off / 128)
    (Nat.zero_le _) (by simpa using hC) (by omega) (by omega)
  have hSplit : (off / 128) * 128 + off % 128 = off := by omega
  have hRes := scanChunkFull_sound P lo hi (off / 128) hFull (off % 128)
    (by omega) (Nat.mod_lt _ (by decide)) (by omega) (by omega)
  rw [hSplit] at hRes
  rw [boot0U32At_toNat_eq off hEven hBound]
  exact hRes

/-! ## 5. Axiom Hygiene Audit (`<= std3`) -/

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.RadixTree4.getFast_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RadixTree4.getFast_eq
/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.getChunkFast_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms getChunkFast_eq
/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.boot0U16At_toNat_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms boot0U16At_toNat_eq
/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.boot0U32At_toNat_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms boot0U32At_toNat_eq
/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.boot0ReadNatLE_byte' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms boot0ReadNatLE_byte
/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.scanBoot0EvenSlots_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms scanBoot0EvenSlots_sound

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
