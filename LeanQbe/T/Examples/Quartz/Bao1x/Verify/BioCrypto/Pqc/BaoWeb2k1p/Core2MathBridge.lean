/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.ImageData2k1p
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math.MlKemPlantardMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math.MlKemNttMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math.MlKemParamMath

/-!
# Pure Mathematical Bridge for BaoWeb `2K+1P` Core 2 Poly Engine (`Core2MathBridge`)

Zero-Kraken-TCB algebraic and bit-level soundness lemmas connecting the exact `.rodata`
constants, 16-bit SWAR Plantard NTT/INTT/BMAC arithmetic, SWAR `CBD_2`, zero-`caddq` affine
`Compress_d` (`d ∈ {1, 4, 10}`), `Decompress_d`, and 32-bit FIFO bitstream `ByteEncode_d` /
`ByteDecode_d` (`d ∈ {1, 4, 10, 12}`) of `baoweb_2k1p_768_c2` directly to
`BoringSsl.Ref.MlKem768` and `Pqc.Math`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Core 2 `.rodata` Constants & Kernel-Checked Plantard/Zeta Certificates -/

/-- Exact 90-word `.rodata` table of `baoweb_2k1p_768_c2` at `0x758..0x8c0`. -/
def core2RodataWords : List (BitVec 32) := baoweb_2k1p_768_c2.rodataWords

theorem core2RodataWords_length : core2RodataWords.length = 90 := by decide

/-- Extract the `k`-th 16-bit Plantard zeta entry (`k < 128`) at byte offset `104 + 2 * k`
inside `.Lp_consts`. -/
def core2ZetaU16 (k : Nat) : Nat :=
  let w := core2RodataWords.getD (26 + k / 2) 0#32
  if k % 2 = 0 then (w.extractLsb' 0 16).toNat else (w.extractLsb' 16 16).toNat

/-- Exact `.rodata` header constants (`w[0..11]`, bytes `0..47`) of `baoweb_2k1p_768_c2`. -/
theorem core2Rodata_header_ok :
    core2RodataWords.getD 0 0#32 = 0x6ba8f301#32 ∧
    core2RodataWords.getD 1 0#32 = 0x0013afb8#32 ∧
    core2RodataWords.getD 2 0#32 = 0x912fe8a0#32 ∧
    core2RodataWords.getD 3 0#32 = 0x94921c26#32 ∧
    core2RodataWords.getD 4 0#32 = 0x5b075b07#32 ∧
    core2RodataWords.getD 5 0#32 = 0x00000000#32 ∧
    core2RodataWords.getD 6 0#32 = 0x97f44fac#32 ∧
    core2RodataWords.getD 7 0#32 = 0x55555555#32 ∧
    core2RodataWords.getD 8 0#32 = 0x33333333#32 ∧
    core2RodataWords.getD 9 0#32 = 0xCCCCCCCC#32 ∧
    core2RodataWords.getD 10 0#32 = 0x0CFF0CFF#32 ∧
    core2RodataWords.getD 11 0#32 = 0x00070007#32 := by
  decide

/-- Exact compression parameter table (`ctbl`, `w[12..25]`, bytes `48..103`) of
`baoweb_2k1p_768_c2` for `kind ∈ {0:d1, 1:d4, 2:d10, 3:d12}`. -/
theorem core2Rodata_ctbl_ok :
    core2RodataWords.getD 12 0#32 = 1#32 ∧
    core2RodataWords.getD 13 0#32 = 0x0013afb3#32 ∧
    core2RodataWords.getD 14 0#32 = 0x40001ca6#32 ∧
    core2RodataWords.getD 15 0#32 = 0x3fd8bd40#32 ∧
    core2RodataWords.getD 16 0#32 = 4#32 ∧
    core2RodataWords.getD 17 0#32 = 0x0013afb3#32 ∧
    core2RodataWords.getD 18 0#32 = 0x0800394c#32 ∧
    core2RodataWords.getD 19 0#32 = 0x07d8d9e6#32 ∧
    core2RodataWords.getD 20 0#32 = 10#32 ∧
    core2RodataWords.getD 21 0#32 = 0x0013afb6#32 ∧
    core2RodataWords.getD 22 0#32 = 0x00200924#32 ∧
    core2RodataWords.getD 23 0#32 = 0xfff8a9b8#32 ∧
    core2RodataWords.getD 24 0#32 = 12#32 ∧
    core2RodataWords.getD 25 0#32 = 0#32 := by
  decide

/-- Exact Plantard constant identifications for `w[0], w[1], w[2], w[3], w[6]` and
fused BMAC-unscale / INTT-scale algebraic inverses mod `3329`. -/
theorem core2Rodata_plantard_ids :
    (0x6ba8f301#32 : BitVec 32).toNat = mlkemQInv32 ∧
    (0x0013afb8#32 : BitVec 32).toNat = makePlantardZu mlkemQ mlkemQInv32 1 ∧
    (0x912fe8a0#32 : BitVec 32).toNat = makePlantardZu mlkemQ mlkemQInv32 1888 ∧
    (0x94921c26#32 : BitVec 32).toNat = makePlantardZu mlkemQ mlkemQInv32 1932 ∧
    (0x97f44fac#32 : BitVec 32).toNat = makePlantardZu mlkemQ mlkemQInv32 1976 ∧
    (1976 * mlkemNegInvPow32) % mlkemQ = 1 ∧
    (1888 * mlkemNegInvPow32) % mlkemQ = mlkemInv128 ∧
    (1932 * mlkemNegInvPow32) % mlkemQ =
      (mlkemInv128 * nttRootQ mlkemQ mlkemZeta 1) % mlkemQ ∧
    (nttRootQ mlkemQ mlkemZeta 1 + invNttRootQ mlkemQ mlkemZeta 1) % mlkemQ = 0 ∧
    (1888 * 128) % mlkemQ = 1976 ∧
    (1888 * nttRootQ mlkemQ mlkemZeta 1) % mlkemQ = 1932 := by
  decide +kernel

/-- All 128 16-bit zeta entries in `.Lp_consts + 104` equal
`(-nttRootQ 3329 17 k * 2^32) mod 3329` (so multiplying by `qInv32 mod 2^32` produces
`makePlantardZu 3329 mlkemQInv32 (nttRootQ 3329 17 k)`). -/
theorem core2ZetaU16_eq_neg_root (k : Fin 128) :
    core2ZetaU16 k.val =
      (mlkemQ - (nttRootQ mlkemQ mlkemZeta k.val * 2 ^ 32) % mlkemQ) % mlkemQ := by
  revert k
  decide +kernel

/-- Multiplying any Core 2 zeta entry by `qInv32` modulo `2^32` yields the exact
`makePlantardZu` constant for `nttRootQ 3329 17 k`. -/
theorem core2Zeta_mul_qInv32 (k : Fin 128) :
    (core2ZetaU16 k.val * mlkemQInv32) % 2 ^ 32 =
      makePlantardZu mlkemQ mlkemQInv32 (nttRootQ mlkemQ mlkemZeta k.val) := by
  rw [core2ZetaU16_eq_neg_root k]
  rfl

/-- Exact BMAC pair root identities (`j < 64`):
- even pair `2*j`: `core2ZetaU16 (64 + j) * qInv32 = makePlantardZu (modRootQ (2*j))`,
- odd pair `2*j + 1`: `(-zu + 1) mod 2^32 = makePlantardZu (modRootQ (2*j + 1))`. -/
theorem core2Bmac_roots_exact (j : Fin 64) :
    let zu := (core2ZetaU16 (64 + j.val) * mlkemQInv32) % 2 ^ 32
    zu = makePlantardZu mlkemQ mlkemQInv32 (modRootQ mlkemQ mlkemZeta (2 * j.val)) ∧
    ((2 ^ 32 - zu) + 1) % 2 ^ 32 =
      makePlantardZu mlkemQ mlkemQInv32 (modRootQ mlkemQ mlkemZeta (2 * j.val + 1)) := by
  revert j
  decide +kernel

/-- Exact INTT root negation identity for all 6 SWAR layers `L ∈ {1..6}` (`step = 2^L`,
`blk < step`): walking `zetas` backwards at `k =
  2*step - 1 - blk` produces `-invNttRootQ (step + blk)`
mod `3329`, matching Core 2's `(b - a) * nttRootQ k ≡ (a - b) * invNttRootQ (step + blk)`. -/
theorem core2Intt_roots_neg_exact :
    ∀ (L : Fin 6) (blk : Fin 64),
      let step := 2 ^ (L.val + 1)
      blk.val < step →
      (nttRootQ mlkemQ mlkemZeta (2 * step - 1 - blk.val) +
        invNttRootQ mlkemQ mlkemZeta (step + blk.val)) % mlkemQ = 0 := by
  decide +kernel

/-! ## 2. BitVec Plantard, SWAR Packing, `CBD_2`, & `d = 1` Compression Algebra -/

/-- Pure 32-bit unsigned high-half multiply (`MULHU`) without Kraken dependency. -/
noncomputable def u32Mulhu (a b : BitVec 32) : BitVec 32 :=
  BitVec.ofNat 32 ((a.toNat * b.toNat) / 2 ^ 32)

theorem u32Mulhu_toNat (a b : BitVec 32) :
    (u32Mulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 32 := by
  unfold u32Mulhu
  have ha := a.isLt
  have hb := b.isLt
  have hmul : a.toNat * b.toNat < 2 ^ 32 * 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_sub_one_of_lt ha) (Nat.le_sub_one_of_lt hb))
      (by decide)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hmul)]

/-- 2-instruction RISC-V Plantard step (`mul; mulhu gp`) equals `plantardU mlkemQ`. -/
theorem plantardU_of_u32 (a zu : BitVec 32) :
    (u32Mulhu (a * zu) (BitVec.ofNat 32 mlkemQ)).toNat = plantardU mlkemQ a.toNat zu.toNat := by
  rw [u32Mulhu_toNat, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rfl

/-- `0 - zu + 1` in 32-bit modular arithmetic equals `((2^32 - zu.toNat) + 1) % 2^32`. -/
theorem neg_add_one_toNat (zu : BitVec 32) :
    ((0#32 - zu) + 1#32).toNat = ((2 ^ 32 - zu.toNat) + 1) % 2 ^ 32 := by
  have hlt := zu.isLt
  rw [BitVec.toNat_add, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.zero_mod, Nat.reduceMod]
  by_cases h0 : zu.toNat = 0
  · simp [h0]
  · rw [Nat.mod_eq_of_lt (by omega : 4294967296 - zu.toNat + 0 < 4294967296), Nat.add_zero]

/-- Core 2 `CBD_2` inner unpack trick: `((b & 0xFF) * 0x1001) & 0x00070007` unpacks two
4-bit nibble counts `n0, n1 ∈ [0..4]` into the 16-bit SWAR pair `(n0, n1)`. -/
theorem cbd2_mul_1001_unpack (n0 n1 : Nat) (h0 : n0 ≤ 4) (h1 : n1 ≤ 4) :
    (((BitVec.ofNat 32 (n0 + 16 * n1)) * 0x00001001#32) &&& 0x00070007#32) =
      BitVec.ofNat 32 (packSwar16 n0 n1) := by
  have hfin : ∀ a b : Fin 5,
      (((BitVec.ofNat 32 (a.val + 16 * b.val)) * 0x00001001#32) &&& 0x00070007#32) =
        BitVec.ofNat 32 (packSwar16 a.val b.val) := by
    decide +kernel
  exact hfin ⟨n0, by omega⟩ ⟨n1, by omega⟩

/-- Pure algebraic `d = 1` Core 2 affine `Compress_1` equivalence (`M = 0x0013afb3`,
`B = 0x40001ca6`, `B_adj = 0x3fd8bd40`) over both canonical `[0, 3328]` and biased `[0, 4997]`. -/
theorem compressAffine_d1_eq :
    (∀ x < mlkemQ, compressAffine32 1 0x0013afb3 0x40001ca6 x = compress 1 x) ∧
    (∀ x ≤ 4997,
      compressAffine32 1 0x0013afb3 0x3fd8bd40 x = compress 1 ((x + 3327) % mlkemQ)) := by
  have hbit : ∀ (z k : Nat), k * 2147483648 ≤ z → z < (k + 1) * 2147483648 →
      (z % 2 ^ 32) / 2 ^ 31 = k % 2 := fun z k hlo hhi => by
    have hq : z / 2 ^ 31 = k := by
      have : z = 2 ^ 31 * k + (z - k * 2147483648) := by omega
      rw [this, Nat.mul_add_div (by decide : 0 < 2 ^ 31),
        Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [show (2 ^ 32 : Nat) = 2 ^ 31 * 2 by decide, Nat.mod_mul_right_div_self, hq]
  have hcheck : ∀ (B x y k : Nat),
      k * 2147483648 ≤ x * 1290163 + B → x * 1290163 + B < (k + 1) * 2147483648 →
      k % 2 = ((y * 2 + 1664) / 3329) % 2 →
      compressAffine32 1 0x0013afb3 B x = compress 1 y := by
    intro B x y k hlo hhi heq
    rw [compress_eq_halfQ_div]
    unfold compressAffine32 mlkemQ mlkemHalfQ
    exact (hbit _ k hlo hhi).trans heq
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · dsimp only [mlkemQ] at hx
    by_cases h1 : x ≤ 832
    · exact hcheck 0x40001ca6 x x 0 (Nat.zero_le _) (by omega) (by omega)
    · by_cases h2 : x ≤ 2496
      · exact hcheck 0x40001ca6 x x 1 (by omega) (by omega) (by omega)
      · exact hcheck 0x40001ca6 x x 2 (by omega) (by omega) (by omega)
  · dsimp only [mlkemQ] at *
    by_cases h1 : x < 2
    · rw [Nat.mod_eq_of_lt (by omega)]
      exact hcheck 0x3fd8bd40 x (x + 3327) 0 (Nat.zero_le _) (by omega) (by omega)
    · by_cases h2 : x < 3331
      · have hmod : (x + 3327) % 3329 = x - 2 := by omega
        rw [hmod]
        by_cases ha : x ≤ 834
        · exact hcheck 0x3fd8bd40 x (x - 2) 0 (Nat.zero_le _) (by omega) (by omega)
        · by_cases hb : x ≤ 2498
          · exact hcheck 0x3fd8bd40 x (x - 2) 1 (by omega) (by omega) (by omega)
          · exact hcheck 0x3fd8bd40 x (x - 2) 2 (by omega) (by omega) (by omega)
      · have hmod : (x + 3327) % 3329 = x - 3331 := by omega
        rw [hmod]
        by_cases ha : x ≤ 4163
        · exact hcheck 0x3fd8bd40 x (x - 3331) 2 (by omega) (by omega) (by omega)
        · exact hcheck 0x3fd8bd40 x (x - 3331) 3 (by omega) (by omega) (by omega)

/-- Combined exactness for all 3 Core 2 compression kinds (`d ∈ {1, 4, 10}`), both canonical
and `+2`-biased (`B_adj`, `x ≤ 3332` for `d = 10` and `x ≤ 4997` for `d ∈ {1, 4}`). -/
theorem core2_compressAffine_all_eq :
    (∀ x < mlkemQ,
      compressAffine32 1 0x0013afb3 0x40001ca6 x = compress 1 x ∧
      compressAffine32 4 0x0013afb3 0x0800394c x = compress 4 x ∧
      compressAffine32 10 0x0013afb6 0x00200924 x = compress 10 x) ∧
    (∀ x ≤ 3332,
      compressAffine32 10 0x0013afb6 0xfff8a9b8 x = compress 10 ((x + 3327) % mlkemQ)) ∧
    (∀ x ≤ 4997,
      compressAffine32 1 0x0013afb3 0x3fd8bd40 x = compress 1 ((x + 3327) % mlkemQ) ∧
      compressAffine32 4 0x0013afb3 0x07d8d9e6 x = compress 4 ((x + 3327) % mlkemQ)) := by
  have h3 := compressAffine_k3_eq
  refine ⟨fun x hx => ⟨compressAffine_d1_eq.1 x hx, (h3.1 x hx).2.1, (h3.1 x hx).1⟩,
    fun x hx => (h3.2.1 x hx).1,
    fun x hx => ⟨compressAffine_d1_eq.2 x hx, (h3.2.2 x hx).1⟩⟩

/-! ## 3. 16-bit SWAR Polynomial Representation & Modular Congruence -/

/-- Decode `128` packed 32-bit SWAR words (`lo16 = c_{2i}`, `hi16 = c_{2i+1}`) into a
256-coefficient `Poly`. -/
def polyOfWords128 (ws : List (BitVec 32)) : Poly :=
  ((List.range 128).map fun i =>
    let w := ws.getD i 0#32
    [swarLo16 w.toNat, swarHi16 w.toNat]).flatten

/-- Pack a 256-coefficient `Poly` into `128` 32-bit SWAR words (`lo16 = c_{2i}`, `hi16 = c_{2i+1}`).
-/
def words128OfPoly (f : Poly) : List (BitVec 32) :=
  (List.range 128).map fun i =>
    BitVec.ofNat 32 (packSwar16 (f.getD (2 * i) 0 % 2 ^ 16) (f.getD (2 * i + 1) 0 % 2 ^ 16))

theorem words128OfPoly_length (f : Poly) : (words128OfPoly f).length = 128 := by
  simp [words128OfPoly]

theorem polyOfWords128_length (ws : List (BitVec 32)) : (polyOfWords128 ws).length = mlkemN := by
  have hgo : ∀ (xs : List Nat) (h : Nat → Nat × Nat),
      ((xs.map fun i => [(h i).1, (h i).2]).flatten).length = 2 * xs.length := by
    intro xs h
    induction xs with
    | nil => rfl
    | cons _ _ ih => simp [ih]; omega
  simpa [polyOfWords128, mlkemN] using hgo (List.range 128) (fun i =>
    let w := ws.getD i 0#32; (swarLo16 w.toNat, swarHi16 w.toNat))

theorem polyOfWords128_getD (ws : List (BitVec 32)) {k : Nat} (hk : k < mlkemN) :
    (polyOfWords128 ws).getD k 0 =
      let w := ws.getD (k / 2) 0#32
      if k % 2 = 0 then swarLo16 w.toNat else swarHi16 w.toNat := by
  have hgo : ∀ (n k : Nat) (h : Nat → Nat × Nat), k < 2 * n →
      (((List.range n).map fun i => [(h i).1, (h i).2]).flatten).getD k 0 =
        if k % 2 = 0 then (h (k / 2)).1 else (h (k / 2)).2 := by
    intro n
    induction n with
    | zero => intro _ _ hk; omega
    | succ m ih =>
      intro k h hk
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton]
      have hlen : (((List.range m).map fun i => [(h i).1, (h i).2]).flatten).length = 2 * m := by
        clear ih hk
        induction m with
        | zero => rfl
        | succ r ihr =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
            List.flatten_singleton, List.length_append, ihr]; simp; omega
      by_cases hlt : k < 2 * m
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD]
        exact ih k h hlt
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen]
        rcases (by omega : k = 2 * m ∨ k = 2 * m + 1) with rfl | rfl
        · simp
        · simp [show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]
  exact hgo 128 k (fun i =>
    (swarLo16 (ws.getD i 0#32).toNat, swarHi16 (ws.getD i 0#32).toNat)) hk

theorem polyOfWords128_getD_lt (ws : List (BitVec 32)) {k : Nat} (hk : k < mlkemN) :
    (polyOfWords128 ws).getD k 0 < 2 ^ 16 := by
  rw [polyOfWords128_getD ws hk]
  dsimp only
  have hlt := (ws.getD (k / 2) 0#32).isLt
  unfold swarLo16 swarHi16
  split <;> omega

theorem polyOfWords128_words128OfPoly (f : Poly) (hl : f.length = mlkemN)
    (hb : ∀ i < mlkemN, f.getD i 0 < 2 ^ 16) :
    polyOfWords128 (words128OfPoly f) = f := by
  apply List.ext_getElem (by rw [polyOfWords128_length, hl])
  intro k hk _
  rw [polyOfWords128_length] at hk
  have hL : (polyOfWords128 (words128OfPoly f))[k]'(by rw [polyOfWords128_length]; exact hk) =
      (polyOfWords128 (words128OfPoly f)).getD k 0 := by
    simp [List.getD_eq_getElem?_getD, polyOfWords128_length, hk]
  have hR : f[k]'(by omega) = f.getD k 0 := by
    simp [List.getD_eq_getElem?_getD, hl, hk]
  rw [hL, hR, polyOfWords128_getD _ hk]
  have hk2 : k / 2 < 128 := by dsimp only [mlkemN] at hk; omega
  have h0lt : f.getD (2 * (k / 2)) 0 < 2 ^ 16 := hb (2 * (k / 2)) (by dsimp only [mlkemN]; omega)
  have h1lt : f.getD (2 * (k / 2) + 1) 0 < 2 ^ 16 :=
    hb (2 * (k / 2) + 1) (by dsimp only [mlkemN]; omega)
  have hw : (words128OfPoly f).getD (k / 2) 0#32 =
      BitVec.ofNat 32 (packSwar16 (f.getD (2 * (k / 2)) 0) (f.getD (2 * (k / 2) + 1) 0)) := by
    have h0m : f.getD (2 * (k / 2)) 0 % 2 ^ 16 = f.getD (2 * (k / 2)) 0 := Nat.mod_eq_of_lt h0lt
    have h1m : f.getD (2 * (k / 2) + 1) 0 % 2 ^ 16 = f.getD (2 * (k / 2) + 1) 0 :=
      Nat.mod_eq_of_lt h1lt
    rw [List.getD_eq_getElem?_getD, words128OfPoly, List.getElem?_map, List.getElem?_range hk2]
    dsimp only [Option.map_some, Option.getD_some]
    rw [h0m, h1m]
  have hfit : packSwar16 (f.getD (2 * (k / 2)) 0) (f.getD (2 * (k / 2) + 1) 0) < 2 ^ 32 := by
    unfold packSwar16; omega
  dsimp only
  rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]
  have hunp := swar16_unpack_pack (f.getD (2 * (k / 2)) 0) (f.getD (2 * (k / 2) + 1) 0) h0lt
  rw [hunp.1, hunp.2]
  by_cases he : k % 2 = 0
  · simp [he, show 2 * (k / 2) = k by omega]
  · simp [he, show 2 * (k / 2) + 1 = k by omega]

/-- Coefficient-wise congruence modulo `q = 3329` for 256-coefficient polynomials. -/
def PolyModEq (f g : Poly) : Prop :=
  ∀ i < mlkemN, f.getD i 0 % mlkemQ = g.getD i 0 % mlkemQ

theorem polyModEq_refl (f : Poly) : PolyModEq f f := fun _ _ => rfl

theorem polyModEq_trans {f g h : Poly} (h1 : PolyModEq f g) (h2 : PolyModEq g h) :
    PolyModEq f h :=
  fun i hi => (h1 i hi).trans (h2 i hi)

theorem poly_eq_of_polyModEq_canon {f g : Poly} (hf : f.length = mlkemN) (hg : g.length = mlkemN)
    (hcf : ∀ i < mlkemN, f.getD i 0 < mlkemQ) (hcg : ∀ i < mlkemN, g.getD i 0 < mlkemQ)
    (hmod : PolyModEq f g) : f = g := by
  apply List.ext_getElem (hf.trans hg.symm)
  intro i hi _
  rw [hf] at hi
  have h1 : f[i]'(by omega) = f.getD i 0 := by
    simp [List.getD_eq_getElem?_getD, hf, hi]
  have h2 : g[i]'(by omega) = g.getD i 0 := by
    simp [List.getD_eq_getElem?_getD, hg, hi]
  rw [h1, h2, ← Nat.mod_eq_of_lt (hcf i hi), ← Nat.mod_eq_of_lt (hcg i hi)]
  exact hmod i hi

/-- Scaling a polynomial modulo `q = 3329` by a constant factor `c`. -/
def polyScaleMod (c : Nat) (f : Poly) : Poly :=
  f.map fun x => (x * c) % mlkemQ

/-- Composing Core 2's BMAC (`* 1400 mod q`) with Core 2's INTT (`invNtt * 1976 mod q`)
cancels the Plantard radix factor identically (`1400 * 1976 ≡ 1 mod 3329`). -/
theorem polyScaleMod_1976_invNtt_scale_1400 (f : Poly) :
    polyScaleMod 1976 (invNtt (polyScaleMod mlkemNegInvPow32 f)) = invNtt f := by
  have hinv : (mlkemNegInvPow32 * 1976) % mlkemQ = 1 := by decide
  have hgsScale : ∀ (ls : List (Nat × Nat)) (g : Poly), g.length = mlkemN →
      (∀ p ∈ ls, 0 < p.2 ∧ p.1 * (2 * p.2) = mlkemN) →
      ls.foldl (fun acc p => gsLayerGen mlkemQ (invNttRootQ mlkemQ mlkemZeta) acc p.1 p.2)
        (g.map fun y => (y * mlkemNegInvPow32) % mlkemQ) =
      (ls.foldl (fun acc p => gsLayerGen mlkemQ (invNttRootQ mlkemQ mlkemZeta) acc p.1 p.2) g).map
        fun y => (y * mlkemNegInvPow32) % mlkemQ := by
    intro ls
    induction ls with
    | nil => exact fun _ _ _ => rfl
    | cons p rest ih =>
      intro g hgl hls
      have hp := hls p (.head _)
      rw [List.foldl_cons, List.foldl_cons,
        gsLayerGen_scale mlkemQ mlkemNegInvPow32 _ g p.1 p.2 (by decide) hgl hp.1 hp.2,
        ih _ (gsLayerGen_length _ _ _ _ _) (fun q hq => hls q (.tail _ hq))]
  have hmodS : ∀ g : Poly,
      (polyScaleMod mlkemNegInvPow32 g).map (· % mlkemQ) =
        (g.map (· % mlkemQ)).map fun y => (y * mlkemNegInvPow32) % mlkemQ := fun g => by
    unfold polyScaleMod
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun x _ => by
      dsimp only [Function.comp_apply]
      rw [Nat.mod_mod, Nat.mul_mod x mlkemNegInvPow32,
        Nat.mod_eq_of_lt (by decide : mlkemNegInvPow32 < mlkemQ)]
  have hpad : ∀ (g : Poly), invNtt g = invNtt ((List.range mlkemN).map fun i => g.getD i 0) := by
    intro g
    unfold invNtt
    have hL1 : invNttLayer (g.map (· % mlkemQ)) 64 2 =
        invNttLayer (((List.range mlkemN).map fun i => g.getD i 0).map (· % mlkemQ)) 64 2 := by
      unfold invNttLayer
      refine List.map_congr_left fun idx hidx => ?_
      rw [List.mem_range] at hidx
      have hget : ∀ k < mlkemN, (g.map (· % mlkemQ)).getD k 0 =
          (((List.range mlkemN).map fun i => g.getD i 0).map (· % mlkemQ)).getD k 0 := by
        intro k hk
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
          Option.map_some, Option.getD_some]
        cases g[k]? <;> simp
      dsimp only
      split
      · rw [hget idx hidx, hget (idx + 2) (by dsimp only [mlkemN] at hidx ⊢; omega)]
      · rw [hget (idx - 2) (by dsimp only [mlkemN] at hidx ⊢; omega), hget idx hidx]
    dsimp only
    simp only [List.foldl_cons, List.foldl_nil, hL1]
  have hpadS : invNtt (polyScaleMod mlkemNegInvPow32 f) =
      invNtt (polyScaleMod mlkemNegInvPow32 ((List.range mlkemN).map fun i => f.getD i 0)) := by
    rw [hpad (polyScaleMod mlkemNegInvPow32 f),
        hpad (polyScaleMod mlkemNegInvPow32 ((List.range mlkemN).map fun i => f.getD i 0))]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    simp only [polyScaleMod, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    cases f[i]? <;> simp
  rw [hpadS, hpad f]
  let g := (List.range mlkemN).map fun i => f.getD i 0
  have hgl : (g.map (· % mlkemQ)).length = mlkemN := by simp [g]
  rw [← invNtt7Q_mlkem_eq]
  unfold invNtt7Q invNttLayerQ
  dsimp only
  rw [hmodS g]
  unfold polyScaleMod
  change ((_ : List Nat).map fun c => (c * mlkemInv128) % mlkemQ).map
      (fun x => (x * 1976) % mlkemQ) = _
  rw [hgsScale _ (g.map (· % mlkemQ)) hgl (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  dsimp only [Function.comp_apply]
  have hstep : (x * mlkemNegInvPow32 % mlkemQ * mlkemInv128 % mlkemQ * 1976) % mlkemQ =
      (x * mlkemNegInvPow32 * mlkemInv128 * 1976) % mlkemQ := by
    have h1 : (x * mlkemNegInvPow32 % mlkemQ * mlkemInv128) % mlkemQ =
        (x * mlkemNegInvPow32 * mlkemInv128) % mlkemQ := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [h1, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [hstep, show x * mlkemNegInvPow32 * mlkemInv128 * 1976 =
      x * mlkemInv128 * (mlkemNegInvPow32 * 1976) by ac_rfl,
    Nat.mul_mod (x * mlkemInv128), hinv, Nat.mul_one, Nat.mod_mod]

/-! ## 4. Butterfly Congruence & Poly-Level Modular Equivalence (`NTT`/`INTT`/`BMAC`) -/

theorem nttLayer_congr_mod {f g : Poly} (step off : Nat) (h : PolyModEq f g)
    (hoff : 0 < off) (hsz : step * (2 * off) = mlkemN) :
    nttLayer f step off = nttLayer g step off := by
  unfold nttLayer
  refine List.map_congr_left fun idx hidx => ?_
  rw [List.mem_range] at hidx
  dsimp only
  have h2o : 0 < 2 * off := by omega
  have hlt1 : idx / (2 * off) < step := by
    apply Nat.div_lt_of_lt_mul; rw [Nat.mul_comm, hsz]; exact hidx
  have hblk : idx / (2 * off) * (2 * off) + idx % (2 * off) = idx := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod idx (2 * off)
  split
  · rename_i hpos
    have hidx2 : idx + off < mlkemN := by
      have hle : (idx / (2 * off) + 1) * (2 * off) ≤ step * (2 * off) :=
        Nat.mul_le_mul_right _ hlt1
      rw [hsz, Nat.add_mul, Nat.one_mul] at hle; omega
    rw [Nat.add_mod, h idx hidx, Nat.mul_mod, h (idx + off) hidx2, ← Nat.mul_mod, ← Nat.add_mod]
  · rename_i hpos
    have hidx2 : idx - off < mlkemN := by dsimp only [mlkemN] at hidx ⊢; omega
    have hsub : ∀ a1 a2 r : Nat, a1 % mlkemQ = a2 % mlkemQ → r < mlkemQ →
        (a1 + mlkemQ - r) % mlkemQ = (a2 + mlkemQ - r) % mlkemQ := fun a1 a2 r ha hr => by
      have hm1 := Nat.div_add_mod a1 mlkemQ
      have hm2 := Nat.div_add_mod a2 mlkemQ
      have h1 : a1 + mlkemQ - r = (a1 % mlkemQ + mlkemQ - r) + mlkemQ * (a1 / mlkemQ) := by omega
      have h2 : a2 + mlkemQ - r = (a2 % mlkemQ + mlkemQ - r) + mlkemQ * (a2 / mlkemQ) := by omega
      rw [h1, h2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, ha]
    have hm : (nttRoot (step + idx / (2 * off)) * f.getD idx 0) % mlkemQ =
        (nttRoot (step + idx / (2 * off)) * g.getD idx 0) % mlkemQ := by
      rw [Nat.mul_mod, h idx hidx, ← Nat.mul_mod]
    rw [hm]
    exact hsub _ _ _ (h (idx - off) hidx2) (Nat.mod_lt _ (by decide))

theorem invNttLayer_congr_mod {f g : Poly} (step off : Nat) (h : PolyModEq f g)
    (hoff : 0 < off) (hsz : step * (2 * off) = mlkemN) :
    invNttLayer f step off = invNttLayer g step off := by
  unfold invNttLayer
  refine List.map_congr_left fun idx hidx => ?_
  rw [List.mem_range] at hidx
  dsimp only
  have hlt1 : idx / (2 * off) < step := by
    apply Nat.div_lt_of_lt_mul; rw [Nat.mul_comm, hsz]; exact hidx
  have hblk : idx / (2 * off) * (2 * off) + idx % (2 * off) = idx := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod idx (2 * off)
  split
  · rename_i hpos
    have hidx2 : idx + off < mlkemN := by
      have hle : (idx / (2 * off) + 1) * (2 * off) ≤ step * (2 * off) :=
        Nat.mul_le_mul_right _ hlt1
      rw [hsz, Nat.add_mul, Nat.one_mul] at hle; omega
    rw [Nat.add_mod, h idx hidx, h (idx + off) hidx2, ← Nat.add_mod]
  · rename_i hpos
    have hidx2 : idx - off < mlkemN := by dsimp only [mlkemN] at hidx ⊢; omega
    have hsub : ∀ a1 a2 r : Nat, a1 % mlkemQ = a2 % mlkemQ → r < mlkemQ →
        (a1 + mlkemQ - r) % mlkemQ = (a2 + mlkemQ - r) % mlkemQ := fun a1 a2 r ha hr => by
      have hm1 := Nat.div_add_mod a1 mlkemQ
      have hm2 := Nat.div_add_mod a2 mlkemQ
      have h1 : a1 + mlkemQ - r = (a1 % mlkemQ + mlkemQ - r) + mlkemQ * (a1 / mlkemQ) := by omega
      have h2 : a2 + mlkemQ - r = (a2 % mlkemQ + mlkemQ - r) + mlkemQ * (a2 / mlkemQ) := by omega
      rw [h1, h2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, ha]
    rw [h idx hidx, hsub _ _ _ (h (idx - off) hidx2) (Nat.mod_lt _ (by decide))]

theorem ntt_congr_mod {f g : Poly} (h : PolyModEq f g) : ntt f = ntt g := by
  unfold ntt
  dsimp only
  simp only [List.foldl_cons, List.foldl_nil]
  have hmap : PolyModEq (f.map (· % mlkemQ)) (g.map (· % mlkemQ)) := by
    intro i hi
    have hget : ∀ p : Poly, (p.map (· % mlkemQ)).getD i 0 % mlkemQ = p.getD i 0 % mlkemQ := by
      intro p
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases p[i]? <;> simp
    rw [hget f, hget g, h i hi]
  rw [nttLayer_congr_mod 1 128 hmap (by decide) (by decide)]

theorem invNtt_congr_mod {f g : Poly} (h : PolyModEq f g) : invNtt f = invNtt g := by
  unfold invNtt
  dsimp only
  simp only [List.foldl_cons, List.foldl_nil]
  have hmap : PolyModEq (f.map (· % mlkemQ)) (g.map (· % mlkemQ)) := by
    intro i hi
    have hget : ∀ p : Poly, (p.map (· % mlkemQ)).getD i 0 % mlkemQ = p.getD i 0 % mlkemQ := by
      intro p
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases p[i]? <;> simp
    rw [hget f, hget g, h i hi]
  rw [invNttLayer_congr_mod 64 2 hmap (by decide) (by decide)]

theorem multiplyNTTs_congr_mod {f1 f2 g1 g2 : Poly}
    (hf : PolyModEq f1 f2) (hg : PolyModEq g1 g2) :
    multiplyNTTs f1 g1 = multiplyNTTs f2 g2 := by
  unfold multiplyNTTs
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  have h0 : 2 * i < mlkemN := by dsimp only [mlkemN]; omega
  have h1 : 2 * i + 1 < mlkemN := by dsimp only [mlkemN]; omega
  have ha0 := hf (2 * i) h0; have ha1 := hf (2 * i + 1) h1
  have hb0 := hg (2 * i) h0; have hb1 := hg (2 * i + 1) h1
  unfold baseCaseMultiply
  dsimp only
  congr 1
  · have hmul : (f1.getD (2 * i + 1) 0 * g1.getD (2 * i + 1) 0 * modRoot i) % mlkemQ =
        (f2.getD (2 * i + 1) 0 * g2.getD (2 * i + 1) 0 * modRoot i) % mlkemQ := by
      have hp : (f1.getD (2 * i + 1) 0 * g1.getD (2 * i + 1) 0) % mlkemQ =
          (f2.getD (2 * i + 1) 0 * g2.getD (2 * i + 1) 0) % mlkemQ := by
        rw [Nat.mul_mod, ha1, hb1, ← Nat.mul_mod]
      rw [Nat.mul_mod, hp, ← Nat.mul_mod]
    rw [Nat.add_mod, Nat.mul_mod (f1.getD _ _), ha0, hb0, ← Nat.mul_mod, hmul, ← Nat.add_mod]
  · congr 1
    rw [Nat.add_mod, Nat.mul_mod (f1.getD _ _), ha0, hb1, ← Nat.mul_mod,
      Nat.mul_mod (f1.getD _ _), ha1, hb0, ← Nat.mul_mod, ← Nat.add_mod]

/-- Core 2 GS butterfly congruence: `plantardU q (b + mult*q - a) (makePlantardZu (-invR))`
equals `(invR * ((a + q - b % q) % q)) % q` whenever `a ≤ b + mult * q` and
`b + mult * q - a ≤ 1290167`. -/
theorem gs_butterfly_plantard_eq (a b mult r invR : Nat)
    (hneg : (r + invR) % mlkemQ = 0) (hle : a ≤ b + mult * mlkemQ)
    (hfit : b + mult * mlkemQ - a ≤ 1290167) :
    plantardU mlkemQ (b + mult * mlkemQ - a) (makePlantardZu mlkemQ mlkemQInv32 r) =
      (invR * ((a + mlkemQ - b % mlkemQ) % mlkemQ)) % mlkemQ := by
  rw [(mlkem_plantardU_exact _ r hfit).1]
  have hqpos : 0 < mlkemQ := by decide
  apply nat_eq_of_int_emod_eq mlkemQ _ _ (Nat.mod_lt _ hqpos) (Nat.mod_lt _ hqpos)
  rw [Int.natCast_emod, Int.emod_emod, Int.natCast_emod, Int.emod_emod,
    Int.natCast_mul, Int.natCast_mul, Int.mul_emod, Int.mul_emod (invR : Int)]
  rw [nat_sub_mod_int_eq mlkemQ a b hqpos]
  have h1 : (((b + mult * mlkemQ - a : Nat) : Int)) % (mlkemQ : Int) =
      ((b : Int) - (a : Int)) % (mlkemQ : Int) := by
    rw [Int.ofNat_sub hle, Int.natCast_add, Int.natCast_mul,
      show (b : Int) + (mult : Int) * (mlkemQ : Int) - (a : Int) =
        ((b : Int) - (a : Int)) + (mlkemQ : Int) * (mult : Int) by grind,
      Int.add_mul_emod_self_left]
  have hr : (r : Int) % (mlkemQ : Int) = (-(invR : Int)) % (mlkemQ : Int) := by
    have hz : ((r : Int) + (invR : Int)) % (mlkemQ : Int) = 0 := by exact_mod_cast hneg
    have hdm := Int.mul_ediv_add_emod ((r : Int) + (invR : Int)) (mlkemQ : Int)
    rw [hz, Int.add_zero] at hdm
    rw [show (r : Int) = -(invR : Int) + (mlkemQ : Int) * (((r : Int) +
      (invR : Int)) / (mlkemQ : Int))
      by omega, Int.add_mul_emod_self_left]
  rw [h1, hr, ← Int.mul_emod, ← Int.mul_emod]
  congr 1
  grind

/-- Core 2 CT butterfly subtraction congruence: if `t = (r * b) % q` and `t ≤ a`, then
`(a - t) % q = (a + q - (r * b) % q) % q`. -/
theorem ct_butterfly_sub_mod_eq (a b r : Nat) (hle : (r * b) % mlkemQ ≤ a) :
    (a - (r * b) % mlkemQ) % mlkemQ = (a + mlkemQ - (r * b) % mlkemQ) % mlkemQ := by
  have h1 : a + mlkemQ - (r * b) % mlkemQ = (a - (r * b) % mlkemQ) + mlkemQ := by omega
  rw [h1, Nat.add_mod_right]

/-- Core 2 BMAC single-pair congruence mod `q`:
`(a0*b0 + plantardU(b1, gamma)*a1) % q = baseCaseMultiply.1` and
`(a0*b1 + a1*b0) % q = baseCaseMultiply.2`. -/
theorem bmac_pair_mod_eq (a0 a1 b0 b1 gamma : Nat) (hb1 : b1 ≤ 1290167) :
    (a0 * b0 + plantardU mlkemQ b1 (makePlantardZu mlkemQ mlkemQInv32 gamma) * a1) % mlkemQ =
      (baseCaseMultiply a0 a1 b0 b1 gamma).1 ∧
    (a0 * b1 + a1 * b0) % mlkemQ = (baseCaseMultiply a0 a1 b0 b1 gamma).2 := by
  refine ⟨?_, rfl⟩
  rw [(mlkem_plantardU_exact b1 gamma hb1).1]
  unfold baseCaseMultiply
  dsimp only
  rw [Nat.add_mod, Nat.mul_mod (b1 * gamma % mlkemQ), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  congr 2
  ac_rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
