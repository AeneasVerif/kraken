module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.Legal
public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.FastInterp.IrPrepass

import LeanQbe.T.WfLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.LegalLemmas
import LeanQbe.T.LegalWfOpsLemmas
import LeanQbe.T.LegalMemLemmas
import LeanQbe.T.MainLinkReuseLegalCalls
import LeanQbe.T.FastInterp.IrPrepassLemmas

/-!
# Idiomatic `.pair`-Vector SIMD Demo (`VecPairDemo`)

Demonstrates an end-to-end verified workflow where idiomatic 128-bit `.pair`-vector IR
(`v4i32 := pair (pair i32 i32) (pair i32 i32)`, `v2i32 := pair i32 i32`):

1. Compiles directly through the native x86-64 Kraken vector pipeline (`x64Vec` / `IselVec`)
   to real `xmm` SIMD instructions (`movups`, `vpaddd`, `vpsrld`, `pshufd`, `pblendw`,
   `vpternlogd`, `vprord`, `vmovq`) rather than scalarized GPR loops.
2. Exposes the concrete `FastInterp` `.pair` gap (raw `.pair` IR is rejected by
   `FastInterp.compile`) and bridges the **exact same** `.pair` IR cleanly into
   `FastInterp` via LeanQbe's verified scalarization pass `Fn.legal LegalTarget.scalar64`
   composed with `fiPrepassNoInl` + `FastInterp.fuse` (`Verified6`).
3. Carries `≤ std3` proofs (`Spec6At`, `ModuleOk`, `Verified6`, plus address-polymorphic
   `Func.wp` contracts for native `x64Target.FnSpec`) equating both executions bit-for-bit to
   pure Lean reference models.

Two self-contained `Verified6`-ABI kernels (`[p1, l1, p2, l2, po, n] → [rc]`) are included:

* `vecMixStreamFn` (`"vecMixStream"`): Multi-block 128-bit CBC-chained stream mixer using
  SSE2/SSE4.1/AVX2 instructions (`movups`, `vpaddd`, `pshufd $0x39`, `vpsrld $7`,
  `pblendw $0xAA`) carrying a live `v4i32` `.pair` accumulator across the loop — directly
  executable both in Kraken formal semantics AND natively on AVX2 x86-64 hardware.
* `vecArxBridgeFn` (`"vecArxBridge"`): Single-block 128-bit ARX + `mkpair`/`unpair` bridge
  exercising `vpternlogd` (`xor`), `vprord` (`rotl`), `vpaddd`, `pshufd`, `movups`, and `vmovq`
  across `i32 × i32 ↔ v2i32 ↔ v4i32`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.VecPairDemo

@[expose] public section

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil

/-! ## 1. Pure Lean 128-Bit `v4i32` Models & Little-Endian Byte Conversions -/

/-- 128-bit vector value represented as LeanQbe's nested `.pair` (`((w0, w1), (w2, w3))`). -/
abbrev Row := Val v4i32

/-- Construct a `v4i32` `Row` from four 32-bit lanes `(w0, w1, w2, w3)`. -/
def mkRow (w0 w1 w2 w3 : BitVec 32) : Row :=
  ((w0, w1), (w2, w3))

/-- Lane-wise 32-bit addition on `v4i32`. -/
def rowAdd (a b : Row) : Row :=
  mkRow (a.1.1 + b.1.1) (a.1.2 + b.1.2) (a.2.1 + b.2.1) (a.2.2 + b.2.2)

/-- Lane-wise 32-bit XOR on `v4i32`. -/
def rowXor (a b : Row) : Row :=
  mkRow (a.1.1 ^^^ b.1.1) (a.1.2 ^^^ b.1.2) (a.2.1 ^^^ b.2.1) (a.2.2 ^^^ b.2.2)

/-- Lane-wise 32-bit rotate-left on `v4i32`. -/
def rowRotl (a : Row) (k : Nat) : Row :=
  mkRow (a.1.1.rotateLeft k) (a.1.2.rotateLeft k) (a.2.1.rotateLeft k) (a.2.2.rotateLeft k)

/-- Lane-wise 32-bit logical shift-right on `v4i32`. -/
def rowLshr (a : Row) (k : Nat) : Row :=
  mkRow (a.1.1 >>> k) (a.1.2 >>> k) (a.2.1 >>> k) (a.2.2 >>> k)

/-- Cross-lane dword rotation (`pshufd $0x39`): `(w0, w1, w2, w3) ↦ (w1, w2, w3, w0)`. -/
def rowShufd39 (a : Row) : Row :=
  mkRow a.1.2 a.2.1 a.2.2 a.1.1

/-- Per-lane 16-bit halfword blend (`0xAA`): low 16 bits from `a`, high 16 bits from `b`. -/
def blendHalf32 (a b : BitVec 32) : BitVec 32 :=
  (a &&& 0x0000FFFF#32) ||| (b &&& 0xFFFF0000#32)

/-- 128-bit `pblendw $0xAA` model over `v4i32`. -/
def rowBlendwAA (a b : Row) : Row :=
  mkRow (blendHalf32 a.1.1 b.1.1) (blendHalf32 a.1.2 b.1.2)
    (blendHalf32 a.2.1 b.2.1) (blendHalf32 a.2.2 b.2.2)

/-- Pure single-block step of `vecMixStream`: returns `(outBlock, nextAcc)`. -/
def vecMixStep (blk acc : Row) : Row × Row :=
  let x1 := rowAdd blk acc
  let rot := rowShufd39 x1
  let shr := rowLshr x1 7
  let mix := rowAdd rot shr
  let outv := rowBlendwAA mix x1
  (outv, rowAdd acc outv)

/-- Process a sequence of 128-bit blocks starting from CBC seed `acc`. -/
def vecMixRows (acc : Row) : List Row → List Row
  | [] => []
  | blk :: rest =>
      let p := vecMixStep blk acc
      p.1 :: vecMixRows p.2 rest

/-- Final chained accumulator after processing `xs`. -/
def vecMixAcc (acc : Row) : List Row → Row
  | [] => acc
  | blk :: rest => vecMixAcc (vecMixStep blk acc).2 rest

/-- Pure single-block specification of `vecArxBridge`. -/
def vecArxBridgeRow (v0 v1 : Row) : Row :=
  let a0 := rowAdd v0 v1
  let x0 := rowXor v1 a0
  let r0 := rowRotl x0 12
  let s0 := rowShufd39 r0
  let f0 := rowAdd a0 s0
  -- `(lo, hi) = unpair f0`, `(w0, w1) = unpair lo`, `lo2 = mkpair w1 w0`, `res = mkpair hi lo2`
  (f0.2, (f0.1.2, f0.1.1))

/-- Fold 4 little-endian bytes into a 32-bit lane. -/
def u32OfLE (b0 b1 b2 b3 : UInt8) : BitVec 32 :=
  BitVec.ofNat 32 (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))

/-- Unfold a 32-bit lane into 4 little-endian bytes. -/
def leOfU32 (w : BitVec 32) : List UInt8 :=
  [ UInt8.ofNat (w.toNat % 256)
  , UInt8.ofNat ((w.toNat / 256) % 256)
  , UInt8.ofNat ((w.toNat / 65536) % 256)
  , UInt8.ofNat ((w.toNat / 16777216) % 256) ]

/-- Decode a 16-byte prefix into a `v4i32` `Row` (little-endian). -/
def rowOf16Bytes : List UInt8 → Row
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
    b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: _ =>
    mkRow (u32OfLE b0 b1 b2 b3) (u32OfLE b4 b5 b6 b7)
      (u32OfLE b8 b9 b10 b11) (u32OfLE b12 b13 b14 b15)
  | _ => mkRow 0#32 0#32 0#32 0#32

/-- Decode a byte stream into 16-byte `v4i32` blocks (truncated cleanly at `< 16` remainder). -/
def rowsOfBytes : List UInt8 → List Row
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
    b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: rest =>
    rowOf16Bytes [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] ::
      rowsOfBytes rest
  | _ => []

/-- Serialize a list of `v4i32` rows to little-endian bytes. -/
def bytesOfRows (rs : List Row) : List UInt8 :=
  rs.flatMap fun r =>
    leOfU32 r.1.1 ++ leOfU32 r.1.2 ++ leOfU32 r.2.1 ++ leOfU32 r.2.2

/-- Byte-level pure Lean specification of `vecMixStream`. -/
def vecMixBytes (inp keyBytes : List UInt8) : List UInt8 :=
  bytesOfRows (vecMixRows (rowOf16Bytes keyBytes) (rowsOfBytes inp))

/-- Byte-level pure Lean specification of 16-byte `vecArxBridge`. -/
def vecArxBridgeBytes (b1 b2 : List UInt8) : List UInt8 :=
  bytesOfRows [vecArxBridgeRow (rowOf16Bytes b1) (rowOf16Bytes b2)]

/-! ## 2. Vector Semantics & Byte-Serialization Lemmas -/

private theorem bv16_of_bitvec_getLsbD {w : Nat} (x : BitVec w) (k j : Nat)
    (hj : j < 16) (hk : 16 * k + j < w) :
    (bvLane 16 k x).getLsbD j = x.getLsbD (16 * k + j) := by
  simp [bvLane, hj, hk]

private theorem ofBits_bvOfLanes16_v4i32 (f : Nat → BitVec 16) :
    ofBits v4i32 (bvOfLanes v4i32.size 16 f) =
      mkRow (f 1 ++ f 0) (f 3 ++ f 2) (f 5 ++ f 4) (f 7 ++ f 6) := by
  dsimp only [ofBits, v4i32, Ty.vec, mkRow]
  have h0lt : 0 < 16 := by decide
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Ty.size, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rw [getLsbD_bvOfLanes]
    · by_cases h16 : i < 16
      · have hd : i / 16 = 0 := by omega
        have hm : i % 16 = i := by omega
        simp [hi, h16, hd, hm, show i < 64 by omega]
      · have hd : i / 16 = 1 := by omega
        have hm : i % 16 = i - 16 := by omega
        simp [hi, h16, hd, hm, show i < 64 by omega]
    · exact h0lt
    · omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Ty.size, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rw [getLsbD_bvOfLanes]
    · by_cases h16 : i < 16
      · have hd : (32 + i) / 16 = 2 := by omega
        have hm : (32 + i) % 16 = i := by omega
        simp [hi, h16, hd, hm, show 32 + i < 64 by omega]
      · have hd : (32 + i) / 16 = 3 := by omega
        have hm : (32 + i) % 16 = i - 16 := by omega
        simp [hi, h16, hd, hm, show 32 + i < 64 by omega]
    · exact h0lt
    · omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Ty.size, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rw [getLsbD_bvOfLanes]
    · by_cases h16 : i < 16
      · have hd : (64 + i) / 16 = 4 := by omega
        have hm : (64 + i) % 16 = i := by omega
        simp [hi, h16, hd, hm, show i < 64 by omega]
      · have hd : (64 + i) / 16 = 5 := by omega
        have hm : (64 + i) % 16 = i - 16 := by omega
        simp [hi, h16, hd, hm, show i < 64 by omega]
    · exact h0lt
    · omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Ty.size, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rw [getLsbD_bvOfLanes]
    · by_cases h16 : i < 16
      · have hd : (64 + (32 + i)) / 16 = 6 := by omega
        have hm : (64 + (32 + i)) % 16 = i := by omega
        simp [hi, h16, hd, hm, show 32 + i < 64 by omega]
      · have hd : (64 + (32 + i)) / 16 = 7 := by omega
        have hm : (64 + (32 + i)) % 16 = i - 16 := by omega
        simp [hi, h16, hd, hm, show 32 + i < 64 by omega]
    · exact h0lt
    · omega

private theorem mask16_lo_bit {i : Nat} (hi : i < 32) :
    (0x0000FFFF#32 : BitVec 32).getLsbD i = decide (i < 16) := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
      i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
      i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem mask16_hi_bit {i : Nat} (hi : i < 32) :
    (0xFFFF0000#32 : BitVec 32).getLsbD i = decide (16 ≤ i) := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
      i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
      i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem bv32_blend16 (lo hi : BitVec 16) (a b : BitVec 32)
    (hlo : ∀ j < 16, lo.getLsbD j = a.getLsbD j)
    (hhi : ∀ j < 16, hi.getLsbD j = b.getLsbD (16 + j)) :
    hi ++ lo = blendHalf32 a b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi32
  have hi32' : i < 32 := by omega
  simp only [blendHalf32, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_and,
    mask16_lo_bit hi32', mask16_hi_bit hi32']
  by_cases h16 : i < 16
  · have hn : ¬16 ≤ i := by omega
    have hlow := hlo i h16
    simp only [BitVec.getLsbD] at hlow
    simp [h16, hn, BitVec.getLsbD, hlow]
  · have hl : 16 ≤ i := by omega
    have hhiw := hhi (i - 16) (by omega)
    simp only [BitVec.getLsbD] at hhiw
    simp [h16, hl, BitVec.getLsbD, hhiw, show 16 + (i - 16) = i by omega]

private theorem ofBits_v4i32_blendWords_AA (a b : Row) :
    ofBits v4i32 (blendWords (toBits v4i32 a) (toBits v4i32 b) (0xAA : BitVec 8)) =
      rowBlendwAA a b := by
  rcases a with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
  rcases b with ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
  dsimp only [blendWords]
  rw [ofBits_bvOfLanes16_v4i32]
  simp only [rowBlendwAA, mkRow]
  have hm0 : ((0xAA : BitVec 8).getLsbD (0 % 8)) = false := by decide
  have hm1 : ((0xAA : BitVec 8).getLsbD (1 % 8)) = true := by decide
  have hm2 : ((0xAA : BitVec 8).getLsbD (2 % 8)) = false := by decide
  have hm3 : ((0xAA : BitVec 8).getLsbD (3 % 8)) = true := by decide
  have hm4 : ((0xAA : BitVec 8).getLsbD (4 % 8)) = false := by decide
  have hm5 : ((0xAA : BitVec 8).getLsbD (5 % 8)) = true := by decide
  have hm6 : ((0xAA : BitVec 8).getLsbD (6 % 8)) = false := by decide
  have hm7 : ((0xAA : BitVec 8).getLsbD (7 % 8)) = true := by decide
  rw [hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  all_goals
    apply bv32_blend16
    all_goals
      intro j hj
      rw [bv16_of_bitvec_getLsbD _ _ j hj (by simp [Ty.size]; omega)]
      simp only [toBits, v4i32, Ty.vec, BitVec.getLsbD_cast, BitVec.getLsbD_append, Ty.size]
      split
      · split
        · first | exact False.elim (by omega) | (congr 1; omega) | rfl
        · first | exact False.elim (by omega) | (congr 1; omega) | rfl
      · split
        · first | exact False.elim (by omega) | (congr 1; omega) | rfl
        · first | exact False.elim (by omega) | (congr 1; omega) | rfl

/-! ### Byte-representation theorems -/

private theorem bv32_le_roundtrip (b0 b1 b2 b3 : UInt8) :
    leOfU32 (u32OfLE b0 b1 b2 b3) = [b0, b1, b2, b3] := by
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  have hlt : b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) < 2 ^ 32 := by
    omega
  have hu : (u32OfLE b0 b1 b2 b3).toNat =
      b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) := by
    dsimp only [u32OfLE]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  simp only [leOfU32, hu]
  refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_,
    List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩⟩⟩
  · exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
      show ((b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) % 256) % 256 =
        b0.toNat
      omega))
  · exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
      show (((b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) / 256) % 256) %
        256 = b1.toNat
      omega))
  · exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
      show (((b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) / 65536) % 256) %
        256 = b2.toNat
      omega))
  · exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
      show (((b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) / 16777216) %
        256) % 256 = b3.toNat
      omega))

private theorem toBytes_add (a b : Nat) (x : Int) :
    Int.toBytes (a + b) x = Int.toBytes a x ++ Int.toBytes b (x / (256 ^ a : Int)) := by
  induction a generalizing x with
  | zero => simp [Int.toBytes]
  | succ a ih =>
    rw [Nat.succ_add, Int.toBytes, Int.toBytes, List.cons_append, ih (x / 256)]
    congr 2
    rw [Int.pow_succ, Int.mul_comm, ← Int.ediv_ediv_of_nonneg (by decide)]

private theorem toBytes_16_eq_4s (x : Int) :
    Int.toBytes 16 x =
      Int.toBytes 4 x ++ Int.toBytes 4 (x / (2 ^ 32 : Int)) ++
        Int.toBytes 4 (x / (2 ^ 64 : Int)) ++ Int.toBytes 4 (x / (2 ^ 96 : Int)) := by
  have h1 := toBytes_add 4 12 x
  have h2 := toBytes_add 4 8 (x / (256 ^ 4 : Int))
  have h3 := toBytes_add 4 4 ((x / (256 ^ 4 : Int)) / (256 ^ 4 : Int))
  rw [show (4 + 12 : Nat) = 16 by decide] at h1
  rw [show (4 + 8 : Nat) = 12 by decide] at h2
  rw [show (4 + 4 : Nat) = 8 by decide] at h3
  rw [h1, h2, h3]
  have ep1 : (256 ^ 4 : Int) = 2 ^ 32 := by decide
  rw [ep1]
  simp only [List.append_assoc]
  have h64 : (x / (2 ^ 32 : Int)) / (2 ^ 32 : Int) = x / (2 ^ 64 : Int) := by
    rw [Int.ediv_ediv_of_nonneg (by decide)]
    congr 1
  have h96 : (x / (2 ^ 64 : Int)) / (2 ^ 32 : Int) = x / (2 ^ 96 : Int) := by
    rw [Int.ediv_ediv_of_nonneg (by decide)]
    congr 1
  rw [h64, h96]

private theorem uint8_take_nat (k : Nat) :
    ((k : Int).take 8).toNat.toUInt8 = UInt8.ofNat k := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have h1 : (k : Int).take 8 = ((k % 256 : Nat) : Int) := by
    simp only [Int.take]; omega
  change ((k : Int).take 8).toNat.toUInt8.toBitVec.toNat = (UInt8.ofNat k).toBitVec.toNat
  rw [h1]
  simp only [Int.toNat_natCast]
  have h2 : ((k % 256 : Nat).toUInt8).toBitVec = BitVec.ofNat 8 (k % 256) := rfl
  have h3 : (UInt8.ofNat k).toBitVec = BitVec.ofNat 8 k := rfl
  rw [h2, h3, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem toBytes_4_ofNat (n : Nat) :
    Int.toBytes 4 (n : Int) = leOfU32 (BitVec.ofNat 32 n) := by
  have hmod : (BitVec.ofNat 32 n).toNat = n % 2 ^ 32 := BitVec.toNat_ofNat n 32
  simp only [leOfU32, hmod, Int.toBytes]
  have hd0 : ((n : Int) / 256) = ((n / 256 : Nat) : Int) := rfl
  have hd1 : (((n / 256 : Nat) : Int) / 256) = ((n / 65536 : Nat) : Int) := by
    rw [show ((n / 256 : Nat) : Int) / 256 = ((n / 256 / 256 : Nat) : Int) from rfl,
      show n / 256 / 256 = n / 65536 by omega]
  have hd2 : (((n / 65536 : Nat) : Int) / 256) = ((n / 16777216 : Nat) : Int) := by
    rw [show ((n / 65536 : Nat) : Int) / 256 = ((n / 65536 / 256 : Nat) : Int) from rfl,
      show n / 65536 / 256 = n / 16777216 by omega]
  rw [hd0, hd1, hd2, uint8_take_nat, uint8_take_nat, uint8_take_nat, uint8_take_nat]
  refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_,
    List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩⟩⟩
  all_goals
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    have hu (m : Nat) : (UInt8.ofNat m).toBitVec = BitVec.ofNat 8 m := rfl
    simp only [hu, BitVec.toNat_ofNat]
    omega

private theorem toBytes_16_toInt_eq_toNat (bv : BitVec 128) :
    Int.toBytes 16 bv.toInt = Int.toBytes 16 (bv.toNat : Int) := by
  rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := (bv.toNat : Int))]
  congr 1
  simp only [Int.take]
  rw [BitVec.toInt_eq_msb_cond]
  have hlt : (bv.toNat : Int) < 2 ^ 128 := by exact_mod_cast bv.isLt
  have hnn : 0 ≤ (bv.toNat : Int) := Int.natCast_nonneg _
  cases bv.msb
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte, Int.natCast_pow, Int.cast_ofNat_Int]
    rw [Int.sub_emod_right, Int.emod_eq_of_lt hnn hlt]

private theorem bv_append_toNat_eq {w1 w2 : Nat} (hi : BitVec w1) (lo : BitVec w2) :
    (hi ++ lo).toNat = hi.toNat * 2 ^ w2 + lo.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt lo.isLt, Nat.shiftLeft_eq]

theorem bytesOf_v4i32_eq_bytesOfRows (rs : List Row) :
    bytesOf (t := v4i32) rs = bytesOfRows rs := by
  induction rs with
  | nil => simp [bytesOf, bytesOfRows]
  | cons r rs ih =>
    rcases r with ⟨⟨w0, w1⟩, ⟨w2, w3⟩⟩
    change Int.toBytes 16 ((toBits v4i32 ((w0, w1), (w2, w3))).setWidth (8 * v4i32.bytes)).toInt ++
        bytesOf (t := v4i32) rs =
      (leOfU32 w0 ++ leOfU32 w1 ++ leOfU32 w2 ++ leOfU32 w3) ++ bytesOfRows rs
    rw [ih]
    congr 1
    let bv128 : BitVec 128 := BitVec.cast (by simp [Ty.size]) (toBits v4i32 ((w0, w1), (w2, w3)))
    have hsw : (toBits v4i32 ((w0, w1), (w2, w3))).setWidth (8 * v4i32.bytes) = bv128 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_cast]
      have h128 : (toBits v4i32 ((w0, w1), (w2, w3))).toNat < 2 ^ (8 * v4i32.bytes) := by
        simpa [v4i32, Ty.bytes, Ty.vec, Ty.size] using (toBits v4i32 ((w0, w1), (w2, w3))).isLt
      exact Nat.mod_eq_of_lt h128
    rw [hsw, toBytes_16_toInt_eq_toNat, toBytes_16_eq_4s]
    have hnat : bv128.toNat =
        w0.toNat + 2 ^ 32 * (w1.toNat + 2 ^ 32 * (w2.toNat + 2 ^ 32 * w3.toNat)) := by
      dsimp only [bv128, toBits, v4i32, Ty.vec]
      simp only [BitVec.toNat_cast, bv_append_toNat_eq, Ty.size]
      omega
    rw [hnat]
    have d0 : BitVec.ofNat 32
        (w0.toNat + 2 ^ 32 * (w1.toNat + 2 ^ 32 * (w2.toNat + 2 ^ 32 * w3.toNat))) = w0 := by
      apply BitVec.eq_of_toNat_eq; have := w0.isLt; rw [BitVec.toNat_ofNat]; omega
    have d1 : ((w0.toNat + 2 ^ 32 * (w1.toNat + 2 ^ 32 * (w2.toNat + 2 ^ 32 * w3.toNat)) :
        Nat) : Int) / (2 ^ 32 : Int) =
        ((w1.toNat + 2 ^ 32 * (w2.toNat + 2 ^ 32 * w3.toNat) : Nat) : Int) := by
      have := w0.isLt; omega
    have d2 : ((w0.toNat + 2 ^ 32 * (w1.toNat + 2 ^ 32 * (w2.toNat + 2 ^ 32 * w3.toNat)) :
        Nat) : Int) / (2 ^ 64 : Int) =
        ((w2.toNat + 2 ^ 32 * w3.toNat : Nat) : Int) := by
      have := w0.isLt; have := w1.isLt; omega
    have d3 : ((w0.toNat + 2 ^ 32 * (w1.toNat + 2 ^ 32 * (w2.toNat + 2 ^ 32 * w3.toNat)) :
        Nat) : Int) / (2 ^ 96 : Int) =
        ((w3.toNat : Nat) : Int) := by
      have := w0.isLt; have := w1.isLt; have := w2.isLt; omega
    rw [d1, d2, d3, toBytes_4_ofNat, toBytes_4_ofNat, toBytes_4_ofNat, toBytes_4_ofNat, d0]
    congr 1
    · congr 1
      · congr 1
        · apply congrArg leOfU32
            (BitVec.eq_of_toNat_eq (by have := w1.isLt; rw [BitVec.toNat_ofNat]; omega))
      · apply congrArg leOfU32
          (BitVec.eq_of_toNat_eq (by have := w2.isLt; rw [BitVec.toNat_ofNat]; omega))
    · apply congrArg leOfU32
        (BitVec.eq_of_toNat_eq (by have := w3.isLt; rw [BitVec.toNat_ofNat]; omega))

theorem bytesOfRows_rowsOfBytes {bs : List UInt8} (h16 : bs.length % 16 = 0) :
    bytesOfRows (rowsOfBytes bs) = bs := by
  match bs with
  | [] => rfl
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
    b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: rest =>
    have hrest : rest.length % 16 = 0 := by simp at h16; omega
    dsimp only [rowsOfBytes, rowOf16Bytes, mkRow, bytesOfRows]
    rw [List.flatMap_cons]
    dsimp only
    rw [bv32_le_roundtrip, bv32_le_roundtrip, bv32_le_roundtrip, bv32_le_roundtrip]
    simp only [List.cons_append, List.nil_append]
    change b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
        b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 ::
        bytesOfRows (rowsOfBytes rest) =
      b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
        b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: rest
    rw [bytesOfRows_rowsOfBytes hrest]
  | _ :: [] | _ :: _ :: [] | _ :: _ :: _ :: [] | _ :: _ :: _ :: _ :: []
  | _ :: _ :: _ :: _ :: _ :: [] | _ :: _ :: _ :: _ :: _ :: _ :: []
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: []
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: []
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: []
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: []
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: []
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: []
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: []
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: []
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: [] =>
    simp at h16

theorem rowsOfBytes_length {bs : List UInt8} :
    (rowsOfBytes bs).length = bs.length / 16 := by
  match bs with
  | [] => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ ::
    _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
    dsimp only [rowsOfBytes]
    rw [List.length_cons, rowsOfBytes_length (bs := rest)]
    simp only [List.length_cons]
    omega
  | _ :: [] | _ :: _ :: [] | _ :: _ :: _ :: [] | _ :: _ :: _ :: _ :: []
  | _ :: _ :: _ :: _ :: _ :: [] | _ :: _ :: _ :: _ :: _ :: _ :: []
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: []
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: []
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: []
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: []
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: []
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: []
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: []
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: []
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: [] =>
    dsimp only [rowsOfBytes]; simp

/-! ## 3. Idiomatic `.pair`-Vector `tqbe` IR Programs -/

/-- `vecMixStream(p1, l1, p2, l2, po, n) -> rc`:
Multi-block 128-bit `v4i32` CBC stream mixer carrying a live `.pair` accumulator across the loop.
Returns `1` and writes `l1` transformed bytes to `po` when `16 ≤ l2`, `l1 % 16 = 0`, `l1 ≤ n`;
returns `0` unchanged otherwise. -/
def vecMixStreamFn : Fn where
  name := "vecMixStream"
  as := [i64, i64, i64, i64, i64, i64]
  rs := [i64]
  body := tqbe(%p1:l, %l1:l, %p2:l, %l2:l, %po:l, %n:l) -> l {
    %bad2:b = cultl %l2, 16
    jnz %bad2, { ret 0 }, {
      %rem16:l = and %l1, 15
      %bad1:b = cnel %rem16, 0
      jnz %bad1, { ret 0 }, {
        %bad3:b = cultl %n, %l1
        jnz %bad3, { ret 0 }, {
          %key:v4i32 = load %p2
          loop @lp(%rem:l = %l1, %src:l = %p1, %dst:l = %po, %acc:v4i32 = %key) {
            %hasMore:b = cnel %rem, 0
            jnz %hasMore, {
              %blk:v4i32 = load %src
              %x1:v4i32 = add %blk, %acc
              %rot:v4i32 = shufd %x1, 0x39
              %shr:v4i32 = lshr %x1, splat 7
              %mix:v4i32 = add %rot, %shr
              %outv:v4i32 = blendw %mix, %x1, 0xAA
              %acc1:v4i32 = add %acc, %outv
              store %outv, %dst
              %rem1:l = sub %rem, 16
              %src1:l = add %src, 16
              %dst1:l = add %dst, 16
              continue @lp(%rem1, %src1, %dst1, %acc1)
            }, {
              ret 1
            }
          }
        }
      }
    }
  }

/-- `vecArxBridge(p1, l1, p2, l2, po, n) -> rc`:
Single-block 128-bit `v4i32` ARX mixer (`add` + `xor` + `rotl` + `shufd`) combined with
explicit `.pair` `unpair`/`mkpair` structure bridges (`v4i32 ↔ v2i32 × v2i32`,
`v2i32 ↔ i32 × i32`). Returns `1` on `16 ≤ l1 ∧ 16 ≤ l2 ∧ 16 ≤ n`, else `0`. -/
def vecArxBridgeFn : Fn where
  name := "vecArxBridge"
  as := [i64, i64, i64, i64, i64, i64]
  rs := [i64]
  body := tqbe(%p1:l, %l1:l, %p2:l, %l2:l, %po:l, %n:l) -> l {
    %bad1:b = cultl %l1, 16
    jnz %bad1, { ret 0 }, {
      %bad2:b = cultl %l2, 16
      jnz %bad2, { ret 0 }, {
        %bad3:b = cultl %n, 16
        jnz %bad3, { ret 0 }, {
          %v0:v4i32 = load %p1
          %v1:v4i32 = load %p2
          %a0:v4i32 = add %v0, %v1
          %x0:v4i32 = xor %v1, %a0
          %r0:v4i32 = rotl %x0, splat 12
          %s0:v4i32 = shufd %r0, 0x39
          %f0:v4i32 = add %a0, %s0
          %lo:(w, w), %hi:(w, w) = unpair %f0
          %w0:w, %w1:w = unpair %lo
          %lo2:(w, w) = mkpair %w1, %w0
          %res:v4i32 = mkpair %hi, %lo2
          store %res, %po
          ret 1
        }
      }
    }
  }

/-- Source `.pair`-vector module containing both kernels. -/
def vecPairDemoMod : Module :=
  ⟨[vecMixStreamFn, vecArxBridgeFn], [], [], []⟩

/-- FastInterp-scalarized module obtained via the verified `LegalTarget.scalar64` pass
(`Fn.legal LegalTarget.scalar64`). -/
def vecPairDemoScalarMod : Module :=
  ⟨vecPairDemoMod.fns.map (Fn.legal LegalTarget.scalar64), [], [], []⟩

/-! ## 4. Address-Polymorphic `Func.wp` Verification (`≤ std3`) -/

private theorem v4i32_bytes : v4i32.bytes = 16 := rfl

private theorem vecMixRows_length (acc : Row) (xs : List Row) :
    (vecMixRows acc xs).length = xs.length := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp [vecMixRows, ih]

private theorem vecMixRows_append (acc : Row) (xs ys : List Row) :
    vecMixRows acc (xs ++ ys) =
      vecMixRows acc xs ++ vecMixRows (vecMixAcc acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, vecMixRows, vecMixAcc, List.cons.injEq, true_and]
    exact ih (vecMixStep x acc).2

private theorem vecMixAcc_append (acc : Row) (xs ys : List Row) :
    vecMixAcc acc (xs ++ ys) = vecMixAcc (vecMixAcc acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => exact ih (vecMixStep x acc).2

private theorem vecMixRows_take_succ (acc : Row) (xs : List Row) {i : Nat} (hi : i < xs.length) :
    vecMixRows acc (xs.take (i + 1)) =
      vecMixRows acc (xs.take i) ++ [(vecMixStep xs[i] (vecMixAcc acc (xs.take i))).1] ∧
    vecMixAcc acc (xs.take (i + 1)) =
      (vecMixStep xs[i] (vecMixAcc acc (xs.take i))).2 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    vecMixRows_append, vecMixAcc_append]
  constructor <;> rfl

private theorem list_set_append_head {α : Type} (xs : List α) (y : α) (ys : List α) (v : α) :
    (xs ++ y :: ys).set xs.length v = xs ++ v :: ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem rowsOfBytes_take16 {bs : List UInt8} (h16 : 16 ≤ bs.length) :
    rowsOfBytes (bs.take 16) = [rowOf16Bytes bs] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13,
      _ | ⟨b14, _ | ⟨b15, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at h16 ⊢
  rfl

private theorem array_v4i32_eq_bytes {a : BitVec 64} {rows : List Row}
    (hle : v4i32.bytes * rows.length ≤ 2 ^ 64) :
    array (t := v4i32) a rows = bytes a (bytesOfRows rows) := by
  have hle' : (bytesOf (t := v4i32) rows).length ≤ 2 ^ 64 := by
    rw [bytesOf_length]; exact hle
  funext m
  apply propext
  constructor
  · intro hm
    rw [array_eq_bytesOf a rows hle hm, bytesOf_v4i32_eq_bytesOfRows]
    rfl
  · intro hm
    have heq : (bytesOf (t := v4i32) rows).At a = (bytesOfRows rows).At a := by
      rw [bytesOf_v4i32_eq_bytesOfRows]
    have hm' : (bytesOfRows rows).At a = m := hm
    rw [← hm', ← heq]
    exact array_bytes a rows hle

private theorem array_v4i32_eq_bytes_rowsOfBytes {a : BitVec 64} {bs : List UInt8}
    (h16 : bs.length % 16 = 0) (hle : bs.length ≤ 2 ^ 64) :
    array (t := v4i32) a (rowsOfBytes bs) = bytes a bs := by
  have hle' : v4i32.bytes * (rowsOfBytes bs).length ≤ 2 ^ 64 := by
    rw [v4i32_bytes, rowsOfBytes_length]; omega
  rw [array_v4i32_eq_bytes hle', bytesOfRows_rowsOfBytes h16]

private theorem bytes_split_take16 {a : BitVec 64} {bs : List UInt8}
    (h16 : 16 ≤ bs.length) (hle : bs.length ≤ 2 ^ 64) :
    bytes a bs =
      (array (t := v4i32) a [rowOf16Bytes bs] ⋆ bytes (a + 16#64) (bs.drop 16)) := by
  have h1 := Mem.At_append_sep (bs.take 16) (bs.drop 16) a (by simp; omega)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left h16] at h1
  change bytes a bs = _
  dsimp only [bytes]
  rw [h1]
  have htake16 : (bs.take 16).length = 16 := by simp [h16]
  have ha := array_v4i32_eq_bytes_rowsOfBytes (a := a) (bs := bs.take 16)
    (by rw [htake16]) (by rw [htake16]; omega)
  rw [rowsOfBytes_take16 h16] at ha
  dsimp only [bytes] at ha
  rw [← ha]

private theorem region_split_prefix16 {a : BitVec 64} {k n : Nat}
    (h16 : k % 16 = 0) (hkn : k ≤ n) (hle : n ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a n ⋆ R) m) :
    ∃ oldRows : List Row, oldRows.length = k / 16 ∧
      (array (t := v4i32) a oldRows ⋆ region (a + BitVec.ofNat 64 k) (n - k) ⋆ R) m := by
  obtain ⟨m1, m2, hsep, hdisj, hm1, hm2⟩ := sep_iff.mp hm
  obtain ⟨out0, houtLen, hmOut⟩ := hm1
  have htake : (out0.take k).length = k := by simp; omega
  have hdrop : (out0.drop k).length = n - k := by simp; omega
  have hAt := Mem.At_append_sep (out0.take k) (out0.drop k) a (by simp; omega)
  rw [List.take_append_drop, htake] at hAt
  have hsp : (Eq ((out0.take k).At a) ⋆ Eq ((out0.drop k).At (a + BitVec.ofNat 64 k)))
      m1 := by
    rw [hmOut]
    exact (congrFun hAt (out0.At a)).mp rfl
  obtain ⟨ma, mb, hsep', hdisj', hma, hmb⟩ := sep_iff.mp hsp
  have harr : array (t := v4i32) a (rowsOfBytes (out0.take k)) ma := by
    have hpred := array_v4i32_eq_bytes_rowsOfBytes (a := a) (bs := out0.take k)
      (by rw [htake]; exact h16) (by rw [htake]; omega)
    change array (t := v4i32) a (rowsOfBytes (out0.take k)) ma
    rw [hpred]
    exact hma
  have hreg : region (a + BitVec.ofNat 64 k) (n - k) mb := ⟨out0.drop k, hdrop, hmb.symm⟩
  refine ⟨rowsOfBytes (out0.take k), by rw [rowsOfBytes_length, htake], ?_⟩
  exact sep_cast (sep_iff.mpr ⟨_, m2, hsep, hdisj,
    sep_iff.mpr ⟨ma, mb, hsep', hdisj', harr, hreg⟩, hm2⟩) (by ac_rfl)

/-- Contract for `vecMixStream`: valid lengths write transformed 128-bit blocks and return `1`;
invalid lengths return `0` with all buffers unchanged. -/
def vecMixContract :
    Tup Val [i64, i64, i64, i64, i64, i64] → Mem 64 → Post [i64] → XPost → Prop
| (p1, l1, p2, l2, po, n, ()), m, Q, _ =>
  ∃ (bs1 bs2 : List UInt8) (outLen : Nat) (R : Mem 64 → Prop),
    l1 = BitVec.ofNat 64 bs1.length ∧ l2 = BitVec.ofNat 64 bs2.length ∧
    n = BitVec.ofNat 64 outLen ∧
    bs1.length < 2 ^ 64 ∧ bs2.length < 2 ^ 64 ∧ outLen < 2 ^ 64 ∧
    (bytes p1 bs1 ⋆ bytes p2 bs2 ⋆ region po outLen ⋆ R) m ∧
    (∀ (rc : BitVec 64) (m' : Mem 64),
      (if 16 ≤ bs2.length ∧ bs1.length % 16 = 0 ∧ bs1.length ≤ outLen then
        rc = 1#64 ∧
          (bytes p1 bs1 ⋆ bytes p2 bs2 ⋆ bytes po (vecMixBytes bs1 bs2) ⋆
            region (po + BitVec.ofNat 64 bs1.length) (outLen - bs1.length) ⋆ R) m'
       else
        rc = 0#64 ∧ (bytes p1 bs1 ⋆ bytes p2 bs2 ⋆ region po outLen ⋆ R) m') →
      Q (rc, ()) m')

/-- Contract for `vecArxBridge`: when `16 ≤ l1, l2, n`, writes the 16-byte ARX+bridge output
to `po` and returns `1`; else returns `0` with all buffers unchanged. -/
def vecArxContract :
    Tup Val [i64, i64, i64, i64, i64, i64] → Mem 64 → Post [i64] → XPost → Prop
| (p1, l1, p2, l2, po, n, ()), m, Q, _ =>
  ∃ (bs1 bs2 : List UInt8) (outLen : Nat) (R : Mem 64 → Prop),
    l1 = BitVec.ofNat 64 bs1.length ∧ l2 = BitVec.ofNat 64 bs2.length ∧
    n = BitVec.ofNat 64 outLen ∧
    bs1.length < 2 ^ 64 ∧ bs2.length < 2 ^ 64 ∧ outLen < 2 ^ 64 ∧
    (bytes p1 bs1 ⋆ bytes p2 bs2 ⋆ region po outLen ⋆ R) m ∧
    (∀ (rc : BitVec 64) (m' : Mem 64),
      (if 16 ≤ bs1.length ∧ 16 ≤ bs2.length ∧ 16 ≤ outLen then
        rc = 1#64 ∧
          (bytes p1 bs1 ⋆ bytes p2 bs2 ⋆ bytes po (vecArxBridgeBytes bs1 bs2) ⋆
            region (po + 16#64) (outLen - 16) ⋆ R) m'
       else
        rc = 0#64 ∧ (bytes p1 bs1 ⋆ bytes p2 bs2 ⋆ region po outLen ⋆ R) m') →
      Q (rc, ()) m')

/-- Verification environment assigning `vecMixContract` and `vecArxContract`. -/
def vecPairDemoEnv : Env
  | "vecMixStream", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vecMixContract
  | "vecArxBridge", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vecArxContract
  | _, _, _ => fun _ _ _ _ => False

theorem vecMixStream_wp (Γ : Env)
    (args : Tup Val [i64, i64, i64, i64, i64, i64]) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hspec : vecMixContract args m Q X) :
    Func.wp Γ vecMixStreamFn.body args m Q X := by
  rcases args with ⟨p1, l1, p2, l2, po, n, ⟨⟩⟩
  rcases hspec with ⟨bs1, bs2, outLen, R, hl1, hl2, hn, hb1, hb2, hbo, hm, hPost⟩
  subst hl1; subst hl2; subst hn
  dsimp only [Func.wp, vecMixStreamFn]
  t_wp_unfold
  by_cases hlen2 : 16 ≤ bs2.length
  · have hcult2 : BitVec.ult (BitVec.ofNat 64 bs2.length) 16#64 = false := by
      rw [BitVec.ult_eq_decide]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb2]
      omega
    refine ⟨fun hc => absurd hc (by simp [hcult2]), fun _ => ?_⟩
    by_cases hlen1 : bs1.length % 16 = 0
    · have hmod16 : (BitVec.ofNat 64 bs1.length &&& 15#64 = 0#64) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, BitVec.toNat_ofNat,
          show (15#64 : BitVec 64).toNat = 15 from rfl,
          show (0#64 : BitVec 64).toNat = 0 from rfl,
          Nat.mod_eq_of_lt hb1, show (15 : Nat) = 2 ^ 4 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 4 = 16 from rfl]
        omega
      refine ⟨fun hc => absurd hc (by simp [hmod16]), fun _ => ?_⟩
      by_cases hleout : bs1.length ≤ outLen
      · have hcult3 : BitVec.ult (BitVec.ofNat 64 outLen) (BitVec.ofNat 64 bs1.length) = false := by
          rw [BitVec.ult_eq_decide]
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hbo]
          omega
        refine ⟨fun hc => absurd hc (by simp [hcult3]), fun _ => ?_⟩
        have hmKey : (array (t := v4i32) p2 [rowOf16Bytes bs2] ⋆
            (bytes (p2 + 16#64) (bs2.drop 16) ⋆ bytes p1 bs1 ⋆ region po outLen ⋆ R)) m := by
          rw [bytes_split_take16 hlen2 (by omega)] at hm
          exact sep_cast hm (by ac_rfl)
        have hlKey := loadVal_array (t := v4i32) (a := p2) (xs := [rowOf16Bytes bs2]) (i := 0)
          (by decide) (by simp) hmKey
        simp only [v4i32_bytes, Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at hlKey
        refine ⟨rowOf16Bytes bs2, hlKey, ?_⟩
        have hmRestore : (bytes p1 bs1 ⋆ bytes p2 bs2 ⋆ region po outLen ⋆ R) m := hm
        have hreg : (region po outLen ⋆ (bytes p1 bs1 ⋆ bytes p2 bs2 ⋆ R)) m :=
          sep_cast hmRestore (by ac_rfl)
        obtain ⟨oldRows, holdLen, hmSplit⟩ :=
          region_split_prefix16 (k := bs1.length) hlen1 hleout (by omega) hreg
        let inRows := rowsOfBytes bs1
        have hinLen : inRows.length = bs1.length / 16 := rowsOfBytes_length
        have hin16 : 16 * inRows.length = bs1.length := by rw [hinLen]; omega
        have hmIn : (array (t := v4i32) p1 inRows ⋆ array (t := v4i32) po oldRows ⋆
            (bytes p2 bs2 ⋆
              region (po + BitVec.ofNat 64 bs1.length) (outLen - bs1.length) ⋆ R)) m := by
          have hba : bytes p1 bs1 = array (t := v4i32) p1 inRows :=
            (array_v4i32_eq_bytes_rowsOfBytes hlen1 (by omega)).symm
          have hs := sep_cast hmSplit (by ac_rfl :
            (array (t := v4i32) po oldRows ⋆
              region (po + BitVec.ofNat 64 bs1.length) (outLen - bs1.length) ⋆
              (bytes p1 bs1 ⋆ bytes p2 bs2 ⋆ R)) =
            (bytes p1 bs1 ⋆ array (t := v4i32) po oldRows ⋆
              (bytes p2 bs2 ⋆
                region (po + BitVec.ofNat 64 bs1.length) (outLen - bs1.length) ⋆ R)))
          rw [← hba]
          exact hs
        let keyRow := rowOf16Bytes bs2
        let RestR : Mem 64 → Prop :=
          bytes p2 bs2 ⋆ region (po + BitVec.ofNat 64 bs1.length) (outLen - bs1.length) ⋆ R
        let Inv : Nat → Tup Val [i64, i64, i64, v4i32] → Mem 64 → Prop :=
          fun remCount (rem, src, dst, acc, _) mem =>
            ∃ idx curOut,
              idx + remCount = inRows.length ∧
              rem = BitVec.ofNat 64 (16 * remCount) ∧
              src = p1 + BitVec.ofNat 64 (16 * idx) ∧
              dst = po + BitVec.ofNat 64 (16 * idx) ∧
              acc = vecMixAcc keyRow (inRows.take idx) ∧
              curOut.length = inRows.length ∧
              curOut.take idx = vecMixRows keyRow (inRows.take idx) ∧
              (array (t := v4i32) p1 inRows ⋆ array (t := v4i32) po curOut ⋆ RestR) mem
        refine wp_loop_group Inv ?_ ?_
        · intro J remCount ⟨rem, src, dst, acc, ⟨⟩⟩ mL hJ ⟨idx, curOut, hsum, hrem, hsrc, hdst,
            hacc, hclen, hctake, hmL⟩
          dsimp only [Blocks.get_here]
          t_wp_unfold
          cases remCount with
          | zero =>
            have hrem0 : rem = 0#64 := by rw [hrem]
            refine ⟨fun hc => absurd hc (by simp [hrem0]), fun _ => ?_⟩
            have hidx : idx = inRows.length := by omega
            have htakeAll : inRows.take idx = inRows := List.take_of_length_le (by omega)
            have hcurAll : curOut = curOut.take idx := (List.take_of_length_le (by omega)).symm
            have hcurEq : curOut = vecMixRows keyRow inRows := by
              rw [hcurAll, hctake, htakeAll]
            rw [hcurEq] at hmL
            have hpoBytes : array (t := v4i32) po (vecMixRows keyRow inRows) =
                bytes po (vecMixBytes bs1 bs2) := by
              have hbl : v4i32.bytes * (vecMixRows keyRow inRows).length ≤ 2 ^ 64 := by
                rw [v4i32_bytes, vecMixRows_length, hinLen]; omega
              rw [array_v4i32_eq_bytes hbl]
              rfl
            have hinBytes : array (t := v4i32) p1 inRows = bytes p1 bs1 :=
              array_v4i32_eq_bytes_rowsOfBytes hlen1 (by omega)
            have hmFinal : (bytes p1 bs1 ⋆ bytes p2 bs2 ⋆ bytes po (vecMixBytes bs1 bs2) ⋆
                region (po + BitVec.ofNat 64 bs1.length) (outLen - bs1.length) ⋆ R) mL := by
              rw [hinBytes, hpoBytes] at hmL
              dsimp only [RestR] at hmL
              exact sep_cast hmL (by ac_rfl)
            exact hPost 1#64 mL (by simp [hlen2, hlen1, hleout, hmFinal])
          | succ remCount' =>
            have hidxLt : idx < inRows.length := by omega
            have hremPos : 16 * (remCount' + 1) ≤ bs1.length := by omega
            have hremNe0 : rem ≠ 0#64 := by
              rw [hrem]
              intro heq
              have htn := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                (show (0#64 : BitVec 64).toNat = 0 from rfl)] at htn
              omega
            refine ⟨fun _ => ?_, fun hc => absurd hc (by simp [hremNe0])⟩
            have hmL_assoc : (array (t := v4i32) p1 inRows ⋆
                (array (t := v4i32) po curOut ⋆ RestR)) mL :=
              sep_cast hmL (by rw [sep_assoc])
            have hlSrc := loadVal_array (t := v4i32) (a := p1) (xs := inRows) (i := idx)
              (by decide) hidxLt hmL_assoc
            rw [v4i32_bytes] at hlSrc
            rw [← hsrc] at hlSrc
            refine ⟨inRows[idx], hlSrc, ?_⟩
            simp only [show simd128Ok v4i32 = true from by decide, ↓reduceIte]
            rw [shufd_v4i32_39, ofBits_v4i32_blendWords_AA]
            have hmDst :
                (array (t := v4i32) po curOut ⋆ (array (t := v4i32) p1 inRows ⋆ RestR)) mL :=
              sep_cast hmL (by ac_rfl)
            obtain ⟨hstOk, hmL'⟩ := store_array (t := v4i32) (a := po) (xs := curOut) (i := idx)
              (vecMixStep inRows[idx] acc).1 (by decide) (by omega) hmDst
            rw [v4i32_bytes] at hstOk hmL'
            rw [← hdst] at hstOk hmL'
            refine ⟨hstOk, ?_⟩
            have hmL'' : (array (t := v4i32) p1 inRows ⋆
                array (t := v4i32) po (curOut.set idx (vecMixStep inRows[idx] acc).1) ⋆
                RestR) (storeMem mL v4i32 dst (vecMixStep inRows[idx] acc).1) :=
              sep_cast hmL' (by ac_rfl)
            apply hJ remCount' _ _ (by omega)
            have hstep := vecMixRows_take_succ keyRow inRows hidxLt
            refine ⟨idx + 1, curOut.set idx (vecMixStep inRows[idx] acc).1,
              by omega, ?_, ?_, ?_, ?_, by simp [hclen], ?_, hmL''⟩
            · rw [hrem]
              apply BitVec.eq_of_toNat_eq
              have hsub :
                  (BitVec.ofNat 64 (16 * (remCount' + 1))).toNat = 16 * (remCount' + 1) := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              rw [BitVec.toNat_sub, hsub, show (16 : BitVec 64).toNat = 16 from rfl,
                BitVec.toNat_ofNat]
              omega
            · rw [hsrc, BitVec.add_assoc, show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
                ← BitVec.ofNat_add, show 16 * idx + 16 = 16 * (idx + 1) by omega]
            · rw [hdst, BitVec.add_assoc, show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
                ← BitVec.ofNat_add, show 16 * idx + 16 = 16 * (idx + 1) by omega]
            · rw [hacc, hstep.2]
              simp [vecMixStep, rowAdd, rowShufd39, rowLshr, rowBlendwAA, mkRow]
            · have hcurSplit :
                  curOut = curOut.take idx ++ curOut[idx] :: curOut.drop (idx + 1) := by
                conv => lhs; rw [← List.take_append_drop idx curOut]
                congr 1
                exact (List.getElem_cons_drop (by omega)).symm
              have htakeLen : (curOut.take idx).length = idx := by simp; omega
              have hsetArg : (curOut.take idx ++ curOut[idx] :: curOut.drop (idx + 1)).set idx
                  (vecMixStep inRows[idx] acc).1 =
                  (curOut.take idx ++ curOut[idx] :: curOut.drop (idx + 1)).set
                    (curOut.take idx).length (vecMixStep inRows[idx] acc).1 := by
                congr 1; exact htakeLen.symm
              have hsetSplit : curOut.set idx (vecMixStep inRows[idx] acc).1 =
                  curOut.take idx ++ (vecMixStep inRows[idx] acc).1 :: curOut.drop (idx + 1) := by
                conv => lhs; rw [hcurSplit]
                rw [hsetArg, list_set_append_head]
              rw [hsetSplit, List.take_append, htakeLen,
                show idx + 1 - idx = 1 by omega, List.take_of_length_le (by omega)]
              dsimp only [List.take]
              rw [hctake, hacc, hstep.1]
        · intro J hJ
          apply hJ inRows.length _ m
          have hremInit : BitVec.ofNat 64 bs1.length = BitVec.ofNat 64 (16 * inRows.length) := by
            rw [← hin16]
          have hlenInit : oldRows.length = inRows.length := holdLen.trans hinLen.symm
          exact ⟨0, oldRows, by omega, hremInit, by simp, by simp, rfl, hlenInit, rfl, hmIn⟩
      · have hc3 : BitVec.ult (BitVec.ofNat 64 outLen) (BitVec.ofNat 64 bs1.length) = true := by
          rw [BitVec.ult_eq_decide]
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hbo]
          omega
        refine ⟨fun _ => hPost 0#64 m (by simp [hlen2, hlen1, hleout, hm]),
          fun hc => Bool.noConfusion (hc3.symm.trans hc)⟩
    · have hne : BitVec.ofNat 64 bs1.length &&& 15#64 ≠ 0#64 := by
        intro heq
        have htn := congrArg BitVec.toNat heq
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (15#64 : BitVec 64).toNat = 15 from rfl,
          Nat.mod_eq_of_lt hb1, show (15 : Nat) = 2 ^ 4 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 4 = 16 from rfl] at htn
        exact hlen1 (by simpa using htn)
      refine ⟨fun _ => hPost 0#64 m (by simp [hlen2, hlen1, hm]),
        fun hc => absurd hc (by simp [hne])⟩
  · have hult : BitVec.ult (BitVec.ofNat 64 bs2.length) 16#64 = true := by
      rw [BitVec.ult_eq_decide]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb2]
      omega
    refine ⟨fun _ => hPost 0#64 m (by simp [hlen2, hm]),
      fun hc => Bool.noConfusion (hult.symm.trans hc)⟩

theorem vecArxBridge_wp (Γ : Env)
    (args : Tup Val [i64, i64, i64, i64, i64, i64]) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hspec : vecArxContract args m Q X) :
    Func.wp Γ vecArxBridgeFn.body args m Q X := by
  rcases args with ⟨p1, l1, p2, l2, po, n, ⟨⟩⟩
  rcases hspec with ⟨bs1, bs2, outLen, R, hl1, hl2, hn, hb1, hb2, hbo, hm, hPost⟩
  subst hl1; subst hl2; subst hn
  dsimp only [Func.wp, vecArxBridgeFn]
  t_wp_unfold
  by_cases hlen1 : 16 ≤ bs1.length
  · have hc1 : BitVec.ult (BitVec.ofNat 64 bs1.length) 16#64 = false := by
      rw [BitVec.ult_eq_decide]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb1]; omega
    refine ⟨fun hc => absurd hc (by simp [hc1]), fun _ => ?_⟩
    by_cases hlen2 : 16 ≤ bs2.length
    · have hc2 : BitVec.ult (BitVec.ofNat 64 bs2.length) 16#64 = false := by
        rw [BitVec.ult_eq_decide]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb2]; omega
      refine ⟨fun hc => absurd hc (by simp [hc2]), fun _ => ?_⟩
      by_cases hleo : 16 ≤ outLen
      · have hc3 : BitVec.ult (BitVec.ofNat 64 outLen) 16#64 = false := by
          rw [BitVec.ult_eq_decide]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbo]; omega
        refine ⟨fun hc => absurd hc (by simp [hc3]), fun _ => ?_⟩
        have hm1 : (array (t := v4i32) p1 [rowOf16Bytes bs1] ⋆
            (bytes (p1 + 16#64) (bs1.drop 16) ⋆ bytes p2 bs2 ⋆ region po outLen ⋆ R)) m := by
          rw [bytes_split_take16 hlen1 (by omega)] at hm
          exact sep_cast hm (by ac_rfl)
        have hl1' := loadVal_array (t := v4i32) (a := p1) (xs := [rowOf16Bytes bs1]) (i := 0)
          (by decide) (by simp) hm1
        simp only [v4i32_bytes, Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at hl1'
        have hm2 : (array (t := v4i32) p2 [rowOf16Bytes bs2] ⋆
            (bytes (p2 + 16#64) (bs2.drop 16) ⋆ bytes p1 bs1 ⋆ region po outLen ⋆ R)) m := by
          rw [bytes_split_take16 hlen2 (by omega)] at hm
          exact sep_cast hm (by ac_rfl)
        have hl2' := loadVal_array (t := v4i32) (a := p2) (xs := [rowOf16Bytes bs2]) (i := 0)
          (by decide) (by simp) hm2
        simp only [v4i32_bytes, Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at hl2'
        refine ⟨rowOf16Bytes bs1, hl1', rowOf16Bytes bs2, hl2', ?_⟩
        simp only [show simd128Ok v4i32 = true from by decide, ↓reduceIte]
        rw [shufd_v4i32_39]
        have hreg : (region po outLen ⋆ (bytes p1 bs1 ⋆ bytes p2 bs2 ⋆ R)) m :=
          sep_cast hm (by ac_rfl)
        obtain ⟨oldRows, holdLen, hmOut⟩ :=
          region_split_prefix16 (k := 16) (by decide) hleo (by omega) hreg
        have holdLen1 : oldRows.length = 1 := by simpa using holdLen
        rw [sep_assoc] at hmOut
        obtain ⟨hstOk, hm'⟩ := store_array (t := v4i32) (a := po) (xs := oldRows) (i := 0)
          (vecArxBridgeRow (rowOf16Bytes bs1) (rowOf16Bytes bs2)) (by decide) (by omega) hmOut
        simp only [v4i32_bytes, Nat.mul_zero, BitVec.add_zero] at hstOk hm'
        refine ⟨hstOk, ?_⟩
        have hset : oldRows.set 0 (vecArxBridgeRow (rowOf16Bytes bs1) (rowOf16Bytes bs2)) =
            [vecArxBridgeRow (rowOf16Bytes bs1) (rowOf16Bytes bs2)] := by
          rcases oldRows with _ | ⟨_, _ | _⟩ <;> simp at holdLen1 ⊢
        rw [hset] at hm'
        have hpoBytes :
            array (t := v4i32) po [vecArxBridgeRow (rowOf16Bytes bs1) (rowOf16Bytes bs2)] =
            bytes po (vecArxBridgeBytes bs1 bs2) := by
          rw [array_v4i32_eq_bytes (by rw [v4i32_bytes]; simp)]
          rfl
        rw [hpoBytes] at hm'
        exact hPost 1#64 _ (by
          simp only [hlen1, hlen2, hleo, and_self, ↓reduceIte, true_and]
          exact sep_cast hm' (by ac_rfl))
      · have hc3 : BitVec.ult (BitVec.ofNat 64 outLen) 16#64 = true := by
          rw [BitVec.ult_eq_decide]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbo]; omega
        refine ⟨fun _ => hPost 0#64 m (by simp [hlen1, hlen2, hleo, hm]),
          fun hc => Bool.noConfusion (hc3.symm.trans hc)⟩
    · have hc2 : BitVec.ult (BitVec.ofNat 64 bs2.length) 16#64 = true := by
        rw [BitVec.ult_eq_decide]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb2]; omega
      refine ⟨fun _ => hPost 0#64 m (by simp [hlen1, hlen2, hm]),
        fun hc => Bool.noConfusion (hc2.symm.trans hc)⟩
  · have hc1 : BitVec.ult (BitVec.ofNat 64 bs1.length) 16#64 = true := by
      rw [BitVec.ult_eq_decide]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb1]; omega
    refine ⟨fun _ => hPost 0#64 m (by simp [hlen1, hm]),
      fun hc => Bool.noConfusion (hc1.symm.trans hc)⟩

/-! ## 5. Module Soundness & Verified `FastInterp` Scalarization Bridge -/

theorem vecPairDemoMod_checkAcyclic : vecPairDemoMod.checkAcyclic = true := rfl

theorem vecMixStreamFn_wf : vecMixStreamFn.Wf := by t_wf_reify

theorem vecArxBridgeFn_wf : vecArxBridgeFn.Wf := by t_wf_reify

theorem vecPairDemoMod_wf : ∀ fn ∈ vecPairDemoMod.fns, fn.Wf := by
  intro fn hmem
  simp only [vecPairDemoMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact vecMixStreamFn_wf
  · exact vecArxBridgeFn_wf

theorem vecPairDemoEnv_sound : ∀ fn ∈ vecPairDemoMod.fns, ∀ xs m Q X,
    vecPairDemoEnv fn.name fn.as fn.rs xs m Q X → Func.wp vecPairDemoEnv fn.body xs m Q X := by
  intro fn hmem xs m Q X hspec
  simp only [vecPairDemoMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact vecMixStream_wp _ xs m Q X
      (by dsimp only [vecPairDemoEnv, vecMixStreamFn] at hspec; exact hspec)
  · exact vecArxBridge_wp _ xs m Q X
      (by dsimp only [vecPairDemoEnv, vecArxBridgeFn] at hspec; exact hspec)

theorem vecPairDemoMod_ok : ModuleOk vecPairDemoEnv vecPairDemoMod :=
  Module.moduleOk_of_checkAcyclic vecPairDemoMod_checkAcyclic vecPairDemoMod_wf vecPairDemoEnv_sound

/-- `FastInterp` postcondition for `vecMixStream`: validates sizes and transforms input blocks. -/
def vecMixPost (bs1 bs2 : List UInt8) (n : Nat) (rc : BitVec 64) (m' : Mem 64) : Prop :=
  if 16 ≤ bs2.length ∧ bs1.length % 16 = 0 ∧ bs1.length ≤ n then
    rc = 1#64 ∧
      (bytes FastInterp.p1 bs1 ⋆ bytes (FastInterp.p2 bs1.length) bs2 ⋆
        bytes (FastInterp.po bs1.length bs2.length) (vecMixBytes bs1 bs2) ⋆
        region (FastInterp.po bs1.length bs2.length + BitVec.ofNat 64 bs1.length)
          (n - bs1.length)) m'
  else
    rc = 0#64 ∧
      (bytes FastInterp.p1 bs1 ⋆ bytes (FastInterp.p2 bs1.length) bs2 ⋆
        region (FastInterp.po bs1.length bs2.length) n) m'

/-- `FastInterp` postcondition for `vecArxBridge`. -/
def vecArxPost (bs1 bs2 : List UInt8) (n : Nat) (rc : BitVec 64) (m' : Mem 64) : Prop :=
  if 16 ≤ bs1.length ∧ 16 ≤ bs2.length ∧ 16 ≤ n then
    rc = 1#64 ∧
      (bytes FastInterp.p1 bs1 ⋆ bytes (FastInterp.p2 bs1.length) bs2 ⋆
        bytes (FastInterp.po bs1.length bs2.length) (vecArxBridgeBytes bs1 bs2) ⋆
        region (FastInterp.po bs1.length bs2.length + 16#64) (n - 16)) m'
  else
    rc = 0#64 ∧
      (bytes FastInterp.p1 bs1 ⋆ bytes (FastInterp.p2 bs1.length) bs2 ⋆
        region (FastInterp.po bs1.length bs2.length) n) m'

theorem vecMixStreamFn_supports_scalar64 :
    vecMixStreamFn.body.supportsSource LegalTarget.scalar64 = true := rfl

theorem vecArxBridgeFn_supports_scalar64 :
    vecArxBridgeFn.body.supportsSource LegalTarget.scalar64 = true := rfl

mutual
private theorem expr_callsOk_of_nil {allowed : List SigEntry} {exits : List Sym} {rs : List Ty} :
    ∀ (e : Expr (fun _ => Unit) (fun _ => Unit) rs),
    e.callsOk [] [] → e.callsOk allowed exits
  | .let_ _ k, h => expr_callsOk_of_nil (k (Tup.units _)) h
  | .roAddr _ k, h | .fnAddr _ k, h => expr_callsOk_of_nil (k ()) h
  | .load _ _ k, h => expr_callsOk_of_nil (k ()) h
  | .store _ _ k, h => expr_callsOk_of_nil k h
  | .call _ _ _ _, h => nomatch h.1
  | .callTable _ _ _ k, ⟨h1, h2⟩ =>
    ⟨fun f hf => (nomatch h1 f hf), expr_callsOk_of_nil (k (Tup.units _)) h2⟩
  | .callInd _ _ k, h => expr_callsOk_of_nil (k (Tup.units _)) h
  | .stackalloc _ _ body k, ⟨h1, h2⟩ =>
    ⟨expr_callsOk_of_nil (body () ()) h1, expr_callsOk_of_nil (k (Tup.units _)) h2⟩
  | .jnz _ t e, ⟨h1, h2⟩ => ⟨expr_callsOk_of_nil t h1, expr_callsOk_of_nil e h2⟩
  | .jump _ _, _ => trivial
  | .ret _, _ => trivial
  | .hlt, _ => trivial
  | .exit _ _, h => nomatch h
  | .group b k, ⟨h1, h2⟩ =>
    ⟨blocks_callsOk_of_nil (b (Tup.units _)) h1, expr_callsOk_of_nil (k (Tup.units _)) h2⟩

private theorem blocks_callsOk_of_nil {allowed : List SigEntry} {exits : List Sym} {rs : List Ty} :
    ∀ {sig : List (List Ty)} (b : Blocks (fun _ => Unit) (fun _ => Unit) rs sig),
    b.callsOk [] [] → b.callsOk allowed exits
  | _, .nil, _ => trivial
  | _, .cons bh bs, h => by
    dsimp only [Blocks.callsOk] at h ⊢
    exact ⟨expr_callsOk_of_nil (bh (Tup.units _)) h.1, blocks_callsOk_of_nil bs h.2⟩
end

private theorem vecPairDemoEnv_x_irrel {name : Sym} {as rs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X X' : XPost}
    (h : vecPairDemoEnv name as rs xs m Q X) :
    vecPairDemoEnv name as rs xs m Q X' := by
  unfold vecPairDemoEnv at h ⊢
  split at h <;> simp only [vecMixContract, vecArxContract] at h ⊢ <;> exact h

private theorem scalar64_func_wp_transport {fn : Fn}
    (has : fn.as = [i64, i64, i64, i64, i64, i64]) (hrs : fn.rs = [i64])
    (hwf : fn.Wf) (hsupp : fn.body.supportsSource LegalTarget.scalar64 = true)
    (hc0 : fn.callsOk [] [])
    (hwp : ∀ (Γ : Env) (xs : Tup Val [i64, i64, i64, i64, i64, i64])
        (m : Mem 64) (Q : Post [i64]) (X : XPost),
      vecPairDemoEnv fn.name [i64, i64, i64, i64, i64, i64] [i64] xs m Q X →
      Func.wp Γ fn.body (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) :
    ∀ (Γ : Env) (xs : Tup Val (fn.legal LegalTarget.scalar64).as)
        (m : Mem 64) (Q : Post (fn.legal LegalTarget.scalar64).rs) (X : XPost),
      vecPairDemoEnv (fn.legal LegalTarget.scalar64).name
        (fn.legal LegalTarget.scalar64).as (fn.legal LegalTarget.scalar64).rs xs m Q X →
      Func.wp Γ (fn.legal LegalTarget.scalar64).body xs m Q X := by
  intro Γ xs m Q X hspec
  cases fn with | mk name as0 rs0 body0 =>
  dsimp only at has hrs hwp
  subst has; subst hrs
  dsimp only [Fn.legal, LegalTarget.legalSig, LegalTarget.legalTys, LegalTarget.widenWidth,
    minGe, Option.getD, LegalTarget.scalar64, List.cons_append, List.nil_append] at xs Q hspec ⊢
  change vecPairDemoEnv name [i64, i64, i64, i64, i64, i64] [i64] xs m Q X at hspec
  let emptyEnv : Env := fun _ _ _ _ _ _ _ => False
  have hsrc : Func.wp emptyEnv body0 xs m Q (fun _ _ _ _ => False) :=
    hwp emptyEnv xs m Q (fun _ _ _ _ => False) (vecPairDemoEnv_x_irrel hspec)
  have hleg := Func.legal_wp LegalTarget.scalar64 body0 hwf hsupp emptyEnv xs m Q
    (fun _ _ _ _ => False) hsrc
  have hmono : Func.wp (legalEnv LegalTarget.scalar64 emptyEnv)
      (Func.legal LegalTarget.scalar64 body0) xs m Q X := by
    refine wp_mono ?_ ?_ _ m hleg
    · rintro ⟨v, ⟨⟩⟩ m' ⟨⟨x, ⟨⟩⟩, hxs, hq⟩
      cases hxs
      exact hq
    · rintro g cs ys m' ⟨cs0, _, _, _, h⟩
      exact h.elim
  have hwfLeg : (Func.legal LegalTarget.scalar64 body0).Wf :=
    Fn.legal_wf LegalTarget.scalar64 hwf
  have hcallsLeg : ((Func.legal LegalTarget.scalar64 body0) (fun _ => Unit) (fun _ => Unit)
      (Tup.units _)).callsOk [] [] :=
    Func.legal_callsOk LegalTarget.scalar64 hwf hc0
  exact wp_env_agree_of_callsOk
    (hwfLeg Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units _))
    hcallsLeg (fun _ _ _ hm => nomatch hm) m hmono

theorem vecPairDemoScalarMod_ok : ModuleOk vecPairDemoEnv vecPairDemoScalarMod := by
  refine ⟨?_, fun pre fn post hsplit => ?_⟩
  · simp only [Module.namesNodup, Module.names, vecPairDemoScalarMod, vecPairDemoMod,
      List.map_cons, List.map_nil, List.append_nil, Fn.legal, vecMixStreamFn, vecArxBridgeFn]
    decide
  · have hmem : fn ∈ vecPairDemoScalarMod.fns := hsplit ▸ by simp
    simp only [vecPairDemoScalarMod, vecPairDemoMod, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · have hc0 : vecMixStreamFn.callsOk [] [] :=
        Fn.callsOk_of_checkCallsOk (by rfl)
      refine ⟨Fn.legal_wf LegalTarget.scalar64 vecMixStreamFn_wf,
        expr_callsOk_of_nil _
          (Func.legal_callsOk LegalTarget.scalar64 vecMixStreamFn_wf hc0), ?_⟩
      exact scalar64_func_wp_transport rfl rfl vecMixStreamFn_wf vecMixStreamFn_supports_scalar64
        hc0 (fun Γ xs m Q X h =>
          vecMixStream_wp Γ xs m Q X (by dsimp only [vecPairDemoEnv, vecMixStreamFn] at h; exact h))
        vecPairDemoEnv
    · have hc0 : vecArxBridgeFn.callsOk [] [] :=
        Fn.callsOk_of_checkCallsOk (by rfl)
      refine ⟨Fn.legal_wf LegalTarget.scalar64 vecArxBridgeFn_wf,
        expr_callsOk_of_nil _
          (Func.legal_callsOk LegalTarget.scalar64 vecArxBridgeFn_wf hc0), ?_⟩
      exact scalar64_func_wp_transport rfl rfl vecArxBridgeFn_wf vecArxBridgeFn_supports_scalar64
        hc0 (fun Γ xs m Q X h =>
          vecArxBridge_wp Γ xs m Q X (by dsimp only [vecPairDemoEnv, vecArxBridgeFn] at h; exact h))
        vecPairDemoEnv

private theorem fiInit_layout_sep (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    (bytes FastInterp.p1 bs1 ⋆ bytes (FastInterp.p2 bs1.length) bs2 ⋆
      region (FastInterp.po bs1.length bs2.length) n)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) := by
  have h12 := Mem.At_append_sep bs1 bs2 0#64 (by omega)
  have h123 := Mem.At_append_sep (bs1 ++ bs2) (List.replicate n 0) 0#64 (by simp; omega)
  have hz : (0#64 : BitVec 64) + BitVec.ofNat 64 bs1.length = FastInterp.p2 bs1.length := by
    rw [BitVec.zero_add]; rfl
  have hz2 : (0#64 : BitVec 64) + BitVec.ofNat 64 (bs1 ++ bs2).length =
      FastInterp.po bs1.length bs2.length := by
    rw [BitVec.zero_add, List.length_append]; rfl
  rw [hz] at h12
  rw [hz2, h12] at h123
  have hm : (Eq (bs1.At 0#64) ⋆ Eq (bs2.At (FastInterp.p2 bs1.length)) ⋆
      Eq ((List.replicate n 0).At (FastInterp.po bs1.length bs2.length)))
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) :=
    (congrFun h123 ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64)).mp rfl
  obtain ⟨m12, m3, hsep, hdisj, hm12, hm3⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m12, m3, hsep, hdisj, hm12, ⟨List.replicate n 0, by simp, hm3.symm⟩⟩

theorem vecMixStream_scalar64_spec6At :
    FastInterp.Spec6At vecPairDemoEnv vecPairDemoScalarMod
      (vecMixStreamFn.legal LegalTarget.scalar64)
      (fun _ _ _ => True) vecMixPost := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  have hmEmp : (bytes FastInterp.p1 bs1 ⋆ bytes (FastInterp.p2 bs1.length) bs2 ⋆
      region (FastInterp.po bs1.length bs2.length) n ⋆ emp)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) := by
    rw [sep_emp]
    exact fiInit_layout_sep bs1 bs2 n hfit
  have hc0 : vecMixStreamFn.callsOk [] [] := Fn.callsOk_of_checkCallsOk (by rfl)
  apply scalar64_func_wp_transport rfl rfl vecMixStreamFn_wf vecMixStreamFn_supports_scalar64
    hc0 (fun Γ xs m Q X h =>
      vecMixStream_wp Γ xs m Q X (by dsimp only [vecPairDemoEnv, vecMixStreamFn] at h; exact h))
    (Env.ofModule vecPairDemoScalarMod vecPairDemoEnv) _ _ _ _
  refine ⟨bs1, bs2, n, emp, rfl, rfl, rfl, by omega, by omega, by omega, hmEmp, ?_⟩
  intro rc m' hpost
  by_cases hv : 16 ≤ bs2.length ∧ bs1.length % 16 = 0 ∧ bs1.length ≤ n
  · rw [ite_eq_left hv] at hpost
    simp only [vecMixPost, ite_eq_left hv, hpost.1, true_and]
    simpa [sep_emp] using hpost.2
  · rw [ite_eq_right hv] at hpost
    simp only [vecMixPost, ite_eq_right hv, hpost.1, true_and]
    simpa [sep_emp] using hpost.2

theorem vecArxBridge_scalar64_spec6At :
    FastInterp.Spec6At vecPairDemoEnv vecPairDemoScalarMod
      (vecArxBridgeFn.legal LegalTarget.scalar64)
      (fun _ _ _ => True) vecArxPost := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  have hmEmp : (bytes FastInterp.p1 bs1 ⋆ bytes (FastInterp.p2 bs1.length) bs2 ⋆
      region (FastInterp.po bs1.length bs2.length) n ⋆ emp)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) := by
    rw [sep_emp]
    exact fiInit_layout_sep bs1 bs2 n hfit
  have hc0 : vecArxBridgeFn.callsOk [] [] := Fn.callsOk_of_checkCallsOk (by rfl)
  apply scalar64_func_wp_transport rfl rfl vecArxBridgeFn_wf vecArxBridgeFn_supports_scalar64
    hc0 (fun Γ xs m Q X h =>
      vecArxBridge_wp Γ xs m Q X (by dsimp only [vecPairDemoEnv, vecArxBridgeFn] at h; exact h))
    (Env.ofModule vecPairDemoScalarMod vecPairDemoEnv) _ _ _ _
  refine ⟨bs1, bs2, n, emp, rfl, rfl, rfl, by omega, by omega, by omega, hmEmp, ?_⟩
  intro rc m' hpost
  by_cases hv : 16 ≤ bs1.length ∧ 16 ≤ bs2.length ∧ 16 ≤ n
  · rw [ite_eq_left hv] at hpost
    simp only [vecArxPost, ite_eq_left hv, hpost.1, true_and]
    simpa [sep_emp] using hpost.2
  · rw [ite_eq_right hv] at hpost
    simp only [vecArxPost, ite_eq_right hv, hpost.1, true_and]
    simpa [sep_emp] using hpost.2

/-- Exact `FastInterp.loadBytes` extraction helper when `n = bs1.length`. -/
theorem vecMixPost_loadBytes {bs1 bs2 : List UInt8}
    (hv : 16 ≤ bs2.length ∧ bs1.length % 16 = 0)
    {r : BitVec 64} {m' : Mem 64}
    (hpost : vecMixPost bs1 bs2 bs1.length r m')
    (hfit : bs1.length + bs2.length + bs1.length < 2 ^ 64) :
    ∃ out, m'.loadBytes (FastInterp.po bs1.length bs2.length) bs1.length = some out ∧
      (r, out) = (1#64, vecMixBytes bs1 bs2) := by
  have hv' : 16 ≤ bs2.length ∧ bs1.length % 16 = 0 ∧ bs1.length ≤ bs1.length :=
    ⟨hv.1, hv.2, Nat.le_refl _⟩
  simp only [vecMixPost, hv', Nat.sub_self] at hpost
  rcases hpost with ⟨rfl, hm'⟩
  have hload : m'.loadBytes (FastInterp.po bs1.length bs2.length) bs1.length =
      some (vecMixBytes bs1 bs2) := by
    have hm1 : (bytes (FastInterp.po bs1.length bs2.length) (vecMixBytes bs1 bs2) ⋆
        (bytes FastInterp.p1 bs1 ⋆ bytes (FastInterp.p2 bs1.length) bs2 ⋆
          region (FastInterp.po bs1.length bs2.length + BitVec.ofNat 64 bs1.length) 0)) m' :=
      sep_cast hm' (by ac_rfl)
    refine Mem.loadBytes_sep _ _ _ _ m' hm1 ?_ (by omega)
    show (bytesOfRows (vecMixRows (rowOf16Bytes bs2) (rowsOfBytes bs1))).length = bs1.length
    rw [← bytesOf_v4i32_eq_bytesOfRows, bytesOf_length, v4i32_bytes, vecMixRows_length,
      rowsOfBytes_length]
    omega
  exact ⟨vecMixBytes bs1 bs2, hload, rfl⟩

/-- Exact `FastInterp.loadBytes` extraction helper for `vecArxBridge` when `n = 16`. -/
theorem vecArxPost_loadBytes {bs1 bs2 : List UInt8}
    (hv : 16 ≤ bs1.length ∧ 16 ≤ bs2.length)
    {r : BitVec 64} {m' : Mem 64}
    (hpost : vecArxPost bs1 bs2 16 r m') :
    ∃ out, m'.loadBytes (FastInterp.po bs1.length bs2.length) 16 = some out ∧
      (r, out) = (1#64, vecArxBridgeBytes bs1 bs2) := by
  have hv' : 16 ≤ bs1.length ∧ 16 ≤ bs2.length ∧ 16 ≤ 16 :=
    ⟨hv.1, hv.2, Nat.le_refl _⟩
  simp only [vecArxPost, hv', Nat.sub_self] at hpost
  rcases hpost with ⟨rfl, hm'⟩
  have hload : m'.loadBytes (FastInterp.po bs1.length bs2.length) 16 =
      some (vecArxBridgeBytes bs1 bs2) := by
    have hm1 : (bytes (FastInterp.po bs1.length bs2.length) (vecArxBridgeBytes bs1 bs2) ⋆
        (bytes FastInterp.p1 bs1 ⋆ bytes (FastInterp.p2 bs1.length) bs2 ⋆
          region (FastInterp.po bs1.length bs2.length + 16#64) 0)) m' :=
      sep_cast hm' (by ac_rfl)
    refine Mem.loadBytes_sep _ _ _ _ m' hm1 ?_ (by omega)
    show (bytesOfRows [vecArxBridgeRow (rowOf16Bytes bs1) (rowOf16Bytes bs2)]).length = 16
    rw [← bytesOf_v4i32_eq_bytesOfRows, bytesOf_length, v4i32_bytes]
    rfl
  exact ⟨vecArxBridgeBytes bs1 bs2, hload, rfl⟩

/-- Scalarized IR after `FastInterp.fiPrepassNoInl`
(the exact verified `FastInterp` lowering of `vecPairDemoMod`). -/
def vecPairDemoFiMod : Module :=
  FastInterp.fiPrepassNoInl vecPairDemoScalarMod

theorem vecPairDemoFiMod_ok : ModuleOk vecPairDemoEnv vecPairDemoFiMod :=
  FastInterp.fiPrepassNoInl_ok vecPairDemoScalarMod_ok

theorem vecMixFi_mem :
    FastInterp.findFnOr vecPairDemoFiMod.fns (vecMixStreamFn.legal LegalTarget.scalar64) ∈
      vecPairDemoFiMod.fns :=
  FastInterp.fiPrepassNoInl_entry_mem vecPairDemoScalarMod_ok List.mem_cons_self

theorem vecMixFi_spec6At :
    FastInterp.Spec6At vecPairDemoEnv vecPairDemoFiMod
      (FastInterp.findFnOr vecPairDemoFiMod.fns (vecMixStreamFn.legal LegalTarget.scalar64))
      (fun _ _ _ => True) vecMixPost :=
  FastInterp.Spec6At.fiPrepassNoInl_findFnOr vecPairDemoScalarMod_ok List.mem_cons_self
    vecMixStream_scalar64_spec6At

theorem vecArxFi_mem :
    FastInterp.findFnOr vecPairDemoFiMod.fns (vecArxBridgeFn.legal LegalTarget.scalar64) ∈
      vecPairDemoFiMod.fns :=
  FastInterp.fiPrepassNoInl_entry_mem vecPairDemoScalarMod_ok
    (List.mem_cons_of_mem _ List.mem_cons_self)

theorem vecArxFi_spec6At :
    FastInterp.Spec6At vecPairDemoEnv vecPairDemoFiMod
      (FastInterp.findFnOr vecPairDemoFiMod.fns (vecArxBridgeFn.legal LegalTarget.scalar64))
      (fun _ _ _ => True) vecArxPost :=
  FastInterp.Spec6At.fiPrepassNoInl_findFnOr vecPairDemoScalarMod_ok
    (List.mem_cons_of_mem _ List.mem_cons_self) vecArxBridge_scalar64_spec6At

/-- Verified `FastInterp` bundle for `vecMixStream` (scalarized + `fiPrepassNoInl`). -/
def vecMixVerified6? : Option FastInterp.Verified6 :=
  match hc : FastInterp.compile vecPairDemoFiMod with
  | .ok _ =>
      some (FastInterp.Verified6.ofSpec vecPairDemoFiMod_ok rfl vecMixFi_mem vecMixFi_spec6At hc)
  | .error _ => none

/-- Verified `FastInterp` bundle for `vecArxBridge` (scalarized + `fiPrepassNoInl`). -/
def vecArxVerified6? : Option FastInterp.Verified6 :=
  match hc : FastInterp.compile vecPairDemoFiMod with
  | .ok _ =>
      some (FastInterp.Verified6.ofSpec vecPairDemoFiMod_ok rfl vecArxFi_mem vecArxFi_spec6At hc)
  | .error _ => none

theorem vecMixVerified6?_spec {V : FastInterp.Verified6} (hV : vecMixVerified6? = some V) :
    V.Pre = (fun _ _ _ => True) ∧ V.Post = vecMixPost := by
  dsimp only [vecMixVerified6?] at hV
  split at hV
  · injection hV with hEq
    subst hEq
    exact ⟨rfl, rfl⟩
  · contradiction

theorem vecArxVerified6?_spec {V : FastInterp.Verified6} (hV : vecArxVerified6? = some V) :
    V.Pre = (fun _ _ _ => True) ∧ V.Post = vecArxPost := by
  dsimp only [vecArxVerified6?] at hV
  split at hV
  · injection hV with hEq
    subst hEq
    exact ⟨rfl, rfl⟩
  · contradiction

end

end LeanQbe.T.Examples.VecPairDemo
