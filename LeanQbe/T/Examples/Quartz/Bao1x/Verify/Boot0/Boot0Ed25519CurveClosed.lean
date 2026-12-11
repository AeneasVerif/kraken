/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CurveProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Tier1PointsProof

/-!
# Phase-2B Zero-Assumption Curve25519 Group Operations & `FieldElement2625::{sub_assign, neg}`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CurveClosed`)

Closes ALL Curve25519 field subtraction/negation and Edwards group operation machine-code proofs
with **ZERO unproved callees**, strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`):

1. `bao1xBoot0_fe2625_neg_v2_correct` (`0x6001_0fd0`, `40`-word stack, full return-to-`ra`):
   53 prep + `fe2625_reduce` (178 steps) + `memcpy(40)` + epilogue + `ret` at `0x6001_1076`.
2. `bao1xBoot0_fe2625_sub_assign_v2_correct` (`0x6000_f556`, `44`-word stack, full return-to-`ra`):
   74 prep + `fe2625_reduce` (178 steps) + `memcpy(40)` + epilogue + `ret` at `0x6000_f62e`.
3. Zero-assumption instantiations `curveBaseContracts_concrete` (`memcpyStack = 4`,
   `subStack = 44`) and `smallOrderContracts_concrete` (`memsetStack = 1`, `asProjStack = 228`,
   `asExtStack = 232`, `ctEqStack = 64`).
4. Five zero-assumption Curve25519 group headlines directly over `Boot0Steps`:
   - `bao1xBoot0_ed_as_projective_niels_zeroAssump` (`0x6001_1180`, `252`-word stack)
   - `bao1xBoot0_proj_double_zeroAssump` (`0x6001_0e04`, `156`-word stack)
   - `bao1xBoot0_ed_is_small_order_zeroAssump` (`0x6001_1ad8`, `408`-word stack,
     exact `a0 = 1#32 ↔ edIsSmallOrder P`)
   - `bao1xBoot0_ed_add_niels_zeroAssump` (`0x6001_0c24`, `320`-word stack)
   - `bao1xBoot0_ed_sub_niels_zeroAssump` (`0x6001_16ee`, `320`-word stack)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

public section

local instance : Std.Associative (fun P Q : Mem 32 → Prop => P ⋆ Q) :=
  ⟨Std.ExtHashMap.sep_assoc⟩

local instance : Std.Commutative (fun P Q : Mem 32 → Prop => P ⋆ Q) :=
  ⟨Std.ExtHashMap.sep_comm⟩

/-! ## 1. Shared Helpers (`byteRegionV2_exists_word`, `16p` Algebra, Tight-Bound Bridge) -/

/-- General converse of `wordRegionV2_exists_byte`: any `4 * nWords`-byte region equals
a `nWords`-word region (packs every 4 consecutive LE bytes via `Int.toBytes_bmod_ofBytes`). -/
theorem byteRegionV2_exists_word (base : BitVec 32) (nWords : Nat) (bs : Nat → UInt8) :
    ∃ w : Nat → BitVec 32,
      (CryptoRegionV2.byte base (4 * nWords) bs).asSep =
      (CryptoRegionV2.word base nWords w).asSep := by
  let w : Nat → BitVec 32 := fun i =>
    BitVec.ofInt 32 (Int.ofBytes [bs (4 * i), bs (4 * i + 1), bs (4 * i + 2), bs (4 * i + 3)])
  have h4 : ∀ i : Nat, Int.toBytes 4 (w i).toInt =
      [bs (4 * i), bs (4 * i + 1), bs (4 * i + 2), bs (4 * i + 3)] := fun i => by
    dsimp only [w]; rw [BitVec.toInt_ofInt]; exact Int.toBytes_bmod_ofBytes 4 _ rfl
  have hList : ∀ n, (List.range (4 * n)).map bs =
      (List.range n).flatMap (fun i => Int.toBytes 4 (w i).toInt) := by
    intro n; induction n with
    | zero => rfl
    | succ m ih =>
      rw [show 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 by omega,
          List.range_succ, List.range_succ, List.range_succ, List.range_succ,
          List.map_append, List.map_append, List.map_append, List.map_append,
          List.range_succ, List.flatMap_append, ih, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, h4 m]
      simp only [List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
  refine ⟨w, ?_⟩
  unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes CryptoRegionV2.base; dsimp only
  rw [hList nWords]

theorem fe2625TightBound_to_bnd26 {w : Nat → BitVec 32}
    (hT : Fe2625TightBound (fun i => w i.val)) : Fe2625Bnd (2 ^ 26) w := by
  intro i hi; have h := hT ⟨i, hi⟩; dsimp only at h
  by_cases he : i % 2 = 0
  · rw [ite_eq_left he] at h; exact h
  · rw [ite_eq_right he] at h; omega

private def p16LimbC : Fin 10 → BitVec 32
  | ⟨0, _⟩ => 0x3ffffed0#32 | ⟨1, _⟩ => 0x1ffffff0#32 | ⟨2, _⟩ => 0x3ffffff0#32
  | ⟨3, _⟩ => 0x1ffffff0#32 | ⟨4, _⟩ => 0x3ffffff0#32 | ⟨5, _⟩ => 0x1ffffff0#32
  | ⟨6, _⟩ => 0x3ffffff0#32 | ⟨7, _⟩ => 0x1ffffff0#32 | ⟨8, _⟩ => 0x3ffffff0#32
  | ⟨9, _⟩ => 0x1ffffff0#32

private theorem fe2625Val_p16LimbC : fe2625Val p16LimbC = 16 * p25519 :=
  beq_iff_eq.mp (by decide)

private theorem p25519_pos_c : 0 < p25519 := by decide

private theorem sum10_pair_c (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Nat) :
    (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9) +
    (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9) =
    (a0 + b0) + (a1 + b1) + (a2 + b2) + (a3 + b3) + (a4 + b4) +
    (a5 + b5) + (a6 + b6) + (a7 + b7) + (a8 + b8) + (a9 + b9) := by ac_rfl

private theorem u64Lo_zext32_c (x : BitVec 32) : u64Lo (x.zeroExtend 64) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change ((x.setWidth 64).extractLsb' 0 32).getLsbD i = x.getLsbD i
  simp [hi, show i < 64 by omega]

private theorem u64Hi_zext32_c (x : BitVec 32) : u64Hi (x.zeroExtend 64) = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change ((x.setWidth 64).extractLsb' 32 32).getLsbD i = (0#32).getLsbD i
  simp [hi]

private theorem zext64_toNat_c (x : BitVec 32) : (x.zeroExtend 64).toNat = x.toNat := by
  change (x.setWidth 64).toNat = x.toNat
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))

private theorem bv32_sub_toNat_c (a b : BitVec 32) (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  rw [BitVec.toNat_sub]; have ha := a.isLt; have hb := b.isLt
  have h1 : 2 ^ 32 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 32 := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem fe2625_neg_alg_c (a : Fin 10 → BitVec 32)
    (hBnd : ∀ i : Fin 10, (a i).toNat < 2 ^ 27) :
    let L : Fin 10 → BitVec 64 := fun i => (p16LimbC i - a i).zeroExtend 64
    (∀ i : Fin 10, (L i).toNat < 2 ^ 63) ∧
    fe2625Val64 L % p25519 = feNeg (fe2625Val a) := by
  intro L
  have hLe : ∀ i : Fin 10, (a i).toNat ≤ (p16LimbC i).toNat := by
    intro ⟨k, hk⟩; have hb := hBnd ⟨k, hk⟩
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      dsimp only [p16LimbC]; rw [BitVec.toNat_ofNat]; omega
  have hSub : ∀ i : Fin 10, (L i).toNat = (p16LimbC i).toNat - (a i).toNat := by
    intro i; dsimp only [L]; rw [zext64_toNat_c, bv32_sub_toNat_c _ _ (hLe i)]
  refine ⟨fun i => by rw [hSub i]; have := (p16LimbC i).isLt; omega, ?_⟩
  have hAdd : fe2625Val64 L + fe2625Val a = 16 * p25519 := by
    rw [← fe2625Val_p16LimbC]; unfold fe2625Val64 fe2625Val
    have hT : ∀ (x y s : Nat), y ≤ x → (x - y) * s + y * s = x * s := fun x y s hy => by
      rw [← Nat.add_mul, Nat.sub_add_cancel hy]
    rw [hSub ⟨0, by decide⟩, hSub ⟨1, by decide⟩, hSub ⟨2, by decide⟩, hSub ⟨3, by decide⟩,
        hSub ⟨4, by decide⟩, hSub ⟨5, by decide⟩, hSub ⟨6, by decide⟩, hSub ⟨7, by decide⟩,
        hSub ⟨8, by decide⟩, hSub ⟨9, by decide⟩, sum10_pair_c,
        Nat.sub_add_cancel (hLe ⟨0, by decide⟩),
        hT _ _ (2 ^ 26) (hLe ⟨1, by decide⟩), hT _ _ (2 ^ 51) (hLe ⟨2, by decide⟩),
        hT _ _ (2 ^ 77) (hLe ⟨3, by decide⟩), hT _ _ (2 ^ 102) (hLe ⟨4, by decide⟩),
        hT _ _ (2 ^ 128) (hLe ⟨5, by decide⟩), hT _ _ (2 ^ 153) (hLe ⟨6, by decide⟩),
        hT _ _ (2 ^ 179) (hLe ⟨7, by decide⟩), hT _ _ (2 ^ 204) (hLe ⟨8, by decide⟩),
        hT _ _ (2 ^ 230) (hLe ⟨9, by decide⟩)]
  unfold feNeg
  have hMod : ∀ (p x y : Nat), 0 < p → y + x = 16 * p → y % p = (p - x % p) % p := by
    intro p x y hp hEq
    have h1 : (y % p + x % p) % p = 0 := by rw [← Nat.add_mod, hEq, Nat.mul_mod_left]
    have hy := Nat.mod_lt y hp; have hx := Nat.mod_lt x hp
    by_cases hlt : y % p + x % p < p
    · rw [Nat.mod_eq_of_lt hlt] at h1
      have hy0 : y % p = 0 := by omega
      have hx0 : x % p = 0 := by omega
      rw [hy0, hx0, Nat.sub_zero, Nat.mod_self]
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      rw [show p - x % p = y % p by omega, Nat.mod_eq_of_lt hy]
  exact hMod p25519 (fe2625Val a) (fe2625Val64 L) p25519_pos_c hAdd

private theorem fe2625_sub_alg_c (a b : Fin 10 → BitVec 32)
    (hA : ∀ i : Fin 10, (a i).toNat < 2 ^ 27) (hB : ∀ i : Fin 10, (b i).toNat < 2 ^ 27) :
    let L : Fin 10 → BitVec 64 := fun i => (a i + p16LimbC i - b i).zeroExtend 64
    (∀ i : Fin 10, (L i).toNat < 2 ^ 63) ∧
    fe2625Val64 L % p25519 = feSub (fe2625Val a) (fe2625Val b) := by
  intro L
  have hLe : ∀ i : Fin 10, (b i).toNat ≤ (p16LimbC i).toNat := by
    intro ⟨k, hk⟩; have hb := hB ⟨k, hk⟩
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      dsimp only [p16LimbC]; rw [BitVec.toNat_ofNat]; omega
  have hNoOv : ∀ i : Fin 10, (a i).toNat + (p16LimbC i).toNat < 2 ^ 32 := by
    intro ⟨k, hk⟩; have ha := hA ⟨k, hk⟩
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      dsimp only [p16LimbC]; rw [BitVec.toNat_ofNat]; omega
  have hSub : ∀ i : Fin 10, (L i).toNat = (a i).toNat + (p16LimbC i).toNat - (b i).toNat := by
    intro i; dsimp only [L]
    have hAdd : (a i + p16LimbC i).toNat = (a i).toNat + (p16LimbC i).toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (hNoOv i)]
    rw [zext64_toNat_c, bv32_sub_toNat_c _ _ (by rw [hAdd]; have := hLe i; omega), hAdd]
  refine ⟨fun i => by rw [hSub i]; have := hNoOv i; omega, ?_⟩
  have hAdd : fe2625Val64 L + fe2625Val b = fe2625Val a + 16 * p25519 := by
    rw [← fe2625Val_p16LimbC]; unfold fe2625Val64 fe2625Val
    have hT : ∀ (x y z s : Nat), z ≤ y → (x + y - z) * s + z * s = x * s + y * s :=
      fun x y z s hz => by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), Nat.add_mul]
    rw [hSub ⟨0, by decide⟩, hSub ⟨1, by decide⟩, hSub ⟨2, by decide⟩, hSub ⟨3, by decide⟩,
        hSub ⟨4, by decide⟩, hSub ⟨5, by decide⟩, hSub ⟨6, by decide⟩, hSub ⟨7, by decide⟩,
        hSub ⟨8, by decide⟩, hSub ⟨9, by decide⟩, sum10_pair_c,
        Nat.sub_add_cancel (by have := hLe ⟨0, by decide⟩; omega : (b ⟨0, by decide⟩).toNat ≤ _),
        hT _ _ _ (2 ^ 26) (hLe ⟨1, by decide⟩), hT _ _ _ (2 ^ 51) (hLe ⟨2, by decide⟩),
        hT _ _ _ (2 ^ 77) (hLe ⟨3, by decide⟩), hT _ _ _ (2 ^ 102) (hLe ⟨4, by decide⟩),
        hT _ _ _ (2 ^ 128) (hLe ⟨5, by decide⟩), hT _ _ _ (2 ^ 153) (hLe ⟨6, by decide⟩),
        hT _ _ _ (2 ^ 179) (hLe ⟨7, by decide⟩), hT _ _ _ (2 ^ 204) (hLe ⟨8, by decide⟩),
        hT _ _ _ (2 ^ 230) (hLe ⟨9, by decide⟩), ← sum10_pair_c]
  unfold feSub
  have hMod : ∀ (p x y z : Nat), 0 < p → z + y = x + 16 * p → z % p = (x + p - y % p) % p := by
    intro p x y z hp hEq
    have h1 : (z + y) % p = (x + 16 * p) % p := congrArg (· % p) hEq
    rw [Nat.add_mul_mod_self_right] at h1
    have h2 : (z % p + y % p) % p = x % p := by rw [← Nat.add_mod]; exact h1
    have hz := Nat.mod_lt z hp; have hy := Nat.mod_lt y hp; have hx := Nat.mod_lt x hp
    have hRedX : (x + p - y % p) % p = (x % p + p - y % p) % p := by
      rw [Nat.add_sub_assoc (Nat.le_of_lt hy), Nat.add_sub_assoc (Nat.le_of_lt hy),
          Nat.add_mod x (p - y % p), Nat.add_mod (x % p) (p - y % p), Nat.mod_mod]
    rw [hRedX]
    by_cases hlt : z % p + y % p < p
    · rw [Nat.mod_eq_of_lt hlt] at h2
      rw [show x % p + p - y % p = z % p + 1 * p by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hz]
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2
      rw [show x % p + p - y % p = z % p by omega, Nat.mod_eq_of_lt hz]
  exact hMod p25519 (fe2625Val a) (fe2625Val b) (fe2625Val64 L) p25519_pos_c hAdd

/-! ## 2. Verified Traces for `FieldElement2625::{neg, sub_assign}` -/

private noncomputable def tr_neg_prep : List (BitVec 32 × Nat × Operation) := [
  (0x60010fd0#32, 2, .ADDI .sp .sp (.int64 (-128))),
  (0x60010fd2#32, 2, .SW .ra ⟨.sp, (.int64 124)⟩),
  (0x60010fd4#32, 2, .SW .s0 ⟨.sp, (.int64 120)⟩), (0x60010fd6#32, 2, .ADD .s0 .x0 .a0),
  (0x60010fd8#32, 4, .LUI .a6 (.int64 0x40000)), (0x60010fdc#32, 4, .LW .t0 ⟨.a0, (.int64 0)⟩),
  (0x60010fe0#32, 4, .LW .a7 ⟨.a0, (.int64 4)⟩), (0x60010fe4#32, 4, .LW .t3 ⟨.a0, (.int64 8)⟩),
  (0x60010fe8#32, 4, .LW .t1 ⟨.a0, (.int64 12)⟩), (0x60010fec#32, 2, .LW .a5 ⟨.a0, (.int64 16)⟩),
  (0x60010fee#32, 4, .LW .t2 ⟨.a0, (.int64 20)⟩), (0x60010ff2#32, 2, .LW .a2 ⟨.a0, (.int64 24)⟩),
  (0x60010ff4#32, 2, .LW .a1 ⟨.a0, (.int64 28)⟩), (0x60010ff6#32, 2, .LW .a4 ⟨.a0, (.int64 32)⟩),
  (0x60010ff8#32, 2, .LW .a0 ⟨.a0, (.int64 36)⟩),
  (0x60010ffa#32, 2, .ADDI .a6 .a6 (.int64 (-16))), (0x60010ffc#32, 4, .SUB .a3 .a6 .t0),
  (0x60011000#32, 4, .SUB .t0 .a6 .t3), (0x60011004#32, 4, .SUB .t4 .a6 .a5),
  (0x60011008#32, 4, .SUB .t3 .a6 .a2), (0x6001100c#32, 4, .SUB .a6 .a6 .a4),
  (0x60011010#32, 4, .LUI .a4 (.int64 0x20000)), (0x60011014#32, 2, .ADDI .a4 .a4 (.int64 (-16))),
  (0x60011016#32, 4, .SUB .a7 .a4 .a7), (0x6001101a#32, 4, .SUB .a2 .a4 .t1),
  (0x6001101e#32, 4, .SUB .a5 .a4 .t2), (0x60011022#32, 4, .SUB .a1 .a4 .a1),
  (0x60011026#32, 2, .SUB .a4 .a4 .a0), (0x60011028#32, 4, .ADDI .a0 .a3 (.int64 (-288))),
  (0x6001102c#32, 2, .SW .t0 ⟨.sp, (.int64 16)⟩), (0x6001102e#32, 2, .SW .x0 ⟨.sp, (.int64 20)⟩),
  (0x60011030#32, 2, .SW .a2 ⟨.sp, (.int64 24)⟩), (0x60011032#32, 2, .SW .x0 ⟨.sp, (.int64 28)⟩),
  (0x60011034#32, 2, .SW .t4 ⟨.sp, (.int64 32)⟩), (0x60011036#32, 2, .SW .x0 ⟨.sp, (.int64 36)⟩),
  (0x60011038#32, 2, .SW .a5 ⟨.sp, (.int64 40)⟩), (0x6001103a#32, 2, .SW .x0 ⟨.sp, (.int64 44)⟩),
  (0x6001103c#32, 2, .SW .t3 ⟨.sp, (.int64 48)⟩), (0x6001103e#32, 2, .SW .x0 ⟨.sp, (.int64 52)⟩),
  (0x60011040#32, 2, .SW .a1 ⟨.sp, (.int64 56)⟩), (0x60011042#32, 2, .SW .x0 ⟨.sp, (.int64 60)⟩),
  (0x60011044#32, 2, .SW .a0 ⟨.sp, (.int64 0)⟩), (0x60011046#32, 2, .SW .x0 ⟨.sp, (.int64 4)⟩),
  (0x60011048#32, 2, .SW .a7 ⟨.sp, (.int64 8)⟩), (0x6001104a#32, 2, .SW .x0 ⟨.sp, (.int64 12)⟩),
  (0x6001104c#32, 2, .SW .a6 ⟨.sp, (.int64 64)⟩), (0x6001104e#32, 2, .SW .x0 ⟨.sp, (.int64 68)⟩),
  (0x60011050#32, 2, .SW .a4 ⟨.sp, (.int64 72)⟩), (0x60011052#32, 2, .SW .x0 ⟨.sp, (.int64 76)⟩),
  (0x60011054#32, 2, .ADDI .a0 .sp (.int64 80)), (0x60011056#32, 2, .ADD .a1 .x0 .sp),
  (0x60011058#32, 4, .AUIPC .ra (.int64 0xffffe)), (0x6001105c#32, 4, .JALR .ra .ra (.int64 718))
]
private noncomputable def tr_neg_epil1 : List (BitVec 32 × Nat × Operation) := [
  (0x60011060#32, 2, .ADDI .a1 .sp (.int64 80)), (0x60011062#32, 4, .ADDI .a2 .x0 (.int64 40)),
  (0x60011066#32, 2, .ADD .a0 .x0 .s0), (0x60011068#32, 4, .AUIPC .ra (.int64 3)),
  (0x6001106c#32, 4, .JALR .ra .ra (.int64 (-628)))
]
private noncomputable def tr_neg_epil2 : List (BitVec 32 × Nat × Operation) := [
  (0x60011070#32, 2, .LW .ra ⟨.sp, (.int64 124)⟩), (0x60011072#32, 2, .LW .s0 ⟨.sp, (.int64 120)⟩),
  (0x60011074#32, 2, .ADDI .sp .sp (.int64 128))
]

private noncomputable def tr_sub_prep : List (BitVec 32 × Nat × Operation) := [
  (0x6000f556#32, 2, .ADDI .sp .sp (.int64 (-144))),
  (0x6000f558#32, 2, .SW .ra ⟨.sp, (.int64 140)⟩),
  (0x6000f55a#32, 2, .SW .s0 ⟨.sp, (.int64 136)⟩),
  (0x6000f55c#32, 2, .SW .s1 ⟨.sp, (.int64 132)⟩), (0x6000f55e#32, 2, .ADD .s0 .x0 .a0),
  (0x6000f560#32, 4, .LUI .a6 (.int64 0x40000)), (0x6000f564#32, 4, .LUI .a7 (.int64 0x20000)),
  (0x6000f568#32, 4, .LW .t0 ⟨.a0, (.int64 0)⟩), (0x6000f56c#32, 4, .LW .t1 ⟨.a0, (.int64 4)⟩),
  (0x6000f570#32, 4, .LW .t2 ⟨.a0, (.int64 8)⟩), (0x6000f574#32, 4, .LW .t3 ⟨.a0, (.int64 12)⟩),
  (0x6000f578#32, 4, .LW .t4 ⟨.a0, (.int64 16)⟩), (0x6000f57c#32, 2, .LW .a3 ⟨.a0, (.int64 20)⟩),
  (0x6000f57e#32, 2, .LW .a4 ⟨.a0, (.int64 24)⟩), (0x6000f580#32, 2, .LW .a5 ⟨.a0, (.int64 28)⟩),
  (0x6000f582#32, 2, .LW .a0 ⟨.a0, (.int64 32)⟩), (0x6000f584#32, 2, .LW .a2 ⟨.s0, (.int64 36)⟩),
  (0x6000f586#32, 2, .ADDI .a6 .a6 (.int64 (-16))),
  (0x6000f588#32, 2, .ADDI .a7 .a7 (.int64 (-16))), (0x6000f58a#32, 2, .ADD .t0 .t0 .a6),
  (0x6000f58c#32, 2, .ADD .t1 .t1 .a7), (0x6000f58e#32, 2, .ADD .t2 .t2 .a6),
  (0x6000f590#32, 2, .ADD .t3 .t3 .a7), (0x6000f592#32, 2, .ADD .t4 .t4 .a6),
  (0x6000f594#32, 4, .ADD .s1 .a3 .a7), (0x6000f598#32, 4, .ADD .t5 .a4 .a6),
  (0x6000f59c#32, 4, .ADD .t6 .a5 .a7), (0x6000f5a0#32, 2, .ADD .a6 .a6 .a0),
  (0x6000f5a2#32, 2, .ADD .a7 .a7 .a2), (0x6000f5a4#32, 2, .LW .a0 ⟨.a1, (.int64 0)⟩),
  (0x6000f5a6#32, 2, .LW .a2 ⟨.a1, (.int64 4)⟩), (0x6000f5a8#32, 2, .LW .a4 ⟨.a1, (.int64 8)⟩),
  (0x6000f5aa#32, 2, .LW .a5 ⟨.a1, (.int64 12)⟩), (0x6000f5ac#32, 4, .SUB .a0 .t0 .a0),
  (0x6000f5b0#32, 4, .SUB .t0 .t1 .a2), (0x6000f5b4#32, 4, .SUB .t2 .t2 .a4),
  (0x6000f5b8#32, 4, .SUB .t1 .t3 .a5), (0x6000f5bc#32, 2, .LW .a2 ⟨.a1, (.int64 16)⟩),
  (0x6000f5be#32, 2, .LW .a5 ⟨.a1, (.int64 20)⟩), (0x6000f5c0#32, 2, .LW .a4 ⟨.a1, (.int64 24)⟩),
  (0x6000f5c2#32, 2, .LW .a3 ⟨.a1, (.int64 28)⟩), (0x6000f5c4#32, 4, .SUB .a2 .t4 .a2),
  (0x6000f5c8#32, 2, .SUB .s1 .s1 .a5), (0x6000f5ca#32, 2, .LW .a5 ⟨.a1, (.int64 32)⟩),
  (0x6000f5cc#32, 2, .LW .a1 ⟨.a1, (.int64 36)⟩), (0x6000f5ce#32, 4, .SUB .a4 .t5 .a4),
  (0x6000f5d2#32, 4, .SUB .a3 .t6 .a3), (0x6000f5d6#32, 4, .SUB .a5 .a6 .a5),
  (0x6000f5da#32, 4, .SUB .a1 .a7 .a1), (0x6000f5de#32, 4, .ADDI .a0 .a0 (.int64 (-288))),
  (0x6000f5e2#32, 2, .SW .t2 ⟨.sp, (.int64 64)⟩), (0x6000f5e4#32, 2, .SW .x0 ⟨.sp, (.int64 68)⟩),
  (0x6000f5e6#32, 2, .SW .t1 ⟨.sp, (.int64 72)⟩), (0x6000f5e8#32, 2, .SW .x0 ⟨.sp, (.int64 76)⟩),
  (0x6000f5ea#32, 2, .SW .a2 ⟨.sp, (.int64 80)⟩), (0x6000f5ec#32, 2, .SW .x0 ⟨.sp, (.int64 84)⟩),
  (0x6000f5ee#32, 2, .SW .s1 ⟨.sp, (.int64 88)⟩), (0x6000f5f0#32, 2, .SW .x0 ⟨.sp, (.int64 92)⟩),
  (0x6000f5f2#32, 2, .SW .a4 ⟨.sp, (.int64 96)⟩), (0x6000f5f4#32, 2, .SW .x0 ⟨.sp, (.int64 100)⟩),
  (0x6000f5f6#32, 2, .SW .a3 ⟨.sp, (.int64 104)⟩),
  (0x6000f5f8#32, 2, .SW .x0 ⟨.sp, (.int64 108)⟩), (0x6000f5fa#32, 2, .SW .a0 ⟨.sp, (.int64 48)⟩),
  (0x6000f5fc#32, 2, .SW .x0 ⟨.sp, (.int64 52)⟩), (0x6000f5fe#32, 2, .SW .t0 ⟨.sp, (.int64 56)⟩),
  (0x6000f600#32, 2, .SW .x0 ⟨.sp, (.int64 60)⟩), (0x6000f602#32, 2, .SW .a5 ⟨.sp, (.int64 112)⟩),
  (0x6000f604#32, 2, .SW .x0 ⟨.sp, (.int64 116)⟩),
  (0x6000f606#32, 2, .SW .a1 ⟨.sp, (.int64 120)⟩),
  (0x6000f608#32, 2, .SW .x0 ⟨.sp, (.int64 124)⟩), (0x6000f60a#32, 2, .ADDI .a0 .sp (.int64 8)),
  (0x6000f60c#32, 2, .ADDI .a1 .sp (.int64 48)), (0x6000f60e#32, 4, .AUIPC .ra (.int64 0x0)),
  (0x6000f612#32, 4, .JALR .ra .ra (.int64 (-744)))
]
private noncomputable def tr_sub_epil1 : List (BitVec 32 × Nat × Operation) := [
  (0x6000f616#32, 2, .ADDI .a1 .sp (.int64 8)), (0x6000f618#32, 4, .ADDI .a2 .x0 (.int64 40)),
  (0x6000f61c#32, 2, .ADD .a0 .x0 .s0), (0x6000f61e#32, 4, .AUIPC .ra (.int64 4)),
  (0x6000f622#32, 4, .JALR .ra .ra (.int64 2006))
]
private noncomputable def tr_sub_epil2 : List (BitVec 32 × Nat × Operation) := [
  (0x6000f626#32, 2, .LW .ra ⟨.sp, (.int64 140)⟩), (0x6000f628#32, 2, .LW .s0 ⟨.sp, (.int64 136)⟩),
  (0x6000f62a#32, 2, .LW .s1 ⟨.sp, (.int64 132)⟩), (0x6000f62c#32, 2, .ADDI .sp .sp (.int64 144))
]

private theorem chk_neg_sub_all :
    boot0CheckTrace tr_neg_prep ∧ boot0CheckTrace tr_neg_epil1 ∧ boot0CheckTrace tr_neg_epil2 ∧
    boot0FetchDecode 0x6001_1076#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) ∧
    boot0CheckTrace tr_sub_prep ∧ boot0CheckTrace tr_sub_epil1 ∧ boot0CheckTrace tr_sub_epil2 ∧
    boot0FetchDecode 0x6000_f62e#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

/-! ## 3. Full Return-to-`ra` V2 Proofs of `FieldElement2625::{neg, sub_assign}` -/

/-- **Full Framed Machine-Code Proof of `FieldElement2625::neg` (`0x6001_0fd0..0x6001_1076`):**
Executes 53 prep + `fe2625_reduce` (178 steps) + `memcpy(40)` + 3 epilogue + `ret` directly
over `Boot0Steps` on `bao1x-boot0.img`, returning to `ra` with restored `sp`, all 12 callee-saved
registers, `< 2^26` limbs, and `feVal outW % p25519 = feNeg (feVal aW)`. -/
theorem bao1xBoot0_fe2625_neg_v2_correct (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pA : BitVec 32) (stackW aW : Nat → BitVec 32) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_FE2625_NEG)
    (hSp : st.mach.data.regs.get .sp = spBase + 160#32)
    (hA0 : st.mach.data.regs.get .a0 = pA)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hVSp : WordNoWrap spBase 40) (hVA : WordNoWrap pA 10)
    (hBA : Fe2625Bnd (2 ^ 27) aW)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 40 stackW).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆ frame) :
    ∃ (k : Nat) (st' : MmioState 32) (stackW' outW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 160#32 ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 40 stackW').asSep ⋆
        (CryptoRegionV2.word pA 10 outW).asSep ⋆ frame) ∧
      feVal outW % p25519 = feNeg (feVal aW) ∧ Fe2625Bnd (2 ^ 26) outW := by
  obtain ⟨hcP, hcE1, hcE2, hcRet, _, _, _, _⟩ := chk_neg_sub_all
  let rf0 := st.mach.data.regs; let spF : BitVec 32 := spBase + 32#32
  have hSpF : spF + 128#32 = spBase + 160#32 := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
  have hV8 : WordNoWrap spBase 8 := ⟨hVSp.1, by have := hVSp.2; omega⟩
  have hVF : WordNoWrap spF 32 :=
    wordNoWrap_offset (off := 8) (m := 32) hVSp (by decide) (by decide)
  have hV20 : WordNoWrap spF 20 := ⟨hVF.1, by have := hVF.2; omega⟩
  have hVOut : WordNoWrap (spF + 80#32) 10 :=
    wordNoWrap_offset (off := 20) (m := 10) hVF (by decide) (by decide)
  have hVSv : WordNoWrap (spF + 120#32) 2 :=
    wordNoWrap_offset (off := 30) (m := 2) hVF (by decide) (by decide)
  have hV4b : WordNoWrap (spBase + 16#32) 4 :=
    wordNoWrap_offset (off := 4) (m := 4) hV8 (by decide) (by decide)
  let stkF : Nat → BitVec 32 := fun i => stackW (8 + i)
  let fr0 : Mem 32 → Prop := (CryptoRegionV2.word spBase 8 stackW).asSep ⋆ frame
  have hM0 : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spF 32 stkF).asSep ⋆ (CryptoRegionV2.word pA 10 aW).asSep ⋆ fr0 := by
    rw [wordRegionV2_split_at spBase 8 32 stackW (by decide)] at hMem
    exact sep_ac (by dsimp only [fr0, spF, stkF]; ac_rfl) hMem
  let cEv : BitVec 32 :=
    ((0x40000 : Int64).toBitVec.setWidth 32 <<< 12) + ((-16 : Int64).toBitVec.setWidth 32)
  let cOd : BitVec 32 :=
    ((0x20000 : Int64).toBitVec.setWidth 32 <<< 12) + ((-16 : Int64).toBitVec.setWidth 32)
  let m0 : CryptoMemV2 := ⟨.word spF 32 stkF, .word pA 10 aW, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 rf0 [(.sp, .ptr 0 spF 128#32), (.a0, .ptr 1 pA 0#32), (.ra, .val ra)]
  let sum1 (cs : CryptoSymStateV2) := match cs with
    | ⟨pc, regs, ⟨r0, r1, r2, r3, r4, r5⟩⟩ =>
      let sw := match r0 with | .word _ _ w => w | _ => stkF
      (pc, (regs.get .sp).eval, (regs.get .a0).eval, (regs.get .a1).eval, (regs.get .ra).eval,
       cal12OfSym regs, (r0.base, r0.size, match r0 with | .word _ _ _ => true | _ => false),
       r1, r2, r3, r4, r5, (List.range 20).map sw, sw 30, sw 31)
  obtain ⟨⟨_, _, ⟨r0_1, r1_1, r2_1, r3_1, r4_1, r5_1⟩⟩, st1, hB1, hL1, ⟨hPc1, hR1, hM1⟩, hCk1⟩ :=
    cryptoSymTraceV2_checkpoint env tr_neg_prep hcP ⟨PC_FE2625_NEG, r0, m0⟩ fr0 st sum1
      (PC_FE2625_REDUCE, spF + 0#32, spF + 80#32, spF + 0#32, 0x6001_1060#32,
       { cal12OfRf rf0 with s0 := pA + 0#32 }, (spF, 128, true),
       .word pA 10 aW, .empty, .empty, .empty, .empty,
       [(cEv - aW 0) + (-288 : Int64).toBitVec.setWidth 32, 0#32, cOd - aW 1, 0#32,
        cEv - aW 2, 0#32, cOd - aW 3, 0#32, cEv - aW 4, 0#32, cOd - aW 5, 0#32,
        cEv - aW 6, 0#32, cOd - aW 7, 0#32, cEv - aW 8, 0#32, cOd - aW 9, 0#32],
       rf0.X8, ra)
      ⟨hPc, by
        apply mkCryptoRegsV2_agrees; intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨by simp, hSp.trans hSpF.symm, rfl⟩
        · exact ⟨by simp, by simpa [RVal.eval] using hA0, rfl⟩
        · exact ⟨by simp, hRa, trivial⟩,
        cryptoMemV2_mk2_matches hVF.toValid hVA.toValid hM0⟩ rfl
  dsimp only [sum1] at hCk1
  cases r0_1 with
  | empty | wordTree _ _ _ _ | byte _ _ _ | rodata _ _ =>
    have hBad := congrArg (fun x => x.2.2.2.2.2.2.1.2.2) hCk1; cases hBad
  | word b1 n1 stk1 =>
    have hb1 : b1 = spF := congrArg (fun x => x.2.2.2.2.2.2.1.1) hCk1
    have hn1 : 4 * n1 = 128 := congrArg (fun x => x.2.2.2.2.2.2.1.2.1) hCk1
    subst b1; have hn1' : n1 = 32 := by omega
    subst hn1'
    have hr1 : r1_1 = .word pA 10 aW := congrArg (fun x => x.2.2.2.2.2.2.2.1) hCk1
    have hr2 : r2_1 = .empty := congrArg (fun x => x.2.2.2.2.2.2.2.2.1) hCk1
    have hr3 : r3_1 = .empty := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.1) hCk1
    have hr4 : r4_1 = .empty := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.1) hCk1
    have hr5 : r5_1 = .empty := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2.1) hCk1
    have hLimbs := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2.2.1) hCk1
    have hSv0 : stk1 30 = rf0.X8 := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hCk1
    have hSv1 : stk1 31 = ra := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2.2.2.2) hCk1
    rw [hr1, hr2, hr3, hr4, hr5] at hM1
    have hSep1 := (cryptoMemV2_mk2_unmatch hM1).2.2
    let svW : Nat → BitVec 32 := fun i => stk1 (30 + i)
    have hSplit1 : (CryptoRegionV2.word spF 32 stk1).asSep =
        (CryptoRegionV2.word spF 20 stk1).asSep ⋆
        (CryptoRegionV2.word (spF + 80#32) 10 (fun i => stk1 (20 + i))).asSep ⋆
        (CryptoRegionV2.word (spF + 120#32) 2 svW).asSep := by
      rw [wordRegionV2_split_at spF 20 12 stk1 (by decide),
          wordRegionV2_split_at (spF + BitVec.ofNat 32 (4 * 20)) 10 2 (fun i => stk1 (20 + i))
            (by decide),
          show BitVec.ofNat 32 (4 * 20) = 80#32 from rfl,
          show spF + 80#32 + BitVec.ofNat 32 (4 * 10) = spF + 120#32 by rw [BitVec.add_assoc]; rfl,
          show (fun i => stk1 (20 + (10 + i))) = svW from funext fun i => by
            dsimp only [svW]; congr 1; omega]
      ac_rfl
    let frRed : Mem 32 → Prop :=
      (CryptoRegionV2.word (spF + 120#32) 2 svW).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆ frame
    have hMRed : st1.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 8 stackW).asSep ⋆
        (CryptoRegionV2.word (spF + 80#32) 10 (fun i => stk1 (20 + i))).asSep ⋆
        (CryptoRegionV2.word spF 20 stk1).asSep ⋆ frRed := by
      rw [hSplit1] at hSep1; exact sep_ac (by dsimp only [fr0, frRed]; ac_rfl) hSep1
    let L : Fin 10 → BitVec 64 := fun i => (p16LimbC i - aW i.val).zeroExtend 64
    have h0Eq : ∀ x : BitVec 32, (cEv - x) + (-288 : Int64).toBitVec.setWidth 32 =
        0x3ffffed0#32 - x := fun x => by
      have hc : cEv + (-288 : Int64).toBitVec.setWidth 32 = 0x3ffffed0#32 := by
        dsimp only [cEv]; decide
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-x),
          ← BitVec.add_assoc, hc]
    have hL20 : [stk1 0, stk1 1, stk1 2, stk1 3, stk1 4, stk1 5, stk1 6, stk1 7, stk1 8, stk1 9,
                 stk1 10, stk1 11, stk1 12, stk1 13, stk1 14, stk1 15, stk1 16, stk1 17, stk1 18,
                 stk1 19] = _ := hLimbs
    simp only [List.cons.injEq, and_true] at hL20
    rcases hL20 with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16,
      e17, e18, e19⟩
    have hInLo : ∀ i : Fin 10, stk1 (2 * i.val) = u64Lo (L i) := fun ⟨k, hk⟩ => by
      dsimp only [L]; rw [u64Lo_zext32_c]
      match k with
      | 0 => exact e0.trans (h0Eq (aW 0))
      | 1 => exact e2 | 2 => exact e4 | 3 => exact e6 | 4 => exact e8
      | 5 => exact e10 | 6 => exact e12 | 7 => exact e14 | 8 => exact e16 | 9 => exact e18
    have hInHi : ∀ i : Fin 10, stk1 (2 * i.val + 1) = u64Hi (L i) := fun ⟨k, hk⟩ => by
      dsimp only [L]; rw [u64Hi_zext32_c]
      match k with
      | 0 => exact e1 | 1 => exact e3 | 2 => exact e5 | 3 => exact e7 | 4 => exact e9
      | 5 => exact e11 | 6 => exact e13 | 7 => exact e15 | 8 => exact e17 | 9 => exact e19
    obtain ⟨hLBnd, hLMod⟩ := fe2625_neg_alg_c (fun i => aW i.val) (fun i => hBA i.val i.isLt)
    have hCal1 : cal12OfRf st1.mach.data.regs = { cal12OfRf rf0 with s0 := pA } := by
      have h := (cal12_of_agrees hR1).trans (congrArg (fun x => x.2.2.2.2.2.1) hCk1)
      simpa only [BitVec.add_zero] using h
    -- 2. FieldElement2625::reduce (178 steps)
    obtain ⟨st2, redW', outW, inW', hB2, hL2, hPc2, hSp2, hCal2, hM2, hMod2, hBnd2⟩ :=
      bao1xBoot0_fe2625_reduce63_mod_p25519 env st1 frRed spBase (spF + 80#32) spF stackW
        (fun i => stk1 (20 + i)) stk1 L 0x6001_1060#32
        (hPc1.trans (congrArg pc64 (congrArg Prod.fst hCk1)))
        (((hR1 .sp).1.trans (congrArg (fun x => x.2.1) hCk1)).trans (BitVec.add_zero spF))
        ((hR1 .a0).1.trans (congrArg (fun x => x.2.2.1) hCk1))
        (((hR1 .a1).1.trans (congrArg (fun x => x.2.2.2.1) hCk1)).trans (BitVec.add_zero spF))
        ((hR1 .ra).1.trans (congrArg (fun x => x.2.2.2.2.1) hCk1)) (by decide)
        hV8.toValid hVOut.toValid hV20.toValid hInLo hInHi hLBnd hMRed
    have hCal2' : cal12OfRf st2.mach.data.regs = { cal12OfRf rf0 with s0 := pA } :=
      (cal12_eq_of_curveCalleeRegs hCal2).trans hCal1
    -- 3. Post-reduce epilogue 1 (5 register ops -> PC_MEMCPY)
    obtain ⟨⟨_, _, mem3⟩, st3, hB3, hL3, ⟨hPc3, hR3, hM3⟩, hCk3⟩ :=
      cryptoSymTraceV2_checkpoint env tr_neg_epil1 hcE1
        ⟨0x6001_1060#32, CryptoRegsV2.ofRegFile st2.mach.data.regs, mEmpV2⟩
        (fun d => d = st2.mach.data.dmem)
        st2 (fun cs => (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval,
          (cs.regs.get .a1).eval, (cs.regs.get .a2).eval, (cs.regs.get .ra).eval,
          cal12OfSym cs.regs, cs.mem))
        (PC_MEMCPY, st2.mach.data.regs.X2, 0#32 + st2.mach.data.regs.X8,
         st2.mach.data.regs.X2 + 80#32, 40#32, 0x6001_1070#32,
         cal12OfRf st2.mach.data.regs, mEmpV2)
        ⟨hPc2, CryptoRegsV2.ofRegFile_agrees mEmpV2 _, mEmpV2_matches _⟩ rfl
    have hMem3Eq : mem3 = mEmpV2 := congrArg (fun x => x.2.2.2.2.2.2.2) hCk3; subst hMem3Eq
    have hD3 : st3.mach.data.dmem = st2.mach.data.dmem := mEmpV2_dmem_eq hM3
    have hCal3 : cal12OfRf st3.mach.data.regs = { cal12OfRf rf0 with s0 := pA } :=
      ((cal12_of_agrees hR3).trans (congrArg (fun x => x.2.2.2.2.2.2.1) hCk3)).trans hCal2'
    -- 4. memcpy(pA, spF + 80, 40) using top 4 words of redW' ([spBase+16..spBase+32))
    let frMc : Mem 32 → Prop :=
      (CryptoRegionV2.word spBase 4 redW').asSep ⋆ (CryptoRegionV2.word spF 20 inW').asSep ⋆
      (CryptoRegionV2.word (spF + 120#32) 2 svW).asSep ⋆ frame
    have hMMc : st3.mach.data.dmem =⋆
        (CryptoRegionV2.word (spBase + 16#32) 4 (fun i => redW' (4 + i))).asSep ⋆
        (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word (spF + 80#32) 10 outW).asSep ⋆
        frMc := by
      rw [hD3]; rw [wordRegionV2_split_at spBase 4 4 redW' (by decide)] at hM2
      exact sep_ac (by dsimp only [frRed, frMc]; ac_rfl) hM2
    have hSpMc : (spBase + 16#32) + 16#32 = spF := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
    obtain ⟨_, st4, mcW', hB4, hL4, hPc4, _, hSp4, hCal4, hM4⟩ :=
      bao1xBoot0_memcpy_aligned_correct env st3 frMc (spBase + 16#32) pA (spF + 80#32)
        0x6001_1070#32 10 (fun i => redW' (4 + i)) aW outW
        (hPc3.trans (congrArg pc64 (congrArg Prod.fst hCk3)))
        ((((hR3 .sp).1.trans (congrArg (fun x => x.2.1) hCk3)).trans hSp2).trans hSpMc.symm)
        (((hR3 .a0).1.trans (congrArg (fun x => x.2.2.1) hCk3)).trans (by
          rw [show st2.mach.data.regs.X8 = pA from congrArg CurveCal12.s0 hCal2', BitVec.zero_add]))
        (((hR3 .a1).1.trans (congrArg (fun x => x.2.2.2.1) hCk3)).trans (by
          rw [show st2.mach.data.regs.X2 = spF from hSp2]))
        ((hR3 .a2).1.trans (congrArg (fun x => x.2.2.2.2.1) hCk3))
        ((hR3 .ra).1.trans (congrArg (fun x => x.2.2.2.2.2.1) hCk3)) (by decide) (by decide)
        hV4b.1 hV4b.2 hVA.1 hVA.2 hVOut.1 hVOut.2 hMMc
    have hCal4' : cal12OfRf st4.mach.data.regs = { cal12OfRf rf0 with s0 := pA } :=
      (cal12_eq_of_curveCalleeRegs hCal4).trans hCal3
    -- 5. Post-memcpy epilogue 2 (3 insns) + ret at 0x6001_1076
    let frE2 : Mem 32 → Prop :=
      (CryptoRegionV2.word spBase 4 redW').asSep ⋆
      (CryptoRegionV2.word (spBase + 16#32) 4 mcW').asSep ⋆
      (CryptoRegionV2.word spF 20 inW').asSep ⋆ (CryptoRegionV2.word (spF + 80#32) 10 outW).asSep ⋆
      (CryptoRegionV2.word pA 10 outW).asSep ⋆ frame
    let m5 : CryptoMemV2 := ⟨.word (spF + 120#32) 2 svW, .empty, .empty, .empty, .empty, .empty⟩
    have hSp5Back : (spF + 120#32) + (-120#32) = spF := by rw [BitVec.add_assoc]; simp
    obtain ⟨⟨_, _, mem5⟩, st5, hB5, hL5, ⟨hPc5, hR5, hM5⟩, hCk5⟩ :=
      cryptoSymTraceV2_checkpoint env tr_neg_epil2 hcE2
        ⟨0x6001_1070#32, mkCryptoRegsV2 st4.mach.data.regs
          [(.sp, .ptr 0 (spF + 120#32) (-120#32))], m5⟩ frE2 st4
        (fun cs => (cs.mem, cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .ra).eval,
          cal12OfSym cs.regs))
        (m5, 0x6001_1076#32, (spF + 120#32) + 8#32, svW 1,
         { cal12OfRf st4.mach.data.regs with s0 := svW 0 })
        ⟨hPc4, by
          apply mkCryptoRegsV2_agrees; intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
          exact ⟨by simp, (hSp4.trans hSpMc).trans hSp5Back.symm, rfl⟩,
          cryptoMemV2_mk1_matches hVSv.toValid (sep_ac (by dsimp only [frMc, frE2]; ac_rfl) hM4)⟩
        rfl
    have hMem5Eq : mem5 = m5 := congrArg Prod.fst hCk5; subst hMem5Eq
    obtain ⟨st6, hRet, hL6, hPc6, hR6, hD6⟩ := boot0Step_ret env
      (hPc5.trans (congrArg pc64 (congrArg (fun x => x.2.1) hCk5)))
      (((hR5 .ra).1.trans (congrArg (fun x => x.2.2.2.1) hCk5)).trans hSv1) hRaAl hcRet
    have hSpEnd : (spF + 120#32) + 8#32 = spBase + 160#32 := by
      dsimp only [spF]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
    obtain ⟨g1, hg1⟩ := glue2 (b := spBase) (n1 := 4) (n2 := 4) redW' mcW' (by decide)
    obtain ⟨g2, hg2⟩ := glue2 (b := spBase) (n1 := 8) (n2 := 20) g1 inW' (by decide)
    obtain ⟨g3, hg3⟩ := glue2 (b := spBase) (n1 := 28) (n2 := 10) g2 outW (by decide)
    obtain ⟨stackW', hg4⟩ := glue2 (b := spBase) (n1 := 38) (n2 := 2) g3 svW (by decide)
    have hSp80 : spF + 80#32 = spBase + BitVec.ofNat 32 (4 * 28) := by
      dsimp only [spF]; rw [BitVec.add_assoc]; rfl
    have hSp120 : spF + 120#32 = spBase + BitVec.ofNat 32 (4 * 38) := by
      dsimp only [spF]; rw [BitVec.add_assoc]; rfl
    refine ⟨_, st6, stackW', outW,
      hB1.trans (hB2.trans (hB3.trans (hB4.trans (hB5.trans
        (.step hRet (.refl (cfg := bao1xCfg) st6)))))),
      by rw [hL6, hL5, hL4, hL3, hL2, hL1], hPc6,
      by rw [hR6]; exact ((hR5 .sp).1.trans (congrArg (fun x => x.2.2.1) hCk5)).trans hSpEnd,
      curveCalleeRegs_of_cal12_eq (by
        rw [hR6, (cal12_of_agrees hR5).trans (congrArg (fun x => x.2.2.2.2) hCk5), hCal4']
        change { cal12OfRf rf0 with s0 := svW 0 } = cal12OfRf rf0
        rw [show svW 0 = rf0.X8 from hSv0]; rfl),
      ?_, hMod2.trans hLMod, hBnd2⟩
    rw [hD6, ← hg4, ← hg3, ← hg2, ← hg1]
    have hSep5 := (cryptoMemV2_mk1_unmatch hM5).2
    dsimp only [frE2] at hSep5; rw [hSp80, hSp120] at hSep5
    exact sep_ac (by dsimp only [spF]; ac_rfl) hSep5

/-- **Full Framed Machine-Code Proof of `FieldElement2625::sub_assign`
(`0x6000_f556..0x6000_f62e`):**
Executes 74 prep + `fe2625_reduce` (178 steps) + `memcpy(40)` + 4 epilogue + `ret` directly
over `Boot0Steps` on `bao1x-boot0.img`, returning to `ra` with restored `sp`, all 12 callee-saved
registers, `< 2^26` limbs, and `feVal outW % p25519 = feSub (feVal aW) (feVal bW)`. -/
theorem bao1xBoot0_fe2625_sub_assign_v2_correct (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pA pB : BitVec 32) (stackW aW bW : Nat → BitVec 32) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_FE2625_SUB_ASSIGN)
    (hSp : st.mach.data.regs.get .sp = spBase + 176#32)
    (hA0 : st.mach.data.regs.get .a0 = pA) (hA1 : st.mach.data.regs.get .a1 = pB)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hVSp : WordNoWrap spBase 44) (hVA : WordNoWrap pA 10) (hVB : WordNoWrap pB 10)
    (hBA : Fe2625Bnd (2 ^ 27) aW) (hBB : Fe2625Bnd (2 ^ 27) bW)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 44 stackW).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆
      (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) :
    ∃ (k : Nat) (st' : MmioState 32) (stackW' outW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 176#32 ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 44 stackW').asSep ⋆
        (CryptoRegionV2.word pA 10 outW).asSep ⋆
        (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) ∧
      feVal outW % p25519 = feSub (feVal aW) (feVal bW) ∧ Fe2625Bnd (2 ^ 26) outW := by
  obtain ⟨_, _, _, _, hcP, hcE1, hcE2, hcRet⟩ := chk_neg_sub_all
  let rf0 := st.mach.data.regs; let spF : BitVec 32 := spBase + 32#32
  have hSpF : spF + 144#32 = spBase + 176#32 := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
  have hV8 : WordNoWrap spBase 8 := ⟨hVSp.1, by have := hVSp.2; omega⟩
  have hVF : WordNoWrap spF 36 :=
    wordNoWrap_offset (off := 8) (m := 36) hVSp (by decide) (by decide)
  have hVOut : WordNoWrap (spF + 8#32) 10 :=
    wordNoWrap_offset (off := 2) (m := 10) hVF (by decide) (by decide)
  have hV20 : WordNoWrap (spF + 48#32) 20 :=
    wordNoWrap_offset (off := 12) (m := 20) hVF (by decide) (by decide)
  have hVSv : WordNoWrap (spF + 128#32) 4 :=
    wordNoWrap_offset (off := 32) (m := 4) hVF (by decide) (by decide)
  have hV4b : WordNoWrap (spBase + 16#32) 4 :=
    wordNoWrap_offset (off := 4) (m := 4) hV8 (by decide) (by decide)
  let stkF : Nat → BitVec 32 := fun i => stackW (8 + i)
  let fr0 : Mem 32 → Prop := (CryptoRegionV2.word spBase 8 stackW).asSep ⋆ frame
  have hM0 : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spF 36 stkF).asSep ⋆ (CryptoRegionV2.word pA 10 aW).asSep ⋆
      (CryptoRegionV2.word pB 10 bW).asSep ⋆ fr0 := by
    rw [wordRegionV2_split_at spBase 8 36 stackW (by decide)] at hMem
    exact sep_ac (by dsimp only [fr0, spF, stkF]; ac_rfl) hMem
  let cEv : BitVec 32 :=
    ((0x40000 : Int64).toBitVec.setWidth 32 <<< 12) + ((-16 : Int64).toBitVec.setWidth 32)
  let cOd : BitVec 32 :=
    ((0x20000 : Int64).toBitVec.setWidth 32 <<< 12) + ((-16 : Int64).toBitVec.setWidth 32)
  let m0 : CryptoMemV2 :=
    ⟨.word spF 36 stkF, .word pA 10 aW, .word pB 10 bW, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 rf0
    [(.sp, .ptr 0 spF 144#32), (.a0, .ptr 1 pA 0#32), (.a1, .ptr 2 pB 0#32), (.ra, .val ra)]
  let sum1 (cs : CryptoSymStateV2) := match cs with
    | ⟨pc, regs, ⟨r0, r1, r2, r3, r4, r5⟩⟩ =>
      let sw := match r0 with | .word _ _ w => w | _ => stkF
      (pc, (regs.get .sp).eval, (regs.get .a0).eval, (regs.get .a1).eval, (regs.get .ra).eval,
       cal12OfSym regs, (r0.base, r0.size, match r0 with | .word _ _ _ => true | _ => false),
       r1, r2, r3, r4, r5, (List.range 20).map (fun i => sw (12 + i)), sw 33, sw 34, sw 35)
  obtain ⟨⟨_, _, ⟨r0_1, r1_1, r2_1, r3_1, r4_1, r5_1⟩⟩, st1, hB1, hL1, ⟨hPc1, hR1, hM1⟩, hCk1⟩ :=
    cryptoSymTraceV2_checkpoint env tr_sub_prep hcP ⟨PC_FE2625_SUB_ASSIGN, r0, m0⟩ fr0 st sum1
      (PC_FE2625_REDUCE, spF + 0#32, spF + 8#32, spF + 48#32, 0x6000_f616#32,
       { cal12OfRf rf0 with s0 := pA + 0#32, s1 := (aW 5 + cOd) - bW 5 },
       (spF, 144, true), .word pA 10 aW, .word pB 10 bW, .empty, .empty, .empty,
       [((aW 0 + cEv) - bW 0) + (-288 : Int64).toBitVec.setWidth 32, 0#32,
        (aW 1 + cOd) - bW 1, 0#32, (aW 2 + cEv) - bW 2, 0#32, (aW 3 + cOd) - bW 3, 0#32,
        (aW 4 + cEv) - bW 4, 0#32, (aW 5 + cOd) - bW 5, 0#32, (aW 6 + cEv) - bW 6, 0#32,
        (aW 7 + cOd) - bW 7, 0#32, (cEv + aW 8) - bW 8, 0#32, (cOd + aW 9) - bW 9, 0#32],
       rf0.X9, rf0.X8, ra)
      ⟨hPc, by
        apply mkCryptoRegsV2_agrees; intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact ⟨by simp, hSp.trans hSpF.symm, rfl⟩
        · exact ⟨by simp, by simpa [RVal.eval] using hA0, rfl⟩
        · exact ⟨by simp, by simpa [RVal.eval] using hA1, rfl⟩
        · exact ⟨by simp, hRa, trivial⟩,
        cryptoMemV2_mk3_matches hVF.toValid hVA.toValid hVB.toValid hM0⟩ rfl
  dsimp only [sum1] at hCk1
  cases r0_1 with
  | empty | wordTree _ _ _ _ | byte _ _ _ | rodata _ _ =>
    have hBad := congrArg (fun x => x.2.2.2.2.2.2.1.2.2) hCk1; cases hBad
  | word b1 n1 stk1 =>
    have hb1 : b1 = spF := congrArg (fun x => x.2.2.2.2.2.2.1.1) hCk1
    have hn1 : 4 * n1 = 144 := congrArg (fun x => x.2.2.2.2.2.2.1.2.1) hCk1
    subst b1; have hn1' : n1 = 36 := by omega
    subst hn1'
    have hr1 : r1_1 = .word pA 10 aW := congrArg (fun x => x.2.2.2.2.2.2.2.1) hCk1
    have hr2 : r2_1 = .word pB 10 bW := congrArg (fun x => x.2.2.2.2.2.2.2.2.1) hCk1
    have hr3 : r3_1 = .empty := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.1) hCk1
    have hr4 : r4_1 = .empty := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.1) hCk1
    have hr5 : r5_1 = .empty := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2.1) hCk1
    have hLimbs := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2.2.1) hCk1
    have hSv1 : stk1 33 = rf0.X9 := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hCk1
    have hSv2 : stk1 34 = rf0.X8 := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hCk1
    have hSv3 : stk1 35 = ra := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) hCk1
    rw [hr1, hr2, hr3, hr4, hr5] at hM1
    have hSep1 := (cryptoMemV2_mk3_unmatch hM1).2.2.2
    let in1 : Nat → BitVec 32 := fun i => stk1 (12 + i)
    let svW : Nat → BitVec 32 := fun i => stk1 (32 + i)
    have hSplit1 : (CryptoRegionV2.word spF 36 stk1).asSep =
        (CryptoRegionV2.word spF 2 stk1).asSep ⋆
        (CryptoRegionV2.word (spF + 8#32) 10 (fun i => stk1 (2 + i))).asSep ⋆
        (CryptoRegionV2.word (spF + 48#32) 20 in1).asSep ⋆
        (CryptoRegionV2.word (spF + 128#32) 4 svW).asSep := by
      rw [wordRegionV2_split_at spF 2 34 stk1 (by decide),
          wordRegionV2_split_at (spF + BitVec.ofNat 32 (4 * 2)) 10 24 (fun i => stk1 (2 + i))
            (by decide),
          wordRegionV2_split_at (spF + BitVec.ofNat 32 (4 * 2) + BitVec.ofNat 32 (4 * 10)) 20 4
            (fun i => stk1 (2 + (10 + i))) (by decide),
          show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl,
          show spF + 8#32 + BitVec.ofNat 32 (4 * 10) = spF + 48#32 by rw [BitVec.add_assoc]; rfl,
          show spF + 48#32 + BitVec.ofNat 32 (4 * 20) = spF + 128#32 by rw [BitVec.add_assoc]; rfl,
          show (fun i => stk1 (2 + (10 + i))) = in1 from funext fun i => by
            dsimp only [in1]; congr 1; omega,
          show (fun i => stk1 (2 + (10 + (20 + i)))) = svW from funext fun i => by
            dsimp only [svW]; congr 1; omega]
      ac_rfl
    let frRed : Mem 32 → Prop :=
      (CryptoRegionV2.word spF 2 stk1).asSep ⋆ (CryptoRegionV2.word (spF + 128#32) 4 svW).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame
    have hMRed : st1.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 8 stackW).asSep ⋆
        (CryptoRegionV2.word (spF + 8#32) 10 (fun i => stk1 (2 + i))).asSep ⋆
        (CryptoRegionV2.word (spF + 48#32) 20 in1).asSep ⋆ frRed := by
      rw [hSplit1] at hSep1; exact sep_ac (by dsimp only [fr0, frRed]; ac_rfl) hSep1
    let L : Fin 10 → BitVec 64 := fun i => (aW i.val + p16LimbC i - bW i.val).zeroExtend 64
    have h0Eq : ∀ x y : BitVec 32, ((x + cEv) - y) + (-288 : Int64).toBitVec.setWidth 32 =
        (x + 0x3ffffed0#32) - y := fun x y => by
      have hc : cEv + (-288 : Int64).toBitVec.setWidth 32 = 0x3ffffed0#32 := by
        dsimp only [cEv]; decide
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc,
          BitVec.add_comm (-y), ← BitVec.add_assoc cEv, hc, ← BitVec.add_assoc]
    have hL20 : [in1 0, in1 1, in1 2, in1 3, in1 4, in1 5, in1 6, in1 7, in1 8, in1 9,
                 in1 10, in1 11, in1 12, in1 13, in1 14, in1 15, in1 16, in1 17, in1 18,
                 in1 19] = _ := hLimbs
    simp only [List.cons.injEq, and_true] at hL20
    rcases hL20 with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16,
      e17, e18, e19⟩
    have hInLo : ∀ i : Fin 10, in1 (2 * i.val) = u64Lo (L i) := fun ⟨k, hk⟩ => by
      dsimp only [L]; rw [u64Lo_zext32_c]
      match k with
      | 0 => exact e0.trans (h0Eq (aW 0) (bW 0))
      | 1 => exact e2 | 2 => exact e4 | 3 => exact e6 | 4 => exact e8
      | 5 => exact e10 | 6 => exact e12 | 7 => exact e14
      | 8 => exact e16.trans (by rw [BitVec.add_comm cEv]; rfl)
      | 9 => exact e18.trans (by rw [BitVec.add_comm cOd]; rfl)
    have hInHi : ∀ i : Fin 10, in1 (2 * i.val + 1) = u64Hi (L i) := fun ⟨k, hk⟩ => by
      dsimp only [L]; rw [u64Hi_zext32_c]
      match k with
      | 0 => exact e1 | 1 => exact e3 | 2 => exact e5 | 3 => exact e7 | 4 => exact e9
      | 5 => exact e11 | 6 => exact e13 | 7 => exact e15 | 8 => exact e17 | 9 => exact e19
    obtain ⟨hLBnd, hLMod⟩ := fe2625_sub_alg_c (fun i => aW i.val) (fun i => bW i.val)
      (fun i => hBA i.val i.isLt) (fun i => hBB i.val i.isLt)
    have hCal1 : cal12OfRf st1.mach.data.regs =
        { cal12OfRf rf0 with s0 := pA, s1 := (aW 5 + cOd) - bW 5 } := by
      have h := (cal12_of_agrees hR1).trans (congrArg (fun x => x.2.2.2.2.2.1) hCk1)
      simpa only [BitVec.add_zero] using h
    -- 2. FieldElement2625::reduce (178 steps)
    obtain ⟨st2, redW', outW, inW', hB2, hL2, hPc2, hSp2, hCal2, hM2, hMod2, hBnd2⟩ :=
      bao1xBoot0_fe2625_reduce63_mod_p25519 env st1 frRed spBase (spF + 8#32) (spF + 48#32)
        stackW (fun i => stk1 (2 + i)) in1 L 0x6000_f616#32
        (hPc1.trans (congrArg pc64 (congrArg Prod.fst hCk1)))
        (((hR1 .sp).1.trans (congrArg (fun x => x.2.1) hCk1)).trans (BitVec.add_zero spF))
        ((hR1 .a0).1.trans (congrArg (fun x => x.2.2.1) hCk1))
        ((hR1 .a1).1.trans (congrArg (fun x => x.2.2.2.1) hCk1))
        ((hR1 .ra).1.trans (congrArg (fun x => x.2.2.2.2.1) hCk1)) (by decide)
        hV8.toValid hVOut.toValid hV20.toValid hInLo hInHi hLBnd hMRed
    have hCal2' : cal12OfRf st2.mach.data.regs =
        { cal12OfRf rf0 with s0 := pA, s1 := (aW 5 + cOd) - bW 5 } :=
      (cal12_eq_of_curveCalleeRegs hCal2).trans hCal1
    -- 3. Post-reduce epilogue 1 (5 register ops -> PC_MEMCPY)
    obtain ⟨⟨_, _, mem3⟩, st3, hB3, hL3, ⟨hPc3, hR3, hM3⟩, hCk3⟩ :=
      cryptoSymTraceV2_checkpoint env tr_sub_epil1 hcE1
        ⟨0x6000_f616#32, CryptoRegsV2.ofRegFile st2.mach.data.regs, mEmpV2⟩
        (fun d => d = st2.mach.data.dmem)
        st2 (fun cs => (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval,
          (cs.regs.get .a1).eval, (cs.regs.get .a2).eval, (cs.regs.get .ra).eval,
          cal12OfSym cs.regs, cs.mem))
        (PC_MEMCPY, st2.mach.data.regs.X2, 0#32 + st2.mach.data.regs.X8,
         st2.mach.data.regs.X2 + 8#32, 40#32, 0x6000_f626#32,
         cal12OfRf st2.mach.data.regs, mEmpV2)
        ⟨hPc2, CryptoRegsV2.ofRegFile_agrees mEmpV2 _, mEmpV2_matches _⟩ rfl
    have hMem3Eq : mem3 = mEmpV2 := congrArg (fun x => x.2.2.2.2.2.2.2) hCk3; subst hMem3Eq
    have hD3 : st3.mach.data.dmem = st2.mach.data.dmem := mEmpV2_dmem_eq hM3
    have hCal3 : cal12OfRf st3.mach.data.regs =
        { cal12OfRf rf0 with s0 := pA, s1 := (aW 5 + cOd) - bW 5 } :=
      ((cal12_of_agrees hR3).trans (congrArg (fun x => x.2.2.2.2.2.2.1) hCk3)).trans hCal2'
    -- 4. memcpy(pA, spF + 8, 40)
    let frMc : Mem 32 → Prop :=
      (CryptoRegionV2.word spBase 4 redW').asSep ⋆ (CryptoRegionV2.word spF 2 stk1).asSep ⋆
      (CryptoRegionV2.word (spF + 48#32) 20 inW').asSep ⋆
      (CryptoRegionV2.word (spF + 128#32) 4 svW).asSep ⋆
      (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame
    have hMMc : st3.mach.data.dmem =⋆
        (CryptoRegionV2.word (spBase + 16#32) 4 (fun i => redW' (4 + i))).asSep ⋆
        (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word (spF + 8#32) 10 outW).asSep ⋆
        frMc := by
      rw [hD3]; rw [wordRegionV2_split_at spBase 4 4 redW' (by decide)] at hM2
      exact sep_ac (by dsimp only [frRed, frMc]; ac_rfl) hM2
    have hSpMc : (spBase + 16#32) + 16#32 = spF := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
    obtain ⟨_, st4, mcW', hB4, hL4, hPc4, _, hSp4, hCal4, hM4⟩ :=
      bao1xBoot0_memcpy_aligned_correct env st3 frMc (spBase + 16#32) pA (spF + 8#32)
        0x6000_f626#32 10 (fun i => redW' (4 + i)) aW outW
        (hPc3.trans (congrArg pc64 (congrArg Prod.fst hCk3)))
        ((((hR3 .sp).1.trans (congrArg (fun x => x.2.1) hCk3)).trans hSp2).trans hSpMc.symm)
        (((hR3 .a0).1.trans (congrArg (fun x => x.2.2.1) hCk3)).trans (by
          rw [show st2.mach.data.regs.X8 = pA from congrArg CurveCal12.s0 hCal2', BitVec.zero_add]))
        (((hR3 .a1).1.trans (congrArg (fun x => x.2.2.2.1) hCk3)).trans (by
          rw [show st2.mach.data.regs.X2 = spF from hSp2]))
        ((hR3 .a2).1.trans (congrArg (fun x => x.2.2.2.2.1) hCk3))
        ((hR3 .ra).1.trans (congrArg (fun x => x.2.2.2.2.2.1) hCk3)) (by decide) (by decide)
        hV4b.1 hV4b.2 hVA.1 hVA.2 hVOut.1 hVOut.2 hMMc
    have hCal4' : cal12OfRf st4.mach.data.regs =
        { cal12OfRf rf0 with s0 := pA, s1 := (aW 5 + cOd) - bW 5 } :=
      (cal12_eq_of_curveCalleeRegs hCal4).trans hCal3
    -- 5. Post-memcpy epilogue 2 (4 insns) + ret at 0x6000_f62e
    let frE2 : Mem 32 → Prop :=
      (CryptoRegionV2.word spBase 4 redW').asSep ⋆
      (CryptoRegionV2.word (spBase + 16#32) 4 mcW').asSep ⋆
      (CryptoRegionV2.word spF 2 stk1).asSep ⋆ (CryptoRegionV2.word (spF + 8#32) 10 outW).asSep ⋆
      (CryptoRegionV2.word (spF + 48#32) 20 inW').asSep ⋆
      (CryptoRegionV2.word pA 10 outW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame
    let m5 : CryptoMemV2 := ⟨.word (spF + 128#32) 4 svW, .empty, .empty, .empty, .empty, .empty⟩
    have hSp5Back : (spF + 128#32) + (-128#32) = spF := by rw [BitVec.add_assoc]; simp
    obtain ⟨⟨_, _, mem5⟩, st5, hB5, hL5, ⟨hPc5, hR5, hM5⟩, hCk5⟩ :=
      cryptoSymTraceV2_checkpoint env tr_sub_epil2 hcE2
        ⟨0x6000_f626#32, mkCryptoRegsV2 st4.mach.data.regs
          [(.sp, .ptr 0 (spF + 128#32) (-128#32))], m5⟩ frE2 st4
        (fun cs => (cs.mem, cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .ra).eval,
          cal12OfSym cs.regs))
        (m5, 0x6000_f62e#32, (spF + 128#32) + 16#32, svW 3,
         { cal12OfRf st4.mach.data.regs with s0 := svW 2, s1 := svW 1 })
        ⟨hPc4, by
          apply mkCryptoRegsV2_agrees; intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
          exact ⟨by simp, (hSp4.trans hSpMc).trans hSp5Back.symm, rfl⟩,
          cryptoMemV2_mk1_matches hVSv.toValid (sep_ac (by dsimp only [frMc, frE2]; ac_rfl) hM4)⟩
        rfl
    have hMem5Eq : mem5 = m5 := congrArg Prod.fst hCk5; subst hMem5Eq
    obtain ⟨st6, hRet, hL6, hPc6, hR6, hD6⟩ := boot0Step_ret env
      (hPc5.trans (congrArg pc64 (congrArg (fun x => x.2.1) hCk5)))
      (((hR5 .ra).1.trans (congrArg (fun x => x.2.2.2.1) hCk5)).trans hSv3) hRaAl hcRet
    have hSpEnd : (spF + 128#32) + 16#32 = spBase + 176#32 := by
      dsimp only [spF]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
    obtain ⟨g1, hg1⟩ := glue2 (b := spBase) (n1 := 4) (n2 := 4) redW' mcW' (by decide)
    obtain ⟨g2, hg2⟩ := glue2 (b := spBase) (n1 := 8) (n2 := 2) g1 stk1 (by decide)
    obtain ⟨g3, hg3⟩ := glue2 (b := spBase) (n1 := 10) (n2 := 10) g2 outW (by decide)
    obtain ⟨g4, hg4⟩ := glue2 (b := spBase) (n1 := 20) (n2 := 20) g3 inW' (by decide)
    obtain ⟨stackW', hg5⟩ := glue2 (b := spBase) (n1 := 40) (n2 := 4) g4 svW (by decide)
    have hSp8 : spF + 8#32 = spBase + BitVec.ofNat 32 (4 * 10) := by
      dsimp only [spF]; rw [BitVec.add_assoc]; rfl
    have hSp48 : spF + 48#32 = spBase + BitVec.ofNat 32 (4 * 20) := by
      dsimp only [spF]; rw [BitVec.add_assoc]; rfl
    have hSp128 : spF + 128#32 = spBase + BitVec.ofNat 32 (4 * 40) := by
      dsimp only [spF]; rw [BitVec.add_assoc]; rfl
    refine ⟨_, st6, stackW', outW,
      hB1.trans (hB2.trans (hB3.trans (hB4.trans (hB5.trans
        (.step hRet (.refl (cfg := bao1xCfg) st6)))))),
      by rw [hL6, hL5, hL4, hL3, hL2, hL1], hPc6,
      by rw [hR6]; exact ((hR5 .sp).1.trans (congrArg (fun x => x.2.2.1) hCk5)).trans hSpEnd,
      curveCalleeRegs_of_cal12_eq (by
        rw [hR6, (cal12_of_agrees hR5).trans (congrArg (fun x => x.2.2.2.2) hCk5), hCal4']
        change { cal12OfRf rf0 with s0 := svW 2, s1 := svW 1 } = cal12OfRf rf0
        rw [show svW 2 = rf0.X8 from hSv2, show svW 1 = rf0.X9 from hSv1]; rfl),
      ?_, hMod2.trans hLMod, hBnd2⟩
    rw [hD6, ← hg5, ← hg4, ← hg3, ← hg2, ← hg1]
    have hSep5 := (cryptoMemV2_mk1_unmatch hM5).2
    dsimp only [frE2] at hSep5; rw [hSp8, hSp48, hSp128] at hSep5
    exact sep_ac (by dsimp only [spF]; ac_rfl) hSep5

/-! ## 4. Zero-Assumption Instantiation of `CurveBaseContracts` & `SmallOrderContracts` -/

/-- Zero-assumption instantiation of `CurveBaseContracts`: discharges BOTH `memcpy(40)`
(`bao1xBoot0_memcpy_aligned_correct`, `4`-word stack) and `FieldElement2625::sub_assign`
(`bao1xBoot0_fe2625_sub_assign_v2_correct`, `44`-word stack). -/
noncomputable def curveBaseContracts_concrete (env : MmioEnv 32) : CurveBaseContracts env where
  memcpyStack := 4
  hMemcpyPos := by decide
  subStack := 44
  hSubPos := by decide
  memcpy40 := fun st frame spBase pDst pSrc stackW dstInit srcW ra
      hPc hSp hA0 hA1 hA2 hRa hRaAl hVSp hVD hVS hMem => by
    obtain ⟨k, st', stackW', hB, hL, hPc', _, hSp', hCal, hM'⟩ :=
      bao1xBoot0_memcpy_aligned_correct env st frame spBase pDst pSrc ra 10 stackW dstInit srcW
        hPc hSp hA0 hA1 hA2 hRa hRaAl (by decide) hVSp.1 hVSp.2 hVD.1 hVD.2 hVS.1 hVS.2 hMem
    exact ⟨k, st', stackW', srcW, hB, hL, hPc', hSp', hCal, hM', fun _ _ => rfl⟩
  subAssign := fun st frame spBase pA pB stackW aW bW ra
      hPc hSp hA0 hA1 hRa hRaAl hVSp hVA hVB hBA hBB hMem =>
    bao1xBoot0_fe2625_sub_assign_v2_correct env st frame spBase pA pB stackW aW bW ra
      hPc hSp hA0 hA1 hRa hRaAl hVSp hVA hVB hBA hBB hMem

theorem curveBaseContracts_concrete_memcpyStack (env : MmioEnv 32) :
    (curveBaseContracts_concrete env).memcpyStack = 4 := by rfl

theorem curveBaseContracts_concrete_subStack (env : MmioEnv 32) :
    (curveBaseContracts_concrete env).subStack = 44 := by rfl

/-- Zero-assumption instantiation of `SmallOrderContracts`: discharges ALL 4 remaining callees
(`memset(0, 40)`, `CompletedPoint::as_projective`, `CompletedPoint::as_extended`,
`FieldElement2625::ct_eq`) directly from `Tier1MemProof` & `Tier1PointsProof`! -/
noncomputable def smallOrderContracts_concrete (env : MmioEnv 32) : SmallOrderContracts env where
  base := curveBaseContracts_concrete env
  memsetStack := 1
  hMemsetPos := by decide
  asProjStack := 228
  hAsProjPos := by decide
  asExtStack := 232
  hAsExtPos := by decide
  ctEqStack := 64
  hCtEqPos := by decide
  memsetZero40 := fun st frame spBase pDst stackW dstInit ra
      hPc hSp hA0 hA1 hA2 hRa hRaAl _ hVD hMem => by
    obtain ⟨k, st', hB, hL, hPc', _, hSp', hCal, hM'⟩ :=
      bao1xBoot0_memset_aligned_correct env st
        ((CryptoRegionV2.word spBase 1 stackW).asSep ⋆ frame) pDst 0#32 ra 10 dstInit
        hPc hA0 hA1 hA2 hRa hRaAl (by decide) hVD.1 hVD.2 (sep_ac (by ac_rfl) hMem)
    exact ⟨k, st', stackW, fun _ => 0#32, hB, hL, hPc', hSp'.trans hSp, hCal,
      sep_ac (by ac_rfl) hM', fun _ _ => rfl⟩
  completedAsProj := fun st frame spBase pOut pIn stackW o0 o1 o2 xW yW zW tW ra
      hPc hSp hA0 hA1 hRa hRaAl hVSp hVO hVI hBX hBY hBZ hBT hMem => by
    have hOX : WordNoWrap pOut 10 := ⟨hVO.1, by have := hVO.2; omega⟩
    have hOY : WordNoWrap (pOut + 40#32) 10 :=
      wordNoWrap_offset (off := 10) (m := 10) hVO (by decide) (by decide)
    have hOZ : WordNoWrap (pOut + 80#32) 10 :=
      wordNoWrap_offset (off := 20) (m := 10) hVO (by decide) (by decide)
    have hIX : WordNoWrap pIn 10 := ⟨hVI.1, by have := hVI.2; omega⟩
    have hIY : WordNoWrap (pIn + 40#32) 10 :=
      wordNoWrap_offset (off := 10) (m := 10) hVI (by decide) (by decide)
    have hIZ : WordNoWrap (pIn + 80#32) 10 :=
      wordNoWrap_offset (off := 20) (m := 10) hVI (by decide) (by decide)
    have hIT : WordNoWrap (pIn + 120#32) 10 :=
      wordNoWrap_offset (off := 30) (m := 10) hVI (by decide) (by decide)
    obtain ⟨k, st', stackW', pxW, pyW, pzW, hB, hL, hPc', hSp', hCal, hM', hx, hy, hz,
            htx, hty, htz⟩ :=
      bao1xBoot0_completedPoint_as_projective_bnd27 env st frame spBase pOut pIn ra stackW
        o0 o1 o2 xW yW zW tW hPc hSp hA0 hA1 hRa hRaAl hVSp.toValid
        hOX.toValid hOY.toValid hOZ.toValid hIX.toValid hIY.toValid hIZ.toValid hIT.toValid
        hBX hBY hBZ hBT (sep_ac (by unfold ProjPointRegion ExtPointRegion; ac_rfl) hMem)
    exact ⟨k, st', stackW', pxW, pyW, pzW, hB, hL, hPc', hSp', hCal,
      sep_ac (by unfold ProjPointRegion ExtPointRegion; ac_rfl) hM', hx, hy, hz,
      fe2625TightBound_to_bnd26 htx, fe2625TightBound_to_bnd26 hty,
      fe2625TightBound_to_bnd26 htz⟩
  completedAsExt := fun st frame spBase pOut pIn stackW o0 o1 o2 o3 xW yW zW tW ra
      hPc hSp hA0 hA1 hRa hRaAl hVSp hVO hVI hBX hBY hBZ hBT hMem => by
    have hOX : WordNoWrap pOut 10 := ⟨hVO.1, by have := hVO.2; omega⟩
    have hOY : WordNoWrap (pOut + 40#32) 10 :=
      wordNoWrap_offset (off := 10) (m := 10) hVO (by decide) (by decide)
    have hOZ : WordNoWrap (pOut + 80#32) 10 :=
      wordNoWrap_offset (off := 20) (m := 10) hVO (by decide) (by decide)
    have hOT : WordNoWrap (pOut + 120#32) 10 :=
      wordNoWrap_offset (off := 30) (m := 10) hVO (by decide) (by decide)
    have hIX : WordNoWrap pIn 10 := ⟨hVI.1, by have := hVI.2; omega⟩
    have hIY : WordNoWrap (pIn + 40#32) 10 :=
      wordNoWrap_offset (off := 10) (m := 10) hVI (by decide) (by decide)
    have hIZ : WordNoWrap (pIn + 80#32) 10 :=
      wordNoWrap_offset (off := 20) (m := 10) hVI (by decide) (by decide)
    have hIT : WordNoWrap (pIn + 120#32) 10 :=
      wordNoWrap_offset (off := 30) (m := 10) hVI (by decide) (by decide)
    obtain ⟨k, st', stackW', exW, eyW, ezW, etW, hB, hL, hPc', hSp', hCal, hM', hx, hy, hz, ht,
            htx, hty, htz, htt⟩ :=
      bao1xBoot0_completedPoint_as_extended_bnd27 env st frame spBase pOut pIn ra stackW
        o0 o1 o2 o3 xW yW zW tW hPc hSp hA0 hA1 hRa hRaAl hVSp.toValid
        hOX.toValid hOY.toValid hOZ.toValid hOT.toValid
        hIX.toValid hIY.toValid hIZ.toValid hIT.toValid
        hBX hBY hBZ hBT (sep_ac (by unfold ExtPointRegion; ac_rfl) hMem)
    exact ⟨k, st', stackW', exW, eyW, ezW, etW, hB, hL, hPc', hSp', hCal,
      sep_ac (by unfold ExtPointRegion; ac_rfl) hM', hx, hy, hz, ht,
      fe2625TightBound_to_bnd26 htx, fe2625TightBound_to_bnd26 hty,
      fe2625TightBound_to_bnd26 htz, fe2625TightBound_to_bnd26 htt⟩
  feCtEq := fun st frame spBase pA pB stackW aW bW ra
      hPc hSp hA0 hA1 hRa hRaAl hVSp hVA hVB _ _ hMem => by
    obtain ⟨st', stackB', hB, hL, hPc', hSp', hA0', hCal, hM'⟩ :=
      bao1xBoot0_fe2625_ct_eq_correct env st frame spBase pA pB ra stackW aW bW
        hPc hSp hA0 hA1 hRa hRaAl hVSp.toValid hVA.toValid hVB.toValid hMem
    obtain ⟨stackW', hBW⟩ := byteRegionV2_exists_word spBase 64 stackB'
    rw [hBW] at hM'
    refine ⟨1389, st', stackW', hB, hL, hPc', hSp', hCal, hM', ?_, ?_⟩
    · rw [hA0']; by_cases h : feVal aW % p25519 = feVal bW % p25519
      · right; exact ite_eq_left h
      · left; exact ite_eq_right h
    · rw [hA0']; unfold feVal; by_cases h : fe2625Val (fun i => aW i.val) % p25519 =
          fe2625Val (fun i => bW i.val) % p25519
      · simp [h]
      · simp [h]

/-! ## 5. Five Zero-Assumption Curve25519 Group Operation Headlines (`0` Unproved Callees!) -/

/-- **ZERO-ASSUMPTION Machine-Code Proof of `EdwardsPoint::as_projective_niels` (`0x6001_1180`):**
Computes `(Y+X, Y-X, Z, 2*d*T) mod p25519` directly over `Boot0Steps` with `252`-word stack
and ZERO unproved callees. -/
theorem bao1xBoot0_ed_as_projective_niels_zeroAssump (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn : BitVec 32) (stackW o0 o1 o2 o3 xW yW zW tW : Nat → BitVec 32)
    (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_ED_AS_PROJ_NIELS)
    (hSp : st.mach.data.regs.get .sp = spBase + 1008#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hVSp : WordNoWrap spBase 252) (hVOut : ExtPointValid pOut) (hVIn : ExtPointValid pIn)
    (hBX : Fe2625Bnd (2 ^ 26) xW) (hBY : Fe2625Bnd (2 ^ 26) yW)
    (hBZ : Fe2625Bnd (2 ^ 26) zW) (hBT : Fe2625Bnd (2 ^ 26) tW)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 252 stackW).asSep ⋆
      ExtPointRegion pOut o0 o1 o2 o3 ⋆ ExtPointRegion pIn xW yW zW tW ⋆
      (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆ frame) :
    let P : ExtPoint := ⟨feVal xW, feVal yW, feVal zW, feVal tW⟩
    let N := extToProjNiels P
    ∃ (k : Nat) (st' : MmioState 32) (stackW' ypxW ymxW zOutW t2dW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 1008#32 ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 252 stackW').asSep ⋆
        ExtPointRegion pOut ypxW ymxW zOutW t2dW ⋆ ExtPointRegion pIn xW yW zW tW ⋆
        (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆ frame) ∧
      feVal ypxW % p25519 = N.YpX ∧ feVal ymxW % p25519 = N.YmX ∧
      feVal zOutW % p25519 = N.Z ∧ feVal t2dW % p25519 = N.T2d ∧
      Fe2625Bnd (2 ^ 27) ypxW ∧ Fe2625Bnd (2 ^ 26) ymxW ∧
      Fe2625Bnd (2 ^ 26) zOutW ∧ Fe2625Bnd (2 ^ 26) t2dW := by
  obtain ⟨hVL, hVT, _, hSpEq⟩ :=
    carve_top_stack_nw (by decide : 0 < 28) (by decide : 28 ≤ 252) (calW := stackW) hVSp
  rw [hSpEq] at hMem
  obtain ⟨k, st', calW', stkW', ypxW, ymxW, zOutW, t2dW, hB, hL, hPc', hSp', hCal, hM',
          h1, h2, h3, h4, hb1, hb2, hb3, hb4⟩ :=
    bao1xBoot0_ed_as_projective_niels_correct env (curveBaseContracts_concrete env) 224
      (by dsimp only [curveBaseContracts_concrete]; decide) st frame spBase pOut pIn stackW _
      o0 o1 o2 o3
      xW yW zW tW ra hPc hSp hA0 hA1 hRa hRaAl hVL hVT hVOut hVIn hBX hBY hBZ hBT
      (sep_ac (by ac_rfl) hMem)
  refine ⟨k, st', fun i => if i < 224 then calW' i else stkW' (i - 224),
    ypxW, ymxW, zOutW, t2dW, hB, hL, hPc', hSp', hCal, ?_, h1, h2, h3, h4, hb1, hb2, hb3, hb4⟩
  rw [← glue_top_stack (N := 252) (k := 28) calW' stkW' (by decide) (by decide)]
  exact sep_ac (by ac_rfl) hM'

/-- **ZERO-ASSUMPTION Machine-Code Proof of `ProjectivePoint::double` (`0x6001_0e04`):**
Directly over `Boot0Steps` with `156`-word stack and ZERO unproved callees. -/
theorem bao1xBoot0_proj_double_zeroAssump (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn : BitVec 32) (stackW o0 o1 o2 o3 xW yW zW : Nat → BitVec 32)
    (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_PROJ_DOUBLE)
    (hSp : st.mach.data.regs.get .sp = spBase + 624#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hVSp : WordNoWrap spBase 156) (hVOut : ExtPointValid pOut) (hVIn : ProjPointValid pIn)
    (hBX : Fe2625Bnd (2 ^ 26) xW) (hBY : Fe2625Bnd (2 ^ 26) yW) (hBZ : Fe2625Bnd (2 ^ 26) zW)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 156 stackW).asSep ⋆
      ExtPointRegion pOut o0 o1 o2 o3 ⋆ ProjPointRegion pIn xW yW zW ⋆ frame) :
    let P : ExtPoint := ⟨feVal xW, feVal yW, feVal zW, 0⟩
    ∃ (k : Nat) (st' : MmioState 32) (stackW' cxW cyW czW ctW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 624#32 ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 156 stackW').asSep ⋆
        ExtPointRegion pOut cxW cyW czW ctW ⋆ ProjPointRegion pIn xW yW zW ⋆ frame) ∧
      let C : CurveCompletedPoint := ⟨feVal cxW, feVal cyW, feVal czW, feVal ctW⟩
      let D := edPointDouble P
      feMul C.X C.T = feMul (p25519 - 1) D.X ∧ feMul C.Y C.Z = feMul (p25519 - 1) D.Y ∧
      feMul C.Z C.T = feMul (p25519 - 1) D.Z ∧ feMul C.X C.Y = feMul (p25519 - 1) D.T ∧
      C.toExtended.Equiv D ∧
      Fe2625Bnd (2 ^ 26) cxW ∧ Fe2625Bnd (2 ^ 27) cyW ∧
      Fe2625Bnd (2 ^ 26) czW ∧ Fe2625Bnd (2 ^ 26) ctW := by
  obtain ⟨hVL, hVT, _, hSpEq⟩ :=
    carve_top_stack_nw (by decide : 0 < 88) (by decide : 88 ≤ 156) (calW := stackW) hVSp
  rw [hSpEq] at hMem
  obtain ⟨k, st', calW', stkW', cxW, cyW, czW, ctW, hB, hL, hPc', hSp', hCal, hM',
          h1, h2, h3, h4, hEqv, hb1, hb2, hb3, hb4⟩ :=
    bao1xBoot0_proj_double_correct env (curveBaseContracts_concrete env) 68
      (by dsimp only [curveBaseContracts_concrete]; decide) st frame spBase pOut pIn stackW _
      o0 o1 o2 o3
      xW yW zW ra hPc hSp hA0 hA1 hRa hRaAl hVL hVT hVOut hVIn hBX hBY hBZ
      (sep_ac (by ac_rfl) hMem)
  refine ⟨k, st', fun i => if i < 68 then calW' i else stkW' (i - 68),
    cxW, cyW, czW, ctW, hB, hL, hPc', hSp', hCal, ?_,
    h1, h2, h3, h4, hEqv, hb1, hb2, hb3, hb4⟩
  rw [← glue_top_stack (N := 156) (k := 88) calW' stkW' (by decide) (by decide)]
  exact sep_ac (by ac_rfl) hM'

/-- **ZERO-ASSUMPTION Machine-Code Proof of `EdwardsPoint::is_small_order` (`0x6001_1ad8`):**
Exact biconditional `a0 = 1#32 ↔ edIsSmallOrder P` directly over `Boot0Steps` on
`bao1x-boot0.img` with `408`-word stack and **ZERO unproved callees**! -/
theorem bao1xBoot0_ed_is_small_order_zeroAssump (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pIn : BitVec 32) (stackW xW yW zW tW : Nat → BitVec 32) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_ED_IS_SMALL_ORDER)
    (hSp : st.mach.data.regs.get .sp = spBase + 1632#32)
    (hA0 : st.mach.data.regs.get .a0 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hVSp : WordNoWrap spBase 408) (hVIn : ExtPointValid pIn)
    (hBX : Fe2625Bnd (2 ^ 26) xW) (hBY : Fe2625Bnd (2 ^ 26) yW) (hBZ : Fe2625Bnd (2 ^ 26) zW)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 408 stackW).asSep ⋆
      ExtPointRegion pIn xW yW zW tW ⋆
      (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆ frame) :
    let P : ExtPoint := ⟨feVal xW, feVal yW, feVal zW, feVal tW⟩
    ∃ (k : Nat) (st' : MmioState 32) (stackW' : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 1632#32 ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 408 stackW').asSep ⋆
        ExtPointRegion pIn xW yW zW tW ⋆
        (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆ frame) ∧
      (st'.mach.data.regs.get .a0 = 0#32 ∨ st'.mach.data.regs.get .a0 = 1#32) ∧
      (st'.mach.data.regs.get .a0 = 1#32 ↔ edIsSmallOrder P) := by
  obtain ⟨hVL, hVT, _, hSpEq⟩ :=
    carve_top_stack_nw (by decide : 0 < 176) (by decide : 176 ≤ 408) (calW := stackW) hVSp
  rw [hSpEq] at hMem
  obtain ⟨k, st', calW', stkW', hB, hL, hPc', hSp', hCal, hM', hBool, hIff⟩ :=
    bao1xBoot0_ed_is_small_order_correct env (smallOrderContracts_concrete env) 232
      (by dsimp only [smallOrderContracts_concrete, curveBaseContracts_concrete]; decide)
      st frame spBase pIn stackW _ xW yW zW tW ra hPc hSp hA0 hRa hRaAl hVL hVT hVIn
      hBX hBY hBZ (sep_ac (by ac_rfl) hMem)
  refine ⟨k, st', fun i => if i < 232 then calW' i else stkW' (i - 232),
    hB, hL, hPc', hSp', hCal, ?_, hBool, hIff⟩
  rw [← glue_top_stack (N := 408) (k := 176) calW' stkW' (by decide) (by decide)]
  exact sep_ac (by ac_rfl) hM'

/-- **ZERO-ASSUMPTION Machine-Code Proof of `EdwardsPoint + ProjectiveNielsPoint` (`0x6001_0c24`):**
Directly over `Boot0Steps` with `320`-word stack and ZERO unproved callees. -/
theorem bao1xBoot0_ed_add_niels_zeroAssump (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pP pQ : BitVec 32)
    (stackW o0 o1 o2 o3 pxW pyW pzW ptW q0 q1 q2 q3 : Nat → BitVec 32)
    (Q : ExtPoint) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_ED_ADD_NIELS)
    (hSp : st.mach.data.regs.get .sp = spBase + 1280#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pP)
    (hA2 : st.mach.data.regs.get .a2 = pQ)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hVSp : WordNoWrap spBase 320)
    (hVOut : ExtPointValid pOut) (hVP : ExtPointValid pP) (hVQ : ExtPointValid pQ)
    (hBPx : Fe2625Bnd (2 ^ 26) pxW) (hBPy : Fe2625Bnd (2 ^ 26) pyW)
    (hBPz : Fe2625Bnd (2 ^ 26) pzW) (hBPt : Fe2625Bnd (2 ^ 26) ptW)
    (hBQ0 : Fe2625Bnd (2 ^ 27) q0) (hBQ1 : Fe2625Bnd (2 ^ 27) q1)
    (hBQ2 : Fe2625Bnd (2 ^ 27) q2) (hBQ3 : Fe2625Bnd (2 ^ 27) q3)
    (hQ0 : feVal q0 % p25519 = (extToProjNiels Q).YpX)
    (hQ1 : feVal q1 % p25519 = (extToProjNiels Q).YmX)
    (hQ2 : feVal q2 % p25519 = (extToProjNiels Q).Z)
    (hQ3 : feVal q3 % p25519 = (extToProjNiels Q).T2d)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 320 stackW).asSep ⋆
      ExtPointRegion pOut o0 o1 o2 o3 ⋆ ExtPointRegion pP pxW pyW pzW ptW ⋆
      ExtPointRegion pQ q0 q1 q2 q3 ⋆ frame) :
    let P : ExtPoint := ⟨feVal pxW, feVal pyW, feVal pzW, feVal ptW⟩
    ∃ (k : Nat) (st' : MmioState 32) (stackW' cxW cyW czW ctW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 1280#32 ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 320 stackW').asSep ⋆
        ExtPointRegion pOut cxW cyW czW ctW ⋆ ExtPointRegion pP pxW pyW pzW ptW ⋆
        ExtPointRegion pQ q0 q1 q2 q3 ⋆ frame) ∧
      (CurveCompletedPoint.mk (feVal cxW) (feVal cyW) (feVal czW) (feVal ctW)).toExtended =
        edPointAdd P Q ∧
      Fe2625Bnd (2 ^ 26) cxW ∧ Fe2625Bnd (2 ^ 27) cyW ∧
      Fe2625Bnd (3 * 2 ^ 26) czW ∧ Fe2625Bnd (2 ^ 26) ctW := by
  obtain ⟨hVL, hVT, _, hSpEq⟩ :=
    carve_top_stack_nw (by decide : 0 < 96) (by decide : 96 ≤ 320) (calW := stackW) hVSp
  rw [hSpEq] at hMem
  obtain ⟨k, st', calW', stkW', cxW, cyW, czW, ctW, hB, hL, hPc', hSp', hCal, hM',
          hAdd, hb1, hb2, hb3, hb4⟩ :=
    bao1xBoot0_ed_add_niels_correct env (curveBaseContracts_concrete env) 224
      (by dsimp only [curveBaseContracts_concrete]; decide) st frame spBase pOut pP pQ stackW _
      o0 o1 o2 o3 pxW pyW pzW ptW q0 q1 q2 q3 Q ra hPc hSp hA0 hA1 hA2 hRa hRaAl
      hVL hVT hVOut hVP hVQ hBPx hBPy hBPz hBPt hBQ0 hBQ1 hBQ2 hBQ3 hQ0 hQ1 hQ2 hQ3
      (sep_ac (by ac_rfl) hMem)
  refine ⟨k, st', fun i => if i < 224 then calW' i else stkW' (i - 224),
    cxW, cyW, czW, ctW, hB, hL, hPc', hSp', hCal, ?_, hAdd, hb1, hb2, hb3, hb4⟩
  rw [← glue_top_stack (N := 320) (k := 96) calW' stkW' (by decide) (by decide)]
  exact sep_ac (by ac_rfl) hM'

/-- **ZERO-ASSUMPTION Machine-Code Proof of `EdwardsPoint - ProjectiveNielsPoint` (`0x6001_16ee`):**
Directly over `Boot0Steps` with `320`-word stack and ZERO unproved callees. -/
theorem bao1xBoot0_ed_sub_niels_zeroAssump (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pP pQ : BitVec 32)
    (stackW o0 o1 o2 o3 pxW pyW pzW ptW q0 q1 q2 q3 : Nat → BitVec 32)
    (Q : ExtPoint) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_ED_SUB_NIELS)
    (hSp : st.mach.data.regs.get .sp = spBase + 1280#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pP)
    (hA2 : st.mach.data.regs.get .a2 = pQ)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hVSp : WordNoWrap spBase 320)
    (hVOut : ExtPointValid pOut) (hVP : ExtPointValid pP) (hVQ : ExtPointValid pQ)
    (hBPx : Fe2625Bnd (2 ^ 26) pxW) (hBPy : Fe2625Bnd (2 ^ 26) pyW)
    (hBPz : Fe2625Bnd (2 ^ 26) pzW) (hBPt : Fe2625Bnd (2 ^ 26) ptW)
    (hBQ0 : Fe2625Bnd (2 ^ 27) q0) (hBQ1 : Fe2625Bnd (2 ^ 27) q1)
    (hBQ2 : Fe2625Bnd (2 ^ 27) q2) (hBQ3 : Fe2625Bnd (2 ^ 27) q3)
    (hQ0 : feVal q0 % p25519 = (extToProjNiels Q).YpX)
    (hQ1 : feVal q1 % p25519 = (extToProjNiels Q).YmX)
    (hQ2 : feVal q2 % p25519 = (extToProjNiels Q).Z)
    (hQ3 : feVal q3 % p25519 = (extToProjNiels Q).T2d)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 320 stackW).asSep ⋆
      ExtPointRegion pOut o0 o1 o2 o3 ⋆ ExtPointRegion pP pxW pyW pzW ptW ⋆
      ExtPointRegion pQ q0 q1 q2 q3 ⋆ frame) :
    let P : ExtPoint := ⟨feVal pxW, feVal pyW, feVal pzW, feVal ptW⟩
    ∃ (k : Nat) (st' : MmioState 32) (stackW' cxW cyW czW ctW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 1280#32 ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 320 stackW').asSep ⋆
        ExtPointRegion pOut cxW cyW czW ctW ⋆ ExtPointRegion pP pxW pyW pzW ptW ⋆
        ExtPointRegion pQ q0 q1 q2 q3 ⋆ frame) ∧
      (CurveCompletedPoint.mk (feVal cxW) (feVal cyW) (feVal czW) (feVal ctW)).toExtended =
        edPointSub P Q ∧
      Fe2625Bnd (2 ^ 26) cxW ∧ Fe2625Bnd (2 ^ 27) cyW ∧
      Fe2625Bnd (2 ^ 26) czW ∧ Fe2625Bnd (3 * 2 ^ 26) ctW := by
  obtain ⟨hVL, hVT, _, hSpEq⟩ :=
    carve_top_stack_nw (by decide : 0 < 96) (by decide : 96 ≤ 320) (calW := stackW) hVSp
  rw [hSpEq] at hMem
  obtain ⟨k, st', calW', stkW', cxW, cyW, czW, ctW, hB, hL, hPc', hSp', hCal, hM',
          hSub, hb1, hb2, hb3, hb4⟩ :=
    bao1xBoot0_ed_sub_niels_correct env (curveBaseContracts_concrete env) 224
      (by dsimp only [curveBaseContracts_concrete]; decide) st frame spBase pOut pP pQ stackW _
      o0 o1 o2 o3 pxW pyW pzW ptW q0 q1 q2 q3 Q ra hPc hSp hA0 hA1 hA2 hRa hRaAl
      hVL hVT hVOut hVP hVQ hBPx hBPy hBPz hBPt hBQ0 hBQ1 hBQ2 hBQ3 hQ0 hQ1 hQ2 hQ3
      (sep_ac (by ac_rfl) hMem)
  refine ⟨k, st', fun i => if i < 224 then calW' i else stkW' (i - 224),
    cxW, cyW, czW, ctW, hB, hL, hPc', hSp', hCal, ?_, hSub, hb1, hb2, hb3, hb4⟩
  rw [← glue_top_stack (N := 320) (k := 96) calW' stkW' (by decide) (by decide)]
  exact sep_ac (by ac_rfl) hM'

end

/-! ## 6. Axiom Purity Guards (`<= std3`) -/

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_fe2625_neg_v2_correct'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_fe2625_neg_v2_correct

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_fe2625_sub_assign_v2_correct'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_fe2625_sub_assign_v2_correct

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_ed_as_projective_niels_zeroAssump'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_ed_as_projective_niels_zeroAssump

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_proj_double_zeroAssump'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_proj_double_zeroAssump

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_ed_is_small_order_zeroAssump'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_ed_is_small_order_zeroAssump

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_ed_add_niels_zeroAssump'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_ed_add_niels_zeroAssump

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_ed_sub_niels_zeroAssump'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_ed_sub_niels_zeroAssump

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
