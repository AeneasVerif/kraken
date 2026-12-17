/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.QuadricSsiCert
public import LeanQbe.T.Examples.BRep.Spec.QuadricSsiCert
public import LeanQbe.T.Examples.BRep.Proofs.QuadricSsiMath
public import LeanQbe.T.Examples.BRep.Proofs.QuadricSsiCoreWp
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# FrameCalc V2.10 WP Proofs & Closed `QbeUnit` for Phase 5b 3D Quadric/Torus SSI Certifier
  (`BRep/Proofs/QuadricSsiWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0` `maxHeartbeats` overrides, `100%` `#assert_std3`) WP proofs for functions `7`–`12`
of `BRep/Src/QuadricSsiCert.lean` (importing functions `1`–`6` from `QuadricSsiCoreWp.lean`),
plus closed `brepQuadricSsiEnv`, `brepQuadricSsiSegCert`, `brepQuadricSsiCertMod_ok`, and
`brepQuadricSsiUnit : QbeUnit` ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.FC
open LeanQbe.T.FC.Index64
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.QuadricSsiCert
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Private Load, BitVec, & Loop Micro-Helpers -/

private theorem wp_load32_q2 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem wp_load64_q2 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem mod32_64_eq2 {n : Nat} (hn : n < 2 ^ 32) : n % 2 ^ 32 % 2 ^ 64 = n := by
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide))]

private theorem bv32_zext64_toNat_q2 (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, mod32_64_eq2 hn]

private theorem lt_of_mod32_gt2 {n b : Nat} (hn : n < 2 ^ 32)
    (hc : b < n % 2 ^ 32 % 2 ^ 64) : b < n := by rwa [mod32_64_eq2 hn] at hc

private theorem le_of_not_mod32_gt2 {n b : Nat} (hn : n < 2 ^ 32)
    (hc : ¬ b < n % 2 ^ 32 % 2 ^ 64) : n ≤ b := by
  rw [mod32_64_eq2 hn] at hc; exact Nat.le_of_not_lt hc

private theorem le_of_mod32_ge2 {n b : Nat} (hn : n < 2 ^ 32)
    (hc : b ≤ n % 2 ^ 32 % 2 ^ 64) : b ≤ n := by rwa [mod32_64_eq2 hn] at hc

private theorem lt_of_not_mod32_ge2 {n b : Nat} (hn : n < 2 ^ 32)
    (hc : ¬ b ≤ n % 2 ^ 32 % 2 ^ 64) : n < b := by
  rw [mod32_64_eq2 hn] at hc; exact Nat.lt_of_not_le hc

private theorem lt_of_mod64_gt2 {n b : Nat} (hn : n < 2 ^ 64) (hc : b < n % 2 ^ 64) : b < n := by
  rwa [Nat.mod_eq_of_lt hn] at hc

private theorem le_of_not_mod64_gt2 {n b : Nat} (hn : n < 2 ^ 64)
    (hc : ¬ b < n % 2 ^ 64) : n ≤ b := by
  rw [Nat.mod_eq_of_lt hn] at hc; exact Nat.le_of_not_lt hc

private theorem lt_of_mod64_lt2 {n b : Nat} (hn : n < 2 ^ 64) (hc : n % 2 ^ 64 < b) : n < b := by
  rwa [Nat.mod_eq_of_lt hn] at hc

private theorem le_of_not_mod64_lt2 {n b : Nat} (hn : n < 2 ^ 64)
    (hc : ¬ n % 2 ^ 64 < b) : b ≤ n := by
  rw [Nat.mod_eq_of_lt hn] at hc; exact Nat.le_of_not_lt hc

private theorem raw_sub64_eq2 {a b : BitVec 64} (hle : a.toNat ≤ b.toNat) :
    (2 ^ 64 - a.toNat + b.toNat) % 2 ^ 64 = b.toNat - a.toNat :=
  (BitVec.toNat_sub b a).symm.trans (bv64_sub_toNat hle)

private theorem raw_sub64_ofNat_eq2 {k : Nat} {b : BitVec 64}
    (hk : k < 2 ^ 64) (hle : k ≤ b.toNat) :
    (2 ^ 64 - k % 2 ^ 64 + b.toNat) % 2 ^ 64 = b.toNat - k := by
  have hle' : (BitVec.ofNat 64 k).toNat ≤ b.toNat := by
    rw [bv64_ofNat_toNat_of_lt hk]; exact hle
  have hkEq : k % 2 ^ 64 = (BitVec.ofNat 64 k).toNat := (BitVec.toNat_ofNat k 64).symm
  rw [hkEq, raw_sub64_eq2 hle', bv64_ofNat_toNat_of_lt hk]

private theorem eq_zero_of_bv_eq0_2 {x : BitVec 64} {n : Nat} (hN : x.toNat = n)
    (hc : x = (0 : BitVec 64)) : n = 0 := by rw [← hN, hc]; rfl

private theorem pos_of_bv_ne0_2 {x : BitVec 64} {n : Nat} (hN : x.toNat = n)
    (hc : x ≠ (0 : BitVec 64)) : 1 ≤ n :=
  Nat.pos_of_ne_zero fun h0 => hc (BitVec.eq_of_toNat_eq (hN.trans h0))

private theorem eq_zero_of_le_one {n : Nat} (hle : n ≤ 1) (h1 : n ≠ 1) : n = 0 :=
  match n, hle with
  | 0, _ => rfl
  | 1, _ => absurd rfl h1
  | m + 2, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero m)

private theorem eq_one_of_le_one {n : Nat} (hle : n ≤ 1) (h0 : n ≠ 0) : n = 1 :=
  match n, hle with
  | 0, _ => absurd rfl h0
  | 1, _ => rfl
  | m + 2, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero m)

private theorem eq_two_of_le_two {n : Nat} (hle : n ≤ 2) (h0 : n ≠ 0) (h1 : n ≠ 1) : n = 2 :=
  match n, hle with
  | 0, _ => absurd rfl h0
  | 1, _ => absurd rfl h1
  | 2, _ => rfl
  | m + 3, h =>
    absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)) (Nat.not_succ_le_zero m)

private theorem bv64_mul32_q2 (base i : BitVec 64) :
    base + i * (32 : BitVec 64) = base + BitVec.ofNat 64 (32 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (32 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat, Nat.mul_comm]

private theorem bv64_mul64_q2 (base i : BitVec 64) :
    base + i * (64 : BitVec 64) = base + BitVec.ofNat 64 (64 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (64 : BitVec 64).toNat = 64 from rfl, BitVec.toNat_ofNat, Nat.mul_comm]

private theorem zext32_eq_iff_q2 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = BitVec.zeroExtend 64 (BitVec.ofNat 32 b) ↔
      a = b :=
  ⟨fun h => by
    have hn := congrArg BitVec.toNat h
    rwa [bv32_zext64_toNat_q2 a ha, bv32_zext64_toNat_q2 b hb] at hn,
   fun h => h ▸ rfl⟩

private theorem zext32_eq_bv_iff_q2 {a : Nat} {b : BitVec 64} (ha : a < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = b ↔ a = b.toNat :=
  ⟨fun h => by have hn := congrArg BitVec.toNat h; rwa [bv32_zext64_toNat_q2 a ha] at hn,
   fun h => BitVec.eq_of_toNat_eq (by rw [bv32_zext64_toNat_q2 a ha]; exact h)⟩

private theorem bv64_and1_eq_zero_iff_q2 (x : BitVec 64) :
    (x &&& 1#64) = 0#64 ↔ x.toNat % 2 = 0 := by
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    rwa [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod] at hn
  · intro h
    apply BitVec.eq_of_toNat_eq
    rwa [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod]

private theorem fail6_iff_q2 {P : Prop} (hNot : ¬ P) :
    (6#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hNot hp)⟩

private theorem fail6_lt_le2 {P : Prop} {a b : Nat} (hlt : a < b) (hle : P → b ≤ a) :
    (6#64 : BitVec 64) = 1#64 ↔ P :=
  fail6_iff_q2 fun hp => Nat.not_le_of_lt hlt (hle hp)

private theorem fail6_le_lt2 {P : Prop} {a b : Nat} (hle : b ≤ a) (hlt : P → a < b) :
    (6#64 : BitVec 64) = 1#64 ↔ P :=
  fail6_iff_q2 fun hp => Nat.not_le_of_lt (hlt hp) hle

private theorem fail6_of_bv_eq0_2 {P : Prop} {x : BitVec 64} {n : Nat}
    (hN : x.toNat = n) (hc : x = (0 : BitVec 64)) (hPos : P → 1 ≤ n) :
    (6#64 : BitVec 64) = 1#64 ↔ P :=
  fail6_iff_q2 fun hp => Nat.not_le_of_lt (by rw [eq_zero_of_bv_eq0_2 hN hc]; decide) (hPos hp)

private theorem loop_step_toNat2 {i : BitVec 64} {n : Nat}
    (hiLt : i.toNat < n) (hn : n < 2 ^ 64) : (i + 1#64).toNat = i.toNat + 1 :=
  bv64_add1_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hiLt) hn)

private theorem loop_mu_dec2 {i : BitVec 64} {n : Nat}
    (hiLt : i.toNat < n) (hn : n < 2 ^ 64) : n - (i + 1#64).toNat < n - i.toNat := by
  rw [loop_step_toNat2 hiLt hn]; exact Nat.sub_lt_sub_left hiLt (Nat.lt_succ_self _)

private theorem loop_step_le2 {i : BitVec 64} {n : Nat}
    (hiLt : i.toNat < n) (hn : n < 2 ^ 64) : (i + 1#64).toNat ≤ n := by
  rw [loop_step_toNat2 hiLt hn]; exact Nat.succ_le_of_lt hiLt

private theorem loop_inv_ext2 {n : Nat} {P : (k : Nat) → k < n → Prop}
    {i : BitVec 64} (hiLt : i.toNat < n) (hn : n < 2 ^ 64)
    (hPrev : ∀ (k : Nat) (hk : k < n), k < i.toNat → P k hk) (hCur : P i.toNat hiLt) :
    ∀ (k : Nat) (hk : k < n), k < (i + 1#64).toNat → P k hk := by
  intro k hk hkl
  have hkl' : k < i.toNat + 1 := loop_step_toNat2 hiLt hn ▸ hkl
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hkl') with hlt | rfl
  · exact hPrev k hk hlt
  · exact hCur

private theorem loop_exit_eq2 {i : BitVec 64} {n : Nat}
    (hiLe : i.toNat ≤ n) (hNotLt : ¬ i.toNat < n) : i.toNat = n :=
  Nat.le_antisymm hiLe (Nat.le_of_not_lt hNotLt)

private theorem branchArr_at_bv2 {p : BitVec 64} {xs : List QssiBranchModel} {m : Mem 64}
    (hArr : QssiBranchArrayAt p xs m) (k : BitVec 64) (hk : k.toNat < xs.length) :
    QssiBranchAt (p + k * (64 : BitVec 64)) (xs[k.toNat]'hk) m := by
  rw [bv64_mul64_q2]; exact hArr.2 k.toNat hk

private theorem sectorArr_at_idx2 {p : BitVec 64} {xs : List QssiSectorModel} {m : Mem 64}
    (hArr : QssiSectorArrayAt p xs m) (k : BitVec 64) {idx : Nat}
    (hEq : k.toNat = idx) (hk : idx < xs.length) :
    QssiSectorAt (p + k * (64 : BitVec 64)) (xs[idx]'hk) m := by
  rw [bv64_mul64_q2, hEq]; exact hArr.2 idx hk

private theorem cellArr_at_bv2 {p : BitVec 64} {xs : List QssiCellModel} {m : Mem 64}
    (hArr : QssiCellArrayAt p xs m) (k : BitVec 64) (hk : k.toNat < xs.length) :
    QssiCellAt (p + k * (32 : BitVec 64)) (xs[k.toNat]'hk) m := by
  rw [bv64_mul32_q2]; exact hArr.2 k.toNat hk

private theorem cellArr_at_zext2 {p : BitVec 64} {xs : List QssiCellModel} {m : Mem 64}
    (hArr : QssiCellArrayAt p xs m) {n : Nat} (hn32 : n < 2 ^ 32) (hn : n < xs.length) :
    QssiCellAt (p + BitVec.zeroExtend 64 (BitVec.ofNat 32 n) * (32 : BitVec 64))
      (xs[n]'hn) m := by
  rw [bv64_mul32_q2, bv32_zext64_toNat_q2 n hn32]; exact hArr.2 n hn

private theorem faceArr_at_bv2 {p : BitVec 64} {xs : List QssiFaceModel} {m : Mem 64}
    (hArr : QssiFaceArrayAt p xs m) (k : BitVec 64) (hk : k.toNat < xs.length) :
    QssiFaceAt (p + k * (32 : BitVec 64)) (xs[k.toNat]'hk) m := by
  rw [bv64_mul32_q2]; exact hArr.2 k.toNat hk

private theorem faceArr_at_zext2 {p : BitVec 64} {xs : List QssiFaceModel} {m : Mem 64}
    (hArr : QssiFaceArrayAt p xs m) {n : Nat} (hn32 : n < 2 ^ 32) (hn : n < xs.length) :
    QssiFaceAt (p + BitVec.zeroExtend 64 (BitVec.ofNat 32 n) * (32 : BitVec 64))
      (xs[n]'hn) m := by
  rw [bv64_mul32_q2, bv32_zext64_toNat_q2 n hn32]; exact hArr.2 n hn

private theorem qssiSectorPrefixSum_step2 (branches : List QssiBranchModel) (b : Nat)
    (hb : b < branches.length) :
    qssiSectorPrefixSum branches (b + 1) =
      qssiSectorPrefixSum branches b + (branches[b]'hb).sectorDeg := by
  rw [qssiSectorPrefixSum, List.getElem?_eq_getElem hb]

private theorem boolOp_bit_lt64 (op ia ib : Nat) : qssiBoolOpBit op ia ib < 2 ^ 64 := by
  unfold qssiBoolOpBit; repeat (first | split | decide)

private theorem boolOp_bit_union {ia ib : Nat} (ha : ia ≤ 1) (hb : ib ≤ 1) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 ia) ||| BitVec.zeroExtend 64 (BitVec.ofNat 32 ib)) =
      BitVec.ofNat 64 (qssiBoolOpBit 0 ia ib) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;>
    decide

private theorem boolOp_bit_inter {ia ib : Nat} (ha : ia ≤ 1) (hb : ib ≤ 1) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 ia) &&& BitVec.zeroExtend 64 (BitVec.ofNat 32 ib)) =
      BitVec.ofNat 64 (qssiBoolOpBit 1 ia ib) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;>
    decide

private theorem boolOp_bit_diff {ia ib : Nat} (ha : ia ≤ 1) (hb : ib ≤ 1) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 ia) &&&
      ((1 : BitVec 64) - BitVec.zeroExtend 64 (BitVec.ofNat 32 ib))) =
      BitVec.ofNat 64 (qssiBoolOpBit 2 ia ib) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;>
    decide

/-! ## 2. `brep_qssi_check_edge_sectors_wp` (`7`) -/

public theorem brep_qssi_check_edge_sectors_wp (Γ : Env)
    (hOne : Γ.Has "brep_qssi_check_one_branch_sectors" brepQssiCheckOneBranchSectorsSpec) :
    ∀ xs m Q X, brepQssiCheckEdgeSectorsSpec xs m Q X →
      Func.wp Γ brep_qssi_check_edge_sectors.body xs m Q X := by
  dsimp only [brep_qssi_check_edge_sectors]
  rintro ⟨brPtr, nBrBv, secPtr, nSecBv, nCBv, nFBv, ⟨⟩⟩ m Q X
    ⟨branches, sectors, hArrB, hArrSec, hNB, hNSec, hQ⟩
  have hLenB : branches.length < 2 ^ 64 := hNB ▸ nBrBv.isLt
  have hLenSec : sectors.length < 2 ^ 64 := hNSec ▸ nSecBv.isLt
  dsimp only [Func.wp, brep_qssi_check_edge_sectors_body]
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_of_bv_eq0_2 hNB hc fun hOk => hOk.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le2 (hNB ▸ hc) fun hOk => hOk.2.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le2 (hNSec ▸ hc) fun hOk => hOk.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le2 (hNSec ▸ hc) fun hOk => hOk.2.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le2 hc fun hOk => hOk.2.2.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le2 hc fun hOk => hOk.2.2.2.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_of_bv_eq0_2 rfl hc fun hOk => hOk.2.2.2.2.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le2 hc fun hOk => hOk.2.2.2.2.2.2.2.1
    ftactic =>
      rename_i hBne0 hBLeB hSecGe2B hSecLeB hCGe2B hCLeB hFne0
      have hBPos : 1 ≤ branches.length := pos_of_bv_ne0_2 hNB hBne0
      have hBLe : branches.length ≤ qssiMaxBranches := hNB ▸ Nat.le_of_not_lt hBLeB
      have hSecGe2 : 2 ≤ sectors.length := hNSec ▸ Nat.le_of_not_lt hSecGe2B
      have hSecLe : sectors.length ≤ qssiMaxSectors := hNSec ▸ Nat.le_of_not_lt hSecLeB
      have hCGe2 : 2 ≤ nCBv.toNat := Nat.le_of_not_lt hCGe2B
      have hCLe : nCBv.toNat ≤ qssiMaxCells := Nat.le_of_not_lt hCLeB
      have hFPos : 1 ≤ nFBv.toNat := pos_of_bv_ne0_2 rfl hFne0
      have hFLe : nFBv.toNat ≤ qssiMaxFaces := Nat.le_of_not_lt hc
      floop_inv
        (inv := fun (cur, b, ()) ml =>
          ml = m ∧ b.toNat ≤ branches.length ∧
          cur.toNat = qssiSectorPrefixSum branches b.toNat ∧
          cur.toNat ≤ sectors.length ∧
          ∀ (k : Nat) (hk : k < branches.length), k < b.toNat →
            let br := branches[k]'hk
            br.sectorFirst = qssiSectorPrefixSum branches k ∧
            2 ≤ br.sectorDeg ∧ br.sectorFirst + br.sectorDeg ≤ sectors.length ∧
            QssiOneBranchSectorsOk sectors br.sectorFirst br.sectorDeg k nCBv.toNat nFBv.toNat)
        (μ := fun (_, b, ()) => branches.length - b.toNat)
      · fjump
        exact ⟨rfl, Nat.zero_le _, rfl, Nat.zero_le _,
          fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
      · rename_i ih hbLe hCurEq hCurLe hPrev
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hbLt : b.toNat < branches.length := hNB ▸ hc
              have hCurLeBv : cur.toNat ≤ nSecBv.toNat := hNSec.symm ▸ hCurLe
              have hB := branchArr_at_bv2 hArrB b hbLt
              let br := branches[b.toNat]'hbLt
              have hSf64 := hB.2.2.2.2.2.2.2.2.2.1; have hSd64 := hB.2.2.2.2.2.2.2.2.2.2.1
              sym =>
                ftactic => apply wp_load64_q2 hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load64_q2 hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                fsteps_nogrp
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hne : br.sectorFirst ≠ cur.toNat := fun h =>
                      hc (BitVec.eq_of_toNat_eq (by rw [bv64_ofNat_toNat_of_lt hSf64]; exact h))
                    exact fail6_iff_q2 fun hOk =>
                      hne (((hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).1).trans hCurEq.symm)
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_lt_le2 (lt_of_mod64_lt2 hSd64 hc) fun hOk =>
                      (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hlt : sectors.length - cur.toNat < br.sectorDeg := by
                      have h1 := raw_sub64_eq2 hCurLeBv ▸ lt_of_mod64_gt2 hSd64 hc
                      rwa [hNSec] at h1
                    exact fail6_lt_le2 hlt fun hOk => by
                      have hs1 := (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).1
                      have hs2 := (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.1
                      rw [← hCurEq] at hs1; rw [hs1] at hs2
                      exact Nat.le_sub_of_add_le' hs2
                ftactic =>
                  rename_i hSfEqB hSdGeB
                  have hSfEq : br.sectorFirst = cur.toNat := by
                    have hn := congrArg BitVec.toNat hSfEqB
                    rwa [bv64_ofNat_toNat_of_lt hSf64] at hn
                  have hSdGe : 2 ≤ br.sectorDeg := le_of_not_mod64_lt2 hSd64 hSdGeB
                  have hSdLe : br.sectorDeg ≤ sectors.length - cur.toNat := by
                    have h1 := raw_sub64_eq2 hCurLeBv ▸ le_of_not_mod64_gt2 hSd64 hc
                    rwa [hNSec] at h1
                  have hAddLe : cur.toNat + br.sectorDeg ≤ sectors.length :=
                    Nat.add_le_of_le_sub' hCurLe hSdLe
                  apply wp_call_of_spec; apply hOne
                  dsimp only [vals, Arg.val, brepQssiCheckOneBranchSectorsSpec]
                  refine ⟨sectors, hArrSec, hSecLe,
                    by rw [bv64_ofNat_toNat_of_lt hSd64]; exact hAddLe, ?_⟩
                  intro rc hrc hiff
                  rw [bv64_ofNat_toNat_of_lt hSd64] at hiff
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        have hNotOne : ¬ QssiOneBranchSectorsOk sectors cur.toNat br.sectorDeg
                            b.toNat nCBv.toNat nFBv.toNat := fun h => hc (hiff.mpr h)
                        exact fail6_iff_q2 fun hOk => by
                          have h1 := (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2
                          rw [hSfEq] at h1; exact hNotOne h1
                    · ftactic => exact loop_mu_dec2 hbLt hLenB
                    · ftactic =>
                        have hOneOk := hiff.mp hc
                        have hCurAdd : (cur + BitVec.ofNat 64 br.sectorDeg).toNat =
                            cur.toNat + br.sectorDeg := by
                          rw [bv64_add_toNat
                            (by rw [bv64_ofNat_toNat_of_lt hSd64]
                                exact Nat.lt_of_le_of_lt hAddLe hLenSec),
                            bv64_ofNat_toNat_of_lt hSd64]
                        refine ⟨rfl, loop_step_le2 hbLt hLenB, ?_, hCurAdd ▸ hAddLe,
                          loop_inv_ext2 hbLt hLenB hPrev
                            ⟨hSfEq.trans hCurEq, hSdGe, hSfEq ▸ hAddLe, hSfEq ▸ hOneOk⟩⟩
                        change (cur + BitVec.ofNat 64 br.sectorDeg).toNat =
                          qssiSectorPrefixSum branches (b + 1#64).toNat
                        rw [hCurAdd, loop_step_toNat2 hbLt hLenB,
                          qssiSectorPrefixSum_step2 branches b.toNat hbLt, ← hCurEq]
          · ftactic => exact Or.inr rfl
          · ftactic =>
              rename_i hNotLt
              have hbEq := loop_exit_eq2 hbLe (hNB ▸ hNotLt)
              have hne : cur.toNat ≠ sectors.length := fun h =>
                hc (BitVec.eq_of_toNat_eq (h.trans hNSec.symm))
              exact fail6_iff_q2 fun hOk => by
                have hTot := hOk.2.2.2.2.2.2.2.2.2
                rw [← hbEq, ← hCurEq] at hTot; exact hne hTot
          · ftactic => exact Or.inl rfl
          · ftactic =>
              rename_i hNotLt
              have hbEq := loop_exit_eq2 hbLe (hNB ▸ hNotLt)
              have hTotEq : qssiSectorPrefixSum branches branches.length = sectors.length := by
                have hn := congrArg BitVec.toNat hc
                rw [← hbEq, ← hCurEq, ← hNSec]; exact hn
              exact ⟨fun _ => ⟨hBPos, hBLe, hSecGe2, hSecLe, hCGe2, hCLe, hFPos, hFLe,
                fun k hk => hPrev k hk (hbEq.symm ▸ hk), hTotEq⟩, fun _ => rfl⟩

#assert_std3 brep_qssi_check_edge_sectors_wp

/-! ## 3. `brep_qssi_check_cells_wp` (`8`) -/

public theorem brep_qssi_check_cells_wp (Γ : Env) :
    ∀ xs m Q X, brepQssiCheckCellsSpec xs m Q X →
      Func.wp Γ brep_qssi_check_cells.body xs m Q X := by
  dsimp only [brep_qssi_check_cells]
  rintro ⟨cPtr, nCBv, opBv, ⟨⟩⟩ m Q X ⟨cells, hArrC, hNC, hQ⟩
  have hLenC : cells.length < 2 ^ 64 := hNC ▸ nCBv.isLt
  dsimp only [Func.wp, brep_qssi_check_cells_body]
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le2 (hNC ▸ hc) fun hOk => hOk.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le2 (hNC ▸ hc) fun hOk => hOk.2.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le2 hc fun hOk => hOk.2.2.1
    ftactic =>
      rename_i hCGe2B hCLeB
      have hCGe2 : 2 ≤ cells.length := hNC ▸ Nat.le_of_not_lt hCGe2B
      have hCLe : cells.length ≤ qssiMaxCells := hNC ▸ Nat.le_of_not_lt hCLeB
      have hOpLe : opBv.toNat ≤ 2 := Nat.le_of_not_lt hc
      floop_inv
        (inv := fun (c, ()) ml =>
          ml = m ∧ c.toNat ≤ cells.length ∧
          ∀ (k : Nat) (hk : k < cells.length), k < c.toNat →
            let cl := cells[k]'hk
            cl.cellId = k ∧ cl.inA ≤ 1 ∧ cl.inB ≤ 1 ∧ cl.kept ≤ 1 ∧
            cl.isUnbounded ≤ 1 ∧ cl.compId < cells.length ∧ cl.flags = qssiCellActiveFlag ∧
            (k = 0 → cl.isUnbounded = 1 ∧ cl.inA = 0 ∧ cl.inB = 0 ∧ cl.kept = 0) ∧
            (k ≠ 0 → cl.isUnbounded = 0) ∧
            cl.kept = qssiBoolOpBit opBv.toNat cl.inA cl.inB)
        (μ := fun (c, ()) => cells.length - c.toNat)
      · fjump
        exact ⟨rfl, Nat.zero_le _, fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
      · rename_i ih hcLe hPrev
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hcLt : c.toNat < cells.length := hNC ▸ hc
              have hC := cellArr_at_bv2 hArrC c hcLt
              let cl := cells[c.toNat]'hcLt
              have hCid32 := hC.1; have hIa32 := hC.2.1; have hIb32 := hC.2.2.1
              have hKp32 := hC.2.2.2.1; have hUnb32 := hC.2.2.2.2.1; have hCmp32 := hC.2.2.2.2.2.1
              sym =>
                ftactic => apply wp_load32_q2 hC.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_q2 hC.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_q2 hC.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_q2 hC.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_q2 hC.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_q2 hC.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_q2 hC.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hne : cl.cellId ≠ c.toNat := fun h =>
                      hc ((zext32_eq_bv_iff_q2 hCid32).mpr h)
                    exact fail6_iff_q2 fun hOk => hne (hOk.2.2.2 c.toNat hcLt).1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_lt_le2 (lt_of_mod32_gt2 hIa32 hc) fun hOk =>
                      (hOk.2.2.2 c.toNat hcLt).2.1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_lt_le2 (lt_of_mod32_gt2 hIb32 hc) fun hOk =>
                      (hOk.2.2.2 c.toNat hcLt).2.2.1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_lt_le2 (lt_of_mod32_gt2 hKp32 hc) fun hOk =>
                      (hOk.2.2.2 c.toNat hcLt).2.2.2.1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_lt_le2 (lt_of_mod32_gt2 hUnb32 hc) fun hOk =>
                      (hOk.2.2.2 c.toNat hcLt).2.2.2.2.1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_le_lt2 (hNC ▸ le_of_mod32_ge2 hCmp32 hc) fun hOk =>
                      (hOk.2.2.2 c.toNat hcLt).2.2.2.2.2.1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_q2 fun hOk => hc (hOk.2.2.2 c.toNat hcLt).2.2.2.2.2.2.1
                ftactic =>
                  rename_i hCidEqB hIaLeB hIbLeB hKpLeB hUnbLeB hCmpLtB
                  have hCidEq : cl.cellId = c.toNat := (zext32_eq_bv_iff_q2 hCid32).mp hCidEqB
                  have hIaLe : cl.inA ≤ 1 := le_of_not_mod32_gt2 hIa32 hIaLeB
                  have hIbLe : cl.inB ≤ 1 := le_of_not_mod32_gt2 hIb32 hIbLeB
                  have hKpLe : cl.kept ≤ 1 := le_of_not_mod32_gt2 hKp32 hKpLeB
                  have hUnbLe : cl.isUnbounded ≤ 1 := le_of_not_mod32_gt2 hUnb32 hUnbLeB
                  have hCmpLt : cl.compId < cells.length :=
                    hNC ▸ lt_of_not_mod32_ge2 hCmp32 hCmpLtB
                  have hFlEq : cl.flags = qssiCellActiveFlag := hc
                  apply wp_join_group (ts := [])
                    (P := fun _ ml => m = ml ∧
                      (c.toNat = 0 → cl.isUnbounded = 1 ∧ cl.inA = 0 ∧ cl.inB = 0 ∧ cl.kept = 0) ∧
                      (c.toNat ≠ 0 → cl.isUnbounded = 0))
                  · rintro _JUnb ⟨⟩ ml ⟨rfl, hUnb0, hUnbNz⟩
                    dsimp only [Blocks.get]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_join_group (ts := [i64])
                          (P := fun (expK, ()) ml =>
                            m = ml ∧
                            expK = BitVec.ofNat 64 (qssiBoolOpBit opBv.toNat cl.inA cl.inB))
                        · rintro _JExp ⟨expK, ⟨⟩⟩ ml ⟨rfl, rfl⟩
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact Or.inr rfl
                            · ftactic =>
                                have hne : cl.kept ≠ qssiBoolOpBit opBv.toNat cl.inA cl.inB := by
                                  intro hEq; apply hc
                                  apply BitVec.eq_of_toNat_eq
                                  rw [bv32_zext64_toNat_q2 _ hKp32,
                                    bv64_ofNat_toNat_of_lt (boolOp_bit_lt64 ..)]
                                  exact hEq
                                exact fail6_iff_q2 fun hOk =>
                                  hne (hOk.2.2.2 c.toNat hcLt).2.2.2.2.2.2.2.2.2
                            · ftactic => exact loop_mu_dec2 hcLt hLenC
                            · ftactic =>
                                have hKpEq : cl.kept = qssiBoolOpBit opBv.toNat cl.inA cl.inB := by
                                  have hn := congrArg BitVec.toNat hc
                                  rwa [bv32_zext64_toNat_q2 _ hKp32,
                                    bv64_ofNat_toNat_of_lt (boolOp_bit_lt64 ..)] at hn
                                exact ⟨rfl, loop_step_le2 hcLt hLenC,
                                  loop_inv_ext2 hcLt hLenC hPrev
                                    ⟨hCidEq, hIaLe, hIbLe, hKpLe, hUnbLe, hCmpLt, hFlEq,
                                     hUnb0, hUnbNz, hKpEq⟩⟩
                        · intro JExp hJExp
                          sym =>
                            fsteps
                            · ftactic =>
                                have hop0 := eq_zero_of_bv_eq0_2 rfl hc
                                exact ⟨rfl, by rw [hop0]; exact boolOp_bit_union hIaLe hIbLe⟩
                            · ftactic =>
                                have hop1 : opBv.toNat = 1 := by rw [hc]; rfl
                                exact ⟨rfl, by rw [hop1]; exact boolOp_bit_inter hIaLe hIbLe⟩
                            · ftactic =>
                                rename_i hopNe0
                                have hne0 : opBv.toNat ≠ 0 := fun h =>
                                  hopNe0 (BitVec.eq_of_toNat_eq h)
                                have hne1 : opBv.toNat ≠ 1 := fun h =>
                                  hc (BitVec.eq_of_toNat_eq h)
                                have hop2 := eq_two_of_le_two hOpLe hne0 hne1
                                exact ⟨rfl, by rw [hop2]; exact boolOp_bit_diff hIaLe hIbLe⟩
                  · intro JUnb hJUnb
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          rename_i hc0Bv
                          have hc0 := eq_zero_of_bv_eq0_2 rfl hc0Bv
                          have hne : cl.isUnbounded ≠ 1 := fun h =>
                            hc ((zext32_eq_bv_iff_q2 hUnb32 (b := 1#64)).mpr h)
                          exact fail6_iff_q2 fun hOk =>
                            hne ((hOk.2.2.2 c.toNat hcLt).2.2.2.2.2.2.2.1 hc0).1
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          rename_i hc0Bv _
                          have hc0 := eq_zero_of_bv_eq0_2 rfl hc0Bv
                          have hne : cl.inA ≠ 0 := fun h =>
                            hc ((zext32_eq_bv_iff_q2 hIa32 (b := 0#64)).mpr h)
                          exact fail6_iff_q2 fun hOk =>
                            hne ((hOk.2.2.2 c.toNat hcLt).2.2.2.2.2.2.2.1 hc0).2.1
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          rename_i hc0Bv _ _
                          have hc0 := eq_zero_of_bv_eq0_2 rfl hc0Bv
                          have hne : cl.inB ≠ 0 := fun h =>
                            hc ((zext32_eq_bv_iff_q2 hIb32 (b := 0#64)).mpr h)
                          exact fail6_iff_q2 fun hOk =>
                            hne ((hOk.2.2.2 c.toNat hcLt).2.2.2.2.2.2.2.1 hc0).2.2.1
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          rename_i hc0Bv _ _ _
                          have hc0 := eq_zero_of_bv_eq0_2 rfl hc0Bv
                          have hne : cl.kept ≠ 0 := fun h =>
                            hc ((zext32_eq_bv_iff_q2 hKp32 (b := 0#64)).mpr h)
                          exact fail6_iff_q2 fun hOk =>
                            hne ((hOk.2.2.2 c.toNat hcLt).2.2.2.2.2.2.2.1 hc0).2.2.2
                      · ftactic =>
                          rename_i hc0Bv hU1B hIa0B hIb0B
                          have hc0 := eq_zero_of_bv_eq0_2 rfl hc0Bv
                          have hU1 := (zext32_eq_bv_iff_q2 hUnb32 (b := 1#64)).mp hU1B
                          have hIa0 := (zext32_eq_bv_iff_q2 hIa32 (b := 0#64)).mp hIa0B
                          have hIb0 := (zext32_eq_bv_iff_q2 hIb32 (b := 0#64)).mp hIb0B
                          have hKp0 := (zext32_eq_bv_iff_q2 hKp32 (b := 0#64)).mp hc
                          exact ⟨rfl, fun _ => ⟨hU1, hIa0, hIb0, hKp0⟩, fun hne => absurd hc0 hne⟩
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          rename_i hcNe0Bv
                          have hcNe0 : c.toNat ≠ 0 := fun h => hcNe0Bv (BitVec.eq_of_toNat_eq h)
                          have hne : cl.isUnbounded ≠ 0 := fun h =>
                            hc ((zext32_eq_bv_iff_q2 hUnb32 (b := 0#64)).mpr h)
                          exact fail6_iff_q2 fun hOk =>
                            hne ((hOk.2.2.2 c.toNat hcLt).2.2.2.2.2.2.2.2.1 hcNe0)
                      · ftactic =>
                          rename_i hcNe0Bv
                          have hcNe0 : c.toNat ≠ 0 := fun h => hcNe0Bv (BitVec.eq_of_toNat_eq h)
                          have hU0 := (zext32_eq_bv_iff_q2 hUnb32 (b := 0#64)).mp hc
                          exact ⟨rfl, fun h0 => absurd h0 hcNe0, fun _ => hU0⟩
          · ftactic => exact Or.inl rfl
          · ftactic =>
              have hcEq := loop_exit_eq2 hcLe (hNC ▸ hc)
              exact ⟨fun _ => ⟨hCGe2, hCLe, hOpLe, fun k hk => hPrev k hk (hcEq.symm ▸ hk)⟩,
                fun _ => rfl⟩

#assert_std3 brep_qssi_check_cells_wp

/-! ## 4. `brep_qssi_check_cells_boundary_wp` (`9`) -/

public theorem brep_qssi_check_cells_boundary_wp (Γ : Env)
    (hCells : Γ.Has "brep_qssi_check_cells" brepQssiCheckCellsSpec) :
    ∀ xs m Q X, brepQssiCheckCellsBoundarySpec xs m Q X →
      Func.wp Γ brep_qssi_check_cells_boundary.body xs m Q X := by
  dsimp only [brep_qssi_check_cells_boundary]
  rintro ⟨cPtr, nCBv, fPtr, nFBv, nSBv, opBv, ⟨⟩⟩ m Q X
    ⟨cells, faces, hArrC, hArrF, hNC, hNF, hQ⟩
  have hLenF : faces.length < 2 ^ 64 := hNF ▸ nFBv.isLt
  dsimp only [Func.wp, brep_qssi_check_cells_boundary_body]
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_of_bv_eq0_2 hNF hc fun hOk => hOk.2.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le2 (hNF ▸ hc) fun hOk => hOk.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le2 hc fun hOk => hOk.2.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le2 hc fun hOk => hOk.2.2.2.2.1
    ftactic =>
      rename_i hFne0 hFLeB hSGe2B
      have hFPos : 1 ≤ faces.length := pos_of_bv_ne0_2 hNF hFne0
      have hFLe : faces.length ≤ qssiMaxFaces := hNF ▸ Nat.le_of_not_lt hFLeB
      have hSGe2 : 2 ≤ nSBv.toNat := Nat.le_of_not_lt hSGe2B
      have hSLe : nSBv.toNat ≤ qssiMaxSurfs := Nat.le_of_not_lt hc
      apply wp_call_of_spec; apply hCells
      dsimp only [vals, Arg.val, brepQssiCheckCellsSpec]
      refine ⟨cells, hArrC, hNC, ?_⟩
      intro rc hrc hiffC
      sym =>
        fsteps_nogrp
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have hNotC : ¬ QssiCellsOk cells opBv.toNat := fun h => hc (hiffC.mpr h)
            exact fail6_iff_q2 fun hOk => hNotC hOk.1
        ftactic =>
          have hCellsOk : QssiCellsOk cells opBv.toNat := hiffC.mp hc
          floop_inv
            (inv := fun (f, ()) ml =>
              ml = m ∧ f.toNat ≤ faces.length ∧
              ∀ (k : Nat) (hk : k < faces.length), k < f.toNat →
                QssiFaceBoundaryOk cells nSBv.toNat k (faces[k]'hk))
            (μ := fun (f, ()) => faces.length - f.toNat)
          · fjump
            exact ⟨rfl, Nat.zero_le _, fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
          · rename_i ih hfLe hPrev
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hfLt : f.toNat < faces.length := hNF ▸ hc
                  have hF := faceArr_at_bv2 hArrF f hfLt
                  let fc := faces[f.toNat]'hfLt
                  have hFid32 := hF.1; have hSid32 := hF.2.1; have hCp32 := hF.2.2.1
                  have hCn32 := hF.2.2.2.1; have hOb32 := hF.2.2.2.2.1; have hFp32 := hF.2.2.2.2.2.1
                  have hUv32 := hF.2.2.2.2.2.2.1
                  sym =>
                    ftactic => apply wp_load32_q2 hF.2.2.2.2.2.2.2.1
                    fsteps_nogrp
                    ftactic => apply wp_load32_q2 hF.2.2.2.2.2.2.2.2.1
                    fsteps_nogrp
                    ftactic => apply wp_load32_q2 hF.2.2.2.2.2.2.2.2.2.1
                    fsteps_nogrp
                    ftactic => apply wp_load32_q2 hF.2.2.2.2.2.2.2.2.2.2.1
                    fsteps_nogrp
                    ftactic => apply wp_load32_q2 hF.2.2.2.2.2.2.2.2.2.2.2.1
                    fsteps_nogrp
                    ftactic => apply wp_load32_q2 hF.2.2.2.2.2.2.2.2.2.2.2.2.1
                    fsteps_nogrp
                    ftactic => apply wp_load32_q2 hF.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    fsteps_nogrp
                    ftactic => apply wp_load32_q2 hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                    fsteps_nogrp
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        have hne : fc.faceId ≠ f.toNat := fun h =>
                          hc ((zext32_eq_bv_iff_q2 hFid32).mpr h)
                        exact fail6_iff_q2 fun hOk => hne (hOk.2.2.2.2.2 f.toNat hfLt).1
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        exact fail6_le_lt2 (le_of_mod32_ge2 hSid32 hc) fun hOk =>
                          (hOk.2.2.2.2.2 f.toNat hfLt).2.1
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        exact fail6_le_lt2 (hNC ▸ le_of_mod32_ge2 hCp32 hc) fun hOk =>
                          (hOk.2.2.2.2.2 f.toNat hfLt).2.2.1
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        exact fail6_le_lt2 (hNC ▸ le_of_mod32_ge2 hCn32 hc) fun hOk =>
                          (hOk.2.2.2.2.2 f.toNat hfLt).2.2.2.1
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        have heq := (zext32_eq_iff_q2 hCp32 hCn32).mp hc
                        exact fail6_iff_q2 fun hOk =>
                          (hOk.2.2.2.2.2 f.toNat hfLt).2.2.2.2.1 heq
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        exact fail6_lt_le2 (lt_of_mod32_gt2 hOb32 hc) fun hOk =>
                          (hOk.2.2.2.2.2 f.toNat hfLt).2.2.2.2.2.1
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        exact fail6_lt_le2 (lt_of_mod32_gt2 hFp32 hc) fun hOk =>
                          (hOk.2.2.2.2.2 f.toNat hfLt).2.2.2.2.2.2.1
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        have h0 := (zext32_eq_bv_iff_q2 hUv32 (b := 0#64)).mp hc
                        exact fail6_iff_q2 fun hOk =>
                          (hOk.2.2.2.2.2 f.toNat hfLt).2.2.2.2.2.2.2.1 h0
                    ftactic =>
                      rename_i hFidEqB hSidLtB hCpLtB hCnLtB hCpnNeB hObLeB hFpLeB
                      have hFidEq : fc.faceId = f.toNat := (zext32_eq_bv_iff_q2 hFid32).mp hFidEqB
                      have hSidLt : fc.surfId < nSBv.toNat := lt_of_not_mod32_ge2 hSid32 hSidLtB
                      have hCpLt : fc.cellPos < cells.length :=
                        hNC ▸ lt_of_not_mod32_ge2 hCp32 hCpLtB
                      have hCnLt : fc.cellNeg < cells.length :=
                        hNC ▸ lt_of_not_mod32_ge2 hCn32 hCnLtB
                      have hCpnNe : fc.cellPos ≠ fc.cellNeg := fun h =>
                        hCpnNeB ((zext32_eq_iff_q2 hCp32 hCn32).mpr h)
                      have hObLe : fc.onBoundary ≤ 1 := le_of_not_mod32_gt2 hOb32 hObLeB
                      have hFpLe : fc.flip ≤ 1 := le_of_not_mod32_gt2 hFp32 hFpLeB
                      have hUvNz : fc.uvLoopId ≠ 0 := fun h =>
                        hc ((zext32_eq_bv_iff_q2 hUv32 (b := 0#64)).mpr h)
                      apply wp_join_group (ts := [])
                        (P := fun _ ml => m = ml ∧
                          (fc.flags = qssiFaceActiveFlag ∨ fc.flags = qssiFaceCancelledFlags))
                      · rintro _JFl ⟨⟩ ml ⟨rfl, hFlOk⟩
                        have hCP := cellArr_at_zext2 hArrC hCp32 hCpLt
                        have hCN := cellArr_at_zext2 hArrC hCn32 hCnLt
                        have hKp32' := hCP.2.2.2.1
                        have hKn32' := hCN.2.2.2.1
                        have hKpBit : (cells[fc.cellPos]'hCpLt).kept ≤ 1 :=
                          (hCellsOk.2.2.2 fc.cellPos hCpLt).2.2.2.1
                        dsimp only [Blocks.get]
                        sym =>
                          ftactic => apply wp_load32_q2 hCP.2.2.2.2.2.2.2.2.2.2.1
                          fsteps_nogrp
                          ftactic => apply wp_load32_q2 hCN.2.2.2.2.2.2.2.2.2.2.1
                          fsteps_nogrp
                          ftactic =>
                            apply wp_join_group (ts := [])
                              (P := fun _ ml => m = ml ∧
                                let kp := (cells[fc.cellPos]'hCpLt).kept
                                let kn := (cells[fc.cellNeg]'hCnLt).kept
                                (kp = kn → fc.onBoundary = 0 ∧ fc.flip = 0 ∧
                                  (kp = 1 → fc.flags = qssiFaceCancelledFlags) ∧
                                  (kp = 0 → fc.flags = qssiFaceActiveFlag)) ∧
                                (kp ≠ kn →
                                  fc.onBoundary = 1 ∧ fc.flip = kp ∧ fc.flags = qssiFaceActiveFlag))
                            · rintro _JRule ⟨⟩ ml ⟨rfl, hRuleOk⟩
                              sym =>
                                fsteps_nogrp
                                · ftactic => exact loop_mu_dec2 hfLt hLenF
                                · ftactic =>
                                    exact ⟨rfl, loop_step_le2 hfLt hLenF,
                                      loop_inv_ext2 hfLt hLenF hPrev
                                        ⟨hFidEq, hSidLt, hCpLt, hCnLt, hCpnNe, hObLe, hFpLe,
                                         hUvNz, hFlOk, fun _ _ => hRuleOk⟩⟩
                            · intro JRule hJRule
                              sym =>
                                fsteps
                                · ftactic => exact Or.inr rfl
                                · ftactic =>
                                    rename_i hEqBv
                                    have hkeq := (zext32_eq_iff_q2 hKp32' hKn32').mp hEqBv
                                    have hne : fc.onBoundary ≠ 0 := fun h =>
                                      hc ((zext32_eq_bv_iff_q2 hOb32 (b := 0#64)).mpr h)
                                    exact fail6_iff_q2 fun hOk =>
                                      hne (((hOk.2.2.2.2.2 f.toNat hfLt).2.2.2.2.2.2.2.2.2 hCpLt
                                        hCnLt).1 hkeq).1
                                · ftactic => exact Or.inr rfl
                                · ftactic =>
                                    rename_i hEqBv _
                                    have hkeq := (zext32_eq_iff_q2 hKp32' hKn32').mp hEqBv
                                    have hne : fc.flip ≠ 0 := fun h =>
                                      hc ((zext32_eq_bv_iff_q2 hFp32 (b := 0#64)).mpr h)
                                    exact fail6_iff_q2 fun hOk =>
                                      hne (((hOk.2.2.2.2.2 f.toNat hfLt).2.2.2.2.2.2.2.2.2 hCpLt
                                        hCnLt).1 hkeq).2.1
                                · ftactic => exact Or.inr rfl
                                · ftactic =>
                                    rename_i hEqBv _ _ hKp1Bv
                                    have hkeq := (zext32_eq_iff_q2 hKp32' hKn32').mp hEqBv
                                    have hkp1 := (zext32_eq_bv_iff_q2 hKp32' (b := 1#64)).mp hKp1Bv
                                    exact fail6_iff_q2 fun hOk =>
                                      hc ((((hOk.2.2.2.2.2 f.toNat hfLt).2.2.2.2.2.2.2.2.2 hCpLt
                                        hCnLt).1 hkeq).2.2.1 hkp1)
                                · ftactic =>
                                    rename_i hEqBv hOb0B hFp0B hKp1Bv
                                    have hkeq := (zext32_eq_iff_q2 hKp32' hKn32').mp hEqBv
                                    have hob0 := (zext32_eq_bv_iff_q2 hOb32 (b := 0#64)).mp hOb0B
                                    have hfp0 := (zext32_eq_bv_iff_q2 hFp32 (b := 0#64)).mp hFp0B
                                    have hkp1 : (cells[fc.cellPos]'hCpLt).kept = 1 :=
                                      (zext32_eq_bv_iff_q2 hKp32' (b := 1#64)).mp hKp1Bv
                                    exact ⟨rfl, fun _ => ⟨hob0, hfp0, fun _ => hc,
                                      fun h0 => absurd (h0.symm.trans hkp1) (by decide)⟩,
                                      fun hne => absurd hkeq hne⟩
                                · ftactic => exact Or.inr rfl
                                · ftactic =>
                                    rename_i hEqBv _ _ hKpNe1Bv
                                    have hkeq := (zext32_eq_iff_q2 hKp32' hKn32').mp hEqBv
                                    have hkpNe1 : (cells[fc.cellPos]'hCpLt).kept ≠ 1 := fun h =>
                                      hKpNe1Bv ((zext32_eq_bv_iff_q2 hKp32' (b := 1#64)).mpr h)
                                    have hkp0 := eq_zero_of_le_one hKpBit hkpNe1
                                    exact fail6_iff_q2 fun hOk =>
                                      hc ((((hOk.2.2.2.2.2 f.toNat hfLt).2.2.2.2.2.2.2.2.2 hCpLt
                                        hCnLt).1 hkeq).2.2.2 hkp0)
                                · ftactic =>
                                    rename_i hEqBv hOb0B hFp0B hKpNe1Bv
                                    have hkeq := (zext32_eq_iff_q2 hKp32' hKn32').mp hEqBv
                                    have hob0 := (zext32_eq_bv_iff_q2 hOb32 (b := 0#64)).mp hOb0B
                                    have hfp0 := (zext32_eq_bv_iff_q2 hFp32 (b := 0#64)).mp hFp0B
                                    have hkpNe1 : (cells[fc.cellPos]'hCpLt).kept ≠ 1 := fun h =>
                                      hKpNe1Bv ((zext32_eq_bv_iff_q2 hKp32' (b := 1#64)).mpr h)
                                    exact ⟨rfl, fun _ => ⟨hob0, hfp0, fun h1 => absurd h1 hkpNe1,
                                      fun _ => hc⟩, fun hne => absurd hkeq hne⟩
                                · ftactic => exact Or.inr rfl
                                · ftactic =>
                                    rename_i hNeBv
                                    have hkne : (cells[fc.cellPos]'hCpLt).kept ≠
                                        (cells[fc.cellNeg]'hCnLt).kept := fun h =>
                                      hNeBv ((zext32_eq_iff_q2 hKp32' hKn32').mpr h)
                                    have hne : fc.onBoundary ≠ 1 := fun h =>
                                      hc ((zext32_eq_bv_iff_q2 hOb32 (b := 1#64)).mpr h)
                                    exact fail6_iff_q2 fun hOk =>
                                      hne (((hOk.2.2.2.2.2 f.toNat hfLt).2.2.2.2.2.2.2.2.2 hCpLt
                                        hCnLt).2 hkne).1
                                · ftactic => exact Or.inr rfl
                                · ftactic =>
                                    rename_i hNeBv _
                                    have hkne : (cells[fc.cellPos]'hCpLt).kept ≠
                                        (cells[fc.cellNeg]'hCnLt).kept := fun h =>
                                      hNeBv ((zext32_eq_iff_q2 hKp32' hKn32').mpr h)
                                    have hne : fc.flip ≠ (cells[fc.cellPos]'hCpLt).kept := fun h =>
                                      hc ((zext32_eq_iff_q2 hFp32 hKp32').mpr h)
                                    exact fail6_iff_q2 fun hOk =>
                                      hne (((hOk.2.2.2.2.2 f.toNat hfLt).2.2.2.2.2.2.2.2.2 hCpLt
                                        hCnLt).2 hkne).2.1
                                · ftactic => exact Or.inr rfl
                                · ftactic =>
                                    rename_i hNeBv _ _
                                    have hkne : (cells[fc.cellPos]'hCpLt).kept ≠
                                        (cells[fc.cellNeg]'hCnLt).kept := fun h =>
                                      hNeBv ((zext32_eq_iff_q2 hKp32' hKn32').mpr h)
                                    exact fail6_iff_q2 fun hOk =>
                                      hc (((hOk.2.2.2.2.2 f.toNat hfLt).2.2.2.2.2.2.2.2.2 hCpLt
                                        hCnLt).2 hkne).2.2
                                · ftactic =>
                                    rename_i hNeBv hOb1B hFpEqB
                                    have hkne : (cells[fc.cellPos]'hCpLt).kept ≠
                                        (cells[fc.cellNeg]'hCnLt).kept := fun h =>
                                      hNeBv ((zext32_eq_iff_q2 hKp32' hKn32').mpr h)
                                    have hob1 := (zext32_eq_bv_iff_q2 hOb32 (b := 1#64)).mp hOb1B
                                    have hfpEq := (zext32_eq_iff_q2 hFp32 hKp32').mp hFpEqB
                                    exact ⟨rfl, fun hEq => absurd hEq hkne,
                                      fun _ => ⟨hob1, hfpEq, hc⟩⟩
                      · intro JFl hJFl
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact Or.inr rfl
                          · ftactic =>
                              rename_i hne1
                              exact fail6_iff_q2 fun hOk =>
                                (hOk.2.2.2.2.2 f.toNat hfLt).2.2.2.2.2.2.2.2.1.elim hne1 hc
                          · ftactic => exact ⟨rfl, Or.inr hc⟩
                          · ftactic => exact ⟨rfl, Or.inl hc⟩
              · ftactic => exact Or.inl rfl
              · ftactic =>
                  have hfEq := loop_exit_eq2 hfLe (hNF ▸ hc)
                  exact ⟨fun _ => ⟨hCellsOk, hFPos, hFLe, hSGe2, hSLe,
                    fun k hk => hPrev k hk (hfEq.symm ▸ hk)⟩, fun _ => rfl⟩

#assert_std3 brep_qssi_check_cells_boundary_wp

/-! ## 5. `brep_qssi_check_branch_parity_wp` (`10`) -/

private def QssiBranchParEntryOk (br : QssiBranchModel) (faces : List QssiFaceModel)
    (s : QssiSectorModel) : Prop :=
  s.faceId < faces.length ∧
  ∀ (hf : s.faceId < faces.length),
    let fc := faces[s.faceId]'hf
    s.surfId = fc.surfId ∧ (s.surfId = br.surfA ∨ s.surfId = br.surfB) ∧
    s.orientBit ≤ 1 ∧ fc.onBoundary ≤ 1 ∧
    (s.orientBit = 0 → s.cellCcw = fc.cellPos ∧ s.cellCw = fc.cellNeg) ∧
    (s.orientBit = 1 → s.cellCw = fc.cellPos ∧ s.cellCcw = fc.cellNeg)

public theorem brep_qssi_check_branch_parity_wp (Γ : Env) :
    ∀ xs m Q X, brepQssiCheckBranchParitySpec xs m Q X →
      Func.wp Γ brep_qssi_check_branch_parity.body xs m Q X := by
  dsimp only [brep_qssi_check_branch_parity]
  rintro ⟨brPtr, secPtr, nSecBv, fPtr, nFBv, ⟨⟩⟩ m Q X
    ⟨br, sectors, faces, hBr, hArrSec, hArrF, hNSec, hNF, hQ⟩
  have hLenSec : sectors.length < 2 ^ 64 := hNSec ▸ nSecBv.isLt
  have hSa32 := hBr.2.1; have hSb32 := hBr.2.2.1
  have hSf64 := hBr.2.2.2.2.2.2.2.2.2.1; have hSd64 := hBr.2.2.2.2.2.2.2.2.2.2.1
  dsimp only [Func.wp, brep_qssi_check_branch_parity_body]
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le2 (hNSec ▸ hc) fun hOk => hOk.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le2 (hNSec ▸ hc) fun hOk => hOk.2.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_of_bv_eq0_2 hNF hc fun hOk => hOk.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le2 (hNF ▸ hc) fun hOk => hOk.2.2.2.1
    ftactic =>
      rename_i hSecGe2B hSecLeB hFne0
      have hSecGe2 : 2 ≤ sectors.length := hNSec ▸ Nat.le_of_not_lt hSecGe2B
      have hSecLe : sectors.length ≤ qssiMaxSectors := hNSec ▸ Nat.le_of_not_lt hSecLeB
      have hFPos : 1 ≤ faces.length := pos_of_bv_ne0_2 hNF hFne0
      have hFLe : faces.length ≤ qssiMaxFaces := hNF ▸ Nat.le_of_not_lt hc
      sym =>
        ftactic => apply wp_load64_q2 hBr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        fsteps_nogrp
        ftactic => apply wp_load64_q2 hBr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        fsteps_nogrp
        ftactic => apply wp_load32_q2 hBr.2.2.2.2.2.2.2.2.2.2.2.2.1
        fsteps_nogrp
        ftactic => apply wp_load32_q2 hBr.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        fsteps_nogrp
        · ftactic => exact Or.inr rfl
        · ftactic =>
            exact fail6_lt_le2 (lt_of_mod64_lt2 hSd64 hc) fun hOk => hOk.2.2.2.2.1
        · ftactic => exact Or.inr rfl
        · ftactic =>
            exact fail6_lt_le2 (hNSec ▸ lt_of_mod64_gt2 hSf64 hc) fun hOk =>
              Nat.le_trans (Nat.le_add_right ..) hOk.2.2.2.2.2.1
        · ftactic => exact Or.inr rfl
        · ftactic =>
            rename_i _ hSfLeB
            have hSfLeBv : br.sectorFirst ≤ nSecBv.toNat := le_of_not_mod64_gt2 hSf64 hSfLeB
            have hlt : sectors.length - br.sectorFirst < br.sectorDeg := by
              have h1 := raw_sub64_ofNat_eq2 hSf64 hSfLeBv ▸ lt_of_mod64_gt2 hSd64 hc
              rwa [hNSec] at h1
            exact fail6_lt_le2 hlt fun hOk => Nat.le_sub_of_add_le' hOk.2.2.2.2.2.1
        ftactic =>
          rename_i hSdGe2B hSfLeB
          have hSdGe2 : 2 ≤ br.sectorDeg := le_of_not_mod64_lt2 hSd64 hSdGe2B
          have hSfLeBv : br.sectorFirst ≤ nSecBv.toNat := le_of_not_mod64_gt2 hSf64 hSfLeB
          have hSfLe : br.sectorFirst ≤ sectors.length := hNSec ▸ hSfLeBv
          have hRangeLe : br.sectorFirst + br.sectorDeg ≤ sectors.length := by
            have h1 := raw_sub64_ofNat_eq2 hSf64 hSfLeBv ▸ le_of_not_mod64_gt2 hSd64 hc
            rw [hNSec] at h1
            exact Nat.add_le_of_le_sub' hSfLe h1
          floop_inv
            (inv := fun (bndCnt, k, ()) ml =>
              ml = m ∧ k.toNat ≤ br.sectorDeg ∧
              bndCnt.toNat = qssiBranchBndCountPrefix sectors faces br.sectorFirst k.toNat ∧
              bndCnt.toNat ≤ k.toNat ∧
              ∀ (j : Nat) (_ : j < br.sectorDeg) (hidx : br.sectorFirst + j < sectors.length),
                j < k.toNat → QssiBranchParEntryOk br faces (sectors[br.sectorFirst + j]'hidx))
            (μ := fun (_, k, ()) => br.sectorDeg - k.toNat)
          · fjump
            exact ⟨rfl, Nat.zero_le _, rfl, Nat.zero_le _,
              fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
          · rename_i ih hkLe hBndEq hBndLe hPrev
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hkLt : k.toNat < br.sectorDeg :=
                    Nat.mod_eq_of_lt hSd64 ▸ hc
                  have hk1Nat : (k + 1).toNat = k.toNat + 1 := loop_step_toNat2 hkLt hSd64
                  have hIdxLt : br.sectorFirst + k.toNat < sectors.length :=
                    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkLt _) hRangeLe
                  have hIdxNat : (BitVec.ofNat 64 br.sectorFirst + k).toNat =
                      br.sectorFirst + k.toNat := by
                    rw [bv64_add_toNat
                      (by rw [bv64_ofNat_toNat_of_lt hSf64]; exact Nat.lt_trans hIdxLt hLenSec),
                      bv64_ofNat_toNat_of_lt hSf64]
                  have hS := sectorArr_at_idx2 hArrSec (BitVec.ofNat 64 br.sectorFirst + k)
                    hIdxNat hIdxLt
                  let s := sectors[br.sectorFirst + k.toNat]'hIdxLt
                  have hFid32 := hS.2.1; have hCw32 := hS.2.2.1; have hCcw32 := hS.2.2.2.1
                  have hOri32 := hS.2.2.2.2.1; have hSSid64 := hS.2.2.2.2.2.2.2.2.1
                  sym =>
                    ftactic => apply wp_load32_q2 hS.2.2.2.2.2.2.2.2.2.2.2.1
                    fsteps_nogrp
                    ftactic => apply wp_load32_q2 hS.2.2.2.2.2.2.2.2.2.2.2.2.1
                    fsteps_nogrp
                    ftactic => apply wp_load32_q2 hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    fsteps_nogrp
                    ftactic => apply wp_load32_q2 hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    fsteps_nogrp
                    ftactic => apply wp_load64_q2 hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    fsteps_nogrp
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        exact fail6_le_lt2 (hNF ▸ le_of_mod32_ge2 hFid32 hc) fun hOk =>
                          (hOk.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt).1
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        exact fail6_lt_le2 (lt_of_mod32_gt2 hOri32 hc) fun hOk =>
                          let ⟨hf, hrest⟩ := hOk.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt
                          (hrest hf).2.2.1
                    ftactic =>
                      rename_i hFidLtB
                      have hFidLt : s.faceId < faces.length :=
                        hNF ▸ lt_of_not_mod32_ge2 hFid32 hFidLtB
                      have hOriLe : s.orientBit ≤ 1 := le_of_not_mod32_gt2 hOri32 hc
                      have hF := faceArr_at_zext2 hArrF hFid32 hFidLt
                      let fc := faces[s.faceId]'hFidLt
                      have hFSid32 := hF.2.1; have hFPos32 := hF.2.2.1; have hFNeg32 := hF.2.2.2.1
                      have hFOb32 := hF.2.2.2.2.1
                      clear hS hFid32
                      sym =>
                        ftactic => apply wp_load32_q2 hF.2.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        ftactic => apply wp_load32_q2 hF.2.2.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        ftactic => apply wp_load32_q2 hF.2.2.2.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        ftactic => apply wp_load32_q2 hF.2.2.2.2.2.2.2.2.2.2.2.1
                        fsteps_nogrp
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            have hne : s.surfId ≠ fc.surfId := fun h =>
                              hc (BitVec.eq_of_toNat_eq (by
                                rw [bv64_ofNat_toNat_of_lt hSSid64, bv32_zext64_toNat_q2 _ hFSid32]
                                exact h))
                            exact fail6_iff_q2 fun hOk =>
                              hne ((hOk.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2 hFidLt).1
                        ftactic =>
                          have hSurfEq : s.surfId = fc.surfId := by
                            have hn := congrArg BitVec.toNat hc
                            rwa [bv64_ofNat_toNat_of_lt hSSid64,
                              bv32_zext64_toNat_q2 _ hFSid32] at hn
                          clear hF hFSid32
                          apply wp_join_group (ts := [])
                            (P := fun _ ml => m = ml ∧ (s.surfId = br.surfA ∨ s.surfId = br.surfB))
                          · rintro _JSurf ⟨⟩ ml ⟨rfl, hSurfAB⟩
                            clear hSSid64
                            dsimp only [Blocks.get]
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact Or.inr rfl
                              · ftactic =>
                                  exact fail6_lt_le2 (lt_of_mod32_gt2 hFOb32 hc) fun hOk =>
                                    ((hOk.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2 hFidLt).2.2.2.1
                              ftactic =>
                                have hObLe : fc.onBoundary ≤ 1 := le_of_not_mod32_gt2 hFOb32 hc
                                apply wp_join_group (ts := [])
                                  (P := fun _ ml => m = ml ∧
                                    (s.orientBit = 0 →
                                      s.cellCcw = fc.cellPos ∧ s.cellCw = fc.cellNeg) ∧
                                    (s.orientBit = 1 →
                                      s.cellCw = fc.cellPos ∧ s.cellCcw = fc.cellNeg))
                                · rintro _JOri ⟨⟩ ml ⟨rfl, hO0, hO1⟩
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => exact loop_mu_dec2 hkLt hSd64
                                    · ftactic =>
                                        have hBndLt : bndCnt.toNat + fc.onBoundary < 2 ^ 64 := by
                                          have h1 := Nat.add_le_add hBndLe hObLe
                                          have h2 : k.toNat + 1 ≤ sectors.length :=
                                            Nat.le_trans (Nat.le_add_left ..)
                                              (Nat.succ_le_of_lt hIdxLt)
                                          exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) hLenSec
                                        have hBndAdd :
                                            (bndCnt + BitVec.zeroExtend 64
                                              (BitVec.ofNat 32 fc.onBoundary)).toNat =
                                            bndCnt.toNat + fc.onBoundary := by
                                          rw [bv64_add_toNat
                                            (by rwa [bv32_zext64_toNat_q2 _ hFOb32]),
                                            bv32_zext64_toNat_q2 _ hFOb32]
                                        refine ⟨rfl, loop_step_le2 hkLt hSd64, ?_, ?_,
                                          fun j hj hidxj hjl => ?_⟩
                                        · change (bndCnt + BitVec.zeroExtend 64
                                              (BitVec.ofNat 32 fc.onBoundary)).toNat =
                                            qssiBranchBndCountPrefix sectors faces br.sectorFirst
                                              (k + 1).toNat
                                          rw [hBndAdd, hk1Nat, qssiBranchBndCountPrefix,
                                            List.getElem?_eq_getElem hIdxLt]
                                          dsimp only
                                          rw [List.getElem?_eq_getElem hFidLt]
                                          dsimp only; rw [← hBndEq]
                                        · change (bndCnt + BitVec.zeroExtend 64
                                              (BitVec.ofNat 32 fc.onBoundary)).toNat ≤
                                            (k + 1).toNat
                                          rw [hBndAdd, hk1Nat]
                                          exact Nat.add_le_add hBndLe hObLe
                                        · have hjl' : j < k.toNat + 1 := hk1Nat ▸ hjl
                                          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hjl') with
                                            hlt | rfl
                                          · exact hPrev j hj hidxj hlt
                                          · exact ⟨hFidLt, fun _ =>
                                              ⟨hSurfEq, hSurfAB, hOriLe, hObLe, hO0, hO1⟩⟩
                                · intro JOri hJOri
                                  clear hArrSec hArrF hBr hPrev ih hSurfEq hSurfAB hObLe hFOb32
                                    hBndEq hBndLe
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => exact Or.inr rfl
                                    · ftactic =>
                                        rename_i ho0Bv
                                        have ho0 :=
                                          (zext32_eq_bv_iff_q2 hOri32 (b := 0#64)).mp ho0Bv
                                        have hne : s.cellCcw ≠ fc.cellPos := fun h =>
                                          hc ((zext32_eq_iff_q2 hCcw32 hFPos32).mpr h)
                                        exact fail6_iff_q2 fun hOk =>
                                          hne ((((hOk.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2
                                            hFidLt).2.2.2.2.1 ho0).1)
                                    · ftactic => exact Or.inr rfl
                                    · ftactic =>
                                        rename_i ho0Bv _
                                        have ho0 :=
                                          (zext32_eq_bv_iff_q2 hOri32 (b := 0#64)).mp ho0Bv
                                        have hne : s.cellCw ≠ fc.cellNeg := fun h =>
                                          hc ((zext32_eq_iff_q2 hCw32 hFNeg32).mpr h)
                                        exact fail6_iff_q2 fun hOk =>
                                          hne ((((hOk.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2
                                            hFidLt).2.2.2.2.1 ho0).2)
                                    · ftactic =>
                                        rename_i ho0Bv hccwEqB
                                        have ho0 : s.orientBit = 0 :=
                                          (zext32_eq_bv_iff_q2 hOri32 (b := 0#64)).mp ho0Bv
                                        have hccw := (zext32_eq_iff_q2 hCcw32 hFPos32).mp hccwEqB
                                        have hcw := (zext32_eq_iff_q2 hCw32 hFNeg32).mp hc
                                        exact ⟨rfl, fun _ => ⟨hccw, hcw⟩,
                                          fun h1 => absurd (ho0.symm.trans h1) (by decide)⟩
                                    · ftactic => exact Or.inr rfl
                                    · ftactic =>
                                        rename_i hoNe0Bv
                                        have hoNe0 : s.orientBit ≠ 0 := fun h =>
                                          hoNe0Bv ((zext32_eq_bv_iff_q2 hOri32 (b := 0#64)).mpr h)
                                        have ho1 := eq_one_of_le_one hOriLe hoNe0
                                        have hne : s.cellCw ≠ fc.cellPos := fun h =>
                                          hc ((zext32_eq_iff_q2 hCw32 hFPos32).mpr h)
                                        exact fail6_iff_q2 fun hOk =>
                                          hne ((((hOk.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2
                                            hFidLt).2.2.2.2.2 ho1).1)
                                    · ftactic => exact Or.inr rfl
                                    · ftactic =>
                                        rename_i hoNe0Bv _
                                        have hoNe0 : s.orientBit ≠ 0 := fun h =>
                                          hoNe0Bv ((zext32_eq_bv_iff_q2 hOri32 (b := 0#64)).mpr h)
                                        have ho1 := eq_one_of_le_one hOriLe hoNe0
                                        have hne : s.cellCcw ≠ fc.cellNeg := fun h =>
                                          hc ((zext32_eq_iff_q2 hCcw32 hFNeg32).mpr h)
                                        exact fail6_iff_q2 fun hOk =>
                                          hne ((((hOk.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2
                                            hFidLt).2.2.2.2.2 ho1).2)
                                    · ftactic =>
                                        rename_i hoNe0Bv hcwEqB
                                        have hoNe0 : s.orientBit ≠ 0 := fun h =>
                                          hoNe0Bv ((zext32_eq_bv_iff_q2 hOri32 (b := 0#64)).mpr h)
                                        have hcw := (zext32_eq_iff_q2 hCw32 hFPos32).mp hcwEqB
                                        have hccw := (zext32_eq_iff_q2 hCcw32 hFNeg32).mp hc
                                        exact ⟨rfl, fun h0 => absurd h0 hoNe0,
                                          fun _ => ⟨hcw, hccw⟩⟩
                          · intro JSurf hJSurf
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact Or.inr rfl
                              · ftactic =>
                                  rename_i hneA
                                  have hna : s.surfId ≠ br.surfA := fun h =>
                                    hneA (BitVec.eq_of_toNat_eq (by
                                      rw [bv64_ofNat_toNat_of_lt hSSid64,
                                        bv32_zext64_toNat_q2 _ hSa32]; exact h))
                                  have hnb : s.surfId ≠ br.surfB := fun h =>
                                    hc (BitVec.eq_of_toNat_eq (by
                                      rw [bv64_ofNat_toNat_of_lt hSSid64,
                                        bv32_zext64_toNat_q2 _ hSb32]; exact h))
                                  exact fail6_iff_q2 fun hOk =>
                                    ((hOk.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2 hFidLt).2.1.elim
                                      hna hnb
                              · ftactic =>
                                  have hEqB : s.surfId = br.surfB := by
                                    have hn := congrArg BitVec.toNat hc
                                    rwa [bv64_ofNat_toNat_of_lt hSSid64,
                                      bv32_zext64_toNat_q2 _ hSb32] at hn
                                  exact ⟨rfl, Or.inr hEqB⟩
                              · ftactic =>
                                  have hEqA : s.surfId = br.surfA := by
                                    have hn := congrArg BitVec.toNat hc
                                    rwa [bv64_ofNat_toNat_of_lt hSSid64,
                                      bv32_zext64_toNat_q2 _ hSa32] at hn
                                  exact ⟨rfl, Or.inl hEqA⟩
              · ftactic => exact Or.inr rfl
              · ftactic =>
                  rename_i hNotLt
                  have hkEq := loop_exit_eq2 hkLe (Nat.mod_eq_of_lt hSd64 ▸ hNotLt)
                  have hodd : bndCnt.toNat % 2 ≠ 0 := fun h =>
                    hc ((bv64_and1_eq_zero_iff_q2 bndCnt).mpr h)
                  exact fail6_iff_q2 fun hOk => by
                    have hev := hOk.2.2.2.2.2.2.2
                    unfold qssiBranchBndCount at hev
                    rw [← hkEq, ← hBndEq] at hev; exact hodd hev
              · ftactic => exact Or.inl rfl
              · ftactic =>
                  rename_i hNotLt
                  have hkEq := loop_exit_eq2 hkLe (Nat.mod_eq_of_lt hSd64 ▸ hNotLt)
                  have hev := (bv64_and1_eq_zero_iff_q2 bndCnt).mp hc
                  have hevFull :
                      qssiBranchBndCount sectors faces br.sectorFirst br.sectorDeg % 2 = 0 := by
                    unfold qssiBranchBndCount; rwa [← hkEq, ← hBndEq]
                  exact ⟨fun _ => ⟨hSecGe2, hSecLe, hFPos, hFLe, hSdGe2, hRangeLe,
                    fun j hj hidx => hPrev j hj hidx (hkEq.symm ▸ hj), hevFull⟩, fun _ => rfl⟩

#assert_std3 brep_qssi_check_branch_parity_wp

/-! ## 6. `brep_qssi_check_sector_face_parity_wp` (`11`) -/

public theorem brep_qssi_check_sector_face_parity_wp (Γ : Env)
    (hBrPar : Γ.Has "brep_qssi_check_branch_parity" brepQssiCheckBranchParitySpec) :
    ∀ xs m Q X, brepQssiCheckSectorFaceParitySpec xs m Q X →
      Func.wp Γ brep_qssi_check_sector_face_parity.body xs m Q X := by
  dsimp only [brep_qssi_check_sector_face_parity]
  rintro ⟨brPtr, nBrBv, secPtr, nSecBv, fPtr, nFBv, ⟨⟩⟩ m Q X
    ⟨branches, sectors, faces, hArrB, hArrSec, hArrF, hNB, hNSec, hNF, hQ⟩
  have hLenB : branches.length < 2 ^ 64 := hNB ▸ nBrBv.isLt
  have hLenSec : sectors.length < 2 ^ 64 := hNSec ▸ nSecBv.isLt
  dsimp only [Func.wp, brep_qssi_check_sector_face_parity_body]
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_of_bv_eq0_2 hNB hc fun hOk => hOk.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le2 (hNB ▸ hc) fun hOk => hOk.2.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le2 (hNSec ▸ hc) fun hOk => hOk.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le2 (hNSec ▸ hc) fun hOk => hOk.2.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_of_bv_eq0_2 hNF hc fun hOk => hOk.2.2.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le2 (hNF ▸ hc) fun hOk => hOk.2.2.2.2.2.1
    ftactic =>
      rename_i hBne0 hBLeB hSecGe2B hSecLeB hFne0
      have hBPos : 1 ≤ branches.length := pos_of_bv_ne0_2 hNB hBne0
      have hBLe : branches.length ≤ qssiMaxBranches := hNB ▸ Nat.le_of_not_lt hBLeB
      have hSecGe2 : 2 ≤ sectors.length := hNSec ▸ Nat.le_of_not_lt hSecGe2B
      have hSecLe : sectors.length ≤ qssiMaxSectors := hNSec ▸ Nat.le_of_not_lt hSecLeB
      have hFPos : 1 ≤ faces.length := pos_of_bv_ne0_2 hNF hFne0
      have hFLe : faces.length ≤ qssiMaxFaces := hNF ▸ Nat.le_of_not_lt hc
      floop_inv
        (inv := fun (cur, b, ()) ml =>
          ml = m ∧ b.toNat ≤ branches.length ∧
          cur.toNat = qssiSectorPrefixSum branches b.toNat ∧
          cur.toNat ≤ sectors.length ∧
          ∀ (k : Nat) (hk : k < branches.length), k < b.toNat →
            let br := branches[k]'hk
            br.sectorFirst = qssiSectorPrefixSum branches k ∧
            2 ≤ br.sectorDeg ∧ br.sectorFirst + br.sectorDeg ≤ sectors.length ∧
            QssiBranchParityOk br sectors faces)
        (μ := fun (_, b, ()) => branches.length - b.toNat)
      · fjump
        exact ⟨rfl, Nat.zero_le _, rfl, Nat.zero_le _,
          fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
      · rename_i ih hbLe hCurEq hCurLe hPrev
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hbLt : b.toNat < branches.length := hNB ▸ hc
              have hCurLeBv : cur.toNat ≤ nSecBv.toNat := hNSec.symm ▸ hCurLe
              have hB := branchArr_at_bv2 hArrB b hbLt
              let br := branches[b.toNat]'hbLt
              have hSf64 := hB.2.2.2.2.2.2.2.2.2.1; have hSd64 := hB.2.2.2.2.2.2.2.2.2.2.1
              sym =>
                ftactic => apply wp_load64_q2 hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load64_q2 hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                fsteps_nogrp
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hne : br.sectorFirst ≠ cur.toNat := fun h =>
                      hc (BitVec.eq_of_toNat_eq (by rw [bv64_ofNat_toNat_of_lt hSf64]; exact h))
                    exact fail6_iff_q2 fun hOk =>
                      hne (((hOk.2.2.2.2.2.2.1 b.toNat hbLt).1).trans hCurEq.symm)
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_lt_le2 (lt_of_mod64_lt2 hSd64 hc) fun hOk =>
                      (hOk.2.2.2.2.2.2.1 b.toNat hbLt).2.1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hlt : sectors.length - cur.toNat < br.sectorDeg := by
                      have h1 := raw_sub64_eq2 hCurLeBv ▸ lt_of_mod64_gt2 hSd64 hc
                      rwa [hNSec] at h1
                    exact fail6_lt_le2 hlt fun hOk => by
                      have hs1 := (hOk.2.2.2.2.2.2.1 b.toNat hbLt).1
                      have hs2 := (hOk.2.2.2.2.2.2.1 b.toNat hbLt).2.2.1
                      rw [← hCurEq] at hs1; rw [hs1] at hs2
                      exact Nat.le_sub_of_add_le' hs2
                ftactic =>
                  rename_i hSfEqB hSdGeB
                  have hSfEq : br.sectorFirst = cur.toNat := by
                    have hn := congrArg BitVec.toNat hSfEqB
                    rwa [bv64_ofNat_toNat_of_lt hSf64] at hn
                  have hSdGe : 2 ≤ br.sectorDeg := le_of_not_mod64_lt2 hSd64 hSdGeB
                  have hSdLe : br.sectorDeg ≤ sectors.length - cur.toNat := by
                    have h1 := raw_sub64_eq2 hCurLeBv ▸ le_of_not_mod64_gt2 hSd64 hc
                    rwa [hNSec] at h1
                  have hAddLe : cur.toNat + br.sectorDeg ≤ sectors.length :=
                    Nat.add_le_of_le_sub' hCurLe hSdLe
                  apply wp_call_of_spec; apply hBrPar
                  dsimp only [vals, Arg.val, brepQssiCheckBranchParitySpec]
                  refine ⟨br, sectors, faces, hB, hArrSec, hArrF, hNSec, hNF, ?_⟩
                  intro rc hrc hiff
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        have hNotPar : ¬ QssiBranchParityOk br sectors faces := fun h =>
                          hc (hiff.mpr h)
                        exact fail6_iff_q2 fun hOk =>
                          hNotPar (hOk.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2
                    · ftactic => exact loop_mu_dec2 hbLt hLenB
                    · ftactic =>
                        have hParOk : QssiBranchParityOk br sectors faces := hiff.mp hc
                        have hCurAdd : (cur + BitVec.ofNat 64 br.sectorDeg).toNat =
                            cur.toNat + br.sectorDeg := by
                          rw [bv64_add_toNat
                            (by rw [bv64_ofNat_toNat_of_lt hSd64]
                                exact Nat.lt_of_le_of_lt hAddLe hLenSec),
                            bv64_ofNat_toNat_of_lt hSd64]
                        refine ⟨rfl, loop_step_le2 hbLt hLenB, ?_, hCurAdd ▸ hAddLe,
                          loop_inv_ext2 hbLt hLenB hPrev
                            ⟨hSfEq.trans hCurEq, hSdGe, hSfEq ▸ hAddLe, hParOk⟩⟩
                        change (cur + BitVec.ofNat 64 br.sectorDeg).toNat =
                          qssiSectorPrefixSum branches (b + 1#64).toNat
                        rw [hCurAdd, loop_step_toNat2 hbLt hLenB,
                          qssiSectorPrefixSum_step2 branches b.toNat hbLt, ← hCurEq]
          · ftactic => exact Or.inr rfl
          · ftactic =>
              rename_i hNotLt
              have hbEq := loop_exit_eq2 hbLe (hNB ▸ hNotLt)
              have hne : cur.toNat ≠ sectors.length := fun h =>
                hc (BitVec.eq_of_toNat_eq (h.trans hNSec.symm))
              exact fail6_iff_q2 fun hOk => by
                have hTot := hOk.2.2.2.2.2.2.2
                rw [← hbEq, ← hCurEq] at hTot; exact hne hTot
          · ftactic => exact Or.inl rfl
          · ftactic =>
              rename_i hNotLt
              have hbEq := loop_exit_eq2 hbLe (hNB ▸ hNotLt)
              have hTotEq : qssiSectorPrefixSum branches branches.length = sectors.length := by
                have hn := congrArg BitVec.toNat hc
                rw [← hbEq, ← hCurEq, ← hNSec]; exact hn
              exact ⟨fun _ => ⟨hBPos, hBLe, hSecGe2, hSecLe, hFPos, hFLe,
                fun k hk => hPrev k hk (hbEq.symm ▸ hk), hTotEq⟩, fun _ => rfl⟩

#assert_std3 brep_qssi_check_sector_face_parity_wp

/-! ## 7. `brep_qssi_check_all_wp` (`12`) -/

public theorem brep_qssi_check_all_wp (Γ : Env)
    (hSurfs : Γ.Has "brep_qssi_check_surfaces" brepQssiCheckSurfacesSpec)
    (hBr : Γ.Has "brep_qssi_check_branches" brepQssiCheckBranchesSpec)
    (hSec : Γ.Has "brep_qssi_check_edge_sectors" brepQssiCheckEdgeSectorsSpec)
    (hCB : Γ.Has "brep_qssi_check_cells_boundary" brepQssiCheckCellsBoundarySpec)
    (hPar : Γ.Has "brep_qssi_check_sector_face_parity" brepQssiCheckSectorFaceParitySpec) :
    ∀ xs m Q X, brepQssiCheckAllSpec xs m Q X →
      Func.wp Γ brep_qssi_check_all.body xs m Q X := by
  dsimp only [brep_qssi_check_all]
  rintro ⟨certPtr, ⟨⟩⟩ m Q X
    ⟨meta_, surfs, verts, branches, sectors, cells, faces, hCert, hQ⟩
  rcases hCert with ⟨pSurfs, pVerts, pBranches, pSectors, pCells, pFaces,
    hNS64, hNV64, hNB64, hNSec64, hNC64, hNF64, hOp64, hFl64, _, _,
    hNSEq, hNVEq, hNBEq, hNSecEq, hNCEq, hNFEq,
    lPS, lNS, lPV, lNV, lPB, lNB, lPSec, lNSec, lPC, lNC, lPF, lNF, lOp, lFl, _, _,
    hArrS, hArrV, hArrB, hArrSec, hArrC, hArrF⟩
  have hNS_nat : (BitVec.ofNat 64 meta_.nSurfs).toNat = surfs.length := by
    rw [bv64_ofNat_toNat_of_lt hNS64, hNSEq]
  have hNV_nat : (BitVec.ofNat 64 meta_.nVerts).toNat = verts.length := by
    rw [bv64_ofNat_toNat_of_lt hNV64, hNVEq]
  have hNB_nat : (BitVec.ofNat 64 meta_.nBranches).toNat = branches.length := by
    rw [bv64_ofNat_toNat_of_lt hNB64, hNBEq]
  have hNSec_nat : (BitVec.ofNat 64 meta_.nSectors).toNat = sectors.length := by
    rw [bv64_ofNat_toNat_of_lt hNSec64, hNSecEq]
  have hNC_nat : (BitVec.ofNat 64 meta_.nCells).toNat = cells.length := by
    rw [bv64_ofNat_toNat_of_lt hNC64, hNCEq]
  have hNF_nat : (BitVec.ofNat 64 meta_.nFaces).toNat = faces.length := by
    rw [bv64_ofNat_toNat_of_lt hNF64, hNFEq]
  have hOp_nat : (BitVec.ofNat 64 meta_.op).toNat = meta_.op := bv64_ofNat_toNat_of_lt hOp64
  have hFl_nat : (BitVec.ofNat 64 meta_.flags).toNat = meta_.flags := bv64_ofNat_toNat_of_lt hFl64
  dsimp only [Func.wp, brep_qssi_check_all_body]
  sym =>
    fsteps_nogrp
    ftactic => apply wp_load64_q2 lPS; sym => fsteps_nogrp; ftactic =>
    apply wp_load64_q2 lNS; sym => fsteps_nogrp; ftactic =>
    apply wp_load64_q2 lPV; sym => fsteps_nogrp; ftactic =>
    apply wp_load64_q2 lNV; sym => fsteps_nogrp; ftactic =>
    apply wp_load64_q2 lPB; sym => fsteps_nogrp; ftactic =>
    apply wp_load64_q2 lNB; sym => fsteps_nogrp; ftactic =>
    apply wp_load64_q2 lPSec; sym => fsteps_nogrp; ftactic =>
    apply wp_load64_q2 lNSec; sym => fsteps_nogrp; ftactic =>
    apply wp_load64_q2 lPC; sym => fsteps_nogrp; ftactic =>
    apply wp_load64_q2 lNC; sym => fsteps_nogrp; ftactic =>
    apply wp_load64_q2 lPF; sym => fsteps_nogrp; ftactic =>
    apply wp_load64_q2 lNF; sym => fsteps_nogrp; ftactic =>
    apply wp_load64_q2 lOp; sym => fsteps_nogrp; ftactic =>
    apply wp_load64_q2 lFl
    sym =>
      fsteps_nogrp
      · ftactic => exact Or.inr rfl
      · ftactic =>
          exact fail6_lt_le2 (lt_of_mod64_gt2 hOp64 hc) fun hOk => hOk.2.2.2.2.2.2.1
      · ftactic => exact Or.inr rfl
      · ftactic =>
          have hne : meta_.flags ≠ qssiCertActiveFlag := fun h =>
            hc (BitVec.eq_of_toNat_eq (hFl_nat.trans h))
          exact fail6_iff_q2 fun hOk => hne hOk.2.2.2.2.2.2.2.1
      ftactic =>
        rename_i hOpLeB
        have hOpLe : meta_.op ≤ 2 := le_of_not_mod64_gt2 hOp64 hOpLeB
        have hFlEq : meta_.flags = qssiCertActiveFlag := by
          have hn := congrArg BitVec.toNat hc; rwa [hFl_nat] at hn
        apply wp_call_of_spec; apply hSurfs
        dsimp only [vals, Arg.val, brepQssiCheckSurfacesSpec]
        refine ⟨surfs, hArrS, hNS_nat, ?_⟩
        intro rc1 hrc1 hiff1
        sym =>
          fsteps_nogrp
          · ftactic => exact Or.inr rfl
          · ftactic =>
              have hNot1 : ¬ QssiSurfsOk surfs := fun h => hc (hiff1.mpr h)
              exact fail6_iff_q2 fun hOk => hNot1 hOk.2.2.2.2.2.2.2.2.1
          ftactic =>
            have hOk1 : QssiSurfsOk surfs := hiff1.mp hc
            apply wp_call_of_spec; apply hBr
            dsimp only [vals, Arg.val, brepQssiCheckBranchesSpec]
            refine ⟨verts, branches, hArrV, hArrB, hNV_nat, hNB_nat, ?_⟩
            intro rc2 hrc2 hiff2
            rw [hNS_nat, hNSec_nat] at hiff2
            sym =>
              fsteps_nogrp
              · ftactic => exact Or.inr rfl
              · ftactic =>
                  have hNot2 : ¬ QssiBranchesOk verts branches surfs.length sectors.length :=
                    fun h => hc (hiff2.mpr h)
                  exact fail6_iff_q2 fun hOk => hNot2 hOk.2.2.2.2.2.2.2.2.2.1
              ftactic =>
                have hOk2 : QssiBranchesOk verts branches surfs.length sectors.length :=
                  hiff2.mp hc
                apply wp_call_of_spec; apply hSec
                dsimp only [vals, Arg.val, brepQssiCheckEdgeSectorsSpec]
                refine ⟨branches, sectors, hArrB, hArrSec, hNB_nat, hNSec_nat, ?_⟩
                intro rc3 hrc3 hiff3
                rw [hNC_nat, hNF_nat] at hiff3
                sym =>
                  fsteps_nogrp
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      have hNot3 : ¬ QssiEdgeSectorsOk branches sectors cells.length faces.length :=
                        fun h => hc (hiff3.mpr h)
                      exact fail6_iff_q2 fun hOk => hNot3 hOk.2.2.2.2.2.2.2.2.2.2.1
                  ftactic =>
                    have hOk3 : QssiEdgeSectorsOk branches sectors cells.length faces.length :=
                      hiff3.mp hc
                    apply wp_call_of_spec; apply hCB
                    dsimp only [vals, Arg.val, brepQssiCheckCellsBoundarySpec]
                    refine ⟨cells, faces, hArrC, hArrF, hNC_nat, hNF_nat, ?_⟩
                    intro rc4 hrc4 hiff4
                    rw [hNS_nat, hOp_nat] at hiff4
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hNot4 : ¬ QssiCellsBoundaryOk cells faces surfs.length meta_.op :=
                            fun h => hc (hiff4.mpr h)
                          exact fail6_iff_q2 fun hOk => hNot4 hOk.2.2.2.2.2.2.2.2.2.2.2.1
                      ftactic =>
                        have hOk4 : QssiCellsBoundaryOk cells faces surfs.length meta_.op :=
                          hiff4.mp hc
                        apply wp_call_of_spec; apply hPar
                        dsimp only [vals, Arg.val, brepQssiCheckSectorFaceParitySpec]
                        refine ⟨branches, sectors, faces, hArrB, hArrSec, hArrF,
                          hNB_nat, hNSec_nat, hNF_nat, ?_⟩
                        intro rc5 hrc5 hiff5
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact Or.inr rfl
                          · ftactic =>
                              have hNot5 : ¬ QssiSectorFaceParityOk branches sectors faces :=
                                fun h => hc (hiff5.mpr h)
                              exact fail6_iff_q2 fun hOk => hNot5 hOk.2.2.2.2.2.2.2.2.2.2.2.2
                          · ftactic => exact Or.inl rfl
                          · ftactic =>
                              have hOk5 : QssiSectorFaceParityOk branches sectors faces :=
                                hiff5.mp hc
                              exact ⟨fun _ => ⟨hNSEq, hNVEq, hNBEq, hNSecEq, hNCEq, hNFEq,
                                hOpLe, hFlEq, hOk1, hOk2, hOk3, hOk4, hOk5⟩, fun _ => rfl⟩

#assert_std3 brep_qssi_check_all_wp

/-! ## 8. Closed `SegCert`, `ModuleOk`, & `QbeUnit` (`brepQuadricSsiUnit`) -/

@[expose] public def brepQuadricSsiEnv : Env :=
  Env.ofTable brepQuadricSsiCertSpecs

public theorem brepQuadricSsiSegCert :
    SegCert [] brepQuadricSsiCert_fns brepQuadricSsiCertSpecs := by
  intro Γ _ hOwn
  have hJet : Γ.Has "brep_qssi_sector_jet_lt" brepQssiSectorJetLtSpec :=
    hOwn.has (e := ⟨"brep_qssi_sector_jet_lt", [i64, i64], [i64],
      brepQssiSectorJetLtSpec, false⟩)
      (by simp [brepQuadricSsiCertSpecs]) (by xfree)
  have hSurf : Γ.Has "brep_qssi_check_surfaces" brepQssiCheckSurfacesSpec :=
    hOwn.has (e := ⟨"brep_qssi_check_surfaces", [i64, i64], [i64],
      brepQssiCheckSurfacesSpec, false⟩)
      (by simp [brepQuadricSsiCertSpecs]) (by xfree)
  have hVDeg : Γ.Has "brep_qssi_check_vert_deg" brepQssiCheckVertDegSpec :=
    hOwn.has (e := ⟨"brep_qssi_check_vert_deg", [i64, i64, i64, i64], [i64],
      brepQssiCheckVertDegSpec, false⟩)
      (by simp [brepQuadricSsiCertSpecs]) (by xfree)
  have hVerts : Γ.Has "brep_qssi_check_verts" brepQssiCheckVertsSpec :=
    hOwn.has (e := ⟨"brep_qssi_check_verts", [i64, i64, i64, i64, i64], [i64],
      brepQssiCheckVertsSpec, false⟩)
      (by simp [brepQuadricSsiCertSpecs]) (by xfree)
  have hBr : Γ.Has "brep_qssi_check_branches" brepQssiCheckBranchesSpec :=
    hOwn.has (e := ⟨"brep_qssi_check_branches", [i64, i64, i64, i64, i64, i64], [i64],
      brepQssiCheckBranchesSpec, false⟩)
      (by simp [brepQuadricSsiCertSpecs]) (by xfree)
  have hOne : Γ.Has "brep_qssi_check_one_branch_sectors" brepQssiCheckOneBranchSectorsSpec :=
    hOwn.has (e := ⟨"brep_qssi_check_one_branch_sectors", [i64, i64, i64, i64, i64, i64], [i64],
      brepQssiCheckOneBranchSectorsSpec, false⟩)
      (by simp [brepQuadricSsiCertSpecs]) (by xfree)
  have hSec : Γ.Has "brep_qssi_check_edge_sectors" brepQssiCheckEdgeSectorsSpec :=
    hOwn.has (e := ⟨"brep_qssi_check_edge_sectors", [i64, i64, i64, i64, i64, i64], [i64],
      brepQssiCheckEdgeSectorsSpec, false⟩)
      (by simp [brepQuadricSsiCertSpecs]) (by xfree)
  have hCells : Γ.Has "brep_qssi_check_cells" brepQssiCheckCellsSpec :=
    hOwn.has (e := ⟨"brep_qssi_check_cells", [i64, i64, i64], [i64],
      brepQssiCheckCellsSpec, false⟩)
      (by simp [brepQuadricSsiCertSpecs]) (by xfree)
  have hCB : Γ.Has "brep_qssi_check_cells_boundary" brepQssiCheckCellsBoundarySpec :=
    hOwn.has (e := ⟨"brep_qssi_check_cells_boundary", [i64, i64, i64, i64, i64, i64], [i64],
      brepQssiCheckCellsBoundarySpec, false⟩)
      (by simp [brepQuadricSsiCertSpecs]) (by xfree)
  have hBrPar : Γ.Has "brep_qssi_check_branch_parity" brepQssiCheckBranchParitySpec :=
    hOwn.has (e := ⟨"brep_qssi_check_branch_parity", [i64, i64, i64, i64, i64], [i64],
      brepQssiCheckBranchParitySpec, false⟩)
      (by simp [brepQuadricSsiCertSpecs]) (by xfree)
  have hPar : Γ.Has "brep_qssi_check_sector_face_parity" brepQssiCheckSectorFaceParitySpec :=
    hOwn.has (e := ⟨"brep_qssi_check_sector_face_parity", [i64, i64, i64, i64, i64, i64], [i64],
      brepQssiCheckSectorFaceParitySpec, false⟩)
      (by simp [brepQuadricSsiCertSpecs]) (by xfree)
  simp only [TableImpl, brepQuadricSsiCert_fns, brepQuadricSsiCertSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, brep_qssi_sector_jet_lt_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qssi_check_surfaces_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qssi_check_vert_deg_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qssi_check_verts_wp Γ hVDeg⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qssi_check_branches_wp Γ hVerts⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qssi_check_one_branch_sectors_wp Γ hJet⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qssi_check_edge_sectors_wp Γ hOne⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qssi_check_cells_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qssi_check_cells_boundary_wp Γ hCells⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qssi_check_branch_parity_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qssi_check_sector_face_parity_wp Γ hBrPar⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qssi_check_all_wp Γ hSurf hBr hSec hCB hPar⟩,
    trivial⟩

public theorem brepQuadricSsiCertMod_checkAcyclic :
    brepQuadricSsiCertMod.checkAcyclic = true := by
  decide +kernel

public theorem brepQuadricSsiCert_allFns_wf :
    AllFns Fn.Wf brepQuadricSsiCertMod.fns := by
  simp only [AllFns, brepQuadricSsiCertMod, brepQuadricSsiCert_fns]
  exact ⟨brep_qssi_sector_jet_lt_wf, brep_qssi_check_surfaces_wf,
    brep_qssi_check_vert_deg_wf, brep_qssi_check_verts_wf,
    brep_qssi_check_branches_wf, brep_qssi_check_one_branch_sectors_wf,
    brep_qssi_check_edge_sectors_wf, brep_qssi_check_cells_wf,
    brep_qssi_check_cells_boundary_wf, brep_qssi_check_branch_parity_wf,
    brep_qssi_check_sector_face_parity_wf, brep_qssi_check_all_wf, trivial⟩

public theorem brepQuadricSsiCertSpecs_sigs :
    brepQuadricSsiCertSpecs.map SpecEntry.sig = brepQuadricSsiCertMod.fns.map Fn.sig := by
  rfl

public theorem brepQuadricSsiCertMod_ok :
    ModuleOk brepQuadricSsiEnv brepQuadricSsiCertMod :=
  ModuleOk.ofCanonicalSigs brepQuadricSsiCertMod_checkAcyclic brepQuadricSsiCert_allFns_wf
    brepQuadricSsiCertSpecs_sigs fun Γ hSat => brepQuadricSsiSegCert Γ (Env.Sat.nil Γ) hSat

@[expose] public def brepQuadricSsiUnit : QbeUnit :=
  ⟨brepQuadricSsiCertMod, brepQuadricSsiEnv, brepQuadricSsiCertMod_ok⟩

#assert_std3 brepQuadricSsiEnv
#assert_std3 brepQuadricSsiSegCert
#assert_std3 brepQuadricSsiCertMod_checkAcyclic
#assert_std3 brepQuadricSsiCert_allFns_wf
#assert_std3 brepQuadricSsiCertSpecs_sigs
#assert_std3 brepQuadricSsiCertMod_ok
#assert_std3 brepQuadricSsiUnit

end LeanQbe.T.Examples.BRep.Proofs
