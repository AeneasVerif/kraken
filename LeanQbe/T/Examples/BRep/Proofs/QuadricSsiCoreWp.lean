/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.QuadricSsiCert
public import LeanQbe.T.Examples.BRep.Spec.QuadricSsiCert
public import LeanQbe.T.Examples.BRep.Proofs.QuadricSsiMath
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
# FrameCalc V2.10 Core WP Proofs for Phase 5b 3D Quadric/Torus SSI Certifier
  (`BRep/Proofs/QuadricSsiCoreWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0` `maxHeartbeats` overrides, `100%` `#assert_std3`) WP proofs for functions `1`–`6`
of `BRep/Src/QuadricSsiCert.lean`:
1. `brep_qssi_sector_jet_lt_wp`
2. `brep_qssi_check_surfaces_wp`
3. `brep_qssi_check_vert_deg_wp`
4. `brep_qssi_check_verts_wp`
5. `brep_qssi_check_branches_wp`
6. `brep_qssi_check_one_branch_sectors_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Index64
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.QuadricSsiCert
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Private Load, BitVec, & Loop Micro-Helpers -/

private theorem wp_load32_qs {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem wp_load64_qs {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem mod32_64_eq {n : Nat} (hn : n < 2 ^ 32) : n % 2 ^ 32 % 2 ^ 64 = n := by
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide))]

private theorem bv32_zext64_toNat_qs (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, mod32_64_eq hn]

private theorem lt_of_mod32_gt {n b : Nat} (hn : n < 2 ^ 32)
    (hc : b < n % 2 ^ 32 % 2 ^ 64) : b < n := by rwa [mod32_64_eq hn] at hc

private theorem le_of_not_mod32_gt {n b : Nat} (hn : n < 2 ^ 32)
    (hc : ¬ b < n % 2 ^ 32 % 2 ^ 64) : n ≤ b := by
  rw [mod32_64_eq hn] at hc; exact Nat.le_of_not_lt hc

private theorem lt_of_mod32_lt {n b : Nat} (hn : n < 2 ^ 32)
    (hc : n % 2 ^ 32 % 2 ^ 64 < b) : n < b := by rwa [mod32_64_eq hn] at hc

private theorem le_of_not_mod32_lt {n b : Nat} (hn : n < 2 ^ 32)
    (hc : ¬ n % 2 ^ 32 % 2 ^ 64 < b) : b ≤ n := by
  rw [mod32_64_eq hn] at hc; exact Nat.le_of_not_lt hc

private theorem le_of_mod32_ge {n b : Nat} (hn : n < 2 ^ 32)
    (hc : b ≤ n % 2 ^ 32 % 2 ^ 64) : b ≤ n := by rwa [mod32_64_eq hn] at hc

private theorem lt_of_not_mod32_ge {n b : Nat} (hn : n < 2 ^ 32)
    (hc : ¬ b ≤ n % 2 ^ 32 % 2 ^ 64) : n < b := by
  rw [mod32_64_eq hn] at hc; exact Nat.lt_of_not_le hc

private theorem lt_of_mod64_gt {n b : Nat} (hn : n < 2 ^ 64) (hc : b < n % 2 ^ 64) : b < n := by
  rwa [Nat.mod_eq_of_lt hn] at hc

private theorem le_of_not_mod64_gt {n b : Nat} (hn : n < 2 ^ 64)
    (hc : ¬ b < n % 2 ^ 64) : n ≤ b := by
  rw [Nat.mod_eq_of_lt hn] at hc; exact Nat.le_of_not_lt hc

private theorem lt_of_mod64_lt {n b : Nat} (hn : n < 2 ^ 64) (hc : n % 2 ^ 64 < b) : n < b := by
  rwa [Nat.mod_eq_of_lt hn] at hc

private theorem le_of_not_mod64_lt {n b : Nat} (hn : n < 2 ^ 64)
    (hc : ¬ n % 2 ^ 64 < b) : b ≤ n := by
  rw [Nat.mod_eq_of_lt hn] at hc; exact Nat.le_of_not_lt hc

private theorem ofNat64_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have hn := congrArg BitVec.toNat h
  rwa [bv64_ofNat_toNat_of_lt ha, bv64_ofNat_toNat_of_lt hb] at hn

private theorem eq_zero_of_bv_eq0 {x : BitVec 64} {n : Nat} (hN : x.toNat = n)
    (hc : x = (0 : BitVec 64)) : n = 0 := by rw [← hN, hc]; rfl

private theorem pos_of_bv_ne0 {x : BitVec 64} {n : Nat} (hN : x.toNat = n)
    (hc : x ≠ (0 : BitVec 64)) : 1 ≤ n :=
  Nat.pos_of_ne_zero fun h0 => hc (BitVec.eq_of_toNat_eq (hN.trans h0))

private theorem raw_sub64_eq {a b : BitVec 64} (hle : a.toNat ≤ b.toNat) :
    (2 ^ 64 - a.toNat + b.toNat) % 2 ^ 64 = b.toNat - a.toNat :=
  (BitVec.toNat_sub b a).symm.trans (bv64_sub_toNat hle)

private theorem bv64_mul32_qs (base i : BitVec 64) :
    base + i * (32 : BitVec 64) = base + BitVec.ofNat 64 (32 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (32 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat, Nat.mul_comm]

private theorem bv64_mul64_qs (base i : BitVec 64) :
    base + i * (64 : BitVec 64) = base + BitVec.ofNat 64 (64 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (64 : BitVec 64).toNat = 64 from rfl, BitVec.toNat_ofNat, Nat.mul_comm]

private theorem qssiZeroInI64 : qssiInI64Range 0 := ⟨by decide, by decide⟩

private theorem bv64_ofInt_toInt_qs {v : Int} (hv : qssiInI64Range v) :
    (BitVec.ofInt 64 v).toInt = v :=
  BitVec.toInt_ofInt_eq_self (by decide) hv.1 hv.2

private theorem bv64_ofInt_eq_iff_qs {a b : Int}
    (ha : qssiInI64Range a) (hb : qssiInI64Range b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b :=
  ⟨fun h => by
    have hi := congrArg BitVec.toInt h
    rwa [bv64_ofInt_toInt_qs ha, bv64_ofInt_toInt_qs hb] at hi,
   fun h => h ▸ rfl⟩

private theorem bv64_ofInt_eq_zero_iff_qs {v : Int} (hv : qssiInI64Range v) :
    BitVec.ofInt 64 v = 0#64 ↔ v = 0 :=
  bv64_ofInt_eq_iff_qs hv qssiZeroInI64

private theorem bv64_ofInt_slt_true_iff_qs {a b : Int}
    (ha : qssiInI64Range a) (hb : qssiInI64Range b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = true ↔ a < b := by
  rw [BitVec.slt_iff_toInt_lt, bv64_ofInt_toInt_qs ha, bv64_ofInt_toInt_qs hb]

private theorem bv64_ofInt_slt_false_iff_qs {a b : Int}
    (ha : qssiInI64Range a) (hb : qssiInI64Range b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = false ↔ b ≤ a := by
  rw [← Bool.not_eq_true, bv64_ofInt_slt_true_iff_qs ha hb, Int.not_lt]

private theorem bv64_ofInt_sle_true_iff_qs {a b : Int}
    (ha : qssiInI64Range a) (hb : qssiInI64Range b) :
    (BitVec.ofInt 64 a).sle (BitVec.ofInt 64 b) = true ↔ a ≤ b := by
  rw [BitVec.sle_iff_toInt_le, bv64_ofInt_toInt_qs ha, bv64_ofInt_toInt_qs hb]

private theorem bv64_ofInt_sle_false_iff_qs {a b : Int}
    (ha : qssiInI64Range a) (hb : qssiInI64Range b) :
    (BitVec.ofInt 64 a).sle (BitVec.ofInt 64 b) = false ↔ b < a := by
  rw [← Bool.not_eq_true, bv64_ofInt_sle_true_iff_qs ha hb, Int.not_le]

private theorem bv64_ofInt_mul_qs (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
  (BitVec.ofInt_mul a b).symm

private theorem bv64_ofInt_sub_qs (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

private theorem bv64_shift_1m_iff_qs {v : Int} (hv : qssiInI64Range v) :
    ((BitVec.ofInt 64 v).toNat + BitVec.toNat (1048576 : BitVec 64)) % 2 ^ 64 ≤
      BitVec.toNat (2097152 : BitVec 64) ↔ qssiCoordBounded v := by
  rw [← BitVec.toNat_add, show BitVec.toNat (2097152 : BitVec 64) = 2097152 from rfl]
  let b : BitVec 64 := 1048576
  let x : BitVec 64 := BitVec.ofInt 64 v + b
  have hbEq : b = BitVec.ofInt 64 1048576 := rfl
  unfold qssiCoordBounded
  dsimp only [qssiMaxCoord, qssiMaxCoordNat]
  constructor
  · intro hle
    have hx : x = BitVec.ofInt 64 (x.toNat : Int) := by
      rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hvBv : BitVec.ofInt 64 v = BitVec.ofInt 64 ((x.toNat : Int) - 1048576) := by
      rw [← bv64_ofInt_sub_qs, ← hx, ← hbEq]
      exact (BitVec.add_sub_cancel (BitVec.ofInt 64 v) b).symm
    have hlo : (-1048576 : Int) ≤ (x.toNat : Int) - 1048576 :=
      Int.sub_le_sub_right (Int.natCast_nonneg x.toNat) 1048576
    have hhi : (x.toNat : Int) - 1048576 ≤ 1048576 :=
      Int.sub_le_sub_right (Int.ofNat_le.mpr hle) 1048576
    have hvEq : v = (x.toNat : Int) - 1048576 :=
      (bv64_ofInt_eq_iff_qs hv
        ⟨Int.le_trans (by decide) hlo, Int.lt_of_le_of_lt hhi (by decide)⟩).mp hvBv
    exact hvEq ▸ ⟨hlo, hhi⟩
  · rintro ⟨hlo, hhi⟩
    have hw0 : (0 : Int) ≤ v + 1048576 := by
      have := Int.add_le_add_right hlo 1048576; simpa using this
    have hwhi : v + 1048576 ≤ (2097152 : Nat) := Int.add_le_add_right hhi 1048576
    have hwEq : ((v + 1048576).toNat : Int) = v + 1048576 := Int.toNat_of_nonneg hw0
    have hxEq : x = BitVec.ofNat 64 (v + 1048576).toNat := by
      dsimp only [x]; rw [hbEq, ← BitVec.ofInt_add, ← hwEq, BitVec.ofInt_natCast]; rfl
    have hleNat : (v + 1048576).toNat ≤ 2097152 := Int.ofNat_le.mp (hwEq.symm ▸ hwhi)
    change x.toNat ≤ 2097152
    rw [hxEq, bv64_ofNat_toNat_of_lt (Nat.lt_of_le_of_lt hleNat (by decide))]
    exact hleNat

private theorem bv64_shift_not_gt_1m_qs {v : Int} (hv : qssiInI64Range v)
    (h : ¬ BitVec.toNat (2097152 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (1048576 : BitVec 64)) % 2 ^ 64) :
    qssiCoordBounded v :=
  (bv64_shift_1m_iff_qs hv).mp (Nat.le_of_not_lt h)

private theorem bv64_shift_gt_1m_qs {v : Int} (hv : qssiInI64Range v)
    (h : BitVec.toNat (2097152 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (1048576 : BitVec 64)) % 2 ^ 64) :
    ¬ qssiCoordBounded v :=
  fun hb => Nat.not_le_of_lt h ((bv64_shift_1m_iff_qs hv).mpr hb)

private theorem zext32_eq_iff_qs {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = BitVec.zeroExtend 64 (BitVec.ofNat 32 b) ↔
      a = b :=
  ⟨fun h => by
    have hn := congrArg BitVec.toNat h
    rwa [bv32_zext64_toNat_qs a ha, bv32_zext64_toNat_qs b hb] at hn,
   fun h => h ▸ rfl⟩

private theorem zext32_eq_bv_iff_qs {a : Nat} {b : BitVec 64} (ha : a < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = b ↔ a = b.toNat :=
  ⟨fun h => by have hn := congrArg BitVec.toNat h; rwa [bv32_zext64_toNat_qs a ha] at hn,
   fun h => BitVec.eq_of_toNat_eq (by rw [bv32_zext64_toNat_qs a ha]; exact h)⟩

private theorem bv64_or_eq_zero_iff_qs (x y : BitVec 64) :
    (x ||| y) = 0#64 ↔ x = 0#64 ∧ y = 0#64 := by
  constructor
  · intro h
    refine ⟨BitVec.eq_of_getElem_eq fun k hk => ?_, BitVec.eq_of_getElem_eq fun k hk => ?_⟩ <;>
    · have h1 := congrArg (fun b : BitVec 64 => b[k]'hk) h
      simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at h1 ⊢
      first | exact h1.1 | exact h1.2
  · rintro ⟨rfl, rfl⟩; rfl

private theorem bv64_and1_eq_zero_iff_qs (x : BitVec 64) :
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

private theorem fail0_iff_qs {P : Prop} (hNot : ¬ P) :
    (0#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hNot hp)⟩

private theorem fail6_iff_qs {P : Prop} (hNot : ¬ P) :
    (6#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hNot hp)⟩

private theorem fail6_lt_le {P : Prop} {a b : Nat} (hlt : a < b) (hle : P → b ≤ a) :
    (6#64 : BitVec 64) = 1#64 ↔ P :=
  fail6_iff_qs fun hp => Nat.not_le_of_lt hlt (hle hp)

private theorem fail6_le_lt {P : Prop} {a b : Nat} (hle : b ≤ a) (hlt : P → a < b) :
    (6#64 : BitVec 64) = 1#64 ↔ P :=
  fail6_iff_qs fun hp => Nat.not_le_of_lt (hlt hp) hle

private theorem fail6_of_bv_eq0 {P : Prop} {x : BitVec 64} {n : Nat}
    (hN : x.toNat = n) (hc : x = (0 : BitVec 64)) (hPos : P → 1 ≤ n) :
    (6#64 : BitVec 64) = 1#64 ↔ P :=
  fail6_iff_qs fun hp => Nat.not_le_of_lt (by rw [eq_zero_of_bv_eq0 hN hc]; decide) (hPos hp)

private theorem fail6_int_le_lt {P : Prop} {a b : Int} (hle : b ≤ a) (hlt : P → a < b) :
    (6#64 : BitVec 64) = 1#64 ↔ P :=
  fail6_iff_qs fun hp => Int.not_le.mpr (hlt hp) hle

private theorem loop_step_toNat {i : BitVec 64} {n : Nat}
    (hiLt : i.toNat < n) (hn : n < 2 ^ 64) : (i + 1#64).toNat = i.toNat + 1 :=
  bv64_add1_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hiLt) hn)

private theorem loop_mu_dec {i : BitVec 64} {n : Nat}
    (hiLt : i.toNat < n) (hn : n < 2 ^ 64) : n - (i + 1#64).toNat < n - i.toNat := by
  rw [loop_step_toNat hiLt hn]; exact Nat.sub_lt_sub_left hiLt (Nat.lt_succ_self _)

private theorem loop_step_le {i : BitVec 64} {n : Nat}
    (hiLt : i.toNat < n) (hn : n < 2 ^ 64) : (i + 1#64).toNat ≤ n := by
  rw [loop_step_toNat hiLt hn]; exact Nat.succ_le_of_lt hiLt

private theorem loop_inv_ext {n : Nat} {P : (k : Nat) → k < n → Prop}
    {i : BitVec 64} (hiLt : i.toNat < n) (hn : n < 2 ^ 64)
    (hPrev : ∀ (k : Nat) (hk : k < n), k < i.toNat → P k hk) (hCur : P i.toNat hiLt) :
    ∀ (k : Nat) (hk : k < n), k < (i + 1#64).toNat → P k hk := by
  intro k hk hkl
  rw [loop_step_toNat hiLt hn] at hkl
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hkl) with hlt | rfl
  · exact hPrev k hk hlt
  · exact hCur

private theorem loop_exit_eq {i : BitVec 64} {n : Nat}
    (hiLe : i.toNat ≤ n) (hNotLt : ¬ i.toNat < n) : i.toNat = n :=
  Nat.le_antisymm hiLe (Nat.le_of_not_lt hNotLt)

private theorem surfArr_at_bv {p : BitVec 64} {xs : List QssiSurfModel} {m : Mem 64}
    (hArr : QssiSurfArrayAt p xs m) (k : BitVec 64) (hk : k.toNat < xs.length) :
    QssiSurfAt (p + k * (64 : BitVec 64)) (xs[k.toNat]'hk) m := by
  rw [bv64_mul64_qs]; exact hArr.2 k.toNat hk

private theorem vertArr_at_bv {p : BitVec 64} {xs : List QssiVertModel} {m : Mem 64}
    (hArr : QssiVertArrayAt p xs m) (k : BitVec 64) (hk : k.toNat < xs.length) :
    QssiVertAt (p + k * (32 : BitVec 64)) (xs[k.toNat]'hk) m := by
  rw [bv64_mul32_qs]; exact hArr.2 k.toNat hk

private theorem branchArr_at_bv {p : BitVec 64} {xs : List QssiBranchModel} {m : Mem 64}
    (hArr : QssiBranchArrayAt p xs m) (k : BitVec 64) (hk : k.toNat < xs.length) :
    QssiBranchAt (p + k * (64 : BitVec 64)) (xs[k.toNat]'hk) m := by
  rw [bv64_mul64_qs]; exact hArr.2 k.toNat hk

private theorem sectorArr_at_idx {p : BitVec 64} {xs : List QssiSectorModel} {m : Mem 64}
    (hArr : QssiSectorArrayAt p xs m) (k : BitVec 64) {idx : Nat}
    (hEq : k.toNat = idx) (hk : idx < xs.length) :
    QssiSectorAt (p + k * (64 : BitVec 64)) (xs[idx]'hk) m := by
  rw [bv64_mul64_qs, hEq]; exact hArr.2 idx hk

/-! ## 2. `brep_qssi_sector_jet_lt_wp` (`1`) -/

private theorem qssiHalfPlane_lt64 (tx ty : Int) : qssiHalfPlane tx ty < 2 ^ 64 := by
  unfold qssiHalfPlane; split <;> decide

private theorem qssiHalfPlane_eq_zero_iff (tx ty : Int) :
    qssiHalfPlane tx ty = 0 ↔ (0 < ty ∨ (ty = 0 ∧ 0 < tx)) := by
  unfold qssiHalfPlane; split <;> simp [*]

private theorem qssiHalfPlane_eq_one_iff (tx ty : Int) :
    qssiHalfPlane tx ty = 1 ↔ ¬ (0 < ty ∨ (ty = 0 ∧ 0 < tx)) := by
  unfold qssiHalfPlane; split <;> simp [*]

private theorem halfPlane_one_of_le_le {tx ty : Int} (hy : ty ≤ 0) (hx : tx ≤ 0) :
    qssiHalfPlane tx ty = 1 :=
  (qssiHalfPlane_eq_one_iff tx ty).mpr fun h =>
    h.elim (Int.not_lt.mpr hy) fun ⟨_, htx⟩ => Int.not_lt.mpr hx htx

private theorem halfPlane_one_of_le_ne {tx ty : Int} (hy : ty ≤ 0) (hne : ty ≠ 0) :
    qssiHalfPlane tx ty = 1 :=
  (qssiHalfPlane_eq_one_iff tx ty).mpr fun h =>
    h.elim (Int.not_lt.mpr hy) fun ⟨hty0, _⟩ => hne hty0

public theorem brep_qssi_sector_jet_lt_wp (Γ : Env) :
    ∀ xs m Q X, brepQssiSectorJetLtSpec xs m Q X →
      Func.wp Γ brep_qssi_sector_jet_lt.body xs m Q X := by
  dsimp only [brep_qssi_sector_jet_lt]
  rintro ⟨aPtr, bPtr, ⟨⟩⟩ m Q X ⟨a, b, hA, hB, haBnd, hbBnd, hQ⟩
  rcases hA with ⟨_, _, _, _, _, haxR, hayR, hakR, _, _, _, _, _, _, _, _, lax, lay, lak, _, _⟩
  rcases hB with ⟨_, _, _, _, _, hbxR, hbyR, hbkR, _, _, _, _, _, _, _, _, lbx, lby, lbk, _, _⟩
  have h0R := qssiZeroInI64
  have hCrR : qssiInI64Range (a.tx * b.ty - a.ty * b.tx) :=
    qssiSectorJetLt_cross_in_i64 haBnd hbBnd
  have hHa64 := qssiHalfPlane_lt64 a.tx a.ty
  have hHb64 := qssiHalfPlane_lt64 b.tx b.ty
  have hCrEq : BitVec.ofInt 64 a.tx * BitVec.ofInt 64 b.ty -
      BitVec.ofInt 64 a.ty * BitVec.ofInt 64 b.tx =
      BitVec.ofInt 64 (a.tx * b.ty - a.ty * b.tx) := by
    rw [bv64_ofInt_mul_qs, bv64_ofInt_mul_qs, bv64_ofInt_sub_qs]
  dsimp only [Func.wp, brep_qssi_sector_jet_lt_body]
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_qs lax; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_qs lay; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_qs lbx; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_qs lby; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_qs lak; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_qs lbk
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_join_group (ts := [i64])
        (P := fun (ha, ()) ml => m = ml ∧ ha = BitVec.ofNat 64 (qssiHalfPlane a.tx a.ty))
      · rintro _J0 ⟨ha, ⟨⟩⟩ ml ⟨rfl, rfl⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_join_group (ts := [i64])
              (P := fun (hb, ()) ml =>
                m = ml ∧ hb = BitVec.ofNat 64 (qssiHalfPlane b.tx b.ty))
            · rintro _J1 ⟨hb, ⟨⟩⟩ ml ⟨rfl, rfl⟩
              sym =>
                fsteps_nogrp
                · ftactic => exact Or.inl rfl
                · ftactic =>
                    have hlt : qssiHalfPlane a.tx a.ty < qssiHalfPlane b.tx b.ty := by
                      rwa [Nat.mod_eq_of_lt hHa64, Nat.mod_eq_of_lt hHb64] at hc
                    have hne := Nat.ne_of_lt hlt
                    exact ⟨fun _ => by unfold qssiSectorJetLt; simp [hne, hlt], fun _ => rfl⟩
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    rename_i hneBv
                    have hge : qssiHalfPlane b.tx b.ty ≤ qssiHalfPlane a.tx a.ty := by
                      rw [Nat.mod_eq_of_lt hHa64, Nat.mod_eq_of_lt hHb64] at hc
                      exact Nat.le_of_not_lt hc
                    have hne : qssiHalfPlane a.tx a.ty ≠ qssiHalfPlane b.tx b.ty := fun hEq =>
                      hneBv (hEq ▸ rfl)
                    exact fail0_iff_qs fun h => by
                      unfold qssiSectorJetLt at h; simp [hne] at h
                      exact Nat.not_le_of_lt h hge
                · ftactic => exact Or.inl rfl
                · ftactic =>
                    have hEqH := ofNat64_inj hHa64 hHb64 (by assumption)
                    have hslt : (0#64 : BitVec 64).slt
                        (BitVec.ofInt 64 a.tx * BitVec.ofInt 64 b.ty -
                          BitVec.ofInt 64 a.ty * BitVec.ofInt 64 b.tx) = true := hc
                    rw [hCrEq] at hslt
                    have hpos := (bv64_ofInt_slt_true_iff_qs h0R hCrR).mp hslt
                    have hnz : a.tx * b.ty - a.ty * b.tx ≠ 0 := Int.ne_of_gt hpos
                    exact ⟨fun _ => by
                      unfold qssiSectorJetLt; simp only [hEqH, ne_eq, not_true_eq_false, ↓reduceIte,
                        hnz, not_false_eq_true]
                      exact hpos, fun _ => rfl⟩
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hEqH := ofNat64_inj hHa64 hHb64 (by assumption)
                    have hslt : (BitVec.ofInt 64 a.tx * BitVec.ofInt 64 b.ty -
                          BitVec.ofInt 64 a.ty * BitVec.ofInt 64 b.tx).slt 0#64 = true := hc
                    rw [hCrEq] at hslt
                    have hneg := (bv64_ofInt_slt_true_iff_qs hCrR h0R).mp hslt
                    have hnz : a.tx * b.ty - a.ty * b.tx ≠ 0 := Int.ne_of_lt hneg
                    exact fail0_iff_qs fun h => by
                      unfold qssiSectorJetLt at h; simp [hEqH, hnz] at h
                      exact Int.not_le.mpr hneg (Int.le_of_lt (Int.sub_pos_of_lt h))
                · ftactic => exact Or.inl rfl
                · ftactic =>
                    rename_i hEqBv h1 h2
                    have hEqH := ofNat64_inj hHa64 hHb64 hEqBv
                    rw [hCrEq] at h1 h2
                    have hCr0 := Int.le_antisymm
                      ((bv64_ofInt_slt_false_iff_qs hCrR h0R).mp h2)
                      ((bv64_ofInt_slt_false_iff_qs h0R hCrR).mp h1)
                    have hkLt := (bv64_ofInt_slt_true_iff_qs hakR hbkR).mp hc
                    exact ⟨fun _ => by unfold qssiSectorJetLt; simp [hEqH, hCr0, hkLt],
                      fun _ => rfl⟩
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    rename_i hEqBv h1 h2
                    have hEqH := ofNat64_inj hHa64 hHb64 hEqBv
                    rw [hCrEq] at h1 h2
                    have hCr0 := Int.le_antisymm
                      ((bv64_ofInt_slt_false_iff_qs hCrR h0R).mp h2)
                      ((bv64_ofInt_slt_false_iff_qs h0R hCrR).mp h1)
                    have hkGe := (bv64_ofInt_slt_false_iff_qs hakR hbkR).mp hc
                    exact fail0_iff_qs fun h => by
                      unfold qssiSectorJetLt at h; simp [hEqH, hCr0] at h
                      exact Int.not_le.mpr h hkGe
            · intro J1 hJ1
              sym =>
                fsteps
                · ftactic =>
                    have hbyPos := (bv64_ofInt_slt_true_iff_qs h0R hbyR).mp hc
                    exact ⟨rfl, by rw [(qssiHalfPlane_eq_zero_iff _ _).mpr (Or.inl hbyPos)]; rfl⟩
                · ftactic =>
                    rename_i hby0Bv
                    have hby0 := (bv64_ofInt_eq_zero_iff_qs hbyR).mp hby0Bv
                    have hbxPos := (bv64_ofInt_slt_true_iff_qs h0R hbxR).mp hc
                    have hb0 := (qssiHalfPlane_eq_zero_iff b.tx b.ty).mpr (Or.inr ⟨hby0, hbxPos⟩)
                    exact ⟨rfl, by rw [hb0]; rfl⟩
                · ftactic =>
                    rename_i hbyLeBv _
                    have hbyLe := (bv64_ofInt_slt_false_iff_qs h0R hbyR).mp hbyLeBv
                    have hbxLe := (bv64_ofInt_slt_false_iff_qs h0R hbxR).mp hc
                    exact ⟨rfl, by rw [halfPlane_one_of_le_le hbyLe hbxLe]; rfl⟩
                · ftactic =>
                    rename_i hbyLeBv
                    have hbyLe := (bv64_ofInt_slt_false_iff_qs h0R hbyR).mp hbyLeBv
                    have hbyNe : b.ty ≠ 0 := fun h => hc ((bv64_ofInt_eq_zero_iff_qs hbyR).mpr h)
                    exact ⟨rfl, by rw [halfPlane_one_of_le_ne hbyLe hbyNe]; rfl⟩
      · intro J0 hJ0
        sym =>
          fsteps
          · ftactic =>
              have hayPos := (bv64_ofInt_slt_true_iff_qs h0R hayR).mp hc
              exact ⟨rfl, by rw [(qssiHalfPlane_eq_zero_iff _ _).mpr (Or.inl hayPos)]; rfl⟩
          · ftactic =>
              rename_i hay0Bv
              have hay0 := (bv64_ofInt_eq_zero_iff_qs hayR).mp hay0Bv
              have haxPos := (bv64_ofInt_slt_true_iff_qs h0R haxR).mp hc
              have ha0 := (qssiHalfPlane_eq_zero_iff a.tx a.ty).mpr (Or.inr ⟨hay0, haxPos⟩)
              exact ⟨rfl, by rw [ha0]; rfl⟩
          · ftactic =>
              rename_i hayLeBv _
              have hayLe := (bv64_ofInt_slt_false_iff_qs h0R hayR).mp hayLeBv
              have haxLe := (bv64_ofInt_slt_false_iff_qs h0R haxR).mp hc
              exact ⟨rfl, by rw [halfPlane_one_of_le_le hayLe haxLe]; rfl⟩
          · ftactic =>
              rename_i hayLeBv
              have hayLe := (bv64_ofInt_slt_false_iff_qs h0R hayR).mp hayLeBv
              have hayNe : a.ty ≠ 0 := fun h => hc ((bv64_ofInt_eq_zero_iff_qs hayR).mpr h)
              exact ⟨rfl, by rw [halfPlane_one_of_le_ne hayLe hayNe]; rfl⟩

#assert_std3 brep_qssi_sector_jet_lt_wp

/-! ## 3. `brep_qssi_check_surfaces_wp` (`2`) -/

public theorem brep_qssi_check_surfaces_wp (Γ : Env) :
    ∀ xs m Q X, brepQssiCheckSurfacesSpec xs m Q X →
      Func.wp Γ brep_qssi_check_surfaces.body xs m Q X := by
  dsimp only [brep_qssi_check_surfaces]
  rintro ⟨surfsPtr, nSurfsBv, ⟨⟩⟩ m Q X ⟨surfs, hArrS, hNS, hQ⟩
  have hLenS : surfs.length < 2 ^ 64 := hNS ▸ nSurfsBv.isLt
  have h0R := qssiZeroInI64
  dsimp only [Func.wp, brep_qssi_check_surfaces_body]
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le (hNS ▸ hc) fun hOk => hOk.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le (hNS ▸ hc) fun hOk => hOk.2.1
    ftactic =>
      rename_i hcGe2
      have hGe2 : 2 ≤ surfs.length := hNS ▸ Nat.le_of_not_lt hcGe2
      have hLeM : surfs.length ≤ qssiMaxSurfs := hNS ▸ Nat.le_of_not_lt hc
      floop_inv
        (inv := fun (i, ()) ml =>
          ml = m ∧ i.toNat ≤ surfs.length ∧
          ∀ (k : Nat) (hk : k < surfs.length), k < i.toNat →
            QssiSurfEntryOk k (surfs[k]'hk))
        (μ := fun (i, ()) => surfs.length - i.toNat)
      · fjump
        exact ⟨rfl, Nat.zero_le _, fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
      · rename_i ih hiLe hPrev
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < surfs.length := hNS ▸ hc
              have hS := surfArr_at_bv hArrS i hiLt
              let s := surfs[i.toNat]'hiLt
              have hSid32 := hS.1; have hKind32 := hS.2.1; have hSol32 := hS.2.2.1
              have hAxR := hS.2.2.2.1; have hAyR := hS.2.2.2.2.1; have hAzR := hS.2.2.2.2.2.1
              have hP1R := hS.2.2.2.2.2.2.1; have hP2R := hS.2.2.2.2.2.2.2.1
              have hDen64 := hS.2.2.2.2.2.2.2.2.1
              sym =>
                ftactic => apply wp_load32_qs hS.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hS.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hS.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hS.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hne : s.surfId ≠ i.toNat := fun h =>
                      hc ((zext32_eq_bv_iff_qs hSid32).mpr h)
                    exact fail6_iff_qs fun hOk => hne (hOk.2.2 i.toNat hiLt).1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_lt_le (lt_of_mod32_gt hKind32 hc) fun hOk =>
                      (hOk.2.2 i.toNat hiLt).2.1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_lt_le (lt_of_mod32_gt hSol32 hc) fun hOk =>
                      (hOk.2.2 i.toNat hiLt).2.2.1
                ftactic =>
                  rename_i hSidBv hKleBv
                  have hSidEq : s.surfId = i.toNat := (zext32_eq_bv_iff_qs hSid32).mp hSidBv
                  have hKindLe : s.kind ≤ qssiSurfTorus := le_of_not_mod32_gt hKind32 hKleBv
                  have hSolLe : s.solidId ≤ 1 := le_of_not_mod32_gt hSol32 hc
                  apply wp_join_group (ts := [])
                    (P := fun _ ml => m = ml ∧ (s.flags = qssiSurfActiveFlag ∨ s.flags = 3#32))
                  · rintro _JFl ⟨⟩ ml ⟨rfl, hFlOk⟩
                    dsimp only [Blocks.get]
                    sym =>
                      ftactic => apply wp_load64_qs hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                      fsteps_nogrp
                      ftactic => apply wp_load64_qs hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                      fsteps_nogrp
                      ftactic => apply wp_load64_qs hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                      fsteps_nogrp
                      ftactic => apply wp_load64_qs hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                      fsteps_nogrp
                      ftactic => apply wp_load64_qs hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                      fsteps_nogrp
                      ftactic => apply wp_load64_qs hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                      fsteps_nogrp
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          exact fail6_iff_qs fun hOk =>
                            bv64_shift_gt_1m_qs hAxR hc (hOk.2.2 i.toNat hiLt).2.2.2.2.1
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          exact fail6_iff_qs fun hOk =>
                            bv64_shift_gt_1m_qs hAyR hc (hOk.2.2 i.toNat hiLt).2.2.2.2.2.1
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          exact fail6_iff_qs fun hOk =>
                            bv64_shift_gt_1m_qs hAzR hc (hOk.2.2 i.toNat hiLt).2.2.2.2.2.2.1
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          exact fail6_iff_qs fun hOk =>
                            bv64_shift_gt_1m_qs hP1R hc (hOk.2.2 i.toNat hiLt).2.2.2.2.2.2.2.1
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          exact fail6_iff_qs fun hOk =>
                            bv64_shift_gt_1m_qs hP2R hc (hOk.2.2 i.toNat hiLt).2.2.2.2.2.2.2.2.1
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          exact fail6_of_bv_eq0 (bv64_ofNat_toNat_of_lt hDen64) hc fun hOk =>
                            (hOk.2.2 i.toNat hiLt).2.2.2.2.2.2.2.2.2.1
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          exact fail6_lt_le (lt_of_mod64_gt hDen64 hc) fun hOk =>
                            (hOk.2.2 i.toNat hiLt).2.2.2.2.2.2.2.2.2.2.1
                      ftactic =>
                        rename_i hAxHc hAyHc hAzHc hP1Hc hP2Hc hDenNe0
                        have hAxB := bv64_shift_not_gt_1m_qs hAxR hAxHc
                        have hAyB := bv64_shift_not_gt_1m_qs hAyR hAyHc
                        have hAzB := bv64_shift_not_gt_1m_qs hAzR hAzHc
                        have hP1B := bv64_shift_not_gt_1m_qs hP1R hP1Hc
                        have hP2B := bv64_shift_not_gt_1m_qs hP2R hP2Hc
                        have hDenGe : 1 ≤ s.denom :=
                          pos_of_bv_ne0 (bv64_ofNat_toNat_of_lt hDen64) hDenNe0
                        have hDenLe : s.denom ≤ qssiMaxCoordNat := le_of_not_mod64_gt hDen64 hc
                        apply wp_join_group (ts := [])
                          (P := fun _ ml => m = ml ∧
                            (s.kind ≠ qssiSurfSphere → (s.ax ≠ 0 ∨ s.ay ≠ 0 ∨ s.az ≠ 0)))
                        · rintro _J1 ⟨⟩ ml ⟨rfl, hAxisOk⟩
                          apply wp_join_group (ts := [])
                            (P := fun _ ml => m = ml ∧
                              ((s.kind = qssiSurfCylinder ∨ s.kind = qssiSurfSphere) →
                                0 < s.param1))
                          · rintro _J2 ⟨⟩ ml ⟨rfl, hCylSphOk⟩
                            apply wp_join_group (ts := [])
                              (P := fun _ ml => m = ml ∧
                                (s.kind = qssiSurfCone → 0 < s.param1 ∧ 0 < s.param2))
                            · rintro _J3 ⟨⟩ ml ⟨rfl, hConeOk⟩
                              apply wp_join_group (ts := [])
                                (P := fun _ ml => m = ml ∧
                                  (s.kind = qssiSurfTorus → 0 < s.param2 ∧ s.param2 < s.param1))
                              · rintro _J4 ⟨⟩ ml ⟨rfl, hTorusOk⟩
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => exact loop_mu_dec hiLt hLenS
                                  · ftactic =>
                                      exact ⟨rfl, loop_step_le hiLt hLenS,
                                        loop_inv_ext hiLt hLenS hPrev
                                          ⟨hSidEq, hKindLe, hSolLe, hFlOk,
                                           hAxB, hAyB, hAzB, hP1B, hP2B, hDenGe, hDenLe,
                                           hAxisOk, hCylSphOk, hConeOk, hTorusOk⟩⟩
                              · intro J4 hJ4
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => exact Or.inr rfl
                                  · ftactic =>
                                      rename_i hk4Bv
                                      have hk4 := (zext32_eq_bv_iff_qs hKind32 (b := 4#64)).mp hk4Bv
                                      have hle := (bv64_ofInt_sle_true_iff_qs hP2R h0R).mp hc
                                      exact fail6_int_le_lt hle fun hOk =>
                                        ((hOk.2.2 i.toNat hiLt).2.2.2.2.2.2.2.2.2.2.2.2.2.2 hk4).1
                                  · ftactic => exact Or.inr rfl
                                  · ftactic =>
                                      rename_i hk4Bv _
                                      have hk4 := (zext32_eq_bv_iff_qs hKind32 (b := 4#64)).mp hk4Bv
                                      have hle := (bv64_ofInt_sle_true_iff_qs hP1R hP2R).mp hc
                                      exact fail6_int_le_lt hle fun hOk =>
                                        ((hOk.2.2 i.toNat hiLt).2.2.2.2.2.2.2.2.2.2.2.2.2.2 hk4).2
                                  · ftactic =>
                                      rename_i hp2Gt
                                      have hp2 := (bv64_ofInt_sle_false_iff_qs hP2R h0R).mp hp2Gt
                                      have hlt := (bv64_ofInt_sle_false_iff_qs hP1R hP2R).mp hc
                                      exact ⟨rfl, fun _ => ⟨hp2, hlt⟩⟩
                                  · ftactic =>
                                      have hne : s.kind ≠ qssiSurfTorus := fun h =>
                                        hc ((zext32_eq_bv_iff_qs hKind32 (b := 4#64)).mpr h)
                                      exact ⟨rfl, fun h => absurd h hne⟩
                            · intro J3 hJ3
                              sym =>
                                fsteps_nogrp
                                · ftactic => exact Or.inr rfl
                                · ftactic =>
                                    rename_i hk2Bv
                                    have hk2 := (zext32_eq_bv_iff_qs hKind32 (b := 2#64)).mp hk2Bv
                                    have hle := (bv64_ofInt_sle_true_iff_qs hP1R h0R).mp hc
                                    exact fail6_int_le_lt hle fun hOk =>
                                      ((hOk.2.2 i.toNat hiLt).2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk2).1
                                · ftactic => exact Or.inr rfl
                                · ftactic =>
                                    rename_i hk2Bv _
                                    have hk2 := (zext32_eq_bv_iff_qs hKind32 (b := 2#64)).mp hk2Bv
                                    have hle := (bv64_ofInt_sle_true_iff_qs hP2R h0R).mp hc
                                    exact fail6_int_le_lt hle fun hOk =>
                                      ((hOk.2.2 i.toNat hiLt).2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk2).2
                                · ftactic =>
                                    rename_i hp1Gt
                                    have hp1 := (bv64_ofInt_sle_false_iff_qs hP1R h0R).mp hp1Gt
                                    have hp2 := (bv64_ofInt_sle_false_iff_qs hP2R h0R).mp hc
                                    exact ⟨rfl, fun _ => ⟨hp1, hp2⟩⟩
                                · ftactic =>
                                    have hne : s.kind ≠ qssiSurfCone := fun h =>
                                      hc ((zext32_eq_bv_iff_qs hKind32 (b := 2#64)).mpr h)
                                    exact ⟨rfl, fun h => absurd h hne⟩
                          · intro J2 hJ2
                            sym =>
                              fsteps
                              · ftactic => exact Or.inr rfl
                              · ftactic =>
                                  rename_i hk1Bv
                                  have hk1 := (zext32_eq_bv_iff_qs hKind32 (b := 1#64)).mp hk1Bv
                                  have hle := (bv64_ofInt_sle_true_iff_qs hP1R h0R).mp hc
                                  exact fail6_int_le_lt hle fun hOk =>
                                    (hOk.2.2 i.toNat hiLt).2.2.2.2.2.2.2.2.2.2.2.2.1 (Or.inl hk1)
                              · ftactic =>
                                  exact ⟨rfl, fun _ =>
                                    (bv64_ofInt_sle_false_iff_qs hP1R h0R).mp hc⟩
                              · ftactic => exact Or.inr rfl
                              · ftactic =>
                                  rename_i hk3Bv
                                  have hk3 := (zext32_eq_bv_iff_qs hKind32 (b := 3#64)).mp hk3Bv
                                  have hle := (bv64_ofInt_sle_true_iff_qs hP1R h0R).mp hc
                                  exact fail6_int_le_lt hle fun hOk =>
                                    (hOk.2.2 i.toNat hiLt).2.2.2.2.2.2.2.2.2.2.2.2.1 (Or.inr hk3)
                              · ftactic =>
                                  exact ⟨rfl, fun _ =>
                                    (bv64_ofInt_sle_false_iff_qs hP1R h0R).mp hc⟩
                              · ftactic =>
                                  rename_i hne1Bv
                                  have hne1 : s.kind ≠ qssiSurfCylinder := fun h =>
                                    hne1Bv ((zext32_eq_bv_iff_qs hKind32 (b := 1#64)).mpr h)
                                  have hne3 : s.kind ≠ qssiSurfSphere := fun h =>
                                    hc ((zext32_eq_bv_iff_qs hKind32 (b := 3#64)).mpr h)
                                  exact ⟨rfl, fun h => h.elim (fun h1 => absurd h1 hne1)
                                    (fun h3 => absurd h3 hne3)⟩
                        · intro J1 hJ1
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact Or.inr rfl
                            · ftactic =>
                                rename_i hne3Bv hax0Bv hay0Bv
                                have hne3 : s.kind ≠ qssiSurfSphere := fun h =>
                                  hne3Bv ((zext32_eq_bv_iff_qs hKind32 (b := 3#64)).mpr h)
                                have hax0 := (bv64_ofInt_eq_zero_iff_qs hAxR).mp hax0Bv
                                have hay0 := (bv64_ofInt_eq_zero_iff_qs hAyR).mp hay0Bv
                                have haz0 := (bv64_ofInt_eq_zero_iff_qs hAzR).mp hc
                                exact fail6_iff_qs fun hOk => by
                                  rcases (hOk.2.2 i.toNat hiLt).2.2.2.2.2.2.2.2.2.2.2.1 hne3 with
                                    h | h | h
                                  · exact h hax0
                                  · exact h hay0
                                  · exact h haz0
                            · ftactic =>
                                have hne : s.az ≠ 0 := fun h =>
                                  hc ((bv64_ofInt_eq_zero_iff_qs hAzR).mpr h)
                                exact ⟨rfl, fun _ => Or.inr (Or.inr hne)⟩
                            · ftactic =>
                                have hne : s.ay ≠ 0 := fun h =>
                                  hc ((bv64_ofInt_eq_zero_iff_qs hAyR).mpr h)
                                exact ⟨rfl, fun _ => Or.inr (Or.inl hne)⟩
                            · ftactic =>
                                have hne : s.ax ≠ 0 := fun h =>
                                  hc ((bv64_ofInt_eq_zero_iff_qs hAxR).mpr h)
                                exact ⟨rfl, fun _ => Or.inl hne⟩
                            · ftactic =>
                                have hk3 : s.kind = qssiSurfSphere :=
                                  (zext32_eq_bv_iff_qs hKind32 (b := 3#64)).mp hc
                                exact ⟨rfl, fun h => absurd hk3 h⟩
                  · intro JFl hJFl
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          rename_i hne1
                          exact fail6_iff_qs fun hOk =>
                            (hOk.2.2 i.toNat hiLt).2.2.2.1.elim hne1 hc
                      · ftactic => exact ⟨rfl, Or.inr hc⟩
                      · ftactic => exact ⟨rfl, Or.inl hc⟩
          · ftactic => exact Or.inl rfl
          · ftactic =>
              have hiEq := loop_exit_eq hiLe (hNS ▸ hc)
              exact ⟨fun _ => ⟨hGe2, hLeM, fun k hk => hPrev k hk (hiEq.symm ▸ hk)⟩, fun _ => rfl⟩

#assert_std3 brep_qssi_check_surfaces_wp

/-! ## 4. `brep_qssi_check_vert_deg_wp` (`3`) -/

private theorem qssiIncidentDegPrefix_le (branches : List QssiBranchModel) (vId n : Nat) :
    qssiIncidentDegPrefix branches vId n ≤ 2 * n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    rw [Nat.mul_succ]
    unfold qssiIncidentDegPrefix
    cases branches[m]? with
    | none => exact Nat.le_trans ih (Nat.le_add_right _ 2)
    | some b =>
      dsimp only
      have h0 : (if b.v0 = vId then 1 else 0) ≤ 1 := by split <;> decide
      have h1 : (if b.v1 = vId then 1 else 0) ≤ 1 := by split <;> decide
      exact (Nat.add_le_add (Nat.add_le_add ih h0) h1 : _ ≤ (2 * m + 1) + 1)

public theorem brep_qssi_check_vert_deg_wp (Γ : Env) :
    ∀ xs m Q X, brepQssiCheckVertDegSpec xs m Q X →
      Func.wp Γ brep_qssi_check_vert_deg.body xs m Q X := by
  dsimp only [brep_qssi_check_vert_deg]
  rintro ⟨brPtr, nBrBv, vIdBv, expDegBv, ⟨⟩⟩ m Q X ⟨branches, hArrB, hNB, hQ⟩
  have hLenB : branches.length < 2 ^ 64 := hNB ▸ nBrBv.isLt
  dsimp only [Func.wp, brep_qssi_check_vert_deg_body]
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_of_bv_eq0 hNB hc fun hOk => hOk.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le (hNB ▸ hc) fun hOk => hOk.2.1
    ftactic =>
      rename_i hBne0
      have hBPos : 1 ≤ branches.length := pos_of_bv_ne0 hNB hBne0
      have hBLe : branches.length ≤ qssiMaxBranches := hNB ▸ Nat.le_of_not_lt hc
      floop_inv
        (inv := fun (cnt, b, ()) ml =>
          ml = m ∧ b.toNat ≤ branches.length ∧
          cnt.toNat = qssiIncidentDegPrefix branches vIdBv.toNat b.toNat)
        (μ := fun (_, b, ()) => branches.length - b.toNat)
      · fjump
        exact ⟨rfl, Nat.zero_le _, rfl⟩
      · rename_i ih hbLe hCntEq
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hbLt : b.toNat < branches.length := hNB ▸ hc
              have hCntBound : cnt.toNat ≤ 8192 := by
                rw [hCntEq]
                exact Nat.le_trans (qssiIncidentDegPrefix_le branches vIdBv.toNat b.toNat)
                  (Nat.mul_le_mul_left 2 (Nat.le_trans hbLe hBLe))
              have hB := branchArr_at_bv hArrB b hbLt
              let br := branches[b.toNat]'hbLt
              have hv032 := hB.2.2.2.1; have hv132 := hB.2.2.2.2.1
              sym =>
                ftactic => apply wp_load32_qs hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic =>
                  apply wp_join_group (ts := [i64])
                    (P := fun (cnt1, ()) ml =>
                      m = ml ∧ cnt1.toNat = cnt.toNat + if br.v0 = vIdBv.toNat then 1 else 0)
                  · rintro _J0 ⟨cnt1, ⟨⟩⟩ ml ⟨rfl, hCnt1⟩
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_join_group (ts := [i64])
                          (P := fun (cnt2, ()) ml =>
                            m = ml ∧
                            cnt2.toNat = cnt1.toNat + if br.v1 = vIdBv.toNat then 1 else 0)
                        · rintro _J1 ⟨cnt2, ⟨⟩⟩ ml ⟨rfl, hCnt2⟩
                          dsimp only [Blocks.get]
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact loop_mu_dec hbLt hLenB
                            · ftactic =>
                                refine ⟨rfl, loop_step_le hbLt hLenB, ?_⟩
                                change cnt2.toNat =
                                  qssiIncidentDegPrefix branches vIdBv.toNat (b + 1#64).toNat
                                rw [loop_step_toNat hbLt hLenB, qssiIncidentDegPrefix,
                                  List.getElem?_eq_getElem hbLt]
                                dsimp only [br] at hCnt1 hCnt2 ⊢
                                rw [hCnt2, hCnt1, hCntEq]
                        · intro J1 hJ1
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hv1Eq : br.v1 = vIdBv.toNat :=
                                  (zext32_eq_bv_iff_qs hv132).mp hc
                                have h0Le : (if br.v0 = vIdBv.toNat then 1 else 0) ≤ 1 := by
                                  split <;> decide
                                have hCnt1Lt : cnt1.toNat + 1 < 2 ^ 64 := by
                                  rw [hCnt1]
                                  exact Nat.lt_of_le_of_lt
                                    (Nat.add_le_add_right (Nat.add_le_add hCntBound h0Le) 1)
                                    (by decide)
                                exact ⟨rfl, by simp [hv1Eq, bv64_add1_toNat hCnt1Lt]⟩
                            · ftactic =>
                                have hv1Ne : br.v1 ≠ vIdBv.toNat := fun h =>
                                  hc ((zext32_eq_bv_iff_qs hv132).mpr h)
                                exact ⟨rfl, by simp [hv1Ne]⟩
                  · intro J0 hJ0
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hv0Eq : br.v0 = vIdBv.toNat := (zext32_eq_bv_iff_qs hv032).mp hc
                          have hCntLt : cnt.toNat + 1 < 2 ^ 64 :=
                            Nat.lt_of_le_of_lt (Nat.add_le_add_right hCntBound 1) (by decide)
                          exact ⟨rfl, by simp [hv0Eq, bv64_add1_toNat hCntLt]⟩
                      · ftactic =>
                          have hv0Ne : br.v0 ≠ vIdBv.toNat := fun h =>
                            hc ((zext32_eq_bv_iff_qs hv032).mpr h)
                          exact ⟨rfl, by simp [hv0Ne]⟩
          · ftactic => exact Or.inr rfl
          · ftactic =>
              rename_i hNotLt
              have hbEq := loop_exit_eq hbLe (hNB ▸ hNotLt)
              have hCntFull : cnt.toNat = qssiIncidentDeg branches vIdBv.toNat := by
                unfold qssiIncidentDeg; rwa [← hbEq]
              have hne : cnt.toNat ≠ expDegBv.toNat := fun h => hc (BitVec.eq_of_toNat_eq h)
              exact fail6_iff_qs fun hOk => hne (hCntFull.trans hOk.2.2.1)
          · ftactic => exact Or.inr rfl
          · ftactic =>
              rename_i hNotLt _
              have hbEq := loop_exit_eq hbLe (hNB ▸ hNotLt)
              have hCntFull : cnt.toNat = qssiIncidentDeg branches vIdBv.toNat := by
                unfold qssiIncidentDeg; rwa [← hbEq]
              exact fail6_lt_le (hCntFull ▸ hc) fun hOk => hOk.2.2.2.1
          · ftactic => exact Or.inr rfl
          · ftactic =>
              rename_i hNotLt _ _
              have hbEq := loop_exit_eq hbLe (hNB ▸ hNotLt)
              have hCntFull : cnt.toNat = qssiIncidentDeg branches vIdBv.toNat := by
                unfold qssiIncidentDeg; rwa [← hbEq]
              have hodd : cnt.toNat % 2 ≠ 0 := fun h => hc ((bv64_and1_eq_zero_iff_qs cnt).mpr h)
              exact fail6_iff_qs fun hOk => hodd (hCntFull ▸ hOk.2.2.2.2)
          · ftactic => exact Or.inl rfl
          · ftactic =>
              rename_i hNotLt hEqBv hNotLt2
              have hbEq := loop_exit_eq hbLe (hNB ▸ hNotLt)
              have hCntFull : cnt.toNat = qssiIncidentDeg branches vIdBv.toNat := by
                unfold qssiIncidentDeg; rwa [← hbEq]
              have hEqE : cnt.toNat = expDegBv.toNat := congrArg BitVec.toNat hEqBv
              have hGe2 : 2 ≤ cnt.toNat := Nat.le_of_not_lt hNotLt2
              have hEv := (bv64_and1_eq_zero_iff_qs cnt).mp hc
              exact ⟨fun _ => ⟨hBPos, hBLe, hCntFull ▸ hEqE, hCntFull ▸ hGe2, hCntFull ▸ hEv⟩,
                fun _ => rfl⟩

#assert_std3 brep_qssi_check_vert_deg_wp

/-! ## 5. `brep_qssi_check_verts_wp` (`4`) -/

public theorem brep_qssi_check_verts_wp (Γ : Env)
    (hDeg : Γ.Has "brep_qssi_check_vert_deg" brepQssiCheckVertDegSpec) :
    ∀ xs m Q X, brepQssiCheckVertsSpec xs m Q X →
      Func.wp Γ brep_qssi_check_verts.body xs m Q X := by
  dsimp only [brep_qssi_check_verts]
  rintro ⟨vPtr, nVBv, brPtr, nBrBv, nSBv, ⟨⟩⟩ m Q X ⟨verts, branches, hArrV, hArrB, hNV, hNB, hQ⟩
  have hLenV : verts.length < 2 ^ 64 := hNV ▸ nVBv.isLt
  dsimp only [Func.wp, brep_qssi_check_verts_body]
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_of_bv_eq0 hNV hc fun hOk => hOk.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le (hNV ▸ hc) fun hOk => hOk.2.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_of_bv_eq0 hNB hc fun hOk => hOk.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le (hNB ▸ hc) fun hOk => hOk.2.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le hc fun hOk => hOk.2.2.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le hc fun hOk => hOk.2.2.2.2.2.1
    ftactic =>
      rename_i hVne0 hVLeB hBne0 hBLeB hSGe2B
      have hVPos : 1 ≤ verts.length := pos_of_bv_ne0 hNV hVne0
      have hVLe : verts.length ≤ qssiMaxVerts := hNV ▸ Nat.le_of_not_lt hVLeB
      have hBPos : 1 ≤ branches.length := pos_of_bv_ne0 hNB hBne0
      have hBLe : branches.length ≤ qssiMaxBranches := hNB ▸ Nat.le_of_not_lt hBLeB
      have hSGe2 : 2 ≤ nSBv.toNat := Nat.le_of_not_lt hSGe2B
      have hSLe : nSBv.toNat ≤ qssiMaxSurfs := Nat.le_of_not_lt hc
      floop_inv
        (inv := fun (v, ()) ml =>
          ml = m ∧ v.toNat ≤ verts.length ∧
          ∀ (k : Nat) (hk : k < verts.length), k < v.toNat →
            let vt := verts[k]'hk
            vt.vertId = k ∧ 2 ≤ vt.expectedDeg ∧ vt.expectedDeg % 2 = 0 ∧
            vt.critKind ≤ 3 ∧ vt.flags = qssiVertRequiredFlags ∧
            vt.surfA < nSBv.toNat ∧ vt.surfB < nSBv.toNat ∧ vt.surfA ≠ vt.surfB ∧
            1 ≤ vt.algDeg ∧ vt.algDeg ≤ qssiMaxAlgDeg ∧
            QssiVertDegOk branches k vt.expectedDeg)
        (μ := fun (v, ()) => verts.length - v.toNat)
      · fjump
        exact ⟨rfl, Nat.zero_le _, fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
      · rename_i ih hvLe hPrev
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hvLt : v.toNat < verts.length := hNV ▸ hc
              have hV := vertArr_at_bv hArrV v hvLt
              let vt := verts[v.toNat]'hvLt
              have hVid32 := hV.1; have hEd32 := hV.2.1; have hCk32 := hV.2.2.1
              have hSa32 := hV.2.2.2.1; have hSb32 := hV.2.2.2.2.1; have hAd32 := hV.2.2.2.2.2.1
              sym =>
                ftactic => apply wp_load32_qs hV.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hV.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hV.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hV.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hV.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hV.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hV.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hne : vt.vertId ≠ v.toNat := fun h =>
                      hc ((zext32_eq_bv_iff_qs hVid32).mpr h)
                    exact fail6_iff_qs fun hOk => hne (hOk.2.2.2.2.2.2 v.toNat hvLt).1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_lt_le (lt_of_mod32_lt hEd32 hc) fun hOk =>
                      (hOk.2.2.2.2.2.2 v.toNat hvLt).2.1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hodd : vt.expectedDeg % 2 ≠ 0 := fun h =>
                      hc ((bv64_and1_eq_zero_iff_qs _).mpr
                        (by rw [bv32_zext64_toNat_qs vt.expectedDeg hEd32]; exact h))
                    exact fail6_iff_qs fun hOk => hodd (hOk.2.2.2.2.2.2 v.toNat hvLt).2.2.1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_lt_le (lt_of_mod32_gt hCk32 hc) fun hOk =>
                      (hOk.2.2.2.2.2.2 v.toNat hvLt).2.2.2.1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_qs fun hOk => hc (hOk.2.2.2.2.2.2 v.toNat hvLt).2.2.2.2.1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_le_lt (le_of_mod32_ge hSa32 hc) fun hOk =>
                      (hOk.2.2.2.2.2.2 v.toNat hvLt).2.2.2.2.2.1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_le_lt (le_of_mod32_ge hSb32 hc) fun hOk =>
                      (hOk.2.2.2.2.2.2 v.toNat hvLt).2.2.2.2.2.2.1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have heq : vt.surfA = vt.surfB := (zext32_eq_iff_qs hSa32 hSb32).mp hc
                    exact fail6_iff_qs fun hOk =>
                      (hOk.2.2.2.2.2.2 v.toNat hvLt).2.2.2.2.2.2.2.1 heq
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_of_bv_eq0 (bv32_zext64_toNat_qs _ hAd32) hc fun hOk =>
                      (hOk.2.2.2.2.2.2 v.toNat hvLt).2.2.2.2.2.2.2.2.1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_lt_le (lt_of_mod32_gt hAd32 hc) fun hOk =>
                      (hOk.2.2.2.2.2.2 v.toNat hvLt).2.2.2.2.2.2.2.2.2.1
                ftactic =>
                  rename_i hVidEqB hEdGeB hEdEvB hCkLeB hFlEqB hSaLtB hSbLtB hSabNeB hAdNe0B
                  have hVidEq : vt.vertId = v.toNat := (zext32_eq_bv_iff_qs hVid32).mp hVidEqB
                  have hEdGe : 2 ≤ vt.expectedDeg := le_of_not_mod32_lt hEd32 hEdGeB
                  have hEdEv : vt.expectedDeg % 2 = 0 := by
                    have h1 := (bv64_and1_eq_zero_iff_qs _).mp hEdEvB
                    rwa [bv32_zext64_toNat_qs vt.expectedDeg hEd32] at h1
                  have hCkLe : vt.critKind ≤ 3 := le_of_not_mod32_gt hCk32 hCkLeB
                  have hSaLt : vt.surfA < nSBv.toNat := lt_of_not_mod32_ge hSa32 hSaLtB
                  have hSbLt : vt.surfB < nSBv.toNat := lt_of_not_mod32_ge hSb32 hSbLtB
                  have hSabNe : vt.surfA ≠ vt.surfB := fun h =>
                    hSabNeB ((zext32_eq_iff_qs hSa32 hSb32).mpr h)
                  have hAdGe : 1 ≤ vt.algDeg :=
                    pos_of_bv_ne0 (bv32_zext64_toNat_qs _ hAd32) hAdNe0B
                  have hAdLe : vt.algDeg ≤ qssiMaxAlgDeg := le_of_not_mod32_gt hAd32 hc
                  apply wp_call_of_spec; apply hDeg
                  dsimp only [vals, Arg.val, brepQssiCheckVertDegSpec]
                  refine ⟨branches, hArrB, hNB, ?_⟩
                  intro rc hrc hiff
                  rw [bv32_zext64_toNat_qs vt.expectedDeg hEd32] at hiff
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        have hNotDeg : ¬ QssiVertDegOk branches v.toNat vt.expectedDeg := fun h =>
                          hc (hiff.mpr h)
                        exact fail6_iff_qs fun hOk =>
                          hNotDeg (hOk.2.2.2.2.2.2 v.toNat hvLt).2.2.2.2.2.2.2.2.2.2
                    · ftactic => exact loop_mu_dec hvLt hLenV
                    · ftactic =>
                        exact ⟨rfl, loop_step_le hvLt hLenV,
                          loop_inv_ext hvLt hLenV hPrev
                            ⟨hVidEq, hEdGe, hEdEv, hCkLe, hFlEqB, hSaLt, hSbLt, hSabNe,
                             hAdGe, hAdLe, hiff.mp hc⟩⟩
          · ftactic => exact Or.inl rfl
          · ftactic =>
              have hvEq := loop_exit_eq hvLe (hNV ▸ hc)
              exact ⟨fun _ => ⟨hVPos, hVLe, hBPos, hBLe, hSGe2, hSLe,
                fun k hk => hPrev k hk (hvEq.symm ▸ hk)⟩, fun _ => rfl⟩

#assert_std3 brep_qssi_check_verts_wp

/-! ## 6. `brep_qssi_check_branches_wp` (`5`) -/

private theorem qssiSectorPrefixSum_step (branches : List QssiBranchModel) (b : Nat)
    (hb : b < branches.length) :
    qssiSectorPrefixSum branches (b + 1) =
      qssiSectorPrefixSum branches b + (branches[b]'hb).sectorDeg := by
  rw [qssiSectorPrefixSum, List.getElem?_eq_getElem hb]

public theorem brep_qssi_check_branches_wp (Γ : Env)
    (hVerts : Γ.Has "brep_qssi_check_verts" brepQssiCheckVertsSpec) :
    ∀ xs m Q X, brepQssiCheckBranchesSpec xs m Q X →
      Func.wp Γ brep_qssi_check_branches.body xs m Q X := by
  dsimp only [brep_qssi_check_branches]
  rintro ⟨vPtr, nVBv, brPtr, nBrBv, nSBv, nSecBv, ⟨⟩⟩ m Q X
    ⟨verts, branches, hArrV, hArrB, hNV, hNB, hQ⟩
  have hLenB : branches.length < 2 ^ 64 := hNB ▸ nBrBv.isLt
  dsimp only [Func.wp, brep_qssi_check_branches_body]
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_of_bv_eq0 hNV hc fun hOk => hOk.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le (hNV ▸ hc) fun hOk => hOk.2.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_of_bv_eq0 hNB hc fun hOk => hOk.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le (hNB ▸ hc) fun hOk => hOk.2.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le hc fun hOk => hOk.2.2.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le hc fun hOk => hOk.2.2.2.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le hc fun hOk => hOk.2.2.2.2.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le hc fun hOk => hOk.2.2.2.2.2.2.2.1
    ftactic =>
      rename_i hVne0 hVLeB hBne0 hBLeB hSGe2B hSLeB hSecGe2B
      have hVPos : 1 ≤ verts.length := pos_of_bv_ne0 hNV hVne0
      have hVLe : verts.length ≤ qssiMaxVerts := hNV ▸ Nat.le_of_not_lt hVLeB
      have hBPos : 1 ≤ branches.length := pos_of_bv_ne0 hNB hBne0
      have hBLe : branches.length ≤ qssiMaxBranches := hNB ▸ Nat.le_of_not_lt hBLeB
      have hSGe2 : 2 ≤ nSBv.toNat := Nat.le_of_not_lt hSGe2B
      have hSLe : nSBv.toNat ≤ qssiMaxSurfs := Nat.le_of_not_lt hSLeB
      have hSecGe2 : 2 ≤ nSecBv.toNat := Nat.le_of_not_lt hSecGe2B
      have hSecLe : nSecBv.toNat ≤ qssiMaxSectors := Nat.le_of_not_lt hc
      floop_inv
        (inv := fun (curSec, b, ()) ml =>
          ml = m ∧ b.toNat ≤ branches.length ∧
          curSec.toNat = qssiSectorPrefixSum branches b.toNat ∧
          curSec.toNat ≤ nSecBv.toNat ∧
          ∀ (k : Nat) (hk : k < branches.length), k < b.toNat →
            let br := branches[k]'hk
            br.branchId = k ∧ br.surfA < nSBv.toNat ∧ br.surfB < nSBv.toNat ∧
            br.surfA ≠ br.surfB ∧ br.v0 < verts.length ∧ br.v1 < verts.length ∧
            br.uvCurveA ≠ 0 ∧ br.uvCurveB ≠ 0 ∧
            (br.flags = qssiBrRequiredFlags ∨ br.flags = qssiBrTangentFlags) ∧
            qssiCoordBounded br.tLo ∧ qssiCoordBounded br.tHi ∧ br.tLo < br.tHi ∧
            br.sectorFirst = qssiSectorPrefixSum branches k ∧
            2 ≤ br.sectorDeg ∧ br.sectorFirst + br.sectorDeg ≤ nSecBv.toNat)
        (μ := fun (_, b, ()) => branches.length - b.toNat)
      · fjump
        exact ⟨rfl, Nat.zero_le _, rfl, Nat.zero_le _,
          fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
      · rename_i ih hbLe hCurEq hCurLe hPrev
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hbLt : b.toNat < branches.length := hNB ▸ hc
              have hB := branchArr_at_bv hArrB b hbLt
              let br := branches[b.toNat]'hbLt
              have hBid32 := hB.1; have hSa32 := hB.2.1; have hSb32 := hB.2.2.1
              have hV032 := hB.2.2.2.1; have hV132 := hB.2.2.2.2.1
              have hUa32 := hB.2.2.2.2.2.1; have hUb32 := hB.2.2.2.2.2.2.1
              have hTloR := hB.2.2.2.2.2.2.2.1; have hThiR := hB.2.2.2.2.2.2.2.2.1
              have hSf64 := hB.2.2.2.2.2.2.2.2.2.1; have hSd64 := hB.2.2.2.2.2.2.2.2.2.2.1
              sym =>
                ftactic => apply wp_load32_qs hB.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hB.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hB.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load64_qs hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load64_qs hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load64_qs hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load64_qs hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                fsteps_nogrp
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hne : br.branchId ≠ b.toNat := fun h =>
                      hc ((zext32_eq_bv_iff_qs hBid32).mpr h)
                    exact fail6_iff_qs fun hOk => hne (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_le_lt (le_of_mod32_ge hSa32 hc) fun hOk =>
                      (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_le_lt (le_of_mod32_ge hSb32 hc) fun hOk =>
                      (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have heq := (zext32_eq_iff_qs hSa32 hSb32).mp hc
                    exact fail6_iff_qs fun hOk =>
                      (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.1 heq
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_le_lt (hNV ▸ le_of_mod32_ge hV032 hc) fun hOk =>
                      (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.2.1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_le_lt (hNV ▸ le_of_mod32_ge hV132 hc) fun hOk =>
                      (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.2.2.1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have h0 := (zext32_eq_bv_iff_qs hUa32 (b := 0#64)).mp hc
                    exact fail6_iff_qs fun hOk =>
                      (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.2.2.2.1 h0
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have h0 := (zext32_eq_bv_iff_qs hUb32 (b := 0#64)).mp hc
                    exact fail6_iff_qs fun hOk =>
                      (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.2.2.2.2.1 h0
                ftactic =>
                  rename_i hBidEqB hSaLtB hSbLtB hSabNeB hV0LtB hV1LtB hUaNe0B
                  have hBidEq : br.branchId = b.toNat := (zext32_eq_bv_iff_qs hBid32).mp hBidEqB
                  have hSaLt : br.surfA < nSBv.toNat := lt_of_not_mod32_ge hSa32 hSaLtB
                  have hSbLt : br.surfB < nSBv.toNat := lt_of_not_mod32_ge hSb32 hSbLtB
                  have hSabNe : br.surfA ≠ br.surfB := fun h =>
                    hSabNeB ((zext32_eq_iff_qs hSa32 hSb32).mpr h)
                  have hV0Lt : br.v0 < verts.length := hNV ▸ lt_of_not_mod32_ge hV032 hV0LtB
                  have hV1Lt : br.v1 < verts.length := hNV ▸ lt_of_not_mod32_ge hV132 hV1LtB
                  have hUaNz : br.uvCurveA ≠ 0 := fun h =>
                    hUaNe0B ((zext32_eq_bv_iff_qs hUa32 (b := 0#64)).mpr h)
                  have hUbNz : br.uvCurveB ≠ 0 := fun h =>
                    hc ((zext32_eq_bv_iff_qs hUb32 (b := 0#64)).mpr h)
                  apply wp_join_group (ts := [])
                    (P := fun _ ml => m = ml ∧
                      (br.flags = qssiBrRequiredFlags ∨ br.flags = qssiBrTangentFlags))
                  · rintro _JFl ⟨⟩ ml ⟨rfl, hFlOk⟩
                    dsimp only [Blocks.get]
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          exact fail6_iff_qs fun hOk =>
                            bv64_shift_gt_1m_qs hTloR hc
                              (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.2.2.2.2.2.2.1
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          exact fail6_iff_qs fun hOk =>
                            bv64_shift_gt_1m_qs hThiR hc
                              (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.2.2.2.2.2.2.2.1
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hge := (bv64_ofInt_sle_true_iff_qs hThiR hTloR).mp hc
                          exact fail6_int_le_lt hge fun hOk =>
                            (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.2.2.2.2.2.2.2.2.1
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hne : br.sectorFirst ≠ curSec.toNat := fun h =>
                            hc (BitVec.eq_of_toNat_eq
                              (by rw [bv64_ofNat_toNat_of_lt hSf64]; exact h))
                          exact fail6_iff_qs fun hOk =>
                            have h1 :=
                              (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.2.2.2.2.2.2.2.2.2.1
                            hne (h1.trans hCurEq.symm)
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          exact fail6_lt_le (lt_of_mod64_lt hSd64 hc) fun hOk =>
                            (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.2.2.2.2.2.2.2.2.2.2.1
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hlt := raw_sub64_eq hCurLe ▸ lt_of_mod64_gt hSd64 hc
                          exact fail6_lt_le hlt fun hOk => by
                            have hs1 :=
                              (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.2.2.2.2.2.2.2.2.2.1
                            have hs2 :=
                              (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.2.2.2.2.2.2.2.2.2.2.2
                            rw [← hCurEq] at hs1; rw [hs1] at hs2
                            exact Nat.le_sub_of_add_le' hs2
                      · ftactic => exact loop_mu_dec hbLt hLenB
                      · ftactic =>
                          rename_i hTloHc hThiHc hTltHc hSfEqB hSdGeB
                          have hTloB := bv64_shift_not_gt_1m_qs hTloR hTloHc
                          have hThiB := bv64_shift_not_gt_1m_qs hThiR hThiHc
                          have hTlt := (bv64_ofInt_sle_false_iff_qs hThiR hTloR).mp hTltHc
                          have hSfEq : br.sectorFirst = curSec.toNat := by
                            have hn := congrArg BitVec.toNat hSfEqB
                            rwa [bv64_ofNat_toNat_of_lt hSf64] at hn
                          have hSdGe : 2 ≤ br.sectorDeg := le_of_not_mod64_lt hSd64 hSdGeB
                          have hSdLe : br.sectorDeg ≤ nSecBv.toNat - curSec.toNat :=
                            raw_sub64_eq hCurLe ▸ le_of_not_mod64_gt hSd64 hc
                          have hAddLe : curSec.toNat + br.sectorDeg ≤ nSecBv.toNat :=
                            Nat.add_le_of_le_sub' hCurLe hSdLe
                          have hCurAdd : (curSec + BitVec.ofNat 64 br.sectorDeg).toNat =
                              curSec.toNat + br.sectorDeg := by
                            rw [bv64_add_toNat
                              (by rw [bv64_ofNat_toNat_of_lt hSd64]
                                  exact Nat.lt_of_le_of_lt hAddLe nSecBv.isLt),
                              bv64_ofNat_toNat_of_lt hSd64]
                          refine ⟨rfl, loop_step_le hbLt hLenB, ?_, hCurAdd ▸ hAddLe,
                            loop_inv_ext hbLt hLenB hPrev
                              ⟨hBidEq, hSaLt, hSbLt, hSabNe, hV0Lt, hV1Lt, hUaNz, hUbNz,
                               hFlOk, hTloB, hThiB, hTlt, hSfEq.trans hCurEq, hSdGe,
                               hSfEq ▸ hAddLe⟩⟩
                          change (curSec + BitVec.ofNat 64 br.sectorDeg).toNat =
                            qssiSectorPrefixSum branches (b + 1#64).toNat
                          rw [hCurAdd, loop_step_toNat hbLt hLenB,
                            qssiSectorPrefixSum_step branches b.toNat hbLt, ← hCurEq]
                  · intro JFl hJFl
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          rename_i hne7
                          exact fail6_iff_qs fun hOk =>
                            (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.2.2.2.2.2.1.elim hne7 hc
                      · ftactic => exact ⟨rfl, Or.inr hc⟩
                      · ftactic => exact ⟨rfl, Or.inl hc⟩
          · ftactic => exact Or.inr rfl
          · ftactic =>
              rename_i hNotLt
              have hbEq := loop_exit_eq hbLe (hNB ▸ hNotLt)
              have hne : curSec.toNat ≠ nSecBv.toNat := fun h => hc (BitVec.eq_of_toNat_eq h)
              exact fail6_iff_qs fun hOk => by
                have hTot := hOk.2.2.2.2.2.2.2.2.2.1
                rw [← hbEq, ← hCurEq] at hTot; exact hne hTot
          · ftactic =>
              rename_i hNotLt
              have hbEq := loop_exit_eq hbLe (hNB ▸ hNotLt)
              have hTotEq : qssiSectorPrefixSum branches branches.length = nSecBv.toNat := by
                rw [← hbEq, ← hCurEq]; exact congrArg BitVec.toNat hc
              apply wp_call_of_spec; apply hVerts
              dsimp only [vals, Arg.val, brepQssiCheckVertsSpec]
              refine ⟨verts, branches, hArrV, hArrB, hNV, hNB, ?_⟩
              intro rc hrc hiff
              exact hQ rc hrc ⟨fun h1 =>
                ⟨hVPos, hVLe, hBPos, hBLe, hSGe2, hSLe, hSecGe2, hSecLe,
                 fun k hk => hPrev k hk (hbEq.symm ▸ hk), hTotEq, hiff.mp h1⟩,
                fun hOk => hiff.mpr hOk.2.2.2.2.2.2.2.2.2.2⟩

#assert_std3 brep_qssi_check_branches_wp

/-! ## 7. `brep_qssi_check_one_branch_sectors_wp` (`6`) -/

private def QssiSecEntryOk (s : QssiSectorModel) (bid nC nF : Nat) : Prop :=
  s.branchId = bid ∧ s.faceId < nF ∧
  s.cellCw < nC ∧ s.cellCcw < nC ∧ s.cellCw ≠ s.cellCcw ∧
  s.orientBit ≤ 1 ∧ (s.flags = qssiSecActiveFlag ∨ s.flags = qssiSecTangentFlags) ∧
  qssiSectorJetValid s

private def QssiSecPairOk (s1 s2 : QssiSectorModel) : Prop :=
  qssiSectorJetLt s1 s2 ∧ s1.cellCcw = s2.cellCw

public theorem brep_qssi_check_one_branch_sectors_wp (Γ : Env)
    (hJet : Γ.Has "brep_qssi_sector_jet_lt" brepQssiSectorJetLtSpec) :
    ∀ xs m Q X, brepQssiCheckOneBranchSectorsSpec xs m Q X →
      Func.wp Γ brep_qssi_check_one_branch_sectors.body xs m Q X := by
  dsimp only [brep_qssi_check_one_branch_sectors]
  rintro ⟨secPtr, sfBv, sdBv, bidBv, nCBv, nFBv, ⟨⟩⟩ m Q X
    ⟨sectors, hArrSec, hSecMaxLen, hRangeLe, hQ⟩
  have hLenSec : sectors.length < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hSecMaxLen (by decide)
  dsimp only [Func.wp, brep_qssi_check_one_branch_sectors_body]
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le hc fun hOk => hOk.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le hc fun hOk => hOk.2.2.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le hc fun hOk => hOk.2.2.2.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_of_bv_eq0 rfl hc fun hOk => hOk.2.2.2.2.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_lt_le hc fun hOk => hOk.2.2.2.2.2.2.2.1
    ftactic =>
      rename_i hSdGe2B hSdLeB _ hCGe2B hCLeB hFne0
      have hSdGe2 : 2 ≤ sdBv.toNat := Nat.le_of_not_lt hSdGe2B
      have hSdLe : sdBv.toNat ≤ qssiMaxSectors := Nat.le_of_not_lt hSdLeB
      have hCGe2 : 2 ≤ nCBv.toNat := Nat.le_of_not_lt hCGe2B
      have hCLe : nCBv.toNat ≤ qssiMaxCells := Nat.le_of_not_lt hCLeB
      have hFPos : 1 ≤ nFBv.toNat := pos_of_bv_ne0 rfl hFne0
      have hFLe : nFBv.toNat ≤ qssiMaxFaces := Nat.le_of_not_lt hc
      floop_inv
        (inv := fun (k, ()) ml =>
          ml = m ∧ k.toNat ≤ sdBv.toNat ∧
          (∀ (j : Nat) (_ : j < sdBv.toNat) (hidx : sfBv.toNat + j < sectors.length),
            j < k.toNat → QssiSecEntryOk (sectors[sfBv.toNat + j]'hidx) bidBv.toNat
              nCBv.toNat nFBv.toNat) ∧
          (∀ (j : Nat) (_ : j + 1 < sdBv.toNat) (hidx1 : sfBv.toNat + j < sectors.length)
            (hidx2 : sfBv.toNat + j + 1 < sectors.length),
            j + 1 < k.toNat → QssiSecPairOk (sectors[sfBv.toNat + j]'hidx1)
              (sectors[sfBv.toNat + j + 1]'hidx2)))
        (μ := fun (k, ()) => sdBv.toNat - k.toNat)
      · fjump
        exact ⟨rfl, Nat.zero_le _, fun _ _ _ hj => absurd hj (Nat.not_lt_zero _),
          fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
      · rename_i ih hkLe hPrevS hPrevStep
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hkLt : k.toNat < sdBv.toNat := hc
              have hIdxLt : sfBv.toNat + k.toNat < sectors.length :=
                Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkLt _) hRangeLe
              have hIdxNat : (sfBv + k).toNat = sfBv.toNat + k.toNat :=
                bv64_add_toNat (Nat.lt_trans hIdxLt hLenSec)
              have hS := sectorArr_at_idx hArrSec (sfBv + k) hIdxNat hIdxLt
              let s := sectors[sfBv.toNat + k.toNat]'hIdxLt
              have hBid32 := hS.1; have hFid32 := hS.2.1; have hCw32 := hS.2.2.1
              have hCcw32 := hS.2.2.2.1; have hOri32 := hS.2.2.2.2.1
              have hTxR := hS.2.2.2.2.2.1; have hTyR := hS.2.2.2.2.2.2.1
              have hKpR := hS.2.2.2.2.2.2.2.1
              sym =>
                ftactic => apply wp_load32_qs hS.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hS.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hS.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load64_qs hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load64_qs hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load64_qs hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hne : s.branchId ≠ bidBv.toNat := fun h =>
                      hc ((zext32_eq_bv_iff_qs hBid32).mpr h)
                    exact fail6_iff_qs fun hOk =>
                      hne (hOk.2.2.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt).1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_le_lt (le_of_mod32_ge hFid32 hc) fun hOk =>
                      (hOk.2.2.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2.1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_le_lt (le_of_mod32_ge hCw32 hc) fun hOk =>
                      (hOk.2.2.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2.2.1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_le_lt (le_of_mod32_ge hCcw32 hc) fun hOk =>
                      (hOk.2.2.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2.2.2.1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have heq := (zext32_eq_iff_qs hCw32 hCcw32).mp hc
                    exact fail6_iff_qs fun hOk =>
                      (hOk.2.2.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2.2.2.2.1 heq
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_lt_le (lt_of_mod32_gt hOri32 hc) fun hOk =>
                      (hOk.2.2.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2.2.2.2.2.1
                ftactic =>
                  rename_i hBidEqB hFidLtB hCwLtB hCcwLtB hCwNeB
                  have hBidEq : s.branchId = bidBv.toNat := (zext32_eq_bv_iff_qs hBid32).mp hBidEqB
                  have hFidLt : s.faceId < nFBv.toNat := lt_of_not_mod32_ge hFid32 hFidLtB
                  have hCwLt : s.cellCw < nCBv.toNat := lt_of_not_mod32_ge hCw32 hCwLtB
                  have hCcwLt : s.cellCcw < nCBv.toNat := lt_of_not_mod32_ge hCcw32 hCcwLtB
                  have hCwNe : s.cellCw ≠ s.cellCcw := fun h =>
                    hCwNeB ((zext32_eq_iff_qs hCw32 hCcw32).mpr h)
                  have hOriLe : s.orientBit ≤ 1 := le_of_not_mod32_gt hOri32 hc
                  clear hBid32 hFid32 hCcw32 hOri32 hBidEqB hFidLtB hCwLtB hCcwLtB hCwNeB
                  apply wp_join_group (ts := [])
                    (P := fun _ ml => m = ml ∧
                      (s.flags = qssiSecActiveFlag ∨ s.flags = qssiSecTangentFlags))
                  · rintro _JFl ⟨⟩ ml ⟨rfl, hFlOk⟩
                    dsimp only [Blocks.get]
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          exact fail6_iff_qs fun hOk =>
                            bv64_shift_gt_1m_qs hTxR hc
                              (hOk.2.2.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2.2.2.2.2.2.2.1.1
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          exact fail6_iff_qs fun hOk =>
                            bv64_shift_gt_1m_qs hTyR hc
                              (hOk.2.2.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2.2.2.2.2.2.2.1.2.1
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          exact fail6_iff_qs fun hOk =>
                            bv64_shift_gt_1m_qs hKpR hc
                              (hOk.2.2.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2.2.2.2.2.2.2.1.2.2.1
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have ⟨hx0Bv, hy0Bv⟩ := (bv64_or_eq_zero_iff_qs _ _).mp hc
                          have hx0 := (bv64_ofInt_eq_zero_iff_qs hTxR).mp hx0Bv
                          have hy0 := (bv64_ofInt_eq_zero_iff_qs hTyR).mp hy0Bv
                          exact fail6_iff_qs fun hOk => by
                            rcases (hOk.2.2.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2.2.2.2.2.2.2.1.2.2.2
                              with h | h
                            · exact h hx0
                            · exact h hy0
                      ftactic =>
                        rename_i hTxHc hTyHc hKpHc
                        have hTxB := bv64_shift_not_gt_1m_qs hTxR hTxHc
                        have hTyB := bv64_shift_not_gt_1m_qs hTyR hTyHc
                        have hKpB := bv64_shift_not_gt_1m_qs hKpR hKpHc
                        have hNz : s.tx ≠ 0 ∨ s.ty ≠ 0 := by
                          by_cases hx0 : s.tx = 0
                          · right; intro hy0; apply hc
                            exact (bv64_or_eq_zero_iff_qs _ _).mpr
                              ⟨(bv64_ofInt_eq_zero_iff_qs hTxR).mpr hx0,
                               (bv64_ofInt_eq_zero_iff_qs hTyR).mpr hy0⟩
                          · exact Or.inl hx0
                        have hJetOk : qssiSectorJetValid s := ⟨hTxB, hTyB, hKpB, hNz⟩
                        have hEntryOk : QssiSecEntryOk s bidBv.toNat nCBv.toNat nFBv.toNat :=
                          ⟨hBidEq, hFidLt, hCwLt, hCcwLt, hCwNe, hOriLe, hFlOk, hJetOk⟩
                        clear hTxR hTyR hKpR hTxHc hTyHc hKpHc hTxB hTyB hKpB hNz
                          hBidEq hFidLt hCwLt hCcwLt hCwNe hOriLe hFlOk
                        apply wp_join_group (ts := [])
                          (P := fun _ ml => m = ml ∧
                            ∀ (j : Nat), j + 1 = k.toNat →
                              ∀ (hidxP : sfBv.toNat + j < sectors.length),
                                QssiSecPairOk (sectors[sfBv.toNat + j]'hidxP) s)
                        · rintro _JStep ⟨⟩ ml ⟨rfl, hStepOk⟩
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact loop_mu_dec hkLt sdBv.isLt
                            · ftactic =>
                                refine ⟨rfl, loop_step_le hkLt sdBv.isLt,
                                  fun j hj hidxj hjl => ?_,
                                  fun j hjn hidx1 hidx2 hjl => ?_⟩
                                · have hjl' : j < k.toNat + 1 :=
                                    loop_step_toNat hkLt sdBv.isLt ▸ hjl
                                  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hjl') with hlt | rfl
                                  · exact hPrevS j hj hidxj hlt
                                  · exact hEntryOk
                                · have hjl' : j + 1 < k.toNat + 1 :=
                                    loop_step_toNat hkLt sdBv.isLt ▸ hjl
                                  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hjl') with hlt | hjeq
                                  · exact hPrevStep j hjn hidx1 hidx2 hlt
                                  · have h2 : sectors[sfBv.toNat + j + 1]'hidx2 = s := by
                                      have hEq : sfBv.toNat + j + 1 = sfBv.toNat + k.toNat := by
                                        rw [Nat.add_assoc, hjeq]
                                      simp [s, hEq]
                                    rw [h2]; exact hStepOk j hjeq hidx1
                        · intro JStep hJStep
                          clear hEntryOk
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hkPos : 1 ≤ k.toNat := hc
                                let j := k.toNat - 1
                                have hj1 : j + 1 = k.toNat := Nat.sub_add_cancel hkPos
                                have hjLtK : j < k.toNat := hj1 ▸ Nat.lt_succ_self j
                                have hjLtSd : j < sdBv.toNat := Nat.lt_trans hjLtK hkLt
                                have hEqIdx : sfBv.toNat + j + 1 = sfBv.toNat + k.toNat := by
                                  rw [Nat.add_assoc, hj1]
                                have hPrvNat : (sfBv + k - 1#64).toNat = sfBv.toNat + j := by
                                  have hLe1 : (1#64 : BitVec 64).toNat ≤ (sfBv + k).toNat := by
                                    rw [hIdxNat]; exact Nat.le_trans hkPos (Nat.le_add_left ..)
                                  rw [bv64_sub_toNat hLe1, hIdxNat]
                                  exact Nat.add_sub_assoc hkPos sfBv.toNat
                                have hPrvLt : sfBv.toNat + j < sectors.length :=
                                  Nat.lt_trans (Nat.add_lt_add_left hjLtK _) hIdxLt
                                have hSp := sectorArr_at_idx hArrSec (sfBv + k - 1#64)
                                  hPrvNat hPrvLt
                                let sp := sectors[sfBv.toNat + j]'hPrvLt
                                have hSpCcw32 := hSp.2.2.2.1
                                have hSpJet := (hPrevS j hjLtSd hPrvLt hjLtK).2.2.2.2.2.2.2
                                apply wp_call_of_spec; apply hJet
                                dsimp only [vals, Arg.val, brepQssiSectorJetLtSpec]
                                refine ⟨sp, s, hSp, hS, hSpJet, hJetOk, ?_⟩
                                intro rc hrc hiff
                                clear hArrSec hPrevS hPrevStep ih hSpJet hJetOk hS
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => exact Or.inr rfl
                                  · ftactic =>
                                      have hNotLt : ¬ qssiSectorJetLt sp s := fun h =>
                                        hc (hiff.mpr h)
                                      exact fail6_iff_qs fun hOk => by
                                        have h1 := ((hOk.2.2.2.2.2.2.2.2.1 j hjLtSd
                                          hPrvLt).2.2.2.2.2.2.2.2 (hj1.symm ▸ hkLt)
                                          (hEqIdx.symm ▸ hIdxLt)).1
                                        have hS2 :
                                            sectors[sfBv.toNat + j + 1]'(hEqIdx.symm ▸ hIdxLt) =
                                              s := by simp [s, hEqIdx]
                                        rw [hS2] at h1; exact hNotLt h1
                                  ftactic =>
                                    have hJetLt : qssiSectorJetLt sp s := hiff.mp hc
                                    sym =>
                                      ftactic =>
                                        apply wp_load32_qs hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                      fsteps_nogrp
                                      · ftactic => exact Or.inr rfl
                                      · ftactic =>
                                          have hne : sp.cellCcw ≠ s.cellCw := fun h =>
                                            hc ((zext32_eq_iff_qs hSpCcw32 hCw32).mpr h)
                                          exact fail6_iff_qs fun hOk => by
                                            have h1 := ((hOk.2.2.2.2.2.2.2.2.1 j hjLtSd
                                              hPrvLt).2.2.2.2.2.2.2.2 (hj1.symm ▸ hkLt)
                                              (hEqIdx.symm ▸ hIdxLt)).2
                                            have hS2 :
                                                sectors[sfBv.toNat + j + 1]'(hEqIdx.symm ▸ hIdxLt) =
                                                  s := by simp [s, hEqIdx]
                                            rw [hS2] at h1; exact hne h1
                                      · ftactic =>
                                          have hCcwEq : sp.cellCcw = s.cellCw :=
                                            (zext32_eq_iff_qs hSpCcw32 hCw32).mp hc
                                          refine ⟨rfl, fun j' hj' hidxP => ?_⟩
                                          have hjEq : j' = j := Nat.succ.inj (hj'.trans hj1.symm)
                                          subst hjEq; exact ⟨hJetLt, hCcwEq⟩
                            · ftactic =>
                                have hk0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hc)
                                exact ⟨rfl, fun j hjeq =>
                                  absurd (hjeq.trans hk0) (Nat.succ_ne_zero j)⟩
                  · intro JFl hJFl
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          rename_i hne1
                          exact fail6_iff_qs fun hOk =>
                            (hOk.2.2.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2.2.2.2.2.2.1.elim hne1 hc
                      · ftactic => exact ⟨rfl, Or.inr hc⟩
                      · ftactic => exact ⟨rfl, Or.inl hc⟩
          · ftactic =>
              have hkEq := loop_exit_eq hkLe hc
              have hSdPos : 1 ≤ sdBv.toNat := Nat.le_trans (by decide) hSdGe2
              have hAddNat : (sfBv + sdBv).toNat = sfBv.toNat + sdBv.toNat :=
                bv64_add_toNat (Nat.lt_of_le_of_lt hRangeLe hLenSec)
              have hLastNat : (sfBv + sdBv - 1#64).toNat = sfBv.toNat + sdBv.toNat - 1 := by
                rw [bv64_sub_toNat
                  (by rw [hAddNat]; exact Nat.le_trans hSdPos (Nat.le_add_left ..)),
                  hAddNat]; rfl
              have hLastLt : sfBv.toNat + sdBv.toNat - 1 < sectors.length :=
                Nat.lt_of_lt_of_le
                  (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide)
                    (Nat.le_trans hSdGe2 (Nat.le_add_left ..))) (by decide))
                  hRangeLe
              have hFirstLt : sfBv.toNat < sectors.length :=
                Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hSdPos) hRangeLe
              have hSL := sectorArr_at_idx hArrSec (sfBv + sdBv - 1#64) hLastNat hLastLt
              have hSF := sectorArr_at_idx hArrSec sfBv rfl hFirstLt
              have hLCcw32 := hSL.2.2.2.1
              have hFCw32 := hSF.2.2.1
              sym =>
                ftactic => apply wp_load32_qs hSL.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hSF.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hne : (sectors[sfBv.toNat + sdBv.toNat - 1]'hLastLt).cellCcw ≠
                        (sectors[sfBv.toNat]'hFirstLt).cellCw := fun h =>
                      hc ((zext32_eq_iff_qs hLCcw32 hFCw32).mpr h)
                    exact fail6_iff_qs fun hOk => hne (hOk.2.2.2.2.2.2.2.2.2 hLastLt hFirstLt)
                · ftactic => exact Or.inl rfl
                · ftactic =>
                    have hWrapEq : (sectors[sfBv.toNat + sdBv.toNat - 1]'hLastLt).cellCcw =
                        (sectors[sfBv.toNat]'hFirstLt).cellCw :=
                      (zext32_eq_iff_qs hLCcw32 hFCw32).mp hc
                    exact ⟨fun _ => ⟨hSdGe2, hSdLe, hRangeLe, hSecMaxLen, hCGe2, hCLe,
                      hFPos, hFLe,
                      fun j hj hidx =>
                        let h1 := hPrevS j hj hidx (hkEq.symm ▸ hj)
                        ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
                         h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2,
                         fun hjn hidx2 => hPrevStep j hjn hidx hidx2 (hkEq.symm ▸ hjn)⟩,
                      fun _ _ => hWrapEq⟩, fun _ => rfl⟩

#assert_std3 brep_qssi_check_one_branch_sectors_wp

end LeanQbe.T.Examples.BRep.Proofs
