/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.CertCheck
public import LeanQbe.T.Examples.BRep.Spec.CertCheck
import LeanQbe.T.Examples.BRep.Proofs.Tier0Math
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2 WP Proofs — Sheet Watertightness & Zero-Bignum Disjoint-BVH Certifier
  (`BRep/Proofs/CertCheckWp.lean`)

`Γ`-parametric `FrameCalc` V2 (`fsteps_straight`, `fguard*`, `floop_inv`, `fperm`, `<= std3`,
`0 sorry`) WP proofs for all `3` pure-GPR dual-arch proof-carrying checkers in
`BRep/Src/CertCheck.lean`:
* `brep_check_sheet_topo_wp`: returning `BREP_OK (1)` certifies `SheetRef.IsWatertight s`!
* `brep_check_disjoint_item_wp`: returning `BREP_OK (1)` certifies finite ordered boxes and
  `SetDisjoint3 nodA.pointSet nodB.pointSet`!
* `brep_check_disjoint_items_all_wp`: returning `BREP_OK (1)` certifies disjointness for every
  item (with non-empty, non-null `wit->items`)!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.CertCheck
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## Private BitVec, Load & Array-Split Helpers -/

private theorem bv64_add_stride (p : BitVec 64) (s i : Nat) :
    p + BitVec.ofNat 64 s + BitVec.ofNat 64 (s * i) = p + BitVec.ofNat 64 (s * (i + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm]

private theorem bv32_zext64_toNat (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  have : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = (n % 2 ^ 32) % 2 ^ 64 := by
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [this, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide))]

private theorem bv64_ptr_mul (p k s : BitVec 64) (sn : Nat) (hs : s.toNat = sn) :
    p + k * s = p + BitVec.ofNat 64 (sn * k.toNat) := by
  subst hs; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm]

private theorem bv64_ptr_mul_zext32 (p s : BitVec 64) (sn n : Nat) (hn : n < 2 ^ 32)
    (hs : s.toNat = sn) :
    p + BitVec.setWidth 64 (BitVec.ofNat 32 n) * s = p + BitVec.ofNat 64 (sn * n) := by
  subst hs; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, bv32_zext64_toNat _ hn, Nat.mul_comm]

private theorem bv64_add_one_toNat (x : BitVec 64) {n : Nat} (hlt : x.toNat < n)
    (hn : n < 2 ^ 64) : (x + 1).toNat = x.toNat + 1 := by
  change (x + 1#64).toNat = x.toNat + 1
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) hn)]

private theorem sub_succ_lt {a b n : Nat} (h : a = b + 1) (hlt : b < n) : n - a < n - b := by
  rw [h]; exact Nat.sub_lt_sub_left hlt (Nat.lt_succ_self b)

private theorem bv64_ne_zero_pos {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun h0 => h (BitVec.eq_of_toNat_eq h0)

private theorem zext32_lt_of_lt {n : Nat} {lim : BitVec 64} (hn : n < 2 ^ 32)
    (h : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat < lim.toNat) : n < lim.toNat := by
  rwa [bv32_zext64_toNat _ hn] at h

private theorem zext32_lt_ofNat {n len : Nat} (hn : n < 2 ^ 32) (hlen : len < 2 ^ 56)
    (h : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat < (BitVec.ofNat 64 len).toNat) :
    n < len := by
  rw [bv32_zext64_toNat _ hn, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans hlen (by decide))] at h
  exact h

private theorem bv32_ofNat_eq_nat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : BitVec.ofNat 32 a = BitVec.ofNat 32 b) : a = b := by
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  exact h1

private theorem bv32_zext64_eq_bv64 {a : Nat} {x : BitVec 64} (ha : a < 2 ^ 32)
    (h : BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = x) : a = x.toNat := by
  have h1 := congrArg BitVec.toNat h
  rwa [bv32_zext64_toNat _ ha] at h1

private theorem bv32_zext64_ne_bv64 {a : Nat} {x : BitVec 64} (ha : a < 2 ^ 32)
    (h : BitVec.zeroExtend 64 (BitVec.ofNat 32 a) ≠ x) : a ≠ x.toNat :=
  fun heq => h (BitVec.eq_of_toNat_eq (by rw [bv32_zext64_toNat _ ha, heq]))

private theorem bv32_zext64_eq_nat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = BitVec.zeroExtend 64 (BitVec.ofNat 32 b)) :
    a = b := by
  have h1 := congrArg BitVec.toNat h
  rwa [bv32_zext64_toNat _ ha, bv32_zext64_toNat _ hb] at h1

private theorem loadVal_cell32 {a : BitVec 64} {v : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell (t := i32) a v ⋆ R) m) : loadVal m i32 a = some v :=
  loadVal_cell (t := i32) (by decide) h

private theorem wp_load64 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem wp_load32 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem bvhNodeArrayAt_split {p : BitVec 64} {surfs : List (Pt3 → CReal)} :
    ∀ (ns : List BvhNodeModel) (i : Nat) (hi : i < ns.length),
      BvhNodeArrayAt p surfs ns =
        (BvhNodeAt (p + BitVec.ofNat 64 (64 * i)) (ns[i]'hi) surfs ⋆
         (BvhNodeArrayAt p surfs (ns.take i) ⋆
          BvhNodeArrayAt (p + BitVec.ofNat 64 (64 * (i + 1))) surfs (ns.drop (i + 1))))
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | n :: rest, 0, _ => by
      funext m; simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
        List.take_zero, List.drop_succ_cons, List.drop_zero, BvhNodeArrayAt]
      exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | n :: rest, i + 1, hi => by
      have ih := bvhNodeArrayAt_split (p := p + 64#64) (surfs := surfs) rest i
        (Nat.lt_of_succ_lt_succ hi)
      funext m; simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons,
        BvhNodeArrayAt]
      rw [ih, bv64_add_stride p 64 i, bv64_add_stride p 64 (i + 1)]
      exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem surfProxyArrayAt_split {p : BitVec 64} :
    ∀ (fs : List (Pt3 → CReal)) (i : Nat) (hi : i < fs.length),
      SurfProxyArrayAt p fs =
        (SurfProxyAt (p + BitVec.ofNat 64 (224 * i)) (fs[i]'hi) ⋆
         (SurfProxyArrayAt p (fs.take i) ⋆
          SurfProxyArrayAt (p + BitVec.ofNat 64 (224 * (i + 1))) (fs.drop (i + 1))))
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | f :: rest, 0, _ => by
      funext m; simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
        List.take_zero, List.drop_succ_cons, List.drop_zero, SurfProxyArrayAt]
      exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | f :: rest, i + 1, hi => by
      have ih := surfProxyArrayAt_split (p := p + 224#64) rest i (Nat.lt_of_succ_lt_succ hi)
      funext m; simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons,
        SurfProxyArrayAt]
      rw [ih, bv64_add_stride p 224 i, bv64_add_stride p 224 (i + 1)]
      exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem disjointItemArrayAt_split {p : BitVec 64} :
    ∀ (its : List DisjointItemModel) (i : Nat) (hi : i < its.length),
      DisjointItemArrayAt p its =
        (DisjointItemAt (p + BitVec.ofNat 64 (40 * i)) (its[i]'hi) ⋆
         (DisjointItemArrayAt p (its.take i) ⋆
          DisjointItemArrayAt (p + BitVec.ofNat 64 (40 * (i + 1))) (its.drop (i + 1))))
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | it :: rest, 0, _ => by
      funext m; simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
        List.take_zero, List.drop_succ_cons, List.drop_zero, DisjointItemArrayAt]
      exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | it :: rest, i + 1, hi => by
      have ih := disjointItemArrayAt_split (p := p + 40#64) rest i (Nat.lt_of_succ_lt_succ hi)
      funext m; simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons,
        DisjointItemArrayAt]
      rw [ih, bv64_add_stride p 40 i, bv64_add_stride p 40 (i + 1)]
      exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem keyIsFinite_of_bounds (k : BitVec 64)
    (hLo : 0x0010000000000000 ≤ k.toNat) (hHi : k.toNat ≤ 0xFFEFFFFFFFFFFFFF)
    (hNe : k ≠ 0x7FFFFFFFFFFFFFFF#64) :
    keyIsFinite k = true := by
  have hkLt : k.toNat < 2 ^ 64 := k.isLt
  unfold keyIsFinite f64BitsIsFinite f64ExpBits keyToF64Bits
  have hNeB : (k != 0x7FFFFFFFFFFFFFFF#64) = true := by simp [bne, hNe]
  rw [hNeB, Bool.true_and, decide_eq_true_eq]
  by_cases hZero : k = 0x8000000000000000#64
  · subst hZero; decide
  · have hZeroB : (k == 0x8000000000000000#64) = false := beq_false_of_ne hZero
    rw [hZeroB]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hExpOf : ∀ u : BitVec 64,
        ((u >>> 52) &&& 0x7FF#64).toNat = (u.toNat / 2 ^ 52) % 2048 := by
      intro u
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
      change (u.toNat >>> 52) &&& (2 ^ 11 - 1) = (u.toNat / 2 ^ 52) % 2048
      rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
    have hMsb : (k &&& 0x8000000000000000#64).toNat =
        if 2 ^ 63 ≤ k.toNat then 2 ^ 63 else 0 := by
      rw [BitVec.toNat_and, show (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 by decide]
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow]
      by_cases hi : i = 63
      · subst hi
        simp only [decide_true, Bool.and_true]
        by_cases hge : 2 ^ 63 ≤ k.toNat
        · simp only [hge, ↓reduceIte, Nat.testBit_two_pow, decide_true]
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
          rw [show k.toNat / 2 ^ 63 = 1 by omega]; decide
        · simp only [hge, ↓reduceIte, Nat.zero_testBit]
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
          rw [Nat.div_eq_of_lt (by omega)]; decide
      · have hne : decide (63 = i) = false := by simp; omega
        rw [hne, Bool.and_false]
        split
        · rw [Nat.testBit_two_pow, hne]
        · simp
    by_cases hSign : 2 ^ 63 ≤ k.toNat
    · have hCond : ((k &&& 0x8000000000000000#64) != 0#64) = true := by
        rw [bne_iff_ne]; intro h0
        have := congrArg BitVec.toNat h0; rw [hMsb] at this; simp [hSign] at this
      rw [hCond]; simp only [↓reduceIte]
      have hExpXor : ((k ^^^ 0x8000000000000000#64) >>> 52) &&& 0x7FF#64 =
          (k >>> 52) &&& 0x7FF#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]
        by_cases h11 : i < 11
        · have hb : (0x8000000000000000#64 : BitVec 64).getLsbD (52 + i) = false := by
            have : 52 + i < 63 := by omega
            simp only [BitVec.getLsbD, show (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 by
              decide, Nat.testBit_two_pow]
            simp; omega
          simp [hb]
        · have hb : (0x7FF#64 : BitVec 64).getLsbD i = false := by
            simp only [BitVec.getLsbD, show (0x7FF#64 : BitVec 64).toNat = 2047 by decide,
              Nat.testBit, Nat.shiftRight_eq_div_pow]
            have hp : 2 ^ 11 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
            rw [Nat.div_eq_of_lt (by omega)]; rfl
          simp [hb]
      rw [hExpXor, hExpOf]; omega
    · have hCond : ((k &&& 0x8000000000000000#64) != 0#64) = false := by
        rw [bne_eq_false_iff_eq]
        apply BitVec.eq_of_toNat_eq; rw [hMsb]; simp [hSign]
      rw [hCond]; simp only [Bool.false_eq_true, ↓reduceIte, hExpOf]
      have hNotNat : (~~~k).toNat = 2 ^ 64 - 1 - k.toNat := BitVec.toNat_not
      rw [hNotNat]; omega

private theorem axis_wf_of_guards (lo hi : BitVec 64)
    (h1 : 0x0010000000000000 ≤ lo.toNat) (h2 : lo.toNat ≤ hi.toNat)
    (h3 : hi.toNat ≤ 0xFFEFFFFFFFFFFFFF)
    (h4 : lo ≠ 0x7FFFFFFFFFFFFFFF#64) (h5 : hi ≠ 0x7FFFFFFFFFFFFFFF#64) :
    keyIsFinite lo = true ∧ keyIsFinite hi = true ∧ lo ≤ hi :=
  ⟨keyIsFinite_of_bounds lo h1 (Nat.le_trans h2 h3) h4,
   keyIsFinite_of_bounds hi (Nat.le_trans h1 h2) h3 h5,
   BitVec.le_def.mpr h2⟩

private theorem ivBox3RawAt_loads {p : BitVec 64} {b : IvBox3Keys}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (IvBox3RawAt p b ⋆ R) m) :
    loadVal m i64 p = some b.xmin_k ∧
    loadVal m i64 (p + 8#64) = some b.xmax_k ∧
    loadVal m i64 (p + 16#64) = some b.ymin_k ∧
    loadVal m i64 (p + 24#64) = some b.ymax_k ∧
    loadVal m i64 (p + 32#64) = some b.zmin_k ∧
    loadVal m i64 (p + 40#64) = some b.zmax_k := by
  simp only [IvBox3RawAt, array64] at hm
  have ha1 : p + 8 = p + 8#64 := rfl
  have ha2 : p + 8 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : p + 8 + 8 + 8 = p + 24#64 := by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have ha4 : p + 8 + 8 + 8 + 8 = p + 32#64 := by
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have ha5 : p + 8 + 8 + 8 + 8 + 8 = p + 40#64 := by
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [ha5, ha4, ha3, ha2, ha1] at hm
  have hflat : (cell64 p b.xmin_k ⋆ cell64 (p + 8#64) b.xmax_k ⋆
      cell64 (p + 16#64) b.ymin_k ⋆ cell64 (p + 24#64) b.ymax_k ⋆
      cell64 (p + 32#64) b.zmin_k ⋆ cell64 (p + 40#64) b.zmax_k ⋆ R) m := by fperm hm
  exact ⟨loadVal_cell64 (by fperm hflat), loadVal_cell64 (by fperm hflat),
    loadVal_cell64 (by fperm hflat), loadVal_cell64 (by fperm hflat),
    loadVal_cell64 (by fperm hflat), loadVal_cell64 (by fperm hflat)⟩

private theorem ivBox3At_of_raw {p : BitVec 64} {b : IvBox3Keys} {R : Mem 64 → Prop} {m : Mem 64}
    (hWf : b.Wf) (h : (IvBox3RawAt p b ⋆ R) m) : (IvBox3At p b ⋆ R) m := by
  rcases sep_iff.mp h with ⟨m1, m2, hd, hu, hRaw, hR⟩
  exact sep_iff.mpr ⟨m1, m2, hd, hu, ⟨hWf, hRaw⟩, hR⟩

private theorem ivBox3RawAt_of_at {p : BitVec 64} {b : IvBox3Keys} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (IvBox3At p b ⋆ R) m) : (IvBox3RawAt p b ⋆ R) m := by
  rcases sep_iff.mp h with ⟨m1, m2, hd, hu, ⟨_, hRaw⟩, hR⟩
  exact sep_iff.mpr ⟨m1, m2, hd, hu, hRaw, hR⟩

private theorem aabb_pack {pA pB : BitVec 64} {bA bB : IvBox3Keys}
    {Frame : Mem 64 → Prop} {m : Mem 64} (hWfA : bA.Wf) (hWfB : bB.Wf)
    (hm : (IvBox3RawAt pA bA ⋆ IvBox3RawAt pB bB ⋆ Frame) m) :
    (IvBox3At pA bA ⋆ IvBox3At pB bB ⋆ Frame) m := by
  have h1 : (IvBox3RawAt pA bA ⋆ (IvBox3RawAt pB bB ⋆ Frame)) m := by fperm hm
  have h2 : (IvBox3RawAt pB bB ⋆ (IvBox3At pA bA ⋆ Frame)) m := by
    have := ivBox3At_of_raw hWfA h1; fperm this
  have h3 := ivBox3At_of_raw hWfB h2; fperm h3

private theorem implicit_pack {pBox sPtr scrPtr : BitVec 64} {box : IvBox3Keys}
    {surfs : List (Pt3 → CReal)} {Frame : Mem 64 → Prop} {m : Mem 64}
    (hWf : box.Wf) {idx : Nat} (hLt : idx < surfs.length)
    (hm : (IvBox3RawAt pBox box ⋆ SurfProxyArrayAt sPtr surfs ⋆
      Fb64ArraySlot scrPtr 10 ⋆ Frame) m) :
    ∃ (Rest : Mem 64 → Prop),
      (SurfProxyAt (sPtr + BitVec.ofNat 64 (224 * idx)) (surfs[idx]'hLt) ⋆
       IvBox3At pBox box ⋆ Fb64ArraySlot scrPtr 10 ⋆ Rest) m ∧
      (∀ m', (SurfProxyAt (sPtr + BitVec.ofNat 64 (224 * idx)) (surfs[idx]'hLt) ⋆
        IvBox3At pBox box ⋆ Fb64ArraySlot scrPtr 10 ⋆ Rest) m' →
        (IvBox3RawAt pBox box ⋆ SurfProxyArrayAt sPtr surfs ⋆
         Fb64ArraySlot scrPtr 10 ⋆ Frame) m') := by
  have hsp := surfProxyArrayAt_split (p := sPtr) surfs idx hLt
  refine ⟨SurfProxyArrayAt sPtr (surfs.take idx) ⋆
    SurfProxyArrayAt (sPtr + BitVec.ofNat 64 (224 * (idx + 1))) (surfs.drop (idx + 1)) ⋆
    Frame, ?_, ?_⟩
  · rw [hsp] at hm
    have h1 : (IvBox3RawAt pBox box ⋆
        (SurfProxyAt (sPtr + BitVec.ofNat 64 (224 * idx)) (surfs[idx]'hLt) ⋆
         Fb64ArraySlot scrPtr 10 ⋆
         (SurfProxyArrayAt sPtr (surfs.take idx) ⋆
          SurfProxyArrayAt (sPtr + BitVec.ofNat 64 (224 * (idx + 1))) (surfs.drop (idx + 1)) ⋆
          Frame))) m := by fperm hm
    have h2 := ivBox3At_of_raw hWf h1; fperm h2
  · intro m' hm'
    have h1 : (IvBox3At pBox box ⋆
        (SurfProxyAt (sPtr + BitVec.ofNat 64 (224 * idx)) (surfs[idx]'hLt) ⋆
         Fb64ArraySlot scrPtr 10 ⋆
         (SurfProxyArrayAt sPtr (surfs.take idx) ⋆
          SurfProxyArrayAt (sPtr + BitVec.ofNat 64 (224 * (idx + 1))) (surfs.drop (idx + 1)) ⋆
          Frame))) m' := by fperm hm'
    have h2 := ivBox3RawAt_of_at h1; rw [hsp]; fperm h2

private theorem implicit_pack_zext32 {pBox sPtr scrPtr : BitVec 64} {box : IvBox3Keys}
    {surfs : List (Pt3 → CReal)} {Frame : Mem 64 → Prop} {m : Mem 64}
    (hWf : box.Wf) {idx : Nat} (hIdx32 : idx < 2 ^ 32) (hLt : idx < surfs.length)
    (hm : (IvBox3RawAt pBox box ⋆ SurfProxyArrayAt sPtr surfs ⋆
      Fb64ArraySlot scrPtr 10 ⋆ Frame) m) :
    ∃ (Rest : Mem 64 → Prop),
      (SurfProxyAt (sPtr + BitVec.setWidth 64 (BitVec.ofNat 32 idx) * 224) (surfs[idx]'hLt) ⋆
       IvBox3At pBox box ⋆ Fb64ArraySlot scrPtr 10 ⋆ Rest) m ∧
      (∀ m', (SurfProxyAt (sPtr + BitVec.setWidth 64 (BitVec.ofNat 32 idx) * 224) (surfs[idx]'hLt) ⋆
        IvBox3At pBox box ⋆ Fb64ArraySlot scrPtr 10 ⋆ Rest) m' →
        (IvBox3RawAt pBox box ⋆ SurfProxyArrayAt sPtr surfs ⋆
         Fb64ArraySlot scrPtr 10 ⋆ Frame) m') := by
  rw [bv64_ptr_mul_zext32 sPtr 224 224 idx hIdx32 rfl]
  exact implicit_pack hWf hLt hm

private theorem wp_axis_guard {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {lo hi : BitVec 64} {k : Expr Val Cont [i64]}
    (hQ6 : Q (6#64, ()) m)
    (hk : keyIsFinite lo = true ∧ keyIsFinite hi = true ∧ lo ≤ hi → wp Γ Q X k m) :
    wp Γ Q X
      (.let_ ⟨.cmp .ult i64 .bool rfl, (.var lo, .imm 4503599627370496, ())⟩ fun p =>
        .jnz (.var p.fst) (.ret (.imm 6, ()))
          (.let_ ⟨.cmp .ugt i64 .bool rfl, (.var lo, .var hi, ())⟩ fun p =>
            .jnz (.var p.fst) (.ret (.imm 6, ()))
              (.let_ ⟨.cmp .ugt i64 .bool rfl, (.var hi, .imm 18442240474082181119, ())⟩ fun p =>
                .jnz (.var p.fst) (.ret (.imm 6, ()))
                  (.let_ ⟨.cmp .eq i64 .bool rfl, (.var lo, .imm 9223372036854775807, ())⟩ fun p =>
                    .jnz (.var p.fst) (.ret (.imm 6, ()))
                      (.let_ ⟨.cmp .eq i64 .bool rfl,
                          (.var hi, .imm 9223372036854775807, ())⟩ fun p =>
                        .jnz (.var p.fst) (.ret (.imm 6, ())) k))))) m := by
  fguard_ok hQ6 => h1; fguard_ok hQ6 => h2; fguard_ok hQ6 => h3
  fguard_ok hQ6 => h4; fguard_ok hQ6 => h5
  exact hk (axis_wf_of_guards lo hi h1 h2 h3 h4 h5)

/-! ## 1. `brep_check_disjoint_item_wp` (`2`) -/

private def BvhPairViewBody (p pa pb sa sb : BitVec 64)
    (nodesA nodesB : List BvhNodeModel) (surfsA surfsB : List (Pt3 → CReal)) : Mem 64 → Prop :=
  cell64 p pa ⋆ cell64 (p + 8#64) pb ⋆ cell64 (p + 16#64) sa ⋆ cell64 (p + 24#64) sb ⋆
  cell64 (p + 32#64) (BitVec.ofNat 64 nodesA.length) ⋆
  cell64 (p + 40#64) (BitVec.ofNat 64 nodesB.length) ⋆
  BvhNodeArrayAt pa surfsA nodesA ⋆ BvhNodeArrayAt pb surfsB nodesB ⋆
  SurfProxyArrayAt sa surfsA ⋆ SurfProxyArrayAt sb surfsB

private theorem unpack_disjoint_item_mem
    {viewPtr itPtr scrPtr : BitVec 64}
    {nodesA nodesB : List BvhNodeModel} {surfsA surfsB : List (Pt3 → CReal)}
    {it : DisjointItemModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
      DisjointItemAt itPtr it ⋆ Fb64ArraySlot scrPtr 10 ⋆ R) m) :
    ∃ pa pb sa sb : BitVec 64,
      (nodesA.length < 2 ^ 56 ∧ nodesB.length < 2 ^ 56 ∧
       surfsA.length < 2 ^ 56 ∧ surfsB.length < 2 ^ 56 ∧
       it.nodeA < 2 ^ 32 ∧ it.nodeB < 2 ^ 32) ∧
      (loadVal m i64 viewPtr = some pa ∧ loadVal m i64 (viewPtr + 8#64) = some pb ∧
       loadVal m i64 (viewPtr + 16#64) = some sa ∧ loadVal m i64 (viewPtr + 24#64) = some sb ∧
       loadVal m i64 (viewPtr + 32#64) = some (BitVec.ofNat 64 nodesA.length) ∧
       loadVal m i64 (viewPtr + 40#64) = some (BitVec.ofNat 64 nodesB.length)) ∧
      (loadVal m i32 itPtr = some (BitVec.ofNat 32 it.nodeA) ∧
       loadVal m i32 (itPtr + 4#64) = some (BitVec.ofNat 32 it.nodeB) ∧
       loadVal m i32 (itPtr + 8#64) = some it.reason) ∧
      (BvhPairViewBody viewPtr pa pb sa sb nodesA nodesB surfsA surfsB ⋆
       DisjointItemAt itPtr it ⋆ Fb64ArraySlot scrPtr 10 ⋆ R) m := by
  have hmR : (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
      (DisjointItemAt itPtr it ⋆ (Fb64ArraySlot scrPtr 10 ⋆ R))) m := by fperm hm
  rcases sep_iff.mp hmR with ⟨mView, mRest1, hd1, hu1, hV, hmRest1⟩
  rcases hV with ⟨pa, pb, sa, sb, hA56, hB56, hSA56, hSB56, hView⟩
  have hmKeep : (BvhPairViewBody viewPtr pa pb sa sb nodesA nodesB surfsA surfsB ⋆
      DisjointItemAt itPtr it ⋆ Fb64ArraySlot scrPtr 10 ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨mView, mRest1, hd1, hu1, hView, hmRest1⟩
    change (BvhPairViewBody viewPtr pa pb sa sb nodesA nodesB surfsA surfsB ⋆
      (DisjointItemAt itPtr it ⋆ (Fb64ArraySlot scrPtr 10 ⋆ R))) m at h0
    fperm h0
  rcases sep_iff.mp hmRest1 with ⟨mIt, mRest2, hd2, hu2, ⟨hNa32, hNb32, hIt⟩, hmRest2⟩
  have hmFlatV : (BvhPairViewBody viewPtr pa pb sa sb nodesA nodesB surfsA surfsB ⋆
      (DisjointItemAt itPtr it ⋆ Fb64ArraySlot scrPtr 10 ⋆ R)) m := by fperm hmKeep
  dsimp [BvhPairViewBody] at hmFlatV
  have hmFlatI : ((cell (t := i32) itPtr (BitVec.ofNat 32 it.nodeA) ⋆
      cell (t := i32) (itPtr + 4#64) (BitVec.ofNat 32 it.nodeB) ⋆
      cell (t := i32) (itPtr + 8#64) it.reason ⋆ cell (t := i32) (itPtr + 12#64) it.meta32 ⋆
      cell64 (itPtr + 16#64) it.sepNx ⋆ cell64 (itPtr + 24#64) it.sepNy ⋆
      cell64 (itPtr + 32#64) it.sepNz) ⋆
      (BvhPairViewBody viewPtr pa pb sa sb nodesA nodesB surfsA surfsB ⋆
       Fb64ArraySlot scrPtr 10 ⋆ R)) m := by
    have hV' : BvhPairViewBody viewPtr pa pb sa sb nodesA nodesB surfsA surfsB mView := hView
    have h0 := sep_iff.mpr ⟨mView, mRest1, hd1, hu1, hV',
      sep_iff.mpr ⟨mIt, mRest2, hd2, hu2, hIt, hmRest2⟩⟩
    fperm h0
  exact ⟨pa, pb, sa, sb, ⟨hA56, hB56, hSA56, hSB56, hNa32, hNb32⟩,
    ⟨loadVal_cell64 (by fperm hmFlatV), loadVal_cell64 (by fperm hmFlatV),
     loadVal_cell64 (by fperm hmFlatV), loadVal_cell64 (by fperm hmFlatV),
     loadVal_cell64 (by fperm hmFlatV), loadVal_cell64 (by fperm hmFlatV)⟩,
    ⟨loadVal_cell32 (by fperm hmFlatI), loadVal_cell32 (by fperm hmFlatI),
     loadVal_cell32 (by fperm hmFlatI)⟩, hmKeep⟩

private def BvhNodePairFocus
    (viewPtr itPtr sa sb scrPtr pA pB : BitVec 64)
    (nodesA nodesB : List BvhNodeModel) (surfsA surfsB : List (Pt3 → CReal))
    (it : DisjointItemModel) (R RestCore : Mem 64 → Prop) (m : Mem 64)
    (hna : it.nodeA < nodesA.length) (hnb : it.nodeB < nodesB.length) : Prop :=
  let nodA := nodesA[it.nodeA]'hna
  let nodB := nodesB[it.nodeB]'hnb
  (nodA.leftOrFirst < 2 ^ 32 ∧ nodA.rightOrCnt < 2 ^ 32 ∧
   (∀ pt : Pt3, nodA.pointSet pt → InBox3 pt nodA.bbox.toBox3Rat) ∧
   ((nodA.flags &&& 1#32) ≠ 0#32 → nodA.rightOrCnt = 1 → nodA.leftOrFirst < surfsA.length →
     ∀ pt : Pt3, nodA.pointSet pt →
       (surfsA.getD nodA.leftOrFirst (fun _ => (0 : CReal))) pt = (0 : CReal))) ∧
  (nodB.leftOrFirst < 2 ^ 32 ∧ nodB.rightOrCnt < 2 ^ 32 ∧
   (∀ pt : Pt3, nodB.pointSet pt → InBox3 pt nodB.bbox.toBox3Rat) ∧
   ((nodB.flags &&& 1#32) ≠ 0#32 → nodB.rightOrCnt = 1 → nodB.leftOrFirst < surfsB.length →
     ∀ pt : Pt3, nodB.pointSet pt →
       (surfsB.getD nodB.leftOrFirst (fun _ => (0 : CReal))) pt = (0 : CReal))) ∧
  (loadVal m i64 pA = some nodA.bbox.xmin_k ∧
   loadVal m i64 (pA + 8#64) = some nodA.bbox.xmax_k ∧
   loadVal m i64 (pA + 16#64) = some nodA.bbox.ymin_k ∧
   loadVal m i64 (pA + 24#64) = some nodA.bbox.ymax_k ∧
   loadVal m i64 (pA + 32#64) = some nodA.bbox.zmin_k ∧
   loadVal m i64 (pA + 40#64) = some nodA.bbox.zmax_k) ∧
  (loadVal m i64 pB = some nodB.bbox.xmin_k ∧
   loadVal m i64 (pB + 8#64) = some nodB.bbox.xmax_k ∧
   loadVal m i64 (pB + 16#64) = some nodB.bbox.ymin_k ∧
   loadVal m i64 (pB + 24#64) = some nodB.bbox.ymax_k ∧
   loadVal m i64 (pB + 32#64) = some nodB.bbox.zmin_k ∧
   loadVal m i64 (pB + 40#64) = some nodB.bbox.zmax_k) ∧
  (loadVal m i32 (pA + 48#64) = some (BitVec.ofNat 32 nodA.leftOrFirst) ∧
   loadVal m i32 (pA + 52#64) = some (BitVec.ofNat 32 nodA.rightOrCnt) ∧
   loadVal m i32 (pA + 56#64) = some nodA.flags ∧
   loadVal m i32 (pB + 48#64) = some (BitVec.ofNat 32 nodB.leftOrFirst) ∧
   loadVal m i32 (pB + 52#64) = some (BitVec.ofNat 32 nodB.rightOrCnt) ∧
   loadVal m i32 (pB + 56#64) = some nodB.flags) ∧
  (IvBox3RawAt pA nodA.bbox ⋆ IvBox3RawAt pB nodB.bbox ⋆
   SurfProxyArrayAt sa surfsA ⋆ SurfProxyArrayAt sb surfsB ⋆
   Fb64ArraySlot scrPtr 10 ⋆ RestCore) m ∧
  (∀ m',
    (IvBox3RawAt pA nodA.bbox ⋆ IvBox3RawAt pB nodB.bbox ⋆
     SurfProxyArrayAt sa surfsA ⋆ SurfProxyArrayAt sb surfsB ⋆
     Fb64ArraySlot scrPtr 10 ⋆ RestCore) m' →
    (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
     DisjointItemAt itPtr it ⋆ Fb64ArraySlot scrPtr 10 ⋆ R) m')

private theorem bvhNode_focus_pair
    {viewPtr itPtr pa pb sa sb scrPtr : BitVec 64}
    {nodesA nodesB : List BvhNodeModel} {surfsA surfsB : List (Pt3 → CReal)}
    {it : DisjointItemModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hA56 : nodesA.length < 2 ^ 56) (hB56 : nodesB.length < 2 ^ 56)
    (hSA56 : surfsA.length < 2 ^ 56) (hSB56 : surfsB.length < 2 ^ 56)
    (hNa32 : it.nodeA < 2 ^ 32) (hNb32 : it.nodeB < 2 ^ 32)
    (hna : it.nodeA < nodesA.length) (hnb : it.nodeB < nodesB.length)
    (hmUnp : (BvhPairViewBody viewPtr pa pb sa sb nodesA nodesB surfsA surfsB ⋆
      DisjointItemAt itPtr it ⋆ Fb64ArraySlot scrPtr 10 ⋆ R) m) :
    ∃ RestCore, BvhNodePairFocus viewPtr itPtr sa sb scrPtr
      (pa + BitVec.setWidth 64 (BitVec.ofNat 32 it.nodeA) * 64)
      (pb + BitVec.setWidth 64 (BitVec.ofNat 32 it.nodeB) * 64)
      nodesA nodesB surfsA surfsB it R RestCore m hna hnb := by
  have hsplitA := bvhNodeArrayAt_split (p := pa) (surfs := surfsA) nodesA it.nodeA hna
  have hsplitB := bvhNodeArrayAt_split (p := pb) (surfs := surfsB) nodesB it.nodeB hnb
  let nodA := nodesA[it.nodeA]'hna
  let nodB := nodesB[it.nodeB]'hnb
  let pA := pa + BitVec.ofNat 64 (64 * it.nodeA)
  let pB := pb + BitVec.ofNat 64 (64 * it.nodeB)
  let RestView : Mem 64 → Prop :=
    BvhNodeArrayAt pa surfsA (nodesA.take it.nodeA) ⋆
    BvhNodeArrayAt (pa + BitVec.ofNat 64 (64 * (it.nodeA + 1))) surfsA
      (nodesA.drop (it.nodeA + 1)) ⋆
    BvhNodeArrayAt pb surfsB (nodesB.take it.nodeB) ⋆
    BvhNodeArrayAt (pb + BitVec.ofNat 64 (64 * (it.nodeB + 1))) surfsB
      (nodesB.drop (it.nodeB + 1)) ⋆
    cell64 viewPtr pa ⋆ cell64 (viewPtr + 8#64) pb ⋆
    cell64 (viewPtr + 16#64) sa ⋆ cell64 (viewPtr + 24#64) sb ⋆
    cell64 (viewPtr + 32#64) (BitVec.ofNat 64 nodesA.length) ⋆
    cell64 (viewPtr + 40#64) (BitVec.ofNat 64 nodesB.length) ⋆
    DisjointItemAt itPtr it ⋆ R
  let Rest0 : Mem 64 → Prop :=
    SurfProxyArrayAt sa surfsA ⋆ SurfProxyArrayAt sb surfsB ⋆
    Fb64ArraySlot scrPtr 10 ⋆ RestView
  have hmAB : (BvhNodeAt pA nodA surfsA ⋆ (BvhNodeAt pB nodB surfsB ⋆ Rest0)) m := by
    dsimp [BvhPairViewBody] at hmUnp; rw [hsplitA, hsplitB] at hmUnp
    dsimp [Rest0, RestView]; fperm hmUnp
  rcases sep_iff.mp hmAB with ⟨mA, mBR, hdA, huA, hNodA, hmBR⟩
  rcases sep_iff.mp hmBR with ⟨mB, mRest, hdB, huB, hNodB, hmRest⟩
  rcases hNodA with ⟨padA, hLA32, hRA32, hBoxA, hSurfA, hCellsA⟩
  rcases hNodB with ⟨padB, hLB32, hRB32, hBoxB, hSurfB, hCellsB⟩
  let TailA : Mem 64 → Prop :=
    cell (t := i32) (pA + 48#64) (BitVec.ofNat 32 nodA.leftOrFirst) ⋆
    cell (t := i32) (pA + 52#64) (BitVec.ofNat 32 nodA.rightOrCnt) ⋆
    cell (t := i32) (pA + 56#64) nodA.flags ⋆ cell (t := i32) (pA + 60#64) padA
  let TailB : Mem 64 → Prop :=
    cell (t := i32) (pB + 48#64) (BitVec.ofNat 32 nodB.leftOrFirst) ⋆
    cell (t := i32) (pB + 52#64) (BitVec.ofNat 32 nodB.rightOrCnt) ⋆
    cell (t := i32) (pB + 56#64) nodB.flags ⋆ cell (t := i32) (pB + 60#64) padB
  have hmCells : ((IvBox3RawAt pA nodA.bbox ⋆ TailA) ⋆
      ((IvBox3RawAt pB nodB.bbox ⋆ TailB) ⋆ Rest0)) m :=
    sep_iff.mpr ⟨mA, mBR, hdA, huA, by dsimp [TailA]; fperm hCellsA,
      sep_iff.mpr ⟨mB, mRest, hdB, huB, by dsimp [TailB]; fperm hCellsB, hmRest⟩⟩
  have hFlatA : (TailA ⋆ (IvBox3RawAt pA nodA.bbox ⋆ IvBox3RawAt pB nodB.bbox ⋆
      TailB ⋆ Rest0)) m := by fperm hmCells
  have hFlatB : (TailB ⋆ (IvBox3RawAt pA nodA.bbox ⋆ IvBox3RawAt pB nodB.bbox ⋆
      TailA ⋆ Rest0)) m := by fperm hmCells
  dsimp [TailA] at hFlatA; dsimp [TailB] at hFlatB
  refine ⟨TailA ⋆ TailB ⋆ RestView, ?_⟩
  rw [bv64_ptr_mul_zext32 pa 64 64 it.nodeA hNa32 rfl,
    bv64_ptr_mul_zext32 pb 64 64 it.nodeB hNb32 rfl]
  refine ⟨⟨hLA32, hRA32, hBoxA, hSurfA⟩, ⟨hLB32, hRB32, hBoxB, hSurfB⟩,
    ivBox3RawAt_loads (p := pA) (b := nodA.bbox) (m := m)
      (R := TailA ⋆ IvBox3RawAt pB nodB.bbox ⋆ TailB ⋆ Rest0) (by fperm hmCells),
    ivBox3RawAt_loads (p := pB) (b := nodB.bbox) (m := m)
      (R := IvBox3RawAt pA nodA.bbox ⋆ TailA ⋆ TailB ⋆ Rest0) (by fperm hmCells),
    ⟨loadVal_cell32 (by fperm hFlatA), loadVal_cell32 (by fperm hFlatA),
     loadVal_cell32 (by fperm hFlatA), loadVal_cell32 (by fperm hFlatB),
     loadVal_cell32 (by fperm hFlatB), loadVal_cell32 (by fperm hFlatB)⟩, ?_, ?_⟩
  · dsimp [Rest0] at hmCells; fperm hmCells
  · intro m' hm'
    have h1 : ((IvBox3RawAt pA nodA.bbox ⋆ TailA) ⋆
        ((IvBox3RawAt pB nodB.bbox ⋆ TailB) ⋆ Rest0)) m' := by dsimp [Rest0]; fperm hm'
    rcases sep_iff.mp h1 with ⟨m1a, m1br, hd1a, hu1a, hcA', h1br⟩
    rcases sep_iff.mp h1br with ⟨m1b, m1r, hd1b, hu1b, hcB', hR'⟩
    have hJoin : (BvhNodeAt pA nodA surfsA ⋆ (BvhNodeAt pB nodB surfsB ⋆ Rest0)) m' :=
      sep_iff.mpr ⟨m1a, m1br, hd1a, hu1a,
        ⟨padA, hLA32, hRA32, hBoxA, hSurfA, by dsimp [TailA] at hcA'; fperm hcA'⟩,
        sep_iff.mpr ⟨m1b, m1r, hd1b, hu1b,
          ⟨padB, hLB32, hRB32, hBoxB, hSurfB, by dsimp [TailB] at hcB'; fperm hcB'⟩, hR'⟩⟩
    have hView : (BvhPairViewBody viewPtr pa pb sa sb nodesA nodesB surfsA surfsB ⋆
        (DisjointItemAt itPtr it ⋆ Fb64ArraySlot scrPtr 10 ⋆ R)) m' := by
      dsimp [BvhPairViewBody]; rw [hsplitA, hsplitB]
      dsimp [Rest0, RestView] at hJoin; fperm hJoin
    rcases sep_iff.mp hView with ⟨mv, mr, hdv, huv, hvv, hmr⟩
    have hFin : (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
        (DisjointItemAt itPtr it ⋆ Fb64ArraySlot scrPtr 10 ⋆ R)) m' :=
      sep_iff.mpr ⟨mv, mr, hdv, huv, ⟨pa, pb, sa, sb, hA56, hB56, hSA56, hSB56, hvv⟩, hmr⟩
    fperm hFin

public theorem brep_check_disjoint_item_wp (Γ : Env)
    (hBox : Γ.Has "brep_ivbox3_overlaps" brepIvBox3OverlapsSpec)
    (hImp : Γ.Has "brep_fb64_implicit_disjoint" brepFb64ImplicitDisjointSpec) :
    ∀ xs m Q X, brepCheckDisjointItemSpec xs m Q X →
      Func.wp Γ brep_check_disjoint_item.body xs m Q X := by
  dsimp [brep_check_disjoint_item]
  rintro ⟨viewPtr, itPtr, nSurfsA, nSurfsB, scrPtr, ⟨⟩⟩ m Q X
    ⟨nodesA, nodesB, surfsA, surfsB, it, R, hSA, hSB, hm, hQ⟩
  unfold Func.wp brep_check_disjoint_item_body
  have hQ6 : Q (6#64, ()) m :=
    hQ 6#64 m (Or.inr rfl) (fun h => absurd h (by decide)) hm
  rcases unpack_disjoint_item_mem hm with
    ⟨pa, pb, sa, sb, ⟨hA56, hB56, hSA56, hSB56, hNa32, hNb32⟩,
     ⟨lViewPa, lViewPb, lViewSa, lViewSb, lViewNa, lViewNb⟩, ⟨lItNa, lItNb, lItRsn⟩, hmUnp⟩
  fsteps_straight; apply wp_load32 lItNa
  fsteps_straight; apply wp_load32 lItNb
  fsteps_straight; apply wp_load64 lViewNa; fguard_ok hQ6 => hNaLtBv
  fsteps_straight; apply wp_load64 lViewNb; fguard_ok hQ6 => hNbLtBv
  fsteps_straight; apply wp_load64 lViewPa
  fsteps_straight; apply wp_load64 lViewPb
  have hna : it.nodeA < nodesA.length := zext32_lt_ofNat hNa32 hA56 hNaLtBv
  have hnb : it.nodeB < nodesB.length := zext32_lt_ofNat hNb32 hB56 hNbLtBv
  rcases bvhNode_focus_pair hA56 hB56 hSA56 hSB56 hNa32 hNb32 hna hnb hmUnp with
    ⟨RestCore, ⟨hLA32, hRA32, hBoxA, hSurfA⟩, ⟨hLB32, hRB32, hBoxB, hSurfB⟩,
     ⟨lAx0, lAx1, lAy0, lAy1, lAz0, lAz1⟩, ⟨lBx0, lBx1, lBy0, lBy1, lBz0, lBz1⟩,
     ⟨lALeft, lARight, lAFlags, lBLeft, lBRight, lBFlags⟩, hmFlat, hPackBack⟩
  let nodA := nodesA[it.nodeA]'hna
  let nodB := nodesB[it.nodeB]'hnb
  fsteps_straight; apply wp_load64 lAx0; fsteps_straight; apply wp_load64 lAx1
  refine wp_axis_guard hQ6 fun ⟨hAx0, hAx1, hAxLe⟩ => ?_
  fsteps_straight; apply wp_load64 lAy0; fsteps_straight; apply wp_load64 lAy1
  refine wp_axis_guard hQ6 fun ⟨hAy0, hAy1, hAyLe⟩ => ?_
  fsteps_straight; apply wp_load64 lAz0; fsteps_straight; apply wp_load64 lAz1
  refine wp_axis_guard hQ6 fun ⟨hAz0, hAz1, hAzLe⟩ => ?_
  fsteps_straight; apply wp_load64 lBx0; fsteps_straight; apply wp_load64 lBx1
  refine wp_axis_guard hQ6 fun ⟨hBx0, hBx1, hBxLe⟩ => ?_
  fsteps_straight; apply wp_load64 lBy0; fsteps_straight; apply wp_load64 lBy1
  refine wp_axis_guard hQ6 fun ⟨hBy0, hBy1, hByLe⟩ => ?_
  fsteps_straight; apply wp_load64 lBz0; fsteps_straight; apply wp_load64 lBz1
  refine wp_axis_guard hQ6 fun ⟨hBz0, hBz1, hBzLe⟩ => ?_
  have hWfA : nodA.bbox.Wf := ⟨hAx0, hAx1, hAy0, hAy1, hAz0, hAz1, hAxLe, hAyLe, hAzLe⟩
  have hWfB : nodB.bbox.Wf := ⟨hBx0, hBx1, hBy0, hBy1, hBz0, hBz1, hBxLe, hByLe, hBzLe⟩
  fsteps_straight; apply wp_load32 lItRsn
  fguard_split _ =>
    -- reason == BREP_PRUNE_AABB (1)
    apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val]
    refine ⟨nodA.bbox, nodB.bbox,
      SurfProxyArrayAt sa surfsA ⋆ SurfProxyArrayAt sb surfsB ⋆
        Fb64ArraySlot scrPtr 10 ⋆ RestCore,
      aabb_pack hWfA hWfB (by fperm hmFlat), ?_⟩
    intro rc _ hDisjBox
    fguard_split hrc0 =>
      exact hQ 1#64 m (Or.inl rfl)
        (fun _ => ⟨hna, hnb, hWfA, hWfB, fun pt hA hB =>
          hDisjBox hrc0 pt (hBoxA pt hA) (hBoxB pt hB)⟩) hm
    fsteps_straight; exact hQ6
  fguard_split _ =>
    -- reason == BREP_PRUNE_IMPLICIT_A (3)
    apply wp_load32 lAFlags; fguard_ok hQ6 => hLeafA
    fsteps_straight; apply wp_load32 lARight; fguard_ok hQ6 => hCntA1Bv
    fsteps_straight; apply wp_load32 lALeft; fguard_ok hQ6 => hSaLtBv
    have hCntA1 : nodA.rightOrCnt = 1 := bv32_ofNat_eq_nat hRA32 (by decide) hCntA1Bv
    have hsaLt : nodA.leftOrFirst < surfsA.length := hSA ▸ zext32_lt_of_lt hLA32 hSaLtBv
    obtain ⟨RestImp, hmImp, hUnImp⟩ := implicit_pack_zext32 hWfB hLA32 hsaLt
      (Frame := IvBox3RawAt (pa + BitVec.setWidth 64 (BitVec.ofNat 32 it.nodeA) * 64) nodA.bbox ⋆
        SurfProxyArrayAt sb surfsB ⋆ RestCore)
      (by fperm hmFlat)
    fsteps_straight; apply wp_load64 lViewSa; fsteps_straight
    apply wp_call_of_spec; apply hImp; dsimp only [vals, Arg.val]
    refine ⟨surfsA[nodA.leftOrFirst]'hsaLt, nodB.bbox, RestImp, hmImp, ?_⟩
    intro rc m2 hrc hNonZero hm2
    have hm2Back := hPackBack m2 (by have := hUnImp m2 hm2; fperm this)
    rcases hrc with rfl | rfl
    · fguard; fsteps_straight
      exact hQ 6#64 m2 (Or.inr rfl) (fun h => absurd h (by decide)) hm2Back
    · fguard; fsteps_straight
      refine hQ 1#64 m2 (Or.inl rfl) (fun _ => ⟨hna, hnb, hWfA, hWfB, fun pt hA hB => ?_⟩) hm2Back
      have hEq0 := hSurfA hLeafA hCntA1 hsaLt pt hA
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsaLt] at hEq0
      exact hNonZero rfl pt (hBoxB pt hB) hEq0
  fguard_split _ =>
    -- reason == BREP_PRUNE_IMPLICIT_B (4)
    apply wp_load32 lBFlags; fguard_ok hQ6 => hLeafB
    fsteps_straight; apply wp_load32 lBRight; fguard_ok hQ6 => hCntB1Bv
    fsteps_straight; apply wp_load32 lBLeft; fguard_ok hQ6 => hSbLtBv
    have hCntB1 : nodB.rightOrCnt = 1 := bv32_ofNat_eq_nat hRB32 (by decide) hCntB1Bv
    have hsbLt : nodB.leftOrFirst < surfsB.length := hSB ▸ zext32_lt_of_lt hLB32 hSbLtBv
    obtain ⟨RestImp, hmImp, hUnImp⟩ := implicit_pack_zext32 hWfA hLB32 hsbLt
      (Frame := IvBox3RawAt (pb + BitVec.setWidth 64 (BitVec.ofNat 32 it.nodeB) * 64) nodB.bbox ⋆
        SurfProxyArrayAt sa surfsA ⋆ RestCore)
      (by fperm hmFlat)
    fsteps_straight; apply wp_load64 lViewSb; fsteps_straight
    apply wp_call_of_spec; apply hImp; dsimp only [vals, Arg.val]
    refine ⟨surfsB[nodB.leftOrFirst]'hsbLt, nodA.bbox, RestImp, hmImp, ?_⟩
    intro rc m2 hrc hNonZero hm2
    have hm2Back := hPackBack m2 (by have := hUnImp m2 hm2; fperm this)
    rcases hrc with rfl | rfl
    · fguard; fsteps_straight
      exact hQ 6#64 m2 (Or.inr rfl) (fun h => absurd h (by decide)) hm2Back
    · fguard; fsteps_straight
      refine hQ 1#64 m2 (Or.inl rfl) (fun _ => ⟨hna, hnb, hWfA, hWfB, fun pt hA hB => ?_⟩) hm2Back
      have hEq0 := hSurfB hLeafB hCntB1 hsbLt pt hB
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsbLt] at hEq0
      exact hNonZero rfl pt (hBoxA pt hA) hEq0
  fsteps_straight; exact hQ6

#assert_std3 brep_check_disjoint_item_wp

/-! ## 2. `brep_check_disjoint_items_all_wp` (`3`) -/

public theorem brep_check_disjoint_items_all_wp (Γ : Env)
    (hItem : Γ.Has "brep_check_disjoint_item" brepCheckDisjointItemSpec) :
    ∀ xs m Q X, brepCheckDisjointItemsAllSpec xs m Q X →
      Func.wp Γ brep_check_disjoint_items_all.body xs m Q X := by
  dsimp [brep_check_disjoint_items_all]
  rintro ⟨viewPtr, witPtr, nSurfsA, nSurfsB, scrPtr, ⟨⟩⟩ m Q X
    ⟨nodesA, nodesB, surfsA, surfsB, items, mode, itemsPtr, nRays, raysPtr, mapPtr, g0, g1, R,
     hSA, hSB, hItLt, hm, hQ⟩
  unfold Func.wp brep_check_disjoint_items_all_body
  have hQ6 : Q (6#64, ()) m :=
    hQ 6#64 m (Or.inr rfl) (fun h => absurd h (by decide)) hm
  have lCnt : loadVal m i64 (witPtr + 8#64) = some (BitVec.ofNat 64 items.length) :=
    loadVal_cell64 (by fperm hm)
  have lItems : loadVal m i64 (witPtr + 16#64) = some itemsPtr :=
    loadVal_cell64 (by fperm hm)
  fsteps_straight; apply wp_load64 lCnt; fguard_ok hQ6 => hCntNe0
  fsteps_straight; apply wp_load64 lItems; fguard_ok hQ6 => hPtrNe0
  have hNonEmpty : items ≠ [] := fun h0 => by subst h0; exact hCntNe0 rfl
  let Rwit : Mem 64 → Prop :=
    cell64 witPtr mode ⋆ cell64 (witPtr + 8#64) (BitVec.ofNat 64 items.length) ⋆
    cell64 (witPtr + 16#64) itemsPtr ⋆ cell64 (witPtr + 24#64) nRays ⋆
    cell64 (witPtr + 32#64) raysPtr ⋆ cell64 (witPtr + 40#64) mapPtr ⋆
    cell64 (witPtr + 48#64) g0 ⋆ cell64 (witPtr + 56#64) g1 ⋆ R
  have hmLoop0 : (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
      DisjointItemArrayAt itemsPtr items ⋆ Fb64ArraySlot scrPtr 10 ⋆ Rwit) m := by
    dsimp [Rwit]; fperm hm
  have hIt64 : (BitVec.ofNat 64 items.length).toNat = items.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hItLt (by decide))]
  fsteps_straight
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ items.length ∧
      (∀ (j : Nat) (hj : j < i.toNat) (hjL : j < items.length),
        let it := items[j]'hjL
        ∃ (ha : it.nodeA < nodesA.length) (hb : it.nodeB < nodesB.length),
          (nodesA[it.nodeA]'ha).bbox.Wf ∧ (nodesB[it.nodeB]'hb).bbox.Wf ∧
          SetDisjoint3 (nodesA[it.nodeA]'ha).pointSet (nodesB[it.nodeB]'hb).pointSet) ∧
      (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
       DisjointItemArrayAt itemsPtr items ⋆ Fb64ArraySlot scrPtr 10 ⋆ Rwit) ml)
    (μ := fun (i, ()) => items.length - i.toNat)
  · fjump
    exact ⟨Nat.zero_le _, fun _ hj _ => absurd hj (Nat.not_lt_zero _), hmLoop0⟩
  · rename_i J ih hiLe hOkCur hmL
    fguard => hiLtBv hiGeBv
    · have hiLt : i.toNat < items.length := hIt64 ▸ hiLtBv
      have hsplit := disjointItemArrayAt_split (p := itemsPtr) items i.toNat hiLt
      have hptr := bv64_ptr_mul itemsPtr i 40 40 rfl
      have hmSplit : (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
          DisjointItemAt (itemsPtr + i * (40 : BitVec 64)) (items[i.toNat]'hiLt) ⋆
          Fb64ArraySlot scrPtr 10 ⋆
          (DisjointItemArrayAt itemsPtr (items.take i.toNat) ⋆
           DisjointItemArrayAt (itemsPtr + BitVec.ofNat 64 (40 * (i.toNat + 1)))
             (items.drop (i.toNat + 1)) ⋆ Rwit)) J := by
        rw [hptr]; rw [hsplit] at hmL; fperm hmL
      fsteps_straight; apply wp_call_of_spec; apply hItem; dsimp only [vals, Arg.val]
      refine ⟨nodesA, nodesB, surfsA, surfsB, items[i.toNat]'hiLt, _, hSA, hSB, hmSplit, ?_⟩
      intro rc m2 hrc hDisjI hm2
      have hm2Loop : (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
          DisjointItemArrayAt itemsPtr items ⋆ Fb64ArraySlot scrPtr 10 ⋆ Rwit) m2 := by
        rw [hsplit]; rw [hptr] at hm2; fperm hm2
      rcases hrc with rfl | rfl
      · have hDisjI' := hDisjI rfl
        have hi1 := bv64_add_one_toNat i hiLt (Nat.lt_trans hItLt (by decide))
        fguard; fsteps_straight
        refine ih _ _ (sub_succ_lt hi1 hiLt)
          ⟨hi1 ▸ Nat.succ_le_of_lt hiLt, fun j hj hjL => ?_, hm2Loop⟩
        dsimp only at hj; rw [hi1] at hj
        by_cases hjEq : j = i.toNat
        · subst hjEq; exact hDisjI'
        · exact hOkCur j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjEq) hjL
      · fguard; fsteps_straight
        exact hQ 6#64 m2 (Or.inr rfl) (fun h => absurd h (by decide))
          (by dsimp [Rwit] at hm2Loop; fperm hm2Loop)
    · fsteps_straight
      have hiEq : i.toNat = items.length := Nat.le_antisymm hiLe (hIt64 ▸ hiGeBv)
      refine hQ 1#64 J (Or.inl rfl) (fun _ => ⟨hNonEmpty, hPtrNe0, fun it hit => ?_⟩)
        (by dsimp [Rwit] at hmL; fperm hmL)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hit
      exact hOkCur j (hiEq.symm ▸ hj) hj

#assert_std3 brep_check_disjoint_items_all_wp

/-! ## 3. `brep_check_sheet_topo_wp` (`1`) -/

private theorem halfEdgeArrayAt_split {p : BitVec 64} :
    ∀ (hs : List HalfEdgeRef) (i : Nat) (hi : i < hs.length),
      HalfEdgeArrayAt p hs =
        (HalfEdgeAt (p + BitVec.ofNat 64 (48 * i)) (hs[i]'hi) ⋆
         (HalfEdgeArrayAt p (hs.take i) ⋆
          HalfEdgeArrayAt (p + BitVec.ofNat 64 (48 * (i + 1))) (hs.drop (i + 1))))
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | h :: rest, 0, _ => by
      funext m; simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
        List.take_zero, List.drop_succ_cons, List.drop_zero, HalfEdgeArrayAt]
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩
  | h :: rest, i + 1, hi => by
      have ih := halfEdgeArrayAt_split (p := p + 48#64) rest i (Nat.lt_of_succ_lt_succ hi)
      funext m; simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons,
        HalfEdgeArrayAt]
      rw [ih, bv64_add_stride p 48 i, bv64_add_stride p 48 (i + 1)]
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩

private theorem loadVal_array32 {p : BitVec 64} {vs : List (BitVec 32)} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (array (t := i32) p vs ⋆ R) m) (i : Nat) (hi : i < vs.length) :
    loadVal m i32 (p + BitVec.ofNat 64 (4 * i)) = some (vs[i]'hi) :=
  loadVal_array (t := i32) (by decide) hi h

private def HalfEdgeLoads (m : Mem 64) (q : BitVec 64) (h : HalfEdgeRef) : Prop :=
  ((h.srcVert < 2 ^ 32 ∧ h.dstVert < 2 ^ 32 ∧ h.geomVertS < 2 ^ 32 ∧
    h.geomVertD < 2 ^ 32 ∧ h.topoEdge < 2 ^ 32) ∧
   (h.geomCurve < 2 ^ 32 ∧ h.faceIdx < 2 ^ 32 ∧ h.twin < 2 ^ 32 ∧
    h.next < 2 ^ 32 ∧ h.prev < 2 ^ 32)) ∧
  ((loadVal m i32 q = some (BitVec.ofNat 32 h.srcVert) ∧
    loadVal m i32 (q + 4#64) = some (BitVec.ofNat 32 h.dstVert) ∧
    loadVal m i32 (q + 8#64) = some (BitVec.ofNat 32 h.geomVertS) ∧
    loadVal m i32 (q + 12#64) = some (BitVec.ofNat 32 h.geomVertD) ∧
    loadVal m i32 (q + 16#64) = some (BitVec.ofNat 32 h.topoEdge) ∧
    loadVal m i32 (q + 20#64) = some (BitVec.ofNat 32 h.geomCurve)) ∧
   (loadVal m i32 (q + 24#64) = some (BitVec.ofNat 32 h.faceIdx) ∧
    loadVal m i32 (q + 28#64) = some (BitVec.ofNat 32 h.twin) ∧
    loadVal m i32 (q + 32#64) = some (BitVec.ofNat 32 h.next) ∧
    loadVal m i32 (q + 36#64) = some (BitVec.ofNat 32 h.prev) ∧
    loadVal m i32 (q + 40#64) = some (if h.isPoleEdge then 1#32 else 0#32)))

section
variable {m : Mem 64} {q : BitVec 64} {h : HalfEdgeRef}
private theorem HalfEdgeLoads.src32 (x : HalfEdgeLoads m q h) : h.srcVert < 2 ^ 32 := x.1.1.1
private theorem HalfEdgeLoads.dst32 (x : HalfEdgeLoads m q h) : h.dstVert < 2 ^ 32 := x.1.1.2.1
private theorem HalfEdgeLoads.gvs32 (x : HalfEdgeLoads m q h) : h.geomVertS < 2 ^ 32 := x.1.1.2.2.1
private theorem HalfEdgeLoads.gvd32 (x : HalfEdgeLoads m q h) : h.geomVertD < 2 ^ 32 :=
  x.1.1.2.2.2.1
private theorem HalfEdgeLoads.te32 (x : HalfEdgeLoads m q h) : h.topoEdge < 2 ^ 32 := x.1.1.2.2.2.2
private theorem HalfEdgeLoads.gc32 (x : HalfEdgeLoads m q h) : h.geomCurve < 2 ^ 32 := x.1.2.1
private theorem HalfEdgeLoads.fi32 (x : HalfEdgeLoads m q h) : h.faceIdx < 2 ^ 32 := x.1.2.2.1
private theorem HalfEdgeLoads.tw32 (x : HalfEdgeLoads m q h) : h.twin < 2 ^ 32 := x.1.2.2.2.1
private theorem HalfEdgeLoads.nx32 (x : HalfEdgeLoads m q h) : h.next < 2 ^ 32 := x.1.2.2.2.2.1
private theorem HalfEdgeLoads.pr32 (x : HalfEdgeLoads m q h) : h.prev < 2 ^ 32 := x.1.2.2.2.2.2
private theorem HalfEdgeLoads.ldSrc (x : HalfEdgeLoads m q h) :
    loadVal m i32 q = some (BitVec.ofNat 32 h.srcVert) := x.2.1.1
private theorem HalfEdgeLoads.ldDst (x : HalfEdgeLoads m q h) :
    loadVal m i32 (q + 4#64) = some (BitVec.ofNat 32 h.dstVert) := x.2.1.2.1
private theorem HalfEdgeLoads.ldGvs (x : HalfEdgeLoads m q h) :
    loadVal m i32 (q + 8#64) = some (BitVec.ofNat 32 h.geomVertS) := x.2.1.2.2.1
private theorem HalfEdgeLoads.ldGvd (x : HalfEdgeLoads m q h) :
    loadVal m i32 (q + 12#64) = some (BitVec.ofNat 32 h.geomVertD) := x.2.1.2.2.2.1
private theorem HalfEdgeLoads.ldTe (x : HalfEdgeLoads m q h) :
    loadVal m i32 (q + 16#64) = some (BitVec.ofNat 32 h.topoEdge) := x.2.1.2.2.2.2.1
private theorem HalfEdgeLoads.ldGc (x : HalfEdgeLoads m q h) :
    loadVal m i32 (q + 20#64) = some (BitVec.ofNat 32 h.geomCurve) := x.2.1.2.2.2.2.2
private theorem HalfEdgeLoads.ldFi (x : HalfEdgeLoads m q h) :
    loadVal m i32 (q + 24#64) = some (BitVec.ofNat 32 h.faceIdx) := x.2.2.1
private theorem HalfEdgeLoads.ldTw (x : HalfEdgeLoads m q h) :
    loadVal m i32 (q + 28#64) = some (BitVec.ofNat 32 h.twin) := x.2.2.2.1
private theorem HalfEdgeLoads.ldNx (x : HalfEdgeLoads m q h) :
    loadVal m i32 (q + 32#64) = some (BitVec.ofNat 32 h.next) := x.2.2.2.2.1
private theorem HalfEdgeLoads.ldPr (x : HalfEdgeLoads m q h) :
    loadVal m i32 (q + 36#64) = some (BitVec.ofNat 32 h.prev) := x.2.2.2.2.2.1
private theorem HalfEdgeLoads.ldPole (x : HalfEdgeLoads m q h) :
    loadVal m i32 (q + 40#64) = some (if h.isPoleEdge then 1#32 else 0#32) := x.2.2.2.2.2.2
end

private theorem halfEdgeArrayAt_loads {p : BitVec 64} {hs : List HalfEdgeRef}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (HalfEdgeArrayAt p hs ⋆ R) m) (k : BitVec 64) (hk : k.toNat < hs.length) :
    HalfEdgeLoads m (p + k * (48 : BitVec 64)) (hs[k.toNat]'hk) := by
  rw [bv64_ptr_mul p k 48 48 rfl]
  let q := p + BitVec.ofNat 64 (48 * k.toNat)
  have hsp := halfEdgeArrayAt_split (p := p) hs k.toNat hk
  have hm1 : (HalfEdgeAt q (hs[k.toNat]'hk) ⋆
      (HalfEdgeArrayAt p (hs.take k.toNat) ⋆
       HalfEdgeArrayAt (p + BitVec.ofNat 64 (48 * (k.toNat + 1)))
         (hs.drop (k.toNat + 1)) ⋆ R)) m := by rw [hsp] at hm; fperm hm
  rcases sep_iff.mp hm1 with ⟨mH, mR, hd, hu, hHe, hmR⟩
  rcases hHe with ⟨pad, hSrc, hDst, hGvs, hGvd, hTe, hGc, hFi, hTw, hNx, hPr, hArr⟩
  have harr : (array (t := i32) q
      [ BitVec.ofNat 32 (hs[k.toNat]'hk).srcVert, BitVec.ofNat 32 (hs[k.toNat]'hk).dstVert
      , BitVec.ofNat 32 (hs[k.toNat]'hk).geomVertS, BitVec.ofNat 32 (hs[k.toNat]'hk).geomVertD
      , BitVec.ofNat 32 (hs[k.toNat]'hk).topoEdge, BitVec.ofNat 32 (hs[k.toNat]'hk).geomCurve
      , BitVec.ofNat 32 (hs[k.toNat]'hk).faceIdx, BitVec.ofNat 32 (hs[k.toNat]'hk).twin
      , BitVec.ofNat 32 (hs[k.toNat]'hk).next, BitVec.ofNat 32 (hs[k.toNat]'hk).prev
      , if (hs[k.toNat]'hk).isPoleEdge then 1#32 else 0#32, pad ] ⋆
      (HalfEdgeArrayAt p (hs.take k.toNat) ⋆
       HalfEdgeArrayAt (p + BitVec.ofNat 64 (48 * (k.toNat + 1)))
         (hs.drop (k.toNat + 1)) ⋆ R)) m := sep_iff.mpr ⟨mH, mR, hd, hu, hArr, hmR⟩
  exact ⟨⟨⟨hSrc, hDst, hGvs, hGvd, hTe⟩, ⟨hGc, hFi, hTw, hNx, hPr⟩⟩,
    ⟨⟨by simpa [BitVec.add_zero] using loadVal_array32 harr 0 (by simp),
      loadVal_array32 harr 1 (by simp), loadVal_array32 harr 2 (by simp),
      loadVal_array32 harr 3 (by simp), loadVal_array32 harr 4 (by simp),
      loadVal_array32 harr 5 (by simp)⟩,
     ⟨loadVal_array32 harr 6 (by simp), loadVal_array32 harr 7 (by simp),
      loadVal_array32 harr 8 (by simp), loadVal_array32 harr 9 (by simp),
      loadVal_array32 harr 10 (by simp)⟩⟩⟩

private theorem int_bmod64_of_bounds {x : Int} (hLo : -0x20000000 ≤ x) (hHi : x ≤ 0x20000000) :
    x.bmod (2 ^ 64) = x :=
  Int.bmod_eq_of_le (Int.le_trans (by decide) hLo) (Int.lt_of_le_of_lt hHi (by decide))

private theorem euler_chi_toInt (nTv nTe nFaces nRings : BitVec 64)
    (h1 : nTv.toNat ≤ 0x0FFFFFFF) (h2 : nTe.toNat ≤ 0x0FFFFFFF)
    (h3 : nFaces.toNat ≤ 0x0FFFFFFF) (h4 : nRings.toNat ≤ 0x0FFFFFFF) :
    ((nTv - nTe) + (nFaces - nRings)).toInt =
      Int.ofNat nTv.toNat - Int.ofNat nTe.toNat +
        Int.ofNat nFaces.toNat - Int.ofNat nRings.toNat := by
  have h1i : nTv.toInt = (nTv.toNat : Int) :=
    BitVec.toInt_eq_toNat_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (by decide))
  have h2i : nTe.toInt = (nTe.toNat : Int) :=
    BitVec.toInt_eq_toNat_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 h2) (by decide))
  have h3i : nFaces.toInt = (nFaces.toNat : Int) :=
    BitVec.toInt_eq_toNat_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 h3) (by decide))
  have h4i : nRings.toInt = (nRings.toNat : Int) :=
    BitVec.toInt_eq_toNat_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 h4) (by decide))
  have hsub1 : (nTv - nTe).toInt = (nTv.toNat : Int) - (nTe.toNat : Int) := by
    rw [BitVec.toInt_sub, h1i, h2i]
    exact int_bmod64_of_bounds (by omega) (by omega)
  have hsub2 : (nFaces - nRings).toInt = (nFaces.toNat : Int) - (nRings.toNat : Int) := by
    rw [BitVec.toInt_sub, h3i, h4i]
    exact int_bmod64_of_bounds (by omega) (by omega)
  rw [BitVec.toInt_add, hsub1, hsub2, int_bmod64_of_bounds (by omega) (by omega)]
  simp only [Int.ofNat_eq_natCast]; omega

private theorem bv64_toInt_le_two {x : BitVec 64} (h : (2#64).slt x = false) : x.toInt ≤ 2 := by
  rw [BitVec.slt, decide_eq_false_iff_not] at h
  have h2 : (2#64 : BitVec 64).toInt = 2 := by decide
  exact Int.not_lt.mp (h2 ▸ h)

private theorem int_mod2_eq_zero_of_bv64_and1 (x : BitVec 64) (h : (x &&& 1#64) = 0#64) :
    x.toInt % 2 = 0 := by
  have hnat : x.toNat % 2 = 0 := by
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod] at h1
    exact h1
  rw [BitVec.toInt_eq_toNat_cond]
  split
  · exact_mod_cast hnat
  · rw [Int.sub_emod, show ((2 ^ 64 : Nat) : Int) % 2 = 0 by decide, Int.sub_zero, Int.emod_emod]
    exact_mod_cast hnat

private theorem filter_take_succ_len_cc {α : Type} (p : α → Bool) (xs : List α)
    (i : Nat) (hi : i < xs.length) :
    ((xs.take (i + 1)).filter p).length =
      ((xs.take i).filter p).length + (if p (xs[i]'hi) then 1 else 0) := by
  rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.length_append]
  cases hp : p (xs[i]'hi) <;> simp [hp]

private def HalfEdgeOk (s : SheetRef) (j : Nat) : Prop :=
  let n := s.halfEdges.length
  let d : HalfEdgeRef := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, false⟩
  let h := s.halfEdges.getD j d
  h.srcVert < s.numTopoVerts ∧ h.dstVert < s.numTopoVerts ∧
  h.topoEdge < s.numTopoEdges ∧ h.faceIdx < s.faces.length ∧
  h.next < n ∧ h.prev < n ∧ h.next ≠ j ∧ h.prev ≠ j ∧
  let hn := s.halfEdges.getD h.next d
  let hp := s.halfEdges.getD h.prev d
  hn.prev = j ∧ hp.next = j ∧
  hn.srcVert = h.dstVert ∧ hn.geomVertS = h.geomVertD ∧ hn.faceIdx = h.faceIdx ∧
  (h.isPoleEdge = true → h.geomVertS = h.geomVertD) ∧
  (h.isPoleEdge = false →
    h.twin < n ∧ h.twin ≠ j ∧
    let tw := s.halfEdges.getD h.twin d
    tw.isPoleEdge = false ∧
    tw.twin = j ∧ tw.srcVert = h.dstVert ∧ tw.dstVert = h.srcVert ∧
    tw.geomVertS = h.geomVertD ∧ tw.geomVertD = h.geomVertS ∧
    tw.topoEdge = h.topoEdge ∧ tw.geomCurve = h.geomCurve ∧
    (∀ k : Nat, k < n → k ≠ j → k ≠ h.twin →
      let hk := s.halfEdges.getD k d
      hk.isPoleEdge = false → hk.topoEdge ≠ h.topoEdge))

private theorem bv32_bool_zext64_eq_zero {b : Bool}
    (h : BitVec.zeroExtend 64 (if b then 1#32 else 0#32) = 0#64) : b = false := by
  cases b
  · rfl
  · exact absurd h (by decide)

private theorem bv32_bool_zext64_ne_zero {b : Bool}
    (h : BitVec.zeroExtend 64 (if b then 1#32 else 0#32) ≠ 0#64) : b = true := by
  cases b
  · exact absurd rfl h
  · rfl

private theorem bv32_bool_eq_zero {b : Bool} (h : (if b then 1#32 else 0#32) = 0#32) :
    b = false := by
  cases b
  · rfl
  · exact absurd h (by decide)

private theorem bv32_bool_ne_zero {b : Bool} (h : (if b then 1#32 else 0#32) ≠ 0#32) :
    b = true := by
  cases b
  · exact absurd rfl h
  · rfl

private theorem halfEdge_getD_eq (s : SheetRef) (idx : Nat) (hIdx : idx < s.halfEdges.length) :
    s.halfEdges.getD idx ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, false⟩ = s.halfEdges[idx]'hIdx := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdx]; rfl

private theorem halfEdgeOk_step_nonpole {s : SheetRef} {i : Nat} (hiLt : i < s.halfEdges.length)
    (hi : HalfEdgeRef) (hEqI : hi = s.halfEdges[i]'hiLt)
    (hSrcLt : hi.srcVert < s.numTopoVerts) (hDstLt : hi.dstVert < s.numTopoVerts)
    (hTeLt : hi.topoEdge < s.numTopoEdges) (hFiLt : hi.faceIdx < s.faces.length)
    (hNxLt : hi.next < s.halfEdges.length) (hPrLt : hi.prev < s.halfEdges.length)
    (hNxNe : hi.next ≠ i) (hPrNe : hi.prev ≠ i)
    (hNxPrev : (s.halfEdges[hi.next]'hNxLt).prev = i)
    (hPrNext : (s.halfEdges[hi.prev]'hPrLt).next = i)
    (hNxSrc : (s.halfEdges[hi.next]'hNxLt).srcVert = hi.dstVert)
    (hNxGvs : (s.halfEdges[hi.next]'hNxLt).geomVertS = hi.geomVertD)
    (hNxFi : (s.halfEdges[hi.next]'hNxLt).faceIdx = hi.faceIdx)
    (hPoleFalse : hi.isPoleEdge = false)
    (hTwLt : hi.twin < s.halfEdges.length) (hTwNe : hi.twin ≠ i)
    (tw : HalfEdgeRef) (hEqTw : tw = s.halfEdges[hi.twin]'hTwLt)
    (hTwPole : tw.isPoleEdge = false) (hTwTw : tw.twin = i)
    (hTwSrc : tw.srcVert = hi.dstVert) (hTwDst : tw.dstVert = hi.srcVert)
    (hTwGvs : tw.geomVertS = hi.geomVertD) (hTwGvd : tw.geomVertD = hi.geomVertS)
    (hTwTe : tw.topoEdge = hi.topoEdge) (hTwGc : tw.geomCurve = hi.geomCurve)
    (hUniq : ∀ k : Nat, k < s.halfEdges.length → k ≠ i → k ≠ hi.twin →
      let hk := s.halfEdges.getD k ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, false⟩
      hk.isPoleEdge = false → hk.topoEdge ≠ hi.topoEdge) :
    HalfEdgeOk s i := by
  subst hEqI hEqTw; unfold HalfEdgeOk; dsimp only
  simp only [halfEdge_getD_eq s i hiLt, halfEdge_getD_eq s _ hNxLt,
    halfEdge_getD_eq s _ hPrLt, halfEdge_getD_eq s _ hTwLt]
  exact ⟨hSrcLt, hDstLt, hTeLt, hFiLt, hNxLt, hPrLt, hNxNe, hPrNe,
    hNxPrev, hPrNext, hNxSrc, hNxGvs, hNxFi,
    fun ht => absurd (hPoleFalse.symm.trans ht) (by decide),
    fun _ => ⟨hTwLt, hTwNe, hTwPole, hTwTw, hTwSrc, hTwDst,
      hTwGvs, hTwGvd, hTwTe, hTwGc, hUniq⟩⟩

private theorem halfEdgeOk_step_pole {s : SheetRef} {i : Nat} (hiLt : i < s.halfEdges.length)
    (hi : HalfEdgeRef) (hEqI : hi = s.halfEdges[i]'hiLt)
    (hSrcLt : hi.srcVert < s.numTopoVerts) (hDstLt : hi.dstVert < s.numTopoVerts)
    (hTeLt : hi.topoEdge < s.numTopoEdges) (hFiLt : hi.faceIdx < s.faces.length)
    (hNxLt : hi.next < s.halfEdges.length) (hPrLt : hi.prev < s.halfEdges.length)
    (hNxNe : hi.next ≠ i) (hPrNe : hi.prev ≠ i)
    (hNxPrev : (s.halfEdges[hi.next]'hNxLt).prev = i)
    (hPrNext : (s.halfEdges[hi.prev]'hPrLt).next = i)
    (hNxSrc : (s.halfEdges[hi.next]'hNxLt).srcVert = hi.dstVert)
    (hNxGvs : (s.halfEdges[hi.next]'hNxLt).geomVertS = hi.geomVertD)
    (hNxFi : (s.halfEdges[hi.next]'hNxLt).faceIdx = hi.faceIdx)
    (hPoleTrue : hi.isPoleEdge = true)
    (hGvsEq : hi.geomVertS = hi.geomVertD) :
    HalfEdgeOk s i := by
  subst hEqI; unfold HalfEdgeOk; dsimp only
  simp only [halfEdge_getD_eq s i hiLt, halfEdge_getD_eq s _ hNxLt, halfEdge_getD_eq s _ hPrLt]
  exact ⟨hSrcLt, hDstLt, hTeLt, hFiLt, hNxLt, hPrLt, hNxNe, hPrNe,
    hNxPrev, hPrNext, hNxSrc, hNxGvs, hNxFi,
    fun _ => hGvsEq,
    fun hf => absurd (hPoleTrue.symm.trans hf) (by decide)⟩

public theorem brep_check_sheet_topo_wp (Γ : Env) :
    ∀ xs m Q X, brepCheckSheetTopoSpec xs m Q X →
      Func.wp Γ brep_check_sheet_topo.body xs m Q X := by
  dsimp [brep_check_sheet_topo]
  rintro ⟨hePtr, nHe, nTv, nTe, nFaces, nRings, ⟨⟩⟩ m Q X
    ⟨s, R, hLen, hLen56, hTv, hTe, hFac, hRng, hm, hQ⟩
  unfold Func.wp brep_check_sheet_topo_body
  have hQ6 : Q (6#64, ()) m :=
    hQ 6#64 (Or.inr rfl) (fun h => absurd h (by decide))
  fguard_ok hQ6 => hHeNe0; fguard_ok hQ6 => hTvNe0
  fguard_ok hQ6 => hTeNe0; fguard_ok hQ6 => hFacNe0
  fguard_ok hQ6 => hHeLeBv; fguard_ok hQ6 => hTvLeBv; fguard_ok hQ6 => hTeLeBv
  fguard_ok hQ6 => hFacLeBv; fguard_ok hQ6 => hRngLeBv
  fguard_ok hQ6 => hChiLe2Bv; fguard_ok hQ6 => hChiAnd0
  have hHePos : 0 < s.halfEdges.length := hLen ▸ bv64_ne_zero_pos hHeNe0
  have hTvPos : 0 < s.numTopoVerts := hTv ▸ bv64_ne_zero_pos hTvNe0
  have hTePos : 0 < s.numTopoEdges := hTe ▸ bv64_ne_zero_pos hTeNe0
  have hFacPos : 0 < s.faces.length := hFac ▸ bv64_ne_zero_pos hFacNe0
  have hHeLe : s.halfEdges.length ≤ 0x1FFFFFFF := hLen ▸ hHeLeBv
  have hChiEq : ((nTv - nTe) + (nFaces - nRings)).toInt = s.eulerChar := by
    unfold SheetRef.eulerChar; rw [hTv, hTe, hFac, hRng]
    exact euler_chi_toInt nTv nTe nFaces nRings hTvLeBv hTeLeBv hFacLeBv hRngLeBv
  have hChiLe2 : s.eulerChar ≤ 2 := hChiEq ▸ bv64_toInt_le_two hChiLe2Bv
  have hChiEven : s.eulerChar % 2 = 0 := hChiEq ▸ int_mod2_eq_zero_of_bv64_and1 _ hChiAnd0
  have hLen64 : s.halfEdges.length < 2 ^ 64 := Nat.lt_trans hLen56 (by decide)
  fsteps_straight
  floop_inv
    (inv := fun (nonpole, i, ()) ml =>
      ml = m ∧ i.toNat ≤ s.halfEdges.length ∧
      nonpole.toNat =
        ((s.halfEdges.take i.toNat).filter fun h => !h.isPoleEdge).length ∧
      ∀ (j : Nat), j < i.toNat → HalfEdgeOk s j)
    (μ := fun (_, i, ()) => s.halfEdges.length - i.toNat)
  · fjump
    exact ⟨rfl, Nat.zero_le _, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  · rename_i ih hiLe hNpCur hOkCur
    fguard => hiLtBv hiGeBv
    · have hiLt : i.toNat < s.halfEdges.length := hLen ▸ hiLtBv
      have hNpLeI : nonpole.toNat ≤ i.toNat := hNpCur ▸
        Nat.le_trans (List.length_filter_le _ _) (List.length_take_le _ _)
      have hi1 := bv64_add_one_toNat i hiLt hLen64
      have hNp1 := bv64_add_one_toNat nonpole (Nat.lt_of_le_of_lt hNpLeI hiLt) hLen64
      have hI := halfEdgeArrayAt_loads hm i hiLt
      let hi := s.halfEdges[i.toNat]'hiLt
      fsteps_straight; apply wp_load32 hI.ldSrc
      fsteps_straight; apply wp_load32 hI.ldDst
      fsteps_straight; apply wp_load32 hI.ldTe
      fsteps_straight; apply wp_load32 hI.ldFi
      fguard_ok hQ6 => hSrcBv; fguard_ok hQ6 => hDstBv
      fguard_ok hQ6 => hTeBv; fguard_ok hQ6 => hFiBv
      have hSrcLt : hi.srcVert < s.numTopoVerts := hTv ▸ zext32_lt_of_lt hI.src32 hSrcBv
      have hDstLt : hi.dstVert < s.numTopoVerts := hTv ▸ zext32_lt_of_lt hI.dst32 hDstBv
      have hTeLt : hi.topoEdge < s.numTopoEdges := hTe ▸ zext32_lt_of_lt hI.te32 hTeBv
      have hFiLt : hi.faceIdx < s.faces.length := hFac ▸ zext32_lt_of_lt hI.fi32 hFiBv
      fsteps_straight; apply wp_load32 hI.ldNx
      fsteps_straight; apply wp_load32 hI.ldPr
      fguard_ok hQ6 => hNxLtBv; fguard_ok hQ6 => hPrLtBv
      fguard_ok hQ6 => hNxNeBv; fguard_ok hQ6 => hPrNeBv
      have hNxLt : hi.next < s.halfEdges.length := hLen ▸ zext32_lt_of_lt hI.nx32 hNxLtBv
      have hPrLt : hi.prev < s.halfEdges.length := hLen ▸ zext32_lt_of_lt hI.pr32 hPrLtBv
      let nxtBv : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 hi.next)
      let prvBv : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 hi.prev)
      have hNxToNat : nxtBv.toNat = hi.next := bv32_zext64_toNat _ hI.nx32
      have hPrToNat : prvBv.toNat = hi.prev := bv32_zext64_toNat _ hI.pr32
      have hNxNe : hi.next ≠ i.toNat := bv32_zext64_ne_bv64 hI.nx32 hNxNeBv
      have hPrNe : hi.prev ≠ i.toNat := bv32_zext64_ne_bv64 hI.pr32 hPrNeBv
      have hNx := halfEdgeArrayAt_loads hm nxtBv (hNxToNat ▸ hNxLt)
      have hPr := halfEdgeArrayAt_loads hm prvBv (hPrToNat ▸ hPrLt)
      fsteps_straight; apply wp_load32 hNx.ldPr; fguard_ok hQ6 => hNxPrBv
      fsteps_straight; apply wp_load32 hPr.ldNx; fguard_ok hQ6 => hPrNxBv
      fsteps_straight; apply wp_load32 hNx.ldSrc; fguard_ok hQ6 => hNxSrcBv
      fsteps_straight; apply wp_load32 hNx.ldFi; fguard_ok hQ6 => hNxFiBv
      fsteps_straight; apply wp_load32 hNx.ldGvs
      fsteps_straight; apply wp_load32 hI.ldGvd; fguard_ok hQ6 => hNxGvsBv
      have hNxPrevEq : (s.halfEdges[hi.next]'hNxLt).prev = i.toNat := by
        simpa [hNxToNat] using bv32_zext64_eq_bv64 hNx.pr32 hNxPrBv
      have hPrNextEq : (s.halfEdges[hi.prev]'hPrLt).next = i.toNat := by
        simpa [hPrToNat] using bv32_zext64_eq_bv64 hPr.nx32 hPrNxBv
      have hNxSrcEq : (s.halfEdges[hi.next]'hNxLt).srcVert = hi.dstVert := by
        simpa [hNxToNat] using bv32_zext64_eq_nat hNx.src32 hI.dst32 hNxSrcBv
      have hNxFiEq : (s.halfEdges[hi.next]'hNxLt).faceIdx = hi.faceIdx := by
        simpa [hNxToNat] using bv32_zext64_eq_nat hNx.fi32 hI.fi32 hNxFiBv
      have hNxGvsEq : (s.halfEdges[hi.next]'hNxLt).geomVertS = hi.geomVertD := by
        simpa [hNxToNat] using bv32_ofNat_eq_nat hNx.gvs32 hI.gvd32 hNxGvsBv
      fsteps_straight; apply wp_load32 hI.ldPole; fguard_ok hQ6 => _
      clear hNx hPr hSrcBv hDstBv hTeBv hFiBv hNxLtBv hPrLtBv hNxNeBv hPrNeBv
        hNxPrBv hPrNxBv hNxSrcBv hNxFiBv hNxGvsBv
      fguard => hIp0 hIpNe0
      · -- ip == 0ULL branch (non-pole)
        have hPoleFalse : hi.isPoleEdge = false := bv32_bool_zext64_eq_zero hIp0
        fsteps_straight; apply wp_load32 hI.ldTw
        fguard_ok hQ6 => hTwLtBv; fguard_ok hQ6 => hTwNeBv
        have hTwLt : hi.twin < s.halfEdges.length := hLen ▸ zext32_lt_of_lt hI.tw32 hTwLtBv
        let twBv : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 hi.twin)
        have hTwToNat : twBv.toNat = hi.twin := bv32_zext64_toNat _ hI.tw32
        have hTwNe : hi.twin ≠ i.toNat := bv32_zext64_ne_bv64 hI.tw32 hTwNeBv
        have hTw := halfEdgeArrayAt_loads hm twBv (hTwToNat ▸ hTwLt)
        let tw := s.halfEdges[twBv.toNat]'(hTwToNat ▸ hTwLt)
        fsteps_straight; apply wp_load32 hTw.ldPole; fguard_ok hQ6 => hTwPoleBv
        fsteps_straight; apply wp_load32 hTw.ldTw; fguard_ok hQ6 => hTwTwBv
        fsteps_straight; apply wp_load32 hTw.ldSrc; fguard_ok hQ6 => hTwSrcBv
        fsteps_straight; apply wp_load32 hTw.ldDst; fguard_ok hQ6 => hTwDstBv
        fsteps_straight; apply wp_load32 hTw.ldGvs
        fsteps_straight; apply wp_load32 hI.ldGvd; fguard_ok hQ6 => hTwGvsBv
        fsteps_straight; apply wp_load32 hTw.ldGvd
        fsteps_straight; apply wp_load32 hI.ldGvs; fguard_ok hQ6 => hTwGvdBv
        fsteps_straight; apply wp_load32 hTw.ldTe; fguard_ok hQ6 => hTwTeBv
        fsteps_straight; apply wp_load32 hTw.ldGc
        fsteps_straight; apply wp_load32 hI.ldGc; fguard_ok hQ6 => hTwGcBv
        have hTwPole : tw.isPoleEdge = false := bv32_bool_eq_zero hTwPoleBv
        have hTwTwEq : tw.twin = i.toNat := bv32_zext64_eq_bv64 hTw.tw32 hTwTwBv
        have hTwSrcEq : tw.srcVert = hi.dstVert := bv32_zext64_eq_nat hTw.src32 hI.dst32 hTwSrcBv
        have hTwDstEq : tw.dstVert = hi.srcVert := bv32_zext64_eq_nat hTw.dst32 hI.src32 hTwDstBv
        have hTwGvsEq : tw.geomVertS = hi.geomVertD := bv32_ofNat_eq_nat hTw.gvs32 hI.gvd32 hTwGvsBv
        have hTwGvdEq : tw.geomVertD = hi.geomVertS := bv32_ofNat_eq_nat hTw.gvd32 hI.gvs32 hTwGvdBv
        have hTwTeEq : tw.topoEdge = hi.topoEdge := bv32_zext64_eq_nat hTw.te32 hI.te32 hTwTeBv
        have hTwGcEq : tw.geomCurve = hi.geomCurve := bv32_ofNat_eq_nat hTw.gc32 hI.gc32 hTwGcBv
        clear hTw hTwPoleBv hTwTwBv hTwSrcBv hTwDstBv hTwGvsBv hTwGvdBv hTwTeBv hTwGcBv
          hTwLtBv hTwNeBv
        let dHe : HalfEdgeRef := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, false⟩
        fsteps_straight
        floop_inv
          (inv := fun (j, ()) ml =>
            ml = m ∧ j.toNat ≤ s.halfEdges.length ∧
            ∀ k : Nat, k < j.toNat → k ≠ i.toNat → k ≠ hi.twin →
              let hk := s.halfEdges.getD k dHe
              hk.isPoleEdge = false → hk.topoEdge ≠ hi.topoEdge)
          (μ := fun (j, ()) => s.halfEdges.length - j.toNat)
        · fjump
          exact ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
        · rename_i ihJ hjLe hUniqCur
          fguard => hjLtBv hjGeBv
          · have hjLt : j.toNat < s.halfEdges.length := hLen ▸ hjLtBv
            have hj1 := bv64_add_one_toNat j hjLt hLen64
            have hStepJ :
                (j.toNat ≠ i.toNat → j.toNat ≠ hi.twin →
                  (s.halfEdges[j.toNat]'hjLt).isPoleEdge = false →
                  (s.halfEdges[j.toNat]'hjLt).topoEdge ≠ hi.topoEdge) →
                (m = m ∧ (j + 1).toNat ≤ s.halfEdges.length ∧
                  ∀ k : Nat, k < (j + 1).toNat → k ≠ i.toNat → k ≠ hi.twin →
                    let hk := s.halfEdges.getD k dHe
                    hk.isPoleEdge = false → hk.topoEdge ≠ hi.topoEdge) := by
              intro hCur
              refine ⟨rfl, hj1 ▸ Nat.succ_le_of_lt hjLt, fun k hk hki hkt hkp => ?_⟩
              rw [hj1] at hk
              by_cases hkj : k = j.toNat
              · subst hkj
                rw [halfEdge_getD_eq s j.toNat hjLt] at hkp ⊢
                exact hCur hki hkt hkp
              · exact hUniqCur k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkj) hki hkt hkp
            fguard => hjNeI hjEqI
            · fguard => hjNeTw hjEqTw
              · have hJ := halfEdgeArrayAt_loads hm j hjLt
                fsteps_straight; apply wp_load32 hJ.ldPole
                fguard => hjPole0 hjPoleNe0
                · fsteps_straight; apply wp_load32 hJ.ldTe
                  fguard_ok hQ6 => hjTeNeBv
                  fsteps_straight
                  exact ihJ _ _ (sub_succ_lt hj1 hjLt) (hStepJ fun _ _ _ heq =>
                    hjTeNeBv (by rw [heq]))
                · fsteps_straight
                  have hjp := bv32_bool_ne_zero hjPoleNe0
                  exact ihJ _ _ (sub_succ_lt hj1 hjLt)
                    (hStepJ fun _ _ hf => absurd (hjp.symm.trans hf) (by decide))
              · fsteps_straight
                exact ihJ _ _ (sub_succ_lt hj1 hjLt)
                  (hStepJ fun _ hnt => absurd (by
                    have h1 := congrArg BitVec.toNat hjEqTw
                    rwa [bv32_zext64_toNat _ hI.tw32] at h1) hnt)
            · fsteps_straight
              exact ihJ _ _ (sub_succ_lt hj1 hjLt)
                (hStepJ fun hni => absurd (congrArg BitVec.toNat hjEqI) hni)
          · have hjEnd : j.toNat = s.halfEdges.length := Nat.le_antisymm hjLe (hLen ▸ hjGeBv)
            fsteps_straight
            refine ih _ _ (sub_succ_lt hi1 hiLt) ⟨rfl, hi1 ▸ Nat.succ_le_of_lt hiLt, ?_,
              fun k hk => ?_⟩
            · dsimp only; rw [hi1, hNp1, filter_take_succ_len_cc _ _ _ hiLt]
              change nonpole.toNat + 1 = _ + if !hi.isPoleEdge then 1 else 0
              rw [hPoleFalse, hNpCur]; simp
            · dsimp only at hk; rw [hi1] at hk
              by_cases hkEq : k = i.toNat
              · subst hkEq
                exact halfEdgeOk_step_nonpole hiLt hi rfl hSrcLt hDstLt hTeLt
                  hFiLt hNxLt hPrLt hNxNe hPrNe hNxPrevEq hPrNextEq hNxSrcEq
                  hNxGvsEq hNxFiEq hPoleFalse hTwLt hTwNe tw
                  (by dsimp [tw]; simp [hTwToNat])
                  hTwPole hTwTwEq hTwSrcEq hTwDstEq hTwGvsEq hTwGvdEq hTwTeEq
                  hTwGcEq (fun k hk' => hUniqCur k (hjEnd.symm ▸ hk'))
              · exact hOkCur k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkEq)
      · -- ip != 0ULL branch (pole)
        have hPoleTrue : hi.isPoleEdge = true := bv32_bool_zext64_ne_zero hIpNe0
        fsteps_straight; apply wp_load32 hI.ldGvs
        fsteps_straight; apply wp_load32 hI.ldGvd
        fguard_ok hQ6 => hGvsEqBv
        have hGvsEq : hi.geomVertS = hi.geomVertD := bv32_ofNat_eq_nat hI.gvs32 hI.gvd32 hGvsEqBv
        fsteps_straight
        refine ih _ _ (sub_succ_lt hi1 hiLt) ⟨rfl, hi1 ▸ Nat.succ_le_of_lt hiLt, ?_,
          fun k hk => ?_⟩
        · dsimp only; rw [hi1, filter_take_succ_len_cc _ _ _ hiLt]
          change nonpole.toNat = _ + if !hi.isPoleEdge then 1 else 0
          rw [hPoleTrue, hNpCur]; simp
        · dsimp only at hk; rw [hi1] at hk
          by_cases hkEq : k = i.toNat
          · subst hkEq
            exact halfEdgeOk_step_pole hiLt hi rfl hSrcLt hDstLt hTeLt hFiLt
              hNxLt hPrLt hNxNe hPrNe hNxPrevEq hPrNextEq hNxSrcEq hNxGvsEq
              hNxFiEq hPoleTrue hGvsEq
          · exact hOkCur k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkEq)
    · fguard_ok hQ6 => hNpEqBv
      fsteps_straight
      have hiEq : i.toNat = s.halfEdges.length := Nat.le_antisymm hiLe (hLen ▸ hiGeBv)
      have hNpEq : (s.halfEdges.filter fun h => !h.isPoleEdge).length = 2 * s.numTopoEdges := by
        have h1 := congrArg BitVec.toNat hNpEqBv
        have h2TeLt : 2 * nTe.toNat < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hTeLeBv) (by decide)
        rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
          Nat.mod_eq_of_lt h2TeLt, hNpCur, hiEq, List.take_length, ← hTe] at h1
        exact h1
      exact hQ 1#64 (Or.inl rfl) fun _ =>
        ⟨hHePos, hHeLe, hTvPos, hTePos, hFacPos, hNpEq,
         fun j hj => hOkCur j (hiEq.symm ▸ hj), hChiLe2, hChiEven⟩

#assert_std3 brep_check_sheet_topo_wp

/-! ## 4. Reusable `SegCert` for All `3` Proof-Carrying Checkers -/

public theorem brepCertCheckSegCert :
    SegCert brepTier0Specs brepCertCheck_fns brepCertCheckSpecs := by
  intro Γ hDeps hOwn
  have hBox : Γ.Has "brep_ivbox3_overlaps" brepIvBox3OverlapsSpec :=
    hDeps.has (e := ⟨"brep_ivbox3_overlaps", [i64, i64], [i64],
      brepIvBox3OverlapsSpec, false⟩)
      (by simp [brepTier0Specs]) (by xfree)
  have hImp : Γ.Has "brep_fb64_implicit_disjoint" brepFb64ImplicitDisjointSpec :=
    hDeps.has (e := ⟨"brep_fb64_implicit_disjoint", [i64, i64, i64], [i64],
      brepFb64ImplicitDisjointSpec, false⟩)
      (by simp [brepTier0Specs]) (by xfree)
  have hItem : Γ.Has "brep_check_disjoint_item" brepCheckDisjointItemSpec :=
    hOwn.has (e := ⟨"brep_check_disjoint_item", [i64, i64, i64, i64, i64], [i64],
      brepCheckDisjointItemSpec, false⟩)
      (by simp [brepCertCheckSpecs]) (by xfree)
  exact ⟨⟨⟨rfl, rfl, rfl⟩, brep_check_sheet_topo_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_check_disjoint_item_wp Γ hBox hImp⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_check_disjoint_items_all_wp Γ hItem⟩,
         trivial⟩

#assert_std3 brepCertCheckSegCert

end LeanQbe.T.Examples.BRep.Proofs
