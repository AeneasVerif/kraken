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

`Γ`-parametric `FrameCalc` V2 (`sym => fsteps`, `floop_inv`, `fperm`, `<= std3`, `0 sorry`)
WP proofs for all `3` pure-GPR dual-arch proof-carrying checkers in `BRep/Src/CertCheck.lean`:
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

/-! ## Private Array-Split & BitVec Helpers -/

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
      change (BvhNodeAt p n surfs ⋆ BvhNodeArrayAt (p + 64#64) surfs rest) m =
        (BvhNodeAt p n surfs ⋆ (emp ⋆ BvhNodeArrayAt (p + 64#64) surfs rest)) m
      exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | n :: rest, i + 1, hi => by
      have ih := bvhNodeArrayAt_split (p := p + 64#64) (surfs := surfs) rest i
        (Nat.lt_of_succ_lt_succ hi)
      funext m
      have h1 : p + 64#64 + BitVec.ofNat 64 (64 * i) = p + BitVec.ofNat 64 (64 * (i + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      have h2 : p + 64#64 + BitVec.ofNat 64 (64 * (i + 1)) =
          p + BitVec.ofNat 64 (64 * (i + 1 + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons]
      change (BvhNodeAt p n surfs ⋆ BvhNodeArrayAt (p + 64#64) surfs rest) m =
        (BvhNodeAt (p + BitVec.ofNat 64 (64 * (i + 1)))
          (rest[i]'(Nat.lt_of_succ_lt_succ hi)) surfs ⋆
         ((BvhNodeAt p n surfs ⋆ BvhNodeArrayAt (p + 64#64) surfs (rest.take i)) ⋆
          BvhNodeArrayAt (p + BitVec.ofNat 64 (64 * (i + 1 + 1))) surfs (rest.drop (i + 1)))) m
      rw [ih, h1, h2]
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
      change (SurfProxyAt p f ⋆ SurfProxyArrayAt (p + 224#64) rest) m =
        (SurfProxyAt p f ⋆ (emp ⋆ SurfProxyArrayAt (p + 224#64) rest)) m
      exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | f :: rest, i + 1, hi => by
      have ih := surfProxyArrayAt_split (p := p + 224#64) rest i (Nat.lt_of_succ_lt_succ hi)
      funext m
      have h1 : p + 224#64 + BitVec.ofNat 64 (224 * i) = p + BitVec.ofNat 64 (224 * (i + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      have h2 : p + 224#64 + BitVec.ofNat 64 (224 * (i + 1)) =
          p + BitVec.ofNat 64 (224 * (i + 1 + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons]
      change (SurfProxyAt p f ⋆ SurfProxyArrayAt (p + 224#64) rest) m =
        (SurfProxyAt (p + BitVec.ofNat 64 (224 * (i + 1))) (rest[i]'(Nat.lt_of_succ_lt_succ hi)) ⋆
         ((SurfProxyAt p f ⋆ SurfProxyArrayAt (p + 224#64) (rest.take i)) ⋆
          SurfProxyArrayAt (p + BitVec.ofNat 64 (224 * (i + 1 + 1))) (rest.drop (i + 1)))) m
      rw [ih, h1, h2]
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
      change (DisjointItemAt p it ⋆ DisjointItemArrayAt (p + 40#64) rest) m =
        (DisjointItemAt p it ⋆ (emp ⋆ DisjointItemArrayAt (p + 40#64) rest)) m
      exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | it :: rest, i + 1, hi => by
      have ih := disjointItemArrayAt_split (p := p + 40#64) rest i (Nat.lt_of_succ_lt_succ hi)
      funext m
      have h1 : p + 40#64 + BitVec.ofNat 64 (40 * i) = p + BitVec.ofNat 64 (40 * (i + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      have h2 : p + 40#64 + BitVec.ofNat 64 (40 * (i + 1)) =
          p + BitVec.ofNat 64 (40 * (i + 1 + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons]
      change (DisjointItemAt p it ⋆ DisjointItemArrayAt (p + 40#64) rest) m =
        (DisjointItemAt (p + BitVec.ofNat 64 (40 * (i + 1)))
          (rest[i]'(Nat.lt_of_succ_lt_succ hi)) ⋆
         ((DisjointItemAt p it ⋆ DisjointItemArrayAt (p + 40#64) (rest.take i)) ⋆
          DisjointItemArrayAt (p + BitVec.ofNat 64 (40 * (i + 1 + 1))) (rest.drop (i + 1)))) m
      rw [ih, h1, h2]
      exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem bv32_zext64_toNat (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  have : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = (n % 2 ^ 32) % 2 ^ 64 := by
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [this, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

private theorem keyIsFinite_of_bounds (k : BitVec 64)
    (hLo : (0x0010000000000000#64 : BitVec 64).toNat ≤ k.toNat)
    (hHi : k.toNat ≤ (0xFFEFFFFFFFFFFFFF#64 : BitVec 64).toNat)
    (hNe : k ≠ 0x7FFFFFFFFFFFFFFF#64) :
    keyIsFinite k = true := by
  have hLoV : 0x0010000000000000 ≤ k.toNat := by simpa using hLo
  have hHiV : k.toNat ≤ 0xFFEFFFFFFFFFFFFF := by simpa using hHi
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
    (h1 : ¬ lo.toNat < (0x0010000000000000#64 : BitVec 64).toNat)
    (h2 : ¬ hi.toNat < lo.toNat)
    (h3 : ¬ (0xFFEFFFFFFFFFFFFF#64 : BitVec 64).toNat < hi.toNat)
    (h4 : lo ≠ 0x7FFFFFFFFFFFFFFF#64)
    (h5 : hi ≠ 0x7FFFFFFFFFFFFFFF#64) :
    keyIsFinite lo = true ∧ keyIsFinite hi = true ∧ lo ≤ hi := by
  refine ⟨keyIsFinite_of_bounds lo (by omega) (by omega) h4,
    keyIsFinite_of_bounds hi (by omega) (by omega) h5, ?_⟩
  exact BitVec.le_def.mpr (by omega)

private theorem wp_load64 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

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
      cell64 (p + 32#64) b.zmin_k ⋆ cell64 (p + 40#64) b.zmax_k ⋆ R) m := by
    fperm hm
  exact ⟨loadVal_cell64 (by fperm hflat), loadVal_cell64 (by fperm hflat),
    loadVal_cell64 (by fperm hflat), loadVal_cell64 (by fperm hflat),
    loadVal_cell64 (by fperm hflat), loadVal_cell64 (by fperm hflat)⟩

private theorem ivBox3RawAt_loads_pair {pA pB : BitVec 64} {bA bB : IvBox3Keys}
    {Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (IvBox3RawAt pA bA ⋆ (IvBox3RawAt pB bB ⋆ Rest)) m) :
    (loadVal m i64 pA = some bA.xmin_k ∧ loadVal m i64 (pA + 8#64) = some bA.xmax_k ∧
     loadVal m i64 (pA + 16#64) = some bA.ymin_k ∧ loadVal m i64 (pA + 24#64) = some bA.ymax_k ∧
     loadVal m i64 (pA + 32#64) = some bA.zmin_k ∧ loadVal m i64 (pA + 40#64) = some bA.zmax_k) ∧
    (loadVal m i64 pB = some bB.xmin_k ∧ loadVal m i64 (pB + 8#64) = some bB.xmax_k ∧
     loadVal m i64 (pB + 16#64) = some bB.ymin_k ∧ loadVal m i64 (pB + 24#64) = some bB.ymax_k ∧
     loadVal m i64 (pB + 32#64) = some bB.zmin_k ∧ loadVal m i64 (pB + 40#64) = some bB.zmax_k) :=
  ⟨ivBox3RawAt_loads hm,
   ivBox3RawAt_loads (R := IvBox3RawAt pA bA ⋆ Rest) (by fperm hm)⟩

private theorem ivBox3At_of_raw {p : BitVec 64} {b : IvBox3Keys} {R : Mem 64 → Prop} {m : Mem 64}
    (hWf : b.Wf) (h : (IvBox3RawAt p b ⋆ R) m) : (IvBox3At p b ⋆ R) m := by
  rcases sep_iff.mp h with ⟨m1, m2, hd, hu, hRaw, hR⟩
  exact sep_iff.mpr ⟨m1, m2, hd, hu, ⟨hWf, hRaw⟩, hR⟩

private theorem ivBox3RawAt_of_at {p : BitVec 64} {b : IvBox3Keys} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (IvBox3At p b ⋆ R) m) : (IvBox3RawAt p b ⋆ R) m := by
  rcases sep_iff.mp h with ⟨m1, m2, hd, hu, ⟨_, hRaw⟩, hR⟩
  exact sep_iff.mpr ⟨m1, m2, hd, hu, hRaw, hR⟩

/-! ## 1. `brep_check_disjoint_item_wp` (`2`) -/

private theorem bvhNode_focus_pair
    {viewPtr itPtr pa pb sa sb scrPtr : BitVec 64}
    {nodesA nodesB : List BvhNodeModel} {surfsA surfsB : List (Pt3 → CReal)}
    {it : DisjointItemModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hA56 : nodesA.length < 2 ^ 56) (hB56 : nodesB.length < 2 ^ 56)
    (hSA56 : surfsA.length < 2 ^ 56) (hSB56 : surfsB.length < 2 ^ 56)
    (hNa32 : it.nodeA < 2 ^ 32) (hNb32 : it.nodeB < 2 ^ 32)
    (hna : it.nodeA < nodesA.length) (hnb : it.nodeB < nodesB.length)
    (hmRaw : (cell64 viewPtr pa ⋆ cell64 (viewPtr + 8#64) pb ⋆
       cell64 (viewPtr + 16#64) sa ⋆ cell64 (viewPtr + 24#64) sb ⋆
       cell64 (viewPtr + 32#64) (BitVec.ofNat 64 nodesA.length) ⋆
       cell64 (viewPtr + 40#64) (BitVec.ofNat 64 nodesB.length) ⋆
       BvhNodeArrayAt pa surfsA nodesA ⋆ BvhNodeArrayAt pb surfsB nodesB ⋆
       SurfProxyArrayAt sa surfsA ⋆ SurfProxyArrayAt sb surfsB ⋆
       cell (t := i32) itPtr (BitVec.ofNat 32 it.nodeA) ⋆
       cell (t := i32) (itPtr + 4#64) (BitVec.ofNat 32 it.nodeB) ⋆
       cell (t := i32) (itPtr + 8#64) it.reason ⋆
       cell (t := i32) (itPtr + 12#64) it.meta32 ⋆
       cell64 (itPtr + 16#64) it.sepNx ⋆
       cell64 (itPtr + 24#64) it.sepNy ⋆
       cell64 (itPtr + 32#64) it.sepNz ⋆
       Fb64ArraySlot scrPtr 10 ⋆ R) m) :
    let nodA := nodesA[it.nodeA]'hna
    let nodB := nodesB[it.nodeB]'hnb
    let pA := pa + BitVec.ofNat 64 (64 * it.nodeA)
    let pB := pb + BitVec.ofNat 64 (64 * it.nodeB)
    ∃ (padA padB : BitVec 32),
      nodA.leftOrFirst < 2 ^ 32 ∧ nodA.rightOrCnt < 2 ^ 32 ∧
      (∀ pt : Pt3, nodA.pointSet pt → InBox3 pt nodA.bbox.toBox3Rat) ∧
      ((nodA.flags &&& 1#32) ≠ 0#32 → nodA.rightOrCnt = 1 → nodA.leftOrFirst < surfsA.length →
        ∀ pt : Pt3, nodA.pointSet pt →
          (surfsA.getD nodA.leftOrFirst (fun _ => (0 : CReal))) pt = (0 : CReal)) ∧
      nodB.leftOrFirst < 2 ^ 32 ∧ nodB.rightOrCnt < 2 ^ 32 ∧
      (∀ pt : Pt3, nodB.pointSet pt → InBox3 pt nodB.bbox.toBox3Rat) ∧
      ((nodB.flags &&& 1#32) ≠ 0#32 → nodB.rightOrCnt = 1 → nodB.leftOrFirst < surfsB.length →
        ∀ pt : Pt3, nodB.pointSet pt →
          (surfsB.getD nodB.leftOrFirst (fun _ => (0 : CReal))) pt = (0 : CReal)) ∧
      (IvBox3RawAt pA nodA.bbox ⋆
       cell (t := i32) (pA + 48#64) (BitVec.ofNat 32 nodA.leftOrFirst) ⋆
       cell (t := i32) (pA + 52#64) (BitVec.ofNat 32 nodA.rightOrCnt) ⋆
       cell (t := i32) (pA + 56#64) nodA.flags ⋆
       cell (t := i32) (pA + 60#64) padA ⋆
       IvBox3RawAt pB nodB.bbox ⋆
       cell (t := i32) (pB + 48#64) (BitVec.ofNat 32 nodB.leftOrFirst) ⋆
       cell (t := i32) (pB + 52#64) (BitVec.ofNat 32 nodB.rightOrCnt) ⋆
       cell (t := i32) (pB + 56#64) nodB.flags ⋆
       cell (t := i32) (pB + 60#64) padB ⋆
       SurfProxyArrayAt sa surfsA ⋆ SurfProxyArrayAt sb surfsB ⋆
       Fb64ArraySlot scrPtr 10 ⋆
       (BvhNodeArrayAt pa surfsA (nodesA.take it.nodeA) ⋆
        BvhNodeArrayAt (pa + BitVec.ofNat 64 (64 * (it.nodeA + 1))) surfsA
          (nodesA.drop (it.nodeA + 1)) ⋆
        BvhNodeArrayAt pb surfsB (nodesB.take it.nodeB) ⋆
        BvhNodeArrayAt (pb + BitVec.ofNat 64 (64 * (it.nodeB + 1))) surfsB
          (nodesB.drop (it.nodeB + 1)) ⋆
        cell64 viewPtr pa ⋆ cell64 (viewPtr + 8#64) pb ⋆
        cell64 (viewPtr + 16#64) sa ⋆ cell64 (viewPtr + 24#64) sb ⋆
        cell64 (viewPtr + 32#64) (BitVec.ofNat 64 nodesA.length) ⋆
        cell64 (viewPtr + 40#64) (BitVec.ofNat 64 nodesB.length) ⋆
        cell (t := i32) itPtr (BitVec.ofNat 32 it.nodeA) ⋆
        cell (t := i32) (itPtr + 4#64) (BitVec.ofNat 32 it.nodeB) ⋆
        cell (t := i32) (itPtr + 8#64) it.reason ⋆
        cell (t := i32) (itPtr + 12#64) it.meta32 ⋆
        cell64 (itPtr + 16#64) it.sepNx ⋆
        cell64 (itPtr + 24#64) it.sepNy ⋆
        cell64 (itPtr + 32#64) it.sepNz ⋆ R)) m ∧
      (∀ m',
        (IvBox3RawAt pA nodA.bbox ⋆
         cell (t := i32) (pA + 48#64) (BitVec.ofNat 32 nodA.leftOrFirst) ⋆
         cell (t := i32) (pA + 52#64) (BitVec.ofNat 32 nodA.rightOrCnt) ⋆
         cell (t := i32) (pA + 56#64) nodA.flags ⋆
         cell (t := i32) (pA + 60#64) padA ⋆
         IvBox3RawAt pB nodB.bbox ⋆
         cell (t := i32) (pB + 48#64) (BitVec.ofNat 32 nodB.leftOrFirst) ⋆
         cell (t := i32) (pB + 52#64) (BitVec.ofNat 32 nodB.rightOrCnt) ⋆
         cell (t := i32) (pB + 56#64) nodB.flags ⋆
         cell (t := i32) (pB + 60#64) padB ⋆
         SurfProxyArrayAt sa surfsA ⋆ SurfProxyArrayAt sb surfsB ⋆
         Fb64ArraySlot scrPtr 10 ⋆
         (BvhNodeArrayAt pa surfsA (nodesA.take it.nodeA) ⋆
          BvhNodeArrayAt (pa + BitVec.ofNat 64 (64 * (it.nodeA + 1))) surfsA
            (nodesA.drop (it.nodeA + 1)) ⋆
          BvhNodeArrayAt pb surfsB (nodesB.take it.nodeB) ⋆
          BvhNodeArrayAt (pb + BitVec.ofNat 64 (64 * (it.nodeB + 1))) surfsB
            (nodesB.drop (it.nodeB + 1)) ⋆
          cell64 viewPtr pa ⋆ cell64 (viewPtr + 8#64) pb ⋆
          cell64 (viewPtr + 16#64) sa ⋆ cell64 (viewPtr + 24#64) sb ⋆
          cell64 (viewPtr + 32#64) (BitVec.ofNat 64 nodesA.length) ⋆
          cell64 (viewPtr + 40#64) (BitVec.ofNat 64 nodesB.length) ⋆
          cell (t := i32) itPtr (BitVec.ofNat 32 it.nodeA) ⋆
          cell (t := i32) (itPtr + 4#64) (BitVec.ofNat 32 it.nodeB) ⋆
          cell (t := i32) (itPtr + 8#64) it.reason ⋆
          cell (t := i32) (itPtr + 12#64) it.meta32 ⋆
          cell64 (itPtr + 16#64) it.sepNx ⋆
          cell64 (itPtr + 24#64) it.sepNy ⋆
          cell64 (itPtr + 32#64) it.sepNz ⋆ R)) m' →
        (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
         DisjointItemAt itPtr it ⋆ Fb64ArraySlot scrPtr 10 ⋆ R) m') := by
  dsimp only
  have hsplitA := bvhNodeArrayAt_split (p := pa) (surfs := surfsA) nodesA it.nodeA hna
  have hsplitB := bvhNodeArrayAt_split (p := pb) (surfs := surfsB) nodesB it.nodeB hnb
  let nodA := nodesA[it.nodeA]'hna
  let nodB := nodesB[it.nodeB]'hnb
  let pA := pa + BitVec.ofNat 64 (64 * it.nodeA)
  let pB := pb + BitVec.ofNat 64 (64 * it.nodeB)
  let RestCore : Mem 64 → Prop :=
    SurfProxyArrayAt sa surfsA ⋆ SurfProxyArrayAt sb surfsB ⋆
    Fb64ArraySlot scrPtr 10 ⋆
    (BvhNodeArrayAt pa surfsA (nodesA.take it.nodeA) ⋆
     BvhNodeArrayAt (pa + BitVec.ofNat 64 (64 * (it.nodeA + 1))) surfsA
       (nodesA.drop (it.nodeA + 1)) ⋆
     BvhNodeArrayAt pb surfsB (nodesB.take it.nodeB) ⋆
     BvhNodeArrayAt (pb + BitVec.ofNat 64 (64 * (it.nodeB + 1))) surfsB
       (nodesB.drop (it.nodeB + 1)) ⋆
     cell64 viewPtr pa ⋆ cell64 (viewPtr + 8#64) pb ⋆
     cell64 (viewPtr + 16#64) sa ⋆ cell64 (viewPtr + 24#64) sb ⋆
     cell64 (viewPtr + 32#64) (BitVec.ofNat 64 nodesA.length) ⋆
     cell64 (viewPtr + 40#64) (BitVec.ofNat 64 nodesB.length) ⋆
     cell (t := i32) itPtr (BitVec.ofNat 32 it.nodeA) ⋆
     cell (t := i32) (itPtr + 4#64) (BitVec.ofNat 32 it.nodeB) ⋆
     cell (t := i32) (itPtr + 8#64) it.reason ⋆
     cell (t := i32) (itPtr + 12#64) it.meta32 ⋆
     cell64 (itPtr + 16#64) it.sepNx ⋆
     cell64 (itPtr + 24#64) it.sepNy ⋆
     cell64 (itPtr + 32#64) it.sepNz ⋆ R)
  have hmAB : (BvhNodeAt pA nodA surfsA ⋆ (BvhNodeAt pB nodB surfsB ⋆ RestCore)) m := by
    rw [hsplitA, hsplitB] at hmRaw; dsimp [RestCore]; fperm hmRaw
  rcases sep_iff.mp hmAB with ⟨mA, mBR, hdA, huA, hNodA, hmBR⟩
  rcases sep_iff.mp hmBR with ⟨mB, mRest, hdB, huB, hNodB, hmRest⟩
  rcases hNodA with ⟨padA, hLA32, hRA32, hBoxA, hSurfA, hCellsA⟩
  rcases hNodB with ⟨padB, hLB32, hRB32, hBoxB, hSurfB, hCellsB⟩
  refine ⟨padA, padB, hLA32, hRA32, hBoxA, hSurfA, hLB32, hRB32, hBoxB, hSurfB, ?_, ?_⟩
  · have h0 : ((IvBox3RawAt pA nodA.bbox ⋆
        cell (t := i32) (pA + 48#64) (BitVec.ofNat 32 nodA.leftOrFirst) ⋆
        cell (t := i32) (pA + 52#64) (BitVec.ofNat 32 nodA.rightOrCnt) ⋆
        cell (t := i32) (pA + 56#64) nodA.flags ⋆
        cell (t := i32) (pA + 60#64) padA) ⋆
      ((IvBox3RawAt pB nodB.bbox ⋆
        cell (t := i32) (pB + 48#64) (BitVec.ofNat 32 nodB.leftOrFirst) ⋆
        cell (t := i32) (pB + 52#64) (BitVec.ofNat 32 nodB.rightOrCnt) ⋆
        cell (t := i32) (pB + 56#64) nodB.flags ⋆
        cell (t := i32) (pB + 60#64) padB) ⋆ RestCore)) m :=
      sep_iff.mpr ⟨mA, mBR, hdA, huA, hCellsA, sep_iff.mpr ⟨mB, mRest, hdB, huB, hCellsB, hmRest⟩⟩
    dsimp [RestCore] at h0; fperm h0
  · intro m' hm'
    have h1 : ((IvBox3RawAt pA nodA.bbox ⋆
        cell (t := i32) (pA + 48#64) (BitVec.ofNat 32 nodA.leftOrFirst) ⋆
        cell (t := i32) (pA + 52#64) (BitVec.ofNat 32 nodA.rightOrCnt) ⋆
        cell (t := i32) (pA + 56#64) nodA.flags ⋆
        cell (t := i32) (pA + 60#64) padA) ⋆
      ((IvBox3RawAt pB nodB.bbox ⋆
        cell (t := i32) (pB + 48#64) (BitVec.ofNat 32 nodB.leftOrFirst) ⋆
        cell (t := i32) (pB + 52#64) (BitVec.ofNat 32 nodB.rightOrCnt) ⋆
        cell (t := i32) (pB + 56#64) nodB.flags ⋆
        cell (t := i32) (pB + 60#64) padB) ⋆ RestCore)) m' := by
      dsimp [RestCore]; fperm hm'
    rcases sep_iff.mp h1 with ⟨m1a, m1br, hd1a, hu1a, hcA', h1br⟩
    rcases sep_iff.mp h1br with ⟨m1b, m1r, hd1b, hu1b, hcB', hR'⟩
    have hJoin : (BvhNodeAt pA nodA surfsA ⋆ (BvhNodeAt pB nodB surfsB ⋆ RestCore)) m' :=
      sep_iff.mpr ⟨m1a, m1br, hd1a, hu1a, ⟨padA, hLA32, hRA32, hBoxA, hSurfA, hcA'⟩,
        sep_iff.mpr ⟨m1b, m1r, hd1b, hu1b, ⟨padB, hLB32, hRB32, hBoxB, hSurfB, hcB'⟩, hR'⟩⟩
    have hViewIt : ((cell64 viewPtr pa ⋆ cell64 (viewPtr + 8#64) pb ⋆
        cell64 (viewPtr + 16#64) sa ⋆ cell64 (viewPtr + 24#64) sb ⋆
        cell64 (viewPtr + 32#64) (BitVec.ofNat 64 nodesA.length) ⋆
        cell64 (viewPtr + 40#64) (BitVec.ofNat 64 nodesB.length) ⋆
        BvhNodeArrayAt pa surfsA nodesA ⋆ BvhNodeArrayAt pb surfsB nodesB ⋆
        SurfProxyArrayAt sa surfsA ⋆ SurfProxyArrayAt sb surfsB) ⋆
      ((cell (t := i32) itPtr (BitVec.ofNat 32 it.nodeA) ⋆
        cell (t := i32) (itPtr + 4#64) (BitVec.ofNat 32 it.nodeB) ⋆
        cell (t := i32) (itPtr + 8#64) it.reason ⋆
        cell (t := i32) (itPtr + 12#64) it.meta32 ⋆
        cell64 (itPtr + 16#64) it.sepNx ⋆
        cell64 (itPtr + 24#64) it.sepNy ⋆
        cell64 (itPtr + 32#64) it.sepNz) ⋆
      (Fb64ArraySlot scrPtr 10 ⋆ R))) m' := by
      rw [hsplitA, hsplitB]; dsimp [RestCore] at hJoin; fperm hJoin
    rcases sep_iff.mp hViewIt with ⟨mv, mr, hdv, huv, hvv, hmr⟩
    rcases sep_iff.mp hmr with ⟨mi, msr, hdi, hui, hii, hmsr⟩
    have hFin : (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
        (DisjointItemAt itPtr it ⋆ (Fb64ArraySlot scrPtr 10 ⋆ R))) m' :=
      sep_iff.mpr ⟨mv, mr, hdv, huv, ⟨pa, pb, sa, sb, hA56, hB56, hSA56, hSB56, hvv⟩,
        sep_iff.mpr ⟨mi, msr, hdi, hui, ⟨hNa32, hNb32, hii⟩, hmsr⟩⟩
    fperm hFin

private theorem unpack_disjoint_item_mem
    {viewPtr itPtr scrPtr : BitVec 64}
    {nodesA nodesB : List BvhNodeModel} {surfsA surfsB : List (Pt3 → CReal)}
    {it : DisjointItemModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
      DisjointItemAt itPtr it ⋆ Fb64ArraySlot scrPtr 10 ⋆ R) m) :
    ∃ (pa pb sa sb : BitVec 64),
      nodesA.length < 2 ^ 56 ∧ nodesB.length < 2 ^ 56 ∧
      surfsA.length < 2 ^ 56 ∧ surfsB.length < 2 ^ 56 ∧
      it.nodeA < 2 ^ 32 ∧ it.nodeB < 2 ^ 32 ∧
      (cell64 viewPtr pa ⋆ cell64 (viewPtr + 8#64) pb ⋆
       cell64 (viewPtr + 16#64) sa ⋆ cell64 (viewPtr + 24#64) sb ⋆
       cell64 (viewPtr + 32#64) (BitVec.ofNat 64 nodesA.length) ⋆
       cell64 (viewPtr + 40#64) (BitVec.ofNat 64 nodesB.length) ⋆
       BvhNodeArrayAt pa surfsA nodesA ⋆ BvhNodeArrayAt pb surfsB nodesB ⋆
       SurfProxyArrayAt sa surfsA ⋆ SurfProxyArrayAt sb surfsB ⋆
       cell (t := i32) itPtr (BitVec.ofNat 32 it.nodeA) ⋆
       cell (t := i32) (itPtr + 4#64) (BitVec.ofNat 32 it.nodeB) ⋆
       cell (t := i32) (itPtr + 8#64) it.reason ⋆
       cell (t := i32) (itPtr + 12#64) it.meta32 ⋆
       cell64 (itPtr + 16#64) it.sepNx ⋆
       cell64 (itPtr + 24#64) it.sepNy ⋆
       cell64 (itPtr + 32#64) it.sepNz ⋆
       Fb64ArraySlot scrPtr 10 ⋆ R) m := by
  have hmR : (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
      (DisjointItemAt itPtr it ⋆ (Fb64ArraySlot scrPtr 10 ⋆ R))) m := by fperm hm
  rcases sep_iff.mp hmR with ⟨mView, mRest1, hd1, hu1, hV, hmRest1⟩
  rcases sep_iff.mp hmRest1 with ⟨mIt, mRest2, hd2, hu2, hI, hmRest2⟩
  rcases hV with ⟨pa, pb, sa, sb, hA56, hB56, hSA56, hSB56, hView⟩
  rcases hI with ⟨hNa32, hNb32, hIt⟩
  refine ⟨pa, pb, sa, sb, hA56, hB56, hSA56, hSB56, hNa32, hNb32, ?_⟩
  have hmRaw : ((cell64 viewPtr pa ⋆ cell64 (viewPtr + 8#64) pb ⋆
      cell64 (viewPtr + 16#64) sa ⋆ cell64 (viewPtr + 24#64) sb ⋆
      cell64 (viewPtr + 32#64) (BitVec.ofNat 64 nodesA.length) ⋆
      cell64 (viewPtr + 40#64) (BitVec.ofNat 64 nodesB.length) ⋆
      BvhNodeArrayAt pa surfsA nodesA ⋆ BvhNodeArrayAt pb surfsB nodesB ⋆
      SurfProxyArrayAt sa surfsA ⋆ SurfProxyArrayAt sb surfsB) ⋆
    ((cell (t := i32) itPtr (BitVec.ofNat 32 it.nodeA) ⋆
      cell (t := i32) (itPtr + 4#64) (BitVec.ofNat 32 it.nodeB) ⋆
      cell (t := i32) (itPtr + 8#64) it.reason ⋆
      cell (t := i32) (itPtr + 12#64) it.meta32 ⋆
      cell64 (itPtr + 16#64) it.sepNx ⋆
      cell64 (itPtr + 24#64) it.sepNy ⋆
      cell64 (itPtr + 32#64) it.sepNz) ⋆
    (Fb64ArraySlot scrPtr 10 ⋆ R))) m :=
    sep_iff.mpr ⟨mView, mRest1, hd1, hu1, hView, sep_iff.mpr ⟨mIt, mRest2, hd2, hu2, hIt, hmRest2⟩⟩
  fperm hmRaw

set_option maxHeartbeats 800000 in
public theorem brep_check_disjoint_item_wp (Γ : Env)
    (hBox : Γ.Has "brep_ivbox3_overlaps" brepIvBox3OverlapsSpec)
    (hImp : Γ.Has "brep_fb64_implicit_disjoint" brepFb64ImplicitDisjointSpec) :
    ∀ xs m Q X, brepCheckDisjointItemSpec xs m Q X →
      Func.wp Γ brep_check_disjoint_item.body xs m Q X := by
  dsimp [brep_check_disjoint_item]
  rintro ⟨viewPtr, itPtr, nSurfsA, nSurfsB, scrPtr, ⟨⟩⟩ m Q X
    ⟨nodesA, nodesB, surfsA, surfsB, it, R, hSA, hSB, hm, hQ⟩
  unfold Func.wp brep_check_disjoint_item_body
  rcases unpack_disjoint_item_mem hm with
    ⟨pa, pb, sa, sb, hA56, hB56, hSA56, hSB56, hNa32, hNb32, hmRaw⟩
  have hptrA : pa + BitVec.zeroExtend 64 (BitVec.ofNat 32 it.nodeA) * (64 : BitVec 64) =
      pa + BitVec.ofNat 64 (64 * it.nodeA) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, bv32_zext64_toNat _ hNa32]; c0_grind
  have hptrB : pb + BitVec.zeroExtend 64 (BitVec.ofNat 32 it.nodeB) * (64 : BitVec 64) =
      pb + BitVec.ofNat 64 (64 * it.nodeB) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, bv32_zext64_toNat _ hNb32]; c0_grind
  sym =>
    fsteps_nogrp
    all_goals try (ftactic =>
      first | exact Or.inr rfl | (intro h; exact absurd h (by decide)) | exact hm)
    ftactic =>
      have hna : it.nodeA < nodesA.length := by
        have hcA : ¬ nodesA.length % 2 ^ 64 ≤ it.nodeA % 2 ^ 32 % 2 ^ 64 := by assumption
        omega
      have hnb : it.nodeB < nodesB.length := by
        have hcB : ¬ nodesB.length % 2 ^ 64 ≤ it.nodeB % 2 ^ 32 % 2 ^ 64 := by assumption
        omega
      obtain ⟨padA, padB, hLA32, hRA32, hBoxA, hSurfA, hLB32, hRB32, hBoxB, hSurfB,
        hmFlat, hPackBack⟩ :=
        bvhNode_focus_pair hA56 hB56 hSA56 hSB56 hNa32 hNb32 hna hnb hmRaw
      let nodA := nodesA[it.nodeA]'hna
      let nodB := nodesB[it.nodeB]'hnb
      let pA := pa + BitVec.ofNat 64 (64 * it.nodeA)
      let pB := pb + BitVec.ofNat 64 (64 * it.nodeB)
      let RestBox : Mem 64 → Prop :=
        cell (t := i32) (pA + 48#64) (BitVec.ofNat 32 nodA.leftOrFirst) ⋆
        cell (t := i32) (pA + 52#64) (BitVec.ofNat 32 nodA.rightOrCnt) ⋆
        cell (t := i32) (pA + 56#64) nodA.flags ⋆ cell (t := i32) (pA + 60#64) padA ⋆
        cell (t := i32) (pB + 48#64) (BitVec.ofNat 32 nodB.leftOrFirst) ⋆
        cell (t := i32) (pB + 52#64) (BitVec.ofNat 32 nodB.rightOrCnt) ⋆
        cell (t := i32) (pB + 56#64) nodB.flags ⋆ cell (t := i32) (pB + 60#64) padB ⋆
        SurfProxyArrayAt sa surfsA ⋆ SurfProxyArrayAt sb surfsB ⋆
        Fb64ArraySlot scrPtr 10 ⋆
        (BvhNodeArrayAt pa surfsA (nodesA.take it.nodeA) ⋆
         BvhNodeArrayAt (pa + BitVec.ofNat 64 (64 * (it.nodeA + 1))) surfsA
           (nodesA.drop (it.nodeA + 1)) ⋆
         BvhNodeArrayAt pb surfsB (nodesB.take it.nodeB) ⋆
         BvhNodeArrayAt (pb + BitVec.ofNat 64 (64 * (it.nodeB + 1))) surfsB
           (nodesB.drop (it.nodeB + 1)) ⋆
         cell64 viewPtr pa ⋆ cell64 (viewPtr + 8#64) pb ⋆
         cell64 (viewPtr + 16#64) sa ⋆ cell64 (viewPtr + 24#64) sb ⋆
         cell64 (viewPtr + 32#64) (BitVec.ofNat 64 nodesA.length) ⋆
         cell64 (viewPtr + 40#64) (BitVec.ofNat 64 nodesB.length) ⋆
         cell (t := i32) itPtr (BitVec.ofNat 32 it.nodeA) ⋆
         cell (t := i32) (itPtr + 4#64) (BitVec.ofNat 32 it.nodeB) ⋆
         cell (t := i32) (itPtr + 8#64) it.reason ⋆
         cell (t := i32) (itPtr + 12#64) it.meta32 ⋆
         cell64 (itPtr + 16#64) it.sepNx ⋆ cell64 (itPtr + 24#64) it.sepNy ⋆
         cell64 (itPtr + 32#64) it.sepNz ⋆ R)
      have hmPair : (IvBox3RawAt pA nodA.bbox ⋆ (IvBox3RawAt pB nodB.bbox ⋆ RestBox)) m := by
        dsimp [RestBox]; fperm hmFlat
      have ⟨⟨lAx0, lAx1, lAy0, lAy1, lAz0, lAz1⟩, ⟨lBx0, lBx1, lBy0, lBy1, lBz0, lBz1⟩⟩ :=
        ivBox3RawAt_loads_pair hmPair
      have hQ6 : Q (6#64, ()) m :=
        hQ 6#64 m (Or.inr rfl) (fun h => absurd h (by decide)) hm
      have hSaved : True → _ := fun _ => And.intro hm (And.intro hmFlat hPackBack)
      clear hm hmRaw hmFlat hmPair hPackBack RestBox
      rw [hptrA, hptrB]
      apply wp_load64 lAx0; sym => fsteps_nogrp; ftactic =>
      apply wp_load64 lAx1
      sym =>
        fsteps_nogrp
        all_goals try (ftactic => exact hQ6)
        ftactic =>
      have ⟨hAx0, hAx1, hAxLe⟩ := axis_wf_of_guards nodA.bbox.xmin_k nodA.bbox.xmax_k
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      apply wp_load64 lAy0; sym => fsteps_nogrp; ftactic =>
      apply wp_load64 lAy1
      sym =>
        fsteps_nogrp
        all_goals try (ftactic => exact hQ6)
        ftactic =>
      have ⟨hAy0, hAy1, hAyLe⟩ := axis_wf_of_guards nodA.bbox.ymin_k nodA.bbox.ymax_k
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      apply wp_load64 lAz0; sym => fsteps_nogrp; ftactic =>
      apply wp_load64 lAz1
      sym =>
        fsteps_nogrp
        all_goals try (ftactic => exact hQ6)
        ftactic =>
      have ⟨hAz0, hAz1, hAzLe⟩ := axis_wf_of_guards nodA.bbox.zmin_k nodA.bbox.zmax_k
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      apply wp_load64 lBx0; sym => fsteps_nogrp; ftactic =>
      apply wp_load64 lBx1
      sym =>
        fsteps_nogrp
        all_goals try (ftactic => exact hQ6)
        ftactic =>
      have ⟨hBx0, hBx1, hBxLe⟩ := axis_wf_of_guards nodB.bbox.xmin_k nodB.bbox.xmax_k
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      apply wp_load64 lBy0; sym => fsteps_nogrp; ftactic =>
      apply wp_load64 lBy1
      sym =>
        fsteps_nogrp
        all_goals try (ftactic => exact hQ6)
        ftactic =>
      have ⟨hBy0, hBy1, hByLe⟩ := axis_wf_of_guards nodB.bbox.ymin_k nodB.bbox.ymax_k
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      apply wp_load64 lBz0; sym => fsteps_nogrp; ftactic =>
      apply wp_load64 lBz1
      sym =>
        fsteps_nogrp
        all_goals try (ftactic => exact hQ6)
        ftactic =>
      have ⟨hBz0, hBz1, hBzLe⟩ := axis_wf_of_guards nodB.bbox.zmin_k nodB.bbox.zmax_k
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      have hWfA : nodA.bbox.Wf := ⟨hAx0, hAx1, hAy0, hAy1, hAz0, hAz1, hAxLe, hAyLe, hAzLe⟩
      have hWfB : nodB.bbox.Wf := ⟨hBx0, hBx1, hBy0, hBy1, hBz0, hBz1, hBxLe, hByLe, hBzLe⟩
      obtain ⟨hm, hmFlat, hPackBack⟩ := hSaved trivial
      sym =>
        fsteps_nogrp
        all_goals try (ftactic => exact hQ6)
        · ftactic =>
            -- reason == BREP_PRUNE_AABB (1)
            let RestBoxes : Mem 64 → Prop :=
              cell (t := i32) (pA + 48#64) (BitVec.ofNat 32 nodA.leftOrFirst) ⋆
              cell (t := i32) (pA + 52#64) (BitVec.ofNat 32 nodA.rightOrCnt) ⋆
              cell (t := i32) (pA + 56#64) nodA.flags ⋆ cell (t := i32) (pA + 60#64) padA ⋆
              cell (t := i32) (pB + 48#64) (BitVec.ofNat 32 nodB.leftOrFirst) ⋆
              cell (t := i32) (pB + 52#64) (BitVec.ofNat 32 nodB.rightOrCnt) ⋆
              cell (t := i32) (pB + 56#64) nodB.flags ⋆ cell (t := i32) (pB + 60#64) padB ⋆
              SurfProxyArrayAt sa surfsA ⋆ SurfProxyArrayAt sb surfsB ⋆
              Fb64ArraySlot scrPtr 10 ⋆
              (BvhNodeArrayAt pa surfsA (nodesA.take it.nodeA) ⋆
               BvhNodeArrayAt (pa + BitVec.ofNat 64 (64 * (it.nodeA + 1))) surfsA
                 (nodesA.drop (it.nodeA + 1)) ⋆
               BvhNodeArrayAt pb surfsB (nodesB.take it.nodeB) ⋆
               BvhNodeArrayAt (pb + BitVec.ofNat 64 (64 * (it.nodeB + 1))) surfsB
                 (nodesB.drop (it.nodeB + 1)) ⋆
               cell64 viewPtr pa ⋆ cell64 (viewPtr + 8#64) pb ⋆
               cell64 (viewPtr + 16#64) sa ⋆ cell64 (viewPtr + 24#64) sb ⋆
               cell64 (viewPtr + 32#64) (BitVec.ofNat 64 nodesA.length) ⋆
               cell64 (viewPtr + 40#64) (BitVec.ofNat 64 nodesB.length) ⋆
               cell (t := i32) itPtr (BitVec.ofNat 32 it.nodeA) ⋆
               cell (t := i32) (itPtr + 4#64) (BitVec.ofNat 32 it.nodeB) ⋆
               cell (t := i32) (itPtr + 8#64) it.reason ⋆
               cell (t := i32) (itPtr + 12#64) it.meta32 ⋆
               cell64 (itPtr + 16#64) it.sepNx ⋆ cell64 (itPtr + 24#64) it.sepNy ⋆
               cell64 (itPtr + 32#64) it.sepNz ⋆ R)
            have hmBoxes : (IvBox3At pA nodA.bbox ⋆ IvBox3At pB nodB.bbox ⋆ RestBoxes) m := by
              have h1 : (IvBox3RawAt pA nodA.bbox ⋆ (IvBox3RawAt pB nodB.bbox ⋆ RestBoxes)) m := by
                dsimp [RestBoxes]; fperm hmFlat
              have h2 := ivBox3At_of_raw hWfA h1
              have h3 : (IvBox3RawAt pB nodB.bbox ⋆ (IvBox3At pA nodA.bbox ⋆ RestBoxes)) m := by
                fperm h2
              have h4 := ivBox3At_of_raw hWfB h3
              fperm h4
            apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val]
            refine ⟨nodA.bbox, nodB.bbox, RestBoxes, hmBoxes, ?_⟩
            intro rc _ hDisjBox
            sym =>
              fsteps_nogrp
              all_goals try (ftactic => exact hQ6)
              ftactic =>
                have hrc0 : rc = 0#64 := by assumption
                exact hQ 1#64 m (Or.inl rfl)
                  (fun _ => ⟨hna, hnb, hWfA, hWfB, fun pt hA hB =>
                    hDisjBox hrc0 pt (hBoxA pt hA) (hBoxB pt hB)⟩) hm
        · ftactic =>
            -- reason == BREP_PRUNE_IMPLICIT_A (3)
            have hLeafA : (nodA.flags &&& 1#32) ≠ 0#32 := by assumption
            have hCntA1 : nodA.rightOrCnt = 1 := by
              have hce : BitVec.ofNat 32 nodA.rightOrCnt = 1#32 := by assumption
              have h1 := congrArg BitVec.toNat hce
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRA32] at h1; exact h1
            have hsaLt : nodA.leftOrFirst < surfsA.length := by
              have hge : ¬ nSurfsA.toNat ≤ nodA.leftOrFirst % 2 ^ 32 % 2 ^ 64 := by assumption
              have hLA' : nodA.leftOrFirst < 2 ^ 32 := hLA32
              rw [Nat.mod_eq_of_lt hLA', Nat.mod_eq_of_lt (by omega), ← hSA] at hge; omega
            have hsplitSA := surfProxyArrayAt_split (p := sa) surfsA nodA.leftOrFirst hsaLt
            have hptrSA : sa + BitVec.zeroExtend 64
                (BitVec.ofNat 32 nodA.leftOrFirst) * (224 : BitVec 64) =
                sa + BitVec.ofNat 64 (224 * nodA.leftOrFirst) := by
              congr 1; apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, bv32_zext64_toNat _ hLA32]; c0_grind
            let RestImpA : Mem 64 → Prop :=
              SurfProxyArrayAt sa (surfsA.take nodA.leftOrFirst) ⋆
              SurfProxyArrayAt (sa + BitVec.ofNat 64 (224 * (nodA.leftOrFirst + 1)))
                (surfsA.drop (nodA.leftOrFirst + 1)) ⋆
              IvBox3RawAt pA nodA.bbox ⋆
              cell (t := i32) (pA + 48#64) (BitVec.ofNat 32 nodA.leftOrFirst) ⋆
              cell (t := i32) (pA + 52#64) (BitVec.ofNat 32 nodA.rightOrCnt) ⋆
              cell (t := i32) (pA + 56#64) nodA.flags ⋆ cell (t := i32) (pA + 60#64) padA ⋆
              cell (t := i32) (pB + 48#64) (BitVec.ofNat 32 nodB.leftOrFirst) ⋆
              cell (t := i32) (pB + 52#64) (BitVec.ofNat 32 nodB.rightOrCnt) ⋆
              cell (t := i32) (pB + 56#64) nodB.flags ⋆ cell (t := i32) (pB + 60#64) padB ⋆
              SurfProxyArrayAt sb surfsB ⋆
              (BvhNodeArrayAt pa surfsA (nodesA.take it.nodeA) ⋆
               BvhNodeArrayAt (pa + BitVec.ofNat 64 (64 * (it.nodeA + 1))) surfsA
                 (nodesA.drop (it.nodeA + 1)) ⋆
               BvhNodeArrayAt pb surfsB (nodesB.take it.nodeB) ⋆
               BvhNodeArrayAt (pb + BitVec.ofNat 64 (64 * (it.nodeB + 1))) surfsB
                 (nodesB.drop (it.nodeB + 1)) ⋆
               cell64 viewPtr pa ⋆ cell64 (viewPtr + 8#64) pb ⋆
               cell64 (viewPtr + 16#64) sa ⋆ cell64 (viewPtr + 24#64) sb ⋆
               cell64 (viewPtr + 32#64) (BitVec.ofNat 64 nodesA.length) ⋆
               cell64 (viewPtr + 40#64) (BitVec.ofNat 64 nodesB.length) ⋆
               cell (t := i32) itPtr (BitVec.ofNat 32 it.nodeA) ⋆
               cell (t := i32) (itPtr + 4#64) (BitVec.ofNat 32 it.nodeB) ⋆
               cell (t := i32) (itPtr + 8#64) it.reason ⋆
               cell (t := i32) (itPtr + 12#64) it.meta32 ⋆
               cell64 (itPtr + 16#64) it.sepNx ⋆ cell64 (itPtr + 24#64) it.sepNy ⋆
               cell64 (itPtr + 32#64) it.sepNz ⋆ R)
            have hmImpA : (SurfProxyAt (sa + BitVec.ofNat 64 (224 * nodA.leftOrFirst))
                (surfsA[nodA.leftOrFirst]'hsaLt) ⋆
                IvBox3At pB nodB.bbox ⋆ Fb64ArraySlot scrPtr 10 ⋆ RestImpA) m := by
              rw [hsplitSA] at hmFlat
              have h1 : (IvBox3RawAt pB nodB.bbox ⋆
                  (SurfProxyAt (sa + BitVec.ofNat 64 (224 * nodA.leftOrFirst))
                    (surfsA[nodA.leftOrFirst]'hsaLt) ⋆ Fb64ArraySlot scrPtr 10 ⋆ RestImpA)) m := by
                dsimp [RestImpA]; fperm hmFlat
              have h2 := ivBox3At_of_raw hWfB h1; fperm h2
            apply wp_call_of_spec; apply hImp; dsimp only [vals, Arg.val]
            rw [hptrSA]
            refine ⟨surfsA[nodA.leftOrFirst]'hsaLt, nodB.bbox, RestImpA, hmImpA, ?_⟩
            intro rc m2 hrc hNonZero hm2
            have hm2Back : (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
                DisjointItemAt itPtr it ⋆ Fb64ArraySlot scrPtr 10 ⋆ R) m2 := by
              apply hPackBack; rw [hsplitSA]
              have h1 : (IvBox3At pB nodB.bbox ⋆
                  (SurfProxyAt (sa + BitVec.ofNat 64 (224 * nodA.leftOrFirst))
                    (surfsA[nodA.leftOrFirst]'hsaLt) ⋆ Fb64ArraySlot scrPtr 10 ⋆ RestImpA)) m2 := by
                fperm hm2
              have h2 := ivBox3RawAt_of_at h1; dsimp [RestImpA] at h2; fperm h2
            rcases hrc with rfl | rfl
            · sym =>
                fsteps_nogrp
                ftactic =>
                  exact hQ 6#64 m2 (Or.inr rfl) (fun h => absurd h (by decide)) hm2Back
            · sym =>
                fsteps_nogrp
                ftactic =>
                  refine hQ 1#64 m2 (Or.inl rfl) (fun _ => ?_) hm2Back
                  refine ⟨hna, hnb, hWfA, hWfB, fun pt hA hB => ?_⟩
                  have hEq0 := hSurfA hLeafA hCntA1 hsaLt pt hA
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsaLt] at hEq0
                  exact hNonZero rfl pt (hBoxB pt hB) hEq0
        · ftactic =>
            -- reason == BREP_PRUNE_IMPLICIT_B (4)
            have hLeafB : (nodB.flags &&& 1#32) ≠ 0#32 := by assumption
            have hCntB1 : nodB.rightOrCnt = 1 := by
              have hce : BitVec.ofNat 32 nodB.rightOrCnt = 1#32 := by assumption
              have h1 := congrArg BitVec.toNat hce
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRB32] at h1; exact h1
            have hsbLt : nodB.leftOrFirst < surfsB.length := by
              have hge : ¬ nSurfsB.toNat ≤ nodB.leftOrFirst % 2 ^ 32 % 2 ^ 64 := by assumption
              have hLB' : nodB.leftOrFirst < 2 ^ 32 := hLB32
              rw [Nat.mod_eq_of_lt hLB', Nat.mod_eq_of_lt (by omega), ← hSB] at hge; omega
            have hsplitSB := surfProxyArrayAt_split (p := sb) surfsB nodB.leftOrFirst hsbLt
            have hptrSB : sb + BitVec.zeroExtend 64
                (BitVec.ofNat 32 nodB.leftOrFirst) * (224 : BitVec 64) =
                sb + BitVec.ofNat 64 (224 * nodB.leftOrFirst) := by
              congr 1; apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, bv32_zext64_toNat _ hLB32]; c0_grind
            let RestImpB : Mem 64 → Prop :=
              SurfProxyArrayAt sb (surfsB.take nodB.leftOrFirst) ⋆
              SurfProxyArrayAt (sb + BitVec.ofNat 64 (224 * (nodB.leftOrFirst + 1)))
                (surfsB.drop (nodB.leftOrFirst + 1)) ⋆
              IvBox3RawAt pB nodB.bbox ⋆
              cell (t := i32) (pA + 48#64) (BitVec.ofNat 32 nodA.leftOrFirst) ⋆
              cell (t := i32) (pA + 52#64) (BitVec.ofNat 32 nodA.rightOrCnt) ⋆
              cell (t := i32) (pA + 56#64) nodA.flags ⋆ cell (t := i32) (pA + 60#64) padA ⋆
              cell (t := i32) (pB + 48#64) (BitVec.ofNat 32 nodB.leftOrFirst) ⋆
              cell (t := i32) (pB + 52#64) (BitVec.ofNat 32 nodB.rightOrCnt) ⋆
              cell (t := i32) (pB + 56#64) nodB.flags ⋆ cell (t := i32) (pB + 60#64) padB ⋆
              SurfProxyArrayAt sa surfsA ⋆
              (BvhNodeArrayAt pa surfsA (nodesA.take it.nodeA) ⋆
               BvhNodeArrayAt (pa + BitVec.ofNat 64 (64 * (it.nodeA + 1))) surfsA
                 (nodesA.drop (it.nodeA + 1)) ⋆
               BvhNodeArrayAt pb surfsB (nodesB.take it.nodeB) ⋆
               BvhNodeArrayAt (pb + BitVec.ofNat 64 (64 * (it.nodeB + 1))) surfsB
                 (nodesB.drop (it.nodeB + 1)) ⋆
               cell64 viewPtr pa ⋆ cell64 (viewPtr + 8#64) pb ⋆
               cell64 (viewPtr + 16#64) sa ⋆ cell64 (viewPtr + 24#64) sb ⋆
               cell64 (viewPtr + 32#64) (BitVec.ofNat 64 nodesA.length) ⋆
               cell64 (viewPtr + 40#64) (BitVec.ofNat 64 nodesB.length) ⋆
               cell (t := i32) itPtr (BitVec.ofNat 32 it.nodeA) ⋆
               cell (t := i32) (itPtr + 4#64) (BitVec.ofNat 32 it.nodeB) ⋆
               cell (t := i32) (itPtr + 8#64) it.reason ⋆
               cell (t := i32) (itPtr + 12#64) it.meta32 ⋆
               cell64 (itPtr + 16#64) it.sepNx ⋆ cell64 (itPtr + 24#64) it.sepNy ⋆
               cell64 (itPtr + 32#64) it.sepNz ⋆ R)
            have hmImpB : (SurfProxyAt (sb + BitVec.ofNat 64 (224 * nodB.leftOrFirst))
                (surfsB[nodB.leftOrFirst]'hsbLt) ⋆
                IvBox3At pA nodA.bbox ⋆ Fb64ArraySlot scrPtr 10 ⋆ RestImpB) m := by
              rw [hsplitSB] at hmFlat
              have h1 : (IvBox3RawAt pA nodA.bbox ⋆
                  (SurfProxyAt (sb + BitVec.ofNat 64 (224 * nodB.leftOrFirst))
                    (surfsB[nodB.leftOrFirst]'hsbLt) ⋆ Fb64ArraySlot scrPtr 10 ⋆ RestImpB)) m := by
                dsimp [RestImpB]; fperm hmFlat
              have h2 := ivBox3At_of_raw hWfA h1; fperm h2
            apply wp_call_of_spec; apply hImp; dsimp only [vals, Arg.val]
            rw [hptrSB]
            refine ⟨surfsB[nodB.leftOrFirst]'hsbLt, nodA.bbox, RestImpB, hmImpB, ?_⟩
            intro rc m2 hrc hNonZero hm2
            have hm2Back : (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
                DisjointItemAt itPtr it ⋆ Fb64ArraySlot scrPtr 10 ⋆ R) m2 := by
              apply hPackBack; rw [hsplitSB]
              have h1 : (IvBox3At pA nodA.bbox ⋆
                  (SurfProxyAt (sb + BitVec.ofNat 64 (224 * nodB.leftOrFirst))
                    (surfsB[nodB.leftOrFirst]'hsbLt) ⋆ Fb64ArraySlot scrPtr 10 ⋆ RestImpB)) m2 := by
                fperm hm2
              have h2 := ivBox3RawAt_of_at h1; dsimp [RestImpB] at h2; fperm h2
            rcases hrc with rfl | rfl
            · sym =>
                fsteps_nogrp
                ftactic =>
                  exact hQ 6#64 m2 (Or.inr rfl) (fun h => absurd h (by decide)) hm2Back
            · sym =>
                fsteps_nogrp
                ftactic =>
                  refine hQ 1#64 m2 (Or.inl rfl) (fun _ => ?_) hm2Back
                  refine ⟨hna, hnb, hWfA, hWfB, fun pt hA hB => ?_⟩
                  have hEq0 := hSurfB hLeafB hCntB1 hsbLt pt hB
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsbLt] at hEq0
                  exact hNonZero rfl pt (hBoxA pt hA) hEq0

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
  sym =>
    fsteps_nogrp
    all_goals try (ftactic =>
      first | exact Or.inr rfl | (intro h; exact absurd h (by decide)) | exact hm)
    ftactic =>
      have hNonEmpty : items ≠ [] := fun h0 => by
        subst h0
        have hc0 : BitVec.ofNat 64 ([] : List DisjointItemModel).length ≠ 0#64 := by assumption
        exact hc0 rfl
      have hPtrNe0 : itemsPtr ≠ 0#64 := by assumption
      floop_inv
        (inv := fun (i, ()) ml =>
          i.toNat ≤ items.length ∧
          (∀ (j : Nat) (hj : j < i.toNat) (hjL : j < items.length),
            let it := items[j]'hjL
            ∃ (ha : it.nodeA < nodesA.length) (hb : it.nodeB < nodesB.length),
              (nodesA[it.nodeA]'ha).bbox.Wf ∧ (nodesB[it.nodeB]'hb).bbox.Wf ∧
              SetDisjoint3 (nodesA[it.nodeA]'ha).pointSet (nodesB[it.nodeB]'hb).pointSet) ∧
          (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
           cell64 witPtr mode ⋆ cell64 (witPtr + 8#64) (BitVec.ofNat 64 items.length) ⋆
           cell64 (witPtr + 16#64) itemsPtr ⋆ cell64 (witPtr + 24#64) nRays ⋆
           cell64 (witPtr + 32#64) raysPtr ⋆ cell64 (witPtr + 40#64) mapPtr ⋆
           cell64 (witPtr + 48#64) g0 ⋆ cell64 (witPtr + 56#64) g1 ⋆
           DisjointItemArrayAt itemsPtr items ⋆ Fb64ArraySlot scrPtr 10 ⋆ R) ml)
        (μ := fun (i, ()) => items.length - i.toNat)
      · fjump
        exact ⟨Nat.zero_le _, fun j hj _ => by change j < 0 at hj; omega, hm⟩
      · rename_i J ih hiLe hOkCur hmL
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < items.length := by
                have hlt := hc
                rw [Nat.mod_eq_of_lt (by omega)] at hlt
                exact hlt
              have hsplit := disjointItemArrayAt_split (p := itemsPtr) items i.toNat hiLt
              have hptr : itemsPtr + i * (40 : BitVec 64) =
                  itemsPtr + BitVec.ofNat 64 (40 * i.toNat) := by
                congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
              have hmSplit : (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
                  DisjointItemAt (itemsPtr + i * (40 : BitVec 64)) (items[i.toNat]'hiLt) ⋆
                  Fb64ArraySlot scrPtr 10 ⋆
                  (DisjointItemArrayAt itemsPtr (items.take i.toNat) ⋆
                   DisjointItemArrayAt (itemsPtr + BitVec.ofNat 64 (40 * (i.toNat + 1)))
                     (items.drop (i.toNat + 1)) ⋆
                   cell64 witPtr mode ⋆ cell64 (witPtr + 8#64) (BitVec.ofNat 64 items.length) ⋆
                   cell64 (witPtr + 16#64) itemsPtr ⋆ cell64 (witPtr + 24#64) nRays ⋆
                   cell64 (witPtr + 32#64) raysPtr ⋆ cell64 (witPtr + 40#64) mapPtr ⋆
                   cell64 (witPtr + 48#64) g0 ⋆ cell64 (witPtr + 56#64) g1 ⋆ R)) J := by
                rw [hptr]; rw [hsplit] at hmL; fperm hmL
              apply wp_call_of_spec; apply hItem; dsimp only [vals, Arg.val]
              refine ⟨nodesA, nodesB, surfsA, surfsB, items[i.toNat]'hiLt, _, hSA, hSB,
                hmSplit, ?_⟩
              intro rc m2 hrc hDisjI hm2
              have hm2Back : (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
                  cell64 witPtr mode ⋆ cell64 (witPtr + 8#64) (BitVec.ofNat 64 items.length) ⋆
                  cell64 (witPtr + 16#64) itemsPtr ⋆ cell64 (witPtr + 24#64) nRays ⋆
                  cell64 (witPtr + 32#64) raysPtr ⋆ cell64 (witPtr + 40#64) mapPtr ⋆
                  cell64 (witPtr + 48#64) g0 ⋆ cell64 (witPtr + 56#64) g1 ⋆
                  DisjointItemArrayAt itemsPtr items ⋆ Fb64ArraySlot scrPtr 10 ⋆ R) m2 := by
                rw [hsplit]; rw [hptr] at hm2; fperm hm2
              rcases hrc with rfl | rfl
              · have hDisjI' := hDisjI rfl
                have hi1 : (i + 1).toNat = i.toNat + 1 := by
                  change (i + 1#64).toNat = i.toNat + 1
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                sym =>
                  fsteps_nogrp
                  · ftactic => rw [hi1]; omega
                  · ftactic =>
                      refine ⟨by rw [hi1]; omega, fun j hj hjL => ?_, hm2Back⟩
                      rw [hi1] at hj
                      by_cases hjEq : j = i.toNat
                      · subst hjEq; exact hDisjI'
                      · exact hOkCur j (by omega) hjL
              · sym =>
                  fsteps_nogrp
                  all_goals try (ftactic =>
                    first | exact Or.inr rfl |
                      (intro h; exact absurd h (by decide)) | exact hm2Back)
          · ftactic => exact Or.inl rfl
          · ftactic =>
              have hiEq : i.toNat = items.length := by
                have hge := hc
                rw [Nat.mod_eq_of_lt (by omega)] at hge
                omega
              intro _
              refine ⟨hNonEmpty, hPtrNe0, fun it hit => ?_⟩
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hit
              exact hOkCur j (by omega) hj
          · ftactic => exact hmL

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
      change (HalfEdgeAt p h ⋆ HalfEdgeArrayAt (p + 48#64) rest) m =
        (HalfEdgeAt p h ⋆ (emp ⋆ HalfEdgeArrayAt (p + 48#64) rest)) m
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩
  | h :: rest, i + 1, hi => by
      have ih := halfEdgeArrayAt_split (p := p + 48#64) rest i (Nat.lt_of_succ_lt_succ hi)
      funext m
      have h1 : p + 48#64 + BitVec.ofNat 64 (48 * i) = p + BitVec.ofNat 64 (48 * (i + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      have h2 : p + 48#64 + BitVec.ofNat 64 (48 * (i + 1)) =
          p + BitVec.ofNat 64 (48 * (i + 1 + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons]
      change (HalfEdgeAt p h ⋆ HalfEdgeArrayAt (p + 48#64) rest) m =
        (HalfEdgeAt (p + BitVec.ofNat 64 (48 * (i + 1))) (rest[i]'(Nat.lt_of_succ_lt_succ hi)) ⋆
         ((HalfEdgeAt p h ⋆ HalfEdgeArrayAt (p + 48#64) (rest.take i)) ⋆
          HalfEdgeArrayAt (p + BitVec.ofNat 64 (48 * (i + 1 + 1))) (rest.drop (i + 1)))) m
      rw [ih, h1, h2]
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩

private theorem halfEdgeArrayAt_loads {p : BitVec 64} {hs : List HalfEdgeRef}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (HalfEdgeArrayAt p hs ⋆ R) m) (k : BitVec 64) (hk : k.toNat < hs.length) :
    let h := hs[k.toNat]'hk
    let q := p + k * (48 : BitVec 64)
    h.srcVert < 2 ^ 32 ∧ h.dstVert < 2 ^ 32 ∧
    h.geomVertS < 2 ^ 32 ∧ h.geomVertD < 2 ^ 32 ∧
    h.topoEdge < 2 ^ 32 ∧ h.geomCurve < 2 ^ 32 ∧ h.faceIdx < 2 ^ 32 ∧
    h.twin < 2 ^ 32 ∧ h.next < 2 ^ 32 ∧ h.prev < 2 ^ 32 ∧
    loadVal m i32 q = some (BitVec.ofNat 32 h.srcVert) ∧
    loadVal m i32 (q + 4#64) = some (BitVec.ofNat 32 h.dstVert) ∧
    loadVal m i32 (q + 8#64) = some (BitVec.ofNat 32 h.geomVertS) ∧
    loadVal m i32 (q + 12#64) = some (BitVec.ofNat 32 h.geomVertD) ∧
    loadVal m i32 (q + 16#64) = some (BitVec.ofNat 32 h.topoEdge) ∧
    loadVal m i32 (q + 20#64) = some (BitVec.ofNat 32 h.geomCurve) ∧
    loadVal m i32 (q + 24#64) = some (BitVec.ofNat 32 h.faceIdx) ∧
    loadVal m i32 (q + 28#64) = some (BitVec.ofNat 32 h.twin) ∧
    loadVal m i32 (q + 32#64) = some (BitVec.ofNat 32 h.next) ∧
    loadVal m i32 (q + 36#64) = some (BitVec.ofNat 32 h.prev) ∧
    loadVal m i32 (q + 40#64) = some (if h.isPoleEdge then 1#32 else 0#32) := by
  dsimp only
  have hptr : p + k * (48 : BitVec 64) = p + BitVec.ofNat 64 (48 * k.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
  rw [hptr]
  let q := p + BitVec.ofNat 64 (48 * k.toNat)
  have hsp := halfEdgeArrayAt_split (p := p) hs k.toNat hk
  have hm1 : (HalfEdgeAt q (hs[k.toNat]'hk) ⋆
      (HalfEdgeArrayAt p (hs.take k.toNat) ⋆
       HalfEdgeArrayAt (p + BitVec.ofNat 64 (48 * (k.toNat + 1)))
         (hs.drop (k.toNat + 1)) ⋆ R)) m := by
    rw [hsp] at hm; fperm hm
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
         (hs.drop (k.toNat + 1)) ⋆ R)) m :=
    sep_iff.mpr ⟨mH, mR, hd, hu, hArr, hmR⟩
  refine ⟨hSrc, hDst, hGvs, hGvd, hTe, hGc, hFi, hTw, hNx, hPr,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 0) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 1) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 2) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 3) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 4) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 5) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 6) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 7) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 8) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 9) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 10) (by decide) (by simp) harr

private theorem euler_chi_toInt (nTv nTe nFaces nRings : BitVec 64)
    (h1 : nTv.toNat ≤ 0x0FFFFFFF) (h2 : nTe.toNat ≤ 0x0FFFFFFF)
    (h3 : nFaces.toNat ≤ 0x0FFFFFFF) (h4 : nRings.toNat ≤ 0x0FFFFFFF) :
    ((nTv - nTe) + (nFaces - nRings)).toInt =
      Int.ofNat nTv.toNat - Int.ofNat nTe.toNat +
        Int.ofNat nFaces.toNat - Int.ofNat nRings.toNat := by
  have h1i : nTv.toInt = (nTv.toNat : Int) := BitVec.toInt_eq_toNat_of_lt (by omega)
  have h2i : nTe.toInt = (nTe.toNat : Int) := BitVec.toInt_eq_toNat_of_lt (by omega)
  have h3i : nFaces.toInt = (nFaces.toNat : Int) := BitVec.toInt_eq_toNat_of_lt (by omega)
  have h4i : nRings.toInt = (nRings.toNat : Int) := BitVec.toInt_eq_toNat_of_lt (by omega)
  have hsub1 : (nTv - nTe).toInt = (nTv.toNat : Int) - (nTe.toNat : Int) := by
    rw [BitVec.toInt_sub, h1i, h2i, Int.bmod_def]
    have hq : ((nTv.toNat : Int) - (nTe.toNat : Int)) % (2 ^ 64 : Int) =
        if (nTe.toNat : Int) ≤ (nTv.toNat : Int) then (nTv.toNat : Int) - (nTe.toNat : Int)
        else (nTv.toNat : Int) - (nTe.toNat : Int) + (2 ^ 64 : Int) := by
      split <;> omega
    split <;> omega
  have hsub2 : (nFaces - nRings).toInt = (nFaces.toNat : Int) - (nRings.toNat : Int) := by
    rw [BitVec.toInt_sub, h3i, h4i, Int.bmod_def]
    split <;> omega
  rw [BitVec.toInt_add, hsub1, hsub2, Int.bmod_def]
  simp only [Int.ofNat_eq_natCast]
  split <;> omega

private theorem wp_load32 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem int_mod2_eq_zero_of_bv64_and1 (x : BitVec 64) (h : (x &&& 1#64) = 0#64) :
    x.toInt % 2 = 0 := by
  have hnat : x.toNat % 2 = 0 := by
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod] at h1
    exact h1
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> omega

private theorem bv32_ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 32 a = BitVec.ofNat 32 b ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
    exact h1
  · intro h; subst h; rfl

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

private theorem bv32_zext64_eq_iff {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = BitVec.zeroExtend 64 (BitVec.ofNat 32 b) ↔
      a = b := by
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    rw [bv32_zext64_toNat _ ha, bv32_zext64_toNat _ hb] at h1; exact h1
  · intro h; subst h; rfl

private theorem bv64_ne_zero_pos_cc {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat := by
  have : x.toNat ≠ 0 := fun h0 => h (BitVec.eq_of_toNat_eq h0)
  omega

private theorem zext32_lt_of_not_le_cc {n : Nat} {lim : BitVec 64}
    (hn : n < 2 ^ 32) (hc : ¬ lim.toNat ≤ n % 2 ^ 32 % 2 ^ 64) : n < lim.toNat := by
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)] at hc; omega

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

private theorem bv32_bool_eq_zero {b : Bool}
    (h : (if b then 1#32 else 0#32) = 0#32) : b = false := by
  cases b
  · rfl
  · exact absurd h (by decide)

private theorem bv32_bool_ne_zero {b : Bool}
    (h : (if b then 1#32 else 0#32) ≠ 0#32) : b = true := by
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
  subst hEqI hEqTw
  unfold HalfEdgeOk
  dsimp only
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
  subst hEqI
  unfold HalfEdgeOk
  dsimp only
  simp only [halfEdge_getD_eq s i hiLt, halfEdge_getD_eq s _ hNxLt, halfEdge_getD_eq s _ hPrLt]
  exact ⟨hSrcLt, hDstLt, hTeLt, hFiLt, hNxLt, hPrLt, hNxNe, hPrNe,
    hNxPrev, hPrNext, hNxSrc, hNxGvs, hNxFi,
    fun _ => hGvsEq,
    fun hf => absurd (hPoleTrue.symm.trans hf) (by decide)⟩

set_option maxHeartbeats 1200000 in
public theorem brep_check_sheet_topo_wp (Γ : Env) :
    ∀ xs m Q X, brepCheckSheetTopoSpec xs m Q X →
      Func.wp Γ brep_check_sheet_topo.body xs m Q X := by
  dsimp [brep_check_sheet_topo]
  rintro ⟨hePtr, nHe, nTv, nTe, nFaces, nRings, ⟨⟩⟩ m Q X
    ⟨s, R, hLen, hLen56, hTv, hTe, hFac, hRng, hm, hQ⟩
  unfold Func.wp brep_check_sheet_topo_body
  sym =>
    fsteps_nogrp
    all_goals try (ftactic =>
      first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
    ftactic =>
      have hHePos : 0 < s.halfEdges.length := by
        have := bv64_ne_zero_pos_cc (x := nHe) (by assumption); omega
      have hTvPos : 0 < s.numTopoVerts := by
        have := bv64_ne_zero_pos_cc (x := nTv) (by assumption); omega
      have hTePos : 0 < s.numTopoEdges := by
        have := bv64_ne_zero_pos_cc (x := nTe) (by assumption); omega
      have hFacPos : 0 < s.faces.length := by
        have := bv64_ne_zero_pos_cc (x := nFaces) (by assumption); omega
      have h536 : (536870911 : BitVec 64).toNat = 0x1FFFFFFF := rfl
      have hHeLe : s.halfEdges.length ≤ 0x1FFFFFFF := by
        have hc0 : ¬ (536870911 : BitVec 64).toNat < nHe.toNat := by assumption
        omega
      have h268 : (268435455 : BitVec 64).toNat = 268435455 := rfl
      have hTvLe : nTv.toNat ≤ 0x0FFFFFFF := by
        have hc1 : ¬ (268435455 : BitVec 64).toNat < nTv.toNat := by assumption
        omega
      have hTeLe : nTe.toNat ≤ 0x0FFFFFFF := by
        have hc2 : ¬ (268435455 : BitVec 64).toNat < nTe.toNat := by assumption
        omega
      have hFacLe : nFaces.toNat ≤ 0x0FFFFFFF := by
        have hc3 : ¬ (268435455 : BitVec 64).toNat < nFaces.toNat := by assumption
        omega
      have hRngLe : nRings.toNat ≤ 0x0FFFFFFF := by
        have hc4 : ¬ (268435455 : BitVec 64).toNat < nRings.toNat := by assumption
        omega
      have hChiEq : ((nTv - nTe) + (nFaces - nRings)).toInt = s.eulerChar := by
        unfold SheetRef.eulerChar
        rw [hTv, hTe, hFac, hRng]
        exact euler_chi_toInt nTv nTe nFaces nRings hTvLe hTeLe hFacLe hRngLe
      have hChiLe2 : s.eulerChar ≤ 2 := by
        rw [← hChiEq]
        have hslt : (BitVec.ofNat 64 2).slt ((nTv - nTe) + (nFaces - nRings)) = false := by
          assumption
        rw [BitVec.slt, decide_eq_false_iff_not] at hslt
        have h2i : (BitVec.ofNat 64 2).toInt = 2 := by decide
        omega
      have hChiEven : s.eulerChar % 2 = 0 := by
        rw [← hChiEq]
        exact int_mod2_eq_zero_of_bv64_and1 _ (by assumption)
      floop_inv
        (inv := fun (nonpole, i, ()) ml =>
          ml = m ∧ i.toNat ≤ s.halfEdges.length ∧
          nonpole.toNat =
            ((s.halfEdges.take i.toNat).filter fun h => !h.isPoleEdge).length ∧
          ∀ (j : Nat), j < i.toNat → HalfEdgeOk s j)
        (μ := fun (_, i, ()) => s.halfEdges.length - i.toNat)
      · fjump
        exact ⟨rfl, Nat.zero_le _, rfl, fun j hj => by change j < 0 at hj; omega⟩
      · rename_i ih hiLe hNpCur hOkCur
        have hNpLeI : nonpole.toNat ≤ i.toNat := by
          rw [hNpCur]
          exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; omega)
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < s.halfEdges.length := by
                have hlt : i.toNat < nHe.toNat := by assumption
                omega
              have hi1 : (i + 1).toNat = i.toNat + 1 := by
                change (i + 1#64).toNat = i.toNat + 1
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hNp1 : (nonpole + 1).toNat = nonpole.toNat + 1 := by
                change (nonpole + 1#64).toNat = nonpole.toNat + 1
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hLdi := halfEdgeArrayAt_loads hm i hiLt
              rcases hLdi with ⟨hiSrc32, hiDst32, hiGvs32, hiGvd32, hiTe32, hiGc32, hiFi32,
                hiTw32, hiNx32, hiPr32,
                hLdISrc, hLdIDst, hLdIGvs, hLdIGvd, hLdITe, hLdIGc, hLdIFi,
                hLdITw, hLdINx, hLdIPr, hLdIPole⟩
              let hi := s.halfEdges[i.toNat]'hiLt
              apply wp_load32 hLdISrc; sym => fsteps_nogrp; ftactic =>
              apply wp_load32 hLdIDst; sym => fsteps_nogrp; ftactic =>
              apply wp_load32 hLdITe; sym => fsteps_nogrp; ftactic =>
              apply wp_load32 hLdIFi
              sym =>
                fsteps_nogrp
                all_goals try (ftactic =>
                  first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                ftactic =>
              have hSrcLt : hi.srcVert < s.numTopoVerts := by
                rw [hTv]; exact zext32_lt_of_not_le_cc hiSrc32 (by assumption)
              have hDstLt : hi.dstVert < s.numTopoVerts := by
                rw [hTv]; exact zext32_lt_of_not_le_cc hiDst32 (by assumption)
              have hTeLt : hi.topoEdge < s.numTopoEdges := by
                rw [hTe]; exact zext32_lt_of_not_le_cc hiTe32 (by assumption)
              have hFiLt : hi.faceIdx < s.faces.length := by
                rw [hFac]; exact zext32_lt_of_not_le_cc hiFi32 (by assumption)
              apply wp_load32 hLdINx; sym => fsteps_nogrp; ftactic =>
              apply wp_load32 hLdIPr
              sym =>
                fsteps_nogrp
                all_goals try (ftactic =>
                  first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                ftactic =>
              have hNxLt : hi.next < s.halfEdges.length := by
                rw [hLen]; exact zext32_lt_of_not_le_cc hiNx32 (by assumption)
              have hPrLt : hi.prev < s.halfEdges.length := by
                rw [hLen]; exact zext32_lt_of_not_le_cc hiPr32 (by assumption)
              let nxtBv : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 hi.next)
              let prvBv : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 hi.prev)
              have hNxToNat : nxtBv.toNat = hi.next := bv32_zext64_toNat _ hiNx32
              have hPrToNat : prvBv.toNat = hi.prev := bv32_zext64_toNat _ hiPr32
              have hNxNe : hi.next ≠ i.toNat := by
                have hne : nxtBv ≠ i := by assumption
                intro h; apply hne; apply BitVec.eq_of_toNat_eq; rw [hNxToNat]; exact h
              have hPrNe : hi.prev ≠ i.toNat := by
                have hne : prvBv ≠ i := by assumption
                intro h; apply hne; apply BitVec.eq_of_toNat_eq; rw [hPrToNat]; exact h
              have hLdNx := halfEdgeArrayAt_loads hm nxtBv (by rw [hNxToNat]; exact hNxLt)
              have hLdPr := halfEdgeArrayAt_loads hm prvBv (by rw [hPrToNat]; exact hPrLt)
              rcases hLdNx with ⟨hNxSrc32, _, hNxGvs32, _, _, _, hNxFi32, _, _, hNxPr32,
                hLdNxSrc, _, hLdNxGvs, _, _, _, hLdNxFi, _, _, hLdNxPr, _⟩
              rcases hLdPr with ⟨_, _, _, _, _, _, _, _, hPrNx32, _,
                _, _, _, _, _, _, _, _, hLdPrNx, _, _⟩
              apply wp_load32 hLdNxPr
              sym =>
                fsteps_nogrp
                all_goals try (ftactic =>
                  first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                ftactic =>
              apply wp_load32 hLdPrNx
              sym =>
                fsteps_nogrp
                all_goals try (ftactic =>
                  first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                ftactic =>
              apply wp_load32 hLdNxSrc
              sym =>
                fsteps_nogrp
                all_goals try (ftactic =>
                  first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                ftactic =>
              apply wp_load32 hLdNxFi
              sym =>
                fsteps_nogrp
                all_goals try (ftactic =>
                  first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                ftactic =>
              apply wp_load32 hLdNxGvs; sym => fsteps_nogrp; ftactic =>
              apply wp_load32 hLdIGvd
              sym =>
                fsteps_nogrp
                all_goals try (ftactic =>
                  first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                ftactic =>
              have hNxPrevEq : (s.halfEdges[hi.next]'hNxLt).prev = i.toNat := by
                have heq : BitVec.zeroExtend 64
                    (BitVec.ofNat 32
                      (s.halfEdges[nxtBv.toNat]'(by rw [hNxToNat]; exact hNxLt)).prev) =
                    i := by assumption
                have h1 := congrArg BitVec.toNat heq
                rw [bv32_zext64_toNat _ hNxPr32] at h1; simpa [hNxToNat] using h1
              have hPrNextEq : (s.halfEdges[hi.prev]'hPrLt).next = i.toNat := by
                have heq : BitVec.zeroExtend 64
                    (BitVec.ofNat 32
                      (s.halfEdges[prvBv.toNat]'(by rw [hPrToNat]; exact hPrLt)).next) =
                    i := by assumption
                have h1 := congrArg BitVec.toNat heq
                rw [bv32_zext64_toNat _ hPrNx32] at h1; simpa [hPrToNat] using h1
              have hNxSrcEq : (s.halfEdges[hi.next]'hNxLt).srcVert = hi.dstVert := by
                have heq : BitVec.zeroExtend 64
                    (BitVec.ofNat 32
                      (s.halfEdges[nxtBv.toNat]'(by rw [hNxToNat]; exact hNxLt)).srcVert) =
                    BitVec.zeroExtend 64 (BitVec.ofNat 32 hi.dstVert) := by assumption
                simpa [hNxToNat] using (bv32_zext64_eq_iff hNxSrc32 hiDst32).mp heq
              have hNxFiEq : (s.halfEdges[hi.next]'hNxLt).faceIdx = hi.faceIdx := by
                have heq : BitVec.zeroExtend 64
                    (BitVec.ofNat 32
                      (s.halfEdges[nxtBv.toNat]'(by rw [hNxToNat]; exact hNxLt)).faceIdx) =
                    BitVec.zeroExtend 64 (BitVec.ofNat 32 hi.faceIdx) := by assumption
                simpa [hNxToNat] using (bv32_zext64_eq_iff hNxFi32 hiFi32).mp heq
              have hNxGvsEq : (s.halfEdges[hi.next]'hNxLt).geomVertS = hi.geomVertD := by
                have heq : BitVec.ofNat 32
                    (s.halfEdges[nxtBv.toNat]'(by rw [hNxToNat]; exact hNxLt)).geomVertS =
                    BitVec.ofNat 32 hi.geomVertD := by assumption
                simpa [hNxToNat] using (bv32_ofNat_eq_iff hNxGvs32 hiGvd32).mp heq
              apply wp_load32 hLdIPole
              sym =>
                fsteps_nogrp
                all_goals try (ftactic =>
                  first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                ftactic =>
              sym =>
                fsteps
                · ftactic =>
                    -- ip == 0ULL branch (non-pole)
                    have hPoleFalse : hi.isPoleEdge = false :=
                      bv32_bool_zext64_eq_zero (by assumption)
                    apply wp_load32 hLdITw
                    sym =>
                      fsteps_nogrp
                      all_goals try (ftactic =>
                        first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                      ftactic =>
                    have hTwLt : hi.twin < s.halfEdges.length := by
                      rw [hLen]; exact zext32_lt_of_not_le_cc hiTw32 (by assumption)
                    let twBv : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 hi.twin)
                    have hTwToNat : twBv.toNat = hi.twin := bv32_zext64_toNat _ hiTw32
                    have hTwNe : hi.twin ≠ i.toNat := by
                      have hne : twBv ≠ i := by assumption
                      intro h; apply hne; apply BitVec.eq_of_toNat_eq; rw [hTwToNat]; exact h
                    have hLdTw := halfEdgeArrayAt_loads hm twBv (by rw [hTwToNat]; exact hTwLt)
                    rcases hLdTw with ⟨hTwSrc32, hTwDst32, hTwGvs32, hTwGvd32, hTwTe32, hTwGc32,
                      _, hTwTw32, _, _,
                      hLdTwSrc, hLdTwDst, hLdTwGvs, hLdTwGvd, hLdTwTe, hLdTwGc,
                      _, hLdTwTw, _, _, hLdTwPole⟩
                    let tw := s.halfEdges[twBv.toNat]'(by rw [hTwToNat]; exact hTwLt)
                    apply wp_load32 hLdTwPole
                    sym =>
                      fsteps_nogrp
                      all_goals try (ftactic =>
                        first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                      ftactic =>
                    apply wp_load32 hLdTwTw
                    sym =>
                      fsteps_nogrp
                      all_goals try (ftactic =>
                        first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                      ftactic =>
                    apply wp_load32 hLdTwSrc
                    sym =>
                      fsteps_nogrp
                      all_goals try (ftactic =>
                        first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                      ftactic =>
                    apply wp_load32 hLdTwDst
                    sym =>
                      fsteps_nogrp
                      all_goals try (ftactic =>
                        first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                      ftactic =>
                    apply wp_load32 hLdTwGvs; sym => fsteps_nogrp; ftactic =>
                    apply wp_load32 hLdIGvd
                    sym =>
                      fsteps_nogrp
                      all_goals try (ftactic =>
                        first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                      ftactic =>
                    apply wp_load32 hLdTwGvd; sym => fsteps_nogrp; ftactic =>
                    apply wp_load32 hLdIGvs
                    sym =>
                      fsteps_nogrp
                      all_goals try (ftactic =>
                        first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                      ftactic =>
                    apply wp_load32 hLdTwTe
                    sym =>
                      fsteps_nogrp
                      all_goals try (ftactic =>
                        first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                      ftactic =>
                    apply wp_load32 hLdTwGc; sym => fsteps_nogrp; ftactic =>
                    apply wp_load32 hLdIGc
                    sym =>
                      fsteps_nogrp
                      all_goals try (ftactic =>
                        first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                      ftactic =>
                    have hTwPole : tw.isPoleEdge = false := bv32_bool_eq_zero (by assumption)
                    have hTwTwEq : tw.twin = i.toNat := by
                      have heq : BitVec.zeroExtend 64 (BitVec.ofNat 32 tw.twin) = i := by assumption
                      have h1 := congrArg BitVec.toNat heq
                      rw [bv32_zext64_toNat _ hTwTw32] at h1; exact h1
                    have hTwSrcEq : tw.srcVert = hi.dstVert :=
                      (bv32_zext64_eq_iff hTwSrc32 hiDst32).mp (by assumption)
                    have hTwDstEq : tw.dstVert = hi.srcVert :=
                      (bv32_zext64_eq_iff hTwDst32 hiSrc32).mp (by assumption)
                    have hTwGvsEq : tw.geomVertS = hi.geomVertD :=
                      (bv32_ofNat_eq_iff hTwGvs32 hiGvd32).mp (by assumption)
                    have hTwGvdEq : tw.geomVertD = hi.geomVertS :=
                      (bv32_ofNat_eq_iff hTwGvd32 hiGvs32).mp (by assumption)
                    have hTwTeEq : tw.topoEdge = hi.topoEdge :=
                      (bv32_zext64_eq_iff hTwTe32 hiTe32).mp (by assumption)
                    have hTwGcEq : tw.geomCurve = hi.geomCurve :=
                      (bv32_ofNat_eq_iff hTwGc32 hiGc32).mp (by assumption)
                    -- Inner scan: verify per-edge strict degree-2 manifoldness
                    let dHe : HalfEdgeRef := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, false⟩
                    floop_inv
                      (inv := fun (j, ()) ml =>
                        ml = m ∧ j.toNat ≤ s.halfEdges.length ∧
                        ∀ k : Nat, k < j.toNat → k ≠ i.toNat → k ≠ hi.twin →
                          let hk := s.halfEdges.getD k dHe
                          hk.isPoleEdge = false → hk.topoEdge ≠ hi.topoEdge)
                      (μ := fun (j, ()) => s.halfEdges.length - j.toNat)
                    · fjump
                      exact ⟨rfl, Nat.zero_le _, fun k hk => by change k < 0 at hk; omega⟩
                    · rename_i ihJ hjLe hUniqCur
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hjLt : j.toNat < s.halfEdges.length := by
                              have hlt : j.toNat < nHe.toNat := by assumption
                              omega
                            have hj1 : (j + 1).toNat = j.toNat + 1 := by
                              change (j + 1#64).toNat = j.toNat + 1
                              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by omega)]
                            have hStepJ :
                                (j.toNat ≠ i.toNat → j.toNat ≠ hi.twin →
                                  (s.halfEdges[j.toNat]'hjLt).isPoleEdge = false →
                                  (s.halfEdges[j.toNat]'hjLt).topoEdge ≠ hi.topoEdge) →
                                (m = m ∧ (j + 1).toNat ≤ s.halfEdges.length ∧
                                  ∀ k : Nat, k < (j + 1).toNat → k ≠ i.toNat → k ≠ hi.twin →
                                    let hk := s.halfEdges.getD k dHe
                                    hk.isPoleEdge = false → hk.topoEdge ≠ hi.topoEdge) := by
                              intro hCur
                              refine ⟨rfl, by rw [hj1]; omega, fun k hk hki hkt hkp => ?_⟩
                              rw [hj1] at hk
                              by_cases hkj : k = j.toNat
                              · subst hkj
                                rw [halfEdge_getD_eq s j.toNat hjLt] at hkp ⊢
                                exact hCur hki hkt hkp
                              · exact hUniqCur k (by omega) hki hkt hkp
                            sym =>
                              fsteps
                              · ftactic =>
                                  have hLdJ := halfEdgeArrayAt_loads hm j hjLt
                                  rcases hLdJ with ⟨_, _, _, _, hjTe32, _, _, _, _, _,
                                    _, _, _, _, hLdJTe, _, _, _, _, _, hLdJPole⟩
                                  apply wp_load32 hLdJPole
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        apply wp_load32 hLdJTe
                                        sym =>
                                          fsteps_nogrp
                                          all_goals try (ftactic =>
                                            first | exact Or.inr rfl
                                                  | (intro h; exact absurd h (by decide)))
                                          · ftactic => rw [hj1]; omega
                                          · ftactic =>
                                              refine hStepJ fun _ _ _ heq => ?_
                                              have hne : BitVec.zeroExtend 64 (BitVec.ofNat 32
                                                  (s.halfEdges[j.toNat]'hjLt).topoEdge) ≠
                                                  BitVec.zeroExtend 64
                                                    (BitVec.ofNat 32 hi.topoEdge) := by assumption
                                              exact hne ((bv32_zext64_eq_iff hjTe32 hiTe32).mpr heq)
                                    · ftactic => rw [hj1]; omega
                                    · ftactic =>
                                        have hjp := bv32_bool_ne_zero (by assumption)
                                        exact hStepJ fun _ _ hf =>
                                          absurd (hjp.symm.trans hf) (by decide)
                              · ftactic => rw [hj1]; omega
                              · ftactic =>
                                  have hjeq : j = twBv := by assumption
                                  exact hStepJ fun _ hnt =>
                                    absurd (by rw [← hTwToNat, ← hjeq]) hnt
                              · ftactic => rw [hj1]; omega
                              · ftactic =>
                                  have hjeq : j = i := by assumption
                                  exact hStepJ fun hni => absurd (congrArg BitVec.toNat hjeq) hni
                        · ftactic => rw [hi1]; omega
                        · ftactic =>
                            have hjEnd : j.toNat = s.halfEdges.length := by
                              have hge : ¬ j.toNat < nHe.toNat := by assumption
                              omega
                            refine ⟨rfl, by rw [hi1]; omega, ?_, fun k hk => ?_⟩
                            · rw [hi1, hNp1, filter_take_succ_len_cc _ _ _ hiLt]
                              change nonpole.toNat + 1 = _ + if !hi.isPoleEdge then 1 else 0
                              rw [hPoleFalse, hNpCur]; simp
                            · rw [hi1] at hk
                              by_cases hkEq : k = i.toNat
                              · subst hkEq
                                exact halfEdgeOk_step_nonpole hiLt hi rfl hSrcLt hDstLt hTeLt
                                  hFiLt hNxLt hPrLt hNxNe hPrNe hNxPrevEq hPrNextEq hNxSrcEq
                                  hNxGvsEq hNxFiEq hPoleFalse hTwLt hTwNe tw
                                  (by dsimp [tw]; simp [hTwToNat])
                                  hTwPole hTwTwEq hTwSrcEq hTwDstEq hTwGvsEq hTwGvdEq hTwTeEq
                                  hTwGcEq (fun k hk' => hUniqCur k (by omega))
                              · exact hOkCur k (by omega)
                · ftactic =>
                    -- ip != 0ULL branch (pole)
                    have hPoleTrue : hi.isPoleEdge = true :=
                      bv32_bool_zext64_ne_zero (by assumption)
                    apply wp_load32 hLdIGvs; sym => fsteps_nogrp; ftactic =>
                    apply wp_load32 hLdIGvd
                    sym =>
                      fsteps_nogrp
                      all_goals try (ftactic =>
                        first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                      · ftactic => rw [hi1]; omega
                      · ftactic =>
                          have hGvsEq : hi.geomVertS = hi.geomVertD :=
                            (bv32_ofNat_eq_iff hiGvs32 hiGvd32).mp (by assumption)
                          refine ⟨rfl, by rw [hi1]; omega, ?_, fun k hk => ?_⟩
                          · rw [hi1, filter_take_succ_len_cc _ _ _ hiLt]
                            change nonpole.toNat = _ + if !hi.isPoleEdge then 1 else 0
                            rw [hPoleTrue, hNpCur]; simp
                          · rw [hi1] at hk
                            by_cases hkEq : k = i.toNat
                            · subst hkEq
                              exact halfEdgeOk_step_pole hiLt hi rfl hSrcLt hDstLt hTeLt hFiLt
                                hNxLt hPrLt hNxNe hPrNe hNxPrevEq hPrNextEq hNxSrcEq hNxGvsEq
                                hNxFiEq hPoleTrue hGvsEq
                            · exact hOkCur k (by omega)
          · ftactic => exact Or.inr rfl
          · ftactic => intro h; exact absurd h (by decide)
          · ftactic => exact Or.inl rfl
          · ftactic =>
              intro _
              have hiEq : i.toNat = s.halfEdges.length := by
                have hge : ¬ i.toNat < nHe.toNat := by assumption
                omega
              have hNpEq : (s.halfEdges.filter fun h => !h.isPoleEdge).length =
                  2 * s.numTopoEdges := by
                have heq : nonpole = (2 : BitVec 64) * nTe := by assumption
                have h1 := congrArg BitVec.toNat heq
                rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl,
                  Nat.mod_eq_of_lt (by omega)] at h1
                rw [hNpCur, hiEq, List.take_length] at h1
                rw [hTe]; exact h1
              exact ⟨hHePos, hHeLe, hTvPos, hTePos, hFacPos, hNpEq,
                fun j hj => hOkCur j (by omega), hChiLe2, hChiEven⟩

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
