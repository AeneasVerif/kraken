/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Ref.AnalyticTotal
public import LeanQbe.T.Examples.BRep.Src.AnalyticTotal
public import LeanQbe.T.Examples.BRep.Spec.AnalyticTotal
public import LeanQbe.T.Examples.BRep.Proofs.AnalyticTotalMath
public import LeanQbe.T.Examples.BRep.Proofs.AnalyticTotalCoreWp
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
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
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 WP Proofs & Closed `QbeUnit` for Track `T2b` (`BRep/Proofs/AnalyticTotalWp.lean`)

Zero-Mathlib, ISA-free, `<= std3`, `0` `sorry`, `0` `maxHeartbeats` overrides:
* Proves FrameCalc V2.10 WP correctness for the remaining `8` pure-GPR functions of
  `brepAnalyticTotalMod` (`7`–`13`, `16`) and assembles the closed `SegCert`, `ModuleOk`, and
  `brepAnalyticTotalUnit : QbeUnit` (`100%` `#assert_std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Native
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.AnalyticTotal
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Array, Slot, Buffer & Pure-List Composition Helpers -/

private theorem getD_eq_getElem_at {α : Type} {xs : List α} {i : Nat} {d : α} (hi : i < xs.length) :
    xs.getD i d = xs[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private theorem ptr_stride_cons (base : BitVec 64) (s k : Nat) :
    base + BitVec.ofNat 64 s + BitVec.ofNat 64 (s * k) = base + BitVec.ofNat 64 (s * (k + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm]

private theorem ptr_stride_succ (base : BitVec 64) (s k : Nat) :
    base + BitVec.ofNat 64 (s * k) + BitVec.ofNat 64 s = base + BitVec.ofNat 64 (s * (k + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

private theorem list_take_set_eq {α : Type} (xs : List α) (i : Nat) (v : α) :
    (xs.set i v).take i = xs.take i := by
  apply List.ext_getElem (by simp); intro k hk1 _
  simp only [List.getElem_take, List.getElem_set_ne (by simp at hk1; omega : i ≠ k)]

private theorem list_drop_set_eq {α : Type} (xs : List α) (i : Nat) (v : α) :
    (xs.set i v).drop (i + 1) = xs.drop (i + 1) := by
  apply List.ext_getElem (by simp); intro k _ _
  simp only [List.getElem_drop, List.getElem_set_ne (by omega : i ≠ i + 1 + k)]

private theorem list_len_eq_eight {α : Type} {ws : List α} (h : ws.length = 8) :
    ∃ w0 w1 w2 w3 w4 w5 w6 w7, ws = [w0, w1, w2, w3, w4, w5, w6, w7] := by
  rcases ws with
    _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at h
  exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩

private theorem sheetArr_at_bv_at {p : BitVec 64} {xs : List AtotalSheetModel} {m : Mem 64}
    (hArr : AtotalSheetRoArrayAt p xs m) (k : BitVec 64) (hk : k.toNat < xs.length) :
    AtotalSheetRoAt (p + k * (32 : BitVec 64)) (xs[k.toNat]'hk) m := by
  rw [bv64_mul32_at]; exact hArr.2 k.toNat hk

private theorem branchArr_at_bv_at {p : BitVec 64} {xs : List AtotalBranchModel} {m : Mem 64}
    (hArr : AtotalBranchRoArrayAt p xs m) (k : BitVec 64) (hk : k.toNat < xs.length) :
    AtotalBranchRoAt (p + k * (32 : BitVec 64)) (xs[k.toNat]'hk) m := by
  rw [bv64_mul32_at]; exact hArr.2 k.toNat hk

private theorem atotalCadCell3At_to_ro {p : BitVec 64} {c : AtotalCadCell3Model}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AtotalCadCell3At p c ⋆ R) m) :
    AtotalCadCell3RoAt p c m := by
  obtain ⟨m1, m2, hu, hdj, ⟨hRg, hMem⟩, hR⟩ := sep_iff.mp hm
  have hFull := sep_iff.mpr ⟨m1, m2, hu, hdj, hMem, hR⟩
  rw [array32_eight_eq_at, array32_four_eq_at,
    show p + 48#64 + 4#64 = p + 52#64 from by rw [BitVec.add_assoc]; rfl,
    show p + 48#64 + 8#64 = p + 56#64 from by rw [BitVec.add_assoc]; rfl,
    show p + 48#64 + 12#64 = p + 60#64 from by rw [BitVec.add_assoc]; rfl] at hFull
  exact ⟨hRg,
    loadVal_cell32 (fperm% hFull : (cell (t := i32) p _ ⋆ _) m),
    loadVal_cell32 (fperm% hFull : (cell (t := i32) (p + 4#64) _ ⋆ _) m),
    loadVal_cell32 (fperm% hFull : (cell (t := i32) (p + 8#64) _ ⋆ _) m),
    loadVal_cell32 (fperm% hFull : (cell (t := i32) (p + 12#64) _ ⋆ _) m),
    loadVal_cell32 (fperm% hFull : (cell (t := i32) (p + 16#64) _ ⋆ _) m),
    loadVal_cell32 (fperm% hFull : (cell (t := i32) (p + 20#64) _ ⋆ _) m),
    loadVal_cell32 (fperm% hFull : (cell (t := i32) (p + 24#64) _ ⋆ _) m),
    loadVal_cell32 (fperm% hFull : (cell (t := i32) (p + 28#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hFull : (cell64 (p + 32#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hFull : (cell64 (p + 40#64) _ ⋆ _) m),
    loadVal_cell32 (fperm% hFull : (cell (t := i32) (p + 48#64) _ ⋆ _) m),
    loadVal_cell32 (fperm% hFull : (cell (t := i32) (p + 52#64) _ ⋆ _) m),
    loadVal_cell32 (fperm% hFull : (cell (t := i32) (p + 56#64) _ ⋆ _) m),
    loadVal_cell32 (fperm% hFull : (cell (t := i32) (p + 60#64) _ ⋆ _) m)⟩

private theorem gen_arr_append {α : Type} {s : Nat}
    {A : BitVec 64 → α → Mem 64 → Prop} {F : BitVec 64 → List α → Mem 64 → Prop}
    (hN : ∀ b, F b [] = emp) (hC : ∀ b x r, F b (x :: r) = (A b x ⋆ F (b + BitVec.ofNat 64 s) r))
    {base : BitVec 64} (xs ys : List α) :
    F base (xs ++ ys) = (F base xs ⋆ F (base + BitVec.ofNat 64 (s * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
      funext m; simp only [List.nil_append, hN, List.length_nil, Nat.mul_zero, BitVec.add_zero]
      exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x rest ih =>
      funext m; simp only [List.cons_append, hC, List.length_cons]
      rw [ih (base := base + BitVec.ofNat 64 s), ptr_stride_cons base s rest.length]
      exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem gen_arr_snoc {α : Type} {s : Nat}
    {A : BitVec 64 → α → Mem 64 → Prop} {F : BitVec 64 → List α → Mem 64 → Prop}
    (hN : ∀ b, F b [] = emp) (hC : ∀ b x r, F b (x :: r) = (A b x ⋆ F (b + BitVec.ofNat 64 s) r))
    {base : BitVec 64} (xs : List α) (x : α) :
    F base (xs ++ [x]) = (F base xs ⋆ A (base + BitVec.ofNat 64 (s * xs.length)) x) := by
  rw [gen_arr_append hN hC]; funext m; simp only [hC, hN]
  exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem gen_arr_focus {α : Type} {s : Nat}
    {A : BitVec 64 → α → Mem 64 → Prop} {F : BitVec 64 → List α → Mem 64 → Prop}
    (hN : ∀ b, F b [] = emp) (hC : ∀ b x r, F b (x :: r) = (A b x ⋆ F (b + BitVec.ofNat 64 s) r))
    {base : BitVec 64} {xs : List α} {i : Nat} (hi : i < xs.length) :
    F base xs = (F base (xs.take i) ⋆ A (base + BitVec.ofNat 64 (s * i)) (xs[i]'hi) ⋆
      F (base + BitVec.ofNat 64 (s * (i + 1))) (xs.drop (i + 1))) := by
  have hsp : xs = xs.take i ++ (xs[i]'hi :: xs.drop (i + 1)) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  rw [congrArg (F base) hsp, gen_arr_append hN hC, List.length_take_of_le (by omega), hC,
    ptr_stride_succ base s i]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem gen_arr_set {α : Type} {s : Nat}
    {A : BitVec 64 → α → Mem 64 → Prop} {F : BitVec 64 → List α → Mem 64 → Prop}
    (hN : ∀ b, F b [] = emp) (hC : ∀ b x r, F b (x :: r) = (A b x ⋆ F (b + BitVec.ofNat 64 s) r))
    {base : BitVec 64} {xs : List α} {i : Nat} (hi : i < xs.length) (v : α) :
    F base (xs.set i v) = (F base (xs.take i) ⋆ A (base + BitVec.ofNat 64 (s * i)) v ⋆
      F (base + BitVec.ofNat 64 (s * (i + 1))) (xs.drop (i + 1))) := by
  rw [gen_arr_focus hN hC (by simp; omega : i < (xs.set i v).length),
    list_take_set_eq, list_drop_set_eq, List.getElem_set_self]

private theorem gen_slots_add {s : Nat} {Sl : BitVec 64 → Mem 64 → Prop}
    {S : BitVec 64 → Nat → Mem 64 → Prop}
    (hZ : ∀ b, S b 0 = emp) (hS : ∀ b k, S b (k + 1) = (Sl b ⋆ S (b + BitVec.ofNat 64 s) k))
    {base : BitVec 64} (a b : Nat) :
    S base (a + b) = (S base a ⋆ S (base + BitVec.ofNat 64 (s * a)) b) := by
  induction a generalizing base with
  | zero =>
      funext m; simp only [Nat.zero_add, hZ, Nat.mul_zero, BitVec.add_zero]
      exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ k ih =>
      funext m; rw [Nat.succ_add, hS, hS, ih (base := base + BitVec.ofNat 64 s),
        ptr_stride_cons base s k]
      exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem gen_slots_uncons {s : Nat} {Sl : BitVec 64 → Mem 64 → Prop}
    {S : BitVec 64 → Nat → Mem 64 → Prop}
    (hS : ∀ b k, S b (k + 1) = (Sl b ⋆ S (b + BitVec.ofNat 64 s) k))
    {base : BitVec 64} {k cap : Nat} (hk : k < cap) :
    S (base + BitVec.ofNat 64 (s * k)) (cap - k) = (Sl (base + BitVec.ofNat 64 (s * k)) ⋆
      S (base + BitVec.ofNat 64 (s * (k + 1))) (cap - (k + 1))) := by
  rw [show cap - k = (cap - (k + 1)) + 1 by omega, hS, ptr_stride_succ base s k]

private theorem gen_arr_slots_join {α : Type} {s : Nat}
    {A : BitVec 64 → α → Mem 64 → Prop} {F : BitVec 64 → List α → Mem 64 → Prop}
    {Sl : BitVec 64 → Mem 64 → Prop} {S : BitVec 64 → Nat → Mem 64 → Prop}
    (hN : ∀ b, F b [] = emp) (hC : ∀ b x r, F b (x :: r) = (A b x ⋆ F (b + BitVec.ofNat 64 s) r))
    (hZ : ∀ b, S b 0 = emp) (hS : ∀ b k, S b (k + 1) = (Sl b ⋆ S (b + BitVec.ofNat 64 s) k))
    (hAS : ∀ b x m, A b x m → Sl b m) {base : BitVec 64} {xs : List α} {rem : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (F base xs ⋆ S (base + BitVec.ofNat 64 (s * xs.length)) rem ⋆ R) m) :
    (S base (xs.length + rem) ⋆ R) m := by
  have hTo : ∀ (b : BitVec 64) (l : List α) (m' : Mem 64), F b l m' → S b l.length m' := by
    intro b l; induction l generalizing b with
    | nil => intro _ hm; rw [hN] at hm; rw [List.length_nil, hZ]; exact hm
    | cons x r ih =>
        intro _ hm; rw [hC] at hm; rw [List.length_cons, hS]
        obtain ⟨m1, m2, hu, hdj, hx, hr⟩ := sep_iff.mp hm
        exact sep_iff.mpr ⟨m1, m2, hu, hdj, hAS b x m1 hx, ih _ _ hr⟩
  rw [gen_slots_add hZ hS]
  obtain ⟨m1, m2, hu, hdj, ha, hr⟩ := sep_iff.mp (fperm% h :
    (F base xs ⋆ (S (base + BitVec.ofNat 64 (s * xs.length)) rem ⋆ R)) m)
  have h1 := sep_iff.mpr ⟨m1, m2, hu, hdj, hTo base xs m1 ha, hr⟩; fperm h1

private theorem atotalCadCell3ArrayAt_focus {base : BitVec 64} {xs : List AtotalCadCell3Model}
    {i : Nat} (hi : i < xs.length) :
    AtotalCadCell3ArrayAt base xs = (AtotalCadCell3ArrayAt base (xs.take i) ⋆
      AtotalCadCell3At (base + BitVec.ofNat 64 (64 * i)) (xs[i]'hi) ⋆
      AtotalCadCell3ArrayAt (base + BitVec.ofNat 64 (64 * (i + 1))) (xs.drop (i + 1))) :=
  gen_arr_focus (fun _ => rfl) (fun _ _ _ => rfl) hi

private theorem atotalCadCell3ArrayAt_set {base : BitVec 64} {xs : List AtotalCadCell3Model}
    {i : Nat} (hi : i < xs.length) (v : AtotalCadCell3Model) :
    AtotalCadCell3ArrayAt base (xs.set i v) = (AtotalCadCell3ArrayAt base (xs.take i) ⋆
      AtotalCadCell3At (base + BitVec.ofNat 64 (64 * i)) v ⋆
      AtotalCadCell3ArrayAt (base + BitVec.ofNat 64 (64 * (i + 1))) (xs.drop (i + 1))) :=
  gen_arr_set (fun _ => rfl) (fun _ _ _ => rfl) hi v

private theorem atotalCadCell3ArrayAt_to_ro {base : BitVec 64} {xs : List AtotalCadCell3Model}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : xs.length < 2 ^ 57)
    (h : (AtotalCadCell3ArrayAt base xs ⋆ R) m) : AtotalCadCell3RoArrayAt base xs m :=
  ⟨hlen, fun _ hi => by
    rw [atotalCadCell3ArrayAt_focus hi] at h; exact atotalCadCell3At_to_ro (fperm% h)⟩

private theorem cell3ArrayAt_focus_kc {base idxBv : BitVec 64}
    {xs : List AtotalCadCell3Model} {idx : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hEq : idxBv.toNat = idx) (hi : idx < xs.length)
    (hm : (AtotalCadCell3ArrayAt base xs ⋆ R) m) :
    let cl := xs[idx]'hi; let p := base + idxBv * 64
    AtotalCadCell3InRange cl ∧ ∃ Frame : Mem 64 → Prop,
      (cell (t := i32) (p + 52#64) (BitVec.ofNat 32 cl.keep3d) ⋆
       cell (t := i32) (p + 56#64) (BitVec.ofNat 32 cl.inClosure) ⋆ Frame) m ∧
      ∀ (kp clV : Nat) (m' : Mem 64), kp < 2 ^ 32 → clV < 2 ^ 32 →
        (cell (t := i32) (p + 52#64) (BitVec.ofNat 32 kp) ⋆
         cell (t := i32) (p + 56#64) (BitVec.ofNat 32 clV) ⋆ Frame) m' →
        (AtotalCadCell3ArrayAt base (xs.set idx { cl with keep3d := kp, inClosure := clV }) ⋆
          R) m' := by
  let cl := xs[idx]'hi; let q := base + BitVec.ofNat 64 (64 * idx)
  rw [atotalCadCell3ArrayAt_focus hi] at hm
  obtain ⟨mA, mB, hu, hdj, ⟨hRg, hMem⟩, hRest⟩ := sep_iff.mp
    (fperm% hm : (AtotalCadCell3At q cl ⋆ _) m)
  have hP : base + idxBv * 64 = q := by rw [bv64_mul64_at, hEq]
  have ha52 : q + 48#64 + 4#64 = base + idxBv * 64 + 52#64 := by rw [hP, BitVec.add_assoc]; rfl
  have ha56 : q + 48#64 + 8#64 = base + idxBv * 64 + 56#64 := by rw [hP, BitVec.add_assoc]; rfl
  let Pre : Mem 64 → Prop := array (t := i32) q
      [ BitVec.ofNat 32 cl.cellId, BitVec.ofNat 32 cl.baseId, BitVec.ofNat 32 cl.stackPos,
        BitVec.ofNat 32 cl.isSection, BitVec.ofInt 32 cl.sigmaA, BitVec.ofInt 32 cl.sigmaB,
        BitVec.ofNat 32 cl.inA, BitVec.ofNat 32 cl.inB ] ⋆
    cell64 (q + 32#64) (BitVec.ofInt 64 cl.zLo) ⋆ cell64 (q + 40#64) (BitVec.ofInt 64 cl.zHi) ⋆
    cell (t := i32) (q + 48#64) (BitVec.ofNat 32 cl.surfId) ⋆
    cell (t := i32) (q + 48#64 + 12#64) cl.flags
  let Outer : Mem 64 → Prop := AtotalCadCell3ArrayAt base (xs.take idx) ⋆
    AtotalCadCell3ArrayAt (base + BitVec.ofNat 64 (64 * (idx + 1))) (xs.drop (idx + 1)) ⋆ R
  have hSp : (cell (t := i32) (base + idxBv * 64 + 52#64) (BitVec.ofNat 32 cl.keep3d) ⋆
      cell (t := i32) (base + idxBv * 64 + 56#64) (BitVec.ofNat 32 cl.inClosure) ⋆
      (Pre ⋆ Outer)) m := by
    rw [array32_four_eq_at, ha52, ha56] at hMem
    have hs := sep_iff.mpr ⟨mA, mB, hu, hdj, hMem, hRest⟩; fperm hs
  refine ⟨hRg, Pre ⋆ Outer, hSp, fun kp clV m' hkp hcl hM' => ?_⟩
  rw [atotalCadCell3ArrayAt_set hi]
  have hRgN : AtotalCadCell3InRange { cl with keep3d := kp, inClosure := clV } :=
    ⟨hRg.1, hRg.2.1, hRg.2.2.1, hRg.2.2.2.1, hRg.2.2.2.2.1, hRg.2.2.2.2.2.1, hRg.2.2.2.2.2.2.1,
     hRg.2.2.2.2.2.2.2.1, hRg.2.2.2.2.2.2.2.2.1, hRg.2.2.2.2.2.2.2.2.2.1,
     hRg.2.2.2.2.2.2.2.2.2.2.1, hkp, hcl⟩
  obtain ⟨ma, mb, hua, hdja, hma, hmb⟩ := sep_iff.mp (fperm% hM' :
    ((Pre ⋆ cell (t := i32) (base + idxBv * 64 + 52#64) (BitVec.ofNat 32 kp) ⋆
      cell (t := i32) (base + idxBv * 64 + 56#64) (BitVec.ofNat 32 clV)) ⋆ Outer) m')
  have hAt : AtotalCadCell3At q { cl with keep3d := kp, inClosure := clV } ma :=
    ⟨hRgN, by rw [array32_four_eq_at, ha52, ha56]; fperm hma⟩
  have hOut := sep_iff.mpr ⟨ma, mb, hua, hdja, hAt, hmb⟩; fperm hOut

private theorem cell3ArrayAt_store_keep_clos {base idxBv : BitVec 64}
    {xs : List AtotalCadCell3Model} {idx kp clV : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hEq : idxBv.toNat = idx) (hi : idx < xs.length) (hkp : kp < 2 ^ 32) (hcl : clV < 2 ^ 32)
    (hm : (AtotalCadCell3ArrayAt base xs ⋆ R) m) :
    let p := base + idxBv * 64
    let m1 := storeMem m i32 (p + 52#64) (BitVec.ofNat 32 kp)
    let m2 := storeMem m1 i32 (p + 56#64) (BitVec.ofNat 32 clV)
    storeOk m i32 (p + 52#64) ∧ storeOk m1 i32 (p + 56#64) ∧
    (AtotalCadCell3ArrayAt base (xs.set idx { xs[idx]'hi with keep3d := kp, inClosure := clV }) ⋆
      R) m2 := by
  obtain ⟨_, _, hSp, hClose⟩ := cell3ArrayAt_focus_kc hEq hi hm
  obtain ⟨hs1, h1⟩ := store_cell32 (BitVec.ofNat 32 kp)
    (fperm% hSp : (cell (t := i32) (base + idxBv * 64 + 52#64) _ ⋆ _) m)
  obtain ⟨hs2, h2⟩ := store_cell32 (BitVec.ofNat 32 clV)
    (fperm% h1 : (cell (t := i32) (base + idxBv * 64 + 56#64) _ ⋆ _) _)
  exact ⟨hs1, hs2, hClose kp clV _ hkp hcl (fperm% h2)⟩

private theorem cell3ArrayAt_store_clos1 {base idxBv : BitVec 64}
    {xs : List AtotalCadCell3Model} {idx : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hEq : idxBv.toNat = idx) (hi : idx < xs.length)
    (hm : (AtotalCadCell3ArrayAt base xs ⋆ R) m) :
    let p := base + idxBv * 64
    storeOk m i32 (p + 56#64) ∧
    (AtotalCadCell3ArrayAt base (xs.set idx { xs[idx]'hi with inClosure := 1 }) ⋆ R)
      (storeMem m i32 (p + 56#64) (1 : BitVec 32)) := by
  obtain ⟨hRg, _, hSp, hClose⟩ := cell3ArrayAt_focus_kc hEq hi hm
  obtain ⟨hs1, h1⟩ := store_cell32 (1 : BitVec 32)
    (fperm% hSp : (cell (t := i32) (base + idxBv * 64 + 56#64) _ ⋆ _) m)
  exact ⟨hs1, hClose (xs[idx]'hi).keep3d 1 _ hRg.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (fperm% h1)⟩

private theorem atotalJetSectorArrayAt_slice {base : BitVec 64} {xs : List AtotalJetSectorModel}
    {sf sd : Nat} (hrg : sf + sd ≤ xs.length) :
    AtotalJetSectorArrayAt base xs = (AtotalJetSectorArrayAt base (xs.take sf) ⋆
      AtotalJetSectorArrayAt (base + BitVec.ofNat 64 (128 * sf)) ((xs.drop sf).take sd) ⋆
      AtotalJetSectorArrayAt (base + BitVec.ofNat 64 (128 * (sf + sd))) (xs.drop (sf + sd))) := by
  have h1 : xs = xs.take sf ++ ((xs.drop sf).take sd ++ xs.drop (sf + sd)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  rw [congrArg (AtotalJetSectorArrayAt base) h1, atotalJetSectorArrayAt_append,
    atotalJetSectorArrayAt_append, List.length_take_of_le (by omega),
    List.length_take_of_le (by simp; omega)]
  have haddr : base + BitVec.ofNat 64 (128 * sf) + BitVec.ofNat 64 (128 * sd) =
      base + BitVec.ofNat 64 (128 * (sf + sd)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
  rw [haddr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem atotalBndFaceArrayAt_slots_join {base : BitVec 64} {xs : List AtotalBndFaceModel}
    {rem : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (AtotalBndFaceArrayAt base xs ⋆
      AtotalBndFaceSlots (base + BitVec.ofNat 64 (32 * xs.length)) rem ⋆ R) m) :
    (AtotalBndFaceSlots base (xs.length + rem) ⋆ R) m :=
  gen_arr_slots_join (s := 32) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ hf => ⟨_, rfl, hf.2.2.2.2.2.2.2⟩) h

private theorem buf_load_fields {outPtr ptr : BitVec 64} {cap cnt pad : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((fun m1 => cap < 2 ^ 64 ∧ cnt < 2 ^ 64 ∧ pad < 2 ^ 64 ∧
      (cell64 outPtr ptr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 cap) ⋆
       cell64 (outPtr + 16#64) (BitVec.ofNat 64 cnt) ⋆
       cell64 (outPtr + 24#64) (BitVec.ofNat 64 pad)) m1) ⋆ R) m) :
    loadVal m i64 outPtr = some ptr ∧ loadVal m i64 (outPtr + 8#64) = some (BitVec.ofNat 64 cap) ∧
    loadVal m i64 (outPtr + 16#64) = some (BitVec.ofNat 64 cnt) := by
  obtain ⟨m1, m2, hu, hdj, ⟨_, _, _, hB⟩, hR⟩ := sep_iff.mp hm
  have hSp := sep_iff.mpr ⟨m1, m2, hu, hdj, hB, hR⟩
  exact ⟨loadVal_cell64 (fperm% hSp : (cell64 outPtr _ ⋆ _) m),
         loadVal_cell64 (fperm% hSp : (cell64 (outPtr + 8#64) _ ⋆ _) m),
         loadVal_cell64 (fperm% hSp : (cell64 (outPtr + 16#64) _ ⋆ _) m)⟩

private theorem buf_store_count {outPtr ptr : BitVec 64} {cap cnt newCnt pad : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hn : newCnt < 2 ^ 64)
    (hm : ((fun m1 => cap < 2 ^ 64 ∧ cnt < 2 ^ 64 ∧ pad < 2 ^ 64 ∧
      (cell64 outPtr ptr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 cap) ⋆
       cell64 (outPtr + 16#64) (BitVec.ofNat 64 cnt) ⋆
       cell64 (outPtr + 24#64) (BitVec.ofNat 64 pad)) m1) ⋆ R) m) :
    storeOk m i64 (outPtr + 16#64) ∧ ((fun m1 => cap < 2 ^ 64 ∧ newCnt < 2 ^ 64 ∧ pad < 2 ^ 64 ∧
      (cell64 outPtr ptr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 cap) ⋆
       cell64 (outPtr + 16#64) (BitVec.ofNat 64 newCnt) ⋆
       cell64 (outPtr + 24#64) (BitVec.ofNat 64 pad)) m1) ⋆ R)
      (storeMem m i64 (outPtr + 16#64) (BitVec.ofNat 64 newCnt)) := by
  obtain ⟨m1, m2, hu, hdj, ⟨hc64, _, hp64, hB⟩, hR⟩ := sep_iff.mp hm
  obtain ⟨hs, hSt⟩ := store_cell64 (BitVec.ofNat 64 newCnt)
    (fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, hB, hR⟩) : (cell64 (outPtr + 16#64) _ ⋆ _) m)
  obtain ⟨ma, mb, hua, hdja, hma, hmb⟩ := sep_iff.mp (fperm% hSt :
    ((cell64 outPtr ptr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 cap) ⋆
      cell64 (outPtr + 16#64) (BitVec.ofNat 64 newCnt) ⋆
      cell64 (outPtr + 24#64) (BitVec.ofNat 64 pad)) ⋆ R) _)
  exact ⟨hs, sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨hc64, hn, hp64, hma⟩, hmb⟩⟩

private theorem bndBuf_load_fields {outPtr facesPtr : BitVec 64} {cap cnt pad : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AtotalBndBufAt outPtr facesPtr cap cnt pad ⋆ R) m) :
    loadVal m i64 outPtr = some facesPtr ∧
    loadVal m i64 (outPtr + 8#64) = some (BitVec.ofNat 64 cap) :=
  let h := buf_load_fields hm; ⟨h.1, h.2.1⟩

private theorem bndBuf_store_count {outPtr facesPtr : BitVec 64} {cap cnt newCnt pad : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hn : newCnt < 2 ^ 64)
    (hm : (AtotalBndBufAt outPtr facesPtr cap cnt pad ⋆ R) m) :
    storeOk m i64 (outPtr + 16#64) ∧ (AtotalBndBufAt outPtr facesPtr cap newCnt pad ⋆ R)
      (storeMem m i64 (outPtr + 16#64) (BitVec.ofNat 64 newCnt)) := buf_store_count hn hm

private theorem store_array32_eight {p : BitVec 64} {ws : List (BitVec 32)}
    (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 32) {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : ws.length = 8) (hm : (array (t := i32) p ws ⋆ R) m) :
    let m0 := storeMem m i32 p v0; let m1 := storeMem m0 i32 (p + 4#64) v1
    let m2 := storeMem m1 i32 (p + 8#64) v2; let m3 := storeMem m2 i32 (p + 12#64) v3
    let m4 := storeMem m3 i32 (p + 16#64) v4; let m5 := storeMem m4 i32 (p + 20#64) v5
    let m6 := storeMem m5 i32 (p + 24#64) v6; let m7 := storeMem m6 i32 (p + 28#64) v7
    storeOk m i32 p ∧ storeOk m0 i32 (p + 4#64) ∧ storeOk m1 i32 (p + 8#64) ∧
    storeOk m2 i32 (p + 12#64) ∧ storeOk m3 i32 (p + 16#64) ∧ storeOk m4 i32 (p + 20#64) ∧
    storeOk m5 i32 (p + 24#64) ∧ storeOk m6 i32 (p + 28#64) ∧
    (∃ P, (P ⋆ R) m0) ∧ (∃ P, (P ⋆ R) m1) ∧ (∃ P, (P ⋆ R) m2) ∧ (∃ P, (P ⋆ R) m5) ∧
    (array (t := i32) p [v0, v1, v2, v3, v4, v5, v6, v7] ⋆ R) m7 := by
  rcases list_len_eq_eight hlen with ⟨_, _, _, _, _, _, _, _, rfl⟩
  rw [array32_eight_eq_at] at hm
  obtain ⟨s0, h0⟩ := store_cell32 v0 (fperm% hm : (cell (t := i32) p _ ⋆ _) m)
  obtain ⟨s1, h1⟩ := store_cell32 v1 (fperm% h0 : (cell (t := i32) (p + 4#64) _ ⋆ _) _)
  obtain ⟨s2, h2⟩ := store_cell32 v2 (fperm% h1 : (cell (t := i32) (p + 8#64) _ ⋆ _) _)
  obtain ⟨s3, h3⟩ := store_cell32 v3 (fperm% h2 : (cell (t := i32) (p + 12#64) _ ⋆ _) _)
  obtain ⟨s4, h4⟩ := store_cell32 v4 (fperm% h3 : (cell (t := i32) (p + 16#64) _ ⋆ _) _)
  obtain ⟨s5, h5⟩ := store_cell32 v5 (fperm% h4 : (cell (t := i32) (p + 20#64) _ ⋆ _) _)
  obtain ⟨s6, h6⟩ := store_cell32 v6 (fperm% h5 : (cell (t := i32) (p + 24#64) _ ⋆ _) _)
  obtain ⟨s7, h7⟩ := store_cell32 v7 (fperm% h6 : (cell (t := i32) (p + 28#64) _ ⋆ _) _)
  refine ⟨s0, s1, s2, s3, s4, s5, s6, s7,
    ⟨_, by fperm h0⟩, ⟨_, by fperm h1⟩, ⟨_, by fperm h2⟩, ⟨_, by fperm h5⟩, ?_⟩
  rw [array32_eight_eq_at]; fperm h7

private theorem bndFaceSlot_write {facesPtr cntBv : BitVec 64} {acc : List AtotalBndFaceModel}
    {cap : Nat} (fc : AtotalBndFaceModel) {R1 R : Mem 64 → Prop} {m : Mem 64}
    (hCntEq : cntBv.toNat = acc.length) (hCntLt : acc.length < cap)
    (hRg : fc.outId < 2 ^ 32 ∧ fc.sheetId < 2 ^ 32 ∧ fc.surfId < 2 ^ 32 ∧
           fc.cellIn < 2 ^ 32 ∧ fc.cellOut < 2 ^ 32 ∧ atotalInI32Range fc.orient ∧
           fc.uvLoopId < 2 ^ 32)
    (hm : (AtotalBndFaceArrayAt facesPtr acc ⋆
      AtotalBndFaceSlots (facesPtr + BitVec.ofNat 64 (32 * acc.length))
        (cap - acc.length) ⋆ (R1 ⋆ R)) m) :
    let p := facesPtr + cntBv * 32
    let m0 := storeMem m  i32 p           (BitVec.ofNat 32 fc.outId)
    let m1 := storeMem m0 i32 (p + 4#64)  (BitVec.ofNat 32 fc.sheetId)
    let m2 := storeMem m1 i32 (p + 8#64)  (BitVec.ofNat 32 fc.surfId)
    let m3 := storeMem m2 i32 (p + 12#64) (BitVec.ofNat 32 fc.cellIn)
    let m4 := storeMem m3 i32 (p + 16#64) (BitVec.ofNat 32 fc.cellOut)
    let m5 := storeMem m4 i32 (p + 20#64) (BitVec.ofInt 32 fc.orient)
    let m6 := storeMem m5 i32 (p + 24#64) (BitVec.ofNat 32 fc.uvLoopId)
    let m7 := storeMem m6 i32 (p + 28#64) fc.flags
    storeOk m i32 p ∧ storeOk m0 i32 (p + 4#64) ∧ storeOk m1 i32 (p + 8#64) ∧
    storeOk m2 i32 (p + 12#64) ∧ storeOk m3 i32 (p + 16#64) ∧ storeOk m4 i32 (p + 20#64) ∧
    storeOk m5 i32 (p + 24#64) ∧ storeOk m6 i32 (p + 28#64) ∧
    (∃ P, (P ⋆ R) m0) ∧ (∃ P, (P ⋆ R) m1) ∧ (∃ P, (P ⋆ R) m5) ∧
    (AtotalBndFaceArrayAt facesPtr (acc ++ [fc]) ⋆
     AtotalBndFaceSlots (facesPtr + BitVec.ofNat 64 (32 * (acc.length + 1)))
       (cap - (acc.length + 1)) ⋆ (R1 ⋆ R)) m7 := by
  rw [gen_slots_uncons (s := 32) (Sl := AtotalBndFaceSlot) (S := AtotalBndFaceSlots)
    (fun _ _ => rfl) hCntLt] at hm
  obtain ⟨mS, mRest, hu, hdj, ⟨ws, hwsL, hwsA⟩, hRest⟩ := sep_iff.mp
    (fperm% hm : (AtotalBndFaceSlot (facesPtr + BitVec.ofNat 64 (32 * acc.length)) ⋆ _) m)
  have hP : facesPtr + cntBv * 32 = facesPtr + BitVec.ofNat 64 (32 * acc.length) := by
    rw [bv64_mul32_at, hCntEq]
  have hSp := sep_iff.mpr ⟨mS, mRest, hu, hdj, hwsA, hRest⟩; rw [← hP] at hSp
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, ⟨P0, h0⟩, ⟨P1, h1⟩, _, ⟨P5, h5⟩, h7⟩ :=
    store_array32_eight (BitVec.ofNat 32 fc.outId) (BitVec.ofNat 32 fc.sheetId)
      (BitVec.ofNat 32 fc.surfId) (BitVec.ofNat 32 fc.cellIn) (BitVec.ofNat 32 fc.cellOut)
      (BitVec.ofInt 32 fc.orient) (BitVec.ofNat 32 fc.uvLoopId) fc.flags hwsL hSp
  refine ⟨s0, s1, s2, s3, s4, s5, s6, s7, ⟨_, by fperm h0⟩, ⟨_, by fperm h1⟩, ⟨_, by fperm h5⟩, ?_⟩
  rw [gen_arr_snoc (s := 32) (A := AtotalBndFaceAt) (F := AtotalBndFaceArrayAt)
    (fun _ => rfl) (fun _ _ _ => rfl), ← hP]
  obtain ⟨ma, mb, hua, hdja, hma, hmb⟩ := sep_iff.mp h7
  have hAt : AtotalBndFaceAt (facesPtr + cntBv * 32) fc ma :=
    ⟨hRg.1, hRg.2.1, hRg.2.2.1, hRg.2.2.2.1, hRg.2.2.2.2.1, hRg.2.2.2.2.2.1, hRg.2.2.2.2.2.2, hma⟩
  have hOut := sep_iff.mpr ⟨ma, mb, hua, hdja, hAt, hmb⟩; fperm hOut

private theorem setWidth32_setWidth64_ofNat {n : Nat} :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 n)) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private theorem setWidth32_ofNat64 (n : Nat) :
    BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

private theorem setWidth32_eq_ofNat32 (x : BitVec 64) :
    BitVec.setWidth 32 x = BitVec.ofNat 32 x.toNat := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

private theorem ofNat64_toNat_eq (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

private theorem atotalPinchTwinArrayAt_append {base : BitVec 64}
    (xs ys : List AtotalPinchTwinModel) :
    AtotalPinchTwinArrayAt base (xs ++ ys) = (AtotalPinchTwinArrayAt base xs ⋆
      AtotalPinchTwinArrayAt (base + BitVec.ofNat 64 (32 * xs.length)) ys) :=
  gen_arr_append (s := 32) (fun _ => rfl) (fun _ _ _ => rfl) xs ys

private theorem atotalPinchTwinArrayAt_focus {base : BitVec 64} {xs : List AtotalPinchTwinModel}
    {i : Nat} (hi : i < xs.length) :
    AtotalPinchTwinArrayAt base xs = (AtotalPinchTwinArrayAt base (xs.take i) ⋆
      AtotalPinchTwinAt (base + BitVec.ofNat 64 (32 * i)) (xs[i]'hi) ⋆
      AtotalPinchTwinArrayAt (base + BitVec.ofNat 64 (32 * (i + 1))) (xs.drop (i + 1))) :=
  gen_arr_focus (s := 32) (fun _ => rfl) (fun _ _ _ => rfl) hi

private theorem atotalPinchTwinArrayAt_set {base : BitVec 64} {xs : List AtotalPinchTwinModel}
    {i : Nat} (hi : i < xs.length) (v : AtotalPinchTwinModel) :
    AtotalPinchTwinArrayAt base (xs.set i v) = (AtotalPinchTwinArrayAt base (xs.take i) ⋆
      AtotalPinchTwinAt (base + BitVec.ofNat 64 (32 * i)) v ⋆
      AtotalPinchTwinArrayAt (base + BitVec.ofNat 64 (32 * (i + 1))) (xs.drop (i + 1))) :=
  gen_arr_set (s := 32) (fun _ => rfl) (fun _ _ _ => rfl) hi v

private theorem atotalPinchTwinArrayAt_slots_join {base : BitVec 64}
    {xs : List AtotalPinchTwinModel} {rem : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (AtotalPinchTwinArrayAt base xs ⋆
      AtotalPinchTwinSlots (base + BitVec.ofNat 64 (32 * xs.length)) rem ⋆ R) m) :
    (AtotalPinchTwinSlots base (xs.length + rem) ⋆ R) m :=
  gen_arr_slots_join (s := 32) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ ht => ⟨_, rfl, ht.2.2.2.2.2.2.2.2⟩) h

private theorem twinBuf_load_fields {outPtr twinsPtr : BitVec 64} {cap cnt pad : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AtotalTwinBufAt outPtr twinsPtr cap cnt pad ⋆ R) m) :
    loadVal m i64 outPtr = some twinsPtr ∧
    loadVal m i64 (outPtr + 8#64) = some (BitVec.ofNat 64 cap) ∧
    loadVal m i64 (outPtr + 16#64) = some (BitVec.ofNat 64 cnt) := buf_load_fields hm

private theorem twinBuf_store_count {outPtr twinsPtr : BitVec 64} {cap cnt newCnt pad : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hn : newCnt < 2 ^ 64)
    (hm : (AtotalTwinBufAt outPtr twinsPtr cap cnt pad ⋆ R) m) :
    storeOk m i64 (outPtr + 16#64) ∧ (AtotalTwinBufAt outPtr twinsPtr cap newCnt pad ⋆ R)
      (storeMem m i64 (outPtr + 16#64) (BitVec.ofNat 64 newCnt)) := buf_store_count hn hm

/-! ## 2. `brep_atotal_classify_open_cells_3d_wp` (`7`) -/

private theorem bv64_boolop_bit (op inA inB : Nat) (hop : op ≤ 2) (ha : inA ≤ 1) (hb : inB ≤ 1) :
    (if op = 0 then (BitVec.ofNat 64 inA ||| BitVec.ofNat 64 inB)
     else if op = 1 then (BitVec.ofNat 64 inA &&& BitVec.ofNat 64 inB)
     else (BitVec.ofNat 64 inA &&& ((1 : BitVec 64) - BitVec.ofNat 64 inB))) =
    BitVec.ofNat 64 (atotalBoolOpBit op inA inB) := by
  have h0 : op = 0 ∨ op = 1 ∨ op = 2 := by omega
  have hA : inA = 0 ∨ inA = 1 := by omega
  have hB : inB = 0 ∨ inB = 1 := by omega
  rcases h0 with rfl | rfl | rfl <;> rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
    decide

public theorem brep_atotal_classify_open_cells_3d_wp (Γ : Env) :
    ∀ xs m Q X, brepAtotalClassifyOpenCells3dSpec xs m Q X →
      Func.wp Γ brep_atotal_classify_open_cells_3d.body xs m Q X := by
  dsimp [brep_atotal_classify_open_cells_3d]
  rintro ⟨bPtr, nBBv, cPtr, nCBv, opBv, ⟨⟩⟩ m Q X
    ⟨base, cells, R, hNB, hNC, hLen57, hm, _, hBaseRo, hQ⟩
  have hF6 : ∀ (cs : List AtotalCadCell3Model) (m' : Mem 64),
      cs.length = cells.length → (AtotalCadCell3ArrayAt cPtr cs ⋆ R) m' →
      ¬ AtotalClassifyInputOk base cells opBv.toNat → Q (6#64, ()) m' := fun cs m' hl hM hN =>
    hQ 6#64 m' (Or.inr rfl) (fail6_iff_at hN)
      (fun h => absurd h (by decide)) (fun _ => ⟨cs, hl, hM⟩)
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h1N : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  have h2N : BitVec.toNat (2 : BitVec 64) = 2 := rfl
  have hMaxBN : BitVec.toNat (4096 : BitVec 64) = 4096 := rfl
  have hMaxCN : BitVec.toNat (16384 : BitVec 64) = 16384 := rfl
  unfold Func.wp brep_atotal_classify_open_cells_3d_body; c0_hfast_nogrp
  · exact hF6 cells m rfl hm fun h => by have := h.1; rw [← hNB, hc] at this; omega
  · exact hF6 cells m rfl hm fun h => by have := h.2.1; dsimp only [atotalMaxBase] at this; omega
  · exact hF6 cells m rfl hm fun h => by have := h.2.2.1; rw [← hNC, hc] at this; omega
  · exact hF6 cells m rfl hm fun h => by
      have := h.2.2.2.1; dsimp only [atotalMaxCells] at this; omega
  · exact hF6 cells m rfl hm fun h => by have := h.2.2.2.2.1; omega
  · rename_i hnbNe0 hnbLe hncNe0 hncLe
    have hnbPos : 1 ≤ base.length := by
      have : nBBv.toNat ≠ 0 := fun h0 => hnbNe0 (BitVec.eq_of_toNat_eq (by omega)); omega
    have hnbMax : base.length ≤ atotalMaxBase := by dsimp only [atotalMaxBase]; omega
    have hncPos : 1 ≤ cells.length := by
      have : nCBv.toNat ≠ 0 := fun h0 => hncNe0 (BitVec.eq_of_toNat_eq (by omega)); omega
    have hncMax : cells.length ≤ atotalMaxCells := by dsimp only [atotalMaxCells]; omega
    have hopLe : opBv.toNat ≤ 2 := by omega
    floop_inv
      (inv := fun (c, ()) ml => c.toNat ≤ cells.length ∧
        (∀ (k : Nat) (hk : k < cells.length), k < c.toNat →
          let cl := cells[k]'hk; cl.baseId < base.length ∧ cl.inA ≤ 1 ∧ cl.inB ≤ 1) ∧
        (AtotalCadCell3ArrayAt cPtr
          ((cells.take c.toNat).map (atotalClassifyCell base opBv.toNat) ++
            cells.drop c.toNat) ⋆ R) ml)
      (μ := fun (c, ()) => cells.length - c.toNat)
    · fjump; refine ⟨by omega, fun _ _ hk => by omega, ?_⟩; rw [h0N]; simpa using hm
    · rename_i ml ih hcLe hPrev hMemL
      have hCurLen : ((cells.take c.toNat).map (atotalClassifyCell base opBv.toNat) ++
          cells.drop c.toNat).length = cells.length := by simp [Nat.min_eq_left hcLe]; omega
      c0_hfast_nogrp
      · have hcLt : c.toNat < cells.length := by omega
        have hc1Nat := bv64_add1_toNat_at (x := c) (by omega)
        have hCurAt : ((cells.take c.toNat).map (atotalClassifyCell base opBv.toNat) ++
            cells.drop c.toNat)[c.toNat]'(by omega) = cells[c.toNat]'hcLt := by
          have ht : ((cells.take c.toNat).map (atotalClassifyCell base opBv.toNat)).length =
              c.toNat := by simp [Nat.min_eq_left hcLe]
          rw [List.getElem_append_right (by omega), List.getElem_drop]; congr 1; omega
        have hCellRo := cell3Arr_at_idx_at (atotalCadCell3ArrayAt_to_ro (by omega) hMemL) c rfl
          (by omega)
        rw [hCurAt] at hCellRo
        rcases hCellRo with ⟨hRg, _, lbid, _, lsec, _, _, lia, lib, _, _, _, _, _, _⟩
        have hbid32 := hRg.2.1; have hsec32 := hRg.2.2.2.1
        have hia32 := hRg.2.2.2.2.2.2.1; have hib32 := hRg.2.2.2.2.2.2.2.1
        let cl := cells[c.toNat]'hcLt
        have hBidZ := bv32_zext64_toNat_at cl.baseId hbid32
        have hIaZ := bv32_zext64_toNat_at cl.inA hia32
        have hIbZ := bv32_zext64_toNat_at cl.inB hib32
        apply wp_load32_at lbid; c0_hfast_nogrp; apply wp_load32_at lsec; c0_hfast_nogrp
        apply wp_load32_at lia; c0_hfast_nogrp; apply wp_load32_at lib; c0_hfast_nogrp
        · exact hF6 _ ml hCurLen hMemL fun h => by
            have := (h.2.2.2.2.2 c.toNat hcLt).1; dsimp only [cl] at *; omega
        · exact hF6 _ ml hCurLen hMemL fun h => by
            have := (h.2.2.2.2.2 c.toNat hcLt).2.1; dsimp only [cl] at *; omega
        · exact hF6 _ ml hCurLen hMemL fun h => by
            have := (h.2.2.2.2.2 c.toNat hcLt).2.2; dsimp only [cl] at *; omega
        · have hbidLt : cl.baseId < base.length := by dsimp only [cl] at *; omega
          have hiaOk : cl.inA ≤ 1 := by dsimp only [cl] at *; omega
          have hibOk : cl.inB ≤ 1 := by dsimp only [cl] at *; omega
          have hB := baseArr_at_idx_at (hBaseRo _ ml hCurLen hMemL) _ hBidZ hbidLt
          have hd232 := hB.2.1
          have hD2Get : (base.getD cl.baseId default).dim2 = (base[cl.baseId]'hbidLt).dim2 :=
            congrArg AtotalBaseCell2DModel.dim2 (getD_eq_getElem_at hbidLt)
          apply wp_load32_at hB.2.2.2.2.2.2.2.1; c0_hfast_nogrp
          apply wp_join_group (ts := [i64]) (P := fun (kpBv, ()) ml2 => ml2 = ml ∧
            kpBv = BitVec.ofNat 64 (atotalClassifyCell base opBv.toNat cl).keep3d)
          · rintro _Jk ⟨kpBv, ⟨⟩⟩ ml2 ⟨rfl, hKpEq⟩; dsimp only [Blocks.get_here]
            have hKpLe1 := atotalClassifyCell_keep3d_le1 base opBv.toNat cl
            have hKp32 : (atotalClassifyCell base opBv.toNat cl).keep3d < 2 ^ 32 := by omega
            have hTr : BitVec.setWidth 32 kpBv = BitVec.ofNat 32
                (atotalClassifyCell base opBv.toNat cl).keep3d := by rw [hKpEq, setWidth32_ofNat64]
            obtain ⟨hs1, hs2, hNewM⟩ := cell3ArrayAt_store_keep_clos (base := cPtr) (idxBv := c)
              (xs := (cells.take c.toNat).map (atotalClassifyCell base opBv.toNat) ++
                cells.drop c.toNat) (idx := c.toNat)
              (kp := (atotalClassifyCell base opBv.toNat cl).keep3d)
              (clV := (atotalClassifyCell base opBv.toNat cl).keep3d)
              rfl (by omega) hKp32 hKp32 hMemL
            have hCellUpd : { ((cells.take c.toNat).map (atotalClassifyCell base opBv.toNat) ++
                cells.drop c.toNat)[c.toNat]'(by omega) with
                keep3d := (atotalClassifyCell base opBv.toNat cl).keep3d,
                inClosure := (atotalClassifyCell base opBv.toNat cl).keep3d } =
                atotalClassifyCell base opBv.toNat cl := by
              rw [hCurAt]; unfold atotalClassifyCell; dsimp only; split <;> rfl
            rw [hCellUpd] at hNewM; rw [← hTr] at hs2 hNewM; c0_hfast_nogrp
            apply wp_store32_at hs1; c0_hfast_nogrp; apply wp_store32_at hs2; c0_hfast_nogrp
            apply ih _ _ (by dsimp only; omega); dsimp only
            refine ⟨by omega, fun k hk hkl => ?_,
              by rw [hc1Nat, ← atotalClassifyOpenCells_prefix_step base cells opBv.toNat c.toNat
                hcLt]; exact hNewM⟩
            by_cases hke : k = c.toNat
            · subst hke; exact ⟨hbidLt, hiaOk, hibOk⟩
            · exact hPrev k hk (by omega)
          · intro _Jk _hJk
            have hZextA : BitVec.setWidth 64 (BitVec.ofNat 32 cl.inA) = BitVec.ofNat 64 cl.inA :=
              BitVec.eq_of_toNat_eq (by rw [hIaZ, BitVec.toNat_ofNat]; omega)
            have hZextB : BitVec.setWidth 64 (BitVec.ofNat 32 cl.inB) = BitVec.ofNat 64 cl.inB :=
              BitVec.eq_of_toNat_eq (by rw [hIbZ, BitVec.toNat_ofNat]; omega)
            c0_hfast_nogrp
            · rename_i hd2EqBv
              have hd2Eq : (base[cl.baseId]'hbidLt).dim2 = 2 := by
                have := (zext32_eq_bv_iff_at hd232).mp hd2EqBv; omega
              have hsec0 : cl.isSection = 0 := by
                have := (zext32_eq_bv_iff_at hsec32).mp hc; dsimp only [cl]; omega
              have hOpenEq : (atotalClassifyCell base opBv.toNat cl).keep3d =
                  atotalBoolOpBit opBv.toNat cl.inA cl.inB := by
                unfold atotalClassifyCell; simp only [hD2Get, hd2Eq, hsec0]; rfl
              have hBit := bv64_boolop_bit opBv.toNat cl.inA cl.inB hopLe hiaOk hibOk
              apply wp_join_group (ts := [i64]) (P := fun (kpBv, ()) ml2 => ml2 = ml ∧
                kpBv = BitVec.ofNat 64 (atotalClassifyCell base opBv.toNat cl).keep3d)
              · rintro _Jop ⟨kpBv, ⟨⟩⟩ ml2 hP; dsimp only [Blocks.get_here]; c0_hfast_nogrp
                exact _hJk _ _ hP
              · intro _Jop _hJop; c0_hfast_nogrp
                · have hop0 : opBv.toNat = 0 := by rw [hc]; rfl
                  apply _hJop; refine ⟨rfl, ?_⟩; rw [hZextA, hZextB, hOpenEq]
                  simp only [hop0, ↓reduceIte] at hBit; simpa [hop0] using hBit
                · have hopNe0 : opBv.toNat ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by omega))
                  apply wp_join_group (ts := [i64]) (P := fun (kpBv, ()) ml2 => ml2 = ml ∧
                    kpBv = BitVec.ofNat 64 (atotalClassifyCell base opBv.toNat cl).keep3d)
                  · rintro _Jop2 ⟨kpBv, ⟨⟩⟩ ml2 hP; dsimp only [Blocks.get_here]; c0_hfast_nogrp
                    exact _hJop _ _ hP
                  · intro _Jop2 _hJop2; c0_hfast_nogrp
                    · have hop1 : opBv.toNat = 1 := by rw [hc]; rfl
                      apply _hJop2; refine ⟨rfl, ?_⟩; rw [hZextA, hZextB, hOpenEq]
                      simp only [hop1, ↓reduceIte] at hBit; simpa [hop1] using hBit
                    · have hop2 : opBv.toNat = 2 := by
                        have : opBv.toNat ≠ 1 := fun h1 => hc (BitVec.eq_of_toNat_eq (by omega))
                        omega
                      apply _hJop2; refine ⟨rfl, ?_⟩; rw [hZextA, hZextB, hOpenEq]
                      simp only [hop2] at hBit; simpa [hop2] using hBit
            · have hsecNe0 : cl.isSection ≠ 0 := fun h0 =>
                hc ((zext32_eq_bv_iff_at hsec32).mpr (by rw [h0N]; exact h0))
              apply _hJk; refine ⟨rfl, ?_⟩; unfold atotalClassifyCell; dsimp only
              rw [show ((base.getD cl.baseId default).dim2 == 2 && cl.isSection == 0) = false by
                rw [beq_eq_false_iff_ne.mpr hsecNe0, Bool.and_false]]; rfl
            · have hd2Ne2 : (base[cl.baseId]'hbidLt).dim2 ≠ 2 := fun h2 =>
                hc ((zext32_eq_bv_iff_at hd232).mpr (by rw [h2N]; exact h2))
              apply _hJk; refine ⟨rfl, ?_⟩; unfold atotalClassifyCell; dsimp only
              rw [show ((base.getD cl.baseId default).dim2 == 2 && cl.isSection == 0) = false by
                rw [hD2Get, beq_eq_false_iff_ne.mpr hd2Ne2, Bool.false_and]]; rfl
      · have hcEq : c.toNat = cells.length := by omega
        rw [hcEq] at hPrev hMemL
        exact hQ 1#64 ml (Or.inl rfl)
          ⟨fun _ => ⟨hnbPos, hnbMax, hncPos, hncMax, hopLe, fun k hk => hPrev k hk hk⟩,
           fun _ => rfl⟩ (fun _ => by unfold atotalClassifyOpenCells; simpa using hMemL)
          (fun h => absurd h (by decide))

#assert_std3 brep_atotal_classify_open_cells_3d_wp

/-! ## 3. `brep_atotal_propagate_closure_3d_wp` (`8`) & `brep_atotal_regularize_bool_3d_wp` (`9`) -/

public theorem brep_atotal_propagate_closure_3d_wp (Γ : Env) :
    ∀ xs m Q X, brepAtotalPropagateClosure3dSpec xs m Q X →
      Func.wp Γ brep_atotal_propagate_closure_3d.body xs m Q X := by
  dsimp [brep_atotal_propagate_closure_3d]
  rintro ⟨cPtr, nCBv, aPtr, nABv, ⟨⟩⟩ m Q X
    ⟨cells, adjs, R, hNC, hNA, hLen57, hm, hAdjRo, hQ⟩
  have hF6 : ∀ (cs : List AtotalCadCell3Model) (m' : Mem 64),
      cs.length = cells.length → (AtotalCadCell3ArrayAt cPtr cs ⋆ R) m' →
      ¬ AtotalPropAdjInputOk cells.length adjs → Q (6#64, ()) m' := fun cs m' hl hM hN =>
    hQ 6#64 m' (Or.inr rfl) (fail6_iff_at hN)
      (fun h => absurd h (by decide)) (fun _ => ⟨cs, hl, hM⟩)
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have hMaxCN : BitVec.toNat (16384 : BitVec 64) = 16384 := rfl
  unfold Func.wp brep_atotal_propagate_closure_3d_body; c0_hfast_nogrp
  · exact hF6 cells m rfl hm fun h => by have := h.1; rw [← hNC, hc] at this; omega
  · exact hF6 cells m rfl hm fun h => by have := h.2.1; dsimp only [atotalMaxCells] at this; omega
  · exact hF6 cells m rfl hm fun h => by have := h.2.2.1; dsimp only [atotalMaxAdjs] at this; omega
  · rename_i hncNe0 hncLe
    have hncPos : 1 ≤ cells.length := by
      have : nCBv.toNat ≠ 0 := fun h0 => hncNe0 (BitVec.eq_of_toNat_eq (by omega)); omega
    have hncMax : cells.length ≤ atotalMaxCells := by dsimp only [atotalMaxCells]; omega
    have hnaMax : adjs.length ≤ atotalMaxAdjs := by dsimp only [atotalMaxAdjs]; omega
    floop_inv
      (inv := fun (a, ()) ml => a.toNat ≤ adjs.length ∧
        (∀ (k : Nat) (hk : k < adjs.length), k < a.toNat →
          (adjs[k]'hk).lowCell < cells.length ∧ (adjs[k]'hk).openCell < cells.length) ∧
        (AtotalCadCell3ArrayAt cPtr (atotalPropagateClosure cells (adjs.take a.toNat)) ⋆ R) ml)
      (μ := fun (a, ()) => adjs.length - a.toNat)
    · fjump; refine ⟨by omega, fun _ _ hk => by omega, ?_⟩
      rw [h0N]; simpa [atotalPropagateClosure] using hm
    · rename_i ml ih haLe hPrev hMemL
      have hCurLen : (atotalPropagateClosure cells (adjs.take a.toNat)).length = cells.length :=
        atotalPropagateClosure_len cells _
      c0_hfast_nogrp
      · have haLt : a.toNat < adjs.length := by omega
        have ha1Nat := bv64_add1_toNat_at (x := a) (by omega)
        rcases adjArr_at_bv_at (hAdjRo _ ml hCurLen hMemL) a haLt with
          ⟨hlc32, hoc32, _, _, _, llc, loc, _, _, _, _⟩
        let ad := adjs[a.toNat]'haLt
        have hLcZ := bv32_zext64_toNat_at ad.lowCell hlc32
        have hOcZ := bv32_zext64_toNat_at ad.openCell hoc32
        apply wp_load32_at llc; c0_hfast_nogrp; apply wp_load32_at loc; c0_hfast_nogrp
        · exact hF6 _ ml hCurLen hMemL fun h => by
            have := (h.2.2.2 a.toNat haLt).1; dsimp only [ad] at *; omega
        · exact hF6 _ ml hCurLen hMemL fun h => by
            have := (h.2.2.2 a.toNat haLt).2; dsimp only [ad] at *; omega
        · have hlcLt : ad.lowCell < cells.length := by dsimp only [ad] at *; omega
          have hocLt : ad.openCell < cells.length := by dsimp only [ad] at *; omega
          let csA := atotalPropagateClosure cells (adjs.take a.toNat)
          have hCsALen : csA.length = cells.length := hCurLen
          have hOC := cell3Arr_at_idx_at (atotalCadCell3ArrayAt_to_ro (by omega) hMemL) _ hOcZ
            (by omega)
          have hkp32 := hOC.1.2.2.2.2.2.2.2.2.2.2.2.1
          have hOcGet : (csA.getD ad.openCell default).keep3d =
              (csA[ad.openCell]'(by omega)).keep3d :=
            congrArg AtotalCadCell3Model.keep3d (getD_eq_getElem_at (xs := csA) (by omega))
          have hLcGet : csA.getD ad.lowCell default = csA[ad.lowCell]'(by omega) :=
            getD_eq_getElem_at (xs := csA) (by omega)
          apply wp_join_group (ts := []) (P := fun () mlN =>
            (AtotalCadCell3ArrayAt cPtr (atotalPropagateClosure cells (adjs.take (a.toNat + 1))) ⋆
              R) mlN)
          · rintro _Ja ⟨⟩ mlN hMemN; dsimp only [Blocks.get_here]; c0_hfast_nogrp
            apply ih _ _ (by dsimp only; omega); dsimp only
            refine ⟨by omega, fun k hk hkl => ?_, by rw [ha1Nat]; exact hMemN⟩
            by_cases hke : k = a.toNat
            · subst hke; exact ⟨hlcLt, hocLt⟩
            · exact hPrev k hk (by omega)
          · intro _Ja _hJa; apply wp_load32_at hOC.2.2.2.2.2.2.2.2.2.2.2.2.1; c0_hfast_nogrp
            · have hkpNe0 : (csA[ad.openCell]'(by omega)).keep3d ≠ 0 := fun h0 =>
                hc (BitVec.eq_of_toNat_eq (by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkp32, h0]; rfl))
              obtain ⟨hs1, hNewM⟩ := cell3ArrayAt_store_clos1 (base := cPtr)
                (idxBv := BitVec.setWidth 64 (BitVec.ofNat 32 ad.lowCell)) (xs := csA)
                (idx := ad.lowCell) hLcZ (by omega) hMemL
              apply wp_store32_at hs1; c0_hfast_nogrp; apply _hJa
              rw [← atotalPropagateClosure_take_step cells adjs a.toNat haLt]
              unfold atotalPropAdjStep; rw [hOcGet, hLcGet, bne_iff_ne.mpr hkpNe0]; exact hNewM
            · have hkp0 : (csA[ad.openCell]'(by omega)).keep3d = 0 := by
                have := congrArg BitVec.toNat hc
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkp32] at this; simpa using this
              apply _hJa; rw [← atotalPropagateClosure_take_step cells adjs a.toNat haLt]
              unfold atotalPropAdjStep; rw [hOcGet, hkp0]; exact hMemL
      · have haEq : a.toNat = adjs.length := by omega
        rw [haEq] at hPrev; rw [haEq, List.take_length] at hMemL
        exact hQ 1#64 ml (Or.inl rfl)
          ⟨fun _ => ⟨hncPos, hncMax, hnaMax, fun k hk => hPrev k hk hk⟩, fun _ => rfl⟩
          (fun _ => hMemL) (fun h => absurd h (by decide))

#assert_std3 brep_atotal_propagate_closure_3d_wp

public theorem brep_atotal_regularize_bool_3d_wp (Γ : Env)
    (hCls : Γ.Has "brep_atotal_classify_open_cells_3d" brepAtotalClassifyOpenCells3dSpec)
    (hProp : Γ.Has "brep_atotal_propagate_closure_3d" brepAtotalPropagateClosure3dSpec) :
    ∀ xs m Q X, brepAtotalRegularizeBool3dSpec xs m Q X →
      Func.wp Γ brep_atotal_regularize_bool_3d.body xs m Q X := by
  dsimp [brep_atotal_regularize_bool_3d]
  rintro ⟨ctxPtr, ⟨⟩⟩ m Q X
    ⟨pBase, pCells, pAdjs, pSheets, pBranches, pSectors, pVerts, pIncids,
     nSheets, nBranches, nSectors, nVerts, nIncids, op, flags,
     base, cells, adjs, R, hLen57, hm, hRoAll, hQ⟩
  have ⟨hHdr, _, _⟩ := hRoAll cells m rfl hm
  rcases hHdr with ⟨hnb64, hnc64, hna64, _, _, _, _, _, hop64, _,
    lpBase, lnBase, lpCells, lnCells, lpAdjs, lnAdjs, _, _, _, _, _, _, _, _, _, _, lop, _⟩
  unfold Func.wp brep_atotal_regularize_bool_3d_body
  apply wp_load64_at lpBase; c0_hfast_nogrp; apply wp_load64_at lnBase; c0_hfast_nogrp
  apply wp_load64_at lpCells; c0_hfast_nogrp; apply wp_load64_at lnCells; c0_hfast_nogrp
  apply wp_load64_at lpAdjs; c0_hfast_nogrp; apply wp_load64_at lnAdjs; c0_hfast_nogrp
  apply wp_load64_at lop; c0_hfast_nogrp
  apply wp_call_of_spec; apply hCls
  dsimp only [vals, Arg.val, brepAtotalClassifyOpenCells3dSpec]
  refine ⟨base, cells, R, bv64_ofNat_toNat_at hnb64, bv64_ofNat_toNat_at hnc64, hLen57, hm,
    fun m1 hm1 => (hRoAll cells m1 rfl hm1).2.1,
    fun cs m1 hlen hm1 => (hRoAll cs m1 hlen hm1).2.1, fun rc1 m1 hrc1 hiff1 hOk1 hErr1 => ?_⟩
  rw [bv64_ofNat_toNat_at hop64] at hiff1 hOk1
  c0_hfast_nogrp
  · exact hQ 6#64 m1 (Or.inr rfl) (fail6_iff_at fun h => hc (hiff1.mpr h.1))
      (fun h => absurd h (by decide)) (fun _ => hErr1 (hrc1.elim (fun h1 => absurd h1 hc) id))
  · have hClsOk := hiff1.mp hc; have hm1 := hOk1 hc
    have hLen1 : (atotalClassifyOpenCells base cells op).length = cells.length := by
      unfold atotalClassifyOpenCells; simp
    apply wp_call_of_spec; apply hProp
    dsimp only [vals, Arg.val, brepAtotalPropagateClosure3dSpec]
    refine ⟨atotalClassifyOpenCells base cells op, adjs, R,
      by rw [hLen1]; exact bv64_ofNat_toNat_at hnc64, bv64_ofNat_toNat_at hna64, by omega, hm1,
      fun cs m2 hlen hm2 => (hRoAll cs m2 (by omega) hm2).2.2,
      fun rc2 m2 hrc2 hiff2 hOk2 hErr2 => ?_⟩
    rw [hLen1] at hiff2 hErr2; c0_hfast_nogrp
    exact hQ rc2 m2 hrc2 ⟨fun h1 => ⟨hClsOk, hiff2.mp h1⟩, fun h => hiff2.mpr h.2⟩ hOk2 hErr2

#assert_std3 brep_atotal_regularize_bool_3d_wp

/-! ## 4. `brep_atotal_extract_reg_boundary_wp` (`10`) -/

private theorem bv32_and1_eq_zero_iff_at (x : BitVec 32) :
    (x &&& 1#32) = 0#32 ↔ (x &&& 1#32) ≠ 1#32 := by
  have hle : (x &&& 1#32).toNat ≤ 1 := by
    rw [BitVec.toNat_and]; have : (1#32 : BitVec 32).toNat = 1 := rfl
    rw [this, Nat.and_one_is_mod]; omega
  constructor
  · intro h0 h1; rw [h0] at h1; exact absurd h1 (by decide)
  · intro hne
    apply BitVec.eq_of_toNat_eq
    have h1 : (x &&& 1#32).toNat ≠ 1 := fun h => hne (BitVec.eq_of_toNat_eq h)
    have : (0#32 : BitVec 32).toNat = 0 := rfl; omega

public theorem brep_atotal_extract_reg_boundary_wp (Γ : Env) :
    ∀ xs m Q X, brepAtotalExtractRegBoundarySpec xs m Q X →
      Func.wp Γ brep_atotal_extract_reg_boundary.body xs m Q X := by
  dsimp [brep_atotal_extract_reg_boundary]
  rintro ⟨cPtr, nCBv, shPtr, nShBv, outPtr, ⟨⟩⟩ m Q X
    ⟨cells, sheets, facesPtr, cap, initCnt, pad, R, hNC, hNS, hCap58, hm, hRo, hQ⟩
  let res := atotalExtractRegBoundary cells sheets
  have hF6 : ¬ (AtotalSheetsWf cells sheets ∧ cap ≤ atotalMaxSheets) → Q (6#64, ()) m := fun hN =>
    hQ 6#64 m (Or.inr (Or.inr rfl)) (fail6_iff_at fun h => hN ⟨h.1, h.2.1⟩)
      ⟨fun h => absurd h (by decide), fun h => False.elim (hN ⟨h.1, h.2.1⟩)⟩
      (fun h => absurd h (by decide)) (fun _ => ⟨initCnt, hm⟩)
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h1N : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  have h7N : BitVec.toNat (7 : BitVec 64) = 7 := rfl
  have hMaxCN : BitVec.toNat (16384 : BitVec 64) = 16384 := rfl
  have hM1I32 : atotalInI32Range (-1) := by unfold atotalInI32Range; omega
  have h1I32 : atotalInI32Range 1 := by unfold atotalInI32Range; omega
  have ⟨hBufFaces, hBufCap⟩ := bndBuf_load_fields (fperm% hm :
    (AtotalBndBufAt outPtr facesPtr cap initCnt pad ⋆ (AtotalBndFaceSlots facesPtr cap ⋆ R)) m)
  have hCapToN : (BitVec.ofNat 64 cap).toNat = cap := bv64_ofNat_toNat_at (by omega)
  have ⟨hArrC, hArrSh⟩ := hRo m _ (fperm% hm)
  unfold Func.wp brep_atotal_extract_reg_boundary_body
  c0_hfast_nogrp; apply wp_load64_at hBufCap; c0_hfast_nogrp
  · exact hF6 fun h => by have := h.1.1; rw [← hNC, hc] at this; omega
  · exact hF6 fun h => by have := h.1.2.1; dsimp only [atotalMaxCells] at this; omega
  · exact hF6 fun h => by have := h.1.2.2.1; dsimp only [atotalMaxSheets] at this; omega
  · exact hF6 fun h => by have := h.2; dsimp only [atotalMaxSheets] at this; omega
  · rename_i hncNe0 hncLe hnsLe
    have hncPos : 1 ≤ cells.length := by
      have : nCBv.toNat ≠ 0 := fun h0 => hncNe0 (BitVec.eq_of_toNat_eq (by omega)); omega
    have hncMax : cells.length ≤ atotalMaxCells := by dsimp only [atotalMaxCells]; omega
    have hnsMax : sheets.length ≤ atotalMaxSheets := by dsimp only [atotalMaxSheets]; omega
    have hCapMax : cap ≤ atotalMaxSheets := by dsimp only [atotalMaxSheets]; omega
    floop_inv
      (inv := fun (c, ()) ml => ml = m ∧ c.toNat ≤ cells.length ∧
        ∀ (k : Nat) (hk : k < cells.length), k < c.toNat → (cells[k]'hk).keep3d ≤ 1)
      (μ := fun (c, ()) => cells.length - c.toNat)
    · fjump; exact ⟨rfl, by omega, fun _ _ hk => by omega⟩
    · rename_i ihC hcLe hPrevC; c0_hfast_nogrp
      · have hcLt : c.toNat < cells.length := by omega
        have hc1Nat := bv64_add1_toNat_at (x := c) (by omega)
        have hC := cell3Arr_at_idx_at hArrC c rfl hcLt
        have hkp32 := hC.1.2.2.2.2.2.2.2.2.2.2.2.1; have hKpZ := bv32_zext64_toNat_at _ hkp32
        apply wp_load32_at hC.2.2.2.2.2.2.2.2.2.2.2.2.1; c0_hfast_nogrp
        · exact hF6 fun h => by have := h.1.2.2.2.1 c.toNat hcLt; omega
        · apply ihC _ _ (by dsimp only; omega); dsimp only
          refine ⟨rfl, by omega, fun k hk hkl => ?_⟩
          by_cases hke : k = c.toNat
          · subst hke; omega
          · exact hPrevC k hk (by omega)
      · have hcEq : c.toNat = cells.length := by omega
        rw [hcEq] at hPrevC
        have hKeepOk : ∀ (k : Nat) (hk : k < cells.length), (cells[k]'hk).keep3d ≤ 1 :=
          fun k hk => hPrevC k hk hk
        floop_inv
          (inv := fun (s, ()) ml => ml = m ∧ s.toNat ≤ sheets.length ∧
            ∀ (k : Nat) (hk : k < sheets.length), k < s.toNat →
              AtotalSheetWf cells.length k (sheets[k]'hk))
          (μ := fun (s, ()) => sheets.length - s.toNat)
        · fjump; exact ⟨rfl, by omega, fun _ _ hk => by omega⟩
        · rename_i ihS hsLe hPrevS; c0_hfast_nogrp
          · have hsLt : s.toNat < sheets.length := by omega
            have hs1Nat := bv64_add1_toNat_at (x := s) (by omega)
            let sh := sheets[s.toNat]'hsLt
            have hSh : AtotalSheetRoAt _ sh m := sheetArr_at_bv_at hArrSh s hsLt
            rcases hSh with ⟨hsid32, hcid32, _, hcb32, hca32, huv32, _,
              lsid, lcid, _, lcb, lca, luv, lfl, _⟩
            have hCidZ := bv32_zext64_toNat_at sh.cellId hcid32
            have hCbZ := bv32_zext64_toNat_at sh.cellBelow hcb32
            have hCaZ := bv32_zext64_toNat_at sh.cellAbove hca32
            have hFlN : (BitVec.zeroExtend 64 sh.flags).toNat = sh.flags.toNat := by
              rw [BitVec.zeroExtend, BitVec.toNat_setWidth,
                Nat.mod_eq_of_lt (Nat.lt_trans sh.flags.isLt (by decide))]
            apply wp_load32_at lsid; c0_hfast_nogrp; apply wp_load32_at lcid; c0_hfast_nogrp
            apply wp_load32_at lcb; c0_hfast_nogrp; apply wp_load32_at lca; c0_hfast_nogrp
            apply wp_load32_at luv; c0_hfast_nogrp; apply wp_load32_at lfl; c0_hfast_nogrp
            · exact hF6 fun h => hc ((zext32_eq_bv_iff_at hsid32).mpr (h.1.2.2.2.2 s.toNat hsLt).1)
            · exact hF6 fun h => by
                have := (h.1.2.2.2.2 s.toNat hsLt).2.1; dsimp only [sh] at *; omega
            · exact hF6 fun h => by
                have := (h.1.2.2.2.2 s.toNat hsLt).2.2.1; dsimp only [sh] at *; omega
            · exact hF6 fun h => by
                have := (h.1.2.2.2.2 s.toNat hsLt).2.2.2.1; dsimp only [sh] at *; omega
            · exact hF6 fun h =>
                (h.1.2.2.2.2 s.toNat hsLt).2.2.2.2.1 ((zext32_eq_iff_at hcb32 hca32).mp hc)
            · exact hF6 fun h => (h.1.2.2.2.2 s.toNat hsLt).2.2.2.2.2.1
                (by have := (zext32_eq_bv_iff_at huv32).mp hc; dsimp only [sh] at *; omega)
            · exact hF6 fun h => (bv32_and1_eq_zero_iff_at sh.flags).mp hc
                (h.1.2.2.2.2 s.toNat hsLt).2.2.2.2.2.2.1
            · exact hF6 fun h => by
                have := (h.1.2.2.2.2 s.toNat hsLt).2.2.2.2.2.2.2; dsimp only [sh] at *; omega
            · rename_i hsidBv hcidLt hcbLt hcaLt hcbNe huvNe hflAnd
              have hsidEq : sh.sheetId = s.toNat := (zext32_eq_bv_iff_at hsid32).mp hsidBv
              have hcidOk : sh.cellId < cells.length := by dsimp only [sh] at *; omega
              have hcbOk : sh.cellBelow < cells.length := by dsimp only [sh] at *; omega
              have hcaOk : sh.cellAbove < cells.length := by dsimp only [sh] at *; omega
              have hcbNe' : sh.cellBelow ≠ sh.cellAbove := fun he =>
                hcbNe ((zext32_eq_iff_at hcb32 hca32).mpr he)
              have huvNe' : sh.uvLoopId ≠ 0 := fun h0 =>
                huvNe ((zext32_eq_bv_iff_at huv32).mpr (by rw [h0N]; exact h0))
              have hfl1 : (sh.flags &&& 1#32) = 1#32 := Classical.byContradiction fun hne =>
                hflAnd ((bv32_and1_eq_zero_iff_at sh.flags).mpr hne)
              have hfl7 : sh.flags.toNat ≤ 7 := by dsimp only [sh] at *; omega
              apply ihS _ _ (by dsimp only; omega); dsimp only
              refine ⟨rfl, by omega, fun k hk hkl => ?_⟩
              by_cases hke : k = s.toNat
              · subst hke; exact ⟨hsidEq, hcidOk, hcbOk, hcaOk, hcbNe', huvNe', hfl1, hfl7⟩
              · exact hPrevS k hk (by omega)
          · have hsEq : s.toNat = sheets.length := by omega
            rw [hsEq] at hPrevS
            have hShWf : AtotalSheetsWf cells sheets :=
              ⟨hncPos, hncMax, hnsMax, hKeepOk, fun k hk => hPrevS k hk hk⟩
            apply wp_load64_at hBufFaces; c0_hfast_nogrp
            floop_inv
              (inv := fun (s2, cnt, ()) ml => s2.toNat ≤ sheets.length ∧ cnt.toNat ≤ cap ∧
                let acc := atotalExtractRegBoundaryAux cells (sheets.take s2.toNat) 0
                cnt.toNat = acc.length ∧
                (AtotalBndBufAt outPtr facesPtr cap initCnt pad ⋆
                 AtotalBndFaceArrayAt facesPtr acc ⋆
                 AtotalBndFaceSlots (facesPtr + BitVec.ofNat 64 (32 * cnt.toNat))
                   (cap - cnt.toNat) ⋆ R) ml)
              (μ := fun (s2, _, ()) => sheets.length - s2.toNat)
            · fjump; refine ⟨by omega, by omega, by rw [h0N]; rfl, ?_⟩
              rw [h0N]; simp only [List.take_zero, atotalExtractRegBoundaryAux,
                AtotalBndFaceArrayAt, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]; fperm hm
            · rename_i ml ihE hs2Le hCntLe hCntEq hMemE
              let acc := atotalExtractRegBoundaryAux cells (sheets.take s2.toNat) 0
              have ⟨hArrCE, hArrShE⟩ := hRo ml _ (fperm% hMemE); c0_hfast_nogrp
              · have hs2Lt : s2.toNat < sheets.length := by omega
                have hs21Nat := bv64_add1_toNat_at (x := s2) (by omega)
                have hShW := hShWf.2.2.2.2 s2.toNat hs2Lt
                let sh := sheets[s2.toNat]'hs2Lt
                have hSh : AtotalSheetRoAt _ sh ml := sheetArr_at_bv_at hArrShE s2 hs2Lt
                rcases hSh with ⟨hsid32, _, hsur32, hcb32, hca32, huv32, _,
                  _, _, _, lcb, lca, _, _, _⟩
                have hCbLt : sh.cellBelow < cells.length := hShW.2.2.1
                have hCaLt : sh.cellAbove < cells.length := hShW.2.2.2.1
                have hCB := cell3Arr_at_idx_at hArrCE _
                  (bv32_zext64_toNat_at sh.cellBelow hcb32) hCbLt
                have hCA := cell3Arr_at_idx_at hArrCE _
                  (bv32_zext64_toNat_at sh.cellAbove hca32) hCaLt
                have hkb32 := hCB.1.2.2.2.2.2.2.2.2.2.2.2.1
                have hka32 := hCA.1.2.2.2.2.2.2.2.2.2.2.2.1
                have hKbGet : (cells.getD sh.cellBelow default).keep3d =
                    (cells[sh.cellBelow]'hCbLt).keep3d :=
                  congrArg AtotalCadCell3Model.keep3d (getD_eq_getElem_at hCbLt)
                have hKaGet : (cells.getD sh.cellAbove default).keep3d =
                    (cells[sh.cellAbove]'hCaLt).keep3d :=
                  congrArg AtotalCadCell3Model.keep3d (getD_eq_getElem_at hCaLt)
                apply wp_load32_at lcb; c0_hfast_nogrp; apply wp_load32_at lca; c0_hfast_nogrp
                apply wp_load32_at hCB.2.2.2.2.2.2.2.2.2.2.2.2.1; c0_hfast_nogrp
                apply wp_load32_at hCA.2.2.2.2.2.2.2.2.2.2.2.2.1; c0_hfast_nogrp
                apply wp_join_group (ts := [i64]) (P := fun (cntN, ()) mlN => cntN.toNat ≤ cap ∧
                  let accN := atotalExtractRegBoundaryAux cells (sheets.take (s2.toNat + 1)) 0
                  cntN.toNat = accN.length ∧
                  (AtotalBndBufAt outPtr facesPtr cap initCnt pad ⋆
                   AtotalBndFaceArrayAt facesPtr accN ⋆
                   AtotalBndFaceSlots (facesPtr + BitVec.ofNat 64 (32 * cntN.toNat))
                     (cap - cntN.toNat) ⋆ R) mlN)
                · rintro _Js2 ⟨cntN, ⟨⟩⟩ mlN ⟨hLeN, hEqN, hMemN⟩
                  dsimp only [Blocks.get_here]; c0_hfast_nogrp; apply ihE _ _ (by dsimp only; omega)
                  dsimp only
                  exact ⟨by omega, hLeN, by rw [hs21Nat]; exact hEqN, by rw [hs21Nat]; exact hMemN⟩
                · intro _Js2 _hJs2; c0_hfast_nogrp
                  · rename_i hneBv
                    have hne : (cells[sh.cellBelow]'hCbLt).keep3d ≠
                        (cells[sh.cellAbove]'hCaLt).keep3d := fun he =>
                      hneBv ((zext32_eq_iff_at hkb32 hka32).mpr he)
                    have hFullGt : cap < res.length := by
                      have hSt := atotalExtractRegBoundary_take_step cells sheets s2.toNat hs2Lt
                      have hPre := atotalExtractRegBoundary_prefix_le cells sheets (s2.toNat + 1)
                      dsimp only at hSt
                      rw [hKbGet, hKaGet, ite_eq_left_iff.mpr (fun h => absurd hne h)] at hSt
                      rw [hSt, List.length_append, List.length_singleton] at hPre
                      dsimp only [res, acc] at *; omega
                    obtain ⟨hs1, hSt1⟩ := bndBuf_store_count (newCnt := cnt.toNat) cnt.isLt
                      (fperm% hMemE)
                    rw [ofNat64_toNat_eq] at hSt1
                    have hErrM : (AtotalBndBufAt outPtr facesPtr cap cnt.toNat pad ⋆
                        AtotalBndFaceSlots facesPtr cap ⋆ R)
                        (storeMem ml i64 (outPtr + 16#64) cnt) := by
                      rw [hCntEq] at hSt1
                      have hJ := atotalBndFaceArrayAt_slots_join (fperm% hSt1)
                      rw [show acc.length + (cap - acc.length) = cap by dsimp only [acc]; omega,
                        ← hCntEq] at hJ; fperm hJ
                    apply wp_store64_at hs1; c0_hfast_nogrp
                    exact hQ 5#64 _ (Or.inr (Or.inl rfl))
                      ⟨fun h => absurd h (by decide), fun h => by dsimp [res] at hFullGt; omega⟩
                      ⟨fun _ => ⟨hShWf, hCapMax, hFullGt⟩, fun _ => rfl⟩
                      (fun h => absurd h (by decide)) (fun _ => ⟨cnt.toNat, hErrM⟩)
                  · rename_i hneBv
                    have hne : (cells[sh.cellBelow]'hCbLt).keep3d ≠
                        (cells[sh.cellAbove]'hCaLt).keep3d := fun he =>
                      hneBv ((zext32_eq_iff_at hkb32 hka32).mpr he)
                    have hCntLt : acc.length < cap := by dsimp only [acc]; omega
                    have hCnt1Nat := bv64_add1_toNat_at (x := cnt) (by omega)
                    have hCntTr := setWidth32_eq_ofNat32 cnt
                    have hCbTr := setWidth32_setWidth64_ofNat (n := sh.cellBelow)
                    have hCaTr := setWidth32_setWidth64_ofNat (n := sh.cellAbove)
                    have hNextStep := atotalExtractRegBoundary_take_step cells sheets s2.toNat hs2Lt
                    dsimp only at hNextStep
                    rw [hKbGet, hKaGet, ite_eq_left_iff.mpr (fun h => absurd hne h)] at hNextStep
                    have hMemSl : (AtotalBndFaceArrayAt facesPtr acc ⋆
                        AtotalBndFaceSlots (facesPtr + BitVec.ofNat 64 (32 * acc.length))
                          (cap - acc.length) ⋆
                        (AtotalBndBufAt outPtr facesPtr cap initCnt pad ⋆ R)) ml := by
                      rw [hCntEq] at hMemE; fperm hMemE
                    let fcOut : AtotalBndFaceModel :=
                      if (cells[sh.cellBelow]'hCbLt).keep3d = 1 then
                        { outId := cnt.toNat, sheetId := sh.sheetId, surfId := sh.surfId,
                          cellIn := sh.cellBelow, cellOut := sh.cellAbove, orient := 1,
                          uvLoopId := sh.uvLoopId, flags := atotalFlagActive }
                      else
                        { outId := cnt.toNat, sheetId := sh.sheetId, surfId := sh.surfId,
                          cellIn := sh.cellAbove, cellOut := sh.cellBelow, orient := -1,
                          uvLoopId := sh.uvLoopId, flags := atotalFlagActive }
                    have hCnt32 : cnt.toNat < 2 ^ 32 := by
                      dsimp only [atotalMaxSheets] at hCapMax; omega
                    have hFcRg : fcOut.outId < 2 ^ 32 ∧ fcOut.sheetId < 2 ^ 32 ∧
                        fcOut.surfId < 2 ^ 32 ∧ fcOut.cellIn < 2 ^ 32 ∧ fcOut.cellOut < 2 ^ 32 ∧
                        atotalInI32Range fcOut.orient ∧ fcOut.uvLoopId < 2 ^ 32 := by
                      dsimp only [fcOut]; split
                      · exact ⟨hCnt32, hsid32, hsur32, hcb32, hca32, h1I32, huv32⟩
                      · exact ⟨hCnt32, hsid32, hsur32, hca32, hcb32, hM1I32, huv32⟩
                    have hFcEq : atotalExtractRegBoundaryAux cells (sheets.take (s2.toNat + 1)) 0 =
                        acc ++ [fcOut] := by dsimp only [acc, fcOut]; rw [hNextStep, hCntEq]
                    obtain ⟨s0, s1, s2', s3, s4, s5, s6, s7, ⟨P0, hP0⟩, ⟨P1, hP1⟩, ⟨P5, hP5⟩,
                      hWr⟩ := bndFaceSlot_write fcOut hCntEq hCntLt hFcRg hMemSl
                    have hF0 : fcOut.outId = cnt.toNat := by dsimp only [fcOut]; split <;> rfl
                    have hF1 : fcOut.sheetId = sh.sheetId := by dsimp only [fcOut]; split <;> rfl
                    have hF2 : fcOut.surfId = sh.surfId := by dsimp only [fcOut]; split <;> rfl
                    have hF6' : fcOut.uvLoopId = sh.uvLoopId := by dsimp only [fcOut]; split <;> rfl
                    have hF7' : fcOut.flags = atotalFlagActive := by
                      dsimp only [fcOut]; split <;> rfl
                    simp only [hF0, hF1, hF2, hF6', ← hCntTr] at s0 s1 s2' s3 s4 s5 s6 s7
                    simp only [hF0, hF1, hF2, hF6', hF7', ← hCntTr] at hP0 hP1 hP5 hWr
                    have lsid0 := (sheetArr_at_bv_at (hRo _ _ hP0).2 s2 hs2Lt).2.2.2.2.2.2.2.1
                    have lsur1 := (sheetArr_at_bv_at (hRo _ _ hP1).2 s2 hs2Lt).2.2.2.2.2.2.2.2.2.1
                    have luv5 :=
                      (sheetArr_at_bv_at (hRo _ _ hP5).2 s2 hs2Lt).2.2.2.2.2.2.2.2.2.2.2.2.1
                    apply wp_store32_at s0; c0_hfast_nogrp; apply wp_load32_at lsid0; c0_hfast_nogrp
                    apply wp_store32_at s1; c0_hfast_nogrp; apply wp_load32_at lsur1; c0_hfast_nogrp
                    apply wp_store32_at s2'; c0_hfast_nogrp
                    let pF := facesPtr + cnt * 32
                    let m5T := storeMem (storeMem (storeMem (storeMem (storeMem (storeMem ml
                      i32 pF (BitVec.setWidth 32 cnt)) i32 (pF + 4#64) (BitVec.ofNat 32 sh.sheetId))
                      i32 (pF + 8#64) (BitVec.ofNat 32 sh.surfId))
                      i32 (pF + 12#64) (BitVec.ofNat 32 fcOut.cellIn))
                      i32 (pF + 16#64) (BitVec.ofNat 32 fcOut.cellOut))
                      i32 (pF + 20#64) (BitVec.ofInt 32 fcOut.orient)
                    apply wp_join_group (ts := []) (P := fun () ml5 => ml5 = m5T)
                    · rintro _J5 ⟨⟩ ml5 rfl; dsimp only [Blocks.get_here]; c0_hfast_nogrp
                      apply wp_load32_at luv5; c0_hfast_nogrp
                      apply wp_store32_at s6; c0_hfast_nogrp
                      apply wp_store32_at s7; c0_hfast_nogrp; apply _hJs2
                      exact ⟨by omega,
                        by rw [hFcEq, List.length_append, List.length_singleton, hCnt1Nat, hCntEq],
                        by rw [hFcEq, hCnt1Nat, hCntEq]; fperm hWr⟩
                    · intro _J5 _hJ5; c0_hfast_nogrp
                      · have hkb1 : (cells[sh.cellBelow]'hCbLt).keep3d = 1 := by
                          have := (zext32_eq_bv_iff_at hkb32).mp hc; omega
                        dsimp only [m5T, pF] at _hJ5
                        rw [show fcOut.cellIn = sh.cellBelow by dsimp only [fcOut]; simp [hkb1]]
                          at s4 s5 _hJ5
                        rw [show fcOut.cellOut = sh.cellAbove by dsimp only [fcOut]; simp [hkb1]]
                          at s5 _hJ5
                        rw [show fcOut.orient = 1 by dsimp only [fcOut]; simp [hkb1]] at _hJ5
                        rw [← hCbTr] at s4 s5 _hJ5; rw [← hCaTr] at s5 _hJ5
                        apply wp_store32_at s3; c0_hfast_nogrp
                        apply wp_store32_at s4; c0_hfast_nogrp
                        apply wp_store32_at s5; c0_hfast_nogrp; apply _hJ5; rfl
                      · have hkbNe1 : (cells[sh.cellBelow]'hCbLt).keep3d ≠ 1 := fun h1 =>
                          hc ((zext32_eq_bv_iff_at hkb32).mpr (by rw [h1N]; exact h1))
                        have hM1Tr : BitVec.setWidth 32 ((0 : BitVec 64) - 1) =
                            BitVec.ofInt 32 (-1) := rfl
                        dsimp only [m5T, pF] at _hJ5
                        rw [show fcOut.cellIn = sh.cellAbove by dsimp only [fcOut]; simp [hkbNe1]]
                          at s4 s5 _hJ5
                        rw [show fcOut.cellOut = sh.cellBelow by dsimp only [fcOut]; simp [hkbNe1]]
                          at s5 _hJ5
                        rw [show fcOut.orient = -1 by dsimp only [fcOut]; simp [hkbNe1]] at _hJ5
                        rw [← hCaTr] at s4 s5 _hJ5; rw [← hCbTr] at s5 _hJ5; rw [← hM1Tr] at _hJ5
                        apply wp_store32_at s3; c0_hfast_nogrp
                        apply wp_store32_at s4; c0_hfast_nogrp
                        apply wp_store32_at s5; c0_hfast_nogrp; apply _hJ5; rfl
                  · have heq := (zext32_eq_iff_at hkb32 hka32).mp hc
                    have hNextStep := atotalExtractRegBoundary_take_step cells sheets s2.toNat hs2Lt
                    dsimp only at hNextStep; rw [hKbGet, hKaGet, heq] at hNextStep
                    simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hNextStep
                    apply _hJs2
                    exact ⟨hCntLe, by rw [hNextStep]; exact hCntEq, by rw [hNextStep]; exact hMemE⟩
              · have hs2Eq : s2.toNat = sheets.length := by omega
                rw [hs2Eq, List.take_length] at hCntEq hMemE
                change cnt.toNat = res.length at hCntEq
                obtain ⟨hs1, hFinalM⟩ := bndBuf_store_count (newCnt := res.length)
                  (by rw [← hCntEq]; exact cnt.isLt) (fperm% hMemE)
                rw [show BitVec.ofNat 64 res.length = cnt by
                  rw [← hCntEq]; exact ofNat64_toNat_eq cnt, hCntEq] at hFinalM
                apply wp_store64_at hs1; c0_hfast_nogrp
                exact hQ 1#64 _ (Or.inl rfl)
                  ⟨fun _ => ⟨hShWf, hCapMax, by dsimp only [res] at hCntEq; omega⟩, fun _ => rfl⟩
                  ⟨fun h => absurd h (by decide), fun h => by dsimp only [res] at hCntEq; omega⟩
                  (fun _ => by fperm hFinalM) (fun h => absurd rfl h)

#assert_std3 brep_atotal_extract_reg_boundary_wp

/-! ## 5. `brep_atotal_sort_all_branches_wp` (`11`) -/

public theorem brep_atotal_sort_all_branches_wp (Γ : Env)
    (hSort : Γ.Has "brep_atotal_sort_jet_sectors" brepAtotalSortJetSectorsSpec) :
    ∀ xs m Q X, brepAtotalSortAllBranchesSpec xs m Q X →
      Func.wp Γ brep_atotal_sort_all_branches.body xs m Q X := by
  dsimp [brep_atotal_sort_all_branches]
  rintro ⟨brPtr, nBrBv, secPtr, nSecBv, nVBv, ⟨⟩⟩ m Q X
    ⟨branches, sectors, R, hNB, hNS, hLen56, hm, hBrRo, hQ⟩
  have hF6 : ∀ (out : List AtotalJetSectorModel) (m' : Mem 64),
      out.length = sectors.length → (AtotalJetSectorArrayAt secPtr out ⋆ R) m' →
      ¬ AtotalAllBranchesSortable branches sectors nVBv.toNat → Q (6#64, ()) m' :=
    fun out m' hl hM hN => hQ 6#64 m' (Or.inr rfl) (fail6_iff_at hN)
      (fun h => absurd h (by decide)) (fun _ => ⟨out, hl, hM⟩)
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h2N : BitVec.toNat (2 : BitVec 64) = 2 := rfl
  have h7N : BitVec.toNat (7 : BitVec 64) = 7 := rfl
  have hMaxBN : BitVec.toNat (4096 : BitVec 64) = 4096 := rfl
  have hMaxSN : BitVec.toNat (16384 : BitVec 64) = 16384 := rfl
  unfold Func.wp brep_atotal_sort_all_branches_body; c0_hfast_nogrp
  · exact hF6 sectors m rfl hm fun h => by
      have := h.1.1; dsimp only [atotalMaxBranches] at this; omega
  · exact hF6 sectors m rfl hm fun h => by
      have := h.1.2.1; dsimp only [atotalMaxSectors] at this; omega
  · exact hF6 sectors m rfl hm fun h => by
      have := h.1.2.2.1; dsimp only [atotalMaxVerts] at this; omega
  · have hnbMax : branches.length ≤ atotalMaxBranches := by dsimp only [atotalMaxBranches]; omega
    have hnsMax : sectors.length ≤ atotalMaxSectors := by dsimp only [atotalMaxSectors]; omega
    have hnvMax : nVBv.toNat ≤ atotalMaxVerts := by dsimp only [atotalMaxVerts]; omega
    floop_inv
      (inv := fun (cur, b, ()) ml => b.toNat ≤ branches.length ∧ cur.toNat ≤ sectors.length ∧
        cur.toNat = atotalBranchSecPrefix branches b.toNat ∧
        (∀ (k : Nat) (hk : k < branches.length), k < b.toNat →
          let br := branches[k]'hk
          br.branchId = k ∧ br.sectorFirst = atotalBranchSecPrefix branches k ∧
          2 ≤ br.sectorDeg ∧ br.sectorFirst + br.sectorDeg ≤ sectors.length ∧
          br.v0 < nVBv.toNat ∧ br.v1 < nVBv.toNat ∧
          (br.flags &&& 1#32) = 1#32 ∧ br.flags.toNat ≤ 7) ∧
        (∀ (i : Nat) (hi : i < sectors.length), i < cur.toNat → atotalJetValid (sectors[i]'hi)) ∧
        ∃ pfx : List AtotalJetSectorModel, pfx.length = cur.toNat ∧
          atotalSortAllBranchesAux sectors (branches.take b.toNat) = some pfx ∧
          (AtotalJetSectorArrayAt secPtr (pfx ++ sectors.drop cur.toNat) ⋆ R) ml)
      (μ := fun (_, b, ()) => branches.length - b.toNat)
    · fjump; refine ⟨by omega, by omega, by rw [h0N]; rfl, fun _ _ hk => by omega,
        fun _ _ hk => by omega, [], by rw [h0N]; rfl, by rw [h0N]; rfl, ?_⟩
      rw [h0N]; simpa using hm
    · rename_i ml ih hbLe hCurLe hCurEq hPrevB hPrevVal pfx hPfxLen hPfxSome hMemL
      have hCurArrLen : (pfx ++ sectors.drop cur.toNat).length = sectors.length := by
        simp [hPfxLen]; omega
      have hArrBr := hBrRo ml _ (fperm% hMemL); c0_hfast_nogrp
      · have hbLt : b.toNat < branches.length := by omega
        have hb1Nat := bv64_add1_toNat_at (x := b) (by omega)
        let br := branches[b.toNat]'hbLt
        have hB : AtotalBranchRoAt _ br ml := branchArr_at_bv_at hArrBr b hbLt
        rcases hB with ⟨hbid32, hsf32, hsd32, hv032, hv132, _, lbid, lsf, lsd, lv0, lv1, lfl, _⟩
        have hSfZ := bv32_zext64_toNat_at br.sectorFirst hsf32
        have hSdZ := bv32_zext64_toNat_at br.sectorDeg hsd32
        have hV0Z := bv32_zext64_toNat_at br.v0 hv032; have hV1Z := bv32_zext64_toNat_at br.v1 hv132
        have hsub : (nSecBv - cur).toNat = sectors.length - cur.toNat := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hNS]
        have hFlN : (BitVec.zeroExtend 64 br.flags).toNat = br.flags.toNat := by
          rw [BitVec.zeroExtend, BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt (Nat.lt_trans br.flags.isLt (by decide))]
        apply wp_load32_at lbid; c0_hfast_nogrp; apply wp_load32_at lsf; c0_hfast_nogrp
        apply wp_load32_at lsd; c0_hfast_nogrp; apply wp_load32_at lv0; c0_hfast_nogrp
        apply wp_load32_at lv1; c0_hfast_nogrp; apply wp_load32_at lfl; c0_hfast_nogrp
        · exact hF6 _ ml hCurArrLen hMemL fun h =>
            hc ((zext32_eq_bv_iff_at hbid32).mpr (h.1.2.2.2.1 b.toNat hbLt).1)
        · exact hF6 _ ml hCurArrLen hMemL fun h => hc ((zext32_eq_bv_iff_at hsf32).mpr
            (by rw [hCurEq]; exact (h.1.2.2.2.1 b.toNat hbLt).2.1))
        · exact hF6 _ ml hCurArrLen hMemL fun h => by
            have := (h.1.2.2.2.1 b.toNat hbLt).2.2.1; dsimp only [br] at *; omega
        · exact hF6 _ ml hCurArrLen hMemL fun h => by
            have hbm := h.1.2.2.2.1 b.toNat hbLt
            have := hbm.2.1; have := hbm.2.2.2.1; dsimp only [br] at *; omega
        · exact hF6 _ ml hCurArrLen hMemL fun h => by
            have := (h.1.2.2.2.1 b.toNat hbLt).2.2.2.2.1; dsimp only [br] at *; omega
        · exact hF6 _ ml hCurArrLen hMemL fun h => by
            have := (h.1.2.2.2.1 b.toNat hbLt).2.2.2.2.2.1; dsimp only [br] at *; omega
        · exact hF6 _ ml hCurArrLen hMemL fun h => (bv32_and1_eq_zero_iff_at br.flags).mp hc
            (h.1.2.2.2.1 b.toNat hbLt).2.2.2.2.2.2.1
        · exact hF6 _ ml hCurArrLen hMemL fun h => by
            have := (h.1.2.2.2.1 b.toNat hbLt).2.2.2.2.2.2.2; dsimp only [br] at *; omega
        · rename_i hbidBv hsfEqBv hsdGe2 hsdLe hv0Lt hv1Lt hflAnd
          have hbidEq : br.branchId = b.toNat := (zext32_eq_bv_iff_at hbid32).mp hbidBv
          have hsfEq : br.sectorFirst = cur.toNat := (zext32_eq_bv_iff_at hsf32).mp hsfEqBv
          have hsdGe2' : 2 ≤ br.sectorDeg := by dsimp only [br] at *; omega
          have hRange : br.sectorFirst + br.sectorDeg ≤ sectors.length := by
            dsimp only [br] at *; omega
          have hv0Lt' : br.v0 < nVBv.toNat := by dsimp only [br] at *; omega
          have hv1Lt' : br.v1 < nVBv.toNat := by dsimp only [br] at *; omega
          have hfl1 : (br.flags &&& 1#32) = 1#32 := Classical.byContradiction fun hne =>
            hflAnd ((bv32_and1_eq_zero_iff_at br.flags).mpr hne)
          have hfl7 : br.flags.toNat ≤ 7 := by dsimp only [br] at *; omega
          let slice := (sectors.drop br.sectorFirst).take br.sectorDeg
          have hSlLen : slice.length = br.sectorDeg := by dsimp only [slice]; simp; omega
          have hSplit := hMemL
          rw [atotalJetSectorArrayAt_slice (sf := cur.toNat) (sd := br.sectorDeg) (by omega),
            show (pfx ++ sectors.drop cur.toNat).take cur.toNat = pfx by
              rw [List.take_append, hPfxLen, Nat.sub_self, List.take_zero, List.append_nil,
                ← hPfxLen, List.take_length],
            show ((pfx ++ sectors.drop cur.toNat).drop cur.toNat).take br.sectorDeg = slice by
              rw [List.drop_append, hPfxLen, Nat.sub_self, List.drop_zero, ← hPfxLen,
                List.drop_length, List.nil_append, hPfxLen, ← hsfEq],
            show (pfx ++ sectors.drop cur.toNat).drop (cur.toNat + br.sectorDeg) =
                sectors.drop (cur.toNat + br.sectorDeg) by
              rw [List.drop_append, List.drop_drop, hPfxLen, List.drop_eq_nil_of_le (by omega),
                List.nil_append, show cur.toNat + br.sectorDeg - cur.toNat = br.sectorDeg by omega,
                Nat.add_comm]] at hSplit
          have hPtrEq : secPtr + BitVec.setWidth 64 (BitVec.ofNat 32 br.sectorFirst) * 128 =
              secPtr + BitVec.ofNat 64 (128 * cur.toNat) := by rw [bv64_mul128_at, hSfZ, hsfEq]
          rw [← hPtrEq] at hSplit
          apply wp_call_of_spec; apply hSort
          dsimp only [vals, Arg.val, brepAtotalSortJetSectorsSpec]
          refine ⟨slice, (AtotalJetSectorArrayAt secPtr pfx ⋆ AtotalJetSectorArrayAt
            (secPtr + BitVec.ofNat 64 (128 * (cur.toNat + br.sectorDeg)))
              (sectors.drop (cur.toNat + br.sectorDeg)) ⋆ R), by rw [hSlLen, hSdZ], by omega,
            by fperm hSplit, fun rc m' hrc hiff hOk hErr => ?_⟩; c0_hfast_nogrp
          · obtain ⟨outSl, hOutLen, hOutM⟩ := hErr (hrc.elim (fun h1 => absurd h1 hc) id)
            have hFull : (AtotalJetSectorArrayAt secPtr
                ((pfx ++ outSl) ++ sectors.drop (cur.toNat + br.sectorDeg)) ⋆ R) m' := by
              rw [atotalJetSectorArrayAt_append, atotalJetSectorArrayAt_append, List.length_append,
                hPfxLen, hOutLen, hSlLen, ← hPtrEq]; fperm hOutM
            exact hF6 _ m' (by simp [hPfxLen, hOutLen, hSlLen]; omega) hFull fun h => by
              have hSlVal : ∀ (i : Nat) (hi : i < slice.length), atotalJetValid (slice[i]'hi) :=
                fun i hi => by
                  dsimp only [slice]; simp only [List.getElem_take, List.getElem_drop]
                  exact h.2.1 (br.sectorFirst + i) (by omega)
              have hSome : (atotalSortJetSectors slice).isSome := by
                cases hs : atotalSortJetSectors slice with
                | none =>
                    have h2 := h.2.2
                    rw [atotalSortAllBranchesAux_none_of_elem_none sectors branches b.toNat hbLt hs]
                      at h2; cases h2
                | some _ => rfl
              exact hc (hiff.mpr ⟨by omega, by omega, hSlVal, hSome⟩)
          · have hOkCond := hiff.mp hc; obtain ⟨s', hs'Eq, hs'M⟩ := hOk hc
            have hs'Len : s'.length = br.sectorDeg := by
              have hPerm := (atotal_sort_jet_sectors_sorted_perm hOkCond.2.2.1 hs'Eq).2.1; omega
            have hCurNext : (cur + BitVec.setWidth 64 (BitVec.ofNat 32 br.sectorDeg)).toNat =
                cur.toNat + br.sectorDeg := by
              rw [BitVec.toNat_add, hSdZ, Nat.mod_eq_of_lt (by omega)]
            have hFull : (AtotalJetSectorArrayAt secPtr
                ((pfx ++ s') ++ sectors.drop (cur.toNat + br.sectorDeg)) ⋆ R) m' := by
              rw [atotalJetSectorArrayAt_append, atotalJetSectorArrayAt_append, List.length_append,
                hPfxLen, hs'Len, ← hPtrEq]; fperm hs'M
            apply ih _ _ (by dsimp only; omega); dsimp only
            refine ⟨by omega, by rw [hCurNext]; omega,
              by rw [hCurNext, hb1Nat, atotalBranchSecPrefix_step branches b.toNat hbLt, ← hCurEq],
              fun k hk hkl => ?_, fun i hi hil => ?_,
              pfx ++ s', by rw [hCurNext]; simp [hPfxLen, hs'Len], ?_,
              by rw [hCurNext]; exact hFull⟩
            · by_cases hke : k = b.toNat
              · subst hke
                exact ⟨hbidEq, by rw [hsfEq, hCurEq], hsdGe2', hRange, hv0Lt', hv1Lt', hfl1, hfl7⟩
              · exact hPrevB k hk (by omega)
            · rw [hCurNext] at hil
              by_cases hilt : i < cur.toNat
              · exact hPrevVal i hi hilt
              · have hSl := hOkCond.2.2.1 (i - cur.toNat) (by omega)
                dsimp only [slice] at hSl; simp only [List.getElem_take, List.getElem_drop] at hSl
                simpa [show br.sectorFirst + (i - cur.toNat) = i by omega] using hSl
            · rw [hb1Nat, List.take_succ_eq_append_getElem hbLt, atotalSortAllBranchesAux_append,
                hPfxSome]; dsimp only [slice, br] at hs'Eq
              simp only [atotalSortAllBranchesAux, hs'Eq, List.append_nil]
      · have hbEq : b.toNat = branches.length := by omega
        rw [hbEq] at hCurEq
        exact hF6 _ ml hCurArrLen hMemL fun h =>
          hc (BitVec.eq_of_toNat_eq (by rw [hCurEq, hNS, h.1.2.2.2.2]))
      · have hbEq : b.toNat = branches.length := by omega
        have hCurFull : cur.toNat = sectors.length := by rw [hc, hNS]
        rw [hbEq] at hCurEq hPrevB hPfxSome; rw [List.take_length] at hPfxSome
        rw [hCurFull] at hPrevVal; rw [hCurFull, List.drop_length, List.append_nil] at hMemL
        have hWf : AtotalBranchesWf branches sectors.length nVBv.toNat :=
          ⟨hnbMax, hnsMax, hnvMax, fun k hk => hPrevB k hk hk, by rw [← hCurEq, hCurFull]⟩
        exact hQ 1#64 ml (Or.inl rfl)
          ⟨fun _ => ⟨hWf, fun i hi => hPrevVal i hi hi, by rw [hPfxSome]; rfl⟩, fun _ => rfl⟩
          (fun _ => ⟨pfx, hPfxSome, by omega, hMemL⟩) (fun h => absurd h (by decide))

#assert_std3 brep_atotal_sort_all_branches_wp

/-! ## 6. `brep_atotal_decompose_branch_pinch_wp` (`12`) & `decompose_cellular_pinches_wp` (`13`) -/

private theorem sectorArr_at_idx_at {p : BitVec 64} {xs : List AtotalJetSectorModel} {m : Mem 64}
    (hArr : AtotalJetSectorRoArrayAt p xs m) (k : BitVec 64) {idx : Nat}
    (hEq : k.toNat = idx) (hk : idx < xs.length) :
    AtotalJetSectorRoAt (p + k * (128 : BitVec 64)) (xs[idx]'hk) m := by
  rw [bv64_mul128_at, hEq]; exact hArr.2 idx hk

private theorem pinchTwinSlot_write {twinsPtr dstBv : BitVec 64} {baseOut cap : Nat}
    {acc : List AtotalPinchTwinModel} {R1 R : Mem 64 → Prop} {m : Mem 64}
    (tw : AtotalPinchTwinModel) (hDstEq : dstBv.toNat = baseOut + acc.length)
    (hLt : baseOut + acc.length < cap)
    (hRg : tw.branchId < 2 ^ 32 ∧ tw.slotIdx < 2 ^ 32 ∧ tw.sectorIdx < 2 ^ 32 ∧
      tw.faceId < 2 ^ 32 ∧ tw.twinSlot < 2 ^ 32 ∧ tw.twinSec < 2 ^ 32 ∧
      tw.shellPair < 2 ^ 32 ∧ atotalInI32Range tw.orient)
    (hm : (AtotalPinchTwinArrayAt (twinsPtr + BitVec.ofNat 64 (32 * baseOut)) acc ⋆
      AtotalPinchTwinSlots (twinsPtr + BitVec.ofNat 64 (32 * (baseOut + acc.length)))
        (cap - (baseOut + acc.length)) ⋆ (R1 ⋆ R)) m) :
    let p := twinsPtr + dstBv * (32 : BitVec 64)
    let m0 := storeMem m i32 p (BitVec.ofNat 32 tw.branchId)
    let m1 := storeMem m0 i32 (p + 4#64) (BitVec.ofNat 32 tw.slotIdx)
    let m2 := storeMem m1 i32 (p + 8#64) (BitVec.ofNat 32 tw.sectorIdx)
    let m3 := storeMem m2 i32 (p + 12#64) (BitVec.ofNat 32 tw.faceId)
    let m4 := storeMem m3 i32 (p + 16#64) (BitVec.ofNat 32 tw.twinSlot)
    let m5 := storeMem m4 i32 (p + 20#64) (BitVec.ofNat 32 tw.twinSec)
    let m6 := storeMem m5 i32 (p + 24#64) (BitVec.ofNat 32 tw.shellPair)
    let m7 := storeMem m6 i32 (p + 28#64) (BitVec.ofInt 32 tw.orient)
    storeOk m i32 p ∧ storeOk m0 i32 (p + 4#64) ∧ storeOk m1 i32 (p + 8#64) ∧
    storeOk m2 i32 (p + 12#64) ∧ storeOk m3 i32 (p + 16#64) ∧ storeOk m4 i32 (p + 20#64) ∧
    storeOk m5 i32 (p + 24#64) ∧ storeOk m6 i32 (p + 28#64) ∧ (∃ P, (P ⋆ R) m2) ∧
    (AtotalPinchTwinArrayAt (twinsPtr + BitVec.ofNat 64 (32 * baseOut)) (acc ++ [tw]) ⋆
     AtotalPinchTwinSlots (twinsPtr + BitVec.ofNat 64 (32 * (baseOut + (acc.length + 1))))
       (cap - (baseOut + (acc.length + 1))) ⋆ (R1 ⋆ R)) m7 := by
  rw [gen_slots_uncons (s := 32) (Sl := AtotalPinchTwinSlot) (S := AtotalPinchTwinSlots)
    (fun _ _ => rfl) hLt] at hm
  obtain ⟨mS, mRest, hu, hdj, ⟨ws, hwsL, hwsA⟩, hRest⟩ := sep_iff.mp (fperm% hm :
    (AtotalPinchTwinSlot (twinsPtr + BitVec.ofNat 64 (32 * (baseOut + acc.length))) ⋆ _) m)
  have hP : twinsPtr + dstBv * (32 : BitVec 64) =
      twinsPtr + BitVec.ofNat 64 (32 * (baseOut + acc.length)) := by rw [bv64_mul32_at, hDstEq]
  have hP2 : twinsPtr + BitVec.ofNat 64 (32 * baseOut) + BitVec.ofNat 64 (32 * acc.length) =
      twinsPtr + BitVec.ofNat 64 (32 * (baseOut + acc.length)) := by
    rw [BitVec.add_assoc]; congr 1; wnf_omega
  have hSp := sep_iff.mpr ⟨mS, mRest, hu, hdj, hwsA, hRest⟩; rw [← hP] at hSp
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, _, _, ⟨P2, h2⟩, _, h7⟩ :=
    store_array32_eight (BitVec.ofNat 32 tw.branchId) (BitVec.ofNat 32 tw.slotIdx)
      (BitVec.ofNat 32 tw.sectorIdx) (BitVec.ofNat 32 tw.faceId) (BitVec.ofNat 32 tw.twinSlot)
      (BitVec.ofNat 32 tw.twinSec) (BitVec.ofNat 32 tw.shellPair) (BitVec.ofInt 32 tw.orient)
      hwsL hSp
  refine ⟨s0, s1, s2, s3, s4, s5, s6, s7, ⟨_, by fperm h2⟩, ?_⟩
  rw [gen_arr_snoc (s := 32) (A := AtotalPinchTwinAt) (F := AtotalPinchTwinArrayAt)
    (fun _ => rfl) (fun _ _ _ => rfl), hP2, ← hP]
  rw [show baseOut + acc.length + 1 = baseOut + (acc.length + 1) by omega] at h7
  obtain ⟨ma, mb, hua, hdja, hma, hmb⟩ := sep_iff.mp h7
  have hAt : AtotalPinchTwinAt (twinsPtr + dstBv * (32 : BitVec 64)) tw ma :=
    ⟨hRg.1, hRg.2.1, hRg.2.2.1, hRg.2.2.2.1, hRg.2.2.2.2.1, hRg.2.2.2.2.2.1,
     hRg.2.2.2.2.2.2.1, hRg.2.2.2.2.2.2.2, hma⟩
  have hOut := sep_iff.mpr ⟨ma, mb, hua, hdja, hAt, hmb⟩; fperm hOut

private theorem pinchTwinArrayAt_load_sec {twinsPtr idxBv : BitVec 64} {baseOut i : Nat}
    {xs : List AtotalPinchTwinModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < xs.length) (hIdx : idxBv.toNat = baseOut + i)
    (hm : (AtotalPinchTwinArrayAt (twinsPtr + BitVec.ofNat 64 (32 * baseOut)) xs ⋆ R) m) :
    loadVal m i32 (twinsPtr + idxBv * (32 : BitVec 64) + 8#64) =
      some (BitVec.ofNat 32 (xs[i]'hi).sectorIdx) := by
  rw [atotalPinchTwinArrayAt_focus hi] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨_, _, _, _, _, _, _, _, hArr⟩, hR⟩ := sep_iff.mp
    (fperm% hm : (AtotalPinchTwinAt _ (xs[i]'hi) ⋆ _) m)
  have hSp := sep_iff.mpr ⟨m1, m2, hu, hdj, hArr, hR⟩
  have hP : twinsPtr + BitVec.ofNat 64 (32 * baseOut) + BitVec.ofNat 64 (32 * i) =
      twinsPtr + idxBv * (32 : BitVec 64) := by
    rw [bv64_mul32_at, hIdx, BitVec.add_assoc]; congr 1; wnf_omega
  rw [array32_eight_eq_at, hP] at hSp
  exact loadVal_cell32 (fperm% hSp : (cell (t := i32) (twinsPtr + idxBv * 32 + 8#64) _ ⋆ _) m)

private theorem pinchTwinArrayAt_set_pair {twinsPtr idxBv : BitVec 64} {baseOut i : Nat}
    {xs : List AtotalPinchTwinModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < xs.length) (hIdx : idxBv.toNat = baseOut + i)
    (twSlot twSec shPair : Nat) (htw : twSlot < 2 ^ 32) (hts : twSec < 2 ^ 32)
    (hsp : shPair < 2 ^ 32)
    (hm : (AtotalPinchTwinArrayAt (twinsPtr + BitVec.ofNat 64 (32 * baseOut)) xs ⋆ R) m) :
    let p := twinsPtr + idxBv * (32 : BitVec 64); let x := xs[i]'hi
    let m1 := storeMem m i32 (p + 16#64) (BitVec.ofNat 32 twSlot)
    let m2 := storeMem m1 i32 (p + 20#64) (BitVec.ofNat 32 twSec)
    let m3 := storeMem m2 i32 (p + 24#64) (BitVec.ofNat 32 shPair)
    storeOk m i32 (p + 16#64) ∧ storeOk m1 i32 (p + 20#64) ∧ storeOk m2 i32 (p + 24#64) ∧
    (AtotalPinchTwinArrayAt (twinsPtr + BitVec.ofNat 64 (32 * baseOut))
      (xs.set i { x with twinSlot := twSlot, twinSec := twSec, shellPair := shPair }) ⋆ R) m3 := by
  let x := xs[i]'hi; rw [atotalPinchTwinArrayAt_focus hi] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨h0, h1, h2, h3, _, _, _, h7, hArr⟩, hR⟩ := sep_iff.mp
    (fperm% hm : (AtotalPinchTwinAt _ x ⋆ _) m)
  have hP : twinsPtr + BitVec.ofNat 64 (32 * baseOut) + BitVec.ofNat 64 (32 * i) =
      twinsPtr + idxBv * (32 : BitVec 64) := by
    rw [bv64_mul32_at, hIdx, BitVec.add_assoc]; congr 1; wnf_omega
  have hSp := sep_iff.mpr ⟨m1, m2, hu, hdj, hArr, hR⟩; rw [array32_eight_eq_at, hP] at hSp
  obtain ⟨s4, ha4⟩ := store_cell32 (BitVec.ofNat 32 twSlot)
    (fperm% hSp : (cell (t := i32) (twinsPtr + idxBv * 32 + 16#64) _ ⋆ _) m)
  obtain ⟨s5, ha5⟩ := store_cell32 (BitVec.ofNat 32 twSec)
    (fperm% ha4 : (cell (t := i32) (twinsPtr + idxBv * 32 + 20#64) _ ⋆ _) _)
  obtain ⟨s6, ha6⟩ := store_cell32 (BitVec.ofNat 32 shPair)
    (fperm% ha5 : (cell (t := i32) (twinsPtr + idxBv * 32 + 24#64) _ ⋆ _) _)
  refine ⟨s4, s5, s6, ?_⟩; rw [atotalPinchTwinArrayAt_set hi]
  obtain ⟨ma, mb, hua, hdja, hma, hmb⟩ := sep_iff.mp (fperm% ha6 :
    ((cell (t := i32) (twinsPtr + idxBv * 32) (BitVec.ofNat 32 x.branchId) ⋆
      cell (t := i32) (twinsPtr + idxBv * 32 + 4#64) (BitVec.ofNat 32 x.slotIdx) ⋆
      cell (t := i32) (twinsPtr + idxBv * 32 + 8#64) (BitVec.ofNat 32 x.sectorIdx) ⋆
      cell (t := i32) (twinsPtr + idxBv * 32 + 12#64) (BitVec.ofNat 32 x.faceId) ⋆
      cell (t := i32) (twinsPtr + idxBv * 32 + 16#64) (BitVec.ofNat 32 twSlot) ⋆
      cell (t := i32) (twinsPtr + idxBv * 32 + 20#64) (BitVec.ofNat 32 twSec) ⋆
      cell (t := i32) (twinsPtr + idxBv * 32 + 24#64) (BitVec.ofNat 32 shPair) ⋆
      cell (t := i32) (twinsPtr + idxBv * 32 + 28#64) (BitVec.ofInt 32 x.orient)) ⋆
     (AtotalPinchTwinArrayAt (twinsPtr + BitVec.ofNat 64 (32 * baseOut)) (xs.take i) ⋆
      AtotalPinchTwinArrayAt (twinsPtr + BitVec.ofNat 64 (32 * baseOut) +
        BitVec.ofNat 64 (32 * (i + 1))) (xs.drop (i + 1)) ⋆ R)) _)
  let xN : AtotalPinchTwinModel :=
    { x with twinSlot := twSlot, twinSec := twSec, shellPair := shPair }
  have hAt : AtotalPinchTwinAt
      (twinsPtr + BitVec.ofNat 64 (32 * baseOut) + BitVec.ofNat 64 (32 * i)) xN ma :=
    ⟨h0, h1, h2, h3, htw, hts, hsp, h7, by rw [array32_eight_eq_at, hP]; exact hma⟩
  have hOut := sep_iff.mpr ⟨ma, mb, hua, hdja, hAt, hmb⟩; fperm hOut

private def OneRingSecOk (cells : List AtotalCadCell3Model) (sectors : List AtotalJetSectorModel)
    (sf j : Nat) (hidx : sf + j < sectors.length) : Prop :=
  let s := sectors[sf + j]'hidx
  s.cellBelow < cells.length ∧ s.cellAbove < cells.length ∧ s.cellBelow ≠ s.cellAbove ∧
  (cells.getD s.cellBelow default).keep3d ≤ 1 ∧ (cells.getD s.cellAbove default).keep3d ≤ 1 ∧
  atotalJetValid s ∧
  (∀ (_ : 0 < j) (hprv : sf + j - 1 < sectors.length),
    atotalJetLt (sectors[sf + j - 1]'hprv) s ∧ (sectors[sf + j - 1]'hprv).cellAbove = s.cellBelow)

private theorem atotalRingWf_of_back {cells : List AtotalCadCell3Model}
    {sectors : List AtotalJetSectorModel} {sf sd : Nat}
    (h1 : 1 ≤ cells.length) (h2 : cells.length ≤ atotalMaxCells)
    (h3 : 2 ≤ sd) (h4 : sf + sd ≤ sectors.length) (h5 : sectors.length ≤ atotalMaxSectors)
    (hPrev : ∀ (j : Nat) (_ : j < sd) (hidx : sf + j < sectors.length),
      OneRingSecOk cells sectors sf j hidx)
    (hWrap : ∀ (hlast : sf + sd - 1 < sectors.length) (hfirst : sf < sectors.length),
      (sectors[sf + sd - 1]'hlast).cellAbove = (sectors[sf]'hfirst).cellBelow) :
    AtotalBranchRingWf cells sectors sf sd := by
  refine ⟨h1, h2, h3, h4, h5, fun j hj hidx => ?_, hWrap⟩
  have hp := hPrev j hj hidx
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, fun hj1 hidx2 => ?_⟩
  have hsub : sf + (j + 1) - 1 = sf + j := by omega
  have hadd : sf + (j + 1) = sf + j + 1 := by omega
  have hStep := (hPrev (j + 1) hj1 (by omega)).2.2.2.2.2.2 (by omega) (by omega)
  simpa [hsub, hadd] using hStep

private theorem atotalPinch_snoc_pts {surv : List (Nat × AtotalJetSectorModel × Nat × Nat)}
    {acc : List AtotalPinchTwinModel} {idx kb ka : Nat} {s : AtotalJetSectorModel}
    (hLen : acc.length = surv.length)
    (hPrev : ∀ (q : Nat) (hq : q < acc.length),
      let (i, sc, k0, _) := surv.getD q (0, default, 0, 0)
      let t := acc[q]'hq
      t.branchId = sc.branchId ∧ t.slotIdx = q ∧ t.sectorIdx = i ∧
      t.faceId = sc.faceId ∧ t.orient = (if k0 == 1 then 1 else -1)) :
    let tw : AtotalPinchTwinModel :=
      { branchId := s.branchId, slotIdx := acc.length, sectorIdx := idx, faceId := s.faceId,
        twinSlot := 0, twinSec := 0, shellPair := 0, orient := if kb == 1 then 1 else -1 }
    ∀ (q : Nat) (hq : q < (acc ++ [tw]).length),
      let (i, sc, k0, _) := (surv ++ [(idx, s, kb, ka)]).getD q (0, default, 0, 0)
      let t := (acc ++ [tw])[q]'hq
      t.branchId = sc.branchId ∧ t.slotIdx = q ∧ t.sectorIdx = i ∧
      t.faceId = sc.faceId ∧ t.orient = (if k0 == 1 then 1 else -1) := by
  intro tw q hq
  by_cases hqLt : q < acc.length
  · rw [List.getElem_append_left hqLt, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
    exact hPrev q hqLt
  · have hqEq : q = acc.length := by simp at hq; omega
    subst hqEq
    rw [show (acc ++ [tw])[acc.length]'hq = tw from by simp, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), hLen, Nat.sub_self]
    simp only [List.getElem?_cons_zero, Option.getD_some]; exact ⟨rfl, hLen, rfl, rfl, rfl⟩

private theorem atotalPinch_upd_eq_res {cells : List AtotalCadCell3Model}
    {sectors : List AtotalJetSectorModel} {sf sd fk q tw sp secTw : Nat}
    {t : AtotalPinchTwinModel}
    (hq : q < (atotalDecomposeBranchPinch cells sectors sf sd).length)
    (hfk : fk = match (atotalBranchSurviving cells sectors sf sd)[0]? with
      | some (_, _, kb, _) => kb | none => 0)
    (htw : tw = atotalPairSlot (atotalDecomposeBranchPinch cells sectors sf sd).length fk q)
    (hsp : sp = atotalShellPairIdx (atotalDecomposeBranchPinch cells sectors sf sd).length fk q)
    (hsec : secTw = ((atotalBranchSurviving cells sectors sf sd).getD tw (0, default, 0, 0)).1)
    (hf : let r := (atotalDecomposeBranchPinch cells sectors sf sd)[q]'hq
      t.branchId = r.branchId ∧ t.slotIdx = r.slotIdx ∧ t.sectorIdx = r.sectorIdx ∧
      t.faceId = r.faceId ∧ t.orient = r.orient) :
    { t with twinSlot := tw, twinSec := secTw, shellPair := sp } =
      (atotalDecomposeBranchPinch cells sectors sf sd)[q]'hq := by
  have hR := atotalDecomposeBranchPinch_getElem cells sectors sf sd q hq
  have hL := atotalDecomposeBranchPinch_len cells sectors sf sd
  dsimp only at hf; rw [hR] at hf ⊢; rw [hL] at htw hsp
  rcases hopt : (atotalBranchSurviving cells sectors sf sd)[0]? with _ | ⟨_, _, kb, _⟩ <;>
    simp only [hopt] at hfk ⊢ <;> subst hfk htw hsp hsec <;>
    rcases t with ⟨_, _, _, _, _, _, _, _⟩ <;> dsimp only at hf ⊢ <;>
    rcases hf with ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> rfl

private theorem atotalPinch_pair_step_mem {cells : List AtotalCadCell3Model}
    {sectors : List AtotalJetSectorModel} {sf sd fk baseOut : Nat}
    {twinsPtr aBv bBv pair baseBv : BitVec 64} {cur : List AtotalPinchTwinModel}
    {R : Mem 64 → Prop} {ml : Mem 64}
    (hSecMax : sectors.length ≤ atotalMaxSectors) (hSfSdLe : sf + sd ≤ sectors.length)
    (hCurLen : cur.length = (atotalDecomposeBranchPinch cells sectors sf sd).length)
    (hEven : (atotalDecomposeBranchPinch cells sectors sf sd).length % 2 = 0)
    (hPairLt : pair.toNat < (atotalDecomposeBranchPinch cells sectors sf sd).length / 2)
    (hfkEq : fk = match (atotalBranchSurviving cells sectors sf sd)[0]? with
      | some (_, _, kb, _) => kb | none => 0)
    (hBaseN : baseBv.toNat = baseOut) (hFit : baseOut + cur.length < 2 ^ 64)
    (haEq : aBv.toNat = if fk = 0 then pair.toNat * 2 else pair.toNat * 2 + 1)
    (hbEq : bBv.toNat = if fk = 0 then pair.toNat * 2 + 1
      else if pair.toNat * 2 + 2 = (atotalDecomposeBranchPinch cells sectors sf sd).length
      then 0 else pair.toNat * 2 + 2)
    (hCurPts : ∀ (q : Nat) (hq : q < (atotalDecomposeBranchPinch cells sectors sf sd).length),
      let t := cur[q]'(hCurLen ▸ hq)
      let r := (atotalDecomposeBranchPinch cells sectors sf sd)[q]'hq
      t.branchId = r.branchId ∧ t.slotIdx = r.slotIdx ∧ t.sectorIdx = r.sectorIdx ∧
      t.faceId = r.faceId ∧ t.orient = r.orient ∧
      (atotalShellPairIdx (atotalDecomposeBranchPinch cells sectors sf sd).length fk q <
        pair.toNat → t = r))
    (hm : (AtotalPinchTwinArrayAt (twinsPtr + BitVec.ofNat 64 (32 * baseOut)) cur ⋆ R) ml) :
    let res := atotalDecomposeBranchPinch cells sectors sf sd
    let pa := twinsPtr + (baseBv + aBv) * (32 : BitVec 64)
    let pb := twinsPtr + (baseBv + bBv) * (32 : BitVec 64)
    ∃ secA secB : BitVec 32,
      loadVal ml i32 (pa + 8#64) = some secA ∧ loadVal ml i32 (pb + 8#64) = some secB ∧
      let m1 := storeMem ml i32 (pa + 16#64) (BitVec.setWidth 32 bBv)
      let m2 := storeMem m1 i32 (pa + 20#64) secB
      let m3 := storeMem m2 i32 (pa + 24#64) (BitVec.setWidth 32 pair)
      let m4 := storeMem m3 i32 (pb + 16#64) (BitVec.setWidth 32 aBv)
      let m5 := storeMem m4 i32 (pb + 20#64) secA
      let m6 := storeMem m5 i32 (pb + 24#64) (BitVec.setWidth 32 pair)
      storeOk ml i32 (pa + 16#64) ∧ storeOk m1 i32 (pa + 20#64) ∧ storeOk m2 i32 (pa + 24#64) ∧
      storeOk m3 i32 (pb + 16#64) ∧ storeOk m4 i32 (pb + 20#64) ∧ storeOk m5 i32 (pb + 24#64) ∧
      ∃ (cur2 : List AtotalPinchTwinModel) (hLen2 : cur2.length = res.length),
        (∀ (q : Nat) (hq : q < res.length),
          let t := cur2[q]'(hLen2 ▸ hq); let r := res[q]'hq
          t.branchId = r.branchId ∧ t.slotIdx = r.slotIdx ∧ t.sectorIdx = r.sectorIdx ∧
          t.faceId = r.faceId ∧ t.orient = r.orient ∧
          (atotalShellPairIdx res.length fk q < pair.toNat + 1 → t = r)) ∧
        (AtotalPinchTwinArrayAt (twinsPtr + BitVec.ofNat 64 (32 * baseOut)) cur2 ⋆ R) m6 := by
  let res := atotalDecomposeBranchPinch cells sectors sf sd
  let aN := if fk = 0 then pair.toNat * 2 else pair.toNat * 2 + 1
  let bN := if fk = 0 then pair.toNat * 2 + 1
    else if pair.toNat * 2 + 2 = res.length then 0 else pair.toNat * 2 + 2
  obtain ⟨haR, hbR, habNe, hSlotA, hSlotB, hShA, hShB⟩ :=
    atotalPairSlot_pair (m := res.length) (fk := fk) hEven hPairLt
  have haR' : aN < res.length := haR; have hbR' : bN < res.length := hbR
  have haC : aN < cur.length := hCurLen ▸ haR; have hbC : bN < cur.length := hCurLen ▸ hbR
  have hDa : (baseBv + aBv).toNat = baseOut + aN := by
    rw [BitVec.toNat_add, hBaseN, haEq, Nat.mod_eq_of_lt (by dsimp only [aN] at haC ⊢; omega)]
  have hDb : (baseBv + bBv).toNat = baseOut + bN := by
    rw [BitVec.toNat_add, hBaseN, hbEq, Nat.mod_eq_of_lt (by dsimp only [bN, res] at hbC ⊢; omega)]
  have hResLen : res.length = (atotalBranchSurviving cells sectors sf sd).length :=
    atotalDecomposeBranchPinch_len cells sectors sf sd
  have hResMax : res.length ≤ atotalMaxSectors := by
    have := atotalBranchSurviving_le cells sectors sf sd
    dsimp only [res, atotalMaxSectors] at hSecMax hResLen ⊢; omega
  have hSecAEq : (cur[aN]'haC).sectorIdx =
      ((atotalBranchSurviving cells sectors sf sd).getD aN (0, default, 0, 0)).1 := by
    rw [(hCurPts aN haR).2.2.1, atotalDecomposeBranchPinch_getElem cells sectors sf sd aN haR]; rfl
  have hSecBEq : (cur[bN]'hbC).sectorIdx =
      ((atotalBranchSurviving cells sectors sf sd).getD bN (0, default, 0, 0)).1 := by
    rw [(hCurPts bN hbR).2.2.1, atotalDecomposeBranchPinch_getElem cells sectors sf sd bN hbR]; rfl
  have hSecALt : (cur[aN]'haC).sectorIdx < 2 ^ 32 := by
    rw [hSecAEq]; have := atotalBranchSurviving_idx_lt cells sectors sf sd aN (by omega)
    dsimp only [atotalMaxSectors] at hSecMax; omega
  have hSecBLt : (cur[bN]'hbC).sectorIdx < 2 ^ 32 := by
    rw [hSecBEq]; have := atotalBranchSurviving_idx_lt cells sectors sf sd bN (by omega)
    dsimp only [atotalMaxSectors] at hSecMax; omega
  have hP' : pair.toNat < res.length / 2 := hPairLt
  obtain ⟨sa4, sa5, sa6, hMemA⟩ := pinchTwinArrayAt_set_pair haC hDa bN (cur[bN]'hbC).sectorIdx
    pair.toNat (by dsimp only [atotalMaxSectors] at hResMax; omega) hSecBLt
    (by dsimp only [atotalMaxSectors] at hResMax; omega) hm
  obtain ⟨sb4, sb5, sb6, hMemB⟩ := pinchTwinArrayAt_set_pair
    (by rw [List.length_set]; exact hbC) hDb aN (cur[aN]'haC).sectorIdx pair.toNat
    (by dsimp only [atotalMaxSectors] at hResMax; omega) hSecALt
    (by dsimp only [atotalMaxSectors] at hResMax; omega) hMemA
  have hTrA : BitVec.setWidth 32 aBv = BitVec.ofNat 32 aN := by rw [setWidth32_eq_ofNat32, haEq]
  have hTrB : BitVec.setWidth 32 bBv = BitVec.ofNat 32 bN := by rw [setWidth32_eq_ofNat32, hbEq]
  simp only [← hTrB, ← setWidth32_eq_ofNat32 pair, ← hTrA] at sa4 sa5 sa6 sb4 sb5 sb6 hMemB
  refine ⟨BitVec.ofNat 32 (cur[aN]'haC).sectorIdx, BitVec.ofNat 32 (cur[bN]'hbC).sectorIdx,
    pinchTwinArrayAt_load_sec haC hDa hm, pinchTwinArrayAt_load_sec hbC hDb hm,
    sa4, sa5, sa6, sb4, sb5, sb6, _, by simp [hCurLen], fun q hq => ?_, hMemB⟩
  by_cases hqb : q = bN
  · subst hqb; rw [List.getElem_set_self, List.getElem_set_ne habNe,
      atotalPinch_upd_eq_res (tw := aN) (sp := pair.toNat) hbR hfkEq hSlotB.symm hShB.symm hSecAEq
        (let h := hCurPts bN hbR; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · rw [List.getElem_set_ne (Ne.symm hqb)]
    by_cases hqa : q = aN
    · subst hqa; rw [List.getElem_set_self,
        atotalPinch_upd_eq_res (tw := bN) (sp := pair.toNat) haR hfkEq hSlotA.symm hShA.symm hSecBEq
          (let h := hCurPts aN haR; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)]
      exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
    · rw [List.getElem_set_ne (Ne.symm hqa)]; have hOld := hCurPts q hq
      refine ⟨hOld.1, hOld.2.1, hOld.2.2.1, hOld.2.2.2.1, hOld.2.2.2.2.1,
        fun hlt => hOld.2.2.2.2.2 ?_⟩
      have hneP : atotalShellPairIdx res.length fk q ≠ pair.toNat := fun he =>
        (atotalShellPairIdx_eq_pair hEven hPairLt hq he).elim hqa hqb
      dsimp only [res] at hlt hneP; omega

private theorem atotalPinch_surv_step_ne {cells : List AtotalCadCell3Model}
    {sectors : List AtotalJetSectorModel} {sf k : Nat} (hi : sf + k < sectors.length)
    (hb : (sectors[sf + k]'hi).cellBelow < cells.length)
    (ha : (sectors[sf + k]'hi).cellAbove < cells.length)
    (hne : (cells[(sectors[sf + k]'hi).cellBelow]'hb).keep3d ≠
      (cells[(sectors[sf + k]'hi).cellAbove]'ha).keep3d) :
    let s := sectors[sf + k]'hi
    atotalBranchSurviving cells sectors sf (k + 1) = atotalBranchSurviving cells sectors sf k ++
      [(sf + k, s, (cells[s.cellBelow]'hb).keep3d, (cells[s.cellAbove]'ha).keep3d)] := by
  simp only [atotalBranchSurviving, getD_eq_getElem_at hi,
    congrArg AtotalCadCell3Model.keep3d (getD_eq_getElem_at hb),
    congrArg AtotalCadCell3Model.keep3d (getD_eq_getElem_at ha), bne_iff_ne.mpr hne, ↓reduceIte]

private theorem atotalPinch_surv_step_eq {cells : List AtotalCadCell3Model}
    {sectors : List AtotalJetSectorModel} {sf k : Nat} (hi : sf + k < sectors.length)
    (hb : (sectors[sf + k]'hi).cellBelow < cells.length)
    (ha : (sectors[sf + k]'hi).cellAbove < cells.length)
    (heq : (cells[(sectors[sf + k]'hi).cellBelow]'hb).keep3d =
      (cells[(sectors[sf + k]'hi).cellAbove]'ha).keep3d) :
    atotalBranchSurviving cells sectors sf (k + 1) = atotalBranchSurviving cells sectors sf k := by
  simp only [atotalBranchSurviving, getD_eq_getElem_at hi,
    congrArg AtotalCadCell3Model.keep3d (getD_eq_getElem_at hb),
    congrArg AtotalCadCell3Model.keep3d (getD_eq_getElem_at ha), heq,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

public theorem brep_atotal_decompose_branch_pinch_wp (Γ : Env)
    (hVal : Γ.Has "brep_atotal_jet_valid" brepAtotalJetValidSpec)
    (hLt : Γ.Has "brep_atotal_jet_lt" brepAtotalJetLtSpec) :
    ∀ xs m Q X, brepAtotalDecomposeBranchPinchSpec xs m Q X →
      Func.wp Γ brep_atotal_decompose_branch_pinch.body xs m Q X := by
  dsimp [brep_atotal_decompose_branch_pinch]
  rintro ⟨cPtr, nCBv, secPtr, sfBv, sdBv, outPtr, ⟨⟩⟩ m Q X
    ⟨cells, sectors, twinsPtr, cap, baseOut, pad, R, hNC, hSecMax, hSfSdLe, hCap58, hBaseLe,
     hm, hRo, hQ⟩
  let surv := atotalBranchSurviving cells sectors sfBv.toNat sdBv.toNat
  let res := atotalDecomposeBranchPinch cells sectors sfBv.toNat sdBv.toNat
  have hResLen : res.length = surv.length := atotalDecomposeBranchPinch_len cells sectors _ _
  have hF6 : ¬ (AtotalBranchRingWf cells sectors sfBv.toNat sdBv.toNat ∧
      cap ≤ atotalMaxSectors ∧ res.length % 2 = 0) → Q (6#64, ()) m := fun hN =>
    hQ 6#64 m (Or.inr (Or.inr rfl)) (fail6_iff_at fun h => hN ⟨h.1, h.2.1, h.2.2.1⟩)
      ⟨fun h => absurd h (by decide), fun h => False.elim (hN ⟨h.1, h.2.1, h.2.2.1⟩)⟩
      (fun h => absurd h (by decide)) (fun _ => hm)
  have h0N : (0 : BitVec 64).toNat = 0 := rfl; have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have h2N : (2 : BitVec 64).toNat = 2 := rfl
  have hMaxCN : (16384 : BitVec 64).toNat = 16384 := rfl
  have h1I32 : atotalInI32Range 1 := by unfold atotalInI32Range; omega
  have hM1I32 : atotalInI32Range (-1) := by unfold atotalInI32Range; omega
  have ⟨hBufTwins, hBufCap, hBufCnt⟩ := twinBuf_load_fields (fperm% hm :
    (AtotalTwinBufAt outPtr twinsPtr cap baseOut pad ⋆ _) m)
  have hCapN : (BitVec.ofNat 64 cap).toNat = cap := bv64_ofNat_toNat_at (by omega)
  have hBaseN : (BitVec.ofNat 64 baseOut).toNat = baseOut := bv64_ofNat_toNat_at (by omega)
  have ⟨hArrC, hArrSec⟩ := hRo m _ (fperm% hm)
  unfold Func.wp brep_atotal_decompose_branch_pinch_body
  c0_hfast_nogrp; apply wp_load64_at hBufCap; c0_hfast_nogrp
  apply wp_load64_at hBufCnt; c0_hfast_nogrp
  · exact hF6 fun h => by have := h.1.1; rw [← hNC, hc] at this; omega
  · exact hF6 fun h => by have := h.1.2.1; dsimp only [atotalMaxCells] at this; omega
  · exact hF6 fun h => by have := h.1.2.2.1; omega
  · exact hF6 fun h => by have := h.1.2.2.2.1; dsimp only [atotalMaxSectors] at hSecMax; omega
  · rename_i _ _ _ hsdLe
    have hsub : ((16384 : BitVec 64) - sdBv).toNat = 16384 - sdBv.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hMaxCN]
    dsimp only [atotalMaxSectors] at hSecMax; omega
  · exact hF6 fun h => by have := h.2.1; dsimp only [atotalMaxSectors] at this; omega
  · omega
  · rename_i hncNe0 hncLe hsdGe2 hsdLe _ hcapLe
    have hncPos : 1 ≤ cells.length := by
      have : nCBv.toNat ≠ 0 := fun h0 => hncNe0 (BitVec.eq_of_toNat_eq (by omega)); omega
    have hncMax : cells.length ≤ atotalMaxCells := by dsimp only [atotalMaxCells]; omega
    have hsdGe2' : 2 ≤ sdBv.toNat := by omega
    have hcapMax : cap ≤ atotalMaxSectors := by dsimp only [atotalMaxSectors]; omega
    clear hncNe0 hncLe hsdGe2 hsdLe hcapLe hc
    floop_inv
      (inv := fun (mBv, fkBv, k, ()) ml => ml = m ∧ k.toNat ≤ sdBv.toNat ∧
        let sK := atotalBranchSurviving cells sectors sfBv.toNat k.toNat
        mBv.toNat = sK.length ∧
        fkBv.toNat = (match sK[0]? with | some (_, _, kb, _) => kb | none => 0) ∧
        ∀ (j : Nat) (_ : j < k.toNat) (hidx : sfBv.toNat + j < sectors.length),
          OneRingSecOk cells sectors sfBv.toNat j hidx)
      (μ := fun (_, _, k, ()) => sdBv.toNat - k.toNat)
    · fjump; exact ⟨rfl, by omega, by rw [h0N]; rfl, by rw [h0N]; rfl, fun _ hj => by omega⟩
    · rename_i ih1 hkLe hmEq hfkEq hPrev1; c0_hfast_nogrp
      · have hkLt : k.toNat < sdBv.toNat := by omega
        have hk1Nat := bv64_add1_toNat_at (x := k) (by omega)
        have hIdxNat : (sfBv + k).toNat = sfBv.toNat + k.toNat := by
          rw [BitVec.toNat_add,
            Nat.mod_eq_of_lt (by dsimp only [atotalMaxSectors] at hSecMax; omega)]
        have hIdxLt : sfBv.toNat + k.toNat < sectors.length := by omega
        let s := sectors[sfBv.toNat + k.toNat]'hIdxLt
        have hSec : AtotalJetSectorRoAt _ s m :=
          sectorArr_at_idx_at hArrSec (sfBv + k) hIdxNat hIdxLt
        have hcb32 := hSec.1.2.2.2.2.2.2.2.1; have hca32 := hSec.1.2.2.2.2.2.2.2.2.1
        have hCbZ := bv32_zext64_toNat_at s.cellBelow hcb32
        have hCaZ := bv32_zext64_toNat_at s.cellAbove hca32
        apply wp_load32_at hSec.2.2.2.2.2.2.2.1; c0_hfast_nogrp
        apply wp_load32_at hSec.2.2.2.2.2.2.2.2.1; c0_hfast_nogrp
        · exact hF6 fun h => by
            have := (h.1.2.2.2.2.2.1 k.toNat hkLt hIdxLt).1; dsimp only [s] at *; omega
        · exact hF6 fun h => by
            have := (h.1.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2.1; dsimp only [s] at *; omega
        · exact hF6 fun h =>
            (h.1.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2.2.1 ((zext32_eq_iff_at hcb32 hca32).mp hc)
        · rename_i hcbLt hcaLt
          have hcbOk : s.cellBelow < cells.length := by omega
          have hcaOk : s.cellAbove < cells.length := by omega
          have hcbNe : s.cellBelow ≠ s.cellAbove := fun he =>
            hc ((zext32_eq_iff_at hcb32 hca32).mpr he)
          have hCB := cell3Arr_at_idx_at hArrC _ hCbZ hcbOk
          have hCA := cell3Arr_at_idx_at hArrC _ hCaZ hcaOk
          have hkb32 := hCB.1.2.2.2.2.2.2.2.2.2.2.2.1; have hka32 := hCA.1.2.2.2.2.2.2.2.2.2.2.2.1
          have hKbGet : (cells.getD s.cellBelow default).keep3d =
              (cells[s.cellBelow]'hcbOk).keep3d := congrArg (·.keep3d) (getD_eq_getElem_at hcbOk)
          have hKaGet : (cells.getD s.cellAbove default).keep3d =
              (cells[s.cellAbove]'hcaOk).keep3d := congrArg (·.keep3d) (getD_eq_getElem_at hcaOk)
          apply wp_load32_at hCB.2.2.2.2.2.2.2.2.2.2.2.2.1; c0_hfast_nogrp
          apply wp_load32_at hCA.2.2.2.2.2.2.2.2.2.2.2.2.1; c0_hfast_nogrp
          · exact hF6 fun h => by
              have := (h.1.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2.2.2.1; rw [hKbGet] at this; omega
          · exact hF6 fun h => by
              have := (h.1.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2.2.2.2.1; rw [hKaGet] at this; omega
          · rename_i hkbLe
            have hkbOk : (cells[s.cellBelow]'hcbOk).keep3d ≤ 1 := by omega
            have hkaOk : (cells[s.cellAbove]'hcaOk).keep3d ≤ 1 := by omega
            apply wp_call_of_spec; apply hVal; dsimp only [vals, Arg.val, brepAtotalJetValidSpec]
            refine ⟨s, hSec, fun rcV _ hiffV => ?_⟩; c0_hfast_nogrp
            · exact hF6 fun h => hc (hiffV.mpr (h.1.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2.2.2.2.2.1)
            · have hsVal := hiffV.mp hc
              apply wp_join_group (ts := []) (P := fun () ml1 => m = ml1 ∧
                ∀ (_ : 0 < k.toNat) (hprv : sfBv.toNat + k.toNat - 1 < sectors.length),
                  atotalJetLt (sectors[sfBv.toNat + k.toNat - 1]'hprv) s ∧
                  (sectors[sfBv.toNat + k.toNat - 1]'hprv).cellAbove = s.cellBelow)
              · rintro _Jk ⟨⟩ ml1 ⟨rfl, hPrvOk⟩; dsimp only [Blocks.get_here]
                apply wp_join_group (ts := [i64, i64]) (P := fun (mN, fkN, ()) ml2 => m = ml2 ∧
                  let sN := atotalBranchSurviving cells sectors sfBv.toNat (k.toNat + 1)
                  mN.toNat = sN.length ∧
                  fkN.toNat = (match sN[0]? with | some (_, _, kb, _) => kb | none => 0))
                · rintro _Jm ⟨mN, fkN, ⟨⟩⟩ ml2 ⟨rfl, hmN, hfkN⟩
                  dsimp only [Blocks.get_here]; c0_hfast_nogrp; apply ih1 _ _ (by dsimp only; omega)
                  dsimp only; refine ⟨rfl, by omega, by rw [hk1Nat]; exact hmN,
                    by rw [hk1Nat]; exact hfkN, fun j hj hidx' => ?_⟩
                  by_cases hje : j = k.toNat
                  · subst hje; exact ⟨hcbOk, hcaOk, hcbNe, by rw [hKbGet]; exact hkbOk,
                      by rw [hKaGet]; exact hkaOk, hsVal, hPrvOk⟩
                  · exact hPrev1 j (by omega) hidx'
                · intro _Jm _hJm; c0_hfast_nogrp
                  · have hStepS := atotalPinch_surv_step_ne hIdxLt hcbOk hcaOk
                      (fun he => hc ((zext32_eq_iff_at hkb32 hka32).mpr he))
                    have hmLenLe := atotalBranchSurviving_le cells sectors sfBv.toNat k.toNat
                    have hm1Nat := bv64_add1_toNat_at (x := mBv)
                      (by dsimp only [atotalMaxSectors] at hSecMax; omega)
                    apply wp_join_group (ts := [i64]) (P := fun (fkN, ()) ml2 => m = ml2 ∧
                      fkN.toNat = (match (atotalBranchSurviving cells sectors sfBv.toNat
                        (k.toNat + 1))[0]? with | some (_, _, kb, _) => kb | none => 0))
                    · rintro _Jfk ⟨fkN, ⟨⟩⟩ ml2 ⟨rfl, hfkN⟩
                      dsimp only [Blocks.get_here]; c0_hfast_nogrp; apply _hJm
                      exact ⟨rfl, by rw [hStepS, List.length_append, List.length_singleton]; omega,
                        hfkN⟩
                    · intro _Jfk _hJfk; c0_hfast_nogrp
                      · apply _hJfk; refine ⟨rfl, ?_⟩; rw [hStepS]
                        cases hlst : atotalBranchSurviving cells sectors sfBv.toNat k.toNat with
                        | nil => exact bv32_zext64_toNat_at _ hkb32
                        | cons _ _ => rw [hlst] at hmEq; simp [hc] at hmEq
                      · apply _hJfk; refine ⟨rfl, ?_⟩; rw [hStepS]
                        cases hlst : atotalBranchSurviving cells sectors sfBv.toNat k.toNat with
                        | nil =>
                            rw [hlst] at hmEq
                            exact absurd (BitVec.eq_of_toNat_eq (by rw [hmEq]; rfl)) hc
                        | cons _ _ => rw [hlst] at hfkEq; exact hfkEq
                  · have hStepS := atotalPinch_surv_step_eq hIdxLt hcbOk hcaOk
                      ((zext32_eq_iff_at hkb32 hka32).mp hc)
                    apply _hJm; exact ⟨rfl, by rw [hStepS]; exact hmEq, by rw [hStepS]; exact hfkEq⟩
              · intro _Jk _hJk; c0_hfast_nogrp
                · have hPrvNat : (sfBv + k - (1 : BitVec 64)).toNat = sfBv.toNat + k.toNat - 1 := by
                    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hIdxNat, h1N]
                  have hPrvLt : sfBv.toNat + k.toNat - 1 < sectors.length := by omega
                  have hSecP := sectorArr_at_idx_at hArrSec (sfBv + k - (1 : BitVec 64)) hPrvNat
                    hPrvLt
                  have hPrvVal : atotalJetValid (sectors[sfBv.toNat + k.toNat - 1]'hPrvLt) := by
                    simpa [show sfBv.toNat + (k.toNat - 1) = sfBv.toNat + k.toNat - 1 by omega]
                      using (hPrev1 (k.toNat - 1) (by omega) (by omega)).2.2.2.2.2.1
                  apply wp_call_of_spec; apply hLt; dsimp only [vals, Arg.val, brepAtotalJetLtSpec]
                  refine ⟨sectors[sfBv.toNat + k.toNat - 1]'hPrvLt, s, hSecP, hSec, hPrvVal, hsVal,
                    fun rcL _ hiffL => ?_⟩; c0_hfast_nogrp
                  · exact hF6 fun h => by
                      have h1 := ((h.1.2.2.2.2.2.1 (k.toNat - 1) (by omega) (by omega)).2.2.2.2.2.2
                        (by omega) (by omega)).1
                      exact hc (hiffL.mpr (by
                        simpa [show sfBv.toNat + (k.toNat - 1) + 1 = sfBv.toNat + k.toNat by omega,
                          Nat.add_sub_assoc (by omega : 1 ≤ k.toNat)] using h1))
                  · have hltOk := hiffL.mp hc; have hpca32 := hSecP.1.2.2.2.2.2.2.2.2.1
                    apply wp_load32_at hSecP.2.2.2.2.2.2.2.2.1; c0_hfast_nogrp
                    · exact hF6 fun h => by
                        have h2 := ((h.1.2.2.2.2.2.1 (k.toNat - 1) (by omega)
                          (by omega)).2.2.2.2.2.2 (by omega) (by omega)).2
                        have hsub : sfBv.toNat + (k.toNat - 1) + 1 = sfBv.toNat + k.toNat := by
                          omega
                        exact hc ((zext32_eq_iff_at hpca32 hcb32).mpr (by
                          simpa [hsub, Nat.add_sub_assoc (by omega : 1 ≤ k.toNat)] using h2))
                    · apply _hJk
                      exact ⟨rfl, fun _ _ => ⟨hltOk, (zext32_eq_iff_at hpca32 hcb32).mp hc⟩⟩
                · apply _hJk; exact ⟨rfl, fun _ _ => by omega⟩
      · have hkEq : k.toNat = sdBv.toNat := by omega
        rw [hkEq] at hmEq hfkEq hPrev1
        have hLastNat : (sfBv + sdBv - (1 : BitVec 64)).toNat = sfBv.toNat + sdBv.toNat - 1 := by
          have ha : (sfBv + sdBv).toNat = sfBv.toNat + sdBv.toNat := by
            rw [BitVec.toNat_add,
              Nat.mod_eq_of_lt (by dsimp only [atotalMaxSectors] at hSecMax; omega)]
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), ha, h1N]
        have hLastLt : sfBv.toNat + sdBv.toNat - 1 < sectors.length := by omega
        have hFirstLt : sfBv.toNat < sectors.length := by omega
        have hSecLast :=
          sectorArr_at_idx_at hArrSec (sfBv + sdBv - (1 : BitVec 64)) hLastNat hLastLt
        have hSecFirst := sectorArr_at_idx_at hArrSec sfBv rfl hFirstLt
        have hlca32 := hSecLast.1.2.2.2.2.2.2.2.2.1; have hfcb32 := hSecFirst.1.2.2.2.2.2.2.2.1
        have hSubCap : (BitVec.ofNat 64 cap - BitVec.ofNat 64 baseOut).toNat = cap - baseOut := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hCapN, hBaseN]; omega)),
            hCapN, hBaseN]
        have hResEqM : res.length = mBv.toNat := by dsimp only [surv] at hResLen; omega
        apply wp_load32_at hSecLast.2.2.2.2.2.2.2.2.1; c0_hfast_nogrp
        apply wp_load32_at hSecFirst.2.2.2.2.2.2.2.1; c0_hfast_nogrp
        · exact hF6 fun h => hc ((zext32_eq_iff_at hlca32 hfcb32).mpr
            (h.1.2.2.2.2.2.2 hLastLt hFirstLt))
        · exact hF6 fun h =>
            hc ((bv64_and1_eq_zero_iff_at mBv).mpr (by rw [hmEq, ← hResLen]; exact h.2.2))
        · rename_i hWrapBv hEvenBv
          exact hQ 5#64 m (Or.inr (Or.inl rfl))
            ⟨fun h => absurd h (by decide), fun h => by dsimp only [res] at hResEqM; omega⟩
            ⟨fun _ => ⟨atotalRingWf_of_back hncPos hncMax hsdGe2' hSfSdLe hSecMax hPrev1
                fun _ _ => (zext32_eq_iff_at hlca32 hfcb32).mp hWrapBv,
              hcapMax, by rw [hResLen, ← hmEq]; exact (bv64_and1_eq_zero_iff_at mBv).mp hEvenBv,
              by dsimp only [res] at hResEqM; omega⟩, fun _ => rfl⟩
            (fun h => absurd h (by decide)) (fun _ => hm)
        · rename_i hWrapBv hEvenBv
          have hRingWf := atotalRingWf_of_back hncPos hncMax hsdGe2' hSfSdLe hSecMax hPrev1
            fun _ _ => (zext32_eq_iff_at hlca32 hfcb32).mp hWrapBv
          have hEven : res.length % 2 = 0 := by
            rw [hResLen, ← hmEq]; exact (bv64_and1_eq_zero_iff_at mBv).mp hEvenBv
          have hFitCap : baseOut + res.length ≤ cap := by omega
          apply wp_load64_at hBufTwins; c0_hfast_nogrp
          floop_inv
            (inv := fun (k2, pBv, ()) ml => k2.toNat ≤ sdBv.toNat ∧
              let sK := atotalBranchSurviving cells sectors sfBv.toNat k2.toNat
              pBv.toNat = sK.length ∧ ∃ acc : List AtotalPinchTwinModel, acc.length = sK.length ∧
                (∀ (q : Nat) (hq : q < acc.length),
                  let (idx, s, kb, _) := sK.getD q (0, default, 0, 0); let t := acc[q]'hq
                  t.branchId = s.branchId ∧ t.slotIdx = q ∧ t.sectorIdx = idx ∧
                  t.faceId = s.faceId ∧ t.orient = (if kb == 1 then 1 else -1)) ∧
                (AtotalTwinBufAt outPtr twinsPtr cap baseOut pad ⋆
                 AtotalPinchTwinArrayAt (twinsPtr + BitVec.ofNat 64 (32 * baseOut)) acc ⋆
                 AtotalPinchTwinSlots (twinsPtr + BitVec.ofNat 64 (32 * (baseOut + acc.length)))
                   (cap - (baseOut + acc.length)) ⋆ R) ml)
            (μ := fun (k2, _, ()) => sdBv.toNat - k2.toNat)
          · fjump; refine ⟨by omega, by rw [h0N]; rfl, [], rfl, fun _ hq => by simp at hq, ?_⟩
            simp only [AtotalPinchTwinArrayAt, List.length_nil, Nat.add_zero]; fperm hm
          · rename_i ml ih2 hk2Le hpEq acc hAccLen hAccPts hMem2
            have ⟨hArrC2, hArrSec2⟩ := hRo ml _ (fperm% hMem2); c0_hfast_nogrp
            · have hk2Lt : k2.toNat < sdBv.toNat := by omega
              have hk21Nat := bv64_add1_toNat_at (x := k2) (by omega)
              have hIdxNat : (sfBv + k2).toNat = sfBv.toNat + k2.toNat := by
                rw [BitVec.toNat_add,
                  Nat.mod_eq_of_lt (by dsimp only [atotalMaxSectors] at hSecMax; omega)]
              have hIdxLt : sfBv.toNat + k2.toNat < sectors.length := by omega
              have hOkS := hRingWf.2.2.2.2.2.1 k2.toNat hk2Lt hIdxLt
              let s := sectors[sfBv.toNat + k2.toNat]'hIdxLt
              have hSec := sectorArr_at_idx_at hArrSec2 (sfBv + k2) hIdxNat hIdxLt
              have hcb32 := hSec.1.2.2.2.2.2.2.2.1; have hca32 := hSec.1.2.2.2.2.2.2.2.2.1
              have hfid32 := hSec.1.2.2.2.2.2.2.2.2.2.1
              have hbid32 := hSec.1.2.2.2.2.2.2.2.2.2.2.2.1
              have hCB := cell3Arr_at_idx_at hArrC2 _
                (bv32_zext64_toNat_at s.cellBelow hcb32) hOkS.1
              have hCA := cell3Arr_at_idx_at hArrC2 _
                (bv32_zext64_toNat_at s.cellAbove hca32) hOkS.2.1
              have hkb32 := hCB.1.2.2.2.2.2.2.2.2.2.2.2.1
              have hka32 := hCA.1.2.2.2.2.2.2.2.2.2.2.2.1
              apply wp_load32_at hSec.2.2.2.2.2.2.2.1; c0_hfast_nogrp
              apply wp_load32_at hSec.2.2.2.2.2.2.2.2.1; c0_hfast_nogrp
              apply wp_load32_at hCB.2.2.2.2.2.2.2.2.2.2.2.2.1; c0_hfast_nogrp
              apply wp_load32_at hCA.2.2.2.2.2.2.2.2.2.2.2.2.1; c0_hfast_nogrp
              apply wp_join_group (ts := [i64]) (P := fun (pN, ()) mlN =>
                let sN := atotalBranchSurviving cells sectors sfBv.toNat (k2.toNat + 1)
                pN.toNat = sN.length ∧ ∃ accN : List AtotalPinchTwinModel, accN.length = sN.length ∧
                  (∀ (q : Nat) (hq : q < accN.length),
                    let (idx, s', kb', _) := sN.getD q (0, default, 0, 0); let t := accN[q]'hq
                    t.branchId = s'.branchId ∧ t.slotIdx = q ∧ t.sectorIdx = idx ∧
                    t.faceId = s'.faceId ∧ t.orient = (if kb' == 1 then 1 else -1)) ∧
                  (AtotalTwinBufAt outPtr twinsPtr cap baseOut pad ⋆
                   AtotalPinchTwinArrayAt (twinsPtr + BitVec.ofNat 64 (32 * baseOut)) accN ⋆
                   AtotalPinchTwinSlots (twinsPtr + BitVec.ofNat 64 (32 * (baseOut + accN.length)))
                     (cap - (baseOut + accN.length)) ⋆ R) mlN)
              · rintro _Jp ⟨pN, ⟨⟩⟩ mlN ⟨hpN, accN, hLenN, hPtsN, hMemN⟩
                dsimp only [Blocks.get_here]; c0_hfast_nogrp; apply ih2 _ _ (by dsimp only; omega)
                dsimp only; exact ⟨by omega, by rw [hk21Nat]; exact hpN, accN,
                  by rw [hk21Nat]; exact hLenN, by rw [hk21Nat]; exact hPtsN, hMemN⟩
              · intro _Jp _hJp; c0_hfast_nogrp
                · have hStepS := atotalPinch_surv_step_ne hIdxLt hOkS.1 hOkS.2.1
                    (fun he => hc ((zext32_eq_iff_at hkb32 hka32).mpr he))
                  have hMonLe := atotalBranchSurviving_mono cells sectors sfBv.toNat
                    (a := k2.toNat + 1) (b := sdBv.toNat) (by omega)
                  have hAccLtCap : baseOut + acc.length < cap := by
                    rw [hStepS, List.length_append, List.length_singleton] at hMonLe; omega
                  have hDstEq : (BitVec.ofNat 64 baseOut + pBv).toNat = baseOut + acc.length := by
                    rw [BitVec.toNat_add, hBaseN, hpEq, ← hAccLen, Nat.mod_eq_of_lt (by omega)]
                  have hp1Nat := bv64_add1_toNat_at (x := pBv) (by omega)
                  let twOut : AtotalPinchTwinModel :=
                    { branchId := s.branchId, slotIdx := acc.length,
                      sectorIdx := sfBv.toNat + k2.toNat, faceId := s.faceId,
                      twinSlot := 0, twinSec := 0, shellPair := 0,
                      orient := if (cells[s.cellBelow]'hOkS.1).keep3d == 1 then 1 else -1 }
                  have hTwRg : twOut.branchId < 2 ^ 32 ∧ twOut.slotIdx < 2 ^ 32 ∧
                      twOut.sectorIdx < 2 ^ 32 ∧ twOut.faceId < 2 ^ 32 ∧ twOut.twinSlot < 2 ^ 32 ∧
                      twOut.twinSec < 2 ^ 32 ∧ twOut.shellPair < 2 ^ 32 ∧
                      atotalInI32Range twOut.orient := by
                    dsimp only [twOut]
                    exact ⟨hbid32, by dsimp only [atotalMaxSectors] at hcapMax; omega,
                      by dsimp only [atotalMaxSectors] at hSecMax; omega, hfid32, by omega,
                      by omega, by omega, by split <;> assumption⟩
                  obtain ⟨s0, s1, s2', s3, s4, s5, s6, s7, ⟨P2, hP2⟩, hWr⟩ :=
                    pinchTwinSlot_write (R1 := AtotalTwinBufAt outPtr twinsPtr cap baseOut pad)
                      twOut hDstEq hAccLtCap hTwRg (fperm% hMem2)
                  have hBidTr := setWidth32_ofNat64 s.branchId
                  have hpTr : BitVec.setWidth 32 pBv = BitVec.ofNat 32 acc.length := by
                    rw [setWidth32_eq_ofNat32, hpEq, hAccLen]
                  have hIdxTr : BitVec.setWidth 32 (sfBv + k2) =
                      BitVec.ofNat 32 (sfBv.toNat + k2.toNat) := by
                    rw [setWidth32_eq_ofNat32, hIdxNat]
                  simp only [twOut, ← hBidTr, ← hpTr, ← hIdxTr] at s0 s1 s2' s3 s4 s5 s6 s7 hP2 hWr
                  have lfid2 := (sectorArr_at_idx_at (hRo _ _ hP2).2 (sfBv + k2) hIdxNat
                    hIdxLt).2.2.2.2.2.2.2.2.2.1
                  apply wp_load64_at hSec.2.2.2.2.2.2.2.2.2.2.2.2.1; c0_hfast_nogrp
                  apply wp_store32_at s0; c0_hfast_nogrp; apply wp_store32_at s1; c0_hfast_nogrp
                  apply wp_store32_at s2'; c0_hfast_nogrp; apply wp_load32_at lfid2; c0_hfast_nogrp
                  apply wp_store32_at s3; c0_hfast_nogrp; apply wp_store32_at s4; c0_hfast_nogrp
                  apply wp_store32_at s5; c0_hfast_nogrp; apply wp_store32_at s6; c0_hfast_nogrp
                  let pT := twinsPtr + (BitVec.ofNat 64 baseOut + pBv) * 32
                  let m6T := storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem ml
                    i32 pT (BitVec.setWidth 32 (BitVec.ofNat 64 s.branchId)))
                    i32 (pT + 4#64) (BitVec.setWidth 32 pBv))
                    i32 (pT + 8#64) (BitVec.setWidth 32 (sfBv + k2)))
                    i32 (pT + 12#64) (BitVec.ofNat 32 s.faceId))
                    i32 (pT + 16#64) 0#32) i32 (pT + 20#64) 0#32) i32 (pT + 24#64) 0#32
                  apply wp_join_group (ts := []) (P := fun () ml7 =>
                    ml7 = storeMem m6T i32 (pT + 28#64) (BitVec.ofInt 32
                      (if (cells[s.cellBelow]'hOkS.1).keep3d == 1 then 1 else -1)))
                  · rintro _J7 ⟨⟩ ml7 rfl; dsimp only [Blocks.get_here]; c0_hfast_nogrp; apply _hJp
                    refine ⟨by rw [hStepS, List.length_append, List.length_singleton]; omega,
                      acc ++ [twOut], by rw [hStepS]; simp [hAccLen],
                      by rw [hStepS]; exact atotalPinch_snoc_pts hAccLen hAccPts,
                      by rw [List.length_append, List.length_singleton]; fperm hWr⟩
                  · intro _J7 _hJ7; c0_hfast_nogrp
                    · simp only [show (cells[s.cellBelow]'hOkS.1).keep3d = 1 by
                        have := (zext32_eq_bv_iff_at hkb32).mp hc; omega,
                        beq_self_eq_true, ↓reduceIte] at _hJ7
                      apply wp_store32_at s7; c0_hfast_nogrp; apply _hJ7; rfl
                    · have hkbNe1 : (cells[s.cellBelow]'hOkS.1).keep3d ≠ 1 := fun h1 =>
                        hc ((zext32_eq_bv_iff_at hkb32).mpr (by rw [h1N]; exact h1))
                      simp only [beq_eq_false_iff_ne.mpr hkbNe1, Bool.false_eq_true,
                        ↓reduceIte] at _hJ7
                      have hM1Tr : BitVec.setWidth 32 ((0 : BitVec 64) - 1) =
                          BitVec.ofInt 32 (-1) := rfl
                      rw [← hM1Tr] at _hJ7; apply wp_store32_at s7; c0_hfast_nogrp; apply _hJ7; rfl
                · have hStepS := atotalPinch_surv_step_eq hIdxLt hOkS.1 hOkS.2.1
                    ((zext32_eq_iff_at hkb32 hka32).mp hc)
                  apply _hJp; exact ⟨by rw [hStepS]; exact hpEq, acc, by rw [hStepS]; exact hAccLen,
                    by rw [hStepS]; exact hAccPts, hMem2⟩
            · have hk2Eq : k2.toNat = sdBv.toNat := by omega
              rw [hk2Eq] at hpEq hAccLen hAccPts
              have hHalfEq : (mBv >>> (1 : Nat)).toNat = res.length / 2 := by
                rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one, hmEq, hResLen]
              floop_inv
                (inv := fun (pair, ()) ml3 => pair.toNat ≤ res.length / 2 ∧
                  ∃ (cur : List AtotalPinchTwinModel) (hLen : cur.length = res.length),
                    (∀ (q : Nat) (hq : q < res.length),
                      let t := cur[q]'(hLen ▸ hq); let r := res[q]'hq
                      t.branchId = r.branchId ∧ t.slotIdx = r.slotIdx ∧ t.sectorIdx = r.sectorIdx ∧
                      t.faceId = r.faceId ∧ t.orient = r.orient ∧
                      (atotalShellPairIdx res.length fkBv.toNat q < pair.toNat → t = r)) ∧
                    (AtotalTwinBufAt outPtr twinsPtr cap baseOut pad ⋆
                     AtotalPinchTwinArrayAt (twinsPtr + BitVec.ofNat 64 (32 * baseOut)) cur ⋆
                     AtotalPinchTwinSlots (twinsPtr + BitVec.ofNat 64 (32 * (baseOut + res.length)))
                       (cap - (baseOut + res.length)) ⋆ R) ml3)
                (μ := fun (pair, ()) => res.length / 2 - pair.toNat)
              · fjump
                refine ⟨by omega, acc, by dsimp only [surv] at hResLen; omega, fun q hq => ?_,
                  by rw [hAccLen, ← hResLen] at hMem2; exact hMem2⟩
                have hResQ := atotalDecomposeBranchPinch_getElem cells sectors sfBv.toNat sdBv.toNat
                  q hq
                have hPtsQ := hAccPts q (by dsimp only [surv] at hResLen; omega)
                dsimp only [res, surv] at hResQ hPtsQ ⊢; rw [hResQ]
                exact ⟨hPtsQ.1, hPtsQ.2.1, hPtsQ.2.2.1, hPtsQ.2.2.2.1, hPtsQ.2.2.2.2,
                  fun _ => by omega⟩
              · rename_i ml3 ih3 hPairLe cur hCurLen hCurPts hMem3; c0_hfast_nogrp
                · have hPairLt : pair.toNat < res.length / 2 := by rw [hHalfEq] at hc; omega
                  have hPair1Nat := bv64_add1_toNat_at (x := pair) (by omega)
                  have hP2Nat : (pair * (2 : BitVec 64)).toNat = pair.toNat * 2 := by
                    rw [BitVec.toNat_mul, h2N, Nat.mod_eq_of_lt (by omega)]
                  let aNat := if fkBv.toNat = 0 then pair.toNat * 2 else pair.toNat * 2 + 1
                  let bNat := if fkBv.toNat = 0 then pair.toNat * 2 + 1
                    else if pair.toNat * 2 + 2 = res.length then 0 else pair.toNat * 2 + 2
                  apply wp_join_group (ts := [i64, i64])
                    (P := fun (aBv, bBv, ()) ml4 => ml4 = ml3 ∧ aBv.toNat = aNat ∧ bBv.toNat = bNat)
                  · rintro _Jab ⟨aBv, bBv, ⟨⟩⟩ ml4 ⟨rfl, haEq, hbEq⟩
                    dsimp only [Blocks.get_here]; c0_hfast_nogrp
                    obtain ⟨_, _, lsa, lsb, sa4, sa5, sa6, sb4, sb5, sb6, cur2, hLen2,
                      hPts2, hMemB⟩ := atotalPinch_pair_step_mem hSecMax hSfSdLe hCurLen hEven
                        hPairLt hfkEq hBaseN (by omega) haEq hbEq hCurPts (fperm% hMem3)
                    apply wp_load32_at lsa; c0_hfast_nogrp; apply wp_load32_at lsb; c0_hfast_nogrp
                    apply wp_store32_at sa4; c0_hfast_nogrp; apply wp_store32_at sa5; c0_hfast_nogrp
                    apply wp_store32_at sa6; c0_hfast_nogrp; apply wp_store32_at sb4; c0_hfast_nogrp
                    apply wp_store32_at sb5; c0_hfast_nogrp; apply wp_store32_at sb6; c0_hfast_nogrp
                    apply ih3 _ _ (by dsimp only; omega); dsimp only
                    exact ⟨by omega, cur2, hLen2, by rw [hPair1Nat]; exact hPts2, by fperm hMemB⟩
                  · intro _Jab _hJab; c0_hfast_nogrp
                    · have hfkNe0 : fkBv.toNat ≠ 0 := fun h0 =>
                        hc (BitVec.eq_of_toNat_eq (by rw [h0, h0N]))
                      have hA1Nat : (pair * (2 : BitVec 64) + (1 : BitVec 64)).toNat =
                          pair.toNat * 2 + 1 := by
                        rw [BitVec.toNat_add, hP2Nat, h1N, Nat.mod_eq_of_lt (by omega)]
                      have hB1Nat : (pair * (2 : BitVec 64) + (1 : BitVec 64) +
                          (1 : BitVec 64)).toNat = pair.toNat * 2 + 2 := by
                        rw [BitVec.toNat_add, hA1Nat, h1N, Nat.mod_eq_of_lt (by omega)]
                      apply wp_join_group (ts := [i64])
                        (P := fun (bBv, ()) ml4 => ml4 = ml3 ∧ bBv.toNat = bNat)
                      · rintro _Jb ⟨bBv, ⟨⟩⟩ ml4 ⟨rfl, hbEq⟩
                        dsimp only [Blocks.get_here]; c0_hfast_nogrp; apply _hJab
                        exact ⟨rfl,
                          by dsimp only [aNat]; simp only [hfkNe0, ↓reduceIte]; exact hA1Nat, hbEq⟩
                      · intro _Jb _hJb; c0_hfast_nogrp
                        · have hEqM : pair.toNat * 2 + 2 = res.length := by
                            have hn := congrArg BitVec.toNat hc
                            rw [hB1Nat, hmEq, ← hResLen] at hn; exact hn
                          apply _hJb; exact ⟨rfl,
                            by dsimp only [bNat]; simp only [hfkNe0, hEqM, ↓reduceIte]; rfl⟩
                        · have hNeM : pair.toNat * 2 + 2 ≠ res.length := fun heq =>
                            hc (BitVec.eq_of_toNat_eq (by rw [hB1Nat, hmEq, ← hResLen]; exact heq))
                          apply _hJb; exact ⟨rfl, by
                            dsimp only [bNat]; simp only [hfkNe0, hNeM, ↓reduceIte]; exact hB1Nat⟩
                    · have hfk0 : fkBv.toNat = 0 := by rw [hc]; rfl
                      have hB0Nat : (pair * (2 : BitVec 64) + (1 : BitVec 64)).toNat =
                          pair.toNat * 2 + 1 := by
                        rw [BitVec.toNat_add, hP2Nat, h1N, Nat.mod_eq_of_lt (by omega)]
                      apply _hJab
                      exact ⟨rfl, by dsimp only [aNat]; simp only [hfk0, ↓reduceIte]; exact hP2Nat,
                        by dsimp only [bNat]; simp only [hfk0, ↓reduceIte]; exact hB0Nat⟩
                · have hPairEq : pair.toNat = res.length / 2 := by rw [hHalfEq] at hc; omega
                  have hCurEqRes : cur = res := List.ext_getElem hCurLen fun q _ hq2 =>
                    (hCurPts q hq2).2.2.2.2.2
                      (by rw [hPairEq]; exact atotalShellPairIdx_lt_half hEven hq2)
                  rw [hCurEqRes] at hMem3
                  obtain ⟨hsCnt, hFinM⟩ := twinBuf_store_count (newCnt := baseOut + res.length)
                    (by omega) (fperm% hMem3)
                  rw [← (BitVec.eq_of_toNat_eq (by
                    rw [BitVec.toNat_add, hBaseN, hmEq, ← hResLen, bv64_ofNat_toNat_at (by omega),
                      Nat.mod_eq_of_lt (by omega)]) : BitVec.ofNat 64 baseOut + mBv =
                      BitVec.ofNat 64 (baseOut + res.length))] at hFinM
                  apply wp_store64_at hsCnt; c0_hfast_nogrp
                  exact hQ 1#64 _ (Or.inl rfl)
                    ⟨fun _ => ⟨hRingWf, hcapMax, hEven, hFitCap⟩, fun _ => rfl⟩
                    ⟨fun h => absurd h (by decide), fun h => by dsimp only [res] at hFitCap; omega⟩
                    (fun _ => by fperm hFinM) (fun h => absurd rfl h)

#assert_std3 brep_atotal_decompose_branch_pinch_wp

public theorem brep_atotal_decompose_cellular_pinches_wp (Γ : Env)
    (hBr : Γ.Has "brep_atotal_decompose_branch_pinch" brepAtotalDecomposeBranchPinchSpec) :
    ∀ xs m Q X, brepAtotalDecomposeCellularPinchesSpec xs m Q X →
      Func.wp Γ brep_atotal_decompose_cellular_pinches.body xs m Q X := by
  dsimp [brep_atotal_decompose_cellular_pinches]
  rintro ⟨ctxPtr, ⟨⟩⟩ m Q X
    ⟨pBase, pCells, pAdjs, pSheets, pBranches, pSectors, pVerts, pIncids, twinsPtr, nBase, nAdjs,
     nSheets, nVerts, nIncids, op, flags, cap, initCnt, pad, cells, branches, sectors, R,
     hCap58, hm, hRo, hQ⟩
  let res := atotalDecomposeAllPinches cells branches sectors
  have hF6 : ∀ (rc : BitVec 64) (cnt' : Nat) (m' : Mem 64), (rc = 5#64 ∨ rc = 6#64) →
      (AtotalTwinBufAt (ctxPtr + 160#64) twinsPtr cap cnt' pad ⋆
        AtotalPinchTwinSlots twinsPtr cap ⋆ R) m' →
      ¬ (AtotalAllBranchRingsWf cells branches sectors ∧ cap ≤ atotalMaxSectors ∧
        res.length ≤ cap) → Q (rc, ()) m' := fun rc cnt' m' hrc hM hN =>
    hQ rc m' (Or.inr hrc)
      ⟨fun h1 => by rcases hrc with rfl | rfl <;> exact absurd h1 (by decide),
       fun hOk => False.elim (hN hOk)⟩
      (fun h1 => by rcases hrc with rfl | rfl <;> exact absurd h1 (by decide)) (fun _ => ⟨cnt', hM⟩)
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h2N : BitVec.toNat (2 : BitVec 64) = 2 := rfl
  have hMaxBN : BitVec.toNat (4096 : BitVec 64) = 4096 := rfl
  have hMaxCN : BitVec.toNat (16384 : BitVec 64) = 16384 := rfl
  have ⟨hHdr0, _, _, _⟩ := hRo m _ (fperm% hm)
  rcases hHdr0 with ⟨_, hnc64, _, _, hnb64, hns64, _, _, _, _,
    _, _, lpCells, lnCells, _, _, _, _, lpBr, lnBr, lpSec, lnSec, _, _, _, _, _, _⟩
  have hNC := bv64_ofNat_toNat_at hnc64; have hNB := bv64_ofNat_toNat_at hnb64
  have hNS := bv64_ofNat_toNat_at hns64
  have ⟨_, hBufCap, _⟩ := twinBuf_load_fields (fperm% hm :
    (AtotalTwinBufAt (ctxPtr + 160#64) twinsPtr cap initCnt pad ⋆ _) m)
  have hCapN : (BitVec.ofNat 64 cap).toNat = cap := bv64_ofNat_toNat_at (by omega)
  unfold Func.wp brep_atotal_decompose_cellular_pinches_body
  c0_hfast_nogrp; apply wp_load64_at lpCells; c0_hfast_nogrp; apply wp_load64_at lnCells
  c0_hfast_nogrp; apply wp_load64_at lpBr; c0_hfast_nogrp; apply wp_load64_at lnBr
  c0_hfast_nogrp; apply wp_load64_at lpSec; c0_hfast_nogrp; apply wp_load64_at lnSec; c0_hfast_nogrp
  · exact hF6 6#64 initCnt m (Or.inr rfl) hm fun h => by
      have := h.1.1; have h0 := congrArg BitVec.toNat hc; rw [hNC, h0N] at h0; omega
  · exact hF6 6#64 initCnt m (Or.inr rfl) hm fun h => by
      have := h.1.2.1; dsimp only [atotalMaxCells] at this; omega
  · exact hF6 6#64 initCnt m (Or.inr rfl) hm fun h => by
      have := h.1.2.2.1; dsimp only [atotalMaxBranches] at this; omega
  · exact hF6 6#64 initCnt m (Or.inr rfl) hm fun h => by
      have := h.1.2.2.2.1; dsimp only [atotalMaxSectors] at this; omega
  · rename_i hncNe0 hncLe hnbLe; have hnsLe := hc; clear hc
    rw [show ctxPtr + 160#64 + 8#64 = ctxPtr + 168#64 by rw [BitVec.add_assoc]; rfl] at hBufCap
    apply wp_load64_at hBufCap; c0_hfast_nogrp
    · exact hF6 6#64 initCnt m (Or.inr rfl) hm fun h => by
        have := h.2.1; dsimp only [atotalMaxSectors] at this; omega
    · have hncPos : 1 ≤ cells.length := by
        have : cells.length ≠ 0 := fun h0 => hncNe0 (BitVec.eq_of_toNat_eq (by rw [hNC, h0N, h0]))
        omega
      have hncMax : cells.length ≤ atotalMaxCells := by dsimp only [atotalMaxCells]; omega
      have hnbMax : branches.length ≤ atotalMaxBranches := by dsimp only [atotalMaxBranches]; omega
      have hnsMax : sectors.length ≤ atotalMaxSectors := by dsimp only [atotalMaxSectors]; omega
      have hcapMax : cap ≤ atotalMaxSectors := by dsimp only [atotalMaxSectors]; omega
      obtain ⟨hs0, hm0⟩ := twinBuf_store_count (newCnt := 0) (by omega)
        (fperm% hm : (AtotalTwinBufAt (ctxPtr + 160#64) twinsPtr cap initCnt pad ⋆ _) m)
      rw [show ctxPtr + 160#64 + 16#64 = ctxPtr + 176#64 by rw [BitVec.add_assoc]; rfl] at hs0 hm0
      apply wp_store64_at hs0; c0_hfast_nogrp
      floop_inv
        (inv := fun (cur, b, ()) ml => b.toNat ≤ branches.length ∧ cur.toNat ≤ sectors.length ∧
          cur.toNat = atotalBranchSecPrefix branches b.toNat ∧
          (∀ (k : Nat) (hk : k < branches.length), k < b.toNat →
            let br := branches[k]'hk
            br.sectorFirst = atotalBranchSecPrefix branches k ∧ 2 ≤ br.sectorDeg ∧
            br.sectorFirst + br.sectorDeg ≤ sectors.length ∧
            AtotalBranchRingWf cells sectors br.sectorFirst br.sectorDeg) ∧
          let pfx := atotalDecomposeAllPinches cells (branches.take b.toNat) sectors
          pfx.length ≤ cap ∧ (AtotalTwinBufAt (ctxPtr + 160#64) twinsPtr cap pfx.length pad ⋆
            AtotalPinchTwinArrayAt twinsPtr pfx ⋆ AtotalPinchTwinSlots
            (twinsPtr + BitVec.ofNat 64 (32 * pfx.length)) (cap - pfx.length) ⋆ R) ml)
        (μ := fun (_, b, ()) => branches.length - b.toNat)
      · fjump; refine ⟨by omega, by omega, by rw [h0N]; rfl, fun _ _ hk => by omega,
          by simp [atotalDecomposeAllPinches], ?_⟩
        rw [h0N]; simp only [List.take_zero, atotalDecomposeAllPinches, List.flatMap_nil,
          List.length_nil, AtotalPinchTwinArrayAt, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
        fperm hm0
      · rename_i ml ihB hbLe hCurLe hCurEq hPrevB hPfxLe hMemL
        let pfx := atotalDecomposeAllPinches cells (branches.take b.toNat) sectors
        have hJoinErr : (AtotalTwinBufAt (ctxPtr + 160#64) twinsPtr cap pfx.length pad ⋆
            AtotalPinchTwinSlots twinsPtr cap ⋆ R) ml := by
          have hJ := atotalPinchTwinArrayAt_slots_join (fperm% hMemL)
          rw [show pfx.length + (cap - pfx.length) = cap by dsimp only [pfx]; omega] at hJ; fperm hJ
        have ⟨_, _, hArrBr, _⟩ := hRo ml _ (fperm% hMemL); c0_hfast_nogrp
        · have hbLt : b.toNat < branches.length := by omega
          have hb1Nat := bv64_add1_toNat_at (x := b) (by omega)
          let br := branches[b.toNat]'hbLt
          have hBrR : AtotalBranchRoAt _ br ml := branchArr_at_bv_at hArrBr b hbLt
          rcases hBrR with ⟨_, hsf32, hsd32, _, _, _, _, lsf, lsd, _, _, _, _⟩
          have hSfZ := bv32_zext64_toNat_at br.sectorFirst hsf32
          have hSdZ := bv32_zext64_toNat_at br.sectorDeg hsd32
          have hsub : (BitVec.ofNat 64 sectors.length - cur).toNat =
              sectors.length - cur.toNat := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hNS]; omega)), hNS]
          apply wp_load32_at lsf; c0_hfast_nogrp; apply wp_load32_at lsd; c0_hfast_nogrp
          · exact hF6 6#64 pfx.length ml (Or.inr rfl) hJoinErr fun h =>
              hc ((zext32_eq_bv_iff_at hsf32).mpr
                (by rw [hCurEq]; exact (h.1.2.2.2.2.1 b.toNat hbLt).1))
          · exact hF6 6#64 pfx.length ml (Or.inr rfl) hJoinErr fun h => by
              have := (h.1.2.2.2.2.1 b.toNat hbLt).2.1; dsimp only [br] at *; omega
          · exact hF6 6#64 pfx.length ml (Or.inr rfl) hJoinErr fun h => by
              have hbm := h.1.2.2.2.2.1 b.toNat hbLt
              have := hbm.1; have := hbm.2.2.1; dsimp only [br] at *; omega
          · rename_i hsfEqBv hsdGe2
            have hsfEq : br.sectorFirst = cur.toNat := (zext32_eq_bv_iff_at hsf32).mp hsfEqBv
            have hsdGe2' : 2 ≤ br.sectorDeg := by dsimp only [br] at *; omega
            have hRange : br.sectorFirst + br.sectorDeg ≤ sectors.length := by
              dsimp only [br] at *; omega
            apply wp_call_of_spec; apply hBr
            dsimp only [vals, Arg.val, brepAtotalDecomposeBranchPinchSpec]
            refine ⟨cells, sectors, twinsPtr, cap, pfx.length, pad,
              (AtotalPinchTwinArrayAt twinsPtr pfx ⋆ R), hNC, hnsMax,
              by rw [hSfZ, hSdZ]; exact hRange, hCap58, hPfxLe, by fperm hMemL,
              fun m1 P h1 => let hr := hRo m1 _ (fperm% h1); ⟨hr.2.1, hr.2.2.2⟩,
              fun rc m' hrc hiff1 hiff5 hOk hErr => ?_⟩; c0_hfast_nogrp
            · have hrc56 : rc = 5#64 ∨ rc = 6#64 := hrc.elim (fun h1 => absurd h1 hc) id
              have hErrJoin : (AtotalTwinBufAt (ctxPtr + 160#64) twinsPtr cap pfx.length pad ⋆
                  AtotalPinchTwinSlots twinsPtr cap ⋆ R) m' := by
                have hJ := atotalPinchTwinArrayAt_slots_join (fperm% (hErr hc))
                rw [show pfx.length + (cap - pfx.length) = cap by dsimp only [pfx]; omega] at hJ
                fperm hJ
              exact hF6 rc pfx.length m' hrc56 hErrJoin fun h => by
                have hRing := (h.1.2.2.2.2.1 b.toNat hbLt).2.2.2
                have hEv : (atotalDecomposeBranchPinch cells sectors br.sectorFirst
                    br.sectorDeg).length % 2 = 0 := by
                  rw [atotalDecomposeBranchPinch_len]; exact (atotal_branch_even_parity hRing).1
                have hLenLe : pfx.length + (atotalDecomposeBranchPinch cells sectors
                    br.sectorFirst br.sectorDeg).length ≤ cap := by
                  have hSt := atotalDecomposeAllPinches_take_step cells branches sectors
                    b.toNat hbLt
                  have hPfxAll : (atotalDecomposeAllPinches cells (branches.take (b.toNat + 1))
                      sectors).length ≤ res.length := by
                    dsimp only [res, atotalDecomposeAllPinches]
                    have hfm := congrArg (List.flatMap fun br =>
                      atotalDecomposeBranchPinch cells sectors br.sectorFirst br.sectorDeg)
                      (List.take_append_drop (b.toNat + 1) branches).symm
                    rw [List.flatMap_append] at hfm
                    have hln := congrArg List.length hfm; rw [List.length_append] at hln; omega
                  rw [hSt, List.length_append] at hPfxAll; dsimp only [pfx, br] at *; omega
                rw [← hSfZ, ← hSdZ] at hRing hEv hLenLe
                exact hc (hiff1.mpr ⟨hRing, hcapMax, hEv, hLenLe⟩)
            · have ⟨hRingZ, _, _, hFitZ⟩ := hiff1.mp hc; have hOkM := hOk hc
              rw [hSfZ, hSdZ] at hRingZ hFitZ hOkM
              have hCurNext : (cur + BitVec.setWidth 64 (BitVec.ofNat 32 br.sectorDeg)).toNat =
                  cur.toNat + br.sectorDeg := by
                rw [BitVec.toNat_add, hSdZ, Nat.mod_eq_of_lt (by dsimp only [br] at *; omega)]
              have hStepP := atotalDecomposeAllPinches_take_step cells branches sectors b.toNat hbLt
              apply ihB _ _ (by dsimp only; omega); dsimp only
              refine ⟨by omega, by rw [hCurNext]; omega,
                by rw [hCurNext, hb1Nat, atotalBranchSecPrefix_step branches b.toNat hbLt,
                  ← hCurEq], fun k hk hkl => ?_,
                by rw [hb1Nat, hStepP, List.length_append]; exact hFitZ,
                by rw [hb1Nat, hStepP, List.length_append, atotalPinchTwinArrayAt_append]
                   fperm hOkM⟩
              by_cases hke : k = b.toNat
              · subst hke; exact ⟨by rw [hsfEq, hCurEq], hsdGe2', hRange, hRingZ⟩
              · exact hPrevB k hk (by omega)
        · have hbEq : b.toNat = branches.length := by omega
          rw [hbEq] at hCurEq
          exact hF6 6#64 pfx.length ml (Or.inr rfl) hJoinErr fun h =>
            hc (BitVec.eq_of_toNat_eq (by rw [hCurEq, hNS, h.1.2.2.2.2.2]))
        · have hbEq : b.toNat = branches.length := by omega
          rw [hbEq] at hCurEq hPrevB hPfxLe hMemL; rw [List.take_length] at hPfxLe hMemL
          have hAllWf : AtotalAllBranchRingsWf cells branches sectors :=
            ⟨hncPos, hncMax, hnbMax, hnsMax, fun k hk => hPrevB k hk hk, by rw [← hCurEq, hc, hNS]⟩
          exact hQ 1#64 ml (Or.inl rfl) ⟨fun _ => ⟨hAllWf, hcapMax, hPfxLe⟩, fun _ => rfl⟩
            (fun _ => hMemL) (fun h => absurd rfl h)

#assert_std3 brep_atotal_decompose_cellular_pinches_wp

/-! ## 7. `brep_atotal_run_boolean_pipeline_wp` (`16`) -/

public theorem brep_atotal_run_boolean_pipeline_wp (Γ : Env)
    (hCadWf : Γ.Has "brep_atotal_check_cad3d_wf" brepAtotalCheckCad3dWfSpec)
    (hReg : Γ.Has "brep_atotal_regularize_bool_3d" brepAtotalRegularizeBool3dSpec)
    (hBnd : Γ.Has "brep_atotal_extract_reg_boundary" brepAtotalExtractRegBoundarySpec)
    (hSort : Γ.Has "brep_atotal_sort_all_branches" brepAtotalSortAllBranchesSpec)
    (hPinch : Γ.Has "brep_atotal_decompose_cellular_pinches"
      brepAtotalDecomposeCellularPinchesSpec)
    (hVert : Γ.Has "brep_atotal_check_triple_vertex_star" brepAtotalCheckTripleVertexStarSpec) :
    ∀ xs m Q X, brepAtotalRunBooleanPipelineSpec xs m Q X →
      Func.wp Γ brep_atotal_run_boolean_pipeline.body xs m Q X := by
  dsimp [brep_atotal_run_boolean_pipeline]
  rintro ⟨ctxPtr, ⟨⟩⟩ m Q X
    ⟨pBase, pCells, pAdjs, pSheets, pBranches, pSectors, pVerts, pIncids, facesPtr, twinsPtr,
     op, flags, capFaces, initFCnt, padF, capTwins, initTCnt, padT,
     base, cells, adjs, sheets, branches, sectors, verts, incids, R,
     hLen57, hLen56, hCapF58, hCapT58, hm, hRo, hQ⟩
  have hFail : ∀ (rc : BitVec 64) (cs : List AtotalCadCell3Model)
      (ss : List AtotalJetSectorModel) (fc' tc' : Nat) (m' : Mem 64), (rc = 5#64 ∨ rc = 6#64) →
      cs.length = cells.length → ss.length = sectors.length →
      (AtotalCadCell3ArrayAt pCells cs ⋆ AtotalJetSectorArrayAt pSectors ss ⋆
       AtotalBndBufAt (ctxPtr + 128#64) facesPtr capFaces fc' padF ⋆
       AtotalBndFaceSlots facesPtr capFaces ⋆ AtotalTwinBufAt (ctxPtr + 160#64) twinsPtr
         capTwins tc' padT ⋆ AtotalPinchTwinSlots twinsPtr capTwins ⋆ R) m' →
      ¬ AtotalPipelineAllOk base cells adjs sheets branches sectors verts incids
        op flags capFaces capTwins → Q (rc, ()) m' := fun rc cs ss fc' tc' m' hrc hcl hsl hM hN =>
    hQ rc m' (Or.inr hrc)
      ⟨fun h1 => by rcases hrc with rfl | rfl <;> exact absurd h1 (by decide),
       fun hOk => False.elim (hN hOk)⟩
      (fun h1 => by rcases hrc with rfl | rfl <;> exact absurd h1 (by decide))
      (fun _ => ⟨cs, ss, fc', tc', hcl, hsl, hM⟩)
  have h2N : BitVec.toNat (2 : BitVec 64) = 2 := rfl
  have ⟨hHdr0, hArrB0, hArrA0, _, _, _, _⟩ := hRo m _ (fperm% hm)
  rcases hHdr0 with ⟨hnb64, hnc64, hna64, hns64, hnbr64, hnsc64, hnv64, _, hop64, hfl64,
    lpBase, lnBase, lpCells, lnCells, lpAdjs, lnAdjs, _, _, _, _, _, _, _, _, _, _, lop, lfl⟩
  have hOpN := bv64_ofNat_toNat_at hop64; have hFlN := bv64_ofNat_toNat_at hfl64
  unfold Func.wp brep_atotal_run_boolean_pipeline_body
  c0_hfast_nogrp; apply wp_load64_at lop; c0_hfast_nogrp; apply wp_load64_at lfl; c0_hfast_nogrp
  · exact hFail 6#64 cells sectors initFCnt initTCnt m (Or.inr rfl) rfl rfl hm fun h => by
      have := h.1; omega
  · exact hFail 6#64 cells sectors initFCnt initTCnt m (Or.inr rfl) rfl rfl hm fun h =>
      hc (BitVec.eq_of_toNat_eq (by rw [hFlN, h.2.1]; rfl))
  · rename_i hopLeBv
    have hopLe : op ≤ 2 := by omega
    have hflEq : flags = atotalCtxActive := by
      have hn := congrArg BitVec.toNat hc; rw [hFlN] at hn; exact hn
    apply wp_load64_at lpBase; c0_hfast_nogrp; apply wp_load64_at lnBase; c0_hfast_nogrp
    apply wp_load64_at lpCells; c0_hfast_nogrp; apply wp_load64_at lnCells; c0_hfast_nogrp
    apply wp_load64_at lpAdjs; c0_hfast_nogrp; apply wp_load64_at lnAdjs; c0_hfast_nogrp
    apply wp_call_of_spec; apply hCadWf; dsimp only [vals, Arg.val, brepAtotalCheckCad3dWfSpec]
    refine ⟨base, cells, adjs, hArrB0, atotalCadCell3ArrayAt_to_ro hLen57 (fperm% hm), hArrA0,
      bv64_ofNat_toNat_at hnb64, bv64_ofNat_toNat_at hnc64, bv64_ofNat_toNat_at hna64,
      fun rc1 _ hiff1 => ?_⟩; c0_hfast_nogrp
    · exact hFail 6#64 cells sectors initFCnt initTCnt m (Or.inr rfl) rfl rfl hm fun h =>
        hc (hiff1.mpr h.2.2.1)
    · have hCadOk := hiff1.mp hc
      apply wp_call_of_spec; apply hReg; dsimp only [vals, Arg.val, brepAtotalRegularizeBool3dSpec]
      refine ⟨pBase, pCells, pAdjs, pSheets, pBranches, pSectors, pVerts, pIncids,
        sheets.length, branches.length, sectors.length, verts.length, incids.length, op, flags,
        base, cells, adjs, (AtotalJetSectorArrayAt pSectors sectors ⋆
          AtotalBndBufAt (ctxPtr + 128#64) facesPtr capFaces initFCnt padF ⋆
          AtotalBndFaceSlots facesPtr capFaces ⋆ AtotalTwinBufAt (ctxPtr + 160#64) twinsPtr
            capTwins initTCnt padT ⋆ AtotalPinchTwinSlots twinsPtr capTwins ⋆ R), hLen57,
        by fperm hm, fun cs m1 _ h1 => let hr := hRo m1 _ (fperm% h1); ⟨hr.1, hr.2.1, hr.2.2.1⟩,
        fun rc2 m2 hrc2 hiff2 hOk2 _ => ?_⟩
      have hRegIn : AtotalClassifyInputOk base cells op ∧ AtotalPropAdjInputOk cells.length adjs :=
        ⟨⟨hCadOk.1, hCadOk.2.1, hCadOk.2.2.1, hCadOk.2.2.2.1, hopLe,
          fun c hcL => atotalCadWf_cell_fields hCadOk c hcL⟩,
         ⟨hCadOk.2.2.1, hCadOk.2.2.2.1, hCadOk.2.2.2.2.1, fun a ha =>
          let haW := hCadOk.2.2.2.2.2.2.2 a ha; ⟨haW.1, haW.2.1⟩⟩⟩
      c0_hfast_nogrp
      · exact absurd (hiff2.mpr hRegIn) hc
      · have hm2 := hOk2 hc; let cells' := atotalRegularizeBool3D base cells adjs op
        have hCellsLen : cells'.length = cells.length :=
          atotalRegularizeBool3D_len base cells adjs op
        have ⟨hHdr2, _, _, _, _, _, _⟩ := hRo m2 _ (fperm% hm2)
        rcases hHdr2 with ⟨_, _, _, _, _, _, _, _, _, _,
          _, _, lpC2, lnC2, _, _, lpSh2, lnSh2, _, _, _, _, _, _, _, _, _, _⟩
        apply wp_load64_at lpC2; c0_hfast_nogrp; apply wp_load64_at lnC2; c0_hfast_nogrp
        apply wp_load64_at lpSh2; c0_hfast_nogrp; apply wp_load64_at lnSh2; c0_hfast_nogrp
        apply wp_call_of_spec; apply hBnd
        dsimp only [vals, Arg.val, brepAtotalExtractRegBoundarySpec]
        refine ⟨cells', sheets, facesPtr, capFaces, initFCnt, padF,
          (AtotalCadCell3ArrayAt pCells cells' ⋆ AtotalJetSectorArrayAt pSectors sectors ⋆
           AtotalTwinBufAt (ctxPtr + 160#64) twinsPtr capTwins initTCnt padT ⋆
           AtotalPinchTwinSlots twinsPtr capTwins ⋆ R),
          by rw [bv64_ofNat_toNat_at hnc64, hCellsLen], bv64_ofNat_toNat_at hns64, hCapF58,
          by fperm hm2, fun m1 P h1 => ⟨atotalCadCell3ArrayAt_to_ro (by omega) (fperm% h1),
            (hRo m1 _ (fperm% h1)).2.2.2.1⟩, fun rc3 m3 hrc3 hiff3 _ hOk3 hErr3 => ?_⟩
        c0_hfast_nogrp
        · have hrc356 : rc3 = 5#64 ∨ rc3 = 6#64 := hrc3.elim (fun h1 => absurd h1 hc) id
          obtain ⟨fc', hM3⟩ := hErr3 hc
          exact hFail rc3 cells' sectors fc' initTCnt m3 hrc356 hCellsLen rfl (by fperm hM3)
            fun h => hc (hiff3.mpr ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩)
        · have ⟨hShWf, hCapFMax, hBndLe⟩ := hiff3.mp hc; have hm3 := hOk3 hc
          let bnd := atotalExtractRegBoundary cells' sheets
          have hAddF : bnd.length + (capFaces - bnd.length) = capFaces := by dsimp only [bnd]; omega
          have ⟨hHdr3, _, _, _, _, _, _⟩ := hRo m3 _ (fperm% hm3)
          rcases hHdr3 with ⟨_, _, _, _, _, _, _, _, _, _,
            _, _, _, _, _, _, _, _, lpBr3, lnBr3, lpSc3, lnSc3, _, lnV3, _, _, _, _⟩
          apply wp_load64_at lpBr3; c0_hfast_nogrp; apply wp_load64_at lnBr3; c0_hfast_nogrp
          apply wp_load64_at lpSc3; c0_hfast_nogrp; apply wp_load64_at lnSc3; c0_hfast_nogrp
          apply wp_load64_at lnV3; c0_hfast_nogrp
          apply wp_call_of_spec; apply hSort
          dsimp only [vals, Arg.val, brepAtotalSortAllBranchesSpec]
          refine ⟨branches, sectors, (AtotalCadCell3ArrayAt pCells cells' ⋆
             AtotalBndBufAt (ctxPtr + 128#64) facesPtr capFaces bnd.length padF ⋆
             AtotalBndFaceArrayAt facesPtr bnd ⋆ AtotalBndFaceSlots
               (facesPtr + BitVec.ofNat 64 (32 * bnd.length)) (capFaces - bnd.length) ⋆
             AtotalTwinBufAt (ctxPtr + 160#64) twinsPtr capTwins initTCnt padT ⋆
             AtotalPinchTwinSlots twinsPtr capTwins ⋆ R),
            bv64_ofNat_toNat_at hnbr64, bv64_ofNat_toNat_at hnsc64, hLen56, by fperm hm3,
            fun m1 P h1 => (hRo m1 _ (fperm% h1)).2.2.2.2.1,
            fun rc4 m4 hrc4 hiff4 hOk4 hErr4 => ?_⟩; c0_hfast_nogrp
          · have h6 : rc4 = 6#64 := hrc4.elim (fun h1 => absurd h1 hc) id
            obtain ⟨ss, hssL, hM4⟩ := hErr4 h6
            have hJF := atotalBndFaceArrayAt_slots_join (fperm% hM4); rw [hAddF] at hJF
            exact hFail 6#64 cells' ss bnd.length initTCnt m4 (Or.inr rfl) hCellsLen hssL
              (by fperm hJF) fun h =>
                hc (hiff4.mpr (by rw [bv64_ofNat_toNat_at hnv64]; exact h.2.2.2.2.2.2.1))
          · have hSortable := hiff4.mp hc; rw [bv64_ofNat_toNat_at hnv64] at hSortable
            obtain ⟨sectors', hSortEq, hSecLen, hm4⟩ := hOk4 hc
            apply wp_call_of_spec; apply hPinch
            dsimp only [vals, Arg.val, brepAtotalDecomposeCellularPinchesSpec]
            refine ⟨pBase, pCells, pAdjs, pSheets, pBranches, pSectors, pVerts, pIncids, twinsPtr,
              base.length, adjs.length, sheets.length, verts.length, incids.length, op, flags,
              capTwins, initTCnt, padT, cells', branches, sectors',
              (AtotalCadCell3ArrayAt pCells cells' ⋆ AtotalJetSectorArrayAt pSectors sectors' ⋆
               AtotalBndBufAt (ctxPtr + 128#64) facesPtr capFaces bnd.length padF ⋆
               AtotalBndFaceArrayAt facesPtr bnd ⋆ AtotalBndFaceSlots
                 (facesPtr + BitVec.ofNat 64 (32 * bnd.length)) (capFaces - bnd.length) ⋆ R),
              hCapT58, by fperm hm4, fun m1 P h1 => let hr := hRo m1 _ (fperm% h1)
                ⟨by rw [hCellsLen, hSecLen]; exact hr.1,
                 atotalCadCell3ArrayAt_to_ro (by omega) (fperm% h1), hr.2.2.2.2.1,
                 atotalJetSectorArrayAt_to_ro (by omega) (fperm% h1)⟩,
              fun rc5 m5 hrc5 hiff5 hOk5 hErr5 => ?_⟩; c0_hfast_nogrp
            · have hrc56 : rc5 = 5#64 ∨ rc5 = 6#64 := hrc5.elim (fun h1 => absurd h1 hc) id
              obtain ⟨tc', hM5⟩ := hErr5 hc
              have hJF := atotalBndFaceArrayAt_slots_join (fperm% hM5); rw [hAddF] at hJF
              exact hFail rc5 cells' sectors' bnd.length tc' m5 hrc56 hCellsLen hSecLen
                (by fperm hJF) fun h => by
                  rcases h.2.2.2.2.2.2.2 with ⟨s2, hs2Eq, hRw, hCt, hTwL, _⟩
                  rw [hSortEq] at hs2Eq; cases Option.some.inj hs2Eq
                  exact hc (hiff5.mpr ⟨hRw, hCt, hTwL⟩)
            · have ⟨hRingsWf, hCapTMax, hTwinsLe⟩ := hiff5.mp hc; have hm5 := hOk5 hc
              let twins := atotalDecomposeAllPinches cells' branches sectors'
              have hr5 := hRo m5 _ (fperm% hm5)
              apply wp_call_of_spec; apply hVert
              dsimp only [vals, Arg.val, brepAtotalCheckTripleVertexStarSpec]
              refine ⟨pBase, pCells, pAdjs, pSheets, pBranches, pSectors, pVerts, pIncids,
                base.length, adjs.length, branches.length, sectors.length, op, flags,
                cells', sheets, verts, incids, by rw [hCellsLen]; exact hr5.1,
                atotalCadCell3ArrayAt_to_ro (by omega) (fperm% hm5), hr5.2.2.2.1,
                hr5.2.2.2.2.2.1, hr5.2.2.2.2.2.2, fun rc6 _ hiff6 => ?_⟩; c0_hfast_nogrp
              · have hJF := atotalBndFaceArrayAt_slots_join (fperm% hm5); rw [hAddF] at hJF
                have hJT := atotalPinchTwinArrayAt_slots_join (fperm% hJF)
                rw [show twins.length + (capTwins - twins.length) = capTwins by
                  dsimp only [twins]; omega] at hJT
                exact hFail 6#64 cells' sectors' bnd.length twins.length m5 (Or.inr rfl)
                  hCellsLen hSecLen (by fperm hJT) fun h => by
                    rcases h.2.2.2.2.2.2.2 with ⟨s2, hs2Eq, _, _, _, hVOk⟩
                    rw [hSortEq] at hs2Eq; cases Option.some.inj hs2Eq
                    exact hc (hiff6.mpr hVOk)
              · exact hQ 1#64 m5 (Or.inl rfl)
                  ⟨fun _ => ⟨hopLe, hflEq, hCadOk, hShWf, hCapFMax, hBndLe, hSortable,
                    sectors', hSortEq, hRingsWf, hCapTMax, hTwinsLe, hiff6.mp hc⟩, fun _ => rfl⟩
                  (fun _ => ⟨AtotalPipelineResult.mk cells' sectors' bnd twins,
                    by unfold atotalRunPipeline; simp [hSortEq]; exact ⟨rfl, rfl, rfl⟩,
                    by fperm hm5⟩) (fun h => absurd rfl h)

#assert_std3 brep_atotal_run_boolean_pipeline_wp

/-! ## 8. Closed `SegCert`, `ModuleOk`, & `QbeUnit` (`brepAnalyticTotalUnit`) -/

@[expose] public def brepAnalyticTotalEnv : Env := Env.ofTable brepAnalyticTotalSpecs

local macro "atotal_has " h:ident sp:term : tactic =>
  `(tactic| exact Env.Sat.has $h (e := ⟨_, _, _, $sp, false⟩)
    (by unfold brepAnalyticTotalSpecs; repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
    (by xfree))

public theorem brepAnalyticTotalSegCert :
    SegCert [] brepAnalyticTotal_fns brepAnalyticTotalSpecs := by
  intro Γ _ hOwn
  have hVal : Γ.Has "brep_atotal_jet_valid" brepAtotalJetValidSpec := by
    atotal_has hOwn brepAtotalJetValidSpec
  have hLt : Γ.Has "brep_atotal_jet_lt" brepAtotalJetLtSpec := by
    atotal_has hOwn brepAtotalJetLtSpec
  simp only [TableImpl, brepAnalyticTotal_fns, brepAnalyticTotalSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, brep_atotal_jet_valid_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_atotal_jet_lt_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_atotal_swap_sectors_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_atotal_sort_jet_sectors_wp Γ hVal hLt
      (by atotal_has hOwn brepAtotalSwapSectorsSpec)⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_atotal_check_cell_signs_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_atotal_check_one_stack_wp Γ
      (by atotal_has hOwn brepAtotalCheckCellSignsSpec)⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_atotal_check_cad3d_wf_wp Γ
      (by atotal_has hOwn brepAtotalCheckOneStackSpec)⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_atotal_classify_open_cells_3d_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_atotal_propagate_closure_3d_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_atotal_regularize_bool_3d_wp Γ
      (by atotal_has hOwn brepAtotalClassifyOpenCells3dSpec)
      (by atotal_has hOwn brepAtotalPropagateClosure3dSpec)⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_atotal_extract_reg_boundary_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_atotal_sort_all_branches_wp Γ
      (by atotal_has hOwn brepAtotalSortJetSectorsSpec)⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_atotal_decompose_branch_pinch_wp Γ hVal hLt⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_atotal_decompose_cellular_pinches_wp Γ
      (by atotal_has hOwn brepAtotalDecomposeBranchPinchSpec)⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_atotal_check_one_vertex_star_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_atotal_check_triple_vertex_star_wp Γ
      (by atotal_has hOwn brepAtotalCheckOneVertexStarSpec)⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_atotal_run_boolean_pipeline_wp Γ
      (by atotal_has hOwn brepAtotalCheckCad3dWfSpec)
      (by atotal_has hOwn brepAtotalRegularizeBool3dSpec)
      (by atotal_has hOwn brepAtotalExtractRegBoundarySpec)
      (by atotal_has hOwn brepAtotalSortAllBranchesSpec)
      (by atotal_has hOwn brepAtotalDecomposeCellularPinchesSpec)
      (by atotal_has hOwn brepAtotalCheckTripleVertexStarSpec)⟩,
    trivial⟩

public theorem brepAnalyticTotalMod_checkAcyclic :
    brepAnalyticTotalMod.checkAcyclic = true := by
  decide +kernel

public theorem brepAnalyticTotal_allFns_wf :
    AllFns Fn.Wf brepAnalyticTotalMod.fns := by
  simp only [AllFns, brepAnalyticTotalMod, brepAnalyticTotal_fns]
  exact ⟨brep_atotal_jet_valid_wf, brep_atotal_jet_lt_wf, brep_atotal_swap_sectors_wf,
    brep_atotal_sort_jet_sectors_wf, brep_atotal_check_cell_signs_wf,
    brep_atotal_check_one_stack_wf, brep_atotal_check_cad3d_wf_wf,
    brep_atotal_classify_open_cells_3d_wf, brep_atotal_propagate_closure_3d_wf,
    brep_atotal_regularize_bool_3d_wf, brep_atotal_extract_reg_boundary_wf,
    brep_atotal_sort_all_branches_wf, brep_atotal_decompose_branch_pinch_wf,
    brep_atotal_decompose_cellular_pinches_wf, brep_atotal_check_one_vertex_star_wf,
    brep_atotal_check_triple_vertex_star_wf, brep_atotal_run_boolean_pipeline_wf, trivial⟩

public theorem brepAnalyticTotalSpecs_sigs :
    brepAnalyticTotalSpecs.map SpecEntry.sig = brepAnalyticTotalMod.fns.map Fn.sig := by
  rfl

public theorem brepAnalyticTotalMod_ok :
    ModuleOk brepAnalyticTotalEnv brepAnalyticTotalMod :=
  ModuleOk.ofCanonicalSigs brepAnalyticTotalMod_checkAcyclic brepAnalyticTotal_allFns_wf
    brepAnalyticTotalSpecs_sigs fun Γ hSat => brepAnalyticTotalSegCert Γ (Env.Sat.nil Γ) hSat

@[expose] public def brepAnalyticTotalUnit : QbeUnit :=
  ⟨brepAnalyticTotalMod, brepAnalyticTotalEnv, brepAnalyticTotalMod_ok⟩

#assert_std3 brepAnalyticTotalEnv
#assert_std3 brepAnalyticTotalSegCert
#assert_std3 brepAnalyticTotalMod_checkAcyclic
#assert_std3 brepAnalyticTotal_allFns_wf
#assert_std3 brepAnalyticTotalSpecs_sigs
#assert_std3 brepAnalyticTotalMod_ok
#assert_std3 brepAnalyticTotalUnit

end LeanQbe.T.Examples.BRep.Proofs
