/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.XformProd
public import LeanQbe.T.Examples.BRep.Spec.XformProd
public import LeanQbe.T.Examples.BRep.Proofs.XformProdMath
public import LeanQbe.T.Examples.BRep.Proofs.XformProdCoreWp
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
# FrameCalc V2.10 Shell & Array Producer WP Proofs & Closed `QbeUnit`
  (`BRep/Proofs/XformProdWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0` `maxHeartbeats` overrides, `100%` `#assert_std3`) WP proofs for functions `11`–`17`
of `BRep/Src/XformProd.lean` plus closed `brepXformProdEnv`, `brepXformProdSegCert`,
`brepXformProdMod_ok`, and `brepXformProdUnit : QbeUnit` ready for dual-arch `Realization byteSem`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.XformProd
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Half-Edge, Shell-Header, & Array-Slice Separation-Logic Helpers -/

private theorem wp_store64_eq_w {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v v' a : BitVec 64} {k : Expr Val Cont rs}
    (hv : v = v') (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v')) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := by
  subst hv; exact ⟨hok, hk⟩

private theorem fail6_wt_post {P : Prop} {Q : Cont [i64]} {m : Mem 64} (hN : ¬ P)
    (hQ : XpHoldQ (∀ rc, (rc = 1#64 ∨ rc = 6#64) → (rc = 1#64 ↔ P) → Q (rc, ()) m)) :
    Q (6#64, ()) m :=
  hQ.val 6#64 (Or.inr rfl) (fail6_iff_xp hN)

private theorem fail6_sh_post {P : Prop} {OkM : Mem 64 → Prop} {Q : Cont [i64]} {m : Mem 64}
    (hN : ¬ P)
    (hQ : XpHoldQ (∀ rc m', (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) → (rc = 1#64 ↔ P) →
      (rc = 1#64 → OkM m') → (rc ≠ 1#64 → m' = m) → Q (rc, ()) m')) :
    Q (6#64, ()) m :=
  hQ.val 6#64 m (Or.inr (Or.inr rfl)) (fail6_iff_xp hN)
    (fun h => absurd h (by decide)) (fun _ => rfl)

private theorem fail5_sh_post {P : Prop} {OkM : Mem 64 → Prop} {Q : Cont [i64]} {m : Mem 64}
    (hN : ¬ P)
    (hQ : XpHoldQ (∀ rc m', (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) → (rc = 1#64 ↔ P) →
      (rc = 1#64 → OkM m') → (rc ≠ 1#64 → m' = m) → Q (rc, ()) m')) :
    Q (5#64, ()) m :=
  hQ.val 5#64 m (Or.inr (Or.inl rfl)) (fail5_iff_xp hN)
    (fun h => absurd h (by decide)) (fun _ => rfl)

private theorem array64_twelve_eq_xp
    (p w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : BitVec 64) :
    array64 p [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
       cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆
       cell64 (p + 48#64) w6 ⋆ cell64 (p + 56#64) w7 ⋆ cell64 (p + 64#64) w8 ⋆
       cell64 (p + 72#64) w9 ⋆ cell64 (p + 80#64) w10 ⋆ cell64 (p + 88#64) w11) := by
  simp only [array64, sep_emp]; sep_perm!

private theorem xformHeRoArrayAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {base : BitVec 64} {hes : List XformHeModel}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → XformHeRoArrayAt base hes mR) :
    XformHeRoArrayAt base hes m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hRo := hR mR hRm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  refine ⟨hRo.1, fun i hi => ?_⟩
  rcases hRo.2 i hi with ⟨h0, h1, h2, h3, h4, h5, h6, h7, l0, l1, l2, l3, l4, l5, l6, l7⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, loadVal_frame hEq l0, loadVal_frame hEq l1,
    loadVal_frame hEq l2, loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5,
    loadVal_frame hEq l6, loadVal_frame hEq l7⟩

private theorem xformMat3RoArrayAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {base : BitVec 64} {mats : List XformMat3Model}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → XformMat3RoArrayAt base mats mR) :
    XformMat3RoArrayAt base mats m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hRo := hR mR hRm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  refine ⟨hRo.1, fun i hi => ?_⟩
  rcases hRo.2 i hi with ⟨hIn, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩
  exact ⟨hIn, loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2,
    loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6,
    loadVal_frame hEq l7, loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10,
    loadVal_frame hEq l11, loadVal_frame hEq l12, loadVal_frame hEq l13, loadVal_frame hEq l14,
    loadVal_frame hEq l15⟩

private theorem xformShellInRoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {vs : List XformVertModel} {pls : List XformPlaneModel}
    {hes : List XformHeModel} {nE : Nat}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → XformShellInRoAt p vs pls hes nE mR) :
    XformShellInRoAt p vs pls hes nE m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  obtain ⟨vPtr, pPtr, hPtr, pad, hNE, hPad, l0, l1, l2, l3, l4, l5, l6, l7, hV, hP, hH⟩ :=
    hR mR hRm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  have hS : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩
  exact ⟨vPtr, pPtr, hPtr, pad, hNE, hPad,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6, loadVal_frame hEq l7,
    xformVertRoArrayAt_frame hS (fun _ h => h ▸ hV),
    xformPlaneRoArrayAt_frame hS (fun _ h => h ▸ hP),
    xformHeRoArrayAt_frame hS (fun _ h => h ▸ hH)⟩

private theorem xformHeSlot_store {p : BitVec 64} (h : XformHeModel)
    (hv0 : h.v0 < 2 ^ 64) (hv1 : h.v1 < 2 ^ 64) (htw : h.twin < 2 ^ 64)
    (hnx : h.next < 2 ^ 64) (hpv : h.prev < 2 ^ 64) (hfc : h.face < 2 ^ 64)
    (hed : h.edge < 2 ^ 64) (hfl : h.flags < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (XformHeSlot p ⋆ R) m) :
    let m1 := storeMem m i64 p (BitVec.ofNat 64 h.v0)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofNat 64 h.v1)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofNat 64 h.twin)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofNat 64 h.next)
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofNat 64 h.prev)
    let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofNat 64 h.face)
    let m7 := storeMem m6 i64 (p + 48#64) (BitVec.ofNat 64 h.edge)
    let m8 := storeMem m7 i64 (p + 56#64) (BitVec.ofNat 64 h.flags)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧ (XformHeAt p h ⋆ R) m8 := by
  dsimp only
  obtain ⟨ma, mb, hu, hdj, ⟨ws, hlen, harr⟩, hmb⟩ := sep_iff.mp hm
  match ws, hlen, harr with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _, harr =>
    rw [array64_eight_eq_xp] at harr
    have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
        cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆
        cell64 (p + 48#64) w6 ⋆ cell64 (p + 56#64) w7) ⋆ R) m :=
      sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
    obtain ⟨ok0, m1⟩ := store_cell64 (BitVec.ofNat 64 h.v0) (fperm% h0 : (cell64 p w0 ⋆ _) m)
    obtain ⟨ok1, m2⟩ := store_cell64 (BitVec.ofNat 64 h.v1)
      (fperm% m1 : (cell64 (p + 8#64) w1 ⋆ _) _)
    obtain ⟨ok2, m3⟩ := store_cell64 (BitVec.ofNat 64 h.twin)
      (fperm% m2 : (cell64 (p + 16#64) w2 ⋆ _) _)
    obtain ⟨ok3, m4⟩ := store_cell64 (BitVec.ofNat 64 h.next)
      (fperm% m3 : (cell64 (p + 24#64) w3 ⋆ _) _)
    obtain ⟨ok4, m5⟩ := store_cell64 (BitVec.ofNat 64 h.prev)
      (fperm% m4 : (cell64 (p + 32#64) w4 ⋆ _) _)
    obtain ⟨ok5, m6⟩ := store_cell64 (BitVec.ofNat 64 h.face)
      (fperm% m5 : (cell64 (p + 40#64) w5 ⋆ _) _)
    obtain ⟨ok6, m7⟩ := store_cell64 (BitVec.ofNat 64 h.edge)
      (fperm% m6 : (cell64 (p + 48#64) w6 ⋆ _) _)
    obtain ⟨ok7, m8⟩ := store_cell64 (BitVec.ofNat 64 h.flags)
      (fperm% m7 : (cell64 (p + 56#64) w7 ⋆ _) _)
    refine ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ?_⟩
    obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp (by
      show ((cell64 p (BitVec.ofNat 64 h.v0) ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 h.v1) ⋆
        cell64 (p + 16#64) (BitVec.ofNat 64 h.twin) ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 h.next) ⋆
        cell64 (p + 32#64) (BitVec.ofNat 64 h.prev) ⋆ cell64 (p + 40#64) (BitVec.ofNat 64 h.face) ⋆
        cell64 (p + 48#64) (BitVec.ofNat 64 h.edge) ⋆
        cell64 (p + 56#64) (BitVec.ofNat 64 h.flags)) ⋆ R) _; exact fperm% m8)
    exact sep_iff.mpr ⟨mA, mB, hu', hdj',
      ⟨hv0, hv1, htw, hnx, hpv, hfc, hed, hfl, by rw [array64_eight_eq_xp]; exact hA'⟩, hB'⟩

private theorem xformHeArrayAt_append {p : BitVec 64} (xs ys : List XformHeModel) :
    XformHeArrayAt p (xs ++ ys) =
      (XformHeArrayAt p xs ⋆ XformHeArrayAt (p + BitVec.ofNat 64 (64 * xs.length)) ys) := by
  induction xs generalizing p with
  | nil =>
    funext m; simp only [List.nil_append, XformHeArrayAt, List.length_nil, Nat.mul_zero,
      BitVec.add_zero]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x xs ih =>
    funext m
    have hptr : p + 64#64 + BitVec.ofNat 64 (64 * xs.length) =
        p + BitVec.ofNat 64 (64 * (xs.length + 1)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
    simp only [List.cons_append, XformHeArrayAt, List.length_cons]
    rw [ih (p := p + 64#64), hptr]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem xformHeSlots_split_add {p : BitVec 64} (a b : Nat) :
    XformHeSlots p (a + b) =
      (XformHeSlots p a ⋆ XformHeSlots (p + BitVec.ofNat 64 (64 * a)) b) := by
  induction a generalizing p with
  | zero =>
    funext m; simp only [Nat.zero_add, XformHeSlots, Nat.mul_zero, BitVec.add_zero]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ k ih =>
    funext m
    have h1 : k + 1 + b = (k + b) + 1 := by omega
    have hPtr : p + 64#64 + BitVec.ofNat 64 (64 * k) =
        p + BitVec.ofNat 64 (64 * (k + 1)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [h1]; simp only [XformHeSlots]; rw [ih (p := p + 64#64), hPtr]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem xformHeSlots_append_one {base : BitVec 64} {xs : List XformHeModel}
    {rem : Nat} (hrem : 0 < rem) (h : XformHeModel)
    (hv0 : h.v0 < 2 ^ 64) (hv1 : h.v1 < 2 ^ 64) (htw : h.twin < 2 ^ 64)
    (hnx : h.next < 2 ^ 64) (hpv : h.prev < 2 ^ 64) (hfc : h.face < 2 ^ 64)
    (hed : h.edge < 2 ^ 64) (hfl : h.flags < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (XformHeArrayAt base xs ⋆
      XformHeSlots (base + BitVec.ofNat 64 (64 * xs.length)) rem ⋆ R) m) :
    let p := base + BitVec.ofNat 64 (64 * xs.length)
    let m1 := storeMem m i64 p (BitVec.ofNat 64 h.v0)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofNat 64 h.v1)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofNat 64 h.twin)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofNat 64 h.next)
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofNat 64 h.prev)
    let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofNat 64 h.face)
    let m7 := storeMem m6 i64 (p + 48#64) (BitVec.ofNat 64 h.edge)
    let m8 := storeMem m7 i64 (p + 56#64) (BitVec.ofNat 64 h.flags)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧
    (XformHeArrayAt base (xs ++ [h]) ⋆
      XformHeSlots (base + BitVec.ofNat 64 (64 * (xs.length + 1))) (rem - 1) ⋆ R) m8 := by
  dsimp only
  obtain ⟨k, hk⟩ : ∃ k, rem = k + 1 := ⟨rem - 1, by omega⟩
  rw [hk] at hm; simp only [XformHeSlots] at hm
  have hSl : (XformHeSlot (base + BitVec.ofNat 64 (64 * xs.length)) ⋆
      (XformHeArrayAt base xs ⋆
       XformHeSlots (base + BitVec.ofNat 64 (64 * xs.length) + 64#64) k ⋆ R)) m := by fperm hm
  obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hm8⟩ :=
    xformHeSlot_store h hv0 hv1 htw hnx hpv hfc hed hfl hSl
  refine ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ?_⟩
  rw [xformHeArrayAt_append]; simp only [XformHeArrayAt]
  have hPtr : base + BitVec.ofNat 64 (64 * xs.length) + 64#64 =
      base + BitVec.ofNat 64 (64 * (xs.length + 1)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
  have hkEq : rem - 1 = k := by omega
  rw [← hPtr, hkEq]; fperm hm8

private theorem xformShellOutAt_loads {p vPtr pPtr hPtr : BitVec 64}
    {capV nV capF nF capH nH nE pad : Nat} {ds : Int}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (XformShellOutAt p vPtr pPtr hPtr capV nV capF nF capH nH nE ds pad ⋆ R) m) :
    capV < 2 ^ 64 ∧ capF < 2 ^ 64 ∧ capH < 2 ^ 64 ∧ pad < 2 ^ 64 ∧
    loadVal m i64 p = some vPtr ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 capV) ∧
    loadVal m i64 (p + 24#64) = some pPtr ∧
    loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 capF) ∧
    loadVal m i64 (p + 48#64) = some hPtr ∧
    loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 capH) := by
  obtain ⟨ma, mb, hu, hdj, ⟨hcv, _, hcf, _, hch, _, _, _, hpd, harr⟩, hmb⟩ := sep_iff.mp hm
  have hA : (array64 p [vPtr, BitVec.ofNat 64 capV, BitVec.ofNat 64 nV,
      pPtr, BitVec.ofNat 64 capF, BitVec.ofNat 64 nF,
      hPtr, BitVec.ofNat 64 capH, BitVec.ofNat 64 nH,
      BitVec.ofNat 64 nE, BitVec.ofInt 64 ds, BitVec.ofNat 64 pad] ⋆ R) m :=
    sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
  refine ⟨hcv, hcf, hch, hpd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using loadVal_array64 (i := 0) (by simp) hA
  · simpa using loadVal_array64 (i := 1) (by simp) hA
  · simpa using loadVal_array64 (i := 3) (by simp) hA
  · simpa using loadVal_array64 (i := 4) (by simp) hA
  · simpa using loadVal_array64 (i := 6) (by simp) hA
  · simpa using loadVal_array64 (i := 7) (by simp) hA

private theorem xformShellOutAt_store_counts {p vPtr pPtr hPtr : BitVec 64}
    {capV nV capF nF capH nH nE pad : Nat} {ds : Int}
    (nV' nF' nH' nE' : Nat) (ds' : Int)
    (hnV' : nV' < 2 ^ 64) (hnF' : nF' < 2 ^ 64) (hnH' : nH' < 2 ^ 64) (hnE' : nE' < 2 ^ 64)
    (hds' : xformInI64Range ds') {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (XformShellOutAt p vPtr pPtr hPtr capV nV capF nF capH nH nE ds pad ⋆ R) m) :
    let m1 := storeMem m i64 (p + 16#64) (BitVec.ofNat 64 nV')
    let m2 := storeMem m1 i64 (p + 40#64) (BitVec.ofNat 64 nF')
    let m3 := storeMem m2 i64 (p + 64#64) (BitVec.ofNat 64 nH')
    let m4 := storeMem m3 i64 (p + 72#64) (BitVec.ofNat 64 nE')
    let m5 := storeMem m4 i64 (p + 80#64) (BitVec.ofInt 64 ds')
    storeOk m i64 (p + 16#64) ∧ storeOk m1 i64 (p + 40#64) ∧
    storeOk m2 i64 (p + 64#64) ∧ storeOk m3 i64 (p + 72#64) ∧
    storeOk m4 i64 (p + 80#64) ∧
    (XformShellOutAt p vPtr pPtr hPtr capV nV' capF nF' capH nH' nE' ds' pad ⋆ R) m5 := by
  dsimp only
  obtain ⟨ma, mb, hu, hdj, ⟨hcv, _, hcf, _, hch, _, _, _, hpd, harr⟩, hmb⟩ := sep_iff.mp hm
  rw [array64_twelve_eq_xp] at harr
  have h0 : ((cell64 p vPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 capV) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 nV) ⋆ cell64 (p + 24#64) pPtr ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 capF) ⋆ cell64 (p + 40#64) (BitVec.ofNat 64 nF) ⋆
      cell64 (p + 48#64) hPtr ⋆ cell64 (p + 56#64) (BitVec.ofNat 64 capH) ⋆
      cell64 (p + 64#64) (BitVec.ofNat 64 nH) ⋆ cell64 (p + 72#64) (BitVec.ofNat 64 nE) ⋆
      cell64 (p + 80#64) (BitVec.ofInt 64 ds) ⋆ cell64 (p + 88#64) (BitVec.ofNat 64 pad)) ⋆ R) m :=
    sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
  obtain ⟨ok1, m1⟩ := store_cell64 (BitVec.ofNat 64 nV')
    (fperm% h0 : (cell64 (p + 16#64) (BitVec.ofNat 64 nV) ⋆ _) m)
  obtain ⟨ok2, m2⟩ := store_cell64 (BitVec.ofNat 64 nF')
    (fperm% m1 : (cell64 (p + 40#64) (BitVec.ofNat 64 nF) ⋆ _) _)
  obtain ⟨ok3, m3⟩ := store_cell64 (BitVec.ofNat 64 nH')
    (fperm% m2 : (cell64 (p + 64#64) (BitVec.ofNat 64 nH) ⋆ _) _)
  obtain ⟨ok4, m4⟩ := store_cell64 (BitVec.ofNat 64 nE')
    (fperm% m3 : (cell64 (p + 72#64) (BitVec.ofNat 64 nE) ⋆ _) _)
  obtain ⟨ok5, m5⟩ := store_cell64 (BitVec.ofInt 64 ds')
    (fperm% m4 : (cell64 (p + 80#64) (BitVec.ofInt 64 ds) ⋆ _) _)
  refine ⟨ok1, ok2, ok3, ok4, ok5, ?_⟩
  obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp (by
    show ((cell64 p vPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 capV) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 nV') ⋆ cell64 (p + 24#64) pPtr ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 capF) ⋆ cell64 (p + 40#64) (BitVec.ofNat 64 nF') ⋆
      cell64 (p + 48#64) hPtr ⋆ cell64 (p + 56#64) (BitVec.ofNat 64 capH) ⋆
      cell64 (p + 64#64) (BitVec.ofNat 64 nH') ⋆ cell64 (p + 72#64) (BitVec.ofNat 64 nE') ⋆
      cell64 (p + 80#64) (BitVec.ofInt 64 ds') ⋆
      cell64 (p + 88#64) (BitVec.ofNat 64 pad)) ⋆ R) _; exact fperm% m5)
  exact sep_iff.mpr ⟨mA, mB, hu', hdj',
    ⟨hcv, hnV', hcf, hnF', hch, hnH', hnE', hds', hpd, by rw [array64_twelve_eq_xp]; exact hA'⟩,
    hB'⟩

private theorem bv64_mul_ofNat_xp {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : a * b < 2 ^ 64) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt h]

private theorem bv64_add_ofNat_xp {a b : Nat} (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  have ha : a % 2 ^ 64 = a := Nat.mod_eq_of_lt (by omega)
  have hb : b % 2 ^ 64 = b := Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    ha, hb, Nat.mod_eq_of_lt h]

private theorem xformVertSlots_split_k {p : BitVec 64} {k n cap : Nat}
    (hle : (k + 1) * n ≤ cap) :
    XformVertSlots (p + BitVec.ofNat 64 (32 * (k * n))) (cap - k * n) =
      (XformVertSlots (p + BitVec.ofNat 64 (32 * (k * n))) n ⋆
       XformVertSlots (p + BitVec.ofNat 64 (32 * ((k + 1) * n))) (cap - (k + 1) * n)) := by
  have hP : p + BitVec.ofNat 64 (32 * ((k + 1) * n)) =
      p + BitVec.ofNat 64 (32 * (k * n)) + BitVec.ofNat 64 (32 * n) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [Nat.add_mul, Nat.one_mul]; c0_grind
  have hS : cap - k * n = n + (cap - (k + 1) * n) := by
    rw [Nat.add_mul, Nat.one_mul] at hle ⊢; omega
  rw [hP, hS, xformVertSlots_split_add]

private theorem xformPlaneSlots_split_k {p : BitVec 64} {k n cap : Nat}
    (hle : (k + 1) * n ≤ cap) :
    XformPlaneSlots (p + BitVec.ofNat 64 (64 * (k * n))) (cap - k * n) =
      (XformPlaneSlots (p + BitVec.ofNat 64 (64 * (k * n))) n ⋆
       XformPlaneSlots (p + BitVec.ofNat 64 (64 * ((k + 1) * n))) (cap - (k + 1) * n)) := by
  have hP : p + BitVec.ofNat 64 (64 * ((k + 1) * n)) =
      p + BitVec.ofNat 64 (64 * (k * n)) + BitVec.ofNat 64 (64 * n) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [Nat.add_mul, Nat.one_mul]; c0_grind
  have hS : cap - k * n = n + (cap - (k + 1) * n) := by
    rw [Nat.add_mul, Nat.one_mul] at hle ⊢; omega
  rw [hP, hS, xformPlaneSlots_split_add]

private theorem xformHeSlots_split_k {p : BitVec 64} {k n cap : Nat}
    (hle : (k + 1) * n ≤ cap) :
    XformHeSlots (p + BitVec.ofNat 64 (64 * (k * n))) (cap - k * n) =
      (XformHeSlots (p + BitVec.ofNat 64 (64 * (k * n))) n ⋆
       XformHeSlots (p + BitVec.ofNat 64 (64 * ((k + 1) * n))) (cap - (k + 1) * n)) := by
  have hP : p + BitVec.ofNat 64 (64 * ((k + 1) * n)) =
      p + BitVec.ofNat 64 (64 * (k * n)) + BitVec.ofNat 64 (64 * n) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [Nat.add_mul, Nat.one_mul]; c0_grind
  have hS : cap - k * n = n + (cap - (k + 1) * n) := by
    rw [Nat.add_mul, Nat.one_mul] at hle ⊢; omega
  rw [hP, hS, xformHeSlots_split_add]

private theorem bv64_ptr_kn32 {p k : BitVec 64} {n : Nat} (hn : n < 2 ^ 64)
    (h : k.toNat * n < 2 ^ 64) :
    p + k * BitVec.ofNat 64 n * (32 : BitVec 64) = p + BitVec.ofNat 64 (32 * (k.toNat * n)) := by
  have hk : (k * BitVec.ofNat 64 n).toNat = k.toNat * n := by
    rw [BitVec.toNat_mul, bv64_ofNat_toNat_xp hn, Nat.mod_eq_of_lt h]
  rw [bv64_mul32_xp, hk]

private theorem bv64_ptr_kn64 {p k : BitVec 64} {n : Nat} (hn : n < 2 ^ 64)
    (h : k.toNat * n < 2 ^ 64) :
    p + k * BitVec.ofNat 64 n * (64 : BitVec 64) = p + BitVec.ofNat 64 (64 * (k.toNat * n)) := by
  have hk : (k * BitVec.ofNat 64 n).toNat = k.toNat * n := by
    rw [BitVec.toNat_mul, bv64_ofNat_toNat_xp hn, Nat.mod_eq_of_lt h]
  rw [bv64_mul64_xp, hk]

private theorem sep_eq_mem_weaken {P R : Mem 64 → Prop} {mR m : Mem 64}
    (hRm : R mR) (hm : (P ⋆ Eq mR) m) : (P ⋆ R) m := by
  obtain ⟨mA, mB, hu, hdj, hA, rfl⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨mA, mR, hu, hdj, hA, hRm⟩

private theorem loadVal_sep3_eq {A B C : Mem 64 → Prop} {mR m : Mem 64} {a v : BitVec 64}
    (hm : (A ⋆ B ⋆ (C ⋆ Eq mR)) m) (hl : loadVal mR i64 a = some v) :
    loadVal m i64 a = some v := loadVal_frame (by fperm hm : (Eq mR ⋆ (A ⋆ B ⋆ C)) m) hl

private theorem loadVal_sep7_eq {A B C D E F G : Mem 64 → Prop} {mR m : Mem 64} {a v : BitVec 64}
    (hm : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ Eq mR) m) (hl : loadVal mR i64 a = some v) :
    loadVal m i64 a = some v :=
  loadVal_frame (by fperm hm : (Eq mR ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G)) m) hl

private theorem array64_four_eq_w (p w0 w1 w2 w3 : BitVec 64) :
    array64 p [w0, w1, w2, w3] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3) := by
  simp only [array64, sep_emp]; sep_perm!

private theorem nat_mul_mod_r {a b : Nat} (hb : b < 2 ^ 64) (hab : a * b < 2 ^ 64) :
    a * (b % 2 ^ 64) % 2 ^ 64 = a * b := by
  rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hab]

private theorem nat_mod_mul_mod {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hab : a * b < 2 ^ 64) :
    a % 2 ^ 64 * (b % 2 ^ 64) % 2 ^ 64 = a * b := by
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hab]

private theorem xformVertSlots_step_ro {base srcPtr : BitVec 64} {vs xs : List XformVertModel}
    {rem : Nat} (hrem : 0 < rem) (v : XformVertModel)
    (hx : xformInI64Range v.x) (hy : xformInI64Range v.y)
    (hz : xformInI64Range v.z) (hw : xformInI64Range v.w)
    {mR m : Mem 64} (hRo0 : XformVertRoArrayAt srcPtr vs mR)
    (hm : (XformVertArrayAt base xs ⋆
      XformVertSlots (base + BitVec.ofNat 64 (32 * xs.length)) rem ⋆ Eq mR) m) :
    let p := base + BitVec.ofNat 64 (32 * xs.length)
    let m1 := storeMem m i64 p (BitVec.ofInt 64 v.x)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofInt 64 v.y)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofInt 64 v.z)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofInt 64 v.w)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧
    XformVertRoArrayAt srcPtr vs m1 ∧ XformVertRoArrayAt srcPtr vs m2 ∧
    (XformVertArrayAt base (xs ++ [v]) ⋆
      XformVertSlots (base + BitVec.ofNat 64 (32 * (xs.length + 1))) (rem - 1) ⋆ Eq mR) m4 := by
  dsimp only
  obtain ⟨ok0, ok1, ok2, ok3, hm4⟩ := xformVertSlots_append_one hrem v hx hy hz hw hm
  obtain ⟨k, hk⟩ : ∃ k, rem = k + 1 := ⟨rem - 1, by omega⟩
  rw [hk] at hm; simp only [XformVertSlots] at hm
  obtain ⟨ma, mb, hu, hdj, ⟨ws, hlen, harr⟩, hmb⟩ :=
    sep_iff.mp (fperm% hm : (XformVertSlot (base + BitVec.ofNat 64 (32 * xs.length)) ⋆ _) m)
  match ws, hlen, harr with
  | [w0, w1, w2, w3], _, harr =>
    rw [array64_four_eq_w] at harr
    have h0 : ((cell64 (base + BitVec.ofNat 64 (32 * xs.length)) w0 ⋆
        cell64 (base + BitVec.ofNat 64 (32 * xs.length) + 8#64) w1 ⋆
        cell64 (base + BitVec.ofNat 64 (32 * xs.length) + 16#64) w2 ⋆
        cell64 (base + BitVec.ofNat 64 (32 * xs.length) + 24#64) w3) ⋆
        (XformVertArrayAt base xs ⋆
         XformVertSlots (base + BitVec.ofNat 64 (32 * xs.length) + 32#64) k ⋆ Eq mR)) m :=
      sep_iff.mpr ⟨ma, mb, hu, hdj, harr, by fperm hmb⟩
    obtain ⟨_, hm1⟩ := store_cell64 (BitVec.ofInt 64 v.x)
      (fperm% h0 : (cell64 (base + BitVec.ofNat 64 (32 * xs.length)) w0 ⋆ _) m)
    obtain ⟨_, hm2⟩ := store_cell64 (BitVec.ofInt 64 v.y)
      (fperm% hm1 : (cell64 (base + BitVec.ofNat 64 (32 * xs.length) + 8#64) w1 ⋆ _) _)
    have hRo1 := xformVertRoArrayAt_frame (R := Eq mR)
      (P := cell64 (base + BitVec.ofNat 64 (32 * xs.length)) (BitVec.ofInt 64 v.x) ⋆
        cell64 (base + BitVec.ofNat 64 (32 * xs.length) + 8#64) w1 ⋆
        cell64 (base + BitVec.ofNat 64 (32 * xs.length) + 16#64) w2 ⋆
        cell64 (base + BitVec.ofNat 64 (32 * xs.length) + 24#64) w3 ⋆
        XformVertArrayAt base xs ⋆
        XformVertSlots (base + BitVec.ofNat 64 (32 * xs.length) + 32#64) k)
      (by fperm hm1) (fun _ h => h ▸ hRo0)
    have hRo2 := xformVertRoArrayAt_frame (R := Eq mR)
      (P := cell64 (base + BitVec.ofNat 64 (32 * xs.length)) (BitVec.ofInt 64 v.x) ⋆
        cell64 (base + BitVec.ofNat 64 (32 * xs.length) + 8#64) (BitVec.ofInt 64 v.y) ⋆
        cell64 (base + BitVec.ofNat 64 (32 * xs.length) + 16#64) w2 ⋆
        cell64 (base + BitVec.ofNat 64 (32 * xs.length) + 24#64) w3 ⋆
        XformVertArrayAt base xs ⋆
        XformVertSlots (base + BitVec.ofNat 64 (32 * xs.length) + 32#64) k)
      (by fperm hm2) (fun _ h => h ▸ hRo0)
    exact ⟨ok0, ok1, ok2, ok3, hRo1, hRo2, hm4⟩

private theorem xformLinearArrayVerts_len (vs : List XformVertModel) (dx dy dz : Int) :
    ∀ k : Nat, (xformLinearArrayVerts vs dx dy dz k).length = k * vs.length
  | 0 => by simp [xformLinearArrayVerts]
  | k + 1 => by
      simp only [xformLinearArrayVerts, List.length_append, List.length_map,
        xformLinearArrayVerts_len vs dx dy dz k]; rw [Nat.add_mul, Nat.one_mul]

private theorem xformLinearArrayPlanes_len (pls : List XformPlaneModel) (dx dy dz : Int) :
    ∀ k : Nat, (xformLinearArrayPlanes pls dx dy dz k).length = k * pls.length
  | 0 => by simp [xformLinearArrayPlanes]
  | k + 1 => by
      simp only [xformLinearArrayPlanes, List.length_append, List.length_map,
        xformLinearArrayPlanes_len pls dx dy dz k]; rw [Nat.add_mul, Nat.one_mul]

private theorem xformPolarArrayVerts_append (vs : List XformVertModel) :
    ∀ (ms1 ms2 : List XformMat3Model),
      xformPolarArrayVerts vs (ms1 ++ ms2) =
        xformPolarArrayVerts vs ms1 ++ xformPolarArrayVerts vs ms2
  | [], _ => by simp [xformPolarArrayVerts]
  | m :: ms1, ms2 => by
      simp only [List.cons_append, xformPolarArrayVerts, xformPolarArrayVerts_append vs ms1 ms2,
        List.append_assoc]

private theorem xformPolarArrayVerts_len (vs : List XformVertModel) :
    ∀ (ms : List XformMat3Model), (xformPolarArrayVerts vs ms).length = ms.length * vs.length
  | [] => by simp [xformPolarArrayVerts]
  | m :: ms => by
      simp only [xformPolarArrayVerts, List.length_append, List.length_map, List.length_cons,
        xformPolarArrayVerts_len vs ms]; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem xformPolarArrayPlanes_append (pls : List XformPlaneModel) :
    ∀ (idx : Nat) (ms1 ms2 : List XformMat3Model),
      xformPolarArrayPlanes pls idx (ms1 ++ ms2) =
        xformPolarArrayPlanes pls idx ms1 ++ xformPolarArrayPlanes pls (idx + ms1.length) ms2
  | _, [], _ => by simp [xformPolarArrayPlanes]
  | idx, m :: ms1, ms2 => by
      simp only [List.cons_append, xformPolarArrayPlanes, List.length_cons,
        xformPolarArrayPlanes_append pls (idx + 1) ms1 ms2, List.append_assoc]
      rw [show idx + 1 + ms1.length = idx + (ms1.length + 1) by omega]

private theorem xformPolarArrayPlanes_len (pls : List XformPlaneModel) :
    ∀ (idx : Nat) (ms : List XformMat3Model),
      (xformPolarArrayPlanes pls idx ms).length = ms.length * pls.length
  | _, [] => by simp [xformPolarArrayPlanes]
  | idx, m :: ms => by
      simp only [xformPolarArrayPlanes, List.length_append, List.length_map, List.length_cons,
        xformPolarArrayPlanes_len pls (idx + 1) ms]; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem nat_mul_lt64_of_max {a b : Nat} (ha : a ≤ xformMaxCopies)
    (hb : b ≤ xformMaxCount) : a * b < 2 ^ 64 := by
  have h1 : a * b ≤ xformMaxCopies * xformMaxCount := Nat.mul_le_mul ha hb
  unfold xformMaxCopies xformMaxCount at h1; omega

private theorem nat_mul_succ_lt64 {k a b : Nat} (hk : k < a) (h : a * b < 2 ^ 64) :
    (k + 1) * b < 2 ^ 64 := by
  have := Nat.mul_le_mul_right b (show k + 1 ≤ a by omega); omega

/-! ## 2. `check_shell_watertight_wp` (`8`) & `emit_he_copy_wp` (`Helper 4`) -/

private def XformHeValidAt (hes : List XformHeModel) (nV nF nE k : Nat)
    (hk : k < hes.length) : Prop :=
  let h := hes[k]'hk
  h.v0 < nV ∧ h.v1 < nV ∧ h.v0 ≠ h.v1 ∧ h.face < nF ∧ h.edge < nE ∧
  ∃ (htw : h.twin < hes.length) (hnx : h.next < hes.length) (hpv : h.prev < hes.length),
    h.twin ≠ k ∧ h.next ≠ k ∧ h.prev ≠ k ∧
    (hes[h.twin]'htw).twin = k ∧ (hes[h.twin]'htw).v0 = h.v1 ∧
    (hes[h.twin]'htw).v1 = h.v0 ∧ (hes[h.twin]'htw).edge = h.edge ∧
    (hes[h.next]'hnx).prev = k ∧ (hes[h.prev]'hpv).next = k ∧
    (hes[h.next]'hnx).v0 = h.v1 ∧ (hes[h.next]'hnx).face = h.face

public theorem brep_xform_check_shell_watertight_wp (Γ : Env) :
    ∀ xs m Q X, brepXformCheckShellWatertightSpec xs m Q X →
      Func.wp Γ brep_xform_check_shell_watertight.body xs m Q X := by
  dsimp [brep_xform_check_shell_watertight]
  rintro ⟨hePtr, nHeBv, nVBv, nFBv, nEBv, ⟨⟩⟩ m Q X ⟨hes, rfl, hArr, hQ0⟩
  have hQ : XpHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hLenLt := hArr.1
  have hLen64 := bv64_ofNat_toNat_xp (n := hes.length) (by omega)
  have hMaxN : (0x0FFFFFFF : BitVec 64).toNat = xformMaxCount := rfl
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  unfold Func.wp brep_xform_check_shell_watertight_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have h0 : hes.length = 0 := by have := congrArg BitVec.toNat hc; rwa [hLen64] at this
        exact fail6_wt_post (fun hw => by have := hw.1; omega) hQ
    · ftactic => exact fail6_wt_post (fun hw => by have := hw.2.1; omega) hQ
    · ftactic =>
        have h0 : nVBv.toNat = 0 := congrArg BitVec.toNat hc
        exact fail6_wt_post (fun hw => by have := hw.2.2.1; omega) hQ
    · ftactic => exact fail6_wt_post (fun hw => by have := hw.2.2.2.1; omega) hQ
    · ftactic =>
        have h0 : nFBv.toNat = 0 := congrArg BitVec.toNat hc
        exact fail6_wt_post (fun hw => by have := hw.2.2.2.2.1; omega) hQ
    · ftactic => exact fail6_wt_post (fun hw => by have := hw.2.2.2.2.2.1; omega) hQ
    · ftactic =>
        have h0 : nEBv.toNat = 0 := congrArg BitVec.toNat hc
        exact fail6_wt_post (fun hw => by have := hw.2.2.2.2.2.2.1; omega) hQ
    · ftactic => exact fail6_wt_post (fun hw => by have := hw.2.2.2.2.2.2.2.1; omega) hQ
    ftactic =>
    rename_i hHeNz hHeLe hVNz hVLe hFNz hFLe hENz
    have hHePos : 0 < hes.length := Classical.byContradiction fun h0 =>
      hHeNz (by rw [show hes.length = 0 by omega]; rfl)
    have hVPos : 0 < nVBv.toNat := Classical.byContradiction fun h0 =>
      hVNz (BitVec.eq_of_toNat_eq (by omega))
    have hFPos : 0 < nFBv.toNat := Classical.byContradiction fun h0 =>
      hFNz (BitVec.eq_of_toNat_eq (by omega))
    have hEPos : 0 < nEBv.toNat := Classical.byContradiction fun h0 =>
      hENz (BitVec.eq_of_toNat_eq (by omega))
    have hHeMax : hes.length ≤ xformMaxCount := by omega
    have hVMax : nVBv.toNat ≤ xformMaxCount := by omega
    have hFMax : nFBv.toNat ≤ xformMaxCount := by omega
    have hEMax : nEBv.toNat ≤ xformMaxCount := by omega
    floop_inv
      (inv := fun (i, ()) ml =>
        ml = m ∧ i.toNat ≤ hes.length ∧
        ∀ (k : Nat) (hk : k < hes.length), k < i.toNat →
          XformHeValidAt hes nVBv.toNat nFBv.toNat nEBv.toNat k hk)
      (μ := fun (i, ()) => hes.length - i.toNat)
    · fjump; exact ⟨rfl, by omega, fun _ _ hk => by omega⟩
    · rename_i ih hiLe hPrev
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hiLt : i.toNat < hes.length := by omega
          have hi1Nat := bv64_add1_toNat_xp (x := i) (by omega)
          have hHi := hArr.2 i.toNat hiLt
          rw [← bv64_mul64_xp] at hHi
          rcases hHi with ⟨hv0_64, hv1_64, htw_64, hnx_64, hpv_64, hfc_64, hed_64, _,
            lv0, lv1, ltw, lnx, lpv, lfc, led, _⟩
          have hv0N := bv64_ofNat_toNat_xp hv0_64; have hv1N := bv64_ofNat_toNat_xp hv1_64
          have htwN := bv64_ofNat_toNat_xp htw_64; have hnxN := bv64_ofNat_toNat_xp hnx_64
          have hpvN := bv64_ofNat_toNat_xp hpv_64; have hfcN := bv64_ofNat_toNat_xp hfc_64
          have hedN := bv64_ofNat_toNat_xp hed_64
          sym =>
            fsteps_nogrp; ftactic => apply wp_load64_xp lv0
            fsteps_nogrp; ftactic => apply wp_load64_xp lv1
            fsteps_nogrp; ftactic => apply wp_load64_xp ltw
            fsteps_nogrp; ftactic => apply wp_load64_xp lnx
            fsteps_nogrp; ftactic => apply wp_load64_xp lpv
            fsteps_nogrp; ftactic => apply wp_load64_xp lfc
            fsteps_nogrp; ftactic => apply wp_load64_xp led
            fsteps_nogrp
            · ftactic =>
                exact fail6_wt_post (fun hw => by
                  have := (hw.2.2.2.2.2.2.2.2 i.toNat hiLt).1; omega) hQ
            · ftactic =>
                exact fail6_wt_post (fun hw => by
                  have := (hw.2.2.2.2.2.2.2.2 i.toNat hiLt).2.1; omega) hQ
            · ftactic =>
                have hn := congrArg BitVec.toNat hc; rw [hv0N, hv1N] at hn
                exact fail6_wt_post (fun hw => (hw.2.2.2.2.2.2.2.2 i.toNat hiLt).2.2.1 hn) hQ
            · ftactic =>
                exact fail6_wt_post (fun hw => by
                  have := (hw.2.2.2.2.2.2.2.2 i.toNat hiLt).2.2.2.1; omega) hQ
            · ftactic =>
                exact fail6_wt_post (fun hw => by
                  have := (hw.2.2.2.2.2.2.2.2 i.toNat hiLt).2.2.2.2.1; omega) hQ
            · ftactic =>
                exact fail6_wt_post (fun hw => by
                  obtain ⟨htw, _⟩ := (hw.2.2.2.2.2.2.2.2 i.toNat hiLt).2.2.2.2.2; omega) hQ
            · ftactic =>
                have hn := congrArg BitVec.toNat hc; rw [htwN] at hn
                exact fail6_wt_post (fun hw => by
                  obtain ⟨_, _, _, hne, _⟩ := (hw.2.2.2.2.2.2.2.2 i.toNat hiLt).2.2.2.2.2
                  exact hne hn) hQ
            · ftactic =>
                exact fail6_wt_post (fun hw => by
                  obtain ⟨_, hnx, _⟩ := (hw.2.2.2.2.2.2.2.2 i.toNat hiLt).2.2.2.2.2; omega) hQ
            · ftactic =>
                have hn := congrArg BitVec.toNat hc; rw [hnxN] at hn
                exact fail6_wt_post (fun hw => by
                  obtain ⟨_, _, _, _, hne, _⟩ := (hw.2.2.2.2.2.2.2.2 i.toNat hiLt).2.2.2.2.2
                  exact hne hn) hQ
            · ftactic =>
                exact fail6_wt_post (fun hw => by
                  obtain ⟨_, _, hpv, _⟩ := (hw.2.2.2.2.2.2.2.2 i.toNat hiLt).2.2.2.2.2; omega) hQ
            · ftactic =>
                have hn := congrArg BitVec.toNat hc; rw [hpvN] at hn
                exact fail6_wt_post (fun hw => by
                  obtain ⟨_, _, _, _, _, hne, _⟩ := (hw.2.2.2.2.2.2.2.2 i.toNat hiLt).2.2.2.2.2
                  exact hne hn) hQ
            ftactic =>
            rename_i hv0L hv1L hvNe hfcL hedL htwL htwNe hnxL hnxNe hpvL
            have hpvNe := hc
            have htwLt : (hes[i.toNat]'hiLt).twin < hes.length := by omega
            have hnxLt : (hes[i.toNat]'hiLt).next < hes.length := by omega
            have hpvLt : (hes[i.toNat]'hiLt).prev < hes.length := by omega
            have hTw : XformHeRoAt (hePtr + BitVec.ofNat 64 (hes[i.toNat]'hiLt).twin * 64)
                (hes[(hes[i.toNat]'hiLt).twin]'htwLt) m := by
              rw [bv64_mul64_xp, htwN]; exact hArr.2 (hes[i.toNat]'hiLt).twin htwLt
            have hNx : XformHeRoAt (hePtr + BitVec.ofNat 64 (hes[i.toNat]'hiLt).next * 64)
                (hes[(hes[i.toNat]'hiLt).next]'hnxLt) m := by
              rw [bv64_mul64_xp, hnxN]; exact hArr.2 (hes[i.toNat]'hiLt).next hnxLt
            have hPv : XformHeRoAt (hePtr + BitVec.ofNat 64 (hes[i.toNat]'hiLt).prev * 64)
                (hes[(hes[i.toNat]'hiLt).prev]'hpvLt) m := by
              rw [bv64_mul64_xp, hpvN]; exact hArr.2 (hes[i.toNat]'hiLt).prev hpvLt
            rcases hTw with ⟨htwv0_64, htwv1_64, htwtw_64, _, _, _, htwed_64, _,
              ltwv0, ltwv1, ltwtw, _, _, _, ltwed, _⟩
            rcases hNx with ⟨hnxv0_64, _, _, _, hnxpv_64, hnxfc_64, _, _,
              lnxv0, _, _, _, lnxpv, lnxfc, _, _⟩
            rcases hPv with ⟨_, _, _, hpvnx_64, _, _, _, _, _, _, _, lpvnx, _, _, _, _⟩
            have hEqN : ∀ {a : Nat} {b : BitVec 64}, a < 2 ^ 64 →
                (BitVec.ofNat 64 a = b ↔ a = b.toNat) := fun ha =>
              ⟨fun h => by have := congrArg BitVec.toNat h; rwa [bv64_ofNat_toNat_xp ha] at this,
               fun h => BitVec.eq_of_toNat_eq (by rw [bv64_ofNat_toNat_xp ha]; exact h)⟩
            have hEqN2 : ∀ {a b : Nat}, a < 2 ^ 64 → b < 2 ^ 64 →
                (BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b) := fun ha hb =>
              ⟨fun h => by
                have := congrArg BitVec.toNat h
                rwa [bv64_ofNat_toNat_xp ha, bv64_ofNat_toNat_xp hb] at this,
               fun h => by subst h; rfl⟩
            sym =>
              fsteps_nogrp; ftactic => apply wp_load64_xp ltwtw
              fsteps_nogrp
              · ftactic => exact fail6_wt_post (fun hw => by
                  obtain ⟨_, _, _, _, _, _, h1, _⟩ := (hw.2.2.2.2.2.2.2.2 i.toNat hiLt).2.2.2.2.2
                  exact hc ((hEqN htwtw_64).mpr h1)) hQ
              fsteps_nogrp; ftactic => apply wp_load64_xp ltwv0
              fsteps_nogrp
              · ftactic => exact fail6_wt_post (fun hw => by
                  obtain ⟨_, _, _, _, _, _, _, h1, _⟩ :=
                    (hw.2.2.2.2.2.2.2.2 i.toNat hiLt).2.2.2.2.2
                  exact hc ((hEqN2 htwv0_64 hv1_64).mpr h1)) hQ
              fsteps_nogrp; ftactic => apply wp_load64_xp ltwv1
              fsteps_nogrp
              · ftactic => exact fail6_wt_post (fun hw => by
                  obtain ⟨_, _, _, _, _, _, _, _, h1, _⟩ :=
                    (hw.2.2.2.2.2.2.2.2 i.toNat hiLt).2.2.2.2.2
                  exact hc ((hEqN2 htwv1_64 hv0_64).mpr h1)) hQ
              fsteps_nogrp; ftactic => apply wp_load64_xp ltwed
              fsteps_nogrp
              · ftactic => exact fail6_wt_post (fun hw => by
                  obtain ⟨_, _, _, _, _, _, _, _, _, h1, _⟩ :=
                    (hw.2.2.2.2.2.2.2.2 i.toNat hiLt).2.2.2.2.2
                  exact hc ((hEqN2 htwed_64 hed_64).mpr h1)) hQ
              fsteps_nogrp; ftactic => apply wp_load64_xp lnxpv
              fsteps_nogrp
              · ftactic => exact fail6_wt_post (fun hw => by
                  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1, _⟩ :=
                    (hw.2.2.2.2.2.2.2.2 i.toNat hiLt).2.2.2.2.2
                  exact hc ((hEqN hnxpv_64).mpr h1)) hQ
              fsteps_nogrp; ftactic => apply wp_load64_xp lpvnx
              fsteps_nogrp
              · ftactic => exact fail6_wt_post (fun hw => by
                  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h1, _⟩ :=
                    (hw.2.2.2.2.2.2.2.2 i.toNat hiLt).2.2.2.2.2
                  exact hc ((hEqN hpvnx_64).mpr h1)) hQ
              fsteps_nogrp; ftactic => apply wp_load64_xp lnxv0
              fsteps_nogrp
              · ftactic => exact fail6_wt_post (fun hw => by
                  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, _⟩ :=
                    (hw.2.2.2.2.2.2.2.2 i.toNat hiLt).2.2.2.2.2
                  exact hc ((hEqN2 hnxv0_64 hv1_64).mpr h1)) hQ
              fsteps_nogrp; ftactic => apply wp_load64_xp lnxfc
              fsteps_nogrp
              · ftactic => exact fail6_wt_post (fun hw => by
                  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h1⟩ :=
                    (hw.2.2.2.2.2.2.2.2 i.toNat hiLt).2.2.2.2.2
                  exact hc ((hEqN2 hnxfc_64 hfc_64).mpr h1)) hQ
              · ftactic => omega
              · ftactic =>
                rename_i hTwTwBv hTwV0Bv hTwV1Bv hTwEdBv hNxPvBv hPvNxBv hNxV0Bv
                refine ⟨rfl, by omega, fun k hk hkl => ?_⟩
                by_cases hke : k = i.toNat
                · subst hke
                  exact ⟨by omega, by omega,
                    fun h => hvNe ((hEqN2 hv0_64 hv1_64).mpr h),
                    by omega, by omega, htwLt, hnxLt, hpvLt,
                    fun h => htwNe ((hEqN htw_64).mpr h),
                    fun h => hnxNe ((hEqN hnx_64).mpr h),
                    fun h => hpvNe ((hEqN hpv_64).mpr h),
                    (hEqN htwtw_64).mp hTwTwBv, (hEqN2 htwv0_64 hv1_64).mp hTwV0Bv,
                    (hEqN2 htwv1_64 hv0_64).mp hTwV1Bv,
                    (hEqN2 htwed_64 hed_64).mp hTwEdBv,
                    (hEqN hnxpv_64).mp hNxPvBv, (hEqN hpvnx_64).mp hPvNxBv,
                    (hEqN2 hnxv0_64 hv1_64).mp hNxV0Bv,
                    (hEqN2 hnxfc_64 hfc_64).mp hc⟩
                · exact hPrev k hk (by omega)
        · ftactic =>
          have hiEq : i.toNat = hes.length := by omega
          exact hQ.val 1#64 (Or.inl rfl)
            ⟨fun _ => ⟨hHePos, hHeMax, hVPos, hVMax, hFPos, hFMax, hEPos, hEMax,
              fun k hk => hPrev k hk (by omega)⟩, fun _ => rfl⟩

public theorem brep_xform_emit_he_copy_wp (Γ : Env) :
    ∀ xs m Q X, brepXformEmitHeCopySpec xs m Q X →
      Func.wp Γ brep_xform_emit_he_copy.body xs m Q X := by
  dsimp [brep_xform_emit_he_copy]
  rintro ⟨srcPtr, dstPtr, copyBv, mirBv, ⟨⟩⟩ m Q X
    ⟨vs, pls, hes, nE, R, hW, hV64, hF64, hH64, hE64, hm, hRoR, hQ0⟩
  have hQ : XpHoldQ _ := ⟨hQ0⟩; clear hQ0
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hmEq : (XformHeSlots dstPtr hes.length ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩
  have hEqR0 : (Eq mR ⋆ XformHeSlots dstPtr hes.length) m := by fperm hmEq
  have hSh0 := hRoR mR hRm
  obtain ⟨vPtr, pPtr, hPtr, _, hNE64, _, _, hLnV0, _, hLnF0, hLh0, hLnH0, hLnE0, _,
    hVRo0, hPRo0, hHeRo0⟩ := hSh0
  have lnV := loadVal_frame hEqR0 hLnV0; have lnF := loadVal_frame hEqR0 hLnF0
  have lhPtr := loadVal_frame hEqR0 hLh0; have lnH := loadVal_frame hEqR0 hLnH0
  have lnE := loadVal_frame hEqR0 hLnE0
  have hLenLt := hHeRo0.1
  have hLen64 := bv64_ofNat_toNat_xp (n := hes.length) (by omega)
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have hMulLe : ∀ (a : Nat), a < 2 ^ 64 → copyBv.toNat * a < 2 ^ 64 →
      copyBv * BitVec.ofNat 64 a = BitVec.ofNat 64 (copyBv.toNat * a) := fun a ha h => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, bv64_ofNat_toNat_xp ha, bv64_ofNat_toNat_xp h, Nat.mod_eq_of_lt h]
  have hVOff := hMulLe vs.length (by have := hVRo0.1; omega)
    (by rw [Nat.add_mul, Nat.one_mul] at hV64; omega)
  have hFOff := hMulLe pls.length (by have := hPRo0.1; omega)
    (by rw [Nat.add_mul, Nat.one_mul] at hF64; omega)
  have hHOff := hMulLe hes.length (by omega) (by rw [Nat.add_mul, Nat.one_mul] at hH64; omega)
  have hEOff := hMulLe nE hNE64 (by rw [Nat.add_mul, Nat.one_mul] at hE64; omega)
  let mirB : Bool := decide (mirBv ≠ 0#64)
  let fHe := xformEmitHe (copyBv.toNat * vs.length) (copyBv.toNat * pls.length)
    (copyBv.toNat * hes.length) (copyBv.toNat * nE) mirB
  unfold Func.wp brep_xform_emit_he_copy_body
  sym =>
    fsteps_nogrp; ftactic => apply wp_load64_xp lhPtr
    fsteps_nogrp; ftactic => apply wp_load64_xp lnH
    fsteps_nogrp; ftactic => apply wp_load64_xp lnV
    fsteps_nogrp; ftactic => apply wp_load64_xp lnF
    fsteps_nogrp; ftactic => apply wp_load64_xp lnE
    fsteps_nogrp
    ftactic =>
    floop_inv
      (inv := fun (i, ()) ml =>
        i.toNat ≤ hes.length ∧
        (XformHeArrayAt dstPtr ((hes.take i.toNat).map fHe) ⋆
         XformHeSlots (dstPtr + BitVec.ofNat 64 (64 * i.toNat)) (hes.length - i.toNat) ⋆ Eq mR) ml)
      (μ := fun (i, ()) => hes.length - i.toNat)
    · fjump; refine ⟨by omega, ?_⟩
      simp only [h0N, List.take_zero, List.map_nil, XformHeArrayAt, Nat.mul_zero,
        BitVec.add_zero, Nat.sub_zero]; fperm hmEq
    · rename_i ml ih hiLe hMem
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hiLt : i.toNat < hes.length := by omega
          have hi1Nat := bv64_add1_toNat_xp (x := i) (by omega)
          have hHeRo' := xformHeRoArrayAt_frame (R := Eq mR)
            (P := XformHeArrayAt dstPtr _ ⋆ XformHeSlots _ _) (by fperm hMem)
            (fun _ h => h ▸ hHeRo0)
          have hHi := hHeRo'.2 i.toNat hiLt
          rw [← bv64_mul64_xp] at hHi
          rcases hHi with ⟨_, _, _, _, _, _, _, _, lv0, lv1, ltw, lnx, lpv, lfc, led, _⟩
          rcases hW.2.2.2.2.2.2.2.2 i.toNat hiLt with
            ⟨hv0L, hv1L, _, hfcL, hedL, htwL, hnxL, hpvL, _⟩
          have hLenTake : ((hes.take i.toNat).map fHe).length = i.toNat := by
            rw [List.length_map, List.length_take_of_le (by omega)]
          have hMem' : (XformHeArrayAt dstPtr ((hes.take i.toNat).map fHe) ⋆
              XformHeSlots (dstPtr + BitVec.ofNat 64 (64 * ((hes.take i.toNat).map fHe).length))
                (hes.length - i.toNat) ⋆ Eq mR) ml := by rwa [hLenTake]
          have hBnd : ∀ (x a : Nat), x < a → (copyBv.toNat + 1) * a < 2 ^ 64 →
              x + copyBv.toNat * a < 2 ^ 64 := fun x a hx htot => by
            rw [Nat.add_mul, Nat.one_mul] at htot; omega
          have hElemBnd :
              let e := fHe (hes[i.toNat]'hiLt)
              e.v0 < 2 ^ 64 ∧ e.v1 < 2 ^ 64 ∧ e.twin < 2 ^ 64 ∧ e.next < 2 ^ 64 ∧
              e.prev < 2 ^ 64 ∧ e.face < 2 ^ 64 ∧ e.edge < 2 ^ 64 ∧ e.flags < 2 ^ 64 := by
            dsimp only [fHe, xformEmitHe]; split
            · exact ⟨hBnd _ _ hv1L hV64, hBnd _ _ hv0L hV64, hBnd _ _ htwL hH64,
                hBnd _ _ hpvL hH64, hBnd _ _ hnxL hH64, hBnd _ _ hfcL hF64,
                hBnd _ _ hedL hE64, by dsimp; omega⟩
            · exact ⟨hBnd _ _ hv0L hV64, hBnd _ _ hv1L hV64, hBnd _ _ htwL hH64,
                hBnd _ _ hnxL hH64, hBnd _ _ hpvL hH64, hBnd _ _ hfcL hF64,
                hBnd _ _ hedL hE64, by dsimp; omega⟩
          obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hNextMem⟩ :=
            xformHeSlots_append_one (by omega) (fHe (hes[i.toNat]'hiLt))
              hElemBnd.1 hElemBnd.2.1 hElemBnd.2.2.1 hElemBnd.2.2.2.1
              hElemBnd.2.2.2.2.1 hElemBnd.2.2.2.2.2.1 hElemBnd.2.2.2.2.2.2.1
              hElemBnd.2.2.2.2.2.2.2 hMem'
          rw [hLenTake] at ok0 ok1 ok2 ok3 ok4 ok5 ok6 ok7 hNextMem
          rw [← bv64_mul64_xp] at ok0 ok1 ok2 ok3 ok4 ok5 ok6 ok7 hNextMem
          have hTakeSnoc : (hes.take (i.toNat + 1)).map fHe =
              (hes.take i.toNat).map fHe ++ [fHe (hes[i.toNat]'hiLt)] := by
            rw [List.take_succ_eq_append_getElem hiLt, List.map_append, List.map_singleton]
          have hSub : hes.length - i.toNat - 1 = hes.length - (i.toNat + 1) := by omega
          sym =>
            fsteps_nogrp; ftactic => apply wp_load64_xp lv0
            fsteps_nogrp; ftactic => apply wp_load64_xp lv1
            fsteps_nogrp; ftactic => apply wp_load64_xp ltw
            fsteps_nogrp; ftactic => apply wp_load64_xp lnx
            fsteps_nogrp; ftactic => apply wp_load64_xp lpv
            fsteps_nogrp; ftactic => apply wp_load64_xp lfc
            fsteps_nogrp; ftactic => apply wp_load64_xp led
            fsteps_nogrp
            ftactic =>
            apply wp_join_group (ts := [])
              (P := fun () m1 =>
                (XformHeArrayAt dstPtr ((hes.take (i.toNat + 1)).map fHe) ⋆
                 XformHeSlots (dstPtr + BitVec.ofNat 64 (64 * (i.toNat + 1)))
                   (hes.length - (i.toNat + 1)) ⋆ Eq mR) m1)
            · rintro _Je ⟨⟩ m1 hm1
              sym =>
                fsteps_nogrp
                · ftactic => omega
                · ftactic => rw [hi1Nat]; exact ⟨by omega, hm1⟩
            · intro _Je _hJe
              sym =>
                fsteps_nogrp
                · ftactic =>
                  have hMir0 : mirBv = 0#64 := hc
                  have hFe : fHe (hes[i.toNat]'hiLt) =
                      ⟨(hes[i.toNat]'hiLt).v0 + copyBv.toNat * vs.length,
                       (hes[i.toNat]'hiLt).v1 + copyBv.toNat * vs.length,
                       (hes[i.toNat]'hiLt).twin + copyBv.toNat * hes.length,
                       (hes[i.toNat]'hiLt).next + copyBv.toNat * hes.length,
                       (hes[i.toNat]'hiLt).prev + copyBv.toNat * hes.length,
                       (hes[i.toNat]'hiLt).face + copyBv.toNat * pls.length,
                       (hes[i.toNat]'hiLt).edge + copyBv.toNat * nE, 0⟩ := by
                    simp [fHe, xformEmitHe, mirB, hMir0]
                  rw [hFe] at ok1 ok2 ok3 ok4 ok5 ok6 ok7 hNextMem
                  sym =>
                    fsteps_nogrp; ftactic =>
                      apply wp_store64_eq_w
                        (by rw [hVOff, bv64_add_ofNat_xp (hBnd _ _ hv0L hV64)]) ok0
                    fsteps_nogrp; ftactic =>
                      apply wp_store64_eq_w
                        (by rw [hVOff, bv64_add_ofNat_xp (hBnd _ _ hv1L hV64)]) ok1
                    fsteps_nogrp; ftactic =>
                      apply wp_store64_eq_w
                        (by rw [hHOff, bv64_add_ofNat_xp (hBnd _ _ htwL hH64)]) ok2
                    fsteps_nogrp; ftactic =>
                      apply wp_store64_eq_w
                        (by rw [hHOff, bv64_add_ofNat_xp (hBnd _ _ hnxL hH64)]) ok3
                    fsteps_nogrp; ftactic =>
                      apply wp_store64_eq_w
                        (by rw [hHOff, bv64_add_ofNat_xp (hBnd _ _ hpvL hH64)]) ok4
                    fsteps_nogrp; ftactic =>
                      apply wp_store64_eq_w
                        (by rw [hFOff, bv64_add_ofNat_xp (hBnd _ _ hfcL hF64)]) ok5
                    fsteps_nogrp; ftactic =>
                      apply wp_store64_eq_w
                        (by rw [hEOff, bv64_add_ofNat_xp (hBnd _ _ hedL hE64)]) ok6
                    fsteps_nogrp; ftactic => apply wp_store64_xp ok7
                    fsteps_nogrp
                    ftactic => rw [hTakeSnoc, hFe]; rw [hSub] at hNextMem; exact hNextMem
                · ftactic =>
                  have hMirNe0 : mirBv ≠ 0#64 := hc
                  have hFe : fHe (hes[i.toNat]'hiLt) =
                      ⟨(hes[i.toNat]'hiLt).v1 + copyBv.toNat * vs.length,
                       (hes[i.toNat]'hiLt).v0 + copyBv.toNat * vs.length,
                       (hes[i.toNat]'hiLt).twin + copyBv.toNat * hes.length,
                       (hes[i.toNat]'hiLt).prev + copyBv.toNat * hes.length,
                       (hes[i.toNat]'hiLt).next + copyBv.toNat * hes.length,
                       (hes[i.toNat]'hiLt).face + copyBv.toNat * pls.length,
                       (hes[i.toNat]'hiLt).edge + copyBv.toNat * nE, 1⟩ := by
                    simp [fHe, xformEmitHe, mirB, hMirNe0]
                  rw [hFe] at ok1 ok2 ok3 ok4 ok5 ok6 ok7 hNextMem
                  sym =>
                    fsteps_nogrp; ftactic =>
                      apply wp_store64_eq_w
                        (by rw [hVOff, bv64_add_ofNat_xp (hBnd _ _ hv1L hV64)]) ok0
                    fsteps_nogrp; ftactic =>
                      apply wp_store64_eq_w
                        (by rw [hVOff, bv64_add_ofNat_xp (hBnd _ _ hv0L hV64)]) ok1
                    fsteps_nogrp; ftactic =>
                      apply wp_store64_eq_w
                        (by rw [hHOff, bv64_add_ofNat_xp (hBnd _ _ htwL hH64)]) ok2
                    fsteps_nogrp; ftactic =>
                      apply wp_store64_eq_w
                        (by rw [hHOff, bv64_add_ofNat_xp (hBnd _ _ hpvL hH64)]) ok3
                    fsteps_nogrp; ftactic =>
                      apply wp_store64_eq_w
                        (by rw [hHOff, bv64_add_ofNat_xp (hBnd _ _ hnxL hH64)]) ok4
                    fsteps_nogrp; ftactic =>
                      apply wp_store64_eq_w
                        (by rw [hFOff, bv64_add_ofNat_xp (hBnd _ _ hfcL hF64)]) ok5
                    fsteps_nogrp; ftactic =>
                      apply wp_store64_eq_w
                        (by rw [hEOff, bv64_add_ofNat_xp (hBnd _ _ hedL hE64)]) ok6
                    fsteps_nogrp; ftactic => apply wp_store64_xp ok7
                    fsteps_nogrp
                    ftactic => rw [hTakeSnoc, hFe]; rw [hSub] at hNextMem; exact hNextMem
        · ftactic =>
          have hiEq : i.toNat = hes.length := by omega
          rw [hiEq, List.take_length, Nat.sub_self] at hMem
          simp only [XformHeSlots] at hMem
          exact hQ.val ml (sep_eq_mem_weaken hRm (by fperm hMem))

/-! ## 3. `brep_xform_produce_shell_wp` (`9`) -/

public theorem brep_xform_produce_shell_wp (Γ : Env)
    (hDet : Γ.Has "brep_xform_mat_det_sign" brepXformMatDetSignSpec)
    (hWT : Γ.Has "brep_xform_check_shell_watertight" brepXformCheckShellWatertightSpec)
    (hVWf : Γ.Has "brep_xform_check_verts_wf" brepXformCheckVertsWfSpec)
    (hPWf : Γ.Has "brep_xform_check_planes_wf" brepXformCheckPlanesWfSpec)
    (hAppV : Γ.Has "brep_xform_apply_points" brepXformApplyPointsSpec)
    (hAppP : Γ.Has "brep_xform_apply_planes" brepXformApplyPlanesSpec)
    (hEmit : Γ.Has "brep_xform_emit_he_copy" brepXformEmitHeCopySpec) :
    ∀ xs m Q X, brepXformProduceShellSpec xs m Q X →
      Func.wp Γ brep_xform_produce_shell.body xs m Q X := by
  dsimp [brep_xform_produce_shell]
  rintro ⟨srcPtr, matPtr, instBv, outPtr, ⟨⟩⟩ m Q X
    ⟨vs, pls, hes, nE, mat, vOutPtr, pOutPtr, hOutPtr, capV, nV0, capF, nF0, capH, nH0, nE0,
     pad0, ds0, R, hCapVLt, hCapFLt, hCapHLt, hm, hRoR, hQ0⟩
  have hQ : XpHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hmSp : ((XformShellOutAt outPtr vOutPtr pOutPtr hOutPtr capV nV0 capF nF0 capH nH0 nE0 ds0
      pad0 ⋆ XformVertSlots vOutPtr capV ⋆ XformPlaneSlots pOutPtr capF ⋆
      XformHeSlots hOutPtr capH) ⋆ R) m := by fperm hm
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hmSp
  have hmEq : ((XformShellOutAt outPtr vOutPtr pOutPtr hOutPtr capV nV0 capF nF0 capH nH0 nE0 ds0
      pad0 ⋆ XformVertSlots vOutPtr capV ⋆ XformPlaneSlots pOutPtr capF ⋆
      XformHeSlots hOutPtr capH) ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩
  have hEqR0 : (Eq mR ⋆ (XformShellOutAt outPtr vOutPtr pOutPtr hOutPtr capV nV0 capF nF0 capH nH0
      nE0 ds0 pad0 ⋆ XformVertSlots vOutPtr capV ⋆ XformPlaneSlots pOutPtr capF ⋆
      XformHeSlots hOutPtr capH)) m := by fperm hmEq
  have ⟨hSh0, hRoM0⟩ := hRoR mR hRm
  obtain ⟨vInPtr, pInPtr, hInPtr, _, hNE64, _, hLvIn0, hLnV0, hLpIn0, hLnF0, hLhIn0, hLnH0, hLnE0,
    _, hVRo0, hPRo0, hHRo0⟩ := hSh0
  have lvIn := loadVal_frame hEqR0 hLvIn0; have lnV := loadVal_frame hEqR0 hLnV0
  have lpIn := loadVal_frame hEqR0 hLpIn0; have lnF := loadVal_frame hEqR0 hLnF0
  have lhIn := loadVal_frame hEqR0 hLhIn0; have lnH := loadVal_frame hEqR0 hLnH0
  have lnE := loadVal_frame hEqR0 hLnE0
  have hVRo := xformVertRoArrayAt_frame (R := Eq mR) hmEq (fun _ h => h ▸ hVRo0)
  have hPRo := xformPlaneRoArrayAt_frame (R := Eq mR) hmEq (fun _ h => h ▸ hPRo0)
  have hHRo := xformHeRoArrayAt_frame (R := Eq mR) hmEq (fun _ h => h ▸ hHRo0)
  have hRoM := xformMat3RoAt_frame (R := Eq mR) hmEq (fun _ h => h ▸ hRoM0)
  obtain ⟨hCapV64, hCapF64, hCapH64, _, lOutV, lCapV, lOutP, lCapF, lOutH, lCapH⟩ :=
    xformShellOutAt_loads (fperm% hm : (XformShellOutAt outPtr _ _ _ _ _ _ _ _ _ _ _ _ ⋆ _) m)
  have hLenV64 := bv64_ofNat_toNat_xp (n := vs.length) (by have := hVRo.1; omega)
  have hLenF64 := bv64_ofNat_toNat_xp (n := pls.length) (by have := hPRo.1; omega)
  have hLenH64 := bv64_ofNat_toNat_xp (n := hes.length) (by have := hHRo.1; omega)
  have hCapVToN := bv64_ofNat_toNat_xp hCapV64; have hCapFToN := bv64_ofNat_toNat_xp hCapF64
  have hCapHToN := bv64_ofNat_toNat_xp hCapH64; have hNEToN := bv64_ofNat_toNat_xp hNE64
  have h1R : xformInI64Range 1 := by unfold xformInI64Range; omega
  unfold Func.wp brep_xform_produce_shell_body
  apply wp_call_of_spec; apply hDet
  dsimp only [vals, Arg.val, brepXformMatDetSignSpec]
  refine ⟨mat, hRoM, fun kind hK hRig hMir hNot => ?_⟩
  sym =>
    fsteps_nogrp
    · ftactic => exact fail6_sh_post (fun h => hNot.mp hc h.1) hQ
    ftactic =>
    have hKNz : kind ≠ 0#64 := hc
    have hOkM : XformOrthoOk mat := by
      rcases hK with rfl | rfl | rfl
      · exact False.elim (hc rfl)
      · exact Or.inl (hRig.mp rfl)
      · exact Or.inr (hMir.mp rfl)
    sym =>
      fsteps_nogrp; ftactic => apply wp_load64_xp lnV
      fsteps_nogrp; ftactic => apply wp_load64_xp lnF
      fsteps_nogrp; ftactic => apply wp_load64_xp lnH
      fsteps_nogrp; ftactic => apply wp_load64_xp lnE
      fsteps_nogrp; ftactic => apply wp_load64_xp lhIn
      fsteps_nogrp
      ftactic =>
      apply wp_call_of_spec; apply hWT
      dsimp only [vals, Arg.val, brepXformCheckShellWatertightSpec]
      refine ⟨hes, rfl, hHRo, fun rcWT _ hIffWT => ?_⟩
      rw [hLenV64, hLenF64, hNEToN] at hIffWT
      sym =>
        fsteps_nogrp
        · ftactic => exact fail6_sh_post (fun h => hc (hIffWT.mpr h.2.1)) hQ
        ftactic =>
        have hWTok : XformShellWatertight hes vs.length pls.length nE := hIffWT.mp hc
        sym =>
          fsteps_nogrp; ftactic => apply wp_load64_xp lCapV
          fsteps_nogrp
          · ftactic => exact fail5_sh_post (fun h => by have := h.2.2.1; omega) hQ
          ftactic =>
          sym =>
            fsteps_nogrp; ftactic => apply wp_load64_xp lCapF
            fsteps_nogrp
            · ftactic => exact fail5_sh_post (fun h => by have := h.2.2.2.1; omega) hQ
            ftactic =>
            sym =>
              fsteps_nogrp; ftactic => apply wp_load64_xp lCapH
              fsteps_nogrp
              · ftactic => exact fail5_sh_post (fun h => by have := h.2.2.2.2.1; omega) hQ
              ftactic =>
              have hCV : vs.length ≤ capV := by omega
              have hCF : pls.length ≤ capF := by omega
              have hCH : hes.length ≤ capH := by omega
              sym =>
                fsteps_nogrp; ftactic => apply wp_load64_xp lvIn
                fsteps_nogrp
                ftactic =>
                apply wp_call_of_spec; apply hVWf
                dsimp only [vals, Arg.val, brepXformCheckVertsWfSpec]
                refine ⟨vs, rfl, hVRo, fun rcV _ hIffV => ?_⟩
                sym =>
                  fsteps_nogrp
                  · ftactic => exact fail6_sh_post (fun h => hc (hIffV.mpr h.2.2.2.2.2.1)) hQ
                  ftactic =>
                  have hVWfOk : XformVertsWf vs := hIffV.mp hc
                  rcases hRoM with ⟨hInM, _, _, _, _, _, _, _, _, _, ls, _, _, _, _, _, _⟩
                  have hsR := hInM.2.2.2.2.2.2.2.2.2.1
                  apply wp_join_group (ts := [i64])
                    (P := fun (scV, ()) m1 =>
                      m1 = m ∧ decide (scV ≠ 0#64) = decide (mat.s ≠ 1))
                  · rintro _Jsc ⟨scV, ⟨⟩⟩ m1 ⟨rfl, hScEq⟩
                    sym =>
                      fsteps_nogrp; ftactic => apply wp_load64_xp lpIn
                      fsteps_nogrp
                      ftactic =>
                      apply wp_call_of_spec; apply hPWf
                      dsimp only [vals, Arg.val, brepXformCheckPlanesWfSpec]
                      refine ⟨pls, rfl, hPRo, fun rcP _ hIffP => ?_⟩
                      rw [hScEq] at hIffP
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            exact fail6_sh_post (fun h => hc (hIffP.mpr h.2.2.2.2.2.2)) hQ
                        ftactic =>
                        have hPWfOk := hIffP.mp hc
                        sym =>
                          fsteps_nogrp; ftactic => apply wp_load64_xp lvIn
                          fsteps_nogrp; ftactic => apply wp_load64_xp lOutV
                          fsteps_nogrp; ftactic => apply wp_load64_xp lCapV
                          fsteps_nogrp
                          ftactic =>
                          apply wp_call_of_spec; apply hAppV
                          dsimp only [vals, Arg.val, brepXformApplyPointsSpec]
                          refine ⟨mat, vs,
                            ((XformShellOutAt outPtr vOutPtr pOutPtr hOutPtr capV nV0 capF nF0
                              capH nH0 nE0 ds0 pad0 ⋆ XformPlaneSlots pOutPtr capF ⋆
                              XformHeSlots hOutPtr capH) ⋆ Eq mR),
                            rfl, by omega, by rw [hCapVToN]; fperm hmEq,
                            fun _ h =>
                              ⟨xformMat3RoAt_frame h (fun _ h0 => h0 ▸ hRoM0),
                               xformVertRoArrayAt_frame h (fun _ h0 => h0 ▸ hVRo0)⟩,
                            fun rc1 m1 _ hIff1 hOk1 _ => ?_⟩
                          have hRc1 : rc1 = 1#64 := hIff1.mpr ⟨hOkM, hVWfOk, by omega⟩
                          subst hRc1; have hm1 := hOk1 rfl
                          obtain ⟨_, _, _, _, _, _, lOutP1, lCapF1, _, _⟩ :=
                            xformShellOutAt_loads (fperm% hm1 :
                              (XformShellOutAt outPtr _ _ _ _ _ _ _ _ _ _ _ _ ⋆ _) m1)
                          have lpIn1 := loadVal_sep3_eq hm1 hLpIn0
                          sym =>
                            fsteps_nogrp; ftactic => apply wp_load64_xp lpIn1
                            fsteps_nogrp; ftactic => apply wp_load64_xp lOutP1
                            fsteps_nogrp; ftactic => apply wp_load64_xp lCapF1
                            fsteps_nogrp
                            ftactic =>
                            apply wp_call_of_spec; apply hAppP
                            dsimp only [vals, Arg.val, brepXformApplyPlanesSpec]
                            refine ⟨mat, pls,
                              ((XformShellOutAt outPtr vOutPtr pOutPtr hOutPtr capV nV0 capF nF0
                                capH nH0 nE0 ds0 pad0 ⋆
                               XformVertArrayAt vOutPtr (vs.map (xformApplyVert mat)) ⋆
                               XformVertSlots (vOutPtr + BitVec.ofNat 64 (32 * vs.length))
                                 (BitVec.toNat (BitVec.ofNat 64 capV) - vs.length) ⋆
                               XformHeSlots hOutPtr capH) ⋆ Eq mR),
                              rfl, by omega, by rw [hCapFToN]; fperm hm1,
                              fun _ h =>
                                ⟨xformMat3RoAt_frame h (fun _ h0 => h0 ▸ hRoM0),
                                 xformPlaneRoArrayAt_frame h (fun _ h0 => h0 ▸ hPRo0)⟩,
                              fun rc2 m2 _ hIff2 hOk2 _ => ?_⟩
                            have hRc2 : rc2 = 1#64 := hIff2.mpr ⟨hOkM, hPWfOk, by omega⟩
                            subst hRc2
                            obtain ⟨mirN, hMirR, hMirM, hm2⟩ := hOk2 rfl
                            obtain ⟨_, _, _, _, _, _, _, _, lOutH2, _⟩ :=
                              xformShellOutAt_loads (fperm% hm2 :
                                (XformShellOutAt outPtr _ _ _ _ _ _ _ _ _ _ _ _ ⋆ _) m2)
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                              apply wp_join_group (ts := [i64, i64])
                                (P := fun (mirV, dsV, ()) mJ =>
                                  mJ = m2 ∧
                                  (XformOrthoRigid mat →
                                    mirV = 0#64 ∧ dsV = BitVec.ofInt 64 1) ∧
                                  (XformOrthoMirror mat →
                                    mirV = 1#64 ∧ dsV = BitVec.ofInt 64 (-1)))
                              · rintro _Jm ⟨mirV, dsV, ⟨⟩⟩ mJ ⟨rfl, hDR, hDM⟩
                                let mirB : Bool := decide (mirV ≠ 0#64)
                                let dsI : Int := if mirB then -1 else 1
                                have hMEq : mirN = (if mirB then 1 else 0) ∧
                                    dsV = BitVec.ofInt 64 dsI ∧
                                    (XformOrthoRigid mat → mirB = false ∧ dsI = 1) ∧
                                    (XformOrthoMirror mat → mirB = true ∧ dsI = -1) := by
                                  rcases hOkM with hR | hM
                                  · obtain ⟨hmv, hdv⟩ := hDR hR
                                    have hNM := fun h =>
                                      xform_ortho_rigid_mirror_disjoint ⟨hR, h⟩
                                    have hmb : mirB = false := by simp [mirB, hmv]
                                    have hds : dsI = 1 := by simp [dsI, hmb]
                                    exact ⟨by rw [hMirR hR, hmb]; rfl, by rw [hdv, hds],
                                      fun _ => ⟨hmb, hds⟩, fun h => False.elim (hNM h)⟩
                                  · obtain ⟨hmv, hdv⟩ := hDM hM
                                    have hNR := fun h =>
                                      xform_ortho_rigid_mirror_disjoint ⟨h, hM⟩
                                    have hmb : mirB = true := by simp [mirB, hmv]
                                    have hds : dsI = -1 := by simp [dsI, hmb]
                                    exact ⟨by rw [hMirM hM, hmb]; rfl, by rw [hdv, hds],
                                      fun h => False.elim (hNR h), fun _ => ⟨hmb, hds⟩⟩
                                have hSpH : XformHeSlots hOutPtr capH =
                                    (XformHeSlots hOutPtr hes.length ⋆
                                     XformHeSlots (hOutPtr + BitVec.ofNat 64 (64 * hes.length))
                                       (capH - hes.length)) := by
                                  rw [← xformHeSlots_split_add,
                                    show hes.length + (capH - hes.length) = capH by omega]
                                rw [hSpH] at hm2
                                sym =>
                                  fsteps_nogrp; ftactic => apply wp_load64_xp lOutH2
                                  fsteps_nogrp
                                  ftactic =>
                                  apply wp_call_of_spec; apply hEmit
                                  dsimp only [vals, Arg.val, brepXformEmitHeCopySpec]
                                  refine ⟨vs, pls, hes, nE,
                                    ((XformShellOutAt outPtr vOutPtr pOutPtr hOutPtr capV nV0
                                      capF nF0 capH nH0 nE0 ds0 pad0 ⋆
                                     XformVertArrayAt vOutPtr (vs.map (xformApplyVert mat)) ⋆
                                     XformVertSlots (vOutPtr + BitVec.ofNat 64 (32 * vs.length))
                                       (BitVec.toNat (BitVec.ofNat 64 capV) - vs.length) ⋆
                                     XformPlaneArrayAt pOutPtr
                                       (pls.map (xformApplyPlane mat instBv.toNat mirN)) ⋆
                                     XformPlaneSlots (pOutPtr + BitVec.ofNat 64 (64 * pls.length))
                                       (BitVec.toNat (BitVec.ofNat 64 capF) - pls.length) ⋆
                                     XformHeSlots (hOutPtr + BitVec.ofNat 64 (64 * hes.length))
                                       (capH - hes.length)) ⋆ Eq mR),
                                    hWTok,
                                    by have := hVRo.1; simp; omega,
                                    by have := hPRo.1; simp; omega,
                                    by have := hHRo.1; simp; omega, by simp; omega,
                                    by fperm hm2,
                                    fun _ h => xformShellInRoAt_frame h
                                      (fun _ h0 => h0 ▸ (hRoR mR hRm).1),
                                    fun m3 hm3 => ?_⟩
                                  obtain ⟨ok1, ok2, ok3, ok4, ok5, hm4⟩ :=
                                    xformShellOutAt_store_counts vs.length pls.length
                                      hes.length nE dsI (by have := hVRo.1; omega)
                                      (by have := hPRo.1; omega) (by have := hHRo.1; omega)
                                      hNE64
                                      (by dsimp [dsI]; split <;> (unfold xformInI64Range; omega))
                                      (fperm% hm3 :
                                        (XformShellOutAt outPtr _ _ _ _ _ _ _ _ _ _ _ _ ⋆ _) m3)
                                  sym =>
                                    fsteps_nogrp; ftactic => apply wp_store64_xp ok1
                                    fsteps_nogrp; ftactic => apply wp_store64_xp ok2
                                    fsteps_nogrp; ftactic => apply wp_store64_xp ok3
                                    fsteps_nogrp; ftactic => apply wp_store64_xp ok4
                                    fsteps_nogrp; ftactic =>
                                      apply wp_store64_eq_w hMEq.2.1 ok5
                                    fsteps_nogrp
                                    ftactic =>
                                    refine hQ.val 1#64 _ (Or.inl rfl)
                                      ⟨fun _ => ⟨hOkM, hWTok, hCV, hCF, hCH, hVWfOk, hPWfOk⟩,
                                       fun _ => rfl⟩ ?_ (fun h => absurd rfl h)
                                    intro _
                                    refine ⟨mirB, dsI, hMEq.2.2.1, hMEq.2.2.2, ?_⟩
                                    rw [← hMEq.1, hCapVToN, hCapFToN] at *
                                    have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
                                    rw [h0N] at hm4
                                    have hmW := sep_eq_mem_weaken hRm (by fperm hm4)
                                    fperm hmW
                              · intro _Jm _hJm
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hMirM := hMir.mp hc
                                      have hNR := fun h =>
                                        xform_ortho_rigid_mirror_disjoint ⟨h, hMirM⟩
                                      exact ⟨rfl, fun h => False.elim (hNR h),
                                        fun _ => ⟨rfl, by decide⟩⟩
                                  · ftactic =>
                                      have hK1 : kind = 1#64 := by
                                        rcases hK with rfl | rfl | rfl
                                        · exact False.elim (hKNz rfl)
                                        · rfl
                                        · exact False.elim (hc rfl)
                                      have hRigM := hRig.mp hK1
                                      have hNM := fun h =>
                                        xform_ortho_rigid_mirror_disjoint ⟨hRigM, h⟩
                                      exact ⟨rfl, fun _ => ⟨rfl, rfl⟩,
                                        fun h => False.elim (hNM h)⟩
                  · intro _Jsc _hJsc
                    sym =>
                      fsteps_nogrp; ftactic => apply wp_load64_xp ls
                      fsteps_nogrp
                      · ftactic =>
                          have hne : mat.s ≠ 1 := fun h => hc ((bv64_ofInt_eq_iff_xp hsR h1R).mpr h)
                          exact ⟨rfl, by simp [hne]⟩
                      · ftactic =>
                          have heq : mat.s = 1 := (bv64_ofInt_eq_iff_xp hsR h1R).mp hc
                          exact ⟨rfl, by simp [heq]⟩

/-! ## 4. Linear-Array Helpers & `produce_linear_array_wp` (`Helper 5`, `Helper 6`, `10`) -/

public theorem brep_xform_shift_copy_verts_wp (Γ : Env) :
    ∀ xs m Q X, brepXformShiftCopyVertsSpec xs m Q X →
      Func.wp Γ brep_xform_shift_copy_verts.body xs m Q X := by
  dsimp [brep_xform_shift_copy_verts]
  rintro ⟨srcPtr, nVBv, dstPtr, sxBv, syBv, szBv, ⟨⟩⟩ m Q X
    ⟨vs, R, rfl, hVWf, hsx, hsy, hsz, hm, hRoR, hQ0⟩
  have hQ : XpHoldQ _ := ⟨hQ0⟩; clear hQ0
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hmEq : (XformVertSlots dstPtr vs.length ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩
  have hRo0 := hRoR mR hRm
  have hLenLt := hRo0.1
  have hLen64 := bv64_ofNat_toNat_xp (n := vs.length) (by omega)
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  let sx := sxBv.toInt; let sy := syBv.toInt; let sz := szBv.toInt
  have hAdd : ∀ (v : Int) (s : BitVec 64),
      BitVec.ofInt 64 v + s = BitVec.ofInt 64 (v + s.toInt) := fun v s => by
    rw [← bv64_ofInt_add_xp, BitVec.ofInt_toInt]
  unfold Func.wp brep_xform_shift_copy_verts_body
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ vs.length ∧
      (XformVertArrayAt dstPtr ((vs.take i.toNat).map (xformShiftVert sx sy sz)) ⋆
       XformVertSlots (dstPtr + BitVec.ofNat 64 (32 * i.toNat)) (vs.length - i.toNat) ⋆ Eq mR) ml)
    (μ := fun (i, ()) => vs.length - i.toNat)
  · fjump; refine ⟨by omega, ?_⟩
    simp only [h0N, List.take_zero, List.map_nil, XformVertArrayAt, Nat.mul_zero,
      BitVec.add_zero, Nat.sub_zero]; fperm hmEq
  · rename_i ml ih hiLe hMem
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hiLt : i.toNat < vs.length := by omega
        have hi1Nat := bv64_add1_toNat_xp (x := i) (by omega)
        have hRoV' := xformVertRoArrayAt_frame (R := Eq mR)
          (P := XformVertArrayAt dstPtr _ ⋆ XformVertSlots _ _) (by fperm hMem)
          (fun _ h => h ▸ hRo0)
        have hVi := hRoV'.2 i.toNat hiLt
        rw [← bv64_mul32_xp] at hVi
        rcases hVi with ⟨_, _, _, _, lx, _, _, _⟩
        have hWi := hVWf.2 i.toNat hiLt
        have hLenTake : ((vs.take i.toNat).map (xformShiftVert sx sy sz)).length = i.toNat := by
          rw [List.length_map, List.length_take_of_le (by omega)]
        have hMem' : (XformVertArrayAt dstPtr ((vs.take i.toNat).map (xformShiftVert sx sy sz)) ⋆
            XformVertSlots (dstPtr + BitVec.ofNat 64
              (32 * ((vs.take i.toNat).map (xformShiftVert sx sy sz)).length))
              (vs.length - i.toNat) ⋆ Eq mR) ml := by rwa [hLenTake]
        have hBnd : xformInI64Range ((vs[i.toNat]'hiLt).x + sx) ∧
            xformInI64Range ((vs[i.toNat]'hiLt).y + sy) ∧
            xformInI64Range ((vs[i.toNat]'hiLt).z + sz) ∧ xformInI64Range 1 := by
          rcases hWi with ⟨h1, h2, h3, _⟩
          unfold xformInCoordBound xformCoordBound at h1 h2 h3 hsx hsy hsz
          unfold xformInI64Range; exact ⟨by omega, by omega, by omega, by omega⟩
        obtain ⟨ok0, ok1, ok2, ok3, hRo1, hRo2, hNextMem⟩ := xformVertSlots_step_ro (by omega)
          (xformShiftVert sx sy sz (vs[i.toNat]'hiLt)) hBnd.1 hBnd.2.1 hBnd.2.2.1 hBnd.2.2.2
          hRo0 hMem'
        rw [hLenTake] at ok0 ok1 ok2 ok3 hRo1 hRo2 hNextMem
        rw [← bv64_mul32_xp] at ok0 ok1 ok2 ok3 hRo1 hRo2 hNextMem
        have hVi1 := hRo1.2 i.toNat hiLt; rw [← bv64_mul32_xp] at hVi1
        have ly := hVi1.2.2.2.2.2.1
        have hVi2 := hRo2.2 i.toNat hiLt; rw [← bv64_mul32_xp] at hVi2
        have lz := hVi2.2.2.2.2.2.2.1
        have hTakeSnoc : (vs.take (i.toNat + 1)).map (xformShiftVert sx sy sz) =
            (vs.take i.toNat).map (xformShiftVert sx sy sz) ++
              [xformShiftVert sx sy sz (vs[i.toNat]'hiLt)] := by
          rw [List.take_succ_eq_append_getElem hiLt, List.map_append, List.map_singleton]
        have hSub : vs.length - i.toNat - 1 = vs.length - (i.toNat + 1) := by omega
        sym =>
          fsteps_nogrp; ftactic => apply wp_load64_xp lx
          fsteps_nogrp; ftactic => apply wp_store64_eq_w (hAdd _ sxBv) ok0
          fsteps_nogrp; ftactic => apply wp_load64_xp ly
          fsteps_nogrp; ftactic => apply wp_store64_eq_w (hAdd _ syBv) ok1
          fsteps_nogrp; ftactic => apply wp_load64_xp lz
          fsteps_nogrp; ftactic => apply wp_store64_eq_w (hAdd _ szBv) ok2
          fsteps_nogrp; ftactic => apply wp_store64_xp ok3
          fsteps_nogrp
          · ftactic => omega
          · ftactic =>
              refine ⟨by omega, ?_⟩
              rw [hi1Nat, hTakeSnoc]; rw [hSub] at hNextMem; exact hNextMem
      · ftactic =>
        have hiEq : i.toNat = vs.length := by omega
        rw [hiEq, List.take_length, Nat.sub_self] at hMem
        simp only [XformVertSlots] at hMem
        exact hQ.val ml (sep_eq_mem_weaken hRm (by fperm hMem))

public theorem brep_xform_shift_copy_planes_wp (Γ : Env) :
    ∀ xs m Q X, brepXformShiftCopyPlanesSpec xs m Q X →
      Func.wp Γ brep_xform_shift_copy_planes.body xs m Q X := by
  dsimp [brep_xform_shift_copy_planes]
  rintro ⟨srcPtr, dstPtr, copyBv, dxBv, dyBv, dzBv, ⟨⟩⟩ m Q X
    ⟨vs, pls, hes, nE, R, hPWf, hCpLt, hdxB, hdyB, hdzB, hsxB, hsyB, hszB, hm, hRoR, hQ0⟩
  have hQ : XpHoldQ _ := ⟨hQ0⟩; clear hQ0
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hmEq : (XformPlaneSlots dstPtr pls.length ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩
  have hEqR0 : (Eq mR ⋆ XformPlaneSlots dstPtr pls.length) m := by fperm hmEq
  have hSh0 := hRoR mR hRm
  obtain ⟨_, pPtr, _, _, _, _, _, _, hLp0, hLnF0, _, _, _, _, _, hPRo0, _⟩ := hSh0
  have lpPtr := loadVal_frame hEqR0 hLp0; have lnF := loadVal_frame hEqR0 hLnF0
  have hLenLt := hPRo0.1
  have hLen64 := bv64_ofNat_toNat_xp (n := pls.length) (by omega)
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  let dx := dxBv.toInt; let dy := dyBv.toInt; let dz := dzBv.toInt
  let sx : Int := (copyBv.toNat : Int) * dx
  let sy : Int := (copyBv.toNat : Int) * dy
  let sz : Int := (copyBv.toNat : Int) * dz
  have hCpEq : copyBv = BitVec.ofInt 64 (copyBv.toNat : Int) := by
    rw [← bv64_ofNat_eq_ofInt_xp]; exact (bv64_ofNat_toNat_eq_xp copyBv).symm
  have hSxBv : copyBv * dxBv = BitVec.ofInt 64 sx := by
    rw [hCpEq, ← bv64_ofInt_toInt_eq_xp dxBv, bv64_ofInt_mul_xp]
  have hSyBv : copyBv * dyBv = BitVec.ofInt 64 sy := by
    rw [hCpEq, ← bv64_ofInt_toInt_eq_xp dyBv, bv64_ofInt_mul_xp]
  have hSzBv : copyBv * dzBv = BitVec.ofInt 64 sz := by
    rw [hCpEq, ← bv64_ofInt_toInt_eq_xp dzBv, bv64_ofInt_mul_xp]
  let fPl := xformShiftPlane sx sy sz copyBv.toNat
  unfold Func.wp brep_xform_shift_copy_planes_body
  sym =>
    fsteps_nogrp; ftactic => apply wp_load64_xp lpPtr
    fsteps_nogrp; ftactic => apply wp_load64_xp lnF
    fsteps_nogrp
    ftactic =>
    floop_inv
      (inv := fun (i, ()) ml =>
        i.toNat ≤ pls.length ∧
        (XformPlaneArrayAt dstPtr ((pls.take i.toNat).map fPl) ⋆
         XformPlaneSlots (dstPtr + BitVec.ofNat 64 (64 * i.toNat)) (pls.length - i.toNat) ⋆
         Eq mR) ml)
      (μ := fun (i, ()) => pls.length - i.toNat)
    · fjump; refine ⟨by omega, ?_⟩
      simp only [h0N, List.take_zero, List.map_nil, XformPlaneArrayAt, Nat.mul_zero,
        BitVec.add_zero, Nat.sub_zero]; fperm hmEq
    · rename_i ml ih hiLe hMem
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hiLt : i.toNat < pls.length := by omega
          have hi1Nat := bv64_add1_toNat_xp (x := i) (by omega)
          have hPRo' := xformPlaneRoArrayAt_frame (R := Eq mR)
            (P := XformPlaneArrayAt dstPtr _ ⋆ XformPlaneSlots _ _) (by fperm hMem)
            (fun _ h => h ▸ hPRo0)
          have hPi := hPRo'.2 i.toNat hiLt
          rw [← bv64_mul64_xp] at hPi
          rcases hPi with ⟨haR, hbR, hcR, _, _, _, hSfidLt, _, lpa, lpb, lpc, lpd, _, _, lsf, _⟩
          have hPWi := hPWf.2 i.toNat hiLt
          have hDot := xform_dot3_bound hPWi.1 hPWi.2.1 hPWi.2.2.1 hsxB hsyB hszB
          have hdR : xformInI64Range ((pls[i.toNat]'hiLt).d -
              ((pls[i.toNat]'hiLt).a * sx + (pls[i.toNat]'hiLt).b * sy +
               (pls[i.toNat]'hiLt).c * sz)) := by
            have hd := hPWi.2.2.2.2.1; simp only [Bool.false_eq_true, ↓reduceIte] at hd
            unfold xformInPlaneD38Bound xformPlaneD38Bound at hd
            dsimp only [sx, sy, sz, dx, dy, dz]; unfold xformInI64Range; omega
          have hLenTake : ((pls.take i.toNat).map fPl).length = i.toNat := by
            rw [List.length_map, List.length_take_of_le (by omega)]
          have hMem' : (XformPlaneArrayAt dstPtr ((pls.take i.toNat).map fPl) ⋆
              XformPlaneSlots (dstPtr + BitVec.ofNat 64
                (64 * ((pls.take i.toNat).map fPl).length)) (pls.length - i.toNat) ⋆ Eq mR) ml := by
            rwa [hLenTake]
          obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hNextMem⟩ :=
            xformPlaneSlots_append_one (by omega) (fPl (pls[i.toNat]'hiLt))
              haR hbR hcR hdR (by dsimp only [fPl, xformShiftPlane]; unfold xformInI64Range; omega)
              copyBv.isLt hSfidLt (by dsimp only [fPl, xformShiftPlane]; decide) hMem'
          rw [hLenTake] at ok0 ok1 ok2 ok3 ok4 ok5 ok6 ok7 hNextMem
          rw [← bv64_mul64_xp] at ok0 ok1 ok2 ok3 ok4 ok5 ok6 ok7 hNextMem
          have hTakeSnoc : (pls.take (i.toNat + 1)).map fPl =
              (pls.take i.toNat).map fPl ++ [fPl (pls[i.toNat]'hiLt)] := by
            rw [List.take_succ_eq_append_getElem hiLt, List.map_append, List.map_singleton]
          have hSub : pls.length - i.toNat - 1 = pls.length - (i.toNat + 1) := by omega
          sym =>
            fsteps_nogrp; ftactic => apply wp_load64_xp lpa
            fsteps_nogrp; ftactic => apply wp_load64_xp lpb
            fsteps_nogrp; ftactic => apply wp_load64_xp lpc
            fsteps_nogrp; ftactic => apply wp_load64_xp lpd
            fsteps_nogrp; ftactic => apply wp_load64_xp lsf
            fsteps_nogrp; ftactic => apply wp_store64_xp ok0
            fsteps_nogrp; ftactic => apply wp_store64_xp ok1
            fsteps_nogrp; ftactic => apply wp_store64_xp ok2
            fsteps_nogrp; ftactic =>
              apply wp_store64_eq_w
                (v' := BitVec.ofInt 64 (fPl (pls[i.toNat]'hiLt)).d) (by
                  rw [hSxBv, hSyBv, hSzBv]
                  simp only [bv64_ofInt_mul_xp, bv64_ofInt_add_xp, bv64_ofInt_sub_xp]; rfl) ok3
            fsteps_nogrp; ftactic => apply wp_store64_xp ok4
            fsteps_nogrp; ftactic =>
              apply wp_store64_eq_w (bv64_ofNat_toNat_eq_xp copyBv).symm ok5
            fsteps_nogrp; ftactic => apply wp_store64_xp ok6
            fsteps_nogrp; ftactic => apply wp_store64_xp ok7
            fsteps_nogrp
            · ftactic => omega
            · ftactic =>
                refine ⟨by omega, ?_⟩
                rw [hi1Nat, hTakeSnoc]; rw [hSub] at hNextMem; exact hNextMem
        · ftactic =>
          have hiEq : i.toNat = pls.length := by omega
          rw [hiEq, List.take_length, Nat.sub_self] at hMem
          simp only [XformPlaneSlots] at hMem
          exact hQ.val ml (sep_eq_mem_weaken hRm (by fperm hMem))

private theorem linear_step_prod_i64 {nc : Nat} {d : Int}
    (hNc : nc ≤ xformMaxCopies) (hd : xformInCoordBound d) :
    xformInI64Range (((nc - 1 : Nat) : Int) * d) := by
  have h1 : xformInCoordBound ((nc - 1 : Nat) : Int) := by
    unfold xformMaxCopies at hNc; unfold xformInCoordBound xformCoordBound; omega
  have := xform_coord_prod_bound h1 hd; unfold xformInI64Range; omega

private theorem bv64_nc_sub_d_eq {nCpBv dBv : BitVec 64} (hPos : 1 ≤ nCpBv.toNat) :
    nCpBv * dBv - dBv = BitVec.ofInt 64 (((nCpBv.toNat - 1 : Nat) : Int) * dBv.toInt) := by
  have hNc : BitVec.ofInt 64 (nCpBv.toNat : Int) = nCpBv := by
    rw [← bv64_ofNat_eq_ofInt_xp]; exact bv64_ofNat_toNat_eq_xp nCpBv
  have hAlg : ((nCpBv.toNat - 1 : Nat) : Int) * dBv.toInt =
      (nCpBv.toNat : Int) * dBv.toInt - dBv.toInt := by
    have h1 : ((nCpBv.toNat - 1 : Nat) : Int) = (nCpBv.toNat : Int) - 1 := by omega
    rw [h1, Int.sub_mul, Int.one_mul]
  rw [hAlg]
  simp only [← bv64_ofInt_sub_xp, ← bv64_ofInt_mul_xp, hNc, BitVec.ofInt_toInt]

private theorem bv64_nc_sub_d_toNat {nCpBv dBv : BitVec 64} (hPos : 1 ≤ nCpBv.toNat) :
    ((BitVec.ofInt 64 (((nCpBv.toNat - 1 : Nat) : Int) * dBv.toInt)).toNat +
      BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64 =
    (2 ^ 64 - dBv.toNat + nCpBv.toNat * dBv.toNat +
      BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64 := by
  rw [← bv64_nc_sub_d_eq hPos]
  simp only [BitVec.toNat_sub, BitVec.toNat_mul, Nat.mod_add_mod, Nat.add_mod_mod]

public theorem brep_xform_produce_linear_array_wp (Γ : Env)
    (hWT : Γ.Has "brep_xform_check_shell_watertight" brepXformCheckShellWatertightSpec)
    (hVWf : Γ.Has "brep_xform_check_verts_wf" brepXformCheckVertsWfSpec)
    (hPWf : Γ.Has "brep_xform_check_planes_wf" brepXformCheckPlanesWfSpec)
    (hShV : Γ.Has "brep_xform_shift_copy_verts" brepXformShiftCopyVertsSpec)
    (hShP : Γ.Has "brep_xform_shift_copy_planes" brepXformShiftCopyPlanesSpec)
    (hEmit : Γ.Has "brep_xform_emit_he_copy" brepXformEmitHeCopySpec) :
    ∀ xs m Q X, brepXformProduceLinearArraySpec xs m Q X →
      Func.wp Γ brep_xform_produce_linear_array.body xs m Q X := by
  dsimp [brep_xform_produce_linear_array]
  rintro ⟨srcPtr, dxBv, dyBv, dzBv, nCpBv, outPtr, ⟨⟩⟩ m Q X
    ⟨vs, pls, hes, nE, vOutPtr, pOutPtr, hOutPtr, capV, nV0, capF, nF0, capH, nH0, nE0,
     pad0, ds0, R, hCapVLt, hCapFLt, hCapHLt, hm, hRoR, hQ0⟩
  dsimp only at hQ0
  have hQ : XpHoldQ _ := ⟨hQ0⟩; clear hQ0
  let dx := dxBv.toInt; let dy := dyBv.toInt; let dz := dzBv.toInt; let nc := nCpBv.toNat
  have hmSp : ((XformShellOutAt outPtr vOutPtr pOutPtr hOutPtr capV nV0 capF nF0 capH nH0 nE0 ds0
      pad0 ⋆ XformVertSlots vOutPtr capV ⋆ XformPlaneSlots pOutPtr capF ⋆
      XformHeSlots hOutPtr capH) ⋆ R) m := by fperm hm
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hmSp
  have hmEq : ((XformShellOutAt outPtr vOutPtr pOutPtr hOutPtr capV nV0 capF nF0 capH nH0 nE0 ds0
      pad0 ⋆ XformVertSlots vOutPtr capV ⋆ XformPlaneSlots pOutPtr capF ⋆
      XformHeSlots hOutPtr capH) ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩
  have hEqR0 : (Eq mR ⋆ (XformShellOutAt outPtr vOutPtr pOutPtr hOutPtr capV nV0 capF nF0 capH nH0
      nE0 ds0 pad0 ⋆ XformVertSlots vOutPtr capV ⋆ XformPlaneSlots pOutPtr capF ⋆
      XformHeSlots hOutPtr capH)) m := by fperm hmEq
  have hSh0 := hRoR mR hRm
  obtain ⟨vInPtr, pInPtr, hInPtr, _, hNE64, _, hLvIn0, hLnV0, hLpIn0, hLnF0, hLhIn0, hLnH0, hLnE0,
    _, hVRo0, hPRo0, hHRo0⟩ := hSh0
  have lvIn := loadVal_frame hEqR0 hLvIn0; have lnV := loadVal_frame hEqR0 hLnV0
  have lpIn := loadVal_frame hEqR0 hLpIn0; have lnF := loadVal_frame hEqR0 hLnF0
  have lhIn := loadVal_frame hEqR0 hLhIn0; have lnH := loadVal_frame hEqR0 hLnH0
  have lnE := loadVal_frame hEqR0 hLnE0
  have hVRo := xformVertRoArrayAt_frame (R := Eq mR) hmEq (fun _ h => h ▸ hVRo0)
  have hPRo := xformPlaneRoArrayAt_frame (R := Eq mR) hmEq (fun _ h => h ▸ hPRo0)
  have hHRo := xformHeRoArrayAt_frame (R := Eq mR) hmEq (fun _ h => h ▸ hHRo0)
  obtain ⟨hCapV64, hCapF64, hCapH64, _, lOutV, lCapV, lOutP, lCapF, lOutH, lCapH⟩ :=
    xformShellOutAt_loads (fperm% hm : (XformShellOutAt outPtr _ _ _ _ _ _ _ _ _ _ _ _ ⋆ _) m)
  have hMaxN : (0x0FFFFFFF : BitVec 64).toNat = xformMaxCount := rfl
  have hMaxC : (4096 : BitVec 64).toNat = xformMaxCopies := rfl
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h1N : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  have hLenV64 := bv64_ofNat_toNat_xp (n := vs.length) (by have := hVRo.1; omega)
  have hLenF64 := bv64_ofNat_toNat_xp (n := pls.length) (by have := hPRo.1; omega)
  have hLenH64 := bv64_ofNat_toNat_xp (n := hes.length) (by have := hHRo.1; omega)
  have hCapVToN := bv64_ofNat_toNat_xp hCapV64; have hCapFToN := bv64_ofNat_toNat_xp hCapF64
  have hCapHToN := bv64_ofNat_toNat_xp hCapH64; have hNEToN := bv64_ofNat_toNat_xp hNE64
  unfold Func.wp brep_xform_produce_linear_array_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have h0 : nc = 0 := congrArg BitVec.toNat hc
        exact fail6_sh_post (fun h => by have := h.1.1; omega) hQ
    · ftactic => exact fail6_sh_post (fun h => by have := h.1.2.1; omega) hQ
    · ftactic => exact fail6_sh_post (fun h => bv64_bv_coord_fail_xp hc h.1.2.2.1) hQ
    · ftactic => exact fail6_sh_post (fun h => bv64_bv_coord_fail_xp hc h.1.2.2.2.1) hQ
    · ftactic => exact fail6_sh_post (fun h => bv64_bv_coord_fail_xp hc h.1.2.2.2.2.1) hQ
    ftactic =>
    rename_i hNcNz hNcLe hDxOk hDyOk
    have hNcPos : 1 ≤ nc := by
      have h0 : nc ≠ 0 := fun h => hNcNz (BitVec.eq_of_toNat_eq h); omega
    have hNcMax : nc ≤ xformMaxCopies := by omega
    have hdxB := bv64_bv_coord_ok_xp hDxOk; have hdyB := bv64_bv_coord_ok_xp hDyOk
    have hdzB := bv64_bv_coord_ok_xp hc
    have hMaxDxR := linear_step_prod_i64 hNcMax hdxB
    have hMaxDyR := linear_step_prod_i64 hNcMax hdyB
    have hMaxDzR := linear_step_prod_i64 hNcMax hdzB
    apply wp_join_group (ts := [])
      (P := fun () mJ => mJ = m ∧ (1 < nc → dx ≠ 0 ∨ dy ≠ 0 ∨ dz ≠ 0))
    · rintro _Jnz ⟨⟩ mJ ⟨rfl, hStepNz⟩
      sym =>
        fsteps_nogrp
        · ftactic =>
            rw [← bv64_nc_sub_d_toNat hNcPos] at hc
            exact fail6_sh_post (fun h => bv64_coord_fail_xp hMaxDxR hc h.1.2.2.2.2.2.2.1) hQ
        · ftactic =>
            rw [← bv64_nc_sub_d_toNat hNcPos] at hc
            exact fail6_sh_post (fun h => bv64_coord_fail_xp hMaxDyR hc h.1.2.2.2.2.2.2.2.1) hQ
        · ftactic =>
            rw [← bv64_nc_sub_d_toNat hNcPos] at hc
            exact fail6_sh_post (fun h => bv64_coord_fail_xp hMaxDzR hc h.1.2.2.2.2.2.2.2.2) hQ
        ftactic =>
        rename_i hMxOk hMyOk
        rw [← bv64_nc_sub_d_toNat hNcPos] at hMxOk hMyOk hc
        have hMxB := bv64_coord_ok_xp hMaxDxR hMxOk
        have hMyB := bv64_coord_ok_xp hMaxDyR hMyOk
        have hMzB := bv64_coord_ok_xp hMaxDzR hc
        have hStepOk : XformLinearArrayStepValid dx dy dz nc :=
          ⟨hNcPos, hNcMax, hdxB, hdyB, hdzB, hStepNz, hMxB, hMyB, hMzB⟩
        sym =>
          fsteps_nogrp; ftactic => apply wp_load64_xp lnV
          fsteps_nogrp; ftactic => apply wp_load64_xp lnF
          fsteps_nogrp; ftactic => apply wp_load64_xp lnH
          fsteps_nogrp; ftactic => apply wp_load64_xp lnE
          fsteps_nogrp; ftactic => apply wp_load64_xp lhIn
          fsteps_nogrp
          ftactic =>
          apply wp_call_of_spec; apply hWT
          dsimp only [vals, Arg.val, brepXformCheckShellWatertightSpec]
          refine ⟨hes, rfl, hHRo, fun rcWT _ hIffWT => ?_⟩
          rw [hLenV64, hLenF64, hNEToN] at hIffWT
          sym =>
            fsteps_nogrp
            · ftactic => exact fail6_sh_post (fun h => hc (hIffWT.mpr h.2.1)) hQ
            · ftactic =>
                rename_i hRc1; have hWTok := hIffWT.mp hRc1
                have hTotV64 := nat_mul_lt64_of_max hNcMax hWTok.2.2.2.1
                rw [nat_mul_mod_r (by have := hVRo0.1; omega) hTotV64, hMaxN] at hc
                exact fail5_sh_post (fun h => Nat.not_lt_of_ge h.2.2.1 hc) hQ
            · ftactic =>
                rename_i hRc1 _; have hWTok := hIffWT.mp hRc1
                have hTotF64 := nat_mul_lt64_of_max hNcMax hWTok.2.2.2.2.2.1
                rw [nat_mul_mod_r (by have := hPRo0.1; omega) hTotF64, hMaxN] at hc
                exact fail5_sh_post (fun h => Nat.not_lt_of_ge h.2.2.2.1 hc) hQ
            · ftactic =>
                rename_i hRc1 _ _; have hWTok := hIffWT.mp hRc1
                have hTotH64 := nat_mul_lt64_of_max hNcMax hWTok.2.1
                rw [nat_mul_mod_r (by have := hHRo0.1; omega) hTotH64, hMaxN] at hc
                exact fail5_sh_post (fun h => Nat.not_lt_of_ge h.2.2.2.2.1 hc) hQ
            · ftactic =>
                rename_i hRc1 _ _ _; have hWTok := hIffWT.mp hRc1
                have hTotE64 := nat_mul_lt64_of_max hNcMax hWTok.2.2.2.2.2.2.2.1
                rw [nat_mul_mod_r hNE64 hTotE64, hMaxN] at hc
                exact fail5_sh_post (fun h => Nat.not_lt_of_ge h.2.2.2.2.2.1 hc) hQ
            ftactic =>
            rename_i hRc1 hTVh hTFh hTHh
            have hWTok := hIffWT.mp hRc1
            have hNcEq : nCpBv = BitVec.ofNat 64 nc := (bv64_ofNat_toNat_eq_xp nCpBv).symm
            have hTotV64 := nat_mul_lt64_of_max hNcMax hWTok.2.2.2.1
            have hTotF64 := nat_mul_lt64_of_max hNcMax hWTok.2.2.2.2.2.1
            have hTotH64 := nat_mul_lt64_of_max hNcMax hWTok.2.1
            have hTotE64 := nat_mul_lt64_of_max hNcMax hWTok.2.2.2.2.2.2.2.1
            have hMulV : nCpBv * BitVec.ofNat 64 vs.length = BitVec.ofNat 64 (nc * vs.length) := by
              rw [hNcEq, bv64_mul_ofNat_xp nCpBv.isLt (by have := hVRo0.1; omega) hTotV64]
            have hMulF :
                nCpBv * BitVec.ofNat 64 pls.length = BitVec.ofNat 64 (nc * pls.length) := by
              rw [hNcEq, bv64_mul_ofNat_xp nCpBv.isLt (by have := hPRo0.1; omega) hTotF64]
            have hMulH :
                nCpBv * BitVec.ofNat 64 hes.length = BitVec.ofNat 64 (nc * hes.length) := by
              rw [hNcEq, bv64_mul_ofNat_xp nCpBv.isLt (by have := hHRo0.1; omega) hTotH64]
            have hMulE : nCpBv * BitVec.ofNat 64 nE = BitVec.ofNat 64 (nc * nE) := by
              rw [hNcEq, bv64_mul_ofNat_xp nCpBv.isLt hNE64 hTotE64]
            have hTVM : nc * vs.length ≤ xformMaxCount := by
              rw [nat_mul_mod_r (by have := hVRo0.1; omega) hTotV64, hMaxN] at hTVh
              exact Nat.le_of_not_lt hTVh
            have hTFM : nc * pls.length ≤ xformMaxCount := by
              rw [nat_mul_mod_r (by have := hPRo0.1; omega) hTotF64, hMaxN] at hTFh
              exact Nat.le_of_not_lt hTFh
            have hTHM : nc * hes.length ≤ xformMaxCount := by
              rw [nat_mul_mod_r (by have := hHRo0.1; omega) hTotH64, hMaxN] at hTHh
              exact Nat.le_of_not_lt hTHh
            have hTEM : nc * nE ≤ xformMaxCount := by
              rw [nat_mul_mod_r hNE64 hTotE64, hMaxN] at hc; exact Nat.le_of_not_lt hc
            sym =>
              fsteps_nogrp; ftactic => apply wp_load64_xp lCapV
              fsteps_nogrp
              · ftactic =>
                  rw [nat_mul_mod_r (by have := hVRo0.1; omega) hTotV64,
                    Nat.mod_eq_of_lt hCapV64] at hc
                  exact fail5_sh_post (fun h => Nat.not_lt_of_ge h.2.2.2.2.2.2.1 hc) hQ
              ftactic =>
              have hCV : nc * vs.length ≤ capV := by
                rw [nat_mul_mod_r (by have := hVRo0.1; omega) hTotV64,
                  Nat.mod_eq_of_lt hCapV64] at hc; exact Nat.le_of_not_lt hc
              sym =>
                fsteps_nogrp; ftactic => apply wp_load64_xp lCapF
                fsteps_nogrp
                · ftactic =>
                    rw [nat_mul_mod_r (by have := hPRo0.1; omega) hTotF64,
                      Nat.mod_eq_of_lt hCapF64] at hc
                    exact fail5_sh_post (fun h => Nat.not_lt_of_ge h.2.2.2.2.2.2.2.1 hc) hQ
                ftactic =>
                have hCF : nc * pls.length ≤ capF := by
                  rw [nat_mul_mod_r (by have := hPRo0.1; omega) hTotF64,
                    Nat.mod_eq_of_lt hCapF64] at hc; exact Nat.le_of_not_lt hc
                sym =>
                  fsteps_nogrp; ftactic => apply wp_load64_xp lCapH
                  fsteps_nogrp
                  · ftactic =>
                      rw [nat_mul_mod_r (by have := hHRo0.1; omega) hTotH64,
                        Nat.mod_eq_of_lt hCapH64] at hc
                      exact fail5_sh_post (fun h => Nat.not_lt_of_ge h.2.2.2.2.2.2.2.2.1 hc) hQ
                  ftactic =>
                  have hCH : nc * hes.length ≤ capH := by
                    rw [nat_mul_mod_r (by have := hHRo0.1; omega) hTotH64,
                      Nat.mod_eq_of_lt hCapH64] at hc; exact Nat.le_of_not_lt hc
                  sym =>
                    fsteps_nogrp; ftactic => apply wp_load64_xp lvIn
                    fsteps_nogrp
                    ftactic =>
                    apply wp_call_of_spec; apply hVWf
                    dsimp only [vals, Arg.val, brepXformCheckVertsWfSpec]
                    refine ⟨vs, rfl, hVRo, fun rcV _ hIffV => ?_⟩
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact fail6_sh_post (fun h => hc (hIffV.mpr h.2.2.2.2.2.2.2.2.2.1)) hQ
                      ftactic =>
                      have hVWfOk := hIffV.mp hc
                      sym =>
                        fsteps_nogrp; ftactic => apply wp_load64_xp lpIn
                        fsteps_nogrp
                        ftactic =>
                        apply wp_call_of_spec; apply hPWf
                        dsimp only [vals, Arg.val, brepXformCheckPlanesWfSpec]
                        refine ⟨pls, rfl, hPRo, fun rcP _ hIffP => ?_⟩
                        simp only [ne_eq] at hIffP
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              exact fail6_sh_post
                                (fun h => hc (hIffP.mpr h.2.2.2.2.2.2.2.2.2.2)) hQ
                          ftactic =>
                          have hPWfOk := hIffP.mp hc
                          sym =>
                            fsteps_nogrp; ftactic => apply wp_load64_xp lOutV
                            fsteps_nogrp; ftactic => apply wp_load64_xp lOutP
                            fsteps_nogrp; ftactic => apply wp_load64_xp lOutH
                            fsteps_nogrp
                            ftactic =>
                            let hdr := XformShellOutAt outPtr vOutPtr pOutPtr hOutPtr
                              capV nV0 capF nF0 capH nH0 nE0 ds0 pad0
                            let vA (j : Nat) := XformVertArrayAt vOutPtr
                              (xformLinearArrayVerts vs dx dy dz j)
                            let vS (j : Nat) := XformVertSlots
                              (vOutPtr + BitVec.ofNat 64 (32 * (j * vs.length)))
                              (capV - j * vs.length)
                            let pA (j : Nat) := XformPlaneArrayAt pOutPtr
                              (xformLinearArrayPlanes pls dx dy dz j)
                            let pS (j : Nat) := XformPlaneSlots
                              (pOutPtr + BitVec.ofNat 64 (64 * (j * pls.length)))
                              (capF - j * pls.length)
                            let hA (j : Nat) := XformHeArrayAt hOutPtr
                              (xformArrayHes hes vs.length pls.length nE j)
                            let hS (j : Nat) := XformHeSlots
                              (hOutPtr + BitVec.ofNat 64 (64 * (j * hes.length)))
                              (capH - j * hes.length)
                            floop_inv
                              (inv := fun (k, ()) ml =>
                                k.toNat ≤ nc ∧
                                (hdr ⋆ vA k.toNat ⋆ vS k.toNat ⋆ pA k.toNat ⋆ pS k.toNat ⋆
                                 hA k.toNat ⋆ hS k.toNat ⋆ Eq mR) ml)
                              (μ := fun (k, ()) => nc - k.toNat)
                            · fjump; refine ⟨by omega, ?_⟩
                              dsimp only [hdr, vA, vS, pA, pS, hA, hS]
                              simp only [h0N, xformLinearArrayVerts, xformLinearArrayPlanes,
                                xformArrayHes, XformVertArrayAt, XformPlaneArrayAt,
                                XformHeArrayAt, Nat.zero_mul, Nat.mul_zero, BitVec.add_zero,
                                Nat.sub_zero]; fperm hmEq
                            · rename_i ml ih hkLe hMem
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                  have hkLt : k.toNat < nc := by omega
                                  have hk1Nat := bv64_add1_toNat_xp (x := k)
                                    (by unfold xformMaxCopies at hNcMax; omega)
                                  have hk1V := Nat.le_trans
                                    (Nat.mul_le_mul_right _ (show k.toNat + 1 ≤ nc by omega)) hCV
                                  have hk1F := Nat.le_trans
                                    (Nat.mul_le_mul_right _ (show k.toNat + 1 ≤ nc by omega)) hCF
                                  have hk1H := Nat.le_trans
                                    (Nat.mul_le_mul_right _ (show k.toNat + 1 ≤ nc by omega)) hCH
                                  have lvInK := loadVal_sep7_eq hMem hLvIn0
                                  have hSpV : vS k.toNat =
                                      (XformVertSlots (vOutPtr +
                                         BitVec.ofNat 64 (32 * (k.toNat * vs.length))) vs.length ⋆
                                       vS (k.toNat + 1)) := xformVertSlots_split_k hk1V
                                  rw [hSpV] at hMem
                                  have hSxK := xform_linear_step_k_bound hkLt hMxB
                                  have hSyK := xform_linear_step_k_bound hkLt hMyB
                                  have hSzK := xform_linear_step_k_bound hkLt hMzB
                                  have hKm : ∀ (d : BitVec 64),
                                      xformInCoordBound ((k.toNat : Int) * d.toInt) →
                                      (k * d).toInt = (k.toNat : Int) * d.toInt := fun d hB => by
                                    rw [← bv64_ofInt_toInt_xp (v := (k.toNat : Int) * d.toInt) (by
                                      unfold xformInCoordBound xformCoordBound at hB
                                      unfold xformInI64Range; omega)]
                                    congr 1
                                    simp only [← bv64_ofInt_mul_xp, BitVec.ofInt_toInt,
                                      ← bv64_ofNat_eq_ofInt_xp, bv64_ofNat_toNat_eq_xp]
                                  have hkDx := hKm dxBv hSxK
                                  have hkDy := hKm dyBv hSyK
                                  have hkDz := hKm dzBv hSzK
                                  sym =>
                                    fsteps_nogrp; ftactic => apply wp_load64_xp lvInK
                                    fsteps_nogrp
                                    ftactic =>
                                    rw [bv64_ptr_kn32 (by have := hVRo0.1; omega)
                                      (Nat.lt_of_le_of_lt
                                        (Nat.mul_le_mul_right _ (Nat.le_of_lt hkLt)) hTotV64)]
                                    apply wp_call_of_spec; apply hShV
                                    dsimp only [vals, Arg.val, brepXformShiftCopyVertsSpec]
                                    refine ⟨vs,
                                      ((hdr ⋆ vA k.toNat ⋆ vS (k.toNat + 1) ⋆ pA k.toNat ⋆
                                        pS k.toNat ⋆ hA k.toNat ⋆ hS k.toNat) ⋆ Eq mR),
                                      rfl, hVWfOk,
                                      by rwa [hkDx], by rwa [hkDy], by rwa [hkDz], by fperm hMem,
                                      fun _ h => xformVertRoArrayAt_frame h
                                        (fun _ h0 => h0 ▸ hVRo0),
                                      fun m1 hm1 => ?_⟩
                                    rw [hkDx, hkDy, hkDz] at hm1
                                    have hJV : (vA k.toNat ⋆ XformVertArrayAt
                                          (vOutPtr + BitVec.ofNat 64 (32 * (k.toNat * vs.length)))
                                          (vs.map (xformShiftVert ((k.toNat : Int) * dx)
                                            ((k.toNat : Int) * dy) ((k.toNat : Int) * dz)))) =
                                        vA (k.toNat + 1) := by
                                      dsimp only [vA]; simp only [xformLinearArrayVerts]
                                      rw [xformVertArrayAt_append, xformLinearArrayVerts_len]
                                    have hm1' : (hdr ⋆ vA (k.toNat + 1) ⋆ vS (k.toNat + 1) ⋆
                                        pA k.toNat ⋆ pS k.toNat ⋆ hA k.toNat ⋆ hS k.toNat ⋆
                                        Eq mR) m1 := by rw [← hJV]; fperm hm1
                                    have hSpP : pS k.toNat =
                                        (XformPlaneSlots (pOutPtr +
                                           BitVec.ofNat 64 (64 * (k.toNat * pls.length)))
                                           pls.length ⋆
                                         pS (k.toNat + 1)) := xformPlaneSlots_split_k hk1F
                                    rw [hSpP] at hm1'
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                      rw [bv64_ptr_kn64 (by have := hPRo0.1; omega)
                                        (Nat.lt_of_le_of_lt
                                          (Nat.mul_le_mul_right _ (Nat.le_of_lt hkLt)) hTotF64)]
                                      apply wp_call_of_spec; apply hShP
                                      dsimp only [vals, Arg.val, brepXformShiftCopyPlanesSpec]
                                      refine ⟨vs, pls, hes, nE,
                                        ((hdr ⋆ vA (k.toNat + 1) ⋆ vS (k.toNat + 1) ⋆ pA k.toNat ⋆
                                          pS (k.toNat + 1) ⋆ hA k.toNat ⋆ hS k.toNat) ⋆ Eq mR),
                                        hPWfOk, by omega, hdxB, hdyB,
                                        hdzB, hSxK, hSyK, hSzK, by fperm hm1',
                                        fun _ h => xformShellInRoAt_frame h
                                          (fun _ h0 => h0 ▸ hRoR mR hRm),
                                        fun m2 hm2 => ?_⟩
                                      have hJP : (pA k.toNat ⋆ XformPlaneArrayAt
                                            (pOutPtr +
                                              BitVec.ofNat 64 (64 * (k.toNat * pls.length)))
                                            (pls.map (xformShiftPlane ((k.toNat : Int) * dx)
                                              ((k.toNat : Int) * dy) ((k.toNat : Int) * dz)
                                              k.toNat))) = pA (k.toNat + 1) := by
                                        dsimp only [pA]; simp only [xformLinearArrayPlanes]
                                        rw [xformPlaneArrayAt_append, xformLinearArrayPlanes_len]
                                      have hm2' : (hdr ⋆ vA (k.toNat + 1) ⋆ vS (k.toNat + 1) ⋆
                                          pA (k.toNat + 1) ⋆ pS (k.toNat + 1) ⋆ hA k.toNat ⋆
                                          hS k.toNat ⋆ Eq mR) m2 := by rw [← hJP]; fperm hm2
                                      have hSpH : hS k.toNat =
                                          (XformHeSlots (hOutPtr +
                                             BitVec.ofNat 64 (64 * (k.toNat * hes.length)))
                                             hes.length ⋆
                                           hS (k.toNat + 1)) := xformHeSlots_split_k hk1H
                                      rw [hSpH] at hm2'
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                        rw [bv64_ptr_kn64 (by have := hHRo0.1; omega)
                                          (Nat.lt_of_le_of_lt
                                            (Nat.mul_le_mul_right _ (Nat.le_of_lt hkLt)) hTotH64)]
                                        apply wp_call_of_spec; apply hEmit
                                        dsimp only [vals, Arg.val, brepXformEmitHeCopySpec]
                                        refine ⟨vs, pls, hes, nE,
                                          ((hdr ⋆ vA (k.toNat + 1) ⋆ vS (k.toNat + 1) ⋆
                                            pA (k.toNat + 1) ⋆ pS (k.toNat + 1) ⋆ hA k.toNat ⋆
                                            hS (k.toNat + 1)) ⋆ Eq mR),
                                          hWTok,
                                          nat_mul_succ_lt64 hkLt hTotV64,
                                          nat_mul_succ_lt64 hkLt hTotF64,
                                          nat_mul_succ_lt64 hkLt hTotH64,
                                          nat_mul_succ_lt64 hkLt hTotE64,
                                          by fperm hm2',
                                          fun _ h => xformShellInRoAt_frame h
                                            (fun _ h0 => h0 ▸ hRoR mR hRm),
                                          fun m3 hm3 => ?_⟩
                                        simp only [ne_eq] at hm3
                                        have hJH : (hA k.toNat ⋆ XformHeArrayAt
                                              (hOutPtr +
                                                BitVec.ofNat 64 (64 * (k.toNat * hes.length)))
                                              (xformEmitHeCopy hes vs.length pls.length nE
                                                k.toNat false)) = hA (k.toNat + 1) := by
                                          dsimp only [hA]; simp only [xformArrayHes]
                                          rw [xformHeArrayAt_append, xformArrayHes_length]
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic => omega
                                          · ftactic =>
                                              refine ⟨by omega, ?_⟩
                                              rw [hk1Nat, ← hJH]; fperm hm3
                                · ftactic =>
                                  have hkEq : k.toNat = nc := by omega
                                  rw [hkEq] at hMem
                                  dsimp only [hdr, vA, vS, pA, pS, hA, hS] at hMem
                                  obtain ⟨ok1, ok2, ok3, ok4, ok5, hmF⟩ :=
                                    xformShellOutAt_store_counts (nc * vs.length)
                                      (nc * pls.length) (nc * hes.length) (nc * nE) 1
                                      hTotV64 hTotF64 hTotH64 hTotE64
                                      (by unfold xformInI64Range; omega)
                                      (fperm% hMem :
                                        (XformShellOutAt outPtr _ _ _ _ _ _ _ _ _ _ _ _ ⋆ _) ml)
                                  sym =>
                                    fsteps_nogrp; ftactic => apply wp_store64_eq_w hMulV ok1
                                    fsteps_nogrp; ftactic => apply wp_store64_eq_w hMulF ok2
                                    fsteps_nogrp; ftactic => apply wp_store64_eq_w hMulH ok3
                                    fsteps_nogrp; ftactic => apply wp_store64_eq_w hMulE ok4
                                    fsteps_nogrp; ftactic =>
                                      apply wp_store64_eq_w
                                        (show (1 : BitVec 64) = BitVec.ofInt 64 1 from rfl) ok5
                                    fsteps_nogrp
                                    ftactic =>
                                    exact hQ.val 1#64 _ (Or.inl rfl)
                                      ⟨fun _ => ⟨hStepOk, hWTok, hTVM, hTFM, hTHM, hTEM,
                                        hCV, hCF, hCH, hVWfOk, hPWfOk⟩, fun _ => rfl⟩
                                      (fun _ => by
                                        have hmW := sep_eq_mem_weaken hRm (by fperm hmF)
                                        fperm hmW)
                                      (fun h => absurd rfl h)
    · intro _Jnz _hJnz
      sym =>
        fsteps_nogrp
        · ftactic =>
            rename_i hGt1
            have ⟨h0x, h0y, h0z⟩ := (bv64_or3_eq_zero_iff_xp dxBv dyBv dzBv).mp hc
            have hdx0 : dx = 0 := by rw [← BitVec.toInt_zero]; exact congrArg BitVec.toInt h0x
            have hdy0 : dy = 0 := by rw [← BitVec.toInt_zero]; exact congrArg BitVec.toInt h0y
            have hdz0 : dz = 0 := by rw [← BitVec.toInt_zero]; exact congrArg BitVec.toInt h0z
            exact fail6_sh_post (fun h => by
              rcases h.1.2.2.2.2.2.1 (by omega) with hx | hy | hz
              · exact hx hdx0
              · exact hy hdy0
              · exact hz hdz0) hQ
        · ftactic =>
            refine ⟨rfl, fun _ => ?_⟩
            apply Classical.byContradiction; intro hAll
            exact hc ((bv64_or3_eq_zero_iff_xp dxBv dyBv dzBv).mpr
              ⟨BitVec.eq_of_toInt_eq (by
                 rw [BitVec.toInt_zero]; exact Classical.byContradiction fun h => hAll (Or.inl h)),
               BitVec.eq_of_toInt_eq (by
                 rw [BitVec.toInt_zero]
                 exact Classical.byContradiction fun h => hAll (Or.inr (Or.inl h))),
               BitVec.eq_of_toInt_eq (by
                 rw [BitVec.toInt_zero]
                 exact Classical.byContradiction fun h => hAll (Or.inr (Or.inr h)))⟩)
        · ftactic => exact ⟨rfl, fun h => by omega⟩

/-! ## 5. `brep_xform_produce_polar_array_wp` (`11`) -/

private theorem planesWf_of_anyScaled {mats : List XformMat3Model} {pls : List XformPlaneModel}
    (hW : XformPlanesWf (xformAnyScaled mats) pls) {k : Nat} (hk : k < mats.length) :
    XformPlanesWf (decide ((mats[k]'hk).s ≠ 1)) pls := by
  refine ⟨hW.1, fun i hi => ?_⟩
  have hiW := hW.2 i hi
  refine ⟨hiW.1, hiW.2.1, hiW.2.2.1, hiW.2.2.2.1, ?_, hiW.2.2.2.2.2⟩
  have hd := hiW.2.2.2.2.1
  by_cases hs : (mats[k]'hk).s = 1
  · simp only [hs, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    cases hAny : xformAnyScaled mats
    · rw [hAny] at hd; exact hd
    · rw [hAny] at hd; simp only [↓reduceIte] at hd
      unfold xformInPlaneD26Bound xformPlaneD26Bound at hd
      unfold xformInPlaneD38Bound xformPlaneD38Bound; omega
  · have hAnyT : xformAnyScaled mats = true := by
      unfold xformAnyScaled; rw [List.any_eq_true]
      exact ⟨mats[k]'hk, List.getElem_mem hk, by simp [hs]⟩
    rw [hAnyT] at hd; simpa [hs] using hd

private theorem xformAnyScaled_take_succ (mats : List XformMat3Model) {k : Nat}
    (hk : k < mats.length) :
    xformAnyScaled (mats.take (k + 1)) =
      (xformAnyScaled (mats.take k) || decide ((mats[k]'hk).s ≠ 1)) := by
  unfold xformAnyScaled
  rw [List.take_succ_eq_append_getElem hk, List.any_append, List.any_cons, List.any_nil,
    Bool.or_false]

public theorem brep_xform_produce_polar_array_wp (Γ : Env)
    (hDet : Γ.Has "brep_xform_mat_det_sign" brepXformMatDetSignSpec)
    (hWT : Γ.Has "brep_xform_check_shell_watertight" brepXformCheckShellWatertightSpec)
    (hVWf : Γ.Has "brep_xform_check_verts_wf" brepXformCheckVertsWfSpec)
    (hPWf : Γ.Has "brep_xform_check_planes_wf" brepXformCheckPlanesWfSpec)
    (hAppV : Γ.Has "brep_xform_apply_points" brepXformApplyPointsSpec)
    (hAppP : Γ.Has "brep_xform_apply_planes" brepXformApplyPlanesSpec)
    (hEmit : Γ.Has "brep_xform_emit_he_copy" brepXformEmitHeCopySpec) :
    ∀ xs m Q X, brepXformProducePolarArraySpec xs m Q X →
      Func.wp Γ brep_xform_produce_polar_array.body xs m Q X := by
  dsimp [brep_xform_produce_polar_array]
  rintro ⟨srcPtr, matsPtr, nCpBv, outPtr, ⟨⟩⟩ m Q X
    ⟨vs, pls, hes, nE, mats, vOutPtr, pOutPtr, hOutPtr, capV, nV0, capF, nF0, capH, nH0, nE0,
     pad0, ds0, R, rfl, hCapVLt, hCapFLt, hCapHLt, hm, hRoR, hQ0⟩
  dsimp only at hQ0
  have hQ : XpHoldQ _ := ⟨hQ0⟩; clear hQ0
  let nc := mats.length
  let hdr := XformShellOutAt outPtr vOutPtr pOutPtr hOutPtr
    capV nV0 capF nF0 capH nH0 nE0 ds0 pad0
  let sSlots := XformVertSlots vOutPtr capV ⋆ XformPlaneSlots pOutPtr capF ⋆
    XformHeSlots hOutPtr capH
  have hmSp : ((hdr ⋆ sSlots) ⋆ R) m := by fperm hm
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hmSp
  have hmEq : ((hdr ⋆ sSlots) ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩
  have hEqR0 : (Eq mR ⋆ (hdr ⋆ sSlots)) m := by fperm hmEq
  have ⟨hSh0, hRoMats0⟩ := hRoR mR hRm
  obtain ⟨vInPtr, pInPtr, hInPtr, _, hNE64, _, hLvIn0, hLnV0, hLpIn0, hLnF0, hLhIn0, hLnH0, hLnE0,
    _, hVRo0, hPRo0, hHRo0⟩ := hSh0
  have lvIn := loadVal_frame hEqR0 hLvIn0; have lnV := loadVal_frame hEqR0 hLnV0
  have lpIn := loadVal_frame hEqR0 hLpIn0; have lnF := loadVal_frame hEqR0 hLnF0
  have lhIn := loadVal_frame hEqR0 hLhIn0; have lnH := loadVal_frame hEqR0 hLnH0
  have lnE := loadVal_frame hEqR0 hLnE0
  have hVRo := xformVertRoArrayAt_frame (R := Eq mR) hmEq (fun _ h => h ▸ hVRo0)
  have hPRo := xformPlaneRoArrayAt_frame (R := Eq mR) hmEq (fun _ h => h ▸ hPRo0)
  have hHRo := xformHeRoArrayAt_frame (R := Eq mR) hmEq (fun _ h => h ▸ hHRo0)
  have hRoMats := xformMat3RoArrayAt_frame (R := Eq mR) hmEq (fun _ h => h ▸ hRoMats0)
  obtain ⟨hCapV64, hCapF64, hCapH64, _, lOutV, lCapV, lOutP, lCapF, lOutH, lCapH⟩ :=
    xformShellOutAt_loads (fperm% hm : (XformShellOutAt outPtr _ _ _ _ _ _ _ _ _ _ _ _ ⋆ _) m)
  have hNcLt : nc < 2 ^ 64 := by have := hRoMats0.1; omega
  have hVLt : vs.length < 2 ^ 64 := by have := hVRo0.1; omega
  have hPLt : pls.length < 2 ^ 64 := by have := hPRo0.1; omega
  have hHLt : hes.length < 2 ^ 64 := by have := hHRo0.1; omega
  have hMaxN : (0x0FFFFFFF : BitVec 64).toNat = xformMaxCount := rfl
  have hMaxC : (4096 : BitVec 64).toNat = xformMaxCopies := rfl
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have hNc64 := bv64_ofNat_toNat_xp hNcLt; have hLenV64 := bv64_ofNat_toNat_xp hVLt
  have hLenF64 := bv64_ofNat_toNat_xp hPLt; have hLenH64 := bv64_ofNat_toNat_xp hHLt
  have hNEToN := bv64_ofNat_toNat_xp hNE64
  have h1R : xformInI64Range 1 := by unfold xformInI64Range; omega
  unfold Func.wp brep_xform_produce_polar_array_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have h0 : nc = 0 := by have := congrArg BitVec.toNat hc; rwa [hNc64] at this
        exact fail6_sh_post (fun h => by have := h.1.1; omega) hQ
    · ftactic => exact fail6_sh_post (fun h => by have := h.1.2.1; omega) hQ
    ftactic =>
    rename_i hNcNz
    have hNcPos : 1 ≤ nc := Classical.byContradiction fun h0 =>
      hNcNz (by rw [show mats.length = 0 by omega]; rfl)
    have hNcMax : nc ≤ xformMaxCopies := by omega
    sym =>
      fsteps_nogrp; ftactic => apply wp_load64_xp lnV
      fsteps_nogrp; ftactic => apply wp_load64_xp lnF
      fsteps_nogrp; ftactic => apply wp_load64_xp lnH
      fsteps_nogrp; ftactic => apply wp_load64_xp lnE
      fsteps_nogrp; ftactic => apply wp_load64_xp lhIn
      fsteps_nogrp
      ftactic =>
      apply wp_call_of_spec; apply hWT
      dsimp only [vals, Arg.val, brepXformCheckShellWatertightSpec]
      refine ⟨hes, rfl, hHRo, fun rcWT _ hIffWT => ?_⟩
      rw [hLenV64, hLenF64, hNEToN] at hIffWT
      sym =>
        fsteps_nogrp
        · ftactic => exact fail6_sh_post (fun h => hc (hIffWT.mpr h.2.1)) hQ
        · ftactic =>
            rename_i hRc1; have hWTok := hIffWT.mp hRc1
            rw [nat_mod_mul_mod hNcLt hVLt (nat_mul_lt64_of_max hNcMax hWTok.2.2.2.1), hMaxN] at hc
            exact fail5_sh_post (fun h => Nat.not_lt_of_ge h.2.2.1 hc) hQ
        · ftactic =>
            rename_i hRc1 _; have hWTok := hIffWT.mp hRc1
            rw [nat_mod_mul_mod hNcLt hPLt
              (nat_mul_lt64_of_max hNcMax hWTok.2.2.2.2.2.1), hMaxN] at hc
            exact fail5_sh_post (fun h => Nat.not_lt_of_ge h.2.2.2.1 hc) hQ
        · ftactic =>
            rename_i hRc1 _ _; have hWTok := hIffWT.mp hRc1
            rw [nat_mod_mul_mod hNcLt hHLt (nat_mul_lt64_of_max hNcMax hWTok.2.1), hMaxN] at hc
            exact fail5_sh_post (fun h => Nat.not_lt_of_ge h.2.2.2.2.1 hc) hQ
        · ftactic =>
            rename_i hRc1 _ _ _; have hWTok := hIffWT.mp hRc1
            rw [nat_mod_mul_mod hNcLt hNE64
              (nat_mul_lt64_of_max hNcMax hWTok.2.2.2.2.2.2.2.1), hMaxN] at hc
            exact fail5_sh_post (fun h => Nat.not_lt_of_ge h.2.2.2.2.2.1 hc) hQ
        ftactic =>
        rename_i hRc1 hTVh hTFh hTHh
        have hWTok := hIffWT.mp hRc1
        have hTotV64 := nat_mul_lt64_of_max hNcMax hWTok.2.2.2.1
        have hTotF64 := nat_mul_lt64_of_max hNcMax hWTok.2.2.2.2.2.1
        have hTotH64 := nat_mul_lt64_of_max hNcMax hWTok.2.1
        have hTotE64 := nat_mul_lt64_of_max hNcMax hWTok.2.2.2.2.2.2.2.1
        have hMulV := bv64_mul_ofNat_xp hNcLt hVLt hTotV64
        have hMulF := bv64_mul_ofNat_xp hNcLt hPLt hTotF64
        have hMulH := bv64_mul_ofNat_xp hNcLt hHLt hTotH64
        have hMulE := bv64_mul_ofNat_xp hNcLt hNE64 hTotE64
        have hTVM : nc * vs.length ≤ xformMaxCount := by
          rw [nat_mod_mul_mod hNcLt hVLt hTotV64, hMaxN] at hTVh; exact Nat.le_of_not_lt hTVh
        have hTFM : nc * pls.length ≤ xformMaxCount := by
          rw [nat_mod_mul_mod hNcLt hPLt hTotF64, hMaxN] at hTFh; exact Nat.le_of_not_lt hTFh
        have hTHM : nc * hes.length ≤ xformMaxCount := by
          rw [nat_mod_mul_mod hNcLt hHLt hTotH64, hMaxN] at hTHh; exact Nat.le_of_not_lt hTHh
        have hTEM : nc * nE ≤ xformMaxCount := by
          rw [nat_mod_mul_mod hNcLt hNE64 hTotE64, hMaxN] at hc; exact Nat.le_of_not_lt hc
        sym =>
          fsteps_nogrp; ftactic => apply wp_load64_xp lCapV
          fsteps_nogrp
          · ftactic =>
              rw [nat_mod_mul_mod hNcLt hVLt hTotV64, Nat.mod_eq_of_lt hCapV64] at hc
              exact fail5_sh_post (fun h => Nat.not_lt_of_ge h.2.2.2.2.2.2.1 hc) hQ
          ftactic =>
          have hCV : nc * vs.length ≤ capV := by
            rw [nat_mod_mul_mod hNcLt hVLt hTotV64, Nat.mod_eq_of_lt hCapV64] at hc
            exact Nat.le_of_not_lt hc
          sym =>
            fsteps_nogrp; ftactic => apply wp_load64_xp lCapF
            fsteps_nogrp
            · ftactic =>
                rw [nat_mod_mul_mod hNcLt hPLt hTotF64, Nat.mod_eq_of_lt hCapF64] at hc
                exact fail5_sh_post (fun h => Nat.not_lt_of_ge h.2.2.2.2.2.2.2.1 hc) hQ
            ftactic =>
            have hCF : nc * pls.length ≤ capF := by
              rw [nat_mod_mul_mod hNcLt hPLt hTotF64, Nat.mod_eq_of_lt hCapF64] at hc
              exact Nat.le_of_not_lt hc
            sym =>
              fsteps_nogrp; ftactic => apply wp_load64_xp lCapH
              fsteps_nogrp
              · ftactic =>
                  rw [nat_mod_mul_mod hNcLt hHLt hTotH64, Nat.mod_eq_of_lt hCapH64] at hc
                  exact fail5_sh_post (fun h => Nat.not_lt_of_ge h.2.2.2.2.2.2.2.2.1 hc) hQ
              ftactic =>
              have hCH : nc * hes.length ≤ capH := by
                rw [nat_mod_mul_mod hNcLt hHLt hTotH64, Nat.mod_eq_of_lt hCapH64] at hc
                exact Nat.le_of_not_lt hc
              floop_inv
                  (inv := fun (anySc, k, ()) ml =>
                    ml = m ∧ k.toNat ≤ nc ∧
                    decide (anySc ≠ 0#64) = xformAnyScaled (mats.take k.toNat) ∧
                    ∀ (j : Nat) (hj : j < nc), j < k.toNat → XformOrthoRigid (mats[j]'hj))
                  (μ := fun (_, k, _) => nc - k.toNat)
              · fjump; refine ⟨rfl, by omega, by simp [xformAnyScaled],
                  fun _ _ hj => by omega⟩
              · rename_i ih hkLe hAnySc hPrevM
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have hkLt : k.toNat < nc := by omega
                    have hk1Nat := bv64_add1_toNat_xp (x := k)
                      (by unfold xformMaxCopies at hNcMax; omega)
                    have hMk := hRoMats.2 k.toNat hkLt
                    rw [← bv64_mul128_xp] at hMk
                    apply wp_call_of_spec; apply hDet
                    dsimp only [vals, Arg.val, brepXformMatDetSignSpec]
                    refine ⟨mats[k.toNat]'hkLt, hMk, fun kind _ hRig _ _ => ?_⟩
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact fail6_sh_post (fun h => hc (hRig.mpr (h.1.2.2 k.toNat hkLt))) hQ
                      ftactic =>
                      have hRigK := hRig.mp hc
                      rcases hMk with ⟨hInK, _, _, _, _, _, _, _, _, _, lsK, _, _, _, _, _, _⟩
                      have hsRK := hInK.2.2.2.2.2.2.2.2.2.1
                      apply wp_join_group (ts := [i64])
                        (P := fun (anySc', ()) m1 =>
                          m1 = m ∧
                          decide (anySc' ≠ 0#64) = xformAnyScaled (mats.take (k.toNat + 1)))
                      · rintro _Ja ⟨anySc', ⟨⟩⟩ m1 ⟨rfl, hAny'⟩
                        sym =>
                          fsteps_nogrp
                          · ftactic => omega
                          · ftactic =>
                              refine ⟨rfl, by omega, by rwa [hk1Nat], fun j hj hjl => ?_⟩
                              by_cases hje : j = k.toNat
                              · subst hje; exact hRigK
                              · exact hPrevM j hj (by omega)
                      · intro _Ja _hJa
                        sym =>
                          fsteps_nogrp; ftactic => apply wp_load64_xp lsK
                          fsteps_nogrp
                          · ftactic =>
                              have hne : (mats[k.toNat]'hkLt).s ≠ 1 :=
                                fun h => hc ((bv64_ofInt_eq_iff_xp hsRK h1R).mpr h)
                              refine ⟨rfl, ?_⟩
                              rw [xformAnyScaled_take_succ mats hkLt]; simp [hne]
                          · ftactic =>
                              have heq : (mats[k.toNat]'hkLt).s = 1 :=
                                (bv64_ofInt_eq_iff_xp hsRK h1R).mp hc
                              refine ⟨rfl, ?_⟩
                              rw [xformAnyScaled_take_succ mats hkLt]; simp [heq, hAnySc]
                  · ftactic =>
                    have hkEq : k.toNat = nc := by omega
                    rw [hkEq, List.take_length] at hAnySc
                    have hMatsOk : XformPolarMatsValid mats :=
                      ⟨hNcPos, hNcMax, fun j hj => hPrevM j hj (by omega)⟩
                    sym =>
                      fsteps_nogrp; ftactic => apply wp_load64_xp lvIn
                      fsteps_nogrp
                      ftactic =>
                      apply wp_call_of_spec; apply hVWf
                      dsimp only [vals, Arg.val, brepXformCheckVertsWfSpec]
                      refine ⟨vs, rfl, hVRo, fun rcV _ hIffV => ?_⟩
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            exact fail6_sh_post
                              (fun h => hc (hIffV.mpr h.2.2.2.2.2.2.2.2.2.1)) hQ
                        ftactic =>
                        have hVWfOk := hIffV.mp hc
                        sym =>
                          fsteps_nogrp; ftactic => apply wp_load64_xp lpIn
                          fsteps_nogrp
                          ftactic =>
                          apply wp_call_of_spec; apply hPWf
                          dsimp only [vals, Arg.val, brepXformCheckPlanesWfSpec]
                          refine ⟨pls, rfl, hPRo, fun rcP _ hIffP => ?_⟩
                          rw [hAnySc] at hIffP
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                exact fail6_sh_post
                                  (fun h => hc (hIffP.mpr h.2.2.2.2.2.2.2.2.2.2)) hQ
                            ftactic =>
                            have hPWfOk := hIffP.mp hc
                            sym =>
                              fsteps_nogrp; ftactic => apply wp_load64_xp lOutV
                              fsteps_nogrp; ftactic => apply wp_load64_xp lOutP
                              fsteps_nogrp; ftactic => apply wp_load64_xp lOutH
                              fsteps_nogrp
                              ftactic =>
                              let vA (j : Nat) := XformVertArrayAt vOutPtr
                                (xformPolarArrayVerts vs (mats.take j))
                              let vS (j : Nat) := XformVertSlots
                                (vOutPtr + BitVec.ofNat 64 (32 * (j * vs.length)))
                                (capV - j * vs.length)
                              let pA (j : Nat) := XformPlaneArrayAt pOutPtr
                                (xformPolarArrayPlanes pls 0 (mats.take j))
                              let pS (j : Nat) := XformPlaneSlots
                                (pOutPtr + BitVec.ofNat 64 (64 * (j * pls.length)))
                                (capF - j * pls.length)
                              let hA (j : Nat) := XformHeArrayAt hOutPtr
                                (xformArrayHes hes vs.length pls.length nE j)
                              let hS (j : Nat) := XformHeSlots
                                (hOutPtr + BitVec.ofNat 64 (64 * (j * hes.length)))
                                (capH - j * hes.length)
                              floop_inv
                                (inv := fun (k, ()) ml =>
                                  k.toNat ≤ nc ∧
                                  (hdr ⋆ vA k.toNat ⋆ vS k.toNat ⋆ pA k.toNat ⋆ pS k.toNat ⋆
                                   hA k.toNat ⋆ hS k.toNat ⋆ Eq mR) ml)
                                (μ := fun (k, ()) => nc - k.toNat)
                              · fjump; refine ⟨by omega, ?_⟩
                                dsimp only [sSlots] at hmEq
                                dsimp only [vA, vS, pA, pS, hA, hS]
                                simp only [h0N, List.take_zero, xformPolarArrayVerts,
                                  xformPolarArrayPlanes, xformArrayHes, XformVertArrayAt,
                                  XformPlaneArrayAt, XformHeArrayAt, Nat.zero_mul, Nat.mul_zero,
                                  BitVec.add_zero, Nat.sub_zero]; fperm hmEq
                              · rename_i ml ih hkLe2 hMem
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                    have hkLt : k.toNat < nc := by omega
                                    have hk1Nat := bv64_add1_toNat_xp (x := k)
                                      (by unfold xformMaxCopies at hNcMax; omega)
                                    have hk1Le : k.toNat + 1 ≤ nc := by omega
                                    have hk1V := Nat.le_trans (Nat.mul_le_mul_right _ hk1Le) hCV
                                    have hk1F := Nat.le_trans (Nat.mul_le_mul_right _ hk1Le) hCF
                                    have hk1H := Nat.le_trans (Nat.mul_le_mul_right _ hk1Le) hCH
                                    have lvInK := loadVal_sep7_eq hMem hLvIn0
                                    have hSpV : vS k.toNat = (XformVertSlots (vOutPtr +
                                        BitVec.ofNat 64 (32 * (k.toNat * vs.length))) vs.length ⋆
                                        vS (k.toNat + 1)) := xformVertSlots_split_k hk1V
                                    rw [hSpV] at hMem
                                    have hRoMk : ∀ {P : Mem 64 → Prop} {m'}, (P ⋆ Eq mR) m' →
                                        XformMat3RoAt (matsPtr + k * 128)
                                          (mats[k.toNat]'hkLt) m' := fun h => by
                                      have := (xformMat3RoArrayAt_frame h
                                        (fun _ h0 => h0 ▸ hRoMats0)).2 k.toNat hkLt
                                      rwa [← bv64_mul128_xp] at this
                                    sym =>
                                      fsteps_nogrp; ftactic => apply wp_load64_xp lvInK
                                      fsteps_nogrp
                                      ftactic =>
                                      rw [bv64_ptr_kn32 hVLt (Nat.lt_of_le_of_lt
                                        (Nat.mul_le_mul_right _ (Nat.le_of_lt hkLt)) hTotV64)]
                                      apply wp_call_of_spec; apply hAppV
                                      dsimp only [vals, Arg.val, brepXformApplyPointsSpec]
                                      refine ⟨mats[k.toNat]'hkLt, vs,
                                        ((hdr ⋆ vA k.toNat ⋆ vS (k.toNat + 1) ⋆ pA k.toNat ⋆
                                          pS k.toNat ⋆ hA k.toNat ⋆ hS k.toNat) ⋆ Eq mR),
                                        rfl, by rw [hLenV64]; have := hVRo0.1; omega,
                                        by rw [hLenV64]; fperm hMem,
                                        fun _ h => ⟨hRoMk h, xformVertRoArrayAt_frame h
                                          (fun _ h0 => h0 ▸ hVRo0)⟩,
                                        fun rc1 m1 _ hIff1 hOk1 _ => ?_⟩
                                      have hRc1 : rc1 = 1#64 := hIff1.mpr
                                        ⟨Or.inl (hMatsOk.2.2 k.toNat hkLt), hVWfOk, by omega⟩
                                      subst hRc1; have hm1 := hOk1 rfl
                                      rw [hLenV64, Nat.sub_self] at hm1
                                      simp only [XformVertSlots] at hm1
                                      have hJV : (vA k.toNat ⋆ XformVertArrayAt
                                            (vOutPtr + BitVec.ofNat 64 (32 * (k.toNat * vs.length)))
                                            (vs.map (xformApplyVert (mats[k.toNat]'hkLt)))) =
                                          vA (k.toNat + 1) := by
                                        dsimp only [vA]
                                        rw [List.take_succ_eq_append_getElem hkLt,
                                          xformPolarArrayVerts_append, xformVertArrayAt_append,
                                          xformPolarArrayVerts_len,
                                          List.length_take_of_le (by omega)]
                                        simp [xformPolarArrayVerts]
                                      have hm1' : (hdr ⋆ vA (k.toNat + 1) ⋆ vS (k.toNat + 1) ⋆
                                          pA k.toNat ⋆ pS k.toNat ⋆ hA k.toNat ⋆ hS k.toNat ⋆
                                          Eq mR) m1 := by rw [← hJV]; fperm hm1
                                      have lpIn1 := loadVal_sep7_eq hm1' hLpIn0
                                      have hSpP : pS k.toNat = (XformPlaneSlots (pOutPtr +
                                          BitVec.ofNat 64 (64 * (k.toNat * pls.length)))
                                          pls.length ⋆ pS (k.toNat + 1)) :=
                                        xformPlaneSlots_split_k hk1F
                                      rw [hSpP] at hm1'
                                      sym =>
                                        fsteps_nogrp; ftactic => apply wp_load64_xp lpIn1
                                        fsteps_nogrp
                                        ftactic =>
                                        rw [bv64_ptr_kn64 hPLt (Nat.lt_of_le_of_lt
                                          (Nat.mul_le_mul_right _ (Nat.le_of_lt hkLt)) hTotF64)]
                                        apply wp_call_of_spec; apply hAppP
                                        dsimp only [vals, Arg.val, brepXformApplyPlanesSpec]
                                        refine ⟨mats[k.toNat]'hkLt, pls,
                                          ((hdr ⋆ vA (k.toNat + 1) ⋆ vS (k.toNat + 1) ⋆ pA k.toNat ⋆
                                            pS (k.toNat + 1) ⋆ hA k.toNat ⋆ hS k.toNat) ⋆ Eq mR),
                                          rfl, by rw [hLenF64]; have := hPRo0.1; omega,
                                          by rw [hLenF64]; fperm hm1',
                                          fun _ h => ⟨hRoMk h, xformPlaneRoArrayAt_frame h
                                            (fun _ h0 => h0 ▸ hPRo0)⟩,
                                          fun rc2 m2 _ hIff2 hOk2 _ => ?_⟩
                                        have hRc2 : rc2 = 1#64 := hIff2.mpr
                                          ⟨Or.inl (hMatsOk.2.2 k.toNat hkLt),
                                           planesWf_of_anyScaled hPWfOk hkLt, by omega⟩
                                        subst hRc2
                                        obtain ⟨mirN, hMirR, _, hm2⟩ := hOk2 rfl
                                        have hMir0 : mirN = 0 := hMirR (hMatsOk.2.2 k.toNat hkLt)
                                        subst hMir0; rw [hLenF64, Nat.sub_self] at hm2
                                        simp only [XformPlaneSlots] at hm2
                                        have hJP : (pA k.toNat ⋆ XformPlaneArrayAt (pOutPtr +
                                              BitVec.ofNat 64 (64 * (k.toNat * pls.length)))
                                              (pls.map (xformApplyPlane (mats[k.toNat]'hkLt)
                                                k.toNat 0))) = pA (k.toNat + 1) := by
                                          dsimp only [pA]
                                          rw [List.take_succ_eq_append_getElem hkLt,
                                            xformPolarArrayPlanes_append,
                                            xformPlaneArrayAt_append, xformPolarArrayPlanes_len,
                                            List.length_take_of_le (by omega), Nat.zero_add]
                                          simp [xformPolarArrayPlanes]
                                        have hm2' : (hdr ⋆ vA (k.toNat + 1) ⋆ vS (k.toNat + 1) ⋆
                                            pA (k.toNat + 1) ⋆ pS (k.toNat + 1) ⋆ hA k.toNat ⋆
                                            hS k.toNat ⋆ Eq mR) m2 := by rw [← hJP]; fperm hm2
                                        have hSpH : hS k.toNat = (XformHeSlots (hOutPtr +
                                            BitVec.ofNat 64 (64 * (k.toNat * hes.length)))
                                            hes.length ⋆ hS (k.toNat + 1)) :=
                                          xformHeSlots_split_k hk1H
                                        rw [hSpH] at hm2'
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                          rw [bv64_ptr_kn64 hHLt (Nat.lt_of_le_of_lt
                                            (Nat.mul_le_mul_right _ (Nat.le_of_lt hkLt)) hTotH64)]
                                          apply wp_call_of_spec; apply hEmit
                                          dsimp only [vals, Arg.val, brepXformEmitHeCopySpec]
                                          refine ⟨vs, pls, hes, nE,
                                            ((hdr ⋆ vA (k.toNat + 1) ⋆ vS (k.toNat + 1) ⋆
                                              pA (k.toNat + 1) ⋆ pS (k.toNat + 1) ⋆ hA k.toNat ⋆
                                              hS (k.toNat + 1)) ⋆ Eq mR),
                                            hWTok, nat_mul_succ_lt64 hkLt hTotV64,
                                            nat_mul_succ_lt64 hkLt hTotF64,
                                            nat_mul_succ_lt64 hkLt hTotH64,
                                            nat_mul_succ_lt64 hkLt hTotE64, by fperm hm2',
                                            fun _ h => xformShellInRoAt_frame h
                                              (fun _ h0 => h0 ▸ (hRoR mR hRm).1),
                                            fun m3 hm3 => ?_⟩
                                          simp only [ne_eq] at hm3
                                          have hJH : (hA k.toNat ⋆ XformHeArrayAt (hOutPtr +
                                                BitVec.ofNat 64 (64 * (k.toNat * hes.length)))
                                                (xformEmitHeCopy hes vs.length pls.length nE
                                                  k.toNat false)) = hA (k.toNat + 1) := by
                                            dsimp only [hA]; simp only [xformArrayHes]
                                            rw [xformHeArrayAt_append, xformArrayHes_length]
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic => omega
                                            · ftactic =>
                                                refine ⟨by omega, ?_⟩
                                                rw [hk1Nat, ← hJH]; fperm hm3
                                  · ftactic =>
                                    have hkEq2 : k.toNat = nc := by omega
                                    rw [hkEq2] at hMem
                                    dsimp only [hdr, vA, vS, pA, pS, hA, hS] at hMem
                                    rw [List.take_length] at hMem
                                    obtain ⟨ok1, ok2, ok3, ok4, ok5, hmF⟩ :=
                                      xformShellOutAt_store_counts (nc * vs.length)
                                        (nc * pls.length) (nc * hes.length) (nc * nE) 1
                                        hTotV64 hTotF64 hTotH64 hTotE64
                                        (by unfold xformInI64Range; omega)
                                        (fperm% hMem :
                                          (XformShellOutAt outPtr _ _ _ _ _ _ _ _ _ _ _ _ ⋆ _) ml)
                                    sym =>
                                      fsteps_nogrp; ftactic => apply wp_store64_eq_w hMulV ok1
                                      fsteps_nogrp; ftactic => apply wp_store64_eq_w hMulF ok2
                                      fsteps_nogrp; ftactic => apply wp_store64_eq_w hMulH ok3
                                      fsteps_nogrp; ftactic => apply wp_store64_eq_w hMulE ok4
                                      fsteps_nogrp; ftactic =>
                                        apply wp_store64_eq_w
                                          (show (1 : BitVec 64) = BitVec.ofInt 64 1 from rfl) ok5
                                      fsteps_nogrp
                                      ftactic =>
                                      exact hQ.val 1#64 _ (Or.inl rfl)
                                        ⟨fun _ => ⟨hMatsOk, hWTok, hTVM, hTFM, hTHM, hTEM,
                                          hCV, hCF, hCH, hVWfOk, hPWfOk⟩, fun _ => rfl⟩
                                        (fun _ => by
                                          have hmW := sep_eq_mem_weaken hRm (by fperm hmF)
                                          fperm hmW)
                                        (fun h => absurd rfl h)

/-! ## 6. Closed `SegCert`, `ModuleOk`, & `QbeUnit` (`brepXformProdUnit`) -/

@[expose] public def brepXformProdEnv : Env :=
  Env.ofTable brepXformProdSpecs

public theorem brepXformProdSegCert :
    SegCert [] brepXformProd_fns brepXformProdSpecs := by
  intro Γ _ hOwn
  have hDet : Γ.Has "brep_xform_mat_det_sign" brepXformMatDetSignSpec :=
    hOwn.has (e := ⟨"brep_xform_mat_det_sign", [i64], [i64], brepXformMatDetSignSpec, false⟩)
      (by simp [brepXformProdSpecs]) (by xfree)
  have hVWf : Γ.Has "brep_xform_check_verts_wf" brepXformCheckVertsWfSpec :=
    hOwn.has (e := ⟨"brep_xform_check_verts_wf", [i64, i64], [i64],
      brepXformCheckVertsWfSpec, false⟩) (by simp [brepXformProdSpecs]) (by xfree)
  have hPWf : Γ.Has "brep_xform_check_planes_wf" brepXformCheckPlanesWfSpec :=
    hOwn.has (e := ⟨"brep_xform_check_planes_wf", [i64, i64, i64], [i64],
      brepXformCheckPlanesWfSpec, false⟩) (by simp [brepXformProdSpecs]) (by xfree)
  have hAppV : Γ.Has "brep_xform_apply_points" brepXformApplyPointsSpec :=
    hOwn.has (e := ⟨"brep_xform_apply_points", [i64, i64, i64, i64, i64], [i64],
      brepXformApplyPointsSpec, false⟩) (by simp [brepXformProdSpecs]) (by xfree)
  have hAppP : Γ.Has "brep_xform_apply_planes" brepXformApplyPlanesSpec :=
    hOwn.has (e := ⟨"brep_xform_apply_planes", [i64, i64, i64, i64, i64, i64], [i64],
      brepXformApplyPlanesSpec, false⟩) (by simp [brepXformProdSpecs]) (by xfree)
  have hWT : Γ.Has "brep_xform_check_shell_watertight" brepXformCheckShellWatertightSpec :=
    hOwn.has (e := ⟨"brep_xform_check_shell_watertight", [i64, i64, i64, i64, i64], [i64],
      brepXformCheckShellWatertightSpec, false⟩) (by simp [brepXformProdSpecs]) (by xfree)
  have hEmit : Γ.Has "brep_xform_emit_he_copy" brepXformEmitHeCopySpec :=
    hOwn.has (e := ⟨"brep_xform_emit_he_copy", [i64, i64, i64, i64], [i64],
      brepXformEmitHeCopySpec, false⟩) (by simp [brepXformProdSpecs]) (by xfree)
  have hShV : Γ.Has "brep_xform_shift_copy_verts" brepXformShiftCopyVertsSpec :=
    hOwn.has (e := ⟨"brep_xform_shift_copy_verts", [i64, i64, i64, i64, i64, i64], [i64],
      brepXformShiftCopyVertsSpec, false⟩) (by simp [brepXformProdSpecs]) (by xfree)
  have hShP : Γ.Has "brep_xform_shift_copy_planes" brepXformShiftCopyPlanesSpec :=
    hOwn.has (e := ⟨"brep_xform_shift_copy_planes", [i64, i64, i64, i64, i64, i64], [i64],
      brepXformShiftCopyPlanesSpec, false⟩) (by simp [brepXformProdSpecs]) (by xfree)
  simp only [TableImpl, brepXformProd_fns, brepXformProdSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, brep_xform_mat_det_sign_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_xform_check_ortho_mat_wp Γ hDet⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_xform_make_cayley_rot_z_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_xform_make_cayley_quat_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_xform_make_mirror_plane_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_xform_compose_mat_wp Γ hDet⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_xform_check_verts_wf_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_xform_check_planes_wf_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_xform_apply_points_wp Γ hDet hVWf⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_xform_apply_planes_wp Γ hDet hPWf⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_xform_check_shell_watertight_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_xform_emit_he_copy_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_xform_produce_shell_wp Γ hDet hWT hVWf hPWf hAppV hAppP hEmit⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_xform_shift_copy_verts_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_xform_shift_copy_planes_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_xform_produce_linear_array_wp Γ hWT hVWf hPWf hShV hShP hEmit⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_xform_produce_polar_array_wp Γ hDet hWT hVWf hPWf hAppV hAppP hEmit⟩,
    trivial⟩

public theorem brepXformProdMod_checkAcyclic :
    brepXformProdMod.checkAcyclic = true := by
  decide +kernel

public theorem brepXformProd_allFns_wf :
    AllFns Fn.Wf brepXformProdMod.fns := by
  simp only [AllFns, brepXformProdMod, brepXformProd_fns]
  exact ⟨brep_xform_mat_det_sign_wf, brep_xform_check_ortho_mat_wf,
    brep_xform_make_cayley_rot_z_wf, brep_xform_make_cayley_quat_wf,
    brep_xform_make_mirror_plane_wf, brep_xform_compose_mat_wf,
    brep_xform_check_verts_wf_wf, brep_xform_check_planes_wf_wf,
    brep_xform_apply_points_wf, brep_xform_apply_planes_wf,
    brep_xform_check_shell_watertight_wf, brep_xform_emit_he_copy_wf,
    brep_xform_produce_shell_wf, brep_xform_shift_copy_verts_wf,
    brep_xform_shift_copy_planes_wf, brep_xform_produce_linear_array_wf,
    brep_xform_produce_polar_array_wf, trivial⟩

public theorem brepXformProdSpecs_sigs :
    brepXformProdSpecs.map SpecEntry.sig = brepXformProdMod.fns.map Fn.sig := by
  rfl

public theorem brepXformProdMod_ok :
    ModuleOk brepXformProdEnv brepXformProdMod :=
  ModuleOk.ofCanonicalSigs brepXformProdMod_checkAcyclic brepXformProd_allFns_wf
    brepXformProdSpecs_sigs fun Γ hSat => brepXformProdSegCert Γ (Env.Sat.nil Γ) hSat

@[expose] public def brepXformProdUnit : QbeUnit :=
  ⟨brepXformProdMod, brepXformProdEnv, brepXformProdMod_ok⟩

#assert_std3 brep_xform_check_shell_watertight_wp
#assert_std3 brep_xform_emit_he_copy_wp
#assert_std3 brep_xform_produce_shell_wp
#assert_std3 brep_xform_shift_copy_verts_wp
#assert_std3 brep_xform_shift_copy_planes_wp
#assert_std3 brep_xform_produce_linear_array_wp
#assert_std3 brep_xform_produce_polar_array_wp
#assert_std3 brepXformProdEnv
#assert_std3 brepXformProdSegCert
#assert_std3 brepXformProdMod_checkAcyclic
#assert_std3 brepXformProd_allFns_wf
#assert_std3 brepXformProdSpecs_sigs
#assert_std3 brepXformProdMod_ok
#assert_std3 brepXformProdUnit

end LeanQbe.T.Examples.BRep.Proofs
