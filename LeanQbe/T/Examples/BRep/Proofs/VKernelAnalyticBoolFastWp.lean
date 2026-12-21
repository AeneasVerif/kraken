/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Spec.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolGradWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolClassWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolJetWp
import LeanQbe.T.Examples.BRep.Proofs.AnalyticTotalMath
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
# FrameCalc V2.10 Fast-Path 3-Cell Complex & Pinch Decomposition WP Proofs (`16`–`17`)
  (`BRep/Proofs/VKernelAnalyticBoolFastWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 450` lines) WP proofs for:
16. `vkab_fast_build_cells_and_walls_wp`
17. `vkab_decompose_branch_pinches_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable `i32` / `i64` Array, Slot, & Freeze Helpers (`vkab*`) -/

public theorem vkab_wp_store64_imm {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {imm : Int} {a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a (BitVec.ofInt 64 imm))) :
    wp Γ Q X (Expr.store (t := i64) (Arg.imm imm) (Arg.var a) k) m := ⟨hok, hk⟩

public theorem vkab_array64_addr_eq {p q : BitVec 64} (h : p = q) {ws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (array64 p ws ⋆ R) m) : (array64 q ws ⋆ R) m :=
  h ▸ hm

public theorem vkab_bv64_eq_ofNat {x : BitVec 64} {n : Nat} (h : x.toNat = n) :
    x = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; rw [h, vkab_bv64_ofNat_toNat (h ▸ x.isLt)]

public theorem vkab_thaw_eq {P R : Mem 64 → Prop} {mR m : Mem 64}
    (hRm : R mR) (hm : (P ⋆ Eq mR) m) : (P ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, hP, rfl⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, mR, hu, hdj, hP, hRm⟩

public theorem vkab_load64_of_eq {P : Mem 64 → Prop} {mR m : Mem 64} {a v : BitVec 64}
    (hm : (P ⋆ Eq mR) m) (hl : loadVal mR i64 a = some v) : loadVal m i64 a = some v :=
  loadVal_frame (fperm% hm : (Eq mR ⋆ P) m) hl

public theorem vkab_load32_of_eq {P : Mem 64 → Prop} {mR m : Mem 64} {a : BitVec 64}
    {v : BitVec 32} (hm : (P ⋆ Eq mR) m) (hl : loadVal mR i32 a = some v) :
    loadVal m i32 a = some v :=
  loadVal_frame (fperm% hm : (Eq mR ⋆ P) m) hl

public theorem vkab_solidDescRoAt_of_eq {P : Mem 64 → Prop} {mR m : Mem 64}
    {p : BitVec 64} {sol : VkabSolidDescModel}
    (hm : (P ⋆ Eq mR) m) (hS : VkabSolidDescRoAt p sol mR) : VkabSolidDescRoAt p sol m := by
  have hEq : (Eq mR ⋆ P) m := by fperm hm
  rcases hS with ⟨sPtr, nPtr, hsNe, hnNe, hsL, hnL, l0, l1, l2, l3, ⟨hs56, hSurfs⟩, hNodes⟩
  refine ⟨sPtr, nPtr, hsNe, hnNe, hsL, hnL, loadVal_frame hEq l0, loadVal_frame hEq l1,
    loadVal_frame hEq l2, loadVal_frame hEq l3, ⟨hs56, fun i hi => ?_⟩, fun i hi => ?_⟩
  · rcases hSurfs i hi with ⟨hNe, hIn, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11,
      s12, s13, s14, s15, s16⟩
    exact ⟨hNe, hIn, loadVal_frame hEq s0, loadVal_frame hEq s1, loadVal_frame hEq s2,
      loadVal_frame hEq s3, loadVal_frame hEq s4, loadVal_frame hEq s5, loadVal_frame hEq s6,
      loadVal_frame hEq s7, loadVal_frame hEq s8, loadVal_frame hEq s9, loadVal_frame hEq s10,
      loadVal_frame hEq s11, loadVal_frame hEq s12, loadVal_frame hEq s13,
      loadVal_frame hEq s14, loadVal_frame hEq s15, loadVal_frame hEq s16⟩
  · rcases hNodes i hi with ⟨a0, a1, a2, a3, a4, a5, n0, n1, n2, n3, n4, n5⟩
    exact ⟨a0, a1, a2, a3, a4, a5, loadVal_frame hEq n0, loadVal_frame hEq n1,
      loadVal_frame hEq n2, loadVal_frame hEq n3, loadVal_frame hEq n4, loadVal_frame hEq n5⟩

public theorem vkab_pt3RoAt_of_eq {P : Mem 64 → Prop} {mR m : Mem 64}
    {p : BitVec 64} {pt : VkabPt3Model}
    (hm : (P ⋆ Eq mR) m) (hPt : VkabPt3RoAt p pt mR) : VkabPt3RoAt p pt m := by
  have hEq : (Eq mR ⋆ P) m := by fperm hm
  rcases hPt with ⟨hx, hy, hz, lx, ly, lz⟩
  exact ⟨hx, hy, hz, loadVal_frame hEq lx, loadVal_frame hEq ly, loadVal_frame hEq lz⟩

public theorem vkab_array32_append (base : BitVec 64) (xs ys : List (BitVec 32)) :
    array (t := i32) base (xs ++ ys) =
      (array (t := i32) base xs ⋆
       array (t := i32) (base + BitVec.ofNat 64 (4 * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero, array]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, array,
      show BitVec.ofNat 64 i32.bytes = 4#64 from rfl]
    rw [ih (base + 4#64)]
    have hptr : base + 4#64 + BitVec.ofNat 64 (4 * rest.length) =
        base + BitVec.ofNat 64 (4 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkab_array32_load {base : BitVec 64} {ws : List (BitVec 32)}
    {i : Nat} (hi : i < ws.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) base ws ⋆ R) m) :
    loadVal m i32 (base + BitVec.ofNat 64 (4 * i)) = some (ws[i]'hi) := by
  have hsp : ws = ws.take i ++ (ws[i]'hi :: ws.drop (i + 1)) := by
    calc ws = ws.take i ++ ws.drop i := (List.take_append_drop i ws).symm
      _ = ws.take i ++ (ws[i]'hi :: ws.drop (i + 1)) := by rw [List.drop_eq_getElem_cons hi]
  rw [hsp, vkab_array32_append, List.length_take_of_le (by omega)] at hm
  simp only [array] at hm
  exact vkab_loadVal_cell32
    (fperm% hm : (cell (t := i32) (base + BitVec.ofNat 64 (4 * i)) (ws[i]'hi) ⋆ _) m)

public theorem vkab_array32_store {base : BitVec 64} {ws : List (BitVec 32)}
    {i : Nat} (hi : i < ws.length) (v : BitVec 32) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) base ws ⋆ R) m) :
    storeOk m i32 (base + BitVec.ofNat 64 (4 * i)) ∧
    (array (t := i32) base (ws.set i v) ⋆ R)
      (storeMem m i32 (base + BitVec.ofNat 64 (4 * i)) v) := by
  have hsp : ws = ws.take i ++ (ws[i]'hi :: ws.drop (i + 1)) := by
    calc ws = ws.take i ++ ws.drop i := (List.take_append_drop i ws).symm
      _ = ws.take i ++ (ws[i]'hi :: ws.drop (i + 1)) := by rw [List.drop_eq_getElem_cons hi]
  have hset : ws.set i v = ws.take i ++ (v :: ws.drop (i + 1)) := by
    rw [List.set_eq_take_append_cons_drop]; simp [hi]
  rw [hsp, vkab_array32_append, List.length_take_of_le (by omega)] at hm
  simp only [array] at hm
  obtain ⟨hst, hm'⟩ := vkab_store_cell32 v
    (fperm% hm : (cell (t := i32) (base + BitVec.ofNat 64 (4 * i)) (ws[i]'hi) ⋆ _) m)
  refine ⟨hst, ?_⟩
  rw [hset, vkab_array32_append, List.length_take_of_le (by omega)]
  simp only [array]; fperm hm'

public theorem vkab_u32x8Slots_append (base : BitVec 64) (a b : Nat) :
    VkabU32x8Slots base (a + b) =
      (VkabU32x8Slots base a ⋆ VkabU32x8Slots (base + BitVec.ofNat 64 (32 * a)) b) := by
  induction a generalizing base with
  | zero =>
    simp only [Nat.zero_add, Nat.mul_zero, BitVec.add_zero, VkabU32x8Slots]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ k ih =>
    rw [Nat.succ_add]; simp only [VkabU32x8Slots]
    rw [ih (base + 32#64)]
    have hptr : base + 32#64 + BitVec.ofNat 64 (32 * k) =
        base + BitVec.ofNat 64 (32 * (k + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkab_u32x8Slots_load {base : BitVec 64} {n idx fld : Nat}
    (hidx : idx < n) (hfld : fld < 8) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkabU32x8Slots base n ⋆ R) m) :
    ∃ v : BitVec 32,
      loadVal m i32 (base + BitVec.ofNat 64 (32 * idx) + BitVec.ofNat 64 (4 * fld)) = some v := by
  have hn : n = idx + (1 + (n - idx - 1)) := by omega
  rw [hn, vkab_u32x8Slots_append, vkab_u32x8Slots_append] at hm
  simp only [VkabU32x8Slots] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨ws, hw8, hArr⟩, hRest⟩ := sep_iff.mp
    (fperm% hm : ((fun mx => ∃ ws : List (BitVec 32), ws.length = 8 ∧
      array (t := i32) (base + BitVec.ofNat 64 (32 * idx)) ws mx) ⋆ _) m)
  exact ⟨ws[fld]'(by omega),
    vkab_array32_load (i := fld) (by omega) (sep_iff.mpr ⟨m1, m2, hu, hdj, hArr, hRest⟩)⟩

public theorem vkab_u32x8Slots_store {base : BitVec 64} {n idx fld : Nat}
    (hidx : idx < n) (hfld : fld < 8) (v : BitVec 32) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkabU32x8Slots base n ⋆ R) m) :
    storeOk m i32 (base + BitVec.ofNat 64 (32 * idx) + BitVec.ofNat 64 (4 * fld)) ∧
    (VkabU32x8Slots base n ⋆ R)
      (storeMem m i32 (base + BitVec.ofNat 64 (32 * idx) + BitVec.ofNat 64 (4 * fld)) v) := by
  have hn : n = idx + (1 + (n - idx - 1)) := by omega
  rw [hn, vkab_u32x8Slots_append, vkab_u32x8Slots_append] at hm
  simp only [VkabU32x8Slots] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨ws, hw8, hArr⟩, hRest⟩ := sep_iff.mp
    (fperm% hm : ((fun mx => ∃ ws : List (BitVec 32), ws.length = 8 ∧
      array (t := i32) (base + BitVec.ofNat 64 (32 * idx)) ws mx) ⋆ _) m)
  obtain ⟨hst, hm'⟩ := vkab_array32_store (i := fld) (by omega) v
    (sep_iff.mpr ⟨m1, m2, hu, hdj, hArr, hRest⟩)
  refine ⟨hst, ?_⟩
  obtain ⟨m1', m2', hu', hdj', hArr', hRest'⟩ := sep_iff.mp hm'
  have hEx : ((fun mx => ∃ ws : List (BitVec 32), ws.length = 8 ∧
      array (t := i32) (base + BitVec.ofNat 64 (32 * idx)) ws mx) ⋆ _) _ :=
    sep_iff.mpr ⟨m1', m2', hu', hdj', ⟨ws.set fld v, by rw [List.length_set]; exact hw8, hArr'⟩,
      hRest'⟩
  rw [hn, vkab_u32x8Slots_append, vkab_u32x8Slots_append]
  simp only [VkabU32x8Slots]; fperm hEx

public theorem vkab_word64Slots_of_cell64 {p v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p v ⋆ R) m) : (VkabWord64Slots p 1 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, hC, hR⟩ := sep_iff.mp hm
  have h1 : ((fun mx => ∃ w : BitVec 64, cell64 p w mx) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨v, hC⟩, hR⟩
  simp only [VkabWord64Slots]; fperm h1

public theorem vkab_word64Slots_split8_eq (p : BitVec 64) :
    VkabWord64Slots p 8 =
      (VkabWord64Slots p 1 ⋆ VkabWord64Slots (p + 8#64) 1 ⋆ VkabWord64Slots (p + 16#64) 1 ⋆
       VkabWord64Slots (p + 24#64) 1 ⋆ VkabWord64Slots (p + 32#64) 1 ⋆
       VkabWord64Slots (p + 40#64) 1 ⋆ VkabWord64Slots (p + 48#64) 1 ⋆
       VkabWord64Slots (p + 56#64) 1) := by
  funext m
  simp only [VkabWord64Slots, BitVec.add_assoc,
    show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl,
    show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl,
    show (24#64 : BitVec 64) + 8#64 = 32#64 from rfl,
    show (32#64 : BitVec 64) + 8#64 = 40#64 from rfl,
    show (40#64 : BitVec 64) + 8#64 = 48#64 from rfl,
    show (48#64 : BitVec 64) + 8#64 = 56#64 from rfl]
  exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkab_word64Slots_store8 {p : BitVec 64} (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkabWord64Slots p 8 ⋆ R) m) :
    let m1 := storeMem m i64 p w0
    let m2 := storeMem m1 i64 (p + 8#64) w1
    let m3 := storeMem m2 i64 (p + 16#64) w2
    let m4 := storeMem m3 i64 (p + 24#64) w3
    let m5 := storeMem m4 i64 (p + 32#64) w4
    let m6 := storeMem m5 i64 (p + 40#64) w5
    let m7 := storeMem m6 i64 (p + 48#64) w6
    let m8 := storeMem m7 i64 (p + 56#64) w7
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧
    (array64 p [w0, w1, w2, w3, w4, w5, w6, w7] ⋆ R) m8 := by
  rw [vkab_word64Slots_split8_eq p] at hm
  obtain ⟨s0, hm1⟩ := vkab_word64Slots_one_store w0 (fperm% hm : (VkabWord64Slots p 1 ⋆ _) m)
  obtain ⟨s1, hm2⟩ :=
    vkab_word64Slots_one_store w1 (fperm% hm1 : (VkabWord64Slots (p + 8#64) 1 ⋆ _) _)
  obtain ⟨s2, hm3⟩ :=
    vkab_word64Slots_one_store w2 (fperm% hm2 : (VkabWord64Slots (p + 16#64) 1 ⋆ _) _)
  obtain ⟨s3, hm4⟩ :=
    vkab_word64Slots_one_store w3 (fperm% hm3 : (VkabWord64Slots (p + 24#64) 1 ⋆ _) _)
  obtain ⟨s4, hm5⟩ :=
    vkab_word64Slots_one_store w4 (fperm% hm4 : (VkabWord64Slots (p + 32#64) 1 ⋆ _) _)
  obtain ⟨s5, hm6⟩ :=
    vkab_word64Slots_one_store w5 (fperm% hm5 : (VkabWord64Slots (p + 40#64) 1 ⋆ _) _)
  obtain ⟨s6, hm7⟩ :=
    vkab_word64Slots_one_store w6 (fperm% hm6 : (VkabWord64Slots (p + 48#64) 1 ⋆ _) _)
  obtain ⟨s7, hm8⟩ :=
    vkab_word64Slots_one_store w7 (fperm% hm7 : (VkabWord64Slots (p + 56#64) 1 ⋆ _) _)
  refine ⟨s0, s1, s2, s3, s4, s5, s6, s7, ?_⟩
  simp only [array64, show (8 : BitVec 64) = 8#64 from rfl, BitVec.add_assoc,
    show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl,
    show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl,
    show (24#64 : BitVec 64) + 8#64 = 32#64 from rfl,
    show (32#64 : BitVec 64) + 8#64 = 40#64 from rfl,
    show (40#64 : BitVec 64) + 8#64 = 48#64 from rfl,
    show (48#64 : BitVec 64) + 8#64 = 56#64 from rfl]
  fperm hm8

public theorem vkab_qcsgCellArrayAt_append (base : BitVec 64) (xs ys : List QcsgCellModel) :
    VkabQcsgCellArrayAt base (xs ++ ys) =
      (VkabQcsgCellArrayAt base xs ⋆
       VkabQcsgCellArrayAt (base + BitVec.ofNat 64 (64 * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero, VkabQcsgCellArrayAt]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, VkabQcsgCellArrayAt]
    rw [ih (base + 64#64)]
    have hptr : base + 64#64 + BitVec.ofNat 64 (64 * rest.length) =
        base + BitVec.ofNat 64 (64 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkab_qcsgPatchArrayAt_append (base : BitVec 64) (xs ys : List QcsgFacePatchModel) :
    VkabQcsgPatchArrayAt base (xs ++ ys) =
      (VkabQcsgPatchArrayAt base xs ⋆
       VkabQcsgPatchArrayAt (base + BitVec.ofNat 64 (64 * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero,
      VkabQcsgPatchArrayAt]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, VkabQcsgPatchArrayAt]
    rw [ih (base + 64#64)]
    have hptr : base + 64#64 + BitVec.ofNat 64 (64 * rest.length) =
        base + BitVec.ofNat 64 (64 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkab_qcsgOutFaceArrayAt_append (base : BitVec 64) (xs ys : List QcsgOutFaceModel) :
    VkabQcsgOutFaceArrayAt base (xs ++ ys) =
      (VkabQcsgOutFaceArrayAt base xs ⋆
       VkabQcsgOutFaceArrayAt (base + BitVec.ofNat 64 (64 * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero,
      VkabQcsgOutFaceArrayAt]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, VkabQcsgOutFaceArrayAt]
    rw [ih (base + 64#64)]
    have hptr : base + 64#64 + BitVec.ofNat 64 (64 * rest.length) =
        base + BitVec.ofNat 64 (64 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkab_qcsgCellArrayAt_load_kept {base : BitVec 64} {cs : List QcsgCellModel}
    {i : Nat} (hi : i < cs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkabQcsgCellArrayAt base cs ⋆ R) m) :
    loadVal m i64 (base + BitVec.ofNat 64 (64 * i) + 24#64) =
      some (BitVec.ofNat 64 (cs[i]'hi).kept) := by
  have hsp : cs = cs.take i ++ (cs[i]'hi :: cs.drop (i + 1)) := by
    calc cs = cs.take i ++ cs.drop i := (List.take_append_drop i cs).symm
      _ = cs.take i ++ (cs[i]'hi :: cs.drop (i + 1)) := by rw [List.drop_eq_getElem_cons hi]
  rw [hsp, vkab_qcsgCellArrayAt_append, List.length_take_of_le (by omega)] at hm
  simp only [VkabQcsgCellArrayAt] at hm
  obtain ⟨m1, m2, hu, hdj, hCell, hRest⟩ := sep_iff.mp
    (fperm% hm : (VkabQcsgCellAt (base + BitVec.ofNat 64 (64 * i)) (cs[i]'hi) ⋆ _) m)
  have hArr : (array64 (base + BitVec.ofNat 64 (64 * i)) _ ⋆ _) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdj, hCell.2.2.2.2.2.2.2.2, hRest⟩
  have hld := vkab_array64_load (i := 3) (by simp) hArr
  simpa using hld

private theorem vkab_fast_post_fail {rc : BitVec 64} (hne : rc ≠ BitVec.ofNat 64 vkabOk)
    {outPtr cPtr poPtr bfPtr : BitVec 64} {solA solB : VkabSolidDescModel}
    {wits : List VkabCellWitnessModel} {patches : List VkabPatchInModel}
    {op cCap pCap bCap : Nat} {m' : Mem 64} :
    VkabFastBuildPost rc outPtr cPtr poPtr bfPtr solA solB wits patches op cCap pCap bCap m' :=
  ⟨fun h => absurd h hne, fun _ => hne⟩

private theorem vkab_classifyPointCsg_le2 (sol : VkabSolidDescModel) (pt : VkabPt3Model) :
    vkabClassifyPointCsg sol pt ≤ 2 := by
  unfold vkabClassifyPointCsg; dsimp only; split <;> (try split) <;> decide

private theorem vkab_boolOpBit_le1 (op a b : Nat) : vkabBoolOpBit op a b ≤ 1 := by
  unfold vkabBoolOpBit; split <;> (try split) <;> (try split) <;> omega

private theorem vkab_fast_extract_bnd_step (cells : List QcsgCellModel)
    (patches : List VkabPatchInModel) {f : Nat} (hf : f < patches.length) :
    let p := patches[f]'hf
    let prev := vkabFastExtractBnd cells (patches.take f)
    let kp := (cells.getD p.cellPos default).kept
    let kn := (cells.getD p.cellNeg default).kept
    vkabFastExtractBnd cells (patches.take (f + 1)) =
      if kp = kn ∨ (p.coincSense ≠ 0 ∧ p.coincOwner = 1) then prev
      else
        let ori : Int := if kp = 1 then -1 else 1
        let cIn := if kp = 1 then p.cellPos else p.cellNeg
        let cOut := if kp = 1 then p.cellNeg else p.cellPos
        prev ++ [{ outIdx := prev.length, srcFaceId := p.faceId, surfId := p.surfId
                   origShell := p.origShell, cellIn := cIn, cellOut := cOut
                   orient := ori, uvLoopId := p.uvLoopId }] := by
  dsimp only [vkabFastExtractBnd]
  rw [List.take_succ_eq_append_getElem hf, vkab_fast_extract_bnd_append]
  simp only [Nat.zero_add, vkabFastExtractBndAux]
  split <;> simp

private theorem vkab_fast_cells_getD_kept {cells : List QcsgCellModel} {i : Nat}
    (hi : i < cells.length) :
    (cells.getD i default).kept = (cells[i]'hi).kept := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private theorem vkab_fast_call_cls {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {solPtr ptPtr scrPtr outP : BitVec 64} {scrCap : Nat}
    {sol : VkabSolidDescModel} {pt : VkabPt3Model} {mR m : Mem 64}
    {P : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont rs}
    (hCls : Γ.Has "brep_vkab_classify_point_csg" vkabClassifyPointCsgSpec)
    (hSolNe : solPtr ≠ 0#64) (hPtNe : ptPtr ≠ 0#64) (hScrNe : scrPtr ≠ 0#64) (hOutNe : outP ≠ 0#64)
    (hSC64 : scrCap < 2 ^ 64) (hSolR : VkabSolidDescRoAt solPtr sol mR)
    (hPtR : VkabPt3RoAt ptPtr pt mR)
    (hm : (VkabWord64Slots scrPtr scrCap ⋆ VkabWord64Slots outP 1 ⋆ P ⋆ Eq mR) m)
    (hFail : ∀ (rc : BitVec 64) (m' : Mem 64), (rc = 3#64 ∨ rc = 5#64) →
      wp Γ Q X (k (rc, ())) m')
    (hOk : ∀ m' : Mem 64,
      (VkabWord64Slots scrPtr scrCap ⋆
       cell64 outP (BitVec.ofNat 64 (vkabClassifyPointCsg sol pt)) ⋆ P ⋆ Eq mR) m' →
      wp Γ Q X (k (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_vkab_classify_point_csg"
      (Arg.var solPtr, Arg.var ptPtr, Arg.var scrPtr, Arg.var (BitVec.ofNat 64 scrCap),
       Arg.var outP, ()) k) m := by
  apply wp_call_of_spec; apply hCls; dsimp only [vals, Arg.val, vkabClassifyPointCsgSpec]
  right
  let Rtail : Mem 64 → Prop :=
    (if sol.nodes.length ≤ scrCap then
       VkabWord64Slots (scrPtr + BitVec.ofNat 64 (8 * sol.nodes.length))
         (scrCap - sol.nodes.length)
     else emp) ⋆ P ⋆ Eq mR
  refine ⟨hSolNe, hPtNe, hScrNe, hOutNe, sol, pt, Rtail, ?_, ?_, ?_, ?_, ?_⟩
  · exact vkab_solidDescRoAt_of_eq (fperm% hm) hSolR
  · exact vkab_pt3RoAt_of_eq (fperm% hm) hPtR
  · intro mx hmx
    exact ⟨vkab_solidDescRoAt_of_eq (fperm% hmx : (_ ⋆ Eq mR) mx) hSolR,
           vkab_pt3RoAt_of_eq (fperm% hmx : (_ ⋆ Eq mR) mx) hPtR⟩
  · intro hLe
    have hLeN : sol.nodes.length ≤ scrCap := by rwa [vkab_bv64_ofNat_toNat hSC64] at hLe
    dsimp only [Rtail]; simp only [hLeN, ↓reduceIte]
    have hEq : scrCap = sol.nodes.length + (scrCap - sol.nodes.length) := by omega
    rw [hEq, vkab_word64Slots_append] at hm; fperm hm
  · intro rc m' hDisj _ _ hOnOk
    rcases hDisj with rfl | rfl | rfl
    · obtain ⟨_, _, _, _, hLe, hm'⟩ := hOnOk rfl
      have hLeN : sol.nodes.length ≤ scrCap := by rwa [vkab_bv64_ofNat_toNat hSC64] at hLe
      dsimp only [Rtail] at hm'; simp only [hLeN, ↓reduceIte] at hm'
      have hEq : scrCap = sol.nodes.length + (scrCap - sol.nodes.length) := by omega
      apply hOk m'; rw [hEq, vkab_word64Slots_append]; fperm hm'
    · exact hFail 3#64 m' (Or.inl rfl)
    · exact hFail 5#64 m' (Or.inr rfl)

private theorem vkab_array64_8_of_cells {p w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3 ⋆
           cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆ cell64 (p + 48#64) w6 ⋆
           cell64 (p + 56#64) w7 ⋆ R) m) :
    (array64 p [w0, w1, w2, w3, w4, w5, w6, w7] ⋆ R) m := by
  simp only [array64, show (8 : BitVec 64) = 8#64 from rfl, BitVec.add_assoc,
    show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl,
    show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl,
    show (24#64 : BitVec 64) + 8#64 = 32#64 from rfl,
    show (32#64 : BitVec 64) + 8#64 = 40#64 from rfl,
    show (40#64 : BitVec 64) + 8#64 = 48#64 from rfl,
    show (48#64 : BitVec 64) + 8#64 = 56#64 from rfl]
  fperm hm

private theorem vkab_fast_patch_canc_step {poPtr : BitVec 64} {cellsAll : List QcsgCellModel}
    {patches : List VkabPatchInModel} {fi : Nat} {fBv : BitVec 64} {hfLt : fi < patches.length}
    {Rest : Mem 64 → Prop} {m : Mem 64}
    (hFidEq : fBv = BitVec.ofNat 64 (patches[fi]'hfLt).faceId)
    (hRng : (patches[fi]'hfLt).faceId < 2 ^ 64 ∧ (patches[fi]'hfLt).surfId < 2 ^ 64 ∧
      (patches[fi]'hfLt).cellPos < 2 ^ 64 ∧ (patches[fi]'hfLt).cellNeg < 2 ^ 64 ∧
      (patches[fi]'hfLt).origShell < 2 ^ 64 ∧ (patches[fi]'hfLt).uvLoopId < 2 ^ 64)
    (hCanc : (cellsAll.getD (patches[fi]'hfLt).cellPos default).kept =
        (cellsAll.getD (patches[fi]'hfLt).cellNeg default).kept ∨
      ((patches[fi]'hfLt).coincSense ≠ 0 ∧ (patches[fi]'hfLt).coincOwner = 1))
    (hm : (array64 (poPtr + BitVec.ofNat 64 (64 * fi))
             [fBv, BitVec.ofNat 64 (patches[fi]'hfLt).surfId,
              BitVec.ofNat 64 (patches[fi]'hfLt).cellPos,
              BitVec.ofNat 64 (patches[fi]'hfLt).cellNeg,
              BitVec.ofNat 64 (patches[fi]'hfLt).origShell,
              BitVec.ofNat 64 (patches[fi]'hfLt).uvLoopId,
              0#64, 0#64] ⋆
           VkabQcsgPatchArrayAt poPtr ((patches.map (vkabFastUpdatePatch cellsAll)).take fi) ⋆
           Rest) m) :
    (VkabQcsgPatchArrayAt poPtr ((patches.map (vkabFastUpdatePatch cellsAll)).take (fi + 1)) ⋆
     Rest) m := by
  let pf := patches[fi]'hfLt
  have hTakeP : (patches.map (vkabFastUpdatePatch cellsAll)).take (fi + 1) =
      (patches.map (vkabFastUpdatePatch cellsAll)).take fi ++
      [(patches.map (vkabFastUpdatePatch cellsAll))[fi]'(by simp [hfLt])] :=
    List.take_succ_eq_append_getElem (by simp [hfLt])
  rw [hTakeP, vkab_qcsgPatchArrayAt_append, List.length_take_of_le (by simp; omega)]
  simp only [VkabQcsgPatchArrayAt]
  have hUpd : (patches.map (vkabFastUpdatePatch cellsAll))[fi]'(by simp [hfLt]) =
      { faceId := pf.faceId, surfId := pf.surfId, cellPos := pf.cellPos,
        cellNeg := pf.cellNeg, origShell := pf.origShell, uvLoopId := pf.uvLoopId,
        onBoundary := 0, outOrient := 0 } := by
    simp only [List.getElem_map, vkabFastUpdatePatch, pf, hCanc, ↓reduceIte]
  rw [hUpd]; subst hFidEq
  obtain ⟨m1, m2, hu, hdj, hA, hR2⟩ :=
    sep_iff.mp (fperm% hm : (array64 (poPtr + BitVec.ofNat 64 (64 * fi)) _ ⋆ _) m)
  have hPat : (VkabQcsgPatchAt (poPtr + BitVec.ofNat 64 (64 * fi))
      { faceId := pf.faceId, surfId := pf.surfId, cellPos := pf.cellPos,
        cellNeg := pf.cellNeg, origShell := pf.origShell, uvLoopId := pf.uvLoopId,
        onBoundary := 0, outOrient := 0 } ⋆
      (VkabQcsgPatchArrayAt poPtr ((patches.map (vkabFastUpdatePatch cellsAll)).take fi) ⋆
       Rest)) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdj,
      ⟨hRng.1, hRng.2.1, hRng.2.2.1, hRng.2.2.2.1, hRng.2.2.2.2.1, hRng.2.2.2.2.2,
       by dsimp; omega, by dsimp; unfold vkabInI64; omega, hA⟩, hR2⟩
  fperm hPat

private theorem vkab_fast_patch_keep_step {poPtr bfPtr : BitVec 64} {cellsAll : List QcsgCellModel}
    {patches : List VkabPatchInModel} {fi outI : Nat} {fBv outBv : BitVec 64}
    {hfLt : fi < patches.length} {Rest : Mem 64 → Prop} {m : Mem 64}
    (hFidEq : fBv = BitVec.ofNat 64 (patches[fi]'hfLt).faceId)
    (hOutEq : outI = (vkabFastExtractBnd cellsAll (patches.take fi)).length)
    (hOutBv : outBv = BitVec.ofNat 64 outI) (hOutLt : outI < 2 ^ 64)
    (hRng : (patches[fi]'hfLt).faceId < 2 ^ 64 ∧ (patches[fi]'hfLt).surfId < 2 ^ 64 ∧
      (patches[fi]'hfLt).cellPos < 2 ^ 64 ∧ (patches[fi]'hfLt).cellNeg < 2 ^ 64 ∧
      (patches[fi]'hfLt).origShell < 2 ^ 64 ∧ (patches[fi]'hfLt).uvLoopId < 2 ^ 64)
    (hNotCanc : ¬ ((cellsAll.getD (patches[fi]'hfLt).cellPos default).kept =
        (cellsAll.getD (patches[fi]'hfLt).cellNeg default).kept ∨
      ((patches[fi]'hfLt).coincSense ≠ 0 ∧ (patches[fi]'hfLt).coincOwner = 1)))
    (hm :
      (array64 (poPtr + BitVec.ofNat 64 (64 * fi))
         [fBv, BitVec.ofNat 64 (patches[fi]'hfLt).surfId,
          BitVec.ofNat 64 (patches[fi]'hfLt).cellPos, BitVec.ofNat 64 (patches[fi]'hfLt).cellNeg,
          BitVec.ofNat 64 (patches[fi]'hfLt).origShell, BitVec.ofNat 64 (patches[fi]'hfLt).uvLoopId,
          1#64, BitVec.ofInt 64 (if (cellsAll.getD (patches[fi]'hfLt).cellPos default).kept = 1
            then -1 else 1)] ⋆
       array64 (bfPtr + BitVec.ofNat 64 (64 * outI))
         [outBv, fBv, BitVec.ofNat 64 (patches[fi]'hfLt).surfId,
          BitVec.ofNat 64 (patches[fi]'hfLt).origShell,
          BitVec.ofNat 64 (if (cellsAll.getD (patches[fi]'hfLt).cellPos default).kept = 1
            then (patches[fi]'hfLt).cellPos else (patches[fi]'hfLt).cellNeg),
          BitVec.ofNat 64 (if (cellsAll.getD (patches[fi]'hfLt).cellPos default).kept = 1
            then (patches[fi]'hfLt).cellNeg else (patches[fi]'hfLt).cellPos),
          BitVec.ofInt 64 (if (cellsAll.getD (patches[fi]'hfLt).cellPos default).kept = 1
            then -1 else 1),
          BitVec.ofNat 64 (patches[fi]'hfLt).uvLoopId] ⋆
       VkabQcsgPatchArrayAt poPtr ((patches.map (vkabFastUpdatePatch cellsAll)).take fi) ⋆
       VkabQcsgOutFaceArrayAt bfPtr (vkabFastExtractBnd cellsAll (patches.take fi)) ⋆
       Rest) m) :
    (VkabQcsgPatchArrayAt poPtr ((patches.map (vkabFastUpdatePatch cellsAll)).take (fi + 1)) ⋆
     VkabQcsgOutFaceArrayAt bfPtr (vkabFastExtractBnd cellsAll (patches.take (fi + 1))) ⋆
     Rest) m := by
  let pf := patches[fi]'hfLt
  let kp := (cellsAll.getD pf.cellPos default).kept
  let ori : Int := if kp = 1 then -1 else 1
  let cIn := if kp = 1 then pf.cellPos else pf.cellNeg
  let cOut := if kp = 1 then pf.cellNeg else pf.cellPos
  have hTakeP : (patches.map (vkabFastUpdatePatch cellsAll)).take (fi + 1) =
      (patches.map (vkabFastUpdatePatch cellsAll)).take fi ++
      [(patches.map (vkabFastUpdatePatch cellsAll))[fi]'(by simp [hfLt])] :=
    List.take_succ_eq_append_getElem (by simp [hfLt])
  have hStepBnd := vkab_fast_extract_bnd_step cellsAll patches hfLt
  simp only [hNotCanc, ↓reduceIte] at hStepBnd
  rw [hTakeP, vkab_qcsgPatchArrayAt_append, List.length_take_of_le (by simp; omega),
      hStepBnd, vkab_qcsgOutFaceArrayAt_append]
  simp only [VkabQcsgPatchArrayAt, VkabQcsgOutFaceArrayAt]
  have hUpd : (patches.map (vkabFastUpdatePatch cellsAll))[fi]'(by simp [hfLt]) =
      { faceId := pf.faceId, surfId := pf.surfId, cellPos := pf.cellPos,
        cellNeg := pf.cellNeg, origShell := pf.origShell, uvLoopId := pf.uvLoopId,
        onBoundary := 1, outOrient := ori } := by
    simp only [List.getElem_map, vkabFastUpdatePatch, pf, hNotCanc, ↓reduceIte, kp, ori]
  rw [hUpd]; subst hFidEq; subst hOutBv; subst hOutEq
  obtain ⟨m1, m2, hu1, hdj1, hAp, hR1⟩ := sep_iff.mp (fperm% hm :
    (array64 (poPtr + BitVec.ofNat 64 (64 * fi)) _ ⋆
     (array64 (bfPtr + BitVec.ofNat 64
        (64 * (vkabFastExtractBnd cellsAll (patches.take fi)).length)) _ ⋆
      VkabQcsgPatchArrayAt poPtr ((patches.map (vkabFastUpdatePatch cellsAll)).take fi) ⋆
      VkabQcsgOutFaceArrayAt bfPtr (vkabFastExtractBnd cellsAll (patches.take fi)) ⋆
      Rest)) m)
  have hPat : (VkabQcsgPatchAt (poPtr + BitVec.ofNat 64 (64 * fi))
      { faceId := pf.faceId, surfId := pf.surfId, cellPos := pf.cellPos,
        cellNeg := pf.cellNeg, origShell := pf.origShell, uvLoopId := pf.uvLoopId,
        onBoundary := 1, outOrient := ori } ⋆
      (array64 (bfPtr + BitVec.ofNat 64
        (64 * (vkabFastExtractBnd cellsAll (patches.take fi)).length)) _ ⋆
       VkabQcsgPatchArrayAt poPtr ((patches.map (vkabFastUpdatePatch cellsAll)).take fi) ⋆
       VkabQcsgOutFaceArrayAt bfPtr (vkabFastExtractBnd cellsAll (patches.take fi)) ⋆
       Rest)) m :=
    sep_iff.mpr ⟨m1, m2, hu1, hdj1,
      ⟨hRng.1, hRng.2.1, hRng.2.2.1, hRng.2.2.2.1, hRng.2.2.2.2.1, hRng.2.2.2.2.2,
       by dsimp; omega, by dsimp [ori]; unfold vkabInI64; split <;> omega, hAp⟩, hR1⟩
  obtain ⟨m3, m4, hu2, hdj2, hAb, hR2⟩ := sep_iff.mp (fperm% hPat :
    (array64 (bfPtr + BitVec.ofNat 64
      (64 * (vkabFastExtractBnd cellsAll (patches.take fi)).length)) _ ⋆
     (VkabQcsgPatchAt (poPtr + BitVec.ofNat 64 (64 * fi))
        { faceId := pf.faceId, surfId := pf.surfId, cellPos := pf.cellPos,
          cellNeg := pf.cellNeg, origShell := pf.origShell, uvLoopId := pf.uvLoopId,
          onBoundary := 1, outOrient := ori } ⋆
       VkabQcsgPatchArrayAt poPtr ((patches.map (vkabFastUpdatePatch cellsAll)).take fi) ⋆
       VkabQcsgOutFaceArrayAt bfPtr (vkabFastExtractBnd cellsAll (patches.take fi)) ⋆
       Rest)) m)
  have hCinLt : cIn < 2 ^ 64 := by dsimp [cIn]; split; exact hRng.2.2.1; exact hRng.2.2.2.1
  have hCoutLt : cOut < 2 ^ 64 := by dsimp [cOut]; split; exact hRng.2.2.2.1; exact hRng.2.2.1
  have hBf : (VkabQcsgOutFaceAt (bfPtr + BitVec.ofNat 64
      (64 * (vkabFastExtractBnd cellsAll (patches.take fi)).length))
      { outIdx := (vkabFastExtractBnd cellsAll (patches.take fi)).length,
        srcFaceId := pf.faceId, surfId := pf.surfId, origShell := pf.origShell,
        cellIn := cIn, cellOut := cOut, orient := ori, uvLoopId := pf.uvLoopId } ⋆
      (VkabQcsgPatchAt (poPtr + BitVec.ofNat 64 (64 * fi))
        { faceId := pf.faceId, surfId := pf.surfId, cellPos := pf.cellPos,
          cellNeg := pf.cellNeg, origShell := pf.origShell, uvLoopId := pf.uvLoopId,
          onBoundary := 1, outOrient := ori } ⋆
       VkabQcsgPatchArrayAt poPtr ((patches.map (vkabFastUpdatePatch cellsAll)).take fi) ⋆
       VkabQcsgOutFaceArrayAt bfPtr (vkabFastExtractBnd cellsAll (patches.take fi)) ⋆
       Rest)) m :=
    sep_iff.mpr ⟨m3, m4, hu2, hdj2,
      ⟨hOutLt, hRng.1, hRng.2.1, hRng.2.2.2.2.1, hCinLt, hCoutLt,
       by dsimp [ori]; unfold vkabInI64; split <;> omega, hRng.2.2.2.2.2, hAb⟩, hR2⟩
  fperm hBf

private theorem vkab_fast_cell_step {cPtr : BitVec 64} {solA solB : VkabSolidDescModel}
    {wits : List VkabCellWitnessModel} {op ci : Nat} {cBv : BitVec 64}
    {hcLt : ci < wits.length} {Rest : Mem 64 → Prop} {m : Mem 64}
    (hWidEq : cBv = BitVec.ofNat 64 (wits[ci]'hcLt).cellId)
    (hRng : (wits[ci]'hcLt).cellId < 2 ^ 64 ∧ (wits[ci]'hcLt).isUnbounded < 2 ^ 64 ∧
      (wits[ci]'hcLt).compId < 2 ^ 64)
    (hm :
      (array64 (cPtr + BitVec.ofNat 64 (64 * ci))
         [cBv,
          BitVec.ofNat 64 (if (wits[ci]'hcLt).isUnbounded = 1 then 0
            else vkabClassifyPointCsg solA (wits[ci]'hcLt).wit),
          BitVec.ofNat 64 (if (wits[ci]'hcLt).isUnbounded = 1 then 0
            else vkabClassifyPointCsg solB (wits[ci]'hcLt).wit),
          BitVec.ofNat 64 (if (wits[ci]'hcLt).isUnbounded = 1 then 0
            else vkabBoolOpBit op
              (if (wits[ci]'hcLt).isUnbounded = 1 then 0
                else vkabClassifyPointCsg solA (wits[ci]'hcLt).wit)
              (if (wits[ci]'hcLt).isUnbounded = 1 then 0
                else vkabClassifyPointCsg solB (wits[ci]'hcLt).wit)),
          BitVec.ofNat 64 (wits[ci]'hcLt).isUnbounded,
          BitVec.ofNat 64 (wits[ci]'hcLt).compId, 1#64, 0#64] ⋆
       VkabQcsgCellArrayAt cPtr ((vkabFastBuildCells solA solB op wits).take ci) ⋆ Rest) m) :
    (VkabQcsgCellArrayAt cPtr ((vkabFastBuildCells solA solB op wits).take (ci + 1)) ⋆ Rest) m := by
  let cellsAll := vkabFastBuildCells solA solB op wits
  let wc := wits[ci]'hcLt
  let iA := if wc.isUnbounded = 1 then 0 else vkabClassifyPointCsg solA wc.wit
  let iB := if wc.isUnbounded = 1 then 0 else vkabClassifyPointCsg solB wc.wit
  let keptN := if wc.isUnbounded = 1 then 0 else vkabBoolOpBit op iA iB
  have hCLen : cellsAll.length = wits.length := by simp [cellsAll, vkabFastBuildCells]
  have hTake : cellsAll.take (ci + 1) = cellsAll.take ci ++ [cellsAll[ci]'(by omega)] :=
    List.take_succ_eq_append_getElem (by omega)
  change (VkabQcsgCellArrayAt cPtr (cellsAll.take (ci + 1)) ⋆ Rest) m
  rw [hTake, vkab_qcsgCellArrayAt_append, List.length_take_of_le (by omega)]
  simp only [VkabQcsgCellArrayAt]
  have hElem : cellsAll[ci]'(by omega) =
      { cellId := wc.cellId, inA := iA, inB := iB, kept := keptN
        isUnbounded := wc.isUnbounded, compId := wc.compId, flags := 1, pad := 0 } := by
    simp only [cellsAll, vkabFastBuildCells, List.getElem_map]; rfl
  rw [hElem]; subst hWidEq
  obtain ⟨m1, m2, hu, hdj, hA, hR2⟩ :=
    sep_iff.mp (fperm% hm : (array64 (cPtr + BitVec.ofNat 64 (64 * ci)) _ ⋆ _) m)
  have hA2 : iA < 2 ^ 64 := by
    dsimp [iA]; split; omega; have := vkab_classifyPointCsg_le2 solA wc.wit; omega
  have hB2 : iB < 2 ^ 64 := by
    dsimp [iB]; split; omega; have := vkab_classifyPointCsg_le2 solB wc.wit; omega
  have hKL : keptN < 2 ^ 64 := by
    dsimp [keptN]; split; omega; have := vkab_boolOpBit_le1 op iA iB; omega
  have hCellAt : (VkabQcsgCellAt (cPtr + BitVec.ofNat 64 (64 * ci))
      { cellId := wc.cellId, inA := iA, inB := iB, kept := keptN
        isUnbounded := wc.isUnbounded, compId := wc.compId, flags := 1, pad := 0 } ⋆
      (VkabQcsgCellArrayAt cPtr (cellsAll.take ci) ⋆ Rest)) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdj,
      ⟨hRng.1, hA2, hB2, hKL, hRng.2.1, hRng.2.2, by dsimp; omega, by dsimp; omega, hA⟩, hR2⟩
  fperm hCellAt

/-! ## 2. Function `16`: `brep_vkab_fast_build_cells_and_walls_wp` -/

private theorem vkab_fast_store8_all {p : BitVec 64} {P : Mem 64 → Prop} {mR m : Mem 64}
    (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64)
    (hm : (VkabWord64Slots p 8 ⋆ (P ⋆ Eq mR)) m) :
    let m1 := storeMem m i64 p v0; let m2 := storeMem m1 i64 (p + 8#64) v1
    let m3 := storeMem m2 i64 (p + 16#64) v2; let m4 := storeMem m3 i64 (p + 24#64) v3
    let m5 := storeMem m4 i64 (p + 32#64) v4; let m6 := storeMem m5 i64 (p + 40#64) v5
    let m7 := storeMem m6 i64 (p + 48#64) v6; let m8 := storeMem m7 i64 (p + 56#64) v7
    (storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
     storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
     storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64)) ∧
    ((∃ Q5, (Q5 ⋆ Eq mR) m5) ∧ (∃ Q7, (Q7 ⋆ Eq mR) m7) ∧
     (array64 p [v0, v1, v2, v3, v4, v5, v6, v7] ⋆ (P ⋆ Eq mR)) m8) := by
  rw [vkab_word64Slots_split8_eq p] at hm
  obtain ⟨s0, h1⟩ := vkab_word64Slots_one_store v0 (fperm% hm : (VkabWord64Slots p 1 ⋆ _) m)
  obtain ⟨s1, h2⟩ := vkab_word64Slots_one_store v1
    (fperm% h1 : (VkabWord64Slots (p + 8#64) 1 ⋆ _) _)
  obtain ⟨s2, h3⟩ := vkab_word64Slots_one_store v2
    (fperm% h2 : (VkabWord64Slots (p + 16#64) 1 ⋆ _) _)
  obtain ⟨s3, h4⟩ := vkab_word64Slots_one_store v3
    (fperm% h3 : (VkabWord64Slots (p + 24#64) 1 ⋆ _) _)
  obtain ⟨s4, h5⟩ := vkab_word64Slots_one_store v4
    (fperm% h4 : (VkabWord64Slots (p + 32#64) 1 ⋆ _) _)
  obtain ⟨s5, h6⟩ := vkab_word64Slots_one_store v5
    (fperm% h5 : (VkabWord64Slots (p + 40#64) 1 ⋆ _) _)
  obtain ⟨s6, h7⟩ := vkab_word64Slots_one_store v6
    (fperm% h6 : (VkabWord64Slots (p + 48#64) 1 ⋆ _) _)
  obtain ⟨s7, h8⟩ := vkab_word64Slots_one_store v7
    (fperm% h7 : (VkabWord64Slots (p + 56#64) 1 ⋆ _) _)
  refine ⟨⟨s0, s1, s2, s3, s4, s5, s6, s7⟩,
    ⟨_, by fperm h5⟩, ⟨_, by fperm h7⟩, ?_⟩
  have hArr := vkab_array64_8_of_cells (fperm% h8 :
    (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ cell64 (p + 16#64) v2 ⋆ cell64 (p + 24#64) v3 ⋆
     cell64 (p + 32#64) v4 ⋆ cell64 (p + 40#64) v5 ⋆ cell64 (p + 48#64) v6 ⋆
     cell64 (p + 56#64) v7 ⋆ (P ⋆ Eq mR)) _)
  fperm hArr

private theorem vkab_fast_store6_split {p : BitVec 64} {P : Mem 64 → Prop} {mR m : Mem 64}
    (v0 v1 v2 v3 v4 v5 : BitVec 64)
    (hm : (VkabWord64Slots p 8 ⋆ (P ⋆ Eq mR)) m) :
    let m1 := storeMem m i64 p v0; let m2 := storeMem m1 i64 (p + 8#64) v1
    let m3 := storeMem m2 i64 (p + 16#64) v2; let m4 := storeMem m3 i64 (p + 24#64) v3
    let m5 := storeMem m4 i64 (p + 32#64) v4; let m6 := storeMem m5 i64 (p + 40#64) v5
    (storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
     storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64)) ∧
    (∃ Q5, (Q5 ⋆ Eq mR) m5) ∧
    (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ cell64 (p + 16#64) v2 ⋆ cell64 (p + 24#64) v3 ⋆
     cell64 (p + 32#64) v4 ⋆ cell64 (p + 40#64) v5 ⋆
     VkabWord64Slots (p + 48#64) 1 ⋆ VkabWord64Slots (p + 56#64) 1 ⋆ (P ⋆ Eq mR)) m6 := by
  rw [vkab_word64Slots_split8_eq p] at hm
  obtain ⟨s0, h1⟩ := vkab_word64Slots_one_store v0 (fperm% hm : (VkabWord64Slots p 1 ⋆ _) m)
  obtain ⟨s1, h2⟩ := vkab_word64Slots_one_store v1
    (fperm% h1 : (VkabWord64Slots (p + 8#64) 1 ⋆ _) _)
  obtain ⟨s2, h3⟩ := vkab_word64Slots_one_store v2
    (fperm% h2 : (VkabWord64Slots (p + 16#64) 1 ⋆ _) _)
  obtain ⟨s3, h4⟩ := vkab_word64Slots_one_store v3
    (fperm% h3 : (VkabWord64Slots (p + 24#64) 1 ⋆ _) _)
  obtain ⟨s4, h5⟩ := vkab_word64Slots_one_store v4
    (fperm% h4 : (VkabWord64Slots (p + 32#64) 1 ⋆ _) _)
  obtain ⟨s5, h6⟩ := vkab_word64Slots_one_store v5
    (fperm% h5 : (VkabWord64Slots (p + 40#64) 1 ⋆ _) _)
  exact ⟨⟨s0, s1, s2, s3, s4, s5⟩, ⟨_, by fperm h5⟩, by fperm h6⟩

private theorem vkab_fast_store2_tail {p : BitVec 64} {v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64}
    {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ cell64 (p + 16#64) v2 ⋆
      cell64 (p + 24#64) v3 ⋆ cell64 (p + 32#64) v4 ⋆ cell64 (p + 40#64) v5 ⋆
      VkabWord64Slots (p + 48#64) 1 ⋆ VkabWord64Slots (p + 56#64) 1 ⋆ P) m) :
    let m1 := storeMem m i64 (p + 48#64) v6; let m2 := storeMem m1 i64 (p + 56#64) v7
    storeOk m i64 (p + 48#64) ∧ storeOk m1 i64 (p + 56#64) ∧
    (array64 p [v0, v1, v2, v3, v4, v5, v6, v7] ⋆ P) m2 := by
  obtain ⟨s6, h1⟩ := vkab_word64Slots_one_store v6
    (fperm% hm : (VkabWord64Slots (p + 48#64) 1 ⋆ _) m)
  obtain ⟨s7, h2⟩ := vkab_word64Slots_one_store v7
    (fperm% h1 : (VkabWord64Slots (p + 56#64) 1 ⋆ _) _)
  exact ⟨s6, s7, vkab_array64_8_of_cells (fperm% h2 :
    (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ cell64 (p + 16#64) v2 ⋆ cell64 (p + 24#64) v3 ⋆
     cell64 (p + 32#64) v4 ⋆ cell64 (p + 40#64) v5 ⋆ cell64 (p + 48#64) v6 ⋆
     cell64 (p + 56#64) v7 ⋆ P) _)⟩

private theorem vkab_fast_finish_ok {outPtr cPtr poPtr bfPtr scrPtr : BitVec 64}
    {solA solB : VkabSolidDescModel} {wits : List VkabCellWitnessModel}
    {patches : List VkabPatchInModel} {op cCap pCap bCap scrCap : Nat}
    {outN canc : BitVec 64} {R : Mem 64 → Prop} {m2 mR : Mem 64}
    (hRm : R mR)
    (hOutEq : outN.toNat =
      (vkabFastExtractBnd (vkabFastBuildCells solA solB op wits) patches).length)
    (hSumEq : outN.toNat + canc.toNat = patches.length)
    (hFits : wits.length ≤ cCap ∧ patches.length ≤ pCap ∧ patches.length ≤ bCap)
    (hMem2 :
      let cellsAll := vkabFastBuildCells solA solB op wits
      (VkabQcsgCellArrayAt cPtr cellsAll ⋆
       VkabQcsgPatchArrayAt poPtr (patches.map (vkabFastUpdatePatch cellsAll)) ⋆
       VkabWord64Slots (poPtr + BitVec.ofNat 64 (64 * patches.length)) 0 ⋆
       VkabQcsgOutFaceArrayAt bfPtr (vkabFastExtractBnd cellsAll patches) ⋆
       VkabWord64Slots (bfPtr + BitVec.ofNat 64 (64 * outN.toNat))
         (8 * (patches.length - outN.toNat)) ⋆
       (cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 cCap) ⋆
        cell64 (outPtr + 16#64) poPtr ⋆ cell64 (outPtr + 24#64) (BitVec.ofNat 64 pCap) ⋆
        cell64 (outPtr + 32#64) bfPtr ⋆ cell64 (outPtr + 40#64) (BitVec.ofNat 64 bCap) ⋆
        VkabWord64Slots (outPtr + 48#64) 2) ⋆ VkabWord64Slots scrPtr scrCap ⋆ Eq mR) m2) :
    let mF1 := storeMem m2 i64 (outPtr + 48#64) outN
    let mF2 := storeMem mF1 i64 (outPtr + 56#64) canc
    storeOk m2 i64 (outPtr + 48#64) ∧ storeOk mF1 i64 (outPtr + 56#64) ∧
    VkabFastBuildPost 1#64 outPtr cPtr poPtr bfPtr solA solB wits patches op
      cCap pCap bCap mF2 := by
  have hOutSplit : VkabWord64Slots (outPtr + 48#64) 2 =
      (VkabWord64Slots (outPtr + 48#64) 1 ⋆ VkabWord64Slots (outPtr + 56#64) 1) := by
    have := vkab_word64Slots_append (outPtr + 48#64) 1 1
    rw [BitVec.add_assoc, show (48#64 : BitVec 64) + 8#64 = 56#64 from rfl] at this; exact this
  dsimp only at hMem2
  rw [hOutSplit] at hMem2
  obtain ⟨stBnd, hmF1⟩ := vkab_word64Slots_one_store outN
    (fperm% hMem2 : (VkabWord64Slots (outPtr + 48#64) 1 ⋆ _) m2)
  obtain ⟨stCnc, hmF2⟩ := vkab_word64Slots_one_store canc
    (fperm% hmF1 : (VkabWord64Slots (outPtr + 56#64) 1 ⋆ _) _)
  refine ⟨stBnd, stCnc, fun _ => ?_, fun _ => by omega⟩
  have hOutBv := vkab_bv64_eq_ofNat hOutEq
  have hCncBv : canc = BitVec.ofNat 64
      (patches.length -
        (vkabFastExtractBnd (vkabFastBuildCells solA solB op wits) patches).length) :=
    vkab_bv64_eq_ofNat (by omega)
  let Rfin := VkabWord64Slots (poPtr + BitVec.ofNat 64 (64 * patches.length)) 0 ⋆
    VkabWord64Slots (bfPtr + BitVec.ofNat 64 (64 * outN.toNat))
      (8 * (patches.length - outN.toNat)) ⋆
    cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 cCap) ⋆
    cell64 (outPtr + 16#64) poPtr ⋆ cell64 (outPtr + 24#64) (BitVec.ofNat 64 pCap) ⋆
    cell64 (outPtr + 32#64) bfPtr ⋆ cell64 (outPtr + 40#64) (BitVec.ofNat 64 bCap) ⋆
    VkabWord64Slots scrPtr scrCap ⋆ R
  have hFin := vkab_thaw_eq hRm (fperm% hmF2 :
    ((cell64 (outPtr + 48#64) outN ⋆ cell64 (outPtr + 56#64) canc ⋆
      VkabQcsgCellArrayAt cPtr (vkabFastBuildCells solA solB op wits) ⋆
      VkabQcsgPatchArrayAt poPtr
        (patches.map (vkabFastUpdatePatch (vkabFastBuildCells solA solB op wits))) ⋆
      VkabQcsgOutFaceArrayAt bfPtr
        (vkabFastExtractBnd (vkabFastBuildCells solA solB op wits) patches) ⋆
      (VkabWord64Slots (poPtr + BitVec.ofNat 64 (64 * patches.length)) 0 ⋆
       VkabWord64Slots (bfPtr + BitVec.ofNat 64 (64 * outN.toNat))
         (8 * (patches.length - outN.toNat)) ⋆
       cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 cCap) ⋆
       cell64 (outPtr + 16#64) poPtr ⋆ cell64 (outPtr + 24#64) (BitVec.ofNat 64 pCap) ⋆
       cell64 (outPtr + 32#64) bfPtr ⋆ cell64 (outPtr + 40#64) (BitVec.ofNat 64 bCap) ⋆
       VkabWord64Slots scrPtr scrCap)) ⋆ Eq mR) _)
  exact ⟨Rfin, by rw [← hOutBv, ← hCncBv]; fperm hFin⟩

private theorem vkab_fast_next64 (p : BitVec 64) (i : Nat) :
    p + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 (8 * 8) =
      p + BitVec.ofNat 64 (64 * (i + 1)) := by
  rw [BitVec.add_assoc]; congr 1; wnf_omega

private theorem vkab_fast_boolop_eq {op iA iB : Nat}
    (hOp : op < 2 ^ 64) (hA : iA ≤ 1) (hB : iB ≤ 1) :
    (BitVec.ofNat 64 op = 0#64 →
      (BitVec.ofNat 64 iA = 1#64 → BitVec.ofNat 64 (vkabBoolOpBit op iA iB) = 1#64) ∧
      (BitVec.ofNat 64 iB = 1#64 → BitVec.ofNat 64 (vkabBoolOpBit op iA iB) = 1#64) ∧
      (BitVec.ofNat 64 iA ≠ 1#64 → BitVec.ofNat 64 iB ≠ 1#64 →
        BitVec.ofNat 64 (vkabBoolOpBit op iA iB) = 0#64)) ∧
    (BitVec.ofNat 64 op = 1#64 →
      (BitVec.ofNat 64 iA = 1#64 → BitVec.ofNat 64 iB = 1#64 →
        BitVec.ofNat 64 (vkabBoolOpBit op iA iB) = 1#64) ∧
      (BitVec.ofNat 64 iB ≠ 1#64 → BitVec.ofNat 64 (vkabBoolOpBit op iA iB) = 0#64) ∧
      (BitVec.ofNat 64 iA ≠ 1#64 → BitVec.ofNat 64 (vkabBoolOpBit op iA iB) = 0#64)) ∧
    (op ≤ 2 → BitVec.ofNat 64 op ≠ 0#64 → BitVec.ofNat 64 op ≠ 1#64 →
      (BitVec.ofNat 64 iA = 1#64 → BitVec.ofNat 64 iB = 0#64 →
        BitVec.ofNat 64 (vkabBoolOpBit op iA iB) = 1#64) ∧
      (BitVec.ofNat 64 iB ≠ 0#64 → BitVec.ofNat 64 (vkabBoolOpBit op iA iB) = 0#64) ∧
      (BitVec.ofNat 64 iA ≠ 1#64 → BitVec.ofNat 64 (vkabBoolOpBit op iA iB) = 0#64)) := by
  have hEq : ∀ n k : Nat, n < 2 ^ 64 → k < 2 ^ 64 →
      (BitVec.ofNat 64 n = BitVec.ofNat 64 k ↔ n = k) := fun n k hn hk =>
    ⟨fun h => by have := congrArg BitVec.toNat h
                 rwa [vkab_bv64_ofNat_toNat hn, vkab_bv64_ofNat_toNat hk] at this,
     fun h => by rw [h]⟩
  have hA64 : iA < 2 ^ 64 := by omega
  have hB64 : iB < 2 ^ 64 := by omega
  refine ⟨fun hO => ?_, fun hO => ?_, fun hO2 hN0 hN1 => ?_⟩
  · have h0 : op = 0 := (hEq op 0 hOp (by decide)).mp hO
    refine ⟨fun ha => ?_, fun hb => ?_, fun ha hb => ?_⟩
    · have := (hEq iA 1 hA64 (by decide)).mp ha; simp [vkabBoolOpBit, h0, this]
    · have := (hEq iB 1 hB64 (by decide)).mp hb; simp [vkabBoolOpBit, h0, this]
    · have h1 : iA ≠ 1 := fun h => ha ((hEq iA 1 hA64 (by decide)).mpr h)
      have h2 : iB ≠ 1 := fun h => hb ((hEq iB 1 hB64 (by decide)).mpr h)
      simp [vkabBoolOpBit, h0, h1, h2]
  · have h1 : op = 1 := (hEq op 1 hOp (by decide)).mp hO
    refine ⟨fun ha hb => ?_, fun hb => ?_, fun ha => ?_⟩
    · have h1a := (hEq iA 1 hA64 (by decide)).mp ha
      have h1b := (hEq iB 1 hB64 (by decide)).mp hb
      simp [vkabBoolOpBit, h1, h1a, h1b]
    · have h1b : iB ≠ 1 := fun h => hb ((hEq iB 1 hB64 (by decide)).mpr h)
      simp [vkabBoolOpBit, h1, h1b]
    · have h1a : iA ≠ 1 := fun h => ha ((hEq iA 1 hA64 (by decide)).mpr h)
      simp [vkabBoolOpBit, h1, h1a]
  · have h2 : op = 2 := by
      have h0 : op ≠ 0 := fun h => hN0 ((hEq op 0 hOp (by decide)).mpr h)
      have h1 : op ≠ 1 := fun h => hN1 ((hEq op 1 hOp (by decide)).mpr h); omega
    refine ⟨fun ha hb => ?_, fun hb => ?_, fun ha => ?_⟩
    · have h1a := (hEq iA 1 hA64 (by decide)).mp ha
      have h0b := (hEq iB 0 hB64 (by decide)).mp hb
      simp [vkabBoolOpBit, h2, h1a, h0b]
    · have h0b : iB ≠ 0 := fun h => hb ((hEq iB 0 hB64 (by decide)).mpr h)
      simp [vkabBoolOpBit, h2, h0b]
    · have h1a : iA ≠ 1 := fun h => ha ((hEq iA 1 hA64 (by decide)).mpr h)
      simp [vkabBoolOpBit, h2, h1a]

private theorem vkab_fast_patch_step_info {cPtr : BitVec 64} {solA solB : VkabSolidDescModel}
    {op : Nat} {wits : List VkabCellWitnessModel} {patches : List VkabPatchInModel}
    {f : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hfLt : f.toNat < patches.length)
    (hCp64 : (patches[f.toNat]'hfLt).cellPos < 2 ^ 64)
    (hCn64 : (patches[f.toNat]'hfLt).cellNeg < 2 ^ 64)
    (hCpLt : (patches[f.toNat]'hfLt).cellPos < wits.length)
    (hCnLt : (patches[f.toNat]'hfLt).cellNeg < wits.length)
    (hm : (VkabQcsgCellArrayAt cPtr (vkabFastBuildCells solA solB op wits) ⋆ P) m) :
    let cellsAll := vkabFastBuildCells solA solB op wits
    let pf := patches[f.toNat]'hfLt
    let hCL : cellsAll.length = wits.length := by simp [cellsAll, vkabFastBuildCells]
    loadVal m i64 (cPtr + BitVec.ofNat 64 pf.cellPos * 64#64 + 24#64) =
      some (BitVec.ofNat 64 (cellsAll[pf.cellPos]'(by rw [hCL]; exact hCpLt)).kept) ∧
    loadVal m i64 (cPtr + BitVec.ofNat 64 pf.cellNeg * 64#64 + 24#64) =
      some (BitVec.ofNat 64 (cellsAll[pf.cellNeg]'(by rw [hCL]; exact hCnLt)).kept) ∧
    (cellsAll[pf.cellPos]'(by rw [hCL]; exact hCpLt)).kept ≤ 1 ∧
    (cellsAll[pf.cellNeg]'(by rw [hCL]; exact hCnLt)).kept ≤ 1 ∧
    (cellsAll.getD pf.cellPos default).kept =
      (cellsAll[pf.cellPos]'(by rw [hCL]; exact hCpLt)).kept ∧
    (cellsAll.getD pf.cellNeg default).kept =
      (cellsAll[pf.cellNeg]'(by rw [hCL]; exact hCnLt)).kept := by
  have hCL : (vkabFastBuildCells solA solB op wits).length = wits.length := by
    simp [vkabFastBuildCells]
  let pf := patches[f.toNat]'hfLt
  have hCpOff : cPtr + BitVec.ofNat 64 pf.cellPos * 64#64 =
      cPtr + BitVec.ofNat 64 (64 * pf.cellPos) := by
    rw [vkab_bv64_mul_off, vkab_bv64_ofNat_toNat hCp64]
  have hCnOff : cPtr + BitVec.ofNat 64 pf.cellNeg * 64#64 =
      cPtr + BitVec.ofNat 64 (64 * pf.cellNeg) := by
    rw [vkab_bv64_mul_off, vkab_bv64_ofNat_toNat hCn64]
  have lKp := vkab_qcsgCellArrayAt_load_kept (by rw [hCL]; exact hCpLt) hm
  have lKn := vkab_qcsgCellArrayAt_load_kept (by rw [hCL]; exact hCnLt) hm
  rw [← hCpOff] at lKp; rw [← hCnOff] at lKn
  have hKp1 : ((vkabFastBuildCells solA solB op wits)[pf.cellPos]'(by rw [hCL]; exact hCpLt)).kept ≤
      1 := by
    simp only [vkabFastBuildCells, List.getElem_map]
    split <;> first | omega | exact vkab_boolOpBit_le1 _ _ _
  have hKn1 : ((vkabFastBuildCells solA solB op wits)[pf.cellNeg]'(by rw [hCL]; exact hCnLt)).kept ≤
      1 := by
    simp only [vkabFastBuildCells, List.getElem_map]
    split <;> first | omega | exact vkab_boolOpBit_le1 _ _ _
  exact ⟨lKp, lKn, hKp1, hKn1,
    vkab_fast_cells_getD_kept (by rw [hCL]; exact hCpLt),
    vkab_fast_cells_getD_kept (by rw [hCL]; exact hCnLt)⟩

private theorem vkab_fast_unpack_mem {outPtr cPtr poPtr bfPtr scrPtr : BitVec 64}
    {wits : List VkabCellWitnessModel} {patches : List VkabPatchInModel}
    {cCap pCap bCap scrCap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hMem : (VkabFastOutRegion outPtr cPtr poPtr bfPtr cCap pCap bCap wits.length patches.length ⋆
      VkabWord64Slots scrPtr scrCap ⋆ R) m) :
    ∃ mR : Mem 64, R mR ∧ cCap < 2 ^ 64 ∧ pCap < 2 ^ 64 ∧ bCap < 2 ^ 64 ∧
      cPtr ≠ 0#64 ∧ poPtr ≠ 0#64 ∧ bfPtr ≠ 0#64 ∧
      (∀ k, k < wits.length →
        cPtr + BitVec.ofNat 64 (64 * k) + 8#64 ≠ 0#64 ∧
        cPtr + BitVec.ofNat 64 (64 * k) + 16#64 ≠ 0#64) ∧
      (cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 cCap) ⋆
       cell64 (outPtr + 16#64) poPtr ⋆ cell64 (outPtr + 24#64) (BitVec.ofNat 64 pCap) ⋆
       cell64 (outPtr + 32#64) bfPtr ⋆ cell64 (outPtr + 40#64) (BitVec.ofNat 64 bCap) ⋆
       VkabWord64Slots (outPtr + 48#64) 2 ⋆
       (if wits.length ≤ cCap ∧ patches.length ≤ pCap ∧ patches.length ≤ bCap then
          VkabWord64Slots cPtr (8 * wits.length) ⋆ VkabWord64Slots poPtr (8 * patches.length) ⋆
          VkabWord64Slots bfPtr (8 * patches.length)
        else emp) ⋆ VkabWord64Slots scrPtr scrCap ⋆ Eq mR) m := by
  obtain ⟨mWork, mR, huR, hdjR, hWork, hRm⟩ := sep_iff.mp hMem
  obtain ⟨mOut, mScr, hu0, hdj0, ⟨hcC64, hpC64, hbC64, hcNe, hpoNe, hbfNe, hCellPtrNe, hOutM⟩,
    hScrM⟩ := sep_iff.mp hWork
  have h1 := sep_iff.mpr ⟨mWork, mR, huR, hdjR,
    sep_iff.mpr ⟨mOut, mScr, hu0, hdj0, hOutM, hScrM⟩, rfl⟩
  exact ⟨mR, hRm, hcC64, hpC64, hbC64, hcNe, hpoNe, hbfNe, hCellPtrNe, by fperm h1⟩

private theorem vkab_fast_out_loads {outPtr cPtr poPtr bfPtr : BitVec 64}
    {cCap pCap bCap : Nat} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 cCap) ⋆
      cell64 (outPtr + 16#64) poPtr ⋆ cell64 (outPtr + 24#64) (BitVec.ofNat 64 pCap) ⋆
      cell64 (outPtr + 32#64) bfPtr ⋆ cell64 (outPtr + 40#64) (BitVec.ofNat 64 bCap) ⋆ P) m) :
    loadVal m i64 outPtr = some cPtr ∧
    loadVal m i64 (outPtr + 8#64) = some (BitVec.ofNat 64 cCap) ∧
    loadVal m i64 (outPtr + 16#64) = some poPtr ∧
    loadVal m i64 (outPtr + 24#64) = some (BitVec.ofNat 64 pCap) ∧
    loadVal m i64 (outPtr + 32#64) = some bfPtr ∧
    loadVal m i64 (outPtr + 40#64) = some (BitVec.ofNat 64 bCap) :=
  ⟨loadVal_cell64 (fperm% hm), loadVal_cell64 (fperm% hm), loadVal_cell64 (fperm% hm),
   loadVal_cell64 (fperm% hm), loadVal_cell64 (fperm% hm), loadVal_cell64 (fperm% hm)⟩

private theorem vkab_fast_cls_le1 {sol : VkabSolidDescModel} {pt : VkabPt3Model}
    (hNe2 : BitVec.ofNat 64 (vkabClassifyPointCsg sol pt) ≠ 2#64) :
    vkabClassifyPointCsg sol pt ≤ 1 := by
  have := vkab_classifyPointCsg_le2 sol pt
  have : vkabClassifyPointCsg sol pt ≠ 2 := fun h => hNe2 (by rw [h]); omega

/-- 16. `brep_vkab_fast_build_cells_and_walls`: Fast-Path 3-cell complex & wall canceller. -/
public theorem vkab_fast_build_cells_and_walls_wp (Γ : Env)
    (hCls : Γ.Has "brep_vkab_classify_point_csg" vkabClassifyPointCsgSpec) :
    ∀ xs m Q X, vkabFastBuildCellsAndWallsSpec xs m Q X →
      Func.wp Γ brep_vkab_fast_build_cells_and_walls.body xs m Q X := by
  dsimp [brep_vkab_fast_build_cells_and_walls, vkabFastBuildCellsAndWallsSpec]
  rintro ⟨inpPtr, outPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ | ⟨hInNe, hOutNe, solA, solB, wits, patches, scrPtr, cPtr, poPtr, bfPtr,
      scrCap, op, nSurfsAll, cCap, pCap, bCap, R, _hInM, hInR, hMem, hQ⟩)
  · rcases hNull with rfl | rfl <;>
      (unfold Func.wp brep_vkab_fast_build_cells_and_walls_body; sym => fsteps_nogrp)
  dsimp only at hInNe hOutNe
  have hHold : VkabHold (∀ (rc : BitVec 64) (m' : Mem 64),
      (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64 ∨ rc = 6#64) →
      VkabFastBuildPost rc outPtr cPtr poPtr bfPtr solA solB wits patches op cCap pCap bCap m' →
      Q (rc, ()) m') := ⟨hQ⟩
  clear hQ
  have hF3 : VkabHold (∀ m', Q (3#64, ()) m') :=
    ⟨fun m' => hHold.val 3#64 m' (Or.inr (Or.inl rfl)) (vkab_fast_post_fail (by decide))⟩
  have hF5 : VkabHold (∀ m', Q (5#64, ()) m') :=
    ⟨fun m' => hHold.val 5#64 m' (Or.inr (Or.inr (Or.inl rfl))) (vkab_fast_post_fail (by decide))⟩
  have hF6 : VkabHold (∀ m', Q (6#64, ()) m') :=
    ⟨fun m' => hHold.val 6#64 m' (Or.inr (Or.inr (Or.inr rfl))) (vkab_fast_post_fail (by decide))⟩
  obtain ⟨mR, hRm, hcC64, hpC64, hbC64, hcNe, hpoNe, hbfNe, hCellPtrNe, hMem0⟩ :=
    vkab_fast_unpack_mem hMem
  rcases hInR mR hRm with ⟨aPtr, bPtr, wPtr, pPtr, haNe, hbNe, hwNe, hpNe, hscrNe,
    hW57, hP57, hSC64, hOp64, hNS64, laP, lbP, lwP, lnc, lpP, lnp, lscrP, lscrC, lop, lns,
    hSolA, hSolB, hWits, hPats⟩
  clear _hInM hInR
  unfold Func.wp brep_vkab_fast_build_cells_and_walls_body
  have hL0 := fun {a v} (hl : loadVal mR i64 a = some v) => vkab_load64_of_eq (fperm% hMem0) hl
  fsteps_straight; fguard => _ _; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 (hL0 lnc); fsteps_straight; apply vkab_wp_load64 (hL0 lnp)
  fsteps_straight; apply vkab_wp_load64 (hL0 lop); fsteps_straight
  fguard => _ hOpLe; · exact hF3.val m
  fsteps_straight; fguard => _ hNcGe; · exact hF3.val m
  fsteps_straight; fguard => _ hNcLe; · exact hF3.val m
  fsteps_straight; fguard => _ _; · exact hF3.val m
  fsteps_straight; fguard => _ hNpLe; · exact hF3.val m
  fsteps_straight; apply vkab_wp_load64 (hL0 lns); fsteps_straight; fguard => _ _; · exact hF3.val m
  fsteps_straight; apply vkab_wp_load64 (hL0 lns); fsteps_straight; fguard => _ _; · exact hF3.val m
  rw [vkab_bv64_ofNat_toNat hOp64] at hOpLe
  rw [vkab_bv64_ofNat_toNat (by omega : wits.length < 2 ^ 64)] at hNcGe hNcLe
  rw [vkab_bv64_ofNat_toNat (by omega : patches.length < 2 ^ 64)] at hNpLe
  obtain ⟨lOutC, lCC, lOutPo, lPC, lOutBf, lBC⟩ := vkab_fast_out_loads (fperm% hMem0)
  fsteps_straight; apply vkab_wp_load64 (hL0 laP); fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 (hL0 lbP); fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 (hL0 lwP); fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 (hL0 lpP); fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 (hL0 lscrP); fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lOutC; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lOutPo; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lOutBf; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lCC; fsteps_straight; fguard => _ hCcGe; · exact hF5.val m
  fsteps_straight; apply vkab_wp_load64 lPC; fsteps_straight; fguard => _ hPcGe; · exact hF5.val m
  fsteps_straight; apply vkab_wp_load64 lBC; fsteps_straight; fguard => _ hBcGe; · exact hF5.val m
  rw [vkab_bv64_ofNat_toNat hcC64, vkab_bv64_ofNat_toNat (by omega : wits.length < 2 ^ 64)] at hCcGe
  rw [vkab_bv64_ofNat_toNat hpC64,
      vkab_bv64_ofNat_toNat (by omega : patches.length < 2 ^ 64)] at hPcGe
  rw [vkab_bv64_ofNat_toNat hbC64,
      vkab_bv64_ofNat_toNat (by omega : patches.length < 2 ^ 64)] at hBcGe
  have hFits : wits.length ≤ cCap ∧ patches.length ≤ pCap ∧ patches.length ≤ bCap :=
    ⟨hCcGe, hPcGe, hBcGe⟩
  simp only [hFits.1, hFits.2.1, hFits.2.2, and_self, ↓reduceIte] at hMem0; clear hCcGe hPcGe hBcGe
  fsteps_straight; apply vkab_wp_load64 (hL0 lwP); fsteps_straight; apply vkab_wp_load64 lOutC
  fsteps_straight; clear hL0
  let cellsAll := vkabFastBuildCells solA solB op wits
  let RestHdr := cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 cCap) ⋆
    cell64 (outPtr + 16#64) poPtr ⋆ cell64 (outPtr + 24#64) (BitVec.ofNat 64 pCap) ⋆
    cell64 (outPtr + 32#64) bfPtr ⋆ cell64 (outPtr + 40#64) (BitVec.ofNat 64 bCap) ⋆
    VkabWord64Slots (outPtr + 48#64) 2
  let Rest1 := RestHdr ⋆ VkabWord64Slots poPtr (8 * patches.length) ⋆
    VkabWord64Slots bfPtr (8 * patches.length) ⋆ VkabWord64Slots scrPtr scrCap ⋆ Eq mR
  have hCellsLen : cellsAll.length = wits.length := by simp [cellsAll, vkabFastBuildCells]
  floop_inv (inv := fun (c, ()) ml => c.toNat ≤ wits.length ∧
      (VkabQcsgCellArrayAt cPtr (cellsAll.take c.toNat) ⋆
       VkabWord64Slots (cPtr + BitVec.ofNat 64 (64 * c.toNat)) (8 * (wits.length - c.toNat)) ⋆
       Rest1) ml) (μ := fun (c, ()) => wits.length - c.toNat)
  · fjump; refine ⟨Nat.zero_le _, ?_⟩
    have h0N : (0 : BitVec 64).toNat = 0 := rfl
    simp only [h0N, List.take_zero, VkabQcsgCellArrayAt, Nat.mul_zero, BitVec.add_zero,
      Nat.sub_zero]; fperm hMem0
  · rename_i ml ihC hcLe hMemC
    fsteps_straight; fguard => hc hcF
    · rw [vkab_bv64_ofNat_toNat (by omega : wits.length < 2 ^ 64)] at hc
      have hcLt : c.toNat < wits.length := hc
      have hc1 : (c + 1#64).toNat = c.toNat + 1 := vkab_bv64_add1_toNat (by omega)
      let wc := wits[c.toNat]'hcLt
      rcases hWits c.toNat hcLt with ⟨hWitPtNe, hWid64, hUnb64, hCmp64, lWid, lUnb, lCmp, hWitPt⟩
      have hWOff := vkab_bv64_mul_off wPtr c 64; have hCOff := vkab_bv64_mul_off cPtr c 64
      rw [← hWOff] at lWid lUnb lCmp hWitPt hWitPtNe
      fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemC) lWid)
      fsteps_straight; fguard => _ hIdEq; · exact hF6.val ml
      have hWidEq : wc.cellId = c.toNat := by
        have := congrArg BitVec.toNat hIdEq; rwa [vkab_bv64_ofNat_toNat hWid64] at this
      fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemC) lUnb)
      fsteps_straight; fguard => _ hUnbLe; · exact hF6.val ml
      have hUnb1 : wc.isUnbounded ≤ 1 := by
        rw [vkab_bv64_ofNat_toNat hUnb64] at hUnbLe
        have : (1 : BitVec 64).toNat = 1 := rfl; omega
      have hCellSplit : 8 * (wits.length - c.toNat) = 8 + 8 * (wits.length - (c.toNat + 1)) := by
        omega
      rw [hCellSplit, vkab_word64Slots_append, vkab_fast_next64] at hMemC
      let pC := cPtr + BitVec.ofNat 64 (64 * c.toNat)
      let iA := if wc.isUnbounded = 1 then 0 else vkabClassifyPointCsg solA wc.wit
      let iB := if wc.isUnbounded = 1 then 0 else vkabClassifyPointCsg solB wc.wit
      let keptN := if wc.isUnbounded = 1 then 0 else vkabBoolOpBit op iA iB
      have hKeptEq : keptN = vkabBoolOpBit op iA iB := by
        dsimp only [keptN, iA, iB]; split <;> simp [vkabBoolOpBit]
      apply wp_join_group (ts := []) (P := fun () mU => ml = mU)
      · rintro _Ju1 ⟨⟩ _ rfl
        apply wp_join_group (ts := []) (P := fun () mU2 => ml = mU2)
        · rintro _Ju2 ⟨⟩ _ rfl
          apply wp_join_group (ts := [i64, i64])
            (P := fun (inA, inB, ()) mJ =>
              (inA = BitVec.ofNat 64 iA ∧ inB = BitVec.ofNat 64 iB ∧ iA ≤ 1 ∧ iB ≤ 1) ∧
              (VkabWord64Slots pC 8 ⋆ VkabQcsgCellArrayAt cPtr (cellsAll.take c.toNat) ⋆
               VkabWord64Slots (cPtr + BitVec.ofNat 64 (64 * (c.toNat + 1)))
                 (8 * (wits.length - (c.toNat + 1))) ⋆ Rest1) mJ)
          · rintro _J ⟨inA, inB, ⟨⟩⟩ mJ ⟨⟨hinA, hinB, hA1, hB1⟩, hMJ⟩
            subst hinA; subst hinB
            apply wp_join_group (ts := [i64])
              (P := fun (kBv, ()) mK => mJ = mK ∧ kBv = BitVec.ofNat 64 keptN)
            · rintro _Jk ⟨kBv, ⟨⟩⟩ _ ⟨rfl, hkEq⟩
              subst hkEq; dsimp only [pC] at hMJ; rw [← hCOff] at hMJ
              obtain ⟨⟨s0, s1, s2, s3, s4, s5, s6, s7⟩, ⟨_, hm5⟩, _, hm8⟩ :=
                vkab_fast_store8_all c (BitVec.ofNat 64 iA) (BitVec.ofNat 64 iB)
                  (BitVec.ofNat 64 keptN) (BitVec.ofNat 64 wc.isUnbounded)
                  (BitVec.ofNat 64 wc.compId) 1#64 0#64 (fperm% hMJ)
              fsteps_straight; apply vkab_wp_store64 s0; fsteps_straight; apply vkab_wp_store64 s1
              fsteps_straight; apply vkab_wp_store64 s2; fsteps_straight; apply vkab_wp_store64 s3
              fsteps_straight; apply vkab_wp_store64 s4
              fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq hm5 lCmp)
              fsteps_straight; apply vkab_wp_store64 s5
              fsteps_straight; apply vkab_wp_store64_arg s6
              fsteps_straight; apply vkab_wp_store64_arg s7
              dsimp only [Arg.val]; fsteps_straight; fjump
              · rw [show (c + 1).toNat = c.toNat + 1 from hc1]; omega
              · refine ⟨by rw [show (c + 1).toNat = c.toNat + 1 from hc1]; omega, ?_⟩
                rw [show (c + 1).toNat = c.toNat + 1 from hc1]
                have hArr8' := vkab_array64_addr_eq hCOff hm8
                exact fperm% (vkab_fast_cell_step (solA := solA) (solB := solB) (op := op)
                  (hcLt := hcLt) (vkab_bv64_eq_ofNat hWidEq.symm) ⟨hWid64, hUnb64, hCmp64⟩
                  (fperm% hArr8'))
            · intro _Jk _hJk; have hBo := vkab_fast_boolop_eq hOp64 hA1 hB1
              fsteps_straight; fguard => hO0 hO0n
              · fsteps_straight; fguard => hA hAn
                · fsteps_straight; fjump; exact ⟨rfl, by rw [hKeptEq, (hBo.1 hO0).1 hA]; rfl⟩
                · fsteps_straight; fguard => hB hBn
                  · fsteps_straight; fjump; exact ⟨rfl, by rw [hKeptEq, (hBo.1 hO0).2.1 hB]; rfl⟩
                  · fsteps_straight; fjump
                    exact ⟨rfl, by rw [hKeptEq, (hBo.1 hO0).2.2 hAn hBn]; rfl⟩
              · fsteps_straight; fguard => hO1 hO1n
                · fsteps_straight; fguard => hA hAn
                  · fsteps_straight; fguard => hB hBn
                    · fsteps_straight; fjump
                      exact ⟨rfl, by rw [hKeptEq, (hBo.2.1 hO1).1 hA hB]; rfl⟩
                    · fsteps_straight; fjump
                      exact ⟨rfl, by rw [hKeptEq, (hBo.2.1 hO1).2.1 hBn]; rfl⟩
                  · fsteps_straight; fjump
                    exact ⟨rfl, by rw [hKeptEq, (hBo.2.1 hO1).2.2 hAn]; rfl⟩
                · have h2 := hBo.2.2 hOpLe hO0n hO1n; fsteps_straight; fguard => hA hAn
                  · fsteps_straight; fguard => hB hBn
                    · fsteps_straight; fjump; exact ⟨rfl, by rw [hKeptEq, h2.1 hA hB]; rfl⟩
                    · fsteps_straight; fjump; exact ⟨rfl, by rw [hKeptEq, h2.2.1 hBn]; rfl⟩
                  · fsteps_straight; fjump; exact ⟨rfl, by rw [hKeptEq, h2.2.2 hAn]; rfl⟩
          · intro _J _hJ
            fsteps_straight; fguard => hU0 hU0n
            · have hUnb0 : wc.isUnbounded = 0 := by
                have := congrArg BitVec.toNat hU0; rwa [vkab_bv64_ofNat_toNat hUnb64] at this
              have hPtrA : cPtr + c * 64#64 + 8#64 ≠ 0#64 := by
                rw [hCOff]; exact (hCellPtrNe c.toNat hcLt).1
              have hPtrB : cPtr + c * 64#64 + 16#64 ≠ 0#64 := by
                rw [hCOff]; exact (hCellPtrNe c.toNat hcLt).2
              have hMemS8 := vkab_word64Slots_split8_eq pC ▸ hMemC
              fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemS8) laP)
              fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemS8) lscrP)
              fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemS8) lscrC)
              fsteps_straight
              apply vkab_fast_call_cls hCls haNe hWitPtNe hscrNe hPtrA hSC64 hSolA hWitPt
                (by rw [hCOff]; fperm hMemS8)
              · intro rcA mA hDisj; fsteps_straight; fguard => _ hEq1
                · rcases hDisj with rfl | rfl; exact hF3.val mA; exact hF5.val mA
                · rcases hDisj with rfl | rfl <;> exact absurd hEq1 (by decide)
              · intro mA hmA; fsteps_straight; fguard => _ _
                fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hmA) lbP)
                fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hmA) lscrP)
                fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hmA) lscrC)
                fsteps_straight
                apply vkab_fast_call_cls hCls hbNe hWitPtNe hscrNe hPtrB hSC64 hSolB hWitPt
                  (by rw [hCOff]; fperm hmA)
                · intro rcB mB hDisj; fsteps_straight; fguard => _ hEq1
                  · rcases hDisj with rfl | rfl; exact hF3.val mB; exact hF5.val mB
                  · rcases hDisj with rfl | rfl <;> exact absurd hEq1 (by decide)
                · intro mB hmB; fsteps_straight; fguard => _ _; fsteps_straight
                  apply vkab_wp_load64 (loadVal_cell64 (fperm% hmB :
                    (cell64 (cPtr + c * 64#64 + 8#64) _ ⋆ _) mB)); fsteps_straight
                  apply vkab_wp_load64 (loadVal_cell64 (fperm% hmB :
                    (cell64 (cPtr + c * 64#64 + 16#64) _ ⋆ _) mB))
                  fsteps_straight; fguard => _ hAne2; · exact hF3.val mB
                  fsteps_straight; fguard => _ hBne2; · exact hF3.val mB
                  have hA1 := vkab_fast_cls_le1 hAne2; have hB1 := vkab_fast_cls_le1 hBne2
                  have hmB1 := vkab_word64Slots_of_cell64
                    (fperm% hmB : (cell64 (cPtr + c * 64#64 + 8#64) _ ⋆ _) mB)
                  have hmB2 := vkab_word64Slots_of_cell64
                    (fperm% hmB1 : (cell64 (cPtr + c * 64#64 + 16#64) _ ⋆ _) mB)
                  rw [hCOff] at hmB2; fsteps_straight; fjump
                  refine ⟨⟨by simp [iA, hUnb0, wc], by simp [iB, hUnb0, wc],
                    by simp [iA, hUnb0, wc]; exact hA1, by simp [iB, hUnb0, wc]; exact hB1⟩,
                    by rw [vkab_word64Slots_split8_eq pC]; fperm hmB2⟩
            · have hUnb1e : wc.isUnbounded = 1 := by
                have hNe0 : wc.isUnbounded ≠ 0 := fun h => hU0n (by rw [h]); omega
              fsteps_straight; fjump
              exact ⟨⟨by simp [iA, hUnb1e], by simp [iB, hUnb1e],
                by simp [iA, hUnb1e], by simp [iB, hUnb1e]⟩, by fperm hMemC⟩
        · intro _Ju2 _hJu2; fsteps_straight; fguard => _ _
          · fsteps_straight; fguard => _ _
            · exact hF6.val ml
            · fsteps_straight; fjump; rfl
          · fsteps_straight; fjump; rfl
      · intro _Ju1 _hJu1; fsteps_straight; fguard => _ _
        · fsteps_straight; fguard => _ _
          · exact hF6.val ml
          · fsteps_straight; fjump; rfl
        · fsteps_straight; fjump; rfl
    · rw [vkab_bv64_ofNat_toNat (by omega : wits.length < 2 ^ 64)] at hcF
      have hcEq : c.toNat = wits.length := by omega
      rw [hcEq, List.take_of_length_le (by omega), Nat.sub_self, Nat.mul_zero] at hMemC
      simp only [VkabWord64Slots] at hMemC
      fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemC) lpP)
      fsteps_straight; apply vkab_wp_load64
        (loadVal_cell64 (fperm% hMemC : (cell64 (outPtr + 16#64) poPtr ⋆ _) ml))
      fsteps_straight; apply vkab_wp_load64
        (loadVal_cell64 (fperm% hMemC : (cell64 (outPtr + 32#64) bfPtr ⋆ _) ml))
      fsteps_straight
      let patsAll := patches.map (vkabFastUpdatePatch cellsAll)
      floop_inv (inv := fun (outN, canc, f, ()) m2 => f.toNat ≤ patches.length ∧
          outN.toNat = (vkabFastExtractBnd cellsAll (patches.take f.toNat)).length ∧
          outN.toNat + canc.toNat = f.toNat ∧
          (VkabQcsgCellArrayAt cPtr cellsAll ⋆ VkabQcsgPatchArrayAt poPtr (patsAll.take f.toNat) ⋆
           VkabWord64Slots (poPtr + BitVec.ofNat 64 (64 * f.toNat))
             (8 * (patches.length - f.toNat)) ⋆
           VkabQcsgOutFaceArrayAt bfPtr (vkabFastExtractBnd cellsAll (patches.take f.toNat)) ⋆
           VkabWord64Slots (bfPtr + BitVec.ofNat 64 (64 * outN.toNat))
             (8 * (patches.length - outN.toNat)) ⋆
           RestHdr ⋆ VkabWord64Slots scrPtr scrCap ⋆ Eq mR) m2)
        (μ := fun (_, _, f, ()) => patches.length - f.toNat)
      · fjump; have h0N : (0 : BitVec 64).toNat = 0 := rfl
        refine ⟨Nat.zero_le _, by simp [vkabFastExtractBnd, vkabFastExtractBndAux], by omega, ?_⟩
        simp only [h0N, List.take_zero, VkabQcsgPatchArrayAt, VkabQcsgOutFaceArrayAt,
          vkabFastExtractBnd, vkabFastExtractBndAux, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
        fperm hMemC
      · rename_i m2 ihF hfLe hOutEq hSumEq hMem2
        fsteps_straight; fguard => hf hfF
        · rw [vkab_bv64_ofNat_toNat (by omega : patches.length < 2 ^ 64)] at hf
          have hfLt : f.toNat < patches.length := hf
          have hf1 : (f + 1#64).toNat = f.toNat + 1 := vkab_bv64_add1_toNat (by omega)
          let pf := patches[f.toNat]'hfLt
          rcases hPats f.toNat hfLt with ⟨hF64, hS64, hCp64, hCn64, hOsh64, hUv64, hCs64, hCo64,
            lFid, lSid, lCp, lCn, lOsh, lUv, lCs, lCo⟩
          have hPOff := vkab_bv64_mul_off pPtr f 64; have hPoOff := vkab_bv64_mul_off poPtr f 64
          rw [← hPOff] at lFid lSid lCp lCn lOsh lUv lCs lCo
          have hL2 := fun {a v} (hl : loadVal mR i64 a = some v) =>
            vkab_load64_of_eq (fperm% hMem2) hl
          fsteps_straight; apply vkab_wp_load64 (hL2 lCp); fsteps_straight
          apply vkab_wp_load64 (hL2 lCn); fsteps_straight; apply vkab_wp_load64 (hL2 lOsh)
          fsteps_straight; apply vkab_wp_load64 (hL2 lSid); fsteps_straight
          apply vkab_wp_load64 (hL2 lCs); fsteps_straight; apply vkab_wp_load64 (hL2 lCo)
          fsteps_straight; apply vkab_wp_load64 (hL2 lFid)
          fsteps_straight; fguard => _ hFIdE; · exact hF6.val m2
          fsteps_straight; fguard => _ hCpLt; · exact hF6.val m2
          fsteps_straight; fguard => _ hCnLt; · exact hF6.val m2
          fsteps_straight; fguard => _ _; · exact hF6.val m2
          fsteps_straight; fguard => _ _; · exact hF6.val m2
          fsteps_straight; apply vkab_wp_load64 (hL2 lns)
          fsteps_straight; fguard => _ _; · exact hF6.val m2
          fsteps_straight; fguard => _ _; · exact hF6.val m2
          clear hL2
          rw [vkab_bv64_ofNat_toNat hCp64,
              vkab_bv64_ofNat_toNat (by omega : wits.length < 2 ^ 64)] at hCpLt
          rw [vkab_bv64_ofNat_toNat hCn64,
              vkab_bv64_ofNat_toNat (by omega : wits.length < 2 ^ 64)] at hCnLt
          have hFidEq : pf.faceId = f.toNat := by
            have := congrArg BitVec.toNat hFIdE; rwa [vkab_bv64_ofNat_toNat hF64] at this
          apply wp_join_group (ts := []) (P := fun () mP => m2 = mP)
          · rintro _Jp ⟨⟩ _ rfl
            obtain ⟨lKp, lKn, hKp1, hKn1, hKpD, hKnD⟩ :=
              vkab_fast_patch_step_info hfLt hCp64 hCn64 hCpLt hCnLt (fperm% hMem2)
            fsteps_straight; apply vkab_wp_load64 lKp; fsteps_straight; apply vkab_wp_load64 lKn
            have hPoSplit : 8 * (patches.length - f.toNat) =
                8 + 8 * (patches.length - (f.toNat + 1)) := by omega
            rw [hPoSplit, vkab_word64Slots_append, vkab_fast_next64, ← hPoOff] at hMem2
            obtain ⟨⟨sp0, sp1, sp2, sp3, sp4, sp5⟩, ⟨_, hmP5⟩, hmP6⟩ :=
              vkab_fast_store6_split f (BitVec.ofNat 64 pf.surfId) (BitVec.ofNat 64 pf.cellPos)
                (BitVec.ofNat 64 pf.cellNeg) (BitVec.ofNat 64 pf.origShell)
                (BitVec.ofNat 64 pf.uvLoopId) (fperm% hMem2)
            fsteps_straight; apply vkab_wp_store64 sp0; fsteps_straight; apply vkab_wp_store64 sp1
            fsteps_straight; apply vkab_wp_store64 sp2; fsteps_straight; apply vkab_wp_store64 sp3
            fsteps_straight; apply vkab_wp_store64 sp4
            fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq hmP5 lUv)
            fsteps_straight; apply vkab_wp_store64 sp5
            have hStepBnd := vkab_fast_extract_bnd_step cellsAll patches hfLt
            have hRngPf : pf.faceId < 2 ^ 64 ∧ pf.surfId < 2 ^ 64 ∧ pf.cellPos < 2 ^ 64 ∧
                pf.cellNeg < 2 ^ 64 ∧ pf.origShell < 2 ^ 64 ∧ pf.uvLoopId < 2 ^ 64 :=
              ⟨hF64, hS64, hCp64, hCn64, hOsh64, hUv64⟩
            let kpV := (cellsAll.getD pf.cellPos default).kept
            let ori : Int := if kpV = 1 then -1 else 1
            let cIn := if kpV = 1 then pf.cellPos else pf.cellNeg
            let cOut := if kpV = 1 then pf.cellNeg else pf.cellPos
            apply wp_join_group (ts := [i64, i64]) (P := fun (outN', canc', ()) mN =>
                outN'.toNat = (vkabFastExtractBnd cellsAll (patches.take (f.toNat + 1))).length ∧
                outN'.toNat + canc'.toNat = f.toNat + 1 ∧
                (VkabQcsgCellArrayAt cPtr cellsAll ⋆
                 VkabQcsgPatchArrayAt poPtr (patsAll.take (f.toNat + 1)) ⋆
                 VkabWord64Slots (poPtr + BitVec.ofNat 64 (64 * (f.toNat + 1)))
                   (8 * (patches.length - (f.toNat + 1))) ⋆
                 VkabQcsgOutFaceArrayAt bfPtr
                   (vkabFastExtractBnd cellsAll (patches.take (f.toNat + 1))) ⋆
                 VkabWord64Slots (bfPtr + BitVec.ofNat 64 (64 * outN'.toNat))
                   (8 * (patches.length - outN'.toNat)) ⋆
                 RestHdr ⋆ VkabWord64Slots scrPtr scrCap ⋆ Eq mR) mN)
            · rintro _Jn ⟨outN', canc', ⟨⟩⟩ mN ⟨hO', hS', hMN⟩; fsteps_straight; fjump
              · rw [show (f + 1).toNat = f.toNat + 1 from hf1]; omega
              · rw [show (f + 1).toNat = f.toNat + 1 from hf1]; exact ⟨by omega, hO', hS', hMN⟩
            · intro _Jn hJn
              let mP6 := storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m2 i64
                (poPtr + f * 64#64) f) i64 (poPtr + f * 64#64 + 8#64) (BitVec.ofNat 64 pf.surfId))
                i64 (poPtr + f * 64#64 + 16#64) (BitVec.ofNat 64 pf.cellPos))
                i64 (poPtr + f * 64#64 + 24#64) (BitVec.ofNat 64 pf.cellNeg))
                i64 (poPtr + f * 64#64 + 32#64) (BitVec.ofNat 64 pf.origShell))
                i64 (poPtr + f * 64#64 + 40#64) (BitVec.ofNat 64 pf.uvLoopId)
              let CancCond := (cellsAll.getD pf.cellPos default).kept =
                (cellsAll.getD pf.cellNeg default).kept ∨ (pf.coincSense ≠ 0 ∧ pf.coincOwner = 1)
              apply wp_join_group (ts := []) (P := fun () mC => mP6 = mC ∧ CancCond)
              · rintro _Jc ⟨⟩ _ ⟨rfl, hCanc⟩
                obtain ⟨sp6, sp7, hmP8⟩ := vkab_fast_store2_tail (v6 := 0#64) (v7 := 0#64) hmP6
                fsteps_straight; apply vkab_wp_store64_arg sp6
                fsteps_straight; apply vkab_wp_store64_arg sp7
                dsimp only [Arg.val]; fsteps_straight; fjump
                have hcInc := vkab_bv64_add1_toNat (x := canc) (by omega)
                have hBndSame : vkabFastExtractBnd cellsAll (patches.take (f.toNat + 1)) =
                    vkabFastExtractBnd cellsAll (patches.take f.toNat) := by
                  dsimp only [CancCond, pf] at hCanc; dsimp only at hStepBnd
                  simp only [hCanc, ↓reduceIte] at hStepBnd; exact hStepBnd
                refine ⟨by rw [hBndSame]; exact hOutEq,
                  by rw [show (canc + 1).toNat = canc.toNat + 1 from hcInc]; omega, ?_⟩
                rw [hBndSame]
                exact fperm% (vkab_fast_patch_canc_step (hfLt := hfLt)
                  (vkab_bv64_eq_ofNat hFidEq.symm) hRngPf hCanc
                  (fperm% (vkab_array64_addr_eq hPoOff hmP8)))
              · intro _Jc hJc
                fsteps_straight; fguard => hKeq hKne
                · have hEqK : (cellsAll[pf.cellPos]'(by rw [hCellsLen]; exact hCpLt)).kept =
                      (cellsAll[pf.cellNeg]'(by rw [hCellsLen]; exact hCnLt)).kept := by
                    have := congrArg BitVec.toNat hKeq
                    rwa [vkab_bv64_ofNat_toNat (Nat.lt_of_le_of_lt hKp1 (by decide)),
                         vkab_bv64_ofNat_toNat (Nat.lt_of_le_of_lt hKn1 (by decide))] at this
                  fsteps_straight; fjump; exact ⟨rfl, Or.inl (by rw [hKpD, hKnD]; exact hEqK)⟩
                · have hNeK : (cellsAll[pf.cellPos]'(by rw [hCellsLen]; exact hCpLt)).kept ≠
                      (cellsAll[pf.cellNeg]'(by rw [hCellsLen]; exact hCnLt)).kept :=
                    fun h => hKne (by rw [h])
                  apply wp_join_group (ts := []) (P := fun () mK => mP6 = mK ∧ ¬ CancCond)
                  · rintro _Jkp ⟨⟩ _ ⟨rfl, hNotCanc⟩
                    apply wp_join_group (ts := [i64, i64, i64])
                      (P := fun (oriBv, cinBv, coutBv, ()) mK =>
                        mP6 = mK ∧ oriBv = BitVec.ofInt 64 ori ∧
                        cinBv = BitVec.ofNat 64 cIn ∧ coutBv = BitVec.ofNat 64 cOut)
                    · rintro _Jk ⟨oriBv, cinBv, coutBv, ⟨⟩⟩ _ ⟨rfl, hOri, hCin, hCout⟩
                      subst hOri; subst hCin; subst hCout
                      have hBfSplit : 8 * (patches.length - outN.toNat) =
                          8 + 8 * (patches.length - (outN.toNat + 1)) := by omega
                      rw [hBfSplit, vkab_word64Slots_append, vkab_fast_next64] at hmP6
                      obtain ⟨sp6, sp7, hmP8⟩ := vkab_fast_store2_tail
                        (v6 := 1#64) (v7 := BitVec.ofInt 64 ori) hmP6
                      have hBfOff := vkab_bv64_mul_off bfPtr outN 64
                      rw [← hBfOff] at hmP8
                      obtain ⟨⟨sb0, sb1, sb2, sb3, sb4, sb5, sb6, sb7⟩, _, ⟨_, hmB7⟩, hmB8⟩ :=
                        vkab_fast_store8_all outN f (BitVec.ofNat 64 pf.surfId)
                          (BitVec.ofNat 64 pf.origShell) (BitVec.ofNat 64 cIn)
                          (BitVec.ofNat 64 cOut) (BitVec.ofInt 64 ori)
                          (BitVec.ofNat 64 pf.uvLoopId) (fperm% hmP8)
                      fsteps_straight; apply vkab_wp_store64_arg sp6
                      fsteps_straight; apply vkab_wp_store64 sp7; dsimp only [Arg.val]
                      fsteps_straight; apply vkab_wp_store64 sb0; fsteps_straight
                      apply vkab_wp_store64 sb1; fsteps_straight; apply vkab_wp_store64 sb2
                      fsteps_straight; apply vkab_wp_store64 sb3; fsteps_straight
                      apply vkab_wp_store64 sb4; fsteps_straight; apply vkab_wp_store64 sb5
                      fsteps_straight; apply vkab_wp_store64 sb6; fsteps_straight
                      apply vkab_wp_load64 (vkab_load64_of_eq hmB7 lUv)
                      fsteps_straight; apply vkab_wp_store64 sb7; fsteps_straight; fjump
                      have hoInc := vkab_bv64_add1_toNat (x := outN) (by omega)
                      have hBndLen :
                          (vkabFastExtractBnd cellsAll (patches.take (f.toNat + 1))).length =
                          outN.toNat + 1 := by
                        dsimp only [CancCond, pf] at hNotCanc; dsimp only at hStepBnd
                        simp only [hNotCanc, ↓reduceIte] at hStepBnd
                        rw [hStepBnd, List.length_append, List.length_singleton, hOutEq]
                      refine ⟨by rw [show (outN + 1).toNat = outN.toNat + 1 from hoInc, hBndLen],
                        by rw [show (outN + 1).toNat = outN.toNat + 1 from hoInc]; omega, ?_⟩
                      rw [show (outN + 1).toNat = outN.toNat + 1 from hoInc]
                      exact fperm% (vkab_fast_patch_keep_step (hfLt := hfLt)
                        (vkab_bv64_eq_ofNat hFidEq.symm) hOutEq (vkab_bv64_eq_ofNat rfl)
                        outN.isLt hRngPf hNotCanc
                        (fperm% (vkab_array64_addr_eq hPoOff
                          (fperm% (vkab_array64_addr_eq hBfOff hmB8)))))
                    · intro _Jk _hJk; fsteps_straight; fguard => hK1 hK0
                      · have h1 : kpV = 1 := by
                          dsimp [kpV]; rw [hKpD]; have := congrArg BitVec.toNat hK1
                          rwa [vkab_bv64_ofNat_toNat (Nat.lt_of_le_of_lt hKp1 (by decide))] at this
                        fsteps_straight; fjump; exact ⟨rfl, by dsimp [ori]; simp [h1],
                          by dsimp [cIn, pf]; simp [h1], by dsimp [cOut, pf]; simp [h1]⟩
                      · have h0 : kpV ≠ 1 := fun h => by
                          dsimp [kpV] at h; rw [hKpD] at h; exact hK0 (by rw [h])
                        fsteps_straight; fjump; exact ⟨rfl, by dsimp [ori]; simp [h0],
                          by dsimp [cIn, pf]; simp [h0], by dsimp [cOut, pf]; simp [h0]⟩
                  · intro _Jkp _hJkp; fsteps_straight; fguard => hCsNe hCs0
                    · fsteps_straight; fguard => hCo1 hCoNe
                      · have hCoE : pf.coincOwner = 1 := by
                          have := congrArg BitVec.toNat hCo1
                          rwa [vkab_bv64_ofNat_toNat hCo64] at this
                        fsteps_straight; fjump
                        exact ⟨rfl, Or.inr ⟨fun h => hCsNe (by rw [h]; rfl), hCoE⟩⟩
                      · fsteps_straight; fjump; exact ⟨rfl, by
                          dsimp only [CancCond]; rw [hKpD, hKnD]
                          rintro (h | ⟨_, h1⟩); exact hNeK h; exact hCoNe (by rw [h1])⟩
                    · fsteps_straight; fjump; exact ⟨rfl, by
                        dsimp only [CancCond]; rw [hKpD, hKnD]
                        rintro (h | ⟨hN, _⟩); exact hNeK h
                        exact hN ((vkab_bv64_ofInt_eq_iff hCs64
                          (by unfold vkabInI64; omega)).mp hCs0)⟩
          · intro _Jp _hJp; fsteps_straight; fguard => _ _
            · fsteps_straight; fguard => _ _
              · fsteps_straight; fguard => _ _
                · exact hF6.val m2
                · fsteps_straight; fjump; rfl
              · fsteps_straight; fjump; rfl
            · fsteps_straight; fjump; rfl
        · rw [vkab_bv64_ofNat_toNat (by omega : patches.length < 2 ^ 64)] at hfF
          have hfEq : f.toNat = patches.length := by omega
          rw [hfEq] at hMem2 hOutEq hSumEq
          rw [List.take_of_length_le (by simp [patsAll] : patsAll.length ≤ patches.length),
              List.take_of_length_le (Nat.le_refl _), Nat.sub_self, Nat.mul_zero] at hMem2
          rw [List.take_of_length_le (Nat.le_refl _)] at hOutEq
          obtain ⟨stBnd, stCnc, hPostOk⟩ := vkab_fast_finish_ok hRm hOutEq hSumEq hFits hMem2
          fsteps_straight; apply vkab_wp_store64 stBnd
          fsteps_straight; apply vkab_wp_store64 stCnc; fsteps_straight
          exact hHold.val 1#64 _ (Or.inl rfl) hPostOk

#assert_std3 vkab_fast_build_cells_and_walls_wp

/-! ## 3. Function `17`: `brep_vkab_decompose_branch_pinches_wp` -/

private theorem vkab_surv_step (cells : List AtotalCadCell3Model)
    (secs : List AtotalJetSectorModel) (sf k : Nat) :
    let idx := sf + k
    let s := secs.getD idx default
    let kb := (cells.getD s.cellBelow default).keep3d
    let ka := (cells.getD s.cellAbove default).keep3d
    (atotalBranchSurviving cells secs sf (k + 1)).length =
      (atotalBranchSurviving cells secs sf k).length + (if kb ≠ ka then 1 else 0) := by
  rw [atotalBranchSurviving]; dsimp only
  split
  · rename_i h; rw [List.length_append, List.length_singleton]
    have hne : (cells.getD (secs.getD (sf + k) default).cellBelow default).keep3d ≠
        (cells.getD (secs.getD (sf + k) default).cellAbove default).keep3d := bne_iff_ne.mp h
    split; · rfl
    · rename_i hc; exact absurd hne hc
  · rename_i h
    have heq : (cells.getD (secs.getD (sf + k) default).cellBelow default).keep3d =
        (cells.getD (secs.getD (sf + k) default).cellAbove default).keep3d :=
      Classical.byContradiction fun hne => h (bne_iff_ne.mpr hne)
    split; · rename_i hc; exact absurd heq hc
    · exact (Nat.add_zero _).symm

private theorem vkab_surv_le_k (cells : List AtotalCadCell3Model)
    (secs : List AtotalJetSectorModel) (sf : Nat) :
    ∀ k : Nat, (atotalBranchSurviving cells secs sf k).length ≤ k
  | 0 => Nat.le_refl 0
  | k + 1 => by have ih := vkab_surv_le_k cells secs sf k; rw [vkab_surv_step]; split <;> omega

private theorem vkab_surv_mono (cells : List AtotalCadCell3Model)
    (secs : List AtotalJetSectorModel) (sf : Nat) :
    ∀ {k1 k2 : Nat}, k1 ≤ k2 →
      (atotalBranchSurviving cells secs sf k1).length ≤
        (atotalBranchSurviving cells secs sf k2).length := by
  intro k1 k2 hle
  induction hle with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [vkab_surv_step]; split <;> omega

private theorem vkab_surv_take_eq (cells : List AtotalCadCell3Model)
    {s1 s2 : List AtotalJetSectorModel} {sf lim : Nat}
    (hTake : s1.take lim = s2.take lim) :
    ∀ k : Nat, sf + k ≤ lim →
      atotalBranchSurviving cells s1 sf k = atotalBranchSurviving cells s2 sf k
  | 0, _ => rfl
  | k + 1, hle => by
      have ih := vkab_surv_take_eq cells (sf := sf) (lim := lim) hTake k (by omega)
      unfold atotalBranchSurviving; rw [ih]
      have hGet : s1.getD (sf + k) default = s2.getD (sf + k) default := by
        have h1 : (s1.take lim)[sf + k]? = s1[sf + k]? := by
          simp [show sf + k < lim by omega]
        have h2 : (s2.take lim)[sf + k]? = s2[sf + k]? := by
          simp [show sf + k < lim by omega]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, ← h1, ← h2, hTake]
      dsimp only; rw [hGet]

private theorem vkab_decomp_all_take_eq (cells : List AtotalCadCell3Model)
    {s1 s2 : List AtotalJetSectorModel} {lim : Nat} (hTake : s1.take lim = s2.take lim) :
    ∀ (bs : List AtotalBranchModel),
      (∀ br ∈ bs, br.sectorFirst + br.sectorDeg ≤ lim) →
      atotalDecomposeAllPinches cells bs s1 = atotalDecomposeAllPinches cells bs s2
  | [], _ => rfl
  | br :: rest, hAll => by
      simp only [atotalDecomposeAllPinches, List.flatMap_cons]
      have hB : atotalDecomposeBranchPinch cells s1 br.sectorFirst br.sectorDeg =
          atotalDecomposeBranchPinch cells s2 br.sectorFirst br.sectorDeg := by
        unfold atotalDecomposeBranchPinch
        rw [vkab_surv_take_eq cells hTake br.sectorDeg (hAll br (by simp))]
      rw [hB]
      congr 1
      exact vkab_decomp_all_take_eq cells hTake rest (fun x hx => hAll x (by simp [hx]))

private theorem vkab_jetSectorArrayAt_head_ne {base : BitVec 64} {xs : List AtotalJetSectorModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hne : 0 < xs.length)
    (hm : (VkabJetSectorArrayAt base xs ⋆ R) m) : base ≠ 0#64 := by
  cases xs with
  | nil => simp at hne
  | cons x rest =>
      simp only [VkabJetSectorArrayAt] at hm
      obtain ⟨m1, _, _, _, hAt, _⟩ := sep_iff.mp (fperm% hm : (VkabJetSectorAt base x ⋆ _) m)
      exact hAt.1

private theorem vkab_sort_all_step {secs secsCur sorted : List AtotalJetSectorModel}
    {brs : List AtotalBranchModel} {b sf sd : Nat}
    (hb : b < brs.length) (hSf : (brs[b]'hb).sectorFirst = sf) (hSd : (brs[b]'hb).sectorDeg = sd)
    (hLen : secsCur.length = secs.length) (hBound : sf + sd ≤ secs.length)
    (hPrev : atotalSortAllBranchesAux secs (brs.take b) = some (secsCur.take sf))
    (hSort : atotalSortJetSectors ((secs.drop sf).take sd) = some sorted)
    (hSLen : sorted.length = sd) :
    let secsNext := secsCur.take sf ++ sorted ++ secsCur.drop (sf + sd)
    secsNext.length = secs.length ∧
    secsNext.take sf = secsCur.take sf ∧
    secsNext.take (sf + sd) = secsCur.take sf ++ sorted ∧
    secsNext.drop (sf + sd) = secsCur.drop (sf + sd) ∧
    atotalSortAllBranchesAux secs (brs.take (b + 1)) = some (secsNext.take (sf + sd)) := by
  dsimp only
  have hL1 : (secsCur.take sf).length = sf := List.length_take_of_le (by omega)
  have hL2 : (secsCur.take sf ++ sorted).length = sf + sd := by rw [List.length_append, hL1, hSLen]
  have hLenN : (secsCur.take sf ++ sorted ++ secsCur.drop (sf + sd)).length = secs.length := by
    rw [List.length_append, hL2, List.length_drop]; omega
  have hTk1 : (secsCur.take sf ++ sorted ++ secsCur.drop (sf + sd)).take sf = secsCur.take sf := by
    rw [List.append_assoc, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
  have hTk2 : (secsCur.take sf ++ sorted ++ secsCur.drop (sf + sd)).take (sf + sd) =
      secsCur.take sf ++ sorted := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hDr : (secsCur.take sf ++ sorted ++ secsCur.drop (sf + sd)).drop (sf + sd) =
      secsCur.drop (sf + sd) := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hL2, Nat.sub_self,
        List.drop_zero]
  have hAll : atotalSortAllBranchesAux secs (brs.take (b + 1)) =
      some (secsCur.take sf ++ sorted) := by
    rw [List.take_succ_eq_append_getElem hb, atotalSortAllBranchesAux_append, hPrev]
    simp only [atotalSortAllBranchesAux, hSf, hSd, hSort, List.append_nil]
  exact ⟨hLenN, hTk1, hTk2, hDr, by rw [hTk2]; exact hAll⟩

private theorem vkab_bv64_add_u32_mul (base : BitVec 64) (a b : BitVec 64) (stride : Nat)
    (ha : a.toNat + b.toNat < 2 ^ 64) :
    base + (a + b) * BitVec.ofNat 64 stride =
      base + BitVec.ofNat 64 (stride * (a.toNat + b.toNat)) := by
  have h1 := vkab_bv64_mul_off base (a + b) stride
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt ha] at h1; exact h1

private theorem vkab_pinch_sec_ro {sPtr : BitVec 64} {secs : List AtotalJetSectorModel}
    {sf : Nat} {k : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hSf32 : sf < 2 ^ 32) (hIdx : sf + k.toNat < secs.length) (hSum : sf + k.toNat < 2 ^ 64)
    (hm : (VkabJetSectorArrayAt sPtr secs ⋆ P) m) :
    let sk := secs[sf + k.toNat]'hIdx
    let p := sPtr + (BitVec.setWidth 64 (BitVec.ofNat 32 sf) + k) * 128#64
    sk.cellBelow < 2 ^ 32 ∧ sk.cellAbove < 2 ^ 32 ∧
    loadVal m i32 (p + 92#64) = some (BitVec.ofNat 32 sk.cellBelow) ∧
    loadVal m i32 (p + 96#64) = some (BitVec.ofNat 32 sk.cellAbove) ∧
    loadVal m i32 (p + 100#64) = some (BitVec.ofNat 32 sk.faceId) := by
  have hRo := (vkab_jetSectorArrayAt_to_ro hm hIdx).2
  have hOff : sPtr + (BitVec.setWidth 64 (BitVec.ofNat 32 sf) + k) * 128#64 =
      sPtr + BitVec.ofNat 64 (128 * (sf + k.toNat)) := by
    have := vkab_bv64_add_u32_mul sPtr (BitVec.setWidth 64 (BitVec.ofNat 32 sf)) k 128
      (by rw [vkab_bv32_zext64_toNat _ hSf32]; exact hSum)
    rw [vkab_bv32_zext64_toNat _ hSf32] at this; exact this
  rw [hOff]
  exact ⟨hRo.1.2.2.2.2.2.2.2.1, hRo.1.2.2.2.2.2.2.2.2.1,
    hRo.2.2.2.2.2.2.2.1, hRo.2.2.2.2.2.2.2.2.1, hRo.2.2.2.2.2.2.2.2.2.1⟩

private theorem vkab_pinch_keep_ro {cPtr : BitVec 64} {cells : List AtotalCadCell3Model}
    {secs : List AtotalJetSectorModel} {sf : Nat} {k : BitVec 64} {P : Mem 64 → Prop}
    {mR m : Mem 64} (hIdx : sf + k.toNat < secs.length)
    (hCbLt : (secs[sf + k.toNat]'hIdx).cellBelow < cells.length)
    (hCaLt : (secs[sf + k.toNat]'hIdx).cellAbove < cells.length)
    (hCb32 : (secs[sf + k.toNat]'hIdx).cellBelow < 2 ^ 32)
    (hCa32 : (secs[sf + k.toNat]'hIdx).cellAbove < 2 ^ 32)
    (hCellsRo : ∀ (j : Nat) (hj : j < cells.length),
      VkabAtotalCell3RoAt (cPtr + BitVec.ofNat 64 (64 * j)) (cells[j]'hj) mR)
    (hm : (P ⋆ Eq mR) m) :
    let sk := secs[sf + k.toNat]'hIdx
    let kb := (cells[sk.cellBelow]'hCbLt).keep3d
    let ka := (cells[sk.cellAbove]'hCaLt).keep3d
    kb < 2 ^ 32 ∧ ka < 2 ^ 32 ∧
    loadVal m i32 (cPtr + BitVec.setWidth 64 (BitVec.ofNat 32 sk.cellBelow) * 64#64 + 52#64) =
      some (BitVec.ofNat 32 kb) ∧
    loadVal m i32 (cPtr + BitVec.setWidth 64 (BitVec.ofNat 32 sk.cellAbove) * 64#64 + 52#64) =
      some (BitVec.ofNat 32 ka) ∧
    (atotalBranchSurviving cells secs sf (k.toNat + 1)).length =
      (atotalBranchSurviving cells secs sf k.toNat).length + (if kb ≠ ka then 1 else 0) := by
  let sk := secs[sf + k.toNat]'hIdx
  have hCbOff := vkab_bv64_mul_zext32 cPtr sk.cellBelow hCb32 64
  have hCaOff := vkab_bv64_mul_zext32 cPtr sk.cellAbove hCa32 64
  have lKb := vkab_load32_of_eq hm (hCellsRo sk.cellBelow hCbLt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have lKa := vkab_load32_of_eq hm (hCellsRo sk.cellAbove hCaLt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [← hCbOff] at lKb; rw [← hCaOff] at lKa
  have hGetS : secs.getD (sf + k.toNat) default = sk := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdx]; rfl
  have hGetKb : (cells.getD sk.cellBelow default).keep3d = (cells[sk.cellBelow]'hCbLt).keep3d := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hCbLt]; rfl
  have hGetKa : (cells.getD sk.cellAbove default).keep3d = (cells[sk.cellAbove]'hCaLt).keep3d := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hCaLt]; rfl
  have hSurv := vkab_surv_step cells secs sf k.toNat
  dsimp only at hSurv; rw [hGetS, hGetKb, hGetKa] at hSurv
  exact ⟨(hCellsRo sk.cellBelow hCbLt).2.2.2.2.2.2.1,
    (hCellsRo sk.cellAbove hCaLt).2.2.2.2.2.2.1, lKb, lKa, hSurv⟩

private theorem vkab_pinch_mod2_eq0 {x : BitVec 64} (h : x &&& 1#64 = 0#64) : x.toNat % 2 = 0 := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod] at this
  exact this

private theorem vkab_pinch_sub1_toNat {x : BitVec 64} (h : 0 < x.toNat) :
    (x - 1).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
    (by rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega))]; rfl

private theorem vkab_pinch_pass1_stores {twPtr sPtr : BitVec 64}
    {secsNext : List AtotalJetSectorModel} {twCap sf : Nat} {totTw p b k2 : BitVec 64}
    {P : Mem 64 → Prop} {m : Mem 64}
    (hSf32 : sf < 2 ^ 32) (hIdx2Lt : sf + k2.toNat < secsNext.length)
    (hSum2 : sf + k2.toNat < 2 ^ 64) (hSlotLt : totTw.toNat + p.toNat < twCap)
    (hTwSum : totTw.toNat + p.toNat < 2 ^ 64)
    (hm : (VkabU32x8Slots twPtr twCap ⋆ (VkabJetSectorArrayAt sPtr secsNext ⋆ P)) m) :
    let q := twPtr + (totTw + p) * 32#64
    let s2 := secsNext[sf + k2.toNat]'hIdx2Lt
    let m1 := storeMem m i32 q (BitVec.truncate 32 b)
    let m2 := storeMem m1 i32 (q + 4#64) (BitVec.truncate 32 p)
    let m3 := storeMem m2 i32 (q + 8#64)
      (BitVec.truncate 32 (BitVec.setWidth 64 (BitVec.ofNat 32 sf) + k2))
    let m4 := storeMem m3 i32 (q + 12#64) (BitVec.ofNat 32 s2.faceId)
    storeOk m i32 q ∧ storeOk m1 i32 (q + 4#64) ∧ storeOk m2 i32 (q + 8#64) ∧
    storeOk m3 i32 (q + 12#64) ∧
    loadVal m3 i32 (sPtr + (BitVec.setWidth 64 (BitVec.ofNat 32 sf) + k2) * 128#64 + 100#64) =
      some (BitVec.ofNat 32 s2.faceId) ∧
    (VkabU32x8Slots twPtr twCap ⋆ (VkabJetSectorArrayAt sPtr secsNext ⋆ P)) m4 := by
  have hSlotOff := vkab_bv64_add_u32_mul twPtr totTw p 32 hTwSum
  obtain ⟨st0, h1⟩ := vkab_u32x8Slots_store hSlotLt (fld := 0) (by decide) (BitVec.truncate 32 b) hm
  obtain ⟨st1, h2⟩ := vkab_u32x8Slots_store hSlotLt (fld := 1) (by decide) (BitVec.truncate 32 p) h1
  obtain ⟨st2, h3⟩ := vkab_u32x8Slots_store hSlotLt (fld := 2) (by decide)
    (BitVec.truncate 32 (BitVec.setWidth 64 (BitVec.ofNat 32 sf) + k2)) h2
  obtain ⟨st3, h4⟩ := vkab_u32x8Slots_store hSlotLt (fld := 3) (by decide)
    (BitVec.ofNat 32 (secsNext[sf + k2.toNat]'hIdx2Lt).faceId) h3
  have lFace := (vkab_pinch_sec_ro hSf32 hIdx2Lt hSum2 (fperm% h3 :
    (VkabJetSectorArrayAt sPtr secsNext ⋆ (VkabU32x8Slots twPtr twCap ⋆ P)) _)).2.2.2.2
  rw [← hSlotOff] at st0 st1 st2 st3 h4 lFace
  simp only [Nat.mul_zero, BitVec.add_zero] at st0 st1 st2 st3 h4 lFace
  exact ⟨st0, st1, st2, st3, lFace, h4⟩

private theorem vkab_pinch_outer_len {cells : List AtotalCadCell3Model}
    {brs : List AtotalBranchModel} {secsCur secsNext : List AtotalJetSectorModel}
    {b sf sd : Nat} (hbLt : b < brs.length)
    (hTakeEq : secsNext.take sf = secsCur.take sf)
    (hPrevBd : ∀ (j : Nat) (_hj : j < b) (hjL : j < brs.length),
      (brs[j]'hjL).sectorFirst + (brs[j]'hjL).sectorDeg ≤ sf)
    (hSf : (brs[b]'hbLt).sectorFirst = sf) (hSd : (brs[b]'hbLt).sectorDeg = sd) :
    (atotalDecomposeAllPinches cells (brs.take (b + 1)) secsNext).length =
      (atotalDecomposeAllPinches cells (brs.take b) secsCur).length +
      (atotalBranchSurviving cells secsNext sf sd).length := by
  rw [List.take_succ_eq_append_getElem hbLt]
  simp only [atotalDecomposeAllPinches, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.length_append]
  have hPrev := vkab_decomp_all_take_eq cells hTakeEq (brs.take b) (fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_take_of_le (Nat.le_of_lt hbLt)] at hj; rw [List.getElem_take]
    exact hPrevBd j hj (Nat.lt_trans hj hbLt))
  unfold atotalDecomposeAllPinches at hPrev
  rw [hPrev, atotalDecomposeBranchPinch_len, hSf, hSd]

/-- 17. `brep_vkab_decompose_branch_pinches`: sort branch rings & emit `2k`-sheet manifold twins. -/
public theorem vkab_decompose_branch_pinches_wp (Γ : Env)
    (hSort : Γ.Has "brep_vkab_sort_jet8_sectors" vkabSortJet8SectorsSpec) :
    ∀ xs m Q X, vkabDecomposeBranchPinchesSpec xs m Q X →
      Func.wp Γ brep_vkab_decompose_branch_pinches.body xs m Q X := by
  dsimp [brep_vkab_decompose_branch_pinches, vkabDecomposeBranchPinchesSpec]
  rintro ⟨cPtr, nCells, bPtr, nBr, sPtr, outPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ | ⟨hCNe, hBNe, hSNe, hONe, cells, brs, secs, twPtr, twCap, R,
      hCLen, hBLen, hMem, hRoR, hQ⟩)
  · rcases hNull with rfl | rfl | rfl | rfl <;>
      (unfold Func.wp brep_vkab_decompose_branch_pinches_body; sym => fsteps_nogrp)
  dsimp only at hCNe hBNe hSNe hONe
  have hHold : VkabHold (∀ (rc : BitVec 64) (m' : Mem 64),
      (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
      (rc = 1#64 → ∃ secs' : List AtotalJetSectorModel,
        atotalSortAllBranchesAux secs brs = some secs' ∧
        let twins' := atotalDecomposeAllPinches cells brs secs'
        twins'.length ≤ twCap ∧ ∃ R' : Mem 64 → Prop,
          (VkabJetSectorArrayAt sPtr secs' ⋆
           cell64 (outPtr + 16#64) (BitVec.ofNat 64 twins'.length) ⋆ R') m') →
      Q (rc, ()) m') := ⟨hQ⟩
  clear hQ
  have hF5 : VkabHold (∀ m', Q (5#64, ()) m') :=
    ⟨fun m' => hHold.val 5#64 m' (Or.inr (Or.inl rfl)) (fun h => absurd h (by decide))⟩
  have hF6 : VkabHold (∀ m', Q (6#64, ()) m') :=
    ⟨fun m' => hHold.val 6#64 m' (Or.inr (Or.inr rfl)) (fun h => absurd h (by decide))⟩
  obtain ⟨mWork, mR, huR, hdjR, hWork, hRm⟩ := sep_iff.mp hMem
  obtain ⟨mSec, mOut, hu0, hdj0, hSecM, htwCap64, hSec64, htwNe, hOutM⟩ := sep_iff.mp hWork
  have hMem0 : (VkabJetSectorArrayAt sPtr secs ⋆ VkabU32x8Slots twPtr twCap ⋆
      cell64 outPtr twPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 twCap) ⋆
      VkabWord64Slots (outPtr + 16#64) 1 ⋆
      cell64 (outPtr + 24#64) (BitVec.ofNat 64 secs.length) ⋆ Eq mR) m := by
    have h1 := sep_iff.mpr ⟨mWork, mR, huR, hdjR,
      sep_iff.mpr ⟨mSec, mOut, hu0, hdj0, hSecM, hOutM⟩, rfl⟩
    fperm h1
  clear hMem hWork mWork mSec mOut hu0 hdj0 hSecM hOutM huR hdjR
  obtain ⟨hCellsRo, hBrsRo⟩ := hRoR mR hRm; clear hRoR
  let RestOut := cell64 outPtr twPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 twCap) ⋆
    VkabWord64Slots (outPtr + 16#64) 1 ⋆ cell64 (outPtr + 24#64) (BitVec.ofNat 64 secs.length)
  have lOutTw : loadVal m i64 outPtr = some twPtr := loadVal_cell64 (fperm% hMem0)
  have lOutCap : loadVal m i64 (outPtr + 8#64) = some (BitVec.ofNat 64 twCap) :=
    loadVal_cell64 (fperm% hMem0)
  have lOutSec : loadVal m i64 (outPtr + 24#64) = some (BitVec.ofNat 64 secs.length) :=
    loadVal_cell64 (fperm% hMem0)
  unfold Func.wp brep_vkab_decompose_branch_pinches_body
  fsteps_straight; fguard => _ _; fsteps_straight; fguard => _ _
  fsteps_straight; fguard => _ _; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lOutTw; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lOutSec; fsteps_straight
  fguard => _ hCNz; · exact hF6.val m
  fsteps_straight; fguard => _ hCMax; · exact hF6.val m
  fsteps_straight; fguard => _ hBNz; · exact hF6.val m
  fsteps_straight; fguard => _ hBMax; · exact hF6.val m
  fsteps_straight; fguard => _ hSMin; · exact hF6.val m
  fsteps_straight; fguard => _ hSMax; · exact hF6.val m
  rw [vkab_bv64_ofNat_toNat hSec64] at hSMin hSMax
  fsteps_straight; apply vkab_wp_load64 lOutTw
  fsteps_straight; apply vkab_wp_load64 lOutCap; fsteps_straight
  floop_inv
    (inv := fun (totTw, secSum, b, ()) ml =>
      b.toNat ≤ brs.length ∧ secSum.toNat ≤ secs.length ∧ totTw.toNat ≤ twCap ∧
      ∃ secsCur : List AtotalJetSectorModel,
        secsCur.length = secs.length ∧
        atotalSortAllBranchesAux secs (brs.take b.toNat) = some (secsCur.take secSum.toNat) ∧
        secsCur.drop secSum.toNat = secs.drop secSum.toNat ∧
        (∀ (j : Nat) (_hj : j < b.toNat) (hjL : j < brs.length),
          (brs[j]'hjL).sectorFirst + (brs[j]'hjL).sectorDeg ≤ secSum.toNat) ∧
        totTw.toNat = (atotalDecomposeAllPinches cells (brs.take b.toNat) secsCur).length ∧
        (VkabJetSectorArrayAt sPtr secsCur ⋆ VkabU32x8Slots twPtr twCap ⋆ RestOut ⋆ Eq mR) ml)
    (μ := fun (_, _, b, ()) => brs.length - b.toNat)
  · fjump
    refine ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, secs, rfl, ?_, rfl,
      fun _ hj _ => by simp at hj, ?_, by fperm hMem0⟩
    · simp [atotalSortAllBranchesAux]
    · simp [atotalDecomposeAllPinches]
  · rename_i ml ihB hbLe hSsLe hTwLe secsCur hScLen hSortPrev hDropEq hPrevBd hTwLen hMemB
    fsteps_straight; fguard => hb hbF
    · rw [← hBLen] at hb
      have hbLt : b.toNat < brs.length := hb
      have hb1 : (b + 1#64).toNat = b.toNat + 1 := vkab_bv64_add1_toNat (by omega)
      let br := brs[b.toNat]'hbLt
      rcases hBrsRo b.toNat hbLt with ⟨hBid32, hSf32, hSd32, lBid, lSf, lSd⟩
      have hBOff := vkab_bv64_mul_off bPtr b 32; rw [← hBOff] at lBid lSf lSd
      fsteps_straight; apply vkab_wp_load32 (vkab_load32_of_eq (fperm% hMemB) lSf)
      fsteps_straight; apply vkab_wp_load32 (vkab_load32_of_eq (fperm% hMemB) lSd)
      fsteps_straight; apply vkab_wp_load32 (vkab_load32_of_eq (fperm% hMemB) lBid)
      fsteps_straight; fguard => _ hBidEq; · exact hF6.val ml
      fsteps_straight; fguard => _ hSfEq; · exact hF6.val ml
      fsteps_straight; fguard => _ hSd2; · exact hF6.val ml
      fsteps_straight; fguard => _ hSdMax; · exact hF6.val ml
      have hSfE : br.sectorFirst = secSum.toNat :=
        (vkab_bv32_zext_eq_bv hSf32 secSum).mp hSfEq
      have hSdGe2 : 2 ≤ br.sectorDeg := by
        rw [vkab_bv32_zext64_toNat _ hSd32] at hSd2; exact hSd2
      have hSdBd : br.sectorFirst + br.sectorDeg ≤ secs.length := by
        have hSfLeS : br.sectorFirst ≤ secs.length := by omega
        have hSub :
            (BitVec.ofNat 64 secs.length -
              BitVec.setWidth 64 (BitVec.ofNat 32 br.sectorFirst)).toNat =
            secs.length - br.sectorFirst := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                (by rw [vkab_bv32_zext64_toNat _ hSf32, vkab_bv64_ofNat_toNat hSec64]
                    exact hSfLeS)),
              vkab_bv64_ofNat_toNat hSec64, vkab_bv32_zext64_toNat _ hSf32]
        rw [vkab_bv32_zext64_toNat _ hSd32, hSub] at hSdMax
        dsimp only [br] at hSfLeS hSdMax ⊢; omega
      let sf := br.sectorFirst; let sd := br.sectorDeg
      let slice := (secs.drop sf).take sd
      have hDrEq : secsCur.drop sf = secs.drop sf := by dsimp [sf]; rw [hSfE]; exact hDropEq
      have hDecomp : secsCur = secsCur.take sf ++ slice ++ secsCur.drop (sf + sd) := by
        have h1 : secsCur.drop sf = slice ++ secsCur.drop (sf + sd) := by
          calc secsCur.drop sf = (secsCur.drop sf).take sd ++ (secsCur.drop sf).drop sd :=
                (List.take_append_drop sd _).symm
            _ = slice ++ secsCur.drop (sf + sd) := by
                rw [List.drop_drop]; congr 1; dsimp [slice]; rw [hDrEq]
        calc secsCur = secsCur.take sf ++ secsCur.drop sf := (List.take_append_drop sf secsCur).symm
          _ = secsCur.take sf ++ slice ++ secsCur.drop (sf + sd) := by rw [h1, List.append_assoc]
      have hSliceLen : slice.length = sd := by simp [slice]; omega
      rw [hDecomp, vkab_jetSectorArrayAt_append, vkab_jetSectorArrayAt_append,
          List.length_append, List.length_take_of_le (by omega), hSliceLen] at hMemB
      have hSecPtrNe : sPtr + BitVec.ofNat 64 (128 * sf) ≠ 0#64 :=
        vkab_jetSectorArrayAt_head_ne (by omega)
          (fperm% hMemB : (VkabJetSectorArrayAt (sPtr + BitVec.ofNat 64 (128 * sf)) slice ⋆ _) ml)
      have hSecOff : sPtr + BitVec.setWidth 64 (BitVec.ofNat 32 brs[b.toNat].sectorFirst) * 128 =
          sPtr + BitVec.ofNat 64 (128 * sf) := vkab_bv64_mul_zext32 sPtr sf hSf32 128
      fsteps_straight
      apply wp_call_of_spec; apply hSort; dsimp only [vals, Arg.val, vkabSortJet8SectorsSpec]
      right
      refine ⟨by rw [hSecOff]; exact hSecPtrNe, slice,
        VkabJetSectorArrayAt sPtr (secsCur.take sf) ⋆
        VkabJetSectorArrayAt (sPtr + BitVec.ofNat 64 (128 * (sf + sd))) (secsCur.drop (sf + sd)) ⋆
        VkabU32x8Slots twPtr twCap ⋆ RestOut ⋆ Eq mR,
        by rw [vkab_bv32_zext64_toNat _ hSd32]; exact hSliceLen,
        by rw [hSecOff]; fperm hMemB, ?_⟩
      intro rcS mS hDisjS hIffS hOkS _
      fsteps_straight; fguard => _ hEq1S; · exact hF6.val mS
      obtain ⟨sortedSlice, hSortEq, hMemS⟩ := hOkS hEq1S
      have hPerm := (atotal_sort_jet_sectors_sorted_perm (hIffS.mp hEq1S).2.2.1 hSortEq).2
      have hSortedLen : sortedSlice.length = sd := hPerm.1.trans hSliceLen
      let secsNext := secsCur.take sf ++ sortedSlice ++ secsCur.drop (sf + sd)
      have hSortStep := vkab_sort_all_step hbLt rfl rfl hScLen hSdBd
        (by rw [← hSfE] at hSortPrev; exact hSortPrev) hSortEq hSortedLen
      have hNextLen : secsNext.length = secs.length := hSortStep.1
      have hSdGe2' : 2 ≤ sd := hSdGe2; have hSdBd' : sf + sd ≤ secs.length := hSdBd
      have hMemSNext : (VkabJetSectorArrayAt sPtr secsNext ⋆ VkabU32x8Slots twPtr twCap ⋆
          RestOut ⋆ Eq mR) mS := by
        dsimp only [secsNext]
        rw [vkab_jetSectorArrayAt_append, vkab_jetSectorArrayAt_append,
            List.length_append, List.length_take_of_le (by omega), hSortedLen]
        rw [hSecOff] at hMemS; fperm hMemS
      fsteps_straight
      floop_inv
        (inv := fun (mCnt, firstKb, k, ()) m1 =>
          mS = m1 ∧ k.toNat ≤ sd ∧
          mCnt.toNat = (atotalBranchSurviving cells secsNext sf k.toNat).length ∧
          mCnt.toNat ≤ k.toNat ∧ firstKb.toNat ≤ 1 ∧
          ∀ (j : Nat) (_hj : j < k.toNat) (hIdx : sf + j < secsNext.length),
            let s := secsNext[sf + j]'hIdx
            s.cellBelow < cells.length ∧ s.cellAbove < cells.length ∧
            ∀ (hcb : s.cellBelow < cells.length) (hca : s.cellAbove < cells.length),
              (cells[s.cellBelow]'hcb).keep3d ≤ 1 ∧ (cells[s.cellAbove]'hca).keep3d ≤ 1)
        (μ := fun (_, _, k, ()) => sd - k.toNat)
      · fjump
        exact ⟨rfl, Nat.zero_le _, by simp [atotalBranchSurviving], Nat.le_refl 0,
          by decide, fun _ hj _ => by simp at hj⟩
      · rename_i ihK1 hkLe hmCntEq hmLeK hFk1 hPrevCells
        fsteps_straight; fguard => hk hkF
        · rw [vkab_bv32_zext64_toNat _ hSd32] at hk
          have hkLt : k.toNat < sd := hk
          have hk1 : (k + 1#64).toNat = k.toNat + 1 := vkab_bv64_add1_toNat (by omega)
          have hIdxLt : sf + k.toNat < secsNext.length := by omega
          let sk := secsNext[sf + k.toNat]'hIdxLt
          obtain ⟨hCb32, hCa32, lCb, lCa, _⟩ :=
            vkab_pinch_sec_ro hSf32 hIdxLt (by omega) (fperm% hMemSNext)
          fsteps_straight; apply vkab_wp_load32 lCb
          fsteps_straight; apply vkab_wp_load32 lCa
          fsteps_straight; fguard => _ hCbLt; · exact hF6.val mS
          fsteps_straight; fguard => _ hCaLt; · exact hF6.val mS
          fsteps_straight; fguard => _ _; · exact hF6.val mS
          rw [vkab_bv32_zext64_toNat _ hCb32, ← hCLen] at hCbLt
          rw [vkab_bv32_zext64_toNat _ hCa32, ← hCLen] at hCaLt
          apply wp_join_group (ts := [i64]) (P := fun (nxtK, ()) mN => mS = mN ∧ nxtK.toNat < sd)
          · rintro _Jn ⟨nxtK, ⟨⟩⟩ _ ⟨rfl, hNxtLt⟩
            have lNxtCb := (vkab_pinch_sec_ro hSf32 (k := nxtK)
              (by rw [hNextLen]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hNxtLt sf) hSdBd')
              (by omega) (fperm% hMemSNext)).2.2.1
            fsteps_straight; apply vkab_wp_load32 lNxtCb
            fsteps_straight; fguard => _ _; · exact hF6.val mS
            obtain ⟨hKb32, hKa32, lKb, lKa, hSurvS⟩ :=
              vkab_pinch_keep_ro hIdxLt hCbLt hCaLt hCb32 hCa32 hCellsRo (fperm% hMemSNext)
            fsteps_straight; apply vkab_wp_load32 lKb
            fsteps_straight; apply vkab_wp_load32 lKa
            fsteps_straight; fguard => _ hKb1; · exact hF6.val mS
            fsteps_straight; fguard => _ hKa1; · exact hF6.val mS
            rw [vkab_bv32_zext64_toNat _ hKb32] at hKb1
            rw [vkab_bv32_zext64_toNat _ hKa32] at hKa1
            apply wp_join_group (ts := [i64, i64])
              (P := fun (m', fk', ()) mJ =>
                mS = mJ ∧
                m'.toNat = (atotalBranchSurviving cells secsNext sf (k.toNat + 1)).length ∧
                m'.toNat ≤ k.toNat + 1 ∧ fk'.toNat ≤ 1)
            · rintro _Jm ⟨m', fk', ⟨⟩⟩ _ ⟨rfl, hm'Eq, hm'Le, hfk'Le⟩
              fsteps_straight; fjump
              · rw [show (k + 1).toNat = k.toNat + 1 from hk1]; omega
              · rw [show (k + 1).toNat = k.toNat + 1 from hk1]
                refine ⟨rfl, by omega, hm'Eq, hm'Le, hfk'Le, fun j hj hIdxJ => ?_⟩
                by_cases hjk : j = k.toNat
                · subst hjk; exact ⟨hCbLt, hCaLt, fun _ _ => ⟨hKb1, hKa1⟩⟩
                · exact hPrevCells j (by omega) hIdxJ
            · intro _Jm _hJm; fsteps_straight; fguard => hDiff hSame
              · have hNeK : (cells[sk.cellBelow]'hCbLt).keep3d ≠
                    (cells[sk.cellAbove]'hCaLt).keep3d :=
                  fun h => hDiff ((vkab_bv32_zext_eq_zext hKb32 hKa32).mpr h)
                have hm1 := vkab_bv64_add1_toNat (x := mCnt) (by omega)
                have hSurvS1 : (atotalBranchSurviving cells secsNext sf (k.toNat + 1)).length =
                    (atotalBranchSurviving cells secsNext sf k.toNat).length + 1 := by
                  rw [hSurvS]; split
                  · rfl
                  · rename_i hF; exact absurd hNeK hF
                fsteps_straight; fguard => _ _
                · fsteps_straight; fjump
                  exact ⟨rfl, by rw [show (mCnt + 1).toNat = mCnt.toNat + 1 from hm1, hSurvS1,
                      hmCntEq],
                    by rw [show (mCnt + 1).toNat = mCnt.toNat + 1 from hm1]; omega,
                    by rw [vkab_bv32_zext64_toNat _ hKb32]; exact hKb1⟩
                · fsteps_straight; fjump
                  exact ⟨rfl, by rw [show (mCnt + 1).toNat = mCnt.toNat + 1 from hm1, hSurvS1,
                      hmCntEq],
                    by rw [show (mCnt + 1).toNat = mCnt.toNat + 1 from hm1]; omega, hFk1⟩
              · have hEqK : (cells[sk.cellBelow]'hCbLt).keep3d =
                    (cells[sk.cellAbove]'hCaLt).keep3d :=
                  (vkab_bv32_zext_eq_zext hKb32 hKa32).mp hSame
                dsimp only [sk] at hEqK
                simp only [hEqK, ne_eq, not_true_eq_false, ↓reduceIte] at hSurvS
                fsteps_straight; fjump
                exact ⟨rfl, by rw [hSurvS, Nat.add_zero]; exact hmCntEq, by omega, hFk1⟩
          · intro _Jn _hJn; fsteps_straight; fguard => hK1Lt _
            · rw [hk1, vkab_bv32_zext64_toNat _ hSd32] at hK1Lt; fsteps_straight; fjump
              exact ⟨rfl, by rw [show (k + 1).toNat = k.toNat + 1 from hk1]; exact hK1Lt⟩
            · fsteps_straight; fjump
              exact ⟨rfl, by rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega⟩
        · rw [vkab_bv32_zext64_toNat _ hSd32] at hkF
          have hkEq : k.toNat = sd := Nat.le_antisymm hkLe hkF
          rw [hkEq] at hmCntEq hmLeK hPrevCells
          fsteps_straight; fguard => _ hMEven; · exact hF6.val mS
          have hEven := vkab_pinch_mod2_eq0 hMEven
          fsteps_straight; fguard => _ hCapOk; · exact hF5.val mS
          have hTwNextLe : totTw.toNat + mCnt.toNat ≤ twCap := by
            have hSub : (BitVec.ofNat 64 twCap - totTw).toNat = twCap - totTw.toNat := by
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                    (by rw [vkab_bv64_ofNat_toNat htwCap64]; omega)),
                  vkab_bv64_ofNat_toNat htwCap64]
            rw [hSub] at hCapOk; omega
          fsteps_straight
          floop_inv
            (inv := fun (k2, p, ()) m2 =>
              k2.toNat ≤ sd ∧ p.toNat = (atotalBranchSurviving cells secsNext sf k2.toNat).length ∧
              p.toNat ≤ mCnt.toNat ∧
              (VkabJetSectorArrayAt sPtr secsNext ⋆ VkabU32x8Slots twPtr twCap ⋆
               RestOut ⋆ Eq mR) m2)
            (μ := fun (k2, _, ()) => sd - k2.toNat)
          · fjump; exact ⟨Nat.zero_le _, by simp [atotalBranchSurviving], Nat.zero_le _, hMemSNext⟩
          · rename_i m2 ihK2 hk2Le hpEq hpLeM hMem2
            fsteps_straight; fguard => hk2 hk2F
            · rw [vkab_bv32_zext64_toNat _ hSd32] at hk2
              have hk2Lt : k2.toNat < sd := hk2
              have hk21 := vkab_bv64_add1_toNat (x := k2) (by omega)
              have hIdx2Lt : sf + k2.toNat < secsNext.length := by omega
              let s2 := secsNext[sf + k2.toNat]'hIdx2Lt
              obtain ⟨hCb2Lt, hCa2Lt, _⟩ := hPrevCells k2.toNat hk2Lt hIdx2Lt
              obtain ⟨hCb232, hCa232, lCb2, lCa2, _⟩ :=
                vkab_pinch_sec_ro hSf32 hIdx2Lt (by omega) (fperm% hMem2)
              obtain ⟨hKb232, hKa232, lKb2, lKa2, hSurv2⟩ :=
                vkab_pinch_keep_ro hIdx2Lt hCb2Lt hCa2Lt hCb232 hCa232 hCellsRo (fperm% hMem2)
              fsteps_straight; apply vkab_wp_load32 lCb2; fsteps_straight; apply vkab_wp_load32 lKb2
              fsteps_straight; apply vkab_wp_load32 lCa2; fsteps_straight; apply vkab_wp_load32 lKa2
              apply wp_join_group (ts := [i64])
                (P := fun (p', ()) mJ =>
                  p'.toNat = (atotalBranchSurviving cells secsNext sf (k2.toNat + 1)).length ∧
                  p'.toNat ≤ mCnt.toNat ∧
                  (VkabJetSectorArrayAt sPtr secsNext ⋆ VkabU32x8Slots twPtr twCap ⋆
                   RestOut ⋆ Eq mR) mJ)
              · rintro _Jp ⟨p', ⟨⟩⟩ mJ ⟨hp'Eq, hp'Le, hMJ⟩
                fsteps_straight; fjump
                · rw [show (k2 + 1).toNat = k2.toNat + 1 from hk21]; omega
                · rw [show (k2 + 1).toNat = k2.toNat + 1 from hk21]
                  exact ⟨by omega, hp'Eq, hp'Le, hMJ⟩
              · intro _Jp _hJp; fsteps_straight; fguard => hD2 hS2
                · have hNe2 : (cells[s2.cellBelow]'hCb2Lt).keep3d ≠
                      (cells[s2.cellAbove]'hCa2Lt).keep3d :=
                    fun h => hD2 ((vkab_bv32_zext_eq_zext hKb232 hKa232).mpr h)
                  have hSurv2a : (atotalBranchSurviving cells secsNext sf (k2.toNat + 1)).length =
                      (atotalBranchSurviving cells secsNext sf k2.toNat).length + 1 := by
                    rw [hSurv2]; split
                    · rfl
                    · rename_i hF; exact absurd hNe2 hF
                  have hMono := vkab_surv_mono cells secsNext sf (by omega : k2.toNat + 1 ≤ sd)
                  have hpLtM : p.toNat < mCnt.toNat := by omega
                  have hp1 := vkab_bv64_add1_toNat (x := p) (by omega)
                  have hSlotLt : totTw.toNat + p.toNat < twCap := by omega
                  have hSlotOff := vkab_bv64_add_u32_mul twPtr totTw p 32 (by omega)
                  obtain ⟨st0, st1, st2, st3, hRo3, hTw4⟩ := vkab_pinch_pass1_stores hSf32 hIdx2Lt
                    (by omega) hSlotLt (by omega) (fperm% hMem2)
                  fsteps_straight; apply vkab_wp_store32 st0
                  fsteps_straight; apply vkab_wp_store32 st1
                  fsteps_straight; apply vkab_wp_store32 st2
                  fsteps_straight; apply vkab_wp_load32 hRo3
                  fsteps_straight; apply vkab_wp_store32 st3
                  apply wp_join_group (ts := [i32])
                    (P := fun (_oriV, ()) mO =>
                      (VkabU32x8Slots twPtr twCap ⋆ VkabJetSectorArrayAt sPtr secsNext ⋆
                       RestOut ⋆ Eq mR) mO)
                  · rintro _Jo ⟨oriV, ⟨⟩⟩ mO hMO; dsimp only at hMO
                    obtain ⟨st7, hTw5⟩ := vkab_u32x8Slots_store hSlotLt (fld := 7) (by decide)
                      oriV (fperm% hMO : (VkabU32x8Slots twPtr twCap ⋆ _) mO)
                    rw [← hSlotOff] at st7 hTw5
                    fsteps_straight; apply vkab_wp_store32 st7; fsteps_straight; fjump
                    exact ⟨by rw [show (p + 1).toNat = p.toNat + 1 from hp1, hSurv2a, hpEq],
                      by rw [show (p + 1).toNat = p.toNat + 1 from hp1]; omega, by fperm hTw5⟩
                  · intro _Jo _hJo; fsteps_straight; fguard => _ _
                    · fsteps_straight; fjump; fperm hTw4
                    · fsteps_straight; fjump; fperm hTw4
                · have hEq2 : (cells[s2.cellBelow]'hCb2Lt).keep3d =
                      (cells[s2.cellAbove]'hCa2Lt).keep3d :=
                    (vkab_bv32_zext_eq_zext hKb232 hKa232).mp hS2
                  dsimp only [s2] at hEq2
                  simp only [hEq2, ne_eq, not_true_eq_false, ↓reduceIte] at hSurv2
                  fsteps_straight; fjump
                  exact ⟨by rw [hSurv2, Nat.add_zero]; exact hpEq, hpLeM, hMem2⟩
            · rw [vkab_bv32_zext64_toNat _ hSd32] at hk2F; fsteps_straight
              floop_inv
                (inv := fun (p3, ()) m3 =>
                  p3.toNat ≤ mCnt.toNat ∧
                  (VkabJetSectorArrayAt sPtr secsNext ⋆ VkabU32x8Slots twPtr twCap ⋆
                   RestOut ⋆ Eq mR) m3)
                (μ := fun (p3, ()) => mCnt.toNat - p3.toNat)
              · fjump; exact ⟨Nat.zero_le _, hMem2⟩
              · rename_i m3 ihP3 hp3Le hMem3
                fsteps_straight; fguard => hp3 hp3F
                · have hp3Lt : p3.toNat < mCnt.toNat := hp3
                  have hp31 : (p3 + 1#64).toNat = p3.toNat + 1 := vkab_bv64_add1_toNat (by omega)
                  apply wp_join_group (ts := [i64, i64])
                    (P := fun (part, _sp, ()) mP => m3 = mP ∧ part.toNat < mCnt.toNat)
                  · rintro _Jpt ⟨part, spair, ⟨⟩⟩ _ ⟨rfl, hPartLt⟩
                    have hPSlot : totTw.toNat + p3.toNat < twCap := by omega
                    have hPartSlot : totTw.toNat + part.toNat < twCap := by omega
                    have hPOff3 := vkab_bv64_add_u32_mul twPtr totTw p3 32 (by omega)
                    have hPartOff := vkab_bv64_add_u32_mul twPtr totTw part 32 (by omega)
                    obtain ⟨st4, hT1⟩ := vkab_u32x8Slots_store hPSlot (fld := 4) (by decide)
                      (BitVec.truncate 32 part) (fperm% hMem3 : (VkabU32x8Slots twPtr twCap ⋆ _) m3)
                    obtain ⟨vSec, lSec⟩ := vkab_u32x8Slots_load hPartSlot (fld := 2) (by decide) hT1
                    obtain ⟨st5, hT2⟩ :=
                      vkab_u32x8Slots_store hPSlot (fld := 5) (by decide) vSec hT1
                    obtain ⟨st6, hT3⟩ := vkab_u32x8Slots_store hPSlot (fld := 6) (by decide)
                      (BitVec.truncate 32 spair) hT2
                    rw [← hPOff3] at st4 st5 st6 lSec hT3; rw [← hPartOff] at lSec
                    fsteps_straight; apply vkab_wp_store32 st4
                    fsteps_straight; apply vkab_wp_load32 lSec
                    fsteps_straight; apply vkab_wp_store32 st5
                    fsteps_straight; apply vkab_wp_store32 st6; fsteps_straight; fjump
                    · rw [show (p3 + 1).toNat = p3.toNat + 1 from hp31]; omega
                    · exact ⟨by rw [show (p3 + 1).toNat = p3.toNat + 1 from hp31]; omega,
                        by fperm hT3⟩
                  · intro _Jpt _hJpt; fsteps_straight; fguard => _ _
                    · fsteps_straight; fguard => hEvP hOdP
                      · have hPEv := vkab_pinch_mod2_eq0 hEvP; fsteps_straight; fjump
                        exact ⟨rfl, by rw [show (p3 + 1).toNat = p3.toNat + 1 from hp31]; omega⟩
                      · have hPPos : 0 < p3.toNat := by
                          have : p3.toNat ≠ 0 := fun h => hOdP (by rw [vkab_bv64_eq_ofNat h]; rfl)
                          omega
                        fsteps_straight; fjump
                        exact ⟨rfl, by rw [vkab_pinch_sub1_toNat hPPos]; omega⟩
                    · fsteps_straight; fguard => _ hPNe0
                      · fsteps_straight; fjump
                        exact ⟨rfl, by rw [vkab_pinch_sub1_toNat (by omega)]; omega⟩
                      · fsteps_straight; fguard => _ hP1NeM
                        · fsteps_straight; fjump
                          exact ⟨rfl, by rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega⟩
                        · have hP1LtM : p3.toNat + 1 < mCnt.toNat := by
                            have : p3.toNat + 1 ≠ mCnt.toNat := fun h => hP1NeM (by
                              apply BitVec.eq_of_toNat_eq; rw [hp31]; exact h)
                            omega
                          fsteps_straight; fguard => _ _
                          · fsteps_straight; fjump
                            exact ⟨rfl, by
                              rw [show (p3 + 1).toNat = p3.toNat + 1 from hp31]; exact hP1LtM⟩
                          · have hPPos : 0 < p3.toNat := by
                              have : p3.toNat ≠ 0 := fun h => hPNe0 (vkab_bv64_eq_ofNat h); omega
                            fsteps_straight; fjump
                            exact ⟨rfl, by rw [vkab_pinch_sub1_toNat hPPos]; omega⟩
                · fsteps_straight; fjump
                  · rw [show (b + 1).toNat = b.toNat + 1 from hb1]; omega
                  · have hTotAdd : (totTw + mCnt).toNat = totTw.toNat + mCnt.toNat := by
                      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                    have hSecAdd : (secSum + BitVec.setWidth 64 (BitVec.ofNat 32 sd)).toNat =
                        sf + sd := by
                      rw [BitVec.toNat_add, vkab_bv32_zext64_toNat _ hSd32, ← hSfE,
                          Nat.mod_eq_of_lt (by omega)]
                    rw [show (b + 1).toNat = b.toNat + 1 from hb1, hTotAdd, hSecAdd]
                    refine ⟨by omega, hSdBd, hTwNextLe, secsNext, hSortStep.1, hSortStep.2.2.2.2,
                      ?_, fun j hj hjL => ?_, ?_, hMem3⟩
                    · rw [hSortStep.2.2.2.1]; rw [← hSfE] at hDropEq
                      rw [← List.drop_drop, hDropEq, List.drop_drop]
                    · by_cases hjb : j = b.toNat
                      · subst hjb; exact Nat.le_refl _
                      · have := hPrevBd j (by omega) hjL; omega
                    · rw [vkab_pinch_outer_len hbLt hSortStep.2.1
                        (fun j hj hjL => by
                          have := hPrevBd j hj hjL; rw [← hSfE] at this; exact this)
                        rfl rfl, ← hTwLen, ← hmCntEq]
    · rw [← hBLen] at hbF
      have hbEq : b.toNat = brs.length := by omega
      fsteps_straight; fguard => _ hSsEq; · exact hF6.val ml
      have hSsEnd : secSum.toNat = secs.length := by
        have := congrArg BitVec.toNat hSsEq; rwa [vkab_bv64_ofNat_toNat hSec64] at this
      rw [hbEq, List.take_of_length_le (Nat.le_refl _)] at hSortPrev hTwLen
      rw [hSsEnd, List.take_of_length_le (by omega)] at hSortPrev
      dsimp only [RestOut] at hMemB
      obtain ⟨stTw, hmFin⟩ := vkab_word64Slots_one_store totTw
        (fperm% hMemB : (VkabWord64Slots (outPtr + 16#64) 1 ⋆ _) ml)
      fsteps_straight; apply vkab_wp_store64 stTw; fsteps_straight
      have hTotBv := vkab_bv64_eq_ofNat hTwLen
      let Rfin := VkabU32x8Slots twPtr twCap ⋆ cell64 outPtr twPtr ⋆
        cell64 (outPtr + 8#64) (BitVec.ofNat 64 twCap) ⋆
        cell64 (outPtr + 24#64) (BitVec.ofNat 64 secs.length) ⋆ R
      have hThaw := vkab_thaw_eq hRm (fperm% hmFin :
        ((VkabJetSectorArrayAt sPtr secsCur ⋆ cell64 (outPtr + 16#64) totTw ⋆
          (VkabU32x8Slots twPtr twCap ⋆ cell64 outPtr twPtr ⋆
           cell64 (outPtr + 8#64) (BitVec.ofNat 64 twCap) ⋆
           cell64 (outPtr + 24#64) (BitVec.ofNat 64 secs.length))) ⋆ Eq mR) _)
      exact hHold.val 1#64 _ (Or.inl rfl) (fun _ =>
        ⟨secsCur, hSortPrev, by omega, Rfin, by rw [← hTotBv]; fperm hThaw⟩)

#assert_std3 vkab_decompose_branch_pinches_wp

end LeanQbe.T.Examples.BRep.Proofs
