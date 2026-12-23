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
# FrameCalc V2.10 Fast-Path 3-Cell Complex WP Proof (`16`)
  (`BRep/Proofs/VKernelAnalyticBoolFastWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 450` lines) WP proof for:
16. `vkab_fast_build_cells_and_walls_wp`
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
    {scrPtr : BitVec 64} {scrCap op nSurfsAll cCap pCap bCap : Nat}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hNot : ¬ VkabFastBuildValid solA solB wits patches scrCap op nSurfsAll cCap pCap bCap) :
    VkabFastBuildPost rc outPtr cPtr poPtr bfPtr solA solB wits patches scrPtr
      scrCap op nSurfsAll cCap pCap bCap R m' :=
  ⟨⟨fun h => absurd h hne, fun hv => absurd hv hNot⟩, fun h => absurd h hne⟩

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
      ¬ (VkabSolidDescValid sol ∧ vkabInCoord pt.x ∧ vkabInCoord pt.y ∧ vkabInCoord pt.z ∧
        sol.nodes.length ≤ scrCap) →
      wp Γ Q X (k (rc, ())) m')
    (hOk : ∀ m' : Mem 64,
      (VkabSolidDescValid sol ∧ vkabInCoord pt.x ∧ vkabInCoord pt.y ∧ vkabInCoord pt.z ∧
        sol.nodes.length ≤ scrCap) →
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
  · intro rc m' hDisj hFwd _ hOnOk
    rcases hDisj with rfl | rfl | rfl
    · obtain ⟨hSV, hx, hy, hz, hLe, hm'⟩ := hOnOk rfl
      have hLeN : sol.nodes.length ≤ scrCap := by rwa [vkab_bv64_ofNat_toNat hSC64] at hLe
      dsimp only [Rtail] at hm'; simp only [hLeN, ↓reduceIte] at hm'
      have hEq : scrCap = sol.nodes.length + (scrCap - sol.nodes.length) := by omega
      apply hOk m' ⟨hSV, hx, hy, hz, hLeN⟩; rw [hEq, vkab_word64Slots_append]; fperm hm'
    · exact hFail 3#64 m' (Or.inl rfl) fun ⟨hSV, hx, hy, hz, hLeN⟩ =>
        absurd (hFwd ⟨hSV, hx, hy, hz, by rwa [vkab_bv64_ofNat_toNat hSC64]⟩).1 (by decide)
    · exact hFail 5#64 m' (Or.inr rfl) fun ⟨hSV, hx, hy, hz, hLeN⟩ =>
        absurd (hFwd ⟨hSV, hx, hy, hz, by rwa [vkab_bv64_ofNat_toNat hSC64]⟩).1 (by decide)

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
    {patches : List VkabPatchInModel} {scrCap op nSurfsAll cCap pCap bCap : Nat}
    {outN canc : BitVec 64} {R : Mem 64 → Prop} {m2 mR : Mem 64}
    (hRm : R mR)
    (hValid : VkabFastBuildValid solA solB wits patches scrCap op nSurfsAll cCap pCap bCap)
    (hOutEq : outN.toNat =
      (vkabFastExtractBnd (vkabFastBuildCells solA solB op wits) patches).length)
    (hSumEq : outN.toNat + canc.toNat = patches.length)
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
    VkabFastBuildPost 1#64 outPtr cPtr poPtr bfPtr solA solB wits patches scrPtr
      scrCap op nSurfsAll cCap pCap bCap R mF2 := by
  have hOutSplit : VkabWord64Slots (outPtr + 48#64) 2 =
      (VkabWord64Slots (outPtr + 48#64) 1 ⋆ VkabWord64Slots (outPtr + 56#64) 1) := by
    have := vkab_word64Slots_append (outPtr + 48#64) 1 1
    rw [BitVec.add_assoc, show (48#64 : BitVec 64) + 8#64 = 56#64 from rfl] at this; exact this
  dsimp only at hMem2
  rw [hOutSplit, show VkabWord64Slots (poPtr + BitVec.ofNat 64 (64 * patches.length)) 0 =
    emp from rfl] at hMem2
  obtain ⟨stBnd, hmF1⟩ := vkab_word64Slots_one_store outN
    (fperm% hMem2 : (VkabWord64Slots (outPtr + 48#64) 1 ⋆ _) m2)
  obtain ⟨stCnc, hmF2⟩ := vkab_word64Slots_one_store canc
    (fperm% hmF1 : (VkabWord64Slots (outPtr + 56#64) 1 ⋆ _) _)
  refine ⟨stBnd, stCnc, ⟨fun _ => hValid, fun _ => rfl⟩, fun _ => ?_⟩
  have hOutBv := vkab_bv64_eq_ofNat hOutEq
  have hCncBv : canc = BitVec.ofNat 64
      (patches.length -
        (vkabFastExtractBnd (vkabFastBuildCells solA solB op wits) patches).length) :=
    vkab_bv64_eq_ofNat (by omega)
  have hFin := vkab_thaw_eq hRm (fperm% hmF2 :
    ((cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 cCap) ⋆
      cell64 (outPtr + 16#64) poPtr ⋆ cell64 (outPtr + 24#64) (BitVec.ofNat 64 pCap) ⋆
      cell64 (outPtr + 32#64) bfPtr ⋆ cell64 (outPtr + 40#64) (BitVec.ofNat 64 bCap) ⋆
      cell64 (outPtr + 48#64) outN ⋆ cell64 (outPtr + 56#64) canc ⋆
      VkabQcsgCellArrayAt cPtr (vkabFastBuildCells solA solB op wits) ⋆
      VkabQcsgPatchArrayAt poPtr
        (patches.map (vkabFastUpdatePatch (vkabFastBuildCells solA solB op wits))) ⋆
      VkabQcsgOutFaceArrayAt bfPtr
        (vkabFastExtractBnd (vkabFastBuildCells solA solB op wits) patches) ⋆
      VkabWord64Slots (bfPtr + BitVec.ofNat 64 (64 * outN.toNat))
        (8 * (patches.length - outN.toNat)) ⋆
      VkabWord64Slots scrPtr scrCap) ⋆ Eq mR) _)
  dsimp only; rw [← hOutBv, ← hCncBv, ← hOutEq]; fperm hFin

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

public theorem vkab_bv64_ne0_contra {a : Nat} (ha : a < 2 ^ 64)
    (h0 : BitVec.ofNat 64 a = 0#64) (hpos : 0 < a) : False := by
  have := congrArg BitVec.toNat h0; rw [vkab_bv64_ofNat_toNat ha] at this
  change a = 0 at this; omega

public theorem vkab_bv64_lt_contra {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hlt : (BitVec.ofNat 64 a).toNat < (BitVec.ofNat 64 b).toNat) (hle : b ≤ a) : False := by
  rw [vkab_bv64_ofNat_toNat ha, vkab_bv64_ofNat_toNat hb] at hlt; omega

private theorem vkab_fast_cls_fail {solA solB : VkabSolidDescModel}
    {wits : List VkabCellWitnessModel} {patches : List VkabPatchInModel}
    {scrCap op nSurfsAll cCap pCap bCap c : Nat} (hcLt : c < wits.length) (hcPos : 0 < c) :
    (¬ (VkabSolidDescValid solA ∧ vkabInCoord (wits[c]'hcLt).wit.x ∧
        vkabInCoord (wits[c]'hcLt).wit.y ∧ vkabInCoord (wits[c]'hcLt).wit.z ∧
        solA.nodes.length ≤ scrCap) →
      ¬ VkabFastBuildValid solA solB wits patches scrCap op nSurfsAll cCap pCap bCap) ∧
    (¬ (VkabSolidDescValid solB ∧ vkabInCoord (wits[c]'hcLt).wit.x ∧
        vkabInCoord (wits[c]'hcLt).wit.y ∧ vkabInCoord (wits[c]'hcLt).wit.z ∧
        solB.nodes.length ≤ scrCap) →
      ¬ VkabFastBuildValid solA solB wits patches scrCap op nSurfsAll cCap pCap bCap) :=
  ⟨fun hN hV => by
    obtain ⟨hA, _, hLA, _, hx, hy, hz, _, _⟩ := (hV.2.2.2.2.2.2.2.2.2.2.1 c hcLt).2.2 hcPos
    exact hN ⟨hA, hx, hy, hz, hLA⟩,
   fun hN hV => by
    obtain ⟨_, hB, _, hLB, hx, hy, hz, _, _⟩ := (hV.2.2.2.2.2.2.2.2.2.2.1 c hcLt).2.2 hcPos
    exact hN ⟨hB, hx, hy, hz, hLB⟩⟩

private theorem vkab_fast_cls2_fail {solA solB : VkabSolidDescModel}
    {wits : List VkabCellWitnessModel} {patches : List VkabPatchInModel}
    {scrCap op nSurfsAll cCap pCap bCap c : Nat} (hcLt : c < wits.length) (hcPos : 0 < c) :
    (BitVec.ofNat 64 (vkabClassifyPointCsg solA (wits[c]'hcLt).wit) = 2#64 →
      ¬ VkabFastBuildValid solA solB wits patches scrCap op nSurfsAll cCap pCap bCap) ∧
    (BitVec.ofNat 64 (vkabClassifyPointCsg solB (wits[c]'hcLt).wit) = 2#64 →
      ¬ VkabFastBuildValid solA solB wits patches scrCap op nSurfsAll cCap pCap bCap) :=
  ⟨fun h2 hV => by
    have h1 := ((hV.2.2.2.2.2.2.2.2.2.2.1 c hcLt).2.2 hcPos).2.2.2.2.2.2.2.1
    have ht := congrArg BitVec.toNat h2
    rw [vkab_bv64_ofNat_toNat
      (Nat.lt_of_le_of_lt (vkab_classifyPointCsg_le2 _ _) (by decide))] at ht
    change _ = 2 at ht; omega,
   fun h2 hV => by
    have h1 := ((hV.2.2.2.2.2.2.2.2.2.2.1 c hcLt).2.2 hcPos).2.2.2.2.2.2.2.2
    have ht := congrArg BitVec.toNat h2
    rw [vkab_bv64_ofNat_toNat
      (Nat.lt_of_le_of_lt (vkab_classifyPointCsg_le2 _ _) (by decide))] at ht
    change _ = 2 at ht; omega⟩

private def VkabFastWitOk (solA solB : VkabSolidDescModel) (wits : List VkabCellWitnessModel)
    (scrCap k : Nat) (hk : k < wits.length) : Prop :=
  let wc := wits[k]'hk
  wc.cellId = k ∧ wc.isUnbounded = (if k = 0 then 1 else 0) ∧
  (0 < k → VkabSolidDescValid solA ∧ VkabSolidDescValid solB ∧
    solA.nodes.length ≤ scrCap ∧ solB.nodes.length ≤ scrCap ∧
    vkabInCoord wc.wit.x ∧ vkabInCoord wc.wit.y ∧ vkabInCoord wc.wit.z ∧
    vkabClassifyPointCsg solA wc.wit ≤ 1 ∧ vkabClassifyPointCsg solB wc.wit ≤ 1)

private def VkabFastPatOk (nCells nSurfsAll : Nat) (patches : List VkabPatchInModel)
    (k : Nat) (hk : k < patches.length) : Prop :=
  let pf := patches[k]'hk
  pf.faceId = k ∧ pf.cellPos < nCells ∧ pf.cellNeg < nCells ∧
  pf.cellPos ≠ pf.cellNeg ∧ pf.origShell ≤ 1 ∧ pf.surfId < nSurfsAll ∧ pf.coincOwner ≤ 1 ∧
  (pf.coincSense = 0 ∨ pf.coincSense = 1 ∨ pf.coincSense = -1)

private theorem vkab_fast_hdr_contra {solA solB : VkabSolidDescModel}
    {wits : List VkabCellWitnessModel} {patches : List VkabPatchInModel}
    {scrCap op nSurfsAll cCap pCap bCap : Nat} (hOp64 : op < 2 ^ 64)
    (hW64 : wits.length < 2 ^ 64) (hP64 : patches.length < 2 ^ 64) (hNS64 : nSurfsAll < 2 ^ 64)
    (hcC64 : cCap < 2 ^ 64) (hpC64 : pCap < 2 ^ 64) (hbC64 : bCap < 2 ^ 64) :
    let V := VkabFastBuildValid solA solB wits patches scrCap op nSurfsAll cCap pCap bCap
    ((2#64 : BitVec 64).toNat < (BitVec.ofNat 64 op).toNat → ¬ V) ∧
    ((BitVec.ofNat 64 wits.length).toNat < (2#64 : BitVec 64).toNat → ¬ V) ∧
    ((4096#64 : BitVec 64).toNat < (BitVec.ofNat 64 wits.length).toNat → ¬ V) ∧
    (BitVec.ofNat 64 patches.length = 0#64 → ¬ V) ∧
    ((16384#64 : BitVec 64).toNat < (BitVec.ofNat 64 patches.length).toNat → ¬ V) ∧
    (BitVec.ofNat 64 nSurfsAll = 0#64 → ¬ V) ∧
    ((16384#64 : BitVec 64).toNat < (BitVec.ofNat 64 nSurfsAll).toNat → ¬ V) ∧
    ((BitVec.ofNat 64 cCap).toNat < (BitVec.ofNat 64 wits.length).toNat → ¬ V) ∧
    ((BitVec.ofNat 64 pCap).toNat < (BitVec.ofNat 64 patches.length).toNat → ¬ V) ∧
    ((BitVec.ofNat 64 bCap).toNat < (BitVec.ofNat 64 patches.length).toNat → ¬ V) :=
  ⟨fun h0 hV => vkab_bv64_lt_contra (by decide) hOp64 h0 hV.1,
   fun h0 hV => vkab_bv64_lt_contra hW64 (by decide) h0 hV.2.1,
   fun h0 hV => vkab_bv64_lt_contra (by decide) hW64 h0 hV.2.2.1,
   fun h0 hV => vkab_bv64_ne0_contra hP64 h0 hV.2.2.2.1,
   fun h0 hV => vkab_bv64_lt_contra (by decide) hP64 h0 hV.2.2.2.2.1,
   fun h0 hV => vkab_bv64_ne0_contra hNS64 h0 hV.2.2.2.2.2.1,
   fun h0 hV => vkab_bv64_lt_contra (by decide) hNS64 h0 hV.2.2.2.2.2.2.1,
   fun h0 hV => vkab_bv64_lt_contra hcC64 hW64 h0 hV.2.2.2.2.2.2.2.1,
   fun h0 hV => vkab_bv64_lt_contra hpC64 hP64 h0 hV.2.2.2.2.2.2.2.2.1,
   fun h0 hV => vkab_bv64_lt_contra hbC64 hP64 h0 hV.2.2.2.2.2.2.2.2.2.1⟩

private theorem vkab_fast_bnd_len_step {cellsAll : List QcsgCellModel}
    {patches : List VkabPatchInModel} {f outN : Nat} (hfLt : f < patches.length)
    (hOutEq : outN = (vkabFastExtractBnd cellsAll (patches.take f)).length)
    (hNotCanc : ¬ ((cellsAll.getD (patches[f]'hfLt).cellPos default).kept =
      (cellsAll.getD (patches[f]'hfLt).cellNeg default).kept ∨
      ((patches[f]'hfLt).coincSense ≠ 0 ∧ (patches[f]'hfLt).coincOwner = 1))) :
    (vkabFastExtractBnd cellsAll (patches.take (f + 1))).length = outN + 1 := by
  have hS := vkab_fast_extract_bnd_step cellsAll patches hfLt
  simp only [hNotCanc, ↓reduceIte] at hS
  rw [hS, List.length_append, List.length_singleton, hOutEq]

private theorem vkab_fast_bnd_same_step {cellsAll : List QcsgCellModel}
    {patches : List VkabPatchInModel} {f : Nat} (hfLt : f < patches.length)
    (hCanc : (cellsAll.getD (patches[f]'hfLt).cellPos default).kept =
      (cellsAll.getD (patches[f]'hfLt).cellNeg default).kept ∨
      ((patches[f]'hfLt).coincSense ≠ 0 ∧ (patches[f]'hfLt).coincOwner = 1)) :
    vkabFastExtractBnd cellsAll (patches.take (f + 1)) =
      vkabFastExtractBnd cellsAll (patches.take f) := by
  have hS := vkab_fast_extract_bnd_step cellsAll patches hfLt
  simp only [hCanc, ↓reduceIte] at hS; exact hS

private theorem vkab_fast_cls_merge {cPtr scrPtr : BitVec 64} {scrCap c : Nat}
    {solA solB : VkabSolidDescModel} {wits : List VkabCellWitnessModel}
    {P : Mem 64 → Prop} {mR mB : Mem 64} (hcLt : c < wits.length)
    (hWidEq : (wits[c]'hcLt).cellId = c)
    (hUnbCanon : (wits[c]'hcLt).isUnbounded = (if c = 0 then 1 else 0))
    (hUnb0 : (wits[c]'hcLt).isUnbounded = 0)
    (hOkA : VkabSolidDescValid solA ∧ vkabInCoord (wits[c]'hcLt).wit.x ∧
      vkabInCoord (wits[c]'hcLt).wit.y ∧ vkabInCoord (wits[c]'hcLt).wit.z ∧
      solA.nodes.length ≤ scrCap)
    (hOkB : VkabSolidDescValid solB ∧ vkabInCoord (wits[c]'hcLt).wit.x ∧
      vkabInCoord (wits[c]'hcLt).wit.y ∧ vkabInCoord (wits[c]'hcLt).wit.z ∧
      solB.nodes.length ≤ scrCap)
    (hAne2 : BitVec.ofNat 64 (vkabClassifyPointCsg solA (wits[c]'hcLt).wit) ≠ 2#64)
    (hBne2 : BitVec.ofNat 64 (vkabClassifyPointCsg solB (wits[c]'hcLt).wit) ≠ 2#64)
    (hC8 : cPtr + BitVec.ofNat 64 c * 64 + 8 = cPtr + BitVec.ofNat 64 (64 * c) + 8#64)
    (hC16 : cPtr + BitVec.ofNat 64 c * 64 + 16 = cPtr + BitVec.ofNat 64 (64 * c) + 16#64)
    (hmB : (VkabWord64Slots scrPtr scrCap ⋆
      cell64 (cPtr + BitVec.ofNat 64 c * 64 + 16)
        (BitVec.ofNat 64 (vkabClassifyPointCsg solB (wits[c]'hcLt).wit)) ⋆
      cell64 (cPtr + BitVec.ofNat 64 c * 64 + 8)
        (BitVec.ofNat 64 (vkabClassifyPointCsg solA (wits[c]'hcLt).wit)) ⋆
      VkabWord64Slots (cPtr + BitVec.ofNat 64 (64 * c)) 1 ⋆
      VkabWord64Slots (cPtr + BitVec.ofNat 64 (64 * c) + 24#64) 1 ⋆
      VkabWord64Slots (cPtr + BitVec.ofNat 64 (64 * c) + 32#64) 1 ⋆
      VkabWord64Slots (cPtr + BitVec.ofNat 64 (64 * c) + 40#64) 1 ⋆
      VkabWord64Slots (cPtr + BitVec.ofNat 64 (64 * c) + 48#64) 1 ⋆
      VkabWord64Slots (cPtr + BitVec.ofNat 64 (64 * c) + 56#64) 1 ⋆ P ⋆ Eq mR) mB) :
    let wc := wits[c]'hcLt
    let iA := if wc.isUnbounded = 1 then 0 else vkabClassifyPointCsg solA wc.wit
    let iB := if wc.isUnbounded = 1 then 0 else vkabClassifyPointCsg solB wc.wit
    (BitVec.ofNat 64 (vkabClassifyPointCsg solA wc.wit) = BitVec.ofNat 64 iA ∧
     BitVec.ofNat 64 (vkabClassifyPointCsg solB wc.wit) = BitVec.ofNat 64 iB ∧
     iA ≤ 1 ∧ iB ≤ 1 ∧ VkabFastWitOk solA solB wits scrCap c hcLt) ∧
    (VkabWord64Slots (cPtr + BitVec.ofNat 64 (64 * c)) 8 ⋆
     VkabWord64Slots scrPtr scrCap ⋆ P ⋆ Eq mR) mB := by
  have hA1 := vkab_fast_cls_le1 hAne2; have hB1 := vkab_fast_cls_le1 hBne2
  have hmB2 := vkab_word64Slots_of_cell64 (fperm% (vkab_word64Slots_of_cell64
    (fperm% hmB : (cell64 (cPtr + BitVec.ofNat 64 c * 64 + 8) _ ⋆ _) mB)) :
    (cell64 (cPtr + BitVec.ofNat 64 c * 64 + 16) _ ⋆ _) mB)
  rw [hC8, hC16] at hmB2
  exact ⟨⟨by simp [hUnb0], by simp [hUnb0], by simp [hUnb0]; exact hA1,
    by simp [hUnb0]; exact hB1, ⟨hWidEq, hUnbCanon, fun _ => ⟨hOkA.1, hOkB.1, hOkA.2.2.2.2,
      hOkB.2.2.2.2, hOkA.2.1, hOkA.2.2.1, hOkA.2.2.2.1, hA1, hB1⟩⟩⟩,
    by rw [vkab_word64Slots_split8_eq (cPtr + BitVec.ofNat 64 (64 * c))]; fperm hmB2⟩

private theorem vkab_fast_fits_of_ge {witsLen patsLen cCap pCap bCap : Nat}
    (hW64 : witsLen < 2 ^ 64) (hP64 : patsLen < 2 ^ 64) (hcC64 : cCap < 2 ^ 64)
    (hpC64 : pCap < 2 ^ 64) (hbC64 : bCap < 2 ^ 64)
    (hCcGe : (BitVec.ofNat 64 witsLen).toNat ≤ (BitVec.ofNat 64 cCap).toNat)
    (hPcGe : (BitVec.ofNat 64 patsLen).toNat ≤ (BitVec.ofNat 64 pCap).toNat)
    (hBcGe : (BitVec.ofNat 64 patsLen).toNat ≤ (BitVec.ofNat 64 bCap).toNat) :
    witsLen ≤ cCap ∧ patsLen ≤ pCap ∧ patsLen ≤ bCap := by
  rw [vkab_bv64_ofNat_toNat hcC64, vkab_bv64_ofNat_toNat hW64] at hCcGe
  rw [vkab_bv64_ofNat_toNat hpC64, vkab_bv64_ofNat_toNat hP64] at hPcGe
  rw [vkab_bv64_ofNat_toNat hbC64, vkab_bv64_ofNat_toNat hP64] at hBcGe
  exact ⟨hCcGe, hPcGe, hBcGe⟩

private theorem vkab_fast_coinc_contra {solA solB : VkabSolidDescModel}
    {wits : List VkabCellWitnessModel} {patches : List VkabPatchInModel}
    {scrCap op nSurfsAll cCap pCap bCap f : Nat} (hfLt : f < patches.length)
    (hN0 : BitVec.ofInt 64 (patches[f]'hfLt).coincSense ≠ 0#64)
    (hN1 : BitVec.ofInt 64 (patches[f]'hfLt).coincSense ≠ 1#64)
    (hNm1 : BitVec.ofInt 64 (patches[f]'hfLt).coincSense ≠ BitVec.ofInt 64 (-1)) :
    ¬ VkabFastBuildValid solA solB wits patches scrCap op nSurfsAll cCap pCap bCap := fun hV => by
  rcases (hV.2.2.2.2.2.2.2.2.2.2.2 f hfLt).2.2.2.2.2.2.2 with h | h | h
  · exact hN0 (by rw [h]; rfl)
  · exact hN1 (by rw [h]; rfl)
  · exact hNm1 (by rw [h])

private theorem vkab_fast_patch_norm {nSurfsAll : Nat} {wits : List VkabCellWitnessModel}
    {patches : List VkabPatchInModel} {f : BitVec 64} (hfLt : f.toNat < patches.length)
    (hW64 : wits.length < 2 ^ 64) (hNS64 : nSurfsAll < 2 ^ 64)
    (hF64 : (patches[f.toNat]'hfLt).faceId < 2 ^ 64)
    (hS64 : (patches[f.toNat]'hfLt).surfId < 2 ^ 64)
    (hCp64 : (patches[f.toNat]'hfLt).cellPos < 2 ^ 64)
    (hCn64 : (patches[f.toNat]'hfLt).cellNeg < 2 ^ 64)
    (hOsh64 : (patches[f.toNat]'hfLt).origShell < 2 ^ 64)
    (hCo64 : (patches[f.toNat]'hfLt).coincOwner < 2 ^ 64)
    (hFIdE : BitVec.ofNat 64 (patches[f.toNat]'hfLt).faceId = f)
    (hCpLt : (BitVec.ofNat 64 (patches[f.toNat]'hfLt).cellPos).toNat <
      (BitVec.ofNat 64 wits.length).toNat)
    (hCnLt : (BitVec.ofNat 64 (patches[f.toNat]'hfLt).cellNeg).toNat <
      (BitVec.ofNat 64 wits.length).toNat)
    (hCpNeCn : BitVec.ofNat 64 (patches[f.toNat]'hfLt).cellPos ≠
      BitVec.ofNat 64 (patches[f.toNat]'hfLt).cellNeg)
    (hOshLe : (BitVec.ofNat 64 (patches[f.toNat]'hfLt).origShell).toNat ≤ (1#64 : BitVec 64).toNat)
    (hSidLt : (BitVec.ofNat 64 (patches[f.toNat]'hfLt).surfId).toNat <
      (BitVec.ofNat 64 nSurfsAll).toNat)
    (hCoLe : (BitVec.ofNat 64 (patches[f.toNat]'hfLt).coincOwner).toNat ≤
      (1#64 : BitVec 64).toNat) :
    let pf := patches[f.toNat]'hfLt
    pf.faceId = f.toNat ∧ pf.cellPos < wits.length ∧ pf.cellNeg < wits.length ∧
    pf.cellPos ≠ pf.cellNeg ∧ pf.origShell ≤ 1 ∧ pf.surfId < nSurfsAll ∧ pf.coincOwner ≤ 1 := by
  rw [vkab_bv64_ofNat_toNat hCp64, vkab_bv64_ofNat_toNat hW64] at hCpLt
  rw [vkab_bv64_ofNat_toNat hCn64, vkab_bv64_ofNat_toNat hW64] at hCnLt
  rw [vkab_bv64_ofNat_toNat hOsh64] at hOshLe; rw [vkab_bv64_ofNat_toNat hCo64] at hCoLe
  rw [vkab_bv64_ofNat_toNat hS64, vkab_bv64_ofNat_toNat hNS64] at hSidLt
  have hFidEq : (patches[f.toNat]'hfLt).faceId = f.toNat := by
    have := congrArg BitVec.toNat hFIdE; rwa [vkab_bv64_ofNat_toNat hF64] at this
  exact ⟨hFidEq, hCpLt, hCnLt, fun h => hCpNeCn (by rw [h]), hOshLe, hSidLt, hCoLe⟩

private theorem vkab_fast_coinc_val {cs : Int} (hCs64 : vkabInI64 cs) :
    (BitVec.ofInt 64 cs = 0#64 → cs = 0) ∧
    (BitVec.ofInt 64 cs = 1#64 → cs = 1) ∧
    (BitVec.ofInt 64 cs = BitVec.ofInt 64 (-1) → cs = -1) :=
  ⟨fun h => (vkab_bv64_ofInt_eq_iff hCs64 (by unfold vkabInI64; omega)).mp h,
   fun h => (vkab_bv64_ofInt_eq_iff hCs64 (by unfold vkabInI64; omega)).mp h,
   fun h => (vkab_bv64_ofInt_eq_iff hCs64 (by unfold vkabInI64; omega)).mp h⟩

private theorem vkab_fast_hdr_norm {op nSurfsAll witsLen patsLen cCap pCap bCap : Nat}
    (hOp64 : op < 2 ^ 64) (hNS64 : nSurfsAll < 2 ^ 64) (hW64 : witsLen < 2 ^ 64)
    (hP64 : patsLen < 2 ^ 64) (hcC64 : cCap < 2 ^ 64) (hpC64 : pCap < 2 ^ 64)
    (hbC64 : bCap < 2 ^ 64)
    (hOpLe : (BitVec.ofNat 64 op).toNat ≤ (2#64 : BitVec 64).toNat)
    (hNcGe : (2#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 witsLen).toNat)
    (hNcLe : (BitVec.ofNat 64 witsLen).toNat ≤ (4096#64 : BitVec 64).toNat)
    (hNpPos : BitVec.ofNat 64 patsLen ≠ 0#64)
    (hNpLe : (BitVec.ofNat 64 patsLen).toNat ≤ (16384#64 : BitVec 64).toNat)
    (hNsPos : BitVec.ofNat 64 nSurfsAll ≠ 0#64)
    (hNsLe : (BitVec.ofNat 64 nSurfsAll).toNat ≤ (16384#64 : BitVec 64).toNat)
    (hCcGe : (BitVec.ofNat 64 witsLen).toNat ≤ (BitVec.ofNat 64 cCap).toNat)
    (hPcGe : (BitVec.ofNat 64 patsLen).toNat ≤ (BitVec.ofNat 64 pCap).toNat)
    (hBcGe : (BitVec.ofNat 64 patsLen).toNat ≤ (BitVec.ofNat 64 bCap).toNat) :
    op ≤ 2 ∧ 2 ≤ witsLen ∧ witsLen ≤ 4096 ∧ 0 < patsLen ∧ patsLen ≤ 16384 ∧
    0 < nSurfsAll ∧ nSurfsAll ≤ 16384 ∧ witsLen ≤ cCap ∧ patsLen ≤ pCap ∧ patsLen ≤ bCap := by
  rw [vkab_bv64_ofNat_toNat hOp64] at hOpLe; rw [vkab_bv64_ofNat_toNat hNS64] at hNsLe
  rw [vkab_bv64_ofNat_toNat hW64] at hNcGe hNcLe; rw [vkab_bv64_ofNat_toNat hP64] at hNpLe
  have hNpGt0 : 0 < patsLen :=
    Classical.byContradiction fun h => hNpPos (by simp [show patsLen = 0 by omega])
  have hNsGt0 : 0 < nSurfsAll :=
    Classical.byContradiction fun h => hNsPos (by simp [show nSurfsAll = 0 by omega])
  have hF := vkab_fast_fits_of_ge hW64 hP64 hcC64 hpC64 hbC64 hCcGe hPcGe hBcGe
  exact ⟨hOpLe, hNcGe, hNcLe, hNpGt0, hNpLe, hNsGt0, hNsLe, hF.1, hF.2.1, hF.2.2⟩

private theorem vkab_fast_ori_branch {cellsAll : List QcsgCellModel} {pf : VkabPatchInModel}
    {hCpLt : pf.cellPos < cellsAll.length} (hKp1 : (cellsAll[pf.cellPos]'hCpLt).kept ≤ 1)
    (hKpD : (cellsAll.getD pf.cellPos default).kept = (cellsAll[pf.cellPos]'hCpLt).kept) :
    let kpV := (cellsAll.getD pf.cellPos default).kept
    let ori : Int := if kpV = 1 then -1 else 1
    let cIn := if kpV = 1 then pf.cellPos else pf.cellNeg
    let cOut := if kpV = 1 then pf.cellNeg else pf.cellPos
    (BitVec.ofNat 64 (cellsAll[pf.cellPos]'hCpLt).kept = 1#64 →
      BitVec.ofInt 64 (-1) = BitVec.ofInt 64 ori ∧
      BitVec.ofNat 64 pf.cellPos = BitVec.ofNat 64 cIn ∧
      BitVec.ofNat 64 pf.cellNeg = BitVec.ofNat 64 cOut) ∧
    (BitVec.ofNat 64 (cellsAll[pf.cellPos]'hCpLt).kept ≠ 1#64 →
      1#64 = BitVec.ofInt 64 ori ∧
      BitVec.ofNat 64 pf.cellNeg = BitVec.ofNat 64 cIn ∧
      BitVec.ofNat 64 pf.cellPos = BitVec.ofNat 64 cOut) := by
  refine ⟨fun hK1 => ?_, fun hK0 => ?_⟩
  · have h1 : (cellsAll.getD pf.cellPos default).kept = 1 := by
      rw [hKpD]; have := congrArg BitVec.toNat hK1
      rwa [vkab_bv64_ofNat_toNat (Nat.lt_of_le_of_lt hKp1 (by decide))] at this
    exact ⟨by simp only [h1, ↓reduceIte], by simp only [h1, ↓reduceIte],
      by simp only [h1, ↓reduceIte]⟩
  · have h0 : (cellsAll.getD pf.cellPos default).kept ≠ 1 := fun h => by
      rw [hKpD] at h; exact hK0 (by rw [h])
    exact ⟨by simp only [h0, ↓reduceIte]; rfl, by simp only [h0, ↓reduceIte],
      by simp only [h0, ↓reduceIte]⟩

private theorem vkab_fast_coinc_canc_ok {cellsAll : List QcsgCellModel} {pf : VkabPatchInModel}
    {hCpLt : pf.cellPos < cellsAll.length} {hCnLt : pf.cellNeg < cellsAll.length}
    (hCo64 : pf.coincOwner < 2 ^ 64) (hCs64 : vkabInI64 pf.coincSense)
    (hKpD : (cellsAll.getD pf.cellPos default).kept = (cellsAll[pf.cellPos]'hCpLt).kept)
    (hKnD : (cellsAll.getD pf.cellNeg default).kept = (cellsAll[pf.cellNeg]'hCnLt).kept)
    (hNeK : (cellsAll[pf.cellPos]'hCpLt).kept ≠ (cellsAll[pf.cellNeg]'hCnLt).kept) :
    let C := (cellsAll.getD pf.cellPos default).kept =
      (cellsAll.getD pf.cellNeg default).kept ∨ (pf.coincSense ≠ 0 ∧ pf.coincOwner = 1)
    (BitVec.ofInt 64 pf.coincSense ≠ 0#64 → BitVec.ofNat 64 pf.coincOwner = 1#64 → C) ∧
    (BitVec.ofNat 64 pf.coincOwner ≠ 1#64 → ¬ C) ∧
    (BitVec.ofInt 64 pf.coincSense = 0#64 → ¬ C) := by
  refine ⟨fun hCsNe hCo1 => Or.inr ⟨fun h => hCsNe (by rw [h]; rfl), ?_⟩, fun hCoNe => ?_,
    fun hCs0 => ?_⟩
  · have := congrArg BitVec.toNat hCo1; rwa [vkab_bv64_ofNat_toNat hCo64] at this
  · rw [hKpD, hKnD]; rintro (h | ⟨_, h1⟩); exact hNeK h; exact hCoNe (by rw [h1])
  · rw [hKpD, hKnD]; rintro (h | ⟨hN, _⟩); exact hNeK h
    exact hN ((vkab_fast_coinc_val hCs64).1 hCs0)

private theorem vkab_fast_pat_contra {solA solB : VkabSolidDescModel}
    {wits : List VkabCellWitnessModel} {patches : List VkabPatchInModel}
    {scrCap op nSurfsAll cCap pCap bCap : Nat} {f : BitVec 64} (hfLt : f.toNat < patches.length)
    (hW64 : wits.length < 2 ^ 64) (hNS64 : nSurfsAll < 2 ^ 64)
    (hS64 : (patches[f.toNat]'hfLt).surfId < 2 ^ 64)
    (hCp64 : (patches[f.toNat]'hfLt).cellPos < 2 ^ 64)
    (hCn64 : (patches[f.toNat]'hfLt).cellNeg < 2 ^ 64)
    (hOsh64 : (patches[f.toNat]'hfLt).origShell < 2 ^ 64)
    (hCo64 : (patches[f.toNat]'hfLt).coincOwner < 2 ^ 64) :
    let pf := patches[f.toNat]'hfLt
    let V := VkabFastBuildValid solA solB wits patches scrCap op nSurfsAll cCap pCap bCap
    (BitVec.ofNat 64 pf.faceId ≠ f → ¬ V) ∧
    ((BitVec.ofNat 64 wits.length).toNat ≤ (BitVec.ofNat 64 pf.cellPos).toNat → ¬ V) ∧
    ((BitVec.ofNat 64 wits.length).toNat ≤ (BitVec.ofNat 64 pf.cellNeg).toNat → ¬ V) ∧
    (BitVec.ofNat 64 pf.cellPos = BitVec.ofNat 64 pf.cellNeg → ¬ V) ∧
    ((BitVec.ofNat 64 1).toNat < (BitVec.ofNat 64 pf.origShell).toNat → ¬ V) ∧
    ((BitVec.ofNat 64 nSurfsAll).toNat ≤ (BitVec.ofNat 64 pf.surfId).toNat → ¬ V) ∧
    ((BitVec.ofNat 64 1).toNat < (BitVec.ofNat 64 pf.coincOwner).toNat → ¬ V) := by
  refine ⟨fun h0 hV => h0 (by rw [(hV.2.2.2.2.2.2.2.2.2.2.2 f.toNat hfLt).1,
    ← vkab_bv64_eq_ofNat (x := f) rfl]), fun h0 hV => ?_, fun h0 hV => ?_, fun h0 hV => ?_,
    fun h0 hV => vkab_bv64_lt_contra (by decide) hOsh64 h0
      (hV.2.2.2.2.2.2.2.2.2.2.2 f.toNat hfLt).2.2.2.2.1, fun h0 hV => ?_,
    fun h0 hV => vkab_bv64_lt_contra (by decide) hCo64 h0
      (hV.2.2.2.2.2.2.2.2.2.2.2 f.toNat hfLt).2.2.2.2.2.2.1⟩
  · have := (hV.2.2.2.2.2.2.2.2.2.2.2 f.toNat hfLt).2.1
    rw [vkab_bv64_ofNat_toNat hCp64, vkab_bv64_ofNat_toNat hW64] at h0; omega
  · have := (hV.2.2.2.2.2.2.2.2.2.2.2 f.toNat hfLt).2.2.1
    rw [vkab_bv64_ofNat_toNat hCn64, vkab_bv64_ofNat_toNat hW64] at h0; omega
  · exact (hV.2.2.2.2.2.2.2.2.2.2.2 f.toNat hfLt).2.2.2.1 (by
      have := congrArg BitVec.toNat h0
      rwa [vkab_bv64_ofNat_toNat hCp64, vkab_bv64_ofNat_toNat hCn64] at this)
  · have := (hV.2.2.2.2.2.2.2.2.2.2.2 f.toNat hfLt).2.2.2.2.2.1
    rw [vkab_bv64_ofNat_toNat hS64, vkab_bv64_ofNat_toNat hNS64] at h0; omega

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
      VkabFastBuildPost rc outPtr cPtr poPtr bfPtr solA solB wits patches scrPtr
        scrCap op nSurfsAll cCap pCap bCap R m' → Q (rc, ()) m') := ⟨hQ⟩; clear hQ
  have hF3 := fun m' hN =>
    hHold.val 3#64 m' (Or.inr (Or.inl rfl)) (vkab_fast_post_fail (by decide) hN)
  have hF5 := fun m' hN =>
    hHold.val 5#64 m' (Or.inr (Or.inr (Or.inl rfl))) (vkab_fast_post_fail (by decide) hN)
  have hF6 := fun m' hN =>
    hHold.val 6#64 m' (Or.inr (Or.inr (Or.inr rfl))) (vkab_fast_post_fail (by decide) hN)
  obtain ⟨mR, hRm, hcC64, hpC64, hbC64, hcNe, hpoNe, hbfNe, hCellPtrNe, hMem0⟩ :=
    vkab_fast_unpack_mem hMem
  rcases hInR mR hRm with ⟨aPtr, bPtr, wPtr, pPtr, haNe, hbNe, hwNe, hpNe, hscrNe,
    hW57, hP57, hSC64, hOp64, hNS64, laP, lbP, lwP, lnc, lpP, lnp, lscrP, lscrC, lop, lns,
    hSolA, hSolB, hWits, hPats⟩; clear _hInM hInR
  unfold Func.wp brep_vkab_fast_build_cells_and_walls_body
  have hL0 := fun {a v} (hl : loadVal mR i64 a = some v) => vkab_load64_of_eq (fperm% hMem0) hl
  have hHC := vkab_fast_hdr_contra (solA := solA) (solB := solB) (wits := wits) (patches := patches)
    (scrCap := scrCap) hOp64 (by omega) (by omega) hNS64 hcC64 hpC64 hbC64
  fsteps_straight; fguard => _ _; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 (hL0 lnc); fsteps_straight; apply vkab_wp_load64 (hL0 lnp)
  fsteps_straight; apply vkab_wp_load64 (hL0 lop)
  fsteps_straight; fguard => h0 hOpLe; · exact hF3 m (hHC.1 h0)
  fsteps_straight; fguard => h0 hNcGe; · exact hF3 m (hHC.2.1 h0)
  fsteps_straight; fguard => h0 hNcLe; · exact hF3 m (hHC.2.2.1 h0)
  fsteps_straight; fguard => h0 hNpPos; · exact hF3 m (hHC.2.2.2.1 h0)
  fsteps_straight; fguard => h0 hNpLe; · exact hF3 m (hHC.2.2.2.2.1 h0)
  fsteps_straight; apply vkab_wp_load64 (hL0 lns)
  fsteps_straight; fguard => h0 hNsPos; · exact hF3 m (hHC.2.2.2.2.2.1 h0)
  fsteps_straight; apply vkab_wp_load64 (hL0 lns)
  fsteps_straight; fguard => h0 hNsLe; · exact hF3 m (hHC.2.2.2.2.2.2.1 h0)
  obtain ⟨lOutC, lCC, lOutPo, lPC, lOutBf, lBC⟩ := vkab_fast_out_loads (fperm% hMem0)
  fsteps_straight; apply vkab_wp_load64 (hL0 laP); fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 (hL0 lbP); fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 (hL0 lwP); fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 (hL0 lpP); fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 (hL0 lscrP); fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lOutC; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lOutPo; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lOutBf; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lCC
  fsteps_straight; fguard => h0 hCcGe; · exact hF5 m (hHC.2.2.2.2.2.2.2.1 h0)
  fsteps_straight; apply vkab_wp_load64 lPC
  fsteps_straight; fguard => h0 hPcGe; · exact hF5 m (hHC.2.2.2.2.2.2.2.2.1 h0)
  fsteps_straight; apply vkab_wp_load64 lBC
  fsteps_straight; fguard => h0 hBcGe; · exact hF5 m (hHC.2.2.2.2.2.2.2.2.2 h0)
  obtain ⟨hOpLe, hNcGe, hNcLe, hNpGt0, hNpLe, hNsGt0, hNsLe, hcFit, hpFit, hbFit⟩ :=
    vkab_fast_hdr_norm hOp64 hNS64 (by omega) (by omega) hcC64 hpC64 hbC64 hOpLe hNcGe hNcLe
      hNpPos hNpLe hNsPos hNsLe hCcGe hPcGe hBcGe
  simp only [hcFit, hpFit, hbFit, and_self, ↓reduceIte] at hMem0; clear hHC hCcGe hPcGe hBcGe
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
      (∀ (k : Nat) (_ : k < c.toNat) (hkL : k < wits.length),
        VkabFastWitOk solA solB wits scrCap k hkL) ∧
      (VkabQcsgCellArrayAt cPtr (cellsAll.take c.toNat) ⋆
       VkabWord64Slots (cPtr + BitVec.ofNat 64 (64 * c.toNat)) (8 * (wits.length - c.toNat)) ⋆
       Rest1) ml) (μ := fun (c, ()) => wits.length - c.toNat)
  · fjump; refine ⟨Nat.zero_le _, fun _ hk _ => by simp at hk, ?_⟩
    simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, VkabQcsgCellArrayAt,
      Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]; fperm hMem0
  · rename_i ml ihC hcLe hPrevW hMemC
    fsteps_straight; fguard => hc hcF
    · rw [vkab_bv64_ofNat_toNat (by omega : wits.length < 2 ^ 64)] at hc
      have hcLt : c.toNat < wits.length := hc
      have hc1 : (c + 1#64).toNat = c.toNat + 1 := vkab_bv64_add1_toNat (by omega)
      let wc := wits[c.toNat]'hcLt
      rcases hWits c.toNat hcLt with ⟨hWitPtNe, hWid64, hUnb64, hCmp64, lWid, lUnb, lCmp, hWitPt⟩
      have hWOff := vkab_bv64_mul_off wPtr c 64; have hCOff := vkab_bv64_mul_off cPtr c 64
      rw [← hWOff] at lWid lUnb lCmp hWitPt hWitPtNe
      fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemC) lWid)
      fsteps_straight; fguard => h0 hIdEq
      · exact hF6 ml fun hV =>
          h0 (by rw [(hV.2.2.2.2.2.2.2.2.2.2.1 c.toNat hcLt).1, ← vkab_bv64_eq_ofNat (x := c) rfl])
      have hWidEq : wc.cellId = c.toNat := by
        have := congrArg BitVec.toNat hIdEq; rwa [vkab_bv64_ofNat_toNat hWid64] at this
      fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemC) lUnb)
      fsteps_straight; fguard => h0 hUnbLe
      · exact hF6 ml fun hV => by
          have := (hV.2.2.2.2.2.2.2.2.2.2.1 c.toNat hcLt).2.1
          rw [vkab_bv64_ofNat_toNat hUnb64] at h0; split at this <;> omega
      have hUnb1 : wc.isUnbounded ≤ 1 := by
        rw [vkab_bv64_ofNat_toNat hUnb64] at hUnbLe; exact hUnbLe
      rw [show 8 * (wits.length - c.toNat) = 8 + 8 * (wits.length - (c.toNat + 1)) by omega,
          vkab_word64Slots_append, vkab_fast_next64] at hMemC
      let pC := cPtr + BitVec.ofNat 64 (64 * c.toNat)
      let iA := if wc.isUnbounded = 1 then 0 else vkabClassifyPointCsg solA wc.wit
      let iB := if wc.isUnbounded = 1 then 0 else vkabClassifyPointCsg solB wc.wit
      let keptN := if wc.isUnbounded = 1 then 0 else vkabBoolOpBit op iA iB
      have hKeptEq : keptN = vkabBoolOpBit op iA iB := by
        dsimp only [keptN, iA, iB]; split <;> simp [vkabBoolOpBit]
      apply wp_join_group (ts := []) (P := fun () mU =>
        ml = mU ∧ (c.toNat = 0 → wc.isUnbounded = 1))
      · rintro _Ju1 ⟨⟩ _ ⟨rfl, hU0ok⟩
        apply wp_join_group (ts := []) (P := fun () mU2 =>
            ml = mU2 ∧ wc.isUnbounded = (if c.toNat = 0 then 1 else 0))
        · rintro _Ju2 ⟨⟩ _ ⟨rfl, hUnbCanon⟩
          apply wp_join_group (ts := [i64, i64])
            (P := fun (inA, inB, ()) mJ =>
              (inA = BitVec.ofNat 64 iA ∧ inB = BitVec.ofNat 64 iB ∧ iA ≤ 1 ∧ iB ≤ 1 ∧
               VkabFastWitOk solA solB wits scrCap c.toNat hcLt) ∧
              (VkabWord64Slots pC 8 ⋆ VkabQcsgCellArrayAt cPtr (cellsAll.take c.toNat) ⋆
               VkabWord64Slots (cPtr + BitVec.ofNat 64 (64 * (c.toNat + 1)))
                 (8 * (wits.length - (c.toNat + 1))) ⋆ Rest1) mJ)
          · rintro _J ⟨inA, inB, ⟨⟩⟩ mJ ⟨⟨hinA, hinB, hA1, hB1, hWitCOk⟩, hMJ⟩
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
              fsteps_straight; apply vkab_wp_store64 s4; fsteps_straight
              apply vkab_wp_load64 (vkab_load64_of_eq hm5 lCmp); fsteps_straight
              apply vkab_wp_store64 s5; fsteps_straight; apply vkab_wp_store64_arg s6
              fsteps_straight; apply vkab_wp_store64_arg s7; dsimp only [Arg.val]; fsteps_straight
              fjump; · rw [show (c + 1).toNat = c.toNat + 1 from hc1]; omega
              · rw [show (c + 1).toNat = c.toNat + 1 from hc1]
                refine ⟨by omega, fun k hk hkL =>
                  if hkc : k = c.toNat then hkc ▸ hWitCOk else hPrevW k (by omega) hkL,
                  fperm% (vkab_fast_cell_step (solA := solA) (solB := solB) (op := op)
                    (hcLt := hcLt) (vkab_bv64_eq_ofNat hWidEq.symm) ⟨hWid64, hUnb64, hCmp64⟩
                    (fperm% (vkab_array64_addr_eq hCOff hm8)))⟩
            · intro _Jk _hJk; have hBo := vkab_fast_boolop_eq hOp64 hA1 hB1
              have hK := fun {v : BitVec 64} (h : BitVec.ofNat 64 (vkabBoolOpBit op iA iB) = v) =>
                show v = BitVec.ofNat 64 keptN from by rw [hKeptEq, h]
              fsteps_straight; fguard => hO0 hO0n
              · fsteps_straight; fguard => hA hAn
                · fsteps_straight; fjump; exact ⟨rfl, hK ((hBo.1 hO0).1 hA)⟩
                · fsteps_straight; fguard => hB hBn
                  · fsteps_straight; fjump; exact ⟨rfl, hK ((hBo.1 hO0).2.1 hB)⟩
                  · fsteps_straight; fjump; exact ⟨rfl, hK ((hBo.1 hO0).2.2 hAn hBn)⟩
              · fsteps_straight; fguard => hO1 hO1n
                · fsteps_straight; fguard => hA hAn
                  · fsteps_straight; fguard => hB hBn
                    · fsteps_straight; fjump; exact ⟨rfl, hK ((hBo.2.1 hO1).1 hA hB)⟩
                    · fsteps_straight; fjump; exact ⟨rfl, hK ((hBo.2.1 hO1).2.1 hBn)⟩
                  · fsteps_straight; fjump; exact ⟨rfl, hK ((hBo.2.1 hO1).2.2 hAn)⟩
                · have h2 := hBo.2.2 hOpLe hO0n hO1n; fsteps_straight; fguard => hA hAn
                  · fsteps_straight; fguard => hB hBn
                    · fsteps_straight; fjump; exact ⟨rfl, hK (h2.1 hA hB)⟩
                    · fsteps_straight; fjump; exact ⟨rfl, hK (h2.2.1 hBn)⟩
                  · fsteps_straight; fjump; exact ⟨rfl, hK (h2.2.2 hAn)⟩
          · intro _J _hJ; fsteps_straight; fguard => hU0 hU0n
            · have hUnb0 : wc.isUnbounded = 0 := by
                have := congrArg BitVec.toNat hU0; rwa [vkab_bv64_ofNat_toNat hUnb64] at this
              have hcPos : 0 < c.toNat := by
                by_cases h0 : c.toNat = 0; (· rw [h0] at hUnbCanon; simp at hUnbCanon; omega)
                omega
              have hMemS8 := vkab_word64Slots_split8_eq pC ▸ hMemC
              have hC8 : cPtr + c * 64 + 8 = pC + 8#64 := by
                change cPtr + c * 64#64 + 8#64 = _; rw [hCOff]
              have hC16 : cPtr + c * 64 + 16 = pC + 16#64 := by
                change cPtr + c * 64#64 + 16#64 = _; rw [hCOff]
              fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemS8) laP)
              fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemS8) lscrP)
              fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemS8) lscrC)
              fsteps_straight; dsimp only
              apply vkab_fast_call_cls hCls haNe hWitPtNe hscrNe
                (hC8.symm ▸ (hCellPtrNe c.toNat hcLt).1) hSC64 hSolA hWitPt
                (by rw [hC8]; fperm hMemS8)
              · intro rcA mA hDisj hNotA; fsteps_straight; fguard => _ hEq1
                · rcases hDisj with rfl | rfl
                  · exact hF3 mA ((vkab_fast_cls_fail hcLt hcPos).1 hNotA)
                  · exact hF5 mA ((vkab_fast_cls_fail hcLt hcPos).1 hNotA)
                · rcases hDisj with rfl | rfl <;> exact absurd hEq1 (by decide)
              · intro mA hOkA hmA; fsteps_straight; fguard => _ _
                fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hmA) lbP)
                fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hmA) lscrP)
                fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hmA) lscrC)
                fsteps_straight; dsimp only
                apply vkab_fast_call_cls hCls hbNe hWitPtNe hscrNe
                  (hC16.symm ▸ (hCellPtrNe c.toNat hcLt).2) hSC64 hSolB hWitPt
                  (by rw [hC16]; fperm hmA)
                · intro rcB mB hDisj hNotB; fsteps_straight; fguard => _ hEq1
                  · rcases hDisj with rfl | rfl
                    · exact hF3 mB ((vkab_fast_cls_fail hcLt hcPos).2 hNotB)
                    · exact hF5 mB ((vkab_fast_cls_fail hcLt hcPos).2 hNotB)
                  · rcases hDisj with rfl | rfl <;> exact absurd hEq1 (by decide)
                · intro mB hOkB hmB; fsteps_straight; fguard => _ _; fsteps_straight
                  apply vkab_wp_load64 (loadVal_cell64 (fperm% hmB :
                    (cell64 (cPtr + c * 64 + 8) _ ⋆ _) mB)); fsteps_straight
                  apply vkab_wp_load64 (loadVal_cell64 (fperm% hmB :
                    (cell64 (cPtr + c * 64 + 16) _ ⋆ _) mB))
                  fsteps_straight; fguard => hA2 hAne2
                  · exact hF3 mB ((vkab_fast_cls2_fail hcLt hcPos).1 hA2)
                  fsteps_straight; fguard => hB2 hBne2
                  · exact hF3 mB ((vkab_fast_cls2_fail hcLt hcPos).2 hB2)
                  have hMrg := vkab_fast_cls_merge hcLt hWidEq hUnbCanon hUnb0
                    hOkA hOkB hAne2 hBne2 (by rw [← vkab_bv64_eq_ofNat (x := c) rfl]; exact hC8)
                    (by rw [← vkab_bv64_eq_ofNat (x := c) rfl]; exact hC16)
                    (by rw [← vkab_bv64_eq_ofNat (x := c) rfl]; fperm hmB)
                  fsteps_straight; fjump; exact ⟨hMrg.1, by fperm hMrg.2⟩
            · have hUnb1e : wc.isUnbounded = 1 := by
                have hNe0 : wc.isUnbounded ≠ 0 := fun h => hU0n (by rw [h]); omega
              have hc0 : c.toNat = 0 := by
                by_cases h0 : c.toNat = 0; (· exact h0); split at hUnbCanon <;> omega
              fsteps_straight; fjump
              exact ⟨⟨by simp [iA, hUnb1e], by simp [iB, hUnb1e], by simp [iA, hUnb1e],
                by simp [iB, hUnb1e], ⟨hWidEq, hUnbCanon, fun h => by omega⟩⟩, by fperm hMemC⟩
        · intro _Ju2 _hJu2; fsteps_straight; fguard => hPos hZero
          · have hCne0 : c.toNat ≠ 0 := by change 0 < c.toNat at hPos; omega
            fsteps_straight; fguard => hNe0 hEq0
            · exact hF6 ml fun hV => by
                have h1 := (hV.2.2.2.2.2.2.2.2.2.2.1 c.toNat hcLt).2.1
                split at h1; (· contradiction); exact hNe0 (by rw [h1])
            · have h0 : wc.isUnbounded = 0 := by
                have := congrArg BitVec.toNat hEq0; rwa [vkab_bv64_ofNat_toNat hUnb64] at this
              fsteps_straight; fjump; exact ⟨rfl, by simp only [hCne0, ↓reduceIte]; exact h0⟩
          · have hc0 : c.toNat = 0 := by omega
            fsteps_straight; fjump; exact ⟨rfl, by simp only [hc0, ↓reduceIte]; exact hU0ok hc0⟩
      · intro _Ju1 _hJu1; fsteps_straight; fguard => hZ hNz
        · fsteps_straight; fguard => hNe1 hEq1
          · exact hF6 ml fun hV => by
              have hc0 : c.toNat = 0 := congrArg BitVec.toNat hZ
              have h1 := (hV.2.2.2.2.2.2.2.2.2.2.1 c.toNat hcLt).2.1
              split at h1; (· exact hNe1 (by rw [h1])); contradiction
          · fsteps_straight; fjump; exact ⟨rfl, fun _ => by
              have := congrArg BitVec.toNat hEq1; rwa [vkab_bv64_ofNat_toNat hUnb64] at this⟩
        · fsteps_straight; fjump; exact ⟨rfl, fun h0 => absurd (vkab_bv64_eq_ofNat h0) hNz⟩
    · rw [vkab_bv64_ofNat_toNat (by omega : wits.length < 2 ^ 64)] at hcF
      have hcEq : c.toNat = wits.length := by omega
      rw [hcEq, List.take_of_length_le (by omega), Nat.sub_self, Nat.mul_zero] at hMemC
      simp only [VkabWord64Slots] at hMemC
      fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemC) lpP)
      fsteps_straight; apply vkab_wp_load64
        (loadVal_cell64 (fperm% hMemC : (cell64 (outPtr + 16#64) poPtr ⋆ _) ml))
      fsteps_straight; apply vkab_wp_load64
        (loadVal_cell64 (fperm% hMemC : (cell64 (outPtr + 32#64) bfPtr ⋆ _) ml))
      fsteps_straight; let patsAll := patches.map (vkabFastUpdatePatch cellsAll)
      floop_inv (inv := fun (outN, canc, f, ()) m2 => f.toNat ≤ patches.length ∧
          (∀ (k : Nat) (_ : k < f.toNat) (hkL : k < patches.length),
            VkabFastPatOk wits.length nSurfsAll patches k hkL) ∧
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
      · fjump; refine ⟨Nat.zero_le _, fun _ hk _ => by simp at hk,
          by simp [vkabFastExtractBnd, vkabFastExtractBndAux], rfl, ?_⟩
        simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, VkabQcsgPatchArrayAt,
          VkabQcsgOutFaceArrayAt, vkabFastExtractBnd, vkabFastExtractBndAux, Nat.mul_zero,
          BitVec.add_zero, Nat.sub_zero]; fperm hMemC
      · rename_i m2 ihF hfLe hPrevP hOutEq hSumEq hMem2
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
          have hPC := vkab_fast_pat_contra (solA := solA) (solB := solB) (wits := wits)
            (scrCap := scrCap) (op := op) (cCap := cCap) (pCap := pCap) (bCap := bCap) hfLt
            (by omega) hNS64 hS64 hCp64 hCn64 hOsh64 hCo64
          fsteps_straight; apply vkab_wp_load64 (hL2 lCp); fsteps_straight
          apply vkab_wp_load64 (hL2 lCn); fsteps_straight; apply vkab_wp_load64 (hL2 lOsh)
          fsteps_straight; apply vkab_wp_load64 (hL2 lSid); fsteps_straight
          apply vkab_wp_load64 (hL2 lCs); fsteps_straight; apply vkab_wp_load64 (hL2 lCo)
          fsteps_straight; apply vkab_wp_load64 (hL2 lFid)
          fsteps_straight; fguard => h0 hFIdE; · exact hF6 m2 (hPC.1 h0)
          fsteps_straight; fguard => h0 hCpLt; · exact hF6 m2 (hPC.2.1 h0)
          fsteps_straight; fguard => h0 hCnLt; · exact hF6 m2 (hPC.2.2.1 h0)
          fsteps_straight; fguard => h0 hCpNeCn; · exact hF6 m2 (hPC.2.2.2.1 h0)
          fsteps_straight; fguard => h0 hOshLe; · exact hF6 m2 (hPC.2.2.2.2.1 h0)
          fsteps_straight; apply vkab_wp_load64 (hL2 lns)
          fsteps_straight; fguard => h0 hSidLt; · exact hF6 m2 (hPC.2.2.2.2.2.1 h0)
          fsteps_straight; fguard => h0 hCoLe; · exact hF6 m2 (hPC.2.2.2.2.2.2 h0)
          clear hL2 hPC
          obtain ⟨hFidEq, hCpLt, hCnLt, hCpNe, hOsh1, hSidLt, hCo1⟩ :=
            vkab_fast_patch_norm hfLt (by omega) hNS64 hF64 hS64 hCp64 hCn64 hOsh64 hCo64
              hFIdE hCpLt hCnLt hCpNeCn hOshLe hSidLt hCoLe
          apply wp_join_group (ts := []) (P := fun () mP =>
              m2 = mP ∧ (pf.coincSense = 0 ∨ pf.coincSense = 1 ∨ pf.coincSense = -1))
          · rintro _Jp ⟨⟩ _ ⟨rfl, hCsValid⟩
            have hPatFOk : VkabFastPatOk wits.length nSurfsAll patches f.toNat hfLt :=
              ⟨hFidEq, hCpLt, hCnLt, hCpNe, hOsh1, hSidLt, hCo1, hCsValid⟩
            obtain ⟨lKp, lKn, hKp1, hKn1, hKpD, hKnD⟩ :=
              vkab_fast_patch_step_info hfLt hCp64 hCn64 hCpLt hCnLt (fperm% hMem2)
            fsteps_straight; apply vkab_wp_load64 lKp; fsteps_straight; apply vkab_wp_load64 lKn
            rw [show 8 * (patches.length - f.toNat) = 8 + 8 * (patches.length - (f.toNat + 1)) by
                  omega, vkab_word64Slots_append, vkab_fast_next64, ← hPoOff] at hMem2
            obtain ⟨⟨sp0, sp1, sp2, sp3, sp4, sp5⟩, ⟨_, hmP5⟩, hmP6⟩ :=
              vkab_fast_store6_split f (BitVec.ofNat 64 pf.surfId) (BitVec.ofNat 64 pf.cellPos)
                (BitVec.ofNat 64 pf.cellNeg) (BitVec.ofNat 64 pf.origShell)
                (BitVec.ofNat 64 pf.uvLoopId) (fperm% hMem2)
            fsteps_straight; apply vkab_wp_store64 sp0; fsteps_straight; apply vkab_wp_store64 sp1
            fsteps_straight; apply vkab_wp_store64 sp2; fsteps_straight; apply vkab_wp_store64 sp3
            fsteps_straight; apply vkab_wp_store64 sp4; fsteps_straight
            apply vkab_wp_load64 (vkab_load64_of_eq hmP5 lUv); fsteps_straight
            apply vkab_wp_store64 sp5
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
              · rw [show (f + 1).toNat = f.toNat + 1 from hf1]
                exact ⟨by omega, fun k hk hkL =>
                  if hkf : k = f.toNat then hkf ▸ hPatFOk else hPrevP k (by omega) hkL,
                  hO', hS', hMN⟩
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
                fsteps_straight; apply vkab_wp_store64_arg sp7; dsimp only [Arg.val]
                fsteps_straight; fjump
                have hcInc := vkab_bv64_add1_toNat (x := canc) (by omega)
                rw [vkab_fast_bnd_same_step hfLt hCanc]
                exact ⟨hOutEq, by rw [show (canc + 1).toNat = canc.toNat + 1 from hcInc]; omega,
                  fperm% (vkab_fast_patch_canc_step (hfLt := hfLt)
                    (vkab_bv64_eq_ofNat hFidEq.symm) hRngPf hCanc
                    (fperm% (vkab_array64_addr_eq hPoOff hmP8)))⟩
              · intro _Jc hJc; fsteps_straight; fguard => hKeq hKne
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
                      rw [show 8 * (patches.length - outN.toNat) =
                            8 + 8 * (patches.length - (outN.toNat + 1)) by omega,
                          vkab_word64Slots_append, vkab_fast_next64] at hmP6
                      obtain ⟨sp6, sp7, hmP8⟩ := vkab_fast_store2_tail
                        (v6 := 1#64) (v7 := BitVec.ofInt 64 ori) hmP6
                      have hBfOff := vkab_bv64_mul_off bfPtr outN 64; rw [← hBfOff] at hmP8
                      obtain ⟨⟨sb0, sb1, sb2, sb3, sb4, sb5, sb6, sb7⟩, _, ⟨_, hmB7⟩, hmB8⟩ :=
                        vkab_fast_store8_all outN f (BitVec.ofNat 64 pf.surfId)
                          (BitVec.ofNat 64 pf.origShell) (BitVec.ofNat 64 cIn)
                          (BitVec.ofNat 64 cOut) (BitVec.ofInt 64 ori)
                          (BitVec.ofNat 64 pf.uvLoopId) (fperm% hmP8)
                      fsteps_straight; apply vkab_wp_store64_arg sp6; fsteps_straight
                      apply vkab_wp_store64 sp7; dsimp only [Arg.val]; fsteps_straight
                      apply vkab_wp_store64 sb0; fsteps_straight; apply vkab_wp_store64 sb1
                      fsteps_straight; apply vkab_wp_store64 sb2; fsteps_straight
                      apply vkab_wp_store64 sb3; fsteps_straight; apply vkab_wp_store64 sb4
                      fsteps_straight; apply vkab_wp_store64 sb5; fsteps_straight
                      apply vkab_wp_store64 sb6; fsteps_straight
                      apply vkab_wp_load64 (vkab_load64_of_eq hmB7 lUv); fsteps_straight
                      apply vkab_wp_store64 sb7; fsteps_straight; fjump
                      have hoInc := vkab_bv64_add1_toNat (x := outN) (by omega)
                      rw [show (outN + 1).toNat = outN.toNat + 1 from hoInc]
                      exact ⟨(vkab_fast_bnd_len_step hfLt hOutEq hNotCanc).symm, by omega,
                        fperm% (vkab_fast_patch_keep_step (hfLt := hfLt)
                          (vkab_bv64_eq_ofNat hFidEq.symm) hOutEq (vkab_bv64_eq_ofNat rfl)
                          outN.isLt hRngPf hNotCanc (fperm% (vkab_array64_addr_eq hPoOff
                            (fperm% (vkab_array64_addr_eq hBfOff hmB8)))))⟩
                    · intro _Jk _hJk; have hOB := vkab_fast_ori_branch (pf := pf)
                        (hCpLt := by rw [hCellsLen]; exact hCpLt) hKp1 hKpD
                      fsteps_straight; fguard => hK1 hK0
                      · fsteps_straight; fjump; exact ⟨rfl, hOB.1 hK1⟩
                      · fsteps_straight; fjump; exact ⟨rfl, hOB.2 hK0⟩
                  · intro _Jkp _hJkp; have hCC := vkab_fast_coinc_canc_ok
                      (hCpLt := by rw [hCellsLen]; exact hCpLt)
                      (hCnLt := by rw [hCellsLen]; exact hCnLt) hCo64 hCs64 hKpD hKnD hNeK
                    fsteps_straight; fguard => hCsNe hCs0
                    · fsteps_straight; fguard => hCo1 hCoNe
                      · fsteps_straight; fjump; exact ⟨rfl, hCC.1 hCsNe hCo1⟩
                      · fsteps_straight; fjump; exact ⟨rfl, hCC.2.1 hCoNe⟩
                    · fsteps_straight; fjump; exact ⟨rfl, hCC.2.2 hCs0⟩
          · intro _Jp _hJp; have hCV := vkab_fast_coinc_val hCs64
            fsteps_straight; fguard => hN0 hE0
            · fsteps_straight; fguard => hN1 hE1
              · fsteps_straight; fguard => hNm1 hEm1
                · exact hF6 m2 (vkab_fast_coinc_contra hfLt hN0 hN1 hNm1)
                · fsteps_straight; fjump; exact ⟨rfl, Or.inr (Or.inr (hCV.2.2 hEm1))⟩
              · fsteps_straight; fjump; exact ⟨rfl, Or.inr (Or.inl (hCV.2.1 hE1))⟩
            · fsteps_straight; fjump; exact ⟨rfl, Or.inl (hCV.1 hE0)⟩
        · rw [vkab_bv64_ofNat_toNat (by omega : patches.length < 2 ^ 64)] at hfF
          have hfEq : f.toNat = patches.length := by omega
          rw [hfEq] at hMem2 hOutEq hSumEq
          rw [List.take_of_length_le (by simp [patsAll] : patsAll.length ≤ patches.length),
              List.take_of_length_le (Nat.le_refl _), Nat.sub_self, Nat.mul_zero] at hMem2
          rw [List.take_of_length_le (Nat.le_refl _)] at hOutEq
          have hValid : VkabFastBuildValid solA solB wits patches scrCap op nSurfsAll
              cCap pCap bCap :=
            ⟨hOpLe, hNcGe, hNcLe, hNpGt0, hNpLe, hNsGt0, hNsLe, hcFit, hpFit, hbFit,
             fun k hk => hPrevW k (by omega) hk, fun k hk => hPrevP k (by omega) hk⟩
          obtain ⟨stBnd, stCnc, hPostOk⟩ := vkab_fast_finish_ok hRm hValid hOutEq hSumEq hMem2
          fsteps_straight; apply vkab_wp_store64 stBnd; fsteps_straight
          apply vkab_wp_store64 stCnc; fsteps_straight; exact hHold.val 1#64 _ (Or.inl rfl) hPostOk

#assert_std3 vkab_fast_build_cells_and_walls_wp

end LeanQbe.T.Examples.BRep.Proofs
