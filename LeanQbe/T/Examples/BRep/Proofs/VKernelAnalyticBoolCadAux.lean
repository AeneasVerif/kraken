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
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolFastWp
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
# FrameCalc V2.10 CAD Escalation & Regularization WP Proof (`18`)
  (`BRep/Proofs/VKernelAnalyticBoolCadWp.lean`)
# Shared BitVec Helpers & Pure CAD Regularization Lemmas
  (`BRep/Proofs/VKernelAnalyticBoolCadAux.lean`)
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 450` lines) WP proof for:
18. `vkab_cad_escalate_regularize_wp` — full Tier-1 `iff` + exact `VkabAtotalCell3OutArrayAt`
    (`atotalRegularizeBool3D`), exact `VkabAtotalBndFaceArrayAt` (`atotalExtractRegBoundary`),
    and exact `vkabCadKilledLowCount`.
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

/-! ## 1. Reusable Shared BitVec / Load Helpers (`public`, used by `StarWp`/`ShellWp`/`PackWp`) -/

public theorem vkab_bv64_toNat_trunc32 {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    (BitVec.truncate 32 x).toNat = x.toNat := by
  simp only [BitVec.truncate, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt hx

public theorem vkab_bv64_sub_toNat {a b : BitVec 64} (hle : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)]

public theorem vkab_bv64_add_mul_off (base a b : BitVec 64) (stride : Nat)
    (h : a.toNat + b.toNat < 2 ^ 64) :
    base + (a + b) * BitVec.ofNat 64 stride =
      base + BitVec.ofNat 64 (stride * (a.toNat + b.toNat)) := by
  have h1 := vkab_bv64_mul_off base (a + b) stride
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h] at h1; exact h1

public theorem vkab_u32_mul_off (base : BitVec 64) (n stride : Nat) (hn : n < 2 ^ 32) :
    base + BitVec.setWidth 64 (BitVec.ofNat 32 n) * BitVec.ofNat 64 stride =
      base + BitVec.ofNat 64 (stride * n) := by
  rw [vkab_bv64_mul_off, vkab_bv32_zext64_toNat _ hn]

public theorem vkab_bv32_mul_off (base : BitVec 64) (v : BitVec 32) (stride : Nat) :
    base + BitVec.setWidth 64 v * BitVec.ofNat 64 stride =
      base + BitVec.ofNat 64 (stride * v.toNat) := by
  rw [vkab_bv64_mul_off, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := v.isLt; omega)]

public theorem vkab_u32_lt_nat {n lim : Nat} (hn : n < 2 ^ 32) (hlim : lim < 2 ^ 64)
    (h : (BitVec.setWidth 64 (BitVec.ofNat 32 n)).toNat < (BitVec.ofNat 64 lim).toNat) :
    n < lim := by
  rwa [vkab_bv32_zext64_toNat _ hn, vkab_bv64_ofNat_toNat hlim] at h

public theorem vkab_nat_le_of_le {n lim : Nat} (hn : n < 2 ^ 64)
    (h : (BitVec.ofNat 64 n).toNat ≤ lim) : n ≤ lim := by
  rwa [vkab_bv64_ofNat_toNat hn] at h

public theorem vkab_nat_le_of_bv_le {n lim : Nat} (hn : n < 2 ^ 64) (hlim : lim < 2 ^ 64)
    (h : (BitVec.ofNat 64 n).toNat ≤ (BitVec.ofNat 64 lim).toNat) : n ≤ lim := by
  rwa [vkab_bv64_ofNat_toNat hn, vkab_bv64_ofNat_toNat hlim] at h

public theorem vkab_nat_pos_of_ne0 {n : Nat} (h : BitVec.ofNat 64 n ≠ 0#64) : 0 < n :=
  Classical.byContradiction fun h0 => h (by rw [show n = 0 by omega])

public theorem vkab_wp_ld64_eq {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {P : Mem 64 → Prop} {mR m : Mem 64} {a v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (hm : (P ⋆ Eq mR) m) (hl : loadVal mR i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := vkab_wp_load64 (vkab_load64_of_eq hm hl) hk

public theorem vkab_wp_ld32_eq {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {P : Mem 64 → Prop} {mR m : Mem 64} {a : BitVec 64} {v : BitVec 32}
    {k : BitVec 32 → Expr Val Cont rs} (hm : (P ⋆ Eq mR) m) (hl : loadVal mR i32 a = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := vkab_wp_load32 (vkab_load32_of_eq hm hl) hk

public theorem vkab_nat_pos_of_bv_gt0 {n : Nat} (hn : n < 2 ^ 64)
    (h : (0 : BitVec 64).toNat < (BitVec.ofNat 64 n).toNat) : 0 < n := by
  rwa [vkab_bv64_ofNat_toNat hn] at h

public theorem vkab_word64Slots_split2 (p : BitVec 64) :
    VkabWord64Slots p 2 = (VkabWord64Slots p 1 ⋆ VkabWord64Slots (p + 8#64) 1) :=
  vkab_word64Slots_append p 1 1

/-! ## 2. Exact `AtotalCadCell3Out` & `AtotalBndFace` Heap & Math Helpers -/

private theorem vkab_atotalCell3Slots_append (base : BitVec 64) (a b : Nat) :
    VkabAtotalCell3Slots base (a + b) =
      (VkabAtotalCell3Slots base a ⋆
       VkabAtotalCell3Slots (base + BitVec.ofNat 64 (64 * a)) b) := by
  induction a generalizing base with
  | zero =>
    simp only [Nat.zero_add, Nat.mul_zero, BitVec.add_zero, VkabAtotalCell3Slots]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ k ih =>
    rw [Nat.succ_add]; simp only [VkabAtotalCell3Slots]
    rw [ih (base + 64#64)]
    have hptr : base + 64#64 + BitVec.ofNat 64 (64 * k) =
        base + BitVec.ofNat 64 (64 * (k + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkab_atotalCell3OutArrayAt_append (base : BitVec 64)
    (xs ys : List AtotalCadCell3Model) :
    VkabAtotalCell3OutArrayAt base (xs ++ ys) =
      (VkabAtotalCell3OutArrayAt base xs ⋆
       VkabAtotalCell3OutArrayAt (base + BitVec.ofNat 64 (64 * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero,
      VkabAtotalCell3OutArrayAt]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, VkabAtotalCell3OutArrayAt]
    rw [ih (base + 64#64)]
    have hptr : base + 64#64 + BitVec.ofNat 64 (64 * rest.length) =
        base + BitVec.ofNat 64 (64 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkab_atotalBndFaceArrayAt_append (base : BitVec 64)
    (xs ys : List AtotalBndFaceModel) :
    VkabAtotalBndFaceArrayAt base (xs ++ ys) =
      (VkabAtotalBndFaceArrayAt base xs ⋆
       VkabAtotalBndFaceArrayAt (base + BitVec.ofNat 64 (32 * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero,
      VkabAtotalBndFaceArrayAt]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, VkabAtotalBndFaceArrayAt]
    rw [ih (base + 32#64)]
    have hptr : base + 32#64 + BitVec.ofNat 64 (32 * rest.length) =
        base + BitVec.ofNat 64 (32 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkab_cell3Out_load_fields {base : BitVec 64} {cs : List AtotalCadCell3Model}
    {idx : Nat} (hidx : idx < cs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkabAtotalCell3OutArrayAt base cs ⋆ R) m) :
    let cl := cs[idx]'hidx
    let p := base + BitVec.ofNat 64 (64 * idx)
    cl.baseId < 2 ^ 32 ∧ cl.isSection < 2 ^ 32 ∧ cl.keep3d < 2 ^ 32 ∧ cl.inClosure < 2 ^ 32 ∧
    loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 cl.baseId) ∧
    loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 cl.isSection) ∧
    loadVal m i32 (p + 52#64) = some (BitVec.ofNat 32 cl.keep3d) ∧
    loadVal m i32 (p + 56#64) = some (BitVec.ofNat 32 cl.inClosure) := by
  have hsp : cs = cs.take idx ++ (cs[idx]'hidx :: cs.drop (idx + 1)) := by
    calc cs = cs.take idx ++ cs.drop idx := (List.take_append_drop idx cs).symm
      _ = cs.take idx ++ (cs[idx]'hidx :: cs.drop (idx + 1)) := by
        rw [List.drop_eq_getElem_cons hidx]
  rw [hsp, vkab_atotalCell3OutArrayAt_append, List.length_take_of_le (by omega)] at hm
  simp only [VkabAtotalCell3OutArrayAt] at hm
  obtain ⟨m1, m2, hu, hdj,
    ⟨_, hb32, _, hs32, _, _, hk32, hcl32, ws, hw16, hArr,
     _, hw1, _, hw3, _, _, hw13, hw14, _⟩, hRest⟩ := sep_iff.mp
    (fperm% hm : (VkabAtotalCell3OutAt (base + BitVec.ofNat 64 (64 * idx)) (cs[idx]'hidx) ⋆ _) m)
  have hA := sep_iff.mpr ⟨m1, m2, hu, hdj, hArr, hRest⟩
  have hL := fun (i : Nat) (hi : i < 16) (v : BitVec 32) (hwi : ws[i]? = some v) => by
    have h1 := vkab_array32_load (i := i) (by omega) hA
    have hEq : ws[i]'(by omega) = v := by
      rw [List.getElem?_eq_getElem (by omega)] at hwi; exact Option.some.inj hwi
    rwa [hEq] at h1
  exact ⟨hb32, hs32, hk32, hcl32, hL 1 (by omega) _ hw1, hL 3 (by omega) _ hw3,
    hL 13 (by omega) _ hw13, hL 14 (by omega) _ hw14⟩

private theorem vkab_cell3Out_set_inClosure {base : BitVec 64} (cs : List AtotalCadCell3Model)
    {idx : Nat} (hidx : idx < cs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkabAtotalCell3OutArrayAt base cs ⋆ R) m) :
    let p := base + BitVec.ofNat 64 (64 * idx)
    storeOk m i32 (p + 56#64) ∧
    (VkabAtotalCell3OutArrayAt base (cs.set idx { cs[idx]'hidx with inClosure := 1 }) ⋆ R)
      (storeMem m i32 (p + 56#64) 1#32) := by
  have hsp : cs = cs.take idx ++ (cs[idx]'hidx :: cs.drop (idx + 1)) := by
    calc cs = cs.take idx ++ cs.drop idx := (List.take_append_drop idx cs).symm
      _ = cs.take idx ++ (cs[idx]'hidx :: cs.drop (idx + 1)) := by
        rw [List.drop_eq_getElem_cons hidx]
  have hset : cs.set idx { cs[idx]'hidx with inClosure := 1 } =
      cs.take idx ++ ({ cs[idx]'hidx with inClosure := 1 } :: cs.drop (idx + 1)) := by
    rw [List.set_eq_take_append_cons_drop]; simp [hidx]
  rw [hsp, vkab_atotalCell3OutArrayAt_append, List.length_take_of_le (by omega)] at hm
  simp only [VkabAtotalCell3OutArrayAt] at hm
  obtain ⟨m1, m2, hu, hdj,
    ⟨h0, h1, h2, h3, h4, h5, h6, _, ws, hw16, hArr,
     w0, w1, w2, w3, w6, w7, w13, _, w15⟩, hRest⟩ := sep_iff.mp
    (fperm% hm : (VkabAtotalCell3OutAt (base + BitVec.ofNat 64 (64 * idx)) (cs[idx]'hidx) ⋆ _) m)
  obtain ⟨hst, hm'⟩ := vkab_array32_store (i := 14) (by omega) 1#32
    (sep_iff.mpr ⟨m1, m2, hu, hdj, hArr, hRest⟩)
  refine ⟨hst, ?_⟩
  obtain ⟨mA, mB, hu', hdj', hArr', hRest'⟩ := sep_iff.mp hm'
  have hSetNe : ∀ {k : Nat} {v : BitVec 32}, k ≠ 14 → ws[k]? = some v →
      (ws.set 14 1#32)[k]? = some v := fun hne hk => by
    rw [List.getElem?_set_ne (by omega)]; exact hk
  have hOut' : VkabAtotalCell3OutAt (base + BitVec.ofNat 64 (64 * idx))
      { cs[idx]'hidx with inClosure := 1 } mA :=
    ⟨h0, h1, h2, h3, h4, h5, h6, by simp, ws.set 14 1#32, by simp [hw16], hArr',
     hSetNe (by omega) w0, hSetNe (by omega) w1, hSetNe (by omega) w2, hSetNe (by omega) w3,
     hSetNe (by omega) w6, hSetNe (by omega) w7, hSetNe (by omega) w13,
     by rw [List.getElem?_set_self (by omega)], hSetNe (by omega) w15⟩
  have hComb : (VkabAtotalCell3OutAt (base + BitVec.ofNat 64 (64 * idx))
      { cs[idx]'hidx with inClosure := 1 } ⋆ _) _ := sep_iff.mpr ⟨mA, mB, hu', hdj', hOut', hRest'⟩
  rw [hset, vkab_atotalCell3OutArrayAt_append, List.length_take_of_le (by omega)]
  simp only [VkabAtotalCell3OutArrayAt]; fperm hComb

private theorem vkab_cad_slot_init9 {p : BitVec 64} {cl : AtotalCadCell3Model}
    (v0 v1 v2 v3 v6 v7 v13 v14 v15 : BitVec 32)
    (h0 : cl.cellId < 2 ^ 32) (h1 : cl.baseId < 2 ^ 32) (h2 : cl.stackPos < 2 ^ 32)
    (h3 : cl.isSection < 2 ^ 32) (h4 : cl.inA < 2 ^ 32) (h5 : cl.inB < 2 ^ 32)
    (h6 : cl.keep3d < 2 ^ 32) (h7 : cl.inClosure < 2 ^ 32)
    (e0 : v0 = BitVec.ofNat 32 cl.cellId) (e1 : v1 = BitVec.ofNat 32 cl.baseId)
    (e2 : v2 = BitVec.ofNat 32 cl.stackPos) (e3 : v3 = BitVec.ofNat 32 cl.isSection)
    (e6 : v6 = BitVec.ofNat 32 cl.inA) (e7 : v7 = BitVec.ofNat 32 cl.inB)
    (e13 : v13 = BitVec.ofNat 32 cl.keep3d) (e14 : v14 = BitVec.ofNat 32 cl.inClosure)
    (e15 : v15 = cl.flags)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkabAtotalCell3Slot p ⋆ R) m) :
    let m1 := storeMem m i32 p v0; let m2 := storeMem m1 i32 (p + 4#64) v1
    let m3 := storeMem m2 i32 (p + 8#64) v2; let m4 := storeMem m3 i32 (p + 12#64) v3
    let m5 := storeMem m4 i32 (p + 24#64) v6; let m6 := storeMem m5 i32 (p + 28#64) v7
    let m7 := storeMem m6 i32 (p + 52#64) v13; let m8 := storeMem m7 i32 (p + 56#64) v14
    let m9 := storeMem m8 i32 (p + 60#64) v15
    storeOk m i32 p ∧ storeOk m1 i32 (p + 4#64) ∧ storeOk m2 i32 (p + 8#64) ∧
    storeOk m3 i32 (p + 12#64) ∧ storeOk m4 i32 (p + 24#64) ∧ storeOk m5 i32 (p + 28#64) ∧
    storeOk m6 i32 (p + 52#64) ∧ storeOk m7 i32 (p + 56#64) ∧ storeOk m8 i32 (p + 60#64) ∧
    (VkabAtotalCell3OutAt p cl ⋆ R) m9 := by
  obtain ⟨m1, m2, hu, hdj, ⟨ws, hw16, hArr⟩, hRest⟩ := sep_iff.mp hm
  have hA0 : (array (t := i32) p ws ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hArr, hRest⟩
  obtain ⟨s0, hA1⟩ := vkab_array32_store (i := 0) (by omega) v0 hA0
  rw [show p + BitVec.ofNat 64 (4 * 0) = p by simp] at s0 hA1
  obtain ⟨s1, hA2⟩ := vkab_array32_store (i := 1) (by simp [hw16]) v1 hA1
  obtain ⟨s2, hA3⟩ := vkab_array32_store (i := 2) (by simp [hw16]) v2 hA2
  obtain ⟨s3, hA4⟩ := vkab_array32_store (i := 3) (by simp [hw16]) v3 hA3
  obtain ⟨s4, hA5⟩ := vkab_array32_store (i := 6) (by simp [hw16]) v6 hA4
  obtain ⟨s5, hA6⟩ := vkab_array32_store (i := 7) (by simp [hw16]) v7 hA5
  obtain ⟨s6, hA7⟩ := vkab_array32_store (i := 13) (by simp [hw16]) v13 hA6
  obtain ⟨s7, hA8⟩ := vkab_array32_store (i := 14) (by simp [hw16]) v14 hA7
  obtain ⟨s8, hA9⟩ := vkab_array32_store (i := 15) (by simp [hw16]) v15 hA8
  refine ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, ?_⟩
  obtain ⟨mA, mB, hu', hdj', hArr', hRest'⟩ := sep_iff.mp hA9
  refine sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨h0, h1, h2, h3, h4, h5, h6, h7, _, by simp [hw16],
    hArr', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hRest'⟩ <;>
    simp [hw16, e0, e1, e2, e3, e6, e7, e13, e14, e15]

public theorem vkab_cad_call_cls {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {solPtr ptPtr scrPtr outP : BitVec 64} {scrCap : Nat}
    {sol : VkabSolidDescModel} {pt : VkabPt3Model} {mR m : Mem 64}
    {P : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont rs}
    (hCls : Γ.Has "brep_vkab_classify_point_csg" vkabClassifyPointCsgSpec)
    (hSolNe : solPtr ≠ 0#64) (hPtNe : ptPtr ≠ 0#64) (hScrNe : scrPtr ≠ 0#64)
    (hOutNe : outP ≠ 0#64) (hSC64 : scrCap < 2 ^ 64)
    (hSolR : VkabSolidDescRoAt solPtr sol mR) (hPtR : VkabPt3RoAt ptPtr pt mR)
    (hm : (VkabWord64Slots scrPtr scrCap ⋆ VkabWord64Slots outP 1 ⋆ P ⋆ Eq mR) m)
    (hFail : ∀ (rc : BitVec 64) (m' : Mem 64), (rc = 3#64 ∨ rc = 5#64) →
      ¬ (VkabSolidDescValid sol ∧ vkabInCoord pt.x ∧ vkabInCoord pt.y ∧ vkabInCoord pt.z ∧
        sol.nodes.length ≤ scrCap) → wp Γ Q X (k (rc, ())) m')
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

public theorem vkab_cad_post_fail {rc : BitVec 64} (hne : rc ≠ BitVec.ofNat 64 vkabOk)
    {outPtr cPtr bfPtr scrPtr : BitVec 64} {solA solB : VkabSolidDescModel}
    {base : List AtotalBaseCell2DModel} {wits : List VkabCellWitnessModel}
    {adjs : List AtotalCadAdjModel} {sheets : List AtotalSheetModel}
    {scrCap op cCap bCap : Nat} {R : Mem 64 → Prop} {m' : Mem 64}
    (hN : ¬ VkabCadEscalateValid solA solB base wits adjs sheets scrCap op cCap bCap) :
    VkabCadEscalatePost rc outPtr cPtr bfPtr scrPtr solA solB base wits adjs sheets
      scrCap op cCap bCap R m' :=
  ⟨⟨fun h => absurd h hne, fun hv => absurd hv hN⟩, fun h => absurd h hne⟩

@[expose] public def vkabCadInitPrefix (solA solB : VkabSolidDescModel)
    (base : List AtotalBaseCell2DModel) (wits : List VkabCellWitnessModel) (b : Nat) :
    List AtotalCadCell3Model :=
  (List.range b).flatMap fun i =>
    let bc := base.getD i default
    vkabCadInitStack solA solB wits i bc.dim2 bc.stackFirst bc.stackLen

public theorem vkab_cad_init_prefix_succ (solA solB : VkabSolidDescModel)
    (base : List AtotalBaseCell2DModel) (wits : List VkabCellWitnessModel)
    {b : Nat} (hb : b < base.length) :
    vkabCadInitPrefix solA solB base wits (b + 1) =
      vkabCadInitPrefix solA solB base wits b ++
      vkabCadInitStack solA solB wits b (base[b]'hb).dim2
        (base[b]'hb).stackFirst (base[b]'hb).stackLen := by
  simp only [vkabCadInitPrefix, List.range_succ, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  congr 1; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]; rfl

private theorem vkab_cad_init_stack_take_succ (solA solB : VkabSolidDescModel)
    (wits : List VkabCellWitnessModel) (b d2 sf sl p : Nat) (hp : p < sl) :
    (vkabCadInitStack solA solB wits b d2 sf sl).take (p + 1) =
      (vkabCadInitStack solA solB wits b d2 sf sl).take p ++
      [(vkabCadInitStack solA solB wits b d2 sf sl)[p]'(by simp [vkabCadInitStack, hp])] :=
  List.take_succ_eq_append_getElem (by simp [vkabCadInitStack, hp])

public theorem vkab_cad_init_prefix_len (solA solB : VkabSolidDescModel)
    (base : List AtotalBaseCell2DModel) (wits : List VkabCellWitnessModel) (b : Nat)
    (hb : b ≤ base.length) :
    (vkabCadInitPrefix solA solB base wits b).length = atotalStackPrefixSum base b := by
  induction b with
  | zero => simp [vkabCadInitPrefix, atotalStackPrefixSum]
  | succ k ih =>
    have hk : k < base.length := by omega
    rw [vkab_cad_init_prefix_succ solA solB base wits hk, List.length_append, ih (by omega)]
    simp [vkabCadInitStack, atotalStackPrefixSum, List.getElem?_eq_getElem hk]

public theorem vkab_cad_init_base_lt (solA solB : VkabSolidDescModel)
    (base : List AtotalBaseCell2DModel) (wits : List VkabCellWitnessModel)
    (c : AtotalCadCell3Model) (hc : c ∈ vkabCadInitCells solA solB base wits) :
    c.baseId < base.length ∧ c.isSection ≤ 1 := by
  simp only [vkabCadInitCells, List.mem_flatMap, List.mem_range] at hc
  obtain ⟨b, hb, hcb⟩ := hc
  simp only [vkabCadInitStack, List.mem_map, List.mem_range] at hcb
  obtain ⟨p, _, rfl⟩ := hcb; dsimp only; exact ⟨hb, by omega⟩

public theorem vkab_cad_classify_preserves (base : List AtotalBaseCell2DModel)
    (cells : List AtotalCadCell3Model) (op : Nat) :
    let cs := atotalClassifyOpenCells base cells op
    cs.length = cells.length ∧
    (∀ (i : Nat) (hi : i < cells.length),
      let c := cs[i]'(by simp [cs, atotalClassifyOpenCells, hi])
      c.baseId = (cells[i]'hi).baseId ∧ c.isSection = (cells[i]'hi).isSection ∧ c.keep3d ≤ 1) := by
  refine ⟨by simp [atotalClassifyOpenCells], fun i hi => ?_⟩
  simp only [atotalClassifyOpenCells, List.getElem_map, atotalClassifyCell]
  split
  · dsimp only; refine ⟨rfl, rfl, ?_⟩
    unfold atotalBoolOpBit; split <;> (try split) <;> (try split) <;> omega
  · exact ⟨rfl, rfl, Nat.zero_le 1⟩

private theorem vkab_cad_prop_step_len (cells : List AtotalCadCell3Model)
    (ad : AtotalCadAdjModel) : (atotalPropAdjStep cells ad).length = cells.length := by
  unfold atotalPropAdjStep; split <;> simp

private theorem vkab_cad_prop_step_preserves (cells : List AtotalCadCell3Model)
    (ad : AtotalCadAdjModel) (i : Nat) (hi : i < cells.length) :
    let c := (atotalPropAdjStep cells ad)[i]'(by rw [vkab_cad_prop_step_len]; exact hi)
    c.baseId = (cells[i]'hi).baseId ∧ c.isSection = (cells[i]'hi).isSection ∧
    c.keep3d = (cells[i]'hi).keep3d := by
  unfold atotalPropAdjStep; split
  · by_cases hEq : ad.lowCell = i
    · subst hEq
      simp only [List.getElem_set_self, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        Option.getD_some, and_self]
    · simp only [List.getElem_set_ne hEq, and_self]
  · exact ⟨rfl, rfl, rfl⟩

public theorem vkab_cad_prop_fold_len (cells : List AtotalCadCell3Model)
    (adjs : List AtotalCadAdjModel) :
    (adjs.foldl atotalPropAdjStep cells).length = cells.length := by
  induction adjs generalizing cells with
  | nil => rfl
  | cons a rest ih => simp only [List.foldl_cons]; rw [ih, vkab_cad_prop_step_len]

public theorem vkab_cad_prop_fold_preserves (cells : List AtotalCadCell3Model)
    (adjs : List AtotalCadAdjModel) (i : Nat) (hi : i < cells.length) :
    let c := (adjs.foldl atotalPropAdjStep cells)[i]'(by rw [vkab_cad_prop_fold_len]; exact hi)
    c.baseId = (cells[i]'hi).baseId ∧ c.isSection = (cells[i]'hi).isSection ∧
    c.keep3d = (cells[i]'hi).keep3d := by
  induction adjs generalizing cells with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons a rest ih =>
    simp only [List.foldl_cons]
    have hi1 : i < (atotalPropAdjStep cells a).length := by rw [vkab_cad_prop_step_len]; exact hi
    have h2 := ih (atotalPropAdjStep cells a) hi1
    have h1 := vkab_cad_prop_step_preserves cells a i hi
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

public theorem vkab_cad_killed_take_step (base : List AtotalBaseCell2DModel)
    (cells : List AtotalCadCell3Model) {c : Nat} (hc : c < cells.length) :
    let cl := cells[c]'hc
    let d2 := (base.getD cl.baseId default).dim2
    vkabCadKilledLowCount base (cells.take (c + 1)) =
      vkabCadKilledLowCount base (cells.take c) +
      (if (d2 < 2 ∨ cl.isSection = 1) ∧ cl.inClosure = 0 then 1 else 0) := by
  simp only [vkabCadKilledLowCount, List.take_succ_eq_append_getElem hc, List.filter_append,
    List.length_append, List.filter_cons, List.filter_nil]
  congr 1
  by_cases hP : ((base.getD (cells[c]'hc).baseId default).dim2 < 2 ∨ (cells[c]'hc).isSection = 1) ∧
      (cells[c]'hc).inClosure = 0
  · have hT : ((decide ((base.getD (cells[c]'hc).baseId default).dim2 < 2) ||
        (cells[c]'hc).isSection == 1) && (cells[c]'hc).inClosure == 0) = true := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]; exact hP
    split
    · simp only [List.length_singleton]
    · rename_i hN; exact absurd hT hN
  · have hF : ((decide ((base.getD (cells[c]'hc).baseId default).dim2 < 2) ||
        (cells[c]'hc).isSection == 1) && (cells[c]'hc).inClosure == 0) = false := by
      cases hB : ((decide ((base.getD (cells[c]'hc).baseId default).dim2 < 2) ||
          (cells[c]'hc).isSection == 1) && (cells[c]'hc).inClosure == 0)
      · rfl
      · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hB
        exact absurd hB hP
    split
    · rename_i hB; exact absurd (hF.symm.trans hB) (by decide)
    · simp only [List.length_nil]

private theorem vkab_cad_extract_bnd_aux_append (cells : List AtotalCadCell3Model)
    (xs ys : List AtotalSheetModel) (k : Nat) :
    atotalExtractRegBoundaryAux cells (xs ++ ys) k =
      atotalExtractRegBoundaryAux cells xs k ++
      atotalExtractRegBoundaryAux cells ys
        (k + (atotalExtractRegBoundaryAux cells xs k).length) := by
  induction xs generalizing k with
  | nil => simp [atotalExtractRegBoundaryAux]
  | cons x rest ih =>
    simp only [List.cons_append, atotalExtractRegBoundaryAux]
    split
    · simp only [List.cons_append, List.length_cons]
      rw [ih (k + 1), show k + 1 + (atotalExtractRegBoundaryAux cells rest (k + 1)).length =
        k + ((atotalExtractRegBoundaryAux cells rest (k + 1)).length + 1) by omega]
    · exact ih k

public theorem vkab_cad_extract_bnd_step (cells : List AtotalCadCell3Model)
    (sheets : List AtotalSheetModel) {s : Nat} (hs : s < sheets.length) :
    let sh := sheets[s]'hs
    let kb := (cells.getD sh.cellBelow default).keep3d
    let ka := (cells.getD sh.cellAbove default).keep3d
    let prev := atotalExtractRegBoundary cells (sheets.take s)
    atotalExtractRegBoundary cells (sheets.take (s + 1)) =
      if kb ≠ ka then
        prev ++ [if kb = 1 then
          { outId := prev.length, sheetId := sh.sheetId, surfId := sh.surfId,
            cellIn := sh.cellBelow, cellOut := sh.cellAbove, orient := 1,
            uvLoopId := sh.uvLoopId, flags := atotalFlagActive }
        else
          { outId := prev.length, sheetId := sh.sheetId, surfId := sh.surfId,
            cellIn := sh.cellAbove, cellOut := sh.cellBelow, orient := -1,
            uvLoopId := sh.uvLoopId, flags := atotalFlagActive }]
      else prev := by
  dsimp only [atotalExtractRegBoundary]
  rw [List.take_succ_eq_append_getElem hs, vkab_cad_extract_bnd_aux_append, Nat.zero_add]
  simp only [atotalExtractRegBoundaryAux]
  by_cases hNe : (cells.getD (sheets[s]'hs).cellBelow default).keep3d ≠
      (cells.getD (sheets[s]'hs).cellAbove default).keep3d
  · have hT : ((cells.getD (sheets[s]'hs).cellBelow default).keep3d !=
        (cells.getD (sheets[s]'hs).cellAbove default).keep3d) = true := bne_iff_ne.mpr hNe
    simp only [hT, ↓reduceIte]
    rw [ite_eq_left_iff.mpr fun h => absurd hNe h]
    by_cases h1 : (cells.getD (sheets[s]'hs).cellBelow default).keep3d = 1
    · simp only [h1, beq_self_eq_true, ↓reduceIte]
    · have h1F : ((cells.getD (sheets[s]'hs).cellBelow default).keep3d == 1) = false :=
        beq_eq_false_iff_ne.mpr h1
      simp only [h1F, h1, Bool.false_eq_true, ↓reduceIte]
  · have hF : ((cells.getD (sheets[s]'hs).cellBelow default).keep3d !=
        (cells.getD (sheets[s]'hs).cellAbove default).keep3d) = false :=
      bne_eq_false_iff_eq.mpr (Classical.not_not.mp hNe)
    simp only [hF, hNe, Bool.false_eq_true, ↓reduceIte, List.append_nil]

public theorem vkab_cad_bf_emit_step {bfPtr nOut : BitVec 64} {nSheets : Nat}
    {bnd : List AtotalBndFaceModel} {fc : AtotalBndFaceModel} {P : Mem 64 → Prop} {m : Mem 64}
    (hLen : nOut.toNat = bnd.length) (hLt : nOut.toNat < nSheets)
    (h0 : fc.outId < 2 ^ 32) (h1 : fc.sheetId < 2 ^ 32) (h2 : fc.surfId < 2 ^ 32)
    (h3 : fc.cellIn < 2 ^ 32) (h4 : fc.cellOut < 2 ^ 32) (h5 : vkabInI32 fc.orient)
    (h6 : fc.uvLoopId < 2 ^ 32)
    (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 32)
    (e0 : v0 = BitVec.ofNat 32 fc.outId) (e1 : v1 = BitVec.ofNat 32 fc.sheetId)
    (e2 : v2 = BitVec.ofNat 32 fc.surfId) (e3 : v3 = BitVec.ofNat 32 fc.cellIn)
    (e4 : v4 = BitVec.ofNat 32 fc.cellOut) (e5 : v5 = BitVec.ofInt 32 fc.orient)
    (e6 : v6 = BitVec.ofNat 32 fc.uvLoopId) (e7 : v7 = fc.flags)
    (hm : (VkabAtotalBndFaceArrayAt bfPtr bnd ⋆
           VkabU32x8Slots (bfPtr + BitVec.ofNat 64 (32 * nOut.toNat))
             (nSheets - nOut.toNat) ⋆ P) m) :
    let p := bfPtr + nOut * 32#64
    let m1 := storeMem m i32 p v0; let m2 := storeMem m1 i32 (p + 4#64) v1
    let m3 := storeMem m2 i32 (p + 8#64) v2; let m4 := storeMem m3 i32 (p + 12#64) v3
    let m5 := storeMem m4 i32 (p + 16#64) v4; let m6 := storeMem m5 i32 (p + 20#64) v5
    let m7 := storeMem m6 i32 (p + 24#64) v6; let m8 := storeMem m7 i32 (p + 28#64) v7
    storeOk m i32 p ∧ storeOk m1 i32 (p + 4#64) ∧ storeOk m2 i32 (p + 8#64) ∧
    storeOk m3 i32 (p + 12#64) ∧ storeOk m4 i32 (p + 16#64) ∧ storeOk m5 i32 (p + 20#64) ∧
    storeOk m6 i32 (p + 24#64) ∧ storeOk m7 i32 (p + 28#64) ∧
    (∃ Q2, (Q2 ⋆ P) m2) ∧ (∃ Q6, (Q6 ⋆ P) m6) ∧
    (VkabAtotalBndFaceArrayAt bfPtr (bnd ++ [fc]) ⋆
     VkabU32x8Slots (bfPtr + BitVec.ofNat 64 (32 * (nOut.toNat + 1)))
       (nSheets - (nOut.toNat + 1)) ⋆ P) m8 := by
  have hOff := vkab_bv64_mul_off bfPtr nOut 32
  rw [show nSheets - nOut.toNat = 1 + (nSheets - (nOut.toNat + 1)) by omega,
      vkab_u32x8Slots_append] at hm
  simp only [VkabU32x8Slots] at hm
  have hNext : bfPtr + BitVec.ofNat 64 (32 * nOut.toNat) + BitVec.ofNat 64 (32 * 1) =
      bfPtr + BitVec.ofNat 64 (32 * (nOut.toNat + 1)) := by
    rw [BitVec.add_assoc]; congr 1; wnf_omega
  rw [hNext] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨ws, hw8, hArr⟩, hRest⟩ := sep_iff.mp
    (fperm% hm : ((fun mx => ∃ ws : List (BitVec 32), ws.length = 8 ∧
      array (t := i32) (bfPtr + BitVec.ofNat 64 (32 * nOut.toNat)) ws mx) ⋆ _) m)
  obtain ⟨s0, ha1⟩ := vkab_array32_store (i := 0) (by omega) v0
    (sep_iff.mpr ⟨m1, m2, hu, hdj, hArr, hRest⟩)
  obtain ⟨s1, ha2⟩ := vkab_array32_store (i := 1) (by simp [hw8]) v1 ha1
  obtain ⟨s2, ha3⟩ := vkab_array32_store (i := 2) (by simp [hw8]) v2 ha2
  obtain ⟨s3, ha4⟩ := vkab_array32_store (i := 3) (by simp [hw8]) v3 ha3
  obtain ⟨s4, ha5⟩ := vkab_array32_store (i := 4) (by simp [hw8]) v4 ha4
  obtain ⟨s5, ha6⟩ := vkab_array32_store (i := 5) (by simp [hw8]) v5 ha5
  obtain ⟨s6, ha7⟩ := vkab_array32_store (i := 6) (by simp [hw8]) v6 ha6
  obtain ⟨s7, ha8⟩ := vkab_array32_store (i := 7) (by simp [hw8]) v7 ha7
  rw [← hOff] at s0 s1 s2 s3 s4 s5 s6 s7 ha2 ha6 ha8
  simp only [Nat.mul_zero, BitVec.add_zero] at s0 s1 s2 s3 s4 s5 s6 s7 ha2 ha6 ha8
  refine ⟨s0, s1, s2, s3, s4, s5, s6, s7, ⟨_, by fperm ha2⟩, ⟨_, by fperm ha6⟩, ?_⟩
  rw [vkab_atotalBndFaceArrayAt_append, ← hLen]; simp only [VkabAtotalBndFaceArrayAt]
  obtain ⟨mA, mB, huA, hdjA, hArr8, hRestA⟩ := sep_iff.mp ha8
  rw [hOff] at hArr8
  have hWsEq : (((((((ws.set 0 v0).set 1 v1).set 2 v2).set 3 v3).set 4 v4).set 5 v5).set 6 v6).set 7
      v7 = [v0, v1, v2, v3, v4, v5, v6, v7] := by
    rcases ws with
      _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
      <;> (try simp at hw8)
    simp
  rw [hWsEq, e0, e1, e2, e3, e4, e5, e6, e7] at hArr8
  have hFcAt : VkabAtotalBndFaceAt (bfPtr + BitVec.ofNat 64 (32 * nOut.toNat)) fc mA :=
    ⟨h0, h1, h2, h3, h4, h5, h6, hArr8⟩
  have hComb := sep_iff.mpr ⟨mA, mB, huA, hdjA, hFcAt, hRestA⟩; fperm hComb

public theorem vkab_cad_unpack_out {outPtr cPtr bfPtr scrPtr : BitVec 64}
    {cCap bCap nWits nSheets scrCap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hMem : (VkabCadOutRegion outPtr cPtr bfPtr cCap bCap nWits nSheets ⋆
      VkabWord64Slots scrPtr scrCap ⋆ R) m) :
    ∃ mR : Mem 64, R mR ∧ cCap < 2 ^ 64 ∧ bCap < 2 ^ 64 ∧ cPtr ≠ 0#64 ∧ bfPtr ≠ 0#64 ∧
      outPtr + 32#64 ≠ 0#64 ∧ outPtr + 40#64 ≠ 0#64 ∧
      (cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 cCap) ⋆
       cell64 (outPtr + 16#64) bfPtr ⋆ cell64 (outPtr + 24#64) (BitVec.ofNat 64 bCap) ⋆
       VkabWord64Slots (outPtr + 32#64) 2 ⋆
       (if nWits ≤ cCap ∧ nSheets ≤ bCap then
          VkabAtotalCell3Slots cPtr nWits ⋆ VkabU32x8Slots bfPtr nSheets
        else emp) ⋆ VkabWord64Slots scrPtr scrCap ⋆ Eq mR) m := by
  obtain ⟨mO, mR, huR, hdjR, hO, hRm⟩ := sep_iff.mp
    (fperm% hMem : ((VkabCadOutRegion outPtr cPtr bfPtr cCap bCap nWits nSheets ⋆
      VkabWord64Slots scrPtr scrCap) ⋆ R) m)
  obtain ⟨mOut, mScr, huO, hdjO, ⟨hc64, hb64, hcNe, hbNe, h32, h40, hC⟩, hScrM⟩ := sep_iff.mp hO
  refine ⟨mR, hRm, hc64, hb64, hcNe, hbNe, h32, h40, ?_⟩
  have h1 := sep_iff.mpr ⟨mO, mR, huR, hdjR, sep_iff.mpr ⟨mOut, mScr, huO, hdjO, hC, hScrM⟩, rfl⟩
  fperm h1

public theorem vkab_cad_finish_ok {outPtr cPtr bfPtr scrPtr : BitVec 64}
    {solA solB : VkabSolidDescModel} {base : List AtotalBaseCell2DModel}
    {wits : List VkabCellWitnessModel} {adjs : List AtotalCadAdjModel}
    {sheets : List AtotalSheetModel} {scrCap op cCap bCap : Nat} {nOut killed : BitVec 64}
    {R : Mem 64 → Prop} {mR m : Mem 64} (hRm : R mR)
    (hValid : VkabCadEscalateValid solA solB base wits adjs sheets scrCap op cCap bCap)
    (hLenC : (atotalRegularizeBool3D base (vkabCadInitCells solA solB base wits) adjs op).length =
      wits.length)
    (hNOutEq : nOut.toNat = (atotalExtractRegBoundary
      (atotalRegularizeBool3D base (vkabCadInitCells solA solB base wits) adjs op) sheets).length)
    (hNOutLe : nOut.toNat ≤ sheets.length)
    (hKillEq : killed.toNat = vkabCadKilledLowCount base
      (atotalRegularizeBool3D base (vkabCadInitCells solA solB base wits) adjs op))
    (hKillLe : killed.toNat ≤ wits.length)
    (hm : (cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 cCap) ⋆
           cell64 (outPtr + 16#64) bfPtr ⋆ cell64 (outPtr + 24#64) (BitVec.ofNat 64 bCap) ⋆
           VkabWord64Slots (outPtr + 32#64) 1 ⋆ VkabWord64Slots (outPtr + 40#64) 1 ⋆
           VkabAtotalCell3OutArrayAt cPtr
             (atotalRegularizeBool3D base (vkabCadInitCells solA solB base wits) adjs op) ⋆
           VkabAtotalBndFaceArrayAt bfPtr (atotalExtractRegBoundary
             (atotalRegularizeBool3D base (vkabCadInitCells solA solB base wits) adjs op) sheets) ⋆
           VkabU32x8Slots (bfPtr + BitVec.ofNat 64 (32 * nOut.toNat)) (sheets.length - nOut.toNat) ⋆
           VkabWord64Slots scrPtr scrCap ⋆ Eq mR) m) :
    let m1 := storeMem m i64 (outPtr + 32#64) nOut
    let m2 := storeMem m1 i64 (outPtr + 40#64) killed
    storeOk m i64 (outPtr + 32#64) ∧ storeOk m1 i64 (outPtr + 40#64) ∧
    VkabCadEscalatePost 1#64 outPtr cPtr bfPtr scrPtr solA solB base wits adjs sheets
      scrCap op cCap bCap R m2 := by
  obtain ⟨stBnd, hM1⟩ := vkab_word64Slots_one_store nOut
    (fperm% hm : (VkabWord64Slots (outPtr + 32#64) 1 ⋆ _) m)
  obtain ⟨stKil, hM2⟩ := vkab_word64Slots_one_store killed
    (fperm% hM1 : (VkabWord64Slots (outPtr + 40#64) 1 ⋆ _) _)
  refine ⟨stBnd, stKil, ⟨fun _ => hValid, fun _ => rfl⟩, fun _ => ?_⟩
  have h1 := vkab_thaw_eq hRm (fperm% hM2 :
    ((cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 cCap) ⋆
      cell64 (outPtr + 16#64) bfPtr ⋆ cell64 (outPtr + 24#64) (BitVec.ofNat 64 bCap) ⋆
      cell64 (outPtr + 32#64) nOut ⋆ cell64 (outPtr + 40#64) killed ⋆
      VkabAtotalCell3OutArrayAt cPtr
        (atotalRegularizeBool3D base (vkabCadInitCells solA solB base wits) adjs op) ⋆
      VkabAtotalBndFaceArrayAt bfPtr (atotalExtractRegBoundary
        (atotalRegularizeBool3D base (vkabCadInitCells solA solB base wits) adjs op) sheets) ⋆
      VkabU32x8Slots (bfPtr + BitVec.ofNat 64 (32 * nOut.toNat)) (sheets.length - nOut.toNat) ⋆
      VkabWord64Slots scrPtr scrCap) ⋆ Eq mR) _)
  dsimp only; rw [← vkab_bv64_eq_ofNat hNOutEq, ← vkab_bv64_eq_ofNat hKillEq, ← hNOutEq]
  exact ⟨hLenC, by omega, by omega, by fperm h1⟩

private theorem vkab_cad_split_cell_slot {cPtr : BitVec 64} {idx n : Nat} (hlt : idx < n)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkabAtotalCell3Slots (cPtr + BitVec.ofNat 64 (64 * idx)) (n - idx) ⋆ R) m) :
    (VkabAtotalCell3Slot (cPtr + BitVec.ofNat 64 (64 * idx)) ⋆
     VkabAtotalCell3Slots (cPtr + BitVec.ofNat 64 (64 * (idx + 1))) (n - (idx + 1)) ⋆ R) m := by
  rw [show n - idx = 1 + (n - (idx + 1)) by omega, vkab_atotalCell3Slots_append] at hm
  simp only [VkabAtotalCell3Slots] at hm
  have hN : cPtr + BitVec.ofNat 64 (64 * idx) + BitVec.ofNat 64 (64 * 1) =
      cPtr + BitVec.ofNat 64 (64 * (idx + 1)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
  rw [hN] at hm; fperm hm

public theorem vkab_cad_sl_bound {sf sl nc : Nat} {sumSt : BitVec 64}
    (hSf32 : sf < 2 ^ 32) (hSl32 : sl < 2 ^ 32) (hNc64 : nc < 2 ^ 64) (hSum : sumSt.toNat ≤ nc)
    (hSfEq : BitVec.setWidth 64 (BitVec.ofNat 32 sf) = sumSt)
    (hSlFit : (BitVec.setWidth 64 (BitVec.ofNat 32 sl)).toNat ≤
      (BitVec.ofNat 64 nc - BitVec.setWidth 64 (BitVec.ofNat 32 sf)).toNat) :
    sf = sumSt.toNat ∧ sl ≤ nc - sumSt.toNat := by
  have hSfN := vkab_bv32_zext64_toNat sf hSf32; have hSlN := vkab_bv32_zext64_toNat sl hSl32
  have hSfSum : sf = sumSt.toNat := by have := congrArg BitVec.toNat hSfEq; rwa [hSfN] at this
  have hLe : (BitVec.setWidth 64 (BitVec.ofNat 32 sf)).toNat ≤ (BitVec.ofNat 64 nc).toNat := by
    rw [hSfN, vkab_bv64_ofNat_toNat hNc64]; omega
  rw [hSlN, vkab_bv64_sub_toNat hLe, vkab_bv64_ofNat_toNat hNc64, hSfN] at hSlFit
  exact ⟨hSfSum, by omega⟩

public theorem vkab_cad_cid_off (base : BitVec 64) {sf : Nat} {sumSt p : BitVec 64}
    (hSfEq : BitVec.setWidth 64 (BitVec.ofNat 32 sf) = sumSt)
    (hLt : sumSt.toNat + p.toNat < 2 ^ 64) :
    base + (BitVec.setWidth 64 (BitVec.ofNat 32 sf) + p) * 64#64 =
      base + BitVec.ofNat 64 (64 * (sumSt.toNat + p.toNat)) := by
  rw [vkab_bv64_mul_off, hSfEq, BitVec.toNat_add, Nat.mod_eq_of_lt hLt]

public theorem vkab_cad_hdr_contra {solA solB : VkabSolidDescModel}
    {base : List AtotalBaseCell2DModel} {wits : List VkabCellWitnessModel}
    {adjs : List AtotalCadAdjModel} {sheets : List AtotalSheetModel}
    {scrCap op cCap bCap : Nat} (hOp64 : op < 2 ^ 64) (hB64 : base.length < 2 ^ 64)
    (hW64 : wits.length < 2 ^ 64) (hA64 : adjs.length < 2 ^ 64) (hS64 : sheets.length < 2 ^ 64)
    (hcC64 : cCap < 2 ^ 64) (hbC64 : bCap < 2 ^ 64) :
    let V := VkabCadEscalateValid solA solB base wits adjs sheets scrCap op cCap bCap
    ((2#64 : BitVec 64).toNat < (BitVec.ofNat 64 op).toNat → ¬ V) ∧
    (BitVec.ofNat 64 base.length = 0#64 → ¬ V) ∧
    ((4096#64 : BitVec 64).toNat < (BitVec.ofNat 64 base.length).toNat → ¬ V) ∧
    (BitVec.ofNat 64 wits.length = 0#64 → ¬ V) ∧
    ((16384#64 : BitVec 64).toNat < (BitVec.ofNat 64 wits.length).toNat → ¬ V) ∧
    ((16384#64 : BitVec 64).toNat < (BitVec.ofNat 64 adjs.length).toNat → ¬ V) ∧
    ((16384#64 : BitVec 64).toNat < (BitVec.ofNat 64 sheets.length).toNat → ¬ V) ∧
    ((BitVec.ofNat 64 cCap).toNat < (BitVec.ofNat 64 wits.length).toNat → ¬ V) ∧
    ((BitVec.ofNat 64 bCap).toNat < (BitVec.ofNat 64 sheets.length).toNat → ¬ V) :=
  ⟨fun h0 hV => vkab_bv64_lt_contra (by decide) hOp64 h0 hV.1,
   fun h0 hV => vkab_bv64_ne0_contra hB64 h0 hV.2.1,
   fun h0 hV => vkab_bv64_lt_contra (by decide) hB64 h0
     (by have := hV.2.2.1; unfold atotalMaxBase at this; exact this),
   fun h0 hV => vkab_bv64_ne0_contra hW64 h0 hV.2.2.2.1,
   fun h0 hV => vkab_bv64_lt_contra (by decide) hW64 h0
     (by have := hV.2.2.2.2.1; unfold atotalMaxCells at this; exact this),
   fun h0 hV => vkab_bv64_lt_contra (by decide) hA64 h0
     (by have := hV.2.2.2.2.2.1; unfold atotalMaxAdjs at this; exact this),
   fun h0 hV => vkab_bv64_lt_contra (by decide) hS64 h0
     (by have := hV.2.2.2.2.2.2.1; unfold atotalMaxSheets at this; exact this),
   fun h0 hV => vkab_bv64_lt_contra hcC64 hW64 h0 hV.2.2.2.2.2.2.2.1,
   fun h0 hV => vkab_bv64_lt_contra hbC64 hS64 h0 hV.2.2.2.2.2.2.2.2.1⟩

public theorem vkab_cad_base_contra {solA solB : VkabSolidDescModel}
    {base : List AtotalBaseCell2DModel} {wits : List VkabCellWitnessModel}
    {adjs : List AtotalCadAdjModel} {sheets : List AtotalSheetModel}
    {scrCap op cCap bCap : Nat} {b sumSt : BitVec 64} (hbLt : b.toNat < base.length)
    (hW64 : wits.length < 2 ^ 64) (hSumPref : sumSt.toNat = atotalStackPrefixSum base b.toNat)
    (hSumLe : sumSt.toNat ≤ wits.length)
    (hBid32 : (base[b.toNat]'hbLt).baseId < 2 ^ 32)
    (hD232 : (base[b.toNat]'hbLt).dim2 < 2 ^ 32)
    (hSf32 : (base[b.toNat]'hbLt).stackFirst < 2 ^ 32)
    (hSl32 : (base[b.toNat]'hbLt).stackLen < 2 ^ 32) :
    let bc := base[b.toNat]'hbLt
    let V := VkabCadEscalateValid solA solB base wits adjs sheets scrCap op cCap bCap
    (BitVec.setWidth 64 (BitVec.ofNat 32 bc.baseId) ≠ b → ¬ V) ∧
    ((2#64 : BitVec 64).toNat < (BitVec.setWidth 64 (BitVec.ofNat 32 bc.dim2)).toNat → ¬ V) ∧
    (BitVec.setWidth 64 (BitVec.ofNat 32 bc.stackLen) = 0#64 → ¬ V) ∧
    (BitVec.setWidth 64 (BitVec.ofNat 32 bc.stackLen) &&& 1#64 = 0#64 → ¬ V) ∧
    (BitVec.setWidth 64 (BitVec.ofNat 32 bc.stackFirst) ≠ sumSt → ¬ V) ∧
    (BitVec.setWidth 64 (BitVec.ofNat 32 bc.stackFirst) = sumSt →
      (BitVec.ofNat 64 wits.length - BitVec.setWidth 64 (BitVec.ofNat 32 bc.stackFirst)).toNat <
        (BitVec.setWidth 64 (BitVec.ofNat 32 bc.stackLen)).toNat → ¬ V) := by
  refine ⟨fun h0 hV => h0 ((vkab_bv32_zext_eq_bv hBid32 b).mpr
    (hV.2.2.2.2.2.2.2.2.2.2.1 b.toNat hbLt).1), fun h0 hV => ?_, fun h0 hV => ?_,
    fun h0 hV => ?_, fun h0 hV => h0 ((vkab_bv32_zext_eq_bv hSf32 sumSt).mpr
    ((hV.2.2.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.2.1.trans hSumPref.symm)), fun hSfE h0 hV => ?_⟩
  · have := (hV.2.2.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.1
    rw [vkab_bv32_zext64_toNat _ hD232] at h0; change 2 < _ at h0; omega
  · have := (hV.2.2.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.1
    have ht := congrArg BitVec.toNat h0; rw [vkab_bv32_zext64_toNat _ hSl32] at ht
    change _ = 0 at ht; omega
  · have := (hV.2.2.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.1
    have ht := congrArg BitVec.toNat h0
    rw [BitVec.toNat_and, vkab_bv32_zext64_toNat _ hSl32,
        show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod] at ht
    change _ = 0 at ht; omega
  · have := (hV.2.2.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.2.2.1
    have hSfN : (base[b.toNat]'hbLt).stackFirst = sumSt.toNat :=
      (vkab_bv32_zext_eq_bv hSf32 sumSt).mp hSfE
    have hLe : (BitVec.setWidth 64 (BitVec.ofNat 32 (base[b.toNat]'hbLt).stackFirst)).toNat ≤
        (BitVec.ofNat 64 wits.length).toNat := by
      rw [vkab_bv32_zext64_toNat _ hSf32, vkab_bv64_ofNat_toNat hW64]; omega
    rw [vkab_bv64_sub_toNat hLe, vkab_bv64_ofNat_toNat hW64, vkab_bv32_zext64_toNat _ hSf32,
        vkab_bv32_zext64_toNat _ hSl32] at h0; omega

public theorem vkab_cad_boolop_eq {op iA iB : Nat} (hOp64 : op < 2 ^ 64)
    (hOp2 : op ≤ 2) (hA : iA ≤ 1) (hB : iB ≤ 1) :
    (BitVec.ofNat 64 op = 0#64 →
      (BitVec.ofNat 64 iA = 1#64 → atotalBoolOpBit op iA iB = 1) ∧
      (BitVec.ofNat 64 iA ≠ 1#64 → BitVec.ofNat 64 iB = 1#64 → atotalBoolOpBit op iA iB = 1) ∧
      (BitVec.ofNat 64 iA ≠ 1#64 → BitVec.ofNat 64 iB ≠ 1#64 → atotalBoolOpBit op iA iB = 0)) ∧
    (BitVec.ofNat 64 op ≠ 0#64 → BitVec.ofNat 64 op = 1#64 →
      (BitVec.ofNat 64 iA = 1#64 → BitVec.ofNat 64 iB = 1#64 → atotalBoolOpBit op iA iB = 1) ∧
      (BitVec.ofNat 64 iA = 1#64 → BitVec.ofNat 64 iB ≠ 1#64 → atotalBoolOpBit op iA iB = 0) ∧
      (BitVec.ofNat 64 iA ≠ 1#64 → atotalBoolOpBit op iA iB = 0)) ∧
    (BitVec.ofNat 64 op ≠ 0#64 → BitVec.ofNat 64 op ≠ 1#64 →
      (BitVec.ofNat 64 iA = 1#64 → BitVec.ofNat 64 iB = 0#64 → atotalBoolOpBit op iA iB = 1) ∧
      (BitVec.ofNat 64 iA = 1#64 → BitVec.ofNat 64 iB ≠ 0#64 → atotalBoolOpBit op iA iB = 0) ∧
      (BitVec.ofNat 64 iA ≠ 1#64 → atotalBoolOpBit op iA iB = 0)) := by
  have hEqN : ∀ {x k : Nat}, x < 2 ^ 64 → k < 2 ^ 64 →
      (BitVec.ofNat 64 x = BitVec.ofNat 64 k ↔ x = k) := fun hx hk =>
    ⟨fun h => by have := congrArg BitVec.toNat h; rwa [vkab_bv64_ofNat_toNat hx,
       vkab_bv64_ofNat_toNat hk] at this, fun h => by rw [h]⟩
  have ha64 : iA < 2 ^ 64 := by omega
  have hb64 : iB < 2 ^ 64 := by omega
  refine ⟨fun ho => ?_, fun _ ho => ?_, fun ho0 ho1 => ?_⟩
  · have ho0 : op = 0 := (hEqN hOp64 (by decide)).mp ho
    refine ⟨fun ha => by simp [atotalBoolOpBit, ho0, (hEqN ha64 (by decide)).mp ha],
      fun _ hb => by simp [atotalBoolOpBit, ho0, (hEqN hb64 (by decide)).mp hb],
      fun ha hb => by
        have h1 : iA ≠ 1 := fun h => ha ((hEqN ha64 (by decide)).mpr h)
        have h2 : iB ≠ 1 := fun h => hb ((hEqN hb64 (by decide)).mpr h)
        simp [atotalBoolOpBit, ho0, h1, h2]⟩
  · have ho1 : op = 1 := (hEqN hOp64 (by decide)).mp ho
    refine ⟨fun ha hb => by simp [atotalBoolOpBit, ho1, (hEqN ha64 (by decide)).mp ha,
        (hEqN hb64 (by decide)).mp hb],
      fun _ hb => by
        have h2 : iB ≠ 1 := fun h => hb ((hEqN hb64 (by decide)).mpr h)
        simp [atotalBoolOpBit, ho1, h2],
      fun ha => by
        have h1 : iA ≠ 1 := fun h => ha ((hEqN ha64 (by decide)).mpr h)
        simp [atotalBoolOpBit, ho1, h1]⟩
  · have hne0 : op ≠ 0 := fun h => ho0 ((hEqN hOp64 (by decide)).mpr h)
    have hne1 : op ≠ 1 := fun h => ho1 ((hEqN hOp64 (by decide)).mpr h)
    have ho2 : op = 2 := by omega
    refine ⟨fun ha hb => by simp [atotalBoolOpBit, ho2, (hEqN ha64 (by decide)).mp ha,
        (hEqN hb64 (by decide)).mp hb],
      fun _ hb => by
        have h2 : iB ≠ 0 := fun h => hb ((hEqN hb64 (by decide)).mpr h)
        simp [atotalBoolOpBit, ho2, h2],
      fun ha => by
        have h1 : iA ≠ 1 := fun h => ha ((hEqN ha64 (by decide)).mpr h)
        simp [atotalBoolOpBit, ho2, h1]⟩

private theorem vkab_cad_classify_cell_eq {solA solB : VkabSolidDescModel}
    {base : List AtotalBaseCell2DModel} {wits : List VkabCellWitnessModel}
    {b sf sl p op : Nat} (hb : b < base.length) (hp : p < sl) :
    let d2 := (base[b]'hb).dim2
    let unb := if p = 0 ∨ p + 1 = sl then 1 else 0
    let inA := if d2 = 2 ∧ p % 2 = 0 ∧ unb = 0 then
      vkabClassifyPointCsg solA (wits.getD (sf + p) default).wit else 0
    let inB := if d2 = 2 ∧ p % 2 = 0 ∧ unb = 0 then
      vkabClassifyPointCsg solB (wits.getD (sf + p) default).wit else 0
    let keep := if d2 = 2 ∧ p % 2 = 0 ∧ unb = 0 then atotalBoolOpBit op inA inB else 0
    atotalClassifyCell base op
      ((vkabCadInitStack solA solB wits b d2 sf sl)[p]'(by simp [vkabCadInitStack, hp])) =
    { cellId := sf + p, baseId := b, stackPos := p, isSection := p % 2
      sigmaA := 0, sigmaB := 0, inA := inA, inB := inB
      zLo := 0, zHi := 0, surfId := 0, keep3d := keep, inClosure := keep
      flags := if unb = 1 then atotalFlagUnbounded else atotalFlagActive } := by
  simp only [vkabCadInitStack, List.getElem_map, List.getElem_range, atotalClassifyCell,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
  by_cases hOpen : (base[b]'hb).dim2 = 2 ∧ p % 2 = 0
  · simp only [hOpen.1, hOpen.2, beq_self_eq_true, Bool.and_self, ↓reduceIte, true_and]
    by_cases hU : p = 0 ∨ p + 1 = sl
    · simp only [hU, ↓reduceIte, show (1 : Nat) ≠ 0 by omega]
      have hZ : atotalBoolOpBit op 0 0 = 0 := by
        unfold atotalBoolOpBit; split <;> (try split) <;> simp_all
      simp [hZ]
    · simp only [hU, ↓reduceIte]
  · have hF : ((base[b]'hb).dim2 == 2 && (p % 2 == 0)) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases h1 : (base[b]'hb).dim2 = 2
      · right; exact fun h2 => hOpen ⟨h1, h2⟩
      · left; exact h1
    have hF2 : ¬ ((base[b]'hb).dim2 = 2 ∧ p % 2 = 0 ∧
        (if p = 0 ∨ p + 1 = sl then 1 else 0) = 0) := fun h => hOpen ⟨h.1, h.2.1⟩
    simp only [hF, hF2, ↓reduceIte]; rfl

private theorem vkab_cad_adj_loads {cPtr basePtr : BitVec 64}
    {base : List AtotalBaseCell2DModel} {cellsA : List AtotalCadCell3Model} {lo opC : Nat}
    {P : Mem 64 → Prop} {mA mR : Mem 64}
    (hLo32 : lo < 2 ^ 32) (hOp32 : opC < 2 ^ 32)
    (hLoN : lo < cellsA.length) (hOpN : opC < cellsA.length)
    (hLoBL : (cellsA[lo]'hLoN).baseId < base.length)
    (hOpBL : (cellsA[opC]'hOpN).baseId < base.length)
    (hBases : ∀ (i : Nat) (hi : i < base.length),
      VkabAtotalBaseRoAt (basePtr + BitVec.ofNat 64 (32 * i)) (base[i]'hi) mR)
    (hMemA : (VkabAtotalCell3OutArrayAt cPtr cellsA ⋆ (P ⋆ Eq mR)) mA) :
    let clLo := cellsA[lo]'hLoN
    let clOp := cellsA[opC]'hOpN
    clLo.baseId < 2 ^ 32 ∧ clLo.isSection < 2 ^ 32 ∧ clOp.baseId < 2 ^ 32 ∧
    clOp.isSection < 2 ^ 32 ∧ clOp.keep3d < 2 ^ 32 ∧
    (base[clLo.baseId]'hLoBL).dim2 < 2 ^ 32 ∧ (base[clOp.baseId]'hOpBL).dim2 < 2 ^ 32 ∧
    loadVal mA i32 (cPtr + BitVec.setWidth 64 (BitVec.ofNat 32 lo) * 64#64 + 4#64) =
      some (BitVec.ofNat 32 clLo.baseId) ∧
    loadVal mA i32 (cPtr + BitVec.setWidth 64 (BitVec.ofNat 32 lo) * 64#64 + 12#64) =
      some (BitVec.ofNat 32 clLo.isSection) ∧
    loadVal mA i32 (basePtr + BitVec.setWidth 64 (BitVec.ofNat 32 clLo.baseId) * 32#64 + 4#64) =
      some (BitVec.ofNat 32 (base[clLo.baseId]'hLoBL).dim2) ∧
    loadVal mA i32 (cPtr + BitVec.setWidth 64 (BitVec.ofNat 32 opC) * 64#64 + 4#64) =
      some (BitVec.ofNat 32 clOp.baseId) ∧
    loadVal mA i32 (cPtr + BitVec.setWidth 64 (BitVec.ofNat 32 opC) * 64#64 + 12#64) =
      some (BitVec.ofNat 32 clOp.isSection) ∧
    loadVal mA i32 (cPtr + BitVec.setWidth 64 (BitVec.ofNat 32 opC) * 64#64 + 52#64) =
      some (BitVec.ofNat 32 clOp.keep3d) ∧
    loadVal mA i32 (basePtr + BitVec.setWidth 64 (BitVec.ofNat 32 clOp.baseId) * 32#64 + 4#64) =
      some (BitVec.ofNat 32 (base[clOp.baseId]'hOpBL).dim2) := by
  obtain ⟨hLoB32, hLoS32, _, _, lLoB, lLoS, _, _⟩ := vkab_cell3Out_load_fields hLoN hMemA
  obtain ⟨hOpB32, hOpS32, hOpK32, _, lOpB, lOpS, lOpK, _⟩ := vkab_cell3Out_load_fields hOpN hMemA
  rw [← vkab_u32_mul_off cPtr _ 64 hLo32] at lLoB lLoS
  rw [← vkab_u32_mul_off cPtr _ 64 hOp32] at lOpB lOpS lOpK
  rcases hBases _ hLoBL with ⟨_, hLD32, _, _, _, lLoD2, _, _⟩
  rcases hBases _ hOpBL with ⟨_, hOD32, _, _, _, lOpD2, _, _⟩
  rw [← vkab_u32_mul_off basePtr _ 32 hLoB32] at lLoD2
  rw [← vkab_u32_mul_off basePtr _ 32 hOpB32] at lOpD2
  exact ⟨hLoB32, hLoS32, hOpB32, hOpS32, hOpK32, hLD32, hOD32, lLoB, lLoS,
    vkab_load32_of_eq (fperm% hMemA) lLoD2, lOpB, lOpS, lOpK,
    vkab_load32_of_eq (fperm% hMemA) lOpD2⟩

public abbrev VkabCadBaseOk (solA solB : VkabSolidDescModel)
    (base : List AtotalBaseCell2DModel) (wits : List VkabCellWitnessModel) (scrCap b : Nat)
    (hb : b < base.length) : Prop :=
  let bc := base[b]'hb
  bc.baseId = b ∧ bc.dim2 ≤ 2 ∧ 1 ≤ bc.stackLen ∧ bc.stackLen % 2 = 1 ∧
  bc.stackFirst = atotalStackPrefixSum base b ∧ bc.stackFirst + bc.stackLen ≤ wits.length ∧
  ∀ p, p < bc.stackLen →
    let cid := bc.stackFirst + p
    let unb := if p = 0 ∨ p + 1 = bc.stackLen then 1 else 0
    let w := wits.getD cid default
    w.cellId = cid ∧ w.isUnbounded = unb ∧
    (bc.dim2 = 2 ∧ p % 2 = 0 ∧ unb = 0 →
      VkabSolidDescValid solA ∧ VkabSolidDescValid solB ∧
      solA.nodes.length ≤ scrCap ∧ solB.nodes.length ≤ scrCap ∧
      vkabInCoord w.wit.x ∧ vkabInCoord w.wit.y ∧ vkabInCoord w.wit.z ∧
      vkabClassifyPointCsg solA w.wit ≤ 1 ∧ vkabClassifyPointCsg solB w.wit ≤ 1)

private theorem vkab_cad_cls_le2 (sol : VkabSolidDescModel) (pt : VkabPt3Model) :
    vkabClassifyPointCsg sol pt ≤ 2 := by
  unfold vkabClassifyPointCsg; dsimp only; split <;> (try split) <;> decide

public theorem vkab_cad_cls_le1 {sol : VkabSolidDescModel} {pt : VkabPt3Model}
    (hNe2 : BitVec.ofNat 64 (vkabClassifyPointCsg sol pt) ≠ 2#64) :
    vkabClassifyPointCsg sol pt ≤ 1 := by
  have h2 := vkab_cad_cls_le2 sol pt
  have : vkabClassifyPointCsg sol pt ≠ 2 := fun h => hNe2 (by rw [h]); omega

public theorem vkab_cad_cls_fail {solA solB : VkabSolidDescModel}
    {base : List AtotalBaseCell2DModel} {wits : List VkabCellWitnessModel}
    {adjs : List AtotalCadAdjModel} {sheets : List AtotalSheetModel}
    {scrCap op cCap bCap b p : Nat} (hb : b < base.length)
    (hp : p < (base[b]'hb).stackLen)
    (hOpen : (base[b]'hb).dim2 = 2 ∧ p % 2 = 0 ∧
      (if p = 0 ∨ p + 1 = (base[b]'hb).stackLen then 1 else 0) = 0)
    (hCidLt : (base[b]'hb).stackFirst + p < wits.length) :
    let w := wits[(base[b]'hb).stackFirst + p]'hCidLt
    let V := VkabCadEscalateValid solA solB base wits adjs sheets scrCap op cCap bCap
    (¬ (VkabSolidDescValid solA ∧ vkabInCoord w.wit.x ∧ vkabInCoord w.wit.y ∧
        vkabInCoord w.wit.z ∧ solA.nodes.length ≤ scrCap) → ¬ V) ∧
    (¬ (VkabSolidDescValid solB ∧ vkabInCoord w.wit.x ∧ vkabInCoord w.wit.y ∧
        vkabInCoord w.wit.z ∧ solB.nodes.length ≤ scrCap) → ¬ V) ∧
    (BitVec.ofNat 64 (vkabClassifyPointCsg solA w.wit) = 2#64 → ¬ V) ∧
    (BitVec.ofNat 64 (vkabClassifyPointCsg solB w.wit) = 2#64 → ¬ V) := by
  have hGetW : wits.getD ((base[b]'hb).stackFirst + p) default =
      wits[(base[b]'hb).stackFirst + p]'hCidLt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hCidLt]; rfl
  refine ⟨fun hN hV => ?_, fun hN hV => ?_, fun h2 hV => ?_, fun h2 hV => ?_⟩
  · have h1 := ((hV.2.2.2.2.2.2.2.2.2.2.1 b hb).2.2.2.2.2.2 p hp).2.2 hOpen
    rw [hGetW] at h1; exact hN ⟨h1.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, h1.2.2.1⟩
  · have h1 := ((hV.2.2.2.2.2.2.2.2.2.2.1 b hb).2.2.2.2.2.2 p hp).2.2 hOpen
    rw [hGetW] at h1; exact hN ⟨h1.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, h1.2.2.2.1⟩
  · have h1 := ((hV.2.2.2.2.2.2.2.2.2.2.1 b hb).2.2.2.2.2.2 p hp).2.2 hOpen
    rw [hGetW] at h1; have ht := congrArg BitVec.toNat h2
    rw [vkab_bv64_ofNat_toNat (Nat.lt_of_le_of_lt (vkab_cad_cls_le2 _ _) (by decide))] at ht
    change _ = 2 at ht; omega
  · have h1 := ((hV.2.2.2.2.2.2.2.2.2.2.1 b hb).2.2.2.2.2.2 p hp).2.2 hOpen
    rw [hGetW] at h1; have ht := congrArg BitVec.toNat h2
    rw [vkab_bv64_ofNat_toNat (Nat.lt_of_le_of_lt (vkab_cad_cls_le2 _ _) (by decide))] at ht
    change _ = 2 at ht; omega

/-! ## 3. Compact Per-Loop Step Helpers for `vkab_cad_escalate_regularize_wp` -/

public theorem vkab_cad_loop1_store9 {cPtr : BitVec 64} {solA solB : VkabSolidDescModel}
    {base : List AtotalBaseCell2DModel} {wits : List VkabCellWitnessModel}
    {op : Nat} {b sumSt p : BitVec 64} {P : Mem 64 → Prop} {m3 : Mem 64}
    (hbLt : b.toNat < base.length) (hBMax : base.length ≤ 4096) (hWMax : wits.length ≤ 16384)
    (hSf32 : (base[b.toNat]'hbLt).stackFirst < 2 ^ 32)
    (hSfEq : BitVec.setWidth 64 (BitVec.ofNat 32 (base[b.toNat]'hbLt).stackFirst) = sumSt)
    (hSfSum : (base[b.toNat]'hbLt).stackFirst = sumSt.toNat)
    (hSumPref : sumSt.toNat = atotalStackPrefixSum base b.toNat)
    (hpLt : p.toNat < (base[b.toNat]'hbLt).stackLen)
    (hCidLt : sumSt.toNat + p.toNat < wits.length)
    (hm3 : (VkabAtotalCell3OutArrayAt cPtr (atotalClassifyOpenCells base
              (vkabCadInitPrefix solA solB base wits b.toNat ++
               (vkabCadInitStack solA solB wits b.toNat (base[b.toNat]'hbLt).dim2
                 (base[b.toNat]'hbLt).stackFirst (base[b.toNat]'hbLt).stackLen).take p.toNat) op) ⋆
            VkabAtotalCell3Slots (cPtr + BitVec.ofNat 64 (64 * (sumSt.toNat + p.toNat)))
              (wits.length - (sumSt.toNat + p.toNat)) ⋆ P) m3) :
    let sf := (base[b.toNat]'hbLt).stackFirst
    let sl := (base[b.toNat]'hbLt).stackLen
    let d2 := (base[b.toNat]'hbLt).dim2
    let unbN : Nat := if p.toNat = 0 ∨ p.toNat + 1 = sl then 1 else 0
    let inAN := if d2 = 2 ∧ p.toNat % 2 = 0 ∧ unbN = 0 then
      vkabClassifyPointCsg solA (wits.getD (sf + p.toNat) default).wit else 0
    let inBN := if d2 = 2 ∧ p.toNat % 2 = 0 ∧ unbN = 0 then
      vkabClassifyPointCsg solB (wits.getD (sf + p.toNat) default).wit else 0
    let keepN := if d2 = 2 ∧ p.toNat % 2 = 0 ∧ unbN = 0 then atotalBoolOpBit op inAN inBN else 0
    let cflVal : BitVec 32 := if unbN = 1 then atotalFlagUnbounded else atotalFlagActive
    let q := cPtr + (BitVec.setWidth 64 (BitVec.ofNat 32 sf) + p) * 64#64
    let m1 := storeMem m3 i32 q (BitVec.truncate 32 (BitVec.setWidth 64 (BitVec.ofNat 32 sf) + p))
    let m2 := storeMem m1 i32 (q + 4#64) (BitVec.truncate 32 b)
    let m3' := storeMem m2 i32 (q + 8#64) (BitVec.truncate 32 p)
    let m4 := storeMem m3' i32 (q + 12#64) (BitVec.truncate 32 (p &&& 1#64))
    let m5 := storeMem m4 i32 (q + 24#64) (BitVec.truncate 32 (BitVec.ofNat 64 inAN))
    let m6 := storeMem m5 i32 (q + 28#64) (BitVec.truncate 32 (BitVec.ofNat 64 inBN))
    let m7 := storeMem m6 i32 (q + 52#64) (BitVec.truncate 32 (BitVec.ofNat 64 keepN))
    let m8 := storeMem m7 i32 (q + 56#64) (BitVec.truncate 32 (BitVec.ofNat 64 keepN))
    let m9 := storeMem m8 i32 (q + 60#64) cflVal
    storeOk m3 i32 q ∧ storeOk m1 i32 (q + 4#64) ∧ storeOk m2 i32 (q + 8#64) ∧
    storeOk m3' i32 (q + 12#64) ∧ storeOk m4 i32 (q + 24#64) ∧ storeOk m5 i32 (q + 28#64) ∧
    storeOk m6 i32 (q + 52#64) ∧ storeOk m7 i32 (q + 56#64) ∧ storeOk m8 i32 (q + 60#64) ∧
    (VkabAtotalCell3OutArrayAt cPtr (atotalClassifyOpenCells base
       (vkabCadInitPrefix solA solB base wits b.toNat ++
        (vkabCadInitStack solA solB wits b.toNat d2 sf sl).take (p.toNat + 1)) op) ⋆
     VkabAtotalCell3Slots (cPtr + BitVec.ofNat 64 (64 * (sumSt.toNat + (p.toNat + 1))))
       (wits.length - (sumSt.toNat + (p.toNat + 1))) ⋆ P) m9 := by
  dsimp only
  let stk := vkabCadInitStack solA solB wits b.toNat (base[b.toNat]'hbLt).dim2
    (base[b.toNat]'hbLt).stackFirst (base[b.toNat]'hbLt).stackLen
  let prefB := vkabCadInitPrefix solA solB base wits b.toNat
  have hMem3' := vkab_cad_split_cell_slot hCidLt (fperm% hm3)
  have hCOff := vkab_cad_cid_off cPtr (p := p) hSfEq (by omega)
  have hCidBv : (BitVec.setWidth 64 (BitVec.ofNat 32 (base[b.toNat]'hbLt).stackFirst) + p).toNat =
      (base[b.toNat]'hbLt).stackFirst + p.toNat := by
    rw [hSfEq, BitVec.toNat_add, hSfSum, Nat.mod_eq_of_lt (by omega)]
  have hClEq := vkab_cad_classify_cell_eq (solA := solA) (solB := solB) (wits := wits)
    (sf := (base[b.toNat]'hbLt).stackFirst) (op := op) hbLt hpLt
  have hTr : ∀ x : Nat, x < 2 ^ 32 →
      BitVec.truncate 32 (BitVec.ofNat 64 x) = BitVec.ofNat 32 x := fun x hx =>
    BitVec.eq_of_toNat_eq (by simp [BitVec.truncate, Nat.mod_eq_of_lt hx])
  have hP1 : (p &&& 1#64).toNat = p.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
  let cond := (base[b.toNat]'hbLt).dim2 = 2 ∧ p.toNat % 2 = 0 ∧
    (if p.toNat = 0 ∨ p.toNat + 1 = (base[b.toNat]'hbLt).stackLen then 1 else 0) = 0
  let inAN := if cond then vkabClassifyPointCsg solA
      (wits.getD ((base[b.toNat]'hbLt).stackFirst + p.toNat) default).wit else 0
  let inBN := if cond then vkabClassifyPointCsg solB
      (wits.getD ((base[b.toNat]'hbLt).stackFirst + p.toNat) default).wit else 0
  let keepN := if cond then atotalBoolOpBit op inAN inBN else 0
  have hClA32 : inAN < 2 ^ 32 := by
    dsimp only [inAN]; by_cases hC : cond
    · simp only [hC, ↓reduceIte]; exact Nat.lt_of_le_of_lt (vkab_cad_cls_le2 _ _) (by decide)
    · simp only [hC, ↓reduceIte]; decide
  have hClB32 : inBN < 2 ^ 32 := by
    dsimp only [inBN]; by_cases hC : cond
    · simp only [hC, ↓reduceIte]; exact Nat.lt_of_le_of_lt (vkab_cad_cls_le2 _ _) (by decide)
    · simp only [hC, ↓reduceIte]; decide
  have hClK32 : keepN < 2 ^ 32 := by
    dsimp only [keepN]; by_cases hC : cond
    · simp only [hC, ↓reduceIte]; unfold atotalBoolOpBit
      split <;> (try split) <;> (try split) <;> decide
    · simp only [hC, ↓reduceIte]; decide
  rw [← hCOff] at hMem3'
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, hMem4⟩ := vkab_cad_slot_init9
    (cl := atotalClassifyCell base op (stk[p.toNat]'(by simp [stk, vkabCadInitStack, hpLt])))
    (BitVec.truncate 32 (BitVec.setWidth 64 (BitVec.ofNat 32 (base[b.toNat]'hbLt).stackFirst) + p))
    (BitVec.truncate 32 b) (BitVec.truncate 32 p) (BitVec.truncate 32 (p &&& 1#64))
    (BitVec.truncate 32 (BitVec.ofNat 64 inAN)) (BitVec.truncate 32 (BitVec.ofNat 64 inBN))
    (BitVec.truncate 32 (BitVec.ofNat 64 keepN)) (BitVec.truncate 32 (BitVec.ofNat 64 keepN))
    (if (if p.toNat = 0 ∨ p.toNat + 1 = (base[b.toNat]'hbLt).stackLen then 1 else 0) = 1 then
      atotalFlagUnbounded else atotalFlagActive)
    (by dsimp only [stk]; rw [hClEq]; dsimp only; omega)
    (by dsimp only [stk]; rw [hClEq]; dsimp only; omega)
    (by dsimp only [stk]; rw [hClEq]; dsimp only; omega)
    (by dsimp only [stk]; rw [hClEq]; dsimp only; omega)
    (by dsimp only [stk]; rw [hClEq]; exact hClA32)
    (by dsimp only [stk]; rw [hClEq]; exact hClB32)
    (by dsimp only [stk]; rw [hClEq]; exact hClK32)
    (by dsimp only [stk]; rw [hClEq]; exact hClK32)
    (by dsimp only [stk]; rw [hClEq]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate, hCidBv,
          Nat.mod_eq_of_lt (by omega : (base[b.toNat]'hbLt).stackFirst + p.toNat < 2 ^ 32)])
    (by dsimp only [stk]; rw [hClEq]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate, Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)])
    (by dsimp only [stk]; rw [hClEq]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate, Nat.mod_eq_of_lt (by omega : p.toNat < 2 ^ 32)])
    (by dsimp only [stk]; rw [hClEq]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate, Nat.mod_eq_of_lt (by omega : p.toNat % 2 < 2 ^ 32)])
    (by dsimp only [stk]; rw [hClEq]; exact hTr _ hClA32)
    (by dsimp only [stk]; rw [hClEq]; exact hTr _ hClB32)
    (by dsimp only [stk]; rw [hClEq]; exact hTr _ hClK32)
    (by dsimp only [stk]; rw [hClEq]; exact hTr _ hClK32)
    (by dsimp only [stk]; rw [hClEq]) (fperm% hMem3' : (VkabAtotalCell3Slot _ ⋆ _) m3)
  refine ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, ?_⟩
  have hApp : atotalClassifyOpenCells base (prefB ++ stk.take (p.toNat + 1)) op =
      atotalClassifyOpenCells base (prefB ++ stk.take p.toNat) op ++
      [atotalClassifyCell base op (stk[p.toNat]'(by simp [stk, vkabCadInitStack, hpLt]))] := by
    dsimp only [stk]; rw [vkab_cad_init_stack_take_succ _ _ _ _ _ _ _ _ hpLt, ← List.append_assoc]
    simp only [atotalClassifyOpenCells, List.map_append, List.map_cons, List.map_nil]
  have hPrefLen : (atotalClassifyOpenCells base (prefB ++ stk.take p.toNat) op).length =
      sumSt.toNat + p.toNat := by
    simp only [atotalClassifyOpenCells, List.length_map, List.length_append, List.length_take]
    rw [vkab_cad_init_prefix_len _ _ _ _ _ (by omega), ← hSumPref]
    have hStkL : stk.length = (base[b.toNat]'hbLt).stackLen := by simp [stk, vkabCadInitStack]
    rw [hStkL]; omega
  rw [hApp, vkab_atotalCell3OutArrayAt_append, hPrefLen]; simp only [VkabAtotalCell3OutArrayAt]
  rw [show sumSt.toNat + (p.toNat + 1) = sumSt.toNat + p.toNat + 1 by omega]
  have hAtEq : VkabAtotalCell3OutAt (cPtr + BitVec.ofNat 64 (64 * (sumSt.toNat + p.toNat))) =
      VkabAtotalCell3OutAt (cPtr + (BitVec.setWidth 64
        (BitVec.ofNat 32 (base[b.toNat]'hbLt).stackFirst) + p) * 64#64) := by rw [hCOff]
  rw [hAtEq]; fperm hMem4

public theorem vkab_cad_loop2_adj_step {cPtr basePtr : BitVec 64} {solA solB : VkabSolidDescModel}
    {base : List AtotalBaseCell2DModel} {wits : List VkabCellWitnessModel}
    {adjs : List AtotalCadAdjModel} {sheets : List AtotalSheetModel}
    {scrCap op cCap bCap : Nat} {a : BitVec 64} {P : Mem 64 → Prop} {mA mR : Mem 64}
    (haLt : a.toNat < adjs.length) (hW64 : wits.length < 2 ^ 64)
    (hInitLen : (vkabCadInitCells solA solB base wits).length = wits.length)
    (hLo32 : (adjs[a.toNat]'haLt).lowCell < 2 ^ 32)
    (hOp32 : (adjs[a.toNat]'haLt).openCell < 2 ^ 32)
    (hBases : ∀ (i : Nat) (hi : i < base.length),
      VkabAtotalBaseRoAt (basePtr + BitVec.ofNat 64 (32 * i)) (base[i]'hi) mR)
    (hMemA : (VkabAtotalCell3OutArrayAt cPtr ((adjs.take a.toNat).foldl atotalPropAdjStep
        (atotalClassifyOpenCells base (vkabCadInitCells solA solB base wits) op)) ⋆
        (P ⋆ Eq mR)) mA) :
    let ad := adjs[a.toNat]'haLt
    let cellsInit := vkabCadInitCells solA solB base wits
    let cellsA := (adjs.take a.toNat).foldl atotalPropAdjStep
      (atotalClassifyOpenCells base cellsInit op)
    let V := VkabCadEscalateValid solA solB base wits adjs sheets scrCap op cCap bCap
    ((BitVec.ofNat 64 wits.length).toNat ≤
      (BitVec.setWidth 64 (BitVec.ofNat 32 ad.lowCell)).toNat → ¬ V) ∧
    ((BitVec.ofNat 64 wits.length).toNat ≤
      (BitVec.setWidth 64 (BitVec.ofNat 32 ad.openCell)).toNat → ¬ V) ∧
    (ad.lowCell < wits.length → ad.openCell < wits.length →
      ∃ (hLoN : ad.lowCell < cellsA.length) (hOpN : ad.openCell < cellsA.length)
        (hLoBL : (cellsA[ad.lowCell]'hLoN).baseId < base.length)
        (hOpBL : (cellsA[ad.openCell]'hOpN).baseId < base.length),
        let clLo := cellsA[ad.lowCell]'hLoN
        let clOp := cellsA[ad.openCell]'hOpN
        loadVal mA i32 (cPtr + BitVec.setWidth 64 (BitVec.ofNat 32 ad.lowCell) * 64#64 + 4#64) =
          some (BitVec.ofNat 32 clLo.baseId) ∧
        loadVal mA i32 (cPtr + BitVec.setWidth 64 (BitVec.ofNat 32 ad.lowCell) * 64#64 + 12#64) =
          some (BitVec.ofNat 32 clLo.isSection) ∧
        loadVal mA i32 (basePtr + BitVec.setWidth 64 (BitVec.ofNat 32 clLo.baseId) * 32#64 + 4#64) =
          some (BitVec.ofNat 32 (base[clLo.baseId]'hLoBL).dim2) ∧
        loadVal mA i32 (cPtr + BitVec.setWidth 64 (BitVec.ofNat 32 ad.openCell) * 64#64 + 4#64) =
          some (BitVec.ofNat 32 clOp.baseId) ∧
        loadVal mA i32 (cPtr + BitVec.setWidth 64 (BitVec.ofNat 32 ad.openCell) * 64#64 + 12#64) =
          some (BitVec.ofNat 32 clOp.isSection) ∧
        loadVal mA i32 (cPtr + BitVec.setWidth 64 (BitVec.ofNat 32 ad.openCell) * 64#64 + 52#64) =
          some (BitVec.ofNat 32 clOp.keep3d) ∧
        loadVal mA i32 (basePtr + BitVec.setWidth 64 (BitVec.ofNat 32 clOp.baseId) * 32#64 + 4#64) =
          some (BitVec.ofNat 32 (base[clOp.baseId]'hOpBL).dim2) ∧
        (BitVec.setWidth 64 (BitVec.ofNat 32 (base[clLo.baseId]'hLoBL).dim2) = 2#64 →
          BitVec.setWidth 64 (BitVec.ofNat 32 clLo.isSection) = 0#64 → ¬ V) ∧
        (BitVec.setWidth 64 (BitVec.ofNat 32 (base[clLo.baseId]'hLoBL).dim2) ≠ 2#64 →
          ¬ atotalIsOpen3DCell base cellsInit ad.lowCell) ∧
        (BitVec.setWidth 64 (BitVec.ofNat 32 clLo.isSection) ≠ 0#64 →
          ¬ atotalIsOpen3DCell base cellsInit ad.lowCell) ∧
        (BitVec.setWidth 64 (BitVec.ofNat 32 (base[clOp.baseId]'hOpBL).dim2) ≠ 2#64 → ¬ V) ∧
        (BitVec.setWidth 64 (BitVec.ofNat 32 clOp.isSection) ≠ 0#64 → ¬ V) ∧
        (BitVec.setWidth 64 (BitVec.ofNat 32 (base[clOp.baseId]'hOpBL).dim2) = 2#64 →
          BitVec.setWidth 64 (BitVec.ofNat 32 clOp.isSection) = 0#64 →
          atotalIsOpen3DCell base cellsInit ad.openCell) ∧
        (BitVec.ofNat 32 clOp.keep3d = 1#32 →
          storeOk mA i32 (cPtr + BitVec.setWidth 64 (BitVec.ofNat 32 ad.lowCell) * 64#64 + 56#64) ∧
          (VkabAtotalCell3OutArrayAt cPtr (atotalPropAdjStep cellsA ad) ⋆ (P ⋆ Eq mR))
            (storeMem mA i32
              (cPtr + BitVec.setWidth 64 (BitVec.ofNat 32 ad.lowCell) * 64#64 + 56#64) 1#32)) ∧
        (BitVec.ofNat 32 clOp.keep3d ≠ 1#32 →
          (VkabAtotalCell3OutArrayAt cPtr (atotalPropAdjStep cellsA ad) ⋆ (P ⋆ Eq mR)) mA)) := by
  let cellsInit := vkabCadInitCells solA solB base wits
  let cellsCls := atotalClassifyOpenCells base cellsInit op
  let cellsA := (adjs.take a.toNat).foldl atotalPropAdjStep cellsCls
  have hClsP := vkab_cad_classify_preserves base cellsInit op
  have hALen : cellsA.length = wits.length :=
    (vkab_cad_prop_fold_len cellsCls (adjs.take a.toNat)).trans (hClsP.1.trans hInitLen)
  refine ⟨fun h0 hV => ?_, fun h0 hV => ?_, fun hLoW hOpW => ?_⟩
  · have := (hV.2.2.2.2.2.2.2.2.2.2.2.1 a.toNat haLt).1
    rw [vkab_bv32_zext64_toNat _ hLo32, vkab_bv64_ofNat_toNat hW64] at h0; omega
  · have := (hV.2.2.2.2.2.2.2.2.2.2.2.1 a.toNat haLt).2.1
    rw [vkab_bv32_zext64_toNat _ hOp32, vkab_bv64_ofNat_toNat hW64] at h0; omega
  · have hLoN : (adjs[a.toNat]'haLt).lowCell < cellsA.length := by rw [hALen]; exact hLoW
    have hOpN : (adjs[a.toNat]'haLt).openCell < cellsA.length := by rw [hALen]; exact hOpW
    have hLoI : (adjs[a.toNat]'haLt).lowCell < cellsInit.length := by rw [hInitLen]; exact hLoW
    have hOpI : (adjs[a.toNat]'haLt).openCell < cellsInit.length := by rw [hInitLen]; exact hOpW
    have hLoC : (adjs[a.toNat]'haLt).lowCell < cellsCls.length := by rw [hClsP.1]; exact hLoI
    have hOpC : (adjs[a.toNat]'haLt).openCell < cellsCls.length := by rw [hClsP.1]; exact hOpI
    have hLoPr := vkab_cad_prop_fold_preserves cellsCls (adjs.take a.toNat) _ hLoC
    have hOpPr := vkab_cad_prop_fold_preserves cellsCls (adjs.take a.toNat) _ hOpC
    have hLoCP := hClsP.2 _ hLoI; have hOpCP := hClsP.2 _ hOpI
    have hLoB : (cellsA[(adjs[a.toNat]'haLt).lowCell]'hLoN).baseId =
        (cellsInit[(adjs[a.toNat]'haLt).lowCell]'hLoI).baseId := hLoPr.1.trans hLoCP.1
    have hOpB : (cellsA[(adjs[a.toNat]'haLt).openCell]'hOpN).baseId =
        (cellsInit[(adjs[a.toNat]'haLt).openCell]'hOpI).baseId := hOpPr.1.trans hOpCP.1
    have hLoS : (cellsA[(adjs[a.toNat]'haLt).lowCell]'hLoN).isSection =
        (cellsInit[(adjs[a.toNat]'haLt).lowCell]'hLoI).isSection := hLoPr.2.1.trans hLoCP.2.1
    have hOpS : (cellsA[(adjs[a.toNat]'haLt).openCell]'hOpN).isSection =
        (cellsInit[(adjs[a.toNat]'haLt).openCell]'hOpI).isSection := hOpPr.2.1.trans hOpCP.2.1
    have hLoBL : (cellsA[(adjs[a.toNat]'haLt).lowCell]'hLoN).baseId < base.length := by
      rw [hLoB]; exact (vkab_cad_init_base_lt _ _ _ _ _ (List.getElem_mem hLoI)).1
    have hOpBL : (cellsA[(adjs[a.toNat]'haLt).openCell]'hOpN).baseId < base.length := by
      rw [hOpB]; exact (vkab_cad_init_base_lt _ _ _ _ _ (List.getElem_mem hOpI)).1
    obtain ⟨_, hLoS32, _, hOpS32, hOpK32, hLD32, hOD32,
      lLoB, lLoSec, lLoD2, lOpB, lOpSec, lOpKp, lOpD2⟩ :=
      vkab_cad_adj_loads hLo32 hOp32 hLoN hOpN hLoBL hOpBL hBases hMemA
    have hKp1 : (cellsA[(adjs[a.toNat]'haLt).openCell]'hOpN).keep3d ≤ 1 := by
      rw [hOpPr.2.2]; exact hOpCP.2.2
    have hGetOp : (cellsA.getD (adjs[a.toNat]'haLt).openCell default).keep3d =
        (cellsA[(adjs[a.toNat]'haLt).openCell]'hOpN).keep3d := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hOpN]; rfl
    have hGetLo : cellsA.getD (adjs[a.toNat]'haLt).lowCell default =
        cellsA[(adjs[a.toNat]'haLt).lowCell]'hLoN := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLoN]; rfl
    refine ⟨hLoN, hOpN, hLoBL, hOpBL, lLoB, lLoSec, lLoD2, lOpB, lOpSec, lOpKp, lOpD2,
      fun hD2 hS0 hV => ?_, fun hNe ⟨_, _, hd2, _⟩ => ?_, fun hNe ⟨_, _, _, hs0⟩ => ?_,
      fun hNe hV => ?_, fun hNe hV => ?_, fun hD2 hS0 => ?_, fun hEq1 => ?_, fun hNe1 => ?_⟩
    · apply (hV.2.2.2.2.2.2.2.2.2.2.2.1 a.toNat haLt).2.2.1
      have hd2 : (base[(cellsA[(adjs[a.toNat]'haLt).lowCell]'hLoN).baseId]'hLoBL).dim2 = 2 := by
        have := congrArg BitVec.toNat hD2; rwa [vkab_bv32_zext64_toNat _ hLD32] at this
      have hs0 : (cellsA[(adjs[a.toNat]'haLt).lowCell]'hLoN).isSection = 0 := by
        have := congrArg BitVec.toNat hS0; rwa [vkab_bv32_zext64_toNat _ hLoS32] at this
      exact ⟨hLoI, hLoB ▸ hLoBL, by simpa [hLoB] using hd2, hLoS ▸ hs0⟩
    · apply hNe; apply BitVec.eq_of_toNat_eq; rw [vkab_bv32_zext64_toNat _ hLD32]
      have : (base[(cellsA[(adjs[a.toNat]'haLt).lowCell]'hLoN).baseId]'hLoBL).dim2 = 2 := by
        simpa [hLoB] using hd2
      rw [this]; rfl
    · apply hNe; apply BitVec.eq_of_toNat_eq; rw [vkab_bv32_zext64_toNat _ hLoS32, hLoS, hs0]; rfl
    · obtain ⟨_, _, hd2, _⟩ := (hV.2.2.2.2.2.2.2.2.2.2.2.1 a.toNat haLt).2.2.2
      apply hNe; apply BitVec.eq_of_toNat_eq; rw [vkab_bv32_zext64_toNat _ hOD32]
      have : (base[(cellsA[(adjs[a.toNat]'haLt).openCell]'hOpN).baseId]'hOpBL).dim2 = 2 := by
        simpa [hOpB] using hd2
      rw [this]; rfl
    · obtain ⟨_, _, _, hs0⟩ := (hV.2.2.2.2.2.2.2.2.2.2.2.1 a.toNat haLt).2.2.2
      apply hNe; apply BitVec.eq_of_toNat_eq; rw [vkab_bv32_zext64_toNat _ hOpS32, hOpS, hs0]; rfl
    · have hd2 : (base[(cellsA[(adjs[a.toNat]'haLt).openCell]'hOpN).baseId]'hOpBL).dim2 = 2 := by
        have := congrArg BitVec.toNat hD2; rwa [vkab_bv32_zext64_toNat _ hOD32] at this
      have hs0 : (cellsA[(adjs[a.toNat]'haLt).openCell]'hOpN).isSection = 0 := by
        have := congrArg BitVec.toNat hS0; rwa [vkab_bv32_zext64_toNat _ hOpS32] at this
      exact ⟨hOpI, hOpB ▸ hOpBL, by simpa [hOpB] using hd2, hOpS ▸ hs0⟩
    · have hK1 : (cellsA[(adjs[a.toNat]'haLt).openCell]'hOpN).keep3d = 1 := by
        have := congrArg BitVec.toNat hEq1
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOpK32] at this
      obtain ⟨stCl, hMemA'⟩ := vkab_cell3Out_set_inClosure cellsA hLoN hMemA
      rw [← vkab_u32_mul_off cPtr _ 64 hLo32] at stCl hMemA'
      refine ⟨stCl, ?_⟩
      have hStep : atotalPropAdjStep cellsA (adjs[a.toNat]'haLt) =
          cellsA.set (adjs[a.toNat]'haLt).lowCell
            { cellsA[(adjs[a.toNat]'haLt).lowCell]'hLoN with inClosure := 1 } := by
        unfold atotalPropAdjStep; rw [hGetOp, hK1, hGetLo]; rfl
      change (VkabAtotalCell3OutArrayAt cPtr (atotalPropAdjStep cellsA (adjs[a.toNat]'haLt)) ⋆
        (P ⋆ Eq mR)) _
      rw [hStep]; exact hMemA'
    · have hK0 : (cellsA[(adjs[a.toNat]'haLt).openCell]'hOpN).keep3d = 0 := by
        have : (cellsA[(adjs[a.toNat]'haLt).openCell]'hOpN).keep3d ≠ 1 :=
          fun h => hNe1 (by rw [h])
        omega
      have hStep : atotalPropAdjStep cellsA (adjs[a.toNat]'haLt) = cellsA := by
        unfold atotalPropAdjStep; rw [hGetOp, hK0]; rfl
      change (VkabAtotalCell3OutArrayAt cPtr (atotalPropAdjStep cellsA (adjs[a.toNat]'haLt)) ⋆
        (P ⋆ Eq mR)) mA
      rw [hStep]; exact hMemA

#assert_std3 vkab_bv64_toNat_trunc32
#assert_std3 vkab_bv64_sub_toNat
#assert_std3 vkab_bv64_add_mul_off
#assert_std3 vkab_u32_mul_off
#assert_std3 vkab_bv32_mul_off
#assert_std3 vkab_u32_lt_nat
#assert_std3 vkab_nat_le_of_le
#assert_std3 vkab_nat_le_of_bv_le
#assert_std3 vkab_nat_pos_of_ne0
#assert_std3 vkab_wp_ld64_eq
#assert_std3 vkab_wp_ld32_eq
#assert_std3 vkab_nat_pos_of_bv_gt0
#assert_std3 vkab_word64Slots_split2
#assert_std3 vkab_cell3Out_load_fields
#assert_std3 vkab_cad_call_cls
#assert_std3 vkab_cad_post_fail
#assert_std3 vkab_cad_init_prefix_succ
#assert_std3 vkab_cad_init_prefix_len
#assert_std3 vkab_cad_init_base_lt
#assert_std3 vkab_cad_classify_preserves
#assert_std3 vkab_cad_prop_fold_len
#assert_std3 vkab_cad_prop_fold_preserves
#assert_std3 vkab_cad_killed_take_step
#assert_std3 vkab_cad_extract_bnd_step
#assert_std3 vkab_cad_bf_emit_step
#assert_std3 vkab_cad_unpack_out
#assert_std3 vkab_cad_finish_ok
#assert_std3 vkab_cad_sl_bound
#assert_std3 vkab_cad_cid_off
#assert_std3 vkab_cad_hdr_contra
#assert_std3 vkab_cad_base_contra
#assert_std3 vkab_cad_boolop_eq
#assert_std3 vkab_cad_cls_le1
#assert_std3 vkab_cad_cls_fail
#assert_std3 vkab_cad_loop1_store9
#assert_std3 vkab_cad_loop2_adj_step

end LeanQbe.T.Examples.BRep.Proofs
