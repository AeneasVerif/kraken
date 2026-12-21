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
# FrameCalc V2.10 CAD Escalation, Vertex-Star, & TopoName WP Proofs (`18`–`20`)
  (`BRep/Proofs/VKernelAnalyticBoolCadWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 450` lines) WP proofs for:
18. `vkab_cad_escalate_regularize_wp`
19. `vkab_check_vertex_stars_wp`
20. `vkab_emit_toponames_wp`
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

/-! ## 1. Reusable `AtotalCadCell3`, `VkabU32x8Slots`, & `TopoName` Slot Helpers -/

/-- Writable 64-byte `BrepAtotalCadCell3` slot whose `base_id` (`fld 1`) is strictly `< nb`. -/
private def VkabCadCell3SlotWithBase (p : BitVec 64) (nb : Nat) : Mem 64 → Prop :=
  fun m => ∃ (ws : List (BitVec 32)) (hw : ws.length = 16),
    (ws[1]'(by omega)).toNat < nb ∧ array (t := i32) p ws m

/-- Contiguous array of `n` `BrepAtotalCadCell3` slots whose `base_id` fields are `< nb`. -/
private def VkabCadCell3SlotsWithBase (base : BitVec 64) (nb : Nat) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => VkabCadCell3SlotWithBase base nb ⋆ VkabCadCell3SlotsWithBase (base + 64#64) nb n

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

private theorem vkab_cadCell3SlotsWithBase_append (base : BitVec 64) (nb a b : Nat) :
    VkabCadCell3SlotsWithBase base nb (a + b) =
      (VkabCadCell3SlotsWithBase base nb a ⋆
       VkabCadCell3SlotsWithBase (base + BitVec.ofNat 64 (64 * a)) nb b) := by
  induction a generalizing base with
  | zero =>
    simp only [Nat.zero_add, Nat.mul_zero, BitVec.add_zero, VkabCadCell3SlotsWithBase]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ k ih =>
    rw [Nat.succ_add]; simp only [VkabCadCell3SlotsWithBase]
    rw [ih (base + 64#64)]
    have hptr : base + 64#64 + BitVec.ofNat 64 (64 * k) =
        base + BitVec.ofNat 64 (64 * (k + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkab_cadCell3Slots_load {base : BitVec 64} {nb n idx fld : Nat}
    (hidx : idx < n) (hfld : fld < 16) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkabCadCell3SlotsWithBase base nb n ⋆ R) m) :
    ∃ v : BitVec 32,
      (fld = 1 → v.toNat < nb) ∧
      loadVal m i32 (base + BitVec.ofNat 64 (64 * idx) + BitVec.ofNat 64 (4 * fld)) = some v := by
  have hn : n = idx + (1 + (n - idx - 1)) := by omega
  rw [hn, vkab_cadCell3SlotsWithBase_append, vkab_cadCell3SlotsWithBase_append] at hm
  simp only [VkabCadCell3SlotsWithBase] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨ws, hw16, hbLt, hArr⟩, hRest⟩ := sep_iff.mp
    (fperm% hm : (VkabCadCell3SlotWithBase (base + BitVec.ofNat 64 (64 * idx)) nb ⋆ _) m)
  refine ⟨ws[fld]'(by omega), fun h1 => by subst h1; exact hbLt,
    vkab_array32_load (i := fld) (by omega) (sep_iff.mpr ⟨m1, m2, hu, hdj, hArr, hRest⟩)⟩

private theorem vkab_cadCell3Slots_store_nonbase {base : BitVec 64} {nb n idx fld : Nat}
    (hidx : idx < n) (hfld : fld < 16) (hne : fld ≠ 1) (v : BitVec 32) {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (VkabCadCell3SlotsWithBase base nb n ⋆ R) m) :
    storeOk m i32 (base + BitVec.ofNat 64 (64 * idx) + BitVec.ofNat 64 (4 * fld)) ∧
    (VkabCadCell3SlotsWithBase base nb n ⋆ R)
      (storeMem m i32 (base + BitVec.ofNat 64 (64 * idx) + BitVec.ofNat 64 (4 * fld)) v) := by
  have hn : n = idx + (1 + (n - idx - 1)) := by omega
  rw [hn, vkab_cadCell3SlotsWithBase_append, vkab_cadCell3SlotsWithBase_append] at hm
  simp only [VkabCadCell3SlotsWithBase] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨ws, hw16, hbLt, hArr⟩, hRest⟩ := sep_iff.mp
    (fperm% hm : (VkabCadCell3SlotWithBase (base + BitVec.ofNat 64 (64 * idx)) nb ⋆ _) m)
  obtain ⟨hst, hm'⟩ := vkab_array32_store (i := fld) (by omega) v
    (sep_iff.mpr ⟨m1, m2, hu, hdj, hArr, hRest⟩)
  refine ⟨hst, ?_⟩
  obtain ⟨m1', m2', hu', hdj', hArr', hRest'⟩ := sep_iff.mp hm'
  have hbLt' : ((ws.set fld v)[1]'(by rw [List.length_set]; omega)).toNat < nb := by
    rw [List.getElem_set_ne (by omega)]; exact hbLt
  have hEx : (VkabCadCell3SlotWithBase (base + BitVec.ofNat 64 (64 * idx)) nb ⋆ _) _ :=
    sep_iff.mpr ⟨m1', m2', hu', hdj',
      ⟨ws.set fld v, by rw [List.length_set]; exact hw16, hbLt', hArr'⟩, hRest'⟩
  rw [hn, vkab_cadCell3SlotsWithBase_append, vkab_cadCell3SlotsWithBase_append]
  simp only [VkabCadCell3SlotsWithBase]; fperm hEx

private theorem vkab_cad_slot_init8 {p : BitVec 64} {nb : Nat}
    (v0 v1 v2 v3 v6 v7 v13 v14 : BitVec 32) (hv1 : v1.toNat < nb)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkabAtotalCell3Slot p ⋆ R) m) :
    let m1 := storeMem m i32 p v0
    let m2 := storeMem m1 i32 (p + 4#64) v1
    let m3 := storeMem m2 i32 (p + 8#64) v2
    let m4 := storeMem m3 i32 (p + 12#64) v3
    let m5 := storeMem m4 i32 (p + 24#64) v6
    let m6 := storeMem m5 i32 (p + 28#64) v7
    let m7 := storeMem m6 i32 (p + 52#64) v13
    let m8 := storeMem m7 i32 (p + 56#64) v14
    storeOk m i32 p ∧ storeOk m1 i32 (p + 4#64) ∧ storeOk m2 i32 (p + 8#64) ∧
    storeOk m3 i32 (p + 12#64) ∧ storeOk m4 i32 (p + 24#64) ∧ storeOk m5 i32 (p + 28#64) ∧
    storeOk m6 i32 (p + 52#64) ∧ storeOk m7 i32 (p + 56#64) ∧
    (VkabCadCell3SlotWithBase p nb ⋆ R) m8 := by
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
  refine ⟨s0, s1, s2, s3, s4, s5, s6, s7, ?_⟩
  obtain ⟨mA, mB, hu', hdj', hArr', hRest'⟩ := sep_iff.mp hA8
  refine sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨_, by simp [hw16], ?_, hArr'⟩, hRest'⟩
  simp [List.getElem_set_ne, List.getElem_set_self, hv1]

private theorem vkab_cad_slot_store_flags {p : BitVec 64} {nb : Nat} (cfl : BitVec 32)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkabCadCell3SlotWithBase p nb ⋆ R) m) :
    storeOk m i32 (p + 60#64) ∧
    (VkabCadCell3SlotWithBase p nb ⋆ R) (storeMem m i32 (p + 60#64) cfl) := by
  obtain ⟨m1, m2, hu, hdj, ⟨ws, hw16, hbLt, hArr⟩, hRest⟩ := sep_iff.mp hm
  obtain ⟨hst, hm'⟩ := vkab_array32_store (i := 15) (by omega) cfl
    (sep_iff.mpr ⟨m1, m2, hu, hdj, hArr, hRest⟩)
  refine ⟨hst, ?_⟩
  obtain ⟨mA, mB, hu', hdj', hArr', hRest'⟩ := sep_iff.mp hm'
  have hbLt' : ((ws.set 15 cfl)[1]'(by rw [List.length_set]; omega)).toNat < nb := by
    rw [List.getElem_set_ne (by omega)]; exact hbLt
  exact sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨_, by rw [List.length_set]; exact hw16, hbLt', hArr'⟩,
    hRest'⟩

private theorem vkab_cad_call_cls {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {solPtr ptPtr scrPtr outP : BitVec 64} {scrCap : Nat}
    {sol : VkabSolidDescModel} {pt : VkabPt3Model} {mR m : Mem 64}
    {P : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont rs}
    (hCls : Γ.Has "brep_vkab_classify_point_csg" vkabClassifyPointCsgSpec)
    (hSolNe : solPtr ≠ 0#64) (hPtNe : ptPtr ≠ 0#64) (hScrNe : scrPtr ≠ 0#64)
    (hOutNe : outP ≠ 0#64) (hSC64 : scrCap < 2 ^ 64)
    (hSolR : VkabSolidDescRoAt solPtr sol mR) (hPtR : VkabPt3RoAt ptPtr pt mR)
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

private theorem vkab_cad_bf_store3 {bfPtr nOut : BitVec 64} {nSheets : Nat}
    (hLt : nOut.toNat < nSheets) (v3 v4 v5 : BitVec 32) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkabU32x8Slots bfPtr nSheets ⋆ R) m) :
    let p := bfPtr + nOut * 32#64
    let m1 := storeMem m i32 (p + 12#64) v3
    let m2 := storeMem m1 i32 (p + 16#64) v4
    let m3 := storeMem m2 i32 (p + 20#64) v5
    storeOk m i32 (p + 12#64) ∧ storeOk m1 i32 (p + 16#64) ∧ storeOk m2 i32 (p + 20#64) ∧
    (VkabU32x8Slots bfPtr nSheets ⋆ R) m3 := by
  have hOff := vkab_bv64_mul_off bfPtr nOut 32
  obtain ⟨s3, hm1⟩ := vkab_u32x8Slots_store (fld := 3) hLt (by omega) v3 hm
  obtain ⟨s4, hm2⟩ := vkab_u32x8Slots_store (fld := 4) hLt (by omega) v4 hm1
  obtain ⟨s5, hm3⟩ := vkab_u32x8Slots_store (fld := 5) hLt (by omega) v5 hm2
  rw [← hOff] at s3 s4 s5 hm3; exact ⟨s3, s4, s5, hm3⟩

private theorem vkab_cad_bf_store012 {bfPtr nOut : BitVec 64} {nSheets : Nat}
    (hLt : nOut.toNat < nSheets) (v0 v1 v2 : BitVec 32) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkabU32x8Slots bfPtr nSheets ⋆ R) m) :
    let p := bfPtr + nOut * 32#64
    let m1 := storeMem m i32 p v0
    let m2 := storeMem m1 i32 (p + 4#64) v1
    let m3 := storeMem m2 i32 (p + 8#64) v2
    storeOk m i32 p ∧ storeOk m1 i32 (p + 4#64) ∧ storeOk m2 i32 (p + 8#64) ∧
    (VkabU32x8Slots bfPtr nSheets ⋆ R) m2 ∧ (VkabU32x8Slots bfPtr nSheets ⋆ R) m3 := by
  have hOff := vkab_bv64_mul_off bfPtr nOut 32
  obtain ⟨s0, hm1⟩ := vkab_u32x8Slots_store (fld := 0) hLt (by omega) v0 hm
  rw [show bfPtr + BitVec.ofNat 64 (32 * nOut.toNat) + BitVec.ofNat 64 (4 * 0) =
    bfPtr + nOut * 32#64 by simp [hOff]] at s0 hm1
  obtain ⟨s1, hm2⟩ := vkab_u32x8Slots_store (fld := 1) hLt (by omega) v1 hm1
  obtain ⟨s2, hm3⟩ := vkab_u32x8Slots_store (fld := 2) hLt (by omega) v2 hm2
  rw [← hOff] at s1 s2 hm2 hm3; exact ⟨s0, s1, s2, hm2, hm3⟩

private theorem vkab_cad_unpack_out {outPtr cPtr bfPtr scrPtr : BitVec 64}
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

private theorem vkab_cadCell3SlotsWithBase_weaken {base : BitVec 64} {nb n : Nat}
    {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkabCadCell3SlotsWithBase base nb n ⋆ P) m) :
    (VkabAtotalCell3Slots base n ⋆ P) m := by
  induction n generalizing base P m with
  | zero => exact hm
  | succ k ih =>
    simp only [VkabCadCell3SlotsWithBase, VkabAtotalCell3Slots] at hm ⊢
    obtain ⟨m1, m2, hu, hdj, ⟨ws, hw, _, hArr⟩, h2⟩ := sep_iff.mp
      (fperm% hm : (VkabCadCell3SlotWithBase base nb ⋆ _) m)
    have h2' := ih (fperm% h2 : (VkabCadCell3SlotsWithBase (base + 64#64) nb k ⋆ P) m2)
    have hSlot : VkabAtotalCell3Slot base m1 := ⟨ws, hw, hArr⟩
    have hRes : (VkabAtotalCell3Slot base ⋆ (VkabAtotalCell3Slots (base + 64#64) k ⋆ P)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hdj, hSlot, h2'⟩
    fperm hRes

private theorem vkab_cad_finish_ok {outPtr cPtr bfPtr scrPtr : BitVec 64}
    {cCap bCap nCells nSheets scrCap nb : Nat} {nOut killed : BitVec 64}
    {R : Mem 64 → Prop} {mR m : Mem 64} (hRm : R mR)
    (hm : (cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 cCap) ⋆
           cell64 (outPtr + 16#64) bfPtr ⋆ cell64 (outPtr + 24#64) (BitVec.ofNat 64 bCap) ⋆
           cell64 (outPtr + 32#64) nOut ⋆ cell64 (outPtr + 40#64) killed ⋆
           VkabCadCell3SlotsWithBase cPtr nb nCells ⋆
           VkabU32x8Slots bfPtr nSheets ⋆
           VkabWord64Slots scrPtr scrCap ⋆ Eq mR) m) :
    (cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 cCap) ⋆
     cell64 (outPtr + 16#64) bfPtr ⋆ cell64 (outPtr + 24#64) (BitVec.ofNat 64 bCap) ⋆
     cell64 (outPtr + 32#64) (BitVec.ofNat 64 nOut.toNat) ⋆
     cell64 (outPtr + 40#64) (BitVec.ofNat 64 killed.toNat) ⋆
     VkabAtotalCell3Slots cPtr nCells ⋆
     VkabU32x8Slots bfPtr nSheets ⋆
     VkabWord64Slots scrPtr scrCap ⋆ R) m := by
  rw [← vkab_bv64_eq_ofNat (n := nOut.toNat) rfl, ← vkab_bv64_eq_ofNat (n := killed.toNat) rfl]
  have hW := vkab_cadCell3SlotsWithBase_weaken (fperm% hm :
    (VkabCadCell3SlotsWithBase cPtr nb nCells ⋆ _) m)
  have h1 := vkab_thaw_eq hRm (fperm% hW :
    ((cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 cCap) ⋆
      cell64 (outPtr + 16#64) bfPtr ⋆ cell64 (outPtr + 24#64) (BitVec.ofNat 64 bCap) ⋆
      cell64 (outPtr + 32#64) nOut ⋆ cell64 (outPtr + 40#64) killed ⋆
      VkabAtotalCell3Slots cPtr nCells ⋆ VkabU32x8Slots bfPtr nSheets ⋆
      VkabWord64Slots scrPtr scrCap) ⋆ Eq mR) m)
  fperm h1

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

private theorem vkab_cad_sl_bound {sf sl nc : Nat} {sumSt : BitVec 64}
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

private theorem vkab_cad_cid_off (base : BitVec 64) {sf : Nat} {sumSt p : BitVec 64}
    (hSfEq : BitVec.setWidth 64 (BitVec.ofNat 32 sf) = sumSt)
    (hLt : sumSt.toNat + p.toNat < 2 ^ 64) :
    base + (BitVec.setWidth 64 (BitVec.ofNat 32 sf) + p) * 64#64 =
      base + BitVec.ofNat 64 (64 * (sumSt.toNat + p.toNat)) := by
  rw [vkab_bv64_mul_off, hSfEq, BitVec.toNat_add, Nat.mod_eq_of_lt hLt]

private theorem vkab_cad_adj_loads {cPtr basePtr : BitVec 64}
    {base : List AtotalBaseCell2DModel} {nCells lo opC : Nat} {P : Mem 64 → Prop} {mA mR : Mem 64}
    (hLo32 : lo < 2 ^ 32) (hOp32 : opC < 2 ^ 32) (hLoN : lo < nCells) (hOpN : opC < nCells)
    (hBases : ∀ (i : Nat) (hi : i < base.length),
      VkabAtotalBaseRoAt (basePtr + BitVec.ofNat 64 (32 * i)) (base[i]'hi) mR)
    (hMemA : (VkabCadCell3SlotsWithBase cPtr base.length nCells ⋆ (P ⋆ Eq mR)) mA) :
    ∃ (loB loSec opB opSec opKp : BitVec 32)
      (hLoBL : loB.toNat < base.length) (hOpBL : opB.toNat < base.length),
      loadVal mA i32 (cPtr + BitVec.setWidth 64 (BitVec.ofNat 32 lo) * 64#64 + 4#64) = some loB ∧
      loadVal mA i32 (cPtr + BitVec.setWidth 64 (BitVec.ofNat 32 lo) * 64#64 + 12#64) =
        some loSec ∧
      loadVal mA i32 (basePtr + BitVec.setWidth 64 loB * 32#64 + 4#64) =
        some (BitVec.ofNat 32 (base[loB.toNat]'hLoBL).dim2) ∧
      loadVal mA i32 (cPtr + BitVec.setWidth 64 (BitVec.ofNat 32 opC) * 64#64 + 4#64) = some opB ∧
      loadVal mA i32 (cPtr + BitVec.setWidth 64 (BitVec.ofNat 32 opC) * 64#64 + 12#64) =
        some opSec ∧
      loadVal mA i32 (cPtr + BitVec.setWidth 64 (BitVec.ofNat 32 opC) * 64#64 + 52#64) =
        some opKp ∧
      loadVal mA i32 (basePtr + BitVec.setWidth 64 opB * 32#64 + 4#64) =
        some (BitVec.ofNat 32 (base[opB.toNat]'hOpBL).dim2) := by
  obtain ⟨loB, hLoBLt, lLoB⟩ := vkab_cadCell3Slots_load (fld := 1) hLoN (by omega) hMemA
  obtain ⟨loSec, _, lLoSec⟩ := vkab_cadCell3Slots_load (fld := 3) hLoN (by omega) hMemA
  rw [← vkab_u32_mul_off cPtr _ 64 hLo32] at lLoB lLoSec
  have hLoBL : loB.toNat < base.length := hLoBLt rfl
  rcases hBases loB.toNat hLoBL with ⟨_, _, _, _, _, lLoBaseD2, _, _⟩
  rw [← vkab_bv32_mul_off basePtr loB 32] at lLoBaseD2
  obtain ⟨opB, hOpBLt, lOpB⟩ := vkab_cadCell3Slots_load (fld := 1) hOpN (by omega) hMemA
  obtain ⟨opSec, _, lOpSec⟩ := vkab_cadCell3Slots_load (fld := 3) hOpN (by omega) hMemA
  obtain ⟨opKp, _, lOpKp⟩ := vkab_cadCell3Slots_load (fld := 13) hOpN (by omega) hMemA
  rw [← vkab_u32_mul_off cPtr _ 64 hOp32] at lOpB lOpSec lOpKp
  have hOpBL : opB.toNat < base.length := hOpBLt rfl
  rcases hBases opB.toNat hOpBL with ⟨_, _, _, _, _, lBaseD2, _, _⟩
  rw [← vkab_bv32_mul_off basePtr opB 32] at lBaseD2
  exact ⟨loB, loSec, opB, opSec, opKp, hLoBL, hOpBL, lLoB, lLoSec,
    vkab_load32_of_eq (fperm% hMemA) lLoBaseD2, lOpB, lOpSec, lOpKp,
    vkab_load32_of_eq (fperm% hMemA) lBaseD2⟩

/-! ## 2. Function `18`: `brep_vkab_cad_escalate_regularize_wp` -/

/-- 18. `brep_vkab_cad_escalate_regularize_wp` (3D Collins CAD escalation & regularization). -/
public theorem vkab_cad_escalate_regularize_wp (Γ : Env)
    (hCls : Γ.Has "brep_vkab_classify_point_csg" vkabClassifyPointCsgSpec) :
    ∀ xs m Q X, vkabCadEscalateRegularizeSpec xs m Q X →
      Func.wp Γ brep_vkab_cad_escalate_regularize.body xs m Q X := by
  dsimp [brep_vkab_cad_escalate_regularize]
  rintro ⟨inpPtr, outPtr, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, brep_vkab_cad_escalate_regularize_body]
  rcases hPre with ⟨hNull, hQ⟩ |
    ⟨hInpNe, hOutNe, solA, solB, base, wits, adjs, sheets, scrPtr, cPtr, bfPtr,
     scrCap, op, cCap, bCap, R, _, hRIn, hMem, hQ⟩
  · rcases hNull with rfl | rfl <;> (sym => fsteps_nogrp)
  have hHold : VkabHold (∀ (rc : BitVec 64) (m' : Mem 64),
      (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64 ∨ rc = 6#64) →
      ((wits.length > cCap ∨ sheets.length > bCap) → rc ≠ 1#64) →
      (rc = 1#64 → ∃ nBnd nKill : Nat, nBnd ≤ sheets.length ∧ nKill ≤ wits.length ∧
        (cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 cCap) ⋆
         cell64 (outPtr + 16#64) bfPtr ⋆ cell64 (outPtr + 24#64) (BitVec.ofNat 64 bCap) ⋆
         cell64 (outPtr + 32#64) (BitVec.ofNat 64 nBnd) ⋆
         cell64 (outPtr + 40#64) (BitVec.ofNat 64 nKill) ⋆ VkabAtotalCell3Slots cPtr wits.length ⋆
         VkabU32x8Slots bfPtr sheets.length ⋆ VkabWord64Slots scrPtr scrCap ⋆ R) m') →
      Q (rc, ()) m') := ⟨hQ⟩; clear hQ
  have hF3 : VkabHold (∀ mx, Q (3#64, ()) mx) := ⟨fun mx =>
    hHold.val 3#64 mx (Or.inr (Or.inl rfl)) (fun _ h => nomatch h) (fun h => nomatch h)⟩
  have hF5 : VkabHold (∀ mx, Q (5#64, ()) mx) := ⟨fun mx =>
    hHold.val 5#64 mx (Or.inr (Or.inr (Or.inl rfl))) (fun _ h => nomatch h) (fun h => nomatch h)⟩
  have hF6 : VkabHold (∀ mx, Q (6#64, ()) mx) := ⟨fun mx =>
    hHold.val 6#64 mx (Or.inr (Or.inr (Or.inr rfl))) (fun _ h => nomatch h) (fun h => nomatch h)⟩
  obtain ⟨mR, hRm, hcCap64, hbCap64, hcPtrNe, hbfPtrNe, hO32Ne, hO40Ne, hMem0⟩ :=
    vkab_cad_unpack_out hMem
  rcases hRIn mR hRm with
    ⟨aPtr, bPtr, basePtr, wPtr, adjPtr, shPtr, haNe, hbNe, hBaseNe, hwNe, hScrNe,
     hAdjNe, hShNe, hBLen58, hWLen57, hALen58, hSLen58, hSC64, hOp64,
     laP, lbP, lBaseP, lnb, lwP, lnc, lAdjP, lna, lShP, lnsh, lScrP, lScrC, lOp,
     hSolA, hSolB, hBases, hWits, hAdjs, hSheets⟩
  fsteps_straight; fguard => _ _; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMem0) lnb
  fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMem0) lnc
  fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMem0) lna
  fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMem0) lnsh
  fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMem0) lOp
  fsteps_straight; fguard => _ hOpLe; exact hF6.val m
  fsteps_straight; fguard => _ hNbPos; exact hF6.val m
  fsteps_straight; fguard => _ hNbLe; exact hF6.val m
  fsteps_straight; fguard => _ hNcPos; exact hF6.val m
  fsteps_straight; fguard => _ hNcLe; exact hF6.val m
  fsteps_straight; fguard => _ hNaLe; exact hF6.val m
  fsteps_straight; fguard => _ hNshLe; exact hF6.val m
  have hNbBd : 0 < base.length ∧ base.length ≤ 4096 :=
    ⟨vkab_nat_pos_of_ne0 hNbPos, vkab_nat_le_of_le (by omega) hNbLe⟩
  have hNcBd : 0 < wits.length ∧ wits.length ≤ 16384 :=
    ⟨vkab_nat_pos_of_ne0 hNcPos, vkab_nat_le_of_le (by omega) hNcLe⟩
  have hNaBd : adjs.length ≤ 16384 := vkab_nat_le_of_le (by omega) hNaLe
  have hNshBd : sheets.length ≤ 16384 := vkab_nat_le_of_le (by omega) hNshLe
  have lOutC : loadVal m i64 outPtr = some cPtr := loadVal_cell64 (fperm% hMem0)
  have lOutCC : loadVal m i64 (outPtr + 8#64) = some (BitVec.ofNat 64 cCap) :=
    loadVal_cell64 (fperm% hMem0)
  have lOutBf : loadVal m i64 (outPtr + 16#64) = some bfPtr := loadVal_cell64 (fperm% hMem0)
  have lOutBC : loadVal m i64 (outPtr + 24#64) = some (BitVec.ofNat 64 bCap) :=
    loadVal_cell64 (fperm% hMem0)
  fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMem0) laP; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMem0) lbP; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMem0) lBaseP; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMem0) lwP; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMem0) lScrP; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lOutC; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lOutBf; fsteps_straight; fguard => _ _
  apply wp_join_group (ts := []) (P := fun () mx => m = mx)
  · rintro _J1 ⟨⟩ _ rfl
    apply wp_join_group (ts := []) (P := fun () mx => m = mx)
    · rintro _J2 ⟨⟩ _ rfl
      fsteps_straight; apply vkab_wp_load64 lOutCC; fsteps_straight; fguard => _ hcFit
      · exact hF5.val m
      fsteps_straight; apply vkab_wp_load64 lOutBC; fsteps_straight; fguard => _ hbFit
      · exact hF5.val m
      have hFit : wits.length ≤ cCap ∧ sheets.length ≤ bCap :=
        ⟨vkab_nat_le_of_bv_le (by omega) hcCap64 hcFit,
         vkab_nat_le_of_bv_le (by omega) hbCap64 hbFit⟩
      simp only [hFit, and_self, ↓reduceIte] at hMem0
      rw [vkab_word64Slots_split2 (outPtr + 32#64),
        show outPtr + 32#64 + 8#64 = outPtr + 40#64 by rw [BitVec.add_assoc]; rfl] at hMem0
      let RestHdr := cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 cCap) ⋆
        cell64 (outPtr + 16#64) bfPtr ⋆ cell64 (outPtr + 24#64) (BitVec.ofNat 64 bCap) ⋆
        VkabWord64Slots (outPtr + 32#64) 1 ⋆ VkabWord64Slots (outPtr + 40#64) 1 ⋆
        VkabU32x8Slots bfPtr sheets.length ⋆ VkabWord64Slots scrPtr scrCap ⋆ Eq mR
      fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMem0) lBaseP
      fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMem0) lwP
      fsteps_straight; apply vkab_wp_load64 lOutC; fsteps_straight
      floop_inv
        (inv := fun (sumSt, b, ()) m1 =>
          b.toNat ≤ base.length ∧ sumSt.toNat ≤ wits.length ∧
          (VkabCadCell3SlotsWithBase cPtr base.length sumSt.toNat ⋆
           VkabAtotalCell3Slots (cPtr + BitVec.ofNat 64 (64 * sumSt.toNat))
             (wits.length - sumSt.toNat) ⋆ RestHdr) m1)
        (μ := fun (_, b, ()) => base.length - b.toNat)
      · fjump; refine ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩
        simp only [show (0 : BitVec 64).toNat = 0 from rfl, VkabCadCell3SlotsWithBase,
          Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]; fperm hMem0
      · rename_i m1 ihB hbLe hSumLe hMemB
        fsteps_straight; fguard => hbLt _
        · rw [vkab_bv64_ofNat_toNat (by omega)] at hbLt
          have hb1 : (b + 1#64).toNat = b.toNat + 1 := vkab_bv64_add1_toNat (by omega)
          rcases hBases b.toNat hbLt with ⟨_, _, hSf32, hSl32, lBid, lD2, lSf, lSl⟩
          rw [← vkab_bv64_mul_off basePtr b 32] at lBid lD2 lSf lSl
          fsteps_straight; apply vkab_wp_load32 (vkab_load32_of_eq (fperm% hMemB) lSf)
          fsteps_straight; apply vkab_wp_load32 (vkab_load32_of_eq (fperm% hMemB) lSl)
          fsteps_straight; apply vkab_wp_load32 (vkab_load32_of_eq (fperm% hMemB) lD2)
          fsteps_straight; apply vkab_wp_load32 (vkab_load32_of_eq (fperm% hMemB) lBid)
          fsteps_straight; fguard => _ _; · exact hF6.val m1
          fsteps_straight; fguard => _ _; · exact hF6.val m1
          fsteps_straight; fguard => _ _; · exact hF6.val m1
          fsteps_straight; fguard => _ _; · exact hF6.val m1
          fsteps_straight; fguard => _ hSfEq; · exact hF6.val m1
          fsteps_straight; fguard => _ hSlFit; · exact hF6.val m1
          let sf := (base[b.toNat]'hbLt).stackFirst; let sl := (base[b.toNat]'hbLt).stackLen
          have hSlN := vkab_bv32_zext64_toNat sl hSl32
          obtain ⟨hSfSum, hSlBd⟩ := vkab_cad_sl_bound hSf32 hSl32 (by omega) hSumLe hSfEq hSlFit
          fsteps_straight
          floop_inv
            (inv := fun (p, ()) m2 =>
              p.toNat ≤ sl ∧
              (VkabCadCell3SlotsWithBase cPtr base.length (sumSt.toNat + p.toNat) ⋆
               VkabAtotalCell3Slots (cPtr + BitVec.ofNat 64 (64 * (sumSt.toNat + p.toNat)))
                 (wits.length - (sumSt.toNat + p.toNat)) ⋆ RestHdr) m2)
            (μ := fun (p, ()) => sl - p.toNat)
          · fjump; refine ⟨Nat.zero_le _, ?_⟩
            simpa only [show (0 : BitVec 64).toNat = 0 from rfl, Nat.add_zero] using hMemB
          · rename_i m2 ihP hpLe hMemP
            fsteps_straight; fguard => hpLt hpDone
            · rw [hSlN] at hpLt
              have hp1 : (p + 1#64).toNat = p.toNat + 1 := vkab_bv64_add1_toNat (by omega)
              have hCidLt : sumSt.toNat + p.toNat < wits.length := by omega
              have hWOff := vkab_cad_cid_off wPtr (p := p) hSfEq (by omega)
              have hCOff := vkab_cad_cid_off cPtr (p := p) hSfEq (by omega)
              rcases hWits _ hCidLt with ⟨hWitPtNe, _, _, _, lWid, lUnb, _, hWitPt⟩
              rw [← hWOff] at hWitPtNe lWid lUnb hWitPt
              fsteps_straight
              apply wp_join_group (ts := [i64]) (P := fun (unb, ()) mx => m2 = mx)
              · rintro _Ju ⟨unb, ⟨⟩⟩ _ rfl
                fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemP) lWid
                fsteps_straight; fguard => _ _; · exact hF6.val m2
                fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemP) lUnb
                fsteps_straight; fguard => _ _; · exact hF6.val m2
                apply wp_join_group (ts := [i64, i64, i64])
                  (P := fun (inA, inB, keep, ()) m3 =>
                    (VkabCadCell3SlotsWithBase cPtr base.length (sumSt.toNat + p.toNat) ⋆
                     VkabAtotalCell3Slots
                       (cPtr + BitVec.ofNat 64 (64 * (sumSt.toNat + p.toNat)))
                       (wits.length - (sumSt.toNat + p.toNat)) ⋆ RestHdr) m3)
                · rintro _Jk ⟨inA, inB, keep, ⟨⟩⟩ m3 hMem3
                  dsimp only at hMem3
                  have hMem3' := vkab_cad_split_cell_slot hCidLt (fperm% hMem3)
                  have hb32 : (BitVec.truncate 32 b).toNat < base.length := by
                    rw [vkab_bv64_toNat_trunc32 (by omega)]; exact hbLt
                  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, hMem4⟩ := vkab_cad_slot_init8
                    (BitVec.truncate 32 (BitVec.setWidth 64 (BitVec.ofNat 32 sf) + p))
                    (BitVec.truncate 32 b) (BitVec.truncate 32 p)
                    (BitVec.truncate 32 (p &&& 1#64)) (BitVec.truncate 32 inA)
                    (BitVec.truncate 32 inB) (BitVec.truncate 32 keep)
                    (BitVec.truncate 32 keep) hb32
                    (fperm% hMem3' : (VkabAtotalCell3Slot _ ⋆ _) m3)
                  rw [← hCOff] at s0 s1 s2 s3 s4 s5 s6 s7 hMem4
                  fsteps_straight; apply vkab_wp_store32 s0; fsteps_straight
                  apply vkab_wp_store32 s1; fsteps_straight; apply vkab_wp_store32 s2
                  fsteps_straight; apply vkab_wp_store32 s3; fsteps_straight
                  apply vkab_wp_store32 s4; fsteps_straight; apply vkab_wp_store32 s5
                  fsteps_straight; apply vkab_wp_store32 s6; fsteps_straight
                  apply vkab_wp_store32 s7; fsteps_straight
                  let pC := cPtr + BitVec.ofNat 64 (64 * (sumSt.toNat + p.toNat))
                  apply wp_join_group (ts := [i32]) (P := fun (_, ()) mx =>
                    (VkabCadCell3SlotWithBase pC base.length ⋆
                     VkabCadCell3SlotsWithBase cPtr base.length (sumSt.toNat + p.toNat) ⋆
                     VkabAtotalCell3Slots
                       (cPtr + BitVec.ofNat 64 (64 * (sumSt.toNat + p.toNat + 1)))
                       (wits.length - (sumSt.toNat + p.toNat + 1)) ⋆ RestHdr) mx)
                  · rintro _Jf ⟨cfl, ⟨⟩⟩ m4 hM4
                    dsimp only at hM4
                    obtain ⟨s8, hM5⟩ := vkab_cad_slot_store_flags cfl (fperm% hM4)
                    dsimp only [pC] at s8 hM5; rw [← hCOff] at s8
                    fsteps_straight; apply vkab_wp_store32 s8; fsteps_straight; fjump
                    · rw [show (p + 1).toNat = p.toNat + 1 from hp1]; omega
                    · rw [show (p + 1).toNat = p.toNat + 1 from hp1]; refine ⟨by omega, ?_⟩
                      rw [show sumSt.toNat + (p.toNat + 1) = (sumSt.toNat + p.toNat) + 1 by omega,
                        vkab_cadCell3SlotsWithBase_append]
                      simp only [VkabCadCell3SlotsWithBase]; rw [hCOff]; fperm hM5
                  · intro _Jf _hJf; fsteps_straight; fguard => _ _ <;>
                      (fsteps_straight; fjump; dsimp only [pC]; rw [← hCOff]; fperm hMem4)
                · intro _Jk _hJk
                  fsteps_straight; fguard => _ _
                  · fsteps_straight; fguard => _ _
                    · fsteps_straight; fguard => _ _
                      · fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemP) laP
                        fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemP) lScrP
                        fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemP) lScrC
                        fsteps_straight
                        apply vkab_cad_call_cls hCls haNe hWitPtNe hScrNe hO32Ne hSC64 hSolA hWitPt
                          (fperm% hMemP) (fun rc mx hD => by
                            fsteps_straight; fguard => _ hE1
                            · rcases hD with rfl | rfl; exact hF3.val mx; exact hF5.val mx
                            · exfalso; rcases hD with rfl | rfl <;> cases hE1)
                        intro mA hMemA; fsteps_straight; fguard => _ _
                        have lCA :=
                          loadVal_cell64 (fperm% hMemA : (cell64 (outPtr + 32#64) _ ⋆ _) mA)
                        have hMemA' := vkab_word64Slots_of_cell64
                          (fperm% hMemA : (cell64 (outPtr + 32#64) _ ⋆ _) mA)
                        fsteps_straight; apply vkab_wp_load64 lCA
                        fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemA') lbP
                        fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemA') lScrP
                        fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemA') lScrC
                        fsteps_straight
                        apply vkab_cad_call_cls hCls hbNe hWitPtNe hScrNe hO40Ne hSC64 hSolB hWitPt
                          (fperm% hMemA') (fun rc mx hD => by
                            fsteps_straight; fguard => _ hE1
                            · rcases hD with rfl | rfl; exact hF3.val mx; exact hF5.val mx
                            · exfalso; rcases hD with rfl | rfl <;> cases hE1)
                        intro mB hMemB2; fsteps_straight; fguard => _ _
                        have lCB :=
                          loadVal_cell64 (fperm% hMemB2 : (cell64 (outPtr + 40#64) _ ⋆ _) mB)
                        have hMemB3 := vkab_word64Slots_of_cell64
                          (fperm% hMemB2 : (cell64 (outPtr + 40#64) _ ⋆ _) mB)
                        fsteps_straight; apply vkab_wp_load64 lCB
                        fsteps_straight; fguard => _ _; · exact hF3.val mB
                        fsteps_straight; fguard => _ _; · exact hF3.val mB
                        fsteps_straight; fguard => _ _
                        · fsteps_straight; fguard => _ _
                          · fsteps_straight; fjump; fperm hMemB3
                          · fsteps_straight; fguard => _ _ <;>
                              (fsteps_straight; fjump; fperm hMemB3)
                        · fsteps_straight; fguard => _ _ <;>
                            (fsteps_straight; fguard => _ _ <;>
                              (first | (fsteps_straight; fjump; fperm hMemB3)
                                     | (fsteps_straight; fguard => _ _ <;>
                                         (fsteps_straight; fjump; fperm hMemB3))))
                      · fsteps_straight; fjump; exact hMemP
                    · fsteps_straight; fjump; exact hMemP
                  · fsteps_straight; fjump; exact hMemP
              · intro _Ju _hJu; fsteps_straight; fguard => _ _
                · fsteps_straight; fjump; rfl
                · fsteps_straight; fguard => _ _ <;> (fsteps_straight; fjump; rfl)
            · have hpEq : p.toNat = sl := by rw [hSlN] at hpDone; omega
              have hSumAdd : (sumSt + BitVec.setWidth 64 (BitVec.ofNat 32 sl)).toNat =
                  sumSt.toNat + sl := by rw [BitVec.toNat_add, hSlN, Nat.mod_eq_of_lt (by omega)]
              fsteps_straight; fjump
              · rw [show (b + 1).toNat = b.toNat + 1 from hb1]; omega
              · rw [show (b + 1).toNat = b.toNat + 1 from hb1, hSumAdd]
                exact ⟨by omega, by omega, by rwa [hpEq] at hMemP⟩
        · fsteps_straight; fguard => _ hSumEq; · exact hF6.val m1
          have hSumAll : sumSt.toNat = wits.length := by
            have := congrArg BitVec.toNat hSumEq; rwa [vkab_bv64_ofNat_toNat (by omega)] at this
          rw [hSumAll, Nat.sub_self] at hMemB; simp only [VkabAtotalCell3Slots] at hMemB
          fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemB) lAdjP)
          fsteps_straight
          floop_inv
            (inv := fun (a, ()) mA =>
              a.toNat ≤ adjs.length ∧
              (VkabCadCell3SlotsWithBase cPtr base.length wits.length ⋆ RestHdr) mA)
            (μ := fun (a, ()) => adjs.length - a.toNat)
          · fjump; exact ⟨Nat.zero_le _, by fperm hMemB⟩
          · rename_i mA ihA haLe hMemA
            fsteps_straight; fguard => haLt _
            · rw [vkab_bv64_ofNat_toNat (by omega)] at haLt
              have ha1 : (a + 1#64).toNat = a.toNat + 1 := vkab_bv64_add1_toNat (by omega)
              rcases hAdjs a.toNat haLt with ⟨hLo32, hOp32, lLo, lOpC⟩
              rw [← vkab_bv64_mul_off adjPtr a 32] at lLo lOpC
              fsteps_straight; apply vkab_wp_load32 (vkab_load32_of_eq (fperm% hMemA) lLo)
              fsteps_straight; apply vkab_wp_load32 (vkab_load32_of_eq (fperm% hMemA) lOpC)
              fsteps_straight; fguard => _ hLoLt; · exact hF6.val mA
              fsteps_straight; fguard => _ hOpLt; · exact hF6.val mA
              have hLoN := vkab_u32_lt_nat hLo32 (by omega) hLoLt
              have hOpN := vkab_u32_lt_nat hOp32 (by omega) hOpLt
              obtain ⟨_, _, _, _, _, _, _, lLoB, lLoSec, lLoD2, lOpB, lOpSec, lOpKp, lOpD2⟩ :=
                vkab_cad_adj_loads hLo32 hOp32 hLoN hOpN hBases (fperm% hMemA)
              fsteps_straight; apply vkab_wp_load32 lLoB
              apply wp_join_group (ts := []) (P := fun () mx => mA = mx)
              · rintro _Jlo ⟨⟩ _ rfl
                fsteps_straight; apply vkab_wp_load32 lOpB
                fsteps_straight; apply vkab_wp_load32 lOpD2
                fsteps_straight; fguard => _ _; · exact hF6.val mA
                fsteps_straight; apply vkab_wp_load32 lOpSec
                fsteps_straight; fguard => _ _; · exact hF6.val mA
                apply wp_join_group (ts := []) (P := fun () mx =>
                  (VkabCadCell3SlotsWithBase cPtr base.length wits.length ⋆ RestHdr) mx)
                · rintro _Jcl ⟨⟩ mA' hMemA'; fsteps_straight; fjump
                  · rw [show (a + 1).toNat = a.toNat + 1 from ha1]; omega
                  · exact ⟨by rw [show (a + 1).toNat = a.toNat + 1 from ha1]; omega, hMemA'⟩
                · intro _Jcl _hJcl; fsteps_straight; apply vkab_wp_load32 lOpKp
                  fsteps_straight; fguard => _ _
                  · obtain ⟨stCl, hMemA'⟩ := vkab_cadCell3Slots_store_nonbase
                      (fld := 14) hLoN (by omega) (by omega) 1#32 hMemA
                    rw [← vkab_u32_mul_off cPtr _ 64 hLo32] at stCl hMemA'
                    fsteps_straight; apply vkab_wp_store32_arg stCl; fsteps_straight; fjump
                    exact hMemA'
                  · fsteps_straight; fjump; exact hMemA
              · intro _Jlo _hJlo; fsteps_straight; apply vkab_wp_load32 lLoD2
                fsteps_straight; fguard => _ _
                · fsteps_straight; apply vkab_wp_load32 lLoSec; fsteps_straight; fguard => _ _
                  · exact hF6.val mA
                  · fsteps_straight; fjump; rfl
                · fsteps_straight; fjump; rfl
            · fsteps_straight
              floop_inv
                (inv := fun (killed, c, ()) mK =>
                  mA = mK ∧ c.toNat ≤ wits.length ∧ killed.toNat ≤ c.toNat)
                (μ := fun (_, c, ()) => wits.length - c.toNat)
              · fjump; exact ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩
              · rename_i ihK hcLe hKLt
                fsteps_straight; fguard => hcLt _
                · rw [vkab_bv64_ofNat_toNat (by omega)] at hcLt
                  have hc1 : (c + 1#64).toNat = c.toNat + 1 := vkab_bv64_add1_toNat (by omega)
                  have hK1 : (killed + 1#64).toNat = killed.toNat + 1 :=
                    vkab_bv64_add1_toNat (by omega)
                  obtain ⟨cb, hCbLt, lCb⟩ :=
                    vkab_cadCell3Slots_load (fld := 1) hcLt (by omega) hMemA
                  obtain ⟨cSec, _, lCSec⟩ :=
                    vkab_cadCell3Slots_load (fld := 3) hcLt (by omega) hMemA
                  obtain ⟨cCl, _, lCCl⟩ :=
                    vkab_cadCell3Slots_load (fld := 14) hcLt (by omega) hMemA
                  rw [← vkab_bv64_mul_off cPtr c 64] at lCb lCSec lCCl
                  rcases hBases cb.toNat (hCbLt rfl) with ⟨_, _, _, _, _, lCbD2, _, _⟩
                  rw [← vkab_bv32_mul_off basePtr cb 32] at lCbD2
                  fsteps_straight; apply vkab_wp_load32 lCb; fsteps_straight
                  apply wp_join_group (ts := [i64])
                    (P := fun (k', ()) mx => mA = mx ∧ k'.toNat ≤ c.toNat + 1)
                  · rintro _Jk3 ⟨k', ⟨⟩⟩ _ ⟨rfl, hk'Le⟩
                    fsteps_straight; fjump
                    · rw [show (c + 1).toNat = c.toNat + 1 from hc1]; omega
                    · rw [show (c + 1).toNat = c.toNat + 1 from hc1]; exact ⟨rfl, by omega, hk'Le⟩
                  · intro _Jk3 _hJk3
                    apply wp_join_group (ts := []) (P := fun () mx => mA = mx)
                    · rintro _Jor ⟨⟩ _ rfl
                      fsteps_straight; apply vkab_wp_load32 lCCl; fsteps_straight; fguard => _ _
                      · fsteps_straight; fjump
                        exact ⟨rfl, by
                          rw [show (killed + 1).toNat = killed.toNat + 1 from hK1]; omega⟩
                      · fsteps_straight; fjump; exact ⟨rfl, by omega⟩
                    · intro _Jor _hJor
                      fsteps_straight; apply vkab_wp_ld32_eq (fperm% hMemA) lCbD2
                      fsteps_straight; fguard => _ _
                      · fsteps_straight; fjump; rfl
                      · fsteps_straight; apply vkab_wp_load32 lCSec; fsteps_straight; fguard => _ _
                        · fsteps_straight; fjump; rfl
                        · fsteps_straight; fjump; exact ⟨rfl, by omega⟩
                · have hKilledBd : killed.toNat ≤ wits.length := by omega
                  have lOutBfA : loadVal mA i64 (outPtr + 16#64) = some bfPtr :=
                    loadVal_cell64 (fperm% hMemA)
                  fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemA) lShP
                  fsteps_straight; apply vkab_wp_load64 lOutBfA; fsteps_straight
                  floop_inv
                    (inv := fun (nOut, s, ()) mS =>
                      s.toNat ≤ sheets.length ∧ nOut.toNat ≤ s.toNat ∧
                      (VkabCadCell3SlotsWithBase cPtr base.length wits.length ⋆ RestHdr) mS)
                    (μ := fun (_, s, ()) => sheets.length - s.toNat)
                  · fjump; exact ⟨Nat.zero_le _, Nat.zero_le _, hMemA⟩
                  · rename_i mS ihS hsLe hNOutLe hMemS
                    fsteps_straight; fguard => hsLt _
                    · rw [vkab_bv64_ofNat_toNat (by omega)] at hsLt
                      have hs1 : (s + 1#64).toNat = s.toNat + 1 := vkab_bv64_add1_toNat (by omega)
                      have hNO1 : (nOut + 1#64).toNat = nOut.toNat + 1 :=
                        vkab_bv64_add1_toNat (by omega)
                      let sh := sheets[s.toNat]'hsLt
                      rcases hSheets s.toNat hsLt with
                        ⟨_, _, hCb32, hCa32, _, lShId, lShSu, lShCb, lShCa, lShUv⟩
                      rw [← vkab_bv64_mul_off shPtr s 32] at lShId lShSu lShCb lShCa lShUv
                      fsteps_straight; apply vkab_wp_ld32_eq (fperm% hMemS) lShCb
                      fsteps_straight; apply vkab_wp_ld32_eq (fperm% hMemS) lShCa
                      fsteps_straight; apply vkab_wp_ld32_eq (fperm% hMemS) lShId
                      fsteps_straight; fguard => _ _; · exact hF6.val mS
                      fsteps_straight; fguard => _ hCbLt; · exact hF6.val mS
                      fsteps_straight; fguard => _ hCaLt; · exact hF6.val mS
                      fsteps_straight; fguard => _ _; · exact hF6.val mS
                      have hCbN := vkab_u32_lt_nat hCb32 (by omega) hCbLt
                      have hCaN := vkab_u32_lt_nat hCa32 (by omega) hCaLt
                      obtain ⟨kbV, _, lKb⟩ :=
                        vkab_cadCell3Slots_load (fld := 13) hCbN (by omega) hMemS
                      obtain ⟨kaV, _, lKa⟩ :=
                        vkab_cadCell3Slots_load (fld := 13) hCaN (by omega) hMemS
                      rw [← vkab_u32_mul_off cPtr _ 64 hCb32] at lKb
                      rw [← vkab_u32_mul_off cPtr _ 64 hCa32] at lKa
                      fsteps_straight; apply vkab_wp_load32 lKb
                      fsteps_straight; apply vkab_wp_load32 lKa; fsteps_straight; fguard => _ _
                      · have hNOlt : nOut.toNat < sheets.length := by omega
                        obtain ⟨st0, st1, st2, hS2, hS3⟩ := vkab_cad_bf_store012 hNOlt
                          (BitVec.truncate 32 nOut) (BitVec.truncate 32 s)
                          (BitVec.ofNat 32 sh.surfId) (fperm% hMemS)
                        fsteps_straight; apply vkab_wp_store32 st0
                        fsteps_straight; apply vkab_wp_store32 st1
                        fsteps_straight; apply vkab_wp_ld32_eq (fperm% hS2) lShSu
                        fsteps_straight; apply vkab_wp_store32 st2
                        apply wp_join_group (ts := []) (P := fun () mJ =>
                          (VkabCadCell3SlotsWithBase cPtr base.length wits.length ⋆ RestHdr) mJ)
                        · rintro _J4 ⟨⟩ mJ hMemJ
                          obtain ⟨st6, hS7⟩ := vkab_u32x8Slots_store (fld := 6) hNOlt (by omega)
                            (BitVec.ofNat 32 sh.uvLoopId) (fperm% hMemJ)
                          obtain ⟨st7, hS8⟩ :=
                            vkab_u32x8Slots_store (fld := 7) hNOlt (by omega) 1#32 hS7
                          rw [← vkab_bv64_mul_off bfPtr nOut 32] at st6 st7 hS8
                          fsteps_straight; apply vkab_wp_ld32_eq (fperm% hMemJ) lShUv
                          fsteps_straight; apply vkab_wp_store32 st6
                          fsteps_straight; apply vkab_wp_store32_arg st7
                          dsimp only [Arg.val]; fsteps_straight; fjump
                          · rw [show (s + 1).toNat = s.toNat + 1 from hs1]; omega
                          · exact ⟨by rw [show (s + 1).toNat = s.toNat + 1 from hs1]; omega,
                                   by rw [show (nOut + 1).toNat = nOut.toNat + 1 from hNO1,
                                          show (s + 1).toNat = s.toNat + 1 from hs1]; omega,
                                   by fperm hS8⟩
                        · intro _J4 _hJ4; fsteps_straight; fguard => _ _
                          · obtain ⟨st3, st4, st5, hS6⟩ := vkab_cad_bf_store3 hNOlt
                              (BitVec.truncate 32 (BitVec.setWidth 64
                                (BitVec.ofNat 32 sh.cellBelow)))
                              (BitVec.truncate 32 (BitVec.setWidth 64
                                (BitVec.ofNat 32 sh.cellAbove))) 1#32 hS3
                            fsteps_straight; apply vkab_wp_store32 st3; fsteps_straight
                            apply vkab_wp_store32 st4; fsteps_straight
                            apply vkab_wp_store32_arg st5; dsimp only [Arg.val]
                            fsteps_straight; fjump; fperm hS6
                          · obtain ⟨st3, st4, st5, hS6⟩ := vkab_cad_bf_store3 hNOlt
                              (BitVec.truncate 32 (BitVec.setWidth 64
                                (BitVec.ofNat 32 sh.cellAbove)))
                              (BitVec.truncate 32 (BitVec.setWidth 64
                                (BitVec.ofNat 32 sh.cellBelow))) (0#32 - 1#32) hS3
                            fsteps_straight; apply vkab_wp_store32 st3; fsteps_straight
                            apply vkab_wp_store32 st4; fsteps_straight
                            apply vkab_wp_store32 st5; fsteps_straight; fjump; fperm hS6
                      · fsteps_straight; fjump
                        · rw [show (s + 1).toNat = s.toNat + 1 from hs1]; omega
                        · exact ⟨by rw [show (s + 1).toNat = s.toNat + 1 from hs1]; omega,
                                 by rw [show (s + 1).toNat = s.toNat + 1 from hs1]; omega, hMemS⟩
                    · obtain ⟨stBnd, hM1⟩ := vkab_word64Slots_one_store nOut
                        (fperm% hMemS : (VkabWord64Slots (outPtr + 32#64) 1 ⋆ _) mS)
                      obtain ⟨stKil, hM2⟩ := vkab_word64Slots_one_store killed
                        (fperm% hM1 : (VkabWord64Slots (outPtr + 40#64) 1 ⋆ _) _)
                      fsteps_straight; apply vkab_wp_store64 stBnd
                      fsteps_straight; apply vkab_wp_store64 stKil; fsteps_straight
                      have hFin := vkab_cad_finish_ok hRm (fperm% hM2)
                      exact hHold.val 1#64 _ (Or.inl rfl) (fun h => by omega)
                        (fun _ => ⟨nOut.toNat, killed.toNat, by omega, hKilledBd, hFin⟩)
    · intro _J2 _hJ2; fsteps_straight; fguard => hNshPos _
      · have := hShNe (vkab_nat_pos_of_bv_gt0 (by omega) hNshPos)
        fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMem0) lShP
        fsteps_straight; fguard => _ _; fsteps_straight; fjump; rfl
      · fsteps_straight; fjump; rfl
  · intro _J1 _hJ1; fsteps_straight; fguard => hNaPos _
    · have := hAdjNe (vkab_nat_pos_of_bv_gt0 (by omega) hNaPos)
      fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMem0) lAdjP
      fsteps_straight; fguard => _ _; fsteps_straight; fjump; rfl
    · fsteps_straight; fjump; rfl

#assert_std3 vkab_cad_escalate_regularize_wp

/-! ## 3. Function `19`: `brep_vkab_check_vertex_stars_wp` -/

private theorem vkab_star_sum_step (verts : List AtotalVertStarModel) {v : Nat}
    (hv : v < verts.length) :
    (verts.take (v + 1)).foldl (fun a x => a + x.incCount) 0 =
      (verts.take v).foldl (fun a x => a + x.incCount) 0 + (verts[v]'hv).incCount := by
  rw [List.take_succ_eq_append_getElem hv, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- 19. `brep_vkab_check_vertex_stars_wp` (triple/high-valence vertex-star link balance). -/
public theorem vkab_check_vertex_stars_wp (Γ : Env) :
    ∀ xs m Q X, vkabCheckVertexStarsSpec xs m Q X →
      Func.wp Γ brep_vkab_check_vertex_stars.body xs m Q X := by
  dsimp [brep_vkab_check_vertex_stars]
  rintro ⟨cPtr, nCells, shPtr, nSheets, svPtr, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, brep_vkab_check_vertex_stars_body]
  rcases hPre with ⟨hNull, hQ⟩ |
    ⟨hcNe, hshNe, hsvNe, cells, sheets, verts, incids, nBr, hCLen, hSLen, hCells, hSheets,
     ⟨vPtr, iPtr, hV58, hI58, hNb64, hvNe, hiNe, lvP, lnv, liP, lni, lnb, hVerts, hIncids⟩, hQ⟩
  · rcases hNull with rfl | rfl | rfl <;> (sym => fsteps_nogrp)
  have hHold : VkabHold (∀ rc : BitVec 64,
      (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 →
        0 < cells.length ∧ cells.length ≤ atotalMaxCells ∧
        0 < sheets.length ∧ sheets.length ≤ atotalMaxSheets ∧
        verts.length ≤ atotalMaxVerts ∧ incids.length ≤ atotalMaxIncids ∧
        verts.foldl (fun a v => a + v.incCount) 0 = incids.length) →
      Q (rc, ()) m) := ⟨hQ⟩
  clear hQ
  have hF6 : VkabHold (Q (6#64, ()) m) := ⟨hHold.val 6#64 (Or.inr rfl) (fun h => nomatch h)⟩
  fsteps_straight; fguard => _ _; fsteps_straight; fguard => _ _; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lnv
  fsteps_straight; apply vkab_wp_load64 lni
  fsteps_straight; apply vkab_wp_load64 lnb
  fsteps_straight; fguard => _ hNcPos; · exact hF6.val
  fsteps_straight; fguard => _ hNcLe; · exact hF6.val
  fsteps_straight; fguard => _ hNsPos; · exact hF6.val
  fsteps_straight; fguard => _ hNsLe; · exact hF6.val
  fsteps_straight; fguard => _ hNvLe; · exact hF6.val
  fsteps_straight; fguard => _ hNiLe; · exact hF6.val
  have hNcBd : 0 < cells.length ∧ cells.length ≤ atotalMaxCells := by
    have h1 : cells.length ≠ 0 := fun h => hNcPos (vkab_bv64_eq_ofNat (hCLen.symm.trans h))
    have : (16384 : BitVec 64).toNat = 16384 := rfl; unfold atotalMaxCells; omega
  have hNsBd : 0 < sheets.length ∧ sheets.length ≤ atotalMaxSheets := by
    have h1 : sheets.length ≠ 0 := fun h => hNsPos (vkab_bv64_eq_ofNat (hSLen.symm.trans h))
    have : (16384 : BitVec 64).toNat = 16384 := rfl; unfold atotalMaxSheets; omega
  have hNvBd : verts.length ≤ atotalMaxVerts := vkab_nat_le_of_le (by omega) hNvLe
  have hNiBd : incids.length ≤ atotalMaxIncids := vkab_nat_le_of_le (by omega) hNiLe
  apply wp_join_group (ts := []) (P := fun () mx => m = mx)
  · rintro _J1 ⟨⟩ _ rfl
    apply wp_join_group (ts := []) (P := fun () mx => m = mx)
    · rintro _J2 ⟨⟩ _ rfl
      fsteps_straight; apply vkab_wp_load64 lvP
      fsteps_straight; apply vkab_wp_load64 liP; fsteps_straight
      floop_inv
        (inv := fun (sumInc, v, ()) ml =>
          m = ml ∧ v.toNat ≤ verts.length ∧ sumInc.toNat ≤ incids.length ∧
          sumInc.toNat = (verts.take v.toNat).foldl (fun a x => a + x.incCount) 0)
        (μ := fun (_, v, ()) => verts.length - v.toNat)
      · fjump; exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, rfl⟩
      · rename_i ihV hvLe hSumLe hSumEq
        fsteps_straight; fguard => hvLt hvDone
        · rw [vkab_bv64_ofNat_toNat (by omega)] at hvLt
          have hv1 : (v + 1#64).toNat = v.toNat + 1 := vkab_bv64_add1_toNat (by omega)
          rcases hVerts v.toNat hvLt with ⟨_, _, hIf32, hIc32, lVid, lVal, lIf, lIc⟩
          rw [← vkab_bv64_mul_off vPtr v 32] at lVid lVal lIf lIc
          fsteps_straight; apply vkab_wp_load32 lIf; fsteps_straight; apply vkab_wp_load32 lIc
          fsteps_straight; apply vkab_wp_load32 lVid; fsteps_straight; fguard => _ _
          · exact hF6.val
          fsteps_straight; apply vkab_wp_load32 lVal; fsteps_straight; fguard => _ _
          · exact hF6.val
          fsteps_straight; fguard => _ hIfEq; · exact hF6.val
          fsteps_straight; fguard => _ hIcFit; · exact hF6.val
          let ifst := (verts[v.toNat]'hvLt).incFirst; let icnt := (verts[v.toNat]'hvLt).incCount
          have hIfToNat := vkab_bv32_zext64_toNat ifst hIf32
          have hIcToNat := vkab_bv32_zext64_toNat icnt hIc32
          have hIfN : ifst = sumInc.toNat := by
            have := congrArg BitVec.toNat hIfEq; rwa [hIfToNat] at this
          have hIfLeNi : (BitVec.setWidth 64 (BitVec.ofNat 32 ifst)).toNat ≤
              (BitVec.ofNat 64 incids.length).toNat := by
            rw [hIfToNat, vkab_bv64_ofNat_toNat (by omega)]; omega
          have hIcN : icnt ≤ incids.length - ifst := by
            rw [hIcToNat, vkab_bv64_sub_toNat hIfLeNi, vkab_bv64_ofNat_toNat (by omega),
              hIfToNat] at hIcFit; omega
          fsteps_straight
          floop_inv
            (inv := fun (j, ()) ml2 => m = ml2 ∧ j.toNat ≤ icnt)
            (μ := fun (j, ()) => icnt - j.toNat)
          · fjump; exact ⟨rfl, Nat.zero_le _⟩
          · rename_i ihJ hjLe
            fsteps_straight; fguard => hjLt _
            · rw [hIcToNat] at hjLt
              have hj1 : (j + 1#64).toNat = j.toNat + 1 := vkab_bv64_add1_toNat (by omega)
              have hIdxLt : ifst + j.toNat < incids.length := by omega
              have hIdxOff : iPtr + (BitVec.setWidth 64 (BitVec.ofNat 32 ifst) + j) * 32#64 =
                  iPtr + BitVec.ofNat 64 (32 * (ifst + j.toNat)) := by
                rw [vkab_bv64_add_mul_off, hIfToNat]; omega
              rcases hIncids (ifst + j.toNat) hIdxLt with
                ⟨_, _, hSh32, _, hPr32, lIVid, lIBr, lISh, lIDir, lIPr⟩
              rw [← hIdxOff] at lIVid lIBr lISh lIDir lIPr
              fsteps_straight; apply vkab_wp_load32 lISh
              fsteps_straight; apply vkab_wp_load32 lIBr
              fsteps_straight; apply vkab_wp_load32 lIDir
              fsteps_straight; apply vkab_wp_load32 lIPr
              fsteps_straight; apply vkab_wp_load32 lIVid
              fsteps_straight; fguard => _ _; · exact hF6.val
              fsteps_straight; fguard => _ _; · exact hF6.val
              fsteps_straight; fguard => _ hShLt; · exact hF6.val
              fsteps_straight; fguard => _ _; · exact hF6.val
              fsteps_straight; fguard => _ hPrLt; · exact hF6.val
              fsteps_straight; fguard => _ _; · exact hF6.val
              have hShN : (incids[ifst + j.toNat]'hIdxLt).sheetId < sheets.length := by
                rw [vkab_bv32_zext64_toNat _ hSh32, ← hSLen] at hShLt; omega
              have hPrN : (incids[ifst + j.toNat]'hIdxLt).pairIdx < icnt := by
                rw [vkab_bv32_zext64_toNat _ hPr32, hIcToNat] at hPrLt; omega
              rcases hSheets _ hShN with ⟨_, _, hCb32, hCa32, _, _, _, lShCb, lShCa, _⟩
              rw [← vkab_u32_mul_off shPtr _ 32 hSh32] at lShCb lShCa
              fsteps_straight; apply vkab_wp_load32 lShCb
              fsteps_straight; apply vkab_wp_load32 lShCa
              fsteps_straight; fguard => _ hCbLt; · exact hF6.val
              fsteps_straight; fguard => _ hCaLt; · exact hF6.val
              have hCbN : (sheets[(incids[ifst + j.toNat]'hIdxLt).sheetId]'hShN).cellBelow <
                  cells.length := by
                rw [vkab_bv32_zext64_toNat _ hCb32, ← hCLen] at hCbLt; omega
              have hCaN : (sheets[(incids[ifst + j.toNat]'hIdxLt).sheetId]'hShN).cellAbove <
                  cells.length := by
                rw [vkab_bv32_zext64_toNat _ hCa32, ← hCLen] at hCaLt; omega
              rcases hCells _ hCbN with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, lCbKp, _, _⟩
              rcases hCells _ hCaN with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, lCaKp, _, _⟩
              rw [← vkab_u32_mul_off cPtr _ 64 hCb32] at lCbKp
              rw [← vkab_u32_mul_off cPtr _ 64 hCa32] at lCaKp
              fsteps_straight
              apply wp_join_group (ts := []) (P := fun () mx => m = mx)
              · rintro _Jk ⟨⟩ _ rfl
                fsteps_straight; fjump
                · rw [show (j + 1).toNat = j.toNat + 1 from hj1]; omega
                · exact ⟨rfl, by rw [show (j + 1).toNat = j.toNat + 1 from hj1]; omega⟩
              · intro _Jk _hJk
                fsteps_straight; apply vkab_wp_load32 lCbKp
                fsteps_straight; apply vkab_wp_load32 lCaKp
                fsteps_straight; fguard => _ _
                · have hPidxLt : ifst + (incids[ifst + j.toNat]'hIdxLt).pairIdx < incids.length :=
                    by omega
                  have hPidxOff : iPtr + (BitVec.setWidth 64 (BitVec.ofNat 32 ifst) +
                        BitVec.setWidth 64 (BitVec.ofNat 32
                          (incids[ifst + j.toNat]'hIdxLt).pairIdx)) * 32#64 =
                      iPtr + BitVec.ofNat 64
                        (32 * (ifst + (incids[ifst + j.toNat]'hIdxLt).pairIdx)) := by
                    rw [vkab_bv64_add_mul_off, hIfToNat, vkab_bv32_zext64_toNat _ hPr32]
                    rw [hIfToNat, vkab_bv32_zext64_toNat _ hPr32]; omega
                  rcases hIncids _ hPidxLt with ⟨_, _, _, _, _, _, _, lPSh, lPDir, lPPr⟩
                  rw [← hPidxOff] at lPSh lPDir lPPr
                  fsteps_straight; apply vkab_wp_load32 lPPr; fsteps_straight; fguard => _ _
                  · exact hF6.val
                  fsteps_straight; apply vkab_wp_load32 lPSh; fsteps_straight; fguard => _ _
                  · exact hF6.val
                  fsteps_straight; apply vkab_wp_load32 lPDir; fsteps_straight; fguard => _ _
                  · exact hF6.val
                  fsteps_straight; fjump; rfl
                · fsteps_straight; fjump; rfl
            · have hSumAdd : (sumInc + BitVec.setWidth 64 (BitVec.ofNat 32 icnt)).toNat =
                  sumInc.toNat + icnt := by
                rw [BitVec.toNat_add, hIcToNat, Nat.mod_eq_of_lt (by omega)]
              fsteps_straight; fjump
              · rw [show (v + 1).toNat = v.toNat + 1 from hv1]; omega
              · rw [show (v + 1).toNat = v.toNat + 1 from hv1, hSumAdd,
                  vkab_star_sum_step verts hvLt, ← hSumEq]
                exact ⟨rfl, by omega, by omega, rfl⟩
        · rw [vkab_bv64_ofNat_toNat (by omega)] at hvDone
          have hvEnd : v.toNat = verts.length := by omega
          fsteps_straight; fguard => _ hEqNi; · exact hF6.val
          have hSumEnd : sumInc.toNat = incids.length := by
            have := congrArg BitVec.toNat hEqNi; rwa [vkab_bv64_ofNat_toNat (by omega)] at this
          rw [hvEnd, List.take_of_length_le (Nat.le_refl _)] at hSumEq
          exact hHold.val 1#64 (Or.inl rfl) fun _ =>
            ⟨hNcBd.1, hNcBd.2, hNsBd.1, hNsBd.2, hNvBd, hNiBd, hSumEq.symm.trans hSumEnd⟩
    · intro _J2 _hJ2; fsteps_straight; fguard => hNiPos _
      · have := hiNe (vkab_nat_pos_of_bv_gt0 (by omega) hNiPos)
        fsteps_straight; apply vkab_wp_load64 liP; fsteps_straight; fguard => _ _
        fsteps_straight; fjump; rfl
      · fsteps_straight; fjump; rfl
  · intro _J1 _hJ1; fsteps_straight; fguard => hNvPos _
    · have := hvNe (vkab_nat_pos_of_bv_gt0 (by omega) hNvPos)
      fsteps_straight; apply vkab_wp_load64 lvP; fsteps_straight; fguard => _ _
      fsteps_straight; fjump; rfl
    · fsteps_straight; fjump; rfl

#assert_std3 vkab_check_vertex_stars_wp

/-! ## 4. Function `20`: `brep_vkab_emit_toponames_wp` -/

private theorem vkab_topoNameSlots_append (base : BitVec 64) (a b : Nat) :
    VkabTopoNameSlots base (a + b) =
      (VkabTopoNameSlots base a ⋆ VkabTopoNameSlots (base + BitVec.ofNat 64 (48 * a)) b) := by
  induction a generalizing base with
  | zero =>
    simp only [Nat.zero_add, Nat.mul_zero, BitVec.add_zero, VkabTopoNameSlots]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ k ih =>
    rw [Nat.succ_add]; simp only [VkabTopoNameSlots]
    rw [ih (base + 48#64)]
    have hptr : base + 48#64 + BitVec.ofNat 64 (48 * k) =
        base + BitVec.ofNat 64 (48 * (k + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkab_topoNameArrayAt_append (base : BitVec 64)
    (xs ys : List VkabTopoNameModel) :
    VkabTopoNameArrayAt base (xs ++ ys) =
      (VkabTopoNameArrayAt base xs ⋆
       VkabTopoNameArrayAt (base + BitVec.ofNat 64 (48 * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero, VkabTopoNameArrayAt]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, VkabTopoNameArrayAt]
    rw [ih (base + 48#64)]
    have hptr : base + 48#64 + BitVec.ofNat 64 (48 * rest.length) =
        base + BitVec.ofNat 64 (48 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkab_word64Slots_split6_eq (p : BitVec 64) :
    VkabWord64Slots p 6 =
      (VkabWord64Slots p 1 ⋆ VkabWord64Slots (p + 8#64) 1 ⋆ VkabWord64Slots (p + 16#64) 1 ⋆
       VkabWord64Slots (p + 24#64) 1 ⋆ VkabWord64Slots (p + 32#64) 1 ⋆
       VkabWord64Slots (p + 40#64) 1) := by
  funext m
  simp only [VkabWord64Slots, BitVec.add_assoc,
    show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl,
    show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl,
    show (24#64 : BitVec 64) + 8#64 = 32#64 from rfl,
    show (32#64 : BitVec 64) + 8#64 = 40#64 from rfl]
  exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkab_topoName_slot_store6 {p : BitVec 64} (w0 w1 w2 w3 w4 w5 : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((fun mx => ∃ ws : List (BitVec 64), ws.length = 6 ∧ array64 p ws mx) ⋆ R) m) :
    let m1 := storeMem m i64 p w0
    let m2 := storeMem m1 i64 (p + 8#64) w1
    let m3 := storeMem m2 i64 (p + 16#64) w2
    let m4 := storeMem m3 i64 (p + 24#64) w3
    let m5 := storeMem m4 i64 (p + 32#64) w4
    let m6 := storeMem m5 i64 (p + 40#64) w5
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    (array64 p [w0, w1, w2, w3, w4, w5] ⋆ R) m6 := by
  obtain ⟨m1, m2, hu, hdj, ⟨ws, hw6, hArr⟩, hRest⟩ := sep_iff.mp hm
  have hS : (VkabWord64Slots p 6 ⋆ R) m := by
    have := vkab_word64Slots_of_array64 (sep_iff.mpr ⟨m1, m2, hu, hdj, hArr, hRest⟩)
    rwa [hw6] at this
  rw [vkab_word64Slots_split6_eq p] at hS
  obtain ⟨s0, hm1⟩ := vkab_word64Slots_one_store w0 (fperm% hS : (VkabWord64Slots p 1 ⋆ _) m)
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
  refine ⟨s0, s1, s2, s3, s4, s5, ?_⟩
  simp only [array64, show (8 : BitVec 64) = 8#64 from rfl, BitVec.add_assoc,
    show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl,
    show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl,
    show (24#64 : BitVec 64) + 8#64 = 32#64 from rfl,
    show (32#64 : BitVec 64) + 8#64 = 40#64 from rfl]
  fperm hm6

private theorem vkab_bv64_xor_bit (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 b = BitVec.ofNat 64 (a ^^^ b) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> decide

private theorem vkab_emitTopoNames_step (op : Nat) (srcs : List VkabTopoNameModel)
    (isVoids : List Nat) {i : Nat} (hi : i < srcs.length) :
    let s := srcs[i]'hi
    let iv := isVoids.getD i 0
    let df := if op = 2 ∧ s.srcSolid = 1 then 1 else 0
    (vkabEmitTopoNames op srcs isVoids).take (i + 1) =
      (vkabEmitTopoNames op srcs isVoids).take i ++
        [{ s with orientBit := (s.orientBit ^^^ df) ^^^ iv }] := by
  have hiE : i < (vkabEmitTopoNames op srcs isVoids).length := by
    simp [vkabEmitTopoNames, hi]
  rw [List.take_succ_eq_append_getElem hiE]
  congr 1; simp only [vkabEmitTopoNames, List.getElem_map, List.getElem_range]
  have hgi : srcs.getD i default = srcs[i]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  rw [hgi]

/-- 20. `brep_vkab_emit_toponames_wp` (persistent `TopoName` emitter with `DIFF`/`WR5` parity). -/
public theorem vkab_emit_toponames_wp (Γ : Env) :
    ∀ xs m Q X, vkabEmitTopoNamesSpec xs m Q X →
      Func.wp Γ brep_vkab_emit_toponames.body xs m Q X := by
  dsimp [brep_vkab_emit_toponames]
  rintro ⟨linPtr, op, outPtr, cap, cntPtr, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, brep_vkab_emit_toponames_body]
  rcases hPre with ⟨hNull, hQ⟩ |
    ⟨hLinNe, hOutNe, hCntNe, srcs, isVoids, R, hLin0, hRLin, hSlots, hQ⟩
  · rcases hNull with rfl | rfl | rfl <;> (sym => fsteps_nogrp)
  have hHold : VkabHold (∀ (rc : BitVec 64) (m' : Mem 64),
      (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
      (op.toNat ≤ 2 ∧ srcs.length > cap.toNat ∧ srcs.length ≤ vkabMaxCount →
        rc = 5#64 ∧ m' = m) →
      (op.toNat ≤ 2 ∧ srcs.length ≤ cap.toNat →
        (rc = 1#64 ↔ VkabLineageValid srcs isVoids) ∧
        (rc = 1#64 →
          (VkabTopoNameArrayAt outPtr (vkabEmitTopoNames op.toNat srcs isVoids) ⋆
           cell64 cntPtr (BitVec.ofNat 64 srcs.length) ⋆ R) m')) →
      Q (rc, ()) m') := ⟨hQ⟩
  clear hQ
  rcases hLin0 with ⟨sPtr0, vPtr0, hLen57, hVLen, hSVNe, lsP0, lvP0, ln0, hSrcs0⟩
  fsteps_straight; fguard => _ _; fsteps_straight; fguard => _ _; fsteps_straight; fguard => _ _
  fsteps_straight; fguard => hOpGt hOpLe
  · exact hHold.val 6#64 m (Or.inr (Or.inr rfl))
      (fun h => by have : (2 : BitVec 64).toNat = 2 := rfl; omega)
      (fun h => by have : (2 : BitVec 64).toNat = 2 := rfl; omega)
  have hOp2 : op.toNat ≤ 2 := by have : (2 : BitVec 64).toNat = 2 := rfl; omega
  fsteps_straight; apply vkab_wp_load64 ln0
  fsteps_straight; fguard => hNGt hNLe
  · have hGtMax : vkabMaxCount < srcs.length := by
      rw [vkab_bv64_ofNat_toNat (by omega)] at hNGt
      have : (16384 : BitVec 64).toNat = 16384 := rfl; unfold vkabMaxCount; omega
    exact hHold.val 6#64 m (Or.inr (Or.inr rfl)) (fun h => by omega)
      (fun _ => ⟨⟨(fun h => nomatch h), (fun hv => by have := hv.1; omega)⟩, fun h => nomatch h⟩)
  have hNMax : srcs.length ≤ vkabMaxCount := vkab_nat_le_of_le (by omega) hNLe
  fsteps_straight; fguard => hCapLt hCapGe
  · exact hHold.val 5#64 m (Or.inr (Or.inl rfl)) (fun _ => ⟨rfl, rfl⟩)
      (fun h => by rw [vkab_bv64_ofNat_toNat (by omega)] at hCapLt; omega)
  have hCapOk : srcs.length ≤ cap.toNat := by
    rw [vkab_bv64_ofNat_toNat (by omega)] at hCapGe; omega
  have hMemSl := hSlots hCapOk
  obtain ⟨mO, mR, huR, hdjR, hO, hRm⟩ := sep_iff.mp
    (fperm% hMemSl : ((VkabTopoNameSlots outPtr srcs.length ⋆ VkabWord64Slots cntPtr 1) ⋆ R) m)
  have hMemEq : (VkabTopoNameSlots outPtr srcs.length ⋆ VkabWord64Slots cntPtr 1 ⋆ Eq mR) m := by
    have h1 : ((VkabTopoNameSlots outPtr srcs.length ⋆ VkabWord64Slots cntPtr 1) ⋆ Eq mR) m :=
      sep_iff.mpr ⟨mO, mR, huR, hdjR, hO, rfl⟩
    fperm h1
  rcases hRLin mR hRm with ⟨sPtr, vPtr, _, _, hSVNeR, lsP, lvP, _, hSrcs⟩
  have hF6Invalid : VkabHold (∀ mx, ¬ VkabLineageValid srcs isVoids → Q (6#64, ()) mx) :=
    ⟨fun mx hNot => hHold.val 6#64 mx (Or.inr (Or.inr rfl)) (fun h => by omega)
      (fun _ => ⟨⟨(fun h => nomatch h), (fun hv => absurd hv hNot)⟩, fun h => nomatch h⟩)⟩
  apply wp_join_group (ts := []) (P := fun () mx => m = mx)
  · rintro _J0 ⟨⟩ _ rfl
    fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemEq) lsP)
    fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemEq) lvP)
    fsteps_straight
    let emitted := vkabEmitTopoNames op.toNat srcs isVoids
    floop_inv
      (inv := fun (i, ()) ml =>
        ∃ (hiLe : i.toNat ≤ srcs.length),
          (∀ (k : Nat) (hk : k < i.toNat),
            let hk' : k < srcs.length := Nat.lt_of_lt_of_le hk hiLe
            let sk := srcs[k]'hk'
            sk.srcSolid ≤ 2 ∧ sk.orientBit ≤ 1 ∧ isVoids.getD k 0 ≤ 1 ∧
            ∀ (j : Nat) (hj : j < k),
              let sj := srcs[j]'(Nat.lt_trans hj hk')
              ¬ (sj.srcSolid = sk.srcSolid ∧ sj.srcFace = sk.srcFace ∧ sj.patchId = sk.patchId)) ∧
          (VkabTopoNameArrayAt outPtr (emitted.take i.toNat) ⋆
           VkabTopoNameSlots (outPtr + BitVec.ofNat 64 (48 * i.toNat)) (srcs.length - i.toNat) ⋆
           VkabWord64Slots cntPtr 1 ⋆ Eq mR) ml)
      (μ := fun (i, ()) => srcs.length - i.toNat)
    · fjump
      refine ⟨Nat.zero_le _, fun _ hk => by simp at hk, ?_⟩
      simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, VkabTopoNameArrayAt,
        Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
      fperm hMemEq
    · rename_i ml ihI hiLe hPrevOk hMemI
      fsteps_straight; fguard => hiLt hiDone
      · rw [vkab_bv64_ofNat_toNat (by omega)] at hiLt
        have hi1 : (i + 1#64).toNat = i.toNat + 1 := vkab_bv64_add1_toNat (by omega)
        let si := srcs[i.toNat]'hiLt; let ivi := isVoids.getD i.toNat 0
        rcases hSrcs i.toNat hiLt with
          ⟨⟨hSs64, hSf64, hSp64, hBr64, hPid64, hOb64, lSs, lSf, lSp, lBr, lPid, lOb⟩,
           hIv64, lIv⟩
        have hSOff := vkab_bv64_mul_off sPtr i 48
        have hVOff := vkab_bv64_mul_off vPtr i 8
        have hOOff := vkab_bv64_mul_off outPtr i 48
        rw [← hSOff] at lSs lSf lSp lBr lPid lOb; rw [← hVOff] at lIv
        fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemI) lSs)
        fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemI) lSf)
        fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemI) lSp)
        fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemI) lBr)
        fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemI) lPid)
        fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemI) lOb)
        fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemI) lIv)
        fsteps_straight; fguard => hSsGt hSsLe
        · exact hF6Invalid.val ml fun hV => by
            have := (hV.2.2 i.toNat hiLt).1; rw [vkab_bv64_ofNat_toNat hSs64] at hSsGt
            have : (2 : BitVec 64).toNat = 2 := rfl; omega
        fsteps_straight; fguard => hObGt hObLe
        · exact hF6Invalid.val ml fun hV => by
            have := (hV.2.2 i.toNat hiLt).2.1; rw [vkab_bv64_ofNat_toNat hOb64] at hObGt
            have : (1 : BitVec 64).toNat = 1 := rfl; omega
        fsteps_straight; fguard => hIvGt hIvLe
        · exact hF6Invalid.val ml fun hV => by
            have := (hV.2.2 i.toNat hiLt).2.2.1; rw [vkab_bv64_ofNat_toNat hIv64] at hIvGt
            have : (1 : BitVec 64).toNat = 1 := rfl; omega
        have hSs2 : si.srcSolid ≤ 2 := vkab_nat_le_of_le hSs64 hSsLe
        have hOb1 : si.orientBit ≤ 1 := vkab_nat_le_of_le hOb64 hObLe
        have hIv1 : ivi ≤ 1 := vkab_nat_le_of_le hIv64 hIvLe
        fsteps_straight
        floop_inv
          (inv := fun (j, ()) ml2 =>
            ml = ml2 ∧ ∃ (hjLe : j.toNat ≤ i.toNat),
              ∀ (k : Nat) (hk : k < j.toNat),
                let sk := srcs[k]'(Nat.lt_trans (Nat.lt_of_lt_of_le hk hjLe) hiLt)
                ¬ (sk.srcSolid = si.srcSolid ∧ sk.srcFace = si.srcFace ∧ sk.patchId = si.patchId))
          (μ := fun (j, ()) => i.toNat - j.toNat)
        · fjump; exact ⟨rfl, Nat.zero_le _, fun _ hk => by simp at hk⟩
        · rename_i ihJ hjLe hNoDup
          fsteps_straight; fguard => hjLt hjDone
          · have hj1 : (j + 1#64).toNat = j.toNat + 1 := vkab_bv64_add1_toNat (by omega)
            have hjSLt : j.toNat < srcs.length := by omega
            rcases hSrcs j.toNat hjSLt with
              ⟨⟨hJss64, hJsf64, _, _, hJpid64, _, lJss, lJsf, _, _, lJpid, _⟩, _, _⟩
            rw [← vkab_bv64_mul_off sPtr j 48] at lJss lJsf lJpid
            fsteps_straight
            apply wp_join_group (ts := []) (P := fun () mx =>
              ml = mx ∧
              ¬ ((srcs[j.toNat]'hjSLt).srcSolid = si.srcSolid ∧
                 (srcs[j.toNat]'hjSLt).srcFace = si.srcFace ∧
                 (srcs[j.toNat]'hjSLt).patchId = si.patchId))
            · rintro _Jdp ⟨⟩ _ ⟨rfl, hNotEqJ⟩
              fsteps_straight; fjump
              · rw [show (j + 1).toNat = j.toNat + 1 from hj1]; omega
              · refine ⟨rfl, by rw [show (j + 1).toNat = j.toNat + 1 from hj1]; omega,
                  fun k hk => ?_⟩
                rw [show (j + 1).toNat = j.toNat + 1 from hj1] at hk
                by_cases hkj : k = j.toNat
                · subst hkj; exact hNotEqJ
                · exact hNoDup k (by omega)
            · intro _Jdp _hJdp
              fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI) lJss
              fsteps_straight; fguard => hEqSs hNeSs
              · fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI) lJsf
                fsteps_straight; fguard => hEqSf hNeSf
                · fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI) lJpid
                  fsteps_straight; fguard => hEqPid hNePid
                  · have h1 : (srcs[j.toNat]'hjSLt).srcSolid = si.srcSolid := by
                      have := congrArg BitVec.toNat hEqSs
                      rwa [vkab_bv64_ofNat_toNat hJss64, vkab_bv64_ofNat_toNat hSs64] at this
                    have h2 : (srcs[j.toNat]'hjSLt).srcFace = si.srcFace := by
                      have := congrArg BitVec.toNat hEqSf
                      rwa [vkab_bv64_ofNat_toNat hJsf64, vkab_bv64_ofNat_toNat hSf64] at this
                    have h3 : (srcs[j.toNat]'hjSLt).patchId = si.patchId := by
                      have := congrArg BitVec.toNat hEqPid
                      rwa [vkab_bv64_ofNat_toNat hJpid64, vkab_bv64_ofNat_toNat hPid64] at this
                    exact hF6Invalid.val ml fun hV =>
                      (hV.2.2 i.toNat hiLt).2.2.2 j.toNat hjLt ⟨h1, h2, h3⟩
                  · fsteps_straight; fjump; exact ⟨rfl, fun hEq => hNePid (by rw [hEq.2.2])⟩
                · fsteps_straight; fjump; exact ⟨rfl, fun hEq => hNeSf (by rw [hEq.2.1])⟩
              · fsteps_straight; fjump; exact ⟨rfl, fun hEq => hNeSs (by rw [hEq.1])⟩
          · have hjEq : j.toNat = i.toNat := by omega
            let df : Nat := if op.toNat = 2 ∧ si.srcSolid = 1 then 1 else 0
            apply wp_join_group (ts := [i64])
              (P := fun (dfBv, ()) mx => ml = mx ∧ dfBv = BitVec.ofNat 64 df)
            · rintro _Jdf ⟨dfBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
              have hRem : srcs.length - i.toNat = 1 + (srcs.length - (i.toNat + 1)) := by omega
              rw [hRem, vkab_topoNameSlots_append] at hMemI
              simp only [VkabTopoNameSlots] at hMemI
              have hNextO : outPtr + BitVec.ofNat 64 (48 * i.toNat) + BitVec.ofNat 64 (48 * 1) =
                  outPtr + BitVec.ofNat 64 (48 * (i.toNat + 1)) := by
                rw [BitVec.add_assoc]; congr 1; wnf_omega
              rw [hNextO] at hMemI
              have hDf1 : df ≤ 1 := by dsimp only [df]; split <;> omega
              have hXor1 : BitVec.ofNat 64 si.orientBit ^^^ BitVec.ofNat 64 df =
                  BitVec.ofNat 64 (si.orientBit ^^^ df) := vkab_bv64_xor_bit _ _ hOb1 hDf1
              have hObDf1 : si.orientBit ^^^ df ≤ 1 := by
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hOb1 with h1 | h1 <;>
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hDf1 with h2 | h2 <;> simp [h1, h2]
              have hXor2 : BitVec.ofNat 64 si.orientBit ^^^ BitVec.ofNat 64 df ^^^
                  BitVec.ofNat 64 ivi = BitVec.ofNat 64 ((si.orientBit ^^^ df) ^^^ ivi) := by
                rw [hXor1]; exact vkab_bv64_xor_bit _ _ hObDf1 hIv1
              have hObFin1 : (si.orientBit ^^^ df) ^^^ ivi ≤ 1 := by
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hObDf1 with h1 | h1 <;>
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hIv1 with h2 | h2 <;> simp [h1, h2]
              obtain ⟨s0, s1, s2, s3, s4, s5, hMemN⟩ :=
                vkab_topoName_slot_store6
                  (BitVec.ofNat 64 si.srcSolid) (BitVec.ofNat 64 si.srcFace)
                  (BitVec.ofNat 64 si.ssiPartner) (BitVec.ofNat 64 si.branchId)
                  (BitVec.ofNat 64 si.patchId)
                  (BitVec.ofNat 64 si.orientBit ^^^ BitVec.ofNat 64 df ^^^ BitVec.ofNat 64 ivi)
                  (fperm% hMemI : ((fun mx => ∃ ws : List (BitVec 64), ws.length = 6 ∧
                    array64 (outPtr + BitVec.ofNat 64 (48 * i.toNat)) ws mx) ⋆ _) ml)
              rw [← hOOff] at s0 s1 s2 s3 s4 s5 hMemN
              fsteps_straight; apply vkab_wp_store64 s0; fsteps_straight; apply vkab_wp_store64 s1
              fsteps_straight; apply vkab_wp_store64 s2; fsteps_straight; apply vkab_wp_store64 s3
              fsteps_straight; apply vkab_wp_store64 s4; fsteps_straight; apply vkab_wp_store64 s5
              fsteps_straight; fjump
              · rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega
              · rw [show (i + 1).toNat = i.toNat + 1 from hi1]
                refine ⟨by omega, fun k hk => ?_, ?_⟩
                · by_cases hki : k = i.toNat
                  · subst hki; exact ⟨hSs2, hOb1, hIv1, fun j' hj' => hNoDup j' (by omega)⟩
                  · exact hPrevOk k (by omega)
                · have hILeEm : i.toNat ≤ emitted.length := by
                    simp [emitted, vkabEmitTopoNames]; omega
                  rw [vkab_emitTopoNames_step op.toNat srcs isVoids hiLt,
                    vkab_topoNameArrayAt_append, List.length_take_of_le hILeEm]
                  simp only [VkabTopoNameArrayAt]
                  have hMemN' := vkab_array64_addr_eq hOOff hMemN
                  obtain ⟨mA, mB, huA, hdjA, hArr6, hRestA⟩ := sep_iff.mp hMemN'
                  rw [hXor2] at hArr6
                  have hOb64' : (si.orientBit ^^^ df) ^^^ ivi < 2 ^ 64 :=
                    Nat.lt_of_le_of_lt hObFin1 (by decide)
                  have hTn : (VkabTopoNameAt (outPtr + BitVec.ofNat 64 (48 * i.toNat))
                      { si with orientBit := (si.orientBit ^^^ df) ^^^ ivi } ⋆ _) _ :=
                    sep_iff.mpr ⟨mA, mB, huA, hdjA,
                      ⟨hSs64, hSf64, hSp64, hBr64, hPid64, hOb64', hArr6⟩, hRestA⟩
                  fperm hTn
            · intro _Jdf _hJdf
              fsteps_straight; fguard => hOpEq2 hOpNe2
              · have ho2 : op.toNat = 2 := congrArg BitVec.toNat hOpEq2
                fsteps_straight; fguard => hSsEq1 hSsNe1
                · have hs1 : si.srcSolid = 1 := by
                    have := congrArg BitVec.toNat hSsEq1
                    rwa [vkab_bv64_ofNat_toNat hSs64] at this
                  fsteps_straight; fjump; exact ⟨rfl, by simp [df, ho2, hs1]⟩
                · have hs1 : si.srcSolid ≠ 1 := fun h => hSsNe1 (by rw [h])
                  fsteps_straight; fjump; exact ⟨rfl, by simp [df, hs1]⟩
              · have ho2 : op.toNat ≠ 2 := fun h => hOpNe2 (vkab_bv64_eq_ofNat h)
                fsteps_straight; fjump; exact ⟨rfl, by simp [df, ho2]⟩
      · rw [vkab_bv64_ofNat_toNat (by omega)] at hiDone
        have hiEnd : i.toNat = srcs.length := by omega
        rw [hiEnd, Nat.sub_self, List.take_of_length_le (by simp [emitted, vkabEmitTopoNames])]
          at hMemI
        simp only [VkabTopoNameSlots] at hMemI
        obtain ⟨stCnt, hMFin⟩ := vkab_word64Slots_one_store (BitVec.ofNat 64 srcs.length)
          (fperm% hMemI : (VkabWord64Slots cntPtr 1 ⋆ _) ml)
        fsteps_straight; apply vkab_wp_store64 stCnt; fsteps_straight
        have hLinValid : VkabLineageValid srcs isVoids :=
          ⟨hNMax, hVLen, fun k hk => hPrevOk k (by omega)⟩
        have hThaw := vkab_thaw_eq hRm (fperm% hMFin :
          ((VkabTopoNameArrayAt outPtr emitted ⋆
            cell64 cntPtr (BitVec.ofNat 64 srcs.length)) ⋆ Eq mR) _)
        exact hHold.val 1#64 _ (Or.inl rfl) (fun h => by omega)
          (fun _ => ⟨⟨fun _ => hLinValid, fun _ => rfl⟩, fun _ => hThaw⟩)
  · intro _J0 _hJ0; fsteps_straight; fguard => hNPos _
    · obtain ⟨hsNe, hvNe⟩ := hSVNeR (vkab_nat_pos_of_bv_gt0 (by omega) hNPos)
      fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemEq) lsP)
      fsteps_straight; fguard => _ _
      fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemEq) lvP)
      fsteps_straight; fguard => _ _; fsteps_straight; fjump; rfl
    · fsteps_straight; fjump; rfl

#assert_std3 vkab_emit_toponames_wp

end LeanQbe.T.Examples.BRep.Proofs
