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
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolCadWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolShellWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolPackGeomWp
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
# FrameCalc V2.10 StepV3 Descriptor Packer & Orchestrator WP Proofs (`25`–`26`)
  (`BRep/Proofs/VKernelAnalyticBoolPackWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 450` lines) Tier-1 WP proofs for:
25. `vkab_pack_step_v3_desc_wp` — exact `iff` (`VkabShellConesOk`) & exact
    `(VkabStepV3PackedSceneAt descPtr sh stepFlags.toNat ⋆ R) m'` bridging directly to Stage V4b!
26. `vkab_run_analytic_bool_wp` — full CPS top-level verified Boolean orchestrator.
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

/-! ## 1. Exact Prefix-Advancing Topology & Descriptor Array Helpers -/

private theorem vkab_stepHeArrayAt_append (base : BitVec 64)
    (xs ys : List VkabStepHeModel) :
    VkabStepHeArrayAt base (xs ++ ys) =
      (VkabStepHeArrayAt base xs ⋆
       VkabStepHeArrayAt (base + BitVec.ofNat 64 (32 * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero, VkabStepHeArrayAt]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, VkabStepHeArrayAt]; rw [ih (base + 32#64)]
    have hptr : base + 32#64 + BitVec.ofNat 64 (32 * rest.length) =
        base + BitVec.ofNat 64 (32 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkab_stepLoopArrayAt_append (base : BitVec 64)
    (xs ys : List VkabStepLoopModel) :
    VkabStepLoopArrayAt base (xs ++ ys) =
      (VkabStepLoopArrayAt base xs ⋆
       VkabStepLoopArrayAt (base + BitVec.ofNat 64 (16 * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero,
      VkabStepLoopArrayAt]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, VkabStepLoopArrayAt]; rw [ih (base + 16#64)]
    have hptr : base + 16#64 + BitVec.ofNat 64 (16 * rest.length) =
        base + BitVec.ofNat 64 (16 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkab_stepFaceArrayAt_append (base : BitVec 64)
    (xs ys : List VkabStepFaceModel) :
    VkabStepFaceArrayAt base (xs ++ ys) =
      (VkabStepFaceArrayAt base xs ⋆
       VkabStepFaceArrayAt (base + BitVec.ofNat 64 (128 * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero,
      VkabStepFaceArrayAt]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, VkabStepFaceArrayAt]; rw [ih (base + 128#64)]
    have hptr : base + 128#64 + BitVec.ofNat 64 (128 * rest.length) =
        base + BitVec.ofNat 64 (128 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkab_stepShellArrayAt_append (base : BitVec 64)
    (xs ys : List VkabStepShellModel) :
    VkabStepShellArrayAt base (xs ++ ys) =
      (VkabStepShellArrayAt base xs ⋆
       VkabStepShellArrayAt (base + BitVec.ofNat 64 (32 * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero,
      VkabStepShellArrayAt]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, VkabStepShellArrayAt]; rw [ih (base + 32#64)]
    have hptr : base + 32#64 + BitVec.ofNat 64 (32 * rest.length) =
        base + BitVec.ofNat 64 (32 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkab_stepSolidArrayAt_append (base : BitVec 64)
    (xs ys : List VkabStepSolidModel) :
    VkabStepSolidArrayAt base (xs ++ ys) =
      (VkabStepSolidArrayAt base xs ⋆
       VkabStepSolidArrayAt (base + BitVec.ofNat 64 (16 * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero,
      VkabStepSolidArrayAt]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, VkabStepSolidArrayAt]; rw [ih (base + 16#64)]
    have hptr : base + 16#64 + BitVec.ofNat 64 (16 * rest.length) =
        base + BitVec.ofNat 64 (16 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkab_u32x8Slot_write_exact {p : BitVec 64}
    (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 32) {P : Mem 64 → Prop} {mR m : Mem 64}
    (hm : ((fun mx => ∃ ws : List (BitVec 32), ws.length = 8 ∧ array (t := i32) p ws mx) ⋆
      (P ⋆ Eq mR)) m) :
    let m1 := storeMem m i32 p v0; let m2 := storeMem m1 i32 (p + 4#64) v1
    let m3 := storeMem m2 i32 (p + 8#64) v2; let m4 := storeMem m3 i32 (p + 12#64) v3
    let m5 := storeMem m4 i32 (p + 16#64) v4; let m6 := storeMem m5 i32 (p + 20#64) v5
    let m7 := storeMem m6 i32 (p + 24#64) v6; let m8 := storeMem m7 i32 (p + 28#64) v7
    (storeOk m i32 p ∧ storeOk m1 i32 (p + 4#64) ∧ storeOk m2 i32 (p + 8#64) ∧
     storeOk m3 i32 (p + 12#64) ∧ storeOk m4 i32 (p + 16#64) ∧ storeOk m5 i32 (p + 20#64) ∧
     storeOk m6 i32 (p + 24#64) ∧ storeOk m7 i32 (p + 28#64)) ∧
    ((∃ Q, (Q ⋆ Eq mR) m1) ∧ (∃ Q, (Q ⋆ Eq mR) m2) ∧ (∃ Q, (Q ⋆ Eq mR) m3) ∧
     (∃ Q, (Q ⋆ Eq mR) m4) ∧ (∃ Q, (Q ⋆ Eq mR) m5) ∧ (∃ Q, (Q ⋆ Eq mR) m6) ∧
     (∃ Q, (Q ⋆ Eq mR) m7) ∧
     (array (t := i32) p [v0, v1, v2, v3, v4, v5, v6, v7] ⋆ (P ⋆ Eq mR)) m8) := by
  obtain ⟨mS, mRest, hu, hdj, ⟨ws, hw8, hArr⟩, hRest⟩ := sep_iff.mp hm
  have hm0 : (array (t := i32) p ws ⋆ (P ⋆ Eq mR)) m :=
    sep_iff.mpr ⟨mS, mRest, hu, hdj, hArr, hRest⟩
  obtain ⟨s0, h1⟩ := vkab_array32_store (i := 0) (by omega) v0 hm0
  rw [show p + BitVec.ofNat 64 (4 * 0) = p by simp] at s0 h1
  obtain ⟨s1, h2⟩ := vkab_array32_store (i := 1) (by simp [hw8]) v1 h1
  obtain ⟨s2, h3⟩ := vkab_array32_store (i := 2) (by simp [hw8]) v2 h2
  obtain ⟨s3, h4⟩ := vkab_array32_store (i := 3) (by simp [hw8]) v3 h3
  obtain ⟨s4, h5⟩ := vkab_array32_store (i := 4) (by simp [hw8]) v4 h4
  obtain ⟨s5, h6⟩ := vkab_array32_store (i := 5) (by simp [hw8]) v5 h5
  obtain ⟨s6, h7⟩ := vkab_array32_store (i := 6) (by simp [hw8]) v6 h6
  obtain ⟨s7, h8⟩ := vkab_array32_store (i := 7) (by simp [hw8]) v7 h7
  have hwEq : ((((((((ws.set 0 v0).set 1 v1).set 2 v2).set 3 v3).set 4 v4).set 5 v5
      ).set 6 v6).set 7 v7) = [v0, v1, v2, v3, v4, v5, v6, v7] := by
    rcases ws with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6,
      _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hw8; rfl
  rw [hwEq] at h8
  exact ⟨⟨s0, s1, s2, s3, s4, s5, s6, s7⟩,
    ⟨⟨_, by fperm h1⟩, ⟨_, by fperm h2⟩, ⟨_, by fperm h3⟩, ⟨_, by fperm h4⟩,
     ⟨_, by fperm h5⟩, ⟨_, by fperm h6⟩, ⟨_, by fperm h7⟩, h8⟩⟩

private theorem vkab_u32x4Slot_write_exact {p : BitVec 64}
    (v0 v1 v2 v3 : BitVec 32) {P : Mem 64 → Prop} {mR m : Mem 64}
    (hm : ((fun mx => ∃ ws : List (BitVec 32), ws.length = 4 ∧ array (t := i32) p ws mx) ⋆
      (P ⋆ Eq mR)) m) :
    let m1 := storeMem m i32 p v0; let m2 := storeMem m1 i32 (p + 4#64) v1
    let m3 := storeMem m2 i32 (p + 8#64) v2; let m4 := storeMem m3 i32 (p + 12#64) v3
    (storeOk m i32 p ∧ storeOk m1 i32 (p + 4#64) ∧
     storeOk m2 i32 (p + 8#64) ∧ storeOk m3 i32 (p + 12#64)) ∧
    ((∃ Q, (Q ⋆ Eq mR) m1) ∧ (∃ Q, (Q ⋆ Eq mR) m2) ∧ (∃ Q, (Q ⋆ Eq mR) m3) ∧
     (array (t := i32) p [v0, v1, v2, v3] ⋆ (P ⋆ Eq mR)) m4) := by
  obtain ⟨mS, mRest, hu, hdj, ⟨ws, hw4, hArr⟩, hRest⟩ := sep_iff.mp hm
  have hm0 : (array (t := i32) p ws ⋆ (P ⋆ Eq mR)) m :=
    sep_iff.mpr ⟨mS, mRest, hu, hdj, hArr, hRest⟩
  obtain ⟨s0, h1⟩ := vkab_array32_store (i := 0) (by omega) v0 hm0
  rw [show p + BitVec.ofNat 64 (4 * 0) = p by simp] at s0 h1
  obtain ⟨s1, h2⟩ := vkab_array32_store (i := 1) (by simp [hw4]) v1 h1
  obtain ⟨s2, h3⟩ := vkab_array32_store (i := 2) (by simp [hw4]) v2 h2
  obtain ⟨s3, h4⟩ := vkab_array32_store (i := 3) (by simp [hw4]) v3 h3
  have hwEq : ((((ws.set 0 v0).set 1 v1).set 2 v2).set 3 v3) = [v0, v1, v2, v3] := by
    rcases ws with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> simp at hw4; rfl
  rw [hwEq] at h4
  exact ⟨⟨s0, s1, s2, s3⟩, ⟨⟨_, by fperm h1⟩, ⟨_, by fperm h2⟩, ⟨_, by fperm h3⟩, h4⟩⟩

private theorem vkab_pack_he_step {dhp i : BitVec 64} {hs : List VkabStepHeModel} {n : Nat}
    (hLen : hs.length = n) (hi : i.toNat < n)
    (h0 : (hs[i.toNat]'(by omega)).geomEdgeId < 2 ^ 32)
    (h1 : (hs[i.toNat]'(by omega)).sense < 2 ^ 32)
    (h2 : (hs[i.toNat]'(by omega)).loopId < 2 ^ 32)
    (h3 : (hs[i.toNat]'(by omega)).twin < 2 ^ 32)
    (h4 : (hs[i.toNat]'(by omega)).next < 2 ^ 32)
    (h5 : (hs[i.toNat]'(by omega)).prev < 2 ^ 32)
    (h6 : (hs[i.toNat]'(by omega)).shellId < 2 ^ 32)
    {P : Mem 64 → Prop} {mR m : Mem 64}
    (hm : (VkabStepHeArrayAt dhp (hs.take i.toNat) ⋆
           VkabU32x8Slots (dhp + BitVec.ofNat 64 (32 * i.toNat)) (n - i.toNat) ⋆
           (P ⋆ Eq mR)) m) :
    let he := hs[i.toNat]'(by omega)
    let p := dhp + i * 32#64
    let m1 := storeMem m i32 p (BitVec.ofNat 32 he.geomEdgeId)
    let m2 := storeMem m1 i32 (p + 4#64) (BitVec.ofNat 32 he.sense)
    let m3 := storeMem m2 i32 (p + 8#64) (BitVec.ofNat 32 he.loopId)
    let m4 := storeMem m3 i32 (p + 12#64) (BitVec.ofNat 32 he.twin)
    let m5 := storeMem m4 i32 (p + 16#64) (BitVec.ofNat 32 he.next)
    let m6 := storeMem m5 i32 (p + 20#64) (BitVec.ofNat 32 he.prev)
    let m7 := storeMem m6 i32 (p + 24#64) (BitVec.ofNat 32 he.shellId)
    let m8 := storeMem m7 i32 (p + 28#64) 0#32
    (storeOk m i32 p ∧ storeOk m1 i32 (p + 4#64) ∧ storeOk m2 i32 (p + 8#64) ∧
     storeOk m3 i32 (p + 12#64) ∧ storeOk m4 i32 (p + 16#64) ∧ storeOk m5 i32 (p + 20#64) ∧
     storeOk m6 i32 (p + 24#64) ∧ storeOk m7 i32 (p + 28#64)) ∧
    ((∃ Q, (Q ⋆ Eq mR) m1) ∧ (∃ Q, (Q ⋆ Eq mR) m2) ∧ (∃ Q, (Q ⋆ Eq mR) m3) ∧
     (∃ Q, (Q ⋆ Eq mR) m4) ∧ (∃ Q, (Q ⋆ Eq mR) m5) ∧ (∃ Q, (Q ⋆ Eq mR) m6) ∧
     (∃ Q, (Q ⋆ Eq mR) m7) ∧
     (VkabStepHeArrayAt dhp (hs.take (i.toNat + 1)) ⋆
      VkabU32x8Slots (dhp + BitVec.ofNat 64 (32 * (i.toNat + 1))) (n - (i.toNat + 1)) ⋆
      (P ⋆ Eq mR)) m8) := by
  have hOff := vkab_bv64_mul_off dhp i 32
  have hSub : n - i.toNat = (n - (i.toNat + 1)) + 1 := by omega
  rw [hSub] at hm; simp only [VkabU32x8Slots] at hm
  let he := hs[i.toNat]'(by omega)
  obtain ⟨hSt, ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩⟩ := vkab_u32x8Slot_write_exact
    (BitVec.ofNat 32 he.geomEdgeId) (BitVec.ofNat 32 he.sense) (BitVec.ofNat 32 he.loopId)
    (BitVec.ofNat 32 he.twin) (BitVec.ofNat 32 he.next) (BitVec.ofNat 32 he.prev)
    (BitVec.ofNat 32 he.shellId) 0#32
    (P := VkabStepHeArrayAt dhp (hs.take i.toNat) ⋆
      VkabU32x8Slots (dhp + BitVec.ofNat 64 (32 * i.toNat) + 32#64) (n - (i.toNat + 1)) ⋆ P)
    (by fperm hm)
  rw [← hOff] at hSt k1 k2 k3 k4 k5 k6 k7
  have hNextOff : dhp + BitVec.ofNat 64 (32 * i.toNat) + 32#64 =
      dhp + BitVec.ofNat 64 (32 * (i.toNat + 1)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
  refine ⟨hSt, ⟨k1, k2, k3, k4, k5, k6, k7, ?_⟩⟩
  rw [List.take_succ_eq_append_getElem (by omega), vkab_stepHeArrayAt_append,
      List.length_take_of_le (by omega)]
  simp only [VkabStepHeArrayAt]; rw [hNextOff] at k8
  obtain ⟨ma, mb, hu, hdj, hma, hmb⟩ := sep_iff.mp
    (fperm% k8 : (array (t := i32) (dhp + BitVec.ofNat 64 (32 * i.toNat)) _ ⋆ _) _)
  have hC : (VkabStepHeAt (dhp + BitVec.ofNat 64 (32 * i.toNat)) he ⋆ _) _ :=
    sep_iff.mpr ⟨ma, mb, hu, hdj, ⟨h0, h1, h2, h3, h4, h5, h6, hma⟩, hmb⟩
  rw [hOff]; fperm hC

private theorem vkab_pack_loop_step {dlp i : BitVec 64} {lps : List VkabStepLoopModel} {n : Nat}
    (hLen : lps.length = n) (hi : i.toNat < n)
    (h0 : (lps[i.toNat]'(by omega)).heStart < 2 ^ 32)
    (h1 : (lps[i.toNat]'(by omega)).heCnt < 2 ^ 32)
    (h2 : (lps[i.toNat]'(by omega)).isOuter < 2 ^ 32)
    (h3 : (lps[i.toNat]'(by omega)).faceId < 2 ^ 32)
    {P : Mem 64 → Prop} {mR m : Mem 64}
    (hm : (VkabStepLoopArrayAt dlp (lps.take i.toNat) ⋆
           VkabU32x4Slots (dlp + BitVec.ofNat 64 (16 * i.toNat)) (n - i.toNat) ⋆
           (P ⋆ Eq mR)) m) :
    let lp := lps[i.toNat]'(by omega)
    let p := dlp + i * 16#64
    let m1 := storeMem m i32 p (BitVec.ofNat 32 lp.heStart)
    let m2 := storeMem m1 i32 (p + 4#64) (BitVec.ofNat 32 lp.heCnt)
    let m3 := storeMem m2 i32 (p + 8#64) (BitVec.ofNat 32 lp.isOuter)
    let m4 := storeMem m3 i32 (p + 12#64) (BitVec.ofNat 32 lp.faceId)
    (storeOk m i32 p ∧ storeOk m1 i32 (p + 4#64) ∧
     storeOk m2 i32 (p + 8#64) ∧ storeOk m3 i32 (p + 12#64)) ∧
    ((∃ Q, (Q ⋆ Eq mR) m1) ∧ (∃ Q, (Q ⋆ Eq mR) m2) ∧ (∃ Q, (Q ⋆ Eq mR) m3) ∧
     (VkabStepLoopArrayAt dlp (lps.take (i.toNat + 1)) ⋆
      VkabU32x4Slots (dlp + BitVec.ofNat 64 (16 * (i.toNat + 1))) (n - (i.toNat + 1)) ⋆
      (P ⋆ Eq mR)) m4) := by
  have hOff := vkab_bv64_mul_off dlp i 16
  have hSub : n - i.toNat = (n - (i.toNat + 1)) + 1 := by omega
  rw [hSub] at hm; simp only [VkabU32x4Slots] at hm
  let lp := lps[i.toNat]'(by omega)
  obtain ⟨hSt, ⟨k1, k2, k3, k4⟩⟩ := vkab_u32x4Slot_write_exact
    (BitVec.ofNat 32 lp.heStart) (BitVec.ofNat 32 lp.heCnt)
    (BitVec.ofNat 32 lp.isOuter) (BitVec.ofNat 32 lp.faceId)
    (P := VkabStepLoopArrayAt dlp (lps.take i.toNat) ⋆
      VkabU32x4Slots (dlp + BitVec.ofNat 64 (16 * i.toNat) + 16#64) (n - (i.toNat + 1)) ⋆ P)
    (by fperm hm)
  rw [← hOff] at hSt k1 k2 k3
  have hNextOff : dlp + BitVec.ofNat 64 (16 * i.toNat) + 16#64 =
      dlp + BitVec.ofNat 64 (16 * (i.toNat + 1)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
  refine ⟨hSt, ⟨k1, k2, k3, ?_⟩⟩
  rw [List.take_succ_eq_append_getElem (by omega), vkab_stepLoopArrayAt_append,
      List.length_take_of_le (by omega)]
  simp only [VkabStepLoopArrayAt]; rw [hNextOff] at k4
  obtain ⟨ma, mb, hu, hdj, hma, hmb⟩ := sep_iff.mp
    (fperm% k4 : (array (t := i32) (dlp + BitVec.ofNat 64 (16 * i.toNat)) _ ⋆ _) _)
  have hC : (VkabStepLoopAt (dlp + BitVec.ofNat 64 (16 * i.toNat)) lp ⋆ _) _ :=
    sep_iff.mpr ⟨ma, mb, hu, hdj, ⟨h0, h1, h2, h3, hma⟩, hmb⟩
  rw [hOff]; fperm hC

private theorem vkab_faceSlot_write_u32 {p : BitVec 64}
    (v0 v1 v2 v3 v4 v5 : BitVec 32) {P : Mem 64 → Prop} {mR m : Mem 64}
    (hm : (VkabStepFaceSlot p ⋆ (P ⋆ Eq mR)) m) :
    let m1 := storeMem m i32 p v0; let m2 := storeMem m1 i32 (p + 4#64) v1
    let m3 := storeMem m2 i32 (p + 8#64) v2; let m4 := storeMem m3 i32 (p + 12#64) v3
    let m5 := storeMem m4 i32 (p + 16#64) v4; let m6 := storeMem m5 i32 (p + 20#64) v5
    (storeOk m i32 p ∧ storeOk m1 i32 (p + 4#64) ∧ storeOk m2 i32 (p + 8#64) ∧
     storeOk m3 i32 (p + 12#64) ∧ storeOk m4 i32 (p + 16#64) ∧ storeOk m5 i32 (p + 20#64)) ∧
    ((∃ Q, (Q ⋆ Eq mR) m1) ∧ (∃ Q, (Q ⋆ Eq mR) m3) ∧ (∃ Q, (Q ⋆ Eq mR) m4) ∧
     (∃ Q, (Q ⋆ Eq mR) m5) ∧
     ∃ w64 : List (BitVec 64), w64.length = 13 ∧
       (array64 (p + 24#64) w64 ⋆
        (array (t := i32) p [v0, v1, v2, v3, v4, v5] ⋆ P ⋆ Eq mR)) m6) := by
  obtain ⟨mS, mRest, hu, hdj, ⟨w32, w64, hw6, hw13, hSlot⟩, hRest⟩ := sep_iff.mp hm
  have hm0 : (array (t := i32) p w32 ⋆ (array64 (p + 24#64) w64 ⋆ (P ⋆ Eq mR))) m := by
    have h1 := sep_iff.mpr ⟨mS, mRest, hu, hdj, hSlot, hRest⟩; fperm h1
  obtain ⟨s0, h1⟩ := vkab_array32_store (i := 0) (by omega) v0 hm0
  rw [show p + BitVec.ofNat 64 (4 * 0) = p by simp] at s0 h1
  obtain ⟨s1, h2⟩ := vkab_array32_store (i := 1) (by simp [hw6]) v1 h1
  obtain ⟨s2, h3⟩ := vkab_array32_store (i := 2) (by simp [hw6]) v2 h2
  obtain ⟨s3, h4⟩ := vkab_array32_store (i := 3) (by simp [hw6]) v3 h3
  obtain ⟨s4, h5⟩ := vkab_array32_store (i := 4) (by simp [hw6]) v4 h4
  obtain ⟨s5, h6⟩ := vkab_array32_store (i := 5) (by simp [hw6]) v5 h5
  have hwEq : ((((((w32.set 0 v0).set 1 v1).set 2 v2).set 3 v3).set 4 v4).set 5 v5) =
      [v0, v1, v2, v3, v4, v5] := by
    rcases w32 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩
      <;> simp at hw6; rfl
  rw [hwEq] at h6
  exact ⟨⟨s0, s1, s2, s3, s4, s5⟩,
    ⟨⟨_, by fperm h1⟩, ⟨_, by fperm h3⟩, ⟨_, by fperm h4⟩, ⟨_, by fperm h5⟩,
     w64, hw13, by fperm h6⟩⟩

private theorem vkab_faceSlot_write_u64 {p : BitVec 64} {w64 : List (BitVec 64)}
    (hw13 : w64.length = 13)
    (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 : BitVec 64)
    {P : Mem 64 → Prop} {mR m : Mem 64} (hm : (array64 (p + 24#64) w64 ⋆ (P ⋆ Eq mR)) m) :
    let m1 := storeMem m i64 (p + 24#64) q0; let m2 := storeMem m1 i64 (p + 32#64) q1
    let m3 := storeMem m2 i64 (p + 40#64) q2; let m4 := storeMem m3 i64 (p + 48#64) q3
    let m5 := storeMem m4 i64 (p + 56#64) q4; let m6 := storeMem m5 i64 (p + 64#64) q5
    let m7 := storeMem m6 i64 (p + 72#64) q6; let m8 := storeMem m7 i64 (p + 80#64) q7
    let m9 := storeMem m8 i64 (p + 88#64) q8; let m10 := storeMem m9 i64 (p + 96#64) q9
    let m11 := storeMem m10 i64 (p + 104#64) q10; let m12 := storeMem m11 i64 (p + 112#64) q11
    let m13 := storeMem m12 i64 (p + 120#64) q12
    (storeOk m i64 (p + 24#64) ∧ storeOk m1 i64 (p + 32#64) ∧ storeOk m2 i64 (p + 40#64) ∧
     storeOk m3 i64 (p + 48#64) ∧ storeOk m4 i64 (p + 56#64) ∧ storeOk m5 i64 (p + 64#64) ∧
     storeOk m6 i64 (p + 72#64) ∧ storeOk m7 i64 (p + 80#64) ∧ storeOk m8 i64 (p + 88#64) ∧
     storeOk m9 i64 (p + 96#64) ∧ storeOk m10 i64 (p + 104#64) ∧
     storeOk m11 i64 (p + 112#64) ∧ storeOk m12 i64 (p + 120#64)) ∧
    ((∃ Q, (Q ⋆ Eq mR) m1) ∧ (∃ Q, (Q ⋆ Eq mR) m2) ∧ (∃ Q, (Q ⋆ Eq mR) m3) ∧
     (∃ Q, (Q ⋆ Eq mR) m4) ∧ (∃ Q, (Q ⋆ Eq mR) m5) ∧ (∃ Q, (Q ⋆ Eq mR) m6) ∧
     (∃ Q, (Q ⋆ Eq mR) m7) ∧ (∃ Q, (Q ⋆ Eq mR) m8) ∧
     (array64 (p + 24#64) [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12] ⋆
       (P ⋆ Eq mR)) m13) := by
  have ha := fun (k : Nat) => show p + 24#64 + BitVec.ofNat 64 (8 * k) =
    p + BitVec.ofNat 64 (24 + 8 * k) by rw [BitVec.add_assoc]; congr 1; wnf_omega
  obtain ⟨s0, h1⟩ := vkab_array64_store (i := 0) (by omega) q0 hm; rw [ha 0] at s0 h1
  obtain ⟨s1, h2⟩ := vkab_array64_store (i := 1) (by simp [hw13]) q1 h1; rw [ha 1] at s1 h2
  obtain ⟨s2, h3⟩ := vkab_array64_store (i := 2) (by simp [hw13]) q2 h2; rw [ha 2] at s2 h3
  obtain ⟨s3, h4⟩ := vkab_array64_store (i := 3) (by simp [hw13]) q3 h3; rw [ha 3] at s3 h4
  obtain ⟨s4, h5⟩ := vkab_array64_store (i := 4) (by simp [hw13]) q4 h4; rw [ha 4] at s4 h5
  obtain ⟨s5, h6⟩ := vkab_array64_store (i := 5) (by simp [hw13]) q5 h5; rw [ha 5] at s5 h6
  obtain ⟨s6, h7⟩ := vkab_array64_store (i := 6) (by simp [hw13]) q6 h6; rw [ha 6] at s6 h7
  obtain ⟨s7, h8⟩ := vkab_array64_store (i := 7) (by simp [hw13]) q7 h7; rw [ha 7] at s7 h8
  obtain ⟨s8, h9⟩ := vkab_array64_store (i := 8) (by simp [hw13]) q8 h8; rw [ha 8] at s8 h9
  obtain ⟨s9, h10⟩ := vkab_array64_store (i := 9) (by simp [hw13]) q9 h9; rw [ha 9] at s9 h10
  obtain ⟨s10, h11⟩ := vkab_array64_store (i := 10) (by simp [hw13]) q10 h10; rw [ha 10] at s10 h11
  obtain ⟨s11, h12⟩ := vkab_array64_store (i := 11) (by simp [hw13]) q11 h11; rw [ha 11] at s11 h12
  obtain ⟨s12, h13⟩ := vkab_array64_store (i := 12) (by simp [hw13]) q12 h12; rw [ha 12] at s12 h13
  have hwEq :
      (((((((((((((w64.set 0 q0).set 1 q1).set 2 q2).set 3 q3).set 4 q4).set 5 q5).set 6 q6
        ).set 7 q7).set 8 q8).set 9 q9).set 10 q10).set 11 q11).set 12 q12) =
      [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12] := by
    rcases w64 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6,
      _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, _ | ⟨a12, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      <;> simp at hw13; rfl
  rw [hwEq] at h13
  exact ⟨⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩,
    ⟨⟨_, by fperm h1⟩, ⟨_, by fperm h2⟩, ⟨_, by fperm h3⟩, ⟨_, by fperm h4⟩,
     ⟨_, by fperm h5⟩, ⟨_, by fperm h6⟩, ⟨_, by fperm h7⟩, ⟨_, by fperm h8⟩, h13⟩⟩

private theorem vkab_bv64_mul_int_nat (a : Int) (b : Nat) :
    BitVec.ofInt 64 a * BitVec.ofNat 64 b = BitVec.ofInt 64 (a * (b : Int)) := by
  have hbI : BitVec.ofNat 64 b = BitVec.ofInt 64 (b : Int) := rfl
  rw [hbI, ← BitVec.ofInt_mul]

private theorem vkab_bv64_mul_nonneg_nat {a : Int} {b : Nat} (ha : 0 ≤ a) :
    BitVec.ofInt 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * (b : Int)).toNat := by
  rw [vkab_bv64_mul_int_nat a b]
  have hnn : 0 ≤ a * (b : Int) := Int.mul_nonneg ha (Int.natCast_nonneg b)
  rw [show a * (b : Int) = ((a * (b : Int)).toNat : Int) by omega]; rfl

private theorem vkab_int_mul_bound {v : Int} {cs : Nat}
    (hv : -(2 ^ 30 : Int) ≤ v ∧ v ≤ 2 ^ 30) (hcs : cs ≤ 1000000) :
    -(2 ^ 63 : Int) ≤ v * (cs : Int) ∧ v * (cs : Int) < 2 ^ 63 := by
  have h1 : (v * (cs : Int)).natAbs = v.natAbs * cs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have h2 : v.natAbs ≤ 2 ^ 30 := by omega
  have h3 : v.natAbs * cs ≤ 2 ^ 30 * 1000000 := Nat.mul_le_mul h2 hcs
  omega

private theorem vkab_nat_mul_bound {v : Int} {cs : Nat}
    (hv : v ≤ 2 ^ 30) (hcs : cs ≤ 1000000) : (v * (cs : Int)).toNat < 2 ^ 64 := by
  by_cases h0 : 0 ≤ v
  · have h1 : v.toNat ≤ 2 ^ 30 := by omega
    have h2 : v.toNat * cs ≤ 2 ^ 30 * 1000000 := Nat.mul_le_mul h1 hcs
    have h3 : (v * (cs : Int)).toNat = v.toNat * cs := by
      have hv' : v = (v.toNat : Int) := by omega
      rw [hv']; exact Int.toNat_natCast (v.toNat * cs)
    omega
  · have hle : v * (cs : Int) ≤ 0 :=
      Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg cs)
    have : (v * (cs : Int)).toNat = 0 := Int.toNat_eq_zero.mpr hle
    omega

private theorem vkab_face_shellId_lt {sh : VkabShellModel} (hL : VkabShellLoopsOk sh)
    {fi : Nat} (hfi : fi < sh.faces.length) :
    (sh.faces[fi]'hfi).shellId < sh.shells.length := by
  rcases hL with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, hlf, _, _, hlsh, _, _, _, _, _, _, hSumSh, _, _, _, hShs, _, _⟩
  have hPart : ∀ (n : Nat) (x : Nat), x < (sh.shells.take n).foldl (fun a s => a + s.faceCnt) 0 →
      ∃ (si : Nat) (hsi : si < sh.shells.length) (k : Nat),
        k < (sh.shells[si]'hsi).faceCnt ∧ (sh.shells[si]'hsi).faceStart + k = x := by
    intro n; induction n with
    | zero => intro _ hx; simp at hx
    | succ m ih =>
      intro x hx
      by_cases hm : m < sh.shells.length
      · rw [List.take_succ_eq_append_getElem hm, List.foldl_append, List.foldl_cons,
            List.foldl_nil] at hx
        by_cases hlt : x < (sh.shells.take m).foldl (fun a s => a + s.faceCnt) 0
        · exact ih x hlt
        · have hSt := (hShs m hm).2.2.1
          refine ⟨m, hm, x - (sh.shells[m]'hm).faceStart, by omega, by omega⟩
      · rw [List.take_of_length_le (by omega)] at hx
        exact ih x (by rwa [List.take_of_length_le (by omega)])
  have hx : fi < (sh.shells.take sh.shells.length).foldl (fun a s => a + s.faceCnt) 0 := by
    rw [List.take_length, hSumSh]; omega
  obtain ⟨si, hsi, k, hk, hEq⟩ := hPart sh.shells.length fi hx
  have hSh := (hShs si hsi).2.2.2.2 k hk
  rw [hEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi, Option.getD_some] at hSh
  rw [hSh]; exact hsi

private theorem vkab_pack_face_step {dfp i : BitVec 64} {sh : VkabShellModel}
    (hWt : VkabShellWatertight sh) (hlf : sh.faces.length = sh.hdr.nFaces)
    (hi : i.toNat < sh.hdr.nFaces)
    (hSuLt : (sh.faces[i.toNat]'(by omega)).surfId < sh.surfs.length)
    (hCr64 : (sh.faces[i.toNat]'(by omega)).coneROrigS < 2 ^ 64)
    (hCs64 : (sh.faces[i.toNat]'(by omega)).coneSemiS < 2 ^ 64)
    {sk : BitVec 32} {rmaj rmin : BitVec 64}
    (hSk : let sf := sh.faces[i.toNat]'(by omega)
      let su := sh.surfs[sf.surfId]'hSuLt
      let df := vkabPackStepV3Face i.toNat sf su (sh.hdr.coordScale : Int)
      sk = BitVec.ofNat 32 df.surfKind ∧ rmaj = BitVec.ofNat 64 df.rMajorS ∧
      rmin = BitVec.ofNat 64 df.rMinorS)
    {P : Mem 64 → Prop} {mR m : Mem 64}
    (hm : (VkabStepFaceArrayAt dfp ((vkabPackStepV3Faces sh).take i.toNat) ⋆
           VkabStepFaceSlots (dfp + BitVec.ofNat 64 (128 * i.toNat)) (sh.hdr.nFaces - i.toNat) ⋆
           (P ⋆ Eq mR)) m) :
    let sf := sh.faces[i.toNat]'(by omega)
    let su := sh.surfs[sf.surfId]'hSuLt
    let p := dfp + i * 128#64
    let m1 := storeMem m i32 p (BitVec.truncate 32 i)
    let m2 := storeMem m1 i32 (p + 4#64) (BitVec.truncate 32 (BitVec.ofNat 64 sf.shellId))
    let m3 := storeMem m2 i32 (p + 8#64) sk
    let m4 := storeMem m3 i32 (p + 12#64) (BitVec.truncate 32 (BitVec.ofNat 64 sf.orient))
    let m5 := storeMem m4 i32 (p + 16#64) (BitVec.truncate 32 (BitVec.ofNat 64 sf.loopStart))
    let m6 := storeMem m5 i32 (p + 20#64) (BitVec.truncate 32 (BitVec.ofNat 64 sf.loopCnt))
    let n1 := storeMem m6 i64 (p + 24#64)
      (BitVec.ofInt 64 su.cx * BitVec.ofNat 64 sh.hdr.coordScale)
    let n2 := storeMem n1 i64 (p + 32#64)
      (BitVec.ofInt 64 su.cy * BitVec.ofNat 64 sh.hdr.coordScale)
    let n3 := storeMem n2 i64 (p + 40#64)
      (BitVec.ofInt 64 su.cz * BitVec.ofNat 64 sh.hdr.coordScale)
    let n4 := storeMem n3 i64 (p + 48#64) (BitVec.ofInt 64 su.wx)
    let n5 := storeMem n4 i64 (p + 56#64) (BitVec.ofInt 64 su.wy)
    let n6 := storeMem n5 i64 (p + 64#64) (BitVec.ofInt 64 su.wz)
    let n7 := storeMem n6 i64 (p + 72#64) (BitVec.ofInt 64 su.ux)
    let n8 := storeMem n7 i64 (p + 80#64) (BitVec.ofInt 64 su.uy)
    let n9 := storeMem n8 i64 (p + 88#64) (BitVec.ofInt 64 su.uz)
    let n10 := storeMem n9 i64 (p + 96#64) rmaj
    let n11 := storeMem n10 i64 (p + 104#64) rmin
    let n12 := storeMem n11 i64 (p + 112#64) 0#64
    let n13 := storeMem n12 i64 (p + 120#64) 0#64
    (storeOk m i32 p ∧ storeOk m1 i32 (p + 4#64) ∧ storeOk m2 i32 (p + 8#64) ∧
     storeOk m3 i32 (p + 12#64) ∧ storeOk m4 i32 (p + 16#64) ∧ storeOk m5 i32 (p + 20#64)) ∧
    ((∃ Q, (Q ⋆ Eq mR) m1) ∧ (∃ Q, (Q ⋆ Eq mR) m3) ∧ (∃ Q, (Q ⋆ Eq mR) m4) ∧
     (∃ Q, (Q ⋆ Eq mR) m5) ∧ (∃ Q, (Q ⋆ Eq mR) m6)) ∧
    (storeOk m6 i64 (p + 24#64) ∧ storeOk n1 i64 (p + 32#64) ∧ storeOk n2 i64 (p + 40#64) ∧
     storeOk n3 i64 (p + 48#64) ∧ storeOk n4 i64 (p + 56#64) ∧ storeOk n5 i64 (p + 64#64) ∧
     storeOk n6 i64 (p + 72#64) ∧ storeOk n7 i64 (p + 80#64) ∧ storeOk n8 i64 (p + 88#64) ∧
     storeOk n9 i64 (p + 96#64) ∧ storeOk n10 i64 (p + 104#64) ∧
     storeOk n11 i64 (p + 112#64) ∧ storeOk n12 i64 (p + 120#64)) ∧
    ((∃ Q, (Q ⋆ Eq mR) n1) ∧ (∃ Q, (Q ⋆ Eq mR) n2) ∧ (∃ Q, (Q ⋆ Eq mR) n3) ∧
     (∃ Q, (Q ⋆ Eq mR) n4) ∧ (∃ Q, (Q ⋆ Eq mR) n5) ∧ (∃ Q, (Q ⋆ Eq mR) n6) ∧
     (∃ Q, (Q ⋆ Eq mR) n7) ∧ (∃ Q, (Q ⋆ Eq mR) n8) ∧
     (VkabStepFaceArrayAt dfp ((vkabPackStepV3Faces sh).take (i.toNat + 1)) ⋆
      VkabStepFaceSlots (dfp + BitVec.ofNat 64 (128 * (i.toNat + 1)))
        (sh.hdr.nFaces - (i.toNat + 1)) ⋆ (P ⋆ Eq mR)) n13) := by
  have hOff := vkab_bv64_mul_off dfp i 128
  have hSub : sh.hdr.nFaces - i.toNat = (sh.hdr.nFaces - (i.toNat + 1)) + 1 := by omega
  rw [hSub] at hm; simp only [VkabStepFaceSlots] at hm
  obtain ⟨hLoops, hSurfsV, _, _⟩ := hWt
  have hShIdLt : (sh.faces[i.toNat]'(by omega)).shellId < sh.shells.length :=
    vkab_face_shellId_lt hLoops (by omega)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hNLm, _, _, hNFm, _, _, hNShm, hShLen, _, _, _, hCs1, hCsMax,
    _, _, _, _, _, _, hFcs, _⟩ := hLoops
  have hFc := hFcs i.toNat (by omega)
  let sf := sh.faces[i.toNat]'(by omega); let su := sh.surfs[sf.surfId]'hSuLt
  have hSuV : VkabSurfValid su := hSurfsV su (List.getElem_mem hSuLt)
  let df := vkabPackStepV3Face i.toNat sf su (sh.hdr.coordScale : Int)
  let Rest := VkabStepFaceArrayAt dfp ((vkabPackStepV3Faces sh).take i.toNat) ⋆
    VkabStepFaceSlots (dfp + BitVec.ofNat 64 (128 * i.toNat) + 128#64)
      (sh.hdr.nFaces - (i.toNat + 1)) ⋆ P
  obtain ⟨hSt32, ⟨k1, k3, k4, k5, w64, hw13, hM6⟩⟩ := vkab_faceSlot_write_u32
    (BitVec.truncate 32 i) (BitVec.truncate 32 (BitVec.ofNat 64 sf.shellId)) sk
    (BitVec.truncate 32 (BitVec.ofNat 64 sf.orient))
    (BitVec.truncate 32 (BitVec.ofNat 64 sf.loopStart))
    (BitVec.truncate 32 (BitVec.ofNat 64 sf.loopCnt)) (P := Rest) (by fperm hm)
  obtain ⟨hSt64, ⟨q1, q2, q3, q4, q5, q6, q7, q8, hN13⟩⟩ := vkab_faceSlot_write_u64 hw13
    (BitVec.ofInt 64 su.cx * BitVec.ofNat 64 sh.hdr.coordScale)
    (BitVec.ofInt 64 su.cy * BitVec.ofNat 64 sh.hdr.coordScale)
    (BitVec.ofInt 64 su.cz * BitVec.ofNat 64 sh.hdr.coordScale)
    (BitVec.ofInt 64 su.wx) (BitVec.ofInt 64 su.wy) (BitVec.ofInt 64 su.wz)
    (BitVec.ofInt 64 su.ux) (BitVec.ofInt 64 su.uy) (BitVec.ofInt 64 su.uz)
    rmaj rmin 0#64 0#64
    (P := array (t := i32) (dfp + BitVec.ofNat 64 (128 * i.toNat)) _ ⋆ Rest) (by fperm hM6)
  have hM6' : ((array64 (dfp + BitVec.ofNat 64 (128 * i.toNat) + 24#64) w64 ⋆
      array (t := i32) (dfp + BitVec.ofNat 64 (128 * i.toNat)) _ ⋆ Rest) ⋆ Eq mR) _ := fperm% hM6
  have hM6Eq : ∃ Q, (Q ⋆ Eq mR) _ := ⟨_, hM6'⟩
  rw [← hOff] at hSt32 k1 k3 k4 k5 hM6Eq
  rw [← hOff] at hSt64 q1 q2 q3 q4 q5 q6 q7 q8
  have hi32 : i.toNat < 2 ^ 32 := Nat.lt_of_lt_of_le hi (Nat.le_trans hNFm (by decide))
  have hSh32 : sf.shellId < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (hShLen ▸ hShIdLt) (Nat.le_trans hNShm (by decide))
  have hOr32 : sf.orient < 2 ^ 32 := Nat.lt_of_le_of_lt hFc.2.2.1 (by decide)
  have hLs32 : sf.loopStart < 2 ^ 32 := by
    have := hFc.2.2.2.2.2.1; dsimp only [sf]; unfold vkabMaxCount at hNLm; omega
  have hLc32 : sf.loopCnt < 2 ^ 32 := by
    have := hFc.2.2.2.2.2.1; dsimp only [sf]; unfold vkabMaxCount at hNLm; omega
  have hTrI : BitVec.truncate 32 i = BitVec.ofNat 32 i.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [vkab_bv64_toNat_trunc32 hi32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi32]
  have hTrN := fun {x : Nat} (hx : x < 2 ^ 32) =>
    show BitVec.truncate 32 (BitVec.ofNat 64 x) = BitVec.ofNat 32 x from by
      apply BitVec.eq_of_toNat_eq
      rw [vkab_bv64_toNat_trunc32 (by rw [vkab_bv64_ofNat_toNat (by omega)]; exact hx),
          vkab_bv64_ofNat_toNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  have hPLen : (vkabPackStepV3Faces sh).length = sh.hdr.nFaces := by
    simp [vkabPackStepV3Faces, hlf]
  have hElem : (vkabPackStepV3Faces sh)[i.toNat]'(by omega) = df := by
    simp only [vkabPackStepV3Faces, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hSuLt]; rfl
  have hNextOff : dfp + BitVec.ofNat 64 (128 * i.toNat) + 128#64 =
      dfp + BitVec.ofNat 64 (128 * (i.toNat + 1)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
  obtain ⟨_, _, _, _, hCx, hCy, hCz, hUx, hUy, hUz, _, _, _, hWx, hWy, hWz, hR1, hR2, _⟩ := hSuV
  have hInCoord := fun {v : Int} (hv : vkabInCoord v) =>
    show -(2 ^ 30 : Int) ≤ v ∧ v ≤ 2 ^ 30 by unfold vkabInCoord vkabCoordBound at hv; omega
  have hInFrame := fun {v : Int} (hv : vkabInFrame v) =>
    show -(2 ^ 30 : Int) ≤ v ∧ v ≤ 2 ^ 30 by unfold vkabInFrame vkabFrameScaleMaxI at hv; omega
  have hScaled := fun {v : Int} (hv : vkabInCoord v) =>
    vkab_int_mul_bound (hInCoord hv) hCsMax
  have hUnscaled := fun {v : Int} (hv : vkabInFrame v) =>
    show vkabInI64 v by have := hInFrame hv; unfold vkabInI64; omega
  have hRmaj64 : df.rMajorS < 2 ^ 64 := by
    dsimp only [df, vkabPackStepV3Face]; split; · decide
    · split; · exact vkab_nat_mul_bound (hInCoord hR1).2 hCsMax
      · exact hCr64
  have hRmin64 : df.rMinorS < 2 ^ 64 := by
    dsimp only [df, vkabPackStepV3Face]; split; · exact hCs64
    · split; · exact vkab_nat_mul_bound (hInCoord hR2).2 hCsMax
      · decide
  have hSk32 : df.surfKind < 2 ^ 32 := by
    dsimp only [df, vkabPackStepV3Face, vkabSurfKindToStepV3]; repeat (split <;> try decide)
  refine ⟨hSt32, ⟨k1, k3, k4, k5, hM6Eq⟩, hSt64, ⟨q1, q2, q3, q4, q5, q6, q7, q8, ?_⟩⟩
  rw [List.take_succ_eq_append_getElem (by omega), vkab_stepFaceArrayAt_append,
      List.length_take_of_le (by omega), hElem]
  simp only [VkabStepFaceArrayAt]
  obtain ⟨ma, mb, hu, hdj, hma, hmb⟩ := sep_iff.mp
    (fperm% hN13 : ((array (t := i32) (dfp + BitVec.ofNat 64 (128 * i.toNat)) _ ⋆
      array64 (dfp + BitVec.ofNat 64 (128 * i.toNat) + 24#64) _) ⋆ _) _)
  rw [hTrI, hTrN hSh32, hSk.1, hTrN hOr32, hTrN hLs32, hTrN hLc32, hSk.2.1, hSk.2.2,
      vkab_bv64_mul_int_nat su.cx sh.hdr.coordScale,
      vkab_bv64_mul_int_nat su.cy sh.hdr.coordScale,
      vkab_bv64_mul_int_nat su.cz sh.hdr.coordScale] at hma
  have hAt : VkabStepFaceAt (dfp + BitVec.ofNat 64 (128 * i.toNat)) df ma :=
    ⟨hi32, hSh32, hSk32, hOr32, hLs32, hLc32, hRmaj64, hRmin64,
     hScaled hCx, hScaled hCy, hScaled hCz, hUnscaled hWx, hUnscaled hWy, hUnscaled hWz,
     hUnscaled hUx, hUnscaled hUy, hUnscaled hUz, hma⟩
  have hC : (VkabStepFaceAt (dfp + BitVec.ofNat 64 (128 * i.toNat)) df ⋆ _) _ :=
    sep_iff.mpr ⟨ma, mb, hu, hdj, hAt, hmb⟩
  dsimp only [Rest] at hC; rw [hNextOff] at hC; rw [hOff]; fperm hC

private theorem vkab_pack_shell_step {dshp i : BitVec 64} {shs : List VkabStepShellModel} {n : Nat}
    (hLen : shs.length = n) (hi : i.toNat < n)
    (h0 : (shs[i.toNat]'(by omega)).shellId < 2 ^ 32)
    (h1 : (shs[i.toNat]'(by omega)).solidId < 2 ^ 32)
    (h2 : (shs[i.toNat]'(by omega)).isVoid < 2 ^ 32)
    (h3 : (shs[i.toNat]'(by omega)).faceStart < 2 ^ 32)
    (h4 : (shs[i.toNat]'(by omega)).faceCnt < 2 ^ 32)
    {P : Mem 64 → Prop} {mR m : Mem 64}
    (hm : (VkabStepShellArrayAt dshp (shs.take i.toNat) ⋆
           VkabStepShellSlots (dshp + BitVec.ofNat 64 (32 * i.toNat)) (n - i.toNat) ⋆
           (P ⋆ Eq mR)) m) :
    let sc := shs[i.toNat]'(by omega)
    let p := dshp + i * 32#64
    let m1 := storeMem m i32 p (BitVec.ofNat 32 sc.shellId)
    let m2 := storeMem m1 i32 (p + 4#64) (BitVec.ofNat 32 sc.solidId)
    let m3 := storeMem m2 i32 (p + 8#64) (BitVec.ofNat 32 sc.isVoid)
    let m4 := storeMem m3 i32 (p + 12#64) (BitVec.ofNat 32 sc.faceStart)
    let m5 := storeMem m4 i32 (p + 16#64) (BitVec.ofNat 32 sc.faceCnt)
    let m6 := storeMem m5 i32 (p + 20#64) 0#32
    let m7 := storeMem m6 i64 (p + 24#64) 0#64
    storeOk m i32 p ∧ storeOk m1 i32 (p + 4#64) ∧ storeOk m2 i32 (p + 8#64) ∧
    storeOk m3 i32 (p + 12#64) ∧ storeOk m4 i32 (p + 16#64) ∧ storeOk m5 i32 (p + 20#64) ∧
    storeOk m6 i64 (p + 24#64) ∧
    (∃ Q1, (Q1 ⋆ Eq mR) m1) ∧ (∃ Q2, (Q2 ⋆ Eq mR) m2) ∧ (∃ Q3, (Q3 ⋆ Eq mR) m3) ∧
    (∃ Q4, (Q4 ⋆ Eq mR) m4) ∧ (∃ Q5, (Q5 ⋆ Eq mR) m5) ∧ (∃ Q6, (Q6 ⋆ Eq mR) m6) ∧
    (VkabStepShellArrayAt dshp (shs.take (i.toNat + 1)) ⋆
     VkabStepShellSlots (dshp + BitVec.ofNat 64 (32 * (i.toNat + 1))) (n - (i.toNat + 1)) ⋆
     (P ⋆ Eq mR)) m7 := by
  have hOff := vkab_bv64_mul_off dshp i 32
  have hSub : n - i.toNat = (n - (i.toNat + 1)) + 1 := by omega
  rw [hSub] at hm; simp only [VkabStepShellSlots, VkabStepShellSlot] at hm
  let sc := shs[i.toNat]'(by omega)
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, k1, k2, k3, k4, k5, k6, k7⟩ := vkab_pcurveSlot_write_exact
    (BitVec.ofNat 32 sc.shellId) (BitVec.ofNat 32 sc.solidId) (BitVec.ofNat 32 sc.isVoid)
    (BitVec.ofNat 32 sc.faceStart) (BitVec.ofNat 32 sc.faceCnt) 0#32 0#64
    (P := VkabStepShellArrayAt dshp (shs.take i.toNat) ⋆
      VkabStepShellSlots (dshp + BitVec.ofNat 64 (32 * i.toNat) + 32#64) (n - (i.toNat + 1)) ⋆ P)
    (by fperm hm)
  rw [← hOff] at s0 s1 s2 s3 s4 s5 s6 k1 k2 k3 k4 k5 k6
  have hNextOff : dshp + BitVec.ofNat 64 (32 * i.toNat) + 32#64 =
      dshp + BitVec.ofNat 64 (32 * (i.toNat + 1)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
  refine ⟨s0, s1, s2, s3, s4, s5, s6, k1, k2, k3, k4, k5, k6, ?_⟩
  rw [List.take_succ_eq_append_getElem (by omega), vkab_stepShellArrayAt_append,
      List.length_take_of_le (by omega)]
  simp only [VkabStepShellArrayAt]; rw [hNextOff] at k7
  obtain ⟨ma, mb, hu, hdj, hma, hmb⟩ := sep_iff.mp
    (fperm% k7 : ((array (t := i32) (dshp + BitVec.ofNat 64 (32 * i.toNat)) _ ⋆
      cell64 (dshp + BitVec.ofNat 64 (32 * i.toNat) + 24#64) 0#64) ⋆ _) _)
  have hC : (VkabStepShellAt (dshp + BitVec.ofNat 64 (32 * i.toNat)) sc ⋆ _) _ :=
    sep_iff.mpr ⟨ma, mb, hu, hdj, ⟨h0, h1, h2, h3, h4, hma⟩, hmb⟩
  rw [hOff]; fperm hC

private theorem vkab_pack_solid_step {dsop i : BitVec 64} {sos : List VkabStepSolidModel} {n : Nat}
    (hLen : sos.length = n) (hi : i.toNat < n)
    (h0 : (sos[i.toNat]'(by omega)).solidId < 2 ^ 32)
    (h1 : (sos[i.toNat]'(by omega)).shellStart < 2 ^ 32)
    (h2 : (sos[i.toNat]'(by omega)).shellCnt < 2 ^ 32)
    {P : Mem 64 → Prop} {mR m : Mem 64}
    (hm : (VkabStepSolidArrayAt dsop (sos.take i.toNat) ⋆
           VkabU32x4Slots (dsop + BitVec.ofNat 64 (16 * i.toNat)) (n - i.toNat) ⋆
           (P ⋆ Eq mR)) m) :
    let so := sos[i.toNat]'(by omega)
    let p := dsop + i * 16#64
    let m1 := storeMem m i32 p (BitVec.ofNat 32 so.solidId)
    let m2 := storeMem m1 i32 (p + 4#64) (BitVec.ofNat 32 so.shellStart)
    let m3 := storeMem m2 i32 (p + 8#64) (BitVec.ofNat 32 so.shellCnt)
    let m4 := storeMem m3 i32 (p + 12#64) 0#32
    (storeOk m i32 p ∧ storeOk m1 i32 (p + 4#64) ∧
     storeOk m2 i32 (p + 8#64) ∧ storeOk m3 i32 (p + 12#64)) ∧
    ((∃ Q, (Q ⋆ Eq mR) m1) ∧ (∃ Q, (Q ⋆ Eq mR) m2) ∧ (∃ Q, (Q ⋆ Eq mR) m3) ∧
     (VkabStepSolidArrayAt dsop (sos.take (i.toNat + 1)) ⋆
      VkabU32x4Slots (dsop + BitVec.ofNat 64 (16 * (i.toNat + 1))) (n - (i.toNat + 1)) ⋆
      (P ⋆ Eq mR)) m4) := by
  have hOff := vkab_bv64_mul_off dsop i 16
  have hSub : n - i.toNat = (n - (i.toNat + 1)) + 1 := by omega
  rw [hSub] at hm; simp only [VkabU32x4Slots] at hm
  let so := sos[i.toNat]'(by omega)
  obtain ⟨hSt, ⟨k1, k2, k3, k4⟩⟩ := vkab_u32x4Slot_write_exact
    (BitVec.ofNat 32 so.solidId) (BitVec.ofNat 32 so.shellStart)
    (BitVec.ofNat 32 so.shellCnt) 0#32
    (P := VkabStepSolidArrayAt dsop (sos.take i.toNat) ⋆
      VkabU32x4Slots (dsop + BitVec.ofNat 64 (16 * i.toNat) + 16#64) (n - (i.toNat + 1)) ⋆ P)
    (by fperm hm)
  rw [← hOff] at hSt k1 k2 k3
  have hNextOff : dsop + BitVec.ofNat 64 (16 * i.toNat) + 16#64 =
      dsop + BitVec.ofNat 64 (16 * (i.toNat + 1)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
  refine ⟨hSt, ⟨k1, k2, k3, ?_⟩⟩
  rw [List.take_succ_eq_append_getElem (by omega), vkab_stepSolidArrayAt_append,
      List.length_take_of_le (by omega)]
  simp only [VkabStepSolidArrayAt]; rw [hNextOff] at k4
  obtain ⟨ma, mb, hu, hdj, hma, hmb⟩ := sep_iff.mp
    (fperm% k4 : (array (t := i32) (dsop + BitVec.ofNat 64 (16 * i.toNat)) _ ⋆ _) _)
  have hC : (VkabStepSolidAt (dsop + BitVec.ofNat 64 (16 * i.toNat)) so ⋆ _) _ :=
    sep_iff.mpr ⟨ma, mb, hu, hdj, ⟨h0, h1, h2, hma⟩, hmb⟩
  rw [hOff]; fperm hC

private theorem vkab_arr64_write6 {p : BitVec 64} {ws : List (BitVec 64)}
    (hw6 : ws.length = 6) (w0 w1 w2 w3 w4 w5 : BitVec 64) {P : Mem 64 → Prop} {mR m : Mem 64}
    (hm : (array64 p ws ⋆ (P ⋆ Eq mR)) m) :
    let m1 := storeMem m i64 p w0; let m2 := storeMem m1 i64 (p + 8#64) w1
    let m3 := storeMem m2 i64 (p + 16#64) w2; let m4 := storeMem m3 i64 (p + 24#64) w3
    let m5 := storeMem m4 i64 (p + 32#64) w4; let m6 := storeMem m5 i64 (p + 40#64) w5
    (storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
     storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64)) ∧
    ((∃ Q, (Q ⋆ Eq mR) m1) ∧ (∃ Q, (Q ⋆ Eq mR) m2) ∧ (∃ Q, (Q ⋆ Eq mR) m3) ∧
     (∃ Q, (Q ⋆ Eq mR) m4) ∧ (∃ Q, (Q ⋆ Eq mR) m5) ∧
     (array64 p [w0, w1, w2, w3, w4, w5] ⋆ (P ⋆ Eq mR)) m6) := by
  obtain ⟨s0, h1⟩ := vkab_array64_store (i := 0) (by omega) w0 hm
  rw [show p + BitVec.ofNat 64 (8 * 0) = p by simp] at s0 h1
  obtain ⟨s1, h2⟩ := vkab_array64_store (i := 1) (by simp [hw6]) w1 h1
  obtain ⟨s2, h3⟩ := vkab_array64_store (i := 2) (by simp [hw6]) w2 h2
  obtain ⟨s3, h4⟩ := vkab_array64_store (i := 3) (by simp [hw6]) w3 h3
  obtain ⟨s4, h5⟩ := vkab_array64_store (i := 4) (by simp [hw6]) w4 h4
  obtain ⟨s5, h6⟩ := vkab_array64_store (i := 5) (by simp [hw6]) w5 h5
  have hwEq : ((((((ws.set 0 w0).set 1 w1).set 2 w2).set 3 w3).set 4 w4).set 5 w5) =
      [w0, w1, w2, w3, w4, w5] := by
    rcases ws with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩
      <;> simp at hw6; rfl
  rw [hwEq] at h6
  exact ⟨⟨s0, s1, s2, s3, s4, s5⟩,
    ⟨⟨_, by fperm h1⟩, ⟨_, by fperm h2⟩, ⟨_, by fperm h3⟩,
     ⟨_, by fperm h4⟩, ⟨_, by fperm h5⟩, h6⟩⟩

private theorem vkab_descSlot_write24 {p : BitVec 64}
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 :
      BitVec 64) {P : Mem 64 → Prop} {mR m : Mem 64}
    (hm : (VkabStepV3DescSlot p ⋆ (P ⋆ Eq mR)) m) :
    let m1 := storeMem m i64 p w0; let m2 := storeMem m1 i64 (p + 8#64) w1
    let m3 := storeMem m2 i64 (p + 16#64) w2; let m4 := storeMem m3 i64 (p + 24#64) w3
    let m5 := storeMem m4 i64 (p + 32#64) w4; let m6 := storeMem m5 i64 (p + 40#64) w5
    let m7 := storeMem m6 i64 (p + 48#64) w6; let m8 := storeMem m7 i64 (p + 56#64) w7
    let m9 := storeMem m8 i64 (p + 64#64) w8; let m10 := storeMem m9 i64 (p + 72#64) w9
    let m11 := storeMem m10 i64 (p + 80#64) w10; let m12 := storeMem m11 i64 (p + 88#64) w11
    let m13 := storeMem m12 i64 (p + 96#64) w12; let m14 := storeMem m13 i64 (p + 104#64) w13
    let m15 := storeMem m14 i64 (p + 112#64) w14; let m16 := storeMem m15 i64 (p + 120#64) w15
    let m17 := storeMem m16 i64 (p + 128#64) w16; let m18 := storeMem m17 i64 (p + 136#64) w17
    let m19 := storeMem m18 i64 (p + 144#64) w18; let m20 := storeMem m19 i64 (p + 152#64) w19
    let m21 := storeMem m20 i64 (p + 160#64) w20; let m22 := storeMem m21 i64 (p + 168#64) w21
    let m23 := storeMem m22 i64 (p + 176#64) w22; let m24 := storeMem m23 i64 (p + 184#64) w23
    (storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
     storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
     storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧ storeOk m8 i64 (p + 64#64) ∧
     storeOk m9 i64 (p + 72#64) ∧ storeOk m10 i64 (p + 80#64) ∧ storeOk m11 i64 (p + 88#64)) ∧
    (storeOk m12 i64 (p + 96#64) ∧ storeOk m13 i64 (p + 104#64) ∧ storeOk m14 i64 (p + 112#64) ∧
     storeOk m15 i64 (p + 120#64) ∧ storeOk m16 i64 (p + 128#64) ∧ storeOk m17 i64 (p + 136#64) ∧
     storeOk m18 i64 (p + 144#64) ∧ storeOk m19 i64 (p + 152#64) ∧ storeOk m20 i64 (p + 160#64) ∧
     storeOk m21 i64 (p + 168#64) ∧ storeOk m22 i64 (p + 176#64) ∧
     storeOk m23 i64 (p + 184#64)) ∧
    ((∃ Q, (Q ⋆ Eq mR) m1) ∧ (∃ Q, (Q ⋆ Eq mR) m2) ∧ (∃ Q, (Q ⋆ Eq mR) m3) ∧
     (∃ Q, (Q ⋆ Eq mR) m4) ∧ (∃ Q, (Q ⋆ Eq mR) m5) ∧ (∃ Q, (Q ⋆ Eq mR) m6) ∧
     (∃ Q, (Q ⋆ Eq mR) m7) ∧ (∃ Q, (Q ⋆ Eq mR) m8) ∧ (∃ Q, (Q ⋆ Eq mR) m9) ∧
     (∃ Q, (Q ⋆ Eq mR) m10) ∧ (∃ Q, (Q ⋆ Eq mR) m11) ∧ (∃ Q, (Q ⋆ Eq mR) m12) ∧
     (∃ Q, (Q ⋆ Eq mR) m14) ∧ (∃ Q, (Q ⋆ Eq mR) m16) ∧ (∃ Q, (Q ⋆ Eq mR) m18) ∧
     (∃ Q, (Q ⋆ Eq mR) m20) ∧
     (array64 p [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11,
                 w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23] ⋆
       (P ⋆ Eq mR)) m24) := by
  obtain ⟨mS, mRest, hu, hdj, ⟨ws, hw24, hArr⟩, hRest⟩ := sep_iff.mp hm
  have hm0 : (array64 p ws ⋆ (P ⋆ Eq mR)) m := sep_iff.mpr ⟨mS, mRest, hu, hdj, hArr, hRest⟩
  let ws0 := ws.take 6; let ws1 := (ws.drop 6).take 6
  let ws2 := (ws.drop 12).take 6; let ws3 := ws.drop 18
  have hSplit : ws = ws0 ++ ws1 ++ ws2 ++ ws3 := by
    simp only [ws0, ws1, ws2, ws3, List.append_assoc]
    rw [show ws.drop 18 = (ws.drop 12).drop 6 by rw [List.drop_drop], List.take_append_drop,
        show ws.drop 12 = (ws.drop 6).drop 6 by rw [List.drop_drop], List.take_append_drop,
        List.take_append_drop]
  have hl0 : ws0.length = 6 := by simp [ws0, hw24]
  have hl1 : ws1.length = 6 := by simp [ws1, hw24]
  have hl2 : ws2.length = 6 := by simp [ws2, hw24]
  have hl3 : ws3.length = 6 := by simp [ws3, hw24]
  have hAdd := fun (a b : Nat) => show p + BitVec.ofNat 64 a + BitVec.ofNat 64 b =
    p + BitVec.ofNat 64 (a + b) by rw [BitVec.add_assoc]; congr 1; wnf_omega
  rw [hSplit, vkab_array64_append, vkab_array64_append, vkab_array64_append,
      List.length_append, List.length_append, List.length_append, hl0, hl1, hl2] at hm0
  obtain ⟨⟨s0, s1, s2, s3, s4, s5⟩, ⟨k1, k2, k3, k4, k5, hm6⟩⟩ :=
    vkab_arr64_write6 hl0 w0 w1 w2 w3 w4 w5 (by fperm hm0)
  have hm6' : ((array64 p [w0, w1, w2, w3, w4, w5] ⋆ array64 (p + 48#64) ws1 ⋆
      array64 (p + 96#64) ws2 ⋆ array64 (p + 144#64) ws3 ⋆ P) ⋆ Eq mR) _ := fperm% hm6
  have k6 : ∃ Q, (Q ⋆ Eq mR) _ := ⟨_, hm6'⟩
  obtain ⟨⟨s6, s7, s8, s9, s10, s11⟩, ⟨k7, k8, k9, k10, k11, hm12⟩⟩ :=
    vkab_arr64_write6 hl1 w6 w7 w8 w9 w10 w11 (by fperm hm6)
  have hm12' : ((array64 p [w0, w1, w2, w3, w4, w5] ⋆
      array64 (p + 48#64) [w6, w7, w8, w9, w10, w11] ⋆
      array64 (p + 96#64) ws2 ⋆ array64 (p + 144#64) ws3 ⋆ P) ⋆ Eq mR) _ := fperm% hm12
  have k12 : ∃ Q, (Q ⋆ Eq mR) _ := ⟨_, hm12'⟩
  obtain ⟨⟨s12, s13, s14, s15, s16, s17⟩, ⟨_, k14, _, k16, _, hm18⟩⟩ :=
    vkab_arr64_write6 hl2 w12 w13 w14 w15 w16 w17 (by fperm hm12)
  have hm18' : ((array64 p [w0, w1, w2, w3, w4, w5] ⋆
      array64 (p + 48#64) [w6, w7, w8, w9, w10, w11] ⋆
      array64 (p + 96#64) [w12, w13, w14, w15, w16, w17] ⋆
      array64 (p + 144#64) ws3 ⋆ P) ⋆ Eq mR) _ := fperm% hm18
  have k18 : ∃ Q, (Q ⋆ Eq mR) _ := ⟨_, hm18'⟩
  obtain ⟨⟨s18, s19, s20, s21, s22, s23⟩, ⟨_, k20, _, _, _, hm24⟩⟩ :=
    vkab_arr64_write6 hl3 w18 w19 w20 w21 w22 w23 (by fperm hm18)
  simp only [hAdd] at s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23
  simp only [hAdd] at k7 k8 k9 k10 k11 k12 k14 k16 k18 k20 hm24
  have hJoin : array64 p [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11,
      w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23] =
      (array64 p [w0, w1, w2, w3, w4, w5] ⋆ array64 (p + 48#64) [w6, w7, w8, w9, w10, w11] ⋆
       array64 (p + 96#64) [w12, w13, w14, w15, w16, w17] ⋆
       array64 (p + 144#64) [w18, w19, w20, w21, w22, w23]) := by
    have hL : [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11,
        w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23] =
        ([w0, w1, w2, w3, w4, w5] ++ [w6, w7, w8, w9, w10, w11]) ++
        ([w12, w13, w14, w15, w16, w17] ++ [w18, w19, w20, w21, w22, w23]) := rfl
    rw [hL, vkab_array64_append, vkab_array64_append, vkab_array64_append]
    simp only [List.length_append, List.length_cons, List.length_nil, hAdd]
    funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  refine ⟨⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩,
    ⟨s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23⟩,
    ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k14, k16, k18, k20, ?_⟩⟩
  rw [hJoin]; fperm hm24

private theorem vkab_surf_pack_ro {p : BitVec 64} {s : VkabSurfModel} {m : Mem 64}
    (h : VkabSurfRoAt p s m) :
    loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 s.kind) ∧
    loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 s.cx) ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 s.cy) ∧
    loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 s.cz) ∧
    loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 s.ux) ∧
    loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 s.uy) ∧
    loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 s.uz) ∧
    loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 s.wx) ∧
    loadVal m i64 (p + 96#64) = some (BitVec.ofInt 64 s.wy) ∧
    loadVal m i64 (p + 104#64) = some (BitVec.ofInt 64 s.wz) ∧
    loadVal m i64 (p + 112#64) = some (BitVec.ofInt 64 s.r1) ∧
    loadVal m i64 (p + 120#64) = some (BitVec.ofInt 64 s.r2) := by
  rcases h with ⟨_, _, lK, _, lCx, lCy, lCz, lUx, lUy, lUz, _, _, _, lWx, lWy, lWz, lR1, lR2⟩
  exact ⟨lK, lCx, lCy, lCz, lUx, lUy, lUz, lWx, lWy, lWz, lR1, lR2⟩

private theorem vkab_bufs_desc_ro {p : BitVec 64} {sh : VkabShellModel} {caps : VkabShellCaps}
    {m : Mem 64} (h : VkabShellBufsRoAt p sh caps m) (hFit : VkabShellCapsFit sh.hdr caps) :
    ∃ ssp shp slp sfp sshp ssop : BitVec 64,
      loadVal m i64 (p + 16#64) = some ssp ∧ loadVal m i64 (p + 112#64) = some shp ∧
      loadVal m i64 (p + 128#64) = some slp ∧ loadVal m i64 (p + 144#64) = some sfp ∧
      loadVal m i64 (p + 160#64) = some sshp ∧ loadVal m i64 (p + 176#64) = some ssop ∧
      sh.surfs.length = sh.hdr.nSurfs ∧ sh.hes.length = sh.hdr.nHes ∧
      sh.loops.length = sh.hdr.nLoops ∧ sh.faces.length = sh.hdr.nFaces ∧
      sh.shells.length = sh.hdr.nShells ∧ sh.solids.length = sh.hdr.nSolids ∧
      (∀ (i : Nat) (hi : i < sh.surfs.length),
        VkabSurfRoAt (ssp + BitVec.ofNat 64 (128 * i)) (sh.surfs[i]'hi) m) ∧
      (∀ (i : Nat) (hi : i < sh.hes.length),
        VkabStepHeRoAt (shp + BitVec.ofNat 64 (32 * i)) (sh.hes[i]'hi) m) ∧
      (∀ (i : Nat) (hi : i < sh.loops.length),
        VkabStepLoopRoAt (slp + BitVec.ofNat 64 (16 * i)) (sh.loops[i]'hi) m) ∧
      (∀ (i : Nat) (hi : i < sh.faces.length),
        VkabFaceRoAt (sfp + BitVec.ofNat 64 (64 * i)) (sh.faces[i]'hi) m) ∧
      (∀ (i : Nat) (hi : i < sh.shells.length),
        VkabStepShellRoAt (sshp + BitVec.ofNat 64 (32 * i)) (sh.shells[i]'hi) m) ∧
      (∀ (i : Nat) (hi : i < sh.solids.length),
        VkabStepSolidRoAt (ssop + BitVec.ofNat 64 (16 * i)) (sh.solids[i]'hi) m) := by
  rcases h with ⟨_, ssp, _, _, _, _, _, shp, slp, sfp, sshp, ssop,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, lssp, _, _, _, _, _, _, _, _, _, _, _, lshp, _, lslp, _, lsfp, _, lsshp, _, lssop, _,
    hLens, _, ⟨_, hSurfs⟩, _, _, _, _, _, hHes, hLps, hFcs, hShs, hSols⟩
  obtain ⟨_, hls, _, _, _, _, _, hlh, hll, hlf, hlsh, hlsol⟩ := hLens hFit
  exact ⟨ssp, shp, slp, sfp, sshp, ssop, lssp, lshp, lslp, lsfp, lsshp, lssop,
    hls, hlh, hll, hlf, hlsh, hlsol, fun i hi => (hSurfs i hi).2, hHes, hLps, hFcs, hShs, hSols⟩

private theorem vkab_hdr_desc_ro {p : BitVec 64} {h : VkabShellHdrModel} {m : Mem 64}
    (hH : VkabShellHdrRoAt p h m) :
    loadVal m i64 p = some (BitVec.ofNat 64 h.nVerts) ∧
    loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 h.nCtrlPts) ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 h.nKnots) ∧
    loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 h.nPcurvePts) ∧
    loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 h.nPcurves) ∧
    loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 h.nEdges) ∧
    loadVal m i64 (p + 96#64) = some (BitVec.ofNat 64 h.coordScale) := by
  rcases hH with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
    lnv, _, lnc, lnk, lnp2, lnpc, lne, _, _, _, _, _, lcs, _⟩
  exact ⟨lnv, lnc, lnk, lnp2, lnpc, lne, lcs⟩

private theorem vkab_unpack_packed_geom {sbPtr dvp dcp dkp dp2p dpcp dep : BitVec 64}
    {sh : VkabShellModel} {QTopo R : Mem 64 → Prop} {m1 : Mem 64}
    (hPG : VkabStepV3PackedGeomAt sbPtr sh (QTopo ⋆ R) m1)
    (hRSb : ∀ mR, R mR →
      loadVal mR i64 sbPtr = some dvp ∧ loadVal mR i64 (sbPtr + 16#64) = some dcp ∧
      loadVal mR i64 (sbPtr + 32#64) = some dkp ∧ loadVal mR i64 (sbPtr + 48#64) = some dp2p ∧
      loadVal mR i64 (sbPtr + 64#64) = some dpcp ∧ loadVal mR i64 (sbPtr + 80#64) = some dep) :
    ∃ mR : Mem 64, R mR ∧
      (0 < sh.ctrlPts.length → dcp ≠ 0#64) ∧ (0 < sh.knots.length → dkp ≠ 0#64) ∧
      (0 < sh.pcurvePts.length → dp2p ≠ 0#64) ∧ (0 < sh.pcurves.length → dpcp ≠ 0#64) ∧
      ((VkabStepVertArrayAt dvp (vkabPackStepV3Verts sh) ⋆
        VkabStepCtrlPtArrayAt dcp sh.ctrlPts ⋆ VkabStepKnotArrayAt dkp sh.knots ⋆
        VkabStepPt2ArrayAt dp2p sh.pcurvePts ⋆ VkabStepPcurveArrayAt dpcp sh.pcurves ⋆
        VkabStepEdgeArrayAt dep (vkabPackStepV3Edges sh)) ⋆ QTopo ⋆ Eq mR) m1 := by
  rcases hPG with ⟨dvp', dcp', dkp', dp2p', dpcp', dep', _, _, hcN, hkN, hp2N, hpcN,
    l0', l1', l2', l3', l4', l5', hMem⟩
  obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp
    (fperm% hMem : (((VkabStepVertArrayAt dvp' (vkabPackStepV3Verts sh) ⋆
      VkabStepCtrlPtArrayAt dcp' sh.ctrlPts ⋆ VkabStepKnotArrayAt dkp' sh.knots ⋆
      VkabStepPt2ArrayAt dp2p' sh.pcurvePts ⋆ VkabStepPcurveArrayAt dpcp' sh.pcurves ⋆
      VkabStepEdgeArrayAt dep' (vkabPackStepV3Edges sh)) ⋆ QTopo) ⋆ R) m1)
  have hEq : ((_ ⋆ QTopo) ⋆ Eq mR) m1 := sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩
  obtain ⟨l0, l1, l2, l3, l4, l5⟩ := hRSb mR hRm
  have e0 : dvp' = dvp := Option.some.inj (l0'.symm.trans (vkab_load64_of_eq hEq l0))
  have e1 : dcp' = dcp := Option.some.inj (l1'.symm.trans (vkab_load64_of_eq hEq l1))
  have e2 : dkp' = dkp := Option.some.inj (l2'.symm.trans (vkab_load64_of_eq hEq l2))
  have e3 : dp2p' = dp2p := Option.some.inj (l3'.symm.trans (vkab_load64_of_eq hEq l3))
  have e4 : dpcp' = dpcp := Option.some.inj (l4'.symm.trans (vkab_load64_of_eq hEq l4))
  have e5 : dep' = dep := Option.some.inj (l5'.symm.trans (vkab_load64_of_eq hEq l5))
  subst e0 e1 e2 e3 e4 e5
  exact ⟨mR, hRm, hcN, hkN, hp2N, hpcN, by fperm hEq⟩

private theorem vkab_stepConeMax_bv (stepFlags : BitVec 64) :
    (stepFlags &&& 2#64 ≠ 0#64 →
      BitVec.ofNat 64 vkabStepConeMax3 = BitVec.ofNat 64 (vkabStepConeMax stepFlags.toNat)) ∧
    (stepFlags &&& 2#64 = 0#64 →
      BitVec.ofNat 64 vkabStepConeMax6 = BitVec.ofNat 64 (vkabStepConeMax stepFlags.toNat)) := by
  have hA : (stepFlags &&& 2#64).toNat = stepFlags.toNat &&& 2 := by
    rw [BitVec.toNat_and]; rfl
  refine ⟨fun hNe => ?_, fun hEq => ?_⟩
  · have hNZ : (stepFlags.toNat &&& 2) ≠ 0 := fun h => hNe (BitVec.eq_of_toNat_eq (hA.trans h))
    simp only [vkabStepConeMax, hNZ, ne_eq, not_false_eq_true, ↓reduceIte]
  · have hZ : (stepFlags.toNat &&& 2) = 0 := hA.symm.trans (congrArg BitVec.toNat hEq)
    simp only [vkabStepConeMax, hZ, ne_eq, not_true_eq_false, ↓reduceIte]

private theorem vkab_pack_face_kind_cases {fi : Nat} {sf : VkabFaceModel} {su : VkabSurfModel}
    {cs stepFlags : Nat} (hSuV : VkabSurfValid su) (hCs64 : sf.coneSemiS < 2 ^ 64) :
    let df := vkabPackStepV3Face fi sf su (cs : Int)
    let k := BitVec.setWidth 64 (BitVec.ofNat 32 su.kind)
    (k = 0#64 → 1#32 = BitVec.ofNat 32 df.surfKind ∧ 0#64 = BitVec.ofNat 64 df.rMajorS ∧
      0#64 = BitVec.ofNat 64 df.rMinorS ∧ su.kind ≠ vkabSurfCone) ∧
    (k ≠ 0#64 → k = 1#64 → 2#32 = BitVec.ofNat 32 df.surfKind ∧
      BitVec.ofInt 64 su.r1 * BitVec.ofNat 64 cs = BitVec.ofNat 64 df.rMajorS ∧
      0#64 = BitVec.ofNat 64 df.rMinorS ∧ su.kind ≠ vkabSurfCone) ∧
    (k ≠ 0#64 → k ≠ 1#64 → k = 3#64 → 3#32 = BitVec.ofNat 32 df.surfKind ∧
      BitVec.ofInt 64 su.r1 * BitVec.ofNat 64 cs = BitVec.ofNat 64 df.rMajorS ∧
      0#64 = BitVec.ofNat 64 df.rMinorS ∧ su.kind ≠ vkabSurfCone) ∧
    (k ≠ 0#64 → k ≠ 1#64 → k ≠ 3#64 → k = 2#64 →
      su.kind = vkabSurfCone ∧ 4#32 = BitVec.ofNat 32 df.surfKind ∧
      BitVec.ofNat 64 sf.coneROrigS = BitVec.ofNat 64 df.rMajorS ∧
      BitVec.ofNat 64 sf.coneSemiS = BitVec.ofNat 64 df.rMinorS ∧
      (BitVec.ofNat 64 sf.coneSemiS = 0#64 → ¬ (0 < sf.coneSemiS ∧
        sf.coneSemiS ≤ vkabStepConeMax stepFlags)) ∧
      ((BitVec.ofNat 64 (vkabStepConeMax stepFlags)).toNat <
        (BitVec.ofNat 64 sf.coneSemiS).toNat →
        ¬ (0 < sf.coneSemiS ∧ sf.coneSemiS ≤ vkabStepConeMax stepFlags)) ∧
      (BitVec.ofNat 64 sf.coneSemiS ≠ 0#64 →
        (BitVec.ofNat 64 sf.coneSemiS).toNat ≤
          (BitVec.ofNat 64 (vkabStepConeMax stepFlags)).toNat →
        0 < sf.coneSemiS ∧ sf.coneSemiS ≤ vkabStepConeMax stepFlags)) ∧
    (k ≠ 0#64 → k ≠ 1#64 → k ≠ 3#64 → k ≠ 2#64 → 5#32 = BitVec.ofNat 32 df.surfKind ∧
      BitVec.ofInt 64 su.r1 * BitVec.ofNat 64 cs = BitVec.ofNat 64 df.rMajorS ∧
      BitVec.ofInt 64 su.r2 * BitVec.ofNat 64 cs = BitVec.ofNat 64 df.rMinorS ∧
      su.kind ≠ vkabSurfCone) := by
  have hKLe : su.kind ≤ 4 := hSuV.2.1
  have hK32 : su.kind < 2 ^ 32 := by omega
  have hKeq := fun (n : Nat) (h : BitVec.setWidth 64 (BitVec.ofNat 32 su.kind) = BitVec.ofNat 64 n)
      (hn : n < 2 ^ 64) => by
    have := congrArg BitVec.toNat h
    rwa [vkab_bv32_zext64_toNat _ hK32, vkab_bv64_ofNat_toNat hn] at this
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hCyl, _, hTo⟩ := hSuV
  have hCm64 : vkabStepConeMax stepFlags < 2 ^ 64 := by
    unfold vkabStepConeMax; split <;> decide
  refine ⟨fun h0 => ?_, fun _ h1 => ?_, fun _ _ h3 => ?_, fun _ _ _ h2 => ?_,
    fun h0 h1 h3 h2 => ?_⟩
  · have hk := hKeq 0 h0 (by decide)
    simp only [vkabPackStepV3Face, vkabSurfKindToStepV3, hk, vkabSurfPlane, vkabSurfCone]
    exact ⟨rfl, rfl, rfl, by decide⟩
  · have hk := hKeq 1 h1 (by decide)
    have hR1pos : 0 ≤ su.r1 := by have := hCyl (Or.inl hk); omega
    simp only [vkabPackStepV3Face, vkabSurfKindToStepV3, hk, vkabSurfPlane, vkabSurfCylinder,
      vkabSurfCone, vkabStepSurfCylinder]
    exact ⟨rfl, vkab_bv64_mul_nonneg_nat hR1pos, rfl, by decide⟩
  · have hk := hKeq 3 h3 (by decide)
    have hR1pos : 0 ≤ su.r1 := by have := hCyl (Or.inr hk); omega
    simp only [vkabPackStepV3Face, vkabSurfKindToStepV3, hk, vkabSurfPlane, vkabSurfCylinder,
      vkabSurfSphere, vkabSurfCone, vkabStepSurfSphere]
    exact ⟨rfl, vkab_bv64_mul_nonneg_nat hR1pos, rfl, by decide⟩
  · have hk := hKeq 2 h2 (by decide)
    simp only [vkabPackStepV3Face, vkabSurfKindToStepV3, hk, vkabSurfPlane, vkabSurfCylinder,
      vkabSurfSphere, vkabSurfCone, vkabStepSurfCone]
    refine ⟨trivial, rfl, rfl, rfl, fun hz hOk => ?_, fun hgt hOk => ?_, fun hnz hle => ?_⟩
    · have := congrArg BitVec.toNat hz; rw [vkab_bv64_ofNat_toNat hCs64] at this
      change sf.coneSemiS = 0 at this; omega
    · rw [vkab_bv64_ofNat_toNat hCm64, vkab_bv64_ofNat_toNat hCs64] at hgt; omega
    · exact ⟨vkab_nat_pos_of_ne0 hnz, vkab_nat_le_of_bv_le hCs64 hCm64 hle⟩
  · have hk4 : su.kind = 4 := by
      have n0 : su.kind ≠ 0 := fun h => h0 (by rw [h]; rfl)
      have n1 : su.kind ≠ 1 := fun h => h1 (by rw [h]; rfl)
      have n2 : su.kind ≠ 2 := fun h => h2 (by rw [h]; rfl)
      have n3 : su.kind ≠ 3 := fun h => h3 (by rw [h]; rfl)
      omega
    have hT := hTo hk4
    simp only [vkabPackStepV3Face, vkabSurfKindToStepV3, hk4, vkabSurfPlane, vkabSurfCylinder,
      vkabSurfSphere, vkabSurfCone, vkabSurfTorus, vkabStepSurfTorus]
    exact ⟨rfl, vkab_bv64_mul_nonneg_nat (by omega), vkab_bv64_mul_nonneg_nat (by omega),
      by decide⟩

private theorem vkab_cone_fail_contra {sh : VkabShellModel} {stepFlags i : Nat}
    (hi : i < sh.faces.length)
    (hSuLt : (sh.faces[i]'hi).surfId < sh.surfs.length)
    (hCone : (sh.surfs[(sh.faces[i]'hi).surfId]'hSuLt).kind = vkabSurfCone)
    (hBad : ¬ (0 < (sh.faces[i]'hi).coneSemiS ∧
      (sh.faces[i]'hi).coneSemiS ≤ vkabStepConeMax stepFlags)) :
    ¬ VkabShellConesOk sh stepFlags := fun hOk => by
  have h1 := hOk i hi; dsimp only at h1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hSuLt, Option.getD_some] at h1
  exact hBad (h1 hCone)

private theorem vkab_pack_desc_finish {descPtr dvp dcp dkp dp2p dpcp dep dhp dlp dfp dshp dsop :
    BitVec 64} {sh : VkabShellModel} {stepFlags : BitVec 64} {R : Mem 64 → Prop}
    {mR mEnd : Mem 64} (hRm : R mR)
    (hdvpNe : dvp ≠ 0#64) (hdepNe : dep ≠ 0#64) (hdhpNe : dhp ≠ 0#64) (hdlpNe : dlp ≠ 0#64)
    (hdfpNe : dfp ≠ 0#64) (hdshpNe : dshp ≠ 0#64) (hdsopNe : dsop ≠ 0#64)
    (hdcpNe : 0 < sh.ctrlPts.length → dcp ≠ 0#64) (hdkpNe : 0 < sh.knots.length → dkp ≠ 0#64)
    (hdp2pNe : 0 < sh.pcurvePts.length → dp2p ≠ 0#64)
    (hdpcpNe : 0 < sh.pcurves.length → dpcp ≠ 0#64)
    (hMem : (array64 descPtr
        [ dvp, BitVec.ofNat 64 sh.hdr.nVerts, dcp, BitVec.ofNat 64 sh.hdr.nCtrlPts,
          dkp, BitVec.ofNat 64 sh.hdr.nKnots, dp2p, BitVec.ofNat 64 sh.hdr.nPcurvePts,
          dpcp, BitVec.ofNat 64 sh.hdr.nPcurves, dep, BitVec.ofNat 64 sh.hdr.nEdges,
          dhp, BitVec.ofNat 64 sh.hdr.nHes, dlp, BitVec.ofNat 64 sh.hdr.nLoops,
          dfp, BitVec.ofNat 64 sh.hdr.nFaces, dshp, BitVec.ofNat 64 sh.hdr.nShells,
          dsop, BitVec.ofNat 64 sh.hdr.nSolids, stepFlags, 0#64 ] ⋆
      VkabStepVertArrayAt dvp (vkabPackStepV3Verts sh) ⋆
      VkabStepCtrlPtArrayAt dcp sh.ctrlPts ⋆ VkabStepKnotArrayAt dkp sh.knots ⋆
      VkabStepPt2ArrayAt dp2p sh.pcurvePts ⋆ VkabStepPcurveArrayAt dpcp sh.pcurves ⋆
      VkabStepEdgeArrayAt dep (vkabPackStepV3Edges sh) ⋆
      VkabStepHeArrayAt dhp sh.hes ⋆ VkabStepLoopArrayAt dlp sh.loops ⋆
      VkabStepFaceArrayAt dfp (vkabPackStepV3Faces sh) ⋆
      VkabStepShellArrayAt dshp sh.shells ⋆ VkabStepSolidArrayAt dsop sh.solids ⋆
      Eq mR) mEnd) :
    (VkabStepV3PackedSceneAt descPtr sh stepFlags.toNat ⋆ R) mEnd := by
  have hFlEq : stepFlags = BitVec.ofNat 64 stepFlags.toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hFlEq] at hMem
  have hTh := vkab_thaw_eq hRm (fperm% hMem)
  obtain ⟨ma, mb, hu, hdj, hma, hmb⟩ := sep_iff.mp hTh
  exact sep_iff.mpr ⟨ma, mb, hu, hdj,
    ⟨dvp, dcp, dkp, dp2p, dpcp, dep, dhp, dlp, dfp, dshp, dsop,
     hdvpNe, hdepNe, hdhpNe, hdlpNe, hdfpNe, hdshpNe, hdsopNe, hdcpNe, hdkpNe, hdp2pNe, hdpcpNe,
     by unfold VkabStepV3DescAt; fperm hma⟩, hmb⟩

private theorem vkab_pack_desc_null_fail {Γ : Env}
    (hWt : Γ.Has "brep_vkab_check_shell_watertight" vkabCheckShellWatertightSpec)
    {hdrPtr bufsPtr sbPtr stepFlags descPtr : BitVec 64} {m : Mem 64} {Q : Cont [i64]} {X : XPost}
    (hNull : hdrPtr = 0#64 ∨ bufsPtr = 0#64 ∨ sbPtr = 0#64 ∨ descPtr = 0#64)
    (hQ : Q (BitVec.ofNat 64 vkabErrCertFail, ()) m) :
    Func.wp Γ brep_vkab_pack_step_v3_desc.body
      (hdrPtr, bufsPtr, sbPtr, stepFlags, descPtr, ()) m Q X := by
  dsimp [brep_vkab_pack_step_v3_desc]
  unfold Func.wp brep_vkab_pack_step_v3_desc_body
  rcases hNull with rfl | rfl | rfl | rfl
  · fsteps_straight; fguard => _ _; · exact hQ
    fsteps_straight; fguard => _ _; · exact hQ
    fsteps_straight; fguard => _ _; · exact hQ
    fsteps_straight; apply wp_call_of_spec; apply hWt
    dsimp only [vals, Arg.val, vkabCheckShellWatertightSpec]
    left; refine ⟨Or.inl rfl, ?_⟩; fsteps_straight; fguard => _ _; exact hQ
  · fsteps_straight; fguard => _ _; · exact hQ
    fsteps_straight; fguard => _ _; · exact hQ
    fsteps_straight; fguard => _ _; · exact hQ
    fsteps_straight; apply wp_call_of_spec; apply hWt
    dsimp only [vals, Arg.val, vkabCheckShellWatertightSpec]
    left; refine ⟨Or.inr rfl, ?_⟩; fsteps_straight; fguard => _ _; exact hQ
  · fsteps_straight; fguard => _ _; · exact hQ
  · fsteps_straight; fguard => _ _; · exact hQ
    fsteps_straight; fguard => _ _; · exact hQ

private theorem vkab_pack_desc_topo_contra {h : VkabShellHdrModel} {c : VkabShellCaps}
    (hnh : h.nHes < 2 ^ 64) (hnl : h.nLoops < 2 ^ 64) (hnf : h.nFaces < 2 ^ 64)
    (hnsh : h.nShells < 2 ^ 64) (hnsol : h.nSolids < 2 ^ 64)
    (hhC : c.hesCap < 2 ^ 64) (hlC : c.loopsCap < 2 ^ 64) (hfC : c.facesCap < 2 ^ 64)
    (hshC : c.shellsCap < 2 ^ 64) (hsoC : c.solidsCap < 2 ^ 64) :
    ((BitVec.ofNat 64 c.hesCap).toNat < (BitVec.ofNat 64 h.nHes).toNat →
      ¬ VkabStepV3BufCapsFit h c) ∧
    ((BitVec.ofNat 64 c.loopsCap).toNat < (BitVec.ofNat 64 h.nLoops).toNat →
      ¬ VkabStepV3BufCapsFit h c) ∧
    ((BitVec.ofNat 64 c.facesCap).toNat < (BitVec.ofNat 64 h.nFaces).toNat →
      ¬ VkabStepV3BufCapsFit h c) ∧
    ((BitVec.ofNat 64 c.shellsCap).toNat < (BitVec.ofNat 64 h.nShells).toNat →
      ¬ VkabStepV3BufCapsFit h c) ∧
    ((BitVec.ofNat 64 c.solidsCap).toNat < (BitVec.ofNat 64 h.nSolids).toNat →
      ¬ VkabStepV3BufCapsFit h c) := by
  refine ⟨fun h0 hf => ?_, fun h0 hf => ?_, fun h0 hf => ?_, fun h0 hf => ?_, fun h0 hf => ?_⟩
  · have := hf.2.2.2.2.2.2.1
    rw [vkab_bv64_ofNat_toNat hhC, vkab_bv64_ofNat_toNat hnh] at h0; omega
  · have := hf.2.2.2.2.2.2.2.1
    rw [vkab_bv64_ofNat_toNat hlC, vkab_bv64_ofNat_toNat hnl] at h0; omega
  · have := hf.2.2.2.2.2.2.2.2.1
    rw [vkab_bv64_ofNat_toNat hfC, vkab_bv64_ofNat_toNat hnf] at h0; omega
  · have := hf.2.2.2.2.2.2.2.2.2.1
    rw [vkab_bv64_ofNat_toNat hshC, vkab_bv64_ofNat_toNat hnsh] at h0; omega
  · have := hf.2.2.2.2.2.2.2.2.2.2
    rw [vkab_bv64_ofNat_toNat hsoC, vkab_bv64_ofNat_toNat hnsol] at h0; omega

private theorem vkab_pack_desc_geom_tgt {sbPtr descPtr dvp dcp dkp dp2p dpcp dep dhp dlp dfp
    dshp dsop : BitVec 64} {h : VkabShellHdrModel} {dstCaps : VkabShellCaps}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hdvpNe : dvp ≠ 0#64) (hdepNe : dep ≠ 0#64)
    (hdcpNe : 0 < h.nCtrlPts → dcp ≠ 0#64) (hdkpNe : 0 < h.nKnots → dkp ≠ 0#64)
    (hdp2pNe : 0 < h.nPcurvePts → dp2p ≠ 0#64) (hdpcpNe : 0 < h.nPcurves → dpcp ≠ 0#64)
    (hvC : dstCaps.vertsCap < 2 ^ 64) (hcC : dstCaps.ctrlCap < 2 ^ 64)
    (hkC : dstCaps.knotsCap < 2 ^ 64) (hp2C : dstCaps.pcurvePtCap < 2 ^ 64)
    (hpcC : dstCaps.pcurvesCap < 2 ^ 64) (heC : dstCaps.edgesCap < 2 ^ 64)
    (ldvp0 : loadVal m i64 sbPtr = some dvp)
    (lvc0 : loadVal m i64 (sbPtr + 8#64) = some (BitVec.ofNat 64 dstCaps.vertsCap))
    (ldcp0 : loadVal m i64 (sbPtr + 16#64) = some dcp)
    (lcc0 : loadVal m i64 (sbPtr + 24#64) = some (BitVec.ofNat 64 dstCaps.ctrlCap))
    (ldkp0 : loadVal m i64 (sbPtr + 32#64) = some dkp)
    (lkc0 : loadVal m i64 (sbPtr + 40#64) = some (BitVec.ofNat 64 dstCaps.knotsCap))
    (ldp2p0 : loadVal m i64 (sbPtr + 48#64) = some dp2p)
    (lp2c0 : loadVal m i64 (sbPtr + 56#64) = some (BitVec.ofNat 64 dstCaps.pcurvePtCap))
    (ldpcp0 : loadVal m i64 (sbPtr + 64#64) = some dpcp)
    (lpcc0 : loadVal m i64 (sbPtr + 72#64) = some (BitVec.ofNat 64 dstCaps.pcurvesCap))
    (ldep0 : loadVal m i64 (sbPtr + 80#64) = some dep)
    (lec0 : loadVal m i64 (sbPtr + 88#64) = some (BitVec.ofNat 64 dstCaps.edgesCap))
    (hTopoFit : h.nHes ≤ dstCaps.hesCap ∧ h.nLoops ≤ dstCaps.loopsCap ∧
      h.nFaces ≤ dstCaps.facesCap ∧ h.nShells ≤ dstCaps.shellsCap ∧ h.nSolids ≤ dstCaps.solidsCap)
    (hOnAllFit : VkabStepV3BufCapsFit h dstCaps →
      (∀ mR, R mR →
        loadVal mR i64 sbPtr = some dvp ∧ loadVal mR i64 (sbPtr + 16#64) = some dcp ∧
        loadVal mR i64 (sbPtr + 32#64) = some dkp ∧ loadVal mR i64 (sbPtr + 48#64) = some dp2p ∧
        loadVal mR i64 (sbPtr + 64#64) = some dpcp ∧ loadVal mR i64 (sbPtr + 80#64) = some dep ∧
        loadVal mR i64 (sbPtr + 96#64) = some dhp ∧ loadVal mR i64 (sbPtr + 112#64) = some dlp ∧
        loadVal mR i64 (sbPtr + 128#64) = some dfp ∧ loadVal mR i64 (sbPtr + 144#64) = some dshp ∧
        loadVal mR i64 (sbPtr + 160#64) = some dsop) ∧
      (VkabWord64Slots dvp (4 * h.nVerts) ⋆ VkabWord64Slots dcp (4 * h.nCtrlPts) ⋆
       VkabWord64Slots dkp (2 * h.nKnots) ⋆ VkabWord64Slots dp2p (2 * h.nPcurvePts) ⋆
       VkabStepPcurveSlots dpcp h.nPcurves ⋆ VkabStepEdgeSlots dep h.nEdges ⋆
       VkabU32x8Slots dhp h.nHes ⋆ VkabU32x4Slots dlp h.nLoops ⋆
       VkabStepFaceSlots dfp h.nFaces ⋆ VkabStepShellSlots dshp h.nShells ⋆
       VkabU32x4Slots dsop h.nSolids ⋆ VkabStepV3DescSlot descPtr ⋆ R) m) :
    VkabStepGeomTargetAt sbPtr h dstCaps.vertsCap dstCaps.ctrlCap dstCaps.knotsCap
      dstCaps.pcurvePtCap dstCaps.pcurvesCap dstCaps.edgesCap
      ((VkabU32x8Slots dhp h.nHes ⋆ VkabU32x4Slots dlp h.nLoops ⋆
        VkabStepFaceSlots dfp h.nFaces ⋆ VkabStepShellSlots dshp h.nShells ⋆
        VkabU32x4Slots dsop h.nSolids ⋆ VkabStepV3DescSlot descPtr) ⋆ R) m := by
  refine ⟨dvp, dcp, dkp, dp2p, dpcp, dep, hvC, hcC, hkC, hp2C, hpcC, heC,
    ldvp0, lvc0, ldcp0, lcc0, ldkp0, lkc0, ldp2p0, lp2c0, ldpcp0, lpcc0, ldep0, lec0,
    ⟨hdvpNe, hdepNe, hdcpNe, hdkpNe, hdp2pNe, hdpcpNe⟩, fun hGF => ?_⟩
  have hAllF : VkabStepV3BufCapsFit h dstCaps :=
    ⟨hGF.1, hGF.2.1, hGF.2.2.1, hGF.2.2.2.1, hGF.2.2.2.2.1, hGF.2.2.2.2.2,
     hTopoFit.1, hTopoFit.2.1, hTopoFit.2.2.1, hTopoFit.2.2.2.1, hTopoFit.2.2.2.2⟩
  obtain ⟨hRSb, hMemF⟩ := hOnAllFit hAllF
  let QTopo := VkabU32x8Slots dhp h.nHes ⋆ VkabU32x4Slots dlp h.nLoops ⋆
    VkabStepFaceSlots dfp h.nFaces ⋆ VkabStepShellSlots dshp h.nShells ⋆
    VkabU32x4Slots dsop h.nSolids ⋆ VkabStepV3DescSlot descPtr
  refine ⟨fun mRT hRT => ?_, by fperm hMemF⟩
  obtain ⟨m1, mR, hu, hdj, h1, hRm⟩ := sep_iff.mp (hRT : (QTopo ⋆ R) mRT)
  have hEq : (Eq mR ⋆ QTopo) mRT := by
    have h0 : (QTopo ⋆ Eq mR) mRT := sep_iff.mpr ⟨m1, mR, hu, hdj, h1, rfl⟩; fperm h0
  obtain ⟨a1, a2, a3, a4, a5, a6, _, _, _, _, _⟩ := hRSb mR hRm
  exact ⟨loadVal_frame hEq a1, loadVal_frame hEq a2, loadVal_frame hEq a3,
    loadVal_frame hEq a4, loadVal_frame hEq a5, loadVal_frame hEq a6⟩

private theorem vkab_pack_loop_done {n : Nat} {i : BitVec 64} (hn64 : n < 2 ^ 64)
    (hiLe : i.toNat ≤ n) (hiDone : (BitVec.ofNat 64 n).toNat ≤ i.toNat) :
    i.toNat = n := by rw [vkab_bv64_ofNat_toNat hn64] at hiDone; omega

private theorem vkab_pack_arr_init {α : Type} {Arr : BitVec 64 → List α → Mem 64 → Prop}
    {Slots : BitVec 64 → Nat → Mem 64 → Prop} {base : BitVec 64} {xs : List α} {n stride : Nat}
    {Rest : Mem 64 → Prop} {mR m : Mem 64} (hNil : Arr base [] = emp)
    (hm : (Slots base n ⋆ Rest ⋆ Eq mR) m) :
    (0 : BitVec 64).toNat ≤ n ∧
    (Arr base (xs.take (0 : BitVec 64).toNat) ⋆
     Slots (base + BitVec.ofNat 64 (stride * (0 : BitVec 64).toNat))
       (n - (0 : BitVec 64).toNat) ⋆ Rest ⋆ Eq mR) m := by
  refine ⟨Nat.zero_le _, ?_⟩
  simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, hNil,
    Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]; fperm hm

private theorem vkab_pack_arr_done {α : Type} {Arr : BitVec 64 → List α → Mem 64 → Prop}
    {Slots : BitVec 64 → Nat → Mem 64 → Prop} {base : BitVec 64} {xs : List α} {n stride : Nat}
    {i : BitVec 64} {Rest : Mem 64 → Prop} {mR m : Mem 64} (hEnd : i.toNat = n)
    (hLen : xs.length ≤ n) (hS0 : Slots (base + BitVec.ofNat 64 (stride * n)) 0 = emp)
    (hm : (Arr base (xs.take i.toNat) ⋆
      Slots (base + BitVec.ofNat 64 (stride * i.toNat)) (n - i.toNat) ⋆ Rest ⋆ Eq mR) m) :
    (Arr base xs ⋆ Rest ⋆ Eq mR) m := by
  rw [hEnd, Nat.sub_self, List.take_of_length_le hLen, hS0] at hm; fperm hm

/-! ## 2. Function `25`: `brep_vkab_pack_step_v3_desc_wp` -/

/-- 25. `brep_vkab_pack_step_v3_desc_wp` (exact Tier-1 packer to `VkabStepV3PackedSceneAt`). -/
public theorem vkab_pack_step_v3_desc_wp (Γ : Env)
    (hWt : Γ.Has "brep_vkab_check_shell_watertight" vkabCheckShellWatertightSpec)
    (hGeom : Γ.Has "brep_vkab_pack_step_v3_geom" vkabPackStepV3GeomSpec) :
    ∀ xs m Q X, vkabPackStepV3DescSpec xs m Q X →
      Func.wp Γ brep_vkab_pack_step_v3_desc.body xs m Q X := by
  dsimp [brep_vkab_pack_step_v3_desc]
  rintro ⟨hdrPtr, bufsPtr, sbPtr, stepFlags, descPtr, ⟨⟩⟩ m Q X hPre
  rcases hPre with ⟨hNull, hQ⟩ |
    ⟨hhNe, hbNe, hsbNe, hdNe, sh, srcCaps, dstCaps, R, hHdr0, hBufs0, hRRo, hTgt, hQ⟩
  · exact vkab_pack_desc_null_fail hWt hNull hQ
  unfold Func.wp brep_vkab_pack_step_v3_desc_body
  let OkPred := stepFlags.toNat ≤ vkabStepMaxFlags ∧ VkabShellWatertight sh ∧
    VkabShellCapsFit sh.hdr srcCaps ∧ VkabStepV3BufCapsFit sh.hdr dstCaps ∧
    VkabShellConesOk sh stepFlags.toNat
  have hHold : VkabHold (∀ (rc : BitVec 64) (m' : Mem 64),
      (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) → (rc = 1#64 ↔ OkPred) →
      (rc = 1#64 → (VkabStepV3PackedSceneAt descPtr sh stepFlags.toNat ⋆ R) m') →
      Q (rc, ()) m') := ⟨hQ⟩; clear hQ
  have hF6 := fun mx (hN : ¬ OkPred) =>
    hHold.val 6#64 mx (.inr (.inr rfl)) ⟨fun h => (by cases h), fun h => absurd h hN⟩
      (fun h => (by cases h))
  have hF5 := fun mx (hN : ¬ OkPred) =>
    hHold.val 5#64 mx (.inr (.inl rfl)) ⟨fun h => (by cases h), fun h => absurd h hN⟩
      (fun h => (by cases h))
  fsteps_straight; fguard => _ _; fsteps_straight; fguard => _ _
  fsteps_straight; fguard => hFlGt hFlLe
  · exact hF6 m fun h => by have := h.1; unfold vkabStepMaxFlags at this; omega
  have hFl3 : stepFlags.toNat ≤ vkabStepMaxFlags := by unfold vkabStepMaxFlags; exact hFlLe
  fsteps_straight; apply wp_call_of_spec; apply hWt
  dsimp only [vals, Arg.val, vkabCheckShellWatertightSpec]
  right; refine ⟨hhNe, hbNe, sh, srcCaps, hHdr0, hBufs0, fun rc hDisj hIff _ => ?_⟩
  fsteps_straight; fguard => hNe1 hEq1
  · have hNotWt : ¬ OkPred := fun h => hNe1 (hIff.mpr ⟨h.2.1, h.2.2.1⟩)
    rcases hDisj with rfl | rfl | rfl
    · exact absurd rfl hNe1
    · exact hF5 m hNotWt
    · exact hF6 m hNotWt
  obtain ⟨hWtOk, hSrcFit⟩ := hIff.mp hEq1
  have hHdrKeep := hHdr0
  rcases hTgt with ⟨dvp, dcp, dkp, dp2p, dpcp, dep, dhp, dlp, dfp, dshp, dsop,
    hdvpNe, hdepNe, hdhpNe, hdlpNe, hdfpNe, hdshpNe, hdsopNe, hdcpNe, hdkpNe, hdp2pNe, hdpcpNe,
    hvC, hcC, hkC, hp2C, hpcC, heC, hhC, hlC, hfC, hshC, hsoC,
    ldvp0, lvc0, ldcp0, lcc0, ldkp0, lkc0, ldp2p0, lp2c0, ldpcp0, lpcc0, ldep0, lec0,
    ldhp0, lhc0, ldlp0, llc0, ldfp0, lfc0, ldshp0, lshc0, ldsop0, lsoc0, hOnAllFit⟩
  rcases hHdr0 with ⟨_, _, _, _, _, _, _, hnh, hnl, hnf, hnsh, hnsol, _, _,
    _, _, _, _, _, _, _, lnh0, lnl0, lnf0, lnsh0, lnsol0, _, _⟩
  have hTC := vkab_pack_desc_topo_contra hnh hnl hnf hnsh hnsol hhC hlC hfC hshC hsoC
  fsteps_straight; apply vkab_wp_load64 lnh0; fsteps_straight; apply vkab_wp_load64 lnl0
  fsteps_straight; apply vkab_wp_load64 lnf0; fsteps_straight; apply vkab_wp_load64 lnsh0
  fsteps_straight; apply vkab_wp_load64 lnsol0
  fsteps_straight; apply vkab_wp_load64 lhc0; fsteps_straight
  fguard => h0 hCH; · exact hF5 m fun h => hTC.1 h0 h.2.2.2.1
  fsteps_straight; apply vkab_wp_load64 llc0; fsteps_straight
  fguard => h0 hCL; · exact hF5 m fun h => hTC.2.1 h0 h.2.2.2.1
  fsteps_straight; apply vkab_wp_load64 lfc0; fsteps_straight
  fguard => h0 hCF; · exact hF5 m fun h => hTC.2.2.1 h0 h.2.2.2.1
  fsteps_straight; apply vkab_wp_load64 lshc0; fsteps_straight
  fguard => h0 hCSh; · exact hF5 m fun h => hTC.2.2.2.1 h0 h.2.2.2.1
  fsteps_straight; apply vkab_wp_load64 lsoc0; fsteps_straight
  fguard => h0 hCSo; · exact hF5 m fun h => hTC.2.2.2.2 h0 h.2.2.2.1
  clear hTC
  have hTopoFit : sh.hdr.nHes ≤ dstCaps.hesCap ∧ sh.hdr.nLoops ≤ dstCaps.loopsCap ∧
      sh.hdr.nFaces ≤ dstCaps.facesCap ∧ sh.hdr.nShells ≤ dstCaps.shellsCap ∧
      sh.hdr.nSolids ≤ dstCaps.solidsCap :=
    ⟨vkab_nat_le_of_bv_le hnh hhC hCH, vkab_nat_le_of_bv_le hnl hlC hCL,
     vkab_nat_le_of_bv_le hnf hfC hCF, vkab_nat_le_of_bv_le hnsh hshC hCSh,
     vkab_nat_le_of_bv_le hnsol hsoC hCSo⟩
  fsteps_straight; apply vkab_wp_load64 ldhp0; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 ldlp0; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 ldfp0; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 ldshp0; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 ldsop0; fsteps_straight; fguard => _ _
  let QTopo := VkabU32x8Slots dhp sh.hdr.nHes ⋆ VkabU32x4Slots dlp sh.hdr.nLoops ⋆
    VkabStepFaceSlots dfp sh.hdr.nFaces ⋆ VkabStepShellSlots dshp sh.hdr.nShells ⋆
    VkabU32x4Slots dsop sh.hdr.nSolids ⋆ VkabStepV3DescSlot descPtr
  let RTopo := QTopo ⋆ R
  fsteps_straight; apply wp_call_of_spec; apply hGeom
  dsimp only [vals, Arg.val, vkabPackStepV3GeomSpec]
  refine ⟨sh, srcCaps, dstCaps.vertsCap, dstCaps.ctrlCap, dstCaps.knotsCap, dstCaps.pcurvePtCap,
    dstCaps.pcurvesCap, dstCaps.edgesCap, RTopo, hHdrKeep, hBufs0,
    fun _ hRT => vkab_frame_hdr_bufs hRT hRRo, hWtOk.1, hSrcFit,
    vkab_pack_desc_geom_tgt hdvpNe hdepNe hdcpNe hdkpNe hdp2pNe hdpcpNe hvC hcC hkC hp2C hpcC heC
      ldvp0 lvc0 ldcp0 lcc0 ldkp0 lkc0 ldp2p0 lp2c0 ldpcp0 lpcc0 ldep0 lec0 hTopoFit hOnAllFit, ?_⟩
  · intro rcG m1 hOnG hOnNoG
    by_cases hGF : sh.hdr.nVerts ≤ dstCaps.vertsCap ∧ sh.hdr.nCtrlPts ≤ dstCaps.ctrlCap ∧
        sh.hdr.nKnots ≤ dstCaps.knotsCap ∧ sh.hdr.nPcurvePts ≤ dstCaps.pcurvePtCap ∧
        sh.hdr.nPcurves ≤ dstCaps.pcurvesCap ∧ sh.hdr.nEdges ≤ dstCaps.edgesCap
    · obtain ⟨rfl, hPG⟩ := hOnG hGF
      have hDstFit : VkabStepV3BufCapsFit sh.hdr dstCaps :=
        ⟨hGF.1, hGF.2.1, hGF.2.2.1, hGF.2.2.2.1, hGF.2.2.2.2.1, hGF.2.2.2.2.2,
         hTopoFit.1, hTopoFit.2.1, hTopoFit.2.2.1, hTopoFit.2.2.2.1, hTopoFit.2.2.2.2⟩
      obtain ⟨hRSb, _⟩ := hOnAllFit hDstFit
      fsteps_straight; fguard => _ _
      obtain ⟨mR, hRm, hcNe', hkNe', hp2Ne', hpcNe', hMem1⟩ := vkab_unpack_packed_geom hPG
        (fun mR h => let ⟨a, b, c, d, e, f, _, _, _, _, _⟩ := hRSb mR h; ⟨a, b, c, d, e, f⟩)
      obtain ⟨ldvp, ldcp, ldkp, ldp2p, ldpcp, ldep, ldhp, ldlp, ldfp, ldshp, ldsop⟩ := hRSb mR hRm
      obtain ⟨hHdrR, hBufsR⟩ := hRRo mR hRm
      obtain ⟨lnv, lnc, lnk, lnp2, lnpc, lne, lcs⟩ := vkab_hdr_desc_ro hHdrR
      obtain ⟨ssp, shp, slp, sfp, sshp, ssop, lssp, lshp, lslp, lsfp, lsshp, lssop,
        hls, hlh, hll, hlf, hlsh, hlsol, hSurfs, hHes, hLps, hFcs, hShs, hSols⟩ :=
        vkab_bufs_desc_ro hBufsR hSrcFit
      obtain ⟨_, _, _, _, _, _, hNHm, hNLm, hNFm, hNShm, hNSolm, hFcSu⟩ :=
        vkab_loopsOk_max_bounds hWtOk.1
      let PGeom := VkabStepVertArrayAt dvp (vkabPackStepV3Verts sh) ⋆
        VkabStepCtrlPtArrayAt dcp sh.ctrlPts ⋆ VkabStepKnotArrayAt dkp sh.knots ⋆
        VkabStepPt2ArrayAt dp2p sh.pcurvePts ⋆ VkabStepPcurveArrayAt dpcp sh.pcurves ⋆
        VkabStepEdgeArrayAt dep (vkabPackStepV3Edges sh)
      let RestH := PGeom ⋆ VkabU32x4Slots dlp sh.hdr.nLoops ⋆
        VkabStepFaceSlots dfp sh.hdr.nFaces ⋆ VkabStepShellSlots dshp sh.hdr.nShells ⋆
        VkabU32x4Slots dsop sh.hdr.nSolids ⋆ VkabStepV3DescSlot descPtr
      clear hHdrKeep hBufs0 hRRo hOnAllFit hRSb hHdrR hBufsR hPG hOnG hOnNoG hGF hTopoFit
        ldvp0 lvc0 ldcp0 lcc0 ldkp0 lkc0 ldp2p0 lp2c0 ldpcp0 lpcc0 ldep0 lec0
        ldhp0 lhc0 ldlp0 llc0 ldfp0 lfc0 ldshp0 lshc0 ldsop0 lsoc0
        lnh0 lnl0 lnf0 lnsh0 lnsol0 hCH hCL hCF hCSh hCSo
        hvC hcC hkC hp2C hpcC heC hhC hlC hfC hshC hsoC hdcpNe hdkpNe hdp2pNe hdpcpNe
      fsteps_straight
      floop_inv (inv := fun (i, ()) ml => i.toNat ≤ sh.hdr.nHes ∧
          (VkabStepHeArrayAt dhp (sh.hes.take i.toNat) ⋆
           VkabU32x8Slots (dhp + BitVec.ofNat 64 (32 * i.toNat)) (sh.hdr.nHes - i.toNat) ⋆
           RestH ⋆ Eq mR) ml)
        (μ := fun (i, ()) => sh.hdr.nHes - i.toNat)
      · fjump; exact vkab_pack_arr_init (Arr := VkabStepHeArrayAt) (Slots := VkabU32x8Slots)
          (xs := sh.hes) (stride := 32) (Rest := RestH) rfl (by fperm hMem1)
      · rename_i ml ih hiLe hMemI
        fsteps_straight; fguard => hiLt hiDone
        · rw [vkab_bv64_ofNat_toNat hnh] at hiLt
          have hi1 := vkab_bv64_add1_toNat (x := i) (by omega)
          rcases hHes i.toNat (by omega) with
            ⟨b0, b1, b2, b3, b4, b5, b6, l0, l1, l2, l3, l4, l5, l6⟩
          rw [← vkab_bv64_mul_off shp i 32] at l0 l1 l2 l3 l4 l5 l6
          obtain ⟨⟨s0, s1, s2, s3, s4, s5, s6, s7⟩,
            ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩, ⟨_, h6⟩, ⟨_, h7⟩, h8⟩⟩ :=
            vkab_pack_he_step hlh hiLt b0 b1 b2 b3 b4 b5 b6 (fperm% hMemI)
          have ld6 := @vkab_wp_ld64_eq Γ [i64] Q X
          have ld3 := @vkab_wp_ld32_eq Γ [i64] Q X; have st3 := @vkab_wp_store32 Γ [i64] Q X
          fsteps_straight; apply ld6 (fperm% hMemI) ldhp; fsteps_straight
          apply ld6 (fperm% hMemI) lshp; fsteps_straight; apply ld3 (fperm% hMemI) l0
          fsteps_straight; apply st3 s0; fsteps_straight; apply ld6 h1 ldhp; fsteps_straight
          apply ld6 h1 lshp; fsteps_straight; apply ld3 h1 l1; fsteps_straight; apply st3 s1
          fsteps_straight; apply ld6 h2 ldhp; fsteps_straight; apply ld6 h2 lshp; fsteps_straight
          apply ld3 h2 l2; fsteps_straight; apply st3 s2; fsteps_straight; apply ld6 h3 ldhp
          fsteps_straight; apply ld6 h3 lshp; fsteps_straight; apply ld3 h3 l3; fsteps_straight
          apply st3 s3; fsteps_straight; apply ld6 h4 ldhp; fsteps_straight; apply ld6 h4 lshp
          fsteps_straight; apply ld3 h4 l4; fsteps_straight; apply st3 s4; fsteps_straight
          apply ld6 h5 ldhp; fsteps_straight; apply ld6 h5 lshp; fsteps_straight; apply ld3 h5 l5
          fsteps_straight; apply st3 s5; fsteps_straight; apply ld6 h6 ldhp; fsteps_straight
          apply ld6 h6 lshp; fsteps_straight; apply ld3 h6 l6; fsteps_straight; apply st3 s6
          fsteps_straight; apply ld6 h7 ldhp; fsteps_straight; apply vkab_wp_store32_arg s7
          dsimp only [Arg.val]; fsteps_straight; fjump
          · rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega
          · rw [show (i + 1).toNat = i.toNat + 1 from hi1]; exact ⟨by omega, by fperm h8⟩
        · have hMemI' := vkab_pack_arr_done (Arr := VkabStepHeArrayAt) (Slots := VkabU32x8Slots)
            (xs := sh.hes) (stride := 32) (vkab_pack_loop_done hnh hiLe hiDone) (by omega) rfl hMemI
          let RestL := PGeom ⋆ VkabStepHeArrayAt dhp sh.hes ⋆
            VkabStepFaceSlots dfp sh.hdr.nFaces ⋆ VkabStepShellSlots dshp sh.hdr.nShells ⋆
            VkabU32x4Slots dsop sh.hdr.nSolids ⋆ VkabStepV3DescSlot descPtr
          fsteps_straight
          floop_inv (inv := fun (i, ()) ml2 => i.toNat ≤ sh.hdr.nLoops ∧
              (VkabStepLoopArrayAt dlp (sh.loops.take i.toNat) ⋆
               VkabU32x4Slots (dlp + BitVec.ofNat 64 (16 * i.toNat)) (sh.hdr.nLoops - i.toNat) ⋆
               RestL ⋆ Eq mR) ml2)
            (μ := fun (i, ()) => sh.hdr.nLoops - i.toNat)
          · fjump; exact vkab_pack_arr_init (Arr := VkabStepLoopArrayAt) (Slots := VkabU32x4Slots)
              (xs := sh.loops) (stride := 16) (Rest := RestL) rfl (by fperm hMemI')
          · rename_i ml2 ih hiLe hMemI2
            fsteps_straight; fguard => hiLt hiDone
            · rw [vkab_bv64_ofNat_toNat hnl] at hiLt
              have hi1 := vkab_bv64_add1_toNat (x := i) (by omega)
              rcases hLps i.toNat (by omega) with ⟨b0, b1, b2, b3, l0, l1, l2, l3⟩
              rw [← vkab_bv64_mul_off slp i 16] at l0 l1 l2 l3
              obtain ⟨⟨s0, s1, s2, s3⟩, ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, h4⟩⟩ :=
                vkab_pack_loop_step hll hiLt b0 b1 b2 b3 (fperm% hMemI2)
              have ld6 := @vkab_wp_ld64_eq Γ [i64] Q X
              have ld3 := @vkab_wp_ld32_eq Γ [i64] Q X; have st3 := @vkab_wp_store32 Γ [i64] Q X
              fsteps_straight; apply ld6 (fperm% hMemI2) ldlp; fsteps_straight
              apply ld6 (fperm% hMemI2) lslp; fsteps_straight; apply ld3 (fperm% hMemI2) l0
              fsteps_straight; apply st3 s0; fsteps_straight; apply ld6 h1 ldlp; fsteps_straight
              apply ld6 h1 lslp; fsteps_straight; apply ld3 h1 l1; fsteps_straight; apply st3 s1
              fsteps_straight; apply ld6 h2 ldlp; fsteps_straight; apply ld6 h2 lslp
              fsteps_straight; apply ld3 h2 l2; fsteps_straight; apply st3 s2; fsteps_straight
              apply ld6 h3 ldlp; fsteps_straight; apply ld6 h3 lslp; fsteps_straight
              apply ld3 h3 l3; fsteps_straight; apply st3 s3; fsteps_straight; fjump
              · rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega
              · rw [show (i + 1).toNat = i.toNat + 1 from hi1]; exact ⟨by omega, by fperm h4⟩
            · have hMemI2' := vkab_pack_arr_done (Arr := VkabStepLoopArrayAt)
                (Slots := VkabU32x4Slots) (xs := sh.loops) (stride := 16)
                (vkab_pack_loop_done hnl hiLe hiDone) (by omega) rfl hMemI2
              let RestF := PGeom ⋆ VkabStepHeArrayAt dhp sh.hes ⋆
                VkabStepLoopArrayAt dlp sh.loops ⋆ VkabStepShellSlots dshp sh.hdr.nShells ⋆
                VkabU32x4Slots dsop sh.hdr.nSolids ⋆ VkabStepV3DescSlot descPtr
              fsteps_straight
              apply wp_join_group (ts := [i64]) (P := fun (coneMax, ()) mx =>
                ml2 = mx ∧ coneMax = BitVec.ofNat 64 (vkabStepConeMax stepFlags.toNat))
              · rintro _Jcm ⟨coneMax, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI2') lcs; fsteps_straight
                floop_inv (inv := fun (i, ()) ml3 => i.toNat ≤ sh.hdr.nFaces ∧
                    (∀ (f : Nat) (_ : f < i.toNat) (hf : f < sh.faces.length),
                      let sf := sh.faces[f]'hf; let su := sh.surfs.getD sf.surfId default
                      su.kind = vkabSurfCone →
                        0 < sf.coneSemiS ∧ sf.coneSemiS ≤ vkabStepConeMax stepFlags.toNat) ∧
                    (VkabStepFaceArrayAt dfp ((vkabPackStepV3Faces sh).take i.toNat) ⋆
                     VkabStepFaceSlots (dfp + BitVec.ofNat 64 (128 * i.toNat))
                       (sh.hdr.nFaces - i.toNat) ⋆ RestF ⋆ Eq mR) ml3)
                  (μ := fun (i, ()) => sh.hdr.nFaces - i.toNat)
                · fjump; have hI := vkab_pack_arr_init (Arr := VkabStepFaceArrayAt)
                    (Slots := VkabStepFaceSlots) (stride := 128) (xs := vkabPackStepV3Faces sh)
                    (Rest := RestF) rfl (by fperm hMemI2')
                  exact ⟨hI.1, fun _ h _ => by simp at h, hI.2⟩
                · rename_i ml3 ih hiLe hConesPrev hMemI3
                  fsteps_straight; fguard => hiLt hiDone
                  · rw [vkab_bv64_ofNat_toNat hnf] at hiLt
                    have hi1 := vkab_bv64_add1_toNat (x := i) (by omega)
                    let sf := sh.faces[i.toNat]'(by omega)
                    have hSuLt : sf.surfId < sh.surfs.length :=
                      hls.symm ▸ hFcSu i.toNat (by omega)
                    let su := sh.surfs[sf.surfId]'hSuLt
                    have hSuV : VkabSurfValid su := hWtOk.2.1 su (List.getElem_mem hSuLt)
                    rcases hFcs i.toNat (by omega) with
                      ⟨_, _, hSu64, _, _, _, hCr64, hCs64, _, lFSh, lFSu, lFOr, lFLs, lFLc,
                       lFCr, lFCs⟩
                    rw [← vkab_bv64_mul_off sfp i 64] at lFSh lFSu lFOr lFLs lFLc lFCr lFCs
                    obtain ⟨lSK, lCx, lCy, lCz, lUx, lUy, lUz, lWx, lWy, lWz, lR1, lR2⟩ :=
                      vkab_surf_pack_ro (hSurfs sf.surfId hSuLt)
                    have hSuOff : ssp + BitVec.ofNat 64 sf.surfId * 128#64 =
                        ssp + BitVec.ofNat 64 (128 * sf.surfId) := by
                      rw [vkab_bv64_mul_off, vkab_bv64_ofNat_toNat hSu64]
                    rw [← hSuOff] at lSK lCx lCy lCz lUx lUy lUz lWx lWy lWz lR1 lR2
                    fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI3) lsfp
                    fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI3) lssp
                    fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI3) lFSu
                    fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI3) ldfp
                    fsteps_straight; apply vkab_wp_ld32_eq (fperm% hMemI3) lSK
                    let df := vkabPackStepV3Face i.toNat sf su (sh.hdr.coordScale : Int)
                    apply wp_join_group (ts := [i32, i64, i64])
                      (P := fun (sk, rmaj, rmin, ()) mx => ml3 = mx ∧
                        sk = BitVec.ofNat 32 df.surfKind ∧ rmaj = BitVec.ofNat 64 df.rMajorS ∧
                        rmin = BitVec.ofNat 64 df.rMinorS ∧
                        (su.kind = vkabSurfCone →
                          0 < sf.coneSemiS ∧ sf.coneSemiS ≤ vkabStepConeMax stepFlags.toNat))
                    · rintro _Jsk ⟨sk, rmaj, rmin, ⟨⟩⟩ _ ⟨rfl, hSkE, hRmE, hRnE, hCoOk⟩
                      obtain ⟨⟨s0, s1, s2, s3, s4, s5⟩,
                        ⟨⟨_, h1⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩, ⟨_, h6⟩⟩,
                        ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12⟩,
                        ⟨⟨_, k1⟩, ⟨_, k2⟩, ⟨_, k3⟩, ⟨_, k4⟩, ⟨_, k5⟩, ⟨_, k6⟩, ⟨_, k7⟩, ⟨_, k8⟩,
                         k13⟩⟩ := vkab_pack_face_step hWtOk hlf hiLt hSuLt hCr64 hCs64
                          ⟨hSkE, hRmE, hRnE⟩ (fperm% hMemI3)
                      have ld6 := @vkab_wp_ld64_eq Γ [i64] Q X
                      have st6 := @vkab_wp_store64 Γ [i64] Q X
                      have st3 := @vkab_wp_store32 Γ [i64] Q X
                      fsteps_straight; apply st3 s0; fsteps_straight; apply ld6 h1 lFSh
                      fsteps_straight; apply st3 s1; fsteps_straight; apply st3 s2; fsteps_straight
                      apply ld6 h3 lFOr; fsteps_straight; apply st3 s3; fsteps_straight
                      apply ld6 h4 lFLs; fsteps_straight; apply st3 s4; fsteps_straight
                      apply ld6 h5 lFLc; fsteps_straight; apply st3 s5; fsteps_straight
                      apply ld6 h6 lCx; fsteps_straight; apply st6 q0; fsteps_straight
                      apply ld6 k1 lCy; fsteps_straight; apply st6 q1; fsteps_straight
                      apply ld6 k2 lCz; fsteps_straight; apply st6 q2; fsteps_straight
                      apply ld6 k3 lWx; fsteps_straight; apply st6 q3; fsteps_straight
                      apply ld6 k4 lWy; fsteps_straight; apply st6 q4; fsteps_straight
                      apply ld6 k5 lWz; fsteps_straight; apply st6 q5; fsteps_straight
                      apply ld6 k6 lUx; fsteps_straight; apply st6 q6; fsteps_straight
                      apply ld6 k7 lUy; fsteps_straight; apply st6 q7; fsteps_straight
                      apply ld6 k8 lUz; fsteps_straight; apply st6 q8; fsteps_straight
                      apply st6 q9; fsteps_straight; apply st6 q10; fsteps_straight
                      apply vkab_wp_store64_arg q11; dsimp only [Arg.val]; fsteps_straight
                      apply vkab_wp_store64_arg q12; dsimp only [Arg.val]; fsteps_straight; fjump
                      · rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega
                      · rw [show (i + 1).toNat = i.toNat + 1 from hi1]
                        refine ⟨by omega, fun f hf hfL => ?_, by fperm k13⟩
                        by_cases hfi : f = i.toNat
                        · subst hfi
                          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hSuLt]
                          exact hCoOk
                        · exact hConesPrev f (by omega) hfL
                    · intro _Jsk _hJsk
                      have hKC := vkab_pack_face_kind_cases (fi := i.toNat) (sf := sf)
                        (cs := sh.hdr.coordScale) (stepFlags := stepFlags.toNat) hSuV hCs64
                      fsteps_straight; fguard => h0 hN0
                      · obtain ⟨a, b, c, d⟩ := hKC.1 h0
                        fsteps_straight; fjump; exact ⟨rfl, a, b, c, fun h => absurd h d⟩
                      · fsteps_straight; fguard => h1 hN1
                        · obtain ⟨a, b, c, d⟩ := hKC.2.1 hN0 h1
                          fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI3) lR1
                          fsteps_straight; fjump; exact ⟨rfl, a, b, c, fun h => absurd h d⟩
                        · fsteps_straight; fguard => h3 hN3
                          · obtain ⟨a, b, c, d⟩ := hKC.2.2.1 hN0 hN1 h3
                            fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI3) lR1
                            fsteps_straight; fjump; exact ⟨rfl, a, b, c, fun h => absurd h d⟩
                          · fsteps_straight; fguard => h2 hN2
                            · obtain ⟨hk2, a, b, c, hBad0, hBadGt, hGood⟩ :=
                                hKC.2.2.2.1 hN0 hN1 hN3 h2
                              fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI3) lFCr
                              fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI3) lFCs
                              fsteps_straight; fguard => hZ hNZ
                              · exact hF6 ml3 fun h =>
                                  vkab_cone_fail_contra (by omega) hSuLt hk2 (hBad0 hZ) h.2.2.2.2
                              fsteps_straight; fguard => hGt hLe
                              · exact hF6 ml3 fun h =>
                                  vkab_cone_fail_contra (by omega) hSuLt hk2 (hBadGt hGt) h.2.2.2.2
                              fsteps_straight; fjump; exact ⟨rfl, a, b, c, fun _ => hGood hNZ hLe⟩
                            · obtain ⟨a, b, c, d⟩ := hKC.2.2.2.2 hN0 hN1 hN3 hN2
                              fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI3) lR1
                              fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI3) lR2
                              fsteps_straight; fjump; exact ⟨rfl, a, b, c, fun h => absurd h d⟩
                  · have hiEnd := vkab_pack_loop_done hnf hiLe hiDone
                    have hConesAll : VkabShellConesOk sh stepFlags.toNat :=
                      fun f hf => hConesPrev f (by omega) hf
                    have hMemI3' := vkab_pack_arr_done (Arr := VkabStepFaceArrayAt)
                      (Slots := VkabStepFaceSlots) (xs := vkabPackStepV3Faces sh) (stride := 128)
                      hiEnd (by simp [vkabPackStepV3Faces, hlf]) rfl hMemI3
                    let RestSh := PGeom ⋆ VkabStepHeArrayAt dhp sh.hes ⋆
                      VkabStepLoopArrayAt dlp sh.loops ⋆
                      VkabStepFaceArrayAt dfp (vkabPackStepV3Faces sh) ⋆
                      VkabU32x4Slots dsop sh.hdr.nSolids ⋆ VkabStepV3DescSlot descPtr
                    fsteps_straight
                    floop_inv (inv := fun (i, ()) ml4 => i.toNat ≤ sh.hdr.nShells ∧
                        (VkabStepShellArrayAt dshp (sh.shells.take i.toNat) ⋆
                         VkabStepShellSlots (dshp + BitVec.ofNat 64 (32 * i.toNat))
                           (sh.hdr.nShells - i.toNat) ⋆ RestSh ⋆ Eq mR) ml4)
                      (μ := fun (i, ()) => sh.hdr.nShells - i.toNat)
                    · fjump; exact vkab_pack_arr_init (Arr := VkabStepShellArrayAt)
                        (Slots := VkabStepShellSlots) (xs := sh.shells) (stride := 32)
                        (Rest := RestSh) rfl (by fperm hMemI3')
                    · rename_i ml4 ih hiLe hMemI4
                      fsteps_straight; fguard => hiLt hiDone
                      · rw [vkab_bv64_ofNat_toNat hnsh] at hiLt
                        have hi1 := vkab_bv64_add1_toNat (x := i) (by omega)
                        rcases hShs i.toNat (by omega) with ⟨b0, b1, b2, b3, b4, l0, l1, l2, l3, l4⟩
                        rw [← vkab_bv64_mul_off sshp i 32] at l0 l1 l2 l3 l4
                        obtain ⟨s0, s1, s2, s3, s4, s5, s6,
                          ⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩, ⟨_, h6⟩, h7⟩ :=
                          vkab_pack_shell_step hlsh hiLt b0 b1 b2 b3 b4 (fperm% hMemI4)
                        have ld6 := @vkab_wp_ld64_eq Γ [i64] Q X
                        have ld3 := @vkab_wp_ld32_eq Γ [i64] Q X
                        have st3 := @vkab_wp_store32 Γ [i64] Q X
                        fsteps_straight; apply ld6 (fperm% hMemI4) ldshp; fsteps_straight
                        apply ld6 (fperm% hMemI4) lsshp; fsteps_straight
                        apply ld3 (fperm% hMemI4) l0; fsteps_straight; apply st3 s0
                        fsteps_straight; apply ld6 h1 ldshp; fsteps_straight; apply ld6 h1 lsshp
                        fsteps_straight; apply ld3 h1 l1; fsteps_straight; apply st3 s1
                        fsteps_straight; apply ld6 h2 ldshp; fsteps_straight; apply ld6 h2 lsshp
                        fsteps_straight; apply ld3 h2 l2; fsteps_straight; apply st3 s2
                        fsteps_straight; apply ld6 h3 ldshp; fsteps_straight; apply ld6 h3 lsshp
                        fsteps_straight; apply ld3 h3 l3; fsteps_straight; apply st3 s3
                        fsteps_straight; apply ld6 h4 ldshp; fsteps_straight; apply ld6 h4 lsshp
                        fsteps_straight; apply ld3 h4 l4; fsteps_straight; apply st3 s4
                        fsteps_straight; apply ld6 h5 ldshp; fsteps_straight
                        apply vkab_wp_store32_arg s5; dsimp only [Arg.val]; fsteps_straight
                        apply ld6 h6 ldshp; fsteps_straight; apply vkab_wp_store64_arg s6
                        dsimp only [Arg.val]; fsteps_straight; fjump
                        · rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega
                        · rw [show (i + 1).toNat = i.toNat + 1 from hi1]
                          exact ⟨by omega, by fperm h7⟩
                      · have hMemI4' := vkab_pack_arr_done (Arr := VkabStepShellArrayAt)
                          (Slots := VkabStepShellSlots) (xs := sh.shells) (stride := 32)
                          (vkab_pack_loop_done hnsh hiLe hiDone) (by omega) rfl hMemI4
                        let RestSo := PGeom ⋆ VkabStepHeArrayAt dhp sh.hes ⋆
                          VkabStepLoopArrayAt dlp sh.loops ⋆
                          VkabStepFaceArrayAt dfp (vkabPackStepV3Faces sh) ⋆
                          VkabStepShellArrayAt dshp sh.shells ⋆ VkabStepV3DescSlot descPtr
                        fsteps_straight
                        floop_inv (inv := fun (i, ()) ml5 => i.toNat ≤ sh.hdr.nSolids ∧
                            (VkabStepSolidArrayAt dsop (sh.solids.take i.toNat) ⋆
                             VkabU32x4Slots (dsop + BitVec.ofNat 64 (16 * i.toNat))
                               (sh.hdr.nSolids - i.toNat) ⋆ RestSo ⋆ Eq mR) ml5)
                          (μ := fun (i, ()) => sh.hdr.nSolids - i.toNat)
                        · fjump; exact vkab_pack_arr_init (Arr := VkabStepSolidArrayAt)
                            (Slots := VkabU32x4Slots) (xs := sh.solids) (stride := 16)
                            (Rest := RestSo) rfl (by fperm hMemI4')
                        · rename_i ml5 ih hiLe hMemI5
                          fsteps_straight; fguard => hiLt hiDone
                          · rw [vkab_bv64_ofNat_toNat hnsol] at hiLt
                            have hi1 := vkab_bv64_add1_toNat (x := i) (by omega)
                            rcases hSols i.toNat (by omega) with ⟨b0, b1, b2, l0, l1, l2⟩
                            rw [← vkab_bv64_mul_off ssop i 16] at l0 l1 l2
                            obtain ⟨⟨s0, s1, s2, s3⟩, ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, h4⟩⟩ :=
                              vkab_pack_solid_step hlsol hiLt b0 b1 b2 (fperm% hMemI5)
                            fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI5) ldsop
                            fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI5) lssop
                            fsteps_straight; apply vkab_wp_ld32_eq (fperm% hMemI5) l0
                            fsteps_straight; apply vkab_wp_store32 s0; fsteps_straight
                            apply vkab_wp_ld64_eq h1 ldsop; fsteps_straight
                            apply vkab_wp_ld64_eq h1 lssop; fsteps_straight
                            apply vkab_wp_ld32_eq h1 l1; fsteps_straight
                            apply vkab_wp_store32 s1; fsteps_straight
                            apply vkab_wp_ld64_eq h2 ldsop; fsteps_straight
                            apply vkab_wp_ld64_eq h2 lssop; fsteps_straight
                            apply vkab_wp_ld32_eq h2 l2; fsteps_straight
                            apply vkab_wp_store32 s2; fsteps_straight
                            apply vkab_wp_ld64_eq h3 ldsop; fsteps_straight
                            apply vkab_wp_store32_arg s3; dsimp only [Arg.val]; fsteps_straight
                            fjump
                            · rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega
                            · rw [show (i + 1).toNat = i.toNat + 1 from hi1]
                              exact ⟨by omega, by fperm h4⟩
                          · have hMemI5' := vkab_pack_arr_done (Arr := VkabStepSolidArrayAt)
                              (Slots := VkabU32x4Slots) (xs := sh.solids) (stride := 16)
                              (vkab_pack_loop_done hnsol hiLe hiDone) (by omega) rfl hMemI5
                            obtain ⟨⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11⟩,
                              ⟨d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23⟩,
                              ⟨⟨_, m1'⟩, ⟨_, m2'⟩, ⟨_, m3'⟩, ⟨_, m4'⟩, ⟨_, m5'⟩, ⟨_, m6'⟩,
                               ⟨_, m7'⟩, ⟨_, m8'⟩, ⟨_, m9'⟩, ⟨_, m10'⟩, ⟨_, m11'⟩, ⟨_, m12'⟩,
                               ⟨_, n2⟩, ⟨_, n4⟩, ⟨_, n6⟩, ⟨_, n8⟩, n12⟩⟩ :=
                              let bv := BitVec.ofNat 64
                              vkab_descSlot_write24 dvp (bv sh.hdr.nVerts) dcp (bv sh.hdr.nCtrlPts)
                                dkp (bv sh.hdr.nKnots) dp2p (bv sh.hdr.nPcurvePts) dpcp
                                (bv sh.hdr.nPcurves) dep (bv sh.hdr.nEdges) dhp (bv sh.hdr.nHes)
                                dlp (bv sh.hdr.nLoops) dfp (bv sh.hdr.nFaces) dshp
                                (bv sh.hdr.nShells) dsop (bv sh.hdr.nSolids) stepFlags 0#64
                                (fperm% hMemI5')
                            have ld6 := @vkab_wp_ld64_eq Γ [i64] Q X
                            have st6 := @vkab_wp_store64 Γ [i64] Q X
                            fsteps_straight; apply ld6 (fperm% hMemI5') ldvp; fsteps_straight
                            apply st6 d0; fsteps_straight; apply ld6 m1' lnv; fsteps_straight
                            apply st6 d1; fsteps_straight; apply ld6 m2' ldcp; fsteps_straight
                            apply st6 d2; fsteps_straight; apply ld6 m3' lnc; fsteps_straight
                            apply st6 d3; fsteps_straight; apply ld6 m4' ldkp; fsteps_straight
                            apply st6 d4; fsteps_straight; apply ld6 m5' lnk; fsteps_straight
                            apply st6 d5; fsteps_straight; apply ld6 m6' ldp2p; fsteps_straight
                            apply st6 d6; fsteps_straight; apply ld6 m7' lnp2; fsteps_straight
                            apply st6 d7; fsteps_straight; apply ld6 m8' ldpcp; fsteps_straight
                            apply st6 d8; fsteps_straight; apply ld6 m9' lnpc; fsteps_straight
                            apply st6 d9; fsteps_straight; apply ld6 m10' ldep; fsteps_straight
                            apply st6 d10; fsteps_straight; apply ld6 m11' lne; fsteps_straight
                            apply st6 d11; fsteps_straight; apply ld6 m12' ldhp; fsteps_straight
                            apply st6 d12; fsteps_straight; apply st6 d13; fsteps_straight
                            apply ld6 n2 ldlp; fsteps_straight; apply st6 d14; fsteps_straight
                            apply st6 d15; fsteps_straight; apply ld6 n4 ldfp; fsteps_straight
                            apply st6 d16; fsteps_straight; apply st6 d17; fsteps_straight
                            apply ld6 n6 ldshp; fsteps_straight; apply st6 d18; fsteps_straight
                            apply st6 d19; fsteps_straight; apply ld6 n8 ldsop; fsteps_straight
                            apply st6 d20; fsteps_straight; apply st6 d21; fsteps_straight
                            apply st6 d22; fsteps_straight; apply vkab_wp_store64_arg d23
                            dsimp only [Arg.val]; fsteps_straight
                            exact hHold.val 1#64 _ (Or.inl rfl)
                              ⟨fun _ => ⟨hFl3, hWtOk, hSrcFit, hDstFit, hConesAll⟩, fun _ => rfl⟩
                              (fun _ => vkab_pack_desc_finish hRm hdvpNe hdepNe hdhpNe hdlpNe
                                hdfpNe hdshpNe hdsopNe hcNe' hkNe' hp2Ne' hpcNe' (fperm% n12))
              · intro _Jcm _hJcm; have hCm := vkab_stepConeMax_bv stepFlags
                fsteps_straight; fguard => hN0 hZ0
                · fsteps_straight; fjump; exact ⟨rfl, hCm.1 hN0⟩
                · fsteps_straight; fjump; exact ⟨rfl, hCm.2 hZ0⟩
    · obtain ⟨rfl, rfl⟩ := hOnNoG hGF
      fsteps_straight; fguard => _ _
      exact hF5 m1 fun h => hGF ⟨h.2.2.2.1.1, h.2.2.2.1.2.1, h.2.2.2.1.2.2.1, h.2.2.2.1.2.2.2.1,
        h.2.2.2.1.2.2.2.2.1, h.2.2.2.1.2.2.2.2.2.1⟩

#assert_std3 vkab_pack_step_v3_desc_wp

/-! ## 3. Monotonicity Combinators & Function `26`: `brep_vkab_run_analytic_bool_wp` -/

private theorem vkab_esc_mono {xs m Q1 Q2 X1 X2} (h : vkabDetectEscalationSpec xs m Q1 X1)
    (hQ : ∀ r m', Q1 r m' → Q2 r m') : vkabDetectEscalationSpec xs m Q2 X2 := by
  rcases xs with ⟨a, b, c, d, e, ⟨⟩⟩
  rcases h with ⟨h0, hq⟩ | ⟨h0, brs, vts, R, h1, h2, h3, h4, h5, h6, hq⟩
  · exact Or.inl ⟨h0, hQ _ _ hq⟩
  · exact Or.inr ⟨h0, brs, vts, R, h1, h2, h3, h4, h5, h6,
      fun rc m' a1 a2 a3 a4 => hQ _ _ (hq rc m' a1 a2 a3 a4)⟩

private theorem vkab_fast_mono {xs m Q1 Q2 X1 X2} (h : vkabFastBuildCellsAndWallsSpec xs m Q1 X1)
    (hQ : ∀ r m', Q1 r m' → Q2 r m') : vkabFastBuildCellsAndWallsSpec xs m Q2 X2 := by
  rcases xs with ⟨a, b, ⟨⟩⟩
  rcases h with ⟨h0, hq⟩ | ⟨h1, h2, sA, sB, w, p, sp, cp, pp, bp, sc, op, ns, cc, pc, bc, R,
      a1, a2, a3, hq⟩
  · exact Or.inl ⟨h0, hQ _ _ hq⟩
  · exact Or.inr ⟨h1, h2, sA, sB, w, p, sp, cp, pp, bp, sc, op, ns, cc, pc, bc, R, a1, a2, a3,
      fun rc m' d1 d2 => hQ _ _ (hq rc m' d1 d2)⟩

private theorem vkab_cad_mono {xs m Q1 Q2 X1 X2} (h : vkabCadEscalateRegularizeSpec xs m Q1 X1)
    (hQ : ∀ r m', Q1 r m' → Q2 r m') : vkabCadEscalateRegularizeSpec xs m Q2 X2 := by
  rcases xs with ⟨a, b, ⟨⟩⟩
  rcases h with ⟨h0, hq⟩ | ⟨h1, h2, sA, sB, bs, w, ad, sh, sp, cp, bp, sc, op, cc, bc, R,
      a1, a2, a3, hq⟩
  · exact Or.inl ⟨h0, hQ _ _ hq⟩
  · exact Or.inr ⟨h1, h2, sA, sB, bs, w, ad, sh, sp, cp, bp, sc, op, cc, bc, R, a1, a2, a3,
      fun rc m' d1 d2 => hQ _ _ (hq rc m' d1 d2)⟩

private theorem vkab_pinch_mono {xs m Q1 Q2 X1 X2} (h : vkabDecomposeBranchPinchesSpec xs m Q1 X1)
    (hQ : ∀ r m', Q1 r m' → Q2 r m') : vkabDecomposeBranchPinchesSpec xs m Q2 X2 := by
  rcases xs with ⟨a, b, c, d, e, f, ⟨⟩⟩
  rcases h with ⟨h0, hq⟩ | ⟨h1, h2, h3, h4, cs, bs, ss, tp, tc, R, a1, a2, a3, a4, hq⟩
  · exact Or.inl ⟨h0, hQ _ _ hq⟩
  · exact Or.inr ⟨h1, h2, h3, h4, cs, bs, ss, tp, tc, R, a1, a2, a3, a4,
      fun rc m' d1 d2 => hQ _ _ (hq rc m' d1 d2)⟩

private theorem vkab_star_mono {xs m Q1 Q2 X1 X2} (h : vkabCheckVertexStarsSpec xs m Q1 X1)
    (hQ : ∀ r m', Q1 r m' → Q2 r m') : vkabCheckVertexStarsSpec xs m Q2 X2 := by
  rcases xs with ⟨a, b, c, d, e, ⟨⟩⟩
  rcases h with ⟨h0, hq⟩ | ⟨h1, h2, h3, cs, sh, vs, is, nb, a1, a2, a3, a4, a5, hq⟩
  · exact Or.inl ⟨h0, hQ _ _ hq⟩
  · exact Or.inr ⟨h1, h2, h3, cs, sh, vs, is, nb, a1, a2, a3, a4, a5,
      fun rc d1 d2 => hQ _ _ (hq rc d1 d2)⟩

private theorem vkab_topo_mono {xs m Q1 Q2 X1 X2} (h : vkabEmitTopoNamesSpec xs m Q1 X1)
    (hQ : ∀ r m', Q1 r m' → Q2 r m') : vkabEmitTopoNamesSpec xs m Q2 X2 := by
  rcases xs with ⟨a, b, c, d, e, ⟨⟩⟩
  rcases h with ⟨h0, hq⟩ | ⟨h1, h2, h3, sr, iv, R, a1, a2, a3, hq⟩
  · exact Or.inl ⟨h0, hQ _ _ hq⟩
  · exact Or.inr ⟨h1, h2, h3, sr, iv, R, a1, a2, a3,
      fun rc m' d1 d2 d3 => hQ _ _ (hq rc m' d1 d2 d3)⟩

private theorem vkab_pack_mono {xs m Q1 Q2 X1 X2} (h : vkabPackStepV3DescSpec xs m Q1 X1)
    (hQ : ∀ r m', Q1 r m' → Q2 r m') : vkabPackStepV3DescSpec xs m Q2 X2 := by
  rcases xs with ⟨a, b, c, d, e, ⟨⟩⟩
  rcases h with ⟨h0, hq⟩ | ⟨h1, h2, h3, h4, sh, sc, dc, R, a1, a2, a3, a4, hq⟩
  · exact Or.inl ⟨h0, hQ _ _ hq⟩
  · exact Or.inr ⟨h1, h2, h3, h4, sh, sc, dc, R, a1, a2, a3, a4,
      fun rc m' d1 d2 d3 => hQ _ _ (hq rc m' d1 d2 d3)⟩

/-- 26. `brep_vkab_run_analytic_bool_wp` (top-level 1-GPR-arg verified Boolean orchestrator). -/
public theorem vkab_run_analytic_bool_wp (Γ : Env)
    (hEsc : Γ.Has "brep_vkab_detect_escalation" vkabDetectEscalationSpec)
    (hFast : Γ.Has "brep_vkab_fast_build_cells_and_walls" vkabFastBuildCellsAndWallsSpec)
    (hCad : Γ.Has "brep_vkab_cad_escalate_regularize" vkabCadEscalateRegularizeSpec)
    (hPinch : Γ.Has "brep_vkab_decompose_branch_pinches" vkabDecomposeBranchPinchesSpec)
    (hStar : Γ.Has "brep_vkab_check_vertex_stars" vkabCheckVertexStarsSpec)
    (hTopo : Γ.Has "brep_vkab_emit_toponames" vkabEmitTopoNamesSpec)
    (hPack : Γ.Has "brep_vkab_pack_step_v3_desc" vkabPackStepV3DescSpec) :
    ∀ xs m Q X, vkabRunAnalyticBoolSpec xs m Q X →
      Func.wp Γ brep_vkab_run_analytic_bool.body xs m Q X := by
  dsimp [brep_vkab_run_analytic_bool]
  rintro ⟨ctxPtr, ⟨⟩⟩ m Q X hPre
  unfold Func.wp brep_vkab_run_analytic_bool_body
  rcases hPre with ⟨rfl, hQ⟩ |
    ⟨hCtxNe, op, stepFlags, nSsiBr, nSsiVt, nAtBr, topoCap,
     ssiBrP, ssiVtP, fastInP, fastOutP, cadInP, cadOutP, atBrP, atSecP, pinchOutP, starP,
     linInP, topoOutP, shHdrP, shBufsP, stBufsP, stDescP, escOutP, topoCntP, hHdr0, hBody⟩
  · fsteps_straight; fguard => _ _; exact hQ
  rcases hHdr0 with ⟨hOp64, hSf64, hBr64, hVt64, hAt64, hTc64,
    lOp0, lSf0, lSsiBr0, lNBr0, lSsiVt0, lNVt0, lFastIn0, lFastOut0, lCadIn0, lCadOut0,
    lAtBr0, lNAtBr0, lAtSec0, lPinch0, lStar0, lLin0, lTopo0, lTCap0, lShH0, lShB0,
    lStB0, lStD0, lEsc0, lTCnt0⟩
  rcases hBody with ⟨hBad, hQ⟩ | ⟨hOp2, hEscNe, hTCntNe, hContEsc⟩
  · fsteps_straight; fguard => _ _
    fsteps_straight; apply vkab_wp_load64 lOp0; fsteps_straight; fguard => _ hOpLe; · exact hQ
    fsteps_straight; apply vkab_wp_load64 lEsc0; fsteps_straight; fguard => _ hENe; · exact hQ
    fsteps_straight; apply vkab_wp_load64 lTCnt0; fsteps_straight; fguard => _ hTNe; · exact hQ
    exfalso; rcases hBad with hGt | rfl | rfl
    · rw [vkab_bv64_ofNat_toNat hOp64] at hOpLe; omega
    · exact hENe rfl
    · exact hTNe rfl
  fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lOp0; fsteps_straight; fguard => hGt _
  · rw [vkab_bv64_ofNat_toNat hOp64] at hGt; omega
  fsteps_straight; apply vkab_wp_load64 lEsc0; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lTCnt0; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lSsiBr0; fsteps_straight; apply vkab_wp_load64 lNBr0
  fsteps_straight; apply vkab_wp_load64 lSsiVt0; fsteps_straight; apply vkab_wp_load64 lNVt0
  fsteps_straight; apply vkab_wp_load64 lEsc0; fsteps_straight
  apply wp_call_of_spec; apply hEsc; refine vkab_esc_mono hContEsc ?_
  rintro ⟨rc0, ⟨⟩⟩ m1 h1
  fsteps_straight; fguard => hNe1 hEq1
  · simp only [hNe1, ↓reduceIte] at h1; exact h1
  simp only [hEq1, ↓reduceIte] at h1
  obtain ⟨esc, lEscVal, hHdr1, hBranch⟩ := h1
  rcases hHdr1 with ⟨_, _, _, _, _, _,
    lOp1, _, _, _, _, _, lFastIn1, lFastOut1, lCadIn1, lCadOut1,
    _, _, _, _, _, _, _, _, _, _, _, _, lEsc1, _⟩
  fsteps_straight; apply vkab_wp_load64 lEsc1; fsteps_straight; apply vkab_wp_load64 lEscVal
  fsteps_straight
  apply wp_join_group (ts := [i64]) (P := fun (_, ()) mT =>
    VkabPipelineTailCont ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
      ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP starP
      linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP Q mT)
  · rintro _Jtail ⟨_, ⟨⟩⟩ mT ⟨hHdrT, hTail⟩
    rcases hHdrT with ⟨_, _, _, _, _, _,
      lOpT, lSfT, _, _, _, _, _, _, _, _, _, _, _, _, _,
      lLinT, lTopoT, lTCapT, lShHT, lShBT, lStBT, lStDT, _, lTCntT⟩
    fsteps_straight
    apply wp_join_group (ts := [i64]) (P := fun (_, ()) mP =>
      VkabPipelineCtxHdrAt ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
        ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP starP
        linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP mP ∧
      vkabPackStepV3DescSpec (shHdrP, shBufsP, stBufsP, BitVec.ofNat 64 stepFlags, stDescP, ())
        mP Q (fun _ _ _ _ => False))
    · rintro _Jpk ⟨_, ⟨⟩⟩ mP ⟨hHdrP, hPackPre⟩
      rcases hHdrP with ⟨_, _, _, _, _, _,
        _, lSfP, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        lShHP, lShBP, lStBP, lStDP, _, _⟩
      fsteps_straight; apply vkab_wp_load64 lShHP; fsteps_straight; apply vkab_wp_load64 lShBP
      fsteps_straight; apply vkab_wp_load64 lStBP; fsteps_straight; apply vkab_wp_load64 lSfP
      fsteps_straight; apply vkab_wp_load64 lStDP; fsteps_straight
      apply wp_call_of_spec; apply hPack
      exact vkab_pack_mono hPackPre (fun ⟨_, ⟨⟩⟩ _ h => h)
    · intro _Jpk _hJpk
      fsteps_straight; apply vkab_wp_load64 lLinT; fsteps_straight; fguard => hLinNe hLinEq
      · simp only [hLinNe, ↓reduceIte] at hTail
        fsteps_straight; apply vkab_wp_load64 lLinT; fsteps_straight; apply vkab_wp_load64 lOpT
        fsteps_straight; apply vkab_wp_load64 lTopoT; fsteps_straight; apply vkab_wp_load64 lTCapT
        fsteps_straight; apply vkab_wp_load64 lTCntT; fsteps_straight
        apply wp_call_of_spec; apply hTopo; refine vkab_topo_mono hTail ?_
        rintro ⟨rcT, ⟨⟩⟩ m2 h2
        fsteps_straight; fguard => hNeT hEqT
        · simp only [hNeT, ↓reduceIte] at h2; exact h2
        · simp only [hEqT, ↓reduceIte] at h2; fsteps_straight; fjump; exact h2
      · have hTail0 : ∃ R : Mem 64 → Prop, (VkabWord64Slots topoCntP 1 ⋆ R) mT ∧
            ∀ m1, (cell64 topoCntP 0#64 ⋆ R) m1 →
              VkabPipelineCtxHdrAt ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
                ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP starP
                linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP m1 ∧
              vkabPackStepV3DescSpec
                (shHdrP, shBufsP, stBufsP, BitVec.ofNat 64 stepFlags, stDescP, ())
                m1 Q (fun _ _ _ _ => False) := by
          split at hTail
          · exact hTail
          · exact absurd hLinEq (by assumption)
        obtain ⟨RT, hSlotT, hPostT⟩ := hTail0
        obtain ⟨st0, hM0⟩ := vkab_word64Slots_one_store 0#64 hSlotT
        fsteps_straight; apply vkab_wp_load64 lTCntT; fsteps_straight
        apply vkab_wp_store64_arg st0; dsimp only [Arg.val]; fsteps_straight; fjump
        exact hPostT _ hM0
  · intro _Jtail _hJtail; fsteps_straight; fguard => hEsc0 hEscNe0
    · simp only [hEsc0, ↓reduceIte] at hBranch
      let fastCont :=
        vkabFastBuildCellsAndWallsSpec (fastInP, fastOutP, ()) m1
          (fun (rcF, ()) m2 =>
            if rcF = BitVec.ofNat 64 vkabOk then
              VkabPipelineTailCont ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
                ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP starP
                linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP Q m2
            else Q (rcF, ()) m2)
          (fun _ _ _ _ => False)
      apply wp_join_group (ts := []) (P := fun () mx => m1 = mx ∧ fastCont)
      · rintro _Jfop ⟨⟩ _ ⟨rfl, hFastPre⟩
        fsteps_straight; apply vkab_wp_load64 lFastIn1
        fsteps_straight; apply vkab_wp_load64 lFastOut1
        fsteps_straight; apply wp_call_of_spec; apply hFast; refine vkab_fast_mono hFastPre ?_
        rintro ⟨rcF, ⟨⟩⟩ m2 h2; fsteps_straight; fguard => hNeF hEqF
        · simp only [hNeF, ↓reduceIte] at h2; exact h2
        · simp only [hEqF, ↓reduceIte] at h2; fsteps_straight; fjump; exact h2
      · intro _Jfop _hJfop
        fsteps_straight; apply vkab_wp_load64 lFastIn1; fsteps_straight; fguard => hFiNe hFiEq
        · simp only [hFiNe, ↓reduceIte] at hBranch
          obtain ⟨fOp, lfOp, hFopBr⟩ := hBranch
          fsteps_straight; apply vkab_wp_load64 lFastIn1
          fsteps_straight; apply vkab_wp_load64 lfOp
          fsteps_straight; apply vkab_wp_load64 lOp1
          fsteps_straight; fguard => hOpNe hOpEq
          · split at hFopBr
            · exact hFopBr
            · exact absurd hOpNe (by assumption)
          · split at hFopBr
            · exact absurd hOpEq (by assumption)
            · fsteps_straight; fjump; exact ⟨rfl, hFopBr⟩
        · have hBranch' : fastCont := by
            split at hBranch
            · exact hBranch
            · exact absurd hFiEq (by assumption)
          fsteps_straight; fjump; exact ⟨rfl, hBranch'⟩
    · simp only [hEscNe0, ↓reduceIte] at hBranch
      let cadCont :=
        vkabCadEscalateRegularizeSpec (cadInP, cadOutP, ()) m1
          (fun (rcC, ()) m2 =>
            if rcC = BitVec.ofNat 64 vkabOk then
              ∃ c3P nCells shP nSh : BitVec 64,
                loadVal m2 i64 cadOutP = some c3P ∧
                loadVal m2 i64 (cadInP + 40#64) = some nCells ∧
                loadVal m2 i64 (cadInP + 64#64) = some shP ∧
                loadVal m2 i64 (cadInP + 72#64) = some nSh ∧
                VkabPipelineCtxHdrAt ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
                  ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP
                  starP linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP
                  m2 ∧
                let afterPinch (m3 : Mem 64) : Prop :=
                  loadVal m3 i64 cadOutP = some c3P ∧
                  loadVal m3 i64 (cadInP + 40#64) = some nCells ∧
                  loadVal m3 i64 (cadInP + 64#64) = some shP ∧
                  loadVal m3 i64 (cadInP + 72#64) = some nSh ∧
                  VkabPipelineCtxHdrAt ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
                    ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP
                    starP linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP
                    m3 ∧
                  if starP ≠ 0#64 ∧ nSh ≠ 0#64 then
                    vkabCheckVertexStarsSpec (c3P, nCells, shP, nSh, starP, ()) m3
                      (fun (rcS, ()) m4 =>
                        if rcS = BitVec.ofNat 64 vkabOk then
                          VkabPipelineTailCont ctxPtr op stepFlags nSsiBr nSsiVt nAtBr
                            topoCap ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP
                            atSecP pinchOutP starP linInP topoOutP shHdrP shBufsP stBufsP
                            stDescP escOutP topoCntP Q m4
                        else Q (rcS, ()) m4)
                      (fun _ _ _ _ => False)
                  else
                    VkabPipelineTailCont ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
                      ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP
                      starP linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP
                      topoCntP Q m3
                if nAtBr = 0 then afterPinch m2
                else
                  vkabDecomposeBranchPinchesSpec
                    (c3P, nCells, atBrP, BitVec.ofNat 64 nAtBr, atSecP, pinchOutP, ()) m2
                    (fun (rcP, ()) m3 =>
                      if rcP = BitVec.ofNat 64 vkabOk then afterPinch m3
                      else Q (rcP, ()) m3)
                    (fun _ _ _ _ => False)
            else Q (rcC, ()) m2)
          (fun _ _ _ _ => False)
      apply wp_join_group (ts := []) (P := fun () mx => m1 = mx ∧ cadCont)
      · rintro _Jcop ⟨⟩ _ ⟨rfl, hCadPre⟩
        fsteps_straight; apply vkab_wp_load64 lCadIn1
        fsteps_straight; apply vkab_wp_load64 lCadOut1
        fsteps_straight; apply wp_call_of_spec; apply hCad; refine vkab_cad_mono hCadPre ?_
        rintro ⟨rcC, ⟨⟩⟩ m2 h2; fsteps_straight; fguard => hNeC hEqC
        · simp only [hNeC, ↓reduceIte] at h2; exact h2
        simp only [hEqC, ↓reduceIte] at h2
        obtain ⟨c3P, nCells, shP, nSh, lc3_2, lnc_2, lsh_2, lnsh_2, hHdr2, hPinchCont⟩ := h2
        let afterPinch (m3 : Mem 64) : Prop :=
          loadVal m3 i64 cadOutP = some c3P ∧ loadVal m3 i64 (cadInP + 40#64) = some nCells ∧
          loadVal m3 i64 (cadInP + 64#64) = some shP ∧ loadVal m3 i64 (cadInP + 72#64) = some nSh ∧
          VkabPipelineCtxHdrAt ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
            ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP starP
            linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP m3 ∧
          if starP ≠ 0#64 ∧ nSh ≠ 0#64 then
            vkabCheckVertexStarsSpec (c3P, nCells, shP, nSh, starP, ()) m3
              (fun (rcS, ()) m4 =>
                if rcS = 1#64 then
                  VkabPipelineTailCont ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
                    ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP starP
                    linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP Q m4
                else Q (rcS, ()) m4) (fun _ _ _ _ => False)
          else
            VkabPipelineTailCont ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
              ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP starP
              linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP Q m3
        apply wp_join_group (ts := [i64]) (P := fun (_, ()) m3 => afterPinch m3)
        · rintro _Jap ⟨_, ⟨⟩⟩ m3 ⟨lc3_3, lnc_3, lsh_3, lnsh_3, hHdr3, hStarCont⟩
          rcases hHdr3 with ⟨_, _, _, _, _, _,
            _, _, _, _, _, _, _, _, lCadIn3, lCadOut3, _, _, _, _, lStar3,
            _, _, _, _, _, _, _, _, _⟩
          fsteps_straight
          apply wp_join_group (ts := [i64]) (P := fun (_, ()) mT =>
            VkabPipelineTailCont ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
              ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP starP
              linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP Q mT)
          · rintro _Jst ⟨_, ⟨⟩⟩ mT hT; fsteps_straight; fjump; exact hT
          · intro _Jst _hJst
            fsteps_straight; apply vkab_wp_load64 lStar3; fsteps_straight; fguard => hStNe hSt0
            · fsteps_straight; apply vkab_wp_load64 lCadIn3
              fsteps_straight; apply vkab_wp_load64 lnsh_3
              fsteps_straight; fguard => hShPos hSh0
              · have hShNe0 : nSh ≠ 0#64 := fun h => by rw [h] at hShPos; simp at hShPos
                have hStar' : vkabCheckVertexStarsSpec (c3P, nCells, shP, nSh, starP, ()) m3
                    (fun (rcS, ()) m4 =>
                      if rcS = 1#64 then
                        VkabPipelineTailCont ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
                          ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP starP
                          linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP Q m4
                      else Q (rcS, ()) m4) (fun _ _ _ _ => False) := by
                  split at hStarCont
                  · exact hStarCont
                  · exact absurd (And.intro hStNe hShNe0) (by assumption)
                fsteps_straight; apply vkab_wp_load64 lCadOut3
                fsteps_straight; apply vkab_wp_load64 lc3_3
                fsteps_straight; apply vkab_wp_load64 lCadIn3
                fsteps_straight; apply vkab_wp_load64 lnc_3
                fsteps_straight; apply vkab_wp_load64 lCadIn3
                fsteps_straight; apply vkab_wp_load64 lsh_3
                fsteps_straight; apply vkab_wp_load64 lCadIn3
                fsteps_straight; apply vkab_wp_load64 lnsh_3
                fsteps_straight; apply vkab_wp_load64 lStar3; fsteps_straight
                apply wp_call_of_spec; apply hStar; refine vkab_star_mono hStar' ?_
                rintro ⟨rcS, ⟨⟩⟩ m4 h4; fsteps_straight; fguard => hNeS hEqS
                · simp only [hNeS, ↓reduceIte] at h4; exact h4
                · simp only [hEqS, ↓reduceIte] at h4; fsteps_straight; fjump; exact h4
              · have hShEq0 : nSh = 0#64 := BitVec.eq_of_toNat_eq (by
                  have : (0#64 : BitVec 64).toNat = 0 := rfl; omega)
                have hTail' : VkabPipelineTailCont ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
                    ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP starP
                    linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP Q m3 := by
                  split at hStarCont
                  · rename_i hC; exact absurd hShEq0 hC.2
                  · exact hStarCont
                fsteps_straight; fjump; exact hTail'
            · have hTail' : VkabPipelineTailCont ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
                  ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP starP
                  linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP Q m3 := by
                split at hStarCont
                · rename_i hC; exact absurd hSt0 hC.1
                · exact hStarCont
              fsteps_straight; fjump; exact hTail'
        · intro _Jap _hJap
          rcases hHdr2 with ⟨_, _, _, _, _, _,
            _, _, _, _, _, _, _, _, lCadIn2, lCadOut2, lAtBr2, lNAtBr2, lAtSec2, lPinch2,
            _, _, _, _, _, _, _, _, _, _⟩
          fsteps_straight; apply vkab_wp_load64 lNAtBr2; fsteps_straight; fguard => hAtPos hAt0
          · have hNe0 : nAtBr ≠ 0 := fun h => by
              rw [vkab_bv64_ofNat_toNat hAt64] at hAtPos; omega
            simp only [hNe0, ↓reduceIte] at hPinchCont
            fsteps_straight; apply vkab_wp_load64 lCadOut2
            fsteps_straight; apply vkab_wp_load64 lc3_2
            fsteps_straight; apply vkab_wp_load64 lCadIn2
            fsteps_straight; apply vkab_wp_load64 lnc_2
            fsteps_straight; apply vkab_wp_load64 lAtBr2
            fsteps_straight; apply vkab_wp_load64 lNAtBr2
            fsteps_straight; apply vkab_wp_load64 lAtSec2
            fsteps_straight; apply vkab_wp_load64 lPinch2
            fsteps_straight; apply wp_call_of_spec; apply hPinch
            refine vkab_pinch_mono hPinchCont ?_
            rintro ⟨rcP, ⟨⟩⟩ m3 h3; fsteps_straight; fguard => hNeP hEqP
            · simp only [hNeP, ↓reduceIte] at h3; exact h3
            · simp only [hEqP, ↓reduceIte] at h3; fsteps_straight; fjump; exact h3
          · have hEq0 : nAtBr = 0 := by
              rw [vkab_bv64_ofNat_toNat hAt64] at hAt0; omega
            have hPinch' : afterPinch m2 := by
              split at hPinchCont
              · exact hPinchCont
              · exact absurd hEq0 (by assumption)
            fsteps_straight; fjump; exact hPinch'
      · intro _Jcop _hJcop
        fsteps_straight; apply vkab_wp_load64 lCadIn1; fsteps_straight; fguard => hCiNe hCiEq
        · simp only [hCiNe, ↓reduceIte] at hBranch
          obtain ⟨cOp, lcOp, hCopBr⟩ := hBranch
          fsteps_straight; apply vkab_wp_load64 lCadIn1
          fsteps_straight; apply vkab_wp_load64 lcOp
          fsteps_straight; apply vkab_wp_load64 lOp1
          fsteps_straight; fguard => hOpNe hOpEq
          · split at hCopBr
            · exact hCopBr
            · exact absurd hOpNe (by assumption)
          · split at hCopBr
            · exact absurd hOpEq (by assumption)
            · fsteps_straight; fjump; exact ⟨rfl, hCopBr⟩
        · have hBranch' : cadCont := by
            split at hBranch
            · exact hBranch
            · exact absurd hCiEq (by assumption)
          fsteps_straight; fjump; exact ⟨rfl, hBranch'⟩

#assert_std3 vkab_run_analytic_bool_wp

end LeanQbe.T.Examples.BRep.Proofs
