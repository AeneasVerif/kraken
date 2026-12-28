/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticXform
public import LeanQbe.T.Examples.BRep.Spec.VKernelAnalyticXform
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformSurfCsgWp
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
# FrameCalc V2.10 Polyhedral-to-CSG Promotion WP Proofs (`13`–`16`) for Stage P2
  (`BRep/Proofs/VKernelAnalyticXformPromoteCsgWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 450` lines) Tier-1 total-
correctness WP proofs for Functions `13`–`16`:
13. `vkax_build_plane_frame_wp`
14. `vkax_find_orig_axis_wp`
15. `vkax_find_plane_orig_wp`
16. `vkax_promote_poly_to_csg_wp` (**[EXPORT 5]**)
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
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticXform
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable Arithmetic & Memory Helpers for Promotion (`13`–`16`) -/

private theorem vkax_gcd3_assoc (a b c : Nat) :
    Nat.gcd (Nat.gcd (Nat.gcd 0 a) b) c = Nat.gcd a (Nat.gcd b c) := by
  rw [Nat.gcd_zero_left, Nat.gcd_assoc]

private theorem vkax_gcd2_zero (a b : Nat) :
    Nat.gcd (Nat.gcd 0 a) b = Nat.gcd a b := by
  rw [Nat.gcd_zero_left]

private theorem vkax_bv64_ofInt_i64_eq_iff {x : Int} (hx : vkabInI64 x) :
    (BitVec.ofInt 64 x == 0#64) = decide (x = 0) := by
  by_cases h : x = 0
  · subst h; decide
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro heq
    have := congrArg BitVec.toInt heq
    rw [vkax_bv64_ofInt_toInt hx] at this; exact h this

private theorem vkax_bv64_ofInt_slt0 {x : Int} (hx : vkabInI64 x) :
    BitVec.slt (BitVec.ofInt 64 x) 0#64 = decide (x < 0) := by
  rw [BitVec.slt_eq_decide, vkax_bv64_ofInt_toInt hx]; rfl

private theorem vkax_bv64_ofInt_sgt0 {x : Int} (hx : vkabInI64 x) :
    BitVec.slt 0#64 (BitVec.ofInt 64 x) = decide (0 < x) := by
  rw [BitVec.slt_eq_decide, vkax_bv64_ofInt_toInt hx]; rfl

private theorem vkax_int_mul_bound {x y : Int} {bx by_ : Nat}
    (hx : -(bx : Int) ≤ x ∧ x ≤ bx) (hy : -(by_ : Int) ≤ y ∧ y ≤ by_) :
    -((bx * by_ : Nat) : Int) ≤ x * y ∧ x * y ≤ (bx * by_ : Nat) := by
  have h1 : x.natAbs ≤ bx := by omega
  have h2 : y.natAbs ≤ by_ := by omega
  have h3 : (x * y).natAbs ≤ bx * by_ := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul h1 h2
  omega

private theorem vkax_int_sq_pos {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  by_cases h : 0 < x
  · exact Int.mul_pos h h
  · exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)

private theorem vkax_ite_t {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem vkax_ite_f {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  split
  · contradiction
  · rfl

private theorem vkax_bv64_abs_eq' {x : Int} (hx : vkabInI64 x) :
    (if x < 0 then (0#64 : BitVec 64) - BitVec.ofInt 64 x else BitVec.ofInt 64 x) =
      BitVec.ofNat 64 x.natAbs := by
  unfold vkabInI64 at hx
  by_cases hn : x < 0
  · simp only [hn, ite_true]
    rw [show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl, vkax_bv64_ofInt_sub,
        Int.zero_sub, ← vkax_bv64_ofInt_ofNat]
    congr 1; omega
  · simp only [hn, ite_false, ← vkax_bv64_ofInt_ofNat]
    congr 1; omega

private theorem vkax_surfFrameOnly_of_stores {p : BitVec 64} {s : VkabSurfModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hRng : VkaxSurfInRange s)
    (hC : (cell (t := i32) p (BitVec.ofNat 32 s.surfId) ⋆
           cell (t := i32) (p + 4#64) (BitVec.ofNat 32 s.kind) ⋆
           cell64 (p + 8#64) (BitVec.ofNat 64 s.frameScale) ⋆
           VkaxWord64Slots (p + 16#64) 3 ⋆
           cell64 (p + 40#64) (BitVec.ofInt 64 s.ux) ⋆
           cell64 (p + 48#64) (BitVec.ofInt 64 s.uy) ⋆
           cell64 (p + 56#64) (BitVec.ofInt 64 s.uz) ⋆
           cell64 (p + 64#64) (BitVec.ofInt 64 s.vx) ⋆
           cell64 (p + 72#64) (BitVec.ofInt 64 s.vy) ⋆
           cell64 (p + 80#64) (BitVec.ofInt 64 s.vz) ⋆
           cell64 (p + 88#64) (BitVec.ofInt 64 s.wx) ⋆
           cell64 (p + 96#64) (BitVec.ofInt 64 s.wy) ⋆
           cell64 (p + 104#64) (BitVec.ofInt 64 s.wz) ⋆
           cell64 (p + 112#64) (BitVec.ofInt 64 s.r1) ⋆
           cell64 (p + 120#64) (BitVec.ofInt 64 s.r2) ⋆ R) m) :
    (VkaxSurfFrameOnlyAt p s ⋆ R) m :=
  vkax_sep_weaken_l' (fperm% hC : ((cell (t := i32) p _ ⋆ cell (t := i32) (p + 4#64) _ ⋆
    cell64 (p + 8#64) _ ⋆ VkaxWord64Slots (p + 16#64) 3 ⋆
    cell64 (p + 40#64) _ ⋆ cell64 (p + 48#64) _ ⋆ cell64 (p + 56#64) _ ⋆
    cell64 (p + 64#64) _ ⋆ cell64 (p + 72#64) _ ⋆ cell64 (p + 80#64) _ ⋆
    cell64 (p + 88#64) _ ⋆ cell64 (p + 96#64) _ ⋆ cell64 (p + 104#64) _ ⋆
    cell64 (p + 112#64) _ ⋆ cell64 (p + 120#64) _) ⋆ R) m)
    fun _ hx => ⟨hRng, hx⟩

public theorem vkax_surfFrameOnly_join_orig {p : BitVec 64} {s : VkabSurfModel} {ox oy oz : Int}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hcx : vkabInI64 ox) (hcy : vkabInI64 oy) (hcz : vkabInI64 oz)
    (h : (VkaxStepVec3At (p + 16#64) ⟨ox, oy, oz⟩ ⋆
          (cell (t := i32) p (BitVec.ofNat 32 s.surfId) ⋆
           cell (t := i32) (p + 4#64) (BitVec.ofNat 32 s.kind) ⋆
           cell64 (p + 8#64) (BitVec.ofNat 64 s.frameScale) ⋆
           cell64 (p + 40#64) (BitVec.ofInt 64 s.ux) ⋆
           cell64 (p + 48#64) (BitVec.ofInt 64 s.uy) ⋆
           cell64 (p + 56#64) (BitVec.ofInt 64 s.uz) ⋆
           cell64 (p + 64#64) (BitVec.ofInt 64 s.vx) ⋆
           cell64 (p + 72#64) (BitVec.ofInt 64 s.vy) ⋆
           cell64 (p + 80#64) (BitVec.ofInt 64 s.vz) ⋆
           cell64 (p + 88#64) (BitVec.ofInt 64 s.wx) ⋆
           cell64 (p + 96#64) (BitVec.ofInt 64 s.wy) ⋆
           cell64 (p + 104#64) (BitVec.ofInt 64 s.wz) ⋆
           cell64 (p + 112#64) (BitVec.ofInt 64 s.r1) ⋆
           cell64 (p + 120#64) (BitVec.ofInt 64 s.r2)) ⋆ R) m)
    (hRng : VkaxSurfInRange s) :
    (VkaxSurfAt p { s with cx := ox, cy := oy, cz := oz } ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, hm1, hm2⟩ :=
    sep_iff.mp (fperm% h : (VkaxStepVec3At (p + 16#64) ⟨ox, oy, oz⟩ ⋆
    ((cell (t := i32) p (BitVec.ofNat 32 s.surfId) ⋆
      cell (t := i32) (p + 4#64) (BitVec.ofNat 32 s.kind) ⋆
      cell64 (p + 8#64) (BitVec.ofNat 64 s.frameScale) ⋆
      cell64 (p + 40#64) (BitVec.ofInt 64 s.ux) ⋆
      cell64 (p + 48#64) (BitVec.ofInt 64 s.uy) ⋆
      cell64 (p + 56#64) (BitVec.ofInt 64 s.uz) ⋆
      cell64 (p + 64#64) (BitVec.ofInt 64 s.vx) ⋆
      cell64 (p + 72#64) (BitVec.ofInt 64 s.vy) ⋆
      cell64 (p + 80#64) (BitVec.ofInt 64 s.vz) ⋆
      cell64 (p + 88#64) (BitVec.ofInt 64 s.wx) ⋆
      cell64 (p + 96#64) (BitVec.ofInt 64 s.wy) ⋆
      cell64 (p + 104#64) (BitVec.ofInt 64 s.wz) ⋆
      cell64 (p + 112#64) (BitVec.ofInt 64 s.r1) ⋆
      cell64 (p + 120#64) (BitVec.ofInt 64 s.r2)) ⋆ R)) m)
  rcases hm1 with ⟨_, _, _, hm1C⟩
  rw [show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
      show p + 16#64 + 16#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl] at hm1C
  have hComb : ((cell64 (p + 16#64) (BitVec.ofInt 64 ox) ⋆
      cell64 (p + 24#64) (BitVec.ofInt 64 oy) ⋆
      cell64 (p + 32#64) (BitVec.ofInt 64 oz)) ⋆
      ((cell (t := i32) p (BitVec.ofNat 32 s.surfId) ⋆
        cell (t := i32) (p + 4#64) (BitVec.ofNat 32 s.kind) ⋆
        cell64 (p + 8#64) (BitVec.ofNat 64 s.frameScale) ⋆
        cell64 (p + 40#64) (BitVec.ofInt 64 s.ux) ⋆
        cell64 (p + 48#64) (BitVec.ofInt 64 s.uy) ⋆
        cell64 (p + 56#64) (BitVec.ofInt 64 s.uz) ⋆
        cell64 (p + 64#64) (BitVec.ofInt 64 s.vx) ⋆
        cell64 (p + 72#64) (BitVec.ofInt 64 s.vy) ⋆
        cell64 (p + 80#64) (BitVec.ofInt 64 s.vz) ⋆
        cell64 (p + 88#64) (BitVec.ofInt 64 s.wx) ⋆
        cell64 (p + 96#64) (BitVec.ofInt 64 s.wy) ⋆
        cell64 (p + 104#64) (BitVec.ofInt 64 s.wz) ⋆
        cell64 (p + 112#64) (BitVec.ofInt 64 s.r1) ⋆
        cell64 (p + 120#64) (BitVec.ofInt 64 s.r2)) ⋆ R)) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdj, hm1C, hm2⟩
  rcases hRng with ⟨r0, r1, r2, _, _, _, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩
  exact vkax_surfAt_of_stores ⟨r0, r1, r2, hcx, hcy, hcz, r6, r7, r8, r9, r10, r11, r12, r13, r14,
    r15, r16⟩
    (by fperm hComb)

public theorem vkax_surfFrameOnly_to_slot {p : BitVec 64} {s : VkabSurfModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (VkaxSurfFrameOnlyAt p s ⋆ R) m) : (VkaxSurfSlot p ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, hF1, hm2⟩ := sep_iff.mp h
  rcases hF1 with ⟨_, hC⟩
  have hW : ((fun mx => ∃ w, cell (t := i32) p w mx) ⋆
      (fun mx => ∃ w, cell (t := i32) (p + 4#64) w mx) ⋆
      VkaxWord64Slots (p + 8#64) 15) m1 := by
    have w32 : ∀ {a : BitVec 64} {v : BitVec 32} {Q1 : Mem 64 → Prop} {mx : Mem 64},
        (cell (t := i32) a v ⋆ Q1) mx → ((fun m0 => ∃ w, cell (t := i32) a w m0) ⋆ Q1) mx :=
      fun hx => vkax_sep_weaken_l' hx fun _ c => ⟨_, c⟩
    have w64 : ∀ {a v : BitVec 64} {Q1 : Mem 64 → Prop} {mx : Mem 64},
        (cell64 a v ⋆ Q1) mx → ((fun m0 => ∃ w, cell64 a w m0) ⋆ Q1) mx :=
      fun hx => vkax_sep_weaken_l' hx fun _ c => ⟨_, c⟩
    have h0 := w32 (fperm% hC : (cell (t := i32) p _ ⋆ _) m1)
    have h1 := w32 (fperm% h0 : (cell (t := i32) (p + 4#64) _ ⋆ _) m1)
    have h2 := w64 (fperm% h1 : (cell64 (p + 8#64) _ ⋆ _) m1)
    have h3 := w64 (fperm% h2 : (cell64 (p + 40#64) _ ⋆ _) m1)
    have h4 := w64 (fperm% h3 : (cell64 (p + 48#64) _ ⋆ _) m1)
    have h5 := w64 (fperm% h4 : (cell64 (p + 56#64) _ ⋆ _) m1)
    have h6 := w64 (fperm% h5 : (cell64 (p + 64#64) _ ⋆ _) m1)
    have h7 := w64 (fperm% h6 : (cell64 (p + 72#64) _ ⋆ _) m1)
    have h8 := w64 (fperm% h7 : (cell64 (p + 80#64) _ ⋆ _) m1)
    have h9 := w64 (fperm% h8 : (cell64 (p + 88#64) _ ⋆ _) m1)
    have h10 := w64 (fperm% h9 : (cell64 (p + 96#64) _ ⋆ _) m1)
    have h11 := w64 (fperm% h10 : (cell64 (p + 104#64) _ ⋆ _) m1)
    have h12 := w64 (fperm% h11 : (cell64 (p + 112#64) _ ⋆ _) m1)
    have h13 := w64 (fperm% h12 : (cell64 (p + 120#64) _ ⋆ _) m1)
    have hS : ∀ (a : BitVec 64) (n : Nat),
        VkaxWord64Slots (p + a) (n + 1) =
          ((fun mx => ∃ w, cell64 (p + a) w mx) ⋆ VkaxWord64Slots (p + (a + 8#64)) n) := by
      intro a n; simp only [VkaxWord64Slots, BitVec.add_assoc]
    rw [hS 8#64 14, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]
    rw [hS 16#64 13, show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl]
    rw [hS 24#64 12, show (24#64 : BitVec 64) + 8#64 = 32#64 from rfl]
    rw [hS 32#64 11, show (32#64 : BitVec 64) + 8#64 = 40#64 from rfl]
    rw [hS 40#64 10, show (40#64 : BitVec 64) + 8#64 = 48#64 from rfl]
    rw [hS 48#64 9, show (48#64 : BitVec 64) + 8#64 = 56#64 from rfl]
    rw [hS 56#64 8, show (56#64 : BitVec 64) + 8#64 = 64#64 from rfl]
    rw [hS 64#64 7, show (64#64 : BitVec 64) + 8#64 = 72#64 from rfl]
    rw [hS 72#64 6, show (72#64 : BitVec 64) + 8#64 = 80#64 from rfl]
    rw [hS 80#64 5, show (80#64 : BitVec 64) + 8#64 = 88#64 from rfl]
    rw [hS 88#64 4, show (88#64 : BitVec 64) + 8#64 = 96#64 from rfl]
    rw [hS 96#64 3, show (96#64 : BitVec 64) + 8#64 = 104#64 from rfl]
    rw [hS 104#64 2, show (104#64 : BitVec 64) + 8#64 = 112#64 from rfl]
    rw [hS 112#64 1, show (112#64 : BitVec 64) + 8#64 = 120#64 from rfl]
    rw [hS 120#64 0]; simp only [VkaxWord64Slots]
    simp only [VkaxWord64Slots, BitVec.add_assoc] at h13
    rw [show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl,
        show (16#64 : BitVec 64) + (8#64 + 8#64) = 32#64 from rfl] at h13
    fperm h13
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, hW, hm2⟩

private theorem vkax_buildPlaneFrame_inRange {a b c : Int} {sid : Nat}
    (hsid : sid < 2 ^ 32)
    (hna : vkabInFrame (vkaxReduceNormal a b c).1)
    (hnb : vkabInFrame (vkaxReduceNormal a b c).2.1)
    (hnc : vkabInFrame (vkaxReduceNormal a b c).2.2) :
    VkaxSurfInRange (vkaxBuildPlaneFrame a b c sid 0 0 0) := by
  unfold vkabInFrame vkabFrameScaleMaxI at hna hnb hnc
  have hSD : ∀ (x : Int) (d : Nat), -10000000 ≤ x ∧ x ≤ 10000000 →
      -(2 ^ 63 : Int) ≤ vkaxSDivPos x d ∧ vkaxSDivPos x d < 2 ^ 63 := by
    intro x d ⟨hlo, hhi⟩; unfold vkaxSDivPos
    have hna : x.natAbs ≤ 10000000 := by omega
    have hle : ((x.natAbs / d : Nat) : Int) ≤ 10000000 :=
      Int.ofNat_le.mpr (Nat.le_trans (Nat.div_le_self _ _) hna)
    have h0 : (0 : Int) ≤ ((x.natAbs / d : Nat) : Int) := Int.natCast_nonneg _
    by_cases hneg : x < 0
    · simp only [hneg, ite_true]; exact ⟨by omega, by omega⟩
    · simp only [hneg, ite_false]; exact ⟨by omega, by omega⟩
  have hSD1 : ∀ (x : Int) (d : Nat), -1024 ≤ x ∧ x ≤ 1024 →
      -1024 ≤ (if 1 < d then vkaxSDivPos x d else x) ∧
        (if 1 < d then vkaxSDivPos x d else x) ≤ 1024 := by
    intro x d ⟨hlo, hhi⟩; unfold vkaxSDivPos
    have hna : x.natAbs ≤ 1024 := by omega
    have hle : ((x.natAbs / d : Nat) : Int) ≤ 1024 :=
      Int.ofNat_le.mpr (Nat.le_trans (Nat.div_le_self _ _) hna)
    have h0 : (0 : Int) ≤ ((x.natAbs / d : Nat) : Int) := Int.natCast_nonneg _
    by_cases hd : 1 < d <;> simp only [hd, ite_true, ite_false]
    · by_cases hneg : x < 0
      · simp only [hneg, ite_true]; exact ⟨by omega, by omega⟩
      · simp only [hneg, ite_false]; exact ⟨by omega, by omega⟩
    · exact ⟨hlo, hhi⟩
  have hSD2 : ∀ (x : Int) (d : Nat), -10000000 ≤ x ∧ x ≤ 10000000 →
      -(2 ^ 63 : Int) ≤ (if 1 < d then vkaxSDivPos x d else x) ∧
        (if 1 < d then vkaxSDivPos x d else x) < 2 ^ 63 := by
    intro x d ⟨hlo, hhi⟩; unfold vkaxSDivPos
    have hna : x.natAbs ≤ 10000000 := by omega
    have hle : ((x.natAbs / d : Nat) : Int) ≤ 10000000 :=
      Int.ofNat_le.mpr (Nat.le_trans (Nat.div_le_self _ _) hna)
    have h0 : (0 : Int) ≤ ((x.natAbs / d : Nat) : Int) := Int.natCast_nonneg _
    by_cases hd : 1 < d <;> simp only [hd, ite_true, ite_false]
    · by_cases hneg : x < 0
      · simp only [hneg, ite_true]; exact ⟨by omega, by omega⟩
      · simp only [hneg, ite_false]; exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  unfold vkaxBuildPlaneFrame
  generalize hRn : vkaxReduceNormal a b c = rn at hna hnb hnc ⊢
  rcases rn with ⟨na, nb, nc⟩
  dsimp only at hna hnb hnc ⊢
  have hFallback : ∀ (f : VkabSurfModel),
      f = (let u1 := if na ≠ 0 ∨ nb ≠ 0 then (-nb, na, (0 : Int)) else (1, 0, 0)
           let gu := Nat.gcd u1.1.natAbs u1.2.1.natAbs
           let ux := if 1 < gu then vkaxSDivPos u1.1 gu else u1.1
           let uy := if 1 < gu then vkaxSDivPos u1.2.1 gu else u1.2.1
           let uz := u1.2.2
           let v1x := nb * uz - nc * uy
           let v1y := nc * ux - na * uz
           let v1z := na * uy - nb * ux
           let gv := Nat.gcd v1x.natAbs (Nat.gcd v1y.natAbs v1z.natAbs)
           { surfId := sid, kind := vkabSurfPlane, frameScale := 1, cx := 0, cy := 0, cz := 0
             ux := ux, uy := uy, uz := uz
             vx := if 1 < gv then vkaxSDivPos v1x gv else v1x
             vy := if 1 < gv then vkaxSDivPos v1y gv else v1y
             vz := if 1 < gv then vkaxSDivPos v1z gv else v1z
             wx := na, wy := nb, wz := nc, r1 := 0, r2 := 0 }) →
      VkaxSurfInRange f := by
    intro f hf; rw [hf]; dsimp only
    let u1 := if na ≠ 0 ∨ nb ≠ 0 then (-nb, na, (0 : Int)) else (1, 0, 0)
    have hu1x : -1024 ≤ u1.1 ∧ u1.1 ≤ 1024 := by
      dsimp only [u1]
      by_cases h0 : na ≠ 0 ∨ nb ≠ 0 <;> simp only [h0, ite_true, ite_false] <;> omega
    have hu1y : -1024 ≤ u1.2.1 ∧ u1.2.1 ≤ 1024 := by
      dsimp only [u1]
      by_cases h0 : na ≠ 0 ∨ nb ≠ 0 <;> simp only [h0, ite_true, ite_false] <;> omega
    have hu1z : u1.2.2 = 0 := by
      dsimp only [u1]; by_cases h0 : na ≠ 0 ∨ nb ≠ 0 <;> simp only [h0, ite_true, ite_false]
    let gu := Nat.gcd u1.1.natAbs u1.2.1.natAbs
    have hux := hSD1 _ gu hu1x; have huy := hSD1 _ gu hu1y
    have h1 := vkax_int_mul_bound (bx := 1024) (by_ := 1024) hnc huy
    have h2 := vkax_int_mul_bound (bx := 1024) (by_ := 1024) hnc hux
    have h3 := vkax_int_mul_bound (bx := 1024) (by_ := 1024) hna huy
    have h4 := vkax_int_mul_bound (bx := 1024) (by_ := 1024) hnb hux
    unfold VkaxSurfInRange vkabInI64 vkabSurfPlane; dsimp only
    change sid < 2 ^ 32 ∧ 0 < 2 ^ 32 ∧ 1 < 2 ^ 64 ∧ _
    have huxI : -(2 ^ 63 : Int) ≤ (if 1 < gu then vkaxSDivPos u1.1 gu else u1.1) ∧
        (if 1 < gu then vkaxSDivPos u1.1 gu else u1.1) < 2 ^ 63 := ⟨by omega, by omega⟩
    have huyI : -(2 ^ 63 : Int) ≤ (if 1 < gu then vkaxSDivPos u1.2.1 gu else u1.2.1) ∧
        (if 1 < gu then vkaxSDivPos u1.2.1 gu else u1.2.1) < 2 ^ 63 := ⟨by omega, by omega⟩
    have hZ : u1.2.2 = 0 := hu1z
    have hM1 : nb * u1.2.2 = 0 := by rw [hZ, Int.mul_zero]
    have hM2 : na * u1.2.2 = 0 := by rw [hZ, Int.mul_zero]
    have hV1 : -10000000 ≤ nb * u1.2.2 - nc * (if 1 < gu then vkaxSDivPos u1.2.1 gu else u1.2.1) ∧
        nb * u1.2.2 - nc * (if 1 < gu then vkaxSDivPos u1.2.1 gu else u1.2.1) ≤ 10000000 := by
      rw [hM1]; exact ⟨by omega, by omega⟩
    have hV2 : -10000000 ≤ nc * (if 1 < gu then vkaxSDivPos u1.1 gu else u1.1) - na * u1.2.2 ∧
        nc * (if 1 < gu then vkaxSDivPos u1.1 gu else u1.1) - na * u1.2.2 ≤ 10000000 := by
      rw [hM2]; exact ⟨by omega, by omega⟩
    have hV3 : -10000000 ≤ na * (if 1 < gu then vkaxSDivPos u1.2.1 gu else u1.2.1) - nb *
      (if 1 < gu then vkaxSDivPos u1.1 gu else u1.1) ∧
        na * (if 1 < gu then vkaxSDivPos u1.2.1 gu else u1.2.1) - nb *
          (if 1 < gu then vkaxSDivPos u1.1 gu else u1.1) ≤ 10000000 :=
      ⟨by omega, by omega⟩
    refine ⟨hsid, by omega, by omega, by omega, by omega, by omega,
      huxI, huyI, by rw [hZ]; omega,
      hSD2 _ _ hV1, hSD2 _ _ hV2, hSD2 _ _ hV3,
      by omega, by omega, by omega, by omega, by omega⟩
  by_cases hPyth : vkaxIsqrt (na * na + nb * nb + nc * nc).toNat *
    vkaxIsqrt (na * na + nb * nb + nc * nc).toNat = (na * na + nb * nb + nc * nc).toNat ∧
      vkaxIsqrt (na * na + nb * nb + nc * nc).toNat ≤ vkabFrameScaleMax
  · rw [vkax_ite_t hPyth]
    have hsr : vkaxIsqrt (na * na + nb * nb + nc * nc).toNat ≤ 1024 := hPyth.2
    let si : Int := (vkaxIsqrt (na * na + nb * nb + nc * nc).toNat : Int)
    let pv : Int := if nc < 0 then si - nc else si + nc
    let sp : Int := si * pv
    let u0x := if nc < 0 then sp - na * na else na * na - sp
    let u0y := if nc < 0 then -(na * nb) else na * nb
    let u0z := na * pv
    let v0x := na * nb
    let v0y := nb * nb - sp
    let v0z := if nc < 0 then -(nb * pv) else nb * pv
    let w0x := pv * na; let w0y := pv * nb; let w0z := pv * nc
    let gf := Nat.gcd
      (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd sp.natAbs
      u0x.natAbs) u0y.natAbs) u0z.natAbs) v0x.natAbs) v0y.natAbs) v0z.natAbs) w0x.natAbs)
        w0y.natAbs) w0z.natAbs
    by_cases hFs : 1 ≤ sp.natAbs / gf ∧ sp.natAbs / gf ≤ vkabFrameScaleMax
    · rw [vkax_ite_t hFs]
      have hpv : -(2048 : Int) ≤ pv ∧ pv ≤ 2048 := by dsimp only [pv, si]; split <;> omega
      have hsp := vkax_int_mul_bound (bx := 1024) (by_ := 2048) (x := si) (y :=
        pv) (by dsimp only [si]; omega) hpv
      have ha2 := vkax_int_mul_bound (bx := 1024) (by_ := 1024) hna hna
      have hab := vkax_int_mul_bound (bx := 1024) (by_ := 1024) hna hnb
      have hb2 := vkax_int_mul_bound (bx := 1024) (by_ := 1024) hnb hnb
      have hap := vkax_int_mul_bound (bx := 1024) (by_ := 2048) hna hpv
      have hbp := vkax_int_mul_bound (bx := 1024) (by_ := 2048) hnb hpv
      have hpa := vkax_int_mul_bound (bx := 2048) (by_ := 1024) hpv hna
      have hpb := vkax_int_mul_bound (bx := 2048) (by_ := 1024) hpv hnb
      have hpc := vkax_int_mul_bound (bx := 2048) (by_ := 1024) hpv hnc
      have hu0xB : -(10000000 : Int) ≤ u0x ∧ u0x ≤ 10000000 := by dsimp only [u0x]; split <;> omega
      have hu0yB : -(10000000 : Int) ≤ u0y ∧ u0y ≤ 10000000 := by dsimp only [u0y]; split <;> omega
      have hu0zB : -(10000000 : Int) ≤ u0z ∧ u0z ≤ 10000000 := by dsimp only [u0z]; omega
      have hv0xB : -(10000000 : Int) ≤ v0x ∧ v0x ≤ 10000000 := by dsimp only [v0x]; omega
      have hv0yB : -(10000000 : Int) ≤ v0y ∧ v0y ≤ 10000000 := by dsimp only [v0y]; omega
      have hv0zB : -(10000000 : Int) ≤ v0z ∧ v0z ≤ 10000000 := by dsimp only [v0z]; split <;> omega
      have hw0xB : -(10000000 : Int) ≤ w0x ∧ w0x ≤ 10000000 := by dsimp only [w0x]; omega
      have hw0yB : -(10000000 : Int) ≤ w0y ∧ w0y ≤ 10000000 := by dsimp only [w0y]; omega
      have hw0zB : -(10000000 : Int) ≤ w0z ∧ w0z ≤ 10000000 := by dsimp only [w0z]; omega
      unfold vkabFrameScaleMax at hFs
      unfold VkaxSurfInRange vkabInI64 vkabSurfPlane; dsimp only
      refine ⟨hsid, by omega, by exact Nat.lt_of_le_of_lt hFs.2 (by decide), by omega, by omega,
        by omega,
        hSD _ _ hu0xB, hSD _ _ hu0yB, hSD _ _ hu0zB,
        hSD _ _ hv0xB, hSD _ _ hv0yB, hSD _ _ hv0zB,
        hSD _ _ hw0xB, hSD _ _ hw0yB, hSD _ _ hw0zB, by omega, by omega⟩
    · rw [vkax_ite_f hFs]; exact hFallback _ rfl
  · rw [vkax_ite_f hPyth]; exact hFallback _ rfl

private theorem vkax_buildPlaneFrame_meta (a b c : Int) (sid : Nat) (cx cy cz : Int) :
    (vkaxBuildPlaneFrame a b c sid cx cy cz).surfId = sid ∧
    (vkaxBuildPlaneFrame a b c sid cx cy cz).kind = vkabSurfPlane ∧
    (vkaxBuildPlaneFrame a b c sid cx cy cz).r1 = 0 ∧
    (vkaxBuildPlaneFrame a b c sid cx cy cz).r2 = 0 := by
  unfold vkaxBuildPlaneFrame
  cases hR : vkaxReduceNormal a b c with
  | mk na p =>
    cases p with
    | mk nb nc =>
      dsimp only
      let n2 := (na * na + nb * nb + nc * nc).toNat
      let sr := vkaxIsqrt n2
      by_cases h1 : sr * sr = n2 ∧ sr ≤ vkabFrameScaleMax
      · rw [vkax_ite_t h1]
        let si : Int := (sr : Int)
        let pv : Int := if nc < 0 then si - nc else si + nc
        let sp : Int := si * pv
        let u0x := if nc < 0 then sp - na * na else na * na - sp
        let u0y := if nc < 0 then -(na * nb) else na * nb
        let u0z := na * pv
        let v0x := na * nb
        let v0y := nb * nb - sp
        let v0z := if nc < 0 then -(nb * pv) else nb * pv
        let w0x := pv * na; let w0y := pv * nb; let w0z := pv * nc
        let gf := Nat.gcd
          (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd sp.natAbs
          u0x.natAbs) u0y.natAbs) u0z.natAbs) v0x.natAbs) v0y.natAbs) v0z.natAbs) w0x.natAbs)
            w0y.natAbs) w0z.natAbs
        by_cases h2 : 1 ≤ sp.natAbs / gf ∧ sp.natAbs / gf ≤ vkabFrameScaleMax
        · rw [vkax_ite_t h2]; exact ⟨rfl, rfl, rfl, rfl⟩
        · rw [vkax_ite_f h2]; exact ⟨rfl, rfl, rfl, rfl⟩
      · rw [vkax_ite_f h1]; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem vkax_int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -x := by omega
    have h3 := Int.mul_nonneg h2 h2
    rw [Int.neg_mul_neg] at h3; exact h3

private theorem vkax_gcd_le_max {a b B : Nat} (ha : a ≤ B) (hb : b ≤ B) : Nat.gcd a b ≤ B := by
  by_cases h0 : a > 0
  · exact Nat.le_trans (Nat.gcd_le_left b h0) ha
  · rw [show a = 0 by omega, Nat.gcd_zero_left]; exact hb

private theorem vkax_bv64_ule_shift_iff {x : Int} {B : Nat} (hx : vkabInI64 x)
    (hB : B < 2 ^ 60) :
    BitVec.ule (BitVec.ofInt 64 x + BitVec.ofNat 64 B) (BitVec.ofNat 64 (2 * B)) = true ↔
      -(B : Int) ≤ x ∧ x ≤ (B : Int) := by
  have hUgt := vkax_bv64_ugt_shift_iff hx hB
  rw [BitVec.ule_eq_decide, decide_eq_true_iff]
  constructor
  · intro hLe
    have hF : BitVec.ult (BitVec.ofNat 64 (2 * B)) (BitVec.ofInt 64 x + BitVec.ofNat 64 B) =
      false := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not]; omega
    exact hUgt.mp hF
  · intro hIn
    have hF := hUgt.mpr hIn
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not] at hF; omega

/-! ## 2. Function 13: `brep_vkax_build_plane_frame` -/

private theorem vkax_wp_pf_shift_chk {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {v : Int} {B : Nat} {eF : Expr Val Cont [i64]}
    (hv : vkabInI64 v) (hB : B < 2 ^ 60)
    (hBad : ¬ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) → Q (3#64, ()) m)
    (hk : (-(B : Int) ≤ v ∧ v ≤ (B : Int)) → wp Γ Q X eF m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var (BitVec.ofInt 64 v),
                            Arg.imm (BitVec.ofNat 64 B), ()) } fun p =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                   args := (Arg.var p.fst,
                            Arg.imm (BitVec.ofNat 64 (2 * B)), ()) } fun c =>
       Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 3, ())) eF) m := by
  apply vkax_wp_add64; apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [wp_jnz]; refine ⟨fun hT => ?_, fun hF => ?_⟩
  · dsimp only [Arg.val] at hT
    exact hBad fun h => by
      have h0 := (vkax_bv64_ugt_shift_iff hv hB).mpr h
      change BitVec.ult (BitVec.ofNat 64 (2 * B))
        (BitVec.ofInt 64 v + BitVec.ofNat 64 B) = true at hT
      rw [h0] at hT; exact Bool.false_ne_true hT
  · dsimp only [Arg.val] at hF
    exact hk ((vkax_bv64_ugt_shift_iff hv hB).mp hF)

private theorem vkax_wp_pf_gcd_abs {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {acc : Nat} {v : Int} {k : Tup Val [i64] → Expr Val Cont rs}
    (hGcdAbs : Γ.Has "brep_vkax_gcd_abs" vkaxGcdAbsSpec)
    (hAccLt : acc < 2 ^ 64) (hv62 : -(2 ^ 62 : Int) ≤ v ∧ v < 2 ^ 62)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (Nat.gcd acc v.natAbs), ())) m) :
    wp Γ Q X
      (Expr.call "brep_vkax_gcd_abs" (as := [i64, i64]) (bs := [i64])
        (Arg.var (BitVec.ofNat 64 acc), Arg.var (BitVec.ofInt 64 v), ()) k) m := by
  apply wp_call_of_spec; apply hGcdAbs; dsimp only [vals, Arg.val, vkaxGcdAbsSpec]
  rw [vkax_bv64_ofInt_toInt (by unfold vkabInI64; omega), vkax_bv64_ofNat_toNat hAccLt]
  exact ⟨hv62.1, hv62.2, hk⟩

private theorem vkax_wp_pf_sdiv_pos {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {v : Int} {g : Nat} {k : Tup Val [i64] → Expr Val Cont rs}
    (hSDiv : Γ.Has "brep_vkax_sdiv_pos" vkaxSDivPosSpec)
    (hv62 : -(2 ^ 62 : Int) ≤ v ∧ v < 2 ^ 62) (hgPos : 0 < g) (hgLt : g < 2 ^ 64)
    (hk : wp Γ Q X (k (BitVec.ofInt 64 (vkaxSDivPos v g), ())) m) :
    wp Γ Q X
      (Expr.call "brep_vkax_sdiv_pos" (as := [i64, i64]) (bs := [i64])
        (Arg.var (BitVec.ofInt 64 v), Arg.var (BitVec.ofNat 64 g), ()) k) m := by
  apply wp_call_of_spec; apply hSDiv; dsimp only [vals, Arg.val, vkaxSDivPosSpec]
  rw [vkax_bv64_ofInt_toInt (by unfold vkabInI64; omega), vkax_bv64_ofNat_toNat hgLt]
  exact ⟨hv62.1, hv62.2, hgPos, hk⟩

private theorem vkax_wp_pf_store_surf {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {sidBv outPtr fso uf0 uf1 uf2 vf0 vf1 vf2 w0 w1 w2 : BitVec 64}
    {res : VkabSurfModel} {R : Mem 64 → Prop}
    (hMem : (VkaxSurfSlot outPtr ⋆ R) m)
    (hRng : VkaxSurfInRange res)
    (hMeta : res.surfId = sidBv.toNat ∧ res.kind = vkabSurfPlane ∧ res.r1 = 0 ∧ res.r2 = 0)
    (hfsE : fso = BitVec.ofNat 64 res.frameScale)
    (hu0E : uf0 = BitVec.ofInt 64 res.ux) (hu1E : uf1 = BitVec.ofInt 64 res.uy)
    (hu2E : uf2 = BitVec.ofInt 64 res.uz)
    (hv0E : vf0 = BitVec.ofInt 64 res.vx) (hv1E : vf1 = BitVec.ofInt 64 res.vy)
    (hv2E : vf2 = BitVec.ofInt 64 res.vz)
    (hw0E : w0 = BitVec.ofInt 64 res.wx) (hw1E : w1 = BitVec.ofInt 64 res.wy)
    (hw2E : w2 = BitVec.ofInt 64 res.wz)
    (hRet : ∀ m', (VkaxSurfFrameOnlyAt outPtr res ⋆ R) m' → Q (1#64, ()) m') :
    let stepSt (off : BitVec 64) (val : Arg Val i64) (nxt : Expr Val Cont [i64]) :
        Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm off, ()) } fun p =>
      Expr.store val (Arg.var p.fst) nxt
    wp Γ Q X
      (Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var sidBv, ()) } fun t =>
       Expr.store (t := i32) (Arg.var t.fst) (Arg.var outPtr)
       (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var outPtr, Arg.imm 4, ()) } fun p =>
        Expr.store (t := i32) (Arg.imm 0#32) (Arg.var p.fst)
        (stepSt 8 (Arg.var fso)
         (stepSt 40 (Arg.var uf0) (stepSt 48 (Arg.var uf1) (stepSt 56 (Arg.var uf2)
          (stepSt 64 (Arg.var vf0) (stepSt 72 (Arg.var vf1) (stepSt 80 (Arg.var vf2)
           (stepSt 88 (Arg.var w0) (stepSt 96 (Arg.var w1) (stepSt 104 (Arg.var w2)
            (stepSt 112 (Arg.imm 0) (stepSt 120 (Arg.imm 0)
              (Expr.ret (Arg.imm 1, ())))))))))))))))) m := by
  obtain ⟨w0s, w1s, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, hmU⟩ :=
    vkax_surfSlot_unpack hMem
  have hOrigSlots : (VkaxWord64Slots (outPtr + 16#64) 3 ⋆
      cell (t := i32) outPtr w0s ⋆ cell (t := i32) (outPtr + 4#64) w1s ⋆
      cell64 (outPtr + 8#64) q0 ⋆ cell64 (outPtr + 40#64) q4 ⋆ cell64 (outPtr + 48#64) q5 ⋆
      cell64 (outPtr + 56#64) q6 ⋆ cell64 (outPtr + 64#64) q7 ⋆ cell64 (outPtr + 72#64) q8 ⋆
      cell64 (outPtr + 80#64) q9 ⋆ cell64 (outPtr + 88#64) q10 ⋆ cell64 (outPtr + 96#64) q11 ⋆
      cell64 (outPtr + 104#64) q12 ⋆ cell64 (outPtr + 112#64) q13 ⋆
      cell64 (outPtr + 120#64) q14 ⋆ R) m := by
    have hA := vkax_sep_weaken_l' (fperm% hmU : (cell64 (outPtr + 16#64) q1 ⋆ _) m) fun _ c =>
      (⟨q1, c⟩ : ∃ v, cell64 (outPtr + 16#64) v _)
    have hB := vkax_sep_weaken_l' (fperm% hA : (cell64 (outPtr + 24#64) q2 ⋆ _) m) fun _ c =>
      (⟨q2, c⟩ : ∃ v, cell64 (outPtr + 24#64) v _)
    have hC := vkax_sep_weaken_l' (fperm% hB : (cell64 (outPtr + 32#64) q3 ⋆ _) m) fun _ c =>
      (⟨q3, c⟩ : ∃ v, cell64 (outPtr + 32#64) v _)
    simp only [VkaxWord64Slots, BitVec.add_assoc]
    rw [show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl,
        show (16#64 : BitVec 64) + (8#64 + 8#64) = 32#64 from rfl]; fperm hC
  have hSidTrunc : BitVec.setWidth 32 sidBv = BitVec.ofNat 32 res.surfId := by
    rw [hMeta.1]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hKindE : (0#32 : BitVec 32) = BitVec.ofNat 32 res.kind := by rw [hMeta.2.1]
  have hR1E : (0 : BitVec 64) = BitVec.ofInt 64 res.r1 := by rw [hMeta.2.2.1]; rfl
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val]; rw [hSidTrunc]
  refine vkax_wp_store32_cell (fperm% hOrigSlots : (cell (t := i32) outPtr w0s ⋆ _) m) fun m1 hm1 =>
    ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outPtr + 4 : BitVec 64) = outPtr + 4#64 from rfl, hKindE]
  refine vkax_wp_store32_cell (fperm% hm1 : (cell (t := i32) (outPtr + 4#64) w1s ⋆
    _) m1) fun m2 hm2 => ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outPtr + 8 : BitVec 64) = outPtr + 8#64 from rfl, hfsE]
  refine vkax_wp_store64_cell (fperm% hm2 : (cell64 (outPtr + 8#64) q0 ⋆ _) m2) fun m3 hm3 => ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outPtr + 40 : BitVec 64) = outPtr + 40#64 from rfl, hu0E]
  refine vkax_wp_store64_cell (fperm% hm3 : (cell64 (outPtr + 40#64) q4 ⋆ _) m3) fun m4 hm4 => ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outPtr + 48 : BitVec 64) = outPtr + 48#64 from rfl, hu1E]
  refine vkax_wp_store64_cell (fperm% hm4 : (cell64 (outPtr + 48#64) q5 ⋆ _) m4) fun m5 hm5 => ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outPtr + 56 : BitVec 64) = outPtr + 56#64 from rfl, hu2E]
  refine vkax_wp_store64_cell (fperm% hm5 : (cell64 (outPtr + 56#64) q6 ⋆ _) m5) fun m6 hm6 => ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outPtr + 64 : BitVec 64) = outPtr + 64#64 from rfl, hv0E]
  refine vkax_wp_store64_cell (fperm% hm6 : (cell64 (outPtr + 64#64) q7 ⋆ _) m6) fun m7 hm7 => ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outPtr + 72 : BitVec 64) = outPtr + 72#64 from rfl, hv1E]
  refine vkax_wp_store64_cell (fperm% hm7 : (cell64 (outPtr + 72#64) q8 ⋆ _) m7) fun m8 hm8 => ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outPtr + 80 : BitVec 64) = outPtr + 80#64 from rfl, hv2E]
  refine vkax_wp_store64_cell (fperm% hm8 : (cell64 (outPtr + 80#64) q9 ⋆ _) m8) fun m9 hm9 => ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outPtr + 88 : BitVec 64) = outPtr + 88#64 from rfl, hw0E]
  refine vkax_wp_store64_cell (fperm% hm9 : (cell64 (outPtr + 88#64) q10 ⋆ _) m9) fun m10 hm10 => ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outPtr + 96 : BitVec 64) = outPtr + 96#64 from rfl, hw1E]
  refine vkax_wp_store64_cell (fperm% hm10 : (cell64 (outPtr + 96#64) q11 ⋆ _) m10) fun m11 hm11 =>
    ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outPtr + 104 : BitVec 64) = outPtr + 104#64 from rfl, hw2E]
  refine vkax_wp_store64_cell (fperm% hm11 : (cell64 (outPtr + 104#64) q12 ⋆ _) m11) fun m12 hm12 =>
    ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outPtr + 112 : BitVec 64) = outPtr + 112#64 from rfl, hR1E]
  refine vkax_wp_store64_cell (fperm% hm12 : (cell64 (outPtr + 112#64) q13 ⋆ _) m12) fun m13 hm13 =>
    ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outPtr + 120 : BitVec 64) = outPtr + 120#64 from rfl,
      show res.r1 = res.r2 by rw [hMeta.2.2.1, hMeta.2.2.2]]
  refine vkax_wp_store64_cell (fperm% hm13 : (cell64 (outPtr + 120#64) q14 ⋆ _) m13) fun m14 hm14 =>
    ?_
  exact hRet m14 (vkax_surfFrameOnly_of_stores hRng (by fperm hm14))

private theorem vkax_wp_pf_fallback {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b c na nb nc : Int} {sid : Nat} {fso w0 w1 w2 : BitVec 64}
    {J2 : Cont [i64, i64, i64, i64, i64, i64]}
    (hGcdAbs : Γ.Has "brep_vkax_gcd_abs" vkaxGcdAbsSpec)
    (hSDiv : Γ.Has "brep_vkax_sdiv_pos" vkaxSDivPosSpec)
    (hRed : vkaxReduceNormal a b c = (na, nb, nc))
    (hna64 : vkabInI64 na) (hnb64 : vkabInI64 nb)
    (hnaF : vkabInFrame na) (hnbF : vkabInFrame nb) (hncF : vkabInFrame nc)
    (hfs1 : fso = 1#64) (hw0E : w0 = BitVec.ofInt 64 na)
    (hw1E : w1 = BitVec.ofInt 64 nb) (hw2E : w2 = BitVec.ofInt 64 nc)
    (hNoPyth :
      let n2 := (na * na + nb * nb + nc * nc).toNat
      let sr := vkaxIsqrt n2
      sr * sr = n2 ∧ sr ≤ vkabFrameScaleMax →
      let si : Int := (sr : Int)
      let pv : Int := if nc < 0 then si - nc else si + nc
      let sp : Int := si * pv
      let gf := Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd
        (Nat.gcd sp.natAbs
          (if nc < 0 then sp - na * na else na * na - sp).natAbs)
          (if nc < 0 then -(na * nb) else na * nb).natAbs) (na * pv).natAbs)
          (na * nb).natAbs) (nb * nb - sp).natAbs)
          (if nc < 0 then -(nb * pv) else nb * pv).natAbs)
          (pv * na).natAbs) (pv * nb).natAbs) (pv * nc).natAbs
      ¬ (1 ≤ sp.natAbs / gf ∧ sp.natAbs / gf ≤ vkabFrameScaleMax))
    (hJ2 :
      let res := vkaxBuildPlaneFrame a b c sid 0 0 0
      fso = BitVec.ofNat 64 res.frameScale ∧
      w0 = BitVec.ofInt 64 res.wx ∧ w1 = BitVec.ofInt 64 res.wy ∧ w2 = BitVec.ofInt 64 res.wz →
      J2 (BitVec.ofInt 64 res.ux, BitVec.ofInt 64 res.uy, BitVec.ofInt 64 res.uz,
          BitVec.ofInt 64 res.vx, BitVec.ofInt 64 res.vy, BitVec.ofInt 64 res.vz, ()) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64, i64]]) (fun _ => Blocks.cons (fun u0p =>
         let ux0 := u0p.fst; let uy0 := u0p.snd.fst; let uz0 := u0p.snd.snd.fst
         Expr.call "brep_vkax_gcd_abs" (as := [i64, i64]) (bs := [i64])
           (Arg.imm 0, Arg.var ux0, ()) fun g1 =>
         Expr.call "brep_vkax_gcd_abs" (as := [i64, i64]) (bs := [i64])
           (Arg.var g1.fst, Arg.var uy0, ()) fun gu =>
         Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun u1p =>
           let ux1 := u1p.fst; let uy1 := u1p.snd.fst
           Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var (BitVec.ofInt 64 nb), Arg.var uz0, ()) } fun m1 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var (BitVec.ofInt 64 nc), Arg.var uy1, ()) } fun m2 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                       args := (Arg.var m1.fst, Arg.var m2.fst, ()) } fun vx0 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var (BitVec.ofInt 64 nc), Arg.var ux1, ()) } fun m3 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var (BitVec.ofInt 64 na), Arg.var uz0, ()) } fun m4 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                       args := (Arg.var m3.fst, Arg.var m4.fst, ()) } fun vy0 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var (BitVec.ofInt 64 na), Arg.var uy1, ()) } fun m5 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var (BitVec.ofInt 64 nb), Arg.var ux1, ()) } fun m6 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                       args := (Arg.var m5.fst, Arg.var m6.fst, ()) } fun vz0 =>
           Expr.call "brep_vkax_gcd_abs" (as := [i64, i64]) (bs := [i64])
             (Arg.imm 0, Arg.var vx0.fst, ()) fun g1 =>
           Expr.call "brep_vkax_gcd_abs" (as := [i64, i64]) (bs := [i64])
             (Arg.var g1.fst, Arg.var vy0.fst, ()) fun g2 =>
           Expr.call "brep_vkax_gcd_abs" (as := [i64, i64]) (bs := [i64])
             (Arg.var g2.fst, Arg.var vz0.fst, ()) fun gv =>
           Expr.group (sig := [[i64, i64, i64]]) (fun _ => Blocks.cons (fun vp =>
             Expr.jump J2 (Arg.var ux1, Arg.var uy1, Arg.var uz0,
               Arg.var vp.fst, Arg.var vp.snd.fst, Arg.var vp.snd.snd.fst,
                 ())) Blocks.nil) fun Jc =>
           Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                       args := (Arg.var gv.fst, Arg.imm 1, ()) } fun c =>
           Expr.jnz (Arg.var c.fst)
             (Expr.call "brep_vkax_sdiv_pos" (as := [i64, i64]) (bs := [i64])
                (Arg.var vx0.fst, Arg.var gv.fst, ()) fun r1 =>
              Expr.call "brep_vkax_sdiv_pos" (as := [i64, i64]) (bs := [i64])
                (Arg.var vy0.fst, Arg.var gv.fst, ()) fun r2 =>
              Expr.call "brep_vkax_sdiv_pos" (as := [i64, i64]) (bs := [i64])
                (Arg.var vz0.fst, Arg.var gv.fst, ()) fun r3 =>
              Expr.jump Jc.fst (Arg.var r1.fst, Arg.var r2.fst, Arg.var r3.fst, ()))
             (Expr.jump Jc.fst (Arg.var vx0.fst, Arg.var vy0.fst, Arg.var vz0.fst, ()))) Blocks.nil)
           fun Jb =>
         Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                     args := (Arg.var gu.fst, Arg.imm 1, ()) } fun c =>
         Expr.jnz (Arg.var c.fst)
           (Expr.call "brep_vkax_sdiv_pos" (as := [i64, i64]) (bs := [i64])
              (Arg.var ux0, Arg.var gu.fst, ()) fun r1 =>
            Expr.call "brep_vkax_sdiv_pos" (as := [i64, i64]) (bs := [i64])
              (Arg.var uy0, Arg.var gu.fst, ()) fun r2 =>
            Expr.jump Jb.fst (Arg.var r1.fst, Arg.var r2.fst, ()))
           (Expr.jump Jb.fst (Arg.var ux0, Arg.var uy0, ()))) Blocks.nil) fun Ja =>
       Expr.group (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
         Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                     args := (Arg.imm 0, Arg.var (BitVec.ofInt 64 nb), ()) } fun p =>
         Expr.jump Ja.fst (Arg.var p.fst, Arg.var (BitVec.ofInt 64 na), Arg.imm 0, ()))
         Blocks.nil) fun Jo =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                   args := (Arg.var (BitVec.ofInt 64 na), Arg.imm 0, ()) } fun c1 =>
       Expr.jnz (Arg.var c1.fst) (Expr.jump Jo.fst PUnit.unit)
         (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                      args := (Arg.var (BitVec.ofInt 64 nb), Arg.imm 0, ()) } fun c2 =>
          Expr.jnz (Arg.var c2.fst) (Expr.jump Jo.fst PUnit.unit)
            (Expr.jump Ja.fst (Arg.imm 1, Arg.imm 0, Arg.imm 0, ())))) m := by
  let res := vkaxBuildPlaneFrame a b c sid 0 0 0
  let u1 := if na ≠ 0 ∨ nb ≠ 0 then (-nb, na, (0 : Int)) else (1, 0, 0)
  let gu := Nat.gcd u1.1.natAbs u1.2.1.natAbs
  let uxf := if 1 < gu then vkaxSDivPos u1.1 gu else u1.1
  let uyf := if 1 < gu then vkaxSDivPos u1.2.1 gu else u1.2.1
  let uzf := u1.2.2
  let v1x := nb * uzf - nc * uyf
  let v1y := nc * uxf - na * uzf
  let v1z := na * uyf - nb * uxf
  let gv := Nat.gcd v1x.natAbs (Nat.gcd v1y.natAbs v1z.natAbs)
  let vxf := if 1 < gv then vkaxSDivPos v1x gv else v1x
  let vyf := if 1 < gv then vkaxSDivPos v1y gv else v1y
  let vzf := if 1 < gv then vkaxSDivPos v1z gv else v1z
  have hResFallback : res =
      { surfId := sid, kind := vkabSurfPlane, frameScale := 1
        cx := 0, cy := 0, cz := 0
        ux := uxf, uy := uyf, uz := uzf, vx := vxf, vy := vyf, vz := vzf
        wx := na, wy := nb, wz := nc, r1 := 0, r2 := 0 } := by
    dsimp only [res, vkaxBuildPlaneFrame]; rw [hRed]; dsimp only
    let n2 := (na * na + nb * nb + nc * nc).toNat
    by_cases hP : vkaxIsqrt n2 * vkaxIsqrt n2 = n2 ∧ vkaxIsqrt n2 ≤ vkabFrameScaleMax
    · rw [vkax_ite_t hP, vkax_ite_f (hNoPyth hP)]
    · rw [vkax_ite_f hP]
  apply wp_join_group (ts := [i64, i64, i64])
    (P := fun (ux0, uy0, uz0, ()) mA => m = mA ∧
      ux0 = BitVec.ofInt 64 u1.1 ∧ uy0 = BitVec.ofInt 64 u1.2.1 ∧ uz0 = BitVec.ofInt 64 u1.2.2)
  · rintro _Ja ⟨ux0, uy0, uz0, ⟨⟩⟩ _ ⟨rfl, rfl, rfl, rfl⟩
    have hu1B : -1024 ≤ u1.1 ∧ u1.1 ≤ 1024 ∧ -1024 ≤ u1.2.1 ∧ u1.2.1 ≤ 1024 ∧ u1.2.2 = 0 := by
      dsimp only [u1]; unfold vkabInFrame vkabFrameScaleMaxI at hnaF hnbF
      by_cases h : na ≠ 0 ∨ nb ≠ 0
      · rw [vkax_ite_t h]; dsimp only; exact ⟨by omega, by omega, by omega, by omega, rfl⟩
      · rw [vkax_ite_f h]; dsimp only; exact ⟨by omega, by omega, by omega, by omega, rfl⟩
    have hu1I1 : (BitVec.ofInt 64 u1.1).toInt = u1.1 :=
      vkax_bv64_ofInt_toInt (by unfold vkabInI64; omega)
    have hu1I2 : (BitVec.ofInt 64 u1.2.1).toInt = u1.2.1 :=
      vkax_bv64_ofInt_toInt (by unfold vkabInI64; omega)
    apply wp_call_of_spec; apply hGcdAbs; dsimp only [vals, Arg.val, vkaxGcdAbsSpec]
    refine ⟨by rw [hu1I1]; omega, by rw [hu1I1]; omega, ?_⟩
    apply wp_call_of_spec; apply hGcdAbs; dsimp only [vals, Arg.val, vkaxGcdAbsSpec]
    refine ⟨by rw [hu1I2]; omega, by rw [hu1I2]; omega, ?_⟩
    have hu1xA : u1.1.natAbs ≤ 1024 := by omega
    have hu1yA : u1.2.1.natAbs ≤ 1024 := by omega
    have hguE : Nat.gcd (BitVec.ofNat 64 (Nat.gcd (0 : BitVec 64).toNat
        (BitVec.ofInt 64 u1.1).toInt.natAbs)).toNat (BitVec.ofInt 64 u1.2.1).toInt.natAbs = gu := by
      rw [hu1I1, hu1I2, show (0 : BitVec 64).toNat = 0 from rfl, Nat.gcd_zero_left,
          vkax_bv64_ofNat_toNat (n := u1.1.natAbs) (by omega)]
    rw [hguE]
    have hguLe : gu ≤ 1024 := vkax_gcd_le_max hu1xA hu1yA
    have hguTN : (BitVec.ofNat 64 gu).toNat = gu := vkax_bv64_ofNat_toNat (by omega)
    apply wp_join_group (ts := [i64, i64])
      (P := fun (ux1, uy1, ()) mB => m = mB ∧ ux1 = BitVec.ofInt 64 uxf ∧ uy1 = BitVec.ofInt 64 uyf)
    · rintro _Jb ⟨ux1, uy1, ⟨⟩⟩ _ ⟨rfl, rfl, rfl⟩
      have hufB : -1024 ≤ uxf ∧ uxf ≤ 1024 ∧ -1024 ≤ uyf ∧ uyf ≤ 1024 := by
        have hd1 : ((u1.1.natAbs / gu : Nat) : Int) ≤ 1024 :=
          Int.ofNat_le.mpr (Nat.le_trans (Nat.div_le_self _ _) hu1xA)
        have hd2 : ((u1.2.1.natAbs / gu : Nat) : Int) ≤ 1024 :=
          Int.ofNat_le.mpr (Nat.le_trans (Nat.div_le_self _ _) hu1yA)
        have hz1 : (0 : Int) ≤ ((u1.1.natAbs / gu : Nat) : Int) := Int.natCast_nonneg _
        have hz2 : (0 : Int) ≤ ((u1.2.1.natAbs / gu : Nat) : Int) := Int.natCast_nonneg _
        dsimp only [uxf, uyf, vkaxSDivPos]
        by_cases hgt : 1 < gu <;> simp only [hgt, ite_true, ite_false]
        · refine ⟨?_, ?_, ?_, ?_⟩
          · by_cases h : u1.1 < 0 <;> simp only [h, ite_true, ite_false] <;> omega
          · by_cases h : u1.1 < 0 <;> simp only [h, ite_true, ite_false] <;> omega
          · by_cases h : u1.2.1 < 0 <;> simp only [h, ite_true, ite_false] <;> omega
          · by_cases h : u1.2.1 < 0 <;> simp only [h, ite_true, ite_false] <;> omega
        · omega
      apply vkax_wp_mul64; apply vkax_wp_mul64; apply vkax_wp_sub64
      apply vkax_wp_mul64; apply vkax_wp_mul64; apply vkax_wp_sub64
      apply vkax_wp_mul64; apply vkax_wp_mul64; apply vkax_wp_sub64
      dsimp only [Arg.val]
      rw [vkax_bv64_ofInt_mul, vkax_bv64_ofInt_mul, vkax_bv64_ofInt_sub,
          vkax_bv64_ofInt_mul, vkax_bv64_ofInt_mul, vkax_bv64_ofInt_sub,
          vkax_bv64_ofInt_mul, vkax_bv64_ofInt_mul, vkax_bv64_ofInt_sub]
      have hv1B : -3000000 ≤ v1x ∧ v1x ≤ 3000000 ∧ -3000000 ≤ v1y ∧ v1y ≤ 3000000 ∧
          -3000000 ≤ v1z ∧ v1z ≤ 3000000 := by
        dsimp only [v1x, v1y, v1z, uzf]; rw [hu1B.2.2.2.2, Int.mul_zero, Int.mul_zero]
        have hm1 := vkax_int_mul_bound (bx := 1024) (by_ := 1024) hncF ⟨hufB.2.2.1, hufB.2.2.2⟩
        have hm2 := vkax_int_mul_bound (bx := 1024) (by_ := 1024) hncF ⟨hufB.1, hufB.2.1⟩
        have hm3 := vkax_int_mul_bound (bx := 1024) (by_ := 1024) hnaF ⟨hufB.2.2.1, hufB.2.2.2⟩
        have hm4 := vkax_int_mul_bound (bx := 1024) (by_ := 1024) hnbF ⟨hufB.1, hufB.2.1⟩
        omega
      have hv1I1 : (BitVec.ofInt 64 v1x).toInt = v1x :=
        vkax_bv64_ofInt_toInt (by unfold vkabInI64; omega)
      have hv1I2 : (BitVec.ofInt 64 v1y).toInt = v1y :=
        vkax_bv64_ofInt_toInt (by unfold vkabInI64; omega)
      have hv1I3 : (BitVec.ofInt 64 v1z).toInt = v1z :=
        vkax_bv64_ofInt_toInt (by unfold vkabInI64; omega)
      apply wp_call_of_spec; apply hGcdAbs; dsimp only [vals, Arg.val, vkaxGcdAbsSpec]
      refine ⟨by rw [hv1I1]; omega, by rw [hv1I1]; omega, ?_⟩
      apply wp_call_of_spec; apply hGcdAbs; dsimp only [vals, Arg.val, vkaxGcdAbsSpec]
      refine ⟨by rw [hv1I2]; omega, by rw [hv1I2]; omega, ?_⟩
      apply wp_call_of_spec; apply hGcdAbs; dsimp only [vals, Arg.val, vkaxGcdAbsSpec]
      refine ⟨by rw [hv1I3]; omega, by rw [hv1I3]; omega, ?_⟩
      have hv1xA : v1x.natAbs ≤ 3000000 := by omega
      have hv1yA : v1y.natAbs ≤ 3000000 := by omega
      have hv1zA : v1z.natAbs ≤ 3000000 := by omega
      have hgv12 : Nat.gcd v1x.natAbs v1y.natAbs ≤ 3000000 := vkax_gcd_le_max hv1xA hv1yA
      have hgvE : Nat.gcd (BitVec.ofNat 64 (Nat.gcd (BitVec.ofNat 64 (Nat.gcd (0 : BitVec 64).toNat
          (BitVec.ofInt 64 v1x).toInt.natAbs)).toNat (BitVec.ofInt 64 v1y).toInt.natAbs)).toNat
          (BitVec.ofInt 64 v1z).toInt.natAbs = gv := by
        rw [hv1I1, hv1I2, hv1I3, show (0 : BitVec 64).toNat = 0 from rfl, Nat.gcd_zero_left,
            vkax_bv64_ofNat_toNat (n := v1x.natAbs) (by omega),
            vkax_bv64_ofNat_toNat (n := Nat.gcd v1x.natAbs v1y.natAbs) (by omega), Nat.gcd_assoc]
      rw [hgvE]
      have hgvLe : gv ≤ 3000000 := vkax_gcd_le_max hv1xA (vkax_gcd_le_max hv1yA hv1zA)
      have hgvTN : (BitVec.ofNat 64 gv).toNat = gv := vkax_bv64_ofNat_toNat (by omega)
      apply wp_join_group (ts := [i64, i64, i64])
        (P := fun (vx1, vy1, vz1, ()) mC => m = mC ∧
          vx1 = BitVec.ofInt 64 vxf ∧ vy1 = BitVec.ofInt 64 vyf ∧ vz1 = BitVec.ofInt 64 vzf)
      · rintro _Jc ⟨vx1, vy1, vz1, ⟨⟩⟩ _ ⟨rfl, rfl, rfl, rfl⟩
        rw [Blocks.get, wp_jump]; dsimp only [vals, Arg.val]
        dsimp only [res] at hResFallback
        have hJ2' := hJ2 (by rw [hResFallback]; exact ⟨hfs1, hw0E, hw1E, hw2E⟩)
        rw [hResFallback] at hJ2'; exact hJ2'
      · intro _Jc _hJc
        apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
        rw [BitVec.ult_eq_decide, hgvTN, show (1 : BitVec 64).toNat = 1 from rfl, wp_jnz]
        refine ⟨fun hGt => ?_, fun hLe => ?_⟩
        · dsimp only [Arg.val] at hGt; rw [decide_eq_true_iff] at hGt
          apply vkax_wp_pf_sdiv_pos hSDiv
            (by change -(2 ^ 62 : Int) ≤ v1x ∧ v1x < 2 ^ 62; omega) (by omega) (by omega)
          apply vkax_wp_pf_sdiv_pos hSDiv
            (by change -(2 ^ 62 : Int) ≤ v1y ∧ v1y < 2 ^ 62; omega) (by omega) (by omega)
          apply vkax_wp_pf_sdiv_pos hSDiv (by omega) (by omega) (by omega)
          rw [wp_jump]; apply _hJc; dsimp only [vals, Arg.val, vxf, vyf, vzf]
          rw [vkax_ite_t hGt, vkax_ite_t hGt, vkax_ite_t hGt]; exact ⟨rfl, rfl, rfl, rfl⟩
        · dsimp only [Arg.val] at hLe; rw [decide_eq_false_iff_not] at hLe
          rw [wp_jump]; apply _hJc; dsimp only [vals, Arg.val, vxf, vyf, vzf]
          rw [vkax_ite_f hLe, vkax_ite_f hLe, vkax_ite_f hLe]; exact ⟨rfl, rfl, rfl, rfl⟩
    · intro _Jb _hJb
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
      rw [BitVec.ult_eq_decide, hguTN, show (1 : BitVec 64).toNat = 1 from rfl, wp_jnz]
      refine ⟨fun hGt => ?_, fun hLe => ?_⟩
      · dsimp only [Arg.val] at hGt; rw [decide_eq_true_iff] at hGt
        apply vkax_wp_pf_sdiv_pos hSDiv (by omega) (by omega) (by omega)
        apply vkax_wp_pf_sdiv_pos hSDiv (by omega) (by omega) (by omega)
        rw [wp_jump]; apply _hJb; dsimp only [vals, Arg.val, uxf, uyf]
        rw [vkax_ite_t hGt, vkax_ite_t hGt]; exact ⟨rfl, rfl, rfl⟩
      · dsimp only [Arg.val] at hLe; rw [decide_eq_false_iff_not] at hLe
        rw [wp_jump]; apply _hJb; dsimp only [vals, Arg.val, uxf, uyf]
        rw [vkax_ite_f hLe, vkax_ite_f hLe]; exact ⟨rfl, rfl, rfl⟩
  · intro _Ja _hJa
    apply wp_join_group (ts := []) (P := fun () mO => m = mO ∧ (na ≠ 0 ∨ nb ≠ 0))
    · rintro _Jo ⟨⟩ _ ⟨rfl, hOr⟩
      apply vkax_wp_sub64; dsimp only [Arg.val]
      rw [wp_jump]; apply _hJa; dsimp only [vals, Arg.val, u1]
      rw [vkax_ite_t hOr, show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl,
          vkax_bv64_ofInt_sub, Int.zero_sub]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · intro _Jo _hJo
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
      refine ⟨fun hNaNz => ?_, fun hNa0 => ?_⟩
      · dsimp only [Arg.val] at hNaNz; rw [decide_eq_true_iff] at hNaNz
        rw [wp_jump]
        exact _hJo () m ⟨rfl, Or.inl fun h =>
          hNaNz (by change BitVec.ofInt 64 na = 0#64; rw [h]; rfl)⟩
      · dsimp only [Arg.val] at hNa0; rw [decide_eq_false_iff_not, Classical.not_not] at hNa0
        have hnaZ : na = 0 := by
          have := congrArg BitVec.toInt hNa0; rw [vkax_bv64_ofInt_toInt hna64] at this; exact this
        apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
        refine ⟨fun hNbNz => ?_, fun hNb0 => ?_⟩
        · dsimp only [Arg.val] at hNbNz; rw [decide_eq_true_iff] at hNbNz
          rw [wp_jump]
          exact _hJo () m ⟨rfl, Or.inr fun h =>
            hNbNz (by change BitVec.ofInt 64 nb = 0#64; rw [h]; rfl)⟩
        · dsimp only [Arg.val] at hNb0; rw [decide_eq_false_iff_not, Classical.not_not] at hNb0
          have hnbZ : nb = 0 := by
            have := congrArg BitVec.toInt hNb0; rw [vkax_bv64_ofInt_toInt hnb64] at this; exact this
          have hNot : ¬ (na ≠ 0 ∨ nb ≠ 0) := by omega
          rw [wp_jump]; apply _hJa; dsimp only [vals, Arg.val, u1]
          rw [vkax_ite_f hNot]; exact ⟨rfl, rfl, rfl, rfl⟩

private def vkaxPfHouseholderExpr (srBv n2Bv naBv nbBv ncBv : BitVec 64)
    (J1 : Cont [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64]) : Expr Val Cont [i64] :=
  let noJump := Expr.jump J1 (Arg.imm 0, Arg.imm 1, Arg.imm 0, Arg.imm 0, Arg.imm 0,
    Arg.imm 0, Arg.imm 0, Arg.imm 0, Arg.var naBv, Arg.var nbBv, Arg.var ncBv, ())
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var srBv, Arg.var srBv, ()) } fun sq =>
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
              args := (Arg.var sq.fst, Arg.var n2Bv, ()) } fun c1 =>
  Expr.jnz (Arg.var c1.fst)
    (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ule i64 Ty.bool rfl,
                 args := (Arg.var srBv, Arg.imm 1024, ()) } fun c2 =>
     Expr.jnz (Arg.var c2.fst)
       (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var srBv, Arg.var ncBv, ()) } fun pv0 =>
        Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pvP =>
          let pvBv := pvP.fst
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var srBv, Arg.var pvBv, ()) } fun sp =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var naBv, Arg.var naBv, ()) } fun a2 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                      args := (Arg.var a2.fst, Arg.var sp.fst, ()) } fun u0x =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var naBv, Arg.var nbBv, ()) } fun u0y =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var naBv, Arg.var pvBv, ()) } fun u0z =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var naBv, Arg.var nbBv, ()) } fun v0x =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var nbBv, Arg.var nbBv, ()) } fun b2 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                      args := (Arg.var b2.fst, Arg.var sp.fst, ()) } fun v0y =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var nbBv, Arg.var pvBv, ()) } fun v0z =>
          Expr.group (sig := [[i64, i64, i64, i64, i64, i64]]) (fun _ => Blocks.cons (fun uP =>
            let uxBv := uP.1; let uyBv := uP.2.1; let uzBv := uP.2.2.1
            let vxBv := uP.2.2.2.1; let vyBv := uP.2.2.2.2.1; let vzBv := uP.2.2.2.2.2.1
            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var pvBv, Arg.var naBv, ()) } fun w0x =>
            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var pvBv, Arg.var nbBv, ()) } fun w0y =>
            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var pvBv, Arg.var ncBv, ()) } fun w0z =>
            Expr.call "brep_vkax_gcd_abs" (as := [i64, i64]) (bs := [i64])
              (Arg.var sp.fst, Arg.var uxBv, ()) fun g1 =>
            Expr.call "brep_vkax_gcd_abs" (as := [i64, i64]) (bs := [i64])
              (Arg.var g1.fst, Arg.var uyBv, ()) fun g2 =>
            Expr.call "brep_vkax_gcd_abs" (as := [i64, i64]) (bs := [i64])
              (Arg.var g2.fst, Arg.var uzBv, ()) fun g3 =>
            Expr.call "brep_vkax_gcd_abs" (as := [i64, i64]) (bs := [i64])
              (Arg.var g3.fst, Arg.var vxBv, ()) fun g4 =>
            Expr.call "brep_vkax_gcd_abs" (as := [i64, i64]) (bs := [i64])
              (Arg.var g4.fst, Arg.var vyBv, ()) fun g5 =>
            Expr.call "brep_vkax_gcd_abs" (as := [i64, i64]) (bs := [i64])
              (Arg.var g5.fst, Arg.var vzBv, ()) fun g6 =>
            Expr.call "brep_vkax_gcd_abs" (as := [i64, i64]) (bs := [i64])
              (Arg.var g6.fst, Arg.var w0x.fst, ()) fun g7 =>
            Expr.call "brep_vkax_gcd_abs" (as := [i64, i64]) (bs := [i64])
              (Arg.var g7.fst, Arg.var w0y.fst, ()) fun g8 =>
            Expr.call "brep_vkax_gcd_abs" (as := [i64, i64]) (bs := [i64])
              (Arg.var g8.fst, Arg.var w0z.fst, ()) fun gf =>
            Expr.let_ { sig := [i64, i64], code := OpCode.udiv 64,
                        args := (Arg.var sp.fst, Arg.var gf.fst, ()) } fun fsc =>
            Expr.group (sig := [[i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64]])
              (fun _ => Blocks.cons (fun p =>
                Expr.jump J1 (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1,
                  Arg.var p.2.2.2.1, Arg.var p.2.2.2.2.1, Arg.var p.2.2.2.2.2.1,
                  Arg.var p.2.2.2.2.2.2.1, Arg.var p.2.2.2.2.2.2.2.1,
                  Arg.var p.2.2.2.2.2.2.2.2.1, Arg.var p.2.2.2.2.2.2.2.2.2.1,
                  Arg.var p.2.2.2.2.2.2.2.2.2.2.1, ())) Blocks.nil) fun Jfs =>
            let noFs := Expr.jump Jfs.fst (Arg.imm 0, Arg.imm 1, Arg.imm 0, Arg.imm 0,
              Arg.imm 0, Arg.imm 0, Arg.imm 0, Arg.imm 0,
              Arg.var naBv, Arg.var nbBv, Arg.var ncBv, ())
            Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                        args := (Arg.var fsc.fst, Arg.imm 1, ()) } fun cf1 =>
            Expr.jnz (Arg.var cf1.fst)
              (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ule i64 Ty.bool rfl,
                           args := (Arg.var fsc.fst, Arg.imm 1024, ()) } fun cf2 =>
               Expr.jnz (Arg.var cf2.fst)
                 (Expr.call "brep_vkax_sdiv_pos" (as := [i64, i64]) (bs := [i64])
                    (Arg.var uxBv, Arg.var gf.fst, ()) fun r1 =>
                  Expr.call "brep_vkax_sdiv_pos" (as := [i64, i64]) (bs := [i64])
                    (Arg.var uyBv, Arg.var gf.fst, ()) fun r2 =>
                  Expr.call "brep_vkax_sdiv_pos" (as := [i64, i64]) (bs := [i64])
                    (Arg.var uzBv, Arg.var gf.fst, ()) fun r3 =>
                  Expr.call "brep_vkax_sdiv_pos" (as := [i64, i64]) (bs := [i64])
                    (Arg.var vxBv, Arg.var gf.fst, ()) fun r4 =>
                  Expr.call "brep_vkax_sdiv_pos" (as := [i64, i64]) (bs := [i64])
                    (Arg.var vyBv, Arg.var gf.fst, ()) fun r5 =>
                  Expr.call "brep_vkax_sdiv_pos" (as := [i64, i64]) (bs := [i64])
                    (Arg.var vzBv, Arg.var gf.fst, ()) fun r6 =>
                  Expr.call "brep_vkax_sdiv_pos" (as := [i64, i64]) (bs := [i64])
                    (Arg.var w0x.fst, Arg.var gf.fst, ()) fun r7 =>
                  Expr.call "brep_vkax_sdiv_pos" (as := [i64, i64]) (bs := [i64])
                    (Arg.var w0y.fst, Arg.var gf.fst, ()) fun r8 =>
                  Expr.call "brep_vkax_sdiv_pos" (as := [i64, i64]) (bs := [i64])
                    (Arg.var w0z.fst, Arg.var gf.fst, ()) fun r9 =>
                  Expr.jump Jfs.fst (Arg.imm 1, Arg.var fsc.fst, Arg.var r1.fst,
                    Arg.var r2.fst, Arg.var r3.fst, Arg.var r4.fst, Arg.var r5.fst,
                    Arg.var r6.fst, Arg.var r7.fst, Arg.var r8.fst, Arg.var r9.fst, ()))
                 noFs)
              noFs) Blocks.nil) fun Ju =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool rfl,
                      args := (Arg.var ncBv, Arg.imm 0, ()) } fun cu =>
          Expr.jnz (Arg.var cu.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var naBv, Arg.var naBv, ()) } fun t1 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                         args := (Arg.var sp.fst, Arg.var t1.fst, ()) } fun ux' =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var naBv, Arg.var nbBv, ()) } fun t2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                         args := (Arg.imm 0, Arg.var t2.fst, ()) } fun uy' =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var naBv, Arg.var pvBv, ()) } fun uz' =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var naBv, Arg.var nbBv, ()) } fun vx' =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var nbBv, Arg.var nbBv, ()) } fun t3 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                         args := (Arg.var t3.fst, Arg.var sp.fst, ()) } fun vy' =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var nbBv, Arg.var pvBv, ()) } fun t4 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                         args := (Arg.imm 0, Arg.var t4.fst, ()) } fun vz' =>
             Expr.jump Ju.fst (Arg.var ux'.fst, Arg.var uy'.fst, Arg.var uz'.fst,
               Arg.var vx'.fst, Arg.var vy'.fst, Arg.var vz'.fst, ()))
            (Expr.jump Ju.fst (Arg.var u0x.fst, Arg.var u0y.fst, Arg.var u0z.fst,
              Arg.var v0x.fst, Arg.var v0y.fst, Arg.var v0z.fst, ()))) Blocks.nil) fun Jp =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool rfl,
                    args := (Arg.var ncBv, Arg.imm 0, ()) } fun cp =>
        Expr.jnz (Arg.var cp.fst)
          (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                       args := (Arg.var srBv, Arg.var ncBv, ()) } fun pv1 =>
           Expr.jump Jp.fst (Arg.var pv1.fst, ()))
          (Expr.jump Jp.fst (Arg.var pv0.fst, ())))
       noJump)
    noJump

private theorem vkax_wp_pf_householder {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b c na nb nc : Int} {sid g n2 sr : Nat}
    {J1 : Cont [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64]}
    (hGcdAbs : Γ.Has "brep_vkax_gcd_abs" vkaxGcdAbsSpec)
    (hSDiv : Γ.Has "brep_vkax_sdiv_pos" vkaxSDivPosSpec)
    (hRed : vkaxReduceNormal a b c = (na, nb, nc))
    (hgPos : 0 < g) (hgEq : g = Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs))
    (hnaEq : na = vkaxSDivPos a g) (hnbEq : nb = vkaxSDivPos b g) (hncEq : nc = vkaxSDivPos c g)
    (hNz : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (hnc64 : vkabInI64 nc)
    (hnaF : vkabInFrame na) (hnbF : vkabInFrame nb) (hncF : vkabInFrame nc)
    (hn2Eq : n2 = (na * na + nb * nb + nc * nc).toNat) (hn2Lt : n2 < 2 ^ 32)
    (hsrEq : sr = vkaxIsqrt n2)
    (hJ1 : ∀ (ook fso u0 u1 u2 v0 v1 v2 w0 w1 w2 : BitVec 64),
      let res := vkaxBuildPlaneFrame a b c sid 0 0 0
      ((ook = 1#64 ∧ fso = BitVec.ofNat 64 res.frameScale ∧
        u0 = BitVec.ofInt 64 res.ux ∧ u1 = BitVec.ofInt 64 res.uy ∧ u2 = BitVec.ofInt 64 res.uz ∧
        v0 = BitVec.ofInt 64 res.vx ∧ v1 = BitVec.ofInt 64 res.vy ∧ v2 = BitVec.ofInt 64 res.vz ∧
        w0 = BitVec.ofInt 64 res.wx ∧ w1 = BitVec.ofInt 64 res.wy ∧ w2 = BitVec.ofInt 64 res.wz) ∨
       (ook = 0#64 ∧ fso = 1#64 ∧ w0 = BitVec.ofInt 64 na ∧ w1 = BitVec.ofInt 64 nb ∧
        w2 = BitVec.ofInt 64 nc ∧
        (sr * sr = n2 ∧ sr ≤ vkabFrameScaleMax →
          let si : Int := (sr : Int)
          let pv : Int := if nc < 0 then si - nc else si + nc
          let sp : Int := si * pv
          let gf := Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd
            (Nat.gcd sp.natAbs
              (if nc < 0 then sp - na * na else na * na - sp).natAbs)
              (if nc < 0 then -(na * nb) else na * nb).natAbs) (na * pv).natAbs)
              (na * nb).natAbs) (nb * nb - sp).natAbs)
              (if nc < 0 then -(nb * pv) else nb * pv).natAbs)
              (pv * na).natAbs) (pv * nb).natAbs) (pv * nc).natAbs
          ¬ (1 ≤ sp.natAbs / gf ∧ sp.natAbs / gf ≤ vkabFrameScaleMax)))) →
      J1 (ook, fso, u0, u1, u2, v0, v1, v2, w0, w1, w2, ()) m) :
    wp Γ Q X (vkaxPfHouseholderExpr (BitVec.ofNat 64 sr) (BitVec.ofNat 64 n2)
      (BitVec.ofInt 64 na) (BitVec.ofInt 64 nb) (BitVec.ofInt 64 nc) J1) m := by
  dsimp only [vkaxPfHouseholderExpr]
  let res := vkaxBuildPlaneFrame a b c sid 0 0 0
  have hna2 := vkax_int_mul_bound (bx := 1024) (by_ := 1024) hnaF hnaF
  have hnb2 := vkax_int_mul_bound (bx := 1024) (by_ := 1024) hnbF hnbF
  have hsrLt : sr < 2 ^ 16 := by
    have hSqLe : sr * sr ≤ n2 := hsrEq ▸ (vkax_isqrt_spec hn2Lt).1
    apply Classical.byContradiction; intro hGe
    have hBig : 2 ^ 16 * 2 ^ 16 ≤ sr * sr := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hsrTN : (BitVec.ofNat 64 sr).toNat = sr := vkax_bv64_ofNat_toNat (by omega)
  have hsrSqLt : sr * sr < 2 ^ 64 := by
    have := Nat.mul_le_mul (Nat.le_of_lt hsrLt) (Nat.le_of_lt hsrLt); omega
  have hsrSq : BitVec.ofNat 64 sr * BitVec.ofNat 64 sr = BitVec.ofNat 64 (sr * sr) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, hsrTN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsrSqLt]
  apply vkax_wp_mul64; apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [hsrSq, wp_jnz]; refine ⟨fun hEqSq => ?_, fun hNeSq => ?_⟩
  · dsimp only [Arg.val] at hEqSq; rw [decide_eq_true_iff] at hEqSq
    have hSq : sr * sr = n2 := by
      have := congrArg BitVec.toNat hEqSq
      rw [vkax_bv64_ofNat_toNat hsrSqLt, vkax_bv64_ofNat_toNat (by omega)] at this; exact this
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [BitVec.ule_eq_decide, hsrTN, show (1024 : BitVec 64).toNat = 1024 from rfl, wp_jnz]
    refine ⟨fun hSrLe => ?_, fun hSrGt => ?_⟩
    · dsimp only [Arg.val] at hSrLe; rw [decide_eq_true_iff] at hSrLe
      have hPy : sr * sr = n2 ∧ sr ≤ vkabFrameScaleMax := ⟨hSq, by unfold vkabFrameScaleMax; omega⟩
      have hsrPos : 1 ≤ sr := by
        have hn2Pos : 0 < n2 := by
          rw [hn2Eq]
          have hnaNz : na ≠ 0 ∨ nb ≠ 0 ∨ nc ≠ 0 := by
            by_cases h1 : na = 0
            · by_cases h2 : nb = 0
              · by_cases h3 : nc = 0
                · have hd : ∀ (x : Int), vkaxSDivPos x g = 0 → g ∣ x.natAbs → x = 0 :=
                    fun x hx hdv => by
                      unfold vkaxSDivPos at hx; obtain ⟨k, hk⟩ := hdv
                      rw [hk, Nat.mul_div_cancel_left k hgPos] at hx
                      have hk0 : k = 0 := by
                        by_cases hneg : x < 0 <;> simp only [hneg, ite_true,
                          ite_false] at hx <;> omega
                      rw [hk0, Nat.mul_zero] at hk; omega
                  have da : g ∣ a.natAbs := hgEq ▸ Nat.gcd_dvd_left _ _
                  have db : g ∣ b.natAbs :=
                    hgEq ▸ Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
                  have dc : g ∣ c.natAbs :=
                    hgEq ▸ Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
                  exfalso; rcases hNz with h | h | h
                  · exact h (hd a (hnaEq ▸ h1) da)
                  · exact h (hd b (hnbEq ▸ h2) db)
                  · exact h (hd c (hncEq ▸ h3) dc)
                · exact Or.inr (Or.inr h3)
              · exact Or.inr (Or.inl h2)
            · exact Or.inl h1
          have ha0 := vkax_int_sq_nonneg na; have hb0 := vkax_int_sq_nonneg nb
          have hc0 := vkax_int_sq_nonneg nc
          rcases hnaNz with h | h | h
          · have := vkax_int_sq_pos h; omega
          · have := vkax_int_sq_pos h; omega
          · have := vkax_int_sq_pos h; omega
        apply Classical.byContradiction; intro h0; have : sr = 0 := by omega
        rw [this] at hSq; omega
      let si : Int := (sr : Int)
      let pv : Int := if nc < 0 then si - nc else si + nc
      let sp : Int := si * pv
      have hsiEq : BitVec.ofNat 64 sr = BitVec.ofInt 64 si := (vkax_bv64_ofInt_ofNat sr).symm
      have hncLeSr : -si ≤ nc ∧ nc ≤ si := by
        have hle1 : nc * nc ≤ (n2 : Int) := by
          rw [hn2Eq]; have ha0 := vkax_int_sq_nonneg na; have hb0 := vkax_int_sq_nonneg nb
          have hc0 := vkax_int_sq_nonneg nc; omega
        have hle2 : nc.natAbs * nc.natAbs ≤ sr * sr := by
          have h1 : ((nc.natAbs * nc.natAbs : Nat) : Int) = nc * nc := by
            rw [Int.natCast_mul]; exact Int.natAbs_mul_self
          have h2 : ((sr * sr : Nat) : Int) = (n2 : Int) := by rw [hSq]
          omega
        have hle3 : nc.natAbs ≤ sr := by
          apply Classical.byContradiction; intro hGt
          have hGt' : sr < nc.natAbs := Nat.lt_of_not_ge hGt
          have hMul := Nat.mul_lt_mul_of_lt_of_le hGt' (Nat.le_of_lt hGt') (by omega)
          omega
        have hle4 : (nc.natAbs : Int) ≤ si := Int.ofNat_le.mpr hle3
        omega
      have hpvB : 1 ≤ pv ∧ pv ≤ 2048 := by dsimp only [pv, si]; split <;> omega
      have hspB : 1 ≤ sp ∧ sp ≤ 2097152 := by
        have h1 := vkax_int_mul_bound (bx := 1024) (by_ := 2048) (x := si) (y := pv)
          (by dsimp only [si]; omega) (by omega)
        have h2 : 1 ≤ si * pv := Int.mul_pos (by dsimp only [si]; omega) (by omega)
        exact ⟨h2, by omega⟩
      apply vkax_wp_add64; dsimp only [Arg.val]
      apply wp_join_group (ts := [i64]) (P := fun (pvBv, ()) mP =>
        m = mP ∧ pvBv = BitVec.ofInt 64 pv)
      · rintro _Jp ⟨pvBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
        apply vkax_wp_mul64
        apply vkax_wp_mul64; apply vkax_wp_sub64
        apply vkax_wp_mul64; apply vkax_wp_mul64
        apply vkax_wp_mul64; apply vkax_wp_mul64; apply vkax_wp_sub64; apply vkax_wp_mul64
        dsimp only [Arg.val]
        have hspEq : BitVec.ofNat 64 sr * BitVec.ofInt 64 pv = BitVec.ofInt 64 sp := by
          rw [hsiEq, vkax_bv64_ofInt_mul]
        rw [hspEq]
        let u0x := if nc < 0 then sp - na * na else na * na - sp
        let u0y := if nc < 0 then -(na * nb) else na * nb
        let u0z := na * pv
        let v0x := na * nb
        let v0y := nb * nb - sp
        let v0z := if nc < 0 then -(nb * pv) else nb * pv
        let w0x := pv * na; let w0y := pv * nb; let w0z := pv * nc
        apply wp_join_group (ts := [i64, i64, i64, i64, i64, i64])
          (P := fun (uxBv, uyBv, uzBv, vxBv, vyBv, vzBv, ()) mU => m = mU ∧
            uxBv = BitVec.ofInt 64 u0x ∧ uyBv = BitVec.ofInt 64 u0y ∧ uzBv = BitVec.ofInt 64 u0z ∧
            vxBv = BitVec.ofInt 64 v0x ∧ vyBv = BitVec.ofInt 64 v0y ∧ vzBv = BitVec.ofInt 64 v0z)
        · rintro _Ju ⟨uxBv, uyBv, uzBv, vxBv, vyBv, vzBv, ⟨⟩⟩ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          apply vkax_wp_mul64; apply vkax_wp_mul64; apply vkax_wp_mul64; dsimp only [Arg.val]
          rw [vkax_bv64_ofInt_mul, vkax_bv64_ofInt_mul, vkax_bv64_ofInt_mul]
          have hspN : BitVec.ofInt 64 sp = BitVec.ofNat 64 sp.natAbs := by
            rw [← vkax_bv64_ofInt_ofNat]; exact congrArg (BitVec.ofInt 64) (by omega)
          have hpvSym : -(2048 : Int) ≤ pv ∧ pv ≤ 2048 := ⟨by omega, hpvB.2⟩
          have hab := vkax_int_mul_bound (bx := 1024) (by_ := 1024) hnaF hnbF
          have hap := vkax_int_mul_bound (bx := 1024) (by_ := 2048) hnaF hpvSym
          have hbp := vkax_int_mul_bound (bx := 1024) (by_ := 2048) hnbF hpvSym
          have hpa := vkax_int_mul_bound (bx := 2048) (by_ := 1024) hpvSym hnaF
          have hpb := vkax_int_mul_bound (bx := 2048) (by_ := 1024) hpvSym hnbF
          have hpc := vkax_int_mul_bound (bx := 2048) (by_ := 1024) hpvSym hncF
          have hb1 : -(2 ^ 62 : Int) ≤ u0x ∧ u0x < 2 ^ 62 := by dsimp only [u0x]; split <;> omega
          have hb2 : -(2 ^ 62 : Int) ≤ u0y ∧ u0y < 2 ^ 62 := by dsimp only [u0y]; split <;> omega
          have hb3 : -(2 ^ 62 : Int) ≤ u0z ∧ u0z < 2 ^ 62 := by dsimp only [u0z]; omega
          have hb4 : -(2 ^ 62 : Int) ≤ v0x ∧ v0x < 2 ^ 62 := by dsimp only [v0x]; omega
          have hb5 : -(2 ^ 62 : Int) ≤ v0y ∧ v0y < 2 ^ 62 := by dsimp only [v0y]; omega
          have hb6 : -(2 ^ 62 : Int) ≤ v0z ∧ v0z < 2 ^ 62 := by dsimp only [v0z]; split <;> omega
          have hb7 : -(2 ^ 62 : Int) ≤ w0x ∧ w0x < 2 ^ 62 := by dsimp only [w0x]; omega
          have hb8 : -(2 ^ 62 : Int) ≤ w0y ∧ w0y < 2 ^ 62 := by dsimp only [w0y]; omega
          have hb9 : -(2 ^ 62 : Int) ≤ w0z ∧ w0z < 2 ^ 62 := by dsimp only [w0z]; omega
          have hspNatPos : 0 < sp.natAbs := by omega
          have hspNatLe : sp.natAbs ≤ 2097152 := by omega
          have hgStep : ∀ (x y : Nat), 0 < x → x ≤ 2097152 →
              0 < Nat.gcd x y ∧ Nat.gcd x y ≤ 2097152 := fun x y hx hle =>
            ⟨Nat.gcd_pos_of_pos_left y hx, Nat.le_trans (Nat.gcd_le_left y hx) hle⟩
          have h0 := hgStep sp.natAbs u0x.natAbs hspNatPos hspNatLe
          have h1 := hgStep _ u0y.natAbs h0.1 h0.2
          have h2 := hgStep _ u0z.natAbs h1.1 h1.2
          have h3 := hgStep _ v0x.natAbs h2.1 h2.2
          have h4 := hgStep _ v0y.natAbs h3.1 h3.2
          have h5 := hgStep _ v0z.natAbs h4.1 h4.2
          have h6 := hgStep _ w0x.natAbs h5.1 h5.2
          have h7 := hgStep _ w0y.natAbs h6.1 h6.2
          have hgfB := hgStep _ w0z.natAbs h7.1 h7.2
          let gf := Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd
            (Nat.gcd sp.natAbs u0x.natAbs) u0y.natAbs) u0z.natAbs) v0x.natAbs) v0y.natAbs)
            v0z.natAbs) w0x.natAbs) w0y.natAbs) w0z.natAbs
          rw [hspN]
          apply vkax_wp_pf_gcd_abs hGcdAbs (by omega) hb1
          apply vkax_wp_pf_gcd_abs hGcdAbs (by omega) hb2
          apply vkax_wp_pf_gcd_abs hGcdAbs (by omega) hb3
          apply vkax_wp_pf_gcd_abs hGcdAbs (by omega) hb4
          apply vkax_wp_pf_gcd_abs hGcdAbs (by omega) hb5
          apply vkax_wp_pf_gcd_abs hGcdAbs (by omega) hb6
          apply vkax_wp_pf_gcd_abs hGcdAbs (by omega) hb7
          apply vkax_wp_pf_gcd_abs hGcdAbs (by omega) hb8
          apply vkax_wp_pf_gcd_abs hGcdAbs (by omega) hb9
          have hgfTN : (BitVec.ofNat 64 gf).toNat = gf := vkax_bv64_ofNat_toNat (by omega)
          apply vkax_wp_udiv64 (by
            dsimp only [Arg.val]; intro h; have := congrArg BitVec.toNat h
            rw [hgfTN, show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega)
          dsimp only [Arg.val]
          have hFsEq : BitVec.ofNat 64 sp.natAbs / BitVec.ofNat 64 gf =
              BitVec.ofNat 64 (sp.natAbs / gf) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_udiv, vkax_bv64_ofNat_toNat (by omega), hgfTN,
                vkax_bv64_ofNat_toNat (by have := Nat.div_le_self sp.natAbs gf; omega)]
          rw [hFsEq]
          have hFsTN : (BitVec.ofNat 64 (sp.natAbs / gf)).toNat = sp.natAbs / gf :=
            vkax_bv64_ofNat_toNat (by have := Nat.div_le_self sp.natAbs gf; omega)
          apply wp_join_group (ts := [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64])
            (P := fun (ook, fso, u0, u1, u2, v0, v1, v2, w0, w1, w2, ()) mFs => m = mFs ∧
              ((ook = 1#64 ∧ fso = BitVec.ofNat 64 res.frameScale ∧
                u0 = BitVec.ofInt 64 res.ux ∧ u1 = BitVec.ofInt 64 res.uy ∧
                u2 = BitVec.ofInt 64 res.uz ∧ v0 = BitVec.ofInt 64 res.vx ∧
                v1 = BitVec.ofInt 64 res.vy ∧ v2 = BitVec.ofInt 64 res.vz ∧
                w0 = BitVec.ofInt 64 res.wx ∧ w1 = BitVec.ofInt 64 res.wy ∧
                w2 = BitVec.ofInt 64 res.wz) ∨
               (ook = 0#64 ∧ fso = 1#64 ∧ w0 = BitVec.ofInt 64 na ∧ w1 = BitVec.ofInt 64 nb ∧
                w2 = BitVec.ofInt 64 nc ∧
                ¬ (1 ≤ sp.natAbs / gf ∧ sp.natAbs / gf ≤ vkabFrameScaleMax))))
          · rintro _Jfs ⟨ook, fso, u0, u1, u2, v0, v1, v2, w0, w1, w2, ⟨⟩⟩ _ ⟨rfl, hStFs⟩
            rw [Blocks.get, wp_jump]; dsimp only [vals, Arg.val]; apply hJ1
            rcases hStFs with h1 | ⟨h0, hfs, hw0, hw1, hw2, hNoFs⟩
            · exact Or.inl h1
            · exact Or.inr ⟨h0, hfs, hw0, hw1, hw2, fun _ => hNoFs⟩
          · intro _Jfs _hJfs
            apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
            rw [BitVec.ule_eq_decide, hFsTN, show (1 : BitVec 64).toNat = 1 from rfl, wp_jnz]
            refine ⟨fun hFsGe1 => ?_, fun hFsLt1 => ?_⟩
            · dsimp only [Arg.val] at hFsGe1; rw [decide_eq_true_iff] at hFsGe1
              apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
              rw [BitVec.ule_eq_decide, hFsTN, show (1024 : BitVec 64).toNat = 1024 from rfl,
                wp_jnz]
              refine ⟨fun hFsLe => ?_, fun hFsGt => ?_⟩
              · dsimp only [Arg.val] at hFsLe; rw [decide_eq_true_iff] at hFsLe
                have hFsOk : 1 ≤ sp.natAbs / gf ∧ sp.natAbs / gf ≤ vkabFrameScaleMax := by
                  unfold vkabFrameScaleMax; omega
                apply vkax_wp_pf_sdiv_pos hSDiv hb1 hgfB.1 (by omega)
                apply vkax_wp_pf_sdiv_pos hSDiv hb2 hgfB.1 (by omega)
                apply vkax_wp_pf_sdiv_pos hSDiv hb3 hgfB.1 (by omega)
                apply vkax_wp_pf_sdiv_pos hSDiv hb4 hgfB.1 (by omega)
                apply vkax_wp_pf_sdiv_pos hSDiv hb5 hgfB.1 (by omega)
                apply vkax_wp_pf_sdiv_pos hSDiv hb6 hgfB.1 (by omega)
                apply vkax_wp_pf_sdiv_pos hSDiv hb7 hgfB.1 (by omega)
                apply vkax_wp_pf_sdiv_pos hSDiv hb8 hgfB.1 (by omega)
                apply vkax_wp_pf_sdiv_pos hSDiv hb9 hgfB.1 (by omega)
                rw [wp_jump]; apply _hJfs; dsimp only [vals, Arg.val]
                refine ⟨rfl, Or.inl ?_⟩
                have hResPyth : res =
                    { surfId := sid, kind := vkabSurfPlane, frameScale := sp.natAbs / gf
                      cx := 0, cy := 0, cz := 0
                      ux := vkaxSDivPos u0x gf, uy := vkaxSDivPos u0y gf, uz := vkaxSDivPos u0z gf
                      vx := vkaxSDivPos v0x gf, vy := vkaxSDivPos v0y gf, vz := vkaxSDivPos v0z gf
                      wx := vkaxSDivPos w0x gf, wy := vkaxSDivPos w0y gf, wz := vkaxSDivPos w0z gf
                      r1 := 0, r2 := 0 } := by
                  dsimp only [res, vkaxBuildPlaneFrame]; rw [hRed]; dsimp only
                  rw [← hn2Eq, ← hsrEq, vkax_ite_t hPy, vkax_ite_t hFsOk]
                rw [hResPyth]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              · dsimp only [Arg.val] at hFsGt; rw [decide_eq_false_iff_not] at hFsGt
                rw [wp_jump]; apply _hJfs; dsimp only [vals, Arg.val]
                exact ⟨rfl, Or.inr ⟨rfl, rfl, rfl, rfl, rfl,
                  fun h => by unfold vkabFrameScaleMax at h; omega⟩⟩
            · dsimp only [Arg.val] at hFsLt1; rw [decide_eq_false_iff_not] at hFsLt1
              rw [wp_jump]; apply _hJfs; dsimp only [vals, Arg.val]
              exact ⟨rfl, Or.inr ⟨rfl, rfl, rfl, rfl, rfl, fun h => by omega⟩⟩
        · intro _Ju _hJu
          apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
          rw [show (0 : BitVec 64) = 0#64 from rfl, vkax_bv64_ofInt_slt0 hnc64, wp_jnz]
          refine ⟨fun hNcNeg => ?_, fun hNcPos => ?_⟩
          · dsimp only [Arg.val] at hNcNeg; rw [decide_eq_true_iff] at hNcNeg
            apply vkax_wp_mul64; apply vkax_wp_sub64
            apply vkax_wp_mul64; apply vkax_wp_sub64
            apply vkax_wp_mul64; apply vkax_wp_mul64
            apply vkax_wp_mul64; apply vkax_wp_sub64
            apply vkax_wp_mul64; apply vkax_wp_sub64
            dsimp only [Arg.val]
            rw [wp_jump]; apply _hJu; dsimp only [vals, Arg.val, u0x, u0y, u0z, v0x, v0y, v0z]
            rw [vkax_ite_t hNcNeg, vkax_ite_t hNcNeg, vkax_ite_t hNcNeg,
                show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl,
                vkax_bv64_ofInt_mul, vkax_bv64_ofInt_mul, vkax_bv64_ofInt_mul,
                vkax_bv64_ofInt_mul, vkax_bv64_ofInt_mul,
                vkax_bv64_ofInt_sub, vkax_bv64_ofInt_sub, vkax_bv64_ofInt_sub,
                vkax_bv64_ofInt_sub, Int.zero_sub, Int.zero_sub]
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · dsimp only [Arg.val] at hNcPos; rw [decide_eq_false_iff_not] at hNcPos
            rw [wp_jump]; apply _hJu; dsimp only [vals, Arg.val, u0x, u0y, u0z, v0x, v0y, v0z]
            rw [vkax_ite_f hNcPos, vkax_ite_f hNcPos, vkax_ite_f hNcPos,
                vkax_bv64_ofInt_mul, vkax_bv64_ofInt_mul, vkax_bv64_ofInt_mul,
                vkax_bv64_ofInt_mul, vkax_bv64_ofInt_mul,
                vkax_bv64_ofInt_sub, vkax_bv64_ofInt_sub]
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · intro _Jp _hJp
        apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
        rw [show (0 : BitVec 64) = 0#64 from rfl, vkax_bv64_ofInt_slt0 hnc64, wp_jnz]
        refine ⟨fun hNcNeg => ?_, fun hNcPos => ?_⟩
        · dsimp only [Arg.val] at hNcNeg; rw [decide_eq_true_iff] at hNcNeg
          apply vkax_wp_sub64; dsimp only [Arg.val]
          rw [wp_jump]; apply _hJp; dsimp only [vals, Arg.val, pv]; rw [vkax_ite_t hNcNeg]
          rw [hsiEq, vkax_bv64_ofInt_sub]; exact ⟨rfl, rfl⟩
        · dsimp only [Arg.val] at hNcPos; rw [decide_eq_false_iff_not] at hNcPos
          rw [wp_jump]; apply _hJp; dsimp only [vals, Arg.val, pv]; rw [vkax_ite_f hNcPos]
          rw [hsiEq, vkax_bv64_ofInt_add]; exact ⟨rfl, rfl⟩
    · dsimp only [Arg.val] at hSrGt; rw [decide_eq_false_iff_not] at hSrGt
      rw [wp_jump]; dsimp only [vals, Arg.val]; apply hJ1
      exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, fun hP => by unfold vkabFrameScaleMax at hP; omega⟩
  · dsimp only [Arg.val] at hNeSq; rw [decide_eq_false_iff_not] at hNeSq
    rw [wp_jump]; dsimp only [vals, Arg.val]; apply hJ1
    exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, fun hP => absurd (by rw [hP.1]) hNeSq⟩

/-- 13. `brep_vkax_build_plane_frame`: exact right-handed plane frame builder WP proof. -/
public theorem vkax_build_plane_frame_wp (Γ : Env)
    (hGcdAbs : Γ.Has "brep_vkax_gcd_abs" vkaxGcdAbsSpec)
    (hSDiv : Γ.Has "brep_vkax_sdiv_pos" vkaxSDivPosSpec)
    (hIsqrt : Γ.Has "brep_vkax_isqrt_u64" vkaxIsqrtU64Spec) :
    ∀ xs m Q X, vkaxBuildPlaneFrameSpec xs m Q X →
      Func.wp Γ brep_vkax_build_plane_frame.body xs m Q X := by
  dsimp only [brep_vkax_build_plane_frame]
  intro ⟨aBv, bBv, cBv, sidBv, outPtr, ⟨⟩⟩ m Q X hPre
  dsimp only [vkaxBuildPlaneFrameSpec] at hPre
  rcases hPre with ⟨R, hSid32, hMem, hPost⟩
  let a := aBv.toInt; let b := bBv.toInt; let c := cBv.toInt; let sid := sidBv.toNat
  have haEq : aBv = BitVec.ofInt 64 a := (BitVec.ofInt_toInt (x := aBv)).symm
  have hbEq : bBv = BitVec.ofInt 64 b := (BitVec.ofInt_toInt (x := bBv)).symm
  have hcEq : cBv = BitVec.ofInt 64 c := (BitVec.ofInt_toInt (x := cBv)).symm
  have ha64 : vkabInI64 a := ⟨BitVec.le_toInt (x := aBv), BitVec.toInt_lt (x := aBv)⟩
  have hb64 : vkabInI64 b := ⟨BitVec.le_toInt (x := bBv), BitVec.toInt_lt (x := bBv)⟩
  have hc64 : vkabInI64 c := ⟨BitVec.le_toInt (x := cBv), BitVec.toInt_lt (x := cBv)⟩
  let rn := vkaxReduceNormal a b c
  let ok : Prop :=
    -bsp3dCoordBound ≤ a ∧ a ≤ bsp3dCoordBound ∧
    -bsp3dCoordBound ≤ b ∧ b ≤ bsp3dCoordBound ∧
    -bsp3dCoordBound ≤ c ∧ c ≤ bsp3dCoordBound ∧
    (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ vkabInFrame rn.1 ∧ vkabInFrame rn.2.1 ∧ vkabInFrame rn.2.2
  have hHold : VkaxHoldPost (∀ rc m',
      (rc = 1#64 ↔ ok) →
      (rc = 1#64 → (VkaxSurfFrameOnlyAt outPtr (vkaxBuildPlaneFrame a b c sid 0 0 0) ⋆ R) m') →
      (rc ≠ 1#64 → (VkaxSurfSlot outPtr ⋆ R) m') → Q (rc, ()) m') := ⟨hPost⟩
  have hFail3 : ¬ ok → Q (3#64, ()) m := fun hN =>
    hHold.val 3#64 m ⟨fun h => absurd h (by decide), fun h => absurd h hN⟩
      (fun h => absurd h (by decide)) (fun _ => hMem)
  unfold Func.wp brep_vkax_build_plane_frame_body
  rw [haEq, hbEq, hcEq]
  refine vkax_wp_pf_shift_chk (B := 262144) ha64 (by decide)
    (fun hN => hFail3 fun h => hN ⟨h.1, h.2.1⟩) fun haB => ?_
  refine vkax_wp_pf_shift_chk (B := 262144) hb64 (by decide)
    (fun hN => hFail3 fun h => hN ⟨h.2.2.1, h.2.2.2.1⟩) fun hbB => ?_
  refine vkax_wp_pf_shift_chk (B := 262144) hc64 (by decide)
    (fun hN => hFail3 fun h => hN ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩) fun hcB => ?_
  apply wp_join_group (ts := []) (P := fun () mNz => m = mNz ∧ (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0))
  · rintro _Jnz ⟨⟩ _ ⟨rfl, hNz⟩
    have haTI : (BitVec.ofInt 64 a).toInt = a := vkax_bv64_ofInt_toInt ha64
    have hbTI : (BitVec.ofInt 64 b).toInt = b := vkax_bv64_ofInt_toInt hb64
    have hcTI : (BitVec.ofInt 64 c).toInt = c := vkax_bv64_ofInt_toInt hc64
    apply wp_call_of_spec; apply hGcdAbs; dsimp only [vals, Arg.val, vkaxGcdAbsSpec]
    refine ⟨by rw [haTI]; omega, by rw [haTI]; omega, ?_⟩
    apply wp_call_of_spec; apply hGcdAbs; dsimp only [vals, Arg.val, vkaxGcdAbsSpec]
    refine ⟨by rw [hbTI]; omega, by rw [hbTI]; omega, ?_⟩
    apply wp_call_of_spec; apply hGcdAbs; dsimp only [vals, Arg.val, vkaxGcdAbsSpec]
    refine ⟨by rw [hcTI]; omega, by rw [hcTI]; omega, ?_⟩
    rw [haTI, hbTI, hcTI]
    have hGcdVal : Nat.gcd (BitVec.ofNat 64 (Nat.gcd (BitVec.ofNat 64
        (Nat.gcd (0 : BitVec 64).toNat a.natAbs)).toNat b.natAbs)).toNat c.natAbs =
        Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) := by
      have haA : a.natAbs ≤ 262144 := by omega
      have hbA : b.natAbs ≤ 262144 := by omega
      have h0g : Nat.gcd (0 : BitVec 64).toNat a.natAbs = a.natAbs := by
        rw [show (0 : BitVec 64).toNat = 0 from rfl, Nat.gcd_zero_left]
      rw [h0g, vkax_bv64_ofNat_toNat (n := a.natAbs) (by omega)]
      have habLe : Nat.gcd a.natAbs b.natAbs < 2 ^ 64 := by
        by_cases h0 : a.natAbs > 0
        · have := Nat.gcd_le_left b.natAbs h0; omega
        · rw [show a.natAbs = 0 by omega, Nat.gcd_zero_left]; omega
      rw [vkax_bv64_ofNat_toNat (n := Nat.gcd a.natAbs b.natAbs) habLe, Nat.gcd_assoc]
    rw [hGcdVal]
    let g := Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs)
    have hgPos : 0 < g := by
      dsimp only [g]; apply Nat.pos_of_ne_zero; intro h0
      rw [Nat.gcd_eq_zero_iff, Nat.gcd_eq_zero_iff] at h0
      rcases hNz with h1 | h1 | h1 <;> omega
    have hgLe : g ≤ 262144 := by
      dsimp only [g]
      by_cases h1 : a.natAbs > 0
      · exact Nat.le_trans (Nat.gcd_le_left _ h1) (by omega)
      · rw [show a.natAbs = 0 by omega, Nat.gcd_zero_left]
        by_cases h2 : b.natAbs > 0
        · exact Nat.le_trans (Nat.gcd_le_left _ h2) (by omega)
        · rw [show b.natAbs = 0 by omega, Nat.gcd_zero_left]; omega
    apply vkax_wp_pf_sdiv_pos hSDiv (by omega) hgPos (by omega)
    apply vkax_wp_pf_sdiv_pos hSDiv (by omega) hgPos (by omega)
    apply vkax_wp_pf_sdiv_pos hSDiv (by omega) hgPos (by omega)
    let na := vkaxSDivPos a g; let nb := vkaxSDivPos b g; let nc := vkaxSDivPos c g
    have hSDi64 : ∀ (x : Int), -bsp3dCoordBound ≤ x ∧ x ≤ bsp3dCoordBound →
        vkabInI64 (vkaxSDivPos x g) := fun x hx => by
      unfold vkaxSDivPos vkabInI64; unfold bsp3dCoordBound at hx
      have hxA : x.natAbs ≤ 262144 := by omega
      have h1 : ((x.natAbs / g : Nat) : Int) ≤ 262144 :=
        Int.ofNat_le.mpr (Nat.le_trans (Nat.div_le_self _ _) hxA)
      have h0 : (0 : Int) ≤ ((x.natAbs / g : Nat) : Int) := Int.natCast_nonneg _
      by_cases hneg : x < 0 <;> simp only [hneg, ite_true, ite_false] <;> omega
    have hna64 : vkabInI64 na := hSDi64 a haB
    have hnb64 : vkabInI64 nb := hSDi64 b hbB
    have hnc64 : vkabInI64 nc := hSDi64 c hcB
    refine vkax_wp_pf_shift_chk (B := 1024) hna64 (by decide)
      (fun hN => hFail3 fun h => hN h.2.2.2.2.2.2.2.1) fun hnaF => ?_
    refine vkax_wp_pf_shift_chk (B := 1024) hnb64 (by decide)
      (fun hN => hFail3 fun h => hN h.2.2.2.2.2.2.2.2.1) fun hnbF => ?_
    refine vkax_wp_pf_shift_chk (B := 1024) hnc64 (by decide)
      (fun hN => hFail3 fun h => hN h.2.2.2.2.2.2.2.2.2) fun hncF => ?_
    have hOkAll : ok := ⟨haB.1, haB.2, hbB.1, hbB.2, hcB.1, hcB.2, hNz, hnaF, hnbF, hncF⟩
    apply vkax_wp_mul64; apply vkax_wp_mul64; apply vkax_wp_add64
    apply vkax_wp_mul64; apply vkax_wp_add64
    dsimp only [Arg.val]
    let n2 : Nat := (na * na + nb * nb + nc * nc).toNat
    have hna2 := vkax_int_mul_bound (bx := 1024) (by_ := 1024) hnaF hnaF
    have hnb2 := vkax_int_mul_bound (bx := 1024) (by_ := 1024) hnbF hnbF
    have hnc2 := vkax_int_mul_bound (bx := 1024) (by_ := 1024) hncF hncF
    have hn2Lt : n2 < 2 ^ 32 := by dsimp only [n2, na, nb, nc] at hna2 hnb2 hnc2 ⊢; omega
    have hn2Eq : BitVec.ofInt 64 na * BitVec.ofInt 64 na +
        BitVec.ofInt 64 nb * BitVec.ofInt 64 nb +
        BitVec.ofInt 64 nc * BitVec.ofInt 64 nc = BitVec.ofNat 64 n2 := by
      rw [vkax_bv64_ofInt_mul, vkax_bv64_ofInt_mul, vkax_bv64_ofInt_mul,
          vkax_bv64_ofInt_add, vkax_bv64_ofInt_add, ← vkax_bv64_ofInt_ofNat]
      exact congrArg (BitVec.ofInt 64) (by
        dsimp only [n2]
        have h0 := vkax_int_sq_nonneg na; have h1 := vkax_int_sq_nonneg nb
        have h2 := vkax_int_sq_nonneg nc; omega)
    rw [hn2Eq]
    apply wp_call_of_spec; apply hIsqrt; dsimp only [vals, Arg.val, vkaxIsqrtU64Spec]
    refine ⟨by rw [vkax_bv64_ofNat_toNat (by omega)]; exact hn2Lt, ?_⟩
    rw [vkax_bv64_ofNat_toNat (by omega)]
    let sr := vkaxIsqrt n2
    let res := vkaxBuildPlaneFrame a b c sid 0 0 0
    apply wp_join_group (ts := [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64])
      (P := fun (ook, fso, u0, u1, u2, v0, v1, v2, w0, w1, w2, ()) mJ => m = mJ ∧
        ((ook = 1#64 ∧ fso = BitVec.ofNat 64 res.frameScale ∧
          u0 = BitVec.ofInt 64 res.ux ∧ u1 = BitVec.ofInt 64 res.uy ∧
          u2 = BitVec.ofInt 64 res.uz ∧ v0 = BitVec.ofInt 64 res.vx ∧
          v1 = BitVec.ofInt 64 res.vy ∧ v2 = BitVec.ofInt 64 res.vz ∧
          w0 = BitVec.ofInt 64 res.wx ∧ w1 = BitVec.ofInt 64 res.wy ∧
          w2 = BitVec.ofInt 64 res.wz) ∨
         (ook = 0#64 ∧ fso = 1#64 ∧ w0 = BitVec.ofInt 64 na ∧ w1 = BitVec.ofInt 64 nb ∧
          w2 = BitVec.ofInt 64 nc ∧
          (sr * sr = n2 ∧ sr ≤ vkabFrameScaleMax →
            let si : Int := (sr : Int)
            let pv : Int := if nc < 0 then si - nc else si + nc
            let sp : Int := si * pv
            let gf := Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd
              (Nat.gcd sp.natAbs
                (if nc < 0 then sp - na * na else na * na - sp).natAbs)
                (if nc < 0 then -(na * nb) else na * nb).natAbs) (na * pv).natAbs)
                (na * nb).natAbs) (nb * nb - sp).natAbs)
                (if nc < 0 then -(nb * pv) else nb * pv).natAbs)
                (pv * na).natAbs) (pv * nb).natAbs) (pv * nc).natAbs
            ¬ (1 ≤ sp.natAbs / gf ∧ sp.natAbs / gf ≤ vkabFrameScaleMax)))))
    · rintro _J1 ⟨ook, fso, u0, u1, u2, v0, v1, v2, w0, w1, w2, ⟨⟩⟩ _ ⟨rfl, hSt1⟩
      apply wp_join_group (ts := [i64, i64, i64, i64, i64, i64])
        (P := fun (uf0, uf1, uf2, vf0, vf1, vf2, ()) mJ2 => m = mJ2 ∧
          fso = BitVec.ofNat 64 res.frameScale ∧
          uf0 = BitVec.ofInt 64 res.ux ∧ uf1 = BitVec.ofInt 64 res.uy ∧
          uf2 = BitVec.ofInt 64 res.uz ∧ vf0 = BitVec.ofInt 64 res.vx ∧
          vf1 = BitVec.ofInt 64 res.vy ∧ vf2 = BitVec.ofInt 64 res.vz ∧
          w0 = BitVec.ofInt 64 res.wx ∧ w1 = BitVec.ofInt 64 res.wy ∧
          w2 = BitVec.ofInt 64 res.wz)
      · rintro _J2 ⟨uf0, uf1, uf2, vf0, vf1, vf2, ⟨⟩⟩ _
          ⟨rfl, hfsE, hu0E, hu1E, hu2E, hv0E, hv1E, hv2E, hw0E, hw1E, hw2E⟩
        exact vkax_wp_pf_store_surf hMem (vkax_buildPlaneFrame_inRange hSid32 hnaF hnbF hncF)
          (vkax_buildPlaneFrame_meta a b c sid 0 0 0) hfsE hu0E hu1E hu2E hv0E hv1E hv2E
          hw0E hw1E hw2E fun m14 hFrameAt =>
            hHold.val 1#64 m14 ⟨fun _ => hOkAll, fun _ => rfl⟩ (fun _ => hFrameAt)
              (fun h => absurd rfl h)
      · intro _J2 _hJ2
        apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
        rw [wp_jnz]; refine ⟨fun hO0 => ?_, fun hO1 => ?_⟩
        · dsimp only [Arg.val] at hO0; rw [decide_eq_true_iff] at hO0
          rcases hSt1 with ⟨h1, _⟩ | ⟨_, hfs1, hw0E, hw1E, hw2E, hNoPyth⟩
          · rw [h1] at hO0; exact absurd hO0 (by decide)
          · exact vkax_wp_pf_fallback hGcdAbs hSDiv rfl hna64 hnb64 hnaF hnbF hncF
              hfs1 hw0E hw1E hw2E hNoPyth fun ⟨hfsE, hw0', hw1', hw2'⟩ =>
                _hJ2 _ m ⟨rfl, hfsE, rfl, rfl, rfl, rfl, rfl, rfl, hw0', hw1', hw2'⟩
        · dsimp only [Arg.val] at hO1; rw [decide_eq_false_iff_not] at hO1
          rcases hSt1 with ⟨_, hfsE, hu0E, hu1E, hu2E, hv0E, hv1E, hv2E, hw0E, hw1E, hw2E⟩ |
            ⟨h0, _⟩
          · rw [wp_jump]; apply _hJ2; dsimp only [vals, Arg.val]
            exact ⟨rfl, hfsE, hu0E, hu1E, hu2E, hv0E, hv1E, hv2E, hw0E, hw1E, hw2E⟩
          · exact absurd h0 hO1
    · intro _J1 _hJ1
      exact vkax_wp_pf_householder hGcdAbs hSDiv rfl hgPos rfl rfl rfl rfl hNz
        hnc64 hnaF hnbF hncF rfl hn2Lt rfl
        fun _ _ _ _ _ _ _ _ _ _ _ hSt => _hJ1 _ m ⟨rfl, hSt⟩
  · intro _Jnz _hJnz
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun hA0 => ?_, fun hANz => ?_⟩
    · dsimp only [Arg.val] at hA0; rw [decide_eq_true_iff] at hA0
      have ha0 : a = 0 := by
        have := congrArg BitVec.toInt hA0; rw [vkax_bv64_ofInt_toInt ha64] at this; exact this
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
      refine ⟨fun hB0 => ?_, fun hBNz => ?_⟩
      · dsimp only [Arg.val] at hB0; rw [decide_eq_true_iff] at hB0
        have hb0 : b = 0 := by
          have := congrArg BitVec.toInt hB0; rw [vkax_bv64_ofInt_toInt hb64] at this; exact this
        apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
        refine ⟨fun hC0 => ?_, fun hCNz => ?_⟩
        · dsimp only [Arg.val] at hC0; rw [decide_eq_true_iff] at hC0
          have hc0 : c = 0 := by
            have := congrArg BitVec.toInt hC0; rw [vkax_bv64_ofInt_toInt hc64] at this; exact this
          exact hFail3 fun h => by rcases h.2.2.2.2.2.2.1 with h1 | h1 | h1 <;> omega
        · dsimp only [Arg.val] at hCNz; rw [decide_eq_false_iff_not] at hCNz
          rw [wp_jump]
          exact _hJnz () m ⟨rfl, Or.inr (Or.inr fun hc0 => hCNz (by rw [hc0]; rfl))⟩
      · dsimp only [Arg.val] at hBNz; rw [decide_eq_false_iff_not] at hBNz
        rw [wp_jump]; exact _hJnz () m ⟨rfl, Or.inr (Or.inl fun hb0 => hBNz (by rw [hb0]; rfl))⟩
    · dsimp only [Arg.val] at hANz; rw [decide_eq_false_iff_not] at hANz
      rw [wp_jump]; exact _hJnz () m ⟨rfl, Or.inl fun ha0 => hANz (by rw [ha0]; rfl)⟩

/-! ## 3. Function 14: `brep_vkax_find_orig_axis` -/

private theorem vkax_wp_orig_store {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {outPtr : BitVec 64} {R : Mem 64 → Prop} {ox oy oz : Int} {ax ay az : Arg Val i64}
    (hMem : (VkaxWord64Slots (outPtr + 16#64) 3 ⋆ R) m)
    (hax : ax.val = BitVec.ofInt 64 ox) (hay : ay.val = BitVec.ofInt 64 oy)
    (haz : az.val = BitVec.ofInt 64 oz)
    (hox : vkabInI64 ox) (hoy : vkabInI64 oy) (hoz : vkabInI64 oz)
    (hRet : ∀ m', (VkaxStepVec3At (outPtr + 16#64) ⟨ox, oy, oz⟩ ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var outPtr, Arg.imm 16, ()) } fun p =>
      Expr.store ax (Arg.var p.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var outPtr, Arg.imm 24, ()) } fun p =>
        Expr.store ay (Arg.var p.fst)
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var outPtr, Arg.imm 32, ()) } fun p =>
          Expr.store az (Arg.var p.fst) (Expr.ret (Arg.imm 1, ()))))) m := by
  obtain ⟨w0, w1, w2, hmU⟩ := vkax_word64Slots_3_unpack hMem
  rw [show outPtr + 16#64 + 8#64 = outPtr + 24#64 by rw [BitVec.add_assoc]; rfl,
      show outPtr + 16#64 + 16#64 = outPtr + 32#64 by rw [BitVec.add_assoc]; rfl] at hmU
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outPtr + 16 : BitVec 64) = outPtr + 16#64 from rfl]
  refine vkax_wp_store64_cell (fperm% hmU : (cell64 (outPtr + 16#64) w0 ⋆ _) m) fun m1 hm1 => ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outPtr + 24 : BitVec 64) = outPtr + 24#64 from rfl]
  refine vkax_wp_store64_cell (fperm% hm1 : (cell64 (outPtr + 24#64) w1 ⋆ _) m1) fun m2 hm2 => ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outPtr + 32 : BitVec 64) = outPtr + 32#64 from rfl]
  refine vkax_wp_store64_cell (fperm% hm2 : (cell64 (outPtr + 32#64) w2 ⋆ _) m2) fun m3 hm3 => ?_
  change (cell64 (outPtr + 32#64) az.val ⋆
    (cell64 (outPtr + 24#64) ay.val ⋆ (cell64 (outPtr + 16#64) ax.val ⋆ R))) m3 at hm3
  rw [hax, hay, haz] at hm3
  have hV3 := vkax_stepVec3_of_stores (p := outPtr + 16#64) (v := ⟨ox, oy, oz⟩) hox hoy hoz (by
    rw [show outPtr + 16#64 + 8#64 = outPtr + 24#64 by rw [BitVec.add_assoc]; rfl,
        show outPtr + 16#64 + 16#64 = outPtr + 32#64 by rw [BitVec.add_assoc]; rfl]; fperm hm3)
  exact hRet m3 hV3

private theorem vkax_wp_orig_sign {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {nd x : Int} {q : Nat} (hnd64 : vkabInI64 nd) (hx64 : vkabInI64 x)
    (k : Tup Val [i64] → Expr Val Cont [i64])
    (hk : wp Γ Q X (k (BitVec.ofInt 64
      (if (nd < 0 ∧ 0 < x) ∨ (0 < nd ∧ x < 0) then -(q : Int) else (q : Int)), ())) m) :
    wp Γ Q X (Expr.group (fun _ => Blocks.cons k Blocks.nil) fun Js =>
      Expr.group (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
        Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                    args := (Arg.imm (BitVec.ofInt 64 0), Arg.var (BitVec.ofNat 64 q), ()) }
          fun p => Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js_1 =>
      Expr.group (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sgt i64 Ty.bool rfl,
                    args := (Arg.var (BitVec.ofInt 64 nd), Arg.imm (BitVec.ofInt 64 0), ()) }
          fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool rfl,
                       args := (Arg.var (BitVec.ofInt 64 x), Arg.imm (BitVec.ofInt 64 0), ()) }
             fun p =>
            Expr.jnz (Arg.var p.fst) (Expr.jump Js_1.fst PUnit.unit)
              (Expr.jump Js.fst (Arg.var (BitVec.ofNat 64 q), ())))
          (Expr.jump Js.fst (Arg.var (BitVec.ofNat 64 q), ()))) Blocks.nil) fun Js_2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool rfl,
                  args := (Arg.var (BitVec.ofInt 64 nd), Arg.imm (BitVec.ofInt 64 0), ()) }
        fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sgt i64 Ty.bool rfl,
                     args := (Arg.var (BitVec.ofInt 64 x), Arg.imm (BitVec.ofInt 64 0), ()) }
           fun p =>
          Expr.jnz (Arg.var p.fst) (Expr.jump Js_1.fst PUnit.unit) (Expr.jump Js_2.fst PUnit.unit))
        (Expr.jump Js_2.fst PUnit.unit)) m := by
  let ov : Int := if (nd < 0 ∧ 0 < x) ∨ (0 < nd ∧ x < 0) then -(q : Int) else (q : Int)
  have hqI : BitVec.ofNat 64 q = BitVec.ofInt 64 (q : Int) := (vkax_bv64_ofInt_ofNat q).symm
  have hNegQ : BitVec.ofInt 64 0 - BitVec.ofNat 64 q = BitVec.ofInt 64 (-(q : Int)) := by
    rw [hqI, vkax_bv64_ofInt_sub, Int.zero_sub]
  apply wp_join_group (ts := [i64]) (P := fun (v, ()) mJ => m = mJ ∧ v = BitVec.ofInt 64 ov)
  · rintro _Js ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hk
  · intro _Js _hJs
    apply wp_join_group (ts := [])
      (P := fun () m1 => m = m1 ∧ ((nd < 0 ∧ 0 < x) ∨ (0 < nd ∧ x < 0)))
    · rintro _Js1 ⟨⟩ _ ⟨rfl, hCond⟩
      apply vkax_wp_sub64; dsimp only [Arg.val]; rw [wp_jump]; apply _hJs
      dsimp only [vals, Arg.val, ov]; rw [vkax_ite_t hCond]; exact ⟨rfl, hNegQ⟩
    · intro _Js1 _hJs1
      apply wp_join_group (ts := []) (P := fun () m2 => m = m2 ∧ ¬ (nd < 0 ∧ 0 < x))
      · rintro _Js2 ⟨⟩ _ ⟨rfl, hNot1⟩
        apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, vkax_bv64_ofInt_sgt0 hnd64, wp_jnz]
        refine ⟨fun hNdGt => ?_, fun hNdLe => ?_⟩
        · dsimp only [Arg.val] at hNdGt; rw [decide_eq_true_iff] at hNdGt
          apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
          rw [vkax_bv64_ofInt_slt0 hx64, wp_jnz]
          refine ⟨fun hXLt => ?_, fun hXGe => ?_⟩
          · dsimp only [Arg.val] at hXLt; rw [decide_eq_true_iff] at hXLt
            rw [wp_jump]; exact _hJs1 () m ⟨rfl, Or.inr ⟨hNdGt, hXLt⟩⟩
          · dsimp only [Arg.val] at hXGe; rw [decide_eq_false_iff_not] at hXGe
            rw [wp_jump]; apply _hJs; dsimp only [vals, Arg.val, ov]
            have hC : ¬ ((nd < 0 ∧ 0 < x) ∨ (0 < nd ∧ x < 0)) := by omega
            rw [vkax_ite_f hC]; exact ⟨rfl, hqI⟩
        · dsimp only [Arg.val] at hNdLe; rw [decide_eq_false_iff_not] at hNdLe
          rw [wp_jump]; apply _hJs; dsimp only [vals, Arg.val, ov]
          have hC : ¬ ((nd < 0 ∧ 0 < x) ∨ (0 < nd ∧ x < 0)) := by omega
          rw [vkax_ite_f hC]; exact ⟨rfl, hqI⟩
      · intro _Js2 _hJs2
        apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, vkax_bv64_ofInt_slt0 hnd64, wp_jnz]
        refine ⟨fun hNdLt => ?_, fun hNdGe => ?_⟩
        · dsimp only [Arg.val] at hNdLt; rw [decide_eq_true_iff] at hNdLt
          apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
          rw [vkax_bv64_ofInt_sgt0 hx64, wp_jnz]
          refine ⟨fun hXGt => ?_, fun hXLe => ?_⟩
          · dsimp only [Arg.val] at hXGt; rw [decide_eq_true_iff] at hXGt
            rw [wp_jump]; exact _hJs1 () m ⟨rfl, Or.inl ⟨hNdLt, hXGt⟩⟩
          · dsimp only [Arg.val] at hXLe; rw [decide_eq_false_iff_not] at hXLe
            rw [wp_jump]; exact _hJs2 () m ⟨rfl, fun h => hXLe h.2⟩
        · dsimp only [Arg.val] at hNdGe; rw [decide_eq_false_iff_not] at hNdGe
          rw [wp_jump]; exact _hJs2 () m ⟨rfl, fun h => hNdGe h.1⟩

/-- 14. `brep_vkax_find_orig_axis`: exact integer axis-intercept origin finder WP proof. -/
public theorem vkax_find_orig_axis_wp (Γ : Env) :
    ∀ xs m Q X, vkaxFindOrigAxisSpec xs m Q X →
      Func.wp Γ brep_vkax_find_orig_axis.body xs m Q X := by
  dsimp only [brep_vkax_find_orig_axis]
  intro ⟨aBv, bBv, cBv, dBv, outPtr, ⟨⟩⟩ m Q X hPre
  dsimp only [vkaxFindOrigAxisSpec] at hPre
  rcases hPre with ⟨R, haLo, haHi, hbLo, hbHi, hcLo, hcHi, hdLo, hdHi, hMem, hPost⟩
  let a := aBv.toInt; let b := bBv.toInt; let c := cBv.toInt; let d := dBv.toInt
  have haEq : aBv = BitVec.ofInt 64 a := (BitVec.ofInt_toInt (x := aBv)).symm
  have hbEq : bBv = BitVec.ofInt 64 b := (BitVec.ofInt_toInt (x := bBv)).symm
  have hcEq : cBv = BitVec.ofInt 64 c := (BitVec.ofInt_toInt (x := cBv)).symm
  have hdEq : dBv = BitVec.ofInt 64 d := (BitVec.ofInt_toInt (x := dBv)).symm
  have ha64 : vkabInI64 a := by unfold bsp3dCoordBound at haLo haHi; unfold vkabInI64; omega
  have hb64 : vkabInI64 b := by unfold bsp3dCoordBound at hbLo hbHi; unfold vkabInI64; omega
  have hc64 : vkabInI64 c := by unfold bsp3dCoordBound at hcLo hcHi; unfold vkabInI64; omega
  have hd64 : vkabInI64 d := by unfold bsp3dPlaneDBound at hdLo hdHi; unfold vkabInI64; omega
  let nd := -d; let andU := nd.natAbs
  have hnd64 : vkabInI64 nd := by
    dsimp only [nd]; unfold bsp3dPlaneDBound at hdLo hdHi; unfold vkabInI64; omega
  have handU64 : andU < 2 ^ 63 := by
    dsimp only [andU, nd]; unfold bsp3dPlaneDBound at hdLo hdHi; omega
  have hHold : VkaxHoldPost (∀ rc m',
      (rc = 1#64 ↔ (vkaxFindOrigAxis? a b c d).isSome = true) →
      (rc = 1#64 → let p := (vkaxFindOrigAxis? a b c d).getD (0, 0, 0)
        (VkaxStepVec3At (outPtr + 16#64) ⟨p.1, p.2.1, p.2.2⟩ ⋆ R) m') →
      (rc ≠ 1#64 → (VkaxWord64Slots (outPtr + 16#64) 3 ⋆ R) m') → Q (rc, ()) m') := ⟨hPost⟩
  have hAxisAbs : ∀ (x : Int) (hxLo : -bsp3dCoordBound ≤ x) (hxHi : x ≤ bsp3dCoordBound),
      (if x < 0 then (0#64 : BitVec 64) - BitVec.ofInt 64 x else BitVec.ofInt 64 x) =
        BitVec.ofNat 64 x.natAbs :=
    fun x hxLo hxHi =>
      vkax_bv64_abs_eq' (by unfold bsp3dCoordBound at hxLo hxHi; unfold vkabInI64; omega)
  have hStoreOrig : ∀ (ox oy oz : Int) (ax ay az : Arg Val i64),
      ax.val = BitVec.ofInt 64 ox → ay.val = BitVec.ofInt 64 oy → az.val = BitVec.ofInt 64 oz →
      vkabInI64 ox → vkabInI64 oy → vkabInI64 oz →
      vkaxFindOrigAxis? a b c d = some (ox, oy, oz) →
      wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var outPtr, Arg.imm 16, ()) } fun p =>
        Expr.store ax (Arg.var p.fst)
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var outPtr, Arg.imm 24, ()) } fun p =>
          Expr.store ay (Arg.var p.fst)
          (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var outPtr, Arg.imm 32, ()) } fun p =>
            Expr.store az (Arg.var p.fst) (Expr.ret (Arg.imm 1, ()))))) m :=
    fun _ _ _ _ _ _ hax hay haz hox hoy hoz hRes =>
      vkax_wp_orig_store hMem hax hay haz hox hoy hoz fun m3 hV3 =>
        hHold.val 1#64 m3 (by rw [hRes]; simp) (fun _ => by rw [hRes]; exact hV3)
          (fun h => absurd rfl h)
  have hSignBranch := fun (x : Int) (q : Nat) (hx64 : vkabInI64 x) (_hqB : q ≤ 16384)
      (k : Tup Val [i64] → Expr Val Cont [i64]) =>
    vkax_wp_orig_sign (Γ := Γ) (Q := Q) (X := X) (m := m) (q := q) hnd64 hx64 k
  unfold Func.wp brep_vkax_find_orig_axis_body
  rw [haEq, hbEq, hcEq, hdEq]
  apply vkax_wp_sub64; dsimp only [Arg.val]
  rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl, vkax_bv64_ofInt_sub, Int.zero_sub]
  -- Join 0: and_u = |nd|
  apply wp_join_group (ts := [i64]) (P := fun (au, ()) m0 => m = m0 ∧ au = BitVec.ofNat 64 andU)
  · rintro _J0 ⟨au, ⟨⟩⟩ _ ⟨rfl, rfl⟩
    -- Axis A join
    let pA : Prop := a ≠ 0 ∧ (andU / a.natAbs) * a.natAbs = andU ∧
      andU / a.natAbs ≤ vkabCoordBound.toNat
    let pB : Prop := b ≠ 0 ∧ (andU / b.natAbs) * b.natAbs = andU ∧
      andU / b.natAbs ≤ vkabCoordBound.toNat
    let pC : Prop := c ≠ 0 ∧ (andU / c.natAbs) * c.natAbs = andU ∧
      andU / c.natAbs ≤ vkabCoordBound.toNat
    apply wp_join_group (ts := []) (P := fun () mA => m = mA ∧ ¬ pA)
    · rintro _JA ⟨⟩ _ ⟨rfl, hNotA⟩
      apply wp_join_group (ts := []) (P := fun () mB => m = mB ∧ ¬ pB)
      · rintro _JB ⟨⟩ _ ⟨rfl, hNotB⟩
        apply wp_join_group (ts := []) (P := fun () mC => m = mC ∧ ¬ pC)
        · rintro _JC ⟨⟩ _ ⟨rfl, hNotC⟩
          have hNone : vkaxFindOrigAxis? a b c d = none := by
            unfold vkaxFindOrigAxis?; dsimp only
            dsimp only [pA, pB, pC, nd, andU] at hNotA hNotB hNotC
            rw [vkax_ite_f hNotA, vkax_ite_f hNotB, vkax_ite_f hNotC]
          exact hHold.val 3#64 m (by rw [hNone]; simp) (fun h => absurd h (by decide)) (fun _ =>
            hMem)
        · intro _JC _hJC
          -- Axis C check
          apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
          refine ⟨fun hCNz => ?_, fun hCZ => ?_⟩
          · dsimp only [Arg.val] at hCNz; rw [decide_eq_true_iff] at hCNz
            have hCNz : c ≠ 0 := fun h => hCNz (by rw [h])
            apply wp_join_group (ts := [i64]) (P := fun (ac, ()) m1 =>
              m = m1 ∧ ac = BitVec.ofNat 64 c.natAbs)
            · rintro _Jca ⟨ac, ⟨⟩⟩ _ ⟨rfl, rfl⟩
              have hcNatPos : 0 < c.natAbs := by omega
              have hcNatLe : c.natAbs ≤ 262144 := by unfold bsp3dCoordBound at hcLo hcHi; omega
              have hcTN : (BitVec.ofNat 64 c.natAbs).toNat = c.natAbs :=
                vkax_bv64_ofNat_toNat (by omega)
              apply vkax_wp_udiv64 (by
                dsimp only [Arg.val]; intro h
                have := congrArg BitVec.toNat h
                rw [hcTN, show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega)
              dsimp only [Arg.val]
              have hqEq : BitVec.ofNat 64 andU / BitVec.ofNat 64 c.natAbs =
                BitVec.ofNat 64 (andU / c.natAbs) := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_udiv, vkax_bv64_ofNat_toNat (by omega), hcTN,
                    vkax_bv64_ofNat_toNat (by have := Nat.div_le_self andU c.natAbs; omega)]
              rw [hqEq]; apply vkax_wp_mul64; apply vkax_wp_cmp64
              dsimp only [CmpOp.evalBits, Arg.val]
              have hMulEq : BitVec.ofNat 64 (andU / c.natAbs) * BitVec.ofNat 64 c.natAbs =
                  BitVec.ofNat 64 ((andU / c.natAbs) * c.natAbs) := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_mul,
                  vkax_bv64_ofNat_toNat (by have := Nat.div_le_self andU c.natAbs; omega), hcTN,
                    vkax_bv64_ofNat_toNat (by have := Nat.div_mul_le_self andU c.natAbs; omega),
                    Nat.mod_eq_of_lt (by have := Nat.div_mul_le_self andU c.natAbs; omega)]
              rw [hMulEq, wp_jnz]; refine ⟨fun hDiv => ?_, fun hNDiv => ?_⟩
              · dsimp only [Arg.val] at hDiv; rw [decide_eq_true_iff] at hDiv
                have hDivE : (andU / c.natAbs) * c.natAbs = andU := by
                  have := congrArg BitVec.toNat hDiv
                  rw [vkax_bv64_ofNat_toNat (by have := Nat.div_mul_le_self andU c.natAbs; omega),
                      vkax_bv64_ofNat_toNat (by omega)] at this; exact this
                apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
                rw [BitVec.ule_eq_decide,
                  vkax_bv64_ofNat_toNat (by have := Nat.div_le_self andU c.natAbs; omega),
                    show (16384 : BitVec 64).toNat = 16384 from rfl, wp_jnz]
                refine ⟨fun hQLe => ?_, fun hQGt => ?_⟩
                · dsimp only [Arg.val] at hQLe; rw [decide_eq_true_iff] at hQLe
                  have hpC : pC := ⟨hCNz, hDivE, by unfold vkabCoordBound; omega⟩
                  have hqI : ((andU / c.natAbs : Nat) : Int) ≤ 16384 := Int.ofNat_le.mpr hQLe
                  have hq0 : (0 : Int) ≤ ((andU / c.natAbs : Nat) : Int) := Int.natCast_nonneg _
                  apply hSignBranch c (andU / c.natAbs) hc64 (by omega)
                  apply hStoreOrig 0 0 _ (Arg.imm 0) (Arg.imm 0) _ rfl rfl rfl
                    (by unfold vkabInI64; omega) (by unfold vkabInI64; omega)
                    (by unfold vkabInI64; split <;> omega)
                  unfold vkaxFindOrigAxis?; dsimp only
                  dsimp only [pA, pB, pC, nd, andU] at hNotA hNotB hpC
                  rw [vkax_ite_f hNotA, vkax_ite_f hNotB, vkax_ite_t hpC]
                · dsimp only [Arg.val] at hQGt; rw [decide_eq_false_iff_not] at hQGt
                  rw [wp_jump]; exact _hJC () m ⟨rfl, fun h =>
                    by unfold pC vkabCoordBound at h; omega⟩
              · dsimp only [Arg.val] at hNDiv; rw [decide_eq_false_iff_not] at hNDiv
                rw [wp_jump]; exact _hJC () m ⟨rfl, fun h => hNDiv (by rw [h.2.1])⟩
            · intro _Jca _hJca
              apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
              rw [show BitVec.ofInt 64 0 = 0#64 from rfl, vkax_bv64_ofInt_slt0 hc64, wp_jnz]
              refine ⟨fun hLt => ?_, fun hGe => ?_⟩
              · dsimp only [Arg.val] at hLt; rw [decide_eq_true_iff] at hLt
                apply vkax_wp_sub64; dsimp only [Arg.val]; rw [wp_jump]; apply _hJca
                dsimp only [vals, Arg.val]
                exact ⟨rfl, by
                  have := hAxisAbs c hcLo hcHi; simp only [hLt, ite_true] at this; exact this⟩
              · dsimp only [Arg.val] at hGe; rw [decide_eq_false_iff_not] at hGe
                rw [wp_jump]; apply _hJca; dsimp only [vals, Arg.val]
                exact ⟨rfl, by
                  have := hAxisAbs c hcLo hcHi; simp only [hGe, ite_false] at this; exact this⟩
          · dsimp only [Arg.val] at hCZ; rw [decide_eq_false_iff_not, Classical.not_not] at hCZ
            have hCZ : c = 0 := by
              have := congrArg BitVec.toInt hCZ; rw [vkax_bv64_ofInt_toInt hc64] at this; exact this
            rw [wp_jump]; exact _hJC () m ⟨rfl, fun h => h.1 hCZ⟩
      · intro _JB _hJB
        -- Axis B check
        apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
        refine ⟨fun hBNz => ?_, fun hBZ => ?_⟩
        · dsimp only [Arg.val] at hBNz; rw [decide_eq_true_iff] at hBNz
          have hBNz : b ≠ 0 := fun h => hBNz (by rw [h])
          apply wp_join_group (ts := [i64]) (P := fun (ab, ()) m1 =>
            m = m1 ∧ ab = BitVec.ofNat 64 b.natAbs)
          · rintro _Jba ⟨ab, ⟨⟩⟩ _ ⟨rfl, rfl⟩
            have hbNatPos : 0 < b.natAbs := by omega
            have hbNatLe : b.natAbs ≤ 262144 := by unfold bsp3dCoordBound at hbLo hbHi; omega
            have hbTN : (BitVec.ofNat 64 b.natAbs).toNat = b.natAbs :=
              vkax_bv64_ofNat_toNat (by omega)
            apply vkax_wp_udiv64 (by
              dsimp only [Arg.val]; intro h
              have := congrArg BitVec.toNat h
              rw [hbTN, show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega)
            dsimp only [Arg.val]
            have hqEq : BitVec.ofNat 64 andU / BitVec.ofNat 64 b.natAbs =
              BitVec.ofNat 64 (andU / b.natAbs) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_udiv, vkax_bv64_ofNat_toNat (by omega), hbTN,
                  vkax_bv64_ofNat_toNat (by have := Nat.div_le_self andU b.natAbs; omega)]
            rw [hqEq]; apply vkax_wp_mul64; apply vkax_wp_cmp64
            dsimp only [CmpOp.evalBits, Arg.val]
            have hMulEq : BitVec.ofNat 64 (andU / b.natAbs) * BitVec.ofNat 64 b.natAbs =
                BitVec.ofNat 64 ((andU / b.natAbs) * b.natAbs) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul,
                vkax_bv64_ofNat_toNat (by have := Nat.div_le_self andU b.natAbs; omega), hbTN,
                  vkax_bv64_ofNat_toNat (by have := Nat.div_mul_le_self andU b.natAbs; omega),
                  Nat.mod_eq_of_lt (by have := Nat.div_mul_le_self andU b.natAbs; omega)]
            rw [hMulEq, wp_jnz]; refine ⟨fun hDiv => ?_, fun hNDiv => ?_⟩
            · dsimp only [Arg.val] at hDiv; rw [decide_eq_true_iff] at hDiv
              have hDivE : (andU / b.natAbs) * b.natAbs = andU := by
                have := congrArg BitVec.toNat hDiv
                rw [vkax_bv64_ofNat_toNat (by have := Nat.div_mul_le_self andU b.natAbs; omega),
                    vkax_bv64_ofNat_toNat (by omega)] at this; exact this
              apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
              rw [BitVec.ule_eq_decide,
                vkax_bv64_ofNat_toNat (by have := Nat.div_le_self andU b.natAbs; omega),
                  show (16384 : BitVec 64).toNat = 16384 from rfl, wp_jnz]
              refine ⟨fun hQLe => ?_, fun hQGt => ?_⟩
              · dsimp only [Arg.val] at hQLe; rw [decide_eq_true_iff] at hQLe
                have hpB : pB := ⟨hBNz, hDivE, by unfold vkabCoordBound; omega⟩
                have hqI : ((andU / b.natAbs : Nat) : Int) ≤ 16384 := Int.ofNat_le.mpr hQLe
                have hq0 : (0 : Int) ≤ ((andU / b.natAbs : Nat) : Int) := Int.natCast_nonneg _
                apply hSignBranch b (andU / b.natAbs) hb64 (by omega)
                apply hStoreOrig 0 _ 0 (Arg.imm 0) _ (Arg.imm 0) rfl rfl rfl
                  (by unfold vkabInI64; omega)
                  (by unfold vkabInI64; split <;> omega) (by unfold vkabInI64; omega)
                unfold vkaxFindOrigAxis?; dsimp only; dsimp only [pA, pB, nd, andU] at hNotA hpB
                rw [vkax_ite_f hNotA, vkax_ite_t hpB]
              · dsimp only [Arg.val] at hQGt; rw [decide_eq_false_iff_not] at hQGt
                rw [wp_jump]; exact _hJB () m ⟨rfl, fun h =>
                  by unfold pB vkabCoordBound at h; omega⟩
            · dsimp only [Arg.val] at hNDiv; rw [decide_eq_false_iff_not] at hNDiv
              rw [wp_jump]; exact _hJB () m ⟨rfl, fun h => hNDiv (by rw [h.2.1])⟩
          · intro _Jba _hJba
            apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
            rw [show BitVec.ofInt 64 0 = 0#64 from rfl, vkax_bv64_ofInt_slt0 hb64, wp_jnz]
            refine ⟨fun hLt => ?_, fun hGe => ?_⟩
            · dsimp only [Arg.val] at hLt; rw [decide_eq_true_iff] at hLt
              apply vkax_wp_sub64; dsimp only [Arg.val]; rw [wp_jump]; apply _hJba
              dsimp only [vals, Arg.val]
              exact ⟨rfl, by
                have := hAxisAbs b hbLo hbHi; simp only [hLt, ite_true] at this; exact this⟩
            · dsimp only [Arg.val] at hGe; rw [decide_eq_false_iff_not] at hGe
              rw [wp_jump]; apply _hJba; dsimp only [vals, Arg.val]
              exact ⟨rfl, by
                have := hAxisAbs b hbLo hbHi; simp only [hGe, ite_false] at this; exact this⟩
        · dsimp only [Arg.val] at hBZ; rw [decide_eq_false_iff_not, Classical.not_not] at hBZ
          have hBZ : b = 0 := by
            have := congrArg BitVec.toInt hBZ; rw [vkax_bv64_ofInt_toInt hb64] at this; exact this
          rw [wp_jump]; exact _hJB () m ⟨rfl, fun h => h.1 hBZ⟩
    · intro _JA _hJA
      -- Axis A check
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
      refine ⟨fun hANz => ?_, fun hAZ => ?_⟩
      · dsimp only [Arg.val] at hANz; rw [decide_eq_true_iff] at hANz
        have hANz : a ≠ 0 := fun h => hANz (by rw [h])
        apply wp_join_group (ts := [i64]) (P := fun (aa, ()) m1 =>
          m = m1 ∧ aa = BitVec.ofNat 64 a.natAbs)
        · rintro _Jaa ⟨aa, ⟨⟩⟩ _ ⟨rfl, rfl⟩
          have haNatPos : 0 < a.natAbs := by omega
          have haNatLe : a.natAbs ≤ 262144 := by unfold bsp3dCoordBound at haLo haHi; omega
          have haTN : (BitVec.ofNat 64 a.natAbs).toNat = a.natAbs :=
            vkax_bv64_ofNat_toNat (by omega)
          apply vkax_wp_udiv64 (by
            dsimp only [Arg.val]; intro h
            have := congrArg BitVec.toNat h
            rw [haTN, show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega)
          dsimp only [Arg.val]
          have hqEq : BitVec.ofNat 64 andU / BitVec.ofNat 64 a.natAbs =
            BitVec.ofNat 64 (andU / a.natAbs) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_udiv, vkax_bv64_ofNat_toNat (by omega), haTN,
                vkax_bv64_ofNat_toNat (by have := Nat.div_le_self andU a.natAbs; omega)]
          rw [hqEq]; apply vkax_wp_mul64; apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
          have hMulEq : BitVec.ofNat 64 (andU / a.natAbs) * BitVec.ofNat 64 a.natAbs =
              BitVec.ofNat 64 ((andU / a.natAbs) * a.natAbs) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_mul,
              vkax_bv64_ofNat_toNat (by have := Nat.div_le_self andU a.natAbs; omega), haTN,
                vkax_bv64_ofNat_toNat (by have := Nat.div_mul_le_self andU a.natAbs; omega),
                Nat.mod_eq_of_lt (by have := Nat.div_mul_le_self andU a.natAbs; omega)]
          rw [hMulEq, wp_jnz]; refine ⟨fun hDiv => ?_, fun hNDiv => ?_⟩
          · dsimp only [Arg.val] at hDiv; rw [decide_eq_true_iff] at hDiv
            have hDivE : (andU / a.natAbs) * a.natAbs = andU := by
              have := congrArg BitVec.toNat hDiv
              rw [vkax_bv64_ofNat_toNat (by have := Nat.div_mul_le_self andU a.natAbs; omega),
                  vkax_bv64_ofNat_toNat (by omega)] at this; exact this
            apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
            rw [BitVec.ule_eq_decide,
              vkax_bv64_ofNat_toNat (by have := Nat.div_le_self andU a.natAbs; omega),
                show (16384 : BitVec 64).toNat = 16384 from rfl, wp_jnz]
            refine ⟨fun hQLe => ?_, fun hQGt => ?_⟩
            · dsimp only [Arg.val] at hQLe; rw [decide_eq_true_iff] at hQLe
              have hpA : pA := ⟨hANz, hDivE, by unfold vkabCoordBound; omega⟩
              have hqI : ((andU / a.natAbs : Nat) : Int) ≤ 16384 := Int.ofNat_le.mpr hQLe
              have hq0 : (0 : Int) ≤ ((andU / a.natAbs : Nat) : Int) := Int.natCast_nonneg _
              apply hSignBranch a (andU / a.natAbs) ha64 (by omega)
              apply hStoreOrig _ 0 0 _ (Arg.imm 0) (Arg.imm 0) rfl rfl rfl
                (by unfold vkabInI64; split <;> omega)
                (by unfold vkabInI64; omega) (by unfold vkabInI64; omega)
              unfold vkaxFindOrigAxis?; dsimp only; dsimp only [pA, nd, andU] at hpA
              rw [vkax_ite_t hpA]
            · dsimp only [Arg.val] at hQGt; rw [decide_eq_false_iff_not] at hQGt
              rw [wp_jump]; exact _hJA () m ⟨rfl, fun h => by unfold pA vkabCoordBound at h; omega⟩
          · dsimp only [Arg.val] at hNDiv; rw [decide_eq_false_iff_not] at hNDiv
            rw [wp_jump]; exact _hJA () m ⟨rfl, fun h => hNDiv (by rw [h.2.1])⟩
        · intro _Jaa _hJaa
          apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
          rw [show BitVec.ofInt 64 0 = 0#64 from rfl, vkax_bv64_ofInt_slt0 ha64, wp_jnz]
          refine ⟨fun hLt => ?_, fun hGe => ?_⟩
          · dsimp only [Arg.val] at hLt; rw [decide_eq_true_iff] at hLt
            apply vkax_wp_sub64; dsimp only [Arg.val]; rw [wp_jump]; apply _hJaa
            dsimp only [vals, Arg.val]
            exact ⟨rfl, by
              have := hAxisAbs a haLo haHi; simp only [hLt, ite_true] at this; exact this⟩
          · dsimp only [Arg.val] at hGe; rw [decide_eq_false_iff_not] at hGe
            rw [wp_jump]; apply _hJaa; dsimp only [vals, Arg.val]
            exact ⟨rfl, by
              have := hAxisAbs a haLo haHi; simp only [hGe, ite_false] at this; exact this⟩
      · dsimp only [Arg.val] at hAZ; rw [decide_eq_false_iff_not, Classical.not_not] at hAZ
        have hAZ : a = 0 := by
          have := congrArg BitVec.toInt hAZ; rw [vkax_bv64_ofInt_toInt ha64] at this; exact this
        rw [wp_jump]; exact _hJA () m ⟨rfl, fun h => h.1 hAZ⟩
  · intro _J0 _hJ0
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, vkax_bv64_ofInt_slt0 hnd64, wp_jnz]
    refine ⟨fun hLt => ?_, fun hGe => ?_⟩
    · dsimp only [Arg.val] at hLt; rw [decide_eq_true_iff] at hLt
      apply vkax_wp_sub64; dsimp only [Arg.val]; rw [wp_jump]; apply _hJ0
      dsimp only [vals, Arg.val]
      exact ⟨rfl, by have := vkax_bv64_abs_eq' hnd64; simp only [hLt, ite_true] at this; exact this⟩
    · dsimp only [Arg.val] at hGe; rw [decide_eq_false_iff_not] at hGe
      rw [wp_jump]; apply _hJ0; dsimp only [vals, Arg.val]
      exact ⟨rfl, by
        have := vkax_bv64_abs_eq' hnd64; simp only [hGe, ite_false] at this; exact this⟩

/-! ## 4. Function 15: `brep_vkax_find_plane_orig` -/

private theorem vkax_scanVertsOrig_drop_step (verts : List VkPolyVertModel) (a b c d : Int)
    {i : Nat} (hi : i < verts.length) :
    vkaxScanVertsOrig? (verts.drop i) a b c d =
      let v := verts[i]'hi
      if v.w = 1 ∧ -vkabCoordBound ≤ v.x ∧ v.x ≤ vkabCoordBound ∧
         -vkabCoordBound ≤ v.y ∧ v.y ≤ vkabCoordBound ∧
         -vkabCoordBound ≤ v.z ∧ v.z ≤ vkabCoordBound ∧
         a * v.x + b * v.y + c * v.z + d = 0 then
        some (v.x, v.y, v.z)
      else vkaxScanVertsOrig? (verts.drop (i + 1)) a b c d := by
  rw [List.drop_eq_getElem_cons hi]; rfl

/-- 15. `brep_vkax_find_plane_orig`: vertex scan + axis intercept fallback WP proof. -/
public theorem vkax_find_plane_orig_wp (Γ : Env)
    (hAxis : Γ.Has "brep_vkax_find_orig_axis" vkaxFindOrigAxisSpec) :
    ∀ xs m Q X, vkaxFindPlaneOrigSpec xs m Q X →
      Func.wp Γ brep_vkax_find_plane_orig.body xs m Q X := by
  dsimp only [brep_vkax_find_plane_orig]
  intro ⟨vPtr, nvBv, plPtr, outPtr, ⟨⟩⟩ m Q X hPre
  dsimp only [vkaxFindPlaneOrigSpec] at hPre
  rcases hPre with ⟨verts, nd, R, hLen, hNullV, hNvMax, hNdB, hMem, hR, hPost⟩
  obtain ⟨mW0, mR0, hu0, hdj0, hW0, hR0⟩ := sep_iff.mp hMem
  have hMem0 : (VkaxWord64Slots (outPtr + 16#64) 3 ⋆ Eq mR0) m :=
    sep_iff.mpr ⟨mW0, mR0, hu0, hdj0, hW0, rfl⟩
  rcases hR mR0 hR0 with ⟨hPlRo0, hVRo0⟩
  rcases hPlRo0 with ⟨ha64, hb64, hc64, hd64, _, _, _, _, la0, lb0, lc0, ld0, _, _, _, _⟩
  rcases hNdB with ⟨haLo, haHi, hbLo, hbHi, hcLo, hcHi, hdLo, hdHi, _⟩
  have haB : -bsp3dCoordBound ≤ nd.a ∧ nd.a ≤ bsp3dCoordBound := ⟨haLo, haHi⟩
  have hbB : -bsp3dCoordBound ≤ nd.b ∧ nd.b ≤ bsp3dCoordBound := ⟨hbLo, hbHi⟩
  have hcB : -bsp3dCoordBound ≤ nd.c ∧ nd.c ≤ bsp3dCoordBound := ⟨hcLo, hcHi⟩
  have hdB : -bsp3dPlaneDBound ≤ nd.d ∧ nd.d ≤ bsp3dPlaneDBound := ⟨hdLo, hdHi⟩
  have hHold : VkaxHoldPost (∀ rc m',
      (rc = 1#64 ↔ (vkaxFindPlaneOrig? verts nd.a nd.b nd.c nd.d).isSome = true) →
      (rc = 1#64 → let p := (vkaxFindPlaneOrig? verts nd.a nd.b nd.c nd.d).getD (0, 0, 0)
        (VkaxStepVec3At (outPtr + 16#64) ⟨p.1, p.2.1, p.2.2⟩ ⋆ R) m') →
      (rc ≠ 1#64 → (VkaxWord64Slots (outPtr + 16#64) 3 ⋆ R) m') → Q (rc, ()) m') := ⟨hPost⟩
  unfold Func.wp brep_vkax_find_plane_orig_body
  apply vkax_wp_load64 (vkax_load_from_eq hMem0 la0)
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (plPtr + 8 : BitVec 64) = plPtr + 8#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq hMem0 lb0)
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (plPtr + 16 : BitVec 64) = plPtr + 16#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq hMem0 lc0)
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (plPtr + 24 : BitVec 64) = plPtr + 24#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq hMem0 ld0)
  apply wp_join_group (ts := [])
    (P := fun () mJ => m = mJ ∧ vkaxScanVertsOrig? verts nd.a nd.b nd.c nd.d = none)
  · rintro _J ⟨⟩ _ ⟨rfl, hScanNone⟩
    have hFindEq : vkaxFindPlaneOrig? verts nd.a nd.b nd.c nd.d =
      vkaxFindOrigAxis? nd.a nd.b nd.c nd.d := by
      unfold vkaxFindPlaneOrig?; rw [hScanNone]
    apply wp_call_of_spec; apply hAxis; dsimp only [vals, Arg.val, vkaxFindOrigAxisSpec]
    refine ⟨R, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hMem, fun rc m' hIff hOk hBad => ?_⟩
    · rw [vkax_bv64_ofInt_toInt ha64]; exact haB.1
    · rw [vkax_bv64_ofInt_toInt ha64]; exact haB.2
    · rw [vkax_bv64_ofInt_toInt hb64]; exact hbB.1
    · rw [vkax_bv64_ofInt_toInt hb64]; exact hbB.2
    · rw [vkax_bv64_ofInt_toInt hc64]; exact hcB.1
    · rw [vkax_bv64_ofInt_toInt hc64]; exact hcB.2
    · rw [vkax_bv64_ofInt_toInt hd64]; exact hdB.1
    · rw [vkax_bv64_ofInt_toInt hd64]; exact hdB.2
    · rw [vkax_bv64_ofInt_toInt ha64, vkax_bv64_ofInt_toInt hb64,
          vkax_bv64_ofInt_toInt hc64, vkax_bv64_ofInt_toInt hd64] at hIff hOk
      rw [← hFindEq] at hIff hOk; exact hHold.val rc m' hIff hOk hBad
  · intro _J _hJ
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [wp_jnz]; refine ⟨fun hVNe => ?_, fun hV0 => ?_⟩
    · dsimp only [Arg.val] at hVNe; rw [decide_eq_true_iff] at hVNe
      have hVRo := hVRo0 hVNe
      floop_inv
        (inv := fun (i, ()) ml =>
          m = ml ∧ i.toNat ≤ verts.length ∧
          vkaxScanVertsOrig? verts nd.a nd.b nd.c nd.d =
            vkaxScanVertsOrig? (verts.drop i.toNat) nd.a nd.b nd.c nd.d)
        (μ := fun (i, ()) => verts.length - i.toNat)
      · fjump
        have h0n : (0 : BitVec 64).toNat = 0 := rfl
        exact ⟨rfl, by rw [h0n]; exact Nat.zero_le _, by rw [h0n]; simp⟩
      rename_i hIH hiLe hScanEq
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
      rw [BitVec.ult_eq_decide, wp_jnz]; refine ⟨fun hLt => ?_, fun hGe => ?_⟩
      · dsimp only [Arg.val] at hLt; rw [decide_eq_true_iff] at hLt
        have hiLt : i.toNat < verts.length := hLen.symm ▸ hLt
        have hiM : i * 32#64 = BitVec.ofNat 64 (32 * i.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_mul, show (32#64 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat,
            Nat.mul_comm]
        let v := verts[i.toNat]'hiLt
        rcases hVRo i.toNat hiLt with ⟨hvx64, hvy64, hvz64, hvw64, lvx, lvy, lvz, lvw⟩
        have hStep := vkax_scanVertsOrig_drop_step verts nd.a nd.b nd.c nd.d hiLt
        let vMatch : Prop :=
          v.w = 1 ∧ -vkabCoordBound ≤ v.x ∧ v.x ≤ vkabCoordBound ∧
          -vkabCoordBound ≤ v.y ∧ v.y ≤ vkabCoordBound ∧
          -vkabCoordBound ≤ v.z ∧ v.z ≤ vkabCoordBound ∧
          nd.a * v.x + nd.b * v.y + nd.c * v.z + nd.d = 0
        apply wp_join_group (ts := []) (P := fun () mK => m = mK ∧ ¬ vMatch)
        · rintro _Jk ⟨⟩ _ ⟨rfl, hNo⟩
          apply vkax_wp_add64; dsimp only [Arg.val]
          have hi1 : (i + 1 : BitVec 64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by unfold vkabMaxCount at hNvMax; omega)]
          rw [wp_jump]; apply hIH (i + 1, ()) m (by rw [hi1]; omega)
          refine ⟨rfl, by rw [hi1]; omega, ?_⟩
          rw [hScanEq, hStep]; dsimp only [vMatch, v] at hNo; simp only [hNo, ite_false, hi1]
        · intro _Jk _hJk
          apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
          rw [show (i * 32 : BitVec 64) = i * 32#64 from rfl, hiM,
              show (vPtr + BitVec.ofNat 64 (32 * i.toNat) + 24 : BitVec 64) =
                   vPtr + BitVec.ofNat 64 (32 * i.toNat) + 24#64 from rfl]
          apply vkax_wp_load64 (vkax_load_from_eq hMem0 lvw)
          apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
          rw [wp_jnz]; refine ⟨fun hW1 => ?_, fun hWNe1 => ?_⟩
          · dsimp only [Arg.val] at hW1; rw [decide_eq_true_iff] at hW1
            have hvwEq : v.w = 1 := by
              have := congrArg BitVec.toInt hW1; rw [vkax_bv64_ofInt_toInt hvw64] at this
              exact this
            apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
            rw [show (i * 32 : BitVec 64) = i * 32#64 from rfl, hiM]
            apply vkax_wp_load64 (vkax_load_from_eq hMem0 lvx)
            apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
            rw [show (i * 32 : BitVec 64) = i * 32#64 from rfl, hiM,
                show (vPtr + BitVec.ofNat 64 (32 * i.toNat) + 8 : BitVec 64) = vPtr +
                  BitVec.ofNat 64 (32 * i.toNat) + 8#64 from rfl]
            apply vkax_wp_load64 (vkax_load_from_eq hMem0 lvy)
            apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
            rw [show (i * 32 : BitVec 64) = i * 32#64 from rfl, hiM,
                show (vPtr + BitVec.ofNat 64 (32 * i.toNat) + 16 : BitVec 64) = vPtr +
                  BitVec.ofNat 64 (32 * i.toNat) + 16#64 from rfl]
            apply vkax_wp_load64 (vkax_load_from_eq hMem0 lvz)
            apply wp_join_group (ts := []) (P := fun () mK => m = mK ∧ ¬ vMatch)
            · rintro _Jk2 ⟨⟩ _ ⟨rfl, hNo⟩
              change wp Γ Q X (Expr.jump _Jk PUnit.unit) m
              rw [wp_jump]; exact _hJk () m ⟨rfl, hNo⟩
            · intro _Jk2 _hJk2
              apply vkax_wp_add64; apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
              rw [wp_jnz]; refine ⟨fun hVxOk => ?_, fun hVxBad => ?_⟩
              · dsimp only [Arg.val] at hVxOk
                have hvxB : -vkabCoordBound ≤ v.x ∧ v.x ≤ vkabCoordBound :=
                  (vkax_bv64_ule_shift_iff hvx64 (B := 16384) (by decide)).mp hVxOk
                apply vkax_wp_add64; apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
                rw [wp_jnz]; refine ⟨fun hVyOk => ?_, fun hVyBad => ?_⟩
                · dsimp only [Arg.val] at hVyOk
                  have hvyB : -vkabCoordBound ≤ v.y ∧ v.y ≤ vkabCoordBound :=
                    (vkax_bv64_ule_shift_iff hvy64 (B := 16384) (by decide)).mp hVyOk
                  apply vkax_wp_add64; apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
                  rw [wp_jnz]; refine ⟨fun hVzOk => ?_, fun hVzBad => ?_⟩
                  · dsimp only [Arg.val] at hVzOk
                    have hvzB : -vkabCoordBound ≤ v.z ∧ v.z ≤ vkabCoordBound :=
                      (vkax_bv64_ule_shift_iff hvz64 (B := 16384) (by decide)).mp hVzOk
                    apply vkax_wp_mul64; apply vkax_wp_mul64; apply vkax_wp_add64
                    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64
                    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
                    have hDotEq : BitVec.ofInt 64 nd.a * BitVec.ofInt 64 v.x +
                      BitVec.ofInt 64 nd.b * BitVec.ofInt 64 v.y +
                        BitVec.ofInt 64 nd.c * BitVec.ofInt 64 v.z + BitVec.ofInt 64 nd.d =
                        BitVec.ofInt 64 (nd.a * v.x + nd.b * v.y + nd.c * v.z + nd.d) := by
                      rw [vkax_bv64_ofInt_mul, vkax_bv64_ofInt_mul, vkax_bv64_ofInt_mul,
                          vkax_bv64_ofInt_add, vkax_bv64_ofInt_add, vkax_bv64_ofInt_add]
                    have hDot64 : vkabInI64 (nd.a * v.x + nd.b * v.y + nd.c * v.z + nd.d) := by
                      have h1 := vkax_int_mul_bound (bx := 262144) (by_ := 16384) haB hvxB
                      have h2 := vkax_int_mul_bound (bx := 262144) (by_ := 16384) hbB hvyB
                      have h3 := vkax_int_mul_bound (bx := 262144) (by_ := 16384) hcB hvzB
                      unfold bsp3dPlaneDBound at hdB; unfold vkabInI64; omega
                    rw [hDotEq, wp_jnz]
                    refine ⟨fun hOn => ?_, fun hOff => ?_⟩
                    · dsimp only [Arg.val] at hOn; rw [decide_eq_true_iff] at hOn
                      have hOnZ : nd.a * v.x + nd.b * v.y + nd.c * v.z + nd.d = 0 := by
                        have := congrArg BitVec.toInt hOn; rw [vkax_bv64_ofInt_toInt hDot64] at this
                        exact this
                      have hM : vMatch :=
                        ⟨hvwEq, hvxB.1, hvxB.2, hvyB.1, hvyB.2, hvzB.1, hvzB.2, hOnZ⟩
                      have hRes : vkaxFindPlaneOrig? verts nd.a nd.b nd.c nd.d = some (v.x, v.y,
                        v.z) := by
                        unfold vkaxFindPlaneOrig?; rw [hScanEq, hStep]; dsimp only [vMatch, v] at hM
                        rw [vkax_ite_t hM]
                      obtain ⟨w0, w1, w2, hmU⟩ := vkax_word64Slots_3_unpack hMem
                      rw [show outPtr + 16#64 + 8#64 = outPtr + 24#64 by rw [BitVec.add_assoc]; rfl,
                          show outPtr + 16#64 + 16#64 = outPtr +
                            32#64 by rw [BitVec.add_assoc]; rfl] at hmU
                      apply vkax_wp_add64; dsimp only [Arg.val]
                      rw [show (outPtr + 16 : BitVec 64) = outPtr + 16#64 from rfl]
                      refine vkax_wp_store64_cell (fperm% hmU : (cell64 (outPtr + 16#64) w0 ⋆
                        _) m) fun m1 hm1 => ?_
                      apply vkax_wp_add64; dsimp only [Arg.val]
                      rw [show (outPtr + 24 : BitVec 64) = outPtr + 24#64 from rfl]
                      refine vkax_wp_store64_cell (fperm% hm1 : (cell64 (outPtr + 24#64) w1 ⋆
                        _) m1) fun m2 hm2 => ?_
                      apply vkax_wp_add64; dsimp only [Arg.val]
                      rw [show (outPtr + 32 : BitVec 64) = outPtr + 32#64 from rfl]
                      refine vkax_wp_store64_cell (fperm% hm2 : (cell64 (outPtr + 32#64) w2 ⋆
                        _) m2) fun m3 hm3 => ?_
                      have hV3 := vkax_stepVec3_of_stores (p := outPtr + 16#64) (v :=
                        ⟨v.x, v.y, v.z⟩) hvx64 hvy64 hvz64 (by
                        rw [show outPtr + 16#64 + 8#64 = outPtr +
                          24#64 by rw [BitVec.add_assoc]; rfl,
                            show outPtr + 16#64 + 16#64 = outPtr +
                              32#64 by rw [BitVec.add_assoc]; rfl]; fperm hm3)
                      exact hHold.val 1#64 m3 (by rw [hRes]; simp) (fun _ =>
                        by rw [hRes]; exact hV3) (fun h => absurd rfl h)
                    · dsimp only [Arg.val] at hOff; rw [decide_eq_false_iff_not] at hOff
                      rw [wp_jump]
                      exact _hJk2 () m ⟨rfl, fun h => hOff (by rw [h.2.2.2.2.2.2.2]; rfl)⟩
                  · dsimp only [Arg.val] at hVzBad
                    have hNot : ¬ (-vkabCoordBound ≤ v.z ∧ v.z ≤ vkabCoordBound) := fun h => by
                      have h0 := (vkax_bv64_ule_shift_iff hvz64 (B := 16384) (by decide)).mpr h
                      change BitVec.ule (BitVec.ofInt 64 v.z +
                        BitVec.ofNat 64 16384) (BitVec.ofNat 64 (2 * 16384)) = false at hVzBad
                      rw [h0] at hVzBad; exact Bool.noConfusion hVzBad
                    rw [wp_jump]
                    exact _hJk2 () m ⟨rfl, fun h => hNot ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩⟩
                · dsimp only [Arg.val] at hVyBad
                  have hNot : ¬ (-vkabCoordBound ≤ v.y ∧ v.y ≤ vkabCoordBound) := fun h => by
                    have h0 := (vkax_bv64_ule_shift_iff hvy64 (B := 16384) (by decide)).mpr h
                    change BitVec.ule (BitVec.ofInt 64 v.y +
                      BitVec.ofNat 64 16384) (BitVec.ofNat 64 (2 * 16384)) = false at hVyBad
                    rw [h0] at hVyBad; exact Bool.noConfusion hVyBad
                  rw [wp_jump]; exact _hJk2 () m ⟨rfl, fun h => hNot ⟨h.2.2.2.1, h.2.2.2.2.1⟩⟩
              · dsimp only [Arg.val] at hVxBad
                have hNot : ¬ (-vkabCoordBound ≤ v.x ∧ v.x ≤ vkabCoordBound) := fun h => by
                  have h0 := (vkax_bv64_ule_shift_iff hvx64 (B := 16384) (by decide)).mpr h
                  change BitVec.ule (BitVec.ofInt 64 v.x +
                    BitVec.ofNat 64 16384) (BitVec.ofNat 64 (2 * 16384)) = false at hVxBad
                  rw [h0] at hVxBad; exact Bool.noConfusion hVxBad
                rw [wp_jump]; exact _hJk2 () m ⟨rfl, fun h => hNot ⟨h.2.1, h.2.2.1⟩⟩
          · dsimp only [Arg.val] at hWNe1; rw [decide_eq_false_iff_not] at hWNe1
            rw [wp_jump]; exact _hJk () m ⟨rfl, fun h => hWNe1 (by rw [h.1]; rfl)⟩
      · dsimp only [Arg.val] at hGe; rw [decide_eq_false_iff_not] at hGe
        have hiEq : i.toNat = verts.length := by omega
        rw [hiEq, List.drop_length] at hScanEq
        rw [wp_jump]; exact _hJ () m ⟨rfl, hScanEq⟩
    · dsimp only [Arg.val] at hV0; rw [decide_eq_false_iff_not, Classical.not_not] at hV0
      have hV0' : vPtr = 0#64 := hV0
      rw [wp_jump]; exact _hJ () m ⟨rfl, by rw [hNullV hV0']; rfl⟩

/-! ## 5. Axiom Guards (`100% #assert_std3`) -/

#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_surfFrameOnly_join_orig
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_surfFrameOnly_to_slot
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_build_plane_frame_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_find_orig_axis_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_find_plane_orig_wp

end LeanQbe.T.Examples.BRep.Proofs
