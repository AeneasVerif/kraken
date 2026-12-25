/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Spec.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAutonomousCoreMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAutonomousCoreWp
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
# VKernelCad3DAutonomousCollectYWp — Tier-1 WP Proof for Function `26` (`collect_fiber_y`)

100% Tier-1 full functional `Γ`-parametric FrameCalc V2.10 (`framecalc.check true`,
`framecalc.foldPk true`, `<= std3`, `0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`)
WP proof for `26. brep_vkcad3d_collect_fiber_y` (`vkCad3d_collect_fiber_y_wp`), plus
reusable fail-closed support-preloop and `i64` push helpers shared with `CollectZWp`/`FiberWp`.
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
open LeanQbe.T.Examples.BRep.Src.VKernelCad3D
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable `i64` Overflow-Guarded Push & Quadric Arithmetic Helpers -/

public theorem vkCad3d_surfValid_bounds {s : VkabSurfModel} (hv : VkabSurfValid s) :
    s.surfId < 2 ^ 32 ∧ s.kind ≤ vkabSurfTorus ∧ 1 ≤ s.frameScale ∧ s.frameScale ≤ 1024 ∧
    (-16384 : Int) ≤ s.cx ∧ s.cx ≤ 16384 ∧ (-16384 : Int) ≤ s.cy ∧ s.cy ≤ 16384 ∧
    (-16384 : Int) ≤ s.cz ∧ s.cz ≤ 16384 ∧
    (-1024 : Int) ≤ s.ux ∧ s.ux ≤ 1024 ∧ (-1024 : Int) ≤ s.uy ∧ s.uy ≤ 1024 ∧
    (-1024 : Int) ≤ s.uz ∧ s.uz ≤ 1024 ∧
    (-1024 : Int) ≤ s.vx ∧ s.vx ≤ 1024 ∧ (-1024 : Int) ≤ s.vy ∧ s.vy ≤ 1024 ∧
    (-1024 : Int) ≤ s.vz ∧ s.vz ≤ 1024 ∧
    (-1024 : Int) ≤ s.wx ∧ s.wx ≤ 1024 ∧ (-1024 : Int) ≤ s.wy ∧ s.wy ≤ 1024 ∧
    (-1024 : Int) ≤ s.wz ∧ s.wz ≤ 1024 ∧
    (-16384 : Int) ≤ s.r1 ∧ s.r1 ≤ 16384 ∧ (-16384 : Int) ≤ s.r2 ∧ s.r2 ≤ 16384 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, _⟩ := hv
  unfold vkabInCoord vkabCoordBound vkabInFrame vkabFrameScaleMax vkabFrameScaleMaxI at *
  exact ⟨h1, h2, h3, h4, h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, h8.1, h8.2, h9.1, h9.2,
    h10.1, h10.2, h11.1, h11.2, h12.1, h12.2, h13.1, h13.2, h14.1, h14.2, h15.1, h15.2,
    h16.1, h16.2, h17.1, h17.2, h18.1, h18.2⟩

public theorem vkCad3d_int_abs_mul_le {a b A B : Int}
    (ha : -A ≤ a ∧ a ≤ A) (hb : -B ≤ b ∧ b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have h1 : a.natAbs ≤ A.natAbs := by omega
  have h2 : b.natAbs ≤ B.natAbs := by omega
  have h3 := Nat.mul_le_mul h1 h2
  have h4 : (a * b).natAbs ≤ A.natAbs * B.natAbs := by rw [Int.natAbs_mul]; exact h3
  have h5 : ((A.natAbs * B.natAbs : Nat) : Int) = A * B := by
    rw [Int.natCast_mul, Int.natAbs_of_nonneg (by omega), Int.natAbs_of_nonneg (by omega)]
  have h6 : ((a * b).natAbs : Int) ≤ A * B := by rw [← h5]; exact Int.ofNat_le.mpr h4
  omega

public theorem vkCad3d_zroot_in_i64 {v : Int}
    (hv : -vkCad3dZRootBound ≤ v ∧ v ≤ vkCad3dZRootBound) : vkCad3dInI64 v := by
  unfold vkCad3dInI64 vkCad3dZRootBound at *; omega

public theorem vkCad3d_floorDiv_abs_le (num : Int) {den : Nat} (hden : 0 < den)
    (hlo : -(2 ^ 60 : Int) ≤ num) (hhi : num ≤ 2 ^ 60) :
    -(2 ^ 60 : Int) - 1 ≤ vkCad3dFloorDiv num den ∧ vkCad3dFloorDiv num den ≤ 2 ^ 60 := by
  have hf := vkCad3d_floor_div_exact num hden
  have hq1 := hf.2.1; have hq2 := hf.2.2
  have hdn : (1 : Int) ≤ (den : Int) := Int.ofNat_le.mpr hden
  constructor
  · apply Classical.byContradiction; intro hlt
    have hge : (2 ^ 60 : Int) + 1 ≤ -(vkCad3dFloorDiv num den + 1) := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right hge (by omega : (0 : Int) ≤ (den : Int))
    have hmul2 := Int.mul_le_mul_of_nonneg_left hdn (by omega : (0 : Int) ≤ (2 ^ 60 : Int) + 1)
    have hneg : (-(vkCad3dFloorDiv num den + 1)) * (den : Int) =
        -((vkCad3dFloorDiv num den + 1) * (den : Int)) := Int.neg_mul ..
    omega
  · apply Classical.byContradiction; intro hgt
    have hge : (2 ^ 60 : Int) + 1 ≤ vkCad3dFloorDiv num den := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right hge (by omega : (0 : Int) ≤ (den : Int))
    have hmul2 := Int.mul_le_mul_of_nonneg_left hdn (by omega : (0 : Int) ≤ (2 ^ 60 : Int) + 1)
    omega

public theorem vkCad3d_quadCeilHalf_le {d : Nat} (hd : d < 2 ^ 40) :
    vkCad3dQuadCeilHalf d ≤ 2 ^ 20 + 2 := by
  have hsq := vkCad3d_isqrt64_exact (Nat.lt_trans hd (by decide))
  have hrtLe : vkCad3dIsqrt64 d ≤ 2 ^ 20 := by
    apply Classical.byContradiction; intro hgt
    have h1 : 2 ^ 20 + 1 ≤ vkCad3dIsqrt64 d := by omega
    have h2 := Nat.mul_le_mul h1 h1
    omega
  unfold vkCad3dQuadCeilHalf; dsimp only; split <;> omega

private theorem vkCad3d_bv64_quadCeilHalf_aux (d rt : Nat)
    (hd64 : d < 2 ^ 64) (hrt32 : rt < 2 ^ 32) (hsq : rt * rt ≤ d) :
    let rtBv := BitVec.ofNat 64 rt
    let dBv := BitVec.ofNat 64 d
    (if rtBv * rtBv ≠ dBv ∨ (rtBv &&& 1#64) ≠ 0#64 then (rtBv + 2#64) >>> (1 : Nat)
     else rtBv >>> (1 : Nat)) =
      BitVec.ofNat 64 (if rt * rt = d ∧ rt % 2 = 0 then rt / 2 else (rt + 2) / 2) := by
  have hrt64 : rt < 2 ^ 64 := Nat.lt_trans hrt32 (Nat.pow_lt_pow_right (by omega) (by omega))
  have hrt2_64 : rt + 2 < 2 ^ 64 := by
    have h32 : 2 ^ 32 + 2 < 2 ^ 64 := by omega
    omega
  have hrtSqLt : rt * rt < 2 ^ 64 := Nat.lt_of_le_of_lt hsq hd64
  have hMulEq : BitVec.ofNat 64 rt * BitVec.ofNat 64 rt = BitVec.ofNat 64 (rt * rt) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, vkCad3d_bv64_ofNat_toNat hrt64, vkCad3d_bv64_ofNat_toNat hrtSqLt,
      Nat.mod_eq_of_lt hrtSqLt]
  have hAnd1 : (BitVec.ofNat 64 rt &&& 1#64).toNat = rt % 2 := by
    rw [BitVec.toNat_and, vkCad3d_bv64_ofNat_toNat hrt64,
      show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
  have hShr0 : (BitVec.ofNat 64 rt >>> (1 : Nat)) = BitVec.ofNat 64 (rt / 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, vkCad3d_bv64_ofNat_toNat hrt64,
      Nat.shiftRight_eq_div_pow, Nat.pow_one,
      vkCad3d_bv64_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hrt64)]
  have hShr2 : ((BitVec.ofNat 64 rt + 2#64) >>> (1 : Nat)) = BitVec.ofNat 64 ((rt + 2) / 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, vkCad3d_bv64_ofNat_toNat hrt64,
      show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt hrt2_64,
      Nat.shiftRight_eq_div_pow, Nat.pow_one,
      vkCad3d_bv64_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hrt2_64)]
  have hCondIff : (BitVec.ofNat 64 rt * BitVec.ofNat 64 rt = BitVec.ofNat 64 d ∧
      (BitVec.ofNat 64 rt &&& 1#64) = 0#64) ↔ (rt * rt = d ∧ rt % 2 = 0) := by
    rw [hMulEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by have := congrArg BitVec.toNat h1
                rw [vkCad3d_bv64_ofNat_toNat hrtSqLt, vkCad3d_bv64_ofNat_toNat hd64] at this
                exact this,
             by have := congrArg BitVec.toNat h2; rw [hAnd1] at this; exact this⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1], BitVec.eq_of_toNat_eq (by rw [hAnd1, h2]; rfl)⟩
  dsimp only
  by_cases hC : rt * rt = d ∧ rt % 2 = 0
  · have hC' := hCondIff.mpr hC
    have hNeg : ¬ (BitVec.ofNat 64 rt * BitVec.ofNat 64 rt ≠ BitVec.ofNat 64 d ∨
        (BitVec.ofNat 64 rt &&& 1#64) ≠ 0#64) :=
      fun h => h.elim (fun a => a hC'.1) (fun b => b hC'.2)
    simp only [hC, hNeg, ↓reduceIte]; exact hShr0
  · have hOr : BitVec.ofNat 64 rt * BitVec.ofNat 64 rt ≠ BitVec.ofNat 64 d ∨
        (BitVec.ofNat 64 rt &&& 1#64) ≠ 0#64 := by
      apply Classical.byContradiction; intro h
      have h1 : BitVec.ofNat 64 rt * BitVec.ofNat 64 rt = BitVec.ofNat 64 d :=
        Classical.byContradiction fun hn => h (Or.inl hn)
      have h2 : (BitVec.ofNat 64 rt &&& 1#64) = 0#64 :=
        Classical.byContradiction fun hn => h (Or.inr hn)
      exact hC (hCondIff.mp ⟨h1, h2⟩)
    simp only [hC, hOr, ↓reduceIte]; exact hShr2

public theorem vkCad3d_bv64_quadCeilHalf {d : Int} (hdPos : 0 < d) (hdLt : d < 2 ^ 40) :
    let rtBv := BitVec.ofNat 64 (vkCad3dIsqrt64 d.natAbs)
    let dBv := BitVec.ofInt 64 d
    let h0 := rtBv >>> (1 : Nat)
    let hBv := if rtBv * rtBv ≠ dBv ∨ (rtBv &&& 1#64) ≠ 0#64
      then (rtBv + 2#64) >>> (1 : Nat) else h0
    hBv = BitVec.ofNat 64 (vkCad3dQuadCeilHalf d.natAbs) ∧
    (vkCad3dQuadCeilHalf d.natAbs : Int) ≤ 2 ^ 20 + 2 := by
  have hdN : d.natAbs < 2 ^ 40 := by omega
  have hd64 : d.natAbs < 2 ^ 64 := Nat.lt_trans hdN (Nat.pow_lt_pow_right (by omega) (by omega))
  have hsq := vkCad3d_isqrt64_exact hd64
  have hdBvEq : BitVec.ofInt 64 d = BitVec.ofNat 64 d.natAbs := by
    have h := BitVec.ofInt_natCast 64 d.natAbs; rwa [Int.natAbs_of_nonneg (by omega)] at h
  refine ⟨?_, Int.ofNat_le.mpr (vkCad3d_quadCeilHalf_le hdN)⟩
  rw [hdBvEq]; unfold vkCad3dQuadCeilHalf
  exact vkCad3d_bv64_quadCeilHalf_aux d.natAbs (vkCad3dIsqrt64 d.natAbs) hd64 hsq.2.2 hsq.1

private theorem cy_in_zroot_bv_iff {v : Int} (hv : vkCad3dInI64 v) :
    ((BitVec.ofInt 64 v).toNat + 16383) % 2 ^ 64 ≤ 32766 ↔
      (-vkCad3dZRootBound ≤ v ∧ v ≤ vkCad3dZRootBound) := by
  have h := vkCad3d_bv64_shift_le_iff hv (B := 16383) (by decide)
  simpa [vkCad3dZRootBound] using h

private theorem cy_step_ok {yOutPtr cntBv : BitVec 64} {acc : List Int} (v : Int) {yCap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hCnt : cntBv.toNat = acc.length) (hLt : acc.length < yCap) (hCap60 : yCap < 2 ^ 60)
    (hm : (VkCad3dI64ArrayAt yOutPtr (acc ++ [v]) ⋆
           VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * (acc.length + 1)))
             (yCap - (acc.length + 1)) ⋆ R) m) :
    (cntBv + 1#64).toNat = (acc ++ [v]).length ∧ (acc ++ [v]).length ≤ yCap ∧
    (VkCad3dI64ArrayAt yOutPtr (acc ++ [v]) ⋆
     VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * (acc ++ [v]).length))
       (yCap - (acc ++ [v]).length) ⋆ R) m := by
  have h1 := vkCad3d_bv64_add1_toNat (x := cntBv) (by omega)
  refine ⟨by rw [show (1#64 : BitVec 64) = 1 from rfl, h1, hCnt]; simp, by simp; omega,
    by simpa only [List.length_append, List.length_singleton] using hm⟩

private theorem cy_ovf_ret {yOutPtr : BitVec 64} {pref ys acc tail : List Int} {yCap : Nat}
    {supp : Prop} {R : Mem 64 → Prop} {m m0 : Mem 64} {Q : Post [i64]}
    (hSupp : supp)
    (hQ : ∀ (rc : BitVec 64) (m' : Mem 64),
      (¬ supp → rc = 18446744073709551614#64 → m' = m0 → Q (rc, ()) m') ∧
      (supp → pref.length + ys.length ≤ yCap → rc = BitVec.ofNat 64 (pref.length + ys.length) →
        (VkCad3dI64ArrayAt yOutPtr (pref ++ ys) ⋆
         VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * (pref.length + ys.length)))
           (yCap - (pref.length + ys.length)) ⋆ R) m' → Q (rc, ()) m') ∧
      (supp → yCap < pref.length + ys.length → rc = 18446744073709551615#64 →
        (VkCad3dWord64Slots yOutPtr yCap ⋆ R) m' → Q (rc, ()) m'))
    (hEq : acc ++ tail = pref ++ ys) (hLenPos : 0 < tail.length)
    (hFull : acc.length = yCap)
    (hm : (VkCad3dI64ArrayAt yOutPtr acc ⋆
           VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * acc.length))
             (yCap - acc.length) ⋆ R) m) :
    Q (18446744073709551615#64, ()) m := by
  have hTot : acc.length + tail.length = pref.length + ys.length := by
    have := congrArg List.length hEq; simpa using this
  have hOvf : yCap < pref.length + ys.length := by omega
  have hmS := vkCad3d_i64Arr_slots_join hm
  rw [Nat.add_sub_of_le (by omega)] at hmS
  exact (hQ 18446744073709551615#64 m).2.2 hSupp hOvf rfl hmS

private theorem cy_surf_loads {sPtr : BitVec 64} {s : VkabSurfModel} {m : Mem 64}
    (hs : VkCad3dSurfRoAt sPtr s m) :
    VkCad3dSurfInRange s ∧
    loadVal m i32 (sPtr + 4#64) = some (BitVec.ofNat 32 s.kind) ∧
    loadVal m i64 (sPtr + 16#64) = some (BitVec.ofInt 64 s.cx) ∧
    loadVal m i64 (sPtr + 24#64) = some (BitVec.ofInt 64 s.cy) ∧
    loadVal m i64 (sPtr + 56#64) = some (BitVec.ofInt 64 s.uz) ∧
    loadVal m i64 (sPtr + 80#64) = some (BitVec.ofInt 64 s.vz) ∧
    loadVal m i64 (sPtr + 88#64) = some (BitVec.ofInt 64 s.wx) ∧
    loadVal m i64 (sPtr + 96#64) = some (BitVec.ofInt 64 s.wy) ∧
    loadVal m i64 (sPtr + 104#64) = some (BitVec.ofInt 64 s.wz) ∧
    loadVal m i64 (sPtr + 112#64) = some (BitVec.ofInt 64 s.r1) ∧
    loadVal m i64 (sPtr + 120#64) = some (BitVec.ofInt 64 s.r2) := by
  obtain ⟨hr, _, l1, _, l2, l3, _, _, _, l4, _, _, l5, l6, l7, l8, l9, l10⟩ := hs
  exact ⟨hr, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩

private theorem cy_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h

private theorem cy_surfRo_frame {m m' : Mem 64} {F : Mem 64 → Prop} {p : Val i64}
    {s : VkabSurfModel} (hFr : (Eq m ⋆ F) m') (h : VkCad3dSurfRoAt p s m) :
    VkCad3dSurfRoAt p s m' := by
  obtain ⟨hr, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16⟩ := h
  exact ⟨hr, loadVal_frame hFr l0, loadVal_frame hFr l1, loadVal_frame hFr l2,
    loadVal_frame hFr l3, loadVal_frame hFr l4, loadVal_frame hFr l5, loadVal_frame hFr l6,
    loadVal_frame hFr l7, loadVal_frame hFr l8, loadVal_frame hFr l9, loadVal_frame hFr l10,
    loadVal_frame hFr l11, loadVal_frame hFr l12, loadVal_frame hFr l13, loadVal_frame hFr l14,
    loadVal_frame hFr l15, loadVal_frame hFr l16⟩

private theorem cy_nodeRo_frame {m m' : Mem 64} {F : Mem 64 → Prop} {p : Val i64}
    {nd : VkabCsgNodeModel} (hFr : (Eq m ⋆ F) m') (h : VkCad3dCsgNodeRoAt p nd m) :
    VkCad3dCsgNodeRoAt p nd m' := by
  obtain ⟨h0, h1, h2, h3, h4, h5, l0, l1, l2, l3, l4, l5⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, loadVal_frame hFr l0, loadVal_frame hFr l1,
    loadVal_frame hFr l2, loadVal_frame hFr l3, loadVal_frame hFr l4, loadVal_frame hFr l5⟩

/-! ## 2. Reusable C0 Sub-Expression WP Helpers (Pre-Loop, Push, Quadric) -/

/-- Exact lowered C0 AST of the fail-closed torus / tilted-cone pre-loop shared by
`collect_fiber_y` (`26`) and `collect_cell_z` (`28`). -/
@[expose] public def vkCad3dAutoSuppPreLoopExpr (sPtr nsBv : Val i64)
    (k : Expr Val (fun ts => Cont ts) [i64]) : Expr Val (fun ts => Cont ts) [i64] :=
  let hc : Ty.bool = i64.mask := rfl
  .group (fun Js => Blocks.cons (fun (p : Tup Val [i64]) =>
    .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool hc,
            args := (.var p.1, .var nsBv, ()) } fun p2 =>
    .jnz (.var p2.1)
      (.let_ { sig := [i64, i64], code := .mul i64, args := (.var p.1, .imm 128, ()) } fun p3 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var sPtr, .var p3.1, ()) } fun p4 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var p4.1, .imm 4, ()) } fun p5 =>
       .load i32 (.var p5.1) fun ld =>
       .let_ { sig := [i32], code := .zext 32 64, args := (.var ld, ()) } fun p6 =>
       .let_ { sig := [i32], code := .zext 32 64, args := (.imm 4, ()) } fun p7 =>
       .let_ { sig := [i64, i64], code := .cmp .uge i64 .bool hc,
               args := (.var p6.1, .var p7.1, ()) } fun p8 =>
       .jnz (.var p8.1) (.ret (.imm 18446744073709551614, ()))
         (.group (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.var p.1, .imm 1, ()) } fun pn =>
            .jump Js.1 (.var pn.1, ())) Blocks.nil) fun Js2 =>
          .let_ { sig := [i32], code := .zext 32 64, args := (.imm 2, ()) } fun p9 =>
          .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool hc,
                  args := (.var p6.1, .var p9.1, ()) } fun p10 =>
          .jnz (.var p10.1)
            (.let_ { sig := [i64, i64], code := .mul i64,
                     args := (.var p.1, .imm 128, ()) } fun p11 =>
             .let_ { sig := [i64, i64], code := .add i64,
                     args := (.var sPtr, .var p11.1, ()) } fun p12 =>
             .let_ { sig := [i64, i64], code := .add i64,
                     args := (.var p12.1, .imm 56, ()) } fun p13 =>
             .load i64 (.var p13.1) fun ldUz =>
             .let_ { sig := [i64, i64], code := .cmp .ne i64 .bool hc,
                     args := (.var ldUz, .imm 0, ()) } fun p14 =>
             .jnz (.var p14.1) (.ret (.imm 18446744073709551614, ()))
               (.let_ { sig := [i64, i64], code := .mul i64,
                        args := (.var p.1, .imm 128, ()) } fun p15 =>
                .let_ { sig := [i64, i64], code := .add i64,
                        args := (.var sPtr, .var p15.1, ()) } fun p16 =>
                .let_ { sig := [i64, i64], code := .add i64,
                        args := (.var p16.1, .imm 80, ()) } fun p17 =>
                .load i64 (.var p17.1) fun ldVz =>
                .let_ { sig := [i64, i64], code := .cmp .ne i64 .bool hc,
                        args := (.var ldVz, .imm 0, ()) } fun p18 =>
                .jnz (.var p18.1) (.ret (.imm 18446744073709551614, ()))
                  (.jump Js2.1 ())))
            (.jump Js2.1 ())))
      k) Blocks.nil) fun Js => .jump Js.1 (.imm 0, ())

public theorem vkCad3d_auto_supp_preloop_wp {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {sPtr : Val i64} {sol : VkabSolidDescModel}
    {k : Expr Val (fun ts => Cont ts) [i64]}
    (hNs64 : sol.surfs.length < 2 ^ 64)
    (hSs : ∀ (i : Nat) (hi : i < sol.surfs.length),
      VkCad3dSurfRoAt (sPtr + BitVec.ofNat 64 (128 * i)) (sol.surfs[i]'hi) m)
    (hUnsup : vkCad3dAutoSolidSupported sol ≠ true →
      Q (18446744073709551614#64, ()) m)
    (hSupp : vkCad3dAutoSolidSupported sol = true → wp Γ Q X k m) :
    wp Γ Q X (vkCad3dAutoSuppPreLoopExpr sPtr (BitVec.ofNat 64 sol.surfs.length) k) m := by
  dsimp only [vkCad3dAutoSuppPreLoopExpr]
  floop_inv
    (inv := fun (uBv, ()) mU =>
      uBv.toNat ≤ sol.surfs.length ∧
      VkCad3dHold (m = mU ∧
        ∀ (j : Nat) (hj : j < uBv.toNat) (hjS : j < sol.surfs.length),
          vkCad3dAutoSurfSupported (sol.surfs[j]'hjS) = true))
    (μ := fun (uBv, ()) => sol.surfs.length - uBv.toNat)
  · fjump
    exact ⟨Nat.zero_le _, ⟨rfl, fun _ hj _ => by
      rw [show (0 : BitVec 64).toNat = 0 from rfl] at hj; omega⟩⟩
  · rename_i mU ihU huLe hHold
    rcases hHold.val with ⟨rfl, hPrev⟩; c0_hfast_nogrp
    · have huLt : uBv.toNat < sol.surfs.length := by
        rw [Nat.mod_eq_of_lt hNs64] at hc; exact hc
      have hu1 := vkCad3d_bv64_add1_toNat (x := uBv) (by omega)
      let s := sol.surfs[uBv.toNat]'huLt
      obtain ⟨hSrRg, lKind, _, _, lUz, lVz, _, _, _, _, _⟩ := cy_surf_loads (hSs uBv.toNat huLt)
      have hPS : sPtr + uBv * 128#64 = sPtr + BitVec.ofNat 64 (128 * uBv.toNat) :=
        vkCad3d_bv64_mul_off sPtr uBv 128
      rw [← hPS] at lKind lUz lVz
      have hk32 : s.kind < 2 ^ 32 := hSrRg.2.1
      have hKZ : BitVec.setWidth 64 (BitVec.ofNat 32 s.kind) = BitVec.ofNat 64 s.kind := by
        apply BitVec.eq_of_toNat_eq
        rw [vkCad3d_bv32_zext64_toNat s.kind hk32, vkCad3d_bv64_ofNat_toNat (by omega)]
      have hNotSolid : vkCad3dAutoSurfSupported s = false →
          vkCad3dAutoSolidSupported sol ≠ true := fun hf ht => by
        have hAll := List.all_eq_true.mp ht s (List.getElem_mem huLt)
        rw [hf] at hAll; cases hAll
      apply vkCad3d_wp_load32 lKind; c0_hfast_nogrp
      · have hGe4 : vkabSurfTorus ≤ s.kind := by
          have : s.kind % 2 ^ 32 % 2 ^ 64 = s.kind := by
            rw [Nat.mod_eq_of_lt hk32, Nat.mod_eq_of_lt (by omega)]
          unfold vkabSurfTorus; dsimp only [s] at this ⊢; omega
        have hF : vkCad3dAutoSurfSupported s = false := by
          unfold vkCad3dAutoSurfSupported vkabSurfTorus at *
          simp only [decide_eq_false (by omega : ¬ s.kind < 4), Bool.false_and]
        exact hUnsup (hNotSolid hF)
      · have hLt4 : s.kind < 4 := by
          have : s.kind % 2 ^ 32 % 2 ^ 64 = s.kind := by
            rw [Nat.mod_eq_of_lt hk32, Nat.mod_eq_of_lt (by omega)]
          dsimp only [s] at this ⊢; omega
        apply wp_join_group (ts := []) (P := fun () m' =>
          m' = m ∧ vkCad3dAutoSurfSupported s = true)
        · rintro _J ⟨⟩ m' ⟨rfl, hOkS⟩
          dsimp only [Blocks.get_here]; c0_hfast_nogrp
          apply ihU _ _ (by dsimp only; rw [hu1]; omega); dsimp only; rw [hu1]
          refine ⟨by omega, ⟨rfl, fun j hj hjS => ?_⟩⟩
          by_cases hlt : j < uBv.toNat
          · exact hPrev j hlt hjS
          · have hEq : j = uBv.toNat := by omega
            subst hEq; exact hOkS
        · intro _J hJ; c0_hfast_nogrp
          · rw [hKZ] at hc
            have hK2 : s.kind = vkabSurfCone := by
              have := congrArg BitVec.toNat hc
              rw [vkCad3d_bv64_ofNat_toNat (by omega)] at this; exact this
            apply vkCad3d_wp_load64 lUz; c0_hfast_nogrp
            · have huzNe : s.uz ≠ 0 := fun h0 => hc (by rw [h0]; rfl)
              have hF : vkCad3dAutoSurfSupported s = false := by
                unfold vkCad3dAutoSurfSupported; simp [hK2, huzNe]
              exact hUnsup (hNotSolid hF)
            · have huz0 : s.uz = 0 := (vkCad3d_bv64_ofInt_eq_iff
                hSrRg.2.2.2.2.2.2.2.2.1 (by unfold vkCad3dInI64; omega)).mp hc
              apply vkCad3d_wp_load64 lVz; c0_hfast_nogrp
              · have hvzNe : s.vz ≠ 0 := fun h0 => hc (by rw [h0]; rfl)
                have hF : vkCad3dAutoSurfSupported s = false := by
                  unfold vkCad3dAutoSurfSupported; simp [hK2, hvzNe]
                exact hUnsup (hNotSolid hF)
              · have hvz0 : s.vz = 0 := (vkCad3d_bv64_ofInt_eq_iff
                  hSrRg.2.2.2.2.2.2.2.2.2.2.2.1 (by unfold vkCad3dInI64; omega)).mp hc
                exact hJ () m
                  ⟨rfl, by unfold vkCad3dAutoSurfSupported; simp [hK2, huz0, hvz0,
                    vkabSurfCone, vkabSurfTorus]⟩
          · rw [hKZ] at hc
            have hKNe2 : s.kind ≠ vkabSurfCone := fun h2 => hc (by rw [h2])
            exact hJ () m ⟨rfl, by unfold vkCad3dAutoSurfSupported; simp [hLt4, hKNe2]⟩
    · have huEq : uBv.toNat = sol.surfs.length := by
        rw [Nat.mod_eq_of_lt hNs64] at hc; omega
      have hAllOk : vkCad3dAutoSolidSupported sol = true := by
        unfold vkCad3dAutoSolidSupported; rw [List.all_eq_true]
        intro s hs; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
        exact hPrev j (by omega) hj
      exact hSupp hAllOk

/-- Exact lowered C0 AST of `if ((u64)v + 16383 <= 32766) { if (cnt >= cap) return ovf;
out[cnt] = v; cnt++; }`, shared by `CollectYWp` (`ovf = -1`) and `FiberWp` (`ovf = 5`). -/
@[expose] public def vkCad3dPushI64Expr (v outPtr capBv cntBv ovfRet : Val i64)
    (k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]) : Expr Val (fun ts => Cont ts) [i64] :=
  let hc : Ty.bool = i64.mask := rfl
  .group (fun _ => Blocks.cons k Blocks.nil) fun Js =>
    .let_ { sig := [i64, i64], code := .add i64, args := (.var v, .imm 16383, ()) } fun p1 =>
    .let_ { sig := [i64, i64], code := .cmp .ule i64 .bool hc,
            args := (.var p1.1, .imm 32766, ()) } fun p2 =>
    .jnz (.var p2.1)
      (.let_ { sig := [i64, i64], code := .cmp .uge i64 .bool hc,
               args := (.var cntBv, .var capBv, ()) } fun p3 =>
       .jnz (.var p3.1) (.ret (.imm ovfRet, ()))
         (.let_ { sig := [i64, i64], code := .mul i64,
                  args := (.var cntBv, .imm 8, ()) } fun p4 =>
          .let_ { sig := [i64, i64], code := .add i64,
                  args := (.var outPtr, .var p4.1, ()) } fun p5 =>
          .store (.var v) (.var p5.1)
            (.let_ { sig := [i64, i64], code := .add i64,
                     args := (.var cntBv, .imm 1, ()) } fun p6 =>
             .jump Js.1 (.var p6.1, ()))))
      (.jump Js.1 (.var cntBv, ()))

public theorem vkCad3d_push_i64_wp {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {outPtr capBv cntBv ovfRet : Val i64} {v : Int} {acc : List Int} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]}
    (hvRg : vkCad3dInI64 v) (hCnt : cntBv.toNat = acc.length)
    (hAccLe : acc.length ≤ capBv.toNat) (hCap60 : capBv.toNat < 2 ^ 60)
    (hm : (VkCad3dI64ArrayAt outPtr acc ⋆
           VkCad3dWord64Slots (outPtr + BitVec.ofNat 64 (8 * acc.length))
             (capBv.toNat - acc.length) ⋆ R) m)
    (hOvf : -vkCad3dZRootBound ≤ v ∧ v ≤ vkCad3dZRootBound →
      acc.length = capBv.toNat → Q (ovfRet, ()) m)
    (hCont : ∀ (c' : Val i64) (m' : Mem 64),
      c'.toNat = (acc ++ vkCad3dPushIfInZRoot v).length →
      (acc ++ vkCad3dPushIfInZRoot v).length ≤ capBv.toNat →
      (VkCad3dI64ArrayAt outPtr (acc ++ vkCad3dPushIfInZRoot v) ⋆
       VkCad3dWord64Slots (outPtr + BitVec.ofNat 64 (8 * (acc ++ vkCad3dPushIfInZRoot v).length))
         (capBv.toNat - (acc ++ vkCad3dPushIfInZRoot v).length) ⋆ R) m' →
      wp Γ Q X (k (c', ())) m') :
    wp Γ Q X (vkCad3dPushI64Expr (BitVec.ofInt 64 v) outPtr capBv cntBv ovfRet k) m := by
  dsimp only [vkCad3dPushI64Expr]
  apply wp_join_group (ts := [i64]) (P := fun (c', ()) m' =>
    let acc' := acc ++ vkCad3dPushIfInZRoot v
    c'.toNat = acc'.length ∧ acc'.length ≤ capBv.toNat ∧
    (VkCad3dI64ArrayAt outPtr acc' ⋆
     VkCad3dWord64Slots (outPtr + BitVec.ofNat 64 (8 * acc'.length))
       (capBv.toNat - acc'.length) ⋆ R) m')
  · rintro _J ⟨c', ⟨⟩⟩ m' ⟨hC', hL', hm'⟩
    dsimp only [Blocks.get_here]; exact hCont c' m' hC' hL' hm'
  · intro _J hJ; c0_hfast_nogrp
    · rename_i hcIn
      exact hOvf ((cy_in_zroot_bv_iff hvRg).mp hcIn) (by omega)
    · rename_i hcIn
      have hIn := (cy_in_zroot_bv_iff hvRg).mp hcIn
      have hPush : vkCad3dPushIfInZRoot v = [v] := by
        unfold vkCad3dPushIfInZRoot; simp only [hIn, and_self, ↓reduceIte]
      have hLt : acc.length < capBv.toNat := by omega
      obtain ⟨sOk, hm'⟩ := vkCad3d_i64Arr_push_slot v hCnt hLt hvRg hm
      apply vkCad3d_wp_store64 sOk; c0_hfast_nogrp
      exact hJ (cntBv + 1#64, ()) _
        (by dsimp only; rw [hPush]; exact cy_step_ok v hCnt hLt hCap60 hm')
    · have hOut : ¬ (-vkCad3dZRootBound ≤ v ∧ v ≤ vkCad3dZRootBound) :=
        fun hb => hc ((cy_in_zroot_bv_iff hvRg).mpr hb)
      have hPush : vkCad3dPushIfInZRoot v = [] := by
        unfold vkCad3dPushIfInZRoot; simp only [hOut, ↓reduceIte]
      exact hJ (cntBv, ()) m ⟨by rw [hPush]; simpa using hCnt,
        by rw [hPush]; simpa using hAccLe, by rw [hPush]; simpa using hm⟩

private def cyPushCyExpr (sPtr yOutPtr yCapBv cntBv : Val i64)
    (k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]) : Expr Val (fun ts => Cont ts) [i64] :=
  let hc : Ty.bool = i64.mask := rfl
  .group (fun _ => Blocks.cons k Blocks.nil) fun Js =>
    .let_ { sig := [i64, i64], code := .add i64, args := (.var sPtr, .imm 24, ()) } fun p1 =>
    .load i64 (.var p1.1) fun ld1 =>
    .let_ { sig := [i64, i64], code := .add i64, args := (.var ld1, .imm 16383, ()) } fun p2 =>
    .let_ { sig := [i64, i64], code := .cmp .ule i64 .bool hc,
            args := (.var p2.1, .imm 32766, ()) } fun p3 =>
    .jnz (.var p3.1)
      (.let_ { sig := [i64, i64], code := .cmp .uge i64 .bool hc,
               args := (.var cntBv, .var yCapBv, ()) } fun p4 =>
       .jnz (.var p4.1) (.ret (.imm 18446744073709551615, ()))
         (.let_ { sig := [i64, i64], code := .mul i64,
                  args := (.var cntBv, .imm 8, ()) } fun p5 =>
          .let_ { sig := [i64, i64], code := .add i64,
                  args := (.var yOutPtr, .var p5.1, ()) } fun p6 =>
          .let_ { sig := [i64, i64], code := .add i64,
                  args := (.var sPtr, .imm 24, ()) } fun p7 =>
          .load i64 (.var p7.1) fun ld2 =>
          .store (.var ld2) (.var p6.1)
            (.let_ { sig := [i64, i64], code := .add i64,
                     args := (.var cntBv, .imm 1, ()) } fun p8 =>
             .jump Js.1 (.var p8.1, ()))))
      (.jump Js.1 (.var cntBv, ()))

private theorem cy_push_cy_wp {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {sPtr yOutPtr yCapBv cntBv : Val i64} {cy : Int} {acc : List Int} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]}
    (lCy : loadVal m i64 (sPtr + 24#64) = some (BitVec.ofInt 64 cy))
    (hCyRg : vkCad3dInI64 cy) (hCnt : cntBv.toNat = acc.length)
    (hAccLe : acc.length ≤ yCapBv.toNat) (hCap60 : yCapBv.toNat < 2 ^ 60)
    (hm : (VkCad3dI64ArrayAt yOutPtr acc ⋆
           VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * acc.length))
             (yCapBv.toNat - acc.length) ⋆ R) m)
    (hOvf : -vkCad3dZRootBound ≤ cy ∧ cy ≤ vkCad3dZRootBound →
      acc.length = yCapBv.toNat → Q (18446744073709551615#64, ()) m)
    (hCont : ∀ (c' : Val i64) (m' : Mem 64),
      c'.toNat = (acc ++ vkCad3dPushIfInZRoot cy).length →
      (acc ++ vkCad3dPushIfInZRoot cy).length ≤ yCapBv.toNat →
      (VkCad3dI64ArrayAt yOutPtr (acc ++ vkCad3dPushIfInZRoot cy) ⋆
       VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * (acc ++ vkCad3dPushIfInZRoot cy).length))
         (yCapBv.toNat - (acc ++ vkCad3dPushIfInZRoot cy).length) ⋆ R) m' →
      wp Γ Q X (k (c', ())) m') :
    wp Γ Q X (cyPushCyExpr sPtr yOutPtr yCapBv cntBv k) m := by
  dsimp only [cyPushCyExpr]
  apply wp_join_group (ts := [i64]) (P := fun (c', ()) m' =>
    let acc' := acc ++ vkCad3dPushIfInZRoot cy
    c'.toNat = acc'.length ∧ acc'.length ≤ yCapBv.toNat ∧
    (VkCad3dI64ArrayAt yOutPtr acc' ⋆
     VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * acc'.length))
       (yCapBv.toNat - acc'.length) ⋆ R) m')
  · rintro _J ⟨c', ⟨⟩⟩ m' ⟨hC', hL', hm'⟩
    dsimp only [Blocks.get_here]; exact hCont c' m' hC' hL' hm'
  · intro _J hJ; c0_hfast_nogrp
    apply vkCad3d_wp_load64 lCy; c0_hfast_nogrp
    · rename_i hcIn
      exact hOvf ((cy_in_zroot_bv_iff hCyRg).mp hcIn) (by omega)
    · rename_i hcIn
      have hIn := (cy_in_zroot_bv_iff hCyRg).mp hcIn
      have hPush : vkCad3dPushIfInZRoot cy = [cy] := by
        unfold vkCad3dPushIfInZRoot; simp only [hIn, and_self, ↓reduceIte]
      have hLt : acc.length < yCapBv.toNat := by omega
      apply vkCad3d_wp_load64 lCy
      obtain ⟨sOk, hm'⟩ := vkCad3d_i64Arr_push_slot cy hCnt hLt hCyRg hm
      apply vkCad3d_wp_store64 sOk; c0_hfast_nogrp
      exact hJ (cntBv + 1#64, ()) _
        (by dsimp only; rw [hPush]; exact cy_step_ok cy hCnt hLt hCap60 hm')
    · have hOut : ¬ (-vkCad3dZRootBound ≤ cy ∧ cy ≤ vkCad3dZRootBound) :=
        fun hb => hc ((cy_in_zroot_bv_iff hCyRg).mpr hb)
      have hPush : vkCad3dPushIfInZRoot cy = [] := by
        unfold vkCad3dPushIfInZRoot; simp only [hOut, ↓reduceIte]
      exact hJ (cntBv, ()) m ⟨by rw [hPush]; simpa using hCnt,
        by rw [hPush]; simpa using hAccLe, by rw [hPush]; simpa using hm⟩

private def cyQuadYExpr (sPtr d4Bv yOutPtr yCapBv cntBv : Val i64)
    (k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]) : Expr Val (fun ts => Cont ts) [i64] :=
  let hc : Ty.bool = i64.mask := rfl
  .group (fun _ => Blocks.cons k Blocks.nil) fun Js =>
    .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool hc,
            args := (.var d4Bv, .imm 0, ()) } fun p7 =>
    .jnz (.var p7.1)
      (cyPushCyExpr sPtr yOutPtr yCapBv cntBv fun p => .jump Js.1 (.var p.1, ()))
      (.group (fun _ => Blocks.cons (fun (p : Tup Val [i64]) => .jump Js.1 (.var p.1, ()))
         Blocks.nil) fun Js2 =>
       .let_ { sig := [i64, i64], code := .cmp .sgt i64 .bool hc,
               args := (.var d4Bv, .imm 0, ()) } fun p8 =>
       .jnz (.var p8.1)
         (.call (as := [i64]) (bs := [i64]) "brep_vkcad3d_isqrt64" (.var d4Bv, ()) fun p9 =>
          .let_ { sig := [i64, i64], code := .lshr i64,
                  args := (.var p9.1, .imm 1, ()) } fun p10 =>
          .group (fun _ => Blocks.cons (fun (p11 : Tup Val [i64]) =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.var sPtr, .imm 24, ()) } fun p12 =>
            .load i64 (.var p12.1) fun ld1 =>
            .let_ { sig := [i64, i64], code := .sub i64,
                    args := (.var ld1, .var p11.1, ()) } fun p13 =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.var sPtr, .imm 24, ()) } fun p14 =>
            .load i64 (.var p14.1) fun ld2 =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.var ld2, .var p11.1, ()) } fun p15 =>
            vkCad3dPushI64Expr p13.1 yOutPtr yCapBv cntBv 18446744073709551615#64 fun c1 =>
              vkCad3dPushI64Expr p15.1 yOutPtr yCapBv c1.1 18446744073709551615#64 fun c2 =>
                .jump Js2.1 (.var c2.1, ())) Blocks.nil) fun Jh =>
            .group (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
              .let_ { sig := [i64, i64], code := .add i64,
                      args := (.var p9.1, .imm 2, ()) } fun pa =>
              .let_ { sig := [i64, i64], code := .lshr i64,
                      args := (.var pa.1, .imm 1, ()) } fun pb =>
              .jump Jh.1 (.var pb.1, ())) Blocks.nil) fun Js3 =>
              .let_ { sig := [i64, i64], code := .mul i64,
                      args := (.var p9.1, .var p9.1, ()) } fun pm =>
              .let_ { sig := [i64, i64], code := .cmp .ne i64 .bool hc,
                      args := (.var pm.1, .var d4Bv, ()) } fun pn =>
              .jnz (.var pn.1) (.jump Js3.1 ())
                (.let_ { sig := [i64, i64], code := .and i64,
                         args := (.var p9.1, .imm 1, ()) } fun po =>
                 .let_ { sig := [i64, i64], code := .cmp .ne i64 .bool hc,
                         args := (.var po.1, .imm 0, ()) } fun pq =>
                 .jnz (.var pq.1) (.jump Js3.1 ()) (.jump Jh.1 (.var p10.1, ()))))
         (.jump Js2.1 (.var cntBv, ())))

private def cyQuadYRes (cy d4 : Int) : List Int :=
  if d4 < 0 then [] else if d4 = 0 then vkCad3dPushIfInZRoot cy
  else let h : Int := (vkCad3dQuadCeilHalf d4.natAbs : Int)
    vkCad3dPushIfInZRoot (cy - h) ++ vkCad3dPushIfInZRoot (cy + h)

private theorem cy_quad_y_wp {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    (hSqrt : Γ.Has "brep_vkcad3d_isqrt64" vkCad3dIsqrt64Spec)
    {sPtr yOutPtr yCapBv cntBv : Val i64} {cy d4 : Int} {acc : List Int} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]}
    (lCy : loadVal m i64 (sPtr + 24#64) = some (BitVec.ofInt 64 cy))
    (hCyB : (-16384 : Int) ≤ cy ∧ cy ≤ 16384)
    (hD4B : -(2 ^ 35 : Int) ≤ d4 ∧ d4 ≤ 2 ^ 35)
    (hCnt : cntBv.toNat = acc.length)
    (hAccLe : acc.length ≤ yCapBv.toNat) (hCap60 : yCapBv.toNat < 2 ^ 60)
    (hm : (VkCad3dI64ArrayAt yOutPtr acc ⋆
           VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * acc.length))
             (yCapBv.toNat - acc.length) ⋆ R) m)
    (hOvf : ∀ (cur : List Int) (mC : Mem 64) (extra : List Int),
      cur ++ extra = acc ++ cyQuadYRes cy d4 → 0 < extra.length → cur.length = yCapBv.toNat →
      (VkCad3dI64ArrayAt yOutPtr cur ⋆
       VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * cur.length))
         (yCapBv.toNat - cur.length) ⋆ R) mC → Q (18446744073709551615#64, ()) mC)
    (hCont : ∀ (c' : Val i64) (m' : Mem 64),
      c'.toNat = (acc ++ cyQuadYRes cy d4).length →
      (acc ++ cyQuadYRes cy d4).length ≤ yCapBv.toNat →
      (VkCad3dI64ArrayAt yOutPtr (acc ++ cyQuadYRes cy d4) ⋆
       VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * (acc ++ cyQuadYRes cy d4).length))
         (yCapBv.toNat - (acc ++ cyQuadYRes cy d4).length) ⋆ R) m' → wp Γ Q X (k (c', ())) m') :
    wp Γ Q X (cyQuadYExpr sPtr (BitVec.ofInt 64 d4) yOutPtr yCapBv cntBv k) m := by
  dsimp only [cyQuadYExpr]
  apply wp_join_group (ts := [i64]) (P := fun (c', ()) m' =>
    c'.toNat = (acc ++ cyQuadYRes cy d4).length ∧ (acc ++ cyQuadYRes cy d4).length ≤ yCapBv.toNat ∧
    (VkCad3dI64ArrayAt yOutPtr (acc ++ cyQuadYRes cy d4) ⋆
     VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * (acc ++ cyQuadYRes cy d4).length))
       (yCapBv.toNat - (acc ++ cyQuadYRes cy d4).length) ⋆ R) m')
  · rintro _J ⟨c', ⟨⟩⟩ m' ⟨hC', hL', hm'⟩
    dsimp only [Blocks.get_here]; exact hCont c' m' hC' hL' hm'
  · intro _J hJ; c0_hfast_nogrp
    · have hd0 : d4 = 0 := (vkCad3d_bv64_ofInt_eq_iff (by unfold vkCad3dInI64; omega)
        (by unfold vkCad3dInI64; omega)).mp hc
      have hRes0 : cyQuadYRes cy d4 = vkCad3dPushIfInZRoot cy := by simp [cyQuadYRes, hd0]
      exact cy_push_cy_wp lCy (by unfold vkCad3dInI64; omega) hCnt hAccLe hCap60 hm
        (fun hIn hFull => by
          have hP : vkCad3dPushIfInZRoot cy = [cy] := by
            unfold vkCad3dPushIfInZRoot; simp only [hIn, and_self, ↓reduceIte]
          exact hOvf acc m [cy] (by rw [hRes0, hP]) (by simp) hFull hm)
        (fun c' m' hC' hL' hm' => by
          c0_hfast_nogrp; exact hJ (c', ()) m' (by rw [hRes0]; exact ⟨hC', hL', hm'⟩))
    · have hdNe : d4 ≠ 0 := fun h0 => hc (by rw [h0]; rfl)
      apply wp_join_group (ts := [i64]) (P := fun (c', ()) m' =>
        c'.toNat = (acc ++ cyQuadYRes cy d4).length ∧
        (acc ++ cyQuadYRes cy d4).length ≤ yCapBv.toNat ∧
        (VkCad3dI64ArrayAt yOutPtr (acc ++ cyQuadYRes cy d4) ⋆
         VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * (acc ++ cyQuadYRes cy d4).length))
           (yCapBv.toNat - (acc ++ cyQuadYRes cy d4).length) ⋆ R) m')
      · rintro _J' ⟨c', ⟨⟩⟩ m' hP; dsimp only [Blocks.get_here]; exact hJ (c', ()) m' hP
      intro _J hJ; c0_hfast_nogrp
      · have hdPos : 0 < d4 := (vkCad3d_bv64_slt_iff (by unfold vkCad3dInI64; omega)
          (by unfold vkCad3dInI64; omega)).mp hc
        have hD4ToNat : (BitVec.ofInt 64 d4).toNat = d4.natAbs := by
          rw [show d4 = (d4.natAbs : Int) by omega, BitVec.ofInt_natCast,
            vkCad3d_bv64_ofNat_toNat (by omega)]; simp only [Int.natAbs_natCast]
        refine ⟨(fun (rtBv, ()) m1 =>
            m = m1 ∧ rtBv = BitVec.ofNat 64 (vkCad3dIsqrt64 d4.natAbs)),
          (fun _ _ _ _ => False),
          hSqrt _ _ _ _ (by
            dsimp only [vals, Arg.val, vkCad3dIsqrt64Spec]; rw [hD4ToNat]; exact ⟨rfl, rfl⟩),
          ?_, fun _ _ _ _ h => h.elim⟩
        rintro ⟨rtBv, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
        obtain ⟨hHVal, hHBnd⟩ := vkCad3d_bv64_quadCeilHalf hdPos (by omega)
        let h : Int := (vkCad3dQuadCeilHalf d4.natAbs : Int)
        have hResP : cyQuadYRes cy d4 =
            vkCad3dPushIfInZRoot (cy - h) ++ vkCad3dPushIfInZRoot (cy + h) := by
          unfold cyQuadYRes; simp only [show ¬ d4 < 0 by omega, hdNe, ↓reduceIte]; rfl
        have hHBvInt : BitVec.ofNat 64 (vkCad3dQuadCeilHalf d4.natAbs) = BitVec.ofInt 64 h :=
          (BitVec.ofInt_natCast 64 _).symm
        apply wp_join_group (ts := [i64])
          (P := fun (hBv, ()) m2 => m = m2 ∧ hBv = BitVec.ofInt 64 h)
        · rintro _Jh ⟨hBv, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
          dsimp only [Blocks.get_here]
          apply vkCad3d_wp_load64 lCy; c0_hfast_nogrp
          apply vkCad3d_wp_load64 lCy; c0_hfast_nogrp
          rw [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_add]
          exact vkCad3d_push_i64_wp (by unfold vkCad3dInI64; omega) hCnt hAccLe hCap60 hm
            (fun hIn0 hFull => by
              have hP0 : vkCad3dPushIfInZRoot (cy - h) = [cy - h] := by
                unfold vkCad3dPushIfInZRoot; simp only [hIn0, and_self, ↓reduceIte]
              exact hOvf acc m ([cy - h] ++ vkCad3dPushIfInZRoot (cy + h))
                (by rw [hResP, hP0]) (by simp) hFull hm)
            (fun c1 m3 hc1 hl1 hm3 =>
              vkCad3d_push_i64_wp (by unfold vkCad3dInI64; omega) hc1 hl1 hCap60 hm3
                (fun hIn1 hFull => by
                  have hP1 : vkCad3dPushIfInZRoot (cy + h) = [cy + h] := by
                    unfold vkCad3dPushIfInZRoot; simp only [hIn1, and_self, ↓reduceIte]
                  exact hOvf (acc ++ vkCad3dPushIfInZRoot (cy - h)) m3 [cy + h]
                    (by rw [hResP, hP1, List.append_assoc]) (by simp) hFull hm3)
                (fun c2 m4 hc2 hl2 hm4 => by
                  c0_hfast_nogrp
                  exact hJ (c2, ()) m4 (by rw [hResP, ← List.append_assoc]; exact ⟨hc2, hl2, hm4⟩)))
        · intro _Jh hJh; c0_hfast_nogrp
          apply wp_join_group (ts := [])
            (P := fun () m2 => m = m2 ∧
              (BitVec.ofNat 64 (vkCad3dIsqrt64 d4.natAbs) *
               BitVec.ofNat 64 (vkCad3dIsqrt64 d4.natAbs) ≠ BitVec.ofInt 64 d4 ∨
               (BitVec.ofNat 64 (vkCad3dIsqrt64 d4.natAbs) &&& 1#64) ≠ 0#64))
          · rintro _Js ⟨⟩ m2 ⟨rfl, hOr⟩
            dsimp only [Blocks.get_here]; c0_hfast_nogrp
            simp only [hOr, ↓reduceIte] at hHVal
            exact hJh _ m ⟨rfl, hHVal.trans hHBvInt⟩
          · intro _Js hJs; c0_hfast_nogrp
            · exact hJs () m ⟨rfl, Or.inl hc⟩
            · exact hJs () m ⟨rfl, Or.inr hc⟩
            · rename_i hEqSq
              have hNotOr : ¬ (BitVec.ofNat 64 (vkCad3dIsqrt64 d4.natAbs) *
                  BitVec.ofNat 64 (vkCad3dIsqrt64 d4.natAbs) ≠ BitVec.ofInt 64 d4 ∨
                  (BitVec.ofNat 64 (vkCad3dIsqrt64 d4.natAbs) &&& 1#64) ≠ 0#64) :=
                fun h => h.elim (fun a => a hEqSq) (fun b => b hc)
              simp only [hNotOr, ↓reduceIte] at hHVal
              exact hJh _ m ⟨rfl, hHVal.trans hHBvInt⟩
      · have hdNeg : d4 < 0 := by
          have hF := vkCad3d_bv64_slt_false (a := 0) (b := d4)
            (by unfold vkCad3dInI64; omega) (by unfold vkCad3dInI64; omega) hc
          omega
        have hResN : cyQuadYRes cy d4 = [] := by simp [cyQuadYRes, hdNeg]
        exact hJ (cntBv, ()) m ⟨by rw [hResN]; simpa using hCnt,
          by rw [hResN]; simpa using hAccLe, by rw [hResN]; simpa using hm⟩

private theorem cy_fdiv_spec {n : Int} {d : Nat} {m : Mem 64}
    (hnB : -(2 ^ 60 : Int) ≤ n ∧ n ≤ 2 ^ 60) (hdLt : d < 2 ^ 60) :
    vkCad3dFloorDivSpec (BitVec.ofInt 64 n, BitVec.ofNat 64 d, ()) m
      (fun (yBv, ()) m1 => m = m1 ∧ yBv = BitVec.ofInt 64 (vkCad3dFloorDiv n d))
      (fun _ _ _ _ => False) := by
  have hnRg : vkCad3dInI64 n := by unfold vkCad3dInI64; omega
  refine ⟨by rw [vkCad3d_bv64_ofInt_toInt hnRg]; omega,
    by rw [vkCad3d_bv64_ofInt_toInt hnRg]; omega, rfl, ?_⟩
  rw [vkCad3d_bv64_ofInt_toInt hnRg, vkCad3d_bv64_ofNat_toNat (by omega)]

private def cyAbsDenExpr (rdBv : Val i64)
    (k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]) : Expr Val (fun ts => Cont ts) [i64] :=
  let hc : Ty.bool = i64.mask := rfl
  .group (fun _ => Blocks.cons k Blocks.nil) fun Js =>
    .let_ { sig := [i64, i64], code := .cmp .slt i64 .bool hc,
            args := (.var rdBv, .imm 0, ()) } fun p1 =>
    .jnz (.var p1.1)
      (.let_ { sig := [i64, i64], code := .sub i64,
               args := (.imm 0, .var rdBv, ()) } fun p2 => .jump Js.1 (.var p2.1, ()))
      (.jump Js.1 (.var rdBv, ()))

private theorem cy_abs_den_wp {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64} {rd : Int}
    {k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]}
    (hRdB : -(2 ^ 50 : Int) ≤ rd ∧ rd ≤ 2 ^ 50)
    (hK : wp Γ Q X (k (BitVec.ofNat 64 (if rd < 0 then (-rd).natAbs else rd.natAbs), ())) m) :
    wp Γ Q X (cyAbsDenExpr (BitVec.ofInt 64 rd) k) m := by
  let denN := if rd < 0 then (-rd).natAbs else rd.natAbs
  dsimp only [cyAbsDenExpr]
  apply wp_join_group (ts := [i64]) (P := fun (dB, ()) m1 => m = m1 ∧ dB = BitVec.ofNat 64 denN)
  · rintro _J ⟨dB, ⟨⟩⟩ m1 ⟨rfl, rfl⟩; dsimp only [Blocks.get_here]; exact hK
  · intro _J hJ; c0_hfast_nogrp
    · have hNeg : rd < 0 := (vkCad3d_bv64_slt_iff (by unfold vkCad3dInI64; omega)
        (by unfold vkCad3dInI64; omega)).mp hc
      refine hJ _ m ⟨rfl, ?_⟩; simp only [denN, hNeg, ↓reduceIte]
      rw [vkCad3d_bv64_neg_ofInt rd, show -rd = ((-rd).natAbs : Int) by omega,
        BitVec.ofInt_natCast]; simp only [Int.natAbs_natCast]
    · have hNn : ¬ rd < 0 := vkCad3d_bv64_slt_false (by unfold vkCad3dInI64; omega)
        (by unfold vkCad3dInI64; omega) hc
      refine hJ _ m ⟨rfl, ?_⟩; simp only [denN, hNn, ↓reduceIte]
      rw [show rd = (rd.natAbs : Int) by omega, BitVec.ofInt_natCast]
      simp only [Int.natAbs_natCast]

private def cyNorm1FdivPushExpr (rdBv rnBv yOutPtr yCapBv cntBv : Val i64)
    (k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]) : Expr Val (fun ts => Cont ts) [i64] :=
  let hc : Ty.bool = i64.mask := rfl
  .group (fun _ => Blocks.cons (fun (p : Tup Val [i64, i64]) =>
    .call (as := [i64, i64]) (bs := [i64]) "brep_vkcad3d_floor_div"
      (.var p.1, .var p.2.1, ()) fun y0 =>
    vkCad3dPushI64Expr y0.1 yOutPtr yCapBv cntBv 18446744073709551615#64 k) Blocks.nil) fun Js =>
    .let_ { sig := [i64, i64], code := .cmp .slt i64 .bool hc,
            args := (.var rdBv, .imm 0, ()) } fun p1 =>
    .jnz (.var p1.1)
      (.let_ { sig := [i64, i64], code := .sub i64, args := (.imm 0, .var rnBv, ()) } fun p2 =>
       .let_ { sig := [i64, i64], code := .sub i64, args := (.imm 0, .var rdBv, ()) } fun p3 =>
       .jump Js.1 (.var p2.1, .var p3.1, ()))
      (.jump Js.1 (.var rnBv, .var rdBv, ()))

private def cyNorm1Val (rd rn : Int) : Int :=
  vkCad3dFloorDiv (if rd < 0 then -rn else rn) (if rd < 0 then (-rd).natAbs else rd.natAbs)

private theorem cy_norm1_fdiv_push_wp {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    (hFdiv : Γ.Has "brep_vkcad3d_floor_div" vkCad3dFloorDivSpec)
    {yOutPtr yCapBv cntBv : Val i64} {rd rn : Int} {acc : List Int} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]}
    (hRdNe : rd ≠ 0) (hRdB : -(2 ^ 50 : Int) ≤ rd ∧ rd ≤ 2 ^ 50)
    (hRnB : -(2 ^ 55 : Int) ≤ rn ∧ rn ≤ 2 ^ 55)
    (hCnt : cntBv.toNat = acc.length)
    (hAccLe : acc.length ≤ yCapBv.toNat) (hCap60 : yCapBv.toNat < 2 ^ 60)
    (hm : (VkCad3dI64ArrayAt yOutPtr acc ⋆
           VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * acc.length))
             (yCapBv.toNat - acc.length) ⋆ R) m)
    (hOvf : -vkCad3dZRootBound ≤ cyNorm1Val rd rn ∧ cyNorm1Val rd rn ≤ vkCad3dZRootBound →
      acc.length = yCapBv.toNat → Q (18446744073709551615#64, ()) m)
    (hCont : ∀ (c' : Val i64) (m' : Mem 64),
      c'.toNat = (acc ++ vkCad3dPushIfInZRoot (cyNorm1Val rd rn)).length →
      (acc ++ vkCad3dPushIfInZRoot (cyNorm1Val rd rn)).length ≤ yCapBv.toNat →
      (VkCad3dI64ArrayAt yOutPtr (acc ++ vkCad3dPushIfInZRoot (cyNorm1Val rd rn)) ⋆
       VkCad3dWord64Slots
         (yOutPtr + BitVec.ofNat 64 (8 * (acc ++ vkCad3dPushIfInZRoot (cyNorm1Val rd rn)).length))
         (yCapBv.toNat - (acc ++ vkCad3dPushIfInZRoot (cyNorm1Val rd rn)).length) ⋆ R) m' →
      wp Γ Q X (k (c', ())) m') :
    wp Γ Q X (cyNorm1FdivPushExpr (BitVec.ofInt 64 rd) (BitVec.ofInt 64 rn)
      yOutPtr yCapBv cntBv k) m := by
  let numN := if rd < 0 then -rn else rn
  let denN := if rd < 0 then (-rd).natAbs else rd.natAbs
  have hNumB : -(2 ^ 60 : Int) ≤ numN ∧ numN ≤ 2 ^ 60 := by dsimp only [numN]; split <;> omega
  have hDenPos : 0 < denN := by dsimp only [denN]; split <;> omega
  have hDenLt : denN < 2 ^ 60 := by dsimp only [denN]; split <;> omega
  dsimp only [cyNorm1FdivPushExpr]
  apply wp_join_group (ts := [i64, i64])
    (P := fun (nB, dB, ()) m1 => m = m1 ∧ nB = BitVec.ofInt 64 numN ∧ dB = BitVec.ofNat 64 denN)
  · rintro _J ⟨nB, dB, ⟨⟩⟩ m1 ⟨rfl, rfl, rfl⟩
    dsimp only [Blocks.get_here]; c0_hfast_nogrp
    refine ⟨_, (fun _ _ _ _ => False),
      hFdiv _ _ _ _ (by dsimp only [vals, Arg.val]; exact cy_fdiv_spec hNumB hDenLt),
      ?_, fun _ _ _ _ h => h.elim⟩
    rintro ⟨yvBv, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
    have hYvRg : vkCad3dInI64 (vkCad3dFloorDiv numN denN) := by
      have := vkCad3d_floorDiv_abs_le numN hDenPos hNumB.1 hNumB.2; unfold vkCad3dInI64; omega
    exact vkCad3d_push_i64_wp hYvRg hCnt hAccLe hCap60 hm hOvf hCont
  · intro _J hJ; c0_hfast_nogrp
    · have hNeg : rd < 0 := (vkCad3d_bv64_slt_iff (by unfold vkCad3dInI64; omega)
        (by unfold vkCad3dInI64; omega)).mp hc
      refine hJ _ m ⟨rfl, ?_, ?_⟩
      · simp only [numN, hNeg, ↓reduceIte]; exact vkCad3d_bv64_neg_ofInt rn
      · simp only [denN, hNeg, ↓reduceIte]
        rw [vkCad3d_bv64_neg_ofInt rd, show -rd = ((-rd).natAbs : Int) by omega,
          BitVec.ofInt_natCast]; simp only [Int.natAbs_natCast]
    · have hNn : ¬ rd < 0 := vkCad3d_bv64_slt_false (by unfold vkCad3dInI64; omega)
        (by unfold vkCad3dInI64; omega) hc
      refine hJ _ m ⟨rfl, by simp [numN, hNn], ?_⟩
      simp only [denN, hNn, ↓reduceIte]
      rw [show rd = (rd.natAbs : Int) by omega, BitVec.ofInt_natCast]
      simp only [Int.natAbs_natCast]

private def cyNorm2FdivPush2Expr (rdBv denBv n0Bv n1Bv yOutPtr yCapBv cntBv : Val i64)
    (k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]) : Expr Val (fun ts => Cont ts) [i64] :=
  let hc : Ty.bool = i64.mask := rfl
  .group (fun _ => Blocks.cons (fun (p : Tup Val [i64, i64]) =>
    .call (as := [i64, i64]) (bs := [i64]) "brep_vkcad3d_floor_div"
      (.var p.1, .var denBv, ()) fun y0 =>
    .call (as := [i64, i64]) (bs := [i64]) "brep_vkcad3d_floor_div"
      (.var p.2.1, .var denBv, ()) fun y1 =>
    vkCad3dPushI64Expr y0.1 yOutPtr yCapBv cntBv 18446744073709551615#64 fun c1 =>
      vkCad3dPushI64Expr y1.1 yOutPtr yCapBv c1.1 18446744073709551615#64 k) Blocks.nil) fun Js =>
    .let_ { sig := [i64, i64], code := .cmp .slt i64 .bool hc,
            args := (.var rdBv, .imm 0, ()) } fun p1 =>
    .jnz (.var p1.1)
      (.let_ { sig := [i64, i64], code := .sub i64, args := (.imm 0, .var n0Bv, ()) } fun p2 =>
       .let_ { sig := [i64, i64], code := .sub i64, args := (.imm 0, .var n1Bv, ()) } fun p3 =>
       .jump Js.1 (.var p2.1, .var p3.1, ()))
      (.jump Js.1 (.var n0Bv, .var n1Bv, ()))

private def cyNorm2Res (rd n0 n1 : Int) : List Int :=
  vkCad3dPushIfInZRoot (cyNorm1Val rd n0) ++ vkCad3dPushIfInZRoot (cyNorm1Val rd n1)

private theorem cy_norm2_fdiv_push2_wp {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    (hFdiv : Γ.Has "brep_vkcad3d_floor_div" vkCad3dFloorDivSpec)
    {yOutPtr yCapBv cntBv : Val i64} {rd n0 n1 : Int} {acc : List Int} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]}
    (hRdNe : rd ≠ 0) (hRdB : -(2 ^ 50 : Int) ≤ rd ∧ rd ≤ 2 ^ 50)
    (hN01B : -(2 ^ 55 : Int) ≤ n0 ∧ n0 ≤ 2 ^ 55 ∧ -(2 ^ 55 : Int) ≤ n1 ∧ n1 ≤ 2 ^ 55)
    (hCnt : cntBv.toNat = acc.length)
    (hAccLe : acc.length ≤ yCapBv.toNat) (hCap60 : yCapBv.toNat < 2 ^ 60)
    (hm : (VkCad3dI64ArrayAt yOutPtr acc ⋆
           VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * acc.length))
             (yCapBv.toNat - acc.length) ⋆ R) m)
    (hOvf : ∀ (cur : List Int) (mC : Mem 64) (extra : List Int),
      cur ++ extra = acc ++ cyNorm2Res rd n0 n1 →
      0 < extra.length → cur.length = yCapBv.toNat →
      (VkCad3dI64ArrayAt yOutPtr cur ⋆
       VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * cur.length))
         (yCapBv.toNat - cur.length) ⋆ R) mC → Q (18446744073709551615#64, ()) mC)
    (hCont : ∀ (c' : Val i64) (m' : Mem 64),
      c'.toNat = (acc ++ cyNorm2Res rd n0 n1).length →
      (acc ++ cyNorm2Res rd n0 n1).length ≤ yCapBv.toNat →
      (VkCad3dI64ArrayAt yOutPtr (acc ++ cyNorm2Res rd n0 n1) ⋆
       VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * (acc ++ cyNorm2Res rd n0 n1).length))
         (yCapBv.toNat - (acc ++ cyNorm2Res rd n0 n1).length) ⋆ R) m' →
      wp Γ Q X (k (c', ())) m') :
    wp Γ Q X (cyNorm2FdivPush2Expr (BitVec.ofInt 64 rd)
      (BitVec.ofNat 64 (if rd < 0 then (-rd).natAbs else rd.natAbs))
      (BitVec.ofInt 64 n0) (BitVec.ofInt 64 n1) yOutPtr yCapBv cntBv k) m := by
  let denN := if rd < 0 then (-rd).natAbs else rd.natAbs
  let n0' := if rd < 0 then -n0 else n0; let n1' := if rd < 0 then -n1 else n1
  have hN0'B : -(2 ^ 60 : Int) ≤ n0' ∧ n0' ≤ 2 ^ 60 := by dsimp only [n0']; split <;> omega
  have hN1'B : -(2 ^ 60 : Int) ≤ n1' ∧ n1' ≤ 2 ^ 60 := by dsimp only [n1']; split <;> omega
  have hDenPos : 0 < denN := by dsimp only [denN]; split <;> omega
  have hDenLt : denN < 2 ^ 60 := by dsimp only [denN]; split <;> omega
  dsimp only [cyNorm2FdivPush2Expr]
  apply wp_join_group (ts := [i64, i64])
    (P := fun (aB, bB, ()) m1 => m = m1 ∧ aB = BitVec.ofInt 64 n0' ∧ bB = BitVec.ofInt 64 n1')
  · rintro _J ⟨aB, bB, ⟨⟩⟩ m1 ⟨rfl, rfl, rfl⟩
    dsimp only [Blocks.get_here]; c0_hfast_nogrp
    refine ⟨_, (fun _ _ _ _ => False),
      hFdiv _ _ _ _ (by dsimp only [vals, Arg.val]; exact cy_fdiv_spec hN0'B hDenLt),
      ?_, fun _ _ _ _ h => h.elim⟩
    rintro ⟨y0B, ⟨⟩⟩ m2 ⟨rfl, rfl⟩; c0_hfast_nogrp
    refine ⟨_, (fun _ _ _ _ => False),
      hFdiv _ _ _ _ (by dsimp only [vals, Arg.val]; exact cy_fdiv_spec hN1'B hDenLt),
      ?_, fun _ _ _ _ h => h.elim⟩
    rintro ⟨y1B, ⟨⟩⟩ m3 ⟨rfl, rfl⟩
    let y0 := vkCad3dFloorDiv n0' denN; let y1 := vkCad3dFloorDiv n1' denN
    have hY0Rg : vkCad3dInI64 y0 := by
      have := vkCad3d_floorDiv_abs_le n0' hDenPos hN0'B.1 hN0'B.2; unfold vkCad3dInI64; omega
    have hY1Rg : vkCad3dInI64 y1 := by
      have := vkCad3d_floorDiv_abs_le n1' hDenPos hN1'B.1 hN1'B.2; unfold vkCad3dInI64; omega
    have hResEq : cyNorm2Res rd n0 n1 = vkCad3dPushIfInZRoot y0 ++ vkCad3dPushIfInZRoot y1 := rfl
    exact vkCad3d_push_i64_wp hY0Rg hCnt hAccLe hCap60 hm
      (fun hIn0 hFull => by
        have hP0 : vkCad3dPushIfInZRoot y0 = [y0] := by
          unfold vkCad3dPushIfInZRoot; split
          · rfl
          · exact absurd hIn0 ‹_›
        exact hOvf acc m ([y0] ++ vkCad3dPushIfInZRoot y1) (by rw [hResEq, hP0]) (by simp) hFull hm)
      (fun c1 m4 hc1 hl1 hm4 =>
        vkCad3d_push_i64_wp hY1Rg hc1 hl1 hCap60 hm4
          (fun hIn1 hFull => by
            have hP1 : vkCad3dPushIfInZRoot y1 = [y1] := by
              unfold vkCad3dPushIfInZRoot; split
              · rfl
              · exact absurd hIn1 ‹_›
            exact hOvf (acc ++ vkCad3dPushIfInZRoot y0) m4 [y1]
              (by rw [hResEq, hP1, List.append_assoc]) (by simp) hFull hm4)
          (fun c2 m5 hc2 hl2 hm5 => hCont c2 m5
            (by rw [hResEq, ← List.append_assoc]; exact hc2)
            (by rw [hResEq, ← List.append_assoc]; exact hl2)
            (by rw [hResEq, ← List.append_assoc]; exact hm5)))
  · intro _J hJ; c0_hfast_nogrp
    · have hNeg : rd < 0 := (vkCad3d_bv64_slt_iff (by unfold vkCad3dInI64; omega)
        (by unfold vkCad3dInI64; omega)).mp hc
      exact hJ _ m ⟨rfl,
        by simp only [n0', hNeg, ↓reduceIte]; exact vkCad3d_bv64_neg_ofInt n0,
        by simp only [n1', hNeg, ↓reduceIte]; exact vkCad3d_bv64_neg_ofInt n1⟩
    · have hNn : ¬ rd < 0 := vkCad3d_bv64_slt_false (by unfold vkCad3dInI64; omega)
        (by unfold vkCad3dInI64; omega) hc
      exact hJ _ m ⟨rfl, by simp [n0', hNn], by simp [n1', hNn]⟩

private def cyRadjExpr (dvalBv rtBv : Val i64)
    (k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]) : Expr Val (fun ts => Cont ts) [i64] :=
  let hc : Ty.bool = i64.mask := rfl
  .group (fun _ => Blocks.cons k Blocks.nil) fun Js =>
    .let_ { sig := [i64, i64], code := .mul i64, args := (.var rtBv, .var rtBv, ()) } fun p1 =>
    .let_ { sig := [i64, i64], code := .cmp .ne i64 .bool hc,
            args := (.var p1.1, .var dvalBv, ()) } fun p2 =>
    .jnz (.var p2.1)
      (.let_ { sig := [i64, i64], code := .add i64, args := (.var rtBv, .imm 1, ()) } fun p3 =>
       .jump Js.1 (.var p3.1, ()))
      (.jump Js.1 (.var rtBv, ()))

private def cyRadjVal (dval : Int) : Int :=
  let rt : Int := (vkCad3dIsqrt64 dval.natAbs : Int)
  if rt * rt = dval then rt else rt + 1

private theorem cy_radj_wp {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64} {dval : Int}
    {k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]}
    (hDvalB : (0 : Int) ≤ dval ∧ dval ≤ 2 ^ 52)
    (hK : (0 : Int) ≤ cyRadjVal dval ∧ cyRadjVal dval ≤ 2 ^ 27 →
      wp Γ Q X (k (BitVec.ofInt 64 (cyRadjVal dval), ())) m) :
    wp Γ Q X (cyRadjExpr (BitVec.ofInt 64 dval)
      (BitVec.ofNat 64 (vkCad3dIsqrt64 dval.natAbs)) k) m := by
  let rt : Int := (vkCad3dIsqrt64 dval.natAbs : Int)
  let rAdj : Int := if rt * rt = dval then rt else rt + 1
  have hSqD := vkCad3d_isqrt64_exact (show dval.natAbs < 2 ^ 64 by omega)
  have hRtB : (0 : Int) ≤ rt ∧ rt < 2 ^ 27 := by
    have hlt : vkCad3dIsqrt64 dval.natAbs < 2 ^ 27 := by
      apply Classical.byContradiction; intro hge
      have h1 : 2 ^ 27 ≤ vkCad3dIsqrt64 dval.natAbs := by omega
      have := Nat.mul_le_mul h1 h1; omega
    omega
  have hRadjB : (0 : Int) ≤ rAdj ∧ rAdj ≤ 2 ^ 27 := by dsimp only [rAdj]; split <;> omega
  have hSqIff : (BitVec.ofNat 64 (vkCad3dIsqrt64 dval.natAbs) *
      BitVec.ofNat 64 (vkCad3dIsqrt64 dval.natAbs) = BitVec.ofInt 64 dval) ↔
      rt * rt = dval := by
    have hM : BitVec.ofNat 64 (vkCad3dIsqrt64 dval.natAbs) *
        BitVec.ofNat 64 (vkCad3dIsqrt64 dval.natAbs) =
        BitVec.ofNat 64 (vkCad3dIsqrt64 dval.natAbs * vkCad3dIsqrt64 dval.natAbs) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, vkCad3d_bv64_ofNat_toNat (by omega),
        vkCad3d_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
    have hDEq : BitVec.ofInt 64 dval = BitVec.ofNat 64 dval.natAbs := by
      have h := BitVec.ofInt_natCast 64 dval.natAbs; rwa [Int.natAbs_of_nonneg (by omega)] at h
    rw [hM, hDEq]
    constructor
    · intro h; have hN := congrArg BitVec.toNat h
      rw [vkCad3d_bv64_ofNat_toNat (by omega), vkCad3d_bv64_ofNat_toNat (by omega)] at hN
      dsimp only [rt]; rw [← Int.natCast_mul, hN, Int.natAbs_of_nonneg (by omega)]
    · intro h; apply BitVec.eq_of_toNat_eq
      rw [vkCad3d_bv64_ofNat_toNat (by omega), vkCad3d_bv64_ofNat_toNat (by omega)]
      dsimp only [rt] at h; omega
  dsimp only [cyRadjExpr]
  apply wp_join_group (ts := [i64]) (P := fun (raBv, ()) m1 => m = m1 ∧ raBv = BitVec.ofInt 64 rAdj)
  · rintro _J ⟨raBv, ⟨⟩⟩ m1 ⟨rfl, rfl⟩; dsimp only [Blocks.get_here]; exact hK hRadjB
  · intro _J hJ; c0_hfast_nogrp
    · have hNe : rt * rt ≠ dval := fun h => hc (hSqIff.mpr h)
      refine hJ _ m ⟨rfl, ?_⟩; simp only [rAdj, hNe, ↓reduceIte]
      rw [show (1 : BitVec 64) = BitVec.ofInt 64 1 from rfl,
        show BitVec.ofNat 64 (vkCad3dIsqrt64 dval.natAbs) = BitVec.ofInt 64 rt from
          (BitVec.ofInt_natCast 64 _).symm, vkCad3d_bv64_ofInt_add]
    · have hEq : rt * rt = dval := hSqIff.mp hc
      refine hJ _ m ⟨rfl, ?_⟩; simp only [rAdj, hEq, ↓reduceIte]
      exact (BitVec.ofInt_natCast 64 _).symm

private theorem cy_d4_arith {r1 dx : Int} (hr1 : (-16384 : Int) ≤ r1 ∧ r1 ≤ 16384)
    (hdx : (-65536 : Int) ≤ dx ∧ dx ≤ 65536) :
    -(2 ^ 35 : Int) ≤ 4 * r1 * r1 - dx * dx ∧ 4 * r1 * r1 - dx * dx ≤ 2 ^ 35 ∧
    4 * BitVec.ofInt 64 r1 * BitVec.ofInt 64 r1 - BitVec.ofInt 64 dx * BitVec.ofInt 64 dx =
      BitVec.ofInt 64 (4 * r1 * r1 - dx * dx) := by
  have h1 := vkCad3d_int_abs_mul_le (A := 16384) (B := 16384) hr1 hr1
  have h2 := vkCad3d_int_abs_mul_le (A := 65536) (B := 65536) hdx hdx
  have h3 : 4 * r1 * r1 = 4 * (r1 * r1) := Int.mul_assoc ..
  refine ⟨by omega, by omega, ?_⟩
  rw [show (4 : BitVec 64) = BitVec.ofInt 64 4 from rfl, vkCad3d_bv64_ofInt_mul,
    vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_sub]

private theorem cy_dval_arith {az r1 : Int} (haz : (0 : Int) ≤ az ∧ az ≤ 2097152)
    (hr1 : (-16384 : Int) ≤ r1 ∧ r1 ≤ 16384) :
    (0 : Int) ≤ 4 * az * r1 * r1 ∧ 4 * az * r1 * r1 ≤ 2 ^ 52 ∧
    4 * BitVec.ofInt 64 az * BitVec.ofInt 64 r1 * BitVec.ofInt 64 r1 =
      BitVec.ofInt 64 (4 * az * r1 * r1) := by
  have h1 := vkCad3d_int_abs_mul_le (A := 16384) (B := 16384) hr1 hr1
  have h2 := cy_sq_nonneg r1
  have h3 := vkCad3d_int_abs_mul_le (A := 8388608) (B := 16384 * 16384)
    (a := 4 * az) (b := r1 * r1) (by omega) (by omega)
  have h4 : 4 * az * r1 * r1 = (4 * az) * (r1 * r1) := by grind
  have h5 := Int.mul_nonneg (show (0 : Int) ≤ 4 * az by omega) h2
  refine ⟨by omega, by omega, ?_⟩
  rw [show (4 : BitVec 64) = BitVec.ofInt 64 4 from rfl,
    vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_mul]

private theorem cy_lin_arith {w c x dx a : Int}
    (hw : (-1024 : Int) ≤ w ∧ w ≤ 1024) (hc : (-16384 : Int) ≤ c ∧ c ≤ 16384)
    (hx : (-1024 : Int) ≤ x ∧ x ≤ 1024) (hdx : (-65536 : Int) ≤ dx ∧ dx ≤ 65536)
    (ha : -(2 ^ 52 : Int) ≤ a ∧ a ≤ 2 ^ 52) :
    -(2 ^ 55 : Int) ≤ 2 * w * c + a - x * dx ∧ 2 * w * c + a - x * dx ≤ 2 ^ 55 ∧
    -(2 ^ 55 : Int) ≤ 2 * w * c + x * dx - a ∧ 2 * w * c + x * dx - a ≤ 2 ^ 55 ∧
    -(2 ^ 55 : Int) ≤ 2 * w * c + x * dx + a ∧ 2 * w * c + x * dx + a ≤ 2 ^ 55 := by
  have h1 := vkCad3d_int_abs_mul_le (A := 2048) (B := 16384) (a := 2 * w) (b := c)
    (by omega) hc
  have h2 := vkCad3d_int_abs_mul_le (A := 1024) (B := 65536) hx hdx; omega

private def cyPlaneBranchExpr (sPtr dxBv yOutPtr yCapBv cntBv : Val i64)
    (k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]) : Expr Val (fun ts => Cont ts) [i64] :=
  let hc : Ty.bool = i64.mask := rfl
  .group (fun _ => Blocks.cons k Blocks.nil) fun Js =>
    .let_ { sig := [i64, i64], code := .add i64, args := (.var sPtr, .imm 104, ()) } fun p1 =>
    .load i64 (.var p1.1) fun lWz =>
    .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool hc,
            args := (.var lWz, .imm 0, ()) } fun p2 =>
    .jnz (.var p2.1)
      (.let_ { sig := [i64, i64], code := .add i64, args := (.var sPtr, .imm 96, ()) } fun p3 =>
       .load i64 (.var p3.1) fun lWy0 =>
       .let_ { sig := [i64, i64], code := .cmp .ne i64 .bool hc,
               args := (.var lWy0, .imm 0, ()) } fun p4 =>
       .jnz (.var p4.1)
         (.let_ { sig := [i64, i64], code := .add i64, args := (.var sPtr, .imm 96, ()) } fun p5 =>
          .load i64 (.var p5.1) fun lWy1 =>
          .let_ { sig := [i64, i64], code := .mul i64, args := (.imm 2, .var lWy1, ()) } fun p6 =>
          .let_ { sig := [i64, i64], code := .add i64, args := (.var sPtr, .imm 24, ()) } fun p7 =>
          .load i64 (.var p7.1) fun lCy =>
          .let_ { sig := [i64, i64], code := .mul i64, args := (.var p6.1, .var lCy, ()) } fun p8 =>
          .let_ { sig := [i64, i64], code := .add i64, args := (.var sPtr, .imm 88, ()) } fun p9 =>
          .load i64 (.var p9.1) fun lWx =>
          .let_ { sig := [i64, i64], code := .mul i64,
                  args := (.var lWx, .var dxBv, ()) } fun p10 =>
          .let_ { sig := [i64, i64], code := .sub i64,
                  args := (.var p8.1, .var p10.1, ()) } fun p11 =>
          .let_ { sig := [i64, i64], code := .add i64, args := (.var sPtr, .imm 96, ()) } fun p12 =>
          .load i64 (.var p12.1) fun lWy2 =>
          .let_ { sig := [i64, i64], code := .mul i64, args := (.imm 2, .var lWy2, ()) } fun p13 =>
          cyNorm1FdivPushExpr p13.1 p11.1 yOutPtr yCapBv cntBv fun c => .jump Js.1 (.var c.1, ()))
         (.jump Js.1 (.var cntBv, ())))
      (.jump Js.1 (.var cntBv, ()))

private theorem cy_plane_branch_wp {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    (hFdiv : Γ.Has "brep_vkcad3d_floor_div" vkCad3dFloorDivSpec)
    {sPtr yOutPtr yCapBv cntBv : Val i64} {s : VkabSurfModel} {sx : Int}
    {acc : List Int} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]}
    (hK0 : s.kind = vkabSurfPlane) (hsVal : VkabSurfValid s)
    (hSxB : -(32768 : Int) ≤ sx ∧ sx ≤ 32768)
    (hsRo : VkCad3dSurfRoAt sPtr s m)
    (hCnt : cntBv.toNat = acc.length)
    (hAccLe : acc.length ≤ yCapBv.toNat) (hCap60 : yCapBv.toNat < 2 ^ 60)
    (hm : (VkCad3dI64ArrayAt yOutPtr acc ⋆
           VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * acc.length))
             (yCapBv.toNat - acc.length) ⋆ R) m)
    (hOvf : ∀ v, vkCad3dSurfFiberY s sx = [v] → acc.length = yCapBv.toNat →
      Q (18446744073709551615#64, ()) m)
    (hCont : ∀ (c' : Val i64) (m' : Mem 64),
      c'.toNat = (acc ++ vkCad3dSurfFiberY s sx).length →
      (acc ++ vkCad3dSurfFiberY s sx).length ≤ yCapBv.toNat →
      (VkCad3dI64ArrayAt yOutPtr (acc ++ vkCad3dSurfFiberY s sx) ⋆
       VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * (acc ++ vkCad3dSurfFiberY s sx).length))
         (yCapBv.toNat - (acc ++ vkCad3dSurfFiberY s sx).length) ⋆ R) m' →
      wp Γ Q X (k (c', ())) m') :
    wp Γ Q X (cyPlaneBranchExpr sPtr (BitVec.ofInt 64 (sx - 2 * s.cx))
      yOutPtr yCapBv cntBv k) m := by
  have hB := vkCad3d_surfValid_bounds hsVal
  obtain ⟨hSrRg, _, _, lCy, _, _, lWx, lWy, lWz, _, _⟩ := cy_surf_loads hsRo
  let dx := sx - 2 * s.cx
  have hDxB : (-65536 : Int) ≤ dx ∧ dx ≤ 65536 := by omega
  have hSfy : vkCad3dSurfFiberY s sx =
      if s.wz = 0 ∧ s.wy ≠ 0 then
        let rn := 2 * s.wy * s.cy - s.wx * dx; let rd := 2 * s.wy
        vkCad3dPushIfInZRoot (vkCad3dFloorDiv (if rd < 0 then -rn else rn)
          (if rd < 0 then (-rd).natAbs else rd.natAbs)) else [] := by
    unfold vkCad3dSurfFiberY; dsimp only; simp only [hK0, ↓reduceIte]; rfl
  dsimp only [cyPlaneBranchExpr]
  apply wp_join_group (ts := [i64]) (P := fun (c', ()) m' =>
    let acc' := acc ++ vkCad3dSurfFiberY s sx
    c'.toNat = acc'.length ∧ acc'.length ≤ yCapBv.toNat ∧
    (VkCad3dI64ArrayAt yOutPtr acc' ⋆
     VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * acc'.length))
       (yCapBv.toNat - acc'.length) ⋆ R) m')
  · rintro _J ⟨c', ⟨⟩⟩ m' ⟨hC', hL', hm'⟩
    dsimp only [Blocks.get_here]; exact hCont c' m' hC' hL' hm'
  · intro _J hJ; c0_hfast_nogrp; apply vkCad3d_wp_load64 lWz; c0_hfast_nogrp
    · have hwz0 : s.wz = 0 := (vkCad3d_bv64_ofInt_eq_iff
        hSrRg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by unfold vkCad3dInI64; omega)).mp hc
      apply vkCad3d_wp_load64 lWy; c0_hfast_nogrp
      · have hwyNe : s.wy ≠ 0 := fun h0 => hc (by rw [h0]; rfl)
        apply vkCad3d_wp_load64 lWy; c0_hfast_nogrp; apply vkCad3d_wp_load64 lCy; c0_hfast_nogrp
        apply vkCad3d_wp_load64 lWx; c0_hfast_nogrp; apply vkCad3d_wp_load64 lWy; c0_hfast_nogrp
        let rn := 2 * s.wy * s.cy - s.wx * dx; let rd := 2 * s.wy
        have hLin := cy_lin_arith (w := s.wy) (c := s.cy) (x := s.wx) (dx := dx) (a := 0)
          (by omega) (by omega) (by omega) hDxB (by omega)
        have hSfy' : vkCad3dSurfFiberY s sx = vkCad3dPushIfInZRoot
            (vkCad3dFloorDiv (if rd < 0 then -rn else rn)
              (if rd < 0 then (-rd).natAbs else rd.natAbs)) := by
          rw [hSfy]; split
          · rfl
          · exact absurd (And.intro hwz0 hwyNe) ‹_›
        have hRnBv : 2 * BitVec.ofInt 64 s.wy * BitVec.ofInt 64 s.cy -
            BitVec.ofInt 64 s.wx * BitVec.ofInt 64 dx = BitVec.ofInt 64 rn := by
          rw [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl, vkCad3d_bv64_ofInt_mul,
            vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_sub]
        have hRdBv : 2 * BitVec.ofInt 64 s.wy = BitVec.ofInt 64 rd := by
          rw [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl, vkCad3d_bv64_ofInt_mul]
        rw [hRnBv, hRdBv]
        apply cy_norm1_fdiv_push_wp hFdiv (by omega) (by omega) (by dsimp only [rn]; omega)
          hCnt hAccLe hCap60 hm
        · intro hIn hFull
          have hP : vkCad3dSurfFiberY s sx = [cyNorm1Val rd rn] := by
            rw [hSfy']; unfold vkCad3dPushIfInZRoot cyNorm1Val at hIn ⊢
            simp only [hIn, and_self, ↓reduceIte]
          exact hOvf _ hP hFull
        · intro c' m' hC' hL' hm'
          dsimp only; c0_hfast_nogrp
          exact hJ (c', ()) m' (by rw [hSfy']; exact ⟨hC', hL', hm'⟩)
      · have hwy0 : s.wy = 0 := (vkCad3d_bv64_ofInt_eq_iff
          hSrRg.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by unfold vkCad3dInI64; omega)).mp hc
        have hE : vkCad3dSurfFiberY s sx = [] := by rw [hSfy]; simp [hwy0]
        exact hJ (cntBv, ()) m ⟨by rw [hE]; simpa using hCnt,
          by rw [hE]; simpa using hAccLe, by rw [hE]; simpa using hm⟩
    · have hwzNe : s.wz ≠ 0 := fun h0 => hc (by rw [h0]; rfl)
      have hE : vkCad3dSurfFiberY s sx = [] := by rw [hSfy]; simp [hwzNe]
      exact hJ (cntBv, ()) m ⟨by rw [hE]; simpa using hCnt,
        by rw [hE]; simpa using hAccLe, by rw [hE]; simpa using hm⟩

private def cySlabWzWyExpr (sPtr nPtr kBv sxBv yOutPtr yCapBv cntBv : Val i64)
    (k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]) : Expr Val (fun ts => Cont ts) [i64] :=
  let hc : Ty.bool = i64.mask := rfl
  .group (fun _ => Blocks.cons k Blocks.nil) fun Js =>
    .let_ { sig := [i64, i64], code := .add i64, args := (.var sPtr, .imm 104, ()) } fun p1 =>
    .load i64 (.var p1.1) fun lWz =>
    .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool hc,
            args := (.var lWz, .imm 0, ()) } fun p2 =>
    .jnz (.var p2.1)
      (.let_ { sig := [i64, i64], code := .add i64, args := (.var sPtr, .imm 96, ()) } fun p3 =>
       .load i64 (.var p3.1) fun lWy0 =>
       .let_ { sig := [i64, i64], code := .cmp .ne i64 .bool hc,
               args := (.var lWy0, .imm 0, ()) } fun p4 =>
       .jnz (.var p4.1)
         (.let_ { sig := [i64, i64], code := .add i64, args := (.var sPtr, .imm 16, ()) } fun p5 =>
          .load i64 (.var p5.1) fun lCx =>
          .let_ { sig := [i64, i64], code := .mul i64, args := (.imm 2, .var lCx, ()) } fun p6 =>
          .let_ { sig := [i64, i64], code := .sub i64,
                  args := (.var sxBv, .var p6.1, ()) } fun p7 =>
          .let_ { sig := [i64, i64], code := .add i64, args := (.var sPtr, .imm 96, ()) } fun p8 =>
          .load i64 (.var p8.1) fun lWy1 =>
          .let_ { sig := [i64, i64], code := .mul i64, args := (.imm 2, .var lWy1, ()) } fun p9 =>
          cyAbsDenExpr p9.1 fun denBv =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.var sPtr, .imm 96, ()) } fun q1 =>
            .load i64 (.var q1.1) fun lWy2 =>
            .let_ { sig := [i64, i64], code := .mul i64, args := (.imm 2, .var lWy2, ()) } fun q2 =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.var sPtr, .imm 24, ()) } fun q3 =>
            .load i64 (.var q3.1) fun lCy0 =>
            .let_ { sig := [i64, i64], code := .mul i64,
                    args := (.var q2.1, .var lCy0, ()) } fun q4 =>
            .let_ { sig := [i64, i64], code := .mul i64, args := (.var kBv, .imm 64, ()) } fun q5 =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.var nPtr, .var q5.1, ()) } fun q6 =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.var q6.1, .imm 32, ()) } fun q7 =>
            .load i64 (.var q7.1) fun lZlo =>
            .let_ { sig := [i64, i64], code := .mul i64, args := (.imm 2, .var lZlo, ()) } fun q8 =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.var q4.1, .var q8.1, ()) } fun q9 =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.var sPtr, .imm 88, ()) } fun q10 =>
            .load i64 (.var q10.1) fun lWx0 =>
            .let_ { sig := [i64, i64], code := .mul i64,
                    args := (.var lWx0, .var p7.1, ()) } fun q11 =>
            .let_ { sig := [i64, i64], code := .sub i64,
                    args := (.var q9.1, .var q11.1, ()) } fun q12 =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.var sPtr, .imm 96, ()) } fun r1 =>
            .load i64 (.var r1.1) fun lWy3 =>
            .let_ { sig := [i64, i64], code := .mul i64, args := (.imm 2, .var lWy3, ()) } fun r2 =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.var sPtr, .imm 24, ()) } fun r3 =>
            .load i64 (.var r3.1) fun lCy1 =>
            .let_ { sig := [i64, i64], code := .mul i64,
                    args := (.var r2.1, .var lCy1, ()) } fun r4 =>
            .let_ { sig := [i64, i64], code := .mul i64, args := (.var kBv, .imm 64, ()) } fun r5 =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.var nPtr, .var r5.1, ()) } fun r6 =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.var r6.1, .imm 40, ()) } fun r7 =>
            .load i64 (.var r7.1) fun lZhi =>
            .let_ { sig := [i64, i64], code := .mul i64, args := (.imm 2, .var lZhi, ()) } fun r8 =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.var r4.1, .var r8.1, ()) } fun r9 =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.var sPtr, .imm 88, ()) } fun r10 =>
            .load i64 (.var r10.1) fun lWx1 =>
            .let_ { sig := [i64, i64], code := .mul i64,
                    args := (.var lWx1, .var p7.1, ()) } fun r11 =>
            .let_ { sig := [i64, i64], code := .sub i64,
                    args := (.var r9.1, .var r11.1, ()) } fun r12 =>
            cyNorm2FdivPush2Expr p9.1 denBv.1 q12.1 r12.1 yOutPtr yCapBv cntBv fun c =>
              .jump Js.1 (.var c.1, ()))
         (.jump Js.1 (.var cntBv, ())))
      (.jump Js.1 (.var cntBv, ()))

private theorem cy_slab_wz_wy_wp {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    (hFdiv : Γ.Has "brep_vkcad3d_floor_div" vkCad3dFloorDivSpec)
    {sPtr nPtr kBv sxBv yOutPtr yCapBv cntBv : Val i64}
    {surfs : List VkabSurfModel} {nd : VkabCsgNodeModel} {sx : Int}
    {acc : List Int} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]}
    (hop0 : nd.op = vkabCsgLeaf) (hhs1 : nd.hasSlab = 1) (hliLt : nd.leftIdx < surfs.length)
    (hsVal : VkabSurfValid (surfs[nd.leftIdx]'hliLt))
    (hSlB : vkCad3dInSlab nd.zLo ∧ vkCad3dInSlab nd.zHi)
    (hSxEq : sxBv = BitVec.ofInt 64 sx) (hSxB : -(32768 : Int) ≤ sx ∧ sx ≤ 32768)
    (hsRo : VkCad3dSurfRoAt sPtr (surfs[nd.leftIdx]'hliLt) m)
    (lZlo : loadVal m i64 (nPtr + kBv * 64#64 + 32#64) = some (BitVec.ofInt 64 nd.zLo))
    (lZhi : loadVal m i64 (nPtr + kBv * 64#64 + 40#64) = some (BitVec.ofInt 64 nd.zHi))
    (hCnt : cntBv.toNat = acc.length)
    (hAccLe : acc.length ≤ yCapBv.toNat) (hCap60 : yCapBv.toNat < 2 ^ 60)
    (hm : (VkCad3dI64ArrayAt yOutPtr acc ⋆
           VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * acc.length))
             (yCapBv.toNat - acc.length) ⋆ R) m)
    (hOvf : ∀ (cur : List Int) (mC : Mem 64) (extra : List Int),
      cur ++ extra = acc ++ vkCad3dNodeSlabFiberY surfs nd sx →
      0 < extra.length → cur.length = yCapBv.toNat →
      (VkCad3dI64ArrayAt yOutPtr cur ⋆
       VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * cur.length))
         (yCapBv.toNat - cur.length) ⋆ R) mC → Q (18446744073709551615#64, ()) mC)
    (hCont : ∀ (c' : Val i64) (m' : Mem 64),
      c'.toNat = (acc ++ vkCad3dNodeSlabFiberY surfs nd sx).length →
      (acc ++ vkCad3dNodeSlabFiberY surfs nd sx).length ≤ yCapBv.toNat →
      (VkCad3dI64ArrayAt yOutPtr (acc ++ vkCad3dNodeSlabFiberY surfs nd sx) ⋆
       VkCad3dWord64Slots
         (yOutPtr + BitVec.ofNat 64 (8 * (acc ++ vkCad3dNodeSlabFiberY surfs nd sx).length))
         (yCapBv.toNat - (acc ++ vkCad3dNodeSlabFiberY surfs nd sx).length) ⋆ R) m' →
      wp Γ Q X (k (c', ())) m') :
    wp Γ Q X (cySlabWzWyExpr sPtr nPtr kBv sxBv yOutPtr yCapBv cntBv k) m := by
  let s := surfs[nd.leftIdx]'hliLt
  have hsVal' : VkabSurfValid s := hsVal
  have hB := vkCad3d_surfValid_bounds hsVal'
  unfold vkCad3dInSlab vkCad3dSlabBound at hSlB
  have hsRo' : VkCad3dSurfRoAt sPtr s m := hsRo
  obtain ⟨hSrRg, _, lCx, lCy, _, _, lWx, lWy, lWz, _, _⟩ := cy_surf_loads hsRo'
  have hG : surfs.getD nd.leftIdx default = s := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hliLt]; rfl
  dsimp only [cySlabWzWyExpr]
  apply wp_join_group (ts := [i64]) (P := fun (c', ()) m' =>
    let acc' := acc ++ vkCad3dNodeSlabFiberY surfs nd sx
    c'.toNat = acc'.length ∧ acc'.length ≤ yCapBv.toNat ∧
    (VkCad3dI64ArrayAt yOutPtr acc' ⋆
     VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * acc'.length))
       (yCapBv.toNat - acc'.length) ⋆ R) m')
  · rintro _J ⟨c', ⟨⟩⟩ m' ⟨hC', hL', hm'⟩
    dsimp only [Blocks.get_here]; exact hCont c' m' hC' hL' hm'
  · intro _J hJ; c0_hfast_nogrp; apply vkCad3d_wp_load64 lWz; c0_hfast_nogrp
    · have hwz0 : s.wz = 0 := (vkCad3d_bv64_ofInt_eq_iff
        hSrRg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by unfold vkCad3dInI64; omega)).mp hc
      apply vkCad3d_wp_load64 lWy; c0_hfast_nogrp
      · have hwyNe : s.wy ≠ 0 := fun h0 => hc (by rw [h0]; rfl)
        apply vkCad3d_wp_load64 lCx; c0_hfast_nogrp; apply vkCad3d_wp_load64 lWy; c0_hfast_nogrp
        let dx := sx - 2 * s.cx; let rd := 2 * s.wy
        have hDxB : (-65536 : Int) ≤ dx ∧ dx ≤ 65536 := by omega
        have hDxBv : sxBv - 2 * BitVec.ofInt 64 s.cx = BitVec.ofInt 64 dx := by
          rw [hSxEq, show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl,
            vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_sub]
        have hRdBv : 2 * BitVec.ofInt 64 s.wy = BitVec.ofInt 64 rd := by
          rw [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl, vkCad3d_bv64_ofInt_mul]
        rw [hDxBv, hRdBv]; apply cy_abs_den_wp (by omega)
        apply vkCad3d_wp_load64 lWy; c0_hfast_nogrp; apply vkCad3d_wp_load64 lCy; c0_hfast_nogrp
        apply vkCad3d_wp_load64 lZlo; c0_hfast_nogrp; apply vkCad3d_wp_load64 lWx; c0_hfast_nogrp
        apply vkCad3d_wp_load64 lWy; c0_hfast_nogrp; apply vkCad3d_wp_load64 lCy; c0_hfast_nogrp
        apply vkCad3d_wp_load64 lZhi; c0_hfast_nogrp; apply vkCad3d_wp_load64 lWx; c0_hfast_nogrp
        let n0 := 2 * s.wy * s.cy + 2 * nd.zLo - s.wx * dx
        let n1 := 2 * s.wy * s.cy + 2 * nd.zHi - s.wx * dx
        have hL0 := cy_lin_arith (w := s.wy) (c := s.cy) (x := s.wx) (dx := dx)
          (a := 2 * nd.zLo) (by omega) (by omega) (by omega) hDxB
          ⟨by have := hSlB.1.1; omega, by have := hSlB.1.2; omega⟩
        have hL1 := cy_lin_arith (w := s.wy) (c := s.cy) (x := s.wx) (dx := dx)
          (a := 2 * nd.zHi) (by omega) (by omega) (by omega) hDxB
          ⟨by have := hSlB.2.1; omega, by have := hSlB.2.2; omega⟩
        have hN0Bv : 2 * BitVec.ofInt 64 s.wy * BitVec.ofInt 64 s.cy +
            2 * BitVec.ofInt 64 nd.zLo - BitVec.ofInt 64 s.wx * BitVec.ofInt 64 dx =
            BitVec.ofInt 64 n0 := by
          rw [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl, vkCad3d_bv64_ofInt_mul,
            vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_mul,
            vkCad3d_bv64_ofInt_add, vkCad3d_bv64_ofInt_sub]
        have hN1Bv : 2 * BitVec.ofInt 64 s.wy * BitVec.ofInt 64 s.cy +
            2 * BitVec.ofInt 64 nd.zHi - BitVec.ofInt 64 s.wx * BitVec.ofInt 64 dx =
            BitVec.ofInt 64 n1 := by
          rw [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl, vkCad3d_bv64_ofInt_mul,
            vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_mul,
            vkCad3d_bv64_ofInt_add, vkCad3d_bv64_ofInt_sub]
        have hSlEq : vkCad3dNodeSlabFiberY surfs nd sx = cyNorm2Res rd n0 n1 := by
          unfold vkCad3dNodeSlabFiberY cyNorm2Res cyNorm1Val; dsimp only
          simp only [hop0, hhs1, hliLt, and_self, ↓reduceIte, hG]
          split
          · rfl
          · exact absurd (And.intro hwz0 hwyNe) ‹_›
        rw [hN0Bv, hN1Bv]
        apply cy_norm2_fdiv_push2_wp hFdiv (by omega) (by omega)
          ⟨hL0.1, hL0.2.1, hL1.1, hL1.2.1⟩ hCnt hAccLe hCap60 hm
        · intro cur mC extra hEq hPos hFull hmC
          exact hOvf cur mC extra (by rw [hSlEq]; exact hEq) hPos hFull hmC
        · intro c' m' hC' hL' hm'
          dsimp only; c0_hfast_nogrp
          exact hJ (c', ()) m' (by rw [hSlEq]; exact ⟨hC', hL', hm'⟩)
      · have hwy0 : s.wy = 0 := (vkCad3d_bv64_ofInt_eq_iff
          hSrRg.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by unfold vkCad3dInI64; omega)).mp hc
        have hE : vkCad3dNodeSlabFiberY surfs nd sx = [] := by
          unfold vkCad3dNodeSlabFiberY; dsimp only; rw [hG]; simp [hop0, hhs1, hliLt, hwy0]
        exact hJ (cntBv, ()) m ⟨by rw [hE]; simpa using hCnt,
          by rw [hE]; simpa using hAccLe, by rw [hE]; simpa using hm⟩
    · have hwzNe : s.wz ≠ 0 := fun h0 => hc (by rw [h0]; rfl)
      have hE : vkCad3dNodeSlabFiberY surfs nd sx = [] := by
        unfold vkCad3dNodeSlabFiberY; dsimp only; rw [hG]; simp [hop0, hhs1, hliLt, hwzNe]
      exact hJ (cntBv, ()) m ⟨by rw [hE]; simpa using hCnt,
        by rw [hE]; simpa using hAccLe, by rw [hE]; simpa using hm⟩

/-! ## 3. Function `26`: `vkCad3d_collect_fiber_y_wp` -/

/-- 26. `brep_vkcad3d_collect_fiber_y`: exact autonomous `y`-event collector for one solid,
with fail-closed `-2` rejection on tori or tilted cones. -/
public theorem vkCad3d_collect_fiber_y_wp (Γ : Env)
    (hSqrt : Γ.Has "brep_vkcad3d_isqrt64" vkCad3dIsqrt64Spec)
    (hFdiv : Γ.Has "brep_vkcad3d_floor_div" vkCad3dFloorDivSpec) :
    ∀ xs m Q X, vkCad3dCollectFiberYSpec xs m Q X →
      Func.wp Γ brep_vkcad3d_collect_fiber_y.body xs m Q X := by
  dsimp only [brep_vkcad3d_collect_fiber_y, vkCad3dCollectFiberYSpec]
  rintro ⟨solPtr, sxBv, yOutPtr, yCapBv, curNBv, ⟨⟩⟩ m Q X
    ⟨sol, pref, ROrig, hNsMax, hNnMax, hSurfsV, hSlabsV, hSxLo, hSxHi,
     hCurN, hPrefLe, hCap60, hm0Orig, hRo, hQ⟩
  dsimp only at hNsMax hNnMax hSurfsV hSlabsV hSxLo hSxHi hCurN hPrefLe hCap60 hm0Orig hRo hQ
  let sx := sxBv.toInt; let yCap := yCapBv.toNat; let ys := vkCad3dCollectFiberY sol sx
  let supp := vkCad3dAutoSolidSupported sol = true
  obtain ⟨mW0, mR, huW0, hdjW0, hWm0, hRm⟩ := sep_iff.mp (fperm% hm0Orig :
    ((VkCad3dI64ArrayAt yOutPtr pref ⋆
      VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * pref.length))
        (yCap - pref.length)) ⋆ ROrig) m)
  let R : Mem 64 → Prop := Eq mR
  have hm0 : (VkCad3dI64ArrayAt yOutPtr pref ⋆
      VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * pref.length))
        (yCap - pref.length) ⋆ R) m := by
    have h1 : ((VkCad3dI64ArrayAt yOutPtr pref ⋆
      VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * pref.length))
        (yCap - pref.length)) ⋆ R) m := sep_iff.mpr ⟨mW0, mR, huW0, hdjW0, hWm0, rfl⟩
    fperm h1
  have hLiftR : ∀ {P : Mem 64 → Prop} {mx : Mem 64}, (P ⋆ R) mx → (P ⋆ ROrig) mx := fun h => by
    obtain ⟨m1, m2, hu, hdj, hp, rfl⟩ := sep_iff.mp h
    exact sep_iff.mpr ⟨m1, mR, hu, hdj, hp, hRm⟩
  have hQ' : VkCad3dHold (∀ (rc : BitVec 64) (m' : Mem 64),
      (¬ supp → rc = 18446744073709551614#64 → m' = m → Q (rc, ()) m') ∧
      (supp → pref.length + ys.length ≤ yCap → rc = BitVec.ofNat 64 (pref.length + ys.length) →
        (VkCad3dI64ArrayAt yOutPtr (pref ++ ys) ⋆
         VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * (pref.length + ys.length)))
           (yCap - (pref.length + ys.length)) ⋆ R) m' → Q (rc, ()) m') ∧
      (supp → yCap < pref.length + ys.length → rc = 18446744073709551615#64 →
        (VkCad3dWord64Slots yOutPtr yCap ⋆ R) m' → Q (rc, ()) m')) :=
    ⟨fun rc m' => ⟨(hQ rc m').1,
      fun hs hle hrc hm' => (hQ rc m').2.1 hs hle hrc
        (by have h1 := hLiftR (fperm% hm' : (_ ⋆ R) m'); fperm h1),
      fun hs hgt hrc hm' => (hQ rc m').2.2 hs hgt hrc (hLiftR hm')⟩⟩
  have hSxEq : sxBv = BitVec.ofInt 64 sx := by simp [sx]
  obtain ⟨sPtr, nPtr, _, _, _, _, lSPtrR, lNsR, lNPtrR, lNnR, hSsR, hNsR⟩ :=
    hRo mR emp (by fperm hRm)
  have hFr0 : (Eq mR ⋆ (VkCad3dI64ArrayAt yOutPtr pref ⋆
      VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * pref.length))
        (yCap - pref.length))) m := by fperm hm0
  have lSPtr := loadVal_frame hFr0 lSPtrR; have lNs := loadVal_frame hFr0 lNsR
  have lNPtr := loadVal_frame hFr0 lNPtrR; have lNn := loadVal_frame hFr0 lNnR
  have hNs64 : sol.surfs.length < 2 ^ 64 := by omega
  have hNn64 : sol.nodes.length < 2 ^ 64 := by omega
  let surfTail (i : Nat) : List Int :=
    (sol.surfs.drop i).flatMap (fun s => vkCad3dSurfFiberY s sx) ++
      sol.nodes.flatMap (fun nd => vkCad3dNodeSlabFiberY sol.surfs nd sx)
  let slabTail (k : Nat) : List Int :=
    (sol.nodes.drop k).flatMap (fun nd => vkCad3dNodeSlabFiberY sol.surfs nd sx)
  unfold Func.wp brep_vkcad3d_collect_fiber_y_body
  apply vkCad3d_wp_load64 lNs; c0_hfast_nogrp
  apply vkCad3d_wp_load64 lNn
  apply vkCad3d_wp_load64 lSPtr; c0_hfast_nogrp
  apply vkCad3d_wp_load64 lNPtr; c0_hfast_nogrp
  apply vkCad3d_auto_supp_preloop_wp hNs64
    (fun i hi => cy_surfRo_frame hFr0 (hSsR i hi).2)
    (fun hUnsup => (hQ'.val 18446744073709551614#64 m).1 hUnsup rfl rfl)
  intro hSupp
  floop_inv
    (inv := fun (cntBv, iBv, ()) mI =>
      iBv.toNat ≤ sol.surfs.length ∧
      VkCad3dHold (∃ acc : List Int,
        cntBv.toNat = acc.length ∧ acc.length ≤ yCap ∧
        acc ++ surfTail iBv.toNat = pref ++ ys ∧
        (VkCad3dI64ArrayAt yOutPtr acc ⋆
         VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * acc.length))
           (yCap - acc.length) ⋆ R) mI))
    (μ := fun (_, iBv, ()) => sol.surfs.length - iBv.toNat)
  · fjump
    exact ⟨Nat.zero_le _, ⟨pref, hCurN, hPrefLe, by simp [surfTail, ys, vkCad3dCollectFiberY], hm0⟩⟩
  · rename_i mI ih1 hiLe hHold1
    rcases hHold1.val with ⟨acc, hCnt, hAccLe, hAccEq, hmI⟩; c0_hfast_nogrp
    · have hiLt : iBv.toNat < sol.surfs.length := by rw [Nat.mod_eq_of_lt hNs64] at hc; exact hc
      have hi1 := vkCad3d_bv64_add1_toNat (x := iBv) (by omega)
      let s := sol.surfs[iBv.toNat]'hiLt
      have hB := vkCad3d_surfValid_bounds (hSurfsV s (List.getElem_mem hiLt))
      have hKindLt4 : s.kind < 4 := by
        have hS := List.all_eq_true.mp hSupp s (List.getElem_mem hiLt)
        unfold vkCad3dAutoSurfSupported at hS; simp only [Bool.and_eq_true] at hS
        exact of_decide_eq_true hS.1
      have hAccStep : acc ++ vkCad3dSurfFiberY s sx ++ surfTail (iBv.toNat + 1) = pref ++ ys := by
        rw [List.append_assoc]; unfold surfTail at hAccEq ⊢
        rw [List.drop_eq_getElem_cons hiLt, List.flatMap_cons, List.append_assoc] at hAccEq
        exact hAccEq
      obtain ⟨hSrRg, lKind, lCx, lCy, lUz, lVz, lWx, lWy, lWz, lR1, _⟩ :=
        cy_surf_loads (cy_surfRo_frame (fperm% hmI : (Eq mR ⋆ _) mI) (hSsR iBv.toNat hiLt).2)
      have hPS := vkCad3d_bv64_mul_off sPtr iBv 128
      rw [← hPS] at lKind lCx lCy lUz lVz lWx lWy lWz lR1
      have hKZ : BitVec.setWidth 64 (BitVec.ofNat 32 s.kind) = BitVec.ofNat 64 s.kind :=
        BitVec.eq_of_toNat_eq (by
          rw [vkCad3d_bv32_zext64_toNat s.kind hSrRg.2.1, vkCad3d_bv64_ofNat_toNat (by omega)])
      let dx := sx - 2 * s.cx
      have hDxB : (-65536 : Int) ≤ dx ∧ dx ≤ 65536 := by omega
      have hDxVal : sxBv - 2 * BitVec.ofInt 64 s.cx = BitVec.ofInt 64 dx := by
        rw [hSxEq, show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl,
          vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_sub]
      let AfterSurf (cntBv' : BitVec 64) (m' : Mem 64) : Prop :=
        let acc' := acc ++ vkCad3dSurfFiberY s sx
        cntBv'.toNat = acc'.length ∧ acc'.length ≤ yCap ∧
        (VkCad3dI64ArrayAt yOutPtr acc' ⋆
         VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * acc'.length))
           (yCap - acc'.length) ⋆ R) m'
      apply vkCad3d_wp_load32 lKind; c0_hfast_nogrp
      apply vkCad3d_wp_load64 lCx; c0_hfast_nogrp
      apply wp_join_group (ts := [i64]) (P := fun (c', ()) m' => AfterSurf c' m')
      · rintro _J ⟨c', ⟨⟩⟩ m' ⟨hC', hL', hm'⟩
        dsimp only [Blocks.get_here]; c0_hfast_nogrp
        apply ih1 _ _ (by dsimp only; rw [hi1]; omega); dsimp only
        rw [hi1]; exact ⟨by omega, ⟨_, hC', hL', hAccStep, hm'⟩⟩
      · intro _J hJ; rw [hKZ, hDxVal]; c0_hfast_nogrp
        · -- Case 1: Plane (`kind == 0`)
          have hK0 : s.kind = vkabSurfPlane := by
            have := congrArg BitVec.toNat hc; rw [vkCad3d_bv64_ofNat_toNat (by omega)] at this
            exact this
          have hsRo' : VkCad3dSurfRoAt (sPtr + iBv * 128#64) s mI := by
            rw [hPS]; exact cy_surfRo_frame (fperm% hmI : (Eq mR ⋆ _) mI) (hSsR iBv.toNat hiLt).2
          dsimp only
          apply cy_plane_branch_wp hFdiv hK0 (hSurfsV s (List.getElem_mem hiLt)) ⟨hSxLo, hSxHi⟩
            hsRo' hCnt hAccLe hCap60 hmI
          · intro v hP hFull
            exact cy_ovf_ret hSupp hQ'.val
              (by rw [← List.append_assoc]; exact hAccStep) (by rw [hP]; simp) hFull hmI
          · intro c' m' hC' hL' hm'
            dsimp only; c0_hfast_nogrp; exact hJ (c', ()) m' ⟨hC', hL', hm'⟩
        · -- `kind != 0`: Sphere / Cylinder / Cone
          have hKNe0 : s.kind ≠ vkabSurfPlane := fun h0 => hc (by rw [h0])
          apply wp_join_group (ts := [i64]) (P := fun (c', ()) m' => AfterSurf c' m')
          · rintro _J' ⟨c', ⟨⟩⟩ m' hP; dsimp only [Blocks.get_here]; exact hJ (c', ()) m' hP
          intro _J hJ; c0_hfast_nogrp
          · -- Case 2: Sphere (`kind == 3`)
            have hK3 : s.kind = vkabSurfSphere := by
              have := congrArg BitVec.toNat hc; rw [vkCad3d_bv64_ofNat_toNat (by omega)] at this
              exact this
            apply vkCad3d_wp_load64 lR1; c0_hfast_nogrp
            apply vkCad3d_wp_load64 lR1; c0_hfast_nogrp
            obtain ⟨hD4L, hD4H, hD4Bv⟩ := cy_d4_arith (r1 := s.r1) (by omega) hDxB
            have hSfy : vkCad3dSurfFiberY s sx = cyQuadYRes s.cy (4 * s.r1 * s.r1 - dx * dx) := by
              unfold vkCad3dSurfFiberY cyQuadYRes; dsimp only
              simp only [hK3, show vkabSurfSphere ≠ vkabSurfPlane by decide, ↓reduceIte]; rfl
            rw [hD4Bv]; dsimp only
            apply cy_quad_y_wp hSqrt lCy ⟨hB.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.1⟩ ⟨hD4L, hD4H⟩
              hCnt hAccLe hCap60 hmI
            · intro cur mC extra hEq hPos hFull hmC
              exact cy_ovf_ret hSupp hQ'.val
                (by rw [← hSfy] at hEq; rw [← List.append_assoc, hEq]; exact hAccStep)
                (by simp; omega) hFull hmC
            · intro c' m' hC' hL' hm'
              dsimp only; c0_hfast_nogrp
              exact hJ (c', ()) m' (by dsimp only [AfterSurf]; rw [hSfy]; exact ⟨hC', hL', hm'⟩)
          · -- `kind != 3`: Cylinder (`1`) or Cone (`2`)
            have hKNe3 : s.kind ≠ vkabSurfSphere := fun h3 => hc (by rw [h3])
            apply wp_join_group (ts := [i64]) (P := fun (c', ()) m' => AfterSurf c' m')
            · rintro _J' ⟨c', ⟨⟩⟩ m' hP; dsimp only [Blocks.get_here]; exact hJ (c', ()) m' hP
            intro _J hJ; c0_hfast_nogrp
            · -- Case 3: Cylinder (`kind == 1`)
              have hK1 : s.kind = vkabSurfCylinder := by
                have := congrArg BitVec.toNat hc; rw [vkCad3d_bv64_ofNat_toNat (by omega)] at this
                exact this
              apply vkCad3d_wp_load64 lUz; c0_hfast_nogrp
              apply vkCad3d_wp_load64 lUz; c0_hfast_nogrp
              apply vkCad3d_wp_load64 lVz; c0_hfast_nogrp
              apply vkCad3d_wp_load64 lVz; c0_hfast_nogrp
              let az := s.uz * s.uz + s.vz * s.vz
              have hAzB : (0 : Int) ≤ az ∧ az ≤ 2097152 := by
                have h1 := vkCad3d_int_abs_mul_le (A := 1024) (B := 1024) (a := s.uz) (b := s.uz)
                  (by omega) (by omega)
                have h2 := vkCad3d_int_abs_mul_le (A := 1024) (B := 1024) (a := s.vz) (b := s.vz)
                  (by omega) (by omega)
                have := cy_sq_nonneg s.uz; have := cy_sq_nonneg s.vz; omega
              have hAzBv : BitVec.ofInt 64 s.uz * BitVec.ofInt 64 s.uz +
                  BitVec.ofInt 64 s.vz * BitVec.ofInt 64 s.vz = BitVec.ofInt 64 az := by
                rw [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add]
              have hSfy : vkCad3dSurfFiberY s sx =
                  if az = 0 then
                    let d4 := 4 * s.r1 * s.r1 - dx * dx
                    if d4 < 0 then [] else if d4 = 0 then vkCad3dPushIfInZRoot s.cy
                    else let h : Int := (vkCad3dQuadCeilHalf d4.natAbs : Int)
                      vkCad3dPushIfInZRoot (s.cy - h) ++ vkCad3dPushIfInZRoot (s.cy + h)
                  else if s.wx ≠ 0 then
                    let dVal := 4 * az * s.r1 * s.r1
                    let rt : Int := (vkCad3dIsqrt64 dVal.natAbs : Int)
                    let rAdj : Int := if rt * rt = dVal then rt else rt + 1
                    let rawDen := 2 * s.wx
                    let den := if rawDen < 0 then (-rawDen).natAbs else rawDen.natAbs
                    let n1 := 2 * s.wx * s.cy + s.wy * dx - rAdj
                    let n2 := 2 * s.wx * s.cy + s.wy * dx + rAdj
                    vkCad3dPushIfInZRoot (vkCad3dFloorDiv (if rawDen < 0 then -n1 else n1) den) ++
                      vkCad3dPushIfInZRoot (vkCad3dFloorDiv (if rawDen < 0 then -n2 else n2) den)
                  else [] := by
                unfold vkCad3dSurfFiberY; dsimp only
                simp only [hK1, show vkabSurfCylinder ≠ vkabSurfPlane by decide,
                  show vkabSurfCylinder ≠ vkabSurfSphere by decide, ↓reduceIte]; rfl
              apply wp_join_group (ts := [i64]) (P := fun (c', ()) m' => AfterSurf c' m')
              · rintro _J' ⟨c', ⟨⟩⟩ m' hP; dsimp only [Blocks.get_here]; exact hJ (c', ()) m' hP
              intro _J hJ; rw [hAzBv]; c0_hfast_nogrp
              · -- `az == 0`
                have haz0 : az = 0 := (vkCad3d_bv64_ofInt_eq_iff (by unfold vkCad3dInI64; omega)
                  (by unfold vkCad3dInI64; omega)).mp hc
                apply vkCad3d_wp_load64 lR1; c0_hfast_nogrp
                apply vkCad3d_wp_load64 lR1; c0_hfast_nogrp
                obtain ⟨hD4L, hD4H, hD4Bv⟩ := cy_d4_arith (r1 := s.r1) (by omega) hDxB
                have hSfy0 : vkCad3dSurfFiberY s sx =
                    cyQuadYRes s.cy (4 * s.r1 * s.r1 - dx * dx) := by
                  rw [hSfy]; simp only [haz0, ↓reduceIte]; rfl
                rw [hD4Bv]; dsimp only
                apply cy_quad_y_wp hSqrt lCy ⟨hB.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.1⟩ ⟨hD4L, hD4H⟩
                  hCnt hAccLe hCap60 hmI
                · intro cur mC extra hEq hPos hFull hmC
                  exact cy_ovf_ret hSupp hQ'.val
                    (by rw [← hSfy0] at hEq; rw [← List.append_assoc, hEq]; exact hAccStep)
                    (by simp; omega) hFull hmC
                · intro c' m' hC' hL' hm'
                  dsimp only; c0_hfast_nogrp
                  exact hJ (c', ()) m'
                    (by dsimp only [AfterSurf]; rw [hSfy0]; exact ⟨hC', hL', hm'⟩)
              · -- `az != 0`
                have hazNe : az ≠ 0 := fun h0 => hc (by rw [h0]; rfl)
                apply wp_join_group (ts := [i64]) (P := fun (c', ()) m' => AfterSurf c' m')
                · rintro _J' ⟨c', ⟨⟩⟩ m' hP; dsimp only [Blocks.get_here]; exact hJ (c', ()) m' hP
                intro _J hJ; c0_hfast_nogrp
                apply vkCad3d_wp_load64 lWx; c0_hfast_nogrp
                · have hwxNe : s.wx ≠ 0 := fun h0 => hc (by rw [h0]; rfl)
                  apply vkCad3d_wp_load64 lR1; c0_hfast_nogrp
                  apply vkCad3d_wp_load64 lR1; c0_hfast_nogrp
                  obtain ⟨hDvL, hDvH, hDvBv⟩ := cy_dval_arith hAzB (r1 := s.r1) (by omega)
                  let dval := 4 * az * s.r1 * s.r1; rw [hDvBv]
                  have hDvN : (BitVec.ofInt 64 dval).toNat = dval.natAbs := by
                    rw [show dval = (dval.natAbs : Int) by omega, BitVec.ofInt_natCast,
                      vkCad3d_bv64_ofNat_toNat (by omega)]; simp only [Int.natAbs_natCast]
                  refine ⟨(fun (rtBv, ()) m1 =>
                      mI = m1 ∧ rtBv = BitVec.ofNat 64 (vkCad3dIsqrt64 dval.natAbs)),
                    (fun _ _ _ _ => False),
                    hSqrt _ _ _ _ (by dsimp only [vals, Arg.val, vkCad3dIsqrt64Spec]; rw [hDvN]
                                      exact ⟨rfl, rfl⟩),
                    ?_, fun _ _ _ _ h => h.elim⟩
                  rintro ⟨rtBv, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
                  dsimp only; apply cy_radj_wp ⟨hDvL, hDvH⟩; intro hRadjB; dsimp only
                  let rAdj : Int := cyRadjVal dval
                  apply vkCad3d_wp_load64 lWx; c0_hfast_nogrp
                  let rd := 2 * s.wx
                  have hRdBv : 2 * BitVec.ofInt 64 s.wx = BitVec.ofInt 64 rd := by
                    rw [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl, vkCad3d_bv64_ofInt_mul]
                  rw [hRdBv]; dsimp only; apply cy_abs_den_wp (by omega); dsimp only
                  apply vkCad3d_wp_load64 lWx; c0_hfast_nogrp
                  apply vkCad3d_wp_load64 lCy; c0_hfast_nogrp
                  apply vkCad3d_wp_load64 lWy; c0_hfast_nogrp
                  apply vkCad3d_wp_load64 lWx; c0_hfast_nogrp
                  apply vkCad3d_wp_load64 lCy; c0_hfast_nogrp
                  apply vkCad3d_wp_load64 lWy; c0_hfast_nogrp
                  let n1 := 2 * s.wx * s.cy + s.wy * dx - rAdj
                  let n2 := 2 * s.wx * s.cy + s.wy * dx + rAdj
                  have hRadjB' : (0 : Int) ≤ rAdj ∧ rAdj ≤ 2 ^ 27 := hRadjB
                  have hLin := cy_lin_arith (w := s.wx) (c := s.cy) (x := s.wy) (dx := dx)
                    (a := rAdj) (by omega) (by omega) (by omega) hDxB (by omega)
                  have hN1Bv : 2 * BitVec.ofInt 64 s.wx * BitVec.ofInt 64 s.cy +
                      BitVec.ofInt 64 s.wy * BitVec.ofInt 64 dx - BitVec.ofInt 64 rAdj =
                      BitVec.ofInt 64 n1 := by
                    rw [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl, vkCad3d_bv64_ofInt_mul,
                      vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add,
                      vkCad3d_bv64_ofInt_sub]
                  have hN2Bv : 2 * BitVec.ofInt 64 s.wx * BitVec.ofInt 64 s.cy +
                      BitVec.ofInt 64 s.wy * BitVec.ofInt 64 dx + BitVec.ofInt 64 rAdj =
                      BitVec.ofInt 64 n2 := by
                    rw [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl, vkCad3d_bv64_ofInt_mul,
                      vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add,
                      vkCad3d_bv64_ofInt_add]
                  have hSfy' : vkCad3dSurfFiberY s sx = cyNorm2Res rd n1 n2 := by
                    rw [hSfy]; simp only [hazNe, ↓reduceIte, iff_true_intro hwxNe]
                    unfold cyNorm2Res cyNorm1Val; rfl
                  rw [hN1Bv, hN2Bv]; dsimp only
                  apply cy_norm2_fdiv_push2_wp hFdiv (by omega) (by omega)
                    ⟨hLin.2.2.1, hLin.2.2.2.1, hLin.2.2.2.2.1, hLin.2.2.2.2.2⟩
                    hCnt hAccLe hCap60 hmI
                  · intro cur mC extra hEq hPos hFull hmC
                    exact cy_ovf_ret hSupp hQ'.val
                      (by rw [← hSfy'] at hEq; rw [← List.append_assoc, hEq]; exact hAccStep)
                      (by simp; omega) hFull hmC
                  · intro c' m' hC' hL' hm'
                    dsimp only; c0_hfast_nogrp
                    exact hJ (c', ()) m'
                      (by dsimp only [AfterSurf]; rw [hSfy']; exact ⟨hC', hL', hm'⟩)
                · have hwx0 : s.wx = 0 := (vkCad3d_bv64_ofInt_eq_iff
                    hSrRg.2.2.2.2.2.2.2.2.2.2.2.2.1 (by unfold vkCad3dInI64; omega)).mp hc
                  have hE : vkCad3dSurfFiberY s sx = [] := by rw [hSfy]; simp [hazNe, hwx0]
                  exact hJ (cntBv, ()) mI ⟨by rw [hE]; simpa using hCnt,
                    by rw [hE]; simpa using hAccLe, by rw [hE]; simpa using hmI⟩
            · -- Case 4: Cone (`kind == 2`); `kind < 4` rules out `else`!
              have hKNe1 : s.kind ≠ vkabSurfCylinder := fun h1 => hc (by rw [h1])
              apply wp_join_group (ts := [i64]) (P := fun (c', ()) m' => AfterSurf c' m')
              · rintro _J' ⟨c', ⟨⟩⟩ m' hP; dsimp only [Blocks.get_here]; exact hJ (c', ()) m' hP
              intro _J hJ; c0_hfast_nogrp
              · have hK2 : s.kind = vkabSurfCone := by
                  have := congrArg BitVec.toNat hc; rw [vkCad3d_bv64_ofNat_toNat (by omega)] at this
                  exact this
                have hSfy : vkCad3dSurfFiberY s sx = vkCad3dPushIfInZRoot s.cy := by
                  unfold vkCad3dSurfFiberY
                  simp only [hK2, show vkabSurfCone ≠ vkabSurfPlane by decide,
                    show vkabSurfCone ≠ vkabSurfSphere by decide,
                    show vkabSurfCone ≠ vkabSurfCylinder by decide, ↓reduceIte]
                dsimp only
                apply cy_push_cy_wp lCy hSrRg.2.2.2.2.1 hCnt hAccLe hCap60 hmI
                · intro hIn hFull
                  have hP : vkCad3dSurfFiberY s sx = [s.cy] := by
                    rw [hSfy]; unfold vkCad3dPushIfInZRoot; split
                    · rfl
                    · exact absurd hIn ‹_›
                  exact cy_ovf_ret hSupp hQ'.val (by rw [← List.append_assoc]; exact hAccStep)
                    (by rw [hP]; simp) hFull hmI
                · intro c' m' hC' hL' hm'
                  dsimp only; c0_hfast_nogrp
                  exact hJ (c', ()) m'
                    (by dsimp only [AfterSurf]; rw [hSfy]; exact ⟨hC', hL', hm'⟩)
              · have hKNe2 : s.kind ≠ vkabSurfCone := fun h2 => hc (by rw [h2])
                unfold vkabSurfPlane vkabSurfCylinder vkabSurfCone vkabSurfSphere at *
                omega
    · -- Loop 1 exit (`i = ns`): Loop 2 over `sol.nodes` (slabs)
      have hiEq : iBv.toNat = sol.surfs.length := by rw [Nat.mod_eq_of_lt hNs64] at hc; omega
      have hSlabInit : acc ++ slabTail 0 = pref ++ ys := by
        rw [hiEq] at hAccEq; simpa [surfTail, slabTail] using hAccEq
      floop_inv
        (inv := fun (cntBv2, kBv, ()) mK =>
          kBv.toNat ≤ sol.nodes.length ∧
          VkCad3dHold (∃ accK : List Int,
            cntBv2.toNat = accK.length ∧ accK.length ≤ yCap ∧
            accK ++ slabTail kBv.toNat = pref ++ ys ∧
            (VkCad3dI64ArrayAt yOutPtr accK ⋆
             VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * accK.length))
               (yCap - accK.length) ⋆ R) mK))
        (μ := fun (_, kBv, ()) => sol.nodes.length - kBv.toNat)
      · fjump; exact ⟨Nat.zero_le _, ⟨acc, hCnt, hAccLe, hSlabInit, hmI⟩⟩
      · rename_i mK ih2 hkLe hHold2
        rcases hHold2.val with ⟨accK, hCntK, hAccKLe, hAccKEq, hmK⟩; c0_hfast_nogrp
        · have hkLt : kBv.toNat < sol.nodes.length := by rw [Nat.mod_eq_of_lt hNn64] at hc; exact hc
          have hk1 := vkCad3d_bv64_add1_toNat (x := kBv) (by omega)
          let nd := sol.nodes[kBv.toNat]'hkLt
          have hAccKStep : accK ++ vkCad3dNodeSlabFiberY sol.surfs nd sx ++
              slabTail (kBv.toNat + 1) = pref ++ ys := by
            rw [List.append_assoc]; unfold slabTail at hAccKEq ⊢
            rw [List.drop_eq_getElem_cons hkLt, List.flatMap_cons] at hAccKEq; exact hAccKEq
          have hFrK : (Eq mR ⋆ (VkCad3dI64ArrayAt yOutPtr accK ⋆
              VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * accK.length))
                (yCap - accK.length))) mK := by fperm hmK
          obtain ⟨hOp64, hL64, _, hHs64, _, _, lOp, lLeft, _, lHs, lZlo, lZhi⟩ :=
            cy_nodeRo_frame hFrK (hNsR kBv.toNat hkLt)
          rw [← vkCad3d_bv64_mul_off nPtr kBv 64] at lOp lLeft lHs lZlo lZhi
          let AfterNode (c' : BitVec 64) (m' : Mem 64) : Prop :=
            let acc' := accK ++ vkCad3dNodeSlabFiberY sol.surfs nd sx
            c'.toNat = acc'.length ∧ acc'.length ≤ yCap ∧
            (VkCad3dI64ArrayAt yOutPtr acc' ⋆
             VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * acc'.length))
               (yCap - acc'.length) ⋆ R) m'
          apply wp_join_group (ts := [i64]) (P := fun (c', ()) m' => AfterNode c' m')
          · rintro _Jn ⟨c', ⟨⟩⟩ m' ⟨hC', hL', hm'⟩
            dsimp only [Blocks.get_here]; c0_hfast_nogrp
            apply ih2 _ _ (by dsimp only; rw [hk1]; omega); dsimp only
            rw [hk1]; exact ⟨by omega, ⟨_, hC', hL', hAccKStep, hm'⟩⟩
          · intro _Jn hJn; apply vkCad3d_wp_load64 lOp; c0_hfast_nogrp
            · have hop0 : nd.op = vkabCsgLeaf := by
                have := congrArg BitVec.toNat hc; rw [vkCad3d_bv64_ofNat_toNat hOp64] at this
                exact this
              apply vkCad3d_wp_load64 lHs; c0_hfast_nogrp
              · have hhs1 : nd.hasSlab = 1 := by
                  have := congrArg BitVec.toNat hc; rw [vkCad3d_bv64_ofNat_toNat hHs64] at this
                  exact this
                apply vkCad3d_wp_load64 lLeft; c0_hfast_nogrp
                · have hliLt : nd.leftIdx < sol.surfs.length := by
                    rw [Nat.mod_eq_of_lt hL64, Nat.mod_eq_of_lt hNs64] at hc; exact hc
                  have hPS : sPtr + BitVec.ofNat 64 nd.leftIdx * 128#64 =
                      sPtr + BitVec.ofNat 64 (128 * nd.leftIdx) := by
                    rw [vkCad3d_bv64_mul_off, vkCad3d_bv64_ofNat_toNat hL64]
                  have hsRo : VkCad3dSurfRoAt (sPtr + BitVec.ofNat 64 nd.leftIdx * 128#64)
                      (sol.surfs[nd.leftIdx]'hliLt) mK := by
                    rw [hPS]; exact cy_surfRo_frame hFrK (hSsR nd.leftIdx hliLt).2
                  apply vkCad3d_wp_load64 lLeft; c0_hfast_nogrp; dsimp only
                  apply cy_slab_wz_wy_wp hFdiv hop0 hhs1 hliLt
                    (hSurfsV _ (List.getElem_mem hliLt))
                    (hSlabsV nd (List.getElem_mem hkLt) hop0 hhs1) hSxEq ⟨hSxLo, hSxHi⟩
                    hsRo lZlo lZhi hCntK hAccKLe hCap60 hmK
                  · intro cur mC extra hEq hPos hFull hmC
                    exact cy_ovf_ret hSupp hQ'.val
                      (by rw [← List.append_assoc, hEq]; exact hAccKStep)
                      (by simp; omega) hFull hmC
                  · intro c' m' hC' hL' hm'
                    dsimp only; c0_hfast_nogrp; exact hJn (c', ()) m' ⟨hC', hL', hm'⟩
                · have hliGe : ¬ nd.leftIdx < sol.surfs.length := by
                    rw [Nat.mod_eq_of_lt hL64, Nat.mod_eq_of_lt hNs64] at hc; omega
                  have hE : vkCad3dNodeSlabFiberY sol.surfs nd sx = [] := by
                    unfold vkCad3dNodeSlabFiberY; simp [hliGe]
                  exact hJn (cntBv2, ()) mK ⟨by rw [hE]; simpa using hCntK,
                    by rw [hE]; simpa using hAccKLe, by rw [hE]; simpa using hmK⟩
              · have hhsNe : nd.hasSlab ≠ 1 := fun h1 => hc (by rw [h1]; rfl)
                have hE : vkCad3dNodeSlabFiberY sol.surfs nd sx = [] := by
                  unfold vkCad3dNodeSlabFiberY; simp [hhsNe]
                exact hJn (cntBv2, ()) mK ⟨by rw [hE]; simpa using hCntK,
                  by rw [hE]; simpa using hAccKLe, by rw [hE]; simpa using hmK⟩
            · have hopNe : nd.op ≠ vkabCsgLeaf := fun h0 => hc (by rw [h0]; rfl)
              have hE : vkCad3dNodeSlabFiberY sol.surfs nd sx = [] := by
                unfold vkCad3dNodeSlabFiberY; simp [hopNe]
              exact hJn (cntBv2, ()) mK ⟨by rw [hE]; simpa using hCntK,
                by rw [hE]; simpa using hAccKLe, by rw [hE]; simpa using hmK⟩
        · have hkEq : kBv.toNat = sol.nodes.length := by rw [Nat.mod_eq_of_lt hNn64] at hc; omega
          rw [hkEq] at hAccKEq
          have hAccFinal : accK = pref ++ ys := by simpa [slabTail] using hAccKEq
          subst hAccFinal
          have hLenSum : (pref ++ ys).length = pref.length + ys.length := List.length_append
          have hCntEq : cntBv2 = BitVec.ofNat 64 (pref.length + ys.length) :=
            BitVec.eq_of_toNat_eq (by rw [hCntK, hLenSum, vkCad3d_bv64_ofNat_toNat (by omega)])
          rw [hCntEq]
          exact (hQ'.val _ mK).2.1 hSupp (by omega) rfl (by rw [hLenSum] at hmK; exact hmK)

#assert_std3 vkCad3d_surfValid_bounds
#assert_std3 vkCad3d_int_abs_mul_le
#assert_std3 vkCad3d_zroot_in_i64
#assert_std3 vkCad3d_floorDiv_abs_le
#assert_std3 vkCad3d_quadCeilHalf_le
#assert_std3 vkCad3d_bv64_quadCeilHalf
#assert_std3 vkCad3d_auto_supp_preloop_wp
#assert_std3 vkCad3d_push_i64_wp
#assert_std3 vkCad3d_collect_fiber_y_wp

end LeanQbe.T.Examples.BRep.Proofs
