/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiWpBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiDecompWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiPoly2Wp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Exact Analytic Surface Validation & SSI Projection Algebra (`VKernelCurvedSsiProjWp`)

FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`, `0 sorry`) WP proofs
for Layer 2 projection functions (fns 9, 10a, 10b, 11a, 11b, 12):
- `brep_vkssi_check_surf_wp` (**Tier 1 [EXPORT]**: exact `rc = 1 ↔ VkSsiSurfValid s`!)
- `brep_vkssi_build_local_chart_wp` (Tier 2: builds rational `(1,1,2)`/`(1,1,2)²` local chart
  `polys[4..7]`)
- `brep_vkssi_build_chart_polys_wp` (Tier 2: transforms to global homogeneous `(X,Y,Z,W)`)
- `brep_vkssi_eval_local_lin_wp` (Tier 2: evaluates shifted local frame `(L1,L2,L3)`)
- `brep_vkssi_eval_implicit_poly_wp` (Tier 2: evaluates exact cleared implicit curve across all
  5 surface kinds)
- `brep_vkssi_project_pair_to_chart_wp` (Tier 2 [EXPORT]: full 25-pair SSI projection producer)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Exact `i64` Overflow-Free Coordinate/Frame Arithmetic Helpers (for Tier-1 `check_surf`) -/

private theorem vkSsi_ofInt_toInt {z : Int} (h : vkSsiInI64 z) :
    (BitVec.ofInt 64 z).toInt = z := by
  unfold vkSsiInI64 at h
  rw [BitVec.toInt_ofInt]
  have h1 : (2 ^ (64 - 1) : Int) = 2 ^ 63 := by decide
  have h2 : (2 ^ 64 : Int) = 2 * 2 ^ 63 := by decide
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

private theorem vkSsi_coord_ugt_iff {z : Int} (hz : vkSsiInI64 z) :
    ((131072#64 : BitVec 64).ult (BitVec.ofInt 64 z + 65536#64) = false) ↔ vkSsiCoordOk z := by
  unfold vkSsiCoordOk vkSsiMaxCoord vkSsiInI64 at *
  have hmod : (BitVec.ofInt 64 z + 65536#64).toNat =
      ((z + 65536) % (18446744073709551616 : Int)).toNat := by
    have h1 : BitVec.ofInt 64 z + 65536#64 = BitVec.ofInt 64 (z + 65536) := by
      rw [show (65536#64 : BitVec 64) = BitVec.ofInt 64 65536 by decide, ← BitVec.ofInt_add]
    rw [h1, BitVec.toNat_ofInt]; rfl
  rw [BitVec.ult, decide_eq_false_iff_not, show (131072#64 : BitVec 64).toNat = 131072 from rfl,
    hmod]
  omega

private theorem vkSsi_ofInt_eq_iff {a b : Int} (ha : vkSsiInI64 a) (hb : vkSsiInI64 b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b := by
  constructor
  · intro h; have := congrArg BitVec.toInt h
    rwa [vkSsi_ofInt_toInt ha, vkSsi_ofInt_toInt hb] at this
  · intro h; subst h; rfl

private theorem vkSsi_ofInt_sle_iff {a b : Int} (ha : vkSsiInI64 a) (hb : vkSsiInI64 b) :
    (BitVec.ofInt 64 a).sle (BitVec.ofInt 64 b) = true ↔ a ≤ b := by
  rw [BitVec.sle_iff_toInt_le, vkSsi_ofInt_toInt ha, vkSsi_ofInt_toInt hb]

private theorem vkSsi_ofInt_sle_false_iff {a b : Int} (ha : vkSsiInI64 a) (hb : vkSsiInI64 b) :
    (BitVec.ofInt 64 a).sle (BitVec.ofInt 64 b) = false ↔ b < a := by
  have h := vkSsi_ofInt_sle_iff ha hb
  cases hval : (BitVec.ofInt 64 a).sle (BitVec.ofInt 64 b) <;> simp [hval] at h ⊢ <;> omega

private theorem vkSsi_ofInt_sub (a b : Int) :
    BitVec.ofInt 64 (a - b) = BitVec.ofInt 64 a - BitVec.ofInt 64 b := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ← BitVec.sub_eq_add_neg]

private theorem vkSsi_ofInt_dot3_eq (a1 a2 a3 b1 b2 b3 : Int) :
    BitVec.ofInt 64 a1 * BitVec.ofInt 64 b1 +
    BitVec.ofInt 64 a2 * BitVec.ofInt 64 b2 +
    BitVec.ofInt 64 a3 * BitVec.ofInt 64 b3 =
    BitVec.ofInt 64 (vkSsiDot3 a1 a2 a3 b1 b2 b3) := by
  simp only [vkSsiDot3, BitVec.ofInt_mul, BitVec.ofInt_add]

private theorem vkSsi_ofInt_det3_eq (ux uy uz vx vy vz wx wy wz : Int) :
    (BitVec.ofInt 64 uy * BitVec.ofInt 64 vz - BitVec.ofInt 64 uz * BitVec.ofInt 64 vy) *
      BitVec.ofInt 64 wx +
    (BitVec.ofInt 64 uz * BitVec.ofInt 64 vx - BitVec.ofInt 64 ux * BitVec.ofInt 64 vz) *
      BitVec.ofInt 64 wy +
    (BitVec.ofInt 64 ux * BitVec.ofInt 64 vy - BitVec.ofInt 64 uy * BitVec.ofInt 64 vx) *
      BitVec.ofInt 64 wz =
    BitVec.ofInt 64 (vkSsiDet3 ux uy uz vx vy vz wx wy wz) := by
  simp only [vkSsiDet3, BitVec.ofInt_mul, vkSsi_ofInt_sub, BitVec.ofInt_add]

private theorem vkSsi_int_mul_bound {a b : Int} {A B : Nat}
    (ha : -(A : Int) ≤ a ∧ a ≤ (A : Int)) (hb : -(B : Int) ≤ b ∧ b ≤ (B : Int)) :
    -((A * B : Nat) : Int) ≤ a * b ∧ a * b ≤ ((A * B : Nat) : Int) := by
  have h1 : a.natAbs ≤ A := by omega
  have h2 : b.natAbs ≤ B := by omega
  have h3 : (a * b).natAbs ≤ A * B := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul h1 h2
  omega

private theorem vkSsi_dot3_inI64 {a1 a2 a3 b1 b2 b3 : Int}
    (h1 : vkSsiCoordOk a1) (h2 : vkSsiCoordOk a2) (h3 : vkSsiCoordOk a3)
    (h4 : vkSsiCoordOk b1) (h5 : vkSsiCoordOk b2) (h6 : vkSsiCoordOk b3) :
    vkSsiInI64 (vkSsiDot3 a1 a2 a3 b1 b2 b3) := by
  unfold vkSsiInI64 vkSsiDot3 vkSsiCoordOk vkSsiMaxCoord at *
  have p1 := vkSsi_int_mul_bound (A := 65536) (B := 65536) h1 h4
  have p2 := vkSsi_int_mul_bound (A := 65536) (B := 65536) h2 h5
  have p3 := vkSsi_int_mul_bound (A := 65536) (B := 65536) h3 h6
  omega

private theorem vkSsi_det3_inI64 {ux uy uz vx vy vz wx wy wz : Int}
    (hux : vkSsiCoordOk ux) (huy : vkSsiCoordOk uy) (huz : vkSsiCoordOk uz)
    (hvx : vkSsiCoordOk vx) (hvy : vkSsiCoordOk vy) (hvz : vkSsiCoordOk vz)
    (hwx : vkSsiCoordOk wx) (hwy : vkSsiCoordOk wy) (hwz : vkSsiCoordOk wz) :
    vkSsiInI64 (vkSsiDet3 ux uy uz vx vy vz wx wy wz) := by
  unfold vkSsiInI64 vkSsiDet3 vkSsiCoordOk vkSsiMaxCoord at *
  have p1 := vkSsi_int_mul_bound (A := 65536) (B := 65536) huy hvz
  have p2 := vkSsi_int_mul_bound (A := 65536) (B := 65536) huz hvy
  have p3 := vkSsi_int_mul_bound (A := 65536) (B := 65536) huz hvx
  have p4 := vkSsi_int_mul_bound (A := 65536) (B := 65536) hux hvz
  have p5 := vkSsi_int_mul_bound (A := 65536) (B := 65536) hux hvy
  have p6 := vkSsi_int_mul_bound (A := 65536) (B := 65536) huy hvx
  have t1 := vkSsi_int_mul_bound (a := uy * vz - uz * vy) (A := 8589934592) (B := 65536)
    (by omega) hwx
  have t2 := vkSsi_int_mul_bound (a := uz * vx - ux * vz) (A := 8589934592) (B := 65536)
    (by omega) hwy
  have t3 := vkSsi_int_mul_bound (a := ux * vy - uy * vx) (A := 8589934592) (B := 65536)
    (by omega) hwz
  omega

private theorem vkSsi_sc_sq_cube_inI64 {sc : Nat} (hsc : sc ≤ vkSsiMaxCoordNat) :
    vkSsiInI64 ((sc : Int) * (sc : Int)) ∧ vkSsiInI64 ((sc : Int) * (sc : Int) * (sc : Int)) := by
  unfold vkSsiInI64 vkSsiMaxCoordNat at *
  have h1 := vkSsi_int_mul_bound (a := (sc : Int)) (b := (sc : Int)) (A := 65536) (B := 65536)
    (by omega) (by omega)
  have h2 := vkSsi_int_mul_bound (a := (sc : Int) * (sc : Int)) (b := (sc : Int))
    (A := 4294967296) (B := 65536) (by omega) (by omega)
  exact ⟨by omega, by omega⟩

/-! ## 2. Tier-1 `brep_vkssi_check_surf` WP Proof (fn 9, EXPORT) -/

/-- 9. [Tier 1, EXPORT] `brep_vkssi_check_surf` exact iff `VkSsiSurfValid s` WP. -/
public theorem brep_vkssi_check_surf_wp (Γ : Env) :
    ∀ xs m Q X, brepVkSsiCheckSurfSpec xs m Q X →
      Func.wp Γ brep_vkssi_check_surf.body xs m Q X := by
  dsimp [brep_vkssi_check_surf]
  rintro ⟨sPtr, ⟨⟩⟩ m Q X (⟨rfl, hQ0⟩ | ⟨hNe, s, hRo, hQ⟩)
  · unfold Func.wp brep_vkssi_check_surf_body
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro _; apply vkSsi_wp_ret1; exact hQ0
    · intro h; simp [CmpOp.evalBits] at h
  · obtain ⟨hsId32, hsK32, hsSc64,
      hcxI, hcyI, hczI, huxI, huyI, huzI, hvxI, hvyI, hvzI, hwxI, hwyI, hwzI, hr1I, hr2I,
      _, hlK, hlSc, hlCx, hlCy, hlCz, hlUx, hlUy, hlUz,
      hlVx, hlVy, hlVz, hlWx, hlWy, hlWz, hlR1, hlR2⟩ := hRo
    have hK64 : (BitVec.setWidth 64 (BitVec.ofNat 32 s.kind)).toNat = s.kind := by
      simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsK32,
        Nat.mod_eq_of_lt (by omega : s.kind < 2 ^ 64)]
    have hSc64 : (BitVec.ofNat 64 s.frameScale).toNat = s.frameScale :=
      vkSsi_bv64_ofNat_toNat hsSc64
    have hScInt : BitVec.ofNat 64 s.frameScale = BitVec.ofInt 64 (s.frameScale : Int) :=
      (BitVec.ofInt_natCast 64 s.frameScale).symm
    have hFail : ∀ h : ¬ VkSsiSurfValid s, Q (3#64, ()) m :=
      fun h => hQ 3#64 (Or.inr ⟨rfl, h⟩)
    unfold Func.wp brep_vkssi_check_surf_body
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro h0; simp only [CmpOp.evalBits, Arg.val] at h0; exact absurd (of_decide_eq_true h0) hNe
    intro _
    apply vkSsi_wp_add64; apply vkSsi_wp_load32 hlK; apply vkSsi_wp_zext32
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hlSc
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hKHi
      apply vkSsi_wp_ret1; apply hFail; intro hv
      simp only [CmpOp.evalBits, Arg.val] at hKHi
      have h := vkSsi_ult_true hKHi
      rw [hK64, show (4 : BitVec 64).toNat = 4 from rfl] at h
      have := hv.2.1; unfold vkSsiSurfTorus at this; omega
    intro hKOk
    have hsKLe : s.kind ≤ vkSsiSurfTorus := by
      simp only [CmpOp.evalBits, Arg.val] at hKOk
      have h := vkSsi_ugt_false hKOk
      rw [hK64, show (4 : BitVec 64).toNat = 4 from rfl] at h; exact h
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hSc0
      apply vkSsi_wp_ret1; apply hFail; intro hv
      simp only [CmpOp.evalBits, Arg.val] at hSc0
      have h := congrArg BitVec.toNat (of_decide_eq_true hSc0)
      rw [hSc64, show (0 : BitVec 64).toNat = 0 from rfl] at h; have := hv.2.2.1; omega
    intro hScNe0
    have hsScPos : 1 ≤ s.frameScale := by
      simp only [CmpOp.evalBits, Arg.val] at hScNe0
      have h := of_decide_eq_false hScNe0
      cases hsc : s.frameScale with
      | zero => rw [hsc] at h; exact absurd rfl h
      | succ _ => omega
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hScHi
      apply vkSsi_wp_ret1; apply hFail; intro hv
      simp only [CmpOp.evalBits, Arg.val] at hScHi
      have h := vkSsi_ult_true hScHi
      rw [hSc64, show (65536 : BitVec 64).toNat = 65536 from rfl] at h
      have := hv.2.2.2.1; unfold vkSsiMaxCoordNat at this; omega
    intro hScHiOk
    have hsScLe : s.frameScale ≤ vkSsiMaxCoordNat := by
      simp only [CmpOp.evalBits, Arg.val] at hScHiOk
      have h := vkSsi_ugt_false hScHiOk
      rw [hSc64, show (65536 : BitVec 64).toNat = 65536 from rfl] at h; exact h
    -- Load 14 i64 coordinates and check |coord| <= 65536
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hlCx
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hlCy
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hlCz
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hlUx
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hlUy
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hlUz
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hlVx
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hlVy
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hlVz
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hlWx
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hlWy
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hlWz
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hlR1
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hlR2
    -- 14 coordinate bound checks
    apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro h; apply vkSsi_wp_ret1; apply hFail; intro hv
      have := (vkSsi_coord_ugt_iff hcxI).mpr hv.2.2.2.2.1; simp [CmpOp.evalBits, this] at h
    intro hBcx; have hcxOk : vkSsiCoordOk s.cx :=
      (vkSsi_coord_ugt_iff hcxI).mp (by simpa [CmpOp.evalBits] using hBcx)
    apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro h; apply vkSsi_wp_ret1; apply hFail; intro hv
      have := (vkSsi_coord_ugt_iff hcyI).mpr hv.2.2.2.2.2.1; simp [CmpOp.evalBits, this] at h
    intro hBcy; have hcyOk : vkSsiCoordOk s.cy :=
      (vkSsi_coord_ugt_iff hcyI).mp (by simpa [CmpOp.evalBits] using hBcy)
    apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro h; apply vkSsi_wp_ret1; apply hFail; intro hv
      have := (vkSsi_coord_ugt_iff hczI).mpr hv.2.2.2.2.2.2.1; simp [CmpOp.evalBits, this] at h
    intro hBcz; have hczOk : vkSsiCoordOk s.cz :=
      (vkSsi_coord_ugt_iff hczI).mp (by simpa [CmpOp.evalBits] using hBcz)
    apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro h; apply vkSsi_wp_ret1; apply hFail; intro hv
      have := (vkSsi_coord_ugt_iff huxI).mpr hv.2.2.2.2.2.2.2.1; simp [CmpOp.evalBits, this] at h
    intro hBux; have huxOk : vkSsiCoordOk s.ux :=
      (vkSsi_coord_ugt_iff huxI).mp (by simpa [CmpOp.evalBits] using hBux)
    apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro h; apply vkSsi_wp_ret1; apply hFail; intro hv
      have := (vkSsi_coord_ugt_iff huyI).mpr hv.2.2.2.2.2.2.2.2.1; simp [CmpOp.evalBits, this] at h
    intro hBuy; have huyOk : vkSsiCoordOk s.uy :=
      (vkSsi_coord_ugt_iff huyI).mp (by simpa [CmpOp.evalBits] using hBuy)
    apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro h; apply vkSsi_wp_ret1; apply hFail; intro hv
      have := (vkSsi_coord_ugt_iff huzI).mpr hv.2.2.2.2.2.2.2.2.2.1
      simp [CmpOp.evalBits, this] at h
    intro hBuz; have huzOk : vkSsiCoordOk s.uz :=
      (vkSsi_coord_ugt_iff huzI).mp (by simpa [CmpOp.evalBits] using hBuz)
    apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro h; apply vkSsi_wp_ret1; apply hFail; intro hv
      have := (vkSsi_coord_ugt_iff hvxI).mpr hv.2.2.2.2.2.2.2.2.2.2.1
      simp [CmpOp.evalBits, this] at h
    intro hBvx; have hvxOk : vkSsiCoordOk s.vx :=
      (vkSsi_coord_ugt_iff hvxI).mp (by simpa [CmpOp.evalBits] using hBvx)
    apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro h; apply vkSsi_wp_ret1; apply hFail; intro hv
      have := (vkSsi_coord_ugt_iff hvyI).mpr hv.2.2.2.2.2.2.2.2.2.2.2.1
      simp [CmpOp.evalBits, this] at h
    intro hBvy; have hvyOk : vkSsiCoordOk s.vy :=
      (vkSsi_coord_ugt_iff hvyI).mp (by simpa [CmpOp.evalBits] using hBvy)
    apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro h; apply vkSsi_wp_ret1; apply hFail; intro hv
      have := (vkSsi_coord_ugt_iff hvzI).mpr hv.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp [CmpOp.evalBits, this] at h
    intro hBvz; have hvzOk : vkSsiCoordOk s.vz :=
      (vkSsi_coord_ugt_iff hvzI).mp (by simpa [CmpOp.evalBits] using hBvz)
    apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro h; apply vkSsi_wp_ret1; apply hFail; intro hv
      have := (vkSsi_coord_ugt_iff hwxI).mpr hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp [CmpOp.evalBits, this] at h
    intro hBwx; have hwxOk : vkSsiCoordOk s.wx :=
      (vkSsi_coord_ugt_iff hwxI).mp (by simpa [CmpOp.evalBits] using hBwx)
    apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro h; apply vkSsi_wp_ret1; apply hFail; intro hv
      have := (vkSsi_coord_ugt_iff hwyI).mpr hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp [CmpOp.evalBits, this] at h
    intro hBwy; have hwyOk : vkSsiCoordOk s.wy :=
      (vkSsi_coord_ugt_iff hwyI).mp (by simpa [CmpOp.evalBits] using hBwy)
    apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro h; apply vkSsi_wp_ret1; apply hFail; intro hv
      have := (vkSsi_coord_ugt_iff hwzI).mpr hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp [CmpOp.evalBits, this] at h
    intro hBwz; have hwzOk : vkSsiCoordOk s.wz :=
      (vkSsi_coord_ugt_iff hwzI).mp (by simpa [CmpOp.evalBits] using hBwz)
    apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro h; apply vkSsi_wp_ret1; apply hFail; intro hv
      have := (vkSsi_coord_ugt_iff hr1I).mpr hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp [CmpOp.evalBits, this] at h
    intro hBr1; have hr1Ok : vkSsiCoordOk s.r1 :=
      (vkSsi_coord_ugt_iff hr1I).mp (by simpa [CmpOp.evalBits] using hBr1)
    apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro h; apply vkSsi_wp_ret1; apply hFail; intro hv
      have := (vkSsi_coord_ugt_iff hr2I).mpr hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp [CmpOp.evalBits, this] at h
    intro hBr2; have hr2Ok : vkSsiCoordOk s.r2 :=
      (vkSsi_coord_ugt_iff hr2I).mp (by simpa [CmpOp.evalBits] using hBr2)
    -- Frame orthonormal & right-handedness checks
    obtain ⟨hS2I, hS3I⟩ := vkSsi_sc_sq_cube_inI64 hsScLe
    have h0I : vkSsiInI64 0 := by unfold vkSsiInI64; omega
    have hS2Eq : BitVec.ofNat 64 s.frameScale * BitVec.ofNat 64 s.frameScale =
        BitVec.ofInt 64 ((s.frameScale : Int) * (s.frameScale : Int)) := by
      rw [hScInt, ← BitVec.ofInt_mul]
    have hS3Eq : BitVec.ofNat 64 s.frameScale * BitVec.ofNat 64 s.frameScale *
        BitVec.ofNat 64 s.frameScale =
        BitVec.ofInt 64 ((s.frameScale : Int) * (s.frameScale : Int) * (s.frameScale : Int)) := by
      rw [hS2Eq, hScInt, ← BitVec.ofInt_mul]
    apply vkSsi_wp_mul64 -- s2 = sci * sci
    -- U·U == s2
    apply vkSsi_wp_mul64; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
    apply vkSsi_wp_mul64; apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro h; apply vkSsi_wp_ret1; apply hFail; intro hv
      simp only [CmpOp.evalBits, Arg.val] at h
      have hne := of_decide_eq_true h
      rw [vkSsi_ofInt_dot3_eq, hS2Eq] at hne
      exact hne (congrArg (BitVec.ofInt 64) hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    intro hUU
    have hUUEq : vkSsiDot3 s.ux s.uy s.uz s.ux s.uy s.uz =
        (s.frameScale : Int) * (s.frameScale : Int) := by
      simp only [CmpOp.evalBits, Arg.val] at hUU
      have heq := Classical.byContradiction (of_decide_eq_false hUU)
      rw [vkSsi_ofInt_dot3_eq, hS2Eq] at heq
      exact (vkSsi_ofInt_eq_iff (vkSsi_dot3_inI64 huxOk huyOk huzOk huxOk huyOk huzOk) hS2I).mp heq
    -- V·V == s2
    apply vkSsi_wp_mul64; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
    apply vkSsi_wp_mul64; apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro h; apply vkSsi_wp_ret1; apply hFail; intro hv
      simp only [CmpOp.evalBits, Arg.val] at h
      have hne := of_decide_eq_true h
      rw [vkSsi_ofInt_dot3_eq, hS2Eq] at hne
      exact hne (congrArg (BitVec.ofInt 64) hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    intro hVV
    have hVVEq : vkSsiDot3 s.vx s.vy s.vz s.vx s.vy s.vz =
        (s.frameScale : Int) * (s.frameScale : Int) := by
      simp only [CmpOp.evalBits, Arg.val] at hVV
      have heq := Classical.byContradiction (of_decide_eq_false hVV)
      rw [vkSsi_ofInt_dot3_eq, hS2Eq] at heq
      exact (vkSsi_ofInt_eq_iff (vkSsi_dot3_inI64 hvxOk hvyOk hvzOk hvxOk hvyOk hvzOk) hS2I).mp heq
    -- W·W == s2
    apply vkSsi_wp_mul64; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
    apply vkSsi_wp_mul64; apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro h; apply vkSsi_wp_ret1; apply hFail; intro hv
      simp only [CmpOp.evalBits, Arg.val] at h
      have hne := of_decide_eq_true h
      rw [vkSsi_ofInt_dot3_eq, hS2Eq] at hne
      exact hne (congrArg (BitVec.ofInt 64) hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    intro hWW
    have hWWEq : vkSsiDot3 s.wx s.wy s.wz s.wx s.wy s.wz =
        (s.frameScale : Int) * (s.frameScale : Int) := by
      simp only [CmpOp.evalBits, Arg.val] at hWW
      have heq := Classical.byContradiction (of_decide_eq_false hWW)
      rw [vkSsi_ofInt_dot3_eq, hS2Eq] at heq
      exact (vkSsi_ofInt_eq_iff (vkSsi_dot3_inI64 hwxOk hwyOk hwzOk hwxOk hwyOk hwzOk) hS2I).mp heq
    -- U·V == 0
    apply vkSsi_wp_mul64; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
    apply vkSsi_wp_mul64; apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro h; apply vkSsi_wp_ret1; apply hFail; intro hv
      simp only [CmpOp.evalBits, Arg.val] at h
      have hne := of_decide_eq_true h
      rw [vkSsi_ofInt_dot3_eq, show (0 : BitVec 64) = BitVec.ofInt 64 0 by decide] at hne
      exact hne (congrArg (BitVec.ofInt 64) hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    intro hUV
    have hUVEq : vkSsiDot3 s.ux s.uy s.uz s.vx s.vy s.vz = 0 := by
      simp only [CmpOp.evalBits, Arg.val] at hUV
      have heq := Classical.byContradiction (of_decide_eq_false hUV)
      rw [vkSsi_ofInt_dot3_eq, show (0 : BitVec 64) = BitVec.ofInt 64 0 by decide] at heq
      exact (vkSsi_ofInt_eq_iff (vkSsi_dot3_inI64 huxOk huyOk huzOk hvxOk hvyOk hvzOk) h0I).mp heq
    -- V·W == 0
    apply vkSsi_wp_mul64; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
    apply vkSsi_wp_mul64; apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro h; apply vkSsi_wp_ret1; apply hFail; intro hv
      simp only [CmpOp.evalBits, Arg.val] at h
      have hne := of_decide_eq_true h
      rw [vkSsi_ofInt_dot3_eq, show (0 : BitVec 64) = BitVec.ofInt 64 0 by decide] at hne
      exact hne (congrArg (BitVec.ofInt 64) hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    intro hVW
    have hVWEq : vkSsiDot3 s.vx s.vy s.vz s.wx s.wy s.wz = 0 := by
      simp only [CmpOp.evalBits, Arg.val] at hVW
      have heq := Classical.byContradiction (of_decide_eq_false hVW)
      rw [vkSsi_ofInt_dot3_eq, show (0 : BitVec 64) = BitVec.ofInt 64 0 by decide] at heq
      exact (vkSsi_ofInt_eq_iff (vkSsi_dot3_inI64 hvxOk hvyOk hvzOk hwxOk hwyOk hwzOk) h0I).mp heq
    -- W·U == 0
    apply vkSsi_wp_mul64; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
    apply vkSsi_wp_mul64; apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro h; apply vkSsi_wp_ret1; apply hFail; intro hv
      simp only [CmpOp.evalBits, Arg.val] at h
      have hne := of_decide_eq_true h
      rw [vkSsi_ofInt_dot3_eq, show (0 : BitVec 64) = BitVec.ofInt 64 0 by decide] at hne
      exact hne (congrArg (BitVec.ofInt 64) hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    intro hWU
    have hWUEq : vkSsiDot3 s.wx s.wy s.wz s.ux s.uy s.uz = 0 := by
      simp only [CmpOp.evalBits, Arg.val] at hWU
      have heq := Classical.byContradiction (of_decide_eq_false hWU)
      rw [vkSsi_ofInt_dot3_eq, show (0 : BitVec 64) = BitVec.ofInt 64 0 by decide] at heq
      exact (vkSsi_ofInt_eq_iff (vkSsi_dot3_inI64 hwxOk hwyOk hwzOk huxOk huyOk huzOk) h0I).mp heq
    -- det(U, V, W) == s^3
    apply vkSsi_wp_mul64; apply vkSsi_wp_mul64; apply vkSsi_wp_sub64; apply vkSsi_wp_mul64
    apply vkSsi_wp_mul64; apply vkSsi_wp_mul64; apply vkSsi_wp_sub64; apply vkSsi_wp_mul64
    apply vkSsi_wp_add64
    apply vkSsi_wp_mul64; apply vkSsi_wp_mul64; apply vkSsi_wp_sub64; apply vkSsi_wp_mul64
    apply vkSsi_wp_add64; apply vkSsi_wp_mul64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro h; apply vkSsi_wp_ret1; apply hFail; intro hv
      simp only [CmpOp.evalBits, Arg.val] at h
      have hne := of_decide_eq_true h
      rw [vkSsi_ofInt_det3_eq, hS3Eq] at hne
      exact hne (congrArg (BitVec.ofInt 64) hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    intro hDet
    have hDetEq : vkSsiDet3 s.ux s.uy s.uz s.vx s.vy s.vz s.wx s.wy s.wz =
        (s.frameScale : Int) * (s.frameScale : Int) * (s.frameScale : Int) := by
      simp only [CmpOp.evalBits, Arg.val] at hDet
      have heq := Classical.byContradiction (of_decide_eq_false hDet)
      rw [vkSsi_ofInt_det3_eq, hS3Eq] at heq
      exact (vkSsi_ofInt_eq_iff
        (vkSsi_det3_inI64 huxOk huyOk huzOk hvxOk hvyOk hvzOk hwxOk hwyOk hwzOk) hS3I).mp heq
    -- Surface-kind parameter checks: CYLINDER/SPHERE, CONE, TORUS
    have hKindEq : ∀ (kBv : BitVec 64) (k : Nat), kBv.toNat = k →
        (decide (BitVec.setWidth 64 (BitVec.ofNat 32 s.kind) = kBv) = true ↔ s.kind = k) := by
      intro kBv k hk
      rw [decide_eq_true_eq]
      constructor
      · intro h; have := congrArg BitVec.toNat h; rwa [hK64, hk] at this
      · intro h; apply BitVec.eq_of_toNat_eq; rw [hK64, hk]; exact h
    apply wp_join_group (ts := []) (P := fun () ml =>
      ml = m ∧ ((s.kind = vkSsiSurfCylinder ∨ s.kind = vkSsiSurfSphere) → 0 < s.r1))
    · rintro _J1 ⟨⟩ ml ⟨rfl, hCylSph⟩
      apply vkSsi_wp_blk
      apply wp_join_group (ts := []) (P := fun () ml2 =>
        ml2 = ml ∧ (s.kind = vkSsiSurfCone → 0 < s.r1 ∧ 0 < s.r2))
      · rintro _J2 ⟨⟩ ml2 ⟨rfl, hCone⟩
        apply vkSsi_wp_blk
        have hRetOk : ∀ hTorus : s.kind = vkSsiSurfTorus → 0 < s.r2 ∧ s.r2 < s.r1,
            Q (1#64, ()) ml2 := fun hTorus =>
          hQ 1#64 (Or.inl ⟨rfl, ⟨hsId32, hsKLe, hsScPos, hsScLe,
            hcxOk, hcyOk, hczOk, huxOk, huyOk, huzOk, hvxOk, hvyOk, hvzOk,
            hwxOk, hwyOk, hwzOk, hr1Ok, hr2Ok,
            hUUEq, hVVEq, hWWEq, hUVEq, hVWEq, hWUEq, hDetEq, hCylSph, hCone, hTorus⟩⟩)
        apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro hKT
          simp only [CmpOp.evalBits, Arg.val] at hKT
          have hk4 : s.kind = vkSsiSurfTorus := (hKindEq 4 4 rfl).mp hKT
          apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro hR2Le0
            apply vkSsi_wp_ret1; apply hFail; intro hv
            simp only [CmpOp.evalBits, Arg.val] at hR2Le0
            have hle : s.r2 ≤ 0 := (vkSsi_ofInt_sle_iff hr2I h0I).mp hR2Le0
            have := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hk4; omega
          intro hR2Gt0
          simp only [CmpOp.evalBits, Arg.val] at hR2Gt0
          have hr2Pos : 0 < s.r2 := (vkSsi_ofInt_sle_false_iff hr2I h0I).mp hR2Gt0
          apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro hR2GeR1
            apply vkSsi_wp_ret1; apply hFail; intro hv
            simp only [CmpOp.evalBits, Arg.val] at hR2GeR1
            have hle : s.r1 ≤ s.r2 := (vkSsi_ofInt_sle_iff hr1I hr2I).mp hR2GeR1
            have := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hk4; omega
          intro hR2LtR1
          simp only [CmpOp.evalBits, Arg.val] at hR2LtR1
          have hr2LtR1 : s.r2 < s.r1 := (vkSsi_ofInt_sle_false_iff hr1I hr2I).mp hR2LtR1
          apply vkSsi_wp_ret1; exact hRetOk (fun _ => ⟨hr2Pos, hr2LtR1⟩)
        · intro hNotT
          simp only [CmpOp.evalBits, Arg.val] at hNotT
          have hne4 : s.kind ≠ vkSsiSurfTorus := fun h =>
            of_decide_eq_false hNotT (BitVec.eq_of_toNat_eq (by rw [hK64, h]; rfl))
          apply vkSsi_wp_ret1; exact hRetOk (fun h => absurd h hne4)
      · intro J2 hJ2
        apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro hKC
          simp only [CmpOp.evalBits, Arg.val] at hKC
          have hk2 : s.kind = vkSsiSurfCone := (hKindEq 2 2 rfl).mp hKC
          apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro hR1Le0
            apply vkSsi_wp_ret1; apply hFail; intro hv
            simp only [CmpOp.evalBits, Arg.val] at hR1Le0
            have hle : s.r1 ≤ 0 := (vkSsi_ofInt_sle_iff hr1I h0I).mp hR1Le0
            have := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk2; omega
          intro hR1Gt0
          simp only [CmpOp.evalBits, Arg.val] at hR1Gt0
          have hr1Pos : 0 < s.r1 := (vkSsi_ofInt_sle_false_iff hr1I h0I).mp hR1Gt0
          apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro hR2Le0
            apply vkSsi_wp_ret1; apply hFail; intro hv
            simp only [CmpOp.evalBits, Arg.val] at hR2Le0
            have hle : s.r2 ≤ 0 := (vkSsi_ofInt_sle_iff hr2I h0I).mp hR2Le0
            have := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk2; omega
          intro hR2Gt0
          simp only [CmpOp.evalBits, Arg.val] at hR2Gt0
          have hr2Pos : 0 < s.r2 := (vkSsi_ofInt_sle_false_iff hr2I h0I).mp hR2Gt0
          apply vkSsi_wp_jump; exact hJ2 () ml ⟨rfl, fun _ => ⟨hr1Pos, hr2Pos⟩⟩
        · intro hNotC
          simp only [CmpOp.evalBits, Arg.val] at hNotC
          have hne2 : s.kind ≠ vkSsiSurfCone := fun h =>
            of_decide_eq_false hNotC (BitVec.eq_of_toNat_eq (by rw [hK64, h]; rfl))
          apply vkSsi_wp_jump; exact hJ2 () ml ⟨rfl, fun h => absurd h hne2⟩
    · intro J1 hJ1
      apply wp_join_group (ts := []) (P := fun () ml =>
        ml = m ∧ (s.kind = vkSsiSurfCylinder ∨ s.kind = vkSsiSurfSphere))
      · rintro _Jcs ⟨⟩ ml ⟨rfl, hCS⟩
        apply vkSsi_wp_blk; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro hR1Le0
          apply vkSsi_wp_ret1; apply hFail; intro hv
          simp only [CmpOp.evalBits, Arg.val] at hR1Le0
          have hle : s.r1 ≤ 0 := (vkSsi_ofInt_sle_iff hr1I h0I).mp hR1Le0
          have := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hCS; omega
        intro hR1Gt0
        simp only [CmpOp.evalBits, Arg.val] at hR1Gt0
        have hr1Pos : 0 < s.r1 := (vkSsi_ofInt_sle_false_iff hr1I h0I).mp hR1Gt0
        apply vkSsi_wp_jump; exact hJ1 () ml ⟨rfl, fun _ => hr1Pos⟩
      · intro Jcs hJcs
        apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro hK1
          simp only [CmpOp.evalBits, Arg.val] at hK1
          have hk1 : s.kind = vkSsiSurfCylinder := (hKindEq 1 1 rfl).mp hK1
          apply vkSsi_wp_jump; exact hJcs () m ⟨rfl, Or.inl hk1⟩
        intro hNot1
        apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro hK3
          simp only [CmpOp.evalBits, Arg.val] at hK3
          have hk3 : s.kind = vkSsiSurfSphere := (hKindEq 3 3 rfl).mp hK3
          apply vkSsi_wp_jump; exact hJcs () m ⟨rfl, Or.inr hk3⟩
        intro hNot3
        simp only [CmpOp.evalBits, Arg.val] at hNot1 hNot3
        have hne1 : s.kind ≠ vkSsiSurfCylinder := fun h =>
          of_decide_eq_false hNot1 (BitVec.eq_of_toNat_eq (by rw [hK64, h]; rfl))
        have hne3 : s.kind ≠ vkSsiSurfSphere := fun h =>
          of_decide_eq_false hNot3 (BitVec.eq_of_toNat_eq (by rw [hK64, h]; rfl))
        apply vkSsi_wp_jump
        exact hJ1 () m ⟨rfl, fun h => h.elim (fun h1 => absurd h1 hne1) (fun h3 => absurd h3 hne3)⟩

/-! ## 3. `VkSsiProjScr` 12-Slot Algebra & Straight-Line `poly2_*` Call Combinators -/

private theorem vkSsi_foldr_sep_imp {l : List Nat} {f g : Nat → Mem 64 → Prop}
    {F : Mem 64 → Prop} {m : Mem 64}
    (himp : ∀ x ∈ l, ∀ m1, f x m1 → g x m1)
    (hm : (l.foldr (fun x acc => f x ⋆ acc) emp ⋆ F) m) :
    (l.foldr (fun x acc => g x ⋆ acc) emp ⋆ F) m := by
  induction l generalizing F m with
  | nil => exact hm
  | cons a t ih =>
    simp only [List.foldr_cons] at hm ⊢
    obtain ⟨m1, m2, hu, hdj, hA, hB⟩ := sep_iff.mp (fperm% hm : (f a ⋆ _) m)
    have hA' := himp a (by simp) m1 hA
    have h1 : (t.foldr (fun x acc => f x ⋆ acc) emp ⋆ (g a ⋆ F)) m :=
      fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, hA', hB⟩ : (g a ⋆ _) m)
    have h2 := ih (fun x hx => himp x (by simp [hx])) h1
    exact fperm% h2

private theorem vkSsi_foldr_sep_carve {l : List Nat} {f : Nat → Mem 64 → Prop} {k : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hmem : k ∈ l)
    (hm : (l.foldr (fun x acc => f x ⋆ acc) emp ⋆ F) m) :
    (f k ⋆ (l.erase k).foldr (fun x acc => f x ⋆ acc) emp ⋆ F) m := by
  induction l generalizing F m with
  | nil => cases hmem
  | cons a t ih =>
    simp only [List.foldr_cons] at hm
    by_cases hka : a = k
    · subst hka; simp only [List.erase_cons_head]; exact fperm% hm
    · simp only [List.erase_cons_tail (by simp [hka] : ¬(a == k) = true), List.foldr_cons]
      have hmem' : k ∈ t := by
        rcases List.mem_cons.mp hmem with rfl | ht
        · exact absurd rfl hka
        · exact ht
      have h1 := ih hmem' (fperm% hm : (t.foldr (fun x acc => f x ⋆ acc) emp ⋆ (f a ⋆ F)) m)
      exact fperm% h1

private theorem vkSsi_foldr_sep_uncarve {l : List Nat} {f g : Nat → Mem 64 → Prop} {k : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hnd : l.Nodup) (hmem : k ∈ l)
    (hfg : ∀ x ∈ l, x ≠ k → f x = g x)
    (hm : (g k ⋆ (l.erase k).foldr (fun x acc => f x ⋆ acc) emp ⋆ F) m) :
    (l.foldr (fun x acc => g x ⋆ acc) emp ⋆ F) m := by
  induction l generalizing F m with
  | nil => cases hmem
  | cons a t ih =>
    obtain ⟨hnotIn, hndT⟩ := List.nodup_cons.mp hnd
    simp only [List.foldr_cons]
    by_cases hka : a = k
    · subst hka
      simp only [List.erase_cons_head] at hm
      have h1 : (t.foldr (fun x acc => g x ⋆ acc) emp ⋆ (g a ⋆ F)) m :=
        vkSsi_foldr_sep_imp (fun x hx m1 h1 => by
          have hne : x ≠ a := fun h => hnotIn (h ▸ hx)
          rwa [← hfg x (by simp [hx]) hne]) (fperm% hm)
      exact fperm% h1
    · simp only [List.erase_cons_tail (by simp [hka] : ¬(a == k) = true), List.foldr_cons] at hm
      have hmem' : k ∈ t := by
        rcases List.mem_cons.mp hmem with rfl | ht
        · exact absurd rfl hka
        · exact ht
      have hga : f a = g a := hfg a (by simp) hka
      have h1 : (g k ⋆ (t.erase k).foldr (fun x acc => f x ⋆ acc) emp ⋆ (g a ⋆ F)) m := by
        rw [← hga]; exact fperm% hm
      have h2 := ih hndT hmem' (fun x hx => hfg x (by simp [hx])) h1
      exact fperm% h2

private theorem vkSsi_poly2Slot_split_words {p c : BitVec 64} {m : Mem 64}
    (hm : VkSsiPoly2BufSlot p c 13 m) :
    (VkSsiWordSlots p 4 ⋆ VkSsiWordSlots c (4 * 169)) m := by
  rcases hm with ⟨lu, lv, _, ha⟩
  obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp ha
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨[c, lu, lv, BitVec.ofNat 64 13], rfl, h1⟩, h2⟩

private theorem vkSsi_foldr_range_join_slots (base : BitVec 64) (stride : Nat) :
    ∀ (k : Nat) (F : Mem 64 → Prop) (m : Mem 64),
      ((List.range k).foldr
        (fun i acc => VkSsiWordSlots (base + BitVec.ofNat 64 (8 * (stride * i))) stride ⋆ acc)
        emp ⋆ F) m →
      (VkSsiWordSlots base (stride * k) ⋆ F) m
  | 0, _, _, hm => by
    simp only [Nat.mul_zero, vkSsiWordSlots_zero]; exact hm
  | k + 1, F, m, hm => by
    rw [List.range_succ] at hm
    have hcarve := vkSsi_foldr_sep_carve (k := k) (by simp) hm
    have herase : (List.range k ++ [k]).erase k = List.range k := by
      rw [List.erase_append_right _ (by simp [List.mem_range])]
      simp
    rw [herase] at hcarve
    have h1 := vkSsi_foldr_range_join_slots base stride k
      (VkSsiWordSlots (base + BitVec.ofNat 64 (8 * (stride * k))) stride ⋆ F) m (fperm% hcarve)
    have h2 := vkSsiWordSlots_join_sep (fperm% h1)
    rwa [show stride * k + stride = stride * (k + 1) by rw [Nat.mul_succ]] at h2

private theorem vkSsi_foldr_range_split_slots (base : BitVec 64) (stride : Nat) :
    ∀ (k : Nat) (F : Mem 64 → Prop) (m : Mem 64),
      (VkSsiWordSlots base (stride * k) ⋆ F) m →
      ((List.range k).foldr
        (fun i acc => VkSsiWordSlots (base + BitVec.ofNat 64 (8 * (stride * i))) stride ⋆ acc)
        emp ⋆ F) m
  | 0, _, _, hm => by
    simp only [List.range_zero, List.foldr_nil, Nat.mul_zero, vkSsiWordSlots_zero] at hm ⊢; exact hm
  | k + 1, F, m, hm => by
    rw [Nat.mul_succ] at hm
    have hsp := vkSsiWordSlots_split_sep hm
    have h1 := vkSsi_foldr_range_split_slots base stride k
      (VkSsiWordSlots (base + BitVec.ofNat 64 (8 * (stride * k))) stride ⋆ F) m (fperm% hsp)
    rw [List.range_succ]
    have hnd : (List.range k ++ [k]).Nodup := by
      rw [List.nodup_append]; exact ⟨List.nodup_range, by simp,
        fun a ha b hb => by simp [List.mem_range] at ha hb; omega⟩
    have herase : (List.range k ++ [k]).erase k = List.range k := by
      rw [List.erase_append_right _ (by simp [List.mem_range])]; simp
    exact vkSsi_foldr_sep_uncarve (k := k) hnd (by simp) (fun _ _ _ => rfl)
      (by rw [herase]; exact fperm% h1)

public theorem vkSsiProjScrMaskAt_to_at {scrPtr : BitVec 64} {st : VkAlgArenaState}
    {mask : Nat → Bool} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiProjScrMaskAt scrPtr st mask ⋆ F) m) :
    (VkSsiProjScrAt scrPtr ⋆ F) m := by
  obtain ⟨mS, mF, hu, hdj, ⟨numsPtr, polysPtr, nCap, pCap, hnLo, hnHi, hpLo, hpHi, hS⟩, hF⟩ :=
    sep_iff.mp hm
  have h1 : ((List.range 12).foldr (fun k acc =>
      let pK := polysPtr + BitVec.ofNat 64 (32 * k)
      let cK := numsPtr + BitVec.ofNat 64 (32 * (169 * k))
      (if mask k then VkSsiPoly2BufAt pK cK 13 st else VkSsiPoly2BufSlot pK cK 13) ⋆ acc) emp ⋆
      (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F)) m :=
    fperm% (sep_iff.mpr ⟨mS, mF, hu, hdj, hS, hF⟩ : ((_ ⋆ _) ⋆ F) m)
  have h2 := vkSsi_foldr_sep_imp (g := fun k =>
      VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (8 * (4 * k))) 4 ⋆
      VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (8 * (676 * k))) 676)
    (fun k _ m1 h1 => by
      have hslot : VkSsiPoly2BufSlot (polysPtr + BitVec.ofNat 64 (32 * k))
          (numsPtr + BitVec.ofNat 64 (32 * (169 * k))) 13 m1 := by
        by_cases hmk : mask k = true
        · simp only [hmk, ite_true] at h1
          have h2 : (VkSsiPoly2BufAt (polysPtr + BitVec.ofNat 64 (32 * k))
              (numsPtr + BitVec.ofNat 64 (32 * (169 * k))) 13 st ⋆ emp) m1 := by rwa [sep_emp]
          have h3 := vkSsiPoly2BufAt_to_slot h2; rwa [sep_emp] at h3
        · simpa [hmk] using h1
      have hsp := vkSsi_poly2Slot_split_words hslot
      rwa [show 32 * k = 8 * (4 * k) by omega, show 32 * (169 * k) = 8 * (676 * k) by omega,
        show 4 * 169 = 676 by decide] at hsp) h1
  have hsep : ∀ (l : List Nat) (f1 f2 : Nat → Mem 64 → Prop) (G : Mem 64 → Prop) (m' : Mem 64),
      (l.foldr (fun x acc => (f1 x ⋆ f2 x) ⋆ acc) emp ⋆ G) m' →
      (l.foldr (fun x acc => f1 x ⋆ acc) emp ⋆ l.foldr (fun x acc => f2 x ⋆ acc) emp ⋆ G) m' := by
    intro l f1 f2
    induction l with
    | nil => intro G m' h'; simp only [List.foldr_nil] at h' ⊢; exact fperm% h'
    | cons a t ih =>
      intro G m' h'
      simp only [List.foldr_cons] at h' ⊢
      have h'1 := ih (f1 a ⋆ f2 a ⋆ G) m' (fperm% h')
      exact fperm% h'1
  have h3 := hsep (List.range 12) _ _ _ m h2
  have h4 := vkSsi_foldr_range_join_slots polysPtr 4 12 _ m (fperm% h3)
  have h5 := vkSsi_foldr_range_join_slots numsPtr 676 12 _ m (fperm% h4)
  have hJoinN : (VkSsiWordSlots numsPtr (4 * nCap) ⋆
      (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       VkSsiWordSlots polysPtr (4 * 12) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F)) m := by
    have hA : (VkSsiWordSlots numsPtr (676 * 12) ⋆
        VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (8 * (676 * 12))) (4 * (nCap - 2028)) ⋆
        (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
         VkSsiWordSlots polysPtr (4 * 12) ⋆
         VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F)) m := by
      rw [show 8 * (676 * 12) = 32 * 2028 by decide]; exact fperm% h5
    have hJ := vkSsiWordSlots_join_sep hA
    rwa [show 676 * 12 + 4 * (nCap - 2028) = 4 * nCap by omega] at hJ
  have hJoinP : (VkSsiWordSlots polysPtr (4 * pCap) ⋆
      (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       VkSsiWordSlots numsPtr (4 * nCap) ⋆ F)) m := by
    have hA : (VkSsiWordSlots polysPtr (4 * 12) ⋆
        VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (8 * (4 * 12))) (4 * (pCap - 12)) ⋆
        (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
         VkSsiWordSlots numsPtr (4 * nCap) ⋆ F)) m := by
      rw [show 8 * (4 * 12) = 32 * 12 by decide]; exact fperm% hJoinN
    have hJ := vkSsiWordSlots_join_sep hA
    rwa [show 4 * 12 + 4 * (pCap - 12) = 4 * pCap by omega] at hJ
  have hFin : ((array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
      VkSsiWordSlots numsPtr (4 * nCap) ⋆ VkSsiWordSlots polysPtr (4 * pCap)) ⋆ F) m :=
    fperm% hJoinP
  obtain ⟨m1', m2', hu', hdj', h1', h2'⟩ := sep_iff.mp hFin
  exact sep_iff.mpr ⟨m1', m2', hu', hdj',
    ⟨numsPtr, polysPtr, nCap, pCap, hnLo, hnHi, hpLo, hpHi, h1'⟩, h2'⟩

public theorem vkSsiProjScrMaskAt_extends {scrPtr : BitVec 64} {s1 s2 : VkAlgArenaState}
    {mask : Nat → Bool} {F : Mem 64 → Prop} {m : Mem 64}
    (h1 : s1.Wf) (h2 : s2.Wf) (hext : s1.Extends s2)
    (hm : (VkSsiProjScrMaskAt scrPtr s1 mask ⋆ F) m) :
    (VkSsiProjScrMaskAt scrPtr s2 mask ⋆ F) m := by
  obtain ⟨mS, mF, hu, hdj, ⟨numsPtr, polysPtr, nCap, pCap, hnLo, hnHi, hpLo, hpHi, hS⟩, hF⟩ :=
    sep_iff.mp hm
  have h0 : ((List.range 12).foldr (fun k acc =>
      let pK := polysPtr + BitVec.ofNat 64 (32 * k)
      let cK := numsPtr + BitVec.ofNat 64 (32 * (169 * k))
      (if mask k then VkSsiPoly2BufAt pK cK 13 s1 else VkSsiPoly2BufSlot pK cK 13) ⋆ acc) emp ⋆
      (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F)) m :=
    fperm% (sep_iff.mpr ⟨mS, mF, hu, hdj, hS, hF⟩ : ((_ ⋆ _) ⋆ F) m)
  have h1' := vkSsi_foldr_sep_imp
    (g := fun k =>
      let pK := polysPtr + BitVec.ofNat 64 (32 * k)
      let cK := numsPtr + BitVec.ofNat 64 (32 * (169 * k))
      if mask k then VkSsiPoly2BufAt pK cK 13 s2 else VkSsiPoly2BufSlot pK cK 13)
    (fun k _ m1 h => by
      by_cases hmk : mask k = true
      · simp only [hmk, ite_true] at h ⊢
        have h' : (VkSsiPoly2BufAt (polysPtr + BitVec.ofNat 64 (32 * k))
            (numsPtr + BitVec.ofNat 64 (32 * (169 * k))) 13 s1 ⋆ emp) m1 := by rwa [sep_emp]
        have h'' := vkSsiPoly2BufAt_extends h1 h2 hext h'; rwa [sep_emp] at h''
      · simpa [hmk] using h) h0
  have hFin : ((array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
      (List.range 12).foldr (fun k acc =>
        let pK := polysPtr + BitVec.ofNat 64 (32 * k)
        let cK := numsPtr + BitVec.ofNat 64 (32 * (169 * k))
        (if mask k then VkSsiPoly2BufAt pK cK 13 s2 else VkSsiPoly2BufSlot pK cK 13) ⋆ acc) emp ⋆
      VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
      VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12))) ⋆ F) m :=
    fperm% h1'
  obtain ⟨m1', m2', hu', hdj', hA', hB'⟩ := sep_iff.mp hFin
  exact sep_iff.mpr ⟨m1', m2', hu', hdj',
    ⟨numsPtr, polysPtr, nCap, pCap, hnLo, hnHi, hpLo, hpHi, hA'⟩, hB'⟩

public theorem vkSsiProjScrMaskAt_weaken {scrPtr : BitVec 64} {st : VkAlgArenaState}
    {m1 m2 : Nat → Bool} {F : Mem 64 → Prop} {m : Mem 64}
    (hsub : ∀ k, k < 12 → m2 k = true → m1 k = true)
    (hm : (VkSsiProjScrMaskAt scrPtr st m1 ⋆ F) m) :
    (VkSsiProjScrMaskAt scrPtr st m2 ⋆ F) m := by
  obtain ⟨mS, mF, hu, hdj, ⟨numsPtr, polysPtr, nCap, pCap, hnLo, hnHi, hpLo, hpHi, hS⟩, hF⟩ :=
    sep_iff.mp hm
  have h0 : ((List.range 12).foldr (fun k acc =>
      let pK := polysPtr + BitVec.ofNat 64 (32 * k)
      let cK := numsPtr + BitVec.ofNat 64 (32 * (169 * k))
      (if m1 k then VkSsiPoly2BufAt pK cK 13 st else VkSsiPoly2BufSlot pK cK 13) ⋆ acc) emp ⋆
      (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F)) m :=
    fperm% (sep_iff.mpr ⟨mS, mF, hu, hdj, hS, hF⟩ : ((_ ⋆ _) ⋆ F) m)
  have h1' := vkSsi_foldr_sep_imp
    (g := fun k =>
      let pK := polysPtr + BitVec.ofNat 64 (32 * k)
      let cK := numsPtr + BitVec.ofNat 64 (32 * (169 * k))
      if m2 k then VkSsiPoly2BufAt pK cK 13 st else VkSsiPoly2BufSlot pK cK 13)
    (fun k hk mx hx => by
      have hkl : k < 12 := List.mem_range.mp hk
      cases h2v : m2 k
      · simp only [Bool.false_eq_true, ite_false]
        cases h1v : m1 k
        · simpa [h1v] using hx
        · simp only [h1v, ite_true] at hx
          have h' : (VkSsiPoly2BufAt (polysPtr + BitVec.ofNat 64 (32 * k))
              (numsPtr + BitVec.ofNat 64 (32 * (169 * k))) 13 st ⋆ emp) mx := by rwa [sep_emp]
          have h'' := vkSsiPoly2BufAt_to_slot h'; rwa [sep_emp] at h''
      · have h1v := hsub k hkl h2v
        simp only [h1v, ite_true] at hx; exact hx) h0
  have hFin : ((array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
      (List.range 12).foldr (fun k acc =>
        let pK := polysPtr + BitVec.ofNat 64 (32 * k)
        let cK := numsPtr + BitVec.ofNat 64 (32 * (169 * k))
        (if m2 k then VkSsiPoly2BufAt pK cK 13 st else VkSsiPoly2BufSlot pK cK 13) ⋆ acc) emp ⋆
      VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
      VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12))) ⋆ F) m :=
    fperm% h1'
  obtain ⟨m1', m2', hu', hdj', hA', hB'⟩ := sep_iff.mp hFin
  exact sep_iff.mpr ⟨m1', m2', hu', hdj',
    ⟨numsPtr, polysPtr, nCap, pCap, hnLo, hnHi, hpLo, hpHi, hA'⟩, hB'⟩

public theorem vkSsiProjScrMaskAt_load_polys {scrPtr : BitVec 64} {st : VkAlgArenaState}
    {mask : Nat → Bool} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiProjScrMaskAt scrPtr st mask ⋆ F) m) :
    ∃ (numsPtr polysPtr : BitVec 64) (nCap pCap : Nat),
      2048 ≤ nCap ∧ nCap ≤ vkAlgMaxCount ∧ 12 ≤ pCap ∧ pCap ≤ vkAlgMaxCount ∧
      loadVal m i64 (scrPtr + (16 : BitVec 64)) = some polysPtr ∧
      (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun k acc =>
         let pK := polysPtr + BitVec.ofNat 64 (32 * k)
         let cK := numsPtr + BitVec.ofNat 64 (32 * (169 * k))
         (if mask k then VkSsiPoly2BufAt pK cK 13 st else VkSsiPoly2BufSlot pK cK 13) ⋆ acc) emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m := by
  obtain ⟨mS, mF, hu, hdj, ⟨numsPtr, polysPtr, nCap, pCap, hnLo, hnHi, hpLo, hpHi, hS⟩, hF⟩ :=
    sep_iff.mp hm
  have hOpen : (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
      (List.range 12).foldr (fun k acc =>
        let pK := polysPtr + BitVec.ofNat 64 (32 * k)
        let cK := numsPtr + BitVec.ofNat 64 (32 * (169 * k))
        (if mask k then VkSsiPoly2BufAt pK cK 13 st else VkSsiPoly2BufSlot pK cK 13) ⋆ acc) emp ⋆
      VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
      VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m :=
    fperm% (sep_iff.mpr ⟨mS, mF, hu, hdj, hS, hF⟩ : ((_ ⋆ _) ⋆ F) m)
  have hld := loadVal_array64 (i := 2) (by simp) (fperm% hOpen : (array64 scrPtr _ ⋆ _) m)
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hld
  exact ⟨numsPtr, polysPtr, nCap, pCap, hnLo, hnHi, hpLo, hpHi, hld, hOpen⟩

public theorem vkSsiProjScr_carve_slot {scrPtr numsPtr polysPtr : BitVec 64} {nCap pCap k : Nat}
    {st : VkAlgArenaState} {mask : Nat → Bool} {F : Mem 64 → Prop} {m : Mem 64}
    (hk : k < 12)
    (hm : (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
      (List.range 12).foldr (fun i acc =>
        let pI := polysPtr + BitVec.ofNat 64 (32 * i)
        let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
        (if mask i then VkSsiPoly2BufAt pI cI 13 st else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
      VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
      VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m) :
    ((if mask k then VkSsiPoly2BufAt (polysPtr + BitVec.ofNat 64 (32 * k))
        (numsPtr + BitVec.ofNat 64 (32 * (169 * k))) 13 st
      else VkSsiPoly2BufSlot (polysPtr + BitVec.ofNat 64 (32 * k))
        (numsPtr + BitVec.ofNat 64 (32 * (169 * k))) 13) ⋆
     ((List.range 12).erase k).foldr (fun i acc =>
        let pI := polysPtr + BitVec.ofNat 64 (32 * i)
        let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
        (if mask i then VkSsiPoly2BufAt pI cI 13 st else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
     array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
     VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
     VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m := by
  have h1 := vkSsi_foldr_sep_carve (k := k) (List.mem_range.mpr hk) (fperm% hm)
  exact fperm% h1

public theorem vkSsiProjScr_uncarve_slot {scrPtr numsPtr polysPtr : BitVec 64} {nCap pCap k : Nat}
    {s1 s2 : VkAlgArenaState} {mask mask' : Nat → Bool} {F : Mem 64 → Prop} {m : Mem 64}
    (hk : k < 12) (h1 : s1.Wf) (h2 : s2.Wf) (hext : s1.Extends s2)
    (hmk : ∀ i, i < 12 → i ≠ k → mask' i = mask i)
    (hm : ((if mask' k then VkSsiPoly2BufAt (polysPtr + BitVec.ofNat 64 (32 * k))
        (numsPtr + BitVec.ofNat 64 (32 * (169 * k))) 13 s2
      else VkSsiPoly2BufSlot (polysPtr + BitVec.ofNat 64 (32 * k))
        (numsPtr + BitVec.ofNat 64 (32 * (169 * k))) 13) ⋆
     ((List.range 12).erase k).foldr (fun i acc =>
        let pI := polysPtr + BitVec.ofNat 64 (32 * i)
        let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
        (if mask i then VkSsiPoly2BufAt pI cI 13 s1 else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
     array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
     VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
     VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m) :
    (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
     (List.range 12).foldr (fun i acc =>
        let pI := polysPtr + BitVec.ofNat 64 (32 * i)
        let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
        (if mask' i then VkSsiPoly2BufAt pI cI 13 s2 else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
     VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
     VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m := by
  have hExtRest : (((List.range 12).erase k).foldr (fun i acc =>
      let pI := polysPtr + BitVec.ofNat 64 (32 * i)
      let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
      (if mask' i then VkSsiPoly2BufAt pI cI 13 s2 else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
      ((if mask' k then VkSsiPoly2BufAt (polysPtr + BitVec.ofNat 64 (32 * k))
          (numsPtr + BitVec.ofNat 64 (32 * (169 * k))) 13 s2
        else VkSsiPoly2BufSlot (polysPtr + BitVec.ofNat 64 (32 * k))
          (numsPtr + BitVec.ofNat 64 (32 * (169 * k))) 13) ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F)) m :=
    vkSsi_foldr_sep_imp (fun i hi m1 h => by
      have hiMem := List.mem_of_mem_erase hi
      have hne : i ≠ k := fun heq => by
        subst heq; exact List.Nodup.not_mem_erase List.nodup_range hi
      rw [hmk i (List.mem_range.mp hiMem) hne]
      by_cases hmi : mask i = true
      · simp only [hmi, ite_true] at h ⊢
        have h' : (VkSsiPoly2BufAt (polysPtr + BitVec.ofNat 64 (32 * i))
            (numsPtr + BitVec.ofNat 64 (32 * (169 * i))) 13 s1 ⋆ emp) m1 := by rwa [sep_emp]
        have h'' := vkSsiPoly2BufAt_extends h1 h2 hext h'; rwa [sep_emp] at h''
      · simpa [hmi] using h) (fperm% hm)
  have hUnc := vkSsi_foldr_sep_uncarve (k := k) List.nodup_range (List.mem_range.mpr hk)
    (fun _ _ _ => rfl) (fperm% hExtRest)
  exact fperm% hUnc

public theorem vkSsiProjScr_ro_at {scrPtr numsPtr polysPtr : BitVec 64} {nCap pCap k : Nat}
    {st : VkAlgArenaState} {mask : Nat → Bool} {F : Mem 64 → Prop} {m : Mem 64}
    (hk : k < 12) (hmk : mask k = true) (hwf : st.Wf)
    (hm : (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
      (List.range 12).foldr (fun i acc =>
        let pI := polysPtr + BitVec.ofNat 64 (32 * i)
        let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
        (if mask i then VkSsiPoly2BufAt pI cI 13 st else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
      VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
      VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m) :
    VkSsiPoly2RoAt (polysPtr + BitVec.ofNat 64 (32 * k)) st m := by
  have hC := vkSsiProjScr_carve_slot hk hm
  simp only [hmk, ite_true] at hC
  exact vkSsiPoly2BufAt_to_ro hwf (fperm% hC)

public theorem vkSsiProjScr_ro_at_erased {numsPtr polysPtr : BitVec 64} {kd ks : Nat}
    {st : VkAlgArenaState} {mask : Nat → Bool} {F : Mem 64 → Prop} {m : Mem 64}
    (hks : ks < 12) (hne : ks ≠ kd) (hmks : mask ks = true) (hwf : st.Wf)
    (hm : (((List.range 12).erase kd).foldr (fun i acc =>
        let pI := polysPtr + BitVec.ofNat 64 (32 * i)
        let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
        (if mask i then VkSsiPoly2BufAt pI cI 13 st else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
      F) m) :
    VkSsiPoly2RoAt (polysPtr + BitVec.ofNat 64 (32 * ks)) st m := by
  have hmem : ks ∈ (List.range 12).erase kd :=
    (List.mem_erase_of_ne hne).mpr (List.mem_range.mpr hks)
  have hC := vkSsi_foldr_sep_carve hmem hm
  simp only [hmks, ite_true] at hC
  exact vkSsiPoly2BufAt_to_ro hwf (fperm% hC)

public theorem vkSsiProjScr_close_open {scrPtr numsPtr polysPtr : BitVec 64} {nCap pCap : Nat}
    {st : VkAlgArenaState} {mask : Nat → Bool} {F : Mem 64 → Prop} {m : Mem 64}
    (hnLo : 2048 ≤ nCap) (hnHi : nCap ≤ vkAlgMaxCount)
    (hpLo : 12 ≤ pCap) (hpHi : pCap ≤ vkAlgMaxCount)
    (hm : (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
      (List.range 12).foldr (fun i acc =>
        let pI := polysPtr + BitVec.ofNat 64 (32 * i)
        let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
        (if mask i then VkSsiPoly2BufAt pI cI 13 st else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
      VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
      VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m) :
    (VkSsiProjScrMaskAt scrPtr st mask ⋆ F) m := by
  have h1 : ((array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
      (List.range 12).foldr (fun i acc =>
        let pI := polysPtr + BitVec.ofNat 64 (32 * i)
        let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
        (if mask i then VkSsiPoly2BufAt pI cI 13 st else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
      VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
      VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12))) ⋆ F) m :=
    fperm% hm
  obtain ⟨m1, m2, hu, hdj, hA, hB⟩ := sep_iff.mp h1
  exact sep_iff.mpr ⟨m1, m2, hu, hdj,
    ⟨numsPtr, polysPtr, nCap, pCap, hnLo, hnHi, hpLo, hpHi, hA⟩, hB⟩

/-- O(1) helper: `rc = brep_vkssi_poly2_zero(&polys[k], 13); if (rc != 1) return rc;`. -/
public theorem vkSsiScr_wp_zero {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {arenaPtr limbsPtr tmpPtr scrPtr numsPtr polysPtr : BitVec 64} {nCap pCap k : Nat}
    {st : VkAlgArenaState} {mask : Nat → Bool} {F : Mem 64 → Prop} {m : Mem 64}
    {kCont : Tup Val [i64] → Expr Val Cont [i64]}
    (hZero : Γ.Has "brep_vkssi_poly2_zero" brepVkSsiPoly2ZeroSpec)
    (hk : k < 12) (hwf : st.Wf)
    (hm : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
      array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
      (List.range 12).foldr (fun i acc =>
        let pI := polysPtr + BitVec.ofNat 64 (32 * i)
        let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
        (if mask i then VkSsiPoly2BufAt pI cI 13 st else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
      VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
      VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m)
    (hNext : ∀ m',
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc =>
         let pI := polysPtr + BitVec.ofNat 64 (32 * i)
         let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
         (if (if i = k then true else mask i) then VkSsiPoly2BufAt pI cI 13 st
          else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m' →
      wp Γ Q X (kCont (1#64, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkssi_poly2_zero"
        (Arg.var (polysPtr + BitVec.ofNat 64 (32 * k)), Arg.imm 13, ())
        fun p => Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                             args := (Arg.var p.fst, Arg.imm 1, ()) } fun b =>
          Expr.jnz (Arg.var b.fst) (Expr.ret (Arg.var p.fst, ())) (kCont p)) m := by
  have hCarve := vkSsiProjScr_carve_slot hk (fperm% hm)
  have hSlot : (VkSsiPoly2BufSlot (polysPtr + BitVec.ofNat 64 (32 * k))
      (numsPtr + BitVec.ofNat 64 (32 * (169 * k))) 13 ⋆
      (((List.range 12).erase k).foldr (fun i acc =>
        let pI := polysPtr + BitVec.ofNat 64 (32 * i)
        let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
        (if mask i then VkSsiPoly2BufAt pI cI 13 st else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆
       VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆ F)) m := by
    cases hmk : mask k
    · simp only [hmk, Bool.false_eq_true, ite_false] at hCarve; exact fperm% hCarve
    · simp only [hmk, ite_true] at hCarve; exact vkSsiPoly2BufAt_to_slot (fperm% hCarve)
  apply wp_call_of_spec; apply hZero
  dsimp only [vals, Arg.val, brepVkSsiPoly2ZeroSpec]
  refine ⟨numsPtr + BitVec.ofNat 64 (32 * (169 * k)), st, _, by decide, hwf,
    by rw [show (13 : BitVec 64).toNat = 13 from rfl]; exact hSlot, fun m' hm' => ?_⟩
  rw [show (13 : BitVec 64).toNat = 13 from rfl] at hm'
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro h; simp [CmpOp.evalBits] at h
  intro _
  have hUnc := vkSsiProjScr_uncarve_slot (k := k) (mask := mask)
    (F := VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆ F)
    (mask' := fun i => if i = k then true else mask i)
    hk hwf hwf (vkSsiArenaExtends_refl st) (fun i _ hne => by simp [hne])
    (by simp only [↓reduceIte]; exact fperm% hm')
  exact hNext m' (fperm% hUnc)

/-- O(1) helper: `rc = bi_from_i64(arena, val, &polys[k].c[idx]); if (rc != 1) return rc;`. -/
public theorem vkSsiScr_wp_set_i64 {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {arenaPtr limbsPtr tmpPtr scrPtr numsPtr polysPtr valBv : BitVec 64} {nCap pCap k idx : Nat}
    {st : VkAlgArenaState} {mask : Nat → Bool} {F : Mem 64 → Prop} {m : Mem 64}
    {kCont : Tup Val [i64] → Expr Val Cont [i64]}
    (hFromI64 : Γ.Has "brep_vkssi_bi_from_i64" brepVkSsiBiFromI64Spec)
    (hk : k < 12) (hmk : mask k = true) (hidx : idx < 169) (hwf : st.Wf)
    (hm : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
      array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
      (List.range 12).foldr (fun i acc =>
        let pI := polysPtr + BitVec.ofNat 64 (32 * i)
        let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
        (if mask i then VkSsiPoly2BufAt pI cI 13 st else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
      VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
      VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m)
    (hCap : Q (5#64, ()) m)
    (hNext : ∀ st' m', st'.Wf → st.Extends st' →
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc =>
         let pI := polysPtr + BitVec.ofNat 64 (32 * i)
         let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
         (if mask i then VkSsiPoly2BufAt pI cI 13 st' else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m' →
      wp Γ Q X (kCont (1#64, ())) m') :
    wp Γ Q X
      (Expr.load i64 (Arg.var (polysPtr + BitVec.ofNat 64 (32 * k))) fun cLd =>
        Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                    args := (Arg.imm (BitVec.ofNat 32 idx), ()) } fun eIdx =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var eIdx.fst, Arg.imm 32, ()) } fun off =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var cLd, Arg.var off.fst, ()) } fun cellP =>
              Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkssi_bi_from_i64"
                (Arg.var arenaPtr, Arg.var valBv, Arg.var cellP.fst, ())
                fun p => Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                     args := (Arg.var p.fst, Arg.imm 1, ()) } fun b =>
                  Expr.jnz (Arg.var b.fst) (Expr.ret (Arg.var p.fst, ())) (kCont p)) m := by
  have hCarve := vkSsiProjScr_carve_slot hk (fperm% hm)
  simp only [hmk, ite_true] at hCarve
  obtain ⟨mP, mRest, huP, hdjP, ⟨lu, lv, grid, hlu, hsu, hlv, hgl, hin, hPArr⟩, hRest⟩ :=
    sep_iff.mp (fperm% hCarve : (VkSsiPoly2BufAt (polysPtr + BitVec.ofNat 64 (32 * k))
      (numsPtr + BitVec.ofNat 64 (32 * (169 * k))) 13 st ⋆ _) m)
  have hOpenP : (array64 (polysPtr + BitVec.ofNat 64 (32 * k))
      [numsPtr + BitVec.ofNat 64 (32 * (169 * k)), BitVec.ofNat 64 lu,
       BitVec.ofNat 64 lv, BitVec.ofNat 64 13] ⋆
      (array64 (numsPtr + BitVec.ofNat 64 (32 * (169 * k))) (grid.flatMap vkSsiNumWords) ⋆
       Eq mRest)) m :=
    fperm% (sep_iff.mpr ⟨mP, mRest, huP, hdjP, hPArr, rfl⟩ : ((_ ⋆ _) ⋆ Eq mRest) m)
  have hldC := (vkSsi_poly2_hdr_loads hOpenP).1
  apply vkSsi_wp_load64 hldC
  apply vkSsi_wp_sext32; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
  have hSext : BitVec.signExtend 64 (BitVec.ofNat 32 idx) * (32 : BitVec 64) =
      BitVec.ofNat 64 (32 * idx) := by
    apply BitVec.eq_of_toNat_eq
    have hse : (BitVec.signExtend 64 (BitVec.ofNat 32 idx)).toNat = idx := by
      rw [BitVec.signExtend_eq_setWidth_of_msb_false
        (by rw [BitVec.msb_eq_toNat]; simp [BitVec.toNat_ofNat]; omega),
        BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      simp [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32), Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
    rw [BitVec.toNat_mul, hse, show (32 : BitVec 64).toNat = 32 from rfl,
      Nat.mod_eq_of_lt (by omega), vkSsi_bv64_ofNat_toNat (by omega), Nat.mul_comm]
  have hOpenFull : (array64 (numsPtr + BitVec.ofNat 64 (32 * (169 * k)))
      (grid.flatMap vkSsiNumWords) ⋆
      (array64 (polysPtr + BitVec.ofNat 64 (32 * k))
        [numsPtr + BitVec.ofNat 64 (32 * (169 * k)), BitVec.ofNat 64 lu,
         BitVec.ofNat 64 lv, BitVec.ofNat 64 13] ⋆
       VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
       ((List.range 12).erase k).foldr (fun i acc =>
         let pI := polysPtr + BitVec.ofNat 64 (32 * i)
         let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
         (if mask i then VkSsiPoly2BufAt pI cI 13 st else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F)) m := by
    have hEq := vkSsi_sep_eq_to_pred hRest (fperm% hOpenP)
    exact fperm% hEq
  have hCell := vkSsiNumGrid_carve (idx := idx) hwf
    (by unfold vkAlgMaxBivLen at hgl; omega) hin hOpenFull
  have hSlot := vkSsiNumAt_to_slot_sep hCell
  apply wp_call_of_spec; apply hFromI64
  dsimp only [vals, Arg.val, brepVkSsiBiFromI64Spec]
  rw [hSext]
  refine ⟨limbsPtr, tmpPtr, st, _, fperm% [VkSsiArenaAt] hSlot,
    fun rc st' m' hrc hwf' hext' hOk hCapE => ?_⟩
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hne
    rcases hrc with rfl | rfl
    · simp [CmpOp.evalBits] at hne
    · obtain ⟨rfl, rfl⟩ := hCapE rfl; apply vkSsi_wp_ret1; exact hCap
  intro heq
  simp only [CmpOp.evalBits, Arg.val] at heq
  have hrc1 : rc = 1#64 := Classical.byContradiction (of_decide_eq_false heq)
  subst hrc1
  obtain ⟨res, hResIn, _, hm'⟩ := hOk rfl
  have hUncG := vkSsiNumGrid_uncarve (idx := idx) (by unfold vkAlgMaxBivLen at hgl; omega)
    (fperm% hm')
  have hBuf' : (VkSsiPoly2BufAt (polysPtr + BitVec.ofNat 64 (32 * k))
      (numsPtr + BitVec.ofNat 64 (32 * (169 * k))) 13 st' ⋆
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
       ((List.range 12).erase k).foldr (fun i acc =>
         let pI := polysPtr + BitVec.ofNat 64 (32 * i)
         let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
         (if mask i then VkSsiPoly2BufAt pI cI 13 st else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F)) m' := by
    have hPair : ((array64 (polysPtr + BitVec.ofNat 64 (32 * k))
        [numsPtr + BitVec.ofNat 64 (32 * (169 * k)), BitVec.ofNat 64 lu,
         BitVec.ofNat 64 lv, BitVec.ofNat 64 13] ⋆
        array64 (numsPtr + BitVec.ofNat 64 (32 * (169 * k)))
          ((grid.set idx res).flatMap vkSsiNumWords)) ⋆
        (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
         ((List.range 12).erase k).foldr (fun i acc =>
           let pI := polysPtr + BitVec.ofNat 64 (32 * i)
           let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
           (if mask i then VkSsiPoly2BufAt pI cI 13 st else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
         array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
         VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
         VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F)) m' :=
      fperm% [VkSsiArenaAt] hUncG
    obtain ⟨m1', m2', hu1', hdj1', h1', h2'⟩ := sep_iff.mp hPair
    refine sep_iff.mpr ⟨m1', m2', hu1', hdj1', ⟨lu, lv, grid.set idx res, hlu, hsu, hlv,
      by simp [hgl], fun n hn => ?_, h1'⟩, h2'⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
    by_cases hji : j = idx
    · subst hji; rw [List.getElem_set_self]; exact hResIn
    · rw [List.getElem_set_ne (Ne.symm hji)]
      exact vkSsiNumInArena_extends hwf hwf' hext' (hin _ (List.getElem_mem (by simp at hj; omega)))
  have hUncS := vkSsiProjScr_uncarve_slot (k := k) (mask' := mask) hk hwf hwf' hext'
    (fun _ _ _ => rfl) (by simp only [hmk, ite_true]; exact fperm% hBuf')
  exact hNext st' m' hwf' hext' (fperm% hUncS)

/-- O(1) helper: `polys[k].len_u = lu; polys[k].len_v = lv;`. -/
public theorem vkSsiScr_wp_set_dims {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {scrPtr numsPtr polysPtr : BitVec 64} {nCap pCap k lu lv : Nat}
    {st : VkAlgArenaState} {mask : Nat → Bool} {F : Mem 64 → Prop} {m : Mem 64}
    {kCont : Expr Val Cont [i64]}
    (hk : k < 12) (hmk : mask k = true) (hlu : lu ≤ 13) (hlv : lv ≤ 13) (hwf : st.Wf)
    (hm : (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
      (List.range 12).foldr (fun i acc =>
        let pI := polysPtr + BitVec.ofNat 64 (32 * i)
        let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
        (if mask i then VkSsiPoly2BufAt pI cI 13 st else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
      VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
      VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m)
    (hNext : ∀ m',
      (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc =>
         let pI := polysPtr + BitVec.ofNat 64 (32 * i)
         let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
         (if mask i then VkSsiPoly2BufAt pI cI 13 st else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m' →
      wp Γ Q X kCont m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var (polysPtr + BitVec.ofNat 64 (32 * k)), Arg.imm 8, ()) }
        fun p1 => Expr.store (t := i64) (Arg.imm (BitVec.ofNat 64 lu)) (Arg.var p1.fst)
          (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var (polysPtr + BitVec.ofNat 64 (32 * k)), Arg.imm 16, ()) }
            fun p2 => Expr.store (t := i64) (Arg.imm (BitVec.ofNat 64 lv)) (Arg.var p2.fst) kCont))
      m := by
  have hCarve := vkSsiProjScr_carve_slot hk hm
  simp only [hmk, ite_true] at hCarve
  obtain ⟨mP, mRest, huP, hdjP, ⟨lu0, lv0, grid, _, hsu, _, hgl, hin, hPArr⟩, hRest⟩ :=
    sep_iff.mp (fperm% hCarve : (VkSsiPoly2BufAt _ _ 13 st ⋆ _) m)
  have hOpen : (array64 (polysPtr + BitVec.ofNat 64 (32 * k))
      [numsPtr + BitVec.ofNat 64 (32 * (169 * k)), BitVec.ofNat 64 lu0,
       BitVec.ofNat 64 lv0, BitVec.ofNat 64 13] ⋆
      (array64 (numsPtr + BitVec.ofNat 64 (32 * (169 * k))) (grid.flatMap vkSsiNumWords) ⋆
       Eq mRest)) m :=
    fperm% (sep_iff.mpr ⟨mP, mRest, huP, hdjP, hPArr, rfl⟩ : ((_ ⋆ _) ⋆ Eq mRest) m)
  apply vkSsi_wp_add64
  obtain ⟨ok1, hm1⟩ := store_array64 (BitVec.ofNat 64 lu) (i := 1) (by simp) hOpen
  simp only [List.set_cons_succ, List.set_cons_zero] at ok1 hm1
  refine ⟨ok1, ?_⟩
  apply vkSsi_wp_add64
  obtain ⟨ok2, hm2⟩ := store_array64 (BitVec.ofNat 64 lv) (i := 2) (by simp) hm1
  simp only [List.set_cons_succ, List.set_cons_zero] at ok2 hm2
  refine ⟨ok2, ?_⟩
  have hm2' := vkSsi_sep_eq_to_pred hRest (fperm% hm2)
  have hPair : ((array64 (polysPtr + BitVec.ofNat 64 (32 * k))
      [numsPtr + BitVec.ofNat 64 (32 * (169 * k)), BitVec.ofNat 64 lu,
       BitVec.ofNat 64 lv, BitVec.ofNat 64 13] ⋆
      array64 (numsPtr + BitVec.ofNat 64 (32 * (169 * k))) (grid.flatMap vkSsiNumWords)) ⋆
      (((List.range 12).erase k).foldr (fun i acc =>
        let pI := polysPtr + BitVec.ofNat 64 (32 * i)
        let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
        (if mask i then VkSsiPoly2BufAt pI cI 13 st else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
      array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
      VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
      VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F)) _ :=
    fperm% hm2'
  obtain ⟨m1', m2', hu1', hdj1', h1', h2'⟩ := sep_iff.mp hPair
  have hBuf' : (VkSsiPoly2BufAt (polysPtr + BitVec.ofNat 64 (32 * k))
      (numsPtr + BitVec.ofNat 64 (32 * (169 * k))) 13 st ⋆ _) _ :=
    sep_iff.mpr ⟨m1', m2', hu1', hdj1', ⟨lu, lv, grid, hlu, hsu, hlv, hgl, hin, h1'⟩, h2'⟩
  have hUnc := vkSsiProjScr_uncarve_slot (k := k) (mask' := mask) hk hwf hwf
    (vkSsiArenaExtends_refl st) (fun _ _ _ => rfl)
    (by simp only [hmk, ite_true]; exact fperm% hBuf')
  exact hNext _ hUnc

/-- O(1) helper: `rc = poly2_add_scale(arena, &polys[kd], &polys[ks], scale, flip)`. -/
public theorem vkSsiScr_wp_add_scale {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {arenaPtr limbsPtr tmpPtr scrPtr numsPtr polysPtr scaleBv flipBv : BitVec 64}
    {nCap pCap kd ks : Nat} {st : VkAlgArenaState} {mask : Nat → Bool}
    {F : Mem 64 → Prop} {m : Mem 64} {kCont : Tup Val [i64] → Expr Val Cont [i64]}
    (hAddScale : Γ.Has "brep_vkssi_poly2_add_scale" brepVkSsiPoly2AddScaleSpec)
    (hkd : kd < 12) (hks : ks < 12) (hne : ks ≠ kd)
    (hmkd : mask kd = true) (hmks : mask ks = true) (hwf : st.Wf)
    (hm : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
      array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
      (List.range 12).foldr (fun i acc =>
        let pI := polysPtr + BitVec.ofNat 64 (32 * i)
        let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
        (if mask i then VkSsiPoly2BufAt pI cI 13 st else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
      VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
      VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m)
    (hCap : ∀ st' m', st'.Wf → st.Extends st' →
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc =>
         let pI := polysPtr + BitVec.ofNat 64 (32 * i)
         let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
         (if mask i then VkSsiPoly2BufAt pI cI 13 st' else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m' →
      Q (5#64, ()) m')
    (hNext : ∀ st' m', st'.Wf → st.Extends st' →
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc =>
         let pI := polysPtr + BitVec.ofNat 64 (32 * i)
         let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
         (if mask i then VkSsiPoly2BufAt pI cI 13 st' else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m' →
      wp Γ Q X (kCont (1#64, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkssi_poly2_add_scale"
        (Arg.var arenaPtr, Arg.var (polysPtr + BitVec.ofNat 64 (32 * kd)),
         Arg.var (polysPtr + BitVec.ofNat 64 (32 * ks)), Arg.var scaleBv, Arg.var flipBv, ())
        fun p => Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                             args := (Arg.var p.fst, Arg.imm 1, ()) } fun b =>
          Expr.jnz (Arg.var b.fst) (Expr.ret (Arg.var p.fst, ())) (kCont p)) m := by
  have hCarve := vkSsiProjScr_carve_slot hkd (fperm% hm)
  simp only [hmkd, ite_true] at hCarve
  apply wp_call_of_spec; apply hAddScale
  dsimp only [vals, Arg.val, brepVkSsiPoly2AddScaleSpec]
  refine ⟨limbsPtr, tmpPtr, numsPtr + BitVec.ofNat 64 (32 * (169 * kd)), 13, st, _,
    fperm% hCarve, fun mR hmR => vkSsiProjScr_ro_at_erased hks hne hmks hwf (fperm% hmR),
    fun rc st' m' hrc hwf' hext' hm' => ?_⟩
  have hUnc := vkSsiProjScr_uncarve_slot (k := kd) (mask' := mask) hkd hwf hwf' hext'
    (fun _ _ _ => rfl) (by simp only [hmkd, ite_true]; exact fperm% hm')
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hne1
    rcases hrc with rfl | rfl
    · simp [CmpOp.evalBits] at hne1
    · apply vkSsi_wp_ret1; exact hCap st' m' hwf' hext' (fperm% hUnc)
  intro heq1
  simp only [CmpOp.evalBits, Arg.val] at heq1
  have hrc1 : rc = 1#64 := Classical.byContradiction (of_decide_eq_false heq1)
  subst hrc1
  exact hNext st' m' hwf' hext' (fperm% hUnc)

/-- O(1) helper: `rc = brep_vkssi_poly2_trim(&polys[k]); if (rc != 1) return rc;`. -/
public theorem vkSsiScr_wp_trim {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {scrPtr numsPtr polysPtr : BitVec 64} {nCap pCap k : Nat}
    {st : VkAlgArenaState} {mask : Nat → Bool} {F : Mem 64 → Prop} {m : Mem 64}
    {kCont : Tup Val [i64] → Expr Val Cont [i64]}
    (hTrim : Γ.Has "brep_vkssi_poly2_trim" brepVkSsiPoly2TrimSpec)
    (hk : k < 12) (hmk : mask k = true) (hwf : st.Wf)
    (hm : (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
      (List.range 12).foldr (fun i acc =>
        let pI := polysPtr + BitVec.ofNat 64 (32 * i)
        let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
        (if mask i then VkSsiPoly2BufAt pI cI 13 st else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
      VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
      VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m)
    (hNext : ∀ m',
      (array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc =>
         let pI := polysPtr + BitVec.ofNat 64 (32 * i)
         let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
         (if mask i then VkSsiPoly2BufAt pI cI 13 st else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m' →
      wp Γ Q X (kCont (1#64, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64]) (bs := [i64]) "brep_vkssi_poly2_trim"
        (Arg.var (polysPtr + BitVec.ofNat 64 (32 * k)), ())
        fun p => Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                             args := (Arg.var p.fst, Arg.imm 1, ()) } fun b =>
          Expr.jnz (Arg.var b.fst) (Expr.ret (Arg.var p.fst, ())) (kCont p)) m := by
  have hCarve := vkSsiProjScr_carve_slot hk hm
  simp only [hmk, ite_true] at hCarve
  apply wp_call_of_spec; apply hTrim
  dsimp only [vals, Arg.val, brepVkSsiPoly2TrimSpec]
  refine ⟨numsPtr + BitVec.ofNat 64 (32 * (169 * k)), 13, st, _, fperm% hCarve, fun m' hm' => ?_⟩
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro h; simp [CmpOp.evalBits] at h
  intro _
  have hUnc := vkSsiProjScr_uncarve_slot (k := k) (mask' := mask) hk hwf hwf
    (vkSsiArenaExtends_refl st) (fun _ _ _ => rfl) (by simp only [hmk, ite_true]; exact fperm% hm')
  exact hNext m' hUnc

/-- O(1) helper: `rc = poly2_mul(arena, &polys[ka], &polys[kb], &polys[ko])` (allows `ka = kb`). -/
public theorem vkSsiScr_wp_mul {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {arenaPtr limbsPtr tmpPtr scrPtr numsPtr polysPtr : BitVec 64}
    {nCap pCap ka kb ko : Nat} {st : VkAlgArenaState} {mask : Nat → Bool}
    {F : Mem 64 → Prop} {m : Mem 64} {kCont : Tup Val [i64] → Expr Val Cont [i64]}
    (hMul : Γ.Has "brep_vkssi_poly2_mul" brepVkSsiPoly2MulSpec)
    (hka : ka < 12) (hkb : kb < 12) (hko : ko < 12) (hnea : ka ≠ ko) (hneb : kb ≠ ko)
    (hmka : mask ka = true) (hmkb : mask kb = true) (hwf : st.Wf)
    (hm : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
      array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
      (List.range 12).foldr (fun i acc =>
        let pI := polysPtr + BitVec.ofNat 64 (32 * i)
        let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
        (if mask i then VkSsiPoly2BufAt pI cI 13 st else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
      VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
      VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m)
    (hCap : ∀ st' m', st'.Wf → st.Extends st' →
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc =>
         let pI := polysPtr + BitVec.ofNat 64 (32 * i)
         let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
         (if (if i = ko then false else mask i) then VkSsiPoly2BufAt pI cI 13 st'
          else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m' →
      Q (5#64, ()) m')
    (hNext : ∀ st' m', st'.Wf → st.Extends st' →
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun i acc =>
         let pI := polysPtr + BitVec.ofNat 64 (32 * i)
         let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
         (if (if i = ko then true else mask i) then VkSsiPoly2BufAt pI cI 13 st'
          else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆ F) m' →
      wp Γ Q X (kCont (1#64, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkssi_poly2_mul"
        (Arg.var arenaPtr, Arg.var (polysPtr + BitVec.ofNat 64 (32 * ka)),
         Arg.var (polysPtr + BitVec.ofNat 64 (32 * kb)),
         Arg.var (polysPtr + BitVec.ofNat 64 (32 * ko)), ())
        fun p => Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                             args := (Arg.var p.fst, Arg.imm 1, ()) } fun b =>
          Expr.jnz (Arg.var b.fst) (Expr.ret (Arg.var p.fst, ())) (kCont p)) m := by
  have hCarve := vkSsiProjScr_carve_slot hko (fperm% hm)
  have hSlot : (VkSsiPoly2BufSlot (polysPtr + BitVec.ofNat 64 (32 * ko))
      (numsPtr + BitVec.ofNat 64 (32 * (169 * ko))) 13 ⋆
      (((List.range 12).erase ko).foldr (fun i acc =>
        let pI := polysPtr + BitVec.ofNat 64 (32 * i)
        let cI := numsPtr + BitVec.ofNat 64 (32 * (169 * i))
        (if mask i then VkSsiPoly2BufAt pI cI 13 st else VkSsiPoly2BufSlot pI cI 13) ⋆ acc) emp ⋆
       array64 scrPtr [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12)) ⋆
       VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆ F)) m := by
    cases hmko : mask ko
    · simp only [hmko, Bool.false_eq_true, ite_false] at hCarve; exact fperm% hCarve
    · simp only [hmko, ite_true] at hCarve; exact vkSsiPoly2BufAt_to_slot (fperm% hCarve)
  apply wp_call_of_spec; apply hMul
  dsimp only [vals, Arg.val, brepVkSsiPoly2MulSpec]
  refine ⟨limbsPtr, tmpPtr, numsPtr + BitVec.ofNat 64 (32 * (169 * ko)), 13, st, _,
    fperm% hSlot, fun mR hmR =>
      ⟨vkSsiProjScr_ro_at_erased hka hnea hmka hwf (fperm% hmR),
       vkSsiProjScr_ro_at_erased hkb hneb hmkb hwf (fperm% hmR)⟩,
    fun rc st' m' hrc hwf' hext' hOk hCapE => ?_⟩
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hne1
    rcases hrc with rfl | rfl
    · simp [CmpOp.evalBits] at hne1
    · have hUnc := vkSsiProjScr_uncarve_slot (k := ko) (mask := mask)
        (F := VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆ F)
        (mask' := fun i => if i = ko then false else mask i)
        hko hwf hwf' hext' (fun i _ hne => by simp [hne])
        (by simp only [↓reduceIte, Bool.false_eq_true]; exact fperm% (hCapE rfl))
      apply vkSsi_wp_ret1; exact hCap st' m' hwf' hext' (fperm% hUnc)
  intro heq1
  simp only [CmpOp.evalBits, Arg.val] at heq1
  have hrc1 : rc = 1#64 := Classical.byContradiction (of_decide_eq_false heq1)
  subst hrc1
  have hUnc := vkSsiProjScr_uncarve_slot (k := ko) (mask := mask)
    (F := VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆ F)
    (mask' := fun i => if i = ko then true else mask i)
    hko hwf hwf' hext' (fun i _ hne => by simp [hne])
    (by simp only [↓reduceIte]; exact fperm% (hOk rfl))
  exact hNext st' m' hwf' hext' (fperm% hUnc)

#assert_std3 brep_vkssi_check_surf_wp
#assert_std3 vkSsiProjScrMaskAt_to_at
#assert_std3 vkSsiProjScrMaskAt_extends
#assert_std3 vkSsiProjScrMaskAt_weaken
#assert_std3 vkSsiProjScrMaskAt_load_polys
#assert_std3 vkSsiProjScr_carve_slot
#assert_std3 vkSsiProjScr_uncarve_slot
#assert_std3 vkSsiProjScr_ro_at
#assert_std3 vkSsiProjScr_ro_at_erased
#assert_std3 vkSsiProjScr_close_open
#assert_std3 vkSsiScr_wp_zero
#assert_std3 vkSsiScr_wp_set_i64
#assert_std3 vkSsiScr_wp_set_dims
#assert_std3 vkSsiScr_wp_add_scale
#assert_std3 vkSsiScr_wp_trim
#assert_std3 vkSsiScr_wp_mul

end LeanQbe.T.Examples.BRep.Proofs
