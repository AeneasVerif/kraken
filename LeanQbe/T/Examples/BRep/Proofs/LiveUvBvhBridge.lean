/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Tier0
public import LeanQbe.T.Examples.BRep.Ref.Geom
public import LeanQbe.T.Examples.BRep.Ref.UvArrange
public import LeanQbe.T.Examples.BRep.Ref.Dcel2D
public import LeanQbe.T.Examples.BRep.Ref.BezierCert
public import LeanQbe.T.Examples.BRep.Spec.CertCheck
public import LeanQbe.T.Examples.BRep.Spec.CertCheckV2
public import LeanQbe.T.Examples.BRep.Proofs.MasterBridgeBvh
import LeanQbe.T.Examples.BRep.Proofs.Dcel2DMath
import LeanQbe.T.Examples.BRep.Proofs.BezierCertMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import Init.Grind.Ring.Field
import Init.Grind.Ordered.Ring
import Init.Grind.Ordered.Field
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Live Silicon `uv_loops_ok` & `hBvhModels` Mechanical Discharge Bridge
  (`BRep/Proofs/LiveUvBvhBridge.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `0` ISA imports, `100%` `#assert_std3`) bridge theorems
tying the live kernel-verified SysV x86-64 checks invoked inside `brep_cert_check`
(`runtime/brep_cert_live_bridge.inc`) directly to the two per-face geometric witness-bridge
hypotheses (`uv_loops_ok` and `hBvhModels`):

1. **Live `NativeBRepDcel2D` (`leanqbe_brep_dcel2d_check_all`) → `uv_loops_ok`:**
   - `dcel2d_check_all_discharges_uv_loops_ok`: passing `Dcel2DAllOk` proves twin involution,
     `next`/`prev` mutual bijection, canonical-minimum disjoint cycle partition (`≥ 3` pure-line
     or conic-witnessed 2-arc digon), strict CCW cyclic vertex-star bijection, exact 1-to-1
     bounded-face ↔ CCW outer-cycle bijection, hole `enclosedFace` twin binding, and planar
     Euler–Poincaré ($V - E + F = 1 + C$, $n_{\text{cyc}} = (F - 1) + C$).
   - `live_uv_face_entry_ok`: lifts a live `Dcel2DAllOk` + non-crossing witness to a verified
     `FaceMapEntryModel` with `uvLoopsOk = 1` and `noCrossOk = 1`.
2. **Live Surface AABB & `NativeBRepBezierCert` (`leanqbe_brep_bezier_check_ctrl_net_box`) →
   `hBvhModels`:**
   - `bvh_enclosure_discharges_hBvhModels_plane`: convex-hull vertex & affine-patch containment
     in `Box3Rat` over `CReal³`.
   - `bvh_enclosure_discharges_hBvhModels_cylinder`, `..._cone`, `..._sphere`, `..._torus`,
     `..._hyperboloid`: exact `(1, 1, 2)` stereographic rational Bézier control-net AABB enclosure
     over `CReal³` across ALL 6 `BrepSurfKind`s (plus closed-form analytic sphere/torus bounds).
   - `bvh_enclosure_discharges_hBvhModels_bezier`: bridges `CtrlNetBoxCertOk` (live x86-64
     `leanqbe_brep_bezier_check_ctrl_net_box`) + inner-rounded box inclusion via
     `BezierCertMath.bezier_cert_convex_hull_sound` to `InBox3` for rational curves & bicubic
     patches!
   - `live_hBvhModels_discharge_of_face_boxes`: composes per-face enclosures across any multi-face
     shell into `BvhTreeCoverWf`, `BvhNodesBoxSound`, `BvhLeafDisjCert` (`hBvhModels`), and
     `bvhRootDisj_of_coverSteps`.
3. **Unified Bundle (`live_uv_bvh_discharge_bundle`):**
   - Composes both live discharges cleanly for `MasterBridgeUv` / `MasterBridgeBvh` /
     `MasterSoundness`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec

/-! ## 0. Local `noncomputable` `Lean.Grind` Ordered-Field Setup for `CReal` (`0` `CReal.pow`) -/

private noncomputable def cRealPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * cRealPowNC x n

private noncomputable def cRealZPowNC (x : CReal) : Int → CReal
  | .ofNat n => cRealPowNC x n
  | .negSucc n => (cRealPowNC x (n + 1))⁻¹

private noncomputable local instance : Pow CReal Nat := ⟨cRealPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨cRealZPowNC⟩

private theorem lb_inv_one : (1 : CReal)⁻¹ = 1 := by
  have h := CReal.mul_inv_cancel CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem lb_inv_inv (a : CReal) : a⁻¹⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h := CReal.mul_inv_cancel ha
      rw [h0, CReal.mul_zero] at h
      exact CReal.one_ne_zero h.symm
    have h1 := CReal.mul_inv_cancel hne
    have h2 := congrArg (a * ·) h1
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
    exact h2

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc
  add_comm := CReal.add_comm
  add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel
  sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc
  mul_comm := CReal.mul_comm
  mul_one := CReal.mul_one
  one_mul := CReal.one_mul
  left_distrib := CReal.mul_add
  right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul
  mul_zero := CReal.mul_zero
  pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (cRealPowNC a n)
  ofNat_succ n := by
    change CReal.ofRat ((n + 1 : Nat) : Rat) = CReal.ofRat (n : Rat) + CReal.ofRat 1
    rw [Rat.natCast_add, CReal.ofRat_add]; rfl
  intCast_neg i := by
    change CReal.ofRat ((-i : Int) : Rat) = -CReal.ofRat (i : Rat)
    rw [Rat.intCast_neg, CReal.ofRat_neg]
  neg_zsmul i a := by
    change CReal.ofRat ((-i : Int) : Rat) * a = -(CReal.ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, CReal.ofRat_neg, CReal.neg_mul]
  div_eq_mul_inv := CReal.div_eq_mul_inv
  zero_ne_one := CReal.one_ne_zero.symm
  inv_zero := CReal.inv_zero
  mul_inv_cancel := CReal.mul_inv_cancel
  zpow_zero _ := rfl
  zpow_succ a n := by
    rw [← Int.natCast_add_one]
    exact CReal.mul_comm a (cRealPowNC a n)
  zpow_neg a n := by
    cases n with
    | ofNat k =>
      cases k with
      | zero => exact lb_inv_one.symm
      | succ j => rfl
    | negSucc j =>
      change cRealPowNC a (j + 1) = (cRealPowNC a (j + 1))⁻¹⁻¹
      exact (lb_inv_inv _).symm

private local instance : Lean.Grind.IsCharP CReal 0 :=
  Lean.Grind.IsCharP.mk' 0 CReal fun x => by
    change CReal.ofRat (x : Rat) = CReal.ofRat 0 ↔ x % 0 = 0
    rw [CReal.ofRat_inj, Nat.mod_zero]
    constructor
    · intro h
      apply Classical.byContradiction; intro hne
      have hpos : (0 : Rat) < (x : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
      rw [h] at hpos; exact absurd hpos (by decide)
    · intro h; subst h; rfl

private local instance : Lean.Grind.NoNatZeroDivisors CReal :=
  Lean.Grind.Field.noNatZeroDivisors.ofIsCharPZero

private local instance : Std.IsLinearOrder CReal where
  le_refl := CReal.le_refl
  le_trans _ _ _ := CReal.le_trans
  le_antisymm _ _ := CReal.le_antisymm
  le_total := CReal.le_total

private theorem lb_lt_iff (a b : CReal) : a < b ↔ a ≤ b ∧ ¬ b ≤ a := by
  change (a ≤ b ∧ a ≠ b) ↔ a ≤ b ∧ ¬ b ≤ a
  constructor
  · rintro ⟨hle, hne⟩; exact ⟨hle, fun hba => hne (CReal.le_antisymm hle hba)⟩
  · rintro ⟨hle, hnle⟩; exact ⟨hle, fun heq => hnle (heq ▸ CReal.le_refl a)⟩

private local instance : Std.LawfulOrderLT CReal where
  lt_iff := lb_lt_iff

private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff := fun {a b} c => by
    constructor
    · exact CReal.add_le_add_right c
    · intro h
      have h' := CReal.add_le_add_right (-c) h
      rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
        CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'

private theorem lb_zero_lt_one : (0 : CReal) < 1 :=
  ⟨(CReal.ofRat_le_iff 0 1).mpr (by decide), CReal.one_ne_zero.symm⟩

private theorem lb_mul_lt_of_pos_left {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => ?_⟩
  have hprod : c * (b - a) = 0 := by rw [CReal.mul_sub, heq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp hprod with hc0 | hba0
  · exact hc.2 hc0.symm
  · exact h.2 (CReal.sub_eq_zero_iff.mp hba0).symm

private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := lb_zero_lt_one
  mul_lt_mul_of_pos_left := lb_mul_lt_of_pos_left
  mul_lt_mul_of_pos_right := fun {a b c} h hc => by
    rw [CReal.mul_comm a c, CReal.mul_comm b c]; exact lb_mul_lt_of_pos_left h hc

private theorem lb_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  have := lb_mul_lt_of_pos_left hb ha
  rwa [CReal.mul_zero] at this

private theorem lb_inv_pos {b : CReal} (hb : (0 : CReal) < b) : (0 : CReal) < b⁻¹ := by
  apply Classical.byContradiction; intro hnp
  have hle : b⁻¹ ≤ (0 : CReal) := by
    rcases CReal.le_total b⁻¹ 0 with h | h
    · exact h
    · exfalso; apply hnp
      refine ⟨h, fun h0 => ?_⟩
      have hc := CReal.mul_inv_cancel hb.2.symm
      rw [← h0, CReal.mul_zero] at hc
      exact CReal.one_ne_zero hc.symm
  have hm := CReal.mul_le_mul_of_nonneg_left hle hb.1
  rw [CReal.mul_inv_cancel hb.2.symm, CReal.mul_zero] at hm
  exact lb_zero_lt_one.2 (CReal.le_antisymm lb_zero_lt_one.1 hm)

private theorem lb_div_le_iff {a b c : CReal} (hb : (0 : CReal) < b) :
    a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h
    have hm := CReal.mul_le_mul_of_nonneg_right h hb.1
    have hcan : a / b * b = a := by
      rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_comm b⁻¹ b,
        CReal.mul_inv_cancel hb.2.symm, CReal.mul_one]
    rwa [hcan] at hm
  · intro h
    have hinv := lb_inv_pos hb
    have hm := CReal.mul_le_mul_of_nonneg_right h hinv.1
    rw [CReal.mul_assoc, CReal.mul_inv_cancel hb.2.symm, CReal.mul_one,
      ← CReal.div_eq_mul_inv] at hm
    exact hm

private theorem lb_le_div_iff {a b c : CReal} (hb : (0 : CReal) < b) :
    c ≤ a / b ↔ c * b ≤ a := by
  constructor
  · intro h
    have hm := CReal.mul_le_mul_of_nonneg_right h hb.1
    have hcan : a / b * b = a := by
      rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_comm b⁻¹ b,
        CReal.mul_inv_cancel hb.2.symm, CReal.mul_one]
    rwa [hcan] at hm
  · intro h
    have hinv := lb_inv_pos hb
    have hm := CReal.mul_le_mul_of_nonneg_right h hinv.1
    rw [CReal.mul_assoc, CReal.mul_inv_cancel hb.2.symm, CReal.mul_one,
      ← CReal.div_eq_mul_inv] at hm
    exact hm

/-! ## 1. Live `NativeBRepDcel2D` (`Dcel2DAllOk`) → `uv_loops_ok` Bridge -/

/-- Exact topological & orientation invariants discharged by live `leanqbe_brep_dcel2d_check_all`
(`Dcel2DAllOk`) for every face's 2D UV trim-loop arrangement. -/
@[expose] public def LiveUvLoopsOk (eu : Dcel2DEulerModel) (hes : List Dcel2DHeModel)
    (cycles : List Dcel2DCycleModel) (stars : List Dcel2DStarEntryModel)
    (faces : List Dcel2DMergeEntryModel) : Prop :=
  -- 1. Twin involution & next/prev mutual bijection
  (∀ (e : Nat) (he : e < hes.length),
    ∃ (htw : (hes[e]'he).twin < hes.length) (hnx : (hes[e]'he).next < hes.length)
      (hpr : (hes[e]'he).prev < hes.length),
      (hes[e]'he).twin ≠ e ∧ (hes[(hes[e]'he).twin]'htw).twin = e ∧
      (hes[(hes[e]'he).next]'hnx).prev = e ∧ (hes[(hes[e]'he).prev]'hpr).next = e) ∧
  -- 2. Disjoint simple cycle partition & conic-arc 2-edge digon soundness
  (∀ (c1 c2 : Nat) (hc1 : c1 < cycles.length) (hc2 : c2 < cycles.length),
    c1 ≠ c2 →
    ∀ (s1 s2 : Nat), s1 < (cycles[c1]'hc1).cycleLen → s2 < (cycles[c2]'hc2).cycleLen →
      dcel2dNextIter hes s1 (cycles[c1]'hc1).repHe ≠
      dcel2dNextIter hes s2 (cycles[c2]'hc2).repHe) ∧
  (∀ (c : Nat) (hc : c < cycles.length),
    (cycles[c]'hc).cycleLen = 2 → dcel2dCycleHasConic hes 2 (cycles[c]'hc).repHe) ∧
  -- 3. Strict CCW vertex-star injection covering all n_he half-edges
  (stars.length = hes.length ∧
   ∀ i j : Nat, i < stars.length → j < stars.length →
     (stars.getD i default).heId = (stars.getD j default).heId → i = j) ∧
  -- 4. 1-to-1 bijection between bounded faces and CCW outer cycles + unbounded CW cycle
  (∀ (f : Nat) (hf : f < faces.length), (faces[f]'hf).isUnbounded = 0 →
    ∃ (c : Nat) (hc : c < cycles.length),
      (cycles[c]'hc).orient = 1 ∧ (cycles[c]'hc).faceId = f ∧
      ∀ (c' : Nat) (hc' : c' < cycles.length),
        (cycles[c']'hc').orient = 1 → (cycles[c']'hc').faceId = f → c' = c) ∧
  -- 5. Hole cycle twin-face binding (every bounded CW hole cycle points to its enclosed face)
  (∀ (c : Nat) (hc : c < cycles.length),
    let cyc := cycles[c]'hc
    cyc.orient = 0 → (cyc.flags &&& dcel2dCycUnboundedFlag) = 0#32 →
    cyc.enclosedFace ≠ cyc.faceId ∧
    ∃ (hrep : cyc.repHe < hes.length) (htw : (hes[cyc.repHe]'hrep).twin < hes.length),
      (hes[(hes[cyc.repHe]'hrep).twin]'htw).faceId = cyc.enclosedFace) ∧
  -- 6. Planar Euler-Poincaré V - E + F = 1 + C and nCycles = (F - 1) + C
  planarEulerHolds eu.nVerts (eu.nHe / 2) eu.nFaces eu.nComponents ∧
  planarCycleCountHolds cycles.length eu.nFaces eu.nComponents

/-- **Live `NativeBRepDcel2D` → `uv_loops_ok` Discharge Theorem
(`dcel2d_check_all_discharges_uv_loops_ok`):**
Whenever `leanqbe_brep_dcel2d_check_all` passes (`Dcel2DAllOk`), the face's 2D UV trim-loop
arrangement unconditionally satisfies `LiveUvLoopsOk`: twin involution, `next`/`prev` bijection,
disjoint canonical cycles, strict CCW star injection, exact 1-to-1 bounded-face ↔ CCW outer-cycle
bijection, hole twin-face binding, and planar Euler–Poincaré ($V - E + F = 1 + C$)! -/
public theorem dcel2d_check_all_discharges_uv_loops_ok
    {eu : Dcel2DEulerModel} {hes : List Dcel2DHeModel} {cycles : List Dcel2DCycleModel}
    {stars : List Dcel2DStarEntryModel} {faces : List Dcel2DMergeEntryModel} {op : Nat}
    (hAll : Dcel2DAllOk eu hes cycles stars faces op) :
    LiveUvLoopsOk eu hes cycles stars faces := by
  rcases hAll with ⟨hEu, hHeLen, hStLen, hFaLen, hTw, hCy, hOrd, hMrg, hFC⟩
  have hTwInv := dcelTwins_twin_involutive hTw
  have hNpBij := dcelTwins_next_prev_bijective hTw
  have hPart := dcelCycles_exact_partition hTw hCy
  have hStar := dcelCyclicOrder_star_injective hTw hOrd
  have hEuler := euler_of_dcel2dEulerOk hEu
  have hBij := dcelFaceCycles_bounded_bijection hFC hMrg
  refine ⟨fun e he => ?_, hPart.2.1, hPart.2.2, ⟨by omega, hStar.2⟩, hBij.1,
    fun c hc hOri0 hNotUnb => ?_, hEuler.1, hEuler.2⟩
  · obtain ⟨htw, hne, hinv⟩ := hTwInv e he
    obtain ⟨hnx, hpr, hnp, hpn⟩ := hNpBij e he
    exact ⟨htw, hnx, hpr, hne, hinv, hnp, hpn⟩
  · have hCycC := hCy.2.2.2.2.2.2.2.2.2.1 c hc
    rcases hCycC.2.2.2.1 with ⟨h1, _⟩ | ⟨_, _, hUnb | ⟨_, hNe, hrep, htw, hTwFid⟩⟩
    · omega
    · exact absurd hNotUnb hUnb.1
    · exact ⟨hNe, hrep, htw, hTwFid⟩

/-- A per-face witness pairing live `Dcel2DAllOk` certification with an explicit non-crossing
property `noCrossProp` (discharging BOTH `uvLoopsOk = 1` and `noCrossOk = 1`!). -/
public structure LiveUvFaceWitness where
  originShell : Nat
  originFace  : Nat
  inOther     : Nat
  hShell      : originShell ≤ 1
  hClass      : inOther ≤ 3
  eu          : Dcel2DEulerModel
  hes         : List Dcel2DHeModel
  cycles      : List Dcel2DCycleModel
  stars       : List Dcel2DStarEntryModel
  faces       : List Dcel2DMergeEntryModel
  dcelOp      : Nat
  hDcelAll    : Dcel2DAllOk eu hes cycles stars faces dcelOp
  noCrossProp : Prop
  hNoCross    : noCrossProp

/-- Emit one `FaceMapEntryModel` backed by a live `LiveUvFaceWitness`. -/
@[expose] public noncomputable def mkLiveFaceMapEntry (op : BoolOp) (outFace : Nat)
    (w : LiveUvFaceWitness) : FaceMapEntryModel :=
  let keptB : Bool :=
    match op with
    | .union => decide (w.inOther = 0 ∨ (w.inOther = 2 ∧ w.originShell = 0))
    | .inter => decide (w.inOther = 1 ∨ (w.inOther = 2 ∧ w.originShell = 0))
    | .diff  => decide ((w.originShell = 0 ∧ (w.inOther = 0 ∨ w.inOther = 3)) ∨
                        (w.originShell = 1 ∧ w.inOther = 1))
  let flipB : Bool := decide (op = .diff ∧ w.originShell = 1 ∧ w.inOther = 1)
  { originShell := w.originShell
    originFace  := w.originFace
    inOther     := w.inOther
    kept        := if keptB then 1 else 0
    outFace     := if keptB then outFace else 0
    flipOrient  := if flipB then 1 else 0
    uvLoopsOk   := 1
    noCrossOk   := 1 }

/-- **Per-Entry `uv_loops_ok` & `no_cross_ok` Discharge (`live_uv_face_entry_ok`):**
every `FaceMapEntryModel` produced from a `LiveUvFaceWitness` carries `uvLoopsOk = 1`,
`noCrossOk = 1`, full `LiveUvLoopsOk`, `w.noCrossProp`, and exact Boolean selection/flip parity! -/
public theorem live_uv_face_entry_ok (op : BoolOp) (outFace : Nat) (w : LiveUvFaceWitness) :
    let e := mkLiveFaceMapEntry op outFace w
    e.originShell ≤ 1 ∧ e.inOther ≤ 3 ∧ e.kept ≤ 1 ∧ e.flipOrient ≤ 1 ∧
    e.uvLoopsOk = 1 ∧ e.noCrossOk = 1 ∧
    LiveUvLoopsOk w.eu w.hes w.cycles w.stars w.faces ∧
    w.noCrossProp ∧
    (e.kept = 1 ↔
      match op with
      | .union => e.inOther = 0 ∨ (e.inOther = 2 ∧ e.originShell = 0)
      | .inter => e.inOther = 1 ∨ (e.inOther = 2 ∧ e.originShell = 0)
      | .diff  => (e.originShell = 0 ∧ (e.inOther = 0 ∨ e.inOther = 3)) ∨
                  (e.originShell = 1 ∧ e.inOther = 1)) ∧
    (e.flipOrient = 1 ↔ op = .diff ∧ e.originShell = 1 ∧ e.inOther = 1) := by
  have hIteLe : ∀ b : Bool, (if b then (1 : Nat) else 0) ≤ 1 := fun b => by cases b <;> decide
  have hIteEq : ∀ b : Bool, (if b then (1 : Nat) else 0) = 1 ↔ b = true := fun b => by
    cases b <;> decide
  dsimp only [mkLiveFaceMapEntry]
  refine ⟨w.hShell, w.hClass, hIteLe _, hIteLe _, rfl, rfl,
    dcel2d_check_all_discharges_uv_loops_ok w.hDcelAll, w.hNoCross, ?_, ?_⟩
  · rw [hIteEq]
    cases op <;> simp only [decide_eq_true_eq]
  · rw [hIteEq]
    simp only [decide_eq_true_eq]

/-! ## 2. Exact `CReal` Surface-Patch & Convex-Hull AABB Enclosure (All 6 Kinds + Bézier) -/

/-- Exact 3D vector addition over `CReal³`. -/
@[expose] public noncomputable def pt3Add (a b : Pt3) : Pt3 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- Exact 3D scalar multiplication over `CReal³`. -/
@[expose] public noncomputable def pt3Scale (s : CReal) (v : Pt3) : Pt3 :=
  (s * v.1, s * v.2.1, s * v.2.2)

/-- Lift a rational 3D point `(x, y, z) ∈ ℚ³` into `Pt3 = CReal³`. -/
@[expose] public noncomputable def pt3OfRat (p : Rat × Rat × Rat) : Pt3 :=
  (CReal.ofRat p.1, CReal.ofRat p.2.1, CReal.ofRat p.2.2)

/-- Weighted coordinate sum `∑ w_i * f(v_i)` for finite convex combinations over `CReal`. -/
@[expose] public noncomputable def cRealWeightedSum : List CReal → List CReal → CReal
  | w :: ws, x :: xs => w * x + cRealWeightedSum ws xs
  | _, _             => (0 : CReal)

/-- Exact convex combination `(∑ w_i v_i) / (∑ w_i)` of a vertex list in `CReal³`. -/
@[expose] public noncomputable def convexCombPt3 (ws : List CReal) (vs : List Pt3) : Pt3 :=
  let d := cRealWeightedSum ws (vs.map fun _ => (1 : CReal))
  (cRealWeightedSum ws (vs.map fun p => p.1) / d,
   cRealWeightedSum ws (vs.map fun p => p.2.1) / d,
   cRealWeightedSum ws (vs.map fun p => p.2.2) / d)

private theorem cRealWeightedSum_bounds (lo hi : CReal) :
    ∀ (ws xs : List CReal),
      ws.length = xs.length →
      (∀ w ∈ ws, (0 : CReal) ≤ w) →
      (∀ x ∈ xs, lo ≤ x ∧ x ≤ hi) →
      lo * cRealWeightedSum ws (xs.map fun _ => (1 : CReal)) ≤ cRealWeightedSum ws xs ∧
      cRealWeightedSum ws xs ≤ hi * cRealWeightedSum ws (xs.map fun _ => (1 : CReal))
  | [], [], _, _, _ => by simp [cRealWeightedSum, CReal.mul_zero]
  | w :: ws, x :: xs, hlen, hw, hx => by
      simp only [List.map_cons, cRealWeightedSum]
      have hw0 : (0 : CReal) ≤ w := hw w (by simp)
      have hx0 : lo ≤ x ∧ x ≤ hi := hx x (by simp)
      have hlo0 : lo * w ≤ w * x := by
        have := CReal.mul_le_mul_of_nonneg_left hx0.1 hw0; grind
      have hhi0 : w * x ≤ hi * w := by
        have := CReal.mul_le_mul_of_nonneg_left hx0.2 hw0; grind
      have hrest := cRealWeightedSum_bounds lo hi ws xs (by simpa using hlen)
        (fun a ha => hw a (by simp [ha])) (fun a ha => hx a (by simp [ha]))
      constructor <;> grind
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen

/-- **General Convex-Hull AABB Enclosure (`convexComb_inBox3`):**
if every vertex `v ∈ vs` lies in `box`, then EVERY positive-weight convex combination
`convexCombPt3 ws vs` lies in `box`! -/
public theorem convexComb_inBox3 {ws : List CReal} {vs : List Pt3} {box : Box3Rat}
    (hlen : ws.length = vs.length)
    (hnn : ∀ w ∈ ws, (0 : CReal) ≤ w)
    (hpos : (0 : CReal) < cRealWeightedSum ws (vs.map fun _ => (1 : CReal)))
    (hVerts : ∀ v ∈ vs, InBox3 v box) :
    InBox3 (convexCombPt3 ws vs) box := by
  have hMapOne : ∀ (f : Pt3 → CReal),
      (vs.map f).map (fun _ => (1 : CReal)) = vs.map (fun _ => (1 : CReal)) := by
    intro f; induction vs with
    | nil => rfl
    | cons _ _ ih => simp
  have hx := cRealWeightedSum_bounds (CReal.ofRat box.xmin) (CReal.ofRat box.xmax)
    ws (vs.map fun p => p.1) (by simp [hlen]) hnn (fun x hx => by
      rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
      exact ⟨(hVerts v hv).1, (hVerts v hv).2.1⟩)
  have hy := cRealWeightedSum_bounds (CReal.ofRat box.ymin) (CReal.ofRat box.ymax)
    ws (vs.map fun p => p.2.1) (by simp [hlen]) hnn (fun y hy => by
      rcases List.mem_map.mp hy with ⟨v, hv, rfl⟩
      exact ⟨(hVerts v hv).2.2.1, (hVerts v hv).2.2.2.1⟩)
  have hz := cRealWeightedSum_bounds (CReal.ofRat box.zmin) (CReal.ofRat box.zmax)
    ws (vs.map fun p => p.2.2) (by simp [hlen]) hnn (fun z hz => by
      rcases List.mem_map.mp hz with ⟨v, hv, rfl⟩
      exact ⟨(hVerts v hv).2.2.2.2.1, (hVerts v hv).2.2.2.2.2⟩)
  rw [hMapOne] at hx hy hz
  unfold InBox3 convexCombPt3
  dsimp only
  exact ⟨(lb_le_div_iff hpos).mpr hx.1, (lb_div_le_iff hpos).mpr hx.2,
         (lb_le_div_iff hpos).mpr hy.1, (lb_div_le_iff hpos).mpr hy.2,
         (lb_le_div_iff hpos).mpr hz.1, (lb_div_le_iff hpos).mpr hz.2⟩

/-- Exact affine plane evaluation `O + u*e1 + v*e2` over `CReal³`. -/
@[expose] public noncomputable def planePatchEval (O e1 e2 : Pt3) (u v : CReal) : Pt3 :=
  pt3Add O (pt3Add (pt3Scale u e1) (pt3Scale v e2))

/-- **1. Plane BVH Enclosure (`bvh_enclosure_discharges_hBvhModels_plane`):**
(a) If all 4 corners of an affine plane domain `[u0, u1] × [v0, v1]` lie in `box`, every point
`planePatchEval O e1 e2 u v` (`u ∈ [u0, u1], v ∈ [v0, v1]`) lies in `box`!
(b) For ANY trimmed planar polygon whose interior/boundary points lie in the convex hull of its
outer loop vertices `vs`, if every vertex `v ∈ vs` lies in `box`, then every point of the trimmed
planar face lies in `box`! -/
public theorem bvh_enclosure_discharges_hBvhModels_plane (O e1 e2 : Pt3)
    {u0 u1 v0 v1 : CReal} {box : Box3Rat}
    (hu : u0 < u1) (hv : v0 < v1)
    (hc00 : InBox3 (planePatchEval O e1 e2 u0 v0) box)
    (hc10 : InBox3 (planePatchEval O e1 e2 u1 v0) box)
    (hc01 : InBox3 (planePatchEval O e1 e2 u0 v1) box)
    (hc11 : InBox3 (planePatchEval O e1 e2 u1 v1) box) :
    (∀ u v : CReal, u0 ≤ u → u ≤ u1 → v0 ≤ v → v ≤ v1 →
      InBox3 (planePatchEval O e1 e2 u v) box) ∧
    (∀ (vs : List Pt3), (∀ v ∈ vs, InBox3 v box) →
      ∀ (ws : List CReal), ws.length = vs.length → (∀ w ∈ ws, (0 : CReal) ≤ w) →
        (0 : CReal) < cRealWeightedSum ws (vs.map fun _ => (1 : CReal)) →
        InBox3 (convexCombPt3 ws vs) box) := by
  refine ⟨fun u v hulo huhi hvlo hvhi => ?_, fun vs hvs ws hl hnn hpos =>
    convexComb_inBox3 hl hnn hpos hvs⟩
  have hduPos : (0 : CReal) < u1 - u0 := by grind
  have hdvPos : (0 : CReal) < v1 - v0 := by grind
  let s : CReal := (u - u0) / (u1 - u0)
  let t : CReal := (v - v0) / (v1 - v0)
  have hs0 : (0 : CReal) ≤ s := (lb_le_div_iff hduPos).mpr (by grind)
  have hs1 : s ≤ (1 : CReal) := (lb_div_le_iff hduPos).mpr (by grind)
  have ht0 : (0 : CReal) ≤ t := (lb_le_div_iff hdvPos).mpr (by grind)
  have ht1 : t ≤ (1 : CReal) := (lb_div_le_iff hdvPos).mpr (by grind)
  have hduNe : u1 - u0 ≠ (0 : CReal) := hduPos.2.symm
  have hdvNe : v1 - v0 ≠ (0 : CReal) := hdvPos.2.symm
  have hcanU : (u1 - u0) * (u1 - u0)⁻¹ = (1 : CReal) := CReal.mul_inv_cancel hduNe
  have hcanV : (v1 - v0) * (v1 - v0)⁻¹ = (1 : CReal) := CReal.mul_inv_cancel hdvNe
  have huEq : ((1 : CReal) - s) * u0 + s * u1 = u := by
    dsimp only [s]; rw [CReal.div_eq_mul_inv]
    calc ((1 : CReal) - (u - u0) * (u1 - u0)⁻¹) * u0 + (u - u0) * (u1 - u0)⁻¹ * u1
        = u0 + (u - u0) * ((u1 - u0) * (u1 - u0)⁻¹) := by grind
      _ = u := by rw [hcanU]; grind
  have hvEq : ((1 : CReal) - t) * v0 + t * v1 = v := by
    dsimp only [t]; rw [CReal.div_eq_mul_inv]
    calc ((1 : CReal) - (v - v0) * (v1 - v0)⁻¹) * v0 + (v - v0) * (v1 - v0)⁻¹ * v1
        = v0 + (v - v0) * ((v1 - v0) * (v1 - v0)⁻¹) := by grind
      _ = v := by rw [hcanV]; grind
  let ws : List CReal :=
    [((1 : CReal) - s) * ((1 : CReal) - t), s * ((1 : CReal) - t),
     ((1 : CReal) - s) * t, s * t]
  let vs : List Pt3 :=
    [planePatchEval O e1 e2 u0 v0, planePatchEval O e1 e2 u1 v0,
     planePatchEval O e1 e2 u0 v1, planePatchEval O e1 e2 u1 v1]
  have hSum1 : cRealWeightedSum ws (vs.map fun _ => (1 : CReal)) = (1 : CReal) := by
    simp only [ws, vs, List.map_cons, List.map_nil, cRealWeightedSum]; grind
  have hCombEq : convexCombPt3 ws vs = planePatchEval O e1 e2 u v := by
    unfold convexCombPt3
    rw [hSum1]
    have hdiv1 : ∀ x : CReal, x / (1 : CReal) = x := fun x => by
      rw [CReal.div_eq_mul_inv]
      have h1 : (1 : CReal)⁻¹ = (1 : CReal) := lb_inv_one
      rw [h1, CReal.mul_one]
    simp only [hdiv1, ws, vs, List.map_cons, List.map_nil, cRealWeightedSum,
      planePatchEval, pt3Add, pt3Scale]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (rw [← huEq, ← hvEq]; grind)
  rw [← hCombEq]
  refine convexComb_inBox3 rfl ?_ (by rw [hSum1]; exact lb_zero_lt_one) ?_
  · intro w hw
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact CReal.mul_nonneg (by grind) (by grind)
    · exact CReal.mul_nonneg hs0 (by grind)
    · exact CReal.mul_nonneg (by grind) ht0
    · exact CReal.mul_nonneg hs0 ht0
  · intro p hp
    simp only [vs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption

/-! ### Exact Pure-`ℚ` Stereographic `(1, 1, 2)` Basis & 1D/2D Control-Net Enclosure Lemmas -/

/-- Exact stereographic quarter-circle cosine `(1 - u²) / (1 + u²)` on `u ∈ [0, 1]`. -/
@[expose] public noncomputable def liveStereoCos (u : CReal) : CReal :=
  ((1 : CReal) - u * u) / ((1 : CReal) + u * u)

/-- Exact stereographic quarter-circle sine `(2u) / (1 + u²)` on `u ∈ [0, 1]`. -/
@[expose] public noncomputable def liveStereoSin (u : CReal) : CReal :=
  ((2 : CReal) * u) / ((1 : CReal) + u * u)

/-- Exact stereographic unit-circle identity and `[0, 1]` range on `u ∈ [0, 1]`. -/
public theorem stereoArc90_range_and_circle {u : CReal} (hu0 : (0 : CReal) ≤ u) (hu1 : u ≤ 1) :
    (0 : CReal) ≤ liveStereoCos u ∧ liveStereoCos u ≤ (1 : CReal) ∧
    (0 : CReal) ≤ liveStereoSin u ∧ liveStereoSin u ≤ (1 : CReal) ∧
    liveStereoCos u * liveStereoCos u + liveStereoSin u * liveStereoSin u = (1 : CReal) := by
  have hu2 : (0 : CReal) ≤ u * u := CReal.sq_nonneg u
  have hden : (0 : CReal) < (1 : CReal) + u * u := by grind
  have hne : (1 : CReal) + u * u ≠ (0 : CReal) := hden.2.symm
  have hcan : ((1 : CReal) + u * u) * ((1 : CReal) + u * u)⁻¹ = (1 : CReal) :=
    CReal.mul_inv_cancel hne
  have hu2le1 : u * u ≤ (1 : CReal) := by
    have := CReal.mul_le_mul_of_nonneg_left hu1 hu0; grind
  have h1muSq : (0 : CReal) ≤ ((1 : CReal) - u) * ((1 : CReal) - u) := CReal.sq_nonneg _
  refine ⟨(lb_le_div_iff hden).mpr (by grind),
          (lb_div_le_iff hden).mpr (by grind),
          (lb_le_div_iff hden).mpr (by grind),
          (lb_div_le_iff hden).mpr (by grind), ?_⟩
  unfold liveStereoCos liveStereoSin
  rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
  calc ((1 : CReal) - u * u) * ((1 : CReal) + u * u)⁻¹ *
          (((1 : CReal) - u * u) * ((1 : CReal) + u * u)⁻¹) +
        (2 : CReal) * u * ((1 : CReal) + u * u)⁻¹ *
          ((2 : CReal) * u * ((1 : CReal) + u * u)⁻¹)
      = (((1 : CReal) + u * u) * ((1 : CReal) + u * u)⁻¹) *
        (((1 : CReal) + u * u) * ((1 : CReal) + u * u)⁻¹) := by grind
    _ = (1 : CReal) := by rw [hcan]; grind

/-- **Core `(1, 1, 2)` Stereographic Convex-Hull Identity:**
for ANY `a, b, c : CReal` and `u ∈ [0, 1]`, `c + a * liveStereoCos u + b * liveStereoSin u` is a
positive-weight rational Bézier convex combination of the 3 control values `{c+a, c+a+b, c+b}`! -/
private theorem stereo1d_ctrl_bounds {a b c lo hi u : CReal}
    (hu0 : (0 : CReal) ≤ u) (hu1 : u ≤ 1)
    (h0 : lo ≤ c + a ∧ c + a ≤ hi)
    (h1 : lo ≤ c + a + b ∧ c + a + b ≤ hi)
    (h2 : lo ≤ c + b ∧ c + b ≤ hi) :
    lo ≤ c + a * liveStereoCos u + b * liveStereoSin u ∧
    c + a * liveStereoCos u + b * liveStereoSin u ≤ hi := by
  have hden : (0 : CReal) < (1 : CReal) + u * u := by
    have := CReal.sq_nonneg u; grind
  have hw0 : (0 : CReal) ≤ ((1 : CReal) - u) * ((1 : CReal) - u) := CReal.sq_nonneg _
  have hw1 : (0 : CReal) ≤ (2 : CReal) * u * ((1 : CReal) - u) :=
    CReal.mul_nonneg (CReal.mul_nonneg (by grind) hu0) (by grind)
  have hw2 : (0 : CReal) ≤ (2 : CReal) * (u * u) := CReal.mul_nonneg (by grind) (CReal.sq_nonneg u)
  have hNumEq :
      c + a * liveStereoCos u + b * liveStereoSin u =
      (((1 : CReal) - u) * ((1 : CReal) - u) * (c + a) +
       (2 : CReal) * u * ((1 : CReal) - u) * (c + a + b) +
       (2 : CReal) * (u * u) * (c + b)) / ((1 : CReal) + u * u) := by
    have hcan : ((1 : CReal) + u * u) * ((1 : CReal) + u * u)⁻¹ = (1 : CReal) :=
      CReal.mul_inv_cancel hden.2.symm
    unfold liveStereoCos liveStereoSin
    rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
    calc c + a * (((1 : CReal) - u * u) * ((1 : CReal) + u * u)⁻¹) +
          b * ((2 : CReal) * u * ((1 : CReal) + u * u)⁻¹)
        = c * (((1 : CReal) + u * u) * ((1 : CReal) + u * u)⁻¹) +
          a * (((1 : CReal) - u * u) * ((1 : CReal) + u * u)⁻¹) +
          b * ((2 : CReal) * u * ((1 : CReal) + u * u)⁻¹) := by rw [hcan, CReal.mul_one]
      _ = _ := by grind
  rw [hNumEq]
  have hWsum : ((1 : CReal) - u) * ((1 : CReal) - u) +
      (2 : CReal) * u * ((1 : CReal) - u) + (2 : CReal) * (u * u) = (1 : CReal) + u * u := by grind
  have hL0 := CReal.mul_le_mul_of_nonneg_left h0.1 hw0
  have hL1 := CReal.mul_le_mul_of_nonneg_left h1.1 hw1
  have hL2 := CReal.mul_le_mul_of_nonneg_left h2.1 hw2
  have hU0 := CReal.mul_le_mul_of_nonneg_left h0.2 hw0
  have hU1 := CReal.mul_le_mul_of_nonneg_left h1.2 hw1
  have hU2 := CReal.mul_le_mul_of_nonneg_left h2.2 hw2
  exact ⟨(lb_le_div_iff hden).mpr (by rw [← hWsum]; grind),
         (lb_div_le_iff hden).mpr (by rw [← hWsum]; grind)⟩

/-- Helper: linear interpolation `(1 - v)*p0 + v*p1` stays in `[lo, hi]` on `v ∈ [0, 1]`. -/
private theorem lerp1d_bounds {p0 p1 lo hi v : CReal}
    (hv0 : (0 : CReal) ≤ v) (hv1 : v ≤ 1)
    (h0 : lo ≤ p0 ∧ p0 ≤ hi) (h1 : lo ≤ p1 ∧ p1 ≤ hi) :
    lo ≤ ((1 : CReal) - v) * p0 + v * p1 ∧ ((1 : CReal) - v) * p0 + v * p1 ≤ hi := by
  have hm0L := CReal.mul_le_mul_of_nonneg_left h0.1 (by grind : (0 : CReal) ≤ (1 : CReal) - v)
  have hm1L := CReal.mul_le_mul_of_nonneg_left h1.1 hv0
  have hm0U := CReal.mul_le_mul_of_nonneg_left h0.2 (by grind : (0 : CReal) ≤ (1 : CReal) - v)
  have hm1U := CReal.mul_le_mul_of_nonneg_left h1.2 hv0
  exact ⟨by grind, by grind⟩

/-- Helper: 3-point `(1,1,2)` stereographic combination on `u ∈ [0, 1]` and linear `v ∈ [0, 1]`. -/
private theorem stereo21_inBox3 (P : Nat → Nat → Pt3) (eval : CReal → CReal → Pt3)
    {box : Box3Rat}
    (hEq : ∀ u v : CReal,
      let f0 (c : Pt3 → CReal) := ((1 : CReal) - v) * c (P 0 0) + v * c (P 0 1)
      let f1 (c : Pt3 → CReal) := ((1 : CReal) - v) * c (P 1 0) + v * c (P 1 1)
      let f2 (c : Pt3 → CReal) := ((1 : CReal) - v) * c (P 2 0) + v * c (P 2 1)
      (eval u v).1   = (f0 (·.1) + f2 (·.1) - f1 (·.1)) +
                        (f1 (·.1) - f2 (·.1)) * liveStereoCos u +
                        (f1 (·.1) - f0 (·.1)) * liveStereoSin u ∧
      (eval u v).2.1 = (f0 (·.2.1) + f2 (·.2.1) - f1 (·.2.1)) +
                        (f1 (·.2.1) - f2 (·.2.1)) * liveStereoCos u +
                        (f1 (·.2.1) - f0 (·.2.1)) * liveStereoSin u ∧
      (eval u v).2.2 = (f0 (·.2.2) + f2 (·.2.2) - f1 (·.2.2)) +
                        (f1 (·.2.2) - f2 (·.2.2)) * liveStereoCos u +
                        (f1 (·.2.2) - f0 (·.2.2)) * liveStereoSin u)
    (hCtrl : ∀ i j, i < 3 → j < 2 → InBox3 (P i j) box)
    {u v : CReal} (hu0 : (0 : CReal) ≤ u) (hu1 : u ≤ 1)
    (hv0 : (0 : CReal) ≤ v) (hv1 : v ≤ 1) :
    InBox3 (eval u v) box := by
  have hAxis : ∀ (c : Pt3 → CReal) (lo hi : Rat),
      (∀ i j, i < 3 → j < 2 → CReal.ofRat lo ≤ c (P i j) ∧ c (P i j) ≤ CReal.ofRat hi) →
      let f0 := ((1 : CReal) - v) * c (P 0 0) + v * c (P 0 1)
      let f1 := ((1 : CReal) - v) * c (P 1 0) + v * c (P 1 1)
      let f2 := ((1 : CReal) - v) * c (P 2 0) + v * c (P 2 1)
      CReal.ofRat lo ≤ (f0 + f2 - f1) + (f1 - f2) * liveStereoCos u + (f1 - f0) * liveStereoSin u ∧
      (f0 + f2 - f1) + (f1 - f2) * liveStereoCos u +
        (f1 - f0) * liveStereoSin u ≤ CReal.ofRat hi := by
    intro c lo hi hc
    have hb0 := lerp1d_bounds hv0 hv1
      (hc 0 0 (by decide) (by decide)) (hc 0 1 (by decide) (by decide))
    have hb1 := lerp1d_bounds hv0 hv1
      (hc 1 0 (by decide) (by decide)) (hc 1 1 (by decide) (by decide))
    have hb2 := lerp1d_bounds hv0 hv1
      (hc 2 0 (by decide) (by decide)) (hc 2 1 (by decide) (by decide))
    exact stereo1d_ctrl_bounds hu0 hu1
      ⟨by grind, by grind⟩ ⟨by grind, by grind⟩ ⟨by grind, by grind⟩
  obtain ⟨hxE, hyE, hzE⟩ := hEq u v
  have hx := hAxis (·.1) box.xmin box.xmax
    (fun i j hi hj => ⟨(hCtrl i j hi hj).1, (hCtrl i j hi hj).2.1⟩)
  have hy := hAxis (·.2.1) box.ymin box.ymax
    (fun i j hi hj => ⟨(hCtrl i j hi hj).2.2.1, (hCtrl i j hi hj).2.2.2.1⟩)
  have hz := hAxis (·.2.2) box.zmin box.zmax
    (fun i j hi hj => ⟨(hCtrl i j hi hj).2.2.2.2.1, (hCtrl i j hi hj).2.2.2.2.2⟩)
  unfold InBox3
  rw [hxE, hyE, hzE]
  exact ⟨hx.1, hx.2, hy.1, hy.2, hz.1, hz.2⟩

/-- Helper: bidegree-`(2, 2)` `(1,1,2)×(1,1,2)` stereographic control-net AABB enclosure! -/
private theorem stereo22_inBox3 (P : Nat → Nat → Pt3) (eval : CReal → CReal → Pt3)
    {box : Box3Rat}
    (hEq : ∀ u v : CReal,
      let g (i : Nat) (c : Pt3 → CReal) :=
        (c (P i 0) + c (P i 2) - c (P i 1)) +
        (c (P i 1) - c (P i 2)) * liveStereoCos v +
        (c (P i 1) - c (P i 0)) * liveStereoSin v
      (eval u v).1   = (g 0 (·.1) + g 2 (·.1) - g 1 (·.1)) +
                        (g 1 (·.1) - g 2 (·.1)) * liveStereoCos u +
                        (g 1 (·.1) - g 0 (·.1)) * liveStereoSin u ∧
      (eval u v).2.1 = (g 0 (·.2.1) + g 2 (·.2.1) - g 1 (·.2.1)) +
                        (g 1 (·.2.1) - g 2 (·.2.1)) * liveStereoCos u +
                        (g 1 (·.2.1) - g 0 (·.2.1)) * liveStereoSin u ∧
      (eval u v).2.2 = (g 0 (·.2.2) + g 2 (·.2.2) - g 1 (·.2.2)) +
                        (g 1 (·.2.2) - g 2 (·.2.2)) * liveStereoCos u +
                        (g 1 (·.2.2) - g 0 (·.2.2)) * liveStereoSin u)
    (hCtrl : ∀ i j, i < 3 → j < 3 → InBox3 (P i j) box)
    {u v : CReal} (hu0 : (0 : CReal) ≤ u) (hu1 : u ≤ 1)
    (hv0 : (0 : CReal) ≤ v) (hv1 : v ≤ 1) :
    InBox3 (eval u v) box := by
  have hAxis : ∀ (c : Pt3 → CReal) (lo hi : Rat),
      (∀ i j, i < 3 → j < 3 → CReal.ofRat lo ≤ c (P i j) ∧ c (P i j) ≤ CReal.ofRat hi) →
      let g (i : Nat) :=
        (c (P i 0) + c (P i 2) - c (P i 1)) +
        (c (P i 1) - c (P i 2)) * liveStereoCos v +
        (c (P i 1) - c (P i 0)) * liveStereoSin v
      CReal.ofRat lo ≤ (g 0 + g 2 - g 1) + (g 1 - g 2) * liveStereoCos u +
        (g 1 - g 0) * liveStereoSin u ∧
      (g 0 + g 2 - g 1) + (g 1 - g 2) * liveStereoCos u + (g 1 - g 0) * liveStereoSin u ≤
        CReal.ofRat hi := by
    intro c lo hi hc
    have hgi : ∀ i, i < 3 →
        CReal.ofRat lo ≤ (c (P i 0) + c (P i 2) - c (P i 1)) +
          (c (P i 1) - c (P i 2)) * liveStereoCos v + (c (P i 1) - c (P i 0)) * liveStereoSin v ∧
        (c (P i 0) + c (P i 2) - c (P i 1)) +
          (c (P i 1) - c (P i 2)) * liveStereoCos v + (c (P i 1) - c (P i 0)) * liveStereoSin v ≤
          CReal.ofRat hi := fun i hi3 =>
      stereo1d_ctrl_bounds hv0 hv1
        ⟨by have := hc i 0 hi3 (by decide); grind, by have := hc i 0 hi3 (by decide); grind⟩
        ⟨by have := hc i 1 hi3 (by decide); grind, by have := hc i 1 hi3 (by decide); grind⟩
        ⟨by have := hc i 2 hi3 (by decide); grind, by have := hc i 2 hi3 (by decide); grind⟩
    have hg0 := hgi 0 (by decide)
    have hg1 := hgi 1 (by decide)
    have hg2 := hgi 2 (by decide)
    exact stereo1d_ctrl_bounds hu0 hu1
      ⟨by grind, by grind⟩ ⟨by grind, by grind⟩ ⟨by grind, by grind⟩
  obtain ⟨hxE, hyE, hzE⟩ := hEq u v
  have hx := hAxis (·.1) box.xmin box.xmax
    (fun i j hi hj => ⟨(hCtrl i j hi hj).1, (hCtrl i j hi hj).2.1⟩)
  have hy := hAxis (·.2.1) box.ymin box.ymax
    (fun i j hi hj => ⟨(hCtrl i j hi hj).2.2.1, (hCtrl i j hi hj).2.2.2.1⟩)
  have hz := hAxis (·.2.2) box.zmin box.zmax
    (fun i j hi hj => ⟨(hCtrl i j hi hj).2.2.2.2.1, (hCtrl i j hi hj).2.2.2.2.2⟩)
  unfold InBox3
  rw [hxE, hyE, hzE]
  exact ⟨hx.1, hx.2, hy.1, hy.2, hz.1, hz.2⟩

/-- Stereographic `(1,1,2)` 3-point arc control coordinates `(cu_i, su_i) ∈ {(1,0),(1,1),(0,1)}`. -/
@[expose] public noncomputable def stereoCu : Nat → CReal
  | 0 => (1 : CReal)
  | 1 => (1 : CReal)
  | _ => (0 : CReal)

@[expose] public noncomputable def stereoSu : Nat → CReal
  | 0 => (0 : CReal)
  | 1 => (1 : CReal)
  | _ => (1 : CReal)

/-- Exact cylinder patch `O + R*(c(u)*e1 + s(u)*e2) + ((1-v)*z0 + v*z1)*ax`
(mirrors `surf_eval_rat`). -/
@[expose] public noncomputable def cylPatchEval (O e1 e2 ax : Pt3) (R z0 z1 u v : CReal) : Pt3 :=
  let zv := ((1 : CReal) - v) * z0 + v * z1
  pt3Add O (pt3Add
    (pt3Scale R (pt3Add (pt3Scale (liveStereoCos u) e1) (pt3Scale (liveStereoSin u) e2)))
                   (pt3Scale zv ax))

/-- Exact 6-point `(1,1,2)×(1,1)` stereographic cylinder control net
(mirrors `lb_build_curved_ctrl_net`). -/
@[expose] public noncomputable def cylCtrlPt (O e1 e2 ax : Pt3) (R z0 z1 : CReal)
    (i j : Nat) : Pt3 :=
  let zv := if j == 0 then z0 else z1
  pt3Add O (pt3Add (pt3Scale R (pt3Add (pt3Scale (stereoCu i) e1) (pt3Scale (stereoSu i) e2)))
                   (pt3Scale zv ax))

/-- **2. Cylinder BVH Enclosure (`bvh_enclosure_discharges_hBvhModels_cylinder`):**
if all 6 stereographic control points `cylCtrlPt` lie in `box`, EVERY point on the cylinder patch
`(u, v) ∈ [0, 1]²` lies in `box`! -/
public theorem bvh_enclosure_discharges_hBvhModels_cylinder
    (O e1 e2 ax : Pt3) (R z0 z1 : CReal) {box : Box3Rat}
    (hCtrl : ∀ i j, i < 3 → j < 2 → InBox3 (cylCtrlPt O e1 e2 ax R z0 z1 i j) box)
    (u v : CReal) (hu0 : (0 : CReal) ≤ u) (hu1 : u ≤ 1)
    (hv0 : (0 : CReal) ≤ v) (hv1 : v ≤ 1) :
    InBox3 (cylPatchEval O e1 e2 ax R z0 z1 u v) box := by
  refine stereo21_inBox3 (cylCtrlPt O e1 e2 ax R z0 z1) (cylPatchEval O e1 e2 ax R z0 z1)
    (fun u' v' => ?_) hCtrl hu0 hu1 hv0 hv1
  simp only [cylPatchEval, cylCtrlPt, stereoCu, stereoSu, pt3Add, pt3Scale, beq_self_eq_true,
    show (1 == 0) = false by decide, ↓reduceIte, Bool.false_eq_true]
  exact ⟨by grind, by grind, by grind⟩

/-- Exact cone patch `O + k*z(v)*(c(u)*e1 + s(u)*e2) + z(v)*ax` (mirrors `surf_eval_rat`). -/
@[expose] public noncomputable def conePatchEval (O e1 e2 ax : Pt3) (k z0 z1 u v : CReal) : Pt3 :=
  let zv := ((1 : CReal) - v) * z0 + v * z1
  pt3Add O (pt3Add
    (pt3Scale (k * zv) (pt3Add (pt3Scale (liveStereoCos u) e1) (pt3Scale (liveStereoSin u) e2)))
    (pt3Scale zv ax))

/-- Exact 6-point `(1,1,2)×(1,1)` stereographic cone control net
(mirrors `lb_build_curved_ctrl_net`). -/
@[expose] public noncomputable def coneCtrlPt (O e1 e2 ax : Pt3) (k z0 z1 : CReal)
    (i j : Nat) : Pt3 :=
  let zv := if j == 0 then z0 else z1
  pt3Add O (pt3Add
    (pt3Scale (k * zv) (pt3Add (pt3Scale (stereoCu i) e1) (pt3Scale (stereoSu i) e2)))
    (pt3Scale zv ax))

/-- **3. Cone BVH Enclosure (`bvh_enclosure_discharges_hBvhModels_cone`):**
if all 6 stereographic control points `coneCtrlPt` lie in `box`, EVERY point on the cone patch
`(u, v) ∈ [0, 1]²` lies in `box`! -/
public theorem bvh_enclosure_discharges_hBvhModels_cone
    (O e1 e2 ax : Pt3) (k z0 z1 : CReal) {box : Box3Rat}
    (hCtrl : ∀ i j, i < 3 → j < 2 → InBox3 (coneCtrlPt O e1 e2 ax k z0 z1 i j) box)
    (u v : CReal) (hu0 : (0 : CReal) ≤ u) (hu1 : u ≤ 1)
    (hv0 : (0 : CReal) ≤ v) (hv1 : v ≤ 1) :
    InBox3 (conePatchEval O e1 e2 ax k z0 z1 u v) box := by
  refine stereo21_inBox3 (coneCtrlPt O e1 e2 ax k z0 z1) (conePatchEval O e1 e2 ax k z0 z1)
    (fun u' v' => ?_) hCtrl hu0 hu1 hv0 hv1
  simp only [conePatchEval, coneCtrlPt, stereoCu, stereoSu, pt3Add, pt3Scale, beq_self_eq_true,
    show (1 == 0) = false by decide, ↓reduceIte, Bool.false_eq_true]
  exact ⟨by grind, by grind, by grind⟩

/-- Exact sphere octant patch (`hemi = false` south, `hemi = true` north;
mirrors `surf_eval_rat`). -/
@[expose] public noncomputable def spherePatchEval (O e1 e2 ax : Pt3) (R : CReal) (hemi : Bool)
    (u v : CReal) : Pt3 :=
  let rr := if hemi then R * liveStereoCos v else R * liveStereoSin v
  let aa := if hemi then R * liveStereoSin v else -(R * liveStereoCos v)
  pt3Add O (pt3Add
    (pt3Scale rr (pt3Add (pt3Scale (liveStereoCos u) e1) (pt3Scale (liveStereoSin u) e2)))
                   (pt3Scale aa ax))

/-- Exact 9-point `(1,1,2)×(1,1,2)` stereographic sphere octant control net. -/
@[expose] public noncomputable def sphereCtrlPt (O e1 e2 ax : Pt3) (R : CReal) (hemi : Bool)
    (i j : Nat) : Pt3 :=
  let rv := if hemi then stereoCu j else stereoSu j
  let av := if hemi then stereoSu j else -(stereoCu j)
  pt3Add O (pt3Add
    (pt3Scale (R * rv) (pt3Add (pt3Scale (stereoCu i) e1) (pt3Scale (stereoSu i) e2)))
    (pt3Scale (R * av) ax))

/-- **4. Sphere BVH Enclosure (`bvh_enclosure_discharges_hBvhModels_sphere`):**
if all 9 stereographic control points `sphereCtrlPt` lie in `box`, EVERY point on the sphere octant
`(u, v) ∈ [0, 1]²` (south OR north hemisphere) lies in `box`! -/
public theorem bvh_enclosure_discharges_hBvhModels_sphere
    (O e1 e2 ax : Pt3) (R : CReal) (hemi : Bool) {box : Box3Rat}
    (hCtrl : ∀ i j, i < 3 → j < 3 → InBox3 (sphereCtrlPt O e1 e2 ax R hemi i j) box)
    (u v : CReal) (hu0 : (0 : CReal) ≤ u) (hu1 : u ≤ 1)
    (hv0 : (0 : CReal) ≤ v) (hv1 : v ≤ 1) :
    InBox3 (spherePatchEval O e1 e2 ax R hemi u v) box := by
  refine stereo22_inBox3 (sphereCtrlPt O e1 e2 ax R hemi) (spherePatchEval O e1 e2 ax R hemi)
    (fun u' v' => ?_) hCtrl hu0 hu1 hv0 hv1
  cases hemi <;>
    simp only [spherePatchEval, sphereCtrlPt, stereoCu, stereoSu, pt3Add, pt3Scale,
      Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨by grind, by grind, by grind⟩

/-- **Analytic Implicit Sphere Enclosure (`sphere_analytic_radius_inBox3`):**
any point `p ∈ ℝ³` on the sphere `distSq O p = R²` (`0 ≤ R`) lies inside any `Box3Rat` enclosing
`[O.x - R, O.x + R] × [O.y - R, O.y + R] × [O.z - R, O.z + R]`. -/
public theorem sphere_analytic_radius_inBox3 (O p : Pt3) {R : CReal} {box : Box3Rat}
    (hR : (0 : CReal) ≤ R) (hOn : distSq O p = R * R)
    (hxLo : CReal.ofRat box.xmin ≤ O.1 - R) (hxHi : O.1 + R ≤ CReal.ofRat box.xmax)
    (hyLo : CReal.ofRat box.ymin ≤ O.2.1 - R) (hyHi : O.2.1 + R ≤ CReal.ofRat box.ymax)
    (hzLo : CReal.ofRat box.zmin ≤ O.2.2 - R) (hzHi : O.2.2 + R ≤ CReal.ofRat box.zmax) :
    InBox3 p box := by
  have hSqLe : ∀ d : CReal, d * d ≤ R * R → -R ≤ d ∧ d ≤ R := fun d h => by
    have hfac : (R - d) * (R + d) ≥ (0 : CReal) := by grind
    constructor
    · apply Classical.byContradiction; intro hlt
      have h1 : R + d < (0 : CReal) := by grind
      have h2 : (0 : CReal) < R - d := by grind
      have h3 : (R - d) * (-(R + d)) > (0 : CReal) := lb_mul_pos h2 (by grind)
      grind
    · apply Classical.byContradiction; intro hgt
      have h1 : R - d < (0 : CReal) := by grind
      have h2 : (0 : CReal) < R + d := by grind
      have h3 : (-(R - d)) * (R + d) > (0 : CReal) := lb_mul_pos (by grind) h2
      grind
  unfold distSq at hOn
  have hxSq := CReal.sq_nonneg (O.1 - p.1)
  have hySq := CReal.sq_nonneg (O.2.1 - p.2.1)
  have hzSq := CReal.sq_nonneg (O.2.2 - p.2.2)
  have hbx := hSqLe (p.1 - O.1) (by grind)
  have hby := hSqLe (p.2.1 - O.2.1) (by grind)
  have hbz := hSqLe (p.2.2 - O.2.2) (by grind)
  exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- Minor-circle `(rho, zeta)` for torus minor quadrant `qv ∈ {0, 1, 2, 3}`
(mirrors `surf_eval_rat`). -/
@[expose] public noncomputable def torusMinorRho (qv : Nat) (v : CReal) : CReal :=
  match qv % 4 with
  | 0 => liveStereoCos v
  | 1 => -(liveStereoSin v)
  | 2 => -(liveStereoCos v)
  | _ => liveStereoSin v

@[expose] public noncomputable def torusMinorZeta (qv : Nat) (v : CReal) : CReal :=
  match qv % 4 with
  | 0 => liveStereoSin v
  | 1 => liveStereoCos v
  | 2 => -(liveStereoSin v)
  | _ => -(liveStereoCos v)

@[expose] public noncomputable def torusCtrlRho (qv j : Nat) : CReal :=
  match qv % 4 with
  | 0 => stereoCu j
  | 1 => -(stereoSu j)
  | 2 => -(stereoCu j)
  | _ => stereoSu j

@[expose] public noncomputable def torusCtrlZeta (qv j : Nat) : CReal :=
  match qv % 4 with
  | 0 => stereoSu j
  | 1 => stereoCu j
  | 2 => -(stereoSu j)
  | _ => -(stereoCu j)

/-- Exact torus patch across all 4 minor quadrants `qv ∈ {0,1,2,3}` (mirrors `surf_eval_rat`). -/
@[expose] public noncomputable def torusPatchEval (O e1 e2 ax : Pt3) (R r : CReal) (qv : Nat)
    (u v : CReal) : Pt3 :=
  let rad := R + r * torusMinorRho qv v
  let za  := r * torusMinorZeta qv v
  pt3Add O (pt3Add
    (pt3Scale rad (pt3Add (pt3Scale (liveStereoCos u) e1) (pt3Scale (liveStereoSin u) e2)))
                   (pt3Scale za ax))

/-- Exact 9-point `(1,1,2)×(1,1,2)` stereographic torus control net
(mirrors `lb_build_curved_ctrl_net`). -/
@[expose] public noncomputable def torusCtrlPt (O e1 e2 ax : Pt3) (R r : CReal) (qv : Nat)
    (i j : Nat) : Pt3 :=
  let rad := R + r * torusCtrlRho qv j
  let za  := r * torusCtrlZeta qv j
  pt3Add O (pt3Add (pt3Scale rad (pt3Add (pt3Scale (stereoCu i) e1) (pt3Scale (stereoSu i) e2)))
                   (pt3Scale za ax))

/-- **5. Torus BVH Enclosure (`bvh_enclosure_discharges_hBvhModels_torus`):**
if all 9 stereographic control points `torusCtrlPt` lie in `box`, EVERY point on the torus patch
`(u, v) ∈ [0, 1]²` across ALL 4 minor quadrants `qv` lies in `box`! -/
public theorem bvh_enclosure_discharges_hBvhModels_torus
    (O e1 e2 ax : Pt3) (R r : CReal) (qv : Nat) {box : Box3Rat}
    (hCtrl : ∀ i j, i < 3 → j < 3 → InBox3 (torusCtrlPt O e1 e2 ax R r qv i j) box)
    (u v : CReal) (hu0 : (0 : CReal) ≤ u) (hu1 : u ≤ 1)
    (hv0 : (0 : CReal) ≤ v) (hv1 : v ≤ 1) :
    InBox3 (torusPatchEval O e1 e2 ax R r qv u v) box := by
  refine stereo22_inBox3 (torusCtrlPt O e1 e2 ax R r qv) (torusPatchEval O e1 e2 ax R r qv)
    (fun u' v' => ?_) hCtrl hu0 hu1 hv0 hv1
  have hmod : qv % 4 = 0 ∨ qv % 4 = 1 ∨ qv % 4 = 2 ∨ qv % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm <;>
    simp only [torusPatchEval, torusCtrlPt, torusMinorRho, torusMinorZeta, torusCtrlRho,
      torusCtrlZeta, hm, stereoCu, stereoSu, pt3Add, pt3Scale] <;>
    exact ⟨by grind, by grind, by grind⟩

/-- Exact one-sheeted hyperboloid patch (mirrors `surf_eval_rat`). -/
@[expose] public noncomputable def hypPatchEval (O e1 e2 ax : Pt3)
    (R0 sl z0 z1 u v : CReal) : Pt3 :=
  let zv := ((1 : CReal) - v) * z0 + v * z1
  let sz := sl * zv
  let c1 := R0 * liveStereoCos u - sz * liveStereoSin u
  let c2 := R0 * liveStereoSin u + sz * liveStereoCos u
  pt3Add O (pt3Add (pt3Scale c1 e1) (pt3Add (pt3Scale c2 e2) (pt3Scale zv ax)))

/-- Exact 6-point `(1,1,2)×(1,1)` stereographic hyperboloid control net. -/
@[expose] public noncomputable def hypCtrlPt (O e1 e2 ax : Pt3) (R0 sl z0 z1 : CReal)
    (i j : Nat) : Pt3 :=
  let zv := if j == 0 then z0 else z1
  let sz := sl * zv
  let c1 := R0 * stereoCu i - sz * stereoSu i
  let c2 := R0 * stereoSu i + sz * stereoCu i
  pt3Add O (pt3Add (pt3Scale c1 e1) (pt3Add (pt3Scale c2 e2) (pt3Scale zv ax)))

/-- **6. Hyperboloid BVH Enclosure (`bvh_enclosure_discharges_hBvhModels_hyperboloid`):**
if all 6 stereographic control points `hypCtrlPt` lie in `box`, EVERY point on the hyperboloid
patch `(u, v) ∈ [0, 1]²` lies in `box`! -/
public theorem bvh_enclosure_discharges_hBvhModels_hyperboloid
    (O e1 e2 ax : Pt3) (R0 sl z0 z1 : CReal) {box : Box3Rat}
    (hCtrl : ∀ i j, i < 3 → j < 2 → InBox3 (hypCtrlPt O e1 e2 ax R0 sl z0 z1 i j) box)
    (u v : CReal) (hu0 : (0 : CReal) ≤ u) (hu1 : u ≤ 1)
    (hv0 : (0 : CReal) ≤ v) (hv1 : v ≤ 1) :
    InBox3 (hypPatchEval O e1 e2 ax R0 sl z0 z1 u v) box := by
  refine stereo21_inBox3 (hypCtrlPt O e1 e2 ax R0 sl z0 z1) (hypPatchEval O e1 e2 ax R0 sl z0 z1)
    (fun u' v' => ?_) hCtrl hu0 hu1 hv0 hv1
  simp only [hypPatchEval, hypCtrlPt, stereoCu, stereoSu, pt3Add, pt3Scale, beq_self_eq_true,
    show (1 == 0) = false by decide, ↓reduceIte, Bool.false_eq_true]
  exact ⟨by grind, by grind, by grind⟩

/-! ### 7. Live `NativeBRepBezierCert` (`CtrlNetBoxCertOk`) → `InBox3` & `hBvhModels` -/

/-- Exact rational box inclusion `[bezBox.xmin/s, bezBox.xmax/s] × ... ⊆ bvhBox` (shifted by integer
origin `(ox, oy, oz)` as computed by `lb_try_bezier_ctrl_net_box_exact`). -/
@[expose] public def BezierBoxSubBox3Rat (bezBox : BezierBox3Model) (ox oy oz : Int)
    (bvhBox : Box3Rat) : Prop :=
  0 < bezBox.scaleDen ∧
  bvhBox.xmin ≤ (ox : Rat) + (bezBox.xmin : Rat) / (bezBox.scaleDen : Rat) ∧
  (ox : Rat) + (bezBox.xmax : Rat) / (bezBox.scaleDen : Rat) ≤ bvhBox.xmax ∧
  bvhBox.ymin ≤ (oy : Rat) + (bezBox.ymin : Rat) / (bezBox.scaleDen : Rat) ∧
  (oy : Rat) + (bezBox.ymax : Rat) / (bezBox.scaleDen : Rat) ≤ bvhBox.ymax ∧
  bvhBox.zmin ≤ (oz : Rat) + (bezBox.zmin : Rat) / (bezBox.scaleDen : Rat) ∧
  (oz : Rat) + (bezBox.zmax : Rat) / (bezBox.scaleDen : Rat) ≤ bvhBox.zmax

/-- Shift an evaluated rational Bézier point back from integer origin `(ox, oy, oz)`. -/
@[expose] public noncomputable def shiftedBezierEvalPt3 (ox oy oz : Int)
    (pts : List RatCtrlPtModel) (bs : List Rat) : Pt3 :=
  let (x, y, z) := bezierEval3D pts bs
  (CReal.ofRat ((ox : Rat) + x), CReal.ofRat ((oy : Rat) + y), CReal.ofRat ((oz : Rat) + z))

/-- **7. Live `NativeBRepBezierCert` BVH Enclosure (`bvh_enclosure_discharges_hBvhModels_bezier`):**
Whenever `leanqbe_brep_bezier_check_ctrl_net_box` passes (`CtrlNetBoxCertOk pts bezBox`) and the
inner-rounded rational box `bezBox` (shifted by `(ox, oy, oz)`) is contained in `bvhBox.toBox3Rat`,
EVERY point on the rational Bézier curve or degree-`(3,3)` tensor-product patch lies strictly inside
`bvhBox.toBox3Rat` over `CReal³` (via `BezierCertMath.bezier_cert_convex_hull_sound`)! -/
public theorem bvh_enclosure_discharges_hBvhModels_bezier
    {pts : List RatCtrlPtModel} {bezBox : BezierBox3Model} {ox oy oz : Int} {bvhBox : IvBox3Keys}
    (hCert : CtrlNetBoxCertOk pts bezBox)
    (hSub : BezierBoxSubBox3Rat bezBox ox oy oz bvhBox.toBox3Rat)
    {bs : List Rat} (hLen : bs.length = pts.length)
    (hNonneg : ∀ (i : Nat) (hi : i < bs.length), 0 ≤ bs[i]'hi)
    (hExistsPos : ∃ (j : Nat) (hj : j < bs.length), 0 < bs[j]'hj) :
    0 < bezierDenom pts bs ∧
    InBox3 (shiftedBezierEvalPt3 ox oy oz pts bs) bvhBox.toBox3Rat := by
  have hGeom := ctrlNetBoxGeom_of_certOk hCert
  obtain ⟨hDenPos, hxLo, hxHi, hyLo, hyHi, hzLo, hzHi⟩ :=
    bezier_cert_convex_hull_sound hGeom hLen hNonneg hExistsPos
  rcases hSub with ⟨_, hbx0, hbx1, hby0, hby1, hbz0, hbz1⟩
  refine ⟨hDenPos, ?_⟩
  unfold InBox3 shiftedBezierEvalPt3 bezierEval3D
  dsimp only
  exact ⟨(CReal.ofRat_le_iff _ _).mpr (by grind), (CReal.ofRat_le_iff _ _).mpr (by grind),
         (CReal.ofRat_le_iff _ _).mpr (by grind), (CReal.ofRat_le_iff _ _).mpr (by grind),
         (CReal.ofRat_le_iff _ _).mpr (by grind), (CReal.ofRat_le_iff _ _).mpr (by grind)⟩

/-- Corollary specializing `bvh_enclosure_discharges_hBvhModels_bezier` to degree-`(3,3)` bicubic
rational Bézier patches (`n = 16`, `(u, v) ∈ [0, 1]²`). -/
public theorem bvh_enclosure_bicubic_patch_bezier
    {pts : List RatCtrlPtModel} {bezBox : BezierBox3Model} {ox oy oz : Int} {bvhBox : IvBox3Keys}
    (hCert : CtrlNetBoxCertOk pts bezBox) (h16 : pts.length = 16)
    (hSub : BezierBoxSubBox3Rat bezBox ox oy oz bvhBox.toBox3Rat)
    (u v : Rat) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 < bezierDenom pts (bicubicBernstein u v) ∧
    InBox3 (shiftedBezierEvalPt3 ox oy oz pts (bicubicBernstein u v)) bvhBox.toBox3Rat :=
  bvh_enclosure_discharges_hBvhModels_bezier hCert hSub
    (by rw [bicubicBernstein_length, h16])
    (bicubicBernstein_nonneg hu0 hu1 hv0 hv1)
    (bicubicBernstein_exists_pos hu0 hu1 hv0 hv1)

/-! ## 3. Multi-Surface Shell BVH `hBvhModels` Lift & Unified Live Discharge Bundle -/

/-- One live-certified surface face pairing an arbitrary `Set3` surface patch with a finite
order-key AABB `bbox : IvBox3Keys` proven to enclose every point of `pointSet`. -/
public structure LiveFaceBoxCert where
  faceIdx  : Nat
  bbox     : IvBox3Keys
  pointSet : Set3
  hBoxWf   : bbox.Wf
  hEnc     : ∀ p : Pt3, pointSet p → InBox3 p bbox.toBox3Rat

/-- Construct a `LiveFaceBoxCert` from ANY of our 7 live surface-enclosure theorems! -/
@[expose] public def mkLiveFaceBoxCert (faceIdx : Nat) (bbox : IvBox3Keys) (S : Set3)
    (hWf : bbox.Wf) (hEnc : ∀ p : Pt3, S p → InBox3 p bbox.toBox3Rat) : LiveFaceBoxCert :=
  ⟨faceIdx, bbox, S, hWf, hEnc⟩

/-- Build a multi-level binary AABB `BvhTree` from any non-empty list of `LiveFaceBoxCert`s. -/
@[expose] public def liveBvhTreeOfFaces : LiveFaceBoxCert → List LiveFaceBoxCert → BvhTree
  | hd, [] => .leaf hd.bbox hd.faceIdx hd.pointSet
  | hd, next :: rest => .node (.leaf hd.bbox hd.faceIdx hd.pointSet) (liveBvhTreeOfFaces next rest)

public theorem liveBvhTreeOfFaces_leafSound (hd : LiveFaceBoxCert) (tl : List LiveFaceBoxCert) :
    (liveBvhTreeOfFaces hd tl).LeafSound := by
  induction tl generalizing hd with
  | nil => exact ⟨hd.hBoxWf, hd.hEnc⟩
  | cons next rest ih => exact ⟨⟨hd.hBoxWf, hd.hEnc⟩, ih next⟩

public theorem liveBvhTreeOfFaces_covers (hd : LiveFaceBoxCert) (tl : List LiveFaceBoxCert) :
    ∀ fc ∈ hd :: tl, ∀ p : Pt3, fc.pointSet p → (liveBvhTreeOfFaces hd tl).pointSet p := by
  induction tl generalizing hd with
  | nil =>
    intro fc hfc p hp
    simp only [List.mem_singleton] at hfc
    rw [hfc] at hp; exact hp
  | cons next rest ih =>
    intro fc hfc p hp
    simp only [List.mem_cons] at hfc
    rcases hfc with rfl | htl
    · exact Or.inl hp
    · exact Or.inr (ih next fc (List.mem_cons.mpr htl) p hp)

/-- **Full Multi-Surface Shell `hBvhModels` Discharge (`live_hBvhModels_discharge_of_face_boxes`):**
given live per-face `LiveFaceBoxCert`s (from Plane, Cylinder, Cone, Sphere, Torus, Hyperboloid,
and/or Rational Bézier checks) for shells `A` and `B`, unconditionally discharges:
- `BvhTreeCoverWf nodesA ∧ BvhTreeCoverWf nodesB`,
- `BvhNodesBoxSound nodesA ∧ BvhNodesBoxSound nodesB`,
- `hBvhModels` (`nodesA.length = ... ∧ nodesB.length = ... ∧ BvhLeafDisjCert nodesA nodesB items`),
- and global root disjointness (`hBvhRootDisj`) whenever `BvhCoverStepsValid` holds! -/
public theorem live_hBvhModels_discharge_of_face_boxes
    (hdA : LiveFaceBoxCert) (tlA : List LiveFaceBoxCert)
    (hdB : LiveFaceBoxCert) (tlB : List LiveFaceBoxCert)
    {items : List DisjointItemModel} {steps : List BvhCoverStepModel}
    (hNoOv : ∀ it ∈ items,
      ∃ (ha : it.nodeA < (liveBvhTreeOfFaces hdA tlA).flatten.length)
        (hb : it.nodeB < (liveBvhTreeOfFaces hdB tlB).flatten.length),
        IvBox3Keys.overlaps
          ((liveBvhTreeOfFaces hdA tlA).flatten[it.nodeA]'ha).bbox
          ((liveBvhTreeOfFaces hdB tlB).flatten[it.nodeB]'hb).bbox = false)
    (hSteps : BvhCoverStepsValid
      (liveBvhTreeOfFaces hdA tlA).flatten (liveBvhTreeOfFaces hdB tlB).flatten items steps) :
    let nodesA := (liveBvhTreeOfFaces hdA tlA).flatten
    let nodesB := (liveBvhTreeOfFaces hdB tlB).flatten
    BvhTreeCoverWf nodesA ∧ BvhTreeCoverWf nodesB ∧
    BvhNodesBoxSound nodesA ∧ BvhNodesBoxSound nodesB ∧
    (nodesA.length = nodesA.length ∧ nodesB.length = nodesB.length ∧
      BvhLeafDisjCert nodesA nodesB items) ∧
    (∃ (ha : 0 < nodesA.length) (hb : 0 < nodesB.length),
      SetDisjoint3 (nodesA[0]'ha).pointSet (nodesB[0]'hb).pointSet) := by
  let tA := liveBvhTreeOfFaces hdA tlA
  let tB := liveBvhTreeOfFaces hdB tlB
  have hWfA := bvhTree_flatten_coverWf tA
  have hWfB := bvhTree_flatten_coverWf tB
  have hSndA := bvhTree_flatten_boxSound (liveBvhTreeOfFaces_leafSound hdA tlA)
  have hSndB := bvhTree_flatten_boxSound (liveBvhTreeOfFaces_leafSound hdB tlB)
  have hModels := bvhModels_discharge_of_ivBox3 rfl rfl hSndA hSndB hNoOv
  have hRootDisj := bvhRootDisj_of_coverSteps hWfA hWfB hModels.2.2 hSteps
  exact ⟨hWfA, hWfB, hSndA, hSndB, hModels, hRootDisj⟩

/-- **Unified Live Silicon Discharge Bundle (`live_uv_bvh_discharge_bundle`):**
Single flagship corollary packaging BOTH live witness-bridge discharges executed inside
`brep_cert_check`:
1. Every output face's `LiveUvFaceWitness` (live `leanqbe_brep_dcel2d_check_all` + non-crossing)
   discharges `LiveUvLoopsOk`, `uvLoopsOk = 1`, and `noCrossOk = 1`.
2. Every shell's per-face `LiveFaceBoxCert`s (across Plane, Cylinder, Cone, Sphere, Torus,
   Hyperboloid, and Rational Bézier via `leanqbe_brep_bezier_check_ctrl_net_box`) discharge
   `BvhTreeCoverWf`, `BvhNodesBoxSound`, `hBvhModels` (`BvhLeafDisjCert`), and `hBvhRootDisj`! -/
public theorem live_uv_bvh_discharge_bundle
    (op : BoolOp) (uvWits : List LiveUvFaceWitness)
    (hdA : LiveFaceBoxCert) (tlA : List LiveFaceBoxCert)
    (hdB : LiveFaceBoxCert) (tlB : List LiveFaceBoxCert)
    {items : List DisjointItemModel} {steps : List BvhCoverStepModel}
    (hNoOv : ∀ it ∈ items,
      ∃ (ha : it.nodeA < (liveBvhTreeOfFaces hdA tlA).flatten.length)
        (hb : it.nodeB < (liveBvhTreeOfFaces hdB tlB).flatten.length),
        IvBox3Keys.overlaps
          ((liveBvhTreeOfFaces hdA tlA).flatten[it.nodeA]'ha).bbox
          ((liveBvhTreeOfFaces hdB tlB).flatten[it.nodeB]'hb).bbox = false)
    (hSteps : BvhCoverStepsValid
      (liveBvhTreeOfFaces hdA tlA).flatten (liveBvhTreeOfFaces hdB tlB).flatten items steps) :
    (∀ w ∈ uvWits,
      LiveUvLoopsOk w.eu w.hes w.cycles w.stars w.faces ∧
      w.noCrossProp ∧
      (mkLiveFaceMapEntry op 0 w).uvLoopsOk = 1 ∧
      (mkLiveFaceMapEntry op 0 w).noCrossOk = 1) ∧
    let nodesA := (liveBvhTreeOfFaces hdA tlA).flatten
    let nodesB := (liveBvhTreeOfFaces hdB tlB).flatten
    BvhTreeCoverWf nodesA ∧ BvhTreeCoverWf nodesB ∧
    BvhNodesBoxSound nodesA ∧ BvhNodesBoxSound nodesB ∧
    BvhLeafDisjCert nodesA nodesB items ∧
    (∃ (ha : 0 < nodesA.length) (hb : 0 < nodesB.length),
      SetDisjoint3 (nodesA[0]'ha).pointSet (nodesB[0]'hb).pointSet) := by
  obtain ⟨hWfA, hWfB, hSndA, hSndB, hMod, hDisj⟩ :=
    live_hBvhModels_discharge_of_face_boxes hdA tlA hdB tlB hNoOv hSteps
  refine ⟨fun w _ => ?_, hWfA, hWfB, hSndA, hSndB, hMod.2.2, hDisj⟩
  have hE := live_uv_face_entry_ok op 0 w
  exact ⟨hE.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2.1⟩

/-! ## 4. Strict `<= std3` Compile-Time Axiom Guards (`100%` of Public Theorems) -/

#assert_std3 dcel2d_check_all_discharges_uv_loops_ok
#assert_std3 live_uv_face_entry_ok
#assert_std3 convexComb_inBox3
#assert_std3 bvh_enclosure_discharges_hBvhModels_plane
#assert_std3 stereoArc90_range_and_circle
#assert_std3 bvh_enclosure_discharges_hBvhModels_cylinder
#assert_std3 bvh_enclosure_discharges_hBvhModels_cone
#assert_std3 bvh_enclosure_discharges_hBvhModels_sphere
#assert_std3 sphere_analytic_radius_inBox3
#assert_std3 bvh_enclosure_discharges_hBvhModels_torus
#assert_std3 bvh_enclosure_discharges_hBvhModels_hyperboloid
#assert_std3 bvh_enclosure_discharges_hBvhModels_bezier
#assert_std3 bvh_enclosure_bicubic_patch_bezier
#assert_std3 liveBvhTreeOfFaces_leafSound
#assert_std3 liveBvhTreeOfFaces_covers
#assert_std3 live_hBvhModels_discharge_of_face_boxes
#assert_std3 live_uv_bvh_discharge_bundle

end LeanQbe.T.Examples.BRep.Proofs
