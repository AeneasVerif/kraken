/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.StepExportV3
public import LeanQbe.T.Examples.BRep.Ref.StepExportV3
public import LeanQbe.T.Examples.BRep.Spec.StepExportV3
public import LeanQbe.T.Examples.BRep.Proofs.StepExportV3Math
public import LeanQbe.T.Examples.BRep.Proofs.StepExportV3Validate1Wp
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
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Validator WP Proofs — Part 2 (`StepExportV3Validate2Wp.lean`)

Verifies functions `17`–`20` (`validate_counts_verts`, `validate_edges_pcurves`, `validate_faces`,
`validate_shells_solids`) and exports reusable call combinators (`<= std3`, `0 sorry`,
`100%` `#assert_std3`, FrameCalc V2.10 `framecalc.check true`, `framecalc.foldPk true`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Src.StepExportV3
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable Call Combinators & Fast Zero-`omega` Arithmetic Helpers -/

public theorem stepV3_wp_call_validate_counts_verts {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : XPost} {aDesc : Arg Val i64} {descPtr : BitVec 64} {sc : StepV3SceneModel}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_validate_counts_verts" brepStepV3ValidateCountsVertsSpec)
    (hm : (StepV3SceneAt descPtr sc ⋆ R) m) (hDesc : aDesc.val = descPtr := by rfl)
    (hk : ∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3CountsVertsValid sc ∧ (StepV3SceneLiveAt descPtr sc ⋆ R) m) →
      (rc = 6#64 → ¬ (StepV3CountsVertsValid sc ∧ (StepV3SceneLiveAt descPtr sc ⋆ R) m)) →
      wp Γ Q X (k (rc, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i64])
      "brep_stepv3_validate_counts_verts" (aDesc, PUnit.unit) k) m := by
  refine ⟨fun (rc, _) m' => m' = m ∧ (rc = 1#64 ∨ rc = 6#64) ∧
      (rc = 1#64 → StepV3CountsVertsValid sc ∧ (StepV3SceneLiveAt descPtr sc ⋆ R) m) ∧
      (rc = 6#64 → ¬ (StepV3CountsVertsValid sc ∧ (StepV3SceneLiveAt descPtr sc ⋆ R) m)), X, ?_,
    fun (rc, _) _ ⟨hm', hD, hO, hF⟩ => hm' ▸ hk rc hD hO hF, fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepV3ValidateCountsVertsSpec, vals]; rw [hDesc]
  exact ⟨sc, R, hm, fun rc hD hO hF => ⟨rfl, hD, hO, hF⟩⟩

public theorem stepV3_wp_call_validate_edges_pcurves {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : XPost} {aDesc : Arg Val i64} {descPtr : BitVec 64} {sc : StepV3SceneModel}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_validate_edges_pcurves" brepStepV3ValidateEdgesPcurvesSpec)
    (hCV : StepV3CountsVertsValid sc) (hm : (StepV3SceneLiveAt descPtr sc ⋆ R) m)
    (hDesc : aDesc.val = descPtr := by rfl)
    (hk : ∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3VertsEdgesValid sc) → (rc = 6#64 → ¬ StepV3VertsEdgesValid sc) →
      wp Γ Q X (k (rc, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i64])
      "brep_stepv3_validate_edges_pcurves" (aDesc, PUnit.unit) k) m := by
  refine ⟨fun (rc, _) m' => m' = m ∧ (rc = 1#64 ∨ rc = 6#64) ∧
      (rc = 1#64 → StepV3VertsEdgesValid sc) ∧ (rc = 6#64 → ¬ StepV3VertsEdgesValid sc), X, ?_,
    fun (rc, _) _ ⟨hm', hD, hO, hF⟩ => hm' ▸ hk rc hD hO hF, fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepV3ValidateEdgesPcurvesSpec, vals]; rw [hDesc]
  exact ⟨sc, R, hCV, hm, fun rc hD hO hF => ⟨rfl, hD, hO, hF⟩⟩

public theorem stepV3_wp_call_validate_faces {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : XPost} {aDesc : Arg Val i64} {descPtr : BitVec 64} {sc : StepV3SceneModel}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_validate_faces" brepStepV3ValidateFacesSpec)
    (hVE : StepV3VertsEdgesValid sc) (hm : (StepV3SceneLiveAt descPtr sc ⋆ R) m)
    (hDesc : aDesc.val = descPtr := by rfl)
    (hk : ∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3FacesOnlyValid sc) → (rc = 6#64 → ¬ StepV3FacesOnlyValid sc) →
      wp Γ Q X (k (rc, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i64])
      "brep_stepv3_validate_faces" (aDesc, PUnit.unit) k) m := by
  refine ⟨fun (rc, _) m' => m' = m ∧ (rc = 1#64 ∨ rc = 6#64) ∧
      (rc = 1#64 → StepV3FacesOnlyValid sc) ∧ (rc = 6#64 → ¬ StepV3FacesOnlyValid sc), X, ?_,
    fun (rc, _) _ ⟨hm', hD, hO, hF⟩ => hm' ▸ hk rc hD hO hF, fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepV3ValidateFacesSpec, vals]; rw [hDesc]
  exact ⟨sc, R, hVE, hm, fun rc hD hO hF => ⟨rfl, hD, hO, hF⟩⟩

public theorem stepV3_wp_call_validate_shells_solids {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : XPost} {aDesc : Arg Val i64} {descPtr : BitVec 64} {sc : StepV3SceneModel}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_validate_shells_solids" brepStepV3ValidateShellsSolidsSpec)
    (hFO : StepV3FacesOnlyValid sc) (hm : (StepV3SceneLiveAt descPtr sc ⋆ R) m)
    (hDesc : aDesc.val = descPtr := by rfl)
    (hk : ∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3FacesShellsValid sc) → (rc = 6#64 → ¬ StepV3FacesShellsValid sc) →
      wp Γ Q X (k (rc, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i64])
      "brep_stepv3_validate_shells_solids" (aDesc, PUnit.unit) k) m := by
  refine ⟨fun (rc, _) m' => m' = m ∧ (rc = 1#64 ∨ rc = 6#64) ∧
      (rc = 1#64 → StepV3FacesShellsValid sc) ∧ (rc = 6#64 → ¬ StepV3FacesShellsValid sc), X, ?_,
    fun (rc, _) _ ⟨hm', hD, hO, hF⟩ => hm' ▸ hk rc hD hO hF, fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepV3ValidateShellsSolidsSpec, vals]; rw [hDesc]
  exact ⟨sc, R, hFO, hm, fun rc hD hO hF => ⟨rfl, hD, hO, hF⟩⟩

public theorem stepV3_bv64_eq_zero_nat {x : Nat} (hx : x < 2 ^ 64)
    (h : BitVec.ofNat 64 x = 0#64) : x = 0 := by
  have h1 := congrArg BitVec.toNat h; rw [stepV3_bv64_ofNat_toNat hx] at h1; exact h1

public theorem stepV3_bv64_succ_lt {k : BitVec 64} {n : Nat} (hn : n < 2 ^ 64)
    (hk : k.toNat < n) : (k + 1).toNat = k.toNat + 1 :=
  stepV3_bv64_add_toNat (by change k.toNat + 1 < 2 ^ 64; omega)

public theorem stepV3_zext_eq_iff {x : Nat} (hx : x < 2 ^ 32) {c : BitVec 64} :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 x) = c ↔ x = c.toNat := by
  constructor
  · intro h; have h1 := congrArg BitVec.toNat h; rwa [stepV3_bv32_zext64_toNat x hx] at h1
  · intro h; apply BitVec.eq_of_toNat_eq; rw [stepV3_bv32_zext64_toNat x hx, h]

public theorem stepV3_zext_eq_zext_iff {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 x) = BitVec.zeroExtend 64 (BitVec.ofNat 32 y) ↔
      x = y := by
  constructor
  · intro h; have h1 := congrArg BitVec.toNat h
    rwa [stepV3_bv32_zext64_toNat x hx, stepV3_bv32_zext64_toNat y hy] at h1
  · intro h; subst h; rfl

public theorem stepV3_zext_lt_ofNat {x n : Nat}
    (h : ¬ n % 2 ^ 64 ≤ x % 2 ^ 32 % 2 ^ 64) (hx : x < 2 ^ 32) (hn : n < 2 ^ 64) : x < n := by
  omega

public theorem stepV3_zext_ge_ofNat {x n : Nat}
    (h : n % 2 ^ 64 ≤ x % 2 ^ 32 % 2 ^ 64) (hx : x < 2 ^ 32) (hn : n < 2 ^ 64) : n ≤ x := by
  omega

public theorem stepV3_zext_gt_ofNat {x n : Nat}
    (h : n % 2 ^ 64 < x % 2 ^ 32 % 2 ^ 64) (hx : x < 2 ^ 32) (hn : n < 2 ^ 64) : n < x := by
  omega

public theorem stepV3_zext_range_gt {a b n : Nat}
    (hle : ¬ n % 2 ^ 64 < a % 2 ^ 32 % 2 ^ 64)
    (hgt : (2 ^ 64 - a % 2 ^ 32 % 2 ^ 64 + n) % 2 ^ 64 < b % 2 ^ 32 % 2 ^ 64)
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hn : n < 2 ^ 64) : n < a + b := by omega

public theorem stepV3_zext_range_le {a b n : Nat}
    (hle : ¬ n % 2 ^ 64 < a % 2 ^ 32 % 2 ^ 64)
    (hng : ¬ (2 ^ 64 - a % 2 ^ 32 % 2 ^ 64 + n) % 2 ^ 64 < b % 2 ^ 32 % 2 ^ 64)
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hn : n < 2 ^ 64) : a + b ≤ n := by omega

public theorem stepV3_zext_le_const {x : Nat} {c : BitVec 64}
    (h : ¬ c.toNat < x % 2 ^ 32 % 2 ^ 64) (hx : x < 2 ^ 32) : x ≤ c.toNat := by omega

public theorem stepV3_zext_gt_const {x : Nat} {c : BitVec 64}
    (h : c.toNat < x % 2 ^ 32 % 2 ^ 64) (hx : x < 2 ^ 32) : c.toNat < x := by omega

public theorem stepV3_zext_pos_of_ne0 {x : Nat} (hx : x < 2 ^ 32)
    (h : BitVec.zeroExtend 64 (BitVec.ofNat 32 x) ≠ 0#64) : 1 ≤ x := by
  have : x ≠ 0 := fun h0 => h ((stepV3_zext_eq_iff hx).mpr h0); omega

public theorem stepV3_bv_lt_ofNat {k : BitVec 64} {n : Nat}
    (h : k.toNat < n % 2 ^ 64) (hn : n < 2 ^ 64) : k.toNat < n := by
  rwa [Nat.mod_eq_of_lt hn] at h

public theorem stepV3_bv_eq_of_not_lt {k : BitVec 64} {n : Nat}
    (hle : k.toNat ≤ n) (h : ¬ k.toNat < n % 2 ^ 64) (hn : n < 2 ^ 64) : k.toNat = n := by
  rw [Nat.mod_eq_of_lt hn] at h; omega

public theorem stepV3_bv_lt_zext {k : BitVec 64} {x : Nat} (hx : x < 2 ^ 32)
    (h : k.toNat < x % 2 ^ 32 % 2 ^ 64) : k.toNat < x := by omega

public theorem stepV3_bv_eq_zext {k : BitVec 64} {x : Nat} (hx : x < 2 ^ 32) (hle : k.toNat ≤ x)
    (h : ¬ k.toNat < x % 2 ^ 32 % 2 ^ 64) : k.toNat = x := by omega

public theorem stepV3_meas_step {i n : Nat} (hi : i < n) : n - (i + 1) < n - i :=
  Nat.sub_lt_sub_left hi (Nat.lt_succ_self i)

public theorem stepV3_lt_of_succ_ne {j i : Nat} (h1 : j < i + 1) (hne : j ≠ i) : j < i :=
  Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) hne

public theorem stepV3_lt64_of_le_max {n : Nat} (h : n ≤ stepV3MaxCount) : n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h (by decide)

public theorem stepV3_lt64_of_lt32 {n : Nat} (h : n < 2 ^ 32) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

public theorem stepV3_lt64_of_lt57 {n : Nat} (h : n < 2 ^ 57) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

public theorem stepV3_lt64_of_lt56 {n : Nat} (h : n < 2 ^ 56) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

public theorem stepV3_lt64_of_lt54 {n : Nat} (h : n < 2 ^ 54) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

public theorem stepV3_lt64_of_lt53 {n : Nat} (h : n < 2 ^ 53) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

public theorem stepV3_not_lt_bv0 {j : Nat} (h : j < (0 : BitVec 64).toNat) : False :=
  Nat.not_lt_zero j h

public theorem stepV3_add_lt_of_le {a b k n : Nat} (h1 : a + b ≤ n) (h2 : k < b) : a + k < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h2 a) h1

public theorem stepV3_pos_of_lt {a b : Nat} (h : a < b) : 0 < b :=
  Nat.lt_of_le_of_lt (Nat.zero_le a) h

public theorem stepV3_lt_of_le_pos {a b n : Nat} (h1 : 1 ≤ b) (h2 : a + b ≤ n) : a < n :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h1) h2

public theorem stepV3_wp_group_jump {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {J : Cont []} {entry : Tup Cont [[]] → Expr Val Cont rs}
    (h : ∀ J' : Cont [], (∀ m', J () m' → J' () m') → wp Γ Q X (entry (J', ())) m) :
    wp Γ Q X (.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ => .jump J ()) Blocks.nil) entry) m :=
  wp_join_state0 (fun (_ : Unit) m' => J () m') (fun _ _ _ hJ => hJ)
    (fun J' hJ' => h J' fun m' hm' => hJ' () m' hm')

private theorem stepV3_bv64_gt_maxCount {x : Nat} (hx : x < 2 ^ 64)
    (h : (0x03FFFFFF : BitVec 64).toNat < (BitVec.ofNat 64 x).toNat) : stepV3MaxCount < x := by
  rw [stepV3_bv64_ofNat_toNat hx] at h
  have hm : (0x03FFFFFF : BitVec 64).toNat = stepV3MaxCount := rfl; omega

private theorem stepV3_bv64_not_gt_maxFlags {x : Nat} (hx : x < 2 ^ 64)
    (h : ¬ (3 : BitVec 64).toNat < (BitVec.ofNat 64 x).toNat) : x ≤ stepV3MaxFlags := by
  rw [stepV3_bv64_ofNat_toNat hx] at h
  have hm : (3 : BitVec 64).toNat = stepV3MaxFlags := rfl; omega

private theorem stepV3_bv64_gt_maxFlags {x : Nat} (hx : x < 2 ^ 64)
    (h : (3 : BitVec 64).toNat < (BitVec.ofNat 64 x).toNat) : stepV3MaxFlags < x := by
  rw [stepV3_bv64_ofNat_toNat hx] at h
  have hm : (3 : BitVec 64).toNat = stepV3MaxFlags := rfl; omega

private theorem stepV3_bv64_pos_of_gt0 {x : Nat}
    (h : (0 : BitVec 64).toNat < x % 2 ^ 64) (hx : x < 2 ^ 64) : 0 < x := by
  rwa [Nat.mod_eq_of_lt hx] at h

private theorem stepV3_bv64_zero_of_not_gt0 {x : Nat}
    (h : ¬ (0 : BitVec 64).toNat < x % 2 ^ 64) (hx : x < 2 ^ 64) : x = 0 := by
  rw [Nat.mod_eq_of_lt hx] at h; change ¬ 0 < x at h; omega

private theorem stepV3_fail_cv {sc : StepV3SceneModel} {descPtr : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Cont [i64]}
    (hHold : StepV3HoldQ (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3CountsVertsValid sc ∧ (StepV3SceneLiveAt descPtr sc ⋆ R) m) →
      (rc = 6#64 → ¬ (StepV3CountsVertsValid sc ∧ (StepV3SceneLiveAt descPtr sc ⋆ R) m)) →
      Q (rc, PUnit.unit) m))
    (hNot : ¬ (StepV3CountsVertsValid sc ∧ (StepV3SceneLiveAt descPtr sc ⋆ R) m)) :
    Q (6#64, PUnit.unit) m :=
  hHold.val 6#64 (Or.inr rfl) (fun h => absurd h (by decide)) (fun _ => hNot)

private theorem stepV3_fail_cnt0 {sc : StepV3SceneModel} {descPtr : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Cont [i64]} {x : Nat}
    (hHold : StepV3HoldQ (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3CountsVertsValid sc ∧ (StepV3SceneLiveAt descPtr sc ⋆ R) m) →
      (rc = 6#64 → ¬ (StepV3CountsVertsValid sc ∧ (StepV3SceneLiveAt descPtr sc ⋆ R) m)) →
      Q (rc, PUnit.unit) m))
    (hx : x < 2 ^ 64) (h0 : BitVec.ofNat 64 x = 0#64) (hReq : StepV3CountsValid sc → 0 < x) :
    Q (6#64, PUnit.unit) m :=
  stepV3_fail_cv hHold fun h =>
    Nat.lt_irrefl 0 (stepV3_bv64_eq_zero_nat hx h0 ▸ hReq h.1.1)

private theorem stepV3_fail_cntM {sc : StepV3SceneModel} {descPtr : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Cont [i64]} {x : Nat}
    (hHold : StepV3HoldQ (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3CountsVertsValid sc ∧ (StepV3SceneLiveAt descPtr sc ⋆ R) m) →
      (rc = 6#64 → ¬ (StepV3CountsVertsValid sc ∧ (StepV3SceneLiveAt descPtr sc ⋆ R) m)) →
      Q (rc, PUnit.unit) m))
    (hx : x < 2 ^ 64) (hgt : (0x03FFFFFF : BitVec 64).toNat < (BitVec.ofNat 64 x).toNat)
    (hReq : StepV3CountsValid sc → x ≤ stepV3MaxCount) : Q (6#64, PUnit.unit) m :=
  stepV3_fail_cv hHold fun h => Nat.not_le_of_gt (stepV3_bv64_gt_maxCount hx hgt) (hReq h.1.1)

private theorem stepV3_fail_cnt_fl {sc : StepV3SceneModel} {descPtr : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Cont [i64]}
    (hHold : StepV3HoldQ (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3CountsVertsValid sc ∧ (StepV3SceneLiveAt descPtr sc ⋆ R) m) →
      (rc = 6#64 → ¬ (StepV3CountsVertsValid sc ∧ (StepV3SceneLiveAt descPtr sc ⋆ R) m)) →
      Q (rc, PUnit.unit) m))
    (hfl64 : sc.flags < 2 ^ 64) (h : (3 : BitVec 64).toNat < (BitVec.ofNat 64 sc.flags).toNat) :
    Q (6#64, PUnit.unit) m :=
  stepV3_fail_cv hHold fun hV => Nat.not_le_of_gt (stepV3_bv64_gt_maxFlags hfl64 h) hV.1.1.1

private theorem stepV3_fail_cnt_nh2 {sc : StepV3SceneModel} {descPtr : BitVec 64}
    {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Cont [i64]}
    (hHold : StepV3HoldQ (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3CountsVertsValid sc ∧ (StepV3SceneLiveAt descPtr sc ⋆ R) m) →
      (rc = 6#64 → ¬ (StepV3CountsVertsValid sc ∧ (StepV3SceneLiveAt descPtr sc ⋆ R) m)) →
      Q (rc, PUnit.unit) m))
    (hnh : sc.hes.length < 2 ^ 56) (hne : sc.edges.length < 2 ^ 53)
    (h : BitVec.ofNat 64 sc.hes.length ≠ BitVec.ofNat 64 sc.edges.length * 2) :
    Q (6#64, PUnit.unit) m :=
  stepV3_fail_cv hHold fun hV => by
    apply h; apply BitVec.eq_of_toNat_eq
    rw [stepV3_bv64_ofNat_toNat (by omega), BitVec.toNat_mul,
      stepV3_bv64_ofNat_toNat (by omega), show (2 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    have := hV.1.1.2.2.2.2.2.2.2.2.2.2.2.1; omega

private theorem stepV3_fail_ptr_eq0 {sc : StepV3SceneModel} {descPtr p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Cont [i64]} {off : BitVec 64}
    (hHold : StepV3HoldQ (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3CountsVertsValid sc ∧ (StepV3SceneLiveAt descPtr sc ⋆ R) m) →
      (rc = 6#64 → ¬ (StepV3CountsVertsValid sc ∧ (StepV3SceneLiveAt descPtr sc ⋆ R) m)) →
      Q (rc, PUnit.unit) m))
    (hl : loadVal m i64 (descPtr + off) = some p) (hp0 : p = 0#64)
    (hReq : StepV3ScenePtrsOk descPtr sc m →
      ∃ q : BitVec 64, loadVal m i64 (descPtr + off) = some q ∧ q ≠ 0#64) :
    Q (6#64, PUnit.unit) m :=
  stepV3_fail_cv hHold fun ⟨_, hLive⟩ => by
    obtain ⟨q, lq, hqNe⟩ := hReq (stepV3SceneLiveAt_in_frame hLive).2
    exact hqNe (hp0 ▸ Option.some.inj (lq.symm.trans hl))

private theorem stepV3_ptrs_ok_loads {descPtr : BitVec 64} {sc : StepV3SceneModel} {m : Mem 64}
    (h : StepV3ScenePtrsOk descPtr sc m) :
    (∃ q, loadVal m i64 (descPtr + 0#64) = some q ∧ q ≠ 0#64) ∧
    (sc.ctrlPts.length > 0 → ∃ q, loadVal m i64 (descPtr + 16#64) = some q ∧ q ≠ 0#64) ∧
    (sc.knots.length > 0 → ∃ q, loadVal m i64 (descPtr + 32#64) = some q ∧ q ≠ 0#64) ∧
    (sc.pcurvePts.length > 0 → ∃ q, loadVal m i64 (descPtr + 48#64) = some q ∧ q ≠ 0#64) ∧
    (sc.pcurves.length > 0 → ∃ q, loadVal m i64 (descPtr + 64#64) = some q ∧ q ≠ 0#64) ∧
    (∃ q, loadVal m i64 (descPtr + 80#64) = some q ∧ q ≠ 0#64) ∧
    (∃ q, loadVal m i64 (descPtr + 96#64) = some q ∧ q ≠ 0#64) ∧
    (∃ q, loadVal m i64 (descPtr + 112#64) = some q ∧ q ≠ 0#64) ∧
    (∃ q, loadVal m i64 (descPtr + 128#64) = some q ∧ q ≠ 0#64) ∧
    (∃ q, loadVal m i64 (descPtr + 144#64) = some q ∧ q ≠ 0#64) ∧
    (∃ q, loadVal m i64 (descPtr + 160#64) = some q ∧ q ≠ 0#64) := by
  rcases h with ⟨v, c, k, p2, pc, e, he, l, f, sh, sol,
    lv, hv, lc, hc, lk, hk, lp2, hp2, lpc, hpc, le, hne, lhe, hhe, ll, hl,
    lf, hf, lsh, hsh, lsol, hsol⟩
  exact ⟨⟨v, by simpa using lv, hv⟩, fun h => ⟨c, lc, hc h⟩, fun h => ⟨k, lk, hk h⟩,
    fun h => ⟨p2, lp2, hp2 h⟩, fun h => ⟨pc, lpc, hpc h⟩, ⟨e, le, hne⟩, ⟨he, lhe, hhe⟩,
    ⟨l, ll, hl⟩, ⟨f, lf, hf⟩, ⟨sh, lsh, hsh⟩, ⟨sol, lsol, hsol⟩⟩

private theorem stepV3_counts_of_checks {sc : StepV3SceneModel}
    (hfl64 : sc.flags < 2 ^ 64)
    (hnv56 : sc.verts.length < 2 ^ 56) (hnc56 : sc.ctrlPts.length < 2 ^ 56)
    (hnk57 : sc.knots.length < 2 ^ 57) (hnp257 : sc.pcurvePts.length < 2 ^ 57)
    (hnpc56 : sc.pcurves.length < 2 ^ 56) (hne53 : sc.edges.length < 2 ^ 53)
    (hnh56 : sc.hes.length < 2 ^ 56) (hnl57 : sc.loops.length < 2 ^ 57)
    (hnf54 : sc.faces.length < 2 ^ 54) (hnsh56 : sc.shells.length < 2 ^ 56)
    (hnsol57 : sc.solids.length < 2 ^ 57)
    (h1 : ¬ (3 : BitVec 64).toNat < (BitVec.ofNat 64 sc.flags).toNat)
    (h2 : BitVec.ofNat 64 sc.verts.length ≠ 0#64)
    (h3 : ¬ (0x03FFFFFF : BitVec 64).toNat < (BitVec.ofNat 64 sc.verts.length).toNat)
    (h4 : ¬ (0x03FFFFFF : BitVec 64).toNat < (BitVec.ofNat 64 sc.ctrlPts.length).toNat)
    (h5 : ¬ (0x03FFFFFF : BitVec 64).toNat < (BitVec.ofNat 64 sc.knots.length).toNat)
    (h6 : ¬ (0x03FFFFFF : BitVec 64).toNat < (BitVec.ofNat 64 sc.pcurvePts.length).toNat)
    (h7 : ¬ (0x03FFFFFF : BitVec 64).toNat < (BitVec.ofNat 64 sc.pcurves.length).toNat)
    (h8 : BitVec.ofNat 64 sc.edges.length ≠ 0#64)
    (h9 : ¬ (0x03FFFFFF : BitVec 64).toNat < (BitVec.ofNat 64 sc.edges.length).toNat)
    (h10 : BitVec.ofNat 64 sc.hes.length ≠ 0#64)
    (h11 : ¬ (0x03FFFFFF : BitVec 64).toNat < (BitVec.ofNat 64 sc.hes.length).toNat)
    (h12 : BitVec.ofNat 64 sc.hes.length = BitVec.ofNat 64 sc.edges.length * 2)
    (h13 : BitVec.ofNat 64 sc.loops.length ≠ 0#64)
    (h14 : ¬ (0x03FFFFFF : BitVec 64).toNat < (BitVec.ofNat 64 sc.loops.length).toNat)
    (h15 : BitVec.ofNat 64 sc.faces.length ≠ 0#64)
    (h16 : ¬ (0x03FFFFFF : BitVec 64).toNat < (BitVec.ofNat 64 sc.faces.length).toNat)
    (h17 : BitVec.ofNat 64 sc.shells.length ≠ 0#64)
    (h18 : ¬ (0x03FFFFFF : BitVec 64).toNat < (BitVec.ofNat 64 sc.shells.length).toNat)
    (h19 : BitVec.ofNat 64 sc.solids.length ≠ 0#64)
    (h20 : ¬ (0x03FFFFFF : BitVec 64).toNat < (BitVec.ofNat 64 sc.solids.length).toNat) :
    StepV3CountsValid sc :=
  ⟨stepV3_bv64_not_gt_maxFlags hfl64 h1,
   stepV3_bv64_ne_zero_pos (by omega) h2, stepV3_bv64_not_gt_maxCount (by omega) h3,
   stepV3_bv64_not_gt_maxCount (by omega) h4, stepV3_bv64_not_gt_maxCount (by omega) h5,
   stepV3_bv64_not_gt_maxCount (by omega) h6, stepV3_bv64_not_gt_maxCount (by omega) h7,
   stepV3_bv64_ne_zero_pos (by omega) h8, stepV3_bv64_not_gt_maxCount (by omega) h9,
   stepV3_bv64_ne_zero_pos (by omega) h10, stepV3_bv64_not_gt_maxCount (by omega) h11,
   by have heq := congrArg BitVec.toNat h12
      rw [stepV3_bv64_ofNat_toNat (by omega), BitVec.toNat_mul,
        stepV3_bv64_ofNat_toNat (by omega), show (2 : BitVec 64).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (by omega)] at heq; omega,
   stepV3_bv64_ne_zero_pos (by omega) h13, stepV3_bv64_not_gt_maxCount (by omega) h14,
   stepV3_bv64_ne_zero_pos (by omega) h15, stepV3_bv64_not_gt_maxCount (by omega) h16,
   stepV3_bv64_ne_zero_pos (by omega) h17, stepV3_bv64_not_gt_maxCount (by omega) h18,
   stepV3_bv64_ne_zero_pos (by omega) h19, stepV3_bv64_not_gt_maxCount (by omega) h20⟩

private theorem stepV3_sceneAt_to_live_sep
    {descPtr vP cP kP p2P pcP eP hP lP fP shP solP : BitVec 64}
    {sc : StepV3SceneModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (StepV3SceneAt descPtr sc ⋆ R) m)
    (lv : loadVal m i64 descPtr = some vP) (hv : vP ≠ 0#64)
    (lc : loadVal m i64 (descPtr + 16#64) = some cP) (hc : sc.ctrlPts.length > 0 → cP ≠ 0#64)
    (lk : loadVal m i64 (descPtr + 32#64) = some kP) (hk : sc.knots.length > 0 → kP ≠ 0#64)
    (lp2 : loadVal m i64 (descPtr + 48#64) = some p2P) (hp2 : sc.pcurvePts.length > 0 → p2P ≠ 0#64)
    (lpc : loadVal m i64 (descPtr + 64#64) = some pcP) (hpc : sc.pcurves.length > 0 → pcP ≠ 0#64)
    (le : loadVal m i64 (descPtr + 80#64) = some eP) (he : eP ≠ 0#64)
    (lh : loadVal m i64 (descPtr + 96#64) = some hP) (hh : hP ≠ 0#64)
    (ll : loadVal m i64 (descPtr + 112#64) = some lP) (hl : lP ≠ 0#64)
    (lf : loadVal m i64 (descPtr + 128#64) = some fP) (hf : fP ≠ 0#64)
    (lsh : loadVal m i64 (descPtr + 144#64) = some shP) (hsh : shP ≠ 0#64)
    (lsol : loadVal m i64 (descPtr + 160#64) = some solP) (hsol : solP ≠ 0#64) :
    (StepV3SceneLiveAt descPtr sc ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hSc1, hR2⟩
  have hEq : (Eq m1 ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR2⟩
  refine sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hSc1, ?_⟩, hR2⟩
  rcases hSc1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    v1, c1, k1, p21, pc1, e1, h1, l1, f1, sh1, sol1,
    lv1, _, lc1, _, lk1, _, lp21, _, lpc1, _, le1, _,
    lh1, _, ll1, _, lf1, _, lsh1, _, lsol1, _, _,
    _, _, _, _, _, _, _, _, _, _, _⟩
  have eqPtr : ∀ {a x y : BitVec 64}, loadVal m1 i64 a = some x →
      loadVal m i64 a = some y → x = y := fun h1 h2 =>
    Option.some.inj ((loadVal_frame hEq h1).symm.trans h2)
  exact ⟨v1, c1, k1, p21, pc1, e1, h1, l1, f1, sh1, sol1,
    lv1, (eqPtr lv1 lv) ▸ hv, lc1, (eqPtr lc1 lc) ▸ hc,
    lk1, (eqPtr lk1 lk) ▸ hk, lp21, (eqPtr lp21 lp2) ▸ hp2,
    lpc1, (eqPtr lpc1 lpc) ▸ hpc, le1, (eqPtr le1 le) ▸ he,
    lh1, (eqPtr lh1 lh) ▸ hh, ll1, (eqPtr ll1 ll) ▸ hl,
    lf1, (eqPtr lf1 lf) ▸ hf, lsh1, (eqPtr lsh1 lsh) ▸ hsh,
    lsol1, (eqPtr lsol1 lsol) ▸ hsol⟩

private theorem stepV3_not_pos_of_zext0 {x : Nat} (hx : x < 2 ^ 32)
    (h0 : BitVec.zeroExtend 64 (BitVec.ofNat 32 x) = 0#64) (h1 : 1 ≤ x) : False := by
  have h := (stepV3_zext_eq_iff hx (c := 0#64)).mp h0; change x = 0 at h; omega

private theorem stepV3_bv_range_gt {a : BitVec 64} {b n : Nat}
    (hle : a.toNat ≤ n)
    (hgt : (2 ^ 64 - a.toNat + n) % 2 ^ 64 < b % 2 ^ 32 % 2 ^ 64)
    (hb : b < 2 ^ 32) (hn : n < 2 ^ 64) : n < a.toNat + b := by omega

private theorem stepV3_bv_range_le {a : BitVec 64} {b n : Nat}
    (hle : a.toNat ≤ n)
    (hng : ¬ (2 ^ 64 - a.toNat + n) % 2 ^ 64 < b % 2 ^ 32 % 2 ^ 64)
    (hb : b < 2 ^ 32) (hn : n < 2 ^ 64) : a.toNat + b ≤ n := by omega

private theorem stepV3_sceneAt_count_loads {descPtr : BitVec 64} {sc : StepV3SceneModel}
    {m : Mem 64} (h : StepV3SceneAt descPtr sc m) :
    sc.flags < 2 ^ 64 ∧ sc.verts.length < 2 ^ 56 ∧ sc.ctrlPts.length < 2 ^ 56 ∧
    sc.knots.length < 2 ^ 57 ∧ sc.pcurvePts.length < 2 ^ 57 ∧ sc.pcurves.length < 2 ^ 56 ∧
    sc.edges.length < 2 ^ 53 ∧ sc.hes.length < 2 ^ 56 ∧ sc.loops.length < 2 ^ 57 ∧
    sc.faces.length < 2 ^ 54 ∧ sc.shells.length < 2 ^ 56 ∧ sc.solids.length < 2 ^ 57 ∧
    loadVal m i64 (descPtr + 8#64) = some (BitVec.ofNat 64 sc.verts.length) ∧
    loadVal m i64 (descPtr + 24#64) = some (BitVec.ofNat 64 sc.ctrlPts.length) ∧
    loadVal m i64 (descPtr + 40#64) = some (BitVec.ofNat 64 sc.knots.length) ∧
    loadVal m i64 (descPtr + 56#64) = some (BitVec.ofNat 64 sc.pcurvePts.length) ∧
    loadVal m i64 (descPtr + 72#64) = some (BitVec.ofNat 64 sc.pcurves.length) ∧
    loadVal m i64 (descPtr + 88#64) = some (BitVec.ofNat 64 sc.edges.length) ∧
    loadVal m i64 (descPtr + 104#64) = some (BitVec.ofNat 64 sc.hes.length) ∧
    loadVal m i64 (descPtr + 120#64) = some (BitVec.ofNat 64 sc.loops.length) ∧
    loadVal m i64 (descPtr + 136#64) = some (BitVec.ofNat 64 sc.faces.length) ∧
    loadVal m i64 (descPtr + 152#64) = some (BitVec.ofNat 64 sc.shells.length) ∧
    loadVal m i64 (descPtr + 168#64) = some (BitVec.ofNat 64 sc.solids.length) ∧
    loadVal m i64 (descPtr + 176#64) = some (BitVec.ofNat 64 sc.flags) := by
  rcases h with ⟨hfl, hnv, hnc, hnk, hnp2, hnpc, hne, hnh, hnl, hnf, hnsh, hnsol,
    _, _, _, _, _, _, _, _, _, _, _,
    _, lnv, _, lnc, _, lnk, _, lnp2, _, lnpc, _, lne,
    _, lnh, _, lnl, _, lnf, _, lnsh, _, lnsol, lfl, _⟩
  exact ⟨hfl, hnv, hnc, hnk, hnp2, hnpc, hne, hnh, hnl, hnf, hnsh, hnsol,
    lnv, lnc, lnk, lnp2, lnpc, lne, lnh, lnl, lnf, lnsh, lnsol, lfl⟩

private theorem stepV3_sceneAt_ptr_loads {descPtr : BitVec 64} {sc : StepV3SceneModel}
    {m : Mem 64} (h : StepV3SceneAt descPtr sc m) :
    ∃ vP cP kP p2P pcP eP hP lP fP shP solP : BitVec 64,
      loadVal m i64 descPtr = some vP ∧ loadVal m i64 (descPtr + 16#64) = some cP ∧
      loadVal m i64 (descPtr + 32#64) = some kP ∧ loadVal m i64 (descPtr + 48#64) = some p2P ∧
      loadVal m i64 (descPtr + 64#64) = some pcP ∧ loadVal m i64 (descPtr + 80#64) = some eP ∧
      loadVal m i64 (descPtr + 96#64) = some hP ∧ loadVal m i64 (descPtr + 112#64) = some lP ∧
      loadVal m i64 (descPtr + 128#64) = some fP ∧ loadVal m i64 (descPtr + 144#64) = some shP ∧
      loadVal m i64 (descPtr + 160#64) = some solP ∧
      (vP ≠ 0#64 → StepV3VertArrayAt vP sc.verts m) := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    vP, cP, kP, p2P, pcP, eP, hP, lP, fP, shP, solP,
    lvP, _, lcP, _, lkP, _, lp2P, _, lpcP, _, leP, _,
    lhP, _, llP, _, lfP, _, lshP, _, lsolP, _, _, hVa, _⟩
  exact ⟨vP, cP, kP, p2P, pcP, eP, hP, lP, fP, shP, solP,
    lvP, lcP, lkP, lp2P, lpcP, leP, lhP, llP, lfP, lshP, lsolP, hVa⟩

/-! ## 2. Function `17`: `brep_stepv3_validate_counts_verts_wp` -/

public theorem brep_stepv3_validate_counts_verts_wp (Γ : Env) :
    ∀ xs m Q X, brepStepV3ValidateCountsVertsSpec xs m Q X →
      Func.wp Γ brep_stepv3_validate_counts_verts.body xs m Q X := by
  dsimp [brep_stepv3_validate_counts_verts]
  rintro ⟨descPtr, ⟨⟩⟩ m Q X ⟨sc, R, hm, hQ⟩
  obtain ⟨hfl64, hnv56, hnc56, hnk57, hnp257, hnpc56, hne53, hnh56, hnl57, hnf54, hnsh56, hnsol57,
    lnv, lnc, lnk, lnp2, lnpc, lne, lnh, lnl, lnf, lnsh, lnsol, lfl⟩ :=
    stepV3_sceneAt_count_loads (stepV3SceneAt_in_frame hm)
  have hnv64 := stepV3_lt64_of_lt56 hnv56; have hnc64 := stepV3_lt64_of_lt56 hnc56
  have hnk64 := stepV3_lt64_of_lt57 hnk57; have hnp264 := stepV3_lt64_of_lt57 hnp257
  have hnpc64 := stepV3_lt64_of_lt56 hnpc56; have hne64 := stepV3_lt64_of_lt53 hne53
  have hnh64 := stepV3_lt64_of_lt56 hnh56; have hnl64 := stepV3_lt64_of_lt57 hnl57
  have hnf64 := stepV3_lt64_of_lt54 hnf54; have hnsh64 := stepV3_lt64_of_lt56 hnsh56
  have hnsol64 := stepV3_lt64_of_lt57 hnsol57
  have hHold : StepV3HoldQ (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3CountsVertsValid sc ∧ (StepV3SceneLiveAt descPtr sc ⋆ R) m) →
      (rc = 6#64 → ¬ (StepV3CountsVertsValid sc ∧ (StepV3SceneLiveAt descPtr sc ⋆ R) m)) →
      Q (rc, PUnit.unit) m) := ⟨hQ⟩
  clear hQ; dsimp only [Func.wp, brep_stepv3_validate_counts_verts_body]
  sym =>
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 lfl
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 lnv
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 lnc
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 lnk
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 lnp2
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 lnpc
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 lne
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 lnh
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 lnl
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 lnf
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 lnsh
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 lnsol
    fsteps_nogrp
    · ftactic => exact stepV3_fail_cnt_fl hHold hfl64 (by assumption)
    · ftactic => exact stepV3_fail_cnt0 hHold hnv64 (by assumption) (·.2.1)
    · ftactic => exact stepV3_fail_cntM hHold hnv64 (by assumption) (·.2.2.1)
    · ftactic => exact stepV3_fail_cntM hHold hnc64 (by assumption) (·.2.2.2.1)
    · ftactic => exact stepV3_fail_cntM hHold hnk64 (by assumption) (·.2.2.2.2.1)
    · ftactic => exact stepV3_fail_cntM hHold hnp264 (by assumption) (·.2.2.2.2.2.1)
    · ftactic => exact stepV3_fail_cntM hHold hnpc64 (by assumption) (·.2.2.2.2.2.2.1)
    · ftactic => exact stepV3_fail_cnt0 hHold hne64 (by assumption) (·.2.2.2.2.2.2.2.1)
    · ftactic => exact stepV3_fail_cntM hHold hne64 (by assumption) (·.2.2.2.2.2.2.2.2.1)
    · ftactic => exact stepV3_fail_cnt0 hHold hnh64 (by assumption) (·.2.2.2.2.2.2.2.2.2.1)
    · ftactic => exact stepV3_fail_cntM hHold hnh64 (by assumption) (·.2.2.2.2.2.2.2.2.2.2.1)
    · ftactic => exact stepV3_fail_cnt_nh2 hHold hnh56 hne53 (by assumption)
    · ftactic => exact stepV3_fail_cnt0 hHold hnl64 (by assumption) (·.2.2.2.2.2.2.2.2.2.2.2.2.1)
    · ftactic => exact stepV3_fail_cntM hHold hnl64 (by assumption) (·.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    · ftactic =>
        exact stepV3_fail_cnt0 hHold hnf64 (by assumption) (·.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    · ftactic =>
        exact stepV3_fail_cntM hHold hnf64 (by assumption) (·.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    · ftactic =>
        exact stepV3_fail_cnt0 hHold hnsh64 (by assumption) (·.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    · ftactic =>
        exact stepV3_fail_cntM hHold hnsh64 (by assumption)
          (·.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    · ftactic =>
        exact stepV3_fail_cnt0 hHold hnsol64 (by assumption)
          (·.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    · ftactic =>
        exact stepV3_fail_cntM hHold hnsol64 (by assumption)
          (·.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    ftactic =>
      have hCnts := stepV3_counts_of_checks hfl64 hnv56 hnc56 hnk57 hnp257 hnpc56 hne53 hnh56
        hnl57 hnf54 hnsh56 hnsol57 (by assumption) (by assumption) (by assumption) (by assumption)
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
        (by assumption)
      clear hfl64 hnv56 hnc56 hnk57 hnp257 hnpc56 hne53 hnh56 hnl57 hnf54 hnsh56 hnsol57
        lnv lnc lnk lnp2 lnpc lne lnh lnl lnf lnsh lnsol lfl hne64 hnh64 hnl64 hnf64 hnsh64 hnsol64
      obtain ⟨vP, cP, kP, p2P, pcP, eP, hP, lP, fP, shP, solP,
        lvP, lcP, lkP, lp2P, lpcP, leP, lhP, llP, lfP, lshP, lsolP, hVa⟩ :=
        stepV3_sceneAt_ptr_loads (stepV3SceneAt_in_frame hm)
      sym =>
        ftactic => apply stepV3_wp_load64 lvP
        fsteps_nogrp
        · ftactic =>
            exact stepV3_fail_ptr_eq0 (off := 0#64) hHold (by simpa using lvP) (by assumption)
              (fun h => (stepV3_ptrs_ok_loads h).1)
        ftactic => have hvNe : vP ≠ 0#64 := (by assumption); apply stepV3_wp_load64 leP
        fsteps_nogrp
        · ftactic =>
            exact stepV3_fail_ptr_eq0 (off := 80#64) hHold leP (by assumption)
              (fun h => (stepV3_ptrs_ok_loads h).2.2.2.2.2.1)
        ftactic => have heNe : eP ≠ 0#64 := (by assumption); apply stepV3_wp_load64 lhP
        fsteps_nogrp
        · ftactic =>
            exact stepV3_fail_ptr_eq0 (off := 96#64) hHold lhP (by assumption)
              (fun h => (stepV3_ptrs_ok_loads h).2.2.2.2.2.2.1)
        ftactic => have hhNe : hP ≠ 0#64 := (by assumption); apply stepV3_wp_load64 llP
        fsteps_nogrp
        · ftactic =>
            exact stepV3_fail_ptr_eq0 (off := 112#64) hHold llP (by assumption)
              (fun h => (stepV3_ptrs_ok_loads h).2.2.2.2.2.2.2.1)
        ftactic => have hlNe : lP ≠ 0#64 := (by assumption); apply stepV3_wp_load64 lfP
        fsteps_nogrp
        · ftactic =>
            exact stepV3_fail_ptr_eq0 (off := 128#64) hHold lfP (by assumption)
              (fun h => (stepV3_ptrs_ok_loads h).2.2.2.2.2.2.2.2.1)
        ftactic => have hfNe : fP ≠ 0#64 := (by assumption); apply stepV3_wp_load64 lshP
        fsteps_nogrp
        · ftactic =>
            exact stepV3_fail_ptr_eq0 (off := 144#64) hHold lshP (by assumption)
              (fun h => (stepV3_ptrs_ok_loads h).2.2.2.2.2.2.2.2.2.1)
        ftactic => have hshNe : shP ≠ 0#64 := (by assumption); apply stepV3_wp_load64 lsolP
        fsteps_nogrp
        · ftactic =>
            exact stepV3_fail_ptr_eq0 (off := 160#64) hHold lsolP (by assumption)
              (fun h => (stepV3_ptrs_ok_loads h).2.2.2.2.2.2.2.2.2.2)
        ftactic =>
          have hsolNe : solP ≠ 0#64 := (by assumption)
          refine wp_join_state0 (fun (_ : Unit) ml =>
            ml = m ∧ (sc.ctrlPts.length > 0 → cP ≠ 0#64)) ?_ ?_
          · intro _ _ ml ⟨hml, hcNe⟩; cases hml
            refine wp_join_state0 (fun (_ : Unit) ml =>
              ml = m ∧ (sc.knots.length > 0 → kP ≠ 0#64)) ?_ ?_
            · intro _ _ ml ⟨hml, hkNe⟩; cases hml
              refine wp_join_state0 (fun (_ : Unit) ml =>
                ml = m ∧ (sc.pcurvePts.length > 0 → p2P ≠ 0#64)) ?_ ?_
              · intro _ _ ml ⟨hml, hp2Ne⟩; cases hml
                refine wp_join_state0 (fun (_ : Unit) ml =>
                  ml = m ∧ (sc.pcurves.length > 0 → pcP ≠ 0#64)) ?_ ?_
                · intro _ _ ml ⟨hml, hpcNe⟩; cases hml
                  have hLive := stepV3_sceneAt_to_live_sep hm lvP hvNe lcP hcNe lkP hkNe
                    lp2P hp2Ne lpcP hpcNe leP heNe lhP hhNe llP hlNe lfP hfNe lshP hshNe
                    lsolP hsolNe
                  have hVa' := hVa hvNe
                  apply stepV3_wp_load64 lvP; sym => fsteps_nogrp; ftactic =>
                  floop_inv
                    (inv := fun (i, ()) ml => ml = m ∧ i.toNat ≤ sc.verts.length ∧
                      ∀ (j : Nat) (hj : j < sc.verts.length), j < i.toNat →
                        (sc.verts[j]'hj).geomVertId = j)
                    (μ := fun (i, ()) => sc.verts.length - i.toNat)
                  · fjump; exact ⟨rfl, Nat.zero_le _, fun _ _ hj => absurd hj stepV3_not_lt_bv0⟩
                  · rename_i ihV hiLe hVPrev
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hiLt := stepV3_bv_lt_ofNat (by assumption) hnv64
                          have hV := hVa'.2 i.toNat hiLt; rw [← stepV3_bv64_mul_eq vP i 32] at hV
                          rcases hV with ⟨hVid64, lVid, _⟩
                          have hi1 := stepV3_bv64_succ_lt hnv64 hiLt
                          apply stepV3_wp_load64 lVid
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                exact stepV3_fail_cv hHold fun ⟨hCV, _⟩ => by
                                  have hne : BitVec.ofNat 64
                                      (sc.verts[i.toNat]'hiLt).geomVertId ≠ i := by assumption
                                  apply hne; apply BitVec.eq_of_toNat_eq
                                  rw [stepV3_bv64_ofNat_toNat hVid64]; exact hCV.2 i.toNat hiLt
                            · ftactic =>
                                change sc.verts.length - (i + 1).toNat < sc.verts.length - i.toNat
                                rw [hi1]; exact stepV3_meas_step hiLt
                            · ftactic =>
                                have hOk : (sc.verts[i.toNat]'hiLt).geomVertId = i.toNat := by
                                  have h1 := congrArg BitVec.toNat
                                    (by assumption : BitVec.ofNat 64
                                      (sc.verts[i.toNat]'hiLt).geomVertId = i)
                                  rwa [stepV3_bv64_ofNat_toNat hVid64] at h1
                                refine ⟨rfl, by rw [hi1]; exact hiLt, fun j hj hji => ?_⟩
                                rw [hi1] at hji
                                by_cases heq : j = i.toNat
                                · subst heq; exact hOk
                                · exact hVPrev j hj (stepV3_lt_of_succ_ne hji heq)
                      · ftactic =>
                          have hiEnd := stepV3_bv_eq_of_not_lt hiLe (by assumption) hnv64
                          exact hHold.val 1#64 (Or.inl rfl)
                            (fun _ => ⟨⟨hCnts, fun j hj => hVPrev j hj (hiEnd ▸ hj)⟩, hLive⟩)
                            (fun h => absurd h (by decide))
                · intro _ hJpc
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hPos := stepV3_bv64_pos_of_gt0 (by assumption) hnpc64
                        apply stepV3_wp_load64 lpcP
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              exact stepV3_fail_ptr_eq0 (off := 64#64) hHold lpcP (by assumption)
                                (fun h => (stepV3_ptrs_ok_loads h).2.2.2.2.1 hPos)
                          ftactic => exact hJpc () m ⟨rfl, fun _ => by assumption⟩
                    · ftactic =>
                        have h0 := stepV3_bv64_zero_of_not_gt0 (by assumption) hnpc64
                        exact hJpc () m ⟨rfl, fun h => absurd (h0 ▸ h) (Nat.lt_irrefl 0)⟩
              · intro _ hJp2
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hPos := stepV3_bv64_pos_of_gt0 (by assumption) hnp264
                      apply stepV3_wp_load64 lp2P
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            exact stepV3_fail_ptr_eq0 (off := 48#64) hHold lp2P (by assumption)
                              (fun h => (stepV3_ptrs_ok_loads h).2.2.2.1 hPos)
                        ftactic => exact hJp2 () m ⟨rfl, fun _ => by assumption⟩
                  · ftactic =>
                      have h0 := stepV3_bv64_zero_of_not_gt0 (by assumption) hnp264
                      exact hJp2 () m ⟨rfl, fun h => absurd (h0 ▸ h) (Nat.lt_irrefl 0)⟩
            · intro _ hJk
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hPos := stepV3_bv64_pos_of_gt0 (by assumption) hnk64
                    apply stepV3_wp_load64 lkP
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact stepV3_fail_ptr_eq0 (off := 32#64) hHold lkP (by assumption)
                            (fun h => (stepV3_ptrs_ok_loads h).2.2.1 hPos)
                      ftactic => exact hJk () m ⟨rfl, fun _ => by assumption⟩
                · ftactic =>
                    have h0 := stepV3_bv64_zero_of_not_gt0 (by assumption) hnk64
                    exact hJk () m ⟨rfl, fun h => absurd (h0 ▸ h) (Nat.lt_irrefl 0)⟩
          · intro _ hJc
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hPos := stepV3_bv64_pos_of_gt0 (by assumption) hnc64
                  apply stepV3_wp_load64 lcP
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        exact stepV3_fail_ptr_eq0 (off := 16#64) hHold lcP (by assumption)
                          (fun h => (stepV3_ptrs_ok_loads h).2.1 hPos)
                    ftactic => exact hJc () m ⟨rfl, fun _ => by assumption⟩
              · ftactic =>
                  have h0 := stepV3_bv64_zero_of_not_gt0 (by assumption) hnc64
                  exact hJc () m ⟨rfl, fun h => absurd (h0 ▸ h) (Nat.lt_irrefl 0)⟩

/-! ## 3. Function `18`: `brep_stepv3_validate_edges_pcurves_wp` -/

private theorem stepV3_scene_ep_fields {descPtr : BitVec 64} {sc : StepV3SceneModel} {m : Mem 64}
    (hLive : StepV3SceneLiveAt descPtr sc m) :
    ∃ pcP eP : BitVec 64,
      loadVal m i64 (descPtr + 8#64) = some (BitVec.ofNat 64 sc.verts.length) ∧
      loadVal m i64 (descPtr + 64#64) = some pcP ∧
      loadVal m i64 (descPtr + 72#64) = some (BitVec.ofNat 64 sc.pcurves.length) ∧
      loadVal m i64 (descPtr + 80#64) = some eP ∧
      loadVal m i64 (descPtr + 88#64) = some (BitVec.ofNat 64 sc.edges.length) ∧
      loadVal m i64 (descPtr + 104#64) = some (BitVec.ofNat 64 sc.hes.length) ∧
      loadVal m i64 (descPtr + 136#64) = some (BitVec.ofNat 64 sc.faces.length) ∧
      StepV3EdgeArrayAt eP sc.edges m ∧
      (0 < sc.pcurves.length → StepV3PcurveArrayAt pcP sc.pcurves m) := by
  rcases hLive with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, pcP, eP, _, _, _, _, _,
    _, lnv, _, _, _, _, _, _, lpcP, lnpc, leP, lne, _, lnh, _, _, _, lnf, _, _, _, _, _,
    _, _, _, _, hPca, hEa, _, _, _, _, _⟩,
    ⟨_, _, _, _, pcP', eP', _, _, _, _, _,
    _, _, _, _, _, _, _, _, lpc', hpcNe, le', heNe, _, _, _, _, _, _, _, _, _, _⟩⟩
  have heEq : eP = eP' := Option.some.inj (leP.symm.trans le')
  have hpcEq : pcP = pcP' := Option.some.inj (lpcP.symm.trans lpc')
  exact ⟨pcP, eP, lnv, lpcP, lnpc, leP, lne, lnh, lnf,
    hEa (heEq ▸ heNe), fun h => hPca (hpcEq ▸ hpcNe h)⟩

private theorem stepV3_fail_ve {sc : StepV3SceneModel} {m : Mem 64} {Q : Cont [i64]}
    (hHold : StepV3HoldQ (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3VertsEdgesValid sc) → (rc = 6#64 → ¬ StepV3VertsEdgesValid sc) →
      Q (rc, PUnit.unit) m)) (hNot : ¬ StepV3VertsEdgesValid sc) : Q (6#64, PUnit.unit) m :=
  hHold.val 6#64 (Or.inr rfl) (fun h => absurd h (by decide)) (fun _ => hNot)

private theorem stepV3_fail_ve_ge {sc : StepV3SceneModel} {m : Mem 64} {Q : Cont [i64]} {x n : Nat}
    (hHold : StepV3HoldQ (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3VertsEdgesValid sc) → (rc = 6#64 → ¬ StepV3VertsEdgesValid sc) →
      Q (rc, PUnit.unit) m))
    (h : n % 2 ^ 64 ≤ x % 2 ^ 32 % 2 ^ 64) (hx : x < 2 ^ 32) (hn : n < 2 ^ 64)
    (hReq : StepV3VertsEdgesValid sc → x < n) : Q (6#64, PUnit.unit) m :=
  stepV3_fail_ve hHold fun hVE => by have := hReq hVE; omega

private theorem stepV3_fail_ve_u64_0 {sc : StepV3SceneModel} {m : Mem 64} {Q : Cont [i64]}
    {x : Nat} (hHold : StepV3HoldQ (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3VertsEdgesValid sc) → (rc = 6#64 → ¬ StepV3VertsEdgesValid sc) →
      Q (rc, PUnit.unit) m))
    (hx : x < 2 ^ 64) (h0 : BitVec.ofNat 64 x = 0#64)
    (hReq : StepV3VertsEdgesValid sc → 0 < x) : Q (6#64, PUnit.unit) m :=
  stepV3_fail_ve hHold fun hVE => Nat.lt_irrefl 0 (stepV3_bv64_eq_zero_nat hx h0 ▸ hReq hVE)

private theorem stepV3_edge_disj_line {sc : StepV3SceneModel} {e : Nat} {ed : StepV3EdgeModel}
    (hG : StepV3EdgeGeomValid sc e ed) (hc : ed.curveKind = stepV3CurveLine) :
    ed.vStart ≠ ed.vEnd ∧ 0 < ed.param0S ∧
      (ed.frame.ax.xS ≠ 0 ∨ ed.frame.ax.yS ≠ 0 ∨ ed.frame.ax.zS ≠ 0) := by
  rcases hG.2.2.2.2.2.2.2.2 with ⟨_, h⟩ | ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩
  · exact h
  all_goals simp [hc, stepV3CurveLine, stepV3CurveCircle, stepV3CurveEllipse,
    stepV3CurveBSpline, stepV3CurveRatBSpline] at k

private theorem stepV3_edge_disj_circle {sc : StepV3SceneModel} {e : Nat} {ed : StepV3EdgeModel}
    (hG : StepV3EdgeGeomValid sc e ed) (hc : ed.curveKind = stepV3CurveCircle) :
    StepV3FrameValid ed.frame ∧ 0 < ed.param0S := by
  rcases hG.2.2.2.2.2.2.2.2 with ⟨k, _⟩ | ⟨_, h⟩ | ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩
  · simp [hc, stepV3CurveLine, stepV3CurveCircle] at k
  · exact h
  all_goals simp [hc, stepV3CurveCircle, stepV3CurveEllipse,
    stepV3CurveBSpline, stepV3CurveRatBSpline] at k

private theorem stepV3_edge_disj_ellipse {sc : StepV3SceneModel} {e : Nat} {ed : StepV3EdgeModel}
    (hG : StepV3EdgeGeomValid sc e ed) (hc : ed.curveKind = stepV3CurveEllipse) :
    StepV3FrameValid ed.frame ∧ 0 < ed.param1S ∧ ed.param1S ≤ ed.param0S := by
  rcases hG.2.2.2.2.2.2.2.2 with ⟨k, _⟩ | ⟨k, _⟩ | ⟨_, h⟩ | ⟨k, _⟩ | ⟨k, _⟩
  · simp [hc, stepV3CurveLine, stepV3CurveEllipse] at k
  · simp [hc, stepV3CurveCircle, stepV3CurveEllipse] at k
  · exact h
  all_goals simp [hc, stepV3CurveEllipse, stepV3CurveBSpline, stepV3CurveRatBSpline] at k

private theorem stepV3_edge_disj_bspline {sc : StepV3SceneModel} {e : Nat} {ed : StepV3EdgeModel}
    (hG : StepV3EdgeGeomValid sc e ed)
    (hc : ed.curveKind = stepV3CurveBSpline ∨ ed.curveKind = stepV3CurveRatBSpline) :
    StepV3BSplineParamsValid sc.ctrlPts.length sc.knots sc.ctrlPts
      (ed.curveKind == stepV3CurveRatBSpline)
      ed.bsDeg ed.bsCtrlSt ed.bsCtrlCnt ed.bsKnotSt ed.bsKnotCnt := by
  rcases hc with h4 | h5
  · rcases hG.2.2.2.2.2.2.2.2 with ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩ | ⟨_, h⟩ | ⟨k, _⟩
    · simp [h4, stepV3CurveLine, stepV3CurveBSpline] at k
    · simp [h4, stepV3CurveCircle, stepV3CurveBSpline] at k
    · simp [h4, stepV3CurveEllipse, stepV3CurveBSpline] at k
    · simpa [h4, stepV3CurveBSpline, stepV3CurveRatBSpline] using h
    · simp [h4, stepV3CurveBSpline, stepV3CurveRatBSpline] at k
  · rcases hG.2.2.2.2.2.2.2.2 with ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩ | ⟨_, h⟩
    · simp [h5, stepV3CurveLine, stepV3CurveRatBSpline] at k
    · simp [h5, stepV3CurveCircle, stepV3CurveRatBSpline] at k
    · simp [h5, stepV3CurveEllipse, stepV3CurveRatBSpline] at k
    · simp [h5, stepV3CurveBSpline, stepV3CurveRatBSpline] at k
    · simpa [h5, stepV3CurveRatBSpline] using h

private theorem stepV3_edge_disj_none {sc : StepV3SceneModel} {e : Nat} {ed : StepV3EdgeModel}
    (hG : StepV3EdgeGeomValid sc e ed) (hCk32 : ed.curveKind < 2 ^ 32)
    (h1 : BitVec.zeroExtend 64 (BitVec.ofNat 32 ed.curveKind) ≠ 1)
    (h2 : BitVec.zeroExtend 64 (BitVec.ofNat 32 ed.curveKind) ≠ 2)
    (h3 : BitVec.zeroExtend 64 (BitVec.ofNat 32 ed.curveKind) ≠ 3)
    (h4 : BitVec.zeroExtend 64 (BitVec.ofNat 32 ed.curveKind) ≠ 4)
    (h5 : BitVec.zeroExtend 64 (BitVec.ofNat 32 ed.curveKind) ≠ 5) : False := by
  rcases hG.2.2.2.2.2.2.2.2 with ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩
  · exact h1 ((stepV3_zext_eq_iff hCk32).mpr (by simpa [stepV3CurveLine] using k))
  · exact h2 ((stepV3_zext_eq_iff hCk32).mpr (by simpa [stepV3CurveCircle] using k))
  · exact h3 ((stepV3_zext_eq_iff hCk32).mpr (by simpa [stepV3CurveEllipse] using k))
  · exact h4 ((stepV3_zext_eq_iff hCk32).mpr (by simpa [stepV3CurveBSpline] using k))
  · exact h5 ((stepV3_zext_eq_iff hCk32).mpr (by simpa [stepV3CurveRatBSpline] using k))

private theorem stepV3_edge_ax_loads {p : BitVec 64} {fr : StepV3FrameModel} {m : Mem 64}
    (h : StepV3FrameAt (p + 56#64) fr m) :
    stepV3InI64 fr.ax.xS ∧ stepV3InI64 fr.ax.yS ∧ stepV3InI64 fr.ax.zS ∧
    loadVal m i64 (p + 80#64) = some (BitVec.ofInt 64 fr.ax.xS) ∧
    loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 fr.ax.yS) ∧
    loadVal m i64 (p + 96#64) = some (BitVec.ofInt 64 fr.ax.zS) := by
  rcases h with ⟨_, ⟨hx, hy, hz, lx, ly, lz⟩, _⟩
  rw [BitVec.add_assoc p 56#64 24#64] at lx
  rw [BitVec.add_assoc (p + 56#64) 24#64 8#64, BitVec.add_assoc p 56#64 (24#64 + 8#64)] at ly
  rw [BitVec.add_assoc (p + 56#64) 24#64 16#64, BitVec.add_assoc p 56#64 (24#64 + 16#64)] at lz
  exact ⟨hx, hy, hz, lx, ly, lz⟩

private theorem stepV3_bsp_edge_ok {sc : StepV3SceneModel} {e : Nat} (he : e < sc.edges.length)
    (h : if (0#64 : BitVec 64).toNat = 0 then
        let ed := sc.edges.getD e default
        StepV3BSplineParamsValid sc.ctrlPts.length sc.knots sc.ctrlPts
          (ed.curveKind == stepV3CurveRatBSpline)
          ed.bsDeg ed.bsCtrlSt ed.bsCtrlCnt ed.bsKnotSt ed.bsKnotCnt
      else
        let pc := sc.pcurves.getD e default
        StepV3BSplineParamsValid sc.pcurvePts.length sc.knots sc.ctrlPts false
          pc.deg pc.ptStart pc.ptCnt pc.knotStart pc.knotCnt) :
    let ed := sc.edges[e]'he
    StepV3BSplineParamsValid sc.ctrlPts.length sc.knots sc.ctrlPts
      (ed.curveKind == stepV3CurveRatBSpline)
      ed.bsDeg ed.bsCtrlSt ed.bsCtrlCnt ed.bsKnotSt ed.bsKnotCnt := by
  simpa only [show (0#64 : BitVec 64).toNat = 0 from rfl, ↓reduceIte,
    stepV3GetD_eq_getElem sc.edges e he] using h

private theorem stepV3_bsp_edge_fail {sc : StepV3SceneModel} {e : Nat} (he : e < sc.edges.length)
    (h : ¬ (if (0#64 : BitVec 64).toNat = 0 then
        let ed := sc.edges.getD e default
        StepV3BSplineParamsValid sc.ctrlPts.length sc.knots sc.ctrlPts
          (ed.curveKind == stepV3CurveRatBSpline)
          ed.bsDeg ed.bsCtrlSt ed.bsCtrlCnt ed.bsKnotSt ed.bsKnotCnt
      else
        let pc := sc.pcurves.getD e default
        StepV3BSplineParamsValid sc.pcurvePts.length sc.knots sc.ctrlPts false
          pc.deg pc.ptStart pc.ptCnt pc.knotStart pc.knotCnt)) :
    let ed := sc.edges[e]'he
    ¬ StepV3BSplineParamsValid sc.ctrlPts.length sc.knots sc.ctrlPts
      (ed.curveKind == stepV3CurveRatBSpline)
      ed.bsDeg ed.bsCtrlSt ed.bsCtrlCnt ed.bsKnotSt ed.bsKnotCnt := by
  simpa only [show (0#64 : BitVec 64).toNat = 0 from rfl, ↓reduceIte,
    stepV3GetD_eq_getElem sc.edges e he] using h

private theorem stepV3_bsp_pc_ok {sc : StepV3SceneModel} {p : Nat} (hp : p < sc.pcurves.length)
    (h : if (1#64 : BitVec 64).toNat = 0 then
        let ed := sc.edges.getD p default
        StepV3BSplineParamsValid sc.ctrlPts.length sc.knots sc.ctrlPts
          (ed.curveKind == stepV3CurveRatBSpline)
          ed.bsDeg ed.bsCtrlSt ed.bsCtrlCnt ed.bsKnotSt ed.bsKnotCnt
      else
        let pc := sc.pcurves.getD p default
        StepV3BSplineParamsValid sc.pcurvePts.length sc.knots sc.ctrlPts false
          pc.deg pc.ptStart pc.ptCnt pc.knotStart pc.knotCnt) :
    let pc := sc.pcurves[p]'hp
    StepV3BSplineParamsValid sc.pcurvePts.length sc.knots sc.ctrlPts false
      pc.deg pc.ptStart pc.ptCnt pc.knotStart pc.knotCnt := by
  simpa only [show (1#64 : BitVec 64).toNat = 1 from rfl, show ¬ (1 = 0) by decide, ↓reduceIte,
    stepV3GetD_eq_getElem sc.pcurves p hp] using h

private theorem stepV3_bsp_pc_fail {sc : StepV3SceneModel} {p : Nat} (hp : p < sc.pcurves.length)
    (h : ¬ (if (1#64 : BitVec 64).toNat = 0 then
        let ed := sc.edges.getD p default
        StepV3BSplineParamsValid sc.ctrlPts.length sc.knots sc.ctrlPts
          (ed.curveKind == stepV3CurveRatBSpline)
          ed.bsDeg ed.bsCtrlSt ed.bsCtrlCnt ed.bsKnotSt ed.bsKnotCnt
      else
        let pc := sc.pcurves.getD p default
        StepV3BSplineParamsValid sc.pcurvePts.length sc.knots sc.ctrlPts false
          pc.deg pc.ptStart pc.ptCnt pc.knotStart pc.knotCnt)) :
    let pc := sc.pcurves[p]'hp
    ¬ StepV3BSplineParamsValid sc.pcurvePts.length sc.knots sc.ctrlPts false
      pc.deg pc.ptStart pc.ptCnt pc.knotStart pc.knotCnt := by
  simpa only [show (1#64 : BitVec 64).toNat = 1 from rfl, show ¬ (1 = 0) by decide, ↓reduceIte,
    stepV3GetD_eq_getElem sc.pcurves p hp] using h

private theorem stepV3_bsp_eq_false {sc : StepV3SceneModel} {ed : StepV3EdgeModel}
    (h4 : ed.curveKind = stepV3CurveBSpline)
    (h : StepV3BSplineParamsValid sc.ctrlPts.length sc.knots sc.ctrlPts
      (ed.curveKind == stepV3CurveRatBSpline)
      ed.bsDeg ed.bsCtrlSt ed.bsCtrlCnt ed.bsKnotSt ed.bsKnotCnt) :
    StepV3BSplineParamsValid sc.ctrlPts.length sc.knots sc.ctrlPts false
      ed.bsDeg ed.bsCtrlSt ed.bsCtrlCnt ed.bsKnotSt ed.bsKnotCnt := by
  rwa [h4] at h

private theorem stepV3_bsp_eq_true {sc : StepV3SceneModel} {ed : StepV3EdgeModel}
    (h5 : ed.curveKind = stepV3CurveRatBSpline)
    (h : StepV3BSplineParamsValid sc.ctrlPts.length sc.knots sc.ctrlPts
      (ed.curveKind == stepV3CurveRatBSpline)
      ed.bsDeg ed.bsCtrlSt ed.bsCtrlCnt ed.bsKnotSt ed.bsKnotCnt) :
    StepV3BSplineParamsValid sc.ctrlPts.length sc.knots sc.ctrlPts true
      ed.bsDeg ed.bsCtrlSt ed.bsCtrlCnt ed.bsKnotSt ed.bsKnotCnt := by
  rwa [h5] at h

public theorem brep_stepv3_validate_edges_pcurves_wp (Γ : Env)
    (hAx2 : Γ.Has "brep_stepv3_check_ax2" brepStepV3CheckAx2Spec)
    (hBsp : Γ.Has "brep_stepv3_validate_bspline" brepStepV3ValidateBSplineSpec) :
    ∀ xs m Q X, brepStepV3ValidateEdgesPcurvesSpec xs m Q X →
      Func.wp Γ brep_stepv3_validate_edges_pcurves.body xs m Q X := by
  dsimp [brep_stepv3_validate_edges_pcurves]
  rintro ⟨descPtr, ⟨⟩⟩ m Q X ⟨sc, R, hCV, hm, hQ⟩
  obtain ⟨pcP, eP, lnv, lpcP, lnpc, leP, lne, lnh, lnf, hEa, hPcaOf⟩ :=
    stepV3_scene_ep_fields (stepV3SceneLiveAt_in_frame hm)
  have hCnts := hCV.1
  have hnv64 := stepV3_lt64_of_le_max hCnts.2.2.1
  have hnpc64 := stepV3_lt64_of_le_max hCnts.2.2.2.2.2.2.1
  have hne64 := stepV3_lt64_of_le_max hCnts.2.2.2.2.2.2.2.2.1
  have hnh64 := stepV3_lt64_of_le_max hCnts.2.2.2.2.2.2.2.2.2.2.1
  have hnf64 := stepV3_lt64_of_le_max hCnts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hHold : StepV3HoldQ (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3VertsEdgesValid sc) → (rc = 6#64 → ¬ StepV3VertsEdgesValid sc) →
      Q (rc, PUnit.unit) m) := ⟨hQ⟩
  clear hQ; dsimp only [Func.wp, brep_stepv3_validate_edges_pcurves_body]
  sym =>
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 lnv
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 lnpc
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 lne
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 lnh
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 lnf
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 leP
    fsteps_nogrp
    ftactic =>
      clear lnv lnpc lne lnh lnf leP
      floop_inv
        (inv := fun (e, ()) ml => ml = m ∧ e.toNat ≤ sc.edges.length ∧
          ∀ (j : Nat) (hj : j < sc.edges.length), j < e.toNat →
            StepV3EdgeGeomValid sc j (sc.edges[j]'hj))
        (μ := fun (e, ()) => sc.edges.length - e.toNat)
      · fjump; exact ⟨rfl, Nat.zero_le _, fun _ _ hj => absurd hj stepV3_not_lt_bv0⟩
      · rename_i ihE heLe hEPrev
        sym =>
         fsteps_nogrp
         · ftactic =>
          have heLt := stepV3_bv_lt_ofNat (by assumption) hne64
          have hE := hEa.2 e.toNat heLt; rw [← stepV3_bv64_mul_eq eP e 144] at hE
          rcases hE with ⟨hEid32, hCk32, hVs32, hVe32, hHp32, hHn32, _, _, _, _, _,
            hPcs32, hPcc32, hP064, hP164, lEid, lCk, lVs, lVe, lHp, lHn,
            _, _, _, _, _, lPcs, lPcc, hFrE, lP0, lP1⟩
          let ed := sc.edges[e.toNat]'heLt
          sym =>
            ftactic => apply stepV3_wp_load32 lEid
            fsteps_nogrp
            ftactic => apply stepV3_wp_load32 lCk
            fsteps_nogrp
            ftactic => apply stepV3_wp_load32 lVs
            fsteps_nogrp
            ftactic => apply stepV3_wp_load32 lVe
            fsteps_nogrp
            ftactic => apply stepV3_wp_load32 lHp
            fsteps_nogrp
            ftactic => apply stepV3_wp_load32 lHn
            fsteps_nogrp
            ftactic => apply stepV3_wp_load32 lPcs
            fsteps_nogrp
            ftactic => apply stepV3_wp_load32 lPcc
            fsteps_nogrp
            · ftactic =>
              exact stepV3_fail_ve hHold fun hVE =>
                (by assumption : BitVec.zeroExtend 64 (BitVec.ofNat 32 ed.geomEdgeId) ≠ e)
                  ((stepV3_zext_eq_iff hEid32).mpr (hVE.2.2.1 e.toNat heLt).1)
            · ftactic =>
              exact stepV3_fail_ve_ge hHold (by assumption) hVs32 hnv64
                (fun h => (h.2.2.1 e.toNat heLt).2.1)
            · ftactic =>
              exact stepV3_fail_ve_ge hHold (by assumption) hVe32 hnv64
                (fun h => (h.2.2.1 e.toNat heLt).2.2.1)
            · ftactic =>
              exact stepV3_fail_ve_ge hHold (by assumption) hHp32 hnh64
                (fun h => (h.2.2.1 e.toNat heLt).2.2.2.1)
            · ftactic =>
              exact stepV3_fail_ve_ge hHold (by assumption) hHn32 hnh64
                (fun h => (h.2.2.1 e.toNat heLt).2.2.2.2.1)
            · ftactic =>
              exact stepV3_fail_ve hHold fun hVE =>
                (hVE.2.2.1 e.toNat heLt).2.2.2.2.2.1
                  ((stepV3_zext_eq_zext_iff hHp32 hHn32).mp (by assumption))
            · ftactic =>
              exact stepV3_fail_ve hHold fun hVE =>
                Nat.not_le_of_gt (stepV3_zext_gt_const (c := 2#64) (by assumption) hPcc32)
                  (hVE.2.2.1 e.toNat heLt).2.2.2.2.2.2.1
            ftactic =>
              have hEidOk := (stepV3_zext_eq_iff hEid32).mp (by assumption)
              have hVsOk : ed.vStart < sc.verts.length :=
                stepV3_zext_lt_ofNat (by assumption) hVs32 hnv64
              have hVeOk : ed.vEnd < sc.verts.length :=
                stepV3_zext_lt_ofNat (by assumption) hVe32 hnv64
              have hHpOk : ed.hePos < sc.hes.length :=
                stepV3_zext_lt_ofNat (by assumption) hHp32 hnh64
              have hHnOk : ed.heNeg < sc.hes.length :=
                stepV3_zext_lt_ofNat (by assumption) hHn32 hnh64
              have hHpNe : ed.hePos ≠ ed.heNeg := fun h =>
                (by assumption : BitVec.zeroExtend 64 (BitVec.ofNat 32 ed.hePos) ≠
                  BitVec.zeroExtend 64 (BitVec.ofNat 32 ed.heNeg))
                  ((stepV3_zext_eq_zext_iff hHp32 hHn32).mpr h)
              have hPccOk : ed.pcCnt ≤ 2 := stepV3_zext_le_const (c := 2#64) (by assumption) hPcc32
              clear lEid lCk lVs lVe lHp lHn lPcs lPcc hEid32 hHp32 hHn32
              refine wp_join_state0 (fun (_ : Unit) ml => ml = m ∧
                (ed.pcCnt > 0 → ed.pcStart + ed.pcCnt ≤ sc.pcurves.length)) ?_ ?_
              · intro _ _ ml ⟨hml, hPcRng⟩; cases hml; clear hPcs32 hPcc32
                refine wp_join_state0 (fun (_ : Unit) ml => ml = m ∧
                  StepV3EdgeGeomValid sc e.toNat ed) ?_ ?_
                · intro _ _ ml ⟨hml, hEdValid⟩; cases hml
                  clear hFrE lP0 lP1 hP064 hP164 hCk32 hVs32 hVe32
                    hEidOk hVsOk hVeOk hHpOk hHnOk hHpNe hPccOk hPcRng
                  have he1 := stepV3_bv64_succ_lt hne64 heLt
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        change sc.edges.length - (e + 1).toNat < sc.edges.length - e.toNat
                        rw [he1]; exact stepV3_meas_step heLt
                    · ftactic =>
                        refine ⟨rfl, by rw [he1]; exact heLt, fun j hj hje => ?_⟩; rw [he1] at hje
                        by_cases heq : j = e.toNat
                        · subst heq; exact hEdValid
                        · exact hEPrev j hj (stepV3_lt_of_succ_ne hje heq)
                · intro _ hJEd
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hCk1 : ed.curveKind = stepV3CurveLine :=
                          (stepV3_zext_eq_iff hCk32 (c := 1#64)).mp (by assumption)
                        exact stepV3_fail_ve hHold fun hVE =>
                          (stepV3_edge_disj_line (hVE.2.2.1 e.toNat heLt) hCk1).1
                            ((stepV3_zext_eq_zext_iff hVs32 hVe32).mp (by assumption))
                    · ftactic =>
                        have hCk1 : ed.curveKind = stepV3CurveLine :=
                          (stepV3_zext_eq_iff hCk32 (c := 1#64)).mp (by assumption)
                        have hVsNe : ed.vStart ≠ ed.vEnd := fun h =>
                          (by assumption : BitVec.zeroExtend 64 (BitVec.ofNat 32 ed.vStart) ≠
                            BitVec.zeroExtend 64 (BitVec.ofNat 32 ed.vEnd))
                            ((stepV3_zext_eq_zext_iff hVs32 hVe32).mpr h)
                        apply stepV3_wp_load64 lP0
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                            exact stepV3_fail_ve_u64_0 hHold hP064 (by assumption)
                              (fun h => (stepV3_edge_disj_line (h.2.2.1 e.toNat heLt) hCk1).2.1)
                          ftactic =>
                            have hP0Pos := stepV3_bv64_ne_zero_pos hP064 (by assumption)
                            obtain ⟨haxX, haxY, haxZ, laxX, laxY, laxZ⟩ := stepV3_edge_ax_loads hFrE
                            sym =>
                              ftactic => apply stepV3_wp_load64 laxX
                              fsteps_nogrp
                              · ftactic => apply stepV3_wp_load64 laxY
                                fsteps_nogrp
                                · ftactic => apply stepV3_wp_load64 laxZ
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact stepV3_fail_ve hHold fun hVE => by
                                        have hnz := (stepV3_edge_disj_line
                                          (hVE.2.2.1 e.toNat heLt) hCk1).2.2
                                        have hx0 := stepV3_bv64_ofInt_eq_zero haxX (by assumption)
                                        have hy0 := stepV3_bv64_ofInt_eq_zero haxY (by assumption)
                                        have hz0 := stepV3_bv64_ofInt_eq_zero haxZ (by assumption)
                                        rcases hnz with h | h | h
                                        · exact h hx0
                                        · exact h hy0
                                        · exact h hz0
                                  · ftactic =>
                                      exact hJEd () m ⟨rfl, hEidOk, hVsOk, hVeOk, hHpOk,
                                        hHnOk, hHpNe, hPccOk, hPcRng, Or.inl ⟨hCk1, hVsNe,
                                          hP0Pos, Or.inr (Or.inr fun h0 =>
                                            (by assumption :
                                              BitVec.ofInt 64 ed.frame.ax.zS ≠ 0#64)
                                              (by rw [h0]; rfl))⟩⟩
                                · ftactic =>
                                    exact hJEd () m ⟨rfl, hEidOk, hVsOk, hVeOk, hHpOk, hHnOk,
                                      hHpNe, hPccOk, hPcRng, Or.inl ⟨hCk1, hVsNe, hP0Pos,
                                        Or.inr (Or.inl fun h0 =>
                                          (by assumption :
                                            BitVec.ofInt 64 ed.frame.ax.yS ≠ 0#64)
                                            (by rw [h0]; rfl))⟩⟩
                              · ftactic =>
                                  exact hJEd () m ⟨rfl, hEidOk, hVsOk, hVeOk, hHpOk, hHnOk, hHpNe,
                                    hPccOk, hPcRng, Or.inl ⟨hCk1, hVsNe, hP0Pos,
                                      Or.inl fun h0 =>
                                        (by assumption : BitVec.ofInt 64 ed.frame.ax.xS ≠ 0#64)
                                          (by rw [h0]; rfl)⟩⟩
                    · ftactic =>
                        apply stepV3_wp_group_jump; intro _ hJ2
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hCk2 : ed.curveKind = stepV3CurveCircle :=
                                (stepV3_zext_eq_iff hCk32 (c := 2#64)).mp (by assumption)
                              apply stepV3_wp_call_check_ax2 hAx2 hFrE; intro rc hD hO hF
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                  exact stepV3_fail_ve hHold fun hVE =>
                                    (hF (by assumption))
                                      (stepV3_edge_disj_circle (hVE.2.2.1 e.toNat heLt) hCk2).1
                                ftactic =>
                                  have hFrOk := hO (by rcases hD with rfl | rfl; rfl
                                                       exact absurd rfl (by assumption))
                                  apply stepV3_wp_load64 lP0
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                      exact stepV3_fail_ve_u64_0 hHold hP064
                                        (by assumption) (fun h =>
                                          (stepV3_edge_disj_circle (h.2.2.1 e.toNat heLt) hCk2).2)
                                    ftactic =>
                                    exact hJEd () m ⟨rfl, hEidOk, hVsOk, hVeOk, hHpOk,
                                      hHnOk, hHpNe, hPccOk, hPcRng, Or.inr (Or.inl ⟨hCk2, hFrOk,
                                        stepV3_bv64_ne_zero_pos hP064 (by assumption)⟩)⟩
                          · ftactic =>
                              apply stepV3_wp_group_jump; intro _ hJ3
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hCk3 : ed.curveKind = stepV3CurveEllipse :=
                                      (stepV3_zext_eq_iff hCk32 (c := 3#64)).mp (by assumption)
                                    apply stepV3_wp_call_check_ax2 hAx2 hFrE; intro rc hD hO hF
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                        exact stepV3_fail_ve hHold fun hVE =>
                                          (hF (by assumption)) (stepV3_edge_disj_ellipse
                                            (hVE.2.2.1 e.toNat heLt) hCk3).1
                                      ftactic =>
                                        have hFrOk := hO (by rcases hD with rfl | rfl; rfl
                                                             exact absurd rfl (by assumption))
                                        apply stepV3_wp_load64 lP1
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                            exact stepV3_fail_ve_u64_0 hHold hP164
                                              (by assumption) (fun h => (stepV3_edge_disj_ellipse
                                                (h.2.2.1 e.toNat heLt) hCk3).2.1)
                                          ftactic =>
                                            have hP1Pos :=
                                              stepV3_bv64_ne_zero_pos hP164 (by assumption)
                                            sym =>
                                              ftactic => apply stepV3_wp_load64 lP0
                                              fsteps_nogrp
                                              ftactic => apply stepV3_wp_load64 lP1
                                              fsteps_nogrp
                                              · ftactic =>
                                                  exact stepV3_fail_ve hHold fun hVE => by
                                                    have hle := (stepV3_edge_disj_ellipse
                                                      (hVE.2.2.1 e.toNat heLt) hCk3).2.2
                                                    have hlt : ed.param0S % 2 ^ 64 <
                                                        ed.param1S % 2 ^ 64 := by assumption
                                                    rw [Nat.mod_eq_of_lt hP064,
                                                      Nat.mod_eq_of_lt hP164] at hlt
                                                    exact Nat.not_le_of_gt hlt hle
                                              ftactic =>
                                                have hP1Le : ed.param1S ≤ ed.param0S := by
                                                  have hnl : ¬ ed.param0S % 2 ^ 64 <
                                                      ed.param1S % 2 ^ 64 := by assumption
                                                  rw [Nat.mod_eq_of_lt hP064,
                                                    Nat.mod_eq_of_lt hP164] at hnl
                                                  exact Nat.le_of_not_lt hnl
                                                exact hJEd () m ⟨rfl, hEidOk, hVsOk, hVeOk,
                                                  hHpOk, hHnOk, hHpNe, hPccOk, hPcRng,
                                                  Or.inr (Or.inr (Or.inl ⟨hCk3, hFrOk,
                                                    hP1Pos, hP1Le⟩))⟩
                                · ftactic =>
                                    refine wp_join_state0 (fun (_ : Unit) ml => ml = m ∧
                                      (ed.curveKind = stepV3CurveBSpline ∨
                                        ed.curveKind = stepV3CurveRatBSpline)) ?_ ?_
                                    · intro _ _ ml ⟨hml, hCkBsp⟩
                                      cases hml
                                      apply stepV3_wp_call_validate_bspline hBsp hCnts
                                        (isPcBv := 0#64) (idxBv := e) (by simpa using heLt) hm
                                      intro rc hD P hO hF
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            exact stepV3_fail_ve hHold fun hVE => by
                                              have hrc6 : rc = 6#64 := by
                                                rcases hD with rfl | rfl
                                                · exact absurd rfl (by assumption)
                                                · rfl
                                              exact stepV3_bsp_edge_fail heLt (hF hrc6)
                                                (stepV3_edge_disj_bspline
                                                  (hVE.2.2.1 e.toNat heLt) hCkBsp)
                                        ftactic =>
                                          have hBspOk :=
                                            stepV3_bsp_edge_ok heLt (hO (by assumption))
                                          rcases hCkBsp with h4 | h5
                                          · exact hJEd () m ⟨rfl, hEidOk, hVsOk,
                                              hVeOk, hHpOk, hHnOk, hHpNe, hPccOk, hPcRng,
                                              Or.inr (Or.inr (Or.inr (Or.inl
                                                ⟨h4, stepV3_bsp_eq_false h4 hBspOk⟩)))⟩
                                          · exact hJEd () m ⟨rfl, hEidOk, hVsOk,
                                              hVeOk, hHpOk, hHnOk, hHpNe, hPccOk, hPcRng,
                                              Or.inr (Or.inr (Or.inr (Or.inr
                                                ⟨h5, stepV3_bsp_eq_true h5 hBspOk⟩)))⟩
                                    · intro _ hJB
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                          exact hJB () m ⟨rfl, Or.inl
                                            ((stepV3_zext_eq_iff hCk32 (c := 4#64)).mp
                                              (by assumption))⟩
                                        · ftactic =>
                                          exact hJB () m ⟨rfl, Or.inr
                                            ((stepV3_zext_eq_iff hCk32 (c := 5#64)).mp
                                              (by assumption))⟩
                                        · ftactic =>
                                          exact stepV3_fail_ve hHold fun hVE =>
                                            stepV3_edge_disj_none (hVE.2.2.1 e.toNat heLt) hCk32
                                              (by assumption) (by assumption) (by assumption)
                                              (by assumption) (by assumption)
              · intro _ hJPc
                clear hFrE lP0 lP1 hP064 hP164 hCk32 hVs32 hVe32
                  hEidOk hVsOk hVeOk hHpOk hHnOk hHpNe hPccOk
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    exact stepV3_fail_ve hHold fun hVE => by
                      have h1 := stepV3_zext_gt_const (c := 0#64) (by assumption) hPcc32
                      have h2 := stepV3_zext_gt_ofNat (by assumption) hPcs32 hnpc64
                      exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le h2 (Nat.le_add_right _ _))
                        ((hVE.2.2.1 e.toNat heLt).2.2.2.2.2.2.2.1 h1)
                  · ftactic =>
                    exact stepV3_fail_ve hHold fun hVE => by
                      have h1 := stepV3_zext_gt_const (c := 0#64) (by assumption) hPcc32
                      have h2 := stepV3_zext_range_gt (by assumption) (by assumption) hPcs32
                        hPcc32 hnpc64
                      exact Nat.not_le_of_gt h2 ((hVE.2.2.1 e.toNat heLt).2.2.2.2.2.2.2.1 h1)
                  · ftactic =>
                    exact hJPc () m ⟨rfl, fun _ => stepV3_zext_range_le
                      (by assumption) (by assumption) hPcs32 hPcc32 hnpc64⟩
                  · ftactic =>
                      have h0 := stepV3_zext_le_const (c := 0#64) (by assumption) hPcc32
                      exact hJPc () m ⟨rfl, fun hp => absurd hp (Nat.not_lt_of_ge h0)⟩
         · ftactic =>
              have heEnd := stepV3_bv_eq_of_not_lt heLe (by assumption) hne64
              have hEdgesOk : ∀ (j : Nat) (hj : j < sc.edges.length),
                  StepV3EdgeGeomValid sc j (sc.edges[j]'hj) := fun j hj => hEPrev j hj (heEnd ▸ hj)
              clear hEa eP hnv64 hne64 hnh64 heLe heEnd hEPrev ihE hAx2
              apply stepV3_wp_load64 lpcP; sym => fsteps_nogrp; ftactic =>
              floop_inv
                (inv := fun (p, ()) ml => ml = m ∧ p.toNat ≤ sc.pcurves.length ∧
                  ∀ (j : Nat) (hj : j < sc.pcurves.length), j < p.toNat →
                    StepV3PcurveGeomValid sc (sc.pcurves[j]'hj))
                (μ := fun (p, ()) => sc.pcurves.length - p.toNat)
              · fjump; exact ⟨rfl, Nat.zero_le _, fun _ _ hj => absurd hj stepV3_not_lt_bv0⟩
              · rename_i ihP hpLe hPPrev
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hpLt := stepV3_bv_lt_ofNat (by assumption) hnpc64
                      have hPca := hPcaOf (stepV3_pos_of_lt hpLt)
                      have hPc := hPca.2 p.toNat hpLt; rw [← stepV3_bv64_mul_eq pcP p 32] at hPc
                      rcases hPc with ⟨hFid32, _, _, _, _, _, lFid, _, _, _, _, _⟩
                      apply stepV3_wp_load32 lFid
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                          exact stepV3_fail_ve_ge hHold (by assumption) hFid32 hnf64
                            (fun h => (h.2.2.2 p.toNat hpLt).1)
                        ftactic =>
                          have hFidOk : (sc.pcurves[p.toNat]'hpLt).faceId < sc.faces.length :=
                            stepV3_zext_lt_ofNat (by assumption) hFid32 hnf64
                          apply stepV3_wp_call_validate_bspline hBsp hCnts (isPcBv := 1#64)
                            (idxBv := p) (by simpa using hpLt) hm; intro rc hD P hO hF
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                              exact stepV3_fail_ve hHold fun hVE => by
                                have hrc6 : rc = 6#64 := by
                                  rcases hD with rfl | rfl
                                  · exact absurd rfl (by assumption)
                                  · rfl
                                exact stepV3_bsp_pc_fail hpLt (hF hrc6) (hVE.2.2.2 p.toNat hpLt).2
                            · ftactic =>
                                have hp1 := stepV3_bv64_succ_lt hnpc64 hpLt
                                change sc.pcurves.length - (p + 1).toNat <
                                  sc.pcurves.length - p.toNat
                                rw [hp1]; exact stepV3_meas_step hpLt
                            · ftactic =>
                                have hBspOk := stepV3_bsp_pc_ok hpLt (hO (by assumption))
                                have hp1 := stepV3_bv64_succ_lt hnpc64 hpLt
                                refine ⟨rfl, by rw [hp1]; exact hpLt, fun j hj hjp => ?_⟩
                                rw [hp1] at hjp
                                by_cases heq : j = p.toNat
                                · subst heq; exact ⟨hFidOk, hBspOk⟩
                                · exact hPPrev j hj (stepV3_lt_of_succ_ne hjp heq)
                  · ftactic =>
                      have hpEnd := stepV3_bv_eq_of_not_lt hpLe (by assumption) hnpc64
                      exact hHold.val 1#64 (Or.inl rfl)
                        (fun _ => ⟨hCV.1, hCV.2, hEdgesOk, fun j hj => hPPrev j hj (hpEnd ▸ hj)⟩)
                        (fun h => absurd h (by decide))

/-! ## 4. Function `19`: `brep_stepv3_validate_faces_wp` -/

private theorem stepV3_scene_f_fields {descPtr : BitVec 64} {sc : StepV3SceneModel} {m : Mem 64}
    (hLive : StepV3SceneLiveAt descPtr sc m) :
    ∃ fP : BitVec 64,
      loadVal m i64 (descPtr + 120#64) = some (BitVec.ofNat 64 sc.loops.length) ∧
      loadVal m i64 (descPtr + 128#64) = some fP ∧
      loadVal m i64 (descPtr + 136#64) = some (BitVec.ofNat 64 sc.faces.length) ∧
      loadVal m i64 (descPtr + 152#64) = some (BitVec.ofNat 64 sc.shells.length) ∧
      loadVal m i64 (descPtr + 176#64) = some (BitVec.ofNat 64 sc.flags) ∧
      StepV3FaceArrayAt fP sc.faces m := by
  rcases hLive with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, fP, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, lnl, lfP, lnf, _, lnsh, _, _, lfl,
    _, _, _, _, _, _, _, _, hFa, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, fP', _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, lf', hfNe, _, _, _, _⟩⟩
  have hfEq : fP = fP' := Option.some.inj (lfP.symm.trans lf')
  exact ⟨fP, lnl, lfP, lnf, lnsh, lfl, hFa (hfEq ▸ hfNe)⟩

private theorem stepV3_fail_fo {sc : StepV3SceneModel} {m : Mem 64} {Q : Cont [i64]}
    (hHold : StepV3HoldQ (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3FacesOnlyValid sc) → (rc = 6#64 → ¬ StepV3FacesOnlyValid sc) →
      Q (rc, PUnit.unit) m)) (hNot : ¬ StepV3FacesOnlyValid sc) : Q (6#64, PUnit.unit) m :=
  hHold.val 6#64 (Or.inr rfl) (fun h => absurd h (by decide)) (fun _ => hNot)

private theorem stepV3_surf_disj_cyl_sph {flags : Nat} {fc : StepV3FaceModel}
    (hS : StepV3FaceSurfValid flags fc)
    (hc : fc.surfKind = stepV3SurfCylinder ∨ fc.surfKind = stepV3SurfSphere) : 0 < fc.rMajorS := by
  rcases hc with h1 | h2
  · rcases hS.2 with k | ⟨_, h⟩ | ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩
    · simp [h1, stepV3SurfPlane, stepV3SurfCylinder] at k
    · exact h
    all_goals simp [h1, stepV3SurfCylinder, stepV3SurfSphere, stepV3SurfCone, stepV3SurfTorus] at k
  · rcases hS.2 with k | ⟨k, _⟩ | ⟨_, h⟩ | ⟨k, _⟩ | ⟨k, _⟩
    · simp [h2, stepV3SurfPlane, stepV3SurfSphere] at k
    · simp [h2, stepV3SurfCylinder, stepV3SurfSphere] at k
    · exact h
    all_goals simp [h2, stepV3SurfSphere, stepV3SurfCone, stepV3SurfTorus] at k

private theorem stepV3_surf_disj_cone {flags : Nat} {fc : StepV3FaceModel}
    (hS : StepV3FaceSurfValid flags fc) (hc : fc.surfKind = stepV3SurfCone) :
    0 < fc.rMinorS ∧ fc.rMinorS ≤ stepV3ConeMaxAng flags := by
  rcases hS.2 with k | ⟨k, _⟩ | ⟨k, _⟩ | ⟨_, h⟩ | ⟨k, _⟩
  · simp [hc, stepV3SurfPlane, stepV3SurfCone] at k
  · simp [hc, stepV3SurfCylinder, stepV3SurfCone] at k
  · simp [hc, stepV3SurfSphere, stepV3SurfCone] at k
  · exact h
  · simp [hc, stepV3SurfCone, stepV3SurfTorus] at k

private theorem stepV3_surf_disj_torus {flags : Nat} {fc : StepV3FaceModel}
    (hS : StepV3FaceSurfValid flags fc) (hc : fc.surfKind = stepV3SurfTorus) :
    0 < fc.rMinorS ∧ fc.rMinorS < fc.rMajorS := by
  rcases hS.2 with k | ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩ | ⟨_, h⟩
  · simp [hc, stepV3SurfPlane, stepV3SurfTorus] at k
  · simp [hc, stepV3SurfCylinder, stepV3SurfTorus] at k
  · simp [hc, stepV3SurfSphere, stepV3SurfTorus] at k
  · simp [hc, stepV3SurfCone, stepV3SurfTorus] at k
  · exact h

private theorem stepV3_surf_disj_none {flags : Nat} {fc : StepV3FaceModel}
    (hS : StepV3FaceSurfValid flags fc) (hSk32 : fc.surfKind < 2 ^ 32)
    (h1 : BitVec.zeroExtend 64 (BitVec.ofNat 32 fc.surfKind) ≠ 1)
    (h2 : BitVec.zeroExtend 64 (BitVec.ofNat 32 fc.surfKind) ≠ 2)
    (h3 : BitVec.zeroExtend 64 (BitVec.ofNat 32 fc.surfKind) ≠ 3)
    (h4 : BitVec.zeroExtend 64 (BitVec.ofNat 32 fc.surfKind) ≠ 4)
    (h5 : BitVec.zeroExtend 64 (BitVec.ofNat 32 fc.surfKind) ≠ 5) : False := by
  rcases hS.2 with k | ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩
  · exact h1 ((stepV3_zext_eq_iff hSk32).mpr (by simpa [stepV3SurfPlane] using k))
  · exact h2 ((stepV3_zext_eq_iff hSk32).mpr (by simpa [stepV3SurfCylinder] using k))
  · exact h3 ((stepV3_zext_eq_iff hSk32).mpr (by simpa [stepV3SurfSphere] using k))
  · exact h4 ((stepV3_zext_eq_iff hSk32).mpr (by simpa [stepV3SurfCone] using k))
  · exact h5 ((stepV3_zext_eq_iff hSk32).mpr (by simpa [stepV3SurfTorus] using k))

private theorem stepV3_flags_and2_iff {flags : Nat} (hf : flags ≤ stepV3MaxFlags) :
    (BitVec.ofNat 64 flags &&& 2#64) ≠ 0#64 ↔ (flags / 2) % 2 = 1 := by
  have hbd : flags = 0 ∨ flags = 1 ∨ flags = 2 ∨ flags = 3 := by
    unfold stepV3MaxFlags at hf; omega
  rcases hbd with rfl | rfl | rfl | rfl <;> decide

public theorem brep_stepv3_validate_faces_wp (Γ : Env)
    (hAx2 : Γ.Has "brep_stepv3_check_ax2" brepStepV3CheckAx2Spec) :
    ∀ xs m Q X, brepStepV3ValidateFacesSpec xs m Q X →
      Func.wp Γ brep_stepv3_validate_faces.body xs m Q X := by
  dsimp [brep_stepv3_validate_faces]
  rintro ⟨descPtr, ⟨⟩⟩ m Q X ⟨sc, R, hVE, hm, hQ⟩
  obtain ⟨fP, lnl, lfP, lnf, lnsh, lfl, hFa⟩ :=
    stepV3_scene_f_fields (stepV3SceneLiveAt_in_frame hm)
  have hCnts := hVE.1; have hflB : sc.flags ≤ stepV3MaxFlags := hCnts.1
  have hnl64 := stepV3_lt64_of_le_max hCnts.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnf64 := stepV3_lt64_of_le_max hCnts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnsh64 := stepV3_lt64_of_le_max hCnts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hCnts hm
  have hHold : StepV3HoldQ (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3FacesOnlyValid sc) → (rc = 6#64 → ¬ StepV3FacesOnlyValid sc) →
      Q (rc, PUnit.unit) m) := ⟨hQ⟩
  clear hQ; dsimp only [Func.wp, brep_stepv3_validate_faces_body]
  sym => fsteps_nogrp; ftactic =>
  apply stepV3_wp_load64 lnl; sym => fsteps_nogrp; ftactic =>
  apply stepV3_wp_load64 lnf; sym => fsteps_nogrp; ftactic =>
  apply stepV3_wp_load64 lnsh; sym => fsteps_nogrp; ftactic =>
  apply wp_join_state1 (fun x : BitVec 64 => x)
    (fun cmBv ml => ml = m ∧ cmBv.toNat = stepV3ConeMaxAng sc.flags)
  · intro _ cmBv ml ⟨hml, hCm⟩; cases hml; try dsimp only [Blocks.get]
    apply stepV3_wp_load64 lfP; sym => fsteps_nogrp; ftactic =>
    floop_inv
      (inv := fun (f, ()) ml => ml = m ∧ f.toNat ≤ sc.faces.length ∧
        ∀ (j : Nat) (hj : j < sc.faces.length), j < f.toNat →
          let fc := sc.faces[j]'hj
          fc.faceId = j ∧ fc.shellId < sc.shells.length ∧ fc.orient ≤ 1 ∧
          1 ≤ fc.loopCnt ∧ fc.loopStart + fc.loopCnt ≤ sc.loops.length ∧
          StepV3FaceSurfValid sc.flags fc)
      (μ := fun (f, ()) => sc.faces.length - f.toNat)
    · fjump; exact ⟨rfl, Nat.zero_le _, fun _ _ hj => absurd hj stepV3_not_lt_bv0⟩
    · rename_i ihF hfLe hFPrev
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hfLt := stepV3_bv_lt_ofNat (by assumption) hnf64
            have hF := hFa.2 f.toNat hfLt; rw [← stepV3_bv64_mul_eq fP f 128] at hF
            rcases hF with ⟨hFid32, hSid32, hSk32, hOri32, hLs32, hLc32, hRmaj64, hRmin64,
              lFid, lSid, lSk, lOri, lLs, lLc, hFrF, lRmaj, lRmin⟩
            let fc := sc.faces[f.toNat]'hfLt
            apply stepV3_wp_load32 lFid; sym => fsteps_nogrp; ftactic =>
            apply stepV3_wp_load32 lSid; sym => fsteps_nogrp; ftactic =>
            apply stepV3_wp_load32 lSk; sym => fsteps_nogrp; ftactic =>
            apply stepV3_wp_load32 lOri; sym => fsteps_nogrp; ftactic =>
            apply stepV3_wp_load32 lLs; sym => fsteps_nogrp; ftactic =>
            apply stepV3_wp_load32 lLc
            sym =>
              fsteps_nogrp
              · ftactic =>
                exact stepV3_fail_fo hHold fun hFO =>
                  (by assumption : BitVec.zeroExtend 64 (BitVec.ofNat 32 fc.faceId) ≠ f)
                    ((stepV3_zext_eq_iff hFid32).mpr (hFO.2 f.toNat hfLt).1)
              · ftactic =>
                exact stepV3_fail_fo hHold fun hFO =>
                  Nat.not_lt_of_ge (stepV3_zext_ge_ofNat (by assumption) hSid32 hnsh64)
                    (hFO.2 f.toNat hfLt).2.1
              · ftactic =>
                exact stepV3_fail_fo hHold fun hFO =>
                  Nat.not_le_of_gt (stepV3_zext_gt_const (c := 1#64) (by assumption) hOri32)
                    (hFO.2 f.toNat hfLt).2.2.1
              · ftactic =>
                exact stepV3_fail_fo hHold fun hFO =>
                  stepV3_not_pos_of_zext0 hLc32 (by assumption) (hFO.2 f.toNat hfLt).2.2.2.1
              · ftactic =>
                exact stepV3_fail_fo hHold fun hFO =>
                  Nat.not_le_of_gt (Nat.lt_of_lt_of_le
                    (stepV3_zext_gt_ofNat (by assumption) hLs32 hnl64) (Nat.le_add_right _ _))
                    (hFO.2 f.toNat hfLt).2.2.2.2.1
              · ftactic =>
                exact stepV3_fail_fo hHold fun hFO =>
                  Nat.not_le_of_gt (stepV3_zext_range_gt (by assumption) (by assumption) hLs32
                    hLc32 hnl64) (hFO.2 f.toNat hfLt).2.2.2.2.1
              ftactic =>
                have hFidOk := (stepV3_zext_eq_iff hFid32).mp (by assumption)
                have hSidOk : fc.shellId < sc.shells.length :=
                  stepV3_zext_lt_ofNat (by assumption) hSid32 hnsh64
                have hOriOk : fc.orient ≤ 1 :=
                  stepV3_zext_le_const (c := 1#64) (by assumption) hOri32
                have hLcPos := stepV3_zext_pos_of_ne0 hLc32 (by assumption)
                have hLRng : fc.loopStart + fc.loopCnt ≤ sc.loops.length :=
                  stepV3_zext_range_le (by assumption) (by assumption) hLs32 hLc32 hnl64
                apply stepV3_wp_call_check_ax2 hAx2 hFrF; intro rc hD hO hF'
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    exact stepV3_fail_fo hHold fun hFO =>
                      (hF' (by assumption)) (hFO.2 f.toNat hfLt).2.2.2.2.2.1
                  ftactic =>
                    have hFrOk := hO (by rcases hD with rfl | rfl; rfl
                                         exact absurd rfl (by assumption))
                    apply stepV3_wp_load64 lRmaj; sym => fsteps_nogrp; ftactic =>
                    apply stepV3_wp_load64 lRmin; sym => fsteps_nogrp; ftactic =>
                    apply wp_join_state0 (fun (_ : Unit) ml => ml = m ∧
                      StepV3FaceSurfValid sc.flags fc)
                    · intro _ _ ml ⟨hml, hSurfOk⟩; cases hml; try dsimp only [Blocks.get]
                      have hf1 := stepV3_bv64_succ_lt hnf64 hfLt
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            change sc.faces.length - (f + 1).toNat < sc.faces.length - f.toNat
                            rw [hf1]; exact stepV3_meas_step hfLt
                        · ftactic =>
                            refine ⟨rfl, by rw [hf1]; exact hfLt, fun j hj hjf => ?_⟩
                            rw [hf1] at hjf
                            by_cases heq : j = f.toNat
                            · subst heq; exact ⟨hFidOk, hSidOk, hOriOk, hLcPos, hLRng, hSurfOk⟩
                            · exact hFPrev j hj (stepV3_lt_of_succ_ne hjf heq)
                    · intro _ hJS
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                          exact hJS () m ⟨rfl, hFrOk,
                            Or.inl ((stepV3_zext_eq_iff hSk32 (c := 1#64)).mp (by assumption))⟩
                        · ftactic =>
                            apply stepV3_wp_group_jump; intro _ hJ2
                            apply wp_join_state0 (fun (_ : Unit) ml => ml = m ∧
                              (fc.surfKind = stepV3SurfCylinder ∨ fc.surfKind = stepV3SurfSphere))
                            · intro _ _ ml ⟨hml, hCS⟩; cases hml; try dsimp only [Blocks.get]
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                  exact stepV3_fail_fo hHold fun hFO =>
                                    Nat.lt_irrefl 0 (stepV3_bv64_eq_zero_nat hRmaj64 (by assumption)
                                      ▸ stepV3_surf_disj_cyl_sph (hFO.2 f.toNat hfLt).2.2.2.2.2 hCS)
                                ftactic =>
                                  have hrPos := stepV3_bv64_ne_zero_pos hRmaj64 (by assumption)
                                  rcases hCS with h1 | h2
                                  · exact hJS () m ⟨rfl, hFrOk, Or.inr (Or.inl ⟨h1, hrPos⟩)⟩
                                  · exact hJS () m
                                      ⟨rfl, hFrOk, Or.inr (Or.inr (Or.inl ⟨h2, hrPos⟩))⟩
                            · intro _ hJCS
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                  exact hJCS () m ⟨rfl, Or.inl
                                    ((stepV3_zext_eq_iff hSk32 (c := 2#64)).mp (by assumption))⟩
                                · ftactic =>
                                  exact hJCS () m ⟨rfl, Or.inr
                                    ((stepV3_zext_eq_iff hSk32 (c := 3#64)).mp (by assumption))⟩
                                · ftactic =>
                                    apply stepV3_wp_group_jump; intro _ hJ4
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hSk3 : fc.surfKind = stepV3SurfCone :=
                                            (stepV3_zext_eq_iff hSk32 (c := 4#64)).mp
                                              (by assumption)
                                          exact stepV3_fail_fo hHold fun hFO =>
                                            Nat.lt_irrefl 0 (stepV3_bv64_eq_zero_nat hRmin64
                                              (by assumption) ▸ (stepV3_surf_disj_cone
                                                (hFO.2 f.toNat hfLt).2.2.2.2.2 hSk3).1)
                                      · ftactic =>
                                          have hSk3 : fc.surfKind = stepV3SurfCone :=
                                            (stepV3_zext_eq_iff hSk32 (c := 4#64)).mp
                                              (by assumption)
                                          exact stepV3_fail_fo hHold fun hFO => by
                                            have hle := (stepV3_surf_disj_cone
                                              (hFO.2 f.toNat hfLt).2.2.2.2.2 hSk3).2
                                            have hgt : cmBv.toNat < fc.rMinorS % 2 ^ 64 := by
                                              assumption
                                            rw [hCm, Nat.mod_eq_of_lt hRmin64] at hgt
                                            exact Nat.not_le_of_gt hgt hle
                                      · ftactic =>
                                          have hSk3 : fc.surfKind = stepV3SurfCone :=
                                            (stepV3_zext_eq_iff hSk32 (c := 4#64)).mp
                                              (by assumption)
                                          have hrPos := stepV3_bv64_ne_zero_pos hRmin64
                                            (by assumption)
                                          have hrLe : fc.rMinorS ≤ stepV3ConeMaxAng sc.flags := by
                                            have hng : ¬ cmBv.toNat < fc.rMinorS % 2 ^ 64 := by
                                              assumption
                                            rw [hCm, Nat.mod_eq_of_lt hRmin64] at hng
                                            exact Nat.le_of_not_lt hng
                                          exact hJS () m ⟨rfl, hFrOk,
                                            Or.inr (Or.inr (Or.inr (Or.inl ⟨hSk3, hrPos, hrLe⟩)))⟩
                                      · ftactic =>
                                          have hSk4 : fc.surfKind = stepV3SurfTorus :=
                                            (stepV3_zext_eq_iff hSk32 (c := 5#64)).mp
                                              (by assumption)
                                          exact stepV3_fail_fo hHold fun hFO =>
                                            Nat.lt_irrefl 0 (stepV3_bv64_eq_zero_nat hRmin64
                                              (by assumption) ▸ (stepV3_surf_disj_torus
                                                (hFO.2 f.toNat hfLt).2.2.2.2.2 hSk4).1)
                                      · ftactic =>
                                          have hSk4 : fc.surfKind = stepV3SurfTorus :=
                                            (stepV3_zext_eq_iff hSk32 (c := 5#64)).mp
                                              (by assumption)
                                          exact stepV3_fail_fo hHold fun hFO => by
                                            have hlt := (stepV3_surf_disj_torus
                                              (hFO.2 f.toNat hfLt).2.2.2.2.2 hSk4).2
                                            have hle : fc.rMajorS % 2 ^ 64 ≤ fc.rMinorS % 2 ^ 64 :=
                                              by assumption
                                            rw [Nat.mod_eq_of_lt hRmin64,
                                              Nat.mod_eq_of_lt hRmaj64] at hle
                                            exact Nat.not_lt_of_ge hle hlt
                                      · ftactic =>
                                          have hSk4 : fc.surfKind = stepV3SurfTorus :=
                                            (stepV3_zext_eq_iff hSk32 (c := 5#64)).mp
                                              (by assumption)
                                          have hrPos := stepV3_bv64_ne_zero_pos hRmin64
                                            (by assumption)
                                          have hrLt : fc.rMinorS < fc.rMajorS := by
                                            have hnl : ¬ fc.rMajorS % 2 ^ 64 ≤
                                                fc.rMinorS % 2 ^ 64 := by assumption
                                            rw [Nat.mod_eq_of_lt hRmin64,
                                              Nat.mod_eq_of_lt hRmaj64] at hnl
                                            exact Nat.lt_of_not_ge hnl
                                          exact hJS () m ⟨rfl, hFrOk,
                                            Or.inr (Or.inr (Or.inr (Or.inr
                                              ⟨hSk4, hrPos, hrLt⟩)))⟩
                                      · ftactic =>
                                        exact stepV3_fail_fo hHold fun hFO =>
                                          stepV3_surf_disj_none (hFO.2 f.toNat hfLt).2.2.2.2.2
                                            hSk32 (by assumption) (by assumption) (by assumption)
                                            (by assumption) (by assumption)
        · ftactic =>
            have hfEnd := stepV3_bv_eq_of_not_lt hfLe (by assumption) hnf64
            exact hHold.val 1#64 (Or.inl rfl)
              (fun _ => ⟨hVE, fun j hj => hFPrev j hj (hfEnd ▸ hj)⟩)
              (fun h => absurd h (by decide))
  · intro _ hJcm
    apply stepV3_wp_load64 lfl
    sym =>
      fsteps_nogrp
      · ftactic =>
          have h1 := (stepV3_flags_and2_iff hflB).mp (by assumption)
          exact ⟨rfl, by unfold stepV3ConeMaxAng stepV3IsScale3; simp [h1]; rfl⟩
      · ftactic =>
          have h0 : (sc.flags / 2) % 2 ≠ 1 := fun h =>
            (stepV3_flags_and2_iff hflB).mpr h (by assumption)
          exact ⟨rfl, by unfold stepV3ConeMaxAng stepV3IsScale3; simp [h0]; rfl⟩

/-! ## 5. Function `20`: `brep_stepv3_validate_shells_solids_wp` -/

private theorem stepV3_scene_ss_fields {descPtr : BitVec 64} {sc : StepV3SceneModel} {m : Mem 64}
    (hLive : StepV3SceneLiveAt descPtr sc m) :
    ∃ fP shP solP : BitVec 64,
      loadVal m i64 (descPtr + 128#64) = some fP ∧
      loadVal m i64 (descPtr + 136#64) = some (BitVec.ofNat 64 sc.faces.length) ∧
      loadVal m i64 (descPtr + 144#64) = some shP ∧
      loadVal m i64 (descPtr + 152#64) = some (BitVec.ofNat 64 sc.shells.length) ∧
      loadVal m i64 (descPtr + 160#64) = some solP ∧
      loadVal m i64 (descPtr + 168#64) = some (BitVec.ofNat 64 sc.solids.length) ∧
      StepV3FaceArrayAt fP sc.faces m ∧
      StepV3ShellArrayAt shP sc.shells m ∧
      StepV3SolidArrayAt solP sc.solids m := by
  rcases hLive with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, fP, shP, solP,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, lfP, lnf, lshP, lnsh, lsolP, lnsol, _,
    _, _, _, _, _, _, _, _, hFa, hSha, hSola⟩,
    ⟨_, _, _, _, _, _, _, _, fP', shP', solP',
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, lf', hfNe, lsh', hshNe, lsol', hsolNe⟩⟩
  have hfEq : fP = fP' := Option.some.inj (lfP.symm.trans lf')
  have hshEq : shP = shP' := Option.some.inj (lshP.symm.trans lsh')
  have hsolEq : solP = solP' := Option.some.inj (lsolP.symm.trans lsol')
  exact ⟨fP, shP, solP, lfP, lnf, lshP, lnsh, lsolP, lnsol,
    hFa (hfEq ▸ hfNe), hSha (hshEq ▸ hshNe), hSola (hsolEq ▸ hsolNe)⟩

private theorem stepV3_fail_fs {sc : StepV3SceneModel} {m : Mem 64} {Q : Cont [i64]}
    (hHold : StepV3HoldQ (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3FacesShellsValid sc) → (rc = 6#64 → ¬ StepV3FacesShellsValid sc) →
      Q (rc, PUnit.unit) m)) (hNot : ¬ StepV3FacesShellsValid sc) : Q (6#64, PUnit.unit) m :=
  hHold.val 6#64 (Or.inr rfl) (fun h => absurd h (by decide)) (fun _ => hNot)

private theorem stepV3_fail_fs_ne {sc : StepV3SceneModel} {m : Mem 64} {Q : Cont [i64]}
    {x : Nat} {c : BitVec 64} (hHold : StepV3HoldQ (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3FacesShellsValid sc) → (rc = 6#64 → ¬ StepV3FacesShellsValid sc) →
      Q (rc, PUnit.unit) m))
    (hx : x < 2 ^ 32) (h : BitVec.zeroExtend 64 (BitVec.ofNat 32 x) ≠ c)
    (hReq : StepV3FacesShellsValid sc → x = c.toNat) : Q (6#64, PUnit.unit) m :=
  stepV3_fail_fs hHold fun hFS => h ((stepV3_zext_eq_iff hx).mpr (hReq hFS))

private theorem stepV3_face_shellId_bv {fP fsBv k : BitVec 64} {fcs : List StepV3FaceModel}
    {m : Mem 64} {fs : Nat} (hFs : fsBv.toNat = fs) (hFa : StepV3FaceArrayAt fP fcs m)
    (hIdx : fs + k.toNat < fcs.length) :
    let fc := fcs.getD (fs + k.toNat) default
    fc.shellId < 2 ^ 32 ∧
    loadVal m i32 (fP + (fsBv + k) * 128#64 + 4#64) = some (BitVec.ofNat 32 fc.shellId) := by
  have hAdd : (fsBv + k).toNat = fs + k.toNat := by
    rw [stepV3_bv64_add_toNat (by have := hFa.1; omega)]; omega
  have hF := hFa.2 (fs + k.toNat) hIdx
  have hA : fP + BitVec.ofNat 64 (128 * (fs + k.toNat)) = fP + (fsBv + k) * 128#64 := by
    rw [← hAdd, ← stepV3_bv64_mul_eq fP (fsBv + k) 128]
  rw [hA] at hF; rw [stepV3GetD_eq_getElem fcs _ hIdx]
  exact ⟨hF.2.1, hF.2.2.2.2.2.2.2.2.2.1⟩

private theorem stepV3_shell_solid_void_bv {shP ssBv k : BitVec 64} {shs : List StepV3ShellModel}
    {m : Mem 64} {ss : Nat} (hSs : ssBv.toNat = ss) (hSha : StepV3ShellArrayAt shP shs m)
    (hIdx : ss + k.toNat < shs.length) :
    let s := shs.getD (ss + k.toNat) default
    s.solidId < 2 ^ 32 ∧ s.isVoid < 2 ^ 32 ∧
    loadVal m i32 (shP + (ssBv + k) * 32#64 + 4#64) = some (BitVec.ofNat 32 s.solidId) ∧
    loadVal m i32 (shP + (ssBv + k) * 32#64 + 8#64) = some (BitVec.ofNat 32 s.isVoid) := by
  have hAdd : (ssBv + k).toNat = ss + k.toNat := by
    rw [stepV3_bv64_add_toNat (by have := hSha.1; omega)]; omega
  have hS := hSha.2 (ss + k.toNat) hIdx
  have hA : shP + BitVec.ofNat 64 (32 * (ss + k.toNat)) = shP + (ssBv + k) * 32#64 := by
    rw [← hAdd, ← stepV3_bv64_mul_eq shP (ssBv + k) 32]
  rw [hA] at hS; rw [stepV3GetD_eq_getElem shs _ hIdx]
  exact ⟨hS.2.1, hS.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1⟩

private theorem stepV3_fs_sh0_at {shP : BitVec 64} {shs : List StepV3ShellModel} {m : Mem 64}
    {ss : Nat} (hSs32 : ss < 2 ^ 32) (hSha : StepV3ShellArrayAt shP shs m) (hLt : ss < shs.length) :
    let s := shs.getD ss default
    s.solidId < 2 ^ 32 ∧ s.isVoid < 2 ^ 32 ∧
    loadVal m i32 (shP + BitVec.zeroExtend 64 (BitVec.ofNat 32 ss) * 32#64 + 4#64) =
      some (BitVec.ofNat 32 s.solidId) ∧
    loadVal m i32 (shP + BitVec.zeroExtend 64 (BitVec.ofNat 32 ss) * 32#64 + 8#64) =
      some (BitVec.ofNat 32 s.isVoid) := by
  have hS := hSha.2 ss hLt
  have hA : shP + BitVec.ofNat 64 (32 * ss) =
      shP + BitVec.zeroExtend 64 (BitVec.ofNat 32 ss) * 32#64 := by
    have hZ := stepV3_bv32_zext64_toNat ss hSs32
    simpa [hZ] using
      (stepV3_bv64_mul_eq shP (BitVec.zeroExtend 64 (BitVec.ofNat 32 ss)) 32).symm
  rw [hA] at hS; rw [stepV3GetD_eq_getElem shs ss hLt]
  exact ⟨hS.2.1, hS.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1⟩

public theorem brep_stepv3_validate_shells_solids_wp (Γ : Env) :
    ∀ xs m Q X, brepStepV3ValidateShellsSolidsSpec xs m Q X →
      Func.wp Γ brep_stepv3_validate_shells_solids.body xs m Q X := by
  dsimp [brep_stepv3_validate_shells_solids]
  rintro ⟨descPtr, ⟨⟩⟩ m Q X ⟨sc, R, hFO, hm, hQ⟩
  obtain ⟨fP, shP, solP, lfP, lnf, lshP, lnsh, lsolP, lnsol, hFa, hSha, hSola⟩ :=
    stepV3_scene_ss_fields (stepV3SceneLiveAt_in_frame hm)
  have hCnts := hFO.1.1
  have hnf64 := stepV3_lt64_of_le_max hCnts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnsh64 := stepV3_lt64_of_le_max hCnts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnsol64 := stepV3_lt64_of_le_max hCnts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  clear hCnts hm
  have hHold : StepV3HoldQ (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3FacesShellsValid sc) → (rc = 6#64 → ¬ StepV3FacesShellsValid sc) →
      Q (rc, PUnit.unit) m) := ⟨hQ⟩
  clear hQ; dsimp only [Func.wp, brep_stepv3_validate_shells_solids_body]
  sym => fsteps_nogrp; ftactic =>
  apply stepV3_wp_load64 lnf; sym => fsteps_nogrp; ftactic =>
  apply stepV3_wp_load64 lnsh; sym => fsteps_nogrp; ftactic =>
  apply stepV3_wp_load64 lnsol; sym => fsteps_nogrp; ftactic =>
  apply stepV3_wp_load64 lfP; sym => fsteps_nogrp; ftactic =>
  apply stepV3_wp_load64 lshP; sym => fsteps_nogrp; ftactic =>
  floop_inv
    (inv := fun (sumF, sh, ()) ml => ml = m ∧ sh.toNat ≤ sc.shells.length ∧
      sumF.toNat = stepV3SumShellFaces sc.shells sh.toNat ∧ sumF.toNat ≤ sc.faces.length ∧
      ∀ (j : Nat) (hj : j < sc.shells.length), j < sh.toNat →
        let s := sc.shells[j]'hj
        s.shellId = j ∧ s.solidId < sc.solids.length ∧ s.isVoid ≤ 1 ∧
        1 ≤ s.faceCnt ∧ s.faceStart = stepV3SumShellFaces sc.shells j ∧
        s.faceStart + s.faceCnt ≤ sc.faces.length ∧
        ∀ k, k < s.faceCnt → (sc.faces.getD (s.faceStart + k) default).shellId = j)
    (μ := fun (_, sh, ()) => sc.shells.length - sh.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, rfl, Nat.zero_le _, fun _ _ hj => absurd hj stepV3_not_lt_bv0⟩
  · rename_i ihSh hshLe hSumF hSumFLe hShPrev
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hshLt := stepV3_bv_lt_ofNat (by assumption) hnsh64
          have hSh := hSha.2 sh.toNat hshLt; rw [← stepV3_bv64_mul_eq shP sh 32] at hSh
          rcases hSh with ⟨hShid32, hSlid32, hIv32, hFs32, hFc32, lShid, lSlid, lIv, lFs, lFc⟩
          let s := sc.shells[sh.toNat]'hshLt
          apply stepV3_wp_load32 lShid; sym => fsteps_nogrp; ftactic =>
          apply stepV3_wp_load32 lSlid; sym => fsteps_nogrp; ftactic =>
          apply stepV3_wp_load32 lIv; sym => fsteps_nogrp; ftactic =>
          apply stepV3_wp_load32 lFs; sym => fsteps_nogrp; ftactic =>
          apply stepV3_wp_load32 lFc
          sym =>
            fsteps_nogrp
            · ftactic =>
              exact stepV3_fail_fs_ne hHold hShid32 (by assumption)
                (fun h => (h.2.2.1 sh.toNat hshLt).1)
            · ftactic =>
              exact stepV3_fail_fs hHold fun hFS =>
                Nat.not_lt_of_ge (stepV3_zext_ge_ofNat (by assumption) hSlid32 hnsol64)
                  (hFS.2.2.1 sh.toNat hshLt).2.1
            · ftactic =>
              exact stepV3_fail_fs hHold fun hFS =>
                Nat.not_le_of_gt (stepV3_zext_gt_const (c := 1#64) (by assumption) hIv32)
                  (hFS.2.2.1 sh.toNat hshLt).2.2.1
            · ftactic =>
              exact stepV3_fail_fs hHold fun hFS =>
                stepV3_not_pos_of_zext0 hFc32 (by assumption) (hFS.2.2.1 sh.toNat hshLt).2.2.2.1
            · ftactic =>
              exact stepV3_fail_fs_ne hHold hFs32 (by assumption)
                (fun h => by rw [hSumF]; exact (h.2.2.1 sh.toNat hshLt).2.2.2.2.1)
            · ftactic =>
              exact stepV3_fail_fs hHold fun hFS =>
                Nat.not_le_of_gt (stepV3_zext_range_gt (by assumption) (by assumption) hFs32 hFc32
                  hnf64) (hFS.2.2.1 sh.toNat hshLt).2.2.2.2.2.1
            ftactic =>
              have hShidOk := (stepV3_zext_eq_iff hShid32).mp (by assumption)
              have hSlidOk : s.solidId < sc.solids.length :=
                stepV3_zext_lt_ofNat (by assumption) hSlid32 hnsol64
              have hIvOk : s.isVoid ≤ 1 := stepV3_zext_le_const (c := 1#64) (by assumption) hIv32
              have hFcPos := stepV3_zext_pos_of_ne0 hFc32 (by assumption)
              have hFsSumEq : s.faceStart = sumF.toNat :=
                (stepV3_zext_eq_iff hFs32).mp (by assumption)
              have hFsEq : s.faceStart = stepV3SumShellFaces sc.shells sh.toNat :=
                hFsSumEq.trans hSumF
              have hFRng : s.faceStart + s.faceCnt ≤ sc.faces.length :=
                stepV3_zext_range_le (by assumption) (by assumption) hFs32 hFc32 hnf64
              floop_inv
                (inv := fun (k, ()) ml => ml = m ∧ k.toNat ≤ s.faceCnt ∧
                  ∀ i, i < k.toNat → (sc.faces.getD (s.faceStart + i) default).shellId = sh.toNat)
                (μ := fun (k, ()) => s.faceCnt - k.toNat)
              · fjump; exact ⟨rfl, Nat.zero_le _, fun _ hi => absurd hi stepV3_not_lt_bv0⟩
              · rename_i ihK hkLe hKPrev
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hkLt := stepV3_bv_lt_zext hFc32 (by assumption)
                      have ⟨hSidF32, lSidF⟩ := stepV3_face_shellId_bv
                        (fsBv := BitVec.zeroExtend 64 (BitVec.ofNat 32 s.faceStart)) (k := k)
                        (stepV3_bv32_zext64_toNat _ hFs32) hFa (stepV3_add_lt_of_le hFRng hkLt)
                      have hk1 := stepV3_bv64_succ_lt (stepV3_lt64_of_lt32 hFc32) hkLt
                      apply stepV3_wp_load32 lSidF
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                          exact stepV3_fail_fs_ne hHold hSidF32 (by assumption)
                            (fun h => (h.2.2.1 sh.toNat hshLt).2.2.2.2.2.2 k.toNat hkLt)
                        · ftactic =>
                            change s.faceCnt - (k + 1).toNat < s.faceCnt - k.toNat
                            rw [hk1]; exact stepV3_meas_step hkLt
                        · ftactic =>
                            have hEqS := (stepV3_zext_eq_iff hSidF32).mp (by assumption)
                            refine ⟨rfl, by rw [hk1]; exact hkLt, fun i hi => ?_⟩; rw [hk1] at hi
                            by_cases heq : i = k.toNat
                            · subst heq; exact hEqS
                            · exact hKPrev i (stepV3_lt_of_succ_ne hi heq)
                  · ftactic =>
                      have hsh1 := stepV3_bv64_succ_lt hnsh64 hshLt
                      change sc.shells.length - (sh + 1).toNat < sc.shells.length - sh.toNat
                      rw [hsh1]; exact stepV3_meas_step hshLt
                  · ftactic =>
                      have hkEnd := stepV3_bv_eq_zext hFc32 hkLe (by assumption)
                      have hsh1 := stepV3_bv64_succ_lt hnsh64 hshLt
                      have hFsSum : sumF.toNat + s.faceCnt ≤ sc.faces.length :=
                        (hSumF.symm ▸ hFsEq.symm) ▸ hFRng
                      have hSum1 : (sumF +
                          BitVec.zeroExtend 64 (BitVec.ofNat 32 s.faceCnt)).toNat =
                          sumF.toNat + s.faceCnt := by
                        rw [stepV3_bv64_add_toNat (by
                          rw [stepV3_bv32_zext64_toNat _ hFc32]
                          exact Nat.lt_of_le_of_lt hFsSum hnf64),
                          stepV3_bv32_zext64_toNat _ hFc32]
                      refine ⟨rfl, by rw [hsh1]; exact hshLt, ?_,
                        by rw [hSum1]; exact hFsSum, fun j hj hjsh => ?_⟩
                      · rw [hSum1, hsh1]; unfold stepV3SumShellFaces
                        rw [hSumF, stepV3GetD_eq_getElem sc.shells sh.toNat hshLt]
                      · rw [hsh1] at hjsh
                        by_cases heq : j = sh.toNat
                        · subst heq
                          exact ⟨hShidOk, hSlidOk, hIvOk, hFcPos, hFsEq, hFRng,
                            fun i hi => hKPrev i (hkEnd ▸ hi)⟩
                        · exact hShPrev j hj (stepV3_lt_of_succ_ne hjsh heq)
      · ftactic =>
          have hshEnd := stepV3_bv_eq_of_not_lt hshLe (by assumption) hnsh64
          rw [hshEnd] at hSumF
          exact stepV3_fail_fs hHold fun hFS => by
            have hne : sumF ≠ BitVec.ofNat 64 sc.faces.length := by assumption
            apply hne; apply BitVec.eq_of_toNat_eq
            rw [hSumF, stepV3_bv64_ofNat_toNat hnf64, hFS.2.2.2.1]
      · ftactic =>
          have hshEnd := stepV3_bv_eq_of_not_lt hshLe (by assumption) hnsh64
          rw [hshEnd] at hSumF
          have hSumFOk : stepV3SumShellFaces sc.shells sc.shells.length = sc.faces.length := by
            have h1 := congrArg BitVec.toNat
              (by assumption : sumF = BitVec.ofNat 64 sc.faces.length)
            rwa [hSumF, stepV3_bv64_ofNat_toNat hnf64] at h1
          have hShellsOk : ∀ (j : Nat) (hj : j < sc.shells.length),
              let s := sc.shells[j]'hj
              s.shellId = j ∧ s.solidId < sc.solids.length ∧ s.isVoid ≤ 1 ∧
              1 ≤ s.faceCnt ∧ s.faceStart = stepV3SumShellFaces sc.shells j ∧
              s.faceStart + s.faceCnt ≤ sc.faces.length ∧
              ∀ k, k < s.faceCnt → (sc.faces.getD (s.faceStart + k) default).shellId = j :=
            fun j hj => hShPrev j hj (hshEnd ▸ hj)
          apply stepV3_wp_load64 lsolP; sym => fsteps_nogrp; ftactic =>
          floop_inv
            (inv := fun (sumSh, sol, ()) ml => ml = m ∧ sol.toNat ≤ sc.solids.length ∧
              sumSh.toNat = stepV3SumSolidShells sc.solids sol.toNat ∧
              sumSh.toNat ≤ sc.shells.length ∧
              ∀ (j : Nat) (hj : j < sc.solids.length), j < sol.toNat →
                let so := sc.solids[j]'hj
                so.solidId = j ∧ 1 ≤ so.shellCnt ∧
                so.shellStart = stepV3SumSolidShells sc.solids j ∧
                so.shellStart + so.shellCnt ≤ sc.shells.length ∧
                (sc.shells.getD so.shellStart default).solidId = j ∧
                (sc.shells.getD so.shellStart default).isVoid = 0 ∧
                ∀ k, 1 ≤ k → k < so.shellCnt →
                  (sc.shells.getD (so.shellStart + k) default).solidId = j ∧
                  (sc.shells.getD (so.shellStart + k) default).isVoid = 1)
            (μ := fun (_, sol, ()) => sc.solids.length - sol.toNat)
          · fjump; exact ⟨rfl, Nat.zero_le _, rfl, Nat.zero_le _, fun _ _ hj =>
              absurd hj stepV3_not_lt_bv0⟩
          · rename_i ihSol hsolLe hSumSh hSumShLe hSolPrev
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hsolLt := stepV3_bv_lt_ofNat (by assumption) hnsol64
                  have hSo := hSola.2 sol.toNat hsolLt; rw [← stepV3_bv64_mul_eq solP sol 16] at hSo
                  rcases hSo with ⟨hSoid32, hSs32, hSc32, lSoid, lSs, lSc⟩
                  let so := sc.solids[sol.toNat]'hsolLt
                  apply stepV3_wp_load32 lSoid; sym => fsteps_nogrp; ftactic =>
                  apply stepV3_wp_load32 lSs; sym => fsteps_nogrp; ftactic =>
                  apply stepV3_wp_load32 lSc
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      exact stepV3_fail_fs_ne hHold hSoid32 (by assumption)
                        (fun h => (h.2.2.2.2.1 sol.toNat hsolLt).1)
                    · ftactic =>
                      exact stepV3_fail_fs hHold fun hFS =>
                        stepV3_not_pos_of_zext0 hSc32 (by assumption)
                          (hFS.2.2.2.2.1 sol.toNat hsolLt).2.1
                    · ftactic =>
                      exact stepV3_fail_fs_ne hHold hSs32 (by assumption)
                        (fun h => by rw [hSumSh]; exact (h.2.2.2.2.1 sol.toNat hsolLt).2.2.1)
                    · ftactic =>
                      exact stepV3_fail_fs hHold fun hFS =>
                        Nat.not_le_of_gt (stepV3_zext_range_gt (by assumption) (by assumption)
                          hSs32 hSc32 hnsh64) (hFS.2.2.2.2.1 sol.toNat hsolLt).2.2.2.1
                    ftactic =>
                      have hSoidOk := (stepV3_zext_eq_iff hSoid32).mp (by assumption)
                      have hScPos := stepV3_zext_pos_of_ne0 hSc32 (by assumption)
                      have hSsSumEq : so.shellStart = sumSh.toNat :=
                        (stepV3_zext_eq_iff hSs32).mp (by assumption)
                      have hSsEq : so.shellStart = stepV3SumSolidShells sc.solids sol.toNat :=
                        hSsSumEq.trans hSumSh
                      have hShRng : so.shellStart + so.shellCnt ≤ sc.shells.length :=
                        stepV3_zext_range_le (by assumption) (by assumption) hSs32 hSc32 hnsh64
                      have ⟨hSl032, hIv032, lSl0, lIv0⟩ :=
                        stepV3_fs_sh0_at hSs32 hSha (stepV3_lt_of_le_pos hScPos hShRng)
                      apply stepV3_wp_load32 lSl0
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                          exact stepV3_fail_fs_ne hHold hSl032 (by assumption)
                            (fun h => (h.2.2.2.2.1 sol.toNat hsolLt).2.2.2.2.1)
                        ftactic =>
                          have hOutSol := (stepV3_zext_eq_iff hSl032).mp (by assumption)
                          apply stepV3_wp_load32 lIv0
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                              exact stepV3_fail_fs_ne (c := 0#64) hHold hIv032 (by assumption)
                                (fun h => (h.2.2.2.2.1 sol.toNat hsolLt).2.2.2.2.2.1)
                            ftactic =>
                              have hOutVoid := (stepV3_zext_eq_iff hIv032).mp (by assumption)
                              floop_inv
                                (inv := fun (k, ()) ml => ml = m ∧ 1 ≤ k.toNat ∧
                                  k.toNat ≤ so.shellCnt ∧
                                  ∀ i, 1 ≤ i → i < k.toNat →
                                    (sc.shells.getD (so.shellStart + i) default).solidId =
                                      sol.toNat ∧
                                    (sc.shells.getD (so.shellStart + i) default).isVoid = 1)
                                (μ := fun (k, ()) => so.shellCnt - k.toNat)
                              · fjump; exact ⟨rfl, Nat.le_refl _, hScPos, fun _ h1 h2 =>
                                  absurd h2 (Nat.not_lt_of_ge h1)⟩
                              · rename_i ihK hkGe1 hkLe hKPrev
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hkLt := stepV3_bv_lt_zext hSc32 (by assumption)
                                      have ⟨hSlk32, hIvk32, lSlk, lIvk⟩ :=
                                        stepV3_shell_solid_void_bv
                                          (ssBv := BitVec.zeroExtend 64
                                            (BitVec.ofNat 32 so.shellStart))
                                          (k := k) (stepV3_bv32_zext64_toNat _ hSs32)
                                          hSha (stepV3_add_lt_of_le hShRng hkLt)
                                      have hk1 := stepV3_bv64_succ_lt
                                        (stepV3_lt64_of_lt32 hSc32) hkLt
                                      apply stepV3_wp_load32 lSlk
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                          exact stepV3_fail_fs_ne hHold hSlk32
                                            (by assumption) (fun h => ((h.2.2.2.2.1 sol.toNat
                                              hsolLt).2.2.2.2.2.2 k.toNat hkGe1 hkLt).1)
                                        ftactic =>
                                          apply stepV3_wp_load32 lIvk
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                              exact stepV3_fail_fs_ne (c := 1#64) hHold hIvk32
                                                (by assumption) (fun h => ((h.2.2.2.2.1 sol.toNat
                                                  hsolLt).2.2.2.2.2.2 k.toNat hkGe1 hkLt).2)
                                            · ftactic =>
                                                change so.shellCnt - (k + 1).toNat <
                                                  so.shellCnt - k.toNat
                                                rw [hk1]; exact stepV3_meas_step hkLt
                                            · ftactic =>
                                                have hSlkOk := (stepV3_zext_eq_iff hSlk32).mp
                                                  (by assumption)
                                                have hIvkOk := (stepV3_zext_eq_iff hIvk32).mp
                                                  (by assumption)
                                                refine ⟨rfl,
                                                  by rw [hk1]
                                                     exact Nat.le_trans hkGe1 (Nat.le_succ _),
                                                  by rw [hk1]; exact hkLt, fun i h1 hi => ?_⟩
                                                rw [hk1] at hi
                                                by_cases heq : i = k.toNat
                                                · subst heq; exact ⟨hSlkOk, hIvkOk⟩
                                                · exact hKPrev i h1 (stepV3_lt_of_succ_ne hi heq)
                                  · ftactic =>
                                      have hsol1 := stepV3_bv64_succ_lt hnsol64 hsolLt
                                      change sc.solids.length - (sol + 1).toNat <
                                        sc.solids.length - sol.toNat
                                      rw [hsol1]; exact stepV3_meas_step hsolLt
                                  · ftactic =>
                                      have hkEnd := stepV3_bv_eq_zext hSc32 hkLe (by assumption)
                                      have hsol1 := stepV3_bv64_succ_lt hnsol64 hsolLt
                                      have hSsSum : sumSh.toNat + so.shellCnt ≤
                                          sc.shells.length :=
                                        (hSumSh.symm ▸ hSsEq.symm) ▸ hShRng
                                      have hSum1 : (sumSh +
                                          BitVec.zeroExtend 64
                                            (BitVec.ofNat 32 so.shellCnt)).toNat =
                                          sumSh.toNat + so.shellCnt := by
                                        rw [stepV3_bv64_add_toNat (by
                                          rw [stepV3_bv32_zext64_toNat _ hSc32]
                                          exact Nat.lt_of_le_of_lt hSsSum hnsh64),
                                          stepV3_bv32_zext64_toNat _ hSc32]
                                      refine ⟨rfl, by rw [hsol1]; exact hsolLt, ?_,
                                        by rw [hSum1]; exact hSsSum, fun j hj hjs => ?_⟩
                                      · rw [hSum1, hsol1]; unfold stepV3SumSolidShells
                                        rw [hSumSh, stepV3GetD_eq_getElem sc.solids sol.toNat
                                          hsolLt]
                                      · rw [hsol1] at hjs
                                        by_cases heq : j = sol.toNat
                                        · subst heq
                                          exact ⟨hSoidOk, hScPos, hSsEq, hShRng, hOutSol,
                                            hOutVoid, fun i h1 hi => hKPrev i h1 (hkEnd ▸ hi)⟩
                                        · exact hSolPrev j hj (stepV3_lt_of_succ_ne hjs heq)
              · ftactic =>
                  have hsolEnd := stepV3_bv_eq_of_not_lt hsolLe (by assumption) hnsol64
                  rw [hsolEnd] at hSumSh
                  exact stepV3_fail_fs hHold fun hFS => by
                    have hne : sumSh ≠ BitVec.ofNat 64 sc.shells.length := by assumption
                    apply hne; apply BitVec.eq_of_toNat_eq
                    rw [hSumSh, stepV3_bv64_ofNat_toNat hnsh64, hFS.2.2.2.2.2]
              · ftactic =>
                  have hsolEnd := stepV3_bv_eq_of_not_lt hsolLe (by assumption) hnsol64
                  rw [hsolEnd] at hSumSh
                  have hSumShOk :
                      stepV3SumSolidShells sc.solids sc.solids.length = sc.shells.length := by
                    have h1 := congrArg BitVec.toNat
                      (by assumption : sumSh = BitVec.ofNat 64 sc.shells.length)
                    rwa [hSumSh, stepV3_bv64_ofNat_toNat hnsh64] at h1
                  exact hHold.val 1#64 (Or.inl rfl)
                    (fun _ => ⟨hFO.1, hFO.2, hShellsOk, hSumFOk,
                      fun j hj => hSolPrev j hj (hsolEnd ▸ hj), hSumShOk⟩)
                    (fun h => absurd h (by decide))

#assert_std3 stepV3_wp_call_validate_counts_verts
#assert_std3 stepV3_wp_call_validate_edges_pcurves
#assert_std3 stepV3_wp_call_validate_faces
#assert_std3 stepV3_wp_call_validate_shells_solids
#assert_std3 stepV3_bv64_eq_zero_nat
#assert_std3 stepV3_bv64_succ_lt
#assert_std3 stepV3_zext_eq_iff
#assert_std3 stepV3_zext_eq_zext_iff
#assert_std3 stepV3_zext_lt_ofNat
#assert_std3 stepV3_zext_ge_ofNat
#assert_std3 stepV3_zext_gt_ofNat
#assert_std3 stepV3_zext_range_gt
#assert_std3 stepV3_zext_range_le
#assert_std3 stepV3_zext_le_const
#assert_std3 stepV3_zext_gt_const
#assert_std3 stepV3_zext_pos_of_ne0
#assert_std3 stepV3_bv_lt_ofNat
#assert_std3 stepV3_bv_eq_of_not_lt
#assert_std3 stepV3_bv_lt_zext
#assert_std3 stepV3_bv_eq_zext
#assert_std3 stepV3_meas_step
#assert_std3 stepV3_lt_of_succ_ne
#assert_std3 stepV3_lt64_of_le_max
#assert_std3 stepV3_lt64_of_lt32
#assert_std3 stepV3_lt64_of_lt57
#assert_std3 stepV3_lt64_of_lt56
#assert_std3 stepV3_lt64_of_lt54
#assert_std3 stepV3_lt64_of_lt53
#assert_std3 stepV3_not_lt_bv0
#assert_std3 stepV3_add_lt_of_le
#assert_std3 stepV3_pos_of_lt
#assert_std3 stepV3_lt_of_le_pos
#assert_std3 stepV3_wp_group_jump
#assert_std3 brep_stepv3_validate_counts_verts_wp
#assert_std3 brep_stepv3_validate_edges_pcurves_wp
#assert_std3 brep_stepv3_validate_faces_wp
#assert_std3 brep_stepv3_validate_shells_solids_wp

end LeanQbe.T.Examples.BRep.Proofs
