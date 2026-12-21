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
public import LeanQbe.T.Examples.BRep.Proofs.StepExportV3Validate2Wp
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
# FrameCalc V2.10 Validator WP Proofs — Part 3 (`StepExportV3Validate3Wp.lean`)

Verifies functions `21`–`22` (`validate_loops`, `validate_twins`) and exports reusable call
combinators (`<= std3`, `0 sorry`, `100%` `#assert_std3`, FrameCalc V2.10).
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

/-! ## 1. Reusable Call Combinators & Loop/Twin Memory Helpers -/

public theorem stepV3_wp_call_validate_loops {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aDesc : Arg Val i64} {descPtr : BitVec 64} {sc : StepV3SceneModel} {R : Mem 64 → Prop}
    {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_validate_loops" brepStepV3ValidateLoopsSpec)
    (hFS : StepV3FacesShellsValid sc) (hm : (StepV3SceneLiveAt descPtr sc ⋆ R) m)
    (hDesc : aDesc.val = descPtr := by rfl)
    (hk : ∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3LoopsOnlyValid sc) → (rc = 6#64 → ¬ StepV3LoopsTwinsValid sc) →
      wp Γ Q X (k (rc, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i64])
      "brep_stepv3_validate_loops" (aDesc, PUnit.unit) k) m := by
  refine ⟨fun (rc, _) m' => m' = m ∧ (rc = 1#64 ∨ rc = 6#64) ∧
      (rc = 1#64 → StepV3LoopsOnlyValid sc) ∧ (rc = 6#64 → ¬ StepV3LoopsTwinsValid sc), X, ?_,
    fun (rc, _) _ ⟨hm', hD, hO, hF⟩ => hm' ▸ hk rc hD hO hF, fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepV3ValidateLoopsSpec, vals]; rw [hDesc]
  exact ⟨sc, R, hFS, hm, fun rc hD hO hF => ⟨rfl, hD, hO, hF⟩⟩

public theorem stepV3_wp_call_validate_twins {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aDesc : Arg Val i64} {descPtr : BitVec 64} {sc : StepV3SceneModel} {R : Mem 64 → Prop}
    {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_validate_twins" brepStepV3ValidateTwinsSpec)
    (hFS : StepV3FacesShellsValid sc) (hLO : StepV3LoopsOnlyValid sc)
    (hm : (StepV3SceneLiveAt descPtr sc ⋆ R) m) (hDesc : aDesc.val = descPtr := by rfl)
    (hk : ∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3LoopsTwinsValid sc) → (rc = 6#64 → ¬ StepV3LoopsTwinsValid sc) →
      wp Γ Q X (k (rc, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i64])
      "brep_stepv3_validate_twins" (aDesc, PUnit.unit) k) m := by
  refine ⟨fun (rc, _) m' => m' = m ∧ (rc = 1#64 ∨ rc = 6#64) ∧
      (rc = 1#64 → StepV3LoopsTwinsValid sc) ∧ (rc = 6#64 → ¬ StepV3LoopsTwinsValid sc), X, ?_,
    fun (rc, _) _ ⟨hm', hD, hO, hF⟩ => hm' ▸ hk rc hD hO hF, fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepV3ValidateTwinsSpec, vals]; rw [hDesc]
  exact ⟨sc, R, hFS, hLO, hm, fun rc hD hO hF => ⟨rfl, hD, hO, hF⟩⟩

private theorem stepV3_range_filter_succ (n : Nat) (p : Nat → Bool) :
    ((List.range (n + 1)).filter p).length =
      ((List.range n).filter p).length + (if p n = true then 1 else 0) := by
  rw [List.range_succ, List.filter_append, List.length_append]
  cases hp : p n <;> simp [List.filter, hp]

private theorem stepV3_scene_loops_fields {descPtr : BitVec 64} {sc : StepV3SceneModel}
    {m : Mem 64} (hLive : StepV3SceneLiveAt descPtr sc m) :
    ∃ eP hP lP fP : BitVec 64,
      loadVal m i64 (descPtr + 80#64) = some eP ∧
      loadVal m i64 (descPtr + 88#64) = some (BitVec.ofNat 64 sc.edges.length) ∧
      loadVal m i64 (descPtr + 96#64) = some hP ∧
      loadVal m i64 (descPtr + 104#64) = some (BitVec.ofNat 64 sc.hes.length) ∧
      loadVal m i64 (descPtr + 112#64) = some lP ∧
      loadVal m i64 (descPtr + 120#64) = some (BitVec.ofNat 64 sc.loops.length) ∧
      loadVal m i64 (descPtr + 128#64) = some fP ∧
      loadVal m i64 (descPtr + 136#64) = some (BitVec.ofNat 64 sc.faces.length) ∧
      StepV3EdgeArrayAt eP sc.edges m ∧ StepV3HeArrayAt hP sc.hes m ∧
      StepV3LoopArrayAt lP sc.loops m ∧ StepV3FaceArrayAt fP sc.faces m := by
  rcases hLive with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, eP, hP, lP, fP, _, _,
    _, _, _, _, _, _, _, _, _, _, leP, lne, lhP, lnh, llP, lnl, lfP, lnf, _, _, _, _, _,
    _, _, _, _, _, hEa, hHa, hLa, hFa, _, _⟩,
    ⟨_, _, _, _, _, eP', hP', lP', fP', _, _,
    _, _, _, _, _, _, _, _, _, _, le', heNe, lh', hhNe, ll', hlNe, lf', hfNe, _, _, _, _⟩⟩
  have heEq : eP = eP' := Option.some.inj (leP.symm.trans le')
  have hhEq : hP = hP' := Option.some.inj (lhP.symm.trans lh')
  have hlEq : lP = lP' := Option.some.inj (llP.symm.trans ll')
  have hfEq : fP = fP' := Option.some.inj (lfP.symm.trans lf')
  exact ⟨eP, hP, lP, fP, leP, lne, lhP, lnh, llP, lnl, lfP, lnf,
    hEa (heEq ▸ heNe), hHa (hhEq ▸ hhNe), hLa (hlEq ▸ hlNe), hFa (hfEq ▸ hfNe)⟩

private theorem stepV3_scene_twins_fields {descPtr : BitVec 64} {sc : StepV3SceneModel}
    {m : Mem 64} (hLive : StepV3SceneLiveAt descPtr sc m) :
    ∃ eP hP : BitVec 64,
      loadVal m i64 (descPtr + 80#64) = some eP ∧
      loadVal m i64 (descPtr + 88#64) = some (BitVec.ofNat 64 sc.edges.length) ∧
      loadVal m i64 (descPtr + 96#64) = some hP ∧
      loadVal m i64 (descPtr + 104#64) = some (BitVec.ofNat 64 sc.hes.length) ∧
      loadVal m i64 (descPtr + 120#64) = some (BitVec.ofNat 64 sc.loops.length) ∧
      loadVal m i64 (descPtr + 152#64) = some (BitVec.ofNat 64 sc.shells.length) ∧
      StepV3EdgeArrayAt eP sc.edges m ∧ StepV3HeArrayAt hP sc.hes m := by
  rcases hLive with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, eP, hP, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, leP, lne, lhP, lnh, _, lnl, _, _, _, lnsh, _, _, _,
    _, _, _, _, _, hEa, hHa, _, _, _, _⟩,
    ⟨_, _, _, _, _, eP', hP', _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, le', heNe, lh', hhNe, _, _, _, _, _, _, _, _⟩⟩
  have heEq : eP = eP' := Option.some.inj (leP.symm.trans le')
  have hhEq : hP = hP' := Option.some.inj (lhP.symm.trans lh')
  exact ⟨eP, hP, leP, lne, lhP, lnh, lnl, lnsh, hEa (heEq ▸ heNe), hHa (hhEq ▸ hhNe)⟩

private theorem stepV3_loop_fid_io_bv {lP lsBv k : BitVec 64} {lps : List StepV3LoopModel}
    {m : Mem 64} {ls : Nat} (hLs : lsBv.toNat = ls) (hLa : StepV3LoopArrayAt lP lps m)
    (hIdx : ls + k.toNat < lps.length) :
    let lp := lps.getD (ls + k.toNat) default
    lp.isOuter < 2 ^ 32 ∧ lp.faceId < 2 ^ 32 ∧
    loadVal m i32 (lP + (lsBv + k) * 16#64 + 8#64) = some (BitVec.ofNat 32 lp.isOuter) ∧
    loadVal m i32 (lP + (lsBv + k) * 16#64 + 12#64) = some (BitVec.ofNat 32 lp.faceId) := by
  have hAdd : (lsBv + k).toNat = ls + k.toNat := by
    rw [stepV3_bv64_add_toNat (by have := hLa.1; omega)]; omega
  have hL := hLa.2 (ls + k.toNat) hIdx
  have hA : lP + BitVec.ofNat 64 (16 * (ls + k.toNat)) = lP + (lsBv + k) * 16#64 := by
    rw [← hAdd, ← stepV3_bv64_mul_eq lP (lsBv + k) 16]
  rw [hA] at hL; rw [stepV3GetD_eq_getElem lps _ hIdx]
  exact ⟨hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2⟩

private theorem stepV3_face_sh_at_zext {fP : BitVec 64} {fcs : List StepV3FaceModel} {m : Mem 64}
    {fid : Nat} (hFid32 : fid < 2 ^ 32) (hFa : StepV3FaceArrayAt fP fcs m)
    (hLt : fid < fcs.length) :
    let fc := fcs.getD fid default
    fc.shellId < 2 ^ 32 ∧
    loadVal m i32 (fP + BitVec.zeroExtend 64 (BitVec.ofNat 32 fid) * 128#64 + 4#64) =
      some (BitVec.ofNat 32 fc.shellId) := by
  have hF := hFa.2 fid hLt
  have hA : fP + BitVec.ofNat 64 (128 * fid) =
      fP + BitVec.zeroExtend 64 (BitVec.ofNat 32 fid) * 128#64 := by
    have hZ := stepV3_bv32_zext64_toNat fid hFid32
    simpa [hZ] using
      (stepV3_bv64_mul_eq fP (BitVec.zeroExtend 64 (BitVec.ofNat 32 fid)) 128).symm
  rw [hA] at hF; rw [stepV3GetD_eq_getElem fcs fid hLt]
  exact ⟨hF.2.1, hF.2.2.2.2.2.2.2.2.2.1⟩

private theorem stepV3_he_at_bv {hP idxBv : BitVec 64} {hs : List StepV3HeModel} {m : Mem 64}
    {idx : Nat} (hIdxEq : idxBv.toNat = idx) (hHa : StepV3HeArrayAt hP hs m)
    (hLt : idx < hs.length) :
    let he := hs.getD idx default
    he.geomEdgeId < 2 ^ 32 ∧ he.sense < 2 ^ 32 ∧ he.loopId < 2 ^ 32 ∧
    he.twin < 2 ^ 32 ∧ he.next < 2 ^ 32 ∧ he.prev < 2 ^ 32 ∧ he.shellId < 2 ^ 32 ∧
    loadVal m i32 (hP + idxBv * 32#64) = some (BitVec.ofNat 32 he.geomEdgeId) ∧
    loadVal m i32 (hP + idxBv * 32#64 + 4#64) = some (BitVec.ofNat 32 he.sense) ∧
    loadVal m i32 (hP + idxBv * 32#64 + 8#64) = some (BitVec.ofNat 32 he.loopId) ∧
    loadVal m i32 (hP + idxBv * 32#64 + 12#64) = some (BitVec.ofNat 32 he.twin) ∧
    loadVal m i32 (hP + idxBv * 32#64 + 16#64) = some (BitVec.ofNat 32 he.next) ∧
    loadVal m i32 (hP + idxBv * 32#64 + 20#64) = some (BitVec.ofNat 32 he.prev) ∧
    loadVal m i32 (hP + idxBv * 32#64 + 24#64) = some (BitVec.ofNat 32 he.shellId) := by
  have hH := hHa.2 idx hLt
  have hA : hP + BitVec.ofNat 64 (32 * idx) = hP + idxBv * 32#64 := by
    rw [← hIdxEq, ← stepV3_bv64_mul_eq hP idxBv 32]
  rw [hA] at hH; rw [stepV3GetD_eq_getElem hs idx hLt]; exact hH

private theorem stepV3_edge_verts_at_zext {eP : BitVec 64} {es : List StepV3EdgeModel} {m : Mem 64}
    {eid : Nat} (hE32 : eid < 2 ^ 32) (hEa : StepV3EdgeArrayAt eP es m) (hLt : eid < es.length) :
    let ed := es.getD eid default
    ed.vStart < 2 ^ 32 ∧ ed.vEnd < 2 ^ 32 ∧ ed.hePos < 2 ^ 32 ∧ ed.heNeg < 2 ^ 32 ∧
    loadVal m i32 (eP + BitVec.zeroExtend 64 (BitVec.ofNat 32 eid) * 144#64 + 8#64) =
      some (BitVec.ofNat 32 ed.vStart) ∧
    loadVal m i32 (eP + BitVec.zeroExtend 64 (BitVec.ofNat 32 eid) * 144#64 + 12#64) =
      some (BitVec.ofNat 32 ed.vEnd) ∧
    loadVal m i32 (eP + BitVec.zeroExtend 64 (BitVec.ofNat 32 eid) * 144#64 + 16#64) =
      some (BitVec.ofNat 32 ed.hePos) ∧
    loadVal m i32 (eP + BitVec.zeroExtend 64 (BitVec.ofNat 32 eid) * 144#64 + 20#64) =
      some (BitVec.ofNat 32 ed.heNeg) := by
  have hE := hEa.2 eid hLt
  have hA : eP + BitVec.ofNat 64 (144 * eid) =
      eP + BitVec.zeroExtend 64 (BitVec.ofNat 32 eid) * 144#64 := by
    have hZ := stepV3_bv32_zext64_toNat eid hE32
    simpa [hZ] using
      (stepV3_bv64_mul_eq eP (BitVec.zeroExtend 64 (BitVec.ofNat 32 eid)) 144).symm
  rw [hA] at hE; rw [stepV3GetD_eq_getElem es eid hLt]
  rcases hE with ⟨_, _, hVs, hVe, hHp, hHn, _, _, _, _, _, _, _, _, _,
    _, _, lVs, lVe, lHp, lHn, _⟩
  exact ⟨hVs, hVe, hHp, hHn, lVs, lVe, lHp, lHn⟩

private theorem stepV3_fail_lo {sc : StepV3SceneModel} {m : Mem 64} {Q : Cont [i64]}
    (hHold : StepV3HoldQ (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3LoopsOnlyValid sc) → (rc = 6#64 → ¬ StepV3LoopsTwinsValid sc) →
      Q (rc, PUnit.unit) m)) (hNot : ¬ StepV3LoopsTwinsValid sc) : Q (6#64, PUnit.unit) m :=
  hHold.val 6#64 (Or.inr rfl) (fun h => absurd h (by decide)) (fun _ => hNot)

private theorem stepV3_fail_lo_ne {sc : StepV3SceneModel} {m : Mem 64} {Q : Cont [i64]}
    {x : Nat} {c : BitVec 64}
    (hHold : StepV3HoldQ (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3LoopsOnlyValid sc) → (rc = 6#64 → ¬ StepV3LoopsTwinsValid sc) →
      Q (rc, PUnit.unit) m))
    (hx : x < 2 ^ 32) (h : BitVec.zeroExtend 64 (BitVec.ofNat 32 x) ≠ c)
    (hReq : StepV3LoopsTwinsValid sc → x = c.toNat) : Q (6#64, PUnit.unit) m :=
  stepV3_fail_lo hHold fun hLT => h ((stepV3_zext_eq_iff hx).mpr (hReq hLT))

private theorem stepV3_not_pos_zext0 {x : Nat} (hx : x < 2 ^ 32)
    (h0 : BitVec.zeroExtend 64 (BitVec.ofNat 32 x) = 0#64) (h1 : 1 ≤ x) : False := by
  have h := (stepV3_zext_eq_iff hx (c := 0#64)).mp h0; change x = 0 at h; omega

private theorem stepV3_hnext_lt {hs hc k nh : Nat} (hRng : hs + hc ≤ nh) (hk : k < hc) :
    hs + (if k + 1 < hc then k + 1 else 0) < nh := by split <;> omega

private theorem stepV3_hnext_succ {hs hc nh : Nat} {k : BitVec 64} (hHs32 : hs < 2 ^ 32)
    (hRng : hs + hc ≤ nh) (hnh : nh < 2 ^ 64) (hlt : k.toNat + 1 < hc) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 hs) + k + 1).toNat =
      hs + (if k.toNat + 1 < hc then k.toNat + 1 else 0) := by
  have hZ := stepV3_bv32_zext64_toNat hs hHs32
  have h1 : (BitVec.zeroExtend 64 (BitVec.ofNat 32 hs) + k).toNat = hs + k.toNat := by
    rw [stepV3_bv64_add_toNat (by rw [hZ]; omega), hZ]
  rw [stepV3_bv64_add_toNat (by rw [h1]; change hs + k.toNat + 1 < 2 ^ 64; omega), h1,
    ite_eq_left hlt]; change hs + k.toNat + 1 = _; omega

private theorem stepV3_he_edge_sense_at_bv {hP idxBv : BitVec 64} {hs : List StepV3HeModel}
    {m : Mem 64} {idx : Nat} (hIdxEq : idxBv.toNat = idx) (hHa : StepV3HeArrayAt hP hs m)
    (hLt : idx < hs.length) :
    let he := hs.getD idx default
    he.geomEdgeId < 2 ^ 32 ∧ he.sense < 2 ^ 32 ∧
    loadVal m i32 (hP + idxBv * 32#64) = some (BitVec.ofNat 32 he.geomEdgeId) ∧
    loadVal m i32 (hP + idxBv * 32#64 + 4#64) = some (BitVec.ofNat 32 he.sense) := by
  have ⟨h1, h2, _, _, _, _, _, l1, l2, _⟩ := stepV3_he_at_bv hIdxEq hHa hLt
  exact ⟨h1, h2, l1, l2⟩

private theorem stepV3_edge_vsv_at_zext {eP : BitVec 64} {es : List StepV3EdgeModel} {m : Mem 64}
    {eid : Nat} (hE32 : eid < 2 ^ 32) (hEa : StepV3EdgeArrayAt eP es m) (hLt : eid < es.length) :
    let ed := es.getD eid default
    ed.vStart < 2 ^ 32 ∧ ed.vEnd < 2 ^ 32 ∧
    loadVal m i32 (eP + BitVec.zeroExtend 64 (BitVec.ofNat 32 eid) * 144#64 + 8#64) =
      some (BitVec.ofNat 32 ed.vStart) ∧
    loadVal m i32 (eP + BitVec.zeroExtend 64 (BitVec.ofNat 32 eid) * 144#64 + 12#64) =
      some (BitVec.ofNat 32 ed.vEnd) := by
  have ⟨h1, h2, _, _, l1, l2, _, _⟩ := stepV3_edge_verts_at_zext hE32 hEa hLt
  exact ⟨h1, h2, l1, l2⟩

private theorem stepV3_fail_lo_he_ge {sc : StepV3SceneModel} {m : Mem 64} {Q : Cont [i64]}
    {hIdx : Nat} (hHold : StepV3HoldQ (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3LoopsOnlyValid sc) → (rc = 6#64 → ¬ StepV3LoopsTwinsValid sc) →
      Q (rc, PUnit.unit) m))
    (hGe : sc.edges.length % 2 ^ 64 ≤ (sc.hes.getD hIdx default).geomEdgeId % 2 ^ 32 % 2 ^ 64)
    (hE32 : (sc.hes.getD hIdx default).geomEdgeId < 2 ^ 32) (hne64 : sc.edges.length < 2 ^ 64)
    (hLt : hIdx < sc.hes.length) : Q (6#64, PUnit.unit) m :=
  stepV3_fail_lo hHold fun hLT =>
    Nat.not_lt_of_ge (stepV3_zext_ge_ofNat hGe hE32 hne64)
      (stepV3GetD_eq_getElem sc.hes hIdx hLt ▸ (hLT.2.2.2.2.2 hIdx hLt).1)

private theorem stepV3_fail_lo_he_gt1 {sc : StepV3SceneModel} {m : Mem 64} {Q : Cont [i64]}
    {hIdx : Nat} (hHold : StepV3HoldQ (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3LoopsOnlyValid sc) → (rc = 6#64 → ¬ StepV3LoopsTwinsValid sc) →
      Q (rc, PUnit.unit) m))
    (hGt : (1#64 : BitVec 64).toNat < (sc.hes.getD hIdx default).sense % 2 ^ 32 % 2 ^ 64)
    (hS32 : (sc.hes.getD hIdx default).sense < 2 ^ 32)
    (hLt : hIdx < sc.hes.length) : Q (6#64, PUnit.unit) m :=
  stepV3_fail_lo hHold fun hLT =>
    Nat.not_le_of_gt (stepV3_zext_gt_const (c := 1#64) hGt hS32)
      (stepV3GetD_eq_getElem sc.hes hIdx hLt ▸ (hLT.2.2.2.2.2 hIdx hLt).2.1)

private theorem stepV3_out_cnt_step_eq1 {lps : List StepV3LoopModel} {ls lc : Nat}
    {oc k : BitVec 64} (hLc32 : lc < 2 ^ 32) (hkLt : k.toNat < lc)
    (hOcEq : oc.toNat = ((List.range k.toNat).filter fun i =>
      (lps.getD (ls + i) default).isOuter == 1).length)
    (hOcLe : oc.toNat ≤ k.toNat) (hIo1 : (lps.getD (ls + k.toNat) default).isOuter = 1) :
    (oc + 1).toNat = ((List.range (k.toNat + 1)).filter fun i =>
      (lps.getD (ls + i) default).isOuter == 1).length ∧ (oc + 1).toNat ≤ k.toNat + 1 := by
  have hOc1 : (oc + 1).toNat = oc.toNat + 1 := stepV3_bv64_add_toNat (by
    have h32 := stepV3_lt64_of_lt32 hLc32; change oc.toNat + 1 < 2 ^ 64; omega)
  refine ⟨?_, by rw [hOc1]; exact Nat.add_le_add_right hOcLe 1⟩
  rw [hOc1, hOcEq, stepV3_range_filter_succ]; simp only [hIo1, beq_self_eq_true, ↓reduceIte]

private theorem stepV3_out_cnt_step_ne1 {lps : List StepV3LoopModel} {ls : Nat}
    {oc k : BitVec 64}
    (hOcEq : oc.toNat = ((List.range k.toNat).filter fun i =>
      (lps.getD (ls + i) default).isOuter == 1).length)
    (hOcLe : oc.toNat ≤ k.toNat) (hIoNe1 : (lps.getD (ls + k.toNat) default).isOuter ≠ 1) :
    oc.toNat = ((List.range (k.toNat + 1)).filter fun i =>
      (lps.getD (ls + i) default).isOuter == 1).length ∧ oc.toNat ≤ k.toNat + 1 := by
  refine ⟨?_, Nat.le_succ_of_le hOcLe⟩
  rw [hOcEq, stepV3_range_filter_succ]
  simp only [beq_iff_eq, hIoNe1, ↓reduceIte, Nat.add_zero]

private theorem stepV3_sum_zext_toNat {s : BitVec 64} {c n : Nat} (hC32 : c < 2 ^ 32)
    (hRng : s.toNat + c ≤ n) (hn64 : n < 2 ^ 64) :
    (s + BitVec.zeroExtend 64 (BitVec.ofNat 32 c)).toNat = s.toNat + c := by
  rw [stepV3_bv64_add_toNat (by
    rw [stepV3_bv32_zext64_toNat _ hC32]; exact Nat.lt_of_le_of_lt hRng hn64),
    stepV3_bv32_zext64_toNat _ hC32]

private theorem stepV3_hnext_ge {hs hc : Nat} {k : BitVec 64} (hHs32 : hs < 2 ^ 32)
    (hHc32 : hc < 2 ^ 32) (hk1 : (k + 1).toNat = k.toNat + 1)
    (h : ¬ (k + 1).toNat < hc % 2 ^ 32 % 2 ^ 64) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 hs)).toNat =
      hs + (if k.toNat + 1 < hc then k.toNat + 1 else 0) := by
  have hge : ¬ k.toNat + 1 < hc := by
    rw [Nat.mod_eq_of_lt hHc32, Nat.mod_eq_of_lt (stepV3_lt64_of_lt32 hHc32), hk1] at h; exact h
  rw [stepV3_bv32_zext64_toNat hs hHs32, ite_eq_right hge, Nat.add_zero]

private theorem stepV3_wp_check_he_vtx_closure {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {h1 h2 h3 : Ty.bool = i64.mask}
    {eP kBv : BitVec 64} {J : Cont [i64]} {sc : StepV3SceneModel} {h0 h1i : Nat}
    (hS032 : (sc.hes.getD h0 default).sense < 2 ^ 32)
    (hS132 : (sc.hes.getD h1i default).sense < 2 ^ 32)
    (hVs032 : (sc.edges.getD (sc.hes.getD h0 default).geomEdgeId default).vStart < 2 ^ 32)
    (hVe032 : (sc.edges.getD (sc.hes.getD h0 default).geomEdgeId default).vEnd < 2 ^ 32)
    (hVs132 : (sc.edges.getD (sc.hes.getD h1i default).geomEdgeId default).vStart < 2 ^ 32)
    (hVe132 : (sc.edges.getD (sc.hes.getD h1i default).geomEdgeId default).vEnd < 2 ^ 32)
    (lVe0 : loadVal m i32 (eP + BitVec.zeroExtend 64
      (BitVec.ofNat 32 (sc.hes.getD h0 default).geomEdgeId) * 144#64 + 12#64) =
      some (BitVec.ofNat 32 (sc.edges.getD (sc.hes.getD h0 default).geomEdgeId default).vEnd))
    (lVs1 : loadVal m i32 (eP + BitVec.zeroExtend 64
      (BitVec.ofNat 32 (sc.hes.getD h1i default).geomEdgeId) * 144#64 + 8#64) =
      some (BitVec.ofNat 32 (sc.edges.getD (sc.hes.getD h1i default).geomEdgeId default).vStart))
    (lVe1 : loadVal m i32 (eP + BitVec.zeroExtend 64
      (BitVec.ofNat 32 (sc.hes.getD h1i default).geomEdgeId) * 144#64 + 12#64) =
      some (BitVec.ofNat 32 (sc.edges.getD (sc.hes.getD h1i default).geomEdgeId default).vEnd))
    (hFail : stepV3HeEndVert sc h0 ≠ stepV3HeStartVert sc h1i → Q (6#64, ()) m)
    (hOk : stepV3HeEndVert sc h0 = stepV3HeStartVert sc h1i → J (kBv + 1#64, ()) m) :
    let e0Bv := BitVec.zeroExtend 64 (BitVec.ofNat 32 (sc.hes.getD h0 default).geomEdgeId)
    let s0Bv := BitVec.zeroExtend 64 (BitVec.ofNat 32 (sc.hes.getD h0 default).sense)
    let e1Bv := BitVec.zeroExtend 64 (BitVec.ofNat 32 (sc.hes.getD h1i default).geomEdgeId)
    let s1Bv := BitVec.zeroExtend 64 (BitVec.ofNat 32 (sc.hes.getD h1i default).sense)
    let vs0Bv := BitVec.zeroExtend 64
      (BitVec.ofNat 32 (sc.edges.getD (sc.hes.getD h0 default).geomEdgeId default).vStart)
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun _ => Blocks.cons (fun p =>
          .let_ (Op.mk (sig := [i64, i64]) (.mul i64) (Arg.var e1Bv, Arg.imm 144, ())) fun p1 =>
          .let_ (Op.mk (sig := [i64, i64]) (.add i64) (Arg.var eP, Arg.var p1.1, ())) fun p2 =>
          .let_ (Op.mk (sig := [i64, i64]) (.add i64) (Arg.var p2.1, Arg.imm 12, ())) fun p3 =>
          .load i32 (Arg.var p3.1) fun ld =>
          .let_ (Op.mk (sig := [i32]) (.zext 32 64) (Arg.var ld, ())) fun p4 =>
          .group (sig := [[i64]])
            (fun _ => Blocks.cons (fun p5 =>
              .let_ (Op.mk (sig := [i64, i64]) (.cmp .ne i64 .bool h1)
                (Arg.var p.1, Arg.var p5.1, ())) fun pc =>
              .jnz (Arg.var pc.1) (.ret (Arg.imm 6, ()))
                (.let_ (Op.mk (sig := [i64, i64]) (.add i64) (Arg.var kBv, Arg.imm 1, ())) fun pk =>
                  .jump J (Arg.var pk.1, ()))) Blocks.nil)
            fun Js2 =>
            .let_ (Op.mk (sig := [i64, i64]) (.cmp .ne i64 .bool h2)
              (Arg.var s1Bv, Arg.imm 0, ())) fun pc =>
            .jnz (Arg.var pc.1)
              (.let_ (Op.mk (sig := [i64, i64]) (.mul i64)
                 (Arg.var e1Bv, Arg.imm 144, ())) fun q1 =>
               .let_ (Op.mk (sig := [i64, i64]) (.add i64) (Arg.var eP, Arg.var q1.1, ())) fun q2 =>
               .let_ (Op.mk (sig := [i64, i64]) (.add i64) (Arg.var q2.1, Arg.imm 8, ())) fun q3 =>
               .load i32 (Arg.var q3.1) fun ld =>
               .let_ (Op.mk (sig := [i32]) (.zext 32 64) (Arg.var ld, ())) fun q4 =>
               .jump Js2.1 (Arg.var q4.1, ()))
              (.jump Js2.1 (Arg.var p4.1, ()))) Blocks.nil)
        fun Js1 =>
        .let_ (Op.mk (sig := [i64, i64]) (.cmp .ne i64 .bool h3)
          (Arg.var s0Bv, Arg.imm 0, ())) fun pc =>
        .jnz (Arg.var pc.1)
          (.let_ (Op.mk (sig := [i64, i64]) (.mul i64) (Arg.var e0Bv, Arg.imm 144, ())) fun r1 =>
           .let_ (Op.mk (sig := [i64, i64]) (.add i64) (Arg.var eP, Arg.var r1.1, ())) fun r2 =>
           .let_ (Op.mk (sig := [i64, i64]) (.add i64) (Arg.var r2.1, Arg.imm 12, ())) fun r3 =>
           .load i32 (Arg.var r3.1) fun ld =>
           .let_ (Op.mk (sig := [i32]) (.zext 32 64) (Arg.var ld, ())) fun r4 =>
           .jump Js1.1 (Arg.var r4.1, ()))
          (.jump Js1.1 (Arg.var vs0Bv, ()))) m := by
  dsimp only
  refine wp_join_state1 (fun x : BitVec 64 => x)
    (fun end0 ml => ml = m ∧ end0.toNat = stepV3HeEndVert sc h0) ?_ ?_
  · intro _ end0 ml ⟨hml, hEnd0⟩; cases hml; clear lVe0 hS032 hVs032 hVe032
    sym =>
      fsteps_nogrp
      ftactic => apply stepV3_wp_load32 lVe1
      fsteps_nogrp
      ftactic =>
        clear lVe1
        refine wp_join_state1 (fun x : BitVec 64 => x)
          (fun st1 ml => ml = m ∧ st1.toNat = stepV3HeStartVert sc h1i) ?_ ?_
        · intro _ st1 ml ⟨hml, hSt1⟩; cases hml; clear lVs1 hS132 hVs132 hVe132
          sym =>
            fsteps_nogrp
            · ftactic =>
                intro hEq; exact (by assumption : end0 ≠ st1)
                  (BitVec.eq_of_toNat_eq (by rw [hEnd0, hSt1, hEq]))
            · ftactic =>
                have h1 := congrArg BitVec.toNat (by assumption : end0 = st1)
                rwa [hEnd0, hSt1] at h1
        · intro _ hJst1
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hs1Ne : (sc.hes.getD h1i default).sense ≠ 0 := fun h0' =>
                  (by assumption : BitVec.zeroExtend 64 _ ≠ 0#64)
                    ((stepV3_zext_eq_iff hS132 (c := 0#64)).mpr h0')
                apply stepV3_wp_load32 lVs1; sym => fsteps_nogrp; ftactic =>
                refine ⟨rfl, ?_⟩; unfold stepV3HeStartVert
                rw [ite_eq_left hs1Ne, stepV3_bv32_zext64_toNat _ hVs132]
            · ftactic =>
                have hs1Eq : (sc.hes.getD h1i default).sense = 0 :=
                  (stepV3_zext_eq_iff hS132 (c := 0#64)).mp (by assumption)
                refine ⟨rfl, ?_⟩; unfold stepV3HeStartVert
                rw [ite_eq_right (fun h => h hs1Eq), stepV3_bv32_zext64_toNat _ hVe132]
  · intro _ hJend0
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hs0Ne : (sc.hes.getD h0 default).sense ≠ 0 := fun h0' =>
            (by assumption : BitVec.zeroExtend 64 _ ≠ 0#64)
              ((stepV3_zext_eq_iff hS032 (c := 0#64)).mpr h0')
          apply stepV3_wp_load32 lVe0; sym => fsteps_nogrp; ftactic =>
          refine ⟨rfl, ?_⟩; unfold stepV3HeEndVert
          rw [ite_eq_left hs0Ne, stepV3_bv32_zext64_toNat _ hVe032]
      · ftactic =>
          have hs0Eq : (sc.hes.getD h0 default).sense = 0 :=
            (stepV3_zext_eq_iff hS032 (c := 0#64)).mp (by assumption)
          refine ⟨rfl, ?_⟩; unfold stepV3HeEndVert
          rw [ite_eq_right (fun h => h hs0Eq), stepV3_bv32_zext64_toNat _ hVs032]

private theorem stepV3_wp_check_he_e01_vtx {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {h1 h2 h3 h4 h5 h6 h7 : Ty.bool = i64.mask} {eP hP hBv hnBv kBv : BitVec 64}
    {J : Cont [i64]} {sc : StepV3SceneModel} {h0 h1i : Nat}
    (hHold : StepV3HoldQ (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3LoopsOnlyValid sc) → (rc = 6#64 → ¬ StepV3LoopsTwinsValid sc) →
      Q (rc, PUnit.unit) m))
    (hEa : StepV3EdgeArrayAt eP sc.edges m)
    (hne64 : sc.edges.length < 2 ^ 64)
    (hHLt : h0 < sc.hes.length) (hHnLt : h1i < sc.hes.length)
    (hE032 : (sc.hes.getD h0 default).geomEdgeId < 2 ^ 32)
    (hS032 : (sc.hes.getD h0 default).sense < 2 ^ 32)
    (hE132 : (sc.hes.getD h1i default).geomEdgeId < 2 ^ 32)
    (hS132 : (sc.hes.getD h1i default).sense < 2 ^ 32)
    (lE0 : loadVal m i32 (hP + hBv * 32#64) =
      some (BitVec.ofNat 32 (sc.hes.getD h0 default).geomEdgeId))
    (lS0 : loadVal m i32 (hP + hBv * 32#64 + 4#64) =
      some (BitVec.ofNat 32 (sc.hes.getD h0 default).sense))
    (lE1 : loadVal m i32 (hP + hnBv * 32#64) =
      some (BitVec.ofNat 32 (sc.hes.getD h1i default).geomEdgeId))
    (lS1 : loadVal m i32 (hP + hnBv * 32#64 + 4#64) =
      some (BitVec.ofNat 32 (sc.hes.getD h1i default).sense))
    (hFail : StepV3HoldQ (stepV3HeEndVert sc h0 ≠ stepV3HeStartVert sc h1i → Q (6#64, ()) m))
    (hOk : stepV3HeEndVert sc h0 = stepV3HeStartVert sc h1i → J (kBv + 1#64, ()) m) :
    wp Γ Q X
      (.load i32 (Arg.var (hP + hBv * 32#64)) fun ld =>
       .let_ (Op.mk (sig := [i32]) (.zext 32 64) (Arg.var ld, ())) fun p =>
       .let_ (Op.mk (sig := [i64, i64]) (.mul i64) (Arg.var hBv, Arg.imm 32, ())) fun p1 =>
       .let_ (Op.mk (sig := [i64, i64]) (.add i64) (Arg.var hP, Arg.var p1.1, ())) fun p2 =>
       .let_ (Op.mk (sig := [i64, i64]) (.add i64) (Arg.var p2.1, Arg.imm 4, ())) fun p3 =>
       .load i32 (Arg.var p3.1) fun ld =>
       .let_ (Op.mk (sig := [i32]) (.zext 32 64) (Arg.var ld, ())) fun p4 =>
       .let_ (Op.mk (sig := [i64, i64]) (.mul i64) (Arg.var hnBv, Arg.imm 32, ())) fun p5 =>
       .let_ (Op.mk (sig := [i64, i64]) (.add i64) (Arg.var hP, Arg.var p5.1, ())) fun p6 =>
       .load i32 (Arg.var p6.1) fun ld =>
       .let_ (Op.mk (sig := [i32]) (.zext 32 64) (Arg.var ld, ())) fun p7 =>
       .let_ (Op.mk (sig := [i64, i64]) (.mul i64) (Arg.var hnBv, Arg.imm 32, ())) fun p8 =>
       .let_ (Op.mk (sig := [i64, i64]) (.add i64) (Arg.var hP, Arg.var p8.1, ())) fun p9 =>
       .let_ (Op.mk (sig := [i64, i64]) (.add i64) (Arg.var p9.1, Arg.imm 4, ())) fun p10 =>
       .load i32 (Arg.var p10.1) fun ld =>
       .let_ (Op.mk (sig := [i32]) (.zext 32 64) (Arg.var ld, ())) fun p11 =>
       .let_ (Op.mk (sig := [i64, i64]) (.cmp .uge i64 .bool h1)
         (Arg.var p.1, Arg.var (BitVec.ofNat 64 sc.edges.length), ())) fun p12 =>
       .jnz (Arg.var p12.1) (.ret (Arg.imm 6, ()))
         (.let_ (Op.mk (sig := [i64, i64]) (.cmp .uge i64 .bool h2)
           (Arg.var p7.1, Arg.var (BitVec.ofNat 64 sc.edges.length), ())) fun p13 =>
          .jnz (Arg.var p13.1) (.ret (Arg.imm 6, ()))
            (.let_ (Op.mk (sig := [i64, i64]) (.cmp .ugt i64 .bool h3)
              (Arg.var p4.1, Arg.imm 1, ())) fun p14 =>
             .jnz (Arg.var p14.1) (.ret (Arg.imm 6, ()))
               (.let_ (Op.mk (sig := [i64, i64]) (.cmp .ugt i64 .bool h4)
                 (Arg.var p11.1, Arg.imm 1, ())) fun p15 =>
                .jnz (Arg.var p15.1) (.ret (Arg.imm 6, ()))
                  (.let_ (Op.mk (sig := [i64, i64]) (.mul i64)
                     (Arg.var p.1, Arg.imm 144, ())) fun p16 =>
                   .let_ (Op.mk (sig := [i64, i64]) (.add i64)
                     (Arg.var eP, Arg.var p16.1, ())) fun p17 =>
                   .let_ (Op.mk (sig := [i64, i64]) (.add i64)
                     (Arg.var p17.1, Arg.imm 8, ())) fun p18 =>
                   .load i32 (Arg.var p18.1) fun ld =>
                   .let_ (Op.mk (sig := [i32]) (.zext 32 64) (Arg.var ld, ())) fun p19 =>
                   .group (sig := [[i64]])
                     (fun _ => Blocks.cons (fun q =>
                       .let_ (Op.mk (sig := [i64, i64]) (.mul i64)
                         (Arg.var p7.1, Arg.imm 144, ())) fun q1 =>
                       .let_ (Op.mk (sig := [i64, i64]) (.add i64)
                         (Arg.var eP, Arg.var q1.1, ())) fun q2 =>
                       .let_ (Op.mk (sig := [i64, i64]) (.add i64)
                         (Arg.var q2.1, Arg.imm 12, ())) fun q3 =>
                       .load i32 (Arg.var q3.1) fun ld =>
                       .let_ (Op.mk (sig := [i32]) (.zext 32 64) (Arg.var ld, ())) fun q4 =>
                       .group (sig := [[i64]])
                         (fun _ => Blocks.cons (fun q5 =>
                           .let_ (Op.mk (sig := [i64, i64]) (.cmp .ne i64 .bool h5)
                             (Arg.var q.1, Arg.var q5.1, ())) fun pc =>
                           .jnz (Arg.var pc.1) (.ret (Arg.imm 6, ()))
                             (.let_ (Op.mk (sig := [i64, i64]) (.add i64)
                               (Arg.var kBv, Arg.imm 1, ())) fun pk =>
                               .jump J (Arg.var pk.1, ()))) Blocks.nil)
                         fun Js2 =>
                         .let_ (Op.mk (sig := [i64, i64]) (.cmp .ne i64 .bool h6)
                           (Arg.var p11.1, Arg.imm 0, ())) fun pc =>
                         .jnz (Arg.var pc.1)
                           (.let_ (Op.mk (sig := [i64, i64]) (.mul i64)
                              (Arg.var p7.1, Arg.imm 144, ())) fun r1 =>
                            .let_ (Op.mk (sig := [i64, i64]) (.add i64)
                              (Arg.var eP, Arg.var r1.1, ())) fun r2 =>
                            .let_ (Op.mk (sig := [i64, i64]) (.add i64)
                              (Arg.var r2.1, Arg.imm 8, ())) fun r3 =>
                            .load i32 (Arg.var r3.1) fun ld =>
                            .let_ (Op.mk (sig := [i32]) (.zext 32 64) (Arg.var ld, ())) fun r4 =>
                            .jump Js2.1 (Arg.var r4.1, ()))
                           (.jump Js2.1 (Arg.var q4.1, ()))) Blocks.nil)
                     fun Js1 =>
                     .let_ (Op.mk (sig := [i64, i64]) (.cmp .ne i64 .bool h7)
                       (Arg.var p4.1, Arg.imm 0, ())) fun pc =>
                     .jnz (Arg.var pc.1)
                       (.let_ (Op.mk (sig := [i64, i64]) (.mul i64)
                          (Arg.var p.1, Arg.imm 144, ())) fun s1 =>
                        .let_ (Op.mk (sig := [i64, i64]) (.add i64)
                          (Arg.var eP, Arg.var s1.1, ())) fun s2 =>
                        .let_ (Op.mk (sig := [i64, i64]) (.add i64)
                          (Arg.var s2.1, Arg.imm 12, ())) fun s3 =>
                        .load i32 (Arg.var s3.1) fun ld =>
                        .let_ (Op.mk (sig := [i32]) (.zext 32 64) (Arg.var ld, ())) fun s4 =>
                        .jump Js1.1 (Arg.var s4.1, ()))
                       (.jump Js1.1 (Arg.var p19.1, ()))))))) m := by
  sym =>
    ftactic => apply stepV3_wp_load32 lE0
    fsteps_nogrp
    ftactic => apply stepV3_wp_load32 lS0
    fsteps_nogrp
    ftactic => apply stepV3_wp_load32 lE1
    fsteps_nogrp
    ftactic => apply stepV3_wp_load32 lS1
    fsteps_nogrp
    · ftactic => exact stepV3_fail_lo_he_ge hHold (by assumption) hE032 hne64 hHLt
    · ftactic => exact stepV3_fail_lo_he_ge hHold (by assumption) hE132 hne64 hHnLt
    · ftactic => exact stepV3_fail_lo_he_gt1 hHold (by assumption) hS032 hHLt
    · ftactic => exact stepV3_fail_lo_he_gt1 hHold (by assumption) hS132 hHnLt
    ftactic =>
      have hE0Lt := stepV3_zext_lt_ofNat (by assumption) hE032 hne64
      have hE1Lt := stepV3_zext_lt_ofNat (by assumption) hE132 hne64
      have ⟨hVs032, hVe032, lVs0, lVe0⟩ := stepV3_edge_vsv_at_zext hE032 hEa hE0Lt
      have ⟨hVs132, hVe132, lVs1, lVe1⟩ := stepV3_edge_vsv_at_zext hE132 hEa hE1Lt
      clear lE0 lS0 lE1 lS1 hEa hE0Lt hE1Lt hne64 hHLt hHnLt hE032 hE132
      sym =>
        fsteps_nogrp
        ftactic => apply stepV3_wp_load32 lVs0
        fsteps_nogrp
        ftactic =>
          clear lVs0
          exact stepV3_wp_check_he_vtx_closure
            hS032 hS132 hVs032 hVe032 hVs132 hVe132 lVe0 lVs1 lVe1 hFail.val hOk

private theorem stepV3_hprev_pos {hs hc nh : Nat} {k : BitVec 64} (hHs32 : hs < 2 ^ 32)
    (hRng : hs + hc ≤ nh) (hnh : nh < 2 ^ 64) (hk : k.toNat < hc)
    (hPos : (0 : BitVec 64).toNat < k.toNat) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 hs) + k - 1).toNat =
      hs + (if k.toNat = 0 then hc - 1 else k.toNat - 1) := by
  have hZ := stepV3_bv32_zext64_toNat hs hHs32
  have h1 : (BitVec.zeroExtend 64 (BitVec.ofNat 32 hs) + k).toNat = hs + k.toNat := by
    rw [stepV3_bv64_add_toNat (by rw [hZ]; omega), hZ]
  have hp : 0 < k.toNat := hPos
  rw [stepV3_bv64_sub_toNat (by rw [h1]; change 1 ≤ _; omega), h1, ite_eq_right (by omega)]
  change hs + k.toNat - 1 = _; omega

private theorem stepV3_hprev_zero {hs hc nh : Nat} {k : BitVec 64} (hHs32 : hs < 2 ^ 32)
    (hHc32 : hc < 2 ^ 32) (hRng : hs + hc ≤ nh) (hnh : nh < 2 ^ 64) (hPos : 1 ≤ hc)
    (h0 : ¬ (0 : BitVec 64).toNat < k.toNat) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 hs) +
      BitVec.zeroExtend 64 (BitVec.ofNat 32 hc) - 1).toNat =
      hs + (if k.toNat = 0 then hc - 1 else k.toNat - 1) := by
  have hZs := stepV3_bv32_zext64_toNat hs hHs32
  have hZc := stepV3_bv32_zext64_toNat hc hHc32
  have h1 : (BitVec.zeroExtend 64 (BitVec.ofNat 32 hs) +
      BitVec.zeroExtend 64 (BitVec.ofNat 32 hc)).toNat = hs + hc := by
    rw [stepV3_bv64_add_toNat (by rw [hZs, hZc]; omega), hZs, hZc]
  have hk0 : k.toNat = 0 := by change ¬ 0 < k.toNat at h0; omega
  rw [stepV3_bv64_sub_toNat (by rw [h1]; change 1 ≤ _; omega), h1, ite_eq_left hk0]
  change hs + hc - 1 = _; omega

private theorem stepV3_fail_tw {sc : StepV3SceneModel} {m : Mem 64} {Q : Cont [i64]}
    (hHold : StepV3HoldQ (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3LoopsTwinsValid sc) → (rc = 6#64 → ¬ StepV3LoopsTwinsValid sc) →
      Q (rc, PUnit.unit) m)) (hNot : ¬ StepV3LoopsTwinsValid sc) : Q (6#64, PUnit.unit) m :=
  hHold.val 6#64 (Or.inr rfl) (fun h => absurd h (by decide)) (fun _ => hNot)

private theorem stepV3_fail_tw_ne {sc : StepV3SceneModel} {m : Mem 64} {Q : Cont [i64]}
    {x : Nat} {c : BitVec 64}
    (hHold : StepV3HoldQ (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3LoopsTwinsValid sc) → (rc = 6#64 → ¬ StepV3LoopsTwinsValid sc) →
      Q (rc, PUnit.unit) m))
    (hx : x < 2 ^ 32) (h : BitVec.zeroExtend 64 (BitVec.ofNat 32 x) ≠ c)
    (hReq : StepV3LoopsTwinsValid sc → x = c.toNat) : Q (6#64, PUnit.unit) m :=
  stepV3_fail_tw hHold fun hLT => h ((stepV3_zext_eq_iff hx).mpr (hReq hLT))

private theorem stepV3_sub1_sense_toNat {sn : Nat} (hSn32 : sn < 2 ^ 32) (hSn1 : sn ≤ 1) :
    ((1 : BitVec 64) - BitVec.zeroExtend 64 (BitVec.ofNat 32 sn)).toNat = 1 - sn := by
  have hZ := stepV3_bv32_zext64_toNat sn hSn32
  rw [stepV3_bv64_sub_toNat (by rw [hZ]; change sn ≤ 1; exact hSn1), hZ]; rfl

/-! ## 2. Function `21`: `brep_stepv3_validate_loops_wp` -/

private abbrev StepV3FaceLoopsProp (sc : StepV3SceneModel) (j : Nat) (hj : j < sc.faces.length) :
    Prop :=
  let fc := sc.faces[j]'hj
  fc.loopStart = stepV3SumFaceLoops sc.faces j ∧
  (∀ k, k < fc.loopCnt →
    let lp := sc.loops.getD (fc.loopStart + k) default
    lp.faceId = j ∧ lp.isOuter ≤ 1) ∧
  ((List.range fc.loopCnt).filter fun k =>
    (sc.loops.getD (fc.loopStart + k) default).isOuter == 1).length ≤ 1

private abbrev StepV3LoopHesProp (sc : StepV3SceneModel) (j : Nat) (hj : j < sc.loops.length) :
    Prop :=
  let lp := sc.loops[j]'hj
  1 ≤ lp.heCnt ∧ lp.heStart = stepV3SumLoopHes sc.loops j ∧
  lp.heStart + lp.heCnt ≤ sc.hes.length ∧ lp.faceId < sc.faces.length ∧ lp.isOuter ≤ 1 ∧
  ∀ k, k < lp.heCnt →
    let h := lp.heStart + k
    let he := sc.hes.getD h default
    let hNext := lp.heStart + (if k + 1 < lp.heCnt then k + 1 else 0)
    let hPrev := lp.heStart + (if k = 0 then lp.heCnt - 1 else k - 1)
    he.loopId = j ∧ he.shellId = (sc.faces.getD lp.faceId default).shellId ∧
    he.next = hNext ∧ he.prev = hPrev ∧ stepV3HeEndVert sc h = stepV3HeStartVert sc hNext

public theorem brep_stepv3_validate_loops_wp (Γ : Env) :
    ∀ xs m Q X, brepStepV3ValidateLoopsSpec xs m Q X →
      Func.wp Γ brep_stepv3_validate_loops.body xs m Q X := by
  dsimp [brep_stepv3_validate_loops]
  rintro ⟨descPtr, ⟨⟩⟩ m Q X ⟨sc, R, hFS, hm, hQ⟩
  obtain ⟨eP, hP, lP, fP, leP, lne, lhP, lnh, llP, lnl, lfP, lnf, hEa, hHa, hLa, hFa⟩ :=
    stepV3_scene_loops_fields (stepV3SceneLiveAt_in_frame hm)
  have hCnts := hFS.1.1
  have hne64 := stepV3_lt64_of_le_max hCnts.2.2.2.2.2.2.2.2.1
  have hnh64 := stepV3_lt64_of_le_max hCnts.2.2.2.2.2.2.2.2.2.2.1
  have hnl64 := stepV3_lt64_of_le_max hCnts.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnf64 := stepV3_lt64_of_le_max hCnts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hFacesFS := hFS.2.1; clear hCnts hm hFS
  have hHold : StepV3HoldQ (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3LoopsOnlyValid sc) → (rc = 6#64 → ¬ StepV3LoopsTwinsValid sc) →
      Q (rc, PUnit.unit) m) := ⟨hQ⟩
  clear hQ; dsimp only [Func.wp, brep_stepv3_validate_loops_body]
  sym =>
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 leP
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 lhP
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 llP
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 lfP
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 lne
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 lnh
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 lnl
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 lnf
    fsteps_nogrp
    ftactic =>
      clear leP lhP llP lfP lne lnh lnl lnf
      floop_inv
        (inv := fun (sumL, f, ()) ml => ml = m ∧ f.toNat ≤ sc.faces.length ∧
          sumL.toNat = stepV3SumFaceLoops sc.faces f.toNat ∧ sumL.toNat ≤ sc.loops.length ∧
          ∀ (j : Nat) (hj : j < sc.faces.length), j < f.toNat → StepV3FaceLoopsProp sc j hj)
        (μ := fun (_, f, ()) => sc.faces.length - f.toNat)
      · fjump; exact ⟨rfl, Nat.zero_le _, rfl, Nat.zero_le _,
          fun _ _ hj => absurd hj stepV3_not_lt_bv0⟩
      · rename_i ihF hfLe hSumL hSumLLe hFPrev
        sym =>
         fsteps_nogrp
         · ftactic =>
          have hfLt := stepV3_bv_lt_ofNat (by assumption) hnf64
          have hLRngF : (sc.faces[f.toNat]'hfLt).loopStart +
              (sc.faces[f.toNat]'hfLt).loopCnt ≤ sc.loops.length :=
            (hFacesFS f.toNat hfLt).2.2.2.2.1
          have hF := hFa.2 f.toNat hfLt; rw [← stepV3_bv64_mul_eq fP f 128] at hF
          rcases hF with ⟨_, _, _, _, hLs32, hLc32, _, _, _, _, _, _, lLs, lLc, _, _, _⟩
          let fc := sc.faces[f.toNat]'hfLt
          sym =>
            ftactic => apply stepV3_wp_load32 lLs
            fsteps_nogrp
            ftactic => apply stepV3_wp_load32 lLc
            fsteps_nogrp
            · ftactic =>
                exact stepV3_fail_lo_ne hHold hLs32 (by assumption)
                  (fun h => by rw [hSumL]; exact (h.1 f.toNat hfLt).1)
            ftactic =>
              have hLsSum : fc.loopStart = sumL.toNat :=
                (stepV3_zext_eq_iff hLs32).mp (by assumption)
              have hLsEq : fc.loopStart = stepV3SumFaceLoops sc.faces f.toNat := hLsSum.trans hSumL
              clear lLs lLc
              floop_inv
                (inv := fun (oc, k, ()) ml => ml = m ∧ k.toNat ≤ fc.loopCnt ∧
                  oc.toNat = ((List.range k.toNat).filter fun i =>
                    (sc.loops.getD (fc.loopStart + i) default).isOuter == 1).length ∧
                  oc.toNat ≤ k.toNat ∧
                  ∀ i, i < k.toNat →
                    let lp := sc.loops.getD (fc.loopStart + i) default
                    lp.faceId = f.toNat ∧ lp.isOuter ≤ 1)
                (μ := fun (_, k, ()) => fc.loopCnt - k.toNat)
              · fjump; exact ⟨rfl, Nat.zero_le _, rfl, Nat.zero_le _,
                  fun _ hi => absurd hi stepV3_not_lt_bv0⟩
              · rename_i ihK hkLe hOcEq hOcLe hKPrev
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hkLt := stepV3_bv_lt_zext hLc32 (by assumption)
                      have ⟨hIo32, hFid32, lIo, lFid⟩ := stepV3_loop_fid_io_bv
                        (lsBv := BitVec.zeroExtend 64 (BitVec.ofNat 32 fc.loopStart)) (k := k)
                        (stepV3_bv32_zext64_toNat _ hLs32) hLa (stepV3_add_lt_of_le hLRngF hkLt)
                      sym =>
                        ftactic => apply stepV3_wp_load32 lFid
                        fsteps_nogrp
                        ftactic => apply stepV3_wp_load32 lIo
                        fsteps_nogrp
                        · ftactic =>
                            exact stepV3_fail_lo_ne hHold hFid32 (by assumption)
                              (fun h => ((h.1 f.toNat hfLt).2.1 k.toNat hkLt).1)
                        · ftactic =>
                            exact stepV3_fail_lo hHold fun hLT =>
                              Nat.not_le_of_gt
                                (stepV3_zext_gt_const (c := 1#64) (by assumption) hIo32)
                                ((hLT.1 f.toNat hfLt).2.1 k.toNat hkLt).2
                        ftactic =>
                          have hFidOk := (stepV3_zext_eq_iff hFid32).mp (by assumption)
                          have hIoOk : (sc.loops.getD (fc.loopStart + k.toNat) default).isOuter ≤ 1
                              := stepV3_zext_le_const (c := 1#64) (by assumption) hIo32
                          have hk1 := stepV3_bv64_succ_lt (stepV3_lt64_of_lt32 hLc32) hkLt
                          clear lFid lIo hFid32
                          refine wp_join_state1 (fun x : BitVec 64 => x) (fun oc' ml => ml = m ∧
                            oc'.toNat = ((List.range (k.toNat + 1)).filter fun i =>
                              (sc.loops.getD (fc.loopStart + i) default).isOuter == 1).length ∧
                            oc'.toNat ≤ k.toNat + 1) ?_ ?_
                          · intro _ oc' ml ⟨hml, hOc', hOc'Le⟩; cases hml
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  change fc.loopCnt - (k + 1).toNat < fc.loopCnt - k.toNat
                                  rw [hk1]; exact stepV3_meas_step hkLt
                              · ftactic =>
                                  refine ⟨rfl, by rw [hk1]; exact hkLt, by rw [hk1]; exact hOc',
                                    by rw [hk1]; exact hOc'Le, fun i hi => ?_⟩
                                  rw [hk1] at hi
                                  by_cases heq : i = k.toNat
                                  · subst heq; exact ⟨hFidOk, hIoOk⟩
                                  · exact hKPrev i (stepV3_lt_of_succ_ne hi heq)
                          · intro _ hJoc
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hIo1 := (stepV3_zext_eq_iff hIo32 (c := 1#64)).mp
                                    (by assumption)
                                  exact ⟨rfl, stepV3_out_cnt_step_eq1 hLc32 hkLt hOcEq hOcLe hIo1⟩
                              · ftactic =>
                                  have hIoNe1 : (sc.loops.getD (fc.loopStart + k.toNat)
                                      default).isOuter ≠ 1 := fun h1 =>
                                    (by assumption : BitVec.zeroExtend 64 _ ≠ 1#64)
                                      ((stepV3_zext_eq_iff hIo32 (c := 1#64)).mpr h1)
                                  exact ⟨rfl, stepV3_out_cnt_step_ne1 hOcEq hOcLe hIoNe1⟩
                  · ftactic =>
                      have hkEnd := stepV3_bv_eq_zext hLc32 hkLe (by assumption)
                      rw [hkEnd] at hOcEq
                      exact stepV3_fail_lo hHold fun hLT => by
                        have hgt : (1 : BitVec 64).toNat < oc.toNat := by assumption
                        change 1 < oc.toNat at hgt; rw [hOcEq] at hgt
                        exact Nat.not_le_of_gt hgt (hLT.1 f.toNat hfLt).2.2
                  · ftactic =>
                      have hf1 := stepV3_bv64_succ_lt hnf64 hfLt
                      change sc.faces.length - (f + 1).toNat < sc.faces.length - f.toNat
                      rw [hf1]; exact stepV3_meas_step hfLt
                  · ftactic =>
                      have hkEnd := stepV3_bv_eq_zext hLc32 hkLe (by assumption)
                      have hf1 := stepV3_bv64_succ_lt hnf64 hfLt
                      have hOc1 : ((List.range fc.loopCnt).filter fun i =>
                          (sc.loops.getD (fc.loopStart + i) default).isOuter == 1).length ≤ 1 := by
                        have hng : ¬ (1 : BitVec 64).toNat < oc.toNat := by assumption
                        rw [hkEnd] at hOcEq; rw [← hOcEq]; exact Nat.le_of_not_lt hng
                      have hSumRng : sumL.toNat + fc.loopCnt ≤ sc.loops.length := hLsSum ▸ hLRngF
                      have hSum1 := stepV3_sum_zext_toNat (s := sumL) hLc32 hSumRng hnl64
                      refine ⟨rfl, by rw [hf1]; exact hfLt, ?_, by rw [hSum1]; exact hSumRng,
                        fun j hj hjf => ?_⟩
                      · rw [hSum1, hf1]; unfold stepV3SumFaceLoops
                        rw [hSumL, stepV3GetD_eq_getElem sc.faces f.toNat hfLt]
                      · rw [hf1] at hjf
                        by_cases heq : j = f.toNat
                        · subst heq; exact ⟨hLsEq, fun i hi => hKPrev i (hkEnd ▸ hi), hOc1⟩
                        · exact hFPrev j hj (stepV3_lt_of_succ_ne hjf heq)
         · ftactic =>
            have hfEnd := stepV3_bv_eq_of_not_lt hfLe (by assumption) hnf64
            rw [hfEnd] at hSumL
            exact stepV3_fail_lo hHold fun hLT => by
              have hne : sumL ≠ BitVec.ofNat 64 sc.loops.length := by assumption
              apply hne; apply BitVec.eq_of_toNat_eq
              rw [hSumL, stepV3_bv64_ofNat_toNat hnl64, hLT.2.1]
         · ftactic =>
            have hfEnd := stepV3_bv_eq_of_not_lt hfLe (by assumption) hnf64
            rw [hfEnd] at hSumL
            have hSumLOk : stepV3SumFaceLoops sc.faces sc.faces.length = sc.loops.length := by
              have h1 := congrArg BitVec.toNat
                (by assumption : sumL = BitVec.ofNat 64 sc.loops.length)
              rwa [hSumL, stepV3_bv64_ofNat_toNat hnl64] at h1
            have hFaceLoopsOk : ∀ (j : Nat) (hj : j < sc.faces.length),
                StepV3FaceLoopsProp sc j hj := fun j hj => hFPrev j hj (hfEnd ▸ hj)
            clear hFacesFS hfLe hSumL hSumLLe hFPrev ihF hfEnd
            floop_inv
              (inv := fun (sumH, l, ()) ml => ml = m ∧ l.toNat ≤ sc.loops.length ∧
                sumH.toNat = stepV3SumLoopHes sc.loops l.toNat ∧ sumH.toNat ≤ sc.hes.length ∧
                ∀ (j : Nat) (hj : j < sc.loops.length), j < l.toNat → StepV3LoopHesProp sc j hj)
              (μ := fun (_, l, ()) => sc.loops.length - l.toNat)
            · fjump; exact ⟨rfl, Nat.zero_le _, rfl, Nat.zero_le _,
                fun _ _ hj => absurd hj stepV3_not_lt_bv0⟩
            · rename_i ihL hlLe hSumH hSumHLe hLPrev
              sym =>
               fsteps_nogrp
               · ftactic =>
                clear hFaceLoopsOk hSumLOk
                have hlLt := stepV3_bv_lt_ofNat (by assumption) hnl64
                have hL := hLa.2 l.toNat hlLt; rw [← stepV3_bv64_mul_eq lP l 16] at hL
                rcases hL with ⟨hHs32, hHc32, hIo32, hFid32, lHs, lHc, lIo, lFid⟩
                let lp := sc.loops[l.toNat]'hlLt
                sym =>
                  ftactic => apply stepV3_wp_load32 lHs
                  fsteps_nogrp
                  ftactic => apply stepV3_wp_load32 lHc
                  fsteps_nogrp
                  ftactic => apply stepV3_wp_load32 lIo
                  fsteps_nogrp
                  ftactic => apply stepV3_wp_load32 lFid
                  fsteps_nogrp
                  · ftactic =>
                      exact stepV3_fail_lo hHold fun hLT =>
                        stepV3_not_pos_zext0 hHc32 (by assumption) (hLT.2.2.1 l.toNat hlLt).1
                  · ftactic =>
                      exact stepV3_fail_lo_ne hHold hHs32 (by assumption)
                        (fun h => by rw [hSumH]; exact (h.2.2.1 l.toNat hlLt).2.1)
                  · ftactic =>
                      exact stepV3_fail_lo hHold fun hLT =>
                        Nat.not_le_of_gt (stepV3_zext_range_gt (by assumption) (by assumption)
                          hHs32 hHc32 hnh64) (hLT.2.2.1 l.toNat hlLt).2.2.1
                  · ftactic =>
                      exact stepV3_fail_lo hHold fun hLT =>
                        Nat.not_lt_of_ge (stepV3_zext_ge_ofNat (by assumption) hFid32 hnf64)
                          (hLT.2.2.1 l.toNat hlLt).2.2.2.1
                  · ftactic =>
                      exact stepV3_fail_lo hHold fun hLT =>
                        Nat.not_le_of_gt (stepV3_zext_gt_const (c := 1#64) (by assumption) hIo32)
                          (hLT.2.2.1 l.toNat hlLt).2.2.2.2.1
                  ftactic =>
                    have hHcPos := stepV3_zext_pos_of_ne0 hHc32 (by assumption)
                    have hHsSum : lp.heStart = sumH.toNat :=
                      (stepV3_zext_eq_iff hHs32).mp (by assumption)
                    have hHsEq : lp.heStart = stepV3SumLoopHes sc.loops l.toNat :=
                      hHsSum.trans hSumH
                    have hHRng : lp.heStart + lp.heCnt ≤ sc.hes.length :=
                      stepV3_zext_range_le (by assumption) (by assumption) hHs32 hHc32 hnh64
                    have hFidOk : lp.faceId < sc.faces.length :=
                      stepV3_zext_lt_ofNat (by assumption) hFid32 hnf64
                    have hIoOk : lp.isOuter ≤ 1 :=
                      stepV3_zext_le_const (c := 1#64) (by assumption) hIo32
                    have ⟨hShE32, lShE⟩ := stepV3_face_sh_at_zext hFid32 hFa hFidOk
                    clear lHs lHc lIo lFid hIo32 hFid32
                    apply stepV3_wp_load32 lShE; sym => fsteps_nogrp; ftactic =>
                    clear lShE
                    floop_inv
                      (inv := fun (k, ()) ml => ml = m ∧ k.toNat ≤ lp.heCnt ∧
                        ∀ i, i < k.toNat →
                          let h := lp.heStart + i
                          let he := sc.hes.getD h default
                          let hNext := lp.heStart + (if i + 1 < lp.heCnt then i + 1 else 0)
                          let hPrev := lp.heStart + (if i = 0 then lp.heCnt - 1 else i - 1)
                          he.loopId = l.toNat ∧
                          he.shellId = (sc.faces.getD lp.faceId default).shellId ∧
                          he.next = hNext ∧ he.prev = hPrev ∧
                          stepV3HeEndVert sc h = stepV3HeStartVert sc hNext)
                      (μ := fun (k, ()) => lp.heCnt - k.toNat)
                    · fjump; exact ⟨rfl, Nat.zero_le _, fun _ hi => absurd hi stepV3_not_lt_bv0⟩
                    · rename_i ihK hkLe hKPrev
                      sym =>
                       fsteps_nogrp
                       · ftactic =>
                        clear hLPrev ihL hlLe hSumH hSumHLe hLa lP hFa fP hnl64 hnf64
                          hHsSum hHsEq hFidOk hIoOk
                        have hkLt := stepV3_bv_lt_zext hHc32 (by assumption)
                        have hHsZ := stepV3_bv32_zext64_toNat _ hHs32
                        have hk1 := stepV3_bv64_succ_lt (stepV3_lt64_of_lt32 hHc32) hkLt
                        have hHAdd : (BitVec.zeroExtend 64 (BitVec.ofNat 32 lp.heStart) + k).toNat =
                            lp.heStart + k.toNat := by
                          rw [stepV3_bv64_add_toNat (by
                            rw [hHsZ]; exact Nat.lt_of_lt_of_le (stepV3_add_lt_of_le hHRng hkLt)
                              (Nat.le_of_lt hnh64)), hHsZ]
                        refine wp_join_state1 (fun x : BitVec 64 => x) (fun hnBv ml => ml = m ∧
                          hnBv.toNat = lp.heStart + (if k.toNat + 1 < lp.heCnt then k.toNat + 1
                            else 0)) ?_ ?_
                        · intro _ hnBv ml ⟨hml, hHnEq⟩; cases hml
                          refine wp_join_state1 (fun x : BitVec 64 => x) (fun hpBv ml => ml = m ∧
                            hpBv.toNat = lp.heStart + (if k.toNat = 0 then lp.heCnt - 1
                              else k.toNat - 1)) ?_ ?_
                          · intro _ hpBv ml ⟨hml, hHpEq⟩; cases hml
                            have hHLt : lp.heStart + k.toNat < sc.hes.length :=
                              stepV3_add_lt_of_le hHRng hkLt
                            have hHnLt := stepV3_hnext_lt hHRng hkLt
                            have ⟨hE032, hS032, hLp032, _, hNx032, hPr032, hSh032,
                              lE0, lS0, lLp0, _, lNx0, lPr0, lSh0⟩ :=
                              stepV3_he_at_bv hHAdd hHa hHLt
                            have ⟨hE132, hS132, lE1, lS1⟩ :=
                              stepV3_he_edge_sense_at_bv hHnEq hHa hHnLt
                            sym =>
                              ftactic => apply stepV3_wp_load32 lLp0
                              fsteps_nogrp
                              · ftactic =>
                                  exact stepV3_fail_lo_ne hHold hLp032 (by assumption)
                                    (fun h => ((h.2.2.1 l.toNat hlLt).2.2.2.2.2 k.toNat hkLt).1)
                              ftactic => apply stepV3_wp_load32 lSh0
                              fsteps_nogrp
                              · ftactic =>
                                  exact stepV3_fail_lo hHold fun hLT =>
                                    (by assumption :
                                      BitVec.zeroExtend 64 _ ≠ BitVec.zeroExtend 64 _)
                                      ((stepV3_zext_eq_zext_iff hSh032 hShE32).mpr
                                        ((hLT.2.2.1 l.toNat hlLt).2.2.2.2.2 k.toNat hkLt).2.1)
                              ftactic => apply stepV3_wp_load32 lNx0
                              fsteps_nogrp
                              · ftactic =>
                                  exact stepV3_fail_lo_ne hHold hNx032 (by assumption)
                                    (fun h => by
                                      rw [hHnEq]
                                      exact ((h.2.2.1 l.toNat hlLt).2.2.2.2.2 k.toNat hkLt).2.2.1)
                              ftactic => apply stepV3_wp_load32 lPr0
                              fsteps_nogrp
                              · ftactic =>
                                  exact stepV3_fail_lo_ne hHold hPr032 (by assumption)
                                    (fun h => by
                                      rw [hHpEq]
                                      exact ((h.2.2.1 l.toNat hlLt).2.2.2.2.2 k.toNat hkLt).2.2.2.1)
                              ftactic =>
                                have hLpOk := (stepV3_zext_eq_iff hLp032).mp (by assumption)
                                have hShOk := (stepV3_zext_eq_zext_iff hSh032 hShE32).mp
                                  (by assumption)
                                have hNxOk : (sc.hes.getD (lp.heStart + k.toNat) default).next =
                                    lp.heStart + (if k.toNat + 1 < lp.heCnt then k.toNat + 1
                                      else 0) :=
                                  ((stepV3_zext_eq_iff hNx032).mp (by assumption)).trans hHnEq
                                have hPrOk : (sc.hes.getD (lp.heStart + k.toNat) default).prev =
                                    lp.heStart + (if k.toNat = 0 then lp.heCnt - 1
                                      else k.toNat - 1) :=
                                  ((stepV3_zext_eq_iff hPr032).mp (by assumption)).trans hHpEq
                                clear lLp0 lSh0 lNx0 lPr0 hLp032 hSh032 hNx032 hPr032
                                apply stepV3_wp_check_he_e01_vtx hHold hEa hne64 hHLt hHnLt
                                  hE032 hS032 hE132 hS132 lE0 lS0 lE1 lS1
                                  ⟨fun hNe => stepV3_fail_lo hHold fun hLT => hNe
                                    ((hLT.2.2.1 l.toNat hlLt).2.2.2.2.2 k.toNat hkLt).2.2.2.2⟩
                                intro hVtxOk
                                have hk1' : (k + 1#64).toNat = k.toNat + 1 := hk1
                                apply ihK (k + 1#64, ()) m
                                · change lp.heCnt - (k + 1#64).toNat < lp.heCnt - k.toNat
                                  rw [hk1']; exact stepV3_meas_step hkLt
                                · refine ⟨rfl, by dsimp only; rw [hk1']; exact hkLt,
                                    fun i hi => ?_⟩
                                  dsimp only at hi; rw [hk1'] at hi
                                  by_cases heq : i = k.toNat
                                  · subst heq; exact ⟨hLpOk, hShOk, hNxOk, hPrOk, hVtxOk⟩
                                  · exact hKPrev i (stepV3_lt_of_succ_ne hi heq)
                          · intro _ hJhp
                            clear hKPrev ihK hkLe hHa hEa hne64 hShE32 hHcPos hHAdd hHnEq hk1
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact ⟨rfl, stepV3_hprev_pos hHs32 hHRng hnh64 hkLt
                                    (by assumption)⟩
                              · ftactic =>
                                  exact ⟨rfl, stepV3_hprev_zero hHs32 hHc32 hHRng hnh64
                                    (by omega) (by assumption)⟩
                        · intro _ hJhn
                          clear hKPrev ihK hkLe hHa hEa hne64 hShE32 hHcPos hHAdd
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have h : (k + 1).toNat < lp.heCnt % 2 ^ 32 % 2 ^ 64 := by assumption
                                have hlt : k.toNat + 1 < lp.heCnt := by
                                  have h' := stepV3_bv_lt_zext hHc32 h; rwa [hk1] at h'
                                exact ⟨rfl, stepV3_hnext_succ hHs32 hHRng hnh64 hlt⟩
                            · ftactic =>
                                exact ⟨rfl, stepV3_hnext_ge hHs32 hHc32 hk1 (by assumption)⟩
                       · ftactic =>
                          have hl1 := stepV3_bv64_succ_lt hnl64 hlLt
                          change sc.loops.length - (l + 1).toNat < sc.loops.length - l.toNat
                          rw [hl1]; exact stepV3_meas_step hlLt
                       · ftactic =>
                          have hkEnd := stepV3_bv_eq_zext hHc32 hkLe (by assumption)
                          have hl1 := stepV3_bv64_succ_lt hnl64 hlLt
                          have hSumRng : sumH.toNat + lp.heCnt ≤ sc.hes.length := hHsSum ▸ hHRng
                          have hSum1 := stepV3_sum_zext_toNat (s := sumH) hHc32 hSumRng hnh64
                          refine ⟨rfl, by rw [hl1]; exact hlLt, ?_, by rw [hSum1]; exact hSumRng,
                            fun j hj hjl => ?_⟩
                          · rw [hSum1, hl1]; unfold stepV3SumLoopHes
                            rw [hSumH, stepV3GetD_eq_getElem sc.loops l.toNat hlLt]
                          · rw [hl1] at hjl
                            by_cases heq : j = l.toNat
                            · subst heq
                              exact ⟨hHcPos, hHsEq, hHRng, hFidOk, hIoOk,
                                fun i hi => hKPrev i (hkEnd ▸ hi)⟩
                            · exact hLPrev j hj (stepV3_lt_of_succ_ne hjl heq)
               · ftactic =>
                  have hlEnd := stepV3_bv_eq_of_not_lt hlLe (by assumption) hnl64
                  rw [hlEnd] at hSumH
                  exact stepV3_fail_lo hHold fun hLT => by
                    have hne : sumH ≠ BitVec.ofNat 64 sc.hes.length := by assumption
                    apply hne; apply BitVec.eq_of_toNat_eq
                    rw [hSumH, stepV3_bv64_ofNat_toNat hnh64, hLT.2.2.2.1]
               · ftactic =>
                  have hlEnd := stepV3_bv_eq_of_not_lt hlLe (by assumption) hnl64
                  rw [hlEnd] at hSumH
                  have hSumHOk : stepV3SumLoopHes sc.loops sc.loops.length = sc.hes.length := by
                    have h1 := congrArg BitVec.toNat
                      (by assumption : sumH = BitVec.ofNat 64 sc.hes.length)
                    rwa [hSumH, stepV3_bv64_ofNat_toNat hnh64] at h1
                  exact hHold.val 1#64 (Or.inl rfl)
                    (fun _ => ⟨hFaceLoopsOk, hSumLOk, fun j hj => hLPrev j hj (hlEnd ▸ hj),
                      hSumHOk⟩)
                    (fun h => absurd h (by decide))

/-! ## 3. Function `22`: `brep_stepv3_validate_twins_wp` -/

public theorem brep_stepv3_validate_twins_wp (Γ : Env) :
    ∀ xs m Q X, brepStepV3ValidateTwinsSpec xs m Q X →
      Func.wp Γ brep_stepv3_validate_twins.body xs m Q X := by
  dsimp [brep_stepv3_validate_twins]
  rintro ⟨descPtr, ⟨⟩⟩ m Q X ⟨sc, R, hFS, hLO, hm, hQ⟩
  obtain ⟨eP, hP, leP, lne, lhP, lnh, lnl, lnsh, hEa, hHa⟩ :=
    stepV3_scene_twins_fields (stepV3SceneLiveAt_in_frame hm)
  have hCnts := hFS.1.1; have hEdgesVE := hFS.1.2.2.1
  have hne64 := stepV3_lt64_of_le_max hCnts.2.2.2.2.2.2.2.2.1
  have hnh64 := stepV3_lt64_of_le_max hCnts.2.2.2.2.2.2.2.2.2.2.1
  have hnl64 := stepV3_lt64_of_le_max hCnts.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnsh64 := stepV3_lt64_of_le_max hCnts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hCnts hm hFS
  have hHold : StepV3HoldQ (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3LoopsTwinsValid sc) → (rc = 6#64 → ¬ StepV3LoopsTwinsValid sc) →
      Q (rc, PUnit.unit) m) := ⟨hQ⟩
  clear hQ; dsimp only [Func.wp, brep_stepv3_validate_twins_body]
  sym =>
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 leP
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 lhP
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 lne
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 lnh
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 lnl
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 lnsh
    fsteps_nogrp
    ftactic =>
      clear leP lhP lne lnh lnl lnsh
      floop_inv
        (inv := fun (e, ()) ml => ml = m ∧ e.toNat ≤ sc.edges.length ∧
          ∀ (j : Nat) (hj : j < sc.edges.length), j < e.toNat →
            let ed := sc.edges[j]'hj
            let hp := sc.hes.getD ed.hePos default
            let hn := sc.hes.getD ed.heNeg default
            hp.geomEdgeId = j ∧ hp.sense = 1 ∧ hp.twin = ed.heNeg ∧
            hn.geomEdgeId = j ∧ hn.sense = 0 ∧ hn.twin = ed.hePos ∧
            hp.shellId = hn.shellId)
        (μ := fun (e, ()) => sc.edges.length - e.toNat)
      · fjump; exact ⟨rfl, Nat.zero_le _, fun _ _ hj => absurd hj stepV3_not_lt_bv0⟩
      · rename_i ihE heLe hEPrev
        sym =>
         fsteps_nogrp
         · ftactic =>
          clear hLO
          have heLt := stepV3_bv_lt_ofNat (by assumption) hne64
          have hEdVE := hEdgesVE e.toNat heLt
          have hHpLt : (sc.edges[e.toNat]'heLt).hePos < sc.hes.length := hEdVE.2.2.2.1
          have hHnLt : (sc.edges[e.toNat]'heLt).heNeg < sc.hes.length := hEdVE.2.2.2.2.1
          have hE := hEa.2 e.toNat heLt; rw [← stepV3_bv64_mul_eq eP e 144] at hE
          rcases hE with ⟨_, _, _, _, hHp32, hHn32, _, _, _, _, _, _, _, _, _,
            _, _, _, _, lHp, lHn, _⟩
          let ed := sc.edges[e.toNat]'heLt
          have ⟨hPG32, hPS32, _, hPT32, _, _, hPSh32, lPG, lPS, _, lPT, _, _, lPSh⟩ :=
            stepV3_he_at_bv (stepV3_bv32_zext64_toNat _ hHp32) hHa hHpLt
          have ⟨hNG32, hNS32, _, hNT32, _, _, hNSh32, lNG, lNS, _, lNT, _, _, lNSh⟩ :=
            stepV3_he_at_bv (stepV3_bv32_zext64_toNat _ hHn32) hHa hHnLt
          have he1 := stepV3_bv64_succ_lt hne64 heLt
          sym =>
            ftactic => apply stepV3_wp_load32 lHp
            fsteps_nogrp
            ftactic => apply stepV3_wp_load32 lHn
            fsteps_nogrp
            ftactic => apply stepV3_wp_load32 lPG
            fsteps_nogrp
            · ftactic =>
                exact stepV3_fail_tw_ne hHold hPG32 (by assumption)
                  (fun h => (h.2.2.2.2.1 e.toNat heLt).1)
            ftactic => apply stepV3_wp_load32 lPS
            fsteps_nogrp
            · ftactic =>
                exact stepV3_fail_tw_ne (c := 1#64) hHold hPS32 (by assumption)
                  (fun h => (h.2.2.2.2.1 e.toNat heLt).2.1)
            ftactic => apply stepV3_wp_load32 lPT
            fsteps_nogrp
            · ftactic =>
                exact stepV3_fail_tw hHold fun hLT =>
                  (by assumption : BitVec.zeroExtend 64 _ ≠ BitVec.zeroExtend 64 _)
                    ((stepV3_zext_eq_zext_iff hPT32 hHn32).mpr (hLT.2.2.2.2.1 e.toNat heLt).2.2.1)
            ftactic => apply stepV3_wp_load32 lNG
            fsteps_nogrp
            · ftactic =>
                exact stepV3_fail_tw_ne hHold hNG32 (by assumption)
                  (fun h => (h.2.2.2.2.1 e.toNat heLt).2.2.2.1)
            ftactic => apply stepV3_wp_load32 lNS
            fsteps_nogrp
            · ftactic =>
                exact stepV3_fail_tw_ne (c := 0#64) hHold hNS32 (by assumption)
                  (fun h => (h.2.2.2.2.1 e.toNat heLt).2.2.2.2.1)
            ftactic => apply stepV3_wp_load32 lNT
            fsteps_nogrp
            · ftactic =>
                exact stepV3_fail_tw hHold fun hLT =>
                  (by assumption : BitVec.zeroExtend 64 _ ≠ BitVec.zeroExtend 64 _)
                    ((stepV3_zext_eq_zext_iff hNT32 hHp32).mpr
                      (hLT.2.2.2.2.1 e.toNat heLt).2.2.2.2.2.1)
            ftactic => apply stepV3_wp_load32 lPSh
            fsteps_nogrp
            ftactic => apply stepV3_wp_load32 lNSh
            fsteps_nogrp
            · ftactic =>
                exact stepV3_fail_tw hHold fun hLT =>
                  (by assumption : BitVec.zeroExtend 64 _ ≠ BitVec.zeroExtend 64 _)
                    ((stepV3_zext_eq_zext_iff hPSh32 hNSh32).mpr
                      (hLT.2.2.2.2.1 e.toNat heLt).2.2.2.2.2.2)
            · ftactic =>
                change sc.edges.length - (e + 1).toNat < sc.edges.length - e.toNat
                rw [he1]; exact stepV3_meas_step heLt
            · ftactic =>
                have hPG := (stepV3_zext_eq_iff hPG32).mp (by assumption)
                have hPS := (stepV3_zext_eq_iff hPS32 (c := 1#64)).mp (by assumption)
                have hPT := (stepV3_zext_eq_zext_iff hPT32 hHn32).mp (by assumption)
                have hNG := (stepV3_zext_eq_iff hNG32).mp (by assumption)
                have hNS := (stepV3_zext_eq_iff hNS32 (c := 0#64)).mp (by assumption)
                have hNT := (stepV3_zext_eq_zext_iff hNT32 hHp32).mp (by assumption)
                have hSh := (stepV3_zext_eq_zext_iff hPSh32 hNSh32).mp (by assumption)
                refine ⟨rfl, by rw [he1]; exact heLt, fun j hj hje => ?_⟩; rw [he1] at hje
                by_cases heq : j = e.toNat
                · subst heq; exact ⟨hPG, hPS, hPT, hNG, hNS, hNT, hSh⟩
                · exact hEPrev j hj (stepV3_lt_of_succ_ne hje heq)
         · ftactic =>
            have heEnd := stepV3_bv_eq_of_not_lt heLe (by assumption) hne64
            have hEdgeTwinsOk : ∀ (j : Nat) (hj : j < sc.edges.length),
                let ed := sc.edges[j]'hj
                let hp := sc.hes.getD ed.hePos default
                let hn := sc.hes.getD ed.heNeg default
                hp.geomEdgeId = j ∧ hp.sense = 1 ∧ hp.twin = ed.heNeg ∧
                hn.geomEdgeId = j ∧ hn.sense = 0 ∧ hn.twin = ed.hePos ∧
                hp.shellId = hn.shellId := fun j hj => hEPrev j hj (heEnd ▸ hj)
            clear hEdgesVE heLe hEPrev ihE heEnd
            floop_inv
              (inv := fun (h, ()) ml => ml = m ∧ h.toNat ≤ sc.hes.length ∧
                ∀ (j : Nat) (hj : j < sc.hes.length), j < h.toNat →
                  let he := sc.hes[j]'hj
                  he.geomEdgeId < sc.edges.length ∧ he.sense ≤ 1 ∧
                  he.loopId < sc.loops.length ∧ he.shellId < sc.shells.length ∧
                  he.twin < sc.hes.length ∧ he.twin ≠ j ∧
                  let tw := sc.hes.getD he.twin default
                  tw.twin = j ∧ tw.geomEdgeId = he.geomEdgeId ∧
                  tw.sense = 1 - he.sense ∧ tw.shellId = he.shellId ∧
                  let ed := sc.edges.getD he.geomEdgeId default
                  (if he.sense = 1 then j = ed.hePos else j = ed.heNeg))
              (μ := fun (h, ()) => sc.hes.length - h.toNat)
            · fjump; exact ⟨rfl, Nat.zero_le _, fun _ _ hj => absurd hj stepV3_not_lt_bv0⟩
            · rename_i ihH hhLe hHPrev
              sym =>
               fsteps_nogrp
               · ftactic =>
                clear hLO hEdgeTwinsOk
                have hhLt := stepV3_bv_lt_ofNat (by assumption) hnh64
                have hH := hHa.2 h.toNat hhLt; rw [← stepV3_bv64_mul_eq hP h 32] at hH
                rcases hH with ⟨hGe32, hSn32, hLp32, hTw32, _, _, hSh32,
                  lGe, lSn, lLp, lTw, _, _, lSh⟩
                let he := sc.hes[h.toNat]'hhLt
                sym =>
                  ftactic => apply stepV3_wp_load32 lGe
                  fsteps_nogrp
                  ftactic => apply stepV3_wp_load32 lSn
                  fsteps_nogrp
                  ftactic => apply stepV3_wp_load32 lLp
                  fsteps_nogrp
                  ftactic => apply stepV3_wp_load32 lSh
                  fsteps_nogrp
                  ftactic => apply stepV3_wp_load32 lTw
                  fsteps_nogrp
                  · ftactic =>
                      exact stepV3_fail_tw hHold fun hLT =>
                        Nat.not_lt_of_ge (stepV3_zext_ge_ofNat (by assumption) hGe32 hne64)
                          (hLT.2.2.2.2.2 h.toNat hhLt).1
                  · ftactic =>
                      exact stepV3_fail_tw hHold fun hLT =>
                        Nat.not_le_of_gt (stepV3_zext_gt_const (c := 1#64) (by assumption) hSn32)
                          (hLT.2.2.2.2.2 h.toNat hhLt).2.1
                  · ftactic =>
                      exact stepV3_fail_tw hHold fun hLT =>
                        Nat.not_lt_of_ge (stepV3_zext_ge_ofNat (by assumption) hLp32 hnl64)
                          (hLT.2.2.2.2.2 h.toNat hhLt).2.2.1
                  · ftactic =>
                      exact stepV3_fail_tw hHold fun hLT =>
                        Nat.not_lt_of_ge (stepV3_zext_ge_ofNat (by assumption) hSh32 hnsh64)
                          (hLT.2.2.2.2.2 h.toNat hhLt).2.2.2.1
                  · ftactic =>
                      exact stepV3_fail_tw hHold fun hLT =>
                        Nat.not_lt_of_ge (stepV3_zext_ge_ofNat (by assumption) hTw32 hnh64)
                          (hLT.2.2.2.2.2 h.toNat hhLt).2.2.2.2.1
                  · ftactic =>
                      exact stepV3_fail_tw hHold fun hLT =>
                        (hLT.2.2.2.2.2 h.toNat hhLt).2.2.2.2.2.1
                          ((stepV3_zext_eq_iff hTw32).mp (by assumption))
                  ftactic =>
                    have hGeOk : he.geomEdgeId < sc.edges.length :=
                      stepV3_zext_lt_ofNat (by assumption) hGe32 hne64
                    have hSnOk : he.sense ≤ 1 :=
                      stepV3_zext_le_const (c := 1#64) (by assumption) hSn32
                    have hLpOk : he.loopId < sc.loops.length :=
                      stepV3_zext_lt_ofNat (by assumption) hLp32 hnl64
                    have hShOk : he.shellId < sc.shells.length :=
                      stepV3_zext_lt_ofNat (by assumption) hSh32 hnsh64
                    have hTwOk : he.twin < sc.hes.length :=
                      stepV3_zext_lt_ofNat (by assumption) hTw32 hnh64
                    have hTwNe : he.twin ≠ h.toNat := fun eq =>
                      (by assumption : BitVec.zeroExtend 64 (BitVec.ofNat 32 he.twin) ≠ h)
                        ((stepV3_zext_eq_iff hTw32).mpr eq)
                    have ⟨hTGe32, hTSn32, _, hTTw32, _, _, hTSh32,
                      lTGe, lTSn, _, lTTw, _, _, lTSh⟩ :=
                      stepV3_he_at_bv (stepV3_bv32_zext64_toNat _ hTw32) hHa hTwOk
                    have ⟨_, _, hEHp32, hEHn32, _, _, lEHp, lEHn⟩ :=
                      stepV3_edge_verts_at_zext hGe32 hEa hGeOk
                    clear lGe lSn lLp lTw lSh hLp32 hTw32
                    sym =>
                      ftactic => apply stepV3_wp_load32 lTTw
                      fsteps_nogrp
                      · ftactic =>
                          exact stepV3_fail_tw_ne hHold hTTw32 (by assumption)
                            (fun hLT => (hLT.2.2.2.2.2 h.toNat hhLt).2.2.2.2.2.2.1)
                      ftactic => apply stepV3_wp_load32 lTGe
                      fsteps_nogrp
                      · ftactic =>
                          exact stepV3_fail_tw hHold fun hLT =>
                            (by assumption : BitVec.zeroExtend 64 _ ≠ BitVec.zeroExtend 64 _)
                              ((stepV3_zext_eq_zext_iff hTGe32 hGe32).mpr
                                (hLT.2.2.2.2.2 h.toNat hhLt).2.2.2.2.2.2.2.1)
                      ftactic => apply stepV3_wp_load32 lTSn
                      fsteps_nogrp
                      · ftactic =>
                          exact stepV3_fail_tw_ne hHold hTSn32 (by assumption)
                            (fun hLT => by
                              rw [stepV3_sub1_sense_toNat hSn32 hSnOk]
                              exact (hLT.2.2.2.2.2 h.toNat hhLt).2.2.2.2.2.2.2.2.1)
                      ftactic => apply stepV3_wp_load32 lTSh
                      fsteps_nogrp
                      · ftactic =>
                          exact stepV3_fail_tw hHold fun hLT =>
                            (by assumption : BitVec.zeroExtend 64 _ ≠ BitVec.zeroExtend 64 _)
                              ((stepV3_zext_eq_zext_iff hTSh32 hSh32).mpr
                                (hLT.2.2.2.2.2 h.toNat hhLt).2.2.2.2.2.2.2.2.2.1)
                      ftactic =>
                        have hTTwOk := (stepV3_zext_eq_iff hTTw32).mp (by assumption)
                        have hTGeOk := (stepV3_zext_eq_zext_iff hTGe32 hGe32).mp (by assumption)
                        have hTSnOk : (sc.hes.getD he.twin default).sense = 1 - he.sense := by
                          have h1 := (stepV3_zext_eq_iff hTSn32).mp (by assumption)
                          rwa [stepV3_sub1_sense_toNat hSn32 hSnOk] at h1
                        have hTShOk := (stepV3_zext_eq_zext_iff hTSh32 hSh32).mp (by assumption)
                        clear lTTw lTGe lTSn lTSh hTTw32 hTGe32 hTSn32 hTSh32 hGe32 hSh32
                        refine wp_join_state0 (fun (_ : Unit) ml => ml = m ∧
                          let ed := sc.edges.getD he.geomEdgeId default
                          if he.sense = 1 then h.toNat = ed.hePos else h.toNat = ed.heNeg) ?_ ?_
                        · intro _ _ ml ⟨hml, hBindOk⟩; cases hml
                          have hh1 := stepV3_bv64_succ_lt hnh64 hhLt
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                change sc.hes.length - (h + 1).toNat < sc.hes.length - h.toNat
                                rw [hh1]; exact stepV3_meas_step hhLt
                            · ftactic =>
                                refine ⟨rfl, by rw [hh1]; exact hhLt, fun j hj hjh => ?_⟩
                                rw [hh1] at hjh
                                by_cases heq : j = h.toNat
                                · subst heq
                                  exact ⟨hGeOk, hSnOk, hLpOk, hShOk, hTwOk, hTwNe,
                                    hTTwOk, hTGeOk, hTSnOk, hTShOk, hBindOk⟩
                                · exact hHPrev j hj (stepV3_lt_of_succ_ne hjh heq)
                        · intro _ hJBnd
                          clear hGeOk hSnOk hLpOk hShOk hTwOk hTwNe hTTwOk hTGeOk hTSnOk hTShOk
                            hHPrev ihH hhLe hHa hEa hne64 hnl64 hnsh64
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hSn1 : he.sense = 1 :=
                                  (stepV3_zext_eq_iff hSn32 (c := 1#64)).mp (by assumption)
                                apply stepV3_wp_load32 lEHp
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact stepV3_fail_tw hHold fun hLT => by
                                        have hB := (hLT.2.2.2.2.2 h.toNat hhLt).2.2.2.2.2.2.2.2.2.2
                                        rw [ite_eq_left hSn1] at hB
                                        exact (by assumption : h ≠ BitVec.zeroExtend 64 _)
                                          ((stepV3_zext_eq_iff hEHp32).mpr hB.symm).symm
                                  · ftactic =>
                                      have hEq : h.toNat =
                                          (sc.edges.getD he.geomEdgeId default).hePos :=
                                        ((stepV3_zext_eq_iff hEHp32).mp
                                          (by assumption : h = _).symm).symm
                                      exact hJBnd () m ⟨rfl, by dsimp only; rwa [ite_eq_left hSn1]⟩
                            · ftactic =>
                                have hSnNe1 : he.sense ≠ 1 := fun h1 =>
                                  (by assumption : BitVec.zeroExtend 64 _ ≠ 1#64)
                                    ((stepV3_zext_eq_iff hSn32 (c := 1#64)).mpr h1)
                                apply stepV3_wp_load32 lEHn
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact stepV3_fail_tw hHold fun hLT => by
                                        have hB := (hLT.2.2.2.2.2 h.toNat hhLt).2.2.2.2.2.2.2.2.2.2
                                        rw [ite_eq_right hSnNe1] at hB
                                        exact (by assumption : h ≠ BitVec.zeroExtend 64 _)
                                          ((stepV3_zext_eq_iff hEHn32).mpr hB.symm).symm
                                  · ftactic =>
                                      have hEq : h.toNat =
                                          (sc.edges.getD he.geomEdgeId default).heNeg :=
                                        ((stepV3_zext_eq_iff hEHn32).mp
                                          (by assumption : h = _).symm).symm
                                      exact hJBnd () m
                                        ⟨rfl, by dsimp only; rwa [ite_eq_right hSnNe1]⟩
               · ftactic =>
                  have hhEnd := stepV3_bv_eq_of_not_lt hhLe (by assumption) hnh64
                  exact hHold.val 1#64 (Or.inl rfl)
                    (fun _ => ⟨hLO.1, hLO.2.1, hLO.2.2.1, hLO.2.2.2,
                      hEdgeTwinsOk, fun j hj => hHPrev j hj (hhEnd ▸ hj)⟩)
                    (fun h => absurd h (by decide))

#assert_std3 stepV3_wp_call_validate_loops
#assert_std3 stepV3_wp_call_validate_twins
#assert_std3 brep_stepv3_validate_loops_wp
#assert_std3 brep_stepv3_validate_twins_wp

end LeanQbe.T.Examples.BRep.Proofs
