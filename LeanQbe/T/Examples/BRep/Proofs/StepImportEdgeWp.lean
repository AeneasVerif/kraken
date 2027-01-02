/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.StepImport
public import LeanQbe.T.Examples.BRep.Spec.StepImport
public import LeanQbe.T.Examples.BRep.Proofs.StepImportMath
public import LeanQbe.T.Examples.BRep.Proofs.StepImportGraphMath
public import LeanQbe.T.Examples.BRep.Proofs.StepImportWpKit
public import LeanQbe.T.Examples.BRep.Proofs.StepImportLexWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportRealWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportIdxWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportGeomWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportPointAxWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportAx2Wp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportSurfWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Tier-1 WP Proofs — Edge Curve Parsers (`StepImportEdgeWp.lean`)

100% Tier-1 full functional WP proofs (`<= std3`, `0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`)
for functions `24a` (`brep_stepimp_parse_edge_geom`) and `24` (`brep_stepimp_parse_edge_curve`,
EXPORT 6) of `BRep/Src/StepImport.lean`.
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
open LeanQbe.T.Examples.BRep.Src.StepImport
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs.StepImpKit
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable Call Combinators (24a, 24) & `StepImpEdgeAt` Framing Helpers -/

public theorem wp_call_stepimp_parse_edge_geom {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aIdx aGi aOut : Arg Val i64} {idxPtr giBv outPtr bufPtr entsPtr : BitVec 64}
    {raw : List UInt8} {ents : List StepImpEntModel} {ed0 : StepImpEdgeModel}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_parse_edge_geom" brepStepimpParseEdgeGeomSpec)
    (hGiLt : giBv.toNat < ents.length) (hOutNe : outPtr ≠ 0#64)
    (hOutWrap : outPtr.toNat + 160 < 2 ^ 64)
    (hAxZ : ed0.ax2 = stepImpZeroAx2) (hR1Z : ed0.r1S6 = 0)
    (hR2Z : ed0.r2S6 = 0) (hBsZ : ed0.bsDeg = 0)
    (hm : (StepImpEdgeAt outPtr ed0 ⋆ R) m)
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR)
    (h1 : aIdx.val = idxPtr := by rfl) (h2 : aGi.val = giBv := by rfl)
    (h3 : aOut.val = outPtr := by rfl)
    (hkNone : stepImpParseEdgeGeomPure raw ents (ents.getD giBv.toNat default) ed0 = none →
      ∀ m', (region outPtr 160 ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 stepImpErrSyntaxRc, PUnit.unit)) m')
    (hkSome : ∀ ed', stepImpParseEdgeGeomPure raw ents (ents.getD giBv.toNat default) ed0 =
      some ed' →
      ∀ m', (StepImpEdgeAt outPtr ed' ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 stepImpOkRc, PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepimp_parse_edge_geom" (aIdx, aGi, aOut, PUnit.unit) k) m := by
  cases hR : stepImpParseEdgeGeomPure raw ents (ents.getD giBv.toNat default) ed0 with
  | none =>
    refine ⟨fun res m' => res.1 = BitVec.ofNat 64 stepImpErrSyntaxRc ∧ (region outPtr 160 ⋆ R) m',
      X, ?_, fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; rw [hr]; exact hkNone hR m' hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpParseEdgeGeomSpec, vals]; rw [h1, h2, h3]
    refine ⟨bufPtr, entsPtr, raw, ents, ed0, R, hGiLt, hOutNe, hOutWrap,
      hAxZ, hR1Z, hR2Z, hBsZ, hm, hRo, ?_⟩
    rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩
  | some ed' =>
    refine ⟨fun res m' => res.1 = BitVec.ofNat 64 stepImpOkRc ∧ (StepImpEdgeAt outPtr ed' ⋆ R) m',
      X, ?_, fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; rw [hr]; exact hkSome ed' hR m' hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpParseEdgeGeomSpec, vals]; rw [h1, h2, h3]
    refine ⟨bufPtr, entsPtr, raw, ents, ed0, R, hGiLt, hOutNe, hOutWrap,
      hAxZ, hR1Z, hR2Z, hBsZ, hm, hRo, ?_⟩
    rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩

public theorem wp_call_stepimp_parse_edge_curve {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aIdx aEid aOut : Arg Val i64} {idxPtr eidBv outPtr bufPtr entsPtr : BitVec 64}
    {raw : List UInt8} {ents : List StepImpEntModel} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_parse_edge_curve" brepStepimpParseEdgeCurveSpec)
    (hOutNe : outPtr ≠ 0#64) (hOutWrap : outPtr.toNat + 160 < 2 ^ 64)
    (hm : (region outPtr 160 ⋆ R) m)
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR)
    (h1 : aIdx.val = idxPtr := by rfl) (h2 : aEid.val = eidBv := by rfl)
    (h3 : aOut.val = outPtr := by rfl)
    (hkNone : stepImpParseEdgeCurvePure raw ents eidBv.toNat = none →
      ∀ m', (region outPtr 160 ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 stepImpErrSyntaxRc, PUnit.unit)) m')
    (hkSome : ∀ ed, stepImpParseEdgeCurvePure raw ents eidBv.toNat = some ed →
      ∀ m', (StepImpEdgeAt outPtr ed ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 stepImpOkRc, PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepimp_parse_edge_curve" (aIdx, aEid, aOut, PUnit.unit) k) m := by
  cases hR : stepImpParseEdgeCurvePure raw ents eidBv.toNat with
  | none =>
    refine ⟨fun res m' => res.1 = BitVec.ofNat 64 stepImpErrSyntaxRc ∧ (region outPtr 160 ⋆ R) m',
      X, ?_, fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; rw [hr]; exact hkNone hR m' hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpParseEdgeCurveSpec, vals]; rw [h1, h2, h3]
    right; refine ⟨bufPtr, entsPtr, raw, ents, R, hOutNe, hOutWrap, hm, hRo, ?_⟩
    rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩
  | some ed =>
    refine ⟨fun res m' => res.1 = BitVec.ofNat 64 stepImpOkRc ∧ (StepImpEdgeAt outPtr ed ⋆ R) m',
      X, ?_, fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; rw [hr]; exact hkSome ed hR m' hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpParseEdgeCurveSpec, vals]; rw [h1, h2, h3]
    right; refine ⟨bufPtr, entsPtr, raw, ents, R, hOutNe, hOutWrap, hm, hRo, ?_⟩
    rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩

private theorem si_edge_to_r160 {p : BitVec 64} {ed : StepImpEdgeModel} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (StepImpEdgeAt p ed ⋆ R) m) : (region p 160 ⋆ R) m :=
  sep_mono (fun _ he => edge_to_region160 he) h

/-- Unpacked helper predicate representing all fields of `StepImpEdgeAt p ed` except `curveKind`. -/
private def EdgeNoKind (p : BitVec 64) (ed : StepImpEdgeModel) : Mem 64 → Prop :=
  stepImpCell32 p (BitVec.ofNat 32 ed.entityId) ⋆
  stepImpCell32 (p + 8#64) (BitVec.ofNat 32 ed.sameSense) ⋆
  stepImpCell32 (p + 12#64) (BitVec.ofNat 32 ed.bsDeg) ⋆
  StepImpVec3At (p + 16#64) ed.v0 ⋆
  StepImpVec3At (p + 40#64) ed.v1 ⋆
  StepImpAx2At (p + 64#64) ed.ax2 ⋆
  cell64 (p + 136#64) (BitVec.ofInt 64 ed.r1S6) ⋆
  cell64 (p + 144#64) (BitVec.ofInt 64 ed.r2S6) ⋆
  stepImpCell32 (p + 152#64) (BitVec.ofNat 32 ed.v0Id) ⋆
  stepImpCell32 (p + 156#64) (BitVec.ofNat 32 ed.v1Id)

private theorem si_edge_split_kind (p : BitVec 64) (ed : StepImpEdgeModel) :
    StepImpEdgeAt p ed = (stepImpCell32 (p + 4#64) (BitVec.ofNat 32 ed.curveKind) ⋆
      EdgeNoKind p ed) := by
  unfold StepImpEdgeAt EdgeNoKind
  have h1 : (stepImpCell32 p (BitVec.ofNat 32 ed.entityId) ⋆
      stepImpCell32 (p + 4#64) (BitVec.ofNat 32 ed.curveKind)) =
      (stepImpCell32 (p + 4#64) (BitVec.ofNat 32 ed.curveKind) ⋆
       stepImpCell32 p (BitVec.ofNat 32 ed.entityId)) := sep_comm _ _
  rw [h1]; simp only [sep_assoc]

private theorem si_edge_store_kind {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {p : BitVec 64} {ed : StepImpEdgeModel} {gk : Nat} {aVal : Arg Val i32}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hm : (StepImpEdgeAt p ed ⋆ R) m)
    (hV : aVal.val = BitVec.ofNat 32 gk := by rfl)
    (hk : ∀ m', (StepImpEdgeAt p { ed with curveKind := gk } ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i32) aVal (Arg.var (p + 4)) k) m := by
  rw [si_edge_split_kind, sep_assoc] at hm
  apply wp_store_cell32 (val := BitVec.ofNat 32 gk) hm rfl hV; intro m1 hm1
  have hm1' : (StepImpEdgeAt p { ed with curveKind := gk } ⋆ R) m1 := by
    rw [si_edge_split_kind, sep_assoc]; exact hm1
  exact hk m1 hm1'

private def EdgeNoBsDeg (p : BitVec 64) (ed : StepImpEdgeModel) : Mem 64 → Prop :=
  (stepImpCell32 p (BitVec.ofNat 32 ed.entityId) ⋆
   stepImpCell32 (p + 4#64) (BitVec.ofNat 32 ed.curveKind) ⋆
   stepImpCell32 (p + 8#64) (BitVec.ofNat 32 ed.sameSense)) ⋆
  StepImpVec3At (p + 16#64) ed.v0 ⋆
  StepImpVec3At (p + 40#64) ed.v1 ⋆
  StepImpAx2At (p + 64#64) ed.ax2 ⋆
  cell64 (p + 136#64) (BitVec.ofInt 64 ed.r1S6) ⋆
  cell64 (p + 144#64) (BitVec.ofInt 64 ed.r2S6) ⋆
  stepImpCell32 (p + 152#64) (BitVec.ofNat 32 ed.v0Id) ⋆
  stepImpCell32 (p + 156#64) (BitVec.ofNat 32 ed.v1Id)

private theorem si_edge_split_bsdeg (p : BitVec 64) (ed : StepImpEdgeModel) :
    StepImpEdgeAt p ed = (stepImpCell32 (p + 12#64) (BitVec.ofNat 32 ed.bsDeg) ⋆
      EdgeNoBsDeg p ed) := by
  unfold StepImpEdgeAt EdgeNoBsDeg
  have h1 : ((stepImpCell32 p (BitVec.ofNat 32 ed.entityId) ⋆
      stepImpCell32 (p + 4#64) (BitVec.ofNat 32 ed.curveKind) ⋆
      stepImpCell32 (p + 8#64) (BitVec.ofNat 32 ed.sameSense)) ⋆
      stepImpCell32 (p + 12#64) (BitVec.ofNat 32 ed.bsDeg)) =
      (stepImpCell32 (p + 12#64) (BitVec.ofNat 32 ed.bsDeg) ⋆
       (stepImpCell32 p (BitVec.ofNat 32 ed.entityId) ⋆
        stepImpCell32 (p + 4#64) (BitVec.ofNat 32 ed.curveKind) ⋆
        stepImpCell32 (p + 8#64) (BitVec.ofNat 32 ed.sameSense))) := sep_comm _ _
  rw [h1]; simp only [sep_assoc]

private theorem si_edge_store_bsdeg {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {p : BitVec 64} {ed : StepImpEdgeModel} {deg : Nat} {aVal : Arg Val i32}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hm : (StepImpEdgeAt p ed ⋆ R) m)
    (hV : aVal.val = BitVec.ofNat 32 deg := by rfl)
    (hk : ∀ m', (StepImpEdgeAt p { ed with bsDeg := deg } ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i32) aVal (Arg.var (p + 12)) k) m := by
  rw [si_edge_split_bsdeg, sep_assoc] at hm
  apply wp_store_cell32 (val := BitVec.ofNat 32 deg) hm rfl hV; intro m1 hm1
  have hm1' : (StepImpEdgeAt p { ed with bsDeg := deg } ⋆ R) m1 := by
    rw [si_edge_split_bsdeg, sep_assoc]; exact hm1
  exact hk m1 hm1'

private def EdgeNoAx2 (p : BitVec 64) (ed : StepImpEdgeModel) : Mem 64 → Prop :=
  (stepImpCell32 p (BitVec.ofNat 32 ed.entityId) ⋆
   stepImpCell32 (p + 4#64) (BitVec.ofNat 32 ed.curveKind) ⋆
   stepImpCell32 (p + 8#64) (BitVec.ofNat 32 ed.sameSense) ⋆
   stepImpCell32 (p + 12#64) (BitVec.ofNat 32 ed.bsDeg) ⋆
   StepImpVec3At (p + 16#64) ed.v0 ⋆
   StepImpVec3At (p + 40#64) ed.v1) ⋆
  cell64 (p + 136#64) (BitVec.ofInt 64 ed.r1S6) ⋆
  cell64 (p + 144#64) (BitVec.ofInt 64 ed.r2S6) ⋆
  stepImpCell32 (p + 152#64) (BitVec.ofNat 32 ed.v0Id) ⋆
  stepImpCell32 (p + 156#64) (BitVec.ofNat 32 ed.v1Id)

private theorem si_edge_split_ax2 (p : BitVec 64) (ed : StepImpEdgeModel) :
    StepImpEdgeAt p ed = (StepImpAx2At (p + 64#64) ed.ax2 ⋆ EdgeNoAx2 p ed) := by
  unfold StepImpEdgeAt EdgeNoAx2
  have h1 : ((stepImpCell32 p (BitVec.ofNat 32 ed.entityId) ⋆
      stepImpCell32 (p + 4#64) (BitVec.ofNat 32 ed.curveKind) ⋆
      stepImpCell32 (p + 8#64) (BitVec.ofNat 32 ed.sameSense) ⋆
      stepImpCell32 (p + 12#64) (BitVec.ofNat 32 ed.bsDeg) ⋆
      StepImpVec3At (p + 16#64) ed.v0 ⋆
      StepImpVec3At (p + 40#64) ed.v1) ⋆
      StepImpAx2At (p + 64#64) ed.ax2) =
      (StepImpAx2At (p + 64#64) ed.ax2 ⋆
       (stepImpCell32 p (BitVec.ofNat 32 ed.entityId) ⋆
        stepImpCell32 (p + 4#64) (BitVec.ofNat 32 ed.curveKind) ⋆
        stepImpCell32 (p + 8#64) (BitVec.ofNat 32 ed.sameSense) ⋆
        stepImpCell32 (p + 12#64) (BitVec.ofNat 32 ed.bsDeg) ⋆
        StepImpVec3At (p + 16#64) ed.v0 ⋆
        StepImpVec3At (p + 40#64) ed.v1)) := sep_comm _ _
  rw [h1]; simp only [sep_assoc]

private theorem si_edge_focus_ax2 {p : BitVec 64} {ed : StepImpEdgeModel} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (StepImpEdgeAt p ed ⋆ R) m) :
    (region (p + 64#64) 72 ⋆ (EdgeNoAx2 p ed ⋆ R)) m := by
  rw [si_edge_split_ax2, sep_assoc] at h
  exact sep_mono (fun _ ha => ax2_to_region72 ha) h

private theorem si_edge_unfocus_ax2 {p : BitVec 64} {ed : StepImpEdgeModel} {ax : StepImpAx2Model}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (StepImpAx2At (p + 64#64) ax ⋆ (EdgeNoAx2 p ed ⋆ R)) m) :
    (StepImpEdgeAt p { ed with ax2 := ax } ⋆ R) m := by
  rw [si_edge_split_ax2, sep_assoc]; exact h

private theorem si_edge_fail_ax2 {p : BitVec 64} {ed : StepImpEdgeModel} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (region (p + 64#64) 72 ⋆ (EdgeNoAx2 p ed ⋆ R)) m) :
    (region p 160 ⋆ R) m := by
  have h1 : (region (p + 64#64) 72 ⋆ (EdgeNoAx2 p ed ⋆ R)) m := h
  obtain ⟨mA, mB, hu, hd, hmA, hmB⟩ := sep_iff.mp h1
  -- Reconstruct dummy StepImpAx2At from region 72 via region_to_cell_bits
  rw [region72_split_ax2, region24_split, region24_split, region24_split] at hmA
  obtain ⟨m01, m2, hu01, hd01, hm01, hm2⟩ := sep_iff.mp hmA
  obtain ⟨m0, m1, hu0, hd0, hm0, hm1⟩ := sep_iff.mp hm01
  have toV : ∀ a m', (stepImpSlot64 a ⋆ stepImpSlot64 (a + 8#64) ⋆ stepImpSlot64 (a + 16#64)) m' →
      ∃ v : StepImpVec3Model, StepImpVec3At a v m' := by
    intro a m' hm'
    obtain ⟨mxy, mz, huxz, hdxz, hmxy, ⟨vz, hmz⟩⟩ := sep_iff.mp hm'
    obtain ⟨mx, my, huxy, hdxy, ⟨vx, hmx⟩, ⟨vy, hmy⟩⟩ := sep_iff.mp hmxy
    refine ⟨{ xS6 := vx.toInt, yS6 := vy.toInt, zS6 := vz.toInt }, ?_⟩
    unfold StepImpVec3At; simp only [BitVec.ofInt_toInt]
    exact sep_iff.mpr ⟨mxy, mz, huxz, hdxz, sep_iff.mpr ⟨mx, my, huxy, hdxy, hmx, hmy⟩, hmz⟩
  obtain ⟨v0, hv0⟩ := toV _ _ hm0
  obtain ⟨v1, hv1⟩ := toV _ _ hm1
  obtain ⟨v2, hv2⟩ := toV _ _ hm2
  have hAx : StepImpAx2At (p + 64#64) { orig := v0, ax := v1, refDir := v2 } mA :=
    sep_iff.mpr ⟨m01, m2, hu01, hd01, sep_iff.mpr ⟨m0, m1, hu0, hd0, hv0, hv1⟩, hv2⟩
  exact si_edge_to_r160 (si_edge_unfocus_ax2 (sep_iff.mpr ⟨mA, mB, hu, hd, hAx, hmB⟩))

private def EdgeNoR1 (p : BitVec 64) (ed : StepImpEdgeModel) : Mem 64 → Prop :=
  (stepImpCell32 p (BitVec.ofNat 32 ed.entityId) ⋆
   stepImpCell32 (p + 4#64) (BitVec.ofNat 32 ed.curveKind) ⋆
   stepImpCell32 (p + 8#64) (BitVec.ofNat 32 ed.sameSense) ⋆
   stepImpCell32 (p + 12#64) (BitVec.ofNat 32 ed.bsDeg) ⋆
   StepImpVec3At (p + 16#64) ed.v0 ⋆
   StepImpVec3At (p + 40#64) ed.v1 ⋆
   StepImpAx2At (p + 64#64) ed.ax2) ⋆
  cell64 (p + 144#64) (BitVec.ofInt 64 ed.r2S6) ⋆
  stepImpCell32 (p + 152#64) (BitVec.ofNat 32 ed.v0Id) ⋆
  stepImpCell32 (p + 156#64) (BitVec.ofNat 32 ed.v1Id)

private theorem si_edge_split_r1 (p : BitVec 64) (ed : StepImpEdgeModel) :
    StepImpEdgeAt p ed = (cell64 (p + 136#64) (BitVec.ofInt 64 ed.r1S6) ⋆ EdgeNoR1 p ed) := by
  unfold StepImpEdgeAt EdgeNoR1
  have h1 : ((stepImpCell32 p (BitVec.ofNat 32 ed.entityId) ⋆
      stepImpCell32 (p + 4#64) (BitVec.ofNat 32 ed.curveKind) ⋆
      stepImpCell32 (p + 8#64) (BitVec.ofNat 32 ed.sameSense) ⋆
      stepImpCell32 (p + 12#64) (BitVec.ofNat 32 ed.bsDeg) ⋆
      StepImpVec3At (p + 16#64) ed.v0 ⋆
      StepImpVec3At (p + 40#64) ed.v1 ⋆
      StepImpAx2At (p + 64#64) ed.ax2) ⋆
      cell64 (p + 136#64) (BitVec.ofInt 64 ed.r1S6)) =
      (cell64 (p + 136#64) (BitVec.ofInt 64 ed.r1S6) ⋆
       (stepImpCell32 p (BitVec.ofNat 32 ed.entityId) ⋆
        stepImpCell32 (p + 4#64) (BitVec.ofNat 32 ed.curveKind) ⋆
        stepImpCell32 (p + 8#64) (BitVec.ofNat 32 ed.sameSense) ⋆
        stepImpCell32 (p + 12#64) (BitVec.ofNat 32 ed.bsDeg) ⋆
        StepImpVec3At (p + 16#64) ed.v0 ⋆
        StepImpVec3At (p + 40#64) ed.v1 ⋆
        StepImpAx2At (p + 64#64) ed.ax2)) := sep_comm _ _
  rw [h1]; simp only [sep_assoc]

private theorem si_edge_focus_r1 {p : BitVec 64} {ed : StepImpEdgeModel} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (StepImpEdgeAt p ed ⋆ R) m) :
    (stepImpSlot64 (p + 136#64) ⋆ (EdgeNoR1 p ed ⋆ R)) m := by
  rw [si_edge_split_r1, sep_assoc] at h; exact sep_mono (fun _ hc => ⟨_, hc⟩) h

private theorem si_edge_unfocus_r1 {p : BitVec 64} {ed : StepImpEdgeModel} {r1 : Int}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 (p + 136#64) (BitVec.ofInt 64 r1) ⋆ (EdgeNoR1 p ed ⋆ R)) m) :
    (StepImpEdgeAt p { ed with r1S6 := r1 } ⋆ R) m := by
  rw [si_edge_split_r1, sep_assoc]; exact h

private theorem si_edge_fail_r1 {p : BitVec 64} {ed : StepImpEdgeModel} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (stepImpSlot64 (p + 136#64) ⋆ (EdgeNoR1 p ed ⋆ R)) m) :
    (region p 160 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨v, hv⟩, hm2⟩ := sep_iff.mp h
  have h1 : (cell64 (p + 136#64) (BitVec.ofInt 64 v.toInt) ⋆ (EdgeNoR1 p ed ⋆ R)) m := by
    rw [BitVec.ofInt_toInt]; exact sep_iff.mpr ⟨m1, m2, hu, hd, hv, hm2⟩
  exact si_edge_to_r160 (si_edge_unfocus_r1 h1)

private def EdgeNoR2 (p : BitVec 64) (ed : StepImpEdgeModel) : Mem 64 → Prop :=
  (stepImpCell32 p (BitVec.ofNat 32 ed.entityId) ⋆
   stepImpCell32 (p + 4#64) (BitVec.ofNat 32 ed.curveKind) ⋆
   stepImpCell32 (p + 8#64) (BitVec.ofNat 32 ed.sameSense) ⋆
   stepImpCell32 (p + 12#64) (BitVec.ofNat 32 ed.bsDeg) ⋆
   StepImpVec3At (p + 16#64) ed.v0 ⋆
   StepImpVec3At (p + 40#64) ed.v1 ⋆
   StepImpAx2At (p + 64#64) ed.ax2 ⋆
   cell64 (p + 136#64) (BitVec.ofInt 64 ed.r1S6)) ⋆
  stepImpCell32 (p + 152#64) (BitVec.ofNat 32 ed.v0Id) ⋆
  stepImpCell32 (p + 156#64) (BitVec.ofNat 32 ed.v1Id)

private theorem si_edge_split_r2 (p : BitVec 64) (ed : StepImpEdgeModel) :
    StepImpEdgeAt p ed = (cell64 (p + 144#64) (BitVec.ofInt 64 ed.r2S6) ⋆ EdgeNoR2 p ed) := by
  unfold StepImpEdgeAt EdgeNoR2
  have h1 : ((stepImpCell32 p (BitVec.ofNat 32 ed.entityId) ⋆
      stepImpCell32 (p + 4#64) (BitVec.ofNat 32 ed.curveKind) ⋆
      stepImpCell32 (p + 8#64) (BitVec.ofNat 32 ed.sameSense) ⋆
      stepImpCell32 (p + 12#64) (BitVec.ofNat 32 ed.bsDeg) ⋆
      StepImpVec3At (p + 16#64) ed.v0 ⋆
      StepImpVec3At (p + 40#64) ed.v1 ⋆
      StepImpAx2At (p + 64#64) ed.ax2 ⋆
      cell64 (p + 136#64) (BitVec.ofInt 64 ed.r1S6)) ⋆
      cell64 (p + 144#64) (BitVec.ofInt 64 ed.r2S6)) =
      (cell64 (p + 144#64) (BitVec.ofInt 64 ed.r2S6) ⋆
       (stepImpCell32 p (BitVec.ofNat 32 ed.entityId) ⋆
        stepImpCell32 (p + 4#64) (BitVec.ofNat 32 ed.curveKind) ⋆
        stepImpCell32 (p + 8#64) (BitVec.ofNat 32 ed.sameSense) ⋆
        stepImpCell32 (p + 12#64) (BitVec.ofNat 32 ed.bsDeg) ⋆
        StepImpVec3At (p + 16#64) ed.v0 ⋆
        StepImpVec3At (p + 40#64) ed.v1 ⋆
        StepImpAx2At (p + 64#64) ed.ax2 ⋆
        cell64 (p + 136#64) (BitVec.ofInt 64 ed.r1S6))) := sep_comm _ _
  rw [h1]; simp only [sep_assoc]

private theorem si_edge_focus_r2 {p : BitVec 64} {ed : StepImpEdgeModel} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (StepImpEdgeAt p ed ⋆ R) m) :
    (stepImpSlot64 (p + 144#64) ⋆ (EdgeNoR2 p ed ⋆ R)) m := by
  rw [si_edge_split_r2, sep_assoc] at h; exact sep_mono (fun _ hc => ⟨_, hc⟩) h

private theorem si_edge_unfocus_r2 {p : BitVec 64} {ed : StepImpEdgeModel} {r2 : Int}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 (p + 144#64) (BitVec.ofInt 64 r2) ⋆ (EdgeNoR2 p ed ⋆ R)) m) :
    (StepImpEdgeAt p { ed with r2S6 := r2 } ⋆ R) m := by
  rw [si_edge_split_r2, sep_assoc]; exact h

private theorem si_edge_fail_r2 {p : BitVec 64} {ed : StepImpEdgeModel} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (stepImpSlot64 (p + 144#64) ⋆ (EdgeNoR2 p ed ⋆ R)) m) :
    (region p 160 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨v, hv⟩, hm2⟩ := sep_iff.mp h
  have h1 : (cell64 (p + 144#64) (BitVec.ofInt 64 v.toInt) ⋆ (EdgeNoR2 p ed ⋆ R)) m := by
    rw [BitVec.ofInt_toInt]; exact sep_iff.mpr ⟨m1, m2, hu, hd, hv, hm2⟩
  exact si_edge_to_r160 (si_edge_unfocus_r2 h1)

private theorem si_edge_focus_orig {p : BitVec 64} {ed : StepImpEdgeModel} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (StepImpEdgeAt p ed ⋆ R) m) :
    (region (p + 64#64) 24 ⋆
      ((StepImpVec3At (p + 64#64 + 24#64) ed.ax2.ax ⋆
        StepImpVec3At (p + 64#64 + 48#64) ed.ax2.refDir) ⋆ (EdgeNoAx2 p ed ⋆ R))) m := by
  rw [si_edge_split_ax2, sep_assoc] at h
  unfold StepImpAx2At at h
  rw [sep_assoc, sep_assoc] at h
  exact sep_mono (fun _ hv => vec3_to_region24 hv)
    (sep_mono_r (fun _ h2 => by rwa [← sep_assoc] at h2) h)

private theorem si_edge_unfocus_orig {p : BitVec 64} {ed : StepImpEdgeModel}
    {orig : StepImpVec3Model} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (StepImpVec3At (p + 64#64) orig ⋆
      ((StepImpVec3At (p + 64#64 + 24#64) ed.ax2.ax ⋆
        StepImpVec3At (p + 64#64 + 48#64) ed.ax2.refDir) ⋆ (EdgeNoAx2 p ed ⋆ R))) m) :
    (StepImpEdgeAt p { ed with ax2 := { ed.ax2 with orig := orig } } ⋆ R) m := by
  rw [si_edge_split_ax2, sep_assoc]
  have hAx : StepImpAx2At (p + 64#64) { ed.ax2 with orig := orig } =
      (StepImpVec3At (p + 64#64) orig ⋆
       StepImpVec3At (p + 64#64 + 24#64) ed.ax2.ax ⋆
       StepImpVec3At (p + 64#64 + 48#64) ed.ax2.refDir) := rfl
  have hNo : EdgeNoAx2 p { ed with ax2 := { ed.ax2 with orig := orig } } = EdgeNoAx2 p ed := rfl
  rw [hAx, hNo]; exact sep_cast (by sep_perm!) h

private theorem si_edge_fail_orig {p : BitVec 64} {ed : StepImpEdgeModel} {R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (region (p + 64#64) 24 ⋆
      ((StepImpVec3At (p + 64#64 + 24#64) ed.ax2.ax ⋆
        StepImpVec3At (p + 64#64 + 48#64) ed.ax2.refDir) ⋆ (EdgeNoAx2 p ed ⋆ R))) m) :
    (region p 160 ⋆ R) m := by
  have hR72 : (region (p + 64#64) 72 ⋆ (EdgeNoAx2 p ed ⋆ R)) m := by
    rw [region72_split_ax2]
    have h1 := sep_mono_r (fun _ hm1 => sep_mono (fun _ hm2 =>
      sep_mono (fun _ ha => vec3_to_region24 ha)
        (sep_mono_r (fun _ hb => vec3_to_region24 hb) hm2)) hm1) h
    have h2 : (region (p + 64#64) 24 ⋆
        ((region (p + 64#64 + 24#64) 24 ⋆ region (p + 64#64 + 48#64) 24) ⋆
         (EdgeNoAx2 p ed ⋆ R))) m := h1
    exact sep_cast (by sep_perm!) h2
  exact si_edge_fail_ax2 hR72

private theorem si_edge_focus_ax {p : BitVec 64} {ed : StepImpEdgeModel} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (StepImpEdgeAt p ed ⋆ R) m) :
    (region (p + 88#64) 24 ⋆
      ((StepImpVec3At (p + 64#64) ed.ax2.orig ⋆
        StepImpVec3At (p + 64#64 + 48#64) ed.ax2.refDir) ⋆ (EdgeNoAx2 p ed ⋆ R))) m := by
  rw [si_edge_split_ax2, sep_assoc] at h
  unfold StepImpAx2At at h
  have hOff : p + 64#64 + 24#64 = p + 88#64 := by bv_omega
  rw [hOff] at h
  have h1 : (StepImpVec3At (p + 88#64) ed.ax2.ax ⋆
      ((StepImpVec3At (p + 64#64) ed.ax2.orig ⋆
        StepImpVec3At (p + 64#64 + 48#64) ed.ax2.refDir) ⋆ (EdgeNoAx2 p ed ⋆ R))) m := by
    rw [sep_assoc, sep_assoc] at h
    rw [← sep_assoc, sep_comm (StepImpVec3At (p + 64#64) _), sep_assoc] at h
    rw [← sep_assoc (StepImpVec3At (p + 64#64) _)] at h
    exact h
  exact sep_mono (fun _ hv => vec3_to_region24 hv) h1

private theorem si_edge_unfocus_ax {p : BitVec 64} {ed : StepImpEdgeModel}
    {ax : StepImpVec3Model} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (StepImpVec3At (p + 88#64) ax ⋆
      ((StepImpVec3At (p + 64#64) ed.ax2.orig ⋆
        StepImpVec3At (p + 64#64 + 48#64) ed.ax2.refDir) ⋆ (EdgeNoAx2 p ed ⋆ R))) m) :
    (StepImpEdgeAt p { ed with ax2 := { ed.ax2 with ax := ax } } ⋆ R) m := by
  rw [si_edge_split_ax2, sep_assoc]; unfold StepImpAx2At
  have hOff : p + 64#64 + 24#64 = p + 88#64 := by bv_omega
  rw [hOff]
  rw [sep_assoc (StepImpVec3At (p + 64#64) _)] at h
  rw [← sep_assoc, sep_comm (StepImpVec3At (p + 88#64) _), sep_assoc] at h
  rwa [← sep_assoc, ← sep_assoc] at h

private theorem si_edge_fail_ax {p : BitVec 64} {ed : StepImpEdgeModel} {R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (region (p + 88#64) 24 ⋆
      ((StepImpVec3At (p + 64#64) ed.ax2.orig ⋆
        StepImpVec3At (p + 64#64 + 48#64) ed.ax2.refDir) ⋆ (EdgeNoAx2 p ed ⋆ R))) m) :
    (region p 160 ⋆ R) m := by
  have hOff : p + 64#64 + 24#64 = p + 88#64 := by bv_omega
  have hR72 : (region (p + 64#64) 72 ⋆ (EdgeNoAx2 p ed ⋆ R)) m := by
    rw [region72_split_ax2, hOff]
    have h1 := sep_mono_r (fun _ hm1 => sep_mono (fun _ hm2 =>
      sep_mono (fun _ ha => vec3_to_region24 ha)
        (sep_mono_r (fun _ hb => vec3_to_region24 hb) hm2)) hm1) h
    rw [sep_assoc (region (p + 64#64) 24)] at h1
    rw [← sep_assoc, sep_comm (region (p + 88#64) 24), sep_assoc] at h1
    rwa [← sep_assoc, ← sep_assoc] at h1
  exact si_edge_fail_ax2 hR72

/-! ## 2. Modular Pure Helpers & Branch WP Lemmas (`LINE`, `CIRCLE`/`ELLIPSE`, `BSPLINE`) -/

private theorem si_u64End_err_e {raw : List UInt8} (hMax : raw.length ≤ stepImpMaxLen) :
    stepImpU64End raw stepImpErr.toNat = none := by
  have hGe : ¬ (stepImpErr.toNat < raw.length) := by
    unfold stepImpErr stepImpMaxLen at *; simp; omega
  unfold stepImpU64End stepImpU64EndFuel; simp [hGe]

private noncomputable def siEdgeLinePure (raw : List UInt8) (ents : List StepImpEntModel)
    (gEnt : StepImpEntModel) (ed0 : StepImpEdgeModel) : Option StepImpEdgeModel := do
  let lp0 ← stepImpSkipOpenName raw gEnt.payloadOff
  let (ptId, lp1) ← stepImpParseRef raw lp0
  let lp2 ← stepImpSkipWs raw lp1
  let lp3 ← stepImpMatchChunk raw lp2 44 1
  let (vecId, _) ← stepImpParseRef raw lp3
  let ptI ← stepImpFindEntity ents ptId
  let vecI ← stepImpFindEntity ents vecId
  let ptE := ents.getD ptI default
  let vecE := ents.getD vecI default
  if ptE.kind != stepImpKCartesianPoint || vecE.kind != stepImpKVector then none
  let orig ← stepImpParsePoint3Pure raw ptE.payloadOff
  let vp0 ← stepImpSkipOpenName raw vecE.payloadOff
  let (dirId, vp1) ← stepImpParseRef raw vp0
  let dirI ← stepImpFindEntity ents dirId
  let dirE := ents.getD dirI default
  if dirE.kind != stepImpKDirection then none
  let ax ← stepImpParsePoint3Pure raw dirE.payloadOff
  let vp2 ← stepImpSkipWs raw vp1
  let vp3 ← stepImpMatchChunk raw vp2 44 1
  let vp4 ← stepImpSkipWs raw vp3
  let (mag, _) ← stepImpParseFixedS6Core raw vp4
  some { ed0 with
         curveKind := gEnt.kind,
         ax2 := { orig := orig, ax := ax, refDir := { xS6 := 0, yS6 := 0, zS6 := 0 } },
         r1S6 := mag }

private noncomputable def siEdgeCircEllPure (raw : List UInt8) (ents : List StepImpEntModel)
    (gEnt : StepImpEntModel) (ed0 : StepImpEdgeModel) : Option StepImpEdgeModel := do
  let cp0 ← stepImpSkipOpenName raw gEnt.payloadOff
  let (axId, cp1) ← stepImpParseRef raw cp0
  let ax2 ← stepImpParseAx2Pure raw ents axId
  let cp2 ← stepImpSkipWs raw cp1
  let cp3 ← stepImpMatchChunk raw cp2 44 1
  let cp4 ← stepImpSkipWs raw cp3
  let (r1, cp5) ← stepImpParseFixedS6Core raw cp4
  let cp6 ← stepImpSkipWs raw cp5
  if gEnt.kind == stepImpKEllipse then
    let cp7 ← stepImpMatchChunk raw cp6 44 1
    let cp8 ← stepImpSkipWs raw cp7
    let (r2, cp9) ← stepImpParseFixedS6Core raw cp8
    let cp10 ← stepImpSkipWs raw cp9
    let _ ← stepImpMatchChunk raw cp10 41 1
    some { ed0 with curveKind := gEnt.kind, ax2 := ax2, r1S6 := r1, r2S6 := r2 }
  else
    let _ ← stepImpMatchChunk raw cp6 41 1
    some { ed0 with curveKind := gEnt.kind, ax2 := ax2, r1S6 := r1 }

private noncomputable def siEdgeBSplineTail (raw : List UInt8) (gEnt : StepImpEntModel)
    (ed0 : StepImpEdgeModel) (bp0 : Nat) : Option StepImpEdgeModel := do
  let bp1 ← stepImpSkipWs raw bp0
  let dEn ← stepImpU64End raw bp1
  let deg := stepImpU64Val raw bp1 dEn
  some { ed0 with curveKind := gEnt.kind, bsDeg := deg % 2 ^ 32 }

/-- Second half of `LINE` branch: parse `VECTOR`'s `DIRECTION` (`out->ax2.ax`) +
  magnitude (`out->r1_s6`). -/
private theorem wp_edge_line_vec {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {idxPtr bufPtr entsPtr outPtr : BitVec 64}
    {raw : List UInt8} {ents : List StepImpEntModel} {gEnt : StepImpEntModel}
    {ed0 : StepImpEdgeModel} {orig : StepImpVec3Model} {vecI : Nat}
    {R : Mem 64 → Prop} {m2 : Mem 64}
    {h8 h9 h10 h11 h12 h13 : Ty.bool = i64.mask}
    (hFind : Γ.Has "brep_stepimp_find_entity" brepStepimpFindEntitySpec)
    (hSkipName : Γ.Has "brep_stepimp_skip_open_name" brepStepimpSkipOpenNameSpec)
    (hParseRef : Γ.Has "brep_stepimp_parse_ref" brepStepimpParseRefSpec)
    (hPt3 : Γ.Has "brep_stepimp_parse_point3" brepStepimpParsePoint3Spec)
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hMatch : Γ.Has "brep_stepimp_match_chunk" brepStepimpMatchChunkSpec)
    (hFixed : Γ.Has "brep_stepimp_parse_fixed_s6_into" brepStepimpParseFixedS6IntoSpec)
    (hOut88Ne : outPtr + 88#64 ≠ 0#64) (hAxZ : ed0.ax2 = stepImpZeroAx2)
    (hVecLt : vecI < ents.length)
    (hm2E : (StepImpEdgeAt outPtr
      { ed0 with curveKind := gEnt.kind, ax2 := { ed0.ax2 with orig := orig } } ⋆ R) m2)
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR)
    (hPost : match (do
        let vp0 ← stepImpSkipOpenName raw (ents[vecI]'hVecLt).payloadOff
        let (dirId, vp1) ← stepImpParseRef raw vp0
        let dirI ← stepImpFindEntity ents dirId
        let dirE := ents.getD dirI default
        if dirE.kind != stepImpKDirection then none
        let ax ← stepImpParsePoint3Pure raw dirE.payloadOff
        let vp2 ← stepImpSkipWs raw vp1
        let vp3 ← stepImpMatchChunk raw vp2 44 1
        let vp4 ← stepImpSkipWs raw vp3
        let (mag, _) ← stepImpParseFixedS6Core raw vp4
        some ({ ed0 with
                curveKind := gEnt.kind,
                ax2 := { orig := orig, ax := ax, refDir := { xS6 := 0, yS6 := 0, zS6 := 0 } },
                r1S6 := mag } : StepImpEdgeModel)) with
      | none => ∀ m', (region outPtr 160 ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m'
      | some ed' => ∀ m', (StepImpEdgeAt outPtr ed' ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpOkRc, ()) m') :
    wp Γ Q X
      (Expr.load (t := i32) (Arg.var (entsPtr + BitVec.ofNat 64 vecI * 16 + 8)) fun vpoLd =>
      Expr.let_ (Op.mk (sig := [i32]) (OpCode.zext 32 64) (Arg.var vpoLd, ())) fun vpo64 =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_open_name"
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var vpo64.1, ()) fun vp0 =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_parse_ref"
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var vp0.1, ()) fun rfDir =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h8)
        (Arg.var rfDir.1, Arg.imm 0, ())) fun c8 =>
      Expr.jnz (Arg.var c8.1) (Expr.ret (Arg.imm 6, ()))
        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.and i64)
          (Arg.var rfDir.1, Arg.imm 0xFFFFFFFF#64, ())) fun dId =>
        Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_find_entity"
          (Arg.var entsPtr, Arg.var (BitVec.ofNat 64 ents.length), Arg.var dId.1, ()) fun dirI =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h9)
          (Arg.var dirI.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun c9 =>
        Expr.jnz (Arg.var c9.1) (Expr.ret (Arg.imm 6, ()))
          (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
            (Arg.var dirI.1, Arg.imm 16, ())) fun dm =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
            (Arg.var entsPtr, Arg.var dm.1, ())) fun de =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
            (Arg.var de.1, Arg.imm 4, ())) fun dk =>
          Expr.load (t := i32) (Arg.var dk.1) fun dkLd =>
          Expr.let_ (Op.mk (sig := [i32, i32]) (OpCode.cmp CmpOp.ne i32 Ty.bool h10)
            (Arg.var dkLd, Arg.imm 3, ())) fun c10 =>
          Expr.jnz (Arg.var c10.1) (Expr.ret (Arg.imm 6, ()))
            (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
              (Arg.var dirI.1, Arg.imm 16, ())) fun dm2 =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
              (Arg.var entsPtr, Arg.var dm2.1, ())) fun de2 =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
              (Arg.var de2.1, Arg.imm 8, ())) fun dpo =>
            Expr.load (t := i32) (Arg.var dpo.1) fun dpoLd =>
            Expr.let_ (Op.mk (sig := [i32]) (OpCode.zext 32 64) (Arg.var dpoLd, ())) fun dpo64 =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
              (Arg.var outPtr, Arg.imm 88, ())) fun pAx =>
            Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepimp_parse_point3"
              (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var dpo64.1,
               Arg.var pAx.1, ()) fun rcA =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.ne i64 Ty.bool h11)
              (Arg.var rcA.1, Arg.imm 1, ())) fun c11 =>
            Expr.jnz (Arg.var c11.1) (Expr.ret (Arg.imm 6, ()))
              (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.lshr i64)
                (Arg.var rfDir.1, Arg.imm 32, ())) fun vp1 =>
              Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
                (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var vp1.1, ()) fun vp2 =>
              Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepimp_match_chunk"
                (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var vp2.1,
                 Arg.imm 44, Arg.imm 1, ()) fun vp3 =>
              Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
                (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var vp3.1, ()) fun vp4 =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h12)
                (Arg.var vp4.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun c12 =>
              Expr.jnz (Arg.var c12.1) (Expr.ret (Arg.imm 6, ()))
                (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                  (Arg.var outPtr, Arg.imm 136, ())) fun pR1 =>
                Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                  "brep_stepimp_parse_fixed_s6_into"
                  (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var vp4.1,
                   Arg.var pR1.1, ()) fun vp5 =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h13)
                  (Arg.var vp5.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun c13 =>
                Expr.jnz (Arg.var c13.1) (Expr.ret (Arg.imm 6, ()))
                  (Expr.ret (Arg.imm 1, ())))))))) m2 := by
  have hP2 := stepImpIdxRo_props hm2E hRo
  rcases hP2 with ⟨_, hBufNe, _, hMax, hEntMax, _, _, _, _, hBuf2, hEnts2, hSl⟩
  have hLt64 := si_maxLen_lt; have hEntLt64 := si_maxEnts_lt
  have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := si_bv64_ofNat_toNat (by omega)
  have hNEq : (BitVec.ofNat 64 ents.length).toNat = ents.length := si_bv64_ofNat_toNat (by omega)
  have hSh32 : (32 : BitVec 64) = 32#64 := rfl
  have hVecFld2 := si_ent_load_field hEnts2 hVecLt
  have hVecInfo := hEnts2.2 vecI hVecLt
  have hVecSl := hSl vecI hVecLt
  refine ⟨BitVec.ofNat 32 (ents[vecI]'hVecLt).payloadOff, hVecFld2.2.2.1, ?_⟩
  have hVOffNat : (BitVec.setWidth 64
      (BitVec.ofNat 32 (ents[vecI]'hVecLt).payloadOff)).toNat =
      (ents[vecI]'hVecLt).payloadOff := by
    rw [si_bv32_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hVecInfo.2.2.1]
  have hVOffNe := si_bv64_ne_err (by rw [hVOffNat]; omega) hMax
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_stepimp_skip_open_name hSkipName hLenEq hBuf2
    (Or.inr (by rw [hVOffNat]; omega))
  dsimp only [Arg.val]; simp only [hVOffNe, ↓reduceIte]; rw [hVOffNat]
  cases hVp0 : stepImpSkipOpenName raw (ents[vecI]'hVecLt).payloadOff with
  | none =>
    simp only [stepImpOptOffBv]
    apply wp_call_stepimp_parse_ref hParseRef hLenEq hBuf2 (Or.inl rfl)
    dsimp only [Arg.val]; simp only [↓reduceIte]
    sym => fsteps_nogrp; ftactic =>
    simp only [hVp0, bind, Option.bind] at hPost
    exact hPost m2 (si_edge_to_r160 hm2E)
  | some vp0 =>
    simp only [stepImpOptOffBv]
    have hVp0b := si_skipOpenName_bounds (by omega) hVp0
    have hVp0ne := si_bv64_ofNat_ne_err hVp0b.2 hMax
    have hVp0nat := si_bv64_ofNat_toNat (n := vp0) (by omega)
    apply wp_call_stepimp_parse_ref hParseRef hLenEq hBuf2
      (posBv := BitVec.ofNat 64 vp0) (Or.inr (by rw [hVp0nat]; exact hVp0b.2))
    dsimp only [Arg.val]; simp only [hVp0ne, ↓reduceIte]; rw [hVp0nat]
    cases hRfDir : stepImpParseRef raw vp0 with
    | none =>
      simp only [stepImpOptRefBv]
      sym => fsteps_nogrp; ftactic =>
      simp only [hVp0, hRfDir, bind, Option.bind] at hPost
      exact hPost m2 (si_edge_to_r160 hm2E)
    | some prDir =>
      rcases prDir with ⟨dirId, vp1⟩
      simp only [stepImpOptRefBv]
      have hDb := si_parseRef_bounds hVp0b.2 hRfDir
      have hDirRfNe := si_optRef_ne_zero (en := vp1) hDb.1 hDb.2.1
      have hDirLo := si_bv64_pack32_lo (en := vp1) hDb.2.1
      have hDirHi := si_bv64_pack32_shr (en := vp1) (id := dirId)
        (by unfold stepImpMaxLen at hMax; omega) hDb.2.1
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_stepimp_find_entity hFind hNEq hEnts2
      dsimp only [Arg.val]; rw [hDirLo]
      cases hDirI : stepImpFindEntity ents dirId with
      | none =>
        simp only [stepImpOptOffBv, stepImpErr]
        sym => fsteps_nogrp; ftactic =>
        simp only [hVp0, hRfDir, hDirI, bind, Option.bind] at hPost
        exact hPost m2 (si_edge_to_r160 hm2E)
      | some dirI =>
        simp only [stepImpOptOffBv]
        have hDirLt := si_findEntity_lt hDirI
        have hDirIdxNe := si_bv64_ofNat_ne_err (Nat.le_of_lt hDirLt)
          (by unfold stepImpMaxEnts stepImpMaxLen at *; omega)
        have hDirFld := si_ent_load_field hEnts2 hDirLt
        have hDirInfo := hEnts2.2 dirI hDirLt
        sym => fsteps_nogrp; ftactic =>
        refine ⟨BitVec.ofNat 32 (ents[dirI]'hDirLt).kind, hDirFld.2.1, ?_⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hNeD : (ents[dirI]'hDirLt).kind ≠ stepImpKDirection := by
              intro h; apply (by assumption : ¬ BitVec.ofNat 32 _ = _); rw [h]; rfl
            simp only [hVp0, hRfDir, hDirI, bind, Option.bind,
              si_ent_getD hDirLt, bne_iff_ne, eq_true hNeD, ↓reduceIte] at hPost
            exact hPost m2 (si_edge_to_r160 hm2E)
          · ftactic =>
            have hEqD : (ents[dirI]'hDirLt).kind = stepImpKDirection := by
              have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 32 _ = _)
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDirInfo.2.1] at h; exact h
            refine ⟨BitVec.ofNat 32 (ents[dirI]'hDirLt).payloadOff, hDirFld.2.2.1, ?_⟩
            have hDOffNat : (BitVec.setWidth 64
                (BitVec.ofNat 32 (ents[dirI]'hDirLt).payloadOff)).toNat =
                (ents[dirI]'hDirLt).payloadOff := by
              rw [si_bv32_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDirInfo.2.2.1]
            sym => fsteps_nogrp; ftactic =>
            apply wp_call_stepimp_parse_point3 hPt3 hBufNe hOut88Ne hLenEq hMax
              (si_edge_focus_ax hm2E)
              (si_ro_lift_buf (si_ro_lift_buf (si_idx_buf_ro hRo)))
            · intro hAN m3 hm3
              dsimp only [Arg.val] at hAN; rw [hDOffNat] at hAN
              dsimp only [stepImpErrSyntaxRc]
              sym => fsteps_nogrp; ftactic =>
              simp only [hVp0, hRfDir, hDirI, bind, Option.bind,
                si_ent_getD hDirLt, hEqD, bne_self_eq_false,
                Bool.false_eq_true, ↓reduceIte, hAN] at hPost
              exact hPost m3 (si_edge_fail_ax hm3)
            · intro ax hAS m3 hm3
              dsimp only [Arg.val] at hAS; rw [hDOffNat] at hAS
              dsimp only [stepImpOkRc]
              sym => fsteps_nogrp; ftactic =>
              have hm3E := si_edge_unfocus_ax hm3
              have hAfterAx :
                  (do
                    let vp0 ← stepImpSkipOpenName raw (ents[vecI]'hVecLt).payloadOff
                    let (dirId, vp1) ← stepImpParseRef raw vp0
                    let dirI ← stepImpFindEntity ents dirId
                    let dirE := ents.getD dirI default
                    if dirE.kind != stepImpKDirection then none
                    let ax ← stepImpParsePoint3Pure raw dirE.payloadOff
                    let vp2 ← stepImpSkipWs raw vp1
                    let vp3 ← stepImpMatchChunk raw vp2 44 1
                    let vp4 ← stepImpSkipWs raw vp3
                    let (mag, _) ← stepImpParseFixedS6Core raw vp4
                    some ({ ed0 with
                            curveKind := gEnt.kind,
                            ax2 := { orig := orig, ax := ax,
                                     refDir := { xS6 := 0, yS6 := 0, zS6 := 0 } },
                            r1S6 := mag } : StepImpEdgeModel)) =
                  (do
                    let vp2 ← stepImpSkipWs raw vp1
                    let vp3 ← stepImpMatchChunk raw vp2 44 1
                    let vp4 ← stepImpSkipWs raw vp3
                    let (mag, _) ← stepImpParseFixedS6Core raw vp4
                    some ({ ed0 with
                            curveKind := gEnt.kind,
                            ax2 := { orig := orig, ax := ax,
                                     refDir := { xS6 := 0, yS6 := 0, zS6 := 0 } },
                            r1S6 := mag } : StepImpEdgeModel)) := by
                simp only [hVp0, hRfDir, hDirI, bind, Option.bind,
                  si_ent_getD hDirLt, hEqD, bne_self_eq_false,
                  Bool.false_eq_true, ↓reduceIte, hAS]
              rw [hAfterAx] at hPost
              have hBuf3 := si_ro_lift_buf (si_idx_buf_ro hRo) m3 hm3E
              have hVp1Ne := si_bv64_ne_err
                (p := ((BitVec.ofNat 64 vp1 <<< (32 : Nat)) |||
                  BitVec.ofNat 64 dirId) >>> (32 : BitVec 64))
                (by rw [hSh32, hDirHi]; exact hDb.2.2.2) hMax
              apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf3
                (posBv := ((BitVec.ofNat 64 vp1 <<< (32 : Nat)) |||
                  BitVec.ofNat 64 dirId) >>> (32 : BitVec 64))
                (Or.inr (by rw [hSh32, hDirHi]; exact hDb.2.2.2))
              dsimp only [Arg.val]; simp only [hVp1Ne, ↓reduceIte]; rw [hSh32, hDirHi]
              cases hVw2 : stepImpSkipWs raw vp1 with
              | none =>
                simp only [stepImpOptOffBv]
                apply wp_call_stepimp_match_chunk hMatch hLenEq hBuf3 (posBv := stepImpErr)
                dsimp only [Arg.val]; simp only [↓reduceIte]
                apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf3 (Or.inl rfl)
                dsimp only [Arg.val]; simp only [↓reduceIte, stepImpErr]
                sym => fsteps_nogrp; ftactic =>
                simp only [hVw2, bind, Option.bind] at hPost
                exact hPost m3 (si_edge_to_r160 hm3E)
              | some vp2 =>
                simp only [stepImpOptOffBv]
                have hVw2b := si_skipWs_bounds hDb.2.2.2 hVw2
                have hVw2ne := si_bv64_ofNat_ne_err hVw2b.2 hMax
                have hVw2nat := si_bv64_ofNat_toNat (n := vp2) (by omega)
                apply wp_call_stepimp_match_chunk hMatch hLenEq hBuf3 (posBv := BitVec.ofNat 64 vp2)
                dsimp only [Arg.val]; simp only [hVw2ne, ↓reduceIte]; rw [hVw2nat]
                simp only [show (44 : BitVec 64).toNat = 44 from rfl,
                  show (1 : BitVec 64).toNat = 1 from rfl]
                cases hVm3 : stepImpMatchChunk raw vp2 44 1 with
                | none =>
                  simp only [stepImpOptOffBv]
                  apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf3 (Or.inl rfl)
                  dsimp only [Arg.val]; simp only [↓reduceIte, stepImpErr]
                  sym => fsteps_nogrp; ftactic =>
                  simp only [hVw2, hVm3, bind, Option.bind] at hPost
                  exact hPost m3 (si_edge_to_r160 hm3E)
                | some vp3 =>
                  simp only [stepImpOptOffBv]
                  have hVm3b := si_matchChunk_bounds hVm3
                  have hVm3ne := si_bv64_ofNat_ne_err hVm3b.2 hMax
                  have hVm3nat := si_bv64_ofNat_toNat (n := vp3) (by omega)
                  apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf3
                    (posBv := BitVec.ofNat 64 vp3) (Or.inr (by rw [hVm3nat]; exact hVm3b.2))
                  dsimp only [Arg.val]; simp only [hVm3ne, ↓reduceIte]; rw [hVm3nat]
                  cases hVw4 : stepImpSkipWs raw vp3 with
                  | none =>
                    simp only [stepImpOptOffBv, stepImpErr]
                    sym => fsteps_nogrp; ftactic =>
                    simp only [hVw2, hVm3, hVw4, bind, Option.bind] at hPost
                    exact hPost m3 (si_edge_to_r160 hm3E)
                  | some vp4 =>
                    simp only [stepImpOptOffBv]
                    have hVw4b := si_skipWs_bounds hVm3b.2 hVw4
                    have hVw4ne := si_bv64_ofNat_ne_err hVw4b.2 hMax
                    have hVw4nat := si_bv64_ofNat_toNat (n := vp4) (by omega)
                    sym => fsteps_nogrp; ftactic =>
                    apply wp_call_stepimp_parse_fixed_s6_into hFixed hLenEq
                      (si_edge_focus_r1 hm3E) (si_ro_lift_buf (si_idx_buf_ro hRo))
                      (posBv := BitVec.ofNat 64 vp4)
                    · intro hMN m4 hm4
                      rw [hVw4nat] at hMN
                      sym => fsteps_nogrp; ftactic =>
                      simp only [hVw2, hVm3, hVw4, hMN, bind, Option.bind] at hPost
                      exact hPost m4 (si_edge_fail_r1 hm4)
                    · intro mag vp5 hMS m4 hm4
                      rw [hVw4nat] at hMS
                      have h5le := stepImp_parse_fixed_s6_core_end_le hMS
                      have h5ne := si_bv64_ofNat_ne_err h5le hMax
                      sym => fsteps_nogrp; ftactic =>
                      have hm4E := si_edge_unfocus_r1 hm4
                      simp only [hVw2, hVm3, hVw4, hMS, bind, Option.bind] at hPost
                      have hEdEq : ({ ed0 with
                          curveKind := gEnt.kind,
                          ax2 := { orig := orig, ax := ax, refDir := ed0.ax2.refDir },
                          r1S6 := mag } : StepImpEdgeModel) =
                          { ed0 with
                            curveKind := gEnt.kind,
                            ax2 := { orig := orig, ax := ax,
                                     refDir := { xS6 := 0, yS6 := 0, zS6 := 0 } },
                            r1S6 := mag } := by
                        rw [hAxZ]; rfl
                      rw [← hEdEq] at hPost; exact hPost m4 hm4E

/-- Helper for the `LINE` branch of `brep_stepimp_parse_edge_geom`. -/
private theorem wp_edge_line {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {idxPtr bufPtr entsPtr outPtr gpBv : BitVec 64}
    {raw : List UInt8} {ents : List StepImpEntModel} {gEnt : StepImpEntModel}
    {ed0 : StepImpEdgeModel} {R : Mem 64 → Prop} {m1 : Mem 64}
    {h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 : Ty.bool = i64.mask}
    (hFind : Γ.Has "brep_stepimp_find_entity" brepStepimpFindEntitySpec)
    (hSkipName : Γ.Has "brep_stepimp_skip_open_name" brepStepimpSkipOpenNameSpec)
    (hParseRef : Γ.Has "brep_stepimp_parse_ref" brepStepimpParseRefSpec)
    (hPt3 : Γ.Has "brep_stepimp_parse_point3" brepStepimpParsePoint3Spec)
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hMatch : Γ.Has "brep_stepimp_match_chunk" brepStepimpMatchChunkSpec)
    (hFixed : Γ.Has "brep_stepimp_parse_fixed_s6_into" brepStepimpParseFixedS6IntoSpec)
    (hOut64Ne : outPtr + 64#64 ≠ 0#64) (hOut88Ne : outPtr + 88#64 ≠ 0#64)
    (hAxZ : ed0.ax2 = stepImpZeroAx2)
    (hGpNat : gpBv.toNat = gEnt.payloadOff) (hGpLe : gEnt.payloadOff ≤ raw.length)
    (hm1 : (StepImpEdgeAt outPtr { ed0 with curveKind := gEnt.kind } ⋆ R) m1)
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR)
    (hPost : match siEdgeLinePure raw ents gEnt ed0 with
      | none => ∀ m', (region outPtr 160 ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m'
      | some ed' => ∀ m', (StepImpEdgeAt outPtr ed' ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpOkRc, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_open_name"
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var gpBv, ()) fun r0 =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_parse_ref"
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r0.1, ()) fun rfPt =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h1)
        (Arg.var rfPt.1, Arg.imm 0, ())) fun c1 =>
      Expr.jnz (Arg.var c1.1) (Expr.ret (Arg.imm 6, ()))
        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.lshr i64)
          (Arg.var rfPt.1, Arg.imm 32, ())) fun p1 =>
        Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
          (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var p1.1, ()) fun r2 =>
        Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepimp_match_chunk"
          (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r2.1,
           Arg.imm 44, Arg.imm 1, ()) fun r3 =>
        Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_parse_ref"
          (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r3.1, ()) fun rfVec =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h2)
          (Arg.var rfVec.1, Arg.imm 0, ())) fun c2 =>
        Expr.jnz (Arg.var c2.1) (Expr.ret (Arg.imm 6, ()))
          (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.and i64)
            (Arg.var rfPt.1, Arg.imm 0xFFFFFFFF#64, ())) fun ptId =>
          Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_find_entity"
            (Arg.var entsPtr, Arg.var (BitVec.ofNat 64 ents.length), Arg.var ptId.1, ()) fun ptI =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.and i64)
            (Arg.var rfVec.1, Arg.imm 0xFFFFFFFF#64, ())) fun vecId =>
          Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_find_entity"
            (Arg.var entsPtr, Arg.var (BitVec.ofNat 64 ents.length), Arg.var vecId.1,
              ()) fun vecI =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h3)
            (Arg.var ptI.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun c3 =>
          Expr.jnz (Arg.var c3.1) (Expr.ret (Arg.imm 6, ()))
            (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h4)
              (Arg.var vecI.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun c4 =>
            Expr.jnz (Arg.var c4.1) (Expr.ret (Arg.imm 6, ()))
              (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
                (Arg.var ptI.1, Arg.imm 16, ())) fun pm =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                (Arg.var entsPtr, Arg.var pm.1, ())) fun pe =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                (Arg.var pe.1, Arg.imm 4, ())) fun pk =>
              Expr.load (t := i32) (Arg.var pk.1) fun pkLd =>
              Expr.let_ (Op.mk (sig := [i32, i32]) (OpCode.cmp CmpOp.ne i32 Ty.bool h5)
                (Arg.var pkLd, Arg.imm 2, ())) fun c5 =>
              Expr.jnz (Arg.var c5.1) (Expr.ret (Arg.imm 6, ()))
                (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
                  (Arg.var vecI.1, Arg.imm 16, ())) fun vm =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                  (Arg.var entsPtr, Arg.var vm.1, ())) fun ve =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                  (Arg.var ve.1, Arg.imm 4, ())) fun vk =>
                Expr.load (t := i32) (Arg.var vk.1) fun vkLd =>
                Expr.let_ (Op.mk (sig := [i32, i32]) (OpCode.cmp CmpOp.ne i32 Ty.bool h6)
                  (Arg.var vkLd, Arg.imm 4, ())) fun c6 =>
                Expr.jnz (Arg.var c6.1) (Expr.ret (Arg.imm 6, ()))
                  (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
                    (Arg.var ptI.1, Arg.imm 16, ())) fun pm2 =>
                  Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                    (Arg.var entsPtr, Arg.var pm2.1, ())) fun pe2 =>
                  Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                    (Arg.var pe2.1, Arg.imm 8, ())) fun ppo =>
                  Expr.load (t := i32) (Arg.var ppo.1) fun ppoLd =>
                  Expr.let_ (Op.mk (sig := [i32]) (OpCode.zext 32 64) (Arg.var ppoLd,
                    ())) fun ppo64 =>
                  Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                    (Arg.var outPtr, Arg.imm 64, ())) fun pOrig =>
                  Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepimp_parse_point3"
                    (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var ppo64.1,
                     Arg.var pOrig.1, ()) fun rcO =>
                  Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.ne i64 Ty.bool h7)
                    (Arg.var rcO.1, Arg.imm 1, ())) fun c7 =>
                  Expr.jnz (Arg.var c7.1) (Expr.ret (Arg.imm 6, ()))
                    (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
                      (Arg.var vecI.1, Arg.imm 16, ())) fun vm2 =>
                    Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                      (Arg.var entsPtr, Arg.var vm2.1, ())) fun ve2 =>
                    Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                      (Arg.var ve2.1, Arg.imm 8, ())) fun vpo =>
                    Expr.load (t := i32) (Arg.var vpo.1) fun vpoLd =>
                    Expr.let_ (Op.mk (sig := [i32]) (OpCode.zext 32 64) (Arg.var vpoLd,
                      ())) fun vpo64 =>
                    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_open_name"
                      (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var vpo64.1,
                        ()) fun vp0 =>
                    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_parse_ref"
                      (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var vp0.1,
                        ()) fun rfDir =>
                    Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h8)
                      (Arg.var rfDir.1, Arg.imm 0, ())) fun c8 =>
                    Expr.jnz (Arg.var c8.1) (Expr.ret (Arg.imm 6, ()))
                      (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.and i64)
                        (Arg.var rfDir.1, Arg.imm 0xFFFFFFFF#64, ())) fun dId =>
                      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_find_entity"
                        (Arg.var entsPtr, Arg.var (BitVec.ofNat 64 ents.length), Arg.var dId.1,
                          ()) fun dirI =>
                      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h9)
                        (Arg.var dirI.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun c9 =>
                      Expr.jnz (Arg.var c9.1) (Expr.ret (Arg.imm 6, ()))
                        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
                          (Arg.var dirI.1, Arg.imm 16, ())) fun dm =>
                        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                          (Arg.var entsPtr, Arg.var dm.1, ())) fun de =>
                        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                          (Arg.var de.1, Arg.imm 4, ())) fun dk =>
                        Expr.load (t := i32) (Arg.var dk.1) fun dkLd =>
                        Expr.let_ (Op.mk (sig := [i32, i32]) (OpCode.cmp CmpOp.ne i32 Ty.bool h10)
                          (Arg.var dkLd, Arg.imm 3, ())) fun c10 =>
                        Expr.jnz (Arg.var c10.1) (Expr.ret (Arg.imm 6, ()))
                          (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
                            (Arg.var dirI.1, Arg.imm 16, ())) fun dm2 =>
                          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                            (Arg.var entsPtr, Arg.var dm2.1, ())) fun de2 =>
                          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                            (Arg.var de2.1, Arg.imm 8, ())) fun dpo =>
                          Expr.load (t := i32) (Arg.var dpo.1) fun dpoLd =>
                          Expr.let_ (Op.mk (sig := [i32]) (OpCode.zext 32 64) (Arg.var dpoLd,
                            ())) fun dpo64 =>
                          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                            (Arg.var outPtr, Arg.imm 88, ())) fun pAx =>
                          Expr.call (as := [i64, i64, i64, i64]) (bs :=
                            [i64]) "brep_stepimp_parse_point3"
                            (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var dpo64.1,
                             Arg.var pAx.1, ()) fun rcA =>
                          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.ne i64 Ty.bool h11)
                            (Arg.var rcA.1, Arg.imm 1, ())) fun c11 =>
                          Expr.jnz (Arg.var c11.1) (Expr.ret (Arg.imm 6, ()))
                            (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.lshr i64)
                              (Arg.var rfDir.1, Arg.imm 32, ())) fun vp1 =>
                            Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
                              (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var vp1.1,
                                ()) fun vp2 =>
                            Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                              "brep_stepimp_match_chunk"
                              (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var vp2.1,
                               Arg.imm 44, Arg.imm 1, ()) fun vp3 =>
                            Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
                              (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var vp3.1,
                                ()) fun vp4 =>
                            Expr.let_ (Op.mk (sig :=
                              [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h12)
                              (Arg.var vp4.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun c12 =>
                            Expr.jnz (Arg.var c12.1) (Expr.ret (Arg.imm 6, ()))
                              (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                                (Arg.var outPtr, Arg.imm 136, ())) fun pR1 =>
                              Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                                "brep_stepimp_parse_fixed_s6_into"
                                (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length),
                                  Arg.var vp4.1,
                                 Arg.var pR1.1, ()) fun vp5 =>
                              Expr.let_ (Op.mk (sig :=
                                [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h13)
                                (Arg.var vp5.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun c13 =>
                              Expr.jnz (Arg.var c13.1) (Expr.ret (Arg.imm 6, ()))
                                (Expr.ret (Arg.imm 1, ()))))))))))))))) m1 := by
  have hP1 := stepImpIdxRo_props hm1 hRo
  rcases hP1 with ⟨_, hBufNe, _, hMax, hEntMax, _, _, _, _, hBuf1, hEnts1, hSl⟩
  have hLt64 := si_maxLen_lt; have hEntLt64 := si_maxEnts_lt
  have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := si_bv64_ofNat_toNat (by omega)
  have hNEq : (BitVec.ofNat 64 ents.length).toNat = ents.length := si_bv64_ofNat_toNat (by omega)
  have hGpNe := si_bv64_ne_err (p := gpBv) (by rw [hGpNat]; exact hGpLe) hMax
  apply wp_call_stepimp_skip_open_name hSkipName hLenEq hBuf1 (posBv := gpBv)
    (Or.inr (by rw [hGpNat]; exact hGpLe))
  dsimp only [Arg.val]; simp only [hGpNe, ↓reduceIte]; rw [hGpNat]
  cases h0 : stepImpSkipOpenName raw gEnt.payloadOff with
  | none =>
    simp only [stepImpOptOffBv]
    apply wp_call_stepimp_parse_ref hParseRef hLenEq hBuf1 (Or.inl rfl)
    dsimp only [Arg.val]; simp only [↓reduceIte]
    sym => fsteps_nogrp; ftactic =>
    unfold siEdgeLinePure at hPost; simp only [h0, bind, Option.bind] at hPost
    exact hPost m1 (si_edge_to_r160 hm1)
  | some lp0 =>
    simp only [stepImpOptOffBv]
    have h0b := si_skipOpenName_bounds hGpLe h0
    have h0ne := si_bv64_ofNat_ne_err h0b.2 hMax
    have h0nat := si_bv64_ofNat_toNat (n := lp0) (by omega)
    apply wp_call_stepimp_parse_ref hParseRef hLenEq hBuf1
      (posBv := BitVec.ofNat 64 lp0) (Or.inr (by rw [h0nat]; exact h0b.2))
    dsimp only [Arg.val]; simp only [h0ne, ↓reduceIte]; rw [h0nat]
    cases hRfPt : stepImpParseRef raw lp0 with
    | none =>
      simp only [stepImpOptRefBv]
      sym => fsteps_nogrp; ftactic =>
      unfold siEdgeLinePure at hPost; simp only [h0, hRfPt, bind, Option.bind] at hPost
      exact hPost m1 (si_edge_to_r160 hm1)
    | some prPt =>
      rcases prPt with ⟨ptId, lp1⟩
      simp only [stepImpOptRefBv]
      have h1b := si_parseRef_bounds h0b.2 hRfPt
      have hPtRfNe := si_optRef_ne_zero (en := lp1) h1b.1 h1b.2.1
      have hPtLo := si_bv64_pack32_lo (en := lp1) h1b.2.1
      have hPtHi := si_bv64_pack32_shr (en := lp1) (id := ptId)
        (by unfold stepImpMaxLen at hMax; omega) h1b.2.1
      have hSh32 : (32 : BitVec 64) = 32#64 := rfl
      sym => fsteps_nogrp; ftactic =>
      have hLp1Ne := si_bv64_ne_err
        (p := ((BitVec.ofNat 64 lp1 <<< (32 : Nat)) ||| BitVec.ofNat 64 ptId) >>> (32 : BitVec 64))
        (by rw [hSh32, hPtHi]; exact h1b.2.2.2) hMax
      apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf1
        (posBv := ((BitVec.ofNat 64 lp1 <<< (32 : Nat)) ||| BitVec.ofNat 64 ptId) >>>
          (32 : BitVec 64))
        (Or.inr (by rw [hSh32, hPtHi]; exact h1b.2.2.2))
      dsimp only [Arg.val]; simp only [hLp1Ne, ↓reduceIte]; rw [hSh32, hPtHi]
      cases hW2 : stepImpSkipWs raw lp1 with
      | none =>
        simp only [stepImpOptOffBv]
        apply wp_call_stepimp_match_chunk hMatch hLenEq hBuf1 (posBv := stepImpErr)
        dsimp only [Arg.val]; simp only [↓reduceIte]
        apply wp_call_stepimp_parse_ref hParseRef hLenEq hBuf1 (Or.inl rfl)
        dsimp only [Arg.val]; simp only [↓reduceIte]
        sym => fsteps_nogrp; ftactic =>
        unfold siEdgeLinePure at hPost; simp only [h0, hRfPt, hW2, bind, Option.bind] at hPost
        exact hPost m1 (si_edge_to_r160 hm1)
      | some lp2 =>
        simp only [stepImpOptOffBv]
        have h2b := si_skipWs_bounds h1b.2.2.2 hW2
        have h2ne := si_bv64_ofNat_ne_err h2b.2 hMax
        have h2nat := si_bv64_ofNat_toNat (n := lp2) (by omega)
        apply wp_call_stepimp_match_chunk hMatch hLenEq hBuf1 (posBv := BitVec.ofNat 64 lp2)
        dsimp only [Arg.val]; simp only [h2ne, ↓reduceIte]; rw [h2nat]
        simp only [show (44 : BitVec 64).toNat = 44 from rfl, show (1 : BitVec 64).toNat =
          1 from rfl]
        cases hM3 : stepImpMatchChunk raw lp2 44 1 with
        | none =>
          simp only [stepImpOptOffBv]
          apply wp_call_stepimp_parse_ref hParseRef hLenEq hBuf1 (Or.inl rfl)
          dsimp only [Arg.val]; simp only [↓reduceIte]
          sym => fsteps_nogrp; ftactic =>
          unfold siEdgeLinePure at hPost
          simp only [h0, hRfPt, hW2, hM3, bind, Option.bind] at hPost
          exact hPost m1 (si_edge_to_r160 hm1)
        | some lp3 =>
          simp only [stepImpOptOffBv]
          have h3b := si_matchChunk_bounds hM3
          have h3ne := si_bv64_ofNat_ne_err h3b.2 hMax
          have h3nat := si_bv64_ofNat_toNat (n := lp3) (by omega)
          apply wp_call_stepimp_parse_ref hParseRef hLenEq hBuf1
            (posBv := BitVec.ofNat 64 lp3) (Or.inr (by rw [h3nat]; exact h3b.2))
          dsimp only [Arg.val]; simp only [h3ne, ↓reduceIte]; rw [h3nat]
          cases hRfVec : stepImpParseRef raw lp3 with
          | none =>
            simp only [stepImpOptRefBv]
            sym => fsteps_nogrp; ftactic =>
            unfold siEdgeLinePure at hPost
            simp only [h0, hRfPt, hW2, hM3, hRfVec, bind, Option.bind] at hPost
            exact hPost m1 (si_edge_to_r160 hm1)
          | some prVec =>
            rcases prVec with ⟨vecId, lp4⟩
            simp only [stepImpOptRefBv]
            have hVb := si_parseRef_bounds h3b.2 hRfVec
            have hVecRfNe := si_optRef_ne_zero (en := lp4) hVb.1 hVb.2.1
            have hVecLo := si_bv64_pack32_lo (en := lp4) hVb.2.1
            sym => fsteps_nogrp; ftactic =>
            apply wp_call_stepimp_find_entity hFind hNEq hEnts1
            dsimp only [Arg.val]; rw [hPtLo]
            cases hPtI : stepImpFindEntity ents ptId with
            | none =>
              simp only [stepImpOptOffBv, stepImpErr]
              sym => fsteps_nogrp; ftactic =>
              apply wp_call_stepimp_find_entity hFind hNEq hEnts1
              dsimp only [Arg.val]; rw [hVecLo]
              sym => fsteps_nogrp; ftactic =>
              unfold siEdgeLinePure at hPost
              simp only [h0, hRfPt, hW2, hM3, hRfVec, hPtI, bind, Option.bind] at hPost
              exact hPost m1 (si_edge_to_r160 hm1)
            | some ptI =>
              simp only [stepImpOptOffBv]
              have hPtLt := si_findEntity_lt hPtI
              have hPtIdxNe := si_bv64_ofNat_ne_err (Nat.le_of_lt hPtLt)
                (by unfold stepImpMaxEnts stepImpMaxLen at *; omega)
              have hPtFld := si_ent_load_field hEnts1 hPtLt
              have hPtInfo := hEnts1.2 ptI hPtLt
              sym => fsteps_nogrp; ftactic =>
              apply wp_call_stepimp_find_entity hFind hNEq hEnts1
              dsimp only [Arg.val]; rw [hVecLo]
              cases hVecI : stepImpFindEntity ents vecId with
              | none =>
                simp only [stepImpOptOffBv, stepImpErr]
                sym => fsteps_nogrp; ftactic =>
                unfold siEdgeLinePure at hPost
                simp only [h0, hRfPt, hW2, hM3, hRfVec, hPtI, hVecI, bind, Option.bind] at hPost
                exact hPost m1 (si_edge_to_r160 hm1)
              | some vecI =>
                simp only [stepImpOptOffBv]
                have hVecLt := si_findEntity_lt hVecI
                have hVecIdxNe := si_bv64_ofNat_ne_err (Nat.le_of_lt hVecLt)
                  (by unfold stepImpMaxEnts stepImpMaxLen at *; omega)
                have hVecFld := si_ent_load_field hEnts1 hVecLt
                have hVecInfo := hEnts1.2 vecI hVecLt
                have hVecSl := hSl vecI hVecLt
                sym => fsteps_nogrp; ftactic =>
                refine ⟨BitVec.ofNat 32 (ents[ptI]'hPtLt).kind, hPtFld.2.1, ?_⟩
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have hNeCp : (ents[ptI]'hPtLt).kind ≠ stepImpKCartesianPoint := by
                      intro h; apply (by assumption : ¬ BitVec.ofNat 32 _ = _); rw [h]; rfl
                    unfold siEdgeLinePure at hPost
                    simp only [h0, hRfPt, hW2, hM3, hRfVec, hPtI, hVecI, bind, Option.bind,
                      si_ent_getD hPtLt, Bool.or_eq_true, bne_iff_ne, eq_true hNeCp,
                      true_or, ↓reduceIte] at hPost
                    exact hPost m1 (si_edge_to_r160 hm1)
                  · ftactic =>
                    have hEqCp : (ents[ptI]'hPtLt).kind = stepImpKCartesianPoint := by
                      have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 32 _ = _)
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hPtInfo.2.1] at h; exact h
                    refine ⟨BitVec.ofNat 32 (ents[vecI]'hVecLt).kind, hVecFld.2.1, ?_⟩
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                        have hNeVec : (ents[vecI]'hVecLt).kind ≠ stepImpKVector := by
                          intro h; apply (by assumption : ¬ BitVec.ofNat 32 _ = _); rw [h]; rfl
                        unfold siEdgeLinePure at hPost
                        simp only [h0, hRfPt, hW2, hM3, hRfVec, hPtI, hVecI, bind, Option.bind,
                          si_ent_getD hPtLt, si_ent_getD hVecLt, Bool.or_eq_true, bne_iff_ne,
                          eq_true hNeVec, or_true, ↓reduceIte] at hPost
                        exact hPost m1 (si_edge_to_r160 hm1)
                      · ftactic =>
                        have hEqVec : (ents[vecI]'hVecLt).kind = stepImpKVector := by
                          have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 32 _ = _)
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hVecInfo.2.1] at h; exact h
                        refine ⟨BitVec.ofNat 32 (ents[ptI]'hPtLt).payloadOff, hPtFld.2.2.1, ?_⟩
                        have hPtOffNat : (BitVec.setWidth 64
                            (BitVec.ofNat 32 (ents[ptI]'hPtLt).payloadOff)).toNat =
                            (ents[ptI]'hPtLt).payloadOff := by
                          rw [si_bv32_zext64_toNat, BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt hPtInfo.2.2.1]
                        sym => fsteps_nogrp; ftactic =>
                        apply wp_call_stepimp_parse_point3 hPt3 hBufNe hOut64Ne hLenEq hMax
                          (si_edge_focus_orig hm1)
                          (si_ro_lift_buf (si_ro_lift_buf (si_idx_buf_ro hRo)))
                        · intro hON m2 hm2
                          dsimp only [Arg.val] at hON; rw [hPtOffNat] at hON
                          dsimp only [stepImpErrSyntaxRc]
                          sym => fsteps_nogrp; ftactic =>
                          unfold siEdgeLinePure at hPost
                          simp only [h0, hRfPt, hW2, hM3, hRfVec, hPtI, hVecI, bind, Option.bind,
                            si_ent_getD hPtLt, si_ent_getD hVecLt, hEqCp, hEqVec,
                            bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
                              hON] at hPost
                          exact hPost m2 (si_edge_fail_orig hm2)
                        · intro orig hOS m2 hm2
                          dsimp only [Arg.val] at hOS; rw [hPtOffNat] at hOS
                          dsimp only [stepImpOkRc]
                          sym => fsteps_nogrp; ftactic =>
                          have hm2E := si_edge_unfocus_orig hm2
                          have hAfterOrig : siEdgeLinePure raw ents gEnt ed0 = (do
                              let vp0 ← stepImpSkipOpenName raw (ents[vecI]'hVecLt).payloadOff
                              let (dirId, vp1) ← stepImpParseRef raw vp0
                              let dirI ← stepImpFindEntity ents dirId
                              let dirE := ents.getD dirI default
                              if dirE.kind != stepImpKDirection then none
                              let ax ← stepImpParsePoint3Pure raw dirE.payloadOff
                              let vp2 ← stepImpSkipWs raw vp1
                              let vp3 ← stepImpMatchChunk raw vp2 44 1
                              let vp4 ← stepImpSkipWs raw vp3
                              let (mag, _) ← stepImpParseFixedS6Core raw vp4
                              some ({ ed0 with
                                      curveKind := gEnt.kind,
                                      ax2 := { orig := orig, ax := ax,
                                               refDir := { xS6 := 0, yS6 := 0, zS6 := 0 } },
                                      r1S6 := mag } : StepImpEdgeModel)) := by
                            unfold siEdgeLinePure
                            simp only [h0, hRfPt, hW2, hM3, hRfVec, hPtI, hVecI, bind, Option.bind,
                              si_ent_getD hPtLt, si_ent_getD hVecLt, hEqCp, hEqVec,
                              bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hOS]
                          rw [hAfterOrig] at hPost
                          exact wp_edge_line_vec hFind hSkipName hParseRef hPt3 hSkipWs hMatch
                            hFixed
                            hOut88Ne hAxZ hVecLt hm2E hRo hPost

/-- Helper for the `CIRCLE` / `ELLIPSE` branch of `brep_stepimp_parse_edge_geom`. -/
private theorem wp_edge_circ_ell {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {idxPtr bufPtr entsPtr outPtr gkBv gpBv : BitVec 64}
    {raw : List UInt8} {ents : List StepImpEntModel} {gEnt : StepImpEntModel}
    {ed0 : StepImpEdgeModel} {R : Mem 64 → Prop} {m1 : Mem 64}
    {h1 h2 h3 h4 h5 h6 : Ty.bool = i64.mask}
    (hSkipName : Γ.Has "brep_stepimp_skip_open_name" brepStepimpSkipOpenNameSpec)
    (hParseRef : Γ.Has "brep_stepimp_parse_ref" brepStepimpParseRefSpec)
    (hAx2 : Γ.Has "brep_stepimp_parse_ax2" brepStepimpParseAx2Spec)
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hMatch : Γ.Has "brep_stepimp_match_chunk" brepStepimpMatchChunkSpec)
    (hFixed : Γ.Has "brep_stepimp_parse_fixed_s6_into" brepStepimpParseFixedS6IntoSpec)
    (hOut64Ne : outPtr + 64#64 ≠ 0#64) (hOut64Wrap : (outPtr + 64#64).toNat + 72 < 2 ^ 64)
    (hGkNat : gkBv.toNat = gEnt.kind) (hGpNat : gpBv.toNat = gEnt.payloadOff)
    (hGpLe : gEnt.payloadOff ≤ raw.length)
    (hm1 : (StepImpEdgeAt outPtr { ed0 with curveKind := gEnt.kind } ⋆ R) m1)
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR)
    (hPost : match siEdgeCircEllPure raw ents gEnt ed0 with
      | none => ∀ m', (region outPtr 160 ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m'
      | some ed' => ∀ m', (StepImpEdgeAt outPtr ed' ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpOkRc, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_open_name"
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var gpBv, ()) fun r0 =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_parse_ref"
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r0.1, ()) fun rf =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h1)
        (Arg.var rf.1, Arg.imm 0, ())) fun c1 =>
      Expr.jnz (Arg.var c1.1) (Expr.ret (Arg.imm 6, ()))
        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.and i64)
          (Arg.var rf.1, Arg.imm 0xFFFFFFFF#64, ())) fun axId =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
          (Arg.var outPtr, Arg.imm 64, ())) fun pAx =>
        Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_parse_ax2"
          (Arg.var idxPtr, Arg.var axId.1, Arg.var pAx.1, ()) fun rcAx =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.ne i64 Ty.bool h2)
          (Arg.var rcAx.1, Arg.imm 1, ())) fun c2 =>
        Expr.jnz (Arg.var c2.1) (Expr.ret (Arg.imm 6, ()))
          (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.lshr i64)
            (Arg.var rf.1, Arg.imm 32, ())) fun p1 =>
          Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
            (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var p1.1, ()) fun r2 =>
          Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepimp_match_chunk"
            (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r2.1,
             Arg.imm 44, Arg.imm 1, ()) fun r3 =>
          Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
            (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r3.1, ()) fun r4 =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h3)
            (Arg.var r4.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun c3 =>
          Expr.jnz (Arg.var c3.1) (Expr.ret (Arg.imm 6, ()))
            (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
              (Arg.var outPtr, Arg.imm 136, ())) fun pR1 =>
            Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepimp_parse_fixed_s6_into"
              (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r4.1,
               Arg.var pR1.1, ()) fun r5 =>
            Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
              (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r5.1, ()) fun r6 =>
            Expr.group (sig := [[i64]])
              (fun _ => Blocks.cons (fun pEnd =>
                Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepimp_match_chunk"
                  (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var pEnd.1,
                   Arg.imm 41, Arg.imm 1, ()) fun rEnd =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h4)
                  (Arg.var rEnd.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun c4 =>
                Expr.jnz (Arg.var c4.1) (Expr.ret (Arg.imm 6, ())) (Expr.ret (Arg.imm 1, ())))
                Blocks.nil)
              fun Jp =>
              Expr.let_ (Op.mk (sig := [i32]) (OpCode.zext 32 64) (Arg.imm 9#32, ())) fun z9 =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h5)
                (Arg.var gkBv, Arg.var z9.1, ())) fun c5 =>
              Expr.jnz (Arg.var c5.1)
                (Expr.call (as := [i64, i64, i64, i64, i64]) (bs :=
                  [i64]) "brep_stepimp_match_chunk"
                  (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r6.1,
                   Arg.imm 44, Arg.imm 1, ()) fun r7 =>
                Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
                  (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r7.1, ()) fun r8 =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h6)
                  (Arg.var r8.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun c6 =>
                Expr.jnz (Arg.var c6.1) (Expr.ret (Arg.imm 6, ()))
                  (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                    (Arg.var outPtr, Arg.imm 144, ())) fun pR2 =>
                  Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                    "brep_stepimp_parse_fixed_s6_into"
                    (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r8.1,
                     Arg.var pR2.1, ()) fun r9 =>
                  Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
                    (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r9.1,
                      ()) fun r10 =>
                  Expr.jump Jp.1 (Arg.var r10.1, ())))
                (Expr.jump Jp.1 (Arg.var r6.1, ())))))) m1 := by
  have hP1 := stepImpIdxRo_props hm1 hRo
  rcases hP1 with ⟨_, _, _, hMax, _, _, _, _, _, hBuf1, _, _⟩
  have hLt64 := si_maxLen_lt
  have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := si_bv64_ofNat_toNat (by omega)
  have hGpNe := si_bv64_ne_err (p := gpBv) (by rw [hGpNat]; exact hGpLe) hMax
  apply wp_call_stepimp_skip_open_name hSkipName hLenEq hBuf1 (posBv := gpBv)
    (Or.inr (by rw [hGpNat]; exact hGpLe))
  dsimp only [Arg.val]; simp only [hGpNe, ↓reduceIte]; rw [hGpNat]
  cases h0 : stepImpSkipOpenName raw gEnt.payloadOff with
  | none =>
    simp only [stepImpOptOffBv]
    apply wp_call_stepimp_parse_ref hParseRef hLenEq hBuf1 (Or.inl rfl)
    dsimp only [Arg.val]; simp only [↓reduceIte]
    sym => fsteps_nogrp; ftactic =>
    unfold siEdgeCircEllPure at hPost; simp only [h0, bind, Option.bind] at hPost
    exact hPost m1 (si_edge_to_r160 hm1)
  | some cp0 =>
    simp only [stepImpOptOffBv]
    have h0b := si_skipOpenName_bounds hGpLe h0
    have h0ne := si_bv64_ofNat_ne_err h0b.2 hMax
    have h0nat := si_bv64_ofNat_toNat (n := cp0) (by omega)
    apply wp_call_stepimp_parse_ref hParseRef hLenEq hBuf1
      (posBv := BitVec.ofNat 64 cp0) (Or.inr (by rw [h0nat]; exact h0b.2))
    dsimp only [Arg.val]; simp only [h0ne, ↓reduceIte]; rw [h0nat]
    cases hRf : stepImpParseRef raw cp0 with
    | none =>
      simp only [stepImpOptRefBv]
      sym => fsteps_nogrp; ftactic =>
      unfold siEdgeCircEllPure at hPost; simp only [h0, hRf, bind, Option.bind] at hPost
      exact hPost m1 (si_edge_to_r160 hm1)
    | some pr =>
      rcases pr with ⟨axId, cp1⟩
      simp only [stepImpOptRefBv]
      have h1b := si_parseRef_bounds h0b.2 hRf
      have hRfNe := si_optRef_ne_zero (en := cp1) h1b.1 h1b.2.1
      have hAxLo := si_bv64_pack32_lo (en := cp1) h1b.2.1
      have hAxHi := si_bv64_pack32_shr (en := cp1) (id := axId)
        (by unfold stepImpMaxLen at hMax; omega) h1b.2.1
      have hSh32 : (32 : BitVec 64) = 32#64 := rfl
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_stepimp_parse_ax2 hAx2 hOut64Ne hOut64Wrap
        (si_edge_focus_ax2 hm1) (si_ro_lift_idx hRo)
      · intro hAxN m2 hm2
        dsimp only [Arg.val] at hAxN; rw [hAxLo] at hAxN
        dsimp only [stepImpErrSyntaxRc]
        sym => fsteps_nogrp; ftactic =>
        unfold siEdgeCircEllPure at hPost; simp only [h0, hRf, hAxN, bind, Option.bind] at hPost
        exact hPost m2 (si_edge_fail_ax2 hm2)
      · intro ax2 hAxS m2 hm2
        dsimp only [Arg.val] at hAxS; rw [hAxLo] at hAxS
        dsimp only [stepImpOkRc]
        sym => fsteps_nogrp; ftactic =>
        have hm2E := si_edge_unfocus_ax2 hm2
        have hBuf2 := si_ro_lift_buf (si_idx_buf_ro hRo) m2 hm2E
        have hCp1Ne := si_bv64_ne_err
          (p := ((BitVec.ofNat 64 cp1 <<< (32 : Nat)) |||
            BitVec.ofNat 64 axId) >>> (32 : BitVec 64))
          (by rw [hSh32, hAxHi]; exact h1b.2.2.2) hMax
        apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf2
          (posBv := ((BitVec.ofNat 64 cp1 <<< (32 : Nat)) |||
            BitVec.ofNat 64 axId) >>> (32 : BitVec 64))
          (Or.inr (by rw [hSh32, hAxHi]; exact h1b.2.2.2))
        dsimp only [Arg.val]; simp only [hCp1Ne, ↓reduceIte]; rw [hSh32, hAxHi]
        cases hW2 : stepImpSkipWs raw cp1 with
        | none =>
          simp only [stepImpOptOffBv]
          apply wp_call_stepimp_match_chunk hMatch hLenEq hBuf2 (posBv := stepImpErr)
          dsimp only [Arg.val]; simp only [↓reduceIte]
          apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf2 (Or.inl rfl)
          dsimp only [Arg.val]; simp only [↓reduceIte, stepImpErr]
          sym => fsteps_nogrp; ftactic =>
          unfold siEdgeCircEllPure at hPost
          simp only [h0, hRf, hAxS, hW2, bind, Option.bind] at hPost
          exact hPost m2 (si_edge_to_r160 hm2E)
        | some cp2 =>
          simp only [stepImpOptOffBv]
          have h2b := si_skipWs_bounds h1b.2.2.2 hW2
          have h2ne := si_bv64_ofNat_ne_err h2b.2 hMax
          have h2nat := si_bv64_ofNat_toNat (n := cp2) (by omega)
          apply wp_call_stepimp_match_chunk hMatch hLenEq hBuf2 (posBv := BitVec.ofNat 64 cp2)
          dsimp only [Arg.val]; simp only [h2ne, ↓reduceIte]; rw [h2nat]
          simp only [show (44 : BitVec 64).toNat = 44 from rfl,
            show (1 : BitVec 64).toNat = 1 from rfl]
          cases hM3 : stepImpMatchChunk raw cp2 44 1 with
          | none =>
            simp only [stepImpOptOffBv]
            apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf2 (Or.inl rfl)
            dsimp only [Arg.val]; simp only [↓reduceIte, stepImpErr]
            sym => fsteps_nogrp; ftactic =>
            unfold siEdgeCircEllPure at hPost
            simp only [h0, hRf, hAxS, hW2, hM3, bind, Option.bind] at hPost
            exact hPost m2 (si_edge_to_r160 hm2E)
          | some cp3 =>
            simp only [stepImpOptOffBv]
            have h3b := si_matchChunk_bounds hM3
            have h3ne := si_bv64_ofNat_ne_err h3b.2 hMax
            have h3nat := si_bv64_ofNat_toNat (n := cp3) (by omega)
            apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf2
              (posBv := BitVec.ofNat 64 cp3) (Or.inr (by rw [h3nat]; exact h3b.2))
            dsimp only [Arg.val]; simp only [h3ne, ↓reduceIte]; rw [h3nat]
            cases hW4 : stepImpSkipWs raw cp3 with
            | none =>
              simp only [stepImpOptOffBv, stepImpErr]
              sym => fsteps_nogrp; ftactic =>
              unfold siEdgeCircEllPure at hPost
              simp only [h0, hRf, hAxS, hW2, hM3, hW4, bind, Option.bind] at hPost
              exact hPost m2 (si_edge_to_r160 hm2E)
            | some cp4 =>
              simp only [stepImpOptOffBv]
              have h4b := si_skipWs_bounds h3b.2 hW4
              have h4ne := si_bv64_ofNat_ne_err h4b.2 hMax
              have h4nat := si_bv64_ofNat_toNat (n := cp4) (by omega)
              sym => fsteps_nogrp; ftactic =>
              apply wp_call_stepimp_parse_fixed_s6_into hFixed hLenEq
                (si_edge_focus_r1 hm2E) (si_ro_lift_buf (si_idx_buf_ro hRo))
                (posBv := BitVec.ofNat 64 cp4)
              · intro hR1N m3 hm3
                rw [h4nat] at hR1N
                have hBuf3 := si_ro_lift_buf (si_ro_lift_buf (si_idx_buf_ro hRo)) m3 hm3
                apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf3 (Or.inl rfl)
                dsimp only [Arg.val]; simp only [↓reduceIte]
                have hNonePost : siEdgeCircEllPure raw ents gEnt ed0 = none := by
                  unfold siEdgeCircEllPure
                  simp only [h0, hRf, hAxS, hW2, hM3, hW4, hR1N, bind, Option.bind]
                rw [hNonePost] at hPost
                apply wp_join_group (ts := [i64])
                  (P := fun (pEnd, ()) m4 => pEnd = stepImpErr ∧ (region outPtr 160 ⋆ R) m4)
                · rintro _ ⟨pEnd, ⟨⟩⟩ m4 ⟨hE, hm4⟩
                  rw [hE]
                  have hBuf4 := si_ro_lift_buf (si_idx_buf_ro hRo) m4 hm4
                  apply wp_call_stepimp_match_chunk hMatch hLenEq hBuf4 (posBv := stepImpErr)
                  dsimp only [Arg.val]; simp only [↓reduceIte, stepImpErr]
                  sym => fsteps_nogrp; ftactic => exact hm4
                · intro Jp hJp
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      apply wp_call_stepimp_match_chunk hMatch hLenEq hBuf3 (posBv := stepImpErr)
                      dsimp only [Arg.val]; simp only [↓reduceIte]
                      apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf3 (Or.inl rfl)
                      dsimp only [Arg.val]; simp only [↓reduceIte, stepImpErr]
                      sym => fsteps_nogrp; ftactic => exact si_edge_fail_r1 hm3
                    · ftactic => exact ⟨rfl, si_edge_fail_r1 hm3⟩
              · intro r1 cp5 hR1S m3 hm3
                rw [h4nat] at hR1S
                have hm3E := si_edge_unfocus_r1 hm3
                have hBuf3 := si_ro_lift_buf (si_idx_buf_ro hRo) m3 hm3E
                have h5le := stepImp_parse_fixed_s6_core_end_le hR1S
                have h5ne := si_bv64_ofNat_ne_err h5le hMax
                have h5nat := si_bv64_ofNat_toNat (n := cp5) (by omega)
                apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf3
                  (posBv := BitVec.ofNat 64 cp5) (Or.inr (by rw [h5nat]; exact h5le))
                dsimp only [Arg.val]; simp only [h5ne, ↓reduceIte]; rw [h5nat]
                cases hW6 : stepImpSkipWs raw cp5 with
                | none =>
                  simp only [stepImpOptOffBv]
                  have hNonePost : siEdgeCircEllPure raw ents gEnt ed0 = none := by
                    unfold siEdgeCircEllPure
                    simp only [h0, hRf, hAxS, hW2, hM3, hW4, hR1S, hW6, bind, Option.bind]
                  rw [hNonePost] at hPost
                  apply wp_join_group (ts := [i64])
                    (P := fun (pEnd, ()) m4 => pEnd = stepImpErr ∧ (region outPtr 160 ⋆ R) m4)
                  · rintro _ ⟨pEnd, ⟨⟩⟩ m4 ⟨hE, hm4⟩
                    rw [hE]
                    have hBuf4 := si_ro_lift_buf (si_idx_buf_ro hRo) m4 hm4
                    apply wp_call_stepimp_match_chunk hMatch hLenEq hBuf4 (posBv := stepImpErr)
                    dsimp only [Arg.val]; simp only [↓reduceIte, stepImpErr]
                    sym => fsteps_nogrp; ftactic => exact hm4
                  · intro Jp hJp
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                        apply wp_call_stepimp_match_chunk hMatch hLenEq hBuf3 (posBv := stepImpErr)
                        dsimp only [Arg.val]; simp only [↓reduceIte]
                        apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf3 (Or.inl rfl)
                        dsimp only [Arg.val]; simp only [↓reduceIte, stepImpErr]
                        sym => fsteps_nogrp; ftactic => exact si_edge_to_r160 hm3E
                      · ftactic => exact ⟨rfl, si_edge_to_r160 hm3E⟩
                | some cp6 =>
                  simp only [stepImpOptOffBv]
                  have h6b := si_skipWs_bounds h5le hW6
                  have h6ne := si_bv64_ofNat_ne_err h6b.2 hMax
                  have h6nat := si_bv64_ofNat_toNat (n := cp6) (by omega)
                  let r2Opt : Option (Int × Nat) :=
                    if gEnt.kind == stepImpKEllipse then do
                      let cp7 ← stepImpMatchChunk raw cp6 44 1
                      let cp8 ← stepImpSkipWs raw cp7
                      let (r2, cp9) ← stepImpParseFixedS6Core raw cp8
                      let cp10 ← stepImpSkipWs raw cp9
                      some (r2, cp10)
                    else some (ed0.r2S6, cp6)
                  let mkEd (r2 : Int) : StepImpEdgeModel :=
                    { ed0 with curveKind := gEnt.kind, ax2 := ax2, r1S6 := r1, r2S6 := r2 }
                  have hAtR2 : siEdgeCircEllPure raw ents gEnt ed0 =
                      match r2Opt with
                      | none => none
                      | some (r2,
                          cp10) => (stepImpMatchChunk raw cp10 41 1).bind fun _ => some (mkEd r2) :=
                            by
                    unfold siEdgeCircEllPure
                    simp only [h0, hRf, hAxS, hW2, hM3, hW4, hR1S, hW6, bind, Option.bind]
                    by_cases hEll : (gEnt.kind == stepImpKEllipse) = true
                    · simp only [r2Opt, hEll, ↓reduceIte, bind, Option.bind]
                      cases h7 : stepImpMatchChunk raw cp6 44 1 with
                      | none => rfl
                      | some cp7 =>
                        dsimp only
                        cases h8 : stepImpSkipWs raw cp7 with
                        | none => rfl
                        | some cp8 =>
                          dsimp only
                          cases h9 : stepImpParseFixedS6Core raw cp8 with
                          | none => rfl
                          | some pr9 =>
                            dsimp only
                            cases h10 : stepImpSkipWs raw pr9.2 <;> rfl
                    · simp only [r2Opt, Bool.eq_false_iff.mpr hEll, Bool.false_eq_true,
                        ↓reduceIte]; rfl
                  apply wp_join_group (ts := [i64])
                    (P := fun (pEnd, ()) m4 =>
                      (pEnd = stepImpErr ∧ r2Opt = none ∧ (region outPtr 160 ⋆ R) m4) ∨
                      (∃ r2, pEnd.toNat ≤ raw.length ∧ r2Opt = some (r2, pEnd.toNat) ∧
                        (StepImpEdgeAt outPtr (mkEd r2) ⋆ R) m4))
                  · rintro _ ⟨pEnd, ⟨⟩⟩ m4 (⟨hE, hRN, hm4⟩ | ⟨r2, hEle, hRS, hm4⟩)
                    · rw [hE]
                      have hBuf4 := si_ro_lift_buf (si_idx_buf_ro hRo) m4 hm4
                      apply wp_call_stepimp_match_chunk hMatch hLenEq hBuf4 (posBv := stepImpErr)
                      dsimp only [Arg.val]; simp only [↓reduceIte, stepImpErr]
                      sym => fsteps_nogrp; ftactic =>
                      rw [hAtR2, hRN] at hPost; exact hPost m4 hm4
                    · have hBuf4 := si_ro_lift_buf (si_idx_buf_ro hRo) m4 hm4
                      have hEne := si_bv64_ne_err hEle hMax
                      apply wp_call_stepimp_match_chunk hMatch hLenEq hBuf4 (posBv := pEnd)
                      dsimp only [Arg.val]; simp only [hEne, ↓reduceIte]
                      simp only [show (41 : BitVec 64).toNat = 41 from rfl,
                        show (1 : BitVec 64).toNat = 1 from rfl]
                      cases hCl : stepImpMatchChunk raw pEnd.toNat 41 1 with
                      | none =>
                        simp only [stepImpOptOffBv, stepImpErr]
                        sym => fsteps_nogrp; ftactic =>
                        rw [hAtR2, hRS] at hPost; simp only [hCl, Option.bind] at hPost
                        exact hPost m4 (si_edge_to_r160 hm4)
                      | some pCl =>
                        simp only [stepImpOptOffBv]
                        have hClb := si_matchChunk_bounds hCl
                        have hClNe := si_bv64_ofNat_ne_err hClb.2 hMax
                        sym => fsteps_nogrp; ftactic =>
                        rw [hAtR2, hRS] at hPost; simp only [hCl, Option.bind] at hPost
                        exact hPost m4 hm4
                  · intro Jp hJp
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                        have hEll : gEnt.kind = stepImpKEllipse := by
                          rw [← hGkNat]; unfold stepImpKEllipse; c0_grind
                        apply wp_call_stepimp_match_chunk hMatch hLenEq hBuf3
                          (posBv := BitVec.ofNat 64 cp6)
                        dsimp only [Arg.val]; simp only [h6ne, ↓reduceIte]; rw [h6nat]
                        simp only [show (44 : BitVec 64).toNat = 44 from rfl,
                          show (1 : BitVec 64).toNat = 1 from rfl]
                        cases h7 : stepImpMatchChunk raw cp6 44 1 with
                        | none =>
                          simp only [stepImpOptOffBv]
                          apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf3 (Or.inl rfl)
                          dsimp only [Arg.val]; simp only [↓reduceIte, stepImpErr]
                          sym => fsteps_nogrp; ftactic =>
                          rw [hAtR2] at hPost
                          simp only [r2Opt, hEll, beq_self_eq_true, ↓reduceIte, h7, bind,
                            Option.bind] at hPost
                          exact hPost m3 (si_edge_to_r160 hm3E)
                        | some cp7 =>
                          simp only [stepImpOptOffBv]
                          have h7b := si_matchChunk_bounds h7
                          have h7ne := si_bv64_ofNat_ne_err h7b.2 hMax
                          have h7nat := si_bv64_ofNat_toNat (n := cp7) (by omega)
                          apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf3
                            (posBv := BitVec.ofNat 64 cp7) (Or.inr (by rw [h7nat]; exact h7b.2))
                          dsimp only [Arg.val]; simp only [h7ne, ↓reduceIte]; rw [h7nat]
                          cases h8 : stepImpSkipWs raw cp7 with
                          | none =>
                            simp only [stepImpOptOffBv, stepImpErr]
                            sym => fsteps_nogrp; ftactic =>
                            rw [hAtR2] at hPost
                            simp only [r2Opt, hEll, beq_self_eq_true, ↓reduceIte, h7, h8, bind,
                              Option.bind] at hPost
                            exact hPost m3 (si_edge_to_r160 hm3E)
                          | some cp8 =>
                            simp only [stepImpOptOffBv]
                            have h8b := si_skipWs_bounds h7b.2 h8
                            have h8ne := si_bv64_ofNat_ne_err h8b.2 hMax
                            have h8nat := si_bv64_ofNat_toNat (n := cp8) (by omega)
                            sym => fsteps_nogrp; ftactic =>
                            apply wp_call_stepimp_parse_fixed_s6_into hFixed hLenEq
                              (si_edge_focus_r2 hm3E) (si_ro_lift_buf (si_idx_buf_ro hRo))
                              (posBv := BitVec.ofNat 64 cp8)
                            · intro hR2N m4 hm4
                              rw [h8nat] at hR2N
                              have hBuf4 :=
                                si_ro_lift_buf (si_ro_lift_buf (si_idx_buf_ro hRo)) m4 hm4
                              apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf4 (Or.inl rfl)
                              dsimp only [Arg.val]; simp only [↓reduceIte]
                              exact hJp (stepImpErr, ()) m4 (Or.inl ⟨rfl,
                                by simp [r2Opt, hEll, h7, h8, hR2N], si_edge_fail_r2 hm4⟩)
                            · intro r2 cp9 hR2S m4 hm4
                              rw [h8nat] at hR2S
                              have hm4E := si_edge_unfocus_r2 hm4
                              have hBuf4 := si_ro_lift_buf (si_idx_buf_ro hRo) m4 hm4E
                              have h9le := stepImp_parse_fixed_s6_core_end_le hR2S
                              have h9ne := si_bv64_ofNat_ne_err h9le hMax
                              have h9nat := si_bv64_ofNat_toNat (n := cp9) (by omega)
                              apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf4
                                (posBv := BitVec.ofNat 64 cp9) (Or.inr (by rw [h9nat]; exact h9le))
                              dsimp only [Arg.val]; simp only [h9ne, ↓reduceIte]; rw [h9nat]
                              cases h10 : stepImpSkipWs raw cp9 with
                              | none =>
                                simp only [stepImpOptOffBv]
                                exact hJp (stepImpErr, ()) m4 (Or.inl ⟨rfl,
                                  by simp [r2Opt, hEll, h7, h8, hR2S, h10], si_edge_to_r160 hm4E⟩)
                              | some cp10 =>
                                simp only [stepImpOptOffBv]
                                have h10b := si_skipWs_bounds h9le h10
                                have h10nat := si_bv64_ofNat_toNat (n := cp10) (by omega)
                                exact hJp (BitVec.ofNat 64 cp10, ()) m4 (Or.inr ⟨r2,
                                  by rw [h10nat]; exact h10b.2,
                                  by rw [h10nat]; simp [r2Opt, hEll, h7, h8, hR2S, h10], hm4E⟩)
                      · ftactic =>
                        have hNeEll : gEnt.kind ≠ stepImpKEllipse := by
                          intro h; apply (by assumption : ¬ gkBv = 9#64)
                          apply BitVec.eq_of_toNat_eq; rw [hGkNat, h]; rfl
                        exact Or.inr ⟨ed0.r2S6, by rw [h6nat]; exact h6b.2,
                          by rw [h6nat]; simp [r2Opt, hNeEll], hm3E⟩

/-- Helper for the `B_SPLINE_CURVE_WITH_KNOTS` degree tail after `bp0`. -/
private theorem wp_edge_bspline_tail {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {bufPtr outPtr bp0Bv : BitVec 64} {raw : List UInt8}
    {gEnt : StepImpEntModel} {ed0 : StepImpEdgeModel}
    {R : Mem 64 → Prop} {m1 : Mem 64} {hEq : Ty.bool = i64.mask}
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hU64End : Γ.Has "brep_stepimp_u64_end" brepStepimpU64EndSpec)
    (hU64Val : Γ.Has "brep_stepimp_u64_val" brepStepimpU64ValSpec)
    (hMax : raw.length ≤ stepImpMaxLen)
    (hbp0 : bp0Bv = stepImpErr ∨ bp0Bv.toNat ≤ raw.length)
    (hm1 : (StepImpEdgeAt outPtr { ed0 with curveKind := gEnt.kind } ⋆ R) m1)
    (hRo : ∀ mR, R mR → StepImpBufAt bufPtr raw mR)
    (hPost : match (if bp0Bv =
      stepImpErr then none else siEdgeBSplineTail raw gEnt ed0 bp0Bv.toNat) with
      | none => ∀ m', (region outPtr 160 ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m'
      | some ed' => ∀ m', (StepImpEdgeAt outPtr ed' ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpOkRc, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var bp0Bv, ()) fun r1 =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_u64_end"
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r1.1, ()) fun rDe =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool hEq)
        (Arg.var rDe.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun c1 =>
      Expr.jnz (Arg.var c1.1) (Expr.ret (Arg.imm 6, ()))
        (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_u64_val"
          (Arg.var bufPtr, Arg.var r1.1, Arg.var rDe.1, ()) fun rDg =>
        Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32) (Arg.var rDg.1, ())) fun tD =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
          (Arg.var outPtr, Arg.imm 12, ())) fun pD =>
        Expr.store (t := i32) (Arg.var tD.1) (Arg.var pD.1)
          (Expr.ret (Arg.imm 1, ())))) m1 := by
  have hLt64 := si_maxLen_lt
  have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := si_bv64_ofNat_toNat (by omega)
  have hBuf1 := si_ro_lift_buf hRo m1 hm1
  rcases hbp0 with hErr | h0le
  · subst hErr
    apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf1 (Or.inl rfl)
    dsimp only [Arg.val]; simp only [↓reduceIte]
    apply wp_call_stepimp_u64_end hU64End hLenEq hBuf1 (posBv := stepImpErr)
    dsimp only [Arg.val]; rw [si_u64End_err_e hMax]; simp only [stepImpOptOffBv, stepImpErr]
    sym => fsteps_nogrp; ftactic => exact si_edge_to_r160 hm1
  · have h0ne := si_bv64_ne_err h0le hMax
    simp only [h0ne, ↓reduceIte] at hPost
    apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf1 (posBv := bp0Bv) (Or.inr h0le)
    dsimp only [Arg.val]; simp only [h0ne, ↓reduceIte]
    cases hW1 : stepImpSkipWs raw bp0Bv.toNat with
    | none =>
      simp only [stepImpOptOffBv]
      apply wp_call_stepimp_u64_end hU64End hLenEq hBuf1 (posBv := stepImpErr)
      dsimp only [Arg.val]; rw [si_u64End_err_e hMax]; simp only [stepImpOptOffBv, stepImpErr]
      sym => fsteps_nogrp; ftactic =>
      unfold siEdgeBSplineTail at hPost; simp only [hW1, bind, Option.bind] at hPost
      exact hPost m1 (si_edge_to_r160 hm1)
    | some bp1 =>
      simp only [stepImpOptOffBv]
      have h1b := si_skipWs_bounds h0le hW1
      have h1nat := si_bv64_ofNat_toNat (n := bp1) (by omega)
      apply wp_call_stepimp_u64_end hU64End hLenEq hBuf1 (posBv := BitVec.ofNat 64 bp1)
      dsimp only [Arg.val]; rw [h1nat]
      cases hDe : stepImpU64End raw bp1 with
      | none =>
        simp only [stepImpOptOffBv, stepImpErr]
        sym => fsteps_nogrp; ftactic =>
        unfold siEdgeBSplineTail at hPost; simp only [hW1, hDe, bind, Option.bind] at hPost
        exact hPost m1 (si_edge_to_r160 hm1)
      | some dEn =>
        simp only [stepImpOptOffBv]
        have hDb := si_u64End_bounds hDe
        have hDNe := si_bv64_ofNat_ne_err hDb.2.1 hMax
        have hDNat := si_bv64_ofNat_toNat (n := dEn) (by omega)
        sym => fsteps_nogrp; ftactic =>
        apply wp_call_stepimp_u64_val hU64Val hBuf1
          (stBv := BitVec.ofNat 64 bp1) (enBv := BitVec.ofNat 64 dEn)
          (by rw [h1nat, hDNat]; omega) (by rw [hDNat]; exact hDb.2.1)
          (by rw [h1nat, hDNat]; exact hDb.2.2.1)
          (fun j hj1 hj2 => (hDb.2.2.2 j (by rwa [h1nat] at hj1) (by rwa [hDNat] at hj2)).1)
        dsimp only [Arg.val]; rw [h1nat, hDNat]
        revert hm1
        sym => fsteps_nogrp; ftactic =>
        intro hm1
        apply si_edge_store_bsdeg (deg := stepImpU64Val raw bp1 dEn % 2 ^ 32) hm1
          (by exact si_bv64_trunc32_ofNat _)
        intro m2 hm2
        sym => fsteps_nogrp; ftactic =>
        unfold siEdgeBSplineTail at hPost; simp only [hW1, hDe, bind, Option.bind] at hPost
        exact hPost m2 hm2

/-! ## 3. Function 24a (`brep_stepimp_parse_edge_geom_wp`) -/

/-- 24a. `brep_stepimp_parse_edge_geom_wp` -/
public theorem brep_stepimp_parse_edge_geom_wp (Γ : Env)
    (hFind : Γ.Has "brep_stepimp_find_entity" brepStepimpFindEntitySpec)
    (hSkipName : Γ.Has "brep_stepimp_skip_open_name" brepStepimpSkipOpenNameSpec)
    (hParseRef : Γ.Has "brep_stepimp_parse_ref" brepStepimpParseRefSpec)
    (hPt3 : Γ.Has "brep_stepimp_parse_point3" brepStepimpParsePoint3Spec)
    (hAx2 : Γ.Has "brep_stepimp_parse_ax2" brepStepimpParseAx2Spec)
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hMatch : Γ.Has "brep_stepimp_match_chunk" brepStepimpMatchChunkSpec)
    (hFixed : Γ.Has "brep_stepimp_parse_fixed_s6_into" brepStepimpParseFixedS6IntoSpec)
    (hFindBsp : Γ.Has "brep_stepimp_find_complex_bspline" brepStepimpFindComplexBSplineSpec)
    (hU64End : Γ.Has "brep_stepimp_u64_end" brepStepimpU64EndSpec)
    (hU64Val : Γ.Has "brep_stepimp_u64_val" brepStepimpU64ValSpec) :
    ∀ xs m Q X, brepStepimpParseEdgeGeomSpec xs m Q X →
      Func.wp Γ brep_stepimp_parse_edge_geom.body xs m Q X := by
  dsimp [brep_stepimp_parse_edge_geom]
  rintro ⟨idxPtr, giBv, outPtr, ⟨⟩⟩ m Q X
    ⟨bufPtr, entsPtr, raw, ents, ed0, R, hGiLt, hOutNe, hOutWrap,
     hAxZ, hR1Z, hR2Z, hBsZ, hm, hRo, hPost⟩
  unfold Func.wp brep_stepimp_parse_edge_geom_body
  have hP := stepImpIdxRo_props hm hRo
  rcases hP with ⟨hIdxNe, hBufNe, hEntsNe, hMax, hEntMax, hL0, hL8, hL16, hL24, hBufM, hEntsM, hSl⟩
  have hLt64 := si_maxLen_lt; have hEntLt64 := si_maxEnts_lt
  have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := si_bv64_ofNat_toNat (by omega)
  have hNEq : (BitVec.ofNat 64 ents.length).toNat = ents.length := si_bv64_ofNat_toNat (by omega)
  have hOut64Ne : outPtr + 64#64 ≠ 0#64 := si_ptr_add_ne_zero (by decide) (by omega)
  have hOut88Ne : outPtr + 88#64 ≠ 0#64 := si_ptr_add_ne_zero (by decide) (by omega)
  have hOut64Wrap : (outPtr + 64#64).toNat + 72 < 2 ^ 64 := by
    rw [BitVec.toNat_add, si_bv64_ofNat_toNat (by decide), Nat.mod_eq_of_lt (by omega)]; omega
  have hGiEq : giBv = BitVec.ofNat 64 giBv.toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hGiFld := si_ent_load_field hEntsM hGiLt
  rw [← hGiEq] at hGiFld
  have hGiInfo := hEntsM.2 giBv.toNat hGiLt
  have hGiSl := hSl giBv.toNat hGiLt
  let gEnt := ents[giBv.toNat]'hGiLt
  rw [si_ent_getD hGiLt] at hPost
  have hGpLe : gEnt.payloadOff ≤ raw.length := by dsimp only [gEnt]; omega
  have hGkNat : (BitVec.setWidth 64 (BitVec.ofNat 32 gEnt.kind)).toNat = gEnt.kind := by
    rw [si_bv32_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hGiInfo.2.1]
  have hGpNat : (BitVec.setWidth 64 (BitVec.ofNat 32 gEnt.payloadOff)).toNat = gEnt.payloadOff := by
    rw [si_bv32_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hGiInfo.2.2.1]
  have hGlNat : (BitVec.setWidth 64 (BitVec.ofNat 32 gEnt.payloadLen)).toNat = gEnt.payloadLen := by
    rw [si_bv32_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hGiInfo.2.2.2.1]
  apply wp_load_ro64 hL0
  sym => fsteps_nogrp; ftactic =>
  apply wp_load_ro64 hL8
  sym => fsteps_nogrp; ftactic =>
  apply wp_load_ro64 hL16
  sym => fsteps_nogrp; ftactic =>
  apply wp_load_ro64 hL24
  sym => fsteps_nogrp; ftactic =>
  refine ⟨BitVec.ofNat 32 gEnt.kind, hGiFld.2.1, ?_⟩
  sym => fsteps_nogrp; ftactic =>
  refine ⟨BitVec.ofNat 32 gEnt.payloadOff, hGiFld.2.2.1, ?_⟩
  sym => fsteps_nogrp; ftactic =>
  refine ⟨BitVec.ofNat 32 gEnt.payloadLen, hGiFld.2.2.2, ?_⟩
  revert hm
  sym => fsteps_nogrp; ftactic =>
  intro hm
  have hKTr : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 gEnt.kind)) =
      BitVec.ofNat 32 gEnt.kind := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hGkNat, BitVec.toNat_ofNat]
  apply si_edge_store_kind (gk := gEnt.kind) hm (by exact hKTr); intro m1 hm1
  have hBuf1 := si_ro_lift_buf (si_idx_buf_ro hRo) m1 hm1
  sym =>
    fsteps_nogrp
    · ftactic =>
      -- LINE (gk == 7)
      have hKL : (ents[giBv.toNat]'hGiLt).kind = stepImpKLine := by
        change gEnt.kind = stepImpKLine
        rw [← hGkNat]; unfold stepImpKLine; c0_grind
      have hEqL : stepImpParseEdgeGeomPure raw ents (ents[giBv.toNat]'hGiLt) ed0 =
          siEdgeLinePure raw ents gEnt ed0 := by
        unfold stepImpParseEdgeGeomPure siEdgeLinePure
        dsimp only [gEnt]
        simp only [hKL, beq_self_eq_true, ↓reduceIte]
      rw [hEqL] at hPost
      exact wp_edge_line hFind hSkipName hParseRef hPt3 hSkipWs hMatch hFixed
        hOut64Ne hOut88Ne hAxZ hGpNat hGpLe hm1 hRo hPost
    · ftactic =>
      -- Not LINE: CIRCLE/ELLIPSE (join group), BSPLINE_CURVE, else
      have hNeL : (ents[giBv.toNat]'hGiLt).kind ≠ stepImpKLine := by
        intro h; apply (by assumption : ¬ BitVec.setWidth 64 _ = 7#64)
        apply BitVec.eq_of_toNat_eq; rw [hGkNat]; exact congrArg id h
      let isCE : Bool := gEnt.kind == stepImpKCircle || gEnt.kind == stepImpKEllipse
      apply wp_join_group (ts := []) (P := fun () mC => mC = m1 ∧ isCE = true)
      · rintro _ ⟨⟩ mC ⟨hmC, hCE⟩
        rw [hmC]
        have hCEE : ((ents[giBv.toNat]'hGiLt).kind == stepImpKCircle ||
            (ents[giBv.toNat]'hGiLt).kind == stepImpKEllipse) = true := hCE
        have hEqCE : stepImpParseEdgeGeomPure raw ents (ents[giBv.toNat]'hGiLt) ed0 =
            siEdgeCircEllPure raw ents gEnt ed0 := by
          unfold stepImpParseEdgeGeomPure siEdgeCircEllPure
          dsimp only [gEnt]
          simp only [beq_eq_false_iff_ne.mpr hNeL, Bool.false_eq_true, ↓reduceIte, hCEE]
        rw [hEqCE] at hPost
        exact wp_edge_circ_ell hSkipName hParseRef hAx2 hSkipWs hMatch hFixed
          hOut64Ne hOut64Wrap hGkNat hGpNat hGpLe hm1 hRo hPost
      · intro JCE hJCE
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hK8 : gEnt.kind = stepImpKCircle := by
              rw [← hGkNat]; unfold stepImpKCircle; c0_grind
            exact ⟨rfl, by simp [isCE, hK8]⟩
          · ftactic =>
            have hK9 : gEnt.kind = stepImpKEllipse := by
              rw [← hGkNat]; unfold stepImpKEllipse; c0_grind
            exact ⟨rfl, by simp [isCE, hK9]⟩
          · ftactic =>
            -- B_SPLINE_CURVE (gk == 10)
            have hNe8 : (ents[giBv.toNat]'hGiLt).kind ≠ stepImpKCircle := by
              intro h; apply (by assumption : ¬ BitVec.setWidth 64 _ = 8#64)
              apply BitVec.eq_of_toNat_eq; rw [hGkNat]; exact congrArg id h
            have hNe9 : (ents[giBv.toNat]'hGiLt).kind ≠ stepImpKEllipse := by
              intro h; apply (by assumption : ¬ BitVec.setWidth 64 _ = 9#64)
              apply BitVec.eq_of_toNat_eq; rw [hGkNat]; exact congrArg id h
            have hK10 : (ents[giBv.toNat]'hGiLt).kind = stepImpKBSplineCurve := by
              change gEnt.kind = stepImpKBSplineCurve
              rw [← hGkNat]; unfold stepImpKBSplineCurve; c0_grind
            have hGpNe := si_bv64_ne_err (by rw [hGpNat]; exact hGpLe) hMax
            apply wp_call_stepimp_skip_open_name hSkipName hLenEq hBuf1
              (Or.inr (by rw [hGpNat]; exact hGpLe))
            dsimp only [Arg.val]; simp only [hGpNe, ↓reduceIte]; rw [hGpNat]
            let bp0Opt : Option Nat :=
              match stepImpSkipOpenName raw gEnt.payloadOff with
              | some p => some p
              | none =>
                if gEnt.payloadOff + gEnt.payloadLen ≤ raw.length && gEnt.payloadLen ≥ 2 then
                  stepImpFindComplexBSpline raw gEnt.payloadOff (gEnt.payloadOff +
                    gEnt.payloadLen) false
                else none
            have hBspEq : stepImpParseEdgeGeomPure raw ents (ents[giBv.toNat]'hGiLt) ed0 =
                (bp0Opt >>= siEdgeBSplineTail raw gEnt ed0) := by
              unfold stepImpParseEdgeGeomPure siEdgeBSplineTail
              simp only [beq_eq_false_iff_ne.mpr hNeL, beq_eq_false_iff_ne.mpr hNe8,
                beq_eq_false_iff_ne.mpr hNe9, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
              dsimp only [bp0Opt, gEnt]
              simp only [hK10, beq_self_eq_true, ↓reduceIte]
              cases hS : stepImpSkipOpenName raw (ents[giBv.toNat]'hGiLt).payloadOff with
              | some p => rfl
              | none =>
                by_cases hC : (decide ((ents[giBv.toNat]'hGiLt).payloadOff +
                    (ents[giBv.toNat]'hGiLt).payloadLen ≤ raw.length) &&
                    decide ((ents[giBv.toNat]'hGiLt).payloadLen ≥ 2)) = true
                · simp only [hC, ↓reduceIte]
                · simp only [Bool.eq_false_iff.mpr hC, Bool.false_eq_true, ↓reduceIte]
            rw [hBspEq] at hPost
            apply wp_join_group (ts := [i64])
              (P := fun (bp0Bv, ()) mB => mB = m1 ∧
                (bp0Bv = stepImpErr ∨ bp0Bv.toNat ≤ raw.length) ∧
                stepImpOptOffBv bp0Opt = bp0Bv)
            · rintro _ ⟨bp0Bv, ⟨⟩⟩ mB ⟨hmB, hbp0, hEq0⟩
              rw [hmB]
              have hPost' : match (if bp0Bv = stepImpErr then none
                  else siEdgeBSplineTail raw gEnt ed0 bp0Bv.toNat) with
                | none => ∀ m', (region outPtr 160 ⋆ R) m' →
                    Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m'
                | some ed' => ∀ m', (StepImpEdgeAt outPtr ed' ⋆ R) m' →
                    Q (BitVec.ofNat 64 stepImpOkRc, ()) m' := by
                cases hO : bp0Opt with
                | none =>
                  rw [hO] at hEq0; simp only [stepImpOptOffBv] at hEq0
                  rw [← hEq0]; simp only [↓reduceIte]; rw [hO] at hPost; exact hPost
                | some q =>
                  rw [hO] at hEq0; simp only [stepImpOptOffBv] at hEq0
                  have hqLe : q ≤ raw.length := by
                    dsimp only [bp0Opt] at hO
                    cases hS0 : stepImpSkipOpenName raw gEnt.payloadOff with
                    | some p => rw [hS0] at hO; cases hO; exact (si_skipOpenName_bounds hGpLe hS0).2
                    | none =>
                      rw [hS0] at hO
                      by_cases hC : (decide (gEnt.payloadOff + gEnt.payloadLen ≤ raw.length) &&
                          decide (gEnt.payloadLen ≥ 2)) = true
                      · simp only [hC, ↓reduceIte] at hO; exact (si_findComplex_bounds hGiSl hO).2
                      · simp [hC] at hO
                  have hqNe := si_bv64_ofNat_ne_err hqLe hMax
                  have hqNat := si_bv64_ofNat_toNat (n := q) (by omega)
                  rw [← hEq0]; simp only [hqNe, ↓reduceIte, hqNat]
                  rw [hO] at hPost; exact hPost
              exact wp_edge_bspline_tail hSkipWs hU64End hU64Val hMax hbp0 hm1
                (si_idx_buf_ro hRo) hPost'
            · intro J0 hJ0
              cases h0 : stepImpSkipOpenName raw gEnt.payloadOff with
              | some p =>
                simp only [stepImpOptOffBv]
                have h0b := si_skipOpenName_bounds hGpLe h0
                have h0ne := si_bv64_ofNat_ne_err h0b.2 hMax
                have h0nat := si_bv64_ofNat_toNat (n := p) (by omega)
                sym => fsteps_nogrp; ftactic =>
                exact ⟨rfl, Or.inr (by rw [h0nat]; exact h0b.2),
                  by simp [bp0Opt, h0, stepImpOptOffBv]⟩
              | none =>
                simp only [stepImpOptOffBv, stepImpErr]
                have hPoLeBv : (BitVec.setWidth 64 (BitVec.ofNat 32 gEnt.payloadOff)).toNat ≤
                    (BitVec.ofNat 64 raw.length).toNat := by rw [hGpNat, hLenEq]; exact hGpLe
                have hSubNat : (BitVec.ofNat 64 raw.length -
                    BitVec.setWidth 64 (BitVec.ofNat 32 gEnt.payloadOff)).toNat =
                    raw.length - gEnt.payloadOff := by
                  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hPoLeBv), hLenEq, hGpNat]
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have hGe2 : gEnt.payloadLen ≥ 2 := by rw [← hGlNat]; c0_grind
                    have hSumNat : (BitVec.setWidth 64 (BitVec.ofNat 32 gEnt.payloadOff) +
                        BitVec.setWidth 64 (BitVec.ofNat 32 gEnt.payloadLen)).toNat =
                        gEnt.payloadOff + gEnt.payloadLen := by
                      rw [BitVec.toNat_add, hGpNat, hGlNat,
                        Nat.mod_eq_of_lt (by dsimp only [gEnt] at *; omega)]
                    apply wp_call_stepimp_find_complex_bspline hFindBsp hLenEq hBuf1
                      (stBv := BitVec.setWidth 64 (BitVec.ofNat 32 gEnt.payloadOff))
                      (enBv := BitVec.setWidth 64 (BitVec.ofNat 32 gEnt.payloadOff) +
                        BitVec.setWidth 64 (BitVec.ofNat 32 gEnt.payloadLen))
                      (isSurfBv := 0#64)
                      (by rw [hGpNat, hSumNat]; omega)
                      (by rw [hSumNat]; exact hGiSl)
                    dsimp only [Arg.val]; rw [hGpNat, hSumNat]
                    have hDec0 : decide ((0#64 : BitVec 64) ≠ 0#64) = false := rfl
                    rw [hDec0]
                    have hSlE : gEnt.payloadOff + gEnt.payloadLen ≤ raw.length := hGiSl
                    cases hFc : stepImpFindComplexBSpline raw gEnt.payloadOff
                        (gEnt.payloadOff + gEnt.payloadLen) false with
                    | none =>
                      simp only [stepImpOptOffBv]
                      exact hJ0 _ _ ⟨rfl, Or.inl rfl, by
                        simp [bp0Opt, h0, hSlE, hGe2, hFc, stepImpOptOffBv]⟩
                    | some q =>
                      simp only [stepImpOptOffBv]
                      have hqb := si_findComplex_bounds hGiSl hFc
                      have hqnat := si_bv64_ofNat_toNat (n := q) (by omega)
                      exact hJ0 _ _ ⟨rfl,
                        Or.inr (by dsimp only [vals, Arg.val]; rw [hqnat]; exact hqb.2), by
                        simp [bp0Opt, h0, hSlE, hGe2, hFc, stepImpOptOffBv]⟩
                  all_goals (ftactic =>
                    first
                    | (exfalso; have hGt : gEnt.payloadOff > raw.length := by
                         rw [← hGpNat, ← hLenEq]; c0_grind
                       omega)
                    | (exfalso; have hGt : gEnt.payloadLen > raw.length - gEnt.payloadOff := by
                         rw [← hGlNat, ← hSubNat]; c0_grind
                       dsimp only [gEnt] at hGt; omega)
                    | (have hLt2 : ¬ (gEnt.payloadLen ≥ 2) := by rw [← hGlNat]; c0_grind
                       exact ⟨rfl, Or.inl rfl, by
                         simp [bp0Opt, h0, hLt2, stepImpOptOffBv]; rfl⟩))
          · ftactic =>
            -- Unknown curve kind -> ERR_SYNTAX
            have hNe8 : (ents[giBv.toNat]'hGiLt).kind ≠ stepImpKCircle := by
              intro h; apply (by assumption : ¬ BitVec.setWidth 64 _ = 8#64)
              apply BitVec.eq_of_toNat_eq; rw [hGkNat]; exact congrArg id h
            have hNe9 : (ents[giBv.toNat]'hGiLt).kind ≠ stepImpKEllipse := by
              intro h; apply (by assumption : ¬ BitVec.setWidth 64 _ = 9#64)
              apply BitVec.eq_of_toNat_eq; rw [hGkNat]; exact congrArg id h
            have hNe10 : (ents[giBv.toNat]'hGiLt).kind ≠ stepImpKBSplineCurve := by
              intro h; apply (by assumption : ¬ BitVec.setWidth 64 _ = 10#64)
              apply BitVec.eq_of_toNat_eq; rw [hGkNat]; exact congrArg id h
            unfold stepImpParseEdgeGeomPure at hPost
            simp only [beq_eq_false_iff_ne.mpr hNeL, beq_eq_false_iff_ne.mpr hNe8,
              beq_eq_false_iff_ne.mpr hNe9, beq_eq_false_iff_ne.mpr hNe10,
              Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hPost
            exact hPost m1 (si_edge_to_r160 hm1)

#assert_std3 wp_call_stepimp_parse_edge_geom
#assert_std3 wp_call_stepimp_parse_edge_curve
#assert_std3 brep_stepimp_parse_edge_geom_wp

end LeanQbe.T.Examples.BRep.Proofs
