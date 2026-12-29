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
public import LeanQbe.T.Examples.BRep.Proofs.StepImportEdgeWp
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
# FrameCalc V2.10 Tier-1 WP Proof — `brep_stepimp_parse_edge_curve` (`StepImportEdgeCurveWp.lean`)

100% Tier-1 full functional WP proof (`<= std3`, `0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`)
for function `24` (`brep_stepimp_parse_edge_curve`, EXPORT 6) of `BRep/Src/StepImport.lean`.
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

/-! ## 1. `BrepStepImpEdge` 160-Byte Split / Init Helpers -/

private theorem si_ec_cell32_def (p : BitVec 64) (v : BitVec 32) :
    stepImpCell32 p v = cell (t := i32) p v := rfl

private theorem si_edge_split_v0v1 (p : BitVec 64) :
    region p 160 =
      (region (p + 16#64) 24 ⋆
       region (p + 40#64) 24 ⋆
       region p 4 ⋆ region (p + 4#64) 4 ⋆ region (p + 8#64) 4 ⋆ region (p + 12#64) 4 ⋆
       region (p + 64#64) 24 ⋆ region (p + 88#64) 24 ⋆ region (p + 112#64) 24 ⋆
       stepImpSlot64 (p + 136#64) ⋆ stepImpSlot64 (p + 144#64) ⋆
       region (p + 152#64) 4 ⋆ region (p + 156#64) 4) := by
  rw [region160_split_edge, region16_split_4u32, region72_split_ax2]
  have h1 : p + 64#64 + 24#64 = p + 88#64 := by bv_omega
  have h2 : p + 64#64 + 48#64 = p + 112#64 := by bv_omega
  rw [h1, h2]; sep_perm!

private theorem si_edge_rejoin_v0 {p : BitVec 64} {v0 : StepImpVec3Model} {R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (StepImpVec3At (p + 16#64) v0 ⋆
      (region (p + 40#64) 24 ⋆
       (region p 4 ⋆ region (p + 4#64) 4 ⋆ region (p + 8#64) 4 ⋆ region (p + 12#64) 4 ⋆
        region (p + 64#64) 24 ⋆ region (p + 88#64) 24 ⋆ region (p + 112#64) 24 ⋆
        stepImpSlot64 (p + 136#64) ⋆ stepImpSlot64 (p + 144#64) ⋆
        region (p + 152#64) 4 ⋆ region (p + 156#64) 4 ⋆ R))) m) :
    (region p 160 ⋆ R) m := by
  rw [si_edge_split_v0v1]
  have h1 := sep_mono (fun _ hv => vec3_to_region24 hv) h
  exact sep_cast (by sep_perm!) h1

private theorem si_edge_to_r160_ec {p : BitVec 64} {ed : StepImpEdgeModel} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (StepImpEdgeAt p ed ⋆ R) m) : (region p 160 ⋆ R) m :=
  sep_mono (fun _ he => edge_to_region160 he) h

private theorem si_edge_rest_to_cells {p : BitVec 64} {v0 v1 : StepImpVec3Model}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (StepImpVec3At (p + 40#64) v1 ⋆
      (StepImpVec3At (p + 16#64) v0 ⋆
       (region p 4 ⋆ region (p + 4#64) 4 ⋆ region (p + 8#64) 4 ⋆ region (p + 12#64) 4 ⋆
        region (p + 64#64) 24 ⋆ region (p + 88#64) 24 ⋆ region (p + 112#64) 24 ⋆
        stepImpSlot64 (p + 136#64) ⋆ stepImpSlot64 (p + 144#64) ⋆
        region (p + 152#64) 4 ⋆ region (p + 156#64) 4 ⋆ R))) m) :
    ∃ (u0 u1 u2 u3 u4 u5 : BitVec 32) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : BitVec 64),
      (cell (t := i32) p u0 ⋆ cell (t := i32) (p + 4#64) u1 ⋆
       cell (t := i32) (p + 8#64) u2 ⋆ cell (t := i32) (p + 12#64) u3 ⋆
       StepImpVec3At (p + 16#64) v0 ⋆ StepImpVec3At (p + 40#64) v1 ⋆
       cell64 (p + 64#64) w0 ⋆ cell64 (p + 72#64) w1 ⋆ cell64 (p + 80#64) w2 ⋆
       cell64 (p + 88#64) w3 ⋆ cell64 (p + 96#64) w4 ⋆ cell64 (p + 104#64) w5 ⋆
       cell64 (p + 112#64) w6 ⋆ cell64 (p + 120#64) w7 ⋆ cell64 (p + 128#64) w8 ⋆
       cell64 (p + 136#64) w9 ⋆ cell64 (p + 144#64) w10 ⋆
       cell (t := i32) (p + 152#64) u4 ⋆ cell (t := i32) (p + 156#64) u5 ⋆ R) m := by
  rw [region24_split, region24_split, region24_split] at h
  simp only [BitVec.add_assoc,
    show (64#64 + 8#64 : BitVec 64) = 72#64 from rfl,
    show (64#64 + 16#64 : BitVec 64) = 80#64 from rfl,
    show (88#64 + 8#64 : BitVec 64) = 96#64 from rfl,
    show (88#64 + 16#64 : BitVec 64) = 104#64 from rfl,
    show (112#64 + 8#64 : BitVec 64) = 120#64 from rfl,
    show (112#64 + 16#64 : BitVec 64) = 128#64 from rfl] at h
  have hFlat : (region p 4 ⋆ (region (p + 4#64) 4 ⋆ (region (p + 8#64) 4 ⋆ (region (p + 12#64) 4 ⋆
      (region (p + 152#64) 4 ⋆ (region (p + 156#64) 4 ⋆
      (stepImpSlot64 (p + 64#64) ⋆ (stepImpSlot64 (p + 72#64) ⋆ (stepImpSlot64 (p + 80#64) ⋆
       (stepImpSlot64 (p + 88#64) ⋆ (stepImpSlot64 (p + 96#64) ⋆ (stepImpSlot64 (p + 104#64) ⋆
        (stepImpSlot64 (p + 112#64) ⋆ (stepImpSlot64 (p + 120#64) ⋆ (stepImpSlot64 (p + 128#64) ⋆
         (stepImpSlot64 (p + 136#64) ⋆ (stepImpSlot64 (p + 144#64) ⋆
          (StepImpVec3At (p + 16#64) v0 ⋆ StepImpVec3At (p + 40#64) v1 ⋆ R)))))))))))))))))) m :=
    sep_cast (by sep_perm!) h
  obtain ⟨m0, r0, hu0, hd0, h0, hr0⟩ := sep_iff.mp hFlat
  obtain ⟨u0, hu0c⟩ := region_to_cell_bits (b := 4) h0
  obtain ⟨m1, r1, hu1, hd1, h1, hr1⟩ := sep_iff.mp hr0
  obtain ⟨u1, hu1c⟩ := region_to_cell_bits (b := 4) h1
  obtain ⟨m2, r2, hu2, hd2, h2, hr2⟩ := sep_iff.mp hr1
  obtain ⟨u2, hu2c⟩ := region_to_cell_bits (b := 4) h2
  obtain ⟨m3, r3, hu3, hd3, h3, hr3⟩ := sep_iff.mp hr2
  obtain ⟨u3, hu3c⟩ := region_to_cell_bits (b := 4) h3
  obtain ⟨m4, r4, hu4, hd4, h4, hr4⟩ := sep_iff.mp hr3
  obtain ⟨u4, hu4c⟩ := region_to_cell_bits (b := 4) h4
  obtain ⟨m5, r5, hu5, hd5, h5, hr5⟩ := sep_iff.mp hr4
  obtain ⟨u5, hu5c⟩ := region_to_cell_bits (b := 4) h5
  obtain ⟨m6, r6, hu6, hd6, ⟨w0, h6⟩, hr6⟩ := sep_iff.mp hr5
  obtain ⟨m7, r7, hu7, hd7, ⟨w1, h7⟩, hr7⟩ := sep_iff.mp hr6
  obtain ⟨m8, r8, hu8, hd8, ⟨w2, h8⟩, hr8⟩ := sep_iff.mp hr7
  obtain ⟨m9, r9, hu9, hd9, ⟨w3, h9⟩, hr9⟩ := sep_iff.mp hr8
  obtain ⟨m10, r10, hu10, hd10, ⟨w4, h10⟩, hr10⟩ := sep_iff.mp hr9
  obtain ⟨m11, r11, hu11, hd11, ⟨w5, h11⟩, hr11⟩ := sep_iff.mp hr10
  obtain ⟨m12, r12, hu12, hd12, ⟨w6, h12⟩, hr12⟩ := sep_iff.mp hr11
  obtain ⟨m13, r13, hu13, hd13, ⟨w7, h13⟩, hr13⟩ := sep_iff.mp hr12
  obtain ⟨m14, r14, hu14, hd14, ⟨w8, h14⟩, hr14⟩ := sep_iff.mp hr13
  obtain ⟨m15, r15, hu15, hd15, ⟨w9, h15⟩, hr15⟩ := sep_iff.mp hr14
  obtain ⟨m16, r16, hu16, hd16, ⟨w10, h16⟩, hr16⟩ := sep_iff.mp hr15
  have hRight : (cell (t := i32) p u0 ⋆ (cell (t := i32) (p + 4#64) u1 ⋆
      (cell (t := i32) (p + 8#64) u2 ⋆ (cell (t := i32) (p + 12#64) u3 ⋆
       (cell (t := i32) (p + 152#64) u4 ⋆ (cell (t := i32) (p + 156#64) u5 ⋆
        (cell64 (p + 64#64) w0 ⋆ (cell64 (p + 72#64) w1 ⋆ (cell64 (p + 80#64) w2 ⋆
         (cell64 (p + 88#64) w3 ⋆ (cell64 (p + 96#64) w4 ⋆ (cell64 (p + 104#64) w5 ⋆
          (cell64 (p + 112#64) w6 ⋆ (cell64 (p + 120#64) w7 ⋆ (cell64 (p + 128#64) w8 ⋆
           (cell64 (p + 136#64) w9 ⋆ (cell64 (p + 144#64) w10 ⋆
            (StepImpVec3At (p + 16#64) v0 ⋆ StepImpVec3At (p + 40#64) v1 ⋆ R)))))))))))))))))) m :=
    sep_iff.mpr ⟨m0, r0, hu0, hd0, hu0c,
      sep_iff.mpr ⟨m1, r1, hu1, hd1, hu1c,
        sep_iff.mpr ⟨m2, r2, hu2, hd2, hu2c,
          sep_iff.mpr ⟨m3, r3, hu3, hd3, hu3c,
            sep_iff.mpr ⟨m4, r4, hu4, hd4, hu4c,
              sep_iff.mpr ⟨m5, r5, hu5, hd5, hu5c,
                sep_iff.mpr ⟨m6, r6, hu6, hd6, h6,
                  sep_iff.mpr ⟨m7, r7, hu7, hd7, h7,
                    sep_iff.mpr ⟨m8, r8, hu8, hd8, h8,
                      sep_iff.mpr ⟨m9, r9, hu9, hd9, h9,
                        sep_iff.mpr ⟨m10, r10, hu10, hd10, h10,
                          sep_iff.mpr ⟨m11, r11, hu11, hd11, h11,
                            sep_iff.mpr ⟨m12, r12, hu12, hd12, h12,
                              sep_iff.mpr ⟨m13, r13, hu13, hd13, h13,
                                sep_iff.mpr ⟨m14, r14, hu14, hd14, h14,
                                  sep_iff.mpr ⟨m15, r15, hu15, hd15, h15,
                                    sep_iff.mpr ⟨m16, r16, hu16, hd16, h16, hr16⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact ⟨u0, u1, u2, u3, u4, u5, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10,
    sep_cast (by sep_perm!) hRight⟩

private theorem si_edge_eq_cells (p : BitVec 64) (ed : StepImpEdgeModel) :
    StepImpEdgeAt p ed =
      (cell (t := i32) p (BitVec.ofNat 32 ed.entityId) ⋆
       cell (t := i32) (p + 4#64) (BitVec.ofNat 32 ed.curveKind) ⋆
       cell (t := i32) (p + 8#64) (BitVec.ofNat 32 ed.sameSense) ⋆
       cell (t := i32) (p + 12#64) (BitVec.ofNat 32 ed.bsDeg) ⋆
       StepImpVec3At (p + 16#64) ed.v0 ⋆
       StepImpVec3At (p + 40#64) ed.v1 ⋆
       cell64 (p + 64#64) (BitVec.ofInt 64 ed.ax2.orig.xS6) ⋆
       cell64 (p + 72#64) (BitVec.ofInt 64 ed.ax2.orig.yS6) ⋆
       cell64 (p + 80#64) (BitVec.ofInt 64 ed.ax2.orig.zS6) ⋆
       cell64 (p + 88#64) (BitVec.ofInt 64 ed.ax2.ax.xS6) ⋆
       cell64 (p + 96#64) (BitVec.ofInt 64 ed.ax2.ax.yS6) ⋆
       cell64 (p + 104#64) (BitVec.ofInt 64 ed.ax2.ax.zS6) ⋆
       cell64 (p + 112#64) (BitVec.ofInt 64 ed.ax2.refDir.xS6) ⋆
       cell64 (p + 120#64) (BitVec.ofInt 64 ed.ax2.refDir.yS6) ⋆
       cell64 (p + 128#64) (BitVec.ofInt 64 ed.ax2.refDir.zS6) ⋆
       cell64 (p + 136#64) (BitVec.ofInt 64 ed.r1S6) ⋆
       cell64 (p + 144#64) (BitVec.ofInt 64 ed.r2S6) ⋆
       cell (t := i32) (p + 152#64) (BitVec.ofNat 32 ed.v0Id) ⋆
       cell (t := i32) (p + 156#64) (BitVec.ofNat 32 ed.v1Id)) := by
  have hAx : StepImpAx2At (p + 64#64) ed.ax2 =
      (cell64 (p + 64#64) (BitVec.ofInt 64 ed.ax2.orig.xS6) ⋆
       cell64 (p + 72#64) (BitVec.ofInt 64 ed.ax2.orig.yS6) ⋆
       cell64 (p + 80#64) (BitVec.ofInt 64 ed.ax2.orig.zS6) ⋆
       cell64 (p + 88#64) (BitVec.ofInt 64 ed.ax2.ax.xS6) ⋆
       cell64 (p + 96#64) (BitVec.ofInt 64 ed.ax2.ax.yS6) ⋆
       cell64 (p + 104#64) (BitVec.ofInt 64 ed.ax2.ax.zS6) ⋆
       cell64 (p + 112#64) (BitVec.ofInt 64 ed.ax2.refDir.xS6) ⋆
       cell64 (p + 120#64) (BitVec.ofInt 64 ed.ax2.refDir.yS6) ⋆
       cell64 (p + 128#64) (BitVec.ofInt 64 ed.ax2.refDir.zS6)) := by
    have hV0 : StepImpVec3At (p + 64#64) ed.ax2.orig =
        (cell64 (p + 64#64) (BitVec.ofInt 64 ed.ax2.orig.xS6) ⋆
         cell64 (p + 72#64) (BitVec.ofInt 64 ed.ax2.orig.yS6) ⋆
         cell64 (p + 80#64) (BitVec.ofInt 64 ed.ax2.orig.zS6)) := by
      funext m'; unfold StepImpVec3At; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
    have hV1 : StepImpVec3At (p + 64#64 + 24#64) ed.ax2.ax =
        (cell64 (p + 88#64) (BitVec.ofInt 64 ed.ax2.ax.xS6) ⋆
         cell64 (p + 96#64) (BitVec.ofInt 64 ed.ax2.ax.yS6) ⋆
         cell64 (p + 104#64) (BitVec.ofInt 64 ed.ax2.ax.zS6)) := by
      funext m'; unfold StepImpVec3At
      rw [BitVec.add_assoc, show (64#64 + 24#64 : BitVec 64) = 88#64 from rfl,
        BitVec.add_assoc, BitVec.add_assoc]; rfl
    have hV2 : StepImpVec3At (p + 64#64 + 48#64) ed.ax2.refDir =
        (cell64 (p + 112#64) (BitVec.ofInt 64 ed.ax2.refDir.xS6) ⋆
         cell64 (p + 120#64) (BitVec.ofInt 64 ed.ax2.refDir.yS6) ⋆
         cell64 (p + 128#64) (BitVec.ofInt 64 ed.ax2.refDir.zS6)) := by
      funext m'; unfold StepImpVec3At
      rw [BitVec.add_assoc, show (64#64 + 48#64 : BitVec 64) = 112#64 from rfl,
        BitVec.add_assoc, BitVec.add_assoc]; rfl
    have hA0 : StepImpAx2At (p + 64#64) ed.ax2 =
        (StepImpVec3At (p + 64#64) ed.ax2.orig ⋆
         StepImpVec3At (p + 64#64 + 24#64) ed.ax2.ax ⋆
         StepImpVec3At (p + 64#64 + 48#64) ed.ax2.refDir) := rfl
    rw [hA0, hV0, hV1, hV2]; sep_perm!
  have hE0 : StepImpEdgeAt p ed =
      (stepImpCell32 p (BitVec.ofNat 32 ed.entityId) ⋆
       stepImpCell32 (p + 4#64) (BitVec.ofNat 32 ed.curveKind) ⋆
       stepImpCell32 (p + 8#64) (BitVec.ofNat 32 ed.sameSense) ⋆
       stepImpCell32 (p + 12#64) (BitVec.ofNat 32 ed.bsDeg) ⋆
       StepImpVec3At (p + 16#64) ed.v0 ⋆
       StepImpVec3At (p + 40#64) ed.v1 ⋆
       StepImpAx2At (p + 64#64) ed.ax2 ⋆
       cell64 (p + 136#64) (BitVec.ofInt 64 ed.r1S6) ⋆
       cell64 (p + 144#64) (BitVec.ofInt 64 ed.r2S6) ⋆
       stepImpCell32 (p + 152#64) (BitVec.ofNat 32 ed.v0Id) ⋆
       stepImpCell32 (p + 156#64) (BitVec.ofNat 32 ed.v1Id)) := rfl
  rw [hE0, hAx]; simp only [si_ec_cell32_def]; sep_perm!

private theorem si_edge_geom_eq_oldk (raw : List UInt8) (ents : List StepImpEntModel)
    (gEnt : StepImpEntModel) (eid ss v0Id v1Id oldK : Nat) (v0 v1 : StepImpVec3Model) :
    stepImpParseEdgeGeomPure raw ents gEnt
      { entityId := eid, curveKind := oldK, sameSense := ss, bsDeg := 0,
        v0 := v0, v1 := v1, ax2 := stepImpZeroAx2, r1S6 := 0, r2S6 := 0,
        v0Id := v0Id, v1Id := v1Id } =
    stepImpParseEdgeGeomPure raw ents gEnt
      { entityId := eid, curveKind := 0, sameSense := ss, bsDeg := 0,
        v0 := v0, v1 := v1, ax2 := stepImpZeroAx2, r1S6 := 0, r2S6 := 0,
        v0Id := v0Id, v1Id := v1Id } := rfl

/-! ## 2. Modular Pure & WP Helpers (`wp_edge_curve_init`, `wp_edge_curve_geom_tail`,
  `wp_edge_curve_verts`) -/

private noncomputable def siEdgeCurveVertsPure (raw : List UInt8) (ents : List StepImpEntModel)
    (eid v0Id v1Id gId ss : Nat) : Option StepImpEdgeModel := do
  let v0I ← stepImpFindEntity ents v0Id
  let v1I ← stepImpFindEntity ents v1Id
  let v0E := ents.getD v0I default
  let v1E := ents.getD v1I default
  if v0E.kind != stepImpKVertexPoint || v1E.kind != stepImpKVertexPoint then none
  let (cp0Id, _) ← stepImpSkipOpenName raw v0E.payloadOff >>= stepImpParseRef raw
  let (cp1Id, _) ← stepImpSkipOpenName raw v1E.payloadOff >>= stepImpParseRef raw
  let cp0I ← stepImpFindEntity ents cp0Id
  let cp1I ← stepImpFindEntity ents cp1Id
  let cp0E := ents.getD cp0I default
  let cp1E := ents.getD cp1I default
  if cp0E.kind != stepImpKCartesianPoint || cp1E.kind != stepImpKCartesianPoint then none
  let v0 ← stepImpParsePoint3Pure raw cp0E.payloadOff
  let v1 ← stepImpParsePoint3Pure raw cp1E.payloadOff
  let gi0 ← stepImpFindEntity ents gId
  let gEnt0 := ents.getD gi0 default
  let gi ←
    if gEnt0.kind == stepImpKSurfaceCurve then do
      let (scId, _) ← stepImpSkipOpenName raw gEnt0.payloadOff >>= stepImpParseRef raw
      stepImpFindEntity ents scId
    else some gi0
  stepImpParseEdgeGeomPure raw ents (ents.getD gi default)
    { entityId := eid, curveKind := 0, sameSense := ss, bsDeg := 0,
      v0 := v0, v1 := v1, ax2 := stepImpZeroAx2, r1S6 := 0, r2S6 := 0,
      v0Id := v0Id, v1Id := v1Id }

private theorem si_parseEdgeCurvePure_eq {raw : List UInt8} {ents : List StepImpEntModel}
  {eid : Nat}
    (hMax : raw.length ≤ stepImpMaxLen) (hEntMax : ents.length ≤ stepImpMaxEnts) :
    stepImpParseEdgeCurvePure raw ents eid = (do
      let ei ← stepImpFindEntity ents eid
      let ent := ents.getD ei default
      if ent.kind != stepImpKEdgeCurve then none
      let p0 ← stepImpSkipOpenName raw ent.payloadOff
      let (v0Id, p1) ← stepImpParseRef raw p0
      let p2 ← stepImpSkipWs raw p1
      let p3 ← stepImpMatchChunk raw p2 44 1
      let (v1Id, p4) ← stepImpParseRef raw p3
      let p5 ← stepImpSkipWs raw p4
      let p6 ← stepImpMatchChunk raw p5 44 1
      let (gId, p7) ← stepImpParseRef raw p6
      let p8 ← stepImpSkipWs raw p7
      let p9 ← stepImpMatchChunk raw p8 44 1
      let (ss, p10) ← stepImpParseBool raw p9
      let p11 ← stepImpSkipWs raw p10
      let _ ← stepImpMatchChunk raw p11 41 1
      siEdgeCurveVertsPure raw ents eid v0Id v1Id gId ss) := by
  unfold stepImpParseEdgeCurvePure siEdgeCurveVertsPure
  simp only [show ¬ (raw.length > stepImpMaxLen) by omega,
    show ¬ (ents.length > stepImpMaxEnts) by omega, decide_false, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Helper executing the 16 field-init stores after `v0` and `v1` are parsed. -/
private theorem wp_edge_curve_init {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {outPtr eidBv biBv v0IdBv v1IdBv : BitVec 64} {v0 v1 : StepImpVec3Model}
    {ss v0Id v1Id : Nat} {R : Mem 64 → Prop} {m : Mem 64} {kCont : Expr Val Cont rs}
    (hSs : ((biBv >>> 1#64) &&& 1#64).toNat = ss)
    (hV0Id : v0IdBv.toNat = v0Id) (hV1Id : v1IdBv.toNat = v1Id)
    (hm : (StepImpVec3At (outPtr + 40#64) v1 ⋆
      (StepImpVec3At (outPtr + 16#64) v0 ⋆
       (region outPtr 4 ⋆ region (outPtr + 4#64) 4 ⋆ region (outPtr + 8#64) 4 ⋆
        region (outPtr + 12#64) 4 ⋆
        region (outPtr + 64#64) 24 ⋆ region (outPtr + 88#64) 24 ⋆ region (outPtr + 112#64) 24 ⋆
        stepImpSlot64 (outPtr + 136#64) ⋆ stepImpSlot64 (outPtr + 144#64) ⋆
        region (outPtr + 152#64) 4 ⋆ region (outPtr + 156#64) 4 ⋆ R))) m)
    (hk : ∀ (oldK : Nat) (m' : Mem 64),
      (StepImpEdgeAt outPtr
        { entityId := eidBv.toNat, curveKind := oldK, sameSense := ss, bsDeg := 0,
          v0 := v0, v1 := v1, ax2 := stepImpZeroAx2, r1S6 := 0, r2S6 := 0,
          v0Id := v0Id, v1Id := v1Id } ⋆ R) m' → wp Γ Q X kCont m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32) (Arg.var eidBv, ())) fun tEid =>
      Expr.store (t := i32) (Arg.var tEid.1) (Arg.var outPtr)
        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.lshr i64)
          (Arg.var biBv, Arg.imm 1, ())) fun b1 =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.and i64)
          (Arg.var b1.1, Arg.imm 1, ())) fun b2 =>
        Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32) (Arg.var b2.1, ())) fun tSs =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
          (Arg.var outPtr, Arg.imm 8, ())) fun p8 =>
        Expr.store (t := i32) (Arg.var tSs.1) (Arg.var p8.1)
          (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
            (Arg.var outPtr, Arg.imm 12, ())) fun p12 =>
          Expr.store (t := i32) (Arg.imm 0#32) (Arg.var p12.1)
            (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
              (Arg.var outPtr, Arg.imm 64, ())) fun p64 =>
            Expr.store (t := i64) (Arg.imm 0) (Arg.var p64.1)
              (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                (Arg.var outPtr, Arg.imm 72, ())) fun p72 =>
              Expr.store (t := i64) (Arg.imm 0) (Arg.var p72.1)
                (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                  (Arg.var outPtr, Arg.imm 80, ())) fun p80 =>
                Expr.store (t := i64) (Arg.imm 0) (Arg.var p80.1)
                  (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                    (Arg.var outPtr, Arg.imm 88, ())) fun p88 =>
                  Expr.store (t := i64) (Arg.imm 0) (Arg.var p88.1)
                    (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                      (Arg.var outPtr, Arg.imm 96, ())) fun p96 =>
                    Expr.store (t := i64) (Arg.imm 0) (Arg.var p96.1)
                      (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                        (Arg.var outPtr, Arg.imm 104, ())) fun p104 =>
                      Expr.store (t := i64) (Arg.imm 0) (Arg.var p104.1)
                        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                          (Arg.var outPtr, Arg.imm 112, ())) fun p112 =>
                        Expr.store (t := i64) (Arg.imm 0) (Arg.var p112.1)
                          (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                            (Arg.var outPtr, Arg.imm 120, ())) fun p120 =>
                          Expr.store (t := i64) (Arg.imm 0) (Arg.var p120.1)
                            (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                              (Arg.var outPtr, Arg.imm 128, ())) fun p128 =>
                            Expr.store (t := i64) (Arg.imm 0) (Arg.var p128.1)
                              (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                                (Arg.var outPtr, Arg.imm 136, ())) fun p136 =>
                              Expr.store (t := i64) (Arg.imm 0) (Arg.var p136.1)
                                (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                                  (Arg.var outPtr, Arg.imm 144, ())) fun p144 =>
                                Expr.store (t := i64) (Arg.imm 0) (Arg.var p144.1)
                                  (Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32)
                                    (Arg.var v0IdBv, ())) fun tV0 =>
                                  Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                                    (Arg.var outPtr, Arg.imm 152, ())) fun p152 =>
                                  Expr.store (t := i32) (Arg.var tV0.1) (Arg.var p152.1)
                                    (Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32)
                                      (Arg.var v1IdBv, ())) fun tV1 =>
                                    Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                                      (Arg.var outPtr, Arg.imm 156, ())) fun p156 =>
                                    Expr.store (t := i32) (Arg.var tV1.1) (Arg.var p156.1)
                                      kCont)))))))))))))))) m := by
  rcases si_edge_rest_to_cells hm with
    ⟨u0, u1, u2, u3, u4, u5, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, hmC⟩
  clear hm
  sym => fsteps_nogrp; ftactic =>
  rename_i mS hmS
  apply hk u1.toNat mS
  rw [si_edge_eq_cells]
  have hTrEid : BitVec.setWidth 32 eidBv = BitVec.ofNat 32 eidBv.toNat := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hTrSs : BitVec.setWidth 32 ((biBv >>> (1 : Nat)) &&& 1#64) = BitVec.ofNat 32 ss := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, show (biBv >>> (1 : Nat)) = (biBv >>> 1#64) from rfl, hSs,
      BitVec.toNat_ofNat]
  have hTrV0 : BitVec.setWidth 32 v0IdBv = BitVec.ofNat 32 v0Id := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hV0Id, BitVec.toNat_ofNat]
  have hTrV1 : BitVec.setWidth 32 v1IdBv = BitVec.ofNat 32 v1Id := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hV1Id, BitVec.toNat_ofNat]
  have hU1 : BitVec.ofNat 32 u1.toNat = u1 := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hTrEid, hTrSs, hTrV0, hTrV1] at hmS
  rw [hU1]
  unfold stepImpZeroAx2; dsimp only
  simp only [show BitVec.ofInt 64 0 = 0#64 from rfl]
  exact sep_cast (by sep_perm!) hmS

/-- Helper resolving `gi = find_entity(gId)` + optional `SURFACE_CURVE` unwrap +
  `parse_edge_geom`. -/
private theorem wp_edge_curve_geom_tail {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {idxPtr bufPtr entsPtr outPtr rfGBv : BitVec 64}
    {raw : List UInt8} {ents : List StepImpEntModel}
    {eid ss v0Id v1Id oldK gId : Nat} {v0 v1 : StepImpVec3Model}
    {R : Mem 64 → Prop} {m : Mem 64}
    {h1 h2 h3 h4 : Ty.bool = i64.mask}
    (hFind : Γ.Has "brep_stepimp_find_entity" brepStepimpFindEntitySpec)
    (hSkipName : Γ.Has "brep_stepimp_skip_open_name" brepStepimpSkipOpenNameSpec)
    (hParseRef : Γ.Has "brep_stepimp_parse_ref" brepStepimpParseRefSpec)
    (hGeom : Γ.Has "brep_stepimp_parse_edge_geom" brepStepimpParseEdgeGeomSpec)
    (hOutNe : outPtr ≠ 0#64) (hOutWrap : outPtr.toNat + 160 < 2 ^ 64)
    (hGLo : (rfGBv &&& 0xFFFFFFFF#64).toNat = gId)
    (hm : (StepImpEdgeAt outPtr
      { entityId := eid, curveKind := oldK, sameSense := ss, bsDeg := 0,
        v0 := v0, v1 := v1, ax2 := stepImpZeroAx2, r1S6 := 0, r2S6 := 0,
        v0Id := v0Id, v1Id := v1Id } ⋆ R) m)
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR)
    (hPost : match (do
        let gi0 ← stepImpFindEntity ents gId
        let gEnt0 := ents.getD gi0 default
        let gi ←
          if gEnt0.kind == stepImpKSurfaceCurve then do
            let (scId, _) ← stepImpSkipOpenName raw gEnt0.payloadOff >>= stepImpParseRef raw
            stepImpFindEntity ents scId
          else some gi0
        stepImpParseEdgeGeomPure raw ents (ents.getD gi default)
          { entityId := eid, curveKind := 0, sameSense := ss, bsDeg := 0,
            v0 := v0, v1 := v1, ax2 := stepImpZeroAx2, r1S6 := 0, r2S6 := 0,
            v0Id := v0Id, v1Id := v1Id }) with
      | none => ∀ m', (region outPtr 160 ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m'
      | some ed => ∀ m', (StepImpEdgeAt outPtr ed ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpOkRc, ()) m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.and i64)
        (Arg.var rfGBv, Arg.imm 0xFFFFFFFF#64, ())) fun gIdV =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_find_entity"
        (Arg.var entsPtr, Arg.var (BitVec.ofNat 64 ents.length), Arg.var gIdV.1, ()) fun gi0 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h1)
        (Arg.var gi0.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun c1 =>
      Expr.jnz (Arg.var c1.1) (Expr.ret (Arg.imm 6, ()))
        (Expr.group (sig := [[i64]])
          (fun _ => Blocks.cons (fun gi =>
            Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_parse_edge_geom"
              (Arg.var idxPtr, Arg.var gi.1, Arg.var outPtr, ()) fun rc =>
            Expr.ret (Arg.var rc.1, ())) Blocks.nil)
          fun Js =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
            (Arg.var gi0.1, Arg.imm 16, ())) fun gm =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
            (Arg.var entsPtr, Arg.var gm.1, ())) fun ge =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
            (Arg.var ge.1, Arg.imm 4, ())) fun gk =>
          Expr.load (t := i32) (Arg.var gk.1) fun gkLd =>
          Expr.let_ (Op.mk (sig := [i32, i32]) (OpCode.cmp CmpOp.eq i32 Ty.bool h2)
            (Arg.var gkLd, Arg.imm 11, ())) fun cSc =>
          Expr.jnz (Arg.var cSc.1)
            (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
              (Arg.var gi0.1, Arg.imm 16, ())) fun gm2 =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
              (Arg.var entsPtr, Arg.var gm2.1, ())) fun ge2 =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
              (Arg.var ge2.1, Arg.imm 8, ())) fun gpo =>
            Expr.load (t := i32) (Arg.var gpo.1) fun gpoLd =>
            Expr.let_ (Op.mk (sig := [i32]) (OpCode.zext 32 64) (Arg.var gpoLd, ())) fun gpo64 =>
            Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_open_name"
              (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var gpo64.1, ()) fun sc0 =>
            Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_parse_ref"
              (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var sc0.1, ()) fun scRf =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h3)
              (Arg.var scRf.1, Arg.imm 0, ())) fun c3 =>
            Expr.jnz (Arg.var c3.1) (Expr.ret (Arg.imm 6, ()))
              (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.and i64)
                (Arg.var scRf.1, Arg.imm 0xFFFFFFFF#64, ())) fun scId =>
              Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_find_entity"
                (Arg.var entsPtr, Arg.var (BitVec.ofNat 64 ents.length), Arg.var scId.1,
                  ()) fun gi1 =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h4)
                (Arg.var gi1.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun c4 =>
              Expr.jnz (Arg.var c4.1) (Expr.ret (Arg.imm 6, ()))
                (Expr.jump Js.1 (Arg.var gi1.1, ()))))
            (Expr.jump Js.1 (Arg.var gi0.1, ())))) m := by
  have hP := stepImpIdxRo_props hm hRo
  rcases hP with ⟨_, _, _, hMax, hEntMax, _, _, _, _, hBufM, hEntsM, hSl⟩
  have hLt64 := si_maxLen_lt; have hEntLt64 := si_maxEnts_lt
  have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := si_bv64_ofNat_toNat (by omega)
  have hNEq : (BitVec.ofNat 64 ents.length).toNat = ents.length := si_bv64_ofNat_toNat (by omega)
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_stepimp_find_entity hFind hNEq hEntsM
  dsimp only [Arg.val]; rw [hGLo]
  cases hGi0 : stepImpFindEntity ents gId with
  | none =>
    simp only [stepImpOptOffBv, stepImpErr]
    sym => fsteps_nogrp; ftactic =>
    simp only [hGi0, bind, Option.bind] at hPost
    exact hPost m (si_edge_to_r160_ec hm)
  | some gi0 =>
    simp only [stepImpOptOffBv]
    have hGi0Lt := si_findEntity_lt hGi0
    have hGi0Ne := si_bv64_ofNat_ne_err (Nat.le_of_lt hGi0Lt)
      (by unfold stepImpMaxEnts stepImpMaxLen at *; omega)
    have hGi0Nat := si_bv64_ofNat_toNat (n := gi0)
      (by unfold stepImpMaxEnts at hEntMax; omega)
    have hGi0Fld := si_ent_load_field hEntsM hGi0Lt
    have hGi0Info := hEntsM.2 gi0 hGi0Lt
    have hGi0Sl := hSl gi0 hGi0Lt
    let giOpt : Option Nat :=
      if (ents[gi0]'hGi0Lt).kind == stepImpKSurfaceCurve then do
        let (scId, _) ← stepImpSkipOpenName raw (ents[gi0]'hGi0Lt).payloadOff >>=
          stepImpParseRef raw
        stepImpFindEntity ents scId
      else some gi0
    have hAtGi : (do
        let gi0 ← stepImpFindEntity ents gId
        let gEnt0 := ents.getD gi0 default
        let gi ←
          if gEnt0.kind == stepImpKSurfaceCurve then do
            let (scId, _) ← stepImpSkipOpenName raw gEnt0.payloadOff >>= stepImpParseRef raw
            stepImpFindEntity ents scId
          else some gi0
        stepImpParseEdgeGeomPure raw ents (ents.getD gi default)
          { entityId := eid, curveKind := 0, sameSense := ss, bsDeg := 0,
            v0 := v0, v1 := v1, ax2 := stepImpZeroAx2, r1S6 := 0, r2S6 := 0,
            v0Id := v0Id, v1Id := v1Id }) =
        (giOpt >>= fun gi => stepImpParseEdgeGeomPure raw ents (ents.getD gi default)
          { entityId := eid, curveKind := 0, sameSense := ss, bsDeg := 0,
            v0 := v0, v1 := v1, ax2 := stepImpZeroAx2, r1S6 := 0, r2S6 := 0,
            v0Id := v0Id, v1Id := v1Id }) := by
      simp only [hGi0, giOpt, bind, Option.bind, si_ent_getD hGi0Lt]
      by_cases hSc : (ents[gi0]'hGi0Lt).kind == stepImpKSurfaceCurve
      · simp only [hSc, ↓reduceIte]
        cases stepImpSkipOpenName raw (ents[gi0]'hGi0Lt).payloadOff with
        | none => rfl
        | some p =>
          dsimp only
          cases stepImpParseRef raw p with
          | none => rfl
          | some pr => rfl
      · simp only [hSc, Bool.false_eq_true, ↓reduceIte, si_ent_getD hGi0Lt]
    rw [hAtGi] at hPost
    sym => fsteps_nogrp; ftactic =>
    apply wp_join_group (ts := [i64])
      (P := fun (giBv, ()) mG => mG = m ∧ giBv.toNat < ents.length ∧ giOpt = some giBv.toNat)
    · rintro _ ⟨giBv, ⟨⟩⟩ mG ⟨hmG, hGiLt, hGiEq⟩
      rw [hmG]
      apply wp_call_stepimp_parse_edge_geom hGeom hGiLt hOutNe hOutWrap rfl rfl rfl rfl hm hRo
      · intro hGN mF hmF
        rw [si_edge_geom_eq_oldk] at hGN
        sym => fsteps_nogrp; ftactic =>
        simp only [hGiEq, bind, Option.bind, hGN] at hPost
        exact hPost mF hmF
      · intro edF hGS mF hmF
        rw [si_edge_geom_eq_oldk] at hGS
        sym => fsteps_nogrp; ftactic =>
        simp only [hGiEq, bind, Option.bind, hGS] at hPost
        exact hPost mF hmF
    · intro Jg hJg
      sym => fsteps_nogrp; ftactic =>
      refine ⟨BitVec.ofNat 32 (ents[gi0]'hGi0Lt).kind, hGi0Fld.2.1, ?_⟩
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hIsSc : (ents[gi0]'hGi0Lt).kind = stepImpKSurfaceCurve := by
            have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 32 _ = 11)
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hGi0Info.2.1] at h; exact h
          refine ⟨BitVec.ofNat 32 (ents[gi0]'hGi0Lt).payloadOff, hGi0Fld.2.2.1, ?_⟩
          have hScOffNat : (BitVec.setWidth 64
              (BitVec.ofNat 32 (ents[gi0]'hGi0Lt).payloadOff)).toNat =
              (ents[gi0]'hGi0Lt).payloadOff := by
            rw [si_bv32_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hGi0Info.2.2.1]
          have hScOffNe := si_bv64_ne_err (by rw [hScOffNat]; omega) hMax
          sym => fsteps_nogrp; ftactic =>
          apply wp_call_stepimp_skip_open_name hSkipName hLenEq hBufM
            (Or.inr (by rw [hScOffNat]; omega))
          dsimp only [Arg.val]; simp only [hScOffNe, ↓reduceIte]; rw [hScOffNat]
          cases hSc0 : stepImpSkipOpenName raw (ents[gi0]'hGi0Lt).payloadOff with
          | none =>
            simp only [stepImpOptOffBv]
            apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufM (Or.inl rfl)
            dsimp only [Arg.val]; simp only [↓reduceIte]
            sym => fsteps_nogrp; ftactic =>
            have hGiN : giOpt = none := by simp [giOpt, hIsSc, hSc0]
            rw [hGiN] at hPost; exact hPost m (si_edge_to_r160_ec hm)
          | some sc0 =>
            simp only [stepImpOptOffBv]
            have hSc0b := si_skipOpenName_bounds (by omega) hSc0
            have hSc0ne := si_bv64_ofNat_ne_err hSc0b.2 hMax
            have hSc0nat := si_bv64_ofNat_toNat (n := sc0) (by omega)
            apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufM
              (posBv := BitVec.ofNat 64 sc0) (Or.inr (by rw [hSc0nat]; exact hSc0b.2))
            dsimp only [Arg.val]; simp only [hSc0ne, ↓reduceIte]; rw [hSc0nat]
            cases hScRf : stepImpParseRef raw sc0 with
            | none =>
              simp only [stepImpOptRefBv]
              sym => fsteps_nogrp; ftactic =>
              have hGiN : giOpt = none := by simp [giOpt, hIsSc, hSc0, hScRf]
              rw [hGiN] at hPost; exact hPost m (si_edge_to_r160_ec hm)
            | some prSc =>
              rcases prSc with ⟨scId, scEn⟩
              simp only [stepImpOptRefBv]
              have hScb := si_parseRef_bounds hSc0b.2 hScRf
              have hScNe := si_optRef_ne_zero (en := scEn) hScb.1 hScb.2.1
              have hScLo := si_bv64_pack32_lo (en := scEn) hScb.2.1
              sym => fsteps_nogrp; ftactic =>
              apply wp_call_stepimp_find_entity hFind hNEq hEntsM
              dsimp only [Arg.val]; rw [hScLo]
              cases hGi1 : stepImpFindEntity ents scId with
              | none =>
                simp only [stepImpOptOffBv, stepImpErr]
                sym => fsteps_nogrp; ftactic =>
                have hGiN : giOpt = none := by simp [giOpt, hIsSc, hSc0, hScRf, hGi1]
                rw [hGiN] at hPost; exact hPost m (si_edge_to_r160_ec hm)
              | some gi1 =>
                simp only [stepImpOptOffBv]
                have hGi1Lt := si_findEntity_lt hGi1
                have hGi1Ne := si_bv64_ofNat_ne_err (Nat.le_of_lt hGi1Lt)
                  (by unfold stepImpMaxEnts stepImpMaxLen at *; omega)
                have hGi1Nat := si_bv64_ofNat_toNat (n := gi1)
                  (by unfold stepImpMaxEnts at hEntMax; omega)
                sym => fsteps_nogrp; ftactic =>
                exact ⟨rfl, by rw [hGi1Nat]; exact hGi1Lt,
                  by rw [hGi1Nat]; simp [giOpt, hIsSc, hSc0, hScRf, hGi1]⟩
        · ftactic =>
          have hNeSc : (ents[gi0]'hGi0Lt).kind ≠ stepImpKSurfaceCurve := by
            intro h; apply (by assumption : ¬ BitVec.ofNat 32 _ = 11); rw [h]; rfl
          exact ⟨rfl, by rw [hGi0Nat]; exact hGi0Lt,
            by rw [hGi0Nat]; simp [giOpt, hNeSc]⟩

private abbrev siEdgeCurveTailExpr (idxPtr bufPtr entsPtr outPtr eidBv rfGBv biBv v0IdV v1IdV :
    BitVec 64) (rawLen entsLen : Nat) (h13 h14 h15 h16 : Ty.bool =
      i64.mask) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32) (Arg.var eidBv, ())) fun tEid =>
  Expr.store (t := i32) (Arg.var tEid.1) (Arg.var outPtr)
    (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.lshr i64)
      (Arg.var biBv, Arg.imm 1, ())) fun b1 =>
    Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.and i64)
      (Arg.var b1.1, Arg.imm 1, ())) fun b2 =>
    Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32) (Arg.var b2.1, ())) fun tSs =>
    Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
      (Arg.var outPtr, Arg.imm 8, ())) fun p8 =>
    Expr.store (t := i32) (Arg.var tSs.1) (Arg.var p8.1)
      (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
        (Arg.var outPtr, Arg.imm 12, ())) fun p12 =>
      Expr.store (t := i32) (Arg.imm 0#32) (Arg.var p12.1)
        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
          (Arg.var outPtr, Arg.imm 64, ())) fun p64 =>
        Expr.store (t := i64) (Arg.imm 0) (Arg.var p64.1)
          (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
            (Arg.var outPtr, Arg.imm 72, ())) fun p72 =>
          Expr.store (t := i64) (Arg.imm 0) (Arg.var p72.1)
            (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
              (Arg.var outPtr, Arg.imm 80, ())) fun p80 =>
            Expr.store (t := i64) (Arg.imm 0) (Arg.var p80.1)
              (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                (Arg.var outPtr, Arg.imm 88, ())) fun p88 =>
              Expr.store (t := i64) (Arg.imm 0) (Arg.var p88.1)
                (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                  (Arg.var outPtr, Arg.imm 96, ())) fun p96 =>
                Expr.store (t := i64) (Arg.imm 0) (Arg.var p96.1)
                  (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                    (Arg.var outPtr, Arg.imm 104, ())) fun p104 =>
                  Expr.store (t := i64) (Arg.imm 0) (Arg.var p104.1)
                    (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                      (Arg.var outPtr, Arg.imm 112, ())) fun p112 =>
                    Expr.store (t := i64) (Arg.imm 0) (Arg.var p112.1)
                      (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                        (Arg.var outPtr, Arg.imm 120, ())) fun p120 =>
                      Expr.store (t := i64) (Arg.imm 0) (Arg.var p120.1)
                        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                          (Arg.var outPtr, Arg.imm 128, ())) fun p128 =>
                        Expr.store (t := i64) (Arg.imm 0) (Arg.var p128.1)
                          (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                            (Arg.var outPtr, Arg.imm 136, ())) fun p136 =>
                          Expr.store (t := i64) (Arg.imm 0) (Arg.var p136.1)
                            (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                              (Arg.var outPtr, Arg.imm 144, ())) fun p144 =>
                            Expr.store (t := i64) (Arg.imm 0) (Arg.var p144.1)
                              (Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32)
                                (Arg.var v0IdV, ())) fun tV0 =>
                              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                                (Arg.var outPtr, Arg.imm 152, ())) fun p152 =>
                              Expr.store (t := i32) (Arg.var tV0.1) (Arg.var p152.1)
                                (Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32)
                                  (Arg.var v1IdV, ())) fun tV1 =>
                                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                                  (Arg.var outPtr, Arg.imm 156, ())) fun p156 =>
                                Expr.store (t := i32) (Arg.var tV1.1) (Arg.var p156.1)
                                  (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.and i64)
                                    (Arg.var rfGBv, Arg.imm 0xFFFFFFFF#64, ())) fun gIdV =>
                                  Expr.call (as := [i64, i64, i64]) (bs := [i64])
                                    "brep_stepimp_find_entity"
                                    (Arg.var entsPtr, Arg.var (BitVec.ofNat 64 entsLen),
                                     Arg.var gIdV.1, ()) fun gi0 =>
                                  Expr.let_ (Op.mk (sig := [i64, i64])
                                    (OpCode.cmp CmpOp.eq i64 Ty.bool h13)
                                    (Arg.var gi0.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun cg =>
                                  Expr.jnz (Arg.var cg.1) (Expr.ret (Arg.imm 6, ()))
                                    (Expr.group (sig := [[i64]])
                                      (fun _ => Blocks.cons (fun gi =>
                                        Expr.call (as := [i64, i64, i64]) (bs := [i64])
                                          "brep_stepimp_parse_edge_geom"
                                          (Arg.var idxPtr, Arg.var gi.1, Arg.var outPtr,
                                            ()) fun rc =>
                                        Expr.ret (Arg.var rc.1, ())) Blocks.nil)
                                      fun Js =>
                                      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
                                        (Arg.var gi0.1, Arg.imm 16, ())) fun gm =>
                                      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                                        (Arg.var entsPtr, Arg.var gm.1, ())) fun ge =>
                                      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                                        (Arg.var ge.1, Arg.imm 4, ())) fun gk =>
                                      Expr.load (t := i32) (Arg.var gk.1) fun gkLd =>
                                      Expr.let_ (Op.mk (sig := [i32, i32])
                                        (OpCode.cmp CmpOp.eq i32 Ty.bool h14)
                                        (Arg.var gkLd, Arg.imm 11, ())) fun cSc =>
                                      Expr.jnz (Arg.var cSc.1)
                                        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
                                          (Arg.var gi0.1, Arg.imm 16, ())) fun gm2 =>
                                        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                                          (Arg.var entsPtr, Arg.var gm2.1, ())) fun ge2 =>
                                        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                                          (Arg.var ge2.1, Arg.imm 8, ())) fun gpo =>
                                        Expr.load (t := i32) (Arg.var gpo.1) fun gpoLd =>
                                        Expr.let_ (Op.mk (sig := [i32]) (OpCode.zext 32 64)
                                          (Arg.var gpoLd, ())) fun gpo64 =>
                                        Expr.call (as := [i64, i64, i64]) (bs := [i64])
                                          "brep_stepimp_skip_open_name"
                                          (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 rawLen),
                                           Arg.var gpo64.1, ()) fun sc0 =>
                                        Expr.call (as := [i64, i64, i64]) (bs := [i64])
                                          "brep_stepimp_parse_ref"
                                          (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 rawLen),
                                           Arg.var sc0.1, ()) fun scRf =>
                                        Expr.let_ (Op.mk (sig := [i64, i64])
                                          (OpCode.cmp CmpOp.eq i64 Ty.bool h15)
                                          (Arg.var scRf.1, Arg.imm 0, ())) fun cs3 =>
                                        Expr.jnz (Arg.var cs3.1) (Expr.ret (Arg.imm 6, ()))
                                          (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.and i64)
                                            (Arg.var scRf.1, Arg.imm 0xFFFFFFFF#64, ())) fun scId =>
                                          Expr.call (as := [i64, i64, i64]) (bs := [i64])
                                            "brep_stepimp_find_entity"
                                            (Arg.var entsPtr, Arg.var (BitVec.ofNat 64 entsLen),
                                             Arg.var scId.1, ()) fun gi1 =>
                                          Expr.let_ (Op.mk (sig := [i64, i64])
                                            (OpCode.cmp CmpOp.eq i64 Ty.bool h16)
                                            (Arg.var gi1.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64,
                                              ())) fun cs4 =>
                                          Expr.jnz (Arg.var cs4.1) (Expr.ret (Arg.imm 6, ()))
                                            (Expr.jump Js.1 (Arg.var gi1.1, ()))))
                                        (Expr.jump Js.1 (Arg.var gi0.1, ())))))))))))))))))))

private abbrev siEdgeCurveVertsExpr (idxPtr bufPtr entsPtr outPtr eidBv rfV0Bv rfV1Bv rfGBv biBv :
    BitVec 64) (rawLen entsLen : Nat)
    (h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 : Ty.bool = i64.mask) :
    Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.and i64)
    (Arg.var rfV0Bv, Arg.imm 0xFFFFFFFF#64, ())) fun v0IdV =>
  Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.and i64)
    (Arg.var rfV1Bv, Arg.imm 0xFFFFFFFF#64, ())) fun v1IdV =>
  Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_find_entity"
    (Arg.var entsPtr, Arg.var (BitVec.ofNat 64 entsLen), Arg.var v0IdV.1, ()) fun v0I =>
  Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_find_entity"
    (Arg.var entsPtr, Arg.var (BitVec.ofNat 64 entsLen), Arg.var v1IdV.1, ()) fun v1I =>
  Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h1)
    (Arg.var v0I.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun c1 =>
  Expr.jnz (Arg.var c1.1) (Expr.ret (Arg.imm 6, ()))
    (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h2)
      (Arg.var v1I.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun c2 =>
    Expr.jnz (Arg.var c2.1) (Expr.ret (Arg.imm 6, ()))
      (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
        (Arg.var v0I.1, Arg.imm 16, ())) fun m0 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
        (Arg.var entsPtr, Arg.var m0.1, ())) fun e0 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
        (Arg.var e0.1, Arg.imm 4, ())) fun k0 =>
      Expr.load (t := i32) (Arg.var k0.1) fun k0Ld =>
      Expr.let_ (Op.mk (sig := [i32, i32]) (OpCode.cmp CmpOp.ne i32 Ty.bool h3)
        (Arg.var k0Ld, Arg.imm 6, ())) fun c3 =>
      Expr.jnz (Arg.var c3.1) (Expr.ret (Arg.imm 6, ()))
        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
          (Arg.var v1I.1, Arg.imm 16, ())) fun m1 =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
          (Arg.var entsPtr, Arg.var m1.1, ())) fun e1 =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
          (Arg.var e1.1, Arg.imm 4, ())) fun k1 =>
        Expr.load (t := i32) (Arg.var k1.1) fun k1Ld =>
        Expr.let_ (Op.mk (sig := [i32, i32]) (OpCode.cmp CmpOp.ne i32 Ty.bool h4)
          (Arg.var k1Ld, Arg.imm 6, ())) fun c4 =>
        Expr.jnz (Arg.var c4.1) (Expr.ret (Arg.imm 6, ()))
          (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
            (Arg.var v0I.1, Arg.imm 16, ())) fun m0b =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
            (Arg.var entsPtr, Arg.var m0b.1, ())) fun e0b =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
            (Arg.var e0b.1, Arg.imm 8, ())) fun po0 =>
          Expr.load (t := i32) (Arg.var po0.1) fun po0Ld =>
          Expr.let_ (Op.mk (sig := [i32]) (OpCode.zext 32 64) (Arg.var po0Ld, ())) fun po064 =>
          Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_open_name"
            (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 rawLen), Arg.var po064.1, ()) fun s0 =>
          Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_parse_ref"
            (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 rawLen), Arg.var s0.1, ()) fun cp0Rf =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
            (Arg.var v1I.1, Arg.imm 16, ())) fun m1b =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
            (Arg.var entsPtr, Arg.var m1b.1, ())) fun e1b =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
            (Arg.var e1b.1, Arg.imm 8, ())) fun po1 =>
          Expr.load (t := i32) (Arg.var po1.1) fun po1Ld =>
          Expr.let_ (Op.mk (sig := [i32]) (OpCode.zext 32 64) (Arg.var po1Ld, ())) fun po164 =>
          Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_open_name"
            (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 rawLen), Arg.var po164.1, ()) fun s1 =>
          Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_parse_ref"
            (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 rawLen), Arg.var s1.1, ()) fun cp1Rf =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h5)
            (Arg.var cp0Rf.1, Arg.imm 0, ())) fun c5 =>
          Expr.jnz (Arg.var c5.1) (Expr.ret (Arg.imm 6, ()))
            (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h6)
              (Arg.var cp1Rf.1, Arg.imm 0, ())) fun c6 =>
            Expr.jnz (Arg.var c6.1) (Expr.ret (Arg.imm 6, ()))
              (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.and i64)
                (Arg.var cp0Rf.1, Arg.imm 0xFFFFFFFF#64, ())) fun cp0Id =>
              Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_find_entity"
                (Arg.var entsPtr, Arg.var (BitVec.ofNat 64 entsLen), Arg.var cp0Id.1,
                  ()) fun cp0I =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.and i64)
                (Arg.var cp1Rf.1, Arg.imm 0xFFFFFFFF#64, ())) fun cp1Id =>
              Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_find_entity"
                (Arg.var entsPtr, Arg.var (BitVec.ofNat 64 entsLen), Arg.var cp1Id.1,
                  ()) fun cp1I =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h7)
                (Arg.var cp0I.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun c7 =>
              Expr.jnz (Arg.var c7.1) (Expr.ret (Arg.imm 6, ()))
                (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h8)
                  (Arg.var cp1I.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun c8 =>
                Expr.jnz (Arg.var c8.1) (Expr.ret (Arg.imm 6, ()))
                  (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
                    (Arg.var cp0I.1, Arg.imm 16, ())) fun cm0 =>
                  Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                    (Arg.var entsPtr, Arg.var cm0.1, ())) fun ce0 =>
                  Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                    (Arg.var ce0.1, Arg.imm 4, ())) fun ck0 =>
                  Expr.load (t := i32) (Arg.var ck0.1) fun ck0Ld =>
                  Expr.let_ (Op.mk (sig := [i32, i32]) (OpCode.cmp CmpOp.ne i32 Ty.bool h9)
                    (Arg.var ck0Ld, Arg.imm 2, ())) fun c9 =>
                  Expr.jnz (Arg.var c9.1) (Expr.ret (Arg.imm 6, ()))
                    (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
                      (Arg.var cp1I.1, Arg.imm 16, ())) fun cm1 =>
                    Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                      (Arg.var entsPtr, Arg.var cm1.1, ())) fun ce1 =>
                    Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                      (Arg.var ce1.1, Arg.imm 4, ())) fun ck1 =>
                    Expr.load (t := i32) (Arg.var ck1.1) fun ck1Ld =>
                    Expr.let_ (Op.mk (sig := [i32, i32]) (OpCode.cmp CmpOp.ne i32 Ty.bool h10)
                      (Arg.var ck1Ld, Arg.imm 2, ())) fun c10 =>
                    Expr.jnz (Arg.var c10.1) (Expr.ret (Arg.imm 6, ()))
                      (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
                        (Arg.var cp0I.1, Arg.imm 16, ())) fun cm0b =>
                      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                        (Arg.var entsPtr, Arg.var cm0b.1, ())) fun ce0b =>
                      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                        (Arg.var ce0b.1, Arg.imm 8, ())) fun cpo0 =>
                      Expr.load (t := i32) (Arg.var cpo0.1) fun cpo0Ld =>
                      Expr.let_ (Op.mk (sig := [i32]) (OpCode.zext 32 64) (Arg.var cpo0Ld,
                        ())) fun cpo064 =>
                      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                        (Arg.var outPtr, Arg.imm 16, ())) fun pv0 =>
                      Expr.call (as := [i64, i64, i64, i64]) (bs :=
                        [i64]) "brep_stepimp_parse_point3"
                        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 rawLen), Arg.var cpo064.1,
                         Arg.var pv0.1, ()) fun rc0 =>
                      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.ne i64 Ty.bool h11)
                        (Arg.var rc0.1, Arg.imm 1, ())) fun c11 =>
                      Expr.jnz (Arg.var c11.1) (Expr.ret (Arg.imm 6, ()))
                        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
                          (Arg.var cp1I.1, Arg.imm 16, ())) fun cm1b =>
                        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                          (Arg.var entsPtr, Arg.var cm1b.1, ())) fun ce1b =>
                        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                          (Arg.var ce1b.1, Arg.imm 8, ())) fun cpo1 =>
                        Expr.load (t := i32) (Arg.var cpo1.1) fun cpo1Ld =>
                        Expr.let_ (Op.mk (sig := [i32]) (OpCode.zext 32 64) (Arg.var cpo1Ld,
                          ())) fun cpo164 =>
                        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                          (Arg.var outPtr, Arg.imm 40, ())) fun pv1 =>
                        Expr.call (as := [i64, i64, i64, i64]) (bs :=
                          [i64]) "brep_stepimp_parse_point3"
                          (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 rawLen), Arg.var cpo164.1,
                           Arg.var pv1.1, ()) fun rc1 =>
                        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.ne i64 Ty.bool h12)
                          (Arg.var rc1.1, Arg.imm 1, ())) fun c12 =>
                        Expr.jnz (Arg.var c12.1) (Expr.ret (Arg.imm 6, ()))
                          (siEdgeCurveTailExpr idxPtr bufPtr entsPtr outPtr eidBv rfGBv biBv
                            v0IdV.1 v1IdV.1 rawLen entsLen h13 h14 h15 h16))))))))))))

/-- Helper resolving vertices `(v0_i, v1_i, cp0, cp1)`, parsing `(v0, v1)`, initializing `out`,
and dispatching to `wp_edge_curve_geom_tail`. -/
private theorem wp_edge_curve_verts {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {idxPtr bufPtr entsPtr outPtr eidBv rfV0Bv rfV1Bv rfGBv biBv : BitVec 64}
    {raw : List UInt8} {ents : List StepImpEntModel}
    {v0Id v1Id gId ss : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 : Ty.bool = i64.mask}
    (hFind : Γ.Has "brep_stepimp_find_entity" brepStepimpFindEntitySpec)
    (hSkipName : Γ.Has "brep_stepimp_skip_open_name" brepStepimpSkipOpenNameSpec)
    (hParseRef : Γ.Has "brep_stepimp_parse_ref" brepStepimpParseRefSpec)
    (hPt3 : Γ.Has "brep_stepimp_parse_point3" brepStepimpParsePoint3Spec)
    (hGeom : Γ.Has "brep_stepimp_parse_edge_geom" brepStepimpParseEdgeGeomSpec)
    (hOutNe : outPtr ≠ 0#64) (hOutWrap : outPtr.toNat + 160 < 2 ^ 64)
    (hV0Lo : (rfV0Bv &&& 0xFFFFFFFF#64).toNat = v0Id)
    (hV1Lo : (rfV1Bv &&& 0xFFFFFFFF#64).toNat = v1Id)
    (hGLo : (rfGBv &&& 0xFFFFFFFF#64).toNat = gId)
    (hSs : ((biBv >>> 1#64) &&& 1#64).toNat = ss)
    (hm : (region outPtr 160 ⋆ R) m)
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR)
    (hPost : match siEdgeCurveVertsPure raw ents eidBv.toNat v0Id v1Id gId ss with
      | none => ∀ m', (region outPtr 160 ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m'
      | some ed => ∀ m', (StepImpEdgeAt outPtr ed ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpOkRc, ()) m') :
    wp Γ Q X (siEdgeCurveVertsExpr idxPtr bufPtr entsPtr outPtr eidBv rfV0Bv rfV1Bv rfGBv biBv
      raw.length ents.length h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16) m := by
  have hP := stepImpIdxRo_props hm hRo
  rcases hP with ⟨_, hBufNe, _, hMax, hEntMax, _, _, _, _, hBufM, hEntsM, hSl⟩
  have hLt64 := si_maxLen_lt; have hEntLt64 := si_maxEnts_lt
  have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := si_bv64_ofNat_toNat (by omega)
  have hNEq : (BitVec.ofNat 64 ents.length).toNat = ents.length := si_bv64_ofNat_toNat (by omega)
  have hOut16Ne : outPtr + 16#64 ≠ 0#64 := si_ptr_add_ne_zero (by decide) (by omega)
  have hOut40Ne : outPtr + 40#64 ≠ 0#64 := si_ptr_add_ne_zero (by decide) (by omega)
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_stepimp_find_entity hFind hNEq hEntsM
  dsimp only [Arg.val]; rw [hV0Lo]
  cases hV0I : stepImpFindEntity ents v0Id with
  | none =>
    simp only [stepImpOptOffBv, stepImpErr]
    apply wp_call_stepimp_find_entity hFind hNEq hEntsM
    dsimp only [Arg.val]; rw [hV1Lo]
    sym => fsteps_nogrp; ftactic =>
    unfold siEdgeCurveVertsPure at hPost; simp only [hV0I, bind, Option.bind] at hPost
    exact hPost m hm
  | some v0I =>
    simp only [stepImpOptOffBv]
    have hV0Lt := si_findEntity_lt hV0I
    have hV0IdxNe := si_bv64_ofNat_ne_err (Nat.le_of_lt hV0Lt)
      (by unfold stepImpMaxEnts stepImpMaxLen at *; omega)
    have hV0Fld := si_ent_load_field hEntsM hV0Lt
    have hV0Info := hEntsM.2 v0I hV0Lt
    have hV0Sl := hSl v0I hV0Lt
    apply wp_call_stepimp_find_entity hFind hNEq hEntsM
    dsimp only [Arg.val]; rw [hV1Lo]
    cases hV1I : stepImpFindEntity ents v1Id with
    | none =>
      simp only [stepImpOptOffBv, stepImpErr]
      sym => fsteps_nogrp; ftactic =>
      unfold siEdgeCurveVertsPure at hPost; simp only [hV0I, hV1I, bind, Option.bind] at hPost
      exact hPost m hm
    | some v1I =>
      simp only [stepImpOptOffBv]
      have hV1Lt := si_findEntity_lt hV1I
      have hV1IdxNe := si_bv64_ofNat_ne_err (Nat.le_of_lt hV1Lt)
        (by unfold stepImpMaxEnts stepImpMaxLen at *; omega)
      have hV1Fld := si_ent_load_field hEntsM hV1Lt
      have hV1Info := hEntsM.2 v1I hV1Lt
      have hV1Sl := hSl v1I hV1Lt
      sym => fsteps_nogrp; ftactic =>
      refine ⟨BitVec.ofNat 32 (ents[v0I]'hV0Lt).kind, hV0Fld.2.1, ?_⟩
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hNe : (ents[v0I]'hV0Lt).kind ≠ stepImpKVertexPoint := by
            intro h; apply (by assumption : ¬ BitVec.ofNat 32 _ = _); rw [h]; rfl
          unfold siEdgeCurveVertsPure at hPost
          simp only [hV0I, hV1I, bind, Option.bind, si_ent_getD hV0Lt,
            Bool.or_eq_true, bne_iff_ne, eq_true hNe, true_or, ↓reduceIte] at hPost
          exact hPost m hm
        · ftactic =>
          have hEq0 : (ents[v0I]'hV0Lt).kind = stepImpKVertexPoint := by
            have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 32 _ = _)
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hV0Info.2.1] at h; exact h
          refine ⟨BitVec.ofNat 32 (ents[v1I]'hV1Lt).kind, hV1Fld.2.1, ?_⟩
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hNe : (ents[v1I]'hV1Lt).kind ≠ stepImpKVertexPoint := by
                intro h; apply (by assumption : ¬ BitVec.ofNat 32 _ = _); rw [h]; rfl
              unfold siEdgeCurveVertsPure at hPost
              simp only [hV0I, hV1I, bind, Option.bind, si_ent_getD hV1Lt,
                Bool.or_eq_true, bne_iff_ne, eq_true hNe, or_true, ↓reduceIte] at hPost
              exact hPost m hm
            · ftactic =>
              have hEq1 : (ents[v1I]'hV1Lt).kind = stepImpKVertexPoint := by
                have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 32 _ = _)
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hV1Info.2.1] at h; exact h
              have hAfterVp : siEdgeCurveVertsPure raw ents eidBv.toNat v0Id v1Id gId ss = (do
                  let (cp0Id, _) ← stepImpSkipOpenName raw (ents[v0I]'hV0Lt).payloadOff >>=
                    stepImpParseRef raw
                  let (cp1Id, _) ← stepImpSkipOpenName raw (ents[v1I]'hV1Lt).payloadOff >>=
                    stepImpParseRef raw
                  let cp0I ← stepImpFindEntity ents cp0Id
                  let cp1I ← stepImpFindEntity ents cp1Id
                  let cp0E := ents.getD cp0I default
                  let cp1E := ents.getD cp1I default
                  if cp0E.kind != stepImpKCartesianPoint ||
                    cp1E.kind != stepImpKCartesianPoint then none
                  let v0 ← stepImpParsePoint3Pure raw cp0E.payloadOff
                  let v1 ← stepImpParsePoint3Pure raw cp1E.payloadOff
                  let gi0 ← stepImpFindEntity ents gId
                  let gEnt0 := ents.getD gi0 default
                  let gi ←
                    if gEnt0.kind == stepImpKSurfaceCurve then do
                      let (scId, _) ← stepImpSkipOpenName raw gEnt0.payloadOff >>=
                        stepImpParseRef raw
                      stepImpFindEntity ents scId
                    else some gi0
                  stepImpParseEdgeGeomPure raw ents (ents.getD gi default)
                    { entityId := eidBv.toNat, curveKind := 0, sameSense := ss, bsDeg := 0,
                      v0 := v0, v1 := v1, ax2 := stepImpZeroAx2, r1S6 := 0, r2S6 := 0,
                      v0Id := v0Id, v1Id := v1Id }) := by
                unfold siEdgeCurveVertsPure
                simp only [hV0I, hV1I, bind, Option.bind, si_ent_getD hV0Lt, si_ent_getD hV1Lt,
                  hEq0, hEq1, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
              rw [hAfterVp] at hPost
              refine ⟨BitVec.ofNat 32 (ents[v0I]'hV0Lt).payloadOff, hV0Fld.2.2.1, ?_⟩
              have hPo0Nat : (BitVec.setWidth 64
                  (BitVec.ofNat 32 (ents[v0I]'hV0Lt).payloadOff)).toNat =
                  (ents[v0I]'hV0Lt).payloadOff := by
                rw [si_bv32_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hV0Info.2.2.1]
              have hPo0Ne := si_bv64_ne_err (by rw [hPo0Nat]; omega) hMax
              sym => fsteps_nogrp; ftactic =>
              apply wp_call_stepimp_skip_open_name hSkipName hLenEq hBufM
                (Or.inr (by rw [hPo0Nat]; omega))
              dsimp only [Arg.val]; simp only [hPo0Ne, ↓reduceIte]; rw [hPo0Nat]
              have hCp0Step : ∀ (r0 : Option Nat), (∀ p, r0 = some p → p ≤ raw.length) →
                  (if stepImpOptOffBv r0 = stepImpErr then 0#64
                   else stepImpOptRefBv (stepImpParseRef raw (stepImpOptOffBv r0).toNat)) =
                  stepImpOptRefBv (r0 >>= stepImpParseRef raw) := by
                intro r0 hB; cases r0 with
                | none => simp [stepImpOptOffBv, stepImpOptRefBv]
                | some q =>
                  have hq := hB q rfl
                  have hne := si_bv64_ofNat_ne_err hq hMax
                  have hnat := si_bv64_ofNat_toNat (n := q) (by omega)
                  simp [stepImpOptOffBv, hne, hnat]
              have hS0B : ∀ p, stepImpSkipOpenName raw (ents[v0I]'hV0Lt).payloadOff = some p →
                p ≤ raw.length :=
                fun _ h => (si_skipOpenName_bounds (by omega) h).2
              apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufM
                (posBv := stepImpOptOffBv (stepImpSkipOpenName raw (ents[v0I]'hV0Lt).payloadOff))
                (by cases h : stepImpSkipOpenName raw (ents[v0I]'hV0Lt).payloadOff with
                    | none => left; rfl
                    | some p =>
                      right; dsimp only [stepImpOptOffBv]
                      rw [si_bv64_ofNat_toNat (by have := hS0B p h; omega)]; exact hS0B p h)
              rw [hCp0Step _ hS0B]
              sym => fsteps_nogrp; ftactic =>
              refine ⟨BitVec.ofNat 32 (ents[v1I]'hV1Lt).payloadOff, hV1Fld.2.2.1, ?_⟩
              have hPo1Nat : (BitVec.setWidth 64
                  (BitVec.ofNat 32 (ents[v1I]'hV1Lt).payloadOff)).toNat =
                  (ents[v1I]'hV1Lt).payloadOff := by
                rw [si_bv32_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hV1Info.2.2.1]
              have hPo1Ne := si_bv64_ne_err (by rw [hPo1Nat]; omega) hMax
              sym => fsteps_nogrp; ftactic =>
              apply wp_call_stepimp_skip_open_name hSkipName hLenEq hBufM
                (Or.inr (by rw [hPo1Nat]; omega))
              dsimp only [Arg.val]; simp only [hPo1Ne, ↓reduceIte]; rw [hPo1Nat]
              have hS1B : ∀ p, stepImpSkipOpenName raw (ents[v1I]'hV1Lt).payloadOff = some p →
                p ≤ raw.length :=
                fun _ h => (si_skipOpenName_bounds (by omega) h).2
              apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufM
                (posBv := stepImpOptOffBv (stepImpSkipOpenName raw (ents[v1I]'hV1Lt).payloadOff))
                (by cases h : stepImpSkipOpenName raw (ents[v1I]'hV1Lt).payloadOff with
                    | none => left; rfl
                    | some p =>
                      right; dsimp only [stepImpOptOffBv]
                      rw [si_bv64_ofNat_toNat (by have := hS1B p h; omega)]; exact hS1B p h)
              rw [hCp0Step _ hS1B]
              cases hCp0R : (stepImpSkipOpenName raw (ents[v0I]'hV0Lt).payloadOff >>=
                stepImpParseRef raw) with
              | none =>
                dsimp only [stepImpOptRefBv]
                sym => fsteps_nogrp; ftactic =>
                rw [hCp0R] at hPost; simp only [bind, Option.bind] at hPost; exact hPost m hm
              | some pr0 =>
                rcases pr0 with ⟨cp0Id, cp0En⟩
                dsimp only [stepImpOptRefBv]
                rw [hCp0R] at hPost
                have hCp0b : 1 ≤ cp0Id ∧ cp0Id < 2 ^ 32 := by
                  cases hS : stepImpSkipOpenName raw (ents[v0I]'hV0Lt).payloadOff with
                  | none => simp [hS] at hCp0R
                  | some p =>
                    simp only [hS, bind, Option.bind] at hCp0R
                    have hb := si_parseRef_bounds (hS0B p hS) hCp0R; exact ⟨hb.1, hb.2.1⟩
                have hCp0Ne := si_optRef_ne_zero (en := cp0En) hCp0b.1 hCp0b.2
                have hCp0Lo := si_bv64_pack32_lo (en := cp0En) hCp0b.2
                cases hCp1R : (stepImpSkipOpenName raw (ents[v1I]'hV1Lt).payloadOff >>=
                  stepImpParseRef raw) with
                | none =>
                  dsimp only [stepImpOptRefBv]
                  sym => fsteps_nogrp; ftactic =>
                  rw [hCp1R] at hPost; simp only [bind, Option.bind] at hPost; exact hPost m hm
                | some pr1 =>
                  rcases pr1 with ⟨cp1Id, cp1En⟩
                  dsimp only [stepImpOptRefBv]
                  rw [hCp1R] at hPost; simp only [bind, Option.bind] at hPost
                  have hCp1b : 1 ≤ cp1Id ∧ cp1Id < 2 ^ 32 := by
                    cases hS : stepImpSkipOpenName raw (ents[v1I]'hV1Lt).payloadOff with
                    | none => simp [hS] at hCp1R
                    | some p =>
                      simp only [hS, bind, Option.bind] at hCp1R
                      have hb := si_parseRef_bounds (hS1B p hS) hCp1R; exact ⟨hb.1, hb.2.1⟩
                  have hCp1Ne := si_optRef_ne_zero (en := cp1En) hCp1b.1 hCp1b.2
                  have hCp1Lo := si_bv64_pack32_lo (en := cp1En) hCp1b.2
                  sym => fsteps_nogrp; ftactic =>
                  apply wp_call_stepimp_find_entity hFind hNEq hEntsM
                  dsimp only [Arg.val]; rw [hCp0Lo]
                  cases hCp0I : stepImpFindEntity ents cp0Id with
                  | none =>
                    dsimp only [stepImpOptOffBv, stepImpErr]
                    sym => fsteps_nogrp; ftactic =>
                    apply wp_call_stepimp_find_entity hFind hNEq hEntsM
                    dsimp only [Arg.val]; rw [hCp1Lo]
                    sym => fsteps_nogrp; ftactic =>
                    simp only [hCp0I] at hPost; exact hPost m hm
                  | some cp0I =>
                    dsimp only [stepImpOptOffBv]
                    have hCp0Lt := si_findEntity_lt hCp0I
                    have hCp0IdxNe := si_bv64_ofNat_ne_err (Nat.le_of_lt hCp0Lt)
                      (by unfold stepImpMaxEnts stepImpMaxLen at *; omega)
                    have hCp0Fld := si_ent_load_field hEntsM hCp0Lt
                    have hCp0Info := hEntsM.2 cp0I hCp0Lt
                    sym => fsteps_nogrp; ftactic =>
                    apply wp_call_stepimp_find_entity hFind hNEq hEntsM
                    dsimp only [Arg.val]; rw [hCp1Lo]
                    cases hCp1I : stepImpFindEntity ents cp1Id with
                    | none =>
                      dsimp only [stepImpOptOffBv, stepImpErr]
                      sym => fsteps_nogrp; ftactic =>
                      simp only [hCp0I, hCp1I] at hPost
                      exact hPost m hm
                    | some cp1I =>
                      dsimp only [stepImpOptOffBv]
                      have hCp1Lt := si_findEntity_lt hCp1I
                      have hCp1IdxNe := si_bv64_ofNat_ne_err (Nat.le_of_lt hCp1Lt)
                        (by unfold stepImpMaxEnts stepImpMaxLen at *; omega)
                      have hCp1Fld := si_ent_load_field hEntsM hCp1Lt
                      have hCp1Info := hEntsM.2 cp1I hCp1Lt
                      sym => fsteps_nogrp; ftactic =>
                      refine ⟨BitVec.ofNat 32 (ents[cp0I]'hCp0Lt).kind, hCp0Fld.2.1, ?_⟩
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                          have hNe : (ents[cp0I]'hCp0Lt).kind ≠ stepImpKCartesianPoint := by
                            intro h; apply (by assumption : ¬ BitVec.ofNat 32 _ = _); rw [h]; rfl
                          simp only [hCp0I, hCp1I,
                            si_ent_getD hCp0Lt, Bool.or_eq_true, bne_iff_ne, eq_true hNe,
                            true_or, ↓reduceIte] at hPost
                          exact hPost m hm
                        · ftactic =>
                          have hEqC0 : (ents[cp0I]'hCp0Lt).kind = stepImpKCartesianPoint := by
                            have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 32 _ = _)
                            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hCp0Info.2.1] at h; exact h
                          refine ⟨BitVec.ofNat 32 (ents[cp1I]'hCp1Lt).kind, hCp1Fld.2.1, ?_⟩
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                              have hNe : (ents[cp1I]'hCp1Lt).kind ≠ stepImpKCartesianPoint := by
                                intro h; apply (by assumption : ¬ BitVec.ofNat 32 _ = _); rw [h]
                                rfl
                              simp only [hCp0I, hCp1I,
                                si_ent_getD hCp1Lt, Bool.or_eq_true,
                                bne_iff_ne, eq_true hNe, or_true, ↓reduceIte] at hPost
                              exact hPost m hm
                            · ftactic =>
                              have hEqC1 : (ents[cp1I]'hCp1Lt).kind = stepImpKCartesianPoint := by
                                have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 32 _ =
                                  _)
                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hCp1Info.2.1] at h; exact h
                              simp only [hCp0I, hCp1I,
                                si_ent_getD hCp0Lt, si_ent_getD hCp1Lt, hEqC0, hEqC1,
                                bne_self_eq_false, Bool.false_or, Bool.false_eq_true,
                                ↓reduceIte] at hPost
                              refine ⟨BitVec.ofNat 32 (ents[cp0I]'hCp0Lt).payloadOff, hCp0Fld.2.2.1,
                                ?_⟩
                              have hCpo0Nat : (BitVec.setWidth 64
                                  (BitVec.ofNat 32 (ents[cp0I]'hCp0Lt).payloadOff)).toNat =
                                  (ents[cp0I]'hCp0Lt).payloadOff := by
                                rw [si_bv32_zext64_toNat, BitVec.toNat_ofNat,
                                  Nat.mod_eq_of_lt hCp0Info.2.2.1]
                              let restPred : Mem 64 → Prop :=
                                region outPtr 4 ⋆ region (outPtr + 4#64) 4 ⋆
                                region (outPtr + 8#64) 4 ⋆ region (outPtr + 12#64) 4 ⋆
                                region (outPtr + 64#64) 24 ⋆ region (outPtr + 88#64) 24 ⋆
                                region (outPtr + 112#64) 24 ⋆
                                stepImpSlot64 (outPtr + 136#64) ⋆ stepImpSlot64 (outPtr + 144#64) ⋆
                                region (outPtr + 152#64) 4 ⋆ region (outPtr + 156#64) 4
                              have hmV0 : (region (outPtr + 16#64) 24 ⋆
                                  (region (outPtr + 40#64) 24 ⋆ (restPred ⋆ R))) m := by
                                rw [si_edge_split_v0v1] at hm
                                exact sep_cast (by sep_perm!) hm
                              sym => fsteps_nogrp; ftactic =>
                              apply wp_call_stepimp_parse_point3 hPt3 hBufNe hOut16Ne hLenEq hMax
                                hmV0
                                (si_ro_lift_buf (si_ro_lift_buf (si_idx_buf_ro hRo)))
                              · intro hV0N m1 hm1
                                dsimp only [Arg.val] at hV0N; rw [hCpo0Nat] at hV0N
                                dsimp only [stepImpErrSyntaxRc]
                                sym => fsteps_nogrp; ftactic =>
                                simp only [hV0N] at hPost
                                have hm1' : (region outPtr 160 ⋆ R) m1 := by
                                  rw [si_edge_split_v0v1]; exact sep_cast (by sep_perm!) hm1
                                exact hPost m1 hm1'
                              · intro v0 hV0S m1 hm1
                                dsimp only [Arg.val] at hV0S; rw [hCpo0Nat] at hV0S
                                dsimp only [stepImpOkRc]
                                sym => fsteps_nogrp; ftactic =>
                                have hm1V1 : (region (outPtr + 40#64) 24 ⋆
                                    (StepImpVec3At (outPtr + 16#64) v0 ⋆ (restPred ⋆ R))) m1 :=
                                  sep_cast (by sep_perm!) hm1
                                have hEnts1 := (stepImpIdxRo_props
                                  (sep_cast (by sep_perm!) hm1V1 :
                                    ((region (outPtr + 40#64) 24 ⋆
                                      StepImpVec3At (outPtr + 16#64) v0 ⋆
                                      restPred) ⋆ R) m1) hRo).2.2.2.2.2.2.2.2.2.2.1
                                have hCp1Fld1 := si_ent_load_field hEnts1 hCp1Lt
                                refine ⟨BitVec.ofNat 32 (ents[cp1I]'hCp1Lt).payloadOff,
                                  hCp1Fld1.2.2.1, ?_⟩
                                have hCpo1Nat : (BitVec.setWidth 64
                                    (BitVec.ofNat 32 (ents[cp1I]'hCp1Lt).payloadOff)).toNat =
                                    (ents[cp1I]'hCp1Lt).payloadOff := by
                                  rw [si_bv32_zext64_toNat, BitVec.toNat_ofNat,
                                    Nat.mod_eq_of_lt hCp1Info.2.2.1]
                                sym => fsteps_nogrp; ftactic =>
                                apply wp_call_stepimp_parse_point3 hPt3 hBufNe hOut40Ne hLenEq hMax
                                  hm1V1
                                  (si_ro_lift_buf (si_ro_lift_buf (si_idx_buf_ro hRo)))
                                · intro hV1N m2 hm2
                                  dsimp only [Arg.val] at hV1N; rw [hCpo1Nat] at hV1N
                                  dsimp only [stepImpErrSyntaxRc]
                                  sym => fsteps_nogrp; ftactic =>
                                  simp only [hV0S, hV1N] at hPost
                                  exact hPost m2 (si_edge_rejoin_v0 (sep_cast (by sep_perm!) hm2))
                                · intro v1 hV1S m2 hm2
                                  dsimp only [Arg.val] at hV1S; rw [hCpo1Nat] at hV1S
                                  dsimp only [stepImpOkRc]
                                  sym => fstep; fstep; ftactic =>
                                  apply wp_edge_curve_init hSs hV0Lo hV1Lo
                                    (sep_cast (by sep_perm!) hm2)
                                  intro oldK m3 hm3
                                  simp only [hV0S, hV1S] at hPost
                                  exact wp_edge_curve_geom_tail hFind hSkipName hParseRef hGeom
                                    hOutNe hOutWrap hGLo hm3 hRo hPost

/-! ## 3. Function 24 (`brep_stepimp_parse_edge_curve_wp`, EXPORT 6) -/

/-- 24. [EXPORT 6] `brep_stepimp_parse_edge_curve_wp` -/
public theorem brep_stepimp_parse_edge_curve_wp (Γ : Env)
    (hFind : Γ.Has "brep_stepimp_find_entity" brepStepimpFindEntitySpec)
    (hSkipName : Γ.Has "brep_stepimp_skip_open_name" brepStepimpSkipOpenNameSpec)
    (hParseRef : Γ.Has "brep_stepimp_parse_ref" brepStepimpParseRefSpec)
    (hParseBool : Γ.Has "brep_stepimp_parse_bool" brepStepimpParseBoolSpec)
    (hPt3 : Γ.Has "brep_stepimp_parse_point3" brepStepimpParsePoint3Spec)
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hMatch : Γ.Has "brep_stepimp_match_chunk" brepStepimpMatchChunkSpec)
    (hGeom : Γ.Has "brep_stepimp_parse_edge_geom" brepStepimpParseEdgeGeomSpec) :
    ∀ xs m Q X, brepStepimpParseEdgeCurveSpec xs m Q X →
      Func.wp Γ brep_stepimp_parse_edge_curve.body xs m Q X := by
  dsimp [brep_stepimp_parse_edge_curve]
  rintro ⟨idxPtr, eidBv, outPtr, ⟨⟩⟩ m Q X hPre
  unfold Func.wp brep_stepimp_parse_edge_curve_body
  rcases hPre with ⟨hBad, hQ⟩ | ⟨bufPtr, entsPtr, raw, ents, R, hOutNe, hOutWrap, hm, hRo, hPost⟩
  · sym =>
      fsteps_nogrp
      all_goals (ftactic =>
        first
        | exact hQ
        | (exfalso; rcases hBad with h | h
           · exact (by assumption : idxPtr ≠ 0) h
           · exact (by assumption : outPtr ≠ 0) h))
  · have hP := stepImpIdxRo_props hm hRo
    rcases hP with ⟨hIdxNe, hBufNe, hEntsNe, hMax, hEntMax, hL0, hL8, hL16, hL24, hBufM, hEntsM,
      hSl⟩
    have hLt64 := si_maxLen_lt; have hEntLt64 := si_maxEnts_lt
    have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := si_bv64_ofNat_toNat (by omega)
    have hNEq : (BitVec.ofNat 64 ents.length).toNat = ents.length := si_bv64_ofNat_toNat (by omega)
    have hSh32 : (32 : BitVec 64) = 32#64 := rfl
    have hPureUnf := si_parseEdgeCurvePure_eq (eid := eidBv.toNat) hMax hEntMax
    sym => fsteps_nogrp; ftactic =>
    apply wp_load_ro64 hL0
    sym => fsteps_nogrp; ftactic =>
    apply wp_load_ro64 hL16
    sym => fsteps_nogrp; ftactic =>
    apply wp_load_ro64 hL8
    sym =>
      fsteps_nogrp
      · ftactic =>
          exfalso; unfold stepImpMaxLen at hMax
          have hGt : 134217728 < (BitVec.ofNat 64 raw.length).toNat := by bv_omega
          omega
      ftactic =>
    apply wp_load_ro64 hL24
    sym =>
      fsteps_nogrp
      · ftactic =>
          exfalso; unfold stepImpMaxEnts at hEntMax
          have hGt : 2097152 < (BitVec.ofNat 64 ents.length).toNat := by bv_omega
          omega
      ftactic =>
    apply wp_load_ro64 hL0
    apply wp_load_ro64 hL8
    apply wp_load_ro64 hL16
    apply wp_load_ro64 hL24
    apply wp_call_stepimp_find_entity hFind hNEq hEntsM
    dsimp only [Arg.val]
    cases hEi : stepImpFindEntity ents eidBv.toNat with
    | none =>
      dsimp only [stepImpOptOffBv, stepImpErr]
      sym => fsteps_nogrp; ftactic =>
      rw [hPureUnf] at hPost; simp only [hEi, bind, Option.bind] at hPost
      exact hPost m hm
    | some ei =>
      dsimp only [stepImpOptOffBv]
      have hEiLt := si_findEntity_lt hEi
      have hEiNe := si_bv64_ofNat_ne_err (Nat.le_of_lt hEiLt)
        (by unfold stepImpMaxEnts stepImpMaxLen at *; omega)
      have hEiFld := si_ent_load_field hEntsM hEiLt
      have hEiInfo := hEntsM.2 ei hEiLt
      have hEiSl := hSl ei hEiLt
      sym => fsteps_nogrp; ftactic =>
      refine ⟨BitVec.ofNat 32 (ents[ei]'hEiLt).kind, hEiFld.2.1, ?_⟩
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hNeK : (ents[ei]'hEiLt).kind ≠ stepImpKEdgeCurve := by
            intro h; apply (by assumption : ¬ BitVec.ofNat 32 _ = _); rw [h]; rfl
          rw [hPureUnf] at hPost
          simp only [hEi, bind, Option.bind, si_ent_getD hEiLt, bne_iff_ne,
            eq_true hNeK, ↓reduceIte] at hPost
          exact hPost m hm
        ftactic =>
      have hEqK : (ents[ei]'hEiLt).kind = stepImpKEdgeCurve := by
        have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 32 _ = _)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hEiInfo.2.1] at h; exact h
      refine ⟨BitVec.ofNat 32 (ents[ei]'hEiLt).payloadOff, hEiFld.2.2.1, ?_⟩
      have hPoffNat : (BitVec.setWidth 64
          (BitVec.ofNat 32 (ents[ei]'hEiLt).payloadOff)).toNat =
          (ents[ei]'hEiLt).payloadOff := by
        rw [si_bv32_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hEiInfo.2.2.1]
      have hPoffNe := si_bv64_ne_err (by rw [hPoffNat]; omega) hMax
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_stepimp_skip_open_name hSkipName hLenEq hBufM
        (posBv := BitVec.setWidth 64 (BitVec.ofNat 32 (ents[ei]'hEiLt).payloadOff))
        (Or.inr (by rw [hPoffNat]; omega))
      rw [ite_eq_right hPoffNe, hPoffNat]
      cases h0 : stepImpSkipOpenName raw (ents[ei]'hEiLt).payloadOff with
      | none =>
        dsimp only [stepImpOptOffBv]
        apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufM
          (posBv := stepImpErr) (Or.inl rfl)
        rw [ite_eq_left rfl]
        sym => fsteps_nogrp; ftactic =>
        rw [hPureUnf] at hPost
        simp only [hEi, bind, Option.bind, si_ent_getD hEiLt, hEqK,
          bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h0] at hPost
        exact hPost m hm
      | some p0 =>
        dsimp only [stepImpOptOffBv]
        have h0b := si_skipOpenName_bounds (by omega) h0
        have h0ne := si_bv64_ofNat_ne_err h0b.2 hMax
        have h0nat := si_bv64_ofNat_toNat (n := p0) (by omega)
        apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufM
          (posBv := BitVec.ofNat 64 p0) (Or.inr (by rw [h0nat]; exact h0b.2))
        rw [ite_eq_right h0ne, h0nat]
        cases hRf0 : stepImpParseRef raw p0 with
        | none =>
          dsimp only [stepImpOptRefBv]
          sym => fsteps_nogrp; ftactic =>
          rw [hPureUnf] at hPost
          simp only [hEi, bind, Option.bind, si_ent_getD hEiLt, hEqK,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h0, hRf0] at hPost
          exact hPost m hm
        | some pr0 =>
          rcases pr0 with ⟨v0Id, p1⟩
          dsimp only [stepImpOptRefBv]
          have h1b := si_parseRef_bounds h0b.2 hRf0
          have hR0Ne := si_optRef_ne_zero (en := p1) h1b.1 h1b.2.1
          have hV0Lo := si_bv64_pack32_lo (en := p1) h1b.2.1
          have hV0Hi := si_bv64_pack32_shr (en := p1) (id := v0Id)
            (by unfold stepImpMaxLen at hMax; omega) h1b.2.1
          sym => fsteps_nogrp; ftactic =>
          have hP1Ne := si_bv64_ne_err
            (p := ((BitVec.ofNat 64 p1 <<< (32 : Nat)) |||
              BitVec.ofNat 64 v0Id) >>> (32 : BitVec 64))
            (by rw [hSh32, hV0Hi]; exact h1b.2.2.2) hMax
          apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBufM
            (posBv := ((BitVec.ofNat 64 p1 <<< (32 : Nat)) |||
              BitVec.ofNat 64 v0Id) >>> (32 : BitVec 64))
            (Or.inr (by rw [hSh32, hV0Hi]; exact h1b.2.2.2))
          rw [ite_eq_right hP1Ne, hSh32, hV0Hi]
          cases hW2 : stepImpSkipWs raw p1 with
          | none =>
            dsimp only [stepImpOptOffBv]
            apply wp_call_stepimp_match_chunk hMatch hLenEq hBufM (posBv := stepImpErr)
            rw [ite_eq_left rfl]
            apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufM
              (posBv := stepImpErr) (Or.inl rfl)
            rw [ite_eq_left rfl]
            sym => fsteps_nogrp; ftactic =>
            rw [hPureUnf] at hPost
            simp only [hEi, bind, Option.bind, si_ent_getD hEiLt, hEqK,
              bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h0, hRf0, hW2] at hPost
            exact hPost m hm
          | some p2 =>
            dsimp only [stepImpOptOffBv]
            have h2b := si_skipWs_bounds h1b.2.2.2 hW2
            have h2ne := si_bv64_ofNat_ne_err h2b.2 hMax
            have h2nat := si_bv64_ofNat_toNat (n := p2) (by omega)
            apply wp_call_stepimp_match_chunk hMatch hLenEq hBufM
              (posBv := BitVec.ofNat 64 p2)
            rw [ite_eq_right h2ne, h2nat]
            dsimp only [Arg.val]
            rw [show (44 : BitVec 64).toNat = 44 from rfl, show (1 : BitVec 64).toNat = 1 from rfl]
            cases hM3 : stepImpMatchChunk raw p2 44 1 with
            | none =>
              dsimp only [stepImpOptOffBv]
              apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufM
                (posBv := stepImpErr) (Or.inl rfl)
              rw [ite_eq_left rfl]
              sym => fsteps_nogrp; ftactic =>
              rw [hPureUnf] at hPost
              simp only [hEi, bind, Option.bind, si_ent_getD hEiLt, hEqK,
                bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                h0, hRf0, hW2, hM3] at hPost
              exact hPost m hm
            | some p3 =>
              dsimp only [stepImpOptOffBv]
              have h3b := si_matchChunk_bounds hM3
              have h3ne := si_bv64_ofNat_ne_err h3b.2 hMax
              have h3nat := si_bv64_ofNat_toNat (n := p3) (by omega)
              apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufM
                (posBv := BitVec.ofNat 64 p3)
                  (Or.inr (by rw [h3nat]; exact h3b.2))
              rw [ite_eq_right h3ne, h3nat]
              cases hRf1 : stepImpParseRef raw p3 with
              | none =>
                dsimp only [stepImpOptRefBv]
                sym => fsteps_nogrp; ftactic =>
                rw [hPureUnf] at hPost
                simp only [hEi, bind, Option.bind, si_ent_getD hEiLt, hEqK,
                  bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                  h0, hRf0, hW2, hM3, hRf1] at hPost
                exact hPost m hm
              | some pr1 =>
                rcases pr1 with ⟨v1Id, p4⟩
                dsimp only [stepImpOptRefBv]
                have h4b := si_parseRef_bounds h3b.2 hRf1
                have hR1Ne := si_optRef_ne_zero (en := p4) h4b.1 h4b.2.1
                have hV1Lo := si_bv64_pack32_lo (en := p4) h4b.2.1
                have hV1Hi := si_bv64_pack32_shr (en := p4) (id := v1Id)
                  (by unfold stepImpMaxLen at hMax; omega) h4b.2.1
                sym => fsteps_nogrp; ftactic =>
                have hP4Ne := si_bv64_ne_err
                  (p := ((BitVec.ofNat 64 p4 <<< (32 : Nat)) |||
                    BitVec.ofNat 64 v1Id) >>> (32 : BitVec 64))
                  (by rw [hSh32, hV1Hi]; exact h4b.2.2.2) hMax
                apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBufM
                  (posBv := ((BitVec.ofNat 64 p4 <<< (32 : Nat)) |||
                    BitVec.ofNat 64 v1Id) >>> (32 : BitVec 64))
                  (Or.inr (by rw [hSh32, hV1Hi]; exact h4b.2.2.2))
                rw [ite_eq_right hP4Ne, hSh32, hV1Hi]
                cases hW5 : stepImpSkipWs raw p4 with
                | none =>
                  dsimp only [stepImpOptOffBv]
                  apply wp_call_stepimp_match_chunk hMatch hLenEq hBufM (posBv := stepImpErr)
                  rw [ite_eq_left rfl]
                  apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufM
                    (posBv := stepImpErr) (Or.inl rfl)
                  rw [ite_eq_left rfl]
                  sym => fsteps_nogrp; ftactic =>
                  rw [hPureUnf] at hPost
                  simp only [hEi, bind, Option.bind, si_ent_getD hEiLt, hEqK,
                    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                    h0, hRf0, hW2, hM3, hRf1, hW5] at hPost
                  exact hPost m hm
                | some p5 =>
                  dsimp only [stepImpOptOffBv]
                  have h5b := si_skipWs_bounds h4b.2.2.2 hW5
                  have h5ne := si_bv64_ofNat_ne_err h5b.2 hMax
                  have h5nat := si_bv64_ofNat_toNat (n := p5) (by omega)
                  apply wp_call_stepimp_match_chunk hMatch hLenEq hBufM
                    (posBv := BitVec.ofNat 64 p5)
                  rw [ite_eq_right h5ne, h5nat]
                  dsimp only [Arg.val]
                  rw [show (44 : BitVec 64).toNat = 44 from rfl,
                    show (1 : BitVec 64).toNat = 1 from rfl]
                  cases hM6 : stepImpMatchChunk raw p5 44 1 with
                  | none =>
                    dsimp only [stepImpOptOffBv]
                    apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufM
                      (posBv := stepImpErr) (Or.inl rfl)
                    rw [ite_eq_left rfl]
                    sym => fsteps_nogrp; ftactic =>
                    rw [hPureUnf] at hPost
                    simp only [hEi, bind, Option.bind, si_ent_getD hEiLt, hEqK,
                      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                      h0, hRf0, hW2, hM3, hRf1, hW5, hM6] at hPost
                    exact hPost m hm
                  | some p6 =>
                    dsimp only [stepImpOptOffBv]
                    have h6b := si_matchChunk_bounds hM6
                    have h6ne := si_bv64_ofNat_ne_err h6b.2 hMax
                    have h6nat := si_bv64_ofNat_toNat (n := p6) (by omega)
                    apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufM
                      (posBv := BitVec.ofNat 64 p6)
                        (Or.inr (by rw [h6nat]; exact h6b.2))
                    rw [ite_eq_right h6ne, h6nat]
                    cases hRfG : stepImpParseRef raw p6 with
                    | none =>
                      dsimp only [stepImpOptRefBv]
                      sym => fsteps_nogrp; ftactic =>
                      rw [hPureUnf] at hPost
                      simp only [hEi, bind, Option.bind, si_ent_getD hEiLt, hEqK,
                        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                        h0, hRf0, hW2, hM3, hRf1, hW5, hM6, hRfG] at hPost
                      exact hPost m hm
                    | some prG =>
                      rcases prG with ⟨gId, p7⟩
                      dsimp only [stepImpOptRefBv]
                      have h7b := si_parseRef_bounds h6b.2 hRfG
                      have hRgNe := si_optRef_ne_zero (en := p7) h7b.1 h7b.2.1
                      have hGLo := si_bv64_pack32_lo (en := p7) h7b.2.1
                      have hGHi := si_bv64_pack32_shr (en := p7) (id := gId)
                        (by unfold stepImpMaxLen at hMax; omega) h7b.2.1
                      sym => fsteps_nogrp; ftactic =>
                      have hP7Ne := si_bv64_ne_err
                        (p := ((BitVec.ofNat 64 p7 <<< (32 : Nat)) |||
                          BitVec.ofNat 64 gId) >>> (32 : BitVec 64))
                        (by rw [hSh32, hGHi]; exact h7b.2.2.2) hMax
                      apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBufM
                        (posBv := ((BitVec.ofNat 64 p7 <<< (32 : Nat)) |||
                          BitVec.ofNat 64 gId) >>> (32 : BitVec 64))
                        (Or.inr (by rw [hSh32, hGHi]; exact h7b.2.2.2))
                      rw [ite_eq_right hP7Ne, hSh32, hGHi]
                      cases hW8 : stepImpSkipWs raw p7 with
                      | none =>
                        dsimp only [stepImpOptOffBv]
                        apply wp_call_stepimp_match_chunk hMatch hLenEq hBufM
                          (posBv := stepImpErr)
                        rw [ite_eq_left rfl]
                        apply wp_call_stepimp_parse_bool hParseBool hLenEq hBufM
                          (posBv := stepImpErr) (Or.inl rfl)
                        rw [ite_eq_left rfl]
                        sym => fsteps_nogrp; ftactic =>
                        rw [hPureUnf] at hPost
                        simp only [hEi, bind, Option.bind, si_ent_getD hEiLt, hEqK,
                          bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                          h0, hRf0, hW2, hM3, hRf1, hW5, hM6, hRfG, hW8] at hPost
                        exact hPost m hm
                      | some p8 =>
                        dsimp only [stepImpOptOffBv]
                        have h8b := si_skipWs_bounds h7b.2.2.2 hW8
                        have h8ne := si_bv64_ofNat_ne_err h8b.2 hMax
                        have h8nat := si_bv64_ofNat_toNat (n := p8) (by omega)
                        apply wp_call_stepimp_match_chunk hMatch hLenEq hBufM
                          (posBv := BitVec.ofNat 64 p8)
                        rw [ite_eq_right h8ne, h8nat]
                        dsimp only [Arg.val]
                        rw [show (44 : BitVec 64).toNat = 44 from rfl,
                          show (1 : BitVec 64).toNat = 1 from rfl]
                        cases hM9 : stepImpMatchChunk raw p8 44 1 with
                        | none =>
                          dsimp only [stepImpOptOffBv]
                          apply wp_call_stepimp_parse_bool hParseBool hLenEq
                            hBufM
                            (posBv := stepImpErr) (Or.inl rfl)
                          rw [ite_eq_left rfl]
                          sym => fsteps_nogrp; ftactic =>
                          rw [hPureUnf] at hPost
                          simp only [hEi, bind, Option.bind, si_ent_getD hEiLt, hEqK,
                            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                            h0, hRf0, hW2, hM3, hRf1, hW5, hM6, hRfG, hW8, hM9] at hPost
                          exact hPost m hm
                        | some p9 =>
                          dsimp only [stepImpOptOffBv]
                          have h9b := si_matchChunk_bounds hM9
                          have h9ne := si_bv64_ofNat_ne_err h9b.2 hMax
                          have h9nat := si_bv64_ofNat_toNat (n := p9) (by omega)
                          apply wp_call_stepimp_parse_bool hParseBool hLenEq
                            hBufM
                            (posBv := BitVec.ofNat 64 p9)
                              (Or.inr (by rw [h9nat]; exact h9b.2))
                          rw [ite_eq_right h9ne, h9nat]
                          cases hBi : stepImpParseBool raw p9 with
                          | none =>
                            dsimp only [stepImpOptBoolBv]
                            sym => fsteps_nogrp; ftactic =>
                            rw [hPureUnf] at hPost
                            simp only [hEi, bind, Option.bind, si_ent_getD hEiLt, hEqK,
                              bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                              h0, hRf0, hW2, hM3, hRf1, hW5, hM6, hRfG, hW8, hM9, hBi] at hPost
                            exact hPost m hm
                          | some prB =>
                            rcases prB with ⟨ss, p10⟩
                            dsimp only [stepImpOptBoolBv]
                            have hBb := si_parseBool_bounds h9b.2 hBi
                            have hBiNe := si_optBool_ne_zero (en := p10) hBb.1
                            have hBShr :
                              (((BitVec.ofNat 64 p10 <<< (2 : Nat)) |||
                                (if ss = 1 then 3#64 else 1#64)) >>> 2#64).toNat = p10 := by
                              by_cases hss : ss = 1
                              · simp only [hss, ↓reduceIte]
                                exact si_bv64_pack2_shr (en := p10) (b := 3)
                                  (by unfold stepImpMaxLen at hMax; omega)
                                    (by decide)
                              · simp only [hss, ↓reduceIte]
                                exact si_bv64_pack2_shr (en := p10) (b := 1)
                                  (by unfold stepImpMaxLen at hMax; omega)
                                    (by decide)
                            have hBSs :
                              ((((BitVec.ofNat 64 p10 <<< (2 : Nat)) |||
                                (if ss = 1 then 3#64 else 1#64)) >>> 1#64) &&& 1#64).toNat = ss :=
                              si_bv64_pack2_bit1 (en := p10) (b := ss)
                                (by unfold stepImpMaxLen at hMax; omega) hBb.1
                            have hSh2 : (2 : BitVec 64) = 2#64 := rfl
                            sym => fsteps_nogrp; ftactic =>
                            have hP10Ne := si_bv64_ne_err
                              (p := ((BitVec.ofNat 64 p10 <<< (2 : Nat)) |||
                                (if ss = 1 then 3#64 else 1#64)) >>>
                                  (2 : BitVec 64))
                              (by rw [hSh2, hBShr]; exact hBb.2.2) hMax
                            apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBufM
                              (posBv := ((BitVec.ofNat 64 p10 <<< (2 : Nat)) |||
                                (if ss = 1 then 3#64 else 1#64)) >>>
                                  (2 : BitVec 64))
                              (Or.inr (by rw [hSh2, hBShr]; exact hBb.2.2))
                            rw [ite_eq_right hP10Ne, hSh2, hBShr]
                            cases hW11 : stepImpSkipWs raw p10 with
                            | none =>
                              dsimp only [stepImpOptOffBv]
                              apply wp_call_stepimp_match_chunk hMatch hLenEq
                                hBufM (posBv := stepImpErr)
                              rw [ite_eq_left rfl]
                              dsimp only [stepImpErr]
                              sym => fsteps_nogrp; ftactic =>
                              rw [hPureUnf] at hPost
                              simp only [hEi, bind, Option.bind, si_ent_getD hEiLt, hEqK,
                                bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                                h0, hRf0, hW2, hM3, hRf1, hW5, hM6, hRfG, hW8, hM9,
                                hBi, hW11] at hPost
                              exact hPost m hm
                            | some p11 =>
                              dsimp only [stepImpOptOffBv]
                              have h11b := si_skipWs_bounds hBb.2.2 hW11
                              have h11ne := si_bv64_ofNat_ne_err h11b.2 hMax
                              have h11nat := si_bv64_ofNat_toNat (n := p11) (by omega)
                              apply wp_call_stepimp_match_chunk hMatch hLenEq
                                hBufM
                                (posBv := BitVec.ofNat 64 p11)
                              rw [ite_eq_right h11ne, h11nat]
                              dsimp only [Arg.val]
                              rw [show (41 : BitVec 64).toNat = 41 from rfl,
                                show (1 : BitVec 64).toNat = 1 from rfl]
                              cases hM12 : stepImpMatchChunk raw p11 41 1 with
                              | none =>
                                dsimp only [stepImpOptOffBv, stepImpErr]
                                sym => fsteps_nogrp; ftactic =>
                                rw [hPureUnf] at hPost
                                simp only [hEi, bind, Option.bind, si_ent_getD hEiLt, hEqK,
                                  bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                                  h0, hRf0, hW2, hM3, hRf1, hW5, hM6, hRfG, hW8, hM9,
                                  hBi, hW11, hM12] at hPost
                                exact hPost m hm
                              | some p12 =>
                                dsimp only [stepImpOptOffBv]
                                have h12b := si_matchChunk_bounds hM12
                                have h12ne := si_bv64_ofNat_ne_err h12b.2 hMax
                                have hAfterHdr : stepImpParseEdgeCurvePure raw
                                  ents eidBv.toNat = siEdgeCurveVertsPure raw ents eidBv.toNat
                                      v0Id v1Id gId ss := by
                                  rw [hPureUnf]
                                  simp only [hEi, bind, Option.bind, si_ent_getD hEiLt, hEqK,
                                    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                                    h0, hRf0, hW2, hM3, hRf1, hW5, hM6, hRfG, hW8, hM9,
                                    hBi, hW11, hM12]
                                rw [hAfterHdr] at hPost
                                sym => fsteps_nogrp; ftactic =>
                                exact wp_edge_curve_verts hFind hSkipName
                                  hParseRef hPt3 hGeom
                                  hOutNe hOutWrap hV0Lo hV1Lo hGLo hBSs hm hRo
                                    hPost

#assert_std3 brep_stepimp_parse_edge_curve_wp

end LeanQbe.T.Examples.BRep.Proofs
