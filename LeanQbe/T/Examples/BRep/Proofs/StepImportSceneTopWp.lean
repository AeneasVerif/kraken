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
public import LeanQbe.T.Examples.BRep.Proofs.StepImportIndexWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportGeomWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportPointAxWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportAx2Wp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportSurfWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportEdgeWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportEdgeCurveWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportSceneLoopFaceWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportSceneFaceShellWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportSceneShellWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportSceneVertXformSolidWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Tier-1 WP Proof — Top-Level Scene Extractor & Closed `35`-Fn `SegCert`
  (`StepImportSceneTopWp.lean`)

Proves:
* `27 [EXPORT 7]`: `brep_stepimp_extract_scene_wp` (null/cap/ptr validation, zeroing 6 counts,
  full entity-table dispatch loop matching `stepImpExtractScenePure`)
* `brepStepImportSegCert`: closes ALL `35` pure-GPR C0 functions in `brepStepImportMod`
  against `brepStepImportSpecs` (`<= std3`, `0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`).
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

/-! ## 1. Tail-Recursive Scene Loop Equivalence & Raw-to-Empty Helpers -/

private noncomputable def siSceneLoopFrom (raw : List UInt8) (ents : List StepImpEntModel)
    (caps : StepImpSceneCaps) : Nat → StepImpSceneOutModel → Nat → StepImpRes StepImpSceneOutModel
  | _, st, 0 => .ok st
  | i, st, k + 1 =>
    match stepImpExtractSceneStep raw ents caps (ents.getD i default) st with
    | .errCap => .errCap
    | .errSyntax => .errSyntax
    | .ok st' => siSceneLoopFrom raw ents caps (i + 1) st' k

private theorem si_sceneLoop_add (raw : List UInt8) (ents : List StepImpEntModel)
    (caps : StepImpSceneCaps) (st0 : StepImpSceneOutModel) :
    ∀ n i,
      (match stepImpExtractSceneLoop raw ents caps i st0 with
       | .errCap => .errCap
       | .errSyntax => .errSyntax
       | .ok st' => siSceneLoopFrom raw ents caps i st' n) =
      stepImpExtractSceneLoop raw ents caps (i + n) st0
  | 0, i =>
    by
    simp only [Nat.add_zero]
    cases stepImpExtractSceneLoop raw ents caps i st0 <;> rfl
  | n + 1, i =>
    by
    have hEq : i + (n + 1) = (i + 1) + n := by omega
    rw [hEq, ← si_sceneLoop_add raw ents caps st0 n (i + 1)]
    dsimp only [stepImpExtractSceneLoop]
    cases stepImpExtractSceneLoop raw ents caps i st0 with
    | errCap => rfl
    | errSyntax => rfl
    | ok st' => rfl

private theorem si_sceneLoop_eq_from (raw : List UInt8) (ents : List StepImpEntModel)
    (caps : StepImpSceneCaps) (n : Nat) (st0 : StepImpSceneOutModel) :
    stepImpExtractSceneLoop raw ents caps n st0 = siSceneLoopFrom raw ents caps 0 st0 n := by
  have h := si_sceneLoop_add raw ents caps st0 n 0
  simp only [Nat.zero_add, stepImpExtractSceneLoop] at h
  exact h.symm

private structure SceneRawProps (outPtr : BitVec 64) (ptrs : StepImpScenePtrs)
    (caps : StepImpSceneCaps) (m : Mem 64) : Prop where
  hOutNe : outPtr ≠ 0#64
  hCaps : stepImpCapsValid caps
  hVertsPtr : caps.capVerts > 0 → ptrs.vertsPtr ≠ 0#64
  hEdgesPtr : caps.capEdges > 0 → ptrs.edgesPtr ≠ 0#64
  hFacesPtr : caps.capFaces > 0 → ptrs.facesPtr ≠ 0#64
  hShellsPtr : caps.capShells > 0 → ptrs.shellsPtr ≠ 0#64
  hSolidsPtr : caps.capSolids > 0 → ptrs.solidsPtr ≠ 0#64
  hXformsPtr : caps.capXforms > 0 → ptrs.xformsPtr ≠ 0#64
  lVertsPtr : loadVal m i64 outPtr = some ptrs.vertsPtr
  lCapVerts : loadVal m i64 (outPtr + 8#64) = some (BitVec.ofNat 64 caps.capVerts)
  lEdgesPtr : loadVal m i64 (outPtr + 24#64) = some ptrs.edgesPtr
  lCapEdges : loadVal m i64 (outPtr + 32#64) = some (BitVec.ofNat 64 caps.capEdges)
  lFacesPtr : loadVal m i64 (outPtr + 48#64) = some ptrs.facesPtr
  lCapFaces : loadVal m i64 (outPtr + 56#64) = some (BitVec.ofNat 64 caps.capFaces)
  lShellsPtr : loadVal m i64 (outPtr + 72#64) = some ptrs.shellsPtr
  lCapShells : loadVal m i64 (outPtr + 80#64) = some (BitVec.ofNat 64 caps.capShells)
  lSolidsPtr : loadVal m i64 (outPtr + 96#64) = some ptrs.solidsPtr
  lCapSolids : loadVal m i64 (outPtr + 104#64) = some (BitVec.ofNat 64 caps.capSolids)
  lXformsPtr : loadVal m i64 (outPtr + 120#64) = some ptrs.xformsPtr
  lCapXforms : loadVal m i64 (outPtr + 128#64) = some (BitVec.ofNat 64 caps.capXforms)

private theorem si_raw_c64 {p v : BitVec 64} {Q : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 p v ⋆ Q) m) : loadVal m i64 p = some v :=
  LeanQbe.T.loadVal_cell (t := i64) (by decide) h

private theorem si_scene_raw_props {outPtr : BitVec 64} {ptrs : StepImpScenePtrs}
    {caps : StepImpSceneCaps} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m) :
    SceneRawProps outPtr ptrs caps m := by
  obtain ⟨mS, mR, hu, hd, hmS, hmR⟩ := sep_iff.mp h
  rcases hmS with ⟨hOut, hCaps, hPV, hPE, hPF, hPSh, hPSo, hPX, _, _, _, _, _, _, hSep⟩
  have hAll : (cell64 outPtr ptrs.vertsPtr ⋆
    cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
    stepImpSlot64 (outPtr + 16#64) ⋆
    cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
      cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
    stepImpSlot64 (outPtr + 40#64) ⋆
    cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
      cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
    stepImpSlot64 (outPtr + 64#64) ⋆
    cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
      cell64 (outPtr + 80#64) (BitVec.ofNat 64 caps.capShells) ⋆
    stepImpSlot64 (outPtr + 88#64) ⋆
    cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
      cell64 (outPtr + 104#64) (BitVec.ofNat 64 caps.capSolids) ⋆
    stepImpSlot64 (outPtr + 112#64) ⋆
    cell64 (outPtr + 120#64) ptrs.xformsPtr ⋆
      cell64 (outPtr + 128#64) (BitVec.ofNat 64 caps.capXforms) ⋆
    stepImpSlot64 (outPtr + 136#64) ⋆
    region ptrs.vertsPtr (caps.capVerts * 32) ⋆ region ptrs.edgesPtr (caps.capEdges * 160) ⋆
    region ptrs.facesPtr (caps.capFaces * 128) ⋆ region ptrs.shellsPtr (caps.capShells * 24) ⋆
    region ptrs.solidsPtr (caps.capSolids * 16) ⋆ region ptrs.xformsPtr (caps.capXforms * 160) ⋆
      R) m :=
    sep_cast (by sep_perm!) (sep_iff.mpr ⟨mS, mR, hu, hd, hSep, hmR⟩)
  exact
    { hOutNe := hOut, hCaps := hCaps, hVertsPtr := hPV, hEdgesPtr := hPE, hFacesPtr := hPF,
      hShellsPtr := hPSh, hSolidsPtr := hPSo, hXformsPtr := hPX,
      lVertsPtr := si_raw_c64 (sep_cast (by sep_perm!) hAll),
      lCapVerts := si_raw_c64 (sep_cast (by sep_perm!) hAll),
      lEdgesPtr := si_raw_c64 (sep_cast (by sep_perm!) hAll),
      lCapEdges := si_raw_c64 (sep_cast (by sep_perm!) hAll),
      lFacesPtr := si_raw_c64 (sep_cast (by sep_perm!) hAll),
      lCapFaces := si_raw_c64 (sep_cast (by sep_perm!) hAll),
      lShellsPtr := si_raw_c64 (sep_cast (by sep_perm!) hAll),
      lCapShells := si_raw_c64 (sep_cast (by sep_perm!) hAll),
      lSolidsPtr := si_raw_c64 (sep_cast (by sep_perm!) hAll),
      lCapSolids := si_raw_c64 (sep_cast (by sep_perm!) hAll),
      lXformsPtr := si_raw_c64 (sep_cast (by sep_perm!) hAll),
      lCapXforms := si_raw_c64 (sep_cast (by sep_perm!) hAll) }

/-- Helper executing the 6 `out->n_* = 0ULL` stores to convert `StepImpSceneOutRaw` into
`StepImpSceneOutAt outPtr ptrs caps stepImpEmptySceneOut`. -/
private theorem wp_scene_zero_counts {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {outPtr : BitVec 64} {ptrs : StepImpScenePtrs} {caps : StepImpSceneCaps}
    {R : Mem 64 → Prop} {m : Mem 64} {kCont : Expr Val Cont rs}
    (hm : (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m)
    (hk : ∀ m', (StepImpSceneOutAt outPtr ptrs caps stepImpEmptySceneOut ⋆ R) m' →
      wp Γ Q X kCont m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var outPtr, Arg.imm 16,
        ())) fun p16 =>
      Expr.store (t := i64) (Arg.imm 0#64) (Arg.var p16.1)
        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var outPtr, Arg.imm 40,
          ())) fun p40 =>
        Expr.store (t := i64) (Arg.imm 0#64) (Arg.var p40.1)
          (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var outPtr, Arg.imm 64,
            ())) fun p64 =>
          Expr.store (t := i64) (Arg.imm 0#64) (Arg.var p64.1)
            (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var outPtr, Arg.imm 88,
              ())) fun p88 =>
            Expr.store (t := i64) (Arg.imm 0#64) (Arg.var p88.1)
              (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var outPtr, Arg.imm 112,
                ())) fun p112 =>
              Expr.store (t := i64) (Arg.imm 0#64) (Arg.var p112.1)
                (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var outPtr, Arg.imm 136,
                  ())) fun p136 =>
                Expr.store (t := i64) (Arg.imm 0#64) (Arg.var p136.1) kCont)))))) m := by
  obtain ⟨mS, mR, hu, hd, hmS, hmR⟩ := sep_iff.mp hm
  rcases hmS with ⟨hOut, ⟨hCV, hCE, hCF, hCSh, hCSo, hCX⟩,
    hPV, hPE, hPF, hPSh, hPSo, hPX, hWV, hWE, hWF, hWSh, hWSo, hWX, hSep⟩
  have hFlat : (stepImpSlot64 (outPtr + 16#64) ⋆ (stepImpSlot64 (outPtr + 40#64) ⋆
      (stepImpSlot64 (outPtr + 64#64) ⋆ (stepImpSlot64 (outPtr + 88#64) ⋆
      (stepImpSlot64 (outPtr + 112#64) ⋆ (stepImpSlot64 (outPtr + 136#64) ⋆
      (region ptrs.vertsPtr (caps.capVerts * 32) ⋆ (region ptrs.edgesPtr (caps.capEdges * 160) ⋆
      (region ptrs.facesPtr (caps.capFaces * 128) ⋆ (region ptrs.shellsPtr (caps.capShells * 24) ⋆
      (region ptrs.solidsPtr (caps.capSolids * 16) ⋆ (region ptrs.xformsPtr (caps.capXforms * 160) ⋆
      (cell64 outPtr ptrs.vertsPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
       cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
         cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
       cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
         cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
       cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
         cell64 (outPtr + 80#64) (BitVec.ofNat 64 caps.capShells) ⋆
       cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
         cell64 (outPtr + 104#64) (BitVec.ofNat 64 caps.capSolids) ⋆
       cell64 (outPtr + 120#64) ptrs.xformsPtr ⋆
         cell64 (outPtr + 128#64) (BitVec.ofNat 64 caps.capXforms) ⋆
       R))))))))))))) m := sep_cast (by sep_perm!) (sep_iff.mpr ⟨mS, mR, hu, hd, hSep, hmR⟩)
  obtain ⟨m16, r1, hu1, hd1, ⟨v16, c16⟩, hr1⟩ := sep_iff.mp hFlat
  obtain ⟨m40, r2, hu2, hd2, ⟨v40, c40⟩, hr2⟩ := sep_iff.mp hr1
  obtain ⟨m64, r3, hu3, hd3, ⟨v64, c64⟩, hr3⟩ := sep_iff.mp hr2
  obtain ⟨m88, r4, hu4, hd4, ⟨v88, c88⟩, hr4⟩ := sep_iff.mp hr3
  obtain ⟨m112, r5, hu5, hd5, ⟨v112, c112⟩, hr5⟩ := sep_iff.mp hr4
  obtain ⟨m136, r6, hu6, hd6, ⟨v136, c136⟩, hr6⟩ := sep_iff.mp hr5
  obtain ⟨mV, r7, hu7, hd7, hRV, hr7⟩ := sep_iff.mp hr6
  obtain ⟨mE, r8, hu8, hd8, hRE, hr8⟩ := sep_iff.mp hr7
  obtain ⟨mF, r9, hu9, hd9, hRF, hr9⟩ := sep_iff.mp hr8
  obtain ⟨mSh, r10, hu10, hd10, hRSh, hr10⟩ := sep_iff.mp hr9
  obtain ⟨mSo, r11, hu11, hd11, hRSo, hr11⟩ := sep_iff.mp hr10
  obtain ⟨mX, r12, hu12, hd12, hRX, hr12⟩ := sep_iff.mp hr11
  have hmUnp : (cell64 (outPtr + 16#64) v16 ⋆ (cell64 (outPtr + 40#64) v40 ⋆
      (cell64 (outPtr + 64#64) v64 ⋆ (cell64 (outPtr + 88#64) v88 ⋆
      (cell64 (outPtr + 112#64) v112 ⋆ (cell64 (outPtr + 136#64) v136 ⋆
      (StepImpRecArray 32 StepImpVertAt ptrs.vertsPtr [] caps.capVerts ⋆
      (StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr [] caps.capEdges ⋆
      (StepImpRecArray 128 StepImpFaceAt ptrs.facesPtr [] caps.capFaces ⋆
      (StepImpRecArray 24 StepImpShellAt ptrs.shellsPtr [] caps.capShells ⋆
      (StepImpRecArray 16 StepImpSolidAt ptrs.solidsPtr [] caps.capSolids ⋆
      (StepImpRecArray 160 StepImpXformAt ptrs.xformsPtr [] caps.capXforms ⋆
      (cell64 outPtr ptrs.vertsPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
       cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
         cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
       cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
         cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
       cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
         cell64 (outPtr + 80#64) (BitVec.ofNat 64 caps.capShells) ⋆
       cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
         cell64 (outPtr + 104#64) (BitVec.ofNat 64 caps.capSolids) ⋆
       cell64 (outPtr + 120#64) ptrs.xformsPtr ⋆
         cell64 (outPtr + 128#64) (BitVec.ofNat 64 caps.capXforms) ⋆
       R))))))))))))) m :=
    sep_iff.mpr ⟨m16, r1, hu1, hd1, c16, sep_iff.mpr ⟨m40, r2, hu2, hd2, c40,
      sep_iff.mpr ⟨m64, r3, hu3, hd3, c64, sep_iff.mpr ⟨m88, r4, hu4, hd4, c88,
        sep_iff.mpr ⟨m112, r5, hu5, hd5, c112, sep_iff.mpr ⟨m136, r6, hu6, hd6, c136,
          sep_iff.mpr ⟨mV, r7, hu7, hd7, region_to_recArray_nil hCV hPV hWV hRV,
            sep_iff.mpr ⟨mE, r8, hu8, hd8, region_to_recArray_nil hCE hPE hWE hRE,
              sep_iff.mpr ⟨mF, r9, hu9, hd9, region_to_recArray_nil hCF hPF hWF hRF,
                sep_iff.mpr ⟨mSh, r10, hu10, hd10, region_to_recArray_nil hCSh hPSh hWSh hRSh,
                  sep_iff.mpr ⟨mSo, r11, hu11, hd11, region_to_recArray_nil hCSo hPSo hWSo hRSo,
                    sep_iff.mpr ⟨mX, r12, hu12, hd12, region_to_recArray_nil hCX hPX hWX hRX,
                      hr12⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  clear hm hFlat hSep hmR
  sym => fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; ftactic
    =>
  rename_i m' hm'
  apply hk m'
  obtain ⟨mF, mRF, huF, hdF, hmF, hmRF⟩ := sep_iff.mp
    (sep_cast (by sep_perm!) hm' :
      ((cell64 outPtr ptrs.vertsPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
        cell64 (outPtr + 16#64) 0#64 ⋆
        cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
          cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
        cell64 (outPtr + 40#64) 0#64 ⋆
        cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
          cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
        cell64 (outPtr + 64#64) 0#64 ⋆
        cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
          cell64 (outPtr + 80#64) (BitVec.ofNat 64 caps.capShells) ⋆
        cell64 (outPtr + 88#64) 0#64 ⋆
        cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
          cell64 (outPtr + 104#64) (BitVec.ofNat 64 caps.capSolids) ⋆
        cell64 (outPtr + 112#64) 0#64 ⋆
        cell64 (outPtr + 120#64) ptrs.xformsPtr ⋆
          cell64 (outPtr + 128#64) (BitVec.ofNat 64 caps.capXforms) ⋆
        cell64 (outPtr + 136#64) 0#64 ⋆
        StepImpRecArray 32 StepImpVertAt ptrs.vertsPtr [] caps.capVerts ⋆
        StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr [] caps.capEdges ⋆
        StepImpRecArray 128 StepImpFaceAt ptrs.facesPtr [] caps.capFaces ⋆
        StepImpRecArray 24 StepImpShellAt ptrs.shellsPtr [] caps.capShells ⋆
        StepImpRecArray 16 StepImpSolidAt ptrs.solidsPtr [] caps.capSolids ⋆
        StepImpRecArray 160 StepImpXformAt ptrs.xformsPtr [] caps.capXforms) ⋆ R) m')
  exact sep_iff.mpr ⟨mF, mRF, huF, hdF, ⟨hOut, hmF⟩, hmRF⟩

/-! ## 2. Function 27 (`brep_stepimp_extract_scene_wp`, EXPORT 7) -/

private theorem si_step_eq_vert (raw : List UInt8) (ents : List StepImpEntModel)
    (caps : StepImpSceneCaps) (ent : StepImpEntModel) (st : StepImpSceneOutModel)
    (hk : ent.kind = stepImpKVertexPoint) :
    stepImpExtractSceneStep raw ents caps ent st =
      stepImpExtractVertPure raw ents caps ent.entityId ent.payloadOff st := by
  unfold stepImpExtractSceneStep stepImpExtractVertPure
  rw [hk]; simp only [stepImpKVertexPoint, beq_self_eq_true, ↓reduceIte]
  by_cases hC : st.verts.length ≥ caps.capVerts
  · simp [hC]
  · simp only [hC, ↓reduceIte]
    cases ((stepImpSkipOpenName raw ent.payloadOff >>= stepImpParseRef raw) >>= fun pr =>
      stepImpFindEntity ents pr.1 >>= fun cpI =>
        if (ents.getD cpI default).kind != stepImpKCartesianPoint then none
        else stepImpParsePoint3Pure raw (ents.getD cpI default).payloadOff >>= fun pt =>
          some ({ entityId := ent.entityId, cpId := pr.1, pt := pt } : StepImpVertModel)) <;> rfl

private theorem si_step_eq_solid (raw : List UInt8) (ents : List StepImpEntModel)
    (caps : StepImpSceneCaps) (ent : StepImpEntModel) (st : StepImpSceneOutModel)
    (hk : ent.kind = stepImpKManifoldSolidBrep ∨ ent.kind = stepImpKBrepWithVoids) :
    stepImpExtractSceneStep raw ents caps ent st =
      stepImpExtractSolidPure raw ents caps ent.entityId ent.kind ent.payloadOff st := by
  unfold stepImpExtractSceneStep stepImpExtractSolidPure
  have hPrep : ∀ (k : Nat), k = stepImpKManifoldSolidBrep ∨ k = stepImpKBrepWithVoids →
      (k == stepImpKVertexPoint) = false ∧
      (k == stepImpKManifoldSolidBrep || k == stepImpKBrepWithVoids) = true := by
    intro k h; rcases h with rfl | rfl <;> decide
  have ⟨hNeV, hIsS⟩ := hPrep ent.kind hk
  simp only [hNeV, hIsS, Bool.false_eq_true, ↓reduceIte]
  by_cases hC : st.solids.length ≥ caps.capSolids
  · simp [hC]
  · simp only [hC, ↓reduceIte]
    cases hP : (stepImpSkipOpenName raw ent.payloadOff >>= stepImpParseRef raw) with
    | none => rfl
    | some pr =>
      dsimp only
      cases hSh : stepImpExtractShellPure raw ents caps pr.1 st.solids.length 1 st with
      | errCap => rfl
      | errSyntax => rfl
      | ok st1 =>
        dsimp only
        rcases hk with hk1 | hk2
        · rw [hk1]; simp [stepImpKManifoldSolidBrep, stepImpKBrepWithVoids]
        · rw [hk2]; simp only [beq_self_eq_true, ↓reduceIte]
          cases hV : (stepImpSkipWs raw pr.2 >>= fun sp0 =>
            stepImpMatchChunk raw sp0 44 1 >>= fun sp1 =>
            stepImpSkipWs raw sp1 >>= fun sp2 =>
            stepImpMatchChunk raw sp2 40 1) with
          | none => rfl
          | some sp3 =>
            dsimp only
            cases stepImpExtractVoidsFuel raw ents caps st.solids.length
                (raw.length - sp3 + 1) sp3 st1 <;> rfl

private theorem si_step_eq_xform (raw : List UInt8) (ents : List StepImpEntModel)
    (caps : StepImpSceneCaps) (ent : StepImpEntModel) (st : StepImpSceneOutModel)
    (hk : ent.kind = stepImpKItemDefinedXform) :
    stepImpExtractSceneStep raw ents caps ent st =
      stepImpExtractXformPure raw ents caps ent.entityId ent.payloadOff st := by
  unfold stepImpExtractSceneStep stepImpExtractXformPure
  rw [hk]
  simp only [stepImpKVertexPoint, stepImpKManifoldSolidBrep, stepImpKBrepWithVoids,
    stepImpKOpenShell, stepImpKItemDefinedXform, beq_self_eq_true, ↓reduceIte,
    show (29 == 6) = false by decide, show (29 == 27) = false by decide,
    show (29 == 28) = false by decide, show (29 == 35) = false by decide,
    Bool.or_self, Bool.false_eq_true]
  by_cases hC : st.xforms.length ≥ caps.capXforms
  · simp [hC]
  · simp only [hC, ↓reduceIte]
    cases (stepImpSkipOpenName raw ent.payloadOff >>= fun xp0 =>
      stepImpSkipStr raw xp0 >>= fun xp1 =>
      stepImpSkipWs raw xp1 >>= fun xp2 =>
      stepImpMatchChunk raw xp2 44 1 >>= fun xp3 =>
      stepImpParseRef raw xp3 >>= fun p4 =>
      stepImpSkipWs raw p4.2 >>= fun xp5 =>
      stepImpMatchChunk raw xp5 44 1 >>= fun xp6 =>
      stepImpParseRef raw xp6 >>= fun p7 =>
      stepImpParseAx2Pure raw ents p4.1 >>= fun fromAx =>
      stepImpParseAx2Pure raw ents p7.1 >>= fun toAx =>
      some ({ entityId := ent.entityId, fromId := p4.1, toId := p7.1,
              fromAx2 := fromAx, toAx2 := toAx } : StepImpXformModel)) <;> rfl

private theorem si_scene_pure_eq {raw : List UInt8} {ents : List StepImpEntModel}
    {caps : StepImpSceneCaps} (hMax : raw.length ≤ stepImpMaxLen)
    (hEntMax : ents.length ≤ stepImpMaxEnts) (hCaps : stepImpCapsValid caps) :
    stepImpExtractScenePure raw ents caps =
      siSceneLoopFrom raw ents caps 0 stepImpEmptySceneOut ents.length := by
  unfold stepImpExtractScenePure
  have hCV := hCaps.1; have hCE := hCaps.2.1; have hCF := hCaps.2.2.1
  have hCSh := hCaps.2.2.2.1; have hCSo := hCaps.2.2.2.2.1; have hCX := hCaps.2.2.2.2.2
  simp only [show ¬ (raw.length > stepImpMaxLen) by omega,
    show ¬ (ents.length > stepImpMaxEnts) by omega,
    show ¬ (caps.capVerts > stepImpMaxOut) by omega,
    show ¬ (caps.capEdges > stepImpMaxOut) by omega,
    show ¬ (caps.capFaces > stepImpMaxOut) by omega,
    show ¬ (caps.capShells > stepImpMaxOut) by omega,
    show ¬ (caps.capSolids > stepImpMaxOut) by omega,
    show ¬ (caps.capXforms > stepImpMaxOut) by omega,
    decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  exact si_sceneLoop_eq_from raw ents caps ents.length stepImpEmptySceneOut

/-- 27. [EXPORT 7] `brep_stepimp_extract_scene_wp` -/
public theorem brep_stepimp_extract_scene_wp (Γ : Env)
    (hVert : Γ.Has "brep_stepimp_extract_vert" brepStepimpExtractVertSpec)
    (hSolid : Γ.Has "brep_stepimp_extract_solid" brepStepimpExtractSolidSpec)
    (hShell : Γ.Has "brep_stepimp_extract_shell" brepStepimpExtractShellSpec)
    (hXform : Γ.Has "brep_stepimp_extract_xform" brepStepimpExtractXformSpec) :
    ∀ xs m Q X, brepStepimpExtractSceneSpec xs m Q X →
      Func.wp Γ brep_stepimp_extract_scene.body xs m Q X := by
  dsimp [brep_stepimp_extract_scene]
  rintro ⟨idxPtr, outPtr, ⟨⟩⟩ m Q X hPre
  unfold Func.wp brep_stepimp_extract_scene_body
  rcases hPre with ⟨hBad, hQ⟩ | ⟨bufPtr, entsPtr, raw, ents, ptrs, caps, R, hm, hRo, hPost⟩
  · sym =>
      fsteps_nogrp
      all_goals (ftactic =>
        first
        | exact hQ
        | (exfalso; rcases hBad with h | h
           · exact (by assumption : idxPtr ≠ 0) h
           · exact (by assumption : outPtr ≠ 0) h))
  · have hIdxP := stepImpIdxRo_props hm hRo
    rcases hIdxP with ⟨hIdxNe, hBufNe, hEntsNe, hMax, hEntMax, hL0, hL8, hL16, hL24, _, hEntsM, hSl⟩
    have hRaw := si_scene_raw_props hm
    have hLt64 := si_maxLen_lt; have hEntLt64 := si_maxEnts_lt; have hOutLt64 := si_maxOut_lt
    have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := si_bv64_ofNat_toNat (by omega)
    have hNEq : (BitVec.ofNat 64 ents.length).toNat = ents.length := si_bv64_ofNat_toNat (by omega)
    have hCapOk : ∀ c, c ≤ stepImpMaxOut → ¬ (stepImpMaxOut < (BitVec.ofNat 64 c).toNat) := by
      intro c hc; rw [si_bv64_ofNat_toNat (by omega)]; omega
    have hOutNe := hRaw.hOutNe
    rw [si_scene_pure_eq hMax hEntMax hRaw.hCaps] at hPost
    -- Pass null, idx, and cap<=MAX_OUT checks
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
          have : 67108864 < (BitVec.ofNat 64 raw.length).toNat := by bv_omega
          omega
      ftactic =>
    apply wp_load_ro64 hL24
    sym =>
      fsteps_nogrp
      · ftactic =>
          exfalso; unfold stepImpMaxEnts at hEntMax
          have : 1048576 < (BitVec.ofNat 64 ents.length).toNat := by bv_omega
          omega
      ftactic =>
    have hCapFail : ∀ c, c ≤ stepImpMaxOut → ¬ (1048576 < (BitVec.ofNat 64 c).toNat) := by
      intro c hc; unfold stepImpMaxOut at hc; rw [si_bv64_ofNat_toNat (by omega)]; omega
    apply wp_load_ro64 hRaw.lCapVerts
    sym =>
      fsteps_nogrp
      · ftactic => exfalso; exact hCapFail _ hRaw.hCaps.1 (by bv_omega)
      ftactic =>
    apply wp_load_ro64 hRaw.lCapEdges
    sym =>
      fsteps_nogrp
      · ftactic => exfalso; exact hCapFail _ hRaw.hCaps.2.1 (by bv_omega)
      ftactic =>
    apply wp_load_ro64 hRaw.lCapFaces
    sym =>
      fsteps_nogrp
      · ftactic => exfalso; exact hCapFail _ hRaw.hCaps.2.2.1 (by bv_omega)
      ftactic =>
    apply wp_load_ro64 hRaw.lCapShells
    sym =>
      fsteps_nogrp
      · ftactic => exfalso; exact hCapFail _ hRaw.hCaps.2.2.2.1 (by bv_omega)
      ftactic =>
    apply wp_load_ro64 hRaw.lCapSolids
    sym =>
      fsteps_nogrp
      · ftactic => exfalso; exact hCapFail _ hRaw.hCaps.2.2.2.2.1 (by bv_omega)
      ftactic =>
    apply wp_load_ro64 hRaw.lCapXforms
    sym =>
      fsteps_nogrp
      · ftactic => exfalso; exact hCapFail _ hRaw.hCaps.2.2.2.2.2 (by bv_omega)
      ftactic =>
    -- 6 nested `if (cap_* > 0 && ptr_* == 0)` checks
    have hCheck : ∀ {cap : Nat} {ptr : BitVec 64}, cap ≤ stepImpMaxOut →
        (cap > 0 → ptr ≠ 0#64) → (0 < (BitVec.ofNat 64 cap).toNat) → ptr ≠ 0#64 := by
      intro cap ptr hC hP hGt; apply hP; rw [si_bv64_ofNat_toNat (by omega)] at hGt; exact hGt
    apply wp_join_group (ts := []) (P := fun () m0 => m0 = m)
    · rintro _ ⟨⟩ m0 hm0; rw [hm0]
      apply wp_join_group (ts := []) (P := fun () m0 => m0 = m)
      · rintro _ ⟨⟩ m0 hm0; rw [hm0]
        apply wp_join_group (ts := []) (P := fun () m0 => m0 = m)
        · rintro _ ⟨⟩ m0 hm0; rw [hm0]
          apply wp_join_group (ts := []) (P := fun () m0 => m0 = m)
          · rintro _ ⟨⟩ m0 hm0; rw [hm0]
            apply wp_join_group (ts := []) (P := fun () m0 => m0 = m)
            · rintro _ ⟨⟩ m0 hm0; rw [hm0]
              apply wp_join_group (ts := []) (P := fun () m0 => m0 = m)
              · rintro _ ⟨⟩ m0 hm0; rw [hm0]
                apply wp_scene_zero_counts hm; intro m1 hm1
                have hIdx1 := stepImpIdxRo_props hm1 hRo
                sym => fsteps_nogrp; ftactic =>
                apply wp_load_ro64 hIdx1.2.2.2.2.2.2.2.1
                sym => fsteps_nogrp; ftactic =>
                apply wp_load_ro64 hIdx1.2.2.2.2.2.2.2.2.1
                sym => fsteps_nogrp; ftactic =>
                -- Main loop `while (i < n_ents)`
                floop_inv
                  (inv := fun (iBv, ()) ml => ∃ stL : StepImpSceneOutModel,
                      (StepImpSceneOutAt outPtr ptrs caps stL ⋆ R) ml ∧
                      iBv.toNat ≤ ents.length ∧
                      siSceneLoopFrom raw ents caps 0 stepImpEmptySceneOut ents.length =
                        siSceneLoopFrom raw ents caps iBv.toNat stL (ents.length - iBv.toNat))
                  (μ := fun (iBv, ()) => ents.length - iBv.toNat)
                · fjump
                  exact ⟨stepImpEmptySceneOut, hm1, Nat.zero_le _, by simp⟩
                · rename_i ml hMeas stL hml hiLe hResEq
                  have hEntsL := (stepImpIdxRo_props hml hRo).2.2.2.2.2.2.2.2.2.2.1
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have hiLt : iBv.toNat < ents.length := by
                        have hc : iBv.toNat < ents.length % 2 ^ 64 := by assumption
                        rw [Nat.mod_eq_of_lt (by omega)] at hc; exact hc
                      have hRem : ents.length - iBv.toNat = (ents.length - (iBv.toNat + 1)) +
                        1 := by omega
                      have hiBvEq : BitVec.ofNat 64 iBv.toNat = iBv := by
                        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
                      have hEntFld := si_ent_load_field hEntsL hiLt
                      rw [hiBvEq] at hEntFld
                      have hEntInfo := hEntsL.2 iBv.toNat hiLt
                      have hEntSl := hSl iBv.toNat hiLt
                      have hStepEq : siSceneLoopFrom raw ents caps 0 stepImpEmptySceneOut
                        ents.length =
                          (match stepImpExtractSceneStep raw ents caps (ents[iBv.toNat]'hiLt) stL
                            with
                           | .errCap => .errCap
                           | .errSyntax => .errSyntax
                           | .ok st' => siSceneLoopFrom raw ents caps (iBv.toNat +
                               1) st' (ents.length - (iBv.toNat + 1))) := by
                        rw [hResEq, hRem]; dsimp only [siSceneLoopFrom]; rw [si_ent_getD hiLt]
                      have hKNat :
                        (BitVec.setWidth 64 (BitVec.ofNat 32 (ents[iBv.toNat]'hiLt).kind)).toNat =
                          (ents[iBv.toNat]'hiLt).kind := by
                        rw [si_bv32_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hEntInfo.2.1]
                      have hEidNat :
                        (BitVec.setWidth 64 (BitVec.ofNat 32 (ents[iBv.toNat]'hiLt).entityId)).toNat
                          =
                          (ents[iBv.toNat]'hiLt).entityId := by
                        rw [si_bv32_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hEntInfo.1]
                      have hPoffNat :
                        (BitVec.setWidth 64
                          (BitVec.ofNat 32 (ents[iBv.toNat]'hiLt).payloadOff)).toNat =
                          (ents[iBv.toNat]'hiLt).payloadOff := by
                        rw [si_bv32_zext64_toNat, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt hEntInfo.2.2.1]
                      apply wp_load_ro32 hEntFld.2.1
                      sym => fsteps_nogrp; ftactic =>
                      apply wp_load_ro32 hEntFld.1
                      sym => fsteps_nogrp; ftactic =>
                      apply wp_load_ro32 hEntFld.2.2.1
                      sym => fsteps_nogrp; ftactic =>
                      -- Outer dispatch join -> `i = i + 1; jump loop`
                      apply wp_join_group (ts := [])
                        (P := fun () mN =>
                          ∃ stN, stepImpExtractSceneStep raw ents caps (ents[iBv.toNat]'hiLt) stL =
                            .ok stN ∧
                            (StepImpSceneOutAt outPtr ptrs caps stN ⋆ R) mN)
                      · rintro _ ⟨⟩ mN ⟨stN, hStOk, hmN⟩
                        have hi1Nat : (iBv + (1 : BitVec 64)).toNat = iBv.toNat + 1 := by
                          rw [BitVec.toNat_add]; simp; omega
                        sym =>
                          fsteps_nogrp
                          · ftactic => rw [hi1Nat]; omega
                          · ftactic =>
                            exact ⟨stN, hmN, by rw [hi1Nat]; omega, by rw [hStepEq, hStOk, hi1Nat]⟩
                      · intro Jd hJd
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                            -- `k == VERTEX_POINT (6)`
                            have hK6 : (ents[iBv.toNat]'hiLt).kind = stepImpKVertexPoint := by
                              have h := congrArg BitVec.toNat
                                (by assumption : BitVec.setWidth 64 _ = 6#64)
                              rw [hKNat] at h; exact h
                            have hStDef :=
                              si_step_eq_vert raw ents caps (ents[iBv.toNat]'hiLt) stL hK6
                            apply wp_call_stepimp_extract_vert hVert (by rw [hPoffNat]; omega) hml
                              hRo
                            · intro stN hVOk mN hmN
                              dsimp only [Arg.val] at hVOk; rw [hEidNat, hPoffNat] at hVOk
                              dsimp only [stepImpOkRc]
                              sym => fsteps_nogrp; ftactic =>
                              exact ⟨stN, by rw [hStDef]; exact hVOk, hmN⟩
                            · intro hVCap mN hmN
                              dsimp only [Arg.val] at hVCap; rw [hEidNat, hPoffNat] at hVCap
                              dsimp only [stepImpErrCapRc]
                              sym => fsteps_nogrp; ftactic =>
                              rw [hStepEq, hStDef, hVCap] at hPost; exact hPost mN hmN
                            · intro hVSyn mN hmN
                              dsimp only [Arg.val] at hVSyn; rw [hEidNat, hPoffNat] at hVSyn
                              dsimp only [stepImpErrSyntaxRc]
                              sym => fsteps_nogrp; ftactic =>
                              rw [hStepEq, hStDef, hVSyn] at hPost; exact hPost mN hmN
                          · ftactic =>
                            have hNe6 : (ents[iBv.toNat]'hiLt).kind ≠ stepImpKVertexPoint := by
                              intro h; apply (by assumption : ¬ BitVec.setWidth 64 _ = 6#64)
                              apply BitVec.eq_of_toNat_eq; rw [hKNat]; exact h
                            apply wp_join_group (ts := [])
                              (P := fun () mN =>
                                ∃ stN, stepImpExtractSceneStep raw ents caps (ents[iBv.toNat]'hiLt)
                                  stL = .ok stN ∧
                                  (StepImpSceneOutAt outPtr ptrs caps stN ⋆ R) mN)
                            · rintro _ ⟨⟩ mN hN; exact hJd () mN hN
                            · intro Jd2 hJd2
                              apply wp_join_group (ts := [])
                                (P := fun () mS => mS = ml ∧
                                  ((ents[iBv.toNat]'hiLt).kind = stepImpKManifoldSolidBrep ∨
                                   (ents[iBv.toNat]'hiLt).kind = stepImpKBrepWithVoids))
                              · rintro _ ⟨⟩ mS ⟨hmS, hKSol⟩
                                rw [hmS]
                                have hStDef :=
                                  si_step_eq_solid raw ents caps (ents[iBv.toNat]'hiLt) stL hKSol
                                apply wp_call_stepimp_extract_solid hSolid (by rw [hPoffNat]; omega)
                                  hml hRo
                                · intro stN hSOk mN hmN
                                  dsimp only [Arg.val] at hSOk
                                  rw [hEidNat, hKNat, hPoffNat] at hSOk; dsimp only [stepImpOkRc]
                                  sym => fsteps_nogrp; ftactic =>
                                  exact ⟨stN, by rw [hStDef]; exact hSOk, hmN⟩
                                · intro hSCap mN hmN
                                  dsimp only [Arg.val] at hSCap
                                  rw [hEidNat, hKNat, hPoffNat] at hSCap
                                  dsimp only [stepImpErrCapRc]
                                  sym => fsteps_nogrp; ftactic =>
                                  rw [hStepEq, hStDef, hSCap] at hPost; exact hPost mN hmN
                                · intro hSSyn mN hmN
                                  dsimp only [Arg.val] at hSSyn
                                  rw [hEidNat, hKNat, hPoffNat] at hSSyn
                                  dsimp only [stepImpErrSyntaxRc]
                                  sym => fsteps_nogrp; ftactic =>
                                  rw [hStepEq, hStDef, hSSyn] at hPost; exact hPost mN hmN
                              · intro Jsol hJsol
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                    have hK27 : (ents[iBv.toNat]'hiLt).kind =
                                      stepImpKManifoldSolidBrep := by
                                      have h := congrArg BitVec.toNat
                                        (by assumption : BitVec.setWidth 64 _ = 27#64)
                                      rw [hKNat] at h; exact h
                                    exact ⟨rfl, Or.inl hK27⟩
                                  · ftactic =>
                                    have hK28 : (ents[iBv.toNat]'hiLt).kind =
                                      stepImpKBrepWithVoids := by
                                      have h := congrArg BitVec.toNat
                                        (by assumption : BitVec.setWidth 64 _ = 28#64)
                                      rw [hKNat] at h; exact h
                                    exact ⟨rfl, Or.inr hK28⟩
                                  · ftactic =>
                                    have hNe27 : (ents[iBv.toNat]'hiLt).kind ≠
                                      stepImpKManifoldSolidBrep := by
                                      intro h
                                      apply (by assumption : ¬ BitVec.setWidth 64 _ = 27#64)
                                      apply BitVec.eq_of_toNat_eq; rw [hKNat]; exact h
                                    have hNe28 : (ents[iBv.toNat]'hiLt).kind ≠
                                      stepImpKBrepWithVoids := by
                                      intro h
                                      apply (by assumption : ¬ BitVec.setWidth 64 _ = 28#64)
                                      apply BitVec.eq_of_toNat_eq; rw [hKNat]; exact h
                                    apply wp_join_group (ts := [])
                                      (P := fun () mN =>
                                        ∃ stN, stepImpExtractSceneStep raw ents caps
                                          (ents[iBv.toNat]'hiLt) stL = .ok stN ∧
                                          (StepImpSceneOutAt outPtr ptrs caps stN ⋆ R) mN)
                                    · rintro _ ⟨⟩ mN hN; exact hJd2 () mN hN
                                    · intro Jd3 hJd3
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                          have hK35 : (ents[iBv.toNat]'hiLt).kind =
                                            stepImpKOpenShell := by
                                            have h := congrArg BitVec.toNat
                                              (by assumption : BitVec.setWidth 64 _ = 35#64)
                                            rw [hKNat] at h; exact h
                                          have hStDef : stepImpExtractSceneStep raw ents caps
                                            (ents[iBv.toNat]'hiLt) stL =
                                              stepImpExtractShellPure raw ents caps
                                                (ents[iBv.toNat]'hiLt).entityId
                                                stepImpNoneIdx 1 stL := by
                                            unfold stepImpExtractSceneStep
                                            simp [hK35, stepImpKVertexPoint,
                                              stepImpKManifoldSolidBrep,
                                              stepImpKBrepWithVoids, stepImpKOpenShell]
                                          apply wp_call_stepimp_extract_shell hShell hml hRo
                                          · intro stN hOsOk mN hmN
                                            dsimp only [Arg.val] at hOsOk
                                            rw [hEidNat, show (4294967295#64 : BitVec 64).toNat =
                                              stepImpNoneIdx from rfl,
                                              show (1 : BitVec 64).toNat = 1 from rfl] at hOsOk
                                            dsimp only [stepImpOkRc]
                                            sym => fsteps_nogrp; ftactic =>
                                            exact ⟨stN, by rw [hStDef]; exact hOsOk, hmN⟩
                                          · intro hOsCap mN hmN
                                            dsimp only [Arg.val] at hOsCap
                                            rw [hEidNat, show (4294967295#64 : BitVec 64).toNat =
                                              stepImpNoneIdx from rfl,
                                              show (1 : BitVec 64).toNat = 1 from rfl] at hOsCap
                                            dsimp only [stepImpErrCapRc]
                                            sym => fsteps_nogrp; ftactic =>
                                            rw [hStepEq, hStDef, hOsCap] at hPost
                                            exact hPost mN hmN
                                          · intro hOsSyn mN hmN
                                            dsimp only [Arg.val] at hOsSyn
                                            rw [hEidNat, show (4294967295#64 : BitVec 64).toNat =
                                              stepImpNoneIdx from rfl,
                                              show (1 : BitVec 64).toNat = 1 from rfl] at hOsSyn
                                            dsimp only [stepImpErrSyntaxRc]
                                            sym => fsteps_nogrp; ftactic =>
                                            rw [hStepEq, hStDef, hOsSyn] at hPost
                                            exact hPost mN hmN
                                        · ftactic =>
                                          have hNe35 : (ents[iBv.toNat]'hiLt).kind ≠
                                            stepImpKOpenShell := by
                                            intro h
                                            apply (by assumption : ¬ BitVec.setWidth 64 _ = 35#64)
                                            apply BitVec.eq_of_toNat_eq; rw [hKNat]; exact h
                                          apply wp_join_group (ts := [])
                                            (P := fun () mN =>
                                              ∃ stN, stepImpExtractSceneStep raw ents caps
                                                (ents[iBv.toNat]'hiLt) stL = .ok stN ∧
                                                (StepImpSceneOutAt outPtr ptrs caps stN ⋆ R) mN)
                                          · rintro _ ⟨⟩ mN hN; exact hJd3 () mN hN
                                          · intro Jd4 hJd4
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                have hK29 : (ents[iBv.toNat]'hiLt).kind =
                                                  stepImpKItemDefinedXform := by
                                                  have h := congrArg BitVec.toNat
                                                    (by assumption : BitVec.setWidth 64 _ = 29#64)
                                                  rw [hKNat] at h; exact h
                                                have hStDef := si_step_eq_xform raw ents caps
                                                    (ents[iBv.toNat]'hiLt) stL hK29
                                                apply wp_call_stepimp_extract_xform hXform
                                                  (by rw [hPoffNat]; omega) hml hRo
                                                · intro stN hXOk mN hmN
                                                  dsimp only [Arg.val] at hXOk
                                                  rw [hEidNat, hPoffNat] at hXOk
                                                  dsimp only [stepImpOkRc]
                                                  sym => fsteps_nogrp; ftactic =>
                                                  exact ⟨stN, by rw [hStDef]; exact hXOk, hmN⟩
                                                · intro hXCap mN hmN
                                                  dsimp only [Arg.val] at hXCap
                                                  rw [hEidNat, hPoffNat] at hXCap
                                                  dsimp only [stepImpErrCapRc]
                                                  sym => fsteps_nogrp; ftactic =>
                                                  rw [hStepEq, hStDef, hXCap] at hPost
                                                  exact hPost mN hmN
                                                · intro hXSyn mN hmN
                                                  dsimp only [Arg.val] at hXSyn
                                                  rw [hEidNat, hPoffNat] at hXSyn
                                                  dsimp only [stepImpErrSyntaxRc]
                                                  sym => fsteps_nogrp; ftactic =>
                                                  rw [hStepEq, hStDef, hXSyn] at hPost
                                                  exact hPost mN hmN
                                              · ftactic =>
                                                have hNe29 : (ents[iBv.toNat]'hiLt).kind ≠
                                                  stepImpKItemDefinedXform := by
                                                  intro h
                                                  apply (by assumption : ¬ BitVec.setWidth 64 _ =
                                                    29#64)
                                                  apply BitVec.eq_of_toNat_eq; rw [hKNat]; exact h
                                                have hSkip : stepImpExtractSceneStep raw ents caps
                                                  (ents[iBv.toNat]'hiLt) stL = .ok stL := by
                                                  unfold stepImpExtractSceneStep
                                                  simp [beq_eq_false_iff_ne.mpr hNe6,
                                                    beq_eq_false_iff_ne.mpr hNe27,
                                                    beq_eq_false_iff_ne.mpr hNe28,
                                                      beq_eq_false_iff_ne.mpr hNe35,
                                                    beq_eq_false_iff_ne.mpr hNe29]
                                                exact ⟨stL, hSkip, hml⟩
                    · ftactic =>
                      have hiEq : iBv.toNat = ents.length := by
                        have hc : ¬ iBv.toNat < ents.length % 2 ^ 64 := by assumption
                        rw [Nat.mod_eq_of_lt (by omega)] at hc; omega
                      rw [hiEq, Nat.sub_self] at hResEq; dsimp only [siSceneLoopFrom] at hResEq
                      rw [hResEq] at hPost; exact hPost ml hml
              · intro J6 hJ6
                sym => fsteps_nogrp; ftactic =>
                apply wp_load_ro64 hRaw.lCapXforms
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    apply wp_load_ro64 hRaw.lXformsPtr
                    have hNe := hCheck hRaw.hCaps.2.2.2.2.2 hRaw.hXformsPtr (by bv_omega)
                    sym => fsteps_nogrp; ftactic => rfl
                  · ftactic => rfl
            · intro J5 hJ5
              sym => fsteps_nogrp; ftactic =>
              apply wp_load_ro64 hRaw.lCapSolids
              sym =>
                fsteps_nogrp
                · ftactic =>
                  apply wp_load_ro64 hRaw.lSolidsPtr
                  have hNe := hCheck hRaw.hCaps.2.2.2.2.1 hRaw.hSolidsPtr (by bv_omega)
                  sym => fsteps_nogrp; ftactic => rfl
                · ftactic => rfl
          · intro J4 hJ4
            sym => fsteps_nogrp; ftactic =>
            apply wp_load_ro64 hRaw.lCapShells
            sym =>
              fsteps_nogrp
              · ftactic =>
                apply wp_load_ro64 hRaw.lShellsPtr
                have hNe := hCheck hRaw.hCaps.2.2.2.1 hRaw.hShellsPtr (by bv_omega)
                sym => fsteps_nogrp; ftactic => rfl
              · ftactic => rfl
        · intro J3 hJ3
          sym => fsteps_nogrp; ftactic =>
          apply wp_load_ro64 hRaw.lCapFaces
          sym =>
            fsteps_nogrp
            · ftactic =>
              apply wp_load_ro64 hRaw.lFacesPtr
              have hNe := hCheck hRaw.hCaps.2.2.1 hRaw.hFacesPtr (by bv_omega)
              sym => fsteps_nogrp; ftactic => rfl
            · ftactic => rfl
      · intro J2 hJ2
        sym => fsteps_nogrp; ftactic =>
        apply wp_load_ro64 hRaw.lCapEdges
        sym =>
          fsteps_nogrp
          · ftactic =>
            apply wp_load_ro64 hRaw.lEdgesPtr
            have hNe := hCheck hRaw.hCaps.2.1 hRaw.hEdgesPtr (by bv_omega)
            sym => fsteps_nogrp; ftactic => rfl
          · ftactic => rfl
    · intro J1 hJ1
      sym => fsteps_nogrp; ftactic =>
      apply wp_load_ro64 hRaw.lCapVerts
      sym =>
        fsteps_nogrp
        · ftactic =>
          apply wp_load_ro64 hRaw.lVertsPtr
          have hNe := hCheck hRaw.hCaps.1 hRaw.hVertsPtr (by bv_omega)
          sym => fsteps_nogrp; ftactic => rfl
        · ftactic => rfl

/-! ## 3. Closed `35`-Function `SegCert` (`brepStepImportSegCert`) -/

private theorem has_of_own_si {Γ : Env} (hOwn : Env.Sat Γ brepStepImportSpecs)
    {nm : String} {as rs : List Ty} {sp : Spec as rs}
    (hMem : ({ name := nm, as := as, rs := rs, spec := sp } : SpecEntry) ∈ brepStepImportSpecs)
    (hXF : sp.XFree) : Γ.Has nm sp :=
  hOwn.has (e := ⟨nm, as, rs, sp, false⟩) hMem hXF

/-- Closed `35`-function `SegCert` connecting every function in `brepStepImportMod` to its
Tier-1 functional contract in `brepStepImportSpecs` (`<= std3`, `0 sorry`, `0 maxHeartbeats`). -/
public theorem brepStepImportSegCert :
    SegCert [] brepStepImportMod.fns brepStepImportSpecs := by
  intro Γ _ hOwn
  have hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  have hSkipStr : Γ.Has "brep_stepimp_skip_str" brepStepimpSkipStrSpec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  have hSkipParens : Γ.Has "brep_stepimp_skip_parens" brepStepimpSkipParensSpec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  have hMatch : Γ.Has "brep_stepimp_match_chunk" brepStepimpMatchChunkSpec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  have hU64End : Γ.Has "brep_stepimp_u64_end" brepStepimpU64EndSpec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  have hU64Val : Γ.Has "brep_stepimp_u64_val" brepStepimpU64ValSpec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  have hScanExp : Γ.Has "brep_stepimp_scan_exp" brepStepimpScanExpSpec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  have hScaleS6 : Γ.Has "brep_stepimp_scale_s6" brepStepimpScaleS6Spec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  have hParseFixedInto : Γ.Has "brep_stepimp_parse_fixed_s6_into" brepStepimpParseFixedS6IntoSpec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  have hPackKw : Γ.Has "brep_stepimp_pack_kw" brepStepimpPackKwSpec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  have hKwEnd : Γ.Has "brep_stepimp_kw_end" brepStepimpKwEndSpec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  have hClassGeom : Γ.Has "brep_stepimp_classify_geom_kw" brepStepimpClassifyGeomKwSpec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  have hClassKw : Γ.Has "brep_stepimp_classify_kw" brepStepimpClassifyKwSpec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  have hClassComplex : Γ.Has "brep_stepimp_classify_complex" brepStepimpClassifyComplexSpec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  have hCheckFraming : Γ.Has "brep_stepimp_check_framing" brepStepimpCheckFramingSpec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  have hFind : Γ.Has "brep_stepimp_find_entity" brepStepimpFindEntitySpec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  have hInsertEnt : Γ.Has "brep_stepimp_insert_ent" brepStepimpInsertEntSpec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  have hSkipName : Γ.Has "brep_stepimp_skip_open_name" brepStepimpSkipOpenNameSpec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  have hParseRef : Γ.Has "brep_stepimp_parse_ref" brepStepimpParseRefSpec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  have hParseBool : Γ.Has "brep_stepimp_parse_bool" brepStepimpParseBoolSpec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  have hFindBsp : Γ.Has "brep_stepimp_find_complex_bspline" brepStepimpFindComplexBSplineSpec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  have hPt3 : Γ.Has "brep_stepimp_parse_point3" brepStepimpParsePoint3Spec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  have hAx2 : Γ.Has "brep_stepimp_parse_ax2" brepStepimpParseAx2Spec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  have hSurf : Γ.Has "brep_stepimp_parse_surface" brepStepimpParseSurfaceSpec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  have hEdgeGeom : Γ.Has "brep_stepimp_parse_edge_geom" brepStepimpParseEdgeGeomSpec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  have hEdgeCurve : Γ.Has "brep_stepimp_parse_edge_curve" brepStepimpParseEdgeCurveSpec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  have hLoopEdges : Γ.Has "brep_stepimp_extract_loop_edges" brepStepimpExtractLoopEdgesSpec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  have hFace : Γ.Has "brep_stepimp_extract_face" brepStepimpExtractFaceSpec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  have hShell : Γ.Has "brep_stepimp_extract_shell" brepStepimpExtractShellSpec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  have hVert : Γ.Has "brep_stepimp_extract_vert" brepStepimpExtractVertSpec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  have hSolid : Γ.Has "brep_stepimp_extract_solid" brepStepimpExtractSolidSpec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  have hXform : Γ.Has "brep_stepimp_extract_xform" brepStepimpExtractXformSpec :=
    has_of_own_si hOwn (by simp [brepStepImportSpecs]) (by xfree)
  simp only [TableImpl, brepStepImportMod, brepStepImport_fns, brepStepImportSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_skip_ws_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_skip_str_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_skip_parens_wp Γ hSkipStr hSkipWs⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_match_chunk_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_u64_end_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_u64_val_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_scan_exp_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_scale_s6_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_parse_fixed_s6_into_wp Γ hScanExp hScaleS6⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_parse_fixed_s6_wp Γ hParseFixedInto⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_pack_kw_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_kw_end_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_classify_geom_kw_wp Γ hPackKw⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_classify_kw_wp Γ hClassGeom hPackKw⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_classify_complex_wp Γ hSkipWs hKwEnd hClassKw hPackKw
      hSkipParens⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_check_framing_wp Γ hSkipWs hMatch hKwEnd hSkipParens⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_find_entity_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_insert_ent_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_index_entities_wp Γ hCheckFraming hSkipWs hU64End hU64Val hMatch
      hSkipParens hClassComplex hKwEnd hClassKw hInsertEnt⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_skip_open_name_wp Γ hSkipWs hMatch hSkipStr⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_parse_ref_wp Γ hSkipWs hU64End hU64Val⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_parse_bool_wp Γ hSkipWs⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_find_complex_bspline_wp Γ hSkipWs hKwEnd hPackKw hSkipParens⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_parse_point3_wp Γ hSkipWs hKwEnd hSkipName hMatch
      hParseFixedInto⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_parse_ax2_wp Γ hFind hSkipName hParseRef hPt3 hSkipWs hMatch⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_parse_surface_wp Γ hFind hSkipName hParseRef hAx2 hSkipWs hMatch
      hParseFixedInto hFindBsp hU64End hU64Val⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_parse_edge_geom_wp Γ hFind hSkipName hParseRef hPt3 hAx2 hSkipWs
      hMatch hParseFixedInto hFindBsp hU64End hU64Val⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_parse_edge_curve_wp Γ hFind hSkipName hParseRef hParseBool hPt3
      hSkipWs hMatch hEdgeGeom⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_extract_loop_edges_wp Γ hSkipName hMatch hParseRef hFind hSkipWs
      hParseBool hEdgeCurve⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_extract_face_wp Γ hFind hSkipName hSkipParens hSkipWs hMatch
      hParseRef hParseBool hSurf hLoopEdges⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_extract_shell_wp Γ hFind hSkipName hMatch hParseRef hSkipWs
      hFace⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_extract_vert_wp Γ hSkipName hParseRef hFind hPt3⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_extract_solid_wp Γ hSkipName hParseRef hShell hSkipWs hMatch
      hFind hParseBool⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_extract_xform_wp Γ hSkipName hSkipStr hSkipWs hMatch hParseRef
      hAx2⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepimp_extract_scene_wp Γ hVert hSolid hShell hXform⟩,
    trivial⟩

#assert_std3 brep_stepimp_extract_scene_wp
#assert_std3 brepStepImportSegCert

end LeanQbe.T.Examples.BRep.Proofs
