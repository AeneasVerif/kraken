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
public import LeanQbe.T.Examples.BRep.Proofs.StepImportEdgeCurveWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportSceneLoopFaceWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportSceneFaceShellWp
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
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Tier-1 WP Proof — Shell Extractor (`StepImportSceneShellWp.lean`)

Tier-1 full functional WP proof (`<= std3`, `0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`) for
function `26` (`brep_stepimp_extract_shell`: `CLOSED_SHELL` / `OPEN_SHELL` → `ADVANCED_FACE`s).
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

/-! ## 1. Function 26 (`brep_stepimp_extract_shell_wp`) -/

private def SceneRestShell (outPtr : BitVec 64) (ptrs : StepImpScenePtrs)
    (caps : StepImpSceneCaps) (st : StepImpSceneOutModel) : Mem 64 → Prop :=
  cell64 outPtr ptrs.vertsPtr ⋆
  cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
  cell64 (outPtr + 16#64) (BitVec.ofNat 64 st.verts.length) ⋆
  cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
  cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
  cell64 (outPtr + 40#64) (BitVec.ofNat 64 st.edges.length) ⋆
  cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
  cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
  cell64 (outPtr + 80#64) (BitVec.ofNat 64 caps.capShells) ⋆
  cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
  cell64 (outPtr + 104#64) (BitVec.ofNat 64 caps.capSolids) ⋆
  cell64 (outPtr + 112#64) (BitVec.ofNat 64 st.solids.length) ⋆
  cell64 (outPtr + 120#64) ptrs.xformsPtr ⋆
  cell64 (outPtr + 128#64) (BitVec.ofNat 64 caps.capXforms) ⋆
  cell64 (outPtr + 136#64) (BitVec.ofNat 64 st.xforms.length) ⋆
  StepImpRecArray 32 StepImpVertAt ptrs.vertsPtr st.verts caps.capVerts ⋆
  StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st.edges caps.capEdges ⋆
  StepImpRecArray 128 StepImpFaceAt ptrs.facesPtr st.faces caps.capFaces ⋆
  StepImpRecArray 16 StepImpSolidAt ptrs.solidsPtr st.solids caps.capSolids ⋆
  StepImpRecArray 160 StepImpXformAt ptrs.xformsPtr st.xforms caps.capXforms

/-- Helper committing the 6 `u32` fields of `shells[nsh]` + `out->n_shells = nsh + 1` + `ret 1`. -/
private theorem wp_shell_commit {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {outPtr csBv solBv fvoBv : BitVec 64} {ptrs : StepImpScenePtrs}
    {caps : StepImpSceneCaps} {st st' : StepImpSceneOutModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hLt : st'.shells.length < caps.capShells)
    (hFaceLe : st.faces.length ≤ st'.faces.length)
    (hShEq : st'.shells.length = st.shells.length)
    (hm : (StepImpSceneOutAt outPtr ptrs caps st' ⋆ R) m)
    (hPost : ∀ m',
      (StepImpSceneOutAt outPtr ptrs caps
        { st' with shells := st'.shells ++
            [{ entityId := csBv.toNat, solidIdx := solBv.toNat,
               isVoid := (fvoBv.toNat / 2) % 2, orient := fvoBv.toNat % 2,
               faceStart := st.faces.length, faceCnt := st'.faces.length - st.faces.length }] } ⋆
                 R) m' →
      Q (1, ()) m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var outPtr, Arg.imm 72,
        ())) fun p72 =>
      Expr.load i64 (Arg.var p72.1) fun shPtr =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
        (Arg.var (BitVec.ofNat 64 st.shells.length), Arg.imm 24, ())) fun m0 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var shPtr, Arg.var m0.1,
        ())) fun b0 =>
      Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32) (Arg.var csBv, ())) fun tCs =>
      Expr.store (t := i32) (Arg.var tCs.1) (Arg.var b0.1)
        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
          (Arg.var (BitVec.ofNat 64 st.shells.length), Arg.imm 24, ())) fun m1 =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var shPtr, Arg.var m1.1,
          ())) fun b1 =>
        Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32) (Arg.var solBv, ())) fun tSol =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var b1.1, Arg.imm 4,
          ())) fun p4 =>
        Expr.store (t := i32) (Arg.var tSol.1) (Arg.var p4.1)
          (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
            (Arg.var (BitVec.ofNat 64 st.shells.length), Arg.imm 24, ())) fun m2 =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var shPtr, Arg.var m2.1,
            ())) fun b2 =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.lshr i64) (Arg.var fvoBv, Arg.imm 1,
            ())) fun fv1 =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.and i64) (Arg.var fv1.1, Arg.imm 1,
            ())) fun fv2 =>
          Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32) (Arg.var fv2.1, ())) fun tIv =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var b2.1, Arg.imm 8,
            ())) fun p8 =>
          Expr.store (t := i32) (Arg.var tIv.1) (Arg.var p8.1)
            (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
              (Arg.var (BitVec.ofNat 64 st.shells.length), Arg.imm 24, ())) fun m3 =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var shPtr, Arg.var m3.1,
              ())) fun b3 =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.and i64) (Arg.var fvoBv, Arg.imm 1,
              ())) fun fo1 =>
            Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32) (Arg.var fo1.1, ())) fun tOr =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var b3.1, Arg.imm 12,
              ())) fun p12 =>
            Expr.store (t := i32) (Arg.var tOr.1) (Arg.var p12.1)
              (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
                (Arg.var (BitVec.ofNat 64 st.shells.length), Arg.imm 24, ())) fun m4 =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var shPtr, Arg.var m4.1,
                ())) fun b4 =>
              Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32)
                (Arg.var (BitVec.ofNat 64 st.faces.length), ())) fun tFs =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var b4.1, Arg.imm 16,
                ())) fun p16 =>
              Expr.store (t := i32) (Arg.var tFs.1) (Arg.var p16.1)
                (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
                  (Arg.var (BitVec.ofNat 64 st.shells.length), Arg.imm 24, ())) fun m5 =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var shPtr, Arg.var m5.1,
                  ())) fun b5 =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var outPtr, Arg.imm 64,
                  ())) fun pf =>
                Expr.load i64 (Arg.var pf.1) fun nfNow =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.sub i64)
                  (Arg.var nfNow, Arg.var (BitVec.ofNat 64 st.faces.length), ())) fun nfDiff =>
                Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32) (Arg.var nfDiff.1,
                  ())) fun tFc =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var b5.1, Arg.imm 20,
                  ())) fun p20 =>
                Expr.store (t := i32) (Arg.var tFc.1) (Arg.var p20.1)
                  (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                    (Arg.var (BitVec.ofNat 64 st.shells.length), Arg.imm 1, ())) fun nsh1 =>
                  Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var outPtr, Arg.imm 88,
                    ())) fun p88 =>
                  Expr.store (t := i64) (Arg.var nsh1.1) (Arg.var p88.1)
                    (Expr.ret (Arg.imm 1, ()))))))))) m := by
  have hSc := si_scene_load_props hm
  have hOutLt64 := si_maxOut_lt
  have hSlot := si_slot_ptr_ok hLt hSc.hShellsPtr hSc.hShellsWrap (by decide)
  dsimp only at hSlot
  have hMulEq : ptrs.shellsPtr + BitVec.ofNat 64 st'.shells.length * (24 : BitVec 64) =
      ptrs.shellsPtr + BitVec.ofNat 64 (st'.shells.length * 24) := hSlot.2.2.2
  obtain ⟨mS, mR, hu, hd, ⟨hOutNe, hSep⟩, hmR⟩ := sep_iff.mp hm
  have hAll : (StepImpRecArray 24 StepImpShellAt ptrs.shellsPtr st'.shells caps.capShells ⋆
      (cell64 (outPtr + 64#64) (BitVec.ofNat 64 st'.faces.length) ⋆
       cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
       cell64 (outPtr + 88#64) (BitVec.ofNat 64 st'.shells.length) ⋆
       SceneRestShell outPtr ptrs caps st' ⋆ R)) m := by
    have h1 := sep_iff.mpr ⟨mS, mR, hu, hd, hSep, hmR⟩
    have hD : SceneRestShell outPtr ptrs caps st' =
      (cell64 outPtr ptrs.vertsPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
       cell64 (outPtr + 16#64) (BitVec.ofNat 64 st'.verts.length) ⋆
       cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
         cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
       cell64 (outPtr + 40#64) (BitVec.ofNat 64 st'.edges.length) ⋆
       cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
         cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
       cell64 (outPtr + 80#64) (BitVec.ofNat 64 caps.capShells) ⋆
       cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
         cell64 (outPtr + 104#64) (BitVec.ofNat 64 caps.capSolids) ⋆
       cell64 (outPtr + 112#64) (BitVec.ofNat 64 st'.solids.length) ⋆
       cell64 (outPtr + 120#64) ptrs.xformsPtr ⋆
         cell64 (outPtr + 128#64) (BitVec.ofNat 64 caps.capXforms) ⋆
       cell64 (outPtr + 136#64) (BitVec.ofNat 64 st'.xforms.length) ⋆
       StepImpRecArray 32 StepImpVertAt ptrs.vertsPtr st'.verts caps.capVerts ⋆
       StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st'.edges caps.capEdges ⋆
       StepImpRecArray 128 StepImpFaceAt ptrs.facesPtr st'.faces caps.capFaces ⋆
       StepImpRecArray 16 StepImpSolidAt ptrs.solidsPtr st'.solids caps.capSolids ⋆
       StepImpRecArray 160 StepImpXformAt ptrs.xformsPtr st'.xforms caps.capXforms) := rfl
    rw [hD]; exact sep_cast (by sep_perm!) h1
  obtain ⟨mSh, mRest, huSh, hdSh, hmSh, hmRest⟩ := sep_iff.mp hAll
  have hPop := recArray_pop_slot (by decide) hLt hmSh
  have hmPop : (region (ptrs.shellsPtr + BitVec.ofNat 64 (st'.shells.length * 24)) 24 ⋆
      (StepImpRecList 24 StepImpShellAt ptrs.shellsPtr st'.shells ⋆
       region (ptrs.shellsPtr + BitVec.ofNat 64 ((st'.shells.length + 1) * 24))
         ((caps.capShells - (st'.shells.length + 1)) * 24) ⋆
       cell64 (outPtr + 64#64) (BitVec.ofNat 64 st'.faces.length) ⋆
       cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
       cell64 (outPtr + 88#64) (BitVec.ofNat 64 st'.shells.length) ⋆
       SceneRestShell outPtr ptrs caps st' ⋆ R)) m :=
    sep_cast (by sep_perm!) (sep_iff.mpr ⟨mSh, mRest, huSh, hdSh, hPop, hmRest⟩)
  rcases si_region24_to_6u32 hmPop with ⟨u0, u1, u2, u3, u4, u5, hmC⟩
  clear hm hmPop hAll
  have hmC' : (cell (t := i32) (ptrs.shellsPtr + BitVec.ofNat 64 (st'.shells.length * 24)) u0 ⋆
      cell (t := i32) (ptrs.shellsPtr + BitVec.ofNat 64 (st'.shells.length * 24) + 4#64) u1 ⋆
      cell (t := i32) (ptrs.shellsPtr + BitVec.ofNat 64 (st'.shells.length * 24) + 8#64) u2 ⋆
      cell (t := i32) (ptrs.shellsPtr + BitVec.ofNat 64 (st'.shells.length * 24) + 12#64) u3 ⋆
      cell (t := i32) (ptrs.shellsPtr + BitVec.ofNat 64 (st'.shells.length * 24) + 16#64) u4 ⋆
      cell (t := i32) (ptrs.shellsPtr + BitVec.ofNat 64 (st'.shells.length * 24) + 20#64) u5 ⋆
      cell64 (outPtr + 64#64) (BitVec.ofNat 64 st'.faces.length) ⋆
      cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
      cell64 (outPtr + 88#64) (BitVec.ofNat 64 st'.shells.length) ⋆
      (StepImpRecList 24 StepImpShellAt ptrs.shellsPtr st'.shells ⋆
       region (ptrs.shellsPtr + BitVec.ofNat 64 ((st'.shells.length + 1) * 24))
         ((caps.capShells - (st'.shells.length + 1)) * 24) ⋆
       SceneRestShell outPtr ptrs caps st' ⋆ R)) m := sep_cast (by sep_perm!) hmC
  clear hmC
  rw [← hMulEq] at hmC'
  rw [← hShEq]
  sym => fsteps_nogrp; ftactic =>
  rename_i mS hmS
  rw [hMulEq] at hmS
  have hTrCs : BitVec.setWidth 32 csBv = BitVec.ofNat 32 csBv.toNat := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hTrSol : BitVec.setWidth 32 solBv = BitVec.ofNat 32 solBv.toNat := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hTrIv : BitVec.setWidth 32 ((fvoBv >>> (1 : Nat)) &&& 1#64) =
      BitVec.ofNat 32 ((fvoBv.toNat / 2) % 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    simp [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  have hTrOr : BitVec.setWidth 32 (fvoBv &&& 1#64) = BitVec.ofNat 32 (fvoBv.toNat % 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
    simp [Nat.and_one_is_mod]
  have hTrFs : BitVec.setWidth 32 (BitVec.ofNat 64 st.faces.length) =
      BitVec.ofNat 32 st.faces.length := si_bv64_trunc32_u32 _
  have hCapF := hSc.hCapFaces; have hFLe := hSc.hFacesLe
  have hCapSh := hSc.hCapShells
  have hTrFc : BitVec.setWidth 32 (BitVec.ofNat 64 st'.faces.length -
    BitVec.ofNat 64 st.faces.length) =
      BitVec.ofNat 32 (st'.faces.length - st.faces.length) := by
    have hSub : BitVec.ofNat 64 st'.faces.length - BitVec.ofNat 64 st.faces.length =
        BitVec.ofNat 64 (st'.faces.length - st.faces.length) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      unfold stepImpMaxOut at hCapF; omega
    rw [hSub, si_bv64_trunc32_u32]
  have hAddSh : BitVec.ofNat 64 st'.shells.length + 1#64 =
    BitVec.ofNat 64 (st'.shells.length + 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold stepImpMaxOut at hCapSh; omega
  rw [hTrCs, hTrSol, hTrIv, hTrOr, hTrFs, hTrFc, hAddSh] at hmS
  let shNew : StepImpShellModel :=
    { entityId := csBv.toNat, solidIdx := solBv.toNat,
      isVoid := (fvoBv.toNat / 2) % 2, orient := fvoBv.toNat % 2,
      faceStart := st.faces.length, faceCnt := st'.faces.length - st.faces.length }
  have hShDef : StepImpShellAt (ptrs.shellsPtr + BitVec.ofNat 64 (st'.shells.length * 24)) shNew =
      (cell (t := i32) (ptrs.shellsPtr +
        BitVec.ofNat 64 (st'.shells.length * 24)) (BitVec.ofNat 32 csBv.toNat) ⋆
       cell (t := i32) (ptrs.shellsPtr + BitVec.ofNat 64 (st'.shells.length * 24) +
         4#64) (BitVec.ofNat 32 solBv.toNat) ⋆
       cell (t := i32) (ptrs.shellsPtr + BitVec.ofNat 64 (st'.shells.length * 24) + 8#64)
         (BitVec.ofNat 32 ((fvoBv.toNat / 2) % 2)) ⋆
       cell (t := i32) (ptrs.shellsPtr + BitVec.ofNat 64 (st'.shells.length * 24) + 12#64)
         (BitVec.ofNat 32 (fvoBv.toNat % 2)) ⋆
       cell (t := i32) (ptrs.shellsPtr + BitVec.ofNat 64 (st'.shells.length * 24) + 16#64)
         (BitVec.ofNat 32 st.faces.length) ⋆
       cell (t := i32) (ptrs.shellsPtr + BitVec.ofNat 64 (st'.shells.length * 24) + 20#64)
         (BitVec.ofNat 32 (st'.faces.length - st.faces.length))) := rfl
  obtain ⟨mP, mQ, huP, hdP, hmP, hmQ⟩ := sep_iff.mp
    (by
      have hmS2 : ((StepImpShellAt (ptrs.shellsPtr +
        BitVec.ofNat 64 (st'.shells.length * 24)) shNew ⋆
          (StepImpRecList 24 StepImpShellAt ptrs.shellsPtr st'.shells ⋆
           region (ptrs.shellsPtr + BitVec.ofNat 64 ((st'.shells.length + 1) * 24))
             ((caps.capShells - (st'.shells.length + 1)) * 24))) ⋆
         (cell64 (outPtr + 64#64) (BitVec.ofNat 64 st'.faces.length) ⋆
          cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
          cell64 (outPtr + 88#64) (BitVec.ofNat 64 (st'.shells.length + 1)) ⋆
          SceneRestShell outPtr ptrs caps st' ⋆ R)) mS := by
        rw [hShDef]; exact sep_cast (by sep_perm!) hmS
      exact hmS2)
  have hArr := recArray_push_slot hLt hSc.hCapShells hSc.hShellsPtr hSc.hShellsWrap hmP
  have hComb := sep_iff.mpr ⟨mP, mQ, huP, hdP, hArr, hmQ⟩
  have hD : SceneRestShell outPtr ptrs caps st' =
    (cell64 outPtr ptrs.vertsPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
     cell64 (outPtr + 16#64) (BitVec.ofNat 64 st'.verts.length) ⋆
     cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
       cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
     cell64 (outPtr + 40#64) (BitVec.ofNat 64 st'.edges.length) ⋆
     cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
       cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
     cell64 (outPtr + 80#64) (BitVec.ofNat 64 caps.capShells) ⋆
     cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
       cell64 (outPtr + 104#64) (BitVec.ofNat 64 caps.capSolids) ⋆
     cell64 (outPtr + 112#64) (BitVec.ofNat 64 st'.solids.length) ⋆
     cell64 (outPtr + 120#64) ptrs.xformsPtr ⋆
       cell64 (outPtr + 128#64) (BitVec.ofNat 64 caps.capXforms) ⋆
     cell64 (outPtr + 136#64) (BitVec.ofNat 64 st'.xforms.length) ⋆
     StepImpRecArray 32 StepImpVertAt ptrs.vertsPtr st'.verts caps.capVerts ⋆
     StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st'.edges caps.capEdges ⋆
     StepImpRecArray 128 StepImpFaceAt ptrs.facesPtr st'.faces caps.capFaces ⋆
     StepImpRecArray 16 StepImpSolidAt ptrs.solidsPtr st'.solids caps.capSolids ⋆
     StepImpRecArray 160 StepImpXformAt ptrs.xformsPtr st'.xforms caps.capXforms) := rfl
  have hShLen : ({ st' with shells := st'.shells ++ [shNew] }).shells.length = st'.shells.length +
    1 := by simp
  rw [hD, ← hShLen] at hComb
  obtain ⟨mFinal, mRF, huF, hdF, hmF, hmRF⟩ := sep_iff.mp
    (sep_cast (by sep_perm!) hComb :
      ((cell64 outPtr ptrs.vertsPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
        cell64 (outPtr +
          16#64) (BitVec.ofNat 64 ({ st' with shells := st'.shells ++ [shNew] }).verts.length) ⋆
        cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
          cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
        cell64 (outPtr +
          40#64) (BitVec.ofNat 64 ({ st' with shells := st'.shells ++ [shNew] }).edges.length) ⋆
        cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
          cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
        cell64 (outPtr +
          64#64) (BitVec.ofNat 64 ({ st' with shells := st'.shells ++ [shNew] }).faces.length) ⋆
        cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
          cell64 (outPtr + 80#64) (BitVec.ofNat 64 caps.capShells) ⋆
        cell64 (outPtr +
          88#64) (BitVec.ofNat 64 ({ st' with shells := st'.shells ++ [shNew] }).shells.length) ⋆
        cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
          cell64 (outPtr + 104#64) (BitVec.ofNat 64 caps.capSolids) ⋆
        cell64 (outPtr +
          112#64) (BitVec.ofNat 64 ({ st' with shells := st'.shells ++ [shNew] }).solids.length) ⋆
        cell64 (outPtr + 120#64) ptrs.xformsPtr ⋆
          cell64 (outPtr + 128#64) (BitVec.ofNat 64 caps.capXforms) ⋆
        cell64 (outPtr +
          136#64) (BitVec.ofNat 64 ({ st' with shells := st'.shells ++ [shNew] }).xforms.length) ⋆
        StepImpRecArray 32 StepImpVertAt ptrs.vertsPtr ({ st' with shells := st'.shells ++
          [shNew] }).verts caps.capVerts ⋆
        StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr ({ st' with shells := st'.shells ++
          [shNew] }).edges caps.capEdges ⋆
        StepImpRecArray 128 StepImpFaceAt ptrs.facesPtr ({ st' with shells := st'.shells ++
          [shNew] }).faces caps.capFaces ⋆
        StepImpRecArray 24 StepImpShellAt ptrs.shellsPtr ({ st' with shells := st'.shells ++
          [shNew] }).shells caps.capShells ⋆
        StepImpRecArray 16 StepImpSolidAt ptrs.solidsPtr ({ st' with shells := st'.shells ++
          [shNew] }).solids caps.capSolids ⋆
        StepImpRecArray 160 StepImpXformAt ptrs.xformsPtr ({ st' with shells := st'.shells ++
          [shNew] }).xforms caps.capXforms) ⋆ R) mS)
  exact sep_iff.mpr ⟨mFinal, mRF, huF, hdF, ⟨hOutNe, hmF⟩, hmRF⟩

/-- 26. `brep_stepimp_extract_shell_wp` -/
public theorem brep_stepimp_extract_shell_wp (Γ : Env)
    (hFind : Γ.Has "brep_stepimp_find_entity" brepStepimpFindEntitySpec)
    (hSkipName : Γ.Has "brep_stepimp_skip_open_name" brepStepimpSkipOpenNameSpec)
    (hMatch : Γ.Has "brep_stepimp_match_chunk" brepStepimpMatchChunkSpec)
    (hParseRef : Γ.Has "brep_stepimp_parse_ref" brepStepimpParseRefSpec)
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hFace : Γ.Has "brep_stepimp_extract_face" brepStepimpExtractFaceSpec) :
    ∀ xs m Q X, brepStepimpExtractShellSpec xs m Q X →
      Func.wp Γ brep_stepimp_extract_shell.body xs m Q X := by
  dsimp [brep_stepimp_extract_shell]
  rintro ⟨idxPtr, csBv, solBv, fvoBv, outPtr, ⟨⟩⟩ m Q X
    ⟨bufPtr, entsPtr, raw, ents, ptrs, caps, st, R, hm, hRo, hPost⟩
  unfold Func.wp brep_stepimp_extract_shell_body
  have hIdxP := stepImpIdxRo_props hm hRo
  rcases hIdxP with ⟨_, _, _, hMax, hEntMax, hL0, hL8, hL16, hL24, hBufM, hEntsM, hSl⟩
  have hSc := si_scene_load_props hm
  have hLt64 := si_maxLen_lt; have hEntLt64 := si_maxEnts_lt; have hOutLt64 := si_maxOut_lt
  have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := si_bv64_ofNat_toNat (by omega)
  have hNEq : (BitVec.ofNat 64 ents.length).toNat = ents.length := si_bv64_ofNat_toNat (by omega)
  apply wp_load_ro64 hL0
  sym => fsteps_nogrp; ftactic =>
  apply wp_load_ro64 hL8
  sym => fsteps_nogrp; ftactic =>
  apply wp_load_ro64 hL16
  sym => fsteps_nogrp; ftactic =>
  apply wp_load_ro64 hL24
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_stepimp_find_entity hFind hNEq hEntsM
  dsimp only [Arg.val]
  cases hCsI : stepImpFindEntity ents csBv.toNat with
  | none =>
    dsimp only [stepImpOptOffBv, stepImpErr]
    sym => fsteps_nogrp; ftactic =>
    unfold stepImpExtractShellPure at hPost; simp only [hCsI] at hPost
    exact hPost m (si_scene_to_raw_frame hm)
  | some csI =>
    dsimp only [stepImpOptOffBv]
    have hCsLt := si_findEntity_lt hCsI
    have hCsNe := si_bv64_ofNat_ne_err (Nat.le_of_lt hCsLt)
      (by unfold stepImpMaxEnts stepImpMaxLen at *; omega)
    have hCsFld := si_ent_load_field hEntsM hCsLt
    have hCsInfo := hEntsM.2 csI hCsLt
    have hCsSl := hSl csI hCsLt
    sym => fsteps_nogrp; ftactic =>
    apply wp_join_group (ts := [])
      (P := fun () mK => mK = m ∧
        ((ents[csI]'hCsLt).kind = stepImpKClosedShell ∨ (ents[csI]'hCsLt).kind = stepImpKOpenShell))
    · rintro _ ⟨⟩ mK ⟨hmK, hKindOk⟩
      rw [hmK]
      have hKindF : ((ents[csI]'hCsLt).kind != stepImpKClosedShell &&
          (ents[csI]'hCsLt).kind != stepImpKOpenShell) = false := by
        rcases hKindOk with hk | hk <;> simp [hk]
      sym => fsteps_nogrp; ftactic =>
      apply wp_load_ro64 hSc.lNShells
      sym => fsteps_nogrp; ftactic =>
      apply wp_load_ro64 hSc.lCapShells
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hGe : st.shells.length ≥ caps.capShells := by
            have hc : caps.capShells % 2 ^ 64 ≤ st.shells.length % 2 ^ 64 := by assumption
            have hC := hSc.hCapShells; have hL := hSc.hShellsLe; unfold stepImpMaxOut at hC; omega
          unfold stepImpExtractShellPure at hPost
          simp only [hCsI, si_ent_getD hCsLt, hKindF, Bool.false_eq_true, ↓reduceIte, hGe] at hPost
          exact hPost m (si_scene_to_raw_frame hm)
        · ftactic =>
          have hLtSh : st.shells.length < caps.capShells := by
            have hc : ¬ caps.capShells % 2 ^ 64 ≤ st.shells.length % 2 ^ 64 := by assumption
            have hC := hSc.hCapShells; have hL := hSc.hShellsLe; unfold stepImpMaxOut at hC; omega
          have hNshNat : (BitVec.ofNat 64 st.shells.length).toNat = st.shells.length :=
            si_bv64_ofNat_toNat (by have := hSc.hCapShells; omega)
          apply wp_load_ro64 hSc.lNFaces
          sym => fsteps_nogrp; ftactic =>
          apply wp_load_ro32 hCsFld.2.2.1
          have hCsPoNat : (BitVec.setWidth 64
              (BitVec.ofNat 32 (ents[csI]'hCsLt).payloadOff)).toNat =
              (ents[csI]'hCsLt).payloadOff := by
            rw [si_bv32_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hCsInfo.2.2.1]
          have hCsPoNe := si_bv64_ne_err (by rw [hCsPoNat]; omega) hMax
          sym => fsteps_nogrp; ftactic =>
          apply wp_call_stepimp_skip_open_name hSkipName hLenEq hBufM
            (posBv := BitVec.setWidth 64 (BitVec.ofNat 32 (ents[csI]'hCsLt).payloadOff))
            (Or.inr (by rw [hCsPoNat]; omega))
          rw [ite_eq_right hCsPoNe, hCsPoNat]
          cases hS0 : stepImpSkipOpenName raw (ents[csI]'hCsLt).payloadOff with
          | none =>
            dsimp only [stepImpOptOffBv]
            apply wp_call_stepimp_match_chunk hMatch hLenEq hBufM (posBv := stepImpErr)
            rw [ite_eq_left rfl]; dsimp only [stepImpErr]
            sym => fsteps_nogrp; ftactic =>
            unfold stepImpExtractShellPure at hPost
            simp only [hCsI, si_ent_getD hCsLt, hKindF, Bool.false_eq_true, ↓reduceIte,
              show ¬ (st.shells.length ≥ caps.capShells) by omega, hS0, bind, Option.bind] at hPost
            exact hPost m (si_scene_to_raw_frame hm)
          | some q0 =>
            dsimp only [stepImpOptOffBv]
            have h0b := si_skipOpenName_bounds (by omega) hS0
            have h0ne := si_bv64_ofNat_ne_err h0b.2 hMax
            have h0nat := si_bv64_ofNat_toNat (n := q0) (by omega)
            apply wp_call_stepimp_match_chunk hMatch hLenEq hBufM (posBv := BitVec.ofNat 64 q0)
            rw [ite_eq_right h0ne, h0nat]; dsimp only [Arg.val]
            rw [show (40 : BitVec 64).toNat = 40 from rfl, show (1 : BitVec 64).toNat = 1 from rfl]
            cases hM0 : stepImpMatchChunk raw q0 40 1 with
            | none =>
              dsimp only [stepImpOptOffBv, stepImpErr]
              sym => fsteps_nogrp; ftactic =>
              unfold stepImpExtractShellPure at hPost
              simp only [hCsI, si_ent_getD hCsLt, hKindF, Bool.false_eq_true, ↓reduceIte,
                show ¬ (st.shells.length ≥ caps.capShells) by omega, hS0, hM0, bind,
                  Option.bind] at hPost
              exact hPost m (si_scene_to_raw_frame hm)
            | some p0 =>
              dsimp only [stepImpOptOffBv]
              have hp0b := si_matchChunk_bounds hM0
              have hp0Ne := si_bv64_ofNat_ne_err hp0b.2 hMax
              have hp0Nat := si_bv64_ofNat_toNat (n := p0) (by omega)
              have hShHdrEq : stepImpExtractShellPure raw ents caps csBv.toNat solBv.toNat
                fvoBv.toNat st =
                  (match stepImpExtractShellFacesFuel raw ents caps st.shells.length (raw.length -
                    p0 + 1) p0 st with
                   | .errCap => .errCap
                   | .errSyntax => .errSyntax
                   | .ok st' =>
                     .ok { st' with shells := st'.shells ++
                       [{ entityId := csBv.toNat, solidIdx := solBv.toNat,
                          isVoid := (fvoBv.toNat / 2) % 2, orient := fvoBv.toNat % 2,
                          faceStart := st.faces.length, faceCnt := st'.faces.length -
                            st.faces.length }] }) := by
                unfold stepImpExtractShellPure
                simp only [hCsI, si_ent_getD hCsLt, hKindF, Bool.false_eq_true, ↓reduceIte,
                  show ¬ (st.shells.length ≥ caps.capShells) by omega, hS0, hM0, bind, Option.bind]
                rfl
              rw [hShHdrEq] at hPost
              sym => fsteps_nogrp; ftactic =>
              floop_inv
                (inv := fun (pos, dn, ()) ml =>
                  ∃ (stL : StepImpSceneOutModel) (fuel : Nat),
                    (StepImpSceneOutAt outPtr ptrs caps stL ⋆ R) ml ∧
                    stL.shells.length = st.shells.length ∧ st.faces.length ≤ stL.faces.length ∧
                    pos.toNat ≤ raw.length ∧ (dn = 0 ∨ dn = 1) ∧
                    (dn = 0 → raw.length - pos.toNat + 1 ≤ fuel ∧
                      stepImpExtractShellFacesFuel raw ents caps st.shells.length (raw.length - p0 +
                        1) p0 st =
                        stepImpExtractShellFacesFuel raw ents caps st.shells.length fuel pos.toNat
                          stL) ∧
                    (dn = 1 →
                      stepImpExtractShellFacesFuel raw ents caps st.shells.length (raw.length - p0 +
                        1) p0 st =
                        .ok stL))
                (μ := fun (pos, dn, ()) => (raw.length - pos.toNat) * 2 + (if dn = 0 then 1 else 0))
              · fjump
                refine ⟨st, raw.length - p0 + 1, hm, rfl, Nat.le_refl _,
                  by rw [hp0Nat]; exact hp0b.2, Or.inl rfl,
                  fun _ => ⟨by rw [hp0Nat]; exact Nat.le_refl _, by rw [hp0Nat]⟩,
                  fun h => absurd h (by decide)⟩
              · rename_i ml hMeas stL fuel hml hShLenEq hFGe hPosLe hDn hE0 hE1
                have hBufL := (stepImpIdxRo_props hml hRo).2.2.2.2.2.2.2.2.2.1
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have hd0 : dn = 0 := by assumption
                    obtain ⟨hFuelGe, hResEq⟩ := hE0 hd0
                    cases fuel with
                    | zero => omega
                    | succ fuel' =>
                      have hPosNe := si_bv64_ne_err hPosLe hMax
                      apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufL (posBv :=
                        pos) (Or.inr hPosLe)
                      rw [ite_eq_right hPosNe]
                      cases hRfAf : stepImpParseRef raw pos.toNat with
                      | none =>
                        dsimp only [stepImpOptRefBv]
                        sym => fsteps_nogrp; ftactic =>
                        rw [hResEq, stepImpExtractShellFacesFuel.eq_2] at hPost
                        simp only [hRfAf] at hPost
                        exact hPost ml (si_scene_to_raw_frame hml)
                      | some prAf =>
                        rcases prAf with ⟨afId, pAftAf⟩
                        dsimp only [stepImpOptRefBv]
                        have hAfb := si_parseRef_bounds hPosLe hRfAf
                        have hAfRNe := si_optRef_ne_zero (en := pAftAf) hAfb.1 hAfb.2.1
                        have hAfLo := si_bv64_pack32_lo (en := pAftAf) hAfb.2.1
                        have hAfHi := si_bv64_pack32_shr (en := pAftAf) (id := afId)
                          (by unfold stepImpMaxLen at hMax; omega) hAfb.2.1
                        sym => fsteps_nogrp; ftactic =>
                        apply wp_call_stepimp_extract_face hFace hml hRo
                          (afBv :=
                            ((BitVec.ofNat 64 pAftAf <<< (32 : Nat)) ||| BitVec.ofNat 64 afId) &&&
                              0xFFFFFFFF#64)
                          (shBv := BitVec.ofNat 64 st.shells.length)
                        · intro st1 hFOk m1 hm1
                          rw [hAfLo, hNshNat] at hFOk
                          have hFP := si_extractFace_pres hFOk
                          dsimp only [stepImpOkRc]
                          have hBuf1 := (stepImpIdxRo_props hm1 hRo).2.2.2.2.2.2.2.2.2.1
                          have hSh32 : (32 : BitVec 64) = 32#64 := rfl
                          have hPaNe := si_bv64_ne_err
                            (p := ((BitVec.ofNat 64 pAftAf <<< (32 : Nat)) |||
                              BitVec.ofNat 64 afId) >>> (32 : BitVec 64))
                            (by rw [hSh32, hAfHi]; exact hAfb.2.2.2) hMax
                          sym => fsteps_nogrp; ftactic =>
                          apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf1
                            (posBv := ((BitVec.ofNat 64 pAftAf <<< (32 : Nat)) |||
                              BitVec.ofNat 64 afId) >>> (32 : BitVec 64))
                            (Or.inr (by rw [hSh32, hAfHi]; exact hAfb.2.2.2))
                          rw [ite_eq_right hPaNe, hSh32, hAfHi]
                          cases hWn : stepImpSkipWs raw pAftAf with
                          | none =>
                            dsimp only [stepImpOptOffBv, stepImpErr]
                            sym => fsteps_nogrp; ftactic =>
                            rw [hResEq, stepImpExtractShellFacesFuel.eq_2] at hPost
                            simp only [hRfAf, hFOk, hWn] at hPost
                            exact hPost m1 (si_scene_to_raw_frame hm1)
                          | some pNext =>
                            dsimp only [stepImpOptOffBv]
                            have hWnb := si_skipWs_bounds hAfb.2.2.2 hWn
                            have hWnNe := si_bv64_ofNat_ne_err hWnb.2 hMax
                            have hWnNat := si_bv64_ofNat_toNat (n := pNext) (by omega)
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                have hGeL : pNext ≥ raw.length := by
                                  have hc : raw.length % 2 ^ 64 ≤ pNext % 2 ^ 64 := by assumption
                                  unfold stepImpMaxLen at hMax; omega
                                rw [hResEq, stepImpExtractShellFacesFuel.eq_2] at hPost
                                simp only [hRfAf, hFOk, hWn, hGeL, ↓reduceIte] at hPost
                                exact hPost m1 (si_scene_to_raw_frame hm1)
                              · ftactic =>
                                have hLtL : pNext < raw.length := by
                                  have hc : ¬ raw.length % 2 ^ 64 ≤ pNext % 2 ^ 64 := by assumption
                                  unfold stepImpMaxLen at hMax; omega
                                apply wp_join_group (ts := [i64, i64])
                                  (P := fun (pos', dn', ()) mJ => mJ = m1 ∧
                                    pos'.toNat ≤ raw.length ∧ (dn' = 0 ∨ dn' = 1) ∧
                                    (raw.length - pos'.toNat) * 2 + (if dn' = 0 then 1 else 0) <
                                      (raw.length - pos.toNat) * 2 + 1 ∧
                                    (dn' = 0 → raw.length - pos'.toNat + 1 ≤ fuel' ∧
                                      stepImpExtractShellFacesFuel raw ents caps st.shells.length
                                        (raw.length - p0 + 1) p0 st =
                                        stepImpExtractShellFacesFuel raw ents caps st.shells.length
                                          fuel' pos'.toNat st1) ∧
                                    (dn' = 1 →
                                      stepImpExtractShellFacesFuel raw ents caps st.shells.length
                                        (raw.length - p0 + 1) p0 st =
                                        .ok st1))
                                · rintro _ ⟨pos', dn', ⟨⟩⟩ mJ ⟨hmJ, hpos', hdn', hMLt, hJ0, hJ1⟩
                                  rw [hmJ]
                                  apply hMeas (pos', dn', ()) m1
                                  · dsimp only; simp only [hd0, ↓reduceIte]; exact hMLt
                                  · exact ⟨st1, fuel', hm1, by rw [hFP.2.1]; exact hShLenEq,
                                      by omega, hpos', hdn', hJ0, hJ1⟩
                                · intro Jc hJc
                                  have hLdByte := hBuf1.2 pNext hLtL
                                  sym => fsteps_nogrp; ftactic =>
                                  refine ⟨(raw[pNext]'hLtL).toBitVec, hLdByte, ?_⟩
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                      have h44 : stepImpByteAt raw pNext = 44 := by
                                        have h := congrArg BitVec.toNat
                                          (by assumption : BitVec.setWidth 64 _ = 44)
                                        rw [si_bv64_byte_load] at h; exact h
                                      have hP1Nat : (BitVec.ofNat 64 pNext +
                                        (1 : BitVec 64)).toNat = pNext + 1 := by
                                        rw [BitVec.toNat_add, hWnNat]; simp; omega
                                      refine ⟨rfl, by rw [hP1Nat]; omega, Or.inl hd0,
                                        by simp only [hd0, ↓reduceIte, hP1Nat]; omega,
                                        fun _ => ⟨by rw [hP1Nat]; omega, by
                                          rw [hResEq, stepImpExtractShellFacesFuel.eq_2]
                                          simp only [hRfAf, hFOk, hWn,
                                            show ¬ (pNext ≥ raw.length) by omega,
                                            ↓reduceIte, h44, beq_self_eq_true, hP1Nat]⟩,
                                        fun h => absurd (hd0.symm.trans h) (by decide)⟩
                                    · ftactic =>
                                      have hNe44 : stepImpByteAt raw pNext ≠ 44 := by
                                        intro h; apply (by assumption : ¬ BitVec.setWidth 64 _ = 44)
                                        apply BitVec.eq_of_toNat_eq; rw [si_bv64_byte_load, h]; rfl
                                      refine ⟨(raw[pNext]'hLtL).toBitVec, hLdByte, ?_⟩
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                          have h41 : stepImpByteAt raw pNext = 41 := by
                                            have h := congrArg BitVec.toNat
                                              (by assumption : BitVec.setWidth 64 _ = 41)
                                            rw [si_bv64_byte_load] at h; exact h
                                          have h1Ne0 : (1 : BitVec 64) ≠ 0 := by decide
                                          refine ⟨rfl, by rw [hWnNat]; omega, Or.inr rfl,
                                            by simp only [h1Ne0, ↓reduceIte, hWnNat]; omega,
                                            fun h => absurd h h1Ne0, fun _ => by
                                              rw [hResEq, stepImpExtractShellFacesFuel.eq_2]
                                              simp only [hRfAf, hFOk, hWn,
                                                show ¬ (pNext ≥ raw.length) by omega,
                                                ↓reduceIte, h41, show (41 == 44) = false by decide,
                                                Bool.false_eq_true, beq_self_eq_true]⟩
                                        · ftactic =>
                                          have hNe41 : stepImpByteAt raw pNext ≠ 41 := by
                                            intro h
                                            apply (by assumption : ¬ BitVec.setWidth 64 _ = 41)
                                            apply BitVec.eq_of_toNat_eq; rw [si_bv64_byte_load, h]
                                            rfl
                                          rw [hResEq, stepImpExtractShellFacesFuel.eq_2] at hPost
                                          simp only [hRfAf, hFOk, hWn,
                                            show ¬ (pNext ≥ raw.length) by omega,
                                            ↓reduceIte, beq_eq_false_iff_ne.mpr hNe44,
                                            beq_eq_false_iff_ne.mpr hNe41,
                                              Bool.false_eq_true] at hPost
                                          exact hPost m1 (si_scene_to_raw_frame hm1)
                        · intro hFCap m1 hm1
                          rw [hAfLo, hNshNat] at hFCap
                          dsimp only [stepImpErrCapRc]
                          sym => fsteps_nogrp; ftactic =>
                          rw [hResEq, stepImpExtractShellFacesFuel.eq_2] at hPost
                          simp only [hRfAf, hFCap] at hPost; exact hPost m1 hm1
                        · intro hFSyn m1 hm1
                          rw [hAfLo, hNshNat] at hFSyn
                          dsimp only [stepImpErrSyntaxRc]
                          sym => fsteps_nogrp; ftactic =>
                          rw [hResEq, stepImpExtractShellFacesFuel.eq_2] at hPost
                          simp only [hRfAf, hFSyn] at hPost; exact hPost m1 hm1
                  · ftactic =>
                    have hd1 : dn = 1 := by
                      rcases hDn with h0 | h1
                      · exfalso; exact (by assumption : dn ≠ 0) h0
                      · exact h1
                    have hOk := hE1 hd1
                    rw [hOk] at hPost
                    exact wp_shell_commit (by omega) hFGe hShLenEq hml hPost
    · intro Jk hJk
      sym => fsteps_nogrp; ftactic =>
      apply wp_load_ro32 hCsFld.2.1
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hNe25 : (ents[csI]'hCsLt).kind ≠ stepImpKClosedShell := by
            intro h; apply (by assumption : ¬ BitVec.ofNat 32 _ = 25); rw [h]; rfl
          apply wp_load_ro32 hCsFld.2.1
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hNe35 : (ents[csI]'hCsLt).kind ≠ stepImpKOpenShell := by
                intro h; apply (by assumption : ¬ BitVec.ofNat 32 _ = 35); rw [h]; rfl
              have hBadK : ((ents[csI]'hCsLt).kind != stepImpKClosedShell &&
                  (ents[csI]'hCsLt).kind != stepImpKOpenShell) = true := by simp [hNe25, hNe35]
              unfold stepImpExtractShellPure at hPost
              dsimp only at hPost; rw [hCsI] at hPost; dsimp only at hPost
              rw [si_ent_getD hCsLt, hBadK] at hPost; simp only [↓reduceIte] at hPost
              exact hPost m (si_scene_to_raw_frame hm)
            · ftactic =>
              have hEq35 : (ents[csI]'hCsLt).kind = stepImpKOpenShell := by
                have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 32 _ = 35)
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hCsInfo.2.1] at h; exact h
              exact ⟨rfl, Or.inr hEq35⟩
        · ftactic =>
          have hEq25 : (ents[csI]'hCsLt).kind = stepImpKClosedShell := by
            have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 32 _ = 25)
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hCsInfo.2.1] at h; exact h
          exact ⟨rfl, Or.inl hEq25⟩

public theorem wp_call_stepimp_extract_shell {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aIdx aCs aSol aFvo aOut : Arg Val i64}
      {idxPtr csBv solBv fvoBv outPtr bufPtr entsPtr : BitVec 64}
    {raw : List UInt8} {ents : List StepImpEntModel}
    {ptrs : StepImpScenePtrs} {caps : StepImpSceneCaps} {st : StepImpSceneOutModel}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_extract_shell" brepStepimpExtractShellSpec)
    (hm : (StepImpSceneOutAt outPtr ptrs caps st ⋆ R) m)
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR)
    (h1 : aIdx.val = idxPtr := by rfl) (h2 : aCs.val = csBv := by rfl)
    (h3 : aSol.val = solBv := by rfl) (h4 : aFvo.val = fvoBv := by rfl)
    (h5 : aOut.val = outPtr := by rfl)
    (hkOk : ∀ st', stepImpExtractShellPure raw ents caps csBv.toNat solBv.toNat fvoBv.toNat st =
      .ok st' →
      ∀ m', (StepImpSceneOutAt outPtr ptrs caps st' ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 stepImpOkRc, PUnit.unit)) m')
    (hkCap : stepImpExtractShellPure raw ents caps csBv.toNat solBv.toNat fvoBv.toNat st = .errCap →
      ∀ m', (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 stepImpErrCapRc, PUnit.unit)) m')
    (hkSyn : stepImpExtractShellPure raw ents caps csBv.toNat solBv.toNat fvoBv.toNat st =
      .errSyntax →
      ∀ m', (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 stepImpErrSyntaxRc, PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_stepimp_extract_shell" (aIdx, aCs, aSol, aFvo, aOut, PUnit.unit) k) m := by
  cases hR : stepImpExtractShellPure raw ents caps csBv.toNat solBv.toNat fvoBv.toNat st with
  | ok st' =>
    refine ⟨fun res m' => res.1 = BitVec.ofNat 64 stepImpOkRc ∧
      (StepImpSceneOutAt outPtr ptrs caps st' ⋆ R) m',
      X, ?_, fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; rw [hr]; exact hkOk st' hR m' hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpExtractShellSpec, vals]; rw [h1, h2, h3, h4, h5]
    refine ⟨bufPtr, entsPtr, raw, ents, ptrs, caps, st, R, hm, hRo, ?_⟩
    rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩
  | errCap =>
    refine ⟨fun res m' => res.1 = BitVec.ofNat 64 stepImpErrCapRc ∧
      (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m',
      X, ?_, fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; rw [hr]; exact hkCap hR m' hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpExtractShellSpec, vals]; rw [h1, h2, h3, h4, h5]
    refine ⟨bufPtr, entsPtr, raw, ents, ptrs, caps, st, R, hm, hRo, ?_⟩
    rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩
  | errSyntax =>
    refine ⟨fun res m' => res.1 = BitVec.ofNat 64 stepImpErrSyntaxRc ∧
      (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m',
      X, ?_, fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; rw [hr]; exact hkSyn hR m' hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpExtractShellSpec, vals]; rw [h1, h2, h3, h4, h5]
    refine ⟨bufPtr, entsPtr, raw, ents, ptrs, caps, st, R, hm, hRo, ?_⟩
    rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩

#assert_std3 brep_stepimp_extract_shell_wp
#assert_std3 wp_call_stepimp_extract_shell

end LeanQbe.T.Examples.BRep.Proofs
