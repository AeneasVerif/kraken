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
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformShellHelpers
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
# FrameCalc V2.10 Shell Transform WP Proofs (`11`–`12`) for Stage P2
  (`BRep/Proofs/VKernelAnalyticXformShellWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 450` lines) Tier-1 total-
correctness WP proofs for Functions `11`–`12` plus reusable shell-struct separation helpers:
11. `vkax_xform_shell_geom_wp`
12. `vkax_xform_shell_wp` (**[EXPORT 4]**)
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

/-! ## 1. Store Constructors & Loop Helpers for `brep_vkax_xform_shell_geom` -/

private theorem vkax_w64_s {a w : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a w ⋆ P) m) : ((fun mx => ∃ v, cell64 a v mx) ⋆ P) m :=
  vkax_sep_weaken_l' h fun _ c => ⟨w, c⟩

private theorem vkax_w32_s {a : BitVec 64} {w : BitVec 32} {P : Mem 64 → Prop} {m : Mem 64}
    (h : (cell (t := i32) a w ⋆ P) m) : ((fun mx => ∃ v, cell (t := i32) a v mx) ⋆ P) m :=
  vkax_sep_weaken_l' h fun _ c => ⟨w, c⟩


private theorem vkax_stepVertAt_of_stores {p : BitVec 64} {v : VkabStepVertModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hid : v.geomVertId < 2 ^ 64)
    (h : (cell64 p (BitVec.ofNat 64 v.geomVertId) ⋆ VkaxStepVec3At (p + 8#64) v.pt ⋆ R) m) :
    (VkaxStepVertAt p v ⋆ R) m := by
  obtain ⟨m1, m2, u, d, h1, h2⟩ := sep_iff.mp
    (fperm% h : ((cell64 p (BitVec.ofNat 64 v.geomVertId) ⋆ VkaxStepVec3At (p + 8#64) v.pt) ⋆ R) m)
  exact sep_iff.mpr ⟨m1, m2, u, d, ⟨hid, h1⟩, h2⟩

private theorem vkax_stepCtrlPtAt_of_stores {p : BitVec 64} {c : VkabStepCtrlPtModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hw : c.wS < 2 ^ 64)
    (h : (VkaxStepVec3At p c.pt ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 c.wS) ⋆ R) m) :
    (VkaxStepCtrlPtAt p c ⋆ R) m := by
  obtain ⟨m1, m2, u, d, h1, h2⟩ := sep_iff.mp
    (fperm% h : ((VkaxStepVec3At p c.pt ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 c.wS)) ⋆ R) m)
  exact sep_iff.mpr ⟨m1, m2, u, d, ⟨hw, h1⟩, h2⟩

private theorem vkax_stepKnotAt_of_stores {p : BitVec 64} {k : VkabStepKnotModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hu : vkabInI64 k.uS) (hm : k.mult < 2 ^ 64)
    (h : (cell64 p (BitVec.ofInt 64 k.uS) ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 k.mult) ⋆ R) m) :
    (VkaxStepKnotAt p k ⋆ R) m := by
  obtain ⟨m1, m2, u, d, h1, h2⟩ := sep_iff.mp
    (fperm% h : ((cell64 p _ ⋆ cell64 (p + 8#64) _) ⋆ R) m)
  exact sep_iff.mpr ⟨m1, m2, u, d, ⟨hu, hm, h1⟩, h2⟩

private theorem vkax_stepPt2At_of_stores {p : BitVec 64} {pt : VkabStepPt2Model}
    {R : Mem 64 → Prop} {m : Mem 64} (hu : vkabInI64 pt.uS) (hv : vkabInI64 pt.vS)
    (h : (cell64 p (BitVec.ofInt 64 pt.uS) ⋆ cell64 (p + 8#64) (BitVec.ofInt 64 pt.vS) ⋆ R) m) :
    (VkaxStepPt2At p pt ⋆ R) m := by
  obtain ⟨m1, m2, u, d, h1, h2⟩ := sep_iff.mp
    (fperm% h : ((cell64 p _ ⋆ cell64 (p + 8#64) _) ⋆ R) m)
  exact sep_iff.mpr ⟨m1, m2, u, d, ⟨hu, hv, h1⟩, h2⟩

private theorem vkax_stepPcurveAt_of_stores {p : BitVec 64} {pc : VkabStepPcurveModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h0 : pc.faceId < 2 ^ 32) (h1 : pc.deg < 2 ^ 32) (h2 : pc.ptStart < 2 ^ 32)
    (h3 : pc.ptCnt < 2 ^ 32) (h4 : pc.knotStart < 2 ^ 32) (h5 : pc.knotCnt < 2 ^ 32)
    (h : (cell (t := i32) p (BitVec.ofNat 32 pc.faceId) ⋆
          cell (t := i32) (p + 4#64) (BitVec.ofNat 32 pc.deg) ⋆
          cell (t := i32) (p + 8#64) (BitVec.ofNat 32 pc.ptStart) ⋆
          cell (t := i32) (p + 12#64) (BitVec.ofNat 32 pc.ptCnt) ⋆
          cell (t := i32) (p + 16#64) (BitVec.ofNat 32 pc.knotStart) ⋆
          cell (t := i32) (p + 20#64) (BitVec.ofNat 32 pc.knotCnt) ⋆
          cell64 (p + 24#64) 0#64 ⋆ R) m) :
    (VkaxStepPcurveAt p pc ⋆ R) m := by
  obtain ⟨m1, m2, u, d, hm1, hm2⟩ := sep_iff.mp
    (fperm% h : ((cell (t := i32) p _ ⋆ cell (t := i32) (p + 4#64) _ ⋆
      cell (t := i32) (p + 8#64) _ ⋆ cell (t := i32) (p + 12#64) _ ⋆
      cell (t := i32) (p + 16#64) _ ⋆ cell (t := i32) (p + 20#64) _ ⋆
      cell64 (p + 24#64) 0#64) ⋆ R) m)
  exact sep_iff.mpr ⟨m1, m2, u, d, ⟨h0, h1, h2, h3, h4, h5, hm1⟩, hm2⟩

public theorem vkax_stepEdgeAt_of_stores {p : BitVec 64} {ed : VkabStepEdgeModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h0 : ed.geomEdgeId < 2 ^ 32) (h1 : ed.curveKind < 2 ^ 32) (h2 : ed.vStart < 2 ^ 32)
    (h3 : ed.vEnd < 2 ^ 32) (h4 : ed.hePos < 2 ^ 32) (h5 : ed.heNeg < 2 ^ 32)
    (h6 : ed.bsDeg < 2 ^ 32) (h7 : ed.bsCtrlSt < 2 ^ 32) (h8 : ed.bsCtrlCnt < 2 ^ 32)
    (h9 : ed.bsKnotSt < 2 ^ 32) (h10 : ed.bsKnotCnt < 2 ^ 32)
    (h11 : ed.pcStart < 2 ^ 32) (h12 : ed.pcCnt < 2 ^ 32)
    (h13 : ed.param0S < 2 ^ 64) (h14 : ed.param1S < 2 ^ 64)
    (h : (cell (t := i32) p (BitVec.ofNat 32 ed.geomEdgeId) ⋆
          cell (t := i32) (p + 4#64) (BitVec.ofNat 32 ed.curveKind) ⋆
          cell (t := i32) (p + 8#64) (BitVec.ofNat 32 ed.vStart) ⋆
          cell (t := i32) (p + 12#64) (BitVec.ofNat 32 ed.vEnd) ⋆
          cell (t := i32) (p + 16#64) (BitVec.ofNat 32 ed.hePos) ⋆
          cell (t := i32) (p + 20#64) (BitVec.ofNat 32 ed.heNeg) ⋆
          cell (t := i32) (p + 24#64) (BitVec.ofNat 32 ed.bsDeg) ⋆
          cell (t := i32) (p + 28#64) (BitVec.ofNat 32 ed.bsCtrlSt) ⋆
          cell (t := i32) (p + 32#64) (BitVec.ofNat 32 ed.bsCtrlCnt) ⋆
          cell (t := i32) (p + 36#64) (BitVec.ofNat 32 ed.bsKnotSt) ⋆
          cell (t := i32) (p + 40#64) (BitVec.ofNat 32 ed.bsKnotCnt) ⋆
          cell (t := i32) (p + 44#64) (BitVec.ofNat 32 ed.pcStart) ⋆
          cell (t := i32) (p + 48#64) (BitVec.ofNat 32 ed.pcCnt) ⋆
          cell (t := i32) (p + 52#64) 0#32 ⋆
          VkaxStepVec3At (p + 56#64) ed.frame.orig ⋆
          VkaxStepVec3At (p + 80#64) ed.frame.ax ⋆
          VkaxStepVec3At (p + 104#64) ed.frame.refDir ⋆
          cell64 (p + 128#64) (BitVec.ofNat 64 ed.param0S) ⋆
          cell64 (p + 136#64) (BitVec.ofNat 64 ed.param1S) ⋆ R) m) :
    (VkaxStepEdgeAt p ed ⋆ R) m := by
  have hFr : (cell (t := i32) p (BitVec.ofNat 32 ed.geomEdgeId) ⋆
      cell (t := i32) (p + 4#64) (BitVec.ofNat 32 ed.curveKind) ⋆
      cell (t := i32) (p + 8#64) (BitVec.ofNat 32 ed.vStart) ⋆
      cell (t := i32) (p + 12#64) (BitVec.ofNat 32 ed.vEnd) ⋆
      cell (t := i32) (p + 16#64) (BitVec.ofNat 32 ed.hePos) ⋆
      cell (t := i32) (p + 20#64) (BitVec.ofNat 32 ed.heNeg) ⋆
      cell (t := i32) (p + 24#64) (BitVec.ofNat 32 ed.bsDeg) ⋆
      cell (t := i32) (p + 28#64) (BitVec.ofNat 32 ed.bsCtrlSt) ⋆
      cell (t := i32) (p + 32#64) (BitVec.ofNat 32 ed.bsCtrlCnt) ⋆
      cell (t := i32) (p + 36#64) (BitVec.ofNat 32 ed.bsKnotSt) ⋆
      cell (t := i32) (p + 40#64) (BitVec.ofNat 32 ed.bsKnotCnt) ⋆
      cell (t := i32) (p + 44#64) (BitVec.ofNat 32 ed.pcStart) ⋆
      cell (t := i32) (p + 48#64) (BitVec.ofNat 32 ed.pcCnt) ⋆
      cell (t := i32) (p + 52#64) 0#32 ⋆
      VkaxStepFrameAt (p + 56#64) ed.frame ⋆
      cell64 (p + 128#64) (BitVec.ofNat 64 ed.param0S) ⋆
      cell64 (p + 136#64) (BitVec.ofNat 64 ed.param1S) ⋆ R) m := by
    unfold VkaxStepFrameAt
    rw [show p + 56#64 + 24#64 = p + 80#64 by rw [BitVec.add_assoc]; rfl,
        show p + 56#64 + 48#64 = p + 104#64 by rw [BitVec.add_assoc]; rfl]
    fperm h
  obtain ⟨m1, m2, u, d, hm1, hm2⟩ := sep_iff.mp
    (fperm% hFr : ((cell (t := i32) p _ ⋆ cell (t := i32) (p + 4#64) _ ⋆
      cell (t := i32) (p + 8#64) _ ⋆ cell (t := i32) (p + 12#64) _ ⋆
      cell (t := i32) (p + 16#64) _ ⋆ cell (t := i32) (p + 20#64) _ ⋆
      cell (t := i32) (p + 24#64) _ ⋆ cell (t := i32) (p + 28#64) _ ⋆
      cell (t := i32) (p + 32#64) _ ⋆ cell (t := i32) (p + 36#64) _ ⋆
      cell (t := i32) (p + 40#64) _ ⋆ cell (t := i32) (p + 44#64) _ ⋆
      cell (t := i32) (p + 48#64) _ ⋆ cell (t := i32) (p + 52#64) 0#32 ⋆
      VkaxStepFrameAt (p + 56#64) ed.frame ⋆
      cell64 (p + 128#64) _ ⋆ cell64 (p + 136#64) _) ⋆ R) m)
  exact sep_iff.mpr ⟨m1, m2, u, d,
    ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hm1⟩, hm2⟩

private theorem vkax_wp_geom_loop_verts {Γ : Env}
    (hPt : Γ.Has "brep_vkax_xform_step_pt" vkaxXformStepPtSpec)
    {Q : Post [i64]} {X : XPost} {m mR0 : Mem 64} {Rest : Mem 64 → Prop}
    {mat : VkaxMat3Model} {sh : VkabShellModel} {inP outP : VkaxShellPtrs} {outC : VkaxShellCaps}
    {matPtr hdrPtr inBPtr outBPtr csBv : BitVec 64} {cs : Int} {k : Expr Val Cont [i64]}
    (hMatOk : VkaxRigidMatOk mat) (hnvMax : sh.hdr.nVerts ≤ vkabMaxCount)
    (hnvLen : sh.verts.length = sh.hdr.nVerts) (hvCap : sh.hdr.nVerts ≤ outC.vertsCap)
    (hcsLo : 0 < cs) (hcsHi : cs ≤ 1000000) (hcsI : csBv.toInt = cs)
    (hMatRo0 : VkaxMat3RoAt matPtr mat mR0)
    (lhNV : loadVal mR0 i64 hdrPtr = some (BitVec.ofNat 64 sh.hdr.nVerts))
    (liV : loadVal mR0 i64 inBPtr = some inP.verts)
    (loV : loadVal mR0 i64 outBPtr = some outP.verts)
    (hiV : ∀ (i : Nat) (hi : i < sh.verts.length),
      (sh.verts[i]'hi).geomVertId < 2 ^ 64 ∧
      loadVal mR0 i64 (inP.verts + BitVec.ofNat 64 (32 * i)) =
        some (BitVec.ofNat 64 (sh.verts[i]'hi).geomVertId) ∧
      VkaxStepVec3RoAt (inP.verts + BitVec.ofNat 64 (32 * i) + 8#64) (sh.verts[i]'hi).pt mR0)
    (hMem : (VkaxArraySlots 4 outP.verts outC.vertsCap ⋆ Rest ⋆ Eq mR0) m)
    (hFail : ∀ rc m', rc ≠ 1#64 → (¬ ∀ v ∈ sh.verts, VkaxXformStepPtOk mat v.pt cs) →
      (VkaxArraySlots 4 outP.verts outC.vertsCap ⋆ Rest ⋆ Eq mR0) m' → Q (rc, ()) m')
    (hk : ∀ m', (∀ v ∈ sh.verts, VkaxXformStepPtOk mat v.pt cs) →
      (VkaxArrayAt 32 VkaxStepVertAt outP.verts
        (sh.verts.map fun v => { v with pt := vkaxXformStepPt mat v.pt cs }) ⋆
       VkaxArraySlots 4 (outP.verts + BitVec.ofNat 64 (32 * sh.verts.length))
        (outC.vertsCap - sh.verts.length) ⋆ Rest ⋆ Eq mR0) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun (pi : Tup Val [i64]) =>
          Expr.load i64 (Arg.var hdrPtr) fun nv =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                      args := (Arg.var pi.fst, Arg.var nv, ()) } fun c1 =>
          Expr.jnz (Arg.var c1.fst)
            (Expr.load i64 (Arg.var outBPtr) fun oV =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var pi.fst, Arg.imm 32, ()) } fun oM =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var oV, Arg.var oM.fst, ()) } fun oP =>
             Expr.load i64 (Arg.var inBPtr) fun iV =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var pi.fst, Arg.imm 32, ()) } fun iM =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var iV, Arg.var iM.fst, ()) } fun iP =>
             Expr.load i64 (Arg.var iP.fst) fun vid =>
             Expr.store (t := i64) (Arg.var vid) (Arg.var oP.fst)
             (Expr.load i64 (Arg.var inBPtr) fun iV2 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var pi.fst, Arg.imm 32, ()) } fun iM2 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var iV2, Arg.var iM2.fst, ()) } fun iP2 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var iP2.fst, Arg.imm 8, ()) } fun iPt =>
              Expr.load i64 (Arg.var outBPtr) fun oV2 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var pi.fst, Arg.imm 32, ()) } fun oM2 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var oV2, Arg.var oM2.fst, ()) } fun oP2 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var oP2.fst, Arg.imm 8, ()) } fun oPt =>
              Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkax_xform_step_pt"
                (Arg.var matPtr, Arg.var iPt.fst, Arg.var csBv, Arg.var oPt.fst, ()) fun rc =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                          args := (Arg.var rc.fst, Arg.imm 1, ()) } fun c2 =>
              Expr.jnz (Arg.var c2.fst) (Expr.ret (Arg.var rc.fst, ()))
                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var pi.fst, Arg.imm 1, ()) } fun i1 =>
                 Expr.jump Js.fst (Arg.var i1.fst, ())))) k) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m := by
  let fV : VkabStepVertModel → VkabStepVertModel :=
    fun v => { v with pt := vkaxXformStepPt mat v.pt cs }
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ sh.verts.length ∧
      (∀ (j : Nat) (hj : j < sh.verts.length), j < i.toNat →
        VkaxXformStepPtOk mat (sh.verts[j]'hj).pt cs) ∧
      (VkaxArrayAt 32 VkaxStepVertAt outP.verts ((sh.verts.take i.toNat).map fV) ⋆
       VkaxArraySlots 4 (outP.verts + BitVec.ofNat 64 (32 * i.toNat)) (outC.vertsCap - i.toNat) ⋆
       Rest ⋆ Eq mR0) ml)
    (μ := fun (i, ()) => sh.verts.length - i.toNat)
  · fjump
    have h0n : (0 : BitVec 64).toNat = 0 := rfl
    refine ⟨by rw [h0n]; exact Nat.zero_le _, fun _ _ hj => by rw [h0n] at hj; omega, ?_⟩
    rw [h0n]; simp only [List.take_zero, List.map_nil, VkaxArrayAt, Nat.mul_zero, Nat.sub_zero]
    rw [show outP.verts + BitVec.ofNat 64 0 = outP.verts by simp]; fperm hMem
  rename_i ml1 hIH1 hi1Le hVPrev hml1
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml1) lhNV)
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [wp_jnz]; refine ⟨fun hLt1 => ?_, fun hGe1 => ?_⟩
  · dsimp only [Arg.val] at hLt1
    rw [BitVec.ult_eq_decide, decide_eq_true_iff,
        vkax_bv64_ofNat_toNat (by unfold vkabMaxCount at hnvMax; omega)] at hLt1
    have hiLt : i.toNat < sh.verts.length := hnvLen.symm ▸ hLt1
    have hiCap : i.toNat < outC.vertsCap := by omega
    have hiM := vkax_bv64_mul_stride_var i 32 (by decide)
    rcases hiV i.toNat hiLt with ⟨hid64, lid0, hptRo0⟩
    rw [vkax_arraySlots_cons_at 4 outP.verts hiCap, vkax_word64Slots_4_split_1_3] at hml1
    obtain ⟨w0, hml1'⟩ := vkax_sep_ex_l'
      (fperm% hml1 : ((fun mx => ∃ w, cell64 (outP.verts + BitVec.ofNat 64 (32 * i.toNat)) w mx) ⋆
        _) ml1)
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml1') loV)
    apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (i * 32 : BitVec 64) = i * 32#64 from rfl, hiM]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml1') liV)
    apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (i * 32 : BitVec 64) = i * 32#64 from rfl, hiM]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml1') lid0)
    refine vkax_wp_store64_cell
      (fperm% hml1' : (cell64 (outP.verts + BitVec.ofNat 64 (32 * i.toNat)) w0 ⋆ _) ml1)
      fun m1 hm1 => ?_
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hm1) liV)
    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (i * 32 : BitVec 64) = i * 32#64 from rfl, hiM,
        show (inP.verts + BitVec.ofNat 64 (32 * i.toNat) + 8 : BitVec 64) =
          inP.verts + BitVec.ofNat 64 (32 * i.toNat) + 8#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hm1) loV)
    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (i * 32 : BitVec 64) = i * 32#64 from rfl, hiM,
        show (outP.verts + BitVec.ofNat 64 (32 * i.toNat) + 8 : BitVec 64) =
          outP.verts + BitVec.ofNat 64 (32 * i.toNat) + 8#64 from rfl]
    apply wp_call_of_spec; apply hPt; dsimp only [vals, Arg.val, vkaxXformStepPtSpec]
    refine ⟨mat, (sh.verts[i.toNat]'hiLt).pt, _, hMatOk, by rw [hcsI]; omega, by rw [hcsI]; omega,
      by fperm hm1, by intro mF hmF; exact
        ⟨vkax_frame_eq_mat3 (fperm% hmF) hMatRo0, vkax_frame_eq_stepVec3 (fperm% hmF) hptRo0⟩,
      fun rc m2 hRcIff hRcOk hRcBad => ?_⟩
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [wp_jnz]; refine ⟨fun hNe1 => ?_, fun hEq1 => ?_⟩
    · dsimp only [Arg.val] at hNe1; rw [decide_eq_true_iff] at hNe1
      have hNe1' : rc ≠ 1#64 := hNe1
      have hBad : ¬ VkaxXformStepPtOk mat (sh.verts[i.toNat]'hiLt).pt cs :=
        fun h => hNe1' (hRcIff.mpr (hcsI.symm ▸ h))
      have hm2 := hRcBad hNe1'
      have hm2w := vkax_w64_s
        (fperm% hm2 : (cell64 (outP.verts + BitVec.ofNat 64 (32 * i.toNat)) _ ⋆ _) m2)
      have hm2s := vkax_arraySlots_uncons_1_3 outP.verts hiCap (fperm% hm2w)
      have hRest := vkax_array_restore_words (cap := outC.vertsCap)
        (fun _ _ _ => vkax_stepVertAt_to_slots) (xs := (sh.verts.take i.toNat).map fV)
        (by rw [List.length_map, List.length_take,
          Nat.min_eq_left hi1Le]) (by omega) (by fperm hm2s)
      exact hFail rc m2 hNe1' (fun h => hBad (h _ (List.getElem_mem hiLt))) (by fperm hRest)
    · dsimp only [Arg.val] at hEq1; rw [decide_eq_false_iff_not, Classical.not_not] at hEq1
      have hEq1' : rc = 1#64 := hEq1
      have hViOk : VkaxXformStepPtOk mat (sh.verts[i.toNat]'hiLt).pt cs := hcsI ▸ hRcIff.mp hEq1'
      have hm2 := hRcOk hEq1'; rw [hcsI] at hm2
      have hmV := vkax_stepVertAt_of_stores (v := fV (sh.verts[i.toNat]'hiLt)) hid64 (by fperm hm2)
      apply vkax_wp_add64; dsimp only [Arg.val]
      have hi1 : (i + 1 : BitVec 64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by unfold vkabMaxCount at hnvMax; omega)]
      apply hIH1 (i + 1, ()) m2 (by rw [hi1]; omega)
      refine ⟨by rw [hi1]; omega, fun j hj hjl => ?_, ?_⟩
      · rw [hi1] at hjl; by_cases hje : j < i.toNat
        · exact hVPrev j hj hje
        · have hjEq : j = i.toNat := (by omega)
          simp only [hjEq]; exact hViOk
      · rw [hi1, vkax_list_take_succ_map fV sh.verts hiLt,
            vkax_arrayAt_append 32 VkaxStepVertAt outP.verts]
        simp only [List.length_map, List.length_take, Nat.min_eq_left hi1Le]; fperm hmV
  · dsimp only [Arg.val] at hGe1
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not,
        vkax_bv64_ofNat_toNat (by unfold vkabMaxCount at hnvMax; omega)] at hGe1
    have hiEq : i.toNat = sh.verts.length := by omega
    rw [hiEq, List.take_length] at hml1
    have hAllV : ∀ v ∈ sh.verts, VkaxXformStepPtOk mat v.pt cs := fun v hv => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv; exact hVPrev j hj (hiEq ▸ hj)
    exact hk ml1 hAllV (by fperm hml1)

private theorem vkax_wp_geom_loop_surfs {Γ : Env}
    (hSurf : Γ.Has "brep_vkax_xform_surf" vkaxXformSurfSpec)
    {Q : Post [i64]} {X : XPost} {m mR0 : Mem 64} {Rest : Mem 64 → Prop}
    {mat : VkaxMat3Model} {sh : VkabShellModel} {inP outP : VkaxShellPtrs} {outC : VkaxShellCaps}
    {matPtr hdrPtr inBPtr outBPtr : BitVec 64} {k : Expr Val Cont [i64]}
    (hMNe : matPtr ≠ 0#64) (hnsuMax : sh.hdr.nSurfs ≤ vkabMaxCount)
    (hnsuLen : sh.surfs.length = sh.hdr.nSurfs) (hsuCap : sh.hdr.nSurfs ≤ outC.surfsCap)
    (hMatRo0 : VkaxMat3RoAt matPtr mat mR0)
    (lhNSu : loadVal mR0 i64 (hdrPtr + 8#64) = some (BitVec.ofNat 64 sh.hdr.nSurfs))
    (liSu : loadVal mR0 i64 (inBPtr + 16#64) = some inP.surfs)
    (loSu : loadVal mR0 i64 (outBPtr + 16#64) = some outP.surfs)
    (hoSuNe : ∀ i < outC.surfsCap, outP.surfs + BitVec.ofNat 64 (128 * i) ≠ 0#64)
    (hiSu : ∀ (i : Nat) (hi : i < sh.surfs.length),
      inP.surfs + BitVec.ofNat 64 (128 * i) ≠ 0#64 ∧
      VkaxSurfRoAt (inP.surfs + BitVec.ofNat 64 (128 * i)) (sh.surfs[i]'hi) mR0)
    (hMem : (VkaxSurfSlots outP.surfs outC.surfsCap ⋆ Rest ⋆ Eq mR0) m)
    (hFail : ∀ rc m', rc ≠ 1#64 → (¬ ∀ s ∈ sh.surfs, VkaxXformSurfOk mat s) →
      (VkaxSurfSlots outP.surfs outC.surfsCap ⋆ Rest ⋆ Eq mR0) m' → Q (rc, ()) m')
    (hk : ∀ m', (∀ s ∈ sh.surfs, VkaxXformSurfOk mat s) →
      (VkaxArrayAt 128 VkaxSurfAt outP.surfs (sh.surfs.map (vkaxXformSurf mat)) ⋆
       VkaxSurfSlots (outP.surfs + BitVec.ofNat 64 (128 * sh.surfs.length))
        (outC.surfsCap - sh.surfs.length) ⋆ Rest ⋆ Eq mR0) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun (pi : Tup Val [i64]) =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var hdrPtr, Arg.imm 8, ()) } fun ph =>
          Expr.load i64 (Arg.var ph.fst) fun nsu =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                      args := (Arg.var pi.fst, Arg.var nsu, ()) } fun c1 =>
          Expr.jnz (Arg.var c1.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var inBPtr, Arg.imm 16, ()) } fun pi0 =>
             Expr.load i64 (Arg.var pi0.fst) fun iS =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var pi.fst, Arg.imm 128, ()) } fun iM =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var iS, Arg.var iM.fst, ()) } fun iP =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var outBPtr, Arg.imm 16, ()) } fun po0 =>
             Expr.load i64 (Arg.var po0.fst) fun oS =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var pi.fst, Arg.imm 128, ()) } fun oM =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var oS, Arg.var oM.fst, ()) } fun oP =>
             Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkax_xform_surf"
               (Arg.var matPtr, Arg.var iP.fst, Arg.var oP.fst, ()) fun rc =>
             Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                         args := (Arg.var rc.fst, Arg.imm 1, ()) } fun c2 =>
             Expr.jnz (Arg.var c2.fst) (Expr.ret (Arg.var rc.fst, ()))
               (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var pi.fst, Arg.imm 1, ()) } fun i1 =>
                Expr.jump Js.fst (Arg.var i1.fst, ()))) k) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m := by
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ sh.surfs.length ∧
      (∀ (j : Nat) (hj : j < sh.surfs.length), j < i.toNat →
        VkaxXformSurfOk mat (sh.surfs[j]'hj)) ∧
      (VkaxArrayAt 128 VkaxSurfAt outP.surfs ((sh.surfs.take i.toNat).map (vkaxXformSurf mat)) ⋆
       VkaxSurfSlots (outP.surfs + BitVec.ofNat 64 (128 * i.toNat)) (outC.surfsCap - i.toNat) ⋆
       Rest ⋆ Eq mR0) ml)
    (μ := fun (i, ()) => sh.surfs.length - i.toNat)
  · fjump
    have h0n : (0 : BitVec 64).toNat = 0 := rfl
    refine ⟨by rw [h0n]; exact Nat.zero_le _, fun _ _ hj => by rw [h0n] at hj; omega, ?_⟩
    rw [h0n]; simp only [List.take_zero, List.map_nil, VkaxArrayAt, Nat.mul_zero, Nat.sub_zero]
    rw [show outP.surfs + BitVec.ofNat 64 0 = outP.surfs by simp]; fperm hMem
  rename_i ml2 hIH2 hi2Le hSuPrev hml2
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (hdrPtr + 8 : BitVec 64) = hdrPtr + 8#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) lhNSu)
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [wp_jnz]; refine ⟨fun hLt2 => ?_, fun hGe2 => ?_⟩
  · dsimp only [Arg.val] at hLt2
    rw [BitVec.ult_eq_decide, decide_eq_true_iff,
        vkax_bv64_ofNat_toNat (by unfold vkabMaxCount at hnsuMax; omega)] at hLt2
    have hiLt : i.toNat < sh.surfs.length := hnsuLen.symm ▸ hLt2
    have hiCap : i.toNat < outC.surfsCap := by omega
    have hiM := vkax_bv64_mul_stride_var i 128 (by decide)
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (inBPtr + 16 : BitVec 64) = inBPtr + 16#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) liSu)
    apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (i * 128 : BitVec 64) = i * 128#64 from rfl, hiM]
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (outBPtr + 16 : BitVec 64) = outBPtr + 16#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) loSu)
    apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (i * 128 : BitVec 64) = i * 128#64 from rfl, hiM]
    rw [vkax_surfSlots_cons_at outP.surfs hiCap] at hml2
    apply wp_call_of_spec; apply hSurf; dsimp only [vals, Arg.val, vkaxXformSurfSpec]
    right; refine ⟨mat, sh.surfs[i.toNat]'hiLt, _, hMNe, (hiSu i.toNat hiLt).1,
      hoSuNe i.toNat hiCap,
      by fperm hml2, by intro mF hmF; exact
        ⟨vkax_frame_eq_mat3 (fperm% hmF) hMatRo0,
         vkax_frame_eq_surf (fperm% hmF) (hiSu i.toNat hiLt).2⟩,
      fun rc m2 hRcIff hRcOk hRcBad => ?_⟩
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [wp_jnz]; refine ⟨fun hNe1 => ?_, fun hEq1 => ?_⟩
    · dsimp only [Arg.val] at hNe1; rw [decide_eq_true_iff] at hNe1
      have hNe1' : rc ≠ 1#64 := hNe1
      have hBad : ¬ VkaxXformSurfOk mat (sh.surfs[i.toNat]'hiLt) := fun h => hNe1' (hRcIff.mpr h)
      have hm2 := hRcBad hNe1'
      have hm2s := vkax_surfSlots_uncons_at outP.surfs hiCap (fperm% hm2)
      have hR1 := vkax_array_restore_surf (cap := outC.surfsCap)
        (xs := (sh.surfs.take i.toNat).map (vkaxXformSurf mat))
        (by rw [List.length_map, List.length_take,
          Nat.min_eq_left hi2Le]) (by omega) (by fperm hm2s)
      exact hFail rc m2 hNe1' (fun h => hBad (h _ (List.getElem_mem hiLt))) (by fperm hR1)
    · dsimp only [Arg.val] at hEq1; rw [decide_eq_false_iff_not, Classical.not_not] at hEq1
      have hEq1' : rc = 1#64 := hEq1
      have hSiOk : VkaxXformSurfOk mat (sh.surfs[i.toNat]'hiLt) := hRcIff.mp hEq1'
      have hm2 := hRcOk hEq1'
      apply vkax_wp_add64; dsimp only [Arg.val]
      have hi1 : (i + 1 : BitVec 64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by unfold vkabMaxCount at hnsuMax; omega)]
      apply hIH2 (i + 1, ()) m2 (by rw [hi1]; omega)
      refine ⟨by rw [hi1]; omega, fun j hj hjl => ?_, ?_⟩
      · rw [hi1] at hjl; by_cases hje : j < i.toNat
        · exact hSuPrev j hj hje
        · have hjEq : j = i.toNat := (by omega)
          simp only [hjEq]; exact hSiOk
      · rw [hi1, vkax_list_take_succ_map (vkaxXformSurf mat) sh.surfs hiLt,
            vkax_arrayAt_append 128 VkaxSurfAt outP.surfs]
        simp only [List.length_map, List.length_take, Nat.min_eq_left hi2Le]; fperm hm2
  · dsimp only [Arg.val] at hGe2
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not,
        vkax_bv64_ofNat_toNat (by unfold vkabMaxCount at hnsuMax; omega)] at hGe2
    have hiEq : i.toNat = sh.surfs.length := by omega
    rw [hiEq, List.take_length] at hml2
    have hAllSu : ∀ s ∈ sh.surfs, VkaxXformSurfOk mat s := fun s hs => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs; exact hSuPrev j hj (hiEq ▸ hj)
    exact hk ml2 hAllSu (by fperm hml2)

private theorem vkax_wp_geom_loop_ctrlPts {Γ : Env}
    (hPt : Γ.Has "brep_vkax_xform_step_pt" vkaxXformStepPtSpec)
    {Q : Post [i64]} {X : XPost} {m mR0 : Mem 64} {Rest : Mem 64 → Prop}
    {mat : VkaxMat3Model} {sh : VkabShellModel} {inP outP : VkaxShellPtrs} {outC : VkaxShellCaps}
    {matPtr hdrPtr inBPtr outBPtr csBv : BitVec 64} {cs : Int} {k : Expr Val Cont [i64]}
    (hMatOk : VkaxRigidMatOk mat) (hncpMax : sh.hdr.nCtrlPts ≤ vkabMaxCount)
    (hncpLen : sh.ctrlPts.length = sh.hdr.nCtrlPts) (hcpCap : sh.hdr.nCtrlPts ≤ outC.ctrlCap)
    (hcsLo : 0 < cs) (hcsHi : cs ≤ 1000000) (hcsI : csBv.toInt = cs)
    (hMatRo0 : VkaxMat3RoAt matPtr mat mR0)
    (lhNCp : loadVal mR0 i64 (hdrPtr + 16#64) = some (BitVec.ofNat 64 sh.hdr.nCtrlPts))
    (liCp : loadVal mR0 i64 (inBPtr + 32#64) = some inP.ctrlPts)
    (loCp : loadVal mR0 i64 (outBPtr + 32#64) = some outP.ctrlPts)
    (hiCp : ∀ (i : Nat) (hi : i < sh.ctrlPts.length),
      (sh.ctrlPts[i]'hi).wS < 2 ^ 64 ∧
      VkaxStepVec3RoAt (inP.ctrlPts + BitVec.ofNat 64 (32 * i)) (sh.ctrlPts[i]'hi).pt mR0 ∧
      loadVal mR0 i64 (inP.ctrlPts + BitVec.ofNat 64 (32 * i) + 24#64) =
        some (BitVec.ofNat 64 (sh.ctrlPts[i]'hi).wS))
    (hMem : (VkaxArraySlots 4 outP.ctrlPts outC.ctrlCap ⋆ Rest ⋆ Eq mR0) m)
    (hFail : ∀ rc m', rc ≠ 1#64 → (¬ ∀ c ∈ sh.ctrlPts, VkaxXformStepPtOk mat c.pt cs) →
      (VkaxArraySlots 4 outP.ctrlPts outC.ctrlCap ⋆ Rest ⋆ Eq mR0) m' → Q (rc, ()) m')
    (hk : ∀ m', (∀ c ∈ sh.ctrlPts, VkaxXformStepPtOk mat c.pt cs) →
      (VkaxArrayAt 32 VkaxStepCtrlPtAt outP.ctrlPts
        (sh.ctrlPts.map fun c => { c with pt := vkaxXformStepPt mat c.pt cs }) ⋆
       VkaxArraySlots 4 (outP.ctrlPts + BitVec.ofNat 64 (32 * sh.ctrlPts.length))
        (outC.ctrlCap - sh.ctrlPts.length) ⋆ Rest ⋆ Eq mR0) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun (pi : Tup Val [i64]) =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var hdrPtr, Arg.imm 16, ()) } fun ph =>
          Expr.load i64 (Arg.var ph.fst) fun ncp =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                      args := (Arg.var pi.fst, Arg.var ncp, ()) } fun c1 =>
          Expr.jnz (Arg.var c1.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var inBPtr, Arg.imm 32, ()) } fun pi0 =>
             Expr.load i64 (Arg.var pi0.fst) fun iC =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var pi.fst, Arg.imm 32, ()) } fun iM =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var iC, Arg.var iM.fst, ()) } fun iP =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var outBPtr, Arg.imm 32, ()) } fun po0 =>
             Expr.load i64 (Arg.var po0.fst) fun oC =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var pi.fst, Arg.imm 32, ()) } fun oM =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var oC, Arg.var oM.fst, ()) } fun oP =>
             Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkax_xform_step_pt"
               (Arg.var matPtr, Arg.var iP.fst, Arg.var csBv, Arg.var oP.fst, ()) fun rc =>
             Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                         args := (Arg.var rc.fst, Arg.imm 1, ()) } fun c2 =>
             Expr.jnz (Arg.var c2.fst) (Expr.ret (Arg.var rc.fst, ()))
               (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var outBPtr, Arg.imm 32, ()) } fun po1 =>
                Expr.load i64 (Arg.var po1.fst) fun oC2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var pi.fst, Arg.imm 32, ()) } fun oM2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var oC2, Arg.var oM2.fst, ()) } fun oP2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var inBPtr, Arg.imm 32, ()) } fun pi1 =>
                Expr.load i64 (Arg.var pi1.fst) fun iC2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var pi.fst, Arg.imm 32, ()) } fun iM2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var iC2, Arg.var iM2.fst, ()) } fun iP2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var iP2.fst, Arg.imm 24, ()) } fun iW =>
                Expr.load i64 (Arg.var iW.fst) fun ws =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var oP2.fst, Arg.imm 24, ()) } fun oW =>
                Expr.store (t := i64) (Arg.var ws) (Arg.var oW.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var pi.fst, Arg.imm 1, ()) } fun i1 =>
                 Expr.jump Js.fst (Arg.var i1.fst, ())))) k) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m := by
  let fCp : VkabStepCtrlPtModel → VkabStepCtrlPtModel :=
    fun c => { c with pt := vkaxXformStepPt mat c.pt cs }
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ sh.ctrlPts.length ∧
      (∀ (j : Nat) (hj : j < sh.ctrlPts.length), j < i.toNat →
        VkaxXformStepPtOk mat (sh.ctrlPts[j]'hj).pt cs) ∧
      (VkaxArrayAt 32 VkaxStepCtrlPtAt outP.ctrlPts ((sh.ctrlPts.take i.toNat).map fCp) ⋆
       VkaxArraySlots 4 (outP.ctrlPts + BitVec.ofNat 64 (32 * i.toNat)) (outC.ctrlCap - i.toNat) ⋆
       Rest ⋆ Eq mR0) ml)
    (μ := fun (i, ()) => sh.ctrlPts.length - i.toNat)
  · fjump
    have h0n : (0 : BitVec 64).toNat = 0 := rfl
    refine ⟨by rw [h0n]; exact Nat.zero_le _, fun _ _ hj => by rw [h0n] at hj; omega, ?_⟩
    rw [h0n]; simp only [List.take_zero, List.map_nil, VkaxArrayAt, Nat.mul_zero, Nat.sub_zero]
    rw [show outP.ctrlPts + BitVec.ofNat 64 0 = outP.ctrlPts by simp]; fperm hMem
  rename_i ml3 hIH3 hi3Le hCpPrev hml3
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (hdrPtr + 16 : BitVec 64) = hdrPtr + 16#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml3) lhNCp)
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [wp_jnz]; refine ⟨fun hLt3 => ?_, fun hGe3 => ?_⟩
  · dsimp only [Arg.val] at hLt3
    rw [BitVec.ult_eq_decide, decide_eq_true_iff,
        vkax_bv64_ofNat_toNat (by unfold vkabMaxCount at hncpMax; omega)] at hLt3
    have hiLt : i.toNat < sh.ctrlPts.length := hncpLen.symm ▸ hLt3
    have hiCap : i.toNat < outC.ctrlCap := by omega
    have hiM := vkax_bv64_mul_stride_var i 32 (by decide)
    rcases hiCp i.toNat hiLt with ⟨hw64, hptRo0, lw0⟩
    rw [vkax_arraySlots_cons_at 4 outP.ctrlPts hiCap, vkax_word64Slots_4_split_3_1] at hml3
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (inBPtr + 32 : BitVec 64) = inBPtr + 32#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml3) liCp)
    apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (i * 32 : BitVec 64) = i * 32#64 from rfl, hiM]
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (outBPtr + 32 : BitVec 64) = outBPtr + 32#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml3) loCp)
    apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (i * 32 : BitVec 64) = i * 32#64 from rfl, hiM]
    apply wp_call_of_spec; apply hPt; dsimp only [vals, Arg.val, vkaxXformStepPtSpec]
    refine ⟨mat, (sh.ctrlPts[i.toNat]'hiLt).pt, _, hMatOk, by rw [hcsI]; omega, by rw [hcsI]; omega,
      by fperm hml3, by intro mF hmF; exact
        ⟨vkax_frame_eq_mat3 (fperm% hmF) hMatRo0, vkax_frame_eq_stepVec3 (fperm% hmF) hptRo0⟩,
      fun rc m2 hRcIff hRcOk hRcBad => ?_⟩
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [wp_jnz]; refine ⟨fun hNe1 => ?_, fun hEq1 => ?_⟩
    · dsimp only [Arg.val] at hNe1; rw [decide_eq_true_iff] at hNe1
      have hNe1' : rc ≠ 1#64 := hNe1
      have hBad : ¬ VkaxXformStepPtOk mat (sh.ctrlPts[i.toNat]'hiLt).pt cs :=
        fun h => hNe1' (hRcIff.mpr (hcsI.symm ▸ h))
      have hm2 := hRcBad hNe1'
      have hm2s := vkax_arraySlots_uncons_3_1 outP.ctrlPts hiCap (fperm% hm2)
      have hR1 := vkax_array_restore_words (cap := outC.ctrlCap)
        (fun _ _ _ => vkax_stepCtrlPtAt_to_slots) (xs := (sh.ctrlPts.take i.toNat).map fCp)
        (by rw [List.length_map, List.length_take,
          Nat.min_eq_left hi3Le]) (by omega) (by fperm hm2s)
      exact hFail rc m2 hNe1' (fun h => hBad (h _ (List.getElem_mem hiLt))) (by fperm hR1)
    · dsimp only [Arg.val] at hEq1; rw [decide_eq_false_iff_not, Classical.not_not] at hEq1
      have hEq1' : rc = 1#64 := hEq1
      have hCiOk : VkaxXformStepPtOk mat (sh.ctrlPts[i.toNat]'hiLt).pt cs := hcsI ▸ hRcIff.mp hEq1'
      have hm2 := hRcOk hEq1'; rw [hcsI] at hm2
      obtain ⟨w0, hm2'⟩ := vkax_sep_ex_l'
        (fperm% hm2 : ((fun mx => ∃ w,
          cell64 (outP.ctrlPts + BitVec.ofNat 64 (32 * i.toNat) + 24#64) w mx) ⋆ _) m2)
      have hiM' : i * 32 = BitVec.ofNat 64 (32 * i.toNat) := hiM
      refine vkax_wp_copy64 hiM' (fperm% hm2') loCp liCp lw0 fun m3 hm3 => ?_
      have hmC := vkax_stepCtrlPtAt_of_stores (c := fCp (sh.ctrlPts[i.toNat]'hiLt)) hw64
        (by fperm hm3)
      apply vkax_wp_add64; dsimp only [Arg.val]
      have hi1 : (i + 1 : BitVec 64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by unfold vkabMaxCount at hncpMax; omega)]
      apply hIH3 (i + 1, ()) m3 (by rw [hi1]; omega)
      refine ⟨by rw [hi1]; omega, fun j hj hjl => ?_, ?_⟩
      · rw [hi1] at hjl; by_cases hje : j < i.toNat
        · exact hCpPrev j hj hje
        · have hjEq : j = i.toNat := (by omega)
          simp only [hjEq]; exact hCiOk
      · rw [hi1, vkax_list_take_succ_map fCp sh.ctrlPts hiLt,
            vkax_arrayAt_append 32 VkaxStepCtrlPtAt outP.ctrlPts]
        simp only [List.length_map, List.length_take, Nat.min_eq_left hi3Le]; fperm hmC
  · dsimp only [Arg.val] at hGe3
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not,
        vkax_bv64_ofNat_toNat (by unfold vkabMaxCount at hncpMax; omega)] at hGe3
    have hiEq : i.toNat = sh.ctrlPts.length := by omega
    rw [hiEq, List.take_length] at hml3
    have hAllCp : ∀ c ∈ sh.ctrlPts, VkaxXformStepPtOk mat c.pt cs := fun c hc => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc; exact hCpPrev j hj (hiEq ▸ hj)
    exact hk ml3 hAllCp (by fperm hml3)

private theorem vkax_wp_geom_loop_knots {Γ : Env}
    {Q : Post [i64]} {X : XPost} {m mR0 : Mem 64} {Rest : Mem 64 → Prop}
    {sh : VkabShellModel} {inP outP : VkaxShellPtrs} {outC : VkaxShellCaps}
    {hdrPtr inBPtr outBPtr : BitVec 64} {k : Expr Val Cont [i64]}
    (hnkMax : sh.hdr.nKnots ≤ vkabMaxCount) (hnkLen : sh.knots.length = sh.hdr.nKnots)
    (hkCap : sh.hdr.nKnots ≤ outC.knotsCap)
    (lhNK : loadVal mR0 i64 (hdrPtr + 24#64) = some (BitVec.ofNat 64 sh.hdr.nKnots))
    (liK : loadVal mR0 i64 (inBPtr + 48#64) = some inP.knots)
    (loK : loadVal mR0 i64 (outBPtr + 48#64) = some outP.knots)
    (hiK : ∀ (i : Nat) (hi : i < sh.knots.length),
      vkabInI64 (sh.knots[i]'hi).uS ∧ (sh.knots[i]'hi).mult < 2 ^ 64 ∧
      loadVal mR0 i64 (inP.knots + BitVec.ofNat 64 (16 * i)) =
        some (BitVec.ofInt 64 (sh.knots[i]'hi).uS) ∧
      loadVal mR0 i64 (inP.knots + BitVec.ofNat 64 (16 * i) + 8#64) =
        some (BitVec.ofNat 64 (sh.knots[i]'hi).mult))
    (hMem : (VkaxArraySlots 2 outP.knots outC.knotsCap ⋆ Rest ⋆ Eq mR0) m)
    (hk : ∀ m', (VkaxArrayAt 16 VkaxStepKnotAt outP.knots sh.knots ⋆
      VkaxArraySlots 2 (outP.knots + BitVec.ofNat 64 (16 * sh.knots.length))
        (outC.knotsCap - sh.knots.length) ⋆ Rest ⋆ Eq mR0) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun (pi : Tup Val [i64]) =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var hdrPtr, Arg.imm 24, ()) } fun ph =>
          Expr.load i64 (Arg.var ph.fst) fun nk =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                      args := (Arg.var pi.fst, Arg.var nk, ()) } fun c1 =>
          Expr.jnz (Arg.var c1.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var outBPtr, Arg.imm 48, ()) } fun po0 =>
             Expr.load i64 (Arg.var po0.fst) fun oK0 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var pi.fst, Arg.imm 16, ()) } fun oM0 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var oK0, Arg.var oM0.fst, ()) } fun oP0 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var inBPtr, Arg.imm 48, ()) } fun pi0 =>
             Expr.load i64 (Arg.var pi0.fst) fun iK0 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var pi.fst, Arg.imm 16, ()) } fun iM0 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var iK0, Arg.var iM0.fst, ()) } fun iP0 =>
             Expr.load i64 (Arg.var iP0.fst) fun us =>
             Expr.store (t := i64) (Arg.var us) (Arg.var oP0.fst)
             (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var outBPtr, Arg.imm 48, ()) } fun po1 =>
              Expr.load i64 (Arg.var po1.fst) fun oK1 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var pi.fst, Arg.imm 16, ()) } fun oM1 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var oK1, Arg.var oM1.fst, ()) } fun oP1 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var inBPtr, Arg.imm 48, ()) } fun pi1 =>
              Expr.load i64 (Arg.var pi1.fst) fun iK1 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var pi.fst, Arg.imm 16, ()) } fun iM1 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var iK1, Arg.var iM1.fst, ()) } fun iP1 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var iP1.fst, Arg.imm 8, ()) } fun iM2 =>
              Expr.load i64 (Arg.var iM2.fst) fun ml_ =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var oP1.fst, Arg.imm 8, ()) } fun oM2 =>
              Expr.store (t := i64) (Arg.var ml_) (Arg.var oM2.fst)
              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var pi.fst, Arg.imm 1, ()) } fun i1 =>
               Expr.jump Js.fst (Arg.var i1.fst, ())))) k) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m := by
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ sh.knots.length ∧
      (VkaxArrayAt 16 VkaxStepKnotAt outP.knots (sh.knots.take i.toNat) ⋆
       VkaxArraySlots 2 (outP.knots + BitVec.ofNat 64 (16 * i.toNat)) (outC.knotsCap - i.toNat) ⋆
       Rest ⋆ Eq mR0) ml)
    (μ := fun (i, ()) => sh.knots.length - i.toNat)
  · fjump
    have h0n : (0 : BitVec 64).toNat = 0 := rfl
    refine ⟨by rw [h0n]; exact Nat.zero_le _, ?_⟩
    rw [h0n]; simp only [List.take_zero, VkaxArrayAt, Nat.mul_zero, Nat.sub_zero]
    rw [show outP.knots + BitVec.ofNat 64 0 = outP.knots by simp]; fperm hMem
  rename_i ml4 hIH4 hi4Le hml4
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (hdrPtr + 24 : BitVec 64) = hdrPtr + 24#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml4) lhNK)
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [wp_jnz]; refine ⟨fun hLt4 => ?_, fun hGe4 => ?_⟩
  · dsimp only [Arg.val] at hLt4
    rw [BitVec.ult_eq_decide, decide_eq_true_iff,
        vkax_bv64_ofNat_toNat (by unfold vkabMaxCount at hnkMax; omega)] at hLt4
    have hiLt : i.toNat < sh.knots.length := hnkLen.symm ▸ hLt4
    have hiCap : i.toNat < outC.knotsCap := by omega
    have hiM' : i * 16 = BitVec.ofNat 64 (16 * i.toNat) :=
      vkax_bv64_mul_stride_var i 16 (by decide)
    rcases hiK i.toNat hiLt with ⟨huR, hm64, lu0, lm0⟩
    rw [vkax_arraySlots_cons_at 2 outP.knots hiCap] at hml4
    obtain ⟨w0, w1, hmK⟩ := vkax_word64Slots_2_unpack
      (fperm% hml4 : (VkaxWord64Slots (outP.knots + BitVec.ofNat 64 (16 * i.toNat)) 2 ⋆ _) ml4)
    refine vkax_wp_copy64_0 hiM' (fperm% hmK) loK liK lu0 fun m1 hm1 => ?_
    refine vkax_wp_copy64 hiM' (fperm% hm1) loK liK lm0 fun m2 hm2 => ?_
    have hmKn := vkax_stepKnotAt_of_stores huR hm64 (by fperm hm2)
    apply vkax_wp_add64; dsimp only [Arg.val]
    have hi1 : (i + 1 : BitVec 64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by unfold vkabMaxCount at hnkMax; omega)]
    apply hIH4 (i + 1, ()) m2 (by rw [hi1]; omega)
    refine ⟨by rw [hi1]; omega, ?_⟩
    rw [hi1, List.take_add_one, List.getElem?_eq_getElem hiLt, Option.toList_some,
        vkax_arrayAt_append 16 VkaxStepKnotAt outP.knots]
    simp only [List.length_take, Nat.min_eq_left hi4Le]; fperm hmKn
  · dsimp only [Arg.val] at hGe4
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not,
        vkax_bv64_ofNat_toNat (by unfold vkabMaxCount at hnkMax; omega)] at hGe4
    have hiEq : i.toNat = sh.knots.length := by omega
    rw [hiEq, List.take_length] at hml4
    exact hk ml4 (by fperm hml4)

private theorem vkax_wp_zext32_64_sw {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.zeroExtend 64 a.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (a, ()) } k) m := hk

private theorem vkax_wp_trunc64_32_sw {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.setWidth 32 a.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (a, ()) } k) m := hk

private theorem vkax_wp_geom_loop_pcurvePts {Γ : Env}
    (hPk : Γ.Has "brep_vkax_pcurve_pt_kind" vkaxPcurvePtKindSpec)
    {Q : Post [i64]} {X : XPost} {m mR0 : Mem 64} {Rest : Mem 64 → Prop}
    {mat : VkaxMat3Model} {sh : VkabShellModel} {inP outP : VkaxShellPtrs}
    {inC outC : VkaxShellCaps}
    {ds hdrPtr inBPtr outBPtr : BitVec 64} {k : Expr Val Cont [i64]}
    (hdsEq : ds.toInt = vkaxMatDetSign mat) (hHdrOk : VkaxShellHdrOk sh)
    (hHdrRo0 : VkaxShellHdrRoAt hdrPtr sh.hdr mR0)
    (hInBRo0 : VkaxShellBufsDescRoAt inBPtr inP inC mR0)
    (hInArr0 : VkaxShellArraysRoAt inP sh mR0)
    (hppCap : sh.hdr.nPcurvePts ≤ outC.pcurvePtCap)
    (loPp : loadVal mR0 i64 (outBPtr + 64#64) = some outP.pcurvePts)
    (hMem : (VkaxArraySlots 2 outP.pcurvePts outC.pcurvePtCap ⋆ Rest ⋆ Eq mR0) m)
    (hFail : ∀ m',
      (¬ (ds.toInt < 0 → ∀ (i : Nat) (hi : i < sh.pcurvePts.length),
        let pk := vkaxPcurvePtKind sh i
        let p := sh.pcurvePts[i]'hi
        pk < 2 ∧ (if pk = 1 then vkaxInStepCoord p.uS else vkaxInStepCoord p.vS))) →
      (VkaxArraySlots 2 outP.pcurvePts outC.pcurvePtCap ⋆ Rest ⋆ Eq mR0) m' → Q (3#64, ()) m')
    (hk : ∀ m',
      (ds.toInt < 0 → ∀ (i : Nat) (hi : i < sh.pcurvePts.length),
        let pk := vkaxPcurvePtKind sh i
        let p := sh.pcurvePts[i]'hi
        pk < 2 ∧ (if pk = 1 then vkaxInStepCoord p.uS else vkaxInStepCoord p.vS)) →
      (VkaxArrayAt 16 VkaxStepPt2At outP.pcurvePts
        ((List.range sh.pcurvePts.length).map fun i =>
          let p := sh.pcurvePts.getD i default
          if vkaxMatDetSign mat < 0 then
            if vkaxPcurvePtKind sh i = 1 then { p with uS := -p.uS } else { p with vS := -p.vS }
          else p) ⋆
       VkaxArraySlots 2 (outP.pcurvePts + BitVec.ofNat 64 (16 * sh.pcurvePts.length))
        (outC.pcurvePtCap - sh.pcurvePts.length) ⋆ Rest ⋆ Eq mR0) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun (pi : Tup Val [i64]) =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var hdrPtr, Arg.imm 32, ()) } fun ph =>
          Expr.load i64 (Arg.var ph.fst) fun npp =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                      args := (Arg.var pi.fst, Arg.var npp, ()) } fun c1 =>
          Expr.jnz (Arg.var c1.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var inBPtr, Arg.imm 64, ()) } fun pi0 =>
             Expr.load i64 (Arg.var pi0.fst) fun iP0 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var pi.fst, Arg.imm 16, ()) } fun iM0 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var iP0, Arg.var iM0.fst, ()) } fun iA0 =>
             Expr.load i64 (Arg.var iA0.fst) fun us =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var inBPtr, Arg.imm 64, ()) } fun pi1 =>
             Expr.load i64 (Arg.var pi1.fst) fun iP1 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var pi.fst, Arg.imm 16, ()) } fun iM1 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var iP1, Arg.var iM1.fst, ()) } fun iA1 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var iA1.fst, Arg.imm 8, ()) } fun iA2 =>
             Expr.load i64 (Arg.var iA2.fst) fun vs =>
             Expr.group (sig := [[i64, i64]])
               (fun _ => Blocks.cons (fun (puv : Tup Val [i64, i64]) =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var outBPtr, Arg.imm 64, ()) } fun po0 =>
                 Expr.load i64 (Arg.var po0.fst) fun oP0 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                             args := (Arg.var pi.fst, Arg.imm 16, ()) } fun oM0 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var oP0, Arg.var oM0.fst, ()) } fun oA0 =>
                 Expr.store (t := i64) (Arg.var puv.fst) (Arg.var oA0.fst)
                 (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var outBPtr, Arg.imm 64, ()) } fun po1 =>
                  Expr.load i64 (Arg.var po1.fst) fun oP1 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var pi.fst, Arg.imm 16, ()) } fun oM1 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var oP1, Arg.var oM1.fst, ()) } fun oA1 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var oA1.fst, Arg.imm 8, ()) } fun oA2 =>
                  Expr.store (t := i64) (Arg.var puv.snd.fst) (Arg.var oA2.fst)
                  (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var pi.fst, Arg.imm 1, ()) } fun i1 =>
                   Expr.jump Js.fst (Arg.var i1.fst, ())))) Blocks.nil)
               (fun Jpp =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool rfl,
                             args := (Arg.var ds, Arg.imm 0, ()) } fun c2 =>
                 Expr.jnz (Arg.var c2.fst)
                   (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkax_pcurve_pt_kind"
                      (Arg.var hdrPtr, Arg.var inBPtr, Arg.var pi.fst, ()) fun pk =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                                args := (Arg.var pk.fst, Arg.imm 2, ()) } fun cPk =>
                    Expr.jnz (Arg.var cPk.fst) (Expr.ret (Arg.imm 3, ()))
                      (Expr.group (sig := [[i64, i64]])
                        (fun _ => Blocks.cons (fun (puv2 : Tup Val [i64, i64]) =>
                          Expr.jump Jpp.fst (Arg.var puv2.fst, Arg.var puv2.snd.fst, ()))
                          Blocks.nil)
                        (fun Jpk =>
                          Expr.let_ { sig := [i64, i64],
                                      code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                      args := (Arg.var pk.fst, Arg.imm 1, ()) } fun cCurv =>
                          Expr.jnz (Arg.var cCurv.fst)
                            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                         args := (Arg.var us, Arg.imm 16384000000, ()) } fun shU =>
                             Expr.let_ { sig := [i64, i64],
                                         code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                                         args := (Arg.var shU.fst, Arg.imm 32768000000, ()) }
                               fun c3 =>
                             Expr.jnz (Arg.var c3.fst) (Expr.ret (Arg.imm 3, ()))
                               (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                                            args := (Arg.imm 0, Arg.var us, ()) } fun nus =>
                                Expr.jump Jpk.fst (Arg.var nus.fst, Arg.var vs, ())))
                            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                         args := (Arg.var vs, Arg.imm 16384000000, ()) } fun shV =>
                             Expr.let_ { sig := [i64, i64],
                                         code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                                         args := (Arg.var shV.fst, Arg.imm 32768000000, ()) }
                               fun c3 =>
                             Expr.jnz (Arg.var c3.fst) (Expr.ret (Arg.imm 3, ()))
                               (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                                            args := (Arg.imm 0, Arg.var vs, ()) } fun nvs =>
                                Expr.jump Jpk.fst (Arg.var us, Arg.var nvs.fst, ()))))))
                   (Expr.jump Jpp.fst (Arg.var us, Arg.var vs, ())))) k) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m := by
  have hdsSlt : ds.slt 0 = decide (vkaxMatDetSign mat < 0) := by
    rw [BitVec.slt_eq_decide, hdsEq]; rfl
  have hnppMax : sh.hdr.nPcurvePts ≤ vkabMaxCount := hHdrOk.2.2.2.2.2.2.2.2.2.2.1
  have hnppLen : sh.pcurvePts.length = sh.hdr.nPcurvePts := hHdrOk.2.2.2.2.2.2.2.2.2.2.2.1
  have lhNPp := hHdrRo0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have liPp := hInBRo0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hiPp := hInArr0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let fPp : Nat → VkabStepPt2Model := fun i =>
    let p := sh.pcurvePts.getD i default
    if vkaxMatDetSign mat < 0 then
      if vkaxPcurvePtKind sh i = 1 then { p with uS := -p.uS } else { p with vS := -p.vS }
    else p
  have hPkLe2 : ∀ idx, vkaxPcurvePtKind sh idx ≤ 2 := fun idx => by
    unfold vkaxPcurvePtKind
    have hAux : ∀ pcs, vkaxPcurvePtKindAux sh idx pcs ≤ 2 := fun pcs => by
      induction pcs with
      | nil => simp [vkaxPcurvePtKindAux]
      | cons pc rest ih =>
          unfold vkaxPcurvePtKindAux; dsimp only
          split
          · split
            · split
              · split <;> omega
              · omega
            · omega
          · exact ih
    exact hAux sh.pcurves
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ sh.pcurvePts.length ∧
      (ds.toInt < 0 → ∀ (j : Nat) (hj : j < sh.pcurvePts.length), j < i.toNat →
        let pk := vkaxPcurvePtKind sh j
        let p := sh.pcurvePts[j]'hj
        pk < 2 ∧ (if pk = 1 then vkaxInStepCoord p.uS else vkaxInStepCoord p.vS)) ∧
      (VkaxArrayAt 16 VkaxStepPt2At outP.pcurvePts ((List.range i.toNat).map fPp) ⋆
       VkaxArraySlots 2 (outP.pcurvePts + BitVec.ofNat 64 (16 * i.toNat))
        (outC.pcurvePtCap - i.toNat) ⋆ Rest ⋆ Eq mR0) ml)
    (μ := fun (i, ()) => sh.pcurvePts.length - i.toNat)
  · fjump
    have h0n : (0 : BitVec 64).toNat = 0 := rfl
    refine ⟨by rw [h0n]; exact Nat.zero_le _, fun _ _ _ hj => by rw [h0n] at hj; omega, ?_⟩
    rw [h0n]; simp only [List.range_zero, List.map_nil, VkaxArrayAt, Nat.mul_zero, Nat.sub_zero]
    rw [show outP.pcurvePts + BitVec.ofNat 64 0 = outP.pcurvePts by simp]; fperm hMem
  rename_i ml5 hIH5 hi5Le hPpPrev hml5
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (hdrPtr + 32 : BitVec 64) = hdrPtr + 32#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml5) lhNPp)
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [wp_jnz]; refine ⟨fun hLt5 => ?_, fun hGe5 => ?_⟩
  · dsimp only [Arg.val] at hLt5
    rw [BitVec.ult_eq_decide, decide_eq_true_iff,
        vkax_bv64_ofNat_toNat (by unfold vkabMaxCount at hnppMax; omega)] at hLt5
    have hiLt : i.toNat < sh.pcurvePts.length := hnppLen.symm ▸ hLt5
    have hiCap : i.toNat < outC.pcurvePtCap := by omega
    have hiM := vkax_bv64_mul_stride_var i 16 (by decide)
    rcases hiPp i.toNat hiLt with ⟨huR, hvR, lu0, lv0⟩
    have hGetP : sh.pcurvePts.getD i.toNat default = sh.pcurvePts[i.toNat]'hiLt := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLt]
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (inBPtr + 64 : BitVec 64) = inBPtr + 64#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml5) liPp)
    apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (i * 16 : BitVec 64) = i * 16#64 from rfl, hiM]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml5) lu0)
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (inBPtr + 64 : BitVec 64) = inBPtr + 64#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml5) liPp)
    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (i * 16 : BitVec 64) = i * 16#64 from rfl, hiM,
        show (inP.pcurvePts + BitVec.ofNat 64 (16 * i.toNat) + 8 : BitVec 64) =
          inP.pcurvePts + BitVec.ofNat 64 (16 * i.toNat) + 8#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml5) lv0)
    apply wp_join_group (ts := [i64, i64])
      (P := fun (us', vs', ()) mJ => ml5 = mJ ∧
        (ds.toInt < 0 →
          let pk := vkaxPcurvePtKind sh i.toNat
          let p := sh.pcurvePts[i.toNat]'hiLt
          pk < 2 ∧ (if pk = 1 then vkaxInStepCoord p.uS else vkaxInStepCoord p.vS)) ∧
        us' = BitVec.ofInt 64 (fPp i.toNat).uS ∧ vs' = BitVec.ofInt 64 (fPp i.toNat).vS)
    · rintro _Jpp ⟨us', vs', ⟨⟩⟩ _ ⟨rfl, hIOk, rfl, rfl⟩
      have huvOutR : vkabInI64 (fPp i.toNat).uS ∧ vkabInI64 (fPp i.toNat).vS := by
        dsimp only [fPp]; rw [hGetP]
        by_cases hdN : vkaxMatDetSign mat < 0
        · simp only [hdN, ite_true]
          have hB := (hIOk (hdsEq.symm ▸ hdN)).2
          by_cases h1 : vkaxPcurvePtKind sh i.toNat = 1
          · simp only [h1, ite_true] at hB ⊢
            unfold vkaxInStepCoord vkaxStepCoordBound at hB; unfold vkabInI64; exact ⟨by omega, hvR⟩
          · simp only [h1, ite_false] at hB ⊢
            unfold vkaxInStepCoord vkaxStepCoordBound at hB; unfold vkabInI64; exact ⟨huR, by omega⟩
        · simp only [hdN, ite_false]; exact ⟨huR, hvR⟩
      rw [vkax_arraySlots_cons_at 2 outP.pcurvePts hiCap] at hml5
      obtain ⟨w0, w1, hmP⟩ := vkax_word64Slots_2_unpack
        (fperm% hml5 : (VkaxWord64Slots (outP.pcurvePts + BitVec.ofNat 64 (16 * i.toNat)) 2 ⋆ _)
          ml5)
      apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (outBPtr + 64 : BitVec 64) = outBPtr + 64#64 from rfl]
      apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmP) loPp)
      apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (i * 16 : BitVec 64) = i * 16#64 from rfl, hiM]
      refine vkax_wp_store64_cell
        (fperm% hmP : (cell64 (outP.pcurvePts + BitVec.ofNat 64 (16 * i.toNat)) w0 ⋆ _) ml5)
        fun m1 hm1 => ?_
      apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (outBPtr + 64 : BitVec 64) = outBPtr + 64#64 from rfl]
      apply vkax_wp_load64 (vkax_load_from_eq (fperm% hm1) loPp)
      apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (i * 16 : BitVec 64) = i * 16#64 from rfl, hiM,
          show (outP.pcurvePts + BitVec.ofNat 64 (16 * i.toNat) + 8 : BitVec 64) =
            outP.pcurvePts + BitVec.ofNat 64 (16 * i.toNat) + 8#64 from rfl]
      refine vkax_wp_store64_cell
        (fperm% hm1 : (cell64 (outP.pcurvePts + BitVec.ofNat 64 (16 * i.toNat) + 8#64) w1 ⋆ _) m1)
        fun m2 hm2 => ?_
      have hmPt2 := vkax_stepPt2At_of_stores huvOutR.1 huvOutR.2 (by fperm hm2)
      apply vkax_wp_add64; dsimp only [Arg.val]
      have hi1 : (i + 1 : BitVec 64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by unfold vkabMaxCount at hnppMax; omega)]
      apply hIH5 (i + 1, ()) m2 (by rw [hi1]; omega)
      refine ⟨by rw [hi1]; omega, fun hdN j hj hjl => ?_, ?_⟩
      · rw [hi1] at hjl; by_cases hje : j < i.toNat
        · exact hPpPrev hdN j hj hje
        · have hjEq : j = i.toNat := by omega
          subst hjEq; exact hIOk hdN
      · rw [hi1, List.range_succ, List.map_append, List.map_singleton,
            vkax_arrayAt_append 16 VkaxStepPt2At outP.pcurvePts]
        simp only [List.length_map, List.length_range]; fperm hmPt2
    · intro _Jpp _hJpp
      have hRestFail : ∀ hBadI : ¬ (ds.toInt < 0 →
          let pk := vkaxPcurvePtKind sh i.toNat
          let p := sh.pcurvePts[i.toNat]'hiLt
          pk < 2 ∧ (if pk = 1 then vkaxInStepCoord p.uS else vkaxInStepCoord p.vS)),
          Q (3#64, ()) ml5 := fun hBadI => by
        have hR1 := vkax_array_restore_words (cap := outC.pcurvePtCap)
          (fun _ _ _ => vkax_stepPt2At_to_slots) (xs := (List.range i.toNat).map fPp)
          (k := i.toNat) (by simp) (by omega) (by fperm hml5)
        exact hFail ml5 (fun h => hBadI fun hdN => h hdN i.toNat hiLt) (by fperm hR1)
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
      rw [wp_jnz]; refine ⟨fun hNeg => ?_, fun hPos => ?_⟩
      · dsimp only [Arg.val] at hNeg; rw [hdsSlt, decide_eq_true_iff] at hNeg
        apply wp_call_of_spec; apply hPk; dsimp only [vals, Arg.val, vkaxPcurvePtKindSpec]
        refine ⟨sh, inP, inC, hHdrOk, vkax_frame_eq_shellHdr (fperm% hml5) hHdrRo0,
          vkax_frame_eq_shellBufs (fperm% hml5) hInBRo0,
          vkax_frame_eq_shellArrs (fperm% hml5) hInArr0, ?_⟩
        have hPkTN : (BitVec.ofNat 64 (vkaxPcurvePtKind sh i.toNat)).toNat =
            vkaxPcurvePtKind sh i.toNat :=
          vkax_bv64_ofNat_toNat (by have := hPkLe2 i.toNat; omega)
        apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
        rw [BitVec.ule_eq_decide, hPkTN, show (2 : BitVec 64).toNat = 2 from rfl, wp_jnz]
        refine ⟨fun hPkGe2 => ?_, fun hPkLt2 => ?_⟩
        · dsimp only [Arg.val] at hPkGe2; rw [decide_eq_true_iff] at hPkGe2
          exact hRestFail fun h => by have := (h (hdsEq.symm ▸ hNeg)).1; omega
        · dsimp only [Arg.val] at hPkLt2; rw [decide_eq_false_iff_not] at hPkLt2
          apply wp_join_group (ts := [i64, i64])
            (P := fun (pu, pv, ()) mK => ml5 = mK ∧
              (ds.toInt < 0 → let pk := vkaxPcurvePtKind sh i.toNat
                let p := sh.pcurvePts[i.toNat]'hiLt
                pk < 2 ∧ (if pk = 1 then vkaxInStepCoord p.uS else vkaxInStepCoord p.vS)) ∧
              pu = BitVec.ofInt 64 (fPp i.toNat).uS ∧ pv = BitVec.ofInt 64 (fPp i.toNat).vS)
          · rintro _Jpk ⟨pu, pv, ⟨⟩⟩ _ ⟨rfl, hOkK, rfl, rfl⟩
            change wp Γ Q X (Expr.jump _Jpp (Arg.var _, Arg.var _, ())) ml5
            rw [wp_jump]; exact _hJpp (_, _, ()) ml5 ⟨rfl, hOkK, rfl, rfl⟩
          · intro _Jpk _hJpk
            apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
            refine ⟨fun hPk1 => ?_, fun hPkNe1 => ?_⟩
            · dsimp only [Arg.val] at hPk1; rw [decide_eq_true_iff] at hPk1
              have hPkEq1 : vkaxPcurvePtKind sh i.toNat = 1 := by
                have := congrArg BitVec.toNat hPk1; rw [hPkTN] at this; exact this
              apply vkax_wp_add64; apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
              rw [wp_jnz]; refine ⟨fun hOob => ?_, fun hIn => ?_⟩
              · dsimp only [Arg.val] at hOob
                have hNotB : ¬ vkaxInStepCoord (sh.pcurvePts[i.toNat]'hiLt).uS := fun hB => by
                  have h0 := (vkax_bv64_ugt_shift_iff huR (B := 16384000000) (by decide)).mpr hB
                  change BitVec.ult (BitVec.ofNat 64 (2 * 16384000000))
                    (BitVec.ofInt 64 (sh.pcurvePts[i.toNat]'hiLt).uS + BitVec.ofNat 64 16384000000)
                    = true at hOob
                  rw [h0] at hOob; exact Bool.false_ne_true hOob
                exact hRestFail fun h => by
                  have := (h (hdsEq.symm ▸ hNeg)).2; simp only [hPkEq1, ite_true] at this
                  exact hNotB this
              · dsimp only [Arg.val] at hIn
                have hB : vkaxInStepCoord (sh.pcurvePts[i.toNat]'hiLt).uS :=
                  (vkax_bv64_ugt_shift_iff huR (B := 16384000000) (by decide)).mp hIn
                apply vkax_wp_sub64; dsimp only [Arg.val]
                rw [wp_jump]; apply _hJpk; dsimp only [vals, Arg.val]
                refine ⟨rfl, fun _ => ⟨by omega, by simp only [hPkEq1, ite_true]; exact hB⟩, ?_, ?_⟩
                · dsimp only [fPp]; rw [hGetP]; simp only [hNeg, hPkEq1, ite_true]
                  rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl,
                      vkax_bv64_ofInt_sub, Int.zero_sub]
                · dsimp only [fPp]; rw [hGetP]; simp only [hNeg, hPkEq1, ite_true]
            · dsimp only [Arg.val] at hPkNe1; rw [decide_eq_false_iff_not] at hPkNe1
              have hPkNe1' : vkaxPcurvePtKind sh i.toNat ≠ 1 := fun h1 =>
                hPkNe1 (by rw [h1]; rfl)
              apply vkax_wp_add64; apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
              rw [wp_jnz]; refine ⟨fun hOob => ?_, fun hIn => ?_⟩
              · dsimp only [Arg.val] at hOob
                have hNotB : ¬ vkaxInStepCoord (sh.pcurvePts[i.toNat]'hiLt).vS := fun hB => by
                  have h0 := (vkax_bv64_ugt_shift_iff hvR (B := 16384000000) (by decide)).mpr hB
                  change BitVec.ult (BitVec.ofNat 64 (2 * 16384000000))
                    (BitVec.ofInt 64 (sh.pcurvePts[i.toNat]'hiLt).vS + BitVec.ofNat 64 16384000000)
                    = true at hOob
                  rw [h0] at hOob; exact Bool.false_ne_true hOob
                exact hRestFail fun h => by
                  have := (h (hdsEq.symm ▸ hNeg)).2; simp only [hPkNe1', ite_false] at this
                  exact hNotB this
              · dsimp only [Arg.val] at hIn
                have hB : vkaxInStepCoord (sh.pcurvePts[i.toNat]'hiLt).vS :=
                  (vkax_bv64_ugt_shift_iff hvR (B := 16384000000) (by decide)).mp hIn
                apply vkax_wp_sub64; dsimp only [Arg.val]
                rw [wp_jump]; apply _hJpk; dsimp only [vals, Arg.val]
                refine ⟨rfl, fun _ => ⟨by omega, by simp only [hPkNe1', ite_false]; exact hB⟩,
                  ?_, ?_⟩
                · dsimp only [fPp]; rw [hGetP]; simp only [hNeg, hPkNe1', ite_true, ite_false]
                · dsimp only [fPp]; rw [hGetP]; simp only [hNeg, hPkNe1', ite_true, ite_false]
                  rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl,
                      vkax_bv64_ofInt_sub, Int.zero_sub]
      · dsimp only [Arg.val] at hPos; rw [hdsSlt, decide_eq_false_iff_not] at hPos
        rw [wp_jump]; apply _hJpp; dsimp only [vals, Arg.val]
        refine ⟨rfl, fun hdN => absurd (hdsEq ▸ hdN) hPos, ?_, ?_⟩
        · dsimp only [fPp]; rw [hGetP]; simp only [hPos, ite_false]
        · dsimp only [fPp]; rw [hGetP]; simp only [hPos, ite_false]
  · dsimp only [Arg.val] at hGe5
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not,
        vkax_bv64_ofNat_toNat (by unfold vkabMaxCount at hnppMax; omega)] at hGe5
    have hiEq : i.toNat = sh.pcurvePts.length := by omega
    rw [hiEq] at hml5
    have hAllPp : ds.toInt < 0 → ∀ (j : Nat) (hj : j < sh.pcurvePts.length),
        let pk := vkaxPcurvePtKind sh j
        let p := sh.pcurvePts[j]'hj
        pk < 2 ∧ (if pk = 1 then vkaxInStepCoord p.uS else vkaxInStepCoord p.vS) :=
      fun hdN j hj => hPpPrev hdN j hj (hiEq ▸ hj)
    exact hk ml5 hAllPp (by fperm hml5)

private theorem vkax_wp_geom_loop_pcurves {Γ : Env}
    {Q : Post [i64]} {X : XPost} {m mR0 : Mem 64} {Rest : Mem 64 → Prop}
    {sh : VkabShellModel} {inP outP : VkaxShellPtrs} {outC : VkaxShellCaps}
    {hdrPtr inBPtr outBPtr : BitVec 64} {k : Expr Val Cont [i64]}
    (hnpcMax : sh.hdr.nPcurves ≤ vkabMaxCount) (hnpcLen : sh.pcurves.length = sh.hdr.nPcurves)
    (hpcCap : sh.hdr.nPcurves ≤ outC.pcurvesCap)
    (lhNPc : loadVal mR0 i64 (hdrPtr + 40#64) = some (BitVec.ofNat 64 sh.hdr.nPcurves))
    (liPc : loadVal mR0 i64 (inBPtr + 80#64) = some inP.pcurves)
    (loPc : loadVal mR0 i64 (outBPtr + 80#64) = some outP.pcurves)
    (hiPc : ∀ (i : Nat) (hi : i < sh.pcurves.length),
      (sh.pcurves[i]'hi).faceId < 2 ^ 32 ∧ (sh.pcurves[i]'hi).deg < 2 ^ 32 ∧
      (sh.pcurves[i]'hi).ptStart < 2 ^ 32 ∧ (sh.pcurves[i]'hi).ptCnt < 2 ^ 32 ∧
      (sh.pcurves[i]'hi).knotStart < 2 ^ 32 ∧ (sh.pcurves[i]'hi).knotCnt < 2 ^ 32 ∧
      loadVal mR0 i32 (inP.pcurves + BitVec.ofNat 64 (32 * i)) =
        some (BitVec.ofNat 32 (sh.pcurves[i]'hi).faceId) ∧
      loadVal mR0 i32 (inP.pcurves + BitVec.ofNat 64 (32 * i) + 4#64) =
        some (BitVec.ofNat 32 (sh.pcurves[i]'hi).deg) ∧
      loadVal mR0 i32 (inP.pcurves + BitVec.ofNat 64 (32 * i) + 8#64) =
        some (BitVec.ofNat 32 (sh.pcurves[i]'hi).ptStart) ∧
      loadVal mR0 i32 (inP.pcurves + BitVec.ofNat 64 (32 * i) + 12#64) =
        some (BitVec.ofNat 32 (sh.pcurves[i]'hi).ptCnt) ∧
      loadVal mR0 i32 (inP.pcurves + BitVec.ofNat 64 (32 * i) + 16#64) =
        some (BitVec.ofNat 32 (sh.pcurves[i]'hi).knotStart) ∧
      loadVal mR0 i32 (inP.pcurves + BitVec.ofNat 64 (32 * i) + 20#64) =
        some (BitVec.ofNat 32 (sh.pcurves[i]'hi).knotCnt))
    (hMem : (VkaxSlotArray 32 VkaxStepPcurveSlot outP.pcurves outC.pcurvesCap ⋆ Rest ⋆ Eq mR0) m)
    (hk : ∀ m', (VkaxArrayAt 32 VkaxStepPcurveAt outP.pcurves sh.pcurves ⋆
      VkaxSlotArray 32 VkaxStepPcurveSlot
        (outP.pcurves + BitVec.ofNat 64 (32 * sh.pcurves.length))
        (outC.pcurvesCap - sh.pcurves.length) ⋆ Rest ⋆ Eq mR0) m' → wp Γ Q X k m') :
    let cp32 (idx off : BitVec 64) (nxt : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outBPtr, Arg.imm 80, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var idx, Arg.imm 32, ()) } fun p1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inBPtr, Arg.imm 80, ()) } fun p3 =>
      Expr.load i64 (Arg.var p3.fst) fun ld2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var idx, Arg.imm 32, ()) } fun p4 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ld2, Arg.var p4.fst, ()) } fun p5 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p5.fst, Arg.imm off, ()) } fun p6 =>
      Expr.load i32 (Arg.var p6.fst) fun v =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p2.fst, Arg.imm off, ()) } fun p7 =>
      Expr.store (t := i32) (Arg.var v) (Arg.var p7.fst) nxt
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun (pi : Tup Val [i64]) =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var hdrPtr, Arg.imm 40, ()) } fun ph =>
          Expr.load i64 (Arg.var ph.fst) fun npc =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                      args := (Arg.var pi.fst, Arg.var npc, ()) } fun c1 =>
          Expr.jnz (Arg.var c1.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var outBPtr, Arg.imm 80, ()) } fun p =>
             Expr.load i64 (Arg.var p.fst) fun ld =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var pi.fst, Arg.imm 32, ()) } fun p1 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var inBPtr, Arg.imm 80, ()) } fun p3 =>
             Expr.load i64 (Arg.var p3.fst) fun ld2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var pi.fst, Arg.imm 32, ()) } fun p4 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var ld2, Arg.var p4.fst, ()) } fun p5 =>
             Expr.load i32 (Arg.var p5.fst) fun v =>
             Expr.store (t := i32) (Arg.var v) (Arg.var p2.fst)
             (cp32 pi.fst 4 (cp32 pi.fst 8 (cp32 pi.fst 12 (cp32 pi.fst 16 (cp32 pi.fst 20
              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var outBPtr, Arg.imm 80, ()) } fun pz0 =>
               Expr.load i64 (Arg.var pz0.fst) fun ldZ =>
               Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.var pi.fst, Arg.imm 32, ()) } fun pz1 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var ldZ, Arg.var pz1.fst, ()) } fun pz2 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var pz2.fst, Arg.imm 24, ()) } fun pz3 =>
               Expr.store (t := i64) (Arg.imm 0) (Arg.var pz3.fst)
               (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var pi.fst, Arg.imm 1, ()) } fun i1 =>
                Expr.jump Js.fst (Arg.var i1.fst, ()))))))))) k) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m := by
  dsimp only
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ sh.pcurves.length ∧
      (VkaxArrayAt 32 VkaxStepPcurveAt outP.pcurves (sh.pcurves.take i.toNat) ⋆
       VkaxSlotArray 32 VkaxStepPcurveSlot (outP.pcurves + BitVec.ofNat 64 (32 * i.toNat))
        (outC.pcurvesCap - i.toNat) ⋆ Rest ⋆ Eq mR0) ml)
    (μ := fun (i, ()) => sh.pcurves.length - i.toNat)
  · fjump
    have h0n : (0 : BitVec 64).toNat = 0 := rfl
    refine ⟨by rw [h0n]; exact Nat.zero_le _, ?_⟩
    rw [h0n]; simp only [List.take_zero, VkaxArrayAt, Nat.mul_zero, Nat.sub_zero]
    rw [show outP.pcurves + BitVec.ofNat 64 0 = outP.pcurves by simp]; fperm hMem
  rename_i ml6 hIH6 hi6Le hml6
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (hdrPtr + 40 : BitVec 64) = hdrPtr + 40#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml6) lhNPc)
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [wp_jnz]; refine ⟨fun hLt6 => ?_, fun hGe6 => ?_⟩
  · dsimp only [Arg.val] at hLt6
    rw [BitVec.ult_eq_decide, decide_eq_true_iff,
        vkax_bv64_ofNat_toNat (by unfold vkabMaxCount at hnpcMax; omega)] at hLt6
    have hiLt : i.toNat < sh.pcurves.length := hnpcLen.symm ▸ hLt6
    have hiCap : i.toNat < outC.pcurvesCap := by omega
    have hiM' : i * 32 = BitVec.ofNat 64 (32 * i.toNat) :=
      vkax_bv64_mul_stride_var i 32 (by decide)
    rcases hiPc i.toNat hiLt with
      ⟨hf32, hd32, hps32, hpc32, hks32, hkc32, lf0, ld0, lps0, lpc0, lks0, lkc0⟩
    rw [vkax_slotArray_cons_at 32 VkaxStepPcurveSlot outP.pcurves hiCap] at hml6
    let bp := outP.pcurves + BitVec.ofNat 64 (32 * i.toNat)
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, hmPc⟩ :=
      vkax_stepPcurveSlot_unpack (fperm% hml6 : (VkaxStepPcurveSlot bp ⋆ _) ml6)
    refine vkax_wp_copy32_0 hiM' (fperm% hmPc) loPc liPc lf0 fun m1 hm1 => ?_
    refine vkax_wp_copy32 hiM' (fperm% hm1) loPc liPc ld0 fun m2 hm2 => ?_
    refine vkax_wp_copy32 hiM' (fperm% hm2) loPc liPc lps0 fun m3 hm3 => ?_
    refine vkax_wp_copy32 hiM' (fperm% hm3) loPc liPc lpc0 fun m4 hm4 => ?_
    refine vkax_wp_copy32 hiM' (fperm% hm4) loPc liPc lks0 fun m5 hm5 => ?_
    refine vkax_wp_copy32 hiM' (fperm% hm5) loPc liPc lkc0 fun m6 hm6 => ?_
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (outBPtr + 80 : BitVec 64) = outBPtr + 80#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hm6) loPc)
    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [hiM', show (bp + 24 : BitVec 64) = bp + 24#64 from rfl]
    refine vkax_wp_store64_cell (fperm% hm6 : (cell64 (bp + 24#64) w6 ⋆ _) m6) fun m7 hm7 => ?_
    have hmPcAt := vkax_stepPcurveAt_of_stores hf32 hd32 hps32 hpc32 hks32 hkc32 (by fperm hm7)
    apply vkax_wp_add64; dsimp only [Arg.val]
    have hi1 : (i + 1 : BitVec 64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by unfold vkabMaxCount at hnpcMax; omega)]
    apply hIH6 (i + 1, ()) m7 (by rw [hi1]; omega)
    refine ⟨by rw [hi1]; omega, ?_⟩
    rw [hi1, List.take_add_one, List.getElem?_eq_getElem hiLt, Option.toList_some,
        vkax_arrayAt_append 32 VkaxStepPcurveAt outP.pcurves]
    simp only [List.length_take, Nat.min_eq_left hi6Le]; fperm hmPcAt
  · dsimp only [Arg.val] at hGe6
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not,
        vkax_bv64_ofNat_toNat (by unfold vkabMaxCount at hnpcMax; omega)] at hGe6
    have hiEq : i.toNat = sh.pcurves.length := by omega
    rw [hiEq, List.take_length] at hml6
    exact hk ml6 (by fperm hml6)

private theorem vkax_edge_slot_of_fields {bp : BitVec 64} {ed : VkabStepEdgeModel}
    {hePos heNeg : Nat} {q0 q1 : BitVec 64} {P : Mem 64 → Prop} {mF : Mem 64}
    (h : (cell (t := i32) bp (BitVec.ofNat 32 ed.geomEdgeId) ⋆
          cell (t := i32) (bp + 4#64) (BitVec.ofNat 32 ed.curveKind) ⋆
          cell (t := i32) (bp + 8#64) (BitVec.ofNat 32 ed.vStart) ⋆
          cell (t := i32) (bp + 12#64) (BitVec.ofNat 32 ed.vEnd) ⋆
          cell (t := i32) (bp + 16#64) (BitVec.ofNat 32 hePos) ⋆
          cell (t := i32) (bp + 20#64) (BitVec.ofNat 32 heNeg) ⋆
          cell (t := i32) (bp + 24#64) (BitVec.ofNat 32 ed.bsDeg) ⋆
          cell (t := i32) (bp + 28#64) (BitVec.ofNat 32 ed.bsCtrlSt) ⋆
          cell (t := i32) (bp + 32#64) (BitVec.ofNat 32 ed.bsCtrlCnt) ⋆
          cell (t := i32) (bp + 36#64) (BitVec.ofNat 32 ed.bsKnotSt) ⋆
          cell (t := i32) (bp + 40#64) (BitVec.ofNat 32 ed.bsKnotCnt) ⋆
          cell (t := i32) (bp + 44#64) (BitVec.ofNat 32 ed.pcStart) ⋆
          cell (t := i32) (bp + 48#64) (BitVec.ofNat 32 ed.pcCnt) ⋆
          cell (t := i32) (bp + 52#64) 0#32 ⋆
          VkaxWord64Slots (bp + 56#64) 3 ⋆ VkaxWord64Slots (bp + 80#64) 3 ⋆
          VkaxWord64Slots (bp + 104#64) 3 ⋆
          cell64 (bp + 128#64) q0 ⋆ cell64 (bp + 136#64) q1 ⋆ P) mF) :
    (VkaxStepEdgeSlot bp ⋆ P) mF := by
  have h := vkax_w32_s (fperm% h : (cell (t := i32) bp _ ⋆ _) _)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (bp + 4#64) _ ⋆ _) _)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (bp + 8#64) _ ⋆ _) _)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (bp + 12#64) _ ⋆ _) _)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (bp + 16#64) _ ⋆ _) _)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (bp + 20#64) _ ⋆ _) _)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (bp + 24#64) _ ⋆ _) _)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (bp + 28#64) _ ⋆ _) _)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (bp + 32#64) _ ⋆ _) _)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (bp + 36#64) _ ⋆ _) _)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (bp + 40#64) _ ⋆ _) _)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (bp + 44#64) _ ⋆ _) _)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (bp + 48#64) _ ⋆ _) _)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (bp + 52#64) _ ⋆ _) _)
  have h := vkax_w64_s (fperm% h : (cell64 (bp + 128#64) _ ⋆ _) _)
  have h := vkax_w64_s (fperm% h : (cell64 (bp + 136#64) _ ⋆ _) _)
  unfold VkaxStepEdgeSlot; rw [vkax_word64Slots_11_split]; fperm h

private theorem vkax_mirrorHeIdx_lt_nhes {sh : VkabShellModel} {h idx : Nat}
    (hSome : vkaxMirrorHeIdx? sh h = some idx) : idx < sh.hdr.nHes := by
  unfold vkaxMirrorHeIdx? at hSome; dsimp only at hSome
  split at hSome
  · split at hSome
    · split at hSome
      · rename_i h1 h2 h3; cases hSome; omega
      · cases hSome
    · cases hSome
  · cases hSome

private theorem vkax_wp_geom_edge_he_remap {Γ : Env}
    (hMir : Γ.Has "brep_vkax_mirror_he_idx" vkaxMirrorHeIdxSpec)
    {Q : Post [i64]} {X : XPost} {m mR0 : Mem 64} {P : Mem 64 → Prop}
    {mat : VkaxMat3Model} {sh : VkabShellModel} {inP : VkaxShellPtrs} {inC : VkaxShellCaps}
    {cs : Int} {ed : VkabStepEdgeModel} {ds hdrPtr inBPtr : BitVec 64}
    {k : Tup Val [i32, i32] → Expr Val Cont [i64]}
    (hdsEq : ds.toInt = vkaxMatDetSign mat) (hHdrOk : VkaxShellHdrOk sh)
    (hHdrRo0 : VkaxShellHdrRoAt hdrPtr sh.hdr mR0)
    (hInBRo0 : VkaxShellBufsDescRoAt inBPtr inP inC mR0)
    (hInArr0 : VkaxShellArraysRoAt inP sh mR0)
    (he4 : ed.hePos < 2 ^ 32) (he5 : ed.heNeg < 2 ^ 32)
    (hMem : (P ⋆ Eq mR0) m)
    (hFail : (¬ (ds.toInt < 0 → (vkaxMirrorHeIdx? sh ed.heNeg).isSome = true ∧
      (vkaxMirrorHeIdx? sh ed.hePos).isSome = true)) → Q (3#64, ()) m)
    (hk : (ds.toInt < 0 → (vkaxMirrorHeIdx? sh ed.heNeg).isSome = true ∧
        (vkaxMirrorHeIdx? sh ed.hePos).isSome = true) →
      (vkaxXformStepEdge mat sh cs ed).hePos < 2 ^ 32 →
      (vkaxXformStepEdge mat sh cs ed).heNeg < 2 ^ 32 →
      wp Γ Q X (k (BitVec.ofNat 32 (vkaxXformStepEdge mat sh cs ed).hePos,
                   BitVec.ofNat 32 (vkaxXformStepEdge mat sh cs ed).heNeg, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i32, i32]])
        (fun _ => Blocks.cons k Blocks.nil)
        (fun Jhe =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool rfl,
                      args := (Arg.var ds, Arg.imm 0, ()) } fun c =>
          Expr.jnz (Arg.var c.fst)
            (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                         args := (Arg.var (BitVec.ofNat 32 ed.heNeg), ()) } fun zhN =>
             Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkax_mirror_he_idx"
               (Arg.var hdrPtr, Arg.var inBPtr, Arg.var zhN.fst, ()) fun mpos =>
             Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                         args := (Arg.var (BitVec.ofNat 32 ed.hePos), ()) } fun zhP =>
             Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkax_mirror_he_idx"
               (Arg.var hdrPtr, Arg.var inBPtr, Arg.var zhP.fst, ()) fun mneg =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var hdrPtr, Arg.imm 56, ()) } fun ph0 =>
             Expr.load i64 (Arg.var ph0.fst) fun nhe0 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                         args := (Arg.var mpos.fst, Arg.var nhe0, ()) } fun cMp =>
             Expr.jnz (Arg.var cMp.fst) (Expr.ret (Arg.imm 3, ()))
               (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var hdrPtr, Arg.imm 56, ()) } fun ph1 =>
                Expr.load i64 (Arg.var ph1.fst) fun nhe1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                            args := (Arg.var mneg.fst, Arg.var nhe1, ()) } fun cMn =>
                Expr.jnz (Arg.var cMn.fst) (Expr.ret (Arg.imm 3, ()))
                  (Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                               args := (Arg.var mpos.fst, ()) } fun tMp =>
                   Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                               args := (Arg.var mneg.fst, ()) } fun tMn =>
                   Expr.jump Jhe.fst (Arg.var tMp.fst, Arg.var tMn.fst, ()))))
            (Expr.jump Jhe.fst (Arg.var (BitVec.ofNat 32 ed.hePos),
                                Arg.var (BitVec.ofNat 32 ed.heNeg), ()))) ) m := by
  have hdsSlt : ds.slt 0 = decide (vkaxMatDetSign mat < 0) := by
    rw [BitVec.slt_eq_decide, hdsEq]; rfl
  have hnheMax : sh.hdr.nHes ≤ vkabMaxCount := hHdrOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnhe64 : sh.hdr.nHes < 2 ^ 64 := by unfold vkabMaxCount at hnheMax; omega
  have lhNHe := hHdrRo0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let outEd := vkaxXformStepEdge mat sh cs ed
  apply wp_join_group (ts := [i32, i32])
    (P := fun (hp, hn, ()) mH => m = mH ∧
      (ds.toInt < 0 → (vkaxMirrorHeIdx? sh ed.heNeg).isSome = true ∧
        (vkaxMirrorHeIdx? sh ed.hePos).isSome = true) ∧
      outEd.hePos < 2 ^ 32 ∧ outEd.heNeg < 2 ^ 32 ∧
      hp = BitVec.ofNat 32 outEd.hePos ∧ hn = BitVec.ofNat 32 outEd.heNeg)
  · rintro _Jhe ⟨hp, hn, ⟨⟩⟩ _ ⟨rfl, hOk, hp32, hn32, rfl, rfl⟩
    exact hk hOk hp32 hn32
  · intro _Jhe _hJhe
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [wp_jnz]; refine ⟨fun hNeg => ?_, fun hPos => ?_⟩
    · dsimp only [Arg.val] at hNeg; rw [hdsSlt, decide_eq_true_iff] at hNeg
      apply vkax_wp_zext32_64_sw
      apply wp_call_of_spec; apply hMir; dsimp only [vals, Arg.val, vkaxMirrorHeIdxSpec]
      refine ⟨sh, inP, inC, hHdrOk, vkax_frame_eq_shellHdr hMem hHdrRo0,
        vkax_frame_eq_shellBufs hMem hInBRo0, vkax_frame_eq_shellArrs hMem hInArr0, ?_⟩
      rw [vkax_bv32_zext64_toNat ed.heNeg he5]
      apply vkax_wp_zext32_64_sw
      apply wp_call_of_spec; apply hMir; dsimp only [vals, Arg.val, vkaxMirrorHeIdxSpec]
      refine ⟨sh, inP, inC, hHdrOk, vkax_frame_eq_shellHdr hMem hHdrRo0,
        vkax_frame_eq_shellBufs hMem hInBRo0, vkax_frame_eq_shellArrs hMem hInArr0, ?_⟩
      rw [vkax_bv32_zext64_toNat ed.hePos he4]
      apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (hdrPtr + 56 : BitVec 64) = hdrPtr + 56#64 from rfl]
      apply vkax_wp_load64 (vkax_load_from_eq hMem lhNHe)
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
      cases hMn : vkaxMirrorHeIdx? sh ed.heNeg with
      | none =>
          have hGe : BitVec.ule (BitVec.ofNat 64 sh.hdr.nHes) (0#64 - 1#64) = true := by
            rw [BitVec.ule_eq_decide, decide_eq_true_iff, vkax_bv64_ofNat_toNat hnhe64,
                show (0#64 - 1#64 : BitVec 64).toNat = 2 ^ 64 - 1 from rfl]
            unfold vkabMaxCount at hnheMax; omega
          rw [hGe, wp_jnz]
          refine ⟨fun _ => hFail fun h => by
            have h1 := (h (hdsEq.symm ▸ hNeg)).1; rw [hMn] at h1; exact Bool.false_ne_true h1,
            fun h => absurd h (by decide)⟩
      | some mpIdx =>
          have hmpLt : mpIdx < sh.hdr.nHes := vkax_mirrorHeIdx_lt_nhes hMn
          have hmp64 : mpIdx < 2 ^ 64 := by omega
          have hLt : BitVec.ule (BitVec.ofNat 64 sh.hdr.nHes) (BitVec.ofNat 64 mpIdx) = false := by
            rw [BitVec.ule_eq_decide, decide_eq_false_iff_not, vkax_bv64_ofNat_toNat hnhe64,
                vkax_bv64_ofNat_toNat hmp64]; omega
          rw [hLt, wp_jnz]; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          apply vkax_wp_add64; dsimp only [Arg.val]
          rw [show (hdrPtr + 56 : BitVec 64) = hdrPtr + 56#64 from rfl]
          apply vkax_wp_load64 (vkax_load_from_eq hMem lhNHe)
          apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
          cases hMp : vkaxMirrorHeIdx? sh ed.hePos with
          | none =>
              have hGe : BitVec.ule (BitVec.ofNat 64 sh.hdr.nHes) (0#64 - 1#64) = true := by
                rw [BitVec.ule_eq_decide, decide_eq_true_iff, vkax_bv64_ofNat_toNat hnhe64,
                    show (0#64 - 1#64 : BitVec 64).toNat = 2 ^ 64 - 1 from rfl]
                unfold vkabMaxCount at hnheMax; omega
              rw [hGe, wp_jnz]
              refine ⟨fun _ => hFail fun h => by
                have h2 := (h (hdsEq.symm ▸ hNeg)).2; rw [hMp] at h2; exact Bool.false_ne_true h2,
                fun h => absurd h (by decide)⟩
          | some mnIdx =>
              have hmnLt : mnIdx < sh.hdr.nHes := vkax_mirrorHeIdx_lt_nhes hMp
              have hmn64 : mnIdx < 2 ^ 64 := by omega
              have hLt2 : BitVec.ule (BitVec.ofNat 64 sh.hdr.nHes) (BitVec.ofNat 64 mnIdx) =
                  false := by
                rw [BitVec.ule_eq_decide, decide_eq_false_iff_not, vkax_bv64_ofNat_toNat hnhe64,
                    vkax_bv64_ofNat_toNat hmn64]; omega
              rw [hLt2, wp_jnz]; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
              apply vkax_wp_trunc64_32_sw; apply vkax_wp_trunc64_32_sw
              dsimp only [Arg.val]; rw [wp_jump]; apply _hJhe; dsimp only [vals, Arg.val]
              have hOutHp : outEd.hePos = mpIdx := by
                dsimp only [outEd, vkaxXformStepEdge]; simp only [hNeg, ite_true, hMn]; rfl
              have hOutHn : outEd.heNeg = mnIdx := by
                dsimp only [outEd, vkaxXformStepEdge]; simp only [hNeg, ite_true, hMp]; rfl
              have hTrP : BitVec.setWidth 32 (BitVec.ofNat 64 mpIdx) = BitVec.ofNat 32 mpIdx := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
                unfold vkabMaxCount at hnheMax; omega
              have hTrN : BitVec.setWidth 32 (BitVec.ofNat 64 mnIdx) = BitVec.ofNat 32 mnIdx := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
                unfold vkabMaxCount at hnheMax; omega
              refine ⟨rfl, fun _ => ⟨by rw [hMn]; rfl, by rw [hMp]; rfl⟩,
                by rw [hOutHp]; unfold vkabMaxCount at hnheMax; omega,
                by rw [hOutHn]; unfold vkabMaxCount at hnheMax; omega,
                by rw [hOutHp, hTrP], by rw [hOutHn, hTrN]⟩
    · dsimp only [Arg.val] at hPos; rw [hdsSlt, decide_eq_false_iff_not] at hPos
      rw [wp_jump]; apply _hJhe; dsimp only [vals, Arg.val]
      have hOutHp : outEd.hePos = ed.hePos := by
        dsimp only [outEd, vkaxXformStepEdge]; simp only [hPos, ite_false]
      have hOutHn : outEd.heNeg = ed.heNeg := by
        dsimp only [outEd, vkaxXformStepEdge]; simp only [hPos, ite_false]
      refine ⟨rfl, fun hdN => absurd (hdsEq ▸ hdN) hPos,
        by rw [hOutHp]; exact he4, by rw [hOutHn]; exact he5,
        by rw [hOutHp], by rw [hOutHn]⟩

private theorem vkax_stepEdgeSlot_unpack11 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (VkaxStepEdgeSlot p ⋆ R) m) :
    ∃ w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 : BitVec 32,
      (cell (t := i32) p w0 ⋆ cell (t := i32) (p + 4#64) w1 ⋆
       cell (t := i32) (p + 8#64) w2 ⋆ cell (t := i32) (p + 12#64) w3 ⋆
       cell (t := i32) (p + 16#64) w4 ⋆ cell (t := i32) (p + 20#64) w5 ⋆
       cell (t := i32) (p + 24#64) w6 ⋆ cell (t := i32) (p + 28#64) w7 ⋆
       cell (t := i32) (p + 32#64) w8 ⋆ cell (t := i32) (p + 36#64) w9 ⋆
       cell (t := i32) (p + 40#64) w10 ⋆ cell (t := i32) (p + 44#64) w11 ⋆
       cell (t := i32) (p + 48#64) w12 ⋆ cell (t := i32) (p + 52#64) w13 ⋆
       VkaxWord64Slots (p + 56#64) 11 ⋆ R) m := by
  unfold VkaxStepEdgeSlot at h
  obtain ⟨w0, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell (t := i32) p w mx) ⋆ _) m)
  obtain ⟨w1, h⟩ := vkax_sep_ex_l'
    (fperm% h : ((fun mx => ∃ w, cell (t := i32) (p + 4#64) w mx) ⋆ _) m)
  obtain ⟨w2, h⟩ := vkax_sep_ex_l'
    (fperm% h : ((fun mx => ∃ w, cell (t := i32) (p + 8#64) w mx) ⋆ _) m)
  obtain ⟨w3, h⟩ := vkax_sep_ex_l'
    (fperm% h : ((fun mx => ∃ w, cell (t := i32) (p + 12#64) w mx) ⋆ _) m)
  obtain ⟨w4, h⟩ := vkax_sep_ex_l'
    (fperm% h : ((fun mx => ∃ w, cell (t := i32) (p + 16#64) w mx) ⋆ _) m)
  obtain ⟨w5, h⟩ := vkax_sep_ex_l'
    (fperm% h : ((fun mx => ∃ w, cell (t := i32) (p + 20#64) w mx) ⋆ _) m)
  obtain ⟨w6, h⟩ := vkax_sep_ex_l'
    (fperm% h : ((fun mx => ∃ w, cell (t := i32) (p + 24#64) w mx) ⋆ _) m)
  obtain ⟨w7, h⟩ := vkax_sep_ex_l'
    (fperm% h : ((fun mx => ∃ w, cell (t := i32) (p + 28#64) w mx) ⋆ _) m)
  obtain ⟨w8, h⟩ := vkax_sep_ex_l'
    (fperm% h : ((fun mx => ∃ w, cell (t := i32) (p + 32#64) w mx) ⋆ _) m)
  obtain ⟨w9, h⟩ := vkax_sep_ex_l'
    (fperm% h : ((fun mx => ∃ w, cell (t := i32) (p + 36#64) w mx) ⋆ _) m)
  obtain ⟨w10, h⟩ := vkax_sep_ex_l'
    (fperm% h : ((fun mx => ∃ w, cell (t := i32) (p + 40#64) w mx) ⋆ _) m)
  obtain ⟨w11, h⟩ := vkax_sep_ex_l'
    (fperm% h : ((fun mx => ∃ w, cell (t := i32) (p + 44#64) w mx) ⋆ _) m)
  obtain ⟨w12, h⟩ := vkax_sep_ex_l'
    (fperm% h : ((fun mx => ∃ w, cell (t := i32) (p + 48#64) w mx) ⋆ _) m)
  obtain ⟨w13, h⟩ := vkax_sep_ex_l'
    (fperm% h : ((fun mx => ∃ w, cell (t := i32) (p + 52#64) w mx) ⋆ _) m)
  exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, by fperm h⟩

private theorem vkax_stepEdgeSlot_pack11 {p : BitVec 64}
    {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell (t := i32) p w0 ⋆ cell (t := i32) (p + 4#64) w1 ⋆
          cell (t := i32) (p + 8#64) w2 ⋆ cell (t := i32) (p + 12#64) w3 ⋆
          cell (t := i32) (p + 16#64) w4 ⋆ cell (t := i32) (p + 20#64) w5 ⋆
          cell (t := i32) (p + 24#64) w6 ⋆ cell (t := i32) (p + 28#64) w7 ⋆
          cell (t := i32) (p + 32#64) w8 ⋆ cell (t := i32) (p + 36#64) w9 ⋆
          cell (t := i32) (p + 40#64) w10 ⋆ cell (t := i32) (p + 44#64) w11 ⋆
          cell (t := i32) (p + 48#64) w12 ⋆ cell (t := i32) (p + 52#64) w13 ⋆
          VkaxWord64Slots (p + 56#64) 11 ⋆ R) m) :
    (VkaxStepEdgeSlot p ⋆ R) m := by
  have h0 := vkax_sep_weaken_l' (P' := fun mx => ∃ w : BitVec 32, cell (t := i32) p w mx)
    (fperm% h : (cell (t := i32) p w0 ⋆ _) m) fun _ hx => Exists.intro w0 hx
  have h1 := vkax_sep_weaken_l' (P' := fun mx => ∃ w : BitVec 32, cell (t := i32) (p + 4#64) w mx)
    (fperm% h0 : (cell (t := i32) (p + 4#64) w1 ⋆ _) m) fun _ hx => Exists.intro w1 hx
  have h2 := vkax_sep_weaken_l' (P' := fun mx => ∃ w : BitVec 32, cell (t := i32) (p + 8#64) w mx)
    (fperm% h1 : (cell (t := i32) (p + 8#64) w2 ⋆ _) m) fun _ hx => Exists.intro w2 hx
  have h3 := vkax_sep_weaken_l' (P' := fun mx => ∃ w : BitVec 32, cell (t := i32) (p + 12#64) w mx)
    (fperm% h2 : (cell (t := i32) (p + 12#64) w3 ⋆ _) m) fun _ hx => Exists.intro w3 hx
  have h4 := vkax_sep_weaken_l' (P' := fun mx => ∃ w : BitVec 32, cell (t := i32) (p + 16#64) w mx)
    (fperm% h3 : (cell (t := i32) (p + 16#64) w4 ⋆ _) m) fun _ hx => Exists.intro w4 hx
  have h5 := vkax_sep_weaken_l' (P' := fun mx => ∃ w : BitVec 32, cell (t := i32) (p + 20#64) w mx)
    (fperm% h4 : (cell (t := i32) (p + 20#64) w5 ⋆ _) m) fun _ hx => Exists.intro w5 hx
  have h6 := vkax_sep_weaken_l' (P' := fun mx => ∃ w : BitVec 32, cell (t := i32) (p + 24#64) w mx)
    (fperm% h5 : (cell (t := i32) (p + 24#64) w6 ⋆ _) m) fun _ hx => Exists.intro w6 hx
  have h7 := vkax_sep_weaken_l' (P' := fun mx => ∃ w : BitVec 32, cell (t := i32) (p + 28#64) w mx)
    (fperm% h6 : (cell (t := i32) (p + 28#64) w7 ⋆ _) m) fun _ hx => Exists.intro w7 hx
  have h8 := vkax_sep_weaken_l' (P' := fun mx => ∃ w : BitVec 32, cell (t := i32) (p + 32#64) w mx)
    (fperm% h7 : (cell (t := i32) (p + 32#64) w8 ⋆ _) m) fun _ hx => Exists.intro w8 hx
  have h9 := vkax_sep_weaken_l' (P' := fun mx => ∃ w : BitVec 32, cell (t := i32) (p + 36#64) w mx)
    (fperm% h8 : (cell (t := i32) (p + 36#64) w9 ⋆ _) m) fun _ hx => Exists.intro w9 hx
  have h10 := vkax_sep_weaken_l' (P' := fun mx => ∃ w : BitVec 32, cell (t := i32) (p + 40#64) w mx)
    (fperm% h9 : (cell (t := i32) (p + 40#64) w10 ⋆ _) m) fun _ hx => Exists.intro w10 hx
  have h11 := vkax_sep_weaken_l' (P' := fun mx => ∃ w : BitVec 32, cell (t := i32) (p + 44#64) w mx)
    (fperm% h10 : (cell (t := i32) (p + 44#64) w11 ⋆ _) m) fun _ hx => Exists.intro w11 hx
  have h12 := vkax_sep_weaken_l' (P' := fun mx => ∃ w : BitVec 32, cell (t := i32) (p + 48#64) w mx)
    (fperm% h11 : (cell (t := i32) (p + 48#64) w12 ⋆ _) m) fun _ hx => Exists.intro w12 hx
  have h13 := vkax_sep_weaken_l' (P' := fun mx => ∃ w : BitVec 32, cell (t := i32) (p + 52#64) w mx)
    (fperm% h12 : (cell (t := i32) (p + 52#64) w13 ⋆ _) m) fun _ hx => Exists.intro w13 hx
  unfold VkaxStepEdgeSlot; fperm h13

private theorem vkax_wp_copy64_direct {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ip bp off v w : BitVec 64} {P : Mem 64 → Prop} {mR0 m : Mem 64} {k : Expr Val Cont [i64]}
    (hMem : (cell64 (bp + off) w ⋆ P ⋆ Eq mR0) m)
    (hl : loadVal mR0 i64 (ip + off) = some v)
    (hk : ∀ m', (cell64 (bp + off) v ⋆ P ⋆ Eq mR0) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var ip, Arg.imm off, ()) } fun p1 =>
       Expr.load i64 (Arg.var p1.fst) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var bp, Arg.imm off, ()) } fun p2 =>
       Expr.store (t := i64) (Arg.var ld) (Arg.var p2.fst) k) m := by
  apply vkax_wp_add64; dsimp only [Arg.val]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hMem) hl)
  apply vkax_wp_add64; dsimp only [Arg.val]
  exact vkax_wp_store64_cell (fperm% hMem : (cell64 (bp + off) w ⋆ _) m)
    fun m' hm' => hk m' (by fperm hm')

private theorem vkax_wp_copy32_direct {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ip bp off : BitVec 64} {v w : BitVec 32} {P : Mem 64 → Prop} {mR0 m : Mem 64}
    {k : Expr Val Cont [i64]}
    (hMem : (cell (t := i32) (bp + off) w ⋆ P ⋆ Eq mR0) m)
    (hl : loadVal mR0 i32 (ip + off) = some v)
    (hk : ∀ m', (cell (t := i32) (bp + off) v ⋆ P ⋆ Eq mR0) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var ip, Arg.imm off, ()) } fun p1 =>
       Expr.load i32 (Arg.var p1.fst) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var bp, Arg.imm off, ()) } fun p2 =>
       Expr.store (t := i32) (Arg.var ld) (Arg.var p2.fst) k) m := by
  apply vkax_wp_add64; dsimp only [Arg.val]
  apply vkax_wp_load32 (vkax_load_from_eq (fperm% hMem) hl)
  apply vkax_wp_add64; dsimp only [Arg.val]
  exact vkax_wp_store32_cell (fperm% hMem : (cell (t := i32) (bp + off) w ⋆ _) m)
    fun m' hm' => hk m' (by fperm hm')

/-- 11a. `brep_vkax_xform_shell_geom1`: transform `verts`, `surfs`, `ctrl_pts`, and `knots`. -/
public theorem vkax_xform_shell_geom1_wp (Γ : Env)
    (hPt : Γ.Has "brep_vkax_xform_step_pt" vkaxXformStepPtSpec)
    (hSurf : Γ.Has "brep_vkax_xform_surf" vkaxXformSurfSpec) :
    ∀ xs m Q X, vkaxXformShellGeom1Spec xs m Q X →
      Func.wp Γ brep_vkax_xform_shell_geom1.body xs m Q X := by
  dsimp only [brep_vkax_xform_shell_geom1, vkaxXformShellGeom1Spec]
  rintro ⟨matPtr, hdrPtr, inBPtr, outBPtr, ⟨⟩⟩ m Q X
    ⟨mat, sh, inP, outP, inC, outC, R, hMNe, hMatOk, hHdrOk, hInC, hOutC, hMem, hR, hQ⟩
  dsimp only at hMNe hMem hR hQ
  let cs : Int := (sh.hdr.coordScale : Int)
  let g1Ok : Prop :=
    (∀ v ∈ sh.verts, VkaxXformStepPtOk mat v.pt cs) ∧
    (∀ s ∈ sh.surfs, VkaxXformSurfOk mat s) ∧
    (∀ c ∈ sh.ctrlPts, VkaxXformStepPtOk mat c.pt cs)
  have hHold : VkaxHoldPost (∀ rc m',
      (rc = 1#64 ↔ g1Ok) →
      (rc = 1#64 → (VkaxShellGeom1Written outP (vkaxXformShell mat sh) outC ⋆ R) m') →
      (rc ≠ 1#64 → (VkaxShellGeom1Slots outP outC ⋆ R) m') → Q (rc, ()) m') := ⟨hQ⟩
  clear hQ
  obtain ⟨mW0, mR0, hu0, hdj0, hW0, hR0⟩ := sep_iff.mp hMem
  have hMem0 : (VkaxShellGeom1Slots outP outC ⋆ Eq mR0) m :=
    sep_iff.mpr ⟨mW0, mR0, hu0, hdj0, hW0, rfl⟩
  have hMatRo0 := (hR mR0 hR0).1
  have hHdrRo0 := (hR mR0 hR0).2.1
  have hInBRo0 := (hR mR0 hR0).2.2.1
  have hInArr0 := (hR mR0 hR0).2.2.2.1
  have hOutBRo0 := (hR mR0 hR0).2.2.2.2
  rcases hHdrOk with ⟨_, hnvMax, hnvLen, _, hnsuMax, hnsuLen,
    hncpMax, hncpLen, hnkMax, hnkLen, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hcsLo, hcsHi⟩
  rcases hOutC with ⟨hvCap, hsuCap, hcpCap, hkCap, _⟩
  have hcsI : (BitVec.ofNat 64 sh.hdr.coordScale).toInt = cs := by
    have h1 : sh.hdr.coordScale ≤ 1000000 := hcsHi
    rw [← vkax_bv64_ofInt_ofNat, vkax_bv64_ofInt_toInt (by unfold vkabInI64; omega)]
  rcases hHdrRo0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
    lhNV, lhNSu, lhNCp, lhNK, _, _, _, _, _, _, _, _, lhCS, _⟩
  rcases hInBRo0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    liV, _, liSu, _, liCp, _, liK, _⟩
  rcases hOutBRo0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hoSuNe,
    loV, _, loSu, _, loCp, _, loK, _⟩
  rcases hInArr0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hiV, hiSu, hiCp, hiK, _⟩
  let fV : VkabStepVertModel → VkabStepVertModel := fun v =>
    { v with pt := vkaxXformStepPt mat v.pt cs }
  let fCp : VkabStepCtrlPtModel → VkabStepCtrlPtModel := fun c =>
    { c with pt := vkaxXformStepPt mat c.pt cs }
  unfold Func.wp brep_vkax_xform_shell_geom1_body
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (hdrPtr + 96 : BitVec 64) = hdrPtr + 96#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq hMem0 lhCS)
  have hcsLoI : 0 < cs := by dsimp only [cs]; omega
  have hcsHiI : cs ≤ 1000000 := by dsimp only [cs]; exact Int.ofNat_le.mpr hcsHi
  have hMemV : (VkaxArraySlots 4 outP.verts outC.vertsCap ⋆
      (VkaxSurfSlots outP.surfs outC.surfsCap ⋆ VkaxArraySlots 4 outP.ctrlPts outC.ctrlCap ⋆
       VkaxArraySlots 2 outP.knots outC.knotsCap) ⋆ Eq mR0) m := by
    unfold VkaxShellGeom1Slots at hMem0; fperm hMem0
  refine vkax_wp_geom_loop_verts hPt hMatOk hnvMax hnvLen hvCap hcsLoI hcsHiI hcsI
    hMatRo0 lhNV liV loV hiV hMemV (fun rc m2 hNe1 hBad hRest => ?_) fun ml1 hAllV hml1 => ?_
  · have hSlots : (VkaxShellGeom1Slots outP outC ⋆ Eq mR0) m2 := by
      unfold VkaxShellGeom1Slots; fperm hRest
    exact hHold.val rc m2 ⟨fun h => absurd h hNe1, fun h => False.elim (hBad h.1)⟩
      (fun h => absurd h hNe1) (fun _ => vkax_eq_to_frame hR0 hSlots)
  refine vkax_wp_geom_loop_surfs hSurf hMNe hnsuMax hnsuLen hsuCap hMatRo0 lhNSu liSu loSu hoSuNe
    hiSu (by fperm hml1) (fun rc m2 hNe1 hBad hRest => ?_) fun ml2 hAllSu hml2 => ?_
  · have hR2 := vkax_array_restore_words (cap := outC.vertsCap)
      (fun _ _ _ => vkax_stepVertAt_to_slots) (xs := sh.verts.map fV) (by rw [List.length_map])
      (by omega) (by fperm hRest)
    have hSlots : (VkaxShellGeom1Slots outP outC ⋆ Eq mR0) m2 := by
      unfold VkaxShellGeom1Slots; fperm hR2
    exact hHold.val rc m2 ⟨fun h => absurd h hNe1, fun h => False.elim (hBad h.2.1)⟩
      (fun h => absurd h hNe1) (fun _ => vkax_eq_to_frame hR0 hSlots)
  refine vkax_wp_geom_loop_ctrlPts hPt hMatOk hncpMax hncpLen hcpCap hcsLoI hcsHiI hcsI
    hMatRo0 lhNCp liCp loCp hiCp (by fperm hml2) (fun rc m2 hNe1 hBad hRest => ?_)
    fun ml3 hAllCp hml3 => ?_
  · have hR2 := vkax_array_restore_surf (cap := outC.surfsCap)
      (xs := sh.surfs.map (vkaxXformSurf mat)) (by rw [List.length_map]) (by omega) (by fperm hRest)
    have hR3 := vkax_array_restore_words (cap := outC.vertsCap)
      (fun _ _ _ => vkax_stepVertAt_to_slots) (xs := sh.verts.map fV) (by rw [List.length_map])
      (by omega) (by fperm hR2)
    have hSlots : (VkaxShellGeom1Slots outP outC ⋆ Eq mR0) m2 := by
      unfold VkaxShellGeom1Slots; fperm hR3
    exact hHold.val rc m2 ⟨fun h => absurd h hNe1, fun h => False.elim (hBad h.2.2)⟩
      (fun h => absurd h hNe1) (fun _ => vkax_eq_to_frame hR0 hSlots)
  refine vkax_wp_geom_loop_knots hnkMax hnkLen hkCap lhNK liK loK hiK (by fperm hml3)
    fun ml4 hml4 => ?_
  have hW : (VkaxShellGeom1Written outP (vkaxXformShell mat sh) outC ⋆ Eq mR0) ml4 := by
    unfold VkaxShellGeom1Written; dsimp only [vkaxXformShell]
    simp only [List.length_map]; fperm hml4
  exact hHold.val 1#64 ml4 ⟨fun _ => ⟨hAllV, hAllSu, hAllCp⟩, fun _ => rfl⟩
    (fun _ => vkax_eq_to_frame hR0 hW) (fun h => absurd rfl h)

/-- 11b0. `brep_vkax_xform_edge_frame`: transform or copy one STEP edge's 72-byte frame + params. -/
public theorem vkax_xform_edge_frame_wp (Γ : Env)
    (hPt : Γ.Has "brep_vkax_xform_step_pt" vkaxXformStepPtSpec)
    (hDir : Γ.Has "brep_vkax_xform_dir3" vkaxXformDir3Spec) :
    ∀ xs m Q X, vkaxXformEdgeFrameSpec xs m Q X →
      Func.wp Γ brep_vkax_xform_edge_frame.body xs m Q X := by
  dsimp only [brep_vkax_xform_edge_frame, vkaxXformEdgeFrameSpec]
  rintro ⟨matPtr, ds, csBv, ip, bp, ⟨⟩⟩ m Q X
    ⟨mat, sh, ed, R, hMatOk, hdsEq, hcsLo, hcsHi, hMem, hR, hQ⟩
  dsimp only at hdsEq hcsLo hcsHi hMem hR hQ
  let cs : Int := csBv.toInt
  let outEd := vkaxXformStepEdge mat sh cs ed
  let frOk : Prop :=
    vkabCurveLine ≤ ed.curveKind ∧ ed.curveKind ≤ vkabCurveEllipse →
      let axF : Int := if ds.toInt < 0 ∧ ed.curveKind ≠ vkabCurveLine then -1 else 1
      let refF : Int := if ds.toInt < 0 ∧ ed.curveKind = vkabCurveLine then -1 else 1
      VkaxXformStepPtOk mat ed.frame.orig cs ∧
      VkaxXformDir3Ok mat ed.frame.ax axF ∧ VkaxXformDir3Ok mat ed.frame.refDir refF
  have hHold : VkaxHoldPost (∀ rc m',
      (rc = 1#64 ↔ frOk) →
      (rc = 1#64 → ((VkaxStepFrameAt (bp + 56#64) outEd.frame ⋆
        cell64 (bp + 128#64) (BitVec.ofNat 64 ed.param0S) ⋆
        cell64 (bp + 136#64) (BitVec.ofNat 64 ed.param1S)) ⋆ R) m') →
      (rc ≠ 1#64 → (VkaxWord64Slots (bp + 56#64) 11 ⋆ R) m') → Q (rc, ()) m') := ⟨hQ⟩
  clear hQ
  obtain ⟨mW0, mR0, hu0, hdj0, hW0, hR0⟩ := sep_iff.mp hMem
  have hMem0 : (VkaxWord64Slots (bp + 56#64) 11 ⋆ Eq mR0) m :=
    sep_iff.mpr ⟨mW0, mR0, hu0, hdj0, hW0, rfl⟩
  have hMatRo0 := (hR mR0 hR0).1
  have hEdRo0 := (hR mR0 hR0).2
  rcases hEdRo0 with ⟨_, he1, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, le1, _, _, _, _, _, _, _, _, _, _, _, lfr, lp0, lp1⟩
  have hSp0 := hMem0; rw [vkax_word64Slots_11_split bp] at hSp0
  obtain ⟨q0, hSp1⟩ :=
    vkax_sep_ex_l' (fperm% hSp0 : ((fun mx => ∃ w, cell64 (bp + 128#64) w mx) ⋆ _) m)
  obtain ⟨q1, hSp⟩ :=
    vkax_sep_ex_l' (fperm% hSp1 : ((fun mx => ∃ w, cell64 (bp + 136#64) w mx) ⋆ _) m)
  have hFail : ∀ rc mF, rc ≠ 1#64 → ¬ frOk →
      (VkaxWord64Slots (bp + 56#64) 3 ⋆ VkaxWord64Slots (bp + 80#64) 3 ⋆
       VkaxWord64Slots (bp + 104#64) 3 ⋆ cell64 (bp + 128#64) q0 ⋆
       cell64 (bp + 136#64) q1 ⋆ Eq mR0) mF → Q (rc, ()) mF := fun rc mF hNe hBad hmF => by
    have hq0 := vkax_sep_weaken_l' (P' := fun mx => ∃ w : BitVec 64, cell64 (bp + 128#64) w mx)
      (fperm% hmF : (cell64 (bp + 128#64) q0 ⋆ _) mF) fun _ hx => Exists.intro q0 hx
    have hq1 := vkax_sep_weaken_l' (P' := fun mx => ∃ w : BitVec 64, cell64 (bp + 136#64) w mx)
      (fperm% hq0 : (cell64 (bp + 136#64) q1 ⋆ _) mF) fun _ hx => Exists.intro q1 hx
    have h11 : (VkaxWord64Slots (bp + 56#64) 11 ⋆ Eq mR0) mF := by
      rw [vkax_word64Slots_11_split bp]; fperm hq1
    exact hHold.val rc mF ⟨fun h => absurd h hNe, fun h => False.elim (hBad h)⟩
      (fun h => absurd h hNe) (fun _ => vkax_eq_to_frame hR0 h11)
  have hdsSlt : ds.slt 0 = decide (vkaxMatDetSign mat < 0) := by
    rw [BitVec.slt_eq_decide, hdsEq]; rfl
  have hckZ := vkax_bv32_zext64_toNat ed.curveKind he1
  unfold Func.wp brep_vkax_xform_edge_frame_body
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (ip + 4 : BitVec 64) = ip + 4#64 from rfl]
  apply vkax_wp_load32 (vkax_load_from_eq hMem0 le1)
  apply wp_join_group (ts := [])
    (P := fun () mFr => frOk ∧
      (VkaxStepVec3At (bp + 56#64) outEd.frame.orig ⋆ VkaxStepVec3At (bp + 80#64) outEd.frame.ax ⋆
       VkaxStepVec3At (bp + 104#64) outEd.frame.refDir ⋆ cell64 (bp + 128#64) q0 ⋆
       cell64 (bp + 136#64) q1 ⋆ Eq mR0) mFr)
  · rintro _Jfr ⟨⟩ mFr ⟨hEdOk, hmFr⟩
    refine vkax_wp_copy64_direct (off := 128#64) (fperm% hmFr) lp0 fun m1 hm1 => ?_
    refine vkax_wp_copy64_direct (off := 136#64) (fperm% hm1) lp1 fun m2 hm2 => ?_
    have hOut : ((VkaxStepFrameAt (bp + 56#64) outEd.frame ⋆
        cell64 (bp + 128#64) (BitVec.ofNat 64 ed.param0S) ⋆
        cell64 (bp + 136#64) (BitVec.ofNat 64 ed.param1S)) ⋆ Eq mR0) m2 := by
      unfold VkaxStepFrameAt
      rw [show bp + 56#64 + 24#64 = bp + 80#64 by rw [BitVec.add_assoc]; rfl,
          show bp + 56#64 + 48#64 = bp + 104#64 by rw [BitVec.add_assoc]; rfl]; fperm hm2
    exact hHold.val 1#64 m2 ⟨fun _ => hEdOk, fun _ => rfl⟩
      (fun _ => vkax_eq_to_frame hR0 hOut) (fun h => absurd rfl h)
  · intro _Jfr _hJfr
    apply wp_join_group (ts := [])
      (P := fun () mEl =>
        m = mEl ∧ ¬ (vkabCurveLine ≤ ed.curveKind ∧ ed.curveKind ≤ vkabCurveEllipse))
    · rintro _Jel ⟨⟩ _ ⟨rfl, hNotR⟩
      rcases lfr with ⟨⟨ho0, ho1, ho2, lo0, lo1, lo2⟩, ⟨ha0, ha1, ha2, la0, la1, la2⟩,
        ⟨hr0, hr1, hr2, lr0, lr1, lr2⟩⟩
      obtain ⟨u0, u1, u2, hcp0⟩ :=
        vkax_word64Slots_3_unpack (fperm% hSp : (VkaxWord64Slots (bp + 56#64) 3 ⋆ _) m)
      obtain ⟨u3, u4, u5, hcp1⟩ :=
        vkax_word64Slots_3_unpack (fperm% hcp0 : (VkaxWord64Slots (bp + 80#64) 3 ⋆ _) m)
      obtain ⟨u6, u7, u8, hcp2⟩ :=
        vkax_word64Slots_3_unpack (fperm% hcp1 : (VkaxWord64Slots (bp + 104#64) 3 ⋆ _) m)
      rw [show bp + 56#64 + 8#64 = bp + 64#64 by rw [BitVec.add_assoc]; rfl,
          show bp + 56#64 + 16#64 = bp + 72#64 by rw [BitVec.add_assoc]; rfl,
          show bp + 80#64 + 8#64 = bp + 88#64 by rw [BitVec.add_assoc]; rfl,
          show bp + 80#64 + 16#64 = bp + 96#64 by rw [BitVec.add_assoc]; rfl,
          show bp + 104#64 + 8#64 = bp + 112#64 by rw [BitVec.add_assoc]; rfl,
          show bp + 104#64 + 16#64 = bp + 120#64 by rw [BitVec.add_assoc]; rfl] at hcp2
      rw [show ip + 56#64 + 8#64 = ip + 64#64 by rw [BitVec.add_assoc]; rfl] at lo1
      rw [show ip + 56#64 + 16#64 = ip + 72#64 by rw [BitVec.add_assoc]; rfl] at lo2
      rw [show ip + 56#64 + 24#64 = ip + 80#64 by rw [BitVec.add_assoc]; rfl] at la0
      rw [show ip + 56#64 + 24#64 + 8#64 = ip + 88#64 by simp only [BitVec.add_assoc]; rfl] at la1
      rw [show ip + 56#64 + 24#64 + 16#64 = ip + 96#64 by simp only [BitVec.add_assoc]; rfl] at la2
      rw [show ip + 56#64 + 48#64 = ip + 104#64 by rw [BitVec.add_assoc]; rfl] at lr0
      rw [show ip + 56#64 + 48#64 + 8#64 = ip + 112#64 by simp only [BitVec.add_assoc]; rfl] at lr1
      rw [show ip + 56#64 + 48#64 + 16#64 = ip + 120#64 by simp only [BitVec.add_assoc]; rfl] at lr2
      refine vkax_wp_copy64_direct (off := 56#64) (fperm% hcp2) lo0 fun mc1 hmc1 => ?_
      refine vkax_wp_copy64_direct (off := 64#64) (fperm% hmc1) lo1 fun mc2 hmc2 => ?_
      refine vkax_wp_copy64_direct (off := 72#64) (fperm% hmc2) lo2 fun mc3 hmc3 => ?_
      refine vkax_wp_copy64_direct (off := 80#64) (fperm% hmc3) la0 fun mc4 hmc4 => ?_
      refine vkax_wp_copy64_direct (off := 88#64) (fperm% hmc4) la1 fun mc5 hmc5 => ?_
      refine vkax_wp_copy64_direct (off := 96#64) (fperm% hmc5) la2 fun mc6 hmc6 => ?_
      refine vkax_wp_copy64_direct (off := 104#64) (fperm% hmc6) lr0 fun mc7 hmc7 => ?_
      refine vkax_wp_copy64_direct (off := 112#64) (fperm% hmc7) lr1 fun mc8 hmc8 => ?_
      refine vkax_wp_copy64_direct (off := 120#64) (fperm% hmc8) lr2 fun mc9 hmc9 => ?_
      have hFrEq : outEd.frame = ed.frame := by
        dsimp only [outEd, vkaxXformStepEdge]; simp only [hNotR, ite_false]
      have h1 := vkax_stepVec3_of_stores (p := bp + 56#64) (v := ed.frame.orig) ho0 ho1 ho2 (by
        rw [show bp + 56#64 + 8#64 = bp + 64#64 by rw [BitVec.add_assoc]; rfl,
            show bp + 56#64 + 16#64 = bp + 72#64 by rw [BitVec.add_assoc]; rfl]; fperm hmc9)
      have h2 := vkax_stepVec3_of_stores (p := bp + 80#64) (v := ed.frame.ax) ha0 ha1 ha2 (by
        rw [show bp + 80#64 + 8#64 = bp + 88#64 by rw [BitVec.add_assoc]; rfl,
            show bp + 80#64 + 16#64 = bp + 96#64 by rw [BitVec.add_assoc]; rfl]; fperm h1)
      have h3 := vkax_stepVec3_of_stores (p := bp + 104#64) (v := ed.frame.refDir) hr0 hr1 hr2 (by
        rw [show bp + 104#64 + 8#64 = bp + 112#64 by rw [BitVec.add_assoc]; rfl,
            show bp + 104#64 + 16#64 = bp + 120#64 by rw [BitVec.add_assoc]; rfl]; fperm h2)
      rw [← hFrEq] at h3
      rw [wp_jump]; exact _hJfr () mc9 ⟨fun h => absurd h hNotR, by fperm h3⟩
    · intro _Jel _hJel
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val]
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val]
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, vals, Arg.val]
      rw [BitVec.ule_eq_decide, hckZ, show (BitVec.setWidth 64 (1 : BitVec 32)).toNat = 1 from rfl,
          wp_jnz]
      refine ⟨fun hCkGe1 => ?_, fun hCkLt1 => ?_⟩
      · dsimp only [Arg.val] at hCkGe1; rw [decide_eq_true_iff] at hCkGe1
        rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val]
        rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val]
        apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, vals, Arg.val]
        rw [BitVec.ule_eq_decide, hckZ,
            show (BitVec.setWidth 64 (3 : BitVec 32)).toNat = 3 from rfl, wp_jnz]
        refine ⟨fun hCkLe3 => ?_, fun hCkGt3 => ?_⟩
        · dsimp only [Arg.val] at hCkLe3; rw [decide_eq_true_iff] at hCkLe3
          have hCkRange : vkabCurveLine ≤ ed.curveKind ∧ ed.curveKind ≤ vkabCurveEllipse := by
            unfold vkabCurveLine vkabCurveEllipse; omega
          apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
          rw [show (ip + 56 : BitVec 64) = ip + 56#64 from rfl,
              show (bp + 56 : BitVec 64) = bp + 56#64 from rfl]
          apply wp_call_of_spec; apply hPt; dsimp only [vals, Arg.val, vkaxXformStepPtSpec]
          refine ⟨mat, ed.frame.orig, _, hMatOk, hcsLo, hcsHi, by fperm hSp,
            by intro mF hmF; exact
              ⟨vkax_frame_eq_mat3 (fperm% hmF) hMatRo0, vkax_frame_eq_stepVec3 (fperm% hmF) lfr.1⟩,
            fun rc0 mf1 hRc0Iff hRc0Ok hRc0Bad => ?_⟩
          apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
          rw [wp_jnz]; refine ⟨fun hNe0 => ?_, fun hEq0 => ?_⟩
          · dsimp only [Arg.val] at hNe0; rw [decide_eq_true_iff] at hNe0
            exact hFail rc0 mf1 hNe0 (fun h => hNe0 (hRc0Iff.mpr (h hCkRange).1))
              (by fperm (hRc0Bad hNe0))
          · dsimp only [Arg.val] at hEq0; rw [decide_eq_false_iff_not, Classical.not_not] at hEq0
            have hOrigOk : VkaxXformStepPtOk mat ed.frame.orig cs := hRc0Iff.mp hEq0
            have hmf1 := hRc0Ok hEq0
            let axF : Int := if ds.toInt < 0 ∧ ed.curveKind ≠ vkabCurveLine then -1 else 1
            let refF : Int := if ds.toInt < 0 ∧ ed.curveKind = vkabCurveLine then -1 else 1
            apply wp_join_group (ts := [i64, i64])
              (P := fun (af, rf, ()) mA =>
                mf1 = mA ∧ af = BitVec.ofInt 64 axF ∧ rf = BitVec.ofInt 64 refF)
            · rintro _Jfl ⟨af, rf, ⟨⟩⟩ _ ⟨rfl, rfl, rfl⟩
              have hAfVal : (BitVec.ofInt 64 axF).toInt = axF :=
                vkax_bv64_ofInt_toInt (by dsimp only [axF]; split <;> (unfold vkabInI64; omega))
              have hRfVal : (BitVec.ofInt 64 refF).toInt = refF :=
                vkax_bv64_ofInt_toInt (by dsimp only [refF]; split <;> (unfold vkabInI64; omega))
              have hAfOr : axF = 1 ∨ axF = -1 := by dsimp only [axF]; split <;> simp
              have hRfOr : refF = 1 ∨ refF = -1 := by dsimp only [refF]; split <;> simp
              apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
              rw [show (ip + 80 : BitVec 64) = ip + 56#64 + 24#64 by
                    rw [BitVec.add_assoc ip 56#64 24#64]; rfl,
                  show (bp + 80 : BitVec 64) = bp + 80#64 from rfl]
              apply wp_call_of_spec; apply hDir; dsimp only [vals, Arg.val, vkaxXformDir3Spec]
              refine ⟨mat, ed.frame.ax, _, hMatOk, hAfVal.symm ▸ hAfOr, by fperm hmf1,
                by intro mF hmF; exact
                  ⟨vkax_frame_eq_mat3 (fperm% hmF) hMatRo0,
                   vkax_frame_eq_stepVec3 (fperm% hmF) lfr.2.1⟩,
                fun rc1 mf2 hRc1Iff hRc1Ok hRc1Bad => ?_⟩
              apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
              rw [wp_jnz]; refine ⟨fun hNe1 => ?_, fun hEq1 => ?_⟩
              · dsimp only [Arg.val] at hNe1; rw [decide_eq_true_iff] at hNe1
                have hmf2 := hRc1Bad hNe1
                have hmf2w := vkax_sep_weaken_l'
                  (fperm% hmf2 : (VkaxStepVec3At (bp + 56#64) _ ⋆ _) mf2)
                  fun _ hx => vkax_stepVec3At_to_slots hx
                exact hFail rc1 mf2 hNe1
                  (fun h => hNe1 (hRc1Iff.mpr (hAfVal.symm ▸ (h hCkRange).2.1))) (by fperm hmf2w)
              · dsimp only [Arg.val] at hEq1
                rw [decide_eq_false_iff_not, Classical.not_not] at hEq1
                have hAxOk : VkaxXformDir3Ok mat ed.frame.ax axF := hAfVal ▸ hRc1Iff.mp hEq1
                have hmf2 := hRc1Ok hEq1; rw [hAfVal] at hmf2
                apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
                rw [show (ip + 104 : BitVec 64) = ip + 56#64 + 48#64 by
                      rw [BitVec.add_assoc ip 56#64 48#64]; rfl,
                    show (bp + 104 : BitVec 64) = bp + 104#64 from rfl]
                apply wp_call_of_spec; apply hDir; dsimp only [vals, Arg.val, vkaxXformDir3Spec]
                refine ⟨mat, ed.frame.refDir, _, hMatOk, hRfVal.symm ▸ hRfOr, by fperm hmf2,
                  by intro mF hmF; exact
                    ⟨vkax_frame_eq_mat3 (fperm% hmF) hMatRo0,
                     vkax_frame_eq_stepVec3 (fperm% hmF) lfr.2.2⟩,
                  fun rc2 mf3 hRc2Iff hRc2Ok hRc2Bad => ?_⟩
                apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
                rw [wp_jnz]; refine ⟨fun hNe2 => ?_, fun hEq2 => ?_⟩
                · dsimp only [Arg.val] at hNe2; rw [decide_eq_true_iff] at hNe2
                  have hmf3 := hRc2Bad hNe2
                  have hmf3w1 := vkax_sep_weaken_l'
                    (fperm% hmf3 : (VkaxStepVec3At (bp + 56#64) _ ⋆ _) mf3)
                    fun _ hx => vkax_stepVec3At_to_slots hx
                  have hmf3w2 := vkax_sep_weaken_l'
                    (fperm% hmf3w1 : (VkaxStepVec3At (bp + 80#64) _ ⋆ _) mf3)
                    fun _ hx => vkax_stepVec3At_to_slots hx
                  exact hFail rc2 mf3 hNe2
                    (fun h => hNe2 (hRc2Iff.mpr (hRfVal.symm ▸ (h hCkRange).2.2))) (by fperm hmf3w2)
                · dsimp only [Arg.val] at hEq2
                  rw [decide_eq_false_iff_not, Classical.not_not] at hEq2
                  have hRefOk : VkaxXformDir3Ok mat ed.frame.refDir refF := hRfVal ▸ hRc2Iff.mp hEq2
                  have hmf3 := hRc2Ok hEq2; rw [hRfVal] at hmf3
                  have hFrEq : outEd.frame.orig = vkaxXformStepPt mat ed.frame.orig cs ∧
                      outEd.frame.ax = vkaxXformDir3 mat ed.frame.ax axF ∧
                      outEd.frame.refDir = vkaxXformDir3 mat ed.frame.refDir refF := by
                    dsimp only [outEd, vkaxXformStepEdge, axF, refF]
                    simp only [hCkRange, and_self, ite_true, hdsEq]
                  rw [← hFrEq.1, ← hFrEq.2.1, ← hFrEq.2.2] at hmf3
                  rw [wp_jump]
                  exact _hJfr () mf3 ⟨fun _ => ⟨hOrigOk, hAxOk, hRefOk⟩, by fperm hmf3⟩
            · intro _Jfl _hJfl
              apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
              rw [wp_jnz]; refine ⟨fun hNeg => ?_, fun hPos => ?_⟩
              · dsimp only [Arg.val] at hNeg; rw [hdsSlt, decide_eq_true_iff] at hNeg
                apply wp_join_group (ts := [i64, i64])
                  (P := fun (af, rf, ()) mA =>
                    mf1 = mA ∧ af = BitVec.ofInt 64 axF ∧ rf = BitVec.ofInt 64 refF)
                · rintro _Jfl2 ⟨af, rf, ⟨⟩⟩ _ ⟨rfl, rfl, rfl⟩
                  change wp Γ Q X
                    (Expr.jump _Jfl (Arg.var (BitVec.ofInt 64 axF),
                      Arg.var (BitVec.ofInt 64 refF), ())) mf1
                  rw [wp_jump]
                  exact _hJfl (BitVec.ofInt 64 axF, BitVec.ofInt 64 refF, ()) mf1 ⟨rfl, rfl, rfl⟩
                · intro _Jfl2 _hJfl2
                  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val]
                  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val]
                  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, vals, Arg.val]
                  rw [wp_jnz]; refine ⟨fun hLine => ?_, fun hNotLine => ?_⟩
                  · dsimp only [Arg.val] at hLine; rw [decide_eq_true_iff] at hLine
                    have hEqL : ed.curveKind = vkabCurveLine := by
                      have := congrArg BitVec.toNat hLine
                      rw [hckZ,
                          show (BitVec.setWidth 64 (1 : BitVec 32)).toNat = 1 from rfl] at this
                      exact this
                    apply vkax_wp_sub64; dsimp only [Arg.val]
                    rw [wp_jump]; apply _hJfl2; dsimp only [vals, Arg.val]; refine ⟨rfl, ?_, ?_⟩
                    · dsimp only [axF]; split
                      · next hc => exact absurd hEqL hc.2
                      · decide
                    · dsimp only [refF]; split
                      · decide
                      · next hc => exact absurd ⟨hdsEq.symm ▸ hNeg, hEqL⟩ hc
                  · dsimp only [Arg.val] at hNotLine; rw [decide_eq_false_iff_not] at hNotLine
                    have hNeL : ed.curveKind ≠ vkabCurveLine := fun h =>
                      hNotLine (by apply BitVec.eq_of_toNat_eq; rw [hckZ, h]; rfl)
                    apply vkax_wp_sub64; dsimp only [Arg.val]
                    rw [wp_jump]; apply _hJfl2; dsimp only [vals, Arg.val]; refine ⟨rfl, ?_, ?_⟩
                    · dsimp only [axF]; split
                      · decide
                      · next hc => exact absurd ⟨hdsEq.symm ▸ hNeg, hNeL⟩ hc
                    · dsimp only [refF]; split
                      · next hc => exact absurd hc.2 hNeL
                      · decide
              · dsimp only [Arg.val] at hPos; rw [hdsSlt, decide_eq_false_iff_not] at hPos
                rw [wp_jump]; apply _hJfl; dsimp only [vals, Arg.val]; refine ⟨rfl, ?_, ?_⟩
                · dsimp only [axF]; simp only [hdsEq, hPos, false_and, ite_false]; rfl
                · dsimp only [refF]; simp only [hdsEq, hPos, false_and, ite_false]; rfl
        · dsimp only [Arg.val] at hCkGt3; rw [decide_eq_false_iff_not] at hCkGt3
          rw [wp_jump]; exact _hJel () m ⟨rfl, fun h => by unfold vkabCurveEllipse at h; omega⟩
      · dsimp only [Arg.val] at hCkLt1; rw [decide_eq_false_iff_not] at hCkLt1
        rw [wp_jump]; exact _hJel () m ⟨rfl, fun h => by unfold vkabCurveLine at h; omega⟩

private theorem vkax_frame_eq_stepEdge {P : Mem 64 → Prop} {mR0 m : Mem 64}
    {p : BitVec 64} {ed : VkabStepEdgeModel}
    (h : (P ⋆ Eq mR0) m) (hE : VkaxStepEdgeRoAt p ed mR0) : VkaxStepEdgeRoAt p ed m := by
  rcases hE with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, ⟨lf0, lf1, lf2⟩, lp0, lp1⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    vkax_load_from_eq h l0, vkax_load_from_eq h l1, vkax_load_from_eq h l2,
    vkax_load_from_eq h l3, vkax_load_from_eq h l4, vkax_load_from_eq h l5,
    vkax_load_from_eq h l6, vkax_load_from_eq h l7, vkax_load_from_eq h l8,
    vkax_load_from_eq h l9, vkax_load_from_eq h l10, vkax_load_from_eq h l11,
    vkax_load_from_eq h l12,
    ⟨vkax_frame_eq_stepVec3 h lf0, vkax_frame_eq_stepVec3 h lf1, vkax_frame_eq_stepVec3 h lf2⟩,
    vkax_load_from_eq h lp0, vkax_load_from_eq h lp1⟩

/-- 11b. `brep_vkax_xform_shell_edges`: transform STEP edges array with mirror HE remap. -/
public theorem vkax_xform_shell_edges_wp (Γ : Env)
    (hMir : Γ.Has "brep_vkax_mirror_he_idx" vkaxMirrorHeIdxSpec)
    (hEdFr : Γ.Has "brep_vkax_xform_edge_frame" vkaxXformEdgeFrameSpec) :
    ∀ xs m Q X, vkaxXformShellEdgesSpec xs m Q X →
      Func.wp Γ brep_vkax_xform_shell_edges.body xs m Q X := by
  dsimp only [brep_vkax_xform_shell_edges, vkaxXformShellEdgesSpec]
  rintro ⟨matPtr, ds, hdrPtr, inBPtr, outBPtr, ⟨⟩⟩ m Q X
    ⟨mat, sh, inP, outP, inC, outC, R, hMatOk, hdsEq, hHdrOk, hInC, hOutC, hMem, hR, hQ⟩
  dsimp only at hdsEq hMem hR hQ
  let cs : Int := (sh.hdr.coordScale : Int)
  let fE : VkabStepEdgeModel → VkabStepEdgeModel := vkaxXformStepEdge mat sh cs
  let edsOk : Prop :=
    ∀ ed ∈ sh.edges,
      (ds.toInt < 0 → (vkaxMirrorHeIdx? sh ed.heNeg).isSome = true ∧
        (vkaxMirrorHeIdx? sh ed.hePos).isSome = true) ∧
      (vkabCurveLine ≤ ed.curveKind ∧ ed.curveKind ≤ vkabCurveEllipse →
        let axF : Int := if ds.toInt < 0 ∧ ed.curveKind ≠ vkabCurveLine then -1 else 1
        let refF : Int := if ds.toInt < 0 ∧ ed.curveKind = vkabCurveLine then -1 else 1
        VkaxXformStepPtOk mat ed.frame.orig cs ∧
        VkaxXformDir3Ok mat ed.frame.ax axF ∧ VkaxXformDir3Ok mat ed.frame.refDir refF)
  have hHold : VkaxHoldPost (∀ rc m',
      (rc = 1#64 ↔ edsOk) →
      (rc = 1#64 → let outSh := vkaxXformShell mat sh
        ((VkaxArrayAt 144 VkaxStepEdgeAt outP.edges outSh.edges ⋆
          VkaxSlotArray 144 VkaxStepEdgeSlot
            (outP.edges + BitVec.ofNat 64 (144 * outSh.edges.length))
            (outC.edgesCap - outSh.edges.length)) ⋆ R) m') →
      (rc ≠ 1#64 → (VkaxSlotArray 144 VkaxStepEdgeSlot outP.edges outC.edgesCap ⋆ R) m') →
      Q (rc, ()) m') := ⟨hQ⟩
  clear hQ
  obtain ⟨mW0, mR0, hu0, hdj0, hW0, hR0⟩ := sep_iff.mp hMem
  have hMem0 : (VkaxSlotArray 144 VkaxStepEdgeSlot outP.edges outC.edgesCap ⋆ Eq mR0) m :=
    sep_iff.mpr ⟨mW0, mR0, hu0, hdj0, hW0, rfl⟩
  have hMatRo0 := (hR mR0 hR0).1
  have hHdrRo0 := (hR mR0 hR0).2.1
  have hInBRo0 := (hR mR0 hR0).2.2.1
  have hInArr0 := (hR mR0 hR0).2.2.2.1
  have hOutBRo0 := (hR mR0 hR0).2.2.2.2
  have hHdrOkSave := hHdrOk; have hHdrRoSave := hHdrRo0
  have hInBRoSave := hInBRo0; have hInArrSave := hInArr0
  rcases hHdrOk with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hneMax, hneLen, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcsLo, hcsHi⟩
  rcases hOutC with ⟨_, _, _, _, _, _, heCap, _⟩
  have hcsI : (BitVec.ofNat 64 sh.hdr.coordScale).toInt = cs := by
    have h1 : sh.hdr.coordScale ≤ 1000000 := hcsHi
    rw [← vkax_bv64_ofInt_ofNat, vkax_bv64_ofInt_toInt (by unfold vkabInI64; omega)]
  rcases hHdrRo0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, lhNE, _, _, _, _, _, lhCS, _⟩
  rcases hInBRo0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, liE, _⟩
  rcases hOutBRo0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, loE, _⟩
  rcases hInArr0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, hiE, _⟩
  unfold Func.wp brep_vkax_xform_shell_edges_body
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (hdrPtr + 96 : BitVec 64) = hdrPtr + 96#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq hMem0 lhCS)
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ sh.edges.length ∧
      (∀ (j : Nat) (hj : j < sh.edges.length), j < i.toNat →
        let ed := sh.edges[j]'hj
        (ds.toInt < 0 → (vkaxMirrorHeIdx? sh ed.heNeg).isSome = true ∧
          (vkaxMirrorHeIdx? sh ed.hePos).isSome = true) ∧
        (vkabCurveLine ≤ ed.curveKind ∧ ed.curveKind ≤ vkabCurveEllipse →
          let axF : Int := if ds.toInt < 0 ∧ ed.curveKind ≠ vkabCurveLine then -1 else 1
          let refF : Int := if ds.toInt < 0 ∧ ed.curveKind = vkabCurveLine then -1 else 1
          VkaxXformStepPtOk mat ed.frame.orig cs ∧
          VkaxXformDir3Ok mat ed.frame.ax axF ∧ VkaxXformDir3Ok mat ed.frame.refDir refF)) ∧
      (VkaxArrayAt 144 VkaxStepEdgeAt outP.edges ((sh.edges.take i.toNat).map fE) ⋆
       VkaxSlotArray 144 VkaxStepEdgeSlot (outP.edges + BitVec.ofNat 64 (144 * i.toNat))
        (outC.edgesCap - i.toNat) ⋆ Eq mR0) ml)
    (μ := fun (i, ()) => sh.edges.length - i.toNat)
  · fjump
    have h0n : (0 : BitVec 64).toNat = 0 := rfl
    refine ⟨by rw [h0n]; exact Nat.zero_le _, fun _ _ hj => by rw [h0n] at hj; omega, ?_⟩
    rw [h0n]; simp only [List.take_zero, List.map_nil, VkaxArrayAt, Nat.mul_zero, Nat.sub_zero]
    rw [show outP.edges + BitVec.ofNat 64 0 = outP.edges by simp]; fperm hMem0
  rename_i ml7 hIH7 hi7Le hEPrev hml7
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (hdrPtr + 48 : BitVec 64) = hdrPtr + 48#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml7) lhNE)
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [wp_jnz]; refine ⟨fun hLt7 => ?_, fun hGe7 => ?_⟩
  · dsimp only [Arg.val] at hLt7
    rw [BitVec.ult_eq_decide, decide_eq_true_iff,
        vkax_bv64_ofNat_toNat (by unfold vkabMaxCount at hneMax; omega)] at hLt7
    have hiLt : i.toNat < sh.edges.length := hneLen.symm ▸ hLt7
    have hiCap : i.toNat < outC.edgesCap := by omega
    have hiM' : i * 144 = BitVec.ofNat 64 (144 * i.toNat) :=
      vkax_bv64_mul_stride_var i 144 (by decide)
    let ed := sh.edges[i.toNat]'hiLt
    let outEd := fE ed
    have hEdRoI := hiE i.toNat hiLt
    rcases hEdRoI with
      ⟨he0, he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11, he12, he13, he14,
       le0, le1, le2, le3, le4, le5, le6, le7, le8, le9, le10, le11, le12, _, _, _⟩
    let bp := outP.edges + BitVec.ofNat 64 (144 * i.toNat)
    let ip := inP.edges + BitVec.ofNat 64 (144 * i.toNat)
    have hRestore : ∀ mF,
        (VkaxArrayAt 144 VkaxStepEdgeAt outP.edges ((sh.edges.take i.toNat).map fE) ⋆
         VkaxSlotArray 144 VkaxStepEdgeSlot (outP.edges + BitVec.ofNat 64 (144 * i.toNat))
          (outC.edgesCap - i.toNat) ⋆ Eq mR0) mF →
        (VkaxSlotArray 144 VkaxStepEdgeSlot outP.edges outC.edgesCap ⋆ Eq mR0) mF := fun mF hmF =>
      vkax_array_restore_slot (cap := outC.edgesCap)
        (fun _ _ _ hx => vkax_stepEdgeAt_to_slot hx) (xs := (sh.edges.take i.toNat).map fE)
        (by rw [List.length_map, List.length_take, Nat.min_eq_left hi7Le]) (by omega) (by fperm hmF)
    -- ie = &in_bufs->edges[i]; oe = &out_bufs->edges[i]
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (inBPtr + 96 : BitVec 64) = inBPtr + 96#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml7) liE)
    apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]; rw [hiM']
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (outBPtr + 96 : BitVec 64) = outBPtr + 96#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml7) loE)
    apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]; rw [hiM']
    -- Load ck, hp, hn from ie
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (ip + 4 : BitVec 64) = ip + 4#64 from rfl]
    apply vkax_wp_load32 (vkax_load_from_eq (fperm% hml7) le1)
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (ip + 16 : BitVec 64) = ip + 16#64 from rfl]
    apply vkax_wp_load32 (vkax_load_from_eq (fperm% hml7) le4)
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (ip + 20 : BitVec 64) = ip + 20#64 from rfl]
    apply vkax_wp_load32 (vkax_load_from_eq (fperm% hml7) le5)
    refine vkax_wp_geom_edge_he_remap (cs := cs) hMir hdsEq hHdrOkSave hHdrRoSave hInBRoSave
      hInArrSave he4 he5 (fperm% hml7)
      (fun hBadM => hHold.val 3#64 ml7
        (vkax_fail3_iff fun h => hBadM (h _ (List.getElem_mem hiLt)).1)
        (fun h => absurd h (by decide)) (fun _ => vkax_eq_to_frame hR0 (hRestore ml7 hml7)))
      fun hMirOk hHePos32 hHeNeg32 => ?_
    rw [vkax_slotArray_cons_at 144 VkaxStepEdgeSlot outP.edges hiCap] at hml7
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, hmE⟩ :=
      vkax_stepEdgeSlot_unpack11 (fperm% hml7 : (VkaxStepEdgeSlot bp ⋆ _) ml7)
    -- Store 14 u32 fields directly into oe
    apply vkax_wp_load32 (vkax_load_from_eq (fperm% hmE) le0)
    refine vkax_wp_store32_cell (fperm% hmE : (cell (t := i32) bp w0 ⋆ _) ml7) fun me1 hme1 => ?_
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (bp + 4 : BitVec 64) = bp + 4#64 from rfl]
    refine vkax_wp_store32_cell (fperm% hme1 : (cell (t := i32) (bp + 4#64) w1 ⋆ _) me1)
      fun me2 hme2 => ?_
    refine vkax_wp_copy32_direct (off := 8#64) (fperm% hme2) le2 fun me3 hme3 => ?_
    refine vkax_wp_copy32_direct (off := 12#64) (fperm% hme3) le3 fun me4 hme4 => ?_
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (bp + 16 : BitVec 64) = bp + 16#64 from rfl]
    refine vkax_wp_store32_cell (fperm% hme4 : (cell (t := i32) (bp + 16#64) w4 ⋆ _) me4)
      fun me5 hme5 => ?_
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (bp + 20 : BitVec 64) = bp + 20#64 from rfl]
    refine vkax_wp_store32_cell (fperm% hme5 : (cell (t := i32) (bp + 20#64) w5 ⋆ _) me5)
      fun me6 hme6 => ?_
    refine vkax_wp_copy32_direct (off := 24#64) (fperm% hme6) le6 fun me7 hme7 => ?_
    refine vkax_wp_copy32_direct (off := 28#64) (fperm% hme7) le7 fun me8 hme8 => ?_
    refine vkax_wp_copy32_direct (off := 32#64) (fperm% hme8) le8 fun me9 hme9 => ?_
    refine vkax_wp_copy32_direct (off := 36#64) (fperm% hme9) le9 fun me10 hme10 => ?_
    refine vkax_wp_copy32_direct (off := 40#64) (fperm% hme10) le10 fun me11 hme11 => ?_
    refine vkax_wp_copy32_direct (off := 44#64) (fperm% hme11) le11 fun me12 hme12 => ?_
    refine vkax_wp_copy32_direct (off := 48#64) (fperm% hme12) le12 fun me13 hme13 => ?_
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (bp + 52 : BitVec 64) = bp + 52#64 from rfl]
    refine vkax_wp_store32_cell (fperm% hme13 : (cell (t := i32) (bp + 52#64) w13 ⋆ _) me13)
      fun me14 hme14 => ?_
    -- Call brep_vkax_xform_edge_frame(mat, det_sign, cs, ie, oe)
    apply wp_call_of_spec; apply hEdFr; dsimp only [vals, Arg.val, vkaxXformEdgeFrameSpec]
    refine ⟨mat, sh, ed, _, hMatOk, hdsEq, by rw [hcsI]; dsimp only [cs]; omega,
      by rw [hcsI]; dsimp only [cs]; exact Int.ofNat_le.mpr hcsHi, by fperm hme14,
      by intro mF hmF; exact
        ⟨vkax_frame_eq_mat3 (fperm% hmF) hMatRo0,
         vkax_frame_eq_stepEdge (fperm% hmF) (hiE i.toNat hiLt)⟩,
      fun frc mf hFrcIff hFrcOk hFrcBad => ?_⟩
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun hNe => ?_, fun hEq => ?_⟩
    · dsimp only [Arg.val] at hNe; rw [decide_eq_true_iff] at hNe
      have hmBad := hFrcBad hNe
      have hS0 := vkax_stepEdgeSlot_pack11 (p := bp) (by fperm hmBad)
      have h0 := vkax_slotArray_uncons_at 144 VkaxStepEdgeSlot outP.edges hiCap (fperm% hS0)
      exact hHold.val frc mf
        ⟨fun h => absurd h hNe,
         fun h => False.elim (hNe (hFrcIff.mpr (hcsI.symm ▸ (h _ (List.getElem_mem hiLt)).2)))⟩
        (fun h => absurd h hNe) (fun _ => vkax_eq_to_frame hR0 (hRestore mf (by fperm h0)))
    · dsimp only [Arg.val] at hEq; rw [decide_eq_false_iff_not, Classical.not_not] at hEq
      have hEdOk := hcsI ▸ hFrcIff.mp hEq
      have hmOk := hFrcOk hEq; rw [hcsI] at hmOk
      have hOutSame : outEd.geomEdgeId = ed.geomEdgeId ∧ outEd.curveKind = ed.curveKind ∧
          outEd.vStart = ed.vStart ∧ outEd.vEnd = ed.vEnd ∧ outEd.bsDeg = ed.bsDeg ∧
          outEd.bsCtrlSt = ed.bsCtrlSt ∧ outEd.bsCtrlCnt = ed.bsCtrlCnt ∧
          outEd.bsKnotSt = ed.bsKnotSt ∧ outEd.bsKnotCnt = ed.bsKnotCnt ∧
          outEd.pcStart = ed.pcStart ∧ outEd.pcCnt = ed.pcCnt ∧
          outEd.param0S = ed.param0S ∧ outEd.param1S = ed.param1S :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hmEdAt := vkax_stepEdgeAt_of_stores (p := bp) (m := mf) (ed := outEd)
        (R := VkaxArrayAt 144 VkaxStepEdgeAt outP.edges ((sh.edges.take i.toNat).map fE) ⋆
          VkaxSlotArray 144 VkaxStepEdgeSlot (outP.edges + BitVec.ofNat 64 (144 * (i.toNat + 1)))
            (outC.edgesCap - (i.toNat + 1)) ⋆ Eq mR0)
        he0 he1 he2 he3 hHePos32 hHeNeg32 he6 he7 he8 he9 he10 he11 he12 he13 he14 (by
          unfold VkaxStepFrameAt at hmOk
          rw [show bp + 56#64 + 24#64 = bp + 80#64 by rw [BitVec.add_assoc]; rfl,
              show bp + 56#64 + 48#64 = bp + 104#64 by rw [BitVec.add_assoc]; rfl] at hmOk
          rw [hOutSame.1, hOutSame.2.1, hOutSame.2.2.1, hOutSame.2.2.2.1, hOutSame.2.2.2.2.1,
              hOutSame.2.2.2.2.2.1, hOutSame.2.2.2.2.2.2.1, hOutSame.2.2.2.2.2.2.2.1,
              hOutSame.2.2.2.2.2.2.2.2.1, hOutSame.2.2.2.2.2.2.2.2.2.1,
              hOutSame.2.2.2.2.2.2.2.2.2.2.1, hOutSame.2.2.2.2.2.2.2.2.2.2.2.1,
              hOutSame.2.2.2.2.2.2.2.2.2.2.2.2]
          fperm hmOk)
      apply vkax_wp_add64; dsimp only [Arg.val]
      have hi1 : (i + 1 : BitVec 64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by unfold vkabMaxCount at hneMax; omega)]
      apply hIH7 (i + 1, ()) mf (by rw [hi1]; omega)
      refine ⟨by rw [hi1]; omega, fun j hj hjl => ?_, ?_⟩
      · rw [hi1] at hjl; by_cases hje : j < i.toNat
        · exact hEPrev j hj hje
        · have hjEq : j = i.toNat := by omega
          subst hjEq; exact ⟨hMirOk, hEdOk⟩
      · rw [hi1, vkax_list_take_succ_map fE sh.edges hiLt,
            vkax_arrayAt_append 144 VkaxStepEdgeAt outP.edges]
        simp only [List.length_map, List.length_take, Nat.min_eq_left hi7Le]; fperm hmEdAt
  · dsimp only [Arg.val] at hGe7
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not,
        vkax_bv64_ofNat_toNat (by unfold vkabMaxCount at hneMax; omega)] at hGe7
    have hiEq : i.toNat = sh.edges.length := by omega
    rw [hiEq, List.take_length] at hml7
    have hAllE : edsOk := fun ed hed => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hed; exact hEPrev j hj (hiEq ▸ hj)
    have hW : ((VkaxArrayAt 144 VkaxStepEdgeAt outP.edges (vkaxXformShell mat sh).edges ⋆
        VkaxSlotArray 144 VkaxStepEdgeSlot
          (outP.edges + BitVec.ofNat 64 (144 * (vkaxXformShell mat sh).edges.length))
          (outC.edgesCap - (vkaxXformShell mat sh).edges.length)) ⋆ Eq mR0) ml7 := by
      dsimp only [vkaxXformShell]; simp only [List.length_map]; fperm hml7
    exact hHold.val 1#64 ml7 ⟨fun _ => hAllE, fun _ => rfl⟩
      (fun _ => vkax_eq_to_frame hR0 hW) (fun h => absurd rfl h)

/-- 11. `brep_vkax_xform_shell_geom`: total-correctness shell geometry transform (`verts..edges`).
-/
public theorem vkax_xform_shell_geom_wp (Γ : Env)
    (hGeom1 : Γ.Has "brep_vkax_xform_shell_geom1" vkaxXformShellGeom1Spec)
    (hPk : Γ.Has "brep_vkax_pcurve_pt_kind" vkaxPcurvePtKindSpec)
    (hEdges : Γ.Has "brep_vkax_xform_shell_edges" vkaxXformShellEdgesSpec) :
    ∀ xs m Q X, vkaxXformShellGeomSpec xs m Q X →
      Func.wp Γ brep_vkax_xform_shell_geom.body xs m Q X := by
  dsimp only [brep_vkax_xform_shell_geom, vkaxXformShellGeomSpec]
  rintro ⟨matPtr, ds, hdrPtr, inBPtr, outBPtr, ⟨⟩⟩ m Q X
    ⟨mat, sh, inP, outP, inC, outC, R, hMNe, hMatOk, hdsEq, hHdrOk, hInC, hOutC,
     _, _, _, _, hMem, hR, hQ⟩
  dsimp only at hMNe hdsEq hMem hR hQ
  let cs : Int := (sh.hdr.coordScale : Int)
  let geomOk : Prop :=
    (∀ v ∈ sh.verts, VkaxXformStepPtOk mat v.pt cs) ∧
    (∀ s ∈ sh.surfs, VkaxXformSurfOk mat s) ∧
    (∀ c ∈ sh.ctrlPts, VkaxXformStepPtOk mat c.pt cs) ∧
    (ds.toInt < 0 → ∀ (i : Nat) (hi : i < sh.pcurvePts.length),
      let pk := vkaxPcurvePtKind sh i
      let p := sh.pcurvePts[i]'hi
      pk < 2 ∧ (if pk = 1 then vkaxInStepCoord p.uS else vkaxInStepCoord p.vS)) ∧
    (∀ ed ∈ sh.edges,
      (ds.toInt < 0 → (vkaxMirrorHeIdx? sh ed.heNeg).isSome = true ∧
        (vkaxMirrorHeIdx? sh ed.hePos).isSome = true) ∧
      (vkabCurveLine ≤ ed.curveKind ∧ ed.curveKind ≤ vkabCurveEllipse →
        let axF : Int := if ds.toInt < 0 ∧ ed.curveKind ≠ vkabCurveLine then -1 else 1
        let refF : Int := if ds.toInt < 0 ∧ ed.curveKind = vkabCurveLine then -1 else 1
        VkaxXformStepPtOk mat ed.frame.orig cs ∧
        VkaxXformDir3Ok mat ed.frame.ax axF ∧ VkaxXformDir3Ok mat ed.frame.refDir refF))
  have hHold : VkaxHoldPost (∀ rc m',
      (rc = 1#64 ↔ geomOk) →
      (rc = 1#64 → (VkaxShellGeomWritten outP (vkaxXformShell mat sh) outC ⋆ R) m') →
      (rc ≠ 1#64 → (VkaxShellGeomSlots outP outC ⋆ R) m') → Q (rc, ()) m') := ⟨hQ⟩
  clear hQ
  obtain ⟨mW0, mR0, hu0, hdj0, hW0, hR0⟩ := sep_iff.mp hMem
  have hMem0 : (VkaxShellGeomSlots outP outC ⋆ Eq mR0) m :=
    sep_iff.mpr ⟨mW0, mR0, hu0, hdj0, hW0, rfl⟩
  have hMatRo0 := (hR mR0 hR0).1
  have hHdrRo0 := (hR mR0 hR0).2.1
  have hInBRo0 := (hR mR0 hR0).2.2.1
  have hInArr0 := (hR mR0 hR0).2.2.2.1
  have hOutBRo0 := (hR mR0 hR0).2.2.2.2
  have hHdrOkSave := hHdrOk; have hInCSave := hInC; have hOutCSave := hOutC
  have hHdrRoSave := hHdrRo0; have hInBRoSave := hInBRo0; have hInArrSave := hInArr0
  have hOutBRoSave := hOutBRo0
  rcases hHdrOk with ⟨_, _, hnvLen, _, _, hnsuLen, _, hncpLen, _, hnkLen,
    _, hnppLen, hnpcMax, hnpcLen, _⟩
  rcases hOutC with ⟨hvCap, hsuCap, hcpCap, hkCap, hppCap, hpcCap, _, _⟩
  rcases hHdrRo0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, lhNPc, _⟩
  rcases hInBRo0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, liPc, _⟩
  rcases hOutBRo0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, loPp, _, loPc, _⟩
  rcases hInArr0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, hiPc, _⟩
  have hRestoreG1 : ∀ mF P,
      (VkaxShellGeom1Written outP (vkaxXformShell mat sh) outC ⋆ P) mF →
      (VkaxShellGeom1Slots outP outC ⋆ P) mF := fun mF P hmF => by
    unfold VkaxShellGeom1Written at hmF; dsimp only [vkaxXformShell] at hmF
    simp only [List.length_map] at hmF
    have h1 := vkax_array_restore_words (cap := outC.knotsCap)
      (fun _ _ _ => vkax_stepKnotAt_to_slots) (xs := sh.knots) rfl (by omega) (by fperm hmF)
    have h2 := vkax_array_restore_words (cap := outC.ctrlCap)
      (fun _ _ _ => vkax_stepCtrlPtAt_to_slots)
      (xs := sh.ctrlPts.map fun c => { c with pt := vkaxXformStepPt mat c.pt cs })
      (by rw [List.length_map]) (by omega) (by fperm h1)
    have h3 := vkax_array_restore_surf (cap := outC.surfsCap)
      (xs := sh.surfs.map (vkaxXformSurf mat)) (by rw [List.length_map]) (by omega) (by fperm h2)
    have h4 := vkax_array_restore_words (cap := outC.vertsCap)
      (fun _ _ _ => vkax_stepVertAt_to_slots)
      (xs := sh.verts.map fun v => { v with pt := vkaxXformStepPt mat v.pt cs })
      (by rw [List.length_map]) (by omega) (by fperm h3)
    unfold VkaxShellGeom1Slots; fperm h4
  have hMemG1 : (VkaxShellGeom1Slots outP outC ⋆
      VkaxArraySlots 2 outP.pcurvePts outC.pcurvePtCap ⋆
      VkaxSlotArray 32 VkaxStepPcurveSlot outP.pcurves outC.pcurvesCap ⋆
      VkaxSlotArray 144 VkaxStepEdgeSlot outP.edges outC.edgesCap ⋆ Eq mR0) m := by
    unfold VkaxShellGeomSlots at hMem0; unfold VkaxShellGeom1Slots; fperm hMem0
  unfold Func.wp brep_vkax_xform_shell_geom_body
  apply wp_call_of_spec; apply hGeom1; dsimp only [vals, Arg.val, vkaxXformShellGeom1Spec]
  refine ⟨mat, sh, inP, outP, inC, outC, _, hMNe, hMatOk, hHdrOkSave, hInCSave, hOutCSave,
    by fperm hMemG1, by intro mF hmF; exact
      ⟨vkax_frame_eq_mat3 (fperm% hmF) hMatRo0, vkax_frame_eq_shellHdr (fperm% hmF) hHdrRoSave,
       vkax_frame_eq_shellBufs (fperm% hmF) hInBRoSave,
       vkax_frame_eq_shellArrs (fperm% hmF) hInArrSave,
       vkax_frame_eq_shellBufs (fperm% hmF) hOutBRoSave⟩,
    fun rc1 ml4 hRc1Iff hRc1Ok hRc1Bad => ?_⟩
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
  refine ⟨fun hNe1 => ?_, fun hEq1 => ?_⟩
  · dsimp only [Arg.val] at hNe1; rw [decide_eq_true_iff] at hNe1
    have hSlots : (VkaxShellGeomSlots outP outC ⋆ Eq mR0) ml4 := by
      have hb := hRc1Bad hNe1; unfold VkaxShellGeom1Slots at hb; unfold VkaxShellGeomSlots; fperm hb
    exact hHold.val rc1 ml4
      ⟨fun h => absurd h hNe1, fun h => False.elim (hNe1 (hRc1Iff.mpr ⟨h.1, h.2.1, h.2.2.1⟩))⟩
      (fun h => absurd h hNe1) (fun _ => vkax_eq_to_frame hR0 hSlots)
  · dsimp only [Arg.val] at hEq1; rw [decide_eq_false_iff_not, Classical.not_not] at hEq1
    obtain ⟨hAllV, hAllSu, hAllCp⟩ := hRc1Iff.mp hEq1
    have hml4 := hRc1Ok hEq1
    refine vkax_wp_geom_loop_pcurvePts hPk hdsEq hHdrOkSave hHdrRoSave hInBRoSave hInArrSave
      hppCap loPp (by fperm hml4) (fun m2 hBad hRest => ?_) fun ml5 hAllPp hml5 => ?_
    · have h1 := hRestoreG1 m2 _ (by fperm hRest)
      have hSlots : (VkaxShellGeomSlots outP outC ⋆ Eq mR0) m2 := by
        unfold VkaxShellGeom1Slots at h1; unfold VkaxShellGeomSlots; fperm h1
      exact hHold.val 3#64 m2 (vkax_fail3_iff fun h => hBad h.2.2.2.1)
        (fun h => absurd h (by decide)) (fun _ => vkax_eq_to_frame hR0 hSlots)
    refine vkax_wp_geom_loop_pcurves hnpcMax hnpcLen hpcCap lhNPc liPc loPc hiPc (by fperm hml5)
      fun ml6 hml6 => ?_
    apply wp_call_of_spec; apply hEdges; dsimp only [vals, Arg.val, vkaxXformShellEdgesSpec]
    refine ⟨mat, sh, inP, outP, inC, outC, _, hMatOk, hdsEq, hHdrOkSave, hInCSave, hOutCSave,
      by fperm hml6, by intro mF hmF; exact
        ⟨vkax_frame_eq_mat3 (fperm% hmF) hMatRo0, vkax_frame_eq_shellHdr (fperm% hmF) hHdrRoSave,
         vkax_frame_eq_shellBufs (fperm% hmF) hInBRoSave,
         vkax_frame_eq_shellArrs (fperm% hmF) hInArrSave,
         vkax_frame_eq_shellBufs (fperm% hmF) hOutBRoSave⟩,
      fun rc2 ml7 hRc2Iff hRc2Ok hRc2Bad => ?_⟩
    by_cases hEq2 : rc2 = 1#64
    · subst hEq2
      have hAllE := hRc2Iff.mp rfl
      have hml7 := hRc2Ok rfl
      have hmW : (VkaxShellGeomWritten outP (vkaxXformShell mat sh) outC ⋆ Eq mR0) ml7 := by
        unfold VkaxShellGeom1Written at hml7; unfold VkaxShellGeomWritten
        dsimp only [vkaxXformShell] at hml7 ⊢
        simp only [List.length_map, List.length_range] at hml7 ⊢
        fperm hml7
      exact hHold.val 1#64 ml7 ⟨fun _ => ⟨hAllV, hAllSu, hAllCp, hAllPp, hAllE⟩, fun _ => rfl⟩
        (fun _ => vkax_eq_to_frame hR0 hmW) (fun h => absurd rfl h)
    · have hml7 := hRc2Bad hEq2
      have h1 := vkax_array_restore_slot (cap := outC.pcurvesCap)
        (fun _ _ _ hx => vkax_stepPcurveAt_to_slot hx) (xs := sh.pcurves) rfl (by omega)
        (by fperm hml7)
      have h2 := vkax_array_restore_words (cap := outC.pcurvePtCap)
        (fun _ _ _ => vkax_stepPt2At_to_slots)
        (xs := (List.range sh.pcurvePts.length).map fun i =>
          let p := sh.pcurvePts.getD i default
          if vkaxMatDetSign mat < 0 then
            if vkaxPcurvePtKind sh i = 1 then { p with uS := -p.uS } else { p with vS := -p.vS }
          else p) (k := sh.pcurvePts.length) (by simp) (by omega) (by fperm h1)
      have h3 := hRestoreG1 ml7 _ (by fperm h2)
      have hSlots : (VkaxShellGeomSlots outP outC ⋆ Eq mR0) ml7 := by
        unfold VkaxShellGeom1Slots at h3; unfold VkaxShellGeomSlots; fperm h3
      exact hHold.val rc2 ml7
        ⟨fun h => absurd h hEq2, fun h => False.elim (hEq2 (hRc2Iff.mpr h.2.2.2.2))⟩
        (fun h => absurd h hEq2) (fun _ => vkax_eq_to_frame hR0 hSlots)

/-! ## 3. Axiom Guards (`100% #assert_std3`) -/

#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_stepEdgeAt_of_stores
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_xform_shell_geom1_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_xform_edge_frame_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_xform_shell_edges_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_xform_shell_geom_wp

end LeanQbe.T.Examples.BRep.Proofs
