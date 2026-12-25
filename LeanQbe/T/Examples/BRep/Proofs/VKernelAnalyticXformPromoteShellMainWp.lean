/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticXform
public import LeanQbe.T.Examples.BRep.Spec.VKernelAnalyticXform
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformPromoteMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformSurfCsgWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformShellWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformShellMainWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformPromoteCsgWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformPromoteShellWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformPromoteShellMainHelpers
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
# FrameCalc V2.10 Polyhedral Shell Promotion Main Export WP Proof (`18`) for Stage P2
  (`BRep/Proofs/VKernelAnalyticXformPromoteShellMainWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 450` lines) Tier-1 total-
correctness WP proof for Function `18`:
- `vkax_promote_poly_shell_wp` (**[EXPORT 6]**)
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

/-! ## 1. Local AST & Loop-Predicate Abbreviations -/

private abbrev vkaxOp2 (c : OpCode [i64, i64] [i64]) (a b : Arg Val i64) : Op Val [i64] :=
  { sig := [i64, i64], code := c, args := (a, b, ()) }

private abbrev vkaxCmp (op : CmpOp) (a b : Arg Val i64) : Op Val [Ty.bool] :=
  { sig := [i64, i64], code := OpCode.cmp op i64 Ty.bool rfl, args := (a, b, ()) }

private abbrev VkaxLoopOkAt (sh : VkPolyShellModel) (l : Nat) (hl : l < sh.loops.length) : Prop :=
  let lp := sh.loops[l]'hl
  lp.faceId < sh.hdr.nFaces ∧ 2 ≤ lp.nHes ∧
  lp.firstHe = (sh.loops.take l).foldl (fun a x => a + x.nHes) 0 ∧
  lp.firstHe ≤ sh.hdr.nHes ∧ lp.nHes ≤ sh.hdr.nHes - lp.firstHe ∧ lp.isHole ≤ 1 ∧
  (∀ k, k < lp.nHes →
    let cur := vkPolyHeWalk sh.hes lp.firstHe k
    lp.firstHe ≤ cur ∧ cur < lp.firstHe + lp.nHes ∧ (0 < k → cur ≠ lp.firstHe) ∧
    (sh.hes.getD cur default).next < sh.hdr.nHes) ∧
  vkPolyHeWalk sh.hes lp.firstHe lp.nHes = lp.firstHe ∧
  (∀ k, k < lp.nHes → (sh.hes.getD (lp.firstHe + k) default).loopId = l)

private abbrev VkaxFaceOkAt (sh : VkPolyShellModel) (f : Nat) (hf : f < sh.faces.length) : Prop :=
  let fc := sh.faces[f]'hf
  fc.surfId < sh.hdr.nSurfs ∧ 1 ≤ fc.nLoops ∧
  fc.firstLoop = (sh.faces.take f).foldl (fun a x => a + x.nLoops) 0 ∧
  fc.firstLoop ≤ sh.hdr.nLoops ∧ fc.nLoops ≤ sh.hdr.nLoops - fc.firstLoop ∧
  fc.topoTag < 2 ^ 64 ∧ (sh.loops.getD fc.firstLoop default).isHole = 0 ∧
  (∀ k, k < fc.nLoops → (sh.loops.getD (fc.firstLoop + k) default).faceId = f) ∧
  (∀ k, 1 ≤ k → k < fc.nLoops → (sh.loops.getD (fc.firstLoop + k) default).isHole = 1)

private abbrev vkaxShellStoreLoopExpr (outBPtr iv fhe nhc ih fid : BitVec 64)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var outBPtr) (Arg.imm 128)) fun q0 =>
  Expr.load i64 (Arg.var q0.fst) fun lq0 =>
  Expr.let_ (vkaxOp2 (OpCode.mul i64) (Arg.var iv) (Arg.imm 16)) fun q1 =>
  Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var lq0) (Arg.var q1.fst)) fun q2 =>
  Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var fhe, ()) } fun t0 =>
  Expr.store (t := i32) (Arg.var t0.fst) (Arg.var q2.fst)
  (Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var outBPtr) (Arg.imm 128)) fun q0 =>
   Expr.load i64 (Arg.var q0.fst) fun lq0 =>
   Expr.let_ (vkaxOp2 (OpCode.mul i64) (Arg.var iv) (Arg.imm 16)) fun q1 =>
   Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var lq0) (Arg.var q1.fst)) fun q2 =>
   Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var nhc, ()) } fun t1 =>
   Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var q2.fst) (Arg.imm 4)) fun q3 =>
   Expr.store (t := i32) (Arg.var t1.fst) (Arg.var q3.fst)
   (Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var outBPtr) (Arg.imm 128)) fun q0 =>
    Expr.load i64 (Arg.var q0.fst) fun lq0 =>
    Expr.let_ (vkaxOp2 (OpCode.mul i64) (Arg.var iv) (Arg.imm 16)) fun q1 =>
    Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var lq0) (Arg.var q1.fst)) fun q2 =>
    Expr.let_ (vkaxOp2 (OpCode.sub i64) (Arg.imm 1) (Arg.var ih)) fun sub1 =>
    Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var sub1.fst, ()) } fun t2 =>
    Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var q2.fst) (Arg.imm 8)) fun q3 =>
    Expr.store (t := i32) (Arg.var t2.fst) (Arg.var q3.fst)
    (Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var outBPtr) (Arg.imm 128)) fun q0 =>
     Expr.load i64 (Arg.var q0.fst) fun lq0 =>
     Expr.let_ (vkaxOp2 (OpCode.mul i64) (Arg.var iv) (Arg.imm 16)) fun q1 =>
     Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var lq0) (Arg.var q1.fst)) fun q2 =>
     Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var fid, ()) } fun t3 =>
     Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var q2.fst) (Arg.imm 12)) fun q3 =>
     Expr.store (t := i32) (Arg.var t3.fst) (Arg.var q3.fst) k)))

private abbrev vkaxShellStoreFaceExpr (outBPtr iv sid flp nlc : BitVec 64)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  let stF (off : BitVec 64) (vA : Arg Val i64) (nxt : Expr Val Cont [i64]) :
      Expr Val Cont [i64] :=
    Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var outBPtr) (Arg.imm 144)) fun p =>
    Expr.load i64 (Arg.var p.fst) fun ld =>
    Expr.let_ (vkaxOp2 (OpCode.mul i64) (Arg.var iv) (Arg.imm 64)) fun p1 =>
    Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var ld) (Arg.var p1.fst)) fun p2 =>
    Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var p2.fst) (Arg.imm off)) fun p3 =>
    Expr.store vA (Arg.var p3.fst) nxt
  Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var outBPtr) (Arg.imm 144)) fun r0 =>
  Expr.load i64 (Arg.var r0.fst) fun lr0 =>
  Expr.let_ (vkaxOp2 (OpCode.mul i64) (Arg.var iv) (Arg.imm 64)) fun r1 =>
  Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var lr0) (Arg.var r1.fst)) fun r2 =>
  Expr.store (t := i64) (Arg.var iv) (Arg.var r2.fst)
  (stF 8 (Arg.imm 0) (stF 16 (Arg.var sid) (stF 24 (Arg.imm 1) (stF 32 (Arg.var flp)
   (stF 40 (Arg.var nlc) (stF 48 (Arg.imm 0) (stF 56 (Arg.imm 0) k)))))))

/-! ## 2. Loop 2 (Planar Surface Promotion) Factored Helpers -/

private def vkaxShellVertScanExpr (bufsPtr outBPtr nv i aB bB cB dB : BitVec 64)
    (kCont : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  let ldV (vi off : BitVec 64) (kf : BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
    Expr.load i64 (Arg.var bufsPtr) fun ld =>
    Expr.let_ (vkaxOp2 (OpCode.mul i64) (Arg.var vi) (Arg.imm 32)) fun p1 =>
    Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var ld) (Arg.var p1.fst)) fun p2 =>
    Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var p2.fst) (Arg.imm off)) fun p3 =>
    Expr.load i64 (Arg.var p3.fst) kf
  let stC (off vVal : BitVec 64) (nxt : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
    Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var outBPtr) (Arg.imm 16)) fun p0 =>
    Expr.load i64 (Arg.var p0.fst) fun ld =>
    Expr.let_ (vkaxOp2 (OpCode.mul i64) (Arg.var i) (Arg.imm 128)) fun p1 =>
    Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var ld) (Arg.var p1.fst)) fun p2 =>
    Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var p2.fst) (Arg.imm off)) fun p3 =>
    Expr.store (t := i64) (Arg.var vVal) (Arg.var p3.fst) nxt
  Expr.group (sig := [[i64, i64]])
    (fun Jv => Blocks.cons (fun pv =>
      Expr.group (sig := [[]])
        (fun _ => Blocks.cons (fun _ =>
          Expr.group (sig := [[]])
            (fun _ => Blocks.cons (fun _ => kCont) Blocks.nil)
            (fun Jdn =>
              Expr.let_ (vkaxCmp CmpOp.eq (Arg.var pv.fst) (Arg.imm 0)) fun cF =>
              Expr.jnz (Arg.var cF.fst)
                (Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var outBPtr) (Arg.imm 16)) fun ps0 =>
                 Expr.load i64 (Arg.var ps0.fst) fun ldS =>
                 Expr.let_ (vkaxOp2 (OpCode.mul i64) (Arg.var i) (Arg.imm 128)) fun ps1 =>
                 Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var ldS) (Arg.var ps1.fst)) fun ps2 =>
                 Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                   "brep_vkax_find_orig_axis"
                   (Arg.var aB, Arg.var bB, Arg.var cB, Arg.var dB, Arg.var ps2.fst, ()) fun ro =>
                 Expr.let_ (vkaxCmp CmpOp.ne (Arg.var ro.fst) (Arg.imm 1)) fun cRo =>
                 Expr.jnz (Arg.var cRo.fst) (Expr.ret (Arg.var ro.fst, ())) (Expr.jump Jdn.fst ()))
                (Expr.jump Jdn.fst ()))) Blocks.nil)
        (fun Jex =>
          Expr.let_ (vkaxCmp CmpOp.ult (Arg.var pv.snd.fst) (Arg.var nv)) fun cVi =>
          Expr.jnz (Arg.var cVi.fst)
            (Expr.let_ (vkaxCmp CmpOp.eq (Arg.var pv.fst) (Arg.imm 0)) fun cF0 =>
             Expr.jnz (Arg.var cF0.fst)
               (Expr.load i64 (Arg.var bufsPtr) fun ld0 =>
                Expr.let_ (vkaxOp2 (OpCode.mul i64) (Arg.var pv.snd.fst) (Arg.imm 32)) fun px1 =>
                Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var ld0) (Arg.var px1.fst)) fun px2 =>
                Expr.load i64 (Arg.var px2.fst) fun vx =>
                ldV pv.snd.fst 8 fun vy => ldV pv.snd.fst 16 fun vz =>
                Expr.group (sig := [[i64]])
                  (fun _ => Blocks.cons (fun pf =>
                    Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var pv.snd.fst) (Arg.imm 1)) fun viN =>
                    Expr.jump Jv.fst (Arg.var pf.fst, Arg.var viN.fst, ())) Blocks.nil)
                  (fun Jk =>
                    Expr.let_ (vkaxOp2 (OpCode.mul i64) (Arg.var aB) (Arg.var vx)) fun m1 =>
                    Expr.let_ (vkaxOp2 (OpCode.mul i64) (Arg.var bB) (Arg.var vy)) fun m2 =>
                    Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var m1.fst) (Arg.var m2.fst)) fun s1 =>
                    Expr.let_ (vkaxOp2 (OpCode.mul i64) (Arg.var cB) (Arg.var vz)) fun m3 =>
                    Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var s1.fst) (Arg.var m3.fst)) fun s2 =>
                    Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var s2.fst) (Arg.var dB)) fun dot =>
                    Expr.let_ (vkaxCmp CmpOp.eq (Arg.var dot.fst) (Arg.imm 0)) fun cD =>
                    Expr.jnz (Arg.var cD.fst)
                      (stC 16 vx (stC 24 vy (stC 32 vz (Expr.jump Jk.fst (Arg.imm 1, ())))))
                      (Expr.jump Jk.fst (Arg.var pv.fst, ()))))
               (Expr.jump Jex.fst ()))
            (Expr.jump Jex.fst ()))) Blocks.nil)
    (fun Jv => Expr.jump Jv.fst (Arg.imm 0, Arg.imm 0, ()))

private theorem vkax_promote_shell_vert_scan_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hAxis : Γ.Has "brep_vkax_find_orig_axis" vkaxFindOrigAxisSpec)
    {bufsPtr outBPtr vP sOutPtr i : BitVec 64} {sh : VkPolyShellModel}
    {pl : Plane3D} {P : Mem 64 → Prop} {mR0 mF : Mem 64} {kCont : Expr Val Cont [i64]}
    (hnvLen : sh.hdr.nVerts = sh.verts.length) (hnvMax : sh.hdr.nVerts ≤ vkabMaxCount)
    (hPlB : pl.Bounded)
    (hAllV : ∀ v ∈ sh.verts, v.w = 1 ∧ vkabInCoord v.x ∧ vkabInCoord v.y ∧ vkabInCoord v.z)
    (lbV : loadVal mR0 i64 bufsPtr = some vP)
    (loSu : loadVal mR0 i64 (outBPtr + 16#64) = some sOutPtr)
    (hVArr : ∀ (j : Nat) (hj : j < sh.verts.length),
      VkaxPolyVertRoAt (vP + BitVec.ofNat 64 (32 * j)) (sh.verts[j]'hj) mR0)
    (hmF : (VkaxSurfFrameOnlyAt (sOutPtr + BitVec.ofNat 64 (128 * i.toNat))
              (vkaxBuildPlaneFrame pl.a pl.b pl.c i.toNat 0 0 0) ⋆ P ⋆ Eq mR0) mF)
    (hFailAxis : ∀ (ro : BitVec 64) (mA : Mem 64), ro ≠ 1#64 →
      (vkaxFindPlaneOrig? sh.verts pl.a pl.b pl.c pl.d).isSome ≠ true →
      (VkaxSurfSlot (sOutPtr + BitVec.ofNat 64 (128 * i.toNat)) ⋆ P ⋆ Eq mR0) mA →
      Q (ro, ()) mA)
    (hk : ∀ mDone,
      (vkaxFindPlaneOrig? sh.verts pl.a pl.b pl.c pl.d).isSome = true →
      (let pO := (vkaxFindPlaneOrig? sh.verts pl.a pl.b pl.c pl.d).getD (0, 0, 0)
       VkaxSurfAt (sOutPtr + BitVec.ofNat 64 (128 * i.toNat))
         (vkaxBuildPlaneFrame pl.a pl.b pl.c i.toNat pO.1 pO.2.1 pO.2.2) ⋆
       P ⋆ Eq mR0) mDone → wp Γ Q X kCont mDone) :
    wp Γ Q X
      (vkaxShellVertScanExpr bufsPtr outBPtr (BitVec.ofNat 64 sh.hdr.nVerts) i
        (BitVec.ofInt 64 pl.a) (BitVec.ofInt 64 pl.b) (BitVec.ofInt 64 pl.c)
        (BitVec.ofInt 64 pl.d) kCont) mF := by
  dsimp only [vkaxShellVertScanExpr]
  have hnv64 : sh.hdr.nVerts < 2 ^ 64 := by unfold vkabMaxCount at hnvMax; omega
  have hiM128 := vkax_bv64_mul_stride_var i 128 (by decide)
  have hIa : (BitVec.ofInt 64 pl.a).toInt = pl.a :=
    vkax_bv64_ofInt_toInt (by
      have := hPlB.1; have := hPlB.2.1; unfold bsp3dCoordBound at *; unfold vkabInI64; omega)
  have hIb : (BitVec.ofInt 64 pl.b).toInt = pl.b :=
    vkax_bv64_ofInt_toInt (by
      have := hPlB.2.2.1; have := hPlB.2.2.2.1
      unfold bsp3dCoordBound at *; unfold vkabInI64; omega)
  have hIc : (BitVec.ofInt 64 pl.c).toInt = pl.c :=
    vkax_bv64_ofInt_toInt (by
      have := hPlB.2.2.2.2.1; have := hPlB.2.2.2.2.2.1
      unfold bsp3dCoordBound at *; unfold vkabInI64; omega)
  have hd64 : vkabInI64 pl.d := by
    have := hPlB.2.2.2.2.2.2.1; have := hPlB.2.2.2.2.2.2.2.1
    unfold bsp3dPlaneDBound at *; unfold vkabInI64; omega
  let bp := sOutPtr + BitVec.ofNat 64 (128 * i.toNat)
  let frS := vkaxBuildPlaneFrame pl.a pl.b pl.c i.toNat 0 0 0
  obtain ⟨mFr1, mFr2, huFr, hdjFr, ⟨hFrRng, hFrCells⟩, hmFr2⟩ :=
    sep_iff.mp (fperm% hmF : (VkaxSurfFrameOnlyAt bp frS ⋆ (P ⋆ Eq mR0)) mF)
  let frameRest : Mem 64 → Prop :=
    cell (t := i32) bp (BitVec.ofNat 32 frS.surfId) ⋆
    cell (t := i32) (bp + 4#64) (BitVec.ofNat 32 frS.kind) ⋆
    cell64 (bp + 8#64) (BitVec.ofNat 64 frS.frameScale) ⋆
    cell64 (bp + 40#64) (BitVec.ofInt 64 frS.ux) ⋆
    cell64 (bp + 48#64) (BitVec.ofInt 64 frS.uy) ⋆
    cell64 (bp + 56#64) (BitVec.ofInt 64 frS.uz) ⋆
    cell64 (bp + 64#64) (BitVec.ofInt 64 frS.vx) ⋆
    cell64 (bp + 72#64) (BitVec.ofInt 64 frS.vy) ⋆
    cell64 (bp + 80#64) (BitVec.ofInt 64 frS.vz) ⋆
    cell64 (bp + 88#64) (BitVec.ofInt 64 frS.wx) ⋆
    cell64 (bp + 96#64) (BitVec.ofInt 64 frS.wy) ⋆
    cell64 (bp + 104#64) (BitVec.ofInt 64 frS.wz) ⋆
    cell64 (bp + 112#64) (BitVec.ofInt 64 frS.r1) ⋆
    cell64 (bp + 120#64) (BitVec.ofInt 64 frS.r2)
  have hmFUnp : (VkaxWord64Slots (bp + 16#64) 3 ⋆ frameRest ⋆ P ⋆ Eq mR0) mF := by
    have h1 : ((VkaxWord64Slots (bp + 16#64) 3 ⋆ frameRest) ⋆ _) mF :=
      sep_iff.mpr ⟨mFr1, mFr2, huFr, hdjFr, by dsimp only [frameRest]; fperm hFrCells, hmFr2⟩
    fperm h1
  floop_inv
    (inv := fun (found, vi, ()) mv => vi.toNat ≤ sh.verts.length ∧
      ((found = 0#64 ∧
        vkaxScanVertsOrig? sh.verts pl.a pl.b pl.c pl.d =
          vkaxScanVertsOrig? (sh.verts.drop vi.toNat) pl.a pl.b pl.c pl.d ∧
        (VkaxWord64Slots (bp + 16#64) 3 ⋆ frameRest ⋆ P ⋆ Eq mR0) mv) ∨
       (found = 1#64 ∧ ∃ ox oy oz,
        vkaxScanVertsOrig? sh.verts pl.a pl.b pl.c pl.d = some (ox, oy, oz) ∧
        (VkaxStepVec3At (bp + 16#64) ⟨ox, oy, oz⟩ ⋆ frameRest ⋆ P ⋆ Eq mR0) mv)))
    (μ := fun (_, vi, ()) => sh.verts.length - vi.toNat)
  · fjump
    have h0n : (0 : BitVec 64).toNat = 0 := rfl
    exact ⟨by rw [h0n]; exact Nat.zero_le _, Or.inl ⟨rfl, by rw [h0n]; simp, hmFUnp⟩⟩
  rename_i mv hIHv hviLe hVSt
  let postScan : Prop :=
    (found = 0#64 ∧ vkaxScanVertsOrig? sh.verts pl.a pl.b pl.c pl.d = none ∧
     (VkaxWord64Slots (bp + 16#64) 3 ⋆ frameRest ⋆ P ⋆ Eq mR0) mv) ∨
    (found = 1#64 ∧ ∃ ox oy oz,
     vkaxScanVertsOrig? sh.verts pl.a pl.b pl.c pl.d = some (ox, oy, oz) ∧
     (VkaxStepVec3At (bp + 16#64) ⟨ox, oy, oz⟩ ⋆ frameRest ⋆ P ⋆ Eq mR0) mv)
  apply wp_join_group (ts := []) (P := fun () mEx => mv = mEx ∧ postScan)
  · rintro _Jex ⟨⟩ _ ⟨rfl, hPS⟩
    apply wp_join_group (ts := [])
      (P := fun () mDone =>
        (vkaxFindPlaneOrig? sh.verts pl.a pl.b pl.c pl.d).isSome = true ∧
        (let pO := (vkaxFindPlaneOrig? sh.verts pl.a pl.b pl.c pl.d).getD (0, 0, 0)
         VkaxSurfAt bp (vkaxBuildPlaneFrame pl.a pl.b pl.c i.toNat pO.1 pO.2.1 pO.2.2) ⋆
         P ⋆ Eq mR0) mDone)
    · rintro _Jdn ⟨⟩ mDone ⟨hOrigSome, hmDone⟩
      exact hk mDone hOrigSome hmDone
    · intro _Jdn _hJdn
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
      refine ⟨fun hF0 => ?_, fun hF1 => ?_⟩
      · dsimp only [Arg.val] at hF0; rw [decide_eq_true_iff] at hF0
        rcases hPS with ⟨_, hScanNone, hmv⟩ | ⟨h1, _⟩
        · have hFindEq : vkaxFindPlaneOrig? sh.verts pl.a pl.b pl.c pl.d =
              vkaxFindOrigAxis? pl.a pl.b pl.c pl.d := by
            unfold vkaxFindPlaneOrig?; rw [hScanNone]
          apply vkax_wp_add64; dsimp only [Arg.val]
          rw [show (outBPtr + 16 : BitVec 64) = outBPtr + 16#64 from rfl]
          apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmv) loSu)
          apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
          rw [show (i * 128 : BitVec 64) = i * 128#64 from rfl, hiM128]
          apply wp_call_of_spec; apply hAxis; dsimp only [vals, Arg.val, vkaxFindOrigAxisSpec]
          refine ⟨_, by rw [hIa]; exact hPlB.1, by rw [hIa]; exact hPlB.2.1,
            by rw [hIb]; exact hPlB.2.2.1, by rw [hIb]; exact hPlB.2.2.2.1,
            by rw [hIc]; exact hPlB.2.2.2.2.1, by rw [hIc]; exact hPlB.2.2.2.2.2.1,
            by rw [vkax_bv64_ofInt_toInt hd64]; exact hPlB.2.2.2.2.2.2.1,
            by rw [vkax_bv64_ofInt_toInt hd64]; exact hPlB.2.2.2.2.2.2.2.1,
            by fperm hmv, fun ro mA hRoIff hRoOk hRoBad => ?_⟩
          rw [hIa, hIb, hIc, vkax_bv64_ofInt_toInt hd64] at hRoIff hRoOk
          apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
          refine ⟨fun hRoNe => ?_, fun hRoEq => ?_⟩
          · dsimp only [Arg.val] at hRoNe; rw [decide_eq_true_iff] at hRoNe
            have hNotOr : (vkaxFindPlaneOrig? sh.verts pl.a pl.b pl.c pl.d).isSome ≠ true :=
              fun hS => hRoNe (hRoIff.mpr (hFindEq ▸ hS))
            have hmAB := hRoBad hRoNe
            obtain ⟨mX, mY, u, d, hmX, hmY⟩ :=
              sep_iff.mp (fperm% hmAB : ((VkaxWord64Slots (bp + 16#64) 3 ⋆ frameRest) ⋆ _) mA)
            have hFrBack : (VkaxSurfFrameOnlyAt bp frS ⋆ (P ⋆ Eq mR0)) mA :=
              sep_iff.mpr ⟨mX, mY, u, d, ⟨hFrRng, by dsimp only [frameRest] at hmX; fperm hmX⟩,
                by fperm hmY⟩
            exact hFailAxis ro mA hRoNe hNotOr (by fperm (vkax_surfFrameOnly_to_slot hFrBack))
          · dsimp only [Arg.val] at hRoEq; rw [decide_eq_false_iff_not, Classical.not_not] at hRoEq
            have hAxSome := hRoIff.mp hRoEq
            have hOrigSome : (vkaxFindPlaneOrig? sh.verts pl.a pl.b pl.c pl.d).isSome = true :=
              hFindEq.symm ▸ hAxSome
            have hmA := hRoOk hRoEq
            let pO := (vkaxFindOrigAxis? pl.a pl.b pl.c pl.d).getD (0, 0, 0)
            have hpOEq : vkaxFindPlaneOrig? sh.verts pl.a pl.b pl.c pl.d =
                some (pO.1, pO.2.1, pO.2.2) := by
              rw [hFindEq]; cases hAx : vkaxFindOrigAxis? pl.a pl.b pl.c pl.d with
              | none => rw [hAx] at hAxSome; exact Bool.noConfusion hAxSome
              | some pt => simp [pO, hAx]
            have ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩, _⟩ := vkax_findPlaneOrig_sound hpOEq
            unfold vkabCoordBound at hx1 hx2 hy1 hy2 hz1 hz2
            have hSAt := vkax_surfFrameOnly_join_orig (p := bp) (s := frS)
              (ox := pO.1) (oy := pO.2.1) (oz := pO.2.2)
              (by unfold vkabInI64; omega) (by unfold vkabInI64; omega)
              (by unfold vkabInI64; omega) (by dsimp only [frameRest] at hmA; fperm hmA) hFrRng
            dsimp only [frS] at hSAt
            rw [vkax_buildPlaneFrame_with_orig_s] at hSAt
            have hfEq : (vkaxFindPlaneOrig? sh.verts pl.a pl.b pl.c pl.d).getD (0, 0, 0) = pO := by
              rw [hFindEq]
            rw [wp_jump]; exact _hJdn () mA ⟨hOrigSome, by rw [hfEq]; fperm hSAt⟩
        · rw [h1] at hF0; exact absurd hF0 (by decide)
      · dsimp only [Arg.val] at hF1; rw [decide_eq_false_iff_not] at hF1
        rcases hPS with ⟨h0, _⟩ | ⟨_, ox, oy, oz, hScanSome, hmv⟩
        · exact absurd h0 hF1
        · have hFindSome : vkaxFindPlaneOrig? sh.verts pl.a pl.b pl.c pl.d = some (ox, oy, oz) := by
            unfold vkaxFindPlaneOrig?; rw [hScanSome]
          have hOrigSome : (vkaxFindPlaneOrig? sh.verts pl.a pl.b pl.c pl.d).isSome = true := by
            rw [hFindSome]; rfl
          have ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩, _⟩ := vkax_findPlaneOrig_sound hFindSome
          unfold vkabCoordBound at hx1 hx2 hy1 hy2 hz1 hz2
          have hSAt := vkax_surfFrameOnly_join_orig (p := bp) (s := frS) (ox := ox) (oy := oy)
            (oz := oz) (by unfold vkabInI64; omega) (by unfold vkabInI64; omega)
            (by unfold vkabInI64; omega) (by dsimp only [frameRest] at hmv; fperm hmv) hFrRng
          dsimp only [frS] at hSAt
          rw [vkax_buildPlaneFrame_with_orig_s] at hSAt
          rw [wp_jump]; exact _hJdn () mv ⟨hOrigSome, by rw [hFindSome]; fperm hSAt⟩
  · intro _Jex _hJex
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat hnv64, wp_jnz]
    refine ⟨fun hViLt => ?_, fun hViGe => ?_⟩
    · dsimp only [Arg.val] at hViLt; rw [decide_eq_true_iff] at hViLt
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
      refine ⟨fun hF0 => ?_, fun hFNe0 => ?_⟩
      · dsimp only [Arg.val] at hF0; rw [decide_eq_true_iff] at hF0
        rcases hVSt with ⟨_, hScanEq, hmv⟩ | ⟨h1, _⟩
        · have hviLt : vi.toNat < sh.verts.length := hnvLen ▸ hViLt
          have hviM := vkax_bv64_mul_stride_var vi 32 (by decide)
          let v := sh.verts[vi.toNat]'hviLt
          have hvB := hAllV v (List.getElem_mem hviLt)
          rcases hVArr vi.toNat hviLt with ⟨_, _, _, _, lvx, lvy, lvz, _⟩
          apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmv) lbV)
          apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
          rw [show (vi * 32 : BitVec 64) = vi * 32#64 from rfl, hviM]
          apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmv) lvx)
          apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmv) lbV)
          apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
          rw [show (vi * 32 : BitVec 64) = vi * 32#64 from rfl, hviM,
              show (vP + BitVec.ofNat 64 (32 * vi.toNat) + 8 : BitVec 64) =
                vP + BitVec.ofNat 64 (32 * vi.toNat) + 8#64 from rfl]
          apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmv) lvy)
          apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmv) lbV)
          apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
          rw [show (vi * 32 : BitVec 64) = vi * 32#64 from rfl, hviM,
              show (vP + BitVec.ofNat 64 (32 * vi.toNat) + 16 : BitVec 64) =
                vP + BitVec.ofNat 64 (32 * vi.toNat) + 16#64 from rfl]
          apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmv) lvz)
          have hDotEq : BitVec.ofInt 64 pl.a * BitVec.ofInt 64 v.x +
              BitVec.ofInt 64 pl.b * BitVec.ofInt 64 v.y +
              BitVec.ofInt 64 pl.c * BitVec.ofInt 64 v.z + BitVec.ofInt 64 pl.d =
              BitVec.ofInt 64 (pl.a * v.x + pl.b * v.y + pl.c * v.z + pl.d) := by
            rw [vkax_bv64_ofInt_mul, vkax_bv64_ofInt_mul, vkax_bv64_ofInt_mul,
                vkax_bv64_ofInt_add, vkax_bv64_ofInt_add, vkax_bv64_ofInt_add]
          have hDot64 : vkabInI64 (pl.a * v.x + pl.b * v.y + pl.c * v.z + pl.d) := by
            have h1 := vkax_int_mul_bound_s (bx := 262144) (by_ := 16384)
              ⟨hPlB.1, hPlB.2.1⟩ hvB.2.1
            have h2 := vkax_int_mul_bound_s (bx := 262144) (by_ := 16384)
              ⟨hPlB.2.2.1, hPlB.2.2.2.1⟩ hvB.2.2.1
            have h3 := vkax_int_mul_bound_s (bx := 262144) (by_ := 16384)
              ⟨hPlB.2.2.2.2.1, hPlB.2.2.2.2.2.1⟩ hvB.2.2.2
            have hd1 := hPlB.2.2.2.2.2.2.1; have hd2 := hPlB.2.2.2.2.2.2.2.1
            unfold bsp3dPlaneDBound at hd1 hd2; unfold vkabInI64; omega
          have hStep := vkax_scanVerts_of_all_valid sh.verts pl.a pl.b pl.c pl.d hAllV hviLt
          apply wp_join_group (ts := [i64])
            (P := fun (f', ()) mK =>
              (f' = 0#64 ∧
               vkaxScanVertsOrig? sh.verts pl.a pl.b pl.c pl.d =
                 vkaxScanVertsOrig? (sh.verts.drop (vi.toNat + 1)) pl.a pl.b pl.c pl.d ∧
               (VkaxWord64Slots (bp + 16#64) 3 ⋆ frameRest ⋆ P ⋆ Eq mR0) mK) ∨
              (f' = 1#64 ∧ ∃ ox oy oz,
               vkaxScanVertsOrig? sh.verts pl.a pl.b pl.c pl.d = some (ox, oy, oz) ∧
               (VkaxStepVec3At (bp + 16#64) ⟨ox, oy, oz⟩ ⋆ frameRest ⋆ P ⋆ Eq mR0) mK))
          · rintro _Jk ⟨f', ⟨⟩⟩ mK hKSt
            apply vkax_wp_add64; dsimp only [Arg.val]
            have hvi1 : (vi + 1 : BitVec 64).toNat = vi.toNat + 1 := by
              rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by unfold vkabMaxCount at hnvMax; omega)]
            rw [wp_jump]; apply hIHv (f', vi + 1, ()) mK (by rw [hvi1]; omega)
            exact ⟨by rw [hvi1]; omega, by rw [hvi1]; exact hKSt⟩
          · intro _Jk _hJk
            apply vkax_wp_mul64; apply vkax_wp_mul64; apply vkax_wp_add64
            apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64
            apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [hDotEq, wp_jnz]
            refine ⟨fun hOn => ?_, fun hOff => ?_⟩
            · dsimp only [Arg.val] at hOn; rw [decide_eq_true_iff] at hOn
              have hDot0 : pl.a * v.x + pl.b * v.y + pl.c * v.z + pl.d = 0 := by
                have := congrArg BitVec.toInt hOn
                rw [vkax_bv64_ofInt_toInt hDot64] at this; exact this
              obtain ⟨w0, w1, w2, hmvU⟩ :=
                vkax_word64Slots_3_unpack (fperm% hmv : (VkaxWord64Slots (bp + 16#64) 3 ⋆ _) mv)
              rw [show bp + 16#64 + 8#64 = bp + 24#64 by rw [BitVec.add_assoc]; rfl,
                  show bp + 16#64 + 16#64 = bp + 32#64 by rw [BitVec.add_assoc]; rfl] at hmvU
              apply vkax_wp_add64; dsimp only [Arg.val]
              rw [show (outBPtr + 16 : BitVec 64) = outBPtr + 16#64 from rfl]
              apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmvU) loSu)
              apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
              rw [show (i * 128 : BitVec 64) = i * 128#64 from rfl, hiM128,
                  show (bp + 16 : BitVec 64) = bp + 16#64 from rfl]
              refine vkax_wp_store64_cell (fperm% hmvU : (cell64 (bp + 16#64) w0 ⋆ _) mv)
                fun mo1 hmo1 => ?_
              apply vkax_wp_add64; dsimp only [Arg.val]
              rw [show (outBPtr + 16 : BitVec 64) = outBPtr + 16#64 from rfl]
              apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmo1) loSu)
              apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
              rw [show (i * 128 : BitVec 64) = i * 128#64 from rfl, hiM128,
                  show (bp + 24 : BitVec 64) = bp + 24#64 from rfl]
              refine vkax_wp_store64_cell (fperm% hmo1 : (cell64 (bp + 24#64) w1 ⋆ _) mo1)
                fun mo2 hmo2 => ?_
              apply vkax_wp_add64; dsimp only [Arg.val]
              rw [show (outBPtr + 16 : BitVec 64) = outBPtr + 16#64 from rfl]
              apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmo2) loSu)
              apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
              rw [show (i * 128 : BitVec 64) = i * 128#64 from rfl, hiM128,
                  show (bp + 32 : BitVec 64) = bp + 32#64 from rfl]
              refine vkax_wp_store64_cell (fperm% hmo2 : (cell64 (bp + 32#64) w2 ⋆ _) mo2)
                fun mo3 hmo3 => ?_
              have ⟨_, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩ := hvB
              unfold vkabCoordBound at hx1 hx2 hy1 hy2 hz1 hz2
              have hv3 := vkax_stepVec3_of_stores (p := bp + 16#64) (v := ⟨v.x, v.y, v.z⟩)
                (by dsimp only; unfold vkabInI64; omega) (by dsimp only; unfold vkabInI64; omega)
                (by dsimp only; unfold vkabInI64; omega)
                (by rw [show bp + 16#64 + 8#64 = bp + 24#64 by rw [BitVec.add_assoc]; rfl,
                        show bp + 16#64 + 16#64 = bp + 32#64 by rw [BitVec.add_assoc]; rfl]
                    fperm hmo3)
              rw [hStep] at hScanEq; dsimp only [v] at hDot0; simp only [hDot0, ite_true] at hScanEq
              rw [wp_jump]; apply _hJk; dsimp only [vals, Arg.val]
              exact Or.inr ⟨rfl, v.x, v.y, v.z, hScanEq, by fperm hv3⟩
            · dsimp only [Arg.val] at hOff; rw [decide_eq_false_iff_not] at hOff
              have hDotNe : pl.a * v.x + pl.b * v.y + pl.c * v.z + pl.d ≠ 0 :=
                fun h0 => hOff (by rw [h0]; rfl)
              rw [hStep] at hScanEq; dsimp only [v] at hDotNe
              simp only [hDotNe, ite_false] at hScanEq
              rw [wp_jump]; apply _hJk; dsimp only [vals, Arg.val]
              exact Or.inl ⟨hF0, hScanEq, hmv⟩
        · rw [h1] at hF0; exact absurd hF0 (by decide)
      · dsimp only [Arg.val] at hFNe0; rw [decide_eq_false_iff_not] at hFNe0
        rcases hVSt with ⟨h0, _⟩ | ⟨h1, ox, oy, oz, hS, hmv⟩
        · exact absurd h0 hFNe0
        · rw [wp_jump]; exact _hJex () mv ⟨rfl, Or.inr ⟨h1, ox, oy, oz, hS, hmv⟩⟩
    · dsimp only [Arg.val] at hViGe; rw [decide_eq_false_iff_not] at hViGe
      have hviEq : vi.toNat = sh.verts.length := by omega
      rcases hVSt with ⟨h0, hScanEq, hmv⟩ | ⟨h1, ox, oy, oz, hS, hmv⟩
      · rw [hviEq, List.drop_length] at hScanEq
        rw [wp_jump]; exact _hJex () mv ⟨rfl, Or.inl ⟨h0, hScanEq, hmv⟩⟩
      · rw [wp_jump]; exact _hJex () mv ⟨rfl, Or.inr ⟨h1, ox, oy, oz, hS, hmv⟩⟩

private theorem vkax_promote_shell_surf_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFrame : Γ.Has "brep_vkax_build_plane_frame" vkaxBuildPlaneFrameSpec)
    (hAxis : Γ.Has "brep_vkax_find_orig_axis" vkaxFindOrigAxisSpec)
    {bufsPtr outBPtr vP sP sOutPtr i : BitVec 64} {sCap : Nat}
    {sh : VkPolyShellModel} {P : Mem 64 → Prop} {mR0 ml2 : Mem 64} {kCont : Expr Val Cont [i64]}
    (hiLt : i.toNat < sh.surfs.length) (hiCap : i.toNat < sCap)
    (hnvLen : sh.hdr.nVerts = sh.verts.length) (hnvMax : sh.hdr.nVerts ≤ vkabMaxCount)
    (hnsuLen : sh.hdr.nSurfs = sh.surfs.length) (hnsuMax : sh.hdr.nSurfs ≤ vkabMaxCount)
    (hAllV : ∀ v ∈ sh.verts, v.w = 1 ∧ vkabInCoord v.x ∧ vkabInCoord v.y ∧ vkabInCoord v.z)
    (lbV : loadVal mR0 i64 bufsPtr = some vP)
    (lbSu : loadVal mR0 i64 (bufsPtr + 16#64) = some sP)
    (loSu : loadVal mR0 i64 (outBPtr + 16#64) = some sOutPtr)
    (hVArr : ∀ (j : Nat) (hj : j < sh.verts.length),
      VkaxPolyVertRoAt (vP + BitVec.ofNat 64 (32 * j)) (sh.verts[j]'hj) mR0)
    (hSuRo : VkaxPolySurfRoAt (sP + BitVec.ofNat 64 (64 * i.toNat)) (sh.surfs[i.toNat]'hiLt) mR0)
    (hml2 : (VkaxSurfSlots (sOutPtr + BitVec.ofNat 64 (128 * i.toNat)) (sCap - i.toNat) ⋆
             P ⋆ Eq mR0) ml2)
    (hFailS : ∀ (rc : BitVec 64) (mF : Mem 64), rc ≠ 1#64 →
      (let sf := sh.surfs[i.toNat]'hiLt
       ¬ (sf.kind = vkPolySurfPlane ∧ (sf.orient = 1 ∨ sf.orient = -1) ∧
          VkaxPlanePromotable sh.verts sf.toPlane3D)) →
      (VkaxSurfSlots (sOutPtr + BitVec.ofNat 64 (128 * i.toNat)) (sCap - i.toNat) ⋆
       P ⋆ Eq mR0) mF → Q (rc, ()) mF)
    (hk : ∀ mDone,
      (let sf := sh.surfs[i.toNat]'hiLt
       sf.kind = vkPolySurfPlane ∧ (sf.orient = 1 ∨ sf.orient = -1) ∧
         VkaxPlanePromotable sh.verts sf.toPlane3D) →
      (let sf := sh.surfs[i.toNat]'hiLt
       let pl := sf.toPlane3D
       let pO := (vkaxFindPlaneOrig? sh.verts pl.a pl.b pl.c pl.d).getD (0, 0, 0)
       VkaxSurfAt (sOutPtr + BitVec.ofNat 64 (128 * i.toNat))
         (vkaxBuildPlaneFrame pl.a pl.b pl.c i.toNat pO.1 pO.2.1 pO.2.2) ⋆
       VkaxSurfSlots (sOutPtr + BitVec.ofNat 64 (128 * (i.toNat + 1))) (sCap - (i.toNat + 1)) ⋆
       P ⋆ Eq mR0) mDone → wp Γ Q X kCont mDone) :
    let ldSu (off : BitVec 64) (kf : BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var bufsPtr) (Arg.imm 16)) fun p0 =>
      Expr.load i64 (Arg.var p0.fst) fun ld =>
      Expr.let_ (vkaxOp2 (OpCode.mul i64) (Arg.var i) (Arg.imm 64)) fun p1 =>
      Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var ld) (Arg.var p1.fst)) fun p2 =>
      Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var p2.fst) (Arg.imm off)) fun p3 =>
      Expr.load i64 (Arg.var p3.fst) kf
    wp Γ Q X
      (Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var bufsPtr) (Arg.imm 16)) fun p0 =>
       Expr.load i64 (Arg.var p0.fst) fun ld =>
       Expr.let_ (vkaxOp2 (OpCode.mul i64) (Arg.var i) (Arg.imm 64)) fun p1 =>
       Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var ld) (Arg.var p1.fst)) fun p2 =>
       Expr.load i64 (Arg.var p2.fst) fun sk =>
       Expr.let_ (vkaxCmp CmpOp.ne (Arg.var sk) (Arg.imm 0)) fun cSk =>
       Expr.jnz (Arg.var cSk.fst) (Expr.ret (Arg.imm 3, ()))
         (ldSu 40 fun ori =>
          Expr.group (sig := [[]])
            (fun _ => Blocks.cons (fun _ =>
              ldSu 8 fun a0 => ldSu 16 fun b0 => ldSu 24 fun c0 => ldSu 32 fun d0 =>
              Expr.group (sig := [[i64, i64, i64, i64]])
                (fun _ => Blocks.cons (fun pfl =>
                  Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var pfl.snd.snd.snd.fst)
                    (Arg.imm 274877906944)) fun sd0 =>
                  Expr.let_ (vkaxCmp CmpOp.ugt (Arg.var sd0.fst) (Arg.imm 549755813888)) fun cD =>
                  Expr.jnz (Arg.var cD.fst) (Expr.ret (Arg.imm 3, ()))
                    (Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var outBPtr) (Arg.imm 16)) fun ps0 =>
                     Expr.load i64 (Arg.var ps0.fst) fun ldS =>
                     Expr.let_ (vkaxOp2 (OpCode.mul i64) (Arg.var i) (Arg.imm 128)) fun ps1 =>
                     Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var ldS) (Arg.var ps1.fst)) fun ps2 =>
                     Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                       "brep_vkax_build_plane_frame"
                       (Arg.var pfl.fst, Arg.var pfl.snd.fst, Arg.var pfl.snd.snd.fst,
                        Arg.var i, Arg.var ps2.fst, ()) fun rf =>
                     Expr.let_ (vkaxCmp CmpOp.ne (Arg.var rf.fst) (Arg.imm 1)) fun cRf =>
                     Expr.jnz (Arg.var cRf.fst) (Expr.ret (Arg.var rf.fst, ()))
                       (vkaxShellVertScanExpr bufsPtr outBPtr (BitVec.ofNat 64 sh.hdr.nVerts) i
                         pfl.fst pfl.snd.fst pfl.snd.snd.fst pfl.snd.snd.snd.fst kCont)))
                  Blocks.nil)
                (fun Jfl =>
                  Expr.let_ (vkaxCmp CmpOp.slt (Arg.var ori) (Arg.imm 0)) fun cNeg =>
                  Expr.jnz (Arg.var cNeg.fst)
                    (Expr.let_ (vkaxOp2 (OpCode.sub i64) (Arg.imm 0) (Arg.var a0)) fun na =>
                     Expr.let_ (vkaxOp2 (OpCode.sub i64) (Arg.imm 0) (Arg.var b0)) fun nb =>
                     Expr.let_ (vkaxOp2 (OpCode.sub i64) (Arg.imm 0) (Arg.var c0)) fun nc =>
                     Expr.let_ (vkaxOp2 (OpCode.sub i64) (Arg.imm 0) (Arg.var d0)) fun nd =>
                     Expr.jump Jfl.fst (Arg.var na.fst, Arg.var nb.fst, Arg.var nc.fst,
                                        Arg.var nd.fst, ()))
                    (Expr.jump Jfl.fst (Arg.var a0, Arg.var b0, Arg.var c0, Arg.var d0, ()))))
              Blocks.nil)
            (fun Jo =>
              Expr.let_ (vkaxCmp CmpOp.ne (Arg.var ori) (Arg.imm 1)) fun cO1 =>
              Expr.jnz (Arg.var cO1.fst)
                (Expr.let_ (vkaxOp2 (OpCode.sub i64) (Arg.imm 0) (Arg.imm 1)) fun m1 =>
                 Expr.let_ (vkaxCmp CmpOp.ne (Arg.var ori) (Arg.var m1.fst)) fun cOm1 =>
                 Expr.jnz (Arg.var cOm1.fst) (Expr.ret (Arg.imm 3, ())) (Expr.jump Jo.fst ()))
                (Expr.jump Jo.fst ())))) ml2 := by
  have hiM64 := vkax_bv64_mul_stride_var i 64 (by decide)
  have hiM128 := vkax_bv64_mul_stride_var i 128 (by decide)
  let sf := sh.surfs[i.toNat]'hiLt
  rcases hSuRo with ⟨hsk64, hp064, hp164, hp264, hp364, hori64, _, _,
    lsk, lp0, lp1, lp2, lp3, lori⟩
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (bufsPtr + 16 : BitVec 64) = bufsPtr + 16#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) lbSu)
  apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (i * 64 : BitVec 64) = i * 64#64 from rfl, hiM64]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) lsk)
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
  refine ⟨fun hKNe => by
      dsimp only [Arg.val] at hKNe; rw [decide_eq_true_iff] at hKNe
      exact hFailS 3#64 ml2 (by decide) (fun h => hKNe (by rw [h.1]; rfl)) hml2,
    fun hK0 => ?_⟩
  dsimp only [Arg.val] at hK0; rw [decide_eq_false_iff_not, Classical.not_not] at hK0
  have hsk0 : sf.kind = vkPolySurfPlane := by
    have := congrArg BitVec.toNat hK0; rw [vkax_bv64_ofNat_toNat hsk64] at this; exact this
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (bufsPtr + 16 : BitVec 64) = bufsPtr + 16#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) lbSu)
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (i * 64 : BitVec 64) = i * 64#64 from rfl, hiM64,
      show (sP + BitVec.ofNat 64 (64 * i.toNat) + 40 : BitVec 64) =
        sP + BitVec.ofNat 64 (64 * i.toNat) + 40#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) lori)
  apply wp_join_group (ts := []) (P := fun () mO => ml2 = mO ∧ (sf.orient = 1 ∨ sf.orient = -1))
  · rintro _Jo ⟨⟩ _ ⟨rfl, hOriPm⟩
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (bufsPtr + 16 : BitVec 64) = bufsPtr + 16#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) lbSu)
    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (i * 64 : BitVec 64) = i * 64#64 from rfl, hiM64,
        show (sP + BitVec.ofNat 64 (64 * i.toNat) + 8 : BitVec 64) =
          sP + BitVec.ofNat 64 (64 * i.toNat) + 8#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) lp0)
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (bufsPtr + 16 : BitVec 64) = bufsPtr + 16#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) lbSu)
    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (i * 64 : BitVec 64) = i * 64#64 from rfl, hiM64,
        show (sP + BitVec.ofNat 64 (64 * i.toNat) + 16 : BitVec 64) =
          sP + BitVec.ofNat 64 (64 * i.toNat) + 16#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) lp1)
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (bufsPtr + 16 : BitVec 64) = bufsPtr + 16#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) lbSu)
    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (i * 64 : BitVec 64) = i * 64#64 from rfl, hiM64,
        show (sP + BitVec.ofNat 64 (64 * i.toNat) + 24 : BitVec 64) =
          sP + BitVec.ofNat 64 (64 * i.toNat) + 24#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) lp2)
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (bufsPtr + 16 : BitVec 64) = bufsPtr + 16#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) lbSu)
    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (i * 64 : BitVec 64) = i * 64#64 from rfl, hiM64,
        show (sP + BitVec.ofNat 64 (64 * i.toNat) + 32 : BitVec 64) =
          sP + BitVec.ofNat 64 (64 * i.toNat) + 32#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) lp3)
    let pl := sf.toPlane3D
    apply wp_join_group (ts := [i64, i64, i64, i64])
      (P := fun (aB, bB, cB, dB, ()) mF => ml2 = mF ∧
        aB = BitVec.ofInt 64 pl.a ∧ bB = BitVec.ofInt 64 pl.b ∧
        cB = BitVec.ofInt 64 pl.c ∧ dB = BitVec.ofInt 64 pl.d)
    · rintro _Jfl ⟨aB, bB, cB, dB, ⟨⟩⟩ _ ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hInBnd : ∀ (x : Int) (B : Nat), B < 2 ^ 60 →
          (-(2 ^ 63 : Int) ≤ x ∧ x ≤ 2 ^ 63) →
          (BitVec.ult (BitVec.ofNat 64 (2 * B)) (BitVec.ofInt 64 x + BitVec.ofNat 64 B) = false ↔
            -(B : Int) ≤ x ∧ x ≤ B) := by
        intro x B hB hR
        by_cases hWrap : x = 2 ^ 63
        · subst hWrap
          have hEq : BitVec.ofInt 64 (2 ^ 63) = BitVec.ofInt 64 (-(2 ^ 63 : Int)) := by decide
          rw [hEq]
          have h0 := vkax_bv64_ugt_shift_iff (v := -(2 ^ 63 : Int)) (B := B)
            (by unfold vkabInI64; omega) hB
          exact ⟨fun hf => by have := h0.mp hf; omega, fun hb => by omega⟩
        · exact vkax_bv64_ugt_shift_iff (v := x) (B := B) (by unfold vkabInI64; omega) hB
      have hPlR : (-(2 ^ 63 : Int) ≤ pl.a ∧ pl.a ≤ 2 ^ 63) ∧
          (-(2 ^ 63 : Int) ≤ pl.b ∧ pl.b ≤ 2 ^ 63) ∧
          (-(2 ^ 63 : Int) ≤ pl.c ∧ pl.c ≤ 2 ^ 63) ∧
          (-(2 ^ 63 : Int) ≤ pl.d ∧ pl.d ≤ 2 ^ 63) := by
        dsimp only [pl, VkPolySurfModel.toPlane3D, sf]
        unfold vkabInI64 at hp064 hp164 hp264 hp364
        by_cases hNeg : (sh.surfs[i.toNat]'hiLt).orient < 0 <;>
          simp only [hNeg, ite_true, ite_false] <;> omega
      apply vkax_wp_add64; apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
      refine ⟨fun hOd => ?_, fun hId => ?_⟩
      · dsimp only [Arg.val] at hOd
        have hNotD : ¬ (-bsp3dPlaneDBound ≤ pl.d ∧ pl.d ≤ bsp3dPlaneDBound) := fun h => by
          unfold bsp3dPlaneDBound at h
          have h0 := (hInBnd pl.d 274877906944 (by decide) hPlR.2.2.2).mpr h
          change BitVec.ult (BitVec.ofNat 64 (2 * 274877906944))
            (BitVec.ofInt 64 pl.d + BitVec.ofNat 64 274877906944) = true at hOd
          rw [h0] at hOd; exact Bool.noConfusion hOd
        exact hFailS 3#64 ml2 (by decide)
          (fun h => hNotD ⟨h.2.2.1.2.2.2.2.2.2.1, h.2.2.1.2.2.2.2.2.2.2.1⟩) hml2
      · dsimp only [Arg.val] at hId
        have hdB : -bsp3dPlaneDBound ≤ pl.d ∧ pl.d ≤ bsp3dPlaneDBound :=
          (hInBnd pl.d 274877906944 (by decide) hPlR.2.2.2).mp hId
        rw [vkax_surfSlots_cons_at sOutPtr hiCap] at hml2
        apply vkax_wp_add64; dsimp only [Arg.val]
        rw [show (outBPtr + 16 : BitVec 64) = outBPtr + 16#64 from rfl]
        apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) loSu)
        apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
        rw [show (i * 128 : BitVec 64) = i * 128#64 from rfl, hiM128]
        apply wp_call_of_spec; apply hFrame; dsimp only [vals, Arg.val, vkaxBuildPlaneFrameSpec]
        refine ⟨_, by unfold vkabMaxCount at hnsuMax; omega, by fperm hml2,
          fun rf mF hRfIff hRfOk hRfBad => ?_⟩
        apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
        refine ⟨fun hRfNe => ?_, fun hRfEq => ?_⟩
        · dsimp only [Arg.val] at hRfNe; rw [decide_eq_true_iff] at hRfNe
          have hNotFr : ¬ VkaxPlanePromotable sh.verts pl := fun hP => by
            apply hRfNe; apply hRfIff.mpr
            rcases hP with ⟨⟨ha1, ha2, hb1, hb2, hc1, hc2, _, _, hnz⟩, hF1, hF2, hF3, _⟩
            have hIa := vkax_bv64_ofInt_toInt (v := pl.a)
              (by unfold bsp3dCoordBound at ha1 ha2; unfold vkabInI64; omega)
            have hIb := vkax_bv64_ofInt_toInt (v := pl.b)
              (by unfold bsp3dCoordBound at hb1 hb2; unfold vkabInI64; omega)
            have hIc := vkax_bv64_ofInt_toInt (v := pl.c)
              (by unfold bsp3dCoordBound at hc1 hc2; unfold vkabInI64; omega)
            rw [hIa, hIb, hIc]; exact ⟨ha1, ha2, hb1, hb2, hc1, hc2, hnz, hF1, hF2, hF3⟩
          have hmF0 := vkax_surfSlots_uncons_at sOutPtr hiCap (fperm% (hRfBad hRfNe))
          exact hFailS rf mF hRfNe (fun h => hNotFr h.2.2) (by fperm hmF0)
        · dsimp only [Arg.val] at hRfEq; rw [decide_eq_false_iff_not, Classical.not_not] at hRfEq
          have hFrOk := hRfIff.mp hRfEq
          have hmF := hRfOk hRfEq
          have hNoW : ∀ (x : Int), (-(2 ^ 63 : Int) ≤ x ∧ x ≤ 2 ^ 63) →
              (-bsp3dCoordBound ≤ (BitVec.ofInt 64 x).toInt ∧
               (BitVec.ofInt 64 x).toInt ≤ bsp3dCoordBound) →
              (BitVec.ofInt 64 x).toInt = x := by
            intro x hR hB
            by_cases hW : x = 2 ^ 63
            · subst hW
              rw [show (BitVec.ofInt 64 (2 ^ 63)).toInt = -(2 ^ 63 : Int) by decide] at hB
              unfold bsp3dCoordBound at hB; omega
            · exact vkax_bv64_ofInt_toInt (by unfold vkabInI64; omega)
          have hIa := hNoW pl.a hPlR.1 ⟨hFrOk.1, hFrOk.2.1⟩
          have hIb := hNoW pl.b hPlR.2.1 ⟨hFrOk.2.2.1, hFrOk.2.2.2.1⟩
          have hIc := hNoW pl.c hPlR.2.2.1 ⟨hFrOk.2.2.2.2.1, hFrOk.2.2.2.2.2.1⟩
          rw [hIa, hIb, hIc] at hFrOk hmF
          have hPlB : pl.Bounded := ⟨hFrOk.1, hFrOk.2.1, hFrOk.2.2.1, hFrOk.2.2.2.1,
            hFrOk.2.2.2.2.1, hFrOk.2.2.2.2.2.1, hdB.1, hdB.2, hFrOk.2.2.2.2.2.2.1⟩
          refine vkax_promote_shell_vert_scan_wp hAxis hnvLen hnvMax hPlB hAllV lbV loSu hVArr
            (by fperm hmF) (fun ro mA hRoNe hNotOr hmA => ?_) (fun mDone hOrigSome hmDone => ?_)
          · have hmA0 := vkax_surfSlots_uncons_at sOutPtr hiCap (fperm% hmA)
            exact hFailS ro mA hRoNe (fun h => hNotOr h.2.2.2.2.2.2) (by fperm hmA0)
          · have hPromI : VkaxPlanePromotable sh.verts pl :=
              ⟨hPlB, hFrOk.2.2.2.2.2.2.2.1, hFrOk.2.2.2.2.2.2.2.2.1,
               hFrOk.2.2.2.2.2.2.2.2.2, hOrigSome⟩
            exact hk mDone ⟨hsk0, hOriPm, hPromI⟩ (by fperm hmDone)
    · intro _Jfl _hJfl
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
      rw [BitVec.slt_eq_decide, vkax_bv64_ofInt_toInt hori64,
          show (0 : BitVec 64).toInt = 0 from rfl, wp_jnz]
      refine ⟨fun hNeg => ?_, fun hPos => ?_⟩
      · dsimp only [Arg.val] at hNeg; rw [decide_eq_true_iff] at hNeg
        apply vkax_wp_sub64; apply vkax_wp_sub64; apply vkax_wp_sub64; apply vkax_wp_sub64
        dsimp only [Arg.val]
        have hPlNeg : pl = { a := -sf.p0, b := -sf.p1, c := -sf.p2, d := -sf.p3 } := by
          dsimp only [pl, VkPolySurfModel.toPlane3D, sf]
          by_cases h : (sh.surfs[i.toNat]'hiLt).orient < 0
          · simp only [h, ite_true]
          · exact absurd hNeg h
        rw [wp_jump]; apply _hJfl; dsimp only [vals, Arg.val]; rw [hPlNeg]
        rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl, vkax_bv64_ofInt_sub,
            vkax_bv64_ofInt_sub, vkax_bv64_ofInt_sub, vkax_bv64_ofInt_sub,
            Int.zero_sub, Int.zero_sub, Int.zero_sub, Int.zero_sub]
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · dsimp only [Arg.val] at hPos; rw [decide_eq_false_iff_not] at hPos
        have hPlPos : pl = { a := sf.p0, b := sf.p1, c := sf.p2, d := sf.p3 } := by
          dsimp only [pl, VkPolySurfModel.toPlane3D, sf]
          by_cases h : (sh.surfs[i.toNat]'hiLt).orient < 0
          · exact absurd h hPos
          · simp only [h, ite_false]
        rw [wp_jump]; apply _hJfl; dsimp only [vals, Arg.val]; rw [hPlPos]
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · intro _Jo _hJo
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun hNe1 => ?_, fun hEq1 => ?_⟩
    · dsimp only [Arg.val] at hNe1; rw [decide_eq_true_iff] at hNe1
      apply vkax_wp_sub64; apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
      refine ⟨fun hNeM1 => ?_, fun hEqM1 => ?_⟩
      · dsimp only [Arg.val] at hNeM1; rw [decide_eq_true_iff] at hNeM1
        exact hFailS 3#64 ml2 (by decide) (fun h => by
          rcases h.2.1 with h1 | hm1
          · exact hNe1 (by rw [h1]; rfl)
          · exact hNeM1 (by rw [hm1]; rfl)) hml2
      · dsimp only [Arg.val] at hEqM1; rw [decide_eq_false_iff_not, Classical.not_not] at hEqM1
        have hm1 : sf.orient = -1 := by
          have := congrArg BitVec.toInt hEqM1; rw [vkax_bv64_ofInt_toInt hori64] at this; exact this
        rw [wp_jump]; exact _hJo () ml2 ⟨rfl, Or.inr hm1⟩
    · dsimp only [Arg.val] at hEq1; rw [decide_eq_false_iff_not, Classical.not_not] at hEq1
      have h1 : sf.orient = 1 := by
        have := congrArg BitVec.toInt hEq1; rw [vkax_bv64_ofInt_toInt hori64] at this; exact this
      rw [wp_jump]; exact _hJo () ml2 ⟨rfl, Or.inl h1⟩

/-! ## 2. Loops 3 & 4 (Loops & Faces Validation/Emission) Factored Helpers -/

private def vkaxShellLoopWalkExpr (bufsPtr i fhe nhc : BitVec 64)
    (kCont : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  let ldHe (cv off : BitVec 64) (kf : BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
    Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var bufsPtr) (Arg.imm 64)) fun p =>
    Expr.load i64 (Arg.var p.fst) fun ld =>
    Expr.let_ (vkaxOp2 (OpCode.mul i64) (Arg.var cv) (Arg.imm 48)) fun p1 =>
    Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var ld) (Arg.var p1.fst)) fun p2 =>
    Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var p2.fst) (Arg.imm off)) fun p3 =>
    Expr.load i64 (Arg.var p3.fst) kf
  Expr.group (sig := [[i64, i64]])
    (fun Jk => Blocks.cons (fun pk =>
      Expr.let_ (vkaxCmp CmpOp.ult (Arg.var pk.snd.fst) (Arg.var nhc)) fun cL =>
      Expr.jnz (Arg.var cL.fst)
        (Expr.let_ (vkaxCmp CmpOp.ult (Arg.var pk.fst) (Arg.var fhe)) fun cLo =>
         Expr.jnz (Arg.var cLo.fst) (Expr.ret (Arg.imm 6, ()))
           (Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var fhe) (Arg.var nhc)) fun eEnd =>
            Expr.let_ (vkaxCmp CmpOp.uge (Arg.var pk.fst) (Arg.var eEnd.fst)) fun cHi =>
            Expr.jnz (Arg.var cHi.fst) (Expr.ret (Arg.imm 6, ()))
              (Expr.group (sig := [[]])
                (fun _ => Blocks.cons (fun _ =>
                  ldHe pk.fst 40 fun clid =>
                  Expr.let_ (vkaxCmp CmpOp.ne (Arg.var clid) (Arg.var i)) fun cId =>
                  Expr.jnz (Arg.var cId.fst) (Expr.ret (Arg.imm 6, ()))
                    (ldHe pk.fst 24 fun cnx =>
                     Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var pk.snd.fst) (Arg.imm 1)) fun kN =>
                     Expr.jump Jk.fst (Arg.var cnx, Arg.var kN.fst, ()))) Blocks.nil)
                (fun Jc =>
                  Expr.let_ (vkaxCmp CmpOp.ugt (Arg.var pk.snd.fst) (Arg.imm 0)) fun cPos =>
                  Expr.jnz (Arg.var cPos.fst)
                    (Expr.let_ (vkaxCmp CmpOp.eq (Arg.var pk.fst) (Arg.var fhe)) fun cE =>
                     Expr.jnz (Arg.var cE.fst) (Expr.ret (Arg.imm 6, ())) (Expr.jump Jc.fst ()))
                    (Expr.jump Jc.fst ())))))
        (Expr.let_ (vkaxCmp CmpOp.ne (Arg.var pk.fst) (Arg.var fhe)) fun cCl =>
         Expr.jnz (Arg.var cCl.fst) (Expr.ret (Arg.imm 6, ())) kCont)) Blocks.nil)
    (fun Jk => Expr.jump Jk.fst (Arg.var fhe, Arg.imm 0, ()))

private theorem vkax_promote_shell_loop_walk_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {bufsPtr hP i : BitVec 64} {sh : VkPolyShellModel}
    {P : Mem 64 → Prop} {mR0 ml3 : Mem 64} {kCont : Expr Val Cont [i64]}
    (hiLt : i.toNat < sh.loops.length)
    (hnheLen : sh.hdr.nHes = sh.hes.length) (hnheMax : sh.hdr.nHes ≤ vkabMaxCount)
    (hNhcLe : (sh.loops[i.toNat]'hiLt).firstHe + (sh.loops[i.toNat]'hiLt).nHes ≤ sh.hdr.nHes)
    (hfhe64 : (sh.loops[i.toNat]'hiLt).firstHe < 2 ^ 64)
    (hnhc64 : (sh.loops[i.toNat]'hiLt).nHes < 2 ^ 64)
    (lbHe : loadVal mR0 i64 (bufsPtr + 64#64) = some hP)
    (hHeArr : ∀ (h : Nat) (hh : h < sh.hes.length),
      VkaxPolyHeRoAt (hP + BitVec.ofNat 64 (48 * h)) (sh.hes[h]'hh) mR0)
    (hNextLt : ∀ (h : Nat) (hh : h < sh.hes.length), (sh.hes[h]'hh).next < sh.hdr.nHes)
    (hNextInj : ∀ a b, a < sh.hdr.nHes → b < sh.hdr.nHes →
      (sh.hes.getD a default).next = (sh.hes.getD b default).next → a = b)
    (hml3 : (P ⋆ Eq mR0) ml3)
    (hFailWalk : ¬ (let lp := sh.loops[i.toNat]'hiLt
      (∀ k, k < lp.nHes →
        let cur := vkPolyHeWalk sh.hes lp.firstHe k
        lp.firstHe ≤ cur ∧ cur < lp.firstHe + lp.nHes ∧ (0 < k → cur ≠ lp.firstHe) ∧
        (sh.hes.getD cur default).next < sh.hdr.nHes) ∧
      vkPolyHeWalk sh.hes lp.firstHe lp.nHes = lp.firstHe ∧
      (∀ k, k < lp.nHes → (sh.hes.getD (lp.firstHe + k) default).loopId = i.toNat)) →
      Q (6#64, ()) ml3)
    (hk : (let lp := sh.loops[i.toNat]'hiLt
      (∀ k, k < lp.nHes →
        let cur := vkPolyHeWalk sh.hes lp.firstHe k
        lp.firstHe ≤ cur ∧ cur < lp.firstHe + lp.nHes ∧ (0 < k → cur ≠ lp.firstHe) ∧
        (sh.hes.getD cur default).next < sh.hdr.nHes) ∧
      vkPolyHeWalk sh.hes lp.firstHe lp.nHes = lp.firstHe ∧
      (∀ k, k < lp.nHes → (sh.hes.getD (lp.firstHe + k) default).loopId = i.toNat)) →
      wp Γ Q X kCont ml3) :
    let lp := sh.loops[i.toNat]'hiLt
    wp Γ Q X
      (vkaxShellLoopWalkExpr bufsPtr i (BitVec.ofNat 64 lp.firstHe) (BitVec.ofNat 64 lp.nHes)
        kCont) ml3 := by
  dsimp only [vkaxShellLoopWalkExpr]
  generalize sh.loops[i.toNat]'hiLt = lp at hNhcLe hfhe64 hnhc64 hFailWalk hk ⊢
  floop_inv
    (inv := fun (cur, k, ()) mk => ml3 = mk ∧ k.toNat ≤ lp.nHes ∧
      cur.toNat = vkPolyHeWalk sh.hes lp.firstHe k.toNat ∧
      ∀ j, j < k.toNat →
        let c := vkPolyHeWalk sh.hes lp.firstHe j
        lp.firstHe ≤ c ∧ c < lp.firstHe + lp.nHes ∧ (0 < j → c ≠ lp.firstHe) ∧
        (sh.hes.getD c default).loopId = i.toNat ∧ (sh.hes.getD c default).next < sh.hdr.nHes)
    (μ := fun (_, k, ()) => lp.nHes - k.toNat)
  · fjump
    have h0n : (0 : BitVec 64).toNat = 0 := rfl
    exact ⟨rfl, by rw [h0n]; exact Nat.zero_le _,
      by rw [vkax_bv64_ofNat_toNat hfhe64, h0n]; rfl,
      fun _ hj => by rw [h0n] at hj; omega⟩
  rename_i hIHk hkLe hCurW hWalkPrev
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat hnhc64, wp_jnz]
  refine ⟨fun hKLt => ?_, fun hKGe => ?_⟩
  · dsimp only [Arg.val] at hKLt; rw [decide_eq_true_iff] at hKLt
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat hfhe64, wp_jnz]
    refine ⟨fun hBad => by
        dsimp only [Arg.val] at hBad; rw [decide_eq_true_iff] at hBad
        exact hFailWalk fun hW => by have := (hW.1 k.toNat hKLt).1; omega,
      fun hCGe => ?_⟩
    dsimp only [Arg.val] at hCGe; rw [decide_eq_false_iff_not] at hCGe
    apply vkax_wp_add64; apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    have hEndTN : (BitVec.ofNat 64 lp.firstHe + BitVec.ofNat 64 lp.nHes).toNat =
        lp.firstHe + lp.nHes := by
      rw [BitVec.toNat_add, vkax_bv64_ofNat_toNat hfhe64, vkax_bv64_ofNat_toNat hnhc64,
          Nat.mod_eq_of_lt (by unfold vkabMaxCount at hnheMax; omega)]
    rw [BitVec.ule_eq_decide, hEndTN, wp_jnz]
    refine ⟨fun hBad => by
        dsimp only [Arg.val] at hBad; rw [decide_eq_true_iff] at hBad
        exact hFailWalk fun hW => by
          have := (hW.1 k.toNat hKLt).2.1; omega,
      fun hCLt => ?_⟩
    dsimp only [Arg.val] at hCLt; rw [decide_eq_false_iff_not] at hCLt
    have hCurLtHe : cur.toNat < sh.hes.length := by omega
    apply wp_join_group (ts := [])
      (P := fun () mC => ml3 = mC ∧ (0 < k.toNat → cur.toNat ≠ lp.firstHe))
    · rintro _Jc ⟨⟩ _ ⟨rfl, hNoEarlyK⟩
      have hCurM := vkax_bv64_mul_stride_var cur 48 (by decide)
      rcases hHeArr cur.toNat hCurLtHe with ⟨_, _, _, hcnx64, _, hclid64, _, _, _, lcnx, _, lclid⟩
      apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (bufsPtr + 64 : BitVec 64) = bufsPtr + 64#64 from rfl]
      apply vkax_wp_load64 (vkax_load_from_eq hml3 lbHe)
      apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (cur * 48 : BitVec 64) = cur * 48#64 from rfl, hCurM,
          show (hP + BitVec.ofNat 64 (48 * cur.toNat) + 40 : BitVec 64) =
            hP + BitVec.ofNat 64 (48 * cur.toNat) + 40#64 from rfl]
      apply vkax_wp_load64 (vkax_load_from_eq hml3 lclid)
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
      refine ⟨fun hBad => by
          dsimp only [Arg.val] at hBad; rw [decide_eq_true_iff] at hBad
          exact hFailWalk fun hW => by
            have hL := hW.2.2 (cur.toNat - lp.firstHe) (by omega)
            rw [show lp.firstHe + (cur.toNat - lp.firstHe) = cur.toNat by omega,
                vkax_getD_eq_s _ _ hCurLtHe] at hL
            apply hBad; apply BitVec.eq_of_toNat_eq; rw [vkax_bv64_ofNat_toNat hclid64, hL],
        fun hLidEq => ?_⟩
      dsimp only [Arg.val] at hLidEq; rw [decide_eq_false_iff_not, Classical.not_not] at hLidEq
      have hCurLid : (sh.hes.getD (vkPolyHeWalk sh.hes lp.firstHe k.toNat) default).loopId =
          i.toNat := by
        rw [← hCurW, vkax_getD_eq_s _ _ hCurLtHe]
        have := congrArg BitVec.toNat hLidEq; rw [vkax_bv64_ofNat_toNat hclid64] at this; exact this
      apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (bufsPtr + 64 : BitVec 64) = bufsPtr + 64#64 from rfl]
      apply vkax_wp_load64 (vkax_load_from_eq hml3 lbHe)
      apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (cur * 48 : BitVec 64) = cur * 48#64 from rfl, hCurM,
          show (hP + BitVec.ofNat 64 (48 * cur.toNat) + 24 : BitVec 64) =
            hP + BitVec.ofNat 64 (48 * cur.toNat) + 24#64 from rfl]
      apply vkax_wp_load64 (vkax_load_from_eq hml3 lcnx)
      apply vkax_wp_add64; dsimp only [Arg.val]
      have hk1 : (k + 1 : BitVec 64).toNat = k.toNat + 1 := by
        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by unfold vkabMaxCount at hnheMax; omega)]
      have hCurNxLt : (sh.hes[cur.toNat]'hCurLtHe).next < sh.hdr.nHes := hNextLt cur.toNat hCurLtHe
      rw [wp_jump]
      apply hIHk (BitVec.ofNat 64 (sh.hes[cur.toNat]'hCurLtHe).next, k + 1, ()) ml3
        (by rw [hk1]; omega)
      refine ⟨rfl, by rw [hk1]; omega,
        by rw [hk1, vkax_bv64_ofNat_toNat hcnx64, vkPolyHeWalk, ← hCurW,
               vkax_getD_eq_s _ _ hCurLtHe],
        fun j hj => ?_⟩
      rw [hk1] at hj; by_cases hje : j < k.toNat
      · exact hWalkPrev j hje
      · have hjEq : j = k.toNat := by omega
        rw [hjEq]
        refine ⟨by rw [← hCurW]; omega, by rw [← hCurW]; omega,
          fun h0 => by rw [← hCurW]; exact hNoEarlyK h0, hCurLid,
          by rw [← hCurW, vkax_getD_eq_s _ _ hCurLtHe]; exact hCurNxLt⟩
    · intro _Jc _hJc
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
      rw [BitVec.ult_eq_decide, show (0 : BitVec 64).toNat = 0 from rfl, wp_jnz]
      refine ⟨fun hKPos => ?_, fun hK0 => ?_⟩
      · dsimp only [Arg.val] at hKPos; rw [decide_eq_true_iff] at hKPos
        apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
        refine ⟨fun hEarly => by
            dsimp only [Arg.val] at hEarly; rw [decide_eq_true_iff] at hEarly
            exact hFailWalk fun hW => by
              have hSc := (hW.1 k.toNat hKLt).2.2.1 hKPos
              have := congrArg BitVec.toNat hEarly
              rw [vkax_bv64_ofNat_toNat hfhe64, hCurW] at this; exact hSc this,
          fun hNeFhe => ?_⟩
        dsimp only [Arg.val] at hNeFhe; rw [decide_eq_false_iff_not] at hNeFhe
        rw [wp_jump]; exact _hJc () ml3 ⟨rfl, fun _ heq => hNeFhe (by
          apply BitVec.eq_of_toNat_eq; rw [vkax_bv64_ofNat_toNat hfhe64, heq])⟩
      · dsimp only [Arg.val] at hK0; rw [decide_eq_false_iff_not] at hK0
        rw [wp_jump]; exact _hJc () ml3 ⟨rfl, fun h0 => absurd h0 hK0⟩
  · dsimp only [Arg.val] at hKGe; rw [decide_eq_false_iff_not] at hKGe
    have hkEq : k.toNat = lp.nHes := by omega
    rw [hkEq] at hCurW hWalkPrev
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun hBad => by
        dsimp only [Arg.val] at hBad; rw [decide_eq_true_iff] at hBad
        exact hFailWalk fun hW => by
          apply hBad; apply BitVec.eq_of_toNat_eq
          rw [vkax_bv64_ofNat_toNat hfhe64, hCurW, hW.2.1],
      fun hClose => ?_⟩
    dsimp only [Arg.val] at hClose; rw [decide_eq_false_iff_not, Classical.not_not] at hClose
    have hWalkClose : vkPolyHeWalk sh.hes lp.firstHe lp.nHes = lp.firstHe := by
      have := congrArg BitVec.toNat hClose; rw [vkax_bv64_ofNat_toNat hfhe64, hCurW] at this
      exact this
    have hAllSliceLid := vkax_cycle_covers_slice (hes := sh.hes) (nHes := sh.hdr.nHes)
      (fhe := lp.firstHe) (nhc := lp.nHes) (l := i.toNat)
      (by omega) hNextInj (fun j hj => ⟨(hWalkPrev j hj).1, (hWalkPrev j hj).2.1⟩)
      (fun j h0 hj => (hWalkPrev j hj).2.2.1 h0) (fun j hj => (hWalkPrev j hj).2.2.2.1)
    exact hk ⟨fun j hj => ⟨(hWalkPrev j hj).1, (hWalkPrev j hj).2.1, (hWalkPrev j hj).2.2.1,
      (hWalkPrev j hj).2.2.2.2⟩, hWalkClose, hAllSliceLid⟩

private theorem vkax_promote_shell_loops_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {bufsPtr outBPtr lP hP lOutPtr : BitVec 64} {lCap : Nat}
    {sh : VkPolyShellModel} {P : Mem 64 → Prop} {mR0 hmE : Mem 64} {kCont : Expr Val Cont [i64]}
    (hnfMax : sh.hdr.nFaces ≤ vkabMaxCount)
    (hnlLen : sh.hdr.nLoops = sh.loops.length) (hnlMax : sh.hdr.nLoops ≤ vkabMaxCount)
    (hnheLen : sh.hdr.nHes = sh.hes.length) (hnheMax : sh.hdr.nHes ≤ vkabMaxCount)
    (hoLOk : sh.hdr.nLoops ≤ lCap)
    (lbL : loadVal mR0 i64 (bufsPtr + 48#64) = some lP)
    (lbHe : loadVal mR0 i64 (bufsPtr + 64#64) = some hP)
    (loL : loadVal mR0 i64 (outBPtr + 128#64) = some lOutPtr)
    (hLArr : ∀ (i : Nat) (hi : i < sh.loops.length),
      VkaxPolyLoopRoAt (lP + BitVec.ofNat 64 (32 * i)) (sh.loops[i]'hi) mR0)
    (hHeArr : ∀ (h : Nat) (hh : h < sh.hes.length),
      VkaxPolyHeRoAt (hP + BitVec.ofNat 64 (48 * h)) (sh.hes[h]'hh) mR0)
    (hNextLt : ∀ (h : Nat) (hh : h < sh.hes.length), (sh.hes[h]'hh).next < sh.hdr.nHes)
    (hNextInj : ∀ a b, a < sh.hdr.nHes → b < sh.hdr.nHes →
      (sh.hes.getD a default).next = (sh.hes.getD b default).next → a = b)
    (hMem : (VkaxSlotArray 16 VkaxStepLoopSlot lOutPtr lCap ⋆ P ⋆ Eq mR0) hmE)
    (hFailLp : ∀ (mF : Mem 64),
      ¬ ((∀ (l : Nat) (hl : l < sh.loops.length), VkaxLoopOkAt sh l hl) ∧
         vkPolySumLoopHes sh.loops = sh.hdr.nHes) →
      (VkaxSlotArray 16 VkaxStepLoopSlot lOutPtr lCap ⋆ P ⋆ Eq mR0) mF → Q (6#64, ()) mF)
    (hk : ∀ ml3,
      (∀ (l : Nat) (hl : l < sh.loops.length), VkaxLoopOkAt sh l hl) →
      vkPolySumLoopHes sh.loops = sh.hdr.nHes →
      (let fLp : VkPolyLoopModel → VkabStepLoopModel := fun lp =>
         { heStart := lp.firstHe, heCnt := lp.nHes, isOuter := 1 - lp.isHole, faceId := lp.faceId }
       VkaxArrayAt 16 VkaxStepLoopAt lOutPtr (sh.loops.map fLp) ⋆
       VkaxSlotArray 16 VkaxStepLoopSlot (lOutPtr + BitVec.ofNat 64 (16 * sh.loops.length))
         (lCap - sh.loops.length) ⋆ P ⋆ Eq mR0) ml3 →
      wp Γ Q X kCont ml3) :
    let ldLp (iv off : BitVec 64) (kf : BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var bufsPtr) (Arg.imm 48)) fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ (vkaxOp2 (OpCode.mul i64) (Arg.var iv) (Arg.imm 32)) fun p1 =>
      Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var ld) (Arg.var p1.fst)) fun p2 =>
      Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var p2.fst) (Arg.imm off)) fun p3 =>
      Expr.load i64 (Arg.var p3.fst) kf
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]])
        (fun J3 => Blocks.cons (fun pi =>
          Expr.let_ (vkaxCmp CmpOp.ult (Arg.var pi.snd.fst)
            (Arg.var (BitVec.ofNat 64 sh.hdr.nLoops))) fun cL =>
          Expr.jnz (Arg.var cL.fst)
            (Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var bufsPtr) (Arg.imm 48)) fun p0 =>
             Expr.load i64 (Arg.var p0.fst) fun ld0 =>
             Expr.let_ (vkaxOp2 (OpCode.mul i64) (Arg.var pi.snd.fst) (Arg.imm 32)) fun p1 =>
             Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var ld0) (Arg.var p1.fst)) fun p2 =>
             Expr.load i64 (Arg.var p2.fst) fun fid =>
             ldLp pi.snd.fst 8 fun fhe => ldLp pi.snd.fst 16 fun nhc =>
             ldLp pi.snd.fst 24 fun ih =>
             Expr.let_ (vkaxCmp CmpOp.uge (Arg.var fid) (Arg.var (BitVec.ofNat 64 sh.hdr.nFaces)))
               fun c1 =>
             Expr.jnz (Arg.var c1.fst) (Expr.ret (Arg.imm 6, ()))
               (Expr.let_ (vkaxCmp CmpOp.ult (Arg.var nhc) (Arg.imm 2)) fun c2 =>
                Expr.jnz (Arg.var c2.fst) (Expr.ret (Arg.imm 6, ()))
                  (Expr.let_ (vkaxCmp CmpOp.ne (Arg.var fhe) (Arg.var pi.fst)) fun c3 =>
                   Expr.jnz (Arg.var c3.fst) (Expr.ret (Arg.imm 6, ()))
                     (Expr.let_ (vkaxOp2 (OpCode.sub i64)
                        (Arg.var (BitVec.ofNat 64 sh.hdr.nHes)) (Arg.var pi.fst)) fun rem =>
                      Expr.let_ (vkaxCmp CmpOp.ugt (Arg.var nhc) (Arg.var rem.fst)) fun c4 =>
                      Expr.jnz (Arg.var c4.fst) (Expr.ret (Arg.imm 6, ()))
                        (Expr.let_ (vkaxCmp CmpOp.ugt (Arg.var ih) (Arg.imm 1)) fun c5 =>
                         Expr.jnz (Arg.var c5.fst) (Expr.ret (Arg.imm 6, ()))
                           (vkaxShellLoopWalkExpr bufsPtr pi.snd.fst fhe nhc
                             (vkaxShellStoreLoopExpr outBPtr pi.snd.fst fhe nhc ih fid
                               (Expr.let_ (vkaxOp2 (OpCode.add i64)
                                  (Arg.var pi.fst) (Arg.var nhc)) fun cN =>
                                Expr.let_ (vkaxOp2 (OpCode.add i64)
                                  (Arg.var pi.snd.fst) (Arg.imm 1)) fun iN =>
                                Expr.jump J3.fst (Arg.var cN.fst, Arg.var iN.fst, ())))))))))
            (Expr.let_ (vkaxCmp CmpOp.ne (Arg.var pi.fst)
               (Arg.var (BitVec.ofNat 64 sh.hdr.nHes))) fun cSum =>
             Expr.jnz (Arg.var cSum.fst) (Expr.ret (Arg.imm 6, ())) kCont)) Blocks.nil)
        (fun J3 => Expr.jump J3.fst (Arg.imm 0, Arg.imm 0, ()))) hmE := by
  have hnf64 : sh.hdr.nFaces < 2 ^ 64 := by unfold vkabMaxCount at hnfMax; omega
  have hnl64 : sh.hdr.nLoops < 2 ^ 64 := by unfold vkabMaxCount at hnlMax; omega
  have hnhe64 : sh.hdr.nHes < 2 ^ 64 := by unfold vkabMaxCount at hnheMax; omega
  let fLp : VkPolyLoopModel → VkabStepLoopModel := fun lp =>
    { heStart := lp.firstHe, heCnt := lp.nHes, isOuter := 1 - lp.isHole, faceId := lp.faceId }
  let lpOkAt := VkaxLoopOkAt sh
  dsimp only
  floop_inv
    (inv := fun (curHe, i, ()) ml => i.toNat ≤ sh.loops.length ∧
      curHe.toNat = (sh.loops.take i.toNat).foldl (fun a x => a + x.nHes) 0 ∧
      curHe.toNat ≤ sh.hdr.nHes ∧
      (∀ (j : Nat) (hj : j < sh.loops.length), j < i.toNat → lpOkAt j hj) ∧
      (VkaxArrayAt 16 VkaxStepLoopAt lOutPtr ((sh.loops.take i.toNat).map fLp) ⋆
       VkaxSlotArray 16 VkaxStepLoopSlot (lOutPtr + BitVec.ofNat 64 (16 * i.toNat))
         (lCap - i.toNat) ⋆ P ⋆ Eq mR0) ml)
    (μ := fun (_, i, ()) => sh.loops.length - i.toNat)
  · fjump
    have h0n : (0 : BitVec 64).toNat = 0 := rfl
    refine ⟨by rw [h0n]; exact Nat.zero_le _, by rw [h0n]; rfl, by rw [h0n]; exact Nat.zero_le _,
      fun _ _ hj => by rw [h0n] at hj; omega, ?_⟩
    rw [h0n]; simp only [List.take_zero, List.map_nil, VkaxArrayAt, Nat.mul_zero, Nat.sub_zero]
    rw [show lOutPtr + BitVec.ofNat 64 0 = lOutPtr by simp]; fperm hMem
  rename_i ml3 hIH3 hi3Le hCurHeEq hCurHeLe hLpPrev hml3
  have hFailHere : ¬ ((∀ (l : Nat) (hl : l < sh.loops.length), lpOkAt l hl) ∧
      vkPolySumLoopHes sh.loops = sh.hdr.nHes) → Q (6#64, ()) ml3 := fun hNot => by
    have hRest := vkax_array_restore_slot (cap := lCap) (k := i.toNat)
      (fun _ _ _ hx => vkax_stepLoopAt_to_slot hx) (xs := (sh.loops.take i.toNat).map fLp)
      (by simp [List.length_take, Nat.min_eq_left hi3Le]) (by omega) (by fperm hml3)
    exact hFailLp ml3 hNot (by fperm hRest)
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat hnl64, wp_jnz]
  refine ⟨fun hLt3 => ?_, fun hGe3 => ?_⟩
  · dsimp only [Arg.val] at hLt3; rw [decide_eq_true_iff] at hLt3
    have hiLt : i.toNat < sh.loops.length := hnlLen ▸ hLt3
    have hiCap : i.toNat < lCap := by omega
    have hiM32 := vkax_bv64_mul_stride_var i 32 (by decide)
    let lp := sh.loops[i.toNat]'hiLt
    rcases hLArr i.toNat hiLt with ⟨hfid64, hfhe64, hnhc64, hih64, lfid, lfhe, lnhc, lih⟩
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (bufsPtr + 48 : BitVec 64) = bufsPtr + 48#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml3) lbL)
    apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (i * 32 : BitVec 64) = i * 32#64 from rfl, hiM32]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml3) lfid)
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (bufsPtr + 48 : BitVec 64) = bufsPtr + 48#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml3) lbL)
    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (i * 32 : BitVec 64) = i * 32#64 from rfl, hiM32,
        show (lP + BitVec.ofNat 64 (32 * i.toNat) + 8 : BitVec 64) =
          lP + BitVec.ofNat 64 (32 * i.toNat) + 8#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml3) lfhe)
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (bufsPtr + 48 : BitVec 64) = bufsPtr + 48#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml3) lbL)
    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (i * 32 : BitVec 64) = i * 32#64 from rfl, hiM32,
        show (lP + BitVec.ofNat 64 (32 * i.toNat) + 16 : BitVec 64) =
          lP + BitVec.ofNat 64 (32 * i.toNat) + 16#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml3) lnhc)
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (bufsPtr + 48 : BitVec 64) = bufsPtr + 48#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml3) lbL)
    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (i * 32 : BitVec 64) = i * 32#64 from rfl, hiM32,
        show (lP + BitVec.ofNat 64 (32 * i.toNat) + 24 : BitVec 64) =
          lP + BitVec.ofNat 64 (32 * i.toNat) + 24#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml3) lih)
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [BitVec.ule_eq_decide, vkax_bv64_ofNat_toNat hnf64, vkax_bv64_ofNat_toNat hfid64, wp_jnz]
    refine ⟨fun hBad => by
        dsimp only [Arg.val] at hBad; rw [decide_eq_true_iff] at hBad
        exact hFailHere fun h => by have := (h.1 i.toNat hiLt).1; omega,
      fun hFidOk => ?_⟩
    dsimp only [Arg.val] at hFidOk; rw [decide_eq_false_iff_not] at hFidOk
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat hnhc64,
        show (2 : BitVec 64).toNat = 2 from rfl, wp_jnz]
    refine ⟨fun hBad => by
        dsimp only [Arg.val] at hBad; rw [decide_eq_true_iff] at hBad
        exact hFailHere fun h => by have := (h.1 i.toNat hiLt).2.1; omega,
      fun hNhcGe2 => ?_⟩
    dsimp only [Arg.val] at hNhcGe2; rw [decide_eq_false_iff_not] at hNhcGe2
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun hBad => by
        dsimp only [Arg.val] at hBad; rw [decide_eq_true_iff] at hBad
        exact hFailHere fun h => by
          have := (h.1 i.toNat hiLt).2.2.1; apply hBad; apply BitVec.eq_of_toNat_eq
          rw [vkax_bv64_ofNat_toNat hfhe64, hCurHeEq, this],
      fun hFheEq => ?_⟩
    dsimp only [Arg.val] at hFheEq; rw [decide_eq_false_iff_not, Classical.not_not] at hFheEq
    have hfheCur : lp.firstHe = curHe.toNat := by
      have := congrArg BitVec.toNat hFheEq; rw [vkax_bv64_ofNat_toNat hfhe64] at this; exact this
    apply vkax_wp_sub64; apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    have hSubHe : (BitVec.ofNat 64 sh.hdr.nHes - curHe).toNat = sh.hdr.nHes - curHe.toNat := by
      rw [BitVec.toNat_sub, vkax_bv64_ofNat_toNat hnhe64]; omega
    rw [BitVec.ult_eq_decide, hSubHe, vkax_bv64_ofNat_toNat hnhc64, wp_jnz]
    refine ⟨fun hBad => by
        dsimp only [Arg.val] at hBad; rw [decide_eq_true_iff] at hBad
        exact hFailHere fun h => by
          have := (h.1 i.toNat hiLt).2.2.2.2.1; dsimp only [lp] at hfheCur; omega,
      fun hNhcLe => ?_⟩
    dsimp only [Arg.val] at hNhcLe; rw [decide_eq_false_iff_not] at hNhcLe
    have hNhcLe' : lp.firstHe + lp.nHes ≤ sh.hdr.nHes := by dsimp only [lp] at hfheCur ⊢; omega
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat hih64,
        show (1 : BitVec 64).toNat = 1 from rfl, wp_jnz]
    refine ⟨fun hBad => by
        dsimp only [Arg.val] at hBad; rw [decide_eq_true_iff] at hBad
        exact hFailHere fun h => by have := (h.1 i.toNat hiLt).2.2.2.2.2.1; omega,
      fun hIhLe => ?_⟩
    dsimp only [Arg.val] at hIhLe; rw [decide_eq_false_iff_not] at hIhLe
    refine vkax_promote_shell_loop_walk_wp hiLt hnheLen hnheMax hNhcLe' hfhe64 hnhc64
      lbHe hHeArr hNextLt hNextInj (by fperm hml3)
      (fun hNotW => hFailHere fun h => hNotW (h.1 i.toNat hiLt).2.2.2.2.2.2)
      fun ⟨hWalkSteps, hWalkClose, hAllSliceLid⟩ => ?_
    have hLpOkI : lpOkAt i.toNat hiLt :=
      ⟨by omega, by omega, by rw [hfheCur, hCurHeEq],
       by dsimp only [lp] at hNhcLe'; omega, by dsimp only [lp] at hNhcLe'; omega, by omega,
       hWalkSteps, hWalkClose, hAllSliceLid⟩
    rw [vkax_slotArray_cons_at 16 VkaxStepLoopSlot lOutPtr hiCap] at hml3
    refine vkax_wp_store_poly_loop
      (by unfold vkabMaxCount at hnheMax; omega) (by unfold vkabMaxCount at hnheMax; omega)
      (by omega) (by unfold vkabMaxCount at hnfMax; omega)
      (by fperm hml3) loL fun ml3d hml3d => ?_
    apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    have hi1 : (i + 1 : BitVec 64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by unfold vkabMaxCount at hnlMax; omega)]
    have hCur1 : (curHe + BitVec.ofNat 64 lp.nHes).toNat = curHe.toNat + lp.nHes := by
      rw [BitVec.toNat_add, vkax_bv64_ofNat_toNat hnhc64,
          Nat.mod_eq_of_lt (by unfold vkabMaxCount at hnheMax; omega)]
    rw [wp_jump]; apply hIH3 (curHe + BitVec.ofNat 64 lp.nHes, i + 1, ()) ml3d (by rw [hi1]; omega)
    refine ⟨by rw [hi1]; omega,
      by rw [hCur1, hi1, vkax_foldl_add_take_succ (fun x => x.nHes) sh.loops hiLt, hCurHeEq],
      by rw [hCur1]; omega, fun j hj hjl => ?_, ?_⟩
    · rw [hi1] at hjl; by_cases hje : j < i.toNat
      · exact hLpPrev j hj hje
      · have hjEq : j = i.toNat := by omega
        simp only [hjEq]; exact hLpOkI
    · rw [hi1, vkax_list_take_succ_map fLp sh.loops hiLt,
          vkax_arrayAt_append 16 VkaxStepLoopAt lOutPtr]
      simp only [List.length_map, List.length_take, Nat.min_eq_left hi3Le]
      dsimp only [fLp, lp] at hml3d ⊢; fperm hml3d
  · dsimp only [Arg.val] at hGe3; rw [decide_eq_false_iff_not] at hGe3
    have hiEq : i.toNat = sh.loops.length := by omega
    rw [hiEq, List.take_length] at hCurHeEq hml3
    have hAllLp : ∀ (j : Nat) (hj : j < sh.loops.length), lpOkAt j hj :=
      fun j hj => hLpPrev j hj (hiEq ▸ hj)
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun hBad => by
        dsimp only [Arg.val] at hBad; rw [decide_eq_true_iff] at hBad
        exact hFailHere fun h => by
          apply hBad; apply BitVec.eq_of_toNat_eq; rw [vkax_bv64_ofNat_toNat hnhe64, hCurHeEq]
          exact h.2,
      fun hSumHe => ?_⟩
    dsimp only [Arg.val] at hSumHe; rw [decide_eq_false_iff_not, Classical.not_not] at hSumHe
    have hSumLoopHes : vkPolySumLoopHes sh.loops = sh.hdr.nHes := by
      have := congrArg BitVec.toNat hSumHe; rw [vkax_bv64_ofNat_toNat hnhe64, hCurHeEq] at this
      exact this
    exact hk ml3 hAllLp hSumLoopHes hml3

private def vkaxShellFaceInnerExpr (bufsPtr i flp nlc : BitVec 64)
    (kCont : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun Jk => Blocks.cons (fun pk =>
      Expr.let_ (vkaxCmp CmpOp.ult (Arg.var pk.fst) (Arg.var nlc)) fun cL =>
      Expr.jnz (Arg.var cL.fst)
        (Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var bufsPtr) (Arg.imm 48)) fun p0 =>
         Expr.load i64 (Arg.var p0.fst) fun ld0 =>
         Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var flp) (Arg.var pk.fst)) fun s0 =>
         Expr.let_ (vkaxOp2 (OpCode.mul i64) (Arg.var s0.fst) (Arg.imm 32)) fun p1 =>
         Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var ld0) (Arg.var p1.fst)) fun p2 =>
         Expr.load i64 (Arg.var p2.fst) fun lf =>
         Expr.let_ (vkaxCmp CmpOp.ne (Arg.var lf) (Arg.var i)) fun cF =>
         Expr.jnz (Arg.var cF.fst) (Expr.ret (Arg.imm 6, ()))
           (Expr.group (sig := [[]])
             (fun _ => Blocks.cons (fun _ =>
               Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var pk.fst) (Arg.imm 1)) fun kN =>
               Expr.jump Jk.fst (Arg.var kN.fst, ())) Blocks.nil)
             (fun Jc =>
               Expr.let_ (vkaxCmp CmpOp.ugt (Arg.var pk.fst) (Arg.imm 0)) fun cPos =>
               Expr.jnz (Arg.var cPos.fst)
                 (Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var bufsPtr) (Arg.imm 48)) fun q0 =>
                  Expr.load i64 (Arg.var q0.fst) fun lq0 =>
                  Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var flp) (Arg.var pk.fst)) fun t0 =>
                  Expr.let_ (vkaxOp2 (OpCode.mul i64) (Arg.var t0.fst) (Arg.imm 32)) fun q1 =>
                  Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var lq0) (Arg.var q1.fst)) fun q2 =>
                  Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var q2.fst) (Arg.imm 24)) fun q3 =>
                  Expr.load i64 (Arg.var q3.fst) fun lih =>
                  Expr.let_ (vkaxCmp CmpOp.ne (Arg.var lih) (Arg.imm 1)) fun cH =>
                  Expr.jnz (Arg.var cH.fst) (Expr.ret (Arg.imm 6, ())) (Expr.jump Jc.fst ()))
                 (Expr.jump Jc.fst ()))))
        kCont) Blocks.nil)
    (fun Jk => Expr.jump Jk.fst (Arg.imm 0, ()))

private theorem vkax_promote_shell_face_inner_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {bufsPtr lP i : BitVec 64} {sh : VkPolyShellModel}
    {P : Mem 64 → Prop} {mR0 ml4 : Mem 64} {kCont : Expr Val Cont [i64]}
    (hiLt : i.toNat < sh.faces.length)
    (hnlLen : sh.hdr.nLoops = sh.loops.length) (hnlMax : sh.hdr.nLoops ≤ vkabMaxCount)
    (hFlpNlcLe : (sh.faces[i.toNat]'hiLt).firstLoop + (sh.faces[i.toNat]'hiLt).nLoops ≤
      sh.hdr.nLoops)
    (hflp64 : (sh.faces[i.toNat]'hiLt).firstLoop < 2 ^ 64)
    (hnlc64 : (sh.faces[i.toNat]'hiLt).nLoops < 2 ^ 64)
    (lbL : loadVal mR0 i64 (bufsPtr + 48#64) = some lP)
    (hLArr : ∀ (l : Nat) (hl : l < sh.loops.length),
      VkaxPolyLoopRoAt (lP + BitVec.ofNat 64 (32 * l)) (sh.loops[l]'hl) mR0)
    (hml4 : (P ⋆ Eq mR0) ml4)
    (hFailInner : ¬ (let fc := sh.faces[i.toNat]'hiLt
      (∀ k, k < fc.nLoops → (sh.loops.getD (fc.firstLoop + k) default).faceId = i.toNat) ∧
      (∀ k, 1 ≤ k → k < fc.nLoops → (sh.loops.getD (fc.firstLoop + k) default).isHole = 1)) →
      Q (6#64, ()) ml4)
    (hk : (let fc := sh.faces[i.toNat]'hiLt
      (∀ k, k < fc.nLoops → (sh.loops.getD (fc.firstLoop + k) default).faceId = i.toNat) ∧
      (∀ k, 1 ≤ k → k < fc.nLoops → (sh.loops.getD (fc.firstLoop + k) default).isHole = 1)) →
      wp Γ Q X kCont ml4) :
    let fc := sh.faces[i.toNat]'hiLt
    wp Γ Q X
      (vkaxShellFaceInnerExpr bufsPtr i (BitVec.ofNat 64 fc.firstLoop) (BitVec.ofNat 64 fc.nLoops)
        kCont) ml4 := by
  dsimp only [vkaxShellFaceInnerExpr]
  generalize sh.faces[i.toNat]'hiLt = fc at hFlpNlcLe hflp64 hnlc64 hFailInner hk ⊢
  floop_inv
    (inv := fun (k, ()) mk => ml4 = mk ∧ k.toNat ≤ fc.nLoops ∧
      (∀ j, j < k.toNat → (sh.loops.getD (fc.firstLoop + j) default).faceId = i.toNat) ∧
      (∀ j, 1 ≤ j → j < k.toNat → (sh.loops.getD (fc.firstLoop + j) default).isHole = 1))
    (μ := fun (k, ()) => fc.nLoops - k.toNat)
  · fjump
    have h0n : (0 : BitVec 64).toNat = 0 := rfl
    exact ⟨rfl, by rw [h0n]; exact Nat.zero_le _,
      fun _ hj => by rw [h0n] at hj; omega, fun _ _ hj => by rw [h0n] at hj; omega⟩
  rename_i hIHk hkLe hFIdPrev hHolePrev
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat hnlc64, wp_jnz]
  refine ⟨fun hKLt => ?_, fun hKGe => ?_⟩
  · dsimp only [Arg.val] at hKLt; rw [decide_eq_true_iff] at hKLt
    have hIdxLt : fc.firstLoop + k.toNat < sh.loops.length := by omega
    have hSumBv : BitVec.ofNat 64 fc.firstLoop + k = BitVec.ofNat 64 (fc.firstLoop + k.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, vkax_bv64_ofNat_toNat hflp64,
          vkax_bv64_ofNat_toNat (by unfold vkabMaxCount at hnlMax; omega),
          Nat.mod_eq_of_lt (by unfold vkabMaxCount at hnlMax; omega)]
    have hSumM : BitVec.ofNat 64 (fc.firstLoop + k.toNat) * 32#64 =
        BitVec.ofNat 64 (32 * (fc.firstLoop + k.toNat)) := by
      rw [vkax_bv64_mul_stride_var _ 32 (by decide),
          vkax_bv64_ofNat_toNat (by unfold vkabMaxCount at hnlMax; omega)]
    rcases hLArr (fc.firstLoop + k.toNat) hIdxLt with ⟨hlf64, _, _, hli64, llf, _, _, lli⟩
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (bufsPtr + 48 : BitVec 64) = bufsPtr + 48#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq hml4 lbL)
    apply vkax_wp_add64; apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [hSumBv, show (BitVec.ofNat 64 (fc.firstLoop + k.toNat) * 32 : BitVec 64) =
      BitVec.ofNat 64 (32 * (fc.firstLoop + k.toNat)) from hSumM]
    apply vkax_wp_load64 (vkax_load_from_eq hml4 llf)
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun hBad => by
        dsimp only [Arg.val] at hBad; rw [decide_eq_true_iff] at hBad
        exact hFailInner fun hI => by
          have hF := hI.1 k.toNat hKLt; rw [vkax_getD_eq_s _ _ hIdxLt] at hF
          apply hBad; apply BitVec.eq_of_toNat_eq; rw [vkax_bv64_ofNat_toNat hlf64, hF],
      fun hFIdOk => ?_⟩
    dsimp only [Arg.val] at hFIdOk; rw [decide_eq_false_iff_not, Classical.not_not] at hFIdOk
    have hFIdK : (sh.loops.getD (fc.firstLoop + k.toNat) default).faceId = i.toNat := by
      rw [vkax_getD_eq_s _ _ hIdxLt]
      have := congrArg BitVec.toNat hFIdOk; rw [vkax_bv64_ofNat_toNat hlf64] at this; exact this
    apply wp_join_group (ts := [])
      (P := fun () mK =>
        ml4 = mK ∧ (1 ≤ k.toNat → (sh.loops.getD (fc.firstLoop + k.toNat) default).isHole = 1))
    · rintro _Jk ⟨⟩ _ ⟨rfl, hHoleK⟩
      apply vkax_wp_add64; dsimp only [Arg.val]
      have hk1 : (k + 1 : BitVec 64).toNat = k.toNat + 1 := by
        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by unfold vkabMaxCount at hnlMax; omega)]
      rw [wp_jump]; apply hIHk (k + 1, ()) ml4 (by rw [hk1]; omega)
      refine ⟨rfl, by rw [hk1]; omega, fun j hj => ?_, fun j h1 hj => ?_⟩
      · rw [hk1] at hj; by_cases hje : j < k.toNat
        · exact hFIdPrev j hje
        · have : j = k.toNat := by omega
          rw [this]; exact hFIdK
      · rw [hk1] at hj; by_cases hje : j < k.toNat
        · exact hHolePrev j h1 hje
        · have : j = k.toNat := by omega
          rw [this]; exact hHoleK (by omega)
    · intro _Jk _hJk
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
      rw [BitVec.ult_eq_decide, show (0 : BitVec 64).toNat = 0 from rfl, wp_jnz]
      refine ⟨fun hKPos => ?_, fun hK0 => ?_⟩
      · dsimp only [Arg.val] at hKPos; rw [decide_eq_true_iff] at hKPos
        apply vkax_wp_add64; dsimp only [Arg.val]
        rw [show (bufsPtr + 48 : BitVec 64) = bufsPtr + 48#64 from rfl]
        apply vkax_wp_load64 (vkax_load_from_eq hml4 lbL)
        apply vkax_wp_add64; apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64
        dsimp only [Arg.val]
        rw [hSumBv, show (BitVec.ofNat 64 (fc.firstLoop + k.toNat) * 32 : BitVec 64) =
              BitVec.ofNat 64 (32 * (fc.firstLoop + k.toNat)) from hSumM,
            show (lP + BitVec.ofNat 64 (32 * (fc.firstLoop + k.toNat)) + 24 : BitVec 64) =
              lP + BitVec.ofNat 64 (32 * (fc.firstLoop + k.toNat)) + 24#64 from rfl]
        apply vkax_wp_load64 (vkax_load_from_eq hml4 lli)
        apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
        refine ⟨fun hBad => by
            dsimp only [Arg.val] at hBad; rw [decide_eq_true_iff] at hBad
            exact hFailInner fun hI => by
              have hH := hI.2 k.toNat (by omega) hKLt; rw [vkax_getD_eq_s _ _ hIdxLt] at hH
              exact hBad (by rw [hH]; rfl),
          fun hHole1 => ?_⟩
        dsimp only [Arg.val] at hHole1; rw [decide_eq_false_iff_not, Classical.not_not] at hHole1
        have hH1 : (sh.loops.getD (fc.firstLoop + k.toNat) default).isHole = 1 := by
          rw [vkax_getD_eq_s _ _ hIdxLt]
          have := congrArg BitVec.toNat hHole1; rw [vkax_bv64_ofNat_toNat hli64] at this; exact this
        rw [wp_jump]; exact _hJk () ml4 ⟨rfl, fun _ => hH1⟩
      · dsimp only [Arg.val] at hK0; rw [decide_eq_false_iff_not] at hK0
        rw [wp_jump]; exact _hJk () ml4 ⟨rfl, fun h1 => by omega⟩
  · dsimp only [Arg.val] at hKGe; rw [decide_eq_false_iff_not] at hKGe
    have hkEq : k.toNat = fc.nLoops := by omega
    rw [hkEq] at hFIdPrev hHolePrev
    exact hk ⟨hFIdPrev, hHolePrev⟩

private theorem vkax_promote_shell_faces_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {bufsPtr outBPtr fP lP fOutPtr : BitVec 64} {fCap : Nat}
    {sh : VkPolyShellModel} {P : Mem 64 → Prop} {mR0 ml3 : Mem 64} {kCont : Expr Val Cont [i64]}
    (hnsuMax : sh.hdr.nSurfs ≤ vkabMaxCount)
    (hnfLen : sh.hdr.nFaces = sh.faces.length) (hnfMax : sh.hdr.nFaces ≤ vkabMaxCount)
    (hnlLen : sh.hdr.nLoops = sh.loops.length) (hnlMax : sh.hdr.nLoops ≤ vkabMaxCount)
    (hoFOk : sh.hdr.nFaces ≤ fCap)
    (lbF : loadVal mR0 i64 (bufsPtr + 32#64) = some fP)
    (lbL : loadVal mR0 i64 (bufsPtr + 48#64) = some lP)
    (loF : loadVal mR0 i64 (outBPtr + 144#64) = some fOutPtr)
    (hFArr : ∀ (i : Nat) (hi : i < sh.faces.length),
      VkaxPolyFaceRoAt (fP + BitVec.ofNat 64 (32 * i)) (sh.faces[i]'hi) mR0)
    (hLArr : ∀ (l : Nat) (hl : l < sh.loops.length),
      VkaxPolyLoopRoAt (lP + BitVec.ofNat 64 (32 * l)) (sh.loops[l]'hl) mR0)
    (hMem : (VkaxArraySlots 8 fOutPtr fCap ⋆ P ⋆ Eq mR0) ml3)
    (hFailFc : ∀ (mF : Mem 64),
      ¬ ((∀ (f : Nat) (hf : f < sh.faces.length), VkaxFaceOkAt sh f hf) ∧
         vkPolySumFaceLoops sh.faces = sh.hdr.nLoops) →
      (VkaxArraySlots 8 fOutPtr fCap ⋆ P ⋆ Eq mR0) mF → Q (6#64, ()) mF)
    (hk : ∀ ml4,
      (∀ (f : Nat) (hf : f < sh.faces.length), VkaxFaceOkAt sh f hf) →
      vkPolySumFaceLoops sh.faces = sh.hdr.nLoops →
      (let fFc : Nat → VkabFaceModel := fun f =>
         let fc := sh.faces.getD f default
         { faceId := f, shellId := 0, surfId := fc.surfId, orient := 1,
           loopStart := fc.firstLoop, loopCnt := fc.nLoops, coneROrigS := 0, coneSemiS := 0 }
       VkaxArrayAt 64 VkaxFaceAt fOutPtr ((List.range sh.faces.length).map fFc) ⋆
       VkaxArraySlots 8 (fOutPtr + BitVec.ofNat 64 (64 * sh.faces.length))
         (fCap - sh.faces.length) ⋆ P ⋆ Eq mR0) ml4 →
      wp Γ Q X kCont ml4) :
    let ldFc (iv off : BitVec 64) (kf : BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var bufsPtr) (Arg.imm 32)) fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ (vkaxOp2 (OpCode.mul i64) (Arg.var iv) (Arg.imm 32)) fun p1 =>
      Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var ld) (Arg.var p1.fst)) fun p2 =>
      Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var p2.fst) (Arg.imm off)) fun p3 =>
      Expr.load i64 (Arg.var p3.fst) kf
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]])
        (fun J4 => Blocks.cons (fun pi =>
          Expr.let_ (vkaxCmp CmpOp.ult (Arg.var pi.fst) (Arg.var (BitVec.ofNat 64 sh.hdr.nFaces)))
            fun cL =>
          Expr.jnz (Arg.var cL.fst)
            (Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var bufsPtr) (Arg.imm 32)) fun p0 =>
             Expr.load i64 (Arg.var p0.fst) fun ld0 =>
             Expr.let_ (vkaxOp2 (OpCode.mul i64) (Arg.var pi.fst) (Arg.imm 32)) fun p1 =>
             Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var ld0) (Arg.var p1.fst)) fun p2 =>
             Expr.load i64 (Arg.var p2.fst) fun sid =>
             ldFc pi.fst 8 fun flp => ldFc pi.fst 16 fun nlc =>
             Expr.let_ (vkaxCmp CmpOp.uge (Arg.var sid) (Arg.var (BitVec.ofNat 64 sh.hdr.nSurfs)))
               fun c1 =>
             Expr.jnz (Arg.var c1.fst) (Expr.ret (Arg.imm 6, ()))
               (Expr.let_ (vkaxCmp CmpOp.eq (Arg.var nlc) (Arg.imm 0)) fun c2 =>
                Expr.jnz (Arg.var c2.fst) (Expr.ret (Arg.imm 6, ()))
                  (Expr.let_ (vkaxCmp CmpOp.ne (Arg.var flp) (Arg.var pi.snd.fst)) fun c3 =>
                   Expr.jnz (Arg.var c3.fst) (Expr.ret (Arg.imm 6, ()))
                     (Expr.let_ (vkaxOp2 (OpCode.sub i64)
                        (Arg.var (BitVec.ofNat 64 sh.hdr.nLoops)) (Arg.var pi.snd.fst)) fun rem =>
                      Expr.let_ (vkaxCmp CmpOp.ugt (Arg.var nlc) (Arg.var rem.fst)) fun c4 =>
                      Expr.jnz (Arg.var c4.fst) (Expr.ret (Arg.imm 6, ()))
                        (Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var bufsPtr) (Arg.imm 48))
                           fun q0 =>
                         Expr.load i64 (Arg.var q0.fst) fun lq0 =>
                         Expr.let_ (vkaxOp2 (OpCode.mul i64) (Arg.var flp) (Arg.imm 32)) fun q1 =>
                         Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var lq0) (Arg.var q1.fst))
                           fun q2 =>
                         Expr.let_ (vkaxOp2 (OpCode.add i64) (Arg.var q2.fst) (Arg.imm 24))
                           fun q3 =>
                         Expr.load i64 (Arg.var q3.fst) fun fih =>
                         Expr.let_ (vkaxCmp CmpOp.ne (Arg.var fih) (Arg.imm 0)) fun c5 =>
                         Expr.jnz (Arg.var c5.fst) (Expr.ret (Arg.imm 6, ()))
                           (vkaxShellFaceInnerExpr bufsPtr pi.fst flp nlc
                             (vkaxShellStoreFaceExpr outBPtr pi.fst sid flp nlc
                               (Expr.let_ (vkaxOp2 (OpCode.add i64)
                                  (Arg.var pi.snd.fst) (Arg.var nlc)) fun cN =>
                                Expr.let_ (vkaxOp2 (OpCode.add i64)
                                  (Arg.var pi.fst) (Arg.imm 1)) fun iN =>
                                Expr.jump J4.fst (Arg.var iN.fst, Arg.var cN.fst, ())))))))))
            (Expr.let_ (vkaxCmp CmpOp.ne (Arg.var pi.snd.fst)
               (Arg.var (BitVec.ofNat 64 sh.hdr.nLoops))) fun cSum =>
             Expr.jnz (Arg.var cSum.fst) (Expr.ret (Arg.imm 6, ())) kCont)) Blocks.nil)
        (fun J4 => Expr.jump J4.fst (Arg.imm 0, Arg.imm 0, ()))) ml3 := by
  have hnsu64 : sh.hdr.nSurfs < 2 ^ 64 := by unfold vkabMaxCount at hnsuMax; omega
  have hnf64 : sh.hdr.nFaces < 2 ^ 64 := by unfold vkabMaxCount at hnfMax; omega
  have hnl64 : sh.hdr.nLoops < 2 ^ 64 := by unfold vkabMaxCount at hnlMax; omega
  let fFc : Nat → VkabFaceModel := fun f =>
    let fc := sh.faces.getD f default
    { faceId := f, shellId := 0, surfId := fc.surfId, orient := 1,
      loopStart := fc.firstLoop, loopCnt := fc.nLoops, coneROrigS := 0, coneSemiS := 0 }
  let fcOkAt := VkaxFaceOkAt sh
  dsimp only
  floop_inv
    (inv := fun (i, curLp, ()) ml => i.toNat ≤ sh.faces.length ∧
      curLp.toNat = (sh.faces.take i.toNat).foldl (fun a x => a + x.nLoops) 0 ∧
      curLp.toNat ≤ sh.hdr.nLoops ∧
      (∀ (j : Nat) (hj : j < sh.faces.length), j < i.toNat → fcOkAt j hj) ∧
      (VkaxArrayAt 64 VkaxFaceAt fOutPtr ((List.range i.toNat).map fFc) ⋆
       VkaxArraySlots 8 (fOutPtr + BitVec.ofNat 64 (64 * i.toNat)) (fCap - i.toNat) ⋆
       P ⋆ Eq mR0) ml)
    (μ := fun (i, _, ()) => sh.faces.length - i.toNat)
  · fjump
    have h0n : (0 : BitVec 64).toNat = 0 := rfl
    refine ⟨by rw [h0n]; exact Nat.zero_le _, by rw [h0n]; rfl, by rw [h0n]; exact Nat.zero_le _,
      fun _ _ hj => by rw [h0n] at hj; omega, ?_⟩
    rw [h0n]; simp only [List.range_zero, List.map_nil, VkaxArrayAt, Nat.mul_zero, Nat.sub_zero]
    rw [show fOutPtr + BitVec.ofNat 64 0 = fOutPtr by simp]; fperm hMem
  rename_i ml4 hIH4 hi4Le hCurLpEq hCurLpLe hFcPrev hml4
  have hFailHere : ¬ ((∀ (f : Nat) (hf : f < sh.faces.length), fcOkAt f hf) ∧
      vkPolySumFaceLoops sh.faces = sh.hdr.nLoops) → Q (6#64, ()) ml4 := fun hNot => by
    have hRest := vkax_array_restore_words (cap := fCap) (k := i.toNat)
      (fun _ _ _ hx => vkax_faceAt_to_slots hx) (xs := (List.range i.toNat).map fFc)
      (by simp) (by omega) (by fperm hml4)
    exact hFailFc ml4 hNot (by fperm hRest)
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat hnf64, wp_jnz]
  refine ⟨fun hLt4 => ?_, fun hGe4 => ?_⟩
  · dsimp only [Arg.val] at hLt4; rw [decide_eq_true_iff] at hLt4
    have hiLt : i.toNat < sh.faces.length := hnfLen ▸ hLt4
    have hiCap : i.toNat < fCap := by omega
    have hiM32 := vkax_bv64_mul_stride_var i 32 (by decide)
    let fc := sh.faces[i.toNat]'hiLt
    rcases hFArr i.toNat hiLt with ⟨hsid64, hflp64, hnlc64, htag64, lsid, lflp, lnlc⟩
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (bufsPtr + 32 : BitVec 64) = bufsPtr + 32#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml4) lbF)
    apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (i * 32 : BitVec 64) = i * 32#64 from rfl, hiM32]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml4) lsid)
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (bufsPtr + 32 : BitVec 64) = bufsPtr + 32#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml4) lbF)
    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (i * 32 : BitVec 64) = i * 32#64 from rfl, hiM32,
        show (fP + BitVec.ofNat 64 (32 * i.toNat) + 8 : BitVec 64) =
          fP + BitVec.ofNat 64 (32 * i.toNat) + 8#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml4) lflp)
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (bufsPtr + 32 : BitVec 64) = bufsPtr + 32#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml4) lbF)
    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (i * 32 : BitVec 64) = i * 32#64 from rfl, hiM32,
        show (fP + BitVec.ofNat 64 (32 * i.toNat) + 16 : BitVec 64) =
          fP + BitVec.ofNat 64 (32 * i.toNat) + 16#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml4) lnlc)
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [BitVec.ule_eq_decide, vkax_bv64_ofNat_toNat hnsu64, vkax_bv64_ofNat_toNat hsid64, wp_jnz]
    refine ⟨fun hBad => by
        dsimp only [Arg.val] at hBad; rw [decide_eq_true_iff] at hBad
        exact hFailHere fun h => by have := (h.1 i.toNat hiLt).1; omega,
      fun hSidOk => ?_⟩
    dsimp only [Arg.val] at hSidOk; rw [decide_eq_false_iff_not] at hSidOk
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun hBad => by
        dsimp only [Arg.val] at hBad; rw [decide_eq_true_iff] at hBad
        exact hFailHere fun h => by
          have := (h.1 i.toNat hiLt).2.1; have h0 := congrArg BitVec.toNat hBad
          rw [vkax_bv64_ofNat_toNat hnlc64, show (0 : BitVec 64).toNat = 0 from rfl] at h0; omega,
      fun hNlcPos => ?_⟩
    dsimp only [Arg.val] at hNlcPos; rw [decide_eq_false_iff_not] at hNlcPos
    have hnlcGe1 : 1 ≤ fc.nLoops := by
      by_cases h0 : fc.nLoops = 0
      · exact absurd (by dsimp only [fc] at h0; rw [h0]; rfl) hNlcPos
      · omega
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun hBad => by
        dsimp only [Arg.val] at hBad; rw [decide_eq_true_iff] at hBad
        exact hFailHere fun h => by
          have := (h.1 i.toNat hiLt).2.2.1; apply hBad; apply BitVec.eq_of_toNat_eq
          rw [vkax_bv64_ofNat_toNat hflp64, hCurLpEq, this],
      fun hFlpEq => ?_⟩
    dsimp only [Arg.val] at hFlpEq; rw [decide_eq_false_iff_not, Classical.not_not] at hFlpEq
    have hflpCur : fc.firstLoop = curLp.toNat := by
      have := congrArg BitVec.toNat hFlpEq; rw [vkax_bv64_ofNat_toNat hflp64] at this; exact this
    apply vkax_wp_sub64; apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    have hSubLp : (BitVec.ofNat 64 sh.hdr.nLoops - curLp).toNat = sh.hdr.nLoops - curLp.toNat := by
      rw [BitVec.toNat_sub, vkax_bv64_ofNat_toNat hnl64]; omega
    rw [BitVec.ult_eq_decide, hSubLp, vkax_bv64_ofNat_toNat hnlc64, wp_jnz]
    refine ⟨fun hBad => by
        dsimp only [Arg.val] at hBad; rw [decide_eq_true_iff] at hBad
        exact hFailHere fun h => by
          have := (h.1 i.toNat hiLt).2.2.2.2.1; dsimp only [fc] at hflpCur; omega,
      fun hNlcLe => ?_⟩
    dsimp only [Arg.val] at hNlcLe; rw [decide_eq_false_iff_not] at hNlcLe
    have hFlpNlcLe : fc.firstLoop + fc.nLoops ≤ sh.hdr.nLoops := by
      dsimp only [fc] at hflpCur ⊢; omega
    have hFlpLt : fc.firstLoop < sh.loops.length := by omega
    have hFlpM : BitVec.ofNat 64 fc.firstLoop * 32#64 = BitVec.ofNat 64 (32 * fc.firstLoop) := by
      rw [vkax_bv64_mul_stride_var _ 32 (by decide), vkax_bv64_ofNat_toNat hflp64]
    rcases hLArr fc.firstLoop hFlpLt with ⟨_, _, _, hflpIh64, _, _, _, lflpIh⟩
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (bufsPtr + 48 : BitVec 64) = bufsPtr + 48#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml4) lbL)
    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (BitVec.ofNat 64 fc.firstLoop * 32 : BitVec 64) =
          BitVec.ofNat 64 (32 * fc.firstLoop) from hFlpM,
        show (lP + BitVec.ofNat 64 (32 * fc.firstLoop) + 24 : BitVec 64) =
          lP + BitVec.ofNat 64 (32 * fc.firstLoop) + 24#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml4) lflpIh)
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun hBad => by
        dsimp only [Arg.val] at hBad; rw [decide_eq_true_iff] at hBad
        exact hFailHere fun h => by
          have hIh := (h.1 i.toNat hiLt).2.2.2.2.2.2.1
          rw [vkax_getD_eq_s _ _ hFlpLt] at hIh; exact hBad (by rw [hIh]; rfl),
      fun hIh0 => ?_⟩
    dsimp only [Arg.val] at hIh0; rw [decide_eq_false_iff_not, Classical.not_not] at hIh0
    have hFlpHole0 : (sh.loops.getD fc.firstLoop default).isHole = 0 := by
      rw [vkax_getD_eq_s _ _ hFlpLt]
      have := congrArg BitVec.toNat hIh0; rw [vkax_bv64_ofNat_toNat hflpIh64] at this; exact this
    refine vkax_promote_shell_face_inner_wp hiLt hnlLen hnlMax hFlpNlcLe hflp64 hnlc64
      lbL hLArr (by fperm hml4)
      (fun hNotI => hFailHere fun h => hNotI (h.1 i.toNat hiLt).2.2.2.2.2.2.2)
      fun ⟨hFIdAll, hHoleAll⟩ => ?_
    have hFcOkI : fcOkAt i.toNat hiLt :=
      ⟨by omega, hnlcGe1, by rw [hflpCur, hCurLpEq],
       by dsimp only [fc] at hFlpNlcLe; omega, by dsimp only [fc] at hFlpNlcLe; omega,
       htag64, hFlpHole0, hFIdAll, hHoleAll⟩
    rw [vkax_arraySlots_cons_at 8 fOutPtr hiCap] at hml4
    refine vkax_wp_store_poly_face (by unfold vkabMaxCount at hnfMax; omega) hsid64 hflp64 hnlc64
      (by fperm hml4) loF fun mf8 hmf8 => ?_
    have hfFci : fFc i.toNat =
        { faceId := i.toNat, shellId := 0, surfId := fc.surfId, orient := 1,
          loopStart := fc.firstLoop, loopCnt := fc.nLoops, coneROrigS := 0, coneSemiS := 0 } := by
      dsimp only [fFc]; rw [vkax_getD_eq_s _ _ hiLt]
    rw [← hfFci] at hmf8
    apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    have hi1 : (i + 1 : BitVec 64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by unfold vkabMaxCount at hnfMax; omega)]
    have hCur1 : (curLp + BitVec.ofNat 64 fc.nLoops).toNat = curLp.toNat + fc.nLoops := by
      rw [BitVec.toNat_add, vkax_bv64_ofNat_toNat hnlc64,
          Nat.mod_eq_of_lt (by unfold vkabMaxCount at hnlMax; omega)]
    rw [wp_jump]; apply hIH4 (i + 1, curLp + BitVec.ofNat 64 fc.nLoops, ()) mf8 (by rw [hi1]; omega)
    refine ⟨by rw [hi1]; omega,
      by rw [hCur1, hi1, vkax_foldl_add_take_succ (fun x => x.nLoops) sh.faces hiLt, hCurLpEq],
      by rw [hCur1]; omega, fun j hj hjl => ?_, ?_⟩
    · rw [hi1] at hjl; by_cases hje : j < i.toNat
      · exact hFcPrev j hj hje
      · have hjEq : j = i.toNat := by omega
        simp only [hjEq]; exact hFcOkI
    · rw [hi1, List.range_succ, List.map_append, List.map_singleton,
          vkax_arrayAt_append 64 VkaxFaceAt fOutPtr]
      simp only [List.length_map, List.length_range]; fperm hmf8
  · dsimp only [Arg.val] at hGe4; rw [decide_eq_false_iff_not] at hGe4
    have hiEq : i.toNat = sh.faces.length := by omega
    rw [hiEq, List.take_length] at hCurLpEq
    rw [hiEq] at hml4
    have hAllFc : ∀ (j : Nat) (hj : j < sh.faces.length), fcOkAt j hj :=
      fun j hj => hFcPrev j hj (hiEq ▸ hj)
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun hBad => by
        dsimp only [Arg.val] at hBad; rw [decide_eq_true_iff] at hBad
        exact hFailHere fun h => by
          apply hBad; apply BitVec.eq_of_toNat_eq; rw [vkax_bv64_ofNat_toNat hnl64, hCurLpEq]
          exact h.2,
      fun hSumLp => ?_⟩
    dsimp only [Arg.val] at hSumLp; rw [decide_eq_false_iff_not, Classical.not_not] at hSumLp
    have hSumFaceLoops : vkPolySumFaceLoops sh.faces = sh.hdr.nLoops := by
      have := congrArg BitVec.toNat hSumLp; rw [vkax_bv64_ofNat_toNat hnl64, hCurLpEq] at this
      exact this
    exact hk ml4 hAllFc hSumFaceLoops hml4

/-! ## 3. Functions `18a..18`: Topology, Epilogue, Verts/Surfs, & Main Shell Promoter -/

/-- 18a. `brep_vkax_promote_shell_topo`: validate & emit `out_bufs->loops` and `out_bufs->faces`. -/
public theorem vkax_promote_shell_topo_wp (Γ : Env) :
    ∀ xs m Q X, vkaxPromoteShellTopoSpec xs m Q X →
      Func.wp Γ brep_vkax_promote_shell_topo.body xs m Q X := by
  dsimp only [brep_vkax_promote_shell_topo, vkaxPromoteShellTopoSpec]
  rintro ⟨hdrPtr, bufsPtr, outBPtr, ⟨⟩⟩ m Q X
    ⟨sh, inPtr, scrPtr, scrCap, outP, outC, R, hnsuPos, hnsuMax, hnfPos, hnfMax, hnlPos, hnlMax,
     hnheGe2, hnheMax, hoLOk, hoFOk, hHeNextLt, hNextInj, hMem, hR, hPost⟩
  let topoOk : Prop :=
    (∀ (l : Nat) (hl : l < sh.loops.length),
      let lp := sh.loops[l]'hl
      lp.faceId < sh.hdr.nFaces ∧ 2 ≤ lp.nHes ∧
      lp.firstHe = (sh.loops.take l).foldl (fun a x => a + x.nHes) 0 ∧
      lp.firstHe + lp.nHes ≤ sh.hdr.nHes ∧ lp.isHole ≤ 1 ∧
      (∀ k, k < lp.nHes →
        let cur := vkPolyHeWalk sh.hes lp.firstHe k
        lp.firstHe ≤ cur ∧ cur < lp.firstHe + lp.nHes ∧
        (0 < k → cur ≠ lp.firstHe) ∧ (sh.hes.getD cur default).loopId = l) ∧
      vkPolyHeWalk sh.hes lp.firstHe lp.nHes = lp.firstHe) ∧
    vkPolySumLoopHes sh.loops = sh.hdr.nHes ∧
    (∀ (f : Nat) (hf : f < sh.faces.length),
      let fc := sh.faces[f]'hf
      fc.surfId < sh.hdr.nSurfs ∧ 1 ≤ fc.nLoops ∧
      fc.firstLoop = (sh.faces.take f).foldl (fun a x => a + x.nLoops) 0 ∧
      fc.firstLoop + fc.nLoops ≤ sh.hdr.nLoops ∧
      (sh.loops.getD fc.firstLoop default).isHole = 0 ∧
      (∀ k, k < fc.nLoops → (sh.loops.getD (fc.firstLoop + k) default).faceId = f ∧
        (1 ≤ k → (sh.loops.getD (fc.firstLoop + k) default).isHole = 1))) ∧
    vkPolySumFaceLoops sh.faces = sh.hdr.nLoops
  have hHold : VkaxHoldPost (∀ rc m', (rc = 1#64 ↔ topoOk) →
      (rc = 1#64 → let outSh := vkaxPromotePolyShell sh
        ((VkaxArrayAt 16 VkaxStepLoopAt outP.loops outSh.loops ⋆
          VkaxSlotArray 16 VkaxStepLoopSlot
            (outP.loops + BitVec.ofNat 64 (16 * outSh.loops.length))
            (outC.loopsCap - outSh.loops.length) ⋆
          VkaxArrayAt 64 VkaxFaceAt outP.faces outSh.faces ⋆
          VkaxArraySlots 8 (outP.faces + BitVec.ofNat 64 (64 * outSh.faces.length))
            (outC.facesCap - outSh.faces.length)) ⋆ R) m') →
      (rc ≠ 1#64 → ((VkaxSlotArray 16 VkaxStepLoopSlot outP.loops outC.loopsCap ⋆
          VkaxArraySlots 8 outP.faces outC.facesCap) ⋆ R) m') → Q (rc, ()) m') := ⟨hPost⟩
  obtain ⟨mW0, mR0, hu0, hdj0, hW0, hR0⟩ := sep_iff.mp hMem
  have hMem0 : (VkaxSlotArray 16 VkaxStepLoopSlot outP.loops outC.loopsCap ⋆
      VkaxArraySlots 8 outP.faces outC.facesCap ⋆ Eq mR0) m := by
    have h1 := sep_iff.mpr ⟨mW0, mR0, hu0, hdj0, hW0, rfl⟩; fperm h1
  rcases hR mR0 hR0 with ⟨lHdrEq, lBufsEq, hInRo0, hOutBRo0⟩
  rcases hInRo0 with ⟨hdrPtr', bufsPtr', vP, sP, fP, lP, hP, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, hnfLen, hnlLen, hnheLen, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, lHdr', lBufs', _, _,
    _, lhNSu, lhNF, lhNL, lhNHe, _, _, _, _, _, _, _, lbF, _, lbL, _, lbHe, _,
    _, _, hFArr, hLArr, hHeArr⟩
  rw [lHdrEq] at lHdr'; cases lHdr'; rw [lBufsEq] at lBufs'; cases lBufs'
  rcases hOutBRo0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, loL, _, loF, _⟩
  unfold Func.wp brep_vkax_promote_shell_topo_body
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (hdrPtr + 8 : BitVec 64) = hdrPtr + 8#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hMem0) lhNSu)
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (hdrPtr + 16 : BitVec 64) = hdrPtr + 16#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hMem0) lhNF)
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (hdrPtr + 24 : BitVec 64) = hdrPtr + 24#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hMem0) lhNL)
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (hdrPtr + 32 : BitVec 64) = hdrPtr + 32#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hMem0) lhNHe)
  have hNextInj' : ∀ a b, a < sh.hdr.nHes → b < sh.hdr.nHes →
      (sh.hes.getD a default).next = (sh.hes.getD b default).next → a = b :=
    fun a b ha hb hEq => hNextInj a b (hnheLen ▸ ha) (hnheLen ▸ hb) hEq
  refine vkax_promote_shell_loops_wp hnfMax hnlLen hnlMax hnheLen hnheMax hoLOk lbL lbHe loL
    hLArr hHeArr hHeNextLt hNextInj' (by fperm hMem0)
    (fun mF hNot hmF => by
      have hSlots : ((VkaxSlotArray 16 VkaxStepLoopSlot outP.loops outC.loopsCap ⋆
          VkaxArraySlots 8 outP.faces outC.facesCap) ⋆ Eq mR0) mF := by fperm hmF
      exact hHold.val 6#64 mF ⟨fun h => absurd h (by decide), fun hO => False.elim (hNot
        ⟨fun l hl => by
          have hL := hO.1 l hl
          exact ⟨hL.1, hL.2.1, hL.2.2.1, by have := hL.2.2.2.1; omega,
            by have := hL.2.2.2.1; omega, hL.2.2.2.2.1,
            fun k hk => ⟨(hL.2.2.2.2.2.1 k hk).1, (hL.2.2.2.2.2.1 k hk).2.1,
              (hL.2.2.2.2.2.1 k hk).2.2.1, by
                have hcLt : vkPolyHeWalk sh.hes (sh.loops[l]'hl).firstHe k < sh.hes.length := by
                  have := (hL.2.2.2.2.2.1 k hk).2.1; have := hL.2.2.2.1; omega
                rw [vkax_getD_eq_s _ _ hcLt]; exact hHeNextLt _ hcLt⟩,
            hL.2.2.2.2.2.2,
            vkax_cycle_covers_slice hL.2.2.2.1 hNextInj'
              (fun k hk => ⟨(hL.2.2.2.2.2.1 k hk).1, (hL.2.2.2.2.2.1 k hk).2.1⟩)
              (fun k hk0 hk => (hL.2.2.2.2.2.1 k hk).2.2.1 hk0)
              (fun k hk => (hL.2.2.2.2.2.1 k hk).2.2.2)⟩, hO.2.1⟩)⟩
        (fun h => absurd h (by decide)) (fun _ => vkax_eq_to_frame hR0 hSlots))
    fun ml3 hAllLp hSumLoopHes hml3 => ?_
  refine vkax_promote_shell_faces_wp hnsuMax hnfLen hnfMax hnlLen hnlMax hoFOk lbF lbL loF
    hFArr hLArr (by fperm hml3)
    (fun mF hNot hmF => by
      have hRest := vkax_array_restore_slot (k := sh.loops.length) (cap := outC.loopsCap)
        (fun _ _ _ hx => vkax_stepLoopAt_to_slot hx)
        (xs := sh.loops.map fun lp =>
          ({ heStart := lp.firstHe, heCnt := lp.nHes, isOuter := 1 - lp.isHole,
             faceId := lp.faceId } : VkabStepLoopModel))
        (by simp) (by omega) (by fperm hmF)
      exact hHold.val 6#64 mF ⟨fun h => absurd h (by decide), fun hO => False.elim (hNot
        ⟨fun f hf => by
          have hF := hO.2.2.1 f hf
          exact ⟨hF.1, hF.2.1, hF.2.2.1, by have := hF.2.2.2.1; omega,
            by have := hF.2.2.2.1; omega, (hFArr f hf).2.2.2.1,
            hF.2.2.2.2.1, fun k hk => (hF.2.2.2.2.2 k hk).1,
            fun k hk1 hk2 => (hF.2.2.2.2.2 k hk2).2 hk1⟩, hO.2.2.2⟩)⟩
        (fun h => absurd h (by decide)) (fun _ => vkax_eq_to_frame hR0 (by fperm hRest)))
    fun ml4 hAllFc hSumFaceLoops hml4 => ?_
  have hTopoOk : topoOk :=
    ⟨fun l hl => by
       have hL := hAllLp l hl
       exact ⟨hL.1, hL.2.1, hL.2.2.1, by have := hL.2.2.2.1; have := hL.2.2.2.2.1; omega,
         hL.2.2.2.2.2.1,
         fun k hk =>
           let hW := hL.2.2.2.2.2.2.1 k hk
           ⟨hW.1, hW.2.1, hW.2.2.1, by
             have hEq : vkPolyHeWalk sh.hes (sh.loops[l]'hl).firstHe k =
                 (sh.loops[l]'hl).firstHe +
                   (vkPolyHeWalk sh.hes (sh.loops[l]'hl).firstHe k - (sh.loops[l]'hl).firstHe) := by
               have := hW.1; omega
             rw [hEq]; exact hL.2.2.2.2.2.2.2.2 _ (by have := hW.1; have := hW.2.1; omega)⟩,
         hL.2.2.2.2.2.2.2.1⟩,
     hSumLoopHes,
     fun f hf => by
       have hF := hAllFc f hf
       exact ⟨hF.1, hF.2.1, hF.2.2.1, by have := hF.2.2.2.1; have := hF.2.2.2.2.1; omega,
         hF.2.2.2.2.2.2.1,
         fun k hk => ⟨hF.2.2.2.2.2.2.2.1 k hk, fun hk1 => hF.2.2.2.2.2.2.2.2 k hk1 hk⟩⟩,
     hSumFaceLoops⟩
  have hFin : ((VkaxArrayAt 16 VkaxStepLoopAt outP.loops (vkaxPromotePolyShell sh).loops ⋆
      VkaxSlotArray 16 VkaxStepLoopSlot
        (outP.loops + BitVec.ofNat 64 (16 * (vkaxPromotePolyShell sh).loops.length))
        (outC.loopsCap - (vkaxPromotePolyShell sh).loops.length) ⋆
      VkaxArrayAt 64 VkaxFaceAt outP.faces (vkaxPromotePolyShell sh).faces ⋆
      VkaxArraySlots 8 (outP.faces + BitVec.ofNat 64 (64 * (vkaxPromotePolyShell sh).faces.length))
        (outC.facesCap - (vkaxPromotePolyShell sh).faces.length)) ⋆ Eq mR0) ml4 := by
    dsimp only [vkaxPromotePolyShell]; simp only [List.length_map, List.length_range]
    rw [← hnfLen] at hml4; fperm hml4
  exact hHold.val 1#64 ml4 ⟨fun _ => hTopoOk, fun _ => rfl⟩
    (fun _ => vkax_eq_to_frame hR0 hFin) (fun h => absurd rfl h)

/-- 18b. `brep_vkax_promote_shell_epilogue`: write `shells[0]`, `solids[0]`, and `out_hdr`. -/
public theorem vkax_promote_shell_epilogue_wp (Γ : Env) :
    ∀ xs m Q X, vkaxPromoteShellEpilogueSpec xs m Q X →
      Func.wp Γ brep_vkax_promote_shell_epilogue.body xs m Q X := by
  dsimp only [brep_vkax_promote_shell_epilogue, vkaxPromoteShellEpilogueSpec]
  rintro ⟨hdrPtr, outBPtr, outHPtr, ⟨⟩⟩ m Q X
    ⟨sh, inPtr, scrPtr, scrCap, outP, outC, R, hnvMax, hnsuMax, hnfMax, hnlMax, hnheMax,
     hSdLo, hSdHi, hShGe1, hSoGe1, hMem, hR, hQ⟩
  obtain ⟨mW0, mR0, hu0, hdj0, hW0, hR0⟩ := sep_iff.mp hMem
  have hMem0 : (VkaxSlotArray 32 VkaxStepShellSlot outP.shells outC.shellsCap ⋆
      VkaxSlotArray 16 VkaxStepLoopSlot outP.solids outC.solidsCap ⋆
      VkaxWord64Slots outHPtr 14 ⋆ Eq mR0) m := by
    have h1 := sep_iff.mpr ⟨mW0, mR0, hu0, hdj0, hW0, rfl⟩; fperm h1
  rcases hR mR0 hR0 with ⟨lHdrEq, hInRo0, hOutBRo0⟩
  rcases hInRo0 with ⟨hdrPtr', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, lHdr', _, _, _,
    lhNV, lhNSu, lhNF, lhNL, lhNHe, lhSd, _⟩
  rw [lHdrEq] at lHdr'; cases lHdr'
  rcases hOutBRo0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, loSh, _, loSo, _⟩
  have hnv64 : sh.hdr.nVerts < 2 ^ 64 := by unfold vkabMaxCount at hnvMax; omega
  have hnsu64 : sh.hdr.nSurfs < 2 ^ 64 := by unfold vkabMaxCount at hnsuMax; omega
  have hnf32 : sh.hdr.nFaces < 2 ^ 32 := by unfold vkabMaxCount at hnfMax; omega
  have hnl64 : sh.hdr.nLoops < 2 ^ 64 := by unfold vkabMaxCount at hnlMax; omega
  have hnhe64 : sh.hdr.nHes < 2 ^ 64 := by unfold vkabMaxCount at hnheMax; omega
  have hsd64 : sh.hdr.scaleDen.toNat < 2 ^ 64 := by unfold vkabMaxScaleMul at hSdHi; omega
  have hSdNat : BitVec.ofInt 64 sh.hdr.scaleDen = BitVec.ofNat 64 sh.hdr.scaleDen.toNat := by
    rw [← vkax_bv64_ofInt_ofNat]; exact congrArg (BitVec.ofInt 64) (by omega)
  rw [hSdNat] at lhSd
  have hShSplit : VkaxSlotArray 32 VkaxStepShellSlot outP.shells outC.shellsCap =
      (VkaxStepShellSlot outP.shells ⋆
       VkaxSlotArray 32 VkaxStepShellSlot (outP.shells + 32#64) (outC.shellsCap - 1)) := by
    have h := vkax_slotArray_cons_at 32 VkaxStepShellSlot outP.shells (cap := outC.shellsCap)
      (k := 0) (by omega)
    simp only [Nat.mul_zero, Nat.sub_zero, Nat.zero_add,
      show outP.shells + BitVec.ofNat 64 0 = outP.shells by simp] at h
    exact h
  have hSoSplit : VkaxSlotArray 16 VkaxStepLoopSlot outP.solids outC.solidsCap =
      (VkaxStepLoopSlot outP.solids ⋆
       VkaxSlotArray 16 VkaxStepLoopSlot (outP.solids + 16#64) (outC.solidsCap - 1)) := by
    have h := vkax_slotArray_cons_at 16 VkaxStepLoopSlot outP.solids (cap := outC.solidsCap)
      (k := 0) (by omega)
    simp only [Nat.mul_zero, Nat.sub_zero, Nat.zero_add,
      show outP.solids + BitVec.ofNat 64 0 = outP.solids by simp] at h
    exact h
  rw [hShSplit, hSoSplit] at hMem0
  unfold Func.wp brep_vkax_promote_shell_epilogue_body
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hMem0) lhNV)
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (hdrPtr + 8 : BitVec 64) = hdrPtr + 8#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hMem0) lhNSu)
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (hdrPtr + 16 : BitVec 64) = hdrPtr + 16#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hMem0) lhNF)
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (hdrPtr + 24 : BitVec 64) = hdrPtr + 24#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hMem0) lhNL)
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (hdrPtr + 32 : BitVec 64) = hdrPtr + 32#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hMem0) lhNHe)
  apply vkax_wp_shr64_s; dsimp only [Arg.val]
  have hNeBv : BitVec.ofNat 64 sh.hdr.nHes >>> ((1 : BitVec 64).toNat % 64) =
      BitVec.ofNat 64 (sh.hdr.nHes / 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, vkax_bv64_ofNat_toNat hnhe64,
        show (1 : BitVec 64).toNat % 64 = 1 from rfl,
        Nat.shiftRight_eq_div_pow, Nat.pow_one, vkax_bv64_ofNat_toNat (by omega)]
  rw [hNeBv]
  refine vkax_wp_store_promote_epilogue hnv64 hnsu64 (by omega) hnhe64 hnl64 hnf32 hsd64
    (by fperm hMem0) loSh loSo lhSd fun mh14 hmh14 => ?_
  have hOut : ((VkaxArrayAt 32 VkaxStepShellAt outP.shells (vkaxPromotePolyShell sh).shells ⋆
      VkaxSlotArray 32 VkaxStepShellSlot (outP.shells + 32#64) (outC.shellsCap - 1) ⋆
      VkaxArrayAt 16 VkaxStepSolidAt outP.solids (vkaxPromotePolyShell sh).solids ⋆
      VkaxSlotArray 16 VkaxStepLoopSlot (outP.solids + 16#64) (outC.solidsCap - 1) ⋆
      VkaxShellHdrAt outHPtr (vkaxPromotePolyShell sh).hdr) ⋆ Eq mR0) mh14 := by
    dsimp only [vkaxPromotePolyShell]; simp only [VkaxArrayAt, sep_emp]; fperm hmh14
  exact hQ mh14 (vkax_eq_to_frame hR0 hOut)

/-- 18c. `brep_vkax_promote_shell_vs`: promote poly vertices & planar surfaces. -/
public theorem vkax_promote_shell_vs_wp (Γ : Env)
    (hFrame : Γ.Has "brep_vkax_build_plane_frame" vkaxBuildPlaneFrameSpec)
    (hAxis : Γ.Has "brep_vkax_find_orig_axis" vkaxFindOrigAxisSpec) :
    ∀ xs m Q X, vkaxPromoteShellVsSpec xs m Q X →
      Func.wp Γ brep_vkax_promote_shell_vs.body xs m Q X := by
  dsimp only [brep_vkax_promote_shell_vs, vkaxPromoteShellVsSpec]
  rintro ⟨hdrPtr, bufsPtr, outBPtr, ⟨⟩⟩ m Q X
    ⟨sh, inPtr, scrPtr, scrCap, outP, outC, R, hnvPos, hnvMax, hnsuPos, hnsuMax,
     hSdLo, hSdHi, hoVOk, hoSuOk, hMem, hR, hPost⟩
  let vsOk : Prop :=
    (∀ v ∈ sh.verts, v.w = 1 ∧ vkabInCoord v.x ∧ vkabInCoord v.y ∧ vkabInCoord v.z) ∧
    (∀ sf ∈ sh.surfs, sf.kind = vkPolySurfPlane ∧ (sf.orient = 1 ∨ sf.orient = -1) ∧
      VkaxPlanePromotable sh.verts sf.toPlane3D)
  have hHold : VkaxHoldPost (∀ rc m', (rc = 1#64 ↔ vsOk) →
      (rc = 1#64 → let outSh := vkaxPromotePolyShell sh
        ((VkaxArrayAt 32 VkaxStepVertAt outP.verts outSh.verts ⋆
          VkaxArraySlots 4 (outP.verts + BitVec.ofNat 64 (32 * outSh.verts.length))
            (outC.vertsCap - outSh.verts.length) ⋆
          VkaxArrayAt 128 VkaxSurfAt outP.surfs outSh.surfs ⋆
          VkaxSurfSlots (outP.surfs + BitVec.ofNat 64 (128 * outSh.surfs.length))
            (outC.surfsCap - outSh.surfs.length)) ⋆ R) m') →
      (rc ≠ 1#64 → ((VkaxArraySlots 4 outP.verts outC.vertsCap ⋆
          VkaxSurfSlots outP.surfs outC.surfsCap) ⋆ R) m') → Q (rc, ()) m') := ⟨hPost⟩
  obtain ⟨mW0, mR0, hu0, hdj0, hW0, hR0⟩ := sep_iff.mp hMem
  have hMem0 : (VkaxArraySlots 4 outP.verts outC.vertsCap ⋆
      VkaxSurfSlots outP.surfs outC.surfsCap ⋆ Eq mR0) m := by
    have h1 := sep_iff.mpr ⟨mW0, mR0, hu0, hdj0, hW0, rfl⟩; fperm h1
  rcases hR mR0 hR0 with ⟨lHdrEq, lBufsEq, hInRo0, hOutBRo0⟩
  rcases hInRo0 with ⟨hdrPtr', bufsPtr', vP, sP, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, hnvLen, hnsuLen, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, lHdr', lBufs', _, _,
    lhNV, lhNSu, _, _, _, lhSd, _, _, lbV, _, lbSu, _, _, _, _, _, _, _,
    hVArr, hSuArr, _⟩
  rw [lHdrEq] at lHdr'; cases lHdr'; rw [lBufsEq] at lBufs'; cases lBufs'
  rcases hOutBRo0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    loV, _, loSu, _⟩
  have hnsu64 : sh.hdr.nSurfs < 2 ^ 64 := by unfold vkabMaxCount at hnsuMax; omega
  let fV : Nat → VkabStepVertModel := fun i =>
    let v := sh.verts.getD i default
    { geomVertId := i, pt := { xS := v.x * sh.hdr.scaleDen, yS := v.y * sh.hdr.scaleDen,
                               zS := v.z * sh.hdr.scaleDen } }
  let fSu : Nat → VkabSurfModel := fun i =>
    let sf := sh.surfs.getD i default
    let pl := sf.toPlane3D
    let (ox, oy, oz) := (vkaxFindPlaneOrig? sh.verts pl.a pl.b pl.c pl.d).getD (0, 0, 0)
    vkaxBuildPlaneFrame pl.a pl.b pl.c i ox oy oz
  unfold Func.wp brep_vkax_promote_shell_vs_body
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hMem0) lhNV)
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (hdrPtr + 8 : BitVec 64) = hdrPtr + 8#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hMem0) lhNSu)
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (hdrPtr + 40 : BitVec 64) = hdrPtr + 40#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hMem0) lhSd)
  refine vkax_promote_shell_verts_loop_wp hnvLen hnvMax hoVOk hSdLo hSdHi lbV loV hVArr
    (by fperm hMem0)
    (fun i hi mF hN hmF => hHold.val 3#64 mF
      ⟨fun h => absurd h (by decide),
       fun hO => False.elim (hN (hO.1 (sh.verts[i]'hi) (List.getElem_mem hi)))⟩
      (fun h => absurd h (by decide)) (fun _ => vkax_eq_to_frame hR0 (by fperm hmF)))
    fun ml1 hAllV hml1 => ?_
  floop_inv
    (inv := fun (i, ()) ml => i.toNat ≤ sh.surfs.length ∧
      (∀ (j : Nat) (hj : j < sh.surfs.length), j < i.toNat →
        let sf := sh.surfs[j]'hj
        sf.kind = vkPolySurfPlane ∧ (sf.orient = 1 ∨ sf.orient = -1) ∧
        VkaxPlanePromotable sh.verts sf.toPlane3D) ∧
      (VkaxArrayAt 32 VkaxStepVertAt outP.verts ((List.range sh.verts.length).map fV) ⋆
       VkaxArraySlots 4 (outP.verts + BitVec.ofNat 64 (32 * sh.verts.length))
         (outC.vertsCap - sh.verts.length) ⋆
       VkaxArrayAt 128 VkaxSurfAt outP.surfs ((List.range i.toNat).map fSu) ⋆
       VkaxSurfSlots (outP.surfs + BitVec.ofNat 64 (128 * i.toNat)) (outC.surfsCap - i.toNat) ⋆
       Eq mR0) ml)
    (μ := fun (i, ()) => sh.surfs.length - i.toNat)
  · fjump
    have h0n : (0 : BitVec 64).toNat = 0 := rfl
    refine ⟨by rw [h0n]; exact Nat.zero_le _, fun _ _ hj => by rw [h0n] at hj; omega, ?_⟩
    rw [h0n]; simp only [List.range_zero, List.map_nil, VkaxArrayAt, Nat.mul_zero, Nat.sub_zero]
    rw [show outP.surfs + BitVec.ofNat 64 0 = outP.surfs by simp]; fperm hml1
  rename_i ml2 hIH2 hi2Le hSuPrev hml2
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat hnsu64, wp_jnz]
  refine ⟨fun hLt2 => ?_, fun hGe2 => ?_⟩
  · dsimp only [Arg.val] at hLt2; rw [decide_eq_true_iff] at hLt2
    have hiLt : i.toNat < sh.surfs.length := hnsuLen ▸ hLt2
    have hiCap : i.toNat < outC.surfsCap := by omega
    refine vkax_promote_shell_surf_step_wp hFrame hAxis hiLt hiCap hnvLen hnvMax hnsuLen hnsuMax
      hAllV lbV lbSu loSu hVArr (hSuArr i.toNat hiLt) (by fperm hml2)
      (fun rc mF hNe hNot hmF => by
        have h1 := vkax_array_restore_surf (k := i.toNat) (cap := outC.surfsCap)
          (xs := (List.range i.toNat).map fSu) (by simp) (by omega) (by fperm hmF)
        have h2 := vkax_array_restore_words (k := sh.verts.length) (cap := outC.vertsCap)
          (fun _ _ _ => vkax_stepVertAt_to_slots) (xs := (List.range sh.verts.length).map fV)
          (by simp) (by omega) (by fperm h1)
        exact hHold.val rc mF
          ⟨fun h => absurd h hNe, fun hO => False.elim (hNot (hO.2 (sh.surfs[i.toNat]'hiLt)
            (List.getElem_mem hiLt)))⟩
          (fun h => absurd h hNe) (fun _ => vkax_eq_to_frame hR0 (by fperm h2)))
      fun mDone hSuI hmDone => ?_
    have hfSuI : fSu i.toNat =
        let sf := sh.surfs[i.toNat]'hiLt; let pl := sf.toPlane3D
        let pO := (vkaxFindPlaneOrig? sh.verts pl.a pl.b pl.c pl.d).getD (0, 0, 0)
        vkaxBuildPlaneFrame pl.a pl.b pl.c i.toNat pO.1 pO.2.1 pO.2.2 := by
      dsimp only [fSu]; rw [vkax_getD_eq_s _ _ hiLt]
    dsimp only at hmDone hfSuI; rw [← hfSuI] at hmDone
    apply vkax_wp_add64; dsimp only [Arg.val]
    have hi1 : (i + 1 : BitVec 64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by unfold vkabMaxCount at hnsuMax; omega)]
    rw [wp_jump]; apply hIH2 (i + 1, ()) mDone (by rw [hi1]; omega)
    refine ⟨by rw [hi1]; omega, fun j hj hjl => ?_, ?_⟩
    · rw [hi1] at hjl; by_cases hje : j < i.toNat
      · exact hSuPrev j hj hje
      · have hjEq : j = i.toNat := by omega
        simp only [hjEq]; exact hSuI
    · rw [hi1, List.range_succ, List.map_append, List.map_singleton,
          vkax_arrayAt_append 128 VkaxSurfAt outP.surfs]
      simp only [List.length_map, List.length_range]; fperm hmDone
  · dsimp only [Arg.val] at hGe2; rw [decide_eq_false_iff_not] at hGe2
    have hiEq : i.toNat = sh.surfs.length := by omega
    rw [hiEq] at hml2
    have hVsOk : vsOk :=
      ⟨hAllV,
       fun sf hsf => by
         obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsf; exact hSuPrev j hj (hiEq ▸ hj)⟩
    have hFin : ((VkaxArrayAt 32 VkaxStepVertAt outP.verts (vkaxPromotePolyShell sh).verts ⋆
        VkaxArraySlots 4
          (outP.verts + BitVec.ofNat 64 (32 * (vkaxPromotePolyShell sh).verts.length))
          (outC.vertsCap - (vkaxPromotePolyShell sh).verts.length) ⋆
        VkaxArrayAt 128 VkaxSurfAt outP.surfs (vkaxPromotePolyShell sh).surfs ⋆
        VkaxSurfSlots (outP.surfs + BitVec.ofNat 64 (128 * (vkaxPromotePolyShell sh).surfs.length))
          (outC.surfsCap - (vkaxPromotePolyShell sh).surfs.length)) ⋆ Eq mR0) ml2 := by
      dsimp only [vkaxPromotePolyShell, fV, fSu] at hml2 ⊢
      simp only [List.length_map, List.length_range]
      rw [← hnvLen, ← hnsuLen] at hml2; fperm hml2
    exact hHold.val 1#64 ml2 ⟨fun _ => hVsOk, fun _ => rfl⟩
      (fun _ => vkax_eq_to_frame hR0 hFin) (fun h => absurd rfl h)

/-- **[EXPORT 6]** `brep_vkax_promote_poly_shell` total-correctness FrameCalc V2.10 WP proof. -/
public theorem vkax_promote_poly_shell_wp (Γ : Env)
    (hVs : Γ.Has "brep_vkax_promote_shell_vs" vkaxPromoteShellVsSpec)
    (hEdges : Γ.Has "brep_vkax_promote_poly_edges" vkaxPromotePolyEdgesSpec)
    (hTopo : Γ.Has "brep_vkax_promote_shell_topo" vkaxPromoteShellTopoSpec)
    (hEpi : Γ.Has "brep_vkax_promote_shell_epilogue" vkaxPromoteShellEpilogueSpec) :
    ∀ xs m Q X, vkaxPromotePolyShellSpec xs m Q X →
      Func.wp Γ brep_vkax_promote_poly_shell.body xs m Q X := by
  dsimp only [brep_vkax_promote_poly_shell]
  intro ⟨inPtr, outBPtr, outHPtr, ⟨⟩⟩ m Q X hPre
  unfold Func.wp brep_vkax_promote_poly_shell_body
  dsimp only [vkaxPromotePolyShellSpec] at hPre
  rcases hPre with ⟨hNull, hQ3⟩ | ⟨sh, scrPtr, scrCap, outP, outC, R, hInNe, hOBNe, hOHNe,
      hMem, hR, hPost⟩
  · have hHold : VkaxHoldPost (Q (3#64, ()) m) := ⟨hQ3⟩
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun _ => hHold.val, fun hInNe => ?_⟩
    dsimp only [Arg.val] at hInNe; rw [decide_eq_false_iff_not] at hInNe
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun _ => hHold.val, fun hOBNe => ?_⟩
    dsimp only [Arg.val] at hOBNe; rw [decide_eq_false_iff_not] at hOBNe
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun _ => hHold.val, fun hOHNe => ?_⟩
    dsimp only [Arg.val] at hOHNe; rw [decide_eq_false_iff_not] at hOHNe
    rcases hNull with rfl | rfl | rfl <;> contradiction
  · have hHold : VkaxHoldPost (∀ rc m',
        (rc = 1#64 ↔ VkaxPromoteShellOk sh scrCap outC) →
        (rc = 1#64 → let outSh := vkaxPromotePolyShell sh
          ((VkaxWord64Slots scrPtr scrCap ⋆ VkaxShellGeomWritten outP outSh outC ⋆
            VkaxShellTopoWritten outP outSh outC ⋆ VkaxShellHdrAt outHPtr outSh.hdr) ⋆ R) m') →
        (rc ≠ 1#64 → ((VkaxWord64Slots scrPtr scrCap ⋆ VkaxShellGeomSlots outP outC ⋆
            VkaxShellTopoSlots outP outC ⋆ VkaxWord64Slots outHPtr 14) ⋆ R) m') →
        Q (rc, ()) m') := ⟨hPost⟩
    obtain ⟨mW0, mR0, hu0, hdj0, hW0, hR0⟩ := sep_iff.mp hMem
    have hMem0 : (VkaxWord64Slots scrPtr scrCap ⋆ VkaxShellGeomSlots outP outC ⋆
        VkaxShellTopoSlots outP outC ⋆ VkaxWord64Slots outHPtr 14 ⋆ Eq mR0) m := by
      have hm0 : ((VkaxWord64Slots scrPtr scrCap ⋆ VkaxShellGeomSlots outP outC ⋆
          VkaxShellTopoSlots outP outC ⋆ VkaxWord64Slots outHPtr 14) ⋆ Eq mR0) m :=
        sep_iff.mpr ⟨mW0, mR0, hu0, hdj0, hW0, rfl⟩
      fperm hm0
    rcases hR mR0 hR0 with ⟨hInRo0, hOutBRo0⟩
    rcases hInRo0 with ⟨hdrPtr, bufsPtr, vP, sP, fP, lP, hP, vCap, sCap, fCap, lCap, hCap,
      hHdrNe, hBufsNe, hScrNe, hvPNe, hsPNe, hfPNe, hlPNe, hhPNe,
      hnvLen, hnsuLen, hnfLen, hnlLen, hnheLen,
      hnvCap, hnsuCap, hnfCap, hnlCap, hnheCap,
      hvC56, hsC56, hfC56, hlC56, hhC56, hScrC56, hSd64, hNsh64, hFl64,
      lHdr, lBufs, lScr, lScrC,
      lhNV, lhNSu, lhNF, lhNL, lhNHe, lhSd, lhNSh, lhFl,
      lbV, lbVC, lbSu, lbSuC, lbF, lbFC, lbL, lbLC, lbHe, lbHeC,
      hVArr, hSuArr, hFArr, hLArr, hHeArr⟩
    rcases hOutBRo0 with ⟨hoVNe, hoSuNe, hoENe, hoHeNe, hoLNe, hoFNe, hoShNe, hoSoNe,
      hoVC56, hoSuC56, hoCpC56, hoKC56, hoPpC56, hoPcC56, hoEC56, hoHeC56, hoLC56, hoFC56,
      hoShC56, hoSoC56, _,
      loV, loVC, loSu, loSuC, loCp, loCpC, loK, loKC, loPp, loPpC, loPc, loPcC,
      loE, loEC, loHe, loHeC, loL, loLC, loF, loFC, loSh, loShC, loSo, loSoC⟩
    have hFail : ∀ (rc : BitVec 64), rc ≠ 1#64 → ¬ VkaxPromoteShellOk sh scrCap outC →
        Q (rc, ()) m :=
      fun rc hNe hNot => hHold.val rc m ⟨fun h => absurd h hNe, fun h => absurd h hNot⟩
        (fun h => absurd h hNe) (fun _ => hMem)
    have hNz : ∀ {a : BitVec 64} {eF : Expr Val Cont [i64]}, a ≠ 0#64 → wp Γ Q X eF m →
        wp Γ Q X (Expr.let_ (vkaxCmp CmpOp.eq (Arg.var a) (Arg.imm 0)) fun c =>
          Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 3, ())) eF) m := by
      intro a eF hne hk
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
      exact ⟨fun h => by
        dsimp only [Arg.val] at h; rw [decide_eq_true_iff] at h; exact absurd h hne, fun _ => hk⟩
    apply hNz hInNe; apply hNz hOBNe; apply hNz hOHNe
    apply vkax_wp_load64 (vkax_load_from_eq hMem0 lHdr); apply hNz hHdrNe
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (inPtr + 8 : BitVec 64) = inPtr + 8#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq hMem0 lBufs); apply hNz hBufsNe
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (inPtr + 16 : BitVec 64) = inPtr + 16#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq hMem0 lScr); apply hNz hScrNe
    apply vkax_wp_load64 (vkax_load_from_eq hMem0 lHdr)
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (inPtr + 8 : BitVec 64) = inPtr + 8#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq hMem0 lBufs)
    apply vkax_wp_load64 (vkax_load_from_eq hMem0 lhNV)
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (hdrPtr + 8 : BitVec 64) = hdrPtr + 8#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq hMem0 lhNSu)
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (hdrPtr + 16 : BitVec 64) = hdrPtr + 16#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq hMem0 lhNF)
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (hdrPtr + 24 : BitVec 64) = hdrPtr + 24#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq hMem0 lhNL)
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (hdrPtr + 32 : BitVec 64) = hdrPtr + 32#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq hMem0 lhNHe)
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (hdrPtr + 40 : BitVec 64) = hdrPtr + 40#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq hMem0 lhSd)
    have hnv64 : sh.hdr.nVerts < 2 ^ 64 := by omega
    have hnsu64 : sh.hdr.nSurfs < 2 ^ 64 := by omega
    have hnf64 : sh.hdr.nFaces < 2 ^ 64 := by omega
    have hnl64 : sh.hdr.nLoops < 2 ^ 64 := by omega
    have hnhe64 : sh.hdr.nHes < 2 ^ 64 := by omega
    refine vkax_promote_shell_hdr_checks_wp hMem0 hnv64 hnsu64 hnf64 hnl64 hnhe64 hSd64 hNsh64
      hFl64 lhNSh lhFl (fun hN => hFail 3#64 (by decide) fun hO => by
        rcases hO with ⟨⟨hW, hNs1, _, _⟩, h1, h2, h3, h4, h5, h6, _⟩
        exact hN ⟨hW.2.2.2.2.2.1, h1, hW.2.2.2.2.2.2.2.1, h2, hW.2.2.2.2.2.2.2.2.2.1, h3,
          hW.2.2.2.2.2.2.2.2.2.2.2.1, h4, hW.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h5, h6,
          hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hNs1, hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
      fun ⟨hnvPos, hnvMax, hnsuPos, hnsuMax, hnfPos, hnfMax, hnlPos, hnlMax,
           hnhePos, hnheMax, hnheEven, hSdLo, hSdHi, hNsh1, hFlLe⟩ => ?_
    apply vkax_wp_shr64_s; dsimp only [Arg.val]
    have hNeBv : BitVec.ofNat 64 sh.hdr.nHes >>> ((1 : BitVec 64).toNat % 64) =
        BitVec.ofNat 64 (sh.hdr.nHes / 2) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, vkax_bv64_ofNat_toNat hnhe64,
          show (1 : BitVec 64).toNat % 64 = 1 from rfl,
          Nat.shiftRight_eq_div_pow, Nat.pow_one, vkax_bv64_ofNat_toNat (by omega)]
    rw [hNeBv]
    refine vkax_promote_shell_ptr_cap_checks_wp hMem0 hnv64 hnsu64 hnf64 hnl64 hnhe64
      (by omega) (by omega) (by omega) (by omega) (by omega)
      hvC56 hsC56 hfC56 hlC56 hhC56 hScrC56 hvPNe hsPNe hfPNe hlPNe hhPNe
      hoVNe hoSuNe hoENe hoHeNe hoLNe hoFNe hoShNe hoSoNe
      hoVC56 hoSuC56 hoEC56 hoHeC56 hoLC56 hoFC56 hoShC56 hoSoC56
      lScrC lbV lbVC lbSu lbSuC lbF lbFC lbL lbLC lbHe lbHeC
      loV loVC loSu loSuC loE loEC loHe loHeC loL loLC loF loFC loSh loShC loSo loSoC
      (fun hN => hFail 5#64 (by decide) fun hO =>
        hN ⟨hO.2.2.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.2.2.1⟩)
      fun ⟨hScrOk, hoVOk, hoSuOk, hoEOk, hoHeOk, hoLOk, hoFOk, hShGe1, hSoGe1, hOutCapsOk⟩ => ?_
    have hSdHiM : sh.hdr.scaleDen ≤ (vkabMaxScaleMul : Int) := by
      unfold vkPolyCoordBound at hSdHi; unfold vkabMaxScaleMul; omega
    -- Call 1: brep_vkax_promote_shell_vs(sh, sb, out_bufs)
    unfold VkaxShellGeomSlots at hMem0
    apply wp_call_of_spec; apply hVs; dsimp only [vals, Arg.val, vkaxPromoteShellVsSpec]
    refine ⟨sh, inPtr, scrPtr, scrCap, outP, outC, _, hnvPos, hnvMax, hnsuPos, hnsuMax,
      hSdLo, hSdHiM, hoVOk, hoSuOk, by fperm hMem0, by intro mF hmF; exact
        ⟨vkax_load_from_eq (fperm% hmF) lHdr, vkax_load_from_eq (fperm% hmF) lBufs,
         vkax_frame_eq_promoteIn (fperm% hmF) (hR mR0 hR0).1,
         vkax_frame_eq_shellBufs (fperm% hmF) (hR mR0 hR0).2⟩,
      fun vrc ml2 hVrcIff hVrcOk hVrcBad => ?_⟩
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun hVNe => ?_, fun hVEq => ?_⟩
    · dsimp only [Arg.val] at hVNe; rw [decide_eq_true_iff] at hVNe
      have hmB := hVrcBad hVNe
      have hSlots : ((VkaxWord64Slots scrPtr scrCap ⋆ VkaxShellGeomSlots outP outC ⋆
          VkaxShellTopoSlots outP outC ⋆ VkaxWord64Slots outHPtr 14) ⋆ Eq mR0) ml2 := by
        unfold VkaxShellGeomSlots; fperm hmB
      exact hHold.val vrc ml2
        ⟨fun h => absurd h hVNe, fun hO => False.elim (hVNe (hVrcIff.mpr
          ⟨fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
            have hB := hO.2.2.2.2.2.2.2.2.2.2.1 _ hv
            exact ⟨(hO.1.2.2.1 j hj).1, hB.1, hB.2.1, hB.2.2⟩,
           fun sf hsf => by
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsf
            have hS := hO.2.2.2.2.2.2.2.2.2.2.2.1 _ hsf
            exact ⟨hS.1, (hO.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j hj).2.1, hS.2⟩⟩))⟩
        (fun h => absurd h hVNe) (fun _ => vkax_eq_to_frame hR0 hSlots)
    · dsimp only [Arg.val] at hVEq; rw [decide_eq_false_iff_not, Classical.not_not] at hVEq
      obtain ⟨hAllVMem, hAllSuMem⟩ := hVrcIff.mp hVEq
      have hAllV : ∀ (i : Nat) (hi : i < sh.verts.length),
          let v := sh.verts[i]'hi
          v.w = 1 ∧ vkabInCoord v.x ∧ vkabInCoord v.y ∧ vkabInCoord v.z :=
        fun i hi => hAllVMem _ (List.getElem_mem hi)
      have hAllSu : ∀ (j : Nat) (hj : j < sh.surfs.length),
          let sf := sh.surfs[j]'hj
          sf.kind = vkPolySurfPlane ∧ (sf.orient = 1 ∨ sf.orient = -1) ∧
          VkaxPlanePromotable sh.verts sf.toPlane3D :=
        fun j hj => hAllSuMem _ (List.getElem_mem hj)
      have hml2 := hVrcOk hVEq
      let outSh := vkaxPromotePolyShell sh
      have hVLenEq : outSh.verts.length = sh.verts.length := by
        dsimp only [outSh, vkaxPromotePolyShell]
        simp only [List.length_map, List.length_range, hnvLen]
      have hSuLenEq : outSh.surfs.length = sh.surfs.length := by
        dsimp only [outSh, vkaxPromotePolyShell]
        simp only [List.length_map, List.length_range, hnsuLen]
      have hml2' : (VkaxWord64Slots scrPtr scrCap ⋆
          VkaxArrayAt 32 VkaxStepVertAt outP.verts ((List.range sh.verts.length).map fun i =>
            let v := sh.verts.getD i default
            { geomVertId := i, pt := { xS := v.x * sh.hdr.scaleDen, yS := v.y * sh.hdr.scaleDen,
                                       zS := v.z * sh.hdr.scaleDen } }) ⋆
          VkaxArraySlots 4 (outP.verts + BitVec.ofNat 64 (32 * sh.verts.length))
            (outC.vertsCap - sh.verts.length) ⋆
          VkaxArrayAt 128 VkaxSurfAt outP.surfs ((List.range sh.surfs.length).map fun i =>
            let sf := sh.surfs.getD i default; let pl := sf.toPlane3D
            let (ox, oy, oz) := (vkaxFindPlaneOrig? sh.verts pl.a pl.b pl.c pl.d).getD (0, 0, 0)
            vkaxBuildPlaneFrame pl.a pl.b pl.c i ox oy oz) ⋆
          VkaxSurfSlots (outP.surfs + BitVec.ofNat 64 (128 * sh.surfs.length))
            (outC.surfsCap - sh.surfs.length) ⋆
          VkaxArraySlots 4 outP.ctrlPts outC.ctrlCap ⋆ VkaxArraySlots 2 outP.knots outC.knotsCap ⋆
          VkaxArraySlots 2 outP.pcurvePts outC.pcurvePtCap ⋆
          VkaxSlotArray 32 VkaxStepPcurveSlot outP.pcurves outC.pcurvesCap ⋆
          VkaxSlotArray 144 VkaxStepEdgeSlot outP.edges outC.edgesCap ⋆
          VkaxShellTopoSlots outP outC ⋆ VkaxWord64Slots outHPtr 14 ⋆ Eq mR0) ml2 := by
        dsimp only [vkaxPromotePolyShell] at hml2
        rw [← hnvLen, ← hnsuLen]; simp only [List.length_map, List.length_range] at hml2; fperm hml2
      -- Call 2: brep_vkax_promote_poly_edges
      refine vkax_promote_shell_edges_call_wp hEdges hnvLen hnsuLen hnlLen hnheLen hnvPos hnvMax
        hnlPos hnlMax hnhePos hnheMax hnheEven hSdLo hSdHi hScrOk hoVOk hoSuOk hoEOk hoHeOk
        hAllVMem (hR mR0 hR0).1 (hR mR0 hR0).2 (by fperm hml2')
        (fun erc mE hENe hNotE hSlots =>
          hHold.val erc mE ⟨fun h => absurd h hENe, fun hO => False.elim (hNotE fun h hh => by
            have hH := hO.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h hh
            have hD := hO.2.2.2.2.2.2.2.2.2.2.2.2.1 (sh.hes[h]'hh) (List.getElem_mem hh)
            exact ⟨hH.1, hH.2.1, hH.2.2.1, hH.2.2.2.1, hH.2.2.2.2.1, hH.2.2.2.2.2.1,
              hH.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.2.2.1,
              hH.2.2.2.2.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hH.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hD⟩)⟩
            (fun h => absurd h hENe) (fun _ => vkax_eq_to_frame hR0 hSlots))
        fun mE hEdgeOk hEdLen hHeLen hNextInj hmE => ?_
      -- Call 3: brep_vkax_promote_shell_topo(sh, sb, out_bufs)
      apply wp_call_of_spec; apply hTopo; dsimp only [vals, Arg.val, vkaxPromoteShellTopoSpec]
      refine ⟨sh, inPtr, scrPtr, scrCap, outP, outC, _, hnsuPos, hnsuMax, hnfPos, hnfMax,
        hnlPos, hnlMax, by omega, hnheMax, hoLOk, hoFOk,
        fun h hh => (hEdgeOk h hh).2.2.2.2.2.2.1,
        fun h1 h2 hh1 hh2 hEq => hNextInj h1 h2 (hnheLen.symm ▸ hh1) (hnheLen.symm ▸ hh2) hEq,
        by fperm hmE,
        by intro mF hmF; exact
          ⟨vkax_load_from_eq (fperm% hmF) lHdr, vkax_load_from_eq (fperm% hmF) lBufs,
           vkax_frame_eq_promoteIn (fperm% hmF) (hR mR0 hR0).1,
           vkax_frame_eq_shellBufs (fperm% hmF) (hR mR0 hR0).2⟩,
        fun trc ml4 hTrcIff hTrcOk hTrcBad => ?_⟩
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
      refine ⟨fun hTNe => ?_, fun hTEq => ?_⟩
      · dsimp only [Arg.val] at hTNe; rw [decide_eq_true_iff] at hTNe
        have hmB := hTrcBad hTNe
        have hRest := vkax_promote_shell_restore_full
          (vs := (List.range sh.verts.length).map fun i =>
            let v := sh.verts.getD i default
            { geomVertId := i, pt := { xS := v.x * sh.hdr.scaleDen, yS := v.y * sh.hdr.scaleDen,
                                       zS := v.z * sh.hdr.scaleDen } })
          (ss := (List.range sh.surfs.length).map fun i =>
            let sf := sh.surfs.getD i default; let pl := sf.toPlane3D
            let (ox, oy, oz) := (vkaxFindPlaneOrig? sh.verts pl.a pl.b pl.c pl.d).getD (0, 0, 0)
            vkaxBuildPlaneFrame pl.a pl.b pl.c i ox oy oz)
          (es := outSh.edges) (hs := outSh.hes) (ls := []) (fs := [])
          (by simp only [VkaxArrayAt, Nat.mul_zero, Nat.sub_zero]
              rw [show outP.loops + BitVec.ofNat 64 0 = outP.loops by simp,
                  show outP.faces + BitVec.ofNat 64 0 = outP.faces by simp]; fperm hmB)
          (by simp) (by omega) (by simp) (by omega)
          (ke := outSh.edges.length) rfl (by dsimp only [outSh]; omega)
          (kh := outSh.hes.length) rfl (by dsimp only [outSh]; omega)
          (kl := 0) rfl (Nat.zero_le _) (kf := 0) rfl (Nat.zero_le _)
        exact hHold.val trc ml4 ⟨fun h => absurd h hTNe, fun hO => False.elim (hTNe (hTrcIff.mpr
          ⟨fun l hl => by
             have hL := hO.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 l hl
             have hC := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1 l hl
             exact ⟨hL.1, hL.2.1, hC.1, by have := hL.2.2.1; have := hL.2.2.2.1; omega,
               hL.2.2.2.2.1,
               fun k hk => ⟨(hC.2 k hk).1, (hC.2 k hk).2, (hL.2.2.2.2.2.2.1 k hk).1, by
                 have hEq : vkPolyHeWalk sh.hes (sh.loops[l]'hl).firstHe k =
                     (sh.loops[l]'hl).firstHe +
                       (vkPolyHeWalk sh.hes (sh.loops[l]'hl).firstHe k -
                         (sh.loops[l]'hl).firstHe) := by have := (hC.2 k hk).1; omega
                 rw [hEq]; exact hL.2.2.2.2.2.1 _ (by have := (hC.2 k hk).1
                                                      have := (hC.2 k hk).2; omega)⟩,
               hL.2.2.2.2.2.2.2⟩,
           hO.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
           fun f hf => by
             have hF := hO.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 f hf
             have hC := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.2 f hf
             exact ⟨hF.1, hF.2.1, hC.1, by have := hF.2.2.1; have := hF.2.2.2.1; omega,
               hF.2.2.2.2.2.1,
               fun k hk => ⟨hF.2.2.2.2.2.2 k hk, fun hk1 => hC.2 k hk1 hk⟩⟩,
           hO.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩))⟩
          (fun h => absurd h hTNe) (fun _ => vkax_eq_to_frame hR0 (by fperm hRest))
      · dsimp only [Arg.val] at hTEq; rw [decide_eq_false_iff_not, Classical.not_not] at hTEq
        obtain ⟨hAllLp0, hSumLoopHes, hAllFc0, hSumFaceLoops⟩ := hTrcIff.mp hTEq
        have hml4 := hTrcOk hTEq
        have hOkAll : VkaxPromoteShellOk sh scrCap outC :=
          vkax_promote_shell_ok_of_loops hnvLen hnsuLen hnfLen hnlLen hnheLen
            hnvPos hnvMax hnsuPos hnsuMax hnfPos hnfMax hnlPos hnlMax hnhePos hnheMax hnheEven
            (by omega) (by unfold vkPolyCoordBound at hSdHi; exact hSdHi)
            hNsh1 (by omega) hScrOk hOutCapsOk hAllVMem hAllSu
            (fun j hj => by
              rcases hSuArr j hj with ⟨_, _, _, _, _, _, ht0, ht1, _⟩; exact ⟨ht0, ht1⟩)
            hEdgeOk
            (fun l hl => by
              have hL := hAllLp0 l hl
              exact ⟨hL.1, hL.2.1, hL.2.2.1, by have := hL.2.2.2.1; omega,
                by have := hL.2.2.2.1; omega, hL.2.2.2.2.1,
                fun k hk => ⟨(hL.2.2.2.2.2.1 k hk).1, (hL.2.2.2.2.2.1 k hk).2.1,
                  (hL.2.2.2.2.2.1 k hk).2.2.1, by
                    have hcLt : vkPolyHeWalk sh.hes (sh.loops[l]'hl).firstHe k < sh.hes.length := by
                      have := (hL.2.2.2.2.2.1 k hk).2.1; have := hL.2.2.2.1; omega
                    rw [vkax_getD_eq_s _ _ hcLt]; exact (hEdgeOk _ hcLt).2.2.2.2.2.2.1⟩,
                hL.2.2.2.2.2.2,
                vkax_cycle_covers_slice hL.2.2.2.1 hNextInj
                  (fun k hk => ⟨(hL.2.2.2.2.2.1 k hk).1, (hL.2.2.2.2.2.1 k hk).2.1⟩)
                  (fun k hk0 hk => (hL.2.2.2.2.2.1 k hk).2.2.1 hk0)
                  (fun k hk => (hL.2.2.2.2.2.1 k hk).2.2.2)⟩)
            (fun f hf => by
              have hF := hAllFc0 f hf
              exact ⟨hF.1, hF.2.1, hF.2.2.1, by have := hF.2.2.2.1; omega,
                by have := hF.2.2.2.1; omega, (hFArr f hf).2.2.2.1,
                hF.2.2.2.2.1, fun k hk => (hF.2.2.2.2.2 k hk).1,
                fun k hk1 hk2 => (hF.2.2.2.2.2 k hk2).2 hk1⟩)
            hSumFaceLoops hSumLoopHes
        -- Call 4: brep_vkax_promote_shell_epilogue(sh, out_bufs, out_hdr)
        apply wp_call_of_spec; apply hEpi; dsimp only [vals, Arg.val, vkaxPromoteShellEpilogueSpec]
        refine ⟨sh, inPtr, scrPtr, scrCap, outP, outC, _, hnvMax, hnsuMax, hnfMax, hnlMax,
          hnheMax, hSdLo, hSdHiM, hShGe1, hSoGe1, by fperm hml4, by intro mF hmF; exact
            ⟨vkax_load_from_eq (fperm% hmF) lHdr,
             vkax_frame_eq_promoteIn (fperm% hmF) (hR mR0 hR0).1,
             vkax_frame_eq_shellBufs (fperm% hmF) (hR mR0 hR0).2⟩,
          fun mh14 hmh14 => ?_⟩
        have hFin : ((VkaxWord64Slots scrPtr scrCap ⋆
            VkaxShellGeomWritten outP outSh outC ⋆
            VkaxShellTopoWritten outP outSh outC ⋆
            VkaxShellHdrAt outHPtr outSh.hdr) ⋆ Eq mR0) mh14 := by
          unfold VkaxShellGeomWritten VkaxShellTopoWritten
          dsimp only [outSh, vkaxPromotePolyShell] at hmh14 ⊢
          simp only [VkaxArrayAt, List.length_map, List.length_range, List.length_nil,
            List.length_cons, Nat.mul_zero, Nat.sub_zero, Nat.zero_add, sep_emp,
            show outP.ctrlPts + BitVec.ofNat 64 0 = outP.ctrlPts by simp,
            show outP.knots + BitVec.ofNat 64 0 = outP.knots by simp,
            show outP.pcurvePts + BitVec.ofNat 64 0 = outP.pcurvePts by simp,
            show outP.pcurves + BitVec.ofNat 64 0 = outP.pcurves by simp] at hmh14 ⊢
          rw [← hnvLen, ← hnsuLen] at hmh14; fperm hmh14
        exact hHold.val 1#64 mh14 ⟨fun _ => hOkAll, fun _ => rfl⟩
          (fun _ => vkax_eq_to_frame hR0 hFin) (fun h => absurd rfl h)

/-! ## 4. Axiom Guards (`100% #assert_std3`) -/

#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_promote_shell_topo_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_promote_shell_epilogue_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_promote_shell_vs_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_promote_poly_shell_wp

end LeanQbe.T.Examples.BRep.Proofs
